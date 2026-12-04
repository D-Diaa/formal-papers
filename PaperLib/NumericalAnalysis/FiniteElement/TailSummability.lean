module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Tactic.Positivity

/-!
# R-Linear Convergence, Power Tail Summability, and Computational Cost Equivalence

Domain-agnostic scalar sequence criteria underlying linear convergence and optimal computational
complexity of adaptive finite element methods (AFEM) under standard Lean axioms:

* **R-linear convergence and power tail summability**: `IsRLinearConvergent`,
  `IsPowerTailSummable`, power-rescaling invariance (`isRLinearConvergent_rpow_iff`), finite
  partial-sum characterization (`isPowerTailSummable_iff_forall_sum_range_le`), and convergence to
  zero (`tendsto_zero_of_isRLinearConvergent`).
* **Perturbed contraction and sublinear square-sum criterion**: uniform R-linear convergence
  constants depending solely on `(q, δ, C₁, C₂)` for nonnegative sequences satisfying
  `a (ℓ + 1) ≤ q * a ℓ + b ℓ`, `b (ℓ + N) ≤ C₁ * a ℓ`, and
  `∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤ C₂ * (N + 1) ^ (1 - δ) * a ℓ ^ 2` with `δ > 0`,
  together with `ℕ∞`-truncated prefix corollaries and harmonic-sequence sharpness at `δ = 0`.
* **Equivalence of tail summability and R-linear convergence**: bidirectional explicit-constant
  estimates between `m`-power tail summability and R-linear convergence for all `m > 0`, plus an
  `ℕ∞`-bounded finite-prefix tail-sum criterion.
* **Rates-equal-complexity sequence criterion**: equivalence between the single-level rate
  functional `singleLevelRateFunctional`, the single-sum rate functional
  `cumulativeSingleSumFunctional`, and the cumulative double-sum work functional
  `cumulativeCostFunctional` in `ℝ≥0∞`, together with an explicit positive rate threshold `s₀`
  below which these functionals are finite.

## Main declarations

* **Definitions & rate functionals (`FiniteElement`)**: `IsRLinearConvergent`,
  `isRLinearConvergent_iff`, `tendsto_zero_of_isRLinearConvergent`, `isRLinearConvergent_rpow_iff`,
  `IsPowerTailSummable`, `isPowerTailSummable_iff`, `isPowerTailSummable_iff_forall_sum_range_le`,
  `singleLevelRateFunctional`, `cumulativeSingleSumFunctional`, `cumulativeCostFunctional`,
  `costEquivalenceConstant`, `costEquivalenceConstant_pos`, `rateThreshold`, `rateThreshold_pos`.
* **Perturbed contraction & sharpness**: `perturbedContractionConst`, `perturbedContractionFactor`,
  `isRLinearConvergent_perturbedContraction`, `le_perturbedContraction_enat`,
  `exists_rlinear_constants_of_perturbed_contraction_sublinear_sq`,
  `exists_isRLinearConvergent_of_perturbed_contraction_sublinear_sq`,
  `rlinear_of_perturbed_contraction_sublinear_sq_enat`,
  `not_exists_isRLinearConvergent_harmonic_of_delta_zero`.
* **Tail-summability equivalence**: `isPowerTailSummable_of_isRLinearConvergent`,
  `isRLinearConvergent_of_isPowerTailSummable`,
  `exists_isPowerTailSummable_iff_exists_isRLinearConvergent`, `rlinear_of_tail_sum_le_enat`.
* **Rates-equal-complexity & benchmarks**:
  `singleLevelRateFunctional_le_cumulativeSingleSumFunctional`,
  `cumulativeSingleSumFunctional_le_cumulativeCostFunctional`,
  `cumulativeCostFunctional_le_mul_singleLevelRateFunctional`,
  `singleLevelRateFunctional_le_cumulativeCostFunctional_le`,
  `singleLevelRateFunctional_lt_top_of_mem_Ioc_rateThreshold`,
  `exists_rate_threshold_singleLevelRateFunctional_lt_top`, `isRLinearConvergent_geometric_pow`,
  `singleLevelRateFunctional_dyadic_eq_one`, `singleLevelRateFunctional_dyadic_eq_top_of_one_lt`.
-/

public section

open scoped ENNReal

namespace FiniteElement

/-! ### 1. R-Linear Convergence, Power Tail Summability, and Rate Functionals -/

section Definitions

/-- R-linear convergence of a real sequence `a : ℕ → ℝ` with constant `C_lin > 0` and contraction
factor `q_lin ∈ (0, 1)`: for all `ℓ, n : ℕ`, `a (ℓ + n) ≤ C_lin * q_lin ^ n * a ℓ`. Nonnegativity
`∀ ℓ, 0 ≤ a ℓ` is passed as a separate hypothesis to downstream results. -/
def IsRLinearConvergent (a : ℕ → ℝ) (C_lin q_lin : ℝ) : Prop :=
  0 < C_lin ∧ 0 < q_lin ∧ q_lin < 1 ∧ ∀ ℓ n : ℕ, a (ℓ + n) ≤ C_lin * q_lin ^ n * a ℓ

theorem isRLinearConvergent_def (a : ℕ → ℝ) (C_lin q_lin : ℝ) :
    IsRLinearConvergent a C_lin q_lin =
      (0 < C_lin ∧ 0 < q_lin ∧ q_lin < 1 ∧ ∀ ℓ n : ℕ, a (ℓ + n) ≤ C_lin * q_lin ^ n * a ℓ) := by
  rfl

theorem isRLinearConvergent_iff {a : ℕ → ℝ} {C_lin q_lin : ℝ} :
    IsRLinearConvergent a C_lin q_lin ↔
      0 < C_lin ∧ 0 < q_lin ∧ q_lin < 1 ∧ ∀ ℓ n : ℕ, a (ℓ + n) ≤ C_lin * q_lin ^ n * a ℓ := by
  exact Iff.rfl

/-- Positivity of the prefactor `C_lin` in `IsRLinearConvergent a C_lin q_lin`. -/
theorem IsRLinearConvergent.C_lin_pos {a : ℕ → ℝ} {C_lin q_lin : ℝ}
    (h : IsRLinearConvergent a C_lin q_lin) : 0 < C_lin := by exact h.1

/-- Positivity of the contraction factor `q_lin` in `IsRLinearConvergent a C_lin q_lin`. -/
theorem IsRLinearConvergent.q_lin_pos {a : ℕ → ℝ} {C_lin q_lin : ℝ}
    (h : IsRLinearConvergent a C_lin q_lin) : 0 < q_lin := by exact h.2.1

/-- Strict sub-unit bound `q_lin < 1` in `IsRLinearConvergent a C_lin q_lin`. -/
theorem IsRLinearConvergent.q_lin_lt_one {a : ℕ → ℝ} {C_lin q_lin : ℝ}
    (h : IsRLinearConvergent a C_lin q_lin) : q_lin < 1 := by exact h.2.2.1

/-- Membership `q_lin ∈ Set.Ioo 0 1` from `IsRLinearConvergent a C_lin q_lin`. -/
theorem IsRLinearConvergent.q_lin_mem_Ioo {a : ℕ → ℝ} {C_lin q_lin : ℝ}
    (h : IsRLinearConvergent a C_lin q_lin) : q_lin ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨h.2.1, h.2.2.1⟩

/-- Pointwise multi-step decay bound from `IsRLinearConvergent a C_lin q_lin`. -/
theorem IsRLinearConvergent.le_mul_pow {a : ℕ → ℝ} {C_lin q_lin : ℝ}
    (h : IsRLinearConvergent a C_lin q_lin) (ℓ n : ℕ) :
    a (ℓ + n) ≤ C_lin * q_lin ^ n * a ℓ := by exact h.2.2.2 ℓ n

/-- Every nonnegative R-linearly convergent sequence tends to `0` at infinity. -/
theorem tendsto_zero_of_isRLinearConvergent {a : ℕ → ℝ} {C_lin q_lin : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (h : IsRLinearConvergent a C_lin q_lin) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one h.q_lin_pos.le h.q_lin_lt_one
  have hpow : Filter.Tendsto (fun n : ℕ ↦ C_lin * q_lin ^ n * a 0) Filter.atTop (nhds 0) := by
    simpa using (h0.const_mul C_lin).mul_const (a 0)
  exact squeeze_zero ha (fun n ↦ by simpa using h.le_mul_pow 0 n) hpow

/-- Power-rescaling invariance of R-linear convergence: for `a ≥ 0`, `C_lin ≥ 0`, `q_lin ≥ 0`, and
`m > 0`, `fun ℓ ↦ a ℓ ^ m` is R-linearly convergent with `(C_lin ^ m, q_lin ^ m)` if and only if
`a` is R-linearly convergent with `(C_lin, q_lin)`. -/
theorem isRLinearConvergent_rpow_iff {a : ℕ → ℝ} {C_lin q_lin m : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hC : 0 ≤ C_lin) (hq : 0 ≤ q_lin) (hm : 0 < m) :
    IsRLinearConvergent (fun ℓ ↦ a ℓ ^ m) (C_lin ^ m) (q_lin ^ m) ↔
      IsRLinearConvergent a C_lin q_lin := by
  rcases hC.eq_or_lt with rfl | hCpos
  · simp [isRLinearConvergent_iff, Real.zero_rpow hm.ne']
  rcases hq.eq_or_lt with rfl | hqpos
  · simp [isRLinearConvergent_iff, Real.zero_rpow hm.ne']
  have hCm : 0 < C_lin ^ m := Real.rpow_pos_of_pos hCpos m
  have hqm : 0 < q_lin ^ m := Real.rpow_pos_of_pos hqpos m
  have hq_lt_iff : q_lin ^ m < 1 ↔ q_lin < 1 := by
    rw [Real.rpow_lt_one_iff_of_pos hqpos]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd hm h1.2.not_gt) And.left, fun h ↦ Or.inr ⟨h, hm⟩⟩
  have hpow_eq : ∀ ℓ n : ℕ,
      C_lin ^ m * (q_lin ^ m) ^ n * a ℓ ^ m = (C_lin * q_lin ^ n * a ℓ) ^ m := fun ℓ n ↦ by
    have hqn : 0 ≤ q_lin ^ n := pow_nonneg hqpos.le n
    rw [Real.mul_rpow (mul_nonneg hCpos.le hqn) (ha ℓ), Real.mul_rpow hCpos.le hqn,
      ← Real.rpow_natCast (q_lin ^ m) n, ← Real.rpow_mul hqpos.le, mul_comm m (n : ℝ),
      Real.rpow_mul hqpos.le, Real.rpow_natCast]
  rw [isRLinearConvergent_iff, isRLinearConvergent_iff]
  refine ⟨fun ⟨_, _, hqm1, hle⟩ ↦ ⟨hCpos, hqpos, hq_lt_iff.mp hqm1, fun ℓ n ↦ ?_⟩,
    fun ⟨_, _, hq1, hle⟩ ↦ ⟨hCm, hqm, hq_lt_iff.mpr hq1, fun ℓ n ↦ ?_⟩⟩
  · have hrhs : 0 ≤ C_lin * q_lin ^ n * a ℓ :=
      mul_nonneg (mul_nonneg hCpos.le (pow_nonneg hqpos.le n)) (ha ℓ)
    exact (Real.rpow_le_rpow_iff (ha (ℓ + n)) hrhs hm).mp (by rw [← hpow_eq]; exact hle ℓ n)
  · rw [hpow_eq]; exact Real.rpow_le_rpow (ha (ℓ + n)) (hle ℓ n) hm.le

/-- Forward power-rescaling of `IsRLinearConvergent` for nonnegative sequences and `m > 0`. -/
theorem IsRLinearConvergent.rpow {a : ℕ → ℝ} {C_lin q_lin m : ℝ}
    (h : IsRLinearConvergent a C_lin q_lin) (ha : ∀ ℓ, 0 ≤ a ℓ) (hm : 0 < m) :
    IsRLinearConvergent (fun ℓ ↦ a ℓ ^ m) (C_lin ^ m) (q_lin ^ m) :=
  (isRLinearConvergent_rpow_iff ha h.C_lin_pos.le h.q_lin_pos.le hm).mpr h

/-- `m`-power tail summability of `a : ℕ → ℝ` with constant `C_m > 0`: for every `ℓ : ℕ`, the tail
series `∑' k, a (ℓ + 1 + k) ^ m` is summable and bounded by `C_m * a ℓ ^ m`. Nonnegativity
`∀ ℓ, 0 ≤ a ℓ` and exponent positivity `0 < m` are passed separately to downstream results. -/
def IsPowerTailSummable (a : ℕ → ℝ) (m C_m : ℝ) : Prop :=
  0 < C_m ∧ ∀ ℓ : ℕ,
    Summable (fun k : ℕ ↦ a (ℓ + 1 + k) ^ m) ∧ (∑' k : ℕ, a (ℓ + 1 + k) ^ m) ≤ C_m * a ℓ ^ m

theorem isPowerTailSummable_def (a : ℕ → ℝ) (m C_m : ℝ) :
    IsPowerTailSummable a m C_m =
      (0 < C_m ∧ ∀ ℓ : ℕ, Summable (fun k : ℕ ↦ a (ℓ + 1 + k) ^ m) ∧
        (∑' k : ℕ, a (ℓ + 1 + k) ^ m) ≤ C_m * a ℓ ^ m) := by rfl

theorem isPowerTailSummable_iff {a : ℕ → ℝ} {m C_m : ℝ} :
    IsPowerTailSummable a m C_m ↔
      0 < C_m ∧ ∀ ℓ : ℕ, Summable (fun k : ℕ ↦ a (ℓ + 1 + k) ^ m) ∧
        (∑' k : ℕ, a (ℓ + 1 + k) ^ m) ≤ C_m * a ℓ ^ m := by exact Iff.rfl

/-- Positivity of `C_m` from `IsPowerTailSummable a m C_m`. -/
theorem IsPowerTailSummable.C_m_pos {a : ℕ → ℝ} {m C_m : ℝ}
    (h : IsPowerTailSummable a m C_m) : 0 < C_m := by exact h.1

/-- Summability of the shifted `m`-power tail at level `ℓ`. -/
theorem IsPowerTailSummable.summable {a : ℕ → ℝ} {m C_m : ℝ}
    (h : IsPowerTailSummable a m C_m) (ℓ : ℕ) :
    Summable (fun k : ℕ ↦ a (ℓ + 1 + k) ^ m) := by exact (h.2 ℓ).1

/-- Tail-sum bound at level `ℓ` from `IsPowerTailSummable a m C_m`. -/
theorem IsPowerTailSummable.tsum_le {a : ℕ → ℝ} {m C_m : ℝ}
    (h : IsPowerTailSummable a m C_m) (ℓ : ℕ) :
    (∑' k : ℕ, a (ℓ + 1 + k) ^ m) ≤ C_m * a ℓ ^ m := by exact (h.2 ℓ).2

/-- For a nonnegative sequence `a`, `IsPowerTailSummable a m C_m` is equivalent to the uniform
finite partial-sum bound `∑ k ∈ Finset.range N, a (ℓ + 1 + k) ^ m ≤ C_m * a ℓ ^ m`. -/
theorem isPowerTailSummable_iff_forall_sum_range_le {a : ℕ → ℝ} {m C_m : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) :
    IsPowerTailSummable a m C_m ↔
      0 < C_m ∧ ∀ ℓ N : ℕ, ∑ k ∈ Finset.range N, a (ℓ + 1 + k) ^ m ≤ C_m * a ℓ ^ m := by
  rw [isPowerTailSummable_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ℓ N ↦ ?_, fun h ℓ ↦ ?_⟩
  · exact ((h ℓ).1.sum_le_tsum (Finset.range N)
      fun k _ ↦ Real.rpow_nonneg (ha (ℓ + 1 + k)) m).trans (h ℓ).2
  · have hnn : ∀ k : ℕ, 0 ≤ a (ℓ + 1 + k) ^ m := fun k ↦ Real.rpow_nonneg (ha (ℓ + 1 + k)) m
    exact ⟨summable_of_sum_range_le hnn (h ℓ), Real.tsum_le_of_sum_range_le hnn (h ℓ)⟩

/-- Single-level algebraic rate functional `⨆ ℓ : ℕ, (t ℓ) ^ s * a ℓ` in `ℝ≥0∞`. -/
noncomputable def singleLevelRateFunctional (t a : ℕ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ ℓ : ℕ, ENNReal.ofReal (t ℓ) ^ s * ENNReal.ofReal (a ℓ)

theorem singleLevelRateFunctional_def (t a : ℕ → ℝ) (s : ℝ) :
    singleLevelRateFunctional t a s =
      ⨆ ℓ : ℕ, ENNReal.ofReal (t ℓ) ^ s * ENNReal.ofReal (a ℓ) := by rfl

@[simp, grind =]
theorem singleLevelRateFunctional_zero_right (t : ℕ → ℝ) (s : ℝ) :
    singleLevelRateFunctional t 0 s = 0 := by simp [singleLevelRateFunctional_def]

/-- Cumulative single-sum rate functional `⨆ ℓ : ℕ, (∑ ℓ' ≤ ℓ, t ℓ') ^ s * a ℓ` in `ℝ≥0∞`. -/
noncomputable def cumulativeSingleSumFunctional (t a : ℕ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ ℓ : ℕ, ENNReal.ofReal (∑ ℓ' ∈ Finset.range (ℓ + 1), t ℓ') ^ s * ENNReal.ofReal (a ℓ)

theorem cumulativeSingleSumFunctional_def (t a : ℕ → ℝ) (s : ℝ) :
    cumulativeSingleSumFunctional t a s =
      ⨆ ℓ : ℕ, ENNReal.ofReal (∑ ℓ' ∈ Finset.range (ℓ + 1), t ℓ') ^ s * ENNReal.ofReal (a ℓ) := by
  rfl

@[simp, grind =]
theorem cumulativeSingleSumFunctional_zero_right (t : ℕ → ℝ) (s : ℝ) :
    cumulativeSingleSumFunctional t 0 s = 0 := by simp [cumulativeSingleSumFunctional_def]

/-- Cumulative double-sum computational cost functional
`⨆ ℓ : ℕ, (∑ ℓ' ≤ ℓ, ∑ ℓ'' ≤ ℓ', t ℓ'') ^ s * a ℓ` in `ℝ≥0∞`. -/
noncomputable def cumulativeCostFunctional (t a : ℕ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ ℓ : ℕ,
    ENNReal.ofReal (∑ ℓ' ∈ Finset.range (ℓ + 1), ∑ ℓ'' ∈ Finset.range (ℓ' + 1), t ℓ'') ^ s *
      ENNReal.ofReal (a ℓ)

theorem cumulativeCostFunctional_def (t a : ℕ → ℝ) (s : ℝ) :
    cumulativeCostFunctional t a s =
      ⨆ ℓ : ℕ,
        ENNReal.ofReal (∑ ℓ' ∈ Finset.range (ℓ + 1), ∑ ℓ'' ∈ Finset.range (ℓ' + 1), t ℓ'') ^ s *
          ENNReal.ofReal (a ℓ) := by rfl

@[simp, grind =]
theorem cumulativeCostFunctional_zero_right (t : ℕ → ℝ) (s : ℝ) :
    cumulativeCostFunctional t 0 s = 0 := by simp [cumulativeCostFunctional_def]

/-- Explicit cost-equivalence prefactor `C₁ ^ 2 / (1 - q ^ (1 / s)) ^ (2 * s)`. -/
noncomputable def costEquivalenceConstant (C₁ q s : ℝ) : ℝ :=
  C₁ ^ 2 / (1 - q ^ (1 / s)) ^ (2 * s)

theorem costEquivalenceConstant_def (C₁ q s : ℝ) :
    costEquivalenceConstant C₁ q s = C₁ ^ 2 / (1 - q ^ (1 / s)) ^ (2 * s) := by rfl

/-- Strict positivity of `costEquivalenceConstant C₁ q s` for `C₁ > 0`, `q ∈ (0, 1)`, and
`s > 0`. -/
theorem costEquivalenceConstant_pos {C₁ q s : ℝ}
    (hC₁ : 0 < C₁) (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) :
    0 < costEquivalenceConstant C₁ q s := by
  rw [costEquivalenceConstant_def]
  have hsub : 0 < 1 - q ^ (1 / s) := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (one_div_pos.mpr hs))
  exact div_pos (sq_pos_of_pos hC₁) (Real.rpow_pos_of_pos hsub (2 * s))

/-- Explicit positive rate threshold `s₀(C₂, q)` equal to `1` for `C₂ ≤ 1` and
`Real.log (1 / q) / Real.log C₂` for `C₂ > 1`. -/
noncomputable def rateThreshold (C₂ q : ℝ) : ℝ :=
  if C₂ ≤ 1 then 1 else Real.log (1 / q) / Real.log C₂

theorem rateThreshold_def (C₂ q : ℝ) :
    rateThreshold C₂ q = if C₂ ≤ 1 then 1 else Real.log (1 / q) / Real.log C₂ := by rfl

/-- Strict positivity of `rateThreshold C₂ q` for any `C₂ : ℝ` and `q ∈ (0, 1)`. -/
theorem rateThreshold_pos (C₂ : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < rateThreshold C₂ q := by
  rw [rateThreshold_def]
  split_ifs with hle
  · exact one_pos
  · exact div_pos (Real.log_pos (one_lt_one_div hq0 hq1)) (Real.log_pos (lt_of_not_ge hle))

end Definitions

/-! ### 2. Perturbed Contraction and Sublinear Square-Sum Criterion -/

section PerturbedContraction

private noncomputable def clampedDelta (δ : ℝ) : ℝ := min δ (1 / 2)

private noncomputable def sqSumMultiplier (q C₂ : ℝ) : ℝ :=
  1 + (1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂) / ((1 - q ^ 2) / 2)

private noncomputable def decayStepExponent (δ : ℝ) : ℕ := Nat.ceil (2 / clampedDelta δ)

private noncomputable def decayBlockLength (q δ C₂ : ℝ) : ℕ :=
  Nat.ceil (2 * ((decayStepExponent δ).factorial : ℝ) *
    sqSumMultiplier q C₂ ^ (decayStepExponent δ + 1)) + 1

/-- Uniform R-linear prefactor `2 * (1 + C₁ / (1 - q))` associated with the perturbed contraction
criterion. -/
noncomputable def perturbedContractionConst (q C₁ : ℝ) : ℝ := 2 * (1 + C₁ / (1 - q))

theorem perturbedContractionConst_def (q C₁ : ℝ) :
    perturbedContractionConst q C₁ = 2 * (1 + C₁ / (1 - q)) := by rfl

/-- Strict positivity of `perturbedContractionConst q C₁` for `q < 1` and `C₁ > 0`. -/
theorem perturbedContractionConst_pos {q C₁ : ℝ} (hq1 : q < 1) (hC₁ : 0 < C₁) :
    0 < perturbedContractionConst q C₁ := by
  rw [perturbedContractionConst_def]
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  positivity

/-- Uniform R-linear contraction factor in `(0, 1)` associated with `(q, δ, C₂)` in the perturbed
contraction and sublinear square-sum criterion. -/
noncomputable def perturbedContractionFactor (q δ C₂ : ℝ) : ℝ :=
  let k : ℕ := Nat.ceil (2 / min δ (1 / 2))
  let C₄ : ℝ := 1 + (1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂) / ((1 - q ^ 2) / 2)
  let n₀ : ℕ := Nat.ceil (2 * (k.factorial : ℝ) * C₄ ^ (k + 1)) + 1
  (1 / 2 : ℝ) ^ (1 / (2 * (n₀ : ℝ)))

theorem perturbedContractionFactor_def (q δ C₂ : ℝ) :
    perturbedContractionFactor q δ C₂ =
      (1 / 2 : ℝ) ^
        (1 / (2 * ((Nat.ceil (2 * ((Nat.ceil (2 / min δ (1 / 2))).factorial : ℝ) *
          (1 + (1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂) / ((1 - q ^ 2) / 2)) ^
            (Nat.ceil (2 / min δ (1 / 2)) + 1)) + 1 : ℕ) : ℝ))) := by rfl

private lemma perturbedContractionFactor_eq_decayBlockLength (q δ C₂ : ℝ) :
    perturbedContractionFactor q δ C₂ =
      (1 / 2 : ℝ) ^ (1 / (2 * (decayBlockLength q δ C₂ : ℝ))) := rfl

/-- `perturbedContractionFactor q δ C₂` lies strictly between `0` and `1`. -/
theorem perturbedContractionFactor_mem_Ioo (q δ C₂ : ℝ) :
    perturbedContractionFactor q δ C₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [perturbedContractionFactor_eq_decayBlockLength]
  have hn₀ : 0 < (decayBlockLength q δ C₂ : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hexp : 0 < 1 / (2 * (decayBlockLength q δ C₂ : ℝ)) := by positivity
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one (by norm_num) (by norm_num) hexp⟩

private lemma quasi_monotone_of_perturbed_contraction {a b : ℕ → ℝ} {q C₁ : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 < C₁)
    (hstep : ∀ ℓ, a (ℓ + 1) ≤ q * a ℓ + b ℓ) (hb_le : ∀ ℓ N, b (ℓ + N) ≤ C₁ * a ℓ) :
    ∀ ℓ n : ℕ, a (ℓ + n) ≤ (1 + C₁ / (1 - q)) * a ℓ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hstep_const : q * (1 + C₁ / (1 - q)) + C₁ ≤ 1 + C₁ / (1 - q) := by
    have hmul : (1 - q) * (C₁ / (1 - q)) = C₁ := mul_div_cancel₀ C₁ h1q.ne'
    nlinarith
  intro ℓ n
  induction n with
  | zero =>
    rw [add_zero]
    have haℓ := ha ℓ
    have hdiv : 0 ≤ (C₁ / (1 - q)) * a ℓ := by positivity
    linarith
  | succ n ih =>
    calc
      a (ℓ + (n + 1)) = a ((ℓ + n) + 1) := by rw [add_assoc]
      _ ≤ q * a (ℓ + n) + b (ℓ + n) := hstep (ℓ + n)
      _ ≤ q * ((1 + C₁ / (1 - q)) * a ℓ) + C₁ * a ℓ :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq0.le) (hb_le ℓ n)
      _ = (q * (1 + C₁ / (1 - q)) + C₁) * a ℓ := by ring
      _ ≤ (1 + C₁ / (1 - q)) * a ℓ := mul_le_mul_of_nonneg_right hstep_const (ha ℓ)

private lemma sq_perturbed_contraction_young {q x y : ℝ} (hq1 : q ^ 2 < 1) :
    (q * x + y) ^ 2 ≤ ((1 + q ^ 2) / 2) * x ^ 2 + ((1 + q ^ 2) / (1 - q ^ 2)) * y ^ 2 := by
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr hq1
  have hdiff :
      0 ≤ 2 * (1 - q ^ 2) *
        (((1 + q ^ 2) / 2) * x ^ 2 + ((1 + q ^ 2) / (1 - q ^ 2)) * y ^ 2 - (q * x + y) ^ 2) := by
    have hident :
        2 * (1 - q ^ 2) *
          (((1 + q ^ 2) / 2) * x ^ 2 + ((1 + q ^ 2) / (1 - q ^ 2)) * y ^ 2 - (q * x + y) ^ 2) =
        ((1 - q ^ 2) * x - 2 * q * y) ^ 2 := by field_simp [h1q2.ne']; ring
    rw [hident]; exact sq_nonneg _
  have hpos : 0 < 2 * (1 - q ^ 2) := by positivity
  linarith [nonneg_of_mul_nonneg_right hdiff hpos]

private lemma sum_sq_le_of_perturbed_contraction {a b : ℕ → ℝ} {q δ₀ C₂ : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₀_le : δ₀ ≤ 1 / 2)
    (hstep : ∀ ℓ, a (ℓ + 1) ≤ q * a ℓ + b ℓ)
    (hsum₀ : ∀ ℓ N, ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
      C₂ * ((N + 1 : ℝ) ^ (1 - δ₀)) * a ℓ ^ 2)
    (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2 ≤
      sqSumMultiplier q C₂ * ((n : ℝ) ^ (1 - δ₀)) * a ℓ ^ 2 := by
  have hq2_lt : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr hq2_lt
  let κ : ℝ := (1 + q ^ 2) / 2
  let M_b : ℝ := (1 + q ^ 2) / (1 - q ^ 2)
  have hκ_nonneg : 0 ≤ κ := by positivity
  have hM_pos : 0 < M_b := div_pos (by positivity) h1q2
  have h1κ : 1 - κ = (1 - q ^ 2) / 2 := by change 1 - (1 + q ^ 2) / 2 = _; ring
  have h1κ_pos : 0 < 1 - κ := by rw [h1κ]; positivity
  have hstep_sq : ∀ m : ℕ, a (m + 1) ^ 2 ≤ κ * a m ^ 2 + M_b * b m ^ 2 := fun m ↦ by
    have hrhs : 0 ≤ q * a m + b m := add_nonneg (mul_nonneg hq.1.le (ha m)) (hb m)
    have h1 : a (m + 1) ^ 2 ≤ (q * a m + b m) ^ 2 := by nlinarith [hstep m, ha (m + 1)]
    exact h1.trans (sq_perturbed_contraction_young hq2_lt)
  let S : ℝ := ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2
  have hsplit : S = a ℓ ^ 2 + ∑ k ∈ Finset.range n, a (ℓ + k + 1) ^ 2 := by
    change ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2 =
      a ℓ ^ 2 + ∑ k ∈ Finset.range n, a (ℓ + k + 1) ^ 2
    rw [Finset.sum_range_succ', add_comm, add_zero]
    congr 1
  have hsum_step : ∑ k ∈ Finset.range n, a (ℓ + k + 1) ^ 2 ≤
      κ * (∑ k ∈ Finset.range n, a (ℓ + k) ^ 2) + M_b * (∑ k ∈ Finset.range n, b (ℓ + k) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hstep_sq (ℓ + k)
  have hsub_S : ∑ k ∈ Finset.range n, a (ℓ + k) ^ 2 ≤ S := by
    change ∑ k ∈ Finset.range n, a (ℓ + k) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2
    rw [Finset.sum_range_succ]; linarith [sq_nonneg (a (ℓ + n))]
  have hb_bound : ∑ k ∈ Finset.range n, b (ℓ + k) ^ 2 ≤ C₂ * ((n : ℝ) ^ (1 - δ₀)) * a ℓ ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using hsum₀ ℓ m
  have hlin : (1 - κ) * S ≤ (1 + M_b * C₂ * ((n : ℝ) ^ (1 - δ₀))) * a ℓ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsub_S hκ_nonneg
    have := mul_le_mul_of_nonneg_left hb_bound hM_pos.le
    linarith [hsplit, hsum_step]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_nonneg : 0 ≤ 1 - δ₀ := by linarith
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ₀) := by
    simpa using Real.rpow_le_rpow zero_le_one hn1 hexp_nonneg
  have hcoeff : 1 + M_b * C₂ * ((n : ℝ) ^ (1 - δ₀)) ≤ (1 + M_b * C₂) * ((n : ℝ) ^ (1 - δ₀)) := by
    linarith
  have hS_div : S ≤ ((1 + M_b * C₂) / (1 - κ)) * ((n : ℝ) ^ (1 - δ₀)) * a ℓ ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1κ_pos]
    linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (a ℓ))]
  have hmult : (1 + M_b * C₂) / (1 - κ) ≤ sqSumMultiplier q C₂ := by
    rw [sqSumMultiplier, h1κ]; linarith
  exact hS_div.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmult (by positivity)) (sq_nonneg (a ℓ)))

private lemma feischl_prod_sum_le {a : ℕ → ℝ} {D : ℕ → ℝ}
    (hD : ∀ n, 1 ≤ n → 1 < D n)
    (hsum : ∀ ℓ n, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2 ≤ D n * a ℓ ^ 2) :
    ∀ n ℓ : ℕ, a (ℓ + n) ^ 2 ≤
      (∏ j ∈ Finset.range n, (1 - (D (j + 1))⁻¹)) *
        ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2 := by
  intro n
  induction n with
  | zero => intro ℓ; simp
  | succ n ih =>
    intro ℓ
    let P : ℝ := ∏ j ∈ Finset.range n, (1 - (D (j + 1))⁻¹)
    have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun j _ ↦ by
      linarith [inv_le_one_of_one_le₀ (hD (j + 1) (Nat.succ_pos j)).le]
    let S₁ : ℝ := ∑ k ∈ Finset.range (n + 2), a (ℓ + k) ^ 2
    have hsplit : S₁ = a ℓ ^ 2 + ∑ k ∈ Finset.range (n + 1), a (ℓ + 1 + k) ^ 2 := by
      change ∑ k ∈ Finset.range (n + 1 + 1), a (ℓ + k) ^ 2 =
        a ℓ ^ 2 + ∑ k ∈ Finset.range (n + 1), a (ℓ + 1 + k) ^ 2
      rw [Finset.sum_range_succ', add_comm, add_zero]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc, add_comm k 1]
    have hDn1_pos : 0 < D (n + 1) := zero_lt_one.trans (hD (n + 1) (Nat.succ_pos n))
    have hS₁_le : (D (n + 1))⁻¹ * S₁ ≤ a ℓ ^ 2 :=
      (inv_mul_le_iff₀ hDn1_pos).mpr (hsum ℓ (n + 1) (Nat.succ_pos n))
    calc
      a (ℓ + (n + 1)) ^ 2 = a ((ℓ + 1) + n) ^ 2 := by rw [add_assoc, add_comm 1 n]
      _ ≤ P * ∑ k ∈ Finset.range (n + 1), a (ℓ + 1 + k) ^ 2 := ih (ℓ + 1)
      _ ≤ P * ((1 - (D (n + 1))⁻¹) * S₁) := mul_le_mul_of_nonneg_left (by linarith) hP_nonneg
      _ = (∏ j ∈ Finset.range (n + 1), (1 - (D (j + 1))⁻¹)) * S₁ := by
          rw [Finset.prod_range_succ, mul_assoc]

private lemma prod_decay_block_le_half {q δ C₂ : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hC₂ : 0 < C₂) :
    let δ₀ := clampedDelta δ
    let C₄ := sqSumMultiplier q C₂
    let n₀ := decayBlockLength q δ C₂
    let D := fun n : ℕ ↦ C₄ * ((n : ℝ) ^ (1 - δ₀))
    (∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹)) * D n₀ ≤ 1 / 2 := by
  intro δ₀ C₄ n₀ D
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hexp_nonneg : 0 ≤ 1 - δ₀ := by linarith
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith [hq.1, hq.2])
  have hC₄_gt_one : 1 < C₄ := by
    change 1 < 1 + (1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂) / ((1 - q ^ 2) / 2)
    have hnum : 0 < 1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂ := by positivity
    have hden : 0 < (1 - q ^ 2) / 2 := by positivity
    linarith [div_pos hnum hden]
  have hC₄_pos : 0 < C₄ := zero_lt_one.trans hC₄_gt_one
  have hn₀_ge_one : 1 ≤ n₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hn₀_pos : 0 < (n₀ : ℝ) := by exact_mod_cast hn₀_ge_one
  have hn₀_ge_one_real : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge_one
  have hDn₀_gt_one : 1 < D n₀ := by
    have hr : (1 : ℝ) ≤ (n₀ : ℝ) ^ (1 - δ₀) := by
      simpa using Real.rpow_le_rpow zero_le_one hn₀_ge_one_real hexp_nonneg
    nlinarith
  have hDn₀_pos : 0 < D n₀ := zero_lt_one.trans hDn₀_gt_one
  have hprod_le :
      ∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹) ≤ Real.exp (- (n₀ : ℝ) * (D n₀)⁻¹) := by
    calc
      ∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹)
          ≤ ∏ _j ∈ Finset.range n₀, Real.exp (- (D n₀)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j hj ↦ ?_)
            · have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
              have hr : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (1 - δ₀) := by
                simpa using Real.rpow_le_rpow zero_le_one hj1 hexp_nonneg
              have hDj : 1 < D (j + 1) := by change 1 < C₄ * _; nlinarith
              linarith [inv_le_one_of_one_le₀ hDj.le]
            · have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
              have hDj_pos : 0 < D (j + 1) := by
                change 0 < C₄ * (((j + 1 : ℕ) : ℝ) ^ (1 - δ₀)); positivity
              have hDj_le : D (j + 1) ≤ D n₀ :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hj_le hexp_nonneg) hC₄_pos.le
              linarith [inv_anti₀ hDj_pos hDj_le, Real.add_one_le_exp (- (D n₀)⁻¹)]
      _ = (Real.exp (- (D n₀)⁻¹)) ^ n₀ := by simp
      _ = Real.exp (- (n₀ : ℝ) * (D n₀)⁻¹) := by rw [← Real.exp_nat_mul]; ring_nf
  let x : ℝ := C₄⁻¹ * (n₀ : ℝ) ^ δ₀
  have hx_pos : 0 < x := by positivity
  have hx_eq : (n₀ : ℝ) * (D n₀)⁻¹ = x := by
    have hmul : D n₀ * x = (n₀ : ℝ) := by
      calc
        D n₀ * x = (C₄ * C₄⁻¹) * ((n₀ : ℝ) ^ (1 - δ₀) * (n₀ : ℝ) ^ δ₀) := by ring
        _ = 1 * (n₀ : ℝ) ^ (1 - δ₀ + δ₀) := by
            rw [mul_inv_cancel₀ hC₄_pos.ne', ← Real.rpow_add hn₀_pos]
        _ = (n₀ : ℝ) := by simp
    calc
      (n₀ : ℝ) * (D n₀)⁻¹ = x * (D n₀ * (D n₀)⁻¹) := by rw [← hmul]; ring
      _ = x := by rw [mul_inv_cancel₀ hDn₀_pos.ne', mul_one]
  let k : ℕ := decayStepExponent δ
  have h2_le_kδ : 2 ≤ δ₀ * (k : ℝ) := (div_le_iff₀' hδ₀_pos).mp (Nat.le_ceil (2 / δ₀))
  have hexp_inv_le : Real.exp (- (n₀ : ℝ) * (D n₀)⁻¹) ≤ ((k.factorial : ℝ) / x ^ k) := by
    have hneg : - (n₀ : ℝ) * (D n₀)⁻¹ = -x := by linarith [hx_eq]
    rw [hneg, Real.exp_neg]
    have htaylor : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x hx_pos.le k
    simpa [inv_div] using inv_anti₀ (by positivity : 0 < x ^ k / (k.factorial : ℝ)) htaylor
  have hxk : x ^ k = (C₄ ^ k)⁻¹ * (n₀ : ℝ) ^ (δ₀ * (k : ℝ)) := by
    rw [show x = C₄⁻¹ * (n₀ : ℝ) ^ δ₀ from rfl, mul_pow, inv_pow,
      ← Real.rpow_natCast ((n₀ : ℝ) ^ δ₀) k, ← Real.rpow_mul hn₀_pos.le]
  have hrpow_div_le : (n₀ : ℝ) ^ (1 - δ₀) / (n₀ : ℝ) ^ (δ₀ * (k : ℝ)) ≤ (n₀ : ℝ)⁻¹ := by
    have hden_pos : 0 < (n₀ : ℝ) ^ (δ₀ * (k : ℝ)) := Real.rpow_pos_of_pos hn₀_pos _
    rw [div_le_iff₀ hden_pos, le_inv_mul_iff₀ hn₀_pos]
    calc
      (n₀ : ℝ) * (n₀ : ℝ) ^ (1 - δ₀)
          = (n₀ : ℝ) ^ (1 : ℝ) * (n₀ : ℝ) ^ (1 - δ₀) := by rw [Real.rpow_one]
      _ = (n₀ : ℝ) ^ (1 + (1 - δ₀)) := (Real.rpow_add hn₀_pos 1 (1 - δ₀)).symm
      _ ≤ (n₀ : ℝ) ^ (δ₀ * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn₀_ge_one_real (by linarith)
  have hceil_n₀ : 2 * (k.factorial : ℝ) * C₄ ^ (k + 1) ≤ (n₀ : ℝ) := by
    have h1 := Nat.le_ceil (2 * (k.factorial : ℝ) * C₄ ^ (k + 1))
    have h2 : (Nat.ceil (2 * (k.factorial : ℝ) * C₄ ^ (k + 1)) : ℝ) ≤ (n₀ : ℝ) := by
      change _ ≤ ((Nat.ceil (2 * (k.factorial : ℝ) * C₄ ^ (k + 1)) + 1 : ℕ) : ℝ)
      push_cast; linarith
    exact h1.trans h2
  calc
    (∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹)) * D n₀
        ≤ Real.exp (- (n₀ : ℝ) * (D n₀)⁻¹) * D n₀ :=
          mul_le_mul_of_nonneg_right hprod_le hDn₀_pos.le
    _ ≤ ((k.factorial : ℝ) / x ^ k) * D n₀ :=
          mul_le_mul_of_nonneg_right hexp_inv_le hDn₀_pos.le
    _ = (k.factorial : ℝ) * C₄ ^ (k + 1) *
          ((n₀ : ℝ) ^ (1 - δ₀) / (n₀ : ℝ) ^ (δ₀ * (k : ℝ))) := by
          change ((k.factorial : ℝ) / x ^ k) * (C₄ * (n₀ : ℝ) ^ (1 - δ₀)) = _
          rw [hxk]
          have hC₄k_ne : C₄ ^ k ≠ 0 := pow_ne_zero k hC₄_pos.ne'
          have hn₀_pow_ne : (n₀ : ℝ) ^ (δ₀ * (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn₀_pos _).ne'
          field_simp [hC₄k_ne, hn₀_pow_ne]; ring
    _ ≤ (k.factorial : ℝ) * C₄ ^ (k + 1) * (n₀ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow_div_le (by positivity)
    _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hn₀_pos]; linarith

/-- Explicit uniform R-linear convergence under a perturbed contraction and sublinear square-sum
estimate: for `q ∈ (0, 1)`, `δ > 0`, `C₁ > 0`, and `C₂ > 0`, every pair of nonnegative sequences
`(a, b)` satisfying the three hypotheses converges R-linearly with `(perturbedContractionConst q C₁,
perturbedContractionFactor q δ C₂)`. -/
theorem isRLinearConvergent_perturbedContraction {a b : ℕ → ℝ} {q δ C₁ C₂ : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hstep : ∀ ℓ, a (ℓ + 1) ≤ q * a ℓ + b ℓ)
    (hb_le : ∀ ℓ N, b (ℓ + N) ≤ C₁ * a ℓ)
    (hsum : ∀ ℓ N, ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
      C₂ * ((N + 1 : ℝ) ^ (1 - δ)) * a ℓ ^ 2) :
    IsRLinearConvergent a (perturbedContractionConst q C₁) (perturbedContractionFactor q δ C₂) := by
  let δ₀ : ℝ := clampedDelta δ
  have hδ₀_le_delta : δ₀ ≤ δ := min_le_left δ (1 / 2)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hexp_nonneg : 0 ≤ 1 - δ₀ := by linarith
  have hsum₀ : ∀ ℓ N : ℕ, ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
      C₂ * ((N + 1 : ℝ) ^ (1 - δ₀)) * a ℓ ^ 2 := fun ℓ N ↦ by
    have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hrpow := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 - δ ≤ 1 - δ₀)
    exact (hsum ℓ N).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow hC₂.le) (sq_nonneg (a ℓ)))
  let C₄ : ℝ := sqSumMultiplier q C₂
  let D : ℕ → ℝ := fun n ↦ C₄ * ((n : ℝ) ^ (1 - δ₀))
  have hC₄_gt_one : 1 < C₄ := by
    change 1 < 1 + (1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂) / ((1 - q ^ 2) / 2)
    have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (by nlinarith [hq.1, hq.2])
    have hnum : 0 < 1 + ((1 + q ^ 2) / (1 - q ^ 2)) * C₂ := by positivity
    have hden : 0 < (1 - q ^ 2) / 2 := by positivity
    linarith [div_pos hnum hden]
  have hD_gt_one : ∀ n : ℕ, 1 ≤ n → 1 < D n := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ₀) := by
      simpa using Real.rpow_le_rpow zero_le_one hn1 hexp_nonneg
    change 1 < C₄ * ((n : ℝ) ^ (1 - δ₀)); nlinarith
  have hsum_a : ∀ ℓ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), a (ℓ + k) ^ 2 ≤ D n * a ℓ ^ 2 :=
    fun ℓ n hn ↦ sum_sq_le_of_perturbed_contraction ha hb hq hδ₀_le_half hstep hsum₀ ℓ hn
  let n₀ : ℕ := decayBlockLength q δ C₂
  have hn₀_pos : 0 < n₀ := Nat.succ_pos _
  have hblock_sq : ∀ ℓ : ℕ, a (ℓ + n₀) ^ 2 ≤ (1 / 2) * a ℓ ^ 2 := fun ℓ ↦ by
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹) :=
      Finset.prod_nonneg fun j _ ↦ by
        linarith [inv_le_one_of_one_le₀ (hD_gt_one (j + 1) (Nat.succ_pos j)).le]
    calc
      a (ℓ + n₀) ^ 2
          ≤ (∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹)) *
              ∑ k ∈ Finset.range (n₀ + 1), a (ℓ + k) ^ 2 :=
            feischl_prod_sum_le hD_gt_one hsum_a n₀ ℓ
      _ ≤ (∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹)) * (D n₀ * a ℓ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsum_a ℓ n₀ hn₀_pos) hprod_nonneg
      _ = ((∏ j ∈ Finset.range n₀, (1 - (D (j + 1))⁻¹)) * D n₀) * a ℓ ^ 2 := by ring
      _ ≤ (1 / 2) * a ℓ ^ 2 :=
            mul_le_mul_of_nonneg_right (prod_decay_block_le_half hq hδ hC₂) (sq_nonneg (a ℓ))
  have hblock_iter : ∀ i ℓ : ℕ, a (ℓ + i * n₀) ^ 2 ≤ (1 / 2 : ℝ) ^ i * a ℓ ^ 2 := by
    intro i
    induction i with
    | zero => intro ℓ; simp
    | succ i ih =>
      intro ℓ
      calc
        a (ℓ + (i + 1) * n₀) ^ 2 = a ((ℓ + i * n₀) + n₀) ^ 2 := by ring_nf
        _ ≤ (1 / 2) * a (ℓ + i * n₀) ^ 2 := hblock_sq (ℓ + i * n₀)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ i * a ℓ ^ 2) :=
            mul_le_mul_of_nonneg_left (ih ℓ) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (i + 1) * a ℓ ^ 2 := by ring
  have hquasi := quasi_monotone_of_perturbed_contraction ha hq.1 hq.2 hC₁ hstep hb_le
  have hq_mem := perturbedContractionFactor_mem_Ioo q δ C₂
  rw [isRLinearConvergent_iff]
  refine ⟨perturbedContractionConst_pos hq.2 hC₁, hq_mem.1, hq_mem.2, fun ℓ n ↦ ?_⟩
  let i : ℕ := n / n₀
  let r : ℕ := n % n₀
  have hdiv_eq : i * n₀ + r = n := by rw [mul_comm]; exact Nat.div_add_mod n n₀
  have hr_lt : r < n₀ := Nat.mod_lt n hn₀_pos
  have hn₀_real_pos : 0 < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
  have hexp_le : (n : ℝ) / (n₀ : ℝ) ≤ (i : ℝ) + 1 := by
    rw [div_le_iff₀ hn₀_real_pos]
    have : (n : ℝ) = (i : ℝ) * (n₀ : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_eq.symm
    have : (r : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hr_lt.le
    linarith
  let q_lin : ℝ := perturbedContractionFactor q δ C₂
  have hqlin_sq : (q_lin ^ n) ^ 2 = (1 / 2 : ℝ) ^ ((n : ℝ) / (n₀ : ℝ)) := by
    change ((perturbedContractionFactor q δ C₂ ^ n) ^ 2) = _
    rw [perturbedContractionFactor_eq_decayBlockLength, show decayBlockLength q δ C₂ = n₀ from rfl,
      ← pow_mul, ← Real.rpow_natCast _ (n * 2), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; field_simp [hn₀_real_pos.ne']
  have hhalf_le : (1 / 2 : ℝ) ^ i ≤ 2 * (q_lin ^ n) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ^ (i + 1) ≤ (q_lin ^ n) ^ 2 := by
      rw [hqlin_sq, ← Real.rpow_natCast (1 / 2 : ℝ) (i + 1)]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
    linarith [pow_succ (1 / 2 : ℝ) i]
  let C₃ : ℝ := 1 + C₁ / (1 - q)
  have hC₃_pos : 0 < C₃ := by have : 0 < 1 - q := sub_pos.mpr hq.2; positivity
  have hsq_final : a (ℓ + n) ^ 2 ≤ (perturbedContractionConst q C₁ * q_lin ^ n * a ℓ) ^ 2 := by
    have hqr : a (ℓ + r) ^ 2 ≤ (C₃ * a ℓ) ^ 2 := by
      have := mul_nonneg hC₃_pos.le (ha ℓ); nlinarith [hquasi ℓ r, ha (ℓ + r)]
    calc
      a (ℓ + n) ^ 2 = a ((ℓ + r) + i * n₀) ^ 2 := by congr 2; omega
      _ ≤ (1 / 2 : ℝ) ^ i * a (ℓ + r) ^ 2 := hblock_iter i (ℓ + r)
      _ ≤ (2 * (q_lin ^ n) ^ 2) * (C₃ * a ℓ) ^ 2 :=
          mul_le_mul hhalf_le hqr (sq_nonneg _) (by positivity)
      _ ≤ (4 * (q_lin ^ n) ^ 2) * (C₃ * a ℓ) ^ 2 := by
          linarith [show 0 ≤ (q_lin ^ n) ^ 2 * (C₃ * a ℓ) ^ 2 by positivity]
      _ = (perturbedContractionConst q C₁ * q_lin ^ n * a ℓ) ^ 2 := by
          rw [perturbedContractionConst_def]; ring
  have hrhs_nonneg : 0 ≤ perturbedContractionConst q C₁ * q_lin ^ n * a ℓ :=
    mul_nonneg (mul_nonneg (perturbedContractionConst_pos hq.2 hC₁).le (pow_nonneg hq_mem.1.le n))
      (ha ℓ)
  nlinarith [hsq_final, ha (ℓ + n)]

/-- Uniform R-linear convergence constants for the perturbed contraction and sublinear square-sum
criterion: `C_lin > 0` and `q_lin ∈ (0, 1)` depend solely on `(q, δ, C₁, C₂)` and apply
simultaneously to all nonnegative sequence pairs `(a, b)` satisfying the three bounds. -/
theorem exists_rlinear_constants_of_perturbed_contraction_sublinear_sq {q δ C₁ C₂ : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C_lin > 0, ∃ q_lin ∈ Set.Ioo (0 : ℝ) 1,
      ∀ a b : ℕ → ℝ,
        (∀ ℓ, 0 ≤ a ℓ) →
        (∀ ℓ, 0 ≤ b ℓ) →
        (∀ ℓ, a (ℓ + 1) ≤ q * a ℓ + b ℓ) →
        (∀ ℓ N, b (ℓ + N) ≤ C₁ * a ℓ) →
        (∀ ℓ N, ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
          C₂ * ((N + 1 : ℝ) ^ (1 - δ)) * a ℓ ^ 2) →
        IsRLinearConvergent a C_lin q_lin :=
  ⟨perturbedContractionConst q C₁, perturbedContractionConst_pos hq.2 hC₁,
    perturbedContractionFactor q δ C₂, perturbedContractionFactor_mem_Ioo q δ C₂,
    fun _ _ ha hb hstep hb_le hsum ↦
      isRLinearConvergent_perturbedContraction ha hb hq hδ hC₁ hC₂ hstep hb_le hsum⟩

/-- Perturbed contraction and sublinear square-sum criterion for R-linear convergence of a fixed
nonnegative sequence pair `(a, b)`. -/
theorem exists_isRLinearConvergent_of_perturbed_contraction_sublinear_sq {a b : ℕ → ℝ}
    {q δ C₁ C₂ : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hstep : ∀ ℓ, a (ℓ + 1) ≤ q * a ℓ + b ℓ)
    (hb_le : ∀ ℓ N, b (ℓ + N) ≤ C₁ * a ℓ)
    (hsum : ∀ ℓ N, ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
      C₂ * ((N + 1 : ℝ) ^ (1 - δ)) * a ℓ ^ 2) :
    ∃ C_lin q_lin : ℝ, IsRLinearConvergent a C_lin q_lin :=
  ⟨perturbedContractionConst q C₁, perturbedContractionFactor q δ C₂,
    isRLinearConvergent_perturbedContraction ha hb hq hδ hC₁ hC₂ hstep hb_le hsum⟩

private noncomputable def truncShiftSeq (L : ℕ∞) (s : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if ((m + s : ℕ) : ℕ∞) < L then f m else 0

private lemma truncShiftSeq_of_lt {L : ℕ∞} {s : ℕ} {f : ℕ → ℝ} {m : ℕ}
    (h : ((m + s : ℕ) : ℕ∞) < L) : truncShiftSeq L s f m = f m := by
  unfold truncShiftSeq; split_ifs; rfl

private lemma truncShiftSeq_of_not_lt {L : ℕ∞} {s : ℕ} {f : ℕ → ℝ} {m : ℕ}
    (h : ¬ ((m + s : ℕ) : ℕ∞) < L) : truncShiftSeq L s f m = 0 := by
  unfold truncShiftSeq; split_ifs; rfl

/-- Explicit `ℕ∞`-truncated prefix version of `isRLinearConvergent_perturbedContraction` with the
identical constants `(perturbedContractionConst q C₁, perturbedContractionFactor q δ C₂)`. -/
theorem le_perturbedContraction_enat {L : ℕ∞} {a b : ℕ → ℝ} {q δ C₁ C₂ : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha : ∀ ℓ : ℕ, (ℓ : ℕ∞) < L → 0 ≤ a ℓ)
    (hb : ∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℕ∞) < L → 0 ≤ b ℓ)
    (hstep : ∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℕ∞) < L → a (ℓ + 1) ≤ q * a ℓ + b ℓ)
    (hb_le : ∀ ℓ N : ℕ, ((ℓ + N + 1 : ℕ) : ℕ∞) < L → b (ℓ + N) ≤ C₁ * a ℓ)
    (hsum : ∀ ℓ N : ℕ, ((ℓ + N + 1 : ℕ) : ℕ∞) < L →
      ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤ C₂ * ((N + 1 : ℝ) ^ (1 - δ)) * a ℓ ^ 2)
    {ℓ n : ℕ} (hℓn : ((ℓ + n : ℕ) : ℕ∞) < L) :
    a (ℓ + n) ≤
      perturbedContractionConst q C₁ * perturbedContractionFactor q δ C₂ ^ n * a ℓ := by
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le_delta : δ₀ ≤ δ := min_le_left δ (1 / 2)
  have hexp_nonneg : 0 ≤ 1 - δ₀ := by linarith [min_le_right δ (1 / 2)]
  have hfactor_eq : perturbedContractionFactor q δ₀ C₂ = perturbedContractionFactor q δ C₂ := by
    simp [perturbedContractionFactor_eq_decayBlockLength, decayBlockLength, decayStepExponent,
      clampedDelta, δ₀]
  let a' : ℕ → ℝ := truncShiftSeq L 0 a
  let b' : ℕ → ℝ := truncShiftSeq L 1 b
  have ha' : ∀ m, 0 ≤ a' m := fun m ↦ by
    dsimp only [a']
    by_cases hm : ((m + 0 : ℕ) : ℕ∞) < L
    · rw [truncShiftSeq_of_lt hm]; exact ha m hm
    · rw [truncShiftSeq_of_not_lt hm]
  have hb' : ∀ m, 0 ≤ b' m := fun m ↦ by
    dsimp only [b']
    by_cases hm : ((m + 1 : ℕ) : ℕ∞) < L
    · rw [truncShiftSeq_of_lt hm]; exact hb m hm
    · rw [truncShiftSeq_of_not_lt hm]
  have hstep' : ∀ m, a' (m + 1) ≤ q * a' m + b' m := fun m ↦ by
    by_cases hm1 : ((m + 1 : ℕ) : ℕ∞) < L
    · have hm0 : ((m + 0 : ℕ) : ℕ∞) < L := (Nat.cast_lt.mpr (by omega)).trans hm1
      rw [show a' (m + 1) = a (m + 1) from truncShiftSeq_of_lt (by simpa using hm1),
        show a' m = a m from truncShiftSeq_of_lt hm0, show b' m = b m from truncShiftSeq_of_lt hm1]
      exact hstep m hm1
    · rw [show a' (m + 1) = 0 from truncShiftSeq_of_not_lt (by simpa using hm1)]
      exact add_nonneg (mul_nonneg hq.1.le (ha' m)) (hb' m)
  have hb_le' : ∀ m N, b' (m + N) ≤ C₁ * a' m := fun m N ↦ by
    by_cases hmN : ((m + N + 1 : ℕ) : ℕ∞) < L
    · have hm0 : ((m + 0 : ℕ) : ℕ∞) < L := (Nat.cast_lt.mpr (by omega)).trans hmN
      rw [show b' (m + N) = b (m + N) from truncShiftSeq_of_lt hmN,
        show a' m = a m from truncShiftSeq_of_lt hm0]
      exact hb_le m N hmN
    · rw [show b' (m + N) = 0 from truncShiftSeq_of_not_lt hmN]
      exact mul_nonneg hC₁.le (ha' m)
  have hsum₀ : ∀ m N : ℕ, ((m + N + 1 : ℕ) : ℕ∞) < L →
      ∑ k ∈ Finset.range (N + 1), b (m + k) ^ 2 ≤ C₂ * ((N + 1 : ℝ) ^ (1 - δ₀)) * a m ^ 2 :=
    fun m N hmN ↦ by
      have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
      have hrpow := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 - δ ≤ 1 - δ₀)
      exact (hsum m N hmN).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow hC₂.le) (sq_nonneg (a m)))
  have hsum' : ∀ m N, ∑ k ∈ Finset.range (N + 1), b' (m + k) ^ 2 ≤
      C₂ * ((N + 1 : ℝ) ^ (1 - δ₀)) * a' m ^ 2 := fun m N ↦ by
    by_cases hm : ((m + 0 : ℕ) : ℕ∞) < L
    · rw [show a' m = a m from truncShiftSeq_of_lt hm]
      by_cases hmN : ((m + N + 1 : ℕ) : ℕ∞) < L
      · have heq : ∑ k ∈ Finset.range (N + 1), b' (m + k) ^ 2 =
            ∑ k ∈ Finset.range (N + 1), b (m + k) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hmk : ((m + k + 1 : ℕ) : ℕ∞) < L :=
              (Nat.cast_le.mpr (by omega : m + k + 1 ≤ m + N + 1)).trans_lt hmN
            rw [show b' (m + k) = b (m + k) from truncShiftSeq_of_lt hmk]
        rw [heq]; exact hsum₀ m N hmN
      · cases L with
        | top => exact absurd (WithTop.coe_lt_top (m + N + 1)) hmN
        | coe L₀ =>
          have hm_lt : m < L₀ := Nat.cast_lt.mp hm
          have hL₀_le : L₀ ≤ m + N + 1 := not_lt.mp (mt Nat.cast_lt.mpr hmN)
          by_cases hm1 : L₀ ≤ m + 1
          · have hzero : ∑ k ∈ Finset.range (N + 1), b' (m + k) ^ 2 = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                have hnot : ¬ (((m + k + 1 : ℕ) : ℕ∞) < (L₀ : ℕ∞)) := by rw [Nat.cast_lt]; omega
                rw [show b' (m + k) = 0 from truncShiftSeq_of_not_lt hnot]; simp
            rw [hzero]; positivity
          · push Not at hm1
            let M : ℕ := L₀ - m - 2
            have hMN : M ≤ N := by omega
            have hmM : ((m + M + 1 : ℕ) : ℕ∞) < (L₀ : ℕ∞) := by rw [Nat.cast_lt]; omega
            have htrunc : ∑ k ∈ Finset.range (N + 1), b' (m + k) ^ 2 =
                ∑ k ∈ Finset.range (M + 1), b (m + k) ^ 2 := by
              rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN))]
              · refine Finset.sum_congr rfl fun k hk ↦ ?_
                have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hmk : ((m + k + 1 : ℕ) : ℕ∞) < (L₀ : ℕ∞) := by rw [Nat.cast_lt]; omega
                rw [show b' (m + k) = b (m + k) from truncShiftSeq_of_lt hmk]
              · intro k _ hk_not
                have hM_lt := not_lt.mp (mt Finset.mem_range.mpr hk_not)
                have hnot : ¬ (((m + k + 1 : ℕ) : ℕ∞) < (L₀ : ℕ∞)) := by rw [Nat.cast_lt]; omega
                rw [show b' (m + k) = 0 from truncShiftSeq_of_not_lt hnot]; simp
            rw [htrunc]
            have hM_le_N : (M + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hMN
            have hrpow := Real.rpow_le_rpow (by positivity) hM_le_N hexp_nonneg
            exact (hsum₀ m M hmM).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow hC₂.le) (sq_nonneg (a m)))
    · rw [show a' m = 0 from truncShiftSeq_of_not_lt hm]
      have hzero : ∑ k ∈ Finset.range (N + 1), b' (m + k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hnot : ¬ (((m + k + 1 : ℕ) : ℕ∞) < L) := fun hmk ↦
            hm ((Nat.cast_lt.mpr (by omega : m + 0 < m + k + 1)).trans hmk)
          rw [show b' (m + k) = 0 from truncShiftSeq_of_not_lt hnot]; simp
      rw [hzero]; simp
  have hlin' :=
    isRLinearConvergent_perturbedContraction ha' hb' hq hδ₀_pos hC₁ hC₂ hstep' hb_le' hsum'
  have hℓ : ((ℓ + 0 : ℕ) : ℕ∞) < L := (Nat.cast_le.mpr (by omega)).trans_lt hℓn
  have hbound := hlin'.le_mul_pow ℓ n
  rwa [show a' (ℓ + n) = a (ℓ + n) from truncShiftSeq_of_lt (by simpa using hℓn),
    show a' ℓ = a ℓ from truncShiftSeq_of_lt hℓ, hfactor_eq] at hbound

/-- Uniform-constant `ℕ∞`-bounded prefix version of the perturbed contraction and sublinear
square-sum criterion: the same constants `(C_lin, q_lin)` depending solely on `(q, δ, C₁, C₂)`
govern all `ℕ∞`-truncated prefixes `L : ℕ∞` simultaneously. -/
theorem rlinear_of_perturbed_contraction_sublinear_sq_enat {q δ C₁ C₂ : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C_lin > 0, ∃ q_lin ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (L : ℕ∞) (a b : ℕ → ℝ),
        (∀ ℓ : ℕ, (ℓ : ℕ∞) < L → 0 ≤ a ℓ) →
        (∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℕ∞) < L → 0 ≤ b ℓ) →
        (∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℕ∞) < L → a (ℓ + 1) ≤ q * a ℓ + b ℓ) →
        (∀ ℓ N : ℕ, ((ℓ + N + 1 : ℕ) : ℕ∞) < L → b (ℓ + N) ≤ C₁ * a ℓ) →
        (∀ ℓ N : ℕ, ((ℓ + N + 1 : ℕ) : ℕ∞) < L →
          ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
            C₂ * ((N + 1 : ℝ) ^ (1 - δ)) * a ℓ ^ 2) →
        ∀ ℓ n : ℕ, ((ℓ + n : ℕ) : ℕ∞) < L → a (ℓ + n) ≤ C_lin * q_lin ^ n * a ℓ :=
  ⟨perturbedContractionConst q C₁, perturbedContractionConst_pos hq.2 hC₁,
    perturbedContractionFactor q δ C₂, perturbedContractionFactor_mem_Ioo q δ C₂,
    fun _ _ _ ha hb hstep hb_le hsum _ _ hℓn ↦
      le_perturbedContraction_enat hq hδ hC₁ hC₂ ha hb hstep hb_le hsum hℓn⟩

private lemma quadratic_lower_bound_one_add_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    1 + (n : ℝ) * r + ((n : ℝ) * ((n : ℝ) - 1) / 2) * r ^ 2 ≤ (1 + r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + r)
    have hstep :
        1 + ((n + 1 : ℕ) : ℝ) * r + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * r ^ 2 ≤
          (1 + (n : ℝ) * r + ((n : ℝ) * ((n : ℝ) - 1) / 2) * r ^ 2) * (1 + r) := by
      push_cast
      have hnn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * r ^ 3 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
          positivity
      linarith
    exact hstep.trans hmul

/-- Sharpness of `δ > 0` in the sublinear square-sum criterion: at `δ = 0`, the harmonic sequence
`a ℓ = b ℓ = 1 / (ℓ + 1)` satisfies `a (ℓ + 1) ≤ (1 / 2) * a ℓ + b ℓ`, `b (ℓ + N) ≤ 1 * a ℓ`, and
`∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤ 1 * (N + 1) ^ (1 - 0) * a ℓ ^ 2`, yet is not
R-linearly convergent for any `C_lin, q_lin`. -/
theorem not_exists_isRLinearConvergent_harmonic_of_delta_zero :
    let a : ℕ → ℝ := fun ℓ ↦ 1 / (ℓ + 1 : ℝ)
    let b : ℕ → ℝ := fun ℓ ↦ 1 / (ℓ + 1 : ℝ)
    (∀ ℓ : ℕ, a (ℓ + 1) ≤ (1 / 2) * a ℓ + b ℓ) ∧
      (∀ ℓ N : ℕ, b (ℓ + N) ≤ 1 * a ℓ) ∧
      (∀ ℓ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), b (ℓ + k) ^ 2 ≤
          1 * ((N + 1 : ℝ) ^ (1 - (0 : ℝ))) * a ℓ ^ 2) ∧
      ¬ ∃ C_lin q_lin : ℝ, IsRLinearConvergent a C_lin q_lin := by
  dsimp only
  have hmono : ∀ ℓ k : ℕ, 1 / ((ℓ + k : ℕ) + 1 : ℝ) ≤ 1 / (ℓ + 1 : ℝ) := fun ℓ k ↦
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  refine ⟨fun ℓ ↦ ?_, fun ℓ N ↦ by simpa only [one_mul] using hmono ℓ N, fun ℓ N ↦ ?_, ?_⟩
  · linarith [hmono ℓ 1, show 0 ≤ (1 / 2 : ℝ) * (1 / (ℓ + 1 : ℝ)) by positivity]
  · calc
      ∑ k ∈ Finset.range (N + 1), (1 / ((ℓ + k : ℕ) + 1 : ℝ)) ^ 2
          ≤ ∑ _k ∈ Finset.range (N + 1), (1 / (ℓ + 1 : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              nlinarith [hmono ℓ k, show 0 ≤ 1 / ((ℓ + k : ℕ) + 1 : ℝ) by positivity]
      _ = 1 * ((N + 1 : ℝ) ^ (1 - (0 : ℝ))) * (1 / (ℓ + 1 : ℝ)) ^ 2 := by
          simp [Real.rpow_one]
  · rintro ⟨C_lin, q_lin, hlin⟩
    have hC := hlin.C_lin_pos
    have hq0 := hlin.q_lin_pos
    have hq1 := hlin.q_lin_lt_one
    let r : ℝ := 1 / q_lin - 1
    have hr : 0 < r := sub_pos.mpr (one_lt_one_div hq0 hq1)
    let n : ℕ := Nat.ceil (6 * C_lin / r ^ 2) + 2
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hceil : 6 * C_lin / r ^ 2 ≤ (n : ℝ) - 2 := by
      have h1 := Nat.le_ceil (6 * C_lin / r ^ 2)
      have h2 : (n : ℝ) = (Nat.ceil (6 * C_lin / r ^ 2) : ℝ) + 2 := by
        change ((Nat.ceil (6 * C_lin / r ^ 2) + 2 : ℕ) : ℝ) = _; push_cast; rfl
      linarith
    have hupper : (1 + r) ^ n ≤ C_lin * ((n : ℝ) + 1) := by
      have h0 := hlin.le_mul_pow 0 n
      simp only [zero_add, Nat.cast_zero, div_one, mul_one] at h0
      have hqpow_pos : 0 < q_lin ^ n := pow_pos hq0 n
      have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
      have h0' : 1 ≤ C_lin * q_lin ^ n * ((n : ℝ) + 1) := (div_le_iff₀ hn1_pos).mp h0
      have h1r : 1 + r = q_lin⁻¹ := by simp [r, one_div]
      rw [h1r, inv_pow, inv_le_iff_one_le_mul₀' hqpow_pos]
      linarith
    have hlower : C_lin * ((n : ℝ) + 1) < (1 + r) ^ n := by
      have hquad := quadratic_lower_bound_one_add_pow hr n
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
      have hmul_ceil : 6 * C_lin ≤ ((n : ℝ) - 2) * r ^ 2 := (div_le_iff₀ hr2_pos).mp hceil
      have hnr : 0 < (n : ℝ) * r := by positivity
      have hn_quad : ((n : ℝ) + 1) * ((n : ℝ) - 2) ≤ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        nlinarith [hn_real]
      have hC_bound : 6 * C_lin * ((n : ℝ) + 1) ≤ 3 * ((n : ℝ) * ((n : ℝ) - 1)) * r ^ 2 := by
        calc
          6 * C_lin * ((n : ℝ) + 1) ≤ (((n : ℝ) - 2) * r ^ 2) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hmul_ceil (by positivity)
          _ = (((n : ℝ) + 1) * ((n : ℝ) - 2)) * r ^ 2 := by ring
          _ ≤ (3 * ((n : ℝ) * ((n : ℝ) - 1))) * r ^ 2 :=
            mul_le_mul_of_nonneg_right hn_quad hr2_pos.le
      linarith
    exact hlower.not_ge hupper

end PerturbedContraction

/-! ### 3. Equivalence of Power Tail Summability and R-Linear Convergence -/

section TailSummabilityEquivalence

/-- R-linear convergence implies `m`-power tail summability for any `m > 0` with explicit constant
`(C_lin ^ m * q_lin ^ m) / (1 - q_lin ^ m)`. -/
theorem isPowerTailSummable_of_isRLinearConvergent {a : ℕ → ℝ} {C_lin q_lin m : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hm : 0 < m) (h : IsRLinearConvergent a C_lin q_lin) :
    IsPowerTailSummable a m ((C_lin ^ m * q_lin ^ m) / (1 - q_lin ^ m)) := by
  have hrpow : IsRLinearConvergent (fun ℓ ↦ a ℓ ^ m) (C_lin ^ m) (q_lin ^ m) := h.rpow ha hm
  have hCm := hrpow.C_lin_pos
  have hqm0 := hrpow.q_lin_pos
  have hqm1 := hrpow.q_lin_lt_one
  have hsub : 0 < 1 - q_lin ^ m := sub_pos.mpr hqm1
  rw [isPowerTailSummable_iff]
  refine ⟨by positivity, fun ℓ ↦ ?_⟩
  have hgeom : Summable (fun k : ℕ ↦ (C_lin ^ m * q_lin ^ m * a ℓ ^ m) * (q_lin ^ m) ^ k) :=
    (summable_geometric_of_lt_one hqm0.le hqm1).mul_left _
  have hdom : ∀ k : ℕ,
      a (ℓ + 1 + k) ^ m ≤ (C_lin ^ m * q_lin ^ m * a ℓ ^ m) * (q_lin ^ m) ^ k := fun k ↦ by
    have hstep := hrpow.le_mul_pow ℓ (k + 1)
    rw [show ℓ + 1 + k = ℓ + (k + 1) by omega]
    exact hstep.trans_eq (by rw [pow_succ]; ring)
  have hnn : ∀ k : ℕ, 0 ≤ a (ℓ + 1 + k) ^ m := fun k ↦ Real.rpow_nonneg (ha (ℓ + 1 + k)) m
  have hsum : Summable (fun k : ℕ ↦ a (ℓ + 1 + k) ^ m) := .of_nonneg_of_le hnn hdom hgeom
  refine ⟨hsum, ?_⟩
  calc
    (∑' k : ℕ, a (ℓ + 1 + k) ^ m)
        ≤ ∑' k : ℕ, (C_lin ^ m * q_lin ^ m * a ℓ ^ m) * (q_lin ^ m) ^ k :=
          hsum.tsum_le_tsum hdom hgeom
    _ = (C_lin ^ m * q_lin ^ m * a ℓ ^ m) * (1 - q_lin ^ m)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hqm0.le hqm1]
    _ = ((C_lin ^ m * q_lin ^ m) / (1 - q_lin ^ m)) * a ℓ ^ m := by ring

private lemma isRLinearConvergent_of_tail_tsum_le_one {c : ℕ → ℝ} {C₁ : ℝ}
    (hc : ∀ ℓ, 0 ≤ c ℓ) (hC₁ : 0 < C₁)
    (hsum : ∀ ℓ : ℕ, Summable (fun k : ℕ ↦ c (ℓ + 1 + k)) ∧
      (∑' k : ℕ, c (ℓ + 1 + k)) ≤ C₁ * c ℓ) :
    IsRLinearConvergent c (1 + C₁) (C₁ / (1 + C₁)) := by
  let T : ℕ → ℝ := fun ℓ ↦ ∑' k : ℕ, c (ℓ + 1 + k)
  let S : ℕ → ℝ := fun ℓ ↦ c ℓ + T ℓ
  have hT_nonneg : ∀ ℓ, 0 ≤ T ℓ := fun ℓ ↦ tsum_nonneg fun k ↦ hc (ℓ + 1 + k)
  have hT_eq : ∀ ℓ, T ℓ = S (ℓ + 1) := fun ℓ ↦ by
    change (∑' k : ℕ, c (ℓ + 1 + k)) = c (ℓ + 1) + ∑' k : ℕ, c ((ℓ + 1) + 1 + k)
    rw [(hsum ℓ).1.tsum_eq_zero_add, add_zero]
    congr 1; exact tsum_congr fun k ↦ congrArg c (by omega)
  have h1C : 0 < 1 + C₁ := by linarith
  have hq0 : 0 < C₁ / (1 + C₁) := div_pos hC₁ h1C
  have hq1 : C₁ / (1 + C₁) < 1 := (div_lt_one h1C).mpr (by linarith)
  have hS_step : ∀ ℓ, S (ℓ + 1) ≤ (C₁ / (1 + C₁)) * S ℓ := fun ℓ ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1C]
    have hbound : S (ℓ + 1) ≤ C₁ * c ℓ := by rw [← hT_eq ℓ]; exact (hsum ℓ).2
    calc
      S (ℓ + 1) * (1 + C₁) = S (ℓ + 1) + C₁ * S (ℓ + 1) := by ring
      _ ≤ C₁ * c ℓ + C₁ * T ℓ := by rw [hT_eq ℓ]; linarith
      _ = C₁ * S ℓ := by dsimp [S]; ring
  have hS_pow : ∀ ℓ n : ℕ, S (ℓ + n) ≤ (C₁ / (1 + C₁)) ^ n * S ℓ := by
    intro ℓ n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        S (ℓ + (n + 1)) = S ((ℓ + n) + 1) := by rw [add_assoc]
        _ ≤ (C₁ / (1 + C₁)) * S (ℓ + n) := hS_step (ℓ + n)
        _ ≤ (C₁ / (1 + C₁)) * ((C₁ / (1 + C₁)) ^ n * S ℓ) :=
            mul_le_mul_of_nonneg_left ih hq0.le
        _ = (C₁ / (1 + C₁)) ^ (n + 1) * S ℓ := by ring
  rw [isRLinearConvergent_iff]
  refine ⟨h1C, hq0, hq1, fun ℓ n ↦ ?_⟩
  have hc_le_S : c (ℓ + n) ≤ S (ℓ + n) := by dsimp [S]; linarith [hT_nonneg (ℓ + n)]
  have hS_le_c : S ℓ ≤ (1 + C₁) * c ℓ := by dsimp [S]; linarith [(hsum ℓ).2]
  calc
    c (ℓ + n) ≤ S (ℓ + n) := hc_le_S
    _ ≤ (C₁ / (1 + C₁)) ^ n * S ℓ := hS_pow ℓ n
    _ ≤ (C₁ / (1 + C₁)) ^ n * ((1 + C₁) * c ℓ) :=
        mul_le_mul_of_nonneg_left hS_le_c (pow_nonneg hq0.le n)
    _ = (1 + C₁) * (C₁ / (1 + C₁)) ^ n * c ℓ := by ring

/-- `m`-power tail summability implies R-linear convergence for any `m > 0` with explicit constants
`((1 + C_m) ^ (1 / m), (C_m / (1 + C_m)) ^ (1 / m))`. -/
theorem isRLinearConvergent_of_isPowerTailSummable {a : ℕ → ℝ} {m C_m : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hm : 0 < m) (h : IsPowerTailSummable a m C_m) :
    IsRLinearConvergent a ((1 + C_m) ^ (1 / m)) ((C_m / (1 + C_m)) ^ (1 / m)) := by
  rw [isPowerTailSummable_iff] at h
  obtain ⟨hC, htail⟩ := h
  have h1C : 0 < 1 + C_m := by linarith
  have hq : 0 < C_m / (1 + C_m) := div_pos hC h1C
  have hc_nonneg : ∀ ℓ, 0 ≤ a ℓ ^ m := fun ℓ ↦ Real.rpow_nonneg (ha ℓ) m
  have hlin_c : IsRLinearConvergent (fun ℓ ↦ a ℓ ^ m) (1 + C_m) (C_m / (1 + C_m)) :=
    isRLinearConvergent_of_tail_tsum_le_one hc_nonneg hC htail
  have hC_pow : ((1 + C_m) ^ (1 / m)) ^ m = 1 + C_m := by
    rw [← Real.rpow_mul h1C.le, one_div_mul_cancel hm.ne', Real.rpow_one]
  have hq_pow : ((C_m / (1 + C_m)) ^ (1 / m)) ^ m = C_m / (1 + C_m) := by
    rw [← Real.rpow_mul hq.le, one_div_mul_cancel hm.ne', Real.rpow_one]
  refine (isRLinearConvergent_rpow_iff ha (by positivity) (by positivity) hm).mp ?_
  rwa [hC_pow, hq_pow]

/-- Equivalence between `m`-power tail summability and R-linear convergence for nonnegative real
sequences and any `m > 0`. -/
theorem exists_isPowerTailSummable_iff_exists_isRLinearConvergent {a : ℕ → ℝ} {m : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hm : 0 < m) :
    (∃ C_m : ℝ, IsPowerTailSummable a m C_m) ↔
      (∃ C_lin q_lin : ℝ, IsRLinearConvergent a C_lin q_lin) :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, _, isRLinearConvergent_of_isPowerTailSummable ha hm h⟩,
    fun ⟨_, _, h⟩ ↦ ⟨_, isPowerTailSummable_of_isRLinearConvergent ha hm h⟩⟩

/-- `ℕ∞`-truncated finite-prefix tail-sum criterion: if `C₁ > 0` and on the prefix `< L` the
sequence `a` is nonnegative and satisfies `∑ k ∈ Finset.range N, a (ℓ + 1 + k) ≤ C₁ * a ℓ` whenever
`ℓ + N < L`, then `a (ℓ + n) ≤ (1 + C₁) * (C₁ / (1 + C₁)) ^ n * a ℓ` whenever `ℓ + n < L`. -/
theorem rlinear_of_tail_sum_le_enat {L : ℕ∞} {a : ℕ → ℝ} {C₁ : ℝ}
    (hC₁ : 0 < C₁)
    (ha : ∀ ℓ : ℕ, (ℓ : ℕ∞) < L → 0 ≤ a ℓ)
    (hsum : ∀ ℓ N : ℕ, ((ℓ + N : ℕ) : ℕ∞) < L →
      ∑ k ∈ Finset.range N, a (ℓ + 1 + k) ≤ C₁ * a ℓ)
    {ℓ n : ℕ} (hℓn : ((ℓ + n : ℕ) : ℕ∞) < L) :
    a (ℓ + n) ≤ (1 + C₁) * (C₁ / (1 + C₁)) ^ n * a ℓ := by
  let a' : ℕ → ℝ := truncShiftSeq L 0 a
  have ha' : ∀ m, 0 ≤ a' m := fun m ↦ by
    dsimp only [a']
    by_cases hm : ((m + 0 : ℕ) : ℕ∞) < L
    · rw [truncShiftSeq_of_lt hm]; exact ha m hm
    · rw [truncShiftSeq_of_not_lt hm]
  have hrange' : ∀ m N : ℕ, ∑ k ∈ Finset.range N, a' (m + 1 + k) ^ (1 : ℝ) ≤
      C₁ * a' m ^ (1 : ℝ) := fun m N ↦ by
    simp only [Real.rpow_one]
    by_cases hm : ((m + 0 : ℕ) : ℕ∞) < L
    · rw [show a' m = a m from truncShiftSeq_of_lt hm]
      by_cases hmN : ((m + N : ℕ) : ℕ∞) < L
      · have heq : ∑ k ∈ Finset.range N, a' (m + 1 + k) =
            ∑ k ∈ Finset.range N, a (m + 1 + k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_lt := Finset.mem_range.mp hk
            have hmk : (((m + 1 + k) + 0 : ℕ) : ℕ∞) < L :=
              (Nat.cast_le.mpr (by omega : m + 1 + k + 0 ≤ m + N)).trans_lt hmN
            exact truncShiftSeq_of_lt hmk
        rw [heq]; exact hsum m N hmN
      · cases L with
        | top => exact absurd (WithTop.coe_lt_top (m + N)) hmN
        | coe L₀ =>
          have hm_lt : m < L₀ := Nat.cast_lt.mp hm
          have hL₀_le : L₀ ≤ m + N := not_lt.mp (mt Nat.cast_lt.mpr hmN)
          let M : ℕ := L₀ - 1 - m
          have hMN : M ≤ N := by omega
          have hmM : ((m + M : ℕ) : ℕ∞) < (L₀ : ℕ∞) := by rw [Nat.cast_lt]; omega
          have htrunc : ∑ k ∈ Finset.range N, a' (m + 1 + k) =
              ∑ k ∈ Finset.range M, a (m + 1 + k) := by
            rw [← Finset.sum_subset (Finset.range_mono hMN)]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_lt := Finset.mem_range.mp hk
              have hmk : (((m + 1 + k) + 0 : ℕ) : ℕ∞) < (L₀ : ℕ∞) := by rw [Nat.cast_lt]; omega
              exact truncShiftSeq_of_lt hmk
            · intro k _ hk_not
              have hM_le := not_lt.mp (mt Finset.mem_range.mpr hk_not)
              have hnot : ¬ ((((m + 1 + k) + 0 : ℕ) : ℕ∞) < (L₀ : ℕ∞)) := by rw [Nat.cast_lt]; omega
              exact truncShiftSeq_of_not_lt hnot
          rw [htrunc]; exact hsum m M hmM
    · rw [show a' m = 0 from truncShiftSeq_of_not_lt hm, mul_zero]
      have hzero : ∑ k ∈ Finset.range N, a' (m + 1 + k) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hnot : ¬ ((((m + 1 + k) + 0 : ℕ) : ℕ∞) < L) := fun hmk ↦
            hm ((Nat.cast_lt.mpr (by omega : m + 0 < m + 1 + k + 0)).trans hmk)
          exact truncShiftSeq_of_not_lt hnot
      rw [hzero]
  have hpts : IsPowerTailSummable a' 1 C₁ :=
    (isPowerTailSummable_iff_forall_sum_range_le ha').mpr ⟨hC₁, hrange'⟩
  have hlin' : IsRLinearConvergent a' (1 + C₁) (C₁ / (1 + C₁)) := by
    simpa using isRLinearConvergent_of_isPowerTailSummable ha' one_pos hpts
  have hℓ : ((ℓ + 0 : ℕ) : ℕ∞) < L := (Nat.cast_le.mpr (by omega)).trans_lt hℓn
  have hbound := hlin'.le_mul_pow ℓ n
  rwa [show a' (ℓ + n) = a (ℓ + n) from truncShiftSeq_of_lt (by simpa using hℓn),
    show a' ℓ = a ℓ from truncShiftSeq_of_lt hℓ] at hbound

end TailSummabilityEquivalence

/-! ### 4. Rates-Equal-Complexity Sequence Criterion and Concrete Benchmarks -/

section RatesComplexity

private lemma ofReal_rpow_mul_ofReal {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    ENNReal.ofReal x ^ s * ENNReal.ofReal y = ENNReal.ofReal (x ^ s * y) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx hs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx s)]

/-- Monotonicity from single-level effort to single-sum cumulative effort in `ℝ≥0∞`. -/
theorem singleLevelRateFunctional_le_cumulativeSingleSumFunctional {t a : ℕ → ℝ} {s : ℝ}
    (ht : ∀ ℓ, 0 ≤ t ℓ) (hs : 0 ≤ s) :
    singleLevelRateFunctional t a s ≤ cumulativeSingleSumFunctional t a s := by
  rw [singleLevelRateFunctional_def, cumulativeSingleSumFunctional_def]
  refine iSup_mono fun ℓ ↦ ?_
  have hle : t ℓ ≤ ∑ ℓ' ∈ Finset.range (ℓ + 1), t ℓ' :=
    Finset.single_le_sum (fun j _ ↦ ht j) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hs)
    zero_le

/-- Monotonicity from single-sum cumulative effort to double-sum cumulative work in `ℝ≥0∞`. -/
theorem cumulativeSingleSumFunctional_le_cumulativeCostFunctional {t a : ℕ → ℝ} {s : ℝ}
    (ht : ∀ ℓ, 0 ≤ t ℓ) (hs : 0 ≤ s) :
    cumulativeSingleSumFunctional t a s ≤ cumulativeCostFunctional t a s := by
  rw [cumulativeSingleSumFunctional_def, cumulativeCostFunctional_def]
  refine iSup_mono fun ℓ ↦ ?_
  have hle : ∑ ℓ' ∈ Finset.range (ℓ + 1), t ℓ' ≤
      ∑ ℓ' ∈ Finset.range (ℓ + 1), ∑ ℓ'' ∈ Finset.range (ℓ' + 1), t ℓ'' :=
    Finset.sum_le_sum fun ℓ' _ ↦
      Finset.single_le_sum (fun j _ ↦ ht j) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ'))
  exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hs)
    zero_le

private lemma sum_range_pow_sub_le_inv_one_sub {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), θ ^ (n - k) ≤ (1 - θ)⁻¹ := by
  have hsub : 0 < 1 - θ := sub_pos.mpr hθ1
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero]
    exact (one_le_inv₀ hsub).mpr (by linarith)
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have hsplit : ∑ k ∈ Finset.range (n + 1), θ ^ (n + 1 - k) =
        (∑ k ∈ Finset.range (n + 1), θ ^ (n - k)) * θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
    rw [hsplit]
    calc
      (∑ k ∈ Finset.range (n + 1), θ ^ (n - k)) * θ + 1
          ≤ (1 - θ)⁻¹ * θ + 1 := add_le_add (mul_le_mul_of_nonneg_right ih hθ0) le_rfl
      _ = (1 - θ)⁻¹ := by field_simp [hsub.ne']; ring

/-- Upper cost-equivalence bound `M_cost(s) ≤ C_cost(s) * M(s)` in `ℝ≥0∞` under R-linear
convergence of `a`. -/
theorem cumulativeCostFunctional_le_mul_singleLevelRateFunctional {t a : ℕ → ℝ} {C₁ q s : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (ht : ∀ ℓ, 0 ≤ t ℓ)
    (hlin : IsRLinearConvergent a C₁ q) (hs : 0 < s) :
    cumulativeCostFunctional t a s ≤
      ENNReal.ofReal (costEquivalenceConstant C₁ q s) * singleLevelRateFunctional t a s := by
  have hCcost_pos : 0 < costEquivalenceConstant C₁ q s :=
    costEquivalenceConstant_pos hlin.C_lin_pos hlin.q_lin_pos hlin.q_lin_lt_one hs
  by_cases hM_top : singleLevelRateFunctional t a s = ⊤
  · rw [hM_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCcost_pos).ne']; exact le_top
  let m : ℝ := (singleLevelRateFunctional t a s).toReal
  have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
  have hofReal_m : ENNReal.ofReal m = singleLevelRateFunctional t a s :=
    ENNReal.ofReal_toReal hM_top
  have hterm_le_m : ∀ j : ℕ, (t j) ^ s * a j ≤ m := fun j ↦ by
    have hj : ENNReal.ofReal ((t j) ^ s * a j) ≤ ENNReal.ofReal m := by
      rw [← ofReal_rpow_mul_ofReal (ht j) hs.le, hofReal_m, singleLevelRateFunctional_def]
      exact le_iSup (fun k : ℕ ↦ ENNReal.ofReal (t k) ^ s * ENNReal.ofReal (a k)) j
    exact (ENNReal.ofReal_le_ofReal_iff hm_nonneg).mp hj
  rw [← hofReal_m, ← ENNReal.ofReal_mul hCcost_pos.le, cumulativeCostFunctional_def]
  refine iSup_le fun ℓ ↦ ?_
  let W : ℝ := ∑ ℓ' ∈ Finset.range (ℓ + 1), ∑ ℓ'' ∈ Finset.range (ℓ' + 1), t ℓ''
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ ht j
  rw [ofReal_rpow_mul_ofReal hW_nonneg hs.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (ha ℓ).eq_or_lt with ha0 | hapos
  · rw [← ha0, mul_zero]; positivity
  have hC₁_ge_one : 1 ≤ C₁ := by
    have h0 := hlin.le_mul_pow ℓ 0
    simp only [add_zero, pow_zero, mul_one] at h0
    exact (le_mul_iff_one_le_left hapos).mp h0
  let θ : ℝ := q ^ (1 / s)
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hlin.q_lin_pos (1 / s)
  have hθ1 : θ < 1 := Real.rpow_lt_one hlin.q_lin_pos.le hlin.q_lin_lt_one (one_div_pos.mpr hs)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hC₁_pos := hlin.C_lin_pos
  have ht_bound : ∀ j : ℕ, j ≤ ℓ →
      t j ≤ C₁ ^ (1 / s) * (m ^ (1 / s) / (a ℓ) ^ (1 / s)) * θ ^ (ℓ - j) := fun j hj ↦ by
    have hal_le : a ℓ ≤ C₁ * q ^ (ℓ - j) * a j := by
      have h1 := hlin.le_mul_pow j (ℓ - j); rwa [Nat.add_sub_of_le hj] at h1
    have haj_pos : 0 < a j := by
      by_contra hnot
      have hrhs := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hC₁_pos.le (pow_nonneg hlin.q_lin_pos.le (ℓ - j))) (not_lt.mp hnot)
      linarith
    have htj_s : t j ≤ (m / a j) ^ (1 / s) := by
      have hdiv : (t j) ^ s ≤ m / a j := (le_div_iff₀ haj_pos).mpr (hterm_le_m j)
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (ht j) s) hdiv (one_div_nonneg.mpr hs.le)
      rwa [← Real.rpow_mul (ht j), mul_one_div_cancel hs.ne', Real.rpow_one] at hrpow
    have hal_rpow : (a ℓ) ^ (1 / s) ≤ C₁ ^ (1 / s) * θ ^ (ℓ - j) * (a j) ^ (1 / s) := by
      have hrpow := Real.rpow_le_rpow hapos.le hal_le (one_div_nonneg.mpr hs.le)
      have hqn : 0 ≤ q ^ (ℓ - j) := pow_nonneg hlin.q_lin_pos.le _
      rwa [Real.mul_rpow (mul_nonneg hC₁_pos.le hqn) haj_pos.le, Real.mul_rpow hC₁_pos.le hqn,
        ← Real.rpow_natCast q (ℓ - j), ← Real.rpow_mul hlin.q_lin_pos.le,
        mul_comm ((ℓ - j : ℕ) : ℝ) (1 / s), Real.rpow_mul hlin.q_lin_pos.le,
        Real.rpow_natCast] at hrpow
    have haj_inv : ((a j) ^ (1 / s))⁻¹ ≤ C₁ ^ (1 / s) * θ ^ (ℓ - j) / (a ℓ) ^ (1 / s) := by
      have hal_s_pos : 0 < (a ℓ) ^ (1 / s) := Real.rpow_pos_of_pos hapos _
      have haj_s_pos : 0 < (a j) ^ (1 / s) := Real.rpow_pos_of_pos haj_pos _
      rw [inv_le_iff_one_le_mul₀' haj_s_pos, ← mul_div_assoc, one_le_div hal_s_pos]
      linarith
    calc
      t j ≤ (m / a j) ^ (1 / s) := htj_s
      _ = m ^ (1 / s) * ((a j) ^ (1 / s))⁻¹ := by
          rw [Real.div_rpow hm_nonneg haj_pos.le, div_eq_mul_inv]
      _ ≤ m ^ (1 / s) * (C₁ ^ (1 / s) * θ ^ (ℓ - j) / (a ℓ) ^ (1 / s)) :=
          mul_le_mul_of_nonneg_left haj_inv (Real.rpow_nonneg hm_nonneg _)
      _ = C₁ ^ (1 / s) * (m ^ (1 / s) / (a ℓ) ^ (1 / s)) * θ ^ (ℓ - j) := by ring
  let K : ℝ := C₁ ^ (1 / s) * (m ^ (1 / s) / (a ℓ) ^ (1 / s))
  have hK_nonneg : 0 ≤ K := by positivity
  have hinner : ∀ ℓ' : ℕ, ℓ' ≤ ℓ →
      ∑ ℓ'' ∈ Finset.range (ℓ' + 1), t ℓ'' ≤ K * (1 - θ)⁻¹ * θ ^ (ℓ - ℓ') := fun ℓ' hℓ' ↦ by
    calc
      ∑ ℓ'' ∈ Finset.range (ℓ' + 1), t ℓ''
          ≤ ∑ ℓ'' ∈ Finset.range (ℓ' + 1), K * θ ^ (ℓ - ℓ'') :=
            Finset.sum_le_sum fun ℓ'' hmem ↦
              ht_bound ℓ'' ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)).trans hℓ')
      _ = (K * θ ^ (ℓ - ℓ')) * ∑ ℓ'' ∈ Finset.range (ℓ' + 1), θ ^ (ℓ' - ℓ'') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ'' hmem ↦ ?_
          have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
          rw [show ℓ - ℓ'' = (ℓ - ℓ') + (ℓ' - ℓ'') by omega, pow_add]; ring
      _ ≤ (K * θ ^ (ℓ - ℓ')) * (1 - θ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_sub_le_inv_one_sub hθ0.le hθ1 ℓ') (by positivity)
      _ = K * (1 - θ)⁻¹ * θ ^ (ℓ - ℓ') := by ring
  have hW_le : W ≤ (C₁ ^ (1 / s) / (1 - θ)) ^ 2 * (m ^ (1 / s) / (a ℓ) ^ (1 / s)) := by
    have hC₁s_ge_one : 1 ≤ C₁ ^ (1 / s) := Real.one_le_rpow hC₁_ge_one (one_div_nonneg.mpr hs.le)
    have hC₁s_sq : C₁ ^ (1 / s) ≤ (C₁ ^ (1 / s)) ^ 2 := by nlinarith
    calc
      W ≤ ∑ ℓ' ∈ Finset.range (ℓ + 1), (K * (1 - θ)⁻¹) * θ ^ (ℓ - ℓ') :=
          Finset.sum_le_sum fun ℓ' hmem ↦
            hinner ℓ' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem))
      _ = (K * (1 - θ)⁻¹) * ∑ ℓ' ∈ Finset.range (ℓ + 1), θ ^ (ℓ - ℓ') := (Finset.mul_sum _ _ _).symm
      _ ≤ (K * (1 - θ)⁻¹) * (1 - θ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_sub_le_inv_one_sub hθ0.le hθ1 ℓ) (by positivity)
      _ = C₁ ^ (1 / s) * ((1 - θ)⁻¹ ^ 2 * (m ^ (1 / s) / (a ℓ) ^ (1 / s))) := by dsimp [K]; ring
      _ ≤ (C₁ ^ (1 / s)) ^ 2 * ((1 - θ)⁻¹ ^ 2 * (m ^ (1 / s) / (a ℓ) ^ (1 / s))) :=
          mul_le_mul_of_nonneg_right hC₁s_sq (by positivity)
      _ = (C₁ ^ (1 / s) / (1 - θ)) ^ 2 * (m ^ (1 / s) / (a ℓ) ^ (1 / s)) := by
          rw [div_eq_mul_inv]; ring
  have hWs_le : W ^ s ≤ costEquivalenceConstant C₁ q s * (m / a ℓ) := by
    have hrpow := Real.rpow_le_rpow hW_nonneg hW_le hs.le
    have hA_nonneg : 0 ≤ (C₁ ^ (1 / s) / (1 - θ)) ^ 2 := by positivity
    have hB_nonneg : 0 ≤ m ^ (1 / s) / (a ℓ) ^ (1 / s) := by positivity
    have hA_eq : ((C₁ ^ (1 / s) / (1 - θ)) ^ 2) ^ s = costEquivalenceConstant C₁ q s := by
      have hC₁s_nn : 0 ≤ C₁ ^ (1 / s) := Real.rpow_nonneg hC₁_pos.le _
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg hC₁s_nn h1θ.le),
        Nat.cast_two, Real.div_rpow hC₁s_nn h1θ.le, ← Real.rpow_mul hC₁_pos.le,
        show (1 / s) * (2 * s) = (2 : ℝ) by field_simp [hs.ne'], Real.rpow_two,
        costEquivalenceConstant_def]
    have hB_eq : (m ^ (1 / s) / (a ℓ) ^ (1 / s)) ^ s = m / a ℓ := by
      rw [Real.div_rpow (Real.rpow_nonneg hm_nonneg _) (Real.rpow_nonneg hapos.le _),
        ← Real.rpow_mul hm_nonneg, ← Real.rpow_mul hapos.le,
        one_div_mul_cancel hs.ne', Real.rpow_one, Real.rpow_one]
    rwa [Real.mul_rpow hA_nonneg hB_nonneg, hA_eq, hB_eq] at hrpow
  calc
    W ^ s * a ℓ ≤ (costEquivalenceConstant C₁ q s * (m / a ℓ)) * a ℓ :=
        mul_le_mul_of_nonneg_right hWs_le hapos.le
    _ = costEquivalenceConstant C₁ q s * m := by rw [mul_assoc, div_mul_cancel₀ _ hapos.ne']

/-- Full two-sided equivalence chain `M(s) ≤ M_sum(s) ≤ M_cost(s) ≤ C_cost(s) * M(s)` in `ℝ≥0∞`
for any `s > 0` under R-linear convergence of `a`. -/
theorem singleLevelRateFunctional_le_cumulativeCostFunctional_le {t a : ℕ → ℝ} {C₁ q s : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (ht : ∀ ℓ, 0 ≤ t ℓ)
    (hlin : IsRLinearConvergent a C₁ q) (hs : 0 < s) :
    singleLevelRateFunctional t a s ≤ cumulativeSingleSumFunctional t a s ∧
      cumulativeSingleSumFunctional t a s ≤ cumulativeCostFunctional t a s ∧
      cumulativeCostFunctional t a s ≤
        ENNReal.ofReal (costEquivalenceConstant C₁ q s) * singleLevelRateFunctional t a s :=
  ⟨singleLevelRateFunctional_le_cumulativeSingleSumFunctional ht hs.le,
    cumulativeSingleSumFunctional_le_cumulativeCostFunctional ht hs.le,
    cumulativeCostFunctional_le_mul_singleLevelRateFunctional ha ht hlin hs⟩

/-- Finiteness of `singleLevelRateFunctional t a s` for every `s ∈ (0, rateThreshold C₂ q]` when
`a` is R-linearly convergent with factor `q` and `t (ℓ + 1) ≤ C₂ * t ℓ`. -/
theorem singleLevelRateFunctional_lt_top_of_mem_Ioc_rateThreshold {t a : ℕ → ℝ} {C₁ q C₂ s : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (ht : ∀ ℓ, 0 ≤ t ℓ)
    (hlin : IsRLinearConvergent a C₁ q) (hC₂ : 0 < C₂) (ht_step : ∀ ℓ, t (ℓ + 1) ≤ C₂ * t ℓ)
    (hs : s ∈ Set.Ioc 0 (rateThreshold C₂ q)) :
    singleLevelRateFunctional t a s < ⊤ := by
  obtain ⟨hs_pos, hs_le⟩ := hs
  have ht_pow : ∀ ℓ : ℕ, t ℓ ≤ C₂ ^ ℓ * t 0 := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      calc
        t (ℓ + 1) ≤ C₂ * t ℓ := ht_step ℓ
        _ ≤ C₂ * (C₂ ^ ℓ * t 0) := mul_le_mul_of_nonneg_left ih hC₂.le
        _ = C₂ ^ (ℓ + 1) * t 0 := by ring
  have hprod_le_one : C₂ ^ s * q ≤ 1 := by
    rw [rateThreshold_def] at hs_le
    split_ifs at hs_le with hle
    · calc
        C₂ ^ s * q ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hC₂.le hle hs_pos.le)
          hlin.q_lin_lt_one.le hlin.q_lin_pos.le zero_le_one
        _ = 1 := one_mul 1
    · have hlog_pos : 0 < Real.log C₂ := Real.log_pos (lt_of_not_ge hle)
      have hlog_le : Real.log C₂ * s ≤ Real.log (1 / q) := by
        rw [mul_comm]; exact (le_div_iff₀ hlog_pos).mp hs_le
      have hC₂s : C₂ ^ s ≤ 1 / q := by
        rw [Real.rpow_def_of_pos hC₂, ← Real.exp_log (one_div_pos.mpr hlin.q_lin_pos)]
        exact Real.exp_le_exp.mpr hlog_le
      calc
        C₂ ^ s * q ≤ (1 / q) * q := mul_le_mul_of_nonneg_right hC₂s hlin.q_lin_pos.le
        _ = 1 := one_div_mul_cancel hlin.q_lin_pos.ne'
  have hprod_nonneg : 0 ≤ C₂ ^ s * q :=
    mul_nonneg (Real.rpow_nonneg hC₂.le s) hlin.q_lin_pos.le
  have hC₁_pos := hlin.C_lin_pos
  have hq_pos := hlin.q_lin_pos
  have ht0 := ht 0
  have hsup_le : singleLevelRateFunctional t a s ≤ ENNReal.ofReal (C₁ * (t 0) ^ s * a 0) := by
    rw [singleLevelRateFunctional_def]
    refine iSup_le fun ℓ ↦ ?_
    rw [ofReal_rpow_mul_ofReal (ht ℓ) hs_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hts : (t ℓ) ^ s ≤ (C₂ ^ s) ^ ℓ * (t 0) ^ s := by
      calc
        (t ℓ) ^ s ≤ (C₂ ^ ℓ * t 0) ^ s := Real.rpow_le_rpow (ht ℓ) (ht_pow ℓ) hs_pos.le
        _ = (C₂ ^ ℓ) ^ s * (t 0) ^ s := Real.mul_rpow (pow_nonneg hC₂.le ℓ) ht0
        _ = (C₂ ^ s) ^ ℓ * (t 0) ^ s := by
            rw [← Real.rpow_natCast C₂ ℓ, ← Real.rpow_mul hC₂.le, mul_comm (ℓ : ℝ) s,
              Real.rpow_mul hC₂.le, Real.rpow_natCast]
    have hal : a ℓ ≤ C₁ * q ^ ℓ * a 0 := by simpa using hlin.le_mul_pow 0 ℓ
    calc
      (t ℓ) ^ s * a ℓ ≤ ((C₂ ^ s) ^ ℓ * (t 0) ^ s) * (C₁ * q ^ ℓ * a 0) :=
          mul_le_mul hts hal (ha ℓ) (by positivity)
      _ = (C₂ ^ s * q) ^ ℓ * (C₁ * (t 0) ^ s * a 0) := by rw [mul_pow]; ring
      _ ≤ 1 * (C₁ * (t 0) ^ s * a 0) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hprod_nonneg hprod_le_one)
            (mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg ht0 s)) (ha 0))
      _ = C₁ * (t 0) ^ s * a 0 := one_mul _
  exact hsup_le.trans_lt ENNReal.ofReal_lt_top

/-- Existence of a positive rate threshold `s₀ > 0` (given explicitly by `rateThreshold C₂ q`,
depending only on `C₂` and `q`) such that `singleLevelRateFunctional t a s < ⊤` for all
`s ∈ (0, s₀]`. -/
theorem exists_rate_threshold_singleLevelRateFunctional_lt_top {t a : ℕ → ℝ} {C₁ q C₂ : ℝ}
    (ha : ∀ ℓ, 0 ≤ a ℓ) (ht : ∀ ℓ, 0 ≤ t ℓ)
    (hlin : IsRLinearConvergent a C₁ q) (hC₂ : 0 < C₂) (ht_step : ∀ ℓ, t (ℓ + 1) ≤ C₂ * t ℓ) :
    ∃ s₀ > 0, ∀ s ∈ Set.Ioc 0 s₀, singleLevelRateFunctional t a s < ⊤ :=
  ⟨rateThreshold C₂ q, rateThreshold_pos C₂ hlin.q_lin_pos hlin.q_lin_lt_one,
    fun _ hs ↦ singleLevelRateFunctional_lt_top_of_mem_Ioc_rateThreshold ha ht hlin hC₂ ht_step hs⟩

/-- Benchmark: every geometric sequence `fun ℓ ↦ c * r ^ ℓ` (`r ∈ (0, 1)`) is R-linearly
convergent with `(1, r)`. -/
theorem isRLinearConvergent_geometric_pow (c : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsRLinearConvergent (fun ℓ ↦ c * r ^ ℓ) 1 r := by
  rw [isRLinearConvergent_iff]
  exact ⟨one_pos, hr.1, hr.2, fun ℓ n ↦ le_of_eq (by rw [pow_add]; ring)⟩

/-- Sharpness benchmark at the critical rate `s₀ = rateThreshold 2 (1 / 2) = 1`: for dyadic mesh
growth `t ℓ = 2 ^ ℓ` and dyadic contraction `a ℓ = (1 / 2) ^ ℓ`, the single-level rate functional
equals `1`. -/
theorem singleLevelRateFunctional_dyadic_eq_one :
    singleLevelRateFunctional (fun ℓ ↦ (2 : ℝ) ^ ℓ) (fun ℓ ↦ (1 / 2 : ℝ) ^ ℓ) 1 = 1 := by
  rw [singleLevelRateFunctional_def]
  have hterm : ∀ ℓ : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ℓ) ^ (1 : ℝ) * ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) = 1 := fun ℓ ↦ by
    rw [ofReal_rpow_mul_ofReal (by positivity) zero_le_one, Real.rpow_one, ← mul_pow]; norm_num
  simp only [hterm, iSup_const]

/-- Sharpness benchmark above the critical rate `s₀ = 1`: for every `s > 1`, the dyadic single-level
rate functional `singleLevelRateFunctional (fun ℓ ↦ 2 ^ ℓ) (fun ℓ ↦ (1 / 2) ^ ℓ) s` diverges to
`⊤`. -/
theorem singleLevelRateFunctional_dyadic_eq_top_of_one_lt {s : ℝ} (hs : 1 < s) :
    singleLevelRateFunctional (fun ℓ ↦ (2 : ℝ) ^ ℓ) (fun ℓ ↦ (1 / 2 : ℝ) ^ ℓ) s = ⊤ := by
  by_contra hne
  let B : ℝ :=
    (singleLevelRateFunctional (fun ℓ ↦ (2 : ℝ) ^ ℓ) (fun ℓ ↦ (1 / 2 : ℝ) ^ ℓ) s).toReal
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have hofReal_B : ENNReal.ofReal B =
      singleLevelRateFunctional (fun ℓ ↦ (2 : ℝ) ^ ℓ) (fun ℓ ↦ (1 / 2 : ℝ) ^ ℓ) s :=
    ENNReal.ofReal_toReal hne
  have hs_pos : 0 < s := zero_lt_one.trans hs
  let ρ : ℝ := (2 : ℝ) ^ s * (1 / 2)
  have hρ_gt : 1 < ρ := by
    have h2s : (2 : ℝ) < (2 : ℝ) ^ s := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hs
    dsimp [ρ]; linarith
  let d : ℝ := ρ - 1
  have hd_pos : 0 < d := sub_pos.mpr hρ_gt
  have hbernoulli : ∀ ℓ : ℕ, 1 + (ℓ : ℝ) * d ≤ ρ ^ ℓ := by
    intro ℓ
    rw [show ρ = 1 + d by dsimp [d]; ring]
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [pow_succ]
      have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + d)
      have hstep : 1 + ((ℓ + 1 : ℕ) : ℝ) * d ≤ (1 + (ℓ : ℝ) * d) * (1 + d) := by
        push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) (sq_nonneg d)]
      exact hstep.trans hmul
  let ℓ₀ : ℕ := Nat.ceil (B / d) + 1
  have hbound : ρ ^ ℓ₀ ≤ B := by
    have hle : ENNReal.ofReal (ρ ^ ℓ₀) ≤ ENNReal.ofReal B := by
      rw [hofReal_B, singleLevelRateFunctional_def]
      have hterm : ENNReal.ofReal (ρ ^ ℓ₀) =
          ENNReal.ofReal ((2 : ℝ) ^ ℓ₀) ^ s * ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ₀) := by
        rw [ofReal_rpow_mul_ofReal (by positivity) hs_pos.le]
        congr 1; dsimp [ρ]
        rw [mul_pow, ← Real.rpow_natCast (2 : ℝ) ℓ₀, ← Real.rpow_mul (by norm_num),
          mul_comm (ℓ₀ : ℝ) s, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [hterm]
      exact le_iSup
        (fun ℓ : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ℓ) ^ s * ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ)) ℓ₀
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hle
  have hceil : B < (ℓ₀ : ℝ) * d := by
    rw [← div_lt_iff₀ hd_pos]
    have h2 : (Nat.ceil (B / d) : ℝ) < (ℓ₀ : ℝ) := by
      change _ < ((Nat.ceil (B / d) + 1 : ℕ) : ℝ); push_cast; linarith
    exact (Nat.le_ceil (B / d)).trans_lt h2
  linarith [hbernoulli ℓ₀]

end RatesComplexity

end FiniteElement
