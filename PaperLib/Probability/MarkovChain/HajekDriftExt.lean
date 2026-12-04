module

public import PaperLib.Probability.MarkovChain.FosterDrift
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Probability.Kernel.Invariance

/-!
# Hajek Exponential Drift and Periodic Chain Bridges

This module establishes three foundational components for discrete-time Markov chains:

1. **Elementary exponential Taylor bound (`Real`)**:
   - `Real.exp_le_one_add_add_sq`: for `|u| ≤ 1`,
     `Real.exp u ≤ 1 + u + (Real.exp 1 - 2) * u ^ 2`.

2. **Hajek (1982, Theorem 2.3) stationary exponential and polynomial moment bounds
   (`ProbabilityTheory.Kernel`)**:
   For a countable-state Markov kernel `κ` with invariant probability measure `π`, nonnegative
   Lyapunov function `V`, bounded jump size `|V y - V x| ≤ Z` on positive-probability transitions,
   and exterior negative drift `(∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀` on `{x | a < V x}`
   (with `0 < Z`, `ε₀ ≤ Z`), for any `η > 0` with `η * Z ≤ 1` and
   `η * Z ^ 2 * (Real.exp 1 - 2) < ε₀`, the contraction factor
   `hajekRho Z ε₀ η = 1 - ε₀ * η + Z ^ 2 * (Real.exp 1 - 2) * η ^ 2` lies in `(0, 1)`, the
   exponential moment `∑' x, π.real {x} * Real.exp (η * V x)` is summable and bounded by
   `Real.exp (η * (a + Z)) / (1 - hajekRho Z ε₀ η)` (via
   `ProbabilityTheory.Kernel.tsum_mul_le_of_foster_invariant`), the second moment is bounded by
   `2 / (η ^ 2 * (1 - hajekRho Z ε₀ η)) * Real.exp (η * (a + Z))`, and all polynomial moments
   `∑' x, π.real {x} * V x ^ p` (`p : ℕ`) are summable.

3. **Cesàro stationary measure and `T`-step cycle bridge (`ProbabilityTheory.Kernel`)**:
   For any `1 ≤ T` and `(κ ^ T)`-invariant measure `πT`, the Cesàro average
   `cesaroInvariantMeasure κ T πT = ((T : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range T, ((κ ^ j) ∘ₘ πT)` is
   `κ`-invariant, preserves probability normalization, satisfies the linear Bochner integral
   averaging identity, and yields global positive recurrence `∀ x, κ.IsPositiveRecurrent x` when
   `κ` is `Measure.count`-irreducible.

## Main declarations

* `Real.exp_le_one_add_add_sq`.
* `ProbabilityTheory.Kernel.hajekRho`, `ProbabilityTheory.Kernel.hajekRho_def`,
  `ProbabilityTheory.Kernel.hajekRho_pos`, `ProbabilityTheory.Kernel.hajekRho_lt_one`,
  `ProbabilityTheory.Kernel.hajek_drift_le_jump`,
  `ProbabilityTheory.Kernel.hajek_stationary_exp_moment_le`,
  `ProbabilityTheory.Kernel.hajek_stationary_sq_moment_le`,
  `ProbabilityTheory.Kernel.hajek_stationary_pow_summable`,
  `ProbabilityTheory.Kernel.hajek_stationary_exp_moment_le_of_exists_gt`,
  `ProbabilityTheory.Kernel.hajek_stationary_sq_moment_le_of_exists_gt`,
  `ProbabilityTheory.Kernel.hajek_stationary_pow_summable_of_exists_gt`.
* `ProbabilityTheory.Kernel.cesaroInvariantMeasure`,
  `ProbabilityTheory.Kernel.cesaroInvariantMeasure_def`,
  `ProbabilityTheory.Kernel.cesaroInvariantMeasure_apply`,
  `ProbabilityTheory.Kernel.isProbabilityMeasure_cesaroInvariantMeasure`,
  `ProbabilityTheory.Kernel.invariant_cesaroInvariantMeasure`,
  `ProbabilityTheory.Kernel.integrable_cesaroInvariantMeasure_iff`,
  `ProbabilityTheory.Kernel.integral_cesaroInvariantMeasure`,
  `ProbabilityTheory.Kernel.integral_cesaroInvariantMeasure_of_forall`,
  `ProbabilityTheory.Kernel.integral_cesaroInvariantMeasure_of_bdd`,
  `ProbabilityTheory.Kernel.lintegral_cesaroInvariantMeasure`,
  `ProbabilityTheory.Kernel.isPositiveRecurrent_of_pow_of_isIrreducible`,
  `ProbabilityTheory.Kernel.existsUnique_invariant_probabilityMeasure_of_pow_of_isIrreducible`.
* `ProbabilityTheory.Kernel.exists_counterexample_hajek_without_drift_le_jump`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Nat Topology

/-! ### 1. Exponential Taylor bounds -/

namespace Real

/-- For `|u| ≤ 1`, the real exponential satisfies Hajek's quadratic Taylor bound
`Real.exp u ≤ 1 + u + (Real.exp 1 - 2) * u ^ 2`. -/
public theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + (Real.exp 1 - 2) * u ^ 2 := by
  have hs_u : HasSum (fun n : ℕ ↦ u ^ n / (n ! : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hs_one : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ n / (n ! : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp 1
  have hs_u2 : HasSum (fun n : ℕ ↦ u ^ (n + 2) / ((n + 2)! : ℝ)) (Real.exp u - 1 - u) := by
    have h2 := (hasSum_nat_add_iff' 2).2 hs_u
    simpa [Finset.sum_range_succ, sub_sub] using h2
  have hs_one2 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 2)! : ℝ)) (Real.exp 1 - 2) := by
    have h2 := (hasSum_nat_add_iff' 2).2 hs_one
    simpa [Finset.sum_range_succ, show (1 : ℝ) + 1 = 2 by norm_num] using h2
  have hs_rhs : HasSum (fun n : ℕ ↦ u ^ 2 * ((1 : ℝ) / ((n + 2)! : ℝ)))
      ((Real.exp 1 - 2) * u ^ 2) := by
    rw [mul_comm]
    exact hs_one2.mul_left (u ^ 2)
  have hterm (n : ℕ) :
      u ^ (n + 2) / ((n + 2)! : ℝ) ≤ u ^ 2 * ((1 : ℝ) / ((n + 2)! : ℝ)) := by
    have hfac : (0 : ℝ) < ((n + 2)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hun : |u| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hpow : u ^ (n + 2) ≤ u ^ 2 := by
      calc u ^ (n + 2) ≤ |u ^ (n + 2)| := le_abs_self _
        _ = |u| ^ 2 * |u| ^ n := by rw [abs_pow, pow_add, mul_comm]
        _ ≤ |u| ^ 2 * 1 := mul_le_mul_of_nonneg_left hun (sq_nonneg _)
        _ = u ^ 2 := by rw [mul_one, sq_abs]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hpow hfac.le
  have hle := hasSum_le hterm hs_u2 hs_rhs
  linarith

end Real

namespace ProbabilityTheory.Kernel

/-! ### 2. Hajek (1982, Theorem 2.3) stationary exponential & polynomial moment bounds -/

section HajekDrift

/-- Contraction factor `ρ = 1 - ε₀ * η + Z ^ 2 * (Real.exp 1 - 2) * η ^ 2` in Hajek's
exponential drift bound. -/
@[expose] public noncomputable def hajekRho (Z ε₀ η : ℝ) : ℝ :=
  1 - ε₀ * η + Z ^ 2 * (Real.exp 1 - 2) * η ^ 2

/-- Definitional expansion of `ProbabilityTheory.Kernel.hajekRho`. -/
public theorem hajekRho_def (Z ε₀ η : ℝ) :
    hajekRho Z ε₀ η = 1 - ε₀ * η + Z ^ 2 * (Real.exp 1 - 2) * η ^ 2 := rfl

/-- Positivity of Hajek's contraction factor `hajekRho Z ε₀ η`. -/
public theorem hajekRho_pos {Z ε₀ η : ℝ} (hZ : 0 < Z) (hεZ : ε₀ ≤ Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) : 0 < hajekRho Z ε₀ η := by
  rw [hajekRho_def]
  have h1 : ε₀ * η ≤ 1 := by nlinarith
  have h2 : 0 < Z ^ 2 * (Real.exp 1 - 2) * η ^ 2 := by
    have he2 : 0 < Real.exp 1 - 2 := sub_pos.mpr Real.exp_one_gt_two
    positivity
  linarith

/-- Strict contraction `hajekRho Z ε₀ η < 1` under `η * Z ^ 2 * (Real.exp 1 - 2) < ε₀`. -/
public theorem hajekRho_lt_one {Z ε₀ η : ℝ} (hη0 : 0 < η)
    (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀) :
    hajekRho Z ε₀ η < 1 := by
  rw [hajekRho_def]
  nlinarith

private lemma summable_measureReal_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] :
    Summable fun y : S ↦ μ.real {y} := by
  have h1 : ∑' y : S, μ {y} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  exact ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)

private lemma tsum_measureReal_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] :
    ∑' y : S, μ.real {y} = 1 := by
  have h1 : ∑' y : S, μ {y} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs := summable_measureReal_singleton μ
  refine ENNReal.ofReal_eq_one.mp ?_
  simp_rw [Measure.real_def]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hs]
  exact (tsum_congr fun y ↦ ENNReal.ofReal_toReal (measure_ne_top μ {y})).trans h1

private lemma summable_kernel_real_mul_lyapunov {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x) {Z : ℝ}
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z) (x : S) :
    Summable fun y ↦ (κ x).real {y} * V y := by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hV0 y)) (fun y ↦ ?_)
    ((summable_measureReal_singleton (κ x)).mul_right (V x + Z))
  by_cases hy : (κ x).real {y} = 0
  · simp [hy]
  · have hVy : V y ≤ V x + Z := by linarith [(abs_sub_le_iff.1 (hjump x y hy)).1]
    exact mul_le_mul_of_nonneg_left hVy ENNReal.toReal_nonneg

private lemma summable_kernel_real_mul_exp {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} {Z η : ℝ} (hη0 : 0 < η)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z) (x : S) :
    Summable fun y ↦ (κ x).real {y} * Real.exp (η * V y) := by
  refine Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (fun y ↦ ?_)
    ((summable_measureReal_singleton (κ x)).mul_right (Real.exp (η * (V x + Z))))
  by_cases hy : (κ x).real {y} = 0
  · simp [hy]
  · have hVy : V y ≤ V x + Z := by linarith [(abs_sub_le_iff.1 (hjump x y hy)).1]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVy hη0.le)) ENNReal.toReal_nonneg

/-- Whenever the superlevel set `{x | a < V x}` is nonempty, the bounded-jump condition and
exterior negative drift `-ε₀` force `ε₀ ≤ Z`. -/
public theorem hajek_drift_le_jump {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x) {a Z ε₀ : ℝ}
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀)
    (hne : ∃ x, a < V x) : ε₀ ≤ Z := by
  obtain ⟨x, hx⟩ := hne
  have hsV := summable_kernel_real_mul_lyapunov κ hV0 hjump x
  have hsp := summable_measureReal_singleton (κ x)
  have hlow (y : S) : -(Z * (κ x).real {y}) ≤ (κ x).real {y} * V y - (κ x).real {y} * V x := by
    by_cases hy : (κ x).real {y} = 0
    · simp [hy]
    · have hVy : -Z ≤ V y - V x := by linarith [(abs_sub_le_iff.1 (hjump x y hy)).2]
      have hnn : 0 ≤ (κ x).real {y} := ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hVy hnn
      linarith
  have hsum_low : -Z ≤ (∑' y, (κ x).real {y} * V y) - V x := by
    have h1 := ((hsp.mul_left Z).neg).tsum_le_tsum hlow (hsV.sub (hsp.mul_right (V x)))
    rw [tsum_neg, tsum_mul_left, hsV.tsum_sub (hsp.mul_right (V x)), tsum_mul_right,
      tsum_measureReal_singleton (κ x), mul_one, one_mul] at h1
    exact h1
  linarith [hdrift x hx]

private lemma hajek_pointwise_exp_drift {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hεZ : ε₀ ≤ Z) (hη0 : 0 < η) (hηZ : η * Z ≤ 1)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀) (x : S) :
    (1 - hajekRho Z ε₀ η) * Real.exp (η * V x) +
        ∑' y, (κ x).real {y} * Real.exp (η * V y) ≤
      Real.exp (η * V x) + Real.exp (η * (a + Z)) := by
  set ρ := hajekRho Z ε₀ η
  have hWsumm := summable_kernel_real_mul_exp κ hη0 hjump x
  by_cases hx : V x ≤ a
  · have hrho_pos : 0 < ρ := hajekRho_pos hZ hεZ hη0 hηZ
    have hleft : (1 - ρ) * Real.exp (η * V x) ≤ Real.exp (η * V x) := by
      nlinarith [Real.exp_pos (η * V x)]
    have hpt (y : S) : (κ x).real {y} * Real.exp (η * V y) ≤
        (κ x).real {y} * Real.exp (η * (a + Z)) := by
      by_cases hy : (κ x).real {y} = 0
      · simp [hy]
      · have hVy : V y ≤ a + Z := by linarith [(abs_sub_le_iff.1 (hjump x y hy)).1]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVy hη0.le)) ENNReal.toReal_nonneg
    have hright : ∑' y, (κ x).real {y} * Real.exp (η * V y) ≤ Real.exp (η * (a + Z)) := by
      have hs := hWsumm.tsum_le_tsum hpt
        ((summable_measureReal_singleton (κ x)).mul_right (Real.exp (η * (a + Z))))
      rwa [tsum_mul_right, tsum_measureReal_singleton (κ x), one_mul] at hs
    exact add_le_add hleft hright
  · have hx' : a < V x := lt_of_not_ge hx
    have hVsumm := summable_kernel_real_mul_lyapunov κ hV0 hjump x
    have hsp := summable_measureReal_singleton (κ x)
    let C : ℝ := 1 - η * V x + Z ^ 2 * (Real.exp 1 - 2) * η ^ 2
    have hpt (y : S) :
        ((κ x).real {y} * Real.exp (η * V y)) * Real.exp (-(η * V x)) ≤
          (κ x).real {y} * C + η * ((κ x).real {y} * V y) := by
      have hexp_eq : Real.exp (η * V y) * Real.exp (-(η * V x)) = Real.exp (η * (V y - V x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hexp_eq]
      by_cases hy : (κ x).real {y} = 0
      · simp [hy]
      · have hyx : |V y - V x| ≤ Z := hjump x y hy
        have hu : |η * (V y - V x)| ≤ 1 := by
          rw [abs_mul, abs_of_pos hη0]
          exact (mul_le_mul_of_nonneg_left hyx hη0.le).trans hηZ
        have hexp := Real.exp_le_one_add_add_sq hu
        have he2 : 0 < Real.exp 1 - 2 := sub_pos.mpr Real.exp_one_gt_two
        have hsq : (η * (V y - V x)) ^ 2 ≤ Z ^ 2 * η ^ 2 := by
          rw [mul_pow, mul_comm (η ^ 2)]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr (by rwa [abs_of_pos hZ])) (sq_nonneg η)
        have hle : Real.exp (η * (V y - V x)) ≤
            1 + η * (V y - V x) + Z ^ 2 * (Real.exp 1 - 2) * η ^ 2 := by nlinarith
        have hnn : 0 ≤ (κ x).real {y} := ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_left hle hnn
        refine hmul.trans_eq ?_
        dsimp only [C]
        ring
    have hsum_le :
        (∑' y, (κ x).real {y} * Real.exp (η * V y)) * Real.exp (-(η * V x)) ≤ ρ := by
      have hs_lhs := hWsumm.mul_right (Real.exp (-(η * V x)))
      have hs_rhs := (hsp.mul_right C).add (hVsumm.mul_left η)
      have hts := hs_lhs.tsum_le_tsum hpt hs_rhs
      rw [tsum_mul_right, (hsp.mul_right C).tsum_add (hVsumm.mul_left η),
        tsum_mul_right, tsum_measureReal_singleton (κ x), one_mul, tsum_mul_left] at hts
      have hd : η * ((∑' y, (κ x).real {y} * V y) - V x) ≤ η * (-ε₀) :=
        mul_le_mul_of_nonneg_left (hdrift x hx') hη0.le
      dsimp only [ρ]
      rw [hajekRho_def]
      dsimp only [C] at hts
      linarith
    have hstep : ∑' y, (κ x).real {y} * Real.exp (η * V y) ≤ ρ * Real.exp (η * V x) := by
      have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos (η * V x)).le
      have hcancel : Real.exp (-(η * V x)) * Real.exp (η * V x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rwa [mul_assoc, hcancel, mul_one] at hmul
    have h1 : (1 - ρ) * Real.exp (η * V x) +
        ∑' y, (κ x).real {y} * Real.exp (η * V y) ≤ Real.exp (η * V x) := by linarith
    exact h1.trans (le_add_of_nonneg_right (Real.exp_pos (η * (a + Z))).le)

/-- **Hajek's (1982, Theorem 2.3) stationary exponential moment bound.**
For a countable-state Markov kernel `κ` with invariant probability measure `π`, nonnegative
Lyapunov function `V`, bounded jumps `|V y - V x| ≤ Z` on positive-probability steps, and
exterior negative drift `-ε₀` on `{x | a < V x}` (`0 < Z`, `ε₀ ≤ Z`), for any `η > 0` with
`η * Z ≤ 1` and `η * Z ^ 2 * (Real.exp 1 - 2) < ε₀`, `fun x ↦ π.real {x} * Real.exp (η * V x)`
is summable with sum at most `Real.exp (η * (a + Z)) / (1 - hajekRho Z ε₀ η)`. -/
public theorem hajek_stationary_exp_moment_le {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hεZ : ε₀ ≤ Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀) :
    Summable (fun x ↦ π.real {x} * Real.exp (η * V x)) ∧
      ∑' x, π.real {x} * Real.exp (η * V x) ≤
        Real.exp (η * (a + Z)) / (1 - hajekRho Z ε₀ η) := by
  set ρ := hajekRho Z ε₀ η
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (hajekRho_lt_one hη0 hη_drift)
  have hfoster := tsum_mul_le_of_foster_invariant κ hπ
    (f := fun x ↦ (1 - ρ) * Real.exp (η * V x))
    (c := fun _ ↦ Real.exp (η * (a + Z)))
    (V := fun x ↦ Real.exp (η * V x))
    (fun x ↦ mul_nonneg h1ρ.le (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun x ↦ summable_kernel_real_mul_exp κ hη0 hjump x)
    (fun x ↦ hajek_pointwise_exp_drift κ hV0 hZ hεZ hη0 hηZ hjump hdrift x)
    ((summable_measureReal_singleton π).mul_right (Real.exp (η * (a + Z))))
  have hsumm : Summable (fun x ↦ π.real {x} * Real.exp (η * V x)) := by
    have hcongr : (fun x ↦ (1 - ρ)⁻¹ * (π.real {x} * ((1 - ρ) * Real.exp (η * V x)))) =
        fun x ↦ π.real {x} * Real.exp (η * V x) := by
      ext x
      field_simp [h1ρ.ne']
    rw [← hcongr]
    exact hfoster.1.mul_left (1 - ρ)⁻¹
  refine ⟨hsumm, ?_⟩
  have hle : (1 - ρ) * ∑' x, π.real {x} * Real.exp (η * V x) ≤ Real.exp (η * (a + Z)) := by
    have h2 := hfoster.2
    rw [tsum_mul_right, tsum_measureReal_singleton π, one_mul] at h2
    have hrew : (fun x ↦ π.real {x} * ((1 - ρ) * Real.exp (η * V x))) =
        fun x ↦ (1 - ρ) * (π.real {x} * Real.exp (η * V x)) := by
      ext x; ring
    rwa [hrew, tsum_mul_left] at h2
  exact (le_div_iff₀' h1ρ).mpr hle

/-- **Hajek's stationary second-moment bound.** Under the hypotheses of
`hajek_stationary_exp_moment_le`, `fun x ↦ π.real {x} * V x ^ 2` is summable with sum at most
`2 / (η ^ 2 * (1 - hajekRho Z ε₀ η)) * Real.exp (η * (a + Z))`. -/
public theorem hajek_stationary_sq_moment_le {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hεZ : ε₀ ≤ Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀) :
    Summable (fun x ↦ π.real {x} * V x ^ 2) ∧
      ∑' x, π.real {x} * V x ^ 2 ≤
        2 / (η ^ 2 * (1 - hajekRho Z ε₀ η)) * Real.exp (η * (a + Z)) := by
  obtain ⟨hexp_summ, hexp_le⟩ := hajek_stationary_exp_moment_le κ hπ hV0 hZ hεZ hη0 hηZ
    hη_drift hjump hdrift
  have hpt (x : S) : π.real {x} * V x ^ 2 ≤
      (2 / η ^ 2) * (π.real {x} * Real.exp (η * V x)) := by
    have hηV : 0 ≤ η * V x := mul_nonneg hη0.le (hV0 x)
    have hquad := Real.quadratic_le_exp_of_nonneg hηV
    have hsq : (η * V x) ^ 2 / 2 ≤ Real.exp (η * V x) := by linarith
    have hVsq : V x ^ 2 ≤ (2 / η ^ 2) * Real.exp (η * V x) := by
      have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 / η ^ 2 by positivity)
      have heq : (2 / η ^ 2) * ((η * V x) ^ 2 / 2) = V x ^ 2 := by
        field_simp [hη0.ne']
      rwa [heq] at hmul
    have hnn : 0 ≤ π.real {x} := ENNReal.toReal_nonneg
    have hmul := mul_le_mul_of_nonneg_left hVsq hnn
    linarith
  have hsq_summ : Summable (fun x ↦ π.real {x} * V x ^ 2) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hpt
      (hexp_summ.mul_left (2 / η ^ 2))
  refine ⟨hsq_summ, ?_⟩
  have hts := hsq_summ.tsum_le_tsum hpt (hexp_summ.mul_left (2 / η ^ 2))
  rw [tsum_mul_left] at hts
  have hscaled := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ 2 / η ^ 2 by positivity)
  have h1ρ : 1 - hajekRho Z ε₀ η ≠ 0 := (sub_pos.mpr (hajekRho_lt_one hη0 hη_drift)).ne'
  have hrhs : (2 / η ^ 2) * (Real.exp (η * (a + Z)) / (1 - hajekRho Z ε₀ η)) =
      2 / (η ^ 2 * (1 - hajekRho Z ε₀ η)) * Real.exp (η * (a + Z)) := by
    field_simp [hη0.ne', h1ρ]
  exact hts.trans (hscaled.trans_eq hrhs)

/-- **Hajek's stationary polynomial moment summability.** Under the hypotheses of
`hajek_stationary_exp_moment_le`, `fun x ↦ π.real {x} * V x ^ p` is summable for every `p : ℕ`. -/
public theorem hajek_stationary_pow_summable {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hεZ : ε₀ ≤ Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀)
    (p : ℕ) :
    Summable (fun x ↦ π.real {x} * V x ^ p) := by
  obtain ⟨hexp_summ, -⟩ := hajek_stationary_exp_moment_le κ hπ hV0 hZ hεZ hη0 hηZ
    hη_drift hjump hdrift
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hV0 x) p)) (fun x ↦ ?_)
    (hexp_summ.mul_left ((p ! : ℝ) / η ^ p))
  have hpow := Real.pow_div_factorial_le_exp (x := η * V x) (mul_nonneg hη0.le (hV0 x)) p
  have hVp : V x ^ p ≤ ((p ! : ℝ) / η ^ p) * Real.exp (η * V x) := by
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show (0 : ℝ) ≤ (p ! : ℝ) / η ^ p by positivity)
    have heq : ((p ! : ℝ) / η ^ p) * ((η * V x) ^ p / (p ! : ℝ)) = V x ^ p := by
      have hfac_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      rw [mul_pow]
      field_simp [hη0.ne', hfac_ne]
    rwa [heq] at hmul
  have hnn : 0 ≤ π.real {x} := ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonneg_left hVp hnn
  linarith

/-- Nonempty-superlevel variant of `hajek_stationary_exp_moment_le` inferring `ε₀ ≤ Z` from
`∃ x, a < V x` via `hajek_drift_le_jump`. -/
theorem hajek_stationary_exp_moment_le_of_exists_gt {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀)
    (hne : ∃ x, a < V x) :
    Summable (fun x ↦ π.real {x} * Real.exp (η * V x)) ∧
      ∑' x, π.real {x} * Real.exp (η * V x) ≤
        Real.exp (η * (a + Z)) / (1 - hajekRho Z ε₀ η) :=
  hajek_stationary_exp_moment_le κ hπ hV0 hZ
    (hajek_drift_le_jump κ hV0 hjump hdrift hne) hη0 hηZ hη_drift hjump hdrift

/-- Nonempty-superlevel variant of `hajek_stationary_sq_moment_le` inferring `ε₀ ≤ Z` from
`∃ x, a < V x` via `hajek_drift_le_jump`. -/
theorem hajek_stationary_sq_moment_le_of_exists_gt {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀)
    (hne : ∃ x, a < V x) :
    Summable (fun x ↦ π.real {x} * V x ^ 2) ∧
      ∑' x, π.real {x} * V x ^ 2 ≤
        2 / (η ^ 2 * (1 - hajekRho Z ε₀ η)) * Real.exp (η * (a + Z)) :=
  hajek_stationary_sq_moment_le κ hπ hV0 hZ
    (hajek_drift_le_jump κ hV0 hjump hdrift hne) hη0 hηZ hη_drift hjump hdrift

/-- Nonempty-superlevel variant of `hajek_stationary_pow_summable` inferring `ε₀ ≤ Z` from
`∃ x, a < V x` via `hajek_drift_le_jump`. -/
theorem hajek_stationary_pow_summable_of_exists_gt {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {a Z ε₀ η : ℝ} (hZ : 0 < Z) (hη0 : 0 < η)
    (hηZ : η * Z ≤ 1) (hη_drift : η * Z ^ 2 * (Real.exp 1 - 2) < ε₀)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z)
    (hdrift : ∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀)
    (hne : ∃ x, a < V x) (p : ℕ) :
    Summable (fun x ↦ π.real {x} * V x ^ p) :=
  hajek_stationary_pow_summable κ hπ hV0 hZ
    (hajek_drift_le_jump κ hV0 hjump hdrift hne) hη0 hηZ hη_drift hjump hdrift p

end HajekDrift

/-! ### 3. Cesàro stationary measure and `T`-step cycle bridge -/

section CesaroBridge

/-- The **Cesàro-averaged measure**
`((T : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range T, ((κ ^ j : Kernel S S) ∘ₘ πT)` associated with a
kernel `κ`, period `T`, and measure `πT`. -/
noncomputable def cesaroInvariantMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (T : ℕ) (πT : Measure S) : Measure S :=
  ((T : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range T, ((κ ^ j : Kernel S S) ∘ₘ πT)

/-- Definitional expansion of `ProbabilityTheory.Kernel.cesaroInvariantMeasure`. -/
theorem cesaroInvariantMeasure_def {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (T : ℕ) (πT : Measure S) :
    cesaroInvariantMeasure κ T πT =
      ((T : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range T, ((κ ^ j : Kernel S S) ∘ₘ πT) := rfl

private lemma measure_finset_sum_apply {S : Type*} [MeasurableSpace S]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure S) (A : Set S) :
    (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Set evaluation of `ProbabilityTheory.Kernel.cesaroInvariantMeasure`. -/
@[simp, grind =]
theorem cesaroInvariantMeasure_apply {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (T : ℕ) (πT : Measure S) (A : Set S) :
    cesaroInvariantMeasure κ T πT A =
      ((T : ℝ≥0∞)⁻¹) * ∑ j ∈ Finset.range T, ((κ ^ j : Kernel S S) ∘ₘ πT) A := by
  rw [cesaroInvariantMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]

/-- For `1 ≤ T`, a Markov kernel `κ`, and a probability measure `πT`, the Cesàro average
`cesaroInvariantMeasure κ T πT` is a probability measure. -/
theorem isProbabilityMeasure_cesaroInvariantMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {T : ℕ} (hT : 1 ≤ T)
    (πT : Measure S) [IsProbabilityMeasure πT] :
    IsProbabilityMeasure (cesaroInvariantMeasure κ T πT) := by
  refine ⟨?_⟩
  rw [cesaroInvariantMeasure_apply]
  have huniv (j : ℕ) : ((κ ^ j : Kernel S S) ∘ₘ πT) Set.univ = 1 := measure_univ
  simp_rw [huniv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top T)

private lemma measure_comp_finset_sum {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {ι : Type*} (s : Finset ι) (μ : ι → Measure S) :
    κ ∘ₘ (∑ j ∈ s, μ j) = ∑ j ∈ s, (κ ∘ₘ μ j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.comp_add, ih]

/-- For `1 ≤ T`, if `πT` is `(κ ^ T)`-invariant, then `cesaroInvariantMeasure κ T πT` is
`κ`-invariant. -/
theorem invariant_cesaroInvariantMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {T : ℕ} (hT : 1 ≤ T) {πT : Measure S} (hπT : (κ ^ T).Invariant πT) :
    κ.Invariant (cesaroInvariantMeasure κ T πT) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Invariant, cesaroInvariantMeasure_def, Measure.comp_smul, measure_comp_finset_sum]
  congr 1
  have hstep (j : ℕ) :
      κ ∘ₘ ((κ ^ j : Kernel S S) ∘ₘ πT) = (κ ^ (j + 1) : Kernel S S) ∘ₘ πT := by
    rw [Measure.comp_assoc, Nat.add_comm j 1, Kernel.pow_add, pow_one]
  simp_rw [hstep]
  have h0 : πT = (κ ^ 0 : Kernel S S) ∘ₘ πT := by simp [one_def]
  rw [Finset.sum_range_succ, hπT.def]
  conv_lhs => rhs; rw [h0]
  exact (Finset.sum_range_succ' (fun j ↦ (κ ^ j : Kernel S S) ∘ₘ πT) m).symm

/-- For `1 ≤ T`, Bochner integrability with respect to `cesaroInvariantMeasure κ T πT` is
equivalent to Bochner integrability with respect to every iterate
`(κ ^ j : Kernel S S) ∘ₘ πT` (`j < T`). -/
theorem integrable_cesaroInvariantMeasure_iff {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] (κ : Kernel S S) {T : ℕ} (hT : 1 ≤ T) (πT : Measure S)
    {f : S → E} :
    Integrable f (cesaroInvariantMeasure κ T πT) ↔
      ∀ j ∈ Finset.range T, Integrable f ((κ ^ j : Kernel S S) ∘ₘ πT) := by
  have hc0 : (T : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top T)
  have hc_top : (T : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  rw [cesaroInvariantMeasure_def, integrable_smul_measure hc0 hc_top]
  refine ⟨fun hsum j hj ↦ hsum.mono_measure ?_, fun hfj ↦ integrable_finsetSum_measure.mpr hfj⟩
  refine Measure.le_iff.mpr fun A _ ↦ ?_
  rw [measure_finset_sum_apply]
  exact Finset.single_le_sum (f := fun j ↦ ((κ ^ j : Kernel S S) ∘ₘ πT) A)
    (fun _ _ ↦ zero_le) hj

/-- Bochner integral identity for `cesaroInvariantMeasure κ T πT` for `Integrable` functions. -/
theorem integral_cesaroInvariantMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {T : ℕ} (πT : Measure S) {f : S → ℝ}
    (hf : Integrable f (cesaroInvariantMeasure κ T πT)) :
    ∫ x, f x ∂(cesaroInvariantMeasure κ T πT) =
      (∑ j ∈ Finset.range T, ∫ x, f x ∂((κ ^ j : Kernel S S) ∘ₘ πT)) / (T : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp [cesaroInvariantMeasure_def]
  · have hfj := (integrable_cesaroInvariantMeasure_iff κ (Nat.one_le_iff_ne_zero.mpr hT0)
      πT).mp hf
    rw [cesaroInvariantMeasure_def, integral_smul_measure, integral_finsetSum_measure hfj,
      smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Bochner integral identity for `cesaroInvariantMeasure κ T πT` from termwise integrability. -/
theorem integral_cesaroInvariantMeasure_of_forall {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {T : ℕ} (πT : Measure S) {f : S → ℝ}
    (hf : ∀ j ∈ Finset.range T, Integrable f ((κ ^ j : Kernel S S) ∘ₘ πT)) :
    ∫ x, f x ∂(cesaroInvariantMeasure κ T πT) =
      (∑ j ∈ Finset.range T, ∫ x, f x ∂((κ ^ j : Kernel S S) ∘ₘ πT)) / (T : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp [cesaroInvariantMeasure_def]
  · exact integral_cesaroInvariantMeasure κ πT
      ((integrable_cesaroInvariantMeasure_iff κ (Nat.one_le_iff_ne_zero.mpr hT0) πT).mpr hf)

/-- Bochner integral identity for `cesaroInvariantMeasure κ T πT` for bounded measurable
functions. -/
theorem integral_cesaroInvariantMeasure_of_bdd {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {T : ℕ} (hT : 1 ≤ T)
    (πT : Measure S) [IsProbabilityMeasure πT] {f : S → ℝ} (hf : Measurable f) {C : ℝ}
    (hbdd : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(cesaroInvariantMeasure κ T πT) =
      (∑ j ∈ Finset.range T, ∫ x, f x ∂((κ ^ j : Kernel S S) ∘ₘ πT)) / (T : ℝ) := by
  have hprob : IsProbabilityMeasure (cesaroInvariantMeasure κ T πT) :=
    isProbabilityMeasure_cesaroInvariantMeasure κ hT πT
  exact integral_cesaroInvariantMeasure κ πT
    (Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbdd))

/-- Lebesgue integral identity for `cesaroInvariantMeasure κ T πT` for `ℝ≥0∞`-valued
functions. -/
theorem lintegral_cesaroInvariantMeasure {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (T : ℕ) (πT : Measure S) (f : S → ℝ≥0∞) :
    ∫⁻ x, f x ∂(cesaroInvariantMeasure κ T πT) =
      ((T : ℝ≥0∞)⁻¹) * ∑ j ∈ Finset.range T, ∫⁻ x, f x ∂((κ ^ j : Kernel S S) ∘ₘ πT) := by
  rw [cesaroInvariantMeasure_def, lintegral_smul_measure, smul_eq_mul]
  congr 1
  generalize Finset.range T = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lintegral_add_measure, ih]

/-- **Positive recurrence from multi-step invariance.** If an irreducible Markov kernel `κ`
admits a `(κ ^ T)`-invariant probability measure `πT` for some `1 ≤ T`, then every state
`x : S` is positive recurrent for `κ`. -/
theorem isPositiveRecurrent_of_pow_of_isIrreducible {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {T : ℕ} (hT : 1 ≤ T)
    {πT : Measure S} [IsProbabilityMeasure πT] (hπT : (κ ^ T).Invariant πT) (x : S) :
    κ.IsPositiveRecurrent x := by
  have hprob : IsProbabilityMeasure (cesaroInvariantMeasure κ T πT) :=
    isProbabilityMeasure_cesaroInvariantMeasure κ hT πT
  exact (invariant_cesaroInvariantMeasure κ hT hπT).isPositiveRecurrent_of_isIrreducible x

/-- **Unique stationary probability measure from multi-step invariance.** If an irreducible Markov
kernel `κ` admits a `(κ ^ T)`-invariant probability measure `πT` for some `1 ≤ T`, then `κ`
admits a unique invariant probability measure. -/
theorem existsUnique_invariant_probabilityMeasure_of_pow_of_isIrreducible {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {T : ℕ} (hT : 1 ≤ T)
    {πT : Measure S} [IsProbabilityMeasure πT] (hπT : (κ ^ T).Invariant πT) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨x⟩⟩
  · have hone : πT Set.univ = 1 := measure_univ
    simp [Measure.eq_zero_of_isEmpty πT] at hone
  · have hx := isPositiveRecurrent_of_pow_of_isIrreducible κ hT hπT x
    exact ⟨κ.excursionProbMeasure x,
      ⟨hx.isProbabilityMeasure_excursionProbMeasure, hx.invariant_excursionProbMeasure⟩,
      fun _ ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure x⟩

end CesaroBridge

/-! ### 4. `[Nontrivial]` infinite-state, periodic-cycle, and sharpness witnesses -/

section Witnesses

private lemma measureReal_dirac_singleton {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (a b : S) [Decidable (b = a)] :
    (Measure.dirac a).real {b} = if b = a then 1 else 0 := by
  rw [Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton b)]
  split_ifs with hba
  · simp [hba]
  · simp [Ne.symm hba]

private lemma reflectedNatWalk_succ_real_singleton (p : unitInterval) (n y : ℕ) :
    (reflectedNatWalk p (n + 1)).real {y} =
      (if y = n + 2 then (p : ℝ) else 0) + (if y = n then 1 - (p : ℝ) else 0) := by
  rw [reflectedNatWalk_succ, Measure.real_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  simp_rw [← Measure.real_def]
  rw [measureReal_dirac_singleton (n + 2) y, measureReal_dirac_singleton n y]
  by_cases h1 : y = n + 2 <;> by_cases h2 : y = n
  · omega
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- **Concrete `[Nontrivial]` infinite-state Hajek drift witness (`p = 1/3`).**
On `ℕ`, `reflectedNatWalk (1/3)` has a unique invariant probability measure `π`, satisfies
Hajek's drift condition with `V n = n`, `a = 0`, `Z = 1`, `ε₀ = 1/3`, and `η = 1/4`, and enjoys
finite exponential moment `∑' n, π.real {n} * Real.exp ((1/4) * n) ≤
Real.exp (1/4) / (1 - hajekRho 1 (1/3) (1/4))` as well as finite polynomial moments of all
orders. -/
theorem hajek_reflectedNatWalk_witness :
    Nontrivial ℕ ∧
      ∃ π : Measure ℕ, IsProbabilityMeasure π ∧
        (reflectedNatWalk ⟨1 / 3, by constructor <;> norm_num⟩).Invariant π ∧
        Summable (fun n : ℕ ↦ π.real {n} * Real.exp ((1 / 4 : ℝ) * n)) ∧
        ∑' n : ℕ, π.real {n} * Real.exp ((1 / 4 : ℝ) * n) ≤
          Real.exp (1 / 4) / (1 - hajekRho 1 (1 / 3) (1 / 4)) ∧
        ∀ k : ℕ, Summable (fun n : ℕ ↦ π.real {n} * (n : ℝ) ^ k) := by
  let p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  obtain ⟨-, ⟨π, ⟨hπ_prob, hπ_inv⟩, -⟩, -⟩ :=
    isPositiveRecurrent_reflectedNatWalk_of_foster p (by norm_num [p]) (by norm_num [p])
  have : IsProbabilityMeasure π := hπ_prob
  have hjump : ∀ x y : ℕ, (reflectedNatWalk p x).real {y} ≠ 0 →
      |(y : ℝ) - (x : ℝ)| ≤ 1 := by
    intro x y hy
    cases x with
    | zero =>
      rw [reflectedNatWalk_zero, measureReal_dirac_singleton 1 y] at hy
      have hy1 : y = 1 := by_contra fun hne ↦ hy (ite_eq_right hne)
      subst hy1
      norm_num
    | succ n =>
      rw [reflectedNatWalk_succ_real_singleton] at hy
      by_cases h1 : y = n + 2
      · subst h1; push_cast; rw [abs_of_nonneg (by linarith)]; linarith
      · by_cases h2 : y = n
        · subst h2; push_cast; rw [abs_of_nonpos (by linarith)]; linarith
        · simp [h1, h2] at hy
  have hdrift : ∀ x : ℕ, (0 : ℝ) < (x : ℝ) →
      (∑' y : ℕ, (reflectedNatWalk p x).real {y} * (y : ℝ)) - (x : ℝ) ≤ -(1 / 3) := by
    intro x hx
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.cast_pos.mp hx).ne'
    have hsupp : ∀ y ∉ ({n, n + 2} : Finset ℕ),
        (reflectedNatWalk p (n + 1)).real {y} * (y : ℝ) = 0 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [reflectedNatWalk_succ_real_singleton, ite_eq_right hy.2, ite_eq_right hy.1,
        add_zero, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
    rw [reflectedNatWalk_succ_real_singleton, reflectedNatWalk_succ_real_singleton]
    have hp : (p : ℝ) = 1 / 3 := rfl
    simp [hp]
    ring_nf
    rfl
  have hη_drift : (1 / 4 : ℝ) * 1 ^ 2 * (Real.exp 1 - 2) < 1 / 3 := by
    linarith [Real.exp_one_lt_three]
  have hexp := hajek_stationary_exp_moment_le (reflectedNatWalk p) hπ_inv
    (V := fun n : ℕ ↦ (n : ℝ)) Nat.cast_nonneg (a := 0) (Z := 1) (ε₀ := 1 / 3) (η := 1 / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) hη_drift hjump hdrift
  have hpow := hajek_stationary_pow_summable (reflectedNatWalk p) hπ_inv
    (V := fun n : ℕ ↦ (n : ℝ)) Nat.cast_nonneg (a := 0) (Z := 1) (ε₀ := 1 / 3) (η := 1 / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) hη_drift hjump hdrift
  refine ⟨inferInstance, π, hπ_prob, hπ_inv, hexp.1, ?_, hpow⟩
  simpa [zero_add, mul_one] using hexp.2

/-- **Sharpness witness (`ε₀ ≤ Z` cannot be omitted when `{x | a < V x} = ∅`):**
on `Unit` with `Kernel.id`, `π = Measure.dirac ()`, `V = 0`, `a = 1`, `Z = 1`, `η = 1`, and
`ε₀ = 100`, every hypothesis of `hajek_stationary_exp_moment_le` except `ε₀ ≤ Z` holds, yet
`hajekRho 1 100 1 < 0` and the exponential moment bound fails. -/
theorem exists_counterexample_hajek_without_drift_le_jump :
    ∃ (κ : Kernel Unit Unit) (_ : IsMarkovKernel κ) (π : Measure Unit)
      (_ : IsProbabilityMeasure π) (V : Unit → ℝ) (a Z ε₀ η : ℝ),
      κ.Invariant π ∧ (∀ x, 0 ≤ V x) ∧ 0 < Z ∧ 0 < ε₀ ∧ 0 < η ∧ η * Z ≤ 1 ∧
      η * Z ^ 2 * (Real.exp 1 - 2) < ε₀ ∧
      (∀ x y, (κ x).real {y} ≠ 0 → |V y - V x| ≤ Z) ∧
      (∀ x, a < V x → (∑' y, (κ x).real {y} * V y) - V x ≤ -ε₀) ∧
      hajekRho Z ε₀ η < 0 ∧
      Real.exp (η * (a + Z)) / (1 - hajekRho Z ε₀ η) <
        ∑' x, π.real {x} * Real.exp (η * V x) := by
  refine ⟨Kernel.id, inferInstance, Measure.dirac (), inferInstance, fun _ ↦ 0,
    1, 1, 100, 1, Measure.id_comp, fun _ ↦ le_rfl, one_pos, by norm_num, one_pos, by norm_num,
    by linarith [Real.exp_one_lt_three], fun _ _ _ ↦ by norm_num, fun _ hx ↦ by linarith, ?_, ?_⟩
  · rw [hajekRho_def]
    linarith [Real.exp_one_lt_three]
  · have hsum : ∑' x : Unit, (Measure.dirac ()).real {x} * Real.exp (1 * 0) = 1 := by
      simp [Measure.real_def]
    rw [hsum, hajekRho_def]
    have hden : (0 : ℝ) < 1 - (1 - 100 * 1 + 1 ^ 2 * (Real.exp 1 - 2) * 1 ^ 2) := by
      linarith [Real.exp_one_lt_three]
    rw [div_lt_one hden]
    have hexp2 : Real.exp (1 * (1 + 1)) < 9 := by
      calc Real.exp (1 * (1 + 1)) = Real.exp (((2 : ℕ) : ℝ) * 1) := by norm_num
        _ = Real.exp 1 ^ 2 := Real.exp_nat_mul 1 2
        _ < 3 ^ 2 := by gcongr; exact Real.exp_one_lt_three
        _ = 9 := by norm_num
    have hden_gt : (99 : ℝ) < 1 - (1 - 100 * 1 + 1 ^ 2 * (Real.exp 1 - 2) * 1 ^ 2) := by
      have h3 := Real.exp_one_lt_three
      ring_nf
      linarith
    linarith

/-- **Concrete `[Nontrivial]` periodic-chain bridge witness on `Fin 2`:**
for the deterministic 2-cycle `cycleKernel 2`, `Measure.dirac 0` is `(cycleKernel 2 ^ 2)`-invariant
and not `(cycleKernel 2)`-invariant, whereas
`cesaroInvariantMeasure (cycleKernel 2) 2 (Measure.dirac 0)` is a `(cycleKernel 2)`-invariant
probability measure and every state of `cycleKernel 2` is positive recurrent via
`isPositiveRecurrent_of_pow_of_isIrreducible`. -/
theorem cesaroInvariantMeasure_cycleKernel_two_witness :
    Nontrivial (Fin 2) ∧
      ((cycleKernel 2 ^ 2).Invariant (Measure.dirac 0) ∧
        ¬ (cycleKernel 2).Invariant (Measure.dirac 0)) ∧
      (IsProbabilityMeasure (cesaroInvariantMeasure (cycleKernel 2) 2 (Measure.dirac 0)) ∧
        (cycleKernel 2).Invariant (cesaroInvariantMeasure (cycleKernel 2) 2 (Measure.dirac 0))) ∧
      ∀ x : Fin 2, (cycleKernel 2).IsPositiveRecurrent x := by
  have h2_inv : (cycleKernel 2 ^ 2).Invariant (Measure.dirac 0) := by
    rw [Invariant, Measure.dirac_bind (Kernel.measurable _), cycleKernel_pow_apply]
    simp
  have h1_not_inv : ¬ (cycleKernel 2).Invariant (Measure.dirac 0) := by
    intro h
    have h0 := congrArg (fun μ : Measure (Fin 2) ↦ μ {0}) h.def
    rw [Measure.dirac_bind (Kernel.measurable _), cycleKernel_apply] at h0
    simp at h0
  exact ⟨inferInstance, ⟨h2_inv, h1_not_inv⟩,
    ⟨isProbabilityMeasure_cesaroInvariantMeasure (cycleKernel 2) (by decide) (Measure.dirac 0),
      invariant_cesaroInvariantMeasure (cycleKernel 2) (by decide) h2_inv⟩,
    isPositiveRecurrent_of_pow_of_isIrreducible (cycleKernel 2) (by decide) h2_inv⟩

end Witnesses

end ProbabilityTheory.Kernel
