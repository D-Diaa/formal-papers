/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.GeometricSum
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Zero-Truncated Poisson, Shifted Geometric, and Stopped IID Maximum Laws

This file develops the elementary probability theory of the zero-truncated Poisson distribution
on `ℕ`, supplementary unshifted-indexing and real-cast mean lemmas for `shiftedGeometricMeasure`
(imported from `PaperLib.Probability.Concentration.GeometricSum`), and the distribution of
maxima of independent identically distributed sequences stopped at a zero-truncated Poisson count.

For a rate parameter `θ > 0`, the zero-truncated Poisson measure `zeroTruncatedPoissonMeasure θ` on
`ℕ` has probability mass function
`n ↦ exp (-θ) * θ ^ n / ((1 - exp (-θ)) * n!)` for `n ≥ 1` and `0` at `n = 0`. It equals the
Poisson law `poissonMeasure ⟨θ, hθ.le⟩` conditioned on `{n : ℕ | 1 ≤ n}`, has probability
generating function `s ↦ (exp (θ * s) - 1) / (exp θ - 1)`, and has mean `θ / (1 - exp (-θ))`. For
`θ ≤ 0`, `zeroTruncatedPoissonMeasure θ` is totalized to `0`.

For a success probability `p : unitInterval`, the shifted geometric measure
`shiftedGeometricMeasure p` is imported from `PaperLib.Probability.Concentration.GeometricSum`.
Here we record its `n`-indexed CDF `shiftedGeometricMeasure_real_Iic_nat`, upper tail
`shiftedGeometricMeasure_real_Ioi`, and direct `ℕ → ℝ` cast mean
`integral_natCast_shiftedGeometricMeasure`.

Finally, for a base probability measure `μ` on `ℝ` or `ℕ`, mixing the `n`-fold i.i.d. maximum
laws `iidMaxRealMeasure n μ` and `iidMaxNatMeasure n μ` against `zeroTruncatedPoissonMeasure θ`
yields `ztpMaxRealMeasure θ μ` and `ztpMaxNatMeasure θ μ`. We establish their cumulative
distribution functions, upper bounds on their expectations when `μ` is supported on `[0, ∞)`, and
the distributional identity identifying the law of `max_{1 ≤ i ≤ N} X_i` when `N` has law
`zeroTruncatedPoissonMeasure θ` independently of an i.i.d. sequence `(X_i)_{i ≥ 1}` with
marginal law `μ`. All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.zeroTruncatedPoissonPMF`, `ProbabilityTheory.zeroTruncatedPoissonMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_zeroTruncatedPoissonMeasure`,
  `ProbabilityTheory.zeroTruncatedPoissonMeasure_eq_cond_poissonMeasure`: definition, mass
  formulas, and conditional Poisson characterization.
* `ProbabilityTheory.integral_pow_zeroTruncatedPoissonMeasure`,
  `ProbabilityTheory.integral_natCast_zeroTruncatedPoissonMeasure`,
  `ProbabilityTheory.zeroTruncatedPoissonMeasure_ne_poissonMeasure`: probability generating
  function, mean, and distinctness from every Poisson law.
* `ProbabilityTheory.shiftedGeometricMeasure_real_Iic_nat`,
  `ProbabilityTheory.shiftedGeometricMeasure_real_Ioi`,
  `ProbabilityTheory.integral_natCast_shiftedGeometricMeasure`: supplementary unshifted-indexing
  CDF, upper-tail probability, and `ℕ → ℝ` expectation for `shiftedGeometricMeasure`.
* `ProbabilityTheory.iidMaxRealMeasure`, `ProbabilityTheory.ztpMaxRealMeasure`,
  `ProbabilityTheory.cdf_iidMaxRealMeasure`, `ProbabilityTheory.cdf_ztpMaxRealMeasure`,
  `ProbabilityTheory.integral_ztpMaxRealMeasure_le`, `ProbabilityTheory.iidMaxNatMeasure`,
  `ProbabilityTheory.ztpMaxNatMeasure`, `ProbabilityTheory.ztpMaxNatMeasure_real_Iic`,
  `ProbabilityTheory.integral_natCast_ztpMaxNatMeasure_le`: i.i.d. and zero-truncated Poisson
  mixture maximum distributions on `ℝ` and `ℕ`.
* `ProbabilityTheory.hasLaw_stoppedMax_zeroTruncatedPoisson_real`,
  `ProbabilityTheory.map_stoppedMax_zeroTruncatedPoisson_real`,
  `ProbabilityTheory.hasLaw_stoppedMax_zeroTruncatedPoisson_nat`,
  `ProbabilityTheory.map_stoppedMax_zeroTruncatedPoisson_nat`: stopped i.i.d. maximum law bridges.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### Zero-truncated Poisson probability mass function and measure -/

/-- The probability mass function of the zero-truncated Poisson distribution with rate `θ : ℝ`.
For `θ > 0` and `n ≥ 1`, it equals `exp (-θ) * θ ^ n / ((1 - exp (-θ)) * n!)`; otherwise it is
totalized to `0`. -/
@[expose] def zeroTruncatedPoissonPMF (θ : ℝ) (n : ℕ) : ℝ :=
  if 0 < θ ∧ 1 ≤ n then Real.exp (-θ) * θ ^ n / ((1 - Real.exp (-θ)) * (n ! : ℝ)) else 0

/-- Unapplied definitional equality for `zeroTruncatedPoissonPMF`. -/
theorem zeroTruncatedPoissonPMF_def :
    zeroTruncatedPoissonPMF = fun (θ : ℝ) (n : ℕ) ↦
      if 0 < θ ∧ 1 ≤ n then
        Real.exp (-θ) * θ ^ n / ((1 - Real.exp (-θ)) * (n ! : ℝ))
      else 0 := rfl

/-- Applied definitional equality for `zeroTruncatedPoissonPMF`. -/
theorem zeroTruncatedPoissonPMF_apply (θ : ℝ) (n : ℕ) :
    zeroTruncatedPoissonPMF θ n =
      if 0 < θ ∧ 1 ≤ n then
        Real.exp (-θ) * θ ^ n / ((1 - Real.exp (-θ)) * (n ! : ℝ))
      else 0 := rfl

/-- The zero-truncated Poisson probability mass function vanishes at `0`. -/
@[simp]
theorem zeroTruncatedPoissonPMF_zero (θ : ℝ) : zeroTruncatedPoissonPMF θ 0 = 0 := by
  simp [zeroTruncatedPoissonPMF]

/-- Explicit formula for `zeroTruncatedPoissonPMF` at positive rate `θ > 0` and count `n ≥ 1`. -/
theorem zeroTruncatedPoissonPMF_of_pos {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    zeroTruncatedPoissonPMF θ n =
      Real.exp (-θ) * θ ^ n / ((1 - Real.exp (-θ)) * (n ! : ℝ)) := by
  simp [zeroTruncatedPoissonPMF, hθ, hn]

/-- The zero-truncated Poisson probability mass function vanishes identically when `θ ≤ 0`. -/
theorem zeroTruncatedPoissonPMF_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) (n : ℕ) :
    zeroTruncatedPoissonPMF θ n = 0 := by
  simp [zeroTruncatedPoissonPMF, not_lt.mpr hθ]

private lemma one_sub_exp_neg_pos {θ : ℝ} (hθ : 0 < θ) : 0 < 1 - Real.exp (-θ) := by
  have : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma exp_sub_one_pos {θ : ℝ} (hθ : 0 < θ) : 0 < Real.exp θ - 1 := by
  have : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr hθ
  linarith

/-- Every value of `zeroTruncatedPoissonPMF` is nonnegative. -/
theorem zeroTruncatedPoissonPMF_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ zeroTruncatedPoissonPMF θ n := by
  by_cases h : 0 < θ ∧ 1 ≤ n
  · rw [zeroTruncatedPoissonPMF_of_pos h.1 h.2]
    have h1 := one_sub_exp_neg_pos h.1
    have hθ := h.1
    positivity
  · simp [zeroTruncatedPoissonPMF, h]

/-- For `θ > 0` and `n ≥ 1`, `zeroTruncatedPoissonPMF θ n` is strictly positive. -/
theorem zeroTruncatedPoissonPMF_pos {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n) :
    0 < zeroTruncatedPoissonPMF θ n := by
  rw [zeroTruncatedPoissonPMF_of_pos hθ hn]
  have h1 := one_sub_exp_neg_pos hθ
  positivity

/-- For `θ > 0`, the zero-truncated Poisson probability mass function sums to `1`. -/
theorem hasSum_zeroTruncatedPoissonPMF {θ : ℝ} (hθ : 0 < θ) :
    HasSum (zeroTruncatedPoissonPMF θ) 1 := by
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hr : (r : ℝ) = θ := rfl
  have hpois := hasSum_one_poissonMeasure r
  have hpos := one_sub_exp_neg_pos hθ
  rw [← hasSum_nat_add_iff' 1] at hpois ⊢
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, zeroTruncatedPoissonPMF_zero, sub_zero] at hpois ⊢
  have hterm : (fun n : ℕ ↦ zeroTruncatedPoissonPMF θ (n + 1)) =
      fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ (n + 1) / ((n + 1)! : ℝ)) /
        (1 - Real.exp (-θ)) := by
    ext n
    rw [zeroTruncatedPoissonPMF_of_pos hθ (Nat.succ_pos n), hr, Nat.succ_eq_add_one,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hterm]
  convert hpois.div_const (1 - Real.exp (-θ)) using 1
  rw [hr, div_self hpos.ne']

/-- The zero-truncated Poisson measure on `ℕ` with rate `θ : ℝ`. For `θ > 0`, it is the atomic
probability measure assigning mass `zeroTruncatedPoissonPMF θ n` to `{n}`; for `θ ≤ 0`, it is
totalized to the zero measure. -/
@[expose] def zeroTruncatedPoissonMeasure (θ : ℝ) : Measure ℕ :=
  if 0 < θ then
    Measure.sum (fun n ↦ ENNReal.ofReal (zeroTruncatedPoissonPMF θ n) • .dirac n)
  else 0

/-- Unapplied definitional equality for `zeroTruncatedPoissonMeasure`. -/
theorem zeroTruncatedPoissonMeasure_def :
    zeroTruncatedPoissonMeasure = fun θ : ℝ ↦
      if 0 < θ then
        Measure.sum (fun n ↦ ENNReal.ofReal (zeroTruncatedPoissonPMF θ n) • .dirac n)
      else 0 := rfl

/-- Unfolding `zeroTruncatedPoissonMeasure` for `θ > 0`. -/
theorem zeroTruncatedPoissonMeasure_of_pos {θ : ℝ} (hθ : 0 < θ) :
    zeroTruncatedPoissonMeasure θ =
      Measure.sum (fun n ↦ ENNReal.ofReal (zeroTruncatedPoissonPMF θ n) • .dirac n) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hθ h

/-- For `θ ≤ 0`, `zeroTruncatedPoissonMeasure θ` is the zero measure. -/
theorem zeroTruncatedPoissonMeasure_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    zeroTruncatedPoissonMeasure θ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ)

/-- For `θ > 0`, `zeroTruncatedPoissonMeasure θ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_zeroTruncatedPoissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (zeroTruncatedPoissonMeasure θ) := by
  rw [zeroTruncatedPoissonMeasure_of_pos hθ]
  exact (hasSum_zeroTruncatedPoissonPMF hθ).isProbabilityMeasure_sum_dirac
    (zeroTruncatedPoissonPMF_nonneg θ)

/-- Singleton measure under `zeroTruncatedPoissonMeasure θ`. -/
theorem zeroTruncatedPoissonMeasure_singleton (θ : ℝ) (n : ℕ) :
    zeroTruncatedPoissonMeasure θ {n} = ENNReal.ofReal (zeroTruncatedPoissonPMF θ n) := by
  by_cases hθ : 0 < θ
  · rw [zeroTruncatedPoissonMeasure_of_pos hθ, Measure.sum_smul_dirac_singleton]
  · rw [zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ),
      zeroTruncatedPoissonPMF_of_nonpos (not_lt.mp hθ)]
    simp

/-- Real-valued singleton mass under `zeroTruncatedPoissonMeasure θ`. -/
theorem zeroTruncatedPoissonMeasure_real_singleton (θ : ℝ) (n : ℕ) :
    (zeroTruncatedPoissonMeasure θ).real {n} = zeroTruncatedPoissonPMF θ n := by
  rw [measureReal_def, zeroTruncatedPoissonMeasure_singleton,
    ENNReal.toReal_ofReal (zeroTruncatedPoissonPMF_nonneg θ n)]

/-- The zero-truncated Poisson measure assigns zero mass to `{0}`. -/
@[simp]
theorem zeroTruncatedPoissonMeasure_zero_singleton (θ : ℝ) :
    zeroTruncatedPoissonMeasure θ {0} = 0 := by
  simp [zeroTruncatedPoissonMeasure_singleton]

/-- The real-valued mass of `{0}` under `zeroTruncatedPoissonMeasure θ` is zero. -/
@[simp]
theorem zeroTruncatedPoissonMeasure_real_zero_singleton (θ : ℝ) :
    (zeroTruncatedPoissonMeasure θ).real {0} = 0 := by
  simp [zeroTruncatedPoissonMeasure_real_singleton]

/-- For `θ > 0`, `zeroTruncatedPoissonMeasure θ` equals the Poisson law of rate `θ` conditioned on
`{n : ℕ | 1 ≤ n}`. -/
theorem zeroTruncatedPoissonMeasure_eq_cond_poissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    zeroTruncatedPoissonMeasure θ =
      ProbabilityTheory.cond (poissonMeasure ⟨θ, hθ.le⟩) {n : ℕ | 1 ≤ n} := by
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hr : (r : ℝ) = θ := rfl
  have hcompl : ({n : ℕ | 1 ≤ n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by ext n; simp; omega
  have hmass : poissonMeasure r {n : ℕ | 1 ≤ n} = ENNReal.ofReal (1 - Real.exp (-θ)) := by
    rw [hcompl, prob_compl_eq_one_sub (MeasurableSet.singleton 0), poissonMeasure_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, hr]
    rw [ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
  apply Measure.ext_of_singleton
  intro n
  rw [zeroTruncatedPoissonMeasure_singleton,
    cond_apply (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | 1 ≤ k}), hmass]
  rcases n with _ | n
  · have hinter : {k : ℕ | 1 ≤ k} ∩ {0} = ∅ := by ext k; simp
    simp [hinter]
  · have hinter : {k : ℕ | 1 ≤ k} ∩ {n + 1} = {n + 1} := by
      ext k
      simp only [mem_inter_iff, Set.mem_ofPred, mem_singleton_iff, and_iff_right_iff_imp]
      intro hk; omega
    rw [hinter]
    change ENNReal.ofReal (zeroTruncatedPoissonPMF θ (n + 1)) =
      (ENNReal.ofReal (1 - Real.exp (-θ)))⁻¹ * poissonMeasure r {n + 1}
    rw [poissonMeasure_singleton, zeroTruncatedPoissonPMF_of_pos hθ (Nat.succ_pos n)]
    have h1 : 0 ≤ (1 - Real.exp (-θ))⁻¹ := inv_nonneg.mpr (one_sub_exp_neg_pos hθ).le
    rw [← ENNReal.ofReal_inv_of_pos (one_sub_exp_neg_pos hθ), ← ENNReal.ofReal_mul h1]
    congr 1
    rw [hr, Nat.succ_eq_add_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

/-! ### Integrability, probability generating function, and mean -/

/-- For `θ > 0`, integrability against `zeroTruncatedPoissonMeasure θ` is characterized by
summability against `zeroTruncatedPoissonPMF θ`. -/
theorem integrable_zeroTruncatedPoissonMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {θ : ℝ} (hθ : 0 < θ) {f : ℕ → E} :
    Integrable f (zeroTruncatedPoissonMeasure θ) ↔
      Summable (fun n ↦ zeroTruncatedPoissonPMF θ n * ‖f n‖) := by
  rw [zeroTruncatedPoissonMeasure_of_pos hθ, integrable_sum_dirac_iff (by simp)]
  congrm Summable (fun n ↦ ?_ * _)
  rw [ENNReal.toReal_ofReal (zeroTruncatedPoissonPMF_nonneg θ n)]

/-- Bochner integral of a finite-dimensional observable against `zeroTruncatedPoissonMeasure θ`. -/
theorem integral_zeroTruncatedPoissonMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (θ : ℝ) (f : ℕ → E) :
    ∫ n, f n ∂zeroTruncatedPoissonMeasure θ =
      ∑' n, zeroTruncatedPoissonPMF θ n • f n := by
  by_cases hθ : 0 < θ
  · rw [zeroTruncatedPoissonMeasure_of_pos hθ, integral_sum_dirac (by simp)]
    congr with n
    rw [ENNReal.toReal_ofReal (zeroTruncatedPoissonPMF_nonneg θ n)]
  · rw [zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)]
    simp [zeroTruncatedPoissonPMF_of_nonpos (not_lt.mp hθ)]

/-- For every `θ : ℝ` and `s : ℝ`, `n ↦ s ^ n` is integrable against
`zeroTruncatedPoissonMeasure θ`. -/
theorem integrable_pow_zeroTruncatedPoissonMeasure (θ s : ℝ) :
    Integrable (fun n : ℕ ↦ s ^ n) (zeroTruncatedPoissonMeasure θ) := by
  by_cases hθ : 0 < θ
  · rw [integrable_zeroTruncatedPoissonMeasure_iff hθ]
    let r : ℝ≥0 := ⟨θ, hθ.le⟩
    have hr : (r : ℝ) = θ := rfl
    have hsum := ((TauCeti.Probability.hasSum_pow_poissonMeasure r |s|).summable).mul_left
      (1 - Real.exp (-θ))⁻¹
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (zeroTruncatedPoissonPMF_nonneg θ n)
      (norm_nonneg _)) (fun n ↦ ?_) hsum
    rcases n with _ | n
    · simp only [zeroTruncatedPoissonPMF_zero, zero_mul]
      have h1 := one_sub_exp_neg_pos hθ
      positivity
    · rw [zeroTruncatedPoissonPMF_of_pos hθ (Nat.succ_pos n), norm_pow, Real.norm_eq_abs, hr]
      have : Real.exp (-θ) * θ ^ (n + 1) / ((1 - Real.exp (-θ)) * ((n + 1)! : ℝ)) * |s| ^ (n + 1) =
          (1 - Real.exp (-θ))⁻¹ *
            (Real.exp (-θ) * θ ^ (n + 1) / ((n + 1)! : ℝ) * |s| ^ (n + 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      exact this.le
  · rw [zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)]
    exact integrable_zero_measure

/-- The probability generating function of `zeroTruncatedPoissonMeasure θ` expressed in terms of
`exp (-θ)`. -/
theorem integral_pow_zeroTruncatedPoissonMeasure_eq_sub_exp_neg {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    ∫ n : ℕ, s ^ n ∂zeroTruncatedPoissonMeasure θ =
      (Real.exp (-θ * (1 - s)) - Real.exp (-θ)) / (1 - Real.exp (-θ)) := by
  rw [integral_zeroTruncatedPoissonMeasure]
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hr : (r : ℝ) = θ := rfl
  have hpois := TauCeti.Probability.hasSum_pow_poissonMeasure r s
  rw [← hasSum_nat_add_iff' 1] at hpois
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one] at hpois
  have hsum_abs : Summable (fun n : ℕ ↦ zeroTruncatedPoissonPMF θ n * |s| ^ n) := by
    simpa [Real.norm_eq_abs] using
      (integrable_zeroTruncatedPoissonMeasure_iff hθ).mp
        (integrable_pow_zeroTruncatedPoissonMeasure θ |s|)
  have hsum_all : Summable (fun n : ℕ ↦ zeroTruncatedPoissonPMF θ n * s ^ n) := by
    refine Summable.of_norm_bounded hsum_abs fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zeroTruncatedPoissonPMF_nonneg θ n), abs_pow]
  have hshift :
      (∑' n : ℕ, zeroTruncatedPoissonPMF θ n • s ^ n) =
        ∑' n : ℕ, zeroTruncatedPoissonPMF θ (n + 1) * s ^ (n + 1) := by
    simp only [smul_eq_mul]
    rw [hsum_all.tsum_eq_zero_add]
    simp
  rw [hshift]
  have hterm : (fun n : ℕ ↦ zeroTruncatedPoissonPMF θ (n + 1) * s ^ (n + 1)) =
      fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ (n + 1) / ((n + 1)! : ℝ) * s ^ (n + 1)) /
        (1 - Real.exp (-θ)) := by
    ext n
    rw [zeroTruncatedPoissonPMF_of_pos hθ (Nat.succ_pos n), hr, Nat.succ_eq_add_one,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hterm, (hpois.div_const (1 - Real.exp (-θ))).tsum_eq, hr]
  congr 1
  ring

/-- The probability generating function of `zeroTruncatedPoissonMeasure θ` for `θ > 0`:
`∫ n, s ^ n ∂zeroTruncatedPoissonMeasure θ = (exp (θ * s) - 1) / (exp θ - 1)`. -/
theorem integral_pow_zeroTruncatedPoissonMeasure {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    ∫ n : ℕ, s ^ n ∂zeroTruncatedPoissonMeasure θ =
      (Real.exp (θ * s) - 1) / (Real.exp θ - 1) := by
  rw [integral_pow_zeroTruncatedPoissonMeasure_eq_sub_exp_neg hθ s]
  have hne1 : 1 - Real.exp (-θ) ≠ 0 := (one_sub_exp_neg_pos hθ).ne'
  have hne2 : Real.exp θ - 1 ≠ 0 := (exp_sub_one_pos hθ).ne'
  rw [div_eq_div_iff hne1 hne2]
  have h1 : Real.exp (-θ * (1 - s)) * Real.exp θ = Real.exp (θ * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-θ) * Real.exp θ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp (θ * s) * Real.exp (-θ) = Real.exp (-θ * (1 - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination h1 - h2 + h3

/-- The natural-to-real cast `Nat.cast : ℕ → ℝ` is integrable against
`zeroTruncatedPoissonMeasure θ` for every `θ : ℝ`. -/
theorem integrable_natCast_zeroTruncatedPoissonMeasure (θ : ℝ) :
    Integrable (Nat.cast : ℕ → ℝ) (zeroTruncatedPoissonMeasure θ) := by
  by_cases hθ : 0 < θ
  · rw [integrable_zeroTruncatedPoissonMeasure_iff hθ]
    let r : ℝ≥0 := ⟨θ, hθ.le⟩
    have hr : (r : ℝ) = θ := rfl
    have hpois : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
    have hsum := ((integrable_poissonMeasure_iff.mp hpois).mul_left (1 - Real.exp (-θ))⁻¹)
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (zeroTruncatedPoissonPMF_nonneg θ n)
      (norm_nonneg _)) (fun n ↦ ?_) hsum
    rcases n with _ | n
    · simp only [zeroTruncatedPoissonPMF_zero, zero_mul]
      have h1 := one_sub_exp_neg_pos hθ
      positivity
    · rw [zeroTruncatedPoissonPMF_of_pos hθ (Nat.succ_pos n)]
      simp only [Real.norm_natCast, hr]
      have : Real.exp (-θ) * θ ^ (n + 1) / ((1 - Real.exp (-θ)) * ((n + 1)! : ℝ)) *
            ((n + 1 : ℕ) : ℝ) =
          (1 - Real.exp (-θ))⁻¹ *
            (Real.exp (-θ) * θ ^ (n + 1) / ((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      exact this.le
  · rw [zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)]
    exact integrable_zero_measure

/-- The mean of `zeroTruncatedPoissonMeasure θ` for `θ > 0` is `θ / (1 - exp (-θ))`. -/
theorem integral_natCast_zeroTruncatedPoissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ n : ℕ, (n : ℝ) ∂zeroTruncatedPoissonMeasure θ = θ / (1 - Real.exp (-θ)) := by
  rw [integral_zeroTruncatedPoissonMeasure]
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  have hr : (r : ℝ) = θ := rfl
  have hterm : (fun n : ℕ ↦ zeroTruncatedPoissonPMF θ n • (n : ℝ)) =
      fun n : ℕ ↦ (1 - Real.exp (-θ))⁻¹ *
        (Real.exp (-r) * (r : ℝ) ^ n / (n ! : ℝ) * (n : ℝ)) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [zeroTruncatedPoissonPMF_of_pos hθ (Nat.succ_pos n)]
      simp only [smul_eq_mul, hr]
      rw [Nat.succ_eq_add_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  rw [hterm, tsum_mul_left]
  have hmean := TauCeti.Probability.integral_natCast_poissonMeasure r
  rw [integral_poissonMeasure] at hmean
  simp only [smul_eq_mul] at hmean
  rw [hmean, hr]
  ring

/-- A zero-truncated Poisson measure never equals any Poisson measure on `ℕ`. -/
theorem zeroTruncatedPoissonMeasure_ne_poissonMeasure (θ : ℝ) (r : ℝ≥0) :
    zeroTruncatedPoissonMeasure θ ≠ poissonMeasure r := by
  intro h
  have h0 := congr_arg (fun μ : Measure ℕ ↦ μ {0}) h
  rw [zeroTruncatedPoissonMeasure_zero_singleton, poissonMeasure_singleton] at h0
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / (0 ! : ℝ)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact hpos.ne h0

/-! ### Supplementary lemmas for `shiftedGeometricMeasure` -/

/-- Applied `(· + 1)` pushforward formula for `shiftedGeometricMeasure`. -/
theorem shiftedGeometricMeasure_apply (p : unitInterval) :
    shiftedGeometricMeasure p = (geometricMeasure p).map (· + 1) := by
  rw [shiftedGeometricMeasure_def]

/-- The real-valued mass of `{0}` under `shiftedGeometricMeasure p` is zero. -/
@[simp]
theorem shiftedGeometricMeasure_real_singleton_zero (p : unitInterval) :
    (shiftedGeometricMeasure p).real {0} = 0 := by
  simp [measureReal_def]

/-- Singleton mass at `n + 1` under `shiftedGeometricMeasure p`. -/
theorem shiftedGeometricMeasure_singleton_succ (p : unitInterval) (n : ℕ) :
    shiftedGeometricMeasure p {n + 1} = geometricMeasure p {n} := by
  rw [shiftedGeometricMeasure_apply,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton (n + 1))]
  have hpre : ((· + 1) : ℕ → ℕ) ⁻¹' {n + 1} = {n} := by ext k; simp
  rw [hpre]

/-- Real-valued singleton mass at `n + 1` under `shiftedGeometricMeasure p`. -/
theorem shiftedGeometricMeasure_real_singleton_succ (p : unitInterval) (n : ℕ) :
    (shiftedGeometricMeasure p).real {n + 1} = (geometricMeasure p).real {n} := by
  simp [measureReal_def, shiftedGeometricMeasure_singleton_succ]

/-- Real-valued singleton mass under `shiftedGeometricMeasure p` at index `n : ℕ` for `p ≠ 0`. -/
theorem shiftedGeometricMeasure_real_singleton_nat {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {n} =
      if 1 ≤ n then (1 - (p : ℝ)) ^ (n - 1) * (p : ℝ) else 0 := by
  rcases n with _ | n
  · simp
  · simp [shiftedGeometricMeasure_real_singleton_succ, geometricMeasure_real_singleton hp]

/-- Unshifted cumulative distribution function `(shiftedGeometricMeasure p).real {k | k ≤ n}` for
`p ≠ 0`. -/
theorem shiftedGeometricMeasure_real_Iic_nat {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {k | k ≤ n} = 1 - (1 - (p : ℝ)) ^ n := by
  rcases n with _ | n
  · have hset : ({k : ℕ | k ≤ 0} : Set ℕ) = {0} := by ext k; simp
    rw [hset, shiftedGeometricMeasure_real_singleton_zero]
    simp
  · simpa using shiftedGeometricMeasure_real_Iic hp n

/-- Upper-tail probability `(shiftedGeometricMeasure p).real {k | n < k}` for `p ≠ 0`. -/
private theorem shiftedGeometricMeasure_real_Ioi {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (shiftedGeometricMeasure p).real {k | n < k} = (1 - (p : ℝ)) ^ n := by
  have hcompl : ({k : ℕ | n < k} : Set ℕ) = ({k : ℕ | k ≤ n} : Set ℕ)ᶜ := by
    ext k; simp [not_le]
  rw [hcompl,
    probReal_compl_eq_one_sub (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | k ≤ n}),
    shiftedGeometricMeasure_real_Iic_nat hp n]
  ring

/-- The natural-to-real cast is integrable against `shiftedGeometricMeasure p` for every
`p : unitInterval`. -/
theorem integrable_natCast_shiftedGeometricMeasure (p : unitInterval) :
    Integrable (Nat.cast : ℕ → ℝ) (shiftedGeometricMeasure p) :=
  integrable_cast_shiftedGeometricMeasure p

/-- For `p ≠ 0`, the mean of `shiftedGeometricMeasure p` is `(p : ℝ)⁻¹`. -/
theorem integral_natCast_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ∂shiftedGeometricMeasure p = (p : ℝ)⁻¹ := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hmap := integral_id_map_cast_shiftedGeometricMeasure hp
  change ∫ x : ℝ, id x ∂((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) = 1 / (p : ℝ) at hmap
  rw [integral_map hcast.aemeasurable aestronglyMeasurable_id] at hmap
  simpa [one_div] using hmap

/-! ### Maxima of i.i.d. sequences and zero-truncated Poisson mixtures -/

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [SecondCountableTopology α] [LinearOrder α] [OrderClosedTopology α] [BorelSpace α]
    (s : Finset ι) (hs : s.Nonempty) :
    Measurable (fun x : ι → α ↦ s.sup' hs x) := by
  classical
  induction s using Finset.induction_on' with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha _ _ ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x : ι → α ↦ (insert a t).sup' hs x) =
          fun x ↦ max (x a) (t.sup' ht x) := by
        ext x; exact Finset.sup'_insert ht x
      rw [heq]
      exact (measurable_pi_apply a).max (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using measurable_pi_apply a

private lemma natCast_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℕ) :
    ((s.sup' hs x : ℕ) : ℝ) = s.sup' hs (fun i ↦ (x i : ℝ)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs x
    rw [hmax]
    exact Finset.le_sup' (fun j ↦ (x j : ℝ)) hi
  · refine Finset.sup'_le hs (a := ((s.sup' hs x : ℕ) : ℝ)) (fun i ↦ (x i : ℝ)) fun i hi ↦ ?_
    exact Nat.cast_le.mpr (Finset.le_sup' x hi)

/-- The distribution of the maximum of `n` independent random variables on `ℝ` with common law
`μ`, totalized to `Measure.dirac 0` at `n = 0`. -/
@[expose] def iidMaxRealMeasure (n : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  if h : n = 0 then Measure.dirac 0
  else
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x)

/-- Unapplied definitional equality for `iidMaxRealMeasure`. -/
theorem iidMaxRealMeasure_def :
    iidMaxRealMeasure = fun (n : ℕ) (μ : Measure ℝ) ↦
      if h : n = 0 then Measure.dirac 0
      else
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
        (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) := rfl

/-- At `n = 0`, `iidMaxRealMeasure 0 μ` is `Measure.dirac 0`. -/
@[simp]
theorem iidMaxRealMeasure_zero (μ : Measure ℝ) : iidMaxRealMeasure 0 μ = Measure.dirac 0 :=
  dite_eq_left rfl

/-- Unfolding `iidMaxRealMeasure` for `n ≠ 0`. -/
theorem iidMaxRealMeasure_of_ne_zero {n : ℕ} (hn : n ≠ 0) (μ : Measure ℝ) :
    iidMaxRealMeasure n μ =
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
  dite_eq_right hn

/-- The distribution of the maximum of `N` i.i.d. random variables with marginal law `μ` on `ℝ`,
where `N` follows `zeroTruncatedPoissonMeasure θ`. -/
@[expose] def ztpMaxRealMeasure (θ : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (zeroTruncatedPoissonMeasure θ).bind (fun n ↦ iidMaxRealMeasure n μ)

/-- Unapplied definitional equality for `ztpMaxRealMeasure`. -/
theorem ztpMaxRealMeasure_def :
    ztpMaxRealMeasure = fun (θ : ℝ) (μ : Measure ℝ) ↦
      (zeroTruncatedPoissonMeasure θ).bind (fun n ↦ iidMaxRealMeasure n μ) := rfl

/-- `iidMaxRealMeasure n μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_iidMaxRealMeasure (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidMaxRealMeasure n μ) := by
  by_cases hn : n = 0
  · subst hn; rw [iidMaxRealMeasure_zero]; infer_instance
  · rw [iidMaxRealMeasure_of_ne_zero hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_finset_sup' Finset.univ Finset.univ_nonempty).aemeasurable).mpr inferInstance

/-- For `θ > 0` and a probability measure `μ` on `ℝ`, `ztpMaxRealMeasure θ μ` is a probability
measure. -/
theorem isProbabilityMeasure_ztpMaxRealMeasure {θ : ℝ} (hθ : 0 < θ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ztpMaxRealMeasure θ μ) := by
  have := isProbabilityMeasure_zeroTruncatedPoissonMeasure hθ
  exact MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Cumulative distribution function of `iidMaxRealMeasure n μ`. -/
theorem cdf_iidMaxRealMeasure (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (iidMaxRealMeasure n μ) x =
      if n = 0 then (if 0 ≤ x then 1 else 0) else (cdf μ x) ^ n := by
  rw [cdf_eq_real]
  by_cases hn : n = 0
  · subst hn
    rw [iidMaxRealMeasure_zero, ite_eq_left rfl, measureReal_def]
    split_ifs with hx
    · rw [Measure.dirac_apply_of_mem (mem_Iic.mpr hx)]; simp
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem (mem_Iic.not.mpr hx)]
      simp
  · rw [ite_eq_right hn, iidMaxRealMeasure_of_ne_zero hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    have hmeas :=
      measurable_finset_sup' (α := ℝ) (Finset.univ : Finset (Fin n)) Finset.univ_nonempty
    rw [map_measureReal_apply hmeas measurableSet_Iic]
    have hpre : (fun y : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty y) ⁻¹' Set.Iic x =
        Set.univ.pi (fun _ : Fin n ↦ Set.Iic x) := by
      ext y
      simp only [mem_preimage, mem_Iic, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
        mem_univ_pi]
    rw [hpre, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, ← cdf_eq_real]

/-- Cumulative distribution function of `ztpMaxRealMeasure θ μ` for `θ > 0`:
`cdf (ztpMaxRealMeasure θ μ) x = (exp (θ * cdf μ x) - 1) / (exp θ - 1)`. -/
theorem cdf_ztpMaxRealMeasure {θ : ℝ} (hθ : 0 < θ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    cdf (ztpMaxRealMeasure θ μ) x =
      (Real.exp (θ * cdf μ x) - 1) / (Real.exp θ - 1) := by
  have := isProbabilityMeasure_ztpMaxRealMeasure hθ μ
  rw [cdf_eq_real, ztpMaxRealMeasure,
    MeasureTheory.Measure.bind_apply_real Measurable.of_discrete.aemeasurable measurableSet_Iic
      (Filter.Eventually.of_forall fun n ↦ measure_ne_top _ _)]
  have hae :
      (fun n : ℕ ↦ (iidMaxRealMeasure n μ).real (Set.Iic x)) =ᵐ[zeroTruncatedPoissonMeasure θ]
        fun n : ℕ ↦ (cdf μ x) ^ n := by
    have h0 : ({0} : Set ℕ)ᶜ ∈ ae (zeroTruncatedPoissonMeasure θ) := by
      rw [mem_ae_iff, compl_compl, zeroTruncatedPoissonMeasure_zero_singleton]
    filter_upwards [h0] with n hn
    rw [← cdf_eq_real, cdf_iidMaxRealMeasure, ite_eq_right (mem_singleton_iff.not.mp hn)]
  rw [integral_congr_ae hae, integral_pow_zeroTruncatedPoissonMeasure hθ]

private lemma integrable_and_integral_iidMaxRealMeasure_le (n : ℕ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : 0 ≤ᵐ[μ] id) (hμ : Integrable id μ) :
    Integrable id (iidMaxRealMeasure n μ) ∧
      0 ≤ᵐ[iidMaxRealMeasure n μ] id ∧
      ∫ x, x ∂iidMaxRealMeasure n μ ≤ (n : ℝ) * ∫ x, x ∂μ := by
  by_cases hn : n = 0
  · subst hn
    rw [iidMaxRealMeasure_zero]
    refine ⟨integrable_dirac (by simp), ?_, by simp⟩
    filter_upwards [(ae_dirac_iff measurableSet_Ici).mpr (mem_Ici.mpr le_rfl)] with x hx
    exact hx
  · rw [iidMaxRealMeasure_of_ne_zero hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let P_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
    let g : (Fin n → ℝ) → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty y
    have hg_meas : Measurable g := measurable_finset_sup' Finset.univ Finset.univ_nonempty
    have hcoord_nonneg : ∀ᵐ y ∂P_pi, ∀ i : Fin n, 0 ≤ y i := by
      rw [eventually_all]
      intro i
      have hmap : P_pi.map (fun y : Fin n → ℝ ↦ y i) = μ :=
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
      have hμ0' : ∀ᵐ y ∂P_pi.map (fun y : Fin n → ℝ ↦ y i), 0 ≤ y := by rwa [hmap]
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ici).mp hμ0'
    have hcoord_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ y i) P_pi := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hμ
    have hsum_int_set :
        ∀ s : Finset (Fin n), Integrable (fun y : Fin n → ℝ ↦ ∑ i ∈ s, y i) P_pi := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact integrable_zero (Fin n → ℝ) ℝ P_pi
      | @insert a t ha ih =>
        simpa only [Finset.sum_insert ha] using (hcoord_int a).fun_add ih
    have hsum_int : Integrable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) P_pi :=
      hsum_int_set Finset.univ
    have hg_bound : ∀ᵐ y ∂P_pi, ‖g y‖ ≤ ∑ i : Fin n, y i := by
      filter_upwards [hcoord_nonneg] with y hy
      have hnonneg : 0 ≤ g y :=
        le_trans (hy (Classical.arbitrary (Fin n))) (Finset.le_sup' y (Finset.mem_univ _))
      rw [Real.norm_of_nonneg hnonneg]
      exact Finset.sup'_le Finset.univ_nonempty y fun i _ ↦
        Finset.single_le_sum (fun j _ ↦ hy j) (Finset.mem_univ i)
    have hg_int : Integrable g P_pi := hsum_int.mono' hg_meas.aestronglyMeasurable hg_bound
    have hg_nonneg_pi : ∀ᵐ y ∂P_pi, 0 ≤ g y := by
      filter_upwards [hcoord_nonneg] with y hy
      exact le_trans (hy (Classical.arbitrary (Fin n))) (Finset.le_sup' y (Finset.mem_univ _))
    refine ⟨(integrable_map_measure aestronglyMeasurable_id hg_meas.aemeasurable).mpr hg_int,
      (ae_map_iff hg_meas.aemeasurable measurableSet_Ici).mpr hg_nonneg_pi, ?_⟩
    change ∫ x, x ∂P_pi.map g ≤ _
    rw [integral_map (f := fun z : ℝ ↦ z) hg_meas.aemeasurable aestronglyMeasurable_id]
    have hle : ∫ y, g y ∂P_pi ≤ ∫ y, ∑ i : Fin n, y i ∂P_pi := by
      refine integral_mono_ae hg_int hsum_int ?_
      filter_upwards [hcoord_nonneg] with y hy
      exact Finset.sup'_le Finset.univ_nonempty y fun i _ ↦
        Finset.single_le_sum (fun j _ ↦ hy j) (Finset.mem_univ i)
    refine hle.trans_eq ?_
    have hsum_eq : (∫ y, ∑ i : Fin n, y i ∂P_pi) = ∑ i : Fin n, ∫ y, y i ∂P_pi := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have hint_add := integral_add (hcoord_int a) (hsum_int_set t)
        simpa only [Finset.sum_insert ha, Pi.add_apply, ih] using hint_add
    rw [hsum_eq]
    have hcoord_eq : ∀ i : Fin n, ∫ y, y i ∂P_pi = ∫ x, x ∂μ := by
      intro i
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq]
      exact (integral_map (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) i).aemeasurable
        aestronglyMeasurable_id).symm
    simp [hcoord_eq]

/-- The identity observable is integrable against `ztpMaxRealMeasure θ μ` whenever `μ` is a
nonnegatively supported probability measure with finite mean. -/
theorem integrable_id_ztpMaxRealMeasure (θ : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : 0 ≤ᵐ[μ] id) (hμ : Integrable id μ) :
    Integrable id (ztpMaxRealMeasure θ μ) := by
  rw [ztpMaxRealMeasure,
    MeasureTheory.Measure.integrable_bind_iff Measurable.of_discrete aestronglyMeasurable_id]
  refine ⟨Filter.Eventually.of_forall fun n ↦
    (integrable_and_integral_iidMaxRealMeasure_le n hμ0 hμ).1, ?_⟩
  have hmaj : Integrable (fun n : ℕ ↦ (n : ℝ) * ∫ x, x ∂μ) (zeroTruncatedPoissonMeasure θ) :=
    (integrable_natCast_zeroTruncatedPoissonMeasure θ).mul_const _
  refine hmaj.mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [id_eq]
  obtain ⟨_, hnonneg, hle⟩ := integrable_and_integral_iidMaxRealMeasure_le n hμ0 hμ
  have hnorm : ∫ x, ‖x‖ ∂iidMaxRealMeasure n μ = ∫ x, x ∂iidMaxRealMeasure n μ := by
    refine integral_congr_ae ?_
    filter_upwards [hnonneg] with x hx
    exact Real.norm_of_nonneg hx
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm]
  exact hle

/-- Expectation upper bound for `ztpMaxRealMeasure θ μ` when `μ` is supported on `[0, ∞)`:
`∫ x, x ∂ztpMaxRealMeasure θ μ ≤ (θ / (1 - exp (-θ))) * ∫ x, x ∂μ`. -/
theorem integral_ztpMaxRealMeasure_le {θ : ℝ} (hθ : 0 < θ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : 0 ≤ᵐ[μ] id) (hμ : Integrable id μ) :
    ∫ x, x ∂ztpMaxRealMeasure θ μ ≤
      (θ / (1 - Real.exp (-θ))) * ∫ x, x ∂μ := by
  have hint := integrable_id_ztpMaxRealMeasure θ hμ0 hμ
  rw [ztpMaxRealMeasure] at hint ⊢
  rw [MeasureTheory.Measure.integral_bind (f := fun x : ℝ ↦ x)
    Measurable.of_discrete.aemeasurable hint]
  have hcomp_int : Integrable (fun n : ℕ ↦ ∫ x, x ∂iidMaxRealMeasure n μ)
      (zeroTruncatedPoissonMeasure θ) :=
    MeasureTheory.Measure.integrable_integral_bind (f := fun x : ℝ ↦ x) Measurable.of_discrete hint
  have hmaj : Integrable (fun n : ℕ ↦ (n : ℝ) * ∫ x, x ∂μ) (zeroTruncatedPoissonMeasure θ) :=
    (integrable_natCast_zeroTruncatedPoissonMeasure θ).mul_const _
  calc
    ∫ n, (∫ x, x ∂iidMaxRealMeasure n μ) ∂zeroTruncatedPoissonMeasure θ
        ≤ ∫ n, ((n : ℝ) * ∫ x, x ∂μ) ∂zeroTruncatedPoissonMeasure θ :=
      integral_mono_ae hcomp_int hmaj
        (Filter.Eventually.of_forall fun n ↦
          (integrable_and_integral_iidMaxRealMeasure_le n hμ0 hμ).2.2)
    _ = (∫ n : ℕ, (n : ℝ) ∂zeroTruncatedPoissonMeasure θ) * ∫ x, x ∂μ :=
      integral_mul_const _ _
    _ = (θ / (1 - Real.exp (-θ))) * ∫ x, x ∂μ := by
      rw [integral_natCast_zeroTruncatedPoissonMeasure hθ]

/-! ### Maxima of i.i.d. sequences on `ℕ` and zero-truncated Poisson mixtures -/

/-- The distribution of the maximum of `n` independent random variables on `ℕ` with common law
`μ`, totalized to `Measure.dirac 0` at `n = 0`. -/
@[expose] def iidMaxNatMeasure (n : ℕ) (μ : Measure ℕ) : Measure ℕ :=
  if h : n = 0 then Measure.dirac 0
  else
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x)

/-- Unapplied definitional equality for `iidMaxNatMeasure`. -/
theorem iidMaxNatMeasure_def :
    iidMaxNatMeasure = fun (n : ℕ) (μ : Measure ℕ) ↦
      if h : n = 0 then Measure.dirac 0
      else
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
        (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) := rfl

/-- At `n = 0`, `iidMaxNatMeasure 0 μ` is `Measure.dirac 0`. -/
@[simp]
theorem iidMaxNatMeasure_zero (μ : Measure ℕ) : iidMaxNatMeasure 0 μ = Measure.dirac 0 :=
  dite_eq_left rfl

/-- Unfolding `iidMaxNatMeasure` for `n ≠ 0`. -/
theorem iidMaxNatMeasure_of_ne_zero {n : ℕ} (hn : n ≠ 0) (μ : Measure ℕ) :
    iidMaxNatMeasure n μ =
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
  dite_eq_right hn

/-- The distribution of the maximum of `N` i.i.d. random variables with marginal law `μ` on `ℕ`,
where `N` follows `zeroTruncatedPoissonMeasure θ`. -/
@[expose] def ztpMaxNatMeasure (θ : ℝ) (μ : Measure ℕ) : Measure ℕ :=
  (zeroTruncatedPoissonMeasure θ).bind (fun n ↦ iidMaxNatMeasure n μ)

/-- Unapplied definitional equality for `ztpMaxNatMeasure`. -/
theorem ztpMaxNatMeasure_def :
    ztpMaxNatMeasure = fun (θ : ℝ) (μ : Measure ℕ) ↦
      (zeroTruncatedPoissonMeasure θ).bind (fun n ↦ iidMaxNatMeasure n μ) := rfl

/-- `iidMaxNatMeasure n μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_iidMaxNatMeasure (n : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidMaxNatMeasure n μ) := by
  by_cases hn : n = 0
  · subst hn; rw [iidMaxNatMeasure_zero]; infer_instance
  · rw [iidMaxNatMeasure_of_ne_zero hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance

/-- For `θ > 0` and a probability measure `μ` on `ℕ`, `ztpMaxNatMeasure θ μ` is a probability
measure. -/
theorem isProbabilityMeasure_ztpMaxNatMeasure {θ : ℝ} (hθ : 0 < θ) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ztpMaxNatMeasure θ μ) := by
  have := isProbabilityMeasure_zeroTruncatedPoissonMeasure hθ
  exact MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ inferInstance)

/-- Cumulative distribution function `(iidMaxNatMeasure n μ).real {m | m ≤ k}` on `ℕ`. -/
theorem iidMaxNatMeasure_real_Iic (n : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    (iidMaxNatMeasure n μ).real {m | m ≤ k} =
      if n = 0 then 1 else (μ.real {m | m ≤ k}) ^ n := by
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, iidMaxNatMeasure_zero, measureReal_def,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_mem (s := {m : ℕ | m ≤ k}) (a := (0 : ℕ))
        (Set.mem_ofPred.mpr (Nat.zero_le k)) (1 : ℕ → ℝ≥0∞)]
    simp
  · rw [ite_eq_right hn, iidMaxNatMeasure_of_ne_zero hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    rw [map_measureReal_apply Measurable.of_discrete
      (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | m ≤ k})]
    have hpre : (fun y : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty y) ⁻¹' {m | m ≤ k} =
        Set.univ.pi (fun _ : Fin n ↦ {m | m ≤ k}) := by
      ext y
      simp only [mem_preimage, Set.mem_ofPred, Finset.sup'_le_iff, Finset.mem_univ,
        forall_true_left, mem_univ_pi]
    rw [hpre, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def]

/-- Cumulative distribution function `(ztpMaxNatMeasure θ μ).real {m | m ≤ k}` for `θ > 0`. -/
theorem ztpMaxNatMeasure_real_Iic {θ : ℝ} (hθ : 0 < θ) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) :
    (ztpMaxNatMeasure θ μ).real {m | m ≤ k} =
      (Real.exp (θ * μ.real {m | m ≤ k}) - 1) / (Real.exp θ - 1) := by
  have := isProbabilityMeasure_ztpMaxNatMeasure hθ μ
  rw [ztpMaxNatMeasure,
    MeasureTheory.Measure.bind_apply_real Measurable.of_discrete.aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | m ≤ k})
      (Filter.Eventually.of_forall fun n ↦ measure_ne_top _ _)]
  have hae : (fun n : ℕ ↦ (iidMaxNatMeasure n μ).real {m | m ≤ k}) =ᵐ[zeroTruncatedPoissonMeasure θ]
      fun n : ℕ ↦ (μ.real {m | m ≤ k}) ^ n := by
    have h0 : ({0} : Set ℕ)ᶜ ∈ ae (zeroTruncatedPoissonMeasure θ) := by
      rw [mem_ae_iff, compl_compl, zeroTruncatedPoissonMeasure_zero_singleton]
    filter_upwards [h0] with n hn
    rw [iidMaxNatMeasure_real_Iic, ite_eq_right (mem_singleton_iff.not.mp hn)]
  rw [integral_congr_ae hae, integral_pow_zeroTruncatedPoissonMeasure hθ]

private lemma map_natCast_iidMaxNatMeasure (n : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (iidMaxNatMeasure n μ).map (Nat.cast : ℕ → ℝ) =
      iidMaxRealMeasure n (μ.map (Nat.cast : ℕ → ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    rw [iidMaxNatMeasure_zero, iidMaxRealMeasure_zero, Measure.map_dirac' Measurable.of_discrete]
    simp
  · rw [iidMaxNatMeasure_of_ne_zero hn, iidMaxRealMeasure_of_ne_zero hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    have hmeas_sup_nat : Measurable (fun x : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
      Measurable.of_discrete
    have hmeas_sup_real :
        Measurable (fun x : Fin n → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
      measurable_finset_sup' Finset.univ Finset.univ_nonempty
    have hmeas_pi_cast : Measurable (fun x : Fin n → ℕ ↦ fun i : Fin n ↦ (x i : ℝ)) :=
      Measurable.of_eval fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
    rw [Measure.map_map Measurable.of_discrete hmeas_sup_nat]
    have hpi_map : (Measure.pi fun _ : Fin n ↦ μ).map
        (fun x : Fin n → ℕ ↦ fun i : Fin n ↦ (x i : ℝ)) =
        Measure.pi fun _ : Fin n ↦ μ.map (Nat.cast : ℕ → ℝ) := by
      rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
      exact Measure.infinitePi_map_pi (fun _ : Fin n ↦ μ)
        (f := fun (_ : Fin n) (k : ℕ) ↦ (k : ℝ)) fun _ ↦ Measurable.of_discrete
    rw [← hpi_map, Measure.map_map hmeas_sup_real hmeas_pi_cast]
    congr 1
    ext x
    exact natCast_finset_sup' Finset.univ Finset.univ_nonempty x

private lemma map_natCast_ztpMaxNatMeasure (θ : ℝ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (ztpMaxNatMeasure θ μ).map (Nat.cast : ℕ → ℝ) =
      ztpMaxRealMeasure θ (μ.map (Nat.cast : ℕ → ℝ)) := by
  rw [ztpMaxNatMeasure, ztpMaxRealMeasure,
    Measure.map_bind (m := zeroTruncatedPoissonMeasure θ) (f := fun n ↦ iidMaxNatMeasure n μ)
      (g := (Nat.cast : ℕ → ℝ)) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
  congr 1
  funext n
  exact map_natCast_iidMaxNatMeasure n μ

/-- The natural-to-real cast is integrable against `ztpMaxNatMeasure θ μ` whenever `μ` is a
probability measure on `ℕ` with finite mean. -/
theorem integrable_natCast_ztpMaxNatMeasure (θ : ℝ) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : Integrable (Nat.cast : ℕ → ℝ) μ) :
    Integrable (Nat.cast : ℕ → ℝ) (ztpMaxNatMeasure θ μ) := by
  have hcast_nonneg : 0 ≤ᵐ[μ.map (Nat.cast : ℕ → ℝ)] id := by
    change ∀ᵐ y ∂μ.map (Nat.cast : ℕ → ℝ), 0 ≤ y
    rw [ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun n : ℕ ↦ Nat.cast_nonneg n
  have hcast_int : Integrable id (μ.map (Nat.cast : ℕ → ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hμ
  have hreal := integrable_id_ztpMaxRealMeasure θ hcast_nonneg hcast_int
  rw [← map_natCast_ztpMaxNatMeasure θ μ] at hreal
  exact (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
    hreal

/-- Expectation upper bound for `ztpMaxNatMeasure θ μ` when `μ` has finite mean:
`∫ m, (m : ℝ) ∂ztpMaxNatMeasure θ μ ≤ (θ / (1 - exp (-θ))) * ∫ m, (m : ℝ) ∂μ`. -/
theorem integral_natCast_ztpMaxNatMeasure_le {θ : ℝ} (hθ : 0 < θ) {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : Integrable (Nat.cast : ℕ → ℝ) μ) :
    ∫ m : ℕ, (m : ℝ) ∂ztpMaxNatMeasure θ μ ≤
      (θ / (1 - Real.exp (-θ))) * ∫ m : ℕ, (m : ℝ) ∂μ := by
  have hcast_nonneg : 0 ≤ᵐ[μ.map (Nat.cast : ℕ → ℝ)] id := by
    change ∀ᵐ y ∂μ.map (Nat.cast : ℕ → ℝ), 0 ≤ y
    rw [ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun n : ℕ ↦ Nat.cast_nonneg n
  have hcast_int : Integrable id (μ.map (Nat.cast : ℕ → ℝ)) :=
    (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hμ
  have hreal := integral_ztpMaxRealMeasure_le hθ hcast_nonneg hcast_int
  rw [← map_natCast_ztpMaxNatMeasure θ μ,
    integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable aestronglyMeasurable_id,
    integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
      aestronglyMeasurable_id] at hreal
  exact hreal

/-! ### Stopped i.i.d. maximum law bridges -/

private lemma measurable_stoppedMax_pair {α : Type*} [MeasurableSpace α] [SemilatticeSup α] [Zero α]
    (hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty), Measurable (fun x : ℕ → α ↦ s.sup' hs x)) :
    Measurable (fun p : ℕ × (ℕ → α) ↦
      if h : 1 ≤ p.1 then (Finset.Icc 1 p.1).sup' (Finset.nonempty_Icc.mpr h) p.2 else 0) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]
    exact hsup (Finset.Icc 1 n) (Finset.nonempty_Icc.mpr hn)
  · simp only [hn, ↓reduceDIte]
    exact measurable_const

private lemma infinitePi_map_stoppedMax_slice {α : Type*} [MeasurableSpace α] [SemilatticeSup α]
    [Zero α]
    (hsup_fin : ∀ (n : ℕ) [Nonempty (Fin n)],
      Measurable (fun y : Fin n → α ↦ Finset.univ.sup' Finset.univ_nonempty y))
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x : ℕ → α ↦
        if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) x else 0) =
      if h : n = 0 then Measure.dirac 0
      else
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
        (Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ Finset.univ.sup' Finset.univ_nonempty y) := by
  by_cases hn : n = 0
  · subst hn
    simp only [not_le_of_gt Nat.zero_lt_one, ↓reduceDIte]
    rw [Measure.map_const (μ := Measure.infinitePi fun _ : ℕ ↦ μ) (c := (0 : α)),
      measure_univ, one_smul]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp only [hn1, ↓reduceDIte, hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let shift : Fin n → ℕ := fun j ↦ j.1 + 1
    have hshift_inj : Function.Injective shift := fun a b h ↦ Fin.ext (Nat.succ.inj h)
    have hproj :
        (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x : ℕ → α ↦ fun j : Fin n ↦ x (shift j)) =
          Measure.pi fun _ : Fin n ↦ μ := by
      rw [Measure.map_infinitePi_infinitePi_of_inj hshift_inj, Measure.infinitePi_eq_pi]
    have hmeas_proj : Measurable (fun x : ℕ → α ↦ fun j : Fin n ↦ x (shift j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (shift j)
    rw [← hproj, Measure.map_map (hsup_fin n) hmeas_proj]
    congr 1
    ext x
    simp only [Function.comp_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (Finset.nonempty_Icc.mpr hn1) x fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      let j : Fin n := ⟨i - 1, by omega⟩
      have hj : shift j = i := by simp only [shift, j]; omega
      rw [← hj]
      exact Finset.le_sup' (s := Finset.univ) (fun k : Fin n ↦ x (shift k)) (Finset.mem_univ j)
    · refine Finset.sup'_le Finset.univ_nonempty (fun k : Fin n ↦ x (shift k)) fun j _ ↦ ?_
      have hj : shift j ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        have := j.2
        simp only [shift]
        omega
      exact Finset.le_sup' (s := Finset.Icc 1 n) x hj

private lemma hasLaw_stoppedMax_aux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [SemilatticeSup α] [Zero α]
    (hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty), Measurable (fun x : ℕ → α ↦ s.sup' hs x))
    (hsup_fin : ∀ (n : ℕ) [Nonempty (Fin n)],
      Measurable (fun y : Fin n → α ↦ Finset.univ.sup' Finset.univ_nonempty y))
    {P : Measure Ω} {ν : Measure ℕ} [IsFiniteMeasure ν] {μ : Measure α} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {X : ℕ → Ω → α}
    (hN : HasLaw N ν P) (hX : ∀ i, HasLaw (X i) μ P)
    (hindepX : iIndepFun X P) (hindepNX : IndepFun N (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ if h : 1 ≤ N ω then
        (Finset.Icc 1 (N ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ X i ω) else 0)
      (ν.bind fun n ↦
        if h : n = 0 then Measure.dirac 0
        else
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
          (Measure.pi fun _ : Fin n ↦ μ).map (fun y ↦ Finset.univ.sup' Finset.univ_nonempty y))
      P := by
  have hP_fin : IsFiniteMeasure P := hN.isFiniteMeasure
  have hX_aem : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
  have hX_law : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hindepX.hasLaw_infinitePi hX hX_aem
  have hpair_law : HasLaw (fun ω ↦ (N ω, fun i ↦ X i ω))
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) P :=
    hindepNX.hasLaw_prod hN hX_law
  have hF_meas := measurable_stoppedMax_pair hsup
  have hF_law : HasLaw (fun p : ℕ × (ℕ → α) ↦
      if h : 1 ≤ p.1 then (Finset.Icc 1 p.1).sup' (Finset.nonempty_Icc.mpr h) p.2 else 0)
      ((ν.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map (fun p : ℕ × (ℕ → α) ↦
        if h : 1 ≤ p.1 then (Finset.Icc 1 p.1).sup' (Finset.nonempty_Icc.mpr h) p.2 else 0))
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) :=
    hasLaw_map hF_meas.aemeasurable
  have hcomp_law := hF_law.fun_comp hpair_law
  refine ⟨hcomp_law.aemeasurable, ?_⟩
  rw [hcomp_law.map_eq]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hF_meas hs, Measure.prod_apply (hF_meas hs),
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun n ↦ ?_
  rw [← infinitePi_map_stoppedMax_slice hsup_fin μ n]
  exact (Measure.map_apply (hF_meas.comp (measurable_const.prodMk measurable_id)) hs).symm

/-- Given a zero-truncated Poisson count `N` independent of an i.i.d. sequence `(X_i)_{i ≥ 1}` of
real random variables with marginal law `μ`, the stopped maximum `max_{1 ≤ i ≤ N} X_i` has law
`ztpMaxRealMeasure θ μ`. -/
theorem hasLaw_stoppedMax_zeroTruncatedPoisson_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {X : ℕ → Ω → ℝ}
    (hN : HasLaw N (zeroTruncatedPoissonMeasure θ) P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hindepX : iIndepFun X P)
    (hindepNX : IndepFun N (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ if h : 1 ≤ N ω then
        (Finset.Icc 1 (N ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ X i ω) else 0)
      (ztpMaxRealMeasure θ μ) P := by
  by_cases hθ : 0 < θ
  · have := isProbabilityMeasure_zeroTruncatedPoissonMeasure hθ
    exact hasLaw_stoppedMax_aux (fun s hs ↦ measurable_finset_sup' s hs)
      (fun _ _ ↦ measurable_finset_sup' Finset.univ Finset.univ_nonempty) hN hX hindepX hindepNX
  · rw [zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)] at hN
    rw [ztpMaxRealMeasure, zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)]
    exact hasLaw_stoppedMax_aux (fun s hs ↦ measurable_finset_sup' s hs)
      (fun _ _ ↦ measurable_finset_sup' Finset.univ Finset.univ_nonempty) hN hX hindepX hindepNX

/-- Pushforward measure equality form of `hasLaw_stoppedMax_zeroTruncatedPoisson_real`. -/
theorem map_stoppedMax_zeroTruncatedPoisson_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {X : ℕ → Ω → ℝ}
    (hN : HasLaw N (zeroTruncatedPoissonMeasure θ) P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hindepX : iIndepFun X P)
    (hindepNX : IndepFun N (fun ω i ↦ X i ω) P) :
    P.map (fun ω ↦ if h : 1 ≤ N ω then
        (Finset.Icc 1 (N ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ X i ω) else 0) =
      ztpMaxRealMeasure θ μ :=
  (hasLaw_stoppedMax_zeroTruncatedPoisson_real hN hX hindepX hindepNX).map_eq

/-- Given a zero-truncated Poisson count `N` independent of an i.i.d. sequence `(X_i)_{i ≥ 1}` of
`ℕ`-valued random variables with marginal law `μ`, the stopped maximum `max_{1 ≤ i ≤ N} X_i` has
law `ztpMaxNatMeasure θ μ`. -/
theorem hasLaw_stoppedMax_zeroTruncatedPoisson_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hN : HasLaw N (zeroTruncatedPoissonMeasure θ) P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hindepX : iIndepFun X P)
    (hindepNX : IndepFun N (fun ω i ↦ X i ω) P) :
    HasLaw (fun ω ↦ if h : 1 ≤ N ω then
        (Finset.Icc 1 (N ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ X i ω) else 0)
      (ztpMaxNatMeasure θ μ) P := by
  by_cases hθ : 0 < θ
  · have := isProbabilityMeasure_zeroTruncatedPoissonMeasure hθ
    exact hasLaw_stoppedMax_aux (fun s hs ↦ measurable_finset_sup' s hs)
      (fun _ _ ↦ measurable_finset_sup' Finset.univ Finset.univ_nonempty) hN hX hindepX hindepNX
  · rw [zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)] at hN
    rw [ztpMaxNatMeasure, zeroTruncatedPoissonMeasure_of_nonpos (not_lt.mp hθ)]
    exact hasLaw_stoppedMax_aux (fun s hs ↦ measurable_finset_sup' s hs)
      (fun _ _ ↦ measurable_finset_sup' Finset.univ Finset.univ_nonempty) hN hX hindepX hindepNX

/-- Pushforward measure equality form of `hasLaw_stoppedMax_zeroTruncatedPoisson_nat`. -/
theorem map_stoppedMax_zeroTruncatedPoisson_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {X : ℕ → Ω → ℕ}
    (hN : HasLaw N (zeroTruncatedPoissonMeasure θ) P)
    (hX : ∀ i, HasLaw (X i) μ P)
    (hindepX : iIndepFun X P)
    (hindepNX : IndepFun N (fun ω i ↦ X i ω) P) :
    P.map (fun ω ↦ if h : 1 ≤ N ω then
        (Finset.Icc 1 (N ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ X i ω) else 0) =
      ztpMaxNatMeasure θ μ :=
  (hasLaw_stoppedMax_zeroTruncatedPoisson_nat hN hX hindepX hindepNX).map_eq

/-! ### Non-vacuity witness lemmas -/

/-- Non-vacuity witness for `zeroTruncatedPoissonMeasure`: at `θ = 1`, it is a probability measure
on `ℕ` with zero mass at `0` and strictly positive expectation. -/
theorem exists_pos_zeroTruncatedPoissonMeasure :
    ∃ θ : ℝ, 0 < θ ∧
      IsProbabilityMeasure (zeroTruncatedPoissonMeasure θ) ∧
      zeroTruncatedPoissonMeasure θ {0} = 0 ∧
      0 < ∫ n : ℕ, (n : ℝ) ∂zeroTruncatedPoissonMeasure θ := by
  refine ⟨1, zero_lt_one, isProbabilityMeasure_zeroTruncatedPoissonMeasure zero_lt_one,
    zeroTruncatedPoissonMeasure_zero_singleton 1, ?_⟩
  rw [integral_natCast_zeroTruncatedPoissonMeasure zero_lt_one]
  exact div_pos zero_lt_one (one_sub_exp_neg_pos zero_lt_one)

/-- Non-vacuity witness for `ztpMaxRealMeasure`: at `θ = 1` and `μ = Measure.dirac 0`, the stopped
maximum measure is a probability measure satisfying the closed-form CDF identity at `0`. -/
theorem exists_pos_ztpMaxRealMeasure_witness :
    ∃ (θ : ℝ) (μ : Measure ℝ), 0 < θ ∧
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure (ztpMaxRealMeasure θ μ) ∧
      cdf (ztpMaxRealMeasure θ μ) 0 = (Real.exp (θ * cdf μ 0) - 1) / (Real.exp θ - 1) := by
  refine ⟨1, Measure.dirac 0, zero_lt_one, inferInstance,
    isProbabilityMeasure_ztpMaxRealMeasure zero_lt_one (Measure.dirac 0), ?_⟩
  exact cdf_ztpMaxRealMeasure zero_lt_one (Measure.dirac 0) 0

/-- Non-vacuity witness for `shiftedGeometricMeasure`: at `p = 1 / 2`, it is a probability measure
with zero mass at `0` and mean `2`. -/
theorem exists_pos_shiftedGeometricMeasure_witness :
    ∃ p : unitInterval, p ≠ 0 ∧
      IsProbabilityMeasure (shiftedGeometricMeasure p) ∧
      shiftedGeometricMeasure p {0} = 0 ∧
      ∫ n : ℕ, (n : ℝ) ∂shiftedGeometricMeasure p = 2 := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : p ≠ 0 := by
    intro h
    have : (p : ℝ) = 0 := congr_arg Subtype.val h
    dsimp only [p] at this
    norm_num at this
  refine ⟨p, hp, inferInstance, shiftedGeometricMeasure_singleton_zero p, ?_⟩
  rw [integral_natCast_shiftedGeometricMeasure hp]
  dsimp only [p]
  norm_num

end ProbabilityTheory

end
end
