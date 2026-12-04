/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.HermiteLpNorm
public import Mathlib.Probability.HasLaw

import PaperLib.Analysis.SpecialFunctions.Mehler
import PaperLib.Probability.BrownianMotion.HermiteMartingale
import PaperLib.Probability.LogSobolev.Hypercontractivity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Gaussian Wick-Exponential `L^q` Moment Bounds and Hermite Hypercontractivity

This module establishes the sharp hypercontractive `L^q` upper bound for normalized probabilists'
Hermite polynomials under the standard Gaussian law, together with the quantitative `L^q` moment
bound for centered log-normal (Wick-exponential) fluctuations `exp (lam * Z - lam ^ 2 / 2) - 1`
and its general centered Gaussian and exact `L^2` counterparts:

1. **Gaussian Hermite hypercontractivity** (`ProbabilityTheory.normHermiteLpNorm_le_rpow`,
   `ProbabilityTheory.eLpNorm_normHermite_le`): combining the Mehler eigenfunction law for
   Hermite polynomials with Nelson's one-dimensional Gaussian hypercontractivity
   `ProbabilityTheory.hypercontractivity_mehler_gaussianReal_zero_one` at
   `p = 2` and `t = (1 / 2) * log (q - 1)` yields
   `normHermiteLpNorm q n ≤ (q - 1) ^ ((n : ℝ) / 2)` for every `q ≥ 2` and `n : ℕ`, and hence
   `eLpNorm (fun ω ↦ normHermite n (Z ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((q - 1) ^ (n / 2))`
   for any `Z` with `HasLaw Z (gaussianReal 0 1) P`.
2. **Centered log-normal `L^q` moment bounds**
   (`ProbabilityTheory.eLpNorm_exp_sub_half_sq_sub_one_le`,
   `ProbabilityTheory.eLpNorm_exp_centeredGaussian_sub_half_var_sub_one_le`): expanding the Wick
   exponential `exp (lam * Z - lam ^ 2 / 2) - 1 = ∑_{n=1}^∞ (lam ^ n / √(n!)) * normHermite n Z`
   via `ProbabilityTheory.hasSum_scaledHermite`, applying the `L^q` triangle inequality and Fatou's
   lemma (`MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`), invoking Hermite hypercontractivity term by
   term, and bounding the resulting series by Cauchy–Schwarz with
   `∑_{n=0}^∞ 2 ^ (-n) / (n + 1) = 2 * log 2` and
   `∑_{n=0}^∞ 2 ^ n * lam ^ (2 * n) * (q - 1) ^ n / n! = exp (2 * (q - 1) * lam ^ 2)` yields the
   bound `√(2 * log 2) * √(q - 1) * lam * exp ((q - 1) * lam ^ 2)` on
   `‖exp (lam * Z - lam ^ 2 / 2) - 1‖_{L^q(P)}`
   for every `q ≥ 2` and `lam ≥ 0`. Rescaling extends the estimate to any centered Gaussian `X`
   with law `gaussianReal 0 (σ ^ 2).toNNReal` (`σ ≥ 0`).
3. **Exact `L^2` variance identity**
   (`ProbabilityTheory.integral_exp_sub_half_sq_sub_one_sq`,
   `ProbabilityTheory.integral_exp_sub_half_sq_sub_one_sq_le`): exact second moment
   `∫ (exp (lam * Z - lam ^ 2 / 2) - 1) ^ 2 ∂P = exp (lam ^ 2) - 1 ≤ lam ^ 2 * exp (lam ^ 2)`.

## Main declarations

* `ProbabilityTheory.normHermiteLpNorm_le_rpow`: sharp hypercontractive upper bound
  `normHermiteLpNorm q n ≤ (q - 1) ^ ((n : ℝ) / 2)` for `2 ≤ q` and `n : ℕ`.
* `ProbabilityTheory.eLpNorm_normHermite_gaussianReal_le`: `eLpNorm` form of Hermite
  hypercontractivity under `gaussianReal 0 1`.
* `ProbabilityTheory.eLpNorm_normHermite_le`: `eLpNorm` form of Hermite hypercontractivity for any
  standard Gaussian random variable `Z` (`HasLaw Z (gaussianReal 0 1) P`).
* `ProbabilityTheory.eLpNorm_exp_sub_half_sq_sub_one_le`: centered log-normal `L^q` moment bound
  for `exp (lam * Z - lam ^ 2 / 2) - 1` when `HasLaw Z (gaussianReal 0 1) P`, `2 ≤ q`, `0 ≤ lam`.
* `ProbabilityTheory.eLpNorm_exp_centeredGaussian_sub_half_var_sub_one_le`: general centered
  Gaussian `L^q` moment bound for `exp (X - σ ^ 2 / 2) - 1` when
  `HasLaw X (gaussianReal 0 (σ ^ 2).toNNReal) P`, `2 ≤ q`, `0 ≤ σ`.
* `ProbabilityTheory.integral_exp_sub_half_sq_sub_one_sq`: exact `L^2` variance identity
  `∫ ω, (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) ^ 2 ∂P = Real.exp (lam ^ 2) - 1`.
* `ProbabilityTheory.integral_exp_sub_half_sq_sub_one_sq_le`: elementary upper bound
  `∫ ω, (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) ^ 2 ∂P ≤ lam ^ 2 * Real.exp (lam ^ 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Real
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Gaussian Hermite hypercontractivity -/

section HermiteHypercontractivity

private lemma mehler_normHermite (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.Probability.mehler t (normHermite n) x =
      Real.exp (-(n : ℝ) * t) * normHermite n x := by
  have hfun : normHermite n =
      fun y : ℝ ↦ (Real.sqrt (n.factorial : ℝ))⁻¹ * aeval y (hermite n) := by
    funext y
    rw [normHermite_def, div_eq_inv_mul]
  rw [hfun, TauCeti.Probability.mehler_const_mul, TauCeti.Probability.mehler_aeval_hermite n ht x]
  ring

/-- **Gaussian Hermite hypercontractivity (`normHermiteLpNorm` form)**: for every `q ≥ 2` and
degree `n : ℕ`, the `L^q(gaussianReal 0 1)` norm of the `n`-th normalized probabilists' Hermite
polynomial satisfies `normHermiteLpNorm q n ≤ (q - 1) ^ ((n : ℝ) / 2)`. -/
theorem normHermiteLpNorm_le_rpow {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    normHermiteLpNorm q n ≤ (q - 1) ^ ((n : ℝ) / 2) := by
  have hq1_ge : (1 : ℝ) ≤ q - 1 := by linarith
  have hq1_pos : (0 : ℝ) < q - 1 := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  set t : ℝ := Real.log (q - 1) / 2 with ht_def
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hq1_ge) zero_le_two
  have hexp_neg_t : Real.exp (-t) = Real.sqrt ((2 - 1) / (q - 1)) := by
    rw [ht_def, show (2 - 1 : ℝ) / (q - 1) = (q - 1)⁻¹ by norm_num,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.mpr hq1_pos), Real.log_inv]
    congr 1
    ring
  have hhc := hypercontractivity_mehler_gaussianReal_zero_one (p := 2) (q := q) (t := t)
    (by norm_num) hq ht hexp_neg_t.le (continuous_normHermite n)
    (integrable_abs_normHermite_rpow_gaussianReal zero_le_two n)
  have hrhs_one : (∫ x, |normHermite n x| ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / (2 : ℝ)) = 1 := by
    simpa [normHermiteLpNorm_def] using normHermiteLpNorm_two_eq_one n
  have hexp_nt_pos : 0 < Real.exp (-(n : ℝ) * t) := Real.exp_pos _
  have hlhs_eq :
      (∫ x, |TauCeti.Probability.mehler t (normHermite n) x| ^ q ∂gaussianReal 0 1) ^ (1 / q) =
        Real.exp (-(n : ℝ) * t) * normHermiteLpNorm q n := by
    have hfn :
        (fun x : ℝ ↦ |TauCeti.Probability.mehler t (normHermite n) x| ^ q) =
          fun x : ℝ ↦ Real.exp (-(n : ℝ) * t) ^ q * |normHermite n x| ^ q := by
      funext x
      rw [mehler_normHermite n ht x, abs_mul, abs_of_pos hexp_nt_pos,
        Real.mul_rpow hexp_nt_pos.le (abs_nonneg _)]
    rw [hfn, integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hexp_nt_pos.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hexp_nt_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← normHermiteLpNorm_def]
  rw [hlhs_eq, hrhs_one] at hhc
  have hexp_inv : (Real.exp (-(n : ℝ) * t))⁻¹ = (q - 1) ^ ((n : ℝ) / 2) := by
    rw [← Real.exp_neg, Real.rpow_def_of_pos hq1_pos, ht_def]
    congr 1
    ring
  calc normHermiteLpNorm q n
    _ = (Real.exp (-(n : ℝ) * t))⁻¹ * (Real.exp (-(n : ℝ) * t) * normHermiteLpNorm q n) := by
      rw [← mul_assoc, inv_mul_cancel₀ hexp_nt_pos.ne', one_mul]
    _ ≤ (Real.exp (-(n : ℝ) * t))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hhc (inv_nonneg.mpr hexp_nt_pos.le)
    _ = (q - 1) ^ ((n : ℝ) / 2) := by rw [mul_one, hexp_inv]

/-- **Gaussian Hermite hypercontractivity (`eLpNorm` form on `gaussianReal 0 1`)**: for every
`q ≥ 2` and `n : ℕ`,
`eLpNorm (normHermite n) (ENNReal.ofReal q) (gaussianReal 0 1)` is bounded above by
`ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2))`. -/
theorem eLpNorm_normHermite_gaussianReal_le {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    eLpNorm (normHermite n) (ENNReal.ofReal q) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2)) := by
  have hq_pos : 0 < q := by linarith
  have hmem : MemLp (normHermite n) (ENNReal.ofReal q) (gaussianReal 0 1) :=
    memLp_normHermite_gaussianReal n ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, toReal_eLpNorm,
    ← normHermiteLpNorm_eq_lpNorm hq_pos n]
  exact ENNReal.ofReal_le_ofReal (normHermiteLpNorm_le_rpow hq n)

/-- **Gaussian Hermite hypercontractivity (`eLpNorm` form for a standard Gaussian variable)**: for
any random variable `Z` with `HasLaw Z (gaussianReal 0 1) P`, `2 ≤ q`, and `n : ℕ`,
`eLpNorm (fun ω ↦ normHermite n (Z ω)) (ENNReal.ofReal q) P ≤ ENNReal.ofReal ((q - 1) ^ (n / 2))`.
-/
theorem eLpNorm_normHermite_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    eLpNorm (fun ω ↦ normHermite n (Z ω)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2)) := by
  have heq :
      eLpNorm (fun ω ↦ normHermite n (Z ω)) (ENNReal.ofReal q) P =
        eLpNorm (normHermite n) (ENNReal.ofReal q) (gaussianReal 0 1) := by
    have hmap := eLpNorm_map_measure (p := ENNReal.ofReal q)
      (g := normHermite n) (f := Z) (μ := P)
      (hZ.map_eq.symm ▸ (stronglyMeasurable_normHermite n).aestronglyMeasurable) hZ.aemeasurable
    rw [hZ.map_eq] at hmap
    exact hmap.symm
  rw [heq]
  exact eLpNorm_normHermite_gaussianReal_le hq n

end HermiteHypercontractivity

/-! ### Series identities and Wick-exponential `L^q` moment bounds -/

section LogNormalMoment

private lemma hasSum_wickExp_sub_one (lam z : ℝ) :
    HasSum (fun n : ℕ ↦ (lam ^ (n + 1) / Real.sqrt (((n + 1).factorial : ℝ))) *
        normHermite (n + 1) z)
      (Real.exp (lam * z - lam ^ 2 / 2) - 1) := by
  have hgen := hasSum_scaledHermite 1 z lam
  rw [mul_one] at hgen
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ scaledHermite n 1 z * lam ^ n / (n ! : ℝ))
    1).mpr hgen
  simp only [Finset.sum_range_one, scaledHermite_zero, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  rw [scaledHermite_one_left, normHermite_def]
  have hsq : Real.sqrt ((n + 1).factorial : ℝ) * Real.sqrt ((n + 1).factorial : ℝ) =
      ((n + 1).factorial : ℝ) := Real.mul_self_sqrt hfac_pos.le
  rw [div_mul_div_comm, hsq]
  ring

private lemma hasSum_inv_two_pow_div_add_one :
    HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n / ((n : ℝ) + 1)) (2 * Real.log 2) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := (2 : ℝ)⁻¹) (by norm_num)
  have hmul := hlog.mul_left (2 : ℝ)
  have hrhs : 2 * -Real.log (1 - (2 : ℝ)⁻¹) = 2 * Real.log 2 := by
    rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [pow_succ']
  field_simp

private lemma hasSum_two_pow_mul_pow_div_factorial (r : ℝ) :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n * r ^ n / (n ! : ℝ)) (Real.exp (2 * r)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * r)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  refine hexp.congr_fun fun n ↦ ?_
  rw [mul_pow]

private lemma sum_range_hypercontractive_le {q lam : ℝ} (hq : 2 ≤ q) (hlam : 0 ≤ lam) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        lam ^ (n + 1) / Real.sqrt (((n + 1).factorial : ℝ)) * (q - 1) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤
      Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * lam * Real.exp ((q - 1) * lam ^ 2) := by
  have hq1_pos : 0 < q - 1 := by linarith
  have hrew (n : ℕ) :
      lam ^ (n + 1) / Real.sqrt (((n + 1).factorial : ℝ)) * (q - 1) ^ (((n + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt (q - 1) * lam *
          (Real.sqrt ((2 : ℝ)⁻¹ ^ n / ((n : ℝ) + 1)) *
            Real.sqrt ((2 : ℝ) ^ n * ((q - 1) * lam ^ 2) ^ n / (n ! : ℝ))) := by
    have hfac : (((n + 1).factorial : ℝ)) = ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_sqrt :
        Real.sqrt (((n + 1).factorial : ℝ)) =
          Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n ! : ℝ) := by
      rw [hfac, Real.sqrt_mul (by positivity)]
    have hqpow :
        (q - 1) ^ (((n + 1 : ℕ) : ℝ) / 2) =
          Real.sqrt (q - 1) * Real.sqrt ((q - 1) ^ n) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add hq1_pos, mul_comm]
      congr 1
      · rw [Real.sqrt_eq_rpow]
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq1_pos.le]
        congr 1; ring
    have hlampow : Real.sqrt ((lam ^ 2) ^ n) = lam ^ n := by
      rw [← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg hlam n)]
    have hsqrt_prod :
        Real.sqrt ((2 : ℝ)⁻¹ ^ n / ((n : ℝ) + 1)) *
            Real.sqrt ((2 : ℝ) ^ n * ((q - 1) * lam ^ 2) ^ n / (n ! : ℝ)) =
          lam ^ n * Real.sqrt ((q - 1) ^ n) / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n ! : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ two_ne_zero, one_pow, one_mul, mul_pow,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), hlampow, mul_comm (Real.sqrt ((q - 1) ^ n)) (lam ^ n)]
    rw [hsqrt_prod, hfac_sqrt, hqpow, pow_succ']
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  set a : ℕ → ℝ := fun n ↦ Real.sqrt ((2 : ℝ)⁻¹ ^ n / ((n : ℝ) + 1))
  set b : ℕ → ℝ := fun n ↦ Real.sqrt ((2 : ℝ) ^ n * ((q - 1) * lam ^ 2) ^ n / (n ! : ℝ))
  have ha_sq (n : ℕ) : a n ^ 2 = (2 : ℝ)⁻¹ ^ n / ((n : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hb_sq (n : ℕ) : b n ^ 2 = (2 : ℝ) ^ n * ((q - 1) * lam ^ 2) ^ n / (n ! : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hcs_sq : (∑ n ∈ Finset.range N, a n * b n) ^ 2 ≤
      (∑ n ∈ Finset.range N, a n ^ 2) * (∑ n ∈ Finset.range N, b n ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
  have hsum_a : ∑ n ∈ Finset.range N, a n ^ 2 ≤ 2 * Real.log 2 := by
    simp_rw [ha_sq]
    rw [← hasSum_inv_two_pow_div_add_one.tsum_eq]
    exact hasSum_inv_two_pow_div_add_one.summable.sum_le_tsum (Finset.range N)
      fun _ _ ↦ by positivity
  have hsum_b : ∑ n ∈ Finset.range N, b n ^ 2 ≤ Real.exp (2 * ((q - 1) * lam ^ 2)) := by
    simp_rw [hb_sq]
    have hb_hs := hasSum_two_pow_mul_pow_div_factorial ((q - 1) * lam ^ 2)
    rw [← hb_hs.tsum_eq]
    exact hb_hs.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hcs :
      ∑ n ∈ Finset.range N, a n * b n ≤
        Real.sqrt (2 * Real.log 2) * Real.exp ((q - 1) * lam ^ 2) := by
    have hprod_le :
        (∑ n ∈ Finset.range N, a n * b n) ^ 2 ≤
          (2 * Real.log 2) * Real.exp (2 * ((q - 1) * lam ^ 2)) := by
      refine hcs_sq.trans ?_
      exact mul_le_mul hsum_a hsum_b (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
    have hsqrt_le := Real.sqrt_le_sqrt hprod_le
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)),
      Real.sqrt_mul (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))),
      show Real.sqrt (Real.exp (2 * ((q - 1) * lam ^ 2))) = Real.exp ((q - 1) * lam ^ 2) by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hsqrt_le
    exact hsqrt_le
  calc Real.sqrt (q - 1) * lam * ∑ n ∈ Finset.range N, a n * b n
    _ ≤ Real.sqrt (q - 1) * lam *
          (Real.sqrt (2 * Real.log 2) * Real.exp ((q - 1) * lam ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg _) hlam)
    _ = Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * lam * Real.exp ((q - 1) * lam ^ 2) := by
      ring

/-- **Centered log-normal `L^q` moment bound**: for any standard normal random variable `Z`
(`HasLaw Z (gaussianReal 0 1) P`), exponent `q ≥ 2`, and parameter `lam ≥ 0`,
`eLpNorm (fun ω ↦ Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) (ENNReal.ofReal q) P ≤
  ENNReal.ofReal (Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * lam *
    Real.exp ((q - 1) * lam ^ 2))`. -/
theorem eLpNorm_exp_sub_half_sq_sub_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {q : ℝ} (hq : 2 ≤ q) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    eLpNorm (fun ω ↦ Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * lam *
        Real.exp ((q - 1) * lam ^ 2)) := by
  let coeff (n : ℕ) : ℝ := lam ^ (n + 1) / Real.sqrt (((n + 1).factorial : ℝ))
  let term (n : ℕ) (ω : Ω) : ℝ := coeff n * normHermite (n + 1) (Z ω)
  let S (N : ℕ) (ω : Ω) : ℝ := ∑ n ∈ Finset.range N, term n ω
  let C : ℝ :=
    Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * lam * Real.exp ((q - 1) * lam ^ 2)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hterm_meas (n : ℕ) : AEStronglyMeasurable (term n) P :=
    (((continuous_normHermite (n + 1)).measurable.comp_aemeasurable hZ.aemeasurable).const_mul
      (coeff n)).aestronglyMeasurable
  have hS_meas (N : ℕ) : AEStronglyMeasurable (S N) P :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ hterm_meas n
  have hlim_meas :
      AEStronglyMeasurable (fun ω ↦ Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) P :=
    ((((hZ.aemeasurable.const_mul lam).sub_const (lam ^ 2 / 2)).exp).sub_const
      1).aestronglyMeasurable
  have hlim_tendsto :
      ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1)) :=
    ae_of_all _ fun ω ↦ (hasSum_wickExp_sub_one lam (Z ω)).tendsto_sum_nat
  have hbound : ∀ N : ℕ, eLpNorm (S N) (ENNReal.ofReal q) P ≤ ENNReal.ofReal C := fun N ↦ by
    have hS_eq : S N = ∑ n ∈ Finset.range N, term n := by
      ext ω; simp [S]
    rw [hS_eq]
    calc eLpNorm (∑ n ∈ Finset.range N, term n) (ENNReal.ofReal q) P
      _ ≤ ∑ n ∈ Finset.range N, eLpNorm (term n) (ENNReal.ofReal q) P :=
        eLpNorm_sum_le hp1
      _ ≤ ∑ n ∈ Finset.range N,
            ENNReal.ofReal (coeff n * (q - 1) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcoeff_nn : 0 ≤ coeff n := by dsimp [coeff]; positivity
        have hsmul : term n = coeff n • (fun ω ↦ normHermite (n + 1) (Z ω)) := rfl
        rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hcoeff_nn,
          ENNReal.ofReal_mul hcoeff_nn]
        gcongr
        exact eLpNorm_normHermite_le hZ hq (n + 1)
      _ = ENNReal.ofReal (∑ n ∈ Finset.range N,
            coeff n * (q - 1) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro n _
        exact mul_nonneg (by dsimp [coeff]; positivity) (Real.rpow_nonneg (by linarith) _)
      _ ≤ ENNReal.ofReal C :=
        ENNReal.ofReal_le_ofReal (sum_range_hypercontractive_le hq hlam N)
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound) hS_meas hlim_meas hlim_tendsto

/-- **General centered Gaussian log-normal `L^q` moment bound**: for any centered Gaussian random
variable `X` with law `gaussianReal 0 (σ ^ 2).toNNReal` (`0 ≤ σ`) and exponent `q ≥ 2`,
`eLpNorm (fun ω ↦ Real.exp (X ω - σ ^ 2 / 2) - 1) (ENNReal.ofReal q) P ≤
  ENNReal.ofReal (Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * σ *
    Real.exp ((q - 1) * σ ^ 2))`. -/
theorem eLpNorm_exp_centeredGaussian_sub_half_var_sub_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : HasLaw X (gaussianReal 0 (σ ^ 2).toNNReal) P) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun ω ↦ Real.exp (X ω - σ ^ 2 / 2) - 1) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.log 2) * Real.sqrt (q - 1) * σ *
        Real.exp ((q - 1) * σ ^ 2)) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero : X =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hdirac : HasLaw X (Measure.dirac 0) P := by
        simpa [gaussianReal_zero_var] using hX
      exact hdirac.ae_eq_of_dirac
    have hfun : (fun ω ↦ Real.exp (X ω - (0 : ℝ) ^ 2 / 2) - 1) =ᵐ[P] 0 :=
      hzero.mono fun ω hω ↦ by simp [hω]
    rw [eLpNorm_congr_ae hfun, eLpNorm_zero]
    simp
  · have hlaw_mul :
        HasLaw (fun ω ↦ σ⁻¹ * X ω) (gaussianReal 0 1) P := by
      have hmap :
          (gaussianReal 0 (σ ^ 2).toNNReal).map (σ⁻¹ * ·) = gaussianReal 0 1 := by
        rw [gaussianReal_map_const_mul, mul_zero]
        congr 1
        ext
        simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg σ),
          NNReal.coe_one, inv_pow]
        field_simp [hσ_pos.ne']
      exact HasLaw.comp ⟨by fun_prop, hmap⟩ hX
    have hpt :
        (fun ω ↦ Real.exp (X ω - σ ^ 2 / 2) - 1) =
          fun ω ↦ Real.exp (σ * (σ⁻¹ * X ω) - σ ^ 2 / 2) - 1 := by
      funext ω
      rw [← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    rw [hpt]
    exact eLpNorm_exp_sub_half_sq_sub_one_le hlaw_mul hq hσ

/-! ### Exact `L^2` variance identity -/

/-- Exact `L^2` variance identity for the centered Gaussian Wick exponential: for any standard
normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P`) and `lam : ℝ`,
`∫ ω, (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) ^ 2 ∂P = Real.exp (lam ^ 2) - 1`. -/
theorem integral_exp_sub_half_sq_sub_one_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (lam : ℝ) :
    ∫ ω, (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) ^ 2 ∂P = Real.exp (lam ^ 2) - 1 := by
  have hcont : Continuous (fun z : ℝ ↦ (Real.exp (lam * z - lam ^ 2 / 2) - 1) ^ 2) := by
    fun_prop
  have hcomp := hZ.integral_comp hcont.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp]
  have hexpand :
      (fun z : ℝ ↦ (Real.exp (lam * z - lam ^ 2 / 2) - 1) ^ 2) =
        fun z : ℝ ↦
          Real.exp (2 * (lam * z - lam ^ 2 / 2)) -
            2 * Real.exp (1 * (lam * z - lam ^ 2 / 2)) + 1 := by
    funext z
    rw [one_mul, two_mul, Real.exp_add]
    ring
  have hint2 :
      Integrable (fun z : ℝ ↦ Real.exp (2 * (lam * z - lam ^ 2 / 2))) (gaussianReal 0 1) := by
    have hrew :
        (fun z : ℝ ↦ Real.exp (2 * (lam * z - lam ^ 2 / 2))) =
          fun z : ℝ ↦ Real.exp (-lam ^ 2) * Real.exp ((2 * lam) * z) := by
      funext z; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (integrable_exp_mul_gaussianReal (2 * lam)).const_mul _
  have hint1 :
      Integrable (fun z : ℝ ↦ 2 * Real.exp (1 * (lam * z - lam ^ 2 / 2))) (gaussianReal 0 1) := by
    have hrew :
        (fun z : ℝ ↦ 2 * Real.exp (1 * (lam * z - lam ^ 2 / 2))) =
          fun z : ℝ ↦ (2 * Real.exp (-(lam ^ 2 / 2))) * Real.exp (lam * z) := by
      funext z; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew]
    exact (integrable_exp_mul_gaussianReal lam).const_mul _
  have hint12 :
      Integrable (fun z : ℝ ↦
          Real.exp (2 * (lam * z - lam ^ 2 / 2)) - 2 * Real.exp (1 * (lam * z - lam ^ 2 / 2)))
        (gaussianReal 0 1) := hint2.sub hint1
  rw [hexpand, integral_add hint12 (integrable_const (1 : ℝ)),
    integral_sub hint2 hint1, integral_const_mul, integral_const,
    integral_exp_shift_gaussianReal 2 lam, integral_exp_shift_gaussianReal 1 lam]
  simp only [probReal_univ, one_smul]
  norm_num
  ring

/-- Elementary `L^2` upper bound for the centered Gaussian Wick exponential: for any standard
normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P`) and `lam : ℝ`,
`∫ ω, (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) ^ 2 ∂P ≤ lam ^ 2 * Real.exp (lam ^ 2)`. -/
theorem integral_exp_sub_half_sq_sub_one_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (lam : ℝ) :
    ∫ ω, (Real.exp (lam * Z ω - lam ^ 2 / 2) - 1) ^ 2 ∂P ≤ lam ^ 2 * Real.exp (lam ^ 2) := by
  rw [integral_exp_sub_half_sq_sub_one_sq hZ lam]
  have h1 := Real.add_one_le_exp (-(lam ^ 2))
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (lam ^ 2)).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

end LogNormalMoment

end ProbabilityTheory
