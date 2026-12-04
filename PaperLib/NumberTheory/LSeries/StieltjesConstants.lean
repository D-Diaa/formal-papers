module

public import PaperLib.NumberTheory.Harmonic.StieltjesConstant
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stieltjes Constants and Global Laurent Expansion of the Riemann Zeta Function

This module defines the higher Stieltjes constants `γ_n`, proves Euler–Maclaurin convergence,
identifies all higher derivatives of `riemannZeta₀` at `s = 1`, establishes the global
Taylor/Laurent expansion of `ζ(1 + z)` around `z = 0`, and derives explicit numerical bounds
`|γ_2| ≤ 0.05`, under standard Lean axioms.

## Main declarations

- `Real.stieltjesDiscrepancy`, `Real.stieltjesDiscrepancy_def`,
  `Real.stieltjesDiscrepancy_zero_cutoff`, `Real.stieltjesDiscrepancy_zero`,
  `Real.stieltjesDiscrepancy_one`: Stieltjes discrepancy sequence and its `n = 0, 1` reductions.
- `Real.stieltjesConstant`, `Real.stieltjesConstant_def`, `Real.tendsto_stieltjesDiscrepancy`,
  `Real.stieltjesConstant_zero`, `Real.firstStieltjesConstant_eq`: `γ_n`, convergence, and
  identification with `Real.eulerMascheroniConstant` and `Real.firstStieltjesConstant`.
- `Complex.riemannZeta₀_conj`, `Complex.riemannZeta₀_ofReal_eq`,
  `Complex.iteratedDeriv_riemannZeta₀_one`, `Complex.riemannZeta₀_add_one_hasFPowerSeriesOnBall`,
  `Complex.riemannZeta_add_one_hasFPowerSeriesAt`, `Complex.hasSum_riemannZeta_add_one`:
  conjugation symmetry, derivatives at `s = 1`, and global Laurent expansion of `ζ(1 + z)`.
- `Real.stieltjesConstant_two_bounds`, `Real.abs_stieltjesConstant_two_le`: explicit bounds
  `-0.05 < γ_2 < 0.05` and `|γ_2| ≤ 0.05`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric
open scoped BigOperators ComplexConjugate ContDiff Nat Topology

namespace Real

/-- The `n`-th Stieltjes discrepancy sequence
`N ↦ (∑ k ∈ Icc 1 N, (log k)^n / k) - (log N)^(n + 1) / (n + 1)`. -/
def stieltjesDiscrepancy (n N : ℕ) : ℝ :=
  (∑ k ∈ Icc 1 N, (log k) ^ n / (k : ℝ)) - (log N) ^ (n + 1) / ((n : ℝ) + 1)

/-- Explicit formula for `Real.stieltjesDiscrepancy`. -/
theorem stieltjesDiscrepancy_def (n N : ℕ) :
    stieltjesDiscrepancy n N =
      (∑ k ∈ Icc 1 N, (log k) ^ n / (k : ℝ)) - (log N) ^ (n + 1) / ((n : ℝ) + 1) :=
  (rfl)

/-- At `N = 0`, `Real.stieltjesDiscrepancy n 0` vanishes. -/
@[simp, grind =]
theorem stieltjesDiscrepancy_zero_cutoff (n : ℕ) : stieltjesDiscrepancy n 0 = 0 := by
  rw [stieltjesDiscrepancy_def]
  simp

/-- For `n = 0`, `Real.stieltjesDiscrepancy 0 N` reduces to `harmonic N - log N`. -/
@[simp, grind =]
theorem stieltjesDiscrepancy_zero (N : ℕ) :
    stieltjesDiscrepancy 0 N = (harmonic N : ℝ) - log N := by
  rw [stieltjesDiscrepancy_def]
  simp only [pow_zero, pow_one, Nat.cast_zero, zero_add, div_one, one_div]
  rw [sum_Icc_inv_eq_harmonic]

/-- For `n = 1`, `Real.stieltjesDiscrepancy 1 N` coincides with
`Real.weightedLogHarmonicDiscrepancy N`. -/
@[simp, grind =]
theorem stieltjesDiscrepancy_one (N : ℕ) :
    stieltjesDiscrepancy 1 N = weightedLogHarmonicDiscrepancy N := by
  rw [stieltjesDiscrepancy_def, weightedLogHarmonicDiscrepancy_def]
  norm_num

/-- The `n`-th Stieltjes constant
`γ_n = lim_{N → ∞} (∑ k ∈ Icc 1 N, (log k)^n / k - (log N)^(n + 1) / (n + 1))`. -/
def stieltjesConstant (n : ℕ) : ℝ :=
  limUnder atTop (stieltjesDiscrepancy n)

/-- Explicit limit definition of `Real.stieltjesConstant`. -/
theorem stieltjesConstant_def (n : ℕ) :
    stieltjesConstant n = limUnder atTop (stieltjesDiscrepancy n) :=
  (rfl)

end Real

namespace Complex

private def kernelPow (m : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  (-1 : ℂ) ^ m * (Real.log t : ℂ) ^ m * (t : ℂ) ^ (-w)

private lemma hasDerivAt_ofReal_cpow_neg {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-z)) (-(Real.log t : ℂ) * (t : ℂ) ^ (-w)) w := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hd := (hasDerivAt_neg w).const_cpow (Or.inl ht_ne)
  refine hd.congr_deriv ?_
  rw [Complex.ofReal_log ht.le]
  ring

private lemma hasDerivAt_kernelPow {t : ℝ} (ht : 0 < t) (m : ℕ) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ kernelPow m z t) (kernelPow (m + 1) w t) w := by
  have hd := (hasDerivAt_ofReal_cpow_neg ht w).const_mul ((-1 : ℂ) ^ m * (Real.log t : ℂ) ^ m)
  refine hd.congr_deriv ?_
  dsimp [kernelPow]
  rw [pow_succ, pow_succ]
  ring

private lemma continuousOn_kernelPow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (w : ℂ) :
    ContinuousOn (kernelPow m w) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  intro t ht
  have ht_pos : 0 < t := hk_pos.trans_le ht.1
  have hc1 : ContinuousAt (fun x : ℝ ↦ (-1 : ℂ) ^ m * (Real.log x : ℂ) ^ m) t := by
    have hlog : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
    exact ContinuousAt.mul continuousAt_const
      ((Complex.continuous_ofReal.continuousAt.comp hlog).pow m)
  have hc2 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ (-w)) t := by
    have hf : (fun x : ℝ ↦ (x : ℂ) ^ (-w)) =ᶠ[𝓝 t]
        fun x : ℝ ↦ Complex.exp ((Real.log x : ℂ) * (-w)) := by
      filter_upwards [eventually_gt_nhds ht_pos] with x hx
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        Complex.ofReal_log hx.le]
    exact ContinuousAt.congr_of_eventuallyEq
      ((Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht_pos.ne')).mul
          continuousAt_const))) hf
  exact (hc1.mul hc2).continuousWithinAt

private lemma hasDerivAt_integral_kernelPow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (w₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow m z t)
      (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow (m + 1) w₀ t) w₀ := by
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C : ℝ := (Real.log ((k + 1 : ℕ) : ℝ)) ^ (m + 1) * ((k + 1 : ℕ) : ℝ) ^ (‖w₀‖ + 1)
  have hball : Metric.ball w₀ 1 ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ zero_lt_one
  have hmeas : ∀ᶠ z in 𝓝 w₀,
      AEStronglyMeasurable (kernelPow m z)
        (volume.restrict (Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :=
    Eventually.of_forall fun z ↦
      ((continuousOn_kernelPow hk m z).mono
        (by rw [← Set.uIcc_of_le hk_le]; exact Set.uIoc_subset_uIcc)).aestronglyMeasurable
        measurableSet_uIoc
  have hint : IntervalIntegrable (kernelPow m w₀) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    ((continuousOn_kernelPow hk m w₀).mono (by rw [Set.uIcc_of_le hk_le])).intervalIntegrable
  have hmeas' : AEStronglyMeasurable (kernelPow (m + 1) w₀)
      (volume.restrict (Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :=
    ((continuousOn_kernelPow hk (m + 1) w₀).mono
      (by rw [← Set.uIcc_of_le hk_le]; exact Set.uIoc_subset_uIcc)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      ∀ z ∈ Metric.ball w₀ 1, ‖kernelPow (m + 1) z t‖ ≤ C := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [Set.uIoc_of_le hk_le] at ht
    have ht1 : (1 : ℝ) ≤ t := (by exact_mod_cast hk : (1 : ℝ) ≤ k).trans ht.1.le
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log t ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log ht_pos ht.2
    have hz_norm : ‖z‖ ≤ ‖w₀‖ + 1 := by
      have h1 : dist z w₀ < 1 := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le z w₀]
    have hre : -z.re ≤ ‖w₀‖ + 1 := by
      have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      linarith [neg_le_abs z.re]
    have hcpow : ‖(t : ℂ) ^ (-z)‖ ≤ ((k + 1 : ℕ) : ℝ) ^ (‖w₀‖ + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re]
      calc
        t ^ (-z.re) ≤ t ^ (‖w₀‖ + 1) := Real.rpow_le_rpow_of_exponent_le ht1 hre
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ (‖w₀‖ + 1) :=
          Real.rpow_le_rpow ht_pos.le ht.2 (by positivity)
    dsimp [kernelPow]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    exact mul_le_mul (pow_le_pow_left₀ hlog_nn hlog_le (m + 1)) hcpow (norm_nonneg _)
      (pow_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 k)) (m + 1))
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      ∀ z ∈ Metric.ball w₀ 1,
        HasDerivAt (fun x ↦ kernelPow m x t) (kernelPow (m + 1) z t) z := by
    refine Eventually.of_forall fun t ht z _ ↦ ?_
    rw [Set.uIoc_of_le hk_le] at ht
    have ht_pos : 0 < t := hk_pos.trans ht.1
    exact hasDerivAt_kernelPow ht_pos m z
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas hint hmeas'
    hbound intervalIntegrable_const hdiff).2

private lemma differentiable_integral_kernelPow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow m z t) :=
  fun z ↦ (hasDerivAt_integral_kernelPow hk m z).differentiableAt

private lemma iteratedDeriv_integral_cpow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-w)) z =
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow n z t := by
  have hgen : ∀ m : ℕ, ∀ w : ℂ,
      iteratedDeriv m (fun x : ℂ ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow 0 x t) w =
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow m w t := by
    intro m
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      rw [iteratedDeriv_succ,
        show iteratedDeriv m (fun x ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow 0 x t) =
          fun x ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow m x t from funext ih]
      exact (hasDerivAt_integral_kernelPow hk m w).deriv
  have heq0 : (fun w : ℂ ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-w)) =
      fun w : ℂ ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), kernelPow 0 w t := by
    ext w
    congr 1 with t
    simp [kernelPow]
  rw [heq0]
  exact hgen n z

private lemma iteratedDeriv_ofReal_cpow_neg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ (k : ℂ) ^ (-w)) z =
      (-1 : ℂ) ^ n * (Real.log (k : ℝ) : ℂ) ^ n * (k : ℂ) ^ (-z) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun w : ℂ ↦ (k : ℂ) ^ (-w)) =
      fun w ↦ (-1 : ℂ) ^ n * (Real.log (k : ℝ) : ℂ) ^ n * (k : ℂ) ^ (-w) from funext ih]
    have hd := (hasDerivAt_ofReal_cpow_neg hk_pos z).const_mul
      ((-1 : ℂ) ^ n * (Real.log (k : ℝ) : ℂ) ^ n)
    have hdrv : deriv (fun w : ℂ ↦ (-1 : ℂ) ^ n * (Real.log (k : ℝ) : ℂ) ^ n *
        (k : ℂ) ^ (-w)) z =
        (-1 : ℂ) ^ n * (Real.log (k : ℝ) : ℂ) ^ n *
          (-(Real.log (k : ℝ) : ℂ) * (k : ℂ) ^ (-z)) := by
      simpa [Complex.ofReal_natCast] using hd.deriv
    rw [hdrv, pow_succ, pow_succ]
    ring

private def zetaDiffTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ) ^ (-s) -
    ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s)

private lemma differentiable_zetaDiffTerm (k : ℕ) : Differentiable ℂ (zetaDiffTerm k) := by
  intro s
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((k + 1 : ℕ) : ℂ) ^ (-w)) s :=
    ((hasDerivAt_neg s).const_cpow (Or.inl hk1)).differentiableAt
  have h2 := differentiable_integral_kernelPow (k := k + 1) (Nat.le_add_left 1 k) 0 s
  have h2' : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-w)) s := by
    have heq : (fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-w)) =
        fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), kernelPow 0 w t := by
      ext w
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [kernelPow]
    rw [heq]
    exact h2
  exact h1.sub h2'

private lemma integral_log_pow_div (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, (Real.log t) ^ n / t) = (Real.log x) ^ (n + 1) / ((n : ℝ) + 1) := by
  have hpos : ∀ t ∈ Set.uIcc (1 : ℝ) x, 0 < t := fun t ht ↦
    lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (n + 1) / ((n : ℝ) + 1))
        ((Real.log t) ^ n / t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (hpos t ht).ne'
    have hd := ((Real.hasDerivAt_log ht0).pow (n + 1)).div_const ((n : ℝ) + 1)
    refine hd.congr_deriv ?_
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [ht0, hn0]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ n / t) volume (1 : ℝ) x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (hpos t ht).ne'
    exact ((Real.continuousAt_log ht0).pow n).continuousWithinAt.div continuousWithinAt_id ht0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one,
    zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]

private lemma contDiff_sum_zetaDiffTerm (M : ℕ) :
    ContDiff ℂ (⊤ : ℕ∞ω) (fun s : ℂ ↦ ∑ k ∈ Finset.range M, zetaDiffTerm k s) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact contDiff_const
  | succ M ih =>
    have h1 : (fun s : ℂ ↦ ∑ k ∈ Finset.range (M + 1), zetaDiffTerm k s) =
        (fun s : ℂ ↦ ∑ k ∈ Finset.range M, zetaDiffTerm k s) + zetaDiffTerm M := by
      ext s; rw [Finset.sum_range_succ, Pi.add_apply]
    rw [h1]
    exact ih.add (differentiable_zetaDiffTerm M).contDiff

private lemma iteratedDeriv_sum_zetaDiffTerm_one (n N : ℕ) :
    iteratedDeriv n (fun s : ℂ ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k s) 1 =
      (-1 : ℂ) ^ n * (((∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ)) -
        (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
  have hsum_deriv : iteratedDeriv n (fun s : ℂ ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k s) 1 =
      ∑ k ∈ Finset.range N, iteratedDeriv n (zetaDiffTerm k) 1 := by
    have hgen : ∀ M : ℕ, iteratedDeriv n (fun s : ℂ ↦ ∑ k ∈ Finset.range M, zetaDiffTerm k s) 1 =
        ∑ k ∈ Finset.range M, iteratedDeriv n (zetaDiffTerm k) 1 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        have h1 : (fun s : ℂ ↦ ∑ k ∈ Finset.range (M + 1), zetaDiffTerm k s) =
            (fun s : ℂ ↦ ∑ k ∈ Finset.range M, zetaDiffTerm k s) + zetaDiffTerm M := by
          ext s; rw [Finset.sum_range_succ, Pi.add_apply]
        have hcd1 : ContDiffAt ℂ n (fun s : ℂ ↦ ∑ k ∈ Finset.range M, zetaDiffTerm k s) 1 :=
          ((contDiff_sum_zetaDiffTerm M).of_le le_top).contDiffAt
        have hcd2 : ContDiffAt ℂ n (zetaDiffTerm M) 1 :=
          ((differentiable_zetaDiffTerm M).contDiff.of_le le_top).contDiffAt
        rw [h1, iteratedDeriv_add hcd1 hcd2, ih, Finset.sum_range_succ]
    exact hgen N
  have hterm : ∀ k : ℕ, iteratedDeriv n (zetaDiffTerm k) 1 =
      (-1 : ℂ) ^ n * ((((Real.log ((k + 1 : ℕ) : ℝ)) ^ n / ((k + 1 : ℕ) : ℝ) -
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (Real.log t) ^ n / t) : ℝ) : ℂ) := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h1 : Differentiable ℂ (fun w : ℂ ↦ ((k + 1 : ℕ) : ℂ) ^ (-w)) := fun w ↦
      ((hasDerivAt_neg w).const_cpow (Or.inl hk1_ne)).differentiableAt
    have h2 : Differentiable ℂ
        (fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-w)) := by
      have heq : (fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-w)) =
          fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), kernelPow 0 w t := by
        ext w
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp [kernelPow]
      rw [heq]
      exact differentiable_integral_kernelPow (k := k + 1) hk1 0
    have hsub : zetaDiffTerm k =
        (fun w : ℂ ↦ ((k + 1 : ℕ) : ℂ) ^ (-w)) -
          (fun w : ℂ ↦ ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-w)) := rfl
    rw [hsub, iteratedDeriv_sub (h1.contDiff.of_le le_top).contDiffAt
        (h2.contDiff.of_le le_top).contDiffAt,
      iteratedDeriv_ofReal_cpow_neg hk1 n 1, iteratedDeriv_integral_cpow hk1 n 1]
    have hcp1 : ((k + 1 : ℕ) : ℂ) ^ (-1 : ℂ) = (((k + 1 : ℕ) : ℂ))⁻¹ := Complex.cpow_neg_one _
    have hint_real : ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), kernelPow n 1 t =
        (-1 : ℂ) ^ n *
          ((∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (Real.log t) ^ n / t : ℝ) : ℂ) := by
      have heq_fn : (fun t : ℝ ↦ kernelPow n 1 t) =
          fun t : ℝ ↦ (-1 : ℂ) ^ n * (((Real.log t) ^ n / t : ℝ) : ℂ) := by
        ext t
        dsimp [kernelPow]
        rw [Complex.cpow_neg_one, Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv]
        ring
      rw [heq_fn, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hcp1, hint_real]
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [hsum_deriv]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum_cast : (∑ x ∈ Finset.range N,
      (((Real.log ((x + 1 : ℕ) : ℝ)) ^ n / ((x + 1 : ℕ) : ℝ) -
        ∫ t in ((x + 1 : ℕ) : ℝ)..((x + 2 : ℕ) : ℝ), (Real.log t) ^ n / t : ℝ) : ℂ)) =
      (((∑ x ∈ Finset.range N, ((Real.log ((x + 1 : ℕ) : ℝ)) ^ n / ((x + 1 : ℕ) : ℝ) -
        ∫ t in ((x + 1 : ℕ) : ℝ)..((x + 2 : ℕ) : ℝ), (Real.log t) ^ n / t)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum_cast]
  congr 1
  rw [Finset.sum_sub_distrib]
  have hIcc : ∑ x ∈ Finset.range N, (Real.log ((x + 1 : ℕ) : ℝ)) ^ n / ((x + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ) := by
    have hgen : ∀ M : ℕ,
        ∑ x ∈ Finset.range M, (Real.log ((x + 1 : ℕ) : ℝ)) ^ n / ((x + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 M, (Real.log (k : ℝ)) ^ n / (k : ℝ) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
    exact hgen N
  have hint_tele : ∑ x ∈ Finset.range N,
      (∫ t in ((x + 1 : ℕ) : ℝ)..((x + 2 : ℕ) : ℝ), (Real.log t) ^ n / t) =
      (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) := by
    have hgen : ∀ M : ℕ, ∑ x ∈ Finset.range M,
        (∫ t in ((x + 1 : ℕ) : ℝ)..((x + 2 : ℕ) : ℝ), (Real.log t) ^ n / t) =
        (Real.log ((M + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih,
          ← integral_log_pow_div n (by positivity : (0 : ℝ) < (M + 1 : ℕ)),
          ← integral_log_pow_div n (by positivity : (0 : ℝ) < (M + 2 : ℕ))]
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ n / t) volume
            (1 : ℝ) ((M + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_left 1 M)] at ht
          have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
          exact ((Real.continuousAt_log ht0).pow n).continuousWithinAt.div
            continuousWithinAt_id ht0
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ n / t) volume
            ((M + 1 : ℕ) : ℝ) ((M + 2 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ (M + 1))] at ht
          have ht0 : t ≠ 0 :=
            ((by exact_mod_cast Nat.le_add_left 1 M : (1 : ℝ) ≤ (M + 1 : ℕ)).trans ht.1 |>
              zero_lt_one.trans_le).ne'
          exact ((Real.continuousAt_log ht0).pow n).continuousWithinAt.div
            continuousWithinAt_id ht0
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    exact hgen N
  rw [hIcc, hint_tele]

private lemma norm_zetaDiffTerm_le {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) (1 / 2)) (k : ℕ) :
    ‖zetaDiffTerm k s‖ ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let m : ℕ := k + 1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_left 1 k
  have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hs_dist : ‖s - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hs_re : (1 / 2 : ℝ) < s.re := by
    have h := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_lt.mp (h.trans_lt hs_dist)).1]
  have hs_norm : ‖s‖ ≤ 3 / 2 := by
    have htri := norm_add_le (s - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    linarith
  have heq : zetaDiffTerm k s =
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m : ℂ) ^ (-s) - (t : ℂ) ^ (-s)) := by
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (m : ℂ) ^ (-s)) volume
        (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume
        (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      have hc := continuousOn_kernelPow (k := m) (Nat.le_add_left 1 k) 0 s
      refine (hc.mono (by rw [Set.uIcc_of_le hm_le])).intervalIntegrable.congr ?_
      intro t _; simp [kernelPow]
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
      show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, one_smul]
    rfl
  have hpt : ∀ t ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      ‖(m : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖ ≤ (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have hconv : Convex ℝ (Set.Icc (m : ℝ) t) := convex_Icc (m : ℝ) t
    have hderiv : ∀ u ∈ Set.Icc (m : ℝ) t,
        HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ) ^ (-s))
          (-s * (u : ℂ) ^ (-s - 1)) (Set.Icc (m : ℝ) t) u := by
      intro u hu
      have hu_pos : 0 < u := (zero_lt_one.trans_le hm1).trans_le hu.1
      have hcomp : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s))
          ((-s) * (u : ℂ) ^ (-s - 1)) u := by
        have h1 : HasDerivAt (fun y : ℝ ↦ Complex.exp ((Real.log y : ℂ) * (-s)))
            (Complex.exp ((Real.log u : ℂ) * (-s)) * (((u⁻¹ : ℝ) : ℂ) * (-s))) u := by
          have hl : HasDerivAt (fun y : ℝ ↦ (Real.log y : ℂ) * (-s))
              (((u⁻¹ : ℝ) : ℂ) * (-s)) u :=
            (Real.hasDerivAt_log hu_pos.ne').ofReal_comp.mul_const (-s)
          exact hl.cexp
        have hev : (fun y : ℝ ↦ (y : ℂ) ^ (-s)) =ᶠ[𝓝 u]
            fun y : ℝ ↦ Complex.exp ((Real.log y : ℂ) * (-s)) := by
          filter_upwards [eventually_gt_nhds hu_pos] with y hy
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
            Complex.ofReal_log hy.le]
        refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [Complex.ofReal_log hu_pos.le, ← Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr hu_pos.ne'), Complex.ofReal_inv,
          show (u : ℂ) ^ (-s) * ((u : ℂ)⁻¹ * -s) = -s * ((u : ℂ) ^ (-s) * (u : ℂ) ^ (-1 : ℂ)) by
            rw [Complex.cpow_neg_one]; ring,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne'), sub_eq_add_neg]
      exact hcomp.hasDerivWithinAt
    have hbd : ∀ u ∈ Set.Icc (m : ℝ) t,
        ‖-s * (u : ℂ) ^ (-s - 1)‖ ≤ (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro u hu
      have hu_pos : 0 < u := (zero_lt_one.trans_le hm1).trans_le hu.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        Complex.sub_re, Complex.neg_re, Complex.one_re]
      have hexp : -s.re - 1 ≤ -(3 / 2 : ℝ) := by linarith
      have hrpow : u ^ (-s.re - 1) ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le (hm1.trans hu.1) hexp).trans
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm1) hu.1 (by norm_num))
      exact mul_le_mul hs_norm hrpow (by positivity) (by norm_num)
    have hdiff := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [norm_sub_rev]
    calc
      ‖(t : ℂ) ^ (-s) - (m : ℂ) ^ (-s)‖
        ≤ (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) * ‖t - (m : ℝ)‖ := hdiff
      _ ≤ (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) * 1 := by
        gcongr
        rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
        have : t ≤ (m : ℝ) + 1 := by exact_mod_cast ht.2
        linarith
      _ = (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := mul_one _
  rw [heq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m : ℝ))
    (b := ((m + 1 : ℕ) : ℝ)) (C := (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) fun t ht ↦ by
      rw [Set.uIoc_of_le hm_le] at ht
      exact hpt t ⟨ht.1.le, ht.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hm_le),
    show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, mul_one] at hle
  simpa [m] using hle

private lemma tendsto_zetaDiffTerm_sum :
    TendstoUniformlyOn (fun N s ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k s)
      (fun s ↦ ∑' k : ℕ, zetaDiffTerm k s) atTop (Metric.ball (1 : ℂ) (1 / 2)) := by
  have hu : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))).mul_left (3 / 2)
  exact tendstoUniformlyOn_tsum_nat hu fun k s hs ↦ norm_zetaDiffTerm_le hs k

private lemma tsum_zetaDiffTerm_eqOn :
    Set.EqOn (fun s ↦ ∑' k : ℕ, zetaDiffTerm k s) riemannZeta₀ (Metric.ball (1 : ℂ) (1 / 2)) := by
  let F : ℂ → ℂ := fun s ↦ ∑' k : ℕ, zetaDiffTerm k s
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (1 : ℂ) (1 / 2)) :=
    tendsto_zetaDiffTerm_sum.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦
        (Differentiable.fun_sum fun k _ ↦ differentiable_zetaDiffTerm k).differentiableOn)
      Metric.isOpen_ball
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (1 : ℂ) (1 / 2)) :=
    hF_diff.analyticOnNhd Metric.isOpen_ball
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₀ (Metric.ball (1 : ℂ) (1 / 2)) :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd Metric.isOpen_ball
  have h_agree : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), 1 < s.re → F s = riemannZeta₀ s := by
    intro s hs hs_re
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re
    have hsum_zeta : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
      have h1 : Summable fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ s := by
        have hs' : Summable fun n : ℕ ↦ 1 / (n : ℂ) ^ s :=
          Complex.summable_one_div_nat_cpow.mpr hs_re
        exact ((summable_nat_add_iff 1).mpr hs').congr fun k ↦ by push_cast; rfl
      have heq : (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ) ^ s) =
          fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ (-s) := by
        ext k; rw [one_div, Complex.cpow_neg]
      rw [heq] at h1
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
      convert h1.hasSum using 1
      congr 1 with k
      rw [one_div, Complex.cpow_neg]
      push_cast; rfl
    have hsum_diff : Summable fun k : ℕ ↦ zetaDiffTerm k s := by
      have hu : Summable fun k : ℕ ↦ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        ((summable_nat_add_iff 1).mpr
          (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))).mul_left (3 / 2)
      exact Summable.of_norm_bounded hu fun k ↦ norm_zetaDiffTerm_le hs k
    have hsum_int : Summable fun k : ℕ ↦
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s) := by
      have hsub := hsum_zeta.summable.sub hsum_diff
      refine hsub.congr fun k ↦ ?_
      dsimp [zetaDiffTerm]
      ring
    have hhas_int : HasSum (fun k : ℕ ↦
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s)) ((s - 1)⁻¹) := by
      rw [hsum_int.hasSum_iff_tendsto_nat]
      have hpart : ∀ N : ℕ,
          (∑ k ∈ Finset.range N,
            ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s)) =
            (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
        intro N
        have heval : ∀ k : ℕ,
            (∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s)) =
              (((k + 2 : ℕ) : ℂ) ^ (1 - s) - ((k + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) := by
          intro k
          have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (k + 1)
          have hpos : ∀ t ∈ Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ), 0 < t := fun t ht ↦ by
            rw [Set.uIcc_of_le hk_le] at ht
            exact (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)).trans_le ht.1
          have hd : ∀ t ∈ Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
              HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
            intro t ht
            have ht_pos := hpos t ht
            have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
            have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
            have hd1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (1 - s))
                ((1 - s) * (t : ℂ) ^ (1 - s - 1)) t := by
              have hl : HasDerivAt (fun y : ℝ ↦ (Real.log y : ℂ) * (1 - s))
                  (((t⁻¹ : ℝ) : ℂ) * (1 - s)) t :=
                (Real.hasDerivAt_log ht_pos.ne').ofReal_comp.mul_const _
              have hev : (fun y : ℝ ↦ (y : ℂ) ^ (1 - s)) =ᶠ[𝓝 t]
                  fun y : ℝ ↦ Complex.exp ((Real.log y : ℂ) * (1 - s)) := by
                filter_upwards [eventually_gt_nhds ht_pos] with y hy
                rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
                  Complex.ofReal_log hy.le]
              refine (hl.cexp.congr_of_eventuallyEq hev).congr_deriv ?_
              rw [Complex.ofReal_log ht_pos.le, ← Complex.cpow_def_of_ne_zero ht_ne,
                Complex.ofReal_inv, show (t : ℂ) ^ (1 - s) * ((t : ℂ)⁻¹ * (1 - s)) =
                  (1 - s) * ((t : ℂ) ^ (1 - s) * (t : ℂ) ^ (-1 : ℂ)) by
                  rw [Complex.cpow_neg_one]; ring,
                ← Complex.cpow_add _ _ ht_ne,
                show (1 - s) + (-1 : ℂ) = 1 - s - 1 by ring]
            refine (hd1.div_const (1 - s)).congr_deriv ?_
            rw [mul_div_cancel_left₀ _ h1s, show 1 - s - 1 = -s by ring]
          have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume
              ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
            have hc := continuousOn_kernelPow (k := k + 1) (Nat.le_add_left 1 k) 0 s
            refine (hc.mono (by rw [Set.uIcc_of_le hk_le])).intervalIntegrable.congr ?_
            intro t _; simp [kernelPow]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]
          push_cast; rfl
        simp_rw [heval]
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
          have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          have h1 : (1 : ℂ) - s = -(s - 1) := by ring
          field_simp [h1s, hs1']
          ring
      simp_rw [hpart]
      have hpow : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have heq : (fun N : ℕ ↦ ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖) =
            fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
          ext N
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
            Complex.sub_re, Complex.one_re]
        rw [heq]
        have hcomp : Tendsto (fun x : ℝ ↦ x ^ (1 - s.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).congr
            fun x ↦ by congr 1; ring
        exact hcomp.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hlim : Tendsto (fun N : ℕ ↦ (1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) atTop
          (𝓝 ((1 - 0) / (s - 1))) :=
        (tendsto_const_nhds.sub hpow).div_const (s - 1)
      simpa using hlim
    have heq : F s = riemannZeta s - (s - 1)⁻¹ := (hsum_zeta.sub hhas_int).tsum_eq
    rw [heq, riemannZeta_eq_inv_sub_add hs1]
    ring
  refine hF_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_ball (1 : ℂ) (1 / 2)).isPreconnected (z₀ := (5 / 4 : ℂ)) ?_ ?_
  · rw [Metric.mem_ball, dist_eq_norm]
    norm_num
  · filter_upwards [Metric.ball_mem_nhds (5 / 4 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hs_ball : s ∈ Metric.ball (1 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri := norm_add_le (s - (5 / 4 : ℂ)) ((1 / 4 : ℂ))
      rw [show s - (5 / 4 : ℂ) + (1 / 4 : ℂ) = s - 1 by ring] at htri
      have hn : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      linarith
    have hs_re : 1 < s.re := by
      have h := Complex.abs_re_le_norm (s - (5 / 4 : ℂ))
      rw [Complex.sub_re, show (5 / 4 : ℂ).re = 5 / 4 by norm_num] at h
      linarith [(abs_lt.mp (h.trans_lt hs)).1]
    exact h_agree s hs_ball hs_re

private lemma tendsto_iteratedDeriv_sum_zetaDiffTerm (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N s ↦ iteratedDeriv n (fun w : ℂ ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k w) s)
      (iteratedDeriv n (fun w : ℂ ↦ ∑' k : ℕ, zetaDiffTerm k w))
      atTop (Metric.ball (1 : ℂ) (1 / 2)) := by
  induction n with
  | zero => exact tendsto_zetaDiffTerm_sum.tendstoLocallyUniformlyOn
  | succ n ih =>
    have hdiff : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ
        (fun s : ℂ ↦ iteratedDeriv n (fun w : ℂ ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k w) s)
        (Metric.ball (1 : ℂ) (1 / 2)) := by
      refine Eventually.of_forall fun N ↦ ?_
      have hSN : Differentiable ℂ (fun w : ℂ ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k w) :=
        Differentiable.fun_sum fun k _ ↦ differentiable_zetaDiffTerm k
      exact ((hSN.contDiff (n := (⊤ : ℕ∞ω))).differentiable_iteratedDeriv n
        (by simp : (n : ℕ∞ω) < ⊤)).differentiableOn
    have hd := ih.deriv hdiff Metric.isOpen_ball
    simpa [Function.comp_def, iteratedDeriv_succ] using hd

private lemma tendsto_log_succ_pow_sub_log_pow_div (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ((Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) -
      (Real.log (N : ℝ)) ^ (n + 1)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun N : ℕ ↦ (Real.log ((N + 1 : ℕ) : ℝ)) ^ n / (N : ℝ))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ (Real.log x) ^ n / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
    have h1 : Tendsto (fun N : ℕ ↦ (Real.log ((N + 1 : ℕ) : ℝ)) ^ n / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      hr.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hN0]
    simpa [mul_one] using (h1.mul h2).congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hN0, hN1])
  refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hlog_div
  · rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN)
      have hle : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)
      have hnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hnn hle _)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hle : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast Nat.le_succ N)
    have hnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
    have hnn1 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := hnn.trans hle
    have hdiff_log : Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← Real.log_div (by positivity) hN_pos.ne']
      have h1 : Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ ((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : ((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1 = 1 / (N : ℝ) := by
        push_cast; field_simp [hN_pos.ne']; ring
      linarith
    have hpow_diff : (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) - (Real.log (N : ℝ)) ^ (n + 1) =
        (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) *
          ∑ i ∈ Finset.range (n + 1),
            (Real.log ((N + 1 : ℕ) : ℝ)) ^ i * (Real.log (N : ℝ)) ^ (n - i) := by
      simpa [Nat.succ_sub_succ_eq_sub] using
        ((mul_comm _ _).trans (geom_sum₂_mul (Real.log ((N + 1 : ℕ) : ℝ))
          (Real.log (N : ℝ)) (n + 1))).symm
    have hsum_le : ∑ i ∈ Finset.range (n + 1),
        (Real.log ((N + 1 : ℕ) : ℝ)) ^ i * (Real.log (N : ℝ)) ^ (n - i) ≤
        ((n : ℝ) + 1) * (Real.log ((N + 1 : ℕ) : ℝ)) ^ n := by
      calc
        ∑ i ∈ Finset.range (n + 1),
            (Real.log ((N + 1 : ℕ) : ℝ)) ^ i * (Real.log (N : ℝ)) ^ (n - i)
          ≤ ∑ i ∈ Finset.range (n + 1), (Real.log ((N + 1 : ℕ) : ℝ)) ^ n := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc
              (Real.log ((N + 1 : ℕ) : ℝ)) ^ i * (Real.log (N : ℝ)) ^ (n - i)
                ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ i *
                    (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n - i) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle _) (pow_nonneg hnn1 _)
              _ = (Real.log ((N + 1 : ℕ) : ℝ)) ^ (i + (n - i)) := (pow_add _ _ _).symm
              _ = (Real.log ((N + 1 : ℕ) : ℝ)) ^ n := by rw [Nat.add_sub_cancel' hi']
        _ = ((n : ℝ) + 1) * (Real.log ((N + 1 : ℕ) : ℝ)) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hmul : (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) - (Real.log (N : ℝ)) ^ (n + 1) ≤
        (1 / (N : ℝ)) * (((n : ℝ) + 1) * (Real.log ((N + 1 : ℕ) : ℝ)) ^ n) := by
      rw [hpow_diff]
      exact mul_le_mul hdiff_log hsum_le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg hnn1 _) (pow_nonneg hnn _)) (by positivity)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    calc
      (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) - (Real.log (N : ℝ)) ^ (n + 1)
        ≤ (1 / (N : ℝ)) * (((n : ℝ) + 1) * (Real.log ((N + 1 : ℕ) : ℝ)) ^ n) := hmul
      _ = (Real.log ((N + 1 : ℕ) : ℝ)) ^ n / (N : ℝ) * ((n : ℝ) + 1) := by ring

/-- Every higher derivative of `riemannZeta₀` at `s = 1` equals `(-1)^n * γ_n`, where `γ_n` is
the `n`-th Stieltjes constant. -/
theorem iteratedDeriv_riemannZeta₀_one (n : ℕ) :
    iteratedDeriv n riemannZeta₀ 1 = (-1 : ℂ) ^ n * (Real.stieltjesConstant n : ℂ) := by
  have hF_eq : iteratedDeriv n (fun w : ℂ ↦ ∑' k : ℕ, zetaDiffTerm k w) 1 =
      iteratedDeriv n riemannZeta₀ 1 := by
    refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
    exact tsum_zetaDiffTerm_eqOn hs
  have htend : Tendsto (fun N : ℕ ↦
      iteratedDeriv n (fun w : ℂ ↦ ∑ k ∈ Finset.range N, zetaDiffTerm k w) 1)
      atTop (𝓝 (iteratedDeriv n riemannZeta₀ 1)) := by
    rw [← hF_eq]
    exact (tendsto_iteratedDeriv_sum_zetaDiffTerm n).tendsto_at
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have htend_disc : Tendsto (fun N : ℕ ↦
      ((∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ)) -
        (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) : ℂ))
      atTop (𝓝 ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1)) := by
    have hmul := htend.const_mul ((-1 : ℂ) ^ n)
    refine hmul.congr fun N ↦ ?_
    rw [iteratedDeriv_sum_zetaDiffTerm_one, ← mul_assoc, ← mul_pow,
      show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul]
    push_cast; rfl
  have him : ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).im = 0 := by
    have him_tend : Tendsto (fun N : ℕ ↦
        (((∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ)) -
          (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ).im)
        atTop (𝓝 ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).im) := by
      have hc := (Complex.continuous_im.tendsto _).comp htend_disc
      refine hc.congr fun N ↦ ?_
      push_cast; rfl
    have him0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).im) := by
      refine him_tend.congr fun N ↦ ?_
      rw [Complex.ofReal_im]
    exact tendsto_nhds_unique him0 tendsto_const_nhds
  have hre_tend : Tendsto (fun N : ℕ ↦ Real.stieltjesDiscrepancy n N) atTop
      (𝓝 (((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).re)) := by
    have hre1 : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ)) -
          (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1))
        atTop (𝓝 (((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).re)) := by
      have hc := (Complex.continuous_re.tendsto _).comp htend_disc
      refine hc.congr fun N ↦ ?_
      have hcast : (((∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ)) -
          (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ).re =
          (∑ k ∈ Finset.Icc 1 N, (Real.log (k : ℝ)) ^ n / (k : ℝ)) -
            (Real.log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) :=
        Complex.ofReal_re _
      simpa using hcast
    have hadd := hre1.add (tendsto_log_succ_pow_sub_log_pow_div n)
    rw [add_zero] at hadd
    refine hadd.congr fun N ↦ ?_
    rw [Real.stieltjesDiscrepancy_def]
    ring
  have hlim : Real.stieltjesConstant n = ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).re := by
    rw [Real.stieltjesConstant_def]
    exact hre_tend.limUnder_eq
  have hreal_eq : (Real.stieltjesConstant n : ℂ) = (-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1 :=
    by rw [hlim]; exact Complex.ext rfl him.symm
  calc
    iteratedDeriv n riemannZeta₀ 1 =
        (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1) := by
      rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul]
    _ = (-1 : ℂ) ^ n * (Real.stieltjesConstant n : ℂ) := by rw [← hreal_eq]

end Complex

namespace Real

/-- Convergence of the `n`-th Stieltjes discrepancy sequence to `Real.stieltjesConstant n`. -/
theorem tendsto_stieltjesDiscrepancy (n : ℕ) :
    Tendsto (stieltjesDiscrepancy n) atTop (𝓝 (stieltjesConstant n)) := by
  have hre : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, (log (k : ℝ)) ^ n / (k : ℝ)) -
      (log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1)) atTop
      (𝓝 (((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).re)) := by
    have hbase := (Complex.tendsto_iteratedDeriv_sum_zetaDiffTerm n).tendsto_at
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    have h0 := (Complex.continuous_re.tendsto _).comp (hbase.const_mul ((-1 : ℂ) ^ n))
    have hF_eq : iteratedDeriv n (fun w : ℂ ↦ ∑' k : ℕ, Complex.zetaDiffTerm k w) 1 =
        iteratedDeriv n riemannZeta₀ 1 := by
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
      exact Complex.tsum_zetaDiffTerm_eqOn hs
    rw [hF_eq] at h0
    refine h0.congr fun N ↦ ?_
    have heq : ((-1 : ℂ) ^ n * iteratedDeriv n
        (fun w : ℂ ↦ ∑ k ∈ Finset.range N, Complex.zetaDiffTerm k w) 1).re =
        (∑ k ∈ Finset.Icc 1 N, (log (k : ℝ)) ^ n / (k : ℝ)) -
          (log ((N + 1 : ℕ) : ℝ)) ^ (n + 1) / ((n : ℝ) + 1) := by
      rw [Complex.iteratedDeriv_sum_zetaDiffTerm_one, ← mul_assoc, ← mul_pow,
        show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul, Complex.ofReal_re]
    exact heq
  have hadd := hre.add (Complex.tendsto_log_succ_pow_sub_log_pow_div n)
  rw [add_zero] at hadd
  have hlim : ((-1 : ℂ) ^ n * iteratedDeriv n riemannZeta₀ 1).re = stieltjesConstant n := by
    rw [Complex.iteratedDeriv_riemannZeta₀_one, ← mul_assoc, ← mul_pow,
      show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, one_mul, Complex.ofReal_re]
  rw [hlim] at hadd
  refine hadd.congr fun N ↦ ?_
  rw [stieltjesDiscrepancy_def]
  ring

/-- The zeroth Stieltjes constant equals the Euler–Mascheroni constant `γ`. -/
@[simp, grind =]
theorem stieltjesConstant_zero : stieltjesConstant 0 = eulerMascheroniConstant := by
  have h1 : Tendsto (stieltjesDiscrepancy 0) atTop (𝓝 (stieltjesConstant 0)) :=
    tendsto_stieltjesDiscrepancy 0
  have h2 : Tendsto (stieltjesDiscrepancy 0) atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_harmonic_sub_log.congr fun N ↦ (stieltjesDiscrepancy_zero N).symm
  exact tendsto_nhds_unique h1 h2

/-- Bridge between `Real.firstStieltjesConstant` and `Real.stieltjesConstant 1`. -/
theorem firstStieltjesConstant_eq : firstStieltjesConstant = stieltjesConstant 1 := by
  have h1 : Tendsto weightedLogHarmonicDiscrepancy atTop (𝓝 firstStieltjesConstant) :=
    tendsto_weightedLogHarmonicDiscrepancy
  have h2 : Tendsto weightedLogHarmonicDiscrepancy atTop (𝓝 (stieltjesConstant 1)) :=
    (tendsto_stieltjesDiscrepancy 1).congr fun N ↦ stieltjesDiscrepancy_one N
  exact tendsto_nhds_unique h1 h2

end Real

namespace Complex

/-- Conjugation symmetry of the regularized Riemann zeta function:
`riemannZeta₀ (conj s) = conj (riemannZeta₀ s)`. -/
theorem riemannZeta₀_conj (s : ℂ) : riemannZeta₀ (conj s) = conj (riemannZeta₀ s) := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp [riemannZeta₀_one]
  · have hcs : conj s ≠ 1 := (map_ne_one_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hs
    rw [riemannZeta₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hcs),
      riemannZeta₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hs), riemannZeta_conj]
    simp

/-- On the real axis, `riemannZeta₀ (x : ℂ)` is real-valued. -/
theorem riemannZeta₀_ofReal_eq (x : ℝ) :
    riemannZeta₀ (x : ℂ) = ((riemannZeta₀ (x : ℂ)).re : ℂ) := by
  have h : conj (riemannZeta₀ (x : ℂ)) = riemannZeta₀ (x : ℂ) := by
    rw [← riemannZeta₀_conj, conj_ofReal]
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- Global Taylor/Laurent power series expansion of `riemannZeta₀ (1 + z)` around `z = 0`. -/
theorem riemannZeta₀_add_one_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ riemannZeta₀ (1 + z))
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        (-1 : ℂ) ^ n * (Real.stieltjesConstant n : ℂ) / (n ! : ℂ)) 0 ⊤ := by
  let c : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (Real.stieltjesConstant n : ℂ) / (n ! : ℂ)
  have hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ c n * z ^ n) (riemannZeta₀ (1 + z)) := by
    intro z
    have hdiff : Differentiable ℂ (fun w : ℂ ↦ riemannZeta₀ (1 + w)) :=
      differentiable_riemannZeta₀.comp (differentiable_id.const_add 1)
    have ht := hasSum_taylorSeries_of_entire hdiff 0 z
    rw [sub_zero] at ht
    refine ht.congr_fun fun n ↦ ?_
    have hid : iteratedDeriv n (fun w : ℂ ↦ riemannZeta₀ (1 + w)) 0 =
        iteratedDeriv n riemannZeta₀ 1 := by
      have h := congrFun (iteratedDeriv_comp_const_add (n := n) (f := riemannZeta₀) (s := 1)) 0
      simpa using h
    rw [hid, iteratedDeriv_riemannZeta₀_one, smul_eq_mul, smul_eq_mul]
    dsimp [c]
    ring
  have hrad : ⊤ ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_
    have hsumm : Summable (fun n : ℕ ↦ c n * ((r : ℂ) + 1) ^ n) :=
      (hsum ((r : ℂ) + 1)).summable
    have htend : Tendsto (fun n : ℕ ↦ ‖c n * ((r : ℂ) + 1) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop, norm_zero] using hsumm.tendsto_cofinite_zero.norm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_lt_const zero_lt_one)
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hq_lt : (r : ℝ) / ((r : ℝ) + 1) < 1 :=
      div_lt_one (by positivity : (0 : ℝ) < (r : ℝ) + 1) |>.mpr (by linarith)
    have hgeom : Summable (fun n : ℕ ↦ ((r : ℝ) / ((r : ℝ) + 1)) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    refine hgeom.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hbn : ‖c n * ((r : ℂ) + 1) ^ n‖ < 1 := hN n hn
    have hr1_norm : ‖(r : ℂ) + 1‖ = (r : ℝ) + 1 := by
      have : ((r : ℂ) + 1) = (((r : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_pow, hr1_norm] at hbn
    rw [Real.norm_of_nonneg (by positivity), FormalMultilinearSeries.ofScalars_norm]
    have hc_le : ‖c n‖ ≤ 1 / ((r : ℝ) + 1) ^ n := by
      rw [le_div_iff₀ (by positivity)]
      exact hbn.le
    calc
      ‖c n‖ * (r : ℝ) ^ n ≤ (1 / ((r : ℝ) + 1) ^ n) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hc_le (pow_nonneg r.coe_nonneg n)
      _ = ((r : ℝ) / ((r : ℝ) + 1)) ^ n := by rw [div_pow]; ring
  refine ⟨hrad, ENNReal.coe_lt_top, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  convert hsum y using 1
  ext n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Local power series expansion of the pole-subtracted Riemann zeta function
`z ↦ ζ(1 + z) - z⁻¹` (extended by `γ` at `z = 0`). -/
theorem riemannZeta_add_one_hasFPowerSeriesAt :
    HasFPowerSeriesAt
      (fun z : ℂ ↦
        if z = 0 then (Real.eulerMascheroniConstant : ℂ) else riemannZeta (1 + z) - z⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        (-1 : ℂ) ^ n * (Real.stieltjesConstant n : ℂ) / (n ! : ℂ)) 0 := by
  have heq : (fun z : ℂ ↦
      if z = 0 then (Real.eulerMascheroniConstant : ℂ) else riemannZeta (1 + z) - z⁻¹) =
      fun z : ℂ ↦ riemannZeta₀ (1 + z) := by
    ext z
    by_cases hz : z = 0
    · subst hz; simp [riemannZeta₀_one]
    · have hz1 : 1 + z ≠ 1 := by intro h; exact hz (by linear_combination h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), riemannZeta₀,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz1), add_sub_cancel_left]
  rw [heq]
  exact riemannZeta₀_add_one_hasFPowerSeriesOnBall.hasFPowerSeriesAt

/-- Exact convergent Laurent expansion of `ζ(1 + z) - z⁻¹` for `z ≠ 0`:
`∑' n, (-1)^n * γ_n / n! * z^n = ζ(1 + z) - z⁻¹`. -/
theorem hasSum_riemannZeta_add_one {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (Real.stieltjesConstant n : ℂ) / (n ! : ℂ) * z ^ n)
      (riemannZeta (1 + z) - z⁻¹) := by
  have h := riemannZeta₀_add_one_hasFPowerSeriesOnBall.hasSum (y := z)
    (Metric.mem_eball.mpr (edist_lt_top z 0))
  rw [zero_add] at h
  have hz1 : 1 + z ≠ 1 := by intro h0; exact hz (by linear_combination h0)
  have hval : riemannZeta₀ (1 + z) = riemannZeta (1 + z) - z⁻¹ := by
    rw [riemannZeta₀, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hz1), add_sub_cancel_left]
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

end Complex

namespace Real

private lemma hasDerivAt_log_sq_div_id {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (log x) ^ 2 / x)
      ((2 * log t - (log t) ^ 2) / t ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (log x) ^ 2) (2 * (log t) ^ (2 - 1) * t⁻¹) t :=
    (hasDerivAt_log ht).pow 2
  have hd := h1.div (hasDerivAt_id' t) ht
  refine hd.congr_deriv ?_
  norm_num
  field_simp [ht]

private lemma hasDerivAt_two_log_sub_log_sq_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (2 * log x - (log x) ^ 2) / x ^ 2)
      ((2 * (log t) ^ 2 - 6 * log t + 2) / t ^ 3) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * log x - (log x) ^ 2)
      (2 * t⁻¹ - 2 * (log t) ^ (2 - 1) * t⁻¹) t :=
    ((hasDerivAt_log ht).const_mul 2).sub ((hasDerivAt_log ht).pow 2)
  have hd := hnum.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
  refine hd.congr_deriv ?_
  norm_num
  field_simp [ht]
  ring

private lemma strictMonoOn_deriv_log_sq_div_id_Ici_fifteen :
    StrictMonoOn (fun t : ℝ ↦ (2 * log t - (log t) ^ 2) / t ^ 2) (Set.Ici 15) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (2 * log t - (log t) ^ 2) / t ^ 2) (Set.Ici 15) :=
    fun t ht ↦
      ((hasDerivAt_two_log_sub_log_sq_div_sq
        (by linarith [Set.mem_Ici.mp ht])).continuousAt).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Set.Ici (15 : ℝ)),
      HasDerivWithinAt (fun x : ℝ ↦ (2 * log x - (log x) ^ 2) / x ^ 2)
        ((2 * (log t) ^ 2 - 6 * log t + 2) / t ^ 3) (interior (Set.Ici 15)) t := by
    intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_two_log_sub_log_sq_div_sq
      (by linarith [Set.mem_Ioi.mp ht])).hasDerivWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 15) hcont hderiv fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_pos : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
  have hlog15 : (2.7 : ℝ) < log 15 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_three_gt_d9, log_five_gt_d9]
  have hlogt : (2.7 : ℝ) < log t := hlog15.trans (log_lt_log (by norm_num) ht)
  have hnum : 0 < 2 * (log t) ^ 2 - 6 * log t + 2 := by nlinarith
  exact div_pos hnum (pow_pos ht_pos 3)

private lemma hasDerivAt_log_cube_div_three {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (log x) ^ 3 / 3) ((log t) ^ 2 / t) t := by
  have hd := ((hasDerivAt_log ht).pow 3).div_const 3
  refine hd.congr_deriv ?_
  norm_num
  field_simp [ht]

private lemma secant_and_tangent_log_sq_div_id {k : ℕ} (hk : 15 ≤ k) :
    (log ((k + 1 : ℕ) : ℝ)) ^ 2 / ((k + 1 : ℕ) : ℝ) -
      ((2 * log ((k + 1 : ℕ) : ℝ) - (log ((k + 1 : ℕ) : ℝ)) ^ 2) /
        ((k + 1 : ℕ) : ℝ) ^ 2) / 2 ≤
      ((log ((k + 1 : ℕ) : ℝ)) ^ 3 - (log (k : ℝ)) ^ 3) / 3 ∧
    ((log ((k + 1 : ℕ) : ℝ)) ^ 3 - (log (k : ℝ)) ^ 3) / 3 ≤
      ((log (k : ℝ)) ^ 2 / (k : ℝ) +
        (log ((k + 1 : ℕ) : ℝ)) ^ 2 / ((k + 1 : ℕ) : ℝ)) / 2 := by
  let f : ℝ → ℝ := fun t ↦ (log t) ^ 2 / t
  let f' : ℝ → ℝ := fun t ↦ (2 * log t - (log t) ^ 2) / t ^ 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hk15 : (15 : ℝ) ≤ k := by exact_mod_cast hk
  have htan : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      f ((k + 1 : ℕ) : ℝ) - f' ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - t) ≤ f t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp
    · have ht_pos : 0 < t := hk_pos.trans_le ht.1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun _ hx ↦
          (hasDerivAt_log_sq_div_id (ht_pos.trans_le hx.1).ne').continuousAt.continuousWithinAt)
        (fun _ hx ↦ hasDerivAt_log_sq_div_id (ht_pos.trans hx.1).ne')
      have hc15 : c ∈ Set.Ici (15 : ℝ) := Set.mem_Ici.mpr (hk15.trans (ht.1.trans hc.1.le))
      have hk115 : ((k + 1 : ℕ) : ℝ) ∈ Set.Ici (15 : ℝ) :=
        Set.mem_Ici.mpr (hk15.trans (ht.1.trans hlt.le))
      have hlt_d : f' c < f' ((k + 1 : ℕ) : ℝ) :=
        strictMonoOn_deriv_log_sq_div_id_Ici_fifteen hc15 hk115 hc.2
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt)] at hlt_d
      linarith
  have hsec : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      f t ≤ (1 - (t - (k : ℝ))) * f (k : ℝ) + (t - (k : ℝ)) * f ((k + 1 : ℕ) : ℝ) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt_l
    · simp
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt_r
      · simp
      · have ht_pos : 0 < t := hk_pos.trans_le ht.1
        obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hlt_l
          (fun _ hx ↦
            (hasDerivAt_log_sq_div_id (hk_pos.trans_le hx.1).ne').continuousAt.continuousWithinAt)
          (fun _ hx ↦ hasDerivAt_log_sq_div_id (hk_pos.trans hx.1).ne')
        obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hlt_r
          (fun _ hx ↦
            (hasDerivAt_log_sq_div_id (ht_pos.trans_le hx.1).ne').continuousAt.continuousWithinAt)
          (fun _ hx ↦ hasDerivAt_log_sq_div_id (ht_pos.trans hx.1).ne')
        have hc₁15 : c₁ ∈ Set.Ici (15 : ℝ) := Set.mem_Ici.mpr (hk15.trans hc₁.1.le)
        have hc₂15 : c₂ ∈ Set.Ici (15 : ℝ) :=
          Set.mem_Ici.mpr (hk15.trans (ht.1.trans hc₂.1.le))
        have hlt_d : f' c₁ < f' c₂ :=
          strictMonoOn_deriv_log_sq_div_id_Ici_fifteen hc₁15 hc₂15 (hc₁.2.trans hc₂.1)
        rw [hs₁, hs₂, div_lt_div_iff₀ (sub_pos.mpr hlt_l) (sub_pos.mpr hlt_r)] at hlt_d
        have hsub : ((k + 1 : ℕ) : ℝ) - t = 1 - (t - (k : ℝ)) := by push_cast; ring
        rw [hsub] at hlt_d
        linarith
  have hint_f : IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hk_le] at ht
    exact (hasDerivAt_log_sq_div_id (hk_pos.trans_le ht.1).ne').continuousAt.continuousWithinAt
  have hint_tan : IntervalIntegrable
      (fun t : ℝ ↦ f ((k + 1 : ℕ) : ℝ) - f' ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - t))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (continuous_const.sub
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hint_sec : IntervalIntegrable
      (fun t : ℝ ↦ (1 - (t - (k : ℝ))) * f (k : ℝ) + (t - (k : ℝ)) * f ((k + 1 : ℕ) : ℝ))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
      ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable _ _
  have hf_eval : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) =
      ((log ((k + 1 : ℕ) : ℝ)) ^ 3 - (log (k : ℝ)) ^ 3) / 3 := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ (log x) ^ 3 / 3) (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hk_le] at ht
      exact hasDerivAt_log_cube_div_three (hk_pos.trans_le ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_f, sub_div]
  have htan_eval : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (f ((k + 1 : ℕ) : ℝ) - f' ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - t))) =
      f ((k + 1 : ℕ) : ℝ) - f' ((k + 1 : ℕ) : ℝ) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ f ((k + 1 : ℕ) : ℝ) * x +
          f' ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - x) ^ 2 / 2)
          (f ((k + 1 : ℕ) : ℝ) - f' ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - t)) t := by
      intro t _
      have h1 := (hasDerivAt_id' t).const_mul (f ((k + 1 : ℕ) : ℝ))
      have h2 := (hasDerivAt_const t ((k + 1 : ℕ) : ℝ)).sub (hasDerivAt_id' t)
      have h3 := ((h2.pow 2).const_mul (f' ((k + 1 : ℕ) : ℝ))).div_const 2
      exact (h1.add h3).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_tan]
    push_cast; ring
  have hsec_eval : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((1 - (t - (k : ℝ))) * f (k : ℝ) + (t - (k : ℝ)) * f ((k + 1 : ℕ) : ℝ))) =
      (f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ -f (k : ℝ) * (1 - (x - (k : ℝ))) ^ 2 / 2 +
          f ((k + 1 : ℕ) : ℝ) * (x - (k : ℝ)) ^ 2 / 2)
          ((1 - (t - (k : ℝ))) * f (k : ℝ) + (t - (k : ℝ)) * f ((k + 1 : ℕ) : ℝ)) t := by
      intro t _
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - (x - (k : ℝ))) (0 - (1 - 0)) t :=
        (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).sub (hasDerivAt_const t (k : ℝ)))
      have hb : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ)) (1 - 0) t :=
        (hasDerivAt_id' t).sub (hasDerivAt_const t (k : ℝ))
      have h1 := ((ha.pow 2).const_mul (-f (k : ℝ))).div_const 2
      have h2 := ((hb.pow 2).const_mul (f ((k + 1 : ℕ) : ℝ))).div_const 2
      exact (h1.add h2).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sec]
    push_cast; ring
  have hm1 := intervalIntegral.integral_mono_on hk_le hint_tan hint_f htan
  have hm2 := intervalIntegral.integral_mono_on hk_le hint_f hint_sec hsec
  rw [htan_eval, hf_eval] at hm1
  rw [hf_eval, hsec_eval] at hm2
  exact ⟨hm1, hm2⟩

private lemma stieltjesDiscrepancy_two_sandwich {k : ℕ} (hk : 15 ≤ k) :
    ((log (k + 1 : ℕ)) ^ 2 / ((k + 1 : ℕ) : ℝ) - (log (k : ℝ)) ^ 2 / (k : ℝ)) / 2 ≤
      stieltjesDiscrepancy 2 (k + 1) - stieltjesDiscrepancy 2 k ∧
    stieltjesDiscrepancy 2 (k + 1) - stieltjesDiscrepancy 2 k ≤
      ((log ((k + 2 : ℕ) : ℝ)) ^ 2 / ((k + 2 : ℕ) : ℝ) -
        (log ((k + 1 : ℕ) : ℝ)) ^ 2 / ((k + 1 : ℕ) : ℝ)) / 2 := by
  have hst := secant_and_tangent_log_sq_div_id hk
  have hdiff : stieltjesDiscrepancy 2 (k + 1) - stieltjesDiscrepancy 2 k =
      (log ((k + 1 : ℕ) : ℝ)) ^ 2 / ((k + 1 : ℕ) : ℝ) -
        ((log ((k + 1 : ℕ) : ℝ)) ^ 3 - (log (k : ℝ)) ^ 3) / 3 := by
    rw [stieltjesDiscrepancy_def, stieltjesDiscrepancy_def,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    norm_num
    ring
  have hslope : (2 * log ((k + 1 : ℕ) : ℝ) - (log ((k + 1 : ℕ) : ℝ)) ^ 2) /
      ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      (log ((k + 2 : ℕ) : ℝ)) ^ 2 / ((k + 2 : ℕ) : ℝ) -
        (log ((k + 1 : ℕ) : ℝ)) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hlt : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (k + 1)
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (log t) ^ 2 / t)
      (fun t : ℝ ↦ (2 * log t - (log t) ^ 2) / t ^ 2) hlt
      (fun _ hx ↦
        (hasDerivAt_log_sq_div_id (hk1_pos.trans_le hx.1).ne').continuousAt.continuousWithinAt)
      (fun _ hx ↦ hasDerivAt_log_sq_div_id (hk1_pos.trans hx.1).ne')
    have hk115 : (15 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 15 ≤ k + 1)
    have hc15 : (15 : ℝ) ≤ c := hk115.trans hc.1.le
    have hlt_d := strictMonoOn_deriv_log_sq_div_id_Ici_fifteen
      (Set.mem_Ici.mpr hk115) (Set.mem_Ici.mpr hc15) hc.1
    have hsub : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, div_one] at hsl
    linarith
  rw [hdiff]
  exact ⟨by linarith [hst.2], by linarith [hst.1, hslope]⟩

private lemma stieltjesConstant_two_sandwich :
    stieltjesDiscrepancy 2 15 - (log 15) ^ 2 / 30 ≤ stieltjesConstant 2 ∧
      stieltjesConstant 2 ≤ stieltjesDiscrepancy 2 15 - (log 16) ^ 2 / 32 := by
  have htele : ∀ d : ℕ,
      stieltjesDiscrepancy 2 15 - (log 15) ^ 2 / 30 +
        (log ((15 + d : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d : ℕ) : ℝ)) ≤
      stieltjesDiscrepancy 2 (15 + d) ∧
      stieltjesDiscrepancy 2 (15 + d) ≤
        stieltjesDiscrepancy 2 15 - (log 16) ^ 2 / 32 +
          (log ((15 + d + 1 : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d + 1 : ℕ) : ℝ)) := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hs := stieltjesDiscrepancy_two_sandwich (k := 15 + d) (by omega)
      have he1 : (log ((15 + d : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d : ℕ) : ℝ)) +
          ((log ((15 + d + 1 : ℕ) : ℝ)) ^ 2 / ((15 + d + 1 : ℕ) : ℝ) -
            (log ((15 + d : ℕ) : ℝ)) ^ 2 / ((15 + d : ℕ) : ℝ)) / 2 =
          (log ((15 + d + 1 : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d + 1 : ℕ) : ℝ)) := by ring
      have he2 : (log ((15 + d + 1 : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d + 1 : ℕ) : ℝ)) +
          ((log ((15 + d + 2 : ℕ) : ℝ)) ^ 2 / ((15 + d + 2 : ℕ) : ℝ) -
            (log ((15 + d + 1 : ℕ) : ℝ)) ^ 2 / ((15 + d + 1 : ℕ) : ℝ)) / 2 =
          (log ((15 + d + 2 : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d + 2 : ℕ) : ℝ)) := by ring
      exact ⟨by linarith [ih.1, hs.1, he1], by linarith [ih.2, hs.2, he2]⟩
  have hlog_div : Tendsto (fun N : ℕ ↦ (log (N : ℝ)) ^ 2 / (2 * (N : ℝ))) atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ (log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hc := (hr.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hc
    refine hc.congr fun N ↦ by dsimp; ring
  have hdisc : Tendsto (fun d : ℕ ↦ stieltjesDiscrepancy 2 (15 + d)) atTop
      (𝓝 (stieltjesConstant 2)) := by
    simpa only [Nat.add_comm 15] using
      (tendsto_add_atTop_iff_nat 15).mpr (tendsto_stieltjesDiscrepancy 2)
  have hlow_t : Tendsto (fun d : ℕ ↦ stieltjesDiscrepancy 2 15 - (log 15) ^ 2 / 30 +
      (log ((15 + d : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d : ℕ) : ℝ))) atTop
      (𝓝 (stieltjesDiscrepancy 2 15 - (log 15) ^ 2 / 30 + 0)) :=
    tendsto_const_nhds.add (by
      simpa only [Nat.add_comm 15] using (tendsto_add_atTop_iff_nat 15).mpr hlog_div)
  have hhi_t : Tendsto (fun d : ℕ ↦ stieltjesDiscrepancy 2 15 - (log 16) ^ 2 / 32 +
      (log ((15 + d + 1 : ℕ) : ℝ)) ^ 2 / (2 * ((15 + d + 1 : ℕ) : ℝ))) atTop
      (𝓝 (stieltjesDiscrepancy 2 15 - (log 16) ^ 2 / 32 + 0)) := by
    refine tendsto_const_nhds.add ?_
    have hshift : Tendsto (fun d : ℕ ↦ (log ((d + 16 : ℕ) : ℝ)) ^ 2 / (2 * ((d + 16 : ℕ) : ℝ)))
        atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 16).mpr hlog_div
    refine hshift.congr fun d ↦ ?_
    have hd : 15 + d + 1 = d + 16 := by omega
    rw [hd]
  rw [add_zero] at hlow_t hhi_t
  exact ⟨le_of_tendsto_of_tendsto hlow_t hdisc (Eventually.of_forall fun d ↦ (htele d).1),
    le_of_tendsto_of_tendsto hdisc hhi_t (Eventually.of_forall fun d ↦ (htele d).2)⟩

private lemma log_seven_bounds : (1.945 : ℝ) ≤ log 7 ∧ log 7 ≤ 1.947 := by
  have h := abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 3
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h
  exact ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

private lemma log_eleven_bounds : (2.397 : ℝ) ≤ log 11 ∧ log 11 ≤ 2.399 := by
  have h := abs_log_sub_add_sum_range_le (x := (1 / 12 : ℝ)) (by norm_num) 2
  rw [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num, log_div (by norm_num) (by norm_num),
    show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h
  exact ⟨by linarith [log_two_gt_d9, log_three_gt_d9],
    by linarith [log_two_lt_d9, log_three_lt_d9]⟩

private lemma log_thirteen_bounds : (2.564 : ℝ) ≤ log 13 ∧ log 13 ≤ 2.566 := by
  have h := abs_log_sub_add_sum_range_le (x := (-1 / 12 : ℝ)) (by norm_num) 2
  rw [show (1 : ℝ) - (-1 / 12 : ℝ) = 13 / 12 by norm_num, log_div (by norm_num) (by norm_num),
    show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h
  exact ⟨by linarith [log_two_gt_d9, log_three_gt_d9],
    by linarith [log_two_lt_d9, log_three_lt_d9]⟩

private lemma sq_bounds {x a b : ℝ} (ha : 0 ≤ a) (hx : a ≤ x ∧ x ≤ b) :
    a ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ b ^ 2 :=
  ⟨pow_le_pow_left₀ ha hx.1 2, pow_le_pow_left₀ (ha.trans hx.1) hx.2 2⟩

/-- Strict numerical bounds `-0.05 < γ_2 < 0.05` on the second Stieltjes constant. -/
theorem stieltjesConstant_two_bounds :
    -0.05 < stieltjesConstant 2 ∧ stieltjesConstant 2 < 0.05 := by
  have hsand := stieltjesConstant_two_sandwich
  have h2 : (0.6931 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.6932 :=
    ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩
  have h3 : (1.0986 : ℝ) ≤ log 3 ∧ log 3 ≤ 1.0987 :=
    ⟨by linarith [log_three_gt_d9], by linarith [log_three_lt_d9]⟩
  have h5 : (1.6094 : ℝ) ≤ log 5 ∧ log 5 ≤ 1.6095 :=
    ⟨by linarith [log_five_gt_d9], by linarith [log_five_lt_d9]⟩
  have h4 : (1.3862 : ℝ) ≤ log 4 ∧ log 4 ≤ 1.3864 := by
    rw [log_four_eq]; exact ⟨by linarith, by linarith⟩
  have h6 : (1.7917 : ℝ) ≤ log 6 ∧ log 6 ≤ 1.7919 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have h7 := log_seven_bounds
  have h8 : (2.0793 : ℝ) ≤ log 8 ∧ log 8 ≤ 2.0796 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; exact ⟨by linarith, by linarith⟩
  have h9 : (2.1972 : ℝ) ≤ log 9 ∧ log 9 ≤ 2.1974 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; exact ⟨by linarith, by linarith⟩
  have h10 : (2.3025 : ℝ) ≤ log 10 ∧ log 10 ≤ 2.3027 := by
    rw [log_ten_eq]; exact ⟨by linarith, by linarith⟩
  have h11 := log_eleven_bounds
  have h12 : (2.4848 : ℝ) ≤ log 12 ∧ log 12 ≤ 2.4851 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    exact ⟨by linarith, by linarith⟩
  have h13 := log_thirteen_bounds
  have h14 : (2.6381 : ℝ) ≤ log 14 ∧ log 14 ≤ 2.6402 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, log_mul (by norm_num) (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have h15 : (2.7080 : ℝ) ≤ log 15 ∧ log 15 ≤ 2.7082 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have h16 : (2.7724 : ℝ) ≤ log 16 ∧ log 16 ≤ 2.7728 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; exact ⟨by linarith, by linarith⟩
  have q2 := sq_bounds (by norm_num) h2
  have q3 := sq_bounds (by norm_num) h3
  have q4 := sq_bounds (by norm_num) h4
  have q5 := sq_bounds (by norm_num) h5
  have q6 := sq_bounds (by norm_num) h6
  have q7 := sq_bounds (by norm_num) h7
  have q8 := sq_bounds (by norm_num) h8
  have q9 := sq_bounds (by norm_num) h9
  have q10 := sq_bounds (by norm_num) h10
  have q11 := sq_bounds (by norm_num) h11
  have q12 := sq_bounds (by norm_num) h12
  have q13 := sq_bounds (by norm_num) h13
  have q14 := sq_bounds (by norm_num) h14
  have q15 := sq_bounds (by norm_num) h15
  have q16 := sq_bounds (by norm_num) h16
  have c15 : (2.7080 : ℝ) ^ 3 ≤ (log 15) ^ 3 ∧ (log 15) ^ 3 ≤ (2.7082 : ℝ) ^ 3 :=
    ⟨pow_le_pow_left₀ (by norm_num) h15.1 3,
      pow_le_pow_left₀ (by linarith [h15.1]) h15.2 3⟩
  have hu15 : stieltjesDiscrepancy 2 15 =
      (log 2) ^ 2 / 2 + (log 3) ^ 2 / 3 + (log 4) ^ 2 / 4 + (log 5) ^ 2 / 5 +
      (log 6) ^ 2 / 6 + (log 7) ^ 2 / 7 + (log 8) ^ 2 / 8 + (log 9) ^ 2 / 9 +
      (log 10) ^ 2 / 10 + (log 11) ^ 2 / 11 + (log 12) ^ 2 / 12 + (log 13) ^ 2 / 13 +
      (log 14) ^ 2 / 14 + (log 15) ^ 2 / 15 - (log 15) ^ 3 / 3 := by
    rw [stieltjesDiscrepancy_def]
    simp only [Nat.reduceLeDiff, Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, log_one, zero_pow two_ne_zero, zero_div, zero_add, Nat.cast_ofNat]
    norm_num
  have hs_lo : -0.04 < stieltjesDiscrepancy 2 15 - (log 15) ^ 2 / 30 := by
    rw [hu15]; linarith
  have hs_hi : stieltjesDiscrepancy 2 15 - (log 16) ^ 2 / 32 < 0.04 := by
    rw [hu15]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Explicit absolute-value bound `|γ_2| ≤ 0.05` on the second Stieltjes constant. -/
theorem abs_stieltjesConstant_two_le : |stieltjesConstant 2| ≤ 0.05 :=
  (abs_lt.mpr stieltjesConstant_two_bounds).le

end Real
