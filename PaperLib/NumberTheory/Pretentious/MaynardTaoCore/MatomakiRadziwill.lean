/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve
public import PaperLib.NumberTheory.Sieve.MontgomeryMeanValue
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Matomäki–Radziwiłł Short-Interval Averages and Parseval $L^2$ Reduction

This module develops the analytic short-interval variance and Parseval frequency-cutoff
machinery underlying the Matomäki–Radziwiłł theorem on multiplicative functions in almost all
short intervals (Annals of Mathematics 183, 2016):

* **Part A.1 — Short-interval averages, dyadic Dirichlet polynomials, and kernel**:
  `Pretentious.shortIntervalLogSum`, `Pretentious.shortIntervalAvg`,
  `Pretentious.dyadicDirichletPoly`, `Pretentious.shortIntervalVariance`,
  `Pretentious.shortIntervalKernel`, `Pretentious.shortIntervalKernelDiff`, trivial norm bounds,
  and the quantitative additive-to-logarithmic short-interval comparison
  `Pretentious.norm_shortIntervalAvg_sub_shortIntervalLogSum_le`.
* **Part A.2 — Kernel bounds and Plancherel variance reduction**:
  continuity and small-, uniform-, and high-frequency bounds for
  `Pretentious.shortIntervalKernelDiff`, and the Plancherel bound
  `Pretentious.shortIntervalVariance_le_integral_dyadicDirichletPoly`.
* **Part A.3 — Mean-value bound and frequency-cutoff Parseval bound**:
  `Pretentious.integral_dirichletPoly_Icc_norm_sq_le`,
  `Pretentious.integral_dyadicDirichletPoly_norm_sq_le`,
  `Pretentious.integral_dyadicDirichletPoly_norm_sq_le_of_bounded`,
  `Pretentious.shortIntervalVariance_le_cutoff`, and
  `Pretentious.exists_shortIntervalVariance_le_cutoff`.
* **Part A.4 — Almost-all short-interval Markov / Chebyshev bound**:
  `Pretentious.measureReal_shortInterval_exceptional_le` and concrete non-vacuity witnesses.

The companion module `PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwillBilinear`
develops the Turán–Kubilius, Ramaré bilinear factorization, and small- and large-values splitting
estimates. Every declaration in this module is proved unconditionally under standard Lean axioms.

## References

* K. Matomäki, M. Radziwiłł, *Multiplicative functions in short intervals*,
  Annals of Mathematics **183** (2016), 1015–1056, Lemma 14 and Sections 2–3.
-/

public section

noncomputable section

open scoped BigOperators FourierTransform ENNReal
open MeasureTheory Filter

namespace Pretentious

/-! ### Part A.1: Short-Interval Averages, Dyadic Dirichlet Polynomials, and Kernel -/

/-- Logarithmic short-interval sum of `f` over `(x, e^δ x]`: `∑_{x < n ≤ e^δ x} f(n) / n`. -/
def shortIntervalLogSum (f : ℕ → ℂ) (x δ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), f n / (n : ℂ)

/-- Additive short-interval average of `f` over `(x, x + h]`: `h⁻¹ ∑_{x < n ≤ x + h} f(n)`. -/
def shortIntervalAvg (f : ℕ → ℂ) (x h : ℝ) : ℂ :=
  (1 / (h : ℂ)) * ∑ n ∈ (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), f n

/-- Dyadic Dirichlet polynomial on `(X, 4X]` at `1 + it`: `∑_{X < n ≤ 4X} f(n) n^{-1 - it}`. -/
def dyadicDirichletPoly (f : ℕ → ℂ) (X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))

/-- Logarithmic $L^2$ variance comparing scales `δ` and `Δ` across `(X, 2X]`. -/
def shortIntervalVariance (f : ℕ → ℂ) (X δ Δ : ℝ) : ℝ :=
  ∫ x in Set.Ioc X (2 * X),
    ‖(1 / (δ : ℂ)) * shortIntervalLogSum f x δ -
      (1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ‖ ^ 2 / x

/-- Normalized Fourier kernel of a logarithmic window of length `h`:
`(e^{ith} - 1) / (ith)` for `t ≠ 0`, and `1` at `t = 0`. -/
def shortIntervalKernel (h t : ℝ) : ℂ :=
  if t = 0 then 1
  else (Complex.exp (Complex.I * (t : ℂ) * (h : ℂ)) - 1) / (Complex.I * (t : ℂ) * (h : ℂ))

/-- Difference of normalized logarithmic window kernels at scales `δ` and `Δ`. -/
def shortIntervalKernelDiff (δ Δ t : ℝ) : ℂ := shortIntervalKernel δ t - shortIntervalKernel Δ t

theorem shortIntervalLogSum_def (f : ℕ → ℂ) (x δ : ℝ) :
    shortIntervalLogSum f x δ =
      ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)),
        f n / (n : ℂ) := by rfl

theorem shortIntervalAvg_def (f : ℕ → ℂ) (x h : ℝ) :
    shortIntervalAvg f x h =
      (1 / (h : ℂ)) *
        ∑ n ∈ (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), f n := by rfl

theorem dyadicDirichletPoly_def (f : ℕ → ℂ) (X t : ℝ) :
    dyadicDirichletPoly f X t =
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
        f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by rfl

theorem shortIntervalVariance_def (f : ℕ → ℂ) (X δ Δ : ℝ) :
    shortIntervalVariance f X δ Δ = ∫ x in Set.Ioc X (2 * X),
      ‖(1 / (δ : ℂ)) * shortIntervalLogSum f x δ -
        (1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ‖ ^ 2 / x := by rfl

theorem shortIntervalKernel_def (h t : ℝ) :
    shortIntervalKernel h t = if t = 0 then 1
      else (Complex.exp (Complex.I * (t : ℂ) * (h : ℂ)) - 1) /
        (Complex.I * (t : ℂ) * (h : ℂ)) := by rfl

theorem shortIntervalKernelDiff_def (δ Δ t : ℝ) :
    shortIntervalKernelDiff δ Δ t = shortIntervalKernel δ t - shortIntervalKernel Δ t := by rfl

@[simp] theorem shortIntervalLogSum_zero_fun (x δ : ℝ) :
    shortIntervalLogSum (fun _ ↦ 0) x δ = 0 := by simp [shortIntervalLogSum_def]

@[simp] theorem shortIntervalAvg_zero_fun (x h : ℝ) :
    shortIntervalAvg (fun _ ↦ 0) x h = 0 := by simp [shortIntervalAvg_def]

@[simp] theorem dyadicDirichletPoly_zero_fun (X t : ℝ) :
    dyadicDirichletPoly (fun _ ↦ 0) X t = 0 := by simp [dyadicDirichletPoly_def]

@[simp] theorem shortIntervalVariance_zero_fun (X δ Δ : ℝ) :
    shortIntervalVariance (fun _ ↦ 0) X δ Δ = 0 := by simp [shortIntervalVariance_def]

@[simp] theorem shortIntervalKernel_zero (h : ℝ) :
    shortIntervalKernel h 0 = 1 := by simp [shortIntervalKernel_def]

@[simp] theorem shortIntervalKernelDiff_zero (δ Δ : ℝ) :
    shortIntervalKernelDiff δ Δ 0 = 0 := by simp [shortIntervalKernelDiff_def]

theorem shortIntervalKernelDiff_eq_of_ne_zero (δ Δ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    shortIntervalKernelDiff δ Δ t =
      (Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ)) - 1) / (Complex.I * (t : ℂ) * (δ : ℂ)) -
      (Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1) / (Complex.I * (t : ℂ) * (Δ : ℂ)) := by
  simp [shortIntervalKernelDiff_def, shortIntervalKernel_def, ht]

theorem shortIntervalVariance_nonneg (f : ℕ → ℂ) {X : ℝ} (hX : 0 ≤ X) (δ Δ : ℝ) :
    0 ≤ shortIntervalVariance f X δ Δ := by
  rw [shortIntervalVariance_def]
  exact setIntegral_nonneg measurableSet_Ioc fun _ hx ↦ div_nonneg (sq_nonneg _)
    (le_trans hX hx.1.le)

private lemma card_filter_Icc_gt_le {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (((Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))).card : ℝ) ≤ h + 1 := by
  have hsub : (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) ⊆ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ :=
    fun _ hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr hn.2, hn.1.2⟩
  have h1 : (((Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))).card : ℝ) ≤
      ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))] at h1
  linarith [Nat.floor_le (by linarith : 0 ≤ x + h), Nat.lt_floor_add_one x]

/-- Trivial norm bound for `shortIntervalLogSum` when `f` is `1`-bounded. -/
theorem norm_shortIntervalLogSum_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    ‖shortIntervalLogSum f x δ‖ ≤ ((⌊Real.exp δ * x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / x := by
  rw [shortIntervalLogSum_def]
  set S := (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
  have hS_sub : S ⊆ Finset.Ioc ⌊x⌋₊ ⌊Real.exp δ * x⌋₊ := fun _ hn ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hx.le).mpr hn.2, hn.1.2⟩
  have hle : ⌊x⌋₊ ≤ ⌊Real.exp δ * x⌋₊ :=
    Nat.floor_mono (le_mul_of_one_le_left hx.le (Real.one_le_exp hδ))
  calc ‖∑ n ∈ S, f n / (n : ℂ)‖ ≤ ∑ n ∈ S, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (1 / x) := Finset.sum_le_sum fun n hn ↦ by
      simp only [S, Finset.mem_filter] at hn; rw [norm_div, Complex.norm_natCast]
      exact div_le_div₀ zero_le_one (hf n) hx hn.2.le
    _ = (S.card : ℝ) * (1 / x) := by simp
    _ ≤ ((Finset.Ioc ⌊x⌋₊ ⌊Real.exp δ * x⌋₊).card : ℝ) * (1 / x) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS_sub) (by positivity)
    _ = ((⌊Real.exp δ * x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / x := by
      rw [Nat.card_Ioc, Nat.cast_sub hle, mul_one_div]

/-- Trivial norm bound for `shortIntervalAvg` when `f` is `1`-bounded. -/
theorem norm_shortIntervalAvg_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) : ‖shortIntervalAvg f x h‖ ≤ (h + 1) / h := by
  rw [shortIntervalAvg_def, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  set S := (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
  calc 1 / h * ‖∑ n ∈ S, f n‖ ≤ 1 / h * ∑ n ∈ S, ‖f n‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ 1 / h * ∑ _n ∈ S, (1 : ℝ) := by gcongr; exact hf _
    _ = 1 / h * (S.card : ℝ) := by simp
    _ ≤ 1 / h * (h + 1) := by gcongr; exact card_filter_Icc_gt_le hx hh.le
    _ = (h + 1) / h := by ring

/-- Quantitative comparison between the additive short-interval average over `(x, x + h]`
and the normalized logarithmic short-interval sum with `δ = log (1 + h / x)`. -/
theorem norm_shortIntervalAvg_sub_shortIntervalLogSum_le
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ‖shortIntervalAvg f x h - (1 / ((Real.log (1 + h / x) : ℝ) : ℂ)) *
        shortIntervalLogSum f x (Real.log (1 + h / x))‖ ≤ (h + 1) * (2 * x + h) / x ^ 2 := by
  set δ : ℝ := Real.log (1 + h / x)
  have h1u : 0 < 1 + h / x := by positivity
  have hexp : Real.exp δ * x = x + h := by rw [Real.exp_log h1u]; field_simp
  have hδ_pos : 0 < δ := Real.log_pos (by linarith [div_pos hh hx])
  have hδ_le : δ ≤ h / x := by linarith [Real.log_le_sub_one_of_pos h1u]
  have hδ_ge : h / (x + h) ≤ δ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at h1
    have h2 : 1 - (1 + h / x)⁻¹ = h / (x + h) := by field_simp; ring
    linarith
  have hinv_diff : |1 / h - 1 / (δ * x)| ≤ 1 / x := by
    have hlo : 1 / h ≤ 1 / (δ * x) := one_div_le_one_div_of_le (mul_pos hδ_pos hx)
      (le_trans (mul_le_mul_of_nonneg_right hδ_le hx.le) (le_of_eq (div_mul_cancel₀ h hx.ne')))
    have hhi : 1 / (δ * x) ≤ (x + h) / (h * x) := by
      rw [div_le_div_iff₀ (mul_pos hδ_pos hx) (mul_pos hh hx), one_mul]
      have hm := mul_le_mul_of_nonneg_right hδ_ge (by linarith : 0 ≤ x + h)
      rw [div_mul_cancel₀ h (by linarith)] at hm; nlinarith
    have hEq : (x + h) / (h * x) - 1 / h = 1 / x := by field_simp; ring
    exact abs_le.mpr ⟨by linarith, by linarith [div_pos one_pos hx]⟩
  set S := (Finset.Icc 1 ⌊x + h⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
  have hrew : shortIntervalAvg f x h - (1 / (δ : ℂ)) * shortIntervalLogSum f x δ =
      ∑ n ∈ S, f n * ((1 / (h : ℂ) - 1 / ((δ : ℂ) * (x : ℂ))) +
        (1 / (δ : ℂ)) * (1 / (x : ℂ) - 1 / (n : ℂ))) := by
    rw [shortIntervalAvg_def, shortIntervalLogSum_def, hexp, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp; ring
  rw [hrew]
  calc ‖∑ n ∈ S, _‖ ≤ ∑ n ∈ S, ‖f n * _‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, ((2 * x + h) / x ^ 2) := Finset.sum_le_sum fun n hn ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_le : (n : ℝ) ≤ x + h := le_trans (Nat.cast_le.mpr hn.1.2) (Nat.floor_le (by linarith))
      have hterm1 : ‖(1 : ℂ) / (h : ℂ) - 1 / ((δ : ℂ) * (x : ℂ))‖ ≤ 1 / x := by
        rw [show (1 : ℂ) / (h : ℂ) - 1 / ((δ : ℂ) * (x : ℂ)) =
            ((1 / h - 1 / (δ * x) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]; exact hinv_diff
      have hsub_nn : 0 ≤ 1 / x - 1 / (n : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hx hn.2.le)
      have hterm2 : ‖(1 : ℂ) / (δ : ℂ) * (1 / (x : ℂ) - 1 / (n : ℂ))‖ ≤ (x + h) / x ^ 2 := by
        rw [show (1 : ℂ) / (x : ℂ) - 1 / (n : ℂ) = ((1 / x - 1 / (n : ℝ) : ℝ) : ℂ) by
            push_cast; rfl, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le, Real.norm_of_nonneg hsub_nn]
        have hdiff_le : 1 / x - 1 / (n : ℝ) ≤ h / x ^ 2 := by
          rw [show 1 / x - 1 / (n : ℝ) = ((n : ℝ) - x) / (x * (n : ℝ)) by
            field_simp [hx.ne', (lt_trans hx hn.2).ne']]
          calc ((n : ℝ) - x) / (x * (n : ℝ)) ≤ h / (x * (n : ℝ)) := by gcongr; linarith
            _ ≤ h / (x * x) := by gcongr; exact hn.2.le
            _ = h / x ^ 2 := by ring
        have hinvδ : 1 / δ ≤ (x + h) / h := by
          rw [div_le_div_iff₀ hδ_pos hh, one_mul]
          have hm := mul_le_mul_of_nonneg_right hδ_ge (by linarith : 0 ≤ x + h)
          rw [div_mul_cancel₀ h (by linarith)] at hm; linarith
        calc 1 / δ * (1 / x - 1 / (n : ℝ)) ≤ ((x + h) / h) * (h / x ^ 2) := by gcongr
          _ = (x + h) / x ^ 2 := by field_simp
      calc ‖f n * _‖ = ‖f n‖ * ‖_‖ := norm_mul _ _
        _ ≤ 1 * (‖(1 : ℂ) / (h : ℂ) - 1 / ((δ : ℂ) * (x : ℂ))‖ +
            ‖(1 : ℂ) / (δ : ℂ) * (1 / (x : ℂ) - 1 / (n : ℂ))‖) :=
          mul_le_mul (hf n) (norm_add_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 / x + (x + h) / x ^ 2) := by gcongr
        _ = (2 * x + h) / x ^ 2 := by field_simp; ring
    _ = (S.card : ℝ) * ((2 * x + h) / x ^ 2) := by simp
    _ ≤ (h + 1) * ((2 * x + h) / x ^ 2) := by gcongr; exact card_filter_Icc_gt_le hx.le hh.le
    _ = (h + 1) * (2 * x + h) / x ^ 2 := by ring

/-! ### Part A.2: Kernel Bounds and Plancherel Variance Bound -/

private lemma shortIntervalKernel_eq_integral {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    shortIntervalKernel h t =
      ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (t : ℂ) * (h : ℂ) * (s : ℂ)) := by
  by_cases ht : t = 0
  · subst ht; simp [shortIntervalKernel_def]
  · rw [shortIntervalKernel_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ht)]
    set c : ℂ := Complex.I * (t : ℂ) * (h : ℂ)
    have hc : c ≠ 0 := by simp [c, Complex.I_ne_zero, ht, hh]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (c * (s : ℂ))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using
        ((Complex.hasDerivAt_exp (c * (s : ℂ))).comp s h1).div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; simp [sub_div]

/-- Continuity of `shortIntervalKernel h`. -/
theorem continuous_shortIntervalKernel {h : ℝ} (hh : h ≠
    0) : Continuous (shortIntervalKernel h) := by
  rw [show shortIntervalKernel h = fun t : ℝ ↦
      ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (t : ℂ) * (h : ℂ) * (s : ℂ)) from
    funext (shortIntervalKernel_eq_integral hh)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

/-- Continuity of `shortIntervalKernelDiff δ Δ`. -/
theorem continuous_shortIntervalKernelDiff {δ Δ : ℝ} (hδ : δ ≠ 0) (hΔ : Δ ≠ 0) :
    Continuous (shortIntervalKernelDiff δ Δ) :=
  (continuous_shortIntervalKernel hδ).sub (continuous_shortIntervalKernel hΔ)

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.exp (Complex.I * (u : ℂ)) * Complex.I) u := fun u ↦
    (Complex.hasDerivAt_exp _).comp u (by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hderiv u).hasDerivWithinAt)
    (fun u _ ↦ by rw [norm_mul, Complex.norm_I, mul_one, mul_comm, Complex.norm_exp_ofReal_mul_I])
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  rw [one_mul, Real.norm_eq_abs] at h; exact h

/-- Uniform unit bound `‖shortIntervalKernel h t‖ ≤ 1` for `h ≠ 0`. -/
theorem norm_shortIntervalKernel_le_one {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    ‖shortIntervalKernel h t‖ ≤ 1 := by
  rw [shortIntervalKernel_eq_integral hh t]
  calc ‖∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (t : ℂ) * (h : ℂ) * (s : ℂ))‖
      ≤ ∫ s in (0 : ℝ)..1, ‖Complex.exp (Complex.I * (t : ℂ) * (h : ℂ) * (s : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ _s in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_congr fun s _ ↦ by
        rw [show Complex.I * (t : ℂ) * (h : ℂ) * (s : ℂ) = ((t * h * s : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by simp

/-- Small-frequency bound `‖shortIntervalKernelDiff δ Δ t‖ ≤ Δ * |t|`. -/
theorem norm_shortIntervalKernelDiff_le_mul_abs {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (t : ℝ) :
    ‖shortIntervalKernelDiff δ Δ t‖ ≤ Δ * |t| := by
  have hΔ : 0 < Δ := lt_of_lt_of_le hδ hδΔ
  rw [shortIntervalKernelDiff_def, shortIntervalKernel_eq_integral hδ.ne' t,
    shortIntervalKernel_eq_integral hΔ.ne' t, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  calc ‖∫ s in (0 : ℝ)..1, _‖ ≤ ∫ s in (0 : ℝ)..1,
          ‖Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (s : ℂ)) -
            Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ) * (s : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (Δ - δ) * |t| * s :=
        intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ by
        rw [show Complex.I * (t : ℂ) * (δ : ℂ) * (s : ℂ) = Complex.I * ((t * δ * s : ℝ) : ℂ) by
              push_cast; ring,
          show Complex.I * (t : ℂ) * (Δ : ℂ) * (s : ℂ) = Complex.I * ((t * Δ * s : ℝ) : ℂ) by
              push_cast; ring]
        calc ‖_‖ ≤ |t * δ * s - t * Δ * s| := norm_exp_I_mul_sub_le _ _
          _ = (Δ - δ) * |t| * s := by
            rw [show t * δ * s - t * Δ * s = -((Δ - δ) * t * s) by ring, abs_neg, abs_mul,
              abs_mul, abs_of_nonneg (sub_nonneg.mpr hδΔ), abs_of_nonneg hs.1]
    _ = (Δ - δ) * |t| * (1 / 2) := by rw [intervalIntegral.integral_const_mul]; norm_num
    _ ≤ Δ * |t| := by nlinarith [abs_nonneg t]

/-- Uniform bound `‖shortIntervalKernelDiff δ Δ t‖ ≤ 2`. -/
theorem norm_shortIntervalKernelDiff_le_two {δ Δ : ℝ} (hδ : δ ≠ 0) (hΔ : Δ ≠ 0) (t : ℝ) :
    ‖shortIntervalKernelDiff δ Δ t‖ ≤ 2 := by
  rw [shortIntervalKernelDiff_def]
  linarith [norm_sub_le (shortIntervalKernel δ t) (shortIntervalKernel Δ t),
    norm_shortIntervalKernel_le_one hδ t, norm_shortIntervalKernel_le_one hΔ t]

/-- High-frequency decay bound `‖shortIntervalKernelDiff δ Δ t‖ ≤ 4 / (δ * |t|)`. -/
theorem norm_shortIntervalKernelDiff_le_div {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ ≤ Δ)
    {t : ℝ} (ht : t ≠ 0) : ‖shortIntervalKernelDiff δ Δ t‖ ≤ 4 / (δ * |t|) := by
  have hsingle : ∀ {h : ℝ}, 0 < h → ‖shortIntervalKernel h t‖ ≤ 2 / (h * |t|) := fun {h} hh ↦ by
    rw [shortIntervalKernel_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ht), norm_div]
    have hnum : ‖Complex.exp (Complex.I * (t : ℂ) * (h : ℂ)) - 1‖ ≤ 2 := by
      rw [show Complex.I * (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) * Complex.I by push_cast; ring]
      linarith [norm_sub_le (Complex.exp (((t * h : ℝ) : ℂ) * Complex.I)) 1,
        Complex.norm_exp_ofReal_mul_I (t * h), norm_one (α := ℂ)]
    have hden : ‖Complex.I * (t : ℂ) * (h : ℂ)‖ = h * |t| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hh.le, mul_comm]
    rw [hden]; exact div_le_div_of_nonneg_right hnum (mul_nonneg hh.le (abs_nonneg t))
  rw [shortIntervalKernelDiff_def]
  calc ‖shortIntervalKernel δ t - shortIntervalKernel Δ t‖
      ≤ ‖shortIntervalKernel δ t‖ + ‖shortIntervalKernel Δ t‖ := norm_sub_le _ _
    _ ≤ 2 / (δ * |t|) + 2 / (Δ * |t|) := add_le_add (hsingle hδ) (hsingle (lt_of_lt_of_le hδ hδΔ))
    _ ≤ 2 / (δ * |t|) + 2 / (δ * |t|) := by gcongr
    _ = 4 / (δ * |t|) := by ring

private lemma norm_shortIntervalKernelDiff_neg (δ Δ t : ℝ) :
    ‖shortIntervalKernelDiff δ Δ (-t)‖ = ‖shortIntervalKernelDiff δ Δ t‖ := by
  have hconj : ∀ h : ℝ, starRingEnd ℂ (shortIntervalKernel h (-t)) = shortIntervalKernel h t := by
    intro h; by_cases ht : t = 0
    · subst ht; simp
    · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
      simp only [shortIntervalKernel_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnt),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ht), map_div₀, map_sub, map_one,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg]
      have : (-Complex.I) * (-(t : ℂ)) * (h : ℂ) = Complex.I * (t : ℂ) * (h : ℂ) := by ring
      rw [this]
  rw [← Complex.norm_conj, shortIntervalKernelDiff_def, map_sub, hconj δ, hconj Δ,
    ← shortIntervalKernelDiff_def]

private lemma fourierIntegral_indicator_Ico (a : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    𝓕 (Set.indicator (Set.Ico (a - h) a) (fun _ : ℝ ↦ (1 : ℂ))) (t / (2 * Real.pi)) =
      (h : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (a : ℂ)) * shortIntervalKernel h t := by
  rw [Real.fourier_eq']
  have h2 : (∫ y : ℝ,
      Complex.exp (↑(-2 * Real.pi * inner ℝ y (t / (2 * Real.pi))) * Complex.I) •
        Set.indicator (Set.Ico (a - h) a) (fun _ : ℝ ↦ (1 : ℂ)) y) =
      ∫ y in Set.Ico (a - h) a, Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) := by
    rw [← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ico (a - h) a
    · simp only [Set.indicator_of_mem hy, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]
      congr 1
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [show -2 * Real.pi * (t / (2 * Real.pi) * y) = -(t * y) by field_simp]
      push_cast; ring
    · simp [Set.indicator_of_notMem hy]
  rw [h2, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  by_cases ht : t = 0
  · subst ht; simp [shortIntervalKernel_def]
  · rw [shortIntervalKernel_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ht)]
    set c : ℂ := -Complex.I * (t : ℂ)
    have hc : c ≠ 0 := by simp [c, Complex.I_ne_zero, ht]
    have hderiv : ∀ y ∈ Set.uIcc (a - h) a,
        HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
          (Complex.exp (c * (y : ℂ))) y := fun y _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using
        ((Complex.hasDerivAt_exp (c * (y : ℂ))).comp y hd1).div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) (a - h) a)]
    have hexp_split : Complex.exp (c * ((a - h : ℝ) : ℂ)) =
        Complex.exp (c * (a : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (h : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [c]; push_cast; ring
    rw [hexp_split]
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [c]; field_simp [Complex.I_ne_zero, htc, hhc]; ring

private def logWindowStepFn (f : ℕ → ℂ) (X δ Δ : ℝ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (f n / (n : ℂ)) *
    ((1 / (δ : ℂ)) * Set.indicator (Set.Ico (Real.log n - δ) (Real.log n)) (fun _ ↦ 1) y -
     (1 / (Δ : ℂ)) * Set.indicator (Set.Ico (Real.log n - Δ) (Real.log n)) (fun _ ↦ 1) y)

private lemma integrable_logWindowStepFn (f : ℕ → ℂ) (X δ Δ : ℝ) :
    Integrable (logWindowStepFn f X δ Δ) volume :=
  integrable_finsetSum _ fun _ _ ↦
    let hI := fun a b ↦ (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      (s := Set.Ico a b) measurableSet_Ico
    (((hI _ _).const_mul _).sub ((hI _ _).const_mul _)).const_mul _

private lemma memLp_two_logWindowStepFn (f : ℕ → ℂ) (X δ Δ : ℝ) :
    MemLp (logWindowStepFn f X δ Δ) 2 volume :=
  memLp_finsetSum _ fun _ _ ↦
    (((memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_Ico_lt_top.ne)).const_mul _).sub
      ((memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ)
        (Or.inr measure_Ico_lt_top.ne)).const_mul _)).const_mul _

private lemma logWindowStepFn_eq_shortIntervalDiff (f : ℕ → ℂ) {X δ Δ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hΔ : Real.exp Δ ≤ 2)
    {y : ℝ} (hy : y ∈ Set.Ioc (Real.log X) (Real.log (2 * X))) :
    logWindowStepFn f X δ Δ y =
      (1 / (δ : ℂ)) * shortIntervalLogSum f (Real.exp y) δ -
        (1 / (Δ : ℂ)) * shortIntervalLogSum f (Real.exp y) Δ := by
  have hx_lo : X < Real.exp y := by
    simpa [Real.exp_log (by linarith : 0 < X)] using Real.exp_lt_exp.mpr hy.1
  have hx_hi : Real.exp y ≤ 2 * X := by
    simpa [Real.exp_log (by linarith : 0 < 2 * X)] using Real.exp_le_exp.mpr hy.2
  have hsingle : ∀ {h : ℝ}, 0 < h → Real.exp h ≤ 2 →
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (f n / (n : ℂ)) *
        Set.indicator (Set.Ico (Real.log n - h) (Real.log n)) (fun _ ↦ (1 : ℂ)) y =
      shortIntervalLogSum f (Real.exp y) h := fun {h} _ hexp_h ↦ by
    rw [shortIntervalLogSum_def]
    set S₁ := (Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n : ℕ ↦ y ∈ Set.Ico (Real.log n -
      h) (Real.log n))
    have hsum1 : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (f n / (n : ℂ)) *
        Set.indicator (Set.Ico (Real.log n - h) (Real.log n)) (fun _ ↦ (1 : ℂ)) y =
        ∑ n ∈ S₁, f n / (n : ℂ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hmem <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem]
    rw [hsum1]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [S₁, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hn_lo, _⟩, hy_lo, hy_hi⟩
      have hX1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hgt : Real.exp y < (n : ℝ) := by
        simpa [Real.exp_log hn_pos] using Real.exp_lt_exp.mpr hy_hi
      have hle : (n : ℝ) ≤ Real.exp h * Real.exp y := by
        have := Real.exp_le_exp.mpr (show Real.log n ≤ h + y by linarith)
        rwa [Real.exp_log hn_pos, Real.exp_add] at this
      exact ⟨⟨by exact_mod_cast (show (1 : ℝ) < (n : ℝ) by linarith).le,
        (Nat.le_floor_iff (by positivity)).mpr hle⟩, hgt⟩
    · rintro ⟨⟨hn1, hn_hi⟩, hgt⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hle_exp : (n : ℝ) ≤ Real.exp h * Real.exp y :=
        le_trans (Nat.cast_le.mpr hn_hi) (Nat.floor_le (by positivity))
      have hy_hi : y < Real.log n := by
        rw [← Real.log_exp y]; exact Real.log_lt_log (Real.exp_pos y) hgt
      have hy_lo : Real.log n - h ≤ y := by
        have hlog := Real.log_le_log hn_pos hle_exp
        rw [Real.log_mul (Real.exp_pos h).ne' (Real.exp_pos y).ne', Real.log_exp,
          Real.log_exp] at hlog
        linarith
      exact ⟨⟨(Nat.floor_lt (by linarith)).mpr (lt_trans hx_lo hgt),
        (Nat.le_floor_iff (by linarith)).mpr (by nlinarith)⟩, hy_lo, hy_hi⟩
  rw [logWindowStepFn, ← hsingle hδ (le_trans (Real.exp_le_exp.mpr hδΔ) hΔ),
    ← hsingle (lt_of_lt_of_le hδ hδΔ) hΔ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fourierIntegral_logWindowStepFn (f : ℕ → ℂ) {X δ Δ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (t : ℝ) :
    𝓕 (logWindowStepFn f X δ Δ) (t / (2 * Real.pi)) =
      dyadicDirichletPoly f X t * shortIntervalKernelDiff δ Δ t := by
  have hΔ : 0 < Δ := lt_of_lt_of_le hδ hδΔ
  have hsmul : ∀ (c : ℂ) (g : ℝ → ℂ),
      𝓕 (fun y : ℝ ↦ c * g y) (t / (2 * Real.pi)) = c * 𝓕 g (t / (2 * Real.pi)) := fun c g ↦ by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [smul_eq_mul]; ring)
  have hsub : ∀ (g₁ g₂ : ℝ → ℂ), Integrable g₁ volume → Integrable g₂ volume →
      𝓕 (fun y : ℝ ↦ g₁ y - g₂ y) (t / (2 * Real.pi)) =
        𝓕 g₁ (t / (2 * Real.pi)) - 𝓕 g₂ (t / (2 * Real.pi)) := fun g₁ g₂ h1 h2 ↦ by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    simpa [smul_sub] using integral_sub
      ((Real.fourierIntegral_convergent_iff (w := t / (2 * Real.pi))).mpr h1)
      ((Real.fourierIntegral_convergent_iff (w := t / (2 * Real.pi))).mpr h2)
  have hind : ∀ {a b : ℝ}, Integrable
      (Set.indicator (Set.Ico a b) (fun _ : ℝ ↦ (1 : ℂ))) volume :=
    fun {_ _} ↦ (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico
  have hsum : 𝓕 (logWindowStepFn f X δ Δ) (t / (2 * Real.pi)) =
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, 𝓕 (fun y : ℝ ↦ (f n / (n : ℂ)) *
        ((1 / (δ : ℂ)) * Set.indicator (Set.Ico (Real.log n - δ) (Real.log n)) (fun _ ↦ 1) y -
         (1 / (Δ : ℂ)) * Set.indicator (Set.Ico (Real.log n - Δ) (Real.log n)) (fun _ ↦ 1) y))
        (t / (2 * Real.pi)) := by
    rw [Real.fourier_eq]; simp_rw [logWindowStepFn, Finset.smul_sum]; rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.fourier_eq]
    · intro _ _; exact (Real.fourierIntegral_convergent_iff (w := t / (2 * Real.pi))).mpr
        (((hind.const_mul _).sub (hind.const_mul _)).const_mul _)
  rw [hsum, dyadicDirichletPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hX1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [hsmul, hsub _ _ (hind.const_mul _) (hind.const_mul _), hsmul, hsmul,
    fourierIntegral_indicator_Ico (Real.log n) hδ t,
    fourierIntegral_indicator_Ico (Real.log n) hΔ t]
  have hcpow : (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
      (1 / (n : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      show Complex.log (n : ℂ) = (Real.log n : ℂ) from (Complex.ofReal_log hn_pos.le).symm,
      show (Real.log n : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        -(Real.log n : ℂ) + (-Complex.I * (t : ℂ) * (Real.log n : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos,
      Complex.ofReal_natCast, one_div]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [hcpow, shortIntervalKernelDiff_def]; field_simp [hδc, hΔc]

/-- **Plancherel inequality for logarithmic short-interval differences**
(Matomäki–Radziwiłł 2016, Lemma 14). -/
theorem shortIntervalVariance_le_integral_dyadicDirichletPoly
    (f : ℕ → ℂ) {X δ Δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hΔ : Real.exp Δ ≤ 2) :
    shortIntervalVariance f X δ Δ ≤ (1 / (2 * Real.pi)) *
      ∫ t : ℝ, ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2 := by
  set g := logWindowStepFn f X δ Δ
  have hg_int : Integrable g volume := integrable_logWindowStepFn f X δ Δ
  have hg_lp : MemLp g 2 volume := memLp_two_logWindowStepFn f X δ Δ
  have hL2 : ∀ h : ℝ → ℂ, MemLp h 2 volume →
      (∫ x : ℝ, ‖h x‖ ^ 2) = ((eLpNorm h 2 volume).toReal) ^ 2 := fun h hh ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable]
    have hrpow : (((∫⁻ x : ℝ, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))).toReal) ^ 2 =
        (∫⁻ x : ℝ, ‖h x‖ₑ ^ (2 : ℝ)).toReal := by
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, hrpow,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hh.aestronglyMeasurable.norm.pow 2)]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hnorm_sq_eq : (∫ y : ℝ, ‖g y‖ ^ 2) = ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 := by
    rw [hL2 g hg_lp, hL2 (𝓕 g) (hg_int.memLp_fourier_two hg_lp),
      hg_int.eLpNorm_fourier_two_eq hg_lp]
  have hvar_le_g : shortIntervalVariance f X δ Δ ≤ ∫ y : ℝ, ‖g y‖ ^ 2 := by
    rw [shortIntervalVariance_def]
    have himg : Real.exp '' Set.Ioc (Real.log X) (Real.log (2 * X)) = Set.Ioc X (2 * X) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioc]
      exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ hyx ▸
        ⟨by simpa [Real.exp_log (by linarith : 0 < X)] using Real.exp_lt_exp.mpr hy1,
         by simpa [Real.exp_log (by linarith : 0 < 2 * X)] using Real.exp_le_exp.mpr hy2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨Real.log x, ⟨Real.log_lt_log (by linarith) hx1,
          Real.log_le_log (by linarith) hx2⟩, Real.exp_log (by linarith)⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn,
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        rw [smul_eq_mul, abs_of_pos (Real.exp_pos y), mul_div_cancel₀ _ (Real.exp_pos y).ne',
          ← logWindowStepFn_eq_shortIntervalDiff f hX hδ hδΔ hΔ hy]]
    exact setIntegral_le_integral hg_lp.norm.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hfour_eq : (∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2) = (1 / (2 * Real.pi)) *
      ∫ t : ℝ, ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2 := by
    have hsub := Measure.integral_comp_div (fun ξ : ℝ ↦ ‖𝓕 g ξ‖ ^ 2) (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), smul_eq_mul] at hsub
    rw [show (∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2) = (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖𝓕 g (t / (2 * Real.pi))‖ ^ 2 by rw [hsub]; field_simp]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [show g = logWindowStepFn f X δ Δ from rfl,
      fourierIntegral_logWindowStepFn f hX hδ hδΔ t, norm_mul, mul_pow]
  linarith

/-! ### Part A.3: Mean-Value Bound & Frequency-Cutoff Parseval Bound -/

/-- Continuous mean-value theorem for any Dirichlet polynomial on `Icc 1 N` (`q = 1`). -/
theorem integral_dirichletPoly_Icc_norm_sq_le (N : ℕ) (a : ℕ → ℂ) {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) a t‖ ^ 2) ≤
      16 * ((B - A) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have h1 : ∀ t : ℝ, LargeSieve.dirichletCharPoly N a (1 : DirichletCharacter ℂ 1)
      ((0 : ℂ) + (t : ℂ) * Complex.I) = LargeSieve.dirichletPoly (Finset.Icc 1 N) a t := fun t ↦ by
    rw [LargeSieve.dirichletCharPoly_def,
      LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hunit : IsUnit (n : ZMod 1) := by rw [Subsingleton.elim (n : ZMod 1) 1]; exact isUnit_one
    rw [MulChar.one_apply hunit, mul_one, zero_add]; congr 2; ring
  have hmono : (∫ t in A..B, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) a t‖ ^ 2) ≤
      ∫ t in A..B, ∑ χ : DirichletCharacter ℂ 1,
        ‖LargeSieve.dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
    intervalIntegral.integral_mono_on hAB
      (((LargeSieve.continuous_dirichletPoly _ _).norm.pow 2).intervalIntegrable A B)
      ((continuous_finsetSum _ fun χ _ ↦
        (LargeSieve.continuous_dirichletCharPoly_vertical N a χ 0).norm.pow 2).intervalIntegrable
        A B) fun t _ ↦ by
      rw [← h1 t]
      exact Finset.single_le_sum (f := fun χ : DirichletCharacter ℂ 1 ↦
          ‖LargeSieve.dirichletCharPoly N a χ ((0 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : DirichletCharacter ℂ 1))
  have hmv := LargeSieve.integral_sum_dirichletCharPoly_norm_sq_le (q := 1) N a hAB
  simp only [Nat.cast_one, one_mul] at hmv; exact le_trans hmono hmv

/-- Mean-value bound for `dyadicDirichletPoly f X t` over any interval `[A, B]`. -/
theorem integral_dyadicDirichletPoly_norm_sq_le (f : ℕ → ℂ) {X A B : ℝ}
    (hX : 1 ≤ X) (hAB : A ≤ B) : (∫ t in A..B, ‖dyadicDirichletPoly f X t‖ ^ 2) ≤
      16 * ((B - A) + 4 * X) * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, ‖f n‖ ^ 2 / (n : ℝ) ^ 2 := by
  set N : ℕ := ⌊4 * X⌋₊; set a : ℕ → ℂ := fun n ↦ if ⌊X⌋₊ < n then f n / (n : ℂ) else 0
  have hX1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
  have hsub : Finset.Ioc ⌊X⌋₊ N = (Finset.Icc 1 N).filter (fun n : ℕ ↦ ⌊X⌋₊ < n) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega
  have hpoly : ∀ t : ℝ, dyadicDirichletPoly f X t =
      LargeSieve.dirichletPoly (Finset.Icc 1 N) a t := fun t ↦ by
    rw [dyadicDirichletPoly_def,
      LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1),
      hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    by_cases hgt : ⌊X⌋₊ < n
    · simp only [a, ite_eq_left_iff.mpr (fun h0 ↦ absurd hgt h0)]
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-Complex.I * (t : ℂ)) by ring,
        Complex.cpow_add _ _ hne, Complex.cpow_neg_one, div_eq_mul_inv]; ring
    · simp [a, hgt]
  have hsum_a : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 =
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ N, ‖f n‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; by_cases hgt : ⌊X⌋₊ < n <;> simp [a, hgt, div_pow]
  simp_rw [hpoly]
  have hmv := integral_dirichletPoly_Icc_norm_sq_le N a hAB; rw [hsum_a] at hmv
  have hN : (N : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  exact le_trans hmv (by gcongr)

/-- For `1`-bounded `f` and `1 ≤ X`, the $L^2$ mean value of `dyadicDirichletPoly f X t`
on `[A, B]` is at most `64 * (B - A) / X + 256`. -/
theorem integral_dyadicDirichletPoly_norm_sq_le_of_bounded {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X A B : ℝ} (hX : 1 ≤ X) (hAB : A ≤ B) :
    (∫ t in A..B, ‖dyadicDirichletPoly f X t‖ ^ 2) ≤ 64 * (B - A) / X + 256 := by
  have hsum : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, ‖f n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 4 / X := by
    calc ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, ‖f n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ _n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, (1 / X ^ 2) := Finset.sum_le_sum fun n hn ↦ by
          have hgt : X < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn).1
          exact div_le_div₀ zero_le_one (by nlinarith [hf n, norm_nonneg (f n)])
            (sq_pos_of_pos (by linarith)) (pow_le_pow_left₀ (by linarith) hgt.le 2)
      _ = ((Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).card : ℝ) * (1 / X ^ 2) := by simp
      _ ≤ (4 * X) * (1 / X ^ 2) := by
        gcongr
        calc ((Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).card : ℝ) = ((⌊4 * X⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) := by
              rw [Nat.card_Ioc]
          _ ≤ (⌊4 * X⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ ≤ 4 * X := Nat.floor_le (by linarith)
      _ = 4 / X := by field_simp
  calc (∫ t in A..B, ‖dyadicDirichletPoly f X t‖ ^ 2) ≤ 16 * ((B - A) + 4 * X) * (4 / X) :=
        le_trans (integral_dyadicDirichletPoly_norm_sq_le f hX hAB)
          (mul_le_mul_of_nonneg_left hsum (by linarith))
    _ = 64 * (B - A) / X + 256 := by field_simp; ring

private lemma continuous_dyadicDirichletPoly (f : ℕ → ℂ) (X : ℝ) :
    Continuous (dyadicDirichletPoly f X) := by
  change Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
    f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))
  refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
  by_cases hn : n = 0
  · subst hn
    rw [show (fun t : ℝ ↦ ((0 : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) = fun _ ↦ 0 from
      funext fun t ↦ by
        rw [Nat.cast_zero, Complex.zero_cpow]; intro h0; have :=
          congrArg Complex.re h0; simp at this]
    exact continuous_const
  · rw [show (fun t : ℝ ↦ (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.log (n : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ))) from
      funext fun t ↦ Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn) _]; fun_prop

private lemma norm_dyadicDirichletPoly_neg (f : ℕ → ℂ) {X : ℝ} (hX : 1 ≤ X) (t : ℝ) :
    ‖dyadicDirichletPoly f X (-t)‖ = ‖dyadicDirichletPoly (fun n ↦ starRingEnd ℂ (f n)) X t‖ := by
  rw [← Complex.norm_conj, dyadicDirichletPoly_def, dyadicDirichletPoly_def, map_sum]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hX1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [map_mul, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_conj,
    show Complex.log (n : ℂ) = (Real.log n : ℂ) from (Complex.ofReal_log hn_pos.le).symm]
  simp only [map_mul, map_sub, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]; congr 2; ring

private lemma integrable_dyadic_mul_kernelDiff (g₀ : ℕ → ℂ) {X δ Δ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) : Integrable (fun t : ℝ ↦
      ‖dyadicDirichletPoly g₀ X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) volume := by
  have hFg_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 (logWindowStepFn g₀ X δ Δ) ξ‖ ^ 2) volume :=
    ((integrable_logWindowStepFn g₀ X δ Δ).memLp_fourier_two
      (memLp_two_logWindowStepFn g₀ X δ Δ)).norm.integrable_sq
  refine (hFg_sq.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [fourierIntegral_logWindowStepFn g₀ hX hδ hδΔ t, norm_mul, mul_pow]

private lemma integral_dyadic_tail_pos_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X δ Δ K : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hK : 0 < K)
    (hh_int : Integrable (fun t : ℝ ↦
      ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) volume) :
    (∫ t in Set.Ioi (K / δ),
        ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) ≤
      2048 / (K * δ * X) + 8192 / K ^ 2 := by
  set h : ℝ → ℝ := fun t ↦ ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2
  set U : ℝ := K / δ
  have hU_pos : 0 < U := div_pos hK hδ
  set I : ℕ → Set ℝ := fun m ↦ Set.Ioc ((2 : ℝ) ^ m * U) ((2 : ℝ) ^ (m + 1) * U)
  have hI_meas : ∀ m, MeasurableSet (I m) := fun _ ↦ measurableSet_Ioc
  have hI_disj : Pairwise (Function.onFun Disjoint I) := fun m n hmn ↦ by
    change Disjoint (I m) (I n); rw [Set.disjoint_left]; intro t htm htn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      nlinarith [htm.2, htn.1]
    · have : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      nlinarith [htn.2, htm.1]
  have hI_union : Set.Ioi U = ⋃ m : ℕ, I m := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, I, Set.mem_Ioc]
    constructor
    · intro ht
      have hex : ∃ k : ℕ, t / U ≤ (2 : ℝ) ^ (k + 1) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (t / U)
        have h1 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
        exact ⟨m, by linarith⟩
      classical
      let m₀ := Nat.find hex
      refine ⟨m₀, ?_, (div_le_iff₀ hU_pos).mp (Nat.find_spec hex)⟩
      by_cases hm₀ : m₀ = 0
      · simp [hm₀, ht]
      · have hlt := Nat.find_min hex (Nat.pred_lt hm₀); push Not at hlt
        rw [show (Nat.find hex).pred + 1 = m₀ from Nat.succ_pred_eq_of_ne_zero hm₀] at hlt
        exact (lt_div_iff₀ hU_pos).mp hlt
    · rintro ⟨m, hlo, _⟩; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have hterm_le : ∀ m : ℕ, (∫ t in I m, h t) ≤
      (1024 / (K * δ * X)) * (1 / 2 : ℝ) ^ m + (4096 / K ^ 2) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    set a := (2 : ℝ) ^ m * U; set b := (2 : ℝ) ^ (m + 1) * U
    have hab : a ≤ b := by
      have : 0 < (2 : ℝ) ^ m * U := mul_pos (pow_pos (by norm_num) m) hU_pos
      dsimp [a, b]; rw [pow_succ]; linarith
    have hD_int : IntegrableOn (fun t ↦ ‖dyadicDirichletPoly f X t‖ ^ 2) (Set.Ioc a b) volume :=
      (((continuous_dyadicDirichletPoly f X).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle1 : (∫ t in I m, h t) ≤
        (16 / ((4 : ℝ) ^ m * K ^ 2)) * ∫ t in a..b, ‖dyadicDirichletPoly f X t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
      refine setIntegral_mono_on hh_int.integrableOn (hD_int.const_mul _) measurableSet_Ioc
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans (mul_pos (pow_pos (by norm_num) m) hU_pos) ht.1
      have h1 := norm_shortIntervalKernelDiff_le_div hδ hδΔ ht_pos.ne'
      rw [abs_of_pos ht_pos] at h1
      have hden : (2 : ℝ) ^ m * K ≤ δ * t := by
        have : δ * a = (2 : ℝ) ^ m * K := by dsimp [a, U]; field_simp
        nlinarith [ht.1]
      have h3 : ‖shortIntervalKernelDiff δ Δ t‖ ≤ 4 / ((2 : ℝ) ^ m * K) := le_trans h1
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos (by norm_num) m) hK) hden)
      have hK_sq : ‖shortIntervalKernelDiff δ Δ t‖ ^ 2 ≤ 16 / ((4 : ℝ) ^ m * K ^ 2) := by
        calc ‖shortIntervalKernelDiff δ Δ t‖ ^ 2 ≤ (4 / ((2 : ℝ) ^ m * K)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h3 2
          _ = 16 / ((4 : ℝ) ^ m * K ^ 2) := by
            rw [div_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      dsimp [h]; rw [mul_comm (16 / ((4 : ℝ) ^ m * K ^ 2))]
      exact mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
    have hmv := integral_dyadicDirichletPoly_norm_sq_le_of_bounded hf hX hab
    rw [show b - a = (2 : ℝ) ^ m * (K / δ) by dsimp [a, b, U]; rw [pow_succ]; ring] at hmv
    calc (∫ t in I m, h t)
        ≤ (16 / ((4 : ℝ) ^ m * K ^ 2)) * (64 * ((2 : ℝ) ^ m * (K / δ)) / X + 256) :=
          le_trans hle1 (mul_le_mul_of_nonneg_left hmv (by positivity))
      _ = (1024 / (K * δ * X)) * (1 / 2 : ℝ) ^ m + (4096 / K ^ 2) * (1 / 4 : ℝ) ^ m := by
        have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        rw [one_div, inv_pow, one_div, inv_pow, h4m]
        field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0), hK.ne', hδ.ne',
          (show X ≠ 0 by linarith)]; ring
  rw [hI_union, integral_iUnion hI_meas hI_disj hh_int.integrableOn]
  have hs1 : Summable (fun m : ℕ ↦ (1024 / (K * δ * X)) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs2 : Summable (fun m : ℕ ↦ (4096 / K ^ 2) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_h : Summable (fun m : ℕ ↦ ∫ t in I m, h t) :=
    Summable.of_nonneg_of_le (fun m ↦ setIntegral_nonneg (hI_meas m) fun _ _ ↦ by positivity)
      hterm_le (hs1.add hs2)
  calc ∑' m : ℕ, ∫ t in I m, h t
      ≤ ∑' m : ℕ, ((1024 / (K * δ * X)) * (1 / 2 : ℝ) ^ m + (4096 / K ^ 2) * (1 / 4 : ℝ) ^ m) :=
        hsum_h.tsum_le_tsum hterm_le (hs1.add hs2)
    _ = (1024 / (K * δ * X)) * 2 + (4096 / K ^ 2) * (4 / 3) := by
      rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ ≤ 2048 / (K * δ * X) + 8192 / K ^ 2 := by
      have : (1024 / (K * δ * X)) * 2 = 2048 / (K * δ * X) := by ring
      have : 8192 / K ^ 2 = (4096 / K ^ 2) * 2 := by ring
      have : 0 ≤ 4096 / K ^ 2 := by positivity
      linarith

private lemma integral_Iio_neg_eq_Ioi (h : ℝ → ℝ) (u : ℝ) :
    (∫ t in Set.Iio (-u), h t) = ∫ t in Set.Ioi u, h (-t) := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  have hneg := Measure.integral_comp_mul_left (fun x ↦ Set.indicator (Set.Iio (-u)) h x) (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
  rw [← hneg]; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  by_cases ht : u < t
  · rw [Set.indicator_of_mem (show -t ∈ Set.Iio (-u) by simp only [Set.mem_Iio]; linarith),
      Set.indicator_of_mem (show t ∈ Set.Ioi u from ht)]
  · rw [Set.indicator_of_notMem (show -t ∉ Set.Iio (-u) by simp only [Set.mem_Iio]; linarith),
      Set.indicator_of_notMem (show t ∉ Set.Ioi u from ht)]

private lemma integral_dyadic_tail_neg_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X δ Δ K : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hK : 0 < K) :
    (∫ t in Set.Iio (-(K / δ)),
        ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) ≤
      2048 / (K * δ * X) + 8192 / K ^ 2 := by
  rw [integral_Iio_neg_eq_Ioi, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [norm_dyadicDirichletPoly_neg f hX t, norm_shortIntervalKernelDiff_neg]]
  exact integral_dyadic_tail_pos_le (fun n ↦ by simpa using hf n) hX hδ hδΔ hK
    (integrable_dyadic_mul_kernelDiff _ hX hδ hδΔ)

private lemma integral_dyadic_low_le {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X δ Δ T₀ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hT₀ : 0 < T₀)
    (hh_int : Integrable (fun t : ℝ ↦
      ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) volume) :
    (∫ t in {t : ℝ | |t| ≤ T₀},
        ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) ≤
      256 * ((Δ * T₀) ^ 2 * (1 + T₀ / X)) := by
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le hδ hδΔ
  rw [show ({t : ℝ | |t| ≤ T₀} : Set ℝ) = Set.Icc (-T₀) T₀ by ext t; simp [abs_le]]
  have hD_int : IntegrableOn (fun t ↦ ‖dyadicDirichletPoly f X t‖ ^ 2) (Set.Icc (-T₀) T₀) volume :=
    ((continuous_dyadicDirichletPoly f X).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc
  have hle1 : (∫ t in Set.Icc (-T₀) T₀,
        ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2) ≤
      (Δ * T₀) ^ 2 * ∫ t in (-T₀)..T₀, ‖dyadicDirichletPoly f X t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul]
    refine setIntegral_mono_on hh_int.integrableOn (hD_int.const_mul _) measurableSet_Icc
      fun t ht ↦ ?_
    have hK_sq : ‖shortIntervalKernelDiff δ Δ t‖ ^ 2 ≤ (Δ * T₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_shortIntervalKernelDiff_le_mul_abs hδ hδΔ t)
        (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hΔ_pos.le)) 2
    rw [mul_comm ((Δ * T₀) ^ 2)]; exact mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
  have hmv := integral_dyadicDirichletPoly_norm_sq_le_of_bounded hf hX (by linarith : -T₀ ≤ T₀)
  rw [show T₀ - -T₀ = 2 * T₀ by ring] at hmv
  have h1 := le_trans hle1 (mul_le_mul_of_nonneg_left hmv (sq_nonneg _))
  have h2 : 64 * (2 * T₀) / X + 256 ≤ 256 * (1 + T₀ / X) := by
    have : 0 ≤ T₀ / X := div_nonneg hT₀.le (by linarith)
    have : 64 * (2 * T₀) / X = 128 * (T₀ / X) := by ring
    linarith
  nlinarith [sq_nonneg (Δ * T₀)]

/-- Explicit-constant **Matomäki–Radziwiłł frequency-cutoff Parseval bound**
(Matomäki–Radziwiłł 2016, Lemma 14). -/
theorem shortIntervalVariance_le_cutoff {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X δ Δ T₀ K : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hΔ : Δ ≤ 1 / 2)
    (hT₀ : 0 < T₀) (hK : 0 < K) :
    shortIntervalVariance f X δ Δ ≤
      16384 * ((Δ * T₀) ^ 2 * (1 + T₀ / X) +
        (∫ t in {t : ℝ | T₀ < |t| ∧ |t| ≤ K / δ}, ‖dyadicDirichletPoly f X t‖ ^ 2) +
        1 / (K * δ * X) + 1 / K ^ 2) := by
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le hδ hδΔ
  have hexp_Δ : Real.exp Δ ≤ 2 := by
    have h1 := Real.exp_le_exp.mpr hΔ
    have h2 : (Real.exp (1 / 2)) ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have hpl := shortIntervalVariance_le_integral_dyadicDirichletPoly f hX hδ hδΔ hexp_Δ
  set h : ℝ → ℝ := fun t ↦ ‖dyadicDirichletPoly f X t‖ ^ 2 * ‖shortIntervalKernelDiff δ Δ t‖ ^ 2
  have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh_int : Integrable h volume := integrable_dyadic_mul_kernelDiff f hX hδ hδΔ
  set S₁ : Set ℝ := {t : ℝ | |t| ≤ T₀}; set S₂ : Set ℝ := {t : ℝ | T₀ < |t| ∧ |t| ≤ K / δ}
  set S₃' : Set ℝ := {t : ℝ | T₀ < |t| ∧ K / δ < |t|}; set S₃ : Set ℝ := {t : ℝ | K / δ < |t|}
  have hS₂_m : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hS₃'_m : MeasurableSet S₃' :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hsplit : (∫ t : ℝ, h t) ≤ (∫ t in S₁, h t) + (∫ t in S₂, h t) + (∫ t in S₃, h t) := by
    have huniv : (Set.univ : Set ℝ) = S₁ ∪ (S₂ ∪ S₃') := by
      ext t; simp only [Set.mem_univ, Set.mem_union, S₁, S₂, S₃', Set.mem_ofPred_eq, true_iff]
      by_cases h1 : |t| ≤ T₀
      · exact Or.inl h1
      · push Not at h1; by_cases h2 : |t| ≤ K / δ
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · push Not at h2; exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hd1 : Disjoint S₁ (S₂ ∪ S₃') := Set.disjoint_left.mpr fun _ h1 h2 ↦
      h2.elim (fun h2 ↦ not_lt_of_ge h1 h2.1) (fun h2 ↦ not_lt_of_ge h1 h2.1)
    have hd2 : Disjoint S₂ S₃' := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
    have heq : (∫ t : ℝ, h t) = (∫ t in S₁, h t) + (∫ t in S₂, h t) + (∫ t in S₃', h t) := by
      rw [← setIntegral_univ, huniv,
        setIntegral_union hd1 (hS₂_m.union hS₃'_m) hh_int.integrableOn hh_int.integrableOn,
        setIntegral_union hd2 hS₃'_m hh_int.integrableOn hh_int.integrableOn, add_assoc]
    have hsub3 : (∫ t in S₃', h t) ≤ ∫ t in S₃, h t :=
      setIntegral_mono_set hh_int.integrableOn (Filter.Eventually.of_forall hh_nn)
        (Filter.Eventually.of_forall fun _ ht ↦ ht.2)
    linarith
  have hS₁_le := integral_dyadic_low_le hf hX hδ hδΔ hT₀ hh_int
  have hS₂_le : (∫ t in S₂, h t) ≤ 4 * ∫ t in S₂, ‖dyadicDirichletPoly f X t‖ ^ 2 := by
    have hD_int : IntegrableOn (fun t ↦ ‖dyadicDirichletPoly f X t‖ ^ 2) S₂ volume :=
      (((continuous_dyadicDirichletPoly f X).norm.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set fun _ ht ↦ abs_le.mp ht.2
    rw [← integral_const_mul]
    refine setIntegral_mono_on hh_int.integrableOn (hD_int.const_mul 4) hS₂_m fun t _ ↦ ?_
    have hK_sq : ‖shortIntervalKernelDiff δ Δ t‖ ^ 2 ≤ 4 := by
      nlinarith [norm_shortIntervalKernelDiff_le_two hδ.ne' hΔ_pos.ne' t,
        norm_nonneg (shortIntervalKernelDiff δ Δ t)]
    dsimp [h]; rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
  have hS₃_le : (∫ t in S₃, h t) ≤ 4096 / (K * δ * X) + 16384 / K ^ 2 := by
    have hS₃_eq : S₃ = Set.Iio (-(K / δ)) ∪ Set.Ioi (K / δ) := by
      ext t; simp only [S₃, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
      exact ⟨fun h1 ↦ h1.elim Or.inr (fun h1 ↦ Or.inl (by linarith)),
        fun h1 ↦ h1.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl⟩
    have hdisj : Disjoint (Set.Iio (-(K / δ))) (Set.Ioi (K / δ)) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by
        have : 0 < K / δ := div_pos hK hδ; linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    rw [hS₃_eq, setIntegral_union hdisj measurableSet_Ioi hh_int.integrableOn hh_int.integrableOn]
    calc (∫ t in Set.Iio (-(K / δ)), h t) + (∫ t in Set.Ioi (K / δ), h t)
        ≤ (2048 / (K * δ * X) + 8192 / K ^ 2) + (2048 / (K * δ * X) + 8192 / K ^ 2) :=
          add_le_add (integral_dyadic_tail_neg_le hf hX hδ hδΔ hK)
            (integral_dyadic_tail_pos_le hf hX hδ hδΔ hK hh_int)
      _ = 4096 / (K * δ * X) + 16384 / K ^ 2 := by ring
  have hpi_le : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hS₂_nn : 0 ≤ ∫ t in S₂, ‖dyadicDirichletPoly f X t‖ ^ 2 :=
    setIntegral_nonneg hS₂_m fun _ _ ↦ sq_nonneg _
  calc shortIntervalVariance f X δ Δ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, h t := hpl
    _ ≤ 1 * ∫ t : ℝ, h t := mul_le_mul_of_nonneg_right hpi_le (integral_nonneg hh_nn)
    _ ≤ 256 * ((Δ * T₀) ^ 2 * (1 + T₀ / X)) + 4 * (∫ t in S₂, ‖dyadicDirichletPoly f X t‖ ^ 2) +
        (4096 / (K * δ * X) + 16384 / K ^ 2) := by linarith
    _ ≤ 16384 * ((Δ * T₀) ^ 2 * (1 + T₀ / X) + (∫ t in S₂, ‖dyadicDirichletPoly f X t‖ ^ 2) +
        1 / (K * δ * X) + 1 / K ^ 2) := by
      have : 0 ≤ (Δ * T₀) ^ 2 * (1 + T₀ / X) := by positivity
      have : 0 ≤ 1 / (K * δ * X) := by positivity
      have : 0 ≤ 1 / K ^ 2 := by positivity
      have : 4096 / (K * δ * X) = 4096 * (1 / (K * δ * X)) := by ring
      have : 16384 / K ^ 2 = 16384 * (1 / K ^ 2) := by ring
      linarith

/-- Existential form of the **Matomäki–Radziwiłł frequency-cutoff Parseval bound**
with an explicit absolute constant `C > 0`. -/
theorem exists_shortIntervalVariance_le_cutoff :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ → ℂ), (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ {X δ Δ T₀ K : ℝ}, 4 ≤ X → 0 < δ → δ ≤ Δ → Δ ≤ 1 / 2 → 0 < T₀ → 1 ≤ K →
        shortIntervalVariance f X δ Δ ≤
          C * ((Δ * T₀) ^ 2 * (1 + T₀ / X) +
            (∫ t in {t : ℝ | T₀ < |t| ∧ |t| ≤ K / δ}, ‖dyadicDirichletPoly f X t‖ ^ 2) +
            1 / (K * δ * X) + 1 / K ^ 2) :=
  ⟨16384, by norm_num, fun _ hf _ _ _ _ _ hX hδ hδΔ hΔ hT₀ hK ↦
    shortIntervalVariance_le_cutoff hf (by linarith) hδ hδΔ hΔ hT₀ (by linarith)⟩

/-! ### Part A.4: Almost-All Short-Interval Markov / Chebyshev Measure Bound -/

private lemma measurable_shortIntervalLogSum_on_Ioc (f : ℕ → ℂ) {X : ℝ} (hX : 0 < X) (δ : ℝ) :
    Measurable (fun x : ℝ ↦
      Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ shortIntervalLogSum f y δ) x) := by
  set M : ℕ := ⌊Real.exp δ * (2 * X)⌋₊
  have heq : (fun x : ℝ ↦ Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ shortIntervalLogSum f y δ) x) =
      fun x ↦ Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ ∑ n ∈ Finset.Icc 1 M,
        Set.indicator (Set.Ico ((n : ℝ) / Real.exp δ) (n : ℝ)) (fun _ ↦ f n / (n : ℂ)) y) x := by
    funext x; by_cases hx : x ∈ Set.Ioc X (2 * X)
    · simp only [Set.indicator_of_mem hx, shortIntervalLogSum_def]
      have hx_pos : 0 < x := lt_trans hX hx.1
      have hM_ge : ⌊Real.exp δ * x⌋₊ ≤ M :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos δ).le)
      have hsum : ∑ n ∈ Finset.Icc 1 M,
            Set.indicator (Set.Ico ((n : ℝ) / Real.exp δ) (n : ℝ)) (fun _ ↦ f n / (n : ℂ)) x =
          ∑ n ∈ (Finset.Icc 1 M).filter
            (fun n : ℕ ↦ x ∈ Set.Ico ((n : ℝ) / Real.exp δ) (n : ℝ)), f n / (n : ℂ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hmem <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem]
      rw [hsum]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨⟨hn1, hn2⟩, hxgt⟩ ↦ ⟨⟨hn1, le_trans hn2 hM_ge⟩,
          (div_le_iff₀ (Real.exp_pos δ)).mpr (by
            linarith [le_trans (Nat.cast_le.mpr hn2) (Nat.floor_le (by positivity))]), hxgt⟩,
        fun ⟨⟨hn1, _⟩, hdiv, hxgt⟩ ↦ ⟨⟨hn1, (Nat.le_floor_iff (by positivity)).mpr
          (by linarith [(div_le_iff₀ (Real.exp_pos δ)).mp hdiv])⟩, hxgt⟩⟩
    · simp [Set.indicator_of_notMem hx]
  rw [heq]
  exact (Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico).indicator
    measurableSet_Ioc

private lemma integrableOn_shortIntervalVariance_integrand (f : ℕ → ℂ) {X : ℝ} (hX : 0 < X)
    (δ Δ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ‖(1 / (δ : ℂ)) * shortIntervalLogSum f x δ -
        (1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ‖ ^ 2 / x) (Set.Ioc X (2 * X)) volume := by
  set g₁ := fun x ↦ Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ shortIntervalLogSum f y δ) x
  set g₂ := fun x ↦ Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ shortIntervalLogSum f y Δ) x
  have hmeas : Measurable (fun x : ℝ ↦ ‖(1 / (δ : ℂ)) * g₁ x - (1 / (Δ : ℂ)) * g₂ x‖ ^ 2 / x) :=
    (((measurable_const.mul (measurable_shortIntervalLogSum_on_Ioc f hX δ)).sub
      (measurable_const.mul (measurable_shortIntervalLogSum_on_Ioc f hX Δ))).norm.pow_const 2).div
      measurable_id
  set B₁ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * (2 * X)⌋₊, ‖f n / (n : ℂ)‖
  set B₂ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp Δ * (2 * X)⌋₊, ‖f n / (n : ℂ)‖
  refine Integrable.mono' (integrableOn_const
      (C := (‖(1 : ℂ) / (δ : ℂ)‖ * B₁ + ‖(1 : ℂ) / (Δ : ℂ)‖ * B₂) ^ 2 / X)
      (hs := measure_Ioc_lt_top.ne))
    (hmeas.aestronglyMeasurable.restrict.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [g₁, g₂, Set.indicator_of_mem hx])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hnorm_sum : ∀ {h : ℝ}, ‖shortIntervalLogSum f x h‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp h * (2 * X)⌋₊, ‖f n / (n : ℂ)‖ := fun {h} ↦ by
    rw [shortIntervalLogSum_def]
    refine le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun _ _ _ ↦ norm_nonneg _))
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1.1, le_trans hn.1.2
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos h).le))⟩
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (lt_trans hX hx.1).le)]
  have hsub_le : ‖(1 / (δ : ℂ)) * shortIntervalLogSum f x δ -
      (1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ‖ ≤
      ‖(1 : ℂ) / (δ : ℂ)‖ * B₁ + ‖(1 : ℂ) / (Δ : ℂ)‖ * B₂ := by
    have h1 := norm_sub_le ((1 / (δ : ℂ)) * shortIntervalLogSum f x δ)
      ((1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ)
    rw [norm_mul, norm_mul] at h1
    exact le_trans h1 (add_le_add (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _)))
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hsub_le 2) hX hx.1.le

/-- **Almost-all short-interval Markov / Chebyshev bound**. -/
theorem measureReal_shortInterval_exceptional_le (f : ℕ → ℂ) {X δ Δ ε : ℝ}
    (hX : 0 < X) (hε : 0 < ε) :
    volume.real {x ∈ Set.Ioc X (2 * X) |
        ε ≤ ‖(1 / (δ : ℂ)) * shortIntervalLogSum f x δ -
          (1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ‖} ≤
      (2 * X / ε ^ 2) * shortIntervalVariance f X δ Δ := by
  set E : Set ℝ := {x ∈ Set.Ioc X (2 * X) |
      ε ≤ ‖(1 / (δ : ℂ)) * shortIntervalLogSum f x δ - (1 / (Δ : ℂ)) * shortIntervalLogSum f x Δ‖}
  have hE_sub : E ⊆ Set.Ioc X (2 * X) := fun _ hx ↦ hx.1
  have hE_meas : MeasurableSet E := by
    rw [show E = Set.Ioc X (2 * X) ∩ {x : ℝ | ε ≤ ‖(1 / (δ : ℂ)) *
        Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ shortIntervalLogSum f y δ) x - (1 / (Δ : ℂ)) *
        Set.indicator (Set.Ioc X (2 * X)) (fun y ↦ shortIntervalLogSum f y Δ) x‖} by
      ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [Set.indicator_of_mem hx] using h⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [Set.indicator_of_mem hx] using h⟩⟩]
    exact measurableSet_Ioc.inter (measurableSet_le measurable_const
      ((measurable_const.mul (measurable_shortIntervalLogSum_on_Ioc f hX δ)).sub
        (measurable_const.mul (measurable_shortIntervalLogSum_on_Ioc f hX Δ))).norm)
  have hint := integrableOn_shortIntervalVariance_integrand f hX δ Δ
  have hle : (ε ^ 2 / (2 * X)) * volume.real E ≤ shortIntervalVariance f X δ Δ := by
    rw [show (ε ^ 2 / (2 * X)) * volume.real E = ∫ _x in E, (ε ^ 2 / (2 * X)) by
      rw [setIntegral_const, smul_eq_mul, mul_comm], shortIntervalVariance_def]
    refine le_trans (setIntegral_mono_on
      (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono hE_sub)))
      (hint.mono_set hE_sub) hE_meas fun _ hx ↦ div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ hε.le hx.2 2) (lt_trans hX hx.1.1) hx.1.2)
      (setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hE_sub))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (sq_nonneg _) (lt_trans hX hx.1).le
  calc volume.real E = (2 * X / ε ^ 2) * ((ε ^ 2 / (2 * X)) * volume.real E) := by field_simp
    _ ≤ (2 * X / ε ^ 2) * shortIntervalVariance f X δ Δ := by gcongr

/-! ### Concrete Non-Vacuity & Sharpness Witnesses -/

/-- Explicit calculation on `f ≡ 1`: on `(1, 2]` only `n = 2` contributes, giving `1 / 2`. -/
theorem shortIntervalLogSum_one_one_log_two :
    shortIntervalLogSum (fun _ ↦ 1) 1 (Real.log 2) = 1 / 2 := by
  rw [shortIntervalLogSum_def, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_one,
    show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
  have hfilt : (Finset.Icc 1 2).filter (fun n : ℕ ↦ (1 : ℝ) < (n : ℝ)) = {2} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, h2⟩, hgt⟩ ↦ by have : 1 < n := Nat.one_lt_cast.mp hgt; omega,
      fun h ↦ by subst h; norm_num⟩
  rw [hfilt, Finset.sum_singleton]; norm_num

/-- Positive non-vacuity witness for `shortIntervalVariance` on `f ≡ 1`,
contrasting with `shortIntervalVariance_zero_fun`. -/
theorem shortIntervalVariance_one_pos_witness :
    0 < shortIntervalVariance (fun _ ↦ 1) 1 (Real.log (3 / 2)) (Real.log 2) := by
  set δ : ℝ := Real.log (3 / 2); set Δ : ℝ := Real.log 2
  have hΔ_pos : 0 < Δ := Real.log_pos (by norm_num)
  have hsub : Set.Ioo (1 : ℝ) (4 / 3) ⊆ Set.Ioc (1 : ℝ) (2 * 1) :=
    fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hint := integrableOn_shortIntervalVariance_integrand (fun _ ↦ 1)
    (by norm_num : (0 : ℝ) < 1) δ Δ
  have hlow : ∀ x ∈ Set.Ioo (1 : ℝ) (4 / 3), (1 / (2 * Δ)) ^ 2 / 2 ≤
      ‖(1 / (δ : ℂ)) * shortIntervalLogSum (fun _ ↦ 1) x δ -
        (1 / (Δ : ℂ)) * shortIntervalLogSum (fun _ ↦ 1) x Δ‖ ^ 2 / x := fun x hx ↦ by
    have hSδ : shortIntervalLogSum (fun _ ↦ 1) x δ = 0 := by
      rw [shortIntervalLogSum_def, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2),
        Finset.filter_eq_empty_iff.mpr fun n hn hgt ↦ by
          have h1 : (n : ℝ) ≤ 3 / 2 * x :=
            le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith [hx.1]))
          have hn1 : 1 < n := Nat.one_lt_cast.mp (lt_trans hx.1 hgt)
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          linarith [hx.2], Finset.sum_empty]
    have hSΔ : shortIntervalLogSum (fun _ ↦ 1) x Δ = 1 / 2 := by
      rw [shortIntervalLogSum_def, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hfilt : (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) = {2} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        refine ⟨fun ⟨⟨_, h2⟩, hgt⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨by norm_num,
          (Nat.le_floor_iff (by linarith [hx.1])).mpr (by push_cast; linarith [hx.1])⟩,
          by push_cast; linarith [hx.2]⟩⟩
        have hle : (n : ℝ) ≤ 2 * x :=
          le_trans (Nat.cast_le.mpr h2) (Nat.floor_le (by linarith [hx.1]))
        have h1 : 1 < n := Nat.one_lt_cast.mp (lt_trans hx.1 hgt)
        have h3 : n < 3 := by exact_mod_cast (show (n : ℝ) < 3 by linarith [hx.2])
        omega
      rw [hfilt, Finset.sum_singleton]; norm_num
    rw [hSδ, hSΔ, mul_zero, zero_sub, norm_neg, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hΔ_pos.le, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num,
      show 1 / Δ * (1 / 2) = 1 / (2 * Δ) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [hx.1]) (by linarith [hx.2])
  rw [shortIntervalVariance_def]
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (hint.mono_set hsub) measurableSet_Ioo hlow
  have h2 := setIntegral_mono_set hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (sq_nonneg _) (by linarith [hx.1])) (Filter.Eventually.of_forall hsub)
  have hconst_pos : 0 < ∫ _x in Set.Ioo (1 : ℝ) (4 / 3), ((1 / (2 * Δ)) ^ 2 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]
    have : 0 < (1 / (2 * Δ)) ^ 2 / 2 := by positivity
    linarith
  exact lt_of_lt_of_le hconst_pos (le_trans h1 h2)

/-- Concrete witness for `measureReal_shortInterval_exceptional_le` on `f ≡ 0`. -/
theorem measureReal_shortInterval_exceptional_zero_witness {X δ Δ ε : ℝ}
    (hX : 0 < X) (hε : 0 < ε) :
    volume.real {x ∈ Set.Ioc X (2 * X) |
        ε ≤ ‖(1 / (δ : ℂ)) * shortIntervalLogSum (fun _ ↦ 0) x δ -
          (1 / (Δ : ℂ)) * shortIntervalLogSum (fun _ ↦ 0) x Δ‖} = 0 := by
  have h := measureReal_shortInterval_exceptional_le (fun _ ↦ 0) (X := X) (δ := δ) (Δ := Δ) hX hε
  rw [shortIntervalVariance_zero_fun, mul_zero] at h
  exact le_antisymm h ENNReal.toReal_nonneg

end Pretentious
