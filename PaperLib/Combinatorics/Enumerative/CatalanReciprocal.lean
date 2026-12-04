/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Reciprocal Catalan Generating Series, Differential Equation, and Exact Evaluations

This module develops the analytic and enumerative theory of the reciprocal Catalan generating series
$$f(x) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{C_{n+1}}, \qquad C_n = \frac{1}{n + 1}\binom{2n}{n},$$
on its open interval of convergence $(-4, 4)$, solves its inhomogeneous first-order linear
differential equation in closed form on $(0, 4)$, and deduces Lehmer's exact formulas for the sums
of reciprocals of the Catalan numbers. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Real.catalanRecipSeries`: the reciprocal Catalan generating series
  $f(x) = \sum_{n=0}^{\infty} C_{n+1}^{-1} x^{n+1}$.

## Main results

* `PaperLib.Real.catalanRecipSeries_def`, `PaperLib.Real.catalanRecipSeries_apply`,
  `PaperLib.Real.catalanRecipSeries_zero`, `PaperLib.Real.catalanRecipSeries_eq_mul_tsum`:
  evaluation lemmas, vanishing at $0$, and factorization
  $f(x) = x \sum_{n \ge 0} C_{n+1}^{-1} x^n$.
* `PaperLib.Real.four_pow_le_mul_catalan`, `PaperLib.Real.inv_catalan_le_mul_four_pow_inv`,
  `PaperLib.Real.summable_inv_catalan_succ_mul_pow`, `PaperLib.Real.summable_catalanRecip_mul_pow`,
  `PaperLib.Real.summable_inv_catalan_succ`, `PaperLib.Real.summable_inv_catalan`,
  `PaperLib.Real.summable_inv_catalan_add_two`: elementary polynomial-exponential lower bound
  $4^n \le (n + 1)(2n + 1) C_n$ and summability on $(-4, 4)$ and at $x = 1$.
* `PaperLib.Real.hasFPowerSeriesOnBall_catalanRecipSeries`,
  `PaperLib.Real.analyticOnNhd_catalanRecipSeries`,
  `PaperLib.Real.summable_deriv_catalanRecipSeries`,
  `PaperLib.Real.hasDerivAt_catalanRecipSeries`, `PaperLib.Real.deriv_catalanRecipSeries`,
  `PaperLib.Real.catalanRecipSeries_ode`: formal-power-series analyticity on $(-4, 4)$,
  term-by-term derivative, and the differential equation $(x^2 - 4x) f'(x) + (2x + 2) f(x) = -2x$.
* `PaperLib.Real.catalanRecipSeries_eq_of_mem_Ioo`: closed-form trigonometric representation
  $$f(x) = \frac{(x - 10)(x - 4)x + 24\sqrt{4x - x^2}\,\arcsin(\sqrt{x}/2)}{(4 - x)^3}$$
  for $x \in (0, 4)$, proved via the integrating factor $x^{-1/2}(4 - x)^{5/2}$.
* `PaperLib.Real.catalanRecipSeries_one`, `PaperLib.Real.tsum_inv_catalan_succ`,
  `PaperLib.Real.tsum_inv_catalan`, `PaperLib.Real.tsum_inv_catalan_add_two`,
  `PaperLib.Real.catalanRecipSeries_two`, `PaperLib.Real.catalanRecipSeries_three`: exact
  evaluations at $x = 1, 2, 3$ and reciprocal Catalan sums.

## References

* D. H. Lehmer, *Interesting Series Involving the Central Binomial Coefficient*, Amer. Math.
  Monthly **92** (1985), no. 7, 449–457, `doi:10.1080/00029890.1985.11971651`.
* A. Sofo, *Harmonic numbers and double binomial coefficients*, Integral Transforms Spec. Funct.
  **20** (2009), no. 11, 847–857, `doi:10.1080/10652460902917844`.
* T. Koshy, *Catalan Numbers with Applications*, Oxford University Press, 2008,
  `doi:10.1093/acprof:oso/9780195334548.001.0001`.
* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781139871495`.

## Tags

Catalan numbers, generating series, reciprocal sum, differential equation, Lehmer
-/

public section

open Filter Finset Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Real

/-! ### Definition and basic properties -/

/-- The reciprocal Catalan generating series
$f(x) = \sum_{n=0}^{\infty} C_{n+1}^{-1} x^{n+1}$. -/
@[expose] noncomputable def catalanRecipSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, (catalan (n + 1) : ℝ)⁻¹ * x ^ (n + 1)

/-- Function-level unfolding of `PaperLib.Real.catalanRecipSeries`. -/
theorem catalanRecipSeries_def :
    catalanRecipSeries = fun x : ℝ ↦ ∑' n : ℕ, (catalan (n + 1) : ℝ)⁻¹ * x ^ (n + 1) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Real.catalanRecipSeries`. -/
theorem catalanRecipSeries_apply (x : ℝ) :
    catalanRecipSeries x = ∑' n : ℕ, (catalan (n + 1) : ℝ)⁻¹ * x ^ (n + 1) :=
  rfl

/-- The reciprocal Catalan generating series vanishes at $x = 0$. -/
@[simp, grind =]
theorem catalanRecipSeries_zero : catalanRecipSeries 0 = 0 := by
  simp [catalanRecipSeries_apply]

/-- Factorization $f(x) = x \sum_{n=0}^{\infty} C_{n+1}^{-1} x^n$ valid for all
$x \in \mathbb{R}$. -/
theorem catalanRecipSeries_eq_mul_tsum (x : ℝ) :
    catalanRecipSeries x = x * ∑' n : ℕ, (catalan (n + 1) : ℝ)⁻¹ * x ^ n := by
  rw [catalanRecipSeries_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ]
  ring

/-! ### Elementary Catalan lower bound and summability -/

private lemma catalan_pos' (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  exact Nat.pos_of_mul_pos_left (h.symm ▸ Nat.centralBinom_pos n)

private lemma catalan_cast_pos (n : ℕ) : (0 : ℝ) < (catalan n : ℝ) :=
  Nat.cast_pos.mpr (catalan_pos' n)

/-- Elementary polynomial-exponential lower bound $4^n \le (n + 1)(2n + 1) C_n$ for the Catalan
numbers, proved by bounding every binomial coefficient $\binom{2n}{k}$ by $\binom{2n}{n}$. -/
theorem four_pow_le_mul_catalan (n : ℕ) :
    (4 : ℝ) ^ n ≤ ((n + 1) * (2 * n + 1) : ℝ) * (catalan n : ℝ) := by
  have hnat : 4 ^ n ≤ (n + 1) * (2 * n + 1) * catalan n := by
    calc
      4 ^ n = 2 ^ (2 * n) := by
        rw [pow_mul]
        norm_num
      _ = ∑ k ∈ range (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
      _ ≤ ∑ _k ∈ range (2 * n + 1), (2 * n).choose n := by
        refine sum_le_sum fun k _ ↦ ?_
        simpa using Nat.choose_le_middle k (2 * n)
      _ = (2 * n + 1) * n.centralBinom := by simp [Nat.centralBinom]
      _ = (n + 1) * (2 * n + 1) * catalan n := by
        rw [← succ_mul_catalan_eq_centralBinom]
        ring
  have hcast : ((4 ^ n : ℕ) : ℝ) ≤ (((n + 1) * (2 * n + 1) * catalan n : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast at hcast
  exact hcast

/-- Upper bound $C_n^{-1} \le (n + 1)(2n + 1) \cdot 4^{-n}$ on the reciprocal Catalan numbers. -/
theorem inv_catalan_le_mul_four_pow_inv (n : ℕ) :
    (catalan n : ℝ)⁻¹ ≤ ((n + 1) * (2 * n + 1) : ℝ) * ((4 : ℝ) ^ n)⁻¹ := by
  have hc : (0 : ℝ) < (catalan n : ℝ) := catalan_cast_pos n
  have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hc h4, one_mul]
  exact four_pow_le_mul_catalan n

/-- For $|x| < 4$, the shifted reciprocal Catalan power series
$\sum_{n=0}^{\infty} C_{n+1}^{-1} x^n$ converges in $\mathbb{R}$. -/
theorem summable_inv_catalan_succ_mul_pow {x : ℝ} (hx : |x| < 4) :
    Summable (fun n : ℕ ↦ (catalan (n + 1) : ℝ)⁻¹ * x ^ n) := by
  set r : ℝ := |x| / 4 with hr_def
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg, hr_def]
    linarith
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 0 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hr_norm
  have hdom : Summable (fun n : ℕ ↦
      (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * r ^ n) +
        (7 / 4 : ℝ) * ((n : ℝ) ^ 1 * r ^ n) +
        (3 / 2 : ℝ) * ((n : ℝ) ^ 0 * r ^ n)) :=
    ((hs2.mul_left (1 / 2)).add (hs1.mul_left (7 / 4))).add (hs0.mul_left (3 / 2))
  refine hdom.of_norm_bounded fun n ↦ ?_
  have hc_pos : (0 : ℝ) < (catalan (n + 1) : ℝ) := catalan_cast_pos (n + 1)
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, norm_pow, Real.norm_eq_abs]
  calc
    (catalan (n + 1) : ℝ)⁻¹ * |x| ^ n
      ≤ (((n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 1) : ℝ) * ((4 : ℝ) ^ (n + 1))⁻¹ * |x| ^ n := by
        gcongr
        exact inv_catalan_le_mul_four_pow_inv (n + 1)
    _ = (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * r ^ n) +
          (7 / 4 : ℝ) * ((n : ℝ) ^ 1 * r ^ n) +
          (3 / 2 : ℝ) * ((n : ℝ) ^ 0 * r ^ n) := by
        simp only [r, Nat.cast_add, Nat.cast_one, div_pow, pow_succ]
        ring

/-- For $|x| < 4$, the reciprocal Catalan generating series
$\sum_{n=0}^{\infty} C_{n+1}^{-1} x^{n+1}$ is summable. -/
theorem summable_catalanRecip_mul_pow {x : ℝ} (hx : |x| < 4) :
    Summable (fun n : ℕ ↦ (catalan (n + 1) : ℝ)⁻¹ * x ^ (n + 1)) := by
  refine ((summable_inv_catalan_succ_mul_pow hx).mul_left x).congr fun n ↦ ?_
  rw [pow_succ]
  ring

/-- The series $\sum_{n=0}^{\infty} C_{n+1}^{-1}$ of reciprocals of positive-index Catalan numbers
is summable. -/
theorem summable_inv_catalan_succ : Summable (fun n : ℕ ↦ (catalan (n + 1) : ℝ)⁻¹) := by
  simpa using summable_catalanRecip_mul_pow (x := 1) (by norm_num)

/-- The series $\sum_{n=0}^{\infty} C_n^{-1}$ of reciprocals of all Catalan numbers is summable. -/
theorem summable_inv_catalan : Summable (fun n : ℕ ↦ (catalan n : ℝ)⁻¹) :=
  (summable_nat_add_iff 1).mp summable_inv_catalan_succ

/-- The tail series $\sum_{n=0}^{\infty} C_{n+2}^{-1}$ of reciprocals of Catalan numbers from index
$2$ onward is summable. -/
theorem summable_inv_catalan_add_two : Summable (fun n : ℕ ↦ (catalan (n + 2) : ℝ)⁻¹) :=
  (summable_nat_add_iff 1).mpr summable_inv_catalan_succ

/-! ### Power series analyticity and differential equation on `(-4, 4)` -/

private lemma abs_lt_four_of_mem_eball {x : ℝ} (hx : x ∈ Metric.eball (0 : ℝ) 4) : |x| < 4 := by
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num] at hx
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hx

private lemma mem_eball_four_of_abs_lt {x : ℝ} (hx : |x| < 4) : x ∈ Metric.eball (0 : ℝ) 4 := by
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hx

private lemma abs_coe_lt_four {r : ℝ≥0} (hr : (r : ℝ≥0∞) < 4) : |(r : ℝ)| < 4 := by
  have hr_lt : (r : ℝ) < 4 := by
    rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_lt_coe] at hr
    exact_mod_cast hr
  rw [abs_of_nonneg r.coe_nonneg]
  exact hr_lt

/-- On the open ball $(-4, 4)$ of radius $4$ around $0$, `PaperLib.Real.catalanRecipSeries` is
represented by the scalar formal power series with coefficients $0$ at $k = 0$ and $C_k^{-1}$ for
$k \ge 1$. -/
theorem hasFPowerSeriesOnBall_catalanRecipSeries :
    HasFPowerSeriesOnBall catalanRecipSeries
      (FormalMultilinearSeries.ofScalars ℝ
        fun k ↦ if k = 0 then 0 else (catalan k : ℝ)⁻¹) 0 4 := by
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (catalan k : ℝ)⁻¹
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  refine ⟨?_, by norm_num, ?_⟩
  · -- Step 1: show the convergence radius is at least `4` via `summable_catalanRecip_mul_pow`.
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ p.le_radius_of_summable_norm ?_
    rw [← summable_nat_add_iff 1]
    refine (summable_catalanRecip_mul_pow (abs_coe_lt_four hr)).congr fun n ↦ ?_
    simp [p, c]
  · -- Step 2: match the formal power series sum with `catalanRecipSeries` on `(-4, 4)`.
    intro y hy
    have hy_abs : |y| < 4 := abs_lt_four_of_mem_eball hy
    rw [zero_add]
    have hshift : HasSum (fun n : ℕ ↦ p (n + 1) fun _ ↦ y) (catalanRecipSeries y) := by
      refine (summable_catalanRecip_mul_pow hy_abs).hasSum.congr_fun fun n ↦ ?_
      simp [p, c, mul_comm]
    have hfull := (hasSum_nat_add_iff (f := fun k ↦ p k fun _ ↦ y) 1).mp hshift
    have hp0 : (p 0 fun _ ↦ y) = 0 := by
      simp [p, c]
    rw [Finset.sum_range_one, hp0, add_zero] at hfull
    exact hfull

/-- `PaperLib.Real.catalanRecipSeries` is real-analytic on the open interval $(-4, 4)$. -/
theorem analyticOnNhd_catalanRecipSeries :
    AnalyticOnNhd ℝ catalanRecipSeries (Ioo (-4) 4) :=
  fun _ hx ↦ hasFPowerSeriesOnBall_catalanRecipSeries.analyticAt_of_mem
    (mem_eball_four_of_abs_lt (abs_lt.mpr hx))

private lemma hasSum_deriv_catalanRecipSeries {x : ℝ} (hx : |x| < 4) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) / (catalan (n + 1) : ℝ)) * x ^ n)
      (deriv catalanRecipSeries x) := by
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (catalan k : ℝ)⁻¹
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hball : HasFPowerSeriesOnBall catalanRecipSeries p 0 4 :=
    hasFPowerSeriesOnBall_catalanRecipSeries
  have hx_mem : x ∈ Metric.eball (0 : ℝ) 4 := mem_eball_four_of_abs_lt hx
  have hfderiv : HasSum (fun n : ℕ ↦ p.derivSeries n fun _ ↦ x)
      (fderiv ℝ catalanRecipSeries (0 + x)) :=
    hball.fderiv.hasSum hx_mem
  rw [zero_add] at hfderiv
  have heval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum hfderiv
  have htarget : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ catalanRecipSeries x) =
      deriv catalanRecipSeries x := by
    rw [ContinuousLinearMap.apply_apply, fderiv_eq_deriv_mul, mul_one]
  rw [htarget] at heval
  refine heval.congr_fun fun n ↦ ?_
  have hterm : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (p.derivSeries n fun _ ↦ x)) =
      ((n + 1 : ℝ) / (catalan (n + 1) : ℝ)) * x ^ n := by
    rw [ContinuousLinearMap.apply_apply, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      Finset.prod_const, Finset.card_fin, smul_apply, p.derivSeries_coeff_one n]
    have hp_coeff : p.coeff (n + 1) = (catalan (n + 1) : ℝ)⁻¹ := by
      rw [FormalMultilinearSeries.coeff_ofScalars]
      simp [c]
    rw [hp_coeff, nsmul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    push_cast
    ring
  exact hterm.symm

/-- For $|x| < 4$, the term-by-term differentiated series
$\sum_{n=0}^{\infty} \frac{n + 1}{C_{n+1}} x^n$ is summable. -/
theorem summable_deriv_catalanRecipSeries {x : ℝ} (hx : |x| < 4) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) / (catalan (n + 1) : ℝ)) * x ^ n) :=
  (hasSum_deriv_catalanRecipSeries hx).summable

/-- Term-by-term derivative of `PaperLib.Real.catalanRecipSeries` on $|x| < 4$:
$f'(x) = \sum_{n=0}^{\infty} \frac{n + 1}{C_{n+1}} x^n$. -/
theorem hasDerivAt_catalanRecipSeries {x : ℝ} (hx : |x| < 4) :
    HasDerivAt catalanRecipSeries
      (∑' n : ℕ, ((n + 1 : ℝ) / (catalan (n + 1) : ℝ)) * x ^ n) x := by
  have hdiff : DifferentiableAt ℝ catalanRecipSeries x :=
    (hasFPowerSeriesOnBall_catalanRecipSeries.analyticAt_of_mem
      (mem_eball_four_of_abs_lt hx)).differentiableAt
  rw [(hasSum_deriv_catalanRecipSeries hx).tsum_eq]
  exact hdiff.hasDerivAt

/-- Explicit series formula for `deriv PaperLib.Real.catalanRecipSeries x` when $|x| < 4$. -/
theorem deriv_catalanRecipSeries {x : ℝ} (hx : |x| < 4) :
    deriv catalanRecipSeries x =
      ∑' n : ℕ, ((n + 1 : ℝ) / (catalan (n + 1) : ℝ)) * x ^ n :=
  (hasDerivAt_catalanRecipSeries hx).deriv

/-- On $(-4, 4)$, `PaperLib.Real.catalanRecipSeries` satisfies the inhomogeneous first-order linear
differential equation $(x^2 - 4x) f'(x) + (2x + 2) f(x) = -2x$. -/
theorem catalanRecipSeries_ode {x : ℝ} (hx : |x| < 4) :
    (x ^ 2 - 4 * x) * deriv catalanRecipSeries x + (2 * x + 2) * catalanRecipSeries x = -2 * x := by
  let A : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) / (catalan (n + 1) : ℝ)) * x ^ n
  let B : ℕ → ℝ := fun n ↦ (catalan (n + 1) : ℝ)⁻¹ * x ^ (n + 1)
  have hsA : Summable A := summable_deriv_catalanRecipSeries hx
  have hsB : Summable B := summable_catalanRecip_mul_pow hx
  have hsA1 : Summable (fun n : ℕ ↦ A (n + 1)) := (summable_nat_add_iff 1).mpr hsA
  have hsB1 : Summable (fun n : ℕ ↦ B (n + 1)) := (summable_nat_add_iff 1).mpr hsB
  rw [deriv_catalanRecipSeries hx, catalanRecipSeries_apply]
  change (x ^ 2 - 4 * x) * (∑' n : ℕ, A n) + (2 * x + 2) * (∑' n : ℕ, B n) = -2 * x
  -- Step 1: split off the `n = 0` terms of `-4 * x * f'(x)` and `2 * f(x)`.
  have hsplitA : (∑' n : ℕ, A n) = 1 + ∑' n : ℕ, A (n + 1) := by
    rw [hsA.tsum_eq_zero_add]
    simp [A]
  have hsplitB : (∑' n : ℕ, B n) = x + ∑' n : ℕ, B (n + 1) := by
    rw [hsB.tsum_eq_zero_add]
    simp [B]
  have h1 : x ^ 2 * (∑' n : ℕ, A n) = ∑' n : ℕ, x ^ 2 * A n := (tsum_mul_left).symm
  have h2 : (-4 * x) * (∑' n : ℕ, A n) = -4 * x + ∑' n : ℕ, (-4 * x) * A (n + 1) := by
    rw [hsplitA, mul_add, mul_one, ← tsum_mul_left]
  have h3 : (2 * x) * (∑' n : ℕ, B n) = ∑' n : ℕ, (2 * x) * B n := (tsum_mul_left).symm
  have h4 : 2 * (∑' n : ℕ, B n) = 2 * x + ∑' n : ℕ, 2 * B (n + 1) := by
    rw [hsplitB, mul_add, ← tsum_mul_left]
  -- Step 2: combine the four shifted series and cancel termwise via the Catalan recurrence.
  have hcomb :
      (∑' n : ℕ, x ^ 2 * A n) + (∑' n : ℕ, (-4 * x) * A (n + 1)) +
        (∑' n : ℕ, (2 * x) * B n) + (∑' n : ℕ, 2 * B (n + 1)) =
      ∑' n : ℕ, (x ^ 2 * A n + (-4 * x) * A (n + 1) + (2 * x) * B n + 2 * B (n + 1)) := by
    rw [← (hsA.mul_left (x ^ 2)).tsum_add (hsA1.mul_left (-4 * x)),
      ← ((hsA.mul_left (x ^ 2)).add (hsA1.mul_left (-4 * x))).tsum_add (hsB.mul_left (2 * x)),
      ← (((hsA.mul_left (x ^ 2)).add (hsA1.mul_left (-4 * x))).add
        (hsB.mul_left (2 * x))).tsum_add (hsB1.mul_left 2)]
  have hzero : ∀ n : ℕ,
      x ^ 2 * A n + (-4 * x) * A (n + 1) + (2 * x) * B n + 2 * B (n + 1) = 0 := by
    intro n
    have hrec_nat := Nat.add_two_mul_catalan_succ (n + 1)
    have hrec : ((n : ℝ) + 3) * (catalan (n + 1 + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 3) * (catalan (n + 1) : ℝ) := by
      have hcast : (((n + 1 + 2) * catalan (n + 1 + 1) : ℕ) : ℝ) =
          ((2 * (2 * (n + 1) + 1) * catalan (n + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hrec_nat
      push_cast at hcast
      linarith
    have hc1 : (catalan (n + 1) : ℝ) ≠ 0 := (catalan_cast_pos (n + 1)).ne'
    have hc2 : (catalan (n + 1 + 1) : ℝ) ≠ 0 := (catalan_cast_pos (n + 1 + 1)).ne'
    simp only [A, B, Nat.cast_add, Nat.cast_one]
    rw [show x ^ (n + 1 + 1) = x ^ n * x ^ 2 by ring,
      show x ^ (n + 1) = x ^ n * x by ring]
    field_simp [hc1, hc2]
    linear_combination x ^ 2 * x ^ n * hrec
  have htsum_zero : (∑' n : ℕ,
      (x ^ 2 * A n + (-4 * x) * A (n + 1) + (2 * x) * B n + 2 * B (n + 1))) = 0 := by
    rw [tsum_congr hzero, tsum_zero]
  calc
    (x ^ 2 - 4 * x) * (∑' n : ℕ, A n) + (2 * x + 2) * (∑' n : ℕ, B n)
      = x ^ 2 * (∑' n : ℕ, A n) + (-4 * x) * (∑' n : ℕ, A n) +
          (2 * x) * (∑' n : ℕ, B n) + 2 * (∑' n : ℕ, B n) := by ring
    _ = -2 * x + ((∑' n : ℕ, x ^ 2 * A n) + (∑' n : ℕ, (-4 * x) * A (n + 1)) +
          (∑' n : ℕ, (2 * x) * B n) + (∑' n : ℕ, 2 * B (n + 1))) := by
        rw [h1, h2, h3, h4]
        ring
    _ = -2 * x + ∑' n : ℕ,
          (x ^ 2 * A n + (-4 * x) * A (n + 1) + (2 * x) * B n + 2 * B (n + 1)) := by
        rw [hcomb]
    _ = -2 * x := by rw [htsum_zero, add_zero]

/-! ### Integrating factor and closed form on `(0, 4)` -/

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private noncomputable def catalanRecipIF (x : ℝ) : ℝ :=
  x ^ (-1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) * catalanRecipSeries x

private noncomputable def catalanRecipPrim (x : ℝ) : ℝ :=
  (10 - x) * Real.sqrt (4 * x - x ^ 2) + 24 * Real.arcsin (Real.sqrt x / 2)

private lemma hasDerivAt_catalanRecipIF {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 4) :
    HasDerivAt catalanRecipIF (2 * x ^ (-1 / 2 : ℝ) * (4 - x) ^ (3 / 2 : ℝ)) x := by
  have hx0 : 0 < x := hx.1
  have hx4 : 0 < 4 - x := sub_pos.mpr hx.2
  have hx_abs : |x| < 4 := by
    rw [abs_of_pos hx0]
    exact hx.2
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * x ^ (-1 / 2 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd_sub4 : HasDerivAt (fun t : ℝ ↦ 4 - t) (-1) x := by
    simpa using (hasDerivAt_const x (4 : ℝ)).fun_sub (hasDerivAt_id x)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (4 - t) ^ (5 / 2 : ℝ))
      ((-1) * (5 / 2 : ℝ) * (4 - x) ^ (5 / 2 - 1 : ℝ)) x :=
    hd_sub4.rpow_const (Or.inl hx4.ne')
  have hd3 : HasDerivAt catalanRecipSeries (deriv catalanRecipSeries x) x := by
    rw [deriv_catalanRecipSeries hx_abs]
    exact hasDerivAt_catalanRecipSeries hx_abs
  have hprod : HasDerivAt catalanRecipIF
      (((-1 / 2 : ℝ) * x ^ (-1 / 2 - 1 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) +
          x ^ (-1 / 2 : ℝ) * ((-1) * (5 / 2 : ℝ) * (4 - x) ^ (5 / 2 - 1 : ℝ))) *
          catalanRecipSeries x +
        (x ^ (-1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ)) * deriv catalanRecipSeries x) x :=
    (hd1.fun_mul hd2).fun_mul hd3
  refine hprod.congr_deriv ?_
  have hrpow_x : x ^ (-1 / 2 : ℝ) = x ^ (-3 / 2 : ℝ) * x := by
    rw [← Real.rpow_add_one hx0.ne']
    norm_num
  have hrpow_4 : (4 - x) ^ (5 / 2 : ℝ) = (4 - x) ^ (3 / 2 : ℝ) * (4 - x) := by
    rw [← Real.rpow_add_one hx4.ne']
    norm_num
  rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num,
    show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hrpow_x, hrpow_4]
  have hode := catalanRecipSeries_ode hx_abs
  linear_combination -x ^ (-3 / 2 : ℝ) * (4 - x) ^ (3 / 2 : ℝ) * hode

private lemma hasDerivAt_catalanRecipPrim {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 4) :
    HasDerivAt catalanRecipPrim (2 * x ^ (-1 / 2 : ℝ) * (4 - x) ^ (3 / 2 : ℝ)) x := by
  have hx0 : 0 < x := hx.1
  have hx4 : 0 < 4 - x := sub_pos.mpr hx.2
  have hquad_eq : 4 * x - x ^ 2 = x * (4 - x) := by ring
  have hquad_pos : 0 < 4 * x - x ^ 2 := by
    rw [hquad_eq]
    positivity
  have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_4_pos : 0 < Real.sqrt (4 - x) := Real.sqrt_pos.mpr hx4
  have hsqrt_x_lt : Real.sqrt x < 2 := by
    rw [← sqrt_four_eq_two]
    exact Real.sqrt_lt_sqrt hx0.le hx.2
  have hu_ne1 : Real.sqrt x / 2 ≠ -1 := by linarith
  have hu_ne2 : Real.sqrt x / 2 ≠ 1 := by linarith
  -- Step 1: differentiate the algebraic term `(10 - x) * √(4x - x^2)` and `24 * arcsin(√x / 2)`.
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 10 - t) (-1) x := by
    simpa using (hasDerivAt_const x (10 : ℝ)).fun_sub (hasDerivAt_id x)
  have hd_quad : HasDerivAt (fun t : ℝ ↦ 4 * t - t ^ 2) (4 - 2 * x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact h1.fun_sub h2
  have hd_sqrt_quad : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 * t - t ^ 2))
      ((4 - 2 * x) / (2 * Real.sqrt (4 * x - x ^ 2))) x :=
    hd_quad.sqrt hquad_pos.ne'
  have hd_arg : HasDerivAt (fun t : ℝ ↦ Real.sqrt t / 2)
      (1 / (4 * Real.sqrt x)) x := by
    refine ((Real.hasDerivAt_sqrt hx0.ne').div_const (2 : ℝ)).congr_deriv ?_
    field_simp [hsqrt_x_pos.ne']
    ring
  have hd_arcsin : HasDerivAt (fun t : ℝ ↦ 24 * Real.arcsin (Real.sqrt t / 2))
      (24 * ((1 / Real.sqrt (1 - (Real.sqrt x / 2) ^ 2)) *
        (1 / (4 * Real.sqrt x)))) x :=
    (HasDerivAt.comp_of_eq x (Real.hasDerivAt_arcsin hu_ne1 hu_ne2) hd_arg rfl).const_mul 24
  have hsum : HasDerivAt catalanRecipPrim
      ((-1) * Real.sqrt (4 * x - x ^ 2) +
          (10 - x) * ((4 - 2 * x) / (2 * Real.sqrt (4 * x - x ^ 2))) +
        24 * ((1 / Real.sqrt (1 - (Real.sqrt x / 2) ^ 2)) *
          (1 / (4 * Real.sqrt x)))) x :=
    (hd_lin.fun_mul hd_sqrt_quad).fun_add hd_arcsin
  -- Step 2: simplify the combined derivative to `2 * x ^ (-1 / 2) * (4 - x) ^ (3 / 2)`.
  refine hsum.congr_deriv ?_
  have hsqrt_prod : Real.sqrt (4 * x - x ^ 2) =
      Real.sqrt x * Real.sqrt (4 - x) := by
    rw [hquad_eq, Real.sqrt_mul hx0.le]
  have hsqrt_one_sub :
      Real.sqrt (1 - (Real.sqrt x / 2) ^ 2) = Real.sqrt (4 - x) / 2 := by
    have hinside : 1 - (Real.sqrt x / 2) ^ 2 = (4 - x) / 4 := by
      rw [div_pow, Real.sq_sqrt hx0.le]
      ring
    rw [hinside, Real.sqrt_div hx4.le, sqrt_four_eq_two]
  have hx_inv : x ^ (-1 / 2 : ℝ) * Real.sqrt x = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  have h4_mul : (4 - x) ^ (3 / 2 : ℝ) * Real.sqrt (4 - x) = (4 - x) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx4,
      show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]
  rw [hsqrt_prod, hsqrt_one_sub]
  apply mul_right_cancel₀ (mul_ne_zero hsqrt_x_pos.ne' hsqrt_4_pos.ne')
  have hrhs :
      2 * x ^ (-1 / 2 : ℝ) * (4 - x) ^ (3 / 2 : ℝ) * (Real.sqrt x * Real.sqrt (4 - x)) =
        2 * (4 - x) ^ 2 := by
    calc
      2 * x ^ (-1 / 2 : ℝ) * (4 - x) ^ (3 / 2 : ℝ) * (Real.sqrt x * Real.sqrt (4 - x))
        = 2 * (x ^ (-1 / 2 : ℝ) * Real.sqrt x) *
            ((4 - x) ^ (3 / 2 : ℝ) * Real.sqrt (4 - x)) := by ring
      _ = 2 * (4 - x) ^ 2 := by
          rw [hx_inv, h4_mul]
          ring
  rw [hrhs]
  field_simp [hsqrt_x_pos.ne', hsqrt_4_pos.ne']
  ring_nf
  rw [Real.sq_sqrt hx0.le, Real.sq_sqrt hx4.le]
  ring

private lemma tendsto_catalanRecipIF_nhdsGT_zero :
    Tendsto catalanRecipIF (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (catalan (n + 1) : ℝ)⁻¹ * x ^ n
  let q := FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (catalan (n + 1) : ℝ)⁻¹)
  have hq_ball : HasFPowerSeriesOnBall g q 0 4 := by
    refine ⟨?_, by norm_num, ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ q.le_radius_of_summable_norm ?_
      refine (summable_inv_catalan_succ_mul_pow (abs_coe_lt_four hr)).congr fun n ↦ ?_
      simp [q]
    · intro y hy
      rw [zero_add]
      refine (summable_inv_catalan_succ_mul_pow (abs_lt_four_of_mem_eball hy)).hasSum.congr_fun
        fun n ↦ ?_
      simp [q, mul_comm]
  have hg_cont : ContinuousAt g 0 :=
    (hq_ball.analyticAt_of_mem (mem_eball_four_of_abs_lt (by norm_num))).continuousAt
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
  have h2 : Tendsto (fun x : ℝ ↦ (4 - x) ^ (5 / 2 : ℝ)) (𝓝 0) (𝓝 ((4 : ℝ) ^ (5 / 2 : ℝ))) := by
    have hc : Continuous (fun x : ℝ ↦ (4 - x) ^ (5 / 2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 2)).comp
        (continuous_const.sub continuous_id)
    simpa using hc.tendsto 0
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) * g x)
      (𝓝[>] 0) (𝓝 0) := by
    have hprod : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) * g x)
        (𝓝 0) (𝓝 (0 * (4 : ℝ) ^ (5 / 2 : ℝ) * g 0)) :=
      (h1.mul h2).mul hg_cont.tendsto
    rw [zero_mul, zero_mul] at hprod
    exact hprod.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  simp only [catalanRecipIF, catalanRecipSeries_eq_mul_tsum, g]
  have hx_rpow : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hx0.ne']
    norm_num
  calc
    x ^ (1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) * g x
      = (x ^ (-1 / 2 : ℝ) * x) * (4 - x) ^ (5 / 2 : ℝ) * g x := by rw [hx_rpow]
    _ = x ^ (-1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) * (x * g x) := by ring

private lemma tendsto_catalanRecipPrim_nhdsGT_zero :
    Tendsto catalanRecipPrim (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous catalanRecipPrim := by
    unfold catalanRecipPrim
    fun_prop
  have h0 : catalanRecipPrim 0 = 0 := by simp [catalanRecipPrim]
  exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma catalanRecipIF_eq_prim_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 4) :
    catalanRecipIF x = catalanRecipPrim x := by
  let D : ℝ → ℝ := fun t ↦ catalanRecipIF t - catalanRecipPrim t
  have hD_deriv : ∀ t ∈ Ioo (0 : ℝ) 4, HasDerivAt D 0 t := by
    intro t ht
    simpa [D] using (hasDerivAt_catalanRecipIF ht).fun_sub (hasDerivAt_catalanRecipPrim ht)
  have hD_diff : DifferentiableOn ℝ D (Ioo (0 : ℝ) 4) :=
    fun t ht ↦ (hD_deriv t ht).differentiableAt.differentiableWithinAt
  have hD_zero : EqOn (deriv D) 0 (Ioo (0 : ℝ) 4) :=
    fun t ht ↦ (hD_deriv t ht).deriv
  have hconst : ∀ y ∈ Ioo (0 : ℝ) 4, D y = D x :=
    fun y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hD_diff hD_zero hy hx
  have hlim_zero : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    simpa [D] using tendsto_catalanRecipIF_nhdsGT_zero.sub tendsto_catalanRecipPrim_nhdsGT_zero
  have hlim_const : Tendsto D (𝓝[>] 0) (𝓝 (D x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 4)] with y hy
    exact (hconst y hy).symm
  have hDx : D x = 0 := tendsto_nhds_unique hlim_const hlim_zero
  exact sub_eq_zero.mp hDx

/-- **Closed-form formula for the reciprocal Catalan generating series on `(0, 4)`.**
For every $x \in (0, 4)$,
$$f(x) = \frac{(x - 10)(x - 4)x + 24\sqrt{4x - x^2}\,\arcsin(\sqrt{x}/2)}{(4 - x)^3}.$$ -/
theorem catalanRecipSeries_eq_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 4) :
    catalanRecipSeries x =
      ((x - 10) * (x - 4) * x +
        24 * Real.sqrt (4 * x - x ^ 2) * Real.arcsin (Real.sqrt x / 2)) /
        (4 - x) ^ 3 := by
  have hx0 : 0 < x := hx.1
  have hx4 : 0 < 4 - x := sub_pos.mpr hx.2
  have hquad_eq : 4 * x - x ^ 2 = x * (4 - x) := by ring
  have hquad_nonneg : 0 ≤ 4 * x - x ^ 2 := by
    rw [hquad_eq]
    positivity
  have hIF := catalanRecipIF_eq_prim_of_mem_Ioo hx
  have hmul := congrArg (fun v : ℝ ↦ Real.sqrt (4 * x - x ^ 2) * v) hIF
  have hsqrt_prod :
      Real.sqrt (4 * x - x ^ 2) = x ^ (1 / 2 : ℝ) * (4 - x) ^ (1 / 2 : ℝ) := by
    rw [hquad_eq, Real.sqrt_mul hx0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hlhs :
      Real.sqrt (4 * x - x ^ 2) * catalanRecipIF x =
        (4 - x) ^ 3 * catalanRecipSeries x := by
    simp only [catalanRecipIF]
    rw [hsqrt_prod]
    have hx_cancel : x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx0]
      norm_num
    have h4_pow : (4 - x) ^ (1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) = (4 - x) ^ 3 := by
      rw [← Real.rpow_add hx4,
        show (1 / 2 + 5 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      x ^ (1 / 2 : ℝ) * (4 - x) ^ (1 / 2 : ℝ) *
          (x ^ (-1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ) * catalanRecipSeries x)
        = (x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ)) *
            ((4 - x) ^ (1 / 2 : ℝ) * (4 - x) ^ (5 / 2 : ℝ)) * catalanRecipSeries x := by ring
      _ = (4 - x) ^ 3 * catalanRecipSeries x := by
          rw [hx_cancel, h4_pow, one_mul]
  have hrhs : Real.sqrt (4 * x - x ^ 2) * catalanRecipPrim x =
      (x - 10) * (x - 4) * x +
        24 * Real.sqrt (4 * x - x ^ 2) * Real.arcsin (Real.sqrt x / 2) := by
    simp only [catalanRecipPrim]
    have hsq : Real.sqrt (4 * x - x ^ 2) * Real.sqrt (4 * x - x ^ 2) =
        4 * x - x ^ 2 :=
      Real.mul_self_sqrt hquad_nonneg
    linear_combination (10 - x) * hsq
  rw [hlhs, hrhs] at hmul
  have hden : (4 - x) ^ 3 ≠ 0 := pow_ne_zero 3 hx4.ne'
  rw [eq_div_iff hden, mul_comm]
  exact hmul

/-! ### Exact reciprocal Catalan series evaluations -/

private lemma arcsin_half_eq : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  refine Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six ⟨?_, ?_⟩ <;>
    linarith [Real.pi_pos]

private lemma arcsin_sqrt_two_div_two_eq :
    Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
  refine Real.arcsin_eq_of_sin_eq Real.sin_pi_div_four ⟨?_, ?_⟩ <;>
    linarith [Real.pi_pos]

private lemma arcsin_sqrt_three_div_two_eq :
    Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
  refine Real.arcsin_eq_of_sin_eq Real.sin_pi_div_three ⟨?_, ?_⟩ <;>
    linarith [Real.pi_pos]

/-- Exact value of the reciprocal Catalan generating series at $x = 1$:
$f(1) = 1 + \frac{4\sqrt{3}\,\pi}{27}$. -/
theorem catalanRecipSeries_one :
    catalanRecipSeries 1 = 1 + 4 * Real.sqrt 3 * Real.pi / 27 := by
  rw [catalanRecipSeries_eq_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
  rw [show (4 * (1 : ℝ) - 1 ^ 2) = 3 by norm_num, Real.sqrt_one, arcsin_half_eq]
  ring

/-- Lehmer's exact evaluation of the positive-index reciprocal Catalan sum:
$\sum_{n=0}^{\infty} \frac{1}{C_{n+1}} = 1 + \frac{4\sqrt{3}\,\pi}{27}$. -/
theorem tsum_inv_catalan_succ :
    (∑' n : ℕ, (catalan (n + 1) : ℝ)⁻¹) = 1 + 4 * Real.sqrt 3 * Real.pi / 27 := by
  simpa [catalanRecipSeries_apply] using catalanRecipSeries_one

/-- Lehmer's exact evaluation of the full reciprocal Catalan sum:
$\sum_{n=0}^{\infty} \frac{1}{C_n} = 2 + \frac{4\sqrt{3}\,\pi}{27}$. -/
theorem tsum_inv_catalan :
    (∑' n : ℕ, (catalan n : ℝ)⁻¹) = 2 + 4 * Real.sqrt 3 * Real.pi / 27 := by
  rw [summable_inv_catalan.tsum_eq_zero_add, catalan_zero, Nat.cast_one, inv_one,
    tsum_inv_catalan_succ]
  ring

/-- Exact evaluation of the reciprocal Catalan sum starting at index $2$:
$\sum_{n=0}^{\infty} \frac{1}{C_{n+2}} = \frac{4\sqrt{3}\,\pi}{27}$. -/
theorem tsum_inv_catalan_add_two :
    (∑' n : ℕ, (catalan (n + 2) : ℝ)⁻¹) = 4 * Real.sqrt 3 * Real.pi / 27 := by
  have hsplit := summable_inv_catalan_succ.tsum_eq_zero_add
  rw [tsum_inv_catalan_succ, zero_add, catalan_one, Nat.cast_one, inv_one] at hsplit
  linarith

/-- Exact value of the reciprocal Catalan generating series at $x = 2$:
$f(2) = \sum_{n=0}^{\infty} \frac{2^{n+1}}{C_{n+1}} = 4 + \frac{3\pi}{2}$. -/
theorem catalanRecipSeries_two :
    catalanRecipSeries 2 = 4 + 3 * Real.pi / 2 := by
  rw [catalanRecipSeries_eq_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
  rw [show (4 * (2 : ℝ) - 2 ^ 2) = 4 by norm_num, sqrt_four_eq_two,
    arcsin_sqrt_two_div_two_eq]
  ring

/-- Exact value of the reciprocal Catalan generating series at $x = 3$:
$f(3) = \sum_{n=0}^{\infty} \frac{3^{n+1}}{C_{n+1}} = 21 + 8\sqrt{3}\,\pi$. -/
theorem catalanRecipSeries_three :
    catalanRecipSeries 3 = 21 + 8 * Real.sqrt 3 * Real.pi := by
  rw [catalanRecipSeries_eq_of_mem_Ioo ⟨by norm_num, by norm_num⟩]
  rw [show (4 * (3 : ℝ) - 3 ^ 2) = 3 by norm_num, arcsin_sqrt_three_div_two_eq]
  ring

end PaperLib.Real
