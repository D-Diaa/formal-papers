/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Trend OLS and AR(1) Ridge Demand Forecasting

This module develops deterministic algebraic foundations for two discrete-time cumulative demand
forecasting models over finite horizons:

1. **Linearly increasing demand and 1-based time OLS estimation**: defines `linearDemand`, the
   1-based ordinary least squares slope (`linearDemandOlsSlope`) and intercept
   (`linearDemandOlsIntercept`), and the cumulative horizon forecast (`linearDemandForecast`),
   proving exact closed-form denominator, slope-error, intercept-error, cumulative forecast error
   decomposition and upper-bound results, and exact noiseless recovery.
2. **First-order autoregressive AR(1) demand and 2D ridge regression**: defines `ar1Demand`,
   proves shifted and base unrolling identities, closed-form geometric recursions, and squared
   impulse-weight sums; defines the two-dimensional ridge feature vector (`ar1FeatureVec`),
   regularized Gram matrix (`ar1RidgeDesign`), right-hand side (`ar1RidgeRhs`), ridge estimator
   (`ar1RidgeEst`), and cumulative AR(1) forecast (`ar1DemandForecast`), proving entry formulas,
   symmetry, strict determinant positivity, quadratic-form positivity, the normal-equation
   identity, closed-form AR(1) forecast formulas (both away from and at the unit root
   $\hat\beta = 1$), and exact cumulative recovery in the noiseless regime.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Statistics.TimeSeries.linearDemand`,
  `PaperLib.Statistics.TimeSeries.linearDemandOlsSlope`,
  `PaperLib.Statistics.TimeSeries.linearDemandOlsIntercept`,
  `PaperLib.Statistics.TimeSeries.linearDemandForecast`: linear-trend demand model, 1-based OLS
  estimators, and cumulative forecast.
- `PaperLib.Statistics.TimeSeries.ar1Demand`: first-order autoregressive AR(1) demand sequence.
- `PaperLib.Statistics.TimeSeries.ar1FeatureVec`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeDesign`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeRhs`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeEst`,
  `PaperLib.Statistics.TimeSeries.ar1DemandForecast`: 2D ridge regression feature vector,
  regularized Gram matrix, normal-equation right-hand side, ridge estimator, and cumulative AR(1)
  forecast.

## Main results

- `PaperLib.Statistics.TimeSeries.linearDemandOlsDenom_eq`,
  `PaperLib.Statistics.TimeSeries.linearDemandOlsDenom_pos`,
  `PaperLib.Statistics.TimeSeries.linearDemandOlsSlope_eq_add_error`,
  `PaperLib.Statistics.TimeSeries.linearDemandOlsIntercept_eq_add_error`,
  `PaperLib.Statistics.TimeSeries.linearDemandForecast_sub_sum_eq`,
  `PaperLib.Statistics.TimeSeries.linearDemandForecast_sub_sum_le`,
  `PaperLib.Statistics.TimeSeries.linearDemandForecast_eq_sum_of_zero_noise`: closed-form OLS
  error, cumulative forecast bounds, and exact noiseless recovery.
- `PaperLib.Statistics.TimeSeries.ar1Demand_add_eq_sum`,
  `PaperLib.Statistics.TimeSeries.ar1Demand_eq_sum`,
  `PaperLib.Statistics.TimeSeries.ar1Demand_eq_closed_form`,
  `PaperLib.Statistics.TimeSeries.ar1Demand_eq_closed_form_from_one`,
  `PaperLib.Statistics.TimeSeries.ar1Demand_sum_sq_weights`: AR(1) unrolling, closed-form
  geometric recursion, and squared impulse-weight identities.
- `PaperLib.Statistics.TimeSeries.ar1RidgeDesign_entries`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeDesign_isSymm`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeDesign_det_ge`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeDesign_det_pos`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeDesign_quadForm_eq`,
  `PaperLib.Statistics.TimeSeries.ar1RidgeDesign_mulVec_ar1RidgeEst`: 2D ridge regression design
  properties and normal equations.
- `PaperLib.Statistics.TimeSeries.ar1DemandForecast_eq_of_ne_one`,
  `PaperLib.Statistics.TimeSeries.ar1DemandForecast_eq_of_eq_one`,
  `PaperLib.Statistics.TimeSeries.ar1DemandForecast_of_horizon_le`,
  `PaperLib.Statistics.TimeSeries.ar1DemandForecast_sub_sum_eq`,
  `PaperLib.Statistics.TimeSeries.ar1DemandForecast_eq_sum_of_zero_noise`: closed-form AR(1)
  forecast evaluations and exact noiseless recovery.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  ISBN 978-0-521-83378-3, doi:10.1017/cbo9780511804441.
- J. D. Hamilton, *Time Series Analysis*, Princeton University Press, 1994,
  doi:10.1515/9780691218632.
- A. E. Hoerl and R. W. Kennard, *Ridge Regression: Biased Estimation for Nonorthogonal
  Problems*, Technometrics 12 (1970), 55–67, doi:10.1080/00401706.1970.10488634.
- R. J. Hyndman, A. B. Koehler, J. K. Ord, and R. D. Snyder, *Forecasting with Exponential
  Smoothing: The State Space Approach*, Springer, 2008, doi:10.1007/978-3-540-71918-2.
-/

public section

open scoped BigOperators

namespace PaperLib.Statistics.TimeSeries

section LinearDemand

/-- Linearly increasing discrete-time demand model $q_s = \alpha + \beta s + \xi_s$. -/
@[expose] def linearDemand (α β : ℝ) (ξ : ℕ → ℝ) (s : ℕ) : ℝ :=
  α + β * (s : ℝ) + ξ s

/-- Ordinary least squares slope estimator for a 1-based demand sequence $q_1, \dots, q_m$
regressed on time indices $1, \dots, m$. -/
@[expose] noncomputable def linearDemandOlsSlope (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) * (∑ s ∈ Finset.Icc 1 m, (s : ℝ) * q s) -
      (∑ s ∈ Finset.Icc 1 m, (s : ℝ)) * (∑ s ∈ Finset.Icc 1 m, q s)) /
    ((m : ℝ) * (∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ 2) - (∑ s ∈ Finset.Icc 1 m, (s : ℝ)) ^ 2)

/-- Ordinary least squares intercept estimator for a 1-based demand sequence $q_1, \dots, q_m$
regressed on time indices $1, \dots, m$. -/
@[expose] noncomputable def linearDemandOlsIntercept (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((∑ s ∈ Finset.Icc 1 m, q s) - linearDemandOlsSlope q m * (∑ s ∈ Finset.Icc 1 m, (s : ℝ))) /
    (m : ℝ)

/-- Cumulative horizon-$T$ demand forecast formed at time $t$ by combining realized demand
$q_1, \dots, q_{t-1}$ with OLS linear-trend predictions over $s = t, \dots, T$. -/
@[expose] noncomputable def linearDemandForecast (T : ℕ) (q : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
    ∑ s ∈ Finset.Icc t T,
      (linearDemandOlsIntercept q (t - 1) + linearDemandOlsSlope q (t - 1) * (s : ℝ))

private lemma sum_Icc_cast (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, (s : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

private lemma sum_Icc_sq_cast (m : ℕ) :
    ∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    push_cast
    ring

/-- Closed-form expression for the 1-based OLS denominator:
$m \sum_{s=1}^m s^2 - \bigl(\sum_{s=1}^m s\bigr)^2 = \frac{m^2(m^2 - 1)}{12}$. -/
theorem linearDemandOlsDenom_eq (m : ℕ) :
    (m : ℝ) * (∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ 2) - (∑ s ∈ Finset.Icc 1 m, (s : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 12 := by
  rw [sum_Icc_sq_cast, sum_Icc_cast]
  ring

/-- Strict positivity of the 1-based OLS denominator whenever $m \ge 2$. -/
theorem linearDemandOlsDenom_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (m : ℝ) * (∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ 2) - (∑ s ∈ Finset.Icc 1 m, (s : ℝ)) ^ 2 := by
  rw [linearDemandOlsDenom_eq]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2 : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  positivity

private lemma sum_Icc_linearDemand (m : ℕ) (α β : ℝ) (ξ : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 m, linearDemand α β ξ s =
      (m : ℝ) * α + β * (∑ s ∈ Finset.Icc 1 m, (s : ℝ)) + ∑ s ∈ Finset.Icc 1 m, ξ s := by
  simp only [linearDemand, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]

private lemma sum_Icc_mul_linearDemand (m : ℕ) (α β : ℝ) (ξ : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 m, (s : ℝ) * linearDemand α β ξ s =
      α * (∑ s ∈ Finset.Icc 1 m, (s : ℝ)) + β * (∑ s ∈ Finset.Icc 1 m, (s : ℝ) ^ 2) +
        ∑ s ∈ Finset.Icc 1 m, (s : ℝ) * ξ s := by
  have hterm : ∀ s ∈ Finset.Icc 1 m,
      (s : ℝ) * linearDemand α β ξ s =
        α * (s : ℝ) + β * (s : ℝ) ^ 2 + (s : ℝ) * ξ s := by
    intro s _
    simp only [linearDemand]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_Icc_mul_sub_center (m : ℕ) (ξ : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 m, ξ s * ((s : ℝ) - ((m : ℝ) + 1) / 2) =
      (∑ s ∈ Finset.Icc 1 m, (s : ℝ) * ξ s) -
        (((m : ℝ) + 1) / 2) * (∑ s ∈ Finset.Icc 1 m, ξ s) := by
  have hsplit : ∀ s ∈ Finset.Icc 1 m,
      ξ s * ((s : ℝ) - ((m : ℝ) + 1) / 2) =
        (s : ℝ) * ξ s - (((m : ℝ) + 1) / 2) * ξ s := by
    intro s _
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Exact error representation of the 1-based OLS slope estimator under the linear-trend model:
$\hat{\beta}_m = \beta + \frac{12}{m(m+1)(m-1)} \sum_{s=1}^m \xi_s \bigl(s - \frac{m+1}{2}\bigr)$
for every $m \ge 2$. -/
theorem linearDemandOlsSlope_eq_add_error {m : ℕ} (hm : 2 ≤ m) (α β : ℝ) (ξ : ℕ → ℝ) :
    linearDemandOlsSlope (linearDemand α β ξ) m =
      β + (12 / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) - 1))) *
        ∑ s ∈ Finset.Icc 1 m, ξ s * ((s : ℝ) - ((m : ℝ) + 1) / 2) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hms1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [linearDemandOlsSlope, sum_Icc_mul_linearDemand, sum_Icc_linearDemand,
    linearDemandOlsDenom_eq, sum_Icc_sq_cast, sum_Icc_cast, sum_Icc_mul_sub_center]
  field_simp [hm0, hm1, hms1, hm2]
  ring

/-- Exact error representation of the 1-based OLS intercept estimator under the linear-trend
model: $\hat{\alpha}_m = \alpha + \frac{2}{m(m-1)} \sum_{s=1}^m \xi_s (2m + 1 - 3s)$ for every
$m \ge 2$. -/
theorem linearDemandOlsIntercept_eq_add_error {m : ℕ} (hm : 2 ≤ m) (α β : ℝ) (ξ : ℕ → ℝ) :
    linearDemandOlsIntercept (linearDemand α β ξ) m =
      α + (2 / ((m : ℝ) * ((m : ℝ) - 1))) *
        ∑ s ∈ Finset.Icc 1 m, ξ s * (2 * (m : ℝ) + 1 - 3 * (s : ℝ)) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hms1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hsum_int :
      ∑ s ∈ Finset.Icc 1 m, ξ s * (2 * (m : ℝ) + 1 - 3 * (s : ℝ)) =
        (2 * (m : ℝ) + 1) * (∑ s ∈ Finset.Icc 1 m, ξ s) -
          3 * (∑ s ∈ Finset.Icc 1 m, (s : ℝ) * ξ s) := by
    have hsplit : ∀ s ∈ Finset.Icc 1 m,
        ξ s * (2 * (m : ℝ) + 1 - 3 * (s : ℝ)) =
          (2 * (m : ℝ) + 1) * ξ s - 3 * ((s : ℝ) * ξ s) := by
      intro s _
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [linearDemandOlsIntercept, sum_Icc_linearDemand, linearDemandOlsSlope_eq_add_error hm,
    sum_Icc_cast, sum_Icc_mul_sub_center, hsum_int]
  field_simp [hm0, hm1, hms1]
  ring

private lemma sum_Icc_split {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 T, f s =
      (∑ s ∈ Finset.Icc 1 (t - 1), f s) + ∑ s ∈ Finset.Icc t T, f s := by
  have hunion : Finset.Icc 1 T = Finset.Icc 1 (t - 1) ∪ Finset.Icc t T := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (t - 1)) (Finset.Icc t T) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc] at hs1 hs2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Icc_tail_cast {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1) :
    ∑ s ∈ Finset.Icc t T, (s : ℝ) = ((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2 := by
  have hsplit := sum_Icc_split ht1 htT (fun s ↦ (s : ℝ))
  have hsub : ∑ s ∈ Finset.Icc t T, (s : ℝ) =
      (∑ s ∈ Finset.Icc 1 T, (s : ℝ)) - ∑ s ∈ Finset.Icc 1 (t - 1), (s : ℝ) := by
    linarith
  rw [hsub, sum_Icc_cast, sum_Icc_cast]
  have hcast1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht1]
    simp
  have hcast2 : ((T + 1 - t : ℕ) : ℝ) = (T : ℝ) + 1 - (t : ℝ) := by
    rw [Nat.cast_sub htT]
    push_cast
    ring
  rw [hcast1, hcast2]
  push_cast
  ring

/-- Exact decomposition of the cumulative linear-trend forecast error over horizon $T$ at time $t$
for $1 \le t \le T + 1$. -/
theorem linearDemandForecast_sub_sum_eq {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1)
    (α β : ℝ) (ξ : ℕ → ℝ) :
    linearDemandForecast T (linearDemand α β ξ) t -
        ∑ s ∈ Finset.Icc 1 T, linearDemand α β ξ s =
      ((T + 1 - t : ℕ) : ℝ) * (linearDemandOlsIntercept (linearDemand α β ξ) (t - 1) - α) +
        (((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2) *
          (linearDemandOlsSlope (linearDemand α β ξ) (t - 1) - β) -
        ∑ s ∈ Finset.Icc t T, ξ s := by
  set q := linearDemand α β ξ
  set αHat := linearDemandOlsIntercept q (t - 1)
  set βHat := linearDemandOlsSlope q (t - 1)
  rw [linearDemandForecast, sum_Icc_split ht1 htT q]
  have hdiff :
      (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
          (∑ s ∈ Finset.Icc t T, (αHat + βHat * (s : ℝ))) -
        ((∑ s ∈ Finset.Icc 1 (t - 1), q s) + ∑ s ∈ Finset.Icc t T, q s) =
        ∑ s ∈ Finset.Icc t T, ((αHat - α) + (βHat - β) * (s : ℝ) - ξ s) := by
    have hterm : ∀ s ∈ Finset.Icc t T,
        (αHat + βHat * (s : ℝ)) - q s = (αHat - α) + (βHat - β) * (s : ℝ) - ξ s := by
      intro s _
      simp only [q, linearDemand]
      ring
    rw [show (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
            (∑ s ∈ Finset.Icc t T, (αHat + βHat * (s : ℝ))) -
          ((∑ s ∈ Finset.Icc 1 (t - 1), q s) + ∑ s ∈ Finset.Icc t T, q s) =
          (∑ s ∈ Finset.Icc t T, (αHat + βHat * (s : ℝ))) - ∑ s ∈ Finset.Icc t T, q s by ring,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
  rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, ← Finset.mul_sum, sum_Icc_tail_cast ht1 htT]
  ring

/-- Triangle-inequality bound on the cumulative linear-trend forecast error over horizon $T$ at
time $t$ for $1 \le t \le T + 1$. -/
theorem linearDemandForecast_sub_sum_le {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1)
    (α β : ℝ) (ξ : ℕ → ℝ) :
    |linearDemandForecast T (linearDemand α β ξ) t -
        ∑ s ∈ Finset.Icc 1 T, linearDemand α β ξ s| ≤
      ((T + 1 - t : ℕ) : ℝ) * |linearDemandOlsIntercept (linearDemand α β ξ) (t - 1) - α| +
        (((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2) *
          |linearDemandOlsSlope (linearDemand α β ξ) (t - 1) - β| +
        |∑ s ∈ Finset.Icc t T, ξ s| := by
  rw [linearDemandForecast_sub_sum_eq ht1 htT]
  have h1 : 0 ≤ ((T + 1 - t : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2 := by positivity
  calc
    |((T + 1 - t : ℕ) : ℝ) * (linearDemandOlsIntercept (linearDemand α β ξ) (t - 1) - α) +
        (((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2) *
          (linearDemandOlsSlope (linearDemand α β ξ) (t - 1) - β) -
        ∑ s ∈ Finset.Icc t T, ξ s|
      ≤ |((T + 1 - t : ℕ) : ℝ) * (linearDemandOlsIntercept (linearDemand α β ξ) (t - 1) - α) +
          (((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2) *
            (linearDemandOlsSlope (linearDemand α β ξ) (t - 1) - β)| +
          |∑ s ∈ Finset.Icc t T, ξ s| := abs_sub _ _
    _ ≤ |((T + 1 - t : ℕ) : ℝ) * (linearDemandOlsIntercept (linearDemand α β ξ) (t - 1) - α)| +
          |(((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2) *
            (linearDemandOlsSlope (linearDemand α β ξ) (t - 1) - β)| +
          |∑ s ∈ Finset.Icc t T, ξ s| := by
        gcongr
        exact abs_add_le _ _
    _ = ((T + 1 - t : ℕ) : ℝ) * |linearDemandOlsIntercept (linearDemand α β ξ) (t - 1) - α| +
          (((T + 1 - t : ℕ) : ℝ) * ((T + t : ℕ) : ℝ) / 2) *
            |linearDemandOlsSlope (linearDemand α β ξ) (t - 1) - β| +
          |∑ s ∈ Finset.Icc t T, ξ s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]

/-- Exact recovery of cumulative linear-trend demand in the noiseless regime $\xi \equiv 0$ whenever
$3 \le t \le T + 1$. -/
theorem linearDemandForecast_eq_sum_of_zero_noise {T t : ℕ} (ht3 : 3 ≤ t) (htT : t ≤ T + 1)
    (α β : ℝ) :
    linearDemandForecast T (linearDemand α β (fun _ ↦ 0)) t =
      ∑ s ∈ Finset.Icc 1 T, linearDemand α β (fun _ ↦ 0) s := by
  have ht1 : 1 ≤ t := by omega
  have hm : 2 ≤ t - 1 := by omega
  have hdiff := linearDemandForecast_sub_sum_eq ht1 htT α β (fun _ ↦ 0)
  have hslope : linearDemandOlsSlope (linearDemand α β (fun _ ↦ 0)) (t - 1) = β := by
    rw [linearDemandOlsSlope_eq_add_error hm]
    simp
  have hint : linearDemandOlsIntercept (linearDemand α β (fun _ ↦ 0)) (t - 1) = α := by
    rw [linearDemandOlsIntercept_eq_add_error hm]
    simp
  rw [hslope, hint] at hdiff
  simp only [sub_self, mul_zero, add_zero, Finset.sum_const_zero] at hdiff
  linarith

end LinearDemand

section AR1Demand

/-- First-order autoregressive AR(1) demand sequence starting at $q_0$ with recursion
$q_{n+1} = \alpha + \beta q_n + \xi_{n+1}$. -/
@[expose] def ar1Demand (α β q₀ : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => q₀
  | n + 1 => α + β * ar1Demand α β q₀ ξ n + ξ (n + 1)

/-- Initial condition $q_0$ of `ar1Demand`. -/
@[simp, grind =]
theorem ar1Demand_zero (α β q₀ : ℝ) (ξ : ℕ → ℝ) :
    ar1Demand α β q₀ ξ 0 = q₀ := by
  rfl

/-- One-step recursion $q_{n+1} = \alpha + \beta q_n + \xi_{n+1}$ of `ar1Demand`. -/
@[simp, grind =]
theorem ar1Demand_succ (α β q₀ : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    ar1Demand α β q₀ ξ (n + 1) = α + β * ar1Demand α β q₀ ξ n + ξ (n + 1) := by
  rfl

/-- Shifted $k$-step unrolling of the AR(1) demand recursion from time $m$ to $m + k$, valid for
all $\beta \in \mathbb{R}$. -/
theorem ar1Demand_add_eq_sum (m k : ℕ) (α β q₀ : ℝ) (ξ : ℕ → ℝ) :
    ar1Demand α β q₀ ξ (m + k) =
      β ^ k * ar1Demand α β q₀ ξ m + α * (∑ j ∈ Finset.range k, β ^ j) +
        ∑ s ∈ Finset.Icc (m + 1) (m + k), β ^ (m + k - s) * ξ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega, ar1Demand_succ, ih]
    have hgeom : ∑ j ∈ Finset.range (k + 1), β ^ j =
        1 + β * ∑ j ∈ Finset.range k, β ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp only [pow_succ']
      ring
    have hnoise :
        ∑ s ∈ Finset.Icc (m + 1) (m + k + 1), β ^ (m + k + 1 - s) * ξ s =
          β * (∑ s ∈ Finset.Icc (m + 1) (m + k), β ^ (m + k - s) * ξ s) + ξ (m + k + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ m + k + 1), Finset.mul_sum]
      have hcongr : ∀ s ∈ Finset.Icc (m + 1) (m + k),
          β ^ (m + k + 1 - s) * ξ s = β * (β ^ (m + k - s) * ξ s) := by
        intro s hs
        simp only [Finset.mem_Icc] at hs
        have hexp : m + k + 1 - s = (m + k - s) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [Finset.sum_congr rfl hcongr, Nat.sub_self, pow_zero, one_mul]
    rw [hgeom, hnoise, pow_succ]
    ring

/-- Unrolling of the AR(1) demand recursion from time $0$ to $t$, valid for all
$\beta \in \mathbb{R}$. -/
theorem ar1Demand_eq_sum (t : ℕ) (α β q₀ : ℝ) (ξ : ℕ → ℝ) :
    ar1Demand α β q₀ ξ t =
      β ^ t * q₀ + α * (∑ j ∈ Finset.range t, β ^ j) +
        ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * ξ s := by
  simpa using ar1Demand_add_eq_sum 0 t α β q₀ ξ

/-- Closed-form unrolling of the AR(1) demand recursion from time $0$ to $t$ when
$\beta \ne 1$. -/
theorem ar1Demand_eq_closed_form (t : ℕ) {α β q₀ : ℝ} (hβ : β ≠ 1) (ξ : ℕ → ℝ) :
    ar1Demand α β q₀ ξ t =
      (α / (1 - β)) * (1 - β ^ t) + β ^ t * q₀ +
        ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * ξ s := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have hgeom : ∑ j ∈ Finset.range t, β ^ j = (1 - β ^ t) / (1 - β) := by
    rw [eq_div_iff h1β]
    exact geom_sum_mul_neg β t
  rw [ar1Demand_eq_sum, hgeom]
  ring

/-- Closed-form unrolling of the AR(1) demand recursion from time $1$ to $t \ge 1$ when
$\beta \ne 1$. -/
theorem ar1Demand_eq_closed_form_from_one {t : ℕ} (ht : 1 ≤ t) {α β q₀ : ℝ} (hβ : β ≠ 1)
    (ξ : ℕ → ℝ) :
    ar1Demand α β q₀ ξ t =
      (α / (1 - β)) * (1 - β ^ (t - 1)) + β ^ (t - 1) * ar1Demand α β q₀ ξ 1 +
        ∑ s ∈ Finset.Icc 2 t, β ^ (t - s) * ξ s := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have hgeom : ∑ j ∈ Finset.range (t - 1), β ^ j = (1 - β ^ (t - 1)) / (1 - β) := by
    rw [eq_div_iff h1β]
    exact geom_sum_mul_neg β (t - 1)
  have hadd := ar1Demand_add_eq_sum 1 (t - 1) α β q₀ ξ
  rw [show 1 + (t - 1) = t by omega, hgeom] at hadd
  rw [hadd]
  ring

private lemma sum_Icc_rev_range (t : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 t, f (t - s) = ∑ j ∈ Finset.range t, f j := by
  induction t generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ', Nat.sub_self]
    have hcongr : ∀ s ∈ Finset.Icc 1 k, f (k + 1 - s) = f ((k - s) + 1) := by
      intro s hs
      simp only [Finset.mem_Icc] at hs
      congr 1
      omega
    rw [Finset.sum_congr rfl hcongr, ih (fun j ↦ f (j + 1))]

/-- Closed-form sum of squared AR(1) impulse weights
$\sum_{s=1}^t (\beta^{t-s})^2 = \frac{1 - \beta^{2t}}{1 - \beta^2}$ whenever $\beta^2 \ne 1$. -/
theorem ar1Demand_sum_sq_weights (t : ℕ) {β : ℝ} (hβ : β ^ 2 ≠ 1) :
    ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2 = (1 - β ^ (2 * t)) / (1 - β ^ 2) := by
  have h1β : 1 - β ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have hrev : ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2 = ∑ j ∈ Finset.range t, (β ^ 2) ^ j := by
    refine Eq.trans ?_ (sum_Icc_rev_range t (fun j ↦ (β ^ 2) ^ j))
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hrev, eq_div_iff h1β, pow_mul]
  exact geom_sum_mul_neg (β ^ 2) t

/-- Two-dimensional AR(1) regression feature vector $z_s = (1, q_s)^\top \in \mathbb{R}^2$. -/
@[expose] def ar1FeatureVec (q : ℕ → ℝ) (s : ℕ) : Fin 2 → ℝ :=
  ![1, q s]

/-- Constant intercept coordinate of `ar1FeatureVec`. -/
@[simp, grind =]
theorem ar1FeatureVec_zero (q : ℕ → ℝ) (s : ℕ) :
    ar1FeatureVec q s 0 = 1 := by
  rfl

/-- Lagged demand coordinate of `ar1FeatureVec`. -/
@[simp, grind =]
theorem ar1FeatureVec_one (q : ℕ → ℝ) (s : ℕ) :
    ar1FeatureVec q s 1 = q s := by
  rfl

/-- Regularized $2 \times 2$ ridge regression Gram matrix
$V_m(\lambda) = \lambda I_2 + \sum_{s=1}^m z_{s-1} z_{s-1}^\top$. -/
@[expose] def ar1RidgeDesign (lam : ℝ) (q : ℕ → ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ∑ s ∈ Finset.Icc 1 m, Matrix.vecMulVec (ar1FeatureVec q (s - 1)) (ar1FeatureVec q (s - 1))

/-- Right-hand side vector $\sum_{s=1}^m q_s z_{s-1} \in \mathbb{R}^2$ of the AR(1) ridge
regression normal equations. -/
@[expose] def ar1RidgeRhs (q : ℕ → ℝ) (m : ℕ) : Fin 2 → ℝ :=
  ∑ s ∈ Finset.Icc 1 m, q s • ar1FeatureVec q (s - 1)

/-- First coordinate of `ar1RidgeRhs`. -/
@[simp]
theorem ar1RidgeRhs_zero (q : ℕ → ℝ) (m : ℕ) :
    ar1RidgeRhs q m 0 = ∑ s ∈ Finset.Icc 1 m, q s := by
  simp [ar1RidgeRhs]

/-- Second coordinate of `ar1RidgeRhs`. -/
@[simp]
theorem ar1RidgeRhs_one (q : ℕ → ℝ) (m : ℕ) :
    ar1RidgeRhs q m 1 = ∑ s ∈ Finset.Icc 1 m, q s * q (s - 1) := by
  simp [ar1RidgeRhs]

/-- Two-dimensional ridge regression estimator $(\hat{\alpha}, \hat{\beta})^\top =
V_m(\lambda)^{-1} \sum_{s=1}^m q_s z_{s-1}$ for the AR(1) demand model. -/
@[expose] noncomputable def ar1RidgeEst (lam : ℝ) (q : ℕ → ℝ) (m : ℕ) : Fin 2 → ℝ :=
  (ar1RidgeDesign lam q m)⁻¹.mulVec (ar1RidgeRhs q m)

/-- Explicit entry formulas for the $2 \times 2$ AR(1) ridge design matrix. -/
theorem ar1RidgeDesign_entries (lam : ℝ) (q : ℕ → ℝ) (m : ℕ) :
    ar1RidgeDesign lam q m 0 0 = lam + (m : ℝ) ∧
      ar1RidgeDesign lam q m 0 1 = ∑ s ∈ Finset.Icc 1 m, q (s - 1) ∧
      ar1RidgeDesign lam q m 1 0 = ∑ s ∈ Finset.Icc 1 m, q (s - 1) ∧
      ar1RidgeDesign lam q m 1 1 = lam + ∑ s ∈ Finset.Icc 1 m, q (s - 1) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ar1RidgeDesign, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]

/-- Symmetry of the $2 \times 2$ AR(1) ridge design matrix. -/
theorem ar1RidgeDesign_isSymm (lam : ℝ) (q : ℕ → ℝ) (m : ℕ) :
    (ar1RidgeDesign lam q m).IsSymm := by
  have ⟨_, h01, h10, _⟩ := ar1RidgeDesign_entries lam q m
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- Explicit Cauchy–Schwarz lower bound on the determinant of the AR(1) ridge design matrix. -/
theorem ar1RidgeDesign_det_ge (lam : ℝ) (q : ℕ → ℝ) (m : ℕ) :
    lam * (lam + (m : ℝ) + ∑ s ∈ Finset.Icc 1 m, q (s - 1) ^ 2) ≤
      (ar1RidgeDesign lam q m).det := by
  have ⟨h00, h01, h10, h11⟩ := ar1RidgeDesign_entries lam q m
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hcs : (∑ s ∈ Finset.Icc 1 m, q (s - 1)) ^ 2 ≤
      ((Finset.Icc 1 m).card : ℝ) * ∑ s ∈ Finset.Icc 1 m, q (s - 1) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.Icc 1 m).card : ℝ) = (m : ℝ) := by
    simp [Nat.card_Icc]
  rw [hcard] at hcs
  nlinarith

/-- Strict positivity of the determinant of the AR(1) ridge design matrix whenever
$\lambda > 0$. -/
theorem ar1RidgeDesign_det_pos {lam : ℝ} (hlam : 0 < lam) (q : ℕ → ℝ) (m : ℕ) :
    0 < (ar1RidgeDesign lam q m).det := by
  have hge := ar1RidgeDesign_det_ge lam q m
  have hsq : 0 ≤ ∑ s ∈ Finset.Icc 1 m, q (s - 1) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  nlinarith

/-- Exact quadratic-form decomposition of the $2 \times 2$ AR(1) ridge design matrix:
$v^\top V_m(\lambda) v = \lambda (v_0^2 + v_1^2) + \sum_{s=1}^m (v_0 + v_1 q_{s-1})^2$. -/
theorem ar1RidgeDesign_quadForm_eq (lam : ℝ) (q : ℕ → ℝ) (m : ℕ) (v : Fin 2 → ℝ) :
    dotProduct v ((ar1RidgeDesign lam q m).mulVec v) =
      lam * (v 0 ^ 2 + v 1 ^ 2) + ∑ s ∈ Finset.Icc 1 m, (v 0 + v 1 * q (s - 1)) ^ 2 := by
  have ⟨h00, h01, h10, h11⟩ := ar1RidgeDesign_entries lam q m
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
  have hexpand : ∑ s ∈ Finset.Icc 1 m, (v 0 + v 1 * q (s - 1)) ^ 2 =
      (m : ℝ) * v 0 ^ 2 + 2 * v 0 * v 1 * (∑ s ∈ Finset.Icc 1 m, q (s - 1)) +
        v 1 ^ 2 * (∑ s ∈ Finset.Icc 1 m, q (s - 1) ^ 2) := by
    have hterm : ∀ s ∈ Finset.Icc 1 m,
        (v 0 + v 1 * q (s - 1)) ^ 2 =
          v 0 ^ 2 + (2 * v 0 * v 1) * q (s - 1) + v 1 ^ 2 * q (s - 1) ^ 2 := by
      intro s _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand]
  ring

/-- The ridge estimator `ar1RidgeEst` solves the normal equations
$V_m(\lambda) \hat{\theta} = \sum_{s=1}^m q_s z_{s-1}$ whenever $\lambda > 0$. -/
theorem ar1RidgeDesign_mulVec_ar1RidgeEst {lam : ℝ} (hlam : 0 < lam) (q : ℕ → ℝ) (m : ℕ) :
    (ar1RidgeDesign lam q m).mulVec (ar1RidgeEst lam q m) = ar1RidgeRhs q m := by
  rw [ar1RidgeEst, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt (ar1RidgeDesign_det_pos hlam q m))),
    Matrix.one_mulVec]

/-- Cumulative horizon-$T$ AR(1) demand forecast at time $t$ constructed from realized demand
$q_1, \dots, q_{t-1}$ and $k$-step ahead AR(1) forecasts from $q_{t-1}$ using estimated parameters
$(\hat{\alpha}, \hat{\beta})$. -/
@[expose] def ar1DemandForecast (T : ℕ) (αHat βHat : ℝ) (q : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
    ∑ k ∈ Finset.Icc 1 (T + 1 - t), (βHat ^ k * q (t - 1) + αHat * ∑ j ∈ Finset.range k, βHat ^ j)

private lemma sum_Icc_pow (N : ℕ) {β : ℝ} (hβ : β ≠ 1) :
    ∑ k ∈ Finset.Icc 1 N, β ^ k = (β - β ^ (N + 1)) / (1 - β) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, pow_succ]
    field_simp [h1β]
    ring

/-- Closed-form evaluation of `ar1DemandForecast` whenever $\hat{\beta} \ne 1$. -/
theorem ar1DemandForecast_eq_of_ne_one (T : ℕ) (αHat : ℝ) {βHat : ℝ} (hβ : βHat ≠ 1)
    (q : ℕ → ℝ) (t : ℕ) :
    ar1DemandForecast T αHat βHat q t =
      (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
        q (t - 1) * ((βHat - βHat ^ (T + 1 - t + 1)) / (1 - βHat)) +
        (αHat / (1 - βHat)) *
          (((T + 1 - t : ℕ) : ℝ) - (βHat - βHat ^ (T + 1 - t + 1)) / (1 - βHat)) := by
  have h1β : 1 - βHat ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  rw [ar1DemandForecast]
  set N := T + 1 - t
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hinner : ∀ k ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.range k, βHat ^ j = (1 - βHat ^ k) * (1 - βHat)⁻¹ := by
    intro k _
    rw [← div_eq_mul_inv, eq_div_iff h1β]
    exact geom_sum_mul_neg βHat k
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
    sum_Icc_pow N hβ]
  field_simp [h1β]
  ring

/-- Closed-form evaluation of `ar1DemandForecast` at the unit root $\hat{\beta} = 1$. -/
theorem ar1DemandForecast_eq_of_eq_one (T : ℕ) (αHat : ℝ) (q : ℕ → ℝ) (t : ℕ) :
    ar1DemandForecast T αHat 1 q t =
      (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
        ((T + 1 - t : ℕ) : ℝ) * q (t - 1) +
        αHat * (((T + 1 - t : ℕ) : ℝ) * (((T + 1 - t : ℕ) : ℝ) + 1) / 2) := by
  rw [ar1DemandForecast]
  set N := T + 1 - t
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib, Nat.card_Icc, Nat.add_sub_cancel, ← Finset.mul_sum, sum_Icc_cast]
  ring

/-- Boundary evaluation of `ar1DemandForecast` once the forecast time reaches or exceeds $T + 1$. -/
theorem ar1DemandForecast_of_horizon_le {T t : ℕ} (ht : T + 1 ≤ t) (αHat βHat : ℝ) (q : ℕ → ℝ) :
    ar1DemandForecast T αHat βHat q t = ∑ s ∈ Finset.Icc 1 (t - 1), q s := by
  rw [ar1DemandForecast, show T + 1 - t = 0 by omega]
  simp

/-- Exact error identity for `ar1DemandForecast` at the true AR(1) parameters $(\alpha, \beta)$
for $1 \le t \le T + 1$. -/
theorem ar1DemandForecast_sub_sum_eq {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1)
    (α β q₀ : ℝ) (ξ : ℕ → ℝ) :
    ar1DemandForecast T α β (ar1Demand α β q₀ ξ) t -
        ∑ s ∈ Finset.Icc 1 T, ar1Demand α β q₀ ξ s =
      - ∑ k ∈ Finset.Icc 1 (T + 1 - t),
          ∑ s ∈ Finset.Icc t (t - 1 + k), β ^ (t - 1 + k - s) * ξ s := by
  set q := ar1Demand α β q₀ ξ
  rw [ar1DemandForecast, sum_Icc_split ht1 htT q]
  have hreindex :
      ∑ s ∈ Finset.Icc t T, q s =
        ∑ k ∈ Finset.Icc 1 (T + 1 - t), q (t - 1 + k) := by
    refine Finset.sum_bij (fun s _ ↦ s + 1 - t) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_Icc] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨t - 1 + k, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      congr 1
      omega
  rw [hreindex]
  have hcancel :
      (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
          (∑ k ∈ Finset.Icc 1 (T + 1 - t),
            (β ^ k * q (t - 1) + α * ∑ j ∈ Finset.range k, β ^ j)) -
        ((∑ s ∈ Finset.Icc 1 (t - 1), q s) +
          ∑ k ∈ Finset.Icc 1 (T + 1 - t), q (t - 1 + k)) =
        ∑ k ∈ Finset.Icc 1 (T + 1 - t),
          ((β ^ k * q (t - 1) + α * ∑ j ∈ Finset.range k, β ^ j) - q (t - 1 + k)) := by
    rw [show (∑ s ∈ Finset.Icc 1 (t - 1), q s) +
            (∑ k ∈ Finset.Icc 1 (T + 1 - t),
              (β ^ k * q (t - 1) + α * ∑ j ∈ Finset.range k, β ^ j)) -
          ((∑ s ∈ Finset.Icc 1 (t - 1), q s) +
            ∑ k ∈ Finset.Icc 1 (T + 1 - t), q (t - 1 + k)) =
          (∑ k ∈ Finset.Icc 1 (T + 1 - t),
            (β ^ k * q (t - 1) + α * ∑ j ∈ Finset.range k, β ^ j)) -
            ∑ k ∈ Finset.Icc 1 (T + 1 - t), q (t - 1 + k) by ring,
      ← Finset.sum_sub_distrib]
  rw [hcancel]
  have hterm : ∀ k ∈ Finset.Icc 1 (T + 1 - t),
      (β ^ k * q (t - 1) + α * ∑ j ∈ Finset.range k, β ^ j) - q (t - 1 + k) =
        - ∑ s ∈ Finset.Icc t (t - 1 + k), β ^ (t - 1 + k - s) * ξ s := by
    intro k _
    have hexp := ar1Demand_add_eq_sum (t - 1) k α β q₀ ξ
    rw [show t - 1 + 1 = t by omega] at hexp
    change (β ^ k * q (t - 1) + α * ∑ j ∈ Finset.range k, β ^ j) -
      ar1Demand α β q₀ ξ (t - 1 + k) = _
    rw [hexp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]

/-- Exact recovery of cumulative AR(1) demand in the noiseless regime $\xi \equiv 0$ whenever
$1 \le t \le T + 1$, valid for all $\alpha, \beta, q_0 \in \mathbb{R}$. -/
theorem ar1DemandForecast_eq_sum_of_zero_noise {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T + 1)
    (α β q₀ : ℝ) :
    ar1DemandForecast T α β (ar1Demand α β q₀ (fun _ ↦ 0)) t =
      ∑ s ∈ Finset.Icc 1 T, ar1Demand α β q₀ (fun _ ↦ 0) s := by
  have hdiff := ar1DemandForecast_sub_sum_eq ht1 htT α β q₀ (fun _ ↦ 0)
  simp only [mul_zero, Finset.sum_const_zero, neg_zero] at hdiff
  linarith

end AR1Demand

example :
    linearDemandForecast 6 (linearDemand 2 (1 / 2) (fun _ ↦ 0)) 4 =
      ∑ s ∈ Finset.Icc 1 6, linearDemand 2 (1 / 2) (fun _ ↦ 0) s ∧
    ar1DemandForecast 6 2 (1 / 2) (ar1Demand 2 (1 / 2) 1 (fun _ ↦ 0)) 4 =
      ∑ s ∈ Finset.Icc 1 6, ar1Demand 2 (1 / 2) 1 (fun _ ↦ 0) s :=
  ⟨linearDemandForecast_eq_sum_of_zero_noise (by omega) (by omega) 2 (1 / 2),
    ar1DemandForecast_eq_sum_of_zero_noise (by omega) (by omega) 2 (1 / 2) 1⟩

example (αHat βHat : ℝ) (q : ℕ → ℝ) :
    ar1DemandForecast 5 αHat βHat q 6 = ∑ s ∈ Finset.Icc 1 5, q s :=
  ar1DemandForecast_of_horizon_le (by omega) αHat βHat q

example (α q₀ : ℝ) :
    ar1DemandForecast 6 α 1 (ar1Demand α 1 q₀ (fun _ ↦ 0)) 4 =
      ∑ s ∈ Finset.Icc 1 6, ar1Demand α 1 q₀ (fun _ ↦ 0) s :=
  ar1DemandForecast_eq_sum_of_zero_noise (by omega) (by omega) α 1 q₀

end PaperLib.Statistics.TimeSeries
