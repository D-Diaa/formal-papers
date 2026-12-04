/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Archimedean Kudla Green Kernel, Exponential-Integral Bounds, and Exponential Tail Decay

This module develops the classical analytic theory of the exponential integral
`E₁(t) = ∫_{1}^{∞} e^{-t u} / u du` (`t > 0`) arising as the archimedean Kudla Green kernel
`E₁(4π m y)` in arithmetic intersection theory on unitary and orthogonal Shimura varieties,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integrability, shifted representation, and differentiation**: For every `t > 0`, the kernel
   integrand `u ↦ exp (-(t * u)) / u` is Lebesgue integrable on `Set.Ioi 1`; change of variables
   yields `expIntegralOne t = ∫ v in Set.Ioi t, exp (-v) / v`, exact interval-difference identity
   `expIntegralOne s - expIntegralOne t = ∫ v in Set.Ioc s t, exp (-v) / v` (`0 < s ≤ t`),
   strict antitonicity on `Set.Ioi 0`, and derivative `-(exp (-t) / t)`.
2. **Classical two-sided exponential-integral sandwich and asymptotics**: Combining
   `u ≤ exp (u - 1)` with `1 ≤ u` on `(1, ∞)` proves the sharp two-sided bounds
   `exp (-t) / (t + 1) ≤ expIntegralOne t ≤ exp (-t) / t` for all `t > 0`, yielding strict
   positivity `0 < expIntegralOne t` and the exact large-argument asymptotic
   `t * exp t * expIntegralOne t → 1` as `t → ∞`.
3. **Archimedean Kudla Green tail decay**: For any real sequence `a : ℕ → ℝ` of polynomial growth
   `|a m| ≤ C * m ^ r` (`m ≥ 1`), the archimedean Green tail
   `∑' m : ℕ, a (m + 1) * expIntegralOne (4 * π * (m + 1) * y)` is summable for every `y > 0`,
   satisfies an explicit uniform bound `(C / (2 * π)) * (exp (-(4 * π * y)) / y)` for
   `y ≥ (r + 1) * log 2 / (4 * π)`, and obeys `O(exp (-(4 * π * y)) / y)` decay as `y → ∞`.
4. **Closed numerical evaluations**: Explicit `0`-binder exponential and rational brackets for
   `expIntegralOne 1` and `expIntegralOne 2`.

## Main definitions

* `expIntegralOne`: the classical exponential integral
  `E₁(t) = ∫ u in Set.Ioi 1, exp (-(t * u)) / u`.
* `archimedeanGreenTail`: the Kudla archimedean Green series
  `∑' m : ℕ, a (m + 1) * expIntegralOne (4 * Real.pi * (m + 1) * y)`.

## Main results

* `integrableOn_expIntegralOne_integrand`, `expIntegralOne_eq_integral_Ioi`,
  `expIntegralOne_sub_eq_integral_Ioc`, `hasDerivAt_expIntegralOne`: integrability, shifted
  representation, interval-difference formula, and derivative of `E₁`.
* `expIntegralOne_sandwich`, `expIntegralOne_pos`, `expIntegralOne_strictAntiOn`,
  `tendsto_mul_exp_mul_expIntegralOne`: two-sided exponential-integral sandwich, strict positivity,
  strict antitonicity, and large-argument asymptotic `E₁(t) ~ e^{-t} / t`.
* `summable_archimedeanGreenTail`, `abs_archimedeanGreenTail_le_of_ge`,
  `isBigO_archimedeanGreenTail`: summability and explicit `O(exp (-(4 * π * y)) / y)` tail decay
  for polynomially bounded Fourier coefficients.
* `expIntegralOne_one_exp_bounds`, `expIntegralOne_one_rat_bounds`,
  `expIntegralOne_two_exp_bounds`, `expIntegralOne_two_rat_bounds`: closed `0`-binder numerical
  brackets at `t = 1` and `t = 2`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, Applied Mathematics
  Series **55**, National Bureau of Standards (1964), §5.1.

## Tags

exponential integral, Kudla Green function, archimedean height, Shimura variety, exponential decay
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight

/-! ### 1. Exponential Integral `E₁(t)`: Integrability, Representation, and Sandwich Bounds -/

section ExponentialIntegral

/-- Classical exponential integral / archimedean Kudla Green kernel
`E₁(t) = ∫_{1}^{∞} exp (-(t * u)) / u du` for `t > 0`. -/
@[expose]
def expIntegralOne (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), Real.exp (-(t * u)) / u

/-- The exponential-integral kernel `u ↦ exp (-(t * u)) / u` is Lebesgue integrable on `(1, ∞)`
for every `t > 0`. -/
theorem integrableOn_expIntegralOne_integrand {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(t * u)) / u) (Set.Ioi 1) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp ((-t) * u)) (Set.Ioi 1) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 1
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (-(t * u)) / u) (Set.Ioi 1) := by
    refine ContinuousOn.div ?_ continuousOn_id fun u hu ↦ by linarith [mem_Ioi.mp hu]
    fun_prop
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : (1 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_mul]
  exact div_le_self (Real.exp_pos _).le hu1.le

/-- Non-negativity of `expIntegralOne t` for all real `t`. -/
theorem expIntegralOne_nonneg (t : ℝ) : 0 ≤ expIntegralOne t := by
  refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : (0 : ℝ) < u := by linarith [mem_Ioi.mp hu]
  positivity

/-- Classical upper bound `E₁(t) ≤ exp (-t) / t` for every `t > 0`. -/
theorem expIntegralOne_le_exp_div {t : ℝ} (ht : 0 < t) :
    expIntegralOne t ≤ Real.exp (-t) / t := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp ((-t) * u)) (Set.Ioi 1) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 1
  have hle : expIntegralOne t ≤ ∫ u in Set.Ioi (1 : ℝ), Real.exp ((-t) * u) := by
    refine setIntegral_mono_on (integrableOn_expIntegralOne_integrand ht) hdom
      measurableSet_Ioi fun u hu ↦ ?_
    have hu1 : (1 : ℝ) < u := hu
    rw [neg_mul]
    exact div_le_self (Real.exp_pos _).le hu1.le
  calc
    expIntegralOne t ≤ ∫ u in Set.Ioi (1 : ℝ), Real.exp ((-t) * u) := hle
    _ = -Real.exp ((-t) * 1) / (-t) := integral_exp_mul_Ioi (neg_lt_zero.mpr ht) 1
    _ = Real.exp (-t) / t := by rw [mul_one, neg_div_neg_eq]

/-- Classical lower bound `exp (-t) / (t + 1) ≤ E₁(t)` for every `t > 0`. -/
theorem exp_div_add_one_le_expIntegralOne {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) / (t + 1) ≤ expIntegralOne t := by
  have hneg : -(t + 1) < 0 := by linarith
  have hlow_int : IntegrableOn (fun u : ℝ ↦ Real.exp 1 * Real.exp ((-(t + 1)) * u)) (Set.Ioi 1) :=
    (integrableOn_exp_mul_Ioi hneg 1).const_mul (Real.exp 1)
  have hle :
      ∫ u in Set.Ioi (1 : ℝ), Real.exp 1 * Real.exp ((-(t + 1)) * u) ≤ expIntegralOne t := by
    refine setIntegral_mono_on hlow_int (integrableOn_expIntegralOne_integrand ht)
      measurableSet_Ioi fun u hu ↦ ?_
    have hu1 : (1 : ℝ) < u := hu
    have hu_pos : (0 : ℝ) < u := by linarith
    have hexp_u : u ≤ Real.exp (u - 1) := by
      have h := Real.add_one_le_exp (u - 1)
      linarith
    have hinv : Real.exp (1 - u) ≤ 1 / u := by
      rw [one_div, show (1 : ℝ) - u = -(u - 1) by ring, Real.exp_neg]
      exact inv_anti₀ hu_pos hexp_u
    calc
      Real.exp 1 * Real.exp ((-(t + 1)) * u)
          = Real.exp (-(t * u)) * Real.exp (1 - u) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
      _ ≤ Real.exp (-(t * u)) * (1 / u) :=
            mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
      _ = Real.exp (-(t * u)) / u := by rw [mul_one_div]
  have heval :
      ∫ u in Set.Ioi (1 : ℝ), Real.exp 1 * Real.exp ((-(t + 1)) * u) =
        Real.exp (-t) / (t + 1) := by
    rw [integral_const_mul, integral_exp_mul_Ioi hneg 1, mul_one, neg_div_neg_eq,
      ← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

/-- Classical two-sided exponential-integral sandwich
`exp (-t) / (t + 1) ≤ E₁(t) ≤ exp (-t) / t` for every `t > 0`. -/
theorem expIntegralOne_sandwich {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) / (t + 1) ≤ expIntegralOne t ∧ expIntegralOne t ≤ Real.exp (-t) / t :=
  ⟨exp_div_add_one_le_expIntegralOne ht, expIntegralOne_le_exp_div ht⟩

/-- Strict positivity `0 < E₁(t)` for every `t > 0`. -/
theorem expIntegralOne_pos {t : ℝ} (ht : 0 < t) : 0 < expIntegralOne t :=
  lt_of_lt_of_le (by positivity) (exp_div_add_one_le_expIntegralOne ht)

/-- Shifted integral representation `E₁(t) = ∫_{t}^{∞} exp (-v) / v dv` for every `t > 0`. -/
theorem expIntegralOne_eq_integral_Ioi {t : ℝ} (ht : 0 < t) :
    expIntegralOne t = ∫ v in Set.Ioi t, Real.exp (-v) / v := by
  have hcomp :=
    integral_comp_mul_left_Ioi' (fun v : ℝ ↦ Real.exp (-v) / v) (1 : ℝ) ht
  rw [mul_one, smul_eq_mul, ← integral_const_mul] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  field_simp [ht.ne']

/-- Integrability of `v ↦ exp (-v) / v` on `Set.Ioi t` for every `t > 0`. -/
theorem integrableOn_exp_neg_div_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Set.Ioi t) := by
  have hdom : IntegrableOn (fun v : ℝ ↦ Real.exp ((-1 : ℝ) * v) / t) (Set.Ioi t) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t).div_const t
  have hcont : ContinuousOn (fun v : ℝ ↦ Real.exp (-v) / v) (Set.Ioi t) := by
    refine ContinuousOn.div ?_ continuousOn_id fun v hv ↦ by linarith [mem_Ioi.mp hv]
    fun_prop
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := lt_trans ht hv
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_one_mul]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht hv.le

/-- Exact interval-difference formula `E₁(s) - E₁(t) = ∫ v in Set.Ioc s t, exp (-v) / v`
for `0 < s ≤ t`. -/
theorem expIntegralOne_sub_eq_integral_Ioc {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    expIntegralOne s - expIntegralOne t = ∫ v in Set.Ioc s t, Real.exp (-v) / v := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [expIntegralOne_eq_integral_Ioi hs, expIntegralOne_eq_integral_Ioi ht]
  have hunion : Set.Ioi s = Set.Ioc s t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi hst).symm
  have hdisj : Disjoint (Set.Ioc s t) (Set.Ioi t) := Set.Ioc_disjoint_Ioi_same
  have hint_ioc : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Set.Ioc s t) :=
    (integrableOn_exp_neg_div_Ioi hs).mono_set Set.Ioc_subset_Ioi_self
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_ioc
    (integrableOn_exp_neg_div_Ioi ht)]
  ring

/-- Quantitative two-sided increment bound for `E₁(s) - E₁(t)` (`0 < s ≤ t`). -/
theorem expIntegralOne_sub_bounds {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t - s) * (Real.exp (-t) / t) ≤ expIntegralOne s - expIntegralOne t ∧
      expIntegralOne s - expIntegralOne t ≤ (t - s) * (Real.exp (-s) / s) := by
  have hint_ioc : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Set.Ioc s t) :=
    (integrableOn_exp_neg_div_Ioi hs).mono_set Set.Ioc_subset_Ioi_self
  have hvol : volume.real (Set.Ioc s t) = t - s := by
    rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  rw [expIntegralOne_sub_eq_integral_Ioc hs hst]
  constructor
  · have hlow :
        ∫ _ in Set.Ioc s t, (Real.exp (-t) / t) ≤ ∫ v in Set.Ioc s t, Real.exp (-v) / v := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_ioc
        measurableSet_Ioc fun v hv ↦ ?_
      have hv_pos : 0 < v := lt_trans hs hv.1
      exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hv.2)) hv_pos hv.2
    rw [setIntegral_const, smul_eq_mul, hvol] at hlow
    exact hlow
  · have hup :
        ∫ v in Set.Ioc s t, Real.exp (-v) / v ≤ ∫ _ in Set.Ioc s t, (Real.exp (-s) / s) := by
      refine setIntegral_mono_on hint_ioc (integrableOn_const (by simp))
        measurableSet_Ioc fun v hv ↦ ?_
      exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hv.1.le)) hs hv.1.le
    rw [setIntegral_const, smul_eq_mul, hvol] at hup
    exact hup

/-- Strict antitonicity `E₁(t) < E₁(s)` for `0 < s < t`. -/
theorem expIntegralOne_lt_expIntegralOne {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    expIntegralOne t < expIntegralOne s := by
  have ht : 0 < t := lt_trans hs hst
  have hgap := (expIntegralOne_sub_bounds hs hst.le).1
  have hpos : 0 < (t - s) * (Real.exp (-t) / t) := by
    have : 0 < t - s := sub_pos.mpr hst
    positivity
  linarith

/-- `expIntegralOne` is strictly antitone on `(0, ∞)`. -/
theorem expIntegralOne_strictAntiOn : StrictAntiOn expIntegralOne (Set.Ioi 0) :=
  fun _ hs _ _ hst ↦ expIntegralOne_lt_expIntegralOne hs hst

/-- Derivative of the exponential integral: `d/dt E₁(t) = -exp (-t) / t` for every `t > 0`. -/
theorem hasDerivAt_expIntegralOne {t : ℝ} (ht : 0 < t) :
    HasDerivAt expIntegralOne (-(Real.exp (-t) / t)) t := by
  let a : ℝ := t / 2
  have ha : 0 < a := by positivity
  have hcont : ContinuousOn (fun v : ℝ ↦ Real.exp (-v) / v) (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_id fun v hv ↦ (mem_Ioi.mp hv).ne'
    fun_prop
  have hftc :
      HasDerivAt (fun x : ℝ ↦ ∫ v in a..x, Real.exp (-v) / v) (Real.exp (-t) / t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hcont.mono ?_).intervalIntegrable_of_Icc (by dsimp [a]; linarith)
      intro v hv
      exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha hv.1)
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.div
        measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hcont.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hneg :
      HasDerivAt (fun x : ℝ ↦ expIntegralOne a - ∫ v in a..x, Real.exp (-v) / v)
        (-(Real.exp (-t) / t)) t := by
    convert (hasDerivAt_const t (expIntegralOne a)).sub hftc using 1
    ring
  refine hneg.congr_of_eventuallyEq ?_
  have hmem : Set.Ioi a ∈ 𝓝 t := isOpen_Ioi.mem_nhds (show a < t by dsimp [a]; linarith)
  filter_upwards [hmem] with x hx
  have hax : a ≤ x := (mem_Ioi.mp hx).le
  have hsub := expIntegralOne_sub_eq_integral_Ioc ha hax
  rw [← intervalIntegral.integral_of_le hax] at hsub
  linarith

/-- Leading large-argument asymptotic `t * exp t * E₁(t) → 1` as `t → ∞`. -/
theorem tendsto_mul_exp_mul_expIntegralOne :
    Tendsto (fun t : ℝ ↦ t * Real.exp t * expIntegralOne t) atTop (𝓝 1) := by
  have hlow : ∀ᶠ t : ℝ in atTop, t / (t + 1) ≤ t * Real.exp t * expIntegralOne t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := (expIntegralOne_sandwich ht).1
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t * Real.exp t)
    have hsimp : t * Real.exp t * (Real.exp (-t) / (t + 1)) = t / (t + 1) := by
      rw [mul_div_assoc', mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hup : ∀ᶠ t : ℝ in atTop, t * Real.exp t * expIntegralOne t ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := (expIntegralOne_sandwich ht).2
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t * Real.exp t)
    have hsimp : t * Real.exp t * (Real.exp (-t) / t) = 1 := by
      rw [mul_div_assoc', mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
        div_self ht.ne']
    linarith
  have htend_low : Tendsto (fun t : ℝ ↦ t / (t + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - 1 / (t + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht1 : t + 1 ≠ 0 := by linarith
    field_simp [ht1]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlow hup

end ExponentialIntegral

/-! ### 2. Archimedean Kudla Green Tail Summability and Exponential Decay -/

section ArchimedeanGreenTail

/-- Archimedean Kudla Green tail `∑_{m=1}^{∞} a(m) E₁(4π m y)` indexed over `m : ℕ` as `m + 1`. -/
@[expose]
def archimedeanGreenTail (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' m : ℕ, a (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)

/-- Vanishing of `archimedeanGreenTail` for the zero coefficient sequence. -/
@[simp]
theorem archimedeanGreenTail_zero (y : ℝ) : archimedeanGreenTail 0 y = 0 := by
  simp [archimedeanGreenTail]

/-- Scaling linearity of `archimedeanGreenTail` in the coefficient sequence. -/
theorem archimedeanGreenTail_smul (c : ℝ) (a : ℕ → ℝ) (y : ℝ) :
    archimedeanGreenTail (fun m ↦ c * a m) y = c * archimedeanGreenTail a y := by
  simp only [archimedeanGreenTail, mul_assoc, tsum_mul_left]

private theorem nat_succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Summability of the archimedean Kudla Green tail for every `y > 0` whenever `a` has polynomial
growth `|a m| ≤ C * m ^ r` (`m ≥ 1`). -/
theorem summable_archimedeanGreenTail {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ ↦ a (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) := by
  have hc_pos : 0 < 4 * Real.pi * y := mul_pos (mul_pos (by norm_num) Real.pi_pos) hy
  set q : ℝ := Real.exp (-(4 * Real.pi * y))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hC : 0 ≤ C := by
    have h1 := ha 1 le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (abs_nonneg _) h1
  have hdom_shift : Summable (fun n : ℕ ↦ (n : ℝ) ^ r * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one r (by rw [Real.norm_of_nonneg hq_pos.le]; exact hq_lt)
  have hdom :
      Summable (fun m : ℕ ↦
        (C / (4 * Real.pi * y)) * (((m + 1 : ℕ) : ℝ) ^ r * q ^ (m + 1))) :=
    ((summable_nat_add_iff 1).mpr hdom_shift).mul_left (C / (4 * Real.pi * y))
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  have ht_pos : 0 < 4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) hy
  have he1_pos : 0 < expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) :=
    expIntegralOne_pos ht_pos
  have he1_le :
      expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) ≤
        q ^ (m + 1) / (4 * Real.pi * y) := by
    have hup := expIntegralOne_le_exp_div ht_pos
    have hexp :
        Real.exp (-(4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) = q ^ (m + 1) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp] at hup
    calc
      expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)
          ≤ q ^ (m + 1) / (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) := hup
      _ ≤ q ^ (m + 1) / (4 * Real.pi * y) := by
            refine div_le_div_of_nonneg_left (by positivity) hc_pos ?_
            have : 4 * Real.pi * y * 1 ≤ 4 * Real.pi * y * ((m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ge1 hc_pos.le
            linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos he1_pos]
  calc
    |a (m + 1)| * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)
        ≤ (C * ((m + 1 : ℕ) : ℝ) ^ r) * (q ^ (m + 1) / (4 * Real.pi * y)) :=
          mul_le_mul (ha (m + 1) hm1) he1_le he1_pos.le (by positivity)
    _ = (C / (4 * Real.pi * y)) * (((m + 1 : ℕ) : ℝ) ^ r * q ^ (m + 1)) := by ring

/-- Explicit uniform exponential decay bound for the archimedean Kudla Green tail once
`y ≥ (r + 1) * log 2 / (4 * π)`. -/
theorem abs_archimedeanGreenTail_le_of_ge {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) {y : ℝ}
    (hy_ge : ((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi) ≤ y) :
    |archimedeanGreenTail a y| ≤ (C / (2 * Real.pi)) * (Real.exp (-(4 * Real.pi * y)) / y) := by
  have hy : 0 < y :=
    lt_of_lt_of_le (div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num)))
      (mul_pos (by norm_num) Real.pi_pos)) hy_ge
  have hc_pos : 0 < 4 * Real.pi * y := mul_pos (mul_pos (by norm_num) Real.pi_pos) hy
  have hC : 0 ≤ C := by
    have h1 := ha 1 le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (abs_nonneg _) h1
  set q : ℝ := Real.exp (-(4 * Real.pi * y))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_bound : (2 : ℝ) ^ r * q ≤ (1 / 2 : ℝ) := by
    have hmul : ((r + 1 : ℕ) : ℝ) * Real.log 2 ≤ 4 * Real.pi * y := by
      linarith [(div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)).mp hy_ge]
    have hq_le : q ≤ ((2 : ℝ) ^ (r + 1))⁻¹ := by
      dsimp [q]
      have h1 : Real.exp (-(4 * Real.pi * y)) ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) * Real.log 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg hmul)
      have h2 : Real.exp (-(((r + 1 : ℕ) : ℝ) * Real.log 2)) = ((2 : ℝ) ^ (r + 1))⁻¹ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpow : (2 : ℝ) ^ r * ((2 : ℝ) ^ (r + 1))⁻¹ = (1 / 2 : ℝ) := by
      rw [pow_succ, ← div_eq_mul_inv]
      field_simp
    calc
      (2 : ℝ) ^ r * q ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ (r + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = (1 / 2 : ℝ) := hpow
  have hgeom_sum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom_sum :
      Summable (fun m : ℕ ↦ (C * q / (4 * Real.pi * y)) * (1 / 2 : ℝ) ^ m) :=
    hgeom_sum.mul_left _
  have hterm :
      ∀ m : ℕ,
        ‖a (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)‖ ≤
          (C * q / (4 * Real.pi * y)) * (1 / 2 : ℝ) ^ m := by
    intro m
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have ht_pos : 0 < 4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) hy
    have he1_pos : 0 < expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) :=
      expIntegralOne_pos ht_pos
    have he1_le :
        expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) ≤
          q * q ^ m / (4 * Real.pi * y) := by
      have hup := expIntegralOne_le_exp_div ht_pos
      have hexp :
          Real.exp (-(4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) = q * q ^ m := by
        dsimp [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp] at hup
      calc
        expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)
            ≤ q * q ^ m / (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y) := hup
        _ ≤ q * q ^ m / (4 * Real.pi * y) := by
              refine div_le_div_of_nonneg_left (mul_nonneg hq_nn (pow_nonneg hq_nn m)) hc_pos ?_
              have : 4 * Real.pi * y * 1 ≤ 4 * Real.pi * y * ((m + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hm_ge1 hc_pos.le
              linarith
    have hm_pow : ((m + 1 : ℕ) : ℝ) ^ r * q ^ m ≤ (1 / 2 : ℝ) ^ m := by
      have hbase : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_succ_le_two_pow m
      have hpow_le : ((m + 1 : ℕ) : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ m := by
        calc
          ((m + 1 : ℕ) : ℝ) ^ r ≤ ((2 : ℝ) ^ m) ^ r := by gcongr
          _ = ((2 : ℝ) ^ r) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      calc
        ((m + 1 : ℕ) : ℝ) ^ r * q ^ m ≤ ((2 : ℝ) ^ r) ^ m * q ^ m :=
          mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hq_nn m)
        _ = ((2 : ℝ) ^ r * q) ^ m := by rw [mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (by positivity) hq_nn) hq_bound m
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos he1_pos]
    calc
      |a (m + 1)| * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)
          ≤ (C * ((m + 1 : ℕ) : ℝ) ^ r) * (q * q ^ m / (4 * Real.pi * y)) :=
            mul_le_mul (ha (m + 1) hm1) he1_le he1_pos.le (by positivity)
      _ = (C * q / (4 * Real.pi * y)) * (((m + 1 : ℕ) : ℝ) ^ r * q ^ m) := by ring
      _ ≤ (C * q / (4 * Real.pi * y)) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hm_pow
              (div_nonneg (mul_nonneg hC hq_nn) hc_pos.le)
  have htsum_norm :
      |archimedeanGreenTail a y| ≤
        ∑' m : ℕ, (C * q / (4 * Real.pi * y)) * (1 / 2 : ℝ) ^ m := by
    rw [← Real.norm_eq_abs, archimedeanGreenTail]
    exact norm_tsum_le_tsum_norm (summable_archimedeanGreenTail ha hy).norm |>.trans
      (Summable.tsum_le_tsum hterm (summable_archimedeanGreenTail ha hy).norm hdom_sum)
  have hgeom_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    |archimedeanGreenTail a y|
        ≤ ∑' m : ℕ, (C * q / (4 * Real.pi * y)) * (1 / 2 : ℝ) ^ m := htsum_norm
    _ = (C * q / (4 * Real.pi * y)) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
    _ = (C * q / (4 * Real.pi * y)) * 2 := by rw [hgeom_val]
    _ = (C / (2 * Real.pi)) * (q / y) := by ring

/-- Exact `O(exp (-(4 * π * y)) / y)` decay theorem for the archimedean Kudla Green tail as
`y → ∞`, for any polynomially bounded sequence `a : ℕ → ℝ`. -/
theorem isBigO_archimedeanGreenTail {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) :
    (fun y : ℝ ↦ ∑' m : ℕ, a (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y))
      =O[atTop] (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y)) / y) := by
  refine IsBigO.of_bound (C / (2 * Real.pi)) ?_
  filter_upwards [eventually_ge_atTop (((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi))] with y hy
  have hy_pos : 0 < y :=
    lt_of_lt_of_le (div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num)))
      (mul_pos (by norm_num) Real.pi_pos)) hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hy_pos)]
  exact abs_archimedeanGreenTail_le_of_ge ha hy

/-- Exponential vanishing `archimedeanGreenTail a y → 0` as `y → ∞`. -/
theorem tendsto_archimedeanGreenTail_zero {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) :
    Tendsto (archimedeanGreenTail a) atTop (𝓝 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y)) / y) atTop (𝓝 0) := by
    have hnum : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
      simpa [neg_mul] using
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
    simpa [div_zero] using hnum.div_atTop tendsto_id
  exact (isBigO_archimedeanGreenTail ha).trans_tendsto hbase

end ArchimedeanGreenTail

/-! ### 3. Closed Numerical Evaluations at `t = 1` and `t = 2` -/

section NumericalEvaluations

/-- Closed `0`-binder exponential sandwich at `t = 1`:
`exp (-1) / 2 ≤ E₁(1) ≤ exp (-1)`. -/
theorem expIntegralOne_one_exp_bounds :
    Real.exp (-1) / 2 ≤ expIntegralOne 1 ∧ expIntegralOne 1 ≤ Real.exp (-1) := by
  have h := expIntegralOne_sandwich (by norm_num : (0 : ℝ) < 1)
  norm_num at h
  exact h

/-- Closed `0`-binder rational bracket at `t = 1`:
`9 / 50 < E₁(1) < 37 / 100`. -/
theorem expIntegralOne_one_rat_bounds :
    (9 / 50 : ℝ) < expIntegralOne 1 ∧ expIntegralOne 1 < 37 / 100 := by
  have h := expIntegralOne_one_exp_bounds
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have hlow : (9 / 50 : ℝ) < Real.exp (-1) / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_div, lt_div_iff₀ (by positivity)]
      linarith
    linarith [h.1]
  · have hup : Real.exp (-1) < 37 / 100 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ he_pos]
      linarith
    linarith [h.2]

/-- Closed `0`-binder exponential sandwich at `t = 2`:
`exp (-2) / 3 ≤ E₁(2) ≤ exp (-2) / 2`. -/
theorem expIntegralOne_two_exp_bounds :
    Real.exp (-2) / 3 ≤ expIntegralOne 2 ∧ expIntegralOne 2 ≤ Real.exp (-2) / 2 := by
  have h := expIntegralOne_sandwich (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

/-- Closed `0`-binder rational bracket at `t = 2`:
`9 / 200 < E₁(2) < 7 / 100`. -/
theorem expIntegralOne_two_rat_bounds :
    (9 / 200 : ℝ) < expIntegralOne 2 ∧ expIntegralOne 2 < 7 / 100 := by
  have h := expIntegralOne_two_exp_bounds
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2_eq : Real.exp (-2) = ((Real.exp 1) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(((2 : ℕ) : ℝ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
  have hsq_gt : (7.389 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hsq_lt : (Real.exp 1) ^ 2 < 7.39 := by nlinarith
  have hsq_pos : 0 < (Real.exp 1) ^ 2 := pow_pos (Real.exp_pos 1) 2
  constructor
  · have hlow : (9 / 200 : ℝ) < Real.exp (-2) / 3 := by
      rw [he2_eq, inv_eq_one_div, div_div, lt_div_iff₀ (mul_pos hsq_pos (by norm_num))]
      linarith
    linarith [h.1]
  · have hup : Real.exp (-2) / 2 < 7 / 100 := by
      rw [he2_eq, inv_eq_one_div, div_div, div_lt_iff₀ (mul_pos hsq_pos (by norm_num))]
      linarith
    linarith [h.2]

/-- Closed `0`-binder strict monotonicity comparison `E₁(2) < E₁(1)`. -/
theorem expIntegralOne_two_lt_one : expIntegralOne 2 < expIntegralOne 1 :=
  expIntegralOne_lt_expIntegralOne (by norm_num) (by norm_num)

end NumericalEvaluations

end PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
