module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Prime Dirichlet Tails and Asymptotic Covariance Sums

This module develops prime Dirichlet series tails near $s = 1$, explicit Chebyshev-weighted prime
sum bounds, the asymptotic expansion of $\sum_{p > y} p^{-(1+t)}$ as $t \to 0^+$ with $t \log(2y)
\to 0$, and diagonal and off-diagonal asymptotic limits for covariance sums of dyadic prime
differences $p^{-(1/2 + t)} - p^{-(1/2 + 2t)}$:

* integrability of $u \mapsto (\log u) e^{-u}$ on $(0, \infty)$ and the asymptotic constant
  `EulerProduct.primeReciprocalSeriesConstant`;
* explicit prime sum bounds `EulerProduct.sum_primesLE_log_div_sqrt_le`,
  `EulerProduct.sum_primesLE_inv_sub_inv_rpow_le`, and
  `EulerProduct.inv_rpow_half_add_sub_two_mul_le`;
* `EulerProduct.primeFullSum` and `EulerProduct.primeTailSum`, their summability for $t > 0$,
  truncation splitting, and the $t \to 0^+$ asymptotic
  `EulerProduct.tendsto_primeFullSum_sub_log_inv` via Abel summation against
  `EulerProduct.mertensSecondSum`;
* the prime tail approximation `EulerProduct.tendsto_primeTailSum_sub_log_inv` under
  $y \ge 1$, $t > 0$, $t \log(2y) \to 0$;
* `EulerProduct.primeDiffTerm` and `EulerProduct.primeCovSum`, decomposition into four prime tails,
  and the diagonal ($\log(9/8)$) and off-diagonal ($0$) covariance limits;
* active positive and negative witnesses.

## Main declarations

- `EulerProduct.integrableOn_log_mul_exp_neg_Ioi`,
  `EulerProduct.primeReciprocalSeriesConstant`,
  `EulerProduct.primeReciprocalSeriesConstant_def`
- `EulerProduct.sum_primesLE_log_div_sqrt_le`,
  `EulerProduct.sum_primesLE_inv_sub_inv_rpow_le`,
  `EulerProduct.inv_rpow_half_add_sub_two_mul_le`
- `EulerProduct.primeFullSum`, `EulerProduct.primeFullSum_def`,
  `EulerProduct.primeTailSum`, `EulerProduct.primeTailSum_def`,
  `EulerProduct.summable_prime_inv_one_add`, `EulerProduct.summable_prime_gt_inv_one_add`,
  `EulerProduct.primeTailSum_eq_primeFullSum_sub`
- `EulerProduct.tendsto_primeFullSum_sub_log_inv`,
  `EulerProduct.tendsto_primeTailSum_sub_log_inv`
- `EulerProduct.primeDiffTerm`, `EulerProduct.primeDiffTerm_def`,
  `EulerProduct.primeCovSum`, `EulerProduct.primeCovSum_def`,
  `EulerProduct.summable_primeDiffTerm_mul`, `EulerProduct.summable_prime_gt_primeDiffTerm_mul`,
  `EulerProduct.primeCovSum_eq_primeTailSum`,
  `EulerProduct.tendsto_primeCovSum_sub_log_ratio`,
  `EulerProduct.tendsto_primeCovSum_diag`,
  `EulerProduct.tendsto_primeCovSum_offDiag`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace EulerProduct

/-! ### Integrability of `(log u) exp (-u)` and Asymptotic Constant -/

section LogExpIntegral

private lemma norm_log_mul_exp_neg_le_on_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖Real.log u * Real.exp (-u)‖ ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
  have hu0 : 0 < u := hu.1
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu.2.le
  set s : ℝ := u ^ (-(1 / 2 : ℝ))
  have hs0 : 0 < s := Real.rpow_pos_of_pos hu0 _
  have hlog_s : Real.log s = -(1 / 2 : ℝ) * Real.log u := Real.log_rpow hu0 _
  have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  have habs_log : |Real.log u| ≤ 2 * s := by
    rw [abs_of_nonpos hlog_nonpos]
    linarith
  have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-u))]
  calc |Real.log u| * Real.exp (-u)
      ≤ (2 * s) * 1 := mul_le_mul habs_log hexp_le (Real.exp_pos _).le (by positivity)
    _ = 2 * u ^ (-(1 / 2 : ℝ)) := mul_one _

private lemma norm_log_mul_exp_neg_le_on_Ioi {u : ℝ} (hu : u ∈ Set.Ioi (1 : ℝ)) :
    ‖Real.log u * Real.exp (-u)‖ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
  have hu1 : 1 < u := hu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hexp_half : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
  have hu_le : u ≤ 2 * Real.exp (u / 2) := by linarith
  have hsplit : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : u * Real.exp (-(u / 2)) ≤ 2 := by
    calc u * Real.exp (-(u / 2))
        ≤ (2 * Real.exp (u / 2)) * Real.exp (-(u / 2)) :=
          mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog0, abs_of_pos (Real.exp_pos (-u)), hsplit,
    ← mul_assoc]
  calc Real.log u * Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u)
      ≤ u * Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u) := by
        gcongr
    _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
        gcongr

/-- The function `u ↦ Real.log u * Real.exp (-u)` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.log u * Real.exp (-u)) volume :=
    (Real.measurable_log.mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hIoo_dom : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul 2
  have hIoo : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioo 0 1) :=
    hIoo_dom.mono' hmeas.restrict
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu ↦ norm_log_mul_exp_neg_le_on_Ioo hu)
  have hIoc : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hIoo
  have hIoi_dom : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioi 1) :=
    hIoi_dom.mono' hmeas.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ norm_log_mul_exp_neg_le_on_Ioi hu)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

/-- The asymptotic constant `meisselMertensConstant + ∫ u in (0, ∞), log u * exp (-u)` in the
small-`t` expansion of `∑_p p ^ (-(1 + t))`. -/
noncomputable def primeReciprocalSeriesConstant : ℝ :=
  meisselMertensConstant + ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u)

/-- Defining equation for `EulerProduct.primeReciprocalSeriesConstant`. -/
lemma primeReciprocalSeriesConstant_def :
    primeReciprocalSeriesConstant =
      meisselMertensConstant + ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) := rfl

end LogExpIntegral

/-! ### Prime Sum and Rpow Difference Bounds -/

section PrimeSumBounds

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [log_two_lt_one]

private lemma hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (√u)⁻¹) (-(2 * t * √t)⁻¹) t := by
  have hsq : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ((Real.hasDerivAt_sqrt ht.ne').inv hsq).congr_deriv ?_
  have hsq2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp
  rw [hsq2]

/-- Explicit Chebyshev upper bound for `∑_{p ≤ ⌊y⌋₊} log p / √p`: for every `y ≥ 1`,
`∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / √(p : ℝ) ≤ 4 * √y`. -/
theorem sum_primesLE_log_div_sqrt_le {y : ℝ} (hy : 1 ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / √(p : ℝ)) ≤ 4 * √y := by
  by_cases hy2 : y < 2
  · have hsum0 : ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / √(p : ℝ) = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
      have hp_le : p ≤ ⌊y⌋₊ := Nat.le_of_mem_primesLE hp
      have hy_lt : ⌊y⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hy2)
      omega
    rw [hsum0]
    positivity
  · push Not at hy2
    have hy0 : 0 < y := by linarith
    let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
    let f : ℝ → ℝ := fun t ↦ (√t)⁻¹
    have hc_sum (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
      rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
    have hf_deriv : ∀ t ∈ Set.Icc 2 y, HasDerivAt f (-(2 * t * √t)⁻¹) t :=
      fun t ht ↦ hasDerivAt_inv_sqrt (by linarith [ht.1])
    have hsqrt_cont : ContinuousOn (fun t : ℝ ↦ √t) (Set.Icc 2 y) :=
      Real.continuous_sqrt.continuousOn
    have hdf_cont : ContinuousOn (fun t : ℝ ↦ -(2 * t * √t)⁻¹) (Set.Icc 2 y) := by
      refine (((continuousOn_const.mul continuous_id.continuousOn).mul hsqrt_cont).inv₀
        fun t ht ↦ ?_).neg
      have ht0 : 0 < t := zero_lt_two.trans_le ht.1
      exact (mul_pos (mul_pos two_pos ht0) (Real.sqrt_pos.mpr ht0)).ne'
    have hf_int : IntegrableOn (deriv f) (Set.Icc 2 y) :=
      hdf_cont.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf_deriv t ht).deriv).symm)
        measurableSet_Icc
    have habel := sum_mul_eq_sub_integral_mul₁ c (ite_eq_right Nat.not_prime_zero)
      (ite_eq_right Nat.not_prime_one) y (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
    have hlhs : ∑ k ∈ Icc 0 ⌊y⌋₊, f k * c k =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / √(p : ℝ) := by
      rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [c, f]
      split_ifs with hk
      · rw [div_eq_inv_mul]
      · rw [mul_zero]
    have hfy_le : f y * ∑ k ∈ Icc 0 ⌊y⌋₊, c k ≤ 2 * √y := by
      rw [hc_sum]
      calc (√y)⁻¹ * Chebyshev.theta y
          ≤ (√y)⁻¹ * (Real.log 4 * y) :=
            mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hy0.le)
              (inv_nonneg.mpr (Real.sqrt_nonneg y))
        _ = Real.log 4 * √y := by
            have hsq : √y * √y = y := Real.mul_self_sqrt hy0.le
            have hne : √y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
            field_simp
            nlinarith [hsq]
        _ ≤ 2 * √y := by gcongr; exact log_four_lt_two.le
    have hint_lhs : IntegrableOn (fun t ↦ -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k))
        (Set.Ioc 2 y) :=
      ((integrableOn_mul_sum_Icc c zero_le_two hf_int).mono_set Set.Ioc_subset_Icc_self).neg
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ (√t)⁻¹) (Set.Ioc 2 y) :=
      ((hsqrt_cont.inv₀ fun t ht ↦
        (Real.sqrt_pos.mpr (by linarith [ht.1])).ne').integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hpoint : ∀ t ∈ Set.Ioc 2 y,
        -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) ≤ (√t)⁻¹ := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hsqt : 0 < √t := Real.sqrt_pos.mpr ht0
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
      calc -(-(2 * t * √t)⁻¹ * Chebyshev.theta t)
          = Chebyshev.theta t / (2 * t * √t) := by ring
        _ ≤ (Real.log 4 * t) / (2 * t * √t) := by
            gcongr; exact Chebyshev.theta_le_log4_mul_x ht0.le
        _ = (Real.log 4 / 2) * (√t)⁻¹ := by
            have : t ≠ 0 := ht0.ne'
            field_simp
        _ ≤ 1 * (√t)⁻¹ := by
            gcongr; linarith [log_four_lt_two]
        _ = (√t)⁻¹ := one_mul _
    have hint_bound : ∫ t in Set.Ioc 2 y, -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) ≤ 2 * √y := by
      calc ∫ t in Set.Ioc 2 y, -(deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          ≤ ∫ t in Set.Ioc 2 y, (√t)⁻¹ :=
            setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpoint
        _ = ∫ t in (2 : ℝ)..y, (√t)⁻¹ := (intervalIntegral.integral_of_le hy2).symm
        _ = 2 * √y - 2 * √2 := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ 2 * √u)
              (fun t ht ↦ ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy2).mpr hint_rhs)
            rw [Set.uIcc_of_le hy2] at ht
            simpa [mul_comm (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
              (Real.hasDerivAt_sqrt (by linarith [ht.1] : t ≠ 0)).const_mul 2
        _ ≤ 2 * √y := by linarith [Real.sqrt_nonneg (2 : ℝ)]
    rw [integral_neg] at hint_bound
    rw [← hlhs, habel]
    linarith

private lemma sum_primesLE_log_div_le {y : ℝ} (hy : 1 ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (2 * y) + 7 := by
  by_cases hy2 : 2 ≤ y
  · have h := abs_sum_primesLE_log_div_sub_log_le hy2
    rw [abs_le] at h
    have hlog : Real.log y ≤ Real.log (2 * y) := Real.log_le_log (by linarith) (by linarith)
    linarith
  · push Not at hy2
    have hsum0 : ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
      have hp_le : p ≤ ⌊y⌋₊ := Nat.le_of_mem_primesLE hp
      have hy_lt : ⌊y⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hy2)
      omega
    have hlog0 : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
    linarith

/-- For every `y ≥ 1` and `t ≥ 0`, the prime reciprocal difference satisfies
`∑_{p ≤ ⌊y⌋₊} (1 / p - 1 / p^(1 + t)) ≤ t * (log (2 * y) + 7)`. -/
theorem sum_primesLE_inv_sub_inv_rpow_le {y t : ℝ} (hy : 1 ≤ y) (ht : 0 ≤ t) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t)))) ≤
      t * (Real.log (2 * y) + 7) := by
  have hterm : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      (p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t)) ≤ t * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hp0 : 0 < (p : ℝ) := by linarith
    have hrpow : (p : ℝ) ^ (-(1 + t)) = (p : ℝ)⁻¹ * Real.exp (-t * Real.log (p : ℝ)) := by
      rw [show -(1 + t) = (-1 : ℝ) + (-t) by ring, Real.rpow_add hp0, Real.rpow_neg_one,
        Real.rpow_def_of_pos hp0, mul_comm (Real.log (p : ℝ)) (-t)]
    have hexp : 1 - Real.exp (-t * Real.log (p : ℝ)) ≤ t * Real.log (p : ℝ) := by
      linarith [Real.add_one_le_exp (-t * Real.log (p : ℝ))]
    calc (p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t))
        = (p : ℝ)⁻¹ * (1 - Real.exp (-t * Real.log (p : ℝ))) := by rw [hrpow]; ring
      _ ≤ (p : ℝ)⁻¹ * (t * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp0.le)
      _ = t * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  calc (∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t))))
      ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, t * (Real.log (p : ℝ) / (p : ℝ)) := sum_le_sum hterm
    _ = t * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) := (mul_sum _ _ _).symm
    _ ≤ t * (Real.log (2 * y) + 7) := mul_le_mul_of_nonneg_left (sum_primesLE_log_div_le hy) ht

/-- For every `p ≥ 1` and `t ≥ 0`, the prime difference term satisfies
`0 ≤ p ^ (-(1 / 2 + t)) - p ^ (-(1 / 2 + 2 * t)) ≤ t`. -/
theorem inv_rpow_half_add_sub_two_mul_le {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    0 ≤ p ^ (-(1 / 2 + t)) - p ^ (-(1 / 2 + 2 * t)) ∧
      p ^ (-(1 / 2 + t)) - p ^ (-(1 / 2 + 2 * t)) ≤ t := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hp (by linarith)), ?_⟩
  have h1 : p ^ (-(1 / 2 + t)) = Real.exp (-(Real.log p / 2)) * Real.exp (-t * Real.log p) := by
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_add]
    congr 1; ring
  have h2 : p ^ (-(1 / 2 + 2 * t)) =
      Real.exp (-(Real.log p / 2)) * (Real.exp (-t * Real.log p) * Real.exp (-t * Real.log p)) := by
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_le1 : Real.exp (-t * Real.log p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_diff : 1 - Real.exp (-t * Real.log p) ≤ t * Real.log p := by
    linarith [Real.add_one_le_exp (-t * Real.log p)]
  have hexp_diff0 : 0 ≤ 1 - Real.exp (-t * Real.log p) := sub_nonneg.mpr hexp_le1
  have hu_bound : ∀ u : ℝ, u * Real.exp (-u) ≤ (Real.exp 1)⁻¹ := fun u ↦ by
    have h := Real.add_one_le_exp (u - 1)
    have h' : u ≤ Real.exp u * (Real.exp 1)⁻¹ := by
      have hexp_sub : Real.exp (u - 1) = Real.exp u * (Real.exp 1)⁻¹ := by
        rw [Real.exp_sub, div_eq_mul_inv]
      linarith
    calc u * Real.exp (-u)
        ≤ (Real.exp u * (Real.exp 1)⁻¹) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hhalf : Real.exp (-(Real.log p / 2)) * Real.log p ≤ 1 := by
    have h := hu_bound (Real.log p / 2)
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith
    calc Real.exp (-(Real.log p / 2)) * Real.log p
        = 2 * ((Real.log p / 2) * Real.exp (-(Real.log p / 2))) := by ring
      _ ≤ 2 * (Real.exp 1)⁻¹ := by gcongr
      _ ≤ 2 * (1 / 2) := by gcongr
      _ = 1 := by norm_num
  calc p ^ (-(1 / 2 + t)) - p ^ (-(1 / 2 + 2 * t))
      = Real.exp (-(Real.log p / 2)) *
          (Real.exp (-t * Real.log p) * (1 - Real.exp (-t * Real.log p))) := by
        rw [h1, h2]; ring
    _ ≤ Real.exp (-(Real.log p / 2)) * (1 * (t * Real.log p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_mul hexp_le1 hexp_diff hexp_diff0 zero_le_one
    _ = t * (Real.exp (-(Real.log p / 2)) * Real.log p) := by ring
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left hhalf ht
    _ = t := mul_one t

end PrimeSumBounds

/-! ### Prime Dirichlet Sums and Tail Approximation -/

section PrimeDirichletSums

/-- The full prime Dirichlet series `∑_p p ^ (-(1 + t))`. -/
noncomputable def primeFullSum (t : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-(1 + t)) else 0

/-- Defining equation for `EulerProduct.primeFullSum`. -/
lemma primeFullSum_def (t : ℝ) :
    primeFullSum t = ∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-(1 + t)) else 0 := rfl

/-- The prime Dirichlet tail series `∑_{p > y} p ^ (-(1 + t))`. -/
noncomputable def primeTailSum (y t : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + t)) else 0

/-- Defining equation for `EulerProduct.primeTailSum`. -/
lemma primeTailSum_def (y t : ℝ) :
    primeTailSum y t = ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + t)) else 0 := rfl

/-- For every `t > 0`, the prime Dirichlet series `p ↦ p ^ (-(1 + t))` is summable on `ℕ`. -/
theorem summable_prime_inv_one_add {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ ↦ if p.Prime then (p : ℝ) ^ (-(1 + t)) else 0) :=
  (Real.summable_nat_rpow.mpr (by linarith : -(1 + t) < -1)).of_nonneg_of_le
    (fun p ↦ by split_ifs <;> positivity) fun p ↦ by
      split_ifs
      · exact le_rfl
      · positivity

/-- For every real cutoff `y` and `t > 0`, the tail series over primes `p > y` is summable. -/
theorem summable_prime_gt_inv_one_add (y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + t)) else 0) :=
  (summable_prime_inv_one_add ht).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by
    split_ifs with h₁ h₂ <;> [exact le_rfl; exact absurd h₁.1 h₂; positivity; exact le_rfl]

/-- For every `t : ℝ`, `primeFullSum t` is nonnegative. -/
theorem primeFullSum_nonneg (t : ℝ) : 0 ≤ primeFullSum t :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- For all `y, t : ℝ`, `primeTailSum y t` is nonnegative. -/
theorem primeTailSum_nonneg (y t : ℝ) : 0 ≤ primeTailSum y t :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- Below `2`, all primes exceed `y`, so `primeTailSum y t = primeFullSum t`. -/
theorem primeTailSum_of_lt_two {y t : ℝ} (hy : y < 2) : primeTailSum y t = primeFullSum t := by
  rw [primeTailSum_def, primeFullSum_def]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p.Prime
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    simp [hp, hy.trans_le hp2]
  · simp [hp]

@[simp, grind =]
lemma primeTailSum_zero (t : ℝ) : primeTailSum 0 t = primeFullSum t :=
  primeTailSum_of_lt_two zero_lt_two

@[simp, grind =]
lemma primeTailSum_one (t : ℝ) : primeTailSum 1 t = primeFullSum t :=
  primeTailSum_of_lt_two one_lt_two

/-- Splitting `primeTailSum y t` as `primeFullSum t` minus the finite prime sum up to `⌊y⌋₊`. -/
theorem primeTailSum_eq_primeFullSum_sub (y : ℝ) {t : ℝ} (ht : 0 < t) :
    primeTailSum y t = primeFullSum t - ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-(1 + t)) := by
  by_cases hy0 : y < 0
  · have hfloor : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos hy0.le
    rw [primeTailSum_of_lt_two (hy0.trans zero_lt_two), hfloor]
    simp
  · push Not at hy0
    have hsplit : (fun p : ℕ ↦ if p.Prime then (p : ℝ) ^ (-(1 + t)) else 0) =
        fun p : ℕ ↦ (if p ∈ Nat.primesLE ⌊y⌋₊ then (p : ℝ) ^ (-(1 + t)) else 0) +
          (if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + t)) else 0) := by
      ext p
      simp only [Nat.mem_primesLE]
      by_cases hp : p.Prime
      · by_cases hpy : (p : ℝ) ≤ y
        · have hle : p ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hpy
          simp [hp, hle, not_lt.mpr hpy]
        · have hgt : y < (p : ℝ) := lt_of_not_ge hpy
          have hnle : ¬ p ≤ ⌊y⌋₊ := fun h ↦ hpy ((Nat.le_floor_iff hy0).mp h)
          simp [hp, hnle, hgt]
      · simp [hp]
    have hsum1 : Summable
        (fun p : ℕ ↦ if p ∈ Nat.primesLE ⌊y⌋₊ then (p : ℝ) ^ (-(1 + t)) else 0) :=
      summable_of_ne_finset_zero fun p hp ↦ ite_eq_right fun h ↦ absurd h hp
    have hsum2 := summable_prime_gt_inv_one_add y ht
    have hfull : primeFullSum t =
        (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-(1 + t))) + primeTailSum y t := by
      rw [primeFullSum_def, hsplit, hsum1.tsum_add hsum2, ← primeTailSum_def]
      congr 1
      rw [tsum_eq_sum (s := Nat.primesLE ⌊y⌋₊) fun p hp ↦ ite_eq_right fun h ↦ absurd h hp]
      exact sum_congr rfl fun p hp ↦ ite_eq_left hp
    linarith

private lemma primeFullSum_eq_mul_integral {t : ℝ} (ht : 0 < t) :
    primeFullSum t = t * ∫ x in Set.Ioi (2 : ℝ), mertensSecondSum x * x ^ (-(1 + t)) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
  let f : ℝ → ℝ := fun x ↦ x ^ (-t)
  have hc0 : c 0 = 0 := ite_eq_right Nat.not_prime_zero
  have hc1 : c 1 = 0 := ite_eq_right Nat.not_prime_one
  have hc_sum (x : ℝ) : ∑ k ∈ Icc 0 ⌊x⌋₊, c k = mertensSecondSum x := by
    rw [mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
    exact sum_congr rfl fun k _ ↦ by simp only [c, one_div]
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-t * x ^ (-(1 + t))) x := by
    intro x hx
    have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    simpa [show -t - 1 = -(1 + t) by ring] using (Real.hasDerivAt_rpow_const (p := -t) (Or.inl hx0))
  have hdf_cont : ContinuousOn (fun x : ℝ ↦ -t * x ^ (-(1 + t))) (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_)
    exact (Set.mem_Ioi.mp hx).ne'
  have hmert_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, 2 ≤ x →
      mertensSecondSum x ≤ (2 / t) * x ^ (t / 2) + C := by
    refine ⟨|meisselMertensConstant| + 15 / Real.log 2, by positivity, fun {x} hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
    have h1 := (abs_le.mp (abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)).2
    have hloglog : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
    have hpow : (t / 2) * Real.log x ≤ x ^ (t / 2) := by
      have h' : Real.log (x ^ (t / 2)) ≤ x ^ (t / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)).trans (by linarith)
      rwa [Real.log_rpow hx0] at h'
    have hlog_x_le : Real.log x ≤ (2 / t) * x ^ (t / 2) := by
      calc Real.log x = (2 / t) * ((t / 2) * Real.log x) := by field_simp
        _ ≤ (2 / t) * x ^ (t / 2) := by gcongr
    have hB : meisselMertensConstant ≤ |meisselMertensConstant| := le_abs_self _
    have h15 : 15 / Real.log x ≤ 15 / Real.log 2 := by gcongr
    linarith
  obtain ⟨C, hC0, hC⟩ := hmert_bound
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ mertensSecondSum x * x ^ (-(1 + t))) (Set.Ioi 2) := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ mertensSecondSum x * x ^ (-(1 + t))) volume :=
      (mertensSecondSum_mono.measurable.mul (measurable_id.pow_const _)).aestronglyMeasurable
    have hdom1 : IntegrableOn (fun x : ℝ ↦ (2 / t) * x ^ (-(1 + t / 2))) (Set.Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + t / 2) < -1) zero_lt_two).const_mul _
    have hdom2 : IntegrableOn (fun x : ℝ ↦ C * x ^ (-(1 + t))) (Set.Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + t) < -1) zero_lt_two).const_mul _
    refine (hdom1.add hdom2).mono' hmeas.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 2 < x) ↦ ?_)
    have hx0 : 0 < x := by linarith
    have hm_nn : 0 ≤ mertensSecondSum x := mertensSecondSum_nonneg x
    have hr_nn : 0 ≤ x ^ (-(1 + t)) := Real.rpow_nonneg hx0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_nn hr_nn)]
    calc mertensSecondSum x * x ^ (-(1 + t))
        ≤ ((2 / t) * x ^ (t / 2) + C) * x ^ (-(1 + t)) :=
          mul_le_mul_of_nonneg_right (hC hx.le) hr_nn
      _ = (2 / t) * (x ^ (t / 2) * x ^ (-(1 + t))) + C * x ^ (-(1 + t)) := by ring
      _ = (2 / t) * x ^ (-(1 + t / 2)) + C * x ^ (-(1 + t)) := by
          rw [← Real.rpow_add hx0]; congr 3; ring
  have h_abel : ∀ N : ℕ, 2 ≤ N →
      (∑ k ∈ Icc 0 N, if k.Prime then (k : ℝ) ^ (-(1 + t)) else 0) =
        (N : ℝ) ^ (-t) * mertensSecondSum (N : ℝ) +
          t * ∫ x in (2 : ℝ)..(N : ℝ), mertensSecondSum x * x ^ (-(1 + t)) := by
    intro N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hIcc_sub : Set.Icc (2 : ℝ) N ⊆ Set.Ioi 0 := fun _ hx ↦ zero_lt_two.trans_le hx.1
    have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) N) :=
      (hdf_cont.mono hIcc_sub).integrableOn_Icc.congr_fun
        (fun x hx ↦ ((hf_deriv x (hIcc_sub hx)).deriv).symm) measurableSet_Icc
    have hab := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 (N : ℝ)
      (fun x hx ↦ (hf_deriv x (hIcc_sub hx)).differentiableAt) hf_int
    have hcN : ∑ k ∈ Icc 0 N, c k = mertensSecondSum (N : ℝ) := by
      simpa using hc_sum (N : ℝ)
    rw [Nat.floor_natCast, hcN] at hab
    have hlhs : ∑ k ∈ Icc 0 N, f k * c k =
        ∑ k ∈ Icc 0 N, if k.Prime then (k : ℝ) ^ (-(1 + t)) else 0 := by
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [c, f]
      split_ifs with hk
      · have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.pos
        rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0]
        congr 1; ring
      · ring
    have hint_eq : ∫ x in Set.Ioc (2 : ℝ) N, deriv f x * ∑ k ∈ Icc 0 ⌊x⌋₊, c k =
        -t * ∫ x in (2 : ℝ)..(N : ℝ), mertensSecondSum x * x ^ (-(1 + t)) := by
      rw [intervalIntegral.integral_of_le hN2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [(hf_deriv x (zero_lt_two.trans hx.1)).deriv, hc_sum]
      ring
    rw [hlhs, hint_eq] at hab
    linarith
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Icc 0 N, if k.Prime then (k : ℝ) ^ (-(1 + t)) else 0)
      atTop (𝓝 (primeFullSum t)) := by
    have hs := (summable_prime_inv_one_add ht).hasSum.tendsto_sum_nat
    simpa [primeFullSum_def, Function.comp_def, Nat.range_succ_eq_Icc_zero] using
      hs.comp (tendsto_add_atTop_nat 1)
  have hlim_bnd : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-t) * mertensSecondSum (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun N : ℕ ↦ (2 / t) * (N : ℝ) ^ (-(t / 2)) + C * (N : ℝ) ^ (-t))
      ?_ ?_ ?_
    · filter_upwards with N
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (mertensSecondSum_nonneg _)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      calc (N : ℝ) ^ (-t) * mertensSecondSum (N : ℝ)
          ≤ (N : ℝ) ^ (-t) * ((2 / t) * (N : ℝ) ^ (t / 2) + C) :=
            mul_le_mul_of_nonneg_left (hC hN2) (Real.rpow_nonneg hN0.le _)
        _ = (2 / t) * ((N : ℝ) ^ (-t) * (N : ℝ) ^ (t / 2)) + C * (N : ℝ) ^ (-t) := by ring
        _ = (2 / t) * (N : ℝ) ^ (-(t / 2)) + C * (N : ℝ) ^ (-t) := by
            rw [← Real.rpow_add hN0]; congr 3; ring
    · have ht1 : Tendsto (fun N : ℕ ↦ (2 / t) * (N : ℝ) ^ (-(t / 2))) atTop (𝓝 0) := by
        simpa using
          ((tendsto_rpow_neg_atTop (half_pos ht)).comp
            tendsto_natCast_atTop_atTop).const_mul (2 / t)
      have ht2 : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-t)) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop).const_mul C
      simpa using ht1.add ht2
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ x in (2 : ℝ)..(N : ℝ),
      mertensSecondSum x * x ^ (-(1 + t))) atTop
      (𝓝 (∫ x in Set.Ioi (2 : ℝ), mertensSecondSum x * x ^ (-(1 + t)))) :=
    intervalIntegral_tendsto_integral_Ioi 2 hint_Ioi tendsto_natCast_atTop_atTop
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-t) * mertensSecondSum (N : ℝ) +
      t * ∫ x in (2 : ℝ)..(N : ℝ), mertensSecondSum x * x ^ (-(1 + t))) atTop
      (𝓝 (0 + t * ∫ x in Set.Ioi (2 : ℝ), mertensSecondSum x * x ^ (-(1 + t)))) :=
    hlim_bnd.add (hlim_int.const_mul t)
  have hlim_rhs' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Icc 0 N, if k.Prime then (k : ℝ) ^ (-(1 + t)) else 0)
      atTop (𝓝 (t * ∫ x in Set.Ioi (2 : ℝ), mertensSecondSum x * x ^ (-(1 + t)))) := by
    rw [zero_add] at hlim_rhs
    refine hlim_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (h_abel N hN).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs'

private lemma primeFullSum_eq_integral_exp {t : ℝ} (ht : 0 < t) :
    primeFullSum t =
      ∫ u in Set.Ioi (t * Real.log 2), mertensSecondSum (Real.exp (u / t)) * Real.exp (-u) := by
  rw [primeFullSum_eq_mul_integral ht]
  let g : ℝ → ℝ := fun v ↦ mertensSecondSum (Real.exp v) * Real.exp (-t * v)
  have h1 : (∫ x in Set.Ioi (2 : ℝ), mertensSecondSum x * x ^ (-(1 + t))) =
      ∫ x in Set.Ioi (2 : ℝ), x⁻¹ • g (Real.log x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := zero_lt_two.trans hx
    have hrpow : x ^ (-(1 + t)) = x⁻¹ * Real.exp (-t * Real.log x) := by
      rw [show -(1 + t) = (-1 : ℝ) + (-t) by ring, Real.rpow_add hx0, Real.rpow_neg_one,
        Real.rpow_def_of_pos hx0, mul_comm (Real.log x) (-t)]
    simp only [g, smul_eq_mul, Real.exp_log hx0, hrpow]
    ring
  rw [h1, integral_comp_log_Ioi g zero_lt_two]
  have h2 : t * ∫ v in Set.Ioi (Real.log 2), g v =
      t • ∫ v in Set.Ioi (Real.log 2),
        mertensSecondSum (Real.exp (t * v / t)) * Real.exp (-(t * v)) := by
    rw [smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp only [g, mul_div_cancel_left₀ v ht.ne']
    congr 2; ring
  rw [h2]
  exact integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ mertensSecondSum (Real.exp (u / t)) * Real.exp (-u)) (Real.log 2) ht

private lemma integrableOn_log_mul_exp_neg_sub {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ (mertensSecondSum (Real.exp (u / t)) -
        Real.log (u / t) - meisselMertensConstant) * Real.exp (-u))
      (Set.Ioi (t * Real.log 2)) := by
  let a : ℝ := t * Real.log 2
  have ha : 0 < a := mul_pos ht (Real.log_pos one_lt_two)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (mertensSecondSum (Real.exp (u / t)) -
      Real.log (u / t) - meisselMertensConstant) * Real.exp (-u)) volume :=
    ((((mertensSecondSum_mono.measurable.comp (Real.continuous_exp.measurable.comp
      (measurable_id.div_const t))).sub (Real.measurable_log.comp (measurable_id.div_const t))).sub
        measurable_const).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  have hdom : IntegrableOn (fun u : ℝ ↦ (15 / Real.log 2) * Real.exp (-u)) (Set.Ioi a) :=
    (integrableOn_exp_neg_Ioi a).const_mul _
  refine hdom.mono' hmeas.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
  have hua : a < u := hu
  have hu0 : 0 < u := ha.trans hua
  have h2_lt : 2 < Real.exp (u / t) := by
    rw [← Real.exp_log two_pos]
    exact Real.exp_lt_exp.mpr ((lt_div_iff₀ ht).mpr (by rwa [mul_comm]))
  have hlog_eq : Real.log (Real.log (Real.exp (u / t))) = Real.log (u / t) := by
    rw [Real.log_exp]
  have herr := abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2_lt.le
  rw [hlog_eq, Real.log_exp] at herr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : 15 / (u / t) ≤ 15 / Real.log 2 := by
    gcongr
    exact (le_div_iff₀ ht).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-u))]
  exact mul_le_mul_of_nonneg_right (herr.trans hle) (Real.exp_pos (-u)).le

private lemma abs_integral_Ioc_log_mul_exp_neg_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    |∫ u in Set.Ioc 0 a, Real.log u * Real.exp (-u)| ≤ 4 * √a := by
  have hint_f : IntegrableOn (fun u : ℝ ↦ Real.log u * Real.exp (-u)) (Set.Ioc 0 a) :=
    integrableOn_log_mul_exp_neg_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hint_g : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 a) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff ha0).mpr (by norm_num)).const_mul 2
  have hnorm : |∫ u in Set.Ioc 0 a, Real.log u * Real.exp (-u)| ≤
      ∫ u in Set.Ioc 0 a, 2 * u ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases hu1 : u < 1
    · exact norm_log_mul_exp_neg_le_on_Ioo ⟨hu.1, hu1⟩
    · have hu_eq : u = 1 := le_antisymm (hu.2.trans ha1) (not_lt.mp hu1)
      subst hu_eq
      simp only [Real.log_one, zero_mul, norm_zero, Real.one_rpow, mul_one]
      norm_num
  have heval : ∫ u in Set.Ioc 0 a, (2 : ℝ) * u ^ (-(1 / 2 : ℝ)) = 4 * √a := by
    rw [← intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    ring
  linarith

private lemma integral_Ioi_inv_mul_exp_neg_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ u in Set.Ioi a, u⁻¹ * Real.exp (-u) ≤ -Real.log a + Real.exp (-1) := by
  have hint1 : IntegrableOn (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) (Set.Ioc a 1) :=
    (((continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc a 1) ↦ (ha0.trans_le hu.1).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u : ℝ ↦ u⁻¹ * Real.exp (-u)) (Set.Ioi 1) := by
    refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
    · exact ((continuousOn_inv₀.mono fun u (hu : u ∈ Set.Ioi (1 : ℝ)) ↦
        (zero_lt_one.trans hu).ne').mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hu)),
        abs_of_pos (Real.exp_pos (-u))]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hu.le)
  have hsplit : ∫ u in Set.Ioi a, u⁻¹ * Real.exp (-u) =
      (∫ u in Set.Ioc a 1, u⁻¹ * Real.exp (-u)) + ∫ u in Set.Ioi 1, u⁻¹ * Real.exp (-u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha1, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi hint1 hint2]
  have hb1 : ∫ u in Set.Ioc a 1, u⁻¹ * Real.exp (-u) ≤ -Real.log a := by
    have hint_inv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioc a 1) :=
      (continuousOn_inv₀.mono fun u (hu : u ∈ Set.Icc a 1) ↦
        (ha0.trans_le hu.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    calc ∫ u in Set.Ioc a 1, u⁻¹ * Real.exp (-u)
        ≤ ∫ u in Set.Ioc a 1, u⁻¹ := by
          refine setIntegral_mono_on hint1 hint_inv measurableSet_Ioc fun u hu ↦ ?_
          exact mul_le_of_le_one_right (inv_nonneg.mpr (ha0.trans hu.1).le)
            (Real.exp_le_one_iff.mpr (by linarith [ha0.trans hu.1]))
      _ = ∫ u in a..1, u⁻¹ := (intervalIntegral.integral_of_le ha1).symm
      _ = Real.log (1 / a) := integral_inv_of_pos ha0 zero_lt_one
      _ = -Real.log a := by rw [one_div, Real.log_inv]
  have hb2 : ∫ u in Set.Ioi 1, u⁻¹ * Real.exp (-u) ≤ Real.exp (-1) := by
    calc ∫ u in Set.Ioi 1, u⁻¹ * Real.exp (-u)
        ≤ ∫ u in Set.Ioi 1, Real.exp (-u) := by
          refine setIntegral_mono_on hint2 (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi
            fun u hu ↦ ?_
          exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hu.le)
      _ = Real.exp (-1) := integral_exp_neg_Ioi 1
  linarith

/-- As `t → 0⁺`, `primeFullSum t - Real.log t⁻¹ - primeReciprocalSeriesConstant → 0`. -/
theorem tendsto_primeFullSum_sub_log_inv :
    Tendsto (fun t : ℝ ↦ primeFullSum t - Real.log t⁻¹ - primeReciprocalSeriesConstant)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heq : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      primeFullSum t - Real.log t⁻¹ - primeReciprocalSeriesConstant =
        ((∫ u in Set.Ioi (t * Real.log 2), Real.log u * Real.exp (-u)) -
            ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u)) +
          Real.log t⁻¹ * (Real.exp (-(t * Real.log 2)) - 1) +
          meisselMertensConstant * (Real.exp (-(t * Real.log 2)) - 1) +
          ∫ u in Set.Ioi (t * Real.log 2), (mertensSecondSum (Real.exp (u / t)) -
            Real.log (u / t) - meisselMertensConstant) * Real.exp (-u) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    let a : ℝ := t * Real.log 2
    have ha0 : 0 < a := mul_pos ht0 hlog2
    let f1 : ℝ → ℝ := fun u ↦ Real.log u * Real.exp (-u)
    let f2 : ℝ → ℝ := fun u ↦ Real.log t⁻¹ * Real.exp (-u)
    let f3 : ℝ → ℝ := fun u ↦ meisselMertensConstant * Real.exp (-u)
    let f4 : ℝ → ℝ := fun u ↦ (mertensSecondSum (Real.exp (u / t)) -
      Real.log (u / t) - meisselMertensConstant) * Real.exp (-u)
    have hint1 : IntegrableOn f1 (Set.Ioi a) :=
      integrableOn_log_mul_exp_neg_Ioi.mono_set (Set.Ioi_subset_Ioi ha0.le)
    have hint2 : IntegrableOn f2 (Set.Ioi a) := (integrableOn_exp_neg_Ioi a).const_mul _
    have hint3 : IntegrableOn f3 (Set.Ioi a) := (integrableOn_exp_neg_Ioi a).const_mul _
    have hint4 : IntegrableOn f4 (Set.Ioi a) := integrableOn_log_mul_exp_neg_sub ht0
    have hcongr : ∫ u in Set.Ioi a, mertensSecondSum (Real.exp (u / t)) * Real.exp (-u) =
        ∫ u in Set.Ioi a, (f1 u + f2 u + f3 u + f4 u) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := ha0.trans hu
      have hlog_div : Real.log (u / t) = Real.log u + Real.log t⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul hu0.ne' (inv_ne_zero ht0.ne')]
      simp only [f1, f2, f3, f4, hlog_div]
      ring
    have hsplit_int : ∫ u in Set.Ioi a, (f1 u + f2 u + f3 u + f4 u) =
        (∫ u in Set.Ioi a, f1 u) + (∫ u in Set.Ioi a, f2 u) +
          (∫ u in Set.Ioi a, f3 u) + (∫ u in Set.Ioi a, f4 u) := by
      rw [integral_add (f := fun u ↦ f1 u + f2 u + f3 u) (g := f4)
            ((hint1.add hint2).add hint3) hint4,
          integral_add (f := fun u ↦ f1 u + f2 u) (g := f3) (hint1.add hint2) hint3,
          integral_add (f := f1) (g := f2) hint1 hint2]
    rw [primeFullSum_eq_integral_exp ht0, hcongr, hsplit_int]
    simp only [f2, f3, integral_const_mul, integral_exp_neg_Ioi a]
    rw [primeReciprocalSeriesConstant_def]
    ring
  have hp1 : Tendsto (fun t : ℝ ↦ (∫ u in Set.Ioi (t * Real.log 2), Real.log u * Real.exp (-u)) -
      ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ 4 * √(t * Real.log 2)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hlog2))] with t ht hlt
      have ht0 : 0 < t := ht
      have hlt' : t < (Real.log 2)⁻¹ := hlt
      have ha0 : 0 < t * Real.log 2 := mul_pos ht0 hlog2
      have ha1 : t * Real.log 2 ≤ 1 := by
        calc t * Real.log 2 ≤ (Real.log 2)⁻¹ * Real.log 2 := by gcongr
          _ = 1 := inv_mul_cancel₀ hlog2.ne'
      have hsplit : ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) =
          (∫ u in Set.Ioc 0 (t * Real.log 2), Real.log u * Real.exp (-u)) +
            ∫ u in Set.Ioi (t * Real.log 2), Real.log u * Real.exp (-u) :=
        (Set.Ioc_union_Ioi_eq_Ioi ha0.le) ▸ setIntegral_union Set.Ioc_disjoint_Ioi_same
          measurableSet_Ioi (integrableOn_log_mul_exp_neg_Ioi.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_log_mul_exp_neg_Ioi.mono_set (Set.Ioi_subset_Ioi ha0.le))
      rw [Real.norm_eq_abs, hsplit,
        show (∫ u in Set.Ioi (t * Real.log 2), Real.log u * Real.exp (-u)) -
          ((∫ u in Set.Ioc 0 (t * Real.log 2), Real.log u * Real.exp (-u)) +
            ∫ u in Set.Ioi (t * Real.log 2), Real.log u * Real.exp (-u)) =
          -(∫ u in Set.Ioc 0 (t * Real.log 2), Real.log u * Real.exp (-u)) by ring, abs_neg]
      exact abs_integral_Ioc_log_mul_exp_neg_le ha0 ha1
    · have h0 : Tendsto (fun t : ℝ ↦ 4 * √(t * Real.log 2)) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (4 * √(0 * Real.log 2))) :=
        ((continuous_id.mul continuous_const).sqrt.const_mul 4).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using h0
  have hp2 : Tendsto (fun t : ℝ ↦ Real.log t⁻¹ * (Real.exp (-(t * Real.log 2)) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ Real.log 2 * (-(t * Real.log t)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht0 ht1
      have ht0' : 0 < t := ht0
      have ht1' : t < 1 := ht1
      have hlog_t : Real.log t ≤ 0 := Real.log_nonpos ht0'.le ht1'.le
      have hneg_le : -(t * Real.log 2) ≤ 0 := neg_nonpos.mpr (mul_nonneg ht0'.le hlog2.le)
      have hexp : 0 ≤ 1 - Real.exp (-(t * Real.log 2)) ∧
          1 - Real.exp (-(t * Real.log 2)) ≤ t * Real.log 2 :=
        ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr hneg_le),
          by linarith [Real.add_one_le_exp (-(t * Real.log 2))]⟩
      rw [Real.norm_eq_abs, abs_mul, Real.log_inv, abs_neg, abs_of_nonpos hlog_t,
        show |Real.exp (-(t * Real.log 2)) - 1| = 1 - Real.exp (-(t * Real.log 2)) from by
          rw [abs_sub_comm, abs_of_nonneg hexp.1]]
      calc -Real.log t * (1 - Real.exp (-(t * Real.log 2)))
          ≤ -Real.log t * (t * Real.log 2) := mul_le_mul_of_nonneg_left hexp.2 (by linarith)
        _ = Real.log 2 * (-(t * Real.log t)) := by ring
    · have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hmul.neg.const_mul (Real.log 2)
  have hp3 : Tendsto (fun t : ℝ ↦ meisselMertensConstant * (Real.exp (-(t * Real.log 2)) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont : Tendsto (fun t : ℝ ↦ meisselMertensConstant * (Real.exp (-(t * Real.log 2)) - 1))
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (meisselMertensConstant * (Real.exp (-(0 * Real.log 2)) - 1))) :=
      (Continuous.const_mul (by fun_prop) meisselMertensConstant).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using hcont
  have hp4 : Tendsto (fun t : ℝ ↦ ∫ u in Set.Ioi (t * Real.log 2),
      (mertensSecondSum (Real.exp (u / t)) - Real.log (u / t) -
        meisselMertensConstant) * Real.exp (-u))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ 15 * (-(t * Real.log (t * Real.log 2)) + t * Real.exp (-1)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hlog2))] with t ht0 hlt
      have ht0' : 0 < t := ht0
      have hlt' : t < (Real.log 2)⁻¹ := hlt
      have ha0 : 0 < t * Real.log 2 := mul_pos ht0' hlog2
      have ha1 : t * Real.log 2 ≤ 1 := by
        calc t * Real.log 2 ≤ (Real.log 2)⁻¹ * Real.log 2 := by gcongr
          _ = 1 := inv_mul_cancel₀ hlog2.ne'
      have hint_dom : IntegrableOn (fun u : ℝ ↦ (15 * t) * (u⁻¹ * Real.exp (-u)))
          (Set.Ioi (t * Real.log 2)) := by
        have h' : IntegrableOn (fun u : ℝ ↦ (15 / Real.log 2) * Real.exp (-u))
            (Set.Ioi (t * Real.log 2)) := (integrableOn_exp_neg_Ioi _).const_mul _
        refine h'.mono' ?_ ?_
        · exact ((continuousOn_inv₀.mono fun u (hu : u ∈ Set.Ioi (t * Real.log 2)) ↦
            (ha0.trans hu).ne').mul
              (Real.continuous_exp.comp continuous_neg).continuousOn).const_mul
            (15 * t) |>.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : t * Real.log 2 < u)
          have hu0 : 0 < u := ha0.trans hu
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hle : t * u⁻¹ ≤ (Real.log 2)⁻¹ := by
            calc t * u⁻¹ ≤ t * (t * Real.log 2)⁻¹ := by gcongr
              _ = (Real.log 2)⁻¹ := by field_simp
          calc 15 * t * (u⁻¹ * Real.exp (-u))
              = 15 * (t * u⁻¹) * Real.exp (-u) := by ring
            _ ≤ 15 * (Real.log 2)⁻¹ * Real.exp (-u) := by gcongr
            _ = 15 / Real.log 2 * Real.exp (-u) := by rw [div_eq_mul_inv]
      have hnorm : ‖∫ u in Set.Ioi (t * Real.log 2), (mertensSecondSum (Real.exp (u / t)) -
            Real.log (u / t) - meisselMertensConstant) * Real.exp (-u)‖ ≤
          ∫ u in Set.Ioi (t * Real.log 2), (15 * t) * (u⁻¹ * Real.exp (-u)) := by
        refine norm_integral_le_of_norm_le hint_dom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : t * Real.log 2 < u)
        have h2_lt : 2 < Real.exp (u / t) := by
          rw [← Real.exp_log two_pos]
          exact Real.exp_lt_exp.mpr ((lt_div_iff₀ ht0').mpr (by rwa [mul_comm]))
        have herr := abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2_lt.le
        rw [Real.log_exp] at herr
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-u))]
        calc |mertensSecondSum (Real.exp (u / t)) - Real.log (u / t) - meisselMertensConstant| *
              Real.exp (-u)
            ≤ (15 / (u / t)) * Real.exp (-u) := mul_le_mul_of_nonneg_right herr (Real.exp_pos _).le
          _ = 15 * t * (u⁻¹ * Real.exp (-u)) := by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
      calc ‖∫ u in Set.Ioi (t * Real.log 2), (mertensSecondSum (Real.exp (u / t)) -
            Real.log (u / t) - meisselMertensConstant) * Real.exp (-u)‖
          ≤ ∫ u in Set.Ioi (t * Real.log 2), (15 * t) * (u⁻¹ * Real.exp (-u)) := hnorm
        _ = (15 * t) * ∫ u in Set.Ioi (t * Real.log 2), u⁻¹ * Real.exp (-u) :=
            integral_const_mul _ _
        _ ≤ (15 * t) * (-Real.log (t * Real.log 2) + Real.exp (-1)) :=
            mul_le_mul_of_nonneg_left (integral_Ioi_inv_mul_exp_neg_le ha0 ha1) (by positivity)
        _ = 15 * (-(t * Real.log (t * Real.log 2)) + t * Real.exp (-1)) := by ring
    · have hm1 : Tendsto (fun t : ℝ ↦ t * Real.log (t * Real.log 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hmul : Tendsto (fun u : ℝ ↦ u * Real.log u) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
          simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        have hscale : Tendsto (fun t : ℝ ↦ t * Real.log 2) (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun t : ℝ ↦ t * Real.log 2) := by fun_prop
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact mul_pos ht hlog2
        have hcomp := (hmul.comp hscale).const_mul (Real.log 2)⁻¹
        simpa [mul_comm, mul_left_comm, mul_assoc, hlog2.ne'] using hcomp
      have hm2 : Tendsto (fun t : ℝ ↦ t * Real.exp (-1)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ t * Real.exp (-1)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (hm1.neg.add hm2).const_mul 15
  have hsum := ((hp1.add hp2).add hp3).add hp4
  simp only [add_zero] at hsum
  exact hsum.congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_of_tendsto_mul_log_two_mul {ι : Type*} {l : Filter ι} {y t : ι → ℝ}
    (hy : ∀ᶠ i in l, 1 ≤ y i) (ht : ∀ᶠ i in l, 0 < t i)
    (hyt : Tendsto (fun i ↦ t i * Real.log (2 * y i)) l (𝓝 0)) :
    Tendsto t l (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine squeeze_zero' (g := fun i ↦ t i * Real.log (2 * y i) / Real.log 2)
    (ht.mono fun _ h ↦ h.le) ?_ (by simpa using hyt.div_const (Real.log 2))
  filter_upwards [hy, ht] with i hyi hti
  have hlog_le : Real.log 2 ≤ Real.log (2 * y i) := Real.log_le_log two_pos (by linarith)
  rw [le_div_iff₀ hlog2]
  exact mul_le_mul_of_nonneg_left hlog_le hti.le

/-- **Prime Dirichlet tail approximation**: for any filter `l` and families `y, t : ι → ℝ`
eventually satisfying `1 ≤ y i`, `0 < t i`, and `t i * log (2 * y i) → 0`,
`primeTailSum (y i) (t i) - (log (t i)⁻¹ + primeReciprocalSeriesConstant - ∑_{p ≤ ⌊y i⌋₊} 1 / p)
→ 0`. -/
theorem tendsto_primeTailSum_sub_log_inv {ι : Type*} {l : Filter ι} {y t : ι → ℝ}
    (hy : ∀ᶠ i in l, 1 ≤ y i) (ht : ∀ᶠ i in l, 0 < t i)
    (hyt : Tendsto (fun i ↦ t i * Real.log (2 * y i)) l (𝓝 0)) :
    Tendsto (fun i ↦ primeTailSum (y i) (t i) -
      (Real.log (t i)⁻¹ + primeReciprocalSeriesConstant -
        ∑ p ∈ Nat.primesLE ⌊y i⌋₊, (p : ℝ)⁻¹)) l (𝓝 0) := by
  have ht_lim : Tendsto t l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_of_tendsto_mul_log_two_mul hy ht hyt
  have ht_zero : Tendsto t l (𝓝 0) := ht_lim.mono_right nhdsWithin_le_nhds
  have hfull : Tendsto (fun i ↦ primeFullSum (t i) - Real.log (t i)⁻¹ -
      primeReciprocalSeriesConstant) l (𝓝 0) :=
    tendsto_primeFullSum_sub_log_inv.comp ht_lim
  have hdiff : Tendsto (fun i ↦ ∑ p ∈ Nat.primesLE ⌊y i⌋₊,
      ((p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t i)))) l (𝓝 0) := by
    refine squeeze_zero' (g := fun i ↦ t i * Real.log (2 * y i) + 7 * t i) ?_ ?_ ?_
    · filter_upwards [ht] with i hti
      refine sum_nonneg fun p hp ↦ sub_nonneg.mpr ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      rw [← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    · filter_upwards [hy, ht] with i hyi hti
      calc (∑ p ∈ Nat.primesLE ⌊y i⌋₊, ((p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t i))))
          ≤ t i * (Real.log (2 * y i) + 7) := sum_primesLE_inv_sub_inv_rpow_le hyi hti.le
        _ = t i * Real.log (2 * y i) + 7 * t i := by ring
    · simpa using hyt.add (ht_zero.const_mul 7)
  have heq : ∀ᶠ i in l,
      primeTailSum (y i) (t i) -
        (Real.log (t i)⁻¹ + primeReciprocalSeriesConstant -
          ∑ p ∈ Nat.primesLE ⌊y i⌋₊, (p : ℝ)⁻¹) =
        (primeFullSum (t i) - Real.log (t i)⁻¹ - primeReciprocalSeriesConstant) +
          ∑ p ∈ Nat.primesLE ⌊y i⌋₊, ((p : ℝ)⁻¹ - (p : ℝ) ^ (-(1 + t i))) := by
    filter_upwards [ht] with i hti
    rw [primeTailSum_eq_primeFullSum_sub (y i) hti, sum_sub_distrib]
    ring
  simpa using (hfull.add hdiff).congr' (heq.mono fun _ h ↦ h.symm)

end PrimeDirichletSums

/-! ### Prime Difference Terms and Covariance Sum Asymptotics -/

section PrimeCovarianceSums

/-- The dyadic prime difference term `p ^ (-(1 / 2 + t)) - p ^ (-(1 / 2 + 2 * t))`. -/
noncomputable def primeDiffTerm (t : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-(1 / 2 + t)) - (p : ℝ) ^ (-(1 / 2 + 2 * t))

/-- Defining equation for `EulerProduct.primeDiffTerm`. -/
lemma primeDiffTerm_def (t : ℝ) (p : ℕ) :
    primeDiffTerm t p = (p : ℝ) ^ (-(1 / 2 + t)) - (p : ℝ) ^ (-(1 / 2 + 2 * t)) := rfl

@[simp, grind =]
lemma primeDiffTerm_one (t : ℝ) : primeDiffTerm t 1 = 0 := by
  simp [primeDiffTerm]

@[simp, grind =]
lemma primeDiffTerm_zero_left (p : ℕ) : primeDiffTerm 0 p = 0 := by
  simp [primeDiffTerm]

/-- Nonnegativity of `primeDiffTerm t p` for `0 ≤ t` and `1 ≤ p`. -/
theorem primeDiffTerm_nonneg {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ primeDiffTerm t p :=
  (inv_rpow_half_add_sub_two_mul_le (by exact_mod_cast hp) ht).1

/-- The prime covariance sum `∑_{p > y} primeDiffTerm t₁ p * primeDiffTerm t₂ p`. -/
noncomputable def primeCovSum (y t₁ t₂ : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then primeDiffTerm t₁ p * primeDiffTerm t₂ p else 0

/-- Defining equation for `EulerProduct.primeCovSum`. -/
lemma primeCovSum_def (y t₁ t₂ : ℝ) :
    primeCovSum y t₁ t₂ =
      ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then primeDiffTerm t₁ p * primeDiffTerm t₂ p else 0 :=
  rfl

@[simp, grind =]
lemma primeCovSum_zero_left (y t₂ : ℝ) : primeCovSum y 0 t₂ = 0 := by
  simp [primeCovSum_def]

@[simp, grind =]
lemma primeCovSum_zero_right (y t₁ : ℝ) : primeCovSum y t₁ 0 = 0 := by
  simp [primeCovSum_def]

/-- Symmetry of `primeCovSum` in its two shift arguments. -/
theorem primeCovSum_comm (y t₁ t₂ : ℝ) : primeCovSum y t₁ t₂ = primeCovSum y t₂ t₁ := by
  simp only [primeCovSum_def, mul_comm (primeDiffTerm t₁ _)]

/-- Every diagonal covariance sum `primeCovSum y t t` is nonnegative. -/
theorem primeCovSum_diag_nonneg (y t : ℝ) : 0 ≤ primeCovSum y t t :=
  tsum_nonneg fun _ ↦ by split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]

private lemma primeDiffTerm_mul_eq {p : ℕ} (hp : p.Prime) (t₁ t₂ : ℝ) :
    primeDiffTerm t₁ p * primeDiffTerm t₂ p =
      (p : ℝ) ^ (-(1 + (t₁ + t₂))) - (p : ℝ) ^ (-(1 + (t₁ + 2 * t₂))) -
        (p : ℝ) ^ (-(1 + (2 * t₁ + t₂))) + (p : ℝ) ^ (-(1 + (2 * t₁ + 2 * t₂))) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hmul (a b : ℝ) : (p : ℝ) ^ (-(1 / 2 + a)) * (p : ℝ) ^ (-(1 / 2 + b)) =
      (p : ℝ) ^ (-(1 + (a + b))) := by
    rw [← Real.rpow_add hp0]
    congr 1
    ring
  rw [primeDiffTerm_def, primeDiffTerm_def]
  calc ((p : ℝ) ^ (-(1 / 2 + t₁)) - (p : ℝ) ^ (-(1 / 2 + 2 * t₁))) *
        ((p : ℝ) ^ (-(1 / 2 + t₂)) - (p : ℝ) ^ (-(1 / 2 + 2 * t₂)))
      = (p : ℝ) ^ (-(1 / 2 + t₁)) * (p : ℝ) ^ (-(1 / 2 + t₂)) -
          (p : ℝ) ^ (-(1 / 2 + t₁)) * (p : ℝ) ^ (-(1 / 2 + 2 * t₂)) -
          (p : ℝ) ^ (-(1 / 2 + 2 * t₁)) * (p : ℝ) ^ (-(1 / 2 + t₂)) +
          (p : ℝ) ^ (-(1 / 2 + 2 * t₁)) * (p : ℝ) ^ (-(1 / 2 + 2 * t₂)) := by ring
    _ = (p : ℝ) ^ (-(1 + (t₁ + t₂))) - (p : ℝ) ^ (-(1 + (t₁ + 2 * t₂))) -
          (p : ℝ) ^ (-(1 + (2 * t₁ + t₂))) +
          (p : ℝ) ^ (-(1 + (2 * t₁ + 2 * t₂))) := by
        rw [hmul t₁ t₂, hmul t₁ (2 * t₂), hmul (2 * t₁) t₂, hmul (2 * t₁) (2 * t₂)]

/-- For `0 < t₁` and `0 < t₂`, the prime covariance product
`primeDiffTerm t₁ p * primeDiffTerm t₂ p` is summable over primes `p : ℕ`. -/
theorem summable_primeDiffTerm_mul {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    Summable (fun p : ℕ ↦ if p.Prime then primeDiffTerm t₁ p * primeDiffTerm t₂ p else 0) := by
  have hs1 := summable_prime_inv_one_add (by linarith : 0 < t₁ + t₂)
  have hs2 := summable_prime_inv_one_add (by linarith : 0 < t₁ + 2 * t₂)
  have hs3 := summable_prime_inv_one_add (by linarith : 0 < 2 * t₁ + t₂)
  have hs4 := summable_prime_inv_one_add (by linarith : 0 < 2 * t₁ + 2 * t₂)
  refine ((hs1.sub hs2).sub hs3 |>.add hs4).congr fun p ↦ ?_
  by_cases hp : p.Prime
  · simp [hp, primeDiffTerm_mul_eq hp]
  · simp [hp]

/-- For every cutoff `y` and `0 < t₁, 0 < t₂`, the restricted covariance product over primes `p > y`
is summable. -/
theorem summable_prime_gt_primeDiffTerm_mul (y : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    Summable (fun p : ℕ ↦
      if p.Prime ∧ y < (p : ℝ) then primeDiffTerm t₁ p * primeDiffTerm t₂ p else 0) := by
  refine (summable_primeDiffTerm_mul ht₁ ht₂).of_nonneg_of_le (fun p ↦ ?_) fun p ↦ ?_
  · by_cases hp : p.Prime <;> by_cases hpy : y < (p : ℝ)
    · rw [ite_eq_left ⟨hp, hpy⟩]
      exact mul_nonneg (primeDiffTerm_nonneg ht₁.le hp.one_le)
        (primeDiffTerm_nonneg ht₂.le hp.one_le)
    · simp [hp, hpy]
    · simp [hp]
    · simp [hp]
  · by_cases hp : p.Prime <;> by_cases hpy : y < (p : ℝ)
    · simp [hp, hpy]
    · rw [ite_eq_right (fun h ↦ hpy h.2), ite_eq_left hp]
      exact mul_nonneg (primeDiffTerm_nonneg ht₁.le hp.one_le)
        (primeDiffTerm_nonneg ht₂.le hp.one_le)
    · simp [hp]
    · simp [hp]

/-- Decomposition of `primeCovSum y t₁ t₂` into four `primeTailSum` terms. -/
theorem primeCovSum_eq_primeTailSum (y : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    primeCovSum y t₁ t₂ =
      primeTailSum y (t₁ + t₂) - primeTailSum y (t₁ + 2 * t₂) -
        primeTailSum y (2 * t₁ + t₂) + primeTailSum y (2 * t₁ + 2 * t₂) := by
  let g1 : ℕ → ℝ := fun p ↦ if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + (t₁ + t₂))) else 0
  let g2 : ℕ → ℝ := fun p ↦ if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + (t₁ + 2 * t₂))) else 0
  let g3 : ℕ → ℝ := fun p ↦ if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + (2 * t₁ + t₂))) else 0
  let g4 : ℕ → ℝ :=
    fun p ↦ if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-(1 + (2 * t₁ + 2 * t₂))) else 0
  have hs1 : Summable g1 := summable_prime_gt_inv_one_add y (by linarith : 0 < t₁ + t₂)
  have hs2 : Summable g2 := summable_prime_gt_inv_one_add y (by linarith : 0 < t₁ + 2 * t₂)
  have hs3 : Summable g3 := summable_prime_gt_inv_one_add y (by linarith : 0 < 2 * t₁ + t₂)
  have hs4 : Summable g4 := summable_prime_gt_inv_one_add y (by linarith : 0 < 2 * t₁ + 2 * t₂)
  rw [primeCovSum_def, primeTailSum_def, primeTailSum_def, primeTailSum_def, primeTailSum_def]
  change (∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then primeDiffTerm t₁ p * primeDiffTerm t₂ p else 0) =
    ∑' p, g1 p - ∑' p, g2 p - ∑' p, g3 p + ∑' p, g4 p
  rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3, ← ((hs1.sub hs2).sub hs3).tsum_add hs4]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p.Prime ∧ y < (p : ℝ)
  · simp [g1, g2, g3, g4, hp, primeDiffTerm_mul_eq hp.1]
  · simp [g1, g2, g3, g4, hp]

private lemma log_two_mul_le_three_mul_sqrt {y : ℝ} (hy : 1 ≤ y) :
    Real.log (2 * y) ≤ 3 * √y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hsq1 : 1 ≤ √y := Real.one_le_sqrt.mpr hy
  have hsq0 : 0 < √y := Real.sqrt_pos.mpr hy0
  have hlog_sq : Real.log (√y) ≤ √y := (Real.log_le_sub_one_of_pos hsq0).trans (by linarith)
  have hlog_y : Real.log y ≤ 2 * √y := by
    calc Real.log y = Real.log (√y ^ 2) := by rw [Real.sq_sqrt hy0.le]
      _ = 2 * Real.log (√y) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * √y := by linarith
  rw [Real.log_mul two_ne_zero hy0.ne']
  linarith [log_two_lt_one]

/-- Intermediate logarithmic-ratio asymptotic for `primeCovSum (y i) (t₁ i) (t₂ i)`:
whenever `1 ≤ y i`, `0 < t₁ i`, `0 < t₂ i`, and `√(y i) * (t₁ i + t₂ i) → 0`,
`primeCovSum (y i) (t₁ i) (t₂ i)` approaches
`log ((t₂ i + 2 * t₁ i) / (t₂ i + t₁ i)) + log ((2 * t₂ i + t₁ i) / (2 * t₂ i + 2 * t₁ i))`. -/
theorem tendsto_primeCovSum_sub_log_ratio {ι : Type*} {l : Filter ι} {y t₁ t₂ : ι → ℝ}
    (hy : ∀ᶠ i in l, 1 ≤ y i) (ht₁ : ∀ᶠ i in l, 0 < t₁ i) (ht₂ : ∀ᶠ i in l, 0 < t₂ i)
    (hyt : Tendsto (fun i ↦ √(y i) * (t₁ i + t₂ i)) l (𝓝 0)) :
    Tendsto (fun i ↦ primeCovSum (y i) (t₁ i) (t₂ i) -
      (Real.log ((t₂ i + 2 * t₁ i) / (t₂ i + t₁ i)) +
        Real.log ((2 * t₂ i + t₁ i) / (2 * t₂ i + 2 * t₁ i)))) l (𝓝 0) := by
  have hscale_log : ∀ {c : ℝ}, 0 ≤ c → ∀ {s : ι → ℝ},
      (∀ᶠ i in l, 0 < s i) → (∀ᶠ i in l, s i ≤ c * (t₁ i + t₂ i)) →
      Tendsto (fun i ↦ s i * Real.log (2 * y i)) l (𝓝 0) := by
    intro c hc s hs hsc
    refine squeeze_zero' (g := fun i ↦ (3 * c) * (√(y i) * (t₁ i + t₂ i))) ?_ ?_
      (by simpa using hyt.const_mul (3 * c))
    · filter_upwards [hy, hs] with i hyi hsi
      exact mul_nonneg hsi.le (Real.log_nonneg (by linarith))
    · filter_upwards [hy, ht₁, ht₂, hs, hsc] with i hyi h1i h2i hsi hsci
      calc s i * Real.log (2 * y i)
          ≤ (c * (t₁ i + t₂ i)) * (3 * √(y i)) :=
            mul_le_mul hsci (log_two_mul_le_three_mul_sqrt hyi)
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = (3 * c) * (√(y i) * (t₁ i + t₂ i)) := by ring
  have h1 := tendsto_primeTailSum_sub_log_inv (t := fun i ↦ t₁ i + t₂ i) hy
    (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
    (hscale_log (c := 1) zero_le_one (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
      (Eventually.of_forall fun i ↦ by linarith))
  have h2 := tendsto_primeTailSum_sub_log_inv (t := fun i ↦ t₁ i + 2 * t₂ i) hy
    (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
    (hscale_log (c := 2) zero_le_two (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
      (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith))
  have h3 := tendsto_primeTailSum_sub_log_inv (t := fun i ↦ 2 * t₁ i + t₂ i) hy
    (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
    (hscale_log (c := 2) zero_le_two (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
      (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith))
  have h4 := tendsto_primeTailSum_sub_log_inv (t := fun i ↦ 2 * t₁ i + 2 * t₂ i) hy
    (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
    (hscale_log (c := 2) zero_le_two (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith)
      (by filter_upwards [ht₁, ht₂] with i h1 h2; linarith))
  have hcomb := ((h1.sub h2).sub h3).add h4
  simp only [sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [ht₁, ht₂] with i h1i h2i
  rw [primeCovSum_eq_primeTailSum (y i) h1i h2i]
  have hp1 : 0 < t₂ i + t₁ i := by linarith
  have hp2 : 0 < t₂ i + 2 * t₁ i := by linarith
  have hp3 : 0 < 2 * t₂ i + t₁ i := by linarith
  have hp4 : 0 < 2 * t₂ i + 2 * t₁ i := by linarith
  have hlog_id : Real.log (t₁ i + t₂ i)⁻¹ - Real.log (t₁ i + 2 * t₂ i)⁻¹ -
      Real.log (2 * t₁ i + t₂ i)⁻¹ + Real.log (2 * t₁ i + 2 * t₂ i)⁻¹ =
      Real.log ((t₂ i + 2 * t₁ i) / (t₂ i + t₁ i)) +
        Real.log ((2 * t₂ i + t₁ i) / (2 * t₂ i + 2 * t₁ i)) := by
    rw [Real.log_inv, Real.log_inv, Real.log_inv, Real.log_inv,
      Real.log_div hp2.ne' hp1.ne', Real.log_div hp3.ne' hp4.ne',
      show t₂ i + t₁ i = t₁ i + t₂ i by ring, show 2 * t₂ i + t₁ i = t₁ i + 2 * t₂ i by ring,
      show t₂ i + 2 * t₁ i = 2 * t₁ i + t₂ i by ring,
      show 2 * t₂ i + 2 * t₁ i = 2 * t₁ i + 2 * t₂ i by ring]
    ring
  rw [← hlog_id]
  ring

/-- **Diagonal prime covariance limit**: under `1 ≤ y i`, `0 < t i`, and `√(y i) * t i → 0`,
`primeCovSum (y i) (t i) (t i) → log (9 / 8)`. -/
theorem tendsto_primeCovSum_diag {ι : Type*} {l : Filter ι} {y t : ι → ℝ}
    (hy : ∀ᶠ i in l, 1 ≤ y i) (ht : ∀ᶠ i in l, 0 < t i)
    (hyt : Tendsto (fun i ↦ √(y i) * t i) l (𝓝 0)) :
    Tendsto (fun i ↦ primeCovSum (y i) (t i) (t i)) l (𝓝 (Real.log (9 / 8))) := by
  have hsum : Tendsto (fun i ↦ √(y i) * (t i + t i)) l (𝓝 0) := by
    simpa [mul_add, ← two_mul, mul_left_comm] using hyt.const_mul 2
  have hmain := tendsto_primeCovSum_sub_log_ratio hy ht ht hsum
  have heq : ∀ᶠ i in l,
      primeCovSum (y i) (t i) (t i) - Real.log (9 / 8) =
        primeCovSum (y i) (t i) (t i) -
          (Real.log ((t i + 2 * t i) / (t i + t i)) +
            Real.log ((2 * t i + t i) / (2 * t i + 2 * t i))) := by
    filter_upwards [ht] with i hti
    have hne : t i ≠ 0 := hti.ne'
    have hr1 : (t i + 2 * t i) / (t i + t i) = 3 / 2 := by field_simp; ring
    have hr2 : (2 * t i + t i) / (2 * t i + 2 * t i) = 3 / 4 := by field_simp; ring
    rw [hr1, hr2, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  simpa using (hmain.congr' (heq.mono fun _ h ↦ h.symm)).add_const (Real.log (9 / 8))

/-- **Off-diagonal prime covariance limit**: under `1 ≤ y i`, `0 < t₁ i`, `0 < t₂ i`,
`t₂ i / t₁ i → ∞`, and `√(y i) * t₂ i → 0`, `primeCovSum (y i) (t₁ i) (t₂ i) → 0`. -/
theorem tendsto_primeCovSum_offDiag {ι : Type*} {l : Filter ι} {y t₁ t₂ : ι → ℝ}
    (hy : ∀ᶠ i in l, 1 ≤ y i) (ht₁ : ∀ᶠ i in l, 0 < t₁ i) (ht₂ : ∀ᶠ i in l, 0 < t₂ i)
    (hratio : Tendsto (fun i ↦ t₂ i / t₁ i) l atTop)
    (hyt₂ : Tendsto (fun i ↦ √(y i) * t₂ i) l (𝓝 0)) :
    Tendsto (fun i ↦ primeCovSum (y i) (t₁ i) (t₂ i)) l (𝓝 0) := by
  have hinv_ratio : Tendsto (fun i ↦ t₁ i / t₂ i) l (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hratio).congr fun i ↦ by
      rw [Function.comp_apply, inv_div]
  have hle : ∀ᶠ i in l, t₁ i ≤ t₂ i := by
    filter_upwards [ht₁, hratio.eventually (eventually_ge_atTop (1 : ℝ))] with i h1i hri
    exact (one_le_div h1i).mp hri
  have hsum : Tendsto (fun i ↦ √(y i) * (t₁ i + t₂ i)) l (𝓝 0) := by
    refine squeeze_zero' (g := fun i ↦ 2 * (√(y i) * t₂ i)) ?_ ?_ (by simpa using hyt₂.const_mul 2)
    · filter_upwards [ht₁, ht₂] with i h1i h2i
      exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    · filter_upwards [hle] with i hlei
      calc √(y i) * (t₁ i + t₂ i) ≤ √(y i) * (t₂ i + t₂ i) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = 2 * (√(y i) * t₂ i) := by ring
  have hmain := tendsto_primeCovSum_sub_log_ratio hy ht₁ ht₂ hsum
  have hr1 : Tendsto (fun i ↦ Real.log ((t₂ i + 2 * t₁ i) / (t₂ i + t₁ i))) l (𝓝 0) := by
    have hq : Tendsto (fun i ↦ (1 + 2 * (t₁ i / t₂ i)) / (1 + (t₁ i / t₂ i))) l (𝓝 1) := by
      convert (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_ratio.const_mul 2)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_ratio) (by norm_num)) using 1
      norm_num
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [ht₁, ht₂] with i h1i h2i
    have hne : t₂ i ≠ 0 := h2i.ne'
    have hden1 : 1 + t₁ i / t₂ i ≠ 0 := by positivity
    have hden2 : t₂ i + t₁ i ≠ 0 := by linarith
    rw [Function.comp_apply]
    congr 1
    field_simp
  have hr2 : Tendsto (fun i ↦ Real.log ((2 * t₂ i + t₁ i) / (2 * t₂ i + 2 * t₁ i))) l (𝓝 0) := by
    have hq : Tendsto (fun i ↦ (2 + (t₁ i / t₂ i)) / (2 + 2 * (t₁ i / t₂ i))) l (𝓝 1) := by
      convert (((tendsto_const_nhds (x := (2 : ℝ))).add hinv_ratio).div
        ((tendsto_const_nhds (x := (2 : ℝ))).add (hinv_ratio.const_mul 2)) (by norm_num)) using 1
      norm_num
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [ht₁, ht₂] with i h1i h2i
    have hne : t₂ i ≠ 0 := h2i.ne'
    have hden1 : 2 + 2 * (t₁ i / t₂ i) ≠ 0 := by positivity
    have hden2 : 2 * t₂ i + 2 * t₁ i ≠ 0 := by linarith
    rw [Function.comp_apply]
    congr 1
    field_simp
  simpa using (hmain.add (hr1.add hr2))

end PrimeCovarianceSums

/-! ### Active Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `primeFullSum 1 > 0` (the prime `2` contributes `1 / 4`). -/
theorem primeFullSum_one_pos : 0 < primeFullSum 1 := by
  have hs := summable_prime_inv_one_add zero_lt_one
  have hle := hs.sum_le_tsum ({2} : Finset ℕ) (fun _ _ ↦ by split_ifs <;> positivity)
  rw [sum_singleton, ite_eq_left Nat.prime_two, ← primeFullSum_def] at hle
  norm_num at hle
  linarith

/-- Positive witness: `primeTailSum 2 1 > 0` (the prime `3` contributes `1 / 9`). -/
theorem primeTailSum_two_one_pos : 0 < primeTailSum 2 1 := by
  have hs := summable_prime_gt_inv_one_add 2 zero_lt_one
  have hle := hs.sum_le_tsum ({3} : Finset ℕ) (fun _ _ ↦ by split_ifs <;> positivity)
  rw [sum_singleton, ite_eq_left ⟨Nat.prime_three, by norm_num⟩, ← primeTailSum_def] at hle
  norm_num at hle
  linarith

/-- Strict truncation witness: `primeTailSum 3 1 < primeFullSum 1`. -/
theorem primeTailSum_three_one_lt_primeFullSum_one : primeTailSum 3 1 < primeFullSum 1 := by
  rw [primeTailSum_eq_primeFullSum_sub 3 zero_lt_one]
  have hmem : 2 ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊ := Nat.mem_primesLE.mpr ⟨by norm_num, Nat.prime_two⟩
  have hpos : 0 < ∑ p ∈ Nat.primesLE ⌊(3 : ℝ)⌋₊, (p : ℝ) ^ (-(1 + (1 : ℝ))) :=
    sum_pos' (fun _ _ ↦ by positivity) ⟨2, hmem, by positivity⟩
  linarith

/-- Positive witness: `primeCovSum 2 1 1 > 0` (the prime `3` contributes
`(3 ^ (-(3/2)) - 3 ^ (-(5/2)))^2`). -/
theorem primeCovSum_two_one_one_pos : 0 < primeCovSum 2 1 1 := by
  have hs := summable_prime_gt_primeDiffTerm_mul 2 zero_lt_one zero_lt_one
  have hle := hs.sum_le_tsum ({3} : Finset ℕ) fun _ _ ↦ by
    split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]
  rw [sum_singleton, ite_eq_left ⟨Nat.prime_three, by norm_num⟩, ← primeCovSum_def] at hle
  have hne : primeDiffTerm 1 3 ≠ 0 := by
    rw [primeDiffTerm_def]
    have hlt : (3 : ℝ) ^ (-(1 / 2 + 2 * (1 : ℝ))) < (3 : ℝ) ^ (-(1 / 2 + (1 : ℝ))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    exact (sub_pos.mpr hlt).ne'
  linarith [mul_self_pos.mpr hne]

/-- Active limit witness: applying `tendsto_primeCovSum_diag` to `y = 1` and `t n = 1 / (n + 1)`
recovers `primeCovSum 1 (1 / (n + 1)) (1 / (n + 1)) → Real.log (9 / 8)`. -/
theorem tendsto_primeCovSum_diag_one_inv_succ :
    Tendsto (fun n : ℕ ↦ primeCovSum 1 (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (Real.log (9 / 8))) := by
  refine tendsto_primeCovSum_diag (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  simpa only [Real.sqrt_one, one_mul] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

/-- Negative summability witness: the `t = 0` boundary of `summable_prime_inv_one_add` fails,
since the prime reciprocal series diverges. -/
theorem not_summable_prime_inv_one_add_zero :
    ¬ Summable (fun p : ℕ ↦ if p.Prime then (p : ℝ) ^ (-(1 + (0 : ℝ))) else 0) := by
  have h : (fun p : ℕ ↦ if p.Prime then (p : ℝ) ^ (-(1 + (0 : ℝ))) else 0) =
      fun p : ℕ ↦ if p.Prime then (1 / (p : ℝ)) else 0 := by
    ext p
    simp [Real.rpow_neg_one, one_div]
  rw [h, ← Nat.Primes.summable_iff_summable_ite]
  exact Nat.Primes.not_summable_one_div

/-- Negative witness for `inv_rpow_half_add_sub_two_mul_le`: dropping `0 ≤ t` allows
`primeDiffTerm (-1) 2 < 0`. -/
theorem primeDiffTerm_neg_one_two_neg : primeDiffTerm (-1) 2 < 0 := by
  rw [primeDiffTerm_def]
  have hlt : (2 : ℝ) ^ (-(1 / 2 + (-1 : ℝ))) < (2 : ℝ) ^ (-(1 / 2 + 2 * (-1 : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  linarith

end Witnesses

end EulerProduct
