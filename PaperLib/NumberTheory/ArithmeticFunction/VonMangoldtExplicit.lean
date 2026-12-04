module

public import PaperLib.NumberTheory.ArithmeticFunction.PerronLogFormula

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp

/-!
# Explicit Second-Order von Mangoldt Formula and Constant Certification

This module completes the unconditional explicit formula for the second-order von Mangoldt
logarithmic sum $L_2(y) = \sum_{1 \le n \le \lfloor y \rfloor_+} (\Lambda(n) / n) \log(y / n)$ by
identifying the $\log y$ coefficient as $-\gamma$ and the constant term $c_1$ as
$\gamma^2 - a_\infty = \gamma^2 + 2 \gamma_1$, where $\gamma$ is the Euler--Mascheroni constant
and $\gamma_1$ is the first Stieltjes constant. It also certifies five-digit numerical bounds for
both $\gamma$ and $c_1$ via antitone Chebyshev integral inequalities and kernel-verified fixed-point
logarithm sums at $k = 200$. All results hold unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ArithmeticFunction.vonMangoldtLogConst`: the constant term $c_1$ in the second-order
  explicit formula for $L_2(y)$.

## Main results

- `PaperLib.ArithmeticFunction.vonMangoldtLogSum_eq_explicit`: unconditional second-order explicit
  formula for $L_2(y)$ ($y \ge 1$).
- `PaperLib.ArithmeticFunction.vonMangoldtLogConst_eq_eulerMascheroni_sq_sub_stieltjes`:
  identification of $c_1 = \gamma^2 - a_\infty$ with the Stieltjes limit $a_\infty = -2 \gamma_1$.
- `PaperLib.ArithmeticFunction.vonMangoldtLogConst_bounds`,
  `PaperLib.ArithmeticFunction.vonMangoldtLogConst_pos`: certified bounds and positivity for $c_1$
  and $\gamma$.

## References

- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986.
- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ArithmeticFunction BigOperators Interval

namespace PaperLib.ArithmeticFunction

/-! ### 1. Constant Definition and Summability Helpers -/

/-- The constant term $c_1$ in the second-order explicit formula for $L_2(y)$:
$c_1 = \sum_{k = 1}^\infty (2 k + 1)^{-2} + \frac{1}{2} \sum_\rho m(\rho)\,
\mathrm{Re}((\rho - 1)^{-2} + \rho^{-2})$. -/
noncomputable def vonMangoldtLogConst : ℝ :=
  (∑' k : ℕ, (1 : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) +
    (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
        (((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2).re)

/-- Definitional expansion of `vonMangoldtLogConst`. -/
theorem vonMangoldtLogConst_eq :
    vonMangoldtLogConst =
      (∑' k : ℕ, (1 : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) +
        (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2).re) := by
  rfl

private lemma summable_inv_odd_sq_c :
    Summable (fun k : ℕ ↦ (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) := by
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine Summable.of_norm_bounded hshift (fun k ↦ ?_)
  rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div]
  refine inv_anti₀ (by positivity) ?_
  have hk : ((k + 1 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ 2 * (k + 1) + 1)
  gcongr

private lemma summable_zetaZero_inv_sq_c :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) := by
  have h1 := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))
  have h0 := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))
  refine (h1.add h0).congr (fun ρ ↦ ?_)
  rw [show (1 - (ρ : ℂ)) ^ 2 = ((ρ : ℂ) - 1) ^ 2 by ring,
    show (0 - (ρ : ℂ)) ^ 2 = (ρ : ℂ) ^ 2 by ring]
  ring

private lemma summable_zetaZero_inv_sub_c :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) * (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) := by
  have h1 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))).norm
  have h0 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))).norm
  refine Summable.of_norm_bounded ((h1.add h0).mul_left (1 / 2 : ℝ)) (fun ρ ↦ ?_)
  have him := Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
    (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  have hρ_ne : (ρ : ℂ) ≠ 0 := by intro h; simp [h] at him
  have hρ1_ne : (ρ : ℂ) - 1 ≠ 0 := by
    intro h; have h' := congr_arg Complex.im h
    simp only [sub_im, one_im, zero_im, sub_zero] at h'; exact him h'
  have heq : ((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹ = 1 / (((ρ : ℂ) - 1) * (ρ : ℂ)) := by
    field_simp [hρ_ne, hρ1_ne]; ring
  rw [heq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast]
  have hab : 1 / (‖(ρ : ℂ) - 1‖ * ‖(ρ : ℂ)‖) ≤
      (1 / 2 : ℝ) * (1 / ‖(ρ : ℂ) - 1‖ ^ 2 + 1 / ‖(ρ : ℂ)‖ ^ 2) := by
    have hsq : 0 ≤ (‖(ρ : ℂ) - 1‖⁻¹ - ‖(ρ : ℂ)‖⁻¹) ^ 2 := sq_nonneg _
    have hmid : ‖(ρ : ℂ) - 1‖⁻¹ * ‖(ρ : ℂ)‖⁻¹ ≤
        (1 / 2 : ℝ) * ((‖(ρ : ℂ) - 1‖⁻¹) ^ 2 + (‖(ρ : ℂ)‖⁻¹) ^ 2) := by linarith
    simpa only [one_div, mul_inv, inv_pow] using hmid
  calc
    (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * (1 / (‖(ρ : ℂ) - 1‖ * ‖(ρ : ℂ)‖))
        ≤ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            ((1 / 2 : ℝ) * (1 / ‖(ρ : ℂ) - 1‖ ^ 2 + 1 / ‖(ρ : ℂ)‖ ^ 2)) := by gcongr
    _ = (1 / 2 : ℝ) *
          (‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (1 - (ρ : ℂ)) ^ 2‖ +
            ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (0 - (ρ : ℂ)) ^ 2‖) := by
        simp only [norm_div, norm_pow, Complex.norm_natCast,
          show 1 - (ρ : ℂ) = -((ρ : ℂ) - 1) by ring, norm_neg, zero_sub]
        ring

private lemma summable_zetaZero_y_div_sq_c {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 + (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2)) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have h1 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))).norm
  have h0 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))).norm
  refine Summable.of_norm_bounded (h1.add h0) (fun ρ ↦ ?_)
  have hre := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
    (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  have hle1 : ‖(y : ℂ) ^ ((ρ : ℂ) - 1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by simp; linarith)
  have hle2 : ‖(y : ℂ) ^ (-(ρ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by simp; linarith)
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_div, show (1 - (ρ : ℂ)) ^ 2 = ((ρ : ℂ) - 1) ^ 2 by ring,
      ← mul_div_assoc]
    calc
      ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * ‖(y : ℂ) ^ ((ρ : ℂ) - 1)‖ /
          ‖((ρ : ℂ) - 1) ^ 2‖
          ≤ ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * 1 / ‖((ρ : ℂ) - 1) ^ 2‖ := by
            gcongr
      _ = ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ / ‖((ρ : ℂ) - 1) ^ 2‖ := by
            rw [mul_one]
  · rw [norm_mul, norm_div, norm_div, show (0 - (ρ : ℂ)) ^ 2 = (ρ : ℂ) ^ 2 by ring,
      ← mul_div_assoc]
    calc
      ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * ‖(y : ℂ) ^ (-(ρ : ℂ))‖ / ‖(ρ : ℂ) ^ 2‖
          ≤ ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ * 1 / ‖(ρ : ℂ) ^ 2‖ := by gcongr
      _ = ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ)‖ / ‖(ρ : ℂ) ^ 2‖ := by rw [mul_one]

private lemma re_vonMangoldtLogConst_complex :
    ((∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) +
      (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)).re =
      vonMangoldtLogConst := by
  rw [Complex.add_re, Complex.re_tsum summable_inv_odd_sq_c,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.re_tsum summable_zetaZero_inv_sq_c, vonMangoldtLogConst_eq]
  congr 1
  · refine tsum_congr (fun k ↦ ?_)
    have hcast : (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 =
        (((1 : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  · congr 1
    refine tsum_congr (fun ρ ↦ ?_)
    have hcast : (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) =
        ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]

/-! ### 2. Identification of $A_0 = -\gamma$ and $c_1 = \gamma^2 - a_\infty$ -/

private lemma hasDerivAt_stieltjes_term (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    HasDerivAt (fun u : ℝ ↦ u * ZetaAsymptotics.term (n + 1) u)
      (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
        (x - ((n : ℝ) + 1)) * (1 - s * Real.log x) / x ^ (s + 1)) s := by
  have hfn : (fun u : ℝ ↦ u * ZetaAsymptotics.term (n + 1) u) =
      fun u : ℝ ↦ ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
        u * ((x - ((n : ℝ) + 1)) / x ^ (u + 1)) := by
    ext u
    simp only [ZetaAsymptotics.term, Nat.cast_add, Nat.cast_one,
      ← intervalIntegral.integral_const_mul]
    congr 1; ring
  rw [hfn]
  have hab : ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) := by linarith
  let F : ℝ → ℝ → ℝ := fun u x ↦ u * ((x - ((n : ℝ) + 1)) / x ^ (u + 1))
  let F' : ℝ → ℝ → ℝ := fun u x ↦ (x - ((n : ℝ) + 1)) * (1 - u * Real.log x) / x ^ (u + 1)
  let bound : ℝ → ℝ := fun x ↦ (1 + 2 * Real.log x) / x ^ (3 / 2 : ℝ)
  have hF_cont : ∀ u : ℝ, ContinuousOn (F u) (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) := fun u ↦
    continuousOn_const.mul (ContinuousOn.div (by fun_prop)
      (ContinuousOn.rpow_const (by fun_prop) (fun x hx ↦ Or.inl (by linarith [hx.1])))
      (fun x hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne'))
  have hlog_cont : ContinuousOn Real.log (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
    Real.continuousOn_log.mono (fun x hx ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1])
  have hF'_cont : ContinuousOn (F' s) (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
    ContinuousOn.div
      (ContinuousOn.mul (by fun_prop) (continuousOn_const.sub (continuousOn_const.mul hlog_cont)))
      (ContinuousOn.rpow_const (by fun_prop) (fun x hx ↦ Or.inl (by linarith [hx.1])))
      (fun x hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne')
  have hbound_cont : ContinuousOn bound (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) :=
    ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul hlog_cont))
      (ContinuousOn.rpow_const (by fun_prop) (fun x hx ↦ Or.inl (by linarith [hx.1])))
      (fun x hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne')
  have hdom : ∀ᵐ x ∂volume, x ∈ uIoc ((n : ℝ) + 1) ((n : ℝ) + 2) →
      ∀ u ∈ Ioo (1 / 2 : ℝ) 2, ‖F' u x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall (fun x hx u hu ↦ ?_)
    rw [uIoc_of_le hab] at hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hxm : |x - ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h1u : |1 - u * Real.log x| ≤ 1 + 2 * Real.log x := by
      have htri := abs_sub (1 : ℝ) (u * Real.log x)
      rw [abs_of_pos zero_lt_one, abs_of_nonneg (mul_nonneg (by linarith [hu.1]) hlog_nn)] at htri
      nlinarith [hu.2]
    have hpow : x ^ (3 / 2 : ℝ) ≤ x ^ (u + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.1])
    simp only [F', bound, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    calc |x - ((n : ℝ) + 1)| * |1 - u * Real.log x| / x ^ (u + 1)
        ≤ 1 * (1 + 2 * Real.log x) / x ^ (3 / 2 : ℝ) := by gcongr
      _ = (1 + 2 * Real.log x) / x ^ (3 / 2 : ℝ) := by rw [one_mul]
  have hderiv : ∀ᵐ x ∂volume, x ∈ uIoc ((n : ℝ) + 1) ((n : ℝ) + 2) →
      ∀ u ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt (fun v ↦ F v x) (F' u x) u := by
    refine Filter.Eventually.of_forall (fun x hx u _ ↦ ?_)
    rw [uIoc_of_le hab] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hid : HasDerivAt (fun v : ℝ ↦ v) 1 u := hasDerivAt_id u
    have h1 : HasDerivAt (fun v : ℝ ↦ -(v + 1)) (-1) u := (hid.add_const (1 : ℝ)).neg
    have hpow_d : HasDerivAt (fun v : ℝ ↦ x ^ (-(v + 1)))
        (Real.log x * (-1) * x ^ (-(u + 1))) u := h1.const_rpow hx_pos
    convert (hid.mul hpow_d).mul_const (x - ((n : ℝ) + 1)) using 1
    · ext v; simp only [F, Pi.mul_apply, Real.rpow_neg hx_pos.le, div_eq_mul_inv]; ring
    · simp only [F', Real.rpow_neg hx_pos.le, div_eq_mul_inv]; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hs)
    (Filter.Eventually.of_forall fun u ↦
      ((hF_cont u).mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hF_cont s).intervalIntegrable_of_Icc hab)
    ((hF'_cont.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc)
    hdom (hbound_cont.intervalIntegrable_of_Icc hab) hderiv).2

private lemma integral_stieltjes_unit (j : ℕ) (hj : 1 ≤ j) :
    ∫ x in (j : ℝ)..((j : ℝ) + 1), (x - (j : ℝ)) * (Real.log x - 1) / x ^ 2 =
      Real.log ((j : ℝ) + 1) ^ 2 / 2 - Real.log (j : ℝ) ^ 2 / 2 -
        Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  let G : ℝ → ℝ := fun x ↦ Real.log x ^ 2 / 2 - Real.log x + (j : ℝ) * (Real.log x / x)
  have hderiv : ∀ x ∈ uIcc (j : ℝ) ((j : ℝ) + 1),
      HasDerivAt G ((x - (j : ℝ)) * (Real.log x - 1) / x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hj_pos hx.1
    have hlog := Real.hasDerivAt_log hx_pos.ne'
    have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log t ^ 2 / 2) (Real.log x / x) x := by
      convert (hlog.pow 2).div_const 2 using 1
      simp only [Nat.reduceSub, pow_one, div_eq_mul_inv]; ring
    have hdiv : HasDerivAt (fun t : ℝ ↦ Real.log t / t) ((1 - Real.log x) / x ^ 2) x := by
      convert hlog.div (hasDerivAt_id x) hx_pos.ne' using 1
      · ext t; simp
      · simp only [id_eq, inv_mul_cancel₀ hx_pos.ne', mul_one]
    convert (hlog2.sub hlog).add (hdiv.const_mul (j : ℝ)) using 1
    field_simp [hx_pos.ne']; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x - (j : ℝ)) * (Real.log x - 1) / x ^ 2)
      volume (j : ℝ) ((j : ℝ) + 1) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (x - (j : ℝ)) * (Real.log x - 1) / x ^ 2)
        (Icc (j : ℝ) ((j : ℝ) + 1)) :=
      ContinuousOn.div
        (ContinuousOn.mul (by fun_prop)
          ((Real.continuousOn_log.mono (fun x hx ↦ by
            simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1])).sub continuousOn_const))
        (by fun_prop) (fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1]))
    exact hcont.intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G]
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hj_pos.ne', hj1_ne]; ring

private lemma hasDerivAt_riemannZeta₀_real_at_one :
    ∃ a : ℝ,
      Tendsto (fun k : ℕ ↦
        Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
          Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 a) ∧
      deriv riemannZeta₀ 1 = ((a / 2 : ℝ) : ℂ) := by
  let g : ℕ → ℝ → ℝ := fun n s ↦ s * ZetaAsymptotics.term (n + 1) s
  let g' : ℕ → ℝ → ℝ := fun n s ↦
    ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
      (x - ((n : ℝ) + 1)) * (1 - s * Real.log x) / x ^ (s + 1)
  have hu_sum : Summable (fun n : ℕ ↦ 9 * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
    exact (hshift.mul_left 9).congr (fun n ↦ by rw [Real.rpow_neg (by positivity)]; push_cast; rfl)
  have hbound : ∀ n : ℕ, ∀ s ∈ Ioo (1 / 2 : ℝ) 2,
      ‖g' n s‖ ≤ 9 * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
    intro n s hs
    have hab : ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) := by linarith
    have hpt : ∀ x ∈ Ioc ((n : ℝ) + 1) ((n : ℝ) + 2),
        ‖(x - ((n : ℝ) + 1)) * (1 - s * Real.log x) / x ^ (s + 1)‖ ≤
          9 * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
      intro x hx
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hlog_le : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hx_pos] at h1; linarith
      have hxm : |x - ((n : ℝ) + 1)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
      have h1s : |1 - s * Real.log x| ≤ 9 * x ^ (1 / 4 : ℝ) := by
        have htri := abs_sub (1 : ℝ) (s * Real.log x)
        rw [abs_of_pos zero_lt_one, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) hlog_nn)] at htri
        have hx14 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        nlinarith [hs.2, hlog_le]
      have hpow : x ^ (3 / 2 : ℝ) ≤ x ^ (s + 1) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hs.1])
      simp only [Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      have hrp : x ^ (-(5 / 4 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le (by norm_num)
      calc |x - ((n : ℝ) + 1)| * |1 - s * Real.log x| / x ^ (s + 1)
          ≤ 1 * (9 * x ^ (1 / 4 : ℝ)) / x ^ (3 / 2 : ℝ) := by gcongr
        _ = 9 * x ^ (-(5 / 4 : ℝ)) := by
              rw [one_mul, mul_div_assoc, ← Real.rpow_sub hx_pos]; norm_num
        _ ≤ 9 * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x ↦ (x - ((n : ℝ) + 1)) * (1 - s * Real.log x) / x ^ (s + 1))
      (C := 9 * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) (fun x hx ↦ by
        rw [uIoc_of_le hab] at hx; exact hpt x hx)
    have hdiff : |((n : ℝ) + 2) - ((n : ℝ) + 1)| = 1 := by norm_num
    rw [hdiff, mul_one] at hnorm
    simpa [g', Real.norm_eq_abs] using hnorm
  have hsum_at1 : Summable (fun n : ℕ ↦ g n 1) := by
    simpa [g] using ZetaAsymptotics.term_tsum_one.summable
  have hderiv_tsum : HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, g n s) (∑' n : ℕ, g' n 1) 1 :=
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      (fun n s hs ↦ hasDerivAt_stieltjes_term n hs) hbound
      (by norm_num : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2) hsum_at1 (by norm_num)
  have hderiv_phi : HasDerivAt (fun s : ℝ ↦ 1 - s * ZetaAsymptotics.termTSum s)
      (-(∑' n : ℕ, g' n 1)) 1 := by
    have hfn : (fun s : ℝ ↦ 1 - s * ZetaAsymptotics.termTSum s) =
        fun s : ℝ ↦ 1 - ∑' n : ℕ, g n s := by
      ext s; simp [g, ZetaAsymptotics.termTSum, tsum_mul_left]
    rw [hfn]
    convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hderiv_tsum using 1
    ring
  have hsum_neg : Summable (fun n : ℕ ↦ -g' n 1) :=
    (Summable.of_norm_bounded hu_sum (fun n ↦ hbound n 1 (by norm_num))).neg
  set a : ℝ := 2 * ∑' n : ℕ, (-g' n 1)
  have hpartial : ∀ k : ℕ, 1 ≤ k →
      2 * (∑ n ∈ Finset.range (k - 1), (-g' n 1)) =
        Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) := by
    intro k hk
    have hterm : ∀ n : ℕ,
        -g' n 1 =
          Real.log ((n : ℝ) + 2) ^ 2 / 2 - Real.log ((n : ℝ) + 1) ^ 2 / 2 -
            Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) := by
      intro n
      have heq := integral_stieltjes_unit (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
      have hneg : -g' n 1 =
          ∫ x in (((n + 1 : ℕ) : ℝ))..(((n + 1 : ℕ) : ℝ) + 1),
            (x - ((n + 1 : ℕ) : ℝ)) * (Real.log x - 1) / x ^ 2 := by
        simp only [g', ← intervalIntegral.integral_neg, Nat.cast_add, Nat.cast_one]
        rw [show ((n : ℝ) + 1) + 1 = (n : ℝ) + 2 by ring]
        exact intervalIntegral.integral_congr (fun x _ ↦ by norm_num; ring)
      rw [hneg, heq]; push_cast; rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    simp_rw [hterm]
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have hsum_succ : ∑ j ∈ Finset.Icc 1 (m + 1), Real.log (j : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 m, Real.log (j : ℝ) / (j : ℝ)) +
            Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun j : ℕ ↦ Real.log (j : ℝ) / (j : ℝ))
      rw [Nat.add_sub_cancel, hsum_succ, ← hm1, Finset.sum_range_succ, mul_add, ih]
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
      rw [show ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 by linarith, hcast, hm1]
      push_cast; ring
  have hlog_div_lim : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr (fun k ↦ by simp [Function.comp_apply])
  have hs_lim : Tendsto (fun k : ℕ ↦
      Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
        Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * ∑ n ∈ Finset.range (k - 1), (-g' n 1)) atTop (𝓝 a) :=
      ((hsum_neg.hasSum.tendsto_sum_nat).const_mul 2).comp (tendsto_sub_atTop_nat 1)
    have h2 := h1.add hlog_div_lim
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hpartial k hk]
  have hmatch : ∀ s : ℝ, 1 ≤ s →
      riemannZeta₀ (s : ℂ) = ((1 - s * ZetaAsymptotics.termTSum s : ℝ) : ℂ) := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1
      simp only [Complex.ofReal_one, riemannZeta₀, ↓reduceIte, one_mul]
      rw [ZetaAsymptotics.termTSum, ZetaAsymptotics.term_tsum_one.tsum_eq]
      push_cast; ring
    · have hsgt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
      have hsc_ne : (s : ℂ) ≠ 1 := by exact_mod_cast hs1
      simp only [riemannZeta₀, hsc_ne, ↓reduceIte]
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp [hsgt])]
      have hts : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ)) =
          ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr (fun n ↦ ?_)
        have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hpos]
        push_cast; rfl
      rw [hts, ← ZetaAsymptotics.zeta_limit_aux1 hsgt]; push_cast; rw [one_div]
  have hderiv_zeta0_real : HasDerivAt (fun s : ℝ ↦ riemannZeta₀ (s : ℂ)) (deriv riemannZeta₀ 1) 1 :=
    (differentiable_riemannZeta₀ 1).hasDerivAt.comp_ofReal
  have hderiv_phiC : HasDerivAt (fun s : ℝ ↦ ((1 - s * ZetaAsymptotics.termTSum s : ℝ) : ℂ))
      ((-(∑' n : ℕ, g' n 1) : ℝ) : ℂ) 1 := hderiv_phi.ofReal_comp
  have hderiv_eq : deriv riemannZeta₀ 1 = ((-(∑' n : ℕ, g' n 1) : ℝ) : ℂ) := by
    have hev : (fun t : ℝ ↦ t⁻¹ • (riemannZeta₀ ((1 +
      t : ℝ) : ℂ) - riemannZeta₀ (1 : ℂ))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ t⁻¹ • (((1 - (1 + t) * ZetaAsymptotics.termTSum (1 + t) : ℝ) : ℂ) -
          ((1 - 1 * ZetaAsymptotics.termTSum 1 : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hm1 := hmatch 1 le_rfl
      rw [Complex.ofReal_one] at hm1
      rw [hmatch (1 + t) (by linarith [mem_Ioi.mp ht]), hm1]
    exact tendsto_nhds_unique (hderiv_zeta0_real.tendsto_slope_zero_right.congr' hev)
      hderiv_phiC.tendsto_slope_zero_right
  refine ⟨a, hs_lim, ?_⟩
  rw [hderiv_eq]; congr 1; simp only [a, tsum_neg]; ring

private lemma hadamard_gauss_at_one_and_deriv :
    (((1 / 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (2 * (k + 1) + 1 : ℂ)⁻¹)) +
      (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) * (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) =
      -(Real.eulerMascheroniConstant : ℂ) ∧
    ∃ a : ℝ,
      Tendsto (fun k : ℕ ↦
        Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
          Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 a) ∧
      ((∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) +
        (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) =
        (((Real.eulerMascheroniConstant ^ 2 - a : ℝ)) : ℂ) := by
  set c0 : ℂ := (1 / 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log Real.pi : ℂ) / 2
  have hcont_xi : Continuous TauCeti.LFunctions.zetaEntireCompletion :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hcont_xi continuous_const) 1
    (Nat.ExplicitPrimeAbundancy.zetaEntireCompletion_ne_zero_of_one_le_re (by simp))
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hcont_xi continuous_const) 0
    (Nat.ExplicitPrimeAbundancy.zetaEntireCompletion_ne_zero_of_re_le_zero (by simp))
  set δ : ℝ := min (1 / 2 : ℝ) (min (r1 / 2) (r0 / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_r1 : δ ≤ r1 / 2 := le_trans (min_le_right (1 / 2 : ℝ) _) (min_le_left _ _)
  have hδ_le_r0 : δ ≤ r0 / 2 := le_trans (min_le_right (1 / 2 : ℝ) _) (min_le_right _ _)
  have hρ_dist1 : ∀ ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      2 * δ ≤ ‖(1 : ℂ) - (ρ : ℂ)‖ := by
    intro ρ; by_contra hlt; push Not at hlt
    exact hr1 (by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; linarith)
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  have hρ_dist0 : ∀ ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport, 2 * δ ≤ ‖(ρ : ℂ)‖ := by
    intro ρ; by_contra hlt; push Not at hlt
    exact hr0 (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
  let H : ℂ → ℂ := fun w ↦
    c0 + (∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹)) -
      (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((w - (ρ : ℂ))⁻¹ + (w - (1 - (ρ : ℂ)))⁻¹)
  have hD_deriv : HasDerivAt
      (fun w : ℂ ↦ ∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹))
      (∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) 1 := by
    have hu : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
      simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    have hsum1_d : Summable (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℂ)⁻¹ - (1 + (2 * (k +
      1) : ℂ))⁻¹)) := by
      refine Summable.of_norm_bounded hu (fun k ↦ ?_)
      have h1 : (2 * (k + 1) + 2 : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : (1 : ℂ) + (2 * (k + 1) : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have heq : (2 * (k + 1) + 2 : ℂ)⁻¹ - ((1 : ℂ) + (2 * (k + 1) : ℂ))⁻¹ =
          (-1 : ℂ) / ((2 * (k + 1) + 2 : ℂ) * ((1 : ℂ) + (2 * (k + 1) : ℂ))) := by
        rw [inv_sub_inv h1 h2]; ring
      rw [heq, norm_div, norm_neg, norm_one, norm_mul, one_div]
      have hn1 : (k : ℝ) + 1 ≤ ‖(2 * (k + 1) + 2 : ℂ)‖ := by
        calc (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) + 2 := by linarith
          _ = (2 * ((k : ℂ) + 1) + 2).re := by simp
          _ ≤ ‖(2 * (k + 1) + 2 : ℂ)‖ := Complex.re_le_norm _
      have hn2 : (k : ℝ) + 1 ≤ ‖(1 : ℂ) + (2 * (k + 1) : ℂ)‖ := by
        calc (k : ℝ) + 1 ≤ 1 + 2 * ((k : ℝ) + 1) := by linarith
          _ = ((1 : ℂ) + 2 * ((k : ℂ) + 1)).re := by simp
          _ ≤ ‖(1 : ℂ) + (2 * (k + 1) : ℂ)‖ := Complex.re_le_norm _
      exact inv_anti₀ (by positivity)
        (by rw [sq]; exact mul_le_mul hn1 hn2 (by positivity) (by positivity))
    have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (1 : ℂ) δ)
      (g := fun (k : ℕ) (w : ℂ) ↦ (2 * (k + 1) + 2 : ℂ)⁻¹ - (w + (2 * (k + 1) : ℂ))⁻¹)
      (g' := fun (k : ℕ) (w : ℂ) ↦ (w + (2 * (k + 1) : ℂ))⁻¹ ^ 2)
      hu Metric.isOpen_ball (convex_ball (1 : ℂ) δ).isPreconnected
      (fun k w hw ↦ by
        have hre : 1 / 2 ≤ w.re := by
          have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
          have h2 : ‖w - 1‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          linarith [abs_le.mp (le_trans h1 h2.le)]
        have hne : w + (2 * (k + 1) : ℂ) ≠ 0 := by
          intro h; have := congr_arg Complex.re h; simp at this; linarith
        convert (hasDerivAt_const w (2 * (k + 1) + 2 : ℂ)⁻¹).sub
          (((hasDerivAt_id w).add_const (2 * (k + 1) : ℂ)).inv hne) using 1
        · ext z; simp
        · simp only [id_eq, neg_div, sub_neg_eq_add, zero_add, one_div, inv_pow])
      (fun k w hw ↦ by
        have hre : 1 / 2 ≤ w.re := by
          have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
          have h2 : ‖w - 1‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          linarith [abs_le.mp (le_trans h1 h2.le)]
        have hnorm : (k : ℝ) + 1 ≤ ‖w + (2 * (k + 1) : ℂ)‖ := by
          calc (k : ℝ) + 1 ≤ w.re + 2 * ((k : ℝ) + 1) := by linarith
            _ = (w + (2 * (k + 1) : ℂ)).re := by simp
            _ ≤ ‖w + (2 * (k + 1) : ℂ)‖ := Complex.re_le_norm _
        rw [norm_pow, norm_inv, inv_pow]
        gcongr)
      (Metric.mem_ball_self hδ_pos) hsum1_d (Metric.mem_ball_self hδ_pos)
    have hts : (∑' k : ℕ, ((1 : ℂ) + 2 * ((k : ℂ) + 1))⁻¹ ^ 2) =
        ∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 := by
      refine tsum_congr (fun k ↦ ?_)
      have heq : (1 : ℂ) + 2 * ((k : ℂ) + 1) = ((2 * (k + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [heq, one_div, inv_pow]
    rwa [hts] at hd
  have hZ_deriv : HasDerivAt
      (fun w : ℂ ↦ ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((w - (ρ : ℂ))⁻¹ + (w - (1 - (ρ : ℂ)))⁻¹))
      (-(∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2))) 1 := by
    have h1 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (1 : ℂ))).norm
    have h0 := (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_sub_sq (w := (0 : ℂ))).norm
    have hu : Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
        4 * (‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (1 - (ρ : ℂ)) ^ 2‖ +
          ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (0 - (ρ : ℂ)) ^ 2‖)) :=
      (h1.add h0).mul_left 4
    have hsum1 : Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          (((1 : ℂ) - (ρ : ℂ))⁻¹ + ((1 : ℂ) - (1 - (ρ : ℂ)))⁻¹)) :=
      summable_zetaZero_inv_sub_c.neg.congr (fun ρ ↦ by
        have h1s : (1 : ℂ) - (1 - (ρ : ℂ)) = (ρ : ℂ) := by ring
        have h2s : ((1 : ℂ) - (ρ : ℂ))⁻¹ = -(((ρ : ℂ) - 1)⁻¹) := by
          rw [show (1 : ℂ) - (ρ : ℂ) = -((ρ : ℂ) - 1) by ring, inv_neg]
        rw [h1s, h2s]; ring)
    have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (1 : ℂ) δ)
      (g := fun (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) (w : ℂ) ↦
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((w - (ρ : ℂ))⁻¹ + (w - (1 - (ρ : ℂ)))⁻¹))
      (g' := fun (ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport) (w : ℂ) ↦
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          (-((w - (ρ : ℂ))⁻¹ ^ 2) - ((w - (1 - (ρ : ℂ)))⁻¹ ^ 2)))
      hu Metric.isOpen_ball (convex_ball (1 : ℂ) δ).isPreconnected
      (fun ρ w hw ↦ by
        have hw1 : ‖w - 1‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have hne1' : w - (ρ : ℂ) ≠ 0 := by
          intro h
          have : ‖(1 : ℂ) - (ρ : ℂ)‖ = ‖w - 1‖ := by
            rw [show (1 : ℂ) - (ρ : ℂ) = -(w - 1) + (w - (ρ : ℂ)) by ring, h, add_zero, norm_neg]
          linarith [hρ_dist1 ρ]
        have hne2' : w - (1 - (ρ : ℂ)) ≠ 0 := by
          intro h
          have : ‖(ρ : ℂ)‖ = ‖w - 1‖ := by
            rw [show (ρ : ℂ) = -(w - 1) + (w - (1 - (ρ : ℂ))) by ring, h, add_zero, norm_neg]
          linarith [hρ_dist0 ρ]
        have ha := ((hasDerivAt_id w).sub_const (ρ : ℂ)).inv hne1'
        have hb := ((hasDerivAt_id w).sub_const (1 - (ρ : ℂ))).inv hne2'
        convert (ha.add hb).const_mul (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) using 1
        · ext z; simp
        · simp only [id_eq, neg_div, inv_pow]; ring)
      (fun ρ w hw ↦ by
        have hw1 : ‖w - 1‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have hl1 : (1 / 2 : ℝ) * ‖(1 : ℂ) - (ρ : ℂ)‖ ≤ ‖w - (ρ : ℂ)‖ := by
          have htri : ‖(1 : ℂ) - (ρ : ℂ)‖ ≤ ‖w - (ρ : ℂ)‖ + ‖w - 1‖ := by
            calc ‖(1 : ℂ) - (ρ : ℂ)‖ = ‖(w - (ρ : ℂ)) - (w - 1)‖ := by congr 1; ring
              _ ≤ ‖w - (ρ : ℂ)‖ + ‖w - 1‖ := norm_sub_le _ _
          linarith [hρ_dist1 ρ]
        have hl2 : (1 / 2 : ℝ) * ‖(ρ : ℂ)‖ ≤ ‖w - (1 - (ρ : ℂ))‖ := by
          have htri : ‖(ρ : ℂ)‖ ≤ ‖w - (1 - (ρ : ℂ))‖ + ‖w - 1‖ := by
            calc ‖(ρ : ℂ)‖ = ‖(w - (1 - (ρ : ℂ))) - (w - 1)‖ := by congr 1; ring
              _ ≤ ‖w - (1 - (ρ : ℂ))‖ + ‖w - 1‖ := norm_sub_le _ _
          linarith [hρ_dist0 ρ]
        have hpos1 : 0 < ‖(1 : ℂ) - (ρ : ℂ)‖ := by linarith [hρ_dist1 ρ]
        have hpos2 : 0 < ‖(ρ : ℂ)‖ := by linarith [hρ_dist0 ρ]
        rw [norm_mul, Complex.norm_natCast]
        have htri : ‖-((w - (ρ : ℂ))⁻¹ ^ 2) - (w - (1 - (ρ : ℂ)))⁻¹ ^ 2‖ ≤
            ‖w - (ρ : ℂ)‖⁻¹ ^ 2 + ‖w - (1 - (ρ : ℂ))‖⁻¹ ^ 2 := by
          have h := norm_sub_le (-((w - (ρ : ℂ))⁻¹ ^ 2)) ((w - (1 - (ρ : ℂ)))⁻¹ ^ 2)
          rwa [norm_neg, norm_pow, norm_inv, norm_pow, norm_inv] at h
        have hb1 : ‖w - (ρ : ℂ)‖⁻¹ ^ 2 ≤ 4 / ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2 := by
          have hi := inv_anti₀ (by positivity) hl1
          calc ‖w - (ρ : ℂ)‖⁻¹ ^ 2 ≤ (((1 / 2 : ℝ) * ‖(1 : ℂ) - (ρ : ℂ)‖)⁻¹) ^ 2 := by gcongr
            _ = 4 / ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2 := by field_simp [hpos1.ne']; ring
        have hb2 : ‖w - (1 - (ρ : ℂ))‖⁻¹ ^ 2 ≤ 4 / ‖(ρ : ℂ)‖ ^ 2 := by
          have hi := inv_anti₀ (by positivity) hl2
          calc ‖w - (1 - (ρ : ℂ))‖⁻¹ ^ 2 ≤ (((1 / 2 : ℝ) * ‖(ρ : ℂ)‖)⁻¹) ^ 2 := by gcongr
            _ = 4 / ‖(ρ : ℂ)‖ ^ 2 := by field_simp [hpos2.ne']; ring
        calc
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
              ‖-((w - (ρ : ℂ))⁻¹ ^ 2) - (w - (1 - (ρ : ℂ)))⁻¹ ^ 2‖
              ≤ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
                  (4 / ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2 + 4 / ‖(ρ : ℂ)‖ ^ 2) := by gcongr; linarith
          _ = 4 * (‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (1 - (ρ : ℂ)) ^ 2‖ +
                ‖(Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) / (0 - (ρ : ℂ)) ^ 2‖) := by
              simp only [norm_div, norm_pow, Complex.norm_natCast, zero_sub, norm_neg]; ring)
      (Metric.mem_ball_self hδ_pos) hsum1 (Metric.mem_ball_self hδ_pos)
    have hts : (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          (-(((1 : ℂ) - (ρ : ℂ))⁻¹ ^ 2) - ((1 : ℂ) - (1 - (ρ : ℂ)))⁻¹ ^ 2)) =
        -(∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) := by
      rw [← tsum_neg]
      refine tsum_congr (fun ρ ↦ ?_)
      rw [show (1 : ℂ) - (1 - (ρ : ℂ)) = (ρ : ℂ) by ring, inv_pow, inv_pow,
        show ((1 : ℂ) - (ρ : ℂ)) ^ 2 = ((ρ : ℂ) - 1) ^ 2 by ring]
      simp only [one_div]; ring
    rwa [hts] at hd
  have hH_deriv : HasDerivAt H
      ((∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) +
        (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) 1 := by
    convert ((hasDerivAt_const (1 : ℂ) c0).add hD_deriv).sub (hZ_deriv.const_mul (1 / 2 : ℂ))
      using 1
    ring
  obtain ⟨a, ha_lim, hzeta0_d⟩ := hasDerivAt_riemannZeta₀_real_at_one
  let h : ℂ → ℂ := fun w ↦ -deriv riemannZeta₁ w / riemannZeta₁ w
  have hzeta1_d : ∀ w : ℂ, deriv riemannZeta₁ w =
      riemannZeta₀ w + (w - 1) * deriv riemannZeta₀ w := by
    intro w
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 + (z - 1) * riemannZeta₀ z)
        (0 + (1 * riemannZeta₀ w + (w - 1) * deriv riemannZeta₀ w)) w :=
      (hasDerivAt_const w (1 : ℂ)).add
        (((hasDerivAt_id w).sub_const 1).mul (differentiable_riemannZeta₀ w).hasDerivAt)
    have hfn : (fun z : ℂ ↦ 1 + (z - 1) * riemannZeta₀ z) = riemannZeta₁ := rfl
    rw [hfn] at h1; simpa using h1.deriv
  have hzeta1_d2 : HasDerivAt (deriv riemannZeta₁) (2 * deriv riemannZeta₀ 1) 1 := by
    rw [show deriv riemannZeta₁ = fun w : ℂ ↦ riemannZeta₀ w + (w - 1) * deriv riemannZeta₀ w from
      funext hzeta1_d]
    convert (differentiable_riemannZeta₀ 1).hasDerivAt.add
      (((hasDerivAt_id (1 : ℂ)).sub_const 1).mul ((differentiable_riemannZeta₀.deriv) 1).hasDerivAt)
      using 1
    · ext z; simp
    · simp only [id_eq]; ring
  have hh_deriv : HasDerivAt h (((Real.eulerMascheroniConstant ^ 2 - a : ℝ)) : ℂ) 1 := by
    have h2 : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
      have := (differentiable_riemannZeta₁ 1).hasDerivAt
      rwa [deriv_riemannZeta₁_one] at this
    have hne : riemannZeta₁ 1 ≠ 0 := by rw [riemannZeta₁_one]; exact one_ne_zero
    convert hzeta1_d2.neg.div h2 hne using 1
    simp only [Pi.neg_apply, riemannZeta₁_one, deriv_riemannZeta₁_one, hzeta0_d]
    push_cast; ring
  have h1_tend : Tendsto (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hc : Continuous (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)) := by fun_prop
    have h0 : ((1 + (0 : ℝ) : ℝ) : ℂ) = 1 := by simp
    rw [← h0]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hH_eq_h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), H ((1 + t : ℝ) : ℂ) = h ((1 + t : ℝ) : ℂ) := by
    have htend : Tendsto (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_tend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      intro heq; have := congr_arg Complex.re heq; simp at this; linarith [mem_Ioi.mp ht]
    filter_upwards [htend.eventually log_deriv_riemannZeta_eq_neg_inv_sub_add,
      self_mem_nhdsWithin] with t ht_log ht_pos
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    let w : ℂ := ((1 + t : ℝ) : ℂ)
    have hw_ne1 : w ≠ 1 := by intro h; have := congr_arg Complex.re h; simp [w] at this; linarith
    have hhg := neg_logDeriv_riemannZeta_eq_hadamard_gauss (by simp [w]; linarith) hw_ne1
      (riemannZeta_ne_zero_of_one_le_re (by simp [w]; linarith))
    have hld : logDeriv riemannZeta w = deriv riemannZeta w / riemannZeta w := logDeriv_apply _ _
    have ht_log' : logDeriv riemannZeta w = -(w - 1)⁻¹ + deriv riemannZeta₁ w / riemannZeta₁ w := by
      simpa only [w, hld] using ht_log
    have hH_eq : H w = -logDeriv riemannZeta w - (w - 1)⁻¹ := by
      simp only [H]; linear_combination -hhg
    have hh_eq : h w = -logDeriv riemannZeta w - (w - 1)⁻¹ := by
      simp only [h]; rw [ht_log']; ring
    exact hH_eq.trans hh_eq.symm
  have hH1_eq_h1 : H 1 = h 1 :=
    tendsto_nhds_unique ((hH_deriv.continuousAt.tendsto.comp h1_tend).congr' hH_eq_h_ev)
      (hh_deriv.continuousAt.tendsto.comp h1_tend)
  have hH1_val :
      H 1 = c0 + (∑' k : ℕ, ((2 * (k + 1) + 2 : ℂ)⁻¹ - (2 * (k + 1) + 1 : ℂ)⁻¹)) +
        (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) * (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹) := by
    simp only [H]
    simp_rw [show ∀ k : ℕ, (1 : ℂ) + 2 * ((k : ℂ) + 1) = 2 * ((k : ℂ) + 1) + 1 from fun _ ↦ by ring]
    rw [show (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            (((1 : ℂ) - (ρ : ℂ))⁻¹ + ((1 : ℂ) - (1 - (ρ : ℂ)))⁻¹)) =
        -(∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) * (((ρ : ℂ) - 1)⁻¹ - (ρ : ℂ)⁻¹)) by
      rw [← tsum_neg]
      refine tsum_congr (fun ρ ↦ ?_)
      have hs1 : (1 : ℂ) - (1 - (ρ : ℂ)) = (ρ : ℂ) := by ring
      have hs2 : ((1 : ℂ) - (ρ : ℂ))⁻¹ = -(((ρ : ℂ) - 1)⁻¹) := by
        rw [show (1 : ℂ) - (ρ : ℂ) = -((ρ : ℂ) - 1) by ring, inv_neg]
      rw [hs1, hs2]; ring]
    ring
  have hderiv_eq :
      ((∑' k : ℕ, (1 : ℂ) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) +
        (1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
            ((1 : ℂ) / ((ρ : ℂ) - 1) ^ 2 + (1 : ℂ) / (ρ : ℂ) ^ 2)) =
      (((Real.eulerMascheroniConstant ^ 2 - a : ℝ)) : ℂ) := by
    have hev : (fun t : ℝ ↦ t⁻¹ • (H ((1 + t : ℝ) : ℂ) - H (1 : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ t⁻¹ • (h ((1 + t : ℝ) : ℂ) - h (1 : ℂ)) := by
      filter_upwards [hH_eq_h_ev] with t ht; rw [ht, hH1_eq_h1]
    exact tendsto_nhds_unique ((hH_deriv.comp_ofReal).tendsto_slope_zero_right.congr'
      (by simpa using hev)) (by simpa using (hh_deriv.comp_ofReal).tendsto_slope_zero_right)
  exact ⟨by rw [← hH1_val, hH1_eq_h1]; simp [h, riemannZeta₁_one, deriv_riemannZeta₁_one],
    a, ha_lim, hderiv_eq⟩

/-- Exact unconditional second-order explicit formula for $L_2(y)$ for all $y \ge 1$. -/
theorem vonMangoldtLogSum_eq_explicit {y : ℝ} (hy : 1 ≤ y) :
    vonMangoldtLogSum y =
      Real.log y ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log y + vonMangoldtLogConst -
        (∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) -
        (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
              (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hexp := vonMangoldtLogSum_eq_hadamard_series hy
  obtain ⟨hA0, _⟩ := hadamard_gauss_at_one_and_deriv
  rw [hA0] at hexp
  have hre := congr_arg Complex.re hexp
  have hsum_k3 : Summable
      (fun k : ℕ ↦ (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2) := by
    refine Summable.of_norm_bounded summable_inv_odd_sq_c.norm (fun k ↦ ?_)
    rw [norm_div, norm_div, norm_one]
    gcongr
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hy0.le, zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hy (by positivity))
  have hre_k3 : (∑' k : ℕ, (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) /
        ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2).re =
      ∑' k : ℕ, y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Complex.re_tsum hsum_k3]
    refine tsum_congr (fun k ↦ ?_)
    have hcast : (y : ℂ) ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℂ) ^ 2 =
        ((y ^ (-(2 * (k + 1) + 1 : ℤ)) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hre_z_y : ((1 / 2 : ℂ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
        ((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 + (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2)).re =
      (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          (((y : ℂ) ^ ((ρ : ℂ) - 1) / ((ρ : ℂ) - 1) ^ 2 +
            (y : ℂ) ^ (-(ρ : ℂ)) / (ρ : ℂ) ^ 2).re) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_tsum (summable_zetaZero_y_div_sq_c hy)]
    congr 1
    refine tsum_congr (fun ρ ↦ ?_)
    have hcast : (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) =
        ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  have hre_lin : (-(Real.eulerMascheroniConstant : ℂ) * (Real.log y : ℂ)).re =
      -(Real.eulerMascheroniConstant * Real.log y) := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [Complex.ofReal_re, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.add_re,
    Complex.ofReal_re, hre_lin, re_vonMangoldtLogConst_complex, hre_k3, hre_z_y] at hre
  linarith

/-- Identification of $c_1 = \gamma^2 - a_\infty$, where $a_\infty = -2 \gamma_1$ is the limit of
$\log^2 k - 2 \sum_{j = 1}^k (\log j) / j + (\log k) / k$. -/
theorem vonMangoldtLogConst_eq_eulerMascheroni_sq_sub_stieltjes :
    ∃ a : ℝ,
      Filter.Tendsto
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 -
          2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
          Real.log (k : ℝ) / (k : ℝ))
        Filter.atTop (nhds a) ∧
      vonMangoldtLogConst = Real.eulerMascheroniConstant ^ 2 - a := by
  obtain ⟨_, a, ha_lim, hderiv⟩ := hadamard_gauss_at_one_and_deriv
  refine ⟨a, ha_lim, ?_⟩
  have hre := congr_arg Complex.re hderiv
  rwa [re_vonMangoldtLogConst_complex, Complex.ofReal_re] at hre

/-! ### 3. Certified Numerical Bounds for $\gamma$ and $c_1$ -/

private lemma chebyshev_antitone_unit_bounds {a : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a (a + 1))) (hf_anti : AntitoneOn f (Icc a (a + 1))) :
    0 ≤ (1 / 2 : ℝ) * (∫ x in a..(a + 1), f x) - (∫ x in a..(a + 1), (x - a) * f x) ∧
    (1 / 2 : ℝ) * (∫ x in a..(a + 1), f x) - (∫ x in a..(a + 1), (x - a) * f x) ≤
      (1 / 8 : ℝ) * (f a - f (a + 1)) := by
  have hi_f : IntervalIntegrable f volume a (a + 1) :=
    hf_cont.intervalIntegrable_of_Icc (by linarith)
  have hi_xf : IntervalIntegrable (fun x ↦ (x - a) * f x) volume a (a + 1) :=
    ((continuousOn_id.sub continuousOn_const).mul hf_cont).intervalIntegrable_of_Icc (by linarith)
  have hcomb : (1 / 2 : ℝ) * (∫ x in a..(a + 1), f x) - (∫ x in a..(a + 1), (x - a) * f x) =
      ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * (f (a + u) - f (a + 1 - u)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi_f.const_mul _) hi_xf]
    have hshift : ∫ x in a..(a + 1), ((1 / 2 : ℝ) * f x - (x - a) * f x) =
        ∫ u in (0 : ℝ)..1, (1 / 2 - u) * f (a + u) := by
      have hs := intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ (1 / 2 - (x - a)) * f x) a
        (a := (0 : ℝ)) (b := 1)
      simp only [add_zero, add_sub_cancel_left] at hs
      rw [hs]
      exact intervalIntegral.integral_congr (fun x _ ↦ by ring)
    rw [hshift]
    have hc_u : ContinuousOn (fun u : ℝ ↦ (1 / 2 - u) * f (a + u)) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        (hf_cont.comp (continuousOn_const.add continuousOn_id)
          (fun u hu ↦ ⟨by change a ≤ a + u; linarith [hu.1],
            by change a + u ≤ a + 1; linarith [hu.2]⟩))
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 - u) * f (a + u)) volume 0 (1 / 2) :=
      (hc_u.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 - u) * f (a + u)) volume (1 / 2) 1 :=
      (hc_u.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have href : ∫ u in (1 / 2 : ℝ)..1, (1 / 2 - u) * f (a + u) =
        ∫ u in (0 : ℝ)..(1 / 2), -(1 / 2 - u) * f (a + 1 - u) := by
      have hs := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 / 2 - u) * f (a + u)) 1
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      norm_num at hs
      rw [← hs]
      refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
      rw [show a + (1 - u) = a + 1 - u by ring]; ring
    have hc_r : ContinuousOn (fun u : ℝ ↦ -(1 / 2 - u) * f (a + 1 - u)) (Icc 0 (1 / 2)) :=
      (continuousOn_const.sub continuousOn_id).neg.mul
        (hf_cont.comp ((continuousOn_const.add continuousOn_const).sub continuousOn_id)
          (fun u hu ↦ ⟨by change a ≤ a + 1 - u; linarith [hu.2],
            by change a + 1 - u ≤ a + 1; linarith [hu.1]⟩))
    rw [href, ← intervalIntegral.integral_add hi1 (hc_r.intervalIntegrable_of_Icc (by norm_num))]
    exact intervalIntegral.integral_congr (fun u _ ↦ by ring)
  rw [hcomb]
  have hc_int : ContinuousOn (fun u : ℝ ↦ (1 / 2 - u) * (f (a + u) - f (a + 1 - u)))
      (Icc 0 (1 / 2)) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((hf_cont.comp (continuousOn_const.add continuousOn_id)
          (fun u hu ↦ ⟨by change a ≤ a + u; linarith [hu.1],
            by change a + u ≤ a + 1; linarith [hu.2]⟩)).sub
        (hf_cont.comp ((continuousOn_const.add continuousOn_const).sub continuousOn_id)
          (fun u hu ↦ ⟨by change a ≤ a + 1 - u; linarith [hu.2],
            by change a + 1 - u ≤ a + 1; linarith [hu.1]⟩)))
  constructor
  · refine intervalIntegral.integral_nonneg (by norm_num) (fun u hu ↦ ?_)
    have hdiff : 0 ≤ f (a + u) - f (a + 1 - u) := sub_nonneg.mpr
      (hf_anti ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (by linarith [hu.2]))
    exact mul_nonneg (by linarith [hu.2]) hdiff
  · have htop : ∫ u in (0 : ℝ)..(1 / 2), (1 / 2 - u) * (f a - f (a + 1)) =
        (1 / 8 : ℝ) * (f a - f (a + 1)) := by
      rw [intervalIntegral.integral_mul_const]
      have hd : ∀ u ∈ uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun x : ℝ ↦ x / 2 - x ^ 2 / 2) (1 / 2 - u) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) u := (hasDerivAt_id u).div_const 2
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
          convert ((hasDerivAt_id u).pow 2).div_const 2 using 1
          · ext x; simp
          · simp
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    rw [← htop]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hc_int.intervalIntegrable_of_Icc (by norm_num))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u hu ↦ ?_)
    have hle1 : f (a + u) ≤ f a :=
      hf_anti ⟨le_rfl, by linarith⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.1])
    have hle2 : f (a + 1) ≤ f (a + 1 - u) :=
      hf_anti ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith, le_rfl⟩ (by linarith [hu.1])
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hu.2])

private lemma eulerMascheroni_harmonic_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ)) - 1 / (8 * (k : ℝ) ^ 2) ≤
      (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ∧
    (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ≤
      1 / (2 * (k : ℝ)) := by
  have hunit : ∀ j : ℕ, 1 ≤ j →
      ZetaAsymptotics.term j 1 = Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) - 1 / ((j : ℝ) + 1) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    simp only [ZetaAsymptotics.term]
    have hd : ∀ x ∈ uIcc (j : ℝ) ((j : ℝ) + 1),
        HasDerivAt (fun t : ℝ ↦ Real.log t + (j : ℝ) / t) ((x - (j : ℝ)) / x ^ (1 + 1 : ℝ)) x := by
      intro x hx
      rw [uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hj_pos hx.1
      have h1 := Real.hasDerivAt_log hx_pos.ne'
      have h2 := ((hasDerivAt_id x).inv hx_pos.ne').const_mul (j : ℝ)
      convert h1.add h2 using 1
      · ext t; simp [div_eq_mul_inv]
      · rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        dsimp only [id_eq]; field_simp [hx_pos.ne']; ring
    have hi : IntervalIntegrable (fun x : ℝ ↦ (x - (j : ℝ)) / x ^ (1 + 1 : ℝ)) volume (j : ℝ)
        ((j : ℝ) + 1) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ (x - (j : ℝ)) / x ^ (1 + 1 : ℝ))
          (Icc (j : ℝ) ((j : ℝ) + 1)) :=
        ContinuousOn.div (by fun_prop)
          (ContinuousOn.rpow_const (by fun_prop) (fun x hx ↦ Or.inl (by linarith [hx.1])))
          (fun x hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne')
      exact hcont.intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hj_pos.ne', hj1]; ring
  have hpartial : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.range (m - 1), ZetaAsymptotics.term (n + 1) 1 =
        Real.log (m : ℝ) + 1 - ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
      have hsum_succ : ∑ j ∈ Finset.Icc 1 (r + 1), (1 : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 r, (1 : ℝ) / (j : ℝ)) + (1 : ℝ) / ((r + 1 : ℕ) : ℝ) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1) (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))
      rw [Nat.add_sub_cancel, ← hr1, Finset.sum_range_succ, ih, hr1, hunit r hr, hsum_succ]
      push_cast; ring
  have hstep_bounds : ∀ j : ℕ, 1 ≤ j →
      0 ≤ (1 / 2 : ℝ) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) - ZetaAsymptotics.term j 1 ∧
      (1 / 2 : ℝ) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) - ZetaAsymptotics.term j 1 ≤
        (1 / 8 : ℝ) * (1 / (j : ℝ) ^ 2 - 1 / ((j : ℝ) + 1) ^ 2) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 / x ^ 2) (Icc (j : ℝ) ((j : ℝ) + 1)) :=
      continuousOn_const.div (by fun_prop) (fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1]))
    have hanti : AntitoneOn (fun x : ℝ ↦ 1 / x ^ 2) (Icc (j : ℝ) ((j : ℝ) + 1)) := by
      intro x hx y hy hxy
      exact div_le_div_of_nonneg_left zero_le_one (by nlinarith [hx.1]) (by nlinarith [hx.1, hy.1])
    have hcheb := chebyshev_antitone_unit_bounds hcont hanti
    have hi1 : ∫ x in (j : ℝ)..((j : ℝ) + 1), (1 : ℝ) / x ^ 2 =
      1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
      have hd : ∀ x ∈ uIcc (j : ℝ) ((j : ℝ) + 1),
          HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / x ^ 2) x := fun x hx ↦ by
        rw [uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)] at hx
        have hx0 : x ≠ 0 := (lt_of_lt_of_le hj_pos hx.1).ne'
        convert ((hasDerivAt_id x).inv hx0).neg using 1
        · ext t; simp [one_div]
        · dsimp only [id_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc (by linarith))]
      ring
    have hi2 : ∫ x in (j : ℝ)..((j : ℝ) + 1), (x - (j : ℝ)) * (1 / x ^ 2) =
        ZetaAsymptotics.term j 1 := by
      simp only [ZetaAsymptotics.term]
      refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
      rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rwa [hi1, hi2] at hcheb
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N - 1), ZetaAsymptotics.term (n + 1) 1)
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) :=
    ZetaAsymptotics.term_tsum_one.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  have htail_eq : ∀ N : ℕ, k ≤ N →
      (∑ n ∈ Finset.range (N - 1), ZetaAsymptotics.term (n + 1) 1) -
        (∑ n ∈ Finset.range (k - 1), ZetaAsymptotics.term (n + 1) 1) =
      ∑ j ∈ Finset.Ico k N, ZetaAsymptotics.term j 1 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : 1 ≤ m := le_trans hk hm
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      rw [Nat.add_sub_cancel, ← hsub, Finset.sum_range_succ, hsub, Finset.sum_Ico_succ_top hm]
      linarith
  have htail_bounds : ∀ N : ℕ, k ≤ N →
      (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (N : ℝ)) -
        (1 / 8 : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Ico k N, ZetaAsymptotics.term j 1 ∧
      ∑ j ∈ Finset.Ico k N, ZetaAsymptotics.term j 1 ≤
      (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (N : ℝ)) := by
    intro N hN
    have htele1 : ∑ j ∈ Finset.Ico k N, ((1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
        1 / (k : ℝ) - 1 / (N : ℝ) := by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; push_cast; ring
    have htele2 : ∑ j ∈ Finset.Ico k N, ((1 : ℝ) / (j : ℝ) ^ 2 - 1 / ((j : ℝ) + 1) ^ 2) =
        1 / (k : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2 := by
      clear htele1
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; push_cast; ring
    have hsum_lo : 0 ≤ ∑ j ∈ Finset.Ico k N,
        ((1 / 2 : ℝ) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) - ZetaAsymptotics.term j 1) :=
      Finset.sum_nonneg (fun j hj ↦ (hstep_bounds j (le_trans hk (Finset.mem_Ico.mp hj).1)).1)
    have hsum_hi : ∑ j ∈ Finset.Ico k N,
        ((1 / 2 : ℝ) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) - ZetaAsymptotics.term j 1) ≤
        ∑ j ∈ Finset.Ico k N, (1 / 8 : ℝ) * (1 / (j : ℝ) ^ 2 - 1 / ((j : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum (fun j hj ↦ (hstep_bounds j (le_trans hk (Finset.mem_Ico.mp hj).1)).2)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele1] at hsum_lo hsum_hi
    rw [← Finset.mul_sum, htele2] at hsum_hi
    exact ⟨by linarith, by linarith⟩
  have hdiff_lim : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range (N - 1), ZetaAsymptotics.term (n + 1) 1) -
        (∑ n ∈ Finset.range (k - 1), ZetaAsymptotics.term (n + 1) 1))
      atTop (𝓝 ((∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) - Real.log (k : ℝ) -
        Real.eulerMascheroniConstant)) := by
    have h := hlim.sub (tendsto_const_nhds (x := ∑ n ∈ Finset.range (k - 1),
      ZetaAsymptotics.term (n + 1) 1))
    have hlim_eq : 1 - Real.eulerMascheroniConstant -
        ∑ n ∈ Finset.range (k - 1), ZetaAsymptotics.term (n + 1) 1 =
        (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)) - Real.log (k : ℝ) -
          Real.eulerMascheroniConstant := by rw [hpartial k hk]; ring
    rwa [hlim_eq] at h
  have hinv_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using (hinv_lim.pow 2)
  have hlo_lim : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (N : ℝ)) -
        (1 / 8 : ℝ) * (1 / (k : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2))
      atTop (𝓝 (1 / (2 * (k : ℝ)) - 1 / (8 * (k : ℝ) ^ 2))) := by
    have h := (((tendsto_const_nhds (x :=
      (1 : ℝ) / (k : ℝ))).sub hinv_lim).const_mul (1 / 2 : ℝ)).sub
      (((tendsto_const_nhds (x := (1 : ℝ) / (k : ℝ) ^ 2)).sub hinv2_lim).const_mul (1 / 8 : ℝ))
    convert h using 2; ring
  have hhi_lim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / (N : ℝ)))
      atTop (𝓝 (1 / (2 * (k : ℝ)))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ) / (k : ℝ))).sub hinv_lim).const_mul (1 / 2 : ℝ)
    convert h using 2; ring
  refine ⟨le_of_tendsto_of_tendsto hlo_lim hdiff_lim ?_,
      le_of_tendsto_of_tendsto hdiff_lim hhi_lim ?_⟩
  · filter_upwards [eventually_ge_atTop k] with N hN
    rw [htail_eq N hN]; exact (htail_bounds N hN).1
  · filter_upwards [eventually_ge_atTop k] with N hN
    rw [htail_eq N hN]; exact (htail_bounds N hN).2

private lemma stieltjes_seq_bounds {a : ℝ}
    (ha : Tendsto (fun k : ℕ ↦
      Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
        Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 a))
    {k : ℕ} (hk : 5 ≤ k) :
    0 ≤ (Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
        Real.log (k : ℝ) / (k : ℝ)) - a ∧
    (Real.log (k : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) / (j : ℝ)) +
        Real.log (k : ℝ) / (k : ℝ)) - a ≤ (Real.log (k : ℝ) - 1) / (4 * (k : ℝ) ^ 2) := by
  let s : ℕ → ℝ := fun m ↦
    Real.log (m : ℝ) ^ 2 - 2 * (∑ j ∈ Finset.Icc 1 m, Real.log (j : ℝ) / (j : ℝ)) +
      Real.log (m : ℝ) / (m : ℝ)
  let f : ℝ → ℝ := fun x ↦ (Real.log x - 1) / x ^ 2
  have hlog5 : (3 / 2 : ℝ) < Real.log 5 := by
    have hdec : Nat.ExplicitPrimeAbundancy.logFix 5000000000 ≥ 1600000002 := by decide +kernel
    have hs := Nat.ExplicitPrimeAbundancy.logFix_sound (a := 5000000000) (by norm_num) (by norm_num)
    have h5 : ((5000000000 : ℕ) : ℝ) / 1000000000 = 5 := by norm_num
    rw [h5] at hs
    have hval : (1600000002 : ℝ) ≤ (Nat.ExplicitPrimeAbundancy.logFix 5000000000 : ℝ) := by
      exact_mod_cast hdec
    linarith [(abs_le.mp hs).2]
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f ((3 - 2 * Real.log x) / x ^ 3) x := by
    intro x hx0
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t - 1) x⁻¹ x :=
      (Real.hasDerivAt_log hx0.ne').sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      convert (hasDerivAt_id x).pow 2 using 1
      · ext t; simp
      · simp
    convert h1.div h2 (pow_ne_zero 2 hx0.ne') using 1
    field_simp [hx0.ne']; ring
  have hf_anti : AntitoneOn f (Ici 5) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 5) ?_ ?_ ?_
    · refine ContinuousOn.div ?_ (by fun_prop)
        (fun x hx ↦ pow_ne_zero 2 (by linarith [mem_Ici.mp hx]))
      exact (Real.continuousOn_log.mono (fun x hx ↦ by
        simp only [mem_compl_iff,
          mem_singleton_iff]; linarith [mem_Ici.mp hx])).sub continuousOn_const
    · intro x hx
      rw [interior_Ici] at hx
      exact (hf_deriv x (by linarith [mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx5 : 5 < x := mem_Ioi.mp hx
      rw [(hf_deriv x (by linarith)).deriv]
      have hlogx : (3 / 2 : ℝ) < Real.log x :=
        lt_of_lt_of_le hlog5 (Real.log_le_log (by norm_num) hx5.le)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hstep : ∀ j : ℕ, 5 ≤ j →
      0 ≤ s j - s (j + 1) ∧ s j - s (j + 1) ≤ (1 / 4 : ℝ) * (f j - f ((j : ℝ) + 1)) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcont : ContinuousOn f (Icc (j : ℝ) ((j : ℝ) + 1)) :=
      ContinuousOn.div
        ((Real.continuousOn_log.mono (fun x hx ↦ by
          simp only [mem_compl_iff, mem_singleton_iff]; linarith [hx.1])).sub continuousOn_const)
        (by fun_prop) (fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1]))
    have hcheb := chebyshev_antitone_unit_bounds hcont
      (hf_anti.mono (fun x hx ↦ show (5 : ℝ) ≤ x by
        have : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [hx.1]))
    have hi1 : ∫ x in (j : ℝ)..((j : ℝ) + 1), f x =
        Real.log (j : ℝ) / (j : ℝ) - Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1) := by
      have hd : ∀ x ∈ uIcc (j : ℝ) ((j : ℝ) + 1),
          HasDerivAt (fun t : ℝ ↦ -(Real.log t / t)) (f x) x := fun x hx ↦ by
        rw [uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)] at hx
        have hx0 : 0 < x := lt_of_lt_of_le hj_pos hx.1
        convert ((Real.hasDerivAt_log hx0.ne').div (hasDerivAt_id x) hx0.ne').neg using 1
        · ext t; simp
        · simp only [f, id_eq]; field_simp [hx0.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc (by linarith))]
      ring
    have hi2 : ∫ x in (j : ℝ)..((j : ℝ) + 1), (x - (j : ℝ)) * f x =
        Real.log ((j : ℝ) + 1) ^ 2 / 2 - Real.log (j : ℝ) ^ 2 / 2 -
          Real.log ((j : ℝ) + 1) / ((j : ℝ) + 1) := by
      rw [← integral_stieltjes_unit j (by omega)]
      exact intervalIntegral.integral_congr (fun x _ ↦ by simp only [f]; ring)
    have hsum_succ : ∑ i ∈ Finset.Icc 1 (j + 1), Real.log (i : ℝ) / (i : ℝ) =
        (∑ i ∈ Finset.Icc 1 j, Real.log (i : ℝ) / (i : ℝ)) +
          Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1) (fun i : ℕ ↦ Real.log (i : ℝ) / (i : ℝ))
    have hdiff : s j - s (j + 1) =
        2 * ((1 / 2 : ℝ) * (∫ x in (j : ℝ)..((j : ℝ) + 1), f x) -
          ∫ x in (j : ℝ)..((j : ℝ) + 1), (x - (j : ℝ)) * f x) := by
      rw [hi1, hi2]; simp only [s, hsum_succ]; push_cast; ring
    rw [hdiff]
    exact ⟨by linarith [hcheb.1], by linarith [hcheb.2]⟩
  have htele : ∀ N : ℕ, k ≤ N →
      0 ≤ s k - s N ∧ s k - s N ≤ (1 / 4 : ℝ) * (f k - f N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hs := hstep m (le_trans hk hm)
      have hsplit : s k - s (m + 1) = (s k - s m) + (s m - s (m + 1)) := by ring
      have hfsplit : f k - f ((m + 1 : ℕ) : ℝ) = (f k - f m) + (f m - f ((m : ℝ) + 1)) := by
        push_cast; ring
      rw [hsplit, hfsplit]
      exact ⟨by linarith, by linarith⟩
  have hsub_lim : Tendsto (fun N : ℕ ↦ s k - s N) atTop (𝓝 (s k - a)) :=
    tendsto_const_nhds.sub ha
  have hf_lim : Tendsto (fun N : ℕ ↦ f N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr (fun m ↦ by simp [Function.comp_apply])
    have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ) / (N : ℝ) - 1 / (N : ℝ)) * (1 / (N : ℝ)))
        atTop (𝓝 ((0 - 0) * 0)) := (h1.sub h2).mul h2
    simp only [sub_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [f]; field_simp [hN0]
  have hhi_lim : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) * (f k - f N)) atTop
      (𝓝 ((Real.log (k : ℝ) - 1) / (4 * (k : ℝ) ^ 2))) := by
    have h := (tendsto_const_nhds (x := f k).sub hf_lim).const_mul (1 / 4 : ℝ)
    convert h using 2; simp only [f]; ring
  exact ⟨ge_of_tendsto hsub_lim (by
      filter_upwards [eventually_ge_atTop k] with N hN; exact (htele N hN).1),
    le_of_tendsto_of_tendsto hsub_lim hhi_lim (by
      filter_upwards [eventually_ge_atTop k] with N hN; exact (htele N hN).2)⟩

private def sumLoop (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => sumLoop f n (acc + f (n + 1))

private lemma sumLoop_eq (f : ℕ → ℕ) (n acc : ℕ) :
    sumLoop f n acc = acc + ∑ j ∈ Finset.Icc 1 n, f j := by
  induction n generalizing acc with
  | zero => simp [sumLoop]
  | succ m ih =>
    rw [sumLoop, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) f, add_assoc,
      add_comm (f (m + 1))]

/-- Certified five-digit bounds for the Euler--Mascheroni constant $\gamma$ and the
second-order von Mangoldt constant $c_1$. -/
theorem vonMangoldtLogConst_bounds :
    (57721 / 100000 : ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (57722 / 100000 : ℝ) ∧
    (18752 / 100000 : ℝ) ≤ vonMangoldtLogConst ∧
    vonMangoldtLogConst ≤ (18759 / 100000 : ℝ) := by
  have hH_val : sumLoop (fun j ↦ 1000000000000 / j) 200 0 = 5878030948046 := by decide +kernel
  have hS_val :
      sumLoop (fun j ↦ (Nat.ExplicitPrimeAbundancy.logFix (j * 1000000000) * 1000) / j) 200 0 =
        13976504449018 := by decide +kernel
  have hL_val : Nat.ExplicitPrimeAbundancy.logFix 200000000000 = 5298317366 := by decide +kernel
  have hH_sum : ∑ j ∈ Finset.Icc (1 : ℕ) 200, 1000000000000 / j = 5878030948046 := by
    have := sumLoop_eq (fun j ↦ 1000000000000 / j) 200 0
    rw [hH_val, zero_add] at this; exact this.symm
  have hS_sum : ∑ j ∈ Finset.Icc (1 : ℕ) 200,
      (Nat.ExplicitPrimeAbundancy.logFix (j * 1000000000) * 1000) / j = 13976504449018 := by
    have := sumLoop_eq
      (fun j ↦ (Nat.ExplicitPrimeAbundancy.logFix (j * 1000000000) * 1000) / j) 200 0
    rw [hS_val, zero_add] at this; exact this.symm
  have hH_bounds :
      (5878030948046 : ℝ) / 1000000000000 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 200, (1 : ℝ) / (j : ℝ) ∧
      ∑ j ∈ Finset.Icc (1 : ℕ) 200, (1 : ℝ) / (j : ℝ) ≤ (5878030948246 : ℝ) / 1000000000000 := by
    have hlo : (∑ j ∈ Finset.Icc (1 : ℕ) 200, ((1000000000000 / j : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.Icc (1 : ℕ) 200, (1000000000000 : ℝ) / (j : ℝ) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
      rw [le_div_iff₀ hj_pos]
      exact_mod_cast Nat.div_mul_le_self 1000000000000 j
    have hhi : ∑ j ∈ Finset.Icc (1 : ℕ) 200, (1000000000000 : ℝ) / (j : ℝ) ≤
        ∑ j ∈ Finset.Icc (1 : ℕ) 200, (((1000000000000 / j : ℕ) : ℝ) + 1) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      rw [div_le_iff₀ hj_pos]
      have hdiv : 1000000000000 < (1000000000000 / j + 1) * j := by
        rw [mul_comm (1000000000000 / j + 1) j]; exact Nat.lt_mul_div_succ 1000000000000 hj1
      exact_mod_cast hdiv.le
    have hsum_cast : ∑ j ∈ Finset.Icc (1 : ℕ) 200, ((1000000000000 / j : ℕ) : ℝ) =
        5878030948046 := by
      rw [← Nat.cast_sum, hH_sum]; norm_num
    have hsum_scale : ∑ j ∈ Finset.Icc (1 : ℕ) 200, (1000000000000 : ℝ) / (j : ℝ) =
        1000000000000 * ∑ j ∈ Finset.Icc (1 : ℕ) 200, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc] at hhi
    simp only [nsmul_eq_mul, mul_one] at hhi
    rw [hsum_cast, hsum_scale] at hlo hhi
    constructor <;> linarith only [hlo, hhi]
  have hlog200 : (5298317364 : ℝ) / 1000000000 ≤ Real.log 200 ∧
      Real.log 200 ≤ (5298317368 : ℝ) / 1000000000 := by
    have hs := Nat.ExplicitPrimeAbundancy.logFix_sound (a := 200000000000)
      (by norm_num) (by norm_num)
    have h200 : ((200000000000 : ℕ) : ℝ) / 1000000000 = 200 := by norm_num
    rw [hL_val, h200] at hs
    have hcast : ((5298317366 : ℕ) : ℝ) = 5298317366 := by norm_num
    rw [hcast] at hs
    have hpair := abs_le.mp hs
    exact ⟨by linarith only [hpair.2], by linarith only [hpair.1]⟩
  have hγ_hb := eulerMascheroni_harmonic_bounds (k := 200) (by norm_num)
  have h200_cast : ((200 : ℕ) : ℝ) = 200 := by norm_num
  rw [h200_cast] at hγ_hb
  have hγ_lo : (5772135 / 10000000 : ℝ) ≤ Real.eulerMascheroniConstant := by
    linarith only [hH_bounds.1, hlog200.2, hγ_hb.2]
  have hγ_hi : Real.eulerMascheroniConstant ≤ (5772168 / 10000000 : ℝ) := by
    linarith only [hH_bounds.2, hlog200.1, hγ_hb.1]
  have hSlog_bounds :
      (139765044 / 10000000 : ℝ) ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 200, Real.log (j : ℝ) / (j : ℝ) ∧
      ∑ j ∈ Finset.Icc (1 : ℕ) 200, Real.log (j : ℝ) / (j : ℝ) ≤ (139765045 / 10000000 : ℝ) := by
    have happrox : ∀ j ∈ Finset.Icc (1 : ℕ) 200,
        |Real.log (j : ℝ) / (j : ℝ) -
          (((Nat.ExplicitPrimeAbundancy.logFix (j * 1000000000) * 1000) / j : ℕ) : ℝ) /
            1000000000000| ≤
          (2 / 1000000000 : ℝ) * (1 / (j : ℝ)) + 1 / 1000000000000 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj200 : j ≤ 200 := (Finset.mem_Icc.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hs := Nat.ExplicitPrimeAbundancy.logFix_sound (a := j * 1000000000)
        (by omega) (by omega)
      have hcast : ((j * 1000000000 : ℕ) : ℝ) / 1000000000 = (j : ℝ) := by push_cast; ring
      rw [hcast] at hs
      set L : ℕ := Nat.ExplicitPrimeAbundancy.logFix (j * 1000000000)
      have h1 : |Real.log (j : ℝ) / (j : ℝ) - ((L : ℝ) / 1000000000) / (j : ℝ)| ≤
          (2 / 1000000000 : ℝ) * (1 / (j : ℝ)) := by
        rw [← sub_div, abs_div, abs_of_pos hj_pos, abs_sub_comm, div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      have h2 : |((L : ℝ) / 1000000000) / (j : ℝ) - (((L * 1000) / j : ℕ) : ℝ) / 1000000000000| ≤
          1 / 1000000000000 := by
        have hlo : (((L * 1000) / j : ℕ) : ℝ) * (j : ℝ) ≤ (L : ℝ) * 1000 := by
          exact_mod_cast Nat.div_mul_le_self (L * 1000) j
        have hhi : (L : ℝ) * 1000 ≤ ((((L * 1000) / j : ℕ) : ℝ) + 1) * (j : ℝ) := by
          have hd : L * 1000 < ((L * 1000) / j + 1) * j := by
            rw [mul_comm ((L * 1000) / j + 1) j]; exact Nat.lt_mul_div_succ (L * 1000) hj1
          exact_mod_cast hd.le
        have hd1 : (((L * 1000) / j : ℕ) : ℝ) ≤ ((L : ℝ) * 1000) / (j : ℝ) :=
          (le_div_iff₀ hj_pos).mpr hlo
        have hd2 : ((L : ℝ) * 1000) / (j : ℝ) ≤ (((L * 1000) / j : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ hj_pos).mpr hhi
        rw [abs_le]
        have heq : ((L : ℝ) / 1000000000) / (j : ℝ) =
            (((L : ℝ) * 1000) / (j : ℝ)) / 1000000000000 := by ring
        rw [heq]; constructor <;> linarith only [hd1, hd2]
      calc |Real.log (j : ℝ) / (j : ℝ) - (((L * 1000) / j : ℕ) : ℝ) / 1000000000000|
          = |(Real.log (j : ℝ) / (j : ℝ) - ((L : ℝ) / 1000000000) / (j : ℝ)) +
              (((L : ℝ) / 1000000000) / (j : ℝ) -
                (((L * 1000) / j : ℕ) : ℝ) / 1000000000000)| := by ring_nf
        _ ≤ |Real.log (j : ℝ) / (j : ℝ) - ((L : ℝ) / 1000000000) / (j : ℝ)| +
              |((L : ℝ) / 1000000000) / (j : ℝ) -
                (((L * 1000) / j : ℕ) : ℝ) / 1000000000000| := abs_add_le _ _
        _ ≤ (2 / 1000000000 : ℝ) * (1 / (j : ℝ)) + 1 / 1000000000000 := add_le_add h1 h2
    have htot :
        |(∑ j ∈ Finset.Icc (1 : ℕ) 200, Real.log (j : ℝ) / (j : ℝ)) -
          (13976504449018 : ℝ) / 1000000000000| ≤
        (2 / 1000000000 : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) 200, (1 : ℝ) / (j : ℝ)) +
          200 / 1000000000000 := by
      have hcast : (13976504449018 : ℝ) / 1000000000000 =
          ∑ j ∈ Finset.Icc (1 : ℕ) 200,
            (((Nat.ExplicitPrimeAbundancy.logFix (j * 1000000000) * 1000) / j : ℕ) : ℝ) /
              1000000000000 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hS_sum]; norm_num
      rw [hcast, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum happrox).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
      norm_num
    have hp := abs_le.mp htot
    exact ⟨by linarith only [hp.1, hH_bounds.2], by linarith only [hp.2, hH_bounds.2]⟩
  obtain ⟨a, ha_lim, hc1_eq⟩ := vonMangoldtLogConst_eq_eulerMascheroni_sq_sub_stieltjes
  have ha_b := stieltjes_seq_bounds ha_lim (k := 200) (by norm_num)
  rw [h200_cast] at ha_b
  have hlog200_sq : (280721668 / 10000000 : ℝ) ≤ Real.log 200 ^ 2 ∧
      Real.log 200 ^ 2 ≤ (280721670 / 10000000 : ℝ) := by
    constructor <;> nlinarith only [hlog200.1, hlog200.2]
  have ha_lo : (145620 / 1000000 : ℝ) ≤ a := by
    linarith only [ha_b.2, hlog200_sq.1, hSlog_bounds.2, hlog200.1, hlog200.2]
  have ha_hi : a ≤ (145650 / 1000000 : ℝ) := by
    linarith only [ha_b.1, hlog200_sq.2, hSlog_bounds.1, hlog200.2]
  have hγ2_lo : (333175 / 1000000 : ℝ) ≤ Real.eulerMascheroniConstant ^ 2 := by
    nlinarith only [hγ_lo]
  have hγ2_hi : Real.eulerMascheroniConstant ^ 2 ≤ (333180 / 1000000 : ℝ) := by
    nlinarith only [hγ_lo, hγ_hi]
  rw [hc1_eq]
  exact ⟨by linarith only [hγ_lo], by linarith only [hγ_hi],
    by linarith only [hγ2_lo, ha_hi], by linarith only [hγ2_hi, ha_lo]⟩

/-- The second-order von Mangoldt constant $c_1$ is strictly positive. -/
theorem vonMangoldtLogConst_pos : 0 < vonMangoldtLogConst := by
  linarith only [vonMangoldtLogConst_bounds.2.2.1]

end PaperLib.ArithmeticFunction
