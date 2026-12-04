module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.NegativeMoments
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Recurrence

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# General Negative-Moment Long-Time Asymptotics for Yor's Exponential Functional

This module establishes the exponential decay and polynomial-moment integrability of the
zero-drift Dufresne kernel remainder `realDufresneKernel 0 (-p) y - Γ(p)` on `(0, ∞)` for
`p ∈ (0, 1]`, and propagates the resulting `O(t^(-3/2))` large-time asymptotic expansion across
all positive negative-moment exponents `0 < p` via the differential recurrence of
`negMomentExpBrownianFunctional` (Yor 1992, 2001; Donati-Martin, Matsumoto, and Yor 2000;
Dufresne 2001; Matsumoto and Yor 2005), all proved under standard Lean axioms.

## Main declarations

* Pure-analytic results:
  * `ProbabilityTheory.abs_realDufresneKernel_sub_gamma_le_exp`: exponential decay bound
    `|realDufresneKernel 0 (-p) y - Γ(p)| ≤ C * exp(-(2 * p) * y)` on `[1, ∞)` for `0 < p ≤ 1`.
  * `ProbabilityTheory.integrableOn_pow_mul_abs_realDufresneKernel_sub_gamma_Ioi`:
    integrability of `y ↦ y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Γ(p)|` on `(0, ∞)` for all
    `0 < p ≤ 1` and `k : ℕ`.
* Probabilistic corollaries:
  * `ProbabilityTheory.IsBrownianReal.neg_moment_expBrownianFunctional_asymptotic`:
    `E[(A_t^(0))^(-p)] - (Γ(p) / (√π * 2^(1/2 - p))) * t^(-1/2) = O(t^(-3/2))` as `t → ∞` for
    all `0 < p`.
  * `ProbabilityTheory.IsBrownianReal.neg_moment_expBrownianFunctional_isBigO_inv`:
    `O(t⁻¹)` negative-moment asymptotic remainder bound for all `0 < p`.
  * `ProbabilityTheory.IsBrownianReal.tendsto_sqrt_mul_neg_moment_expBrownianFunctional`:
    `lim_{t → ∞} √t * E[(A_t^(0))^(-p)] = (2^p * Γ(p)) / √(2 π)` for all `0 < p`.
  * `ProbabilityTheory.wienerSpace_inv_sqrt_and_asymptotic_witness`: concrete non-vacuity witness
    on canonical Wiener space `(stdWienerInfinitePi, gluedWienerProcess)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exponential Decay of `realDufresneKernel 0 (-p) y - Γ(p)` on `(0, ∞)` -/

section GeneralKernelDecay

private lemma exp_neg_two_mul_lt_half {y : ℝ} (hy : 1 ≤ y) :
    Real.exp (-2 * y) < 1 / 2 := by
  have h1 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he : Real.exp (-2 * y) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg] at he
  exact lt_of_le_of_lt he (inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith))

private lemma coth_sub_one_le_exp {y : ℝ} (hy : 1 ≤ y) :
    Real.coth y - 1 ≤ 4 * Real.exp (-2 * y) := by
  let r : ℝ := Real.exp (-2 * y)
  have hr_half : r < 1 / 2 := exp_neg_two_mul_lt_half hy
  have hcoth : Real.coth y - 1 = 2 * r / (1 - r) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hpos : Real.exp y - Real.exp (-y) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono (by linarith : -y < y)).ne'
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (by linarith)
    have hre : r * Real.exp y = Real.exp (-y) := by
      dsimp [r]; rw [← Real.exp_add]; congr 1; ring
    field_simp [hpos, h1r]
    linear_combination -2 * hre
  rw [hcoth, div_le_iff₀ (by linarith : 0 < 1 - r)]
  nlinarith [Real.exp_pos (-2 * y)]

private lemma mul_coth_le_one_add {u : ℝ} (hu : 0 < u) :
    u * Real.coth u ≤ 1 + u := by
  have hcoth_sub : Real.coth u - 1 = 2 / (Real.exp (2 * u) - 1) := by
    let s : ℝ := Real.exp (2 * u)
    change Real.coth u - 1 = 2 / (s - 1)
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hpos1 : Real.exp u - Real.exp (-u) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono (by linarith : -u < u)).ne'
    have hpos2 : s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by linarith)).ne'
    have he : Real.exp (-u) * s = Real.exp u := by
      dsimp [s]; rw [← Real.exp_add]; congr 1; ring
    field_simp [hpos1, hpos2]
    linear_combination 2 * he
  have hexp_ge : 1 + 2 * u ≤ Real.exp (2 * u) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * u)
  have hle : 2 / (Real.exp (2 * u) - 1) ≤ 1 / u := by
    rw [div_le_div_iff₀ (by linarith : 0 < Real.exp (2 * u) - 1) hu]; linarith
  have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.coth u ≤ 1 + 1 / u) hu.le
  nlinarith [show u * (1 + 1 / u) = u + 1 by field_simp [hu.ne']]

private lemma rpow_neg_le_two_rpow {u p : ℝ} (hp : 0 < p) (hu : 1 / 2 ≤ u) :
    u ^ (-p) ≤ 2 ^ p := by
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hu (by linarith : -p ≤ 0)
  rwa [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv] at h

private lemma abs_rpow_sub_rpow_of_pos_le {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |b ^ α - a ^ α| ≤ |α| * (b - a) * max (a ^ (α - 1)) (b ^ (α - 1)) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun s : ℝ ↦ s ^ α)
    (s := Icc a b) (x := a) (y := b) (C := |α| * max (a ^ (α - 1)) (b ^ (α - 1)))
    (fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hs.1).ne')).differentiableAt)
    (fun s hs ↦ by
      have hs0 : 0 < s := ha.trans_le hs.1
      rw [(Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).deriv, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      rcases le_total (α - 1) 0 with hα | hα
      · exact (Real.rpow_le_rpow_of_nonpos ha hs.1 hα).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hs0.le hs.2 hα).trans (le_max_right _ _))
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma euler_diff_integral_bound {p y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hy : 1 ≤ y) :
    |ordinaryHypergeometric (1 - 2 * p) (1 - p) (2 - 2 * p) (1 - Real.exp (-2 * y)) -
        Real.Gamma (2 - 2 * p) * Real.Gamma p / (Real.Gamma 1 * Real.Gamma (1 - p))| ≤
      (Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p))) *
        (2 ^ (2 - p) * |2 * p - 1| / (1 - p) + 2 ^ p * |2 * p - 1| / (1 - p) +
          2 ^ p * (1 / p + 2 / (1 - p))) * Real.exp (-(2 * p) * y) := by
  let r : ℝ := Real.exp (-2 * y)
  let x : ℝ := 1 - r
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_half : r < 1 / 2 := exp_neg_two_mul_lt_half hy
  have hr_lt1 : r < 1 := by linarith
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hx_lt1 : x < 1 := by dsimp [x]; linarith
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos]; exact hx_lt1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hc22p : 0 < 2 - 2 * p := by linarith
  have h_euler := Real.ordinaryHypergeometric_eq_euler_integral (1 - 2 * p) (a := 1 - p)
    (c := 2 - 2 * p) (x := x) h1p (by linarith) hx_abs
  rw [ordinaryHypergeometric_symm] at h_euler
  have hbeta : ∫ u in (0 : ℝ)..1, u ^ ((1 - p) - 1) * (1 - u) ^ (p - 1) =
      Real.Gamma (1 - p) * Real.Gamma p / Real.Gamma 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div h1p hp0, show (1 - p) + p = 1 by ring]
  have hconst_eq : Real.Gamma (2 - 2 * p) * Real.Gamma p / (Real.Gamma 1 * Real.Gamma (1 - p)) =
      (Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p))) *
        ∫ u in (0 : ℝ)..1,
          u ^ ((1 - p) - 1) * (1 - u) ^ ((1 - p) - 1) * (1 - u) ^ (2 * p - 1) := by
    have hcongr : ∫ u in (0 : ℝ)..1,
        u ^ ((1 - p) - 1) * (1 - u) ^ ((1 - p) - 1) * (1 - u) ^ (2 * p - 1) =
        ∫ u in (0 : ℝ)..1, u ^ (1 - p - 1) * (1 - u) ^ (p - 1) := by
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu ↦ ?_
      rw [mul_assoc, ← Real.rpow_add (sub_pos.mpr hu.2)]; congr 2; ring
    rw [hcongr, hbeta, Real.Gamma_one]
    field_simp [(Real.Gamma_pos_of_pos h1p).ne']
  rw [h_euler, hconst_eq, show (2 - 2 * p) - (1 - p) = 1 - p by ring,
    show -(1 - 2 * p) = 2 * p - 1 by ring]
  let C0 : ℝ := Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p))
  have hC0_pos : 0 < C0 := div_pos (Real.Gamma_pos_of_pos hc22p)
    (mul_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos h1p))
  let f1 : ℝ → ℝ := fun u ↦ u ^ (1 - p - 1) * (1 - u) ^ (1 - p - 1) * (1 - x * u) ^ (2 * p - 1)
  let f2 : ℝ → ℝ := fun u ↦ u ^ (1 - p - 1) * (1 - u) ^ (1 - p - 1) * (1 - u) ^ (2 * p - 1)
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have hbase := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h1p, h1p⟩
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - x * u) ^ (2 * p - 1)) (Icc 0 1) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
      linarith [mul_le_of_le_one_right hx_pos.le hu.2]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (hbase.mul_continuousOn_of_subset hcont measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self)
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h1p, hp0⟩)).congr_uIoo fun u hu ↦ ?_
    rw [uIoo_of_le zero_le_one] at hu
    dsimp only [f2]
    rw [mul_assoc, ← Real.rpow_add (sub_pos.mpr hu.2)]; congr 2; ring
  have hdiff_eq : C0 * (∫ u in (0 : ℝ)..1, f1 u) - C0 * (∫ u in (0 : ℝ)..1, f2 u) =
      C0 * ∫ u in (0 : ℝ)..1, (f1 u - f2 u) := by
    rw [← mul_sub, intervalIntegral.integral_sub hf1_int hf2_int]
  rw [show Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p)) = C0 from rfl,
    hdiff_eq, abs_mul, abs_of_pos hC0_pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0_pos.le
  have hf_diff_int : IntervalIntegrable (fun u ↦ f1 u - f2 u) volume 0 1 := hf1_int.sub hf2_int
  have h_split1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
    (b := (1 / 2 : ℝ)) (c := 1)
    (hf_diff_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le zero_le_one]; norm_num)))
    (hf_diff_int.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le zero_le_one]; norm_num) right_mem_uIcc))
  have h_split2 := intervalIntegral.integral_add_adjacent_intervals (a := (1 / 2 : ℝ))
    (b := 1 - r) (c := 1)
    (hf_diff_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; norm_num)
      (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith)))
    (hf_diff_int.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith) right_mem_uIcc))
  have h_tot_split : ∫ u in (0 : ℝ)..1, (f1 u - f2 u) =
      (∫ u in (0 : ℝ)..(1 / 2 : ℝ), (f1 u - f2 u)) +
      (∫ u in (1 / 2 : ℝ)..(1 - r), (f1 u - f2 u)) +
      (∫ u in (1 - r)..1, (f1 u - f2 u)) := by linarith
  have hrp_eq : r ^ p = Real.exp (-(2 * p) * y) := by
    dsimp [r]; rw [← Real.exp_mul]; congr 1; ring
  have hr_le_rp : r ≤ r ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hp1.le
  have hdiff_pt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
      |f1 u - f2 u| ≤ |2 * p - 1| * r * u ^ (-p) * (1 - u) ^ (-p) *
        max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2)) := by
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have h1xu : 1 - u ≤ 1 - x * u := by linarith [mul_le_of_le_one_left hu0.le hx_lt1.le]
    have hmvt := abs_rpow_sub_rpow_of_pos_le (α := 2 * p - 1) h1u h1xu
    rw [show (1 - x * u) - (1 - u) = r * u by dsimp [x]; ring,
      show (2 * p - 1) - 1 = 2 * p - 2 by ring] at hmvt
    have hf_sub : f1 u - f2 u = u ^ (-p) * (1 - u) ^ (-p) *
        ((1 - x * u) ^ (2 * p - 1) - (1 - u) ^ (2 * p - 1)) := by
      dsimp only [f1, f2]; rw [show 1 - p - 1 = -p by ring]; ring
    rw [hf_sub, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
      abs_of_pos (Real.rpow_pos_of_pos h1u _)]
    refine (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans ?_
    calc u ^ (-p) * (1 - u) ^ (-p) *
          (|2 * p - 1| * (r * u) * max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2)))
        = (|2 * p - 1| * r * u ^ (-p) * (1 - u) ^ (-p) *
            max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2))) * u := by ring
      _ ≤ |2 * p - 1| * r * u ^ (-p) * (1 - u) ^ (-p) *
            max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2)) :=
          mul_le_of_le_one_right
            (mul_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))) hu1.le
  have hp1_bd : |∫ u in (0 : ℝ)..(1 / 2 : ℝ), (f1 u - f2 u)| ≤
      (2 ^ (2 - p) * |2 * p - 1| / (1 - p)) * r ^ p := by
    have hint1 : IntervalIntegrable (fun u ↦ |2 * p - 1| * r * 2 ^ (2 - p) * u ^ (-p))
        volume 0 (1 / 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hval1 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), |2 * p - 1| * r * 2 ^ (2 - p) * u ^ (-p) =
        (|2 * p - 1| * 2 ^ (2 - p) * (1 / 2 : ℝ) ^ (1 - p) / (1 - p)) * r := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -p)),
        Real.zero_rpow (by linarith : -p + 1 ≠ 0), sub_zero, show -p + 1 = 1 - p by ring]
      ring
    have hmono1 : |∫ u in (0 : ℝ)..(1 / 2 : ℝ), (f1 u - f2 u)| ≤
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), |2 * p - 1| * r * 2 ^ (2 - p) * u ^ (-p) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (((hf_diff_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le zero_le_one]; norm_num))).1.mono_set Ioo_subset_Ioc_self).norm)
        (hint1.1.mono_set Ioo_subset_Ioc_self) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : u < 1 := by linarith [hu.2]
      have h1u_half : 1 / 2 ≤ 1 - u := by linarith [hu.2]
      have h1xu_ge : 1 / 2 ≤ 1 - x * u := by
        linarith [mul_le_of_le_one_left hu0.le hx_lt1.le]
      have hpow_le {s : ℝ} (hs : 1 / 2 ≤ s) : s ^ (2 * p - 2) ≤ (1 / 2 : ℝ) ^ (2 * p - 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hs (by linarith)
      have hpow1u : (1 - u) ^ (-p) ≤ (1 / 2 : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1u_half (by linarith)
      have hpow_comb :
          (1 - u) ^ (-p) * max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2)) ≤
            (2 : ℝ) ^ (2 - p) := by
        calc (1 - u) ^ (-p) * max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2))
            ≤ (1 / 2 : ℝ) ^ (-p) * (1 / 2 : ℝ) ^ (2 * p - 2) :=
              mul_le_mul hpow1u (max_le (hpow_le h1u_half) (hpow_le h1xu_ge))
                (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) ^ (p - 2) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ = (2 : ℝ) ^ (2 - p) := by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
      rw [Real.norm_eq_abs]
      calc |f1 u - f2 u|
          ≤ |2 * p - 1| * r * u ^ (-p) *
              ((1 - u) ^ (-p) * max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2))) := by
            simpa [mul_assoc] using hdiff_pt hu0 hu1
        _ ≤ |2 * p - 1| * r * u ^ (-p) * (2 : ℝ) ^ (2 - p) :=
            mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        _ = |2 * p - 1| * r * 2 ^ (2 - p) * u ^ (-p) := by ring
    have hcoef : (|2 * p - 1| * 2 ^ (2 - p) * (1 / 2 : ℝ) ^ (1 - p) / (1 - p)) * r ≤
        (2 ^ (2 - p) * |2 * p - 1| / (1 - p)) * r ^ p := by
      have h12 : (1 / 2 : ℝ) ^ (1 - p) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) h1p.le
      calc (|2 * p - 1| * 2 ^ (2 - p) * (1 / 2 : ℝ) ^ (1 - p) / (1 - p)) * r
          ≤ (|2 * p - 1| * 2 ^ (2 - p) * 1 / (1 - p)) * r := by gcongr
        _ = (2 ^ (2 - p) * |2 * p - 1| / (1 - p)) * r := by ring
        _ ≤ (2 ^ (2 - p) * |2 * p - 1| / (1 - p)) * r ^ p := by gcongr
    exact hmono1.trans (hval1 ▸ hcoef)
  have hp2_bd : |∫ u in (1 / 2 : ℝ)..(1 - r), (f1 u - f2 u)| ≤
      (2 ^ p * |2 * p - 1| / (1 - p)) * r ^ p := by
    have hcont2 : ContinuousOn (fun u : ℝ ↦ (2 ^ p * |2 * p - 1| * r) * (1 - u) ^ (p - 2))
        (Icc (1 / 2) (1 - r)) :=
      ContinuousOn.const_mul (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
        Or.inl (by linarith [hu.2])) _
    have hint2 : IntervalIntegrable
        (fun u : ℝ ↦ (2 ^ p * |2 * p - 1| * r) * (1 - u) ^ (p - 2)) volume (1 / 2) (1 - r) :=
      hcont2.intervalIntegrable_of_Icc (by linarith : (1 / 2 : ℝ) ≤ 1 - r)
    have hval2 : ∫ u in (1 / 2 : ℝ)..(1 - r), (2 ^ p * |2 * p - 1| * r) * (1 - u) ^ (p - 2) ≤
        (2 ^ p * |2 * p - 1| / (1 - p)) * r ^ p := by
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (p - 2)) (1 : ℝ)
        (a := (1 / 2 : ℝ)) (b := 1 - r)
      have h0not : (0 : ℝ) ∉ uIcc r (1 / 2) := by
        rw [uIcc_of_le hr_half.le]
        intro h0; linarith [h0.1]
      have hp2_ne : p - 2 ≠ -1 := by linarith
      rw [show (1 : ℝ) - (1 - r) = r by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        integral_rpow (Or.inr ⟨hp2_ne, h0not⟩)] at hsub
      have hrw_int : ∫ u in (1 / 2 : ℝ)..(1 - r), (1 - u) ^ (p - 2) =
          (r ^ (p - 1) - (1 / 2 : ℝ) ^ (p - 1)) / (1 - p) := by
        have h0 : ∫ u in (1 / 2 : ℝ)..(1 - r), (1 - u) ^ (p - 2) =
            ((1 / 2 : ℝ) ^ (p - 1) - r ^ (p - 1)) / (p - 1) := by
          simpa [show (p - 2 : ℝ) + 1 = p - 1 by ring] using hsub
        rw [h0]; field_simp [(by linarith : p - 1 ≠ 0), h1p.ne']; ring
      rw [hrw_int]
      have hle_rp1 : (r ^ (p - 1) - (1 / 2 : ℝ) ^ (p - 1)) / (1 - p) ≤ r ^ (p - 1) / (1 - p) :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) h1p.le
      have hrr : r * r ^ (p - 1) = r ^ p := by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr_pos]; congr 1; ring
      calc (2 ^ p * |2 * p - 1| * r) * ((r ^ (p - 1) - (1 / 2 : ℝ) ^ (p - 1)) / (1 - p))
          ≤ (2 ^ p * |2 * p - 1| * r) * (r ^ (p - 1) / (1 - p)) := by gcongr
        _ = (2 ^ p * |2 * p - 1| / (1 - p)) * (r * r ^ (p - 1)) := by ring
        _ = (2 ^ p * |2 * p - 1| / (1 - p)) * r ^ p := by rw [hrr]
    have hmono2 : |∫ u in (1 / 2 : ℝ)..(1 - r), (f1 u - f2 u)| ≤
        ∫ u in (1 / 2 : ℝ)..(1 - r), (2 ^ p * |2 * p - 1| * r) * (1 - u) ^ (p - 2) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (((hf_diff_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; norm_num)
          (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith))).1.mono_set
          Ioo_subset_Ioc_self).norm)
        (hint2.1.mono_set Ioo_subset_Ioc_self) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hu1 : u < 1 := by linarith [hu.2]
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      have h1xu : 1 - u ≤ 1 - x * u := by linarith [mul_le_of_le_one_left hu0.le hx_lt1.le]
      have hup : u ^ (-p) ≤ 2 ^ p := rpow_neg_le_two_rpow hp0 hu.1.le
      have hmax : max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2)) =
          (1 - u) ^ (2 * p - 2) :=
        max_eq_left (Real.rpow_le_rpow_of_nonpos h1u h1xu (by linarith))
      have hpow_comb : (1 - u) ^ (-p) * (1 - u) ^ (2 * p - 2) = (1 - u) ^ (p - 2) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      rw [Real.norm_eq_abs]
      calc |f1 u - f2 u|
          ≤ |2 * p - 1| * r * u ^ (-p) * (1 - u) ^ (-p) *
              max ((1 - u) ^ (2 * p - 2)) ((1 - x * u) ^ (2 * p - 2)) := hdiff_pt hu0 hu1
        _ = |2 * p - 1| * r * u ^ (-p) * ((1 - u) ^ (-p) * (1 - u) ^ (2 * p - 2)) := by
            rw [hmax]; ring
        _ = |2 * p - 1| * r * u ^ (-p) * (1 - u) ^ (p - 2) := by rw [hpow_comb]
        _ ≤ |2 * p - 1| * r * 2 ^ p * (1 - u) ^ (p - 2) := by gcongr
        _ = (2 ^ p * |2 * p - 1| * r) * (1 - u) ^ (p - 2) := by ring
    exact hmono2.trans hval2
  have hp3_bd : |∫ u in (1 - r)..1, (f1 u - f2 u)| ≤
      (2 ^ p * (1 / p + 2 / (1 - p))) * r ^ p := by
    have hA_int : IntervalIntegrable (fun u : ℝ ↦ 2 ^ p * (1 - u) ^ (p - 1)) volume (1 - r) 1 := by
      have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
        (by linarith : -1 < p - 1)).comp_sub_left (1 : ℝ)
      rw [sub_zero] at hcomp
      exact hcomp.symm.const_mul (2 ^ p)
    have hB_int : IntervalIntegrable
        (fun u : ℝ ↦ 2 ^ p * (2 * r) ^ (2 * p - 1) * (1 - u) ^ (-p)) volume (1 - r) 1 := by
      have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
        (by linarith : -1 < -p)).comp_sub_left (1 : ℝ)
      rw [sub_zero] at hcomp
      exact hcomp.symm.const_mul (2 ^ p * (2 * r) ^ (2 * p - 1))
    have hdom_int := hA_int.add hB_int
    have hval3 : ∫ u in (1 - r)..1,
        (2 ^ p * (1 - u) ^ (p - 1) + 2 ^ p * (2 * r) ^ (2 * p - 1) * (1 - u) ^ (-p)) ≤
        (2 ^ p * (1 / p + 2 / (1 - p))) * r ^ p := by
      rw [intervalIntegral.integral_add hA_int hB_int, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have hA_val : ∫ u in (1 - r)..1, (1 - u) ^ (p - 1) = r ^ p / p := by
        have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (p - 1)) (1 : ℝ)
          (a := 1 - r) (b := 1)
        rw [sub_self, show (1 : ℝ) - (1 - r) = r by ring,
          integral_rpow (Or.inl (by linarith : -1 < p - 1)),
          show (p - 1 : ℝ) + 1 = p by ring, Real.zero_rpow hp0.ne', sub_zero] at h
        exact h
      have hB_val : ∫ u in (1 - r)..1, (1 - u) ^ (-p) = r ^ (1 - p) / (1 - p) := by
        have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (-p)) (1 : ℝ)
          (a := 1 - r) (b := 1)
        rw [sub_self, show (1 : ℝ) - (1 - r) = r by ring,
          integral_rpow (Or.inl (by linarith : -1 < -p)),
          show -p + 1 = 1 - p by ring, Real.zero_rpow h1p.ne', sub_zero] at h
        exact h
      rw [hA_val, hB_val]
      have h2r_le : (2 * r) ^ (2 * p - 1) ≤ 2 * r ^ (2 * p - 1) := by
        rw [Real.mul_rpow zero_le_two hr_pos.le]
        have h2p : (2 : ℝ) ^ (2 * p - 1) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 * p - 1 ≤ 1)
        gcongr
      have hrp_split : r ^ (2 * p - 1) * r ^ (1 - p) = r ^ p := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      calc 2 ^ p * (r ^ p / p) + 2 ^ p * (2 * r) ^ (2 * p - 1) * (r ^ (1 - p) / (1 - p))
          ≤ 2 ^ p * (r ^ p / p) +
              2 ^ p * (2 * r ^ (2 * p - 1)) * (r ^ (1 - p) / (1 - p)) := by gcongr
        _ = (2 ^ p * (1 / p) * r ^ p) +
              (2 ^ p * (2 / (1 - p)) * (r ^ (2 * p - 1) * r ^ (1 - p))) := by ring
        _ = (2 ^ p * (1 / p + 2 / (1 - p))) * r ^ p := by rw [hrp_split]; ring
    have hmono3 : |∫ u in (1 - r)..1, (f1 u - f2 u)| ≤
        ∫ u in (1 - r)..1,
          (2 ^ p * (1 - u) ^ (p - 1) + 2 ^ p * (2 * r) ^ (2 * p - 1) * (1 - u) ^ (-p)) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (((hf_diff_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le zero_le_one]; constructor <;> linarith)
          right_mem_uIcc)).1.mono_set Ioo_subset_Ioc_self).norm)
        (hdom_int.1.mono_set Ioo_subset_Ioc_self) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_half : 1 / 2 ≤ u := by linarith [hu.1, hr_half]
      have hu0 : 0 < u := by linarith
      have hu1 : u < 1 := hu.2
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      have hup : u ^ (-p) ≤ 2 ^ p := rpow_neg_le_two_rpow hp0 hu_half
      have h1xu_pos : 0 < 1 - x * u := by
        linarith [mul_le_of_le_one_right hx_pos.le hu1.le]
      have h1xu_ge : 1 - u ≤ 1 - x * u := by linarith [mul_le_of_le_one_left hu0.le hx_lt1.le]
      have h1xu_le : 1 - x * u ≤ 2 * r := by
        have hxu_eq : 1 - x * u = (1 - u) + r * u := by dsimp [x]; ring
        linarith [hu.1, mul_le_of_le_one_right hr_pos.le hu1.le]
      rw [Real.norm_eq_abs]
      have hf_sub : f1 u - f2 u = u ^ (-p) * (1 - u) ^ (-p) *
          ((1 - x * u) ^ (2 * p - 1) - (1 - u) ^ (2 * p - 1)) := by
        dsimp only [f1, f2]; rw [show 1 - p - 1 = -p by ring]; ring
      rw [hf_sub, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_of_pos (Real.rpow_pos_of_pos h1u _)]
      have hterm_bd : |(1 - x * u) ^ (2 * p - 1) - (1 - u) ^ (2 * p - 1)| ≤
          (1 - u) ^ (2 * p - 1) + (2 * r) ^ (2 * p - 1) := by
        rcases le_or_gt (2 * p - 1) 0 with h2p | h2p
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos h1u h1xu_ge h2p)),
            neg_sub]
          linarith [(Real.rpow_pos_of_pos h1xu_pos (2 * p - 1)).le,
            show (0 : ℝ) ≤ (2 * r) ^ (2 * p - 1) by positivity]
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow h1u.le h1xu_ge h2p.le))]
          linarith [Real.rpow_le_rpow h1xu_pos.le h1xu_le h2p.le,
            (Real.rpow_pos_of_pos h1u (2 * p - 1)).le]
      have hpow_comb : (1 - u) ^ (-p) * (1 - u) ^ (2 * p - 1) = (1 - u) ^ (p - 1) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      calc u ^ (-p) * (1 - u) ^ (-p) * |(1 - x * u) ^ (2 * p - 1) - (1 - u) ^ (2 * p - 1)|
          ≤ 2 ^ p * (1 - u) ^ (-p) * ((1 - u) ^ (2 * p - 1) + (2 * r) ^ (2 * p - 1)) := by gcongr
        _ = 2 ^ p * ((1 - u) ^ (-p) * (1 - u) ^ (2 * p - 1)) +
              2 ^ p * (2 * r) ^ (2 * p - 1) * (1 - u) ^ (-p) := by ring
        _ = 2 ^ p * (1 - u) ^ (p - 1) + 2 ^ p * (2 * r) ^ (2 * p - 1) * (1 - u) ^ (-p) := by
              rw [hpow_comb]
    exact hmono3.trans hval3
  rw [h_tot_split, ← hrp_eq]
  calc |(∫ u in (0 : ℝ)..(1 / 2 : ℝ), (f1 u - f2 u)) +
        (∫ u in (1 / 2 : ℝ)..(1 - r), (f1 u - f2 u)) +
        (∫ u in (1 - r)..1, (f1 u - f2 u))|
      ≤ |∫ u in (0 : ℝ)..(1 / 2 : ℝ), (f1 u - f2 u)| +
          |∫ u in (1 / 2 : ℝ)..(1 - r), (f1 u - f2 u)| +
          |∫ u in (1 - r)..1, (f1 u - f2 u)| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (2 ^ (2 - p) * |2 * p - 1| / (1 - p)) * r ^ p +
          (2 ^ p * |2 * p - 1| / (1 - p)) * r ^ p +
          (2 ^ p * (1 / p + 2 / (1 - p))) * r ^ p := by gcongr
    _ = (2 ^ (2 - p) * |2 * p - 1| / (1 - p) + 2 ^ p * |2 * p - 1| / (1 - p) +
          2 ^ p * (1 / p + 2 / (1 - p))) * r ^ p := by ring

private lemma abs_realDufresneKernel_zero_neg_sub_gamma_le_on_Ici_one {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |realDufresneKernel 0 (-p) y - Real.Gamma p| ≤ C * Real.exp (-(2 * p) * y) := by
  let A : ℝ := Real.Gamma (1 - p) / Real.Gamma (2 - 2 * p)
  let B : ℝ := Real.Gamma (2 - 2 * p) * Real.Gamma p / (Real.Gamma 1 * Real.Gamma (1 - p))
  let C_hyp : ℝ := (Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p))) *
    (2 ^ (2 - p) * |2 * p - 1| / (1 - p) + 2 ^ p * |2 * p - 1| / (1 - p) +
      2 ^ p * (1 / p + 2 / (1 - p)))
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hc22p : 0 < 2 - 2 * p := by linarith
  have hA_pos : 0 < A := div_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos hc22p)
  have hB_pos : 0 < B := by
    dsimp [B]; rw [Real.Gamma_one, one_mul]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hc22p) (Real.Gamma_pos_of_pos hp0))
      (Real.Gamma_pos_of_pos h1p)
  have hC_hyp_nn : 0 ≤ C_hyp := by dsimp [C_hyp]; positivity
  have hAB : A * B = Real.Gamma p := by
    dsimp [A, B]; rw [Real.Gamma_one, one_mul]
    field_simp [(Real.Gamma_pos_of_pos h1p).ne', (Real.Gamma_pos_of_pos hc22p).ne']
  let C_pow : ℝ := 2 ^ (|1 - 2 * p| + 1) * max 1 |1 - 2 * p|
  let C : ℝ := A * (C_pow * (B + C_hyp) + C_hyp)
  refine ⟨C, by dsimp [C]; positivity, fun y hy1 ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hp_ne : -p ≠ -1 := by linarith
  rw [realDufresneKernel_of_ne_neg_one 0 hp_ne hy_pos.le]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add,
    show -p + 1 = 1 - p by ring, show 2 * (-p) + 2 = 2 - 2 * p by ring,
    show 2 + 2 * (-p) = 2 - 2 * p by ring, show 2 * (-p) + 1 = 1 - 2 * p by ring,
    show 1 + 2 * (-p) = 1 - 2 * p by ring, show 1 + (-p) = 1 - p by ring]
  let r : ℝ := Real.exp (-2 * y)
  let x : ℝ := 1 - r
  let H : ℝ := ordinaryHypergeometric (1 - 2 * p) (1 - p) (2 - 2 * p) x
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_half : r < 1 / 2 := exp_neg_two_mul_lt_half hy1
  have hx_ge : 1 / 2 ≤ x := by dsimp [x]; linarith
  have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
  have hx_pow_bd : |x ^ (1 - 2 * p) - 1| ≤ C_pow * r := by
    have hmvt := abs_rpow_sub_rpow_of_pos_le (α := 1 - 2 * p) (by linarith : 0 < x) hx_le1
    rw [show 1 - x = r by dsimp [x]; ring] at hmvt
    have hmax_bd : max (x ^ ((1 - 2 * p) - 1)) ((1 : ℝ) ^ ((1 - 2 * p) - 1)) ≤
        2 ^ (|1 - 2 * p| + 1) := by
      rw [Real.one_rpow]
      have hx_pow_le : x ^ ((1 - 2 * p) - 1) ≤ 2 ^ (|1 - 2 * p| + 1) := by
        rcases le_total ((1 - 2 * p) - 1) 0 with hexp | hexp
        · have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hx_ge hexp
          have h2 : (1 / 2 : ℝ) ^ ((1 - 2 * p) - 1) = 2 ^ (-(1 - 2 * p - 1)) := by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
          exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith [neg_le_abs (1 - 2 * p)]))
        · have h1 := Real.rpow_le_rpow (by linarith) hx_le1 hexp
          rw [Real.one_rpow] at h1
          exact h1.trans (Real.one_le_rpow one_le_two (by positivity))
      exact max_le hx_pow_le (Real.one_le_rpow one_le_two (by positivity))
    calc |x ^ (1 - 2 * p) - 1|
        = |(1 : ℝ) ^ (1 - 2 * p) - x ^ (1 - 2 * p)| := by rw [Real.one_rpow, abs_sub_comm]
      _ ≤ |1 - 2 * p| * r * max (x ^ ((1 - 2 * p) - 1)) ((1 : ℝ) ^ ((1 - 2 * p) - 1)) := hmvt
      _ ≤ |1 - 2 * p| * r * 2 ^ (|1 - 2 * p| + 1) := by gcongr
      _ ≤ (max 1 |1 - 2 * p|) * r * 2 ^ (|1 - 2 * p| + 1) := by gcongr; exact le_max_right _ _
      _ = C_pow * r := by dsimp [C_pow]; ring
  have hH_bd : |H - B| ≤ C_hyp * Real.exp (-(2 * p) * y) := euler_diff_integral_bound hp0 hp1 hy1
  have hrp_eq : Real.exp (-(2 * p) * y) = r ^ p := by
    dsimp [r]; rw [← Real.exp_mul]; congr 1; ring
  have hr_le_rp : r ≤ Real.exp (-(2 * p) * y) := by
    rw [hrp_eq]; simpa using Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) hp1.le
  have hH_abs : |H| ≤ B + C_hyp := by
    have h1 : |H| ≤ |H - B| + |B| := by simpa using abs_add_le (H - B) B
    have hexp_le1 : Real.exp (-(2 * p) * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hp0.le, hy_pos.le])
    rw [abs_of_pos hB_pos] at h1
    nlinarith [mul_le_mul_of_nonneg_left hexp_le1 hC_hyp_nn]
  change |A * x ^ (1 - 2 * p) * H - Real.Gamma p| ≤ C * Real.exp (-(2 * p) * y)
  have hsplit : A * x ^ (1 - 2 * p) * H - Real.Gamma p =
      A * ((x ^ (1 - 2 * p) - 1) * H + (H - B)) := by rw [← hAB]; ring
  rw [hsplit, abs_mul, abs_of_pos hA_pos]
  calc A * |(x ^ (1 - 2 * p) - 1) * H + (H - B)|
      ≤ A * (|x ^ (1 - 2 * p) - 1| * |H| + |H - B|) := by
        gcongr; simpa [abs_mul] using abs_add_le ((x ^ (1 - 2 * p) - 1) * H) (H - B)
    _ ≤ A * ((C_pow * r) * (B + C_hyp) + C_hyp * Real.exp (-(2 * p) * y)) := by gcongr
    _ ≤ A * ((C_pow * Real.exp (-(2 * p) * y)) * (B + C_hyp) +
          C_hyp * Real.exp (-(2 * p) * y)) := by
        have hCp : 0 ≤ C_pow := by dsimp [C_pow]; positivity
        gcongr
    _ = C * Real.exp (-(2 * p) * y) := by dsimp [C]; ring

/-- **Exponential decay of `realDufresneKernel 0 (-p) y - Γ(p)` on `[1, ∞)`** for all
`p ∈ (0, 1]`. -/
theorem abs_realDufresneKernel_sub_gamma_le_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      |realDufresneKernel 0 (-p) y - Real.Gamma p| ≤ C * Real.exp (-(2 * p) * y) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · refine ⟨4, by norm_num, fun y hy1 ↦ ?_⟩
    rw [Real.Gamma_one, realDufresneKernel_zero_neg_one,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_lt_coth_of_pos (by linarith)).le),
      show -(2 * (1 : ℝ)) * y = -2 * y by ring]
    exact coth_sub_one_le_exp hy1
  · exact abs_realDufresneKernel_zero_neg_sub_gamma_le_on_Ici_one hp0 hp_lt

private lemma continuousOn_realDufresneKernel_zero_neg_Ioi (p : ℝ) :
    ContinuousOn (fun y : ℝ ↦ realDufresneKernel 0 (-p) y) (Ioi 0) := by
  rcases eq_or_ne (-p) (-1) with hp | hp
  · obtain rfl : p = 1 := by linarith
    simp_rw [realDufresneKernel_zero_neg_one]
    exact fun y hy ↦ (Real.continuousAt_coth (show 0 < y from hy).ne').continuousWithinAt
  · intro y hy
    have hy0 : 0 < y := hy
    have hcongr : (fun z : ℝ ↦ realDufresneKernel 0 (-p) z) =ᶠ[𝓝[Ioi 0] y]
        fun z : ℝ ↦ (Real.Gamma (-p + 1) / Real.Gamma (2 * (-p) + 2)) *
          (1 - Real.exp (-2 * z)) ^ (1 + 2 * (-p)) *
          ordinaryHypergeometric (2 * (-p) + 1) (1 + (-p)) (2 + 2 * (-p))
            (1 - Real.exp (-2 * z)) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [realDufresneKernel_of_ne_neg_one 0 hp (show 0 < z from hz).le]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hcongr (by
      rw [realDufresneKernel_of_ne_neg_one 0 hp hy0.le]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add])
    have he_pos : 0 < 1 - Real.exp (-2 * y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hball : 1 - Real.exp (-2 * y) ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he_pos]
      exact sub_lt_self 1 (Real.exp_pos _)
    have hhg : ContinuousAt
        (ordinaryHypergeometric (2 * (-p) + 1) (1 + (-p)) (2 + 2 * (-p)))
        (1 - Real.exp (-2 * y)) :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (2 * (-p) + 1) (1 + (-p)) (2 + 2 * (-p))
        _ hball).continuousAt
    have h1 : ContinuousAt (fun z : ℝ ↦ 1 - Real.exp (-2 * z)) y := by fun_prop
    have h2 : ContinuousAt (fun z : ℝ ↦ (1 - Real.exp (-2 * z)) ^ (1 + 2 * (-p))) y :=
      ContinuousAt.rpow h1 continuousAt_const (Or.inl he_pos.ne')
    exact ((continuousAt_const.mul h2).mul
      (ContinuousAt.comp (f := fun z : ℝ ↦ 1 - Real.exp (-2 * z)) hhg h1)).continuousWithinAt

private lemma abs_realDufresneKernel_zero_neg_le_on_Ioc_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Ioc (0 : ℝ) 1,
      y * |realDufresneKernel 0 (-p) y| ≤ M * y ^ (2 - 2 * p) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · refine ⟨2, by norm_num, fun y hy ↦ ?_⟩
    rw [realDufresneKernel_zero_neg_one, show 2 - 2 * (1 : ℝ) = 0 by norm_num, Real.rpow_zero,
      mul_one, abs_of_pos (Real.coth_pos_of_pos hy.1)]
    linarith [mul_coth_le_one_add hy.1, hy.2]
  · have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    have hc22p : 0 < 2 - 2 * p := by linarith
    have hp_ne : -p ≠ -1 := by linarith
    have h_euler_bd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
        |ordinaryHypergeometric (1 - 2 * p) (1 - p) (2 - 2 * p) x| ≤ M0 := by
      let C0 : ℝ := Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p))
      let M1 : ℝ := ∫ u in (0 : ℝ)..1, u ^ (-p) * (1 - u) ^ (-p)
      let M2 : ℝ := ∫ u in (0 : ℝ)..1, u ^ (-p) * (1 - u) ^ (p - 1)
      refine ⟨C0 * (M1 + M2), mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos hc22p).le
        (mul_nonneg (Real.Gamma_pos_of_pos h1p).le (Real.Gamma_pos_of_pos h1p).le))
        (add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
            mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
          (intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
            mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))),
        fun x hx ↦ ?_⟩
      have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
      have h_euler := Real.ordinaryHypergeometric_eq_euler_integral (1 - 2 * p) (a := 1 - p)
        (c := 2 - 2 * p) (x := x) h1p (by linarith) hx_abs
      rw [ordinaryHypergeometric_symm, h_euler, show (2 - 2 * p) - (1 - p) = 1 - p by ring,
        show -(1 - 2 * p) = 2 * p - 1 by ring, show (1 - p) - 1 = -p by ring]
      have hC0_pos : 0 < C0 := div_pos (Real.Gamma_pos_of_pos hc22p)
        (mul_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos h1p))
      rw [show Real.Gamma (2 - 2 * p) / (Real.Gamma (1 - p) * Real.Gamma (1 - p)) = C0 from rfl,
        abs_mul, abs_of_pos hC0_pos]
      refine mul_le_mul_of_nonneg_left ?_ hC0_pos.le
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p) * (1 - u) ^ (-p)) volume 0 1 := by
        simpa [show 1 - p - 1 = -p by ring] using
          TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow h1p h1p
            ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p) * (1 - u) ^ (p - 1)) volume 0 1 := by
        simpa [show 1 - p - 1 = -p by ring] using
          TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow h1p hp0
            ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hf_int : IntervalIntegrable
          (fun u : ℝ ↦ u ^ (-p) * (1 - u) ^ (-p) * (1 - x * u) ^ (2 * p - 1)) volume 0 1 := by
        have hcont : ContinuousOn (fun u : ℝ ↦ (1 - x * u) ^ (2 * p - 1)) (Icc 0 1) := by
          refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
          linarith [hx.2, mul_le_of_le_one_right hx.1.le hu.2]
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
          (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h1p, h1p⟩).congr_fun
            (fun u _ ↦ by rw [show 1 - p - 1 = -p by ring]) measurableSet_Ioo)
            |>.mul_continuousOn_of_subset hcont measurableSet_Ioo isCompact_Icc
              Ioo_subset_Icc_self)
      rw [show M1 + M2 =
        ∫ u in (0 : ℝ)..1, (u ^ (-p) * (1 - u) ^ (-p) + u ^ (-p) * (1 - u) ^ (p - 1)) from
        (intervalIntegral.integral_add hint1 hint2).symm]
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (hf_int.1.mono_set Ioo_subset_Ioc_self).norm
        ((hint1.add hint2).1.mono_set Ioo_subset_Ioc_self) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have h1xu : 1 - u ≤ 1 - x * u := by linarith [mul_le_of_le_one_left hu0.le hx.2.le]
      have h1xu_le1 : 1 - x * u ≤ 1 := by linarith [mul_nonneg hx.1.le hu0.le]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_of_pos (Real.rpow_pos_of_pos h1u _),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      have hrpow_bd : (1 - x * u) ^ (2 * p - 1) ≤ (1 - u) ^ (2 * p - 1) + 1 := by
        rcases le_or_gt (2 * p - 1) 0 with h2p | h2p
        · exact (Real.rpow_le_rpow_of_nonpos h1u h1xu h2p).trans
            (le_add_of_nonneg_right zero_le_one)
        · exact ((Real.rpow_le_rpow (by linarith) h1xu_le1 h2p.le).trans_eq
            (Real.one_rpow _)).trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos h1u _).le)
      have hpow_comb : (1 - u) ^ (-p) * (1 - u) ^ (2 * p - 1) = (1 - u) ^ (p - 1) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      calc u ^ (-p) * (1 - u) ^ (-p) * (1 - x * u) ^ (2 * p - 1)
          ≤ u ^ (-p) * (1 - u) ^ (-p) * ((1 - u) ^ (2 * p - 1) + 1) := by gcongr
        _ = u ^ (-p) * (1 - u) ^ (-p) + u ^ (-p) * ((1 - u) ^ (-p) * (1 - u) ^ (2 * p - 1)) := by
            ring
        _ = u ^ (-p) * (1 - u) ^ (-p) + u ^ (-p) * (1 - u) ^ (p - 1) := by rw [hpow_comb]
    rcases h_euler_bd with ⟨M0, hM0, hM0_bd⟩
    let C1 : ℝ := Real.Gamma (1 - p) / Real.Gamma (2 - 2 * p)
    have hC1_pos : 0 < C1 := div_pos (Real.Gamma_pos_of_pos h1p) (Real.Gamma_pos_of_pos hc22p)
    let c_exp : ℝ := max (2 ^ (1 - 2 * p)) ((1 - Real.exp (-2)) ^ (1 - 2 * p))
    have hc_exp_pos : 0 < c_exp := lt_max_of_lt_left (by positivity)
    refine ⟨C1 * M0 * c_exp, by positivity, fun y hy ↦ ?_⟩
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have h_low : (1 - Real.exp (-2)) * y ≤ 1 - Real.exp (-2 * y) := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ))
        (by linarith : 0 ≤ 1 - y) hy0.le (by ring : (1 - y) + y = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      rw [show y * -2 = -2 * y by ring] at hconv; linarith
    have h_up : 1 - Real.exp (-2 * y) ≤ 2 * y := by linarith [Real.add_one_le_exp (-2 * y)]
    have h1e_pos : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hexp_pos : 0 < 1 - Real.exp (-2 * y) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hx_pow_bd : (1 - Real.exp (-2 * y)) ^ (1 - 2 * p) ≤ c_exp * y ^ (1 - 2 * p) := by
      rcases le_total (1 - 2 * p) 0 with h12p | h12p
      · have hle := Real.rpow_le_rpow_of_nonpos (mul_pos h1e_pos hy0) h_low h12p
        rw [Real.mul_rpow h1e_pos.le hy0.le] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have hle := Real.rpow_le_rpow hexp_pos.le h_up h12p
        rw [Real.mul_rpow zero_le_two hy0.le] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [realDufresneKernel_of_ne_neg_one 0 hp_ne hy0.le]
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add,
      show -p + 1 = 1 - p by ring, show 2 * (-p) + 2 = 2 - 2 * p by ring,
      show 2 + 2 * (-p) = 2 - 2 * p by ring, show 2 * (-p) + 1 = 1 - 2 * p by ring,
      show 1 + 2 * (-p) = 1 - 2 * p by ring, show 1 + (-p) = 1 - p by ring]
    rw [abs_mul, abs_mul, abs_of_pos hC1_pos, abs_of_pos (Real.rpow_pos_of_pos hexp_pos _)]
    have hH := hM0_bd (1 - Real.exp (-2 * y)) ⟨hexp_pos, sub_lt_self 1 (Real.exp_pos _)⟩
    have hy_comb : y * y ^ (1 - 2 * p) = y ^ (2 - 2 * p) := by
      nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_add hy0]; congr 1; ring
    change y * (C1 * (1 - Real.exp (-2 * y)) ^ (1 - 2 * p) *
      |ordinaryHypergeometric (1 - 2 * p) (1 - p) (2 - 2 * p) (1 - Real.exp (-2 * y))|) ≤ _
    calc y * (C1 * (1 - Real.exp (-2 * y)) ^ (1 - 2 * p) *
          |ordinaryHypergeometric (1 - 2 * p) (1 - p) (2 - 2 * p) (1 - Real.exp (-2 * y))|)
        ≤ y * (C1 * (c_exp * y ^ (1 - 2 * p)) * M0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hx_pow_bd hC1_pos.le)
            hH (abs_nonneg _) (by positivity)) hy0.le
      _ = (C1 * M0 * c_exp) * (y * y ^ (1 - 2 * p)) := by ring
      _ = (C1 * M0 * c_exp) * y ^ (2 - 2 * p) := by rw [hy_comb]

/-- **Polynomial-moment integrability of `realDufresneKernel 0 (-p) y - Γ(p)` on `(0, ∞)`** for
every `p ∈ (0, 1]` and `k : ℕ`: `y ↦ y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Γ(p)|` is
integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_abs_realDufresneKernel_sub_gamma_Ioi
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Real.Gamma p|)
      (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Real.Gamma p|)
      (volume.restrict (Ioi 0)) :=
    ((continuousOn_id.pow (k + 1)).mul
      ((continuousOn_realDufresneKernel_zero_neg_Ioi p).sub
        continuousOn_const).abs).aestronglyMeasurable measurableSet_Ioi
  have hIoc : IntegrableOn
      (fun y : ℝ ↦ y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Real.Gamma p|)
      (Ioc 0 1) volume := by
    obtain ⟨M, _, hM_bd⟩ := abs_realDufresneKernel_zero_neg_le_on_Ioc_one hp0 hp1
    have hdom : IntegrableOn (fun y : ℝ ↦ M * y ^ (2 - 2 * p) + Real.Gamma p)
        (Ioc 0 1) volume := by
      have hrpow_ioc : IntegrableOn (fun y : ℝ ↦ y ^ (2 - 2 * p)) (Ioc 0 1) volume :=
        (integrableOn_Ioc_iff_integrableOn_Ioo'
          (by rw [measure_singleton]; exact ENNReal.zero_ne_top) (by simp)).mpr
          ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))
      exact (hrpow_ioc.const_mul M).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    refine hdom.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hyk_le : y ^ (k + 1) ≤ y :=
      pow_succ' y k ▸ mul_le_of_le_one_right hy0.le (pow_le_one₀ hy0.le hy1)
    have htri : |realDufresneKernel 0 (-p) y - Real.Gamma p| ≤
        |realDufresneKernel 0 (-p) y| + Real.Gamma p := by
      simpa [abs_of_pos (Real.Gamma_pos_of_pos hp0)] using
        abs_sub (realDufresneKernel 0 (-p) y) (Real.Gamma p)
    have hyk_bd := hM_bd y hy
    have hgam_pos := (Real.Gamma_pos_of_pos hp0).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Real.Gamma p|
        ≤ y * |realDufresneKernel 0 (-p) y - Real.Gamma p| :=
          mul_le_mul_of_nonneg_right hyk_le (abs_nonneg _)
      _ ≤ y * (|realDufresneKernel 0 (-p) y| + Real.Gamma p) :=
          mul_le_mul_of_nonneg_left htri hy0.le
      _ = y * |realDufresneKernel 0 (-p) y| + y * Real.Gamma p := by ring
      _ ≤ M * y ^ (2 - 2 * p) + 1 * Real.Gamma p := by gcongr
      _ = M * y ^ (2 - 2 * p) + Real.Gamma p := by ring
  have hIoi : IntegrableOn
      (fun y : ℝ ↦ y ^ (k + 1) * |realDufresneKernel 0 (-p) y - Real.Gamma p|)
      (Ioi 1) volume := by
    obtain ⟨C, hC, hC_bd⟩ := abs_realDufresneKernel_sub_gamma_le_exp hp0 hp1
    have hdom : IntegrableOn
        (fun y : ℝ ↦ C * (y ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-(2 * p) * y)))
        (Ioi 1) volume := by
      let a : ℝ := ((k + 2 : ℕ) : ℝ)
      have ha : 0 < a := by dsimp [a]; positivity
      have hb : 0 < 2 * p := by positivity
      have hexp := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a) ha hb
      have hint_0 : IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * Real.exp (-(2 * p * y)))
          (Ioi 0) volume := by
        by_contra hni
        rw [integral_undef hni] at hexp
        linarith [show (0 : ℝ) < (1 / (2 * p)) ^ a * Real.Gamma a by positivity]
      refine IntegrableOn.congr_fun ((hint_0.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C)
        (fun y _ ↦ ?_) measurableSet_Ioi
      dsimp only [a]
      rw [show ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, neg_mul]
    refine hdom.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 ≤ y := (show 1 < y from hy).le
    have hy0 : 0 ≤ y := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (hC_bd y hy1) (by positivity)).trans_eq (by ring)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

end GeneralKernelDecay

/-! ### 2. Inductive Propagation of `O(t^(-3/2))` Negative-Moment Asymptotics -/

section GeneralNegativeMomentAsymptotics

private lemma integrableOn_and_integral_mul_exp_neg_sq_div_two_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t))) (Ioi 0) volume ∧
      ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) = t := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.exp (-(1 / (2 * t) * u))) zero_lt_two
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hb
  rw [Real.Gamma_one, mul_one, Real.rpow_one, one_div, one_div, inv_inv] at hgamma
  simp only [one_div] at hsub
  rw [hgamma] at hsub
  have hcongr : ∫ x in Ioi (0 : ℝ),
      ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • ((x ^ (2 : ℝ)) ^ ((1 : ℝ) - 1) *
        Real.exp (-((2 * t)⁻¹ * x ^ (2 : ℝ)))) =
      (2 : ℝ) * ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [smul_eq_mul]
    rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two]
    ring_nf
  have hval : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) = t := by linarith
  refine ⟨?_, hval⟩
  by_contra hni; rw [integral_undef hni] at hval; linarith

private lemma inv_sqrt_two_pi_t_eq (t : ℝ) (ht : 0 < t) :
    (1 / Real.sqrt (2 * Real.pi * t ^ 3)) * t = 1 / Real.sqrt (2 * Real.pi * t) := by
  have h1 : Real.sqrt (2 * Real.pi * t ^ 3) = t * Real.sqrt (2 * Real.pi * t) := by
    have hsq1 : (Real.sqrt (2 * Real.pi * t ^ 3)) ^ 2 = 2 * Real.pi * t ^ 3 :=
      Real.sq_sqrt (by positivity)
    have hsq2 : (t * Real.sqrt (2 * Real.pi * t)) ^ 2 = 2 * Real.pi * t ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsq1.trans hsq2.symm)
  rw [h1]; field_simp [ht.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * t)).ne']

private lemma isBigO_rpow_of_le {α β : ℝ} (h : α ≤ β) :
    (fun t : ℝ ↦ t ^ α) =O[atTop] fun t : ℝ ↦ t ^ β := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht h

private def dufresneErrMoment (p : ℝ) (r s : ℕ) (t : ℝ) : ℝ :=
  t ^ (-(3 / 2 : ℝ) - (r : ℝ)) *
    ∫ y in Ioi (0 : ℝ), y ^ (2 * s + 1) * Real.exp (-y ^ 2 / (2 * t)) *
      (realDufresneKernel 0 (-p) y - Real.Gamma p)

private lemma dufresneErrMoment_isBigO {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (r s : ℕ) :
    dufresneErrMoment p r s =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ) - (r : ℝ)) := by
  let err_k : ℝ → ℝ := fun y ↦ realDufresneKernel 0 (-p) y - Real.Gamma p
  have hint_err : IntegrableOn (fun y : ℝ ↦ y ^ (2 * s + 1) * |err_k y|) (Ioi 0) volume := by
    simpa [err_k] using integrableOn_pow_mul_abs_realDufresneKernel_sub_gamma_Ioi hp0 hp1 (2 * s)
  let I_s : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (2 * s + 1) * |err_k y|
  refine IsBigO.of_bound I_s ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hdom : |∫ y in Ioi (0 : ℝ), y ^ (2 * s + 1) * Real.exp (-y ^ 2 / (2 * t)) * err_k y| ≤
      I_s := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_err ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hexp1 : Real.exp (-y ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
        (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hy0 _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp1) (abs_nonneg _)
  dsimp only [dufresneErrMoment]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), mul_comm I_s]
  exact mul_le_mul_of_nonneg_left hdom (Real.rpow_pos_of_pos ht _).le

private lemma dufresneErrMoment_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (r s : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (dufresneErrMoment p r s)
      ((-(3 / 2 : ℝ) - (r : ℝ)) * dufresneErrMoment p (r + 1) s t₀ +
        (1 / 2 : ℝ) * dufresneErrMoment p (r + 2) (s + 1) t₀) t₀ := by
  let err_k : ℝ → ℝ := fun y ↦ realDufresneKernel 0 (-p) y - Real.Gamma p
  let F : ℝ → ℝ → ℝ := fun t y ↦
    y ^ (2 * s + 1) * Real.exp (-y ^ 2 / (2 * t)) * err_k y
  let F' : ℝ → ℝ → ℝ := fun t y ↦
    (1 / (2 * t ^ 2)) * (y ^ (2 * (s + 1) + 1) * Real.exp (-y ^ 2 / (2 * t)) * err_k y)
  let bound : ℝ → ℝ := fun y ↦
    (1 / (2 * (t₀ / 2) ^ 2)) * (y ^ (2 * (s + 1) + 1) * |err_k y|)
  have hF_int (t : ℝ) (ht : 0 < t) : Integrable (F t) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_pow_mul_abs_realDufresneKernel_sub_gamma_Ioi hp0 hp1 (2 * s)).mono'
      ((((continuousOn_id.pow (2 * s + 1)).mul
        (Real.continuous_exp.continuousOn.comp
          (((continuousOn_id.pow 2).neg).div_const (2 * t)) (mapsTo_univ _ _))).mul
        ((continuousOn_realDufresneKernel_zero_neg_Ioi p).sub
          continuousOn_const)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hexp1 : Real.exp (-y ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
        (by positivity))
    dsimp only [F, err_k]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hy0 _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp1) (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ioi 0)) :=
    ((continuousOn_const.mul ((continuousOn_id.pow (2 * (s + 1) + 1)).mul
      (Real.continuous_exp.continuousOn.comp
        (((continuousOn_id.pow 2).neg).div_const (2 * t₀)) (mapsTo_univ _ _)) |>.mul
      ((continuousOn_realDufresneKernel_zero_neg_Ioi p).sub
        continuousOn_const)))).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    simpa [bound, err_k] using
      (integrableOn_pow_mul_abs_realDufresneKernel_sub_gamma_Ioi hp0 hp1
        (2 * (s + 1))).const_mul _
  have h_ball : Metric.ball t₀ (t₀ / 2) ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (half_pos ht₀)
  have h_ball_pos : ∀ t ∈ Metric.ball t₀ (t₀ / 2), t₀ / 2 < t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht; linarith
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ t ∈ Metric.ball t₀ (t₀ / 2),
      HasDerivAt (fun x ↦ F x y) (F' t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _ t ht
    have ht_pos : 0 < t := (half_pos ht₀).trans (h_ball_pos t ht)
    have hq : HasDerivAt (fun x : ℝ ↦ -y ^ 2 / (2 * x)) (y ^ 2 / (2 * t ^ 2)) t := by
      refine ((hasDerivAt_inv ht_pos.ne').const_mul (-y ^ 2 / 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ring) |>.congr_deriv ?_
      field_simp [ht_pos.ne']
    refine ((hq.exp.const_mul (y ^ (2 * s + 1))).mul_const (err_k y)).congr_deriv ?_
    dsimp only [F']
    rw [show y ^ (2 * (s + 1) + 1) = y ^ (2 * s + 1) * y ^ 2 by ring]; ring
  have h_bd : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ∀ t ∈ Metric.ball t₀ (t₀ / 2),
      ‖F' t y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy t ht
    have hy0 : 0 < y := hy
    have ht_low : t₀ / 2 < t := h_ball_pos t ht
    have ht_pos : 0 < t := (half_pos ht₀).trans ht_low
    have hexp1 : Real.exp (-y ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
        (by positivity))
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * t ^ 2)), abs_of_pos (pow_pos hy0 _),
      abs_of_pos (Real.exp_pos _)]
    have hinv : 1 / (2 * t ^ 2) ≤ 1 / (2 * (t₀ / 2) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    calc (1 / (2 * t ^ 2)) * (y ^ (2 * (s + 1) + 1) * Real.exp (-y ^ 2 / (2 * t)) * |err_k y|)
        ≤ (1 / (2 * (t₀ / 2) ^ 2)) * (y ^ (2 * (s + 1) + 1) * 1 * |err_k y|) := by gcongr
      _ = (1 / (2 * (t₀ / 2) ^ 2)) * (y ^ (2 * (s + 1) + 1) * |err_k y|) := by ring
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) := by
    filter_upwards [h_ball] with t ht
    exact (hF_int t ((half_pos ht₀).trans (h_ball_pos t ht))).aestronglyMeasurable
  have h_int_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le h_ball hF_meas
    (hF_int t₀ ht₀) hF'_meas h_bd hbound_int h_diff
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ) - (r : ℝ)))
      ((-(3 / 2 : ℝ) - (r : ℝ)) * t₀ ^ (-(3 / 2 : ℝ) - (r : ℝ) - 1)) t₀ :=
    Real.hasDerivAt_rpow_const (Or.inl ht₀.ne')
  refine (hd_pow.mul h_int_deriv.2).congr_deriv ?_
  have hpow1 : t₀ ^ (-(3 / 2 : ℝ) - (r : ℝ) - 1) =
      t₀ ^ (-(3 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
  have hpow2 : t₀ ^ (-(3 / 2 : ℝ) - (r : ℝ)) * (1 / (2 * t₀ ^ 2)) =
      (1 / 2 : ℝ) * t₀ ^ (-(3 / 2 : ℝ) - ((r + 2 : ℕ) : ℝ)) := by
    rw [show (1 / (2 * t₀ ^ 2) : ℝ) = (1 / 2) * t₀ ^ (-(2 : ℝ)) by
      rw [Real.rpow_neg ht₀.le, Real.rpow_two, div_eq_mul_inv, mul_inv]; ring]
    rw [← mul_assoc, mul_comm (t₀ ^ (-(3 / 2 : ℝ) - (r : ℝ))) (1 / 2), mul_assoc,
      ← Real.rpow_add ht₀]
    congr 2; push_cast; ring
  have hpull : ∫ y in Ioi (0 : ℝ), F' t₀ y = (1 / (2 * t₀ ^ 2)) *
      ∫ y in Ioi (0 : ℝ), y ^ (2 * (s + 1) + 1) * Real.exp (-y ^ 2 / (2 * t₀)) * err_k y := by
    dsimp [F']; rw [integral_const_mul]
  rw [hpull, hpow1]
  dsimp only [dufresneErrMoment, F, err_k]
  rw [← mul_assoc (t₀ ^ (-(3 / 2 : ℝ) - (r : ℝ))) (1 / (2 * t₀ ^ 2)), hpow2]; ring

private lemma contDiffOn_dufresneErrMoment {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ (k r s : ℕ), ContDiffOn ℝ k (dufresneErrMoment p r s) (Ioi 0) := by
  intro k
  induction k with
  | zero =>
    exact fun r s ↦ contDiffOn_zero.mpr fun t ht ↦
      (dufresneErrMoment_hasDerivAt hp0 hp1 r s ht).continuousAt.continuousWithinAt
  | succ k ih =>
    intro r s
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦
        (dufresneErrMoment_hasDerivAt hp0 hp1 r s ht).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    refine (((ih (r + 1) s).const_smul (-(3 / 2 : ℝ) - (r : ℝ))).add
      ((ih (r + 2) (s + 1)).const_smul (1 / 2 : ℝ))).congr fun t ht ↦ ?_
    simp only [smul_eq_mul]
    exact (dufresneErrMoment_hasDerivAt hp0 hp1 r s ht).deriv

private lemma iteratedDeriv_dufresneErrMoment_isBigO {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ (k r s : ℕ), (fun t : ℝ ↦ iteratedDeriv k (dufresneErrMoment p r s) t)
      =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ) - (r : ℝ) - (k : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro r s; simpa [iteratedDeriv_zero] using dufresneErrMoment_isBigO hp0 hp1 r s
  | succ k ih =>
    intro r s
    have hev : (fun t : ℝ ↦ iteratedDeriv (k + 1) (dufresneErrMoment p r s) t) =ᶠ[atTop]
        fun t : ℝ ↦
          (-(3 / 2 : ℝ) - (r : ℝ)) * iteratedDeriv k (dufresneErrMoment p (r + 1) s) t +
            (1 / 2 : ℝ) * iteratedDeriv k (dufresneErrMoment p (r + 2) (s + 1)) t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hderiv_ev : deriv (dufresneErrMoment p r s) =ᶠ[𝓝 t]
          fun x ↦ (-(3 / 2 : ℝ) - (r : ℝ)) * dufresneErrMoment p (r + 1) s x +
            (1 / 2 : ℝ) * dufresneErrMoment p (r + 2) (s + 1) x := by
        filter_upwards [Ioi_mem_nhds ht] with x hx
        exact (dufresneErrMoment_hasDerivAt hp0 hp1 r s hx).deriv
      have hc1 : ContDiffAt ℝ k (dufresneErrMoment p (r + 1) s) t :=
        (contDiffOn_dufresneErrMoment hp0 hp1 k (r + 1) s t ht).contDiffAt
          (isOpen_Ioi.mem_nhds ht)
      have hc2 : ContDiffAt ℝ k (dufresneErrMoment p (r + 2) (s + 1)) t :=
        (contDiffOn_dufresneErrMoment hp0 hp1 k (r + 2) (s + 1) t ht).contDiffAt
          (isOpen_Ioi.mem_nhds ht)
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
      change iteratedDeriv k
        ((fun x ↦ (-(3 / 2 : ℝ) - (r : ℝ)) * dufresneErrMoment p (r + 1) s x) +
          fun x ↦ (1 / 2 : ℝ) * dufresneErrMoment p (r + 2) (s + 1) x) t = _
      rw [iteratedDeriv_add (contDiffAt_const.mul hc1) (contDiffAt_const.mul hc2),
        iteratedDeriv_const_mul _ hc1, iteratedDeriv_const_mul _ hc2]
    have h1' : (fun t : ℝ ↦
        (-(3 / 2 : ℝ) - (r : ℝ)) * iteratedDeriv k (dufresneErrMoment p (r + 1) s) t)
        =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ) - (r : ℝ) - ((k + 1 : ℕ) : ℝ)) :=
      ((ih (r + 1) s).const_mul_left (-(3 / 2 : ℝ) - (r : ℝ))).trans
        (isBigO_rpow_of_le (by push_cast; linarith))
    have h2 : (fun t : ℝ ↦ (1 / 2 : ℝ) * iteratedDeriv k (dufresneErrMoment p (r + 2) (s + 1)) t)
        =O[atTop] fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ) - (r : ℝ) - ((k + 1 : ℕ) : ℝ)) :=
      ((ih (r + 2) (s + 1)).const_mul_left (1 / 2 : ℝ)).trans
        (isBigO_rpow_of_le (by push_cast; linarith))
    exact (h1'.add h2).congr' hev.symm EventuallyEq.rfl

private lemma iteratedDeriv_rpow_neg_half_isBigO (k : ℕ) :
    (fun t : ℝ ↦ iteratedDeriv k (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) t)
      =O[atTop] fun t : ℝ ↦ t ^ (-1 / 2 - (k : ℝ)) := by
  have hgen : ∀ (m : ℕ) (α : ℝ),
      ∃ c : ℝ, ∀ {t : ℝ}, 0 < t →
        iteratedDeriv m (fun s : ℝ ↦ s ^ α) t = c * t ^ (α - (m : ℝ)) := by
    intro m
    induction m with
    | zero => intro α; exact ⟨1, fun _ ↦ by simp [iteratedDeriv_zero]⟩
    | succ m ih =>
      intro α
      obtain ⟨c, hc⟩ := ih (α - 1)
      refine ⟨α * c, fun {t} ht ↦ ?_⟩
      have hd_ev : deriv (fun s : ℝ ↦ s ^ α) =ᶠ[𝓝 t] fun s : ℝ ↦ α * s ^ (α - 1) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (Real.hasDerivAt_rpow_const (Or.inl (show 0 < s from hs).ne')).deriv
      have hc_at : ContDiffAt ℝ m (fun s : ℝ ↦ s ^ (α - 1)) t :=
        Real.contDiffAt_rpow_const (Or.inl ht.ne')
      rw [iteratedDeriv_succ', hd_ev.iteratedDeriv_eq m, iteratedDeriv_const_mul _ hc_at, hc ht]
      push_cast; rw [← mul_assoc]; congr 2; ring
  obtain ⟨c, hc⟩ := hgen k (-1 / 2)
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hc ht, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]

private lemma negMoment_unit_interval_decomp {p : ℝ} (hp1 : p ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {s : ℝ} (hs0 : 0 < s) :
    negMomentExpBrownianFunctional 0 B P p s =
      ((2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi)) * s ^ (-1 / 2 : ℝ) +
        (2 ^ p / Real.sqrt (2 * Real.pi)) * dufresneErrMoment p 0 0 s := by
  have hsNN : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs0
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs0.le
  have hmom := hB.dufresne_zero_drift_rpow_expBrownianFunctional hsNN (p := -p) (by linarith)
  rw [negMomentExpBrownianFunctional_apply]
  rw [hcoe, neg_neg] at hmom
  have hray := integrableOn_and_integral_mul_exp_neg_sq_div_two_Ioi hs0
  have hkern := hB.integrableOn_realDufresneKernel 0 hsNN (p := -p) (by linarith)
  rw [hcoe] at hkern
  have hgam_int : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * s)) * Real.Gamma p)
      (Ioi 0) volume := hray.1.mul_const (Real.Gamma p)
  have hsub_int : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * s)) *
      realDufresneKernel 0 (-p) y =
      Real.Gamma p * s + ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * s)) *
        (realDufresneKernel 0 (-p) y - Real.Gamma p) := by
    have hg : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * s)) * Real.Gamma p =
        Real.Gamma p * s := by
      rw [integral_mul_const, hray.2, mul_comm]
    have hd : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * s)) *
        (realDufresneKernel 0 (-p) y - Real.Gamma p) =
        (∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * s)) * realDufresneKernel 0 (-p) y) -
          Real.Gamma p * s := by
      rw [← hg, ← integral_sub hkern hgam_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    linarith
  rw [hmom, hsub_int, mul_add]
  have hlead_eq : (2 ^ p / Real.sqrt (2 * Real.pi * s ^ 3)) * (Real.Gamma p * s) =
      ((2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi)) * s ^ (-1 / 2 : ℝ) := by
    have h0 : (2 ^ p / Real.sqrt (2 * Real.pi * s ^ 3)) * (Real.Gamma p * s) =
        (2 ^ p * Real.Gamma p) * ((1 / Real.sqrt (2 * Real.pi * s ^ 3)) * s) := by ring
    rw [h0, inv_sqrt_two_pi_t_eq s hs0, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) s,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr hs0).ne']
  have hsqrt_t3 : Real.sqrt (2 * Real.pi * s ^ 3) =
      Real.sqrt (2 * Real.pi) * s ^ (3 / 2 : ℝ) := by
    have hpow : (s ^ (3 / 2 : ℝ)) ^ 2 = s ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hsq1 : (Real.sqrt (2 * Real.pi * s ^ 3)) ^ 2 = 2 * Real.pi * s ^ 3 :=
      Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (2 * Real.pi) * s ^ (3 / 2 : ℝ)) ^ 2 = 2 * Real.pi * s ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hpow]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsq1.trans hsq2.symm)
  have herr_eq : (2 ^ p / Real.sqrt (2 * Real.pi * s ^ 3)) *
      (∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * s)) *
        (realDufresneKernel 0 (-p) y - Real.Gamma p)) =
      (2 ^ p / Real.sqrt (2 * Real.pi)) * dufresneErrMoment p 0 0 s := by
    dsimp [dufresneErrMoment]
    simp only [Nat.cast_zero, sub_zero, pow_one]
    rw [hsqrt_t3, Real.rpow_neg hs0.le, div_eq_mul_inv, mul_inv]; ring
  rw [hlead_eq, herr_eq]

private lemma isBigO_neg_moment_unit_interval {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
      (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t))
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
  have hev : (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
      (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t)) =ᶠ[atTop]
      fun t : ℝ ↦ (2 ^ p / Real.sqrt (2 * Real.pi)) * dufresneErrMoment p 0 0 t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hdec := negMoment_unit_interval_decomp hp1 hB ht
    rw [negMomentExpBrownianFunctional_apply] at hdec
    have hlead : ((2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi)) * t ^ (-1 / 2 : ℝ) =
        (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t,
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
        (Real.sqrt_pos.mpr ht).ne']
    linarith
  refine ((dufresneErrMoment_isBigO hp0 hp1 0 0).const_mul_left
    (2 ^ p / Real.sqrt (2 * Real.pi))).congr' hev.symm ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  simp [neg_div]

private lemma iteratedDeriv_negMoment_base_isBigO {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (k : ℕ) (hk : 1 ≤ k) :
    (fun t : ℝ ↦ iteratedDeriv k (negMomentExpBrownianFunctional 0 B P p) t)
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
  let c_lead : ℝ := (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi)
  let c_err : ℝ := 2 ^ p / Real.sqrt (2 * Real.pi)
  have heq : (fun t : ℝ ↦ iteratedDeriv k (negMomentExpBrownianFunctional 0 B P p) t) =ᶠ[atTop]
      fun t : ℝ ↦
        c_lead * iteratedDeriv k (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) t +
          c_err * iteratedDeriv k (dufresneErrMoment p 0 0) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hfun_ev : negMomentExpBrownianFunctional 0 B P p =ᶠ[𝓝 t]
        fun s : ℝ ↦ c_lead * s ^ (-1 / 2 : ℝ) + c_err * dufresneErrMoment p 0 0 s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact negMoment_unit_interval_decomp hp1 hB hs
    have hc1 : ContDiffAt ℝ k (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) t :=
      Real.contDiffAt_rpow_const (Or.inl ht.ne')
    have hc2 : ContDiffAt ℝ k (dufresneErrMoment p 0 0) t :=
      (contDiffOn_dufresneErrMoment hp0 hp1 k 0 0 t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)
    rw [hfun_ev.iteratedDeriv_eq k]
    change iteratedDeriv k
      ((fun s : ℝ ↦ c_lead * s ^ (-1 / 2 : ℝ)) + fun s : ℝ ↦ c_err * dufresneErrMoment p 0 0 s)
      t = _
    rw [iteratedDeriv_add (contDiffAt_const.mul hc1) (contDiffAt_const.mul hc2),
      iteratedDeriv_const_mul _ hc1, iteratedDeriv_const_mul _ hc2]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (fun t : ℝ ↦ c_lead * iteratedDeriv k (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) t)
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) :=
    ((iteratedDeriv_rpow_neg_half_isBigO k).const_mul_left c_lead).trans
      (isBigO_rpow_of_le (by linarith))
  have h2 : (fun t : ℝ ↦ c_err * iteratedDeriv k (dufresneErrMoment p 0 0) t)
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) :=
    ((iteratedDeriv_dufresneErrMoment_isBigO hp0 hp1 k 0 0).const_mul_left c_err).trans
      (isBigO_rpow_of_le (by linarith))
  exact (h1.add h2).congr' heq.symm EventuallyEq.rfl

private lemma negMoment_nat_shift_asymptotic {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (n : ℕ) :
    ((fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-(p + (n : ℝ))) ∂P) -
      (2 ^ (p + (n : ℝ)) * Real.Gamma (p + (n : ℝ))) / Real.sqrt (2 * Real.pi * t))
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) ∧
    ∀ (k : ℕ), 1 ≤ k →
      (fun t : ℝ ↦ iteratedDeriv k (negMomentExpBrownianFunctional 0 B P (p + (n : ℝ))) t)
        =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
  induction n with
  | zero =>
    exact ⟨by simpa using isBigO_neg_moment_unit_interval hp0 hp1 hB,
      fun k hk ↦ by simpa using iteratedDeriv_negMoment_base_isBigO hp0 hp1 hB k hk⟩
  | succ n ih =>
    rcases ih with ⟨ih_asy, ih_deriv⟩
    let q : ℝ := p + (n : ℝ)
    have hq : 0 < q := by dsimp [q]; positivity
    rw [show p + ((n + 1 : ℕ) : ℝ) = q + 1 by dsimp [q]; push_cast; ring]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have hrec : (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-(q + 1)) ∂P) -
          (2 ^ (q + 1) * Real.Gamma (q + 1)) / Real.sqrt (2 * Real.pi * t)) =ᶠ[atTop]
          fun t : ℝ ↦
            2 * q * ((∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-q) ∂P) -
              (2 ^ q * Real.Gamma q) / Real.sqrt (2 * Real.pi * t)) -
              (1 / q) * iteratedDeriv 1 (negMomentExpBrownianFunctional 0 B P q) t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hB.neg_moment_recurrence_expBrownianFunctional 0 hq ht, ← iteratedDeriv_one,
          negMomentExpBrownianFunctional_def, Real.rpow_add two_pos, Real.rpow_one,
          Real.Gamma_add_one hq.ne']
        ring
      exact ((ih_asy.const_mul_left (2 * q)).sub
        ((ih_deriv 1 le_rfl).const_mul_left (1 / q))).congr' hrec.symm EventuallyEq.rfl
    · have hev : (fun t : ℝ ↦ iteratedDeriv k (negMomentExpBrownianFunctional 0 B P (q + 1)) t)
          =ᶠ[atTop] fun t : ℝ ↦
          2 * q * iteratedDeriv k (negMomentExpBrownianFunctional 0 B P q) t -
            (1 / q) * iteratedDeriv (k + 1) (negMomentExpBrownianFunctional 0 B P q) t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hfun_ev : negMomentExpBrownianFunctional 0 B P (q + 1) =ᶠ[𝓝 t] fun s : ℝ ↦
            2 * q * negMomentExpBrownianFunctional 0 B P q s -
              (1 / q) * deriv (negMomentExpBrownianFunctional 0 B P q) s := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          simpa [sub_zero] using hB.negMomentExpBrownianFunctional_add_one 0 hq hs
        have h_inf := hB.contDiffOn_negMomentExpBrownianFunctional 0 hq
        have hle_k : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
          WithTop.coe_le_coe.mpr le_top
        have hc_q : ContDiffAt ℝ k (negMomentExpBrownianFunctional 0 B P q) t :=
          (h_inf.of_le hle_k t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)
        have hc_qd : ContDiffAt ℝ k (deriv (negMomentExpBrownianFunctional 0 B P q)) t := by
          have h_inf1 : ContDiffOn ℝ (⊤ : ℕ∞)
              (deriv (negMomentExpBrownianFunctional 0 B P q)) (Ioi 0) :=
            ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp h_inf).2
          exact (h_inf1.of_le hle_k t ht).contDiffAt (isOpen_Ioi.mem_nhds ht)
        rw [hfun_ev.iteratedDeriv_eq k]
        change iteratedDeriv k
          ((fun s : ℝ ↦ 2 * q * negMomentExpBrownianFunctional 0 B P q s) -
            fun s : ℝ ↦ (1 / q) * deriv (negMomentExpBrownianFunctional 0 B P q) s) t = _
        rw [iteratedDeriv_sub (contDiffAt_const.mul hc_q) (contDiffAt_const.mul hc_qd),
          iteratedDeriv_const_mul _ hc_q, iteratedDeriv_const_mul _ hc_qd,
          ← iteratedDeriv_succ']
      exact (((ih_deriv k hk).const_mul_left (2 * q)).sub
        ((ih_deriv (k + 1) (Nat.le_add_left 1 k)).const_mul_left (1 / q))).congr'
        hev.symm EventuallyEq.rfl

private lemma negMoment_all_pos_sqrt_form
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
      (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t))
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
  let n : ℕ := Nat.ceil p - 1
  have hn_ge : 1 ≤ Nat.ceil p := Nat.ceil_pos.mpr hp
  have hcoe : ((n : ℕ) : ℝ) = (Nat.ceil p : ℝ) - 1 := by
    dsimp [n]; rw [Nat.cast_sub hn_ge, Nat.cast_one]
  let q : ℝ := p - (n : ℝ)
  have hq0 : 0 < q := by dsimp [q]; linarith [Nat.ceil_lt_add_one hp.le]
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [Nat.le_ceil p]
  rw [show p = q + (n : ℝ) by dsimp [q]; ring]
  exact (negMoment_nat_shift_asymptotic hq0 hq1 hB n).1

private lemma neg_moment_leading_term_eq (p : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.Gamma p / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - p))) * t ^ (-1 / 2 : ℝ) =
      (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t) := by
  have h2pow : (2 : ℝ) ^ (1 / 2 - p) = Real.sqrt 2 / (2 : ℝ) ^ p := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow, Real.rpow_neg zero_le_two,
      div_eq_mul_inv]
  have htpow : t ^ (-1 / 2 : ℝ) = 1 / Real.sqrt t := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, one_div]
  have hsqrt : Real.sqrt (2 * Real.pi * t) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt t := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t, Real.sqrt_mul zero_le_two Real.pi]
  rw [h2pow, htpow, hsqrt]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr ht).ne', (Real.rpow_pos_of_pos two_pos p).ne']

/-- **General negative-moment asymptotic expansion of `E[(A_t^(0))^(-p)]` for all `0 < p`**:
`E[(A_t^(0))^(-p)] - (Γ(p) / (√π * 2^(1/2 - p))) * t^(-1/2) = O(t^(-3/2))` as `t → ∞`
(Matsumoto and Yor 2005, *Probab. Surveys* 2, 312–347). -/
theorem IsBrownianReal.neg_moment_expBrownianFunctional_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
      (Real.Gamma p / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - p))) * t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t ^ (-3 / 2 : ℝ) := by
  refine (negMoment_all_pos_sqrt_form hB hp).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [neg_moment_leading_term_eq p ht]

/-- **`O(t⁻¹)` negative-moment asymptotic error bound**: for every `0 < p`,
`E[(A_t^(0))^(-p)] - (Γ(p) / (√π * 2^(1/2 - p))) * t^(-1/2) = O(t⁻¹)` as `t → ∞`. -/
theorem IsBrownianReal.neg_moment_expBrownianFunctional_isBigO_inv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
      (Real.Gamma p / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - p))) * t ^ (-1 / 2 : ℝ))
      =O[atTop] fun t : ℝ ↦ t⁻¹ := by
  refine (hB.neg_moment_expBrownianFunctional_asymptotic hp).trans
    ((isBigO_rpow_of_le (by norm_num : (-3 / 2 : ℝ) ≤ -1)).congr' EventuallyEq.rfl ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [Real.rpow_neg_one]

/-- **Leading-order limit `lim_{t → ∞} √t * E[(A_t^(0))^(-p)] = (2^p * Γ(p)) / √(2 π)`** for
all `0 < p`. -/
theorem IsBrownianReal.tendsto_sqrt_mul_neg_moment_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦
        Real.sqrt t * ∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P)
      atTop (𝓝 ((2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi))) := by
  have hO := negMoment_all_pos_sqrt_form hB hp
  have hsqrt_O : (fun t : ℝ ↦ Real.sqrt t *
      ((∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
        (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t)))
      =O[atTop] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
    have hs : (fun t : ℝ ↦ Real.sqrt t) =O[atTop] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.norm_of_nonneg (Real.rpow_nonneg ht _),
        Real.sqrt_eq_rpow, one_mul]
    refine (hs.mul hO).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; norm_num
  have ht0 : Tendsto (fun t : ℝ ↦ t ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)
  have hdiff0 := hsqrt_O.trans_tendsto ht0
  have hconst_ev : (fun t : ℝ ↦ Real.sqrt t *
      ∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) =ᶠ[atTop]
      fun t : ℝ ↦ (Real.sqrt t *
        ((∫ ω, (expBrownianFunctional 0 B t.toNNReal ω) ^ (-p) ∂P) -
          (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi * t))) +
        (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t]
    field_simp [(Real.sqrt_pos.mpr ht).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    ring
  have hlim := hdiff0.add
    (tendsto_const_nhds (x := (2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi)))
  rw [zero_add] at hlim
  exact hlim.congr' hconst_ev.symm

/-- **Concrete Wiener-space non-vacuity witness** on `gluedWienerProcess` under
`stdWienerInfinitePi`, witnessing Bougerol's inverse-square-root moment at `t = 1`, the `coth`
integral representation, the three-term asymptotic bound for `E[(A_t^(0))⁻¹]`, and the
`√t`-rescaled negative-moment limit for all `0 < p`. -/
theorem wienerSpace_inv_sqrt_and_asymptotic_witness :
    (∫ ω, (expBrownianFunctional 0 gluedWienerProcess 1 ω) ^ (-1 / 2 : ℝ)
        ∂stdWienerInfinitePi = 1) ∧
      (∀ {t : ℝ≥0}, 0 < t →
        ∫ ω, (expBrownianFunctional 0 gluedWienerProcess t ω)⁻¹ ∂stdWienerInfinitePi =
          ∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * (t : ℝ) / 2) *
            Real.coth (Real.pi / 2 * k)) ∧
      (∀ {t : ℝ≥0}, 0 < t →
        |(∫ ω, (expBrownianFunctional 0 gluedWienerProcess t ω)⁻¹ ∂stdWienerInfinitePi) -
          (Real.sqrt (2 / (Real.pi * (t : ℝ))) +
            (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * (t : ℝ) ^ (-3 / 2 : ℝ) -
            (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * (t : ℝ) ^ (-5 / 2 : ℝ))| ≤
          (Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-7 / 2 : ℝ)) ∧
      (∀ {p : ℝ}, 0 < p →
        Tendsto (fun t : ℝ ↦
            Real.sqrt t *
              ∫ ω, (expBrownianFunctional 0 gluedWienerProcess t.toNNReal ω) ^ (-p)
                ∂stdWienerInfinitePi)
          atTop (𝓝 ((2 ^ p * Real.Gamma p) / Real.sqrt (2 * Real.pi)))) :=
  ⟨by simpa using isBrownianReal_gluedWienerProcess.integral_inv_sqrt_expBrownianFunctional
        zero_lt_one,
    fun ht ↦ isBrownianReal_gluedWienerProcess.integral_inv_expBrownianFunctional_eq_coth_integral
      ht,
    fun ht ↦ isBrownianReal_gluedWienerProcess.inv_expBrownianFunctional_three_term_asymptotic ht,
    fun hp ↦ isBrownianReal_gluedWienerProcess.tendsto_sqrt_mul_neg_moment_expBrownianFunctional
      hp⟩

end GeneralNegativeMomentAsymptotics

end ProbabilityTheory
