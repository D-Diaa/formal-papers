module

public import PaperLib.NumberTheory.Frobenian.ModelAlgebra
public import PaperLib.NumberTheory.Frobenian.ModelHolomorphic
public import PaperLib.NumberTheory.SelbergDelange.HankelContour
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Cesàro–Perron Summation and Hankel Keyhole Contour Deformation

This module develops the Cesàro–Perron integral representation and Hankel keyhole contour
deformation for the Brauer–Hecke complex-power model Dirichlet series
`L(s, NumberTheory.rayClassModelArith L)` and more generally any Dirichlet series factoring as
$H_0(s) (s - 1)^{-w}$ in a zero-free strip:

* **Cesàro–Perron kernel and partial fraction (`NumberTheory.cesaroKernel`,
  `NumberTheory.cesaroSum`, `NumberTheory.cesaroKernel_partialFraction`)**: defines the $K$-th
  Cesàro–Perron Mellin kernel $K!\, x^{s + K} / \prod_{j=0}^K (s + j)$ and Riesz–Cesàro sum
  $\sum_{1 \le n \le x} a(n) (x - n)^K$, and decomposes the kernel into a finite linear
  combination of shifted Perron kernels.
* **Truncated Cesàro–Perron formula (`NumberTheory.norm_cesaroPerron_sub_cesaroSum_le`)**:
  controls the truncated vertical integral on $\mathrm{Re}(s) = c > 0$ up to height $T > 0$
  against `NumberTheory.cesaroSum K a x` with explicit $O_{K}(x^{c + K} / (\pi T^K))$ error.
* **Hankel keyhole contour deformation (`NumberTheory.hankel_contour_deformation`,
  `NumberTheory.exists_norm_hankelSingularityIntegral_sub_of_le`)**: deforms the truncated
  Cesàro–Perron vertical integral onto `Complex.hankelSingularityIntegral` via an explicit
  8-piece piecewise-$C^1$ keyhole loop in a star-convex slit domain, and compares the cut
  integral across loop radii $\delta \le \rho_0$.

## Main declarations

- `NumberTheory.cesaroKernel`
- `NumberTheory.cesaroKernel_def`
- `NumberTheory.cesaroSum`
- `NumberTheory.cesaroSum_def`
- `NumberTheory.cesaroKernel_partialFraction`
- `NumberTheory.norm_cesaroPerron_sub_cesaroSum_le`
- `NumberTheory.hankel_contour_deformation`
- `NumberTheory.exists_norm_hankelSingularityIntegral_sub_of_le`
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open TauCeti
open scoped BigOperators ENNReal Interval Real

namespace NumberTheory

/-! ### Cesàro–Perron Kernel, Sum, and Partial-Fraction Decomposition -/

/-- The $K$-th Cesàro–Perron Mellin kernel $K!\, x^{s + K} / \prod_{j=0}^K (s + j)$. -/
def cesaroKernel (K : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  (K.factorial : ℂ) * (x : ℂ) ^ (s + (K : ℂ)) / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))

/-- Definitional formula for `NumberTheory.cesaroKernel`. -/
theorem cesaroKernel_def (K : ℕ) (x : ℝ) (s : ℂ) :
    cesaroKernel K x s =
      (K.factorial : ℂ) * (x : ℂ) ^ (s + (K : ℂ)) /
        ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ)) := by
  rfl

/-- The $K$-th Riesz–Cesàro sum $\sum_{1 \le n \le x} a(n) (x - n)^K$. -/
def cesaroSum (K : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) ^ K

/-- Definitional formula for `NumberTheory.cesaroSum`. -/
theorem cesaroSum_def (K : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    cesaroSum K a x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) ^ K := by
  rfl

private lemma choose_mul_sub_eq (K j : ℕ) (hj : j ≤ K) :
    ((K + 1 : ℂ) - (j : ℂ)) * ((K + 1).choose j : ℂ) = (K + 1 : ℂ) * (K.choose j : ℂ) := by
  have h := congrArg (Nat.cast (R := ℂ)) (by linarith [Nat.choose_mul_succ_eq K j] :
    (K + 1 - j) * (K + 1).choose j = (K + 1) * K.choose j)
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h

private lemma sum_neg_one_pow_mul_choose_range (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ j * ((K + 1).choose j : ℂ) =
      -((-1 : ℂ) ^ (K + 1)) := by
  have hbin := add_pow (-1 : ℂ) 1 (K + 1)
  rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero K), Finset.sum_range_succ] at hbin
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin; linear_combination -hbin

/-- Partial-fraction decomposition of `K! / ∏_{j=0}^K (s + j)`. -/
theorem cesaroKernel_partialFraction (K : ℕ) {s : ℂ} (hs : ∀ j ≤ K, s + (j : ℂ) ≠ 0) :
    (K.factorial : ℂ) / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ)) =
      ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ j * (K.choose j : ℂ) / (s + (j : ℂ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsK : ∀ j ≤ K, s + (j : ℂ) ≠ 0 := fun j hj ↦ hs j (hj.trans K.le_succ)
    have hsn' : s + (K + 1 : ℂ) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using hs (K + 1) le_rfl
    have hprod_ne : ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hsK j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hsplit : ((K + 1).factorial : ℂ) / ∏ j ∈ Finset.range (K + 2), (s + (j : ℂ)) =
        ((K + 1 : ℂ) / (s + (K + 1 : ℂ))) *
          ((K.factorial : ℂ) / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))) := by
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hsn', hprod_ne]
    rw [hsplit, ih hsK, Finset.mul_sum]
    have hterm : ∑ j ∈ Finset.range (K + 1), ((K + 1 : ℂ) / (s + (K + 1 : ℂ))) *
            ((-1 : ℂ) ^ j * (K.choose j : ℂ) / (s + (j : ℂ))) =
        ∑ j ∈ Finset.range (K + 1), ((-1 : ℂ) ^ j * ((K + 1).choose j : ℂ) / (s + (j : ℂ)) -
            (-1 : ℂ) ^ j * ((K + 1).choose j : ℂ) / (s + (K + 1 : ℂ))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsj : s + (j : ℂ) ≠ 0 := hsK j hjK
      calc ((K + 1 : ℂ) / (s + (K + 1 : ℂ))) *
            ((-1 : ℂ) ^ j * (K.choose j : ℂ) / (s + (j : ℂ)))
          = (-1 : ℂ) ^ j * ((K + 1 : ℂ) * (K.choose j : ℂ)) /
              ((s + (j : ℂ)) * (s + (K + 1 : ℂ))) := by field_simp [hsj, hsn']
        _ = (-1 : ℂ) ^ j * (((K + 1 : ℂ) - (j : ℂ)) * ((K + 1).choose j : ℂ)) /
              ((s + (j : ℂ)) * (s + (K + 1 : ℂ))) := by rw [choose_mul_sub_eq K j hjK]
        _ = (-1 : ℂ) ^ j * ((K + 1).choose j : ℂ) / (s + (j : ℂ)) -
              (-1 : ℂ) ^ j * ((K + 1).choose j : ℂ) / (s + (K + 1 : ℂ)) := by
            field_simp [hsj, hsn']; ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, sum_neg_one_pow_mul_choose_range,
      Finset.sum_range_succ (fun j ↦ (-1 : ℂ) ^ j * ((K + 1).choose j : ℂ) / (s + (j : ℂ)))
        (K + 1)]; simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_add]; ring

/-! ### Truncated Cesàro–Perron Formula -/

private lemma add_nat_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (j : ℕ) : s + (j : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma cesaroKernel_eq_sum_perronIntegrand {K : ℕ} {y c : ℝ} (hy : 0 < y) (hc : 0 < c)
    (t : ℝ) :
    cesaroKernel K y ((c : ℂ) + t * I) =
      (y : ℂ) ^ K * ∑ j ∈ Finset.range (K + 1),
        (-1 : ℂ) ^ j * (K.choose j : ℂ) * ((y : ℂ) ^ j)⁻¹ *
          TauCeti.perronIntegrand y (c + j) t := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [cesaroKernel_def, mul_comm (K.factorial : ℂ), mul_div_assoc, cesaroKernel_partialFraction K
      (fun j _ ↦ add_nat_ne_zero_of_re_pos (by simp [hc]) j), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (y : ℂ) ^ (((c : ℂ) + t * I) + (K : ℂ)) =
      (y : ℂ) ^ K * ((y : ℂ) ^ j)⁻¹ * (y : ℂ) ^ (((c + j : ℝ) : ℂ) + t * I) := by
    rw [← Complex.cpow_natCast (y : ℂ) K, ← Complex.cpow_natCast (y : ℂ) j,
      ← Complex.cpow_neg (y : ℂ) j, ← Complex.cpow_add _ _ hy0, ← Complex.cpow_add _ _ hy0]
    congr 1; push_cast; ring
  rw [TauCeti.perronIntegrand_def, hpow]; push_cast; ring

private lemma continuous_cesaroKernel_line (K : ℕ) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Continuous fun t : ℝ ↦ cesaroKernel K y ((c : ℂ) + t * I) := by
  have hline : Continuous fun t : ℝ ↦ (c : ℂ) + t * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine (continuous_const.mul ((hline.add continuous_const).const_cpow
    (Or.inl (ofReal_ne_zero.mpr hy.ne')))).div
    (continuous_finsetProd _ fun j _ ↦ hline.add continuous_const) fun t h ↦ ?_
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h
  exact add_nat_ne_zero_of_re_pos (by simp [hc]) j hj

private lemma tendsto_truncatedCesaroKernel {K : ℕ} (hK : 1 ≤ K) {y c : ℝ} (hy : 0 < y)
    (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, cesaroKernel K y ((c : ℂ) + t * I)) atTop
      (𝓝 (if 1 ≤ y then ((y - 1 : ℝ) : ℂ) ^ K else 0)) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h_eq : ∀ T : ℝ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, cesaroKernel K y ((c : ℂ) + t * I) =
      (y : ℂ) ^ K * ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ j * (K.choose j : ℂ) *
        ((y : ℂ) ^ j)⁻¹ * TauCeti.truncatedPerronKernel y (c + j) T := fun T ↦ by
    simp_rw [cesaroKernel_eq_sum_perronIntegrand hy hc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun j _ ↦
      (TauCeti.intervalIntegrable_perronIntegrand hy.ne' (by positivity) (-T) T).const_mul _]
    simp_rw [intervalIntegral.integral_const_mul, TauCeti.truncatedPerronKernel_def,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbinom : (y : ℂ) ^ K * ∑ j ∈ Finset.range (K + 1),
      (-1 : ℂ) ^ j * (K.choose j : ℂ) * ((y : ℂ) ^ j)⁻¹ * TauCeti.perronStep y =
      if 1 ≤ y then ((y - 1 : ℝ) : ℂ) ^ K else 0 := by
    have hsum : ∑ j ∈ Finset.range (K + 1),
        (-1 : ℂ) ^ j * (K.choose j : ℂ) * ((y : ℂ) ^ j)⁻¹ = (1 - (y : ℂ)⁻¹) ^ K := by
      rw [sub_eq_neg_add, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← inv_pow, mul_right_comm ((-1 : ℂ) ^ j), ← mul_pow]; simp
    rw [← Finset.sum_mul, hsum, ← mul_assoc, ← mul_pow, mul_sub, mul_one, mul_inv_cancel₀ hy0]
    rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · rw [TauCeti.perronStep_of_lt_one hy1, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy1)]
    · rw [TauCeti.perronStep_one, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      simp [sub_self, zero_pow (by omega : K ≠ 0)]
    · rw [TauCeti.perronStep_of_one_lt hy1, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd hy1.le h]; push_cast; rfl
  simp_rw [h_eq, ← hbinom]; exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦
    tendsto_const_nhds.mul (TauCeti.tendsto_truncatedPerronKernel hy (by positivity)))

private lemma pow_le_norm_prod_add_nat (K : ℕ) {s : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hle : ∀ j : ℕ, a ≤ ‖s + (j : ℂ)‖) :
    a ^ (K + 1) ≤ ‖∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))‖ := by
  rw [Complex.norm_prod]
  exact ((Finset.prod_const a).trans (by rw [Finset.card_range])).symm.trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ ha) fun j _ ↦ hle j)

private lemma norm_cesaroKernel_line_le_abs (K : ℕ) {y c t : ℝ} (hy : 0 < y) (ht : t ≠ 0) :
    ‖cesaroKernel K y ((c : ℂ) + t * I)‖ ≤
      (K.factorial : ℝ) * y ^ (c + K) / |t| ^ (K + 1) := by
  rw [cesaroKernel_def, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simpa using div_le_div_of_nonneg_left (by positivity) (pow_pos (abs_pos.mpr ht) (K + 1))
    (pow_le_norm_prod_add_nat K (abs_nonneg t) fun j ↦ by
      simpa using Complex.abs_im_le_norm (((c : ℂ) + t * I) + (j : ℂ)))

private lemma norm_cesaroKernel_line_le_const (K : ℕ) {y c : ℝ} (hy : 0 < y) (hc : 0 < c)
    (t : ℝ) :
    ‖cesaroKernel K y ((c : ℂ) + t * I)‖ ≤ (K.factorial : ℝ) * y ^ (c + K) / c ^ (K + 1) := by
  rw [cesaroKernel_def, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simpa using div_le_div_of_nonneg_left (by positivity) (pow_pos hc (K + 1))
    (pow_le_norm_prod_add_nat K hc.le fun j ↦
      (by simp : c ≤ (((c : ℂ) + t * I) + (j : ℂ)).re).trans (Complex.re_le_norm _))

private lemma integral_inv_pow_succ_Icc {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∫ t in a..b, (t ^ (K + 1))⁻¹ ≤ ((K : ℝ) * a ^ K)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -(((m + 1 : ℕ) : ℝ) * u ^ (m + 1))⁻¹) ((t ^ (m + 2))⁻¹) t := by
    intro t ht; rw [uIcc_of_le hab] at ht; have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    refine (((hasDerivAt_pow (m + 1) t).const_mul ((m + 1 : ℕ) : ℝ)).inv
      (mul_ne_zero hm0 (pow_ne_zero (m + 1) ht0))).neg.congr_deriv ?_
    simp only [Nat.add_sub_cancel]; field_simp [hm0, ht0]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (m + 2))⁻¹) (Set.uIcc a b) :=
    uIcc_of_le hab ▸ (continuousOn_pow (m + 2)).inv₀ fun t ht ↦
      pow_ne_zero (m + 2) (ha.trans_le ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hb0 : 0 < b := ha.trans_le hab; simp only [Nat.succ_eq_add_one]
  linarith [inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (m + 1)) (pow_nonneg hb0.le (m + 1)))]

private lemma norm_truncatedCesaroKernel_sub_step_le {K : ℕ} (hK : 1 ≤ K) {y c T : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, cesaroKernel K y ((c : ℂ) + t * I)) -
        (if 1 ≤ y then ((y - 1 : ℝ) : ℂ) ^ K else 0)‖ ≤
      ((K - 1).factorial : ℝ) * y ^ (c + K) / (Real.pi * T ^ K) := by
  let f : ℝ → ℂ := fun t ↦ cesaroKernel K y ((c : ℂ) + t * I)
  have hf_cont : Continuous f := continuous_cesaroKernel_line K hy hc
  have htail : ∀ T' : ℝ, T ≤ T' →
      ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T'..T', f t) -
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, f t)‖ ≤
        ((K - 1).factorial : ℝ) * y ^ (c + K) / (Real.pi * T ^ K) := fun T' hTT' ↦ by
    have hsplit : (∫ t in -T'..T', f t) - (∫ t in -T..T, f t) =
        (∫ t in -T'..-T, f t) + ∫ t in T..T', f t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-T') T)
          (hf_cont.intervalIntegrable T T'),
        ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-T') (-T))
          (hf_cont.intervalIntegrable (-T) T)]; ring
    let B : ℝ := (K.factorial : ℝ) * y ^ (c + K)
    have hside : ∀ g : ℝ → ℂ, (∀ t ∈ Set.Ioc T T', ‖g t‖ ≤ B * (t ^ (K + 1))⁻¹) →
        ‖∫ t in T..T', g t‖ ≤ B * ((K : ℝ) * T ^ K)⁻¹ := fun g hbd ↦ by
      have hint : IntervalIntegrable (fun t : ℝ ↦ B * (t ^ (K + 1))⁻¹) volume T T' :=
        (continuousOn_const.mul ((continuousOn_pow (K + 1)).inv₀ fun t ht ↦ pow_ne_zero (K + 1)
          (hT.trans_le (uIcc_of_le hTT' ▸ ht).1).ne')).intervalIntegrable
      exact (intervalIntegral.norm_integral_le_of_norm_le hTT' (Eventually.of_forall hbd)
        hint).trans ((intervalIntegral.integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (integral_inv_pow_succ_Icc hK hT hTT') (by positivity)))
    have hpos_int := hside f fun t ht ↦ by
      have ht0 : 0 < t := hT.trans ht.1
      simpa [div_eq_mul_inv, abs_of_pos ht0] using norm_cesaroKernel_line_le_abs K hy ht0.ne'
    have hneg_int : ‖∫ t in -T'..-T, f t‖ ≤ B * ((K : ℝ) * T ^ K)⁻¹ := by
      rw [← intervalIntegral.integral_comp_neg f]; refine hside (fun t ↦ f (-t)) fun t ht ↦ ?_
      have ht0 : 0 < t := hT.trans ht.1; dsimp only [f]
      simpa [div_eq_mul_inv, abs_neg, abs_of_pos ht0] using
        norm_cesaroKernel_line_le_abs K hy (neg_ne_zero.mpr ht0.ne')
    have hfac : (K.factorial : ℝ) = (K : ℝ) * ((K - 1).factorial : ℝ) := by
      cases K with | zero => omega | succ m => simp [Nat.factorial_succ]
    rw [← mul_sub, hsplit, norm_mul, norm_inv,
      Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add hneg_int hpos_int)) (by positivity)).trans_eq ?_
    dsimp only [B]; rw [hfac]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [Real.pi_ne_zero, hK0, pow_ne_zero K hT.ne']; ring
  refine (norm_sub_rev _ _).trans_le (le_of_tendsto
    ((tendsto_truncatedCesaroKernel hK hy hc).sub_const
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, f t)).norm ?_)
  filter_upwards [eventually_ge_atTop T] with T' hT'; exact htail T' hT'

/-- **Truncated Cesàro–Perron formula**: for $K \ge 1$, $x > 0$, $c > 0$, $T > 0$, and an
$L$-series converging absolutely on $\mathrm{Re}(s) = c$, the truncated vertical integral against
`cesaroKernel K x` approximates `cesaroSum K a x` within
$((K - 1)! \, x^{c + K} / (\pi T^K)) \sum_{n=0}^\infty \|a(n) n^{-c}\|$. -/
theorem norm_cesaroPerron_sub_cesaroSum_le {K : ℕ} (hK : 1 ≤ K) {a : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (ha : LSeriesSummable a (c : ℂ)) :
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T, LSeries a ((c : ℂ) + t * I) * cesaroKernel K x ((c : ℂ) + t * I)) -
        cesaroSum K a x‖ ≤
      ((K - 1).factorial : ℝ) * x ^ (c + K) / (Real.pi * T ^ K) *
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ := by
  let F_n : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term a ((c : ℂ) + t * I) n * cesaroKernel K x ((c : ℂ) + t * I)
  let I_n : ℕ → ℂ := fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, F_n n t
  have hle : -T ≤ T := by linarith
  have hker_cont : Continuous fun t : ℝ ↦ cesaroKernel K x ((c : ℂ) + t * I) :=
    continuous_cesaroKernel_line K hx hc
  have hterm_cont : ∀ n : ℕ, Continuous fun t : ℝ ↦ LSeries.term a ((c : ℂ) + t * I) n :=
    fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero]; exact continuous_const
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn; simp only [LSeries.term_of_ne_zero hn]
        exact continuous_const.div ((continuous_const.add (Complex.continuous_ofReal.mul
          continuous_const)).const_cpow (Or.inl hn0))
          fun t h ↦ hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have htsum_bd : ∑' n : ℕ, ∫⁻ t in Set.Ioc (-T) T, ‖F_n n t‖ₑ ≠ ∞ := by
    let B : ℝ := (K.factorial : ℝ) * x ^ (c + K) / c ^ (K + 1)
    have hstep : ∀ n : ℕ, ∫⁻ t in Set.Ioc (-T) T, ‖F_n n t‖ₑ ≤
        ENNReal.ofReal (‖LSeries.term a (c : ℂ) n‖ * B) * ENNReal.ofReal (2 * T) := fun n ↦
      (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (‖LSeries.term a (c : ℂ) n‖ * B)) fun t ↦
        (ofReal_norm (F_n n t)).symm ▸ ENNReal.ofReal_le_ofReal (by
          dsimp only [F_n]; rw [norm_mul]
          exact mul_le_mul (LSeries.norm_term_le_of_re_le_re a (by simp) n)
            (norm_cesaroKernel_line_le_const K hx hc t) (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by rw [setLIntegral_const, Real.volume_Ioc, show T - -T = 2 * T by ring])
    refine ne_of_lt ((tsum_le_tsum hstep).trans_lt ?_)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (ha.norm.mul_right B)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hinterchange : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, LSeries a ((c : ℂ) + t * I) * cesaroKernel K x ((c : ℂ) + t * I) =
      ∑' n : ℕ, I_n n := by
    have h_int := MeasureTheory.integral_tsum (f := F_n)
      (fun n ↦ ((hterm_cont n).mul hker_cont).aestronglyMeasurable) htsum_bd
    rw [intervalIntegral.integral_of_le hle, integral_congr_ae (Filter.Eventually.of_forall
      fun t ↦ by rw [LSeries, ← tsum_mul_right]), h_int, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [I_n]; rw [intervalIntegral.integral_of_le hle]
  let tgt : ℕ → ℂ := fun n ↦ if n = 0 then 0 else
    a n * (n : ℂ) ^ K * (if 1 ≤ x / n then (((x / n - 1 : ℝ) : ℂ) ^ K) else 0)
  let errBound : ℝ := ((K - 1).factorial : ℝ) * x ^ (c + K) / (Real.pi * T ^ K)
  have hterm_bd : ∀ n : ℕ, ‖I_n n - tgt n‖ ≤ errBound * ‖LSeries.term a (c : ℂ) n‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [I_n, F_n, tgt]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hterm_eq : ∀ t : ℝ, F_n n t =
          a n * (n : ℂ) ^ K * cesaroKernel K (x / n) ((c : ℂ) + t * I) := fun t ↦ by
        dsimp only [F_n]
        rw [LSeries.term_of_ne_zero hn, cesaroKernel_def, cesaroKernel_def, Complex.ofReal_div,
          Complex.div_cpow_ofReal_nonneg hx.le hn_pos.le, Complex.ofReal_natCast,
          Complex.cpow_add (x := (n : ℂ)) ((c : ℂ) + t * I) (K : ℂ) hn0, Complex.cpow_natCast]
        field_simp [pow_ne_zero K hn0, (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))]
      simp only [I_n, tgt, hn, ↓reduceIte]; simp_rw [hterm_eq]
      rw [intervalIntegral.integral_const_mul, mul_left_comm _ (a n * (n : ℂ) ^ K), ← mul_sub,
        norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hrpow_eq : (n : ℝ) ^ K * (x / n) ^ (c + K) = x ^ (c + K) / (n : ℝ) ^ c := by
        rw [Real.div_rpow hx.le hn_pos.le, Real.rpow_add hn_pos, Real.rpow_natCast]
        field_simp [pow_ne_zero K hn_pos.ne']
      have hnorm_term : ‖LSeries.term a (c : ℂ) n‖ = ‖a n‖ / (n : ℝ) ^ c := by
        rw [LSeries.norm_term_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hn, Complex.ofReal_re]
      refine (mul_le_mul_of_nonneg_left (norm_truncatedCesaroKernel_sub_step_le hK
        (div_pos hx hn_pos) hc hT) (by positivity)).trans_eq ?_
      rw [hnorm_term]; dsimp only [errBound]
      linear_combination ((K - 1).factorial : ℝ) * (Real.pi * T ^ K)⁻¹ * ‖a n‖ * hrpow_eq
  have hzero : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊, tgt n = 0 := fun n hn ↦ by
    simp only [Finset.mem_Icc, not_and, not_le] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [tgt]
    · have hdiv : ¬(1 ≤ x / n) := not_le.mpr ((div_lt_one (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero hn0))).mpr (Nat.lt_of_floor_lt (hn (Nat.pos_of_ne_zero hn0))))
      simp [tgt, hn0, hdiv]
  have hsum_tgt : ∑' n : ℕ, tgt n = cesaroSum K a x := by
    rw [tsum_eq_sum hzero, cesaroSum_def]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_Icc] at hn; have hn0 : n ≠ 0 := by omega
    have hxn : 1 ≤ x / n :=
      (one_le_div (Nat.cast_pos.mpr hn.1)).mpr ((Nat.le_floor_iff hx.le).mp hn.2)
    simp only [tgt, hn0, ↓reduceIte, hxn]; rw [mul_assoc, ← mul_pow]
    congr 2; push_cast; field_simp [Nat.cast_ne_zero.mpr hn0]
  have hs_err : Summable fun n : ℕ ↦ errBound * ‖LSeries.term a (c : ℂ) n‖ :=
    ha.norm.mul_left errBound
  have hs_diff : Summable fun n : ℕ ↦ ‖I_n n - tgt n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hs_err
  have hs_tgt : Summable tgt := summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) hzero
  have hs_int : Summable I_n := (hs_diff.of_norm.add hs_tgt).congr fun n ↦ sub_add_cancel _ _
  rw [hinterchange, ← hsum_tgt, ← hs_int.tsum_sub hs_tgt]
  exact (norm_tsum_le_tsum_norm hs_diff).trans ((hs_diff.tsum_le_tsum hterm_bd hs_err).trans_eq
    tsum_mul_left)

/-! ### Hankel Keyhole Contour Deformation and Truncated-Ray Comparison -/

private def hankelStrip (η T : ℝ) : Set ℂ :=
  {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}

private def keyholeIntegrand (H_K : ℂ → ℂ) (w : ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  H_K s * (s - 1) ^ (-w) * (x : ℂ) ^ (s - 1)

private lemma isOpen_hankelStrip (η T : ℝ) : IsOpen (hankelStrip η T) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)).inter
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))

private lemma starConvex_hankelStrip {η : ℝ} (T : ℝ) (hη : 0 < η) :
    StarConvex ℝ (2 : ℂ) (hankelStrip η T) := fun s hs a b ha hb hab ↦ by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h2 : 1 - η < (2 : ℂ).re := by simp; linarith
    rw [show (a • (2 : ℂ) + b • s).re = a * 2 + b * s.re by simp,
      show 1 - η = a * (1 - η) + b * (1 - η) by nlinarith]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le ha)
        (mul_lt_mul_of_pos_left hs.1.1 (by linarith))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h2 ha')
        (mul_le_mul_of_nonneg_left hs.1.1.le hb)
  · rw [show (a • (2 : ℂ) + b • s).im = b * s.im by simp, abs_mul, abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt hs.1.2
  · have hsub : (a • (2 : ℂ) + b • s) - 1 = a • (1 : ℂ) + b • (s - 1) := by
      have habC : (a : ℂ) + b = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]; linear_combination habC
    change (a • (2 : ℂ) + b • s) - 1 ∈ Complex.slitPlane
    rw [hsub]; exact Complex.starConvex_one_slitPlane hs.2 ha hb hab

private lemma mem_hankelStrip_of_bounds {η δ T : ℝ} (hη : 0 < η) (hδ : δ = η / 2)
    (hT : 0 < T) {s : ℂ} (hre : 1 - δ ≤ s.re) (him : |s.im| ≤ T)
    (hslit : 1 < s.re ∨ s.im ≠ 0) : s ∈ hankelStrip η T :=
  ⟨⟨by linarith, by linarith⟩, Complex.mem_slitPlane_iff.mpr <|
    hslit.elim (fun hr ↦ Or.inl (by simpa using hr)) (fun hi ↦ Or.inr (by simpa using hi))⟩

private lemma norm_sub_one_cpow_neg_le {lo hi : ℝ} (hlo : 0 < lo) (hlo1 : lo ≤ 1) (hhi1 : 1 ≤ hi)
    {z : ℂ} (hz0 : z ≠ 0) (hz_lo : lo ≤ ‖z‖) (hz_hi : ‖z‖ ≤ hi) (w : ℂ) :
    ‖z ^ (-w)‖ ≤ Real.exp (Real.pi * |w.im|) * lo ^ (-|w.re|) * hi ^ |w.re| := by
  rw [Complex.norm_cpow_of_ne_zero hz0, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
  have hexp : Real.exp (-(Complex.arg z * -w.im)) ≤ Real.exp (Real.pi * |w.im|) := by
    refine Real.exp_le_exp.mpr ?_; rw [mul_neg, neg_neg]
    exact (le_abs_self _).trans ((abs_mul (Complex.arg z) w.im).symm ▸
      mul_le_mul (Complex.abs_arg_le_pi z) le_rfl (abs_nonneg _) Real.pi_pos.le)
  have hnorm_pos : 0 < ‖z‖ := hlo.trans_le hz_lo
  have hrpow : ‖z‖ ^ (-w.re) ≤ lo ^ (-|w.re|) * hi ^ |w.re| := by
    rcases le_total 0 w.re with hw | hw
    · rw [abs_of_nonneg hw]
      have h1 : ‖z‖ ^ (-w.re) ≤ lo ^ (-w.re) := by
        rw [Real.rpow_neg hnorm_pos.le, Real.rpow_neg hlo.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlo _) (Real.rpow_le_rpow hlo.le hz_lo hw)
      exact h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg hlo.le _)
        (Real.one_le_rpow hhi1 hw))
    · rw [abs_of_nonpos hw]
      refine (Real.rpow_le_rpow hnorm_pos.le hz_hi (neg_nonneg.mpr hw)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hhi1) _) ?_)
      rw [Real.rpow_neg hlo.le, one_le_inv₀ (Real.rpow_pos_of_pos hlo _)]
      exact Real.rpow_le_one hlo.le hlo1 (neg_nonneg.mpr hw)
  exact (mul_le_mul hrpow hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

private lemma ofReal_mul_exp_arg_eq {r θ : ℝ} (hr : 0 < r) (hθ1 : -Real.pi < θ)
    (hθ2 : θ < Real.pi) : Complex.arg ((r : ℂ) * Complex.exp (I * θ)) = θ := by
  rw [Complex.arg_real_mul _ hr, mul_comm I, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ1, by linarith⟩]

private lemma ofReal_mul_exp_mem_slitPlane {r θ : ℝ} (hr : 0 < r) (hθ1 : -Real.pi < θ)
    (hθ2 : θ < Real.pi) : (r : ℂ) * Complex.exp (I * θ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.mpr
    ⟨by rw [ofReal_mul_exp_arg_eq hr hθ1 hθ2]; exact hθ2.ne,
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)⟩

private lemma mul_cpow_neg_eq_ofReal_mul_exp {r θ : ℝ} (hr : 0 < r) (hθ1 : -Real.pi < θ)
    (hθ2 : θ < Real.pi) (w : ℂ) :
    ((r : ℂ) * Complex.exp (I * θ)) ^ (-w) * ((r : ℂ) * Complex.exp (I * θ)) =
      (r : ℂ) ^ (1 - w) * Complex.exp (I * (1 - w) * θ) := by
  let z : ℂ := (r : ℂ) * Complex.exp (I * θ)
  have hz0 : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hlog : Complex.log z = (Real.log r : ℂ) + θ * I := by
    apply Complex.ext <;>
      simp [z, Complex.log_re, Complex.log_im, ofReal_mul_exp_arg_eq hr hθ1 hθ2]
  have hr_exp : (r : ℂ) = Complex.exp (Real.log r : ℂ) := by
    rw [Complex.ofReal_log hr.le, Complex.exp_log (ofReal_ne_zero.mpr hr.ne')]
  rw [show ((r : ℂ) * Complex.exp (I * θ)) = z from rfl, Complex.cpow_def_of_ne_zero hz0, hlog,
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]
  dsimp only [z]; nth_rw 1 [hr_exp]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

private lemma tendsto_cpow_neg_of_arg {z : ℝ → ℂ} {u θ : ℝ} (hu : 0 < u)
    (hz : Tendsto z (𝓝[>] 0) (𝓝 (-(u : ℂ))))
    (harg : Tendsto (fun α ↦ Complex.arg (z α)) (𝓝[>] 0) (𝓝 θ))
    (hz_ne : ∀ α : ℝ, z α ≠ 0) (w : ℂ) :
    Tendsto (fun α ↦ (z α) ^ (-w)) (𝓝[>] 0)
      (𝓝 ((u : ℂ) ^ (-w) * Complex.exp (-(I * (θ : ℂ) * w)))) := by
  have hnorm_u : ‖-(u : ℂ)‖ = u := by rw [norm_neg, Complex.norm_of_nonneg hu.le]
  have hlog_norm : Tendsto (fun α ↦ Real.log ‖z α‖) (𝓝[>] 0) (𝓝 (Real.log u)) := by
    have h1 := (Real.continuousAt_log (by simpa [hnorm_u] using hu.ne')).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hz)
    rwa [hnorm_u] at h1
  have h_eq : ∀ α, (z α) ^ (-w) =
      Complex.exp (((Real.log ‖z α‖ : ℂ) + (Complex.arg (z α) : ℂ) * I) * (-w)) := fun α ↦ by
    rw [Complex.cpow_def_of_ne_zero (hz_ne α),
      (Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im]) :
        Complex.log (z α) = (Real.log ‖z α‖ : ℂ) + (Complex.arg (z α) : ℂ) * I)]
  have htarget : Complex.exp (((Real.log u : ℂ) + (θ : ℂ) * I) * (-w)) =
      (u : ℂ) ^ (-w) * Complex.exp (-(I * (θ : ℂ) * w)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le,
      ← Complex.exp_add]; congr 1; ring
  simp_rw [h_eq, ← htarget]; exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_norm).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg).mul tendsto_const_nhds)).mul
      tendsto_const_nhds)

private lemma exp_inv_log_facts {δ x : ℝ} (hδ : 0 < δ) (hx : Real.exp (2 / δ) ≤ x) :
    0 < x ∧ 1 ≤ x ∧ 2 / δ ≤ Real.log x ∧ 0 < Real.log x ∧
      0 < (Real.log x)⁻¹ ∧ (Real.log x)⁻¹ ≤ δ / 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog : 2 / δ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (div_pos two_pos hδ) hlog
  exact ⟨hx_pos, (Real.one_le_exp (by positivity)).trans hx, hlog, hlog_pos,
    inv_pos.mpr hlog_pos, (inv_anti₀ (div_pos two_pos hδ) hlog).trans_eq (inv_div 2 δ)⟩

private lemma tendsto_neg_ofReal_pm_mul_I_cpow {u r_x sgn : ℝ} (hu : 0 < u) (hrx : 0 < r_x)
    (hsgn : sgn = 1 ∨ sgn = -1) (w : ℂ) :
    Tendsto (fun α : ℝ ↦ (-(u : ℂ) + (sgn : ℂ) * ((r_x * Real.sin α : ℝ) : ℂ) * I) ^ (-w))
      (𝓝[>] 0) (𝓝 ((u : ℂ) ^ (-w) * Complex.exp (-(I * ((sgn * Real.pi : ℝ) : ℂ) * w)))) := by
  let z : ℝ → ℂ := fun α ↦ -(u : ℂ) + (sgn : ℂ) * ((r_x * Real.sin α : ℝ) : ℂ) * I
  have hz_tend : Tendsto z (𝓝[>] 0) (𝓝 (-(u : ℂ))) :=
    ((by dsimp only [z]; simp : z 0 = -(u : ℂ)) ▸
      (by dsimp only [z]; fun_prop : Continuous z).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
  have him : ∀ α : ℝ, (z α).im = sgn * (r_x * Real.sin α) := fun α ↦ by
    dsimp only [z]; rw [← Complex.ofReal_mul]
    simp only [add_im, neg_im, ofReal_im, neg_zero, zero_add, mul_im, ofReal_re, I_im,
      mul_one, I_re, mul_zero, add_zero]
  have hne : ∀ α : ℝ, z α ≠ 0 := fun α h ↦ by
    have hre := congrArg Complex.re h; dsimp only [z] at hre; rw [← Complex.ofReal_mul] at hre
    simp only [add_re, neg_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im,
      zero_mul, sub_self, add_zero, zero_re] at hre; linarith
  have hsin_pos : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), 0 < r_x * Real.sin α := fun α hα ↦
    mul_pos hrx (Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos])))
  rcases hsgn with rfl | rfl
  · have harg := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (z := -(u : ℂ)) (by simpa using hu) (by simp)).comp (tendsto_nhdsWithin_iff.mpr ⟨hz_tend, by
        filter_upwards [hmem] with α hα; rw [him, one_mul]; exact (hsin_pos α hα).le⟩)
    rw [one_mul]; exact tendsto_cpow_neg_of_arg hu hz_tend harg hne w
  · have harg := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -(u : ℂ)) (by simpa using hu) (by simp)).comp (tendsto_nhdsWithin_iff.mpr ⟨hz_tend, by
        filter_upwards [hmem] with α hα; rw [him, neg_one_mul]; linarith [hsin_pos α hα]⟩)
    rw [neg_one_mul]; exact tendsto_cpow_neg_of_arg hu hz_tend harg hne w

private def seg (z₀ z₁ : ℂ) (u : ℝ) : ℂ := z₀ + (u : ℂ) * (z₁ - z₀)

private lemma seg_zero (z₀ z₁ : ℂ) : seg z₀ z₁ 0 = z₀ := by simp [seg]

private lemma seg_one (z₀ z₁ : ℂ) : seg z₀ z₁ 1 = z₁ := by simp [seg]

private lemma contDiff_seg (z₀ z₁ : ℂ) : ContDiff ℝ 1 (seg z₀ z₁) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const)

private lemma hasDerivAt_seg_sub (z₀ z₁ : ℂ) (u : ℝ) :
    HasDerivAt (seg z₀ z₁) (seg z₀ z₁ 1 - seg z₀ z₁ 0) u := by
  rw [seg_one, seg_zero]
  exact (((hasDerivAt_id u).ofReal_comp.mul_const (z₁ - z₀)).const_add z₀).congr_deriv (by simp)

private lemma mem_hankelStrip_horiz {η δ T a b y : ℝ} (hη : 0 < η) (hδ : δ = η / 2)
    (hT : 0 < T) (ha : 1 - δ ≤ a) (hb : 1 - δ ≤ b) (hy : |y| ≤ T) (hy0 : 0 < y ∨ y < 0) :
    ∀ u, 0 ≤ u → u ≤ 1 →
      seg ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) u ∈ hankelStrip η T :=
  fun u hu0 hu1 ↦ by
  let s := seg ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) u
  have hre : s.re = (1 - u) * a + u * b := by simp [s, seg]; ring
  have him : s.im = y := by simp [s, seg]
  exact mem_hankelStrip_of_bounds hη hδ hT (by rw [hre]; nlinarith) (by rw [him]; exact hy)
    (Or.inr (by rw [him]; exact hy0.elim ne_of_gt ne_of_lt))

private lemma mem_hankelStrip_vert {η δ T x a b : ℝ} (hη : 0 < η) (hδ : δ = η / 2)
    (hT : 0 < T) (hx : 1 - δ ≤ x) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hslit : 1 < x ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    ∀ u, 0 ≤ u → u ≤ 1 →
      seg ((x : ℂ) + (a : ℂ) * I) ((x : ℂ) + (b : ℂ) * I) u ∈ hankelStrip η T :=
  fun u hu0 hu1 ↦ by
  let s := seg ((x : ℂ) + (a : ℂ) * I) ((x : ℂ) + (b : ℂ) * I) u
  have hre : s.re = x := by simp [s, seg]
  have him : s.im = (1 - u) * a + u * b := by simp [s, seg]; ring
  refine mem_hankelStrip_of_bounds hη hδ hT (by rw [hre]; exact hx) (by
    rw [him]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu1), abs_of_nonneg hu0]; nlinarith) ?_
  rcases hslit with hx1 | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · exact Or.inl (by rw [hre]; exact hx1)
  · exact Or.inr (ne_of_gt (by
      rw [him]; nlinarith [min_le_left a b, min_le_right a b, lt_min ha0 hb0]))
  · exact Or.inr (ne_of_lt (by
      rw [him]; nlinarith [le_max_left a b, le_max_right a b, max_lt ha0 hb0]))

private lemma integral_seg_horiz (a b y : ℝ) (G : ℂ → ℂ) :
    (∫ u in (0 : ℝ)..1, (((b : ℂ) + (y : ℂ) * I) - ((a : ℂ) + (y : ℂ) * I)) •
      G (seg ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) u)) =
      ∫ σ in a..b, G ((σ : ℂ) + (y : ℂ) * I) := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (fun σ : ℝ ↦ G ((σ : ℂ) + (y : ℂ) * I)) (b - a) a (a := 0) (b := 1)
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [show (fun u : ℝ ↦ (((b : ℂ) + (y : ℂ) * I) - ((a : ℂ) + (y : ℂ) * I)) •
        G (seg ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) u)) =
      fun u ↦ (b - a) • G (((a + (b - a) * u : ℝ) : ℂ) + (y : ℂ) * I) from funext fun u ↦ by
    rw [show ((b : ℂ) + (y : ℂ) * I) - ((a : ℂ) + (y : ℂ) * I) = ((b - a : ℝ) : ℂ) by
      push_cast; ring, smul_eq_mul, Complex.real_smul]; congr 2; simp only [seg]; push_cast; ring,
    intervalIntegral.integral_smul, h]

private lemma integral_seg_vert (x a b : ℝ) (G : ℂ → ℂ) :
    (∫ u in (0 : ℝ)..1, (((x : ℂ) + (b : ℂ) * I) - ((x : ℂ) + (a : ℂ) * I)) •
      G (seg ((x : ℂ) + (a : ℂ) * I) ((x : ℂ) + (b : ℂ) * I) u)) =
      I * ∫ t in a..b, G ((x : ℂ) + (t : ℂ) * I) := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (fun t : ℝ ↦ G ((x : ℂ) + (t : ℂ) * I)) (b - a) a (a := 0) (b := 1)
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  rw [show (fun u : ℝ ↦ (((x : ℂ) + (b : ℂ) * I) - ((x : ℂ) + (a : ℂ) * I)) •
        G (seg ((x : ℂ) + (a : ℂ) * I) ((x : ℂ) + (b : ℂ) * I) u)) =
      fun u ↦ I * ((b - a) • G ((x : ℂ) + ((a + (b - a) * u : ℝ) : ℂ) * I)) from funext fun u ↦ by
    have hs : seg ((x : ℂ) + (a : ℂ) * I) ((x : ℂ) + (b : ℂ) * I) u =
        (x : ℂ) + ((a + (b - a) * u : ℝ) : ℂ) * I := by simp only [seg]; push_cast; ring
    rw [hs, smul_eq_mul, Complex.real_smul]; push_cast; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_smul, h]

private def vec8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : ℕ → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7

private lemma integral_piece_eq (a b : ℝ) (hb : a + 1 = b) (γ p d : ℝ → ℂ) (Gp : ℂ → ℂ)
    (hagree : ∀ t ∈ Set.Ioo a b, γ t = p (t - a)) (hd : ∀ u : ℝ, HasDerivAt p (d u) u) :
    (∫ t in a..b, deriv γ t • Gp (γ t)) = ∫ u in (0 : ℝ)..1, d u • Gp (p u) := by
  subst hb; have hle : a ≤ a + 1 := by linarith
  have hderiv : ∀ t ∈ Set.Ioo a (a + 1),
      deriv γ t • Gp (γ t) = d (t - a) • Gp (p (t - a)) := fun t ht ↦ by
    have hev : γ =ᶠ[𝓝 t] fun s ↦ p (s - a) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hagree
    have hder : HasDerivAt (fun s ↦ p (s - a)) (d (t - a)) t := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hd (t - a)).scomp t ((hasDerivAt_id t).sub_const a)
    rw [hev.deriv_eq, hder.deriv, hagree t ht]
  rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hderiv,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  simpa using intervalIntegral.integral_comp_sub_right
    (fun u ↦ d u • Gp (p u)) a (a := a) (b := a + 1)

private lemma differentiableOn_keyholeIntegrand (K : ℕ) {H₀ : ℂ → ℂ} {w : ℂ} {η T x : ℝ}
    (hη : η ≤ 1 / 8) (hx : 0 < x)
    (hH₀ : DifferentiableOn ℂ H₀ {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T}) :
    let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
    DifferentiableOn ℂ (keyholeIntegrand H_K w x) (hankelStrip η T) := by
  intro H_K
  have hH_K : DifferentiableOn ℂ H_K (hankelStrip η T) :=
    (hH₀.mono inter_subset_left).div (by fun_prop) fun s hs ↦ Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ add_nat_ne_zero_of_re_pos (by linarith [hs.1.1]) j
  exact (hH_K.mul ((differentiable_id.sub_const 1).differentiableOn.cpow_const
    fun _ hs ↦ hs.2)).mul ((differentiable_id.sub_const 1).differentiableOn.const_cpow
      (Or.inl (ofReal_ne_zero.mpr hx.ne')))

private def pieceChain : ℕ → (ℕ → ℝ → ℂ) → ℝ → ℂ
  | 0, p, t => p 0 t
  | n + 1, p, t => if t ≤ (n + 1 : ℝ) then pieceChain n p t else p (n + 1) (t - (n + 1 : ℝ))

private lemma pieceChain_zero (n : ℕ) (p : ℕ → ℝ → ℂ) : pieceChain n p 0 = p 0 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ite_eq_left_iff.mpr fun h ↦ absurd (by positivity :
      (0 : ℝ) ≤ (n + 1 : ℝ)) h).trans ih

private lemma pieceChain_end (n : ℕ) (p : ℕ → ℝ → ℂ) : pieceChain n p (n + 1 : ℝ) = p n 1 := by
  cases n with
  | zero => simp [pieceChain]
  | succ n => dsimp only [pieceChain]; rw [ite_eq_right_iff.mpr fun h ↦ by
      push_cast at h; linarith]; congr 1; push_cast; ring

private lemma pieceChain_isPiecewiseC1On (n : ℕ) (p : ℕ → ℝ → ℂ)
    (hc : ∀ k ≤ n, ContDiff ℝ 1 (p k)) (hjoin : ∀ k < n, p k 1 = p (k + 1) 0) :
    TauCeti.IsPiecewiseC1On (pieceChain n p) 0 (n + 1 : ℝ) := by
  induction n with
  | zero => exact TauCeti.IsPiecewiseC1On.of_contDiffOn (hc 0 le_rfl).contDiffOn
  | succ n ih =>
    exact (ih (fun k hk ↦ hc k (hk.trans n.le_succ))
      (fun k hk ↦ hjoin k (hk.trans n.lt_succ_self))).if_le (TauCeti.IsPiecewiseC1On.of_contDiffOn
        ((hc (n + 1) le_rfl).comp (contDiff_id.sub contDiff_const)).contDiffOn)
      (by positivity) (by push_cast; linarith)
      (by rw [pieceChain_end, sub_self, hjoin n n.lt_succ_self])

private lemma pieceChain_mem (n : ℕ) (p : ℕ → ℝ → ℂ) {S : Set ℂ}
    (hm : ∀ k ≤ n, ∀ u, 0 ≤ u → u ≤ 1 → p k u ∈ S) :
    ∀ t ∈ Set.uIcc (0 : ℝ) (n + 1 : ℝ), pieceChain n p t ∈ S := by
  induction n with
  | zero =>
    intro t ht; rw [Nat.cast_zero, zero_add, uIcc_of_le zero_le_one] at ht
    exact hm 0 le_rfl t ht.1 ht.2
  | succ n ih =>
    intro t ht; rw [uIcc_of_le (a := (0 : ℝ)) (by positivity)] at ht; dsimp only [pieceChain]
    split_ifs with hle
    · have hnn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
      exact ih (fun k hk ↦ hm k (hk.trans n.le_succ)) t ((Set.uIcc_of_le hnn).symm ▸ ⟨ht.1, hle⟩)
    · have ht' : t ≤ (n : ℝ) + 1 + 1 := by simpa [Nat.cast_add, Nat.cast_one] using ht.2
      exact hm (n + 1) le_rfl _ (by linarith) (by linarith)

private lemma pieceChain_eq_Ioo (n : ℕ) (p : ℕ → ℝ → ℂ) :
    ∀ k ≤ n, ∀ t ∈ Set.Ioo (k : ℝ) (k + 1 : ℝ), pieceChain n p t = p k (t - k) := by
  induction n with
  | zero => intro k hk t _; obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [pieceChain]
  | succ n ih =>
    intro k hk t ht; dsimp only [pieceChain]
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
      have htle : t ≤ (n + 1 : ℝ) := ht.2.le.trans (by exact_mod_cast Nat.succ_le_succ hkn)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd htle h]; exact ih k hkn t ht
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h
        (not_le.mpr (by simpa [Nat.cast_add, Nat.cast_one] using ht.1))]
      simp [Nat.cast_add, Nat.cast_one]

private lemma pieceChain_integral_sum (n : ℕ) (p d : ℕ → ℝ → ℂ)
    (hd : ∀ k ≤ n, ∀ u, HasDerivAt (p k) (d k u) u) (G : ℂ → ℂ)
    (hint : IntervalIntegrable (fun t ↦
      deriv (pieceChain n p) t • G (pieceChain n p t)) volume 0 (n + 1 : ℝ)) :
    (∫ t in (0 : ℝ)..(n + 1 : ℝ), deriv (pieceChain n p) t • G (pieceChain n p t)) =
      ∑ k ∈ Finset.range (n + 1), ∫ u in (0 : ℝ)..1, d k u • G (p k u) := by
  let F : ℝ → ℂ := fun t ↦ deriv (pieceChain n p) t • G (pieceChain n p t)
  suffices h : ∀ m ≤ n, ∫ t in (0 : ℝ)..(m + 1 : ℝ), F t =
      ∑ k ∈ Finset.range (m + 1), ∫ u in (0 : ℝ)..1, d k u • G (p k u) from h n le_rfl
  intro m hm; induction m with
  | zero =>
    simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add] using
      integral_piece_eq 0 1 (zero_add 1) (pieceChain n p) (p 0) (d 0) G
        (fun t ht ↦ by simpa only [Nat.cast_zero, sub_zero] using
          pieceChain_eq_Ioo n p 0 (Nat.zero_le n) t (by simpa using ht)) (hd 0 (Nat.zero_le n))
  | succ m ih =>
    have hm' : m ≤ n := m.le_succ.trans hm
    have hsub1 : Set.uIcc (0 : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.uIcc (0 : ℝ) (n + 1 : ℝ) := by
      rw [uIcc_of_le (by positivity), uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hm')
    have hsub2 : Set.uIcc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) ⊆
        Set.uIcc (0 : ℝ) (n + 1 : ℝ) := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    have hpiece := integral_piece_eq ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) rfl
      (pieceChain n p) (p (m + 1)) (d (m + 1)) G (fun t ht ↦ pieceChain_eq_Ioo n p (m + 1) hm t
        (by simpa [Nat.cast_add, Nat.cast_one] using ht)) (hd (m + 1) hm)
    rw [Finset.sum_range_succ, ← ih hm', ← hpiece,
      show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2)).symm

private lemma cauchy_keyhole_eq (K : ℕ) {H₀ : ℂ → ℂ} {w : ℂ} {η δ T x α : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hδ_eq : δ = η / 2) (hT : 2 ≤ T)
    (hx : Real.exp (2 / δ) ≤ x) (hα : α ∈ Set.Ioo 0 (Real.pi / 4))
    (hH₀ : DifferentiableOn ℂ H₀ {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T}) :
    let r_x : ℝ := (Real.log x)⁻¹
    let c : ℝ := 1 + r_x
    let s₀ : ℝ := r_x * Real.sin α
    let c₀ : ℝ := r_x * Real.cos α
    let θ₀ : ℝ := Real.pi - α
    let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
    let G : ℂ → ℂ := keyholeIntegrand H_K w x
    let I_horiz : ℂ := (∫ σ in (1 - δ)..c, G ((σ : ℂ) - (T : ℂ) * I)) -
        ∫ σ in (1 - δ)..c, G ((σ : ℂ) + (T : ℂ) * I)
    let I_vert : ℂ := -I * ((∫ t in s₀..T, G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) +
        ∫ t in (-T)..(-s₀), G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I))
    let I_slit : ℂ :=
      ∫ v in c₀..δ, (G ((1 - (v : ℂ)) + (s₀ : ℂ) * I) - G ((1 - (v : ℂ)) - (s₀ : ℂ) * I))
    let I_arc : ℂ := -I * (r_x : ℂ) ^ (1 - w) * ∫ θ in (-θ₀)..θ₀,
        H_K (1 + (r_x : ℂ) * Complex.exp (I * θ)) *
          (x : ℂ) ^ ((r_x : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, G ((c : ℂ) + t * I) =
      -((2 * Real.pi * I : ℂ)⁻¹ * (I_horiz + I_vert + I_slit + I_arc)) := by
  intro r_x c s₀ c₀ θ₀ H_K G I_horiz I_vert I_slit I_arc
  have hδ_pos : 0 < δ := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨hx_pos, -, -, -, hrx_pos, hrx_le_half⟩ := exp_inv_log_facts hδ_pos hx
  have hrx_lt_δ : r_x < δ := hrx_le_half.trans_lt (half_lt_self hδ_pos)
  have hs₀_pos : 0 < s₀ := mul_pos hrx_pos
    (Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos])))
  have hc₀_lt_δ : c₀ < δ :=
    (mul_le_of_le_one_right hrx_pos.le (Real.cos_le_one α)).trans_lt hrx_lt_δ
  have hθ₀_lt : θ₀ < Real.pi := by dsimp only [θ₀]; linarith [hα.1]
  have hT_ge_s₀ : s₀ ≤ T := (mul_le_of_le_one_right hrx_pos.le (Real.sin_le_one α)).trans
    (hrx_lt_δ.le.trans (by linarith))
  have hG_diff : DifferentiableOn ℂ G (hankelStrip η T) :=
    differentiableOn_keyholeIntegrand K hη_le hx_pos hH₀
  let p₄ : ℝ → ℂ := fun u ↦ (1 : ℂ) + (r_x : ℂ) * Complex.exp (I * ((θ₀ - 2 * θ₀ * u : ℝ) : ℂ))
  let d₄ : ℝ → ℂ := fun u ↦
    -((2 * θ₀ : ℝ) • (I * (r_x : ℂ) * Complex.exp (I * ((θ₀ - 2 * θ₀ * u : ℝ) : ℂ))))
  let z (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * I
  let p := vec8 (seg (z c (-T)) (z c T)) (seg (z c T) (z (1 - δ) T))
    (seg (z (1 - δ) T) (z (1 - δ) s₀)) (seg (z (1 - δ) s₀) (z (1 - c₀) s₀)) p₄
    (seg (z (1 - c₀) (-s₀)) (z (1 - δ) (-s₀))) (seg (z (1 - δ) (-s₀)) (z (1 - δ) (-T)))
    (seg (z (1 - δ) (-T)) (z c (-T)))
  let d := vec8 (fun _ ↦ z c T - z c (-T)) (fun _ ↦ z (1 - δ) T - z c T)
    (fun _ ↦ z (1 - δ) s₀ - z (1 - δ) T) (fun _ ↦ z (1 - c₀) s₀ - z (1 - δ) s₀) d₄
    (fun _ ↦ z (1 - δ) (-s₀) - z (1 - c₀) (-s₀)) (fun _ ↦ z (1 - δ) (-T) - z (1 - δ) (-s₀))
    (fun _ ↦ z c (-T) - z (1 - δ) (-T))
  have hc₄ : ContDiff ℝ 1 p₄ := contDiff_const.add (contDiff_const.mul ((Complex.contDiff_exp :
    ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ |>.comp (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.of_le le_top).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id))))))
  have hd₄ : ∀ u, HasDerivAt p₄ (d₄ u) u := fun u ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ θ₀ - 2 * θ₀ * y) (-(2 * θ₀)) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * θ₀)).const_sub θ₀
    refine (((h1.ofReal_comp.const_mul I).cexp.const_mul (r_x : ℂ)).const_add
      (1 : ℂ)).congr_deriv ?_
    dsimp only [d₄]; rw [Complex.real_smul]; push_cast; ring
  have hp34 : seg (z (1 - δ) s₀) (z (1 - c₀) s₀) 1 = p₄ 0 := by
    rw [seg_one]; dsimp only [z, p₄, θ₀, c₀, s₀]; rw [mul_zero, sub_zero, mul_comm I,
      Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub]; push_cast; ring
  have hp45 : p₄ 1 = seg (z (1 - c₀) (-s₀)) (z (1 - δ) (-s₀)) 0 := by
    rw [seg_zero]; dsimp only [z, p₄, θ₀, c₀, s₀]
    rw [mul_one, show θ₀ - 2 * θ₀ = -(Real.pi - α) by dsimp only [θ₀]; ring,
      mul_comm I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub,
      Real.sin_pi_sub]; push_cast; ring
  have hmap₄ : ∀ u, 0 ≤ u → u ≤ 1 → p₄ u ∈ hankelStrip η T := fun u hu0 hu1 ↦ by
    let θ := θ₀ - 2 * θ₀ * u
    have hnorm : ‖p₄ u - 1‖ = r_x := by
      dsimp only [p₄, θ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hrx_pos.le,
        mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre := (Complex.abs_re_le_norm (p₄ u - 1)).trans_eq hnorm
    have him := (Complex.abs_im_le_norm (p₄ u - 1)).trans_eq hnorm
    rw [sub_re, one_re] at hre; rw [sub_im, one_im, sub_zero] at him
    exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp him).2]⟩, by
      simpa [p₄, θ, r_x] using ofReal_mul_exp_mem_slitPlane (θ := θ) hrx_pos
        (by dsimp only [θ, θ₀]; nlinarith [hα.1, hα.2, Real.pi_pos])
        (by dsimp only [θ, θ₀]; nlinarith [hα.1, hα.2, Real.pi_pos])⟩
  let γ := pieceChain 7 p
  have hγ₀ : TauCeti.IsPiecewiseC1On γ 0 8 := by
    rw [show (8 : ℝ) = (7 : ℕ) + 1 by norm_num]
    refine pieceChain_isPiecewiseC1On 7 p (fun k _ ↦ ?_) (fun k hk ↦ ?_)
    · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        first | exact contDiff_seg _ _ | exact hc₄
    · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
        first | exact (seg_one _ _).trans (seg_zero _ _).symm | exact hp34 | exact hp45 | omega
  have hclosed : γ 0 = γ 8 := by
    dsimp only [γ]; rw [pieceChain_zero, show (8 : ℝ) = (7 : ℕ) + 1 by norm_num, pieceChain_end]
    exact (seg_zero _ _).trans (seg_one _ _).symm
  have hT_abs : |T| ≤ T := (abs_of_pos hT0).le
  have hs₀_abs : |s₀| ≤ T := (abs_of_pos hs₀_pos).le.trans hT_ge_s₀
  have hc1 : 1 < c := by dsimp only [c]; linarith
  have hc_ge : 1 - δ ≤ c := by linarith
  have hγΩ : ∀ t ∈ Set.uIcc (0 : ℝ) 8, γ t ∈ hankelStrip η T := by
    rw [show (8 : ℝ) = (7 : ℕ) + 1 by norm_num]; refine pieceChain_mem 7 p fun k hk ↦ ?_
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact mem_hankelStrip_vert hη_pos hδ_eq hT0 hc_ge (by simpa using hT_abs) hT_abs
        (Or.inl hc1)
    · exact mem_hankelStrip_horiz hη_pos hδ_eq hT0 hc_ge le_rfl hT_abs (Or.inl hT0)
    · exact mem_hankelStrip_vert hη_pos hδ_eq hT0 le_rfl hT_abs hs₀_abs
        (Or.inr (Or.inl ⟨hT0, hs₀_pos⟩))
    · exact mem_hankelStrip_horiz hη_pos hδ_eq hT0 le_rfl (by linarith) hs₀_abs (Or.inl hs₀_pos)
    · exact hmap₄
    · exact mem_hankelStrip_horiz hη_pos hδ_eq hT0 (by linarith) le_rfl (by simpa using hs₀_abs)
        (Or.inr (neg_lt_zero.mpr hs₀_pos))
    · exact mem_hankelStrip_vert hη_pos hδ_eq hT0 le_rfl (by simpa using hs₀_abs)
        (by simpa using hT_abs) (Or.inr (Or.inr ⟨neg_lt_zero.mpr hs₀_pos, neg_lt_zero.mpr hT0⟩))
    · exact mem_hankelStrip_horiz hη_pos hδ_eq hT0 le_rfl hc_ge
        (by simpa using hT_abs) (Or.inr (neg_lt_zero.mpr hT0))
    · omega
  have h_cauchy : ∫ t in (0 : ℝ)..8, deriv γ t • G (γ t) = 0 :=
    TauCeti.Contour.cauchyTheorem_starConvex (starConvex_hankelStrip T hη_pos)
      (isOpen_hankelStrip η T) hG_diff hγ₀ hγΩ hclosed
  have h_split : (∫ t in (0 : ℝ)..8, deriv γ t • G (γ t)) =
      ∑ k ∈ Finset.range 8, ∫ u in (0 : ℝ)..1, d k u • G (p k u) := by
    have hint := hγ₀.intervalIntegrable_deriv_smul_comp_of_mapsTo hG_diff.continuousOn
      (fun t ht ↦ hγΩ t ((Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 8)).symm ▸ ht))
    rw [show (8 : ℝ) = ((7 : ℕ) : ℝ) + 1 by norm_num] at hint ⊢
    refine pieceChain_integral_sum 7 p d (fun k _ u ↦ ?_) G hint
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first
      | exact (hasDerivAt_seg_sub _ _ u).congr_deriv (by rw [seg_one, seg_zero]; rfl)
      | exact hd₄ u
  have hI₀ : (∫ u in (0 : ℝ)..1, d 0 u • G (p 0 u)) = I * ∫ t in -T..T, G ((c : ℂ) + t * I) :=
    integral_seg_vert c (-T) T G
  have hI₁ : (∫ u in (0 : ℝ)..1, d 1 u • G (p 1 u)) =
      -∫ σ in (1 - δ)..c, G ((σ : ℂ) + (T : ℂ) * I) := by
    refine (integral_seg_horiz c (1 - δ) T G).trans ?_; rw [intervalIntegral.integral_symm]
  have hI₂ : (∫ u in (0 : ℝ)..1, d 2 u • G (p 2 u)) =
      -I * ∫ t in s₀..T, G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) := by
    refine (integral_seg_vert (1 - δ) T s₀ G).trans ?_
    rw [intervalIntegral.integral_symm]; ring
  have hI₃ : (∫ u in (0 : ℝ)..1, d 3 u • G (p 3 u)) =
      ∫ v in c₀..δ, G ((1 - (v : ℂ)) + (s₀ : ℂ) * I) := by
    refine (integral_seg_horiz (1 - δ) (1 - c₀) s₀ G).trans ?_
    simpa [Complex.ofReal_sub] using (intervalIntegral.integral_comp_sub_left
      (fun σ : ℝ ↦ G ((σ : ℂ) + (s₀ : ℂ) * I)) 1 (a := c₀) (b := δ)).symm
  have hI₄ : (∫ u in (0 : ℝ)..1, d 4 u • G (p 4 u)) = I_arc := by
    have hfun : (fun u : ℝ ↦ d 4 u • G (p 4 u)) = fun u ↦ -((2 * θ₀ : ℝ) •
        (I * (r_x : ℂ) * Complex.exp (I * ((θ₀ - 2 * θ₀ * u : ℝ) : ℂ)) *
          G (1 + (r_x : ℂ) * Complex.exp (I * ((θ₀ - 2 * θ₀ * u : ℝ) : ℂ))))) := by
      ext u; change d₄ u • G (p₄ u) = _; dsimp only [d₄, p₄]
      rw [smul_eq_mul, neg_mul, Complex.real_smul, Complex.real_smul]; ring
    rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_smul]
    have hsub := intervalIntegral.smul_integral_comp_sub_mul
      (fun θ : ℝ ↦ I * (r_x : ℂ) * Complex.exp (I * (θ : ℂ)) *
        G (1 + (r_x : ℂ) * Complex.exp (I * (θ : ℂ)))) (2 * θ₀) θ₀ (a := 0) (b := 1)
    rw [mul_zero, sub_zero, mul_one, show θ₀ - 2 * θ₀ = -θ₀ by ring] at hsub
    rw [hsub, ← intervalIntegral.integral_neg]; dsimp only [I_arc]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [hα.2, Real.pi_pos] : -θ₀ ≤ θ₀)] at hθ
    dsimp only [G, keyholeIntegrand]; rw [add_sub_cancel_left]
    have hcp := mul_cpow_neg_eq_ofReal_mul_exp (θ := θ) hrx_pos (by linarith [hθ.1, hθ₀_lt])
      (by linarith [hθ.2, hθ₀_lt]) w
    linear_combination (I * H_K (1 + (r_x : ℂ) * Complex.exp (I * θ)) *
      (x : ℂ) ^ ((r_x : ℂ) * Complex.exp (I * θ))) * (-hcp)
  have hI₅ : (∫ u in (0 : ℝ)..1, d 5 u • G (p 5 u)) =
      -∫ v in c₀..δ, G ((1 - (v : ℂ)) - (s₀ : ℂ) * I) := by
    refine (integral_seg_horiz (1 - c₀) (1 - δ) (-s₀) G).trans ?_
    rw [intervalIntegral.integral_symm]; congr 1
    simpa [Complex.ofReal_sub, sub_eq_add_neg, neg_mul] using
      (intervalIntegral.integral_comp_sub_left
        (fun σ : ℝ ↦ G ((σ : ℂ) + ((-s₀ : ℝ) : ℂ) * I)) 1 (a := c₀) (b := δ)).symm
  have hI₆ : (∫ u in (0 : ℝ)..1, d 6 u • G (p 6 u)) =
      -I * ∫ t in (-T)..(-s₀), G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I) := by
    refine (integral_seg_vert (1 - δ) (-s₀) (-T) G).trans ?_
    rw [intervalIntegral.integral_symm]; ring
  have hI₇ : (∫ u in (0 : ℝ)..1, d 7 u • G (p 7 u)) =
      ∫ σ in (1 - δ)..c, G ((σ : ℂ) - (T : ℂ) * I) := by
    refine (integral_seg_horiz (1 - δ) c (-T) G).trans ?_
    simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have hslit_int : ∀ y : ℝ, |y| ≤ T → y ≠ 0 →
      IntervalIntegrable (fun v : ℝ ↦ G ((1 - (v : ℂ)) + (y : ℂ) * I)) volume c₀ δ :=
    fun y hy hy0 ↦ (hG_diff.continuousOn.comp (by fun_prop) fun v hv ↦ by
      rw [uIcc_of_le hc₀_lt_δ.le] at hv
      exact mem_hankelStrip_of_bounds hη_pos hδ_eq hT0 (by simp; linarith [hv.2])
        (by simpa using hy) (Or.inr (by simpa using hy0))).intervalIntegrable
  have hsum_zero : I * (∫ t in -T..T, G ((c : ℂ) + t * I)) +
      (I_horiz + I_vert + I_slit + I_arc) = 0 := by
    have h1 := h_cauchy; rw [h_split] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
    rw [hI₀, hI₁, hI₂, hI₃, hI₄, hI₅, hI₆, hI₇] at h1
    have hsub := intervalIntegral.integral_sub (hslit_int s₀ hs₀_abs hs₀_pos.ne')
      (by simpa [neg_mul, ← sub_eq_add_neg] using
        hslit_int (-s₀) (by simpa using hs₀_abs) (neg_ne_zero.mpr hs₀_pos.ne'))
    dsimp only [I_horiz, I_vert, I_slit] at hsub ⊢; linear_combination h1 + hsub
  have hmul := congrArg ((2 * Real.pi * I : ℂ)⁻¹ * ·) hsum_zero
  have hcoeff : (2 * Real.pi * I : ℂ)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi, I_ne_zero]
  rw [mul_zero, mul_add, ← mul_assoc, hcoeff] at hmul; exact eq_neg_of_add_eq_zero_left hmul

private lemma tendsto_keyhole_slit_arc {H : ℂ → ℂ} {w : ℂ} {δ x : ℝ}
    (hδ_pos : 0 < δ) (hx : Real.exp (2 / δ) ≤ x)
    (hH : ContinuousOn H (Metric.closedBall 1 (2 * δ))) :
    let r_x : ℝ := (Real.log x)⁻¹
    Tendsto (fun α : ℝ ↦ -((2 * Real.pi * I : ℂ)⁻¹ *
      ((∫ v in (r_x * Real.cos α)..δ,
        (keyholeIntegrand H w x ((1 - (v : ℂ)) + ((r_x * Real.sin α : ℝ) : ℂ) * I) -
          keyholeIntegrand H w x ((1 - (v : ℂ)) - ((r_x * Real.sin α : ℝ) : ℂ) * I))) +
      (-I * (r_x : ℂ) ^ (1 - w) *
        ∫ θ in (-(Real.pi - α))..(Real.pi - α),
          H (1 + (r_x : ℂ) * Complex.exp (I * θ)) *
            (x : ℂ) ^ ((r_x : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)))))
      (𝓝[>] 0) (𝓝 (Complex.hankelSingularityIntegral δ H w x)) := by
  intro r_x
  let I_slit : ℝ → ℂ := fun α ↦ ∫ v in (r_x * Real.cos α)..δ,
    (keyholeIntegrand H w x ((1 - (v : ℂ)) + ((r_x * Real.sin α : ℝ) : ℂ) * I) -
      keyholeIntegrand H w x ((1 - (v : ℂ)) - ((r_x * Real.sin α : ℝ) : ℂ) * I))
  let I_arc : ℝ → ℂ := fun α ↦ -I * (r_x : ℂ) ^ (1 - w) *
    ∫ θ in (-(Real.pi - α))..(Real.pi - α), H (1 + (r_x : ℂ) * Complex.exp (I * θ)) *
      (x : ℂ) ^ ((r_x : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)
  obtain ⟨hx_pos, hx1, -, -, hrx_pos, hrx_le_half⟩ := exp_inv_log_facts hδ_pos hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  have hrx_lt_δ : r_x < δ := hrx_le_half.trans_lt (half_lt_self hδ_pos)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIoo_mem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
  have hs₀_pos : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), 0 < r_x * Real.sin α := fun α hα ↦
    mul_pos hrx_pos (Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans (by linarith [Real.pi_pos])))
  have hc₀_pos : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), 0 < r_x * Real.cos α := fun α hα ↦
    mul_pos hrx_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hα.1], hα.2.trans (by linarith [Real.pi_pos])⟩)
  obtain ⟨B_H, hB_H⟩ := (isCompact_closedBall (1 : ℂ) (2 * δ)).bddAbove_image hH.norm
  let M_H : ℝ := B_H + 1
  have hMH_pos : 0 < M_H := (norm_nonneg _).trans_lt
    ((hB_H ⟨1, Metric.mem_closedBall_self (by positivity), rfl⟩).trans_lt (lt_add_one B_H))
  have hH_bd : ∀ s ∈ Metric.closedBall (1 : ℂ) (2 * δ), ‖H s‖ ≤ M_H := fun s hs ↦
    (hB_H ⟨s, hs, rfl⟩).trans (lt_add_one B_H).le
  let φ : ℝ → ℂ := fun θ ↦ H (1 + (r_x : ℂ) * Complex.exp (I * θ)) *
    (x : ℂ) ^ ((r_x : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)
  have hφ_cont : ContinuousOn φ (Set.Icc (-Real.pi) Real.pi) :=
    ((hH.comp (by fun_prop) fun θ _ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_of_nonneg hrx_pos.le, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith).mul (Continuous.const_cpow (by fun_prop) (Or.inl hx0)).continuousOn).mul
      (by fun_prop)
  obtain ⟨B_φ, hB_φ⟩ := isCompact_Icc.bddAbove_image hφ_cont.norm
  have harc_int_tend : Tendsto (fun α : ℝ ↦ ∫ θ in (-(Real.pi - α))..(Real.pi - α), φ θ)
      (𝓝[>] 0) (𝓝 (∫ θ in (-Real.pi)..Real.pi, φ θ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g := fun α ↦ 2 * B_φ * α)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using ((by fun_prop :
        Continuous fun α : ℝ ↦ 2 * B_φ * α).tendsto 0).mono_left nhdsWithin_le_nhds))
    filter_upwards [hIoo_mem] with α hα
    let θ₀ := Real.pi - α
    have h1 : -Real.pi ≤ -θ₀ := by dsimp only [θ₀]; linarith [hα.1]
    have h2 : -θ₀ ≤ θ₀ := by dsimp only [θ₀]; linarith [Real.pi_pos, hα.2]
    have h3 : θ₀ ≤ Real.pi := by dsimp only [θ₀]; linarith [hα.1]
    have hi : ∀ a b, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → IntervalIntegrable φ volume a b :=
      fun a b ha hab hb ↦
        (hφ_cont.mono (uIcc_of_le hab ▸ Set.Icc_subset_Icc ha hb)).intervalIntegrable
    have hsub : (∫ θ in (-θ₀)..θ₀, φ θ) - (∫ θ in (-Real.pi)..Real.pi, φ θ) =
        -((∫ θ in (-Real.pi)..(-θ₀), φ θ) + ∫ θ in θ₀..Real.pi, φ θ) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hi (-Real.pi) (-θ₀) le_rfl h1 (h2.trans h3)) (hi (-θ₀) Real.pi h1 (h2.trans h3) le_rfl)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hi (-θ₀) θ₀ h1 h2 h3) (hi θ₀ Real.pi (h1.trans h2) h3 le_rfl)
      linear_combination ha1 + ha2
    have htail : ∀ a b, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → b - a = α →
        ‖∫ θ in a..b, φ θ‖ ≤ B_φ * α := fun a b ha hab hb hlen ↦
      (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ hB_φ ⟨θ, ⟨ha.trans
        (uIoc_of_le hab ▸ hθ).1.le, (uIoc_of_le hab ▸ hθ).2.trans hb⟩, rfl⟩).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hab), hlen])
    rw [hsub, norm_neg]; exact (norm_add_le _ _).trans (by
      linarith [htail (-Real.pi) (-θ₀) le_rfl h1 (h2.trans h3) (by dsimp only [θ₀]; ring),
        htail θ₀ Real.pi (h1.trans h2) h3 le_rfl (by dsimp only [θ₀]; ring)])
  have harc_tend : Tendsto (fun α : ℝ ↦ -((2 * Real.pi * I : ℂ)⁻¹ * I_arc α)) (𝓝[>] 0)
      (𝓝 ((r_x : ℂ) ^ (1 - w) / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, φ θ)) := by
    have h_eq : ∀ α : ℝ, -((2 * Real.pi * I : ℂ)⁻¹ * I_arc α) =
        (r_x : ℂ) ^ (1 - w) / (2 * Real.pi) * ∫ θ in (-(Real.pi - α))..(Real.pi - α), φ θ :=
      fun α ↦ by dsimp only [I_arc, φ]; field_simp [hpi, I_ne_zero]
    simp_rw [h_eq]; exact tendsto_const_nhds.mul harc_int_tend
  let z_pt (α sgn v : ℝ) : ℂ := -(v : ℂ) + ((sgn * (r_x * Real.sin α) : ℝ) : ℂ) * I
  let f_slit : ℝ → ℝ → ℂ := fun α v ↦
    keyholeIntegrand H w x (1 + z_pt α 1 v) - keyholeIntegrand H w x (1 + z_pt α (-1) v)
  let B_w : ℝ := Real.exp (Real.pi * |w.im|) * (min r_x 1) ^ (-|w.re|) * (max (2 * δ) 1) ^ |w.re|
  let B_slit : ℝ := 2 * (M_H * B_w)
  have hz_ball : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ v ∈ Set.Icc (r_x * Real.cos α) δ,
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ‖z_pt α sgn v‖ ≤ 2 * δ := fun α hα v hv sgn hsgn ↦ by
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((hc₀_pos α hα).le.trans hv.1), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, hsgn_abs, one_mul, abs_of_nonneg (hs₀_pos α hα).le, Complex.norm_I, mul_one]
    linarith [hv.2, mul_le_of_le_one_right hrx_pos.le (Real.sin_le_one α)]
  have hpt : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ v ∈ Set.Icc (r_x * Real.cos α) δ,
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖keyholeIntegrand H w x (1 + z_pt α sgn v)‖ ≤ M_H * B_w := fun α hα v hv sgn hsgn ↦ by
    have hz_le : ‖z_pt α sgn v‖ ≤ 2 * δ := hz_ball α hα v hv sgn hsgn
    have hre : (z_pt α sgn v).re = -v := by simp [z_pt]
    have him : (z_pt α sgn v).im = sgn * (r_x * Real.sin α) := by
      dsimp only [z_pt]
      simp only [add_im, neg_im, ofReal_im, neg_zero, zero_add, mul_im, ofReal_re, I_im,
        mul_one, I_re, mul_zero, add_zero]
    have hnorm_ge : r_x ≤ ‖z_pt α sgn v‖ :=
      (sq_le_sq₀ (by positivity : 0 ≤ r_x) (norm_nonneg _)).mp (by
        have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hv2 : (r_x * Real.cos α) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (hc₀_pos α hα).le hv.1 2
        have hcs : (r_x * Real.cos α) ^ 2 + (r_x * Real.sin α) ^ 2 = r_x ^ 2 := by
          linear_combination r_x ^ 2 * Real.cos_sq_add_sin_sq α
        have hs2 : (sgn * (r_x * Real.sin α)) ^ 2 = (r_x * Real.sin α) ^ 2 := by
          rw [mul_pow, hsgn2, one_mul]
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, neg_sq, hs2]; linarith)
    have hpow_w : ‖(z_pt α sgn v) ^ (-w)‖ ≤ B_w := norm_sub_one_cpow_neg_le
      (lt_min hrx_pos zero_lt_one) (min_le_right _ _) (le_max_right _ _)
      (fun h ↦ by rw [h, norm_zero] at hnorm_ge; linarith) ((min_le_left _ _).trans hnorm_ge)
      (hz_le.trans (le_max_left _ _)) w
    have hpow_x : ‖(x : ℂ) ^ z_pt α sgn v‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1
        (neg_nonpos.mpr ((hc₀_pos α hα).le.trans hv.1))
    dsimp only [keyholeIntegrand]; rw [add_sub_cancel_left, norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul (hH_bd _ (by simpa [Metric.mem_closedBall, dist_eq_norm]
      using hz_le)) hpow_w (norm_nonneg _) hMH_pos.le) hpow_x (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hf_bd : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ v ∈ Set.Icc (r_x * Real.cos α) δ,
      ‖f_slit α v‖ ≤ B_slit := fun α hα v hv ↦ (norm_sub_le _ _).trans
    (by linarith [hpt α hα v hv 1 (Or.inl rfl), hpt α hα v hv (-1) (Or.inr rfl)])
  have hf_cont : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      ContinuousOn (f_slit α) (Set.Icc (r_x * Real.cos α) δ) := fun α hα ↦ by
    have hbranch : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ContinuousOn (fun v ↦ keyholeIntegrand H w x (1 + z_pt α sgn v))
          (Set.Icc (r_x * Real.cos α) δ) := fun sgn hsgn ↦
      ((hH.comp (by fun_prop) fun v hv ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball α hα v hv sgn hsgn).mul
        (ContinuousOn.cpow_const (by fun_prop) fun v _ ↦ Complex.mem_slitPlane_iff.mpr <|
          Or.inr <| by
            simp only [add_sub_cancel_left, z_pt, add_im, neg_im, ofReal_im, neg_zero, zero_add,
              mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
            rcases hsgn with rfl | rfl <;> simp [(hs₀_pos α hα).ne'])).mul
        ((Continuous.const_cpow (by fun_prop) (Or.inl hx0)).continuousOn)
    exact (hbranch 1 (Or.inl rfl)).sub (hbranch (-1) (Or.inr rfl))
  have hsmall : Tendsto (fun α : ℝ ↦ ∫ v in (r_x * Real.cos α)..r_x, f_slit α v)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun α : ℝ ↦ B_slit * (r_x - r_x * Real.cos α)) ?_
      (by simpa using ((by fun_prop : Continuous fun α : ℝ ↦
        B_slit * (r_x - r_x * Real.cos α)).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [hIoo_mem] with α hα
    have hc₀_le : r_x * Real.cos α ≤ r_x := mul_le_of_le_one_right hrx_pos.le (Real.cos_le_one α)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ hf_bd α hα v
      ⟨(uIoc_of_le hc₀_le ▸ hv).1.le, (uIoc_of_le hc₀_le ▸ hv).2.trans hrx_lt_δ.le⟩).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hc₀_le)])
  let g_lim : ℝ → ℂ := fun v ↦ H (1 - v) * (v : ℂ) ^ (-w) * (x : ℂ) ^ (-(v : ℂ)) *
    (Complex.exp (-(I * Real.pi * w)) - Complex.exp (I * Real.pi * w))
  have hslit_dct : Tendsto (fun α : ℝ ↦ ∫ v in r_x..δ, f_slit α v) (𝓝[>] 0)
      (𝓝 (∫ v in r_x..δ, g_lim v)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_slit) ?_
      ?_ intervalIntegrable_const (Eventually.of_forall fun v hv ↦ ?_)
    · filter_upwards [hIoo_mem] with α hα
      refine ((hf_cont α hα).mono (uIoc_of_le hrx_lt_δ.le ▸ fun v hv ↦
        ⟨(mul_le_of_le_one_right hrx_pos.le (Real.cos_le_one α)).trans hv.1.le,
          hv.2⟩)).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hIoo_mem] with α hα
      exact Eventually.of_forall fun v hv ↦ hf_bd α hα v
        ⟨(mul_le_of_le_one_right hrx_pos.le (Real.cos_le_one α)).trans (uIoc_of_le
          hrx_lt_δ.le ▸ hv).1.le, (uIoc_of_le hrx_lt_δ.le ▸ hv).2⟩
    · rw [uIoc_of_le hrx_lt_δ.le] at hv; have hv_pos : 0 < v := hrx_pos.trans hv.1
      have hH_at : ContinuousAt H (1 - (v : ℂ)) := hH.continuousAt (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left,
          norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos]; linarith [hv.2]))
        Metric.ball_subset_closedBall)
      have hbranch_lim : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → Tendsto
          (fun α : ℝ ↦ keyholeIntegrand H w x (1 + z_pt α sgn v)) (𝓝[>] 0)
          (𝓝 (H (1 - (v : ℂ)) * ((v : ℂ) ^ (-w) * Complex.exp
            (-(I * ((sgn * Real.pi : ℝ) : ℂ) * w))) * (x : ℂ) ^ (-(v : ℂ)))) :=
        fun sgn hsgn ↦ by
        have hs_tend : Tendsto (fun α : ℝ ↦ 1 + z_pt α sgn v) (𝓝[>] 0) (𝓝 (1 - (v : ℂ))) :=
          by simpa [z_pt, sub_eq_add_neg] using ((by dsimp only [z_pt]; fun_prop :
            Continuous fun α : ℝ ↦ (1 : ℂ) + z_pt α sgn v).tendsto 0).mono_left nhdsWithin_le_nhds
        have hw_sgn : Tendsto (fun α : ℝ ↦ (z_pt α sgn v) ^ (-w)) (𝓝[>] 0)
            (𝓝 ((v : ℂ) ^ (-w) * Complex.exp (-(I * ((sgn * Real.pi : ℝ) : ℂ) * w)))) :=
          (tendsto_neg_ofReal_pm_mul_I_cpow hv_pos hrx_pos hsgn w).congr fun α ↦
            congrArg (· ^ (-w)) (by dsimp only [z_pt, r_x]; simp only [Complex.ofReal_mul])
        have hx_sgn : Tendsto (fun α : ℝ ↦ (x : ℂ) ^ (1 + z_pt α sgn v - 1)) (𝓝[>] 0)
            (𝓝 ((x : ℂ) ^ (-(v : ℂ)))) := (show 1 - (v : ℂ) - 1 = -(v : ℂ) by ring) ▸
          (Continuous.const_cpow continuous_id (Or.inl hx0)).continuousAt.tendsto.comp
            (hs_tend.sub_const 1)
        exact (((hH_at.tendsto.comp hs_tend).mul hw_sgn).mul hx_sgn).congr fun α ↦ by
          dsimp only [keyholeIntegrand, Function.comp_def]; simp only [add_sub_cancel_left]
      refine ((hbranch_lim 1 (Or.inl rfl)).sub (hbranch_lim (-1) (Or.inr rfl))).mono_right
        (le_of_eq (congrArg 𝓝 ?_))
      dsimp only [g_lim]; simp only [one_mul, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]; ring
  have hslit_full : Tendsto I_slit (𝓝[>] 0) (𝓝 (∫ v in r_x..δ, g_lim v)) := by
    refine (zero_add (∫ v in r_x..δ, g_lim v) ▸ hsmall.add hslit_dct).congr' ?_
    filter_upwards [hIoo_mem] with α hα
    have hc₀_le : r_x * Real.cos α ≤ r_x := mul_le_of_le_one_right hrx_pos.le (Real.cos_le_one α)
    refine (intervalIntegral.integral_add_adjacent_intervals
      (((hf_cont α hα).mono (uIcc_of_le hc₀_le ▸
        Set.Icc_subset_Icc_right hrx_lt_δ.le)).intervalIntegrable (μ := volume))
      (((hf_cont α hα).mono (uIcc_of_le hrx_lt_δ.le ▸
        Set.Icc_subset_Icc_left hc₀_le)).intervalIntegrable (μ := volume))).trans
      (intervalIntegral.integral_congr fun v _ ↦ by
        dsimp only [f_slit, z_pt]
        simp only [one_mul, neg_mul, Complex.ofReal_neg, sub_eq_add_neg]; ring_nf)
  have hslit_tend : Tendsto (fun α : ℝ ↦ -((2 * Real.pi * I : ℂ)⁻¹ * I_slit α)) (𝓝[>] 0)
      (𝓝 (Complex.sin (Real.pi * w) / Real.pi *
        ∫ u in r_x..δ, H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ)))) := by
    have hsin_eq : -((2 * Real.pi * I : ℂ)⁻¹ *
          (Complex.exp (-(I * Real.pi * w)) - Complex.exp (I * Real.pi * w))) =
        Complex.sin (Real.pi * w) / Real.pi := by
      rw [show I * Real.pi * w = (Real.pi * w) * I by ring, Complex.exp_mul_I,
        show -((Real.pi * w) * I) = (-(Real.pi * w)) * I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, neg_mul, ← sub_eq_add_neg]
      field_simp [hpi, I_ne_zero]; ring
    have hlim_eq : -((2 * Real.pi * I : ℂ)⁻¹) * (∫ v in r_x..δ, g_lim v) =
        Complex.sin (Real.pi * w) / Real.pi *
          ∫ u in r_x..δ, H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ)) := by
      rw [(intervalIntegral.integral_mul_const _ _ : (∫ v in r_x..δ, g_lim v) = _)]
      linear_combination (∫ u in r_x..δ, H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ))) *
        hsin_eq
    have hmul := (tendsto_const_nhds (x := -((2 * Real.pi * I : ℂ)⁻¹))).mul hslit_full
    rw [hlim_eq] at hmul; exact hmul.congr fun α ↦ by ring
  rw [Complex.hankelSingularityIntegral_def]
  exact (hslit_tend.add harc_tend).congr fun α ↦ by dsimp only [I_slit, I_arc]; ring

private lemma norm_horiz_le (K : ℕ) {H₀ : ℂ → ℂ} {w : ℂ} {η δ C_L M_L T x : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hδ_eq : δ = η / 2) (hCL : 0 < C_L) (hT : 2 ≤ T)
    (hx : Real.exp (2 / δ) ≤ x)
    (hH₀_bd : ∀ s : ℂ, 1 - η / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖H₀ s‖ ≤ C_L * T ^ M_L) :
    let r_x : ℝ := (Real.log x)⁻¹
    let c : ℝ := 1 + r_x
    let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
    let G : ℂ → ℂ := keyholeIntegrand H_K w x
    let I_horiz : ℂ := (∫ σ in (1 - δ)..c, G ((σ : ℂ) - (T : ℂ) * I)) -
        ∫ σ in (1 - δ)..c, G ((σ : ℂ) + (T : ℂ) * I)
    ‖-((2 * Real.pi * I : ℂ)⁻¹ * I_horiz)‖ ≤
      (Real.pi⁻¹ * C_L * Real.exp (Real.pi * |w.im| + 1) * (2 : ℝ) ^ |w.re|) *
        T ^ (M_L + |w.re| - (K : ℝ) - 1) := by
  intro r_x c H_K G I_horiz
  have hδ_pos : 0 < δ := by linarith
  have hT_pos : 0 < T := by linarith
  obtain ⟨hx_pos, hx1, -, hlog_pos, hrx_pos, hrx_le_half⟩ := exp_inv_log_facts hδ_pos hx
  have h1dc : 1 - δ ≤ c := by dsimp only [c]; linarith
  let B_h : ℝ := C_L * Real.exp (Real.pi * |w.im| + 1) * (2 : ℝ) ^ |w.re| *
    T ^ (M_L + |w.re| - (K : ℝ) - 1)
  have hline_bd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ σ in (1 - δ)..c, G ((σ : ℂ) + (sgn * T : ℝ) * I)‖ ≤ B_h := fun sgn hsgn ↦ by
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hpt : ∀ σ ∈ Set.Ioc (1 - δ) c, ‖G ((σ : ℂ) + (sgn * T : ℝ) * I)‖ ≤ B_h := fun σ hσ ↦ by
      let s : ℂ := (σ : ℂ) + (sgn * T : ℝ) * I
      have hs_re : s.re = σ := by simp [s]
      have hs_im : |s.im| = T := by simp [s, abs_mul, hsgn_abs, abs_of_pos hT_pos]
      have hH₀_s : ‖H₀ s‖ ≤ C_L * T ^ M_L := hH₀_bd s (by rw [hs_re, ← hδ_eq]; exact hσ.1.le)
        (by rw [hs_re]; exact hσ.2.trans (by dsimp only [c]; linarith)) hs_im.le
      have hH_K_s : ‖H_K s‖ ≤ C_L * T ^ M_L / T ^ (K + 1) := by
        dsimp only [H_K]; rw [norm_div]
        exact div_le_div₀ (by positivity) hH₀_s (pow_pos hT_pos (K + 1))
          (pow_le_norm_prod_add_nat K hT_pos.le fun j ↦
            (by simpa [s] using hs_im : |(s + (j : ℂ)).im| = T) ▸ Complex.abs_im_le_norm _)
      have hs1_lo : 1 ≤ ‖s - 1‖ := (by linarith : 1 ≤ T).trans
        ((by rw [sub_im, one_im, sub_zero, hs_im] : |(s - 1).im| = T) ▸ Complex.abs_im_le_norm _)
      have hs1_hi : ‖s - 1‖ ≤ 2 * T := by
        rw [show s - 1 = ((σ - 1 : ℝ) : ℂ) + ((sgn * T : ℝ) : ℂ) * I by
          dsimp only [s]; push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, abs_mul, hsgn_abs, one_mul, abs_of_pos hT_pos]
        linarith [(abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ : |σ - 1| ≤ 1)]
      have hw_bd : ‖(s - 1) ^ (-w)‖ ≤
          Real.exp (Real.pi * |w.im|) * (2 : ℝ) ^ |w.re| * T ^ |w.re| := by
        simpa [Real.mul_rpow zero_le_two hT_pos.le, mul_assoc] using
          norm_sub_one_cpow_neg_le zero_lt_one le_rfl (by linarith : 1 ≤ 2 * T)
            (fun h ↦ by rw [h, norm_zero] at hs1_lo; linarith) hs1_lo hs1_hi w
      have hx_bd : ‖(x : ℂ) ^ (s - 1)‖ ≤ Real.exp 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re, hs_re]
        exact (Real.rpow_le_rpow_of_exponent_le (z := r_x) hx1
          (by dsimp only [c] at hσ; linarith [hσ.2])).trans_eq (by
          dsimp only [r_x]; rw [Real.rpow_def_of_pos hx_pos, mul_inv_cancel₀ hlog_pos.ne'])
      have hT_pow : T ^ M_L / T ^ (K + 1) * T ^ |w.re| = T ^ (M_L + |w.re| - (K : ℝ) - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast T (K + 1), ← Real.rpow_neg hT_pos.le, mul_assoc,
          ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; push_cast; ring
      dsimp only [G, keyholeIntegrand]; rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul hH_K_s hw_bd (norm_nonneg _) (by positivity)) hx_bd
        (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [B_h]; rw [Real.exp_add, ← hT_pow]; ring
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦
      hpt σ (by rwa [uIoc_of_le h1dc] at hσ)).trans ((mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (sub_nonneg.mpr h1dc)]; dsimp only [c]; linarith)
      (by positivity)).trans_eq (mul_one _))
  have hp := hline_bd 1 (Or.inl rfl); have hm := hline_bd (-1) (Or.inr rfl)
  simp only [one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hp hm
  rw [norm_neg, norm_mul, (by simp [abs_of_pos Real.pi_pos] :
    ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hm hp))
    (by positivity)).trans_eq (by dsimp only [B_h]; ring)

private lemma norm_vert_le (K : ℕ) {H₀ : ℂ → ℂ} {w : ℂ} {η δ C_L M_L T x α : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hδ_eq : δ = η / 2) (hCL : 0 < C_L) (hT : 2 ≤ T)
    (hx : Real.exp (2 / δ) ≤ x) (hα : α ∈ Set.Ioo 0 (Real.pi / 4))
    (hH₀_bd : ∀ s : ℂ, 1 - η / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖H₀ s‖ ≤ C_L * T ^ M_L) :
    let r_x : ℝ := (Real.log x)⁻¹
    let s₀ : ℝ := r_x * Real.sin α
    let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
    let G : ℂ → ℂ := keyholeIntegrand H_K w x
    let I_vert : ℂ := -I * ((∫ t in s₀..T, G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)) +
        ∫ t in (-T)..(-s₀), G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I))
    ‖-((2 * Real.pi * I : ℂ)⁻¹ * I_vert)‖ ≤
      (Real.pi⁻¹ * (2 : ℝ) ^ (K + 1) * C_L * Real.exp (Real.pi * |w.im|) * (2 : ℝ) ^ |w.re|) *
        δ ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * x ^ (-δ) := by
  intro r_x s₀ H_K G I_vert
  have hδ_pos : 0 < δ := by linarith
  have hδ_le1 : δ ≤ 1 := by linarith
  have hT_pos : 0 < T := by linarith
  obtain ⟨hx_pos, -, -, -, hrx_pos, hrx_le_half⟩ := exp_inv_log_facts hδ_pos hx
  have hs₀_nn : 0 ≤ s₀ := mul_nonneg hrx_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hα.1.le
    (hα.2.le.trans (by linarith [Real.pi_pos])))
  have hs₀_T : s₀ ≤ T := (mul_le_of_le_one_right hrx_pos.le (Real.sin_le_one α)).trans
    ((hrx_le_half.trans_lt (half_lt_self hδ_pos)).le.trans (by linarith))
  let B_v : ℝ := (2 : ℝ) ^ (K + 1) * C_L * Real.exp (Real.pi * |w.im|) * (2 : ℝ) ^ |w.re| *
    δ ^ (-|w.re|) * T ^ (M_L + |w.re|) * x ^ (-δ)
  have hpt : ∀ t : ℝ, |t| ≤ T → ‖G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ B_v := fun t ht ↦ by
    let s : ℂ := ((1 - δ : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 1 - δ := by simp [s]
    have hH₀_s : ‖H₀ s‖ ≤ C_L * T ^ M_L :=
      hH₀_bd s (by rw [hs_re, ← hδ_eq]) (by rw [hs_re]; linarith) (by simpa [s] using ht)
    have hH_K_s : ‖H_K s‖ ≤ (2 : ℝ) ^ (K + 1) * C_L * T ^ M_L := by
      dsimp only [H_K]; rw [norm_div, div_eq_mul_inv]
      have hprod : (1 / 2 : ℝ) ^ (K + 1) ≤ ‖∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))‖ :=
        pow_le_norm_prod_add_nat K (by positivity) fun j ↦
          (show 1 / 2 ≤ (s + (j : ℂ)).re by simp [s]; linarith [Nat.cast_nonneg (α := ℝ) j]).trans
            (Complex.re_le_norm _)
      exact (mul_le_mul hH₀_s ((inv_anti₀ (by positivity) hprod).trans_eq
        (by rw [one_div, inv_pow, inv_inv])) (by positivity) (by positivity)).trans_eq (by ring)
    have hs1_lo : δ ≤ ‖s - 1‖ :=
      (show |(s - 1).re| = δ by simp [s, abs_of_pos hδ_pos]) ▸ Complex.abs_re_le_norm (s - 1)
    have hs1_hi : ‖s - 1‖ ≤ 2 * T := by
      rw [show s - 1 = ((-δ : ℝ) : ℂ) + (t : ℂ) * I by dsimp only [s]; push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith
    have hw_bd : ‖(s - 1) ^ (-w)‖ ≤ Real.exp (Real.pi * |w.im|) * (2 : ℝ) ^ |w.re| *
        δ ^ (-|w.re|) * T ^ |w.re| :=
      (norm_sub_one_cpow_neg_le hδ_pos hδ_le1 (by linarith : 1 ≤ 2 * T)
        (fun h ↦ by rw [h, norm_zero] at hs1_lo; linarith) hs1_lo hs1_hi w).trans_eq
        (by rw [Real.mul_rpow zero_le_two hT_pos.le]; ring)
    have hx_eq : ‖(x : ℂ) ^ (s - 1)‖ = x ^ (-δ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re, hs_re]; congr 1; ring
    dsimp only [G, keyholeIntegrand]; rw [norm_mul, norm_mul, hx_eq]
    refine (mul_le_mul (mul_le_mul hH_K_s hw_bd (norm_nonneg _) (by positivity)) le_rfl
      (by positivity) (by positivity)).trans_eq ?_
    dsimp only [B_v]; rw [Real.rpow_add hT_pos]; ring
  have hint_bd : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Set.Ioc a b, |t| ≤ T) → b - a ≤ T →
      ‖∫ t in a..b, G (((1 - δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ B_v * T := fun a b hab htab hlen ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hpt t (htab t (by rwa [uIoc_of_le hab] at ht))).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        exact mul_le_mul_of_nonneg_left hlen (by positivity))
  have hi1 := hint_bd s₀ T hs₀_T (fun t ht ↦ abs_le.mpr ⟨by linarith [ht.1, hs₀_nn], ht.2⟩)
    (by linarith)
  have hi2 := hint_bd (-T) (-s₀) (neg_le_neg hs₀_T)
    (fun t ht ↦ abs_le.mpr ⟨ht.1.le, by linarith [ht.2, hs₀_nn]⟩) (by linarith)
  have hT_pow1 : T ^ (M_L + |w.re|) * T = T ^ (M_L + |w.re| + 1) := by
    rw [Real.rpow_add hT_pos (M_L + |w.re|) 1, Real.rpow_one]
  dsimp only [I_vert]
  rw [norm_neg, ← mul_assoc, norm_mul, norm_mul, (by simp [abs_of_pos Real.pi_pos] :
    ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹), norm_neg, Complex.norm_I, mul_one]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hi1 hi2))
    (by positivity)).trans_eq ?_
  dsimp only [B_v]; rw [← hT_pow1]; ring

/-- **Hankel keyhole contour deformation** for a model Dirichlet series $F(s) = H_0(s)(s-1)^{-w}$
with Borel–Carathéodory polynomial growth inside a zero-free region. -/
theorem hankel_contour_deformation (K : ℕ) {H₀ F : ℂ → ℂ} {w : ℂ} {ρ₀ c_L C_L M_L : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hcL : 0 < c_L) (hCL : 0 < C_L) (hML : 1 ≤ M_L)
    (hH₀_ball : AnalyticOnNhd ℂ H₀ (Metric.closedBall 1 ρ₀))
    (hF_eq : ∀ s : ℂ, 1 < s.re → F s = H₀ s * (s - 1) ^ (-w))
    (hH₀_T : ∀ T : ℝ, 2 ≤ T →
      let η := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
      DifferentiableOn ℂ H₀ {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T} ∧
      ∀ s : ℂ, 1 - η / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖H₀ s‖ ≤ C_L * T ^ M_L) :
    ∃ A > (0 : ℝ), ∀ T : ℝ, 2 ≤ T →
      let η := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
      let δ := η / 2
      ∀ x : ℝ, Real.exp (2 / δ) ≤ x →
        let r_x := (Real.log x)⁻¹
        let c := 1 + r_x
        let H_K : ℂ → ℂ := fun s ↦ H₀ s / ∏ j ∈ Finset.range (K + 1), (s + (j : ℂ))
        ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in -T..T, F ((c : ℂ) + t * I) * cesaroKernel K x ((c : ℂ) + t * I)) -
          (K.factorial : ℂ) * (x : ℂ) ^ ((K : ℂ) + 1) *
            Complex.hankelSingularityIntegral δ H_K w x‖ ≤
          A * x ^ (K + 1) *
            (T ^ (M_L + |w.re| - (K : ℝ) - 1) +
              δ ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * x ^ (-δ)) := by
  let A_h : ℝ := Real.pi⁻¹ * C_L * Real.exp (Real.pi * |w.im| + 1) * (2 : ℝ) ^ |w.re|
  let A_v : ℝ :=
    Real.pi⁻¹ * (2 : ℝ) ^ (K + 1) * C_L * Real.exp (Real.pi * |w.im|) * (2 : ℝ) ^ |w.re|
  refine ⟨(K.factorial : ℝ) * (A_h + A_v + 1), by positivity, ?_⟩
  intro T hT η δ x hx r_x c H_K
  have hη_pos : 0 < η := lt_min (by positivity) (div_pos hcL (Real.log_pos (by linarith)))
  have hη_le : η ≤ 1 / 8 := (min_le_left _ _).trans (by linarith)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h2δ_le : 2 * δ ≤ ρ₀ := by
    dsimp only [δ]; linarith [min_le_left (ρ₀ / 2) (c_L / Real.log (2 * T + 3))]
  obtain ⟨hx_pos, -, -, -, hrx_pos, -⟩ := exp_inv_log_facts hδ_pos hx
  obtain ⟨hH₀_diff, hH₀_bd⟩ := hH₀_T T hT
  have hH_K_cont : ContinuousOn H_K (Metric.closedBall 1 (2 * δ)) := by
    refine (hH₀_ball.continuousOn.mono (Metric.closedBall_subset_closedBall h2δ_le)).div
      (by fun_prop) fun s hs ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hre1 : |s.re - 1| ≤ 2 * δ := by simpa [sub_re, one_re] using
      (Complex.abs_re_le_norm (s - 1)).trans (dist_eq_norm s 1 ▸ Metric.mem_closedBall.mp hs)
    exact add_nat_ne_zero_of_re_pos (by linarith [(abs_le.mp hre1).1]) j
  let G : ℂ → ℂ := keyholeIntegrand H_K w x
  have h_eq : ∀ t : ℝ, F ((c : ℂ) + t * I) * cesaroKernel K x ((c : ℂ) + t * I) =
      (K.factorial : ℂ) * (x : ℂ) ^ ((K : ℂ) + 1) * G ((c : ℂ) + t * I) := fun t ↦ by
    have hre : 1 < ((c : ℂ) + t * I).re := by
      have hre_eq : ((c : ℂ) + t * I).re = 1 + r_x := by simp [c]
      linarith [hrx_pos]
    rw [hF_eq _ hre, cesaroKernel_def]
    have hxpow : (x : ℂ) ^ (((c : ℂ) + t * I) + (K : ℂ)) =
        (x : ℂ) ^ ((K : ℂ) + 1) * (x : ℂ) ^ (((c : ℂ) + t * I) - 1) := by
      rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx_pos.ne')]; congr 1; ring
    dsimp only [G, keyholeIntegrand, H_K]; rw [hxpow]; ring
  simp_rw [h_eq, intervalIntegral.integral_const_mul]
  rw [mul_left_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹ ((K.factorial : ℂ) * _), ← mul_sub, norm_mul,
    norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
    show (((K : ℂ) + 1).re) = ((K + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
  have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
  obtain ⟨α, hα_lt, hα⟩ := ((Metric.tendsto_nhds.mp (tendsto_keyhole_slit_arc (w := w) hδ_pos hx
    hH_K_cont) (δ ^ (-|w.re|) * x ^ (-δ)) (by positivity)).and hIoo).exists
  have hcau := cauchy_keyhole_eq K (w := w) hη_pos hη_le rfl hT hx hα hH₀_diff
  have hh := norm_horiz_le K (w := w) hη_pos hη_le rfl hCL hT hx hH₀_bd
  have hv := norm_vert_le K (w := w) hη_pos hη_le rfl hCL hT hx hα hH₀_bd
  rw [dist_eq_norm] at hα_lt
  have hα_le : ‖-((2 * Real.pi * I : ℂ)⁻¹ * _) - Complex.hankelSingularityIntegral δ H_K w x‖ ≤
      δ ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * x ^ (-δ) :=
    (hα_lt.le).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by linarith) (by linarith [hML, abs_nonneg w.re]))) (by positivity))
  dsimp only [G, H_K, δ, r_x] at hcau hh hv hα_le ⊢
  rw [mul_right_comm (K.factorial : ℝ) (A_h + A_v + 1) (x ^ (K + 1)),
    mul_assoc ((K.factorial : ℝ) * x ^ (K + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hcau, add_assoc (_ + _) _ _, mul_add, mul_add, neg_add, neg_add, add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by
    linarith [mul_nonneg (show 0 ≤ A_h by positivity)
        (show 0 ≤ (η / 2) ^ (-|w.re|) * T ^ (M_L + |w.re| + 1) * x ^ (-(η / 2)) by positivity),
      mul_nonneg (show 0 ≤ A_v + 1 by positivity)
        (show 0 ≤ T ^ (M_L + |w.re| - (K : ℝ) - 1) by positivity)]))

/-- Comparison of `Complex.hankelSingularityIntegral` across two cut radii $\delta \le \rho_0$. -/
theorem exists_norm_hankelSingularityIntegral_sub_of_le {H : ℂ → ℂ} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) (hH : ContinuousOn H (Metric.closedBall 1 ρ₀)) (w : ℂ) :
    ∃ C > (0 : ℝ), ∀ δ x : ℝ, 0 < δ → δ ≤ ρ₀ → Real.exp (2 / δ) ≤ x →
      ‖Complex.hankelSingularityIntegral ρ₀ H w x -
          Complex.hankelSingularityIntegral δ H w x‖ ≤
        C * δ ^ (-|w.re|) * x ^ (-δ) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) ρ₀).bddAbove_image hH.norm
  let M : ℝ := B + 1
  have hM_pos : 0 < M := (norm_nonneg _).trans_lt
    ((hB ⟨1, Metric.mem_closedBall_self hρ₀.le, rfl⟩).trans_lt (lt_add_one B))
  have hH_bd : ∀ s ∈ Metric.closedBall (1 : ℂ) ρ₀, ‖H s‖ ≤ M := fun s hs ↦
    (hB ⟨s, hs, rfl⟩).trans (lt_add_one B).le
  refine ⟨‖Complex.sin (Real.pi * w)‖ / Real.pi * M + 1, by positivity, fun δ x hδ hδρ hx ↦ ?_⟩
  obtain ⟨hx_pos, hx1, -, -, hrx_pos, hrx_le_half⟩ := exp_inv_log_facts hδ hx
  let r_x : ℝ := (Real.log x)⁻¹
  have hrx_le_δ : r_x ≤ δ := hrx_le_half.trans (by linarith)
  let g : ℝ → ℂ := fun u ↦ H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ))
  have hmap : Set.MapsTo (fun u : ℝ ↦ (1 : ℂ) - u)
      (Set.Icc r_x ρ₀) (Metric.closedBall 1 ρ₀) := fun u hu ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos (hrx_pos.trans_le hu.1)] using hu.2
  have hg_cont : ContinuousOn g (Set.Icc r_x ρ₀) :=
    ((hH.comp (by fun_prop) hmap).mul (continuous_ofReal.continuousOn.cpow_const fun u hu ↦
      ofReal_mem_slitPlane.mpr (hrx_pos.trans_le hu.1))).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).continuousOn
  have hdiff : Complex.hankelSingularityIntegral ρ₀ H w x -
      Complex.hankelSingularityIntegral δ H w x =
      Complex.sin (Real.pi * w) / Real.pi * ∫ u in δ..ρ₀, g u := by
    rw [Complex.hankelSingularityIntegral_def, Complex.hankelSingularityIntegral_def]
    have hsub_int : (∫ u in r_x..ρ₀, g u) - (∫ u in r_x..δ, g u) = ∫ u in δ..ρ₀, g u := by
      have hi1 := (hg_cont.mono (uIcc_of_le hrx_le_δ ▸
        Set.Icc_subset_Icc_right hδρ)).intervalIntegrable (μ := volume)
      have hi2 := (hg_cont.mono (uIcc_of_le hδρ ▸
        Set.Icc_subset_Icc_left hrx_le_δ)).intervalIntegrable (μ := volume)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
    dsimp only [g] at hsub_int
    linear_combination (Complex.sin (Real.pi * w) / Real.pi) * hsub_int
  rw [hdiff, norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
  have hint_bd : ‖∫ u in δ..ρ₀, g u‖ ≤ M * δ ^ (-|w.re|) * x ^ (-δ) := by
    have hbd : ∀ u ∈ Set.Ioc δ ρ₀, ‖g u‖ ≤ M * δ ^ (-|w.re|) * x ^ (-δ) := fun u hu ↦ by
      have hu_pos : 0 < u := hδ.trans hu.1
      have hpow_u : ‖(u : ℂ) ^ (-w)‖ ≤ δ ^ (-|w.re|) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, neg_re]
        refine (Real.rpow_le_rpow_of_exponent_ge hu_pos (hu.2.trans hρ₀_le)
          (neg_le_neg (le_abs_self w.re))).trans ?_
        rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hδ.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hδ _)
          (Real.rpow_le_rpow hδ.le hu.1.le (abs_nonneg _))
      have hpow_x : ‖(x : ℂ) ^ (-(u : ℂ))‖ ≤ x ^ (-δ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, neg_re, ofReal_re]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hu.1.le)
      have hu_ball : (1 : ℂ) - u ∈ Metric.closedBall (1 : ℂ) ρ₀ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hu_pos] using hu.2
      dsimp only [g]; rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hH_bd _ hu_ball) hpow_u (norm_nonneg _) hM_pos.le)
        hpow_x (norm_nonneg _) (by positivity)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ hbd u
      (by rwa [uIoc_of_le hδρ] at hu)).trans (mul_le_of_le_one_right (by positivity)
      (by rw [abs_of_nonneg (sub_nonneg.mpr hδρ)]; linarith))
  refine (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans ?_
  nlinarith [show 0 ≤ δ ^ (-|w.re|) * x ^ (-δ) by positivity]

end NumberTheory
