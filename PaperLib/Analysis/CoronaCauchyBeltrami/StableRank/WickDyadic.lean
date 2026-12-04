/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.Analysis.Complex.Conformal.NormalFamilies
public import TauCeti.Analysis.Complex.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polar Geometry, 1D Poisson Maximal Inequality, and Dyadic Cone-Sparsity

This module provides reusable analytic and combinatorial primitives for the vertical escape lemma,
Carleson contour construction, and keyhole vortex cancellation:

1. **1D Poisson Maximal Inequality** (`poisson1D`, `lintegral_poisson1D_le_ten_mul_maximalFunction`,
   `volume_exists_poisson1D_gt_le`).
2. **Polar Geometry and Cauchy Estimates** (`polar`, `norm_polar_sub_sq`,
   `norm_one_sub_conj_polar_sq`, `norm_deriv_le_inv_one_sub_norm`, `norm_ge_half_of_close`).
3. **Dyadic Intervals and Carleson Cone-Sparsity Selection** (`DyadicInt`,
   `dyadic_subset_or_disjoint`, `exists_carleson_coneSparse_points`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MeasureTheory Real Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Complex.WickDyadic

/-! ### Section 1: 1D Poisson Maximal Inequality -/

/-- Unnormalized 1D Poisson kernel `y / ((θ - t)² + y²)`. -/
def poisson1D (y θ t : ℝ) : ℝ := y / ((θ - t) ^ 2 + y ^ 2)

lemma poisson1D_nonneg {y : ℝ} (hy : 0 ≤ y) (θ t : ℝ) : 0 ≤ poisson1D y θ t :=
  div_nonneg hy (by positivity)

lemma poisson1D_le_inv {y : ℝ} (hy : 0 < y) (θ t : ℝ) : poisson1D y θ t ≤ 1 / y := by
  unfold poisson1D
  rw [div_le_div_iff₀ (by positivity) hy]
  nlinarith [sq_nonneg (θ - t)]

lemma poisson1D_le_of_le_abs {y r θ t : ℝ} (hy : 0 < y) (hr : 0 < r) (h : r ≤ |θ - t|) :
    poisson1D y θ t ≤ y / r ^ 2 := by
  unfold poisson1D
  refine div_le_div_of_nonneg_left hy.le (by positivity) ?_
  have hsq : r ^ 2 ≤ (θ - t) ^ 2 := by
    rw [← sq_abs (θ - t)]
    exact pow_le_pow_left₀ hr.le h 2
  nlinarith [sq_nonneg y]

private lemma univ_subset_ball_union_annuli (θ : ℝ) {y : ℝ} (hy : 0 < y) :
    (Set.univ : Set ℝ) ⊆
      ball θ y ∪ ⋃ k : ℕ, (ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y)) := by
  intro t _
  by_cases hlt : dist t θ < y
  · exact Or.inl hlt
  · right
    have hge : y ≤ dist t θ := not_lt.mp hlt
    have hex : ∃ n : ℕ, dist t θ < (2 : ℝ) ^ n * y := by
      obtain ⟨n, hn⟩ := exists_nat_gt (dist t θ / y)
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h2 : dist t θ / y < (2 : ℝ) ^ n := hn.trans h1
      exact (div_lt_iff₀ hy).mp h2
    let m := Nat.find hex
    have hm : dist t θ < (2 : ℝ) ^ m * y := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero, one_mul] at hm
      linarith
    refine Set.mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
    · rw [mem_ball]
      rwa [Nat.sub_add_cancel hm_pos]
    · rw [mem_ball, not_lt]
      exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))

/-- Pointwise bound of the 1D Poisson integral by `10` times the Hardy–Littlewood maximal
function, in `ℝ≥0∞` without integrability assumptions. -/
theorem lintegral_poisson1D_le_ten_mul_maximalFunction (g : ℝ → ℝ) (θ : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ ≤
      10 * TauCeti.maximalFunction volume g θ := by
  have hcov := univ_subset_ball_union_annuli θ hy
  have h1 : ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ ≤
      (∫⁻ t in ball θ y, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ) +
        ∑' k : ℕ, ∫⁻ t in ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
          ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ := by
    calc ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ
        = ∫⁻ t in Set.univ, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ := by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ t in ball θ y ∪ ⋃ k : ℕ, (ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y)),
            ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ t in ball θ y, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ) +
            ∫⁻ t in ⋃ k : ℕ, (ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y)),
              ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ :=
          lintegral_union_le _ _ _
      _ ≤ _ := by
          gcongr
          exact lintegral_iUnion_le _ _
  have hcenter : ∫⁻ t in ball θ y, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ ≤
      2 * TauCeti.maximalFunction volume g θ := by
    calc ∫⁻ t in ball θ y, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ
        ≤ ∫⁻ t in ball θ y, ENNReal.ofReal (1 / y) * ‖g t‖ₑ := by
          refine lintegral_mono fun t ↦ ?_
          gcongr
          exact poisson1D_le_inv hy θ t
      _ = ENNReal.ofReal (1 / y) * ∫⁻ t in ball θ y, ‖g t‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / y) *
            (volume (ball θ y) * TauCeti.maximalFunction volume g θ) := by
          gcongr
          exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hy
            (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      _ = 2 * TauCeti.maximalFunction volume g θ := by
          rw [Real.volume_ball, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have hmul : (1 / y) * (2 * y) = 2 := by field_simp
          rw [hmul, ENNReal.ofReal_ofNat]
  have hann : ∀ k : ℕ,
      ∫⁻ t in ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
          ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ ≤
        (4 * (2⁻¹ : ℝ≥0∞) ^ k) * TauCeti.maximalFunction volume g θ := by
    intro k
    have hrk : (0 : ℝ) < 2 ^ k * y := by positivity
    have hrk1 : (0 : ℝ) < 2 ^ (k + 1) * y := by positivity
    have hpt : ∀ t ∈ ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
        ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ ≤
          ENNReal.ofReal (y / (2 ^ k * y) ^ 2) * ‖g t‖ₑ := by
      intro t ht
      have hge : 2 ^ k * y ≤ |θ - t| := by
        have hnot := ht.2
        rw [mem_ball, not_lt, Real.dist_eq, abs_sub_comm] at hnot
        exact hnot
      gcongr
      exact poisson1D_le_of_le_abs hy hrk hge
    calc ∫⁻ t in ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
            ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ
        ≤ ∫⁻ t in ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
            ENNReal.ofReal (y / (2 ^ k * y) ^ 2) * ‖g t‖ₑ :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ ∫⁻ t in ball θ (2 ^ (k + 1) * y),
            ENNReal.ofReal (y / (2 ^ k * y) ^ 2) * ‖g t‖ₑ :=
          lintegral_mono_set Set.sdiff_subset
      _ = ENNReal.ofReal (y / (2 ^ k * y) ^ 2) * ∫⁻ t in ball θ (2 ^ (k + 1) * y), ‖g t‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (y / (2 ^ k * y) ^ 2) *
            (volume (ball θ (2 ^ (k + 1) * y)) * TauCeti.maximalFunction volume g θ) := by
          gcongr
          exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hrk1
            (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      _ = (4 * (2⁻¹ : ℝ≥0∞) ^ k) * TauCeti.maximalFunction volume g θ := by
          rw [Real.volume_ball, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have hmul : y / (2 ^ k * y) ^ 2 * (2 * (2 ^ (k + 1) * y)) = 4 * (2⁻¹ : ℝ) ^ k := by
            have hyne : y ≠ 0 := hy.ne'
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [pow_succ, inv_pow]
            field_simp [hyne, h2k]; ring
          rw [hmul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
  have htsum : ∑' k : ℕ, ∫⁻ t in ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
      ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ ≤
      8 * TauCeti.maximalFunction volume g θ := by
    calc ∑' k : ℕ, ∫⁻ t in ball θ (2 ^ (k + 1) * y) \ ball θ (2 ^ k * y),
            ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ
        ≤ ∑' k : ℕ, (4 * (2⁻¹ : ℝ≥0∞) ^ k) * TauCeti.maximalFunction volume g θ :=
          tsum_le_tsum hann
      _ = (∑' k : ℕ, 4 * (2⁻¹ : ℝ≥0∞) ^ k) * TauCeti.maximalFunction volume g θ := by
          rw [ENNReal.tsum_mul_right]
      _ = (4 * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) * TauCeti.maximalFunction volume g θ := by
          rw [ENNReal.tsum_mul_left]
      _ = 8 * TauCeti.maximalFunction volume g θ := by
          rw [ENNReal.tsum_geometric_two]
          norm_num
  calc ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ
      ≤ 2 * TauCeti.maximalFunction volume g θ + 8 * TauCeti.maximalFunction volume g θ :=
        h1.trans (add_le_add hcenter htsum)
    _ = 10 * TauCeti.maximalFunction volume g θ := by ring

/-- Weak-`(1,1)` maximal inequality for the 1D Poisson integral. -/
theorem volume_exists_poisson1D_gt_le (g : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    volume {θ : ℝ | ∃ y > 0, ENNReal.ofReal lam <
      ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ} ≤
      ENNReal.ofReal (40 / lam) * ∫⁻ t, ‖g t‖ₑ := by
  have hsub : {θ : ℝ | ∃ y > 0, ENNReal.ofReal lam <
      ∫⁻ t, ENNReal.ofReal (poisson1D y θ t) * ‖g t‖ₑ} ⊆
      {θ : ℝ | ENNReal.ofReal (lam / 10) < TauCeti.maximalFunction volume g θ} := by
    intro θ ⟨y, hy, hlt⟩
    change ENNReal.ofReal (lam / 10) < TauCeti.maximalFunction volume g θ
    have hle := lintegral_poisson1D_le_ten_mul_maximalFunction g θ hy
    have hlt2 : ENNReal.ofReal lam < 10 * TauCeti.maximalFunction volume g θ :=
      hlt.trans_le hle
    have h10 : ENNReal.ofReal lam = 10 * ENNReal.ofReal (lam / 10) := by
      rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [h10] at hlt2
    by_contra h
    push Not at h
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left h (by simp)) hlt2
  have hne0 : ENNReal.ofReal (lam / 10) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hwk := TauCeti.measure_lt_maximalFunction_le (volume : Measure ℝ) g hne0
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, pow_one] at hwk
  refine (measure_mono hsub).trans (hwk.trans ?_)
  rw [div_eq_mul_inv, mul_right_comm]
  have heq : (4 : ℝ≥0∞) * (ENNReal.ofReal (lam / 10))⁻¹ = ENNReal.ofReal (40 / lam) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; field_simp; norm_num
  rw [heq]

/-! ### Section 2: Polar Geometry and Cauchy Estimates -/

/-- Polar coordinates `polar r θ = r * exp (i θ)`. -/
def polar (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)

@[simp] lemma polar_zero (θ : ℝ) : polar 0 θ = 0 := by simp [polar]

lemma norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  simp [polar, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

lemma polar_add_two_pi (r θ : ℝ) : polar r (θ + 2 * π) = polar r θ := by
  simp only [polar, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]

lemma polar_add_int_mul_two_pi (r θ : ℝ) (k : ℤ) :
    polar r (θ + (k : ℝ) * (2 * π)) = polar r θ := by
  simp only [polar, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]
  have h1 : Complex.exp ((k : ℂ) * (2 * (π : ℂ)) * I) = 1 := by
    have : (k : ℂ) * (2 * (π : ℂ)) * I = (k : ℂ) * (2 * (π : ℂ) * I) := by ring
    rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [h1, mul_one]

lemma polar_one_eq_circleMap (θ : ℝ) : polar 1 θ = circleMap 0 1 θ := by
  simp [polar, circleMap]

lemma norm_cexp_I_sub_one_sq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
  have hre : (Complex.exp ((t : ℂ) * I) - 1).re = Real.cos t - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((t : ℂ) * I) - 1).im = Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma norm_cexp_I_sub_one_eq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp ((t : ℂ) * I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [norm_cexp_I_sub_one_sq, mul_pow, sq_abs]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * I) - 1), abs_nonneg (Real.sin (t / 2))]

lemma norm_cexp_I_sub_one_le (t : ℝ) : ‖Complex.exp ((t : ℂ) * I) - 1‖ ≤ |t| := by
  rw [norm_cexp_I_sub_one_eq]
  have h := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

lemma mul_abs_le_norm_cexp_I_sub_one {t : ℝ} (ht : |t| ≤ π) :
    (2 / π) * |t| ≤ ‖Complex.exp ((t : ℂ) * I) - 1‖ := by
  rw [norm_cexp_I_sub_one_eq]
  have h0 : 0 ≤ |t| / 2 := by positivity
  have h1 : |t| / 2 ≤ π / 2 := by linarith
  have hsin := Real.mul_le_sin h0 h1
  have habs : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg ht0])
    · rw [abs_of_nonpos ht0, neg_div, Real.sin_neg]
      have hnn : 0 ≤ -Real.sin (t / 2) := by
        rw [← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos ht0])
      rw [abs_of_nonpos (by linarith)]
  rw [← habs]
  linarith

lemma half_abs_le_norm_cexp_I_sub_one {t : ℝ} (ht : |t| ≤ π) :
    (1 / 2) * |t| ≤ ‖Complex.exp ((t : ℂ) * I) - 1‖ := by
  have hpi : (1 / 2 : ℝ) ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  exact (mul_le_mul_of_nonneg_right hpi (abs_nonneg t)).trans (mul_abs_le_norm_cexp_I_sub_one ht)

lemma norm_polar_sub_sq (r ρ θ φ : ℝ) :
    ‖polar r θ - polar ρ φ‖ ^ 2 =
      (r - ρ) ^ 2 + r * ρ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
  have hfac : polar r θ - polar ρ φ =
      Complex.exp ((φ : ℂ) * I) *
        ((r : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I) - (ρ : ℂ)) := by
    simp only [polar, mul_sub]
    congr 1
    · calc (r : ℂ) * Complex.exp ((θ : ℂ) * I)
          = (r : ℂ) * (Complex.exp ((φ : ℂ) * I) *
              Complex.exp (((θ - φ : ℝ) : ℂ) * I)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = Complex.exp ((φ : ℂ) * I) *
              ((r : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I)) := by ring
    · ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.sq_norm, Complex.normSq_apply, norm_cexp_I_sub_one_sq]
  have hre : ((r : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I) - (ρ : ℂ)).re =
      r * Real.cos (θ - φ) - ρ := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have him : ((r : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I) - (ρ : ℂ)).im =
      r * Real.sin (θ - φ) := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero]
  rw [hre, him]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ - φ)

lemma norm_one_sub_conj_polar_sq (r ρ θ φ : ℝ) :
    ‖1 - conj (polar ρ φ) * polar r θ‖ ^ 2 =
      (1 - r * ρ) ^ 2 + r * ρ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
  have hprod : conj (polar ρ φ) * polar r θ =
      ((r * ρ : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I) := by
    simp only [polar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      mul_neg, Complex.ofReal_mul]
    calc (ρ : ℂ) * Complex.exp (-((φ : ℂ) * I)) * ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
        = (r : ℂ) * (ρ : ℂ) * (Complex.exp (-((φ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I)) := by
          ring
      _ = (r : ℂ) * (ρ : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod, Complex.sq_norm, Complex.normSq_apply, norm_cexp_I_sub_one_sq]
  have hre : (1 - ((r * ρ : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I)).re =
      1 - r * ρ * Real.cos (θ - φ) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero]
  have him : (1 - ((r * ρ : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I)).im =
      -(r * ρ * Real.sin (θ - φ)) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero, zero_sub]
  rw [hre, him]
  linear_combination (r * ρ) ^ 2 * Real.sin_sq_add_cos_sq (θ - φ)

lemma norm_polar_sub_le {r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ φ : ℝ) : ‖polar r θ - polar ρ φ‖ ≤ |r - ρ| + |θ - φ| := by
  have hsq : ‖polar r θ - polar ρ φ‖ ^ 2 ≤ (|r - ρ| + |θ - φ|) ^ 2 := by
    rw [norm_polar_sub_sq]
    have h1 : ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ |θ - φ| ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_I_sub_one_le _) 2
    have hrρ : r * ρ ≤ 1 := by nlinarith
    have h2 : r * ρ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ |θ - φ| ^ 2 := by
      calc r * ρ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2
          ≤ 1 * |θ - φ| ^ 2 := mul_le_mul hrρ h1 (sq_nonneg _) zero_le_one
        _ = |θ - φ| ^ 2 := one_mul _
    rw [add_sq, sq_abs]
    nlinarith [abs_nonneg (r - ρ), abs_nonneg (θ - φ)]
  nlinarith [norm_nonneg (polar r θ - polar ρ φ), abs_nonneg (r - ρ), abs_nonneg (θ - φ)]

lemma norm_one_sub_conj_polar_le {r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ φ : ℝ) : ‖1 - conj (polar ρ φ) * polar r θ‖ ≤ (1 - r) + (1 - ρ) + |θ - φ| := by
  have h1rρ : 1 - r * ρ ≤ (1 - r) + (1 - ρ) := by nlinarith
  have hnn : 0 ≤ 1 - r * ρ := by nlinarith
  have hsq : ‖1 - conj (polar ρ φ) * polar r θ‖ ^ 2 ≤ ((1 - r) + (1 - ρ) + |θ - φ|) ^ 2 := by
    rw [norm_one_sub_conj_polar_sq]
    have h1 : ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ |θ - φ| ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_I_sub_one_le _) 2
    have h2 : r * ρ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ |θ - φ| ^ 2 := by
      calc r * ρ * ‖Complex.exp (((θ - φ : ℝ) : ℂ) * I) - 1‖ ^ 2
          ≤ 1 * |θ - φ| ^ 2 := mul_le_mul (by nlinarith) h1 (sq_nonneg _) zero_le_one
        _ = |θ - φ| ^ 2 := one_mul _
    nlinarith [abs_nonneg (θ - φ)]
  nlinarith [norm_nonneg (1 - conj (polar ρ φ) * polar r θ), abs_nonneg (θ - φ)]

lemma polar_of_arg_shifted (θ₀ : ℝ) (w : ℂ) :
    polar ‖w‖ (θ₀ + Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I))) = w := by
  unfold polar
  have hnorm : ‖w * Complex.exp (-(θ₀ : ℂ) * I)‖ = ‖w‖ := by
    rw [norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by simp,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  calc (‖w‖ : ℂ) * (Complex.exp ((θ₀ : ℂ) * I) *
        Complex.exp ((Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I)) : ℂ) * I))
      = Complex.exp ((θ₀ : ℂ) * I) *
          ((‖w * Complex.exp (-(θ₀ : ℂ) * I)‖ : ℂ) *
            Complex.exp ((Complex.arg (w * Complex.exp (-(θ₀ : ℂ) * I)) : ℂ) * I)) := by
        rw [hnorm]; ring
    _ = Complex.exp ((θ₀ : ℂ) * I) * (w * Complex.exp (-(θ₀ : ℂ) * I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
    _ = w := by
        rw [mul_comm w, ← mul_assoc, ← Complex.exp_add]
        simp

/-- Cauchy's derivative bound on `ball 0 1` for a function holomorphic on `ball 0 R` (`1 < R`)
and bounded by `1` on `closedBall 0 1`. -/
theorem norm_deriv_le_inv_one_sub_norm {R : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ 1 / (1 - ‖z‖) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hsub : closedBall z (1 - ‖z‖) ⊆ closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have hd : ‖w - z‖ ≤ 1 - ‖z‖ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  exact TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hf hr
    (hsub.trans (closedBall_subset_ball hR)) (fun w hw ↦ hbd w (hsub hw))

/-- Lipschitz estimate on the half-radius ball around `z₀ ∈ ball 0 1`. -/
theorem norm_sub_le_two_div_one_sub_norm {R : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {z₀ z : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz : ‖z - z₀‖ < (1 - ‖z₀‖) / 2) :
    ‖f z - f z₀‖ ≤ 2 / (1 - ‖z₀‖) * ‖z - z₀‖ := by
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hr : 0 < (1 - ‖z₀‖) / 2 := by linarith
  have hsub : closedBall z₀ (2 * ((1 - ‖z₀‖) / 2)) ⊆ closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have hd : ‖w - z₀‖ ≤ 1 - ‖z₀‖ := by
      have := mem_closedBall.mp hw
      rw [dist_eq_norm] at this
      linarith
    calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hdist := TauCeti.dist_le_of_forall_mem_closedBall_two_mul_norm_le isOpen_ball hf hr
    (hsub.trans (closedBall_subset_ball hR)) (fun w hw ↦ hbd w (hsub hw))
    (mem_ball.mpr (by rwa [dist_eq_norm])) (mem_ball_self hr)
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have hdiv : (1 : ℝ) / ((1 - ‖z₀‖) / 2) = 2 / (1 - ‖z₀‖) := by field_simp
  rwa [hdiv] at hdist

/-- Lower bound `α / 2 ≤ ‖f z‖` on a small ball around `z₀` where `α ≤ ‖f z₀‖`. -/
theorem norm_ge_half_of_close {R α : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {z₀ z : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hα : α ≤ ‖f z₀‖) (hclose : ‖z - z₀‖ ≤ (α / 4) * (1 - ‖z₀‖)) :
    α / 2 ≤ ‖f z‖ := by
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hlt : ‖z - z₀‖ < (1 - ‖z₀‖) / 2 := by nlinarith
  have hdiff := norm_sub_le_two_div_one_sub_norm hR hf hbd hz₀ hlt
  have hbd_diff : ‖f z - f z₀‖ ≤ α / 2 := by
    calc ‖f z - f z₀‖ ≤ 2 / (1 - ‖z₀‖) * ‖z - z₀‖ := hdiff
      _ ≤ 2 / (1 - ‖z₀‖) * ((α / 4) * (1 - ‖z₀‖)) := by gcongr
      _ = α / 2 := by field_simp; ring
  have htri : ‖f z₀‖ - ‖f z‖ ≤ ‖f z - f z₀‖ := by
    have := norm_sub_norm_le (f z₀) (f z)
    rwa [norm_sub_rev] at this
  linarith

/-! ### Section 3: Dyadic Intervals and Carleson Cone-Sparsity Selection -/

/-- Dyadic interval on `ℝ` scaled to the unit circle (`len = 2π / 2^level`). -/
structure DyadicInt where
  /-- Dyadic scale level `n` (length is `2π / 2^n`). -/
  level : ℕ
  /-- Integer index `j` (left endpoint is `j * 2π / 2^level`). -/
  idx : ℤ
  deriving DecidableEq

namespace DyadicInt

/-- Length `2π / 2^level` of a dyadic interval. -/
def len (I : DyadicInt) : ℝ := 2 * π / (2 : ℝ) ^ I.level

/-- Left endpoint of `I`. -/
def left (I : DyadicInt) : ℝ := (I.idx : ℝ) * I.len

/-- Right endpoint of `I`. -/
def right (I : DyadicInt) : ℝ := ((I.idx + 1 : ℤ) : ℝ) * I.len

/-- Half-open interval `[I.left, I.right)`. -/
def toSet (I : DyadicInt) : Set ℝ := Ico I.left I.right

/-- Closed interval `[I.left, I.right]`. -/
def toIcc (I : DyadicInt) : Set ℝ := Icc I.left I.right

/-- Left dyadic child of `I`. -/
def leftChild (I : DyadicInt) : DyadicInt := ⟨I.level + 1, 2 * I.idx⟩

/-- Right dyadic child of `I`. -/
def rightChild (I : DyadicInt) : DyadicInt := ⟨I.level + 1, 2 * I.idx + 1⟩

/-- Unique dyadic interval at level `k` containing `θ`. -/
def ofPoint (k : ℕ) (θ : ℝ) : DyadicInt :=
  ⟨k, Int.floor (θ / (2 * π / (2 : ℝ) ^ k))⟩

lemma len_pos (I : DyadicInt) : 0 < I.len := by
  unfold len; positivity

@[simp] lemma right_sub_left (I : DyadicInt) : I.right - I.left = I.len := by
  unfold left right; push_cast; ring

@[simp] lemma leftChild_level (I : DyadicInt) : I.leftChild.level = I.level + 1 := rfl

@[simp] lemma rightChild_level (I : DyadicInt) : I.rightChild.level = I.level + 1 := rfl

lemma left_lt_right (I : DyadicInt) : I.left < I.right := by
  linarith [I.right_sub_left, I.len_pos]

lemma volume_toSet (I : DyadicInt) : volume I.toSet = ENNReal.ofReal I.len := by
  rw [toSet, Real.volume_Ico, right_sub_left]

lemma mem_ofPoint (k : ℕ) (θ : ℝ) : θ ∈ (ofPoint k θ).toSet := by
  unfold ofPoint toSet left right len
  have hlen : (0 : ℝ) < 2 * π / (2 : ℝ) ^ k := by positivity
  simp only [mem_Ico]
  constructor
  · exact (le_div_iff₀ hlen).mp (Int.floor_le _)
  · push_cast
    exact (div_lt_iff₀ hlen).mp (Int.lt_floor_add_one _)

lemma toSet_union_children (I : DyadicInt) :
    I.toSet = I.leftChild.toSet ∪ I.rightChild.toSet := by
  have hl1 : I.leftChild.left = I.left := by
    unfold left leftChild len; rw [pow_succ]; push_cast; ring
  have hr1 : I.leftChild.right = I.rightChild.left := by
    unfold left right leftChild rightChild len; push_cast; ring
  have hr2 : I.rightChild.right = I.right := by
    unfold right rightChild len; rw [pow_succ]; push_cast; ring
  have hle1 : I.left ≤ I.leftChild.right := by rw [← hl1]; exact I.leftChild.left_lt_right.le
  have hle2 : I.leftChild.right ≤ I.right := by
    rw [hr1, ← hr2]; exact I.rightChild.left_lt_right.le
  unfold toSet
  rw [hl1, ← hr1, hr2]
  exact (Set.Ico_union_Ico_eq_Ico hle1 hle2).symm

lemma disjoint_children (I : DyadicInt) : Disjoint I.leftChild.toSet I.rightChild.toSet := by
  have hr1 : I.leftChild.right = I.rightChild.left := by
    unfold left right leftChild rightChild len; push_cast; ring
  refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
  rw [toSet, mem_Ico] at h1 h2
  linarith [h1.2, h2.1]

/-- Dyadic nesting/disjointness: if `I.level ≤ J.level`, then either `J.toSet ⊆ I.toSet` or
`Disjoint I.toSet J.toSet`. -/
theorem dyadic_subset_or_disjoint {I J : DyadicInt} (hlev : I.level ≤ J.level) :
    J.toSet ⊆ I.toSet ∨ Disjoint I.toSet J.toSet := by
  set d := J.level - I.level
  have hpow : (2 : ℝ) ^ J.level = (2 : ℝ) ^ d * (2 : ℝ) ^ I.level := by
    rw [← pow_add, Nat.sub_add_cancel hlev]
  have hlen_eq : I.len = ((2 : ℤ) ^ d : ℝ) * J.len := by
    unfold len
    rw [hpow]
    push_cast
    have h1 : (2 : ℝ) ^ d ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ I.level ≠ 0 := by positivity
    field_simp [h1, h2]
  have hIl : I.left = ((I.idx * (2 : ℤ) ^ d : ℤ) : ℝ) * J.len := by
    unfold left; rw [hlen_eq]; push_cast; ring
  have hIr : I.right = (((I.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) * J.len := by
    unfold right; rw [hlen_eq]; push_cast; ring
  have hJpos : 0 < J.len := J.len_pos
  by_cases h1 : I.idx * (2 : ℤ) ^ d ≤ J.idx ∧ J.idx < (I.idx + 1) * (2 : ℤ) ^ d
  · left
    intro x hx
    rw [toSet, mem_Ico] at hx ⊢
    rw [hIl, hIr]
    have hle1 : ((I.idx * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (J.idx : ℝ) := by exact_mod_cast h1.1
    have hle2 : ((J.idx + 1 : ℤ) : ℝ) ≤ (((I.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr h1.2)
    constructor
    · exact (mul_le_mul_of_nonneg_right hle1 hJpos.le).trans hx.1
    · exact hx.2.trans_le (mul_le_mul_of_nonneg_right hle2 hJpos.le)
  · right
    rw [Set.disjoint_left]
    intro x hxI hxJ
    rw [toSet, mem_Ico] at hxI hxJ
    rw [hIl, hIr] at hxI
    rcases not_and_or.mp h1 with hlt | hge
    · push Not at hlt
      have hle : ((J.idx + 1 : ℤ) : ℝ) ≤ ((I.idx * (2 : ℤ) ^ d : ℤ) : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hlt)
      have hJl : J.right ≤ ((I.idx * (2 : ℤ) ^ d : ℤ) : ℝ) * J.len :=
        mul_le_mul_of_nonneg_right hle hJpos.le
      linarith [hxI.1, hxJ.2]
    · push Not at hge
      have hle : (((I.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (J.idx : ℝ) := by exact_mod_cast hge
      have hIr_le : (((I.idx + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) * J.len ≤ J.left :=
        mul_le_mul_of_nonneg_right hle hJpos.le
      linarith [hxI.2, hxJ.1]

end DyadicInt

/-- **Carleson Cone-Sparsity Selection**: given a Carleson-packed finite family of dyadic intervals
`I : ι → DyadicInt` with constant `K > 0` and bad sets `B s` covering at most `1/4` of `I s`,
there exist escape angles `θ s ∈ (I s).toSet \ B s` such that EVERY dyadic interval `L` contains
at most `4 * K` selected angles from intervals `I s` with `(I s).level ≤ L.level` (`|I s| ≥ |L|`).
-/
theorem exists_carleson_coneSparse_points {ι : Type*}
    (S : Finset ι) (I : ι → DyadicInt) (B : ι → Set ℝ) {K : ℝ} (hK : 0 < K)
    (hpack : ∀ L : DyadicInt, ∀ T ⊆ S, (∀ t ∈ T, (I t).toSet ⊆ L.toSet) →
      ∑ t ∈ T, (I t).len ≤ K * L.len)
    (hbad : ∀ s ∈ S, volume (B s ∩ (I s).toSet) ≤ ENNReal.ofReal ((1 / 4) * (I s).len)) :
    ∃ θ : ι → ℝ,
      (∀ s ∈ S, θ s ∈ (I s).toSet ∧ θ s ∉ B s) ∧
      (∀ L : DyadicInt, ∀ T ⊆ S,
        (∀ s ∈ T, (I s).level ≤ L.level ∧ θ s ∈ L.toSet) → (T.card : ℝ) ≤ 4 * K) := by
  classical
  have hex : ∀ s ∈ S, ∃ x ∈ (I s).toSet, x ∉ B s ∧
      (((S.filter (fun t ↦ (I t).toSet ⊆ (I s).toSet)).filter
        (fun t ↦ x ∈ (I t).toSet)).card : ℝ) ≤ 4 * K := by
    intro s hs
    have hIs_pos : 0 < (I s).len := (I s).len_pos
    let Ts := S.filter (fun t ↦ (I t).toSet ⊆ (I s).toSet)
    let D : ℝ → ℝ≥0∞ := fun x ↦ ∑ t ∈ Ts, (I t).toSet.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
    have hD_eval : ∀ x, D x = ((Ts.filter (fun t ↦ x ∈ (I t).toSet)).card : ℝ≥0∞) := by
      intro x
      dsimp only [D]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : x ∈ (I t).toSet <;> simp [ht]
    have hD_int : ∫⁻ x, D x ≤ ENNReal.ofReal (K * (I s).len) := by
      dsimp only [D]
      rw [lintegral_finsetSum Ts (f := fun t x ↦ (I t).toSet.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
        (fun t _ ↦ measurable_const.indicator
          (show MeasurableSet (I t).toSet from measurableSet_Ico))]
      have hterm : ∀ t ∈ Ts, ∫⁻ x, (I t).toSet.indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
          ENNReal.ofReal (I t).len := fun t _ ↦ by
        rw [lintegral_indicator (show MeasurableSet (I t).toSet from measurableSet_Ico),
          setLIntegral_one, DyadicInt.volume_toSet]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
        (fun t _ ↦ (I t).len_pos.le)]
      exact ENNReal.ofReal_le_ofReal (hpack (I s) Ts (Finset.filter_subset _ _)
        fun t ht ↦ (Finset.mem_filter.mp ht).2)
    let As := {x ∈ (I s).toSet | ENNReal.ofReal (4 * K) < D x}
    have hAs_vol : volume As ≤ ENNReal.ofReal ((1 / 4) * (I s).len) := by
      have hmarkov : ENNReal.ofReal (4 * K) * volume As ≤ ∫⁻ x, D x := by
        calc ENNReal.ofReal (4 * K) * volume As
            = ∫⁻ _ in As, ENNReal.ofReal (4 * K) := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in As, D x := by
              refine lintegral_mono_ae ?_
              have hAs_meas : MeasurableSet As := by
                have hD_meas : Measurable D :=
                  Finset.measurable_sum _ fun t _ ↦
                    measurable_const.indicator
                      (show MeasurableSet (I t).toSet from measurableSet_Ico)
                exact measurableSet_Ico.inter (measurableSet_lt measurable_const hD_meas)
              filter_upwards [ae_restrict_mem hAs_meas] with x hx
              exact hx.2.le
          _ ≤ ∫⁻ x, D x := setLIntegral_le_lintegral As D
      have h1 : volume As * ENNReal.ofReal (4 * K) ≤ ENNReal.ofReal (K * (I s).len) := by
        rw [mul_comm]; exact hmarkov.trans hD_int
      have h4K_ne0 : ENNReal.ofReal (4 * K) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
      have h2 : volume As ≤ ENNReal.ofReal (K * (I s).len) / ENNReal.ofReal (4 * K) :=
        (ENNReal.le_div_iff_mul_le (.inl h4K_ne0) (.inl ENNReal.ofReal_ne_top)).mpr h1
      refine h2.trans ?_
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hKne : K ≠ 0 := hK.ne'
      have heq : K * (I s).len * (4 * K)⁻¹ = (1 / 4) * (I s).len := by field_simp [hKne]
      linarith
    have hunion : volume ((B s ∩ (I s).toSet) ∪ As) < volume (I s).toSet := by
      calc volume ((B s ∩ (I s).toSet) ∪ As)
          ≤ volume (B s ∩ (I s).toSet) + volume As := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((1 / 4) * (I s).len) + ENNReal.ofReal ((1 / 4) * (I s).len) :=
            add_le_add (hbad s hs) hAs_vol
        _ = ENNReal.ofReal ((1 / 2) * (I s).len) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
        _ < ENNReal.ofReal (I s).len :=
            (ENNReal.ofReal_lt_ofReal_iff hIs_pos).mpr (by linarith)
        _ = volume (I s).toSet := (I s).volume_toSet.symm
    have hne : ((I s).toSet \ ((B s ∩ (I s).toSet) ∪ As)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hunion.not_ge (measure_mono hempty)
    obtain ⟨x, hxI, hxnot⟩ := hne
    refine ⟨x, hxI, fun hxB ↦ hxnot (Or.inl ⟨hxB, hxI⟩), ?_⟩
    have hle_D : D x ≤ ENNReal.ofReal (4 * K) := by
      by_contra hgt
      push Not at hgt
      exact hxnot (Or.inr ⟨hxI, hgt⟩)
    rw [hD_eval] at hle_D
    have hnat : ((Ts.filter (fun t ↦ x ∈ (I t).toSet)).card : ℝ≥0∞) =
        ENNReal.ofReal ((Ts.filter (fun t ↦ x ∈ (I t).toSet)).card : ℝ) := by
      simp
    rw [hnat] at hle_D
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_D
  let θ : ι → ℝ := fun s ↦
    if hs : s ∈ S then Classical.choose (hex s hs) else 0
  have hθ_spec : ∀ s ∈ S, θ s ∈ (I s).toSet ∧ θ s ∉ B s ∧
      (((S.filter (fun t ↦ (I t).toSet ⊆ (I s).toSet)).filter
        (fun t ↦ θ s ∈ (I t).toSet)).card : ℝ) ≤ 4 * K := by
    intro s hs
    have hsp := Classical.choose_spec (hex s hs)
    simpa only [θ, hs, ↓reduceDIte] using hsp
  refine ⟨θ, fun s hs ↦ ⟨(hθ_spec s hs).1, (hθ_spec s hs).2.1⟩, fun L T hTS hT ↦ ?_⟩
  by_cases hTne : T.Nonempty
  · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image T (fun s ↦ (I s).level) hTne
    have hs₀_S : s₀ ∈ S := hTS hs₀_mem
    have hs₀_lev : (I s₀).level ≤ L.level := (hT s₀ hs₀_mem).1
    have hs₀_L : θ s₀ ∈ L.toSet := (hT s₀ hs₀_mem).2
    have hsub : T ⊆ (S.filter (fun t ↦ (I t).toSet ⊆ (I s₀).toSet)).filter
        (fun t ↦ θ s₀ ∈ (I t).toSet) := by
      intro t ht
      have ht_S : t ∈ S := hTS ht
      have ht_lev : (I t).level ≤ L.level := (hT t ht).1
      have ht_L : θ t ∈ L.toSet := (hT t ht).2
      have hL_sub_t : L.toSet ⊆ (I t).toSet := by
        rcases DyadicInt.dyadic_subset_or_disjoint ht_lev with hsub | hdisj
        · exact hsub
        · exfalso; exact Set.disjoint_left.mp hdisj (hθ_spec t ht_S).1 ht_L
      have hs₀_in_t : θ s₀ ∈ (I t).toSet := hL_sub_t hs₀_L
      have ht_sub_s₀ : (I t).toSet ⊆ (I s₀).toSet := by
        rcases DyadicInt.dyadic_subset_or_disjoint (hs₀_min t ht) with hsub | hdisj
        · exact hsub
        · exfalso; exact Set.disjoint_left.mp hdisj (hθ_spec s₀ hs₀_S).1 hs₀_in_t
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht_S, ht_sub_s₀⟩, hs₀_in_t⟩
    have hcard : (T.card : ℝ) ≤
        (((S.filter (fun t ↦ (I t).toSet ⊆ (I s₀).toSet)).filter
          (fun t ↦ θ s₀ ∈ (I t).toSet)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hθ_spec s₀ hs₀_S).2.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Section 4: Angular Shifts and Poisson Kernel Comparison -/

/-- Three-shift offsets `{-2π, 0, +2π}` used to eliminate `2π`-wraparound. -/
def shiftVal (m : Fin 3) : ℝ := (((m : ℤ) - 1 : ℤ) : ℝ) * (2 * π)

lemma polar_add_shiftVal (r θ : ℝ) (m : Fin 3) :
    polar r (θ + shiftVal m) = polar r θ :=
  polar_add_int_mul_two_pi r θ ((m : ℤ) - 1)

lemma exists_shift_abs_le_pi {x : ℝ} (hx : |x| < 3 * π) :
    ∃ m : Fin 3, |x + shiftVal m| ≤ π := by
  by_cases h1 : |x| ≤ π
  · refine ⟨1, ?_⟩
    have hv : shiftVal (1 : Fin 3) = 0 := by unfold shiftVal; norm_num
    simpa [hv] using h1
  · rcases le_or_gt 0 x with hx0 | hx0
    · refine ⟨0, ?_⟩
      rw [abs_of_nonneg hx0] at h1 hx
      have hv : shiftVal (0 : Fin 3) = -(2 * π) := by unfold shiftVal; norm_num
      rw [hv, abs_le]; constructor <;> linarith
    · refine ⟨2, ?_⟩
      rw [abs_of_neg hx0] at h1 hx
      have hv : shiftVal (2 : Fin 3) = 2 * π := by unfold shiftVal; norm_num
      rw [hv, abs_le]; constructor <;> linarith

lemma norm_cexp_I_sub_one_ge_third {x y : ℝ} (hx : |x| ≤ π) (hy : |y| ≤ (1 / 4) * |x|) :
    (1 / 3) * |x| ≤ ‖Complex.exp (((x - y : ℝ) : ℂ) * I) - 1‖ := by
  have hlo : (3 / 4) * |x| ≤ |x - y| := by
    have h1 := abs_sub_abs_le_abs_sub x y
    linarith
  have hhi : |x - y| ≤ (5 / 4) * π := by
    have h1 := abs_sub x y
    linarith
  by_cases hpi : |x - y| ≤ π
  · calc (1 / 3) * |x| ≤ (1 / 2) * ((3 / 4) * |x|) := by linarith [abs_nonneg x]
      _ ≤ (1 / 2) * |x - y| := by linarith
      _ ≤ ‖Complex.exp (((x - y : ℝ) : ℂ) * I) - 1‖ := half_abs_le_norm_cexp_I_sub_one hpi
  · push Not at hpi
    have hwrap : ∃ s : ℝ, |s| ≤ π ∧ (3 / 4) * π ≤ |s| ∧
        Complex.exp (((x - y : ℝ) : ℂ) * I) = Complex.exp ((s : ℂ) * I) := by
      rcases le_or_gt 0 (x - y) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hpi hhi
        refine ⟨x - y - 2 * π, ?_, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [show ((x - y - 2 * π : ℝ) : ℂ) * I = ((x - y : ℝ) : ℂ) * I - 2 * π * I by
              push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · rw [abs_of_neg hneg] at hpi hhi
        refine ⟨x - y + 2 * π, ?_, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [show ((x - y + 2 * π : ℝ) : ℂ) * I = ((x - y : ℝ) : ℂ) * I + 2 * π * I by
              push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    obtain ⟨s, hs_le, hs_ge, hexp⟩ := hwrap
    rw [hexp]
    calc (1 / 3) * |x| ≤ (1 / 3) * π := by linarith
      _ ≤ (1 / 2) * ((3 / 4) * π) := by linarith [Real.pi_pos]
      _ ≤ (1 / 2) * |s| := by linarith
      _ ≤ ‖Complex.exp ((s : ℂ) * I) - 1‖ := half_abs_le_norm_cexp_I_sub_one hs_le

/-- Pointwise comparison of the far outer Poisson kernel when `8 (1 - r₀) ≤ |φ - θ₀| ≤ π`. -/
lemma far_outer_poissonKernel_le {r₀ r θ₀ θ φ : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hr_r₀ : r₀ ≤ r) (hr1 : r < 1)
    (hθ : |θ - θ₀| ≤ 2 * (1 - r₀))
    (hge : 8 * (1 - r₀) ≤ |φ - θ₀|) (hle_pi : |φ - θ₀| ≤ π) :
    poissonKernel 0 (polar r θ) (polar 1 φ) ≤
      162 * poissonKernel 0 (polar r₀ θ₀) (polar 1 φ) := by
  have hr_nn : 0 ≤ r := by linarith
  have hch : (1 / 2) * |φ - θ₀| ≤ ‖polar 1 φ - polar 1 θ₀‖ := by
    have h1 : ‖polar 1 φ - polar 1 θ₀‖ = ‖Complex.exp (((φ - θ₀ : ℝ) : ℂ) * I) - 1‖ := by
      have hsq := norm_polar_sub_sq 1 1 φ θ₀
      simp only [sub_self, zero_pow two_ne_zero, zero_add, mul_one, one_mul] at hsq
      nlinarith [norm_nonneg (polar 1 φ - polar 1 θ₀),
        norm_nonneg (Complex.exp (((φ - θ₀ : ℝ) : ℂ) * I) - 1)]
    rw [h1]
    exact half_abs_le_norm_cexp_I_sub_one hle_pi
  have hz_θ₀ : ‖polar r θ - polar 1 θ₀‖ ≤ 3 * (1 - r₀) := by
    have := norm_polar_sub_le hr_nn hr1.le zero_le_one le_rfl θ θ₀
    rw [abs_of_nonpos (by linarith : r - 1 ≤ 0)] at this
    linarith
  have hdist_z : (1 / 8) * |φ - θ₀| ≤ ‖polar 1 φ - polar r θ‖ := by
    have htri : ‖polar 1 φ - polar 1 θ₀‖ ≤
        ‖polar 1 φ - polar r θ‖ + ‖polar r θ - polar 1 θ₀‖ := by
      calc ‖polar 1 φ - polar 1 θ₀‖ =
            ‖(polar 1 φ - polar r θ) + (polar r θ - polar 1 θ₀)‖ := by ring_nf
        _ ≤ ‖polar 1 φ - polar r θ‖ + ‖polar r θ - polar 1 θ₀‖ := norm_add_le _ _
    linarith
  have hdist_z₀ : ‖polar 1 φ - polar r₀ θ₀‖ ≤ (9 / 8) * |φ - θ₀| := by
    have := norm_polar_sub_le zero_le_one le_rfl hr₀0 hr₀1.le φ θ₀
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - r₀)] at this
    linarith
  have h9 : ‖polar 1 φ - polar r₀ θ₀‖ ≤ 9 * ‖polar 1 φ - polar r θ‖ := by linarith
  have hdz_pos : 0 < ‖polar 1 φ - polar r θ‖ ^ 2 :=
    sq_pos_of_pos (by linarith [abs_nonneg (φ - θ₀)])
  have hdz₀_pos : 0 < ‖polar 1 φ - polar r₀ θ₀‖ ^ 2 := by
    have hne_z : polar 1 φ - polar r₀ θ₀ ≠ 0 := by
      intro h0
      have := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_polar zero_le_one, norm_polar hr₀0] at this; linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne_z)
  rw [poissonKernel_def, poissonKernel_def]
  simp only [sub_zero, norm_polar zero_le_one, norm_polar hr_nn, norm_polar hr₀0, one_pow]
  have hnum : 1 - r ^ 2 ≤ 2 * (1 - r₀ ^ 2) := by nlinarith
  have hsq9 : ‖polar 1 φ - polar r₀ θ₀‖ ^ 2 ≤ 81 * ‖polar 1 φ - polar r θ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h9 2
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ hdz_pos hdz₀_pos]
  calc (1 - r ^ 2) * ‖polar 1 φ - polar r₀ θ₀‖ ^ 2
      ≤ (2 * (1 - r₀ ^ 2)) * (81 * ‖polar 1 φ - polar r θ‖ ^ 2) :=
        mul_le_mul hnum hsq9 (sq_nonneg _) (by nlinarith)
    _ = 162 * (1 - r₀ ^ 2) * ‖polar 1 φ - polar r θ‖ ^ 2 := by ring

/-- Pointwise bound of the near outer Poisson kernel by the 3-shifted 1D Poisson kernel. -/
lemma near_outer_poissonKernel_le {α r θ φ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr_α : α / 16 ≤ r) (hr1 : r < 1)
    (habs : |φ - θ| < 3 * π) :
    poissonKernel 0 (polar r θ) (polar 1 φ) ≤
      (128 / α) * (poisson1D (1 - r) θ φ +
        poisson1D (1 - r) θ (φ + 2 * π) + poisson1D (1 - r) θ (φ - 2 * π)) := by
  have hr_nn : 0 ≤ r := by linarith
  have hy_pos : 0 < 1 - r := by linarith
  obtain ⟨m, hm⟩ := exists_shift_abs_le_pi habs
  have hden : (α / 64) * ((θ - (φ + shiftVal m)) ^ 2 + (1 - r) ^ 2) ≤
      ‖polar 1 φ - polar r θ‖ ^ 2 := by
    rw [← polar_add_shiftVal 1 φ m, norm_polar_sub_sq]
    have hch := half_abs_le_norm_cexp_I_sub_one hm
    have hch2 : (1 / 4) * (φ + shiftVal m - θ) ^ 2 ≤
        ‖Complex.exp (((φ + shiftVal m - θ : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hch 2
      rw [mul_pow, sq_abs] at h1
      have heq : φ + shiftVal m - θ = φ - θ + shiftVal m := by ring
      rw [heq]; linarith
    have hsq_sym : (φ + shiftVal m - θ) ^ 2 = (θ - (φ + shiftVal m)) ^ 2 := by ring
    rw [hsq_sym] at hch2
    have hprod : (α / 64) * (θ - (φ + shiftVal m)) ^ 2 ≤
        1 * r * ‖Complex.exp (((φ + shiftVal m - θ : ℝ) : ℂ) * I) - 1‖ ^ 2 := by
      calc (α / 64) * (θ - (φ + shiftVal m)) ^ 2
          = (α / 16) * ((1 / 4) * (θ - (φ + shiftVal m)) ^ 2) := by ring
        _ ≤ r * ‖Complex.exp (((φ + shiftVal m - θ : ℝ) : ℂ) * I) - 1‖ ^ 2 :=
            mul_le_mul hr_α hch2 (by positivity) hr_nn
        _ = 1 * r * ‖Complex.exp (((φ + shiftVal m - θ : ℝ) : ℂ) * I) - 1‖ ^ 2 := by ring
    nlinarith [sq_nonneg (1 - r)]
  have hker_m : poissonKernel 0 (polar r θ) (polar 1 φ) ≤
      (128 / α) * poisson1D (1 - r) θ (φ + shiftVal m) := by
    rw [poissonKernel_def, poisson1D]
    simp only [sub_zero, norm_polar zero_le_one, norm_polar hr_nn, one_pow]
    have hden_pos : 0 < (α / 64) * ((θ - (φ + shiftVal m)) ^ 2 + (1 - r) ^ 2) := by positivity
    have hnorm_pos : 0 < ‖polar 1 φ - polar r θ‖ ^ 2 := lt_of_lt_of_le hden_pos hden
    have hnum : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    calc (1 - r ^ 2) / ‖polar 1 φ - polar r θ‖ ^ 2
        ≤ (2 * (1 - r)) / ((α / 64) * ((θ - (φ + shiftVal m)) ^ 2 + (1 - r) ^ 2)) := by
          calc (1 - r ^ 2) / ‖polar 1 φ - polar r θ‖ ^ 2
              ≤ (2 * (1 - r)) / ‖polar 1 φ - polar r θ‖ ^ 2 :=
                div_le_div_of_nonneg_right hnum hnorm_pos.le
            _ ≤ (2 * (1 - r)) / ((α / 64) * ((θ - (φ + shiftVal m)) ^ 2 + (1 - r) ^ 2)) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (128 / α) * ((1 - r) / ((θ - (φ + shiftVal m)) ^ 2 + (1 - r) ^ 2)) := by
          have hαne : α ≠ 0 := hα0.ne'
          field_simp [hαne]; ring
  refine hker_m.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hp0 := poisson1D_nonneg hy_pos.le θ φ
  have hp1 := poisson1D_nonneg hy_pos.le θ (φ + 2 * π)
  have hp2 := poisson1D_nonneg hy_pos.le θ (φ - 2 * π)
  fin_cases m <;> dsimp only
  · have hv : φ + shiftVal ⟨0, by omega⟩ = φ - 2 * π := by unfold shiftVal; norm_num; ring
    rw [hv]; linarith
  · have hv : φ + shiftVal ⟨1, by omega⟩ = φ := by unfold shiftVal; norm_num
    rw [hv]; linarith
  · have hv : φ + shiftVal ⟨2, by omega⟩ = φ + 2 * π := by unfold shiftVal; norm_num
    rw [hv]; linarith

end Complex.WickDyadic
