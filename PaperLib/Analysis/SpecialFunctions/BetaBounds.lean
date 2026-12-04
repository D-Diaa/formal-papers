/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Three-Term Beta Ratio Identity and Bhayo--Sándor Rational Bounds

This module establishes the three-term Beta ratio identity and the Bhayo--Sándor (2015) rational
two-sided bounds for Euler's real Beta function `ProbabilityTheory.beta`:

1. **Three-term Beta ratio identity** (`ProbabilityTheory.beta_add_sub_eq_mul_div`): for `0 < x`,
   `x < b + 1`, and `0 < y`,
   `beta (x + y) (b + 1 - x) = beta x (b + 1 - x) * beta y (b + 1) / beta x y`.
2. **Integral-defect Bhayo--Sándor bounds**: integrating the sign-definite defect
   `(t ^ (x - 1) - 1) * ((1 - t) ^ (y - 1) - 1)` on `[0, 1]` yields
   `ProbabilityTheory.beta_sub_add_sub_mul_div_eq_integral`, implying
   `(x + y - x * y) / (x * y) ≤ beta x y` on `(0, 1] × (0, 1]` and
   `beta x y ≤ (x + y - x * y) / (x * y)` on `(0, 1] × (1, ∞)`.
3. **Euler-product Bhayo--Sándor bounds**: using the truncated Euler product
   `∏ j ∈ Finset.Icc 1 N, (1 + x * y / (j * (x + y + j)))` together with
   `Real.GammaSeq_tendsto_Gamma`, second-derivative concavity comparison on `[0, 1]`, and
   first-derivative antitonicity on `[1, ∞)`, we obtain
   `beta x y ≤ (x + y) / (x * y * (1 + x * y))` on `(0, 1] × (0, 1]` and
   `(x + y) / (x * y * (1 + x * y)) ≤ beta x y` on `(0, 1] × (1, ∞)`.
4. **Combined brackets and concrete sharpness witnesses**: unified two-sided bounds on both
   regimes, exact evaluations and strict non-degeneracy at `(1 / 2, 1 / 2)` and `(1 / 2, 2)`,
   the `(2, 2)` counterexample showing sharpness of `x ≤ 1` (`beta 2 2 = 1 / 6 < 1 / 5`), and a
   concrete instance of the three-term ratio identity.

## Main declarations

* `ProbabilityTheory.beta_add_sub_eq_mul_div`: three-term Beta ratio identity.
* `ProbabilityTheory.beta_sub_add_sub_mul_div_eq_integral`: integral defect representation of
  `beta x y - (x + y - x * y) / (x * y)`.
* `ProbabilityTheory.beta_ge_add_sub_mul_div`: lower bound `(x + y - x * y) / (x * y) ≤ beta x y`
  for `0 < x ≤ 1`, `0 < y ≤ 1`.
* `ProbabilityTheory.beta_le_add_sub_mul_div`: upper bound `beta x y ≤ (x + y - x * y) / (x * y)`
  for `0 < x ≤ 1`, `1 < y`.
* `ProbabilityTheory.beta_le_add_div_mul_one_add_mul`: upper bound
  `beta x y ≤ (x + y) / (x * y * (1 + x * y))` for `0 < x ≤ 1`, `0 < y ≤ 1`.
* `ProbabilityTheory.beta_ge_add_div_mul_one_add_mul`: lower bound
  `(x + y) / (x * y * (1 + x * y)) ≤ beta x y` for `0 < x ≤ 1`, `1 < y`.
* `ProbabilityTheory.beta_bounds_of_le_one`, `ProbabilityTheory.beta_bounds_of_one_lt`: combined
  Bhayo--Sándor two-sided rational brackets.
* `ProbabilityTheory.beta_one_half_one_half_bounds`,
  `ProbabilityTheory.beta_one_half_two`, `ProbabilityTheory.beta_one_half_two_bounds`,
  `ProbabilityTheory.beta_one_half_two_sharpness`, `ProbabilityTheory.beta_two_two`,
  `ProbabilityTheory.beta_two_two_sharpness`, `ProbabilityTheory.beta_add_sub_witness`: concrete
  evaluations, strict brackets, and sharpness witnesses.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace ProbabilityTheory

/-! ### Three-term Beta ratio identity -/

section ThreeTermIdentity

/-- **Three-term Beta ratio identity**: for `0 < x`, `x < b + 1`, and `0 < y`,
`beta (x + y) (b + 1 - x) = beta x (b + 1 - x) * beta y (b + 1) / beta x y`. -/
theorem beta_add_sub_eq_mul_div {x y b : ℝ} (hx : 0 < x) (hxb : x < b + 1) (hy : 0 < y) :
    beta (x + y) (b + 1 - x) = beta x (b + 1 - x) * beta y (b + 1) / beta x y := by
  have hG : ∀ {u : ℝ}, 0 < u → Real.Gamma u ≠ 0 := fun hu ↦ (Real.Gamma_pos_of_pos hu).ne'
  rw [beta, beta, beta, beta,
    show x + y + (b + 1 - x) = y + (b + 1) by ring,
    show x + (b + 1 - x) = b + 1 by ring]
  field_simp [hG hx, hG hy, hG (sub_pos.mpr hxb), hG (by linarith : 0 < b + 1),
    hG (add_pos hx hy), hG (by linarith : 0 < y + (b + 1))]

end ThreeTermIdentity

/-! ### Integral-defect Bhayo--Sándor bounds -/

section IntegralBounds

/-- **Beta defect integral**: for `0 < x` and `0 < y`, integrating
`(t ^ (x - 1) - 1) * ((1 - t) ^ (y - 1) - 1)` over `[0, 1]` evaluates to
`beta x y - (x + y - x * y) / (x * y)`. -/
theorem beta_sub_add_sub_mul_div_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..1, (t ^ (x - 1) - 1) * ((1 - t) ^ (y - 1) - 1) =
      beta x y - (x + y - x * y) / (x * y) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hxy_int := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hx hy hzero hone
  have hx_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (x - 1)) volume 0 1 := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hx one_pos hzero hone
  have hy_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (y - 1)) volume 0 1 := by
    simpa only [sub_self, Real.rpow_zero, one_mul] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow one_pos hy hzero hone
  have h1_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hexpand :
      (fun t : ℝ ↦ (t ^ (x - 1) - 1) * ((1 - t) ^ (y - 1) - 1)) =
        fun t : ℝ ↦ (t ^ (x - 1) * (1 - t) ^ (y - 1) - t ^ (x - 1)) -
          ((1 - t) ^ (y - 1) - 1) := by ext t; ring
  have hx_val : ∫ t in (0 : ℝ)..1, t ^ (x - 1) = 1 / x := by
    simpa only [sub_self, Real.rpow_zero, mul_one, beta_one_right hx] using
      TauCeti.integral_rpow_mul_one_sub_rpow hx one_pos
  have hy_val : ∫ t in (0 : ℝ)..1, (1 - t) ^ (y - 1) = 1 / y := by
    simpa only [sub_self, Real.rpow_zero, one_mul, beta_one_left hy] using
      TauCeti.integral_rpow_mul_one_sub_rpow one_pos hy
  rw [hexpand,
    intervalIntegral.integral_sub (hxy_int.sub hx_int) (hy_int.sub h1_int),
    intervalIntegral.integral_sub hxy_int hx_int,
    intervalIntegral.integral_sub hy_int h1_int,
    TauCeti.integral_rpow_mul_one_sub_rpow hx hy, hx_val, hy_val,
    intervalIntegral.integral_const, sub_zero, one_smul]
  field_simp
  ring

/-- **Bhayo--Sándor lower bound on `(0, 1] × (0, 1]`**: for `0 < x ≤ 1` and `0 < y ≤ 1`,
`(x + y - x * y) / (x * y) ≤ beta x y`. -/
theorem beta_ge_add_sub_mul_div {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (x + y - x * y) / (x * y) ≤ beta x y := by
  rw [← sub_nonneg, ← beta_sub_add_sub_mul_div_eq_integral hx0 hy0]
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  have h1 : 0 ≤ t ^ (x - 1) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (sub_nonpos.mpr hx1))
  have h2 : 0 ≤ (1 - t) ^ (y - 1) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr ht1)
      (sub_le_self 1 ht0.le) (sub_nonpos.mpr hy1))
  exact mul_nonneg h1 h2

/-- **Bhayo--Sándor upper bound on `(0, 1] × (1, ∞)`**: for `0 < x ≤ 1` and `1 < y`,
`beta x y ≤ (x + y - x * y) / (x * y)`. -/
theorem beta_le_add_sub_mul_div {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy1 : 1 < y) :
    beta x y ≤ (x + y - x * y) / (x * y) := by
  have hy0 : 0 < y := zero_lt_one.trans hy1
  rw [← sub_nonpos, ← beta_sub_add_sub_mul_div_eq_integral hx0 hy0, ← neg_nonneg,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  have h1 : 0 ≤ t ^ (x - 1) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (sub_nonpos.mpr hx1))
  have h2 : (1 - t) ^ (y - 1) - 1 ≤ 0 :=
    sub_nonpos.mpr (Real.rpow_le_one (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le)
      (sub_nonneg.mpr hy1.le))
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1 h2)

end IntegralBounds

/-! ### Euler-product Bhayo--Sándor bounds -/

section ProductBounds

private noncomputable def betaEulerProd (x y : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 N, (1 + x * y / ((j : ℝ) * (x + y + j)))

private noncomputable def betaEulerLog (x : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  Real.log (betaEulerProd x y N) - Real.log (1 + x * y)

private noncomputable def betaEulerLogSum (x : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 N,
    (Real.log (x + j) + Real.log (y + j) - Real.log j - Real.log (x + y + j))) -
    Real.log (1 + x * y)

private noncomputable def betaEulerDeriv1 (x : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 N, ((y + j)⁻¹ - (x + y + j)⁻¹)) - x / (1 + x * y)

private noncomputable def betaEulerDeriv2 (x : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 N, (-((y + j) ^ 2)⁻¹ + ((x + y + j) ^ 2)⁻¹)) +
    x ^ 2 / (1 + x * y) ^ 2

private lemma betaEulerProd_factor_eq {x y : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hden : x + y + j ≠ 0) :
    1 + x * y / ((j : ℝ) * (x + y + j)) =
      (x + j) * (y + j) / ((j : ℝ) * (x + y + j)) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma betaEulerProd_eq_prod_ratio {x y : ℝ} {N : ℕ}
    (hden : ∀ j ∈ Finset.Icc 1 N, x + y + j ≠ 0) :
    betaEulerProd x y N =
      ∏ j ∈ Finset.Icc 1 N, ((x + j) * (y + j) / ((j : ℝ) * (x + y + j))) :=
  Finset.prod_congr rfl fun j hj ↦
    betaEulerProd_factor_eq (Finset.mem_Icc.mp hj).1 (hden j hj)

private lemma insert_Icc_add_one (N : ℕ) :
    insert (N + 1) (Finset.Icc 1 N) = Finset.Icc 1 (N + 1) := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma prod_range_add_eq_mul_prod_Icc (s : ℝ) (N : ℕ) :
    ∏ j ∈ Finset.range (N + 1), (s + j) = s * ∏ j ∈ Finset.Icc 1 N, (s + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [Finset.prod_range_succ, ih, ← insert_Icc_add_one N, Finset.prod_insert hmem]
    ring

private lemma prod_Icc_natCast_eq_factorial (N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, (j : ℝ) = (N ! : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [← insert_Icc_add_one N, Finset.prod_insert hmem, ih, Nat.factorial_succ, Nat.cast_mul]

private lemma mul_betaEulerProd_eq_gammaSeq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {N : ℕ} (hN : 1 ≤ N) :
    x * y / (x + y) * betaEulerProd x y N =
      Real.GammaSeq (x + y) N / (Real.GammaSeq x N * Real.GammaSeq y N) := by
  have hden : ∀ j ∈ Finset.Icc 1 N, x + y + j ≠ 0 := fun j _ ↦ by positivity
  rw [betaEulerProd_eq_prod_ratio hden]
  simp only [Real.GammaSeq, prod_range_add_eq_mul_prod_Icc]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpn : ∏ j ∈ Finset.Icc 1 N, (j : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hpx : ∏ j ∈ Finset.Icc 1 N, (x + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hpy : ∏ j ∈ Finset.Icc 1 N, (y + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hpxy : ∏ j ∈ Finset.Icc 1 N, (x + y + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_Icc_natCast_eq_factorial, Real.rpow_add hN0 x y]
  field_simp [hpx, hpy, hpxy, hpn]

private lemma tendsto_betaEulerProd {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (betaEulerProd x y) atTop (𝓝 ((x + y) / (x * y * beta x y))) := by
  have hΓ : Real.Gamma x ≠ 0 ∧ Real.Gamma y ≠ 0 :=
    ⟨(Real.Gamma_pos_of_pos hx).ne', (Real.Gamma_pos_of_pos hy).ne'⟩
  have hlim_seq :
      Tendsto (fun N : ℕ ↦ Real.GammaSeq (x + y) N / (Real.GammaSeq x N * Real.GammaSeq y N))
        atTop (𝓝 (Real.Gamma (x + y) / (Real.Gamma x * Real.Gamma y))) :=
    (Real.GammaSeq_tendsto_Gamma (x + y)).div
      ((Real.GammaSeq_tendsto_Gamma x).mul (Real.GammaSeq_tendsto_Gamma y)) (mul_ne_zero hΓ.1 hΓ.2)
  have hlim_mul := hlim_seq.congr' (by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (mul_betaEulerProd_eq_gammaSeq_div hx hy hN).symm)
  have hscaled := hlim_mul.const_mul ((x + y) / (x * y))
  have hlim_eq :
      (x + y) / (x * y) * (Real.Gamma (x + y) / (Real.Gamma x * Real.Gamma y)) =
        (x + y) / (x * y * beta x y) := by rw [beta]; field_simp
  rw [hlim_eq] at hscaled
  exact hscaled.congr fun N ↦ by field_simp

private lemma betaEulerProd_one_div {x : ℝ} (hx : 0 < x) (N : ℕ) :
    betaEulerProd x 1 N / (1 + x) = ((N : ℝ) + 1) / (N + 1 + x) := by
  induction N with
  | zero => simp [betaEulerProd]
  | succ N ih =>
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h1x : (N : ℝ) + 1 + x ≠ 0 := by positivity
    have h2x : (N : ℝ) + 2 + x ≠ 0 := by positivity
    have hfac : 1 + x * 1 / (((N + 1 : ℕ) : ℝ) * (x + 1 + (N + 1 : ℕ))) =
        ((N : ℝ) + 2) * (N + 1 + x) / (((N : ℝ) + 1) * (N + 2 + x)) := by
      push_cast; field_simp; ring
    rw [betaEulerProd, ← insert_Icc_add_one N, Finset.prod_insert (by simp)]
    change (1 + x * 1 / (((N + 1 : ℕ) : ℝ) * (x + 1 + (N + 1 : ℕ)))) *
        betaEulerProd x 1 N / (1 + x) = _
    rw [mul_div_assoc, ih, hfac]; push_cast; field_simp; ring

private lemma betaEulerProd_pos_of_gt {x y : ℝ} (hx0 : 0 < x) (hy : -1 / 2 < y)
    (N : ℕ) : 0 < betaEulerProd x y N := by
  rw [betaEulerProd_eq_prod_ratio (fun j hj ↦ by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1; linarith)]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma one_add_mul_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : -1 / 2 < y) :
    0 < 1 + x * y := by nlinarith

private lemma betaEulerLog_zero (x : ℝ) (N : ℕ) : betaEulerLog x N 0 = 0 := by
  simp [betaEulerLog, betaEulerProd]

private lemma betaEulerLog_one {x : ℝ} (hx0 : 0 < x) (N : ℕ) :
    betaEulerLog x N 1 = Real.log (((N : ℝ) + 1) / (N + 1 + x)) := by
  have hp : 0 < betaEulerProd x 1 N := betaEulerProd_pos_of_gt hx0 (by norm_num) N
  rw [betaEulerLog, mul_one, ← Real.log_div hp.ne' (by linarith : (1 + x) ≠ 0),
    betaEulerProd_one_div hx0 N]

private lemma tendsto_betaEulerLog_one {x : ℝ} (hx0 : 0 < x) :
    Tendsto (fun N : ℕ ↦ betaEulerLog x N 1) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N + 1 + x)) atTop (𝓝 1) := by
    have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) + x / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hN)
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun N ↦ ?_
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hNx : (N : ℝ) + 1 + x ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  rw [Real.log_one] at hlog
  exact hlog.congr fun N ↦ (betaEulerLog_one hx0 N).symm

private lemma betaEulerLog_eq_sum {x y : ℝ} (hx0 : 0 < x) (hy : -1 / 2 < y)
    (N : ℕ) : betaEulerLog x N y = betaEulerLogSum x N y := by
  have hden : ∀ j ∈ Finset.Icc 1 N, x + y + j ≠ 0 := fun j hj ↦ by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1; linarith
  have hterm : ∀ j ∈ Finset.Icc 1 N, (x + j) * (y + j) / ((j : ℝ) * (x + y + j)) ≠ 0 := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
    exact div_ne_zero (mul_ne_zero (by linarith) (by linarith))
      (mul_ne_zero (by linarith) (by linarith))
  rw [betaEulerLog, betaEulerLogSum, betaEulerProd_eq_prod_ratio hden, Real.log_prod hterm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  rw [Real.log_div (mul_ne_zero (by linarith) (by linarith))
    (mul_ne_zero (by linarith) (by linarith)),
    Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by linarith)]
  ring

private lemma hasDerivAt_betaEulerLog {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : -1 / 2 < y)
    (N : ℕ) : HasDerivAt (betaEulerLog x N) (betaEulerDeriv1 x N y) y := by
  have hev : betaEulerLog x N =ᶠ[𝓝 y] betaEulerLogSum x N := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    exact betaEulerLog_eq_sum hx0 ht N
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 N,
          (Real.log (x + j) + Real.log (t + j) - Real.log j - Real.log (x + t + j)))
        (∑ j ∈ Finset.Icc 1 N, ((y + j)⁻¹ - (x + y + j)⁻¹)) y := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + j)) (1 * (y + j)⁻¹) y :=
      ((hasDerivAt_id' y).add_const (j : ℝ)).log (by linarith)
    have h4 : HasDerivAt (fun t : ℝ ↦ Real.log (x + t + j)) (1 * (x + y + j)⁻¹) y :=
      (((hasDerivAt_id' y).const_add x).add_const (j : ℝ)).log (by linarith)
    convert (((hasDerivAt_const y _).add h2).sub (hasDerivAt_const y _)).sub h4 using 1
    ring
  have htail : HasDerivAt (fun t : ℝ ↦ Real.log (1 + x * t)) (x / (1 + x * y)) y := by
    have hin : HasDerivAt (fun t : ℝ ↦ 1 + x * t) x y := by
      simpa using ((hasDerivAt_id' y).const_mul x).const_add 1
    convert hin.log (one_add_mul_pos hx0 hx1 hy).ne' using 1
  exact hsum.sub htail

private lemma hasDerivAt_betaEulerDeriv1 {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : -1 / 2 < y)
    (N : ℕ) : HasDerivAt (betaEulerDeriv1 x N) (betaEulerDeriv2 x N y) y := by
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 N, ((t + j)⁻¹ - (x + t + j)⁻¹))
        (∑ j ∈ Finset.Icc 1 N, (-((y + j) ^ 2)⁻¹ + ((x + y + j) ^ 2)⁻¹)) y := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + j)⁻¹) (-1 / (y + j) ^ 2) y :=
      ((hasDerivAt_id' y).add_const (j : ℝ)).fun_inv (by linarith)
    have h2 : HasDerivAt (fun t : ℝ ↦ (x + t + j)⁻¹) (-1 / (x + y + j) ^ 2) y :=
      (((hasDerivAt_id' y).const_add x).add_const (j : ℝ)).fun_inv (by linarith)
    convert h1.sub h2 using 1
    ring
  have htail :
      HasDerivAt (fun t : ℝ ↦ x / (1 + x * t)) (-(x ^ 2 / (1 + x * y) ^ 2)) y := by
    have hin : HasDerivAt (fun t : ℝ ↦ 1 + x * t) x y := by
      simpa using ((hasDerivAt_id' y).const_mul x).const_add 1
    convert (hasDerivAt_const y x).div hin (one_add_mul_pos hx0 hx1 hy).ne' using 1
    ring
  change HasDerivAt
      (fun t : ℝ ↦ (∑ j ∈ Finset.Icc 1 N, ((t + j)⁻¹ - (x + t + j)⁻¹)) - x / (1 + x * t))
      (betaEulerDeriv2 x N y) y
  convert hsum.sub htail using 1
  simp [betaEulerDeriv2, sub_neg_eq_add]

private lemma sum_Icc_inv_sub_inv_succ (a : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, ((a + j)⁻¹ - (a + ((j + 1 : ℕ) : ℝ))⁻¹) =
      (a + 1)⁻¹ - (a + ((N + 1 : ℕ) : ℝ))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [← insert_Icc_add_one N, Finset.sum_insert hmem, ih]
    ring

private lemma sum_Icc_inv_sq_sub_inv_sq_succ (a : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (((a + j) ^ 2)⁻¹ - ((a + ((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹) =
      ((a + 1) ^ 2)⁻¹ - ((a + ((N + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [← insert_Icc_add_one N, Finset.sum_insert hmem, ih]
    ring

private lemma inv_sub_inv_add_eq (a b : ℝ) (ha : a ≠ 0) (hab : a + b ≠ 0) :
    a⁻¹ - (a + b)⁻¹ = b / (a * (a + b)) := by
  field_simp
  ring

private lemma inv_sq_sub_inv_sq_add_eq (a b : ℝ) (ha : a ≠ 0) (hab : a + b ≠ 0) :
    (a ^ 2)⁻¹ - ((a + b) ^ 2)⁻¹ = b * (2 * a + b) / (a ^ 2 * (a + b) ^ 2) := by
  field_simp
  ring

private lemma neg_half_lt_mul {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : -1 / 2 < y) :
    -1 / 2 < x * y := by
  rcases le_total 0 y with hy0 | hy0
  · linarith [mul_nonneg hx0.le hy0]
  · nlinarith

private lemma betaEulerDeriv1_eq_telescoped {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy : -1 / 2 < y) (N : ℕ) :
    betaEulerDeriv1 x N y =
      (∑ j ∈ Finset.Icc 1 N,
        (x / ((j + y) * (j + x + y)) - x / ((j + x * y) * (j + x * y + 1)))) -
        x / (N + 1 + x * y) := by
  have htele := congrArg (x * ·) (sum_Icc_inv_sub_inv_succ (x * y) N)
  have hN1 : x * y + ((N + 1 : ℕ) : ℝ) = N + 1 + x * y := by push_cast; ring
  rw [Finset.mul_sum, hN1] at htele
  have htel' : x / (1 + x * y) =
      (∑ j ∈ Finset.Icc 1 N, x * ((x * y + j)⁻¹ - (x * y + ((j + 1 : ℕ) : ℝ))⁻¹)) +
        x / (N + 1 + x * y) := by
    rw [htele, show x * ((x * y + 1)⁻¹ - (N + 1 + x * y)⁻¹) =
      x / (1 + x * y) - x / (N + 1 + x * y) by rw [add_comm (x * y) 1]; ring]; ring
  rw [betaEulerDeriv1, htel', ← sub_sub, ← Finset.sum_sub_distrib]
  refine congrArg (· - x / (N + 1 + x * y)) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  have hxy := neg_half_lt_mul hx0 hx1 hy
  have hA := inv_sub_inv_add_eq (y + j) x (by linarith) (by linarith)
  have hB := inv_sub_inv_add_eq ((j : ℝ) + x * y) 1 (by linarith) (by linarith)
  push_cast
  rw [show (y + j)⁻¹ - (x + y + j)⁻¹ = x / ((j + y) * (j + x + y)) by
        simpa [add_comm, add_left_comm, add_assoc] using hA,
      show x * ((x * y + j)⁻¹ - (x * y + ((j : ℝ) + 1))⁻¹) =
        x / ((j + x * y) * (j + x * y + 1)) by
        rw [show x * y + j = (j : ℝ) + x * y by ring,
          show x * y + ((j : ℝ) + 1) = (j : ℝ) + x * y + 1 by ring, hB]; ring]

private lemma betaEulerDeriv2_eq_telescoped {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy : -1 / 2 < y) (N : ℕ) :
    betaEulerDeriv2 x N y =
      (∑ j ∈ Finset.Icc 1 N,
        (x ^ 2 * (2 * j + 2 * x * y + 1) / ((j + x * y) ^ 2 * (j + x * y + 1) ^ 2) -
          x * (2 * j + 2 * y + x) / ((j + y) ^ 2 * (j + x + y) ^ 2))) +
        x ^ 2 / (N + 1 + x * y) ^ 2 := by
  have htele := congrArg (x ^ 2 * ·) (sum_Icc_inv_sq_sub_inv_sq_succ (x * y) N)
  have hN1 : x * y + ((N + 1 : ℕ) : ℝ) = N + 1 + x * y := by push_cast; ring
  rw [Finset.mul_sum, hN1] at htele
  have htel' : x ^ 2 / (1 + x * y) ^ 2 =
      (∑ j ∈ Finset.Icc 1 N,
        x ^ 2 * (((x * y + j) ^ 2)⁻¹ - ((x * y + ((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹)) +
        x ^ 2 / (N + 1 + x * y) ^ 2 := by
    rw [htele, show x ^ 2 * (((x * y + 1) ^ 2)⁻¹ - ((N + 1 + x * y) ^ 2)⁻¹) =
      x ^ 2 / (1 + x * y) ^ 2 - x ^ 2 / (N + 1 + x * y) ^ 2 by
        rw [add_comm (x * y) 1]; ring]; ring
  rw [betaEulerDeriv2, htel', ← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (· + x ^ 2 / (N + 1 + x * y) ^ 2) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  have hxy := neg_half_lt_mul hx0 hx1 hy
  have hA := inv_sq_sub_inv_sq_add_eq (y + j) x (by linarith) (by linarith)
  have hB := inv_sq_sub_inv_sq_add_eq ((j : ℝ) + x * y) 1 (by linarith) (by linarith)
  have hA' : -((y + j) ^ 2)⁻¹ + ((x + y + j) ^ 2)⁻¹ =
      -(x * (2 * j + 2 * y + x) / ((j + y) ^ 2 * (j + x + y) ^ 2)) := by
    rw [show -((y + j) ^ 2)⁻¹ + ((x + y + j) ^ 2)⁻¹ =
        -(((y + j) ^ 2)⁻¹ - ((y + j + x) ^ 2)⁻¹) by
          rw [show x + y + j = y + j + x by ring]; ring, hA]
    congr 1; ring_nf
  have hB' : x ^ 2 * (((x * y + j) ^ 2)⁻¹ - ((x * y + ((j + 1 : ℕ) : ℝ)) ^ 2)⁻¹) =
      x ^ 2 * (2 * j + 2 * x * y + 1) / ((j + x * y) ^ 2 * (j + x * y + 1) ^ 2) := by
    push_cast
    rw [show x * y + j = (j : ℝ) + x * y by ring,
      show x * y + ((j : ℝ) + 1) = (j : ℝ) + x * y + 1 by ring, hB]; ring_nf
  rw [hA', hB']; ring

private lemma bhayo_sandor_poly_ineq {x y j : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hj : 1 ≤ j) :
    x * (2 * j + 2 * x * y + 1) * (j + y) ^ 2 * (j + x + y) ^ 2 ≤
      (2 * j + 2 * y + x) * (j + x * y) ^ 2 * (j + x * y + 1) ^ 2 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hsq : x * (j + y) ^ 2 ≤ (j + x * y) ^ 2 := by
    have hid : (j + x * y) ^ 2 - x * (j + y) ^ 2 = (1 - x) * (j ^ 2 - x * y ^ 2) := by ring
    linarith [mul_nonneg h1x (sub_nonneg.mpr (by nlinarith : x * y ^ 2 ≤ j ^ 2))]
  have hlin : j + x + y ≤ j + x * y + 1 := by
    have hid : (j + x * y + 1) - (j + x + y) = (1 - x) * (1 - y) := by ring
    linarith [mul_nonneg h1x (sub_nonneg.mpr hy1)]
  have hquad : (2 * j + 2 * x * y + 1) * (j + x + y) ≤
      (2 * j + 2 * y + x) * (j + x * y + 1) := by
    have hid : (2 * j + 2 * y + x) * (j + x * y + 1) -
        (2 * j + 2 * x * y + 1) * (j + x + y) = (1 - x) * (j + y + x * y) := by ring
    linarith [mul_nonneg h1x (by positivity : 0 ≤ j + y + x * y)]
  have hpart : (2 * j + 2 * x * y + 1) * (j + x + y) ^ 2 ≤
      (2 * j + 2 * y + x) * (j + x * y + 1) ^ 2 := by
    calc (2 * j + 2 * x * y + 1) * (j + x + y) ^ 2
        = ((2 * j + 2 * x * y + 1) * (j + x + y)) * (j + x + y) := by ring
      _ ≤ ((2 * j + 2 * y + x) * (j + x * y + 1)) * (j + x + y) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
      _ ≤ ((2 * j + 2 * y + x) * (j + x * y + 1)) * (j + x * y + 1) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (2 * j + 2 * y + x) * (j + x * y + 1) ^ 2 := by ring
  calc x * (2 * j + 2 * x * y + 1) * (j + y) ^ 2 * (j + x + y) ^ 2
      = (x * (j + y) ^ 2) * ((2 * j + 2 * x * y + 1) * (j + x + y) ^ 2) := by ring
    _ ≤ (j + x * y) ^ 2 * ((2 * j + 2 * y + x) * (j + x * y + 1) ^ 2) :=
        mul_le_mul hsq hpart (by positivity) (by positivity)
    _ = (2 * j + 2 * y + x) * (j + x * y) ^ 2 * (j + x * y + 1) ^ 2 := by ring

private lemma betaEulerDeriv2_le {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    betaEulerDeriv2 x N y ≤ 1 / ((N : ℝ) + 1) ^ 2 := by
  rw [betaEulerDeriv2_eq_telescoped hx0 hx1 (by linarith) N]
  have hsum :
      ∑ j ∈ Finset.Icc 1 N,
        (x ^ 2 * (2 * j + 2 * x * y + 1) / ((j + x * y) ^ 2 * (j + x * y + 1) ^ 2) -
          x * (2 * j + 2 * y + x) / ((j + y) ^ 2 * (j + x + y) ^ 2)) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ sub_nonpos.mpr ?_
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (bhayo_sandor_poly_ineq hx0 hx1 hy0 hy1 hj1) hx0.le]
  have htail : x ^ 2 / ((N : ℝ) + 1 + x * y) ^ 2 ≤ 1 / ((N : ℝ) + 1) ^ 2 := by
    have hbase : (N : ℝ) + 1 ≤ (N : ℝ) + 1 + x * y := le_add_of_nonneg_right (mul_nonneg hx0.le hy0)
    have hden2 : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1 + x * y) ^ 2 := by gcongr
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden2
  linarith

private lemma betaEulerLog_ge_of_mem_Icc {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    y * betaEulerLog x N 1 - y * (1 - y) / (2 * ((N : ℝ) + 1) ^ 2) ≤ betaEulerLog x N y := by
  let c : ℝ := betaEulerLog x N 1
  let d : ℝ := 1 / (2 * ((N : ℝ) + 1) ^ 2)
  let g : ℝ → ℝ := fun t ↦ betaEulerLog x N t - t * c + t * (1 - t) * d
  let g' : ℝ → ℝ := fun t ↦ betaEulerDeriv1 x N t - c + (1 - 2 * t) * d
  let g'' : ℝ → ℝ := fun t ↦ betaEulerDeriv2 x N t - 2 * d
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (ContinuousOn.sub (fun t ht ↦ (hasDerivAt_betaEulerLog hx0 hx1
      (by linarith [ht.1]) N).continuousAt.continuousWithinAt) (by fun_prop)).add (by fun_prop)
  have hg1 : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g (g' t) (interior (Set.Icc (0 : ℝ) 1)) t := by
    intro t ht; rw [interior_Icc] at ht
    have h1 := hasDerivAt_betaEulerLog (y := t) hx0 hx1 (by linarith [ht.1]) N
    have h2 : HasDerivAt (fun s : ℝ ↦ s * c) c t := by simpa using (hasDerivAt_id t).mul_const c
    have h3 : HasDerivAt (fun s : ℝ ↦ s * (1 - s) * d) ((1 - 2 * t) * d) t := by
      convert ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).mul_const d using 1
      · ext s; simp
      · dsimp; ring
    exact ((h1.sub h2).add h3).hasDerivWithinAt
  have hg2 : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g' (g'' t) (interior (Set.Icc (0 : ℝ) 1)) t := by
    intro t ht; rw [interior_Icc] at ht
    have h1 := hasDerivAt_betaEulerDeriv1 (y := t) hx0 hx1 (by linarith [ht.1]) N
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 - 2 * s) * d) (-2 * d) t := by
      convert (((hasDerivAt_id t).const_mul 2).const_sub 1).mul_const d using 1
      · ext s; simp
      · ring
    convert ((h1.sub (hasDerivAt_const t c)).add h3).hasDerivWithinAt using 1; ring
  have hg2_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), g'' t ≤ 0 := by
    intro t ht; rw [interior_Icc] at ht
    have hN : ((N : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h2d : 2 * d = 1 / ((N : ℝ) + 1) ^ 2 := by dsimp [d]; field_simp
    dsimp [g'']; rw [h2d]
    exact sub_nonpos.mpr (betaEulerDeriv2_le hx0 hx1 ht.1.le ht.2.le N)
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hcont hg1 hg2 hg2_nonpos
  have hineq := hconc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (sub_nonneg.mpr hy1) hy0 (by ring)
  simp only [smul_eq_mul, show g 0 = 0 by simp [g, betaEulerLog_zero],
    show g 1 = 0 by simp [g, c], mul_zero, add_zero, mul_one, zero_add] at hineq
  have hdiv : y * (1 - y) / (2 * ((N : ℝ) + 1) ^ 2) = y * (1 - y) * d := by dsimp [d]; ring
  linarith

/-- **Bhayo--Sándor upper bound on `(0, 1] × (0, 1]`**: for `0 < x ≤ 1` and `0 < y ≤ 1`,
`beta x y ≤ (x + y) / (x * y * (1 + x * y))`. -/
theorem beta_le_add_div_mul_one_add_mul {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    beta x y ≤ (x + y) / (x * y * (1 + x * y)) := by
  have hy' : -1 / 2 < y := by linarith
  have h1xy : 0 < 1 + x * y := one_add_mul_pos hx0 hx1 hy'
  have hexp_le : ∀ N : ℕ,
      Real.exp (y * betaEulerLog x N 1 - y * (1 - y) / (2 * ((N : ℝ) + 1) ^ 2)) ≤
        betaEulerProd x y N / (1 + x * y) := by
    intro N
    have hlog := Real.exp_le_exp.mpr (betaEulerLog_ge_of_mem_Icc hx0 hx1 hy0.le hy1 N)
    have hrhs : Real.exp (betaEulerLog x N y) = betaEulerProd x y N / (1 + x * y) := by
      rw [betaEulerLog, Real.exp_sub, Real.exp_log (betaEulerProd_pos_of_gt hx0 hy' N),
        Real.exp_log h1xy]
    rwa [hrhs] at hlog
  have hlim_lhs :
      Tendsto (fun N : ℕ ↦
        Real.exp (y * betaEulerLog x N 1 - y * (1 - y) / (2 * ((N : ℝ) + 1) ^ 2)))
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ y * betaEulerLog x N 1) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_betaEulerLog_one hx0).const_mul y
    have hN : Tendsto (fun N : ℕ ↦ (2 : ℝ) * ((N : ℝ) + 1) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun N : ℕ ↦ y * (1 - y) / (2 * ((N : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    simpa only [Function.comp_def, sub_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (by simpa only [sub_zero] using h1.sub h2)
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦ betaEulerProd x y N / (1 + x * y)) atTop
        (𝓝 ((x + y) / (x * y * beta x y) / (1 + x * y))) :=
    (tendsto_betaEulerProd hx0 hy0).div_const (1 + x * y)
  have hlim_ineq : 1 ≤ (x + y) / (x * y * beta x y) / (1 + x * y) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hexp_le)
  have hbeta_pos : 0 < beta x y := beta_pos hx0 hy0
  rw [le_div_iff₀ h1xy, one_mul, le_div_iff₀ (by positivity)] at hlim_ineq
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma betaEulerDeriv1_nonpos {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy1 : 1 ≤ y)
    (N : ℕ) : betaEulerDeriv1 x N y ≤ 0 := by
  rw [betaEulerDeriv1_eq_telescoped hx0 hx1 (by linarith) N]
  have hsum :
      ∑ j ∈ Finset.Icc 1 N,
        (x / ((j + y) * (j + x + y)) - x / ((j + x * y) * (j + x * y + 1))) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ sub_nonpos.mpr ?_
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
    have h1 : (j : ℝ) + x * y ≤ j + y := by nlinarith
    have h2 : (j : ℝ) + x * y + 1 ≤ j + x + y := by nlinarith
    have hp1 : 0 < (j : ℝ) + x * y := by nlinarith
    have hp2 : 0 < (j : ℝ) + x * y + 1 := by nlinarith
    exact div_le_div_of_nonneg_left hx0.le (mul_pos hp1 hp2) (mul_le_mul h1 h2 hp2.le (by linarith))
  have htail : 0 ≤ x / ((N : ℝ) + 1 + x * y) := by
    have hden : 0 < (N : ℝ) + 1 + x * y := by nlinarith
    exact div_nonneg hx0.le hden.le
  linarith

private lemma betaEulerLog_le_zero_of_one_le {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy1 : 1 ≤ y) (N : ℕ) : betaEulerLog x N y ≤ 0 := by
  have hcont : ContinuousOn (betaEulerLog x N) (Ici 1) := fun t ht ↦
    (hasDerivAt_betaEulerLog hx0 hx1
      (by linarith [mem_Ici.mp ht]) N).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt (betaEulerLog x N) (betaEulerDeriv1 x N t) (interior (Ici 1)) t :=
    fun t ht ↦
      ((hasDerivAt_betaEulerLog hx0 hx1
        (by linarith [mem_Ici.mp (interior_subset ht)]) N).hasDerivWithinAt).mono interior_subset
  have hanti : AntitoneOn (betaEulerLog x N) (Ici 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) hcont hderiv
      (fun t ht ↦ betaEulerDeriv1_nonpos hx0 hx1 (interior_subset ht) N)
  have hle1 : betaEulerLog x N y ≤ betaEulerLog x N 1 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy1) hy1
  have h1_le_zero : betaEulerLog x N 1 ≤ 0 := by
    rw [betaEulerLog_one hx0 N]
    exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  exact hle1.trans h1_le_zero

/-- **Bhayo--Sándor lower bound on `(0, 1] × (1, ∞)`**: for `0 < x ≤ 1` and `1 < y`,
`(x + y) / (x * y * (1 + x * y)) ≤ beta x y`. -/
theorem beta_ge_add_div_mul_one_add_mul {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy1 : 1 < y) :
    (x + y) / (x * y * (1 + x * y)) ≤ beta x y := by
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hy' : -1 / 2 < y := by linarith
  have h1xy : 0 < 1 + x * y := one_add_mul_pos hx0 hx1 hy'
  have hle : ∀ N : ℕ, betaEulerProd x y N / (1 + x * y) ≤ 1 := by
    intro N
    have hexp := Real.exp_le_exp.mpr (betaEulerLog_le_zero_of_one_le hx0 hx1 hy1.le N)
    rwa [betaEulerLog, Real.exp_sub, Real.exp_log (betaEulerProd_pos_of_gt hx0 hy' N),
      Real.exp_log h1xy, Real.exp_zero] at hexp
  have hlim :
      Tendsto (fun N : ℕ ↦ betaEulerProd x y N / (1 + x * y)) atTop
        (𝓝 ((x + y) / (x * y * beta x y) / (1 + x * y))) :=
    (tendsto_betaEulerProd hx0 hy0).div_const (1 + x * y)
  have hlim_ineq : (x + y) / (x * y * beta x y) / (1 + x * y) ≤ 1 :=
    le_of_tendsto hlim (Eventually.of_forall hle)
  have hbeta_pos : 0 < beta x y := beta_pos hx0 hy0
  rw [div_le_iff₀ h1xy, one_mul, div_le_iff₀ (by positivity)] at hlim_ineq
  rw [div_le_iff₀ (by positivity)]
  linarith

end ProductBounds

/-! ### Combined two-sided bounds and concrete sharpness witnesses -/

section CombinedAndWitnesses

/-- **Combined Bhayo--Sándor bracket on `(0, 1] × (0, 1]`**:
`(x + y - x * y) / (x * y) ≤ beta x y ≤ (x + y) / (x * y * (1 + x * y))`. -/
theorem beta_bounds_of_le_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (x + y - x * y) / (x * y) ≤ beta x y ∧
      beta x y ≤ (x + y) / (x * y * (1 + x * y)) :=
  ⟨beta_ge_add_sub_mul_div hx0 hx1 hy0 hy1,
    beta_le_add_div_mul_one_add_mul hx0 hx1 hy0 hy1⟩

/-- **Combined Bhayo--Sándor bracket on `(0, 1] × (1, ∞)`**:
`(x + y) / (x * y * (1 + x * y)) ≤ beta x y ≤ (x + y - x * y) / (x * y)`. -/
theorem beta_bounds_of_one_lt {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy1 : 1 < y) :
    (x + y) / (x * y * (1 + x * y)) ≤ beta x y ∧
      beta x y ≤ (x + y - x * y) / (x * y) :=
  ⟨beta_ge_add_div_mul_one_add_mul hx0 hx1 hy1,
    beta_le_add_sub_mul_div hx0 hx1 hy1⟩

private lemma beta_one_half_one_half : beta (1 / 2) (1 / 2) = Real.pi := by
  rw [beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.Gamma_one_half_eq, ← sq, Real.sq_sqrt Real.pi_pos.le]

/-- Positive non-degenerate witness in `(0, 1] × (0, 1]` at `(1 / 2, 1 / 2)`:
`3 < beta (1 / 2) (1 / 2) < 16 / 5`. -/
theorem beta_one_half_one_half_bounds :
    (3 : ℝ) < beta (1 / 2) (1 / 2) ∧ beta (1 / 2) (1 / 2) < 16 / 5 := by
  rw [beta_one_half_one_half]
  exact ⟨Real.pi_gt_three, Real.pi_lt_d2.trans (by norm_num)⟩

/-- Exact Beta evaluation at `(1 / 2, 2)`: `beta (1 / 2) 2 = 4 / 3`. -/
theorem beta_one_half_two : beta (1 / 2) 2 = 4 / 3 := by
  have h2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have h52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2) * (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [beta, show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num, h2, h52]
  field_simp
  ring

/-- Positive witness in `(0, 1] × (1, ∞)` at `(1 / 2, 2)`:
`5 / 4 < beta (1 / 2) 2 < 3 / 2`. -/
theorem beta_one_half_two_bounds :
    (5 / 4 : ℝ) < beta (1 / 2) 2 ∧ beta (1 / 2) 2 < 3 / 2 := by
  rw [beta_one_half_two]
  norm_num

/-- Negative sharpness witness for `y ≤ 1` in `beta_ge_add_sub_mul_div` and
`beta_le_add_div_mul_one_add_mul` at `(1 / 2, 2)`. -/
theorem beta_one_half_two_sharpness :
    ((1 / 2 : ℝ) + 2) / ((1 / 2) * 2 * (1 + (1 / 2) * 2)) < beta (1 / 2) 2 ∧
      beta (1 / 2) 2 < ((1 / 2 : ℝ) + 2 - (1 / 2) * 2) / ((1 / 2) * 2) := by
  rw [beta_one_half_two]
  norm_num

/-- Exact Beta evaluation at `(2, 2)`: `beta 2 2 = 1 / 6`. -/
theorem beta_two_two : beta 2 2 = 1 / 6 := by
  have h2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have h4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [beta, show (2 : ℝ) + 2 = 4 by norm_num, h2, h4]
  norm_num

/-- Negative sharpness witness at `(2, 2)` showing that `x ≤ 1` cannot be omitted in
`beta_ge_add_div_mul_one_add_mul` or `beta_le_add_sub_mul_div`:
`beta 2 2 = 1 / 6 < 4 / (4 * 5) = 1 / 5` and `(2 + 2 - 2 * 2) / (2 * 2) = 0 < beta 2 2`. -/
theorem beta_two_two_sharpness :
    beta 2 2 < (2 + 2 : ℝ) / (2 * 2 * (1 + 2 * 2)) ∧
      ((2 + 2 - 2 * 2 : ℝ) / (2 * 2)) < beta 2 2 := by
  rw [beta_two_two]
  norm_num

/-- Concrete check of `beta_add_sub_eq_mul_div` at `(x, y, b) = (1 / 2, 1 / 2, 1)`. -/
theorem beta_add_sub_witness :
    beta ((1 / 2 : ℝ) + 1 / 2) (1 + 1 - 1 / 2) =
      beta (1 / 2) (1 + 1 - 1 / 2) * beta (1 / 2) (1 + 1) / beta (1 / 2) (1 / 2) :=
  beta_add_sub_eq_mul_div (by norm_num) (by norm_num) (by norm_num)

end CombinedAndWitnesses

end ProbabilityTheory
