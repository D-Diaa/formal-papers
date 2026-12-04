/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Schwartz Estimates and Volterra Integral Bounds

Elementary Euclidean analytic tools for the heat parametrix and Levi–Volterra series on a
`4k`-dimensional Riemannian manifold:
- `TauCeti.stdGaussian`, `TauCeti.scaledGaussian`: standard and rescaled heat Gaussians on
  `EuclideanSpace ℝ (Fin n)`.
- `TauCeti.norm_iteratedFDeriv_stdGaussian_le`: rapid Schwartz decay of all iterated Fréchet
  derivatives of `stdGaussian n`.
- `TauCeti.norm_iteratedFDeriv_scaledGaussian_le`,
  `TauCeti.pow_mul_norm_iteratedFDeriv_scaledGaussian_le`,
  `TauCeti.inv_pow_mul_norm_iteratedFDeriv_scaledGaussian_annulus_le`: uniform small-time
  derivative bounds on `ℝⁿ` and super-polynomial vanishing off the diagonal `‖v‖ ≥ δ`.
- `TauCeti.integral_stdGaussian_even`: exact `4k`-dimensional Gaussian normalization
  `∫ exp(-‖w‖² / 4) dw = (4π)^{2k}`.
- `TauCeti.exists_bound_iteratedFDeriv_on_compact`: uniform bound for iterated Fréchet derivatives
  of a smooth map on a compact subset of an open domain.
- `TauCeti.integral_Ioc_sub_pow`: simplex power integral for factorial Volterra convergence.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace TauCeti

/-! ### 1. Standard Gaussian and exact Euclidean normalization -/

/-- Standard Euclidean heat Gaussian `w ↦ exp(-‖w‖² / 4)` on `ℝⁿ`. -/
def stdGaussian (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖w‖ ^ 2 / 4)

theorem stdGaussian_def (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    stdGaussian n w = Real.exp (-‖w‖ ^ 2 / 4) := by
  rfl

@[simp]
theorem stdGaussian_zero (n : ℕ) : stdGaussian n 0 = 1 := by
  simp [stdGaussian]

theorem stdGaussian_pos (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) : 0 < stdGaussian n w :=
  Real.exp_pos _

theorem stdGaussian_le_one (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) : stdGaussian n w ≤ 1 := by
  rw [stdGaussian, Real.exp_le_one_iff]
  have h : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  linarith

theorem contDiff_stdGaussian (n : ℕ) : ContDiff ℝ ∞ (stdGaussian n) := by
  have hsq : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ -‖w‖ ^ 2 / 4) := by
    have hinner : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, w⟫_ℝ) :=
      contDiff_id.inner ℝ contDiff_id
    have hEq : (fun w : EuclideanSpace ℝ (Fin n) ↦ -‖w‖ ^ 2 / 4) =
        fun w ↦ -(1 / 4 : ℝ) * ⟪w, w⟫_ℝ := by
      funext w
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [hEq]
    exact contDiff_const.mul hinner
  exact Real.contDiff_exp.comp hsq

theorem hasFDerivAt_stdGaussian (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stdGaussian n) (stdGaussian n w • (-(1 / 2 : ℝ) • innerSL ℝ w)) w := by
  have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, x⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ w) w := by
    have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
    refine h.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
      id_eq, real_inner_comm v w]
    ring
  have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ -‖x‖ ^ 2 / 4)
      (-(1 / 2 : ℝ) • innerSL ℝ w) w := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (-(1 / 4 : ℝ)) * ⟪x, x⟫_ℝ)
        ((-(1 / 4 : ℝ)) • ((2 : ℝ) • innerSL ℝ w)) w := hinner.const_mul (-(1 / 4 : ℝ))
    have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ -‖x‖ ^ 2 / 4) =
        fun x ↦ (-(1 / 4 : ℝ)) * ⟪x, x⟫_ℝ := by
      funext x
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [hEq]
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  exact harg.exp

/-- Elementary rapid decay: `(1 + r)^M * exp(-r² / 4) ≤ (2 * (M + 1))^M` for all `r ≥ 0`. -/
theorem one_add_pow_mul_exp_neg_sq_div_four_le (M : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ M * Real.exp (-r ^ 2 / 4) ≤ (2 * ((M : ℝ) + 1)) ^ M := by
  set a : ℝ := (M : ℝ) + 1
  have ha1 : 1 ≤ a := by simp only [a]; linarith
  have ha0 : 0 < a := by linarith
  have h1 : 1 + r ≤ 2 * (1 + r ^ 2 / 4) := by nlinarith [sq_nonneg (r - 1)]
  have h2 : 1 + r ^ 2 / 4 ≤ a * (1 + r ^ 2 / (4 * a)) := by
    have hmul : a * (1 + r ^ 2 / (4 * a)) = a + r ^ 2 / 4 := by
      field_simp [ha0.ne']
    linarith
  have hbase : 1 + r ≤ (2 * a) * (1 + r ^ 2 / (4 * a)) := by linarith
  have hstep1 : (1 + r) ^ M ≤ ((2 * a) * (1 + r ^ 2 / (4 * a))) ^ M :=
    pow_le_pow_left₀ (by linarith) hbase M
  have hge1 : 1 ≤ 1 + r ^ 2 / (4 * a) := by
    have : 0 ≤ r ^ 2 / (4 * a) := by positivity
    linarith
  have hstep2 : (1 + r ^ 2 / (4 * a)) ^ M ≤ (1 + r ^ 2 / (4 * a)) ^ (M + 1) :=
    pow_le_pow_right₀ hge1 (Nat.le_succ M)
  have hstep3 : (1 + r ^ 2 / (4 * a)) ^ (M + 1) ≤ (Real.exp (r ^ 2 / (4 * a))) ^ (M + 1) := by
    refine pow_le_pow_left₀ (by linarith) ?_ (M + 1)
    linarith [Real.add_one_le_exp (r ^ 2 / (4 * a))]
  have hexp_eq : (Real.exp (r ^ 2 / (4 * a))) ^ (M + 1) = Real.exp (r ^ 2 / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hcast : ((M + 1 : ℕ) : ℝ) = a := by simp [a]
    rw [hcast]
    field_simp [ha0.ne']
  have hpow : (1 + r) ^ M ≤ (2 * a) ^ M * Real.exp (r ^ 2 / 4) := by
    calc (1 + r) ^ M ≤ ((2 * a) * (1 + r ^ 2 / (4 * a))) ^ M := hstep1
      _ = (2 * a) ^ M * (1 + r ^ 2 / (4 * a)) ^ M := mul_pow _ _ M
      _ ≤ (2 * a) ^ M * (1 + r ^ 2 / (4 * a)) ^ (M + 1) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ ≤ (2 * a) ^ M * (Real.exp (r ^ 2 / (4 * a))) ^ (M + 1) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = (2 * a) ^ M * Real.exp (r ^ 2 / 4) := by rw [hexp_eq]
  calc (1 + r) ^ M * Real.exp (-r ^ 2 / 4)
      ≤ ((2 * a) ^ M * Real.exp (r ^ 2 / 4)) * Real.exp (-r ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 * a) ^ M * Real.exp (r ^ 2 / 4 + -r ^ 2 / 4) := by rw [mul_assoc, ← Real.exp_add]
    _ = (2 * a) ^ M := by
        have hzero : r ^ 2 / 4 + -r ^ 2 / 4 = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]

/-- Every positive Gaussian `w ↦ exp(-a ‖w‖²)` is integrable on `ℝⁿ`. -/
theorem integrable_exp_neg_mul_norm_sq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖w‖ ^ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hEq : (fun x : Fin n → ℝ ↦
      Real.exp (-a * ‖WithLp.toLp 2 x‖ ^ 2)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (x i) ^ 2) := by
    funext x
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Real.exp_sum, ← Finset.mul_sum]
  change Integrable (fun x : Fin n → ℝ ↦ Real.exp (-a * ‖WithLp.toLp 2 x‖ ^ 2)) volume
  rw [hEq]
  exact Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) ↦ Real.exp (-a * t ^ 2))
    fun _ ↦ integrable_exp_neg_mul_sq ha

/-- `stdGaussian n` is integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_stdGaussian (n : ℕ) : Integrable (stdGaussian n) := by
  have hEq : stdGaussian n =
      fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by
    funext w; rw [stdGaussian]; congr 1; ring
  rw [hEq]
  exact integrable_exp_neg_mul_norm_sq n (by norm_num)

/-- Every polynomial weight times `stdGaussian n` is integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_one_add_norm_pow_mul_stdGaussian (n d : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) ^ d * stdGaussian n w) := by
  set C : ℝ := (Real.sqrt 2) ^ d * (2 * ((d : ℝ) + 1)) ^ d
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      C * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq n (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) ^ d * stdGaussian n w) volume :=
    (((continuous_const.add continuous_norm).pow d).mul
      (contDiff_stdGaussian n).continuous).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun w ↦ ?_)
  have hnonneg : 0 ≤ (1 + ‖w‖) ^ d * stdGaussian n w :=
    mul_nonneg (pow_nonneg (by positivity) d) (stdGaussian_pos n w).le
  rw [Real.norm_of_nonneg hnonneg]
  have hsplit : stdGaussian n w =
      Real.exp (-‖w‖ ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * ‖w‖ ^ 2) := by
    rw [stdGaussian, ← Real.exp_add]; congr 1; ring
  have h1 := one_add_pow_mul_exp_neg_sq_div_four_le d (r := ‖w‖ / Real.sqrt 2) (by positivity)
  have hsq : -(‖w‖ / Real.sqrt 2) ^ 2 / 4 = -‖w‖ ^ 2 / 8 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hsq] at h1
  have hbase : 1 + ‖w‖ ≤ Real.sqrt 2 * (1 + ‖w‖ / Real.sqrt 2) := by
    have hs2 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    calc 1 + ‖w‖ ≤ Real.sqrt 2 + ‖w‖ := by linarith
      _ = Real.sqrt 2 * (1 + ‖w‖ / Real.sqrt 2) := by field_simp [hne]
  have hpow : (1 + ‖w‖) ^ d ≤ (Real.sqrt 2) ^ d * (1 + ‖w‖ / Real.sqrt 2) ^ d := by
    calc (1 + ‖w‖) ^ d ≤ (Real.sqrt 2 * (1 + ‖w‖ / Real.sqrt 2)) ^ d :=
          pow_le_pow_left₀ (by positivity) hbase d
      _ = (Real.sqrt 2) ^ d * (1 + ‖w‖ / Real.sqrt 2) ^ d := mul_pow _ _ d
  have hhalf : (1 + ‖w‖) ^ d * Real.exp (-‖w‖ ^ 2 / 8) ≤ C := by
    calc (1 + ‖w‖) ^ d * Real.exp (-‖w‖ ^ 2 / 8)
        ≤ ((Real.sqrt 2) ^ d * (1 + ‖w‖ / Real.sqrt 2) ^ d) * Real.exp (-‖w‖ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (Real.sqrt 2) ^ d * ((1 + ‖w‖ / Real.sqrt 2) ^ d * Real.exp (-‖w‖ ^ 2 / 8)) :=
          mul_assoc _ _ _
      _ ≤ (Real.sqrt 2) ^ d * (2 * ((d : ℝ) + 1)) ^ d :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le

/-- Exact `4k`-dimensional Gaussian integral `∫ exp(-‖w‖² / 4) dw = (4π)^{2k}`. -/
theorem integral_stdGaussian_even (k : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin (4 * k)), stdGaussian (4 * k) w = (4 * Real.pi) ^ (2 * k) := by
  have hmp := (PiLp.volume_preserving_toLp (Fin (4 * k))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (4 * k) → ℝ)).measurableEmbedding (stdGaussian (4 * k))
  rw [← hmp]
  have hEq : (fun x : Fin (4 * k) → ℝ ↦ stdGaussian (4 * k) (WithLp.toLp 2 x)) =
      fun x : Fin (4 * k) → ℝ ↦
        ∏ i : Fin (4 * k), Real.exp (-(1 / 4 : ℝ) * (x i) ^ 2) := by
    funext x
    simp only [stdGaussian, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1; ring
  rw [hEq, MeasureTheory.integral_fintype_prod_volume_eq_pow
      (f := fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)), Fintype.card_fin,
    integral_gaussian (1 / 4 : ℝ)]
  have hpi : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
  rw [hpi, show 4 * k = 2 * (2 * k) by omega, pow_mul, Real.sq_sqrt (by positivity)]

/-- Normalized `4k`-dimensional heat Gaussian has unit integral. -/
theorem integral_inv_four_pi_pow_mul_stdGaussian (k : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin (4 * k)),
      ((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w = 1 := by
  rw [integral_const_mul, integral_stdGaussian_even]
  have hne : (4 * Real.pi) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by positivity)
  exact inv_mul_cancel₀ hne

/-! ### 2. Schwartz decay of iterated Fréchet derivatives of `stdGaussian` -/

/-- All iterated Fréchet derivatives of a continuous linear map grow at most linearly. -/
theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (k : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ k L w‖ ≤ ‖L‖ * (1 + ‖w‖) := by
  match k with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    calc ‖L w‖ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
      _ ≤ ‖L‖ * (1 + ‖w‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L)
  | 1 =>
    rw [norm_iteratedFDeriv_one, L.fderiv]
    have h1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    nlinarith [norm_nonneg L]
  | m + 2 =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (⇑L) = fun _ : E ↦ L := funext fun x ↦ L.fderiv
    rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg L) (by positivity)

/-- Every iterated Fréchet derivative of `stdGaussian n` is bounded by a polynomial times
`stdGaussian n`. -/
theorem norm_iteratedFDeriv_stdGaussian_poly_le (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ j (stdGaussian n) w‖ ≤ C * (1 + ‖w‖) ^ j * stdGaussian n w := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      refine ⟨1, zero_le_one, fun w ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, one_mul,
        Real.norm_of_nonneg (stdGaussian_pos n w).le]
    | succ m =>
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        -(1 / 2 : ℝ) • innerSL ℝ
      have hLnorm : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun w ↦ ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound (L w) (norm_nonneg w) fun v ↦ ?_
        have hLwv : (L w) v = -(1 / 2 : ℝ) * ⟪w, v⟫_ℝ := by
          simp [L, innerSL_apply_apply ℝ]
        rw [hLwv, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcs : |⟪w, v⟫_ℝ| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
        nlinarith [norm_nonneg w, norm_nonneg v]
      have hLderiv : ∀ r : ℕ, ∀ w : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ r L w‖ ≤ 1 + ‖w‖ := fun r w ↦
        (norm_iteratedFDeriv_clm_le L r w).trans
          (by nlinarith [norm_nonneg w, norm_nonneg L])
      have hfderiv : fderiv ℝ (stdGaussian n) = fun x ↦ stdGaussian n x • L x :=
        funext fun x ↦ (hasFDerivAt_stdGaussian n x).fderiv
      let Ci : Fin (m + 1) → ℝ := fun i ↦ Classical.choose (ih i.1 i.2)
      have hCi_nonneg : ∀ i : Fin (m + 1), 0 ≤ Ci i :=
        fun i ↦ (Classical.choose_spec (ih i.1 i.2)).1
      have hCi_le : ∀ i : Fin (m + 1), ∀ w : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ i.1 (stdGaussian n) w‖ ≤
            Ci i * (1 + ‖w‖) ^ i.1 * stdGaussian n w :=
        fun i ↦ (Classical.choose_spec (ih i.1 i.2)).2
      refine ⟨∑ i : Fin (m + 1), (m.choose i.1 : ℝ) * Ci i,
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCi_nonneg i), fun w ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hfderiv]
      have hle := norm_iteratedFDeriv_smul_le (n := m) (contDiff_stdGaussian n) L.contDiff w
        (by simp)
      refine hle.trans ?_
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hge1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
      have hpow_le : (1 + ‖w‖) ^ i.1 ≤ (1 + ‖w‖) ^ m :=
        pow_le_pow_right₀ hge1 (Nat.le_of_lt_succ i.2)
      have hterm1 : ‖iteratedFDeriv ℝ i.1 (stdGaussian n) w‖ ≤
          Ci i * (1 + ‖w‖) ^ m * stdGaussian n w :=
        (hCi_le i w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (hCi_nonneg i)) (stdGaussian_pos n w).le)
      calc (m.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (stdGaussian n) w‖ *
            ‖iteratedFDeriv ℝ (m - i.1) L w‖
          ≤ (m.choose i.1 : ℝ) * (Ci i * (1 + ‖w‖) ^ m * stdGaussian n w) *
              (1 + ‖w‖) := by
            refine mul_le_mul ?_ (hLderiv (m - i.1) w) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (mul_nonneg (hCi_nonneg i) (by positivity))
                  (stdGaussian_pos n w).le))
            exact mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg _)
        _ = (m.choose i.1 : ℝ) * Ci i * (1 + ‖w‖) ^ (m + 1) * stdGaussian n w := by
            rw [pow_succ]; ring

/-- Rapid Schwartz decay of `stdGaussian n`: every `(1 + ‖w‖)^M * ‖D^j stdGaussian w‖` is
uniformly bounded on `ℝⁿ`. -/
theorem norm_iteratedFDeriv_stdGaussian_mul_pow_le (n j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      (1 + ‖w‖) ^ M * ‖iteratedFDeriv ℝ j (stdGaussian n) w‖ ≤ C := by
  obtain ⟨C₀, hC₀, hle⟩ := norm_iteratedFDeriv_stdGaussian_poly_le n j
  refine ⟨C₀ * (2 * (((j + M : ℕ) : ℝ) + 1)) ^ (j + M), by positivity, fun w ↦ ?_⟩
  have h1 := one_add_pow_mul_exp_neg_sq_div_four_le (j + M) (norm_nonneg w)
  calc (1 + ‖w‖) ^ M * ‖iteratedFDeriv ℝ j (stdGaussian n) w‖
      ≤ (1 + ‖w‖) ^ M * (C₀ * (1 + ‖w‖) ^ j * stdGaussian n w) :=
        mul_le_mul_of_nonneg_left (hle w) (by positivity)
    _ = C₀ * ((1 + ‖w‖) ^ (j + M) * Real.exp (-‖w‖ ^ 2 / 4)) := by
        rw [stdGaussian, pow_add]; ring
    _ ≤ C₀ * (2 * (((j + M : ℕ) : ℝ) + 1)) ^ (j + M) :=
        mul_le_mul_of_nonneg_left h1 hC₀

/-- Rapid Schwartz decay of `stdGaussian n` in reciprocal polynomial form. -/
theorem norm_iteratedFDeriv_stdGaussian_le (n j M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ j (stdGaussian n) w‖ ≤ C / (1 + ‖w‖) ^ M := by
  obtain ⟨C, hC, hle⟩ := norm_iteratedFDeriv_stdGaussian_mul_pow_le n j M
  refine ⟨C, hC, fun w ↦ ?_⟩
  rw [le_div_iff₀ (pow_pos (by linarith [norm_nonneg w]) M), mul_comm]
  exact hle w

/-! ### 3. Rescaled heat Gaussian and small-time derivative bounds -/

/-- Rescaled heat Gaussian `v ↦ exp(-‖v‖² / (4 t))` defined via `stdGaussian` so scaling
stays purely polynomial in `(√t)⁻¹`. -/
def scaledGaussian (n : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  stdGaussian n ((Real.sqrt t)⁻¹ • v)

theorem scaledGaussian_def (n : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    scaledGaussian n t v = stdGaussian n ((Real.sqrt t)⁻¹ • v) := by
  rfl

@[simp]
theorem scaledGaussian_zero (n : ℕ) (t : ℝ) : scaledGaussian n t 0 = 1 := by
  simp [scaledGaussian]

theorem scaledGaussian_eq_exp (n : ℕ) {t : ℝ} (ht : 0 < t) (v : EuclideanSpace ℝ (Fin n)) :
    scaledGaussian n t v = Real.exp (-‖v‖ ^ 2 / (4 * t)) := by
  rw [scaledGaussian, stdGaussian, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, Real.sq_sqrt ht.le]
  congr 1; field_simp [ht.ne']

theorem contDiff_scaledGaussian (n : ℕ) (t : ℝ) : ContDiff ℝ ∞ (scaledGaussian n t) :=
  (contDiff_stdGaussian n).comp
    ((Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff

/-- Exact chain-rule bound relating `iteratedFDeriv` of `scaledGaussian n t` to `stdGaussian n`. -/
theorem norm_iteratedFDeriv_scaledGaussian_le_std (n j : ℕ) {t : ℝ} (ht : 0 < t)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖ ≤
      ‖iteratedFDeriv ℝ j (stdGaussian n) ((Real.sqrt t)⁻¹ • v)‖ *
        (Real.sqrt t)⁻¹ ^ j := by
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ _
  have hcomp : scaledGaussian n t = stdGaussian n ∘ S := rfl
  have hS_norm : ‖S‖ ≤ (Real.sqrt t)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound S (by positivity) fun u ↦ ?_
    simp only [S, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt t)⁻¹)]
    exact le_rfl
  rw [hcomp, S.iteratedFDeriv_comp_right (contDiff_stdGaussian n) v (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg S) hS_norm j

/-- Global uniform bound: `‖D^j (scaledGaussian n t) v‖ ≤ C (√t)⁻¹ ^ j` for `t > 0`. -/
theorem norm_iteratedFDeriv_scaledGaussian_le (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ v : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖ ≤ C * (Real.sqrt t)⁻¹ ^ j := by
  obtain ⟨C, hC, hle⟩ := norm_iteratedFDeriv_stdGaussian_mul_pow_le n j 0
  refine ⟨C, hC, fun {t} ht v ↦ ?_⟩
  refine (norm_iteratedFDeriv_scaledGaussian_le_std n j ht v).trans ?_
  have h0 : ‖iteratedFDeriv ℝ j (stdGaussian n) ((Real.sqrt t)⁻¹ • v)‖ ≤ C := by
    simpa only [pow_zero, one_mul] using hle ((Real.sqrt t)⁻¹ • v)
  exact mul_le_mul_of_nonneg_right h0 (by positivity)

/-- Small-time global bound: when `j + 4 ≤ 2 * r`,
`t ^ r * ‖D^j (scaledGaussian n t) v‖ ≤ C * t²` uniformly on `(0, T] × ℝⁿ`. -/
theorem pow_mul_norm_iteratedFDeriv_scaledGaussian_le (n j r : ℕ) (hr : j + 4 ≤ 2 * r)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, t ∈ Set.Ioc 0 T →
      ∀ v : EuclideanSpace ℝ (Fin n),
        t ^ r * ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖ ≤ C * t ^ 2 := by
  obtain ⟨C₀, hC₀, hle⟩ := norm_iteratedFDeriv_scaledGaussian_le n j
  let d : ℕ := 2 * r - j - 4
  refine ⟨C₀ * (Real.sqrt T) ^ d, by positivity, fun {t} ht v ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hsqrt_pow : t ^ r * (Real.sqrt t)⁻¹ ^ j = (Real.sqrt t) ^ d * t ^ 2 := by
    have htr : t ^ r = (Real.sqrt t) ^ (2 * r) := by
      rw [pow_mul, Real.sq_sqrt ht0.le]
    have ht2 : t ^ 2 = (Real.sqrt t) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht0.le]
    rw [htr, ht2, ← pow_add, inv_pow]
    have hsplit : 2 * r = (d + 4) + j := by omega
    rw [hsplit, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hs0), mul_one]
  have hs_le : (Real.sqrt t) ^ d ≤ (Real.sqrt T) ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg t) (Real.sqrt_le_sqrt ht.2) d
  calc t ^ r * ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖
      ≤ t ^ r * (C₀ * (Real.sqrt t)⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_left (hle ht0 v) (by positivity)
    _ = C₀ * (t ^ r * (Real.sqrt t)⁻¹ ^ j) := by ring
    _ = C₀ * ((Real.sqrt t) ^ d * t ^ 2) := by rw [hsqrt_pow]
    _ ≤ C₀ * ((Real.sqrt T) ^ d * t ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le (sq_nonneg t)) hC₀
    _ = C₀ * (Real.sqrt T) ^ d * t ^ 2 := by ring

/-- Off-diagonal super-polynomial vanishing: on `‖v‖ ≥ δ > 0`, for EVERY `p, j : ℕ`,
`(t⁻¹) ^ p * ‖D^j (scaledGaussian n t) v‖ ≤ C * t²` uniformly for all `t > 0`. -/
theorem inv_pow_mul_norm_iteratedFDeriv_scaledGaussian_annulus_le (n j p : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t →
      ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ →
      (t⁻¹) ^ p * ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖ ≤ C * t ^ 2 := by
  let M : ℕ := 2 * p + j + 4
  obtain ⟨C₀, hC₀, hle⟩ := norm_iteratedFDeriv_stdGaussian_le n j M
  refine ⟨C₀ / δ ^ M, by positivity, fun {t} ht v hv ↦ ?_⟩
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs_ne : Real.sqrt t ≠ 0 := hs_pos.ne'
  have hnorm_ge : (Real.sqrt t)⁻¹ * δ ≤ 1 + ‖(Real.sqrt t)⁻¹ • v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt t)⁻¹)]
    have hmul : (Real.sqrt t)⁻¹ * δ ≤ (Real.sqrt t)⁻¹ * ‖v‖ :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    linarith
  have hpow_ge : ((Real.sqrt t)⁻¹ * δ) ^ M ≤ (1 + ‖(Real.sqrt t)⁻¹ • v‖) ^ M :=
    pow_le_pow_left₀ (by positivity) hnorm_ge M
  have hdiv_le : C₀ / (1 + ‖(Real.sqrt t)⁻¹ • v‖) ^ M ≤
      C₀ / ((Real.sqrt t)⁻¹ * δ) ^ M :=
    div_le_div_of_nonneg_left hC₀ (pow_pos (by positivity) M) hpow_ge
  have hstep1 : ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖ ≤
      C₀ / ((Real.sqrt t)⁻¹ * δ) ^ M * (Real.sqrt t)⁻¹ ^ j :=
    (norm_iteratedFDeriv_scaledGaussian_le_std n j ht v).trans
      (mul_le_mul_of_nonneg_right ((hle _).trans hdiv_le) (by positivity))
  have halg : (t⁻¹) ^ p * (C₀ / ((Real.sqrt t)⁻¹ * δ) ^ M * (Real.sqrt t)⁻¹ ^ j) =
      C₀ / δ ^ M * t ^ 2 := by
    rw [mul_pow, inv_pow, inv_pow, inv_pow, div_mul_eq_div_div, div_inv_eq_mul]
    have hM : (Real.sqrt t) ^ M = t ^ p * (Real.sqrt t) ^ j * t ^ 2 := by
      have h1 : (Real.sqrt t) ^ (2 * p) = t ^ p := by rw [pow_mul, Real.sq_sqrt ht.le]
      have h2 : (Real.sqrt t) ^ 4 = t ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht.le]
      simp only [M, pow_add, h1, h2]
    rw [hM]
    field_simp [ht.ne', hs_ne, hδ.ne']
  calc (t⁻¹) ^ p * ‖iteratedFDeriv ℝ j (scaledGaussian n t) v‖
      ≤ (t⁻¹) ^ p * (C₀ / ((Real.sqrt t)⁻¹ * δ) ^ M * (Real.sqrt t)⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = C₀ / δ ^ M * t ^ 2 := halg

/-! ### 4. Compact derivative bounds and Volterra simplex integral -/

/-- On a compact subset `K` of an open domain `s`, every iterated Fréchet derivative of order
`j ≤ N` of a `C^N` function is uniformly bounded. -/
theorem exists_bound_iteratedFDeriv_on_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s K : Set E}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) {f : E → F} {N : WithTop ℕ∞}
    (hf : ContDiffOn ℝ N f s) {j : ℕ} (hj : (j : WithTop ℕ∞) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ j f s) s :=
    (hf.continuousOn_iteratedFDerivWithin hj hs.uniqueDiffOn)
  have hcontK : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ j f x‖) K := by
    refine (hcont.norm.mono hKs).congr fun x hx ↦ ?_
    dsimp only
    rw [iteratedFDerivWithin_of_isOpen j hs (hKs hx)]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcontK
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hx' := hC x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hx'
  exact hx'.trans (le_max_left _ _)

/-- Exact simplex power integral `∫_{0}^{t} (t - u)^j du = t^{j+1} / (j + 1)` for `0 ≤ t`. -/
theorem integral_Ioc_sub_pow {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ∫ u in Set.Ioc 0 t, (t - u) ^ j = t ^ (j + 1) / ((j : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ j) t, sub_self, sub_zero,
    integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]

end TauCeti

end
