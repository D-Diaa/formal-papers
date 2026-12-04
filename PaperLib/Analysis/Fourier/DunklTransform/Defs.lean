/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Kernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# One-Dimensional Dunkl Kernel, Measure, and Integral Transform

Defines the one-dimensional Dunkl kernel `Complex.dunklKernel1D`, the Mehler normalizing constant
`Real.dunklMehlerConst`, the Dunkl weight and measure `MeasureTheory.dunklWeight1D` and
`MeasureTheory.dunklMeasure1D`, and the one-dimensional Dunkl integral transform
`MeasureTheory.dunklIntegral1D`, and proves:

* Algebraic symmetries, series expansions, conjugation, and `k = -1 / 2` exponential
  specialization: `Complex.dunklKernel1D_comm`, `Complex.dunklKernel1D_zero_left`,
  `Complex.dunklKernel1D_zero_right`, `Complex.dunklKernel1D_scale`, `Complex.dunklKernel1D_neg`,
  `Complex.hasSum_dunklKernel1D_even_odd`, `Complex.hasSum_dunklKernel1D`,
  `Complex.dunklKernel1D_conj`, `Complex.dunklKernel1D_conj_I_mul`,
  `Complex.dunklKernel1D_neg_one_half`, `Complex.continuous_dunklKernel1D`,
  `Complex.continuous_dunklKernel1D_left`, `Complex.continuous_dunklKernel1D_right`, and
  `Complex.measurable_dunklKernel1D`.
* Mehler integral representation and uniform imaginary-axis bound: `Real.dunklMehlerConst_pos`,
  `Complex.dunklKernel1D_eq_mehlerIntegral`, `Complex.norm_dunklKernel1D_le_exp`,
  `Complex.norm_dunklKernel1D_I_mul_le_one`, and `Complex.norm_dunklKernel1D_neg_I_mul_le_one`.
* Parity decomposition via unitary Hankel kernels:
  `Complex.dunklKernel1D_evenPart_eq_hankelKernel1D` and
  `Complex.dunklKernel1D_oddPart_eq_hankelKernel1D`.
* One-dimensional Dunkl weight, measure, scaling, and $L^1$ integral transform:
  `MeasureTheory.dunklWeight1D_neg`, `MeasureTheory.dunklWeight1D_nonneg`,
  `MeasureTheory.dunklWeight1D_pos`, `MeasureTheory.continuous_dunklWeight1D`,
  `MeasureTheory.measurable_dunklWeight1D`, `MeasureTheory.sigmaFinite_dunklMeasure1D`,
  `MeasureTheory.dunklMeasure1D_singleton_zero`, `MeasureTheory.dunklMeasure1D_neg_one_half`,
  `MeasureTheory.measurePreserving_neg_dunklMeasure1D`,
  `MeasureTheory.integral_dunklMeasure1D_neg`,
  `MeasureTheory.integral_dunklMeasure1D_eq_even_odd`,
  `MeasureTheory.integral_dunklMeasure1D_eq_setIntegral_Ioi`,
  `MeasureTheory.integral_dunklMeasure1D_smul_pos_smul`,
  `MeasureTheory.integral_dunklMeasure1D_smul_pos`, `MeasureTheory.norm_dunklIntegral1D_le`,
  `MeasureTheory.continuous_dunklIntegral1D`, and `MeasureTheory.dunklIntegral1D_neg`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

/-! ### 1. One-Dimensional Dunkl Kernel, Power Series, and Symmetries -/

namespace Complex

/-- One-dimensional Dunkl kernel
`E_k(z, x) = Γ(k + 1) (₀F₁(; k + 1; (z x)² / 4) + (z x / 2) ₀F₁(; k + 2; (z x)² / 4))`. -/
def dunklKernel1D (k : ℝ) (z x : ℂ) : ℂ :=
  Complex.Gamma (k + 1) *
    (Complex.regularizedHGFun 0 {(k : ℂ) + 1} ((z * x) ^ 2 / 4) +
      (z * x / 2) * Complex.regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4))

/-- Definitional unfolding of `Complex.dunklKernel1D`. -/
theorem dunklKernel1D_def (k : ℝ) (z x : ℂ) :
    dunklKernel1D k z x =
      Complex.Gamma (k + 1) *
        (Complex.regularizedHGFun 0 {(k : ℂ) + 1} ((z * x) ^ 2 / 4) +
          (z * x / 2) * Complex.regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4)) := rfl

/-- Symmetry of `Complex.dunklKernel1D` in `z` and `x`. -/
theorem dunklKernel1D_comm (k : ℝ) (z x : ℂ) :
    dunklKernel1D k z x = dunklKernel1D k x z := by
  simp only [dunklKernel1D_def, mul_comm z x]

private lemma regularizedHGFun_zero_singleton_zero (b : ℂ) :
    regularizedHGFun 0 {b} 0 = (Gamma b)⁻¹ := by
  have hs := hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) 0
  have hite : HasSum (fun n : ℕ ↦ if n = 0 then (Gamma b)⁻¹ else (0 : ℂ)) (Gamma b)⁻¹ :=
    hasSum_ite_eq 0 (Gamma b)⁻¹
  refine hs.unique (hite.congr_fun fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne']

private lemma gamma_ofReal_add_pos_ne_zero {r : ℝ} (hr : 0 < r) :
    Gamma (r : ℂ) ≠ 0 := by
  rw [Gamma_ofReal]
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hr).ne'

/-- Normalization `E_k(0, x) = 1` for `-1 < k`. -/
@[simp, grind =]
theorem dunklKernel1D_zero_left {k : ℝ} (hk : -1 < k) (x : ℂ) :
    dunklKernel1D k 0 x = 1 := by
  rw [dunklKernel1D_def]
  have harg : ((0 : ℂ) * x) ^ 2 / 4 = 0 := by norm_num
  rw [harg, regularizedHGFun_zero_singleton_zero]
  simp only [zero_mul, zero_div, add_zero]
  have hΓ : Gamma ((k : ℂ) + 1) ≠ 0 := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact gamma_ofReal_add_pos_ne_zero (by linarith)
  exact mul_inv_cancel₀ hΓ

/-- Normalization `E_k(z, 0) = 1` for `-1 < k`. -/
@[simp, grind =]
theorem dunklKernel1D_zero_right {k : ℝ} (hk : -1 < k) (z : ℂ) :
    dunklKernel1D k z 0 = 1 := by
  rw [dunklKernel1D_comm, dunklKernel1D_zero_left hk]

/-- Scaling invariance `E_k(c z, x) = E_k(z, c x)`. -/
theorem dunklKernel1D_scale (k : ℝ) (c z x : ℂ) :
    dunklKernel1D k (c * z) x = dunklKernel1D k z (c * x) := by
  simp only [dunklKernel1D_def, show (c * z) * x = z * (c * x) by ring]

/-- Reflection identity `E_k(-z, x) = E_k(z, -x)`. -/
theorem dunklKernel1D_neg (k : ℝ) (z x : ℂ) :
    dunklKernel1D k (-z) x = dunklKernel1D k z (-x) := by
  simpa only [neg_one_mul] using dunklKernel1D_scale k (-1) z x

private lemma hasSum_nat_of_even_odd {f : ℕ → ℂ} {a b : ℂ}
    (heven : HasSum (fun m : ℕ ↦ f (2 * m)) a)
    (hodd : HasSum (fun m : ℕ ↦ f (2 * m + 1)) b) :
    HasSum f (a + b) := by
  let i0 : ℕ → ℕ := fun m ↦ 2 * m
  let i1 : ℕ → ℕ := fun m ↦ 2 * m + 1
  have hi0 : Function.Injective i0 := fun x y h ↦ by dsimp [i0] at h; omega
  have hi1 : Function.Injective i1 := fun x y h ↦ by dsimp [i1] at h; omega
  let g0 : ℕ → ℂ := Function.extend i0 (fun m ↦ f (2 * m)) 0
  let g1 : ℕ → ℂ := Function.extend i1 (fun m ↦ f (2 * m + 1)) 0
  have hcomp0 : g0 ∘ i0 = fun m ↦ f (2 * m) :=
    funext fun m ↦ hi0.extend_apply (fun m ↦ f (2 * m)) 0 m
  have hcomp1 : g1 ∘ i1 = fun m ↦ f (2 * m + 1) :=
    funext fun m ↦ hi1.extend_apply (fun m ↦ f (2 * m + 1)) 0 m
  have h0 : HasSum g0 a :=
    (hi0.hasSum_iff (f := g0) fun x hx ↦
      Function.extend_apply' (f := i0) (fun m ↦ f (2 * m)) 0 x hx).mp (hcomp0 ▸ heven)
  have h1 : HasSum g1 b :=
    (hi1.hasSum_iff (f := g1) fun x hx ↦
      Function.extend_apply' (f := i1) (fun m ↦ f (2 * m + 1)) 0 x hx).mp (hcomp1 ▸ hodd)
  refine (h0.add h1).congr_fun fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hnot : i0 m ∉ Set.range i1 := by rintro ⟨k, hk⟩; dsimp [i0, i1] at hk; omega
    dsimp [g0, g1]
    rw [hi0.extend_apply (fun m ↦ f (2 * m)) 0,
      Function.extend_apply' (f := i1) (fun m ↦ f (2 * m + 1)) 0 (i0 m) hnot,
      Pi.zero_apply, add_zero]
  · have hnot : i1 m ∉ Set.range i0 := by rintro ⟨k, hk⟩; dsimp [i0, i1] at hk; omega
    dsimp [g0, g1]
    rw [Function.extend_apply' (f := i0) (fun m ↦ f (2 * m)) 0 (i1 m) hnot,
      hi1.extend_apply (fun m ↦ f (2 * m + 1)) 0, Pi.zero_apply, zero_add]

/-- Even-odd paired power series expansion of `Complex.dunklKernel1D` for `-1 < k`. -/
theorem hasSum_dunklKernel1D_even_odd {k : ℝ} (_hk : -1 < k) (z x : ℂ) :
    HasSum (fun m : ℕ ↦
        Complex.Gamma (k + 1) /
          ((4 : ℂ) ^ m * (m ! : ℂ) * Complex.Gamma (k + 1 + m)) * (z * x) ^ (2 * m) +
        Complex.Gamma (k + 1) /
          (2 * (4 : ℂ) ^ m * (m ! : ℂ) * Complex.Gamma (k + 2 + m)) * (z * x) ^ (2 * m + 1))
      (dunklKernel1D k z x) := by
  have h1 := (hasSum_regularizedHGFun (a := 0) (b := {(k : ℂ) + 1}) (by simp)
    ((z * x) ^ 2 / 4)).mul_left (Gamma ((k : ℂ) + 1))
  have h2 := (hasSum_regularizedHGFun (a := 0) (b := {(k : ℂ) + 2}) (by simp)
    ((z * x) ^ 2 / 4)).mul_left (Gamma ((k : ℂ) + 1) * (z * x / 2))
  have h1' : HasSum (fun m : ℕ ↦
      Complex.Gamma (k + 1) /
        ((4 : ℂ) ^ m * (m ! : ℂ) * Complex.Gamma (k + 1 + m)) * (z * x) ^ (2 * m))
      (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * x) ^ 2 / 4)) := by
    refine h1.congr_fun fun m ↦ ?_
    rw [regularizedHGFunCoeff_zero_singleton, div_pow, ← pow_mul,
      show (4 : ℂ) ^ m = ((2 : ℂ) ^ 2) ^ m by norm_num, ← pow_mul]
    ring
  have h2' : HasSum (fun m : ℕ ↦
      Complex.Gamma (k + 1) /
        (2 * (4 : ℂ) ^ m * (m ! : ℂ) * Complex.Gamma (k + 2 + m)) * (z * x) ^ (2 * m + 1))
      (Gamma ((k : ℂ) + 1) * (z * x / 2) *
        regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4)) := by
    refine h2.congr_fun fun m ↦ ?_
    rw [regularizedHGFunCoeff_zero_singleton, div_pow, ← pow_mul,
      show (4 : ℂ) ^ m = ((2 : ℂ) ^ 2) ^ m by norm_num, ← pow_mul, pow_succ (z * x) (2 * m)]
    ring
  simpa only [dunklKernel1D_def, mul_add, ← mul_assoc] using h1'.add h2'

/-- Global power-series expansion of `Complex.dunklKernel1D` for `-1 < k`. -/
theorem hasSum_dunklKernel1D {k : ℝ} (_hk : -1 < k) (z x : ℂ) :
    HasSum (fun n : ℕ ↦
        Complex.Gamma (k + 1) /
          ((2 : ℂ) ^ n * ((n / 2)! : ℂ) * Complex.Gamma (k + 1 + ((n + 1) / 2 : ℕ))) *
          (z * x) ^ n)
      (dunklKernel1D k z x) := by
  have h1 := (hasSum_regularizedHGFun (a := 0) (b := {(k : ℂ) + 1}) (by simp)
    ((z * x) ^ 2 / 4)).mul_left (Gamma ((k : ℂ) + 1))
  have h2 := (hasSum_regularizedHGFun (a := 0) (b := {(k : ℂ) + 2}) (by simp)
    ((z * x) ^ 2 / 4)).mul_left (Gamma ((k : ℂ) + 1) * (z * x / 2))
  let term : ℕ → ℂ := fun n ↦
    Complex.Gamma (k + 1) /
      ((2 : ℂ) ^ n * ((n / 2)! : ℂ) * Complex.Gamma (k + 1 + ((n + 1) / 2 : ℕ))) *
      (z * x) ^ n
  have heven : HasSum (fun m : ℕ ↦ term (2 * m))
      (Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} ((z * x) ^ 2 / 4)) := by
    refine h1.congr_fun fun m ↦ ?_
    dsimp [term]
    rw [regularizedHGFunCoeff_zero_singleton, Nat.mul_div_right m two_pos,
      show (2 * m + 1) / 2 = m by omega, div_pow, ← pow_mul,
      show (4 : ℂ) ^ m = ((2 : ℂ) ^ 2) ^ m by norm_num, ← pow_mul]
    ring
  have hodd : HasSum (fun m : ℕ ↦ term (2 * m + 1))
      (Gamma ((k : ℂ) + 1) * (z * x / 2) *
        regularizedHGFun 0 {(k : ℂ) + 2} ((z * x) ^ 2 / 4)) := by
    refine h2.congr_fun fun m ↦ ?_
    dsimp [term]
    rw [regularizedHGFunCoeff_zero_singleton, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.cast_add, Nat.cast_one, div_pow, ← pow_mul,
      show (4 : ℂ) ^ m = ((2 : ℂ) ^ 2) ^ m by norm_num, ← pow_mul,
      pow_succ (2 : ℂ) (2 * m), pow_succ (z * x) (2 * m),
      show (k : ℂ) + 1 + ((m : ℂ) + 1) = (k : ℂ) + 2 + (m : ℂ) by ring]
    ring
  simpa only [dunklKernel1D_def, mul_add, ← mul_assoc] using hasSum_nat_of_even_odd heven hodd

/-- Complex conjugation symmetry of `Complex.dunklKernel1D` for `-1 < k`. -/
theorem dunklKernel1D_conj {k : ℝ} (hk : -1 < k) (z x : ℂ) :
    starRingEnd ℂ (dunklKernel1D k z x) =
      dunklKernel1D k (starRingEnd ℂ z) (starRingEnd ℂ x) := by
  have hs := Complex.conjCLE.toContinuousLinearMap.hasSum (hasSum_dunklKernel1D hk z x)
  refine hs.unique ((hasSum_dunklKernel1D hk (starRingEnd ℂ z) (starRingEnd ℂ x)).congr_fun
    fun n ↦ ?_)
  dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  have hΓ1 : starRingEnd ℂ (Gamma ((k : ℂ) + 1)) = Gamma ((k : ℂ) + 1) := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal, conj_ofReal]
  have hΓ2 : starRingEnd ℂ (Gamma ((k : ℂ) + 1 + (((n + 1) / 2 : ℕ) : ℂ))) =
      Gamma ((k : ℂ) + 1 + (((n + 1) / 2 : ℕ) : ℂ)) := by
    rw [show (k : ℂ) + 1 + (((n + 1) / 2 : ℕ) : ℂ) =
      ((k + 1 + (((n + 1) / 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal, conj_ofReal]
  simp only [map_mul, map_div₀, map_pow, map_natCast, map_ofNat, hΓ1, hΓ2]

/-- Conjugation of `dunklKernel1D k (I * y) x` for real `y` and `x`. -/
theorem dunklKernel1D_conj_I_mul {k : ℝ} (hk : -1 < k) (y x : ℝ) :
    starRingEnd ℂ (dunklKernel1D k (I * y) x) = dunklKernel1D k (-I * y) x := by
  rw [dunklKernel1D_conj hk]
  simp

/-- Specialization at `k = -1 / 2`: `E_{-1/2}(z, x) = exp(z x)`. -/
theorem dunklKernel1D_neg_one_half (z x : ℂ) :
    dunklKernel1D (-1 / 2) z x = Complex.exp (z * x) := by
  have hs := hasSum_dunklKernel1D (k := -1 / 2) (by norm_num) z x
  have hexp : HasSum (fun n : ℕ ↦ (z * x) ^ n / (n ! : ℂ)) (Complex.exp (z * x)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * x)
  refine hs.unique (hexp.congr_fun fun n ↦ ?_)
  have hcoeff : Gamma (((-1 / 2 : ℝ) : ℂ) + 1) /
      ((2 : ℂ) ^ n * ((n / 2)! : ℂ) *
        Gamma (((-1 / 2 : ℝ) : ℂ) + 1 + (((n + 1) / 2 : ℕ) : ℂ))) = (n ! : ℂ)⁻¹ := by
    have hreal : Real.Gamma (1 / 2) /
        ((2 : ℝ) ^ n * ((n / 2)! : ℝ) * Real.Gamma (((n + 1) / 2 : ℕ) + 1 / 2)) =
        (n ! : ℝ)⁻¹ := by
      rw [Real.Gamma_one_half_eq]
      have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [Nat.mul_div_right m two_pos, show (2 * m + 1) / 2 = m by omega,
          Real.Gamma_nat_add_half_eq_factorial m]
        have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
        have hm : (m ! : ℝ) ≠ 0 := by positivity
        have h2m : ((2 * m)! : ℝ) ≠ 0 := by positivity
        rw [h4]
        field_simp [hpi, hm, h2m]
      · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
          Real.Gamma_nat_add_half_eq_factorial (m + 1),
          show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m, pow_succ (2 : ℝ) (2 * m),
          pow_succ (4 : ℝ) m]
        have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
        have hm : (m ! : ℝ) ≠ 0 := by positivity
        have h2m1 : ((2 * m + 1)! : ℝ) ≠ 0 := by positivity
        rw [h4]
        push_cast
        field_simp [hpi, hm, h2m1]
        ring
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    push_cast [← Gamma_ofReal] at hcast
    convert hcast using 2 <;> push_cast <;> ring_nf
  rw [hcoeff, div_eq_mul_inv, mul_comm]

private lemma continuous_regularizedHGFun_zero_singleton (b : ℂ) :
    Continuous (regularizedHGFun 0 {b}) := by
  have heq : regularizedHGFun 0 {b} =
      fun w : ℂ ↦ ∑' n : ℕ, regularizedHGFunCoeff 0 {b} n * w ^ n :=
    funext fun w ↦ (hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) w).tsum_eq.symm
  rw [heq, continuous_iff_continuousAt]
  intro w₀
  set R : ℝ := ‖w₀‖ + 1
  refine (continuousOn_tsum (u := fun n : ℕ ↦ ‖regularizedHGFunCoeff 0 {b} n * (R : ℂ) ^ n‖)
    (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    (summable_norm_regularizedHGFun (a := 0) (b := {b}) (by simp) (R : ℂ))
    (fun n w hw ↦ ?_)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  rw [Metric.mem_ball] at hw
  have hwR : ‖w‖ ≤ R := by
    calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ = dist w w₀ + ‖w₀‖ := by rw [dist_eq_norm]
      _ ≤ 1 + ‖w₀‖ := by linarith
      _ = R := add_comm 1 ‖w₀‖
  dsimp only [Pi.mul_apply]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Joint continuity of `Complex.dunklKernel1D k` on `ℂ × ℂ`. -/
@[fun_prop]
theorem continuous_dunklKernel1D (k : ℝ) :
    Continuous fun p : ℂ × ℂ ↦ dunklKernel1D k p.1 p.2 := by
  simp only [dunklKernel1D_def]
  have h1 : Continuous fun p : ℂ × ℂ ↦
      regularizedHGFun 0 {(k : ℂ) + 1} ((p.1 * p.2) ^ 2 / 4) :=
    (continuous_regularizedHGFun_zero_singleton ((k : ℂ) + 1)).comp
      (((continuous_fst.mul continuous_snd).pow 2).div_const 4)
  have h2 : Continuous fun p : ℂ × ℂ ↦
      regularizedHGFun 0 {(k : ℂ) + 2} ((p.1 * p.2) ^ 2 / 4) :=
    (continuous_regularizedHGFun_zero_singleton ((k : ℂ) + 2)).comp
      (((continuous_fst.mul continuous_snd).pow 2).div_const 4)
  exact continuous_const.mul
    (h1.add (((continuous_fst.mul continuous_snd).div_const 2).mul h2))

/-- Continuity of `z ↦ Complex.dunklKernel1D k z x` for fixed `x : ℂ`. -/
theorem continuous_dunklKernel1D_left (k : ℝ) (x : ℂ) :
    Continuous fun z : ℂ ↦ dunklKernel1D k z x := by
  have h : Continuous fun z : ℂ ↦ (fun p : ℂ × ℂ ↦ dunklKernel1D k p.1 p.2) (z, x) :=
    (continuous_dunklKernel1D k).comp (continuous_id.prodMk continuous_const)
  exact h

/-- Continuity of `x ↦ Complex.dunklKernel1D k z x` for fixed `z : ℂ`. -/
theorem continuous_dunklKernel1D_right (k : ℝ) (z : ℂ) :
    Continuous (dunklKernel1D k z) := by
  have h : Continuous fun x : ℂ ↦ (fun p : ℂ × ℂ ↦ dunklKernel1D k p.1 p.2) (z, x) :=
    (continuous_dunklKernel1D k).comp (continuous_const.prodMk continuous_id)
  exact h

/-- Joint measurability of `Complex.dunklKernel1D k` on `ℂ × ℂ`. -/
@[fun_prop]
theorem measurable_dunklKernel1D (k : ℝ) :
    Measurable fun p : ℂ × ℂ ↦ dunklKernel1D k p.1 p.2 :=
  (continuous_dunklKernel1D k).measurable

end Complex

/-! ### 2. Mehler Integral Representation and Uniform Imaginary-Axis Bound -/

namespace Real

/-- Normalizing constant `c_k = Γ(k + 1) / (√π Γ(k + 1/2))` in the Mehler integral
representation of the one-dimensional Dunkl kernel. -/
def dunklMehlerConst (k : ℝ) : ℝ :=
  Real.Gamma (k + 1) / (Real.sqrt π * Real.Gamma (k + 1 / 2))

/-- Definitional unfolding of `Real.dunklMehlerConst`. -/
theorem dunklMehlerConst_def (k : ℝ) :
    dunklMehlerConst k = Real.Gamma (k + 1) / (Real.sqrt π * Real.Gamma (k + 1 / 2)) := rfl

/-- Positivity of `Real.dunklMehlerConst k` for `-1 / 2 < k`. -/
theorem dunklMehlerConst_pos {k : ℝ} (hk : -1 / 2 < k) : 0 < dunklMehlerConst k := by
  rw [dunklMehlerConst_def]
  have h1 : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (k + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

end Real

namespace Complex

private lemma intervalIntegrable_pow_mul_one_sub_sq_rpow (m : ℕ) {k : ℝ} (hk : -1 / 2 < k) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ m * (1 - t ^ 2) ^ (k - 1 / 2)) volume (-1) 1 := by
  have hw : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) (Ioo (-1) 1) := by
    have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := k + 1 / 2) (by linarith)
    rwa [show k + 1 / 2 - 1 = k - 1 / 2 by ring] at h
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 ?_
  refine hw.mono' ((continuous_pow m).aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
  exact mul_le_of_le_one_left h1t (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))

private lemma intervalIntegrable_one_add_mul_pow_mul_one_sub_sq_rpow (m : ℕ) {k : ℝ}
    (hk : -1 / 2 < k) :
    IntervalIntegrable (fun t : ℝ ↦ (1 + t) * t ^ m * (1 - t ^ 2) ^ (k - 1 / 2))
      volume (-1) 1 := by
  refine ((intervalIntegrable_pow_mul_one_sub_sq_rpow m hk).add
    (intervalIntegrable_pow_mul_one_sub_sq_rpow (m + 1) hk)).congr ?_
  intro t _
  ring

private lemma integral_pow_even_mul_one_sub_sq_rpow (j : ℕ) {k : ℝ} (hk : -1 / 2 < k) :
    ∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (k - 1 / 2) =
      Real.Gamma ((j : ℝ) + 1 / 2) * Real.Gamma (k + 1 / 2) /
        Real.Gamma ((j : ℝ) + k + 1) := by
  have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
  have hb : 0 < k + 1 / 2 := by linarith
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (k + 1 / 2 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (k + 1 / 2 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (k - 1 / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow : t * (t ^ 2) ^ ((j : ℝ) - 1 / 2) = t ^ (2 * j) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0, show 1 + 2 * ((j : ℝ) - 1 / 2) = ((2 * j : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring,
      show k + 1 / 2 - 1 = k - 1 / 2 by ring]
    linear_combination 2 * (1 - t ^ 2) ^ (k - 1 / 2) * hpow
  have hbeta : ∫ u in Ioo (0 : ℝ) 1, u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ (k + 1 / 2 - 1) =
      ProbabilityTheory.beta ((j : ℝ) + 1 / 2) (k + 1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * j) * (1 - t ^ 2) ^ (k - 1 / 2)
  have hg_int := intervalIntegrable_pow_mul_one_sub_sq_rpow (2 * j) hk
  have hIL : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hIR : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ t in (-1 : ℝ)..1, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hsym, ← two_mul, ← hsub,
    ProbabilityTheory.beta, show (j : ℝ) + 1 / 2 + (k + 1 / 2) = (j : ℝ) + k + 1 by ring]

private lemma integral_one_add_mul_pow_mul_one_sub_sq_rpow (n : ℕ) {k : ℝ} (hk : -1 / 2 < k) :
    ∫ t in (-1 : ℝ)..1, (1 + t) * t ^ n * (1 - t ^ 2) ^ (k - 1 / 2) =
      Real.Gamma (((n + 1) / 2 : ℕ) + 1 / 2) * Real.Gamma (k + 1 / 2) /
        Real.Gamma (((n + 1) / 2 : ℕ) + k + 1) := by
  have hsplit : ∫ t in (-1 : ℝ)..1, (1 + t) * t ^ n * (1 - t ^ 2) ^ (k - 1 / 2) =
      (∫ t in (-1 : ℝ)..1, t ^ n * (1 - t ^ 2) ^ (k - 1 / 2)) +
      ∫ t in (-1 : ℝ)..1, t ^ (n + 1) * (1 - t ^ 2) ^ (k - 1 / 2) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_pow_mul_one_sub_sq_rpow n hk)
      (intervalIntegrable_pow_mul_one_sub_sq_rpow (n + 1) hk)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsplit]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hodd : Function.Odd (fun t : ℝ ↦ t ^ (2 * j + 1) * (1 - t ^ 2) ^ (k - 1 / 2)) :=
      fun t ↦ by simp only [Odd.neg_pow (odd_two_mul_add_one j), neg_sq]; ring
    rw [intervalIntegral.integral_eq_zero_of_odd hodd 1, add_zero,
      integral_pow_even_mul_one_sub_sq_rpow j hk, show (2 * j + 1) / 2 = j by omega]
  · have hodd : Function.Odd (fun t : ℝ ↦ t ^ (2 * j + 1) * (1 - t ^ 2) ^ (k - 1 / 2)) :=
      fun t ↦ by simp only [Odd.neg_pow (odd_two_mul_add_one j), neg_sq]; ring
    rw [intervalIntegral.integral_eq_zero_of_odd hodd 1, zero_add,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      integral_pow_even_mul_one_sub_sq_rpow (j + 1) hk, Nat.mul_div_right (j + 1) two_pos]

/-- **Mehler integral representation** of the one-dimensional Dunkl kernel for `-1 / 2 < k`. -/
theorem dunklKernel1D_eq_mehlerIntegral {k : ℝ} (hk : -1 / 2 < k) (z x : ℂ) :
    dunklKernel1D k z x =
      (Real.dunklMehlerConst k : ℂ) *
        ∫ t in (-1 : ℝ)..1,
          (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (z * x * t) := by
  have hw_ioc : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) (Ioc (-1) 1) := by
    have h := (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := k + 1 / 2) (by linarith)).congr_set_ae
      Ioo_ae_eq_Ioc.symm
    rwa [show k + 1 / 2 - 1 = k - 1 / 2 by ring] at h
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * ((z * x * t) ^ n / (n ! : ℂ))
  let bound : ℕ → ℝ → ℝ := fun n t ↦
    (2 * (‖z * x‖ ^ n / (n ! : ℝ))) * (1 - t ^ 2) ^ (k - 1 / 2)
  have hsum_zx : Summable fun n : ℕ ↦ ‖z * x‖ ^ n / (n ! : ℝ) :=
    Real.summable_pow_div_factorial ‖z * x‖
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (uIoc (-1) 1)) := by
    rw [uIoc_of_le (by norm_num)]
    have h1 : AEStronglyMeasurable (fun t : ℝ ↦ (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ))
        (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((continuous_const.add continuous_id).aestronglyMeasurable.mul hw_ioc.aestronglyMeasurable)
    exact h1.mul ((by fun_prop : Continuous fun t : ℝ ↦
      (z * x * t) ^ n / (n ! : ℂ)).aestronglyMeasurable)
  have hF_le (n : ℕ) : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) 1 → ‖F n t‖ ≤ bound n t := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le (by norm_num)] at ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg h1t, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, mul_pow]
    calc |1 + t| * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z * x‖ ^ n * |t| ^ n / (n ! : ℝ))
        ≤ 2 * (1 - t ^ 2) ^ (k - 1 / 2) * (‖z * x‖ ^ n * 1 ^ n / (n ! : ℝ)) := by gcongr
      _ = bound n t := by dsimp [bound]; rw [one_pow, mul_one]; ring
  have h_summable : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) 1 → Summable fun n ↦ bound n t :=
    ae_of_all _ fun t _ ↦ (hsum_zx.mul_left 2).mul_right _
  have h_int : IntervalIntegrable (fun t ↦ ∑' n, bound n t) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
      show (fun t ↦ ∑' n, bound n t) =
        fun t ↦ (∑' n : ℕ, 2 * (‖z * x‖ ^ n / (n ! : ℝ))) * (1 - t ^ 2) ^ (k - 1 / 2) from
        funext fun _ ↦ tsum_mul_right]
    exact hw_ioc.const_mul _
  have h_lim : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) 1 →
      HasSum (fun n ↦ F n t)
        ((((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (z * x * t)) :=
    ae_of_all _ fun t _ ↦ by
      have hexp : HasSum (fun n : ℕ ↦ (z * x * t) ^ n / (n ! : ℂ)) (Complex.exp (z * x * t)) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (z * x * t)
      exact hexp.mul_left _
  have hdom := (intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    h_summable h_int h_lim).mul_left (Real.dunklMehlerConst k : ℂ)
  refine (hasSum_dunklKernel1D (by linarith) z x).unique (hdom.congr_fun fun n ↦ ?_)
  have hFn : F n = fun t : ℝ ↦
      ((z * x) ^ n / (n ! : ℂ)) * (((1 + t) * t ^ n * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) := by
    ext t; dsimp [F]; rw [mul_pow]; push_cast; ring
  rw [hFn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    integral_one_add_mul_pow_mul_one_sub_sq_rpow n hk]
  have hcoeff : Real.dunklMehlerConst k *
      (Real.Gamma (((n + 1) / 2 : ℕ) + 1 / 2) * Real.Gamma (k + 1 / 2) /
        Real.Gamma (((n + 1) / 2 : ℕ) + k + 1)) / (n ! : ℝ) =
      Real.Gamma (k + 1) /
        ((2 : ℝ) ^ n * ((n / 2)! : ℝ) * Real.Gamma (k + 1 + ((n + 1) / 2 : ℕ))) := by
    rw [Real.dunklMehlerConst_def]
    set r : ℕ := (n + 1) / 2
    rw [Real.Gamma_nat_add_half_eq_factorial r]
    have hΓkh : Real.Gamma (k + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓkh' : Real.Gamma ((k * 2 + 1) / 2) ≠ 0 := by
      simpa [add_div, mul_div_cancel_right₀ _ two_ne_zero] using hΓkh
    have hΓkr : Real.Gamma (k + 1 + (r : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac : (2 * r : ℕ)! / ((4 : ℝ) ^ r * (r ! : ℝ) * (n ! : ℝ)) =
        ((2 : ℝ) ^ n * ((n / 2)! : ℝ))⁻¹ := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hr : r = m := by dsimp [r]; omega
        rw [hr, Nat.mul_div_right m two_pos]
        have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
        have hm : (m ! : ℝ) ≠ 0 := by positivity
        have h2m : ((2 * m)! : ℝ) ≠ 0 := by positivity
        rw [h4]
        field_simp [hm, h2m]
      · have hr : r = m + 1 := by dsimp [r]; omega
        have hn2 : (2 * m + 1) / 2 = m := by omega
        rw [hr, hn2, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m, pow_succ (2 : ℝ) (2 * m),
          pow_succ (4 : ℝ) m]
        have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
        have hm : (m ! : ℝ) ≠ 0 := by positivity
        have h2m1 : ((2 * m + 1)! : ℝ) ≠ 0 := by positivity
        rw [h4]
        push_cast
        field_simp [hm, h2m1]
        ring
    have hadd : (r : ℝ) + k + 1 = k + 1 + (r : ℝ) := by ring
    rw [hadd]
    calc Real.Gamma (k + 1) / (Real.sqrt π * Real.Gamma (k + 1 / 2)) *
          ((2 * r)! * Real.sqrt π / ((4 : ℝ) ^ r * (r ! : ℝ)) * Real.Gamma (k + 1 / 2) /
            Real.Gamma (k + 1 + (r : ℝ))) / (n ! : ℝ)
        = (Real.Gamma (k + 1) * Real.Gamma ((k * 2 + 1) / 2) / Real.Gamma ((k * 2 + 1) / 2)) /
            Real.Gamma (k + 1 + (r : ℝ)) *
            ((2 * r)! / ((4 : ℝ) ^ r * (r ! : ℝ) * (n ! : ℝ))) := by
          field_simp [hpi, hΓkh, hΓkr]
      _ = (Real.Gamma (k + 1) / Real.Gamma (k + 1 + (r : ℝ))) *
            ((2 * r)! / ((4 : ℝ) ^ r * (r ! : ℝ) * (n ! : ℝ))) := by
          rw [mul_div_cancel_right₀ _ hΓkh']
      _ = (Real.Gamma (k + 1) / Real.Gamma (k + 1 + (r : ℝ))) *
            ((2 : ℝ) ^ n * ((n / 2)! : ℝ))⁻¹ := by rw [hfac]
      _ = _ := by ring
  have hcast : (((Real.dunklMehlerConst k *
      (Real.Gamma (((n + 1) / 2 : ℕ) + 1 / 2) * Real.Gamma (k + 1 / 2) /
        Real.Gamma (((n + 1) / 2 : ℕ) + k + 1)) / (n ! : ℝ) : ℝ) : ℂ)) =
      Complex.Gamma (k + 1) /
        ((2 : ℂ) ^ n * ((n / 2)! : ℂ) * Complex.Gamma (k + 1 + ((n + 1) / 2 : ℕ))) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hcoeff
    push_cast [← Gamma_ofReal] at h
    convert h using 1
    push_cast [← Gamma_ofReal]; ring
  symm
  calc (Real.dunklMehlerConst k : ℂ) * ((z * x) ^ n / (n ! : ℂ) *
        ((Real.Gamma (((n + 1) / 2 : ℕ) + 1 / 2) * Real.Gamma (k + 1 / 2) /
          Real.Gamma (((n + 1) / 2 : ℕ) + k + 1) : ℝ) : ℂ))
      = (((Real.dunklMehlerConst k *
          (Real.Gamma (((n + 1) / 2 : ℕ) + 1 / 2) * Real.Gamma (k + 1 / 2) /
            Real.Gamma (((n + 1) / 2 : ℕ) + k + 1)) / (n ! : ℝ) : ℝ) : ℂ)) *
          (z * x) ^ n := by
        push_cast; ring
    _ = _ := by rw [hcast]

/-- Exponential growth bound `‖E_k(z, x)‖ ≤ exp(|Re(z x)|)` for `-1 / 2 ≤ k`. -/
theorem norm_dunklKernel1D_le_exp {k : ℝ} (hk : -1 / 2 ≤ k) (z x : ℂ) :
    ‖dunklKernel1D k z x‖ ≤ Real.exp |(z * x).re| := by
  rcases hk.eq_or_lt with rfl | hk'
  · rw [dunklKernel1D_neg_one_half, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  · have hnorm_one : Real.dunklMehlerConst k *
        ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) = 1 := by
      have h0 := dunklKernel1D_eq_mehlerIntegral hk' 0 0
      rw [dunklKernel1D_zero_left (by linarith)] at h0
      simp only [zero_mul, Complex.exp_zero, mul_one, intervalIntegral.integral_ofReal] at h0
      have hre := congrArg Complex.re h0
      simpa using hre.symm
    have hint_w := intervalIntegrable_one_add_mul_pow_mul_one_sub_sq_rpow 0 hk'
    simp only [pow_zero, mul_one] at hint_w
    have hint_le : ‖∫ t in (-1 : ℝ)..1,
        (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (z * x * t)‖ ≤
        Real.exp |(z * x).re| * ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
        (hint_w.const_mul (Real.exp |(z * x).re|))
      refine ae_of_all _ fun t ht ↦ ?_
      have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
      have h1pt : 0 ≤ 1 + t := by linarith [ht.1]
      have hre_le : (z * x * (t : ℂ)).re ≤ |(z * x).re| := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        calc (z * x).re * t ≤ |(z * x).re * t| := le_abs_self _
          _ = |(z * x).re| * |t| := abs_mul _ _
          _ ≤ |(z * x).re| * 1 := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
          _ = |(z * x).re| := mul_one _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1pt h1t),
        Complex.norm_exp]
      calc (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) * Real.exp (z * x * (t : ℂ)).re
          ≤ (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) * Real.exp |(z * x).re| :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (mul_nonneg h1pt h1t)
        _ = Real.exp |(z * x).re| * ((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by ring
    rw [dunklKernel1D_eq_mehlerIntegral hk' z x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.dunklMehlerConst_pos hk')]
    calc Real.dunklMehlerConst k * ‖∫ t in (-1 : ℝ)..1,
          (((1 + t) * (1 - t ^ 2) ^ (k - 1 / 2) : ℝ) : ℂ) * Complex.exp (z * x * t)‖
        ≤ Real.dunklMehlerConst k * (Real.exp |(z * x).re| *
            ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.dunklMehlerConst_pos hk').le
      _ = Real.exp |(z * x).re| * (Real.dunklMehlerConst k *
            ∫ t in (-1 : ℝ)..1, (1 + t) * (1 - t ^ 2) ^ (k - 1 / 2)) := by
          ring
      _ = Real.exp |(z * x).re| := by rw [hnorm_one, mul_one]

/-- Uniform imaginary-axis bound `‖E_k(i y, x)‖ ≤ 1` for `-1 / 2 ≤ k` and `y, x : ℝ`. -/
@[simp]
theorem norm_dunklKernel1D_I_mul_le_one {k : ℝ} (hk : -1 / 2 ≤ k) (y x : ℝ) :
    ‖dunklKernel1D k (I * y) x‖ ≤ 1 := by
  have h := norm_dunklKernel1D_le_exp hk (I * (y : ℂ)) (x : ℂ)
  simpa [mul_assoc] using h

/-- Uniform imaginary-axis bound `‖E_k(-i y, x)‖ ≤ 1` for `-1 / 2 ≤ k` and `y, x : ℝ`. -/
theorem norm_dunklKernel1D_neg_I_mul_le_one {k : ℝ} (hk : -1 / 2 ≤ k) (y x : ℝ) :
    ‖dunklKernel1D k (-I * y) x‖ ≤ 1 := by
  have h := norm_dunklKernel1D_le_exp hk (-I * (y : ℂ)) (x : ℂ)
  simpa [mul_assoc] using h

/-! ### 3. Parity Decomposition via Unitary Hankel Kernels -/

/-- Even part of `E_k(-i ξ, x)` in `x` expressed via `MeasureTheory.hankelKernel1D (2 * k + 1)`. -/
theorem dunklKernel1D_evenPart_eq_hankelKernel1D {k : ℝ} (_hk : -1 / 2 < k) {x ξ : ℝ}
    (hx : 0 ≤ x) (hξ : 0 ≤ ξ) :
    (dunklKernel1D k (-I * ξ) x + dunklKernel1D k (-I * ξ) (-x)) / 2 =
      ((2 ^ k * Real.Gamma (k + 1) *
        MeasureTheory.hankelKernel1D (2 * k + 1) (x * ξ) : ℝ) : ℂ) := by
  have hh := MeasureTheory.hankelKernel1D_eq_regularizedHGFun (2 * k + 1) (mul_nonneg hx hξ)
  have h1 : -(((2 * k + 1) - 1) / 2) = -k := by ring
  have h2 : ((2 * k + 1) + 1) / 2 = k + 1 := by ring
  rw [h1, h2] at hh
  have him := Complex.regularizedHGFun_zero_singleton_ofReal_im (k + 1) (-((x * ξ / 2) ^ 2))
  push_cast at him
  have hF_eq : Complex.regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) =
      ((Complex.regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ) :=
    Complex.ext rfl him
  have harg1 : (-I * (ξ : ℂ) * (x : ℂ)) ^ 2 / 4 = -((x : ℂ) * (ξ : ℂ) / 2) ^ 2 := by
    linear_combination ((x * ξ : ℂ) ^ 2 / 4) * I_sq
  have harg2 : (-I * (ξ : ℂ) * -(x : ℂ)) ^ 2 / 4 = -((x : ℂ) * (ξ : ℂ) / 2) ^ 2 := by
    linear_combination ((x * ξ : ℂ) ^ 2 / 4) * I_sq
  have h2k : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  rw [dunklKernel1D_def, dunklKernel1D_def]
  push_cast
  rw [harg1, harg2]
  have hcancel : (Gamma ((k : ℂ) + 1) *
      (regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) +
        -I * (ξ : ℂ) * (x : ℂ) / 2 *
          regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)) +
      Gamma ((k : ℂ) + 1) *
      (regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) +
        -I * (ξ : ℂ) * -(x : ℂ) / 2 *
          regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2))) / 2 =
      Gamma ((k : ℂ) + 1) * regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) := by
    ring
  rw [hcancel, hF_eq, hh, show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal]
  push_cast
  have h2kc : (((2 : ℝ) ^ k : ℝ) : ℂ) * (((2 : ℝ) ^ (-k) : ℝ) : ℂ) = 1 := by
    exact_mod_cast h2k
  calc (Real.Gamma (k + 1) : ℂ) *
        ((regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ)
      = (Real.Gamma (k + 1) : ℂ) *
          ((regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ) *
          ((((2 : ℝ) ^ k : ℝ) : ℂ) * (((2 : ℝ) ^ (-k) : ℝ) : ℂ)) := by rw [h2kc, mul_one]
    _ = _ := by ring

/-- Odd part of `E_k(-i ξ, x)` in `x` expressed via `MeasureTheory.hankelKernel1D (2 * k + 3)`. -/
theorem dunklKernel1D_oddPart_eq_hankelKernel1D {k : ℝ} (_hk : -1 / 2 < k) {x ξ : ℝ}
    (hx : 0 ≤ x) (hξ : 0 ≤ ξ) :
    (dunklKernel1D k (-I * ξ) x - dunklKernel1D k (-I * ξ) (-x)) / 2 =
      -I * ((2 ^ k * Real.Gamma (k + 1) * (x * ξ) *
        MeasureTheory.hankelKernel1D (2 * k + 3) (x * ξ) : ℝ) : ℂ) := by
  have hh := MeasureTheory.hankelKernel1D_eq_regularizedHGFun (2 * k + 3) (mul_nonneg hx hξ)
  have h1 : -(((2 * k + 3) - 1) / 2) = -(k + 1) := by ring
  have h2 : ((2 * k + 3) + 1) / 2 = k + 2 := by ring
  rw [h1, h2] at hh
  have him := Complex.regularizedHGFun_zero_singleton_ofReal_im (k + 2) (-((x * ξ / 2) ^ 2))
  push_cast at him
  have hF_eq : Complex.regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) =
      ((Complex.regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ) :=
    Complex.ext rfl him
  have harg1 : (-I * (ξ : ℂ) * (x : ℂ)) ^ 2 / 4 = -((x : ℂ) * (ξ : ℂ) / 2) ^ 2 := by
    linear_combination ((x * ξ : ℂ) ^ 2 / 4) * I_sq
  have harg2 : (-I * (ξ : ℂ) * -(x : ℂ)) ^ 2 / 4 = -((x : ℂ) * (ξ : ℂ) / 2) ^ 2 := by
    linear_combination ((x * ξ : ℂ) ^ 2 / 4) * I_sq
  have h2k : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 1)) = 2⁻¹ := by
    rw [← Real.rpow_add two_pos, show k + -(k + 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  rw [dunklKernel1D_def, dunklKernel1D_def]
  push_cast
  rw [harg1, harg2]
  have hcancel : (Gamma ((k : ℂ) + 1) *
      (regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) +
        -I * (ξ : ℂ) * (x : ℂ) / 2 *
          regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)) -
      Gamma ((k : ℂ) + 1) *
      (regularizedHGFun 0 {(k : ℂ) + 1} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2) +
        -I * (ξ : ℂ) * -(x : ℂ) / 2 *
          regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2))) / 2 =
      -I * (Gamma ((k : ℂ) + 1) * ((x : ℂ) * (ξ : ℂ) / 2) *
        regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)) := by
    ring
  rw [hcancel, hF_eq, hh, show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal]
  push_cast
  have h2kc : (((2 : ℝ) ^ k : ℝ) : ℂ) * (((2 : ℝ) ^ (-(k + 1)) : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h : ((2 ^ k * 2 ^ (-(k + 1)) : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) h2k
    simpa using h
  calc -I * ((Real.Gamma (k + 1) : ℂ) * ((x : ℂ) * (ξ : ℂ) / 2) *
        ((regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ))
      = -I * ((Real.Gamma (k + 1) : ℂ) * (x : ℂ) * (ξ : ℂ) * (2 : ℂ)⁻¹ *
          ((regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ)) := by
        ring
    _ = -I * ((Real.Gamma (k + 1) : ℂ) * (x : ℂ) * (ξ : ℂ) *
          ((((2 : ℝ) ^ k : ℝ) : ℂ) * (((2 : ℝ) ^ (-(k + 1)) : ℝ) : ℂ)) *
          ((regularizedHGFun 0 {(k : ℂ) + 2} (-((x : ℂ) * (ξ : ℂ) / 2) ^ 2)).re : ℂ)) := by
        rw [h2kc]
    _ = _ := by ring

end Complex

/-! ### 4. One-Dimensional Dunkl Weight, Measure, and Integral Transform -/

namespace MeasureTheory

/-- One-dimensional Dunkl weight `w_k(x) = |x|^{2k + 1} / (2^{k + 1} Γ(k + 1))`. -/
def dunklWeight1D (k x : ℝ) : ℝ :=
  |x| ^ (2 * k + 1) / (2 ^ (k + 1) * Real.Gamma (k + 1))

/-- Definitional unfolding of `MeasureTheory.dunklWeight1D`. -/
theorem dunklWeight1D_def (k x : ℝ) :
    dunklWeight1D k x = |x| ^ (2 * k + 1) / (2 ^ (k + 1) * Real.Gamma (k + 1)) := rfl

/-- Evenness of `MeasureTheory.dunklWeight1D k`. -/
@[simp]
theorem dunklWeight1D_neg (k x : ℝ) : dunklWeight1D k (-x) = dunklWeight1D k x := by
  simp only [dunklWeight1D_def, abs_neg]

/-- Nonnegativity of `MeasureTheory.dunklWeight1D k` for `-1 / 2 ≤ k`. -/
theorem dunklWeight1D_nonneg {k : ℝ} (hk : -1 / 2 ≤ k) (x : ℝ) : 0 ≤ dunklWeight1D k x := by
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [dunklWeight1D_def]
  positivity

/-- Strict positivity of `MeasureTheory.dunklWeight1D k x` for `-1 / 2 ≤ k` and `x ≠ 0`. -/
theorem dunklWeight1D_pos {k : ℝ} (hk : -1 / 2 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    0 < dunklWeight1D k x := by
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hx0 : 0 < |x| := abs_pos.mpr hx
  rw [dunklWeight1D_def]
  positivity

/-- Global continuity of `MeasureTheory.dunklWeight1D k` for `-1 / 2 ≤ k`. -/
@[fun_prop]
theorem continuous_dunklWeight1D {k : ℝ} (hk : -1 / 2 ≤ k) : Continuous (dunklWeight1D k) := by
  rw [show dunklWeight1D k = fun x ↦ |x| ^ (2 * k + 1) / (2 ^ (k + 1) * Real.Gamma (k + 1))
    from funext (dunklWeight1D_def k)]
  exact (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _

/-- Borel measurability of `MeasureTheory.dunklWeight1D k`. -/
@[fun_prop]
theorem measurable_dunklWeight1D (k : ℝ) : Measurable (dunklWeight1D k) := by
  rw [show dunklWeight1D k = fun x ↦ |x| ^ (2 * k + 1) / (2 ^ (k + 1) * Real.Gamma (k + 1))
    from funext (dunklWeight1D_def k)]
  exact (continuous_abs.measurable.pow_const (2 * k + 1)).div_const _

/-- One-dimensional Dunkl measure `dμ_k(x) = w_k(x) dx` on `ℝ`. -/
def dunklMeasure1D (k : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (dunklWeight1D k x)

/-- Definitional unfolding of `MeasureTheory.dunklMeasure1D`. -/
theorem dunklMeasure1D_def (k : ℝ) :
    dunklMeasure1D k = volume.withDensity fun x ↦ ENNReal.ofReal (dunklWeight1D k x) := rfl

/-- Local finiteness of `MeasureTheory.dunklMeasure1D k` for `-1 / 2 ≤ k`. -/
theorem isLocallyFiniteMeasure_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    IsLocallyFiniteMeasure (dunklMeasure1D k) := by
  refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [dunklMeasure1D_def, withDensity_apply _ measurableSet_Ioo]
  have hint : IntegrableOn (dunklWeight1D k) (Set.Icc (x - 1) (x + 1)) volume :=
    (continuous_dunklWeight1D hk).continuousOn.integrableOn_Icc
  calc ∫⁻ t in Set.Ioo (x - 1) (x + 1), ENNReal.ofReal (dunklWeight1D k t)
      ≤ ∫⁻ t in Set.Icc (x - 1) (x + 1), ENNReal.ofReal (dunklWeight1D k t) :=
        lintegral_mono_set Ioo_subset_Icc_self
    _ < ⊤ := hint.setLIntegral_lt_top

/-- `σ`-finiteness of `MeasureTheory.dunklMeasure1D k` for `-1 / 2 ≤ k`. -/
theorem sigmaFinite_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    SigmaFinite (dunklMeasure1D k) :=
  have := isLocallyFiniteMeasure_dunklMeasure1D hk; inferInstance

/-- The origin `{0}` has zero `MeasureTheory.dunklMeasure1D k` measure. -/
theorem dunklMeasure1D_singleton_zero {k : ℝ} (_hk : -1 / 2 ≤ k) :
    dunklMeasure1D k {0} = 0 := by
  rw [dunklMeasure1D_def]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- Specialization at `k = -1 / 2`: `dμ_{-1/2} = (√(2π))⁻¹ dx`. -/
theorem dunklMeasure1D_neg_one_half :
    dunklMeasure1D (-1 / 2) = ENNReal.ofReal (Real.sqrt (2 * π))⁻¹ • volume := by
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (dunklWeight1D (-1 / 2) x)) =
      fun _ ↦ ENNReal.ofReal (Real.sqrt (2 * π))⁻¹ := by
    ext x
    rw [dunklWeight1D_def, show 2 * (-1 / 2 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq,
      ← Real.sqrt_mul zero_le_two, one_div]
  rw [dunklMeasure1D_def, hw, withDensity_const]

/-- Reflection `x ↦ -x` preserves `MeasureTheory.dunklMeasure1D k`. -/
theorem measurePreserving_neg_dunklMeasure1D (k : ℝ) :
    MeasurePreserving Neg.neg (dunklMeasure1D k) (dunklMeasure1D k) := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, dunklMeasure1D_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hcongr : (fun x : ℝ ↦
      (Neg.neg ⁻¹' s).indicator (fun a ↦ ENNReal.ofReal (dunklWeight1D k a)) x) =
      fun x : ℝ ↦ s.indicator (fun a ↦ ENNReal.ofReal (dunklWeight1D k a)) (-x) := by
    ext x
    by_cases hx : -x ∈ s <;> simp [hx, dunklWeight1D_neg]
  rw [hcongr]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
    ((measurable_dunklWeight1D k).ennreal_ofReal.indicator hs)

/-- Negation-invariance typeclass instance for `MeasureTheory.dunklMeasure1D k`. -/
instance instIsNegInvariantDunklMeasure1D (k : ℝ) : (dunklMeasure1D k).IsNegInvariant :=
  ⟨(measurePreserving_neg_dunklMeasure1D k).map_eq⟩

/-- Reflection invariance of Bochner integrals against `MeasureTheory.dunklMeasure1D k`. -/
theorem integral_dunklMeasure1D_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : ℝ → E) :
    ∫ x, f (-x) ∂(dunklMeasure1D k) = ∫ x, f x ∂(dunklMeasure1D k) :=
  (measurePreserving_neg_dunklMeasure1D k).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding f

/-- Folding an integral against `MeasureTheory.dunklMeasure1D k` onto `(0, ∞)`. -/
theorem integral_dunklMeasure1D_eq_even_odd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → E}
    (hf : Integrable f (dunklMeasure1D k)) :
    ∫ x, f x ∂(dunklMeasure1D k) =
      ∫ x in Set.Ioi (0 : ℝ), (f x + f (-x)) ∂(dunklMeasure1D k) := by
  have hsplit : ∫ x, f x ∂(dunklMeasure1D k) =
      (∫ x in Set.Iic (0 : ℝ), f x ∂(dunklMeasure1D k)) +
        ∫ x in Set.Ioi (0 : ℝ), f x ∂(dunklMeasure1D k) := by
    rw [← compl_Iic]
    exact (integral_add_compl measurableSet_Iic hf).symm
  have hae : (Set.Iio (0 : ℝ)) =ᵐ[dunklMeasure1D k] (Set.Iic (0 : ℝ)) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr Iio_subset_Iic_self, measure_empty]
    · rw [show Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ) = ({0} : Set ℝ) by
        ext x; simp]
      exact dunklMeasure1D_singleton_zero hk
  have hneg : ∫ x in Set.Iio (0 : ℝ), f x ∂(dunklMeasure1D k) =
      ∫ x in Set.Ioi (0 : ℝ), f (-x) ∂(dunklMeasure1D k) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_dunklMeasure1D_neg k ((Set.Iio (0 : ℝ)).indicator f)]
    congr 1 with x
    by_cases hx : 0 < x
    · have hnx : -x < 0 := by linarith
      simp [hx, hnx]
    · have hnx : ¬ (-x < 0) := by linarith
      simp [hx, hnx]
  have hf_neg : Integrable (fun x ↦ f (-x)) (dunklMeasure1D k) :=
    (measurePreserving_neg_dunklMeasure1D k).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hf
  rw [hsplit, ← setIntegral_congr_set hae, hneg, add_comm,
    ← integral_add hf.integrableOn hf_neg.integrableOn]

/-- Folding an integral against `MeasureTheory.dunklMeasure1D k` into a Lebesgue set integral
on `(0, ∞)` with density `dunklWeight1D k`. -/
theorem integral_dunklMeasure1D_eq_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → E}
    (hf : Integrable f (dunklMeasure1D k)) :
    ∫ x, f x ∂(dunklMeasure1D k) =
      ∫ x in Set.Ioi (0 : ℝ), dunklWeight1D k x • (f x + f (-x)) := by
  rw [integral_dunklMeasure1D_eq_even_odd hk hf, dunklMeasure1D_def,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_dunklWeight1D k).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (dunklWeight1D_nonneg hk x)]

/-- Dilation scaling of Bochner integrals against `MeasureTheory.dunklMeasure1D k` in a general
real normed space for `α > 0`. -/
theorem integral_dunklMeasure1D_smul_pos_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k α : ℝ} (hk : -1 / 2 ≤ k) (hα : 0 < α) (f : ℝ → E) :
    ∫ x, f (α * x) ∂(dunklMeasure1D k) =
      (α ^ (-(2 * k + 2))) • ∫ x, f x ∂(dunklMeasure1D k) := by
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (dunklWeight1D k x) :=
    ENNReal.measurable_ofReal.comp (measurable_dunklWeight1D k)
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (dunklWeight1D k x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [dunklMeasure1D_def, integral_withDensity_eq_integral_toReal_smul hmeas hlt,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hcongr1 : (fun x : ℝ ↦ (ENNReal.ofReal (dunklWeight1D k x)).toReal • f (α * x)) =
      fun x : ℝ ↦ α ^ (-(2 * k + 1)) • (dunklWeight1D k (α * x) • f (α * x)) := by
    ext x
    rw [ENNReal.toReal_ofReal (dunklWeight1D_nonneg hk x), smul_smul]
    congr 1
    rw [dunklWeight1D_def, dunklWeight1D_def, abs_mul, abs_of_pos hα,
      Real.mul_rpow hα.le (abs_nonneg x), mul_div_assoc', ← mul_assoc,
      ← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero, one_mul]
  have hcongr2 : (fun x : ℝ ↦ (ENNReal.ofReal (dunklWeight1D k x)).toReal • f x) =
      fun x : ℝ ↦ dunklWeight1D k x • f x := by
    ext x; rw [ENNReal.toReal_ofReal (dunklWeight1D_nonneg hk x)]
  rw [hcongr1, hcongr2, integral_smul,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ dunklWeight1D k x • f x) α,
    abs_inv, abs_of_pos hα, smul_smul, ← Real.rpow_neg_one α, ← Real.rpow_add hα]
  congr 1
  ring_nf

/-- Dilation scaling of complex-valued integrals against `MeasureTheory.dunklMeasure1D k`
for `α > 0`. -/
theorem integral_dunklMeasure1D_smul_pos {k α : ℝ} (hk : -1 / 2 ≤ k) (hα : 0 < α)
    (f : ℝ → ℂ) :
    ∫ x, f (α * x) ∂(dunklMeasure1D k) =
      (α ^ (-(2 * k + 2)) : ℝ) * ∫ x, f x ∂(dunklMeasure1D k) := by
  simpa [Complex.real_smul] using integral_dunklMeasure1D_smul_pos_smul hk hα f

/-- One-dimensional Dunkl integral transform
`D_k f(ξ) = ∫ x, f(x) E_k(-i ξ, x) dμ_k(x)`. -/
def dunklIntegral1D (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x, f x * Complex.dunklKernel1D k (-Complex.I * ξ) x ∂(dunklMeasure1D k)

/-- Definitional unfolding of `MeasureTheory.dunklIntegral1D`. -/
theorem dunklIntegral1D_def (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    dunklIntegral1D k f ξ =
      ∫ x, f x * Complex.dunklKernel1D k (-Complex.I * ξ) x ∂(dunklMeasure1D k) := rfl

/-- Uniform $L^\infty$ bound `‖D_k f(ξ)‖ ≤ ∫ x, ‖f x‖ dμ_k(x)` for `-1 / 2 ≤ k` and
`Integrable f (dunklMeasure1D k)`. -/
theorem norm_dunklIntegral1D_le {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure1D k)) (ξ : ℝ) :
    ‖dunklIntegral1D k f ξ‖ ≤ ∫ x, ‖f x‖ ∂(dunklMeasure1D k) := by
  rw [dunklIntegral1D_def]
  have hker_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.dunklKernel1D k (-Complex.I * ξ) x) (dunklMeasure1D k) :=
    ((Complex.continuous_dunklKernel1D_right k (-Complex.I * ξ)).comp
      Complex.continuous_ofReal).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ ↦ f x * Complex.dunklKernel1D k (-Complex.I * ξ) x)
      (dunklMeasure1D k) := by
    refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul hker_meas) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ x)
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hf.norm fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ x)

/-- Continuity of `MeasureTheory.dunklIntegral1D k f` for `-1 / 2 ≤ k` and
`Integrable f (dunklMeasure1D k)`. -/
theorem continuous_dunklIntegral1D {k : ℝ} (hk : -1 / 2 ≤ k) {f : ℝ → ℂ}
    (hf : Integrable f (dunklMeasure1D k)) :
    Continuous (dunklIntegral1D k f) := by
  refine continuous_of_dominated (bound := fun x : ℝ ↦ ‖f x‖)
    (fun ξ ↦ hf.aestronglyMeasurable.mul
      ((Complex.continuous_dunklKernel1D_right k (-Complex.I * ξ)).comp
        Complex.continuous_ofReal).aestronglyMeasurable)
    (fun ξ ↦ ae_of_all _ fun x ↦ ?_) hf.norm (ae_of_all _ fun x ↦ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Complex.norm_dunklKernel1D_neg_I_mul_le_one hk ξ x)
  · exact continuous_const.mul ((Complex.continuous_dunklKernel1D_left k x).comp
      (continuous_const.mul Complex.continuous_ofReal))

/-- Reflection compatibility `D_k (f ∘ (-·))(ξ) = D_k f(-ξ)`. -/
theorem dunklIntegral1D_neg (k : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    dunklIntegral1D k (fun x ↦ f (-x)) ξ = dunklIntegral1D k f (-ξ) := by
  rw [dunklIntegral1D_def, dunklIntegral1D_def]
  have hcongr : (fun x : ℝ ↦ f (-x) * Complex.dunklKernel1D k (-Complex.I * ξ) x) =
      fun x : ℝ ↦
        f (-x) * Complex.dunklKernel1D k (-Complex.I * ((-ξ : ℝ) : ℂ)) ((-x : ℝ) : ℂ) := by
    ext x
    rw [show -Complex.I * (ξ : ℂ) = -(-Complex.I * ((-ξ : ℝ) : ℂ)) by push_cast; ring,
      Complex.dunklKernel1D_neg]
    push_cast
    rfl
  rw [hcongr]
  exact integral_dunklMeasure1D_neg k
    (fun x ↦ f x * Complex.dunklKernel1D k (-Complex.I * ((-ξ : ℝ) : ℂ)) x)

end MeasureTheory
