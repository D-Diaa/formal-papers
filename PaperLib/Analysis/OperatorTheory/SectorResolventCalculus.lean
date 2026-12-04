/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.CriticalPhragmenLindelof
import PaperLib.Analysis.Complex.SectorCauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Algebra.Algebra.Resolvent

/-!
# Sector Resolvent Calculus for Quasinilpotent Operators

This module develops Banach-algebra resolvent calculus and Solomjak's sector functional calculus
for quasinilpotent bounded linear operators on complex Banach spaces.

## Main definitions

* `PaperLib.ContinuousLinearMap.solomjakSectorOp`: the damped log-polar sector Cauchy-integral
  operator in the bicommutant of `T`.

## Main results

* `PaperLib.ContinuousLinearMap.hasDerivAt_resolvent`: complex differentiability of
  `z ↦ resolvent T z` with derivative `-(resolvent T z * resolvent T z)`.
* `PaperLib.ContinuousLinearMap.pow_succ_eq_zero_of_norm_resolvent_le_div_pow`: polynomial
  resolvent growth `‖resolvent T z‖ ≤ M / ‖z‖ ^ N` near `0` forces `T ^ (N + 1) = 0` for
  quasinilpotent `T`.
* `PaperLib.ContinuousLinearMap.exists_nilpotent_bicommutant_of_unit_sector_resolvent_bounds`:
  existence of a nonzero nilpotent operator in the bicommutant of a nonzero quasinilpotent operator
  under critical-order sectorial exponential growth and complementary polynomial growth.
* `PaperLib.ContinuousLinearMap.exists_hyperinvariantSubspace_of_unit_sector_resolvent_bounds`:
  existence of a proper nonzero closed hyperinvariant subspace under the same resolvent bounds.

## References

* B. M. Solomjak, *Calculuses, annihilators and hyperinvariant subspaces*,
  J. Operator Theory **9** (1983), no. 2, 341–370, Theorem A.
* A. Atzmon, *Operators which are annihilated by analytic functions and invariant subspaces*,
  Acta Math. **144** (1980), 27–63, Theorem 2.
-/

public section

namespace PaperLib.ContinuousLinearMap

open MeasureTheory Set Filter Topology
open scoped Interval

/-! ### 1. Resolvent Derivative and Polynomial-Growth Nilpotency -/

/-- The resolvent map `z ↦ resolvent T z` of a bounded linear operator `T` on a complex Banach
space is complex differentiable at every point `z ∈ resolventSet ℂ T`, with derivative
`-(resolvent T z * resolvent T z)`. -/
theorem hasDerivAt_resolvent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    HasDerivAt (resolvent T) (-(resolvent T z * resolvent T z)) z := by
  simpa [sq] using spectrum.hasDerivAt_resolvent_const_left hz

private lemma mem_resolventSet_of_spec_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0}) {z : ℂ} (hz : z ≠ 0) :
    z ∈ resolventSet ℂ T := by
  have hnot : z ∉ spectrum ℂ T := by rw [hT_spec]; exact hz
  exact not_not.mp hnot

private lemma differentiableOn_resolvent_compl_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0}) :
    DifferentiableOn ℂ (resolvent T) ({0}ᶜ : Set ℂ) := fun _ hz ↦
  (hasDerivAt_resolvent T
    (mem_resolventSet_of_spec_zero hT_spec hz)).differentiableAt.differentiableWithinAt

/-- If `T` is a quasinilpotent bounded linear operator (`spectrum ℂ T = {0}`) on a complex Banach
space whose resolvent obeys a polynomial bound `‖resolvent T z‖ ≤ M / ‖z‖ ^ N` for all nonzero
`z` with `‖z‖ ≤ r₀`, then `T ^ (N + 1) = 0`. -/
theorem pow_succ_eq_zero_of_norm_resolvent_le_div_pow
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r₀ M : ℝ} {N : ℕ} (hr₀ : 0 < r₀)
    (hbound : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ → ‖resolvent T z‖ ≤ M / ‖z‖ ^ N) :
    T ^ (N + 1) = 0 := by
  by_cases hT0 : T = 0
  · subst hT0; exact zero_pow (Nat.succ_ne_zero N)
  let Φ : ℂ → (H →L[ℂ] H) := fun w ↦ Ring.inverse (1 - w • T)
  have hΦ_eq : ∀ {w : ℂ}, w ≠ 0 → Φ w = w⁻¹ • resolvent T w⁻¹ := by
    intro w hw
    have h1 : (1 : H →L[ℂ] H) - w • T = w • (algebraMap ℂ (H →L[ℂ] H) w⁻¹ - T) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hw, one_smul]
    rcases mem_resolventSet_of_spec_zero hT_spec (inv_ne_zero hw) with ⟨u, hu⟩
    let v : (H →L[ℂ] H)ˣ :=
      { val := w • (u : H →L[ℂ] H), inv := w⁻¹ • (↑u⁻¹ : H →L[ℂ] H)
        val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hw, one_smul, u.mul_inv]
        inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hw, one_smul, u.inv_mul] }
    have hinv : Ring.inverse (w • (u : H →L[ℂ] H)) = w⁻¹ • Ring.inverse (u : H →L[ℂ] H) := by
      rw [Ring.inverse_unit u]; exact Ring.inverse_unit v
    simpa [Φ, resolvent, h1, ← hu] using hinv
  have hps := spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul (𝕜 := ℂ) T
  have hΦ_diff : Differentiable ℂ Φ := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact hps.analyticAt.differentiableAt
    · have hinv : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) w := differentiableAt_inv hw
      have hr := (hasDerivAt_resolvent T
        (mem_resolventSet_of_spec_zero hT_spec (inv_ne_zero hw))).differentiableAt
      refine (hinv.smul (hr.comp w hinv)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with _ hz; exact hΦ_eq hz
  have hiter : iteratedDeriv (N + 1) Φ 0 = ((N + 1).factorial : ℂ) • T ^ (N + 1) := by
    have hf := hps.factorial_smul (y := (1 : ℂ)) (N + 1)
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hf
    rw [Nat.cast_smul_eq_nsmul, ← hf]; simp [ContinuousMultilinearMap.mkPiRing_apply]
  have hnorm_le : ∀ R : ℝ, max (1 / r₀) 1 ≤ R → ‖T ^ (N + 1)‖ ≤ max M 0 / R ^ 2 := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
    have hR_inv : R⁻¹ ≤ r₀ :=
      inv_le_of_inv_le₀ hr₀ (by simpa [one_div] using le_trans (le_max_left _ _) hR)
    have hcauchy := hΦ_diff.differentiableOn.circleIntegral_one_div_sub_center_pow_smul
      (c := (0 : ℂ)) hR_pos (N + 1)
    rw [hiter] at hcauchy
    have h2pi_eq : (2 * (Real.pi : ℂ) * Complex.I) • T ^ (N + 1) =
        ∮ z in C(0, R), (1 / (z - 0) ^ (N + 2)) • Φ z := by
      rw [hcauchy, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have hint_bound : ‖∮ z in C(0, R), (1 / (z - 0) ^ (N + 2)) • Φ z‖ ≤
        2 * Real.pi * R * (max M 0 / R ^ 3) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le fun z hz ↦ ?_
      have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzn; linarith
      have hres := hbound z⁻¹ (inv_ne_zero hz_ne) (by rwa [norm_inv, hzn])
      rw [norm_inv, hzn, inv_pow, div_inv_eq_mul] at hres
      have hres' : ‖resolvent T z⁻¹‖ ≤ max M 0 * R ^ N :=
        hres.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (pow_nonneg hR_pos.le N))
      rw [sub_zero, hΦ_eq hz_ne, norm_smul, norm_smul, norm_div, norm_one, norm_pow, norm_inv, hzn]
      calc 1 / R ^ (N + 2) * (R⁻¹ * ‖resolvent T z⁻¹‖)
          ≤ 1 / R ^ (N + 2) * (R⁻¹ * (max M 0 * R ^ N)) := by gcongr
        _ = max M 0 / R ^ 3 := by field_simp [hR_pos.ne']; ring
    have hnorm_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I) • T ^ (N + 1)‖ =
        2 * Real.pi * ‖T ^ (N + 1)‖ := by
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2pi_eq] at hnorm_lhs
    have hstep : 2 * Real.pi * ‖T ^ (N + 1)‖ ≤ 2 * Real.pi * (max M 0 / R ^ 2) :=
      (hnorm_lhs ▸ hint_bound).trans_eq (by field_simp [hR_pos.ne'])
    exact le_of_mul_le_mul_left hstep (by positivity)
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  by_contra hpos; push Not at hpos
  set R : ℝ := max (max (1 / r₀) 1) (max M 0 / ‖T ^ (N + 1)‖ + 1)
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_gt : max M 0 / ‖T ^ (N + 1)‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hdiv_le : max M 0 / R ^ 2 ≤ max M 0 / R :=
    div_le_div_of_nonneg_left (le_max_right M 0) hR_pos (by nlinarith)
  have hlt : max M 0 / R < ‖T ^ (N + 1)‖ :=
    (div_lt_iff₀ hR_pos).mpr (by linarith [(div_lt_iff₀ hpos).mp hR_gt])
  linarith [hnorm_le R (le_max_left _ _)]

/-! ### 2. Solomjak Sector Weight, Kernels, and Operator -/

private noncomputable def solomjakWeight (N : ℕ) (β a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((N + 2 : ℕ) : ℂ) * w) *
    Complex.exp (-(a : ℂ) * Complex.exp (-(Real.pi / (2 * β) : ℂ) * w))

private noncomputable def solomjakRayKer (N : ℕ) (β a s t : ℝ) : ℂ :=
  solomjakWeight N β a ((Real.log t : ℂ) + (s : ℂ) * Complex.I) *
    Complex.exp ((s : ℂ) * Complex.I)

private noncomputable def solomjakArcKer (N : ℕ) (r₀ β a θ : ℝ) : ℂ :=
  solomjakWeight N β a ((Real.log r₀ : ℂ) + (θ : ℂ) * Complex.I) *
    (Complex.I * (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

private lemma differentiable_solomjakWeight (N : ℕ) (β a : ℝ) :
    Differentiable ℂ (solomjakWeight N β a) := fun _ ↦ by unfold solomjakWeight; fun_prop

private lemma norm_solomjakWeight (N : ℕ) (β a : ℝ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖solomjakWeight N β a ((Real.log t : ℂ) + (θ : ℂ) * Complex.I)‖ =
      t ^ (N + 2) *
        Real.exp (-a * Real.cos (Real.pi / (2 * β) * θ) / t ^ (Real.pi / (2 * β))) := by
  set ρ : ℝ := Real.pi / (2 * β)
  have hρ_cast : (Real.pi / (2 * β) : ℂ) = (ρ : ℂ) := by simp [ρ]
  unfold solomjakWeight; rw [norm_mul, Complex.norm_exp, Complex.norm_exp, hρ_cast]
  congr 1
  · have hre : (((N + 2 : ℕ) : ℂ) * ((Real.log t : ℂ) + (θ : ℂ) * Complex.I)).re =
        ((N + 2 : ℕ) : ℝ) * Real.log t := by simp
    rw [hre, mul_comm ((N + 2 : ℕ) : ℝ) (Real.log t), ← Real.rpow_def_of_pos ht,
      Real.rpow_natCast]
  · congr 1
    have harg : -(ρ : ℂ) * ((Real.log t : ℂ) + (θ : ℂ) * Complex.I) =
        ((-ρ * Real.log t : ℝ) : ℂ) + ((-ρ * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.mul_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      zero_mul, sub_zero, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg]
    have hexp_rpow : Real.exp (-(ρ * Real.log t)) = (t ^ ρ)⁻¹ := by
      rw [← Real.rpow_neg ht.le, Real.rpow_def_of_pos ht]; ring_nf
    rw [hexp_rpow, div_eq_mul_inv]; ring

private lemma cos_sector_nonneg {β θ : ℝ} (hβ : 0 < β) (hθ : θ ∈ Set.Icc (-β) β) :
    0 ≤ Real.cos (Real.pi / (2 * β) * θ) := by
  apply Real.cos_nonneg_of_mem_Icc; constructor
  · have h1 : -(Real.pi / 2) = Real.pi / (2 * β) * (-β) := by field_simp [hβ.ne']
    rw [h1]; exact mul_le_mul_of_nonneg_left hθ.1 (div_nonneg Real.pi_pos.le (by positivity))
  · have h2 : Real.pi / 2 = Real.pi / (2 * β) * β := by field_simp [hβ.ne']
    rw [h2]; exact mul_le_mul_of_nonneg_left hθ.2 (div_nonneg Real.pi_pos.le (by positivity))

private lemma norm_solomjakWeight_le (N : ℕ) {β a r₀ : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 r₀) {θ : ℝ} (hθ : θ ∈ Set.Icc (-β) β) :
    ‖solomjakWeight N β a ((Real.log t : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ r₀ ^ N * t ^ 2 := by
  rw [norm_solomjakWeight N β a ht.1 θ]
  have hcos := cos_sector_nonneg hβ hθ
  have hexp_le :
      Real.exp (-a * Real.cos (Real.pi / (2 * β) * θ) / t ^ (Real.pi / (2 * β))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ a * Real.cos (Real.pi / (2 * β) * θ) / t ^ (Real.pi / (2 * β)) :=
      div_nonneg (mul_nonneg ha hcos) (Real.rpow_nonneg ht.1.le _)
    linarith [show -a * Real.cos (Real.pi / (2 * β) * θ) / t ^ (Real.pi / (2 * β)) =
      -(a * Real.cos (Real.pi / (2 * β) * θ) / t ^ (Real.pi / (2 * β))) by ring]
  calc t ^ (N + 2) *
        Real.exp (-a * Real.cos (Real.pi / (2 * β) * θ) / t ^ (Real.pi / (2 * β)))
      ≤ t ^ (N + 2) * 1 := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg ht.1.le _)
    _ = t ^ N * t ^ 2 := by rw [mul_one, pow_add]
    _ ≤ r₀ ^ N * t ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 N) (sq_nonneg t)

private lemma norm_solomjakWeight_zero (N : ℕ) (β a : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖solomjakWeight N β a (Real.log r : ℂ)‖ =
      r ^ (N + 2) * Real.exp (-a / r ^ (Real.pi / (2 * β))) := by
  simpa using norm_solomjakWeight N β a hr 0

private lemma norm_solomjakRayKer_pm_beta (N : ℕ) {β : ℝ} (hβ : 0 < β) (a : ℝ)
    {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s = β ∨ s = -β) :
    ‖solomjakRayKer N β a s t‖ = t ^ (N + 2) := by
  unfold solomjakRayKer
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_solomjakWeight N β a ht s]
  have hcos : Real.cos (Real.pi / (2 * β) * s) = 0 := by
    rcases hs with hs | hs <;> rw [hs]
    · rw [show Real.pi / (2 * β) * β = Real.pi / 2 by field_simp [hβ.ne'], Real.cos_pi_div_two]
    · rw [show Real.pi / (2 * β) * -β = -(Real.pi / 2) by field_simp [hβ.ne'], Real.cos_neg,
        Real.cos_pi_div_two]
  simp [hcos]

/-- Solomjak's damped log-polar sector Cauchy-integral operator associated to a bounded linear
operator `T`, polynomial degree `N`, sector radius `r₀`, half-angle `β`, and damping parameter
`a`. -/
noncomputable def solomjakSectorOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (N : ℕ) (r₀ β a : ℝ) : H →L[ℂ] H :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ((∫ t in (0 : ℝ)..r₀, solomjakRayKer N β a (-β) t •
        resolvent T ((t : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))) +
      (∫ θ in (-β)..β, solomjakArcKer N r₀ β a θ •
        resolvent T ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
      (∫ t in (0 : ℝ)..r₀, solomjakRayKer N β a β t •
        resolvent T ((t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))))

/-- Definitional unfolding lemma for `PaperLib.ContinuousLinearMap.solomjakSectorOp`. -/
theorem solomjakSectorOp_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (N : ℕ) (r₀ β a : ℝ) :
    solomjakSectorOp T N r₀ β a =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ((∫ t in (0 : ℝ)..r₀,
            (Complex.exp (((N + 2 : ℕ) : ℂ) * (Real.log t - (β : ℂ) * Complex.I)) *
              Complex.exp (-(a : ℂ) *
                Complex.exp (-(Real.pi / (2 * β) : ℂ) * (Real.log t - (β : ℂ) * Complex.I))) *
              Complex.exp (-(β : ℂ) * Complex.I)) •
              resolvent T ((t : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))) +
          (∫ θ in (-β)..β,
            (Complex.exp (((N + 2 : ℕ) : ℂ) * (Real.log r₀ + (θ : ℂ) * Complex.I)) *
              Complex.exp (-(a : ℂ) *
                Complex.exp (-(Real.pi / (2 * β) : ℂ) * (Real.log r₀ + (θ : ℂ) * Complex.I))) *
              (Complex.I * (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) •
              resolvent T ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
          (∫ t in (0 : ℝ)..r₀,
            (Complex.exp (((N + 2 : ℕ) : ℂ) * (Real.log t + (β : ℂ) * Complex.I)) *
              Complex.exp (-(a : ℂ) *
                Complex.exp (-(Real.pi / (2 * β) : ℂ) * (Real.log t + (β : ℂ) * Complex.I))) *
              Complex.exp ((β : ℂ) * Complex.I)) •
              resolvent T ((t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)))) := by
  unfold solomjakSectorOp solomjakRayKer solomjakArcKer solomjakWeight
  simp only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

/-! ### 3. Integrability, Commutant, and Resolvent-Multiplication Calculus -/

private lemma continuousAt_solomjakRayKer (N : ℕ) (β a s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (solomjakRayKer N β a s) t := by
  unfold solomjakRayKer
  have hlog : ContinuousAt (fun x : ℝ ↦ (Real.log x : ℂ) + (s : ℂ) * Complex.I) t :=
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht)).add continuousAt_const
  exact ((differentiable_solomjakWeight N β a).continuous.continuousAt.comp hlog).mul
    continuousAt_const

private lemma continuousAt_solomjakArcKer (N : ℕ) (r₀ β a θ : ℝ) :
    ContinuousAt (solomjakArcKer N r₀ β a) θ := by
  unfold solomjakArcKer
  have h1 : ContinuousAt (fun x : ℝ ↦ (Real.log r₀ : ℂ) + (x : ℂ) * Complex.I) θ := by fun_prop
  have h2 :
      ContinuousAt (fun x : ℝ ↦ Complex.I * (r₀ : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) θ := by
    fun_prop
  exact ((differentiable_solomjakWeight N β a).continuous.continuousAt.comp h1).mul h2

private lemma continuousAt_comp_ray {E : Type*} [NormedAddCommGroup E]
    {G : ℂ → E} (hG_cont : ContinuousOn G ({0}ᶜ : Set ℂ)) {s t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun x : ℝ ↦ G ((x : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) t :=
  ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
    (hG_cont.continuousAt (isOpen_compl_singleton.mem_nhds
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (Complex.exp_ne_zero _)))) (by fun_prop)

private lemma continuousAt_comp_arc {E : Type*} [NormedAddCommGroup E]
    {G : ℂ → E} (hG_cont : ContinuousOn G ({0}ᶜ : Set ℂ)) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (θ : ℝ) :
    ContinuousAt (fun x : ℝ ↦ G ((r₀ : ℂ) * Complex.exp ((x : ℂ) * Complex.I))) θ :=
  ContinuousAt.comp (f := fun x : ℝ ↦ (r₀ : ℂ) * Complex.exp ((x : ℂ) * Complex.I))
    (hG_cont.continuousAt (isOpen_compl_singleton.mem_nhds
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀) (Complex.exp_ne_zero _)))) (by fun_prop)

private lemma exists_nonneg_bound_on_compact_ray {E : Type*} [NormedAddCommGroup E]
    {G : ℂ → E} (hG : ContinuousOn G ({0}ᶜ : Set ℂ)) {a b : ℝ} (ha : 0 < a) :
    ∃ M ≥ (0 : ℝ), ∀ r ∈ Set.Icc a b, ‖G (r : ℂ)‖ ≤ M := by
  have hcont : ContinuousOn (fun r : ℝ ↦ ‖G (r : ℂ)‖) (Set.Icc a b) := fun r hr ↦
    ((hG.continuousAt (isOpen_compl_singleton.mem_nhds
      (Complex.ofReal_ne_zero.mpr (by linarith [hr.1])))).comp
        Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun r hr ↦ ?_⟩
  have h1 := hM r hr; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

private lemma integrableOn_ray_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ → E} {r₀ β a K' : ℝ} {N : ℕ}
    (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hK' : 0 ≤ K') (hG_cont : ContinuousOn G ({0}ᶜ : Set ℂ))
    {s : ℝ} (hs : s = β ∨ s = -β)
    (hG_bound : ∀ t ∈ Set.Ioc 0 r₀,
      ‖G ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ K' / t ^ N) :
    IntegrableOn
      (fun t : ℝ ↦ solomjakRayKer N β a s t • G ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
      (Set.uIcc 0 r₀) volume := by
  let f : ℝ → E :=
    fun t ↦ solomjakRayKer N β a s t • G ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
  have hcont : ContinuousOn f (Set.Ioc 0 r₀) := fun t ht ↦
    ((continuousAt_solomjakRayKer N β a s ht.1.ne').smul
      (continuousAt_comp_ray hG_cont ht.1.ne')).continuousWithinAt
  have hint_Ioc : IntegrableOn f (Set.Ioc 0 r₀) volume := by
    refine IntegrableOn.of_bound (measure_Ioc_lt_top (a := (0 : ℝ)) (b := r₀))
      (hcont.aestronglyMeasurable measurableSet_Ioc) (K' * r₀ ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htN : 0 < t ^ N := pow_pos ht.1 N
    have hfn : ‖f t‖ = t ^ (N + 2) * ‖G ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ := by
      simp [f, norm_smul, norm_solomjakRayKer_pm_beta N hβ_pos a ht.1 hs]
    rw [hfn]
    calc t ^ (N + 2) * ‖G ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖
        ≤ t ^ (N + 2) * (K' / t ^ N) :=
          mul_le_mul_of_nonneg_left (hG_bound t ht) (pow_nonneg ht.1.le _)
      _ = K' * t ^ 2 := by rw [pow_add]; field_simp [htN.ne']
      _ ≤ K' * r₀ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) hK'
  rw [Set.uIcc_of_le hr₀.le]; exact hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm

private lemma intervalIntegrable_arc_resolvent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r₀ β a : ℝ} {N : ℕ} (hr₀ : 0 < r₀) :
    IntervalIntegrable
      (fun θ : ℝ ↦
        solomjakArcKer N r₀ β a θ • resolvent T ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      volume (-β) β :=
  ContinuousOn.intervalIntegrable fun θ _ ↦
    ((continuousAt_solomjakArcKer N r₀ β a θ).smul
      (continuousAt_comp_arc (differentiableOn_resolvent_compl_zero hT_spec).continuousOn
        hr₀.ne' θ)).continuousWithinAt

private lemma commute_solomjakSectorOp
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r₀ β a K : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hK : 0 ≤ K)
    (hbdry : ∀ s : ℝ, (s = β ∨ s = -β) → ∀ t ∈ Set.Ioc 0 r₀,
      ‖resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ K / t ^ N)
    {S : H →L[ℂ] H} (hST : Commute S T) :
    Commute S (solomjakSectorOp T N r₀ β a) := by
  have hint_ray : ∀ s : ℝ, (s = β ∨ s = -β) → IntervalIntegrable
      (fun t : ℝ ↦ solomjakRayKer N β a s t •
        resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) volume 0 r₀ := fun s hs ↦
    (integrableOn_ray_piece (G := resolvent T) (N := N) (a := a) hr₀ hβ_pos hK
      (differentiableOn_resolvent_compl_zero hT_spec).continuousOn hs
      (hbdry s hs)).intervalIntegrable
  have hint_arc := intervalIntegrable_arc_resolvent hT_spec (N := N) (β := β) (a := a) hr₀
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) S
  let R : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip S
  have hcomm_smul : ∀ (c z : ℂ), L (c • resolvent T z) = R (c • resolvent T z) := by
    intro c z; change S * (c • resolvent T z) = (c • resolvent T z) * S
    rw [mul_smul_comm, smul_mul_assoc, (hST.resolvent_right z).eq]
  change L (solomjakSectorOp T N r₀ β a) = R (solomjakSectorOp T N r₀ β a)
  rw [solomjakSectorOp, map_smul, map_smul, map_sub, map_sub, map_add, map_add,
    ← L.intervalIntegral_comp_comm (hint_ray (-β) (Or.inr rfl)),
    ← R.intervalIntegral_comp_comm (hint_ray (-β) (Or.inr rfl)),
    ← L.intervalIntegral_comp_comm hint_arc, ← R.intervalIntegral_comp_comm hint_arc,
    ← L.intervalIntegral_comp_comm (hint_ray β (Or.inl rfl)),
    ← R.intervalIntegral_comp_comm (hint_ray β (Or.inl rfl))]
  simp_rw [hcomm_smul]

private lemma resolvent_mul_eq_inv_smul_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) (hrz : r - z ≠ 0) :
    resolvent T r * resolvent T z = (r - z)⁻¹ • (resolvent T z - resolvent T r) := by
  have h1 := spectrum.resolvent_sub_resolvent_eq_smul_mul
    (mem_resolventSet_of_spec_zero hT_spec hr) (mem_resolventSet_of_spec_zero hT_spec hz)
  have h2 : resolvent T z - resolvent T r = (r - z) • (resolvent T r * resolvent T z) := by
    rw [show resolvent T z - resolvent T r = -(resolvent T r - resolvent T z) by abel,
      h1, ← neg_smul, neg_sub]
  rw [h2, smul_smul, inv_mul_cancel₀ hrz, one_smul]

private lemma norm_sub_ray_ge {r t β s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) (hs : s = β ∨ s = -β) :
    (if β < Real.pi / 2 then Real.sin β else 1) * r ≤
      ‖(r : ℂ) - (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ := by
  have h := PaperLib.Complex.norm_sub_mul_exp_ge_of_angle hr ht hβ_pos hβ_le
  rcases hs with rfl | rfl
  · exact h.1
  · convert h.2 using 2; simp [Complex.ofReal_neg, neg_mul]

private lemma ray_div_split_and_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r r₀ β a K : ℝ} {N : ℕ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) (hK : 0 ≤ K)
    {s : ℝ} (hs : s = β ∨ s = -β)
    (hs_bound : ∀ t ∈ Set.Ioc 0 r₀,
      ‖resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ K / t ^ N) :
    let z : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)
    let φ : ℝ → ℂ := fun t ↦ solomjakRayKer N β a s t / ((r : ℂ) - z t)
    (∫ t in (0 : ℝ)..r₀, resolvent T (r : ℂ) * (solomjakRayKer N β a s t • resolvent T (z t))) =
      (∫ t in (0 : ℝ)..r₀, φ t • resolvent T (z t)) -
        (∫ t in (0 : ℝ)..r₀, φ t) • resolvent T (r : ℂ)
      ∧ ‖∫ t in (0 : ℝ)..r₀, φ t • resolvent T (z t)‖ ≤
          (K * r₀ ^ 3 / (if β < Real.pi / 2 then Real.sin β else 1)) / r := by
  intro z φ
  set cβ : ℝ := if β < Real.pi / 2 then Real.sin β else 1
  have hcβ_pos : 0 < cβ := by
    dsimp [cβ]; split_ifs with h
    · exact Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
    · exact one_pos
  have hden_ge : ∀ t : ℝ, 0 ≤ t → cβ * r ≤ ‖(r : ℂ) - z t‖ :=
    fun t ht ↦ norm_sub_ray_ge hr.le ht hβ_pos hβ_le hs
  have hden_ne : ∀ t : ℝ, 0 ≤ t → (r : ℂ) - z t ≠ 0 := fun t ht h0 ↦ by
    have hge := hden_ge t ht; rw [h0, norm_zero] at hge; linarith [mul_pos hcβ_pos hr]
  have hsc_cont : ContinuousOn φ (Set.Ioc 0 r₀) := fun t ht ↦
    ((continuousAt_solomjakRayKer N β a s ht.1.ne').div (by fun_prop)
      (hden_ne t ht.1.le)).continuousWithinAt
  have hbound₁ : ∀ t ∈ Set.Ioc 0 r₀, ‖φ t • resolvent T (z t)‖ ≤ K * r₀ ^ 2 / (cβ * r) := by
    intro t ht; have htN : 0 < t ^ N := pow_pos ht.1 N
    rw [norm_smul, norm_div, norm_solomjakRayKer_pm_beta N hβ_pos a ht.1 hs, div_mul_eq_mul_div]
    have hnum : t ^ (N + 2) * ‖resolvent T (z t)‖ ≤ K * r₀ ^ 2 := by
      calc _ ≤ t ^ (N + 2) * (K / t ^ N) :=
            mul_le_mul_of_nonneg_left (hs_bound t ht) (pow_nonneg ht.1.le _)
        _ = K * t ^ 2 := by rw [pow_add]; field_simp [htN.ne']
        _ ≤ K * r₀ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) hK
    exact div_le_div₀ (by positivity) hnum (mul_pos hcβ_pos hr) (hden_ge t ht.1.le)
  have hint₁ : IntervalIntegrable (fun t ↦ φ t • resolvent T (z t)) volume 0 r₀ := by
    have hcont : ContinuousOn (fun t ↦ φ t • resolvent T (z t)) (Set.Ioc 0 r₀) := fun t ht ↦
      (hsc_cont t ht).smul (continuousAt_comp_ray
        (differentiableOn_resolvent_compl_zero hT_spec).continuousOn ht.1.ne').continuousWithinAt
    have hIoc : IntegrableOn (fun t ↦ φ t • resolvent T (z t)) (Set.Ioc 0 r₀) volume :=
      IntegrableOn.of_bound (measure_Ioc_lt_top (a := (0 : ℝ)) (b := r₀))
        (hcont.aestronglyMeasurable measurableSet_Ioc) (K * r₀ ^ 2 / (cβ * r))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hbound₁ t ht)
    exact (by rw [Set.uIcc_of_le hr₀.le]; exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm :
      IntegrableOn _ (Set.uIcc 0 r₀) volume).intervalIntegrable
  have hint₂ : IntervalIntegrable (fun t ↦ φ t • resolvent T (r : ℂ)) volume 0 r₀ := by
    have hcont : ContinuousOn (fun t ↦ φ t • resolvent T (r : ℂ)) (Set.Ioc 0 r₀) :=
      hsc_cont.smul continuousOn_const
    have hIoc : IntegrableOn (fun t ↦ φ t • resolvent T (r : ℂ)) (Set.Ioc 0 r₀) volume :=
      IntegrableOn.of_bound (measure_Ioc_lt_top (a := (0 : ℝ)) (b := r₀))
        (hcont.aestronglyMeasurable measurableSet_Ioc)
        (r₀ ^ (N + 2) * ‖resolvent T (r : ℂ)‖ / (cβ * r)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_smul, norm_div, norm_solomjakRayKer_pm_beta N hβ_pos a ht.1 hs,
            div_mul_eq_mul_div]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 _) (norm_nonneg _))
            (mul_pos hcβ_pos hr) (hden_ge t ht.1.le))
    exact (by rw [Set.uIcc_of_le hr₀.le]; exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm :
      IntegrableOn _ (Set.uIcc 0 r₀) volume).intervalIntegrable
  constructor
  · rw [← intervalIntegral.integral_smul_const (f := φ),
      ← intervalIntegral.integral_sub hint₁ hint₂]
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with t _ ht
    rw [Set.uIoc_of_le hr₀.le] at ht
    have hz_ne : z t ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') (Complex.exp_ne_zero _)
    rw [mul_smul_comm, resolvent_mul_eq_inv_smul_sub hT_spec (Complex.ofReal_ne_zero.mpr hr.ne')
      hz_ne (hden_ne t ht.1.le), smul_smul, ← div_eq_mul_inv, smul_sub]
  · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r₀)
      (C := K * r₀ ^ 2 / (cβ * r)) (fun t ht ↦ hbound₁ t (by rwa [Set.uIoc_of_le hr₀.le] at ht))
    rw [sub_zero, abs_of_pos hr₀] at hle
    exact hle.trans_eq (by ring)

private lemma resolvent_mul_solomjakSectorOp_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r₀ β a K : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (ha : 0 ≤ a) (hK : 0 < K)
    (hbdry : ∀ s : ℝ, (s = β ∨ s = -β) → ∀ t ∈ Set.Ioc 0 r₀,
      ‖resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ K / t ^ N) :
    ∃ C_J > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2),
      ‖resolvent T (r : ℂ) * solomjakSectorOp T N r₀ β a -
        solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ)‖ ≤ C_J / r := by
  set cβ : ℝ := if β < Real.pi / 2 then Real.sin β else 1
  have hcβ_pos : 0 < cβ := by
    dsimp [cβ]; split_ifs with h
    · exact Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
    · exact one_pos
  have harc_cont : ContinuousOn
      (fun θ : ℝ ↦ ‖resolvent T ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      (Set.Icc (-β) β) := fun θ _ ↦
    (continuousAt_comp_arc (differentiableOn_resolvent_compl_zero hT_spec).continuousOn
      hr₀.ne' θ).norm.continuousWithinAt
  obtain ⟨M_arc, hM_arc⟩ := isCompact_Icc.exists_bound_of_continuousOn harc_cont
  set M_arc' : ℝ := max M_arc 0
  have hM_arc_le : ∀ θ ∈ Set.Icc (-β) β,
      ‖resolvent T ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M_arc' := fun θ hθ ↦
    le_trans (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM_arc θ hθ) (le_max_left _ _)
  set C_J : ℝ := (2 * Real.pi)⁻¹ *
    (2 * (K * r₀ ^ 3 / cβ) + 4 * β * r₀ ^ (N + 3) * M_arc') + 1
  have hCJ_pos : 0 < C_J := by have : 0 ≤ M_arc' := le_max_right _ _; positivity
  refine ⟨C_J, hCJ_pos, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hrr₀ : r < r₀ := by linarith [hr.2]
  have hint_ray : ∀ s : ℝ, (s = β ∨ s = -β) → IntervalIntegrable
      (fun t : ℝ ↦ solomjakRayKer N β a s t •
        resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) volume 0 r₀ := fun s hs ↦
    (integrableOn_ray_piece (G := resolvent T) (N := N) (a := a) hr₀ hβ_pos hK.le
      (differentiableOn_resolvent_compl_zero hT_spec).continuousOn hs
      (hbdry s hs)).intervalIntegrable
  have hint_arc := intervalIntegrable_arc_resolvent hT_spec (N := N) (β := β) (a := a) hr₀
  have hbot := ray_div_split_and_bound hT_spec hr_pos hr₀ hβ_pos hβ_le hK.le (s := -β) (Or.inr rfl)
    (hbdry (-β) (Or.inr rfl)) (a := a)
  have htop := ray_div_split_and_bound hT_spec hr_pos hr₀ hβ_pos hβ_le hK.le (s := β) (Or.inl rfl)
    (hbdry β (Or.inl rfl)) (a := a)
  let z_arc : ℝ → ℂ := fun θ ↦ (r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let φ_arc : ℝ → ℂ := fun θ ↦ solomjakArcKer N r₀ β a θ / ((r : ℂ) - z_arc θ)
  have harc_den_ge : ∀ θ : ℝ, r₀ / 2 ≤ ‖(r : ℂ) - z_arc θ‖ := fun θ ↦ by
    have htri := norm_sub_norm_le (z_arc θ) (r : ℂ)
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at htri
    linarith [hr.2]
  have harc_den_ne : ∀ θ : ℝ, (r : ℂ) - z_arc θ ≠ 0 :=
    fun θ h0 ↦ by have hge := harc_den_ge θ; rw [h0, norm_zero] at hge; linarith
  have hsc_arc_cont : ContinuousOn φ_arc (Set.uIcc (-β) β) := fun θ _ ↦
    ((continuousAt_solomjakArcKer N r₀ β a θ).div (by fun_prop) (harc_den_ne θ)).continuousWithinAt
  have hdiv_arc₁ : IntervalIntegrable (fun θ ↦ φ_arc θ • resolvent T (z_arc θ)) volume (-β) β :=
    ContinuousOn.intervalIntegrable fun θ hθ ↦
      (hsc_arc_cont θ hθ).smul (continuousAt_comp_arc
        (differentiableOn_resolvent_compl_zero hT_spec).continuousOn hr₀.ne' θ).continuousWithinAt
  have hdiv_arc₂ : IntervalIntegrable (fun θ ↦ φ_arc θ • resolvent T (r : ℂ)) volume (-β) β :=
    (hsc_arc_cont.smul continuousOn_const).intervalIntegrable
  have harc_eq :
      (∫ θ in (-β)..β, resolvent T (r : ℂ) * (solomjakArcKer N r₀ β a θ • resolvent T (z_arc θ))) =
      (∫ θ in (-β)..β, φ_arc θ • resolvent T (z_arc θ)) -
        (∫ θ in (-β)..β, φ_arc θ) • resolvent T (r : ℂ) := by
    rw [← intervalIntegral.integral_smul_const (f := φ_arc),
      ← intervalIntegral.integral_sub hdiv_arc₁ hdiv_arc₂]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz_ne : z_arc θ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (Complex.exp_ne_zero _)
    rw [mul_smul_comm, resolvent_mul_eq_inv_smul_sub hT_spec (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      hz_ne (harc_den_ne θ), smul_smul, ← div_eq_mul_inv, smul_sub]
  have hcauchy :
      (∫ t in (0 : ℝ)..r₀, solomjakRayKer N β a (-β) t /
        ((r : ℂ) - (t : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))) +
      (∫ θ in (-β)..β, φ_arc θ) -
      (∫ t in (0 : ℝ)..r₀, solomjakRayKer N β a β t /
        ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) =
      -(2 * (Real.pi : ℂ) * Complex.I) * solomjakWeight N β a (Real.log r) := by
    simpa [φ_arc, z_arc, solomjakRayKer, solomjakArcKer, Complex.ofReal_neg, neg_mul,
      sub_eq_add_neg] using PaperLib.Complex.sectorLogPolarCauchy_eq_neg_two_pi_I_mul
        (Ψ := solomjakWeight N β a) (r := r) (r₀ := r₀) (β := β) (C := r₀ ^ N)
        hr_pos hrr₀ hβ_pos hβ_le (differentiable_solomjakWeight N β a)
        (fun t ht θ hθ ↦ norm_solomjakWeight_le N hβ_pos ha ht hθ)
  set J_bot := ∫ t in (0 : ℝ)..r₀,
    (solomjakRayKer N β a (-β) t / ((r : ℂ) - (t : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))) •
      resolvent T ((t : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))
  set J_arc := ∫ θ in (-β)..β, φ_arc θ • resolvent T (z_arc θ)
  set J_top := ∫ t in (0 : ℝ)..r₀,
    (solomjakRayKer N β a β t / ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) •
      resolvent T ((t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (resolvent T (r : ℂ))
  have hdiff_eq : resolvent T (r : ℂ) * solomjakSectorOp T N r₀ β a -
      solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (J_bot + J_arc - J_top) := by
    change L (solomjakSectorOp T N r₀ β a) - _ = _
    rw [solomjakSectorOp, map_smul, map_sub, map_add,
      ← L.intervalIntegral_comp_comm (hint_ray (-β) (Or.inr rfl)),
      ← L.intervalIntegral_comp_comm hint_arc,
      ← L.intervalIntegral_comp_comm (hint_ray β (Or.inl rfl))]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ((∫ t in (0 : ℝ)..r₀, resolvent T (r : ℂ) * _) +
       (∫ θ in (-β)..β, resolvent T (r : ℂ) * _) -
       (∫ t in (0 : ℝ)..r₀, resolvent T (r : ℂ) * _)) - _ = _
    rw [hbot.1, harc_eq, htop.1]
    have hrearr :
        (J_bot - (∫ t in (0 : ℝ)..r₀, solomjakRayKer N β a (-β) t /
          ((r : ℂ) - (t : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))) • resolvent T (r : ℂ)) +
        (J_arc - (∫ θ in (-β)..β, φ_arc θ) • resolvent T (r : ℂ)) -
        (J_top - (∫ t in (0 : ℝ)..r₀, solomjakRayKer N β a β t /
          ((r : ℂ) - (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) • resolvent T (r : ℂ)) =
        (J_bot + J_arc - J_top) -
          (-(2 * (Real.pi : ℂ) * Complex.I) * solomjakWeight N β a (Real.log r)) •
            resolvent T (r : ℂ) := by rw [← hcauchy, sub_smul, add_smul]; abel
    have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcoeff : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (-(2 * (Real.pi : ℂ) * Complex.I) * solomjakWeight N β a (Real.log r)) =
        -solomjakWeight N β a (Real.log r) := by field_simp [h2piI_ne]
    rw [hrearr, smul_sub, smul_smul, hcoeff, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
  rw [hdiff_eq, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hJ_arc_le : ‖J_arc‖ ≤ (4 * β * r₀ ^ (N + 3) * M_arc') / r := by
    have hM' : 0 ≤ M_arc' := le_max_right _ _
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -β) (b := β)
      (C := 2 * r₀ ^ (N + 2) * M_arc') (f := fun θ ↦ φ_arc θ • resolvent T (z_arc θ))
      (fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith : -β ≤ β)] at hθ
        have hθ_mem : θ ∈ Set.Icc (-β) β := ⟨hθ.1.le, hθ.2⟩
        have hwt := norm_solomjakWeight_le N hβ_pos ha ⟨hr₀, le_rfl⟩ hθ_mem
        have hres := hM_arc_le θ hθ_mem
        rw [norm_smul, norm_div, solomjakArcKer, norm_mul, norm_mul, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le, Complex.norm_exp_ofReal_mul_I,
          mul_one, div_mul_eq_mul_div]
        have hnum : ‖solomjakWeight N β a (Real.log r₀ + (θ : ℂ) * Complex.I)‖ * r₀ *
            ‖resolvent T (z_arc θ)‖ ≤ r₀ ^ (N + 3) * M_arc' := by
          calc _ ≤ (r₀ ^ N * r₀ ^ 2) * r₀ * M_arc' := by gcongr
            _ = r₀ ^ (N + 3) * M_arc' := by ring
        calc _ ≤ (r₀ ^ (N + 3) * M_arc') / (r₀ / 2) :=
              div_le_div₀ (by positivity) hnum (half_pos hr₀) (harc_den_ge θ)
          _ = 2 * r₀ ^ (N + 2) * M_arc' := by field_simp [hr₀.ne']; ring)
    rw [show |β - -β| = 2 * β by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hle
    have h1 : 4 * β * r₀ ^ (N + 2) * M_arc' ≤ (4 * β * r₀ ^ (N + 3) * M_arc') / r :=
      (le_div_iff₀ hr_pos).mpr
        ((mul_le_mul_of_nonneg_left hrr₀.le (by positivity)).trans_eq (by ring))
    exact hle.trans (by linarith)
  have hsum_le : ‖J_bot + J_arc - J_top‖ ≤
      (2 * (K * r₀ ^ 3 / cβ) + 4 * β * r₀ ^ (N + 3) * M_arc') / r := by
    linarith [norm_sub_le (J_bot + J_arc) J_top, norm_add_le J_bot J_arc, hbot.2, htop.2, hJ_arc_le,
      show (K * r₀ ^ 3 / cβ) / r + (4 * β * r₀ ^ (N + 3) * M_arc') / r +
        (K * r₀ ^ 3 / cβ) / r =
        (2 * (K * r₀ ^ 3 / cβ) + 4 * β * r₀ ^ (N + 3) * M_arc') / r by ring]
  calc (2 * Real.pi)⁻¹ * ‖J_bot + J_arc - J_top‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * (K * r₀ ^ 3 / cβ) + 4 * β * r₀ ^ (N + 3) * M_arc') / r) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ C_J / r := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by dsimp [C_J]; linarith) hr_pos.le

private lemma exists_const_div_pow_le_mul_exp_div_rpow (C : ℝ) {r₀ β δ : ℝ} (hr₀ : 0 < r₀)
    (hβ : 0 < β) (hδ : 0 < δ) (m : ℕ) :
    ∃ C' > (0 : ℝ), ∀ r ∈ Set.Ioc 0 r₀,
      C / r ^ m ≤ C' * Real.exp (δ / r ^ (Real.pi / (2 * β))) := by
  let ρ : ℝ := Real.pi / (2 * β)
  have hρ : 0 < ρ := div_pos Real.pi_pos (mul_pos zero_lt_two hβ)
  let p : ℕ := Nat.ceil ((m : ℝ) / ρ)
  have hm_le : (m : ℝ) ≤ ρ * (p : ℝ) := by
    have hp := (div_le_iff₀ hρ).mp (Nat.le_ceil ((m : ℝ) / ρ)); linarith
  have hp_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  let B : ℝ := r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * ((p.factorial : ℝ) / δ ^ p)
  let C' : ℝ := max (max C 0 * B) 1
  refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun r hr ↦ ?_⟩
  have hr_gp : 0 < r ^ (ρ * (p : ℝ)) := Real.rpow_pos_of_pos hr.1 _
  have hr_m : 0 < r ^ m := pow_pos hr.1 m
  have hexp := Real.pow_div_factorial_le_exp (δ / r ^ ρ)
    (div_nonneg hδ.le (Real.rpow_nonneg hr.1.le ρ)) p
  have h_inv_gp : 1 / r ^ (ρ * (p : ℝ)) ≤
      ((p.factorial : ℝ) / δ ^ p) * Real.exp (δ / r ^ ρ) := by
    have h_rp : (r ^ ρ) ^ p = r ^ (ρ * (p : ℝ)) := by
      rw [← Real.rpow_natCast (r ^ ρ) p, ← Real.rpow_mul hr.1.le]
    rw [div_pow, h_rp, div_div, div_le_iff₀ (mul_pos hr_gp hp_pos)] at hexp
    rw [div_le_iff₀ hr_gp]
    have h1 := (le_div_iff₀ (pow_pos hδ p)).mpr (by linarith :
      1 * δ ^ p ≤ (p.factorial : ℝ) * Real.exp (δ / r ^ ρ) * r ^ (ρ * (p : ℝ)))
    linarith [show ((p.factorial : ℝ) * Real.exp (δ / r ^ ρ) * r ^ (ρ * (p : ℝ))) / δ ^ p =
      ((p.factorial : ℝ) / δ ^ p) * Real.exp (δ / r ^ ρ) * r ^ (ρ * (p : ℝ)) by ring]
  have h_inv_m : 1 / r ^ m ≤ B * Real.exp (δ / r ^ ρ) := by
    have h_r_ratio : r ^ (ρ * (p : ℝ)) ≤ r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * r ^ m := by
      calc r ^ (ρ * (p : ℝ)) = r ^ (ρ * (p : ℝ) - (m : ℝ)) * r ^ m := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]; ring_nf
        _ ≤ r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * r ^ m :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.1.le hr.2 (sub_nonneg.mpr hm_le))
              hr_m.le
    have h_step : 1 / r ^ m ≤ r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * (1 / r ^ (ρ * (p : ℝ))) := by
      rw [div_le_iff₀ hr_m]
      have h1 : 1 ≤ r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * r ^ m / r ^ (ρ * (p : ℝ)) :=
        (le_div_iff₀ hr_gp).mpr (by simpa using h_r_ratio)
      linarith [show r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * r ^ m / r ^ (ρ * (p : ℝ)) =
        r₀ ^ (ρ * (p : ℝ) - (m : ℝ)) * (1 / r ^ (ρ * (p : ℝ))) * r ^ m by ring]
    exact h_step.trans ((mul_le_mul_of_nonneg_left h_inv_gp
      (Real.rpow_nonneg hr₀.le _)).trans_eq (by dsimp [B]; ring))
  calc C / r ^ m ≤ max C 0 * (1 / r ^ m) := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (one_div_nonneg.mpr hr_m.le)
    _ ≤ (max C 0 * B) * Real.exp (δ / r ^ ρ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_inv_m (le_max_right C 0)
    _ ≤ C' * Real.exp (δ / r ^ ρ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ 1) (Real.exp_nonneg _)

private lemma tendsto_tail_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r₀ : ℝ} (hr₀ : 0 < r₀) {f : ℝ → E}
    (hf : IntegrableOn f (Set.uIcc 0 r₀) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..r₀, f t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..r₀, f t)) := by
  have hprim : ContinuousOn (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (Set.Icc 0 r₀) := by
    simpa [Set.uIcc_of_le hr₀.le] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := r₀) hf
  have h0 : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hwithin := (hprim 0 ⟨le_rfl, hr₀.le⟩).tendsto
    rw [intervalIntegral.integral_same] at hwithin
    exact hwithin.mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hr₀) Set.Ioo_subset_Icc_self))
  refine (by simpa using tendsto_const_nhds.sub h0 :
    Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..r₀, f t) - ∫ t in (0 : ℝ)..ε, f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..r₀, f t))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
  have hε_mem : ε ∈ Set.uIcc 0 r₀ := by rw [Set.uIcc_of_le hr₀.le]; exact ⟨hε.1.le, hε.2.le⟩
  exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hε_mem))
    (hf.intervalIntegrable.mono_set (Set.uIcc_subset_uIcc hε_mem right_mem_uIcc)))).symm

private lemma solomjakSectorOp_sq_eq_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0})
    {r₀ β a b K M : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (hβ_pos : 0 < β) (hK : 0 < K)
    (hba : b < a) (hM : 0 < M)
    (hbdry : ∀ s : ℝ, (s = β ∨ s = -β) → ∀ t ∈ Set.Ioc 0 r₀,
      ‖resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ K / t ^ N)
    (hF_bound : ∀ r ∈ Set.Ioc 0 r₀, ∀ θ ∈ Set.Icc (-β) β,
      ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          solomjakSectorOp T N r₀ β a‖ ≤
        (M / r ^ N) * Real.exp (b * Real.cos (Real.pi / (2 * β) * θ) /
          r ^ (Real.pi / (2 * β)))) :
    solomjakSectorOp T N r₀ β a * solomjakSectorOp T N r₀ β a = 0 := by
  set A : H →L[ℂ] H := solomjakSectorOp T N r₀ β a
  set ρ : ℝ := Real.pi / (2 * β)
  let R_A : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip A
  let F : ℂ → (H →L[ℂ] H) := fun z ↦ resolvent T z * A
  have hF_diff : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ) :=
    fun z hz ↦ R_A.differentiableAt.comp_differentiableWithinAt z
      (differentiableOn_resolvent_compl_zero hT_spec z hz)
  have hint_ray : ∀ s : ℝ, (s = β ∨ s = -β) → IntervalIntegrable
      (fun t : ℝ ↦ solomjakRayKer N β a s t •
        resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) volume 0 r₀ := fun s hs ↦
    (integrableOn_ray_piece (G := resolvent T) (N := N) (a := a) hr₀ hβ_pos hK.le
      (differentiableOn_resolvent_compl_zero hT_spec).continuousOn hs
      (hbdry s hs)).intervalIntegrable
  have hint_arc := intervalIntegrable_arc_resolvent hT_spec (N := N) (β := β) (a := a) hr₀
  let fbot : ℝ → (H →L[ℂ] H) := fun t ↦
    solomjakRayKer N β a (-β) t • F ((t : ℂ) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I))
  let ftop : ℝ → (H →L[ℂ] H) := fun t ↦
    solomjakRayKer N β a β t • F ((t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
  let outer : H →L[ℂ] H := ∫ θ in (-β)..β,
    solomjakArcKer N r₀ β a θ • F ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let inner : ℝ → (H →L[ℂ] H) := fun ε ↦ ∫ θ in (-β)..β,
    solomjakArcKer N ε β a θ • F ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hAA : A * A = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ((∫ t in (0 : ℝ)..r₀, fbot t) + outer - (∫ t in (0 : ℝ)..r₀, ftop t)) := by
    change R_A A = _
    rw [show A = solomjakSectorOp T N r₀ β a from rfl, solomjakSectorOp, map_smul, map_sub, map_add,
      ← R_A.intervalIntegral_comp_comm (hint_ray (-β) (Or.inr rfl)),
      ← R_A.intervalIntegral_comp_comm hint_arc,
      ← R_A.intervalIntegral_comp_comm (hint_ray β (Or.inl rfl))]; rfl
  have hF_ray_int : ∀ s : ℝ, (s = β ∨ s = -β) → IntegrableOn
      (fun t : ℝ ↦ solomjakRayKer N β a s t • F ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
      (Set.uIcc 0 r₀) volume := fun s hs ↦
    integrableOn_ray_piece (G := F) (N := N) (a := a) hr₀ hβ_pos
      (mul_nonneg hK.le (norm_nonneg A)) hF_diff.continuousOn hs (fun t ht ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_right (hbdry s hs t ht) (norm_nonneg A)).trans_eq (by ring)))
  have hlim_bdry :
      Tendsto (fun ε : ℝ ↦ (∫ t in ε..r₀, fbot t) + outer - (∫ t in ε..r₀, ftop t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫ t in (0 : ℝ)..r₀, fbot t) + outer - (∫ t in (0 : ℝ)..r₀, ftop t))) :=
    ((tendsto_tail_integral hr₀ (hF_ray_int (-β) (Or.inr rfl))).add tendsto_const_nhds).sub
      (tendsto_tail_integral hr₀ (hF_ray_int β (Or.inl rfl)))
  have hinner_zero : Tendsto inner (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖inner ε‖ ≤ 2 * β * M * ε ^ 3 := by
      filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -β) (b := β)
        (C := M * ε ^ 3)
        (f := fun θ : ℝ ↦
          solomjakArcKer N ε β a θ • F ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (fun θ hθ ↦ by
          rw [Set.uIoc_of_le (by linarith : -β ≤ β)] at hθ
          have hθ_mem : θ ∈ Set.Icc (-β) β := ⟨hθ.1.le, hθ.2⟩
          have hwt := norm_solomjakWeight N β a hε_pos θ
          have hF := hF_bound ε ⟨hε_pos, hε.2.le⟩ θ hθ_mem
          have hεN : 0 < ε ^ N := pow_pos hε_pos N
          have hcos := cos_sector_nonneg hβ_pos hθ_mem
          have hexp_le :
              Real.exp (-a * Real.cos (ρ * θ) / ε ^ ρ) * Real.exp (b * Real.cos (ρ * θ) / ε ^ ρ)
                ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]
            have hnn : 0 ≤ (a - b) * Real.cos (ρ * θ) / ε ^ ρ :=
              div_nonneg (mul_nonneg (sub_pos.mpr hba).le hcos) (Real.rpow_nonneg hε_pos.le _)
            linarith [show -a * Real.cos (ρ * θ) / ε ^ ρ + b * Real.cos (ρ * θ) / ε ^ ρ =
              -((a - b) * Real.cos (ρ * θ) / ε ^ ρ) by ring]
          rw [norm_smul, solomjakArcKer, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hε_pos.le, Complex.norm_exp_ofReal_mul_I,
            mul_one, hwt]
          calc ε ^ (N + 2) * Real.exp (-a * Real.cos (ρ * θ) / ε ^ ρ) * ε *
                ‖F ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
              ≤ ε ^ (N + 2) * Real.exp (-a * Real.cos (ρ * θ) / ε ^ ρ) * ε *
                  ((M / ε ^ N) * Real.exp (b * Real.cos (ρ * θ) / ε ^ ρ)) := by gcongr
            _ = M * ε ^ 3 *
                  (Real.exp (-a * Real.cos (ρ * θ) / ε ^ ρ) *
                    Real.exp (b * Real.cos (ρ * θ) / ε ^ ρ)) := by
                rw [pow_add]; field_simp [hεN.ne']
            _ ≤ M * ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = M * ε ^ 3 := mul_one _)
      rw [show |β - -β| = 2 * β by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hle
      exact hle.trans_eq (by ring)
    have hcont : Continuous (fun ε : ℝ ↦ 2 * β * M * ε ^ 3) := by fun_prop
    exact squeeze_zero_norm' hbound
      (by simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hlim_zero :
      Tendsto (fun ε : ℝ ↦ (∫ t in ε..r₀, fbot t) + outer - (∫ t in ε..r₀, ftop t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hinner_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
    simpa [fbot, ftop, outer, inner, solomjakRayKer, solomjakArcKer, Complex.ofReal_neg, neg_mul,
      sub_eq_add_neg] using
      (PaperLib.Complex.sectorLogPolarBoundary_eq_innerArc hε.1 hε.2 hβ_pos
        (differentiable_solomjakWeight N β a) hF_diff).symm
  rw [hAA, tendsto_nhds_unique hlim_bdry hlim_zero, smul_zero]

/-! ### 4. Nilpotent Bicommutant and Hyperinvariant Subspace Theorems -/

/-- **Solomjak's nilpotent bicommutant theorem on a unit sector**: if `T` is a nonzero
quasinilpotent bounded linear operator (`spectrum ℂ T = {0}`) on a complex Banach space whose
resolvent satisfies a critical-order exponential bound `C₀ * exp (c₀ / r ^ (π / (2 β)))` in the
unit sector `0 < r < 1, |θ| < β` and a polynomial bound `K / r ^ N` on the complementary sector
`β ≤ |θ| ≤ π`, then there exists a nonzero nilpotent operator `A` in the bicommutant of `T`. -/
theorem exists_nilpotent_bicommutant_of_unit_sector_resolvent_bounds
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_ne : T ≠ 0) (hT_spec : spectrum ℂ T = {0})
    {β C₀ c₀ K : ℝ} {N : ℕ}
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hK : 0 < K)
    (h_sec : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (-β) β,
      ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C₀ * Real.exp (c₀ / r ^ (Real.pi / (2 * β))))
    (h_comp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, β ≤ |θ| → |θ| ≤ Real.pi →
      ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ K / r ^ N) :
    ∃ A : H →L[ℂ] H, A ≠ 0 ∧ (∃ m : ℕ, A ^ m = 0) ∧
      ∀ S : H →L[ℂ] H, Commute S T → Commute S A := by
  let r₀ : ℝ := 1 / 2
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have hr₀_lt : r₀ < 1 := by norm_num [r₀]
  let ρ : ℝ := Real.pi / (2 * β)
  have hT_diff : DifferentiableOn ℂ (resolvent T) ({0}ᶜ : Set ℂ) :=
    differentiableOn_resolvent_compl_zero hT_spec
  have hbdry_s : ∀ s : ℝ, (s = β ∨ s = -β) → ∀ t ∈ Set.Ioc 0 r₀,
      ‖resolvent T ((t : ℂ) * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ K / t ^ N := by
    intro s hs t ht
    have hts : |s| = β := by rcases hs with rfl | rfl <;> simp [abs_of_pos hβ_pos]
    exact h_comp t ⟨ht.1, lt_of_le_of_lt ht.2 hr₀_lt⟩ s hts.ge (hts.le.trans hβ_le)
  have hbdry_pair : ∀ r ∈ Set.Ioc 0 r₀,
      ‖resolvent T ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))‖ ≤ K / r ^ N ∧
      ‖resolvent T ((r : ℂ) * Complex.exp (-(β : ℂ) * Complex.I))‖ ≤ K / r ^ N := fun r hr ↦
    ⟨hbdry_s β (Or.inl rfl) r hr,
     by simpa [Complex.ofReal_neg, neg_mul] using hbdry_s (-β) (Or.inr rfl) r hr⟩
  have hsec_r₀ : ∀ r ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Ioo (-β) β,
      ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C₀ * Real.exp (c₀ / r ^ ρ) :=
    fun r hr θ hθ ↦ h_sec r ⟨hr.1, lt_trans hr.2 hr₀_lt⟩ θ hθ
  let S_type : Set ℝ :=
    {a : ℝ | 0 ≤ a ∧ ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioc 0 r₀,
      ‖resolvent T (r : ℂ)‖ ≤ C * Real.exp (a / r ^ ρ)}
  have hS_ne : S_type.Nonempty := ⟨c₀, hc₀.le, C₀, hC₀, fun r hr ↦ by
    simpa using h_sec r ⟨hr.1, lt_of_le_of_lt hr.2 hr₀_lt⟩ 0 ⟨neg_lt_zero.mpr hβ_pos, hβ_pos⟩⟩
  have hS_bdd : BddBelow S_type := ⟨0, fun _ ha ↦ ha.1⟩
  let τ : ℝ := sInf S_type
  rcases eq_or_lt_of_le (le_csInf hS_ne fun _ ha ↦ ha.1) with hτ0 | hτ_pos
  · have hzero : ∀ ε > (0 : ℝ), ∃ C_ε > (0 : ℝ), ∀ r ∈ Set.Ioc 0 r₀,
        ‖resolvent T (r : ℂ)‖ ≤ C_ε * Real.exp (ε / r ^ ρ) := by
      intro ε hε
      obtain ⟨a, ⟨_, C_ε, hC_ε, hba⟩, ha_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (by linarith : τ < ε)
      refine ⟨C_ε, hC_ε, fun r hr ↦ (hba r hr).trans ?_⟩
      gcongr; exact Real.rpow_nonneg hr.1.le ρ
    obtain ⟨M₁, _, hM₁⟩ := PaperLib.Complex.norm_le_of_sector_zero_type_phragmenLindelof
      hr₀ hβ_pos hβ_le hT_diff hbdry_pair hsec_r₀ hzero
    have hpoly : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ → ‖resolvent T z‖ ≤ max M₁ K / ‖z‖ ^ N := by
      intro z hz_ne hz_le; have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      by_cases harg : |z.arg| ≤ β
      · exact (hM₁ ‖z‖ ⟨hz_pos, hz_le⟩ z.arg (abs_le.mp harg)).trans
          (div_le_div_of_nonneg_right (le_max_left M₁ K) (pow_nonneg hz_pos.le N))
      · exact (h_comp ‖z‖ ⟨hz_pos, lt_of_le_of_lt hz_le hr₀_lt⟩ z.arg (le_of_not_ge harg)
          (Complex.abs_arg_le_pi z)).trans
          (div_le_div_of_nonneg_right (le_max_right M₁ K) (pow_nonneg hz_pos.le N))
    exact ⟨T, hT_ne, ⟨N + 1, pow_succ_eq_zero_of_norm_resolvent_le_div_pow hT_spec hr₀ hpoly⟩,
      fun _ hST ↦ hST⟩
  · let a : ℝ := (2 / 3 : ℝ) * τ
    have ha_pos : 0 < a := by positivity
    let A : H →L[ℂ] H := solomjakSectorOp T N r₀ β a
    have hA_comm : ∀ S : H →L[ℂ] H, Commute S T → Commute S A :=
      fun _ hST ↦ commute_solomjakSectorOp hT_spec hr₀ hβ_pos hK.le hbdry_s hST
    obtain ⟨C_J, hCJ_pos, hCJ⟩ := resolvent_mul_solomjakSectorOp_bound hT_spec hr₀ hβ_pos hβ_le
      ha_pos.le hK hbdry_s
    have hA_ne : A ≠ 0 := by
      intro hA0
      obtain ⟨M_mid, hM_mid_nn, hM_mid⟩ :=
        exists_nonneg_bound_on_compact_ray hT_diff.continuousOn (half_pos hr₀) (b := r₀)
      let C' : ℝ := max C_J (M_mid * r₀ ^ (N + 3))
      have hC'_pos : 0 < C' := lt_of_lt_of_le hCJ_pos (le_max_left _ _)
      have hbound_all : ∀ r ∈ Set.Ioc 0 r₀,
          ‖resolvent T (r : ℂ)‖ ≤ (C' / r ^ (N + 3)) * Real.exp (a / r ^ ρ) := by
        intro r hr; by_cases hr_half : r < r₀ / 2
        · have h1 : ‖resolvent T (r : ℂ) * A -
              solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ)‖ ≤ C_J / r :=
            hCJ r ⟨hr.1, hr_half⟩
          rw [hA0, mul_zero, zero_sub, norm_neg, norm_smul,
            norm_solomjakWeight_zero N β a hr.1] at h1
          have h2 : ‖resolvent T (r : ℂ)‖ ≤ (C_J / r ^ (N + 3)) * Real.exp (a / r ^ ρ) := by
            refine ((le_div_iff₀' (mul_pos (pow_pos hr.1 _) (Real.exp_pos _))).mpr h1).trans_eq ?_
            rw [neg_div, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, div_div,
              show r * r ^ (N + 2) = r ^ (N + 3) by ring]
          exact h2.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.1.le _))
            (Real.exp_pos _).le)
        · have hr_pow_pos : 0 < r ^ (N + 3) := pow_pos hr.1 _
          have h2 : M_mid ≤ C' / r ^ (N + 3) := (le_div_iff₀ hr_pow_pos).mpr
            ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 _) hM_mid_nn).trans
              (le_max_right _ _))
          exact ((hM_mid r ⟨le_of_not_gt hr_half, hr.2⟩).trans h2).trans
            (le_mul_of_one_le_right (div_nonneg hC'_pos.le hr_pow_pos.le)
              (Real.one_le_exp (div_nonneg ha_pos.le (Real.rpow_nonneg hr.1.le ρ))))
      obtain ⟨C'', hC''_pos, hC''⟩ := exists_const_div_pow_le_mul_exp_div_rpow C' hr₀ hβ_pos
        (by dsimp [a]; linarith : 0 < (τ - a) / 2) (N + 3)
      have hle_inf : τ ≤ (a + τ) / 2 := csInf_le hS_bdd
        ⟨by dsimp [a]; linarith, C'', hC''_pos, fun r hr ↦ by
          calc ‖resolvent T (r : ℂ)‖
              ≤ (C' / r ^ (N + 3)) * Real.exp (a / r ^ ρ) := hbound_all r hr
            _ ≤ (C'' * Real.exp (((τ - a) / 2) / r ^ ρ)) * Real.exp (a / r ^ ρ) :=
                mul_le_mul_of_nonneg_right (hC'' r hr) (Real.exp_pos _).le
            _ = C'' * Real.exp (((a + τ) / 2) / r ^ ρ) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring⟩
      dsimp [a] at hle_inf; linarith
    let b : ℝ := (7 / 12 : ℝ) * τ
    have hb_pos : 0 < b := by positivity
    have hba : b < a := by dsimp [a, b]; linarith
    obtain ⟨c₁, ⟨_, C₁, hC₁_pos, hc₁_bound⟩, hc₁_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp
      (by linarith : τ < (7 / 6 : ℝ) * τ)
    obtain ⟨C_J', _, hCJ'⟩ := exists_const_div_pow_le_mul_exp_div_rpow C_J hr₀ hβ_pos hb_pos 1
    have hF_diff : DifferentiableOn ℂ (fun z ↦ resolvent T z * A) ({0}ᶜ : Set ℂ) :=
      fun z hz ↦ ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip A
        ).differentiableAt.comp_differentiableWithinAt z (hT_diff z hz)
    obtain ⟨M_midA, hM_midA_nn, hM_midA⟩ :=
      exists_nonneg_bound_on_compact_ray hF_diff.continuousOn (half_pos hr₀) (b := r₀)
    let C_ray : ℝ := max (C_J' + r₀ ^ (N + 2) * C₁) M_midA
    have hray_A : ∀ r ∈ Set.Ioc 0 r₀,
        ‖resolvent T (r : ℂ) * A‖ ≤ C_ray * Real.exp (b / r ^ ρ) := by
      intro r hr; by_cases hr_half : r < r₀ / 2
      · have htri : ‖resolvent T (r : ℂ) * A‖ ≤
            ‖resolvent T (r : ℂ) * A - solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ)‖ +
            ‖solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ)‖ := by
          simpa using norm_add_le
            (resolvent T (r : ℂ) * A - solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ))
            (solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ))
        have hterm1 : ‖resolvent T (r : ℂ) * A -
            solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ)‖ ≤
            C_J' * Real.exp (b / r ^ ρ) :=
          (hCJ r ⟨hr.1, hr_half⟩).trans (by simpa [pow_one] using hCJ' r hr)
        have hterm2 : ‖solomjakWeight N β a (Real.log r) • resolvent T (r : ℂ)‖ ≤
            (r₀ ^ (N + 2) * C₁) * Real.exp (b / r ^ ρ) := by
          rw [norm_smul, norm_solomjakWeight_zero N β a hr.1]
          have hmul : Real.exp (-a / r ^ ρ) * Real.exp (c₁ / r ^ ρ) ≤ Real.exp (b / r ^ ρ) := by
            rw [← Real.exp_add, ← add_div]
            exact Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (by dsimp [a, b]; linarith) (Real.rpow_nonneg hr.1.le ρ))
          calc r ^ (N + 2) * Real.exp (-a / r ^ ρ) * ‖resolvent T (r : ℂ)‖
              ≤ r ^ (N + 2) * Real.exp (-a / r ^ ρ) * (C₁ * Real.exp (c₁ / r ^ ρ)) :=
                mul_le_mul_of_nonneg_left (hc₁_bound r hr)
                  (mul_nonneg (pow_nonneg hr.1.le _) (Real.exp_pos _).le)
            _ = (r ^ (N + 2) * C₁) * (Real.exp (-a / r ^ ρ) * Real.exp (c₁ / r ^ ρ)) := by ring
            _ ≤ (r₀ ^ (N + 2) * C₁) * Real.exp (b / r ^ ρ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2 _) hC₁_pos.le)
                  hmul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  (mul_nonneg (pow_nonneg hr₀.le _) hC₁_pos.le)
        exact (by linarith : ‖resolvent T (r : ℂ) * A‖ ≤
            (C_J' + r₀ ^ (N + 2) * C₁) * Real.exp (b / r ^ ρ)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · exact ((hM_midA r ⟨le_of_not_gt hr_half, hr.2⟩).trans (le_mul_of_one_le_right hM_midA_nn
          (Real.one_le_exp (div_nonneg hb_pos.le (Real.rpow_nonneg hr.1.le ρ))))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hF_bdry : ∀ r ∈ Set.Ioc 0 r₀,
        ‖resolvent T ((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) * A‖ ≤ K * ‖A‖ / r ^ N ∧
        ‖resolvent T ((r : ℂ) * Complex.exp (-(β : ℂ) * Complex.I)) * A‖ ≤ K * ‖A‖ / r ^ N :=
      fun r hr ↦
        ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_right (hbdry_pair r hr).1 (norm_nonneg A)).trans_eq (by ring)),
         (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_right (hbdry_pair r hr).2 (norm_nonneg A)).trans_eq (by ring))⟩
    have hF_sec : ∀ r ∈ Set.Ioo 0 r₀, ∀ θ ∈ Set.Ioo (-β) β,
        ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * A‖ ≤
          (C₀ * ‖A‖) * Real.exp (c₀ / r ^ ρ) := fun r hr θ hθ ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hsec_r₀ r hr θ hθ) (norm_nonneg A)).trans_eq (by ring))
    obtain ⟨M, hM_pos, hM⟩ := PaperLib.Complex.norm_le_of_sector_critical_phragmenLindelof
      hr₀ hβ_pos hβ_le hb_pos.le hF_diff hF_bdry hF_sec hray_A
    exact ⟨A, hA_ne, ⟨2, by
      rw [sq]; exact solomjakSectorOp_sq_eq_zero hT_spec hr₀ hβ_pos hK hba hM_pos hbdry_s hM⟩,
      hA_comm⟩

/-- **Solomjak's hyperinvariant subspace theorem on a unit sector**: under the resolvent growth
hypotheses of `ContinuousLinearMap.exists_nilpotent_bicommutant_of_unit_sector_resolvent_bounds`,
`T` admits a proper nonzero closed hyperinvariant subspace. -/
theorem exists_hyperinvariantSubspace_of_unit_sector_resolvent_bounds
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_ne : T ≠ 0) (hT_spec : spectrum ℂ T = {0})
    {β C₀ c₀ K : ℝ} {N : ℕ}
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hK : 0 < K)
    (h_sec : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (-β) β,
      ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C₀ * Real.exp (c₀ / r ^ (Real.pi / (2 * β))))
    (h_comp : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, β ≤ |θ| → |θ| ≤ Real.pi →
      ‖resolvent T ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ K / r ^ N) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  classical
  obtain ⟨A, hA_ne, hnil, hA_comm⟩ :=
    exists_nilpotent_bicommutant_of_unit_sector_resolvent_bounds
      hT_ne hT_spec hβ_pos hβ_le hC₀ hc₀ hK h_sec h_comp
  let m₀ : ℕ := Nat.find hnil
  have hm₀_eq : A ^ m₀ = 0 := Nat.find_spec hnil
  have hm₀_ge_two : 2 ≤ m₀ := by
    by_contra hlt; interval_cases m₀
    · rw [pow_zero] at hm₀_eq
      exact hA_ne (by ext x; simpa using DFunLike.congr_fun hm₀_eq (A x))
    · rw [pow_one] at hm₀_eq; exact hA_ne hm₀_eq
  have hex : ∃ u : H, (A ^ (m₀ - 1)) u ≠ 0 := by
    by_contra hall; push Not at hall
    exact Nat.find_min hnil (by omega) (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ := hex
  have hAu : A ((A ^ (m₀ - 1)) u) = 0 := by
    have hmul : A * A ^ (m₀ - 1) = A ^ m₀ := by
      conv_rhs => rw [show m₀ = (m₀ - 1) + 1 by omega, pow_succ']
    change (A * A ^ (m₀ - 1)) u = 0; rw [hmul, hm₀_eq]; rfl
  let M : Submodule ℂ H := LinearMap.ker A.toLinearMap
  have hM_closed : IsClosed (M : Set H) := by
    have heq : (M : Set H) = A ⁻¹' {0} := by ext x; simp [M]
    rw [heq]; exact isClosed_singleton.preimage A.continuous
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ by
    have hvM : (A ^ (m₀ - 1)) u ∈ M := hAu
    rw [hbot, Submodule.mem_bot] at hvM; exact hu hvM
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ hA_ne (by
    ext x; have hxM : x ∈ M := by simp [htop]
    simpa [M] using hxM)
  refine ⟨M, hM_closed, hM_ne_bot, hM_ne_top, fun S hST ↦ ?_⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  have hAx : A x = 0 := hx
  change A (S x) = 0
  have hASx : A (S x) = S (A x) := (DFunLike.congr_fun (hA_comm S hST).eq x).symm
  rw [hASx, hAx, map_zero]

end PaperLib.ContinuousLinearMap
