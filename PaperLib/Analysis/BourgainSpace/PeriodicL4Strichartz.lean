/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicL4Conv

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Bourgain's Periodic $L^4_{x,t}$ Airy Strichartz Estimate

Physical-space Bourgain periodic $L^4_{x,t}$ Airy Strichartz estimate
$\|u\|_{L^4((0, 2\pi L] \times \mathbb{R})} \le C(\alpha) \|u\|_{X^{0, 1/3}_{\alpha, L}}$
uniform in the period $L \ge 1$, together with its four-fold (and reflected zero-sum)
spacetime convolution pairings for possibly distinct nonzero dispersions $\rho_1, \rho_2 \ne 0$.

## Main declarations

* `MeasureTheory.exists_L4_airy_strichartz`.
* `MeasureTheory.exists_lintegral_spacetimeConvENN_mul_le`,
  `MeasureTheory.exists_lintegral_spacetimeConvENN_mul_neg_le`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal NNReal Convolution

section BourgainL4Strichartz

private theorem norm_cexp_scaledFreq_l4 (L : ℝ) (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖ = 1 := by
  rw [show Complex.I * (scaledFreq L k : ℂ) * (x : ℂ) = ((scaledFreq L k * x : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private def strichConvEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
  ⟨fun p ↦ (p.2, p.1 - p.2), fun p ↦ (p.1 + p.2, p.1),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

private theorem summable_norm_freqConv_invFourierTime (L : ℝ) {u : ℤ → ℝ → ℂ} {t : ℝ}
    (hu_sum : Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) :
    Summable (fun k : ℤ ↦ ‖PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
      (fun j ↦ invFourierTime (u j) t) k‖) := by
  have hprod' : Summable (fun p : ℤ × ℤ ↦
      ‖invFourierTime (u p.2) t‖ * ‖invFourierTime (u (p.1 - p.2)) t‖) :=
    strichConvEquiv.summable_iff.2
      (hu_sum.mul_of_nonneg hu_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  refine (hprod'.prod.mul_left (2 * Real.pi * posScale L)⁻¹).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [PeriodicSobolev.freqConv_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity [posScale_pos L])]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [posScale_pos L])
  exact (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hprod'.prod_factor k)).trans_eq
    (tsum_congr fun _ ↦ norm_mul _ _)

private theorem periodicSpacetimeEval_sq_eq_freqConv (L : ℝ) {u : ℤ → ℝ → ℂ} {t : ℝ}
    (hu_sum : Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) (x : ℝ) :
    periodicSpacetimeEval L u x t ^ 2 = ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k : ℤ, PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
        (fun j ↦ invFourierTime (u j) t) k *
        Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) := by
  have hfa : Summable (fun k : ℤ ↦
      ‖invFourierTime (u k) t * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖) := by
    simpa only [norm_mul, norm_cexp_scaledFreq_l4, mul_one] using hu_sum
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (invFourierTime (u p.1) t * Complex.exp (Complex.I * (scaledFreq L p.1 : ℂ) * x)) *
        (invFourierTime (u p.2) t * Complex.exp (Complex.I * (scaledFreq L p.2 : ℂ) * x))) :=
    (hfa.mul_of_nonneg hfa (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
      fun _ ↦ by rw [norm_mul]
  have hterm (p : ℤ × ℤ) :
      invFourierTime (u (strichConvEquiv p).1) t *
          Complex.exp (Complex.I * (scaledFreq L (strichConvEquiv p).1 : ℂ) * x) *
        (invFourierTime (u (strichConvEquiv p).2) t *
          Complex.exp (Complex.I * (scaledFreq L (strichConvEquiv p).2 : ℂ) * x)) =
      invFourierTime (u p.2) t * invFourierTime (u (p.1 - p.2)) t *
        Complex.exp (Complex.I * (scaledFreq L p.1 : ℂ) * x) := by
    simp only [strichConvEquiv, Equiv.coe_fn_mk]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    have hsf : scaledFreq L p.1 = scaledFreq L p.2 + scaledFreq L (p.1 - p.2) := by
      rw [← scaledFreq_add, add_sub_cancel]
    rw [hsf]; push_cast; ring
  have hprod' := (strichConvEquiv.summable_iff.2 hprod).congr hterm
  rw [sq, periodicSpacetimeEval_apply, mul_mul_mul_comm,
    tsum_mul_tsum_of_summable_norm hfa hfa, ← strichConvEquiv.tsum_eq, tsum_congr hterm,
    hprod'.tsum_prod]
  simp only [PeriodicSobolev.freqConv_apply, mul_assoc, ← tsum_mul_left, ← tsum_mul_right]

private theorem lintegral_Ioc_enorm_pow_four_periodicEval {L : ℝ} (hL0 : 0 < L) {u : ℤ → ℝ → ℂ}
    {t : ℝ} (hu_sum : Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) :
    ∫⁻ x in Ioc 0 (2 * Real.pi * L), ‖periodicSpacetimeEval L u x t‖ₑ ^ (4 : ℝ) =
      ∫⁻ k : ℤ, ‖PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
        (fun j ↦ invFourierTime (u j) t) k‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L := by
  have h4 (x : ℝ) : ‖periodicSpacetimeEval L u x t‖ₑ ^ (4 : ℝ) =
      ‖((2 * Real.pi * posScale L)⁻¹ : ℝ) *
        ∑' k : ℤ, PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
          (fun j ↦ invFourierTime (u j) t) k *
          Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖ₑ ^ (2 : ℝ) := by
    rw [← periodicSpacetimeEval_sq_eq_freqConv L hu_sum x, sq, eNorm_mul,
      show ‖periodicSpacetimeEval L u x t‖ₑ * ‖periodicSpacetimeEval L u x t‖ₑ =
          ‖periodicSpacetimeEval L u x t‖ₑ ^ (2 : ℝ) by
        rw [← ENNReal.rpow_one ‖periodicSpacetimeEval L u x t‖ₑ,
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one]; norm_num,
      ← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num]
  rw [lintegral_congr h4]
  exact lintegral_Ioc_enorm_sq_periodicEval hL0 (summable_norm_freqConv_invFourierTime L hu_sum)

private theorem measurable_and_lintegral_freqConv_invFourierTime_le {L : ℝ} (hL0 : 0 < L)
    {u : ℤ → ℝ → ℂ} (hu_meas : ∀ k : ℤ, Measurable (u k))
    (hu_int : ∀ k : ℤ, Integrable (u k) volume) (hu_L2 : ∀ k : ℤ, MemLp (u k) 2 volume)
    (hu_sum : ∀ t : ℝ, Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) (k : ℤ) :
    Measurable (fun t : ℝ ↦ ‖PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
        (fun j ↦ invFourierTime (u j) t) k‖ₑ ^ (2 : ℝ)) ∧
      ∫⁻ t : ℝ, ‖PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
          (fun j ↦ invFourierTime (u j) t) k‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
          ∫⁻ τ : ℝ, spacetimeConvENN L (fun k τ ↦ ‖u k τ‖ₑ) (fun k τ ↦ ‖u k τ‖ₑ) k τ ^
            (2 : ℝ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let w : ℤ → ℝ → ℂ := fun k₁ ↦ u k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] u (k - k₁)
  have hw_int (k₁ : ℤ) : Integrable (w k₁) volume :=
    (hu_int k₁).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (hu_int (k - k₁))
  have hw_L2 (k₁ : ℤ) : MemLp (w k₁) 2 volume := by
    have h1 : ∫⁻ τ₁ : ℝ, ‖u k₁ τ₁‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
      have hlt := (hu_L2 k₁).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hu_meas k₁).aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
      intro h; rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
    have h2 : ∫⁻ τ₂ : ℝ, ‖u (k - k₁) τ₂‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
      have hlt := (hu_L2 (k - k₁)).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hu_meas (k - k₁)).aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
      intro h; rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
    set C₀ : ℝ≥0∞ := (∫⁻ τ₁ : ℝ, ‖u k₁ τ₁‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫⁻ τ₂ : ℝ, ‖u (k - k₁) τ₂‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    have hC₀_fin : C₀ ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) h1)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) h2)
    have hpt_le (τ : ℝ) : ‖w k₁ τ‖ₑ ≤ C₀ := by
      calc ‖w k₁ τ‖ₑ
          ≤ ∫⁻ τ₁ : ℝ, ‖u k₁ τ₁‖ₑ * ‖u (k - k₁) (τ - τ₁)‖ₑ :=
            (eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun τ₁ ↦ eNorm_mul _ _)
        _ ≤ C₀ := by
            have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
              (f := fun τ₁ ↦ ‖u k₁ τ₁‖ₑ) (g := fun τ₁ ↦ ‖u (k - k₁) (τ - τ₁)‖ₑ)
              (hu_meas k₁).eNorm.aemeasurable
              ((hu_meas (k - k₁)).comp (measurable_const.sub measurable_id)).eNorm.aemeasurable
            rwa [lintegral_sub_left_eq_self (fun τ₂ ↦ ‖u (k - k₁) τ₂‖ₑ ^ (2 : ℝ)) τ] at hcs
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hw_int k₁).1, ENNReal.toReal_ofNat]
    have hle : ∫⁻ τ : ℝ, ‖w k₁ τ‖ₑ ^ (2 : ℝ) ≤ C₀ * ∫⁻ τ : ℝ, ‖w k₁ τ‖ₑ := by
      rw [← lintegral_const_mul' _ _ hC₀_fin]
      refine lintegral_mono fun τ ↦ ?_
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
        ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one, ENNReal.rpow_one]
      exact mul_le_mul_left (hpt_le τ) _
    exact (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC₀_fin (hw_int k₁).2.ne) hle)).lt_top
  let S : ℕ → ℝ → ℂ := fun N τ ↦
    ((2 * Real.pi * L)⁻¹ : ℝ) * ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, w k₁ τ
  have hS_int (N : ℕ) : Integrable (S N) volume :=
    (integrable_finsetSum _ fun k₁ _ ↦ hw_int k₁).const_mul _
  have hS_L2 (N : ℕ) : MemLp (S N) 2 volume :=
    (memLp_finsetSum _ fun k₁ _ ↦ hw_L2 k₁).const_mul _
  have hS_fourier (N : ℕ) (t : ℝ) : invFourierTime (S N) t =
      (2 * Real.pi : ℂ) * (((2 * Real.pi * L)⁻¹ : ℝ) *
        ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
          invFourierTime (u k₁) t * invFourierTime (u (k - k₁)) t) := by
    rw [invFourierTime_apply]
    dsimp only [S]
    have hpull : (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑τ) *
        (((2 * Real.pi * L)⁻¹ : ℝ) * ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, w k₁ τ)) =
        fun τ ↦ (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) *
          ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ := by
      ext τ; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_term (k₁ : ℤ) :
        Integrable (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ) volume :=
      (hw_int k₁).norm.mono'
        ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑τ))
          |>.aestronglyMeasurable.mul (hw_int k₁).1)
        (.of_forall fun τ ↦ by
          rw [norm_mul, show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [hpull, integral_const_mul,
      integral_finsetSum (f := fun k₁ τ ↦ Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ)
        _ fun k₁ _ ↦ hint_term k₁, mul_left_comm, Finset.mul_sum]
    have hsum_eq : ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ : ℝ, Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ =
        (2 * Real.pi : ℂ) * ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
          invFourierTime (u k₁) t * invFourierTime (u (k - k₁)) t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hconv := invFourierTime_convolution (hu_int k₁) (hu_int (k - k₁)) t
      rw [invFourierTime_apply] at hconv
      rw [hconv, mul_assoc]
    rw [hsum_eq, mul_left_comm]
  set b : ℝ → ℂ := fun t ↦ PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
    (fun j ↦ invFourierTime (u j) t) k
  have htend (t : ℝ) : Filter.Tendsto (fun N : ℕ ↦ invFourierTime (S N) t)
      Filter.atTop (nhds ((2 * Real.pi : ℂ) * b t)) := by
    simp_rw [hS_fourier]
    have hsum_k : Summable (fun k₁ : ℤ ↦
        invFourierTime (u k₁) t * invFourierTime (u (k - k₁)) t) := by
      refine Summable.of_norm ?_
      have hM : ∀ k₁ : ℤ, ‖invFourierTime (u (k - k₁)) t‖ ≤
          ∑' j : ℤ, ‖invFourierTime (u j) t‖ := fun k₁ ↦
        (hu_sum t).le_tsum (k - k₁) fun _ _ ↦ norm_nonneg _
      exact ((hu_sum t).mul_right (∑' j : ℤ, ‖invFourierTime (u j) t‖)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _)
        fun k₁ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM k₁) (norm_nonneg _)
    have hIcc : Filter.Tendsto (fun N : ℕ ↦ ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
        invFourierTime (u k₁) t * invFourierTime (u (k - k₁)) t) Filter.atTop
        (nhds (∑' k₁ : ℤ, invFourierTime (u k₁) t * invFourierTime (u (k - k₁)) t)) := by
      refine hsum_k.hasSum.comp (Filter.tendsto_atTop.2 fun F ↦ ?_)
      refine Filter.eventually_atTop.2 ⟨F.sup Int.natAbs, fun N hN k₁ hk₁ ↦ ?_⟩
      have := Finset.le_sup (f := Int.natAbs) hk₁; rw [Finset.mem_Icc]; omega
    have hb_eq : b t = ((2 * Real.pi * L)⁻¹ : ℝ) *
        ∑' k₁ : ℤ, invFourierTime (u k₁) t * invFourierTime (u (k - k₁)) t := by
      simp only [b, PeriodicSobolev.freqConv_apply, posScale_of_pos hL0]
    rw [hb_eq]
    exact (hIcc.const_mul _).const_mul _
  have hb_meas : Measurable (fun t : ℝ ↦ ‖b t‖ₑ ^ (2 : ℝ)) := by
    have hm2pi : Measurable (fun t : ℝ ↦ (2 * Real.pi : ℂ) * b t) :=
      measurable_of_tendsto_metrizable (fun N ↦ (continuous_invFourierTime (hS_int N)).measurable)
        (tendsto_pi_nhds.2 htend)
    have h2pi_c : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    have hdiv : b = fun t ↦ (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℂ) * b t) :=
      funext fun t ↦ by rw [← mul_assoc, inv_mul_cancel₀ h2pi_c, one_mul]
    have hbm : Measurable b := by rw [hdiv]; exact measurable_const.mul hm2pi
    exact hbm.eNorm.pow_const (2 : ℝ)
  refine ⟨hb_meas, ?_⟩
  have hS_le (N : ℕ) (τ : ℝ) : ‖S N τ‖ₑ ≤
      spacetimeConvENN L (fun k τ ↦ ‖u k τ‖ₑ) (fun k τ ↦ ‖u k τ‖ₑ) k τ := by
    simp only [S, spacetimeConvENN_apply, lintegral_scaledCountMeasure, posScale_of_pos hL0]
    rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_right ((eNorm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k₁ _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun τ₁ ↦ eNorm_mul _ _)).trans (sum_le_tsum _))) _
  have hfatou : ∫⁻ t : ℝ, ‖(2 * Real.pi : ℂ) * b t‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ τ : ℝ, spacetimeConvENN L (fun k τ ↦ ‖u k τ‖ₑ) (fun k τ ↦ ‖u k τ‖ₑ) k τ ^ (2 : ℝ) := by
    have hlim (t : ℝ) : ‖(2 * Real.pi : ℂ) * b t‖ₑ ^ (2 : ℝ) =
        Filter.liminf (fun N : ℕ ↦ ‖invFourierTime (S N) t‖ₑ ^ (2 : ℝ)) Filter.atTop := by
      have ht1 : Filter.Tendsto (fun N : ℕ ↦ ‖invFourierTime (S N) t‖ₑ ^ (2 : ℝ))
          Filter.atTop (nhds (‖(2 * Real.pi : ℂ) * b t‖ₑ ^ (2 : ℝ))) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_eNorm.tendsto _).comp (htend t))
      exact ht1.liminf_eq.symm
    rw [lintegral_congr hlim]
    refine (lintegral_liminf_le fun N ↦
      (continuous_invFourierTime (hS_int N)).measurable.eNorm.pow_const (2 : ℝ)).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun N ↦ ?_)
    rw [lintegral_enorm_sq_invFourierTime (hS_int N) (hS_L2 N)]
    exact mul_le_mul_right (lintegral_mono fun τ ↦
      ENNReal.rpow_le_rpow (hS_le N τ) (by norm_num)) _
  have hpull : ∫⁻ t : ℝ, ‖(2 * Real.pi : ℂ) * b t‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ t : ℝ, ‖b t‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ofReal_norm (2 * Real.pi : ℂ),
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le],
      ENNReal.ofReal_rpow_of_nonneg h2pi_pos.le (by norm_num), Real.rpow_two]
  rw [hpull] at hfatou
  have hmul := mul_le_mul_right hfatou (ENNReal.ofReal ((2 * Real.pi) ^ 2)⁻¹)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
  refine hmul.trans_eq (congrArg (· * _) (congrArg ENNReal.ofReal ?_))
  rw [Real.rpow_neg h2pi_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- Bourgain's periodic $L^4_{x,t}$ Strichartz estimate uniform in the period $L \ge 1$:
for any nonzero dispersion coefficient $\alpha \neq 0$, there exists $C > 0$ depending only on
$\alpha$ such that $\|u\|_{L^4([0, 2\pi L] \times \mathbb{R})} \le C \|u\|_{X^{0,1/3}_\alpha}$. -/
theorem exists_L4_airy_strichartz {α : ℝ} (hα : α ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {u : ℤ → ℝ → ℂ},
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∀ t : ℝ, Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) →
      (∫⁻ t : ℝ, ∫⁻ x in Ioc 0 (2 * Real.pi * L),
          ‖periodicSpacetimeEval L u x t‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 (1 / 3) u := by
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_eLpNorm_spacetimeConvENN_le_X013 hα
  set C : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ)) * C_conv ^ 2) ^ (1 / 4 : ℝ)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun {L} hL {u} hu_meas hu_int hu_sum ↦ ?_⟩
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  by_cases htop : periodicXsbENorm α L 0 (1 / 3) u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']; exact le_top
  have hu_L2 (k : ℤ) : MemLp (u k) 2 volume := by
    have hsq_fin : periodicXsbENorm α L 0 (1 / 3) u ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop
    have hk_fin : ∫⁻ τ : ℝ, ‖u k τ‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
      intro hkt
      have hle : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∫⁻ τ : ℝ, ‖u k τ‖ₑ ^ (2 : ℝ) ≤
          periodicXsbENorm α L 0 (1 / 3) u ^ (2 : ℝ) := by
        rw [periodicXsbENorm_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.rpow_one]
        refine mul_le_mul_right ((le_tsum (fun j ↦ ∫⁻ τ : ℝ, ‖u j τ‖ₑ ^ (2 : ℝ)) k).trans
          (tsum_le_tsum fun j ↦ lintegral_mono fun τ ↦ ?_)) _
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ‖u j τ‖ₑ = 1 * ‖u j τ‖ₑ := (one_mul _).symm
          _ ≤ ENNReal.ofReal (periodicXsbWeight α L 0 (1 / 3) j τ) * ‖u j τ‖ₑ := by
              refine mul_le_mul_left ?_ _
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by
                rw [periodicXsbWeight_apply, scaledFreqWeight_zero_right, one_mul]
                exact Real.one_le_rpow (one_le_japBracket _) (by norm_num))
      rw [hkt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity [posScale_pos L])).ne'] at hle
      exact hsq_fin (top_unique hle)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hu_meas k).aestronglyMeasurable, ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) hk_fin).lt_top
  have hb_meas_and_bound := fun k ↦
    measurable_and_lintegral_freqConv_invFourierTime_le hL0 hu_meas hu_int hu_L2 hu_sum k
  have hmain : ∫⁻ t : ℝ, ∫⁻ x in Ioc 0 (2 * Real.pi * L),
      ‖periodicSpacetimeEval L u x t‖ₑ ^ (4 : ℝ) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * C_conv ^ 2) *
        periodicXsbENorm α L 0 (1 / 3) u ^ (4 : ℝ) := by
    simp_rw [fun t ↦ lintegral_Ioc_enorm_pow_four_periodicEval hL0 (hu_sum t),
      lintegral_scaledCountMeasure]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun k ↦ (hb_meas_and_bound k).1.aemeasurable]
    calc ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
            ∑' k : ℤ, ∫⁻ t : ℝ, ‖PeriodicSobolev.freqConv L (fun j ↦ invFourierTime (u j) t)
              (fun j ↦ invFourierTime (u j) t) k‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ,
            ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
              ∫⁻ τ : ℝ, spacetimeConvENN L (fun k τ ↦ ‖u k τ‖ₑ) (fun k τ ↦ ‖u k τ‖ₑ) k τ ^
                (2 : ℝ) :=
          mul_le_mul_right (tsum_le_tsum fun k ↦ (hb_meas_and_bound k).2) _
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
            (∫⁻ k : ℤ, (∫⁻ τ : ℝ, spacetimeConvENN L (fun k τ ↦ ‖u k τ‖ₑ)
              (fun k τ ↦ ‖u k τ‖ₑ) k τ ^ (2 : ℝ)) ∂scaledCountMeasure L) := by
          rw [ENNReal.tsum_mul_left, mul_left_comm, lintegral_scaledCountMeasure]
      _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
            (ENNReal.ofReal C_conv * periodicXsbENorm α L 0 (1 / 3) u *
              periodicXsbENorm α L 0 (1 / 3) u) ^ (2 : ℝ) := by
          refine mul_le_mul_right ?_ _
          have h2 := ENNReal.rpow_le_rpow
            (hconv hL (fun k ↦ (hu_meas k).eNorm) (fun k ↦ (hu_meas k).eNorm))
            (by norm_num : (0 : ℝ) ≤ 2)
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
          simpa only [← periodicXsbENorm_eq_periodicXsbENormENN] using h2
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * C_conv ^ 2) *
            periodicXsbENorm α L 0 (1 / 3) u ^ (4 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hC_conv.le (by norm_num), Real.rpow_two,
            mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (2 : ℝ) + 2 = 4 by norm_num, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
  have hr4 := ENNReal.rpow_le_rpow hmain (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hr4
  exact hr4

/-- Four-fold periodic spacetime convolution estimate pairing two possibly distinct nonzero
dispersions $\rho_1, \rho_2 \neq 0$, uniform in $L \ge 1$. -/
theorem exists_lintegral_spacetimeConvENN_mul_le {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {f₁ f₂ f₃ f₄ : ℤ → ℝ → ℝ≥0∞},
      (∀ k : ℤ, Measurable (f₁ k)) → (∀ k : ℤ, Measurable (f₂ k)) →
      (∀ k : ℤ, Measurable (f₃ k)) → (∀ k : ℤ, Measurable (f₄ k)) →
      ∫⁻ k : ℤ, (∫⁻ τ : ℝ, spacetimeConvENN L f₁ f₂ k τ * spacetimeConvENN L f₃ f₄ k τ)
          ∂scaledCountMeasure L ≤
        ENNReal.ofReal C *
          periodicXsbENormENN ρ₁ L 0 (1 / 3) f₁ * periodicXsbENormENN ρ₁ L 0 (1 / 3) f₂ *
          periodicXsbENormENN ρ₂ L 0 (1 / 3) f₃ * periodicXsbENormENN ρ₂ L 0 (1 / 3) f₄ := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_eLpNorm_spacetimeConvENN_le_X013 hρ₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_eLpNorm_spacetimeConvENN_le_X013 hρ₂
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {L} hL {f₁ f₂ f₃ f₄} h1 h2 h3 h4 ↦ ?_⟩
  have hm12 : Measurable (fun p : ℤ × ℝ ↦ spacetimeConvENN L f₁ f₂ p.1 p.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_spacetimeConvENN L h1 h2 k
  have hm34 : Measurable (fun p : ℤ × ℝ ↦ spacetimeConvENN L f₃ f₄ p.1 p.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_spacetimeConvENN L h3 h4 k
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (spacetimeFreqMeasure L)
    Real.HolderConjugate.two_two hm12.aemeasurable hm34.aemeasurable
  rw [spacetimeFreqMeasure_def, lintegral_prod _ (hm12.mul hm34).aemeasurable,
    lintegral_prod _ (hm12.pow_const (2 : ℝ)).aemeasurable,
    lintegral_prod _ (hm34.pow_const (2 : ℝ)).aemeasurable] at hcs
  refine hcs.trans ((mul_le_mul (hb₁ hL h1 h2) (hb₂ hL h3 h4) zero_le zero_le).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC₁.le]; ring

/-- Reflected four-fold periodic spacetime convolution estimate for zero-sum frequency-modulation
constraints $k_1 + k_2 + k_3 + k_4 = 0$, $\tau_1 + \tau_2 + \tau_3 + \tau_4 = 0$, pairing two
possibly distinct nonzero dispersions $\rho_1, \rho_2 \neq 0$, uniform in $L \ge 1$. -/
theorem exists_lintegral_spacetimeConvENN_mul_neg_le {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {f₁ f₂ f₃ f₄ : ℤ → ℝ → ℝ≥0∞},
      (∀ k : ℤ, Measurable (f₁ k)) → (∀ k : ℤ, Measurable (f₂ k)) →
      (∀ k : ℤ, Measurable (f₃ k)) → (∀ k : ℤ, Measurable (f₄ k)) →
      ∫⁻ k : ℤ, (∫⁻ τ : ℝ, spacetimeConvENN L f₁ f₂ k τ * spacetimeConvENN L f₃ f₄ (-k) (-τ))
          ∂scaledCountMeasure L ≤
        ENNReal.ofReal C *
          periodicXsbENormENN ρ₁ L 0 (1 / 3) f₁ * periodicXsbENormENN ρ₁ L 0 (1 / 3) f₂ *
          periodicXsbENormENN ρ₂ L 0 (1 / 3) f₃ * periodicXsbENormENN ρ₂ L 0 (1 / 3) f₄ := by
  obtain ⟨C, hC, hbound⟩ := exists_lintegral_spacetimeConvENN_mul_le hρ₁ hρ₂
  refine ⟨C, hC, fun {L} hL {f₁ f₂ f₃ f₄} h1 h2 h3 h4 ↦ ?_⟩
  let g₃ : ℤ → ℝ → ℝ≥0∞ := fun k τ ↦ f₃ (-k) (-τ)
  let g₄ : ℤ → ℝ → ℝ≥0∞ := fun k τ ↦ f₄ (-k) (-τ)
  have hrefl (k : ℤ) (τ : ℝ) :
      spacetimeConvENN L f₃ f₄ (-k) (-τ) = spacetimeConvENN L g₃ g₄ k τ := by
    simp only [spacetimeConvENN_apply, lintegral_scaledCountMeasure, g₃, g₄]
    congr 1; rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k₁ ↦ ?_
    rw [← lintegral_neg_eq_self (μ := volume)]
    exact lintegral_congr fun τ₁ ↦ by simp [sub_eq_add_neg, add_comm]
  simp_rw [hrefl]
  have hres := hbound hL h1 h2 (fun k ↦ (h3 (-k)).comp measurable_neg)
    (fun k ↦ (h4 (-k)).comp measurable_neg)
  simpa only [g₃, g₄, Function.comp_def, periodicXsbENormENN_neg] using hres

end BourgainL4Strichartz

end MeasureTheory
