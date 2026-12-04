/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.CarlemanEigenfunction

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Mehler–Dirichlet Representation and Large-Parameter Asymptotics of Carleman Eigenfunctions

Develops the Mehler–Dirichlet integral representation, Pfaff/Legendre hypergeometric equivalence,
parameter symmetries, real-valuedness on `(0, ∞)`, and exact large-`μ` asymptotics on the open
slit right half-plane `Ω = Complex.slitRightHalfPlane` for the Katsevich–Tovbis eigenfunctions
`Complex.carlemanEigenfun` of the finite Carleman operator.

## Main declarations

* `Complex.mehlerKernel`, `Complex.mehlerLegendre`: the Mehler–Dirichlet kernel and conical
  Legendre integral representation on `Complex.slitRightHalfPlane`, with evenness
  `Complex.mehlerLegendre_neg_param` and holomorphicity `Complex.differentiableOn_mehlerLegendre`.
* `Complex.mehlerLegendre_ofReal_eq_ordinaryHypergeometric`: on `1 < x < 3 / 2`, agreement of
  `mehlerLegendre (x : ℂ) μ` with `₂F₁(1/2 + I * μ, 1/2 - I * μ; 1; (1 - x⁻¹) / 2)`.
* `Complex.carlemanEigenfun_eq_ordinaryHypergeometric_inv_sub`: on `‖z - 1‖ < 1 / 3`, agreement of
  `carlemanEigenfun z μ` with `z⁻¹ * ₂F₁(1/2 + I * μ, 1/2 - I * μ; 1; (1 - z⁻¹) / 2)` via
  regular-singular ODE uniqueness at `z = 1`.
* `Complex.carlemanEigenfun_eq_inv_mul_mehlerLegendre`: for all `z ∈ slitRightHalfPlane` and
  `μ : ℝ`, `carlemanEigenfun z μ = z⁻¹ * mehlerLegendre z μ`.
* `Complex.carlemanEigenfun_neg_param`, `Complex.carlemanEigenfun_real_of_pos`: evenness in `μ` on
  `0 < z.re` and real-valuedness `(carlemanEigenfun (x : ℂ) μ).im = 0` for real `x > 0`.
* `Complex.integral_Ioi_exp_neg_mul_rpow_neg_half`: the complex half-integer Laplace integral
  `∫ u in Ioi 0, exp (-α * u) * u ^ (-1 / 2) = (π / α) ^ (1 / 2)` for `0 < α.re`.
* `Complex.tendsto_carlemanEigenfun_div_asymp`: for every `z ∈ slitRightHalfPlane`,
  `carlemanEigenfun z μ / (carlemanAmp z * exp (μ * carlemanPhase z) / √(2 * π * μ)) → 1`
  as `μ → +∞`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology Interval

namespace Complex

/-! ### Private analytic and measure-theoretic helpers -/

private lemma frequently_ofReal_mem_nhdsNE {x₀ : ℝ} {P : ℂ → Prop}
    (hP : ∀ᶠ x : ℝ in 𝓝 x₀, P (x : ℂ)) : ∃ᶠ z : ℂ in 𝓝[≠] (x₀ : ℂ), P z :=
  (show Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) from tendsto_nhdsWithin_iff.mpr
    ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hx ↦ ofReal_inj.not.mpr hx)⟩
  ).frequently (hP.filter_mono nhdsWithin_le_nhds).frequently

private lemma ae_mem_Ioo_of_mem_uIoc {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ t ∂volume, t ∈ Ι a b → t ∈ Ioo a b := by
  rw [uIoc_of_le hab]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ b} = 0 by simp)] with t htb ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

private lemma norm_cpow_le_of_re_pos {w : ℂ} (hw_re : 0 < w.re) {s : ℂ}
    (hs_im : s.im = 0) (hs_re : s.re ≤ 0) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ w.re) :
    ‖w ^ s‖ ≤ c ^ s.re := by
  have hw0 : w ≠ 0 := fun h0 ↦ hw_re.ne' (by rw [h0, zero_re])
  rw [cpow_def_of_ne_zero hw0, norm_exp, mul_re, log_re, log_im, hs_im, mul_zero, sub_zero,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw0)]
  exact Real.rpow_le_rpow_of_nonpos hc0 (hc.trans ((le_abs_self w.re).trans (abs_re_le_norm w)))
    hs_re

private lemma re_sin_mul_ofReal_ge {w : ℂ} {δ s : ℝ} (hδ : 0 < δ)
    (hw_lo : δ ≤ w.re) (hw_hi : w.re ≤ π / 2) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 < (2 / π * δ) * s ∧ (2 / π * δ) * s ≤ (sin (w * (s : ℂ))).re := by
  have hre_eq : (sin (w * (s : ℂ))).re = Real.sin (w.re * s) * Real.cosh (w.im * s) := by
    have hw_eq : w * (s : ℂ) = ((w.re * s : ℝ) : ℂ) + ((w.im * s : ℝ) : ℂ) * I := by
      refine Complex.ext ?_ ?_ <;> simp [mul_re, mul_im]
    rw [hw_eq, sin_add, cos_mul_I, sin_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh,
      ← ofReal_sinh]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hw_pos : 0 < w.re := hδ.trans_le hw_lo
  have h1 : 0 ≤ w.re * s := mul_nonneg hw_pos.le hs0.le
  have h2 : w.re * s ≤ π / 2 := (mul_le_of_le_one_right hw_pos.le hs1).trans hw_hi
  have hlow : (2 / π * δ) * s ≤ Real.sin (w.re * s) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_lo (by positivity)) hs0.le).trans
      (by simpa [mul_assoc] using Real.mul_le_sin h1 h2)
  exact ⟨by positivity, hre_eq ▸ hlow.trans (le_mul_of_one_le_right
    (Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])) (Real.one_le_cosh _))⟩

private lemma intervalIntegrable_arcsin_weight :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2))
      volume (-1) 1 := by
  have hbase := intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num)
    (a := (0 : ℝ)) (b := 1)
  have hL1 : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ (-(1 : ℝ) / 2)) volume (-1) 0 := by
    simpa [add_comm (1 : ℝ)] using hbase.comp_add_left (1 : ℝ)
  have hL2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2)) (uIcc (-1) 0) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact continuousOn_of_forall_continuousAt fun t ht ↦ ContinuousAt.rpow
      (continuous_const.sub continuous_id).continuousAt continuousAt_const
      (Or.inl (by dsimp; linarith [ht.2]))
  have hR1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
    simpa using (hbase.comp_sub_left (1 : ℝ)).symm
  have hR2 : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-(1 : ℝ) / 2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_of_forall_continuousAt fun t ht ↦ ContinuousAt.rpow
      (continuous_const.add continuous_id).continuousAt continuousAt_const
      (Or.inl (by dsimp; linarith [ht.1]))
  exact ((hL1.mul_continuousOn hL2).congr fun _ _ ↦ mul_comm _ _).trans (hR1.mul_continuousOn hR2)

/-! ### Mehler–Dirichlet kernel and conical Legendre integral -/

/-- The Mehler–Dirichlet kernel on `(-1, 1)` associated with `z ∈ slitRightHalfPlane`:
`K_z(t) = (α(z) / 2) * (sin (α(z) * (1 - t) / 2))^(-1/2) * (sin (α(z) * (1 + t) / 2))^(-1/2)`. -/
@[expose] def mehlerKernel (z : ℂ) (t : ℝ) : ℂ :=
  (carlemanPhase z / 2) * (sin (carlemanPhase z * (((1 - t) / 2 : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2) *
    (sin (carlemanPhase z * (((1 + t) / 2 : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2)

lemma mehlerKernel_def (z : ℂ) (t : ℝ) :
    mehlerKernel z t =
      (carlemanPhase z / 2) * (sin (carlemanPhase z * (((1 - t) / 2 : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2) *
        (sin (carlemanPhase z * (((1 + t) / 2 : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2) := rfl

lemma mehlerKernel_neg (z : ℂ) (t : ℝ) : mehlerKernel z (-t) = mehlerKernel z t := by
  simp only [mehlerKernel_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- The Mehler–Dirichlet integral representation of the conical Legendre function
`P_{-1/2 + iμ}(1 / z)` on `slitRightHalfPlane`. -/
@[expose] def mehlerLegendre (z : ℂ) (μ : ℝ) : ℂ :=
  ((1 / π : ℝ) : ℂ) *
    ∫ t in (-1 : ℝ)..1, exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t

lemma mehlerLegendre_def (z : ℂ) (μ : ℝ) :
    mehlerLegendre z μ = ((1 / π : ℝ) : ℂ) *
      ∫ t in (-1 : ℝ)..1, exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t := rfl

/-- Evenness in `μ`: `mehlerLegendre z (-μ) = mehlerLegendre z μ`. -/
@[simp]
theorem mehlerLegendre_neg_param (z : ℂ) (μ : ℝ) :
    mehlerLegendre z (-μ) = mehlerLegendre z μ := by
  simp only [mehlerLegendre_def]; congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t) (a := (-1 : ℝ))
    (b := 1)
  rw [neg_neg] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [mehlerKernel_neg, ofReal_neg, ofReal_neg]; ring_nf

private lemma continuousOn_mehlerKernel {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    ContinuousOn (mehlerKernel z) (Ioo (-1 : ℝ) 1) := by
  have hre := re_carlemanPhase_mem_Ioo hz
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  have hsin : ∀ s : ℝ → ℝ, Continuous s → 0 < s t → s t ≤ 1 →
      ContinuousAt (fun u : ℝ ↦ (sin (carlemanPhase z * (s u : ℂ))) ^ (-(1 : ℂ) / 2)) t :=
    fun s hs hs0 hs1 ↦ by
      obtain ⟨hp, hle⟩ := re_sin_mul_ofReal_ge hre.1 le_rfl hre.2.le hs0 hs1
      exact (Complex.continuous_sin.continuousAt.comp
        (continuousAt_const.mul (continuous_ofReal.comp hs).continuousAt)).cpow
        continuousAt_const (mem_slitPlane_iff.mpr (Or.inl (hp.trans_le hle)))
  exact (continuousAt_const.mul (hsin (fun u ↦ (1 - u) / 2) (by fun_prop) (by linarith [ht.2])
    (by linarith [ht.1]))).mul (hsin (fun u ↦ (1 + u) / 2) (by fun_prop) (by linarith [ht.1])
    (by linarith [ht.2]))

private lemma norm_mehlerIntegrand_le {z : ℂ} (hz : z ∈ slitRightHalfPlane) (μ : ℝ)
    {δ M : ℝ} (hδ : 0 < δ) (hz_re : δ ≤ (carlemanPhase z).re) (hz_M : ‖carlemanPhase z‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ‖exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t‖ ≤
      (Real.exp (|μ| * M) * (M / 2) * (δ / π)⁻¹) *
        ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hz_M
  have hre := re_carlemanPhase_mem_Ioo hz
  have hexp : ‖exp ((μ : ℂ) * carlemanPhase z * (t : ℂ))‖ ≤ Real.exp (|μ| * M) := by
    rw [norm_exp]; refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_re_le_norm _).trans ?_))
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (by positivity)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hz_M (abs_nonneg _))
  obtain ⟨hc1_pos, hc1_le⟩ := re_sin_mul_ofReal_ge hδ hz_re hre.2.le
    (s := (1 - t) / 2) (by linarith [ht.2]) (by linarith [ht.1])
  obtain ⟨hc2_pos, hc2_le⟩ := re_sin_mul_ofReal_ge hδ hz_re hre.2.le
    (s := (1 + t) / 2) (by linarith [ht.1]) (by linarith [ht.2])
  have hs_im : (-(1 : ℂ) / 2).im = 0 := by simp
  have hs_re : (-(1 : ℂ) / 2).re = -(1 : ℝ) / 2 := by norm_num
  have hb1 := hs_re ▸ norm_cpow_le_of_re_pos (hc1_pos.trans_le hc1_le) hs_im
    (by rw [hs_re]; norm_num) hc1_pos hc1_le
  have hb2 := hs_re ▸ norm_cpow_le_of_re_pos (hc2_pos.trans_le hc2_le) hs_im
    (by rw [hs_re]; norm_num) hc2_pos hc2_le
  have hd_pos : 0 < δ / π := div_pos hδ pi_pos
  have hprod_eq : ((2 / π * δ) * ((1 - t) / 2)) ^ (-(1 : ℝ) / 2) *
      ((2 / π * δ) * ((1 + t) / 2)) ^ (-(1 : ℝ) / 2) =
      (δ / π)⁻¹ * ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) := by
    rw [show (2 / π * δ) * ((1 - t) / 2) = (δ / π) * (1 - t) by ring,
      show (2 / π * δ) * ((1 + t) / 2) = (δ / π) * (1 + t) by ring,
      Real.mul_rpow hd_pos.le (by linarith [ht.2]), Real.mul_rpow hd_pos.le (by linarith [ht.1]),
      show (δ / π) ^ (-(1 : ℝ) / 2) * (1 - t) ^ (-(1 : ℝ) / 2) *
        ((δ / π) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) =
        ((δ / π) ^ (-(1 : ℝ) / 2) * (δ / π) ^ (-(1 : ℝ) / 2)) *
        ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) by ring,
      ← Real.rpow_add hd_pos]; norm_num [Real.rpow_neg_one]
  have hker_le : ‖mehlerKernel z t‖ ≤ (M / 2) *
      (((2 / π * δ) * ((1 - t) / 2)) ^ (-(1 : ℝ) / 2) *
        ((2 / π * δ) * ((1 + t) / 2)) ^ (-(1 : ℝ) / 2)) := by
    rw [mehlerKernel_def, norm_mul, norm_mul, norm_div, norm_ofNat, mul_assoc]
    exact mul_le_mul (by linarith) (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  rw [norm_mul]
  exact (mul_le_mul hexp hker_le (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [hprod_eq]; ring)

private lemma differentiableOn_mehlerIntegrand (μ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableOn ℂ (fun z ↦ exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t)
      slitRightHalfPlane := fun z hz ↦ by
  have hd_ph := differentiableOn_carlemanPhase.differentiableAt
    (isOpen_slitRightHalfPlane.mem_nhds hz)
  have hre := re_carlemanPhase_mem_Ioo hz
  have hd_sin : ∀ s : ℝ, 0 < s → s ≤ 1 →
      DifferentiableAt ℂ (fun w ↦ (sin (carlemanPhase w * (s : ℂ))) ^ (-(1 : ℂ) / 2)) z :=
    fun s hs0 hs1 ↦ by
      obtain ⟨hc_pos, hc_le⟩ := re_sin_mul_ofReal_ge hre.1 le_rfl hre.2.le hs0 hs1
      exact (differentiableAt_sin.comp z (hd_ph.mul_const (s : ℂ))).cpow_const
        (mem_slitPlane_iff.mpr (Or.inl (hc_pos.trans_le hc_le)))
  exact ((((hd_ph.const_mul (μ : ℂ)).mul_const (t : ℂ)).cexp).mul
    (((hd_ph.div_const 2).mul (hd_sin ((1 - t) / 2) (by linarith [ht.2]) (by linarith [ht.1]))).mul
      (hd_sin ((1 + t) / 2) (by linarith [ht.1]) (by linarith [ht.2])))).differentiableWithinAt

lemma intervalIntegrable_mehlerIntegrand {z : ℂ} (hz : z ∈ slitRightHalfPlane) (μ : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t)
      volume (-1) 1 := by
  have hre := re_carlemanPhase_mem_Ioo hz
  set C : ℝ := Real.exp (|μ| * ‖carlemanPhase z‖) * (‖carlemanPhase z‖ / 2) *
    ((carlemanPhase z).re / π)⁻¹
  have hcont : ContinuousOn
      (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t) (Ioo (-1 : ℝ) 1) :=
    ((Complex.continuous_exp.comp (by fun_prop)).continuousOn).mul (continuousOn_mehlerKernel hz)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (intervalIntegrable_arcsin_weight.const_mul C)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_mehlerIntegrand_le hz μ hre.1 le_rfl le_rfl ht

/-- Holomorphicity of `mehlerLegendre (·) μ` on `slitRightHalfPlane`. -/
theorem differentiableOn_mehlerLegendre (μ : ℝ) :
    DifferentiableOn ℂ (fun z ↦ mehlerLegendre z μ) slitRightHalfPlane := fun z₀ hz₀ ↦ by
  refine DifferentiableAt.differentiableWithinAt ?_
  have hre₀ := re_carlemanPhase_mem_Ioo hz₀
  set δ : ℝ := (carlemanPhase z₀).re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hre₀.1
  set M : ℝ := ‖carlemanPhase z₀‖ + 1 with hM_def
  have hcont_ph : ContinuousAt carlemanPhase z₀ :=
    (differentiableOn_carlemanPhase.differentiableAt
      (isOpen_slitRightHalfPlane.mem_nhds hz₀)).continuousAt
  obtain ⟨R, hR0, hR_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (isOpen_slitRightHalfPlane.mem_nhds hz₀)
    (Filter.inter_mem
      ((continuous_re.continuousAt.comp hcont_ph).eventually
        (eventually_gt_nhds (show δ < (carlemanPhase z₀).re by linarith [hre₀.1, hδ_def])))
      ((continuous_norm.continuousAt.comp hcont_ph).eventually
        (eventually_lt_nhds (show ‖carlemanPhase z₀‖ < M by linarith [hM_def])))))
  set r : ℝ := R / 3 with hr_def
  have hr : 0 < r := by positivity
  have hcb_sub : Metric.closedBall z₀ (2 * r) ⊆
      slitRightHalfPlane ∩ {z : ℂ | δ ≤ (carlemanPhase z).re ∧ ‖carlemanPhase z‖ ≤ M} :=
    fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz
      obtain ⟨hz_s, h1, h2⟩ := hR_sub (Metric.mem_ball.mpr (by linarith [hr_def]))
      exact ⟨hz_s, h1.le, h2.le⟩
  let F : ℂ → ℝ → ℂ := fun z t ↦ exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ deriv (fun w ↦ F w t) z
  set C₀ : ℝ := Real.exp (|μ| * M) * (M / 2) * (δ / π)⁻¹
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ι (-1) 1)) := by
    filter_upwards [isOpen_slitRightHalfPlane.mem_nhds hz₀] with z hz
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (intervalIntegrable_mehlerIntegrand hz μ).1.aestronglyMeasurable
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (by norm_num : (-1 : ℝ) ≤ 1)] with t ht hmem z hz
    have hz_s := (hcb_sub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hz))).1
    exact ((differentiableOn_mehlerIntegrand μ (ht hmem)).differentiableAt
      (isOpen_slitRightHalfPlane.mem_nhds hz_s)).hasDerivAt
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ∀ z ∈ Metric.ball z₀ r,
      ‖F' z t‖ ≤ (C₀ / r) * ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (by norm_num : (-1 : ℝ) ≤ 1)] with t ht hmem z hz
    have hcb_z : Metric.closedBall z r ⊆ Metric.closedBall z₀ (2 * r) := fun w hw ↦ by
      rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hz
      linarith [dist_triangle w z z₀]
    have hd_on : DifferentiableOn ℂ (fun w ↦ F w t) (Metric.closedBall z r) :=
      (differentiableOn_mehlerIntegrand μ (ht hmem)).mono (hcb_z.trans fun _ hw ↦ (hcb_sub hw).1)
    have hdc : DiffContOnCl ℂ (fun w ↦ F w t) (Metric.ball z r) :=
      ⟨hd_on.mono Metric.ball_subset_closedBall,
        hd_on.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    simpa only [F', div_mul_eq_mul_div, mul_div_assoc] using
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
        (C := C₀ * ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2))) fun w hw ↦
          let ⟨hw_s, hw_re, hw_M⟩ := hcb_sub (hcb_z (Metric.sphere_subset_closedBall hw))
          norm_mehlerIntegrand_le hw_s μ hδ hw_re hw_M (ht hmem)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι (-1) 1)) := by
    have hlim : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 →
        Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / r) •
          (F (z₀ + (((r / ((n : ℝ) + 1) : ℝ)) : ℂ)) t - F z₀ t)) atTop (𝓝 (F' z₀ t)) := by
      filter_upwards [h_diff] with t ht hmem
      have hseq : Tendsto (fun n : ℕ ↦ (r / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have hseqC : Tendsto (fun n : ℕ ↦ (((r / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto 0).comp hseq,
          Eventually.of_forall fun _ ↦ ofReal_ne_zero.mpr (div_pos hr (by positivity)).ne'⟩
      refine ((ht hmem z₀ (Metric.mem_ball_self hr)).tendsto_slope_zero.comp hseqC).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Complex.real_smul, smul_eq_mul]; push_cast
      field_simp [show ((n : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n,
        ofReal_ne_zero.mpr hr.ne']
    rw [← ae_restrict_iff' measurableSet_uIoc] at hlim
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) hlim
    have hzn : z₀ + (((r / ((n : ℝ) + 1) : ℝ)) : ℂ) ∈ slitRightHalfPlane :=
      (hcb_sub (by
        rw [Metric.mem_closedBall, dist_self_add_left, norm_real,
          Real.norm_of_nonneg (div_pos hr (by positivity)).le]
        exact (div_le_div_of_nonneg_left hr.le zero_lt_one
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith))).1
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (((intervalIntegrable_mehlerIntegrand hzn μ).1.aestronglyMeasurable).sub
      (intervalIntegrable_mehlerIntegrand hz₀ μ).1.aestronglyMeasurable).const_smul
      (((n : ℝ) + 1) / r)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hr) hF_meas (intervalIntegrable_mehlerIntegrand hz₀ μ) hF'_meas
    h_bound (intervalIntegrable_arcsin_weight.const_mul (C₀ / r)) h_diff
    ).2.differentiableAt.const_mul _

/-! ### Hypergeometric ODE equivalence and real-parameter properties -/

private lemma ordinaryHypergeometric_ode_eval (a b c : ℂ) (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1) :
    w * (1 - w) *
        (a * b / c * ((a + 1) * (b + 1) / (c + 1) * ₂F₁ (a + 2) (b + 2) (c + 2) w)) +
      (c - (a + b + 1) * w) * (a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) w) -
      a * b * ₂F₁ a b c w = 0 := by
  have hc1 : ∀ n : ℕ, (c + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  have hode := ordinaryHypergeometric_ode a b hc hw
  have hd_nhd : deriv (₂F₁ a b c) =ᶠ[𝓝 w]
      fun u ↦ a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show w ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hw)]
      with u hu
    exact deriv_ordinaryHypergeometric a b hc (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hd2 : deriv (deriv (₂F₁ a b c)) w =
      a * b / c * ((a + 1) * (b + 1) / (c + 1) * ₂F₁ (a + 2) (b + 2) (c + 2) w) := by
    rw [Filter.EventuallyEq.deriv_eq hd_nhd,
      ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hw).const_mul _).deriv,
      show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show c + 1 + 1 = c + 2 by ring]
  rwa [deriv_ordinaryHypergeometric a b hc hw, hd2] at hode

private lemma cosh_arcsin_div_sqrt_eq_ordinaryHypergeometric (μ : ℝ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    ((Real.cosh (2 * μ * Real.arcsin y) / Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) =
      ₂F₁ ((1 : ℂ) / 2 + I * (μ : ℂ)) ((1 : ℂ) / 2 - I * (μ : ℂ)) ((1 : ℂ) / 2) ((y : ℂ) ^ 2) := by
  set a : ℂ := (1 : ℂ) / 2 + I * (μ : ℂ)
  set b : ℂ := (1 : ℂ) / 2 - I * (μ : ℂ)
  have hc : ∀ n : ℕ, (1 : ℂ) / 2 + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc1 : ∀ n : ℕ, ((1 : ℂ) / 2 + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  let U : Set ℝ := Ioo (-(3 / 4 : ℝ)) (3 / 4)
  have hU_sub : Icc (0 : ℝ) (1 / 2) ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let f₁ : ℝ → ℂ := fun t ↦ ₂F₁ a b ((1 : ℂ) / 2) ((t : ℂ) ^ 2)
  let f₁' : ℝ → ℂ := fun t ↦
    2 * (t : ℂ) * (a * b / ((1 : ℂ) / 2) * ₂F₁ (a + 1) (b + 1) ((1 : ℂ) / 2 + 1) ((t : ℂ) ^ 2))
  let f₁'' : ℝ → ℂ := fun t ↦
    2 * (a * b / ((1 : ℂ) / 2) * ₂F₁ (a + 1) (b + 1) ((1 : ℂ) / 2 + 1) ((t : ℂ) ^ 2)) +
    4 * (t : ℂ) ^ 2 * (a * b / ((1 : ℂ) / 2) * ((a + 1) * (b + 1) / ((1 : ℂ) / 2 + 1) *
      ₂F₁ (a + 2) (b + 2) ((1 : ℂ) / 2 + 2) ((t : ℂ) ^ 2)))
  have ht2_lt : ∀ t ∈ U, ‖(t : ℂ) ^ 2‖ < 1 := fun t ht ↦ by
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]; nlinarith [ht.1, ht.2]
  have hf₁_d1 : ∀ t ∈ U, HasDerivAt f₁ (f₁' t) t := fun t ht ↦
    ((hasDerivAt_ordinaryHypergeometric a b hc (ht2_lt t ht)).scomp t
      (by simpa using (hasDerivAt_pow 2 (t : ℂ)).comp_ofReal)).congr_deriv
      (by simp [f₁', smul_eq_mul])
  have hf₁_d2 : ∀ t ∈ U, HasDerivAt f₁' (f₁'' t) t := fun t ht ↦ by
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul 2).comp_ofReal
    have hd_hyp := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 (ht2_lt t ht)).const_mul
      (a * b / ((1 : ℂ) / 2))).scomp t (by simpa using (hasDerivAt_pow 2 (t : ℂ)).comp_ofReal)
    refine (hd_lin.mul hd_hyp).congr_deriv ?_
    dsimp only [Function.comp_apply, f₁'']; simp only [smul_eq_mul]
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show (1 : ℂ) / 2 + 1 + 1 = 1 / 2 + 2 by ring]; ring
  have hf₁_ode : ∀ t ∈ U,
      (1 - (t : ℂ) ^ 2) * f₁'' t = 3 * (t : ℂ) * f₁' t + (1 + 4 * (μ : ℂ) ^ 2) * f₁ t := by
    intro t ht
    have hode := ordinaryHypergeometric_ode_eval a b ((1 : ℂ) / 2) hc (ht2_lt t ht)
    have hab_sum : a + b = 1 := by simp only [a, b]; ring
    have hab_prod : a * b = 1 / 4 + (μ : ℂ) ^ 2 := by
      calc a * b = (1 / 2) ^ 2 - I ^ 2 * (μ : ℂ) ^ 2 := by simp only [a, b]; ring
        _ = 1 / 4 + (μ : ℂ) ^ 2 := by rw [I_sq]; ring
    dsimp only [f₁, f₁', f₁'']
    rw [hab_sum, hab_prod] at hode; rw [hab_prod]; linear_combination 4 * hode
  let g₂ : ℝ → ℝ := fun t ↦ Real.cosh (2 * μ * Real.arcsin t) / Real.sqrt (1 - t ^ 2)
  let g₂' : ℝ → ℝ := fun t ↦ (2 * μ * Real.sinh (2 * μ * Real.arcsin t) + t * g₂ t) / (1 - t ^ 2)
  let g₂'' : ℝ → ℝ := fun t ↦ (3 * t * g₂' t + (1 + 4 * μ ^ 2) * g₂ t) / (1 - t ^ 2)
  have hg₂_d1 : ∀ t ∈ U, HasDerivAt g₂ (g₂' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hd_as : HasDerivAt Real.arcsin ((Real.sqrt (1 - t ^ 2))⁻¹) t := by
      simpa only [one_div] using Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
    have hd_ch : HasDerivAt (fun s ↦ Real.cosh (2 * μ * Real.arcsin s))
        (Real.sinh (2 * μ * Real.arcsin t) * (2 * μ * (Real.sqrt (1 - t ^ 2))⁻¹)) t :=
      (Real.hasDerivAt_cosh _).comp t (hd_as.const_mul (2 * μ))
    have hd_pol : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t :=
      ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t :=
      (hd_pol.sqrt h1t.ne').congr_deriv (by field_simp [hsq_ne])
    refine (hd_ch.div hd_sq hsq_ne).congr_deriv ?_
    dsimp only [g₂, g₂']; field_simp [hsq_ne, h1t.ne']; rw [Real.sq_sqrt h1t.le]; ring
  have hg₂_d2 : ∀ t ∈ U, HasDerivAt g₂' (g₂'' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hd_as : HasDerivAt Real.arcsin ((Real.sqrt (1 - t ^ 2))⁻¹) t := by
      simpa only [one_div] using Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
    have hd_sh : HasDerivAt (fun s ↦ 2 * μ * Real.sinh (2 * μ * Real.arcsin s))
        (4 * μ ^ 2 * g₂ t) t :=
      (((Real.hasDerivAt_sinh _).comp t (hd_as.const_mul (2 * μ))).const_mul
        (2 * μ)).congr_deriv (by dsimp only [g₂]; field_simp [hsq_ne]; ring)
    have hd_tg : HasDerivAt (fun s ↦ s * g₂ s) (g₂ t + t * g₂' t) t :=
      (((hasDerivAt_id t).mul (hg₂_d1 t ht)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [id])
    have hd_pol : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t :=
      ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
    refine (((hd_sh.add hd_tg).div hd_pol h1t.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hnum : 2 * μ * Real.sinh (2 * μ * Real.arcsin t) + t * g₂ t = (1 - t ^ 2) * g₂' t := by
      dsimp only [g₂']; field_simp [h1t.ne']
    change ((4 * μ ^ 2 * g₂ t + (g₂ t + t * g₂' t)) * (1 - t ^ 2) -
      (2 * μ * Real.sinh (2 * μ * Real.arcsin t) + t * g₂ t) * -(2 * t)) / (1 - t ^ 2) ^ 2 = g₂'' t
    rw [hnum]; dsimp only [g₂'']; field_simp [h1t.ne']; ring
  let Y : ℝ → ℂ × ℂ := fun t ↦ (f₁ t - (g₂ t : ℂ), f₁' t - (g₂' t : ℂ))
  let Y' : ℝ → ℂ × ℂ := fun t ↦ (f₁' t - (g₂' t : ℂ), f₁'' t - (g₂'' t : ℂ))
  have hY_deriv : ∀ t ∈ Ico (0 : ℝ) (1 / 2), HasDerivWithinAt Y (Y' t) (Ici t) t := fun t ht ↦ by
    have htU := hU_sub ⟨ht.1, ht.2.le⟩
    exact (((((hf₁_d1 t htU).sub (hg₂_d1 t htU).ofReal_comp).hasFDerivAt.prodMk
      (((hf₁_d2 t htU).sub (hg₂_d2 t htU).ofReal_comp).hasFDerivAt)).hasDerivAt
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ext <;> simp [Y'])).hasDerivWithinAt
  have hY_cont : ContinuousOn Y (Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (((hf₁_d1 t (hU_sub ht)).continuousAt.sub
        (continuous_ofReal.continuousAt.comp (hg₂_d1 t (hU_sub ht)).continuousAt)).prodMk
      ((hf₁_d2 t (hU_sub ht)).continuousAt.sub
        (continuous_ofReal.continuousAt.comp (hg₂_d2 t (hU_sub ht)).continuousAt)))
  have hY0 : Y 0 = 0 := by ext <;> simp [Y, f₁, f₁', ordinaryHypergeometric_zero, g₂, g₂']
  set K : ℝ := max 1 ((4 / 3) * (3 / 2 + (1 + 4 * μ ^ 2)))
  have hY_bd : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ‖Y' t‖ ≤ K * ‖Y t‖ := fun t ht ↦ by
    have htU := hU_sub ⟨ht.1, ht.2.le⟩
    have h1t : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1tc_ne : (1 - (t : ℂ) ^ 2) ≠ 0 := by
      rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith)
    have hdiff2 : f₁'' t - (g₂'' t : ℂ) =
        (3 * (t : ℂ) * (f₁' t - (g₂' t : ℂ)) + (1 + 4 * (μ : ℂ) ^ 2) * (f₁ t - (g₂ t : ℂ))) /
          (1 - (t : ℂ) ^ 2) := by
      rw [eq_div_iff h1tc_ne]
      have h2 : (1 - (t : ℂ) ^ 2) * (g₂'' t : ℂ) =
          3 * (t : ℂ) * (g₂' t : ℂ) + (1 + 4 * (μ : ℂ) ^ 2) * (g₂ t : ℂ) := by
        dsimp only [g₂'']; push_cast; field_simp [h1tc_ne]
      linear_combination hf₁_ode t htU - h2
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(le_max_right ‖(Y t).1‖ ‖(Y t).2‖).trans
      (le_mul_of_one_le_left (norm_nonneg (Y t)) (le_max_left _ _)), ?_⟩
    have hden : 3 / 4 ≤ ‖(1 - (t : ℂ) ^ 2)‖ := by
      rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
      exact h1t
    have ht_le : ‖3 * (t : ℂ)‖ ≤ 3 / 2 := by
      rw [norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg ht.1]; linarith [ht.2]
    have hμ_eq : ‖(1 + 4 * (μ : ℂ) ^ 2)‖ = 1 + 4 * μ ^ 2 := by
      rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_one, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]
    dsimp only [Y']; rw [hdiff2, norm_div]
    calc ‖3 * (t : ℂ) * (f₁' t - (g₂' t : ℂ)) + (1 + 4 * (μ : ℂ) ^ 2) * (f₁ t - (g₂ t : ℂ))‖ /
            ‖1 - (t : ℂ) ^ 2‖
        ≤ (‖3 * (t : ℂ)‖ * ‖(Y t).2‖ + ‖1 + 4 * (μ : ℂ) ^ 2‖ * ‖(Y t).1‖) / (3 / 4) :=
          div_le_div₀ (by positivity) ((norm_add_le _ _).trans
            (by rw [norm_mul (3 * (t : ℂ)), norm_mul (1 + 4 * (μ : ℂ) ^ 2)])) (by norm_num) hden
      _ ≤ ((3 / 2) * ‖Y t‖ + (1 + 4 * μ ^ 2) * ‖Y t‖) / (3 / 4) := by
          gcongr; · exact le_max_right _ _
          · rw [hμ_eq]
          · exact le_max_left _ _
      _ ≤ K * ‖Y t‖ := by
          rw [show ((3 / 2) * ‖Y t‖ + (1 + 4 * μ ^ 2) * ‖Y t‖) / (3 / 4) =
            ((4 / 3) * (3 / 2 + (1 + 4 * μ ^ 2))) * ‖Y t‖ by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact (sub_eq_zero.mp (congrArg Prod.fst
    (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hY_cont hY_deriv hY0 hY_bd y hy))).symm

/-- On `1 < x < 3 / 2`, `mehlerLegendre (x : ℂ) μ` equals the hypergeometric series
`₂F₁(1/2 + I * μ, 1/2 - I * μ; 1; (1 - x⁻¹) / 2)`. -/
theorem mehlerLegendre_ofReal_eq_ordinaryHypergeometric {x : ℝ}
    (hx : x ∈ Ioo (1 : ℝ) (3 / 2)) (μ : ℝ) :
    mehlerLegendre (x : ℂ) μ =
      ₂F₁ ((1 : ℂ) / 2 + I * (μ : ℂ)) ((1 : ℂ) / 2 - I * (μ : ℂ)) 1
        (((1 - x⁻¹) / 2 : ℝ) : ℂ) := by
  have hx0 : 0 < x := zero_lt_one.trans hx.1
  have hx_mem : (x : ℂ) ∈ slitRightHalfPlane := ofReal_mem_slitRightHalfPlane_iff.mpr hx.1
  set α : ℝ := Real.arccos x⁻¹
  have hα_pos : 0 < α := Real.arccos_pos.mpr (inv_lt_one_of_one_lt₀ hx.1)
  have hα_lt : α < π / 3 := by
    have hcos3 : Real.arccos (1 / 2) = π / 3 := by
      rw [show (1 / 2 : ℝ) = Real.cos (π / 3) by norm_num [Real.cos_pi_div_three],
        Real.arccos_cos (by positivity) (by linarith [pi_pos])]
    rw [← hcos3, one_div]
    exact Real.arccos_lt_arccos (by norm_num)
      ((inv_lt_inv₀ two_pos hx0).mpr (by linarith [hx.2])) (inv_le_one_of_one_le₀ hx.1.le)
  set k : ℝ := Real.sin (α / 2) with hk_def
  have hk_pos : 0 < k := Real.sin_pos_of_pos_of_lt_pi (half_pos hα_pos) (by linarith [pi_pos])
  have hk_lt : k < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith)
  have hk_sq : k ^ 2 = (1 - x⁻¹) / 2 := by
    have h := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring,
      Real.cos_arccos (by linarith [inv_pos.mpr hx0]) (inv_le_one_of_one_le₀ hx.1.le)] at h
    have hid : k ^ 2 + Real.cos (α / 2) ^ 2 = 1 := hk_def ▸ Real.sin_sq_add_cos_sq (α / 2)
    linear_combination h / 2 + hid
  have hker_real : ∀ t ∈ Ioo (0 : ℝ) 1, mehlerKernel (x : ℂ) t =
      ((α / (2 * Real.sqrt (k ^ 2 - Real.sin (α * t / 2) ^ 2)) : ℝ) : ℂ) := fun t ht ↦ by
    have hs1_pos : 0 < Real.sin (α * (1 - t) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.2]) (by nlinarith [ht.1, pi_pos])
    have hs2_pos : 0 < Real.sin (α * (1 + t) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2, pi_pos])
    have hprod_sin : Real.sin (α * (1 - t) / 2) * Real.sin (α * (1 + t) / 2) =
        k ^ 2 - Real.sin (α * t / 2) ^ 2 := by
      have hid1 : k ^ 2 + Real.cos (α / 2) ^ 2 = 1 := hk_def ▸ Real.sin_sq_add_cos_sq (α / 2)
      rw [show α * (1 - t) / 2 = α / 2 - α * t / 2 by ring,
        show α * (1 + t) / 2 = α / 2 + α * t / 2 by ring, Real.sin_sub, Real.sin_add, ← hk_def]
      linear_combination
        -(Real.sin (α * t / 2)) ^ 2 * hid1 + k ^ 2 * Real.sin_sq_add_cos_sq (α * t / 2)
    have hdiff_pos : 0 < k ^ 2 - Real.sin (α * t / 2) ^ 2 := hprod_sin ▸ mul_pos hs1_pos hs2_pos
    rw [mehlerKernel_def, carlemanPhase_ofReal hx.1,
      show (α : ℂ) * (((1 - t) / 2 : ℝ) : ℂ) = ((α * (1 - t) / 2 : ℝ) : ℂ) by push_cast; ring,
      show (α : ℂ) * (((1 + t) / 2 : ℝ) : ℂ) = ((α * (1 + t) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sin, ← ofReal_sin, show -(1 : ℂ) / 2 = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow hs1_pos.le, ← ofReal_cpow hs2_pos.le,
      show (α : ℂ) / 2 = ((α / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ← ofReal_mul]
    congr 1
    rw [mul_assoc, ← Real.mul_rpow hs1_pos.le hs2_pos.le, hprod_sin, Real.rpow_neg hdiff_pos.le,
      ← Real.sqrt_eq_rpow]; ring
  have hfold : mehlerLegendre (x : ℂ) μ = ((2 / π : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1,
      ((Real.cosh (μ * α * t) *
        (α / (2 * Real.sqrt (k ^ 2 - Real.sin (α * t / 2) ^ 2))) : ℝ) : ℂ) := by
    have hint := intervalIntegrable_mehlerIntegrand hx_mem μ
    have hintL : IntervalIntegrable
        (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase (x : ℂ) * (t : ℂ)) * mehlerKernel (x : ℂ) t)
        volume (-1) 0 := hint.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right zero_le_one)
    have hintR : IntervalIntegrable
        (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase (x : ℂ) * (t : ℂ)) * mehlerKernel (x : ℂ) t)
        volume 0 1 := hint.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_left (by norm_num))
    have hfin : ‖exp ((μ : ℂ) * carlemanPhase (x : ℂ) * ((min (-1 : ℝ) 0 : ℝ) : ℂ)) *
        mehlerKernel (x : ℂ) (min (-1 : ℝ) 0)‖ₑ ≠ ⊤ := eNorm_ne_top
    have hintL_neg : IntervalIntegrable
        (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase (x : ℂ) * ((-t : ℝ) : ℂ)) *
          mehlerKernel (x : ℂ) (-t)) volume 0 1 := by
      simpa using ((IntervalIntegrable.iff_comp_neg
        (f := fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase (x : ℂ) * (t : ℂ)) * mehlerKernel (x : ℂ) t)
        (a := (-1 : ℝ)) (b := 0) hfin).mp hintL).symm
    rw [mehlerLegendre_def, ← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ exp ((μ : ℂ) * carlemanPhase (x : ℂ) * (t : ℂ)) * mehlerKernel (x : ℂ) t)
      (a := (0 : ℝ)) (b := 1)
    rw [neg_zero] at hcomp; rw [← hcomp, add_comm, ← intervalIntegral.integral_add hintR hintL_neg]
    have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        exp ((μ : ℂ) * carlemanPhase (x : ℂ) * (t : ℂ)) * mehlerKernel (x : ℂ) t +
          exp ((μ : ℂ) * carlemanPhase (x : ℂ) * ((-t : ℝ) : ℂ)) * mehlerKernel (x : ℂ) (-t) =
        (2 : ℂ) * ((Real.cosh (μ * α * t) *
          (α / (2 * Real.sqrt (k ^ 2 - Real.sin (α * t / 2) ^ 2))) : ℝ) : ℂ) := by
      filter_upwards [ae_mem_Ioo_of_mem_uIoc zero_le_one] with t ht hmem
      rw [mehlerKernel_neg, hker_real t (ht hmem), carlemanPhase_ofReal hx.1, ← add_mul, ofReal_neg,
        show (μ : ℂ) * (α : ℂ) * (t : ℂ) = ((μ * α * t : ℝ) : ℂ) by push_cast; ring,
        show (μ : ℂ) * (α : ℂ) * -(t : ℂ) = -((μ * α * t : ℝ) : ℂ) by push_cast; ring,
        show exp ((μ * α * t : ℝ) : ℂ) + exp (-((μ * α * t : ℝ) : ℂ)) =
          2 * (Real.cosh (μ * α * t) : ℂ) by rw [ofReal_cosh, Complex.cosh]; ring]
      push_cast; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    push_cast; ring
  let g : ℝ → ℝ := fun θ ↦ (2 / α) * Real.arcsin (k * Real.sin θ)
  let g' : ℝ → ℝ := fun θ ↦ (2 / α) * (k * Real.cos θ / Real.sqrt (1 - (k * Real.sin θ) ^ 2))
  let G : ℝ → ℝ := fun t ↦
    Real.cosh (μ * α * t) * (α / (2 * Real.sqrt (k ^ 2 - Real.sin (α * t / 2) ^ 2)))
  have hg_deriv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt g (g' θ) θ := fun θ _ ↦ by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (show |k * Real.sin θ| < 1 by
      rw [abs_mul, abs_of_pos hk_pos]
      exact (mul_le_of_le_one_right hk_pos.le (Real.abs_sin_le_one θ)).trans_lt (by linarith))
    exact (((Real.hasDerivAt_arcsin hlo.ne' hhi.ne).comp θ
      ((Real.hasDerivAt_sin θ).const_mul k)).const_mul (2 / α)).congr_deriv
      (by dsimp only [g']; ring)
  have hg_nonneg : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ g' θ := fun θ hθ ↦ by
    dsimp only [g']
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩).le; positivity
  have hsub_real : (∫ θ in (0 : ℝ)..(π / 2),
      Real.cosh (2 * μ * Real.arcsin (k * Real.sin θ)) / Real.sqrt (1 - (k * Real.sin θ) ^ 2)) =
      ∫ t in (0 : ℝ)..1, G t := by
    have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := π / 2) (fun θ hθ ↦ (hg_deriv θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ ↦ hg_deriv θ (by
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
        exact Ioo_subset_Icc_self (by
          simpa [min_eq_left (by positivity : (0 : ℝ) ≤ π / 2),
            max_eq_right (by positivity : (0 : ℝ) ≤ π / 2)] using hθ)))
      (fun θ hθ ↦ hg_nonneg θ (by
        simpa [min_eq_left (by positivity : (0 : ℝ) ≤ π / 2),
          max_eq_right (by positivity : (0 : ℝ) ≤ π / 2)] using hθ)) (g := G)
    have hg_pi2 : g (π / 2) = 1 := by
      simp only [g, Real.sin_pi_div_two, mul_one, k]
      rw [Real.arcsin_sin (by linarith [hα_pos, pi_pos]) (by linarith [hα_lt, pi_pos])]
      field_simp [hα_pos.ne']
    rw [show g 0 = 0 by simp [g], hg_pi2] at hchg; rw [← hchg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (by positivity : (0 : ℝ) ≤ π / 2)] with θ hθ hmem
    obtain ⟨_, hθ1⟩ := hθ hmem
    have hbounds := abs_le.mp (show |k * Real.sin θ| ≤ k by
      rw [abs_mul, abs_of_pos hk_pos]
      exact mul_le_of_le_one_right hk_pos.le (Real.abs_sin_le_one θ))
    have hk_sin : Real.sin (α * g θ / 2) = k * Real.sin θ := by
      rw [show α * g θ / 2 = Real.arcsin (k * Real.sin θ) by
        dsimp only [g]; field_simp [hα_pos.ne'] ]
      exact Real.sin_arcsin (by linarith [hbounds.1, hk_lt]) (by linarith [hbounds.2, hk_lt])
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
    have hsq_num : Real.sqrt (k ^ 2 - Real.sin (α * g θ / 2) ^ 2) = k * Real.cos θ := by
      rw [hk_sin, show k ^ 2 - (k * Real.sin θ) ^ 2 = k ^ 2 * Real.cos θ ^ 2 by
          linear_combination -k ^ 2 * Real.sin_sq_add_cos_sq θ,
        Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk_pos.le, Real.sqrt_sq hcos_pos.le]
    have hsq_den : Real.sqrt (1 - (k * Real.sin θ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [hbounds.1, hbounds.2, hk_lt])).ne'
    dsimp only [Function.comp_apply, G, g']
    rw [hsq_num, show μ * α * g θ = 2 * μ * Real.arcsin (k * Real.sin θ) by
      dsimp only [g]; field_simp [hα_pos.ne'] ]
    field_simp [hα_pos.ne', hk_pos.ne', hcos_pos.ne', hsq_den]
  have hint_sin_even : ∀ n : ℕ, (∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) ^ (2 * n)) =
      ((π / 2 : ℝ) : ℂ) * ((ascPochhammer ℂ n).eval ((1 : ℂ) / 2) / (Nat.factorial n : ℂ)) :=
    fun n ↦ by
      have hpoch_cast : ∀ m : ℕ, (((ascPochhammer ℝ m).eval (1 / 2) : ℝ) : ℂ) =
          (ascPochhammer ℂ m).eval ((1 : ℂ) / 2) := fun m ↦ by
        induction m with
        | zero => simp
        | succ j ih =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ofReal_mul, ih]; push_cast; rfl
      rw [show (∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) ^ (2 * n)) =
          ((∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (2 * n) : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun _ _ ↦ (ofReal_pow _ _).symm,
        TauCeti.integral_sin_pow_even_eq_ascPochhammer n]; push_cast; rw [hpoch_cast n]
  set a : ℂ := (1 : ℂ) / 2 + I * (μ : ℂ); set b : ℂ := (1 : ℂ) / 2 - I * (μ : ℂ)
  let c : ℕ → ℂ := fun n ↦ ordinaryHypergeometricCoefficient a b (1 / 2) n * (k : ℂ) ^ (2 * n)
  let F : ℕ → ℝ → ℂ := fun n θ ↦ c n * (Real.sin θ : ℂ) ^ (2 * n)
  have hk2_lt : ‖(k : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_real, Real.norm_of_nonneg hk_pos.le]; nlinarith [hk_pos, hk_lt]
  have hc_sum : Summable (fun n ↦ ‖c n‖) := by
    have hmem : ((k ^ 2 : ℝ) : ℂ) ∈
        Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b (1 / 2)).radius :=
      Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b (1 / 2))
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_real,
              Real.norm_of_nonneg (sq_nonneg k)]
            exact ENNReal.ofReal_lt_one.mpr (by nlinarith [hk_pos, hk_lt]))
    exact ((ordinaryHypergeometricSeries ℂ a b (1 / 2)).summable_norm_apply hmem).congr
      fun n ↦ by rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ofReal_pow, ← pow_mul]
  have h_bound : ∀ n, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → ‖F n θ‖ ≤ ‖c n‖ := fun n ↦
    Eventually.of_forall fun θ _ ↦ by
      dsimp only [F]; rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ))
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → HasSum (fun n ↦ F n θ)
      (((Real.cosh (2 * μ * Real.arcsin (k * Real.sin θ)) /
        Real.sqrt (1 - (k * Real.sin θ) ^ 2) : ℝ) : ℂ)) := by
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (by positivity : (0 : ℝ) ≤ π / 2)] with θ hθ hmem
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (hθ hmem).1 (by linarith [(hθ hmem).2, pi_pos])
    have hy_mem : k * Real.sin θ ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by positivity, (mul_le_of_le_one_right hk_pos.le (Real.sin_le_one θ)).trans hk_lt.le⟩
    rw [cosh_arcsin_div_sqrt_eq_ordinaryHypergeometric μ hy_mem]
    have hyn_lt : ‖((k * Real.sin θ : ℝ) : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, norm_real, Real.norm_of_nonneg hy_mem.1]; nlinarith [hy_mem.1, hy_mem.2]
    exact (hasSum_ordinaryHypergeometric a b (1 / 2) hyn_lt).congr_fun fun n ↦ by
      dsimp only [F, c]; push_cast; rw [mul_pow, mul_pow, pow_mul, pow_mul]; ring
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ ‖c n‖)
    (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)) h_bound
    (Eventually.of_forall fun _ _ ↦ hc_sum) intervalIntegrable_const h_lim
  have hterm : HasSum (fun n : ℕ ↦ ((2 / π : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(π / 2), F n θ)
      (₂F₁ a b 1 (((1 - x⁻¹) / 2 : ℝ) : ℂ)) := by
    refine (hasSum_ordinaryHypergeometric a b 1
      (by rw [← hk_sq, ofReal_pow]; exact hk2_lt)).congr_fun fun n ↦ ?_
    dsimp only [F, c]; rw [intervalIntegral.integral_const_mul, hint_sin_even n, ← hk_sq,
      ofReal_pow, pow_mul]
    have hpoch_ne : (ascPochhammer ℂ n).eval ((1 : ℂ) / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      have hre := congrArg Complex.re hm
      simp only [natCast_re, neg_re, div_ofNat_re, one_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]; push_cast
    field_simp [ofReal_ne_zero.mpr pi_ne_zero, hpoch_ne, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [hfold, show (∫ t in (0 : ℝ)..1,
      ((Real.cosh (μ * α * t) *
        (α / (2 * Real.sqrt (k ^ 2 - Real.sin (α * t / 2) ^ 2))) : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..(π / 2), ((Real.cosh (2 * μ * Real.arcsin (k * Real.sin θ)) /
        Real.sqrt (1 - (k * Real.sin θ) ^ 2) : ℝ) : ℂ) by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, ← hsub_real] ]
  exact (hsum_int.mul_left ((2 / π : ℝ) : ℂ)).unique hterm

/-- The second-order differential operator associated with the Carleman eigenvalue equation:
`L_μ(f)(z) = z^2 (z^2 - 1) f''(z) + (4 z^3 - 2 z) f'(z) + (2 z^2 - μ^2 - 1/4) f(z)`. -/
private noncomputable def carlemanODEOp (μ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * (z ^ 2 - 1) * deriv (deriv f) z + (4 * z ^ 3 - 2 * z) * deriv f z +
    (2 * z ^ 2 - (μ : ℂ) ^ 2 - 1 / 4) * f z

private lemma one_add_natCast_ne_zero (n : ℕ) : (1 : ℂ) + (n : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, one_re, natCast_re, zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ball_one_third_inv_sub {w : ℂ} (hw : w ∈ Metric.ball (1 : ℂ) (1 / 3)) :
    0 < w.re ∧ w ≠ 0 ∧ ‖1 - w ^ 2‖ < 1 ∧ ‖(1 - w⁻¹) / 2‖ < 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre_bd := (abs_re_le_norm (w - 1)).trans hw.le; rw [sub_re, one_re] at hre_bd
  have hre : 0 < w.re := by linarith [(abs_le.mp hre_bd).1]
  have hw_norm : 2 / 3 < ‖w‖ := by
    have h1 := norm_le_insert' (1 : ℂ) w; rw [norm_one, norm_sub_rev] at h1; linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_p1 : ‖w + 1‖ < 7 / 3 := (show ‖w + 1‖ = ‖(w - 1) + 2‖ by ring_nf).trans_le
    (norm_add_le _ _) |>.trans_lt (by rw [norm_ofNat]; linarith)
  refine ⟨hre, hw_ne, ?_, ?_⟩
  · rw [show 1 - w ^ 2 = (1 - w) * (w + 1) by ring, norm_mul, norm_sub_rev]
    nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  · rw [show (1 - w⁻¹) / 2 = (w - 1) / (2 * w) by field_simp [hw_ne], norm_div, norm_mul,
      norm_ofNat]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)

private lemma carlemanODE_unique_at_one {μ : ℝ} {h : ℂ → ℂ}
    (h_an : AnalyticAt ℂ h 1) (h1 : h 1 = 0)
    (hode : ∀ᶠ z in 𝓝 (1 : ℂ), carlemanODEOp μ h z = 0) :
    ∀ᶠ z in 𝓝 (1 : ℂ), h z = 0 := by
  by_contra hnot
  obtain ⟨n, g, hg_an, hg1, hfg⟩ := (h_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot
  have hn_pos : 0 < n := by
    rcases n.eq_zero_or_pos with rfl | hpos
    · have h1_eq := Filter.Eventually.self_of_nhds hfg
      simp only [pow_zero, one_smul, h1] at h1_eq; exact False.elim (hg1 h1_eq.symm)
    · exact hpos
  obtain ⟨R, hR0, hR⟩ := Metric.eventually_nhds_iff_ball.mp
    (hfg.and (hg_an.eventually_analyticAt.and hode))
  have hd_eq : ∀ z ∈ Metric.ball (1 : ℂ) R,
      deriv h z = (n : ℂ) * (z - 1) ^ (n - 1) * g z + (z - 1) ^ n * deriv g z := fun z hz ↦ by
    have hev : h =ᶠ[𝓝 z] fun w ↦ (w - 1) ^ n * g w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      simpa only [smul_eq_mul] using (hR w hw).1
    exact (((((hasDerivAt_id z).sub_const (1 : ℂ)).pow n).congr_deriv (by simp [id])).mul
      (hR z hz).2.1.differentiableAt.hasDerivAt |>.congr_of_eventuallyEq hev).deriv
  rcases eq_or_lt_of_le (show 1 ≤ n from hn_pos) with rfl | hn2
  · have hode1 : carlemanODEOp μ h 1 = 0 := (hR 1 (Metric.mem_ball_self hR0)).2.2
    have hd1_val : deriv h 1 = g 1 := by simpa using hd_eq 1 (Metric.mem_ball_self hR0)
    dsimp only [carlemanODEOp] at hode1
    rw [one_pow, sub_self, mul_zero, zero_mul, zero_add, h1, mul_zero, add_zero, hd1_val] at hode1
    exact hg1 ((mul_eq_zero.mp (show (2 : ℂ) * g 1 = 0 by linear_combination hode1)).resolve_left
      two_ne_zero)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hd2_eq : ∀ z ∈ Metric.ball (1 : ℂ) R, deriv (deriv h) z =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (z - 1) ^ k * g z +
          2 * ((k + 2 : ℕ) : ℂ) * (z - 1) ^ (k + 1) * deriv g z +
          (z - 1) ^ (k + 2) * deriv (deriv g) z := fun z hz ↦ by
      have hev : deriv h =ᶠ[𝓝 z]
          fun w ↦ ((k + 2 : ℕ) : ℂ) * (w - 1) ^ (k + 1) * g w + (w - 1) ^ (k + 2) * deriv g w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        simpa [Nat.add_sub_cancel] using hd_eq w hw
      have hp1 : HasDerivAt (fun w : ℂ ↦ ((k + 2 : ℕ) : ℂ) * (w - 1) ^ (k + 1))
          (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (z - 1) ^ k) z :=
        ((((hasDerivAt_id z).sub_const (1 : ℂ)).pow (k + 1)).const_mul
          ((k + 2 : ℕ) : ℂ)).congr_deriv (by simp [id]; ring)
      have hp2 : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ (k + 2))
          (((k + 2 : ℕ) : ℂ) * (z - 1) ^ (k + 1)) z :=
        (((hasDerivAt_id z).sub_const (1 : ℂ)).pow (k + 2)).congr_deriv (by simp [id])
      exact (((hp1.mul (hR z hz).2.1.differentiableAt.hasDerivAt).add
        (hp2.mul (hR z hz).2.1.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq
          hev).deriv.trans (by ring)
    let B : ℂ → ℂ := fun z ↦
      (z ^ 2 * (z + 1) * ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) +
        (4 * z ^ 3 - 2 * z) * ((k + 2 : ℕ) : ℂ) +
        (2 * z ^ 2 - (μ : ℂ) ^ 2 - 1 / 4) * (z - 1)) * g z +
      (2 * z ^ 2 * (z ^ 2 - 1) * ((k + 2 : ℕ) : ℂ) + (4 * z ^ 3 - 2 * z) * (z - 1)) * deriv g z +
      z ^ 2 * (z ^ 2 - 1) * (z - 1) * deriv (deriv g) z
    have hB_zero : ∀ᶠ z in 𝓝[≠] (1 : ℂ), B z = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 hR0), self_mem_nhdsWithin]
        with z hz hz1
      have hode_z := (hR z hz).2.2
      have hfac : carlemanODEOp μ h z = (z - 1) ^ (k + 1) * B z := by
        dsimp only [carlemanODEOp, B]
        rw [(hR z hz).1, show deriv h z = ((k + 2 : ℕ) : ℂ) * (z - 1) ^ (k + 1) * g z +
          (z - 1) ^ (k + 2) * deriv g z by simpa [Nat.add_sub_cancel] using hd_eq z hz, hd2_eq z hz]
        simp only [smul_eq_mul]; ring
      rw [hfac] at hode_z
      exact (mul_eq_zero.mp hode_z).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hz1))
    have hc0 : ContinuousAt (fun z : ℂ ↦
        z ^ 2 * (z + 1) * ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) +
          (4 * z ^ 3 - 2 * z) * ((k + 2 : ℕ) : ℂ) +
          (2 * z ^ 2 - (μ : ℂ) ^ 2 - 1 / 4) * (z - 1)) 1 := Continuous.continuousAt (by fun_prop)
    have hc1 : ContinuousAt (fun z : ℂ ↦
        2 * z ^ 2 * (z ^ 2 - 1) * ((k + 2 : ℕ) : ℂ) + (4 * z ^ 3 - 2 * z) * (z - 1)) 1 :=
      Continuous.continuousAt (by fun_prop)
    have hB_cont : ContinuousAt B 1 :=
      ((hc0.mul hg_an.continuousAt).add (hc1.mul hg_an.deriv.continuousAt)).add
        ((Continuous.continuousAt (by fun_prop)).mul hg_an.deriv.deriv.continuousAt)
    have hB1 : B 1 = 0 := tendsto_nhds_unique (hB_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm hB_zero))
    dsimp only [B] at hB1
    have hsimp : (2 * ((k + 2 : ℕ) : ℂ) ^ 2) * g 1 = 0 := by
      push_cast at hB1 ⊢; linear_combination hB1
    exact hg1 ((mul_eq_zero.mp hsimp).resolve_left
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (by exact_mod_cast (by omega : k + 2 ≠ 0)))))

private lemma carlemanODEOp_euler_series_zero (μ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (1 : ℂ) (1 / 3)) :
    carlemanODEOp μ (fun w ↦ carlemanEigenfun w μ) z = 0 := by
  set a : ℂ := (1 : ℂ) / 4 + I * (μ : ℂ) / 2
  set b : ℂ := (3 : ℂ) / 4 + I * (μ : ℂ) / 2
  have hc := one_add_natCast_ne_zero
  have hc1 : ∀ n : ℕ, ((1 : ℂ) + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  set s : ℂ := -(1 : ℂ) / 2 + I * (μ : ℂ)
  let G : ℂ → ℂ := fun w ↦ ₂F₁ a b 1 (1 - w ^ 2)
  let G' : ℂ → ℂ := fun w ↦ -2 * w * (a * b * ₂F₁ (a + 1) (b + 1) 2 (1 - w ^ 2))
  let G'' : ℂ → ℂ := fun w ↦ -2 * (a * b * ₂F₁ (a + 1) (b + 1) 2 (1 - w ^ 2)) +
    4 * w ^ 2 * (a * b * ((a + 1) * (b + 1) / 2 * ₂F₁ (a + 2) (b + 2) 3 (1 - w ^ 2)))
  have hG_d1 : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 3), HasDerivAt G (G' w) w := fun w hw ↦ by
    have hpol : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (-(2 * w)) w :=
      ((hasDerivAt_pow 2 w).const_sub 1).congr_deriv (by ring)
    exact ((hasDerivAt_ordinaryHypergeometric a b hc (ball_one_third_inv_sub hw).2.2.1).comp w
      hpol).congr_deriv (by dsimp only [G']; rw [div_one, show (1 : ℂ) + 1 = 2 by norm_num]; ring)
  have hG_d2 : HasDerivAt G' (G'' z) z := by
    have hd_lin : HasDerivAt (fun u : ℂ ↦ -2 * u) (-2) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
    have hpol : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (-(2 * z)) z :=
      ((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
    have hd_hyp := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1
      (ball_one_third_inv_sub hz).2.2.1).const_mul (a * b)).comp z hpol
    have hfun : G' =ᶠ[𝓝 z] ((fun u : ℂ ↦ -2 * u) *
        ((fun y : ℂ ↦ a * b * ₂F₁ (a + 1) (b + 1) (1 + 1) y) ∘ fun u : ℂ ↦ 1 - u ^ 2)) :=
      Eventually.of_forall fun u ↦ by
        dsimp only [G', Pi.mul_apply, Function.comp_apply]; rw [show (1 : ℂ) + 1 = 2 by norm_num]
    refine ((hd_lin.mul hd_hyp).congr_of_eventuallyEq hfun).congr_deriv ?_
    dsimp only [Function.comp_apply, G'']
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show (1 : ℂ) + 1 + 1 = 3 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num]; ring
  let u₁' : ℂ → ℂ := fun w ↦ s * w ^ (s - 1) * G w + w ^ s * G' w
  have hu₁_d1 : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 3),
      HasDerivAt (fun u ↦ carlemanEigenfun u μ) (u₁' w) w := fun w hw ↦ by
    have hev : (fun u ↦ carlemanEigenfun u μ) =ᶠ[𝓝 w] fun u ↦ u ^ s * G u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
      rw [carlemanEigenfun_eq_ordinaryHypergeometric (ball_one_third_inv_sub hu).2.2.1 μ]
      dsimp only [s, G, a, b]; push_cast; ring_nf
    have hpow : HasDerivAt (fun u : ℂ ↦ u ^ s) (s * w ^ (s - 1)) w := by
      simpa using (hasDerivAt_id w).cpow_const (c := s)
        (mem_slitPlane_iff.mpr (Or.inl (ball_one_third_inv_sub hw).1))
    exact ((hpow.mul (hG_d1 w hw)).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [u₁'])
  have hu₁_d2 : deriv (deriv (fun u ↦ carlemanEigenfun u μ)) z =
      s * (s - 1) * z ^ (s - 2) * G z + 2 * s * z ^ (s - 1) * G' z + z ^ s * G'' z := by
    have hev : deriv (fun u ↦ carlemanEigenfun u μ) =ᶠ[𝓝 z] u₁' := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact (hu₁_d1 w hw).deriv
    have hz_slit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (ball_one_third_inv_sub hz).1)
    have hp1 : HasDerivAt (fun w : ℂ ↦ s * w ^ (s - 1)) (s * (s - 1) * z ^ (s - 2)) z :=
      (((hasDerivAt_id z).cpow_const (c := s - 1) hz_slit).const_mul s).congr_deriv
        (by rw [show s - 1 - 1 = s - 2 by ring]; simp [id]; ring)
    have hp0 : HasDerivAt (fun w : ℂ ↦ w ^ s) (s * z ^ (s - 1)) z :=
      ((hasDerivAt_id z).cpow_const (c := s) hz_slit).congr_deriv (by simp [id])
    exact (((hp1.mul (hG_d1 z hz)).add (hp0.mul hG_d2)).congr_of_eventuallyEq hev).deriv.trans
      (by ring)
  obtain ⟨_, hz_ne, hwz_lt, _⟩ := ball_one_third_inv_sub hz
  have hpow1 : z ^ (s - 1) * z = z ^ s := by
    have h := (cpow_add (s - 1) 1 hz_ne).symm; rwa [cpow_one, sub_add_cancel] at h
  have hpow2 : z ^ (s - 2) * z ^ 2 = z ^ s := by
    have h := (cpow_add (s - 2) ((2 : ℕ) : ℂ) hz_ne).symm
    rw [cpow_natCast] at h; exact h.trans (by congr 1; push_cast; ring)
  have hode := ordinaryHypergeometric_ode_eval a b 1 hc hwz_lt
  rw [div_one, show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) + 2 = 3 by norm_num] at hode
  have hab_sum : a + b = 1 + I * (μ : ℂ) := by simp only [a, b]; ring
  have hab_prod : a * b = 3 / 16 + I * (μ : ℂ) / 2 - (μ : ℂ) ^ 2 / 4 := by
    calc a * b = 3 / 16 + I * (μ : ℂ) / 2 + I ^ 2 * ((μ : ℂ) ^ 2 / 4) := by simp only [a, b]; ring
      _ = 3 / 16 + I * (μ : ℂ) / 2 - (μ : ℂ) ^ 2 / 4 := by rw [I_sq]; ring
  have hab1_prod : (a + 1) * (b + 1) = 35 / 16 + 3 * I * (μ : ℂ) / 2 - (μ : ℂ) ^ 2 / 4 := by
    rw [show (a + 1) * (b + 1) = a * b + (a + b) + 1 by ring, hab_prod, hab_sum]; ring
  have hs_sq : s * (s - 1) = 3 / 4 - 2 * I * (μ : ℂ) - (μ : ℂ) ^ 2 := by
    calc s * (s - 1) = 3 / 4 - 2 * I * (μ : ℂ) + I ^ 2 * (μ : ℂ) ^ 2 := by simp only [s]; ring
      _ = 3 / 4 - 2 * I * (μ : ℂ) - (μ : ℂ) ^ 2 := by rw [I_sq]; ring
  have hu₁_val : carlemanEigenfun z μ = z ^ s * G z := by
    rw [carlemanEigenfun_eq_ordinaryHypergeometric hwz_lt μ]
    dsimp only [s, G, a, b]; push_cast; ring_nf
  dsimp only [carlemanODEOp]; rw [hu₁_d2, (hu₁_d1 z hz).deriv, hu₁_val]
  dsimp only [u₁', G, G', G'']; rw [hab_sum, hab_prod, hab1_prod] at hode
  rw [hab_prod, hab1_prod, hs_sq]
  have hs_def : s = -(1 : ℂ) / 2 + I * (μ : ℂ) := rfl
  linear_combination -4 * z ^ 2 * z ^ s * hode +
    ((z ^ 2 - 1) * (3 / 4 - 2 * I * (μ : ℂ) - (μ : ℂ) ^ 2) * ₂F₁ a b 1 (1 - z ^ 2)) * hpow2 +
    ((4 * z ^ 2 - 2) * s * ₂F₁ a b 1 (1 - z ^ 2) + 2 * z ^ 2 * (z ^ 2 - 1) * s * (-2) *
      (3 / 16 + I * (μ : ℂ) / 2 - (μ : ℂ) ^ 2 / 4) * ₂F₁ (a + 1) (b + 1) 2 (1 - z ^ 2)) * hpow1 +
    ((4 * z ^ 2 - 2) * z ^ s * ₂F₁ a b 1 (1 - z ^ 2) - 4 * z ^ 2 * (z ^ 2 - 1) * z ^ s *
      (3 / 16 + I * (μ : ℂ) / 2 - (μ : ℂ) ^ 2 / 4) * ₂F₁ (a + 1) (b + 1) 2 (1 - z ^ 2)) * hs_def

private lemma carlemanODEOp_inv_series_zero (μ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (1 : ℂ) (1 / 3)) :
    let a : ℂ := (1 : ℂ) / 2 + I * (μ : ℂ)
    let b : ℂ := (1 : ℂ) / 2 - I * (μ : ℂ)
    carlemanODEOp μ (fun w ↦ w⁻¹ * ₂F₁ a b 1 ((1 - w⁻¹) / 2)) z = 0 := by
  intro a b
  have hc := one_add_natCast_ne_zero
  have hc1 : ∀ n : ℕ, ((1 : ℂ) + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  let H : ℂ → ℂ := fun w ↦ ₂F₁ a b 1 ((1 - w⁻¹) / 2)
  let H' : ℂ → ℂ := fun w ↦ (1 / (2 * w ^ 2)) * (a * b * ₂F₁ (a + 1) (b + 1) 2 ((1 - w⁻¹) / 2))
  let H'' : ℂ → ℂ := fun w ↦ (-1 / w ^ 3) * (a * b * ₂F₁ (a + 1) (b + 1) 2 ((1 - w⁻¹) / 2)) +
    (1 / (4 * w ^ 4)) * (a * b * ((a + 1) * (b + 1) / 2 * ₂F₁ (a + 2) (b + 2) 3 ((1 - w⁻¹) / 2)))
  have hmap : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 3),
      HasDerivAt (fun u : ℂ ↦ (1 - u⁻¹) / 2) (1 / (2 * w ^ 2)) w := fun w hw ↦ by
    have hw_ne := (ball_one_third_inv_sub hw).2.1
    exact (((hasDerivAt_inv hw_ne).const_sub 1).div_const 2).congr_deriv (by field_simp [hw_ne])
  have hH_d1 : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 3), HasDerivAt H (H' w) w := fun w hw ↦
    ((hasDerivAt_ordinaryHypergeometric a b hc (ball_one_third_inv_sub hw).2.2.2).comp w
      (hmap w hw)).congr_deriv
      (by dsimp only [H']; rw [div_one, show (1 : ℂ) + 1 = 2 by norm_num]; ring)
  have hH_d2 : HasDerivAt H' (H'' z) z := by
    obtain ⟨_, hz_ne, _, hwz_lt⟩ := ball_one_third_inv_sub hz
    have hp : HasDerivAt (fun w : ℂ ↦ 2 * w ^ 2) (4 * z) z :=
      ((hasDerivAt_pow 2 z).const_mul 2).congr_deriv (by ring)
    have hd_pref : HasDerivAt (fun w : ℂ ↦ 1 / (2 * w ^ 2)) (-1 / z ^ 3) z :=
      ((hasDerivAt_const z (1 : ℂ)).div hp
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz_ne))).congr_deriv (by field_simp [hz_ne]; ring)
    have hd_hyp := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hwz_lt).const_mul
      (a * b)).comp z (hmap z hz)
    have hfun : H' =ᶠ[𝓝 z] ((fun w : ℂ ↦ 1 / (2 * w ^ 2)) *
        ((fun y : ℂ ↦ a * b * ₂F₁ (a + 1) (b + 1) (1 + 1) y) ∘ fun u : ℂ ↦ (1 - u⁻¹) / 2)) :=
      Eventually.of_forall fun u ↦ by
        dsimp only [H', Pi.mul_apply, Function.comp_apply]; rw [show (1 : ℂ) + 1 = 2 by norm_num]
    refine ((hd_pref.mul hd_hyp).congr_of_eventuallyEq hfun).congr_deriv ?_
    dsimp only [Function.comp_apply, H'']
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show (1 : ℂ) + 1 + 1 = 3 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num]
    field_simp [hz_ne]; ring
  let u₂ : ℂ → ℂ := fun w ↦ w⁻¹ * H w
  let u₂' : ℂ → ℂ := fun w ↦ -(w ^ 2)⁻¹ * H w + w⁻¹ * H' w
  have hu₂_d1 : ∀ w ∈ Metric.ball (1 : ℂ) (1 / 3), HasDerivAt u₂ (u₂' w) w := fun w hw ↦
    (((hasDerivAt_inv (ball_one_third_inv_sub hw).2.1).mul (hH_d1 w hw)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [u₂'])
  have hu₂_d2 : deriv (deriv u₂) z = (2 / z ^ 3) * H z - (2 / z ^ 2) * H' z + z⁻¹ * H'' z := by
    have hz_ne := (ball_one_third_inv_sub hz).2.1
    have hev : deriv u₂ =ᶠ[𝓝 z] u₂' :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ (hu₂_d1 w hw).deriv
    have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := (hasDerivAt_pow 2 z).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun w : ℂ ↦ -(w ^ 2)⁻¹) (2 / z ^ 3) z :=
      ((hp.inv (pow_ne_zero 2 hz_ne)).neg).congr_deriv (by field_simp [hz_ne])
    exact ((((hp1.mul (hH_d1 z hz)).add ((hasDerivAt_inv hz_ne).mul hH_d2)).congr_of_eventuallyEq
      hev).deriv).trans (by field_simp [hz_ne]; ring)
  obtain ⟨_, hz_ne, _, hwz_lt⟩ := ball_one_third_inv_sub hz
  have hode := ordinaryHypergeometric_ode_eval a b 1 hc hwz_lt
  rw [div_one, show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) + 2 = 3 by norm_num] at hode
  have hab_sum : a + b = 1 := by simp only [a, b]; ring
  have hab_prod : a * b = 1 / 4 + (μ : ℂ) ^ 2 := by
    calc a * b = (1 / 2) ^ 2 - I ^ 2 * (μ : ℂ) ^ 2 := by simp only [a, b]; ring
      _ = 1 / 4 + (μ : ℂ) ^ 2 := by rw [I_sq]; ring
  have hab1_prod : (a + 1) * (b + 1) = 9 / 4 + (μ : ℂ) ^ 2 := by
    rw [show (a + 1) * (b + 1) = a * b + (a + b) + 1 by ring, hab_prod, hab_sum]; ring
  set F₀ : ℂ := ₂F₁ a b 1 ((1 - z⁻¹) / 2)
  set F₁ : ℂ := ₂F₁ (a + 1) (b + 1) 2 ((1 - z⁻¹) / 2)
  set F₂ : ℂ := ₂F₁ (a + 2) (b + 2) 3 ((1 - z⁻¹) / 2)
  dsimp only [carlemanODEOp]
  change z ^ 2 * (z ^ 2 - 1) * deriv (deriv u₂) z + (4 * z ^ 3 - 2 * z) * deriv u₂ z +
      (2 * z ^ 2 - (μ : ℂ) ^ 2 - 1 / 4) * u₂ z = 0
  rw [hu₂_d2, (hu₂_d1 z hz).deriv]; dsimp only [u₂, u₂', H, H', H'']
  change ((1 - z⁻¹) / 2) * (1 - (1 - z⁻¹) / 2) * (a * b * ((a + 1) * (b + 1) / 2 * F₂)) +
      (1 - (a + b + 1) * ((1 - z⁻¹) / 2)) * (a * b * F₁) - a * b * F₀ = 0 at hode
  change z ^ 2 * (z ^ 2 - 1) * (2 / z ^ 3 * F₀ - 2 / z ^ 2 * (1 / (2 * z ^ 2) * (a * b * F₁)) +
      z⁻¹ * (-1 / z ^ 3 * (a * b * F₁) +
        1 / (4 * z ^ 4) * (a * b * ((a + 1) * (b + 1) / 2 * F₂)))) +
    (4 * z ^ 3 - 2 * z) * (-(z ^ 2)⁻¹ * F₀ + z⁻¹ * (1 / (2 * z ^ 2) * (a * b * F₁))) +
    (2 * z ^ 2 - (μ : ℂ) ^ 2 - 1 / 4) * (z⁻¹ * F₀) = 0
  rw [hab_sum, hab_prod, hab1_prod] at hode; rw [hab_prod, hab1_prod]
  field_simp [hz_ne] at hode ⊢; linear_combination hode

/-- Quadratic hypergeometric identity near `z = 1`: on `‖z - 1‖ < 1 / 3`,
`carlemanEigenfun z μ = z⁻¹ * ₂F₁(1/2 + I * μ, 1/2 - I * μ; 1; (1 - z⁻¹) / 2)`. -/
theorem carlemanEigenfun_eq_ordinaryHypergeometric_inv_sub {z : ℂ}
    (hz : z ∈ Metric.ball (1 : ℂ) (1 / 3)) (μ : ℝ) :
    carlemanEigenfun z μ =
      z⁻¹ * ₂F₁ ((1 : ℂ) / 2 + I * (μ : ℂ)) ((1 : ℂ) / 2 - I * (μ : ℂ)) 1 ((1 - z⁻¹) / 2) := by
  set a : ℂ := (1 : ℂ) / 2 + I * (μ : ℂ)
  set b : ℂ := (1 : ℂ) / 2 - I * (μ : ℂ)
  let u₂ : ℂ → ℂ := fun w ↦ w⁻¹ * ₂F₁ a b 1 ((1 - w⁻¹) / 2)
  have hu₁_an : AnalyticOnNhd ℂ (fun w ↦ carlemanEigenfun w μ) (Metric.ball (1 : ℂ) (1 / 3)) :=
    DifferentiableOn.analyticOnNhd
      ((differentiableOn_carlemanEigenfun μ).mono fun _ hw ↦ (ball_one_third_inv_sub hw).1)
      Metric.isOpen_ball
  have hu₂_an : AnalyticOnNhd ℂ u₂ (Metric.ball (1 : ℂ) (1 / 3)) :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ by
      obtain ⟨_, hw_ne, _, hw_lt⟩ := ball_one_third_inv_sub hw
      exact ((differentiableAt_inv hw_ne).mul
        ((hasDerivAt_ordinaryHypergeometric a b one_add_natCast_ne_zero hw_lt).differentiableAt.comp
          w (((differentiableAt_inv hw_ne).const_sub 1).div_const 2))).differentiableWithinAt)
      Metric.isOpen_ball
  have hdiff_an := (hu₁_an 1 (Metric.mem_ball_self (by positivity))).sub
    (hu₂_an 1 (Metric.mem_ball_self (by positivity)))
  have hdiff_ode : ∀ᶠ w in 𝓝 (1 : ℂ),
      carlemanODEOp μ (fun u ↦ carlemanEigenfun u μ - u₂ u) w = 0 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by positivity : (0 : ℝ) < 1 / 3)] with w hw
    have hd1_sub : ∀ u ∈ Metric.ball (1 : ℂ) (1 / 3),
        deriv (fun v ↦ carlemanEigenfun v μ - u₂ v) u =
          deriv (fun v ↦ carlemanEigenfun v μ) u - deriv u₂ u := fun u hu ↦
      (((hu₁_an u hu).differentiableAt.hasDerivAt).sub
        (hu₂_an u hu).differentiableAt.hasDerivAt).deriv
    have hd2_sub : deriv (deriv (fun u ↦ carlemanEigenfun u μ - u₂ u)) w =
        deriv (deriv (fun v ↦ carlemanEigenfun v μ)) w - deriv (deriv u₂) w := by
      rw [Filter.EventuallyEq.deriv_eq
        (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦ hd1_sub u hu)]
      exact ((((hu₁_an w hw).deriv).differentiableAt.hasDerivAt).sub
        ((hu₂_an w hw).deriv).differentiableAt.hasDerivAt).deriv
    have h1 := carlemanODEOp_euler_series_zero μ hw
    have h2 : carlemanODEOp μ u₂ w = 0 := carlemanODEOp_inv_series_zero μ hw
    dsimp only [carlemanODEOp] at h1 h2 ⊢; rw [hd2_sub, hd1_sub w hw]; linear_combination h1 - h2
  have hzero_nhd := carlemanODE_unique_at_one hdiff_an
    (by simp [carlemanEigenfun_one, u₂, ordinaryHypergeometric_zero]) hdiff_ode
  exact (hu₁_an.eqOn_of_preconnected_of_eventuallyEq hu₂_an
    (convex_ball (1 : ℂ) (1 / 3)).isPreconnected (Metric.mem_ball_self (by positivity))
    (hzero_nhd.mono fun _ hw ↦ sub_eq_zero.mp hw)) hz

/-- **Mehler–Dirichlet representation of `carlemanEigenfun`**: for all `z ∈ slitRightHalfPlane`
and `μ : ℝ`, `carlemanEigenfun z μ = z⁻¹ * mehlerLegendre z μ`. -/
theorem carlemanEigenfun_eq_inv_mul_mehlerLegendre {z : ℂ} (hz : z ∈ slitRightHalfPlane) (μ : ℝ) :
    carlemanEigenfun z μ = z⁻¹ * mehlerLegendre z μ := by
  have han_l : AnalyticOnNhd ℂ (fun w ↦ carlemanEigenfun w μ) slitRightHalfPlane :=
    DifferentiableOn.analyticOnNhd
      ((differentiableOn_carlemanEigenfun μ).mono slitRightHalfPlane_subset_re_pos)
      isOpen_slitRightHalfPlane
  have han_r : AnalyticOnNhd ℂ (fun w ↦ w⁻¹ * mehlerLegendre w μ) slitRightHalfPlane :=
    DifferentiableOn.analyticOnNhd
      (fun w hw ↦ ((differentiableAt_inv (ne_zero_of_mem_slitRightHalfPlane hw)).mul
        ((differentiableOn_mehlerLegendre μ).differentiableAt
          (isOpen_slitRightHalfPlane.mem_nhds hw))).differentiableWithinAt)
      isOpen_slitRightHalfPlane
  have heq_real : ∀ x ∈ Ioo (1 : ℝ) (4 / 3),
      carlemanEigenfun (x : ℂ) μ = (x : ℂ)⁻¹ * mehlerLegendre (x : ℂ) μ := fun x hx ↦ by
    have hx_ball : (x : ℂ) ∈ Metric.ball (1 : ℂ) (1 / 3) := by
      rw [Metric.mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real,
        Real.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    rw [carlemanEigenfun_eq_ordinaryHypergeometric_inv_sub hx_ball μ,
      mehlerLegendre_ofReal_eq_ordinaryHypergeometric ⟨hx.1, by linarith [hx.2]⟩ μ]
    congr 3; push_cast; rfl
  exact han_l.eqOn_of_preconnected_of_frequently_eq han_r isPreconnected_slitRightHalfPlane
    (ofReal_mem_slitRightHalfPlane_iff.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    (frequently_ofReal_mem_nhdsNE (Filter.Eventually.mono
      (isOpen_Ioo.mem_nhds (by norm_num : (5 / 4 : ℝ) ∈ Ioo 1 (4 / 3))) heq_real)) hz

/-- Evenness in `μ`: `carlemanEigenfun z (-μ) = carlemanEigenfun z μ` for `0 < z.re`. -/
theorem carlemanEigenfun_neg_param {z : ℂ} (hz : 0 < z.re) (μ : ℝ) :
    carlemanEigenfun z (-μ) = carlemanEigenfun z μ := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have heq_nhd : ∀ᶠ w in 𝓝 (2 : ℂ), carlemanEigenfun w (-μ) = carlemanEigenfun w μ := by
    filter_upwards [isOpen_slitRightHalfPlane.mem_nhds
      (ofReal_mem_slitRightHalfPlane_iff.mpr one_lt_two)] with w hw
    rw [carlemanEigenfun_eq_inv_mul_mehlerLegendre hw (-μ), mehlerLegendre_neg_param,
      carlemanEigenfun_eq_inv_mul_mehlerLegendre hw μ]
  exact (DifferentiableOn.analyticOnNhd (differentiableOn_carlemanEigenfun (-μ))
    hU_open).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (differentiableOn_carlemanEigenfun μ) hU_open)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (2 : ℂ) ∈ {w : ℂ | 0 < w.re}) heq_nhd hz

/-- Real-valuedness on `(0, ∞)`: for every real `x > 0` and `μ : ℝ`,
`(carlemanEigenfun (x : ℂ) μ).im = 0`. -/
theorem carlemanEigenfun_real_of_pos {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    (carlemanEigenfun (x : ℂ) μ).im = 0 := by
  have hconj := carlemanEigenfun_conj (z := (x : ℂ)) (by simpa using hx) μ
  rw [conj_ofReal, carlemanEigenfun_neg_param (by simpa using hx) μ] at hconj
  exact conj_eq_iff_im.mp hconj

/-! ### Complex half-integer Laplace integral and large-`μ` asymptotics -/

/-- The complex half-integer Laplace integral: for `0 < α.re`,
`∫ u in Ioi 0, exp (-α * u) * u ^ (-1 / 2) = (π / α) ^ (1 / 2)`. -/
theorem integral_Ioi_exp_neg_mul_rpow_neg_half {α : ℂ} (hα : 0 < α.re) :
    (∫ u : ℝ in Ioi 0, exp (-α * (u : ℂ)) * ((u ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) =
      ((π : ℂ) / α) ^ ((1 : ℂ) / 2) := by
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) zero_lt_two]
  have hcongr : EqOn (fun x : ℝ ↦ (2 * x ^ ((2 : ℝ) - 1)) •
      (exp (-α * ((x ^ (2 : ℝ) : ℝ) : ℂ)) * (((x ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)))
      (fun x : ℝ ↦ (2 : ℂ) * exp (-α * (x : ℂ) ^ 2)) (Ioi 0) := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have hr2 : (x ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) = x⁻¹ := by
      rw [← Real.rpow_mul hx0.le]; norm_num [Real.rpow_neg_one]
    have hsq : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ofReal_pow]
    dsimp only; rw [Complex.real_smul, show x ^ ((2 : ℝ) - 1) = x by norm_num, hr2, hsq]
    push_cast; field_simp [ofReal_ne_zero.mpr hx0.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_gaussian_complex_Ioi hα]; ring

private lemma cpow_cancellation_half {α : ℂ} (hα : 0 < α.re) :
    (α / 2) * (α / 2) ^ (-(1 : ℂ) / 2) * (((π : ℂ) / α) ^ ((1 : ℂ) / 2)) =
      ((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have han_l : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (w / 2) * (w / 2) ^ (-(1 : ℂ) / 2) * (((π : ℂ) / w) ^ ((1 : ℂ) / 2))) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have hw0 : w ≠ 0 := fun h0 ↦ hw.out.ne' (by rw [h0, zero_re])
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ z / 2) w := differentiableAt_id.div_const 2
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (π : ℂ) / z) w :=
      (differentiableAt_const (π : ℂ)).div differentiableAt_id hw0
    have hs1 : w / 2 ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inl (by simp only [div_ofNat_re]; linarith [hw.out]))
    have hs2 : (π : ℂ) / w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by
      rw [div_eq_mul_inv, show (π : ℂ) * w⁻¹ = π • w⁻¹ by simp [Complex.real_smul], smul_re,
        smul_eq_mul, inv_re]
      exact mul_pos pi_pos (div_pos hw (normSq_pos.mpr hw0))))
    exact ((hd1.mul (hd1.cpow_const hs1)).mul (hd2.cpow_const hs2)).differentiableWithinAt
  have han_r : AnalyticOnNhd ℂ (fun _ : ℂ ↦ ((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) U :=
    DifferentiableOn.analyticOnNhd (differentiableOn_const _) hU_open
  have heq_real : ∀ x : ℝ, 0 < x →
      ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ (-(1 : ℂ) / 2) * (((π : ℂ) / (x : ℂ)) ^ ((1 : ℂ) / 2)) =
        ((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := fun x hx ↦ by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (π : ℂ) / (x : ℂ) = ((π / x : ℝ) : ℂ) by push_cast; rfl,
      show -(1 : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity),
      ← ofReal_cpow (by positivity), ← ofReal_mul, ← ofReal_mul]
    congr 1
    rw [← Real.rpow_one_add' (half_pos hx).le (by norm_num),
      show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num,
      ← Real.mul_rpow (half_pos hx).le (div_pos pi_pos hx).le,
      show x / 2 * (π / x) = π / 2 by field_simp [hx.ne'] ]
  exact han_l.eqOn_of_preconnected_of_frequently_eq han_r (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U])
    (frequently_ofReal_mem_nhdsNE
      (Filter.Eventually.mono (eventually_gt_nhds zero_lt_one) heq_real)) hα

private lemma tendsto_mehler_neg_tail {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    Tendsto (fun μ : ℝ ↦ ((Real.sqrt (2 * π * μ) : ℂ) * exp (-((μ : ℂ) * carlemanPhase z))) *
      ∫ t in (-1 : ℝ)..0, exp ((μ : ℂ) * carlemanPhase z * (t : ℂ)) * mehlerKernel z t)
      atTop (𝓝 0) := by
  set α : ℂ := carlemanPhase z
  have hα_pos := (re_carlemanPhase_mem_Ioo hz).1
  set C_tail : ℝ := (‖α‖ / 2) * (α.re / π)⁻¹ *
    ∫ t in (-1 : ℝ)..0, (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)
  have hnorm_tendsto : Tendsto (fun μ : ℝ ↦
      Real.sqrt (2 * π) * C_tail * (μ ^ ((1 : ℝ) / 2) * Real.exp (-α.re * μ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 : ℝ) / 2) α.re hα_pos).const_mul
      (Real.sqrt (2 * π) * C_tail)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_tendsto)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with μ hμ
  have hint_neg : ∀ᵐ (t : ℝ) ∂volume, t ∈ Ioc (-1 : ℝ) 0 →
      ‖exp ((μ : ℂ) * α * (t : ℂ)) * mehlerKernel z t‖ ≤
        ((‖α‖ / 2) * (α.re / π)⁻¹) * ((1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) := by
    rw [← uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (by norm_num : (-1 : ℝ) ≤ 0)] with t ht hmem
    obtain ⟨ht_lo, ht_hi⟩ := ht hmem
    have hexp_le : ‖exp ((μ : ℂ) * α * (t : ℂ))‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff, show ((μ : ℂ) * α * (t : ℂ)).re = μ * α.re * t by
        simp [mul_re] ]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hμ hα_pos.le) ht_hi.le
    have hker := norm_mehlerIntegrand_le hz 0 hα_pos le_rfl le_rfl ⟨ht_lo, ht_hi.trans zero_lt_one⟩
    simp only [ofReal_zero, zero_mul, exp_zero, one_mul, abs_zero, Real.exp_zero] at hker
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans (by simpa [α] using hker)
  have hw_int : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2)) volume (-1) 0 :=
    intervalIntegrable_arcsin_weight.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right zero_le_one)
  have hint_le : ‖∫ t in (-1 : ℝ)..0, exp ((μ : ℂ) * α * (t : ℂ)) * mehlerKernel z t‖ ≤ C_tail := by
    simpa only [C_tail, intervalIntegral.integral_const_mul] using
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 : ℝ) ≤ 0) hint_neg
        (hw_int.const_mul ((‖α‖ / 2) * (α.re / π)⁻¹))
  rw [norm_mul, show ‖(Real.sqrt (2 * π * μ) : ℂ) * exp (-((μ : ℂ) * α))‖ =
      Real.sqrt (2 * π) * (μ ^ ((1 : ℝ) / 2) * Real.exp (-α.re * μ)) by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp, neg_re, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, show 2 * π * μ = (2 * π) * μ by ring,
      Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow,
      show -α.re * μ = -(μ * α.re) by ring]; ring]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

private lemma tendsto_mehler_pos_rescaled {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    Tendsto (fun μ : ℝ ↦ ∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) μ).indicator (fun v ↦
      exp (-carlemanPhase z * (v : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        mehlerKernel z (1 - v / μ)) u)
      atTop (𝓝 (((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * (sin (carlemanPhase z)) ^ (-(1 : ℂ) / 2))) := by
  set α : ℂ := carlemanPhase z
  obtain ⟨hα_pos, hα_lt⟩ := re_carlemanPhase_mem_Ioo hz
  let ψ : ℝ → ℝ → ℂ := fun μ u ↦ (Ioc (0 : ℝ) μ).indicator (fun v ↦
    exp (-α * (v : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - v / μ)) u
  let ψ_lim : ℝ → ℂ := fun u ↦ exp (-α * (u : ℂ)) * ((u ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
    ((α / 2) * (α / 2) ^ (-(1 : ℂ) / 2) * (sin α) ^ (-(1 : ℂ) / 2))
  set C_dom : ℝ := (‖α‖ / 2) * (α.re / π)⁻¹
  have hdom_int : IntegrableOn
      (fun u : ℝ ↦ C_dom * (u ^ (-(1 : ℝ) / 2) * Real.exp (-α.re * u))) (Ioi 0) :=
    Integrable.congr ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 : ℝ) / 2) (p := 1)
      (b := α.re) (by norm_num) zero_lt_one hα_pos).const_mul C_dom)
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.rpow_one])
  have hψ_meas : ∀ᶠ μ : ℝ in atTop, AEStronglyMeasurable (ψ μ) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hcont : ContinuousOn (fun v : ℝ ↦
        exp (-α * (v : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - v / μ))
        (Ioo 0 μ) :=
      (((Complex.continuous_exp.comp (by fun_prop)).continuousOn).mul continuousOn_const).mul
        ((continuousOn_mehlerKernel hz).comp (Continuous.continuousOn (by fun_prop)) fun v hv ↦
          ⟨by linarith [(div_lt_one hμ).mpr hv.2], by linarith [div_pos hv.1 hμ]⟩)
    exact (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hcont.aestronglyMeasurable measurableSet_Ioo)).congr
      (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Ioc)).restrict
  have hψ_bound : ∀ᶠ μ : ℝ in atTop, ∀ᵐ u : ℝ ∂(volume.restrict (Ioi 0)),
      ‖ψ μ u‖ ≤ C_dom * (u ^ (-(1 : ℝ) / 2) * Real.exp (-α.re * u)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ μ} = 0 by simp)] with u hu_ne hu_pos
    dsimp only [ψ]
    by_cases hmem : u ∈ Ioc (0 : ℝ) μ
    · rw [indicator_of_mem hmem]
      have hu_lt : u < μ := lt_of_le_of_ne hmem.2 hu_ne
      have hhalf_pos : 0 < u / (2 * μ) := div_pos hu_pos (by positivity)
      have hhalf_lt : u / (2 * μ) < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      obtain ⟨hc1_pos, hc1_le⟩ := re_sin_mul_ofReal_ge hα_pos le_rfl hα_lt.le
        (s := u / (2 * μ)) hhalf_pos (by linarith)
      obtain ⟨hc2_pos, hc2_le⟩ := re_sin_mul_ofReal_ge hα_pos le_rfl hα_lt.le
        (s := 1 - u / (2 * μ)) (by linarith) (by linarith)
      have hs_im : (-(1 : ℂ) / 2).im = 0 := by simp
      have hs_re : (-(1 : ℂ) / 2).re = -(1 : ℝ) / 2 := by norm_num
      have hb1 : ‖(sin (α * ((u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2)‖ ≤
          ((α.re / π) * (u / μ)) ^ (-(1 : ℝ) / 2) := by
        rw [← hs_re, show (α.re / π) * (u / μ) = (2 / π * α.re) * (u / (2 * μ)) by ring]
        exact norm_cpow_le_of_re_pos (hc1_pos.trans_le hc1_le) hs_im (by rw [hs_re]; norm_num)
          hc1_pos hc1_le
      have hb2 : ‖(sin (α * ((1 - u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2)‖ ≤
          (α.re / π) ^ (-(1 : ℝ) / 2) := by
        have hlo : α.re / π ≤ (2 / π * α.re) * (1 - u / (2 * μ)) :=
          (show α.re / π = (2 / π * α.re) * (1 / 2) by ring).trans_le
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        exact hs_re ▸ norm_cpow_le_of_re_pos (hc2_pos.trans_le hc2_le) hs_im
          (by rw [hs_re]; norm_num) (div_pos hα_pos pi_pos) (hlo.trans hc2_le)
      have hd_pos : 0 < α.re / π := div_pos hα_pos pi_pos
      have hu0_le : 0 ≤ u := hu_pos.out.le
      have hprod_rpow : μ ^ (-(1 : ℝ) / 2) * ((α.re / π) * (u / μ)) ^ (-(1 : ℝ) / 2) *
          (α.re / π) ^ (-(1 : ℝ) / 2) = (α.re / π)⁻¹ * u ^ (-(1 : ℝ) / 2) := by
        rw [Real.mul_rpow hd_pos.le (div_nonneg hu0_le hμ.le), Real.div_rpow hu0_le hμ.le,
          div_eq_mul_inv (u ^ _), ← Real.rpow_neg hμ.le, show -(-(1 : ℝ) / 2) = 1 / 2 by ring,
          show μ ^ (-(1 : ℝ) / 2) * ((α.re / π) ^ (-(1 : ℝ) / 2) *
              (u ^ (-(1 : ℝ) / 2) * μ ^ ((1 : ℝ) / 2))) * (α.re / π) ^ (-(1 : ℝ) / 2) =
            (μ ^ (-(1 : ℝ) / 2) * μ ^ ((1 : ℝ) / 2)) *
              ((α.re / π) ^ (-(1 : ℝ) / 2) * (α.re / π) ^ (-(1 : ℝ) / 2)) *
              u ^ (-(1 : ℝ) / 2) by ring,
          ← Real.rpow_add hμ, ← Real.rpow_add hd_pos]; norm_num [Real.rpow_neg_one]
      rw [mehlerKernel_def, show (1 - (1 - u / μ)) / 2 = u / (2 * μ) by ring,
        show (1 + (1 - u / μ)) / 2 = 1 - u / (2 * μ) by ring, norm_mul, norm_mul, norm_mul,
        norm_mul, norm_div, norm_ofNat,
        show ‖exp (-α * (u : ℂ))‖ = Real.exp (-α.re * u) by rw [norm_exp]; congr 1; simp [mul_re],
        show ‖((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)‖ = μ ^ (-(1 : ℝ) / 2) by
          rw [norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hμ.le _)] ]
      have hker_bd : ‖α‖ / 2 * ‖(sin (α * ((u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2)‖ *
            ‖(sin (α * ((1 - u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2)‖ ≤
          ‖α‖ / 2 * (((α.re / π) * (u / μ)) ^ (-(1 : ℝ) / 2) * (α.re / π) ^ (-(1 : ℝ) / 2)) := by
        rw [mul_assoc]
        exact mul_le_mul le_rfl (mul_le_mul hb1 hb2 (norm_nonneg _)
          (Real.rpow_nonneg (mul_nonneg hd_pos.le (div_nonneg hu0_le hμ.le)) _))
          (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left hker_bd (by positivity)).trans_eq
        (by rw [show Real.exp (-α.re * u) * μ ^ (-(1 : ℝ) / 2) *
              (‖α‖ / 2 * (((α.re / π) * (u / μ)) ^ (-(1 : ℝ) / 2) * (α.re / π) ^ (-(1 : ℝ) / 2))) =
              (‖α‖ / 2) * Real.exp (-α.re * u) * (μ ^ (-(1 : ℝ) / 2) *
                ((α.re / π) * (u / μ)) ^ (-(1 : ℝ) / 2) * (α.re / π) ^ (-(1 : ℝ) / 2)) by ring,
            hprod_rpow]; dsimp only [C_dom]; ring)
    · rw [indicator_of_notMem hmem, norm_zero]
      have hu0 : 0 ≤ u := hu_pos.out.le; positivity
  have hψ_lim : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi 0)),
      Tendsto (fun μ : ℝ ↦ ψ μ u) atTop (𝓝 (ψ_lim u)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    have h_ev : (fun μ : ℝ ↦ exp (-α * (u : ℂ)) * ((u ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ((α / 2) *
          ((((u / μ : ℝ)⁻¹ : ℝ) : ℂ) * sin (α * ((u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2) *
          (sin (α * ((1 - u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2))) =ᶠ[atTop]
        fun μ : ℝ ↦ ψ μ u := by
      filter_upwards [eventually_ge_atTop u] with μ hμ_ge
      have hμ0 : 0 < μ := hu0.trans_le hμ_ge
      have hmem_u : u ∈ Ioc (0 : ℝ) μ := ⟨hu0, hμ_ge⟩
      have hpos_inv : 0 ≤ (u / μ)⁻¹ := inv_nonneg.mpr (div_nonneg hu0.le hμ0.le)
      dsimp only [ψ]
      rw [indicator_of_mem hmem_u, mehlerKernel_def,
        show (1 - (1 - u / μ)) / 2 = u / (2 * μ) by ring,
        show (1 + (1 - u / μ)) / 2 = 1 - u / (2 * μ) by ring,
        show ((((u / μ : ℝ)⁻¹ : ℝ) : ℂ) * sin (α * ((u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2) =
            (((u / μ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
              (sin (α * ((u / (2 * μ) : ℝ) : ℂ))) ^ (-(1 : ℂ) / 2) by
          rw [TauCeti.ofReal_mul_cpow hpos_inv, show -(1 : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) by norm_num,
            ← ofReal_cpow hpos_inv, Real.inv_rpow (div_nonneg hu0.le hμ0.le),
            ← Real.rpow_neg (div_nonneg hu0.le hμ0.le)]; norm_num,
        ← show (u ^ (-(1 : ℝ) / 2)) * ((u / μ) ^ ((1 : ℝ) / 2)) = μ ^ (-(1 : ℝ) / 2) by
          rw [Real.div_rpow hu0.le hμ0.le, div_eq_mul_inv (u ^ _), ← Real.rpow_neg hμ0.le,
            ← mul_assoc, ← Real.rpow_add hu0]; norm_num]
      push_cast; ring
    refine Tendsto.congr' h_ev ?_
    have h_div0 : Tendsto (fun μ : ℝ ↦ u / (2 * μ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    have hα_ne : α ≠ 0 := fun h0 ↦
      hα_pos.ne' (by rw [show carlemanPhase z = α from rfl, h0, zero_re])
    have h_arg0 : Tendsto (fun μ : ℝ ↦ α * ((u / (2 * μ) : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using tendsto_const_nhds.mul ((continuous_ofReal.tendsto 0).comp h_div0),
          (eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦
            mul_ne_zero hα_ne (ofReal_ne_zero.mpr (div_pos hu0 (by positivity)).ne')⟩
    have h_quot : Tendsto (fun μ : ℝ ↦ (((u / μ : ℝ)⁻¹ : ℝ) : ℂ) *
        sin (α * ((u / (2 * μ) : ℝ) : ℂ))) atTop (𝓝 (α / 2)) := by
      have hsl := ((show HasDerivAt sin 1 0 by simpa using hasDerivAt_sin (0 : ℂ))
        |>.tendsto_slope_zero.comp h_arg0).const_mul (α / 2)
      rw [mul_one] at hsl; refine hsl.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_)
      dsimp only [Function.comp_apply]; rw [zero_add, sin_zero, sub_zero, smul_eq_mul]; push_cast
      field_simp [hα_ne, ofReal_ne_zero.mpr hu0.ne', ofReal_ne_zero.mpr hμ.ne']
    have h_cpow1 := Tendsto.cpow h_quot (tendsto_const_nhds (x := -(1 : ℂ) / 2))
      (mem_slitPlane_iff.mpr (Or.inl (by simp only [α, div_ofNat_re]; linarith)))
    have h_in : Tendsto (fun μ : ℝ ↦ α * ((1 - u / (2 * μ) : ℝ) : ℂ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.mul
        ((continuous_ofReal.tendsto 1).comp (show Tendsto (fun μ : ℝ ↦ 1 - u / (2 * μ)) atTop (𝓝 1)
          by simpa using tendsto_const_nhds.sub h_div0))
    have h_cpow2 := Tendsto.cpow ((Complex.continuous_sin.tendsto α).comp h_in)
      (tendsto_const_nhds (x := -(1 : ℂ) / 2)) (sin_carlemanPhase_mem_slitPlane hz)
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul h_cpow1).mul h_cpow2)
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ ↦ C_dom * (u ^ (-(1 : ℝ) / 2) * Real.exp (-α.re * u)))
    hψ_meas hψ_bound hdom_int hψ_lim
  rwa [show (∫ u in Ioi (0 : ℝ), ψ_lim u) =
      ((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * (sin α) ^ (-(1 : ℂ) / 2) by
    dsimp only [ψ_lim]
    rw [MeasureTheory.integral_mul_const, integral_Ioi_exp_neg_mul_rpow_neg_half hα_pos,
      show (((π : ℂ) / α) ^ ((1 : ℂ) / 2)) *
          ((α / 2) * (α / 2) ^ (-(1 : ℂ) / 2) * (sin α) ^ (-(1 : ℂ) / 2)) =
        ((α / 2) * (α / 2) ^ (-(1 : ℂ) / 2) * (((π : ℂ) / α) ^ ((1 : ℂ) / 2))) *
          (sin α) ^ (-(1 : ℂ) / 2) by ring, cpow_cancellation_half hα_pos] ] at hdct

/-- **Large-parameter asymptotics of `carlemanEigenfun` (`lem:ux0asym`)**: for every
`z ∈ slitRightHalfPlane`,
`carlemanEigenfun z μ / (carlemanAmp z * exp (μ * carlemanPhase z) / √(2 * π * μ)) → 1`
as `μ → +∞`. -/
theorem tendsto_carlemanEigenfun_div_asymp {z : ℂ} (hz : z ∈ slitRightHalfPlane) :
    Tendsto (fun μ : ℝ ↦ carlemanEigenfun z μ /
      (carlemanAmp z * exp ((μ : ℂ) * carlemanPhase z) / (Real.sqrt (2 * π * μ) : ℂ)))
      atTop (𝓝 1) := by
  set α : ℂ := carlemanPhase z
  have hz_ne := ne_zero_of_mem_slitRightHalfPlane hz
  have hR_ne := carlemanAmp_ne_zero hz
  let ψ : ℝ → ℝ → ℂ := fun μ u ↦ (Ioc (0 : ℝ) μ).indicator (fun v ↦
    exp (-α * (v : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - v / μ)) u
  have hcomb : (fun μ : ℝ ↦ (z⁻¹ * ((1 / π : ℝ) : ℂ) / carlemanAmp z) *
      ((((Real.sqrt (2 * π * μ) : ℂ) * exp (-((μ : ℂ) * α))) *
        ∫ t in (-1 : ℝ)..0, exp ((μ : ℂ) * α * (t : ℂ)) * mehlerKernel z t) +
      ((Real.sqrt (2 * π) : ℂ) * ∫ u in Ioi (0 : ℝ), ψ μ u))) =ᶠ[atTop]
      fun μ : ℝ ↦ carlemanEigenfun z μ /
        (carlemanAmp z * exp ((μ : ℂ) * α) / (Real.sqrt (2 * π * μ) : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hint := intervalIntegrable_mehlerIntegrand hz μ
    have hintL : IntervalIntegrable _ volume (-1) 0 := hint.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right zero_le_one)
    have hintR : IntervalIntegrable _ volume 0 1 := hint.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_left (by norm_num))
    have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
    have hchg : ((Real.sqrt (2 * π * μ) : ℂ) * exp (-((μ : ℂ) * α))) *
          (∫ t in (0 : ℝ)..1, exp ((μ : ℂ) * α * (t : ℂ)) * mehlerKernel z t) =
        (Real.sqrt (2 * π) : ℂ) * ∫ u in Ioi (0 : ℝ), ψ μ u := by
      have hsub := intervalIntegral.integral_comp_sub_div
        (fun t : ℝ ↦ exp ((μ : ℂ) * α * (t : ℂ)) * mehlerKernel z t) hμ.ne' 1 (a := 0) (b := μ)
      rw [div_self hμ.ne', sub_self, zero_div, sub_zero, Complex.real_smul] at hsub
      have h_ioc : (∫ u in Ioi (0 : ℝ), ψ μ u) = ∫ u in (0 : ℝ)..μ,
          exp (-α * (u : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - u / μ) := by
        dsimp only [ψ]; rw [intervalIntegral.integral_of_le hμ.le,
          setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
      have h_pull : (∫ u in (0 : ℝ)..μ,
            exp ((μ : ℂ) * α * ((1 - u / μ : ℝ) : ℂ)) * mehlerKernel z (1 - u / μ)) =
          exp ((μ : ℂ) * α) * ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ∫ u in (0 : ℝ)..μ,
            exp (-α * (u : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - u / μ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hexp_split : exp ((μ : ℂ) * α * ((1 - u / μ : ℝ) : ℂ)) =
            exp ((μ : ℂ) * α) * exp (-α * (u : ℂ)) := by
          rw [← exp_add]; congr 1; push_cast; field_simp [hμc]; ring
        have hrpow_cancel : ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.rpow_add hμ]; norm_num
        rw [hexp_split, show exp ((μ : ℂ) * α) * ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            (exp (-α * (u : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - u / μ)) =
          exp ((μ : ℂ) * α) * (((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) *
            exp (-α * (u : ℂ)) * mehlerKernel z (1 - u / μ) by ring, hrpow_cancel, mul_one]
      rw [show (∫ t in (0 : ℝ)..1, exp ((μ : ℂ) * α * (t : ℂ)) * mehlerKernel z t) = (μ : ℂ)⁻¹ *
          ∫ u in (0 : ℝ)..μ, exp ((μ : ℂ) * α * ((1 - u / μ : ℝ) : ℂ)) * mehlerKernel z (1 - u / μ)
          by rw [hsub, inv_mul_cancel_left₀ hμc],
        h_pull, h_ioc, show (Real.sqrt (2 * π * μ) : ℂ) =
          (Real.sqrt (2 * π) : ℂ) * ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) by
        rw [show 2 * π * μ = (2 * π) * μ by ring, Real.sqrt_mul (by positivity),
          ← Real.sqrt_eq_rpow, ofReal_mul] ]
      set I_u := ∫ u in (0 : ℝ)..μ,
        exp (-α * (u : ℂ)) * ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * mehlerKernel z (1 - u / μ)
      calc (Real.sqrt (2 * π) : ℂ) * ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((μ : ℂ) * α)) *
            ((μ : ℂ)⁻¹ * (exp ((μ : ℂ) * α) * ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * I_u))
          = (Real.sqrt (2 * π) : ℂ) * (exp (-((μ : ℂ) * α)) * exp ((μ : ℂ) * α)) *
              ((μ : ℂ)⁻¹ * (((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ))) *
              I_u := by ring
        _ = (Real.sqrt (2 * π) : ℂ) * I_u := by
            rw [show exp (-((μ : ℂ) * α)) * exp ((μ : ℂ) * α) = 1 by
                rw [← exp_add, neg_add_cancel, exp_zero],
              show (((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) * (((μ ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) = (μ : ℂ) by
                rw [← ofReal_mul, ← Real.rpow_add hμ]; norm_num,
              inv_mul_cancel₀ hμc]; ring
    rw [carlemanEigenfun_eq_inv_mul_mehlerLegendre hz μ, mehlerLegendre_def,
      ← intervalIntegral.integral_add_adjacent_intervals hintL hintR, ← hchg,
      show exp (-((μ : ℂ) * α)) = (exp ((μ : ℂ) * α))⁻¹ from exp_neg _]
    field_simp [hR_ne, ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * μ)).ne',
      exp_ne_zero ((μ : ℂ) * α)]; rfl
  refine Tendsto.congr' hcomb ?_
  have halg_one : (z⁻¹ * ((1 / π : ℝ) : ℂ) / carlemanAmp z) * (0 + (Real.sqrt (2 * π) : ℂ) *
      (((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * (sin α) ^ (-(1 : ℂ) / 2))) = 1 := by
    rw [zero_add, carlemanAmp_eq_inv_mul_sin_carlemanPhase_cpow hz,
      show carlemanPhase z = α from rfl]
    have hpi_real : (1 / π) * Real.sqrt (2 * π) * (π / 2) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul (by positivity),
        show (2 * π) * (π / 2) = π ^ 2 by ring, Real.sqrt_sq pi_pos.le]; field_simp [pi_ne_zero]
    have hpi_prod : ((1 / π : ℝ) : ℂ) * (Real.sqrt (2 * π) : ℂ) *
        (((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) = 1 := by
      rw [show (1 : ℂ) / 2 = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow (by positivity), ← ofReal_mul, ← ofReal_mul, hpi_real, ofReal_one]
    have hsin_ne : (sin α) ^ (-(1 : ℂ) / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl fun h0 ↦
      (re_sin_carlemanPhase_pos hz).ne' (by rw [show carlemanPhase z = α from rfl, h0, zero_re]))
    rw [show (z⁻¹ * ((1 / π : ℝ) : ℂ) / (z⁻¹ * (sin α) ^ (-(1 : ℂ) / 2))) *
        ((Real.sqrt (2 * π) : ℂ) * (((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * (sin α) ^ (-(1 : ℂ) / 2))) =
      (((1 / π : ℝ) : ℂ) * (Real.sqrt (2 * π) : ℂ) * (((π / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2))) *
        ((z⁻¹ * (sin α) ^ (-(1 : ℂ) / 2)) / (z⁻¹ * (sin α) ^ (-(1 : ℂ) / 2))) by ring,
      hpi_prod, one_mul, div_self (mul_ne_zero (inv_ne_zero hz_ne) hsin_ne)]
  rw [← halg_one]
  exact tendsto_const_nhds.mul
    ((tendsto_mehler_neg_tail hz).add (tendsto_const_nhds.mul (tendsto_mehler_pos_rescaled hz)))

/-! ### Non-vacuity witnesses -/

example : carlemanEigenfun (2 : ℂ) 1 = (2 : ℂ)⁻¹ * mehlerLegendre (2 : ℂ) 1 ∧
    (carlemanEigenfun (2 : ℂ) 1).im = 0 ∧
    Tendsto (fun μ : ℝ ↦ carlemanEigenfun (2 : ℂ) μ / (carlemanAmp (2 : ℂ) *
      exp ((μ : ℂ) * carlemanPhase (2 : ℂ)) / (Real.sqrt (2 * π * μ) : ℂ))) atTop (𝓝 1) := by
  have h2 : ((2 : ℝ) : ℂ) ∈ slitRightHalfPlane := ofReal_mem_slitRightHalfPlane_iff.mpr one_lt_two
  exact ⟨by simpa using carlemanEigenfun_eq_inv_mul_mehlerLegendre h2 1,
    by simpa using carlemanEigenfun_real_of_pos two_pos 1,
    by simpa using tendsto_carlemanEigenfun_div_asymp h2⟩

end Complex
