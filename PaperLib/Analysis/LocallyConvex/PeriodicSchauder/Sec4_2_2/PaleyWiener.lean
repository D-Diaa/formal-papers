/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.Fourier.PaleyWienerSampling
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Paley–Wiener Theorems (Additive Fourier–Laplace and Multiplicative Mellin Forms)

This module proves the classical Paley–Wiener characterization of entire functions of exponential
type that are square-integrable on the real axis (Rudin, *Real and Complex Analysis*, Theorem 19.3),
together with its uniqueness theorem, smooth compact-support refinement, multiplicative Mellin
change-of-variables version, and concrete positive and negative witnesses.

## Main declarations

* `PeriodicSchauder.Sec4_2_2.paleyWienerFourierIntegral`: the Fourier–Laplace integral
  `z ↦ ∫ x in Set.Ioo (-A) A, F x * Complex.exp (Complex.I * (x : ℂ) * z)`.
* `PeriodicSchauder.Sec4_2_2.paleyWiener_compactSupport_iff`: equivalence between representation
  as `paleyWienerFourierIntegral A F` for `F ∈ L²(-A, A)` and exponential-type growth
  `‖f z‖ ≤ C * exp (A * ‖z‖)` together with `L²(ℝ)` restriction.
* `PeriodicSchauder.Sec4_2_2.paleyWiener_compactSupport_im_iff`: equivalence with the sharper
  vertical-growth bound `‖f z‖ ≤ C * exp (A * |z.im|)`.
* `PeriodicSchauder.Sec4_2_2.paleyWiener_unique_ae`: almost-everywhere uniqueness of the spectral
  density `F` on `(-A, A)`.
* `PeriodicSchauder.Sec4_2_2.paleyWiener_smooth_compactSupport`: smooth (`C^∞`) compactly
  supported spectral density when `f` is rapidly decreasing on `ℝ`.
* `PeriodicSchauder.Sec4_2_2.mulHaarMeasure`: the multiplicative Haar measure `dt / t` restricted
  to a set `s ⊆ ℝ`.
* `PeriodicSchauder.Sec4_2_2.paleyWiener_mellin_iff`,
  `PeriodicSchauder.Sec4_2_2.paleyWiener_mellin_norm_iff`,
  `PeriodicSchauder.Sec4_2_2.paleyWiener_mellin_smooth`: multiplicative / Mellin counterparts under
  `t = exp x`, `s = i z`.
* `PeriodicSchauder.Sec4_2_2.paleyWiener_sinc_witness`,
  `PeriodicSchauder.Sec4_2_2.not_paleyWiener_gaussian`: concrete non-vacuity and sharpness
  witnesses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Complex
open scoped ENNReal FourierTransform Topology ContDiff SchwartzMap

namespace PeriodicSchauder.Sec4_2_2

/-! ### 1. Definitions -/

/-- The Fourier–Laplace integral `z ↦ ∫ x in Set.Ioo (-A) A, F x * exp (i x z)`. -/
@[nolint defsWithUnderscore]
def paleyWienerFourierIntegral (A : ℝ) (F : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ioo (-A) A, F x * Complex.exp (Complex.I * (x : ℂ) * z)

/-- The multiplicative Haar measure `dt / t` restricted to a set `s ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
def mulHaarMeasure (s : Set ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)

/-! ### 2. Ray Laplace Transforms and Rudin's Rotation Argument -/

section RudinProof

private def rayLaplace (f : ℂ → ℂ) (θ : ℝ) (w : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ),
    Complex.exp (Complex.I * (θ : ℂ)) * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

private lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private lemma exp_I_mul_neg_pi_div_two :
    Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
  rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) by
      push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

private lemma re_mul_exp_I (w : ℂ) (θ : ℝ) :
    (w * Complex.exp (Complex.I * (θ : ℂ))).re = w.re * Real.cos θ - w.im * Real.sin θ := by
  have h : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h, mul_add, Complex.add_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma re_neg_mul_real_mul_exp (w : ℂ) (r θ : ℝ) :
    (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re =
      -r * (w * Complex.exp (Complex.I * (θ : ℂ))).re := by
  rw [show -w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      ((-r : ℝ) : ℂ) * (w * Complex.exp (Complex.I * (θ : ℂ))) by push_cast; ring,
    Complex.re_ofReal_mul]

private lemma norm_deriv_le_of_exp_type {A C : ℝ} {f : ℂ → ℂ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) (z : ℂ) :
    ‖deriv f z‖ ≤ C * Real.exp A * Real.exp (A * ‖z‖) := by
  have hball : ∀ ζ ∈ Metric.sphere z 1, ‖f ζ‖ ≤ C * Real.exp A * Real.exp (A * ‖z‖) := by
    intro ζ hζ
    have hd : ‖ζ - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hnorm : ‖ζ‖ ≤ ‖z‖ + 1 := by
      calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
        _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by rw [hd]; ring
    calc ‖f ζ‖ ≤ C * Real.exp (A * ‖ζ‖) := hb ζ
      _ ≤ C * Real.exp (A * (‖z‖ + 1)) := by gcongr
      _ = C * Real.exp A * Real.exp (A * ‖z‖) := by rw [mul_add, mul_one, Real.exp_add]; ring
  simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (hf.differentiableOn.diffContOnCl (s := Metric.ball z 1)) hball

private lemma norm_rayIntegrand_le {A C δ : ℝ} {f : ℂ → ℂ} {w : ℂ} {θ r : ℝ}
    (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) (hr : 0 ≤ r)
    (hre : A + δ ≤ (w * Complex.exp (Complex.I * (θ : ℂ))).re) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
      C * Real.exp (-δ * r) := by
  have hnorm_z : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_exp_I_mul_real, mul_one]
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hb 0)
  rw [norm_mul, norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_exp, re_neg_mul_real_mul_exp]
  calc ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ *
          Real.exp (-r * (w * Complex.exp (Complex.I * (θ : ℂ))).re)
      ≤ C * Real.exp (A * r) * Real.exp (-r * (w * Complex.exp (Complex.I * (θ : ℂ))).re) := by
        gcongr; simpa only [hnorm_z] using hb ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    _ = C * Real.exp (r * (A - (w * Complex.exp (Complex.I * (θ : ℂ))).re)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ C * Real.exp (-δ * r) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0; nlinarith

private lemma integrableOn_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-δ * r)) (Ioi 0) volume := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := δ)
    (by norm_num) zero_lt_one hδ).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

private lemma hasDerivAt_ray_theta {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) (r θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) *
        f ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) *
        Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
        (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
          (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            (deriv f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
              w * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) *
        Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  set e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have he : HasDerivAt e (Complex.I * e θ) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    simpa [e, mul_comm] using hlin.cexp
  have hf_comp := (hf ((r : ℂ) * e θ)).hasDerivAt.comp θ (he.const_mul (r : ℂ))
  have harg : HasDerivAt (fun t : ℝ ↦ -w * (r : ℂ) * e t) (-w * (r : ℂ) * (Complex.I * e θ)) θ := by
    simpa [mul_assoc] using he.const_mul (-w * (r : ℂ))
  refine ((he.mul hf_comp).mul harg.cexp).congr_deriv ?_
  dsimp only [e, Function.comp_apply, Pi.mul_apply]; ring

private lemma hasDerivAt_ray_r {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) (θ r : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Complex.I * (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        f ((u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (-w * (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
        (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
          (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            (deriv f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
              w * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) *
        Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ) * e) (Complex.I * e) r := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I).mul_const e
  have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * e) e r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e
  have hf_comp := (hf ((r : ℂ) * e)).hasDerivAt.comp r h2
  have harg : HasDerivAt (fun u : ℝ ↦ -w * (u : ℂ) * e) (-w * e) r := by
    simpa [mul_assoc] using ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-w)).mul_const e
  refine ((h1.mul hf_comp).mul harg.cexp).congr_deriv ?_
  dsimp only [e, Function.comp_apply, Pi.mul_apply]; ring

private lemma rayLaplace_eq_of_re_ge {A C δ θ₁ θ₂ : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ) (hθ : θ₁ ≤ θ₂)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hre : ∀ θ ∈ Icc θ₁ θ₂, A + δ ≤ (w * Complex.exp (Complex.I * (θ : ℂ))).re) :
    rayLaplace f θ₁ w = rayLaplace f θ₂ w := by
  let U : Set ℝ := {θ : ℝ | A + δ / 2 < (w * Complex.exp (Complex.I * (θ : ℂ))).re}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hsub : Icc θ₁ θ₂ ⊆ U := fun θ hθm ↦ by
    change A + δ / 2 < (w * Complex.exp (Complex.I * (θ : ℂ))).re; linarith [hre θ hθm]
  have hderiv_bound := norm_deriv_le_of_exp_type hA hC hf hb
  have hhasDeriv : ∀ θ₀ ∈ U, HasDerivAt (fun θ ↦ rayLaplace f θ w) 0 θ₀ := by
    intro θ₀ hθ₀
    set δ' : ℝ := δ / 2
    have hδ' : 0 < δ' := half_pos hδ
    let F : ℝ → ℝ → ℂ := fun θ r ↦
      Complex.exp (Complex.I * (θ : ℂ)) * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    let F' : ℝ → ℝ → ℂ := fun θ r ↦
      Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
        (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
          (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
            (deriv f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
              w * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) *
        Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    let M : ℝ := C * (Real.exp A + ‖w‖)
    let bound : ℝ → ℝ := fun r ↦ C * Real.exp (-δ' * r) + M * (r * Real.exp (-δ' * r))
    have hF_cont : ∀ θ : ℝ, Continuous (F θ) := fun θ ↦ by have := hf.continuous; fun_prop
    have hF'_cont : Continuous (F' θ₀) := by
      have := hf.continuous; have := hf.deriv.continuous; fun_prop
    have hF_int : IntegrableOn (F θ₀) (Ioi 0) volume := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ') 0).const_mul C).mono'
        (hF_cont θ₀).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact norm_rayIntegrand_le hb hr.le (le_of_lt hθ₀)
    have hF'_bound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ θ ∈ U, ‖F' θ r‖ ≤ bound r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr θ hθU
      have hr0 : 0 ≤ r := hr.le
      set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_exp_I_mul_real, mul_one]
      have hexp_prod : Real.exp (A * r) *
          Real.exp (-r * (w * Complex.exp (Complex.I * (θ : ℂ))).re) ≤ Real.exp (-δ' * r) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hlt : A + δ' < (w * Complex.exp (Complex.I * (θ : ℂ))).re := hθU; nlinarith
      have hfz : ‖f z‖ ≤ C * Real.exp (A * r) := by simpa only [hz_norm] using hb z
      have hdfz : ‖deriv f z‖ ≤ C * Real.exp A * Real.exp (A * r) := by
        simpa only [hz_norm] using hderiv_bound z
      have hterm1 : ‖deriv f z - w * f z‖ ≤ M * Real.exp (A * r) := by
        calc ‖deriv f z - w * f z‖ ≤ ‖deriv f z‖ + ‖w‖ * ‖f z‖ := by
              simpa only [norm_mul] using norm_sub_le (deriv f z) (w * f z)
          _ ≤ C * Real.exp A * Real.exp (A * r) + ‖w‖ * (C * Real.exp (A * r)) := by gcongr
          _ = M * Real.exp (A * r) := by dsimp only [M]; ring
      have hmid : ‖f z + z * (deriv f z - w * f z)‖ ≤ (C + M * r) * Real.exp (A * r) := by
        calc ‖f z + z * (deriv f z - w * f z)‖ ≤ ‖f z‖ + ‖z‖ * ‖deriv f z - w * f z‖ := by
              simpa only [norm_mul] using norm_add_le (f z) (z * (deriv f z - w * f z))
          _ ≤ C * Real.exp (A * r) + r * (M * Real.exp (A * r)) := by rw [hz_norm]; gcongr
          _ = (C + M * r) * Real.exp (A * r) := by ring
      have hCM : 0 ≤ C + M * r := by have : 0 ≤ M := by dsimp only [M]; positivity
                                     positivity
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_exp_I_mul_real, one_mul, one_mul,
        Complex.norm_exp, re_neg_mul_real_mul_exp]
      calc ‖f z + z * (deriv f z - w * f z)‖ *
              Real.exp (-r * (w * Complex.exp (Complex.I * (θ : ℂ))).re)
          ≤ (C + M * r) * Real.exp (A * r) *
              Real.exp (-r * (w * Complex.exp (Complex.I * (θ : ℂ))).re) :=
            mul_le_mul_of_nonneg_right hmid (Real.exp_pos _).le
        _ = (C + M * r) * (Real.exp (A * r) *
              Real.exp (-r * (w * Complex.exp (Complex.I * (θ : ℂ))).re)) := by ring
        _ ≤ (C + M * r) * Real.exp (-δ' * r) := by gcongr
        _ = C * Real.exp (-δ' * r) + M * (r * Real.exp (-δ' * r)) := by ring
    have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU_open.mem_nhds hθ₀)
      (Eventually.of_forall fun θ ↦ (hF_cont θ).aestronglyMeasurable) hF_int
      hF'_cont.aestronglyMeasurable hF'_bound
      (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ') 0).const_mul C).add
        ((integrableOn_mul_exp_neg hδ').const_mul M))
      (Eventually.of_forall fun r θ _ ↦ hasDerivAt_ray_theta hf w r θ)
    let G : ℝ → ℂ := fun r ↦ Complex.I * (r : ℂ) * F θ₀ r
    have hG_tendsto : Tendsto G atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ' hδ').const_mul C |>.trans (by simp))
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with r hr
      have hnormG : ‖G r‖ = r * ‖F θ₀ r‖ := by
        dsimp only [G]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr]
      rw [hnormG, Real.rpow_one]
      calc r * ‖F θ₀ r‖ ≤ r * (C * Real.exp (-δ' * r)) := by
            gcongr; exact norm_rayIntegrand_le hb hr (le_of_lt hθ₀)
        _ = C * (r * Real.exp (-δ' * r)) := by ring
    have hftc : ∫ r in Ioi (0 : ℝ), F' θ₀ r = 0 := by
      have hG_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt G (F' θ₀ r) r := fun r _ ↦ by
        have h := hasDerivAt_ray_r hf w θ₀ r
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
        dsimp only [G, F]; ring
      have h := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hstep.1 hG_tendsto
      have hG0 : G 0 = 0 := by simp [G]
      rw [hG0, sub_zero] at h; exact h
    simpa only [rayLaplace, F, hftc] using hstep.2
  rcases eq_or_lt_of_le hθ with rfl | hlt
  · rfl
  · exact (constant_of_derivWithin_zero
      (fun θ hθm ↦ (hhasDeriv θ (hsub hθm)).differentiableAt.differentiableWithinAt)
      (fun θ hθm ↦ (hhasDeriv θ (hsub (Ico_subset_Icc_self hθm))).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hlt) θ (Ico_subset_Icc_self hθm)))
      θ₂ (right_mem_Icc.mpr hθ)).symm

private lemma differentiableOn_rayLaplace_halfPlane {A C : ℝ} {f : ℂ → ℂ} (θ : ℝ)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) :
    DifferentiableOn ℂ (rayLaplace f θ)
      {w : ℂ | A < (w * Complex.exp (Complex.I * (θ : ℂ))).re} := by
  intro w₀ hw₀
  set δ : ℝ := ((w₀ * Complex.exp (Complex.I * (θ : ℂ))).re - A) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hw₀)
  let F : ℂ → ℝ → ℂ := fun w r ↦
    Complex.exp (Complex.I * (θ : ℂ)) * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w r ↦
    Complex.exp (Complex.I * (θ : ℂ)) * f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      (Complex.exp (-w * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
  have hball_re : ∀ w ∈ Metric.ball w₀ δ, A + δ ≤ (w * Complex.exp (Complex.I * (θ : ℂ))).re := by
    intro w hw
    have hdiff_re : |((w - w₀) * Complex.exp (Complex.I * (θ : ℂ))).re| ≤ δ := by
      calc |((w - w₀) * Complex.exp (Complex.I * (θ : ℂ))).re|
          ≤ ‖(w - w₀) * Complex.exp (Complex.I * (θ : ℂ))‖ := Complex.abs_re_le_norm _
        _ = ‖w - w₀‖ := by rw [norm_mul, norm_exp_I_mul_real, mul_one]
        _ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le
    rw [sub_mul, Complex.sub_re] at hdiff_re
    have hge := (abs_le.mp hdiff_re).1; dsimp only [δ] at hge ⊢; linarith
  have hF_cont : ∀ w : ℂ, Continuous (F w) := fun w ↦ by have := hf.continuous; fun_prop
  have hF_int : IntegrableOn (F w₀) (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul C).mono'
      (hF_cont w₀).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_rayIntegrand_le hb hr.le (hball_re w₀ (Metric.mem_ball_self hδ))
  have hF'_bound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ δ,
      ‖F' w r‖ ≤ C * (r * Real.exp (-δ * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
    have hr0 : 0 ≤ r := hr.le
    have hnormF' : ‖F' w r‖ = r * ‖F w r‖ := by
      dsimp only [F, F']
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0,
        norm_exp_I_mul_real, one_mul, mul_one]; ring
    rw [hnormF']
    calc r * ‖F w r‖ ≤ r * (C * Real.exp (-δ * r)) :=
          mul_le_mul_of_nonneg_left (norm_rayIntegrand_le hb hr0 (hball_re w hw)) hr0
      _ = C * (r * Real.exp (-δ * r)) := by ring
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ δ,
      HasDerivAt (F · r) (F' w r) w := by
    refine Eventually.of_forall fun r w _ ↦ ?_
    have harg : HasDerivAt (fun z : ℂ ↦ -z * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) w := by
      simpa [mul_assoc] using
        ((hasDerivAt_id w).neg.mul_const (r : ℂ)).mul_const (Complex.exp (Complex.I * (θ : ℂ)))
    exact (harg.cexp).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
    (Eventually.of_forall fun w ↦ (hF_cont w).aestronglyMeasurable) hF_int
    (by have := hf.continuous; fun_prop : Continuous (F' w₀)).aestronglyMeasurable hF'_bound
    ((integrableOn_mul_exp_neg hδ).const_mul C) hdiff).2.differentiableAt.differentiableWithinAt

private lemma differentiableOn_rayLaplace_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) :
    DifferentiableOn ℂ (rayLaplace f 0) {w : ℂ | 0 < w.re} := by
  intro w₀ hw₀
  set δ : ℝ := w₀.re / 2
  have hδ : 0 < δ := half_pos hw₀
  rw [show rayLaplace f 0 = fun w ↦ ∫ r in Ioi (0 : ℝ), f (r : ℂ) * Complex.exp (-w * r) by
    ext w; simp [rayLaplace]]
  let F : ℂ → ℝ → ℂ := fun w r ↦ f (r : ℂ) * Complex.exp (-w * (r : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w r ↦ f (r : ℂ) * (Complex.exp (-w * (r : ℂ)) * -(r : ℂ))
  have hre_ge : ∀ w ∈ Metric.ball w₀ δ, δ ≤ w.re := by
    intro w hw
    have h1 : |w.re - w₀.re| ≤ δ := by
      calc |w.re - w₀.re| = |(w - w₀).re| := by rw [Complex.sub_re]
        _ ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
        _ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le
    have hge := (abs_le.mp h1).1; dsimp only [δ] at hge ⊢; linarith
  have hexp_memLp : MemLp (fun r : ℝ ↦ Real.exp (-δ * r)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous _).aestronglyMeasurable).mpr ?_
    refine (integrableOn_exp_mul_Ioi (by linarith : -(2 * δ) < 0) 0).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hr_exp_memLp : MemLp (fun r : ℝ ↦ r * Real.exp (-δ * r)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous _).aestronglyMeasurable).mpr ?_
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 2 * δ)
      (by norm_num) zero_lt_one (by positivity)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg hr.le (Real.exp_pos _).le), mul_pow, ← Real.exp_nat_mul,
      Real.rpow_two, Real.rpow_one]
    congr 2; push_cast; ring
  have hF_cont : ∀ w : ℂ, Continuous (F w) := fun w ↦ by have := hf.continuous; fun_prop
  have hF_int : IntegrableOn (F w₀) (Ioi 0) volume := by
    refine ((hL2.norm.restrict (Ioi 0)).integrable_mul hexp_memLp).mono'
      (hF_cont w₀).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    dsimp only [F, Pi.mul_apply]
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hre_ge w₀ (Metric.mem_ball_self hδ), hr.le]))
      (norm_nonneg _)
  have hF'_bound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ δ,
      ‖F' w r‖ ≤ ‖f (r : ℂ)‖ * (r * Real.exp (-δ * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
    have hr0 : 0 ≤ r := hr.le
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hre_ge w hw])) hr0)
      (norm_nonneg _)
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball w₀ δ,
      HasDerivAt (F · r) (F' w r) w :=
    Eventually.of_forall fun r w _ ↦
      ((show HasDerivAt (fun z : ℂ ↦ -z * (r : ℂ)) (-(r : ℂ)) w by
        simpa using (hasDerivAt_id w).neg.mul_const (r : ℂ)).cexp).const_mul (f (r : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
    (Eventually.of_forall fun w ↦ (hF_cont w).aestronglyMeasurable) hF_int
    (by have := hf.continuous; fun_prop : Continuous (F' w₀)).aestronglyMeasurable hF'_bound
    ((hL2.norm.restrict (Ioi 0)).integrable_mul hr_exp_memLp)
    hdiff).2.differentiableAt.differentiableWithinAt

private lemma rayLaplace_pi_eq (f : ℂ → ℂ) (w : ℂ) :
    rayLaplace f Real.pi w = -rayLaplace (fun z ↦ f (-z)) 0 (-w) := by
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp only [rayLaplace, hexp_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, mul_one, neg_one_mul, mul_neg_one, neg_neg]
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf

private lemma differentiableOn_rayLaplace_pi {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) :
    DifferentiableOn ℂ (rayLaplace f Real.pi) {w : ℂ | w.re < 0} := by
  rw [show rayLaplace f Real.pi = fun w ↦ -rayLaplace (fun z ↦ f (-z)) 0 (-w) from
    funext (rayLaplace_pi_eq f)]
  have hL2_neg : MemLp (fun t : ℝ ↦ f (-(t : ℂ))) 2 volume := by
    rw [show (fun t : ℝ ↦ f (-(t : ℂ))) = (fun t : ℝ ↦ f (t : ℂ)) ∘ (fun t : ℝ ↦ -t) by
      ext t; simp]
    exact hL2.comp_measurePreserving (Measure.measurePreserving_neg _)
  have hmaps : MapsTo (fun w : ℂ ↦ -w) {w : ℂ | w.re < 0} {w : ℂ | 0 < w.re} := by
    intro w hw; change w.re < 0 at hw; change 0 < (-w).re; rw [Complex.neg_re]; linarith
  exact ((differentiableOn_rayLaplace_zero (hf.comp differentiable_neg) hL2_neg).comp
    differentiable_neg.differentiableOn hmaps).neg

private lemma one_le_add_of_sq_sum_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 + b ^ 2 = 1) : 1 ≤ a + b := by
  nlinarith [sq_nonneg (a + b - 1), mul_nonneg ha hb]

private lemma eqOn_quadrant {f : ℂ → ℂ} {θ₁ θ₂ : ℝ} {S V : Set ℂ} {z₀ : ℂ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hV_open : IsOpen V)
    (hz₀_S : z₀ ∈ S) (hz₀_V : z₀ ∈ V)
    (h1 : DifferentiableOn ℂ (rayLaplace f θ₁) S)
    (h2 : DifferentiableOn ℂ (rayLaplace f θ₂) S)
    (hV : ∀ z ∈ V, rayLaplace f θ₁ z = rayLaplace f θ₂ z) :
    EqOn (rayLaplace f θ₁) (rayLaplace f θ₂) S :=
  (h1.analyticOnNhd hS_open).eqOn_of_preconnected_of_eventuallyEq
    (h2.analyticOnNhd hS_open) hS_conv.isPreconnected hz₀_S
    (Filter.eventually_of_mem (hV_open.mem_nhds hz₀_V) hV)

private lemma rayLaplace_quadrant_lower {A C : ℝ} {f : ℂ → ℂ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) :
    (∀ w : ℂ, 0 < w.re → w.im < -A → rayLaplace f 0 w = rayLaplace f (Real.pi / 2) w) ∧
    (∀ w : ℂ, w.re < 0 → w.im < -A → rayLaplace f Real.pi w = rayLaplace f (Real.pi / 2) w) := by
  have hhalf : DifferentiableOn ℂ (rayLaplace f (Real.pi / 2)) {z : ℂ | z.im < -A} :=
    (differentiableOn_rayLaplace_halfPlane (Real.pi / 2) hf hb).mono fun z (hz : z.im < -A) ↦ by
      change A < (z * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re
      rw [exp_I_mul_pi_div_two, Complex.mul_I_re]; linarith
  refine ⟨fun w hre him ↦ ?_, fun w hre him ↦ ?_⟩
  · let z₀ : ℂ := ((A + 2 : ℝ) : ℂ) + (-(A + 2) : ℝ) * Complex.I
    refine eqOn_quadrant (S := {z : ℂ | 0 < z.re ∧ z.im < -A})
      (V := {z : ℂ | A + 1 < z.re ∧ z.im < -(A + 1)}) (z₀ := z₀)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt (-A)))
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ⟨by simp [z₀]; linarith, by simp [z₀]⟩ ⟨by simp [z₀], by simp [z₀]⟩
      ((differentiableOn_rayLaplace_zero hf hL2).mono fun _ hz ↦ hz.1)
      (hhalf.mono fun _ hz ↦ hz.2)
      (fun z hz ↦ rayLaplace_eq_of_re_ge hA hC zero_lt_one (by positivity) hf hb fun θ hθ ↦ by
        have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hsin := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
        have hcs := one_le_add_of_sq_sum_one hcos hsin (Real.cos_sq_add_sin_sq θ)
        rw [re_mul_exp_I]; nlinarith [hz.1, hz.2]) ⟨hre, him⟩
  · let z₀ : ℂ := (-(A + 2) : ℝ) + (-(A + 2) : ℝ) * Complex.I
    refine eqOn_quadrant (S := {z : ℂ | z.re < 0 ∧ z.im < -A})
      (V := {z : ℂ | z.re < -(A + 1) ∧ z.im < -(A + 1)}) (z₀ := z₀)
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt (-A)))
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ⟨by simp [z₀]; linarith, by simp [z₀]⟩ ⟨by simp [z₀], by simp [z₀]⟩
      ((differentiableOn_rayLaplace_pi hf hL2).mono fun _ hz ↦ hz.1)
      (hhalf.mono fun _ hz ↦ hz.2)
      (fun z hz ↦ (rayLaplace_eq_of_re_ge hA hC zero_lt_one (by linarith [Real.pi_pos])
        hf hb fun θ hθ ↦ by
          have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
          have hsin := Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
          have hcs := one_le_add_of_sq_sum_one (neg_nonneg.mpr hcos) hsin (by simp)
          rw [re_mul_exp_I]; nlinarith [hz.1, hz.2]).symm) ⟨hre, him⟩

private lemma rayLaplace_quadrant_upper {A C : ℝ} {f : ℂ → ℂ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) :
    (∀ w : ℂ, 0 < w.re → A < w.im → rayLaplace f 0 w = rayLaplace f (-(Real.pi / 2)) w) ∧
    (∀ w : ℂ, w.re < 0 → A < w.im → rayLaplace f Real.pi w = rayLaplace f (-(Real.pi / 2)) w) := by
  have hhalf : DifferentiableOn ℂ (rayLaplace f (-(Real.pi / 2))) {z : ℂ | A < z.im} :=
    (differentiableOn_rayLaplace_halfPlane (-(Real.pi / 2)) hf hb).mono fun z (hz : A < z.im) ↦ by
      change A < (z * Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))).re
      rw [exp_I_mul_neg_pi_div_two, mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg]
      exact hz
  refine ⟨fun w hre him ↦ ?_, fun w hre him ↦ ?_⟩
  · let z₀ : ℂ := ((A + 2 : ℝ) : ℂ) + ((A + 2 : ℝ) : ℂ) * Complex.I
    refine eqOn_quadrant (S := {z : ℂ | 0 < z.re ∧ A < z.im})
      (V := {z : ℂ | A + 1 < z.re ∧ A + 1 < z.im}) (z₀ := z₀)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt A))
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      ⟨by simp [z₀]; linarith, by simp [z₀]⟩ ⟨by simp [z₀], by simp [z₀]⟩
      ((differentiableOn_rayLaplace_zero hf hL2).mono fun _ hz ↦ hz.1)
      (hhalf.mono fun _ hz ↦ hz.2)
      (fun z hz ↦ (rayLaplace_eq_of_re_ge hA hC zero_lt_one (by linarith [Real.pi_pos])
        hf hb fun θ hθ ↦ by
          have hcos := Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
          have hsin : Real.sin θ ≤ 0 := by
            have hneg : 0 ≤ Real.sin (-θ) :=
              Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
            rw [Real.sin_neg] at hneg; linarith
          have hcs := one_le_add_of_sq_sum_one hcos (neg_nonneg.mpr hsin) (by simp)
          rw [re_mul_exp_I]; nlinarith [hz.1, hz.2]).symm) ⟨hre, him⟩
  · have hpi_neg : rayLaplace f Real.pi = rayLaplace f (-Real.pi) := by
      ext z
      have h1 : Complex.exp (Complex.I * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
        rw [show Complex.I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * Complex.I) by push_cast; ring,
          mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, Complex.exp_neg,
          Complex.exp_pi_mul_I, inv_neg, inv_one]
      simp only [rayLaplace, h1]
    rw [hpi_neg]
    let z₀ : ℂ := (-(A + 2) : ℝ) + ((A + 2 : ℝ) : ℂ) * Complex.I
    refine eqOn_quadrant (S := {z : ℂ | z.re < 0 ∧ A < z.im})
      (V := {z : ℂ | z.re < -(A + 1) ∧ A + 1 < z.im}) (z₀ := z₀)
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt A))
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      ⟨by simp [z₀]; linarith, by simp [z₀]⟩ ⟨by simp [z₀], by simp [z₀]⟩
      (by rw [← hpi_neg]; exact (differentiableOn_rayLaplace_pi hf hL2).mono fun _ hz ↦ hz.1)
      (hhalf.mono fun _ hz ↦ hz.2)
      (fun z hz ↦ rayLaplace_eq_of_re_ge hA hC zero_lt_one (by linarith [Real.pi_pos])
        hf hb fun θ hθ ↦ by
          have hcos : Real.cos θ ≤ 0 := by
            have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by linarith [hθ.2])
              (by linarith [hθ.1, Real.pi_pos])
            rwa [Real.cos_neg] at this
          have hsin : Real.sin θ ≤ 0 := by
            have hneg : 0 ≤ Real.sin (-θ) :=
              Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
            rw [Real.sin_neg] at hneg; linarith
          have hcs := one_le_add_of_sq_sum_one (neg_nonneg.mpr hcos) (neg_nonneg.mpr hsin) (by simp)
          rw [re_mul_exp_I]; nlinarith [hz.1, hz.2]) ⟨hre, him⟩

private lemma memLp_exp_neg_abs {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x : ℝ ↦ Real.exp (-ε * |x|)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (by fun_prop : Continuous _).aestronglyMeasurable).mpr ?_
  have hunion : IntegrableOn (fun x : ℝ ↦ ‖Real.exp (-ε * |x|)‖ ^ 2) (Iic 0 ∪ Ioi 0) volume := by
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_mul_Iic (by positivity : 0 < 2 * ε) 0).congr_fun
        (fun x hx ↦ ?_) measurableSet_Iic
      dsimp only
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, abs_of_nonpos hx]
      congr 1; push_cast; ring
    · refine (integrableOn_exp_mul_Ioi (by linarith : -(2 * ε) < 0) 0).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, abs_of_pos hx]
      congr 1; push_cast; ring
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

private lemma rayLaplace_zero_sub_pi_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    rayLaplace f 0 ((ε : ℂ) + (y : ℂ) * Complex.I) -
      rayLaplace f Real.pi (-(ε : ℂ) + (y : ℂ) * Complex.I) =
      ∫ x : ℝ, (f (x : ℂ) * Complex.exp (-(ε * |x| : ℝ))) *
        Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) := by
  have hint_full : Integrable (fun x : ℝ ↦ (f (x : ℂ) * Complex.exp (-(ε * |x| : ℝ))) *
      Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) volume := by
    refine (hL2.norm.integrable_mul (memLp_exp_neg_abs hε)).mono'
      (by have := hf.continuous; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have h1 : (-(ε * |x| : ℝ) : ℂ).re = -ε * |x| := by
      rw [← Complex.ofReal_neg, Complex.ofReal_re]; ring
    have h2 : (-Complex.I * (y : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
    rw [h1, h2, Real.exp_zero, mul_one]
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_full
  rw [compl_Ioi] at hsplit; rw [← hsplit]
  have hpos_eq : ∫ x in Ioi (0 : ℝ), (f (x : ℂ) * Complex.exp (-(ε * |x| : ℝ))) *
      Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) =
      rayLaplace f 0 ((ε : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [rayLaplace, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hneg_eq : ∫ x in Iic (0 : ℝ), (f (x : ℂ) * Complex.exp (-(ε * |x| : ℝ))) *
      Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) =
      -rayLaplace f Real.pi (-(ε : ℂ) + (y : ℂ) * Complex.I) := by
    rw [rayLaplace_pi_eq, neg_neg]
    simp only [rayLaplace, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
    have hsub := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ ↦ (f (x : ℂ) * Complex.exp (-(ε * |x| : ℝ))) *
        Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)))
    rw [neg_zero] at hsub; rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_neg, abs_of_pos hx, mul_assoc, ← Complex.exp_add]
    congr 1; · simp
    · congr 1; push_cast; ring
  rw [hpos_eq, hneg_eq, sub_eq_add_neg]

private lemma tendsto_rayLaplace_diff_zero {A C : ℝ} {f : ℂ → ℂ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) {y : ℝ} (hy : A < |y|) :
    Tendsto (fun n : ℕ ↦
      rayLaplace f 0 (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
      rayLaplace f Real.pi (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  have hε_zero : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hplus : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      atTop (𝓝 ((y : ℂ) * Complex.I)) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hε_zero).add tendsto_const_nhds
  have hminus : Tendsto (fun n : ℕ ↦ -((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      atTop (𝓝 ((y : ℂ) * Complex.I)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0 |>.comp hε_zero).neg).add tendsto_const_nhds
  have hre_p : ∀ n : ℕ, 0 < (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := fun n ↦ by
    have hε : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    exact hε
  have hre_m : ∀ n : ℕ, (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re < 0 := fun n ↦ by
    have hε : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
    exact neg_lt_zero.mpr hε
  have hy_ne : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
  rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
  · have hyA : y < -A := by rw [abs_of_neg hy_neg] at hy; linarith
    have hcont : ContinuousAt (rayLaplace f (Real.pi / 2)) ((y : ℂ) * Complex.I) := by
      have hopen : IsOpen
          {w : ℂ | A < (w * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re} :=
        isOpen_lt continuous_const (by fun_prop)
      have hmem : A < ((y : ℂ) * Complex.I *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re := by
        rw [exp_I_mul_pi_div_two, mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.neg_re,
          Complex.ofReal_re]; linarith
      exact ((differentiableOn_rayLaplace_halfPlane (Real.pi / 2) hf hb).differentiableAt
        (hopen.mem_nhds hmem)).continuousAt
    obtain ⟨h0, hpi⟩ := rayLaplace_quadrant_lower hA hC hf hb hL2
    have hsub : Tendsto (fun n : ℕ ↦
        rayLaplace f (Real.pi / 2) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
        rayLaplace f (Real.pi / 2) (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using
        (hcont.tendsto.comp hplus).sub (hcont.tendsto.comp hminus)
    refine hsub.congr fun n ↦ ?_
    rw [h0 _ (hre_p n) (by simp [hyA]), hpi _ (hre_m n) (by simp [hyA])]
  · have hyA : A < y := by rw [abs_of_pos hy_pos] at hy; exact hy
    have hcont : ContinuousAt (rayLaplace f (-(Real.pi / 2))) ((y : ℂ) * Complex.I) := by
      have hopen : IsOpen
          {w : ℂ | A < (w * Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))).re} :=
        isOpen_lt continuous_const (by fun_prop)
      have hmem : A < ((y : ℂ) * Complex.I *
          Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))).re := by
        rw [exp_I_mul_neg_pi_div_two, mul_neg, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg,
          Complex.ofReal_re]; exact hyA
      exact ((differentiableOn_rayLaplace_halfPlane (-(Real.pi / 2)) hf hb).differentiableAt
        (hopen.mem_nhds hmem)).continuousAt
    obtain ⟨h0, hpi⟩ := rayLaplace_quadrant_upper hA hC hf hb hL2
    have hsub : Tendsto (fun n : ℕ ↦
        rayLaplace f (-(Real.pi / 2)) (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
        rayLaplace f (-(Real.pi / 2)) (-((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using
        (hcont.tendsto.comp hplus).sub (hcont.tendsto.comp hminus)
    refine hsub.congr fun n ↦ ?_
    rw [h0 _ (hre_p n) (by simp [hyA]), hpi _ (hre_m n) (by simp [hyA])]

private lemma isPaleyWiener_of_exp_type {A C : ℝ} {f : ℂ → ℂ}
    (hA : 0 < A) (hC : 0 < C) (hf : Differentiable ℂ f)
    (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) :
    MeasureTheory.IsPaleyWiener (A / (2 * Real.pi)) (fun t : ℝ ↦ f (t : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ f (t : ℂ)
  let g_n : ℕ → ℝ → ℂ := fun n x ↦ g x * Complex.exp (-((1 / ((n : ℝ) + 1)) * |x| : ℝ))
  have hg_cont : Continuous g := hf.continuous.comp Complex.continuous_ofReal
  have hgn_cont : ∀ n : ℕ, Continuous (g_n n) := fun n ↦ by fun_prop
  have hgn_le : ∀ n x, ‖g_n n x‖ ≤ ‖g x‖ := fun n x ↦ by
    dsimp only [g_n]
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re]
    have h1 : Real.exp (-((1 / ((n : ℝ) + 1)) * |x|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc ‖g x‖ * Real.exp (-((1 / ((n : ℝ) + 1)) * |x|)) ≤ ‖g x‖ * 1 := by gcongr
      _ = ‖g x‖ := mul_one _
  have hgn_L2 : ∀ n : ℕ, MemLp (g_n n) 2 volume := fun n ↦
    hL2.mono (hgn_cont n).aestronglyMeasurable (Eventually.of_forall (hgn_le n))
  have hgn_L1 : ∀ n : ℕ, Integrable (g_n n) volume := fun n ↦ by
    refine (hL2.norm.integrable_mul (memLp_exp_neg_abs (by positivity :
      0 < (1 / ((n : ℝ) + 1) : ℝ)))).mono' (hgn_cont n).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g_n, g, Pi.mul_apply]
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re]
    exact le_of_eq (by ring_nf)
  have hgn_tendsto_L2 : Tendsto (fun n : ℕ ↦ (hgn_L2 n).toLp (g_n n)) atTop (𝓝 (hL2.toLp g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun n : ℕ ↦ ‖(hgn_L2 n).toLp (g_n n) - hL2.toLp g‖ ^ 2)
        atTop (𝓝 0) := by
      have hsq_eq : ∀ n : ℕ, ‖(hgn_L2 n).toLp (g_n n) - hL2.toLp g‖ ^ 2 =
          ∫ x : ℝ, ‖g_n n x - g x‖ ^ 2 := fun n ↦ by
        have hre : ‖(hgn_L2 n).toLp (g_n n) - hL2.toLp g‖ ^ 2 =
            RCLike.re (inner ℂ ((hgn_L2 n).toLp (g_n n) - hL2.toLp g)
              ((hgn_L2 n).toLp (g_n n) - hL2.toLp g)) :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hgn_L2 n).toLp (g_n n)) (hL2.toLp g),
          (hgn_L2 n).coeFn_toLp, hL2.coeFn_toLp] with x hs h1 h2
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), hs, Pi.sub_apply, h1, h2]
      simp_rw [hsq_eq]
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 4 * ‖g x‖ ^ 2)
        (fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦ ‖g_n n x - g x‖ ^ 2).aestronglyMeasurable)
        (hL2.norm.integrable_sq.const_mul 4) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖g_n n x - g x‖ ≤ 2 * ‖g x‖ :=
          (norm_sub_le _ _).trans (by linarith [hgn_le n x])
        nlinarith [norm_nonneg (g_n n x - g x), norm_nonneg (g x)]
      · have harg : Tendsto (fun n : ℕ ↦ -((1 / ((n : ℝ) + 1)) * |x| : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const |x|).neg
        have hexp_t : Tendsto (fun n : ℕ ↦ Complex.exp (-((1 / ((n : ℝ) + 1)) * |x| : ℝ)))
            atTop (𝓝 1) := by
          have h0 := (Complex.continuous_exp.tendsto 0).comp
            ((Complex.continuous_ofReal.tendsto 0).comp harg)
          rw [Complex.exp_zero] at h0
          exact h0.congr fun n ↦ by simp [Function.comp_apply, Complex.ofReal_neg]
        have hsub_t := (((hexp_t.const_mul (g x)).sub (tendsto_const_nhds (x := g x))).norm).pow 2
        simpa only [g_n, mul_one, sub_self, norm_zero, zero_pow two_ne_zero] using hsub_t
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by simp [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hF_tendsto : Tendsto (fun n : ℕ ↦ Lp.fourierTransformₗᵢ ℝ ℂ ((hgn_L2 n).toLp (g_n n)))
      atTop (𝓝 (Lp.fourierTransformₗᵢ ℝ ℂ (hL2.toLp g))) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp hgn_tendsto_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF_tendsto).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ ξ ∂volume, ∀ n : ℕ,
      (Lp.fourierTransformₗᵢ ℝ ℂ ((hgn_L2 n).toLp (g_n n)) : ℝ → ℂ) ξ = 𝓕 (g_n n) ξ :=
    ae_all_iff.mpr fun n ↦ (hgn_L1 n).coeFn_fourier_toLp (hgn_L2 n)
  rw [MeasureTheory.isPaleyWiener_iff_lp hL2, Lp.isPaleyWiener_iff]
  filter_upwards [hns_ae, hcoe_all] with ξ hξ_lim hξ_coe hgt
  have hy_gt : A < |2 * Real.pi * ξ| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hgt
  have hpt : Tendsto (fun n : ℕ ↦ 𝓕 (g_n n) ξ) atTop (𝓝 0) := by
    refine (tendsto_rayLaplace_diff_zero hA.le hC.le hf hb hL2 hy_gt).congr fun n ↦ ?_
    rw [rayLaplace_zero_sub_pi_eq hf hL2 (by positivity) (2 * Real.pi * ξ), Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [g_n, g, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (Complex.exp _)]; congr 2; push_cast; ring
  exact tendsto_nhds_unique (hξ_lim.congr fun k ↦ hξ_coe (ns k)) (hpt.comp hns_mono.tendsto_atTop)

end RudinProof

/-! ### 3. Additive Paley–Wiener Theorems -/

section Additive

private lemma memLp_comp_mul_left_real {f : ℝ → ℂ} {c : ℝ} (hc : c ≠ 0)
    (hf : MemLp f 2 volume) : MemLp (fun x : ℝ ↦ f (c * x)) 2 volume := by
  have he := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure ℝ)) f (inv_ne_zero hc) 2
  simp only [inv_inv, smul_eq_mul] at he
  rw [MemLp, he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top

private lemma paleyWienerFourierIntegral_eq_rescaled (A : ℝ) (F : ℝ → ℂ) (z : ℂ) :
    paleyWienerFourierIntegral A F z =
      ∫ ξ : ℝ, ((2 * Real.pi : ℂ) * Set.indicator (Ioo (-A) A) F (2 * Real.pi * ξ)) *
        Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
  let G : ℝ → ℂ := Set.indicator (Ioo (-A) A) F
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi
  have h1 : paleyWienerFourierIntegral A F z =
      ∫ x : ℝ, G x * Complex.exp (Complex.I * (x : ℂ) * z) := by
    rw [paleyWienerFourierIntegral, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (-A) A <;> simp [G, hx]
  have hcov := Measure.integral_comp_mul_left (g := fun x : ℝ ↦
    G x * Complex.exp (Complex.I * (x : ℂ) * z)) (2 * Real.pi)
  have hmul : (2 * Real.pi : ℂ) *
      (∫ ξ : ℝ, G (2 * Real.pi * ξ) *
        Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * z)) =
      ∫ x : ℝ, G x * Complex.exp (Complex.I * (x : ℂ) * z) := by
    rw [hcov, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
      Complex.real_smul, ← mul_assoc]
    push_cast; rw [mul_inv_cancel₀ h2piC, one_mul]
  rw [h1, ← hmul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [G]
  have hexp : Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * z =
      2 * (Real.pi : ℂ) * Complex.I * z * (ξ : ℂ) := by push_cast; ring
  rw [hexp]; ring

private lemma forward_of_memLp {A : ℝ} {F : ℝ → ℂ} (hA : 0 < A)
    (hF : MemLp F 2 (volume.restrict (Ioo (-A) A))) :
    Differentiable ℂ (paleyWienerFourierIntegral A F) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
        ‖paleyWienerFourierIntegral A F z‖ ≤ C * Real.exp (A * |z.im|)) ∧
      MemLp (fun t : ℝ ↦ paleyWienerFourierIntegral A F (t : ℂ)) 2 volume := by
  let G : ℝ → ℂ := Set.indicator (Ioo (-A) A) F
  let H : ℝ → ℂ := fun ξ ↦ (2 * Real.pi : ℂ) * G (2 * Real.pi * ξ)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hH_L2 : MemLp H 2 volume :=
    (memLp_comp_mul_left_real h2pi
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hF)).const_mul _
  set B : ℝ := A / (2 * Real.pi)
  have hB : 0 < B := by positivity
  have hH_supp : ∀ ξ : ℝ, B < |ξ| → H ξ = 0 := fun ξ hξ ↦ by
    have hnot : 2 * Real.pi * ξ ∉ Ioo (-A) A := fun hm ↦ by
      have habs : |2 * Real.pi * ξ| < A := abs_lt.mpr hm
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
      linarith [(lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr habs]
    simp [H, G, Set.indicator_of_notMem hnot]
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hH_L2.toLp H)
  have hFf₀ : (Lp.fourierTransformₗᵢ ℝ ℂ f₀ : ℝ → ℂ) =ᵐ[volume] H := by
    rw [show Lp.fourierTransformₗᵢ ℝ ℂ f₀ = hH_L2.toLp H from
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _]
    exact hH_L2.coeFn_toLp
  have hf₀_PW : Lp.IsPaleyWiener B f₀ := by
    rw [Lp.isPaleyWiener_iff]
    filter_upwards [hFf₀] with ξ hξ hgt; rw [hξ, hH_supp ξ hgt]
  have heq_ext : ∀ z : ℂ, paleyWienerFourierIntegral A F z = Lp.paleyWienerExt B f₀ z := fun z ↦ by
    rw [paleyWienerFourierIntegral_eq_rescaled, Lp.paleyWienerExt_apply]
    have h3 : ∫ ξ : ℝ, H ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) =
        ∫ ξ in Icc (-B) B, H ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ Icc (-B) B
      · simp [Set.indicator_of_mem hξ]
      · simp only [Set.indicator_of_notMem hξ]
        rw [hH_supp ξ (lt_of_not_ge (abs_le.not.mpr hξ)), zero_mul]
    rw [show (∫ ξ : ℝ, ((2 * Real.pi : ℂ) * G (2 * Real.pi * ξ)) *
        Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) =
        ∫ ξ in Icc (-B) B, H ξ * Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ)) from h3]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hFf₀] with ξ hξ _; rw [hξ]
  refine ⟨by rw [show paleyWienerFourierIntegral A F = Lp.paleyWienerExt B f₀ from funext heq_ext]
             exact Lp.differentiable_paleyWienerExt B f₀,
    ⟨Real.sqrt (2 * B) * ‖f₀‖ + 1, by positivity, fun z ↦ by
      rw [heq_ext z]
      have hbd := Lp.norm_paleyWienerExt_le hB.le f₀ z
      rw [mul_div_cancel₀ A h2pi] at hbd
      calc ‖Lp.paleyWienerExt B f₀ z‖
          ≤ Real.sqrt (2 * B) * ‖f₀‖ * Real.exp (A * |z.im|) := hbd
        _ ≤ (Real.sqrt (2 * B) * ‖f₀‖ + 1) * Real.exp (A * |z.im|) := by gcongr; linarith⟩,
    (Lp.memLp f₀).ae_eq (hf₀_PW.coeFn_ae_eq_paleyWienerExt.trans
      (Eventually.of_forall fun t ↦ (heq_ext (t : ℂ)).symm))⟩

private lemma backward_of_exp_type {A C : ℝ} {f : ℂ → ℂ} (hA : 0 < A) (hC : 0 < C)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hL2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) :
    ∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-A) A)) ∧
      ∀ z : ℂ, f z = paleyWienerFourierIntegral A F z := by
  set B : ℝ := A / (2 * Real.pi)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hPW := isPaleyWiener_of_exp_type hA hC hf hb hL2
  let fLp := hPW.memLp_two.toLp (fun t : ℝ ↦ f (t : ℂ))
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ)
  let F : ℝ → ℂ := fun x ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * fHat (x / (2 * Real.pi))
  have hF_L2 : MemLp F 2 (volume.restrict (Ioo (-A) A)) := by
    have hcomp := memLp_comp_mul_left_real (inv_ne_zero h2pi_ne)
      (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ fLp))
    rw [show F = fun x ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * fHat ((2 * Real.pi)⁻¹ * x) by
      ext x; simp [F, div_eq_inv_mul]]
    exact (hcomp.const_mul _).restrict (Ioo (-A) A)
  have hrep_eq : ∀ z : ℂ, paleyWienerFourierIntegral A F z = Lp.paleyWienerExt B fLp z := fun z ↦ by
    rw [paleyWienerFourierIntegral, ← integral_Icc_eq_integral_Ioo, Lp.paleyWienerExt_apply]
    have himg : (fun ξ : ℝ ↦ 2 * Real.pi * ξ) '' Icc (-B) B = Icc (-A) A := by
      ext x; simp only [mem_image, mem_Icc]; constructor
      · rintro ⟨ξ, ⟨h1, h2⟩, rfl⟩
        have := mul_div_cancel₀ A h2pi_ne; constructor <;> nlinarith [Real.pi_pos]
      · intro ⟨h1, h2⟩
        refine ⟨x / (2 * Real.pi), ⟨?_, ?_⟩, mul_div_cancel₀ x h2pi_ne⟩
        · dsimp only [B]; rw [← neg_div]; exact div_le_div_of_nonneg_right h1 (by positivity)
        · exact div_le_div_of_nonneg_right h2 (by positivity)
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun ξ _ ↦ (by simpa using (hasDerivAt_id ξ).const_mul (2 * Real.pi) :
        HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) ξ).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ h2pi_ne h)]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Complex.real_smul]
    dsimp only [F, fHat]
    rw [mul_div_cancel_left₀ ξ h2pi_ne, ← mul_assoc, ← mul_assoc]
    have hcancel : ((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ h2pi_ne, Complex.ofReal_one]
    rw [hcancel, one_mul]; congr 2; push_cast; ring
  have hreal_eq : ∀ t : ℝ, f (t : ℂ) = paleyWienerFourierIntegral A F (t : ℂ) := fun t ↦ by
    rw [hrep_eq (t : ℂ)]
    exact hPW.eq_paleyWienerExt_of_continuous (hf.continuous.comp Complex.continuous_ofReal) t
  exact ⟨F, hF_L2, fun z ↦ congrFun (hf.eq_of_ofReal_eq (forward_of_memLp hA hF_L2).1 hreal_eq) z⟩

/-- **Paley–Wiener Theorem (Rudin, *Real and Complex Analysis*, Theorem 19.3).**
For `A > 0` and an entire function `f : ℂ → ℂ`, `f` is the Fourier–Laplace integral of a function
`F ∈ L²(-A, A)` if and only if `f` has exponential type at most `A` (`‖f z‖ ≤ C exp (A ‖z‖)`)
and its restriction to `ℝ` belongs to `L²(ℝ)`. -/
theorem paleyWiener_compactSupport_iff {A : ℝ} (hA : 0 < A) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    (∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-A) A)) ∧
        ∀ z : ℂ, f z = paleyWienerFourierIntegral A F z) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) ∧
        MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume := by
  constructor
  · rintro ⟨F, hF, hrep⟩
    obtain ⟨_, ⟨C, hC, hbd⟩, hL2⟩ := forward_of_memLp hA hF
    exact ⟨⟨C, hC, fun z ↦ (hrep z ▸ hbd z).trans (by gcongr; exact Complex.abs_im_le_norm z)⟩,
      hL2.ae_eq (Eventually.of_forall fun t ↦ (hrep (t : ℂ)).symm)⟩
  · rintro ⟨⟨C, hC, hbd⟩, hL2⟩
    exact backward_of_exp_type hA hC hf hbd hL2

/-- **Sharper vertical-growth Paley–Wiener Theorem.**
For `A > 0` and an entire function `f : ℂ → ℂ`, representation as `paleyWienerFourierIntegral A F`
for `F ∈ L²(-A, A)` is equivalent to the vertical growth bound `‖f z‖ ≤ C exp (A |Im z|)` together
with `f|_ℝ ∈ L²(ℝ)`. -/
theorem paleyWiener_compactSupport_im_iff {A : ℝ} (hA : 0 < A) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    (∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-A) A)) ∧
        ∀ z : ℂ, f z = paleyWienerFourierIntegral A F z) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * |z.im|)) ∧
        MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume := by
  constructor
  · rintro ⟨F, hF, hrep⟩
    obtain ⟨_, ⟨C, hC, hbd⟩, hL2⟩ := forward_of_memLp hA hF
    exact ⟨⟨C, hC, fun z ↦ hrep z ▸ hbd z⟩,
      hL2.ae_eq (Eventually.of_forall fun t ↦ (hrep (t : ℂ)).symm)⟩
  · rintro ⟨⟨C, hC, hbd⟩, hL2⟩
    exact (paleyWiener_compactSupport_iff hA hf).mpr
      ⟨⟨C, hC, fun z ↦ (hbd z).trans (by gcongr; exact Complex.abs_im_le_norm z)⟩, hL2⟩

/-- **Almost-everywhere uniqueness of the Paley–Wiener spectral density.**
If `F₁, F₂ ∈ L²(-A, A)` have the same Fourier–Laplace integral on `ℂ`, then `F₁ =ᵐ F₂` on
`(-A, A)`. -/
theorem paleyWiener_unique_ae {A : ℝ} (_hA : 0 < A) {F₁ F₂ : ℝ → ℂ}
    (hF₁ : MemLp F₁ 2 (volume.restrict (Ioo (-A) A)))
    (hF₂ : MemLp F₂ 2 (volume.restrict (Ioo (-A) A)))
    (h : ∀ z : ℂ, paleyWienerFourierIntegral A F₁ z = paleyWienerFourierIntegral A F₂ z) :
    F₁ =ᵐ[volume.restrict (Ioo (-A) A)] F₂ := by
  let D : ℝ → ℂ := Set.indicator (Ioo (-A) A) (F₁ - F₂)
  have hD_L2 : MemLp (F₁ - F₂) 2 (volume.restrict (Ioo (-A) A)) := hF₁.sub hF₂
  have : Fact (volume (Ioo (-A) A) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hD_intOn : IntegrableOn (F₁ - F₂) (Ioo (-A) A) volume := hD_L2.integrable one_le_two
  have hD_int : Integrable D volume := hD_intOn.integrable_indicator measurableSet_Ioo
  have hFD_zero : 𝓕 D = 0 := by
    ext ξ
    rw [Pi.zero_apply, Real.fourier_eq']
    have hint_phase : ∀ {G : ℝ → ℂ}, MemLp G 2 (volume.restrict (Ioo (-A) A)) →
        IntegrableOn (fun x ↦ G x *
          Complex.exp (Complex.I * (x : ℂ) * ((-(2 * Real.pi * ξ) : ℝ) : ℂ)))
          (Ioo (-A) A) volume := fun hG ↦ by
      refine (hG.integrable one_le_two).norm.mono'
        (hG.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    have heq : ∫ x : ℝ, Complex.exp (((-2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) • D x =
        paleyWienerFourierIntegral A F₁ ((-(2 * Real.pi * ξ) : ℝ) : ℂ) -
        paleyWienerFourierIntegral A F₂ ((-(2 * Real.pi * ξ) : ℝ) : ℂ) := by
      rw [paleyWienerFourierIntegral, paleyWienerFourierIntegral,
        ← integral_sub (hint_phase hF₁) (hint_phase hF₂), ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (-A) A
      · simp only [D, Set.indicator_of_mem hx, Pi.sub_apply, smul_eq_mul]
        rw [← sub_mul, mul_comm]; congr 2; push_cast; ring
      · simp [D, Set.indicator_of_notMem hx]
    rw [show (fun x : ℝ ↦ Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) •
          D x) = fun x : ℝ ↦ Complex.exp (((-2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) • D x by
        ext x; simp [RCLike.inner_apply, mul_comm],
      heq, h _, sub_self]
  have hD_ae : D =ᵐ[volume] 0 := by
    have hL2_full : MemLp D 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hD_L2
    have hF_lp_zero : Lp.fourierTransformₗᵢ ℝ ℂ (hL2_full.toLp D) = 0 := by
      apply Lp.ext
      have hcoe : (Lp.fourierTransformₗᵢ ℝ ℂ (hL2_full.toLp D) : ℝ → ℂ) =ᵐ[volume] 𝓕 D :=
        hD_int.coeFn_fourier_toLp hL2_full
      filter_upwards [hcoe, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
      rw [h1, hFD_zero, Pi.zero_apply, h2, Pi.zero_apply]
    have hD_lp_zero : hL2_full.toLp D = 0 :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).injective (by rw [hF_lp_zero, map_zero])
    exact hL2_full.coeFn_toLp.symm.trans (hD_lp_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
  filter_upwards [ae_restrict_of_ae hD_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  simp only [D, Set.indicator_of_mem hmem, Pi.sub_apply, Pi.zero_apply] at hx
  exact sub_eq_zero.mp hx

private lemma integrable_pow_mul_norm_of_rapid_decay {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hdec : ∀ k : ℕ, ∃ C : ℝ, ∀ t : ℝ, |t| ^ k * ‖f t‖ ≤ C) (n : ℕ) :
    Integrable (fun t : ℝ ↦ ‖t‖ ^ n * ‖f t‖) volume := by
  obtain ⟨C₀, hC₀⟩ := hdec n
  obtain ⟨C₂, hC₂⟩ := hdec (n + 2)
  let M : ℝ := max C₀ 0 + max C₂ 0
  refine (integrable_inv_one_add_sq.const_mul M).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_comm M, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  have h1 : |t| ^ n * ‖f t‖ ≤ max C₀ 0 := (hC₀ t).trans (le_max_left C₀ 0)
  have h2 : |t| ^ n * t ^ 2 * ‖f t‖ ≤ max C₂ 0 := by
    have h2' : |t| ^ (n + 2) * ‖f t‖ ≤ max C₂ 0 := (hC₂ t).trans (le_max_left C₂ 0)
    rwa [pow_add, sq_abs] at h2'
  dsimp only [M]; nlinarith

/-- **Smooth compact-support Paley–Wiener Theorem.**
If `f` is entire of exponential type at most `A > 0` and rapidly decreasing on `ℝ`, then `f` is
the Fourier–Laplace integral of a `C^∞` function `F : ℝ → ℂ` vanishing everywhere outside
`[-A, A]`. -/
theorem paleyWiener_smooth_compactSupport {A : ℝ} (hA : 0 < A) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hgrow : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖))
    (hdec : ∀ k : ℕ, ∃ C : ℝ, ∀ t : ℝ, |t| ^ k * ‖f (t : ℂ)‖ ≤ C) :
    ∃ F : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ Set.EqOn F 0 (Icc (-A) A)ᶜ ∧
      (∀ z : ℂ, f z = ∫ x in Icc (-A) A, F x * Complex.exp (Complex.I * (x : ℂ) * z)) ∧
      (∀ z : ℂ, f z = ∫ x : ℝ, F x * Complex.exp (Complex.I * (x : ℂ) * z)) := by
  let g : ℝ → ℂ := fun t ↦ f (t : ℂ)
  have hg_cont : Continuous g := hf.continuous.comp Complex.continuous_ofReal
  have hg_pow_int : ∀ n : ℕ, Integrable (fun t : ℝ ↦ ‖t‖ ^ n * ‖g t‖) volume :=
    integrable_pow_mul_norm_of_rapid_decay hg_cont hdec
  have hg_L1 : Integrable g volume :=
    (integrable_norm_iff hg_cont.aestronglyMeasurable).mp
      (by simpa only [pow_zero, one_mul] using hg_pow_int 0)
  have hg_L2 : MemLp g 2 volume := by
    obtain ⟨C₀, hC₀⟩ := hdec 0
    refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr ?_
    refine (hg_L1.norm.const_mul (max C₀ 0)).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    have hbd : ‖g t‖ ≤ max C₀ 0 := by
      have h0 : ‖g t‖ ≤ C₀ := by simpa only [pow_zero, one_mul] using hC₀ t
      exact h0.trans (le_max_left C₀ 0)
    gcongr
  obtain ⟨F_L2, hF_L2, hrep⟩ := (paleyWiener_compactSupport_iff hA hf).mpr ⟨hgrow, hg_L2⟩
  let F₀ : ℝ → ℂ := fun x ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * 𝓕 g (x / (2 * Real.pi))
  have hF₀_smooth : ContDiff ℝ (⊤ : ℕ∞) F₀ :=
    contDiff_const.mul ((Real.contDiff_fourier (N := ⊤) fun n _ ↦ hg_pow_int n).comp
      (contDiff_id.div_const (2 * Real.pi)))
  let G : ℝ → ℂ := Set.indicator (Ioo (-A) A) F_L2
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi_ne
  let H : ℝ → ℂ := fun ξ ↦ (2 * Real.pi : ℂ) * G (2 * Real.pi * ξ)
  have hH_L2 : MemLp H 2 volume :=
    (memLp_comp_mul_left_real h2pi_ne
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hF_L2)).const_mul _
  have hFg_ae_H : 𝓕 g =ᵐ[volume] H := by
    have hg_eq_finvH : g = 𝓕⁻ H := by
      ext t; dsimp only [g]
      rw [hrep (t : ℂ), paleyWienerFourierIntegral_eq_rescaled, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [H, G]
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm (Complex.exp _)]; congr 2; push_cast; ring
    have : Fact (volume (Ioo (-A) A) < ⊤) := ⟨measure_Ioo_lt_top⟩
    have hF_intOn : IntegrableOn F_L2 (Ioo (-A) A) volume := hF_L2.integrable one_le_two
    have hH_int : Integrable H volume :=
      ((hF_intOn.integrable_indicator measurableSet_Ioo).comp_mul_left' h2pi_ne).const_mul _
    have hinv_ae : (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hH_L2.toLp H)) : ℝ → ℂ) =ᵐ[volume]
        𝓕⁻ H := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
        hH_int.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
      change ((𝓕⁻ (hH_L2.toLp H) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
      rw [← Lp.fourierInv_toTemperedDistribution_eq]
      exact Lp.fourierInv_toTemperedDistribution_apply _ hH_int hH_L2.coeFn_toLp φ
    have h_symm_eq : (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hH_L2.toLp H) = hg_L2.toLp g :=
      Lp.ext (hinv_ae.trans ((EventuallyEq.of_eq hg_eq_finvH.symm).trans hg_L2.coeFn_toLp.symm))
    have hF_lp : Lp.fourierTransformₗᵢ ℝ ℂ (hg_L2.toLp g) = hH_L2.toLp H := by
      rw [← h_symm_eq, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
    have hcoe_g : (Lp.fourierTransformₗᵢ ℝ ℂ (hg_L2.toLp g) : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
      hg_L1.coeFn_fourier_toLp hg_L2
    exact hcoe_g.symm.trans (by rw [hF_lp]; exact hH_L2.coeFn_toLp)
  have hF₀_ae_G : F₀ =ᵐ[volume] G := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero h2pi_ne)).ae_eq_comp hFg_ae_H] with x hx
    dsimp only [Function.comp_apply, F₀, H, smul_eq_mul] at hx ⊢
    rw [div_eq_inv_mul, hx, ← mul_assoc, mul_inv_cancel_left₀ h2pi_ne]
    rw [show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (2 * (Real.pi : ℂ)) = 1 by
      push_cast; rw [inv_mul_cancel₀ h2piC], one_mul]
  have hF₀_zero_compl : Set.EqOn F₀ 0 (Icc (-A) A)ᶜ := by
    intro x hx
    have hopen : IsOpen (Icc (-A) A)ᶜ := isClosed_Icc.isOpen_compl
    have hae_on : ∀ᵐ y ∂(volume.restrict (Icc (-A) A)ᶜ), F₀ y = 0 := by
      filter_upwards [ae_restrict_of_ae hF₀_ae_G, ae_restrict_mem hopen.measurableSet] with
        y hy hmem
      rw [hy]; exact Set.indicator_of_notMem (fun h1 ↦ hmem (Ioo_subset_Icc_self h1)) _
    by_contra hne
    rcases Metric.mem_nhds_iff.mp (inter_mem (hopen.mem_nhds hx)
      (hF₀_smooth.continuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne))) with
      ⟨r, hr, hball⟩
    have hzero : volume.restrict (Icc (-A) A)ᶜ {y : ℝ | F₀ y ≠ 0} = 0 := hae_on
    rw [Measure.restrict_apply' hopen.measurableSet] at hzero
    have hle : volume (Metric.ball x r) ≤ volume ({y : ℝ | F₀ y ≠ 0} ∩ (Icc (-A) A)ᶜ) :=
      measure_mono fun y hy ↦ ⟨(hball hy).2, (hball hy).1⟩
    rw [hzero] at hle
    exact (lt_of_lt_of_le (Metric.measure_ball_pos volume x hr) hle).ne rfl
  have hIcc : ∀ z : ℂ, f z = ∫ x in Icc (-A) A, F₀ x * Complex.exp (Complex.I * (x : ℂ) * z) := by
    intro z
    rw [hrep z, paleyWienerFourierIntegral, integral_Icc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hF₀_ae_G, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    dsimp only [G] at hx
    rw [Set.indicator_of_mem hmem] at hx
    rw [hx]
  have hFull : ∀ z : ℂ, f z = ∫ x : ℝ, F₀ x * Complex.exp (Complex.I * (x : ℂ) * z) := fun z ↦ by
    rw [hIcc z, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-A) A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hF₀_zero_compl hx]
  exact ⟨F₀, hF₀_smooth, hF₀_zero_compl, hIcc, hFull⟩

end Additive

/-! ### 4. Multiplicative / Mellin Paley–Wiener Theorems -/

section Mellin

private lemma map_exp_restrict_Ioo {R : ℝ} (hR : 1 < R) :
    Measure.map Real.exp (volume.restrict (Ioo (-Real.log R) (Real.log R))) =
      mulHaarMeasure (Ioo R⁻¹ R) := by
  have hRpos : 0 < R := by linarith
  have himg : Real.exp '' Ioo (-Real.log R) (Real.log R) = Ioo R⁻¹ R := by
    rw [Real.image_exp_Ioo, Real.exp_neg, Real.exp_log hRpos]
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs, mulHaarMeasure,
    withDensity_apply _ hs, Measure.restrict_apply (Real.continuous_exp.measurable hs)]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioo (-Real.log R) (Real.log R)) measurableSet_Ioo
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ Real.exp_injective h)
    (Set.indicator s (fun t : ℝ ↦ ENNReal.ofReal t⁻¹))
  rw [himg, lintegral_indicator hs] at hcov
  rw [hcov, ← setLIntegral_one, ← lintegral_indicator
    ((Real.continuous_exp.measurable hs).inter measurableSet_Ioo),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Ioo (-Real.log R) (Real.log R)
  · rw [Set.indicator_of_mem hx]
    by_cases hxs : Real.exp x ∈ s
    · have hmem : x ∈ Real.exp ⁻¹' s ∩ Ioo (-Real.log R) (Real.log R) := ⟨hxs, hx⟩
      rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hmem,
        abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
        mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]
    · have hnot : x ∉ Real.exp ⁻¹' s ∩ Ioo (-Real.log R) (Real.log R) := fun h ↦ hxs h.1
      rw [Set.indicator_of_notMem hxs, mul_zero, Set.indicator_of_notMem hnot]
  · have hnot : x ∉ Real.exp ⁻¹' s ∩ Ioo (-Real.log R) (Real.log R) := fun h ↦ hx h.2
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]

private lemma memLp_mulHaar_iff {R : ℝ} (hR : 1 < R) (F : ℝ → ℂ) :
    MemLp F 2 (mulHaarMeasure (Ioo R⁻¹ R)) ↔
      MemLp (fun u : ℝ ↦ F (Real.exp u)) 2 (volume.restrict (Ioo (-Real.log R) (Real.log R))) := by
  rw [← map_exp_restrict_Ioo hR]
  exact Real.isOpenEmbedding_exp.measurableEmbedding.memLp_map_measure_iff

private lemma integral_mellin_eq_fourier {R : ℝ} (hR : 1 < R) (F : ℝ → ℂ) (s : ℂ) :
    ∫ t in Ioo R⁻¹ R, F t * (t : ℂ) ^ s * (t : ℂ)⁻¹ =
      paleyWienerFourierIntegral (Real.log R) (fun u : ℝ ↦ F (Real.exp u)) (-Complex.I * s) := by
  have himg : Real.exp '' Ioo (-Real.log R) (Real.log R) = Ioo R⁻¹ R := by
    rw [Real.image_exp_Ioo, Real.exp_neg, Real.exp_log (by linarith : 0 < R)]
  rw [paleyWienerFourierIntegral, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun _ _ _ _ h ↦ Real.exp_injective h)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  have hcpow : ((Real.exp u : ℝ) : ℂ) ^ s = Complex.exp ((u : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, hcpow, Complex.ofReal_exp]
  have harg : Complex.I * (u : ℂ) * (-Complex.I * s) = (u : ℂ) * s := by
    have hi : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
    calc Complex.I * (u : ℂ) * (-Complex.I * s) = (Complex.I * -Complex.I) * ((u : ℂ) * s) := by
          ring
      _ = (u : ℂ) * s := by rw [hi, one_mul]
  rw [harg]
  calc Complex.exp (u : ℂ) *
          (F (Real.exp u) * Complex.exp ((u : ℂ) * s) * (Complex.exp (u : ℂ))⁻¹)
      = (F (Real.exp u) * Complex.exp ((u : ℂ) * s)) *
          (Complex.exp (u : ℂ) * (Complex.exp (u : ℂ))⁻¹) := by ring
    _ = F (Real.exp u) * Complex.exp ((u : ℂ) * s) := by
          rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

private lemma rpow_abs_re_eq_exp_log {R : ℝ} (hR : 1 < R) (s : ℂ) :
    R ^ |s.re| = Real.exp (Real.log R * |(-Complex.I * s).im|) := by
  have him : |(-Complex.I * s).im| = |s.re| := by
    rw [show (-Complex.I * s).im = -s.re by simp [Complex.mul_im], abs_neg]
  rw [him, Real.rpow_def_of_pos (by linarith : 0 < R)]

/-- **Multiplicative / Mellin Paley–Wiener Theorem (vertical-strip growth form).**
For `R > 1` and an entire function `f : ℂ → ℂ`, `f` is the Mellin transform of a function
`F ∈ L²((R⁻¹, R), dt/t)` if and only if `‖f s‖ ≤ C * R ^ |Re s|` on `ℂ` and
`y ↦ f (i y)` belongs to `L²(ℝ)`. -/
theorem paleyWiener_mellin_iff {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∃ F : ℝ → ℂ, MemLp F 2 (mulHaarMeasure (Ioo R⁻¹ R)) ∧
        ∀ s : ℂ, f s = ∫ t in Ioo R⁻¹ R, F t * (t : ℂ) ^ s * (t : ℂ)⁻¹) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * R ^ |s.re|) ∧
        MemLp (fun y : ℝ ↦ f (Complex.I * (y : ℂ))) 2 volume := by
  set A : ℝ := Real.log R
  let g : ℂ → ℂ := fun z ↦ f (Complex.I * z)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul Complex.I)
  have h_lhs : (∃ F : ℝ → ℂ, MemLp F 2 (mulHaarMeasure (Ioo R⁻¹ R)) ∧
      ∀ s : ℂ, f s = ∫ t in Ioo R⁻¹ R, F t * (t : ℂ) ^ s * (t : ℂ)⁻¹) ↔
      (∃ G : ℝ → ℂ, MemLp G 2 (volume.restrict (Ioo (-A) A)) ∧
        ∀ z : ℂ, g z = paleyWienerFourierIntegral A G z) := by
    constructor
    · rintro ⟨F, hF, hrep⟩
      refine ⟨fun u ↦ F (Real.exp u), (memLp_mulHaar_iff hR F).mp hF, fun z ↦ ?_⟩
      dsimp only [g]
      rw [hrep (Complex.I * z), integral_mellin_eq_fourier hR F (Complex.I * z),
        show -Complex.I * (Complex.I * z) = z by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
    · rintro ⟨G, hG, hrep⟩
      let F : ℝ → ℂ := fun t ↦ G (Real.log t)
      have hF_comp : (fun u : ℝ ↦ F (Real.exp u)) = G := by ext u; simp [F]
      refine ⟨F, (memLp_mulHaar_iff hR F).mpr (by rwa [hF_comp]), fun s ↦ ?_⟩
      rw [integral_mellin_eq_fourier hR F s, hF_comp]
      simpa only [g, show Complex.I * (-Complex.I * s) = s by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]] using hrep (-Complex.I * s)
  have h_rhs : ((∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * R ^ |s.re|) ∧
      MemLp (fun y : ℝ ↦ f (Complex.I * (y : ℂ))) 2 volume) ↔
      ((∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (A * |z.im|)) ∧
        MemLp (fun t : ℝ ↦ g (t : ℂ)) 2 volume) := by
    refine and_congr ⟨fun ⟨C, hC, hbd⟩ ↦ ⟨C, hC, fun z ↦ ?_⟩,
      fun ⟨C, hC, hbd⟩ ↦ ⟨C, hC, fun s ↦ ?_⟩⟩ Iff.rfl
    · have := hbd (Complex.I * z)
      rwa [show |(Complex.I * z).re| = |z.im| by simp [Complex.mul_re],
        Real.rpow_def_of_pos (by linarith : 0 < R)] at this
    · rw [rpow_abs_re_eq_exp_log hR s]
      simpa only [g, show Complex.I * (-Complex.I * s) = s by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]] using hbd (-Complex.I * s)
  exact h_lhs.trans ((paleyWiener_compactSupport_im_iff (Real.log_pos hR) hg).trans h_rhs.symm)

/-- **Multiplicative / Mellin Paley–Wiener Theorem (norm-growth form).**
Equivalent formulation replacing `R ^ |Re s|` by `R ^ ‖s‖`. -/
theorem paleyWiener_mellin_norm_iff {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∃ F : ℝ → ℂ, MemLp F 2 (mulHaarMeasure (Ioo R⁻¹ R)) ∧
        ∀ s : ℂ, f s = ∫ t in Ioo R⁻¹ R, F t * (t : ℂ) ^ s * (t : ℂ)⁻¹) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * R ^ ‖s‖) ∧
        MemLp (fun y : ℝ ↦ f (Complex.I * (y : ℂ))) 2 volume := by
  constructor
  · intro h
    obtain ⟨⟨C, hC, hbd⟩, hL2⟩ := (paleyWiener_mellin_iff hR hf).mp h
    exact ⟨⟨C, hC, fun s ↦ (hbd s).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR.le (Complex.abs_re_le_norm s)) hC.le)⟩, hL2⟩
  · rintro ⟨⟨C, hC, hbd⟩, hL2⟩
    let g : ℂ → ℂ := fun z ↦ f (Complex.I * z)
    have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul Complex.I)
    have hgrow : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.log R * ‖z‖) :=
      ⟨C, hC, fun z ↦ by
        have := hbd (Complex.I * z)
        rwa [norm_mul, Complex.norm_I, one_mul,
          Real.rpow_def_of_pos (by linarith : 0 < R)] at this⟩
    obtain ⟨G, hG, hrep⟩ :=
      (paleyWiener_compactSupport_iff (Real.log_pos hR) hg).mpr ⟨hgrow, hL2⟩
    let F : ℝ → ℂ := fun t ↦ G (Real.log t)
    have hF_comp : (fun u : ℝ ↦ F (Real.exp u)) = G := by ext u; simp [F]
    refine ⟨F, (memLp_mulHaar_iff hR F).mpr (by rwa [hF_comp]), fun s ↦ ?_⟩
    rw [integral_mellin_eq_fourier hR F s, hF_comp]
    simpa only [g, show Complex.I * (-Complex.I * s) = s by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]] using hrep (-Complex.I * s)

/-- **Smooth Mellin Paley–Wiener Theorem.**
If `R > 1`, `f : ℂ → ℂ` is entire with `‖f s‖ ≤ C * R ^ |Re s|` and rapidly decreasing along the
imaginary axis `i ℝ`, then `f` is the Mellin transform of a `C^∞` function `ψ : ℝ → ℂ` vanishing
everywhere outside `[R⁻¹, R]`. -/
theorem paleyWiener_mellin_smooth {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgrow : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * R ^ |s.re|)
    (hdec : ∀ k : ℕ, ∃ C : ℝ, ∀ y : ℝ, |y| ^ k * ‖f (Complex.I * (y : ℂ))‖ ≤ C) :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ Set.EqOn ψ 0 (Icc R⁻¹ R)ᶜ ∧
      (∀ s : ℂ, f s = ∫ t in Ioi (0 : ℝ), ψ t * (t : ℂ) ^ (s - 1)) ∧
      (∀ s : ℂ, f s = ∫ u : ℝ, ψ (Real.exp u) * Complex.exp (s * (u : ℂ))) := by
  have hRpos : 0 < R := by linarith
  set A : ℝ := Real.log R
  have hA : 0 < A := Real.log_pos hR
  let g : ℂ → ℂ := fun z ↦ f (Complex.I * z)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul Complex.I)
  have hgrow_g : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (A * ‖z‖) := by
    obtain ⟨C, hC, hbd⟩ := hgrow
    refine ⟨C, hC, fun z ↦ ?_⟩
    have h1 := hbd (Complex.I * z)
    rw [show |(Complex.I * z).re| = |z.im| by simp [Complex.mul_re],
      Real.rpow_def_of_pos hRpos] at h1
    exact h1.trans (by gcongr; exact Complex.abs_im_le_norm z)
  obtain ⟨F, hF_smooth, hF_zero, _, hF_full⟩ :=
    paleyWiener_smooth_compactSupport (Real.log_pos hR) hg hgrow_g hdec
  let ψ : ℝ → ℂ := fun t ↦ if 0 < t then F (Real.log t) else 0
  have hψ_zero : Set.EqOn ψ 0 (Icc R⁻¹ R)ᶜ := fun t ht ↦ by
    dsimp only [ψ]
    split_ifs with hpos
    · refine hF_zero fun hmem ↦ ht ⟨?_, ?_⟩
      · calc R⁻¹ = Real.exp (-A) := by rw [Real.exp_neg, Real.exp_log hRpos]
          _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hmem.1
          _ = t := Real.exp_log hpos
      · calc t = Real.exp (Real.log t) := (Real.exp_log hpos).symm
          _ ≤ Real.exp A := Real.exp_le_exp.mpr hmem.2
          _ = R := Real.exp_log hRpos
    · rfl
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge 0 t with ht | ht
    · refine ((hF_smooth.contDiffAt).comp t
        (Real.contDiffAt_log.mpr ht.ne')).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x (hx : 0 < x)
      simp [ψ, hx]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio (a := R⁻¹)).mem_nhds (lt_of_le_of_lt ht (inv_pos.mpr hRpos))]
        with x hx
      exact hψ_zero fun hm ↦ not_le.mpr hx hm.1
  have h_exp_eq : ∀ s : ℂ, f s = ∫ u : ℝ, ψ (Real.exp u) * Complex.exp (s * (u : ℂ)) := fun s ↦ by
    have h1 := hF_full (-Complex.I * s)
    dsimp only [g] at h1
    rw [show Complex.I * (-Complex.I * s) = s by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have h2 : Complex.I * (u : ℂ) * (-Complex.I * s) = s * (u : ℂ) := by
      have hi : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
      calc Complex.I * (u : ℂ) * (-Complex.I * s) = (Complex.I * -Complex.I) * (s * (u : ℂ)) := by
            ring
        _ = s * (u : ℂ) := by rw [hi, one_mul]
    simp only [ψ, Real.exp_pos u, ↓reduceIte, Real.log_exp, h2]
  have h_Ioi_eq : ∀ s : ℂ, f s = ∫ t in Ioi (0 : ℝ), ψ t * (t : ℂ) ^ (s - 1) := fun s ↦ by
    rw [h_exp_eq s, ← integral_comp_exp (fun t : ℝ ↦ ψ t * (t : ℂ) ^ (s - 1))]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (s - 1) = Complex.exp ((u : ℂ) * (s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    dsimp only
    rw [Complex.real_smul, hcpow, Complex.ofReal_exp, mul_comm (Complex.exp (u : ℂ)), mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  exact ⟨ψ, hψ_smooth, hψ_zero, h_Ioi_eq, h_exp_eq⟩

end Mellin

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Positive witness (sinc function).** For `A = 1`, `f z = ∫ x in (-1, 1), exp (i x z)` is
entire, nonzero at `0` (`f 0 = 2 ≠ 0`), and satisfies both sides of `paleyWiener_compactSupport_iff`
and `paleyWiener_compactSupport_im_iff`. -/
theorem paleyWiener_sinc_witness :
    let f : ℂ → ℂ := fun z ↦ paleyWienerFourierIntegral 1 (fun _ ↦ 1) z
    Differentiable ℂ f ∧ f 0 = 2 ∧ f 0 ≠ 0 ∧
      (∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-1) 1)) ∧
        ∀ z : ℂ, f z = paleyWienerFourierIntegral 1 F z) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (1 * ‖z‖)) ∧
        MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume) := by
  intro f
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have : Fact (volume (Ioo (-1 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact memLp_const (1 : ℂ)
  have hf_diff : Differentiable ℂ f := (forward_of_memLp zero_lt_one h1).1
  have hf0 : f 0 = 2 := by
    simp only [f, paleyWienerFourierIntegral, mul_zero, Complex.exp_zero, mul_one, integral_const,
      Complex.real_smul, Measure.real]
    norm_num
  have hrep : ∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-1) 1)) ∧
      ∀ z : ℂ, f z = paleyWienerFourierIntegral 1 F z := ⟨fun _ ↦ 1, h1, fun _ ↦ rfl⟩
  exact ⟨hf_diff, hf0, by rw [hf0]; norm_num, hrep,
    (paleyWiener_compactSupport_iff zero_lt_one hf_diff).mp hrep⟩

/-- **Negative witness (Gaussian).** The entire function `z ↦ exp (-z ^ 2)` lies in `L²(ℝ)` yet
for every `A > 0` fails the exponential-type bound `‖f z‖ ≤ C * exp (A * ‖z‖)` and hence has no
compactly supported `L²(-A, A)` Fourier–Laplace representation. -/
theorem not_paleyWiener_gaussian :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (-(z ^ 2))
    Differentiable ℂ f ∧ MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume ∧
      ∀ A : ℝ, 0 < A →
        ¬ (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) ∧
        ¬ (∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-A) A)) ∧
            ∀ z : ℂ, f z = paleyWienerFourierIntegral A F z) := by
  intro f
  have hf_diff : Differentiable ℂ f := (differentiable_id.pow 2).neg.cexp
  have hf_L2 : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous _).aestronglyMeasurable).mpr ?_
    refine (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2)).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [f]
    rw [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re,
      ← Real.exp_nat_mul]
    congr 1; ring
  refine ⟨hf_diff, hf_L2, fun A hA ↦ ?_⟩
  have hnot_bd : ¬ (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) := by
    rintro ⟨C, hC, hbd⟩
    let t : ℝ := max (A + 1) (max (Real.log C + 1) 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    have ht_A : A + 1 ≤ t := le_max_left _ _
    have ht_C : Real.log C + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have hval := hbd (Complex.I * (t : ℂ))
    have hnorm_z : ‖Complex.I * (t : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hnorm_f : ‖f (Complex.I * (t : ℂ))‖ = Real.exp (t ^ 2) := by
      dsimp only [f]
      rw [mul_pow, Complex.I_sq, neg_one_mul, neg_neg, ← Complex.ofReal_pow, Complex.norm_exp,
        Complex.ofReal_re]
    rw [hnorm_f, hnorm_z, show C * Real.exp (A * t) = Real.exp (Real.log C + A * t) by
      rw [Real.exp_add, Real.exp_log hC]] at hval
    have hle : t ^ 2 ≤ Real.log C + A * t := Real.exp_le_exp.mp hval
    nlinarith
  exact ⟨hnot_bd, fun hrep ↦ hnot_bd ((paleyWiener_compactSupport_iff hA hf_diff).mp hrep).1⟩

end Witnesses

end PeriodicSchauder.Sec4_2_2
