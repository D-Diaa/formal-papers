/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Analytic Properties of Bilateral Laplace Transforms of Admissible Contour Weights

This module establishes the entire analyticity, uniform vertical-strip quadratic decay, and
vertical-line Fourier–Laplace inversion formula for the bilateral Laplace transform
`bilatLaplace f` of any admissible contour weight `hf : IsAdmissibleContourWeight f`.

## Main results

* `TauCeti.LFunctions.differentiable_bilatLaplace`,
  `TauCeti.LFunctions.differentiable_bilatLaplace_scaled`: `bilatLaplace f` and its rescaled
  transform `s ↦ bilatLaplace f (-s * log x)` are entire functions.
* `TauCeti.LFunctions.exists_norm_bilatLaplace_le_of_re_mem_Icc`,
  `TauCeti.LFunctions.exists_norm_bilatLaplace_scaled_le`: uniform `O((1 + |Im s|)⁻²)` decay on
  every bounded vertical strip `σ₁ ≤ Re s ≤ σ₂`, bootstrapped from `|Re s| ≤ 2` via smooth bump
  multiplication, Fourier inversion, and convolution decay.
* `TauCeti.LFunctions.bilatLaplace_vertical_inversion`: vertical-line Mellin–Laplace inversion
  for `n ^ (-(c + i t)) * bilatLaplace f (-(c + i t) * log x)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped FourierTransform Real RealInnerProductSpace

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Basic Integrability and Entire Analyticity -/

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) := by
  have hcont : Continuous (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) :=
    ((continuous_const.add continuous_abs).pow 2).inv₀ fun x ↦
      ne_of_gt (by positivity : (0 : ℝ) < (1 + |x|) ^ 2)
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [sq_abs x, abs_nonneg x]

private lemma integrable_bilatLaplace_integrand {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f)
    (s : ℂ) :
    Integrable (fun u : ℝ ↦ (f u : ℂ) * Complex.exp (-s * (u : ℂ))) := by
  obtain ⟨hf_cont, hf_supp, _⟩ := (isAdmissibleContourWeight_iff f).mp hf
  have hcont : Continuous (fun u : ℝ ↦ (f u : ℂ) * Complex.exp (-s * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp hf_cont).mul (by fun_prop)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun u hu ↦ ?_)
  by_contra hnot
  exact hu (by simp [hf_supp u hnot])

/-- The bilateral Laplace transform of an admissible contour weight is entire. -/
theorem differentiable_bilatLaplace {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) :
    Differentiable ℂ (bilatLaplace f) := by
  obtain ⟨hf_cont, hf_supp, _⟩ := (isAdmissibleContourWeight_iff f).mp hf
  intro s₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := f) hf_cont.continuousOn
  set B : ℝ := max M 0 * Real.exp (‖s₀‖ + 1)
  let bound : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ B)
  have hbound_int : Integrable bound :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  let F : ℂ → ℝ → ℂ := fun s u ↦ (f u : ℂ) * Complex.exp (-s * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s u ↦ (f u : ℂ) * (-(u : ℂ) * Complex.exp (-s * (u : ℂ)))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) volume := fun s ↦
    ((Complex.continuous_ofReal.comp hf_cont).mul (by fun_prop)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' s₀) volume :=
    ((Complex.continuous_ofReal.comp hf_cont).mul
      (Complex.continuous_ofReal.neg.mul (by fun_prop))).aestronglyMeasurable
  have hdiff : ∀ u : ℝ, ∀ s ∈ ball s₀ 1, HasDerivAt (F · u) (F' s u) s := by
    intro u s _
    have h1 : HasDerivAt (fun z : ℂ ↦ -z * (u : ℂ)) (-(u : ℂ)) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const (u : ℂ))
    simpa only [F, F', mul_comm (-(u : ℂ))] using (h1.cexp).const_mul (f u : ℂ)
  have hdom : ∀ u : ℝ, ∀ s ∈ ball s₀ 1, ‖F' s u‖ ≤ bound u := by
    intro u s hs
    dsimp only [bound]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have hfu : ‖(f u : ℂ)‖ ≤ max M 0 := by
        rw [Complex.norm_real]
        exact (hM u hu).trans (le_max_left M 0)
      have hu_norm : ‖-(u : ℂ)‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact hu.2
      have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        have htri := norm_add_le (s - s₀) s₀
        rw [sub_add_cancel] at htri
        linarith
      have hexp : ‖Complex.exp (-s * (u : ℂ))‖ ≤ Real.exp (‖s₀‖ + 1) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : (-s * (u : ℂ)).re = -s.re * u := by simp
        rw [hre]
        have hle1 : -s.re ≤ ‖s‖ := (neg_le_abs s.re).trans (Complex.abs_re_le_norm s)
        nlinarith [hu.1, hu.2, norm_nonneg s]
      calc ‖F' s u‖
          = ‖(f u : ℂ)‖ * (‖-(u : ℂ)‖ * ‖Complex.exp (-s * (u : ℂ))‖) := by
              simp only [F', norm_mul]
        _ ≤ max M 0 * (1 * Real.exp (‖s₀‖ + 1)) := by gcongr
        _ = B := by ring
    · rw [Set.indicator_of_notMem hu]
      simp [F', hf_supp u hu]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall hmeas)
    (integrable_bilatLaplace_integrand hf s₀)
    hmeas'
    (Eventually.of_forall hdom)
    hbound_int
    (Eventually.of_forall hdiff)
  have hfun : (fun s : ℂ ↦ ∫ u : ℝ, F s u) = bilatLaplace f :=
    funext fun s ↦ (bilatLaplace_def f s).symm
  rw [hfun] at hres
  exact hres.2.differentiableAt

/-- The rescaled bilateral Laplace transform `s ↦ bilatLaplace f (-s * log x)` is entire. -/
theorem differentiable_bilatLaplace_scaled {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f)
    (x : ℝ) :
    Differentiable ℂ (fun s : ℂ ↦ bilatLaplace f (-s * (Real.log x : ℂ))) :=
  (differentiable_bilatLaplace hf).comp (differentiable_id.neg.mul_const _)

/-! ### 2. Smooth Bump Fourier Decay and Vertical-Strip Quadratic Decay -/

private def unitBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private abbrev unitBumpFn : ℝ → ℝ := fun t ↦ unitBump t

private lemma unitBump_eq_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unitBumpFn u = 1 :=
  unitBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |u - 1 / 2| ≤ 1 / 2
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2])

private lemma unitBump_eq_zero_of_outside {u : ℝ} (hu : u ∉ Set.Ioo (-1 / 2 : ℝ) (3 / 2)) :
    unitBumpFn u = 0 := by
  refine unitBump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  change (1 : ℝ) ≤ |u - 1 / 2|
  rw [Set.mem_Ioo, not_and_or] at hu
  rcases hu with hlo | hhi
  · push Not at hlo
    rw [abs_of_nonpos (by linarith)]; linarith
  · push Not at hhi
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma deriv_unitBump_eq_zero_at {u : ℝ} (hu : u < -1 / 2 ∨ 3 / 2 < u) :
    deriv unitBumpFn u = 0 := by
  have hev : unitBumpFn =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    rcases hu with hlo | hhi
    · filter_upwards [gt_mem_nhds hlo] with t ht
      exact unitBump_eq_zero_of_outside (fun h ↦ by linarith [h.1])
    · filter_upwards [lt_mem_nhds hhi] with t ht
      exact unitBump_eq_zero_of_outside (fun h ↦ by linarith [h.2])
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_mul_exp_neg_eq {σ : ℝ} (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (unitBumpFn t : ℂ) * Complex.exp (-(σ : ℂ) * (t : ℂ)))
      ((Complex.ofReal (deriv unitBumpFn u) -
          (σ : ℂ) * (unitBumpFn u : ℂ)) * Complex.exp (-(σ : ℂ) * (u : ℂ))) u := by
  have hb : HasDerivAt unitBumpFn (deriv unitBumpFn u) u :=
    ((unitBump.contDiff (n := 2)).differentiable (by norm_num) u).hasDerivAt
  have hbc : HasDerivAt (fun t : ℝ ↦ (unitBumpFn t : ℂ)) (Complex.ofReal (deriv unitBumpFn u)) u :=
    hb.ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)))
      (-(σ : ℂ) * Complex.exp (-(σ : ℂ) * (u : ℂ))) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(σ : ℂ) * (t : ℂ)) (-(σ : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(σ : ℂ))
    simpa [mul_comm] using hlin.cexp
  exact (hbc.mul hexp).congr_deriv (by ring)

private lemma deriv2_mul_exp_neg_eq {σ : ℝ} (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        ((Complex.ofReal (deriv unitBumpFn t) -
            (σ : ℂ) * (unitBumpFn t : ℂ)) * Complex.exp (-(σ : ℂ) * (t : ℂ))))
      ((Complex.ofReal (deriv (deriv unitBumpFn) u) -
          2 * (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u) +
          (σ : ℂ) ^ 2 * (unitBumpFn u : ℂ)) * Complex.exp (-(σ : ℂ) * (u : ℂ))) u := by
  have hb2 : ContDiff ℝ 2 unitBumpFn := unitBump.contDiff
  have hb1 : ContDiff ℝ 1 (deriv unitBumpFn) := hb2.deriv'
  have hdb : HasDerivAt unitBumpFn (deriv unitBumpFn u) u :=
    (hb2.differentiable (by norm_num) u).hasDerivAt
  have hddb : HasDerivAt (deriv unitBumpFn) (deriv (deriv unitBumpFn) u) u :=
    (hb1.differentiable (by norm_num) u).hasDerivAt
  have hfactor : HasDerivAt
      (fun t : ℝ ↦ Complex.ofReal (deriv unitBumpFn t) - (σ : ℂ) * (unitBumpFn t : ℂ))
      (Complex.ofReal (deriv (deriv unitBumpFn) u) -
        (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u)) u :=
    hddb.ofReal_comp.sub (hdb.ofReal_comp.const_mul (σ : ℂ))
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)))
      (-(σ : ℂ) * Complex.exp (-(σ : ℂ) * (u : ℂ))) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(σ : ℂ) * (t : ℂ)) (-(σ : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(σ : ℂ))
    simpa [mul_comm] using hlin.cexp
  exact (hfactor.mul hexp).congr_deriv (by ring)

private lemma exists_norm_bump_fourier_le (σ₁ σ₂ : ℝ) :
    ∃ M > (0 : ℝ), ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ η : ℝ,
      ‖∫ u : ℝ, ((unitBumpFn u : ℂ) * Complex.exp (-(σ : ℂ) * (u : ℂ))) *
          Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))‖ ≤ M / (1 + |η|) ^ 2 := by
  have hb2 : ContDiff ℝ 2 unitBumpFn := unitBump.contDiff
  have hcont0 : Continuous unitBumpFn := hb2.continuous
  have hcont1 : Continuous (deriv unitBumpFn) := (hb2.deriv' (n := 1)).continuous
  have hcont2 : Continuous (deriv (deriv unitBumpFn)) :=
    ((hb2.deriv' (n := 1)).deriv' (n := 0)).continuous
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont0.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont1.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont2.continuousOn
  set M₀ : ℝ := max B₀ 0
  set M₁ : ℝ := max B₁ 0
  set M₂ : ℝ := max B₂ 0
  set S : ℝ := max |σ₁| |σ₂|
  set K₀ : ℝ := 3 * M₀ * Real.exp (2 * S)
  set K₂ : ℝ := 3 * (M₂ + 2 * S * M₁ + S ^ 2 * M₀) * Real.exp (2 * S)
  set M : ℝ := 4 * (K₀ + K₂) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun σ hσ η ↦ ?_⟩
  have hσS : |σ| ≤ S := by
    rw [abs_le]
    have h1 : -|σ₁| ≤ σ₁ := neg_abs_le σ₁
    have h2 : σ₂ ≤ |σ₂| := le_abs_self σ₂
    exact ⟨by linarith [hσ.1, le_max_left |σ₁| |σ₂|], by linarith [hσ.2, le_max_right |σ₁| |σ₂|]⟩
  let g : ℝ → ℂ := fun u ↦ (unitBumpFn u : ℂ) * Complex.exp (-(σ : ℂ) * (u : ℂ))
  let g₁ : ℝ → ℂ := fun u ↦
    (Complex.ofReal (deriv unitBumpFn u) - (σ : ℂ) * (unitBumpFn u : ℂ)) *
      Complex.exp (-(σ : ℂ) * (u : ℂ))
  let g₂ : ℝ → ℂ := fun u ↦
    (Complex.ofReal (deriv (deriv unitBumpFn) u) -
        2 * (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u) +
        (σ : ℂ) ^ 2 * (unitBumpFn u : ℂ)) * Complex.exp (-(σ : ℂ) * (u : ℂ))
  have hexp_le (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 2) :
      ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ ≤ Real.exp (2 * S) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(σ : ℂ) * (u : ℂ)).re = -σ * u := by simp
    rw [hre]
    have hu2 : |u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    calc -σ * u ≤ |(-σ * u)| := le_abs_self _
      _ = |σ| * |u| := by rw [abs_mul, abs_neg]
      _ ≤ S * 2 := mul_le_mul hσS hu2 (abs_nonneg u) (by positivity)
      _ = 2 * S := by ring
  have hg_zero : ∀ u ∉ Set.Icc (-1 : ℝ) 2,
      g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ)) = 0 := by
    intro u hu
    have hout : u ∉ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := fun h ↦
      hu ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [g, unitBump_eq_zero_of_outside hout]
  have hint_eq :
      (∫ u : ℝ, g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))) =
        ∫ u in (-1 : ℝ)..2, g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ)) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 2)]
  have hnorm0 :
      ‖∫ u in (-1 : ℝ)..2, g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))‖ ≤ K₀ := by
    have hbound : ∀ u ∈ Set.uIoc (-1 : ℝ) 2,
        ‖g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))‖ ≤ M₀ * Real.exp (2 * S) := by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hu
      have huIcc : u ∈ Set.Icc (-1 : ℝ) 2 := ⟨hu.1.le, hu.2⟩
      have hexp_i : ‖Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, hexp_i, mul_one]
      calc ‖g u‖ = ‖(unitBumpFn u : ℂ)‖ * ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ := norm_mul _ _
        _ ≤ M₀ * Real.exp (2 * S) := mul_le_mul
            (by rw [Complex.norm_real]; exact (hB₀ u huIcc).trans (le_max_left B₀ 0))
            (hexp_le u huIcc) (norm_nonneg _) (by positivity)
    calc ‖∫ u in (-1 : ℝ)..2, g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))‖
        ≤ (M₀ * Real.exp (2 * S)) * |(2 : ℝ) - (-1)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = K₀ := by norm_num [K₀]; ring
  rw [hint_eq]
  by_cases hη : |η| ≤ 1
  · have hden : (1 + |η|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg η]
    calc ‖∫ u in (-1 : ℝ)..2, g u * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))‖
        ≤ K₀ := hnorm0
      _ ≤ M / 4 := by dsimp only [M]; linarith [show 0 ≤ K₂ by positivity]
      _ ≤ M / (1 + |η|) ^ 2 := div_le_div_of_nonneg_left hM_pos.le (by positivity) hden
  · push Not at hη
    have hη_ne : (η : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr fun h ↦ by simp [h] at hη; linarith) Complex.I_ne_zero
    let e : ℝ → ℂ := fun u ↦ Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))
    let E : ℝ → ℂ := fun u ↦
      (-((η : ℂ) * Complex.I))⁻¹ * Complex.exp (-((η : ℂ) * Complex.I) * (u : ℂ))
    have hE_deriv (u : ℝ) : HasDerivAt E (e u) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -((η : ℂ) * Complex.I) * (t : ℂ))
          (-((η : ℂ) * Complex.I)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-((η : ℂ) * Complex.I))
      have hc := (hlin.cexp).const_mul (-((η : ℂ) * Complex.I))⁻¹
      refine hc.congr_deriv ?_
      dsimp only [e]
      rw [← mul_assoc, mul_right_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hη_ne), one_mul]
    have hg_cont : Continuous g :=
      (Complex.continuous_ofReal.comp hcont0).mul (by fun_prop)
    have hg₁_cont : Continuous g₁ :=
      ((Complex.continuous_ofReal.comp hcont1).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hcont0))).mul (by fun_prop)
    have hg₂_cont : Continuous g₂ :=
      (((Complex.continuous_ofReal.comp hcont2).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hcont1))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hcont0))).mul (by fun_prop)
    have he_cont : Continuous e := by fun_prop
    have hE_cont : Continuous E := by fun_prop
    have hibp1 : (∫ u in (-1 : ℝ)..2, g u * e u) =
        ((η : ℂ) * Complex.I)⁻¹ * ∫ u in (-1 : ℝ)..2, g₁ u * e u := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := (-1 : ℝ)) (b := 2) (u := g) (u' := g₁) (v := E) (v' := e)
        hg_cont.continuousOn hE_cont.continuousOn
        (fun u _ ↦ deriv_mul_exp_neg_eq u) (fun u _ ↦ hE_deriv u)
        (hg₁_cont.intervalIntegrable _ _) (he_cont.intervalIntegrable _ _)
      have hg2 : g 2 = 0 := by simp [g, unitBump_eq_zero_of_outside (u := 2) (by norm_num)]
      have hg_neg1 : g (-1) = 0 := by simp [g, unitBump_eq_zero_of_outside (u := -1) (by norm_num)]
      rw [hg2, hg_neg1, zero_mul, zero_mul, sub_self, zero_sub] at h
      rw [h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [E, e]; ring
    have hibp2 : (∫ u in (-1 : ℝ)..2, g₁ u * e u) =
        ((η : ℂ) * Complex.I)⁻¹ * ∫ u in (-1 : ℝ)..2, g₂ u * e u := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := (-1 : ℝ)) (b := 2) (u := g₁) (u' := g₂) (v := E) (v' := e)
        hg₁_cont.continuousOn hE_cont.continuousOn
        (fun u _ ↦ deriv2_mul_exp_neg_eq u) (fun u _ ↦ hE_deriv u)
        (hg₂_cont.intervalIntegrable _ _) (he_cont.intervalIntegrable _ _)
      have hg₁2 : g₁ 2 = 0 := by
        simp [g₁, unitBump_eq_zero_of_outside (u := 2) (by norm_num),
          deriv_unitBump_eq_zero_at (u := 2) (Or.inr (by norm_num))]
      have hg₁_neg1 : g₁ (-1) = 0 := by
        simp [g₁, unitBump_eq_zero_of_outside (u := -1) (by norm_num),
          deriv_unitBump_eq_zero_at (u := -1) (Or.inl (by norm_num))]
      rw [hg₁2, hg₁_neg1, zero_mul, zero_mul, sub_self, zero_sub] at h
      rw [h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [E, e]; ring
    have hnorm2 : ‖∫ u in (-1 : ℝ)..2, g₂ u * e u‖ ≤ K₂ := by
      have hbound : ∀ u ∈ Set.uIoc (-1 : ℝ) 2,
          ‖g₂ u * e u‖ ≤ (M₂ + 2 * S * M₁ + S ^ 2 * M₀) * Real.exp (2 * S) := by
        intro u hu
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hu
        have huIcc : u ∈ Set.Icc (-1 : ℝ) 2 := ⟨hu.1.le, hu.2⟩
        have he1 : ‖e u‖ = 1 := by dsimp only [e]; rw [Complex.norm_exp]; simp
        rw [norm_mul, he1, mul_one]
        have hb0_le : ‖(unitBumpFn u : ℂ)‖ ≤ M₀ := by
          rw [Complex.norm_real]; exact (hB₀ u huIcc).trans (le_max_left B₀ 0)
        have hb1_le : ‖Complex.ofReal (deriv unitBumpFn u)‖ ≤ M₁ := by
          rw [Complex.norm_real]; exact (hB₁ u huIcc).trans (le_max_left B₁ 0)
        have hb2_le : ‖Complex.ofReal (deriv (deriv unitBumpFn) u)‖ ≤ M₂ := by
          rw [Complex.norm_real]; exact (hB₂ u huIcc).trans (le_max_left B₂ 0)
        have hcoeff : ‖Complex.ofReal (deriv (deriv unitBumpFn) u) -
            2 * (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u) +
            (σ : ℂ) ^ 2 * (unitBumpFn u : ℂ)‖ ≤ M₂ + 2 * S * M₁ + S ^ 2 * M₀ := by
          have h1 := norm_add_le
            (Complex.ofReal (deriv (deriv unitBumpFn) u) -
              2 * (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u))
            ((σ : ℂ) ^ 2 * (unitBumpFn u : ℂ))
          have h2 := norm_sub_le
            (Complex.ofReal (deriv (deriv unitBumpFn) u))
            (2 * (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u))
          have ht1 : ‖2 * (σ : ℂ) * Complex.ofReal (deriv unitBumpFn u)‖ ≤ 2 * S * M₁ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
            have hmul := mul_le_mul hσS hb1_le (norm_nonneg _) (by positivity)
            linarith
          have ht2 : ‖(σ : ℂ) ^ 2 * (unitBumpFn u : ℂ)‖ ≤ S ^ 2 * M₀ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg σ) hσS 2) hb0_le
              (norm_nonneg _) (by positivity)
          linarith
        exact (norm_mul _ _).trans_le (mul_le_mul hcoeff (hexp_le u huIcc)
          (norm_nonneg _) (by positivity))
      calc ‖∫ u in (-1 : ℝ)..2, g₂ u * e u‖
          ≤ ((M₂ + 2 * S * M₁ + S ^ 2 * M₀) * Real.exp (2 * S)) * |(2 : ℝ) - (-1)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ = K₂ := by norm_num [K₂]; ring
    change ‖∫ u in (-1 : ℝ)..2, g u * e u‖ ≤ M / (1 + |η|) ^ 2
    rw [hibp1, hibp2, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hsq_le : (1 + |η|) ^ 2 ≤ 4 * |η| ^ 2 := by nlinarith
    calc |η|⁻¹ * (|η|⁻¹ * ‖∫ u in (-1 : ℝ)..2, g₂ u * e u‖)
        ≤ |η|⁻¹ * (|η|⁻¹ * K₂) := by gcongr
      _ = K₂ / |η| ^ 2 := by rw [div_eq_mul_inv, sq, mul_inv]; ring
      _ = (4 * K₂) / (4 * |η| ^ 2) := by field_simp [show |η| ≠ 0 by linarith]
      _ ≤ M / (1 + |η|) ^ 2 := div_le_div₀ (by positivity)
          (by dsimp only [M]; linarith [show 0 ≤ K₀ by positivity]) (by positivity) hsq_le

private lemma fourier_ofReal_eq_bilatLaplace {f : ℝ → ℝ} (w : ℝ) :
    𝓕 (fun u : ℝ ↦ (f u : ℂ)) w = bilatLaplace f (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, bilatLaplace_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

private lemma fourier_inversion_admissible {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f)
    (u : ℝ) :
    (f u : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, bilatLaplace f ((ξ : ℂ) * Complex.I) *
        Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) := by
  obtain ⟨hf_cont, hf_supp, C, _, hbd⟩ := (isAdmissibleContourWeight_iff f).mp hf
  have hfc : Continuous (fun v : ℝ ↦ (f v : ℂ)) := Complex.continuous_ofReal.comp hf_cont
  have hf_int : Integrable (fun v : ℝ ↦ (f v : ℂ)) := by
    refine hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        fun v hv ↦ ?_)
    by_contra hnot
    exact hv (by simp [hf_supp v hnot])
  have hF_int : Integrable (𝓕 (fun v : ℝ ↦ (f v : ℂ))) := by
    have hF_cont : Continuous (𝓕 (fun v : ℝ ↦ (f v : ℂ))) := by
      have heq : 𝓕 (fun v : ℝ ↦ (f v : ℂ)) =
          fun w : ℝ ↦ bilatLaplace f (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) :=
        funext fourier_ofReal_eq_bilatLaplace
      rw [heq]
      exact (differentiable_bilatLaplace hf).continuous.comp (by fun_prop)
    refine ((integrable_inv_one_add_abs_sq.comp_mul_left'
        (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul C).mono'
      hF_cont.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [fourier_ofReal_eq_bilatLaplace]
    have hre : |(((2 * Real.pi * w : ℝ) : ℂ) * Complex.I).re| ≤ 2 := by simp
    have hle := hbd _ hre
    have hnorm : ‖((2 * Real.pi * w : ℝ) : ℂ) * Complex.I‖ = |2 * Real.pi * w| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [hnorm, div_eq_mul_inv] at hle
    exact hle
  have hinv := congrFun (hfc.fourierInv_fourier_eq hf_int hF_int) u
  rw [Real.fourierInv_eq'] at hinv
  have hrew : (∫ w : ℝ, Complex.exp (Complex.ofReal (2 * Real.pi * inner ℝ w u) * Complex.I) •
      𝓕 (fun v : ℝ ↦ (f v : ℂ)) w) =
      ∫ w : ℝ, bilatLaplace f (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * w : ℝ) : ℂ) * Complex.I * (u : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, fourier_ofReal_eq_bilatLaplace, mul_comm, RCLike.inner_apply]
    simp only [conj_trivial]; congr 2; push_cast; ring
  rw [hrew] at hinv
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun ξ : ℝ ↦ bilatLaplace f ((ξ : ℂ) * Complex.I) *
      Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ))) (2 * Real.pi)
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul,
    Complex.ofReal_inv] at hsub
  simpa only [← hsub] using hinv.symm

/-- **Uniform quadratic vertical-strip decay** for `bilatLaplace f` on any bounded vertical strip
`σ₁ ≤ Re s ≤ σ₂`. -/
theorem exists_norm_bilatLaplace_le_of_re_mem_Icc {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f)
    (σ₁ σ₂ : ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖bilatLaplace f s‖ ≤ C / (1 + |s.im|) ^ 2 := by
  obtain ⟨_, hf_supp, Cf, hCf, hbd_f⟩ := (isAdmissibleContourWeight_iff f).mp hf
  obtain ⟨Mg, hMg, hbd_g⟩ := exists_norm_bump_fourier_le σ₁ σ₂
  set I₀ : ℝ := ∫ ξ : ℝ, ((1 + |ξ|) ^ 2)⁻¹
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun ξ ↦ by positivity
  set C : ℝ := (2 * Real.pi)⁻¹ * (Cf * Mg * 8 * I₀) + 1
  refine ⟨C, by positivity, fun s hs₁ hs₂ ↦ ?_⟩
  set σ : ℝ := s.re
  set t : ℝ := s.im
  have hσ_mem : σ ∈ Set.Icc σ₁ σ₂ := ⟨hs₁, hs₂⟩
  let g : ℝ → ℂ := fun u ↦ (unitBumpFn u : ℂ) * Complex.exp (-(σ : ℂ) * (u : ℂ))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp unitBump.continuous).mul (by fun_prop)
  have hg_int : Integrable g := by
    refine hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
        fun u hu ↦ ?_)
    by_contra hnot
    have hout : u ∉ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := fun h ↦
      hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    exact hu (by simp [g, unitBump_eq_zero_of_outside hout])
  have hF_bd (ξ : ℝ) : ‖bilatLaplace f ((ξ : ℂ) * Complex.I)‖ ≤ Cf * ((1 + |ξ|) ^ 2)⁻¹ := by
    have hre : |((ξ : ℂ) * Complex.I).re| ≤ 2 := by simp
    have hle := hbd_f _ hre
    have hnorm : ‖(ξ : ℂ) * Complex.I‖ = |ξ| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rwa [hnorm, div_eq_mul_inv] at hle
  have hF_int : Integrable (fun ξ : ℝ ↦ bilatLaplace f ((ξ : ℂ) * Complex.I)) :=
    (integrable_inv_one_add_abs_sq.const_mul Cf).mono'
      ((differentiable_bilatLaplace hf).continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall hF_bd)
  have hs_eq : s = (σ : ℂ) + (t : ℂ) * Complex.I := (Complex.re_add_im s).symm
  have hstep1 : bilatLaplace f s =
      ∫ u : ℝ, (f u : ℂ) * (g u * Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ))) := by
    rw [bilatLaplace_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · dsimp only [g]
      rw [unitBump_eq_one_of_mem_Icc hu, Complex.ofReal_one, one_mul, ← Complex.exp_add]
      congr 2
      rw [hs_eq]; ring
    · simp [hf_supp u hu]
  have hstep2 : (∫ u : ℝ, (f u : ℂ) * (g u * Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, (∫ ξ : ℝ, bilatLaplace f ((ξ : ℂ) * Complex.I) *
          Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) *
          (g u * Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [fourier_inversion_admissible hf u, mul_assoc, ← MeasureTheory.integral_mul_const]
  have hprod_int : Integrable (Function.uncurry fun u ξ : ℝ ↦
      bilatLaplace f ((ξ : ℂ) * Complex.I) * Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) *
        (g u * Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)))) (volume.prod volume) := by
    have hcont_p : Continuous (Function.uncurry fun u ξ : ℝ ↦
        bilatLaplace f ((ξ : ℂ) * Complex.I) * Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) *
          (g u * Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)))) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ bilatLaplace f ((p.2 : ℂ) * Complex.I)) :=
        (differentiable_bilatLaplace hf).continuous.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I * (p.1 : ℂ))) := by
        fun_prop
      have h3 : Continuous (fun p : ℝ × ℝ ↦ g p.1) := hg_cont.comp continuous_fst
      have h4 : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (-((t : ℂ) * Complex.I) * (p.1 : ℂ))) := by fun_prop
      exact (h1.mul h2).mul (h3.mul h4)
    refine (hg_int.norm.mul_prod hF_int.norm).mono' hcont_p.aestronglyMeasurable
      (Eventually.of_forall fun ⟨u, ξ⟩ ↦ ?_)
    have he1 : ‖Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have he2 : ‖Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    simp only [Function.uncurry_apply_pair, norm_mul, he1, he2, mul_one]
    rw [mul_comm]
  have hconv : bilatLaplace f s = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ ξ : ℝ, bilatLaplace f ((ξ : ℂ) * Complex.I) *
        (∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ))) := by
    rw [hstep1, hstep2, MeasureTheory.integral_integral_swap hprod_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hexp_comb : Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) *
        Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)) =
        Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc bilatLaplace f ((ξ : ℂ) * Complex.I) * Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) *
          (g u * Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)))
        = bilatLaplace f ((ξ : ℂ) * Complex.I) * (g u *
            (Complex.exp ((ξ : ℂ) * Complex.I * (u : ℂ)) *
              Complex.exp (-((t : ℂ) * Complex.I) * (u : ℂ)))) := by ring
      _ = bilatLaplace f ((ξ : ℂ) * Complex.I) *
            (g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ))) := by rw [hexp_comb]
  have hsplit_ineq (ξ : ℝ) :
      ((1 + |ξ|) ^ 2)⁻¹ * ((1 + |t - ξ|) ^ 2)⁻¹ ≤
        (4 / (1 + |t|) ^ 2) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹) := by
    have htri : |t| ≤ |ξ| + |t - ξ| := by
      simpa only [add_sub_cancel] using abs_add_le ξ (t - ξ)
    rcases le_or_gt (|t| / 2) |ξ| with h1 | h2
    · have hsq : (1 + |t|) ^ 2 ≤ 4 * (1 + |ξ|) ^ 2 := by nlinarith [abs_nonneg t, abs_nonneg ξ]
      have hinv : ((1 + |ξ|) ^ 2)⁻¹ ≤ 4 / (1 + |t|) ^ 2 := by
        rw [div_eq_mul_inv]
        calc ((1 + |ξ|) ^ 2)⁻¹ = 4 * (4 * (1 + |ξ|) ^ 2)⁻¹ := by field_simp
          _ ≤ 4 * ((1 + |t|) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by norm_num)
      calc ((1 + |ξ|) ^ 2)⁻¹ * ((1 + |t - ξ|) ^ 2)⁻¹
          ≤ (4 / (1 + |t|) ^ 2) * ((1 + |t - ξ|) ^ 2)⁻¹ := by gcongr
        _ ≤ (4 / (1 + |t|) ^ 2) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹) := by
            gcongr; linarith [show (0 : ℝ) ≤ ((1 + |ξ|) ^ 2)⁻¹ by positivity]
    · have h1 : |t| / 2 ≤ |t - ξ| := by linarith
      have hsq : (1 + |t|) ^ 2 ≤ 4 * (1 + |t - ξ|) ^ 2 := by
        nlinarith [abs_nonneg t, abs_nonneg (t - ξ)]
      have hinv : ((1 + |t - ξ|) ^ 2)⁻¹ ≤ 4 / (1 + |t|) ^ 2 := by
        rw [div_eq_mul_inv]
        calc ((1 + |t - ξ|) ^ 2)⁻¹ = 4 * (4 * (1 + |t - ξ|) ^ 2)⁻¹ := by field_simp
          _ ≤ 4 * ((1 + |t|) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by norm_num)
      calc ((1 + |ξ|) ^ 2)⁻¹ * ((1 + |t - ξ|) ^ 2)⁻¹
          ≤ ((1 + |ξ|) ^ 2)⁻¹ * (4 / (1 + |t|) ^ 2) := by gcongr
        _ = (4 / (1 + |t|) ^ 2) * ((1 + |ξ|) ^ 2)⁻¹ := mul_comm _ _
        _ ≤ (4 / (1 + |t|) ^ 2) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹) := by
            gcongr; linarith [show (0 : ℝ) ≤ ((1 + |t - ξ|) ^ 2)⁻¹ by positivity]
  have hint_shift : Integrable (fun ξ : ℝ ↦ ((1 + |t - ξ|) ^ 2)⁻¹) := by
    have h := integrable_inv_one_add_abs_sq.comp_sub_left t
    simpa only [Function.comp_def] using h
  have hval_shift : ∫ ξ : ℝ, ((1 + |t - ξ|) ^ 2)⁻¹ = I₀ := by
    simpa [I₀] using MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ ↦ ((1 + |u|) ^ 2)⁻¹) volume t
  have hmaj_int : Integrable (fun ξ : ℝ ↦
      (Cf * Mg * (4 / (1 + |t|) ^ 2)) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹)) :=
    (hint_shift.add integrable_inv_one_add_abs_sq).const_mul _
  have hdom_ξ (ξ : ℝ) :
      ‖bilatLaplace f ((ξ : ℂ) * Complex.I) *
        (∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ)))‖ ≤
      (Cf * Mg * (4 / (1 + |t|) ^ 2)) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹) := by
    rw [norm_mul]
    have h1 := hF_bd ξ
    have h2 : ‖∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ))‖ ≤
        Mg * ((1 + |t - ξ|) ^ 2)⁻¹ := by
      simpa only [div_eq_mul_inv] using hbd_g σ hσ_mem (t - ξ)
    calc ‖bilatLaplace f ((ξ : ℂ) * Complex.I)‖ *
          ‖∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ))‖
        ≤ (Cf * ((1 + |ξ|) ^ 2)⁻¹) * (Mg * ((1 + |t - ξ|) ^ 2)⁻¹) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Cf * Mg) * (((1 + |ξ|) ^ 2)⁻¹ * ((1 + |t - ξ|) ^ 2)⁻¹) := by ring
      _ ≤ (Cf * Mg) * ((4 / (1 + |t|) ^ 2) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hsplit_ineq ξ) (by positivity)
      _ = (Cf * Mg * (4 / (1 + |t|) ^ 2)) * (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹) := by ring
  have hint_le : ‖∫ ξ : ℝ, bilatLaplace f ((ξ : ℂ) * Complex.I) *
      (∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ)))‖ ≤
      (Cf * Mg * 8 * I₀) / (1 + |t|) ^ 2 := by
    calc ‖∫ ξ : ℝ, bilatLaplace f ((ξ : ℂ) * Complex.I) *
          (∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ)))‖
        ≤ ∫ ξ : ℝ, (Cf * Mg * (4 / (1 + |t|) ^ 2)) *
            (((1 + |t - ξ|) ^ 2)⁻¹ + ((1 + |ξ|) ^ 2)⁻¹) :=
          MeasureTheory.norm_integral_le_of_norm_le hmaj_int (Eventually.of_forall hdom_ξ)
      _ = (Cf * Mg * (4 / (1 + |t|) ^ 2)) * (I₀ + I₀) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add hint_shift integrable_inv_one_add_abs_sq, hval_shift]
      _ = (Cf * Mg * 8 * I₀) / (1 + |t|) ^ 2 := by ring
  rw [hconv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * ‖∫ ξ : ℝ, bilatLaplace f ((ξ : ℂ) * Complex.I) *
        (∫ u : ℝ, g u * Complex.exp (-(((t - ξ : ℝ) : ℂ) * Complex.I) * (u : ℂ)))‖
      ≤ (2 * Real.pi)⁻¹ * ((Cf * Mg * 8 * I₀) / (1 + |t|) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (Cf * Mg * 8 * I₀)) / (1 + |t|) ^ 2 := by ring
    _ ≤ C / (1 + |t|) ^ 2 := by gcongr; dsimp only [C]; linarith

/-- Uniform quadratic vertical-strip decay for the rescaled transform
`s ↦ bilatLaplace f (-s * log x)` on any bounded vertical strip `σ₁ ≤ Re s ≤ σ₂`. -/
theorem exists_norm_bilatLaplace_scaled_le {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f)
    {x : ℝ} (hx : 1 < x) (σ₁ σ₂ : ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖bilatLaplace f (-s * (Real.log x : ℂ))‖ ≤ C / (1 + |s.im|) ^ 2 := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  obtain ⟨C₀, hC₀, hbd⟩ :=
    exists_norm_bilatLaplace_le_of_re_mem_Icc hf (-σ₂ * Real.log x) (-σ₁ * Real.log x)
  set m : ℝ := min 1 (Real.log x)
  have hm_pos : 0 < m := lt_min zero_lt_one hlog
  refine ⟨C₀ / m ^ 2, by positivity, fun s hs₁ hs₂ ↦ ?_⟩
  have hre : (-s * (Real.log x : ℂ)).re = -s.re * Real.log x := by simp
  have him : (-s * (Real.log x : ℂ)).im = -s.im * Real.log x := by simp
  have h1 : -σ₂ * Real.log x ≤ (-s * (Real.log x : ℂ)).re := by rw [hre]; nlinarith
  have h2 : (-s * (Real.log x : ℂ)).re ≤ -σ₁ * Real.log x := by rw [hre]; nlinarith
  have hle := hbd (-s * (Real.log x : ℂ)) h1 h2
  rw [him, abs_mul, abs_neg, abs_of_pos hlog] at hle
  have hden : m * (1 + |s.im|) ≤ 1 + |s.im| * Real.log x := by
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ Real.log x := min_le_right _ _
    nlinarith [abs_nonneg s.im]
  have hsq : m ^ 2 * (1 + |s.im|) ^ 2 ≤ (1 + |s.im| * Real.log x) ^ 2 := by
    calc m ^ 2 * (1 + |s.im|) ^ 2 = (m * (1 + |s.im|)) ^ 2 := by ring
      _ ≤ (1 + |s.im| * Real.log x) ^ 2 := by gcongr
  calc ‖bilatLaplace f (-s * (Real.log x : ℂ))‖
      ≤ C₀ / (1 + |s.im| * Real.log x) ^ 2 := hle
    _ ≤ C₀ / (m ^ 2 * (1 + |s.im|) ^ 2) := div_le_div_of_nonneg_left hC₀.le (by positivity) hsq
    _ = (C₀ / m ^ 2) / (1 + |s.im|) ^ 2 := by rw [div_div]

/-! ### 3. Vertical-Line Mellin–Laplace Inversion Formula -/

/-- **Vertical-line Mellin–Laplace inversion formula** for an admissible contour weight `f`:
for every `c : ℝ`, `x > 1`, and `n ≥ 1`,
`(2π)⁻¹ ∫ t, n ^ (-(c + i t)) * bilatLaplace f (-(c + i t) * log x)` equals
`(log x)⁻¹ * f (log n / log x)`. -/
theorem bilatLaplace_vertical_inversion {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f)
    {x : ℝ} (hx : 1 < x) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) =
      (Real.log x : ℂ)⁻¹ * (f (Real.log (n : ℝ) / Real.log x) : ℂ) := by
  obtain ⟨hf_cont, hf_supp, _⟩ := (isAdmissibleContourWeight_iff f).mp hf
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℂ := fun u ↦
    (f u : ℂ) * Complex.exp (((c * Real.log x : ℝ) : ℂ) * (u : ℂ))
  have hg_cont : Continuous g := (Complex.continuous_ofReal.comp hf_cont).mul (by fun_prop)
  have hg_int : Integrable g := by
    refine hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        fun u hu ↦ ?_)
    by_contra hnot
    exact hu (by simp [g, hf_supp u hnot])
  have hFg_eq (w : ℝ) :
      𝓕 g w = bilatLaplace f (-((c : ℂ) - ((2 * Real.pi * w / Real.log x : ℝ) : ℂ) * Complex.I) *
        (Real.log x : ℂ)) := by
    rw [Real.fourier_real_eq_integral_exp_smul, bilatLaplace_def]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [smul_eq_mul]
    have hexp : Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) *
        Complex.exp (↑(c * Real.log x) * (u : ℂ)) =
        Complex.exp (-(-((c : ℂ) - ↑(2 * Real.pi * w / Real.log x) * Complex.I) *
          (Real.log x : ℂ)) * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hlogx_c : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
      push_cast
      field_simp [hlogx_c]
      ring
    calc Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) *
          ((f u : ℂ) * Complex.exp (↑(c * Real.log x) * (u : ℂ)))
        = (f u : ℂ) * (Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) *
            Complex.exp (↑(c * Real.log x) * (u : ℂ))) := by ring
      _ = (f u : ℂ) * Complex.exp (-(-((c : ℂ) - ↑(2 * Real.pi * w / Real.log x) * Complex.I) *
            (Real.log x : ℂ)) * (u : ℂ)) := by rw [hexp]
  have hFg_inv_eq (w : ℝ) :
      𝓕⁻ g w = bilatLaplace f (-((c : ℂ) + ((2 * Real.pi * w / Real.log x : ℝ) : ℂ) * Complex.I) *
        (Real.log x : ℂ)) := by
    rw [Real.fourierInv_eq_fourier_neg, hFg_eq (-w)]
    congr 2; push_cast; ring
  obtain ⟨C, _, hbd⟩ := exists_norm_bilatLaplace_scaled_le hf hx c c
  have hFg_int : Integrable (𝓕 g) := by
    have hFg_cont : Continuous (𝓕 g) := by
      rw [show 𝓕 g = fun w : ℝ ↦
          bilatLaplace f (-((c : ℂ) - ((2 * Real.pi * w / Real.log x : ℝ) : ℂ) * Complex.I) *
            (Real.log x : ℂ)) from funext hFg_eq]
      exact (differentiable_bilatLaplace hf).continuous.comp (by fun_prop)
    have hscale_ne : (2 * Real.pi / Real.log x : ℝ) ≠ 0 := by positivity
    refine ((integrable_inv_one_add_abs_sq.comp_mul_left' hscale_ne).const_mul C).mono'
      hFg_cont.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [hFg_eq]
    have hle := hbd ((c : ℂ) - ((2 * Real.pi * w / Real.log x : ℝ) : ℂ) * Complex.I)
      (by simp) (by simp)
    have him : ((c : ℂ) - ((2 * Real.pi * w / Real.log x : ℝ) : ℂ) * Complex.I).im =
        -(2 * Real.pi * w / Real.log x) := by simp
    rw [him, abs_neg, div_eq_mul_inv] at hle
    have hmul : 2 * Real.pi / Real.log x * w = 2 * Real.pi * w / Real.log x := by ring
    rwa [hmul]
  set u₀ : ℝ := Real.log (n : ℝ) / Real.log x
  have hinv := congrFun (hg_cont.fourier_fourierInv_eq hg_int hFg_int) u₀
  rw [Real.fourier_real_eq_integral_exp_smul] at hinv
  have hrew : (∫ w : ℝ, Complex.exp (↑(-2 * Real.pi * w * u₀) * Complex.I) • 𝓕⁻ g w) =
      ∫ w : ℝ, Complex.exp (-((((2 * Real.pi / Real.log x) * w : ℝ) : ℂ) * Complex.I) *
          (Real.log (n : ℝ) : ℂ)) *
        bilatLaplace f (-((c : ℂ) + (((2 * Real.pi / Real.log x) * w : ℝ) : ℂ) * Complex.I) *
          (Real.log x : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hFg_inv_eq]
    have h1 : (2 * Real.pi / Real.log x) * w = 2 * Real.pi * w / Real.log x := by ring
    have h2 : (-2 * Real.pi * w * u₀ : ℝ) =
        -((2 * Real.pi / Real.log x) * w * Real.log (n : ℝ)) := by
      dsimp only [u₀]; field_simp [hlogx.ne']
    rw [h1, h2]
    congr 2; push_cast; ring
  rw [hrew] at hinv
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
      bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)))
    (2 * Real.pi / Real.log x)
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi / Real.log x)⁻¹), Complex.real_smul,
    Complex.ofReal_inv] at hsub
  have hinv' : ((2 * Real.pi / Real.log x : ℝ)⁻¹ : ℂ) *
      ∫ t : ℝ, Complex.exp (-((t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
        bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) = g u₀ :=
    hsub.symm.trans hinv
  have hmul := congrArg (fun z : ℂ ↦
    (Real.log x : ℂ)⁻¹ * Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) * z) hinv'
  have hlhs : (Real.log x : ℂ)⁻¹ * Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
      (((2 * Real.pi / Real.log x : ℝ)⁻¹ : ℂ) *
        ∫ t : ℝ, Complex.exp (-((t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
          bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) := by
    have hscal : (Real.log x : ℂ)⁻¹ * ((2 * Real.pi / Real.log x : ℝ)⁻¹ : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      have hlogx_c : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
      have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast
      field_simp [hlogx_c, hpi_c]
    calc (Real.log x : ℂ)⁻¹ * Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          (((2 * Real.pi / Real.log x : ℝ)⁻¹ : ℂ) *
            ∫ t : ℝ, Complex.exp (-((t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
              bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)))
        = ((Real.log x : ℂ)⁻¹ * ((2 * Real.pi / Real.log x : ℝ)⁻¹ : ℂ)) *
            (Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
              ∫ t : ℝ, Complex.exp (-((t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
                bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) := by ring
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
              (Complex.exp (-((t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
                bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) := by
          rw [hscal, ← MeasureTheory.integral_const_mul]
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, (n : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
              bilatLaplace f (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [← mul_assoc, ← Complex.exp_add, Complex.cpow_def_of_ne_zero
            (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le]
          congr 2; ring
  have hrhs : (Real.log x : ℂ)⁻¹ * Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) * g u₀ =
      (Real.log x : ℂ)⁻¹ * (f (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    dsimp only [g, u₀]
    have hlogx_c : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx.ne'
    have hcancel : Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
        Complex.exp (↑(c * Real.log x) * ↑(Real.log (n : ℝ) / Real.log x)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -(c : ℂ) * (Real.log (n : ℝ) : ℂ) +
          ↑(c * Real.log x) * ↑(Real.log (n : ℝ) / Real.log x) = 0 := by
        push_cast; field_simp [hlogx_c]; ring
      rw [h0, Complex.exp_zero]
    calc (Real.log x : ℂ)⁻¹ * Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          ((f (Real.log (n : ℝ) / Real.log x) : ℂ) *
            Complex.exp (↑(c * Real.log x) * ↑(Real.log (n : ℝ) / Real.log x)))
        = (Real.log x : ℂ)⁻¹ * (f (Real.log (n : ℝ) / Real.log x) : ℂ) *
            (Complex.exp (-(c : ℂ) * (Real.log (n : ℝ) : ℂ)) *
              Complex.exp (↑(c * Real.log x) * ↑(Real.log (n : ℝ) / Real.log x))) := by ring
      _ = (Real.log x : ℂ)⁻¹ * (f (Real.log (n : ℝ) / Real.log x) : ℂ) := by
          rw [hcancel, mul_one]
  exact hlhs.symm.trans (hmul.trans hrhs)

/-! ### 5. Elementary Decay, Integrability, and Horizontal-Contour Helpers -/

/-- Sublinear square-root bound `log (|t| + 3) ≤ 4 * (1 + |t|)^(1/2)` for all `t : ℝ`. -/
theorem log_add_three_le_four_mul_rpow_half (t : ℝ) :
    Real.log (|t| + 3) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have h1 : (0 : ℝ) < (|t| + 3) ^ (1 / 2 : ℝ) := by positivity
  have hlog : Real.log (|t| + 3) = 2 * Real.log ((|t| + 3) ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow (by positivity)]; ring
  have hle1 : Real.log ((|t| + 3) ^ (1 / 2 : ℝ)) ≤ (|t| + 3) ^ (1 / 2 : ℝ) :=
    (Real.log_le_sub_one_of_pos h1).trans (by linarith)
  have hle2 : (|t| + 3) ^ (1 / 2 : ℝ) ≤ (4 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by norm_num)
  have h4 : (4 * (1 + |t|)) ^ (1 / 2 : ℝ) = 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hsq]
  linarith

/-- Integrability of `t ↦ (1 + |t|)^(-3/2)` on `ℝ`. -/
theorem integrable_one_add_abs_rpow_neg_three_halves :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  let h0 : ℝ → ℝ := Set.indicator (Ioi (1 : ℝ)) fun u ↦ u ^ (-(3 / 2 : ℝ))
  have hh0 : Integrable h0 :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  have hpos : Integrable (fun t : ℝ ↦ h0 (t + 1)) := hh0.comp_add_right 1
  have hneg : Integrable (fun t : ℝ ↦ h0 (-t + 1)) := by
    simpa only [Function.comp_def] using hpos.comp_neg
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    (continuous_const.add continuous_abs).rpow_const fun t ↦
      Or.inl (by change 1 + |t| ≠ 0; linarith [abs_nonneg t])
  refine (hpos.add hneg).mono' hcont.aestronglyMeasurable ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)]
  have hnn (u : ℝ) : 0 ≤ h0 u :=
    Set.indicator_nonneg (fun v hv ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hv]) _) u
  change (1 + |t|) ^ (-(3 / 2 : ℝ)) ≤ h0 (t + 1) + h0 (-t + 1)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hmem : -t + 1 ∈ Ioi (1 : ℝ) := by simp; linarith
    have heq : h0 (-t + 1) = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
      simp only [h0, Set.indicator_of_mem hmem, abs_of_neg hlt]; ring_nf
    linarith [hnn (t + 1)]
  · have hmem : t + 1 ∈ Ioi (1 : ℝ) := by simp; linarith
    have heq : h0 (t + 1) = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
      simp only [h0, Set.indicator_of_mem hmem, abs_of_pos hgt]; ring_nf
    linarith [hnn (-t + 1)]

/-- Summability of `k ↦ (1 + |k|)^(-3/2)` over `ℤ`. -/
theorem summable_one_add_abs_int_rpow_neg_three_halves :
    Summable (fun k : ℤ ↦ (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
  classical
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ))) :=
    ((summable_nat_add_iff 1).mpr
      ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num))).congr fun n ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_comm, Real.rpow_neg (by positivity)]
  refine summable_of_sum_le (c := ∑' n : ℕ, 2 * (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)))
    (fun _ ↦ by positivity) (fun s ↦ ?_)
  let N : Finset ℕ := s.image Int.natAbs
  let pair : ℕ → Finset ℤ := fun n ↦ ({(n : ℤ), -(n : ℤ)} : Finset ℤ)
  have hsub : s ⊆ N.biUnion pair := by
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨k.natAbs, Finset.mem_image_of_mem _ hk, ?_⟩
    simp only [pair, Finset.mem_insert, Finset.mem_singleton]
    exact Int.natAbs_eq k
  have hbiUnion_le : ∀ M : Finset ℕ,
      ∑ k ∈ M.biUnion pair, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) ≤
        ∑ n ∈ M, ∑ k ∈ pair n, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | @insert a M ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun := Finset.sum_union_inter (s₁ := pair a) (s₂ := M.biUnion pair)
        (f := fun k : ℤ ↦ (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)))
      have hnn : 0 ≤ ∑ k ∈ pair a ∩ M.biUnion pair, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
  have hpair (n : ℕ) :
      ∑ k ∈ pair n, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) ≤
        2 * (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [pair]
    by_cases hn : (n : ℤ) = -(n : ℤ)
    · have hsing : ({(n : ℤ), -(n : ℤ)} : Finset ℤ) = {(n : ℤ)} := by
        ext k; simp only [Finset.mem_insert, Finset.mem_singleton, ← hn, or_self]
      rw [hsing, Finset.sum_singleton, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      linarith [show (0 : ℝ) ≤ (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) by positivity]
    · rw [Finset.sum_pair hn, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
      ring_nf; rfl
  calc ∑ k ∈ s, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ))
      ≤ ∑ k ∈ N.biUnion pair, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ n ∈ N, ∑ k ∈ pair n, (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) := hbiUnion_le N
    _ ≤ ∑ n ∈ N, 2 * (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) := Finset.sum_le_sum fun n _ ↦ hpair n
    _ ≤ ∑' n : ℕ, 2 * (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) :=
        (hnat.mul_left 2).sum_le_tsum N fun _ _ ↦ by positivity

/-- Decay `(log (k + 7))^2 / (k + 2)^2 → 0` as `k → ∞`. -/
theorem tendsto_log_sq_div_sq_zero :
    Tendsto (fun k : ℕ ↦ (Real.log ((k : ℝ) + 7)) ^ 2 / ((k : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ (64 : ℝ) * ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hcomp := hpow.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa using hcomp.const_mul (64 : ℝ)
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hlim
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog_le : Real.log ((k : ℝ) + 7) ≤ 4 * ((k : ℝ) + 7) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((k : ℝ) + 7) = 4 * Real.log (((k : ℝ) + 7) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow (by positivity)]; ring
    have h2 : Real.log (((k : ℝ) + 7) ^ (1 / 4 : ℝ)) ≤ ((k : ℝ) + 7) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith
  have hsq_le : (Real.log ((k : ℝ) + 7)) ^ 2 ≤ 16 * ((k : ℝ) + 7) ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ Real.log ((k : ℝ) + 7) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h1 := pow_le_pow_left₀ hnn hlog_le 2
    have h2 : (4 * ((k : ℝ) + 7) ^ (1 / 4 : ℝ)) ^ 2 = 16 * ((k : ℝ) + 7) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 7) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hcmp : ((k : ℝ) + 7) ^ (1 / 2 : ℝ) ≤ 4 * ((k : ℝ) + 2) ^ (3 / 2 : ℝ) := by
    have h1 : (k : ℝ) + 7 ≤ 4 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : ((k : ℝ) + 7) ^ (1 / 2 : ℝ) ≤ (4 * ((k : ℝ) + 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (4 * ((k : ℝ) + 2)) ^ (1 / 2 : ℝ) = 2 * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
    have h4 : ((k : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) + 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    linarith [show (0 : ℝ) ≤ ((k : ℝ) + 2) ^ (1 / 2 : ℝ) by positivity]
  have hdiv : ((k : ℝ) + 2) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) ^ 2 = ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((k : ℝ) + 2) 2, ← Real.rpow_sub hk2]; norm_num
  calc (Real.log ((k : ℝ) + 7)) ^ 2 / ((k : ℝ) + 2) ^ 2
      ≤ (64 * ((k : ℝ) + 2) ^ (3 / 2 : ℝ)) / ((k : ℝ) + 2) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
    _ = 64 * (((k : ℝ) + 2) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) ^ 2) := by ring
    _ = 64 * ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by rw [hdiv]

/-- Pigeonhole choice of a horizontal height `T ∈ [m + 1/4, m + 3/4]` avoiding a finite set `Z`
of complex points by at least `(4 (|Z| + 1))⁻¹` in imaginary part. -/
theorem exists_good_horizontal_height (m : ℤ) (Z : Finset ℂ) :
    ∃ T : ℝ, (m : ℝ) + 1 / 4 ≤ T ∧ T ≤ (m : ℝ) + 3 / 4 ∧
      ∀ ρ ∈ Z, 1 / (4 * ((Z.card : ℝ) + 1)) ≤ |ρ.im - T| := by
  classical
  set N : ℕ := Z.card
  set w : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hw_pos : 0 < w := by positivity
  let idx : ℂ → ℕ := fun ρ ↦ ⌊(ρ.im - ((m : ℝ) + 1 / 4)) / w⌋₊
  have hcard : (Z.image idx).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le (f := idx)).trans_lt (Nat.lt_succ_self N)
  obtain ⟨j, hj_mem, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hj_lt : j < N + 1 := Finset.mem_range.mp hj_mem
  set T : ℝ := (m : ℝ) + 1 / 4 + ((j : ℝ) + 1 / 2) * w
  have hj_le : (j : ℝ) + 1 / 2 ≤ (N : ℝ) + 1 := by
    have h1 : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hj_lt
    linarith
  have hT_lo : (m : ℝ) + 1 / 4 ≤ T := by
    dsimp only [T]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hT_hi : T ≤ (m : ℝ) + 3 / 4 := by
    have h1 : ((j : ℝ) + 1 / 2) * w ≤ ((N : ℝ) + 1) * w :=
      mul_le_mul_of_nonneg_right hj_le hw_pos.le
    have h2 : ((N : ℝ) + 1) * w = 1 / 2 := by dsimp only [w]; field_simp
    dsimp only [T]; linarith
  refine ⟨T, hT_lo, hT_hi, fun ρ hρ ↦ ?_⟩
  have hw_half : 1 / (4 * ((N : ℝ) + 1)) = w / 2 := by dsimp only [w]; field_simp; ring
  rw [hw_half]
  by_contra hlt; push Not at hlt
  have hb := abs_lt.mp hlt
  have hlo' : (j : ℝ) * w < ρ.im - ((m : ℝ) + 1 / 4) := by dsimp only [T] at hb; linarith
  have hhi' : ρ.im - ((m : ℝ) + 1 / 4) < ((j : ℝ) + 1) * w := by dsimp only [T] at hb; linarith
  have hdiv_lo : (j : ℝ) ≤ (ρ.im - ((m : ℝ) + 1 / 4)) / w := (le_div_iff₀ hw_pos).mpr hlo'.le
  have hdiv_hi : (ρ.im - ((m : ℝ) + 1 / 4)) / w < (j : ℝ) + 1 := (div_lt_iff₀ hw_pos).mpr hhi'
  have hdiv_nn : 0 ≤ (ρ.im - ((m : ℝ) + 1 / 4)) / w := (Nat.cast_nonneg j).trans hdiv_lo
  exact hj_not (Finset.mem_image.mpr ⟨ρ, hρ, (Nat.floor_eq_iff hdiv_nn).mpr ⟨hdiv_lo, hdiv_hi⟩⟩)

/-- Vanishing of horizontal contour-edge integrals `∫ σ in (-1/2)..2, G(σ + i T k) → 0` when
`‖G(σ + i T k)‖ ≤ C_H (log (k + 7))^2 * CF / (1 + |T k|)^2` with `k + 2 ≤ 1 + |T k|`. -/
theorem horiz_edge_tendsto_zero {G : ℂ → ℂ} {C_H CF : ℝ} (hCH : 0 < C_H) (hCF : 0 < CF)
    {T : ℕ → ℝ} (hT_ge : ∀ k : ℕ, (k : ℝ) + 2 ≤ 1 + |T k|)
    (hbd : ∀ k : ℕ, ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖G ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤
        (C_H * (Real.log ((k : ℝ) + 7)) ^ 2) * (CF / (1 + |T k|) ^ 2)) :
    Tendsto (fun k : ℕ ↦ ∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (T k : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using tendsto_log_sq_div_sq_zero.const_mul (5 / 2 * (C_H * CF)))
  have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) 2,
      ‖G ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤
        (C_H * CF) * ((Real.log ((k : ℝ) + 7)) ^ 2 / ((k : ℝ) + 2) ^ 2) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2)] at hσ
    have h1 := hbd k σ hσ.1.le hσ.2
    have h2 : CF / (1 + |T k|) ^ 2 ≤ CF / ((k : ℝ) + 2) ^ 2 :=
      div_le_div_of_nonneg_left hCF.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (hT_ge k) 2)
    calc ‖G ((σ : ℂ) + (T k : ℂ) * Complex.I)‖
        ≤ (C_H * (Real.log ((k : ℝ) + 7)) ^ 2) * (CF / ((k : ℝ) + 2) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (C_H * CF) * ((Real.log ((k : ℝ) + 7)) ^ 2 / ((k : ℝ) + 2) ^ 2) := by ring
  calc ‖∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (T k : ℂ) * Complex.I)‖
      ≤ ((C_H * CF) * ((Real.log ((k : ℝ) + 7)) ^ 2 / ((k : ℝ) + 2) ^ 2)) * |(2 : ℝ) - (-1 / 2)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = (5 / 2 * (C_H * CF)) * ((Real.log ((k : ℝ) + 7)) ^ 2 / ((k : ℝ) + 2) ^ 2) := by
        norm_num; ring

/-- Boundedness of the horizontal band `criticalHorizontalBand t T`. -/
theorem isBounded_criticalHorizontalBand (t T : ℝ) :
    Bornology.IsBounded (criticalHorizontalBand t T) := by
  refine ((isBounded_Icc (0 : ℝ) 1).reProdIm (isBounded_Icc (t - T) (t + T))).subset fun z hz ↦ ?_
  obtain ⟨h1, h2, h3⟩ := (mem_criticalHorizontalBand_iff t T z).mp hz
  have habs := abs_le.mp h3
  exact ⟨⟨h1.le, h2.le⟩, by linarith, by linarith⟩

/-- Residue of `(-logDeriv L) * F` at `z₀` when `L` is meromorphic of order `n` and `F` is
analytic at `z₀`. -/
theorem residue_neg_logDeriv_mul_analytic {L F : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hL : MeromorphicAt L z₀) (hn : meromorphicOrderAt L z₀ = (n : WithTop ℤ))
    (hF : AnalyticAt ℂ F z₀) :
    TauCeti.Contour.residue (fun z ↦ (-logDeriv L z) * F z) z₀ = -(n : ℂ) * F z₀ := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hL hn
  have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hL.logDeriv.neg.mul hF.meromorphicAt) ?_
  have hsub0 : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) :=
    (((continuous_sub_right z₀).tendsto z₀).mono_left nhdsWithin_le_nhds).trans (by simp)
  have h1 : Tendsto (fun z : ℂ ↦ -(n : ℂ) - (z - z₀) * logDeriv g z)
      (𝓝[≠] z₀) (𝓝 (-(n : ℂ))) := by
    simpa using tendsto_const_nhds.sub
      (hsub0.mul (hlogg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  refine (h1.mul (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hne
  have hzne : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [hz]; field_simp [hzne]; ring

/-- Triangle inequality for the difference of two multiset-mapped sums. -/
theorem norm_multiset_map_sub_sum_le {α : Type*} (m : Multiset α) (f g : α → ℂ) (C : ℝ)
    (hpt : ∀ x ∈ m, ‖f x - g x‖ ≤ C) :
    ‖(m.map f).sum - (m.map g).sum‖ ≤ (m.card : ℝ) * C := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have heq : (f a + (m.map f).sum) - (g a + (m.map g).sum) =
        (f a - g a) + ((m.map f).sum - (m.map g).sum) := by ring
    rw [heq]
    have htri := norm_add_le (f a - g a) ((m.map f).sum - (m.map g).sum)
    linarith [hpt a (by simp), ih fun x hx ↦ hpt x (by simp [hx])]

/-- Divisor-multiplicity sum over a finite set in `criticalHorizontalBand t 1` is at most
`zeroCount`. -/
theorem sum_divisor_toNat_le_zeroCount (d : AnalyticLFunctionData) (t : ℝ) (F : Finset ℂ)
    (hsub : ∀ ρ ∈ F, ρ ∈ criticalHorizontalBand t 1) :
    ∑ ρ ∈ F, ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ) ≤
      (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t 1) : ℝ) := by
  classical
  have hfin : (criticalHorizontalBand t 1 ∩
      Function.support (fun z ↦ (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := lFunction d)
        (isBounded_criticalHorizontalBand t 1) (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin, Nat.cast_sum,
    ← Finset.sum_filter_of_ne
      (p := fun z ↦ (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat ≠ 0)
      (fun _ _ hne ↦ by exact_mod_cast hne)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ ?_)
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  obtain ⟨hρF, hne⟩ := Finset.mem_filter.mp hρ
  exact hfin.mem_toFinset.mpr ⟨hsub ρ hρF, hne⟩

/-- Uniform horizontal logarithmic-derivative bound for `d.gammaFactor` on
`-1/2 ≤ Re s ≤ 2` and `|Im s| ≥ 1`, obtained by shifting `s ↦ s + 2` via the digamma recurrence. -/
theorem exists_norm_logDeriv_gammaFactor_horizontal :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData),
      (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) → (∀ ν ∈ d.gammaC, ν = 0) →
      ∀ {s : ℂ}, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
        ‖logDeriv d.gammaFactor s‖ ≤ C * (d.degree : ℝ) * Real.log (|s.im| + 3) := by
  obtain ⟨Cγ, hCγ_pos, hγ_all⟩ := norm_logDeriv_gammaFactor_le
  refine ⟨Cγ + 1, by positivity, fun d hR hC {s} hlo hhi him ↦ ?_⟩
  have h1t : (1 : ℝ) ≤ Real.log (|s.im| + 3) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9, abs_nonneg s.im]))
  by_cases hhalf : 1 / 2 ≤ s.re
  · have h1 := (hγ_all d hR hC).1 s hhalf (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) d.degree]
  · push Not at hhalf
    have hs0 : s ≠ 0 := fun h0 ↦ by subst h0; norm_num at him
    have hinv_le (k : ℝ) : ‖(s + (k : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
      have himk : (s + (k : ℂ)).im = s.im := by simp
      exact (himk ▸ him).trans (Complex.abs_im_le_norm (s + (k : ℂ)))
    have hR_shift (μ : ℂ) (hμ : μ = 0 ∨ μ = 1) :
        ‖logDeriv Complex.Gammaℝ (s + μ) - logDeriv Complex.Gammaℝ (s + 2 + μ)‖ ≤ 1 := by
      have hμim : μ.im = 0 := by rcases hμ with rfl | rfl <;> simp
      set z : ℂ := s + μ
      have hz_np : ∀ n : ℕ, z ≠ -(2 * (n : ℂ)) := fun n hn ↦ by
        have h1 : s.im = 0 := by simpa [z, hμim] using congrArg Complex.im hn
        rw [h1] at him; norm_num at him
      have hz2_np : ∀ n : ℕ, z + 2 ≠ -(2 * (n : ℂ)) := fun n hn ↦ by
        have h1 : s.im = 0 := by simpa [z, hμim] using congrArg Complex.im hn
        rw [h1] at him; norm_num at him
      have hrec := Complex.digamma_apply_add_one (z / 2) fun m hm ↦
        hz_np m (by linear_combination 2 * hm)
      rw [show z / 2 + 1 = (z + 2) / 2 by ring] at hrec
      have heq : logDeriv Complex.Gammaℝ z - logDeriv Complex.Gammaℝ (z + 2) = -z⁻¹ := by
        rw [Complex.logDeriv_Gammaℝ hz_np, Complex.logDeriv_Gammaℝ hz2_np, hrec, inv_div]; ring
      rw [show s + 2 + μ = z + 2 by dsimp only [z]; ring, heq, norm_neg]
      rcases hμ with rfl | rfl
      · simpa [z] using hinv_le 0
      · simpa [z] using hinv_le 1
    have hC_shift : ‖logDeriv Complex.Gammaℂ s - logDeriv Complex.Gammaℂ (s + 2)‖ ≤ 2 := by
      have hnp (k : ℝ) : ∀ n : ℕ, s + (k : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
        have h1 : s.im = 0 := by simpa using congrArg Complex.im hn
        rw [h1] at him; norm_num at him
      have hnp0 : ∀ n : ℕ, s ≠ -(n : ℂ) := by simpa using hnp 0
      have hnp1 : ∀ n : ℕ, s + 1 ≠ -(n : ℂ) := by simpa using hnp 1
      have hnp2 : ∀ n : ℕ, s + 2 ≠ -(n : ℂ) := by simpa using hnp 2
      have hr1 := Complex.digamma_apply_add_one s hnp0
      have hr2 := Complex.digamma_apply_add_one (s + 1) hnp1
      rw [show s + 1 + 1 = s + 2 by ring] at hr2
      have heq : logDeriv Complex.Gammaℂ s - logDeriv Complex.Gammaℂ (s + 2) =
          -s⁻¹ - (s + 1)⁻¹ := by
        rw [Complex.logDeriv_Gammaℂ hnp0, Complex.logDeriv_Gammaℂ hnp2, hr2, hr1]; ring
      rw [heq]
      have h1 : ‖-s⁻¹‖ ≤ 1 := by rw [norm_neg]; simpa using hinv_le 0
      have h2 : ‖(s + 1)⁻¹‖ ≤ 1 := by simpa using hinv_le 1
      exact (norm_sub_le _ _).trans (by linarith)
    have hR_diff := norm_multiset_map_sub_sum_le d.gammaR
      (fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)) (fun μ ↦ logDeriv Complex.Gammaℝ (s + 2 + μ)) 1
      (fun μ hμ ↦ hR_shift μ (hR μ hμ))
    have hC_diff := norm_multiset_map_sub_sum_le d.gammaC
      (fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)) (fun ν ↦ logDeriv Complex.Gammaℂ (s + 2 + ν)) 2
      (fun ν hν ↦ by rw [hC ν hν, add_zero, add_zero]; exact hC_shift)
    have hs2_bd := (hγ_all d hR hC).1 (s + 2) (by simp; linarith) (by simp; linarith)
    rw [show (s + 2).im = s.im by simp] at hs2_bd
    have hdiff_tot :
        ‖logDeriv d.gammaFactor s - logDeriv d.gammaFactor (s + 2)‖ ≤ (d.degree : ℝ) := by
      rw [logDeriv_gammaFactor_eq_sum (gammaFactor_ne_zero_of_neg_half_le_re hR hC hlo hs0),
        logDeriv_gammaFactor_eq_sum (gammaFactor_ne_zero_of_re_pos hR hC (by simp; linarith))]
      have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
        rw [AnalyticLFunctionData.degree_def]; push_cast; rfl
      have heq : ((d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum +
          (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum) -
        ((d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + 2 + μ)).sum +
          (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + 2 + ν)).sum) =
        ((d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum -
          (d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + 2 + μ)).sum) +
        ((d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum -
          (d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + 2 + ν)).sum) := by ring
      rw [heq, hdeg]
      exact (norm_add_le _ _).trans (by linarith)
    have htri := norm_add_le (logDeriv d.gammaFactor s - logDeriv d.gammaFactor (s + 2))
      (logDeriv d.gammaFactor (s + 2))
    rw [sub_add_cancel] at htri
    nlinarith [Nat.cast_nonneg (α := ℝ) d.degree]

end TauCeti.LFunctions
