/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ExpDecaySchwartz
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4
public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.WeightedSpace
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Euler Differential Operators and Weighted $L^2(dt/t)$ Seminorms on `ExpDecaySchwartz`

Develops Euler differential operators $(t \partial_t)^m$ on `ExpDecaySchwartz I`, weighted
$L^2(\mathbb{R}_{>0}, dt/t)$ seminorms `l2DecaySeminorm` and `l2LogDecaySeminorm` on
`ExpDecaySchwartz Set.univ`, the 1D $L^\infty$–$L^2$ Sobolev inequality on `𝓢(ℝ, ℂ)`, and
topological equivalence (`WithSeminorms`, convergence, boundedness) with
`ExpDecaySchwartz.seminorm` together with a concrete Gaussian non-vacuity witness.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal Real SchwartzMap Uniformity

/-! ### One-dimensional $L^\infty$–$L^2$ Sobolev inequality on `𝓢(ℝ, ℂ)` -/

namespace SchwartzMap

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma abs_re_mul_add_im_mul_le (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, complex_norm_sq_eq, complex_norm_sq_eq]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg z) (norm_nonneg w)))

private lemma hasDerivAt_norm_sq_schwartz (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ‖g t‖ ^ 2)
      (2 * ((g x).re * (deriv g x).re + (g x).im * (deriv g x).im)) x := by
  have hg := g.differentiableAt (x := x).hasDerivAt
  have hre : HasDerivAt (fun t : ℝ ↦ (g t).re) (deriv g x).re x := by
    simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt
  have him : HasDerivAt (fun t : ℝ ↦ (g t).im) (deriv g x).im x := by
    simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp x hg.hasFDerivAt).hasDerivAt
  rw [show (fun t : ℝ ↦ ‖g t‖ ^ 2) = fun t ↦ (g t).re ^ 2 + (g t).im ^ 2 from
    funext fun t ↦ complex_norm_sq_eq (g t)]
  convert (hre.pow 2).add (him.pow 2) using 1; ring

private lemma integrable_norm_sq_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) volume := by
  simpa using g.integrable_norm_pow_mul_norm_sq (μ := volume) 0

private lemma integrable_norm_deriv_sq_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ ‖deriv g x‖ ^ 2) volume := by
  rw [show (fun x : ℝ ↦ ‖deriv g x‖ ^ 2) = fun x ↦ ‖(SchwartzMap.derivCLM ℂ ℂ g) x‖ ^ 2 from
    funext fun x ↦ by rw [SchwartzMap.derivCLM_apply]]
  exact integrable_norm_sq_schwartz (SchwartzMap.derivCLM ℂ ℂ g)

private lemma integrable_norm_mul_deriv_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ ‖g x‖ * ‖deriv g x‖) volume := by
  have hdom := ((integrable_norm_sq_schwartz g).add
    (integrable_norm_deriv_sq_schwartz g)).div_const 2
  have hcont : Continuous (fun x : ℝ ↦ ‖g x‖ * ‖deriv g x‖) :=
    g.continuous.norm.mul ((g.smooth ⊤).continuous_deriv (by simp)).norm
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Pi.add_apply]
  nlinarith [sq_nonneg (‖g x‖ - ‖deriv g x‖)]

private lemma tendsto_norm_sq_atBot_zero (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun a : ℝ ↦ ‖g a‖ ^ 2) atBot (𝓝 0) := by
  let C := SchwartzMap.seminorm ℂ 1 0 g
  have ht : Tendsto (fun a : ℝ ↦ C / (-a)) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop)
  have hg : Tendsto (g : ℝ → ℂ) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with a ha
    have h1 := g.le_seminorm ℂ 1 0 a
    rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_neg ha] at h1
    rw [le_div_iff₀ (neg_pos.mpr ha), mul_comm]; exact h1
  simpa using (hg.norm).pow 2

private lemma tendsto_norm_sq_atTop_zero (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun b : ℝ ↦ ‖g b‖ ^ 2) atTop (𝓝 0) := by
  let C := SchwartzMap.seminorm ℂ 1 0 g
  have ht : Tendsto (fun b : ℝ ↦ C / b) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
  have hg : Tendsto (g : ℝ → ℂ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with b hb
    have h1 := g.le_seminorm ℂ 1 0 b
    rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hb] at h1
    rw [le_div_iff₀ hb, mul_comm]; exact h1
  simpa using (hg.norm).pow 2

private lemma integral_mul_le_sqrt_mul_sqrt {f h : ℝ → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) volume) (hh : Integrable (fun x ↦ h x ^ 2) volume)
    (hfh : Integrable (fun x ↦ f x * h x) volume) (hf_nn : ∀ x, 0 ≤ f x) (hh_nn : ∀ x, 0 ≤ h x) :
    ∫ x, f x * h x ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, h x ^ 2) := by
  set A := ∫ x, f x ^ 2; set B := ∫ x, f x * h x; set C := ∫ x, h x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hh_nn x)
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (h x)
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnn : (0 : ℝ) ≤ ∫ x, (f x ^ 2 - 2 * t * (f x * h x) + t ^ 2 * h x ^ 2) :=
      integral_nonneg fun x ↦ show 0 ≤ _ by nlinarith [sq_nonneg (f x - t * h x)]
    rw [integral_add (f := fun x ↦ f x ^ 2 - 2 * t * (f x * h x)) (g := fun x ↦ t ^ 2 * h x ^ 2)
      (hf.sub (hfh.const_mul (2 * t))) (hh.const_mul (t ^ 2)),
      integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ 2 * t * (f x * h x))
      hf (hfh.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · rw [← hC0] at hquad
      have hB0 : B = 0 := by
        by_contra hne
        have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
        have ht := hquad ((A + 1) / (2 * B))
        rw [show 2 * ((A + 1) / (2 * B)) * B = A + 1 by field_simp [hBp.ne']] at ht; linarith
      rw [hB0, ← hC0]; norm_num
    · have hmin := hquad (B / C)
      rw [show A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C by
        field_simp [hCpos.ne']; ring, sub_nonneg, div_le_iff₀ hCpos] at hmin
      exact hmin
  rw [← Real.sqrt_mul hA]; exact Real.le_sqrt_of_sq_le hsq

/-- Sharp 1D $L^\infty$–$L^2$ Sobolev bound via $L^1$ derivative pairing on `𝓢(ℝ, ℂ)`. -/
theorem norm_sq_le_integral_norm_mul_deriv (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖g u‖ ^ 2 ≤ ∫ v : ℝ, ‖g v‖ * ‖deriv g v‖ := by
  let h' : ℝ → ℝ := fun x ↦ 2 * ((g x).re * (deriv g x).re + (g x).im * (deriv g x).im)
  have hcd : Continuous (fun x : ℝ ↦ deriv (g : ℝ → ℂ) x) :=
    (g.smooth ⊤).continuous_deriv (by simp)
  have hh'_cont : Continuous h' := continuous_const.mul
    (((Complex.continuous_re.comp g.continuous).mul (Complex.continuous_re.comp hcd)).add
      ((Complex.continuous_im.comp g.continuous).mul (Complex.continuous_im.comp hcd)))
  have h2c : Continuous (fun x ↦ 2 * (‖g x‖ * ‖deriv g x‖)) :=
    continuous_const.mul (g.continuous.norm.mul hcd.norm)
  have hpt (x : ℝ) : |h' x| ≤ 2 * (‖g x‖ * ‖deriv g x‖) := by
    dsimp only [h']; rw [abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_re_mul_add_im_mul_le (g x) (deriv g x)) (by norm_num)
  have hint := integrable_norm_mul_deriv_schwartz g
  have hleft (a : ℝ) (hau : a ≤ u) :
      ‖g u‖ ^ 2 - ‖g a‖ ^ 2 ≤ 2 * ∫ x in Set.Iic u, ‖g x‖ * ‖deriv g x‖ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_norm_sq_schwartz g x) (hh'_cont.intervalIntegrable a u)
    have h1 : ∫ x in a..u, h' x ≤ ∫ x in a..u, 2 * (‖g x‖ * ‖deriv g x‖) :=
      intervalIntegral.integral_mono_on hau (hh'_cont.intervalIntegrable a u)
        (h2c.intervalIntegrable a u) fun x _ ↦ (le_abs_self _).trans (hpt x)
    have h2 : ∫ x in a..u, 2 * (‖g x‖ * ‖deriv g x‖) ≤
        ∫ x in Set.Iic u, 2 * (‖g x‖ * ‖deriv g x‖) := by
      rw [intervalIntegral.integral_of_le hau]
      exact setIntegral_mono_set (hint.const_mul 2).integrableOn
        (.of_forall fun _ ↦ by positivity) Set.Ioc_subset_Iic_self.eventuallySubset
    rw [← hftc]; linarith [integral_const_mul (2 : ℝ) (fun x ↦ ‖g x‖ * ‖deriv g x‖)
      (μ := volume.restrict (Set.Iic u))]
  have hright (b : ℝ) (hub : u ≤ b) :
      ‖g u‖ ^ 2 - ‖g b‖ ^ 2 ≤ 2 * ∫ x in Set.Ioi u, ‖g x‖ * ‖deriv g x‖ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_norm_sq_schwartz g x) (hh'_cont.intervalIntegrable u b)
    have h1 : -∫ x in u..b, h' x ≤ ∫ x in u..b, 2 * (‖g x‖ * ‖deriv g x‖) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hub (hh'_cont.neg.intervalIntegrable u b)
        (h2c.intervalIntegrable u b) fun x _ ↦ (neg_le_abs _).trans (hpt x)
    have h2 : ∫ x in u..b, 2 * (‖g x‖ * ‖deriv g x‖) ≤
        ∫ x in Set.Ioi u, 2 * (‖g x‖ * ‖deriv g x‖) := by
      rw [intervalIntegral.integral_of_le hub]
      exact setIntegral_mono_set (hint.const_mul 2).integrableOn
        (.of_forall fun _ ↦ by positivity) Set.Ioc_subset_Ioi_self.eventuallySubset
    rw [show ‖g u‖ ^ 2 - ‖g b‖ ^ 2 = -∫ x in u..b, h' x by linarith]
    linarith [integral_const_mul (2 : ℝ) (fun x ↦ ‖g x‖ * ‖deriv g x‖)
      (μ := volume.restrict (Set.Ioi u))]
  have hIic : ‖g u‖ ^ 2 ≤ 2 * ∫ x in Set.Iic u, ‖g x‖ * ‖deriv g x‖ :=
    le_of_tendsto (by simpa using tendsto_const_nhds.sub (tendsto_norm_sq_atBot_zero g))
      (Filter.eventually_atBot.2 ⟨u, hleft⟩)
  have hIoi : ‖g u‖ ^ 2 ≤ 2 * ∫ x in Set.Ioi u, ‖g x‖ * ‖deriv g x‖ :=
    le_of_tendsto (by simpa using tendsto_const_nhds.sub (tendsto_norm_sq_atTop_zero g))
      (Filter.eventually_atTop.2 ⟨u, hright⟩)
  have hsplit := integral_add_compl (s := Set.Iic u) measurableSet_Iic hint
  rw [Set.compl_Iic] at hsplit; linarith

/-- 1D $L^\infty$–$L^2$ Sobolev inequality for `g : 𝓢(ℝ, ℂ)` in square-root form. -/
theorem norm_sq_le_sqrt_integral_mul_deriv (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖g u‖ ^ 2 ≤ Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2) * Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2) :=
  (norm_sq_le_integral_norm_mul_deriv g u).trans (integral_mul_le_sqrt_mul_sqrt
    (integrable_norm_sq_schwartz g) (integrable_norm_deriv_sq_schwartz g)
    (integrable_norm_mul_deriv_schwartz g) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))

/-- 1D $L^\infty$–$L^2$ Sobolev inequality for `g : 𝓢(ℝ, ℂ)` with `rpow (1 / 2)`. -/
theorem norm_sq_le_two_mul_rpow_integral (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖g u‖ ^ 2 ≤
      2 * (∫ v : ℝ, ‖g v‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ v : ℝ, ‖deriv g v‖ ^ 2) ^ (1 / 2 : ℝ) := by
  simp only [← Real.sqrt_eq_rpow]
  have h := norm_sq_le_sqrt_integral_mul_deriv g u
  nlinarith [mul_nonneg (Real.sqrt_nonneg (∫ v : ℝ, ‖g v‖ ^ 2))
    (Real.sqrt_nonneg (∫ v : ℝ, ‖deriv g v‖ ^ 2))]

/-- Additive 1D $L^\infty$–$L^2$ Sobolev inequality `‖g u‖^2 ≤ ‖g‖_2^2 + ‖g'‖_2^2`. -/
theorem norm_sq_le_integral_add_deriv (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖g u‖ ^ 2 ≤ (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, ‖deriv g v‖ ^ 2 := by
  have h := norm_sq_le_sqrt_integral_mul_deriv g u
  have hA : 0 ≤ ∫ v : ℝ, ‖g v‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ v : ℝ, ‖deriv g v‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs : Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2) * Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2) ≤
      ((∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, ‖deriv g v‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2) - Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2)),
      Real.sq_sqrt hA, Real.sq_sqrt hB]
  exact h.trans (hcs.trans (half_le_self (add_nonneg hA hB)))

/-- Linearized 1D Sobolev sup bound `‖g u‖ ≤ ‖g‖_2 + ‖g'‖_2` for `g : 𝓢(ℝ, ℂ)`. -/
theorem norm_le_sqrt_integral_add_sqrt_deriv (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖g u‖ ≤ Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2) + Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2) := by
  have h := norm_sq_le_sqrt_integral_mul_deriv g u
  set A := Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2); set B := Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _; have hB : 0 ≤ B := Real.sqrt_nonneg _
  exact le_of_sq_le_sq (by nlinarith [mul_nonneg hA hB]) (add_nonneg hA hB)

end SchwartzMap

/-! ### Zero-extension on `ℝ` and coordinate bridges -/

namespace HarmonicAnalysis.SchwartzBruhat

section RPosExtendZero

/-- Extend a function `f : ℝ≥0ˣ → ℂ` to all of `ℝ` by setting it to `0` on `(-∞, 0]`. -/
def rPosExtendZero (f : ℝ≥0ˣ → ℂ) (t : ℝ) : ℂ :=
  if ht : 0 < t then f (Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne')) else 0

theorem rPosExtendZero_def (f : ℝ≥0ˣ → ℂ) (t : ℝ) : rPosExtendZero f t =
    if ht : 0 < t then f (Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne')) else 0 := by rfl

@[simp] theorem rPosExtendZero_of_nonpos (f : ℝ≥0ˣ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    rPosExtendZero f t = 0 := by simp [rPosExtendZero_def, not_lt.mpr ht]

theorem rPosExtendZero_pos (f : ℝ≥0ˣ → ℂ) {t : ℝ} (ht : 0 < t) : rPosExtendZero f t =
    f (Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne')) := by simp [rPosExtendZero_def, ht]

@[simp] theorem rPosExtendZero_coe (f : ℝ≥0ˣ → ℂ) (t : ℝ≥0ˣ) :
    rPosExtendZero f ((t : ℝ≥0) : ℝ) = f t := by
  rw [rPosExtendZero_pos f (NNReal.coe_pos.mpr t.ne_zero.bot_lt)]; congr 1; ext; rfl

@[simp] theorem rPosExtendZero_expPosReal (f : ℝ≥0ˣ → ℂ) (u : ℝ) :
    rPosExtendZero f (Real.exp u) = f (expPosReal u) := by
  rw [← expPosReal_coe u, rPosExtendZero_coe]

@[simp] theorem rPosExtendZero_zero (t : ℝ) : rPosExtendZero (0 : ℝ≥0ˣ → ℂ) t = 0 := by
  by_cases ht : 0 < t <;> simp [rPosExtendZero_def, ht]

@[simp] theorem rPosExtendZero_add (f g : ℝ≥0ˣ → ℂ) (t : ℝ) :
    rPosExtendZero (f + g) t = rPosExtendZero f t + rPosExtendZero g t := by
  by_cases ht : 0 < t <;> simp [rPosExtendZero_def, ht]

@[simp] theorem rPosExtendZero_neg (f : ℝ≥0ˣ → ℂ) (t : ℝ) :
    rPosExtendZero (-f) t = -rPosExtendZero f t := by
  by_cases ht : 0 < t <;> simp [rPosExtendZero_def, ht]

@[simp] theorem rPosExtendZero_sub (f g : ℝ≥0ˣ → ℂ) (t : ℝ) :
    rPosExtendZero (f - g) t = rPosExtendZero f t - rPosExtendZero g t := by
  by_cases ht : 0 < t <;> simp [rPosExtendZero_def, ht]

@[simp] theorem rPosExtendZero_smul (c : ℂ) (f : ℝ≥0ˣ → ℂ) (t : ℝ) :
    rPosExtendZero (c • f) t = c * rPosExtendZero f t := by
  by_cases ht : 0 < t <;> simp [rPosExtendZero_def, ht]

theorem rPosExtendZero_eq_comp_log_on_Ioi (f : ℝ≥0ˣ → ℂ) {t : ℝ} (ht : 0 < t) :
    rPosExtendZero f t = f (expPosReal (Real.log t)) := by
  rw [rPosExtendZero_pos f ht]; congr 1; ext; exact (Real.exp_log ht).symm

end RPosExtendZero

private lemma contDiff_ofReal_exp_mul' (a : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_ofReal_exp_mul' (r : ℝ) (n : ℕ) :
    iteratedDeriv n (fun v : ℝ ↦ (Real.exp (r * v) : ℂ)) =
      fun v : ℝ ↦ (r : ℂ) ^ n * (Real.exp (r * v) : ℂ) := by
  induction n with
  | zero => ext v; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext v
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (r * x)) (Real.exp (r * v) * r) v := by
      simpa using ((hasDerivAt_id v).const_mul r).exp
    rw [(h1.ofReal_comp.const_mul ((r : ℂ) ^ n)).deriv]; push_cast; ring

private lemma contDiff_iteratedDeriv_of_infty {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma iteratedDeriv_comp_iteratedDeriv {f : ℝ → ℂ} (n m : ℕ) :
    iteratedDeriv n (iteratedDeriv m f) = iteratedDeriv (n + m) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma expOneParam_rPos_eq (u : ℝ) :
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam u = expPosReal u := by
  ext
  change PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.normReal
    (PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam u) = Real.exp u
  rw [PaperLib.LocallyConvex.ModulatedGroup.normReal_expOneParam]

/-! ### Euler differential operators $(t \partial_t)^m$ on `ExpDecaySchwartz I` -/

namespace ExpDecaySchwartz

section EulerDeriv

variable {I : Set ℝ}

/-- View `f : ExpDecaySchwartz I` as a smooth function on `ℝ≥0ˣ` (`SmoothFun ℝ≥0ˣ`). -/
def toSmoothFun : ExpDecaySchwartz I →ₗ[ℂ] _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ where
  toFun f :=
    ⟨f, by
      have heq : (f : ℝ≥0ˣ → ℂ) = fun t : ℝ≥0ˣ ↦ (fun u : ℝ ↦ f (expPosReal u))
          (PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm t) := by
        ext t; simp [expPosReal_log]
      rw [heq]
      exact (_root_.SchwartzBruhat.smoothFunOfLogNorm
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits f.smooth').isSmooth'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toSmoothFun_apply (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    toSmoothFun f t = f t := by rfl

private lemma eulerDeriv_exp_weighted_eq (m : ℕ) (f : ExpDecaySchwartz I) (a : I) (v : ℝ) :
    (Real.exp (a.1 * v) : ℂ) * iteratedDeriv m (fun w ↦ f (expPosReal w)) v =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-a.1 : ℂ) ^ j * iteratedDeriv (m - j) (weightSchwartz a f) v := by
  have heq : (fun w : ℝ ↦ f (expPosReal w)) =
      (fun w : ℝ ↦ (Real.exp (-a.1 * w) : ℂ)) * (weightSchwartz a f : ℝ → ℂ) := by
    ext w
    simp only [Pi.mul_apply, weightSchwartz_apply, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [heq, iteratedDeriv_mul ((contDiff_ofReal_exp_mul' (-a.1)).contDiffAt.of_le (by simp))
    (((weightSchwartz a f).smooth ⊤).contDiffAt.of_le (by simp)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_ofReal_exp_mul']; dsimp only; simp only [Complex.ofReal_neg]
  have hcan : (Real.exp (a.1 * v) : ℂ) * (Real.exp (-a.1 * v) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  calc (Real.exp (a.1 * v) : ℂ) * ((m.choose j : ℂ) * ((-a.1 : ℂ) ^ j *
          (Real.exp (-a.1 * v) : ℂ)) * iteratedDeriv (m - j) (weightSchwartz a f) v)
      = (m.choose j : ℂ) * (-a.1 : ℂ) ^ j * ((Real.exp (a.1 * v) : ℂ) *
          (Real.exp (-a.1 * v) : ℂ)) * iteratedDeriv (m - j) (weightSchwartz a f) v := by ring
    _ = _ := by rw [hcan, mul_one]

private lemma iteratedDeriv_eulerDeriv_exp_weighted (m n : ℕ) (f : ExpDecaySchwartz I)
    (a : I) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) *
        iteratedDeriv m (fun w ↦ f (expPosReal w)) v) u =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-a.1 : ℂ) ^ j *
        iteratedDeriv (n + (m - j)) (weightSchwartz a f) u := by
  rw [show (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) * iteratedDeriv m (fun w ↦ f (expPosReal w)) v) =
      fun v ↦ ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-a.1 : ℂ) ^ j * iteratedDeriv (m - j) (weightSchwartz a f) v from
    funext (eulerDeriv_exp_weighted_eq m f a), iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_iteratedDeriv]
  · exact fun j _ ↦ (contDiff_const.mul (contDiff_iteratedDeriv_of_infty
      ((weightSchwartz a f).smooth ⊤) (m - j))).contDiffAt.of_le (by simp)

private lemma eulerDeriv_seminorm_bound (m : ℕ) (f : ExpDecaySchwartz I) (a : I) (k n : ℕ)
    (u : ℝ) :
    ‖u‖ ^ k * ‖iteratedDeriv n (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) *
        iteratedDeriv m (fun w ↦ f (expPosReal w)) v) u‖ ≤
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * |a.1| ^ j * seminorm a k (n + (m - j)) f := by
  rw [iteratedDeriv_eulerDeriv_exp_weighted]
  calc ‖u‖ ^ k * ‖∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (-a.1 : ℂ) ^ j * iteratedDeriv (n + (m - j)) (weightSchwartz a f) u‖
      ≤ ‖u‖ ^ k * ∑ j ∈ Finset.range (m + 1), ‖(m.choose j : ℂ) * (-a.1 : ℂ) ^ j *
            iteratedDeriv (n + (m - j)) (weightSchwartz a f) u‖ := by
          gcongr; exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |a.1| ^ j *
          (‖u‖ ^ k * ‖iteratedDeriv (n + (m - j)) (weightSchwartz a f) u‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, Complex.norm_real,
          Real.norm_eq_abs]; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (le_seminorm a k (n + (m - j)) f u) (by positivity)

/-- The `m`-th Euler differential operator `(t ∂_t)^m` as a `ℂ`-linear map on
`ExpDecaySchwartz I`. -/
def eulerDerivLM (m : ℕ) : ExpDecaySchwartz I →ₗ[ℂ] ExpDecaySchwartz I where
  toFun f :=
    { toFun := fun t ↦ iteratedDeriv m (fun v ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ))
      smooth' := by
        rw [show (fun u : ℝ ↦ iteratedDeriv m (fun v ↦ f (expPosReal v))
            (Real.log ((expPosReal u : ℝ≥0) : ℝ))) =
          iteratedDeriv m (fun v ↦ f (expPosReal v)) from by ext u; simp]
        exact contDiff_iteratedDeriv_of_infty f.smooth' m
      decay' := fun a ha k n ↦ ⟨_, fun u ↦ by
        simpa [log_expPosReal] using eulerDeriv_seminorm_bound m f ⟨a, ha⟩ k n u⟩ }
  map_add' f₁ f₂ := by
    ext t
    change iteratedDeriv m (fun v ↦ f₁ (expPosReal v) + f₂ (expPosReal v))
        (Real.log ((t : ℝ≥0) : ℝ)) =
      iteratedDeriv m (fun v ↦ f₁ (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ)) +
        iteratedDeriv m (fun v ↦ f₂ (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ))
    exact iteratedDeriv_add (f₁.smooth'.contDiffAt.of_le (by simp))
      (f₂.smooth'.contDiffAt.of_le (by simp))
  map_smul' c f := by
    ext t
    change iteratedDeriv m (fun v ↦ c * f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ)) =
      c * iteratedDeriv m (fun v ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ))
    rw [iteratedDeriv_const_mul_field]

theorem eulerDerivLM_apply (m : ℕ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : eulerDerivLM m f t =
    iteratedDeriv m (fun v : ℝ ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ)) := by rfl

@[simp] theorem eulerDerivLM_expPosReal (m : ℕ) (f : ExpDecaySchwartz I) (u : ℝ) :
    eulerDerivLM m f (expPosReal u) = iteratedDeriv m (fun v : ℝ ↦ f (expPosReal v)) u := by
  rw [eulerDerivLM_apply, log_expPosReal]

/-- The `m`-th Euler differential operator `(t ∂_t)^m` as a continuous `ℂ`-linear map on
`ExpDecaySchwartz I`. -/
def eulerDerivCLM (m : ℕ) : ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz I where
  toLinearMap := eulerDerivLM m
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms I) (withSeminorms I)
      (eulerDerivLM m) fun ⟨a, k, n⟩ ↦ ?_
    classical
    let s : Finset (I × ℕ × ℕ) := (Finset.range (m + 1)).image fun j ↦ (a, k, n + (m - j))
    let C : ℝ≥0 := ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |a.1| ^ j,
      Finset.sum_nonneg fun _ _ ↦ by positivity⟩
    refine ⟨s, C, fun f ↦ seminorm_le_bound a k n (eulerDerivLM m f)
      (mul_nonneg C.2 (apply_nonneg (s.sup (seminormFamily I)) f)) fun u ↦ ?_⟩
    calc ‖u‖ ^ k * ‖iteratedDeriv n (fun v ↦ (Real.exp (a.1 * v) : ℂ) *
            eulerDerivLM m f (expPosReal v)) u‖
        = ‖u‖ ^ k * ‖iteratedDeriv n (fun v ↦ (Real.exp (a.1 * v) : ℂ) *
            iteratedDeriv m (fun w ↦ f (expPosReal w)) v) u‖ := by
          simp only [eulerDerivLM_expPosReal]
      _ ≤ ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * |a.1| ^ j * seminorm a k (n + (m - j)) f :=
          eulerDeriv_seminorm_bound m f a k n u
      _ ≤ ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * |a.1| ^ j * (s.sup (seminormFamily I)) f := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmem : (a, k, n + (m - j)) ∈ s := Finset.mem_image.mpr ⟨j, hj, rfl⟩
          exact Seminorm.le_finset_sup_apply (p := seminormFamily I) (x := f) hmem
      _ = (C : ℝ) * (s.sup (seminormFamily I)) f := by rw [← Finset.sum_mul]; rfl

theorem eulerDerivCLM_apply (m : ℕ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : eulerDerivCLM m f t =
    iteratedDeriv m (fun v : ℝ ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ)) := by rfl

@[simp] theorem eulerDerivCLM_expPosReal (m : ℕ) (f : ExpDecaySchwartz I) (u : ℝ) :
    eulerDerivCLM m f (expPosReal u) = iteratedDeriv m (fun v : ℝ ↦ f (expPosReal v)) u := by
  rw [eulerDerivCLM_apply, log_expPosReal]

@[simp] theorem eulerDerivCLM_zero :
    (eulerDerivCLM 0 : ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz I) =
      ContinuousLinearMap.id ℂ (ExpDecaySchwartz I) := by
  ext f t
  rw [eulerDerivCLM_apply, iteratedDeriv_zero, ContinuousLinearMap.id_apply, expPosReal_log]

theorem eulerDerivCLM_add (m₁ m₂ : ℕ) :
    (eulerDerivCLM m₁ : ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz I).comp (eulerDerivCLM m₂) =
      eulerDerivCLM (m₁ + m₂) := by
  ext f t
  change iteratedDeriv m₁ (fun v ↦ eulerDerivCLM m₂ f (expPosReal v))
      (Real.log ((t : ℝ≥0) : ℝ)) =
    iteratedDeriv (m₁ + m₂) (fun v ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ))
  simp_rw [eulerDerivCLM_expPosReal, iteratedDeriv_comp_iteratedDeriv]

theorem eulerDerivCLM_comp_apply (m₁ m₂ : ℕ) (f : ExpDecaySchwartz I) :
    eulerDerivCLM m₁ (eulerDerivCLM m₂ f) = eulerDerivCLM (m₁ + m₂) f :=
  ContinuousLinearMap.ext_iff.mp (eulerDerivCLM_add m₁ m₂) f

/-- Classical calculus expression for `(t ∂_t) f` via `deriv (rPosExtendZero f)`. -/
theorem eulerDerivCLM_one_apply (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) : eulerDerivCLM 1 f t =
    (((t : ℝ≥0) : ℝ) : ℂ) * deriv (rPosExtendZero f) ((t : ℝ≥0) : ℝ) := by
  set x : ℝ := ((t : ℝ≥0) : ℝ)
  have hx : 0 < x := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have hev : rPosExtendZero f =ᶠ[𝓝 x] fun s : ℝ ↦ f (expPosReal (Real.log s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
    exact rPosExtendZero_eq_comp_log_on_Ioi f hs
  have hf : HasDerivAt (fun v : ℝ ↦ f (expPosReal v))
      (deriv (fun v : ℝ ↦ f (expPosReal v)) (Real.log x)) (Real.log x) :=
    (f.smooth'.differentiable (by simp) (Real.log x)).hasDerivAt
  have hcomp := hf.scomp x (Real.hasDerivAt_log hx.ne')
  have hderiv : deriv (rPosExtendZero f) x =
      (x : ℂ)⁻¹ * deriv (fun v : ℝ ↦ f (expPosReal v)) (Real.log x) := by
    rw [hev.deriv_eq, ← Function.comp_def (fun v : ℝ ↦ f (expPosReal v)) Real.log,
      hcomp.deriv, Complex.real_smul, Complex.ofReal_inv]
  rw [hderiv, eulerDerivCLM_apply, iteratedDeriv_one, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]

/-- Explicit piecewise `if`-form of `eulerDerivCLM_one_apply`. -/
theorem eulerDerivCLM_one_apply_ite (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    eulerDerivCLM 1 f t =
      (((t : ℝ≥0) : ℝ) : ℂ) * deriv (fun s : ℝ ↦ if hs : 0 < s then
        f (Units.mk0 ⟨s, hs.le⟩ (NNReal.coe_ne_zero.mp hs.ne')) else 0) ((t : ℝ≥0) : ℝ) := by
  rw [show (fun s : ℝ ↦ if hs : 0 < s then
      f (Units.mk0 ⟨s, hs.le⟩ (NNReal.coe_ne_zero.mp hs.ne')) else 0) = rPosExtendZero f from
    funext fun s ↦ (rPosExtendZero_def f s).symm]
  exact eulerDerivCLM_one_apply f t

/-- On `(0, ∞)`, `rPosExtendZero (eulerDerivCLM 1 f) t = t * deriv (rPosExtendZero f) t`. -/
theorem eulerDerivCLM_one_apply_real (f : ExpDecaySchwartz I) {t : ℝ} (ht : 0 < t) :
    rPosExtendZero (eulerDerivCLM 1 f) t = (t : ℂ) * deriv (rPosExtendZero f) t := by
  rw [rPosExtendZero_pos _ ht]
  exact eulerDerivCLM_one_apply f (Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne'))

/-- Exact Leibniz expansion of `weightSchwartz a (eulerDerivCLM m f)` in terms of derivatives of
`weightSchwartz a f`. -/
theorem weightSchwartz_eulerDerivCLM (a : I) (m : ℕ) (f : ExpDecaySchwartz I) (u : ℝ) :
    weightSchwartz a (eulerDerivCLM m f) u =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-a.1 : ℂ) ^ j * iteratedDeriv (m - j) (weightSchwartz a f) u := by
  rw [weightSchwartz_apply, eulerDerivCLM_expPosReal]; exact eulerDeriv_exp_weighted_eq m f a u

/-- Exact Leibniz expansion of `iteratedDeriv m (weightSchwartz a f)` in terms of Euler
derivatives of `f`. -/
theorem iteratedDeriv_weightSchwartz (a : I) (m : ℕ) (f : ExpDecaySchwartz I) (u : ℝ) :
    iteratedDeriv m (weightSchwartz a f) u =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (a.1 : ℂ) ^ j * weightSchwartz a (eulerDerivCLM (m - j) f) u := by
  have hf_cd : ContDiffAt ℝ m (fun v : ℝ ↦ f (expPosReal v)) u :=
    f.smooth'.contDiffAt.of_le (by simp)
  rw [show (weightSchwartz a f : ℝ → ℂ) =
      (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ)) * (fun v : ℝ ↦ f (expPosReal v)) from rfl,
    iteratedDeriv_mul ((contDiff_ofReal_exp_mul' a.1).contDiffAt.of_le (by simp)) hf_cd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_ofReal_exp_mul', weightSchwartz_apply, eulerDerivCLM_expPosReal]
  dsimp only; ring

private lemma rPosEulerOp_apply_toSmoothFun (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    _root_.SchwartzBruhat.rPosEulerOp.1 f.toSmoothFun t = eulerDerivCLM 1 f t := by
  have h := _root_.SchwartzBruhat.SmoothFun.hasDerivAt_along_oneParam
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam f.toSmoothFun t 0
  have heq : (fun u : ℝ ↦ f.toSmoothFun (t *
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam u)) =
      fun u : ℝ ↦ f (expPosReal (Real.log ((t : ℝ≥0) : ℝ) + u)) := by
    ext u; rw [toSmoothFun_apply, expOneParam_rPos_eq, expPosReal_add, expPosReal_log]
  rw [heq] at h
  have h2' : HasDerivAt (fun v : ℝ ↦ f (expPosReal v))
      (deriv (fun v : ℝ ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ)))
      (Real.log ((t : ℝ≥0) : ℝ)) :=
    (f.smooth'.differentiable (by simp) (Real.log ((t : ℝ≥0) : ℝ))).hasDerivAt
  have h2'' : HasDerivAt (fun v : ℝ ↦ f (expPosReal v))
      (deriv (fun v : ℝ ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ)))
      (Real.log ((t : ℝ≥0) : ℝ) + id (0 : ℝ)) := by rw [id_eq, add_zero]; exact h2'
  have h3 : HasDerivAt (fun u : ℝ ↦ f (expPosReal (Real.log ((t : ℝ≥0) : ℝ) + u)))
      (deriv (fun v : ℝ ↦ f (expPosReal v)) (Real.log ((t : ℝ≥0) : ℝ))) 0 := by
    simpa only [Function.comp_def, one_smul] using
      h2''.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add (Real.log ((t : ℝ≥0) : ℝ)))
  rw [show (_root_.SchwartzBruhat.rPosEulerOp.1 f.toSmoothFun) t =
      deriv (fun u : ℝ ↦ f (expPosReal (Real.log ((t : ℝ≥0) : ℝ) + u))) 0 by
    simpa [_root_.SchwartzBruhat.rPosEulerOp_def] using h.deriv.symm,
    h3.deriv, eulerDerivCLM_apply, iteratedDeriv_one]

/-- Exact agreement between `ExpDecaySchwartz.eulerDerivCLM m` and the `m`-th power of
`SchwartzBruhat.rPosEulerOp` on `ℝ≥0ˣ`. -/
theorem eulerDerivCLM_eq_rPosEulerOp_pow (m : ℕ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    eulerDerivCLM m f t = ((_root_.SchwartzBruhat.rPosEulerOp ^ m).1 f.toSmoothFun) t := by
  rw [← toSmoothFun_apply (eulerDerivCLM m f) t]
  suffices h : (eulerDerivCLM m f).toSmoothFun =
      (_root_.SchwartzBruhat.rPosEulerOp ^ m).1 f.toSmoothFun by rw [h]
  induction m generalizing f with
  | zero => ext s; simp
  | succ m ih =>
    rw [← eulerDerivCLM_comp_apply m 1 f, ih (eulerDerivCLM 1 f),
      show (eulerDerivCLM 1 f).toSmoothFun = _root_.SchwartzBruhat.rPosEulerOp.1 f.toSmoothFun
        from DFunLike.ext _ _ fun s ↦ (rPosEulerOp_apply_toSmoothFun f s).symm, pow_succ]; rfl

end EulerDeriv

/-! ### Weighted $L^2(dt/t)$ seminorms on `ExpDecaySchwartz Set.univ` -/

section L2Seminorms

private lemma max_exp_inv_exp (u : ℝ) : max (Real.exp u) (Real.exp u)⁻¹ = Real.exp |u| := by
  rw [← Real.exp_neg]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_left (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos hu, max_eq_right (Real.exp_le_exp.mpr (by linarith))]

private lemma one_le_max_inv {t : ℝ} (ht : 0 < t) : 1 ≤ max t t⁻¹ := by
  rcases le_or_gt 1 t with h1t | ht1
  · exact h1t.trans (le_max_left _ _)
  · exact ((one_le_inv₀ ht).mpr ht1.le).trans (le_max_right _ _)

/-- Lower comparison `(1/2) * (t^(2a) + t^(-2a)) ≤ max(t, t⁻¹)^(2a)` for `0 ≤ a` and `0 < t`. -/
theorem half_rpow_add_inv_le_max_rpow {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (1 / 2 : ℝ) * (t ^ (2 * a) + t ^ (-(2 * a))) ≤ (max t t⁻¹) ^ (2 * a) := by
  have hmax : max (t ^ (2 * a)) (t ^ (-(2 * a))) = (max t t⁻¹) ^ (2 * a) := by
    rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    rcases le_total t t⁻¹ with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow ht.le h (by positivity))]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (inv_nonneg.mpr ht.le) h (by positivity))]
  rw [← hmax]
  linarith [le_max_left (t ^ (2 * a)) (t ^ (-(2 * a))),
    le_max_right (t ^ (2 * a)) (t ^ (-(2 * a)))]

/-- Upper comparison `max(t, t⁻¹)^(2a) ≤ t^(2a) + t^(-2a)` for all `a : ℝ` and `0 < t`. -/
theorem max_rpow_le_rpow_add_inv (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (max t t⁻¹) ^ (2 * a) ≤ t ^ (2 * a) + t ^ (-(2 * a)) := by
  rcases le_total t t⁻¹ with h | h
  · rw [max_eq_right h, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    exact le_add_of_nonneg_left (Real.rpow_nonneg ht.le _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)

private lemma measurable_rPosExtendZero_expDecay (f : ExpDecaySchwartz Set.univ) :
    Measurable (rPosExtendZero f) := by
  have hm : Measurable (fun t : ℝ ↦ f (expPosReal (Real.log t))) :=
    f.smooth'.continuous.measurable.comp Real.measurable_log
  have heq : rPosExtendZero f = fun t : ℝ ↦ if 0 < t then f (expPosReal (Real.log t)) else 0 := by
    ext t; split_ifs with ht
    · exact rPosExtendZero_eq_comp_log_on_Ioi f ht
    · exact rPosExtendZero_of_nonpos f (not_lt.mp ht)
  rw [heq]; exact Measurable.ite measurableSet_Ioi hm measurable_const

private noncomputable def l2WeightFun (w : ℝ → ℝ) (m : ℕ)
    (φ : ExpDecaySchwartz Set.univ) (t : ℝ) : ℂ :=
  rPosExtendZero (eulerDerivCLM m φ) t * (w t : ℂ)

private lemma l2WeightFun_add (w : ℝ → ℝ) (m : ℕ) (φ₁ φ₂ : ExpDecaySchwartz Set.univ) :
    l2WeightFun w m (φ₁ + φ₂) = l2WeightFun w m φ₁ + l2WeightFun w m φ₂ := by
  ext t; simp only [l2WeightFun, Pi.add_apply, map_add]
  change rPosExtendZero (⇑(eulerDerivCLM m φ₁) + ⇑(eulerDerivCLM m φ₂)) t * _ = _
  rw [rPosExtendZero_add, add_mul]

private lemma l2WeightFun_smul (w : ℝ → ℝ) (m : ℕ) (c : ℂ) (φ : ExpDecaySchwartz Set.univ) :
    l2WeightFun w m (c • φ) = c • l2WeightFun w m φ := by
  ext t; simp only [l2WeightFun, Pi.smul_apply, smul_eq_mul, map_smul]
  change rPosExtendZero (c • ⇑(eulerDerivCLM m φ)) t * _ = _
  rw [rPosExtendZero_smul, mul_assoc]

private lemma memLp_l2WeightFun {w : ℝ → ℝ} (hw : Measurable w) (m : ℕ)
    (φ : ExpDecaySchwartz Set.univ)
    (hvol : MemLp (fun u : ℝ ↦ l2WeightFun w m φ (Real.exp u)) 2 volume) :
    MemLp (l2WeightFun w m φ) 2 (mellinMeasure 0) := by
  have hmeas : AEStronglyMeasurable (l2WeightFun w m φ) (mellinMeasure 0) :=
    ((measurable_rPosExtendZero_expDecay (eulerDerivCLM m φ)).mul
      (Complex.continuous_ofReal.measurable.comp hw)).aestronglyMeasurable
  have heq : eLpNorm (l2WeightFun w m φ) 2 (mellinMeasure 0) =
      eLpNorm (fun u : ℝ ↦ l2WeightFun w m φ (Real.exp u)) 2 volume := by
    rw [← PaperLib.HardySobolev.measurePreserving_exp_mellinMeasure_zero.map_eq,
      PaperLib.HardySobolev.measurableEmbedding_exp.eLpNorm_map_measure]; rfl
  rw [memLp_iff, heq]; exact hvol.eLpNorm_lt_top

private noncomputable def l2WeightSeminorm (w : ℝ → ℝ) (hw : Measurable w) (m : ℕ)
    (hvol : ∀ φ : ExpDecaySchwartz Set.univ,
      MemLp (fun u : ℝ ↦ l2WeightFun w m φ (Real.exp u)) 2 volume) :
    Seminorm ℂ (ExpDecaySchwartz Set.univ) :=
  Seminorm.of (fun φ ↦ (eLpNorm (l2WeightFun w m φ) 2 (mellinMeasure 0)).toReal)
    (fun φ₁ φ₂ ↦ by
      rw [l2WeightFun_add]
      have h1 := memLp_l2WeightFun hw m φ₁ (hvol φ₁)
      have h2 := memLp_l2WeightFun hw m φ₂ (hvol φ₂)
      exact (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_lt_top.ne, h2.eLpNorm_lt_top.ne⟩)
        (eLpNorm_add_le (by norm_num))).trans_eq
        (ENNReal.toReal_add h1.eLpNorm_lt_top.ne h2.eLpNorm_lt_top.ne))
    (fun c φ ↦ by
      rw [l2WeightFun_smul, eLpNorm_const_smul, ENNReal.toReal_mul]; simp [eNorm_eq_nnNorm])

private lemma l2WeightSeminorm_sq_eq_integral_exp {w : ℝ → ℝ} (hw : Measurable w) (m : ℕ)
    (hvol : ∀ φ, MemLp (fun u ↦ l2WeightFun w m φ (Real.exp u)) 2 volume)
    (φ : ExpDecaySchwartz Set.univ) : l2WeightSeminorm w hw m hvol φ ^ 2 =
      ∫ u : ℝ, ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 * w (Real.exp u) ^ 2 := by
  have hmem := memLp_l2WeightFun hw m φ (hvol φ)
  have hnorm : l2WeightSeminorm w hw m hvol φ = ‖hmem.toLp (l2WeightFun w m φ)‖ := by
    rw [Lp.norm_toLp]; rfl
  rw [hnorm, hmem.norm_toLp_sq,
    ← PaperLib.HardySobolev.measurePreserving_exp_mellinMeasure_zero.integral_comp
      PaperLib.HardySobolev.measurableEmbedding_exp]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply, l2WeightFun]
  rw [rPosExtendZero_expPosReal, eulerDerivCLM_expPosReal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

private lemma l2WeightSeminorm_sq_eq_Ioi {w : ℝ → ℝ} (hw : Measurable w) (m : ℕ)
    (hvol : ∀ φ, MemLp (fun u ↦ l2WeightFun w m φ (Real.exp u)) 2 volume)
    (φ : ExpDecaySchwartz Set.univ) : l2WeightSeminorm w hw m hvol φ ^ 2 =
      ∫ t in Set.Ioi 0, ‖rPosExtendZero (eulerDerivCLM m φ) t‖ ^ 2 * w t ^ 2 * t⁻¹ := by
  have hmem := memLp_l2WeightFun hw m φ (hvol φ)
  have hnorm : l2WeightSeminorm w hw m hvol φ = ‖hmem.toLp (l2WeightFun w m φ)‖ := by
    rw [Lp.norm_toLp]; rfl
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (0 : ℝ) - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [hnorm, hmem.norm_toLp_sq, mellinMeasure_def 0,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _), smul_eq_mul, l2WeightFun, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, show (2 : ℝ) * 0 - 1 = -1 by ring,
    Real.rpow_neg_one]
  ring

private lemma weightSchwartz_euler_sq_apply (b : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ)
    (u : ℝ) : ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM m φ) u‖ ^ 2 =
      ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 * Real.exp (2 * b * u) := by
  rw [weightSchwartz_apply, eulerDerivCLM_expPosReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, mul_comm]
  congr 2; push_cast; ring

private lemma integrable_weightSchwartz_euler_sq (b : ℝ) (m : ℕ)
    (φ : ExpDecaySchwartz Set.univ) : Integrable (fun u : ℝ ↦
      ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 * Real.exp (2 * b * u)) volume := by
  rw [show (fun u : ℝ ↦ ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 *
      Real.exp (2 * b * u)) = fun u ↦
      ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM m φ) u‖ ^ 2 from
    funext fun u ↦ (weightSchwartz_euler_sq_apply b m φ u).symm]
  simpa using
    (weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM m φ)).integrable_norm_pow_mul_norm_sq 0

private lemma l2DecayWeight_measurable (a : ℝ) : Measurable (fun t : ℝ ↦ (max t t⁻¹) ^ a) :=
  (measurable_id.max measurable_inv).pow_const a

private lemma memLp_l2DecayFun_volume (a : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    MemLp (fun u : ℝ ↦ l2WeightFun (fun t ↦ (max t t⁻¹) ^ a) m φ (Real.exp u)) 2 volume := by
  let ψ := eulerDerivCLM m φ
  have heq : (fun u : ℝ ↦ l2WeightFun (fun t ↦ (max t t⁻¹) ^ a) m φ (Real.exp u)) =
      fun u ↦ ψ (expPosReal u) * ((Real.exp (a * |u|) : ℝ) : ℂ) := by
    ext u
    simp only [l2WeightFun, rPosExtendZero_expPosReal, ψ, max_exp_inv_exp, ← Real.exp_mul,
      mul_comm |u| a]
  have hcont : Continuous (fun u : ℝ ↦
      l2WeightFun (fun t ↦ (max t t⁻¹) ^ a) m φ (Real.exp u)) := by
    rw [heq]; exact ψ.smooth'.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))
  refine memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable |>.mpr ?_
  refine ((integrable_weightSchwartz_euler_sq a m φ).add
    (integrable_weightSchwartz_euler_sq (-a) m φ)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), congrFun heq u, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * (a * |u|)) ≤
      Real.exp (2 * a * u) + Real.exp (2 * (-a) * u) := by
    push_cast; rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, show 2 * (a * u) = 2 * a * u by ring]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hu, show 2 * (a * -u) = 2 * (-a) * u by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  dsimp only [ψ]; rw [Pi.add_apply, eulerDerivCLM_expPosReal, ← mul_add]
  exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

/-- The weighted $L^2(dt/t)$ seminorm $\|\phi\|_{a, m}$ on `ExpDecaySchwartz Set.univ`:
$\bigl(\int_0^\infty \|(t \partial_t)^m \phi(t)\|^2 \max(t, t^{-1})^{2a}\frac{dt}{t}\bigr)^{1/2}$.
-/
def l2DecaySeminorm (a : ℝ) (m : ℕ) : Seminorm ℂ (ExpDecaySchwartz Set.univ) :=
  l2WeightSeminorm (fun t ↦ (max t t⁻¹) ^ a) (l2DecayWeight_measurable a) m
    (memLp_l2DecayFun_volume a m)

theorem l2DecaySeminorm_def (a : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2DecaySeminorm a m φ =
      (eLpNorm (fun t : ℝ ↦ rPosExtendZero (eulerDerivCLM m φ) t * ((max t t⁻¹ ^ a : ℝ) : ℂ))
        2 (mellinMeasure 0)).toReal := by rfl

/-- Logarithmic-coordinate formula for `l2DecaySeminorm a m φ ^ 2`. -/
theorem l2DecaySeminorm_sq_eq_integral_exp (a : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2DecaySeminorm a m φ ^ 2 =
      ∫ u : ℝ, ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 * Real.exp (2 * a * |u|) := by
  rw [l2DecaySeminorm, l2WeightSeminorm_sq_eq_integral_exp]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only; rw [max_exp_inv_exp, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Explicit `(0, ∞)` integral formula for `l2DecaySeminorm a m φ ^ 2`. -/
theorem l2DecaySeminorm_sq_eq (a : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2DecaySeminorm a m φ ^ 2 = ∫ t in Set.Ioi 0,
      ‖rPosExtendZero (eulerDerivCLM m φ) t‖ ^ 2 * (max t t⁻¹) ^ (2 * a) * t⁻¹ := by
  rw [l2DecaySeminorm, l2WeightSeminorm_sq_eq_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hmax : 0 < max t t⁻¹ := lt_of_lt_of_le zero_lt_one (one_le_max_inv ht)
  rw [← Real.rpow_natCast (_ ^ a) 2, ← Real.rpow_mul hmax.le,
    show a * ((2 : ℕ) : ℝ) = 2 * a by ring]

private lemma integrable_l2Decay_exp (a : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    Integrable (fun u : ℝ ↦ ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 *
      Real.exp (2 * a * |u|)) volume := by
  have h := memLp_l2DecayFun_volume a m φ
  refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).congr
    (.of_forall fun u ↦ ?_)
  dsimp only [l2WeightFun]
  rw [rPosExtendZero_expPosReal, eulerDerivCLM_expPosReal, max_exp_inv_exp, ← Real.exp_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Monotonicity of `l2DecaySeminorm a m` in the exponential weight `a`. -/
theorem l2DecaySeminorm_mono {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2DecaySeminorm a₁ m φ ≤ l2DecaySeminorm a₂ m φ := by
  refine le_of_sq_le_sq ?_ (apply_nonneg _ _)
  rw [l2DecaySeminorm_sq_eq_integral_exp, l2DecaySeminorm_sq_eq_integral_exp]
  refine integral_mono (integrable_l2Decay_exp a₁ m φ) (integrable_l2Decay_exp a₂ m φ) fun u ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u))) (sq_nonneg _)

private lemma l2LogDecayWeight_measurable (a b : ℝ) :
    Measurable (fun t : ℝ ↦ Real.sqrt (t ^ (2 * a) + t ^ (2 * b))) :=
  ((measurable_id.pow_const (2 * a)).add (measurable_id.pow_const (2 * b))).sqrt

private lemma memLp_l2LogDecayFun_volume (a b : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    MemLp (fun u : ℝ ↦
      l2WeightFun (fun t ↦ Real.sqrt (t ^ (2 * a) + t ^ (2 * b))) m φ (Real.exp u))
      2 volume := by
  let ψ := eulerDerivCLM m φ
  have heq : (fun u : ℝ ↦
      l2WeightFun (fun t ↦ Real.sqrt (t ^ (2 * a) + t ^ (2 * b))) m φ (Real.exp u)) =
      fun u ↦ ψ (expPosReal u) *
        ((Real.sqrt (Real.exp (2 * a * u) + Real.exp (2 * b * u)) : ℝ) : ℂ) := by
    ext u; simp only [l2WeightFun, rPosExtendZero_expPosReal, ψ,
      Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm u (2 * a), mul_comm u (2 * b)]
  have hcont : Continuous (fun u : ℝ ↦
      l2WeightFun (fun t ↦ Real.sqrt (t ^ (2 * a) + t ^ (2 * b))) m φ (Real.exp u)) := by
    rw [heq]; exact ψ.smooth'.continuous.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sqrt)
  refine memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable |>.mpr ?_
  refine ((integrable_weightSchwartz_euler_sq a m φ).add
    (integrable_weightSchwartz_euler_sq b m φ)).congr (.of_forall fun u ↦ ?_)
  dsimp only [Pi.add_apply, ψ]
  rw [congrFun heq u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity), ← mul_add, eulerDerivCLM_expPosReal]

/-- Asymmetric two-exponent weighted $L^2(dt/t)$ seminorm on `ExpDecaySchwartz Set.univ` with
weight $t^{2a} + t^{2b}$. -/
def l2LogDecaySeminorm (a b : ℝ) (m : ℕ) : Seminorm ℂ (ExpDecaySchwartz Set.univ) :=
  l2WeightSeminorm (fun t ↦ Real.sqrt (t ^ (2 * a) + t ^ (2 * b)))
    (l2LogDecayWeight_measurable a b) m (memLp_l2LogDecayFun_volume a b m)

theorem l2LogDecaySeminorm_def (a b : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2LogDecaySeminorm a b m φ =
      (eLpNorm (fun t : ℝ ↦ rPosExtendZero (eulerDerivCLM m φ) t *
        ((Real.sqrt (t ^ (2 * a) + t ^ (2 * b)) : ℝ) : ℂ)) 2 (mellinMeasure 0)).toReal := by rfl

/-- Logarithmic-coordinate formula for `l2LogDecaySeminorm a b m φ ^ 2`. -/
theorem l2LogDecaySeminorm_sq_eq_integral_exp (a b : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2LogDecaySeminorm a b m φ ^ 2 = ∫ u : ℝ,
      ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 *
        (Real.exp (2 * a * u) + Real.exp (2 * b * u)) := by
  rw [l2LogDecaySeminorm, l2WeightSeminorm_sq_eq_integral_exp]
  refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
  rw [Real.sq_sqrt (by positivity), Real.rpow_def_of_pos (Real.exp_pos u),
    Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm u (2 * a), mul_comm u (2 * b)]

/-- Explicit `(0, ∞)` integral formula for `l2LogDecaySeminorm a b m φ ^ 2`. -/
theorem l2LogDecaySeminorm_sq_eq (a b : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2LogDecaySeminorm a b m φ ^ 2 = ∫ t in Set.Ioi 0,
      ‖rPosExtendZero (eulerDerivCLM m φ) t‖ ^ 2 * (t ^ (2 * a) + t ^ (2 * b)) * t⁻¹ := by
  rw [l2LogDecaySeminorm, l2WeightSeminorm_sq_eq_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [Real.sq_sqrt (add_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))]

private lemma integrable_l2LogDecay_exp (a b : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    Integrable (fun u : ℝ ↦ ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖ ^ 2 *
      (Real.exp (2 * a * u) + Real.exp (2 * b * u))) volume :=
  ((integrable_weightSchwartz_euler_sq a m φ).add
    (integrable_weightSchwartz_euler_sq b m φ)).congr (.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply]; rw [mul_add])

/-- For all `a : ℝ`, `l2DecaySeminorm a m φ ≤ l2LogDecaySeminorm a (-a) m φ`. -/
theorem l2DecaySeminorm_le_l2LogDecaySeminorm (a : ℝ) (m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    l2DecaySeminorm a m φ ≤ l2LogDecaySeminorm a (-a) m φ := by
  refine le_of_sq_le_sq ?_ (apply_nonneg _ _)
  rw [l2DecaySeminorm_sq_eq_integral_exp, l2LogDecaySeminorm_sq_eq_integral_exp]
  refine integral_mono (integrable_l2Decay_exp a m φ) (integrable_l2LogDecay_exp a (-a) m φ)
    fun u ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hu, show 2 * a * -u = 2 * (-a) * u by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- General comparison `l2LogDecaySeminorm a b m φ ≤ √2 * l2DecaySeminorm (max |a| |b|) m φ`. -/
theorem l2LogDecaySeminorm_le_l2DecaySeminorm (a b : ℝ) (m : ℕ)
    (φ : ExpDecaySchwartz Set.univ) :
    l2LogDecaySeminorm a b m φ ≤ Real.sqrt 2 * l2DecaySeminorm (max |a| |b|) m φ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _))
  rw [mul_pow, Real.sq_sqrt (by norm_num), l2LogDecaySeminorm_sq_eq_integral_exp,
    l2DecaySeminorm_sq_eq_integral_exp, ← integral_const_mul]
  refine integral_mono (integrable_l2LogDecay_exp a b m φ)
    ((integrable_l2Decay_exp (max |a| |b|) m φ).const_mul 2) fun u ↦ ?_
  have hbound (r : ℝ) (hr : |r| ≤ max |a| |b|) :
      Real.exp (2 * r * u) ≤ Real.exp (2 * max |a| |b| * |u|) := by
    refine Real.exp_le_exp.mpr ?_
    calc 2 * r * u ≤ |2 * r * u| := le_abs_self _
      _ = 2 * |r| * |u| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * max |a| |b| * |u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
  have h1 := hbound a (le_max_left _ _); have h2 := hbound b (le_max_right _ _)
  nlinarith [sq_nonneg ‖iteratedDeriv m (fun v ↦ φ (expPosReal v)) u‖]

/-- For `0 ≤ a`, `l2LogDecaySeminorm a (-a) m φ ≤ √2 * l2DecaySeminorm a m φ`. -/
theorem l2LogDecaySeminorm_le_sqrt_two_mul_l2DecaySeminorm {a : ℝ} (ha : 0 ≤ a) (m : ℕ)
    (φ : ExpDecaySchwartz Set.univ) :
    l2LogDecaySeminorm a (-a) m φ ≤ Real.sqrt 2 * l2DecaySeminorm a m φ := by
  simpa [abs_neg, max_self, abs_of_nonneg ha] using
    l2LogDecaySeminorm_le_l2DecaySeminorm a (-a) m φ

end L2Seminorms

/-! ### Seminorm equivalences, `WithSeminorms`, convergence, and boundedness -/

section EquivalenceAndTopology

private lemma integral_sq_schwartz_le (g : 𝓢(ℝ, ℂ)) : ∫ u : ℝ, ‖g u‖ ^ 2 ≤
    Real.pi * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g) ^ 2 := by
  have hpt (u : ℝ) : ‖g u‖ ^ 2 ≤
      (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g) ^ 2 * (1 + u ^ 2)⁻¹ := by
    have h0 := g.le_seminorm ℂ 0 0 u; have h2 := g.le_seminorm ℂ 2 0 u
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at h2
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have hnorm : ‖g u‖ ≤
        (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g) * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
    have hinv : ((1 + u ^ 2)⁻¹) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hpos.le)
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u]))
    calc ‖g u‖ ^ 2 ≤ ((SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g) *
          (1 + u ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  have hint : Integrable (fun u : ℝ ↦ ‖g u‖ ^ 2) volume := by
    simpa using g.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  exact (integral_mono hint (integrable_inv_one_add_sq.const_mul _) hpt).trans_eq
    (by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm])

private lemma seminorm_eulerDerivCLM_le (b : ℝ) (k m : ℕ) (φ : ExpDecaySchwartz Set.univ) :
    seminorm (⟨b, Set.mem_univ b⟩ : (Set.univ : Set ℝ)) k 0 (eulerDerivCLM m φ) ≤
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |b| ^ j) * ((Finset.range (m + 1)).sup
        (fun j ↦ seminorm (⟨b, Set.mem_univ b⟩ : (Set.univ : Set ℝ)) k j)) φ := by
  refine seminorm_le_bound ⟨b, Set.mem_univ b⟩ k 0 (eulerDerivCLM m φ)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (apply_nonneg _ _)) fun u ↦ ?_
  calc ‖u‖ ^ k * ‖iteratedDeriv 0 (fun v ↦ (Real.exp (b * v) : ℂ) *
          eulerDerivCLM m φ (expPosReal v)) u‖
      = ‖u‖ ^ k * ‖iteratedDeriv 0 (fun v ↦ (Real.exp (b * v) : ℂ) *
          iteratedDeriv m (fun w ↦ φ (expPosReal w)) v) u‖ := by
        simp only [eulerDerivCLM_expPosReal]
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |b| ^ j *
          seminorm ⟨b, Set.mem_univ b⟩ k (0 + (m - j)) φ :=
        eulerDeriv_seminorm_bound m φ ⟨b, Set.mem_univ b⟩ k 0 u
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |b| ^ j *
          ((Finset.range (m + 1)).sup (fun r ↦ seminorm ⟨b, Set.mem_univ b⟩ k r)) φ := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hmem : m - j ∈ Finset.range (m + 1) := by rw [Finset.mem_range] at hj ⊢; omega
        simpa only [zero_add] using Seminorm.le_finset_sup_apply
          (p := fun r ↦ seminorm (⟨b, Set.mem_univ b⟩ : (Set.univ : Set ℝ)) k r) (x := φ) hmem
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- **Upper bound:** `l2DecaySeminorm a m` is uniformly bounded by a finite supremum of
`ExpDecaySchwartz.seminorm`s at the endpoints `± |a|`. -/
theorem l2DecaySeminorm_le_endpoints_seminorm (a : ℝ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ φ : ExpDecaySchwartz Set.univ,
      l2DecaySeminorm a m φ ≤ C * ((Finset.range (m + 1)).sup (fun j ↦
        seminorm (⟨|a|, Set.mem_univ _⟩ : (Set.univ : Set ℝ)) 0 j +
        seminorm (⟨|a|, Set.mem_univ _⟩ : (Set.univ : Set ℝ)) 2 j +
        seminorm (⟨-|a|, Set.mem_univ _⟩ : (Set.univ : Set ℝ)) 0 j +
        seminorm (⟨-|a|, Set.mem_univ _⟩ : (Set.univ : Set ℝ)) 2 j)) φ := by
  let K : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |a| ^ j
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨⟨Real.sqrt (2 * Real.pi) * (2 * K), by positivity⟩, fun φ ↦ ?_⟩
  let q : ℕ → Seminorm ℂ (ExpDecaySchwartz Set.univ) := fun j ↦
    seminorm ⟨|a|, Set.mem_univ _⟩ 0 j + seminorm ⟨|a|, Set.mem_univ _⟩ 2 j +
    seminorm ⟨-|a|, Set.mem_univ _⟩ 0 j + seminorm ⟨-|a|, Set.mem_univ _⟩ 2 j
  set S := ((Finset.range (m + 1)).sup q) φ
  have hS : 0 ≤ S := apply_nonneg _ _
  refine le_of_sq_le_sq ?_ (mul_nonneg (NNReal.coe_nonneg _) hS)
  have hk_le (b : ℝ) (hb : |b| = |a|) (k : ℕ) (hk : k = 0 ∨ k = 2) :
      seminorm ⟨b, Set.mem_univ b⟩ k 0 (eulerDerivCLM m φ) ≤ K * S := by
    refine (seminorm_eulerDerivCLM_le b k m φ).trans ?_
    rw [show ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * |b| ^ j = K by simp [K, hb]]
    refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hS fun j hj ↦ ?_) hK
    have hsup : q j φ ≤ S := Seminorm.le_finset_sup_apply (p := q) (x := φ) hj
    rcases abs_eq (abs_nonneg a) |>.mp hb with rfl | rfl <;> rcases hk with rfl | rfl
    · exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (apply_nonneg _ _)) (apply_nonneg _ _))
        (apply_nonneg _ _)).trans hsup
    · exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_left (apply_nonneg _ _)) (apply_nonneg _ _))
        (apply_nonneg _ _)).trans hsup
    · exact (le_add_of_le_of_nonneg (le_add_of_nonneg_left (apply_nonneg _ _))
        (apply_nonneg _ _)).trans hsup
    · exact (le_add_of_nonneg_left (apply_nonneg _ _)).trans hsup
  have hstep (b : ℝ) (hb : |b| = |a|) :
      ∫ u : ℝ, ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM m φ) u‖ ^ 2 ≤
        Real.pi * (2 * K * S) ^ 2 := by
    have hk0 : SchwartzMap.seminorm ℂ 0 0
        (weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM m φ)) ≤ K * S :=
      hk_le b hb 0 (Or.inl rfl)
    have hk2 : SchwartzMap.seminorm ℂ 2 0
        (weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM m φ)) ≤ K * S :=
      hk_le b hb 2 (Or.inr rfl)
    exact (integral_sq_schwartz_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) Real.pi_pos.le)
  have h1 : l2DecaySeminorm a m φ ^ 2 ≤ l2LogDecaySeminorm |a| (-|a|) m φ ^ 2 :=
    pow_le_pow_left₀ (apply_nonneg _ _) ((l2DecaySeminorm_mono (le_abs_self a) m φ).trans
      (l2DecaySeminorm_le_l2LogDecaySeminorm |a| m φ)) 2
  have h2 : l2LogDecaySeminorm |a| (-|a|) m φ ^ 2 =
      (∫ u : ℝ, ‖weightSchwartz ⟨|a|, Set.mem_univ _⟩ (eulerDerivCLM m φ) u‖ ^ 2) +
        ∫ u : ℝ, ‖weightSchwartz ⟨-|a|, Set.mem_univ _⟩ (eulerDerivCLM m φ) u‖ ^ 2 := by
    rw [l2LogDecaySeminorm_sq_eq_integral_exp]; simp_rw [mul_add]
    rw [integral_add (integrable_weightSchwartz_euler_sq |a| m φ)
      (integrable_weightSchwartz_euler_sq (-|a|) m φ)]
    simp_rw [weightSchwartz_euler_sq_apply]
  have h3 : (Real.sqrt (2 * Real.pi) * (2 * K) * S) ^ 2 = 2 * (Real.pi * (2 * K * S) ^ 2) := by
    rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]; ring
  change l2DecaySeminorm a m φ ^ 2 ≤ (Real.sqrt (2 * Real.pi) * (2 * K) * S) ^ 2
  rw [h3]
  exact (h1.trans_eq h2).trans ((add_le_add (hstep |a| (abs_abs a))
    (hstep (-|a|) (by rw [abs_neg, abs_abs]))).trans_eq (two_mul _).symm)

private lemma l2DecaySeminorm_le_finset_sup (a : ℝ) (m : ℕ) :
    ∃ s : Finset (Set.univ × ℕ × ℕ), ∃ C : ℝ≥0,
      l2DecaySeminorm a m ≤ C • s.sup (seminormFamily Set.univ) := by
  classical
  obtain ⟨C, hC⟩ := l2DecaySeminorm_le_endpoints_seminorm a m
  let s : Finset (Set.univ × ℕ × ℕ) := (Finset.range (m + 1)).biUnion fun j ↦
    {(⟨|a|, Set.mem_univ _⟩, 0, j), (⟨|a|, Set.mem_univ _⟩, 2, j),
      (⟨-|a|, Set.mem_univ _⟩, 0, j), (⟨-|a|, Set.mem_univ _⟩, 2, j)}
  refine ⟨s, 4 * C, fun φ ↦ ?_⟩
  have hsup : ((Finset.range (m + 1)).sup (fun j ↦
      seminorm (⟨|a|, Set.mem_univ _⟩ : (Set.univ : Set ℝ)) 0 j +
      seminorm ⟨|a|, Set.mem_univ _⟩ 2 j + seminorm ⟨-|a|, Set.mem_univ _⟩ 0 j +
      seminorm ⟨-|a|, Set.mem_univ _⟩ 2 j)) φ ≤ 4 * (s.sup (seminormFamily Set.univ)) φ := by
    refine Seminorm.finset_sup_apply_le (mul_nonneg (by norm_num) (apply_nonneg _ _))
      fun j hj ↦ ?_
    have hle (b : ℝ) (k : ℕ) (hmem : (⟨b, Set.mem_univ b⟩, k, j) ∈ s) :
        seminorm (⟨b, Set.mem_univ b⟩ : (Set.univ : Set ℝ)) k j φ ≤
          (s.sup (seminormFamily Set.univ)) φ := by
      change seminormFamily Set.univ (⟨b, Set.mem_univ b⟩, k, j) φ ≤
        (s.sup (seminormFamily Set.univ)) φ
      exact Seminorm.le_def.mp (Finset.le_sup (f := seminormFamily Set.univ)
        (b := ((⟨b, Set.mem_univ b⟩ : (Set.univ : Set ℝ)), k, j)) hmem) φ
    have h1 := hle |a| 0 (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)
    have h2 := hle |a| 2 (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)
    have h3 := hle (-|a|) 0 (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)
    have h4 := hle (-|a|) 2 (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)
    change seminorm _ 0 j φ + seminorm _ 2 j φ + seminorm _ 0 j φ + seminorm _ 2 j φ ≤ _
    linarith
  calc l2DecaySeminorm a m φ ≤ (C : ℝ) * _ := hC φ
    _ ≤ (C : ℝ) * (4 * (s.sup (seminormFamily Set.univ)) φ) := mul_le_mul_of_nonneg_left hsup C.2
    _ = ((4 * C : ℝ≥0) • s.sup (seminormFamily Set.univ)) φ := by simp [NNReal.smul_def]; ring

/-- Every `l2DecaySeminorm a m` is continuous on `ExpDecaySchwartz Set.univ`. -/
theorem continuous_l2DecaySeminorm (a : ℝ) (m : ℕ) :
    Continuous (l2DecaySeminorm a m : ExpDecaySchwartz Set.univ → ℝ) := by
  obtain ⟨s, C, hC⟩ := l2DecaySeminorm_le_finset_sup a m
  exact Seminorm.continuous_of_le ((Seminorm.continuous_finsetSup fun i _ ↦
    (withSeminorms Set.univ).continuous_seminorm i).const_smul (C : ℝ)) hC

private lemma pow_abs_mul_exp_le_exp_abs {a₀ a₁ : ℝ} (ha : |a₀| < a₁) (k : ℕ) (u : ℝ) :
    |u| ^ k * Real.exp (a₀ * u) ≤
      ((k.factorial : ℝ) / (a₁ - |a₀|) ^ k) * Real.exp (a₁ * |u|) := by
  set r : ℝ := a₁ - |a₀|
  have hr : 0 < r := sub_pos.mpr ha
  have hpow := Real.pow_div_factorial_le_exp (r * |u|) (mul_nonneg hr.le (abs_nonneg u)) k
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h1 : |u| ^ k * Real.exp (-r * |u|) ≤ (k.factorial : ℝ) / r ^ k := by
    rw [mul_pow] at hpow
    have hmul : r ^ k * |u| ^ k ≤ (k.factorial : ℝ) * Real.exp (r * |u|) := by
      linarith [(div_le_iff₀ hkpos).mp hpow]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hr k)]
    linarith [mul_comm (r ^ k) (|u| ^ k), mul_comm (k.factorial : ℝ) (Real.exp (r * |u|))]
  calc |u| ^ k * Real.exp (a₀ * u)
      ≤ |u| ^ k * Real.exp (|a₀| * |u|) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((le_abs_self (a₀ * u)).trans_eq (abs_mul a₀ u)))
        (pow_nonneg (abs_nonneg u) k)
    _ = (|u| ^ k * Real.exp (-r * |u|)) * Real.exp (a₁ * |u|) := by
        rw [mul_assoc, ← Real.exp_add, show -r * |u| + a₁ * |u| = |a₀| * |u| by dsimp [r]; ring]
    _ ≤ ((k.factorial : ℝ) / r ^ k) * Real.exp (a₁ * |u|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma exp_abs_mul_eulerDeriv_le (a₁ : ℝ) (ha₁ : 0 ≤ a₁) (m : ℕ)
    (φ : ExpDecaySchwartz Set.univ) (u : ℝ) :
    Real.exp (a₁ * |u|) * ‖eulerDerivCLM m φ (expPosReal u)‖ ≤
      (1 + Real.sqrt 2 * a₁) * l2DecaySeminorm a₁ m φ +
        Real.sqrt 2 * l2DecaySeminorm a₁ (m + 1) φ := by
  let ψ := eulerDerivCLM m φ
  have hbranch (b : ℝ) (hb : |b| = a₁) : Real.exp (b * u) * ‖ψ (expPosReal u)‖ ≤
      (1 + Real.sqrt 2 * a₁) * l2DecaySeminorm a₁ m φ +
        Real.sqrt 2 * l2DecaySeminorm a₁ (m + 1) φ := by
    let g := weightSchwartz ⟨b, Set.mem_univ b⟩ ψ
    have hg_norm : ‖g u‖ = Real.exp (b * u) * ‖ψ (expPosReal u)‖ := by
      rw [weightSchwartz_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hderiv_eq (v : ℝ) : deriv g v =
        (b : ℂ) * g v + weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM (m + 1) φ) v := by
      have h1 := iteratedDeriv_weightSchwartz ⟨b, Set.mem_univ b⟩ 1 ψ v
      rw [iteratedDeriv_one, Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        Nat.choose_self, pow_one, Nat.sub_self, eulerDerivCLM_zero,
        ContinuousLinearMap.id_apply] at h1
      rw [h1, eulerDerivCLM_comp_apply 1 m φ, Nat.add_comm 1 m, add_comm]
    have hsub (j : ℕ) (v : ℝ) :
        ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM j φ) v‖ ^ 2 ≤
          ‖iteratedDeriv j (fun w ↦ φ (expPosReal w)) v‖ ^ 2 * Real.exp (2 * a₁ * |v|) := by
      rw [weightSchwartz_euler_sq_apply]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      calc 2 * b * v ≤ |2 * b * v| := le_abs_self _
        _ = 2 * a₁ * |v| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num), hb]
    have hL2_g : Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2) ≤ l2DecaySeminorm a₁ m φ := by
      refine Real.sqrt_le_iff.mpr ⟨apply_nonneg _ _, ?_⟩
      rw [l2DecaySeminorm_sq_eq_integral_exp]
      exact integral_mono (by simpa using g.integrable_norm_pow_mul_norm_sq 0)
        (integrable_l2Decay_exp a₁ m φ) (hsub m)
    have hL2_dg : Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2) ≤
        Real.sqrt 2 * (a₁ * l2DecaySeminorm a₁ m φ + l2DecaySeminorm a₁ (m + 1) φ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hpt (v : ℝ) : ‖deriv g v‖ ^ 2 ≤
          2 * a₁ ^ 2 * (‖iteratedDeriv m (fun w ↦ φ (expPosReal w)) v‖ ^ 2 *
            Real.exp (2 * a₁ * |v|)) + 2 * (‖iteratedDeriv (m + 1) (fun w ↦ φ (expPosReal w)) v‖
            ^ 2 * Real.exp (2 * a₁ * |v|)) := by
        rw [hderiv_eq v]
        have htri : ‖(b : ℂ) * g v +
              weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM (m + 1) φ) v‖ ≤
            a₁ * ‖g v‖ + ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM (m + 1) φ) v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hb]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq : ‖(b : ℂ) * g v +
              weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM (m + 1) φ) v‖ ^ 2 ≤
            2 * a₁ ^ 2 * ‖g v‖ ^ 2 +
            2 * ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM (m + 1) φ) v‖ ^ 2 := by
          nlinarith [sq_nonneg
            (a₁ * ‖g v‖ - ‖weightSchwartz ⟨b, Set.mem_univ b⟩ (eulerDerivCLM (m + 1) φ) v‖)]
        exact hsq.trans (add_le_add (mul_le_mul_of_nonneg_left (hsub m v) (by positivity))
          (mul_le_mul_of_nonneg_left (hsub (m + 1) v) (by positivity)))
      have hint_dg : Integrable (fun v ↦ ‖deriv g v‖ ^ 2) volume := by
        rw [show (fun v : ℝ ↦ ‖deriv g v‖ ^ 2) = fun v ↦ ‖(SchwartzMap.derivCLM ℂ ℂ g) v‖ ^ 2 from
          funext fun v ↦ by rw [SchwartzMap.derivCLM_apply]]
        simpa using (SchwartzMap.derivCLM ℂ ℂ g).integrable_norm_pow_mul_norm_sq 0
      have hint_le := integral_mono hint_dg (((integrable_l2Decay_exp a₁ m φ).const_mul _).add
        ((integrable_l2Decay_exp a₁ (m + 1) φ).const_mul _)) hpt
      dsimp only [Pi.add_apply] at hint_le
      rw [integral_add ((integrable_l2Decay_exp a₁ m φ).const_mul _)
          ((integrable_l2Decay_exp a₁ (m + 1) φ).const_mul _),
        integral_const_mul, integral_const_mul, ← l2DecaySeminorm_sq_eq_integral_exp,
        ← l2DecaySeminorm_sq_eq_integral_exp] at hint_le
      refine hint_le.trans ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [mul_nonneg (mul_nonneg ha₁ (apply_nonneg (l2DecaySeminorm a₁ m) φ))
        (apply_nonneg (l2DecaySeminorm a₁ (m + 1)) φ)]
    calc Real.exp (b * u) * ‖ψ (expPosReal u)‖ = ‖g u‖ := hg_norm.symm
      _ ≤ Real.sqrt (∫ v : ℝ, ‖g v‖ ^ 2) + Real.sqrt (∫ v : ℝ, ‖deriv g v‖ ^ 2) :=
          g.norm_le_sqrt_integral_add_sqrt_deriv u
      _ ≤ l2DecaySeminorm a₁ m φ +
            Real.sqrt 2 * (a₁ * l2DecaySeminorm a₁ m φ + l2DecaySeminorm a₁ (m + 1) φ) :=
          add_le_add hL2_g hL2_dg
      _ = _ := by ring
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact hbranch a₁ (abs_of_nonneg ha₁)
  · rw [abs_of_nonpos hu, show a₁ * -u = -a₁ * u by ring]
    exact hbranch (-a₁) (by rw [abs_neg, abs_of_nonneg ha₁])

/-- **Lower bound:** for any `a₀ : ℝ`, `k n : ℕ`, and `a₁ > |a₀|` (in particular `a₁ ≥ |a₀| + 1`),
`ExpDecaySchwartz.seminorm ⟨a₀, _⟩ k n` is bounded by a constant multiple of
`Finset.sup (range (n + 2)) (l2DecaySeminorm a₁)`. -/
theorem seminorm_le_l2DecaySeminorm (a₀ : ℝ) {a₁ : ℝ} (ha : |a₀| < a₁) (k n : ℕ) :
    ∃ C : ℝ≥0, ∀ φ : ExpDecaySchwartz Set.univ,
      seminorm (⟨a₀, Set.mem_univ a₀⟩ : (Set.univ : Set ℝ)) k n φ ≤
        C * ((Finset.range (n + 2)).sup (fun m ↦ l2DecaySeminorm a₁ m)) φ := by
  have ha₁ : 0 ≤ a₁ := (abs_nonneg a₀).trans ha.le
  let c₀ : ℝ := (k.factorial : ℝ) / (a₁ - |a₀|) ^ k
  let c₁ : ℝ := 1 + Real.sqrt 2 * a₁ + Real.sqrt 2
  let K : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |a₀| ^ j
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  refine ⟨⟨K * (c₀ * c₁), by positivity⟩, fun φ ↦ ?_⟩
  set S := ((Finset.range (n + 2)).sup (fun m ↦ l2DecaySeminorm a₁ m)) φ
  have hS : 0 ≤ S := apply_nonneg _ _
  refine seminorm_le_bound ⟨a₀, Set.mem_univ a₀⟩ k n φ
    (mul_nonneg (NNReal.coe_nonneg _) hS) fun u ↦ ?_
  have hnorm_sum :
      ‖u‖ ^ k * ‖iteratedDeriv n (fun v ↦ (Real.exp (a₀ * v) : ℂ) * φ (expPosReal v)) u‖ ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |a₀| ^ j *
          (|u| ^ k * Real.exp (a₀ * u) * ‖eulerDerivCLM (n - j) φ (expPosReal u)‖) := by
    change ‖u‖ ^ k * ‖iteratedDeriv n (weightSchwartz ⟨a₀, Set.mem_univ a₀⟩ φ) u‖ ≤ _
    rw [iteratedDeriv_weightSchwartz ⟨a₀, Set.mem_univ a₀⟩ n φ u]
    calc ‖u‖ ^ k * ‖∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (a₀ : ℂ) ^ j *
            weightSchwartz ⟨a₀, Set.mem_univ a₀⟩ (eulerDerivCLM (n - j) φ) u‖
        ≤ ‖u‖ ^ k * ∑ j ∈ Finset.range (n + 1), ‖(n.choose j : ℂ) * (a₀ : ℂ) ^ j *
            weightSchwartz ⟨a₀, Set.mem_univ a₀⟩ (eulerDerivCLM (n - j) φ) u‖ := by
          gcongr; exact norm_sum_le _ _
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [weightSchwartz_apply, norm_mul, norm_pow, Complex.norm_natCast,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
  refine hnorm_sum.trans ?_
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |a₀| ^ j *
          (|u| ^ k * Real.exp (a₀ * u) * ‖eulerDerivCLM (n - j) φ (expPosReal u)‖)
      ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |a₀| ^ j * (c₀ * (c₁ * S)) := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm1 : n - j ∈ Finset.range (n + 2) := by rw [Finset.mem_range] at hj ⊢; omega
        have hm2 : n - j + 1 ∈ Finset.range (n + 2) := by rw [Finset.mem_range] at hj ⊢; omega
        have hs1 : l2DecaySeminorm a₁ (n - j) φ ≤ S :=
          Seminorm.le_finset_sup_apply (p := fun m ↦ l2DecaySeminorm a₁ m) (x := φ) hm1
        have hs2 : l2DecaySeminorm a₁ (n - j + 1) φ ≤ S :=
          Seminorm.le_finset_sup_apply (p := fun m ↦ l2DecaySeminorm a₁ m) (x := φ) hm2
        have hprod : |u| ^ k * Real.exp (a₀ * u) * ‖eulerDerivCLM (n - j) φ (expPosReal u)‖ ≤
            c₀ * (Real.exp (a₁ * |u|) * ‖eulerDerivCLM (n - j) φ (expPosReal u)‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_abs_mul_exp_le_exp_abs ha k u) (norm_nonneg _)
        refine hprod.trans (mul_le_mul_of_nonneg_left ?_ hc₀)
        have hsob := exp_abs_mul_eulerDeriv_le a₁ ha₁ (n - j) φ u
        nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 1 + Real.sqrt 2 * a₁),
          mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg 2)]
    _ = K * (c₀ * c₁) * S := by rw [← Finset.sum_mul]; ring

/-- Specialization of `seminorm_le_l2DecaySeminorm` for `a₁ ≥ |a₀| + 1`. -/
theorem seminorm_le_l2DecaySeminorm_add_one (a₀ : ℝ) {a₁ : ℝ} (ha : |a₀| + 1 ≤ a₁) (k n : ℕ) :
    ∃ C : ℝ≥0, ∀ φ : ExpDecaySchwartz Set.univ,
      seminorm (⟨a₀, Set.mem_univ a₀⟩ : (Set.univ : Set ℝ)) k n φ ≤
        C * ((Finset.range (n + 2)).sup (fun m ↦ l2DecaySeminorm a₁ m)) φ :=
  seminorm_le_l2DecaySeminorm a₀ (by linarith) k n

/-- Full `ℝ × ℕ`-indexed family of weighted $L^2(dt/t)$ seminorms on
`ExpDecaySchwartz Set.univ`. -/
def l2DecaySeminormFamily : SeminormFamily ℂ (ExpDecaySchwartz Set.univ) (ℝ × ℕ) :=
  fun p ↦ l2DecaySeminorm p.1 p.2

/-- **Topology generation theorem:** for any cofinal sequence `a : ℕ → ℝ`
(`∀ M : ℝ, ∃ k, M ≤ a k`), `fun p : ℕ × ℕ ↦ l2DecaySeminorm (a p.1) p.2` generates the locally
convex topology of `ExpDecaySchwartz Set.univ`. -/
theorem withSeminorms_l2DecaySeminorm_of_cofinal (a : ℕ → ℝ) (ha : ∀ M : ℝ, ∃ k : ℕ, M ≤ a k) :
    WithSeminorms (fun p : ℕ × ℕ ↦ l2DecaySeminorm (a p.1) p.2) := by
  let q : SeminormFamily ℂ (ExpDecaySchwartz Set.univ) (ℕ × ℕ) :=
    fun p ↦ l2DecaySeminorm (a p.1) p.2
  refine (withSeminorms Set.univ).congr (q := q) ?_ ?_
  · rintro ⟨i, m⟩; exact l2DecaySeminorm_le_finset_sup (a i) m
  · rintro ⟨⟨a₀, _⟩, k, n⟩
    obtain ⟨i₀, hi₀⟩ := ha (|a₀| + 1)
    obtain ⟨C, hC⟩ := seminorm_le_l2DecaySeminorm_add_one a₀ hi₀ k n
    classical
    let s : Finset (ℕ × ℕ) := (Finset.range (n + 2)).image fun m ↦ (i₀, m)
    refine ⟨s, C, fun φ ↦ ?_⟩
    have hsup : ((Finset.range (n + 2)).sup (fun m ↦ l2DecaySeminorm (a i₀) m)) φ ≤
        (s.sup q) φ := Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun m hm ↦ by
      have hmem : (i₀, m) ∈ s := Finset.mem_image.mpr ⟨m, hm, rfl⟩
      exact Seminorm.le_def.mp (Finset.le_sup (f := q) hmem) φ
    calc seminormFamily Set.univ (⟨a₀, Set.mem_univ _⟩, k, n) φ
        ≤ (C : ℝ) * ((Finset.range (n + 2)).sup (fun m ↦ l2DecaySeminorm (a i₀) m)) φ := hC φ
      _ ≤ (C : ℝ) * (s.sup q) φ := mul_le_mul_of_nonneg_left hsup C.2

/-- `WithSeminorms` generation for sequences `a : ℕ → ℝ` tending to `+∞`. -/
theorem withSeminorms_l2DecaySeminorm_of_tendsto_atTop (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    WithSeminorms (fun p : ℕ × ℕ ↦ l2DecaySeminorm (a p.1) p.2) :=
  withSeminorms_l2DecaySeminorm_of_cofinal a fun M ↦ (ha.eventually_ge_atTop M).exists

/-- `WithSeminorms` generation for monotone unbounded sequences `a : ℕ → ℝ`. -/
theorem withSeminorms_l2DecaySeminorm_of_monotone (a : ℕ → ℝ)
    (hmono : Monotone a) (hunb : ¬ BddAbove (Set.range a)) :
    WithSeminorms (fun p : ℕ × ℕ ↦ l2DecaySeminorm (a p.1) p.2) := by
  refine withSeminorms_l2DecaySeminorm_of_tendsto_atTop a (tendsto_atTop_atTop.mpr fun M ↦ ?_)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.mp hunb M
  exact ⟨k, fun n hn ↦ hk.le.trans (hmono hn)⟩

/-- `WithSeminorms` generation for sequences `a : ℕ → ℝ` with `EReal` limsup equal to `⊤`. -/
theorem withSeminorms_l2DecaySeminorm_of_limsup_eq_top (a : ℕ → ℝ)
    (hlim : Filter.limsup (fun k : ℕ ↦ (a k : EReal)) atTop = ⊤) :
    WithSeminorms (fun p : ℕ × ℕ ↦ l2DecaySeminorm (a p.1) p.2) :=
  withSeminorms_l2DecaySeminorm_of_cofinal a fun M ↦ by
    have hlt : (M : EReal) < Filter.limsup (fun k : ℕ ↦ (a k : EReal)) atTop := by
      rw [hlim]; exact EReal.coe_lt_top M
    obtain ⟨k, hk⟩ := (Filter.frequently_lt_of_lt_limsup (u := fun k ↦ (a k : EReal))
      (f := atTop) (by isBoundedDefault) hlt).exists
    exact ⟨k, (EReal.coe_lt_coe_iff.mp hk).le⟩

/-- The canonical countable family `l2DecaySeminorm (k : ℝ) m` generates the topology of
`ExpDecaySchwartz Set.univ`. -/
theorem withSeminorms_l2DecaySeminorm :
    WithSeminorms (fun p : ℕ × ℕ ↦ l2DecaySeminorm (p.1 : ℝ) p.2) :=
  withSeminorms_l2DecaySeminorm_of_cofinal (fun k : ℕ ↦ (k : ℝ)) exists_nat_ge

/-- The full `ℝ × ℕ`-indexed family `l2DecaySeminormFamily` generates the topology of
`ExpDecaySchwartz Set.univ`. -/
theorem withSeminorms_l2DecaySeminormFamily : WithSeminorms l2DecaySeminormFamily := by
  refine withSeminorms_l2DecaySeminorm.congr ?_ ?_
  · rintro ⟨a, m⟩; obtain ⟨k, hk⟩ := exists_nat_ge a
    refine ⟨{(k, m)}, 1, fun φ ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]; exact l2DecaySeminorm_mono hk m φ
  · rintro ⟨k, m⟩; exact ⟨{((k : ℝ), m)}, 1, by simp [l2DecaySeminormFamily]⟩

/-- Convergence equivalence in `ExpDecaySchwartz Set.univ` with respect to any cofinal family
`l2DecaySeminorm (a k) m`. -/
theorem tendsto_iff_l2DecaySeminorm_of_cofinal {F : Type*} (a : ℕ → ℝ)
    (ha : ∀ M : ℝ, ∃ k : ℕ, M ≤ a k) (φ : F → ExpDecaySchwartz Set.univ)
    (l : Filter F) (φ₀ : ExpDecaySchwartz Set.univ) : Tendsto φ l (𝓝 φ₀) ↔
      ∀ k m : ℕ, Tendsto (fun x ↦ l2DecaySeminorm (a k) m (φ x - φ₀)) l (𝓝 0) := by
  rw [(withSeminorms_l2DecaySeminorm_of_cofinal a ha).tendsto_nhds φ φ₀]
  constructor
  · intro h k m; rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h (k, m) ε hε] with x hx
    simpa [Real.dist_eq, abs_of_nonneg (apply_nonneg (l2DecaySeminorm (a k) m) _)] using hx
  · rintro h ⟨k, m⟩ ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (h k m)) ε hε] with x hx
    simpa [Real.dist_eq, abs_of_nonneg (apply_nonneg (l2DecaySeminorm (a k) m) _)] using hx

/-- Convergence equivalence in `ExpDecaySchwartz Set.univ` in terms of
`l2DecaySeminorm (k : ℝ) m`. -/
theorem tendsto_iff_l2DecaySeminorm {F : Type*} (φ : F → ExpDecaySchwartz Set.univ)
    (l : Filter F) (φ₀ : ExpDecaySchwartz Set.univ) : Tendsto φ l (𝓝 φ₀) ↔
      ∀ k m : ℕ, Tendsto (fun x ↦ l2DecaySeminorm (k : ℝ) m (φ x - φ₀)) l (𝓝 0) :=
  tendsto_iff_l2DecaySeminorm_of_cofinal (fun k : ℕ ↦ (k : ℝ)) exists_nat_ge φ l φ₀

/-- Characterization of von Neumann boundedness in `ExpDecaySchwartz Set.univ` by uniform
bounds on `l2DecaySeminorm (a k) m` for any cofinal sequence `a : ℕ → ℝ`. -/
theorem isVonNBounded_iff_l2DecaySeminorm_of_cofinal (a : ℕ → ℝ)
    (ha : ∀ M : ℝ, ∃ k : ℕ, M ≤ a k) (S : Set (ExpDecaySchwartz Set.univ)) :
    Bornology.IsVonNBounded ℂ S ↔ ∀ k m : ℕ, ∃ C : ℝ, ∀ φ ∈ S, l2DecaySeminorm (a k) m φ ≤ C := by
  rw [(withSeminorms_l2DecaySeminorm_of_cofinal a ha).isVonNBounded_iff_seminorm_bddAbove]
  simp only [bddAbove_def, forall_mem_image, Prod.forall]

/-- Characterization of von Neumann boundedness in `ExpDecaySchwartz Set.univ` by uniform
bounds on `l2DecaySeminorm (k : ℝ) m`. -/
theorem isVonNBounded_iff_l2DecaySeminorm (S : Set (ExpDecaySchwartz Set.univ)) :
    Bornology.IsVonNBounded ℂ S ↔ ∀ k m : ℕ, ∃ C : ℝ, ∀ φ ∈ S, l2DecaySeminorm (k : ℝ) m φ ≤ C :=
  isVonNBounded_iff_l2DecaySeminorm_of_cofinal (fun k : ℕ ↦ (k : ℝ)) exists_nat_ge S

end EquivalenceAndTopology

/-! ### Concrete Gaussian non-vacuity witness on `ExpDecaySchwartz Set.univ` -/

section NonVacuity

private lemma iteratedDeriv_comp_expPosReal_eq_rPosEulerOp
    (g : _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ g (expPosReal v)) u =
      ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 g) (expPosReal u) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have h1 : deriv (fun v : ℝ ↦ g (expPosReal v)) =
        fun v ↦ (_root_.SchwartzBruhat.rPosEulerOp.1 g) (expPosReal v) := funext fun v ↦ by
      simpa [_root_.SchwartzBruhat.rPosEulerOp_def, expOneParam_rPos_eq] using
        (_root_.SchwartzBruhat.SmoothFun.hasDerivAt_along_oneParam
          PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam g 1 v).deriv
    rw [iteratedDeriv_succ', h1, ih (_root_.SchwartzBruhat.rPosEulerOp.1 g), pow_succ]; rfl

private lemma contDiff_smoothFun_expPosReal (g : _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ g (expPosReal u)) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n generalizing g with
  | zero => exact contDiff_zero.mpr (g.continuous.comp continuous_expPosReal)
  | succ n ih =>
    have hderiv (u : ℝ) : HasDerivAt (fun v : ℝ ↦ g (expPosReal v))
        ((_root_.SchwartzBruhat.rPosEulerOp.1 g) (expPosReal u)) u := by
      simpa [_root_.SchwartzBruhat.rPosEulerOp_def, expOneParam_rPos_eq] using
        _root_.SchwartzBruhat.SmoothFun.hasDerivAt_along_oneParam
          PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam g 1 u
    push_cast
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun u ↦ (hderiv u).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (fun v : ℝ ↦ g (expPosReal v)) =
        fun u ↦ (_root_.SchwartzBruhat.rPosEulerOp.1 g) (expPosReal u) from
      funext fun u ↦ (hderiv u).deriv]
    exact ih (_root_.SchwartzBruhat.rPosEulerOp.1 g)

/-- Embed a strip-weighted Schwartz function from
`StripSchwartzFun ModulatedGroup.nnrealUnits I` into `ExpDecaySchwartz I`. -/
def ofStripSchwartzFun {I : Set ℝ}
    (ϕ : _root_.SchwartzBruhat.StripSchwartzFun
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I) :
    ExpDecaySchwartz I where
  toFun := ϕ
  smooth' := contDiff_smoothFun_expPosReal ϕ.toSmoothFun
  decay' := fun a ha k n ↦ by
    let g := _root_.SchwartzBruhat.SmoothFun.mulNormPow
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits a ϕ.toSmoothFun
    obtain ⟨C, hC⟩ := ϕ.isStripSchwartz' a ha k (_root_.SchwartzBruhat.rPosEulerOp ^ n)
    refine ⟨C, fun u ↦ ?_⟩
    have hfg : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * ϕ (expPosReal v)) =
        fun v : ℝ ↦ g (expPosReal v) := by
      ext v; dsimp only [g]
      rw [_root_.SchwartzBruhat.SmoothFun.mulNormPow_apply,
        _root_.SchwartzBruhat.StripSchwartzFun.toSmoothFun_apply,
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm, log_expPosReal]
    rw [hfg, iteratedDeriv_comp_expPosReal_eq_rPosEulerOp g n u]
    have h1 := hC (expPosReal u)
    rw [PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm, log_expPosReal] at h1
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u)
      (by rw [Real.norm_eq_abs]; linarith) k) (norm_nonneg _)).trans h1

/-- Explicit Gaussian test function `t ↦ exp(-(log t)^2)` in `ExpDecaySchwartz Set.univ`. -/
def gaussianExpDecay : ExpDecaySchwartz Set.univ :=
  ofStripSchwartzFun
    (_root_.SchwartzBruhat.gaussianStripFun
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits Set.univ)

@[simp] theorem gaussianExpDecay_apply (t : ℝ≥0ˣ) :
    gaussianExpDecay t = Complex.exp (-(Real.log ((t : ℝ≥0) : ℝ) : ℂ) ^ 2) := by rfl

private lemma eq_zero_of_iteratedDeriv_eq_zero (φ : ExpDecaySchwartz Set.univ) (m : ℕ)
    (h : ∀ u : ℝ, iteratedDeriv m (fun v ↦ φ (expPosReal v)) u = 0) :
    ∀ u : ℝ, φ (expPosReal u) = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine ih fun u ↦ ?_
    let ψ := eulerDerivCLM m φ
    have hconst : ∀ x y : ℝ, ψ (expPosReal x) = ψ (expPosReal y) :=
      is_const_of_deriv_eq_zero (ψ.smooth'.differentiable (by simp)) fun x ↦ by
        have hx := h x
        rw [iteratedDeriv_succ, ← show (fun v ↦ ψ (expPosReal v)) =
            iteratedDeriv m (fun v ↦ φ (expPosReal v)) from
          funext fun v ↦ eulerDerivCLM_expPosReal m φ v] at hx
        exact hx
    have hlim : Tendsto (fun v : ℝ ↦ ψ (expPosReal v)) atTop (𝓝 0) := by
      let C := seminorm (⟨0, Set.mem_univ 0⟩ : (Set.univ : Set ℝ)) 1 0 ψ
      refine squeeze_zero_norm' (a := fun v : ℝ ↦ C / v) ?_
        (by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
      have h1 := le_seminorm (⟨0, Set.mem_univ 0⟩ : (Set.univ : Set ℝ)) 1 0 ψ v
      rw [pow_one, iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos hv] at h1
      simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
      rw [le_div_iff₀ hv, mul_comm]; exact h1
    rw [← eulerDerivCLM_expPosReal m φ u]
    exact tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ψ (expPosReal u)) atTop (𝓝 (ψ (expPosReal u))))
      (hlim.congr fun v ↦ hconst v u)

/-- Every `l2DecaySeminorm a m` is strictly positive on `gaussianExpDecay`. -/
theorem l2DecaySeminorm_gaussianExpDecay_pos (a : ℝ) (m : ℕ) :
    0 < l2DecaySeminorm a m gaussianExpDecay := by
  by_contra hle; push Not at hle
  have hsq : l2DecaySeminorm a m gaussianExpDecay ^ 2 = 0 := by
    rw [le_antisymm hle (apply_nonneg _ _), zero_pow two_ne_zero]
  rw [l2DecaySeminorm_sq_eq_integral_exp] at hsq
  have hcont : Continuous (fun u : ℝ ↦
      ‖iteratedDeriv m (fun v ↦ gaussianExpDecay (expPosReal v)) u‖ ^ 2 *
        Real.exp (2 * a * |u|)) :=
    (((contDiff_iteratedDeriv_of_infty gaussianExpDecay.smooth' m).continuous.norm).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hae := (integral_eq_zero_iff_of_nonneg (fun u ↦ mul_nonneg (sq_nonneg _)
    (Real.exp_pos _).le) (integrable_l2Decay_exp a m gaussianExpDecay)).mp hsq
  have hall := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae)
  have hzero : ∀ u : ℝ, iteratedDeriv m (fun v ↦ gaussianExpDecay (expPosReal v)) u = 0 := by
    intro u; rcases mul_eq_zero.mp (hall u) with h1 | h2
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · exact absurd h2 (Real.exp_ne_zero _)
  have h1 := eq_zero_of_iteratedDeriv_eq_zero gaussianExpDecay m hzero 0
  simp [gaussianExpDecay_apply] at h1

end NonVacuity

end ExpDecaySchwartz

end HarmonicAnalysis.SchwartzBruhat
