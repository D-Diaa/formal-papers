/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Linear Mixture Paths, Partial-Transport Displacement Bounds, and Log-Density Regularity

This module develops linear mixture paths between measures, uniform `C^0`, `C^1`, and `C^2`
regularity bounds for the corresponding log-density interpolation, partial-transport Wasserstein
displacement bounds along the mixture path, and exact sharpness witnesses on `ℝ`.

Given two measures `μ, ν` on a measurable space `X` and `t ∈ [0, 1]`, the linear mixture path
`MeasureTheory.measureLine μ ν t = ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν`
preserves probability measures and, for exponential densities `exp ∘ f` and `exp ∘ g`, has
log-density `MeasureTheory.logDensityLine f g t x = log ((1 - t) * exp (f x) + t * exp (g x))`.
For `C^k` log-densities `f, g : E → ℝ` on a real normed space `E`, `logDensityLine f g t` is `C^k`
with first Fréchet derivative equal to a convex combination of `fderiv ℝ f x` and `fderiv ℝ g x`,
and second Fréchet derivative differing from the same convex combination of `D² f` and `D² g` by a
rank-one symmetric variance term whose weight `θ (1 - θ)` is bounded by `1 / 4`, yielding the
uniform `C^2` bound `C₂ + C₁ ^ 2`.

Along `measureLine μ ν`, `TauCeti.wassersteinEDist_smul_add_smul_rpow_le` and
`TauCeti.wassersteinEDist_finset_sum_smul_rpow_le` yield the partial-transport displacement
estimates `W_p(μ, measureLine μ ν t)^p ≤ t · W_p(μ, ν)^p`,
`W_p(measureLine μ ν t, ν)^p ≤ (1 - t) · W_p(μ, ν)^p`, and the two-point segment bound
`W_p(measureLine μ ν s, measureLine μ ν t)^p ≤ |s - t| · W_p(μ, ν)^p`.

## Main declarations

- **Linear mixture path & log-density path**: `MeasureTheory.measureLine`,
  `MeasureTheory.measureLine_def`, `MeasureTheory.measureLine_zero`,
  `MeasureTheory.measureLine_one`, `MeasureTheory.measureLine_self`,
  `MeasureTheory.measureLine_comm`, `MeasureTheory.isProbabilityMeasure_measureLine`,
  `MeasureTheory.logDensityLine`, `MeasureTheory.logDensityLine_def`,
  `MeasureTheory.logDensityLine_zero`, `MeasureTheory.logDensityLine_one`,
  `MeasureTheory.logDensityLine_self`, `MeasureTheory.measureLine_withDensity`.
- **Uniform `C^0`, `C^1`, and `C^2` log-density regularity**:
  `MeasureTheory.exp_mixture_pos`, `MeasureTheory.abs_logDensityLine_le`,
  `MeasureTheory.contDiffAt_logDensityLine`, `MeasureTheory.contDiffOn_logDensityLine`,
  `MeasureTheory.contDiff_logDensityLine`,
  `MeasureTheory.fderiv_logDensityLine`, `MeasureTheory.norm_fderiv_logDensityLine_le`,
  `MeasureTheory.fderiv_fderiv_logDensityLine_apply`,
  `MeasureTheory.abs_fderiv_fderiv_logDensityLine_le`,
  `MeasureTheory.norm_fderiv_fderiv_logDensityLine_le`.
- **Partial-transport Wasserstein displacement bounds**:
  `MeasureTheory.wassersteinEDist_measureLine_right_rpow_le`,
  `MeasureTheory.wassersteinEDist_measureLine_right_le_mul`,
  `MeasureTheory.wassersteinEDist_measureLine_right_le`,
  `MeasureTheory.wassersteinEDist_measureLine_left_rpow_le`,
  `MeasureTheory.wassersteinEDist_measureLine_left_le_mul`,
  `MeasureTheory.wassersteinEDist_measureLine_rpow_le`,
  `MeasureTheory.wassersteinEDist_measureLine_le_mul`,
  `MeasureTheory.wassersteinEDist_one_measureLine_le_two`,
  `MeasureTheory.wassersteinEDist_two_measureLine_right_rpow_le`.
- **Exact attainment & sharpness witnesses on `ℝ`**:
  `MeasureTheory.wassersteinEDist_two_dirac_measureLine_rpow_eq`,
  `MeasureTheory.deriv_deriv_logDensityLine_linear_half_zero`.
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Linear Mixture Path of Measures and Log-Density Interpolation -/

section MeasureLine

variable {X : Type*} [MeasurableSpace X]

/-- The linear mixture path `(1 - t) • μ + t • ν` between two measures `μ` and `ν`,
with nonnegative extended weights `ENNReal.ofReal (1 - t)` and `ENNReal.ofReal t`. -/
def measureLine (μ ν : Measure X) (t : ℝ) : Measure X :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν

theorem measureLine_def (μ ν : Measure X) (t : ℝ) :
    measureLine μ ν t = ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν := by
  rfl

@[simp, grind =]
theorem measureLine_zero (μ ν : Measure X) : measureLine μ ν 0 = μ := by
  simp [measureLine]

@[simp, grind =]
theorem measureLine_one (μ ν : Measure X) : measureLine μ ν 1 = ν := by
  simp [measureLine]

@[simp]
theorem measureLine_self (μ : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    measureLine μ μ t = μ := by
  rw [measureLine, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel,
    ENNReal.ofReal_one, one_smul]

theorem measureLine_comm (μ ν : Measure X) (t : ℝ) :
    measureLine μ ν (1 - t) = measureLine ν μ t := by
  simp only [measureLine, sub_sub_cancel, add_comm]

/-- A convex combination `measureLine μ ν t` (`t ∈ [0, 1]`) of two probability measures is a
probability measure. -/
theorem isProbabilityMeasure_measureLine (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (measureLine μ ν t) where
  measure_univ := by
    rw [measureLine, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
      Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel,
      ENNReal.ofReal_one]

end MeasureLine

section LogDensityLine

variable {X : Type*}

/-- The log-density interpolation `x ↦ log ((1 - t) * exp (f x) + t * exp (g x))` corresponding to
the linear mixture of measures with exponential densities `exp ∘ f` and `exp ∘ g`. -/
def logDensityLine (f g : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  Real.log ((1 - t) * Real.exp (f x) + t * Real.exp (g x))

theorem logDensityLine_def (f g : X → ℝ) (t : ℝ) (x : X) :
    logDensityLine f g t x = Real.log ((1 - t) * Real.exp (f x) + t * Real.exp (g x)) := by
  rfl

@[simp, grind =]
theorem logDensityLine_zero (f g : X → ℝ) (x : X) :
    logDensityLine f g 0 x = f x := by
  simp [logDensityLine]

@[simp, grind =]
theorem logDensityLine_one (f g : X → ℝ) (x : X) :
    logDensityLine f g 1 x = g x := by
  simp [logDensityLine]

@[simp, grind =]
theorem logDensityLine_self (f : X → ℝ) (t : ℝ) (x : X) :
    logDensityLine f f t x = f x := by
  rw [logDensityLine, ← add_mul, sub_add_cancel, one_mul, Real.log_exp]

/-- For every `t ∈ [0, 1]`, the exponential mixture `(1 - t) * exp a + t * exp b` is strictly
positive. -/
theorem exp_mixture_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    0 < (1 - t) * Real.exp a + t * Real.exp b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [Real.exp_pos]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos a).le)
      (mul_pos ht_pos (Real.exp_pos b))

/-- The linear mixture of two measures with exponential densities `exp ∘ f` and `exp ∘ g` with
respect to a common reference measure `m` has density `exp ∘ logDensityLine f g t`. -/
theorem measureLine_withDensity [MeasurableSpace X] (m : Measure X) {f g : X → ℝ}
    (hf : AEMeasurable f m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    measureLine (m.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x)))
        (m.withDensity fun x ↦ ENNReal.ofReal (Real.exp (g x))) t =
      m.withDensity fun x ↦ ENNReal.ofReal (Real.exp (logDensityLine f g t x)) := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 ≤ t := ht.1
  rw [measureLine, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  have hmeas : AEMeasurable (ENNReal.ofReal (1 - t) • fun x ↦ ENNReal.ofReal (Real.exp (f x))) m :=
    (hf.exp.ennreal_ofReal).const_smul _
  refine Measure.ext fun s hs ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    withDensity_apply _ hs, ← lintegral_add_left' hmeas.restrict]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (mul_nonneg h1 (Real.exp_pos _).le) (mul_nonneg h2 (Real.exp_pos _).le),
    logDensityLine, Real.exp_log (exp_mixture_pos ht (f x) (g x))]

end LogDensityLine

/-! ### 2. Uniform `C^0`, `C^1`, and `C^2` Regularity of `logDensityLine` -/

section LogDensityRegularity

/-- Pointwise `C^0` bound for `logDensityLine`: if `|f x| ≤ C` and `|g x| ≤ C`, then
`|logDensityLine f g t x| ≤ C` for all `t ∈ [0, 1]`. -/
theorem abs_logDensityLine_le {X : Type*} {f g : X → ℝ} {t C : ℝ} {x : X}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : |f x| ≤ C) (hg : |g x| ≤ C) :
    |logDensityLine f g t x| ≤ C := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h2 : 0 ≤ t := ht.1
  have hpos : 0 < (1 - t) * Real.exp (f x) + t * Real.exp (g x) :=
    exp_mixture_pos ht (f x) (g x)
  have hf_le : f x ≤ C := (le_abs_self _).trans hf
  have hg_le : g x ≤ C := (le_abs_self _).trans hg
  have hneg_f : -C ≤ f x := neg_le.mp ((neg_le_abs _).trans hf)
  have hneg_g : -C ≤ g x := neg_le.mp ((neg_le_abs _).trans hg)
  have hupper : (1 - t) * Real.exp (f x) + t * Real.exp (g x) ≤ Real.exp C := by
    calc (1 - t) * Real.exp (f x) + t * Real.exp (g x)
        ≤ (1 - t) * Real.exp C + t * Real.exp C :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hf_le) h1)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg_le) h2)
      _ = Real.exp C := by ring
  have hlower : Real.exp (-C) ≤ (1 - t) * Real.exp (f x) + t * Real.exp (g x) := by
    calc Real.exp (-C)
        = (1 - t) * Real.exp (-C) + t * Real.exp (-C) := by ring
      _ ≤ (1 - t) * Real.exp (f x) + t * Real.exp (g x) :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_f) h1)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_g) h2)
  rw [logDensityLine, abs_le]
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-C)) hlower,
    by simpa only [Real.log_exp] using Real.log_le_log hpos hupper⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `logDensityLine f g t` inherits `C^n` smoothness at `x` from `f` and `g` for every
`t ∈ [0, 1]`. -/
theorem contDiffAt_logDensityLine {n : WithTop ℕ∞} {f g : E → ℝ} {t : ℝ} {x : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (logDensityLine f g t) x :=
  ((contDiffAt_const.mul hf.exp).add (contDiffAt_const.mul hg.exp)).log
    (exp_mixture_pos ht (f x) (g x)).ne'

/-- `logDensityLine f g t` inherits `C^n` smoothness on a set `s` from `f` and `g` for every
`t ∈ [0, 1]`. -/
theorem contDiffOn_logDensityLine {n : WithTop ℕ∞} {f g : E → ℝ} {s : Set E} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (logDensityLine f g t) s :=
  ((contDiffOn_const.mul hf.exp).add (contDiffOn_const.mul hg.exp)).log fun x _ ↦
    (exp_mixture_pos ht (f x) (g x)).ne'

/-- `logDensityLine f g t` inherits global `C^n` smoothness from `f` and `g` for every
`t ∈ [0, 1]`. -/
theorem contDiff_logDensityLine {n : WithTop ℕ∞} {f g : E → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (logDensityLine f g t) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_logDensityLine ht hf.contDiffAt hg.contDiffAt

private lemma hasFDerivAt_exp_mixture {f g : E → ℝ} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y ↦ (1 - t) * Real.exp (f y) + t * Real.exp (g y))
      (((1 - t) * Real.exp (f x)) • fderiv ℝ f x + (t * Real.exp (g x)) • fderiv ℝ g x) x := by
  have h1 : HasFDerivAt (fun y ↦ (1 - t) * Real.exp (f y))
      (((1 - t) * Real.exp (f x)) • fderiv ℝ f x) x := by
    simpa only [smul_smul] using (hf.hasFDerivAt.exp).const_mul (1 - t)
  have h2 : HasFDerivAt (fun y ↦ t * Real.exp (g y))
      ((t * Real.exp (g x)) • fderiv ℝ g x) x := by
    simpa only [smul_smul] using (hg.hasFDerivAt.exp).const_mul t
  exact h1.add h2

/-- First Fréchet derivative of `logDensityLine f g t`: it is the convex combination
`θ • fderiv ℝ f x + (1 - θ) • fderiv ℝ g x` with posterior mixture weight
`θ = (1 - t) * exp (f x) / ((1 - t) * exp (f x) + t * exp (g x))`. -/
theorem fderiv_logDensityLine {f g : E → ℝ} {t : ℝ} {x : E} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (logDensityLine f g t) x =
      ((1 - t) * Real.exp (f x) / ((1 - t) * Real.exp (f x) + t * Real.exp (g x))) •
          fderiv ℝ f x +
        (t * Real.exp (g x) / ((1 - t) * Real.exp (f x) + t * Real.exp (g x))) •
          fderiv ℝ g x := by
  have hpos := exp_mixture_pos ht (f x) (g x)
  have hlog := (hasFDerivAt_exp_mixture (t := t) hf hg).log hpos.ne'
  rw [show logDensityLine f g t =
      fun y ↦ Real.log ((1 - t) * Real.exp (f y) + t * Real.exp (g y)) from rfl, hlog.fderiv]
  simp only [smul_add, smul_smul, inv_mul_eq_div]

/-- Uniform `C^1` bound for `logDensityLine`: if `‖fderiv ℝ f x‖ ≤ C₁` and `‖fderiv ℝ g x‖ ≤ C₁`,
then `‖fderiv ℝ (logDensityLine f g t) x‖ ≤ C₁` for every `t ∈ [0, 1]`. -/
theorem norm_fderiv_logDensityLine_le {f g : E → ℝ} {t C₁ : ℝ} {x : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hDf : ‖fderiv ℝ f x‖ ≤ C₁) (hDg : ‖fderiv ℝ g x‖ ≤ C₁) :
    ‖fderiv ℝ (logDensityLine f g t) x‖ ≤ C₁ := by
  have hpos := exp_mixture_pos ht (f x) (g x)
  set a := (1 - t) * Real.exp (f x)
  set b := t * Real.exp (g x)
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos _).le
  have hb : 0 ≤ b := mul_nonneg ht.1 (Real.exp_pos _).le
  have hθ₁ : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
  have hθ₂ : 0 ≤ b / (a + b) := div_nonneg hb hpos.le
  have hsum : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self hpos.ne']
  rw [fderiv_logDensityLine ht hf hg]
  calc ‖(a / (a + b)) • fderiv ℝ f x + (b / (a + b)) • fderiv ℝ g x‖
      ≤ ‖(a / (a + b)) • fderiv ℝ f x‖ + ‖(b / (a + b)) • fderiv ℝ g x‖ := norm_add_le _ _
    _ = (a / (a + b)) * ‖fderiv ℝ f x‖ + (b / (a + b)) * ‖fderiv ℝ g x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₁, Real.norm_of_nonneg hθ₂]
    _ ≤ (a / (a + b)) * C₁ + (b / (a + b)) * C₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hDf hθ₁) (mul_le_mul_of_nonneg_left hDg hθ₂)
    _ = C₁ := by rw [← add_mul, hsum, one_mul]

private lemma hasFDerivAt_posteriorWeight {f g : E → ℝ} {t : ℝ} {x : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    let w : E → ℝ := fun y ↦
      (1 - t) * Real.exp (f y) / ((1 - t) * Real.exp (f y) + t * Real.exp (g y))
    HasFDerivAt w ((w x * (1 - w x)) • (fderiv ℝ f x - fderiv ℝ g x)) x := by
  intro w
  set a := (1 - t) * Real.exp (f x)
  set b := t * Real.exp (g x)
  have hpos : 0 < a + b := exp_mixture_pos ht (f x) (g x)
  have hnum : HasFDerivAt (fun y ↦ (1 - t) * Real.exp (f y)) (a • fderiv ℝ f x) x := by
    simpa only [a, smul_smul] using (hf.hasFDerivAt.exp).const_mul (1 - t)
  have hden : HasFDerivAt (fun y ↦ (1 - t) * Real.exp (f y) + t * Real.exp (g y))
      (a • fderiv ℝ f x + b • fderiv ℝ g x) x :=
    hasFDerivAt_exp_mixture hf hg
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hden
  have hprod := hnum.mul hinv
  have hprod' : HasFDerivAt w _ x :=
    hprod.congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp only [w, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv])
  refine hprod'.congr_fderiv ?_
  ext u
  have hwx : w x = a / (a + b) := rfl
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply,
    hwx, show (1 - t) * Real.exp (f x) = a from rfl,
    show t * Real.exp (g x) = b from rfl]
  field_simp [hpos.ne']
  ring

/-- Second Fréchet derivative formula for `logDensityLine f g t`: the Hessian decomposes into the
posterior-weighted average of the Hessians of `f` and `g` plus the rank-one variance term
`θ * (1 - θ) * (Df u - Dg u) * (Df v - Dg v)`. -/
theorem fderiv_fderiv_logDensityLine_apply {f g : E → ℝ} {t : ℝ} {x : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    let θ := (1 - t) * Real.exp (f x) / ((1 - t) * Real.exp (f x) + t * Real.exp (g x))
    fderiv ℝ (fderiv ℝ (logDensityLine f g t)) x u v =
      θ * fderiv ℝ (fderiv ℝ f) x u v + (1 - θ) * fderiv ℝ (fderiv ℝ g) x u v +
        θ * (1 - θ) * (fderiv ℝ f x u - fderiv ℝ g x u) * (fderiv ℝ f x v - fderiv ℝ g x v) := by
  intro θ
  let w : E → ℝ := fun y ↦
    (1 - t) * Real.exp (f y) / ((1 - t) * Real.exp (f y) + t * Real.exp (g y))
  have hf_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have hg_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y :=
    (hg.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide)
  have heq : fderiv ℝ (logDensityLine f g t) =ᶠ[nhds x]
      fun y ↦ w y • fderiv ℝ f y + (1 - w y) • fderiv ℝ g y := by
    filter_upwards [hf_diff, hg_diff] with y hfy hgy
    rw [fderiv_logDensityLine ht hfy hgy]
    have hpos_y := exp_mixture_pos ht (f y) (g y)
    have h1wy : 1 - w y =
        t * Real.exp (g y) / ((1 - t) * Real.exp (f y) + t * Real.exp (g y)) := by
      simp only [w]
      field_simp [hpos_y.ne']
      ring
    rw [h1wy]
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hw : HasFDerivAt w ((θ * (1 - θ)) • (fderiv ℝ f x - fderiv ℝ g x)) x :=
    hasFDerivAt_posteriorWeight ht (hf.differentiableAt (by decide))
      (hg.differentiableAt (by decide))
  have h1w : HasFDerivAt (fun y ↦ 1 - w y)
      (-((θ * (1 - θ)) • (fderiv ℝ f x - fderiv ℝ g x))) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub hw |>.congr_fderiv (by simp)
  have hterm1 := hw.smul hf1.hasFDerivAt
  have hterm2 := h1w.smul hg1.hasFDerivAt
  have hsum := (hterm1.add hterm2).congr_of_eventuallyEq (heq.mono fun y hy ↦ by
    change fderiv ℝ (logDensityLine f g t) y = w y • fderiv ℝ f y + (1 - w y) • fderiv ℝ g y
    exact hy)
  rw [hsum.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    sub_apply, smul_eq_mul, w, θ]
  ring

/-- Uniform pointwise bilinear `C^2` bound for `logDensityLine`: if `f` and `g` are `C^2` at `x`
with `‖Df(x)‖, ‖Dg(x)‖ ≤ C₁` and `‖D²f(x)‖, ‖D²g(x)‖ ≤ C₂`, then for every `t ∈ [0, 1]` and all
directions `u, v : E`, `|D²(logDensityLine f g t)(x)(u, v)| ≤ (C₂ + C₁ ^ 2) * ‖u‖ * ‖v‖`. -/
theorem abs_fderiv_fderiv_logDensityLine_le {f g : E → ℝ} {t C₁ C₂ : ℝ} {x : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hDf : ‖fderiv ℝ f x‖ ≤ C₁) (hDg : ‖fderiv ℝ g x‖ ≤ C₁)
    (hD2f : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) (hD2g : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂)
    (u v : E) :
    |fderiv ℝ (fderiv ℝ (logDensityLine f g t)) x u v| ≤ (C₂ + C₁ ^ 2) * ‖u‖ * ‖v‖ := by
  set a := (1 - t) * Real.exp (f x)
  set b := t * Real.exp (g x)
  have hpos : 0 < a + b := exp_mixture_pos ht (f x) (g x)
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos _).le
  have hb : 0 ≤ b := mul_nonneg ht.1 (Real.exp_pos _).le
  set θ := a / (a + b)
  have hθ0 : 0 ≤ θ := div_nonneg ha hpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (le_add_of_nonneg_right hb)
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hprod : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans hDf
  have hhess (φ : E → ℝ) (hφ : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C₂) :
      |fderiv ℝ (fderiv ℝ φ) x u v| ≤ C₂ * ‖u‖ * ‖v‖ := by
    calc |fderiv ℝ (fderiv ℝ φ) x u v|
        = ‖fderiv ℝ (fderiv ℝ φ) x u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ φ) x u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg v)
      _ ≤ (C₂ * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφ (norm_nonneg u)) (norm_nonneg v)
      _ = C₂ * ‖u‖ * ‖v‖ := rfl
  have hdiff (w : E) : |fderiv ℝ f x w - fderiv ℝ g x w| ≤ 2 * C₁ * ‖w‖ := by
    calc |fderiv ℝ f x w - fderiv ℝ g x w|
        ≤ |fderiv ℝ f x w| + |fderiv ℝ g x w| := abs_sub _ _
      _ = ‖fderiv ℝ f x w‖ + ‖fderiv ℝ g x w‖ := by simp only [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ f x‖ * ‖w‖ + ‖fderiv ℝ g x‖ * ‖w‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ w) (ContinuousLinearMap.le_opNorm _ w)
      _ ≤ C₁ * ‖w‖ + C₁ * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hDf (norm_nonneg w))
            (mul_le_mul_of_nonneg_right hDg (norm_nonneg w))
      _ = 2 * C₁ * ‖w‖ := by ring
  rw [fderiv_fderiv_logDensityLine_apply ht hf hg u v]
  have hvar : |θ * (1 - θ) * (fderiv ℝ f x u - fderiv ℝ g x u) *
      (fderiv ℝ f x v - fderiv ℝ g x v)| ≤ C₁ ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hθ0 h1θ0)]
    have hdu := hdiff u
    have hdv := hdiff v
    calc θ * (1 - θ) * |fderiv ℝ f x u - fderiv ℝ g x u| * |fderiv ℝ f x v - fderiv ℝ g x v|
        ≤ (1 / 4) * (2 * C₁ * ‖u‖) * (2 * C₁ * ‖v‖) := by gcongr
      _ = C₁ ^ 2 * ‖u‖ * ‖v‖ := by ring
  calc |θ * fderiv ℝ (fderiv ℝ f) x u v + (1 - θ) * fderiv ℝ (fderiv ℝ g) x u v +
          θ * (1 - θ) * (fderiv ℝ f x u - fderiv ℝ g x u) * (fderiv ℝ f x v - fderiv ℝ g x v)|
      ≤ |θ * fderiv ℝ (fderiv ℝ f) x u v + (1 - θ) * fderiv ℝ (fderiv ℝ g) x u v| +
          |θ * (1 - θ) * (fderiv ℝ f x u - fderiv ℝ g x u) * (fderiv ℝ f x v - fderiv ℝ g x v)| :=
        abs_add_le _ _
    _ ≤ |θ * fderiv ℝ (fderiv ℝ f) x u v| + |(1 - θ) * fderiv ℝ (fderiv ℝ g) x u v| +
          C₁ ^ 2 * ‖u‖ * ‖v‖ :=
        add_le_add (abs_add_le _ _) hvar
    _ = θ * |fderiv ℝ (fderiv ℝ f) x u v| + (1 - θ) * |fderiv ℝ (fderiv ℝ g) x u v| +
          C₁ ^ 2 * ‖u‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg h1θ0]
    _ ≤ θ * (C₂ * ‖u‖ * ‖v‖) + (1 - θ) * (C₂ * ‖u‖ * ‖v‖) + C₁ ^ 2 * ‖u‖ * ‖v‖ := by
        gcongr
        · exact hhess f hD2f
        · exact hhess g hD2g
    _ = (C₂ + C₁ ^ 2) * ‖u‖ * ‖v‖ := by ring

/-- Operator-norm form of `abs_fderiv_fderiv_logDensityLine_le`: under the same hypotheses,
`‖fderiv ℝ (fderiv ℝ (logDensityLine f g t)) x‖ ≤ C₂ + C₁ ^ 2`. -/
theorem norm_fderiv_fderiv_logDensityLine_le {f g : E → ℝ} {t C₁ C₂ : ℝ} {x : E}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hDf : ‖fderiv ℝ f x‖ ≤ C₁) (hDg : ‖fderiv ℝ g x‖ ≤ C₁)
    (hD2f : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) (hD2g : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂) :
    ‖fderiv ℝ (fderiv ℝ (logDensityLine f g t)) x‖ ≤ C₂ + C₁ ^ 2 := by
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans hD2f
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa only [Real.norm_eq_abs, mul_assoc] using
    abs_fderiv_fderiv_logDensityLine_le ht hf hg hDf hDg hD2f hD2g u v

end LogDensityRegularity

/-! ### 3. Partial-Transport Wasserstein Displacement Bounds along `measureLine` -/

section WassersteinDisplacement

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- **Right-endpoint partial-transport displacement bound.** For any finite nonzero exponent `p`
and `t ∈ [0, 1]`, the `p`-th power of `W_p(μ, (1 - t) μ + t ν)` is at most `t · W_p(μ, ν)^p`. -/
theorem wassersteinEDist_measureLine_right_rpow_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p μ (measureLine μ ν t) ^ p.toReal ≤
      ENNReal.ofReal t * TauCeti.wassersteinEDist p μ ν ^ p.toReal := by
  have hsum : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have hle := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := p) hd hsum μ μ ν
  rw [TauCeti.wassersteinEDist_self_of_measurable_edist hd p μ,
    ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp), mul_zero, zero_add] at hle
  exact hle

/-- Root form of `wassersteinEDist_measureLine_right_rpow_le`:
`W_p(μ, measureLine μ ν t) ≤ t^(1/p) · W_p(μ, ν)`. -/
theorem wassersteinEDist_measureLine_right_le_mul
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p μ (measureLine μ ν t) ≤
      ENNReal.ofReal (t ^ p.toReal⁻¹) * TauCeti.wassersteinEDist p μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hle := ENNReal.rpow_le_rpow
    (wassersteinEDist_measureLine_right_rpow_le hd hp0 hp μ ν ht) (inv_nonneg.mpr hr.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg ht.1 (inv_nonneg.mpr hr.le)] at hle
  exact hle

/-- Contraction along the mixture segment: `W_p(μ, measureLine μ ν t) ≤ W_p(μ, ν)` for all
`t ∈ [0, 1]` and finite nonzero `p`. -/
theorem wassersteinEDist_measureLine_right_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p μ (measureLine μ ν t) ≤ TauCeti.wassersteinEDist p μ ν := by
  have hr : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  calc TauCeti.wassersteinEDist p μ (measureLine μ ν t)
      ≤ ENNReal.ofReal (t ^ p.toReal⁻¹) * TauCeti.wassersteinEDist p μ ν :=
        wassersteinEDist_measureLine_right_le_mul hd hp0 hp μ ν ht
    _ ≤ 1 * TauCeti.wassersteinEDist p μ ν := by
        gcongr
        calc ENNReal.ofReal (t ^ p.toReal⁻¹)
            ≤ ENNReal.ofReal (1 ^ p.toReal⁻¹) :=
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1 ht.2 hr)
          _ = 1 := by simp
    _ = TauCeti.wassersteinEDist p μ ν := one_mul _

/-- **Left-endpoint partial-transport displacement bound.** For any finite nonzero exponent `p`
and `t ∈ [0, 1]`, `W_p((1 - t) μ + t ν, ν)^p ≤ (1 - t) · W_p(μ, ν)^p`. -/
theorem wassersteinEDist_measureLine_left_rpow_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p (measureLine μ ν t) ν ^ p.toReal ≤
      ENNReal.ofReal (1 - t) * TauCeti.wassersteinEDist p μ ν ^ p.toReal := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  rw [TauCeti.wassersteinEDist_comm hd p (measureLine μ ν t) ν,
    TauCeti.wassersteinEDist_comm hd p μ ν, ← measureLine_comm ν μ t]
  exact wassersteinEDist_measureLine_right_rpow_le hd hp0 hp ν μ ht'

/-- Root form of `wassersteinEDist_measureLine_left_rpow_le`:
`W_p(measureLine μ ν t, ν) ≤ (1 - t)^(1/p) · W_p(μ, ν)`. -/
theorem wassersteinEDist_measureLine_left_le_mul
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p (measureLine μ ν t) ν ≤
      ENNReal.ofReal ((1 - t) ^ p.toReal⁻¹) * TauCeti.wassersteinEDist p μ ν := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  rw [TauCeti.wassersteinEDist_comm hd p (measureLine μ ν t) ν,
    TauCeti.wassersteinEDist_comm hd p μ ν, ← measureLine_comm ν μ t]
  exact wassersteinEDist_measureLine_right_le_mul hd hp0 hp ν μ ht'

private lemma wassersteinEDist_measureLine_rpow_le_of_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s ≤ t) :
    TauCeti.wassersteinEDist p (measureLine μ ν s) (measureLine μ ν t) ^ p.toReal ≤
      ENNReal.ofReal (t - s) * TauCeti.wassersteinEDist p μ ν ^ p.toReal := by
  let a : Fin 3 → ℝ≥0∞ := ![ENNReal.ofReal (1 - t), ENNReal.ofReal (t - s), ENNReal.ofReal s]
  let m₁ : Fin 3 → Measure X := ![μ, μ, ν]
  let m₂ : Fin 3 → Measure X := ![μ, ν, ν]
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin 3)), a i ≠ ∞ := by
    intro i _
    fin_cases i <;> exact ENNReal.ofReal_ne_top
  have h1 : ∑ i : Fin 3, a i • m₁ i = measureLine μ ν s := by
    rw [Fin.sum_univ_three]
    simp only [a, m₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hst)]
    have : (1 - t) + (t - s) = 1 - s := by ring
    rw [this, measureLine]
  have h2 : ∑ i : Fin 3, a i • m₂ i = measureLine μ ν t := by
    rw [Fin.sum_univ_three]
    simp only [a, m₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hst) hs.1]
    have : (t - s) + s = t := by ring
    rw [this, measureLine]
  have hle := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le hd hp0 hp Finset.univ ha m₁ m₂
  rw [h1, h2, Fin.sum_univ_three] at hle
  simp only [a, m₁, m₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons,
    TauCeti.wassersteinEDist_self_of_measurable_edist hd p μ,
    TauCeti.wassersteinEDist_self_of_measurable_edist hd p ν,
    ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp), mul_zero, zero_add, add_zero] at hle
  exact hle

/-- **Two-point segment Hölder displacement bound.** For any finite nonzero exponent `p` and
`s, t ∈ [0, 1]`, `W_p(measureLine μ ν s, measureLine μ ν t)^p ≤ |s - t| · W_p(μ, ν)^p`. -/
theorem wassersteinEDist_measureLine_rpow_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p (measureLine μ ν s) (measureLine μ ν t) ^ p.toReal ≤
      ENNReal.ofReal |s - t| * TauCeti.wassersteinEDist p μ ν ^ p.toReal := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact wassersteinEDist_measureLine_rpow_le_of_le hd hp0 hp μ ν hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts), TauCeti.wassersteinEDist_comm hd]
    exact wassersteinEDist_measureLine_rpow_le_of_le hd hp0 hp μ ν ht hs hts

/-- Root form of `wassersteinEDist_measureLine_rpow_le`:
`W_p(measureLine μ ν s, measureLine μ ν t) ≤ |s - t|^(1/p) · W_p(μ, ν)`. -/
theorem wassersteinEDist_measureLine_le_mul
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ ν : Measure X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist p (measureLine μ ν s) (measureLine μ ν t) ≤
      ENNReal.ofReal (|s - t| ^ p.toReal⁻¹) * TauCeti.wassersteinEDist p μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hle := ENNReal.rpow_le_rpow
    (wassersteinEDist_measureLine_rpow_le hd hp0 hp μ ν hs ht) (inv_nonneg.mpr hr.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (inv_nonneg.mpr hr.le)] at hle
  exact hle

/-- Specialization to `p = 2` for the right-endpoint displacement bound:
`W_2(μ, measureLine μ ν t)^2 ≤ t · W_2(μ, ν)^2`. -/
theorem wassersteinEDist_two_measureLine_right_rpow_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 2 μ (measureLine μ ν t) ^ (2 : ℝ) ≤
      ENNReal.ofReal t * TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  simpa only [ENNReal.toReal_ofNat] using
    wassersteinEDist_measureLine_right_rpow_le hd (p := 2) two_ne_zero (by simp) μ ν ht

/-- Comparison `W_1(μ, measureLine μ ν t) ≤ W_2(μ, measureLine μ ν t)` for any probability measure
`μ`. -/
theorem wassersteinEDist_one_measureLine_le_two (μ ν : Measure X) [IsProbabilityMeasure μ]
    (t : ℝ) :
    TauCeti.wassersteinEDist 1 μ (measureLine μ ν t) ≤
      TauCeti.wassersteinEDist 2 μ (measureLine μ ν t) :=
  TauCeti.wassersteinEDist_mono_exponent (by norm_num) μ (measureLine μ ν t)

end WassersteinDisplacement

/-! ### 4. Exact Attainment and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- **Sharpness of the `t`-factor in `wassersteinEDist_measureLine_right_rpow_le`.**
For `μ = δ_0` and `ν = δ_a` on `ℝ`, `W_2(δ_0, (1 - t) δ_0 + t δ_a)^2 = t · a^2` for every
`t ∈ [0, 1]`. -/
theorem wassersteinEDist_two_dirac_measureLine_rpow_eq (a : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ))
        (measureLine (Measure.dirac (0 : ℝ)) (Measure.dirac a) t) ^ (2 : ℝ) =
      ENNReal.ofReal (t * a ^ 2) := by
  have : IsProbabilityMeasure (measureLine (Measure.dirac (0 : ℝ)) (Measure.dirac a) t) :=
    isProbabilityMeasure_measureLine _ _ ht
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_eq_eLpNorm' two_ne_zero (by simp) measurable_edist_right.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  simp only [eNorm_eq_self, measureLine, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, edist_self, ENNReal.zero_rpow_of_pos zero_lt_two,
    mul_zero, zero_add]
  rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg a) zero_le_two, Real.rpow_two, sq_abs,
    ← ENNReal.ofReal_mul ht.1]

/-- **Sharpness of the `+ C₁ ^ 2` variance term in `abs_fderiv_fderiv_logDensityLine_le`.**
For the linear log-densities `f(x) = C * x` and `g(x) = -C * x` on `ℝ`, both second derivatives
vanish (`C₂ = 0`) and `|f'| = |g'| = |C|`, yet at `t = 1 / 2` and `x = 0` we have
`(logDensityLine f g (1 / 2))''(0) = C ^ 2`. -/
theorem deriv_deriv_logDensityLine_linear_half_zero (C : ℝ) :
    deriv (deriv (logDensityLine (fun x : ℝ ↦ C * x) (fun x : ℝ ↦ -(C * x)) (1 / 2))) 0 =
      C ^ 2 := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : ∀ y : ℝ, HasDerivAt
      (logDensityLine (fun x : ℝ ↦ C * x) (fun x : ℝ ↦ -(C * x)) (1 / 2))
      (C * (Real.exp (C * y) - Real.exp (-(C * y))) /
        (Real.exp (C * y) + Real.exp (-(C * y)))) y := by
    intro y
    have hpos : (1 - (1 / 2 : ℝ)) * Real.exp (C * y) + (1 / 2) * Real.exp (-(C * y)) ≠ 0 :=
      (exp_mixture_pos ht (C * y) (-(C * y))).ne'
    have hpos2 : Real.exp (C * y) + Real.exp (-(C * y)) ≠ 0 :=
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have hf : HasDerivAt (fun x : ℝ ↦ C * x) C y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul C
    have hg : HasDerivAt (fun x : ℝ ↦ -(C * x)) (-C) y := hf.neg
    have hmix : HasDerivAt
        (fun x : ℝ ↦ (1 - (1 / 2 : ℝ)) * Real.exp (C * x) + (1 / 2) * Real.exp (-(C * x)))
        ((1 - (1 / 2 : ℝ)) * (Real.exp (C * y) * C) +
          (1 / 2) * (Real.exp (-(C * y)) * (-C))) y :=
      ((hf.exp).const_mul (1 - (1 / 2 : ℝ))).add ((hg.exp).const_mul (1 / 2 : ℝ))
    have hlog := hmix.log hpos
    refine hlog.congr_deriv ?_
    field_simp [hpos, hpos2]
    ring
  have hderiv : deriv (logDensityLine (fun x : ℝ ↦ C * x) (fun x : ℝ ↦ -(C * x)) (1 / 2)) =
      fun y ↦ C * (Real.exp (C * y) - Real.exp (-(C * y))) /
        (Real.exp (C * y) + Real.exp (-(C * y))) :=
    funext fun y ↦ (h1 y).deriv
  rw [hderiv]
  have hf0 : HasDerivAt (fun x : ℝ ↦ C * x) C 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul C
  have hg0 : HasDerivAt (fun x : ℝ ↦ -(C * x)) (-C) 0 := hf0.neg
  have hnum : HasDerivAt (fun y : ℝ ↦ C * (Real.exp (C * y) - Real.exp (-(C * y))))
      (C * (Real.exp (C * 0) * C - Real.exp (-(C * 0)) * (-C))) 0 :=
    (hf0.exp.sub hg0.exp).const_mul C
  have hden : HasDerivAt (fun y : ℝ ↦ Real.exp (C * y) + Real.exp (-(C * y)))
      (Real.exp (C * 0) * C + Real.exp (-(C * 0)) * (-C)) 0 :=
    hf0.exp.add hg0.exp
  have hden0 : Real.exp (C * 0) + Real.exp (-(C * 0)) ≠ 0 := by norm_num
  have hquot : HasDerivAt
      (fun y : ℝ ↦ C * (Real.exp (C * y) - Real.exp (-(C * y))) /
        (Real.exp (C * y) + Real.exp (-(C * y))))
      (((C * (Real.exp (C * 0) * C - Real.exp (-(C * 0)) * (-C))) *
          (Real.exp (C * 0) + Real.exp (-(C * 0))) -
        (C * (Real.exp (C * 0) - Real.exp (-(C * 0)))) *
          (Real.exp (C * 0) * C + Real.exp (-(C * 0)) * (-C))) /
        (Real.exp (C * 0) + Real.exp (-(C * 0))) ^ 2) 0 :=
    hnum.div hden hden0
  rw [hquot.deriv]
  norm_num
  ring

end Witnesses

end MeasureTheory
