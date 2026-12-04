module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.StarConvex

/-!
# Effective Truncated Perron Formulas and Smoothed Mellin Inversion

This module develops quantitative effective Perron formulas and exact smoothed Mellin inversion
identities for general Dirichlet series `LSeries f s`, built on standard Lean axioms.

## Main definitions and results

* `NumberTheory.PerronMellin.perronStepIntegral`: the truncated vertical Perron step integral
  `(2π)⁻¹ ∫_{-T}^{T} y^{c+it} / (c+it) dt`.
* `NumberTheory.PerronMellin.truncatedPerron_singleTerm_error` and
  `NumberTheory.PerronMellin.truncatedPerron_singleTerm_error_one`: the sharp single-term
  approximation error bounds `y^c * min 1 (T * |log y|)⁻¹` for `y ≠ 1` and
  `min (1 / 2) (c / (π * T))` at the jump `y = 1`.
* `NumberTheory.PerronMellin.effective_truncated_perron_lseries` and
  `NumberTheory.PerronMellin.effective_truncated_perron_lseries_of_ne_nat`: effective truncated
  Perron formulas for absolutely convergent `LSeries f` with explicit termwise error control.
* `NumberTheory.PerronMellin.cesaroRieszWeight`, `NumberTheory.PerronMellin.logRieszWeight`,
  `NumberTheory.PerronMellin.mellin_cesaroRieszWeight`,
  `NumberTheory.PerronMellin.mellin_logRieszWeight`,
  `NumberTheory.PerronMellin.cesaro_riesz_perron_exact`, and
  `NumberTheory.PerronMellin.log_riesz_perron_exact`: exact Mellin transforms and exact smoothed
  Perron identities for Cesàro–Riesz and logarithmic Riesz weights.
* `NumberTheory.PerronMellin.mellinSmoothCutoff_rapidDecay`,
  `NumberTheory.PerronMellin.smoothed_lseries_mellin_inversion`, and
  `NumberTheory.PerronMellin.exists_smoothCompactSupport_Ioi`: super-polynomial vertical decay of
  the Mellin transform of smooth compactly supported weights on `(0, ∞)`, exact smoothed Mellin
  inversion for `LSeries f`, and a concrete non-vacuity witness.
-/

public section

open Complex Real MeasureTheory Filter Topology Set
open scoped BigOperators

namespace NumberTheory.PerronMellin

/-! ### Section 1: The truncated Perron step integral -/

/-- The truncated vertical Perron step integral
`(2π)⁻¹ ∫_{-T}^{T} y^{c + i t} / (c + i t) dt`. -/
noncomputable def perronStepIntegral (y c T : ℝ) : ℂ :=
  TauCeti.truncatedPerronKernel y c T

/-- Unfolding identity for `perronStepIntegral` in terms of `TauCeti.truncatedPerronKernel`. -/
theorem perronStepIntegral_def (y c T : ℝ) :
    perronStepIntegral y c T = TauCeti.truncatedPerronKernel y c T := by rfl

/-- Explicit vertical-integral representation of `perronStepIntegral`. -/
theorem perronStepIntegral_eq_integral (y c T : ℝ) :
    perronStepIntegral y c T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I) := by
  rw [perronStepIntegral_def, TauCeti.truncatedPerronKernel_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact TauCeti.perronIntegrand_def y c t

/-- At `y = 0`, the truncated Perron step integral vanishes. -/
@[simp]
theorem perronStepIntegral_zero (c T : ℝ) : perronStepIntegral 0 c T = 0 :=
  TauCeti.truncatedPerronKernel_zero c T

/-- At truncation height `T = 0`, the truncated Perron step integral vanishes. -/
@[simp]
theorem perronStepIntegral_height_zero (y c : ℝ) : perronStepIntegral y c 0 = 0 :=
  TauCeti.truncatedPerronKernel_height_zero y c

/-- At `y = 1` with `c ≠ 0`, the truncated Perron step integral equals `π⁻¹ arctan (T / c)`. -/
@[simp]
theorem perronStepIntegral_one {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    perronStepIntegral 1 c T = ((Real.pi⁻¹ * Real.arctan (T / c) : ℝ) : ℂ) :=
  TauCeti.truncatedPerronKernel_one hc T

/-- For `y ≥ 0`, the truncated Perron step integral is real-valued. -/
@[simp]
theorem perronStepIntegral_im {y : ℝ} (hy : 0 ≤ y) (c T : ℝ) :
    (perronStepIntegral y c T).im = 0 :=
  TauCeti.truncatedPerronKernel_im hy c T

/-! ### Section 2: Effective single-term truncated Perron bounds -/

/-- Straight-line homotopy invariance of contour integrals of a holomorphic function `f` on a
convex open set `U ⊆ ℂ` between two `C¹` paths `γ₀, γ₁ : ℝ → ℂ` sharing endpoints on `[a, b]`. -/
private theorem integral_homotopy_eq {U : Set ℂ} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {a b : ℝ} (hab : a ≤ b)
    {γ₀ γ₁ γ₀' γ₁' : ℝ → ℂ}
    (hγ₀ : ∀ θ, HasDerivAt γ₀ (γ₀' θ) θ) (hγ₁ : ∀ θ, HasDerivAt γ₁ (γ₁' θ) θ)
    (hγ₀' : Continuous γ₀') (hγ₁' : Continuous γ₁')
    (ha : γ₀ a = γ₁ a) (hb : γ₀ b = γ₁ b)
    (hγ₀U : ∀ θ ∈ Icc a b, γ₀ θ ∈ U) (hγ₁U : ∀ θ ∈ Icc a b, γ₁ θ ∈ U) :
    ∫ θ in a..b, f (γ₀ θ) * γ₀' θ = ∫ θ in a..b, f (γ₁ θ) * γ₁' θ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have mkC1 : ∀ {γ γ' : ℝ → ℂ}, (∀ θ, HasDerivAt γ (γ' θ) θ) → Continuous γ' →
      TauCeti.IsPiecewiseC1On γ a b := fun {γ γ'} hγ hγ' ↦
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_one_iff_deriv.mpr
      ⟨fun θ ↦ (hγ θ).differentiableAt, (funext fun θ ↦ (hγ θ).deriv) ▸ hγ'⟩).contDiffOn
  have hC1_0 := mkC1 hγ₀ hγ₀'
  have hC1_1 := mkC1 hγ₁ hγ₁'
  let δ : ℝ → ℂ := fun t ↦ γ₁ (2 * b - t)
  have hC1_δ : TauCeti.IsPiecewiseC1On δ b (2 * b - a) := by
    have hr := hC1_1.comp_const_sub (2 * b)
    rwa [show 2 * b - b = b by ring, TauCeti.isPiecewiseC1On_comm] at hr
  let η : ℝ → ℂ := fun t ↦ if t ≤ b then γ₀ t else δ t
  have hC1_η : TauCeti.IsPiecewiseC1On η a (2 * b - a) :=
    hC1_0.if_le hC1_δ hab (by linarith) (by simp [δ, hb, show 2 * b - b = b by ring])
  have hη_mem : ∀ t ∈ uIcc a (2 * b - a), η t ∈ U := fun t ht ↦ by
    rw [uIcc_of_le (by linarith)] at ht; simp only [η]
    by_cases htb : t ≤ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htb h)]; exact hγ₀U t ⟨ht.1, htb⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htb)]
      exact hγ₁U (2 * b - t) ⟨by linarith [ht.2], by linarith⟩
  have hclosed : η a = η (2 * b - a) := by
    simp only [η]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by linarith : b < 2 * b - a) (not_lt.mpr h))]
    simp [δ, ha, show 2 * b - (2 * b - a) = a by ring]
  have hcauchy : ∫ t in a..(2 * b - a), deriv η t • f (η t) = 0 :=
    TauCeti.Contour.cauchyTheorem_starConvex
      (hUconv.starConvex (hη_mem a left_mem_uIcc)) hU hf hC1_η hη_mem hclosed
  have hγ₀_cont : Continuous γ₀ := continuous_iff_continuousAt.mpr fun θ ↦ (hγ₀ θ).continuousAt
  have hγ₁_cont : Continuous γ₁ := continuous_iff_continuousAt.mpr fun θ ↦ (hγ₁ θ).continuousAt
  have hγ₀i : IntervalIntegrable (fun t ↦ deriv γ₀ t • f (γ₀ t)) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    rw [show deriv γ₀ = γ₀' from funext fun t ↦ (hγ₀ t).deriv]
    exact hγ₀'.continuousOn.smul (hf.continuousOn.comp hγ₀_cont.continuousOn fun t ht ↦ hγ₀U t ht)
  have hδi : IntervalIntegrable (fun t ↦ deriv δ t • f (δ t)) volume b (2 * b - a) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    have hd : ∀ t, deriv δ t = -γ₁' (2 * b - t) := fun t ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ 2 * b - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (2 * b)
      simpa [δ, Function.comp_def] using ((hγ₁ (2 * b - t)).scomp t hsub).deriv
    have hδ' : Continuous fun t : ℝ ↦ -γ₁' (2 * b - t) :=
      (hγ₁'.comp (continuous_const.sub continuous_id)).neg
    have hδc : Continuous δ := hγ₁_cont.comp (continuous_const.sub continuous_id)
    refine (hδ'.continuousOn.smul (hf.continuousOn.comp hδc.continuousOn
      fun t ht ↦ hγ₁U (2 * b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr
      fun t _ ↦ by rw [hd t]; rfl
  have hη₀ : EqOn η γ₀ (uIoo a b) := fun t ht ↦ by
    rw [uIoo_of_le hab] at ht; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h
  have hηδ : EqOn η δ (uIoo b (2 * b - a)) := fun t ht ↦ by
    rw [uIoo_of_le (by linarith)] at ht
    exact ite_eq_right_iff.mpr fun h ↦ absurd ht.1 (not_lt.mpr h)
  have hsplit := TauCeti.Contour.intervalIntegral_deriv_smul_eq_add_of_eqOn hη₀ hηδ hγ₀i hδi
  have hrev := TauCeti.Contour.intervalIntegral_deriv_smul_comp_const_sub γ₁ f b (2 * b - a) (2 * b)
  rw [show (2 * b) - b = b by ring, show (2 * b) - (2 * b - a) = a by ring,
    intervalIntegral.integral_symm a b] at hrev
  change ∫ t in b..2 * b - a, deriv δ t • f (δ t) = -∫ t in a..b, deriv γ₁ t • f (γ₁ t) at hrev
  rw [hcauchy, hrev] at hsplit
  have heq_int : ∫ t in a..b, deriv γ₀ t • f (γ₀ t) = ∫ t in a..b, deriv γ₁ t • f (γ₁ t) :=
    eq_of_sub_eq_zero (by linear_combination -hsplit)
  have hrew : ∀ {γ γ' : ℝ → ℂ}, (∀ θ, HasDerivAt γ (γ' θ) θ) →
      ∫ θ in a..b, f (γ θ) * γ' θ = ∫ θ in a..b, deriv γ θ • f (γ θ) := fun hγ ↦
    intervalIntegral.integral_congr fun θ _ ↦ by rw [(hγ θ).deriv, smul_eq_mul, mul_comm]
  rw [hrew hγ₀, hrew hγ₁, heq_int]

/-- Polar coordinates of `(c, T)` with `c > 0`. -/
private theorem polar_cos_sin_eq {c T : ℝ} (hc : 0 < c) :
    Real.sqrt (c ^ 2 + T ^ 2) * Real.cos (Real.arctan (T / c)) = c ∧
      Real.sqrt (c ^ 2 + T ^ 2) * Real.sin (Real.arctan (T / c)) = T := by
  have h1 : Real.sqrt (1 + (T / c) ^ 2) = Real.sqrt (c ^ 2 + T ^ 2) / c := by
    rw [show 1 + (T / c) ^ 2 = (c ^ 2 + T ^ 2) / c ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
  exact ⟨by rw [Real.cos_arctan, h1]; field_simp, by rw [Real.sin_arctan, h1]; field_simp⟩

/-- Derivative of the circular arc `θ ↦ R * exp (i θ)`. -/
private theorem hasDerivAt_circle_arc (R θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      (Complex.I * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
  convert hlin.cexp.const_mul (R : ℂ) using 1
  ring

/-- For `0 < y < 1`, deforming the vertical segment `[c - iT, c + iT]` onto the right circular
arc of radius `√(c² + T²)` gives `‖perronStepIntegral y c T‖ ≤ y^c`. -/
private theorem norm_perronStepIntegral_le_of_lt_one {y c T : ℝ}
    (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronStepIntegral y c T‖ ≤ y ^ c := by
  set R : ℝ := Real.sqrt (c ^ 2 + T ^ 2)
  set θ₀ : ℝ := Real.arctan (T / c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hθ₀_pos : 0 < θ₀ := Real.arctan_pos.mpr (div_pos hT hc)
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  obtain ⟨hcos_θ₀, hsin_θ₀⟩ := polar_cos_sin_eq hc (T := T)
  change R * Real.cos θ₀ = c at hcos_θ₀
  change R * Real.sin θ₀ = T at hsin_θ₀
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / s
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hf : DifferentiableOn ℂ f U := fun s hs ↦
    ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl hy_ne)).div differentiableAt_id
      (fun h ↦ by simp [U, show s = 0 from h] at hs)).differentiableWithinAt
  let γ₀ : ℝ → ℂ := fun θ ↦ (c : ℂ) + (((T / θ₀) * θ : ℝ) : ℂ) * Complex.I
  let γ₀' : ℝ → ℂ := fun _ ↦ ((T / θ₀ : ℝ) : ℂ) * Complex.I
  let γ₁ : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let γ₁' : ℝ → ℂ := fun θ ↦ Complex.I * γ₁ θ
  have hγ₀ : ∀ θ, HasDerivAt γ₀ (γ₀' θ) θ := fun θ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (((T / θ₀) * t : ℝ) : ℂ)) ((T / θ₀ : ℝ) : ℂ) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (T / θ₀)).ofReal_comp
    have h := (hasDerivAt_const θ (c : ℂ)).add (hlin.mul_const Complex.I)
    rwa [zero_add] at h
  have ha : γ₀ (-θ₀) = γ₁ (-θ₀) := by
    simp only [γ₀, γ₁]
    rw [show (T / θ₀) * (-θ₀) = -T by field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, mul_add]
    simp only [Complex.ofReal_neg, mul_neg, ← Complex.ofReal_mul, ← mul_assoc, hcos_θ₀, hsin_θ₀]
  have hb : γ₀ θ₀ = γ₁ θ₀ := by
    simp only [γ₀, γ₁]
    rw [show (T / θ₀) * θ₀ = T by field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, mul_add]
    simp only [← Complex.ofReal_mul, ← mul_assoc, hcos_θ₀, hsin_θ₀]
  have hcos_ge : ∀ θ ∈ Icc (-θ₀) θ₀, c ≤ R * Real.cos θ := fun θ hθ ↦ by
    rw [← hcos_θ₀]; gcongr
    have habs : |θ| ≤ θ₀ := abs_le.mpr hθ
    simpa [Real.cos_abs] using Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, habs.trans (by linarith)⟩ ⟨hθ₀_pos.le, by linarith⟩ habs
  have hUconv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ ha₁₂ ↦ by
    simp only [U, mem_ofPred_eq, smul_re, add_re, smul_eq_mul] at hz₁ hz₂ ⊢
    rcases eq_or_lt_of_le ha₁ with rfl | _
    · have ha₂1 : a₂ = 1 := by linarith
      rw [ha₂1, zero_mul, one_mul, zero_add]; exact hz₂
    · nlinarith [hz₁, hz₂, ha₂]
  have hγ₀U : ∀ θ ∈ Icc (-θ₀) θ₀, γ₀ θ ∈ U := fun θ _ ↦ by simp [U, γ₀, hc]
  have hγ₁U : ∀ θ ∈ Icc (-θ₀) θ₀, γ₁ θ ∈ U := fun θ hθ ↦ by
    simp only [U, mem_ofPred_eq]
    have hre₁ : (γ₁ θ).re = R * Real.cos θ := by
      simp [γ₁, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [hre₁]; exact lt_of_lt_of_le hc (hcos_ge θ hθ)
  have hhom := integral_homotopy_eq hU hUconv hf (by linarith : -θ₀ ≤ θ₀) hγ₀
    (hasDerivAt_circle_arc R) continuous_const (by fun_prop) ha hb hγ₀U hγ₁U
  have hLHS : ∫ θ in (-θ₀)..θ₀, f (γ₀ θ) * γ₀' θ =
      Complex.I * ∫ t in (-T)..T, TauCeti.perronIntegrand y c t := by
    have hne : T / θ₀ ≠ 0 := (div_pos hT hθ₀_pos).ne'
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ TauCeti.perronIntegrand y c t) (a := -θ₀) (b := θ₀) (c := T / θ₀) hne
    rw [show (T / θ₀) * (-θ₀) = -T by field_simp, show (T / θ₀) * θ₀ = T by field_simp] at hcomp
    have hEq : ∫ θ in (-θ₀)..θ₀, f (γ₀ θ) * γ₀' θ =
        (((T / θ₀ : ℝ) : ℂ) * Complex.I) *
          ∫ θ in (-θ₀)..θ₀, TauCeti.perronIntegrand y c ((T / θ₀) * θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [TauCeti.perronIntegrand_def]; simp only [f, γ₀, γ₀']; ring
    have hneC : ((T / θ₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    rw [hEq, hcomp, Complex.real_smul, Complex.ofReal_inv]
    calc
      (((T / θ₀ : ℝ) : ℂ) * Complex.I) *
          (((T / θ₀ : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, TauCeti.perronIntegrand y c t)
        = Complex.I * ((((T / θ₀ : ℝ) : ℂ) * ((T / θ₀ : ℝ) : ℂ)⁻¹) *
            ∫ t in (-T)..T, TauCeti.perronIntegrand y c t) := by ring
      _ = Complex.I * ∫ t in (-T)..T, TauCeti.perronIntegrand y c t := by
          rw [mul_inv_cancel₀ hneC, one_mul]
  have hRHS : ∫ θ in (-θ₀)..θ₀, f (γ₁ θ) * γ₁' θ =
      Complex.I * ∫ θ in (-θ₀)..θ₀, (y : ℂ) ^ (γ₁ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hγ₁_ne : γ₁ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
      (Complex.exp_ne_zero _)
    simp only [f, γ₁']; field_simp [hγ₁_ne]
  have hint_eq : ∫ t in (-T)..T, TauCeti.perronIntegrand y c t =
      ∫ θ in (-θ₀)..θ₀, (y : ℂ) ^ (γ₁ θ) :=
    mul_left_cancel₀ Complex.I_ne_zero (hLHS.symm.trans (hhom.trans hRHS))
  have hbound_arc : ‖∫ θ in (-θ₀)..θ₀, (y : ℂ) ^ (γ₁ θ)‖ ≤ y ^ c * (θ₀ - (-θ₀)) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ c)
      (f := fun θ ↦ (y : ℂ) ^ (γ₁ θ)) (a := -θ₀) (b := θ₀) fun θ hθ ↦ ?_
    · rwa [abs_of_nonneg (by linarith : 0 ≤ θ₀ - (-θ₀))] at h
    · rw [uIoc_of_le (by linarith : -θ₀ ≤ θ₀)] at hθ
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, show (γ₁ θ).re = R * Real.cos θ by
        simp [γ₁, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
      exact Real.rpow_le_rpow_of_exponent_ge hy hy1.le (hcos_ge θ (Ioc_subset_Icc_self hθ))
  rw [perronStepIntegral_def, TauCeti.truncatedPerronKernel_def, hint_eq, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ θ in (-θ₀)..θ₀, (y : ℂ) ^ (γ₁ θ)‖
      ≤ (2 * Real.pi)⁻¹ * (y ^ c * (θ₀ - (-θ₀))) := by gcongr
    _ = (θ₀ / Real.pi) * y ^ c := by field_simp; ring
    _ ≤ 1 * y ^ c := by gcongr; rw [div_le_one Real.pi_pos]; linarith
    _ = y ^ c := one_mul _

/-- For `1 < y`, deforming `[c + iT, c - iT]` onto the left circular arc of radius `√(c² + T²)`
for the entire function `dslope (y ^ ·) 0` gives `‖perronStepIntegral y c T - 1‖ ≤ y^c`. -/
private theorem norm_perronStepIntegral_sub_one_le_of_one_lt {y c T : ℝ}
    (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronStepIntegral y c T - 1‖ ≤ y ^ c := by
  have hy : 0 < y := zero_lt_one.trans hy1
  set R : ℝ := Real.sqrt (c ^ 2 + T ^ 2)
  set θ₀ : ℝ := Real.arctan (T / c)
  set α : ℝ := Real.pi - θ₀
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hθ₀_pos : 0 < θ₀ := Real.arctan_pos.mpr (div_pos hT hc)
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hα_pos : 0 < α := by simp only [α]; linarith
  obtain ⟨hcos_θ₀, hsin_θ₀⟩ := polar_cos_sin_eq hc (T := T)
  change R * Real.cos θ₀ = c at hcos_θ₀
  change R * Real.sin θ₀ = T at hsin_θ₀
  let g : ℂ → ℂ := dslope (fun z : ℂ ↦ (y : ℂ) ^ z) 0
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hg : DifferentiableOn ℂ g Set.univ := by
    rw [Complex.differentiableOn_dslope Filter.univ_mem]
    exact fun z _ ↦ (DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl hy_ne)).differentiableWithinAt
  have hg_of_ne : ∀ z : ℂ, z ≠ 0 → g z = ((y : ℂ) ^ z - 1) / z := fun z hz ↦ by
    rw [show g z = slope (fun w : ℂ ↦ (y : ℂ) ^ w) 0 z from dslope_of_ne _ hz, slope_def_field]
    simp
  let γ₀ : ℝ → ℂ := fun θ ↦ (c : ℂ) + (((T / α) * (Real.pi - θ) : ℝ) : ℂ) * Complex.I
  let γ₀' : ℝ → ℂ := fun _ ↦ ((-(T / α) : ℝ) : ℂ) * Complex.I
  let γ₁ : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let γ₁' : ℝ → ℂ := fun θ ↦ Complex.I * γ₁ θ
  have hγ₀ : ∀ θ, HasDerivAt γ₀ (γ₀' θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (T / α) * (Real.pi - t)) (-(T / α)) θ := by
      simpa using ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)).const_mul (T / α)
    have h := (hasDerivAt_const θ (c : ℂ)).add (h1.ofReal_comp.mul_const Complex.I)
    rwa [zero_add] at h
  have ha : γ₀ θ₀ = γ₁ θ₀ := by
    simp only [γ₀, γ₁]
    rw [show Real.pi - θ₀ = α from rfl, show (T / α) * α = T by field_simp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add]
    simp only [← Complex.ofReal_mul, ← mul_assoc, hcos_θ₀, hsin_θ₀]
  have hb : γ₀ (2 * Real.pi - θ₀) = γ₁ (2 * Real.pi - θ₀) := by
    simp only [γ₀, γ₁]
    rw [show Real.pi - (2 * Real.pi - θ₀) = -α by simp only [α]; ring,
      show (T / α) * (-α) = -T by field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_add]
    simp only [Complex.ofReal_neg, mul_neg, ← Complex.ofReal_mul, ← mul_assoc, hcos_θ₀, hsin_θ₀]
  have hhom := integral_homotopy_eq isOpen_univ convex_univ hg (by linarith : θ₀ ≤ 2 * Real.pi - θ₀)
    hγ₀ (hasDerivAt_circle_arc R) continuous_const (by fun_prop)
    ha hb (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
  have hLHS : ∫ θ in θ₀..(2 * Real.pi - θ₀), g (γ₀ θ) * γ₀' θ =
      -Complex.I * ∫ t in (-T)..T,
        (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t) := by
    have hne : T / α ≠ 0 := (div_pos hT hα_pos).ne'
    have haff := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ ↦ TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t)
      (a := θ₀) (b := 2 * Real.pi - θ₀) (c := -(T / α)) (d := (T / α) * Real.pi)
      (neg_ne_zero.mpr hne)
    have hu_a : -(T / α) * θ₀ + (T / α) * Real.pi = T := by
      have : Real.pi - θ₀ = α := rfl; field_simp; linarith
    have hu_b : -(T / α) * (2 * Real.pi - θ₀) + (T / α) * Real.pi = -T := by
      have : Real.pi - (2 * Real.pi - θ₀) = -α := by simp only [α]; ring
      rw [show -(T / α) * (2 * Real.pi - θ₀) + (T / α) * Real.pi =
        (T / α) * (Real.pi - (2 * Real.pi - θ₀)) by ring, this]; field_simp
    rw [hu_a, hu_b, intervalIntegral.integral_symm (-T) T] at haff
    have hEq : ∫ θ in θ₀..(2 * Real.pi - θ₀), g (γ₀ θ) * γ₀' θ =
        (((-(T / α) : ℝ) : ℂ) * Complex.I) *
          ∫ θ in θ₀..(2 * Real.pi - θ₀),
            (TauCeti.perronIntegrand y c (-(T / α) * θ + (T / α) * Real.pi) -
              TauCeti.perronIntegrand 1 c (-(T / α) * θ + (T / α) * Real.pi)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hne0 : γ₀ θ ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [γ₀] at this; linarith
      have harg : (T / α) * (Real.pi - θ) = -(T / α) * θ + (T / α) * Real.pi := by ring
      rw [hg_of_ne _ hne0, TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one]
      simp only [γ₀, γ₀', harg]; ring
    have hneC : ((-(T / α) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hne)
    rw [hEq, haff, Complex.real_smul, Complex.ofReal_inv]
    calc (((-(T / α) : ℝ) : ℂ) * Complex.I) * (((-(T / α) : ℝ) : ℂ)⁻¹ *
            -∫ t in (-T)..T, (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t))
        = -Complex.I * ((((-(T / α) : ℝ) : ℂ) * ((-(T / α) : ℝ) : ℂ)⁻¹) *
            ∫ t in (-T)..T, (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t)) := by
          ring
      _ = -Complex.I *
            ∫ t in (-T)..T, (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t) := by
          rw [mul_inv_cancel₀ hneC, one_mul]
  have hRHS : ∫ θ in θ₀..(2 * Real.pi - θ₀), g (γ₁ θ) * γ₁' θ = Complex.I *
      ((∫ θ in θ₀..(2 * Real.pi - θ₀), (y : ℂ) ^ (γ₁ θ)) - ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ)) := by
    have hsub : ∫ θ in θ₀..(2 * Real.pi - θ₀), g (γ₁ θ) * γ₁' θ =
        Complex.I * ∫ θ in θ₀..(2 * Real.pi - θ₀), ((y : ℂ) ^ (γ₁ θ) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hne : γ₁ θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
        (Complex.exp_ne_zero _)
      rw [hg_of_ne _ hne]; simp only [γ₁']; field_simp [hne]
    rw [hsub]; congr 1
    have hint_pow : IntervalIntegrable (fun θ : ℝ ↦ (y : ℂ) ^ (γ₁ θ)) volume
        θ₀ (2 * Real.pi - θ₀) :=
      (Continuous.const_cpow (by fun_prop) (Or.inl hy_ne)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint_pow intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  have hcancel : -(∫ t in (-T)..T,
      (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t)) =
      (∫ θ in θ₀..(2 * Real.pi - θ₀), (y : ℂ) ^ (γ₁ θ)) - ((2 * Real.pi - 2 * θ₀ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc Complex.I * (-(∫ t in (-T)..T,
          (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t)))
        = -Complex.I * ∫ t in (-T)..T,
            (TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand 1 c t) := by ring
      _ = ∫ θ in θ₀..(2 * Real.pi - θ₀), g (γ₀ θ) * γ₀' θ := hLHS.symm
      _ = ∫ θ in θ₀..(2 * Real.pi - θ₀), g (γ₁ θ) * γ₁' θ := hhom
      _ = _ := hRHS
  have h1_int : ∫ t in (-T)..T, TauCeti.perronIntegrand 1 c t = ((2 * θ₀ : ℝ) : ℂ) := by
    have h1 := TauCeti.truncatedPerronKernel_one hc.ne' T
    rw [TauCeti.truncatedPerronKernel_def] at h1
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) h1
    simp only [mul_inv_cancel_left₀ h2pi] at this
    rw [this]; change ((2 * Real.pi : ℝ) : ℂ) * ((Real.pi⁻¹ * θ₀ : ℝ) : ℂ) = ((2 * θ₀ : ℝ) : ℂ)
    push_cast; field_simp [hpi]
  rw [intervalIntegral.integral_sub
    (TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc.ne' _ _)
    (TauCeti.intervalIntegrable_perronIntegrand one_ne_zero hc.ne' _ _), h1_int] at hcancel
  have hdiff_eq : perronStepIntegral y c T - 1 =
      -(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in θ₀..(2 * Real.pi - θ₀), (y : ℂ) ^ (γ₁ θ)) := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [perronStepIntegral_def, TauCeti.truncatedPerronKernel_def]
    apply mul_left_cancel₀ h2pi
    rw [mul_sub, mul_inv_cancel_left₀ h2pi, mul_one, mul_neg, mul_inv_cancel_left₀ h2pi]
    push_cast at hcancel ⊢; linear_combination -hcancel
  have hcos_le : ∀ θ ∈ Icc θ₀ (2 * Real.pi - θ₀), R * Real.cos θ ≤ c := fun θ hθ ↦ by
    rw [← hcos_θ₀]; gcongr
    by_cases hle : θ ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨hθ₀_pos.le, by linarith⟩ ⟨by linarith [hθ.1], hle⟩ hθ.1
    · push Not at hle
      have h2 : Real.cos (2 * Real.pi - θ) ≤ Real.cos θ₀ := Real.strictAntiOn_cos.antitoneOn
        ⟨hθ₀_pos.le, by linarith⟩ ⟨by linarith [hθ.2, hθ₀_pos], by linarith⟩ (by linarith [hθ.2])
      rwa [Real.cos_two_pi_sub] at h2
  have hbound_arc : ‖∫ θ in θ₀..(2 * Real.pi - θ₀), (y : ℂ) ^ (γ₁ θ)‖ ≤
      y ^ c * ((2 * Real.pi - θ₀) - θ₀) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ c)
      (f := fun θ ↦ (y : ℂ) ^ (γ₁ θ)) (a := θ₀) (b := 2 * Real.pi - θ₀) fun θ hθ ↦ ?_
    · rwa [abs_of_nonneg (by linarith : 0 ≤ (2 * Real.pi - θ₀) - θ₀)] at h
    · rw [uIoc_of_le (by linarith : θ₀ ≤ 2 * Real.pi - θ₀)] at hθ
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, show (γ₁ θ).re = R * Real.cos θ by
        simp [γ₁, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
      exact Real.rpow_le_rpow_of_exponent_le hy1.le (hcos_le θ (Ioc_subset_Icc_self hθ))
  rw [hdiff_eq, norm_neg, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in θ₀..(2 * Real.pi - θ₀), (y : ℂ) ^ (γ₁ θ)‖
      ≤ (2 * Real.pi)⁻¹ * (y ^ c * ((2 * Real.pi - θ₀) - θ₀)) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (y ^ c * (2 * Real.pi)) := by gcongr; linarith
    _ = y ^ c := by field_simp

/-- **Effective single-term truncated Perron error bound (away from `y = 1`).**
For `0 < y`, `y ≠ 1`, `0 < c`, and `0 < T`, the truncated Perron integral approximates
`TauCeti.perronStep y` with error at most `y ^ c * min 1 (T * |log y|)⁻¹`. -/
theorem truncatedPerron_singleTerm_error {y c T : ℝ}
    (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronStepIntegral y c T - TauCeti.perronStep y‖ ≤
      y ^ c * min 1 (T * |Real.log y|)⁻¹ := by
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hy.le c)]
  refine le_min ?_ ?_
  · rw [mul_one]
    rcases lt_or_gt_of_ne hy1 with hlt | hgt
    · rw [TauCeti.perronStep_of_lt_one hlt, sub_zero]
      exact norm_perronStepIntegral_le_of_lt_one hy hlt hc hT
    · rw [TauCeti.perronStep_of_one_lt hgt]
      exact norm_perronStepIntegral_sub_one_le_of_one_lt hgt hc hT
  · have htau := TauCeti.norm_truncatedPerronKernel_sub_step_le hy hy1 hc hT
    rw [← perronStepIntegral_def] at htau
    have hlog_pos : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hy1)
    have h1pi : (1 : ℝ) ≤ Real.pi := le_trans one_le_two Real.two_le_pi
    refine htau.trans ?_; rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) (by positivity)
      (by simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right h1pi (by positivity : 0 ≤ T * |Real.log y|))

/-- Elementary bound `arctan x ≤ x` for `x ≥ 0`. -/
private theorem arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) x) (f := Real.arctan) (f' := fun t ↦ 1 / (1 + t ^ 2)) (C := 1)
    (fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_of_nonneg (by positivity), one_div]; exact inv_le_one_of_one_le₀ (by nlinarith))
    (convex_Icc 0 x) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
  simpa [Real.norm_of_nonneg (Real.arctan_nonneg.mpr hx), Real.norm_of_nonneg hx] using h

/-- **Effective single-term truncated Perron error bound at the jump `y = 1`.**
For `0 < c` and `0 < T`, the truncated Perron integral at `y = 1` approximates `1 / 2` with error
at most `min (1 / 2) (c / (π * T))`. -/
theorem truncatedPerron_singleTerm_error_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronStepIntegral 1 c T - TauCeti.perronStep 1‖ ≤
      min (1 / 2) (c / (Real.pi * T)) := by
  rw [perronStepIntegral_one hc.ne' T, TauCeti.perronStep_one]
  have hsub : ((Real.pi⁻¹ * Real.arctan (T / c) : ℝ) : ℂ) - (1 / 2 : ℂ) =
      ((Real.pi⁻¹ * Real.arctan (T / c) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.norm_real]
  have hinv : Real.arctan (T / c) + Real.arctan (c / T) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hT hc); rw [inv_div] at this; linarith
  have hdiff : Real.pi⁻¹ * Real.arctan (T / c) - 1 / 2 = -(Real.pi⁻¹ * Real.arctan (c / T)) := by
    field_simp [Real.pi_pos.ne']; linarith
  rw [hdiff, norm_neg, Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.arctan_nonneg.mpr (div_pos hc hT).le))]
  refine le_min ?_ ?_
  · calc Real.pi⁻¹ * Real.arctan (c / T) ≤ Real.pi⁻¹ * (Real.pi / 2) := by
          gcongr; exact (Real.arctan_lt_pi_div_two _).le
      _ = 1 / 2 := by field_simp
  · calc Real.pi⁻¹ * Real.arctan (c / T) ≤ Real.pi⁻¹ * (c / T) := by
          gcongr; exact arctan_le_self_of_nonneg (div_pos hc hT).le
      _ = c / (Real.pi * T) := by ring

/-- Simplified bound at `y = 1`: `‖perronStepIntegral 1 c T - TauCeti.perronStep 1‖ ≤ c / T`. -/
theorem truncatedPerron_singleTerm_error_one_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronStepIntegral 1 c T - TauCeti.perronStep 1‖ ≤ c / T :=
  (truncatedPerron_singleTerm_error_one hc hT).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_left hc.le hT (by nlinarith [Real.two_le_pi])))

/-! ### Section 3: Effective truncated Perron formula for Dirichlet series -/

/-- The effective single-term Perron error factor at index `n` for cutoff `x`, abscissa `c`, and
height `T`, explicitly guarding the diagonal `x = n`. -/
noncomputable def perronTermError (x c T : ℝ) (n : ℕ) : ℝ :=
  if x = (n : ℝ) then min (1 / 2) (c / (Real.pi * T))
  else (x / n) ^ c * min 1 (T * |Real.log (x / n)|)⁻¹

/-- Unfolding identity for `perronTermError`. -/
theorem perronTermError_def (x c T : ℝ) (n : ℕ) :
    perronTermError x c T n =
      if x = (n : ℝ) then min (1 / 2) (c / (Real.pi * T))
      else (x / n) ^ c * min 1 (T * |Real.log (x / n)|)⁻¹ := by rfl

/-- Evaluation of `perronTermError` at the diagonal `x = n`. -/
theorem perronTermError_of_eq {x c T : ℝ} {n : ℕ} (h : x = (n : ℝ)) :
    perronTermError x c T n = min (1 / 2) (c / (Real.pi * T)) := by
  rw [perronTermError_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Evaluation of `perronTermError` away from the diagonal `x ≠ n`. -/
theorem perronTermError_of_ne {x c T : ℝ} {n : ℕ} (h : x ≠ (n : ℝ)) :
    perronTermError x c T n = (x / n) ^ c * min 1 (T * |Real.log (x / n)|)⁻¹ := by
  rw [perronTermError_def, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]

/-- Nonnegativity of `perronTermError` for `0 ≤ x`, `0 ≤ c`, `0 ≤ T`. -/
theorem perronTermError_nonneg {x c T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ perronTermError x c T n := by
  rw [perronTermError_def]; split_ifs
  · exact le_min (by norm_num) (by positivity)
  · exact mul_nonneg (Real.rpow_nonneg (div_nonneg hx (Nat.cast_nonneg n)) c)
      (le_min zero_le_one (by positivity))

/-- At `n = 0` with `0 < x` and `0 < c`, the Perron term error vanishes. -/
@[simp]
theorem perronTermError_zero {x c T : ℝ} (hx : 0 < x) (hc : 0 < c) :
    perronTermError x c T 0 = 0 := by
  rw [perronTermError_of_ne (by simpa using hx.ne')]; simp [Real.zero_rpow hc.ne']

/-- Summability of the effective Perron error series `∑' n, ‖f n‖ * perronTermError x c T n`. -/
private theorem summable_norm_mul_perronTermError {f : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (h : LSeriesSummable f (c : ℂ)) :
    Summable fun n : ℕ ↦ ‖f n‖ * perronTermError x c T n := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine Summable.of_norm_bounded_eventually_nat ((summable_norm_iff.mpr h).mul_left
    (x ^ c / (T * Real.log 2))) ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈2 * x⌉₊ + 1), Filter.eventually_gt_atTop 0]
    with n hn hn0
  have hcast : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hle : 2 * x < n :=
    lt_of_le_of_lt (Nat.le_ceil (2 * x)) (by exact_mod_cast Nat.lt_of_succ_le hn)
  have hne : x ≠ (n : ℝ) := by linarith
  have hlog : Real.log 2 ≤ |Real.log (x / n)| := by
    have hmono := Real.log_le_log (div_pos hx hcast)
      ((div_le_iff₀ hcast).mpr (by linarith) : x / n ≤ 1 / 2)
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hmono
    rw [abs_of_nonpos (by linarith)]; linarith
  have hnorm : ‖LSeries.term f (c : ℂ) n‖ = ‖f n‖ / n ^ c := by
    rw [LSeries.norm_term_eq]; simp [hn0.ne']
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (perronTermError_nonneg hx.le hc.le hT.le n)),
    perronTermError_of_ne hne, hnorm, Real.div_rpow hx.le hcast.le]
  have hmin : min 1 (T * |Real.log (x / n)|)⁻¹ ≤ (T * Real.log 2)⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (by gcongr))
  calc ‖f n‖ * (x ^ c / (n : ℝ) ^ c * min 1 (T * |Real.log (x / n)|)⁻¹)
      ≤ ‖f n‖ * (x ^ c / (n : ℝ) ^ c * (T * Real.log 2)⁻¹) := by gcongr
    _ = x ^ c / (T * Real.log 2) * (‖f n‖ / (n : ℝ) ^ c) := by ring

/-- **Effective truncated Perron formula for Dirichlet series.**
For any `f : ℕ → ℂ` with `LSeriesSummable f (c : ℂ)` and `0 < x, c, T`, the difference between
the Perron step sum and the truncated vertical integral is bounded by the explicit convergent
series `∑' n, ‖f n‖ * perronTermError x c T n`. -/
theorem effective_truncated_perron_lseries {f : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (h : LSeriesSummable f (c : ℂ)) :
    ‖(∑' n : ℕ, f n * TauCeti.perronStep (x / n)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, LSeries f ((c : ℂ) + t * Complex.I) *
            TauCeti.perronIntegrand x c t‖ ≤
      ∑' n : ℕ, ‖f n‖ * perronTermError x c T n := by
  have herr := summable_norm_mul_perronTermError hx hc hT h
  have hstep : ∀ n : ℕ,
      ‖f n * TauCeti.perronStep (x / n) - f n * TauCeti.truncatedPerronKernel (x / n) c T‖ ≤
        ‖f n‖ * perronTermError x c T n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [Nat.cast_zero, div_zero, TauCeti.perronStep_of_lt_one zero_lt_one,
        TauCeti.truncatedPerronKernel_zero, mul_zero, sub_self, norm_zero,
        perronTermError_zero hx hc, le_refl]
    · have hcast : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      rw [← mul_sub, norm_mul, norm_sub_rev]
      gcongr
      by_cases hxn : x = (n : ℝ)
      · rw [perronTermError_of_eq hxn, hxn, div_self hcast.ne', ← perronStepIntegral_def]
        exact truncatedPerron_singleTerm_error_one hc hT
      · have hne1 : x / n ≠ 1 := fun hh ↦ hxn ((div_eq_one_iff_eq hcast.ne').mp hh)
        rw [perronTermError_of_ne hxn, ← perronStepIntegral_def]
        exact truncatedPerron_singleTerm_error (div_pos hx hcast) hne1 hc hT
  have hDnorm : Summable fun n : ℕ ↦
      ‖f n * TauCeti.perronStep (x / n) - f n * TauCeti.truncatedPerronKernel (x / n) c T‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep herr
  have hD : Summable fun n : ℕ ↦
      f n * TauCeti.perronStep (x / n) - f n * TauCeti.truncatedPerronKernel (x / n) c T :=
    .of_norm hDnorm
  have hB : Summable fun n : ℕ ↦ f n * TauCeti.perronStep (x / n) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊) fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have hgt : ⌊x⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn
        exact hn hn0
      have hxlt : x < n := (Nat.floor_lt hx.le).mp hgt
      rw [TauCeti.perronStep_of_lt_one ((div_lt_one (Nat.cast_pos.mpr hn0)).mpr hxlt), mul_zero]
  have hA : Summable fun n : ℕ ↦ f n * TauCeti.truncatedPerronKernel (x / n) c T := by
    simpa using hB.sub hD
  rw [TauCeti.truncatedPerron_LSeries hx hc hT.le h, ← hB.tsum_sub hA]
  exact (norm_tsum_le_tsum_norm hDnorm).trans (Summable.tsum_le_tsum hstep hDnorm herr)

/-- **Effective truncated Perron formula away from support integers.**
When `x` is not a natural number at which `f` is nonzero, the Perron step sum reduces to the
sharp partial sum `∑_{1 ≤ n < x} f n` and the diagonal branch drops out of the error bound. -/
theorem effective_truncated_perron_lseries_of_ne_nat {f : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ n)
    (h : LSeriesSummable f (c : ℂ)) :
    ‖(∑ n ∈ Finset.Ico 1 ⌈x⌉₊, f n) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, LSeries f ((c : ℂ) + t * Complex.I) *
            TauCeti.perronIntegrand x c t‖ ≤
      ∑' n : ℕ, ‖f n‖ * ((x / n) ^ c * min 1 (T * |Real.log (x / n)|)⁻¹) := by
  rw [← TauCeti.tsum_mul_perronStep_div f hoff]
  refine (effective_truncated_perron_lseries hx hc hT h).trans_eq ?_
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne (f n) 0 with hfn | hfn
  · simp [hfn]
  · rw [perronTermError_of_ne (hoff n hfn)]

/-! ### Section 4: Exact Cesàro–Riesz and logarithmic Riesz Perron formulas -/

/-- The `k`-th Cesàro–Riesz weight `t ↦ (1 - t)^k / k!` on `(0, 1]` and `0` elsewhere. -/
noncomputable def cesaroRieszWeight (k : ℕ) (t : ℝ) : ℂ :=
  if 0 < t ∧ t ≤ 1 then (((1 - t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) else 0

/-- Unfolding identity for `cesaroRieszWeight`. -/
theorem cesaroRieszWeight_def (k : ℕ) (t : ℝ) :
    cesaroRieszWeight k t =
      if 0 < t ∧ t ≤ 1 then (((1 - t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) else 0 := by rfl

/-- At `t = 0`, `cesaroRieszWeight` vanishes. -/
@[simp]
theorem cesaroRieszWeight_zero (k : ℕ) : cesaroRieszWeight k 0 = 0 := by
  simp [cesaroRieszWeight_def]

/-- Evaluation of `cesaroRieszWeight` on `(0, 1]`. -/
theorem cesaroRieszWeight_of_mem {k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    cesaroRieszWeight k t = (((1 - t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
  simp [cesaroRieszWeight_def, ht0, ht1]

/-- Vanishing of `cesaroRieszWeight` for `1 < t`. -/
theorem cesaroRieszWeight_of_one_lt {k : ℕ} {t : ℝ} (ht1 : 1 < t) :
    cesaroRieszWeight k t = 0 := by
  simp [cesaroRieszWeight_def, not_le_of_gt ht1]

/-- The `k`-th logarithmic Riesz weight `t ↦ (-log t)^k / k!` on `(0, 1]` and `0` elsewhere. -/
noncomputable def logRieszWeight (k : ℕ) (t : ℝ) : ℂ :=
  if 0 < t ∧ t ≤ 1 then (((-Real.log t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) else 0

/-- Unfolding identity for `logRieszWeight`. -/
theorem logRieszWeight_def (k : ℕ) (t : ℝ) :
    logRieszWeight k t =
      if 0 < t ∧ t ≤ 1 then (((-Real.log t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) else 0 := by rfl

/-- At `t = 0`, `logRieszWeight` vanishes. -/
@[simp]
theorem logRieszWeight_zero (k : ℕ) : logRieszWeight k 0 = 0 := by
  simp [logRieszWeight_def]

/-- Evaluation of `logRieszWeight` on `(0, 1]`. -/
theorem logRieszWeight_of_mem {k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    logRieszWeight k t = (((-Real.log t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
  simp [logRieszWeight_def, ht0, ht1]

/-- Vanishing of `logRieszWeight` for `1 < t`. -/
theorem logRieszWeight_of_one_lt {k : ℕ} {t : ℝ} (ht1 : 1 < t) :
    logRieszWeight k t = 0 := by
  simp [logRieszWeight_def, not_le_of_gt ht1]

/-- Change of variables `t = exp (-u)` expressing the Mellin transform as an integral on `ℝ`. -/
private theorem mellin_eq_integral_exp_neg (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ u : ℝ, Complex.exp (-s * (u : ℂ)) * f (Real.exp (-u)) := by
  rw [mellin_eq_fourier, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : -2 * Real.pi * inner ℝ u (s.im / (2 * Real.pi)) = -(s.im * u) := by
    change -2 * Real.pi * (s.im / (2 * Real.pi) * u) = -(s.im * u); field_simp [h2pi]
  rw [h1, Complex.real_smul, smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; conv_rhs => rw [(Complex.re_add_im s).symm]
  push_cast; ring

/-- For weights supported in `(0, 1]`, the Mellin transform is an integral over `Ioi 0`. -/
private theorem mellin_eq_setIntegral_Ioi_of_support_Ioc {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, 1 < t → f t = 0) (s : ℂ) :
    mellin f s = ∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) * f (Real.exp (-u)) := by
  rw [mellin_eq_integral_exp_neg, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by rw [ae_iff]; simp] with u hu
  by_cases hpos : 0 < u
  · rw [Set.indicator_of_mem (mem_Ioi.mpr hpos)]
  · rw [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hpos),
      hf _ (Real.one_lt_exp_iff.mpr (by linarith [lt_of_le_of_ne (not_lt.mp hpos) hu])), mul_zero]

/-- Derivative of `x ↦ exp (-s * x)` along `ℝ`. -/
private theorem hasDerivAt_cexp_neg_mul (s : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
      (Complex.exp (-s * (u : ℂ)) * (-s)) u :=
  (by simpa using (hasDerivAt_id u).ofReal_comp.const_mul (-s) :
    HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) u).cexp

/-- Integrability of `u ↦ exp (-s * u) * (1 - exp (-u))^k / k!` on `Ioi 0` for `0 < s.re`. -/
private theorem integrableOn_exp_neg_mul_one_sub_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦
        Complex.exp (-s * (u : ℂ)) * (((1 - Real.exp (-u)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ))
      (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_exp, show (-s * (u : ℂ)).re = -s.re * u by simp, Complex.norm_real]
  have h01 : 0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ 1 :=
    ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hu] : -u ≤ 0)],
      by linarith [Real.exp_pos (-u)]⟩
  have hdiv : ‖(1 - Real.exp (-u)) ^ k / (k.factorial : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h01.1 k) (Nat.cast_nonneg _))]
    exact (div_le_div₀ zero_le_one (pow_le_one₀ h01.1 h01.2) zero_lt_one
      (by exact_mod_cast Nat.factorial_pos k)).trans_eq (by simp)
  simpa using mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le

/-- Exact Mellin transform of the Cesàro–Riesz weight:
`mellin (cesaroRieszWeight k) s = (∏ j ∈ Finset.range (k + 1), (s + j))⁻¹` for `0 < s.re`. -/
theorem mellin_cesaroRieszWeight (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (cesaroRieszWeight k) s = (∏ j ∈ Finset.range (k + 1), (s + (j : ℂ)))⁻¹ := by
  induction k generalizing s with
  | zero =>
    have h1 : cesaroRieszWeight 0 = Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
      ext t; simp [cesaroRieszWeight_def, Set.indicator, Set.mem_Ioc]
    rw [h1, (hasMellin_one_Ioc hs).2]; simp [one_div]
  | succ k ih =>
    have hne : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hrew : ∀ (m : ℕ) (z : ℂ), mellin (cesaroRieszWeight m) z = ∫ u in Ioi (0 : ℝ),
        Complex.exp (-z * (u : ℂ)) * (((1 - Real.exp (-u)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) :=
      fun m z ↦ by
        rw [mellin_eq_setIntegral_Ioi_of_support_Ioc (fun _ ht ↦ cesaroRieszWeight_of_one_lt ht)]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        rw [cesaroRieszWeight_of_mem (Real.exp_pos _)
          (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hu]))]
    let g : ℝ → ℂ := fun u ↦ Complex.exp (-s * (u : ℂ)) *
      (((1 - Real.exp (-u)) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)
    let g' : ℝ → ℂ := fun u ↦ (-s) * g u + Complex.exp (-(s + 1) * (u : ℂ)) *
      (((1 - Real.exp (-u)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
    have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have hp_real : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ (k + 1) /
          ((k + 1).factorial : ℝ))
          (Real.exp (-u) * ((1 - Real.exp (-u)) ^ k / (k.factorial : ℝ))) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u := by
          simpa using (show HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u from by
            simpa using (hasDerivAt_neg u).exp).const_sub 1
        convert (h1.pow (k + 1)).div_const ((k + 1).factorial : ℝ) using 1
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      convert (hasDerivAt_cexp_neg_mul s u).mul hp_real.ofReal_comp using 1
      have hexp_eq : Complex.exp (-s * (u : ℂ)) * (Real.exp (-u) : ℂ) =
          Complex.exp (-(s + 1) * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [g', g]; rw [← hexp_eq]; push_cast; ring
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-s.re * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -s.re < 0) tendsto_id)
      refine squeeze_zero_norm' (a := fun u : ℝ ↦ Real.exp (-s.re * u)) ?_ h0
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp,
        show (-s * (u : ℂ)).re = -s.re * u by simp, Complex.norm_real]
      have h01 : 0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ 1 :=
        ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)],
          by linarith [Real.exp_pos (-u)]⟩
      have hdiv : ‖(1 - Real.exp (-u)) ^ (k + 1) / ((k + 1).factorial : ℝ)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h01.1 (k + 1)) (Nat.cast_nonneg _))]
        exact (div_le_div₀ zero_le_one (pow_le_one₀ h01.1 h01.2) zero_lt_one
          (by exact_mod_cast Nat.factorial_pos (k + 1))).trans_eq (by simp)
      simpa using mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
    have hint1 := integrableOn_exp_neg_mul_one_sub_pow hs (k + 1)
    have hint2 := integrableOn_exp_neg_mul_one_sub_pow (s := s + 1) (by simpa using by linarith) k
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv 0).continuousAt.continuousWithinAt (fun u _ ↦ hderiv u)
      ((hint1.const_mul (-s)).add hint2) hg_tendsto
    have hsplit : ∫ u in Ioi (0 : ℝ), g' u =
        (-s) * mellin (cesaroRieszWeight (k + 1)) s + mellin (cesaroRieszWeight k) (s + 1) := by
      rw [integral_add (hint1.const_mul (-s)) hint2, integral_const_mul, ← hrew (k + 1) s,
        ← hrew k (s + 1)]
    rw [show g 0 = 0 by simp [g], sub_zero, hsplit] at hftc
    have hrec : mellin (cesaroRieszWeight (k + 1)) s =
        s⁻¹ * mellin (cesaroRieszWeight k) (s + 1) := by
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]; linear_combination -hftc
    rw [hrec, ih (s := s + 1) (by simpa using by linarith), ← mul_inv]
    congr 1; conv_rhs => rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring

/-- Integrability of `u ↦ exp (-s * u) * u^k / k!` on `Ioi 0` for `0 < s.re`. -/
private theorem integrableOn_exp_neg_mul_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦
        Complex.exp (-s * (u : ℂ)) * ((u ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) (Ioi 0) := by
  have hsub : 0 < s.re / 2 := by linarith
  have hlim : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-(s.re / 2) * u)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.Tendsto.const_mul_atTop hsub tendsto_id)).const_mul ((s.re / 2) ^ k)⁻¹
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hsub.ne'),
      one_mul, neg_mul]
  obtain ⟨R, hR⟩ :=
    Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let M : ℝ := max 1 (max R 0 ^ k)
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(s.re / 2) < 0) 0).const_mul M).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := hu
  rw [norm_mul, Complex.norm_exp, show (-s * (u : ℂ)).re = -s.re * u by simp,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdiv : u ^ k / (k.factorial : ℝ) ≤ u ^ k :=
    div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)
  have hsplit : Real.exp (-s.re * u) = Real.exp (-(s.re / 2) * u) * Real.exp (-(s.re / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod_le : Real.exp (-(s.re / 2) * u) * u ^ k ≤ M := by
    by_cases huR : R ≤ u
    · have hb := hR u huR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
      linarith [le_max_left (1 : ℝ) (max R 0 ^ k)]
    · have h1 : Real.exp (-(s.re / 2) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-(s.re / 2) * u) * u ^ k ≤ 1 * (max R 0) ^ k :=
            mul_le_mul h1 (pow_le_pow_left₀ hu_pos.le
              (le_trans (le_of_not_ge huR) (le_max_left R 0)) k) (by positivity) zero_le_one
        _ ≤ M := by rw [one_mul]; exact le_max_right _ _
  calc Real.exp (-s.re * u) * (u ^ k / (k.factorial : ℝ))
      ≤ Real.exp (-s.re * u) * u ^ k := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
    _ = (Real.exp (-(s.re / 2) * u) * u ^ k) * Real.exp (-(s.re / 2) * u) := by rw [hsplit]; ring
    _ ≤ M * Real.exp (-(s.re / 2) * u) := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le

/-- Exact Mellin transform of the logarithmic Riesz weight:
`mellin (logRieszWeight k) s = (s ^ (k + 1))⁻¹` for `0 < s.re`. -/
theorem mellin_logRieszWeight (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (logRieszWeight k) s = (s ^ (k + 1))⁻¹ := by
  induction k with
  | zero =>
    have h1 : logRieszWeight 0 = Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) := by
      ext t; simp [logRieszWeight_def, Set.indicator, Set.mem_Ioc]
    rw [h1, (hasMellin_one_Ioc hs).2]; simp [one_div]
  | succ k ih =>
    have hne : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hrew : ∀ m : ℕ, mellin (logRieszWeight m) s = ∫ u in Ioi (0 : ℝ),
        Complex.exp (-s * (u : ℂ)) * ((u ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := fun m ↦ by
      rw [mellin_eq_setIntegral_Ioi_of_support_Ioc (fun _ ht ↦ logRieszWeight_of_one_lt ht)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [logRieszWeight_of_mem (Real.exp_pos _)
        (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hu])), Real.log_exp, neg_neg]
    let g : ℝ → ℂ := fun u ↦
      Complex.exp (-s * (u : ℂ)) * ((u ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)
    let g' : ℝ → ℂ := fun u ↦
      (-s) * g u + Complex.exp (-s * (u : ℂ)) * ((u ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
    have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have hp_real : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1).factorial : ℝ))
          (u ^ k / (k.factorial : ℝ)) u := by
        convert ((hasDerivAt_pow (k + 1) u).div_const ((k + 1).factorial : ℝ)) using 1
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      convert (hasDerivAt_cexp_neg_mul s u).mul hp_real.ofReal_comp using 1
      simp only [g', g]; ring
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        (Filter.Tendsto.const_mul_atTop hs tendsto_id)).const_mul
        ((s.re ^ (k + 1) * ((k + 1).factorial : ℝ))⁻¹)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [norm_mul, Complex.norm_exp, show (-s * (u : ℂ)).re = -s.re * u by simp,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, neg_mul]
      field_simp [pow_ne_zero (k + 1) hs.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))]
    have hint1 := integrableOn_exp_neg_mul_pow hs (k + 1)
    have hint2 := integrableOn_exp_neg_mul_pow hs k
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv 0).continuousAt.continuousWithinAt (fun u _ ↦ hderiv u)
      ((hint1.const_mul (-s)).add hint2) hg_tendsto
    rw [integral_add (hint1.const_mul (-s)) hint2, integral_const_mul, ← hrew (k + 1), ← hrew k,
      show g 0 = 0 by simp [g], sub_zero] at hftc
    have hrec : mellin (logRieszWeight (k + 1)) s = s⁻¹ * mellin (logRieszWeight k) s := by
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]; linear_combination -hftc
    rw [hrec, ih, ← mul_inv, ← pow_succ']

/-- Shared Fubini + Mellin inversion kernel for absolutely convergent Dirichlet series. -/
private theorem smoothed_lseries_mellin_inversion_core {f : ℕ → ℂ} {w : ℝ → ℂ} {X c : ℝ}
    (hX : 0 < X) (hw0 : w 0 = 0) (hw_mellin : MellinConvergent w (c : ℂ))
    (hw_vert : Complex.VerticalIntegrable (mellin w) c)
    (hw_cont : ∀ n : ℕ, 0 < n → ContinuousAt w ((n : ℝ) / X))
    (hf : LSeriesSummable f (c : ℂ)) :
    ∑' n : ℕ, f n * w ((n : ℝ) / X) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries f ((c : ℂ) + t * Complex.I) *
          mellin w ((c : ℂ) + t * Complex.I) * (X : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term f ((c : ℂ) + t * Complex.I) n *
      mellin w ((c : ℂ) + t * Complex.I) * (X : ℂ) ^ ((c : ℂ) + t * Complex.I)
  have hterm_norm : ∀ (n : ℕ) (t : ℝ),
      ‖F n t‖ = ‖LSeries.term f (c : ℂ) n‖ * X ^ c * ‖mellin w ((c : ℂ) + t * Complex.I)‖ := by
    intro n t
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, add_re, ofReal_re, mul_re,
      I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    refine (hw_vert.norm.const_mul (‖LSeries.term f (c : ℂ) n‖ * X ^ c)).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ (hterm_norm n t).le)
    have hcont_t : Continuous (fun t : ℝ ↦ LSeries.term f ((c : ℂ) + t * Complex.I) n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa using continuous_const
      · simp only [LSeries.term, hn0.ne', ↓reduceIte]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        exact continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hnC))
          (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))
    have hcont_X : Continuous (fun t : ℝ ↦ (X : ℂ) ^ ((c : ℂ) + t * Complex.I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
    exact (hcont_t.aestronglyMeasurable.mul hw_vert.aestronglyMeasurable).mul
      hcont_X.aestronglyMeasurable
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hrew : (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) =
        fun n : ℕ ↦ (X ^ c * ∫ t : ℝ, ‖mellin w ((c : ℂ) + t * Complex.I)‖) *
          ‖LSeries.term f (c : ℂ) n‖ := by
      ext n; simp_rw [hterm_norm, mul_assoc]; rw [integral_const_mul, integral_const_mul]; ring
    rw [hrew]; exact (summable_norm_iff.mpr hf).mul_left _
  have hterm_eq : ∀ n : ℕ,
      f n * w ((n : ℝ) / X) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [F, hw0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hinv := mellinInv_mellin_eq c w (div_pos hn_pos hX) hw_mellin hw_vert (hw_cont n hn0)
      rw [← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div,
        ← mul_assoc, mul_comm (f n), mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [F, LSeries.term, hn0.ne', ↓reduceIte, smul_eq_mul]
      have hcpow : (((n : ℝ) / X : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) =
          ((n : ℂ) ^ ((c : ℂ) + t * Complex.I))⁻¹ * (X : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
        have hq : (((n : ℝ) / X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hn_pos hX).ne'
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hXC : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
        rw [Complex.cpow_def_of_ne_zero hq, Complex.cpow_def_of_ne_zero hnC,
          Complex.cpow_def_of_ne_zero hXC, ← Complex.ofReal_log (div_pos hn_pos hX).le,
          ← Complex.ofReal_log hX.le, show Complex.log (n : ℂ) = (Real.log n : ℂ) from by
            simp [Complex.ofReal_log hn_pos.le],
          Real.log_div hn_pos.ne' hX.ne', ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hcpow, div_eq_mul_inv]; ring
  have hpoint : ∀ t : ℝ, ∑' n : ℕ, F n t = LSeries f ((c : ℂ) + t * Complex.I) *
      mellin w ((c : ℂ) + t * Complex.I) * (X : ℂ) ^ ((c : ℂ) + t * Complex.I) := fun t ↦ by
    simp only [F, mul_assoc]; rw [tsum_mul_right]; simp only [LSeries]
  calc ∑' n : ℕ, f n * w ((n : ℝ) / X)
      = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t := tsum_congr hterm_eq
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, ∫ t : ℝ, F n t := tsum_mul_left
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, F n t := by
        rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, LSeries f ((c : ℂ) + t * Complex.I) *
          mellin w ((c : ℂ) + t * Complex.I) * (X : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

/-- Integrability of `(c^2 + t^2)⁻¹` on `ℝ` for `0 < c`. -/
private theorem integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹ := by
  refine ((integrable_inv_one_add_sq.comp_div hc.ne').const_mul (c ^ 2)⁻¹).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  field_simp [hc2]

/-- Truncation of `∑' n, f n * w (n / x)` to `Finset.Icc 1 ⌊x⌋₊` for `(0, 1]`-supported `w`. -/
private theorem tsum_mul_support_Ioc_eq {f : ℕ → ℂ} {w : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hw0 : w 0 = 0) (hw1 : ∀ t : ℝ, 1 < t → w t = 0) :
    ∑' n : ℕ, f n * w ((n : ℝ) / x) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * w ((n : ℝ) / x) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [hw0]
  · simp only [Finset.mem_Icc, not_and, not_le] at hn
    rw [hw1 _ ((one_lt_div hx).mpr ((Nat.floor_lt hx.le).mp (hn hn0))), mul_zero]

/-- **Exact Cesàro–Riesz smoothed Perron formula.**
For `k ≥ 1`, `x > 0`, `c > 0`, and `LSeriesSummable f c`, the `k`-th Cesàro–Riesz weighted partial
sum equals the exact absolutely convergent vertical Mellin integral (with no `x ∈ ℕ` jump). -/
theorem cesaro_riesz_perron_exact {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ℂ} {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hf : LSeriesSummable f (c : ℂ)) :
    ((k.factorial : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((1 - (n : ℝ) / x : ℝ) : ℂ) ^ k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries f ((c : ℂ) + t * Complex.I) *
          (x : ℂ) ^ ((c : ℂ) + t * Complex.I) /
            ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + t * Complex.I + (j : ℂ)) := by
  have hw_cont_pos : ContinuousOn (cesaroRieszWeight k) (Ioi 0) := by
    have hEq : EqOn (cesaroRieszWeight k)
        (fun t : ℝ ↦ (((max (1 - t) 0) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) (Ioi 0) := by
      intro t ht; dsimp only
      by_cases ht1 : t ≤ 1
      · rw [cesaroRieszWeight_of_mem ht ht1, max_eq_left (by linarith)]
      · rw [cesaroRieszWeight_of_one_lt (not_le.mp ht1), max_eq_right (by linarith),
          zero_pow (by omega : k ≠ 0), zero_div, Complex.ofReal_zero]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (((max (1 - t) 0) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)).continuousOn.congr hEq
  have hw_mellin : MellinConvergent (cesaroRieszWeight k) (c : ℂ) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ ((c : ℂ) - 1) • cesaroRieszWeight k t)
        (Ioi 0) := fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t _
      (Or.inr (mem_Ioi.mp ht).ne')).continuousWithinAt.smul (hw_cont_pos t ht)
    refine ((hasMellin_one_Ioc (s := (c : ℂ)) (by simpa using hc)).1.norm).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, norm_smul]
    by_cases ht1 : t ≤ 1
    · rw [cesaroRieszWeight_of_mem ht ht1, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, ht1⟩),
        norm_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (pow_nonneg (by linarith) k) (Nat.cast_nonneg _))]
      have hle : (1 - t) ^ k / (k.factorial : ℝ) ≤ 1 :=
        (div_le_div₀ zero_le_one (pow_le_one₀ (by linarith) (by linarith [mem_Ioi.mp ht]))
          zero_lt_one (by exact_mod_cast Nat.factorial_pos k)).trans_eq (by simp)
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    · rw [cesaroRieszWeight_of_one_lt (not_le.mp ht1), norm_zero, mul_zero]; positivity
  have hw_vert : Complex.VerticalIntegrable (mellin (cesaroRieszWeight k)) c := by
    have hEq : (fun t : ℝ ↦ mellin (cesaroRieszWeight k) ((c : ℂ) + t * Complex.I)) =
        fun t : ℝ ↦ (∏ j ∈ Finset.range (k + 1), ((c : ℂ) + t * Complex.I + (j : ℂ)))⁻¹ :=
      funext fun t ↦ mellin_cesaroRieszWeight k (by simpa using hc)
    rw [Complex.VerticalIntegrable, hEq]
    refine (integrable_inv_sq_add_sq hc).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun t ↦
        Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_)
      have := congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) j]
    · filter_upwards with t
      rw [norm_inv, norm_prod]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hpeel : ∏ j ∈ Finset.range (m + 1 + 1), ‖(c : ℂ) + t * Complex.I + (j : ℂ)‖ =
          (∏ j ∈ Finset.range m, ‖(c : ℂ) + t * Complex.I + ((j + 2 : ℕ) : ℂ)‖) *
            ‖(c : ℂ) + t * Complex.I + 1‖ * ‖(c : ℂ) + t * Complex.I‖ := by
        rw [Finset.prod_range_succ', Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, zero_add]
        congr 2; refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring_nf
      have hge1 : ∀ r : ℕ, (1 : ℝ) ≤
          ∏ j ∈ Finset.range r, ‖(c : ℂ) + t * Complex.I + ((j + 2 : ℕ) : ℂ)‖ := fun r ↦ by
        induction r with
        | zero => simp
        | succ n ihn =>
          rw [Finset.prod_range_succ]
          have h1 : (1 : ℝ) ≤ ‖(c : ℂ) + t * Complex.I + ((n + 2 : ℕ) : ℂ)‖ := by
            have hre : (1 : ℝ) ≤ ((c : ℂ) + t * Complex.I + ((n + 2 : ℕ) : ℂ)).re := by
              simp; linarith [Nat.cast_nonneg (α := ℝ) n]
            exact hre.trans (Complex.re_le_norm _)
          nlinarith
      have hn0 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * Complex.I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * Complex.I + 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; refine Real.sqrt_le_sqrt ?_
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im]; nlinarith
      have hsq : c ^ 2 + t ^ 2 ≤
          ∏ j ∈ Finset.range (m + 1 + 1), ‖(c : ℂ) + t * Complex.I + (j : ℂ)‖ := by
        rw [hpeel]
        calc c ^ 2 + t ^ 2 = 1 * (Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2)) := by
              rw [one_mul, Real.mul_self_sqrt (by positivity)]
          _ ≤ (∏ j ∈ Finset.range m, ‖(c : ℂ) + t * Complex.I + ((j + 2 : ℕ) : ℂ)‖) *
                (‖(c : ℂ) + t * Complex.I + 1‖ * ‖(c : ℂ) + t * Complex.I‖) :=
              mul_le_mul (hge1 m) (mul_le_mul hn1 hn0 (Real.sqrt_nonneg _) (norm_nonneg _))
                (by positivity) (by linarith [hge1 m])
          _ = _ := by ring
      exact inv_anti₀ (by positivity) hsq
  have hcore := smoothed_lseries_mellin_inversion_core hx (cesaroRieszWeight_zero k)
    hw_mellin hw_vert (fun n hn0 ↦ hw_cont_pos.continuousAt (Ioi_mem_nhds
      (div_pos (Nat.cast_pos.mpr hn0) hx))) hf
  have hlhs : ∑' n : ℕ, f n * cesaroRieszWeight k ((n : ℝ) / x) =
      ((k.factorial : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((1 - (n : ℝ) / x : ℝ) : ℂ) ^ k := by
    rw [tsum_mul_support_Ioc_eq hx (cesaroRieszWeight_zero k)
      (fun _ h ↦ cesaroRieszWeight_of_one_lt h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [cesaroRieszWeight_of_mem (div_pos (Nat.cast_pos.mpr (by omega)) hx)
      ((div_le_one hx).mpr ((Nat.le_floor_iff hx.le).mp hn.2))]; push_cast; ring
  rw [← hlhs, hcore]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [mellin_cesaroRieszWeight k (by simpa using hc), div_eq_mul_inv]; ring

/-- **Exact logarithmic Riesz smoothed Perron formula.**
For `k ≥ 1`, `x > 0`, `c > 0`, and `LSeriesSummable f c`, the `k`-th logarithmic Riesz weighted
partial sum equals the exact absolutely convergent vertical Mellin integral. -/
theorem log_riesz_perron_exact {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ℂ} {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hf : LSeriesSummable f (c : ℂ)) :
    ((k.factorial : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((Real.log (x / n) : ℝ) : ℂ) ^ k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries f ((c : ℂ) + t * Complex.I) *
          (x : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I) ^ (k + 1) := by
  have hw_cont_pos : ContinuousOn (logRieszWeight k) (Ioi 0) := by
    have hEq : EqOn (logRieszWeight k)
        (fun t : ℝ ↦ (((max (-Real.log t) 0) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) (Ioi 0) := by
      intro t ht; dsimp only
      by_cases ht1 : t ≤ 1
      · rw [logRieszWeight_of_mem ht ht1, max_eq_left (neg_nonneg.mpr (Real.log_nonpos ht.le ht1))]
      · rw [logRieszWeight_of_one_lt (not_le.mp ht1),
          max_eq_right (neg_nonpos.mpr (Real.log_pos (not_le.mp ht1)).le),
          zero_pow (by omega : k ≠ 0), zero_div, Complex.ofReal_zero]
    exact ContinuousOn.congr (fun t ht ↦ (Complex.continuous_ofReal.continuousAt.comp
      ((((Real.continuousAt_log (mem_Ioi.mp ht).ne').neg.max
        continuousAt_const).pow k).div_const _)).continuousWithinAt) hEq
  have hw_mellin : MellinConvergent (logRieszWeight k) (c : ℂ) := by
    have hlog_bd : ∀ t ∈ Ioc (0 : ℝ) 1,
        (-Real.log t) ^ k / (k.factorial : ℝ) ≤ (2 * k / c) ^ k * t ^ (-(c / 2)) := fun t ht ↦ by
      refine (div_le_self (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)) k)
        (by exact_mod_cast Nat.factorial_pos k)).trans ?_
      have h1 : (c / (2 * k)) * (-Real.log t) ≤ Real.exp ((c / (2 * k)) * (-Real.log t)) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have h2 : -Real.log t ≤ (2 * k / c) * t ^ (-(c / (2 * k))) := by
        have hexp : Real.exp ((c / (2 * k)) * (-Real.log t)) = t ^ (-(c / (2 * k))) := by
          rw [Real.rpow_def_of_pos ht.1]; congr 1; ring
        rw [← hexp]
        calc -Real.log t = (2 * k / c) * ((c / (2 * k)) * (-Real.log t)) := by
              field_simp [hc.ne', show (k : ℝ) ≠ 0 by positivity]
          _ ≤ (2 * k / c) * Real.exp ((c / (2 * k)) * (-Real.log t)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (-Real.log t) ^ k ≤ ((2 * k / c) * t ^ (-(c / (2 * k)))) ^ k :=
            pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)) h2 k
        _ = (2 * k / c) ^ k * (t ^ (-(c / (2 * k)))) ^ k := mul_pow _ _ _
        _ = (2 * k / c) ^ k * t ^ (-(c / 2)) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
            congr 1; field_simp [show (k : ℝ) ≠ 0 by positivity]
    have h1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((c : ℂ) - 1) • logRieszWeight k t)
        (Ioc 0 1) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ (2 * k / c) ^ k * t ^ (c / 2 - 1)) (Ioc 0 1) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c / 2 - 1)).1).const_mul _
      have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ ((c : ℂ) - 1) • logRieszWeight k t)
          (Ioc 0 1) := fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t _
        (Or.inr ht.1.ne')).continuousWithinAt.smul ((hw_cont_pos t ht.1).mono Ioc_subset_Ioi_self)
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnn : 0 ≤ (-Real.log t) ^ k / (k.factorial : ℝ) :=
        div_nonneg (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)) k)
          (Nat.cast_nonneg _)
      rw [logRieszWeight_of_mem ht.1 ht.2, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
        sub_re, ofReal_re, one_re, Complex.norm_real, Real.norm_of_nonneg hnn]
      calc t ^ (c - 1) * ((-Real.log t) ^ k / (k.factorial : ℝ))
            ≤ t ^ (c - 1) * ((2 * k / c) ^ k * t ^ (-(c / 2))) :=
              mul_le_mul_of_nonneg_left (hlog_bd t ht) (Real.rpow_nonneg ht.1.le _)
        _ = (2 * k / c) ^ k * (t ^ (c - 1) * t ^ (-(c / 2))) := by ring
        _ = (2 * k / c) ^ k * t ^ (c / 2 - 1) := by rw [← Real.rpow_add ht.1]; congr 2; ring
    rw [MellinConvergent, (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact h1.union ((integrableOn_zero (s := Ioi (1 : ℝ))).congr_fun
      (fun t ht ↦ by simp [logRieszWeight_of_one_lt ht]) measurableSet_Ioi)
  have hw_vert : Complex.VerticalIntegrable (mellin (logRieszWeight k)) c := by
    have hEq : (fun t : ℝ ↦ mellin (logRieszWeight k) ((c : ℂ) + t * Complex.I)) =
        fun t : ℝ ↦ (((c : ℂ) + t * Complex.I) ^ (k + 1))⁻¹ :=
      funext fun t ↦ mellin_logRieszWeight k (by simpa using hc)
    rw [Complex.VerticalIntegrable, hEq]
    refine ((integrable_inv_sq_add_sq hc).const_mul (c ^ (k - 1))⁻¹).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_)
      have := congrArg Complex.re (eq_zero_of_pow_eq_zero h0); simp at this; linarith
    · filter_upwards with t
      rw [norm_inv, norm_pow, ← mul_inv]
      have hnsq : ‖(c : ℂ) + t * Complex.I‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hc_le : c ≤ ‖(c : ℂ) + t * Complex.I‖ := by
        simpa using Complex.re_le_norm ((c : ℂ) + t * Complex.I)
      have hpow_ge : c ^ (k - 1) * (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * Complex.I‖ ^ (k + 1) := by
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add, hnsq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hc_le _) (by positivity)
      exact inv_anti₀ (by positivity) hpow_ge
  have hcore := smoothed_lseries_mellin_inversion_core hx (logRieszWeight_zero k)
    hw_mellin hw_vert (fun n hn0 ↦ hw_cont_pos.continuousAt (Ioi_mem_nhds
      (div_pos (Nat.cast_pos.mpr hn0) hx))) hf
  have hlhs : ∑' n : ℕ, f n * logRieszWeight k ((n : ℝ) / x) =
      ((k.factorial : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((Real.log (x / n) : ℝ) : ℂ) ^ k := by
    rw [tsum_mul_support_Ioc_eq hx (logRieszWeight_zero k) (fun _ h ↦ logRieszWeight_of_one_lt h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [logRieszWeight_of_mem (div_pos hn_pos hx)
      ((div_le_one hx).mpr ((Nat.le_floor_iff hx.le).mp hn.2)),
      show -Real.log ((n : ℝ) / x) = Real.log (x / n) by
        rw [Real.log_div hn_pos.ne' hx.ne', Real.log_div hx.ne' hn_pos.ne']; ring]
    push_cast; ring
  rw [← hlhs, hcore]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [mellin_logRieszWeight k (by simpa using hc), div_eq_mul_inv]; ring

/-! ### Section 5: Smooth compactly supported cutoffs and Mellin inversion -/

/-- Pullback of a compactly supported smooth cutoff on `(0, ∞)` to `ℝ` via `u ↦ exp (-u)`. -/
private theorem hasCompactSupport_exp_neg_comp {w : ℝ → ℂ} (hw_supp : HasCompactSupport w)
    (hw_pos : tsupport w ⊆ Ioi 0) (c : ℝ) :
    HasCompactSupport (fun u : ℝ ↦ ((Real.exp (-c * u) : ℝ) : ℂ) * w (Real.exp (-u))) := by
  have hcomp_img : IsCompact ((fun t : ℝ ↦ -Real.log t) '' tsupport w) :=
    hw_supp.image_of_continuousOn fun t ht ↦
      (Real.continuousAt_log (hw_pos ht).ne').neg.continuousWithinAt
  have hsub : Function.support (fun u : ℝ ↦ ((Real.exp (-c * u) : ℝ) : ℂ) * w (Real.exp (-u))) ⊆
      (fun t : ℝ ↦ -Real.log t) '' tsupport w := fun u hu ↦
    ⟨Real.exp (-u), subset_tsupport w (right_ne_zero_of_mul (Function.mem_support.mp hu)),
      by simp [Real.log_exp]⟩
  exact HasCompactSupport.of_support_subset_isCompact hcomp_img hsub

/-- Fourier-type representation of `mellin w (c + i t)` using `φ u = exp (-c u) * w (exp (-u))`. -/
private theorem mellin_eq_exp_fourier (w : ℝ → ℂ) (c t : ℝ) :
    mellin w ((c : ℂ) + t * Complex.I) =
      ∫ u : ℝ, Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I) *
        (((Real.exp (-c * u) : ℝ) : ℂ) * w (Real.exp (-u))) := by
  rw [mellin_eq_integral_exp_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Super-polynomial vertical decay of the Mellin transform of `C_c^∞(0, ∞)` weights.**
For any smooth compactly supported `w : ℝ → ℂ` with `tsupport w ⊆ Ioi 0`, every abscissa `c : ℝ`,
and every order `A : ℕ`, there exists `C ≥ 0` such that
`‖mellin w (c + i t)‖ ≤ C * (1 + |t|) ^ (-A)` for all `t : ℝ`. -/
theorem mellinSmoothCutoff_rapidDecay {w : ℝ → ℂ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_supp : HasCompactSupport w)
    (hw_pos : tsupport w ⊆ Ioi 0) (c : ℝ) (A : ℕ) :
    ∃ C ≥ 0, ∀ t : ℝ,
      ‖mellin w ((c : ℂ) + t * Complex.I)‖ ≤ C * (1 + |t|) ^ (-(A : ℝ)) := by
  let φ : ℝ → ℂ := fun u ↦ ((Real.exp (-c * u) : ℝ) : ℂ) * w (Real.exp (-u))
  have hφ_supp : HasCompactSupport φ := hasCompactSupport_exp_neg_comp hw_supp hw_pos c
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
      (hw_smooth.comp (Real.contDiff_exp.comp contDiff_neg))
  have hψ_props : ∀ k : ℕ,
      ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k φ) ∧ HasCompactSupport (iteratedDeriv k φ) := by
    intro k; induction k with
    | zero => simpa using ⟨hφ_smooth, hφ_supp⟩
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2, ih.2.deriv⟩
  have hibp : ∀ (k : ℕ) (t : ℝ),
      ((t : ℂ) * Complex.I) ^ k * ∫ u : ℝ, Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I) * φ u =
        ∫ u : ℝ, Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I) * iteratedDeriv k φ u := by
    intro k; induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      obtain ⟨hψ_smooth, hψ_supp⟩ := hψ_props k
      let E : ℝ → ℂ := fun u ↦ Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I)
      have hE_deriv : ∀ u : ℝ, HasDerivAt E ((-(t : ℂ) * Complex.I) * E u) u := fun u ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * (x : ℂ) * Complex.I)
            (-(t : ℂ) * Complex.I) u := by
          simpa using ((hasDerivAt_id u).ofReal_comp.const_mul (-(t : ℂ))).mul_const Complex.I
        convert hlin.cexp using 1; ring
      have hE_cont : Continuous E := by fun_prop
      have hψ_deriv : ∀ u : ℝ, HasDerivAt (iteratedDeriv k φ) (deriv (iteratedDeriv k φ) u) u :=
        fun u ↦ (hψ_smooth.differentiable (by simp) u).hasDerivAt
      have h1 : Integrable (fun u : ℝ ↦ E u * deriv (iteratedDeriv k φ) u) :=
        (hE_cont.mul (hψ_smooth.continuous_deriv (by simp))).integrable_of_hasCompactSupport
          hψ_supp.deriv.mul_left
      have h2 : Integrable (fun u : ℝ ↦ ((-(t : ℂ) * Complex.I) * E u) * iteratedDeriv k φ u) :=
        ((continuous_const.mul hE_cont).mul hψ_smooth.continuous).integrable_of_hasCompactSupport
          hψ_supp.mul_left
      have h3 : Integrable (fun u : ℝ ↦ E u * iteratedDeriv k φ u) :=
        (hE_cont.mul hψ_smooth.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
      have hstep := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun u _ ↦ hE_deriv u) (fun u _ ↦ hψ_deriv u) h1 h2 h3
      have hneg : -∫ u : ℝ, (-(t : ℂ) * Complex.I) * E u * iteratedDeriv k φ u =
          ((t : ℂ) * Complex.I) * ∫ u : ℝ, E u * iteratedDeriv k φ u := by
        have hrew : (fun u : ℝ ↦ (-(t : ℂ) * Complex.I) * E u * iteratedDeriv k φ u) =
            fun u : ℝ ↦ (-(t : ℂ) * Complex.I) * (E u * iteratedDeriv k φ u) := by ext u; ring
        rw [hrew, integral_const_mul]; ring
      rw [iteratedDeriv_succ, pow_succ', mul_assoc, ih t, ← hneg]; exact hstep.symm
  let M₀ : ℝ := ∫ u : ℝ, ‖φ u‖
  let MA : ℝ := ∫ u : ℝ, ‖iteratedDeriv A φ u‖
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hMA : 0 ≤ MA := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨(2 : ℝ) ^ A * (M₀ + MA), by positivity, fun t ↦ ?_⟩
  have hE_norm : ∀ u : ℝ, ‖Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I)‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp]; simp
  have h0_bd : ‖mellin w ((c : ℂ) + t * Complex.I)‖ ≤ M₀ := by
    rw [mellin_eq_exp_fourier]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [norm_mul, hE_norm u, one_mul]))
  have hA_bd : |t| ^ A * ‖mellin w ((c : ℂ) + t * Complex.I)‖ ≤ MA := by
    have hnorm := congrArg norm (hibp A t)
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, ← mellin_eq_exp_fourier] at hnorm
    rw [hnorm]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [norm_mul, hE_norm u, one_mul]))
  have hpow : (1 + |t|) ^ A ≤ (2 : ℝ) ^ A * (1 + |t| ^ A) := by
    have h1 : 1 + |t| ≤ 2 * max 1 |t| := by
      rcases le_total 1 |t| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h2 : (max (1 : ℝ) |t|) ^ A ≤ 1 + |t| ^ A := by
      rcases le_total 1 |t| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg t) A]
    calc
      (1 + |t|) ^ A ≤ (2 * max 1 |t|) ^ A := pow_le_pow_left₀ (by positivity) h1 A
      _ = (2 : ℝ) ^ A * (max 1 |t|) ^ A := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ A * (1 + |t| ^ A) := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ A)]
  calc
    ‖mellin w ((c : ℂ) + t * Complex.I)‖ * (1 + |t|) ^ A
      ≤ ‖mellin w ((c : ℂ) + t * Complex.I)‖ * ((2 : ℝ) ^ A * (1 + |t| ^ A)) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ A * (‖mellin w ((c : ℂ) + t * Complex.I)‖ +
          |t| ^ A * ‖mellin w ((c : ℂ) + t * Complex.I)‖) := by ring
    _ ≤ (2 : ℝ) ^ A * (M₀ + MA) :=
        mul_le_mul_of_nonneg_left (add_le_add h0_bd hA_bd) (by positivity)

/-- **Smoothed Mellin inversion identity for Dirichlet series.**
For any `f : ℕ → ℂ` with `LSeriesSummable f c`, any smooth compactly supported cutoff
`w : ℝ → ℂ` with `tsupport w ⊆ Ioi 0`, and any `X > 0`,
`∑' n, f n * w (n / X) = (2π)⁻¹ ∫_ℝ L(f, c + it) * mellin w (c + it) * X^{c + it} dt`. -/
theorem smoothed_lseries_mellin_inversion {f : ℕ → ℂ} {w : ℝ → ℂ} {X c : ℝ}
    (hX : 0 < X) (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_supp : HasCompactSupport w)
    (hw_pos : tsupport w ⊆ Ioi 0) (hf : LSeriesSummable f (c : ℂ)) :
    ∑' n : ℕ, f n * w ((n : ℝ) / X) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries f ((c : ℂ) + t * Complex.I) *
          mellin w ((c : ℂ) + t * Complex.I) * (X : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
  have hw0 : w 0 = 0 := by by_contra h; exact lt_irrefl (0 : ℝ) (hw_pos (subset_tsupport w h))
  have hw_mellin : MellinConvergent w (c : ℂ) := by
    have hcont_tsupp : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ ((c : ℂ) - 1) • w t) (tsupport w) :=
      fun t ht ↦ ((Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (hw_pos ht).ne')).smul
        hw_smooth.continuous.continuousAt).continuousWithinAt
    have hint_compl : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((c : ℂ) - 1) • w t)
        (Ioi (0 : ℝ) \ tsupport w) :=
      (integrableOn_zero (s := Ioi (0 : ℝ) \ tsupport w)).congr_fun
        (fun t ht ↦ by simp [image_eq_zero_of_notMem_tsupport ht.2])
        (measurableSet_Ioi.diff (isClosed_tsupport w).measurableSet)
    exact (hint_compl.union (hcont_tsupp.integrableOn_compact hw_supp)).mono_set fun t ht ↦ by
      by_cases hmem : t ∈ tsupport w
      · exact Or.inr hmem
      · exact Or.inl ⟨ht, hmem⟩
  have hw_vert : Complex.VerticalIntegrable (mellin w) c := by
    obtain ⟨C, hC, hdec⟩ := mellinSmoothCutoff_rapidDecay hw_smooth hw_supp hw_pos c 2
    let φ : ℝ → ℂ := fun u ↦ ((Real.exp (-c * u) : ℝ) : ℂ) * w (Real.exp (-u))
    have hφ_cont : Continuous φ :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul
        (hw_smooth.continuous.comp (Real.continuous_exp.comp continuous_neg))
    have hcont_m : Continuous fun t : ℝ ↦ mellin w ((c : ℂ) + t * Complex.I) := by
      rw [show (fun t : ℝ ↦ mellin w ((c : ℂ) + t * Complex.I)) =
          fun t : ℝ ↦ ∫ u : ℝ, Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I) * φ u from
        funext fun t ↦ mellin_eq_exp_fourier w c t]
      exact MeasureTheory.continuous_of_dominated (bound := fun u : ℝ ↦ ‖φ u‖)
        (fun _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-(_ : ℂ) * (u : ℂ) * Complex.I) * φ u).aestronglyMeasurable)
        (fun _ ↦ Filter.Eventually.of_forall fun u ↦ by rw [norm_mul, Complex.norm_exp]; simp)
        (hφ_cont.norm.integrable_of_hasCompactSupport
          (hasCompactSupport_exp_neg_comp hw_supp hw_pos c).norm)
        (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono' hcont_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 := hdec t; rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at h1
    refine h1.trans ?_
    have hsq : 1 + t ^ 2 ≤ 2 * (1 + |t|) ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    have hinv : ((1 + |t|) ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)
      rw [mul_inv_cancel₀ (by positivity)] at hmul; linarith
    calc C * ((1 + |t|) ^ 2)⁻¹ ≤ C * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC
      _ = 2 * C * (1 + t ^ 2)⁻¹ := by ring
  exact smoothed_lseries_mellin_inversion_core hX hw0 hw_mellin hw_vert
    (fun _ _ ↦ hw_smooth.continuous.continuousAt) hf

/-- Non-vacuity witness: there exists a smooth compactly supported cutoff `w : ℝ → ℂ` supported
inside `(0, ∞)` with `w 2 = 1`. -/
theorem exists_smoothCompactSupport_Ioi :
    ∃ w : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioi 0 ∧ w 2 = 1 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨fun t ↦ (b t : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, ?_, ?_⟩
  · have hsub : tsupport (fun t : ℝ ↦ (b t : ℂ)) ⊆ tsupport (b : ℝ → ℝ) :=
      closure_mono (s := Function.support (fun t : ℝ ↦ (b t : ℂ)))
        (t := Function.support (b : ℝ → ℝ)) fun t ht ↦ by simpa [Function.mem_support] using ht
    refine hsub.trans ?_
    rw [b.tsupport_eq]; intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht; simp only [b, mem_Ioi] at ht ⊢; linarith
  · have hmem : (2 : ℝ) ∈ Metric.closedBall (2 : ℝ) b.rIn := by simp [b]
    simp [b.one_of_mem_closedBall hmem]

end NumberTheory.PerronMellin
