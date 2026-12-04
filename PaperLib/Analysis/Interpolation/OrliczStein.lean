/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.OrliczCalderon
public import PaperLib.Analysis.Interpolation.DampedHadamard
public import PaperLib.Analysis.Interpolation.SteinInterpolation

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Voigt's Orlicz–Stein Complex Interpolation Theorem

Luxemburg Orlicz–Hölder inequality, Hirschman's subexponential three-lines lemma (`0 ≤ a < π`),
Voigt's Orlicz–Stein complex interpolation theorem (`J. Voigt, Math. Nachr. 157 (1992), Thm. 2.1`)
on simple functions and bounded `L²` operators, and the exact constant-`1` power-function `Lᵖ`
bridge.

## Main declarations

* `MeasureTheory.IsNFunction.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm`,
  `MeasureTheory.IsNFunction.integrable_mul_of_eLuxemburgNorm_lt_top`,
  `MeasureTheory.IsNFunction.enorm_integral_mul_le_two_mul_eLuxemburgNorm`,
  `MeasureTheory.eLuxemburgNorm_rpow_eq_eLpNorm`,
  `MeasureTheory.IsNFunction.eLuxemburgNorm_lim_le_liminf`.
* `TauCeti.norm_le_interp_of_subexp_constBoundary`, `TauCeti.orliczStein_enorm_integral_mul_le`,
  `TauCeti.orliczStein_eLuxemburgNorm_le`, `TauCeti.orliczStein_eLuxemburgNorm_le_of_constBoundary`.
* `TauCeti.orliczStein_clm_eLuxemburgNorm_le_simpleFunc`,
  `TauCeti.orliczStein_clm_eLuxemburgNorm_le`,
  `TauCeti.orliczStein_clm_eLuxemburgNorm_le_of_constBoundary`,
  `TauCeti.steinInterpolation_clm_eLpNorm_le_of_constBoundary`,
  `TauCeti.orliczStein_clm_rpow_eLuxemburgNorm_le`.
-/

public noncomputable section

open MeasureTheory Filter Set Complex
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Luxemburg Orlicz–Hölder, Power Bridge, Fatou, and Hirschman Three-Lines -/

namespace MeasureTheory

section OrliczHolderAndBridge

variable {α β E₁ E₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- **Luxemburg Orlicz–Hölder inequality** in `lintegral` form for an $N$-function `Ψ` and its
complementary $N$-function `nComplement Ψ`. -/
theorem IsNFunction.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {f : β → E₁} {g : β → E₂} {ν : Measure β}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂ν ≤ 2 * eLuxemburgNorm (toYoungFunction Ψ) f ν *
      eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν := by
  simpa [toYoungFunction_nComplement hΨ] using
    MeasureTheory.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΨ.isYoungFunction hf hg

/-- Product integrability in `L^Ψ(ν) × L^{\tilde{Ψ}}(ν)` when both extended Luxemburg norms
are finite. -/
theorem IsNFunction.integrable_mul_of_eLuxemburgNorm_lt_top {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {f g : β → ℂ} {ν : Measure β} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf_lt : eLuxemburgNorm (toYoungFunction Ψ) f ν < ∞)
    (hg_lt : eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν < ∞) :
    Integrable (fun y ↦ f y * g y) ν := by
  refine ⟨hf.mul hg, ?_⟩
  change ∫⁻ y, ‖f y * g y‖ₑ ∂ν < ∞; simp_rw [eNorm_mul]
  exact (hΨ.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hf hg).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf_lt) hg_lt)

/-- **Complex-integral Luxemburg Orlicz–Hölder inequality**, handling `0` and `∞` cases
unconditionally. -/
theorem IsNFunction.enorm_integral_mul_le_two_mul_eLuxemburgNorm {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {f g : β → ℂ} {ν : Measure β} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    ‖∫ y, f y * g y ∂ν‖ₑ ≤ 2 * eLuxemburgNorm (toYoungFunction Ψ) f ν *
      eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν := by
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Ψ) f ν) 0 with hf0 | hf0
  · rw [integral_eq_zero_of_ae (((eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΨ.isYoungFunction hf).1
      hf0).mono fun _ hy ↦ by simp [hy]), eNorm_zero]; exact zero_le
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν) 0 with
      hg0 | hg0
  · rw [integral_eq_zero_of_ae (((eLuxemburgNorm_eq_zero_iff_ae_eq_zero
      hΨ.nComplement.isYoungFunction hg).1 hg0).mono fun _ hy ↦ by simp [hy]), eNorm_zero]
    exact zero_le
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Ψ) f ν) ∞ with hftop | _
  · rw [hftop, ENNReal.mul_top two_ne_zero, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν) ∞ with
      hgtop | _
  · rw [hgtop, mul_assoc, ENNReal.mul_top hf0, ENNReal.mul_top two_ne_zero]; exact le_top
  exact (eNorm_integral_le_lintegral_eNorm _).trans <|
    (by simp_rw [eNorm_mul] : ∫⁻ y, ‖f y * g y‖ₑ ∂ν = ∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂ν).trans_le
      (hΨ.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hf hg)

/-- **Exact constant-`1` power-function Luxemburg–`Lᵖ` bridge (`1 ≤ p < ∞`)**:
`eLuxemburgNorm (toYoungFunction (fun t ↦ |t| ^ p)) g ν = eLpNorm g (ENNReal.ofReal p) ν`. -/
theorem eLuxemburgNorm_rpow_eq_eLpNorm {p : ℝ} (hp : 1 ≤ p) {g : α → E₁} {μ : Measure α}
    (hg : AEStronglyMeasurable g μ) :
    eLuxemburgNorm (toYoungFunction (fun t : ℝ ↦ |t| ^ p)) g μ =
      eLpNorm g (ENNReal.ofReal p) μ := by
  have hEq : toYoungFunction (fun t : ℝ ↦ |t| ^ p) = powerYoung p := by
    ext t; rw [toYoungFunction_apply, powerYoung_apply, abs_of_nonneg t.coe_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg (zero_le_one.trans hp),
      ENNReal.ofReal_coe_nnreal]
  rw [hEq, eLuxemburgNorm_powerYoung hp hg]

/-- **Fatou's lemma for `eLuxemburgNorm`** along an almost-everywhere convergent sequence. -/
theorem IsNFunction.eLuxemburgNorm_lim_le_liminf {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {gSeq : ℕ → β → ℂ} {g : β → ℂ} {ν : Measure β}
    (hgSeq : ∀ n, AEStronglyMeasurable (gSeq n) ν) (hg : AEStronglyMeasurable g ν)
    (hae : ∀ᵐ y ∂ν, Tendsto (fun n ↦ gSeq n y) atTop (𝓝 (g y))) :
    eLuxemburgNorm (toYoungFunction Ψ) g ν ≤
      atTop.liminf fun n ↦ eLuxemburgNorm (toYoungFunction Ψ) (gSeq n) ν := by
  by_contra hlt; push Not at hlt
  obtain ⟨r, hlim, hre⟩ := exists_between hlt
  lift r to ℝ≥0 using ne_top_of_lt hre with c
  have hc_pos : 0 < c := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hlim)
  have hfreq : ∃ᶠ n in atTop, eLuxemburgNorm (toYoungFunction Ψ) (gSeq n) ν ≤ (c : ℝ≥0∞) := by
    by_contra hnf; rw [not_frequently] at hnf
    exact (hlim.trans_le (le_liminf_of_le (by isBoundedDefault)
      (hnf.mono fun _ hn ↦ (not_le.1 hn).le))).false
  have hlim_le := liminf_le_of_frequently_le (hfreq.mono fun n hn ↦
    (eLuxemburgNorm_le_coe_iff hΨ.isYoungFunction (hgSeq n) hc_pos).1 hn) (by isBoundedDefault)
  have hfatou : ∫⁻ y, toYoungFunction Ψ (‖g y‖₊ / c) ∂ν ≤
      atTop.liminf (fun n ↦ ∫⁻ y, toYoungFunction Ψ (‖gSeq n y‖₊ / c) ∂ν) := by
    refine (lintegral_congr_ae ?_).symm.trans_le (lintegral_liminf_le' fun n ↦
      hΨ.isYoungFunction.measurable.comp_aemeasurable ((hgSeq n).nnNorm.aemeasurable.div_const c))
    filter_upwards [hae] with y hy
    have htend : Tendsto (fun n ↦ toYoungFunction Ψ (‖gSeq n y‖₊ / c)) atTop
        (𝓝 (toYoungFunction Ψ (‖g y‖₊ / c))) := by
      simp only [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hΨ.continuous.tendsto _).comp (hy.norm.div_const (c : ℝ)))
    exact htend.liminf_eq
  exact hre.not_ge
    ((eLuxemburgNorm_le_coe_iff hΨ.isYoungFunction hg hc_pos).2 (hfatou.trans hlim_le))

end OrliczHolderAndBridge

end MeasureTheory

namespace TauCeti

section HirschmanThreeLines

private lemma re_complex_cos (w : ℂ) :
    (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  have h := Complex.cos_add_mul_I (w.re : ℂ) (w.im : ℂ)
  rw [Complex.re_add_im] at h
  rw [h, Complex.sub_re, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]

/-- **Hirschman's subexponential three-lines lemma** (`0 ≤ a < π`):
if `Φ` is continuous on `0 ≤ Re z ≤ 1`, holomorphic on `0 < Re z < 1`, satisfies
`‖Φ z‖ ≤ A * exp (C * exp (a * |Im z|))` with `0 ≤ a < π`, and satisfies constant boundary bounds
`B₀, B₁ ≥ 0` on `Re z = 0` and `Re z = 1`, then `‖Φ θ‖ ≤ B₀ ^ (1 - θ) * B₁ ^ θ`. -/
theorem norm_le_interp_of_subexp_constBoundary {Φ : ℂ → ℂ} {θ B₀ B₁ a : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (ha₀ : 0 ≤ a) (haπ : a < Real.pi)
    (hcont : ContinuousOn Φ (verticalClosedStrip 0 1))
    (hdiff : DifferentiableOn ℂ Φ (verticalStrip 0 1))
    (hgrow : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)))
    (hb₀ : ∀ t : ℝ, ‖Φ (Complex.I * t)‖ ≤ B₀) (hb₁ : ∀ t : ℝ, ‖Φ (1 + Complex.I * t)‖ ≤ B₁) :
    ‖Φ θ‖ ≤ B₀ ^ (1 - θ) * B₁ ^ θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | _; · simpa using hb₀ 0
  rcases eq_or_lt_of_le hθ.2 with rfl | _; · simpa using hb₁ 0
  obtain ⟨A, C, hA, hC, hAC⟩ := hgrow
  set r : ℝ := (a + Real.pi) / 2
  have har : a < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt ha₀ har
  have hcos_pos : 0 < Real.cos (r / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by dsimp [r]; linarith⟩
  let h : ℂ → ℂ := fun z ↦ Complex.cos ((r : ℂ) * (z - 1 / 2))
  have hh_diff : Differentiable ℂ h :=
    Complex.differentiable_cos.comp ((differentiable_id.sub_const _).const_mul _)
  have hh_exp_lo : ∀ z ∈ verticalClosedStrip 0 1,
      Real.cos (r / 2) / 2 * Real.exp (r * |z.im|) ≤ (h z).re := fun z hz ↦ by
    have hcos_le : Real.cos (r / 2) ≤ Real.cos (r * (z.re - 1 / 2)) := by
      have habs : |r * (z.re - 1 / 2)| ≤ r / 2 := by
        rw [abs_mul, abs_of_pos hr_pos]
        have hz_half : |z.re - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
        exact (mul_le_mul_of_nonneg_left hz_half hr_pos.le).trans_eq (by ring)
      rw [← Real.cos_abs (r * (z.re - 1 / 2))]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans (by dsimp [r]; linarith)⟩
        ⟨by positivity, by dsimp [r]; linarith⟩ habs
    have hcosh : Real.exp (r * |z.im|) / 2 ≤ Real.cosh (r * z.im) := by
      rw [Real.cosh_eq, div_le_div_iff_of_pos_right two_pos]
      rcases le_total 0 z.im with hym | hym
      · rw [abs_of_nonneg hym]; linarith [Real.exp_pos (-(r * z.im))]
      · rw [abs_of_nonpos hym, mul_neg]; linarith [Real.exp_pos (r * z.im)]
    have hre : (h z).re = Real.cos (r * (z.re - 1 / 2)) * Real.cosh (r * z.im) := by
      simp [h, re_complex_cos, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    rw [hre]; nlinarith [Real.exp_pos (r * |z.im|)]
  have hbound : ∀ ε : ℝ, 0 < ε → ‖Φ θ‖ * Real.exp (-ε * (h θ).re) ≤ B₀ ^ (1 - θ) * B₁ ^ θ := by
    intro ε hε
    let Ψ : ℂ → ℂ := fun z ↦ Φ z * Complex.exp (-(ε : ℂ) * h z)
    have hΨ_dc : DiffContOnCl ℂ Ψ (verticalStrip 0 1) :=
      ⟨hdiff.mul (Complex.differentiable_exp.comp (hh_diff.const_mul _)).differentiableOn, by
        rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]
        exact hcont.mul (Complex.continuous_exp.comp
          (continuous_const.mul hh_diff.continuous)).continuousOn⟩
    have hnorm_g : ∀ z : ℂ, ‖Complex.exp (-(ε : ℂ) * h z)‖ = Real.exp (-ε * (h z).re) :=
      fun z ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hΨ_bdd : BddAbove ((norm ∘ Ψ) '' verticalClosedStrip 0 1) := by
      set δ : ℝ := ε * Real.cos (r / 2) / 2; have hδ_pos : 0 < δ := by positivity
      set Y : ℝ := max 0 (Real.log ((C + 1) / δ) / (r - a))
      refine ⟨A * Real.exp (C * Real.exp (a * Y)), ?_⟩
      rintro _ ⟨z, hz, rfl⟩; simp only [Function.comp_apply, Ψ, norm_mul, hnorm_g]
      have hδ_le : δ * Real.exp (r * |z.im|) ≤ ε * (h z).re := by
        dsimp [δ]; nlinarith [hh_exp_lo z hz]
      have hle_top : C * Real.exp (a * |z.im|) - δ * Real.exp (r * |z.im|) ≤
          C * Real.exp (a * Y) := by
        rcases le_or_gt Y |z.im| with hY | hY
        · have hexp_ge : (C + 1) / δ ≤ Real.exp ((r - a) * |z.im|) := by
            rw [← Real.exp_log (div_pos (by linarith) hδ_pos)]
            refine Real.exp_le_exp.2 ?_
            have := le_trans (le_max_right 0 _) hY
            rwa [div_le_iff₀ (sub_pos.2 har), mul_comm] at this
          have h2 : Real.exp (a * |z.im|) * (C + 1) ≤ δ * Real.exp (r * |z.im|) := by
            rw [show r * |z.im| = a * |z.im| + (r - a) * |z.im| by ring, Real.exp_add]
            linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ_pos).1 hexp_ge)
              (Real.exp_pos (a * |z.im|)).le]
          nlinarith [Real.exp_pos (a * |z.im|), mul_nonneg hC (Real.exp_pos (a * Y)).le]
        · have h1 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hY.le ha₀)
          have h2 : 0 ≤ δ * Real.exp (r * |z.im|) := mul_nonneg hδ_pos.le (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left h1 hC]
      calc ‖Φ z‖ * Real.exp (-ε * (h z).re)
          ≤ A * Real.exp (C * Real.exp (a * |z.im|)) * Real.exp (-ε * (h z).re) :=
            mul_le_mul_of_nonneg_right (hAC z hz) (Real.exp_pos _).le
        _ = A * Real.exp (C * Real.exp (a * |z.im|) - ε * (h z).re) := by
            rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg, neg_mul]
        _ ≤ A * Real.exp (C * Real.exp (a * Y)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hA
    have hg_le1 : ∀ z ∈ verticalClosedStrip 0 1, ‖Complex.exp (-(ε : ℂ) * h z)‖ ≤ 1 :=
      fun z hz ↦ by
        rw [hnorm_g, Real.exp_le_one_iff]
        have hpos : 0 ≤ Real.cos (r / 2) / 2 * Real.exp (r * |z.im|) :=
          mul_nonneg (div_pos hcos_pos two_pos).le (Real.exp_pos _).le
        nlinarith [hh_exp_lo z hz]
    have hkey := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := Ψ)
      (z := (θ : ℂ)) zero_lt_one (by simp [verticalClosedStrip, hθ.1, hθ.2]) hΨ_dc hΨ_bdd
      (fun z hz ↦ by
        have hz_eq : z = Complex.I * (z.im : ℂ) := Complex.ext (by simpa using hz) (by simp)
        rw [norm_mul]; exact (mul_le_mul (by rw [hz_eq]; exact hb₀ z.im)
          (hg_le1 z ⟨hz.ge, hz.le.trans zero_le_one⟩) (norm_nonneg _) hB₀).trans_eq (mul_one _))
      (fun z hz ↦ by
        have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := Complex.ext (by simpa using hz) (by simp)
        rw [norm_mul]; exact (mul_le_mul (by rw [hz_eq]; exact hb₁ z.im)
          (hg_le1 z ⟨zero_le_one.trans hz.ge, hz.le⟩) (norm_nonneg _) hB₁).trans_eq (mul_one _))
    dsimp only [Ψ] at hkey
    rw [norm_mul, hnorm_g] at hkey
    simpa [Complex.ofReal_re] using hkey
  have htend : Tendsto (fun ε : ℝ ↦ ‖Φ θ‖ * Real.exp (-ε * (h θ).re)) (𝓝[>] 0)
      (𝓝 (‖Φ θ‖ * Real.exp (-0 * (h θ).re))) :=
    (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at htend
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hbound)

end HirschmanThreeLines

/-! ### 2. Simple-Function Orlicz–Stein Complex Interpolation -/

section SimpleFuncOrliczStein

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

private def fiberInd {γ : Type*} [MeasurableSpace γ] (f : SimpleFunc γ ℂ) (c : ℂ) :
    SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (f ⁻¹' {c})

private lemma fiberInd_apply {γ : Type*} [MeasurableSpace γ] (f : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    fiberInd f c x = if f x = c then 1 else 0 := by
  simp only [fiberInd, SimpleFunc.restrict_apply _ (f.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : f x = c <;> simp [h]

private lemma fiberInd_supp {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (f : SimpleFunc γ ℂ) {c : ℂ} (hc : c ≠ 0) (hf : ρ {x | f x ≠ 0} < ∞) :
    ρ {x | fiberInd f c x ≠ 0} < ∞ :=
  (measure_mono fun x hx ↦ by
    simp only [Set.mem_ofPred, fiberInd_apply] at hx ⊢
    split_ifs at hx with h; exacts [h.symm ▸ hc, (hx rfl).elim]).trans_lt hf

private lemma simpleFunc_supp_lt_top_of_memLp {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) (f : SimpleFunc γ ℂ) (hf : MemLp f r ρ) :
    ρ {x | f x ≠ 0} < ∞ :=
  (measure_mono fun x hx ↦ Set.mem_iUnion₂.2
    ⟨f x, Finset.mem_erase.2 ⟨hx, f.mem_range_self x⟩, rfl⟩).trans_lt
    (measure_biUnion_lt_top (Finset.finite_toSet _) fun _ hc ↦
      SimpleFunc.measure_preimage_lt_top_of_memLp hr0 hrtop f hf _ (Finset.ne_of_mem_erase hc))

private lemma simpleFunc_memLp_of_supp_lt_top {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (r : ℝ≥0∞) (f : SimpleFunc γ ℂ) (hf : ρ {x | f x ≠ 0} < ∞) : MemLp f r ρ :=
  SimpleFunc.memLp_of_finite_measure_preimage r fun _ hy ↦
    (measure_mono fun _ hx ↦ by subst hx; exact hy).trans_lt hf

private lemma simpleFunc_eLuxemburgNorm_lt_top {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (f : SimpleFunc γ ℂ) (hf : ρ {x | f x ≠ 0} < ∞) :
    eLuxemburgNorm (toYoungFunction Φ) f ρ < ∞ := by
  refine eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.isYoungFunction ?_
  rw [orliczModular_def]
  obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ x, ‖f x‖ ≤ M := by
    rcases (f.range.image norm).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun x ↦ by
        have := Finset.mem_image_of_mem norm (f.mem_range_self x); simp [hemp] at this⟩
    · exact ⟨max ((f.range.image norm).max' hne) 0, le_max_right _ _, fun x ↦
        (Finset.le_max' _ _ (Finset.mem_image_of_mem norm (f.mem_range_self x))).trans
          (le_max_left _ _)⟩
  calc ∫⁻ x, toYoungFunction Φ ‖f x‖₊ ∂ρ
      = ∫⁻ x in {x | f x ≠ 0}, toYoungFunction Φ ‖f x‖₊ ∂ρ := by
        rw [show {x | f x ≠ 0} = (⇑f ⁻¹' {0}ᶜ) from rfl,
          ← lintegral_indicator (f.measurableSet_preimage {0}ᶜ)]
        exact lintegral_congr fun x ↦ by
          by_cases hx : f x = 0 <;> simp [hx, toYoungFunction_apply, hΦ.map_zero]
    _ ≤ ∫⁻ _ in {x | f x ≠ 0}, ENNReal.ofReal (Φ M) ∂ρ :=
        setLIntegral_mono' (f.measurableSet_preimage {0}ᶜ) fun x _ ↦ by
          rw [toYoungFunction_apply, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hΦ.strictMonoOn_Ici.monotoneOn (norm_nonneg _) hM0 (hM x))
    _ = ENNReal.ofReal (Φ M) * ρ {x | f x ≠ 0} := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

private def orliczDeform (Φ₀ Φ₁ : ℝ → ℝ) (θ c : ℝ) (z v : ℂ) : ℂ :=
  if v = 0 then 0 else (c : ℂ) * (v / (‖v‖ : ℂ)) *
    ((nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)) : ℝ) : ℂ) ^ (1 - z) *
    ((nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)) : ℝ) : ℂ) ^ z

private lemma differentiable_orliczDeform {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) (v : ℂ) :
    Differentiable ℂ (fun z ↦ orliczDeform Φ₀ Φ₁ θ c z v) := by
  by_cases hv : v = 0; · simp only [orliczDeform, ite_eq_left hv]; exact differentiable_const 0
  have hu := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).pos_of_ne_zero
    (div_pos (norm_pos_iff.2 hv) hc).ne'
  simp only [orliczDeform, ite_eq_right hv]
  exact (((differentiable_const _ |>.sub differentiable_id).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.2 (hΦ₀.pos_nFunctionInv hu).ne'))).const_mul _).mul
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (hΦ₁.pos_nFunctionInv hu).ne')))

private lemma norm_orliczDeform_le {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) (v : ℂ) :
    ‖orliczDeform Φ₀ Φ₁ θ c z v‖ ≤ if v = 0 then 0 else
      c * max (nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
        (nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c))) := by
  by_cases hv : v = 0; · simp [orliczDeform, hv]
  have hvpos := norm_pos_iff.2 hv
  have hu := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).pos_of_ne_zero (div_pos hvpos hc).ne'
  have ha0 := hΦ₀.pos_nFunctionInv hu; have ha1 := hΦ₁.pos_nFunctionInv hu
  set m := max (nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
    (nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
  have hm_pos : 0 < m := lt_of_lt_of_le ha0 (le_max_left _ _)
  simp only [orliczDeform, ite_eq_right hv, norm_mul, norm_div, norm_real,
    Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (norm_nonneg v), div_self hvpos.ne',
    one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0, Complex.norm_cpow_eq_rpow_re_of_pos ha1,
    Complex.sub_re, Complex.one_re, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  calc _ ≤ m ^ (1 - z.re) * m ^ z.re := mul_le_mul
          (Real.rpow_le_rpow ha0.le (le_max_left _ _) (sub_nonneg.2 hz.2))
          (Real.rpow_le_rpow ha1.le (le_max_right _ _) hz.1)
          (Real.rpow_nonneg ha1.le _) (Real.rpow_nonneg hm_pos.le _)
    _ = m := by rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]

private lemma orliczDeform_theta {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) (f : SimpleFunc α ℂ) :
    f.map (orliczDeform Φ₀ Φ₁ θ c (θ : ℂ)) = f := by
  ext x; simp only [SimpleFunc.map_apply, orliczDeform]
  by_cases hx : f x = 0; · simp [hx]
  have hxpos := norm_pos_iff.2 hx
  have hu := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).pos_of_ne_zero (div_pos hxpos hc).ne'
  rw [ite_eq_right hx, show (1 - (θ : ℂ)) = ((1 - θ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (hΦ₀.nFunctionInv_nonneg _),
    ← Complex.ofReal_cpow (hΦ₁.nFunctionInv_nonneg _), mul_assoc (_ * (_ / _)),
    ← Complex.ofReal_mul, show (nFunctionInv Φ₀ _) ^ (1 - θ) * (nFunctionInv Φ₁ _) ^ θ =
        interpNFunctionInv Φ₀ Φ₁ θ (interpNFunction Φ₀ Φ₁ θ (‖f x‖ / c)) from
      (interpNFunctionInv_of_pos _ _ _ hu).symm,
    hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ, abs_of_nonneg (div_nonneg hxpos.le hc.le)]
  push_cast; field_simp [hc.ne', Complex.ofReal_ne_zero.2 hxpos.ne']

private lemma orliczDeform_eLuxemburgNorm_boundary {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {Φ₀ Φ₁ Φb : ℝ → ℝ} (hΦb : IsNFunction Φb) {θ : ℝ} (f : SimpleFunc γ ℂ) {c : ℝ≥0} (hc : 0 < c)
    (hint : ∫⁻ x, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖f x‖₊ / c) ∂ρ ≤ 1)
    {z : ℂ} (hnorm : ∀ x, f x ≠ 0 → ‖orliczDeform Φ₀ Φ₁ θ c z (f x)‖ =
      (c : ℝ) * nFunctionInv Φb (interpNFunction Φ₀ Φ₁ θ (‖f x‖ / (c : ℝ)))) :
    eLuxemburgNorm (toYoungFunction Φb) (f.map (orliczDeform Φ₀ Φ₁ θ c z)) ρ ≤ c := by
  rw [eLuxemburgNorm_le_coe_iff hΦb.isYoungFunction (f.map _).aestronglyMeasurable hc]
  refine (lintegral_mono fun x ↦ ?_).trans hint
  simp only [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, SimpleFunc.map_apply]
  by_cases hx : f x = 0; · simp [orliczDeform, hx, hΦb.map_zero, interpNFunction_zero]
  · rw [hnorm x hx, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hc.ne'),
      hΦb.apply_nFunctionInv (interpNFunction_nonneg _ _ _ _)]

private lemma orliczDeform_norm_boundary {γ : Type*} [MeasurableSpace γ] {Φa Φb : ℝ → ℝ}
    (hΦa : IsNFunction Φa) (hΦb : IsNFunction Φb) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (u : SimpleFunc γ ℂ) {r : ℝ≥0} (hr : 0 < r) {z : ℂ} :
    (z.re = 0 → ∀ x, u x ≠ 0 → ‖orliczDeform Φa Φb θ r z (u x)‖ =
      (r : ℝ) * nFunctionInv Φa (interpNFunction Φa Φb θ (‖u x‖ / (r : ℝ)))) ∧
    (z.re = 1 → ∀ x, u x ≠ 0 → ‖orliczDeform Φa Φb θ r z (u x)‖ =
      (r : ℝ) * nFunctionInv Φb (interpNFunction Φa Φb θ (‖u x‖ / (r : ℝ)))) := by
  constructor <;> intro hz x hx
  · have hvpos := norm_pos_iff.2 hx
    have hu := (hΦa.isNFunction_interpNFunction hΦb hθ).pos_of_ne_zero
      (div_pos hvpos (NNReal.coe_pos.2 hr)).ne'
    have ha := Complex.norm_cpow_eq_rpow_re_of_pos (hΦa.pos_nFunctionInv hu) (1 - z)
    have hb := Complex.norm_cpow_eq_rpow_re_of_pos (hΦb.pos_nFunctionInv hu) z
    rw [orliczDeform, ite_eq_right hx, norm_mul, norm_mul, norm_mul, norm_div, norm_real,
      norm_real, Real.norm_of_nonneg r.coe_nonneg, Real.norm_of_nonneg hvpos.le,
      div_self hvpos.ne', mul_one, ha, hb, Complex.sub_re, Complex.one_re, hz, sub_zero,
      Real.rpow_one, Real.rpow_zero, mul_one]
  · have hvpos := norm_pos_iff.2 hx
    have hu := (hΦa.isNFunction_interpNFunction hΦb hθ).pos_of_ne_zero
      (div_pos hvpos (NNReal.coe_pos.2 hr)).ne'
    have ha := Complex.norm_cpow_eq_rpow_re_of_pos (hΦa.pos_nFunctionInv hu) (1 - z)
    have hb := Complex.norm_cpow_eq_rpow_re_of_pos (hΦb.pos_nFunctionInv hu) z
    rw [orliczDeform, ite_eq_right hx, norm_mul, norm_mul, norm_mul, norm_div, norm_real,
      norm_real, Real.norm_of_nonneg r.coe_nonneg, Real.norm_of_nonneg hvpos.le,
      div_self hvpos.ne', mul_one, ha, hb, Complex.sub_re, Complex.one_re, hz, sub_self,
      Real.rpow_zero, Real.rpow_one, mul_one]

private lemma exists_subexp_growth_finset_sum {ι : Type*} (s : Finset ι) (a : ℝ) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖F i z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|))) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ z ∈ verticalClosedStrip 0 1,
      ‖∑ i ∈ s, F i z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, le_rfl, fun z _ ↦ by simp⟩
  | @insert j t hj ih =>
    obtain ⟨A₁, C₁, hA₁, hC₁, hb₁⟩ := hF j (Finset.mem_insert_self j t)
    obtain ⟨A₂, C₂, hA₂, hC₂, hb₂⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    refine ⟨A₁ + A₂, max C₁ C₂, add_nonneg hA₁ hA₂, le_max_of_le_left hC₁, fun z hz ↦ ?_⟩
    rw [Finset.sum_insert hj]
    calc ‖F j z + ∑ i ∈ t, F i z‖ ≤ ‖F j z‖ + ‖∑ i ∈ t, F i z‖ := norm_add_le _ _
      _ ≤ A₁ * Real.exp (C₁ * Real.exp (a * |z.im|)) +
            A₂ * Real.exp (C₂ * Real.exp (a * |z.im|)) := add_le_add (hb₁ z hz) (hb₂ z hz)
      _ ≤ (A₁ + A₂) * Real.exp (max C₁ C₂ * Real.exp (a * |z.im|)) := by
          rw [add_mul]; gcongr; exacts [le_max_left _ _, le_max_right _ _]

private lemma integral_map_eq_sum_fiberInd (L : SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ))
    (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ) (ψf ψg : ℂ → ℂ) (hψf0 : ψf 0 = 0) (hψg0 : ψg 0 = 0)
    (hint : ∀ v ∈ f.range, v ≠ 0 → ∀ w ∈ g.range, w ≠ 0 →
      Integrable (fun y ↦ L (fiberInd f v) y * fiberInd g w y) ν) :
    ∑ v ∈ f.range, ∑ w ∈ g.range, ψf v * ψg w * ∫ y, L (fiberInd f v) y * fiberInd g w y ∂ν =
      ∫ y, L (f.map ψf) y * g.map ψg y ∂ν := by
  have hTf : L (f.map ψf) = ∑ v ∈ f.range, ψf v • L (fiberInd f v) := by
    rw [show f.map ψf = ∑ c ∈ f.range, ψf c • fiberInd f c from by
      simp_rw [show ∀ c, ψf c • fiberInd f c = (SimpleFunc.const α (ψf c)).restrict (f ⁻¹' {c})
        from fun c ↦ by ext x; simp [fiberInd_apply, SimpleFunc.restrict_apply _
          (f.measurableSet_fiber c), Set.indicator]]
      exact f.map_eq_sum_restrict_const ψf, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ map_smul _ _ _
  have hterm : ∀ v ∈ f.range, ∀ w ∈ g.range,
      Integrable (fun y ↦ ψf v * ψg w * (L (fiberInd f v) y * fiberInd g w y)) ν := fun v _ w _ ↦
    by by_cases hv0 : v = 0; · simp [hv0, hψf0]
       by_cases hw0 : w = 0; · simp [hw0, hψg0]
       exact (hint v ‹_› hv0 w ‹_› hw0).const_mul _
  have hsum1 : ∑ v ∈ f.range, ∑ w ∈ g.range,
        ψf v * ψg w * ∫ y, L (fiberInd f v) y * fiberInd g w y ∂ν =
      ∑ v ∈ f.range, ∫ y, ∑ w ∈ g.range,
        ψf v * ψg w * (L (fiberInd f v) y * fiberInd g w y) ∂ν :=
    Finset.sum_congr rfl fun v hv ↦ by
      simp_rw [← integral_const_mul]; exact (integral_finsetSum _ fun w hw ↦ hterm v hv w hw).symm
  rw [hsum1, ← integral_finsetSum _ fun v hv ↦ integrable_finsetSum _ fun w hw ↦ hterm v hv w hw]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [hTf, Finset.sum_apply, SimpleFunc.map_apply_eq_sum_restrict_const g ψg y, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [fiberInd_apply, SimpleFunc.restrict_apply _ (g.measurableSet_fiber w)]
  by_cases hy : g y = w
  · simp [hy]; ring
  · simp [hy]

private lemma enorm_le_mul_of_forall_lt {X A B : ℝ≥0∞} (hA : A ≠ ∞) (hB : B ≠ ∞)
    (h : ∀ c d : ℝ≥0, A < c → B < d → X ≤ (c : ℝ≥0∞) * d) : X ≤ A * B := by
  by_contra hlt; push Not at hlt
  lift A to ℝ≥0 using hA with a; lift B to ℝ≥0 using hB with b
  obtain ⟨z, hz_ab, hzX⟩ := exists_between hlt; lift z to ℝ≥0 using ne_top_of_lt hzX with z₀
  have hab : a * b < z₀ := ENNReal.coe_lt_coe.1 hz_ab
  set δ : ℝ≥0 := min 1 ((z₀ - a * b) / (2 * (a + b + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (tsub_pos_of_lt hab) (by positivity))
  have hδ_le : (a + b + 1) * δ ≤ (z₀ - a * b) / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le).trans_eq
      (by field_simp [(by positivity : a + b + 1 ≠ 0)])
  have hprod : (a + δ) * (b + δ) < z₀ := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hhalf := hδ_le.trans_lt (NNReal.half_lt_self (tsub_pos_of_lt hab).ne')
    calc (a + δ) * (b + δ) = a * b + (a + b + δ) * δ := by ring
      _ ≤ a * b + (a + b + 1) * δ := by gcongr
      _ < a * b + (z₀ - a * b) := add_lt_add_right hhalf _
      _ = z₀ := add_tsub_cancel_of_le hab.le
  exact hzX.not_ge ((h (a + δ) (b + δ) (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ hδ_pos))
    (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ hδ_pos))).trans (ENNReal.coe_le_coe.2 hprod.le))

private lemma orliczDeform_boundary_pairing_le
    {Φb Ψb : ℝ → ℝ} (hΦb : IsNFunction Φb) (hΨb : IsNFunction Ψb)
    (T : SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ) (hf : μ {x | f x ≠ 0} < ∞)
    (hg_supp : ν {y | g y ≠ 0} < ∞) (ψf ψg : ℂ → ℂ) (hψf0 : ψf 0 = 0) (hψg0 : ψg 0 = 0)
    (c d : ℝ≥0) (hc : eLuxemburgNorm (toYoungFunction Φb) (f.map ψf) μ ≤ c)
    (hd : eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψb)) (g.map ψg) ν ≤ d)
    (hbd : ∀ u : SimpleFunc α ℂ, μ {x | u x ≠ 0} < ∞ → AEStronglyMeasurable (T u) ν ∧
      eLuxemburgNorm (toYoungFunction Ψb) (T u) ν ≤
        ENNReal.ofReal M * eLuxemburgNorm (toYoungFunction Φb) u μ) :
    ‖∑ v ∈ f.range, ∑ w ∈ g.range, ψf v * ψg w * ∫ y, T (fiberInd f v) y * fiberInd g w y ∂ν‖ ≤
      2 * M * (c : ℝ) * (d : ℝ) := by
  have hint : ∀ v ∈ f.range, v ≠ 0 → ∀ w ∈ g.range, w ≠ 0 →
      Integrable (fun y ↦ T (fiberInd f v) y * fiberInd g w y) ν := fun v _ hv w _ hw ↦
    have hTv := hbd (fiberInd f v) (fiberInd_supp f hv hf)
    hΨb.integrable_mul_of_eLuxemburgNorm_lt_top hTv.1 (fiberInd g w).aestronglyMeasurable
      (hTv.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (simpleFunc_eLuxemburgNorm_lt_top hΦb _ (fiberInd_supp f hv hf))))
      (simpleFunc_eLuxemburgNorm_lt_top hΨb.nComplement _ (fiberInd_supp g hw hg_supp))
  rw [integral_map_eq_sum_fiberInd T f g ψf ψg hψf0 hψg0 hint]
  have hsupp_map : μ {x | (f.map ψf) x ≠ 0} < ∞ := (measure_mono fun x hx ↦ by
    simp only [Set.mem_ofPred, SimpleFunc.map_apply] at hx ⊢
    exact fun hx0 ↦ hx (by simp [hx0, hψf0])).trans_lt hf
  have hTf_bd := hbd (f.map ψf) hsupp_map
  have hle : 2 * eLuxemburgNorm (toYoungFunction Ψb) (T (f.map ψf)) ν *
      eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψb)) (g.map ψg) ν ≤
      2 * (ENNReal.ofReal M * c) * d := by gcongr; exact hTf_bd.2.trans (by gcongr)
  have he : ‖∫ y, T (f.map ψf) y * g.map ψg y ∂ν‖ₑ ≤ ENNReal.ofReal (2 * M * (c : ℝ) * d) :=
    ((hΨb.enorm_integral_mul_le_two_mul_eLuxemburgNorm hTf_bd.1
      (g.map ψg).aestronglyMeasurable).trans hle).trans_eq (by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]; ring)
  rw [← ofReal_norm] at he; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he

private lemma continuousOn_finset_sum_complex {ι : Type*} (s : Finset ι) {S : Set ℂ}
    (F : ι → ℂ → ℂ) (hF : ∀ i ∈ s, ContinuousOn (F i) S) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, F i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : ℂ)) S)
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hF j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma eLuxemburgNorm_interpNFunction_zero_eq {γ E : Type*} [MeasurableSpace γ]
    [SeminormedAddCommGroup E] {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (f : γ → E) (ρ : Measure γ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ 0)) f ρ =
      eLuxemburgNorm (toYoungFunction Φ₀) f ρ := by
  congr 1; ext t; simp [toYoungFunction_apply, hΦ₀.interpNFunction_zero_theta hΦ₁]

private lemma eLuxemburgNorm_interpNFunction_one_eq {γ E : Type*} [MeasurableSpace γ]
    [SeminormedAddCommGroup E] {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (f : γ → E) (ρ : Measure γ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ 1)) f ρ =
      eLuxemburgNorm (toYoungFunction Φ₁) f ρ := by
  congr 1; ext t; simp [toYoungFunction_apply, hΦ₀.interpNFunction_one_theta hΦ₁]

/-- **Voigt's bilinear Orlicz–Stein pairing bound** for simple functions `f, g` with
`0 ≤ a < π` subexponential strip growth and constant boundary Orlicz bounds `M₀, M₁`. -/
theorem orliczStein_enorm_integral_mul_le
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ))
    {a M₀ M₁ : ℝ} (ha₀ : 0 ≤ a) (haπ : a < Real.pi) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      ContinuousOn (fun z ↦ ∫ y, T z u y * v y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z u y * v y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ y, T z u y * v y ∂ν‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)))
    (h₀ : ∀ (t : ℝ) (u : SimpleFunc α ℂ), μ {x | u x ≠ 0} < ∞ →
      AEStronglyMeasurable (T (Complex.I * t) u) ν ∧
        eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) u) ν ≤
          ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) u μ)
    (h₁ : ∀ (t : ℝ) (u : SimpleFunc α ℂ), μ {x | u x ≠ 0} < ∞ →
      AEStronglyMeasurable (T (1 + Complex.I * t) u) ν ∧
        eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) u) ν ≤
          ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) u μ)
    (hintθ : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ),
      μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν → Integrable (fun y ↦ T θ u y * v y) ν)
    {f : SimpleFunc α ℂ} {g : SimpleFunc β ℂ} (hf : μ {x | f x ≠ 0} < ∞) (hg : MemLp g 2 ν) :
    ‖∫ y, T θ f y * g y ∂ν‖ₑ ≤ 2 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
      eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ *
      eLuxemburgNorm (toYoungFunction (interpNFunction
        (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ)) g ν := by
  have hΦθ := hΦ₀.isNFunction_interpNFunction hΦ₁ hθ
  have hΨc := hΨ₀.nComplement.isNFunction_interpNFunction hΨ₁.nComplement hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have h0 := h₀ 0 f hf; simp only [Complex.ofReal_zero, mul_zero] at h0
    refine (hΨ₀.enorm_integral_mul_le_two_mul_eLuxemburgNorm h0.1 g.aestronglyMeasurable).trans ?_
    rw [eLuxemburgNorm_interpNFunction_zero_eq hΦ₀ hΦ₁,
      eLuxemburgNorm_interpNFunction_zero_eq hΨ₀.nComplement hΨ₁.nComplement]
    simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact (by gcongr; exact h0.2 : _ ≤ 2 * (ENNReal.ofReal M₀ * _) * _).trans_eq (by ring)
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · have h1 := h₁ 0 f hf; simp only [Complex.ofReal_zero, mul_zero, add_zero] at h1
    refine (hΨ₁.enorm_integral_mul_le_two_mul_eLuxemburgNorm h1.1 g.aestronglyMeasurable).trans ?_
    rw [eLuxemburgNorm_interpNFunction_one_eq hΦ₀ hΦ₁,
      eLuxemburgNorm_interpNFunction_one_eq hΨ₀.nComplement hΨ₁.nComplement]
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    exact (by gcongr; exact h1.2 : _ ≤ 2 * (ENNReal.ofReal M₁ * _) * _).trans_eq (by ring)
  have hg_supp : ν {y | g y ≠ 0} < ∞ :=
    simpleFunc_supp_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top g hg
  have hb_const : ∀ {Φb Ψb : ℝ → ℝ} (hΦb : IsNFunction Φb) (hΨb : IsNFunction Ψb) {M : ℝ}
      {z : ℂ} (hb : AEStronglyMeasurable (T z f) ν ∧
        eLuxemburgNorm (toYoungFunction Ψb) (T z f) ν ≤
          ENNReal.ofReal M * eLuxemburgNorm (toYoungFunction Φb) f μ),
      ‖∫ y, T z f y * g y ∂ν‖ ≤ (2 * ENNReal.ofReal M * eLuxemburgNorm (toYoungFunction Φb) f μ *
        eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψb)) g ν).toReal :=
    fun {Φb Ψb} hΦb hΨb {M} {z} hb ↦ by
      have he1 := hΨb.enorm_integral_mul_le_two_mul_eLuxemburgNorm hb.1 g.aestronglyMeasurable
      have he2 : 2 * eLuxemburgNorm (toYoungFunction Ψb) (T z f) ν *
          eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψb)) g ν ≤
          2 * ENNReal.ofReal M * eLuxemburgNorm (toYoungFunction Φb) f μ *
            eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψb)) g ν := by
        rw [mul_assoc (2 : ℝ≥0∞) (ENNReal.ofReal M)]; gcongr; exact hb.2
      have hne : 2 * ENNReal.ofReal M * eLuxemburgNorm (toYoungFunction Φb) f μ *
          eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψb)) g ν ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2))
          ENNReal.ofReal_ne_top) (simpleFunc_eLuxemburgNorm_lt_top hΦb f hf).ne)
          (simpleFunc_eLuxemburgNorm_lt_top hΨb.nComplement g hg_supp).ne
      have he := he1.trans he2; rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hne] at he
      exact he
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ) 0 with
      hf0 | hf0
  · have hae0 := (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦθ.isYoungFunction
      f.aestronglyMeasurable).1 hf0
    have hbd0 : ∀ {Φb Ψb : ℝ → ℝ} (hΦb : IsNFunction Φb) (hΨb : IsNFunction Ψb) {M : ℝ} {z : ℂ},
        (AEStronglyMeasurable (T z f) ν ∧ eLuxemburgNorm (toYoungFunction Ψb) (T z f) ν ≤
          ENNReal.ofReal M * eLuxemburgNorm (toYoungFunction Φb) f μ) →
        ‖∫ y, T z f y * g y ∂ν‖ ≤ 0 := by
      intro Φb Ψb hΦb hΨb M z hb
      have h := hb_const hΦb hΨb hb
      rw [(eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦb.isYoungFunction
        f.aestronglyMeasurable).2 hae0, mul_zero, zero_mul, ENNReal.toReal_zero] at h
      exact h
    have hzero := norm_le_interp_of_subexp_constBoundary (Ioo_subset_Icc_self ⟨hθ0, hθ1⟩)
      le_rfl le_rfl ha₀ haπ (hcont f g hf hg) (hdiff f g hf hg) (hgrow f g hf hg)
      (fun t ↦ hbd0 hΦ₀ hΨ₀ (h₀ t f hf)) (fun t ↦ hbd0 hΦ₁ hΨ₁ (h₁ t f hf))
    rw [Real.zero_rpow (sub_pos.2 hθ1).ne', zero_mul] at hzero
    rw [norm_le_zero_iff.1 hzero, eNorm_zero]; exact zero_le
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction (interpNFunction
      (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ)) g ν) 0 with
      hg0 | hg0
  · have hae0 := (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΨc.isYoungFunction
      g.aestronglyMeasurable).1 hg0
    rw [integral_eq_zero_of_ae (hae0.mono fun _ hy ↦ by simp [hy]), eNorm_zero]; exact zero_le
  rcases eq_or_ne (M₀ * M₁) 0 with hM | hM
  · have hzero : ‖∫ y, T θ f y * g y ∂ν‖ ≤ 0 := by
      rcases mul_eq_zero.1 hM with rfl | rfl
      · simpa [Real.zero_rpow (sub_pos.2 hθ1).ne'] using norm_le_interp_of_subexp_constBoundary
          (Ioo_subset_Icc_self ⟨hθ0, hθ1⟩) le_rfl ENNReal.toReal_nonneg ha₀ haπ
          (hcont f g hf hg) (hdiff f g hf hg) (hgrow f g hf hg)
          (fun t ↦ by simpa using hb_const hΦ₀ hΨ₀ (h₀ t f hf))
          (fun t ↦ hb_const hΦ₁ hΨ₁ (h₁ t f hf))
      · simpa [Real.zero_rpow hθ0.ne'] using norm_le_interp_of_subexp_constBoundary
          (Ioo_subset_Icc_self ⟨hθ0, hθ1⟩) ENNReal.toReal_nonneg le_rfl ha₀ haπ
          (hcont f g hf hg) (hdiff f g hf hg) (hgrow f g hf hg)
          (fun t ↦ hb_const hΦ₀ hΨ₀ (h₀ t f hf))
          (fun t ↦ by simpa using hb_const hΦ₁ hΨ₁ (h₁ t f hf))
    rw [norm_le_zero_iff.1 hzero, eNorm_zero]; exact zero_le
  have hM₀_pos : 0 < M₀ := lt_of_le_of_ne hM₀ (Ne.symm (left_ne_zero_of_mul hM))
  have hM₁_pos : 0 < M₁ := lt_of_le_of_ne hM₁ (Ne.symm (right_ne_zero_of_mul hM))
  set K : ℝ≥0∞ := 2 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ)
  have hK_pos : K ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hK_ne : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) ENNReal.ofReal_ne_top
  suffices hdiv : ‖∫ y, T θ f y * g y ∂ν‖ₑ / K ≤
      eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ *
        eLuxemburgNorm (toYoungFunction (interpNFunction
          (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ)) g ν from
    ((ENNReal.div_le_iff' hK_pos hK_ne).1 hdiv).trans_eq (by dsimp [K]; ring)
  refine enorm_le_mul_of_forall_lt (simpleFunc_eLuxemburgNorm_lt_top hΦθ f hf).ne
    (simpleFunc_eLuxemburgNorm_lt_top hΨc g hg_supp).ne fun c d hfc hgd ↦ ?_
  rw [ENNReal.div_le_iff' hK_pos hK_ne]
  have hc_pos : 0 < c := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hfc)
  have hd_pos : 0 < d := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hgd)
  have hint_f : ∫⁻ x, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖f x‖₊ / c) ∂μ ≤ 1 :=
    (eLuxemburgNorm_le_coe_iff hΦθ.isYoungFunction f.aestronglyMeasurable hc_pos).1 hfc.le
  have hint_g : ∫⁻ y, toYoungFunction (interpNFunction
      (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ) (‖g y‖₊ / d) ∂ν ≤ 1 :=
    (eLuxemburgNorm_le_coe_iff hΨc.isYoungFunction g.aestronglyMeasurable hd_pos).1 hgd.le
  let ψf : ℂ → ℂ → ℂ := orliczDeform Φ₀ Φ₁ θ c
  let ψg : ℂ → ℂ → ℂ := orliczDeform (MeasureTheory.nComplement Ψ₀)
    (MeasureTheory.nComplement Ψ₁) θ d
  let Φ : ℂ → ℂ := fun z ↦ ∑ v ∈ f.range, ∑ w ∈ g.range,
    ψf z v * ψg z w * ∫ y, T z (fiberInd f v) y * fiberInd g w y ∂ν
  have hΦ_cont : ContinuousOn Φ (verticalClosedStrip 0 1) :=
    continuousOn_finset_sum_complex _ _ fun v _ ↦ continuousOn_finset_sum_complex _ _ fun w _ ↦ by
      by_cases hv : v = 0
      · simp only [ψf, orliczDeform, ite_eq_left hv, zero_mul]; exact continuousOn_const
      by_cases hw : w = 0
      · simp only [ψg, orliczDeform, ite_eq_left hw, mul_zero, zero_mul]; exact continuousOn_const
      exact ((differentiable_orliczDeform hΦ₀ hΦ₁ hθ hc_pos v).continuous.continuousOn.mul
        (differentiable_orliczDeform hΨ₀.nComplement hΨ₁.nComplement hθ hd_pos
          w).continuous.continuousOn).mul
        (hcont _ _ (fiberInd_supp f hv hf)
          (simpleFunc_memLp_of_supp_lt_top 2 _ (fiberInd_supp g hw hg_supp)))
  have hΦ_diff : DifferentiableOn ℂ Φ (verticalStrip 0 1) :=
    DifferentiableOn.fun_sum fun v _ ↦ DifferentiableOn.fun_sum fun w _ ↦ by
      by_cases hv : v = 0
      · simp only [ψf, orliczDeform, ite_eq_left hv, zero_mul]; exact differentiableOn_const _
      by_cases hw : w = 0
      · simp only [ψg, orliczDeform, ite_eq_left hw, mul_zero, zero_mul]
        exact differentiableOn_const _
      exact ((differentiable_orliczDeform hΦ₀ hΦ₁ hθ hc_pos v).differentiableOn.mul
        (differentiable_orliczDeform hΨ₀.nComplement hΨ₁.nComplement hθ hd_pos
          w).differentiableOn).mul
        (hdiff _ _ (fiberInd_supp f hv hf)
          (simpleFunc_memLp_of_supp_lt_top 2 _ (fiberInd_supp g hw hg_supp)))
  have hΦ_grow : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)) := by
    refine exists_subexp_growth_finset_sum f.range a _ fun v _ ↦
      exists_subexp_growth_finset_sum g.range a _ fun w _ ↦ ?_
    by_cases hv : v = 0; · exact ⟨0, 0, le_rfl, le_rfl, fun z _ ↦ by simp [ψf, orliczDeform, hv]⟩
    by_cases hw : w = 0; · exact ⟨0, 0, le_rfl, le_rfl, fun z _ ↦ by simp [ψg, orliczDeform, hw]⟩
    obtain ⟨A₀, C₀, hA₀, hC₀, hAC₀⟩ := hgrow _ _ (fiberInd_supp f hv hf)
      (simpleFunc_memLp_of_supp_lt_top 2 _ (fiberInd_supp g hw hg_supp))
    set Kf := (c : ℝ) * max (nFunctionInv Φ₀ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
      (nFunctionInv Φ₁ (interpNFunction Φ₀ Φ₁ θ (‖v‖ / c)))
    set Kg := (d : ℝ) * max (nFunctionInv (MeasureTheory.nComplement Ψ₀) (interpNFunction
      (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ (‖w‖ / d)))
      (nFunctionInv (MeasureTheory.nComplement Ψ₁) (interpNFunction
        (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ (‖w‖ / d)))
    have hKf : 0 ≤ Kf := mul_nonneg c.coe_nonneg (le_max_of_le_left (hΦ₀.nFunctionInv_nonneg _))
    have hKg : 0 ≤ Kg := mul_nonneg d.coe_nonneg
      (le_max_of_le_left (hΨ₀.nComplement.nFunctionInv_nonneg _))
    refine ⟨Kf * Kg * A₀, C₀, by positivity, hC₀, fun z hz ↦ ?_⟩
    rw [norm_mul, norm_mul]
    have hbd := mul_le_mul (mul_le_mul ((norm_orliczDeform_le hΦ₀ hΦ₁ hθ (NNReal.coe_pos.2 hc_pos)
      hz v).trans_eq (ite_eq_right hv)) ((norm_orliczDeform_le hΨ₀.nComplement hΨ₁.nComplement hθ
      (NNReal.coe_pos.2 hd_pos) hz w).trans_eq (ite_eq_right hw)) (norm_nonneg _) hKf)
      (hAC₀ z hz) (norm_nonneg _) (mul_nonneg hKf hKg)
    exact hbd.trans_eq (mul_assoc (Kf * Kg) A₀ _).symm
  have hΦθ_val : Φ (θ : ℂ) = ∫ y, T θ f y * g y ∂ν := by
    dsimp only [Φ]
    rw [integral_map_eq_sum_fiberInd (T θ) f g (ψf θ) (ψg θ) (by simp [ψf, orliczDeform])
        (by simp [ψg, orliczDeform]) fun v _ hv w _ hw ↦ hintθ _ _ (fiberInd_supp f hv hf)
          (simpleFunc_memLp_of_supp_lt_top 2 _ (fiberInd_supp g hw hg_supp))]
    dsimp only [ψf, ψg]
    rw [orliczDeform_theta hΦ₀ hΦ₁ hθ (NNReal.coe_pos.2 hc_pos) f,
      orliczDeform_theta hΨ₀.nComplement hΨ₁.nComplement hθ (NNReal.coe_pos.2 hd_pos) g]
  have hb0_f : ∀ t : ℝ,
      eLuxemburgNorm (toYoungFunction Φ₀) (f.map (ψf (Complex.I * t))) μ ≤ c := fun t ↦
    orliczDeform_eLuxemburgNorm_boundary hΦ₀ f hc_pos hint_f
      ((orliczDeform_norm_boundary hΦ₀ hΦ₁ hθ f hc_pos (z := Complex.I * t)).1
        (by rw [Complex.mul_re]; simp))
  have hb0_g : ∀ t : ℝ, eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ₀))
      (g.map (ψg (Complex.I * t))) ν ≤ d := fun t ↦
    orliczDeform_eLuxemburgNorm_boundary hΨ₀.nComplement g hd_pos hint_g
      ((orliczDeform_norm_boundary hΨ₀.nComplement hΨ₁.nComplement hθ g hd_pos
        (z := Complex.I * t)).1 (by rw [Complex.mul_re]; simp))
  have hb1_f : ∀ t : ℝ,
      eLuxemburgNorm (toYoungFunction Φ₁) (f.map (ψf (1 + Complex.I * t))) μ ≤ c := fun t ↦
    orliczDeform_eLuxemburgNorm_boundary hΦ₁ f hc_pos hint_f
      ((orliczDeform_norm_boundary hΦ₀ hΦ₁ hθ f hc_pos (z := 1 + Complex.I * t)).2
        (by rw [Complex.add_re, Complex.mul_re]; simp))
  have hb1_g : ∀ t : ℝ, eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ₁))
      (g.map (ψg (1 + Complex.I * t))) ν ≤ d := fun t ↦
    orliczDeform_eLuxemburgNorm_boundary hΨ₁.nComplement g hd_pos hint_g
      ((orliczDeform_norm_boundary hΨ₀.nComplement hΨ₁.nComplement hθ g hd_pos
        (z := 1 + Complex.I * t)).2 (by rw [Complex.add_re, Complex.mul_re]; simp))
  have key := norm_le_interp_of_subexp_constBoundary (Ioo_subset_Icc_self ⟨hθ0, hθ1⟩)
    (by positivity) (by positivity) ha₀ haπ hΦ_cont hΦ_diff hΦ_grow
    (fun t ↦ orliczDeform_boundary_pairing_le hΦ₀ hΨ₀ (T (Complex.I * t)) hM₀ f g hf hg_supp
      (ψf (Complex.I * t)) (ψg (Complex.I * t)) (by simp [ψf, orliczDeform])
      (by simp [ψg, orliczDeform]) c d (hb0_f t) (hb0_g t) (h₀ t))
    (fun t ↦ orliczDeform_boundary_pairing_le hΦ₁ hΨ₁ (T (1 + Complex.I * t)) hM₁ f g hf hg_supp
      (ψf (1 + Complex.I * t)) (ψg (1 + Complex.I * t)) (by simp [ψf, orliczDeform])
      (by simp [ψg, orliczDeform]) c d (hb1_f t) (hb1_g t) (h₁ t))
  rw [hΦθ_val] at key
  have hrpow_id : ∀ {x : ℝ}, 0 < x → x ^ (1 - θ) * x ^ θ = x := fun hx ↦ by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hrhs_eq : (2 * M₀ * (c : ℝ) * (d : ℝ)) ^ (1 - θ) * (2 * M₁ * (c : ℝ) * (d : ℝ)) ^ θ =
      2 * (M₀ ^ (1 - θ) * M₁ ^ θ) * (c : ℝ) * (d : ℝ) := by
    rw [Real.mul_rpow (by positivity) d.coe_nonneg, Real.mul_rpow (by positivity) c.coe_nonneg,
      Real.mul_rpow zero_le_two hM₀, Real.mul_rpow (by positivity) d.coe_nonneg,
      Real.mul_rpow (by positivity) c.coe_nonneg, Real.mul_rpow zero_le_two hM₁]
    calc _ = ((2 : ℝ) ^ (1 - θ) * (2 : ℝ) ^ θ) * (M₀ ^ (1 - θ) * M₁ ^ θ) *
          ((c : ℝ) ^ (1 - θ) * (c : ℝ) ^ θ) * ((d : ℝ) ^ (1 - θ) * (d : ℝ) ^ θ) := by ring
      _ = _ := by rw [hrpow_id two_pos, hrpow_id (NNReal.coe_pos.2 hc_pos),
          hrpow_id (NNReal.coe_pos.2 hd_pos)]
  rw [hrhs_eq] at key
  calc ‖∫ y, T θ f y * g y ∂ν‖ₑ = ENNReal.ofReal ‖∫ y, T θ f y * g y ∂ν‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (2 * (M₀ ^ (1 - θ) * M₁ ^ θ) * (c : ℝ) * (d : ℝ)) :=
        ENNReal.ofReal_le_ofReal key
    _ = K * ((c : ℝ≥0∞) * d) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]; ring

/-- **Voigt's Orlicz–Stein complex interpolation theorem** for linear analytic families on
simple functions (`0 ≤ a < π`, σ-finite target `(β, ν)`). -/
theorem orliczStein_eLuxemburgNorm_le [SigmaFinite ν]
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ))
    {a M₀ M₁ : ℝ} (ha₀ : 0 ≤ a) (haπ : a < Real.pi) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      ContinuousOn (fun z ↦ ∫ y, T z u y * v y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z u y * v y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ y, T z u y * v y ∂ν‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)))
    (h₀ : ∀ (t : ℝ) (u : SimpleFunc α ℂ), μ {x | u x ≠ 0} < ∞ →
      AEStronglyMeasurable (T (Complex.I * t) u) ν ∧
        eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) u) ν ≤
          ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) u μ)
    (h₁ : ∀ (t : ℝ) (u : SimpleFunc α ℂ), μ {x | u x ≠ 0} < ∞ →
      AEStronglyMeasurable (T (1 + Complex.I * t) u) ν ∧
        eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) u) ν ≤
          ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) u μ)
    (hintθ : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ),
      μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν → Integrable (fun y ↦ T θ u y * v y) ν)
    {f : SimpleFunc α ℂ} (hf : μ {x | f x ≠ 0} < ∞) (hfT : AEStronglyMeasurable (T θ f) ν) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ f) ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ := by
  refine (hΨ₀.isNFunction_interpNFunction hΨ₁ hθ).eLuxemburgNorm_le_of_forall_enorm_integral_mul_le
    hfT fun g hg ↦ ?_
  have h1 := orliczStein_enorm_integral_mul_le hΦ₀ hΦ₁ hΨ₀ hΨ₁ hθ T ha₀ haπ hM₀ hM₁
    hcont hdiff hgrow h₀ h₁ hintθ hf hg
  have h2 : 2 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
      eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ *
      eLuxemburgNorm (toYoungFunction (interpNFunction
        (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ)) g ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ *
        eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement
          (interpNFunction Ψ₀ Ψ₁ θ))) g ν := by
    have hcomp := hΨ₀.eLuxemburgNorm_interpNFunction_nComplement_le hΨ₁ hθ g ν
    calc _ ≤ 2 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ *
          (2 * eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement
            (interpNFunction Ψ₀ Ψ₁ θ))) g ν) := by gcongr
      _ = _ := by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ring
  exact h1.trans h2

/-- **Constant-strip-bound (`a = 0`) specialization** of `orliczStein_eLuxemburgNorm_le`. -/
theorem orliczStein_eLuxemburgNorm_le_of_constBoundary [SigmaFinite ν]
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ)) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      ContinuousOn (fun z ↦ ∫ y, T z u y * v y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z u y * v y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ), μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ verticalClosedStrip 0 1, ‖∫ y, T z u y * v y ∂ν‖ ≤ C)
    (h₀ : ∀ (t : ℝ) (u : SimpleFunc α ℂ), μ {x | u x ≠ 0} < ∞ →
      AEStronglyMeasurable (T (Complex.I * t) u) ν ∧
        eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) u) ν ≤
          ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) u μ)
    (h₁ : ∀ (t : ℝ) (u : SimpleFunc α ℂ), μ {x | u x ≠ 0} < ∞ →
      AEStronglyMeasurable (T (1 + Complex.I * t) u) ν ∧
        eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) u) ν ≤
          ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) u μ)
    (hintθ : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ),
      μ {x | u x ≠ 0} < ∞ → MemLp v 2 ν → Integrable (fun y ↦ T θ u y * v y) ν)
    {f : SimpleFunc α ℂ} (hf : μ {x | f x ≠ 0} < ∞) (hfT : AEStronglyMeasurable (T θ f) ν) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ f) ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ :=
  orliczStein_eLuxemburgNorm_le hΦ₀ hΦ₁ hΨ₀ hΨ₁ hθ T le_rfl Real.pi_pos hM₀ hM₁ hcont hdiff
    (fun u v hu hv ↦ by
      obtain ⟨C, hC, hbd⟩ := hgrow u v hu hv
      exact ⟨C, 0, hC, le_rfl, fun z hz ↦ by simpa using hbd z hz⟩)
    h₀ h₁ hintθ hf hfT

end SimpleFuncOrliczStein

/-! ### 3. Bounded `L²`-CLM Orlicz–Stein Interpolation and Sharp `Lᵖ` Bridge -/

section CLMOrliczStein

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

private lemma simpleFunc_conj_memLp {r : ℝ≥0∞} {g : SimpleFunc β ℂ} (hg : MemLp g r ν) :
    MemLp (g.map (starRingEnd ℂ)) r ν :=
  hg.of_le_mul (g.map _).aestronglyMeasurable (c := 1) <|
    ae_of_all _ fun y ↦ by simp [SimpleFunc.map_apply]

private lemma integral_mul_eq_L2_inner (u : Lp ℂ 2 ν) {g : SimpleFunc β ℂ} (hg : MemLp g 2 ν) :
    ∫ y, u y * g y ∂ν = ⟪(simpleFunc_conj_memLp hg).toLp (g.map (starRingEnd ℂ)), u⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(simpleFunc_conj_memLp hg).coeFn_toLp] with y hy
  rw [hy, SimpleFunc.map_apply, RCLike.inner_apply]; simp

private def lpTwoSimpleSubmodule (μ : Measure α) : Submodule ℂ (SimpleFunc α ℂ) where
  carrier := {f | MemLp f 2 μ}
  zero_mem' := by simp
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

private def lpTwoToL2 (μ : Measure α) : lpTwoSimpleSubmodule μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := u.2.toLp u.1
  map_add' u v := Lp.ext (by
    filter_upwards [(u + v).2.coeFn_toLp, u.2.coeFn_toLp, v.2.coeFn_toLp,
      Lp.coeFn_add (u.2.toLp u.1) (v.2.toLp v.1)] with x h1 h2 h3 h4
    simp only [h1, h4, Pi.add_apply, h2, h3]; rfl)
  map_smul' c u := Lp.ext (by
    filter_upwards [(c • u).2.coeFn_toLp, u.2.coeFn_toLp,
      Lp.coeFn_smul c (u.2.toLp u.1)] with x h1 h2 h3
    simp only [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2]; rfl)

private noncomputable def lpTwoProj (μ : Measure α) :
    SimpleFunc α ℂ →ₗ[ℂ] lpTwoSimpleSubmodule μ :=
  Submodule.projectionOnto (lpTwoSimpleSubmodule μ) _
    (Classical.choose_spec (Submodule.exists_isCompl (lpTwoSimpleSubmodule μ)))

private def clmToFun (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) : SimpleFunc α ℂ →ₗ[ℂ] (β → ℂ) :=
  ((Module.Basis.ofVectorSpace ℂ (lpTwoSimpleSubmodule μ)).constr ℂ fun b ↦
    (S (lpTwoToL2 μ (Module.Basis.ofVectorSpace ℂ (lpTwoSimpleSubmodule μ) b)) : β → ℂ)).comp
    (lpTwoProj μ)

private lemma clmToFun_apply_ae (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    {s : SimpleFunc α ℂ} (hs : MemLp s 2 μ) :
    clmToFun S s =ᵐ[ν] (S (hs.toLp s) : β → ℂ) := by
  classical
  let B := Module.Basis.ofVectorSpace ℂ (lpTwoSimpleSubmodule μ)
  let L₀ : lpTwoSimpleSubmodule μ →ₗ[ℂ] (β → ℂ) :=
    B.constr ℂ fun b ↦ (S (lpTwoToL2 μ (B b)) : β → ℂ)
  have hL₀ : ∀ w : lpTwoSimpleSubmodule μ, L₀ w =ᵐ[ν] (S (lpTwoToL2 μ w) : β → ℂ) := fun w ↦ by
    have hsum_L2 : S (lpTwoToL2 μ w) =
        ∑ b ∈ (B.repr w).support, B.repr w b • S (lpTwoToL2 μ (B b)) := by
      conv_lhs => rw [← B.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, map_smul]
    have hsum_L0 : L₀ w =
        ∑ b ∈ (B.repr w).support, B.repr w b • (S (lpTwoToL2 μ (B b)) : β → ℂ) := by
      simp only [L₀, Module.Basis.constr_apply]; rfl
    have hcoe : (∑ b ∈ (B.repr w).support, B.repr w b • S (lpTwoToL2 μ (B b)) : Lp ℂ 2 ν) =ᵐ[ν]
        ∑ b ∈ (B.repr w).support, B.repr w b • (S (lpTwoToL2 μ (B b)) : β → ℂ) := by
      clear hsum_L2 hsum_L0
      induction (B.repr w).support using Finset.induction_on with
      | empty => simpa using Lp.coeFn_zero ℂ 2 ν
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (B.repr w a • S (lpTwoToL2 μ (B a)))
          (∑ b ∈ t, B.repr w b • S (lpTwoToL2 μ (B b))),
          Lp.coeFn_smul (B.repr w a) (S (lpTwoToL2 μ (B a))), ih] with y h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]
    simpa [hsum_L0, hsum_L2] using hcoe.symm
  have hproj : lpTwoProj μ s = ⟨s, hs⟩ := Submodule.projectionOnto_apply_left _ ⟨s, hs⟩
  simp only [clmToFun, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, hproj, L₀, B,
    lpTwoToL2] at *
  exact hL₀ ⟨s, hs⟩

private def clmToSimpleFunc (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
  ({ toFun := fun f ↦ (S (lpTwoToL2 μ f) : β →ₘ[ν] ℂ)
     map_add' := fun f g ↦ by rw [map_add, map_add]; rfl
     map_smul' := fun c f ↦ by simp only [RingHom.id_apply, map_smul]; rfl } :
      lpTwoSimpleSubmodule μ →ₗ[ℂ] (β →ₘ[ν] ℂ)).comp (lpTwoProj μ)

private lemma clmToSimpleFunc_apply_ae (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    {s : SimpleFunc α ℂ} (hs : MemLp s 2 μ) :
    (clmToSimpleFunc S s : β → ℂ) =ᵐ[ν] (S (hs.toLp s) : β → ℂ) := by
  have hproj : lpTwoProj μ s = ⟨s, hs⟩ := Submodule.projectionOnto_apply_left _ ⟨s, hs⟩
  simp only [clmToSimpleFunc, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, hproj,
    lpTwoToL2]; exact EventuallyEq.rfl

/-- **Simple-function Orlicz–Stein bound for analytic `L²`-CLM families**. -/
theorem orliczStein_clm_eLuxemburgNorm_le_simpleFunc [SigmaFinite ν]
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν))
    {a M₀ M₁ : ℝ} (ha₀ : 0 ≤ a) (haπ : a < Real.pi) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) f) ν ≤
        ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) f) ν ≤
        ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ)
    {s : SimpleFunc α ℂ} (hs2 : MemLp s 2 μ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ (hs2.toLp s)) ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) s μ := by
  have hpair : ∀ (z : ℂ) {u : SimpleFunc α ℂ} (hu : μ {x | u x ≠ 0} < ∞) {v : SimpleFunc β ℂ}
      (hv : MemLp v 2 ν), ∫ y, clmToFun (T z) u y * v y ∂ν =
        ⟪(simpleFunc_conj_memLp hv).toLp (v.map (starRingEnd ℂ)),
          T z ((simpleFunc_memLp_of_supp_lt_top 2 u hu).toLp u)⟫_ℂ := fun z {u} hu {v} hv ↦ by
    rw [← integral_mul_eq_L2_inner _ hv]
    exact integral_congr_ae ((clmToFun_apply_ae (T z)
      (simpleFunc_memLp_of_supp_lt_top 2 u hu)).mono fun _ hy ↦ by simp only [hy])
  have key := orliczStein_eLuxemburgNorm_le hΦ₀ hΦ₁ hΨ₀ hΨ₁ hθ (fun z ↦ clmToFun (T z))
    ha₀ haπ hM₀ hM₁
    (fun u v hu hv ↦ by simp_rw [hpair _ hu hv]; exact hcont _ _)
    (fun u v hu hv ↦ by simp_rw [hpair _ hu hv]; exact hdiff _ _)
    (fun u v hu hv ↦ by
      obtain ⟨A₀, C₀, hA₀, hC₀, hTg⟩ := hgrow
      set uf := (simpleFunc_memLp_of_supp_lt_top 2 u hu).toLp u
      set vg := (simpleFunc_conj_memLp hv).toLp (v.map (starRingEnd ℂ))
      refine ⟨‖vg‖ * ‖uf‖ * A₀, C₀, by positivity, hC₀, fun z hz ↦ ?_⟩
      rw [hpair _ hu hv]
      exact (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left ((T z).le_opNorm uf)
        (norm_nonneg _)).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hTg z hz) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
    (fun t u hu ↦ by
      have hu2 := simpleFunc_memLp_of_supp_lt_top 2 u hu
      have hae := clmToFun_apply_ae (T (Complex.I * t)) hu2
      refine ⟨(Lp.aestronglyMeasurable _).congr hae.symm, ?_⟩
      rw [eLuxemburgNorm_congr_ae hae]
      exact (h₀ t (hu2.toLp u)).trans_eq (by rw [eLuxemburgNorm_congr_ae hu2.coeFn_toLp]))
    (fun t u hu ↦ by
      have hu2 := simpleFunc_memLp_of_supp_lt_top 2 u hu
      have hae := clmToFun_apply_ae (T (1 + Complex.I * t)) hu2
      refine ⟨(Lp.aestronglyMeasurable _).congr hae.symm, ?_⟩
      rw [eLuxemburgNorm_congr_ae hae]
      exact (h₁ t (hu2.toLp u)).trans_eq (by rw [eLuxemburgNorm_congr_ae hu2.coeFn_toLp]))
    (fun u v hu hv ↦ ((Lp.memLp (T θ ((simpleFunc_memLp_of_supp_lt_top 2 u hu).toLp
      u))).integrable_mul hv).congr ((clmToFun_apply_ae (T θ)
        (simpleFunc_memLp_of_supp_lt_top 2 u hu)).symm.mono fun y hy ↦ by simp [hy]))
    (simpleFunc_supp_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top s hs2)
    ((Lp.aestronglyMeasurable _).congr (clmToFun_apply_ae (T θ) hs2).symm)
  rwa [eLuxemburgNorm_congr_ae (clmToFun_apply_ae (T θ) hs2)] at key

/-- **Voigt's Orlicz–Stein complex interpolation theorem** for analytic `L²`-CLM families on
all `f : Lp ℂ 2 μ` (`[SigmaFinite μ] [SigmaFinite ν]`, `0 ≤ a < π`). -/
theorem orliczStein_clm_eLuxemburgNorm_le [SigmaFinite μ] [SigmaFinite ν]
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν))
    {a M₀ M₁ : ℝ} (ha₀ : 0 ≤ a) (haπ : a < Real.pi) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ A * Real.exp (C * Real.exp (a * |z.im|)))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) f) ν ≤
        ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) f) ν ≤
        ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ)
    (f : Lp ℂ 2 μ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ f) ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ := by
  have hΦθ := hΦ₀.isNFunction_interpNFunction hΦ₁ hθ
  have hΨθ := hΨ₀.isNFunction_interpNFunction hΨ₁ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | _
  · simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, Complex.ofReal_zero]
    rw [eLuxemburgNorm_interpNFunction_zero_eq hΨ₀ hΨ₁,
      eLuxemburgNorm_interpNFunction_zero_eq hΦ₀ hΦ₁]
    have h0f := h₀ 0 f
    simp only [Complex.ofReal_zero, mul_zero] at h0f
    exact h0f.trans (by
      calc ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ
          = 1 * (ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ) := (one_mul _).symm
        _ ≤ 4 * (ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ) := by
            gcongr; norm_num
        _ = 4 * ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ :=
            (mul_assoc _ _ _).symm)
  rcases eq_or_lt_of_le hθ.2 with rfl | _
  · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Complex.ofReal_one]
    rw [eLuxemburgNorm_interpNFunction_one_eq hΨ₀ hΨ₁,
      eLuxemburgNorm_interpNFunction_one_eq hΦ₀ hΦ₁]
    have h1f := h₁ 0 f
    simp only [Complex.ofReal_zero, mul_zero, add_zero] at h1f
    exact h1f.trans (by
      calc ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ
          = 1 * (ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ) := (one_mul _).symm
        _ ≤ 4 * (ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ) := by
            gcongr; norm_num
        _ = 4 * ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ :=
            (mul_assoc _ _ _).symm)
  set C₀ : ℝ≥0∞ := 4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ)
  have hC₀_ne : C₀ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) ENNReal.ofReal_ne_top
  set f₀ := (Lp.aestronglyMeasurable f).mk f
  have hf₀m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀ae : (f : α → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf₀2 : MemLp f₀ 2 μ := (Lp.memLp f).ae_eq hf₀ae
  set En : ℕ → Set α := fun n ↦ spanningSets μ n ∩ {x | ‖f₀ x‖ ≤ (n : ℝ)}
  have hEn_m : ∀ n, MeasurableSet (En n) := fun n ↦
    (measurableSet_spanningSets μ n).inter (measurableSet_le hf₀m.norm measurable_const)
  have hEn_lt : ∀ n, μ (En n) < ∞ := fun n ↦
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)
  let fn : ℕ → α → ℂ := fun n ↦ (En n).indicator f₀
  have hfn_m : ∀ n, Measurable (fn n) := fun n ↦ hf₀m.indicator (hEn_m n)
  have hfn2 : ∀ n, MemLp (fn n) 2 μ := fun n ↦ by
    have hind := memLp_indicator_const 2 (hEn_m n).nullMeasurableSet (n : ℝ) (.inr (hEn_lt n).ne)
    refine hind.mono' (hfn_m n).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ En n
    · have hle : ‖f₀ x‖ ≤ (n : ℝ) := hx.2
      simpa only [fn, indicator_of_mem hx, Real.norm_natCast] using hle
    · simp [fn, hx]
  have hfn_bound_n : ∀ n, eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ))
      (T θ ((hfn2 n).toLp (fn n))) ν ≤
      C₀ * eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ := fun n ↦ by
    set E := En n; set h := fn n
    have hEm := hEn_m n; have hE_lt := hEn_lt n; have hm := hfn_m n; have hh2 := hfn2 n
    let sk : ℕ → SimpleFunc α ℂ := fun k ↦
      (SimpleFunc.approxOn h hm (Metric.closedBall (0 : ℂ) n) 0
        (Metric.mem_closedBall_self (Nat.cast_nonneg n)) k).restrict E
    have hunif : TendstoUniformly (fun k ↦ ⇑(sk k)) h atTop := by
      have hraw := SimpleFunc.tendstoUniformly_approxOn hm
        (Metric.mem_closedBall_self (Nat.cast_nonneg n))
        (isCompact_closedBall (0 : ℂ) n).totallyBounded fun x ↦ subset_closure (by
          rw [Metric.mem_closedBall, dist_zero_right]
          dsimp only [fn]
          by_cases hx : x ∈ En n
          · rw [indicator_of_mem hx]; exact hx.2
          · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg n)
      rw [Metric.tendstoUniformly_iff] at hraw ⊢
      intro ε hε; filter_upwards [hraw ε hε] with k hk x
      rw [SimpleFunc.restrict_apply _ hEm]
      dsimp only [h, E]
      by_cases hx : x ∈ En n
      · simpa [indicator_of_mem hx] using hk x
      · simp [fn, hx, hε]
    have hsk_supp : ∀ k, (⇑(sk k)).support ⊆ E := fun k x hx ↦
      by_contra fun hnx ↦ hx (by
        dsimp [sk]; rw [SimpleFunc.restrict_apply _ hEm, indicator_of_notMem hnx])
    have hh_supp : h.support ⊆ E := fun x hx ↦
      by_contra fun hnx ↦ hx (by dsimp only [h, fn]; exact indicator_of_notMem hnx f₀)
    have hsk2 : ∀ k, MemLp (sk k) 2 μ := fun k ↦
      simpleFunc_memLp_of_supp_lt_top 2 (sk k) ((measure_mono (hsk_supp k)).trans_lt hE_lt)
    have hsk_L2 : Tendsto (fun k ↦ (hsk2 k).toLp (sk k)) atTop (𝓝 (hh2.toLp h)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'', ENNReal.tendsto_nhds_zero]; intro ε hε
      by_cases hεtop : ε = ∞; · subst hεtop; exact Eventually.of_forall fun _ ↦ le_top
      have hμE_ne : μ E ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hE_lt.ne
      set δ := (ε / (μ E ^ (1 / 2 : ℝ) + 1)).toReal
      have hδ_pos : 0 < δ := ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hε.ne', by finiteness⟩)
        (by finiteness)
      filter_upwards [Metric.tendstoUniformly_iff.1 hunif δ hδ_pos] with k hk
      refine (eLpNorm_sub_le_of_dist_bdd μ ENNReal.ofNat_ne_top hEm.nullMeasurableSet hδ_pos.le
        ((sk k).aestronglyMeasurable.sub hm.aestronglyMeasurable)
        (fun x ↦ by rw [dist_comm]; exact (hk x).le) (hsk_supp k) hh_supp).trans ?_
      simp only [ENNReal.toReal_ofNat]
      refine (mul_le_mul_right
        (le_self_add : μ E ^ (1 / 2 : ℝ) ≤ μ E ^ (1 / 2 : ℝ) + 1) _).trans_eq ?_
      rw [ENNReal.ofReal_toReal (by finiteness)]
      exact ENNReal.div_mul_cancel (by positivity) (by finiteness)
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((T θ).continuous.tendsto _).comp hsk_L2)).exists_seq_tendsto_ae
    have hind_norm : eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
        (E.indicator fun _ ↦ (1 : ℂ)) μ < ∞ := by
      have heq : (E.indicator fun _ ↦ (1 : ℂ)) =ᵐ[μ]
          ⇑((SimpleFunc.const α (1 : ℂ)).restrict E) :=
        Eventually.of_forall fun x ↦ by
          rw [SimpleFunc.restrict_apply _ hEm]; rfl
      rw [eLuxemburgNorm_congr_ae heq]
      exact simpleFunc_eLuxemburgNorm_lt_top hΦθ ((SimpleFunc.const α (1 : ℂ)).restrict E)
        ((measure_mono fun x hx ↦ by
          by_contra hnx
          exact hx (by rw [SimpleFunc.restrict_apply _ hEm, indicator_of_notMem hnx])).trans_lt
          hE_lt)
    have hdiff_zero : Tendsto (fun k ↦
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) (⇑(sk k) - h) μ)
        atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]; intro ε hε
      by_cases hεtop : ε = ∞; · subst hεtop; exact Eventually.of_forall fun _ ↦ le_top
      set δ : ℝ := (ε / (eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
        (E.indicator fun _ ↦ (1 : ℂ)) μ + 1)).toReal
      have hδ_pos : 0 < δ := ENNReal.toReal_pos
        (ENNReal.div_ne_zero.2 ⟨hε.ne', ENNReal.add_ne_top.2 ⟨hind_norm.ne, ENNReal.one_ne_top⟩⟩)
        (by finiteness)
      filter_upwards [Metric.tendstoUniformly_iff.1 hunif δ hδ_pos] with k hk
      have hpt : ∀ x, ‖(⇑(sk k) - h) x‖₊ ≤ ‖((δ : ℂ) • E.indicator fun _ ↦ (1 : ℂ)) x‖₊ :=
        fun x ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hx : x ∈ E
          · simp only [indicator_of_mem hx, mul_one, norm_real, Real.norm_of_nonneg hδ_pos.le]
            simpa [dist_eq_norm, norm_sub_rev] using (hk x).le
          · simp [show sk k x = 0 from by_contra fun h0 ↦ hx (hsk_supp k h0),
              show h x = 0 from by_contra fun h0 ↦ hx (hh_supp h0), hx]
      calc eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) (⇑(sk k) - h) μ
          ≤ eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
              ((δ : ℂ) • E.indicator fun _ ↦ (1 : ℂ)) μ :=
            eLuxemburgNorm_mono_ae hΦθ.isYoungFunction.monotone (Eventually.of_forall hpt)
        _ ≤ ENNReal.ofReal δ * (eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
              (E.indicator fun _ ↦ (1 : ℂ)) μ + 1) := by
            rw [eLuxemburgNorm_const_smul hΦθ.isYoungFunction, ← ofReal_norm, norm_real,
              Real.norm_of_nonneg hδ_pos.le]; gcongr; exact le_self_add
        _ = ε := by rw [ENNReal.ofReal_toReal (by finiteness)]
                    exact ENNReal.div_mul_cancel (by positivity)
                      (ENNReal.add_ne_top.2 ⟨hind_norm.ne, ENNReal.one_ne_top⟩)
    have hsk_orlicz : Tendsto (fun k ↦ C₀ * (eLuxemburgNorm (toYoungFunction
        (interpNFunction Φ₀ Φ₁ θ)) h μ + eLuxemburgNorm (toYoungFunction
          (interpNFunction Φ₀ Φ₁ θ)) (⇑(sk k) - h) μ)) atTop
        (𝓝 (C₀ * eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) h μ)) := by
      simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hdiff_zero) (Or.inr hC₀_ne)
    calc eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ (hh2.toLp h)) ν
        ≤ atTop.liminf fun k ↦ eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ))
            (T θ ((hsk2 (ns k)).toLp (sk (ns k)))) ν :=
          hΨθ.eLuxemburgNorm_lim_le_liminf (fun _ ↦ Lp.aestronglyMeasurable _)
            (Lp.aestronglyMeasurable _) hae
      _ ≤ atTop.liminf fun k ↦ C₀ * (eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
            h μ + eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ))
              (⇑(sk (ns k)) - h) μ) :=
          liminf_le_liminf (Eventually.of_forall fun k ↦
            (orliczStein_clm_eLuxemburgNorm_le_simpleFunc hΦ₀ hΦ₁ hΨ₀ hΨ₁ hθ T
              ha₀ haπ hM₀ hM₁ hcont hdiff hgrow h₀ h₁ (hsk2 (ns k))).trans (mul_le_mul_right
                ((eLuxemburgNorm_congr_ae (Eventually.of_forall fun x ↦ by simp)).trans_le
                  (eLuxemburgNorm_add_le hΦθ.isYoungFunction hm.aestronglyMeasurable
                    ((sk (ns k)).aestronglyMeasurable.sub hm.aestronglyMeasurable))) C₀))
      _ = C₀ * eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) h μ :=
          (hsk_orlicz.comp hns.tendsto_atTop).liminf_eq
      _ ≤ C₀ * eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ := by
          gcongr; rw [eLuxemburgNorm_congr_ae hf₀ae]
          exact eLuxemburgNorm_mono_ae hΦθ.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
            dsimp only [h, fn]; by_cases hx : x ∈ En n <;> simp [hx])
  have hfn_L2 : Tendsto (fun n ↦ (hfn2 n).toLp (fn n)) atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcong : ∀ n, eLpNorm (⇑((hfn2 n).toLp (fn n)) - ⇑f) 2 μ = eLpNorm (fn n - f₀) 2 μ :=
      fun n ↦ eLpNorm_congr_ae ((hfn2 n).coeFn_toLp.sub hf₀ae)
    simp_rw [hcong]
    have hlt_int : ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
      have h2 := hf₀2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf₀2.aestronglyMeasurable] at h2
      have h2' := ENNReal.rpow_lt_top_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2) h2.ne
      rwa [← ENNReal.rpow_mul, ENNReal.toReal_ofNat, one_div_mul_cancel two_ne_zero,
        ENNReal.rpow_one] at h2'
    have hlin : Tendsto (fun n ↦ ∫⁻ x, ‖fn n x - f₀ x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : α, 0 ∂μ by simp]
      refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖f₀ x‖ₑ ^ (2 : ℝ))
        (fun n ↦ ((hfn_m n).sub hf₀m).aemeasurable.eNorm.pow_const 2)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ En n
          · simp [fn, indicator_of_mem hx]
          · simp [fn, indicator_of_notMem hx])
        hlt_int.ne (Eventually.of_forall fun x ↦ ?_)
      obtain ⟨n₁, hn₁⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖f₀ x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max n₁ n₂, fun n hn ↦ ?_⟩)
      have hmem : x ∈ En n := ⟨monotone_spanningSets μ ((le_max_left n₁ n₂).trans hn) hn₁,
        hn₂.trans (by exact_mod_cast (le_max_right n₁ n₂).trans hn)⟩
      simp [fn, indicator_of_mem hmem]
    rw [ENNReal.tendsto_nhds_zero] at hlin ⊢; intro ε hε
    by_cases hεtop : ε = ∞; · subst hεtop; exact Eventually.of_forall fun _ ↦ le_top
    filter_upwards [hlin (ε ^ (2 : ℝ)) (ENNReal.rpow_pos hε hεtop)] with n hn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hfn_m n).sub hf₀m).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact (ENNReal.rpow_le_rpow hn (by norm_num)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one])
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((T θ).continuous.tendsto f).comp hfn_L2)).exists_seq_tendsto_ae
  exact (hΨθ.eLuxemburgNorm_lim_le_liminf (fun _ ↦ Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) hae).trans
    (liminf_le_of_frequently_le ((Eventually.of_forall fun k ↦ hfn_bound_n (ns k)).frequently)
      (by isBoundedDefault))

/-- **Constant-strip-bound (`a = 0`) corollary** of `orliczStein_clm_eLuxemburgNorm_le`. -/
theorem orliczStein_clm_eLuxemburgNorm_le_of_constBoundary [SigmaFinite μ] [SigmaFinite ν]
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁)
    (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ C)
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₀) (T (Complex.I * t) f) ν ≤
        ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction Φ₀) f μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction Ψ₁) (T (1 + Complex.I * t) f) ν ≤
        ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction Φ₁) f μ)
    (f : Lp ℂ 2 μ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Ψ₀ Ψ₁ θ)) (T θ f) ν ≤
      4 * ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ :=
  orliczStein_clm_eLuxemburgNorm_le hΦ₀ hΦ₁ hΨ₀ hΨ₁ hθ T le_rfl Real.pi_pos hM₀ hM₁
    hcont hdiff (by obtain ⟨C, hC, hbd⟩ := hgrow; exact ⟨C, 0, hC, le_rfl, fun z hz ↦ by
      simpa using hbd z hz⟩) h₀ h₁ f

/-- **Sharp factor-`1` Stein `Lᵖ`-CLM interpolation** for finite source exponents `p₀, p₁ < ∞`
under exponential strip growth `‖T z‖ ≤ A * exp (a * |Im z|)` (`a ≥ 0`) and constant boundary
bounds `M₀, M₁`. -/
theorem steinInterpolation_clm_eLpNorm_le_of_constBoundary [SigmaFinite ν]
    (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)) {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hp₀top : p₀ ≠ ∞) (hp₁top : p₁ ≠ ∞) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hptop : p ≠ ∞) (hqtop : q ≠ ∞) {A a M₀ M₁ : ℝ} (hA : 0 ≤ A) (ha₀ : 0 ≤ a)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ A * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm f p₁ μ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (T θ f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hp_eq : p = (ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)⁻¹ := by
    rw [← hp, inv_inv]
  have hq_eq : q = (ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)⁻¹ := by
    rw [← hq, inv_inv]
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inv] at hp_eq hq_eq; subst hp_eq; subst hq_eq; simpa using h₀ 0 f
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · simp only [sub_self, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_one, one_mul, zero_add,
      inv_inv] at hp_eq hq_eq; subst hp_eq; subst hq_eq; simpa using h₁ 0 f
  have hθoo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  rcases eq_or_ne (M₀ * M₁) 0 with hM | hM
  · have hst := steinInterpolation_clm_eLpNorm_le T hp₀ hp₁ hq₀.le hq₁.le hθoo hp hq hptop hqtop
      hM₀ hM₁ le_rfl le_rfl hcont hdiff ⟨A, a, hA, ha₀, hgrow⟩
      (fun t g ↦ by simpa using h₀ t g) (fun t g ↦ by simpa using h₁ t g) f
    rcases mul_eq_zero.1 hM with rfl | rfl <;>
      simpa [Real.zero_rpow (sub_pos.2 hθ1).ne', Real.zero_rpow hθ0.ne'] using hst
  have hM₀_pos : 0 < M₀ := lt_of_le_of_ne hM₀ (Ne.symm (left_ne_zero_of_mul hM))
  have hM₁_pos : 0 < M₁ := lt_of_le_of_ne hM₁ (Ne.symm (right_ne_zero_of_mul hM))
  by_cases hf : MemLp f p μ
  swap
  · have hf_top : eLpNorm f p μ = ∞ := by by_contra hlt; exact hf (memLp_iff.2 (Ne.lt_top hlt))
    rw [hf_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos hM₀_pos _)
      (Real.rpow_pos_of_pos hM₁_pos _))).ne']; exact le_top
  refine ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top (T θ)
    (one_le_of_inv_eq hp₀ hp₁ hθ hp) hptop (fun s hs2 ↦ ?_) f hf
  have hq0'_ne : q₀.conjExponent ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq₀).ne'⟩
  have hq1'_ne : q₁.conjExponent ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq₁).ne'⟩
  have hq0'_1 := (ENNReal.HolderConjugate.conjExponent hq₀.le).symm.one_le
  have hq1'_1 := (ENNReal.HolderConjugate.conjExponent hq₁.le).symm.one_le
  have hmem2 : ∀ {r : ℝ≥0∞} (u : SimpleFunc α ℂ), r ≠ 0 → r ≠ ∞ → MemLp u r μ → MemLp u 2 μ :=
    fun u hr0 hrtop hu ↦ simpleFunc_memLp_of_supp_lt_top 2 u
      (simpleFunc_supp_lt_top_of_memLp hr0 hrtop u hu)
  have hmem2v : ∀ {r : ℝ≥0∞} (v : SimpleFunc β ℂ), r ≠ 0 → r ≠ ∞ → MemLp v r ν → MemLp v 2 ν :=
    fun v hr0 hrtop hv ↦ simpleFunc_memLp_of_supp_lt_top 2 v
      (simpleFunc_supp_lt_top_of_memLp hr0 hrtop v hv)
  have hpair_eq : ∀ (z : ℂ) {u : SimpleFunc α ℂ} (hu : MemLp u 2 μ) {v : SimpleFunc β ℂ}
      (hv : MemLp v 2 ν), ∫ y, clmToSimpleFunc (T z) u y * v y ∂ν =
        ⟪(simpleFunc_conj_memLp hv).toLp (v.map (starRingEnd ℂ)), T z (hu.toLp u)⟫_ℂ :=
    fun z {u} hu {v} hv ↦ by
      rw [← integral_mul_eq_L2_inner (T z (hu.toLp u)) hv]
      exact integral_congr_ae ((clmToSimpleFunc_apply_ae (T z) hu).mono fun _ hy ↦ by
        simp only [hy])
  have hbd_sf : ∀ {z : ℂ} {q_bd p_bd : ℝ≥0∞} {M_bd : ℝ} (hp_1 : 1 ≤ p_bd) (hp_top : p_bd ≠ ∞)
      (hM_pos : 0 < M_bd)
      (hTz : ∀ g : Lp ℂ 2 μ, eLpNorm (T z g) q_bd ν ≤ ENNReal.ofReal M_bd * eLpNorm g p_bd μ)
      (u : SimpleFunc α ℂ),
      eLpNorm (clmToSimpleFunc (T z) u) q_bd ν ≤ ENNReal.ofReal M_bd * eLpNorm u p_bd μ := by
    intro z q_bd p_bd M_bd hp_1 hp_top hM_pos hTz u
    by_cases hu2 : MemLp u 2 μ
    · rw [eLpNorm_congr_ae (clmToSimpleFunc_apply_ae (T z) hu2)]
      exact (hTz (hu2.toLp u)).trans_eq (by rw [eLpNorm_congr_ae hu2.coeFn_toLp])
    · have hu_top : eLpNorm u p_bd μ = ∞ := by
        by_contra hlt; exact hu2 (hmem2 u (zero_lt_one.trans_le hp_1).ne' hp_top
          (memLp_iff.2 (Ne.lt_top hlt)))
      rw [hu_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hM_pos).ne']; exact le_top
  have key := steinInterpolation_eLpNorm_le_of_constBoundary (T := fun z ↦ clmToSimpleFunc (T z))
    (zero_lt_one.trans_le hp₀).ne' (zero_lt_one.trans_le hp₁).ne' hq₀.le hq₁.le hθoo hp hq
    hM₀ hM₁
    (fun u v hu₀ _ _ hv₁ ↦ by
      simp_rw [hpair_eq _ (hmem2 u (zero_lt_one.trans_le hp₀).ne' hp₀top hu₀)
        (hmem2v v (zero_lt_one.trans_le hq1'_1).ne' hq1'_ne hv₁)]; exact hcont _ _)
    (fun u v hu₀ _ _ hv₁ ↦ by
      simp_rw [hpair_eq _ (hmem2 u (zero_lt_one.trans_le hp₀).ne' hp₀top hu₀)
        (hmem2v v (zero_lt_one.trans_le hq1'_1).ne' hq1'_ne hv₁)]; exact hdiff _ _)
    (fun u v hu₀ _ _ hv₁ ↦ by
      set uf := (hmem2 u (zero_lt_one.trans_le hp₀).ne' hp₀top hu₀).toLp u
      set vg := (simpleFunc_conj_memLp
        (hmem2v v (zero_lt_one.trans_le hq1'_1).ne' hq1'_ne hv₁)).toLp (v.map (starRingEnd ℂ))
      refine ⟨‖vg‖ * ‖uf‖ * A, a, by positivity, ha₀, fun z hz ↦ ?_⟩
      rw [hpair_eq _ (hmem2 u (zero_lt_one.trans_le hp₀).ne' hp₀top hu₀)
        (hmem2v v (zero_lt_one.trans_le hq1'_1).ne' hq1'_ne hv₁)]
      exact (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left ((T z).le_opNorm uf)
        (norm_nonneg _)).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hgrow z hz) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
    (fun t u ↦ hbd_sf hp₀ hp₀top hM₀_pos (h₀ t) u)
    (fun t u ↦ hbd_sf hp₁ hp₁top hM₁_pos (h₁ t) u)
    (fun u hu₀ _ ↦ by
      have hu2 := hmem2 u (zero_lt_one.trans_le hp₀).ne' hp₀top hu₀
      rw [memLp_iff]
      refine (eLpNorm_congr_ae (clmToSimpleFunc_apply_ae (T θ) hu2)).trans_lt ?_
      have hst := steinInterpolation_clm_eLpNorm_le T hp₀ hp₁ hq₀.le hq₁.le hθoo hp hq hptop hqtop
        hM₀ hM₁ le_rfl le_rfl hcont hdiff ⟨A, a, hA, ha₀, hgrow⟩
        (fun t g ↦ by simpa using h₀ t g) (fun t g ↦ by simpa using h₁ t g) (hu2.toLp u)
      exact hst.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [eLpNorm_congr_ae hu2.coeFn_toLp]
        exact (simpleFunc_memLp_of_supp_lt_top p u
          (simpleFunc_supp_lt_top_of_memLp two_ne_zero
            ENNReal.ofNat_ne_top u hu2)).eLpNorm_lt_top)))
    s (simpleFunc_memLp_of_supp_lt_top p s
      (simpleFunc_supp_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top s hs2))
  rwa [eLpNorm_congr_ae (clmToSimpleFunc_apply_ae (T θ) hs2)] at key

/-- **Sharp factor-`1` Orlicz–Stein `L²`-CLM interpolation for power $N$-functions**
(`Φ₀ = |·|^{p₀}`, `Φ₁ = |·|^{p₁}`, `Ψ₀ = |·|^{q₀}`, `Ψ₁ = |·|^{q₁}` with `1 < p₀, p₁, q₀, q₁`). -/
theorem orliczStein_clm_rpow_eLuxemburgNorm_le [SigmaFinite ν]
    {p₀ p₁ q₀ q₁ θ : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁) (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (T : ℂ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν))
    {A a M₀ M₁ : ℝ} (hA : 0 ≤ A) (ha₀ : 0 ≤ a) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcont : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      ContinuousOn (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν),
      DifferentiableOn ℂ (fun z ↦ ⟪g, T z f⟫_ℂ) (verticalStrip 0 1))
    (hgrow : ∀ z ∈ verticalClosedStrip 0 1, ‖T z‖ ≤ A * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction (fun s : ℝ ↦ |s| ^ q₀)) (T (Complex.I * t) f) ν ≤
        ENNReal.ofReal M₀ * eLuxemburgNorm (toYoungFunction (fun s : ℝ ↦ |s| ^ p₀)) f μ)
    (h₁ : ∀ (t : ℝ) (f : Lp ℂ 2 μ),
      eLuxemburgNorm (toYoungFunction (fun s : ℝ ↦ |s| ^ q₁)) (T (1 + Complex.I * t) f) ν ≤
        ENNReal.ofReal M₁ * eLuxemburgNorm (toYoungFunction (fun s : ℝ ↦ |s| ^ p₁)) f μ)
    (f : Lp ℂ 2 μ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction (fun s : ℝ ↦ |s| ^ q₀)
        (fun s : ℝ ↦ |s| ^ q₁) θ)) (T θ f) ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLuxemburgNorm (toYoungFunction (interpNFunction (fun s : ℝ ↦ |s| ^ p₀)
          (fun s : ℝ ↦ |s| ^ p₁) θ)) f μ := by
  have hp₀0 := zero_lt_one.trans hp₀; have hp₁0 := zero_lt_one.trans hp₁
  have hq₀0 := zero_lt_one.trans hq₀; have hq₁0 := zero_lt_one.trans hq₁
  set p := ((1 - θ) / p₀ + θ / p₁)⁻¹; set q := ((1 - θ) / q₀ + θ / q₁)⁻¹
  have hpos : ∀ {r₀ r₁ : ℝ}, 0 < r₀ → 0 < r₁ → 0 < (1 - θ) / r₀ + θ / r₁ := fun hr₀ hr₁ ↦
    (eq_or_lt_of_le hθ.1).elim (fun h ↦ by simp [← h, hr₀])
      (fun h ↦ by linarith [div_nonneg (sub_nonneg.2 hθ.2) hr₀.le, div_pos h hr₁])
  have hone : ∀ {r₀ r₁ : ℝ}, 1 < r₀ → 1 < r₁ → 1 ≤ ((1 - θ) / r₀ + θ / r₁)⁻¹ := fun hr₀ hr₁ ↦
    (one_le_inv₀ (hpos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr₁))).2 (by
      have h1 := add_le_add (div_le_div_of_nonneg_left (sub_nonneg.2 hθ.2) zero_lt_one hr₀.le)
        (div_le_div_of_nonneg_left hθ.1 zero_lt_one hr₁.le)
      linarith)
  have hinv_eq : ∀ {r₀ r₁ : ℝ}, 0 < r₀ → 0 < r₁ →
      (ENNReal.ofReal (((1 - θ) / r₀ + θ / r₁)⁻¹))⁻¹ =
        ENNReal.ofReal (1 - θ) * (ENNReal.ofReal r₀)⁻¹ +
          ENNReal.ofReal θ * (ENNReal.ofReal r₁)⁻¹ := fun {r₀ r₁} hr₀ hr₁ ↦ by
    rw [← ENNReal.ofReal_inv_of_pos (inv_pos.2 (hpos hr₀ hr₁)), inv_inv,
      ← ENNReal.ofReal_inv_of_pos hr₀, ← ENNReal.ofReal_inv_of_pos hr₁,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hθ.2), ← ENNReal.ofReal_mul hθ.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hθ.2) (inv_nonneg.2 hr₀.le))
        (mul_nonneg hθ.1 (inv_nonneg.2 hr₁.le))]
    simp [div_eq_mul_inv]
  rw [show interpNFunction (fun s : ℝ ↦ |s| ^ p₀) (fun s : ℝ ↦ |s| ^ p₁) θ = fun s : ℝ ↦ |s| ^ p
      from funext fun s ↦ interpNFunction_rpow hp₀ hp₁ hθ s,
    show interpNFunction (fun s : ℝ ↦ |s| ^ q₀) (fun s : ℝ ↦ |s| ^ q₁) θ = fun s : ℝ ↦ |s| ^ q
      from funext fun s ↦ interpNFunction_rpow hq₀ hq₁ hθ s,
    eLuxemburgNorm_rpow_eq_eLpNorm (hone hp₀ hp₁) (Lp.aestronglyMeasurable f),
    eLuxemburgNorm_rpow_eq_eLpNorm (hone hq₀ hq₁) (Lp.aestronglyMeasurable (T θ f))]
  refine steinInterpolation_clm_eLpNorm_le_of_constBoundary T
    (ENNReal.one_le_ofReal.2 hp₀.le) (ENNReal.one_le_ofReal.2 hp₁.le)
    (ENNReal.one_lt_ofReal.2 hq₀) (ENNReal.one_lt_ofReal.2 hq₁)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hθ
    (hinv_eq hp₀0 hp₁0) (hinv_eq hq₀0 hq₁0) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hA ha₀ hM₀ hM₁ hcont hdiff hgrow (fun t g ↦ ?_) (fun t g ↦ ?_) f
  · simpa [eLuxemburgNorm_rpow_eq_eLpNorm hq₀.le (Lp.aestronglyMeasurable _),
      eLuxemburgNorm_rpow_eq_eLpNorm hp₀.le (Lp.aestronglyMeasurable g)] using h₀ t g
  · simpa [eLuxemburgNorm_rpow_eq_eLpNorm hq₁.le (Lp.aestronglyMeasurable _),
      eLuxemburgNorm_rpow_eq_eLpNorm hp₁.le (Lp.aestronglyMeasurable g)] using h₁ t g

end CLMOrliczStein

end TauCeti
