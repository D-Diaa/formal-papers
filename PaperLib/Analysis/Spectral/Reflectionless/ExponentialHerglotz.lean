module

public import PaperLib.Analysis.Spectral.Reflectionless.BorelTransform
public import PaperLib.Analysis.Spectral.Reflectionless.GapGeometry

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Exponential Herglotz Representation and Dirichlet Parametrization of Reflectionless Measures

Complex-analytic theory of exponential Herglotz transforms `expHerglotz`, canonical boundary phase
functions `reflectionlessPhase`, existence and uniqueness of probability measures from measurable
Herglotz phases, the canonical exponential Herglotz representation of reflectionless probability
measures on compact gap spectra, converse existence and Dirichlet-zero recovery from arbitrary
Dirichlet data, finite-gap product bridge, locally uniform and weak exhaustion convergence, and
concrete reflectionless (`arcsineMeasure`) and non-reflectionless (`Measure.dirac 0`) witnesses.

## Main declarations

- `Reflectionless.expHerglotz`, `Reflectionless.expHerglotz_def`,
  `Reflectionless.expHerglotz_zero`: exponential Herglotz transform associated with an outer
  interval `[b₀, a₀]` and a phase function `φ : ℝ → ℝ`.
- `Reflectionless.reflectionlessPhase`, `Reflectionless.reflectionlessPhase_def`,
  `Reflectionless.reflectionlessPhase_empty`: canonical boundary argument function `φ : ℝ → [0, π]`
  determined by open gaps and Dirichlet data.
- `Reflectionless.exists_reflectionless_of_phase`: existence and uniqueness of a probability
  measure supported on `[b₀, a₀]` realizing `expHerglotz b₀ a₀ φ` for any measurable
  `φ : ℝ → [0, π]`.
- `Reflectionless.borelTransform_eq_expHerglotz`: canonical exponential Herglotz representation
  of a reflectionless probability measure on `[b₀, a₀] \ ⋃ k ∈ K, (a k, b k)`.
- `Reflectionless.exists_reflectionless_of_dirichletData`: converse existence and uniqueness of a
  reflectionless measure with prescribed Dirichlet zeros `ξ k ∈ [a k, b k]`.
- `Reflectionless.expHerglotz_reflectionlessPhase_finset_eq_finiteGapTransform`,
  `Reflectionless.tendsto_finiteGapTransform_of_exhaustion`,
  `Reflectionless.tendstoLocallyUniformlyOn_finiteGapTransform_of_exhaustion`,
  `Reflectionless.tendsto_integral_finiteGapMeasure_of_exhaustion`: finite-gap algebraic product
  bridge, pointwise/locally uniform exhaustion convergence on `ℂ⁺`, and weak convergence.
- `Reflectionless.tendsto_integral_of_tendsto_borelTransform`: weak convergence on `[b₀, a₀]` from
  pointwise Borel transform convergence on the open upper half-plane.
- `Reflectionless.arcsineMeasure`, `Reflectionless.arcsineMeasure_def`,
  `Reflectionless.isReflectionlessOn_arcsineMeasure`,
  `Reflectionless.borelTransform_arcsineMeasure_eq`,
  `Reflectionless.not_isReflectionlessOn_dirac_zero`: concrete positive and negative witnesses.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace Reflectionless

/-! ### 1. Exponential Herglotz Transform and Phase Existence -/

/-- The exponential Herglotz transform associated with an outer interval `[b₀, a₀]` and a phase
function `φ : ℝ → ℝ`: `-(z - a₀)⁻¹ * exp (∫ t in Icc b₀ a₀, (φ t / π) * (t - z)⁻¹)`. -/
def expHerglotz (b₀ a₀ : ℝ) (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  -((z - (a₀ : ℂ))⁻¹) *
    Complex.exp (∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹)

/-- Definitional expansion of `expHerglotz`. -/
theorem expHerglotz_def (b₀ a₀ : ℝ) (φ : ℝ → ℝ) (z : ℂ) :
    expHerglotz b₀ a₀ φ z =
      -((z - (a₀ : ℂ))⁻¹) *
        Complex.exp (∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹) := rfl

/-- The canonical boundary argument (phase) function `φ : ℝ → [0, π]` of a reflectionless measure
on `[b₀, a₀] \ ⋃ k ∈ K, (a k, b k)` with Dirichlet parameters `ξ k`. -/
def reflectionlessPhase (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (t : ℝ) : ℝ :=
  if t < b₀ then 0
  else if a₀ < t then Real.pi
  else @ite ℝ (∃ k ∈ K, t ∈ Ioo (a k) (b k)) (Classical.propDecidable _)
    (@ite ℝ (∃ k ∈ K, t ∈ Ioo (a k) (ξ k)) (Classical.propDecidable _) Real.pi 0)
    (Real.pi / 2)

/-- Definitional expansion of `reflectionlessPhase`. -/
theorem reflectionlessPhase_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (t : ℝ) :
    reflectionlessPhase b₀ a₀ K a b ξ t =
      (if t < b₀ then 0
       else if a₀ < t then Real.pi
       else @ite ℝ (∃ k ∈ K, t ∈ Ioo (a k) (b k)) (Classical.propDecidable _)
         (@ite ℝ (∃ k ∈ K, t ∈ Ioo (a k) (ξ k)) (Classical.propDecidable _) Real.pi 0)
         (Real.pi / 2)) := rfl

@[simp, grind =]
theorem expHerglotz_zero (b₀ a₀ : ℝ) (z : ℂ) :
    expHerglotz b₀ a₀ (fun _ ↦ 0) z = -((z - (a₀ : ℂ))⁻¹) := by
  simp [expHerglotz_def]

@[simp, grind =]
theorem reflectionlessPhase_empty (b₀ a₀ : ℝ) (a b ξ : ℤ → ℝ) (t : ℝ) :
    reflectionlessPhase b₀ a₀ ∅ a b ξ t =
      if t < b₀ then 0 else if a₀ < t then Real.pi else Real.pi / 2 := by
  simp [reflectionlessPhase_def]

private lemma borelTransform_eq_resolventTransform (μ : Measure ℝ) (z : ℂ) :
    borelTransform μ z = MeasureTheory.resolventTransform μ z := by
  rw [borelTransform_def, MeasureTheory.resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun E ↦ by simp [resolvent, Ring.inverse_eq_inv'])

private def phaseMeasure (b₀ a₀ : ℝ) (φ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc b₀ a₀)).withDensity (fun t ↦ ENNReal.ofReal (φ t / Real.pi))

private lemma phaseMeasure_le_restrict {b₀ a₀ : ℝ} {φ : ℝ → ℝ} (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) :
    phaseMeasure b₀ a₀ φ ≤ volume.restrict (Icc b₀ a₀) :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [phaseMeasure, withDensity_apply _ hs]
    exact (setLIntegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞)) aemeasurable_const
      (ae_of_all _ fun t _ ↦ ENNReal.ofReal_le_one.mpr
        ((div_le_one Real.pi_pos).mpr (hφb t).2))).trans (by simp)

private lemma isFiniteMeasure_phaseMeasure {b₀ a₀ : ℝ} {φ : ℝ → ℝ}
    (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) : IsFiniteMeasure (phaseMeasure b₀ a₀ φ) :=
  ⟨lt_of_le_of_lt (phaseMeasure_le_restrict hφb univ)
    (by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩

private lemma borelTransform_phaseMeasure_eq {b₀ a₀ : ℝ} {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) (z : ℂ) :
    borelTransform (phaseMeasure b₀ a₀ φ) z =
      ∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹ := by
  rw [borelTransform_def, phaseMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (hφb t).1 Real.pi_pos.le), Complex.real_smul]
  push_cast; rfl

private lemma expHerglotz_eq_exp_log {b₀ a₀ : ℝ} {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) {z : ℂ} (hza : z - (a₀ : ℂ) ≠ 0) :
    expHerglotz b₀ a₀ φ z = Complex.exp (Complex.I * Real.pi - Complex.log (z - (a₀ : ℂ)) +
      borelTransform (phaseMeasure b₀ a₀ φ) z) := by
  rw [expHerglotz_def, borelTransform_phaseMeasure_eq hφm hφb z,
    show Complex.I * (Real.pi : ℂ) - Complex.log (z - (a₀ : ℂ)) +
      ∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹ =
      ((Real.pi : ℂ) * Complex.I + (-Complex.log (z - (a₀ : ℂ)))) +
      ∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹ by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg,
    Complex.exp_log hza]
  ring

private lemma im_log_expHerglotz_mem_Ioo {b₀ a₀ : ℝ} (hba : b₀ < a₀) {φ : ℝ → ℝ}
    (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) {z : ℂ} (hz : 0 < z.im) :
    let W := Complex.I * Real.pi - Complex.log (z - (a₀ : ℂ)) +
      borelTransform (phaseMeasure b₀ a₀ φ) z
    0 < W.im ∧ W.im < Real.pi := by
  intro W; let ν := phaseMeasure b₀ a₀ φ
  have _ : IsFiniteMeasure (volume.restrict (Icc b₀ a₀)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have _ := isFiniteMeasure_phaseMeasure (b₀ := b₀) (a₀ := a₀) hφb
  have him_ν : 0 ≤ (borelTransform ν z).im := by
    rw [im_borelTransform_eq]; exact integral_nonneg fun _ ↦ by positivity
  have him_le : (borelTransform ν z).im ≤ (borelTransform (volume.restrict (Icc b₀ a₀)) z).im := by
    rw [im_borelTransform_eq, im_borelTransform_eq]
    refine integral_mono_measure (phaseMeasure_le_restrict hφb)
      (ae_of_all _ fun _ ↦ by positivity) (Integrable.of_bound
        (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_pos hz)).ne').aestronglyMeasurable
        z.im⁻¹ (ae_of_all _ fun E ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine div_le_of_le_mul₀ (by positivity) (inv_nonneg.mpr hz.le) ?_
    rw [show z.im⁻¹ * ((E - z.re) ^ 2 + z.im ^ 2) = z.im⁻¹ * (E - z.re) ^ 2 + z.im by
      field_simp [hz.ne']]
    linarith [mul_nonneg (inv_nonneg.mpr hz.le) (sq_nonneg (E - z.re))]
  have hvol : (borelTransform (volume.restrict (Icc b₀ a₀)) z).im =
      (z - (a₀ : ℂ)).arg - (z - (b₀ : ℂ)).arg := by
    simpa [borelTransform_def, Complex.sub_im, Complex.log_im] using
      congrArg Complex.im (setIntegral_Icc_inv_sub_eq_log_sub hba.le hz)
  have harg_a : (z - (a₀ : ℂ)).arg < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr (by simpa using hz.ne'))
  have harg_b : 0 < (z - (b₀ : ℂ)).arg := by
    have him : 0 < (z - (b₀ : ℂ)).im := by simpa using hz
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
      (Ne.symm fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0).2)
  have hW_im : W.im = Real.pi - (z - (a₀ : ℂ)).arg + (borelTransform ν z).im := by
    simp [W, ν, Complex.add_im, Complex.sub_im, Complex.log_im]
  rw [hW_im]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_inv_I_mul_atTop :
    Tendsto (fun y : ℝ ↦ (Complex.I * (y : ℂ))⁻¹) atTop (𝓝 0) :=
  (by simpa using (((Complex.continuous_ofReal.tendsto 0).comp
    tendsto_inv_atTop_zero).mul_const Complex.I).neg :
    Tendsto (fun y : ℝ ↦ -((y : ℂ)⁻¹ * Complex.I)) atTop (𝓝 0)).congr fun _ ↦ by
    rw [mul_inv, Complex.inv_I]; ring

private lemma tendsto_mul_expHerglotz_atTop_im {b₀ a₀ : ℝ} {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) :
    Tendsto (fun y : ℝ ↦
      (Complex.I * (y : ℂ)) * expHerglotz b₀ a₀ φ (Complex.I * (y : ℂ))) atTop (𝓝 (-1)) := by
  let ν := phaseMeasure b₀ a₀ φ
  have _ := isFiniteMeasure_phaseMeasure (b₀ := b₀) (a₀ := a₀) hφb
  have hν0 : Tendsto (fun y : ℝ ↦ borelTransform ν (Complex.I * (y : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := ν.real univ)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [borelTransform_eq_resolventTransform]
    simpa [abs_of_pos hy, div_eq_inv_mul] using MeasureTheory.norm_resolventTransform_le (μ := ν)
      (z := Complex.I * (y : ℂ)) (by simpa using hy.ne')
  have hexp1 : Tendsto (fun y : ℝ ↦ Complex.exp (∫ t in Icc b₀ a₀, ((φ t : ℂ) / (Real.pi : ℂ)) *
      ((t : ℂ) - Complex.I * (y : ℂ))⁻¹)) atTop (𝓝 1) := by
    simp_rw [← borelTransform_phaseMeasure_eq hφm hφb]
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hν0
  have hrat : Tendsto (fun y : ℝ ↦
      (Complex.I * (y : ℂ)) * -((Complex.I * (y : ℂ) - (a₀ : ℂ))⁻¹)) atTop (𝓝 (-1)) := by
    have hsub1 : Tendsto (fun y : ℝ ↦ (1 : ℂ) - (a₀ : ℂ) * (Complex.I * (y : ℂ))⁻¹)
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (tendsto_inv_I_mul_atTop.const_mul _)
    refine (by simpa using (hsub1.inv₀ one_ne_zero).neg :
      Tendsto (fun y : ℝ ↦ -((1 : ℂ) - (a₀ : ℂ) * (Complex.I * (y : ℂ))⁻¹)⁻¹)
        atTop (𝓝 (-1))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : Complex.I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy.ne')
    rw [show Complex.I * (y : ℂ) - (a₀ : ℂ) =
      (Complex.I * (y : ℂ)) * ((1 : ℂ) - (a₀ : ℂ) * (Complex.I * (y : ℂ))⁻¹) by
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.I * (y : ℂ)) (a₀ : ℂ), mul_assoc,
          mul_inv_cancel₀ hy0, mul_one],
      mul_neg, neg_inj, mul_inv (Complex.I * (y : ℂ)), mul_inv_cancel_left₀ hy0]
  simpa [expHerglotz_def, mul_assoc] using hrat.mul hexp1

private lemma tendsto_add_I_mul_ofReal (E : ℝ) :
    Tendsto (fun y : ℝ ↦ (E : ℂ) + Complex.I * (y : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))

/-- **Existence and uniqueness from a Herglotz phase**: for `b₀ < a₀` and any measurable phase
`φ : ℝ → ℝ` with `φ t ∈ [0, π]` everywhere, `expHerglotz b₀ a₀ φ` is the Borel transform on the
open upper half-plane of a unique probability measure `μ` supported on `[b₀, a₀]`. -/
theorem exists_reflectionless_of_phase {b₀ a₀ : ℝ} (hba : b₀ < a₀) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc b₀ a₀)ᶜ = 0 ∧
      ∀ z : ℂ, 0 < z.im → borelTransform μ z = expHerglotz b₀ a₀ φ z := by
  let ν := phaseMeasure b₀ a₀ φ
  have hν_le := phaseMeasure_le_restrict (b₀ := b₀) (a₀ := a₀) hφb
  have _ := isFiniteMeasure_phaseMeasure (b₀ := b₀) (a₀ := a₀) hφb
  let G : ℂ → ℂ := expHerglotz b₀ a₀ φ
  have hG_exp : ∀ z : ℂ, 0 < z.im → G z = Complex.exp
      (Complex.I * Real.pi - Complex.log (z - (a₀ : ℂ)) + borelTransform ν z) := fun z hz ↦
    expHerglotz_eq_exp_log hφm hφb fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  have hG_diff : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet :=
    DifferentiableOn.congr (fun z (hz : 0 < z.im) ↦
      (((differentiableAt_const _).sub ((differentiableAt_id.sub_const (a₀ : ℂ)).clog
        (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))))).add
        (differentiableOn_borelTransform_upperHalfPlane ν z hz |>.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz))).cexp.differentiableWithinAt)
      fun z hz ↦ hG_exp z hz
  have hG_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (G z).im := fun z hz ↦ by
    rw [hG_exp z hz, Complex.exp_im]; have hW := im_log_expHerglotz_mem_Ioo hba hφb hz
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_pos_of_pos_of_lt_pi hW.1 hW.2).le
  obtain ⟨ρ, β, hρfin, hβ, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hG_diff hG_im
  let _ := hρfin
  have hG_asy := tendsto_mul_expHerglotz_atTop_im (b₀ := b₀) (a₀ := a₀) hφm hφb
  have him_prod : Tendsto (fun y : ℝ ↦ y * (G (Complex.I * (y : ℂ))).im) atTop (𝓝 1) :=
    (by simpa using ((Complex.continuous_re.tendsto (-1 : ℂ)).comp hG_asy).neg :
      Tendsto (fun y : ℝ ↦ -((Complex.I * (y : ℂ)) * G (Complex.I * (y : ℂ))).re)
        atTop (𝓝 1)).congr fun y ↦ by simp [Complex.mul_re]
  have hswap : ∀ {z : ℂ}, z ∈ UpperHalfPlane.upperHalfPlaneSet →
      (∫ x, TauCeti.nevanlinnaKernel z x ∂ρ).im =
        ∫ x, (TauCeti.nevanlinnaKernel z x).im ∂ρ := fun hz ↦ by
    simpa using (Complex.imCLM.integral_comp_comm (TauCeti.integrable_nevanlinnaKernel hz ρ)).symm
  have hβ0 : β = 0 := by
    by_contra hβne; have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβne)
    have hge : ∀ᶠ y : ℝ in atTop, β * y ^ 2 ≤ y * (G (Complex.I * (y : ℂ))).im := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hz : Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < (Complex.I * (y : ℂ)).im; simpa using hy
      have hnn : 0 ≤ ∫ x, (TauCeti.nevanlinnaKernel (Complex.I * (y : ℂ)) x).im ∂ρ :=
        integral_nonneg fun x ↦ by
          rw [TauCeti.nevanlinnaKernel_im]
          exact div_nonneg (by simpa using mul_nonneg hy.le (by positivity))
            (Complex.normSq_nonneg _)
      rw [hrep _ hz]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, hswap hz]
      nlinarith
    obtain ⟨_, ⟨h1, h2⟩, h3⟩ := ((hge.and (him_prod.eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).and
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        hβpos).eventually_gt_atTop 2)).exists
    linarith
  have hmass : ∫⁻ x : ℝ, ENNReal.ofReal (1 + x ^ 2) ∂ρ = 1 := by
    let yn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hyn : ∀ n, 0 < yn n := fun _ ↦ by dsimp [yn]; positivity
    have hyn_top : Tendsto yn atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      ENNReal.ofReal (yn n ^ 2 * (1 + x ^ 2) / (x ^ 2 + yn n ^ 2))
    have hmono : Monotone fn := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal <| by
      have hle : yn m ^ 2 ≤ yn n ^ 2 := pow_le_pow_left₀ (hyn m).le
        (by dsimp [yn]; exact_mod_cast Nat.add_le_add_right hmn 1) 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2) (sq_nonneg x))]
    have hsup : ∀ x : ℝ, (⨆ n : ℕ, fn n x) = ENNReal.ofReal (1 + x ^ 2) := fun x ↦ by
      have h0 : Tendsto (fun n : ℕ ↦ x ^ 2 / yn n ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hyn_top))
      have h1 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + x ^ 2 / yn n ^ 2)⁻¹ * (1 + x ^ 2))
          atTop (𝓝 (1 + x ^ 2)) := by
        have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + x ^ 2 / yn n ^ 2) atTop (𝓝 ((1 : ℝ) + 0)) :=
          tendsto_const_nhds.add h0
        rw [add_zero] at hadd
        simpa using (hadd.inv₀ one_ne_zero).mul (tendsto_const_nhds (x := 1 + x ^ 2))
      refine tendsto_nhds_unique (tendsto_atTop_ciSup (fun _ _ hmn ↦ hmono hmn x)
        ⟨ENNReal.ofReal (1 + x ^ 2), by
          rintro _ ⟨n, rfl⟩; exact ENNReal.ofReal_le_ofReal
            ((div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg x]))⟩)
        ((ENNReal.continuous_ofReal.tendsto _ |>.comp h1).congr fun n ↦ by
          dsimp only [fn, Function.comp_def]; congr 1
          rw [one_add_div (sq_pos_of_pos (hyn n)).ne', inv_div, div_mul_eq_mul_div,
            add_comm (yn n ^ 2) (x ^ 2)])
    have hker : ∀ n x, yn n * (TauCeti.nevanlinnaKernel (Complex.I * (yn n : ℂ)) x).im =
        yn n ^ 2 * (1 + x ^ 2) / (x ^ 2 + yn n ^ 2) := fun n x ↦ by
      rw [TauCeti.nevanlinnaKernel_im, show Complex.normSq ((x : ℂ) - Complex.I * (yn n : ℂ)) =
        x ^ 2 + yn n ^ 2 by rw [Complex.normSq_apply]; simp; ring,
        show (Complex.I * (yn n : ℂ)).im = yn n by simp]; ring
    have hfn_eq : ∀ n : ℕ, ∫⁻ x, fn n x ∂ρ =
        ENNReal.ofReal (yn n * (G (Complex.I * (yn n : ℂ))).im) := fun n ↦ by
      have hz : Complex.I * (yn n : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < (Complex.I * (yn n : ℂ)).im; simpa using hyn n
      rw [show yn n * (G (Complex.I * (yn n : ℂ))).im =
          ∫ x, yn n ^ 2 * (1 + x ^ 2) / (x ^ 2 + yn n ^ 2) ∂ρ by
        rw [hrep _ hz, hβ0]; simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.add_im,
          Complex.ofReal_im, add_zero, hswap hz, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ hker n x),
        ofReal_integral_eq_lintegral_ofReal
          (((Complex.imCLM.integrable_comp (TauCeti.integrable_nevanlinnaKernel hz ρ)).const_mul
            (yn n)).congr (ae_of_all _ fun x ↦ hker n x)) (ae_of_all _ fun _ ↦ by positivity)]
    refine tendsto_nhds_unique (by
      simp_rw [← hsup]; rw [lintegral_iSup (fun n ↦ by dsimp [fn]; fun_prop) hmono]
      exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono (hmono hmn)) ?_
    simp_rw [hfn_eq]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
      (him_prod.comp hyn_top)
  let μ : Measure ℝ := ρ.withDensity (fun x ↦ ENNReal.ofReal (1 + x ^ 2))
  have hμp : IsProbabilityMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass]⟩
  let _ := hμp
  have hμ_im : ∀ z : ℂ, 0 < z.im → (borelTransform μ z).im = (G z).im := fun z hz ↦ by
    have hz' : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
    rw [im_borelTransform_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hrep z hz', hβ0]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.add_im, Complex.ofReal_im,
      add_zero, hswap hz']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, TauCeti.nevanlinnaKernel_im,
      show Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 by
        rw [Complex.normSq_apply]; simp [Complex.sub_re, Complex.sub_im]; ring]; ring
  have hμ_eq : ∀ z : ℂ, 0 < z.im → borelTransform μ z = G z := by
    obtain ⟨c, hc⟩ := eq_const_of_diff_upperHalfPlane_im_zero
      ((differentiableOn_borelTransform_upperHalfPlane μ).sub hG_diff) fun z hz ↦ by
        simp [Complex.sub_im, hμ_im z hz]
    have h1 : Tendsto (fun y : ℝ ↦ borelTransform μ (Complex.I * (y : ℂ))) atTop (𝓝 0) :=
      squeeze_zero_norm' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        simpa using norm_borelTransform_le μ (z := Complex.I * (y : ℂ)) (by simpa using hy))
        tendsto_inv_atTop_zero
    have h2 : Tendsto (fun y : ℝ ↦ G (Complex.I * (y : ℂ))) atTop (𝓝 0) :=
      (by simpa using tendsto_inv_I_mul_atTop.mul hG_asy : Tendsto (fun y : ℝ ↦
        (Complex.I * (y : ℂ))⁻¹ * ((Complex.I * (y : ℂ)) * G (Complex.I * (y : ℂ))))
        atTop (𝓝 0)).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          have hy0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)
          rw [← mul_assoc, inv_mul_cancel₀ hy0, one_mul])
    have hc0 : c = 0 := Complex.ofReal_injective <| tendsto_nhds_unique tendsto_const_nhds <|
      (by simpa using h1.sub h2 : Tendsto (fun y : ℝ ↦
        borelTransform μ (Complex.I * (y : ℂ)) - G (Complex.I * (y : ℂ))) atTop (𝓝 0)).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          exact hc _ (by change 0 < (Complex.I * (y : ℂ)).im; simpa using hy))
    intro z hz; have hcz := hc z hz; rw [Pi.sub_apply, hc0, Complex.ofReal_zero] at hcz
    exact sub_eq_zero.mp hcz
  have hsupp : μ (Icc b₀ a₀)ᶜ = 0 := by
    have hν_compl : ν (Icc b₀ a₀)ᶜ = 0 := nonpos_iff_eq_zero.mp <| (hν_le _).trans <| by
      rw [Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]
    have hG_cont : ∀ z : ℂ, z.im = 0 → z.re ∉ Icc b₀ a₀ → ContinuousAt G z := fun z hzim hzre ↦ by
      rw [funext fun w ↦ show G w = -((w - (a₀ : ℂ))⁻¹) * Complex.exp (borelTransform ν w) by
        simp only [G, expHerglotz_def, ν, borelTransform_phaseMeasure_eq hφm hφb w],
        show z = (z.re : ℂ) from Complex.ext rfl (by simp [hzim])]
      have hne_b : z.re ≠ b₀ := fun h ↦ hzre (by rw [h]; exact ⟨le_rfl, hba.le⟩)
      have hne_a : z.re ≠ a₀ := fun h ↦ hzre (by rw [h]; exact ⟨hba.le, le_rfl⟩)
      have hpos : 0 < min (|z.re - b₀| / 2) (|z.re - a₀| / 2) := lt_min
        (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne_b)))
        (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne_a)))
      let r := min (|z.re - b₀| / 2) (|z.re - a₀| / 2)
      have hgap_ν : ν (Ioo (z.re - r) (z.re + r)) = 0 := by
        refine measure_mono_null (t := (Icc b₀ a₀)ᶜ) (fun t ht hI ↦ ?_) hν_compl
        rcases not_and_or.mp hzre with h1 | h2
        · push Not at h1; linarith [ht.2, min_le_left (|z.re - b₀| / 2) (|z.re - a₀| / 2),
            abs_of_neg (sub_neg.mpr h1), hI.1]
        · push Not at h2; linarith [ht.1, min_le_right (|z.re - b₀| / 2) (|z.re - a₀| / 2),
            abs_of_pos (sub_pos.mpr h2), hI.2]
      have hmem_z : z.re ∈ Ioo (z.re - r) (z.re + r) := ⟨by linarith, by linarith⟩
      exact ((((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne_a))).neg).mul
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_borelTransform_of_gap hgap_ν hmem_z)))
    have hμ0 : ∀ c d : ℝ, c < d → Disjoint (Icc c d) (Icc b₀ a₀) → μ (Ioo c d) = 0 :=
      fun c d hcd hdisj ↦ measure_Ioo_eq_zero_of_continuousOn_im_zero hcd hμ_eq
        (Complex.continuous_im.continuousOn.comp (fun z hz ↦ ContinuousAt.continuousWithinAt <|
          if hzim : z.im = 0 then hG_cont z hzim (Set.disjoint_left.mp hdisj hz.1)
          else (hG_diff z (lt_of_le_of_ne hz.2.1 (Ne.symm hzim))).differentiableAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
              (lt_of_le_of_ne hz.2.1 (Ne.symm hzim))) |>.continuousAt) (mapsTo_univ _ _))
        fun u hu ↦ ⟨hG_cont (u : ℂ) (by simp)
          (Set.disjoint_left.mp hdisj ⟨hu.1.le, hu.2.le⟩), by
          dsimp only [G]
          rw [expHerglotz_def, ← borelTransform_phaseMeasure_eq hφm hφb (u : ℂ),
            borelTransform_real_eq_ofReal ν u, ← Complex.ofReal_exp,
            show -(((u : ℂ) - (a₀ : ℂ))⁻¹) * (Real.exp (borelTransform ν (u : ℂ)).re : ℂ) =
              ((-(u - a₀)⁻¹ * Real.exp (borelTransform ν (u : ℂ)).re : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_im]⟩
    refine measure_mono_null (t := (⋃ n : ℕ, Ioo (b₀ - ((n : ℝ) + 2)) (b₀ - ((n : ℝ) + 2)⁻¹)) ∪
        (⋃ n : ℕ, Ioo (a₀ + ((n : ℝ) + 2)⁻¹) (a₀ + ((n : ℝ) + 2)))) (fun x hx ↦ ?_)
      (measure_union_null (measure_iUnion_null fun n ↦ ?_) (measure_iUnion_null fun n ↦ ?_))
    · rcases not_and_or.mp (Set.mem_compl_iff _ _ |>.mp hx) with hlt | hgt
      · push Not at hlt; obtain ⟨n, hn⟩ := exists_nat_gt (max (b₀ - x) (b₀ - x)⁻¹)
        have h2 := (inv_lt_comm₀ (sub_pos.mpr hlt) (by positivity)).mp
          (by linarith [(max_lt_iff.mp hn).2] : (b₀ - x)⁻¹ < (n : ℝ) + 2)
        exact Or.inl (mem_iUnion.mpr ⟨n, by linarith [(max_lt_iff.mp hn).1], by linarith⟩)
      · push Not at hgt; obtain ⟨n, hn⟩ := exists_nat_gt (max (x - a₀) (x - a₀)⁻¹)
        have h2 := (inv_lt_comm₀ (sub_pos.mpr hgt) (by positivity)).mp
          (by linarith [(max_lt_iff.mp hn).2] : (x - a₀)⁻¹ < (n : ℝ) + 2)
        exact Or.inr (mem_iUnion.mpr ⟨n, by linarith, by linarith [(max_lt_iff.mp hn).1]⟩)
    · have := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)
      exact hμ0 _ _ (by linarith) (Set.disjoint_left.mpr fun _ h2 h3 ↦ by
        linarith [h2.2, h3.1, (by positivity : (0 : ℝ) < ((n : ℝ) + 2)⁻¹)])
    · have := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)
      exact hμ0 _ _ (by linarith) (Set.disjoint_left.mpr fun _ h2 h3 ↦ by
        linarith [h2.1, h3.2, (by positivity : (0 : ℝ) < ((n : ℝ) + 2)⁻¹)])
  refine ⟨μ, ⟨hμp, hsupp, hμ_eq⟩, fun μ' ⟨hμ'p, _, hμ'eq⟩ ↦ ?_⟩
  let _ := hμ'p
  exact ext_of_borelTransform fun z hz ↦ (hμ'eq z hz).trans (hμ_eq z hz).symm

/-! ### 2. Exponential Herglotz Representation and Converse Existence -/

private lemma measurable_reflectionlessPhase (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) :
    Measurable (reflectionlessPhase b₀ a₀ K a b ξ) := by
  classical
  have hopen : ∀ r : ℤ → ℝ, MeasurableSet {t : ℝ | ∃ k ∈ K, t ∈ Ioo (a k) (r k)} := fun r ↦ by
    rw [show {t : ℝ | ∃ k ∈ K, t ∈ Ioo (a k) (r k)} = ⋃ k ∈ K, Ioo (a k) (r k) by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]]
    exact (isOpen_biUnion fun _ _ ↦ isOpen_Ioo).measurableSet
  exact Measurable.ite measurableSet_Iio measurable_const <|
    Measurable.ite (measurableSet_Ioi (a := a₀)) measurable_const <|
      Measurable.ite (hopen b) (Measurable.ite (hopen ξ) measurable_const measurable_const)
        measurable_const

private lemma reflectionlessPhase_mem_Icc (b₀ a₀ : ℝ) (K : Set ℤ) (a b ξ : ℤ → ℝ) (t : ℝ) :
    reflectionlessPhase b₀ a₀ K a b ξ t ∈ Icc 0 Real.pi := by
  rw [reflectionlessPhase_def]
  split_ifs <;> refine ⟨by positivity, ?_⟩ <;> linarith [Real.pi_pos]

private lemma ae_tendsto_im_borelTransform_phaseMeasure {b₀ a₀ : ℝ} {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφb : ∀ t, φ t ∈ Icc 0 Real.pi) :
    ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun y : ℝ ↦ (borelTransform (phaseMeasure b₀ a₀ φ)
        ((E : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 ((Icc b₀ a₀).indicator φ E)) := by
  let ν := phaseMeasure b₀ a₀ φ
  have _ := isFiniteMeasure_phaseMeasure (b₀ := b₀) (a₀ := a₀) hφb
  have hrn_ν : ν.rnDeriv volume =ᵐ[volume]
      (Icc b₀ a₀).indicator (fun t ↦ ENNReal.ofReal (φ t / Real.pi)) := by
    rw [show ν = volume.withDensity ((Icc b₀ a₀).indicator fun t ↦ ENNReal.ofReal (φ t / Real.pi))
      from (withDensity_indicator measurableSet_Icc _).symm]
    exact Measure.rnDeriv_withDensity volume
      ((ENNReal.continuous_ofReal.measurable.comp (hφm.div_const Real.pi)).indicator
        measurableSet_Icc)
  filter_upwards [ae_tendsto_im_borelTransform_rnDeriv ν, hrn_ν] with E hEν hErn
  refine (by rwa [show Real.pi * (ν.rnDeriv volume E).toReal = (Icc b₀ a₀).indicator φ E by
    rw [hErn]; by_cases hEI : E ∈ Icc b₀ a₀
    · rw [indicator_of_mem hEI, indicator_of_mem hEI,
        ENNReal.toReal_ofReal (div_nonneg (hφb E).1 Real.pi_pos.le),
        mul_div_cancel₀ _ Real.pi_ne_zero]
    · simp [hEI]] at hEν)

private lemma tendsto_arg_of_re_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] {E : ℝ}
    (hcont : ContinuousAt (borelTransform μ) (E : ℂ)) (hre : (borelTransform μ (E : ℂ)).re < 0) :
    Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).arg)
      (𝓝[>] 0) (𝓝 Real.pi) :=
  (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre
    (by rw [im_borelTransform_eq]; simp)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.tendsto.comp (tendsto_add_I_mul_ofReal E))
      (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          exact (im_borelTransform_pos μ (by simpa using hy)).le))

private lemma tendsto_arg_of_re_pos {μ : Measure ℝ} [IsFiniteMeasure μ] {E : ℝ}
    (hcont : ContinuousAt (borelTransform μ) (E : ℂ)) (hre : 0 < (borelTransform μ (E : ℂ)).re) :
    Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).arg)
      (𝓝[>] 0) (𝓝 0) := by
  have harg0 : (borelTransform μ (E : ℂ)).arg = 0 :=
    Complex.arg_eq_zero_iff.mpr ⟨hre.le, by rw [im_borelTransform_eq]; simp⟩
  simpa [Function.comp_def, harg0] using
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).tendsto.comp
      (hcont.tendsto.comp (tendsto_add_I_mul_ofReal E))

private lemma tendsto_im_log_phaseMeasure {b₀ a₀ : ℝ} (hba : b₀ < a₀)
    {K : Set ℤ} {a b ξ : ℤ → ℝ} {E : ℝ} (hEa : E ≠ a₀)
    (hν_lim : Tendsto (fun y : ℝ ↦ (borelTransform
      (phaseMeasure b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ))
      ((E : ℂ) + Complex.I * (y : ℂ))).im)
      (𝓝[>] 0) (𝓝 ((Icc b₀ a₀).indicator (reflectionlessPhase b₀ a₀ K a b ξ) E))) :
    Tendsto (fun y : ℝ ↦
      (Complex.I * Real.pi - Complex.log (((E : ℂ) + Complex.I * (y : ℂ)) - a₀) +
        borelTransform (phaseMeasure b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ))
          ((E : ℂ) + Complex.I * (y : ℂ))).im)
      (𝓝[>] 0) (𝓝 (reflectionlessPhase b₀ a₀ K a b ξ E)) := by
  let φ := reflectionlessPhase b₀ a₀ K a b ξ
  have hz0 : Tendsto (fun y : ℝ ↦ ((E : ℂ) + Complex.I * (y : ℂ)) - (a₀ : ℂ))
      (𝓝[>] 0) (𝓝 ((E : ℂ) - (a₀ : ℂ))) :=
    (tendsto_add_I_mul_ofReal E).sub tendsto_const_nhds
  rcases lt_or_gt_of_ne hEa with hlt_a | hgt_a
  · have harg_a : Tendsto (fun y : ℝ ↦ (((E : ℂ) + Complex.I * (y : ℂ)) - (a₀ : ℂ)).arg)
        (𝓝[>] 0) (𝓝 Real.pi) :=
      (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (E : ℂ) - (a₀ : ℂ))
        (by simpa using sub_neg.mpr hlt_a) (by simp)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz0
          (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); simp [hy.le]))
    have hsum := ((tendsto_const_nhds (x := Real.pi)).sub harg_a).add hν_lim
    rw [show Real.pi - Real.pi + (Icc b₀ a₀).indicator φ E = φ E by
      rw [sub_self, zero_add]
      by_cases hEb : b₀ ≤ E
      · exact indicator_of_mem (⟨hEb, hlt_a.le⟩ : E ∈ Icc b₀ a₀) φ
      · rw [indicator_of_notMem (fun (h : E ∈ Icc b₀ a₀) ↦ hEb h.1)]
        simp [φ, reflectionlessPhase_def, not_le.mp hEb]] at hsum
    exact hsum.congr fun _ ↦ by simp [Complex.add_im, Complex.sub_im, Complex.log_im]
  · have h0 : ((E : ℂ) - (a₀ : ℂ)).arg = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨by simpa using (sub_pos.mpr hgt_a).le, by simp⟩
    have harg_a : Tendsto (fun y : ℝ ↦ (((E : ℂ) + Complex.I * (y : ℂ)) - (a₀ : ℂ)).arg)
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, h0] using (Complex.continuousAt_arg
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr hgt_a)))).tendsto.comp
        hz0
    have hsum := ((tendsto_const_nhds (x := Real.pi)).sub harg_a).add hν_lim
    rw [show Real.pi - 0 + (Icc b₀ a₀).indicator φ E = φ E by
      rw [sub_zero, indicator_of_notMem (fun (h : E ∈ Icc b₀ a₀) ↦ not_lt_of_ge h.2 hgt_a),
        add_zero]
      simp [φ, reflectionlessPhase_def, not_lt.mpr (hba.le.trans hgt_a.le), hgt_a]] at hsum
    exact hsum.congr fun _ ↦ by simp [Complex.add_im, Complex.sub_im, Complex.log_im]

private lemma reflectionlessPhase_of_gap_left {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hgap : ∀ k ∈ K, b₀ ≤ a k ∧ a k < b k ∧ b k ≤ a₀) {k : ℤ} (hk : k ∈ K) {t : ℝ}
    (ht : t ∈ Ioo (a k) (b k)) (htξ : t < ξ k) :
    reflectionlessPhase b₀ a₀ K a b ξ t = Real.pi := by
  have hn1 : ¬ t < b₀ := not_lt.mpr ((hgap k hk).1.trans ht.1.le)
  have hn2 : ¬ a₀ < t := not_lt.mpr (ht.2.le.trans (hgap k hk).2.2)
  have hex1 : ∃ j ∈ K, t ∈ Ioo (a j) (b j) := ⟨k, hk, ht⟩
  have hex2 : ∃ j ∈ K, t ∈ Ioo (a j) (ξ j) := ⟨k, hk, ht.1, htξ⟩
  simp only [reflectionlessPhase_def, hn1, hn2, hex1, hex2, ↓reduceIte]

private lemma reflectionlessPhase_of_gap_right {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hgap : ∀ k ∈ K, b₀ ≤ a k ∧ a k < b k ∧ b k ≤ a₀)
    (hdisj : K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k))
    (hξb : ∀ k ∈ K, ξ k ≤ b k) {k : ℤ} (hk : k ∈ K) {t : ℝ}
    (ht : t ∈ Ioo (a k) (b k)) (htξ : ¬ t < ξ k) :
    reflectionlessPhase b₀ a₀ K a b ξ t = 0 := by
  have hn1 : ¬ t < b₀ := not_lt.mpr ((hgap k hk).1.trans ht.1.le)
  have hn2 : ¬ a₀ < t := not_lt.mpr (ht.2.le.trans (hgap k hk).2.2)
  have hex1 : ∃ j ∈ K, t ∈ Ioo (a j) (b j) := ⟨k, hk, ht⟩
  have hn3 : ¬ ∃ j ∈ K, t ∈ Ioo (a j) (ξ j) := fun ⟨j, hj, htj⟩ ↦ htξ <| by
    obtain rfl : j = k := hdisj.eq hj hk
      (not_disjoint_iff.mpr ⟨t, ⟨htj.1, htj.2.trans_le (hξb j hj)⟩, ht⟩)
    exact htj.2
  simp only [reflectionlessPhase_def, hn1, hn2, hex1, hn3, ↓reduceIte]

private lemma reflectionlessPhase_of_mem_band {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ} {t : ℝ}
    (ht : t ∈ Icc b₀ a₀ \ ⋃ k ∈ K, Ioo (a k) (b k)) :
    reflectionlessPhase b₀ a₀ K a b ξ t = Real.pi / 2 := by
  have hn1 : ¬ t < b₀ := not_lt.mpr ht.1.1
  have hn2 : ¬ a₀ < t := not_lt.mpr ht.1.2
  have hn3 : ¬ ∃ k ∈ K, t ∈ Ioo (a k) (b k) := fun ⟨k, hk, htk⟩ ↦ ht.2 (mem_biUnion hk htk)
  simp only [reflectionlessPhase_def, hn1, hn2, hn3, ↓reduceIte]

private lemma re_borelTransform_exterior_sign {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b₀ a₀ E s : ℝ} (hμ : μ (Icc b₀ a₀)ᶜ = 0) (hs : s = 1 ∨ s = -1)
    {δ : ℝ} (hδ : 0 < δ) (hbd : ∀ t ∈ Icc b₀ a₀, δ ≤ s * (t - E)) :
    0 < s * (borelTransform μ (E : ℂ)).re := by
  have hIcc1 : μ (Icc b₀ a₀) = 1 := by
    have h := prob_compl_eq_one_sub (s := Icc b₀ a₀) measurableSet_Icc (μ := μ); rw [hμ] at h
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h.symm)
  have hre : s * (borelTransform μ (E : ℂ)).re = ∫ t : ℝ, (s * (t - E))⁻¹ ∂μ := by
    rw [borelTransform_def, show (fun t : ℝ ↦ (((t : ℂ) - (E : ℂ))⁻¹)) =
      fun t : ℝ ↦ (((t - E)⁻¹ : ℝ) : ℂ) by ext t; push_cast; rfl,
      integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, neg_one_mul, inv_neg])
  have hae := measure_eq_zero_iff_ae_notMem.mp hμ
  have hint : Integrable (fun t : ℝ ↦ (s * (t - E))⁻¹) μ := Integrable.of_bound (by fun_prop)
    δ⁻¹ <| hae.mono fun t ht ↦ by
      have hpos := hbd t (by_contra fun h ↦ ht h)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ.trans_le hpos))]
      exact inv_anti₀ hδ hpos
  rw [hre, integral_pos_iff_support_of_nonneg_ae (hae.mono fun t ht ↦
    inv_nonneg.mpr (hδ.le.trans (hbd t (by_contra fun h ↦ ht h)))) hint]
  exact lt_of_lt_of_le (hIcc1 ▸ zero_lt_one) (measure_mono fun t ht ↦ by
    change (s * (t - E))⁻¹ ≠ 0; exact inv_ne_zero (hδ.trans_le (hbd t ht)).ne')

/-- **Exponential Herglotz representation of a reflectionless measure**: if `μ` is
reflectionless on `S = [b₀, a₀] \ ⋃ k ∈ K, (a k, b k)` for pairwise disjoint open gaps
`(a k, b k) ⊆ [b₀, a₀]`, then `borelTransform μ` coincides on the open upper half-plane with
`expHerglotz b₀ a₀` evaluated at the canonical phase built from `dirichletZero μ (a k) (b k)`. -/
theorem borelTransform_eq_expHerglotz {μ : Measure ℝ} {b₀ a₀ : ℝ} (hba : b₀ < a₀)
    {K : Set ℤ} {a b : ℤ → ℝ}
    (hgap : ∀ k ∈ K, b₀ ≤ a k ∧ a k < b k ∧ b k ≤ a₀)
    (hdisj : K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k))
    (hμ : IsReflectionlessOn μ (Icc b₀ a₀ \ ⋃ k ∈ K, Ioo (a k) (b k)))
    {z : ℂ} (hz : 0 < z.im) :
    borelTransform μ z =
      expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b
        (fun k ↦ dirichletZero μ (a k) (b k))) z := by
  rcases hμ with ⟨hprob, hsupp, hrefl⟩; let _ := hprob
  let S : Set ℝ := Icc b₀ a₀ \ ⋃ k ∈ K, Ioo (a k) (b k)
  let ξ : ℤ → ℝ := fun k ↦ dirichletZero μ (a k) (b k)
  let φ : ℝ → ℝ := reflectionlessPhase b₀ a₀ K a b ξ
  have hφm := measurable_reflectionlessPhase b₀ a₀ K a b ξ
  have hφb := reflectionlessPhase_mem_Icc b₀ a₀ K a b ξ
  have hSm : MeasurableSet S :=
    measurableSet_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo).measurableSet
  have hμ_Icc : μ (Icc b₀ a₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Set.sdiff_subset) hsupp
  have hμ_gap : ∀ k ∈ K, μ (Ioo (a k) (b k)) = 0 := fun k hk ↦
    measure_mono_null (t := Sᶜ) (fun _ hx (hmem : _ ∈ S) ↦ hmem.2 (mem_biUnion hk hx)) hsupp
  have hae_arg : ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun y : ℝ ↦ (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).arg)
        (𝓝[>] 0) (𝓝 (φ E)) := by
    have hB_cnt : ({b₀, a₀} ∪ ⋃ k ∈ K, ({a k, ξ k, b k} : Set ℝ)).Countable :=
      ((Set.Finite.insert b₀ (Set.finite_singleton a₀)).countable).union
        ((Set.to_countable K).biUnion fun k _ ↦
          (Set.Finite.insert (a k)
            (Set.Finite.insert (ξ k) (Set.finite_singleton (b k)))).countable)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hB_cnt.measure_zero _),
      (ae_restrict_iff' hSm).mp hrefl, ae_tendsto_im_borelTransform_rnDeriv μ,
      ae_not_tendsto_borelTransform_zero μ] with E hEB hEre hEim hEne
    by_cases hlt : E < b₀
    · rw [show φ E = 0 by simp [φ, reflectionlessPhase_def, hlt]]
      refine tendsto_arg_of_re_pos (continuousAt_borelTransform_of_gap (a := E - 1) (b := b₀)
        (measure_mono_null (t := (Icc b₀ a₀)ᶜ)
          (fun _ hx (hxI : _ ∈ Icc b₀ a₀) ↦ by linarith [hx.2, hxI.1]) hμ_Icc)
        ⟨by linarith, hlt⟩) ?_
      simpa using re_borelTransform_exterior_sign hμ_Icc (Or.inl rfl)
        (sub_pos.mpr hlt) fun t ht ↦ by linarith [ht.1]
    · by_cases hgt : a₀ < E
      · rw [show φ E = Real.pi by simp [φ, reflectionlessPhase_def, hlt, hgt]]
        refine tendsto_arg_of_re_neg (continuousAt_borelTransform_of_gap (a := a₀) (b := E + 1)
          (measure_mono_null (t := (Icc b₀ a₀)ᶜ)
            (fun _ hx (hxI : _ ∈ Icc b₀ a₀) ↦ by linarith [hx.1, hxI.2]) hμ_Icc)
          ⟨hgt, by linarith⟩) ?_
        have hpos := re_borelTransform_exterior_sign hμ_Icc (Or.inr rfl)
          (sub_pos.mpr hgt) fun t ht ↦ by linarith [ht.2]
        linarith
      · by_cases hex : ∃ k ∈ K, E ∈ Ioo (a k) (b k)
        · obtain ⟨k, hk, hEk⟩ := hex
          have hcont := continuousAt_borelTransform_of_gap (hμ_gap k hk) hEk
          rcases lt_or_gt_of_ne (fun h : E = ξ k ↦
              hEB (Or.inr (mem_biUnion hk (by simp [h])))) with hlt_ξ | hgt_ξ
          · rw [show φ E = Real.pi from reflectionlessPhase_of_gap_left hgap hk hEk hlt_ξ]
            exact tendsto_arg_of_re_neg hcont
              (re_borelTransform_neg_of_lt_dirichletZero μ (hμ_gap k hk) ⟨hEk.1, hlt_ξ⟩)
          · rw [show φ E = 0 from reflectionlessPhase_of_gap_right hgap hdisj
              (fun j hj ↦ (dirichletZero_mem_Icc μ (hgap j hj).2.1).2) hk hEk hgt_ξ.not_gt]
            exact tendsto_arg_of_re_pos hcont
              (re_borelTransform_pos_of_gt_dirichletZero μ ⟨hgt_ξ, hEk.2⟩)
        · have hES : E ∈ S := ⟨⟨not_lt.mp hlt, not_lt.mp hgt⟩, fun h ↦
            hex (by rcases mem_iUnion₂.mp h with ⟨k, hk, hEk⟩; exact ⟨k, hk, hEk⟩)⟩
          rw [show φ E = Real.pi / 2 from reflectionlessPhase_of_mem_band hES]
          have hF_lim : Tendsto (fun y : ℝ ↦ borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ)))
              (𝓝[>] 0) (𝓝 (Complex.I * ((Real.pi * (μ.rnDeriv volume E).toReal : ℝ) : ℂ))) := by
            have hsum := ((Complex.continuous_ofReal.tendsto 0).comp (hEre hES)).add
              (((Complex.continuous_ofReal.tendsto _).comp hEim).mul_const Complex.I)
            rw [Complex.ofReal_zero, zero_add, mul_comm] at hsum
            exact hsum.congr fun _ ↦ Complex.re_add_im _
          have hw_pos : 0 < Real.pi * (μ.rnDeriv volume E).toReal :=
            lt_of_le_of_ne (by positivity) (Ne.symm fun h0 ↦ hEne (by simpa [h0] using hF_lim))
          have hcomp := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
            (Or.inr (by simpa using hw_pos.ne')))).tendsto.comp hF_lim
          rwa [mul_comm Complex.I, Complex.arg_real_mul _ hw_pos, Complex.arg_I] at hcomp
  let ν := phaseMeasure b₀ a₀ φ
  have _ := isFiniteMeasure_phaseMeasure (b₀ := b₀) (a₀ := a₀) hφb
  let W : ℂ → ℂ := fun w ↦ Complex.I * Real.pi - Complex.log (w - (a₀ : ℂ)) + borelTransform ν w
  let D : ℂ → ℂ := fun w ↦ Complex.log (borelTransform μ w) - W w
  have hD_diff : DifferentiableOn ℂ D UpperHalfPlane.upperHalfPlaneSet := fun w (hw : 0 < w.im) ↦
    ((differentiableOn_borelTransform_upperHalfPlane μ w hw |>.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)).clog
        (Complex.mem_slitPlane_iff.mpr (Or.inr (im_borelTransform_pos μ hw).ne')) |>.sub
      (((differentiableAt_const _).sub ((differentiableAt_id.sub_const (a₀ : ℂ)).clog
          (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hw.ne'))))).add
        (differentiableOn_borelTransform_upperHalfPlane ν w hw |>.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)))).differentiableWithinAt
  have hD_bdd : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, |(D w).im| ≤ Real.pi :=
    fun w (hw : 0 < w.im) ↦ by
      have hpos := im_borelTransform_pos μ hw
      have harg0 : 0 < (borelTransform μ w).arg := lt_of_le_of_ne
        (Complex.arg_nonneg_iff.mpr hpos.le)
        (Ne.symm fun h0 ↦ hpos.ne' (Complex.arg_eq_zero_iff.mp h0).2)
      have harg_pi := Complex.arg_lt_pi_iff.mpr (Or.inr hpos.ne')
      have hW : 0 < (W w).im ∧ (W w).im < Real.pi := im_log_expHerglotz_mem_Ioo hba hφb hw
      rw [show (D w).im = (borelTransform μ w).arg - (W w).im by
        simp [D, Complex.sub_im, Complex.log_im], abs_le]
      exact ⟨by linarith, by linarith⟩
  have hD_ae : ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun y : ℝ ↦ (D ((E : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hae_arg, ae_tendsto_im_borelTransform_phaseMeasure hφm hφb,
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton a₀)] with E hEarg hν_lim hEa
    have hsub := hEarg.sub (tendsto_im_log_phaseMeasure hba hEa hν_lim); rw [sub_self] at hsub
    exact hsub.congr fun _ ↦ by simp [D, W, ν, φ, Complex.sub_im, Complex.log_im]
  obtain ⟨c, hc⟩ := eq_const_of_diff_upperHalfPlane_im_zero hD_diff
    (im_eq_zero_of_bdd_ae_tendsto_zero hD_diff hD_bdd hD_ae)
  have hexp_eq : ∀ w : ℂ, 0 < w.im →
      borelTransform μ w = Complex.exp (c : ℂ) * expHerglotz b₀ a₀ φ w := fun w hw ↦ by
    have hcw := hc w hw
    have h1 := congrArg Complex.exp (show Complex.log (borelTransform μ w) = (c : ℂ) + W w by
      dsimp only [D] at hcw; linear_combination hcw)
    rwa [Complex.exp_log (borelTransform_ne_zero μ hw), Complex.exp_add,
      ← expHerglotz_eq_exp_log hφm hφb (fun h ↦ hw.ne' (by simpa using congrArg Complex.im h))]
      at h1
  have heq_c : (-1 : ℂ) = Complex.exp (c : ℂ) * (-1) := tendsto_nhds_unique
    (tendsto_mul_borelTransform_atTop_im μ)
    (((tendsto_mul_expHerglotz_atTop_im (b₀ := b₀) (a₀ := a₀) hφm hφb).const_mul
      (Complex.exp (c : ℂ))).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [hexp_eq _ (by simpa using hy)]; ring))
  rw [hexp_eq z hz, show Complex.exp (c : ℂ) = 1 by linear_combination heq_c, one_mul]

/-- **Converse existence of reflectionless measures from Dirichlet data**: given `b₀ < a₀`,
pairwise disjoint open gaps `(a k, b k) ⊆ [b₀, a₀]` (`k ∈ K`), and Dirichlet parameters
`ξ k ∈ [a k, b k]`, there exists a unique probability measure `μ` supported on `[b₀, a₀]` whose
Borel transform is `expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ)`; moreover `μ` is
reflectionless on `S = [b₀, a₀] \ ⋃ k ∈ K, (a k, b k)` and satisfies
`dirichletZero μ (a k) (b k) = ξ k` for every `k ∈ K`. -/
theorem exists_reflectionless_of_dirichletData {b₀ a₀ : ℝ} (hba : b₀ < a₀)
    {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hgap : ∀ k ∈ K, b₀ ≤ a k ∧ a k < b k ∧ b k ≤ a₀)
    (hdisj : K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k))
    (hξ : ∀ k ∈ K, ξ k ∈ Icc (a k) (b k)) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc b₀ a₀)ᶜ = 0 ∧
      (∀ z : ℂ, 0 < z.im →
        borelTransform μ z = expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ) z) ∧
      IsReflectionlessOn μ (Icc b₀ a₀ \ ⋃ k ∈ K, Ioo (a k) (b k)) ∧
      ∀ k ∈ K, dirichletZero μ (a k) (b k) = ξ k := by
  let φ := reflectionlessPhase b₀ a₀ K a b ξ
  have hφm := measurable_reflectionlessPhase b₀ a₀ K a b ξ
  have hφb := reflectionlessPhase_mem_Icc b₀ a₀ K a b ξ
  obtain ⟨μ, ⟨hμp, hμIcc, hμeq⟩, hμuniq⟩ := exists_reflectionless_of_phase hba hφm hφb
  let _ := hμp
  let S : Set ℝ := Icc b₀ a₀ \ ⋃ k ∈ K, Ioo (a k) (b k)
  let ν := phaseMeasure b₀ a₀ φ
  have _ := isFiniteMeasure_phaseMeasure (b₀ := b₀) (a₀ := a₀) hφb
  have hgap_props : ∀ k ∈ K, μ (Ioo (a k) (b k)) = 0 ∧ dirichletZero μ (a k) (b k) = ξ k := by
    intro k hk
    let νk := ν.restrict (Ioo (a k) (b k))ᶜ
    let Hk : ℂ → ℂ := fun z ↦
      -((z - (a₀ : ℂ))⁻¹) * ((z - (ξ k : ℂ)) / (z - (a k : ℂ))) *
        Complex.exp (borelTransform νk z)
    have hνk_gap : νk (Ioo (a k) (b k)) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_compl_self, measure_empty]
    have hμ_Hk : ∀ z : ℂ, 0 < z.im → borelTransform μ z = Hk z := fun z hz ↦ by
      have hsplit : borelTransform ν z =
          (∫ t in Ioo (a k) (b k), ((t : ℂ) - z)⁻¹ ∂ν) + borelTransform νk z := by
        rw [borelTransform_def, borelTransform_def, ← integral_add_compl measurableSet_Ioo
          ((MeasureTheory.integrable_resolvent_of_im_ne_zero (μ := ν) hz.ne').congr
            (ae_of_all _ fun t ↦ by simp [resolvent, Ring.inverse_eq_inv']))]
      have hgap_int : ∫ t in Ioo (a k) (b k), ((t : ℂ) - z)⁻¹ ∂ν =
          Complex.log (z - (ξ k : ℂ)) - Complex.log (z - (a k : ℂ)) := by
        have hI : Ioo (a k) (b k) ∩ Icc b₀ a₀ = Ioo (a k) (b k) :=
          inter_eq_left.mpr fun _ ht ↦ ⟨(hgap k hk).1.trans ht.1.le, ht.2.le.trans (hgap k hk).2.2⟩
        rw [show ∫ t in Ioo (a k) (b k), ((t : ℂ) - z)⁻¹ ∂ν =
            ∫ t in Ioo (a k) (ξ k), ((t : ℂ) - z)⁻¹ by
          dsimp only [ν, phaseMeasure]
          rw [restrict_withDensity measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo, hI,
            integral_withDensity_eq_integral_toReal_smul (by fun_prop)
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
            ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          by_cases ht : t ∈ Ioo (a k) (b k)
          · rw [indicator_of_mem ht]
            by_cases htξ : t ∈ Ioo (a k) (ξ k)
            · rw [indicator_of_mem htξ,
                show φ t = Real.pi from reflectionlessPhase_of_gap_left hgap hk ht htξ.2,
                div_self Real.pi_ne_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
            · rw [indicator_of_notMem htξ,
                show φ t = 0 from reflectionlessPhase_of_gap_right hgap hdisj
                  (fun j hj ↦ (hξ j hj).2) hk ht (fun hlt ↦ htξ ⟨ht.1, hlt⟩),
                zero_div, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
          · rw [indicator_of_notMem ht,
              indicator_of_notMem (fun h ↦ ht (Ioo_subset_Ioo_right (hξ k hk).2 h))],
          setIntegral_Ioo_inv_sub_eq_log_sub (hξ k hk).1 hz]
      have hzak : z - (a k : ℂ) ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
      have hzξk : z - (ξ k : ℂ) ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
      rw [hμeq z hz, expHerglotz_def, ← borelTransform_phaseMeasure_eq hφm hφb z]
      change -((z - (a₀ : ℂ))⁻¹) * Complex.exp (borelTransform ν z) = Hk z
      rw [hsplit, hgap_int, Complex.exp_add, Complex.exp_sub, Complex.exp_log hzξk,
        Complex.exp_log hzak]; dsimp only [Hk]; ring
    have hHk_cont : ∀ x ∈ Ioo (a k) (b k), ContinuousAt Hk (x : ℂ) := fun x hx ↦
      (((((continuousAt_id.sub continuousAt_const).inv₀
          (sub_ne_zero.mpr (Complex.ofReal_injective.ne
            (hx.2.trans_le (hgap k hk).2.2).ne))).neg).mul
        ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.mpr (Complex.ofReal_injective.ne hx.1.ne')))).mul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_borelTransform_of_gap hνk_gap hx)))
    have hHk_real : ∀ x ∈ Ioo (a k) (b k),
        Hk (x : ℂ) = ((-(x - a₀)⁻¹ * ((x - ξ k) / (x - a k)) *
          Real.exp (borelTransform νk (x : ℂ)).re : ℝ) : ℂ) := fun x _ ↦ by
      dsimp only [Hk]; conv_lhs => rw [borelTransform_real_eq_ofReal νk x, ← Complex.ofReal_exp]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv,
        Complex.ofReal_neg]
    have hμ_sub : ∀ c d : ℝ, a k < c → c < d → d < b k → μ (Ioo c d) = 0 := fun c d hac hcd hdb ↦
      measure_Ioo_eq_zero_of_continuousOn_im_zero hcd hμ_Hk
        (Complex.continuous_im.continuousOn.comp (fun z hz ↦ ContinuousAt.continuousWithinAt <| by
          by_cases hzim : z.im = 0
          · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hzim])]
            exact hHk_cont z.re ⟨hac.trans_le hz.1.1, hz.1.2.trans_lt hdb⟩
          · have hzpos : 0 < z.im := lt_of_le_of_ne hz.2.1 (Ne.symm hzim)
            exact (((((continuousAt_id.sub continuousAt_const).inv₀
                (fun h ↦ hzpos.ne' (by simpa using congrArg Complex.im h))).neg).mul
              ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
                (fun h ↦ hzpos.ne' (by simpa using congrArg Complex.im h)))).mul
              (Complex.continuous_exp.continuousAt.comp
                (continuousAt_borelTransform_upperHalfPlane νk hzpos))))
          (mapsTo_univ _ _))
        fun x hx ↦ ⟨hHk_cont x ⟨hac.trans hx.1, hx.2.trans hdb⟩, by
          rw [hHk_real x ⟨hac.trans hx.1, hx.2.trans hdb⟩, Complex.ofReal_im]⟩
    have hμ_gap0 : μ (Ioo (a k) (b k)) = 0 := by
      let δ := (b k - a k) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith [(hgap k hk).2.1]
      refine measure_mono_null (t := ⋃ n : ℕ, Ioo (a k + δ / ((n : ℝ) + 1))
        (b k - δ / ((n : ℝ) + 1))) (fun x hx ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
      · let m := min (x - a k) (b k - x)
        have hm : 0 < m := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
        obtain ⟨n, hn⟩ := exists_nat_gt (δ / m)
        have hlt : δ / ((n : ℝ) + 1) < m := (div_lt_iff₀ (by positivity)).mpr
          (by nlinarith [(div_lt_iff₀ hm).mp hn])
        exact mem_iUnion.mpr ⟨n, by linarith [min_le_left (x - a k) (b k - x)],
          by linarith [min_le_right (x - a k) (b k - x)]⟩
      · have hle : δ / ((n : ℝ) + 1) ≤ δ :=
          div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hpos : 0 < δ / ((n : ℝ) + 1) := by positivity
        exact hμ_sub _ _ (by linarith) (by dsimp [δ] at hle ⊢; linarith [(hgap k hk).2.1])
          (by linarith)
    have hre_on_gap : ∀ x ∈ Ioo (a k) (b k),
        (borelTransform μ (x : ℂ)).re =
          -(x - a₀)⁻¹ * ((x - ξ k) / (x - a k)) * Real.exp (borelTransform νk (x : ℂ)).re := by
      intro x hx
      have heq := congrArg Complex.re (tendsto_nhds_unique
        ((continuousAt_borelTransform_of_gap hμ_gap0 hx).tendsto.comp (tendsto_add_I_mul_ofReal x))
        (((hHk_cont x hx).tendsto.comp (tendsto_add_I_mul_ofReal x)).congr' (by
          filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
          exact (hμ_Hk _ (by simpa using hη)).symm)))
      rwa [hHk_real x hx, Complex.ofReal_re] at heq
    refine ⟨hμ_gap0, ?_⟩
    rcases eq_or_lt_of_le (hξ k hk).1 with hξa | hξa
    · rw [← hξa, dirichletZero_def,
        show {x ∈ Ioo (a k) (b k) | (borelTransform μ (x : ℂ)).re ≤ 0} = ∅ by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
          intro hx; rw [hre_on_gap x hx, ← hξa, div_self (sub_ne_zero.mpr hx.1.ne'), mul_one]
          exact mul_pos (neg_pos.mpr (inv_lt_zero.mpr (sub_neg.mpr
            (hx.2.trans_le (hgap k hk).2.2)))) (Real.exp_pos _),
        union_empty, csSup_singleton]
    · rcases eq_or_lt_of_le (hξ k hk).2 with hξb | hξb
      · rw [hξb, dirichletZero_def,
          show {x ∈ Ioo (a k) (b k) | (borelTransform μ (x : ℂ)).re ≤ 0} = Ioo (a k) (b k) by
            ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]; intro hx
            rw [hre_on_gap x hx, hξb]
            exact mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg
              (neg_pos.mpr (inv_lt_zero.mpr (sub_neg.mpr (hx.2.trans_le (hgap k hk).2.2))))
              (div_neg_of_neg_of_pos (sub_neg.mpr hx.2) (sub_pos.mpr hx.1))).le (Real.exp_pos _).le]
        have hbdd : BddAbove ({a k} ∪ Ioo (a k) (b k)) :=
          ⟨b k, fun _ hx ↦ hx.elim (fun h ↦ h ▸ (hgap k hk).2.1.le) fun hxI ↦ hxI.2.le⟩
        refine le_antisymm (csSup_le ⟨a k, Or.inl rfl⟩
          fun _ hx ↦ hx.elim (fun h ↦ h ▸ (hgap k hk).2.1.le) fun hxI ↦ hxI.2.le)
          (le_of_forall_lt fun c hc ↦ ?_)
        refine lt_of_lt_of_le (b := max ((a k + b k) / 2) ((c + b k) / 2))
          (by linarith [le_max_right ((a k + b k) / 2) ((c + b k) / 2)])
          (le_csSup hbdd (Or.inr
            ⟨by linarith [(hgap k hk).2.1, le_max_left ((a k + b k) / 2) ((c + b k) / 2)],
              max_lt (by linarith [(hgap k hk).2.1]) (by linarith)⟩))
      · rw [dirichletZero_eq_iff_re_eq_zero μ hμ_gap0 ⟨hξa, hξb⟩,
          hre_on_gap (ξ k) ⟨hξa, hξb⟩, sub_self, zero_div, mul_zero, zero_mul]
  have hμ_S : μ Sᶜ = 0 := measure_mono_null
    (t := (Icc b₀ a₀)ᶜ ∪ ⋃ k ∈ K, Ioo (a k) (b k))
    (fun x hx ↦ by_cases (fun hxI : x ∈ Icc b₀ a₀ ↦ Or.inr (by_contra fun h ↦ hx ⟨hxI, h⟩)) Or.inl)
    (measure_union_null hμIcc
      ((measure_biUnion_null_iff (Set.to_countable K)).mpr fun k hk ↦ (hgap_props k hk).1))
  have hrefl : IsReflectionlessOn μ S := by
    refine ⟨hμp, hμ_S, ?_⟩
    rw [ae_restrict_iff'
      (measurableSet_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo).measurableSet)]
    filter_upwards [ae_tendsto_im_borelTransform_phaseMeasure hφm hφb,
      ae_tendsto_im_borelTransform_rnDeriv μ,
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton a₀)] with E hν_lim hμ_im_lim hEa hES
    let W : ℂ → ℂ := fun w ↦ Complex.I * Real.pi - Complex.log (w - (a₀ : ℂ)) + borelTransform ν w
    have hW_im : Tendsto (fun y : ℝ ↦ (W ((E : ℂ) + Complex.I * (y : ℂ))).im)
        (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
      simpa [W, ν, φ, reflectionlessPhase_of_mem_band hES] using
        tendsto_im_log_phaseMeasure hba hEa hν_lim
    have hcot_lim : Tendsto (fun y : ℝ ↦
        Real.cos (W ((E : ℂ) + Complex.I * (y : ℂ))).im /
          Real.sin (W ((E : ℂ) + Complex.I * (y : ℂ))).im) (𝓝[>] 0) (𝓝 0) := by
      have hcos : Tendsto (fun y : ℝ ↦ Real.cos (W ((E : ℂ) + Complex.I * (y : ℂ))).im)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.cos_pi_div_two] using
          (Real.continuous_cos.tendsto (Real.pi / 2)).comp hW_im
      have hsin : Tendsto (fun y : ℝ ↦ Real.sin (W ((E : ℂ) + Complex.I * (y : ℂ))).im)
          (𝓝[>] 0) (𝓝 1) := by
        simpa [Function.comp_def, Real.sin_pi_div_two] using
          (Real.continuous_sin.tendsto (Real.pi / 2)).comp hW_im
      simpa [Pi.div_def] using hcos.div hsin one_ne_zero
    refine (by simpa using hμ_im_lim.mul hcot_lim : Tendsto (fun y : ℝ ↦
      (borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ))).im *
        (Real.cos (W ((E : ℂ) + Complex.I * (y : ℂ))).im /
          Real.sin (W ((E : ℂ) + Complex.I * (y : ℂ))).im)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    let w : ℂ := (E : ℂ) + Complex.I * (y : ℂ)
    have hw_im : 0 < w.im := by dsimp [w]; simpa using hy
    have hWb : 0 < (W w).im ∧ (W w).im < Real.pi := im_log_expHerglotz_mem_Ioo hba hφb hw_im
    have hFw : borelTransform μ w = Complex.exp (W w) := (hμeq w hw_im).trans
      (expHerglotz_eq_exp_log hφm hφb fun h ↦ hw_im.ne' (by simpa using congrArg Complex.im h))
    change (borelTransform μ w).im * (Real.cos (W w).im / Real.sin (W w).im) =
      (borelTransform μ w).re
    rw [hFw, Complex.exp_im, Complex.exp_re]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hWb.1 hWb.2).ne']
  exact ⟨μ, ⟨hμp, hμIcc, hμeq, hrefl, fun k hk ↦ (hgap_props k hk).2⟩,
    fun μ' ⟨hμ'p, hμ'Icc, hμ'eq, _, _⟩ ↦ hμuniq μ' ⟨hμ'p, hμ'Icc, hμ'eq⟩⟩

/-! ### 3. Weak Convergence and Concrete Reflectionless / Non-Reflectionless Witnesses -/

/-- **Weak convergence from pointwise Borel transform convergence**: if probability measures `μs n`
and `μ` are supported on `[b₀, a₀]` and `borelTransform (μs n) z → borelTransform μ z` on the open
upper half-plane, then `∫ E, f E ∂(μs n) → ∫ E, f E ∂μ` for every continuous `f : ℝ → ℝ`. -/
theorem tendsto_integral_of_tendsto_borelTransform {b₀ a₀ : ℝ}
    {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp_n : ∀ n, μs n (Icc b₀ a₀)ᶜ = 0) (hsupp : μ (Icc b₀ a₀)ᶜ = 0)
    (hconv : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun n ↦ borelTransform (μs n) z) atTop (𝓝 (borelTransform μ z)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ ∫ E, f E ∂(μs n)) atTop (𝓝 (∫ E, f E ∂μ)) := by
  by_cases hba : b₀ ≤ a₀
  · let P : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨μs n, inferInstance⟩
    let P₀ : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
    have hweak : Tendsto P atTop (𝓝 P₀) := by
      rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
      exact fun z hz ↦ (hconv z hz).congr
        (fun _ ↦ by simp [P, borelTransform_eq_resolventTransform]) |>.trans
          (by simp [P₀, borelTransform_eq_resolventTransform])
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    let g : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ f (Set.projIcc b₀ a₀ hba x))
        (hf.comp (continuous_subtype_val.comp continuous_projIcc)) M
        fun x ↦ hM _ (Set.projIcc b₀ a₀ hba x).2
    have heq_int : ∀ (ρ : Measure ℝ), ρ (Icc b₀ a₀)ᶜ = 0 → ∫ E, g E ∂ρ = ∫ E, f E ∂ρ :=
      fun ρ hρ ↦ integral_congr_ae <| (measure_eq_zero_iff_ae_notMem.mp hρ).mono fun E hE ↦ by
        simp [g, Set.projIcc_of_mem hba (by_contra fun h ↦ hE h)]
    simpa only [P, P₀, ProbabilityMeasure.coe_mk, heq_int (μs _) (hsupp_n _), heq_int μ hsupp] using
      MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g
  · rw [Icc_eq_empty_of_lt (not_le.mp hba), compl_empty] at hsupp
    exact absurd ((measure_univ (μ := μ)).symm.trans hsupp) one_ne_zero

/-- The symmetric arcsine measure on `[-1, 1]`, realized as the unique gap-free reflectionless
probability measure on `[-1, 1]`. -/
def arcsineMeasure : Measure ℝ :=
  Classical.choose (exists_reflectionless_of_dirichletData (b₀ := -1) (a₀ := 1) (by norm_num)
    (K := (∅ : Set ℤ)) (a := fun _ ↦ 0) (b := fun _ ↦ 0) (ξ := fun _ ↦ 0)
    (by simp) (by simp) (by simp)).exists

/-- Definitional characterization of `arcsineMeasure`. -/
theorem arcsineMeasure_def :
    arcsineMeasure =
      Classical.choose (exists_reflectionless_of_dirichletData (b₀ := -1) (a₀ := 1) (by norm_num)
        (K := (∅ : Set ℤ)) (a := fun _ ↦ 0) (b := fun _ ↦ 0) (ξ := fun _ ↦ 0)
        (by simp) (by simp) (by simp)).exists := rfl

/-- **Positive witness**: `arcsineMeasure` is reflectionless on `[-1, 1]`. -/
theorem isReflectionlessOn_arcsineMeasure :
    IsReflectionlessOn arcsineMeasure (Icc (-1 : ℝ) 1) := by
  have hspec := Classical.choose_spec
    (exists_reflectionless_of_dirichletData (b₀ := -1) (a₀ := 1) (by norm_num)
      (K := (∅ : Set ℤ)) (a := fun _ ↦ 0) (b := fun _ ↦ 0) (ξ := fun _ ↦ 0)
      (by simp) (by simp) (by simp)).exists
  simpa [arcsineMeasure_def] using hspec.2.2.2.1

/-- Explicit algebraic formula for the Borel transform of `arcsineMeasure` on the open upper
half-plane: `borelTransform arcsineMeasure z = -(√(z + 1) * √(z - 1))⁻¹`. -/
theorem borelTransform_arcsineMeasure_eq {z : ℂ} (hz : 0 < z.im) :
    borelTransform arcsineMeasure z =
      -(Complex.exp (Complex.log (z + 1) / 2) * Complex.exp (Complex.log (z - 1) / 2))⁻¹ := by
  have hspec := Classical.choose_spec
    (exists_reflectionless_of_dirichletData (b₀ := -1) (a₀ := 1) (by norm_num)
      (K := (∅ : Set ℤ)) (a := fun _ ↦ 0) (b := fun _ ↦ 0) (ξ := fun _ ↦ 0)
      (by simp) (by simp) (by simp)).exists
  rw [arcsineMeasure_def, hspec.2.2.1 z hz, expHerglotz_def]
  have hint_eq : ∫ t in Icc (-1 : ℝ) 1,
      ((reflectionlessPhase (-1) 1 ∅ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t : ℂ) / (Real.pi : ℂ)) *
        ((t : ℂ) - z)⁻¹ =
      (2 : ℂ)⁻¹ * (Complex.log (z - 1) - Complex.log (z + 1)) := by
    have hlog_int := setIntegral_Ioo_inv_sub_eq_log_sub (a := -1) (b := 1) (by norm_num) hz
    simp only [Complex.ofReal_one, Complex.ofReal_neg, sub_neg_eq_add] at hlog_int
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo, ← hlog_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [reflectionlessPhase_empty, not_lt.mpr ht.1.le, not_lt.mpr ht.2.le, ↓reduceIte,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  let s1 := Complex.exp (Complex.log (z - 1) / 2)
  let s2 := Complex.exp (Complex.log (z + 1) / 2)
  have hinv : (z - 1)⁻¹ = (s1 * s1)⁻¹ := by
    congr 1; dsimp [s1]
    rw [← Complex.exp_add, add_halves,
      Complex.exp_log (fun h ↦ hz.ne' (by simpa using congrArg Complex.im h))]
  rw [hint_eq, show (2 : ℂ)⁻¹ * (Complex.log (z - 1) - Complex.log (z + 1)) =
      Complex.log (z - 1) / 2 - Complex.log (z + 1) / 2 by ring,
    Complex.exp_sub, Complex.ofReal_one, hinv]
  change -((s1 * s1)⁻¹) * (s1 / s2) = -(s2 * s1)⁻¹
  have hs1 : s1 ≠ 0 := Complex.exp_ne_zero _
  have hs2 : s2 ≠ 0 := Complex.exp_ne_zero _
  field_simp [hs1, hs2]

/-- **Negative witness**: the Dirac point mass `Measure.dirac 0` is a probability measure supported
on `[-1, 1]` that is **not** reflectionless on `[-1, 1]`. -/
theorem not_isReflectionlessOn_dirac_zero :
    ¬ IsReflectionlessOn (Measure.dirac (0 : ℝ)) (Icc (-1 : ℝ) 1) := by
  rintro ⟨_, _, hae⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆
      {E : ℝ | ¬ (E ∈ Icc (-1 : ℝ) 1 →
        Tendsto (fun y : ℝ ↦ (borelTransform (Measure.dirac (0 : ℝ))
          ((E : ℂ) + Complex.I * (y : ℂ))).re) (𝓝[>] 0) (𝓝 0))} := fun E hE hok ↦ by
    have hcont : ContinuousAt (fun y : ℝ ↦ -E / (E ^ 2 + y ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) (by positivity [hE.1])
    have hval : -E / (E ^ 2 + (0 : ℝ) ^ 2) = -E⁻¹ := by
      have hE0 : E ≠ 0 := hE.1.ne'; field_simp [hE0]; ring
    have hlimE : Tendsto (fun y : ℝ ↦ (borelTransform (Measure.dirac (0 : ℝ))
        ((E : ℂ) + Complex.I * (y : ℂ))).re) (𝓝[>] 0) (𝓝 (-E⁻¹)) := by
      refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr fun y ↦ ?_
      rw [borelTransform_def, integral_dirac, Complex.ofReal_zero, zero_sub, inv_neg,
        Complex.neg_re, Complex.inv_re,
        show Complex.normSq ((E : ℂ) + Complex.I * (y : ℂ)) = E ^ 2 + y ^ 2 by
          rw [Complex.normSq_apply]; simp; ring]
      simp [neg_div]
    exact (neg_ne_zero.mpr (inv_ne_zero hE.1.ne'))
      (tendsto_nhds_unique (hok ⟨by linarith [hE.1], hE.2.le⟩) hlimE).symm
  have hnull := measure_mono_null hsub (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hae))
  rw [Real.volume_Ioo] at hnull; norm_num at hnull

private lemma measurable_reflectionlessPhase_of_set (b₀ a₀ : ℝ) (S : Set ℤ) (a b ξ : ℤ → ℝ) :
    Measurable (reflectionlessPhase b₀ a₀ S a b ξ) := by
  classical
  have hopen : ∀ r : ℤ → ℝ, MeasurableSet {t : ℝ | ∃ k ∈ S, t ∈ Ioo (a k) (r k)} := fun r ↦ by
    rw [show {t : ℝ | ∃ k ∈ S, t ∈ Ioo (a k) (r k)} = ⋃ k ∈ S, Ioo (a k) (r k) by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]]
    exact (isOpen_biUnion fun _ _ ↦ isOpen_Ioo).measurableSet
  exact Measurable.ite measurableSet_Iio measurable_const <|
    Measurable.ite (measurableSet_Ioi (a := a₀)) measurable_const <|
      Measurable.ite (hopen b) (Measurable.ite (hopen ξ) measurable_const measurable_const)
        measurable_const

/-- Along any finite exhaustion `J n ↑ K`, the finite-gap canonical phases
`reflectionlessPhase b₀ a₀ (J n) a b ξ` converge pointwise everywhere to
`reflectionlessPhase b₀ a₀ K a b ξ`. -/
lemma tendsto_reflectionlessPhase_of_exhaustion {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hdisj : K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k))
    (hξ_le : ∀ k ∈ K, ξ k ≤ b k)
    {J : ℕ → Finset ℤ} (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K)
    (hJ_ev : ∀ k ∈ K, ∀ᶠ n in atTop, k ∈ J n) (t : ℝ) :
    Tendsto (fun n ↦ reflectionlessPhase b₀ a₀ (J n : Set ℤ) a b ξ t) atTop
      (𝓝 (reflectionlessPhase b₀ a₀ K a b ξ t)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hlt : t < b₀
  · exact Eventually.of_forall fun _ ↦ by simp [reflectionlessPhase_def, hlt]
  by_cases hgt : a₀ < t
  · exact Eventually.of_forall fun _ ↦ by simp [reflectionlessPhase_def, hlt, hgt]
  by_cases hex : ∃ k ∈ K, t ∈ Ioo (a k) (b k)
  · obtain ⟨k, hkK, htk⟩ := hex
    filter_upwards [hJ_ev k hkK] with n hkn
    have hexN : ∃ j ∈ (J n : Set ℤ), t ∈ Ioo (a j) (b j) := ⟨k, hkn, htk⟩
    have hexK : ∃ j ∈ K, t ∈ Ioo (a j) (b j) := ⟨k, hkK, htk⟩
    have hξ_iff : (∃ j ∈ (J n : Set ℤ), t ∈ Ioo (a j) (ξ j)) ↔
        (∃ j ∈ K, t ∈ Ioo (a j) (ξ j)) :=
      ⟨fun ⟨j, hj, htj⟩ ↦ ⟨j, hJ_sub n hj, htj⟩, fun ⟨j, hjK, htj⟩ ↦ by
        have hjk : j = k := by
          by_contra hne'
          exact Set.disjoint_left.mp (hdisj hjK hkK hne')
            ⟨htj.1, htj.2.trans_le (hξ_le j hjK)⟩ htk
        subst hjk; exact ⟨j, hkn, htj⟩⟩
    simp only [reflectionlessPhase_def, hlt, hgt, hexN, hexK, ↓reduceIte]
    by_cases h : ∃ j ∈ K, t ∈ Ioo (a j) (ξ j)
    · have hn := hξ_iff.mpr h; simp only [h, hn, ↓reduceIte]
    · have hn := mt hξ_iff.mp h; simp only [h, hn, ↓reduceIte]
  · exact Eventually.of_forall fun n ↦ by
      have hnot : ¬ ∃ j ∈ (J n : Set ℤ), t ∈ Ioo (a j) (b j) :=
        fun ⟨j, hj, htj⟩ ↦ hex ⟨j, hJ_sub n hj, htj⟩
      simp only [reflectionlessPhase_def, hlt, hgt, hex, hnot, ↓reduceIte]

/-- Along any pointwise convergent sequence of bounded phases `φn n → φK` in `[0, π]`,
`expHerglotz b₀ a₀ (φn n)` converges locally uniformly on `ℂ⁺` (`UpperHalfPlane.upperHalfPlaneSet`)
to `expHerglotz b₀ a₀ φK`. -/
theorem tendstoLocallyUniformlyOn_expHerglotz_of_phases {b₀ a₀ : ℝ} (hba : b₀ < a₀)
    {φn : ℕ → ℝ → ℝ} {φK : ℝ → ℝ}
    (hφn_m : ∀ n, Measurable (φn n)) (hφn_b : ∀ n t, φn n t ∈ Icc 0 Real.pi)
    (hφK_m : Measurable φK) (hφK_b : ∀ t, φK t ∈ Icc 0 Real.pi)
    (hpt : ∀ t, Tendsto (fun n ↦ φn n t) atTop (𝓝 (φK t))) :
    TendstoLocallyUniformlyOn (fun n z ↦ expHerglotz b₀ a₀ (φn n) z)
      (expHerglotz b₀ a₀ φK) atTop UpperHalfPlane.upperHalfPlaneSet := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
  intro C hC_sub hC_comp
  by_cases hCne : C.Nonempty
  · obtain ⟨z₀, hz₀C, hz₀_min⟩ := hC_comp.exists_isMinOn hCne Complex.continuous_im.continuousOn
    have hδ : 0 < z₀.im := hC_sub hz₀C
    have hz₀_im : ∀ z ∈ C, z₀.im ≤ z.im := fun z hz ↦ hz₀_min hz
    let E_n : ℕ → ℝ := fun n ↦ ∫ t in Icc b₀ a₀, |φn n t - φK t| / Real.pi
    have hEn_lim : Tendsto E_n atTop (𝓝 0) := by
      have _ : IsFiniteMeasure (volume.restrict (Icc b₀ a₀)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      have hpt0 : ∀ t : ℝ, Tendsto (fun n ↦ |φn n t - φK t| / Real.pi) atTop (𝓝 0) := fun t ↦ by
        simpa using ((((hpt t).sub tendsto_const_nhds).abs).div_const Real.pi :
          Tendsto _ atTop (𝓝 (|φK t - φK t| / Real.pi)))
      have hmeas : ∀ n, AEStronglyMeasurable (fun t : ℝ ↦ |φn n t - φK t| / Real.pi)
          (volume.restrict (Icc b₀ a₀)) := fun n ↦
        (((hφn_m n).sub hφK_m).norm.div_const _).aestronglyMeasurable
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 1) hmeas (integrable_const _)
        (fun n ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) Real.pi_pos.le)]
          exact (div_le_one Real.pi_pos).mpr (abs_le.mpr
            ⟨by linarith [(hφn_b n t).1, (hφK_b t).2],
             by linarith [(hφn_b n t).2, (hφK_b t).1]⟩))
        (ae_of_all _ hpt0)
    have hnorm_k : ∀ (ψ : ℝ → ℝ), (∀ t, ψ t ∈ Icc 0 Real.pi) → ∀ z ∈ C, ∀ t : ℝ,
        ‖((ψ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹‖ ≤ z₀.im⁻¹ := fun ψ hψb z hzC t ↦ by
      have hzim := lt_of_lt_of_le hδ (hz₀_im z hzC)
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hψb t).1, abs_of_pos Real.pi_pos, norm_inv]
      have h2 : ‖(t : ℂ) - z‖⁻¹ ≤ z₀.im⁻¹ := inv_anti₀ hδ <| by
        have him : z.im = |((t : ℂ) - z).im| := by simp [abs_of_pos hzim]
        exact (hz₀_im z hzC).trans (him ▸ Complex.abs_im_le_norm _)
      exact (mul_le_mul ((div_le_one Real.pi_pos).mpr (hψb t).2) h2
        (inv_nonneg.mpr (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
    let I_n : ℕ → ℂ → ℂ := fun n z ↦
      ∫ t in Icc b₀ a₀, ((φn n t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹
    let I_K : ℂ → ℂ := fun z ↦
      ∫ t in Icc b₀ a₀, ((φK t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹
    have hint_f : ∀ (ψ : ℝ → ℝ), Measurable ψ → (∀ t, ψ t ∈ Icc 0 Real.pi) → ∀ z ∈ C,
        IntegrableOn (fun t : ℝ ↦ ((ψ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹) (Icc b₀ a₀) :=
      fun ψ hψm hψb z hzC ↦ by
        have _ : IsFiniteMeasure (volume.restrict (Icc b₀ a₀)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        have hzim := lt_of_lt_of_le hδ (hz₀_im z hzC)
        exact Integrable.of_bound
          ((((Complex.continuous_ofReal.measurable.comp hψm).div_const _).mul
            ((Complex.continuous_ofReal.sub continuous_const).inv₀
              (fun t h ↦ hzim.ne'
                (by simpa using congrArg Complex.im h))).measurable)).aestronglyMeasurable
          z₀.im⁻¹ (ae_of_all _ fun t ↦ hnorm_k ψ hψb z hzC t)
    have hI_diff : ∀ n, ∀ z ∈ C, ‖I_n n z - I_K z‖ ≤ z₀.im⁻¹ * E_n n := fun n z hzC ↦ by
      have hzim := lt_of_lt_of_le hδ (hz₀_im z hzC)
      rw [show I_n n z - I_K z = ∫ t in Icc b₀ a₀,
          (((φn n t - φK t : ℝ) / Real.pi : ℝ) : ℂ) * ((t : ℂ) - z)⁻¹ by
        rw [← integral_sub (hint_f (φn n) (hφn_m n) (hφn_b n) z hzC)
          (hint_f φK hφK_m hφK_b z hzC)]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        push_cast; ring]
      refine (norm_integral_le_integral_norm _).trans ?_
      have _ : IsFiniteMeasure (volume.restrict (Icc b₀ a₀)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Integrable.of_bound (((((hφn_m n).sub hφK_m).norm.div_const _).const_mul
          z₀.im⁻¹).aestronglyMeasurable) z₀.im⁻¹ (ae_of_all _ fun t ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le)
              (div_nonneg (abs_nonneg _) Real.pi_pos.le))]
            exact mul_le_of_le_one_right (inv_nonneg.mpr hδ.le)
              ((div_le_one Real.pi_pos).mpr (abs_le.mpr
                ⟨by linarith [(hφn_b n t).1, (hφK_b t).2],
                 by linarith [(hφn_b n t).2, (hφK_b t).1]⟩))))
        (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos,
        norm_inv, mul_comm z₀.im⁻¹]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hδ ?_) (div_nonneg (abs_nonneg _) Real.pi_pos.le)
      have him : z.im = |((t : ℂ) - z).im| := by simp [abs_of_pos hzim]
      exact (hz₀_im z hzC).trans (him ▸ Complex.abs_im_le_norm _)
    let B : ℝ := z₀.im⁻¹ * Real.exp ((a₀ - b₀) * z₀.im⁻¹)
    have hB_nn : 0 ≤ B := by positivity
    have hB : ∀ z ∈ C, ‖expHerglotz b₀ a₀ φK z‖ ≤ B := fun z hzC ↦ by
      have hzim := lt_of_lt_of_le hδ (hz₀_im z hzC)
      rw [expHerglotz_def, norm_mul, norm_neg, norm_inv, Complex.norm_exp]
      have h1 : ‖z - (a₀ : ℂ)‖⁻¹ ≤ z₀.im⁻¹ := inv_anti₀ hδ <| by
        have him : z.im = |(z - (a₀ : ℂ)).im| := by simp [abs_of_pos hzim]
        exact (hz₀_im z hzC).trans (him ▸ Complex.abs_im_le_norm _)
      have h2 : (I_K z).re ≤ (a₀ - b₀) * z₀.im⁻¹ := by
        refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
        refine (norm_integral_le_integral_norm _).trans ?_
        have hba_nn : 0 ≤ a₀ - b₀ := (sub_pos.mpr hba).le
        exact (setIntegral_mono_on (hint_f φK hφK_m hφK_b z hzC).norm
          (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Icc fun t _ ↦ hnorm_k φK hφK_b z hzC t).trans_eq
          (by simp [max_eq_left hba_nn])
      exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let η : ℝ := min 1 (ε / (2 * (B + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    filter_upwards [(by simpa using (tendsto_const_nhds (x := z₀.im⁻¹)).mul hEn_lim :
        Tendsto (fun n ↦ z₀.im⁻¹ * E_n n) atTop (𝓝 0)).eventually (eventually_lt_nhds hη_pos)]
      with n hn z hzC
    have hdiff_lt : ‖I_n n z - I_K z‖ < η := (hI_diff n z hzC).trans_lt hn
    rw [dist_eq_norm]
    rw [show expHerglotz b₀ a₀ φK z - expHerglotz b₀ a₀ (φn n) z =
        expHerglotz b₀ a₀ φK z * (1 - Complex.exp (I_n n z - I_K z)) by
      rw [expHerglotz_def, expHerglotz_def, Complex.exp_sub]
      have hexp0 : Complex.exp (I_K z) ≠ 0 := Complex.exp_ne_zero _
      change -((z - (a₀ : ℂ))⁻¹) * Complex.exp (I_K z) -
          -((z - (a₀ : ℂ))⁻¹) * Complex.exp (I_n n z) =
        -((z - (a₀ : ℂ))⁻¹) * Complex.exp (I_K z) *
          (1 - Complex.exp (I_n n z) / Complex.exp (I_K z))
      field_simp [hexp0]; ring]
    rw [norm_mul, norm_sub_rev]
    have hexp_bound : ‖Complex.exp (I_n n z - I_K z) - 1‖ ≤ 2 * ‖I_n n z - I_K z‖ :=
      Complex.norm_exp_sub_one_le (hdiff_lt.le.trans (min_le_left _ _))
    calc ‖expHerglotz b₀ a₀ φK z‖ * ‖Complex.exp (I_n n z - I_K z) - 1‖
        ≤ B * (2 * ‖I_n n z - I_K z‖) := mul_le_mul (hB z hzC) hexp_bound (norm_nonneg _) hB_nn
      _ < (B + 1) * (2 * η) := by nlinarith [min_le_right 1 (ε / (2 * (B + 1)))]
      _ ≤ (B + 1) * (2 * (ε / (2 * (B + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
            (by positivity)
      _ = ε := by field_simp [(by positivity : (B + 1) ≠ 0)]
  · rw [not_nonempty_iff_eq_empty.mp hCne]; exact tendstoUniformlyOn_empty

private lemma pairwiseDisjoint_gaps_of_isGapConfig {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) : K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k) :=
  fun j hj l hl hjl ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxj hxl
    rcases hcfg.2.2.2 j hj l hl hjl with h | h <;> linarith [hxj.1, hxj.2, hxl.1, hxl.2]

/-- For a finite subset `J ⊆ K` of open gaps and `0 < z.im`, the exponential Herglotz transform of
the finite-gap phase coincides identically with the algebraic product `finiteGapTransform`. -/
theorem expHerglotz_reflectionlessPhase_finset_eq_finiteGapTransform
    {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {z : ℂ} (hz : 0 < z.im) :
    expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ (J : Set ℤ) a b ξ) z =
      finiteGapTransform b₀ a₀ a b ξ J z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  have hzne : ∀ t : ℝ, z - (t : ℂ) ≠ 0 := fun t h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  have hinv_int : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (Ioo b₀ a₀) volume := by
    have _ : IsFiniteMeasure (volume.restrict (Ioo b₀ a₀)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      ((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).aestronglyMeasurable z.im⁻¹
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_inv]; refine inv_anti₀ hz ?_
    have him : z.im = |((t : ℂ) - z).im| := by simp [abs_of_pos hz]
    exact him ▸ Complex.abs_im_le_norm _
  let indInv : ℝ → ℝ → ℝ → ℂ := fun c d t ↦ (Ioo c d).indicator (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) t
  let g : ℤ → ℝ → ℂ := fun k t ↦
    (1 / 2 : ℂ) * indInv (a k) (ξ k) t - (1 / 2 : ℂ) * indInv (ξ k) (b k) t
  have hind_int : ∀ c d : ℝ, IntegrableOn (indInv c d) (Ioo b₀ a₀) volume := fun c d ↦
    hinv_int.indicator measurableSet_Ioo
  have hg_int : ∀ k ∈ J, IntegrableOn (g k) (Ioo b₀ a₀) volume := fun k _ ↦
    ((hind_int (a k) (ξ k)).const_mul _).sub ((hind_int (ξ k) (b k)).const_mul _)
  have hae_eq : (fun t : ℝ ↦
      ((reflectionlessPhase b₀ a₀ (J : Set ℤ) a b ξ t : ℂ) / (Real.pi : ℂ)) * ((t : ℂ) - z)⁻¹) =ᵐ[
      volume.restrict (Ioo b₀ a₀)]
      fun t : ℝ ↦ (1 / 2 : ℂ) * ((t : ℂ) - z)⁻¹ + ∑ k ∈ J, g k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
        ((J.finite_toSet.image ξ).measure_zero volume))] with t ht htξ
    have hnot_lt : ¬ t < b₀ := not_lt.mpr ht.1.le
    have hnot_gt : ¬ a₀ < t := not_lt.mpr ht.2.le
    have hg_zero : ∀ j ∈ J, t ∉ Ioo (a j) (b j) → g j t = 0 := fun j hj htnot ↦ by
      have hξj := hξ j (hJ hj)
      have h1 : t ∉ Ioo (a j) (ξ j) := fun h ↦ htnot ⟨h.1, h.2.trans_le hξj.2⟩
      have h2 : t ∉ Ioo (ξ j) (b j) := fun h ↦ htnot ⟨hξj.1.trans_lt h.1, h.2⟩
      simp [g, indInv, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    by_cases hex : ∃ k ∈ (J : Set ℤ), t ∈ Ioo (a k) (b k)
    · obtain ⟨k, hkJ, htk⟩ := hex
      have hkK : k ∈ K := hJ hkJ
      have hsum_single : ∑ j ∈ J, g j t = g k t :=
        Finset.sum_eq_single k (fun j hjJ hjk ↦ hg_zero j hjJ fun htj ↦
          Set.disjoint_left.mp (pairwiseDisjoint_gaps_of_isGapConfig hcfg (hJ hjJ) hkK hjk) htj htk)
          (fun h ↦ absurd hkJ h)
      rw [hsum_single]
      rcases lt_or_gt_of_ne (fun h ↦ htξ ⟨k, hkJ, h.symm⟩) with hlt | hgt
      · have hexJ : ∃ j ∈ (J : Set ℤ), t ∈ Ioo (a j) (b j) := ⟨k, hkJ, htk⟩
        have hξJ : ∃ j ∈ (J : Set ℤ), t ∈ Ioo (a j) (ξ j) := ⟨k, hkJ, htk.1, hlt⟩
        have hphase : reflectionlessPhase b₀ a₀ (J : Set ℤ) a b ξ t = Real.pi := by
          simp only [reflectionlessPhase_def, hnot_lt, hnot_gt, hexJ, hξJ, ↓reduceIte]
        have h1 : t ∈ Ioo (a k) (ξ k) := ⟨htk.1, hlt⟩
        have h2 : t ∉ Ioo (ξ k) (b k) := fun h ↦ (hlt.trans h.1).false
        rw [hphase, div_self hpi, one_mul]
        simp only [g, indInv, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_zero,
          sub_zero]; ring
      · have hnoξ : ¬ ∃ j ∈ (J : Set ℤ), t ∈ Ioo (a j) (ξ j) := fun ⟨j, hjJ, htj⟩ ↦ by
          have hjk : j = k := by
            by_contra hne'
            exact Set.disjoint_left.mp
              (pairwiseDisjoint_gaps_of_isGapConfig hcfg (hJ hjJ) hkK hne')
              ⟨htj.1, htj.2.trans_le (hξ j (hJ hjJ)).2⟩ htk
          subst hjk; exact (hgt.trans htj.2).false
        have hexJ : ∃ j ∈ (J : Set ℤ), t ∈ Ioo (a j) (b j) := ⟨k, hkJ, htk⟩
        have hphase : reflectionlessPhase b₀ a₀ (J : Set ℤ) a b ξ t = 0 := by
          simp only [reflectionlessPhase_def, hnot_lt, hnot_gt, hexJ, hnoξ, ↓reduceIte]
        have h1 : t ∉ Ioo (a k) (ξ k) := fun h ↦ (h.2.trans hgt).false
        have h2 : t ∈ Ioo (ξ k) (b k) := ⟨hgt, htk.2⟩
        rw [hphase, Complex.ofReal_zero, zero_div, zero_mul]
        simp only [g, indInv, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, mul_zero,
          zero_sub]; ring
    · have hphase : reflectionlessPhase b₀ a₀ (J : Set ℤ) a b ξ t = Real.pi / 2 := by
        simp only [reflectionlessPhase_def, hnot_lt, hnot_gt, hex, ↓reduceIte]
      rw [hphase, Finset.sum_eq_zero fun j hjJ ↦ hg_zero j hjJ fun h ↦ hex ⟨j, hjJ, h⟩,
        add_zero, Complex.ofReal_div, Complex.ofReal_ofNat]; field_simp [hpi]
  have hint_gk : ∀ k ∈ J, ∫ t in Ioo b₀ a₀, g k t =
      Complex.log (z - (ξ k : ℂ)) - Complex.log (z - (a k : ℂ)) / 2 -
        Complex.log (z - (b k : ℂ)) / 2 := fun k hkJ ↦ by
    have hkK := hJ hkJ; have hξk := hξ k hkK; have hkb := hcfg.2.2.1 k hkK
    have hsub1 : Ioo (a k) (ξ k) ⊆ Ioo b₀ a₀ := fun t ht ↦
      ⟨hkb.1.trans ht.1, ht.2.trans_le (hξk.2.trans hkb.2.2.le)⟩
    have hsub2 : Ioo (ξ k) (b k) ⊆ Ioo b₀ a₀ := fun t ht ↦
      ⟨lt_trans (lt_of_lt_of_le hkb.1 hξk.1) ht.1, ht.2.trans hkb.2.2⟩
    have h1 : ∫ t in Ioo b₀ a₀, indInv (a k) (ξ k) t =
        Complex.log (z - (ξ k : ℂ)) - Complex.log (z - (a k : ℂ)) := by
      dsimp only [indInv]; rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub1,
        setIntegral_Ioo_inv_sub_eq_log_sub hξk.1 hz]
    have h2 : ∫ t in Ioo b₀ a₀, indInv (ξ k) (b k) t =
        Complex.log (z - (b k : ℂ)) - Complex.log (z - (ξ k : ℂ)) := by
      dsimp only [indInv]; rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub2,
        setIntegral_Ioo_inv_sub_eq_log_sub hξk.2 hz]
    rw [integral_sub ((hind_int _ _).const_mul _) ((hind_int _ _).const_mul _),
      integral_const_mul, integral_const_mul, h1, h2]; ring
  rw [expHerglotz_def, finiteGapTransform_def, MeasureTheory.integral_Icc_eq_integral_Ioo,
    integral_congr_ae hae_eq, integral_add (hinv_int.const_mul _) (integrable_finsetSum J hg_int),
    integral_const_mul, setIntegral_Ioo_inv_sub_eq_log_sub hcfg.1.le hz,
    integral_finsetSum J hg_int, Complex.exp_add, Complex.exp_sum, ← mul_assoc]
  congr 1
  · have ha0 : z - (a₀ : ℂ) = principalSqrt (z - (a₀ : ℂ)) ^ 2 := (principalSqrt_sq (hzne a₀)).symm
    have hsA : principalSqrt (z - (a₀ : ℂ)) ≠ 0 := principalSqrt_ne_zero _
    have hsB : principalSqrt (z - (b₀ : ℂ)) ≠ 0 := principalSqrt_ne_zero _
    rw [show (1 / 2 : ℂ) * (Complex.log (z - (a₀ : ℂ)) - Complex.log (z - (b₀ : ℂ))) =
        Complex.log (z - (a₀ : ℂ)) / 2 - Complex.log (z - (b₀ : ℂ)) / 2 by ring,
      Complex.exp_sub, (principalSqrt_def (z - (a₀ : ℂ))).symm,
      (principalSqrt_def (z - (b₀ : ℂ))).symm]
    nth_rw 1 [ha0]; field_simp [hsA, hsB]
  · refine Finset.prod_congr rfl fun k hkJ ↦ ?_
    rw [hint_gk k hkJ,
      show Complex.log (z - (ξ k : ℂ)) - Complex.log (z - (a k : ℂ)) / 2 -
          Complex.log (z - (b k : ℂ)) / 2 = Complex.log (z - (ξ k : ℂ)) -
          (Complex.log (z - (a k : ℂ)) / 2 + Complex.log (z - (b k : ℂ)) / 2) by ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_log (hzne (ξ k)),
      ← principalSqrt_def, ← principalSqrt_def]

/-- **Locally Uniform Exhaustion Convergence (`thm:reflectionless-exp-product` part (iv))**:
along any finite exhaustion `J n ↑ K`, `finiteGapTransform b₀ a₀ a b ξ (J n)` converges locally
uniformly on `ℂ⁺` (`UpperHalfPlane.upperHalfPlaneSet`) to
`expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ)`. -/
theorem tendstoLocallyUniformlyOn_finiteGapTransform_of_exhaustion
    {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : ℕ → Finset ℤ} (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K)
    (hJ_ev : ∀ k ∈ K, ∀ᶠ n in atTop, k ∈ J n) :
    TendstoLocallyUniformlyOn (fun n z ↦ finiteGapTransform b₀ a₀ a b ξ (J n) z)
      (expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ)) atTop
      UpperHalfPlane.upperHalfPlaneSet := by
  have hlu := tendstoLocallyUniformlyOn_expHerglotz_of_phases hcfg.1
    (fun n ↦ measurable_reflectionlessPhase_of_set b₀ a₀ (J n : Set ℤ) a b ξ)
    (fun n t ↦ by
      simp only [reflectionlessPhase_def]
      split_ifs <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (measurable_reflectionlessPhase_of_set b₀ a₀ K a b ξ)
    (fun t ↦ by
      simp only [reflectionlessPhase_def]
      split_ifs <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (tendsto_reflectionlessPhase_of_exhaustion (pairwiseDisjoint_gaps_of_isGapConfig hcfg)
      (fun k hk ↦ (hξ k hk).2) hJ_sub hJ_ev)
  exact hlu.congr fun n z hz ↦
    expHerglotz_reflectionlessPhase_finset_eq_finiteGapTransform hcfg hξ (hJ_sub n) hz

/-- Exhaustion convergence: along any finite exhaustion `J n ↑ K`, the finite-gap transforms
`finiteGapTransform b₀ a₀ a b ξ (J n) z` converge pointwise on `ℂ⁺` to the infinite-gap
exponential Herglotz transform. -/
theorem tendsto_finiteGapTransform_of_exhaustion
    {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : ℕ → Finset ℤ} (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K)
    (hJ_ev : ∀ k ∈ K, ∀ᶠ n in atTop, k ∈ J n) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n ↦ finiteGapTransform b₀ a₀ a b ξ (J n) z) atTop
      (𝓝 (expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ) z)) :=
  (tendstoLocallyUniformlyOn_finiteGapTransform_of_exhaustion hcfg hξ hJ_sub hJ_ev).tendsto_at hz

/-- **Weak Exhaustion Convergence (`thm:reflectionless-exp-product` part (iv))**: along any finite
exhaustion `J n ↑ K`, the canonical finite-gap reflectionless probability measures `μs n` supported
on `[b₀, a₀]` with Borel transform `finiteGapTransform b₀ a₀ a b ξ (J n)` converge weakly
(`∫ E, f E ∂(μs n) → ∫ E, f E ∂μ` for every continuous `f : ℝ → ℝ`) to `μ`. -/
theorem tendsto_integral_finiteGapMeasure_of_exhaustion
    {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : ℕ → Finset ℤ} (hJ_sub : ∀ n, (J n : Set ℤ) ⊆ K)
    (hJ_ev : ∀ k ∈ K, ∀ᶠ n in atTop, k ∈ J n)
    {μs : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μs n)]
    (hμs_supp : ∀ n, μs n (Icc b₀ a₀)ᶜ = 0)
    (hμs_eq : ∀ n, ∀ z : ℂ, 0 < z.im →
      borelTransform (μs n) z = finiteGapTransform b₀ a₀ a b ξ (J n) z)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc b₀ a₀)ᶜ = 0)
    (hμ_eq : ∀ z : ℂ, 0 < z.im →
      borelTransform μ z = expHerglotz b₀ a₀ (reflectionlessPhase b₀ a₀ K a b ξ) z)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ ∫ E, f E ∂(μs n)) atTop (𝓝 (∫ E, f E ∂μ)) :=
  tendsto_integral_of_tendsto_borelTransform hμs_supp hμ_supp (fun z hz ↦ by
    rw [hμ_eq z hz]
    exact (tendsto_finiteGapTransform_of_exhaustion hcfg hξ hJ_sub hJ_ev hz).congr
      fun n ↦ (hμs_eq n z hz).symm) hf

end Reflectionless
