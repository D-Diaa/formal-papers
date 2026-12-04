module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.BalakrishnanCarlesonConverse
public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicTrace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution

/-!
# Fourier–Semigroup Commutation, Fractional Poisson Extensions, and Campanato–Sobolev Seminorms

This module completes the semigroup commutation part of Lemma `\label{lem:uhc-balakrishnan}`(i)
and constructs the fractional Poisson extension and boundary Campanato–Sobolev Carleson seminorm
for Lemma `\label{l31}` and Theorem `\label{thm:uhc-scaled-harmonic}`(i) on an arbitrary
finite-dimensional real inner product space `E`:

1. **Gamma–Laplace identity**: `integral_rpow_mul_exp_neg_Ioi`,
   `∫ s in Ioi 0, s ^ (a - 1) * Real.exp (-(c * s)) = Real.Gamma a * c ^ (-a)` for `a, c > 0`.
2. **Spectral fractional Laplacian** `spectralFracLap α f` (with Fourier multiplier
   `(2π ‖ξ‖)^α`), together with its exact scaling identity `spectralFracLap_comp_smul`.
3. **Poisson–Fourier inversion formulas**:
   - `poissonExtension_eq_fourierInv`: for `f ∈ L¹(E)`,
     `poissonExtension f x t = (𝓕⁻ (fun ξ ↦ exp(-2π t ‖ξ‖) * 𝓕 f ξ) x).re`.
   - `poissonExtension_fourierInv_eq`: for any `h ∈ L¹(E, ℂ)`,
     `poissonExtension (fun y ↦ (𝓕⁻ h y).re) x t = (𝓕⁻ (fun ξ ↦ exp(-2π t ‖ξ‖) * h ξ) x).re`.
   - `poissonExtension_comp_smul`: exact dilation covariance
     `poissonExtension (fun y ↦ f (c • y)) x t = poissonExtension f (c • x) (c * t)`.
4. **Semigroup commutation** (`\label{lem:uhc-balakrishnan}`(i)):
   - `balakrishnanPos_poissonExtension_eq`: for `β ∈ (0, 1)` and `f ∈ L¹(E)` with
     `(2π ‖ξ‖)^β 𝓕 f ∈ L¹(E)`, `balakrishnanPos β (poissonExtension f) x t =
     poissonExtension (spectralFracLap β f) x t - poissonExtension (spectralFracLap β f) 0 1`.
   - `balakrishnanNeg_poissonExtension_eq`: for `[Nontrivial E]`, `α > 0`, and `f ∈ L¹(E)`
     with `(2π ‖ξ‖)^{-α} 𝓕 f ∈ L¹(E)`, `balakrishnanNeg α (poissonExtension f) x t =
     poissonExtension (spectralFracLap (-α) f) x t - poissonExtension (spectralFracLap (-α) f) 0 1`.
   - `fderiv_balakrishnanOp_poissonExtension_eq`: for `[Nontrivial E]` and all `α ∈ (-1, 1)`,
     the full gradients of `balakrishnanOp α (poissonExtension f)` and
     `poissonExtension (spectralFracLap (-α) f)` coincide identically on `E × (0, ∞)`.
   - `balakrishnanOp_shift_eq_poissonExtension`: for all `α ∈ (-1, 1)` and `u ∈ ℋ^{α, 2}`,
     `balakrishnanOp α u x (t + δ) = poissonExtension (fun y ↦ balakrishnanOp α u y δ) x t`.
5. **Fractional Poisson extension `fractionalPoissonExtension α g`**
   (`e^{-t√(-Δ)} (-Δ)^{α/2} g := balakrishnanOp (-α) (poissonExtension g)`):
   harmonicity preservation on `ℒ_{2, n + 2α}`, Fourier gradient agreement with
   `poissonExtension (spectralFracLap α g)`, isotropic scaling covariance, and the forward
   Carleson bound `g ∈ ℒ_{2, n + 2α} → fractionalPoissonExtension α g ∈ ℋ^{α, 2}`.
6. **Boundary Campanato–Sobolev Carleson seminorm `campanatoSobolevCarlesonSeminorm α f`**
   (`:= balakrishnanCarlesonSeminorm α (poissonExtension f)`):
   scale invariance, two-sided equivalence with `scaledHarmonicCarlesonSeminorm α
   (poissonExtension f)`, and exact identity with
   `harmonicCarlesonSeminorm α (poissonExtension (spectralFracLap (-α) f))` on Fourier-admissible
   `f`, together with `[Nontrivial]` witnesses.

## Main declarations

* `MeasureTheory.integral_rpow_mul_exp_neg_Ioi`,
  `MeasureTheory.integrableOn_rpow_mul_exp_neg_Ioi`.
* `MeasureTheory.spectralFracLap`, `MeasureTheory.spectralFracLap_def`,
  `MeasureTheory.spectralFracLap_zero_param`, `MeasureTheory.spectralFracLap_comp_smul`.
* `MeasureTheory.poissonExtension_comp_smul`,
  `MeasureTheory.poissonExtension_eq_fourierInv`, `MeasureTheory.poissonExtension_fourierInv_eq`.
* `MeasureTheory.balakrishnanPos_poissonExtension_eq`,
  `MeasureTheory.balakrishnanNeg_poissonExtension_eq`,
  `MeasureTheory.fderiv_balakrishnanOp_poissonExtension_eq`,
  `MeasureTheory.balakrishnanOp_shift_eq_poissonExtension`.
* `MeasureTheory.fractionalPoissonExtension`, `MeasureTheory.fractionalPoissonExtension_def`,
  `MeasureTheory.fractionalPoissonExtension_zero_param`,
  `MeasureTheory.isHarmonicOnUpperHalfSpace_fractionalPoissonExtension`,
  `MeasureTheory.fderiv_fractionalPoissonExtension_eq_poissonExtension_spectralFracLap`,
  `MeasureTheory.fderiv_fractionalPoissonExtension_comp_smul`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension_le`,
  `MeasureTheory.memScaledHarmonicCarleson_fractionalPoissonExtension`.
* `MeasureTheory.campanatoSobolevCarlesonSeminorm`,
  `MeasureTheory.campanatoSobolevCarlesonSeminorm_def`,
  `MeasureTheory.MemCampanatoSobolevCarleson`,
  `MeasureTheory.campanatoSobolevCarlesonSeminorm_comp_smul`,
  `MeasureTheory.campanatoSobolevCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_poissonExtension_le_campanatoSobolev`,
  `MeasureTheory.campanatoSobolevCarlesonSeminorm_eq_harmonicCarlesonSeminorm_spectralFracLap`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Gamma–Laplace identity -/

/-- **Gamma–Laplace identity**: for `a > 0` and `c > 0`,
`∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s)) = Real.Gamma a * c ^ (-a)`. -/
theorem integral_rpow_mul_exp_neg_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s)) = Real.Gamma a * c ^ (-a) := by
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) 0 hc
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral ha] at hsub
  have hcongr : ∫ s in Ioi (0 : ℝ), Real.exp (-(c * s)) * (c * s) ^ (a - 1) =
      c ^ (a - 1) * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [Real.mul_rpow hc.le (mem_Ioi.mp hs).le]; ring
  rw [hcongr] at hsub
  have hmul : c * c ^ (a - 1) = c ^ a := by
    calc c * c ^ (a - 1) = c ^ (1 : ℝ) * c ^ (a - 1) := by rw [Real.rpow_one]
      _ = c ^ a := by rw [← Real.rpow_add hc, add_sub_cancel]
  have heq : c ^ a * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s)) = Real.Gamma a := by
    calc c ^ a * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s))
      _ = c * (c ^ (a - 1) * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s))) := by
          rw [← mul_assoc, hmul]
      _ = Real.Gamma a := by
          have := congrArg (c * ·) hsub
          simpa only [mul_inv_cancel_left₀ hc.ne'] using this
  calc ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s))
    _ = c ^ (-a) * (c ^ a * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(c * s))) := by
        rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = Real.Gamma a * c ^ (-a) := by rw [heq, mul_comm]

/-- Integrability of `s ↦ s ^ (a - 1) * exp(-(c * s))` on `(0, ∞)` for `a > 0`, `c > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-(c * s))) (Ioi 0) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_mul_exp_neg_Ioi ha hc]
  exact (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hc _)).ne'

/-! ### 2. Spectral fractional Laplacian and Poisson–Fourier inversion -/

section PoissonFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spectral fractional Laplacian** `(-Δ)^{α/2} f` defined via the Fourier multiplier
`(2π ‖ξ‖)^α` for `α ∈ ℝ`. -/
def spectralFracLap (α : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (𝓕⁻ (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) * 𝓕 (fun y ↦ (f y : ℂ)) ξ) x).re

theorem spectralFracLap_def (α : ℝ) (f : E → ℝ) (x : E) :
    spectralFracLap α f x =
      (𝓕⁻ (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) * 𝓕 (fun y ↦ (f y : ℂ)) ξ) x).re :=
  rfl

/-- At `α = 0`, `spectralFracLap 0 f = f` for continuous `f ∈ L¹(E)` with `𝓕 f ∈ L¹(E)`. -/
theorem spectralFracLap_zero_param {f : E → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hff_int : Integrable (𝓕 (fun y : E ↦ (f y : ℂ))) volume)
    (x : E) :
    spectralFracLap 0 f x = f x := by
  rw [spectralFracLap_def]
  simp only [Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hinv := (Complex.continuous_ofReal.comp hf_cont).fourierInv_fourier_eq hf_int.ofReal hff_int
  simpa only [Function.comp_def, Complex.ofReal_re] using congrArg Complex.re (congrFun hinv x)

/-- **Exact dilation scaling of `spectralFracLap`**: for `α : ℝ`, `c > 0`, and `f : E → ℝ`,
`spectralFracLap α (fun y ↦ f (c • y)) x = c ^ α * spectralFracLap α f (c • x)`. -/
theorem spectralFracLap_comp_smul (α : ℝ) {c : ℝ} (hc : 0 < c) (f : E → ℝ) (x : E) :
    spectralFracLap α (fun y ↦ f (c • y)) x = c ^ α * spectralFracLap α f (c • x) := by
  set n : ℕ := finrank ℝ E
  have hfourier (ξ : E) :
      𝓕 (fun y : E ↦ (f (c • y) : ℂ)) ξ =
        ((c ^ n : ℝ)⁻¹ : ℂ) * 𝓕 (fun y : E ↦ (f y : ℂ)) (c⁻¹ • ξ) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hrew : (fun y : E ↦ 𝐞 (-⟪y, ξ⟫) • (f (c • y) : ℂ)) =
        fun y : E ↦ (fun u : E ↦ 𝐞 (-⟪u, c⁻¹ • ξ⟫) • (f u : ℂ)) (c • y) := by
      ext y
      dsimp only
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      congr 2; field_simp [hc.ne']
    rw [hrew, Measure.integral_comp_smul volume
        (fun u : E ↦ 𝐞 (-⟪u, c⁻¹ • ξ⟫) • (f u : ℂ)) c,
      abs_of_pos (inv_pos.mpr (pow_pos hc n)), Complex.real_smul, Complex.ofReal_inv]
  rw [spectralFracLap_def, spectralFracLap_def, Real.fourierInv_eq, Real.fourierInv_eq]
  have hsub : ∫ ξ : E, 𝐞 ⟪ξ, x⟫ •
        ((((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) * 𝓕 (fun y : E ↦ (f (c • y) : ℂ)) ξ) =
      ((c ^ α : ℝ) : ℂ) * ∫ η : E, 𝐞 ⟪η, c • x⟫ •
        ((((2 * Real.pi * ‖η‖) ^ α : ℝ) : ℂ) * 𝓕 (fun y : E ↦ (f y : ℂ)) η) := by
    simp_rw [hfourier]
    have hcomp := Measure.integral_comp_smul volume
      (fun η : E ↦ 𝐞 ⟪η, c • x⟫ •
        ((((2 * Real.pi * ‖η‖) ^ α : ℝ) : ℂ) * 𝓕 (fun y : E ↦ (f y : ℂ)) η)) c⁻¹
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hc n)] at hcomp
    have hrew : (fun ξ : E ↦ 𝐞 ⟪ξ, x⟫ •
          ((((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) *
            (((c ^ n : ℝ)⁻¹ : ℂ) * 𝓕 (fun y : E ↦ (f y : ℂ)) (c⁻¹ • ξ)))) =
        fun ξ : E ↦ ((c ^ α * (c ^ n)⁻¹ : ℝ) : ℂ) •
          (𝐞 ⟪c⁻¹ • ξ, c • x⟫ •
            ((((2 * Real.pi * ‖c⁻¹ • ξ‖) ^ α : ℝ) : ℂ) *
              𝓕 (fun y : E ↦ (f y : ℂ)) (c⁻¹ • ξ))) := by
      ext ξ
      have hinn : ⟪c⁻¹ • ξ, c • x⟫ = ⟪ξ, x⟫ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hc.ne']
      have hnorm : (2 * Real.pi * ‖ξ‖) ^ α = c ^ α * (2 * Real.pi * ‖c⁻¹ • ξ‖) ^ α := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
          ← Real.mul_rpow hc.le (by positivity)]
        congr 1; field_simp [hc.ne']
      rw [hinn, hnorm, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hrew, integral_smul, hcomp, Complex.real_smul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ (pow_pos hc n).ne', mul_one]
  rw [hsub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma continuous_fourier_of_integrable {g : E → ℂ} (hg : Integrable g volume) :
    Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg

/-- **Poisson–Fourier inversion for `L¹(E)` boundary data**: for `f ∈ L¹(E)`, `x : E`, `t > 0`,
`poissonExtension f x t = (𝓕⁻ (fun ξ ↦ exp(-2π t ‖ξ‖) * 𝓕 f ξ) x).re`. -/
theorem poissonExtension_eq_fourierInv {f : E → ℝ} (hf : Integrable f volume) (x : E) {t : ℝ}
    (ht : 0 < t) :
    poissonExtension f x t =
      (𝓕⁻ (fun ξ : E ↦ ((Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℂ) *
        𝓕 (fun y : E ↦ (f y : ℂ)) ξ) x).re := by
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  have hpt_int : Integrable (fun y : E ↦ (poissonKernel t y : ℂ)) volume :=
    (integrable_poissonKernel ht).ofReal
  have hf_c : Integrable (fun y : E ↦ (f y : ℂ)) volume := hf.ofReal
  have hconv_int : Integrable (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (f y : ℂ)) L volume) volume :=
    hpt_int.integrable_convolution L hf_c
  set C₀ : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E) * t ^ (-(finrank ℝ E : ℝ))
  have hconv_eq (x' : E) :
      convolution (fun y : E ↦ (poissonKernel t y : ℂ)) (fun y : E ↦ (f y : ℂ)) L volume x' =
        ∫ y : E, (poissonKernel t (x' - y) : ℂ) * (f y : ℂ) := by
    rw [convolution_def]
    have hsub := integral_sub_left_eq_self
      (fun y : E ↦ (poissonKernel t y : ℂ) * (f (x' - y) : ℂ)) volume x'
    simpa only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using hsub.symm
  have hconv_cont : Continuous (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
      (fun y : E ↦ (f y : ℂ)) L volume) := by
    rw [show convolution (fun y : E ↦ (poissonKernel t y : ℂ)) (fun y : E ↦ (f y : ℂ)) L volume =
        fun x' ↦ ∫ y : E, (poissonKernel t (x' - y) : ℂ) * (f y : ℂ) from funext hconv_eq]
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    refine continuousAt_of_dominated
      (F := fun x' y ↦ (poissonKernel t (x' - y) : ℂ) * (f y : ℂ))
      (bound := fun y ↦ C₀ * ‖f y‖)
      (.of_forall fun x' ↦ ?_) (.of_forall fun x' ↦ .of_forall fun y ↦ ?_)
      (hf.norm.const_mul C₀) (.of_forall fun y ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_poissonKernel ht)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_c.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernel_pos ht _).le]
      exact mul_le_mul_of_nonneg_right (poissonKernel_le_onDiag ht _) (norm_nonneg _)
    · exact ((Complex.continuous_ofReal.comp (continuous_poissonKernel ht)).comp
        (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const
  have hf_eq : 𝓕 (convolution (fun y : E ↦ (poissonKernel t y : ℂ))
        (fun y : E ↦ (f y : ℂ)) L volume) =
      fun ξ : E ↦ ((Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℂ) *
        𝓕 (fun y : E ↦ (f y : ℂ)) ξ := by
    ext ξ
    rw [Real.fourier_smul_convolution_eq hpt_int hf_c, smul_eq_mul, fourier_poissonKernel ht]
  have hf_int : Integrable (fun ξ : E ↦ ((Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ) volume := by
    refine ((integrable_exp_neg_mul_norm (E := E) (c := 2 * Real.pi * t) (by positivity)).mul_const
      (∫ y : E, ‖(f y : ℂ)‖)).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul continuous_norm).neg))).aestronglyMeasurable).mul
        (continuous_fourier_of_integrable hf_c).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (Real.exp_nonneg _)
  have hinv := congrArg Complex.re (congrFun (hconv_cont.fourierInv_fourier_eq hconv_int
    (hf_eq ▸ hf_int)) x)
  rw [hf_eq] at hinv
  rw [hinv, poissonExtension_def, hconv_eq x]
  have hint_prod : Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
    have hcont_pk : Continuous (fun y : E ↦ poissonKernel t (x - y)) :=
      (continuous_poissonKernel ht).comp (continuous_const.sub continuous_id)
    refine (hf.norm.const_mul C₀).mono'
      (hcont_pk.aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos ht _).le]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le_onDiag ht _) (norm_nonneg _)
  have hrew : (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * (f y : ℂ)) =
      fun y : E ↦ Complex.ofRealCLM (poissonKernel t (x - y) * f y) := by
    ext y; simp
  rw [hrew, Complex.ofRealCLM.integral_comp_comm hint_prod, Complex.ofRealCLM_apply,
    Complex.ofReal_re]

/-- **Poisson extension of an inverse Fourier transform**: for any `h ∈ L¹(E, ℂ)`, `x : E`, `t > 0`,
`poissonExtension (fun y ↦ (𝓕⁻ h y).re) x t = (𝓕⁻ (fun ξ ↦ exp(-2π t ‖ξ‖) * h ξ) x).re`. -/
theorem poissonExtension_fourierInv_eq {h : E → ℂ} (hh : Integrable h volume) (x : E) {t : ℝ}
    (ht : 0 < t) :
    poissonExtension (fun y : E ↦ (𝓕⁻ h y).re) x t =
      (𝓕⁻ (fun ξ : E ↦ ((Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℂ) * h ξ) x).re := by
  have hnorm_inv (y : E) : ‖𝓕⁻ h y‖ ≤ ∫ ξ : E, ‖h ξ‖ := by
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ξ ↦ ?_))
    dsimp only
    rw [Circle.norm_smul]
  have hprod_int : Integrable (fun p : E × E ↦
      (poissonKernel t (x - p.1) : ℂ) * (𝐞 ⟪p.2, p.1⟫ • h p.2)) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E × E ↦
        (poissonKernel t (x - p.1) : ℂ) * (𝐞 ⟪p.2, p.1⟫ • h p.2)) (volume.prod volume) := by
      have h1 : Continuous (fun p : E × E ↦ (poissonKernel t (x - p.1) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_poissonKernel ht).comp
          (continuous_const.sub continuous_fst))
      have h2 : Continuous (fun p : E × E ↦ (𝐞 ⟪p.2, p.1⟫ : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_fst))
      have h3 : AEStronglyMeasurable (fun p : E × E ↦ h p.2) (volume.prod volume) :=
        hh.aestronglyMeasurable.comp_snd
      have hrew : (fun p : E × E ↦
            (poissonKernel t (x - p.1) : ℂ) * (𝐞 ⟪p.2, p.1⟫ • h p.2)) =
          fun p : E × E ↦
            ((poissonKernel t (x - p.1) : ℂ) * (𝐞 ⟪p.2, p.1⟫ : ℂ)) * h p.2 := by
        ext p; rw [Circle.smul_def, smul_eq_mul, mul_assoc]
      rw [hrew]
      exact (h1.mul h2).aestronglyMeasurable.mul h3
    have hpk_sub : Integrable (fun y : E ↦ poissonKernel t (x - y)) volume :=
      (integrable_poissonKernel ht).comp_sub_left x
    refine (hpk_sub.mul_prod hh.norm).mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, Circle.norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (poissonKernel_pos ht _).le]
  have hslice_int : Integrable (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * 𝓕⁻ h y) volume := by
    have hpk_sub : Integrable (fun y : E ↦ poissonKernel t (x - y)) volume :=
      (integrable_poissonKernel ht).comp_sub_left x
    refine (hpk_sub.mul_const (∫ ξ : E, ‖h ξ‖)).mono' ?_ (.of_forall fun y ↦ ?_)
    · have hcont_inv : Continuous (𝓕⁻ h) := by
        rw [Real.fourierInv_eq_fourier_comp_neg]
        exact continuous_fourier_of_integrable hh.comp_neg
      exact (Complex.continuous_ofReal.comp ((continuous_poissonKernel ht).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        hcont_inv.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_pos ht _).le]
      exact mul_le_mul_of_nonneg_left (hnorm_inv y) (poissonKernel_pos ht _).le
  have hre_pull : poissonExtension (fun y : E ↦ (𝓕⁻ h y).re) x t =
      (∫ y : E, (poissonKernel t (x - y) : ℂ) * 𝓕⁻ h y).re := by
    rw [poissonExtension_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hslice_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [Complex.reCLM_apply, Complex.mul_re]
  rw [hre_pull]
  congr 1
  have hpush : ∫ y : E, (poissonKernel t (x - y) : ℂ) * 𝓕⁻ h y =
      ∫ y : E, ∫ ξ : E, (poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ • h ξ) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.fourierInv_eq, ← integral_const_mul]
  rw [hpush, integral_integral_swap hprod_int, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hinner : ∫ y : E, (poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ • h ξ) =
      (∫ y : E, (poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ : ℂ)) * h ξ := by
    have hrew : (fun y : E ↦ (poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ • h ξ)) =
        fun y : E ↦ ((poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ : ℂ)) * h ξ := by
      ext y; rw [Circle.smul_def, smul_eq_mul, mul_assoc]
    rw [hrew, integral_mul_const]
  rw [hinner]
  have hpk_fourier : ∫ y : E, (poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ : ℂ) =
      (𝐞 ⟪ξ, x⟫ : ℂ) * ((Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℂ) := by
    have hsub := integral_sub_left_eq_self
      (fun w : E ↦ (poissonKernel t w : ℂ) * (𝐞 ⟪ξ, x - w⟫ : ℂ)) volume x
    have heq_sub : ∫ y : E, (poissonKernel t (x - y) : ℂ) * (𝐞 ⟪ξ, y⟫ : ℂ) =
        ∫ w : E, (poissonKernel t w : ℂ) * (𝐞 ⟪ξ, x - w⟫ : ℂ) := by
      simpa only [sub_sub_cancel] using hsub
    rw [heq_sub]
    have hchar : (fun w : E ↦ (poissonKernel t w : ℂ) * (𝐞 ⟪ξ, x - w⟫ : ℂ)) =
        fun w : E ↦ (𝐞 ⟪ξ, x⟫ : ℂ) * (𝐞 (-⟪w, ξ⟫) • (poissonKernel t w : ℂ)) := by
      ext w
      have h1 : ⟪ξ, x - w⟫ = ⟪ξ, x⟫ + (-⟪w, ξ⟫) := by
        rw [inner_sub_right, real_inner_comm ξ w, sub_eq_add_neg]
      rw [h1, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul]; ring
    rw [hchar, integral_const_mul, ← Real.fourier_eq, fourier_poissonKernel ht ξ]
  rw [hpk_fourier, Circle.smul_def, smul_eq_mul]; ring

/-! ### 3. Time derivative and Balakrishnan–Poisson semigroup commutation -/

/-- Exact Fourier representation of `-∂_t (poissonExtension f)` for `f ∈ L¹(E)`. -/
private lemma neg_timeDeriv_poissonExtension_eq_fourierInv {f : E → ℝ} (hf : Integrable f volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    -(deriv (fun τ ↦ poissonExtension f x τ) t) =
      (𝓕⁻ (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℝ) : ℂ) *
        𝓕 (fun y : E ↦ (f y : ℂ)) ξ) x).re := by
  set F : ℝ → E → ℂ := fun τ ξ ↦
    𝐞 ⟪ξ, x⟫ • (((Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℂ) * 𝓕 (fun y : E ↦ (f y : ℂ)) ξ)
  set F' : ℝ → E → ℂ := fun τ ξ ↦
    𝐞 ⟪ξ, x⟫ • (((-(2 * Real.pi * ‖ξ‖) * Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ)
  set M : ℝ := ∫ y : E, ‖(f y : ℂ)‖
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  set bound : E → ℝ := fun ξ ↦
    (2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * (t / 2) * ‖ξ‖))) * M
  have hbound_int : Integrable bound volume := by
    have hcexp : Integrable (fun ξ : E ↦ Real.exp (-(Real.pi * (t / 2) * ‖ξ‖))) volume :=
      integrable_exp_neg_mul_norm (c := Real.pi * (t / 2)) (by positivity)
    refine (hcexp.const_mul (2 / (t / 2) * M)).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact (((continuous_const.mul continuous_norm).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_norm).neg))).mul continuous_const).aestronglyMeasurable
    · dsimp only [bound]
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_le : 2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * (t / 2) * ‖ξ‖)) ≤
          2 / (t / 2) * Real.exp (-(Real.pi * (t / 2) * ‖ξ‖)) := by
        have hu : Real.pi * (t / 2) * ‖ξ‖ ≤ Real.exp (Real.pi * (t / 2) * ‖ξ‖) := by
          linarith [Real.add_one_le_exp (Real.pi * (t / 2) * ‖ξ‖)]
        have h1 : Real.exp (-(2 * Real.pi * (t / 2) * ‖ξ‖)) =
            (Real.exp (Real.pi * (t / 2) * ‖ξ‖))⁻¹ * Real.exp (-(Real.pi * (t / 2) * ‖ξ‖)) := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [h1]
        have hmul : (Real.pi * (t / 2) * ‖ξ‖) * (Real.exp (Real.pi * (t / 2) * ‖ξ‖))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hu
        have hfac : 2 * Real.pi * ‖ξ‖ * ((Real.exp (Real.pi * (t / 2) * ‖ξ‖))⁻¹ *
              Real.exp (-(Real.pi * (t / 2) * ‖ξ‖))) =
            2 / (t / 2) * ((Real.pi * (t / 2) * ‖ξ‖) * (Real.exp (Real.pi * (t / 2) * ‖ξ‖))⁻¹) *
              Real.exp (-(Real.pi * (t / 2) * ‖ξ‖)) := by
          field_simp [ht.ne']
        rw [hfac]
        have hpos1 : 0 < 2 / (t / 2) := div_pos zero_lt_two (half_pos ht)
        calc 2 / (t / 2) * (Real.pi * (t / 2) * ‖ξ‖ * (Real.exp (Real.pi * (t / 2) * ‖ξ‖))⁻¹) *
              Real.exp (-(Real.pi * (t / 2) * ‖ξ‖))
          _ ≤ 2 / (t / 2) * 1 * Real.exp (-(Real.pi * (t / 2) * ‖ξ‖)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hpos1.le)
                (Real.exp_nonneg _)
          _ = 2 / (t / 2) * Real.exp (-(Real.pi * (t / 2) * ‖ξ‖)) := by rw [mul_one]
      calc 2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * (t / 2) * ‖ξ‖)) * M
        _ ≤ (2 / (t / 2) * Real.exp (-(Real.pi * (t / 2) * ‖ξ‖))) * M :=
            mul_le_mul_of_nonneg_right hexp_le hM
        _ = 2 / (t / 2) * M * Real.exp (-(Real.pi * (t / 2) * ‖ξ‖)) := by ring
  have hF_int {τ : ℝ} (hτ : 0 < τ) : Integrable (F τ) volume := by
    refine ((integrable_exp_neg_mul_norm (E := E) (c := 2 * Real.pi * τ) (by positivity)).mul_const
      M).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · have hcont : Continuous (fun ξ : E ↦
          (𝐞 ⟪ξ, x⟫ : ℂ) * ((Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℂ)) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            ((continuous_const.mul continuous_norm).neg)))
      have hrew : F τ = fun ξ ↦ ((𝐞 ⟪ξ, x⟫ : ℂ) * ((Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℂ)) *
          𝓕 (fun y : E ↦ (f y : ℂ)) ξ := by
        ext ξ; simp only [F, Circle.smul_def, smul_eq_mul]; ring
      rw [hrew]
      exact hcont.aestronglyMeasurable.mul
        (continuous_fourier_of_integrable hf.ofReal).aestronglyMeasurable
    · simp only [F, Circle.norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (Real.exp_nonneg _)
  have hderiv_c : HasDerivAt (fun τ : ℝ ↦ ∫ ξ : E, F τ ξ) (∫ ξ : E, F' t ξ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self ht))
      ?_ (hF_int ht) ?_ ?_ hbound_int ?_).2
    · exact eventually_of_mem (Ioi_mem_nhds (half_lt_self ht)) fun τ hτ ↦
        (hF_int (lt_trans (half_pos ht) hτ)).aestronglyMeasurable
    · have hcont : Continuous (fun ξ : E ↦ (𝐞 ⟪ξ, x⟫ : ℂ) *
          (((-(2 * Real.pi * ‖ξ‖) * Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℝ) : ℂ)) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const))).mul
          (Complex.continuous_ofReal.comp (((continuous_const.mul continuous_norm).neg).mul
            (Real.continuous_exp.comp ((continuous_const.mul continuous_norm).neg))))
      have hrew : F' t = fun ξ ↦ ((𝐞 ⟪ξ, x⟫ : ℂ) *
          (((-(2 * Real.pi * ‖ξ‖) * Real.exp (-(2 * Real.pi * t * ‖ξ‖))) : ℝ) : ℂ)) *
          𝓕 (fun y : E ↦ (f y : ℂ)) ξ := by
        ext ξ; simp only [F', Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]; ring
      rw [hrew]
      exact hcont.aestronglyMeasurable.mul
        (continuous_fourier_of_integrable hf.ofReal).aestronglyMeasurable
    · refine .of_forall fun ξ τ hτ ↦ ?_
      have hτ_le : t / 2 ≤ τ := le_of_lt (mem_Ioi.mp hτ)
      simp only [F', Circle.norm_smul, norm_mul, bound]
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖),
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) ≤
          Real.exp (-(2 * Real.pi * (t / 2) * ‖ξ‖)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτ_le (by positivity)) (norm_nonneg ξ)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (norm_nonneg _)
        (by positivity)
    · refine .of_forall fun ξ τ _ ↦ ?_
      have h1 : HasDerivAt (fun τ' : ℝ ↦ Real.exp (-(2 * Real.pi * τ' * ‖ξ‖)))
          (-(2 * Real.pi * ‖ξ‖) * Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) τ := by
        have hlin : HasDerivAt (fun τ' : ℝ ↦ -(2 * Real.pi * τ' * ‖ξ‖))
            (-(2 * Real.pi * ‖ξ‖)) τ := by
          have := (((hasDerivAt_id τ).const_mul (2 * Real.pi)).mul_const ‖ξ‖).fun_neg
          simpa only [id_eq, mul_one] using this
        simpa only [mul_comm] using hlin.exp
      have h2 : HasDerivAt (fun τ' : ℝ ↦ (Real.exp (-(2 * Real.pi * τ' * ‖ξ‖)) : ℂ))
          (((-(2 * Real.pi * ‖ξ‖) * Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℝ) : ℂ) τ :=
        h1.ofReal_comp
      simpa only [F, F', Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat] using (h2.mul_const (𝓕 (fun y : E ↦ (f y : ℂ)) ξ)).const_mul
          (𝐞 ⟪ξ, x⟫ : ℂ)
  have hderiv_re : HasDerivAt (fun τ : ℝ ↦ poissonExtension f x τ) (∫ ξ : E, F' t ξ).re t := by
    have hev : (fun τ : ℝ ↦ poissonExtension f x τ) =ᶠ[𝓝 t] fun τ : ℝ ↦ (∫ ξ : E, F τ ξ).re :=
      eventually_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ by
        dsimp only
        rw [poissonExtension_eq_fourierInv hf x (mem_Ioi.mp hτ), Real.fourierInv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderiv_c).congr_of_eventuallyEq hev
  rw [hderiv_re.deriv, Real.fourierInv_eq, ← Complex.neg_re, ← integral_neg]
  congr 1; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [F', Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Shared Fubini–Gamma slice identity for Balakrishnan vertical integrals of Fourier multipliers:
for `a > 0`, `m : ℕ`, `f ∈ L¹(E)` with `(2π ‖ξ‖)^{m - a} 𝓕 f ∈ L¹(E)`, and vanishing/a.e. control
at `ξ = 0`, the slice integrand
`H s ξ := 𝐞 ⟪ξ, z⟫ • (s^{a - 1} (2π ‖ξ‖)^m exp(-2π(τ + s)‖ξ‖)) * 𝓕 f ξ` satisfies
`(Γ a)⁻¹ ∫_{s > 0} (∫_ξ H s ξ).re ds = poissonExtension (spectralFracLap (m - a) f) z τ`. -/
private lemma fourier_balakrishnan_slice_eq {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hzero : ∀ᵐ ξ : E, ξ = 0 → (2 * Real.pi * ‖ξ‖) ^ m = 0 ∧
      (2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) = 0)
    {f : E → ℝ} (hf : Integrable f volume)
    (hspec : Integrable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) : ℝ) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ) volume)
    (z : E) {τ : ℝ} (hτ : 0 < τ) :
    let H : ℝ → E → ℂ := fun s ξ ↦
      𝐞 ⟪ξ, z⟫ • (((s ^ (a - 1) * (2 * Real.pi * ‖ξ‖) ^ m *
        Real.exp (-(2 * Real.pi * (τ + s) * ‖ξ‖))) : ℝ) : ℂ) * 𝓕 (fun y : E ↦ (f y : ℂ)) ξ
    IntegrableOn (fun s : ℝ ↦ (∫ ξ : E, H s ξ).re) (Ioi 0) volume ∧
      (Real.Gamma a)⁻¹ * ∫ s in Ioi (0 : ℝ), (∫ ξ : E, H s ξ).re =
        poissonExtension (spectralFracLap ((m : ℝ) - a) f) z τ := by
  intro H
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hH_prod_int : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry H)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have h1 : Measurable (fun p : ℝ × E ↦
          (𝐞 ⟪p.2, z⟫ : ℂ) * (((p.1 ^ (a - 1) * (2 * Real.pi * ‖p.2‖) ^ m *
            Real.exp (-(2 * Real.pi * (τ + p.1) * ‖p.2‖))) : ℝ) : ℂ)) :=
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_const))).measurable).mul
          (Complex.continuous_ofReal.measurable.comp
            (((measurable_fst.pow_const _).mul ((measurable_const.mul
              (continuous_norm.measurable.comp measurable_snd)).pow_const m)).mul
              (Real.continuous_exp.measurable.comp
                (((measurable_const.mul (measurable_const.add measurable_fst)).mul
                  (continuous_norm.measurable.comp measurable_snd)).neg))))
      have hrew : Function.uncurry H = fun p : ℝ × E ↦
          ((𝐞 ⟪p.2, z⟫ : ℂ) * (((p.1 ^ (a - 1) * (2 * Real.pi * ‖p.2‖) ^ m *
            Real.exp (-(2 * Real.pi * (τ + p.1) * ‖p.2‖))) : ℝ) : ℂ)) *
            𝓕 (fun y : E ↦ (f y : ℂ)) p.2 := by
        ext ⟨s, ξ⟩; simp only [Function.uncurry, H, Circle.smul_def, smul_eq_mul]
      rw [hrew]
      exact h1.aestronglyMeasurable.mul
        (continuous_fourier_of_integrable hf.ofReal).aestronglyMeasurable.comp_snd
    have hnorm_H {s : ℝ} (hs : 0 < s) (ξ : E) :
        ‖H s ξ‖ = s ^ (a - 1) * (2 * Real.pi * ‖ξ‖) ^ m * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
          Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) * ‖𝓕 (fun y : E ↦ (f y : ℂ)) ξ‖ := by
      have hexp : Real.exp (-(2 * Real.pi * (τ + s) * ‖ξ‖)) =
          Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnn : 0 ≤ s ^ (a - 1) * (2 * Real.pi * ‖ξ‖) ^ m *
          Real.exp (-(2 * Real.pi * (τ + s) * ‖ξ‖)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (by positivity)) (Real.exp_nonneg _)
      rw [show H s ξ = _ from rfl, norm_mul, Circle.norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hnn, hexp]
      ring
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hzero, hmeas.prodMk_right] with ξ hξ0 hmeas_ξ
      by_cases hξ : ξ = 0
      · have h0 := (hξ0 hξ).1
        have hH0 : (fun s : ℝ ↦ Function.uncurry H (s, ξ)) = 0 := by
          ext s; simp only [Function.uncurry, H, h0, mul_zero, zero_mul, Complex.ofReal_zero,
            smul_zero]; rfl
        rw [hH0]; exact integrable_zero _ _ _
      · have hc : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
        have hint_s := (integrableOn_rpow_mul_exp_neg_Ioi (a := a) (c := 2 * Real.pi * ‖ξ‖)
          ha hc).const_mul ((2 * Real.pi * ‖ξ‖) ^ m * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
            ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖)
        refine hint_s.mono' hmeas_ξ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change ‖H s ξ‖ ≤ _
        rw [hnorm_H (mem_Ioi.mp hs) ξ]; exact le_of_eq (by ring)
    · refine (hspec.norm.const_mul (Real.Gamma a)).mono'
        hmeas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [hzero] with ξ hξ0
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hξ : ξ = 0
      · obtain ⟨hm0, hma0⟩ := hξ0 hξ
        have hH0 : ∀ s : ℝ, H s ξ = 0 := fun s ↦ by
          simp only [H, hm0, mul_zero, zero_mul, Complex.ofReal_zero, smul_zero]
        simp [hH0, hma0]
      · have hc : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
        have hslice : ∫ s in Ioi (0 : ℝ), ‖H s ξ‖ =
            Real.Gamma a * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
              ((2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) * ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖) := by
          have hcongr : ∫ s in Ioi (0 : ℝ), ‖H s ξ‖ =
              ((2 * Real.pi * ‖ξ‖) ^ m * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
                ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖) *
                ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
            rw [hnorm_H (mem_Ioi.mp hs) ξ]; ring
          rw [hcongr, integral_rpow_mul_exp_neg_Ioi ha hc]
          have hcpow : (2 * Real.pi * ‖ξ‖) ^ m * (2 * Real.pi * ‖ξ‖) ^ (-a) =
              (2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) := by
            rw [← Real.rpow_natCast _ m, ← Real.rpow_add hc, sub_eq_add_neg]
          calc (2 * Real.pi * ‖ξ‖) ^ m * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
                ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖ * (Real.Gamma a * (2 * Real.pi * ‖ξ‖) ^ (-a))
            _ = Real.Gamma a * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
                  (((2 * Real.pi * ‖ξ‖) ^ m * (2 * Real.pi * ‖ξ‖) ^ (-a)) *
                    ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖) := by ring
            _ = _ := by rw [hcpow]
        change ∫ s in Ioi (0 : ℝ), ‖H s ξ‖ ≤ _
        rw [hslice, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
        have hexp_le : Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hnn : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) * ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖ :=
          mul_nonneg (Real.rpow_nonneg hc.le _) (norm_nonneg _)
        calc Real.Gamma a * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) *
              ((2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) * ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖)
          _ ≤ Real.Gamma a * 1 *
                ((2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) * ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hG.le) hnn
          _ = Real.Gamma a *
                ((2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) * ‖𝓕 (fun y ↦ (f y : ℂ)) ξ‖) := by rw [mul_one]
  refine ⟨Complex.reCLM.integrable_comp hH_prod_int.integral_prod_left, ?_⟩
  have hre_int : ∫ s in Ioi (0 : ℝ), (∫ ξ : E, H s ξ).re =
      (∫ s in Ioi (0 : ℝ), ∫ ξ : E, H s ξ).re :=
    Complex.reCLM.integral_comp_comm hH_prod_int.integral_prod_left
  rw [hre_int, integral_integral_swap hH_prod_int,
    show spectralFracLap ((m : ℝ) - a) f = fun y ↦ (𝓕⁻ (fun ξ : E ↦
      (((2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) : ℝ) : ℂ) * 𝓕 (fun w : E ↦ (f w : ℂ)) ξ) y).re from
      funext (spectralFracLap_def ((m : ℝ) - a) f),
    poissonExtension_fourierInv_eq hspec z hτ, Real.fourierInv_eq, ← Complex.reCLM_apply,
    ← Complex.reCLM_apply, ← smul_eq_mul, ← map_smul, ← integral_smul]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hzero] with ξ hξ0
  by_cases hξ : ξ = 0
  · obtain ⟨hm0, hma0⟩ := hξ0 hξ
    have hH0 : ∀ s : ℝ, H s ξ = 0 := fun s ↦ by
      simp only [H, hm0, mul_zero, zero_mul, Complex.ofReal_zero, smul_zero]
    simp [hH0, hma0]
  · have hc : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
    have hinner : ∫ s in Ioi (0 : ℝ), H s ξ =
        (((Real.Gamma a * (2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) *
          Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℝ) : ℂ) *
          (𝐞 ⟪ξ, z⟫ • 𝓕 (fun y : E ↦ (f y : ℂ)) ξ) := by
      have hrew : (fun s : ℝ ↦ H s ξ) = fun s : ℝ ↦
          (((s ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s))) : ℝ) : ℂ) *
            (((((2 * Real.pi * ‖ξ‖) ^ m * Real.exp (-(2 * Real.pi * τ * ‖ξ‖))) : ℝ) : ℂ) *
              (𝐞 ⟪ξ, z⟫ • 𝓕 (fun y : E ↦ (f y : ℂ)) ξ)) := by
        ext s
        have hexp : Real.exp (-(2 * Real.pi * (τ + s) * ‖ξ‖)) =
            Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s)) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [H, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, hexp]; ring
      rw [hrew, integral_mul_const]
      have hofReal : ∫ s in Ioi (0 : ℝ),
            (((s ^ (a - 1) * Real.exp (-(2 * Real.pi * ‖ξ‖ * s))) : ℝ) : ℂ) =
          (((Real.Gamma a * (2 * Real.pi * ‖ξ‖) ^ (-a)) : ℝ) : ℂ) := by
        have h1 := Complex.ofRealCLM.integral_comp_comm
          (integrableOn_rpow_mul_exp_neg_Ioi (a := a) (c := 2 * Real.pi * ‖ξ‖) ha hc)
        have h2 := integral_rpow_mul_exp_neg_Ioi (a := a) (c := 2 * Real.pi * ‖ξ‖) ha hc
        simpa only [Complex.ofRealCLM_apply, h2] using h1
      rw [hofReal, ← mul_assoc, ← Complex.ofReal_mul]
      congr 1; congr 1
      have hcpow : (2 * Real.pi * ‖ξ‖) ^ (-a) * (2 * Real.pi * ‖ξ‖) ^ m =
          (2 * Real.pi * ‖ξ‖) ^ ((m : ℝ) - a) := by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_add hc, sub_eq_add_neg, add_comm]
      calc Real.Gamma a * (2 * Real.pi * ‖ξ‖) ^ (-a) *
            ((2 * Real.pi * ‖ξ‖) ^ m * Real.exp (-(2 * Real.pi * τ * ‖ξ‖)))
        _ = Real.Gamma a * ((2 * Real.pi * ‖ξ‖) ^ (-a) * (2 * Real.pi * ‖ξ‖) ^ m) *
              Real.exp (-(2 * Real.pi * τ * ‖ξ‖)) := by ring
        _ = _ := by rw [hcpow]
    change (Real.Gamma a)⁻¹ • ∫ s in Ioi (0 : ℝ), H s ξ = _
    rw [hinner, Complex.real_smul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [hG.ne']

/-- **Semigroup commutation for `balakrishnanPos`** (`\label{lem:uhc-balakrishnan}`(i),
`α = -β ∈ (-1, 0)`): for `β ∈ (0, 1)` and `f ∈ L¹(E)` with `(2π ‖ξ‖)^β 𝓕 f ∈ L¹(E)`,
`balakrishnanPos β (poissonExtension f) x t =
  poissonExtension (spectralFracLap β f) x t - poissonExtension (spectralFracLap β f) 0 1`. -/
theorem balakrishnanPos_poissonExtension_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {f : E → ℝ} (hf : Integrable f volume)
    (hspec : Integrable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    balakrishnanPos β (poissonExtension f) x t =
      poissonExtension (spectralFracLap β f) x t -
        poissonExtension (spectralFracLap β f) 0 1 := by
  have hma : ((1 : ℕ) : ℝ) - (1 - β) = β := by norm_num
  have hslice (z : E) {τ : ℝ} (hτ : 0 < τ) :
      IntegrableOn (fun s : ℝ ↦ -(deriv (fun σ ↦ poissonExtension f z σ) (τ + s)) * s ^ (-β))
        (Ioi 0) volume ∧
      (Real.Gamma (1 - β))⁻¹ *
          ∫ s in Ioi (0 : ℝ), -(deriv (fun σ ↦ poissonExtension f z σ) (τ + s)) * s ^ (-β) =
        poissonExtension (spectralFracLap β f) z τ := by
    have hzero : ∀ᵐ ξ : E, ξ = 0 → (2 * Real.pi * ‖ξ‖) ^ (1 : ℕ) = 0 ∧
        (2 * Real.pi * ‖ξ‖) ^ (((1 : ℕ) : ℝ) - (1 - β)) = 0 :=
      .of_forall fun ξ hξ ↦ by subst hξ; simp [Real.zero_rpow hβ0.ne']
    obtain ⟨hint, heq⟩ := fourier_balakrishnan_slice_eq (a := 1 - β) (m := 1) (by linarith) hzero
      hf (hma.symm ▸ hspec) z hτ
    have hfun : ∀ s ∈ Ioi (0 : ℝ),
        -(deriv (fun σ ↦ poissonExtension f z σ) (τ + s)) * s ^ (-β) =
          (∫ ξ : E, 𝐞 ⟪ξ, z⟫ • (((s ^ ((1 - β) - 1) * (2 * Real.pi * ‖ξ‖) ^ (1 : ℕ) *
            Real.exp (-(2 * Real.pi * (τ + s) * ‖ξ‖))) : ℝ) : ℂ) *
            𝓕 (fun y : E ↦ (f y : ℂ)) ξ).re := fun s hs ↦ by
      rw [mul_comm, neg_timeDeriv_poissonExtension_eq_fourierInv hf z (by linarith [mem_Ioi.mp hs]),
        Real.fourierInv_eq, ← Complex.reCLM_apply, ← Complex.reCLM_apply, ← smul_eq_mul,
        ← map_smul, ← integral_smul]
      congr 1; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, pow_one,
        show (1 - β) - 1 = -β by ring]; ring
    refine ⟨hint.congr_fun (fun s hs ↦ (hfun s hs).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, heq, hma]
  obtain ⟨hint_xt, heq_xt⟩ := hslice x ht
  obtain ⟨hint_01, heq_01⟩ := hslice 0 zero_lt_one
  rw [balakrishnanPos_def]
  have hsub := integral_sub hint_xt hint_01
  simp only [← sub_mul] at hsub
  rw [hsub, mul_sub, heq_xt, heq_01]

/-- **Semigroup commutation for `balakrishnanNeg`** (`\label{lem:uhc-balakrishnan}`(i),
`α ∈ (0, 1)`): for `[Nontrivial E]`, `α > 0`, and `f ∈ L¹(E)` with `(2π ‖ξ‖)^{-α} 𝓕 f ∈ L¹(E)`,
`balakrishnanNeg α (poissonExtension f) x t =
  poissonExtension (spectralFracLap (-α) f) x t - poissonExtension (spectralFracLap (-α) f) 0 1`. -/
theorem balakrishnanNeg_poissonExtension_eq [Nontrivial E] {α : ℝ} (hα0 : 0 < α)
    {f : E → ℝ} (hf : Integrable f volume)
    (hspec : Integrable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (-α) : ℝ) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    balakrishnanNeg α (poissonExtension f) x t =
      poissonExtension (spectralFracLap (-α) f) x t -
        poissonExtension (spectralFracLap (-α) f) 0 1 := by
  have hma : ((0 : ℕ) : ℝ) - α = -α := by norm_num
  have hne0 : ∀ᵐ ξ : E, ξ ≠ 0 := by rw [ae_iff]; simp
  have hslice (z : E) {τ : ℝ} (hτ : 0 < τ) :
      IntegrableOn (fun s : ℝ ↦ poissonExtension f z (τ + s) * s ^ (α - 1)) (Ioi 0) volume ∧
      (Real.Gamma α)⁻¹ * ∫ s in Ioi (0 : ℝ), poissonExtension f z (τ + s) * s ^ (α - 1) =
        poissonExtension (spectralFracLap (-α) f) z τ := by
    have hzero : ∀ᵐ ξ : E, ξ = 0 → (2 * Real.pi * ‖ξ‖) ^ (0 : ℕ) = 0 ∧
        (2 * Real.pi * ‖ξ‖) ^ (((0 : ℕ) : ℝ) - α) = 0 := by
      filter_upwards [hne0] with ξ hξ h0; exact absurd h0 hξ
    obtain ⟨hint, heq⟩ := fourier_balakrishnan_slice_eq (a := α) (m := 0) hα0 hzero
      hf (hma.symm ▸ hspec) z hτ
    have hfun : ∀ s ∈ Ioi (0 : ℝ),
        poissonExtension f z (τ + s) * s ^ (α - 1) =
          (∫ ξ : E, 𝐞 ⟪ξ, z⟫ • (((s ^ (α - 1) * (2 * Real.pi * ‖ξ‖) ^ (0 : ℕ) *
            Real.exp (-(2 * Real.pi * (τ + s) * ‖ξ‖))) : ℝ) : ℂ) *
            𝓕 (fun y : E ↦ (f y : ℂ)) ξ).re := fun s hs ↦ by
      rw [mul_comm, poissonExtension_eq_fourierInv hf z (by linarith [mem_Ioi.mp hs]),
        Real.fourierInv_eq, ← Complex.reCLM_apply, ← Complex.reCLM_apply, ← smul_eq_mul,
        ← map_smul, ← integral_smul]
      congr 1; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, pow_zero,
        mul_one]; ring
    refine ⟨hint.congr_fun (fun s hs ↦ (hfun s hs).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, heq, hma]
  obtain ⟨hint_xt, heq_xt⟩ := hslice x ht
  obtain ⟨hint_01, heq_01⟩ := hslice 0 zero_lt_one
  rw [balakrishnanNeg_def]
  have hsub := integral_sub hint_xt hint_01
  simp only [← sub_mul] at hsub
  rw [hsub, mul_sub, heq_xt, heq_01]

/-- **Unified gradient semigroup commutation** (`\label{lem:uhc-balakrishnan}`(i)): for
`[Nontrivial E]`, `α ∈ (-1, 1)`, and `f ∈ L¹(E)` with `(2π ‖ξ‖)^{-α} 𝓕 f ∈ L¹(E)`,
`∇_{x, t} (balakrishnanOp α (poissonExtension f)) =
  ∇_{x, t} (poissonExtension (spectralFracLap (-α) f))`
identically on `E × (0, ∞)`. -/
theorem fderiv_balakrishnanOp_poissonExtension_eq [Nontrivial E] {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) {f : E → ℝ} (hf : Integrable f volume)
    (hspec : Integrable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (-α) : ℝ) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (balakrishnanOp α (poissonExtension f))) (WithLp.toLp 2 (x, t)) =
      fderiv ℝ (toUpperHalfSpace (poissonExtension (spectralFracLap (-α) f)))
        (WithLp.toLp 2 (x, t)) := by
  have hev : toUpperHalfSpace (balakrishnanOp α (poissonExtension f)) =ᶠ[𝓝 (WithLp.toLp 2 (x, t))]
      fun z ↦ toUpperHalfSpace (poissonExtension (spectralFracLap (-α) f)) z -
        (if α ≠ 0 then poissonExtension (spectralFracLap (-α) f) 0 1 else 0) := by
    refine eventually_of_mem ((isOpen_upperHalfSpaceSet E).mem_nhds
      (mem_upperHalfSpaceSet_iff.mpr ht)) fun z hz ↦ ?_
    have hz_pos : 0 < z.snd := hz
    change balakrishnanOp α (poissonExtension f) z.fst z.snd =
      poissonExtension (spectralFracLap (-α) f) z.fst z.snd -
        if α ≠ 0 then poissonExtension (spectralFracLap (-α) f) 0 1 else 0
    by_cases hpos : 0 < α
    · rw [balakrishnanOp_pos hpos, ite_eq_left hpos.ne']
      exact balakrishnanNeg_poissonExtension_eq hpos hf hspec z.fst hz_pos
    · by_cases hneg : α < 0
      · rw [balakrishnanOp_neg hneg, ite_eq_left hneg.ne]
        exact balakrishnanPos_poissonExtension_eq (by linarith) (by linarith) hf hspec z.fst hz_pos
      · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        subst h0
        rw [balakrishnanOp_zero, neg_zero, ite_eq_right (not_not.mpr rfl), sub_zero,
          poissonExtension_eq_fourierInv hf z.fst hz_pos,
          show spectralFracLap 0 f = fun y ↦ (𝓕⁻ (fun ξ : E ↦
            (((2 * Real.pi * ‖ξ‖) ^ (-0 : ℝ) : ℝ) : ℂ) * 𝓕 (fun w : E ↦ (f w : ℂ)) ξ) y).re from
            funext fun y ↦ by rw [spectralFracLap_def, neg_zero],
          poissonExtension_fourierInv_eq hspec z.fst hz_pos]
        simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [hev.fderiv_eq, fderiv_sub_const]

/-- **Poisson semigroup shift identity for `balakrishnanOp α u`**
(`\label{lem:uhc-balakrishnan}`(i)): for every `α ∈ (-1, 1)` and `u ∈ ℋ^{α, 2}(E × (0, ∞))`,
the harmonic function `v := balakrishnanOp α u` satisfies
`v x (t + δ) = poissonExtension (fun y ↦ v y δ) x t` for all `δ > 0`, `x : E`, `t > 0`. -/
theorem balakrishnanOp_shift_eq_poissonExtension {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1)
    {u : E → ℝ → ℝ} (hu : MemScaledHarmonicCarleson α u) {δ : ℝ} (hδ : 0 < δ)
    (x : E) {t : ℝ} (ht : 0 < t) :
    balakrishnanOp α u x (t + δ) = poissonExtension (fun y ↦ balakrishnanOp α u y δ) x t := by
  have hHB : MemHarmonicBloch u :=
    ⟨hu.1, (harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm α hu.1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  have hv : MemHarmonicCarleson α (balakrishnanOp α u) :=
    (memScaledHarmonicCarleson_iff_memHarmonicCarleson_balakrishnanOp hα_gt hα_lt hHB).mp hu
  exact harmonicCarleson_shift_eq_poissonExtension hα_lt hv hδ x ht

/-! ### 4. Fractional Poisson extension (`e^{-t√(-Δ)} (-Δ)^{α/2} g`) -/

/-- **Exact dilation covariance of the Poisson extension**: for `c > 0`, `f : E → ℝ`, `x : E`,
`t > 0`, `poissonExtension (fun y ↦ f (c • y)) x t = poissonExtension f (c • x) (c * t)`. -/
theorem poissonExtension_comp_smul {c : ℝ} (hc : 0 < c) (f : E → ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    poissonExtension (fun y ↦ f (c • y)) x t = poissonExtension f (c • x) (c * t) := by
  set n : ℕ := finrank ℝ E
  rw [poissonExtension_def, poissonExtension_def]
  have hpk (y : E) :
      poissonKernel t (x - y) = (c ^ n : ℝ) * poissonKernel (c * t) (c • x - c • y) := by
    rw [poissonKernel_scaling ht, poissonKernel_scaling (mul_pos hc ht)]
    have hsmul : (c * t)⁻¹ • (c • x - c • y) = t⁻¹ • (x - y) := by
      rw [← smul_sub, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    rw [hsmul, ← mul_assoc]
    congr 1
    rw [Real.mul_rpow hc.le ht.le, ← Real.rpow_natCast c n, ← mul_assoc, ← Real.rpow_add hc,
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hrew : (fun y : E ↦ poissonKernel t (x - y) * f (c • y)) =
      fun y : E ↦ (c ^ n : ℝ) •
        ((fun u : E ↦ poissonKernel (c * t) (c • x - u) * f u) (c • y)) := by
    ext y
    rw [hpk y, smul_eq_mul, mul_assoc]
  rw [hrew, integral_smul,
    Measure.integral_comp_smul volume (fun u : E ↦ poissonKernel (c * t) (c • x - u) * f u) c,
    abs_of_pos (inv_pos.mpr (pow_pos hc n)), smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hc n).ne', one_mul]

/-- **Fractional Poisson extension** `e^{-t√(-Δ)} (-Δ)^{α/2} g` on `E × (0, ∞)` defined via the
vertical Balakrishnan operator `balakrishnanOp (-α) (poissonExtension g)` for `α ∈ (-1, 1)`. -/
def fractionalPoissonExtension (α : ℝ) (g : E → ℝ) : E → ℝ → ℝ :=
  balakrishnanOp (-α) (poissonExtension g)

theorem fractionalPoissonExtension_def (α : ℝ) (g : E → ℝ) :
    fractionalPoissonExtension α g = balakrishnanOp (-α) (poissonExtension g) := rfl

@[simp] theorem fractionalPoissonExtension_zero_param (g : E → ℝ) :
    fractionalPoissonExtension 0 g = poissonExtension g := by
  simp [fractionalPoissonExtension_def]

@[simp] theorem fractionalPoissonExtension_zero (α : ℝ) (x : E) (t : ℝ) :
    fractionalPoissonExtension α (0 : E → ℝ) x t = 0 := by
  have h0 : poissonExtension (0 : E → ℝ) = 0 := by
    funext y s; simp [poissonExtension_def]
  rw [fractionalPoissonExtension_def, h0, balakrishnanOp_zero_fun]

/-- **Harmonicity of `fractionalPoissonExtension α g`**: for `[Nontrivial E]`, `α < 1`, and
`g ∈ ℒ_{2, n + 2α}(E)`, `fractionalPoissonExtension α g` is harmonic on `E × (0, ∞)`. -/
theorem isHarmonicOnUpperHalfSpace_fractionalPoissonExtension [Nontrivial E] {α : ℝ}
    (hα_lt : α < 1) {g : E → ℝ} (hg : MemSquareCampanato α g) :
    IsHarmonicOnUpperHalfSpace (fractionalPoissonExtension α g) := by
  rw [fractionalPoissonExtension_def]
  exact isHarmonicOnUpperHalfSpace_balakrishnanOp_neg_of_memHarmonicCarleson hα_lt
    (memHarmonicCarleson_poissonExtension hα_lt hg)

/-- **Fourier gradient agreement for `fractionalPoissonExtension`**: for `[Nontrivial E]`,
`α ∈ (-1, 1)`, and `g ∈ L¹(E)` with `(2π ‖ξ‖)^α 𝓕 g ∈ L¹(E)`,
`∇_{x, t} (fractionalPoissonExtension α g) = ∇_{x, t} (poissonExtension (spectralFracLap α g))`
identically on `E × (0, ∞)`. -/
theorem fderiv_fractionalPoissonExtension_eq_poissonExtension_spectralFracLap [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {g : E → ℝ} (hg : Integrable g volume)
    (hspec : Integrable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) *
      𝓕 (fun y : E ↦ (g y : ℂ)) ξ) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (fractionalPoissonExtension α g)) (WithLp.toLp 2 (x, t)) =
      fderiv ℝ (toUpperHalfSpace (poissonExtension (spectralFracLap α g)))
        (WithLp.toLp 2 (x, t)) := by
  rw [fractionalPoissonExtension_def]
  have h := fderiv_balakrishnanOp_poissonExtension_eq (α := -α) (by linarith) (by linarith)
    hg (by simpa only [neg_neg] using hspec) x ht
  simpa only [neg_neg] using h

private lemma balakrishnanOp_poissonExtension_comp_smul_eventuallyEq {α c : ℝ} (hc : 0 < c)
    (f : E → ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    toUpperHalfSpace (balakrishnanOp α (poissonExtension (fun y ↦ f (c • y)))) =ᶠ[
        𝓝 (WithLp.toLp 2 (x, t))]
      toUpperHalfSpace (balakrishnanOp α (fun y s ↦ poissonExtension f (c • y) (c * s))) := by
  refine eventually_of_mem ((isOpen_upperHalfSpaceSet E).mem_nhds
    (mem_upperHalfSpaceSet_iff.mpr ht)) fun z hz ↦ ?_
  have hz_pos : 0 < z.snd := hz
  change balakrishnanOp α (poissonExtension (fun y ↦ f (c • y))) z.fst z.snd =
    balakrishnanOp α (fun y s ↦ poissonExtension f (c • y) (c * s)) z.fst z.snd
  have hderiv_eq (w : E) {σ : ℝ} (hσ : 0 < σ) :
      deriv (fun τ ↦ poissonExtension (fun y ↦ f (c • y)) w τ) σ =
        deriv (fun τ ↦ poissonExtension f (c • w) (c * τ)) σ :=
    Filter.EventuallyEq.deriv_eq <| eventually_of_mem (Ioi_mem_nhds hσ) fun τ hτ ↦
      poissonExtension_comp_smul hc f w (mem_Ioi.mp hτ)
  rw [balakrishnanOp_def, balakrishnanOp_def]
  split_ifs with hpos hneg
  · rw [balakrishnanNeg_def, balakrishnanNeg_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [poissonExtension_comp_smul hc f z.fst (by linarith [mem_Ioi.mp hs]),
      poissonExtension_comp_smul hc f 0 (by linarith [mem_Ioi.mp hs])]
  · rw [balakrishnanPos_def, balakrishnanPos_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hderiv_eq z.fst (by linarith [mem_Ioi.mp hs]),
      hderiv_eq 0 (by linarith [mem_Ioi.mp hs])]
  · exact poissonExtension_comp_smul hc f z.fst hz_pos

/-- **Isotropic dilation covariance of `fractionalPoissonExtension`**: for `[Nontrivial E]`,
`α < 1`, `c > 0`, and `g ∈ ℒ_{2, n + 2α}(E)`, the gradient of
`fractionalPoissonExtension α (fun y ↦ g (c • y))` at `(x, t)` equals
`c^{1 + α} • ∇ (fractionalPoissonExtension α g)(c • x, c * t)`. -/
theorem fderiv_fractionalPoissonExtension_comp_smul [Nontrivial E] {α c : ℝ} (hα_lt : α < 1)
    (hc : 0 < c) {g : E → ℝ} (hg : MemSquareCampanato α g) (x : E) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (toUpperHalfSpace (fractionalPoissonExtension α (fun y ↦ g (c • y))))
        (WithLp.toLp 2 (x, t)) =
      c ^ (1 + α) •
        fderiv ℝ (toUpperHalfSpace (fractionalPoissonExtension α g))
          (WithLp.toLp 2 (c • x, c * t)) := by
  have hv : MemHarmonicCarleson α (poissonExtension g) :=
    memHarmonicCarleson_poissonExtension hα_lt hg
  set C : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
    volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, τ))‖ ≤
        (C * (harmonicCarlesonSeminorm α (poissonExtension g)).toReal) * τ ^ (α - 1) := by
    intro y τ hτ
    have hle := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 y hτ
    rw [← ENNReal.ofReal_toReal hv.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    rw [← sqrt_totalGradNormSq]
    exact hle.trans_eq (by dsimp [C]; ring)
  rw [fractionalPoissonExtension_def, fractionalPoissonExtension_def,
    (balakrishnanOp_poissonExtension_comp_smul_eventuallyEq hc g x ht).fderiv_eq]
  have hdil := fderiv_balakrishnanOp_isotropicDilation (α := -α) (γ := α)
    (A := C * (harmonicCarlesonSeminorm α (poissonExtension g)).toReal) (by linarith) (by linarith)
    (by positivity) hc hv.1 hgrad x ht
  simpa only [sub_neg_eq_add] using hdil

/-- **Forward scaled harmonic Carleson bound for `fractionalPoissonExtension`**
(`\label{thm:uhc-scaled-harmonic}`(i), `\label{t31}`(i)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
there exists `C > 0` depending only on `(E, α)` such that for every `g ∈ ℒ_{2, n + 2α}(E)`,
`scaledHarmonicCarlesonSeminorm α (fractionalPoissonExtension α g) ≤
  ENNReal.ofReal C * squareCampanatoSeminorm α g`. -/
theorem scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension_le [Nontrivial E] {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato α g →
      scaledHarmonicCarlesonSeminorm α (fractionalPoissonExtension α g) ≤
        ENNReal.ofReal C * squareCampanatoSeminorm α g := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le (E := E) hα_gt hα_lt
  obtain ⟨C₂, hC₂, hbd₂⟩ := harmonicCarlesonSeminorm_poissonExtension_le (E := E) hα_lt
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {g} hg ↦ ?_⟩
  rw [fractionalPoissonExtension_def, ENNReal.ofReal_mul hC₁.le, mul_assoc]
  exact (hbd₁ (isHarmonicOnUpperHalfSpace_poissonExtension hα_lt hg)).trans
    (mul_le_mul_right (hbd₂ hg) _)

/-- **Forward membership `g ∈ ℒ_{2, n + 2α} → e^{-t√(-Δ)} (-Δ)^{α/2} g ∈ ℋ^{α, 2}`**
(`\label{thm:uhc-scaled-harmonic}`(i), `\label{t31}`(i)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
`g ∈ ℒ_{2, n + 2α}(E)` implies `fractionalPoissonExtension α g ∈ ℋ^{α, 2}(E × (0, ∞))`. -/
theorem memScaledHarmonicCarleson_fractionalPoissonExtension [Nontrivial E] {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) {g : E → ℝ} (hg : MemSquareCampanato α g) :
    MemScaledHarmonicCarleson α (fractionalPoissonExtension α g) := by
  obtain ⟨C, _, hbd⟩ := scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension_le (E := E)
    hα_gt hα_lt
  exact ⟨isHarmonicOnUpperHalfSpace_fractionalPoissonExtension hα_lt hg,
    (hbd hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)⟩

/-! ### 5. Boundary Campanato–Sobolev Carleson seminorm (`\label{l31}`(i)–(ii)) -/

/-- **Boundary Campanato–Sobolev Carleson seminorm** `‖f‖_{𝒯^{α, 2}}` (`\label{l31}`(i)):
defined for `α ∈ (-1, 1)` and `f : E → ℝ` as
`balakrishnanCarlesonSeminorm α (poissonExtension f) =
  harmonicCarlesonSeminorm α (balakrishnanOp α (poissonExtension f))`. -/
def campanatoSobolevCarlesonSeminorm (α : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  balakrishnanCarlesonSeminorm α (poissonExtension f)

theorem campanatoSobolevCarlesonSeminorm_def (α : ℝ) (f : E → ℝ) :
    campanatoSobolevCarlesonSeminorm α f =
      balakrishnanCarlesonSeminorm α (poissonExtension f) := rfl

@[simp] theorem campanatoSobolevCarlesonSeminorm_zero_param (f : E → ℝ) :
    campanatoSobolevCarlesonSeminorm 0 f = harmonicCarlesonSeminorm 0 (poissonExtension f) := by
  simp [campanatoSobolevCarlesonSeminorm_def]

@[simp] theorem campanatoSobolevCarlesonSeminorm_zero (α : ℝ) :
    campanatoSobolevCarlesonSeminorm α (0 : E → ℝ) = 0 := by
  have h0 : poissonExtension (0 : E → ℝ) = 0 := by
    funext x t; simp [poissonExtension_def]
  rw [campanatoSobolevCarlesonSeminorm_def, h0, balakrishnanCarlesonSeminorm_zero]

/-- **Boundary Campanato–Sobolev Carleson membership** (`\label{l31}`(i)–(ii)):
`f : E → ℝ` is a.e. strongly measurable with Poisson tail integrability
`∫ (1 + ‖y‖)^{-(n + 1)} |f y| < ∞` and finite `campanatoSobolevCarlesonSeminorm α f`. -/
def MemCampanatoSobolevCarleson (α : ℝ) (f : E → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume ∧
      campanatoSobolevCarlesonSeminorm α f < ⊤

theorem memCampanatoSobolevCarleson_def (α : ℝ) (f : E → ℝ) :
    MemCampanatoSobolevCarleson α f ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume ∧
          campanatoSobolevCarlesonSeminorm α f < ⊤ := Iff.rfl

@[simp] theorem memCampanatoSobolevCarleson_zero (α : ℝ) :
    MemCampanatoSobolevCarleson α (0 : E → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp, by simp⟩

/-- Every `f` in `MemCampanatoSobolevCarleson α` has harmonic Poisson extension on `E × (0, ∞)`. -/
theorem MemCampanatoSobolevCarleson.isHarmonicOnUpperHalfSpace_poissonExtension {α : ℝ}
    {f : E → ℝ} (hf : MemCampanatoSobolevCarleson α f) :
    IsHarmonicOnUpperHalfSpace (poissonExtension f) :=
  isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf.1 hf.2.1

/-- **Exact scale invariance of `campanatoSobolevCarlesonSeminorm`** (`\label{l31}`(ii)):
for `α ∈ (-1, 1)`, `c > 0`, and `f : E → ℝ` whose Poisson extension belongs to `HB(E × (0, ∞))`
(in particular whenever `poissonExtension f ∈ ℋ^{α, 2}`),
`campanatoSobolevCarlesonSeminorm α (fun x ↦ f (c • x)) = campanatoSobolevCarlesonSeminorm α f`. -/
theorem campanatoSobolevCarlesonSeminorm_comp_smul {α c : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1)
    (hc : 0 < c) {f : E → ℝ} (hf : MemHarmonicBloch (poissonExtension f)) :
    campanatoSobolevCarlesonSeminorm α (fun x ↦ f (c • x)) =
      campanatoSobolevCarlesonSeminorm α f := by
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (y, τ))‖ ≤
        (harmonicBlochSeminorm (poissonExtension f)).toReal * τ ^ ((0 : ℝ) - 1) := by
    intro y τ hτ
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).mp
      (le_harmonicBlochSeminorm (u := poissonExtension f) y hτ)
    rw [sqrt_totalGradNormSq] at h1
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr (by linarith)
  have hsame : balakrishnanCarlesonSeminorm α (poissonExtension (fun x ↦ f (c • x))) =
      balakrishnanCarlesonSeminorm α (fun y s ↦ poissonExtension f (c • y) (c * s)) := by
    rw [balakrishnanCarlesonSeminorm_def, balakrishnanCarlesonSeminorm_def,
      harmonicCarlesonSeminorm_def, harmonicCarlesonSeminorm_def]
    congr 1; refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
    congr 1; refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    congr 2; rw [totalGradNormSq_def, totalGradNormSq_def,
      (balakrishnanOp_poissonExtension_comp_smul_eventuallyEq hc f x ht.1).fderiv_eq]
  rw [campanatoSobolevCarlesonSeminorm_def, campanatoSobolevCarlesonSeminorm_def, hsame]
  exact balakrishnanCarlesonSeminorm_isotropicDilation (γ := 0)
    (A := (harmonicBlochSeminorm (poissonExtension f)).toReal)
    hα_gt (by linarith) ENNReal.toReal_nonneg hc hf.1 hgrad

/-- **Upper equivalence `‖f‖_{𝒯^{α, 2}} ≤ C ‖e^{-t√(-Δ)} f‖_{ℋ^{α, 2}}`** (`\label{l31}`(i)):
for `α ∈ (-1, 1)`, there exists `C > 0` depending only on `(E, α)` such that for every `f : E → ℝ`
with harmonic Poisson extension,
`campanatoSobolevCarlesonSeminorm α f ≤ ENNReal.ofReal C *
  scaledHarmonicCarlesonSeminorm α (poissonExtension f)`. -/
theorem campanatoSobolevCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, IsHarmonicOnUpperHalfSpace (poissonExtension f) →
      campanatoSobolevCarlesonSeminorm α f ≤
        ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α (poissonExtension f) := by
  obtain ⟨C, hC, hbd⟩ := balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm
    (E := E) hα_gt hα_lt
  exact ⟨C, hC, fun {f} hf ↦ hbd hf⟩

/-- **Lower equivalence `‖e^{-t√(-Δ)} f‖_{ℋ^{α, 2}} ≤ C ‖f‖_{𝒯^{α, 2}}`** (`\label{l31}`(i)):
for `α ∈ (-1, 1)`, there exists `C > 0` depending only on `(E, α)` such that for every `f : E → ℝ`
with `poissonExtension f ∈ HB(E × (0, ∞))`,
`scaledHarmonicCarlesonSeminorm α (poissonExtension f) ≤
  ENNReal.ofReal C * campanatoSobolevCarlesonSeminorm α f`. -/
theorem scaledHarmonicCarlesonSeminorm_poissonExtension_le_campanatoSobolev {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, MemHarmonicBloch (poissonExtension f) →
      scaledHarmonicCarlesonSeminorm α (poissonExtension f) ≤
        ENNReal.ofReal C * campanatoSobolevCarlesonSeminorm α f := by
  obtain ⟨C, hC, hbd⟩ := scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm
    (E := E) hα_gt hα_lt
  exact ⟨C, hC, fun {f} hf ↦ hbd hf⟩

/-- **Exact Fourier Carleson identification** (`\label{l31}`(i)): for `[Nontrivial E]`,
`α ∈ (-1, 1)`, and `f ∈ L¹(E)` with `(2π ‖ξ‖)^{-α} 𝓕 f ∈ L¹(E)`,
`campanatoSobolevCarlesonSeminorm α f =
  harmonicCarlesonSeminorm α (poissonExtension (spectralFracLap (-α) f))`. -/
theorem campanatoSobolevCarlesonSeminorm_eq_harmonicCarlesonSeminorm_spectralFracLap
    [Nontrivial E] {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {f : E → ℝ}
    (hf : Integrable f volume)
    (hspec : Integrable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ (-α) : ℝ) : ℂ) *
      𝓕 (fun y : E ↦ (f y : ℂ)) ξ) volume) :
    campanatoSobolevCarlesonSeminorm α f =
      harmonicCarlesonSeminorm α (poissonExtension (spectralFracLap (-α) f)) := by
  rw [campanatoSobolevCarlesonSeminorm_def, balakrishnanCarlesonSeminorm_def,
    harmonicCarlesonSeminorm_def, harmonicCarlesonSeminorm_def]
  congr 1; refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  congr 1; refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  congr 2; rw [totalGradNormSq_def, totalGradNormSq_def,
    fderiv_balakrishnanOp_poissonExtension_eq hα_gt hα_lt hf hspec x ht.1]

/-- **Non-vacuity and non-tautology witnesses** for `MemCampanatoSobolevCarleson` on a nontrivial
finite-dimensional Euclidean space `E` (`0` satisfies it; `y ↦ (1 + ‖y‖) ^ (n + 1)` fails the
Poisson tail integrability condition). -/
theorem witnesses_campanatoSobolevCarleson [Nontrivial E] (α : ℝ) :
    (∃ f : E → ℝ, MemCampanatoSobolevCarleson α f) ∧
      (∃ f : E → ℝ, ¬ MemCampanatoSobolevCarleson α f) := by
  refine ⟨⟨0, memCampanatoSobolevCarleson_zero α⟩,
    ⟨fun y ↦ (1 + ‖y‖) ^ ((finrank ℝ E : ℝ) + 1), fun h ↦ ?_⟩⟩
  have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) volume := by
    refine h.2.1.congr (.of_forall fun y ↦ ?_)
    dsimp only
    have hy : 0 < 1 + ‖y‖ := by positivity
    rw [abs_of_pos (Real.rpow_pos_of_pos hy _), ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
  have hfin : volume (Set.univ : Set E) < ⊤ :=
    (integrable_const_iff.mp h1).resolve_left one_ne_zero |>.measure_univ_lt_top
  have hv1 : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set M : ℝ := (volume (Set.univ : Set E)).toReal / (volume (ball (0 : E) 1)).toReal + 1
  have hle : ENNReal.ofReal ((max M 1) ^ finrank ℝ E) * volume (ball (0 : E) 1) ≤
      volume (Set.univ : Set E) := by
    rw [← Measure.addHaar_ball_of_pos volume (0 : E) (by positivity)]
    exact measure_mono (subset_univ _)
  have hreal := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpow : M ≤ (max M 1) ^ finrank ℝ E :=
    (le_max_left M 1).trans (le_self_pow₀ (le_max_right M 1) Module.finrank_pos.ne')
  have hbound : M * (volume (ball (0 : E) 1)).toReal ≤ (volume (Set.univ : Set E)).toReal :=
    (mul_le_mul_of_nonneg_right hpow hv1.le).trans hreal
  have hMmul : M * (volume (ball (0 : E) 1)).toReal =
      (volume (Set.univ : Set E)).toReal + (volume (ball (0 : E) 1)).toReal := by
    dsimp [M]; field_simp [hv1.ne']
  linarith

end PoissonFourier

end MeasureTheory
