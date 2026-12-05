module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sobolev Spaces, Perturbation Spaces, and Distributional Derivative Fourier Transforms

Spatial Fourier transforms in partial differential equations convention, classical 1D Sobolev
spaces $H^1(\mathbb{R})$ through $H^4(\mathbb{R})$, the weighted scattering space
$H^{4,2}(\mathbb{R})$, low-frequency Fourier perturbation spaces $X^\gamma$ and $Y^{\gamma,\delta}$,
the self-similar gauge-modulated cubic nonlinear Schrödinger equation and pseudo-conformal lens
transform, and the canonical distributional spatial-derivative Fourier transform uniting origin
jumps with symmetric improper oscillatory integrals.

## Main declarations

- **Spatial Fourier transform and classical / weighted 1D Sobolev spaces**:
  `VortexFilament.spatialFourierTransform`,
  `VortexFilament.integrable_of_integrable_one_add_sq_mul_norm_sq`,
  `VortexFilament.integral_norm_le_sqrt_pi_mul_sqrt`,
  `VortexFilament.integrable_comp_div_two_of_integrable_one_add_sq_mul_norm_sq`,
  `VortexFilament.integral_norm_comp_div_two_le`,
  `VortexFilament.IsSobolevH1`, `VortexFilament.IsSobolevH2`,
  `VortexFilament.IsSobolevH3`, `VortexFilament.IsSobolevH4`,
  `VortexFilament.IsWeightedSobolevH4`, `VortexFilament.weightedSobolevH4Norm`.
- **Self-similar gauge NLS, perturbation spaces, and small-time scattering**:
  `VortexFilament.selfSimilarGaugeNLSResidual`, `VortexFilament.SatisfiesSelfSimilarGaugeNLS`,
  `VortexFilament.selfSimilarNLS`, `VortexFilament.pdeFourierL2`,
  `VortexFilament.weightedLowFreqFourierL2`, `VortexFilament.spaceXNorm`,
  `VortexFilament.MemSpaceX`, `VortexFilament.spaceYTimeSliceNorm`, `VortexFilament.MemSpaceY`,
  `VortexFilament.pseudoConformalNLS`, `VortexFilament.memLp_conj`,
  `VortexFilament.correctedScatteringTerm`, `VortexFilament.normalizedL2ScatteringTerm`,
  `VortexFilament.normalizedScatteringTerm`,
  `VortexFilament.HasCorrectedSmallTimeScatteringBound`,
  `VortexFilament.HasNormalizedL2SmallTimeScatteringBound`,
  `VortexFilament.HasNormalizedSmallTimeScatteringBound`.
- **Symmetric improper integrals and distributional derivative Fourier transform**:
  `VortexFilament.realVecFourierTransform`, `VortexFilament.complexVecFourierTransform`,
  `VortexFilament.HasImproperIntegral`, `VortexFilament.improperIntegral`,
  `VortexFilament.originJump`, `VortexFilament.improperFourierIntegral`,
  `VortexFilament.distributionalDerivFourier`, `VortexFilament.realDistributionalDerivFourier`,
  `VortexFilament.distributionalDerivFourier_eq_I_mul_complexVecFourierTransform`,
  `VortexFilament.aestronglyMeasurable_distributionalDerivFourier_of_continuousAt`.
-/

@[expose] public section

namespace VortexFilament

/-! ### 1. Spatial Fourier Transform and Classical / Weighted 1D Sobolev Spaces -/

section SpatialFourierAndSobolev

open Filter Function MeasureTheory Set
open scoped FourierTransform Real Topology

/-- One-dimensional spatial Fourier transform in PDE convention:
$$\widehat{f}(\xi) = \int_{\mathbb{R}} e^{-i x \xi} f(x)\,dx.$$ -/
noncomputable def spatialFourierTransform (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * f x

/-- Definitional unfolding of `spatialFourierTransform`. -/
theorem spatialFourierTransform_def (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourierTransform f ξ =
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * f x := rfl

/-- Bridge connecting `spatialFourierTransform` to Mathlib's `FourierTransform.fourier` (`𝓕`):
$\widehat{f}(\xi) = (\mathcal{F} f)(\xi / (2\pi))$. -/
theorem spatialFourierTransform_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourierTransform f ξ = 𝓕 f (ξ / (2 * π)) := by
  rw [spatialFourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Bridge connecting `spatialFourierTransform` to `Fourier.fourierIntegral`. -/
theorem spatialFourierTransform_eq_fourierIntegral (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourierTransform f ξ =
      Fourier.fourierIntegral Real.fourierChar volume f (ξ / (2 * π)) := by
  rw [spatialFourierTransform_eq_fourier, Real.fourier_real_eq, Fourier.fourierIntegral_def]

/-- Integrability of $x \mapsto e^{-i x \xi} f(x)$ is equivalent to `Integrable f`. -/
lemma integrable_cexp_neg_I_mul_iff {f : ℝ → ℂ} (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * f x) ↔
      Integrable f := by
  have hconv := Real.fourierIntegral_convergent_iff (μ := volume) (f := f) (ξ / (2 * π))
  refine (integrable_congr (ae_of_all _ fun x ↦ ?_)).trans hconv
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp [hpi]

@[simp] theorem spatialFourierTransform_zero (ξ : ℝ) :
    spatialFourierTransform (fun _ ↦ 0) ξ = 0 := by simp [spatialFourierTransform_def]

@[simp] theorem spatialFourierTransform_const_mul (a : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourierTransform (fun x ↦ a * f x) ξ = a * spatialFourierTransform f ξ := by
  rw [spatialFourierTransform_def, spatialFourierTransform_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

@[simp] theorem spatialFourierTransform_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : ℝ) :
    spatialFourierTransform (fun x ↦ f x + g x) ξ =
      spatialFourierTransform f ξ + spatialFourierTransform g ξ := by
  simp only [spatialFourierTransform_def, mul_add]
  exact integral_add ((integrable_cexp_neg_I_mul_iff ξ).mpr hf)
    ((integrable_cexp_neg_I_mul_iff ξ).mpr hg)

@[simp] theorem spatialFourierTransform_neg (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourierTransform (fun x ↦ -f x) ξ = -spatialFourierTransform f ξ := by
  simp only [spatialFourierTransform_def, mul_neg, integral_neg]

/-- Uniform $L^1 \to L^\infty$ bound $\|\widehat{f}(\xi)\| \le \int_{\mathbb{R}} \|f(x)\|\,dx$. -/
theorem norm_spatialFourierTransform_le (f : ℝ → ℂ) (ξ : ℝ) :
    ‖spatialFourierTransform f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  rw [spatialFourierTransform_eq_fourier]
  exact Real.norm_fourier_le_integral_norm f (ξ / (2 * π))

/-- Dilation law $\widehat{f(c \cdot)}(\xi) = |c|^{-1} \widehat{f}(\xi / c)$ for $c \neq 0$. -/
theorem spatialFourierTransform_comp_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℂ) (ξ : ℝ) :
    spatialFourierTransform (fun x ↦ f (c * x)) ξ =
      ((|c|⁻¹ : ℝ) : ℂ) * spatialFourierTransform f (ξ / c) := by
  rw [spatialFourierTransform_def, spatialFourierTransform_def]
  have hrew : ∀ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * f (c * x) =
      Complex.exp (-Complex.I * ((c * x : ℝ) : ℂ) * ((ξ / c : ℝ) : ℂ)) * f (c * x) := fun x ↦ by
    congr 2
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    push_cast; field_simp [hcc]
  simp_rw [hrew]
  rw [Measure.integral_comp_mul_left
    (fun y ↦ Complex.exp (-Complex.I * (y : ℂ) * ((ξ / c : ℝ) : ℂ)) * f y) c,
    Complex.real_smul, abs_inv]

/-- Continuity of `spatialFourierTransform f` for `f ∈ L¹(ℝ)`. -/
theorem continuous_spatialFourierTransform {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (spatialFourierTransform f) := by
  have heq : spatialFourierTransform f = fun ξ ↦ 𝓕 f (ξ / (2 * π)) :=
    funext (spatialFourierTransform_eq_fourier f)
  rw [heq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp (continuous_id.div_const (2 * π))

private lemma norm_le_half_mul_inv_one_add_sq_add {E : Type*} [NormedAddCommGroup E]
    {c : ℝ} (hc : 0 < c) (y : ℝ) (v : E) :
    ‖v‖ ≤ (c / 2) * (1 + y ^ 2)⁻¹ + (1 / (2 * c)) * ((1 + y ^ 2) * ‖v‖ ^ 2) := by
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hdiff : (c / 2) * (1 + y ^ 2)⁻¹ + (1 / (2 * c)) * ((1 + y ^ 2) * ‖v‖ ^ 2) - ‖v‖ =
      (c - (1 + y ^ 2) * ‖v‖) ^ 2 / (2 * c * (1 + y ^ 2)) := by field_simp; ring
  linarith [div_nonneg (sq_nonneg (c - (1 + y ^ 2) * ‖v‖))
    (by positivity : 0 ≤ 2 * c * (1 + y ^ 2))]

private lemma young_optimize {I A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ c : ℝ, 0 < c → I ≤ (c / 2) * A + (1 / (2 * c)) * B) :
    I ≤ Real.sqrt A * Real.sqrt B := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · rw [Real.sqrt_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · linarith [h 1 zero_lt_one]
    · have h1 := h (B / (2 * ε)) (div_pos hBpos (by linarith))
      have hcalc : (1 / (2 * (B / (2 * ε)))) * B = ε := by field_simp [hBpos.ne', hε.ne']
      linarith
  · rcases eq_or_lt_of_le hB with rfl | hBpos
    · rw [Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := h (2 * ε / A) (div_pos (by linarith) hApos)
      have hcalc : (2 * ε / A / 2) * A = ε := by field_simp [hApos.ne']
      linarith
    · have h1 := h (Real.sqrt B / Real.sqrt A)
        (div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos))
      have hcalc : (Real.sqrt B / Real.sqrt A / 2) * A +
          (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B = Real.sqrt A * Real.sqrt B := by
        set sA := Real.sqrt A; set sB := Real.sqrt B
        have hsA : sA ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hsB : sB ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        rw [(Real.mul_self_sqrt hApos.le).symm, (Real.mul_self_sqrt hBpos.le).symm]
        field_simp [hsA, hsB]; ring
      linarith

/-- Any strongly measurable function $g : \mathbb{R} \to E$ whose weighted square
$(1 + y^2)\|g(y)\|^2$ is integrable on $\mathbb{R}$ is integrable on $\mathbb{R}$. -/
theorem integrable_of_integrable_one_add_sq_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * ‖g y‖ ^ 2)) :
    Integrable g :=
  ((integrable_inv_one_add_sq.const_mul (1 / 2 : ℝ)).add
    (hg_int.const_mul (1 / (2 * (1 : ℝ))))).mono' hg_meas
    (ae_of_all _ fun y ↦ norm_le_half_mul_inv_one_add_sq_add zero_lt_one y (g y))

/-- Weighted Cauchy–Schwarz bound:
$\int_{\mathbb{R}} \|g(y)\|\,dy \le \sqrt{\pi}\sqrt{\int_{\mathbb{R}} (1 + y^2)\|g(y)\|^2\,dy}$. -/
theorem integral_norm_le_sqrt_pi_mul_sqrt {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * ‖g y‖ ^ 2)) :
    ∫ y : ℝ, ‖g y‖ ≤ Real.sqrt π * Real.sqrt (∫ y : ℝ, (1 + y ^ 2) * ‖g y‖ ^ 2) := by
  have hg := integrable_of_integrable_one_add_sq_mul_norm_sq hg_meas hg_int
  refine young_optimize Real.pi_pos.le (integral_nonneg fun _ ↦ by positivity) fun c hc ↦ ?_
  have h1 := integrable_inv_one_add_sq.const_mul (c / 2)
  have h2 := hg_int.const_mul (1 / (2 * c))
  have hdom : Integrable (fun y : ℝ ↦
      (c / 2) * (1 + y ^ 2)⁻¹ + (1 / (2 * c)) * ((1 + y ^ 2) * ‖g y‖ ^ 2)) := h1.add h2
  have hmono := integral_mono_ae hg.norm hdom
    (ae_of_all _ fun y ↦ norm_le_half_mul_inv_one_add_sq_add hc y (g y))
  rwa [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_univ_inv_one_add_sq] at hmono

/-- Rescaled $L^1$ integrability of $x \mapsto g(x / 2)$ from weighted $L^2$ integrability. -/
theorem integrable_comp_div_two_of_integrable_one_add_sq_mul_norm_sq {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * ‖g y‖ ^ 2)) :
    Integrable (fun x : ℝ ↦ g (x / 2)) :=
  (integrable_of_integrable_one_add_sq_mul_norm_sq hg_meas hg_int).comp_div two_ne_zero

/-- Rescaled Cauchy–Schwarz bound
$\int_{\mathbb{R}} \|g(x / 2)\|\,dx \le 2\sqrt{\pi}
\sqrt{\int_{\mathbb{R}} (1 + y^2)\|g(y)\|^2\,dy}$. -/
theorem integral_norm_comp_div_two_le {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2) * ‖g y‖ ^ 2)) :
    ∫ x : ℝ, ‖g (x / 2)‖ ≤
      2 * Real.sqrt π * Real.sqrt (∫ y : ℝ, (1 + y ^ 2) * ‖g y‖ ^ 2) := by
  have hscale : ∫ x : ℝ, ‖g (x / 2)‖ = 2 * ∫ y : ℝ, ‖g y‖ := by
    simpa using Measure.integral_comp_div (fun y : ℝ ↦ ‖g y‖) (2 : ℝ)
  rw [hscale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_pi_mul_sqrt hg_meas hg_int) zero_le_two

/-- Integrability of $\|u(x)\|\,\|v(x)\|$ for $u, v \in L^2(\mathbb{R})$. -/
lemma integrable_norm_mul_norm_of_memLp {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {u : ℝ → E} {v : ℝ → F}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x : ℝ ↦ ‖u x‖ * ‖v x‖) := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine ((hu2.add hv2).const_mul (1 / 2 : ℝ)).mono'
    (hu.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]

/-- $L^2$ Cauchy–Schwarz integral bound for $\|u(x)\|\,\|v(x)\|$. -/
lemma integral_norm_mul_norm_le_sqrt_mul_sqrt {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {u : ℝ → E} {v : ℝ → F}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∫ x : ℝ, ‖u x‖ * ‖v x‖ ≤
      Real.sqrt (∫ x : ℝ, ‖u x‖ ^ 2) * Real.sqrt (∫ x : ℝ, ‖v x‖ ^ 2) := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine young_optimize (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) fun c hc ↦ ?_
  have h1 := hu2.const_mul (c / 2)
  have h2 := hv2.const_mul (1 / (2 * c))
  have hmono : ∫ x : ℝ, ‖u x‖ * ‖v x‖ ≤
      ∫ x : ℝ, (c / 2) * ‖u x‖ ^ 2 + (1 / (2 * c)) * ‖v x‖ ^ 2 := by
    refine integral_mono (integrable_norm_mul_norm_of_memLp hu hv) (h1.add h2) fun x ↦ ?_
    have hdiff : (c / 2) * ‖u x‖ ^ 2 + (1 / (2 * c)) * ‖v x‖ ^ 2 - ‖u x‖ * ‖v x‖ =
        (c * ‖u x‖ - ‖v x‖) ^ 2 / (2 * c) := by field_simp; ring
    linarith [div_nonneg (sq_nonneg (c * ‖u x‖ - ‖v x‖)) (by positivity : 0 ≤ 2 * c)]
  rwa [integral_add h1 h2, integral_const_mul, integral_const_mul] at hmono

private lemma memLp_two_comp_mul_left {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 volume) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun x : ℝ ↦ f (c * x)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul (μ := volume) hc))).mpr
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).comp_mul_left' hc)

private lemma memLp_two_conj {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (starRingEnd ℂ ∘ f) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    (by simpa [Function.comp_apply] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)

/-- Classical representative of the $1\mathrm{D}$ Sobolev space $H^1(\mathbb{R})$. -/
def IsSobolevH1 (f : ℝ → ℂ) : Prop :=
  ∃ f' : ℝ → ℂ, (∀ x, HasDerivAt f (f' x) x) ∧ MemLp f 2 volume ∧ MemLp f' 2 volume

/-- Classical representative of the $1\mathrm{D}$ Sobolev space $H^2(\mathbb{R})$. -/
def IsSobolevH2 (f : ℝ → ℂ) : Prop :=
  ∃ f' : ℝ → ℂ, (∀ x, HasDerivAt f (f' x) x) ∧ MemLp f 2 volume ∧ IsSobolevH1 f'

/-- Classical representative of the $1\mathrm{D}$ Sobolev space $H^3(\mathbb{R})$. -/
def IsSobolevH3 (f : ℝ → ℂ) : Prop :=
  ∃ f' : ℝ → ℂ, (∀ x, HasDerivAt f (f' x) x) ∧ MemLp f 2 volume ∧ IsSobolevH2 f'

/-- Classical representative of the $1\mathrm{D}$ Sobolev space $H^4(\mathbb{R})$. -/
def IsSobolevH4 (f : ℝ → ℂ) : Prop :=
  ∃ f' : ℝ → ℂ, (∀ x, HasDerivAt f (f' x) x) ∧ MemLp f 2 volume ∧ IsSobolevH3 f'

private lemma exists_hasDerivAt_iff {P : (ℝ → ℂ) → Prop} (f : ℝ → ℂ) :
    (∃ f' : ℝ → ℂ, (∀ x, HasDerivAt f (f' x) x) ∧ MemLp f 2 volume ∧ P f') ↔
      Differentiable ℝ f ∧ MemLp f 2 volume ∧ P (deriv f) := by
  constructor
  · rintro ⟨f', hf', hlp, hP⟩
    have hd : deriv f = f' := funext fun x ↦ (hf' x).deriv
    exact ⟨fun x ↦ (hf' x).differentiableAt, hlp, hd ▸ hP⟩
  · rintro ⟨hd, hlp, hP⟩
    exact ⟨deriv f, fun x ↦ (hd x).hasDerivAt, hlp, hP⟩

@[simp] theorem isSobolevH1_iff (f : ℝ → ℂ) :
    IsSobolevH1 f ↔ Differentiable ℝ f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume :=
  exists_hasDerivAt_iff f

@[simp] theorem isSobolevH2_iff (f : ℝ → ℂ) :
    IsSobolevH2 f ↔ Differentiable ℝ f ∧ MemLp f 2 volume ∧ IsSobolevH1 (deriv f) :=
  exists_hasDerivAt_iff f

@[simp] theorem isSobolevH3_iff (f : ℝ → ℂ) :
    IsSobolevH3 f ↔ Differentiable ℝ f ∧ MemLp f 2 volume ∧ IsSobolevH2 (deriv f) :=
  exists_hasDerivAt_iff f

@[simp] theorem isSobolevH4_iff (f : ℝ → ℂ) :
    IsSobolevH4 f ↔ Differentiable ℝ f ∧ MemLp f 2 volume ∧ IsSobolevH3 (deriv f) :=
  exists_hasDerivAt_iff f

/-- Differentiability of `f` on `ℝ` from `IsSobolevH1 f`. -/
theorem IsSobolevH1.differentiable {f : ℝ → ℂ} (hf : IsSobolevH1 f) : Differentiable ℝ f :=
  ((isSobolevH1_iff f).mp hf).1

/-- Pointwise `HasDerivAt f (deriv f x) x` from `IsSobolevH1 f`. -/
theorem IsSobolevH1.hasDerivAt_deriv {f : ℝ → ℂ} (hf : IsSobolevH1 f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable x).hasDerivAt

/-- Continuity of `f` from `IsSobolevH1 f`. -/
theorem IsSobolevH1.continuous {f : ℝ → ℂ} (hf : IsSobolevH1 f) : Continuous f :=
  hf.differentiable.continuous

/-- $L^2(\mathbb{R})$ membership of `f` from `IsSobolevH1 f`. -/
theorem IsSobolevH1.memLp {f : ℝ → ℂ} (hf : IsSobolevH1 f) : MemLp f 2 volume :=
  ((isSobolevH1_iff f).mp hf).2.1

/-- $L^2(\mathbb{R})$ membership of `deriv f` from `IsSobolevH1 f`. -/
theorem IsSobolevH1.memLp_deriv {f : ℝ → ℂ} (hf : IsSobolevH1 f) : MemLp (deriv f) 2 volume :=
  ((isSobolevH1_iff f).mp hf).2.2

/-- `deriv f ∈ H¹(ℝ)` from `IsSobolevH2 f`. -/
theorem IsSobolevH2.isSobolevH1_deriv {f : ℝ → ℂ} (hf : IsSobolevH2 f) :
    IsSobolevH1 (deriv f) := ((isSobolevH2_iff f).mp hf).2.2

/-- Inclusion `H²(ℝ) ⊆ H¹(ℝ)`. -/
theorem IsSobolevH2.isSobolevH1 {f : ℝ → ℂ} (hf : IsSobolevH2 f) : IsSobolevH1 f := by
  rcases (isSobolevH2_iff f).mp hf with ⟨hdiff, hlp, hd⟩
  exact (isSobolevH1_iff f).mpr ⟨hdiff, hlp, hd.memLp⟩

/-- Continuity of `deriv f` from `IsSobolevH2 f`. -/
theorem IsSobolevH2.continuous_deriv {f : ℝ → ℂ} (hf : IsSobolevH2 f) :
    Continuous (deriv f) := hf.isSobolevH1_deriv.continuous

/-- `deriv f ∈ H²(ℝ)` from `IsSobolevH3 f`. -/
theorem IsSobolevH3.isSobolevH2_deriv {f : ℝ → ℂ} (hf : IsSobolevH3 f) :
    IsSobolevH2 (deriv f) := ((isSobolevH3_iff f).mp hf).2.2

/-- Inclusion `H³(ℝ) ⊆ H²(ℝ)`. -/
theorem IsSobolevH3.isSobolevH2 {f : ℝ → ℂ} (hf : IsSobolevH3 f) : IsSobolevH2 f := by
  rcases (isSobolevH3_iff f).mp hf with ⟨hdiff, hlp, hd⟩
  exact (isSobolevH2_iff f).mpr ⟨hdiff, hlp, hd.isSobolevH1⟩

/-- Inclusion `H³(ℝ) ⊆ H¹(ℝ)`. -/
theorem IsSobolevH3.isSobolevH1 {f : ℝ → ℂ} (hf : IsSobolevH3 f) : IsSobolevH1 f :=
  hf.isSobolevH2.isSobolevH1

/-- `deriv f ∈ H³(ℝ)` from `IsSobolevH4 f`. -/
theorem IsSobolevH4.isSobolevH3_deriv {f : ℝ → ℂ} (hf : IsSobolevH4 f) :
    IsSobolevH3 (deriv f) := ((isSobolevH4_iff f).mp hf).2.2

/-- Inclusion `H⁴(ℝ) ⊆ H³(ℝ)`. -/
theorem IsSobolevH4.isSobolevH3 {f : ℝ → ℂ} (hf : IsSobolevH4 f) : IsSobolevH3 f := by
  rcases (isSobolevH4_iff f).mp hf with ⟨hdiff, hlp, hd⟩
  exact (isSobolevH3_iff f).mpr ⟨hdiff, hlp, hd.isSobolevH2⟩

/-- Inclusion `H⁴(ℝ) ⊆ H²(ℝ)`. -/
theorem IsSobolevH4.isSobolevH2 {f : ℝ → ℂ} (hf : IsSobolevH4 f) : IsSobolevH2 f :=
  hf.isSobolevH3.isSobolevH2

/-- Inclusion `H⁴(ℝ) ⊆ H¹(ℝ)`. -/
theorem IsSobolevH4.isSobolevH1 {f : ℝ → ℂ} (hf : IsSobolevH4 f) : IsSobolevH1 f :=
  hf.isSobolevH3.isSobolevH1

/-- Closure of `IsSobolevH1` under complex conjugation. -/
theorem IsSobolevH1.conj {f : ℝ → ℂ} (hf : IsSobolevH1 f) : IsSobolevH1 (starRingEnd ℂ ∘ f) := by
  rcases hf with ⟨f', hf', hlp, hlp'⟩
  exact ⟨starRingEnd ℂ ∘ f', fun x ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hf' x),
    memLp_two_conj hlp, memLp_two_conj hlp'⟩

/-- Closure of `IsSobolevH2` under complex conjugation. -/
theorem IsSobolevH2.conj {f : ℝ → ℂ} (hf : IsSobolevH2 f) : IsSobolevH2 (starRingEnd ℂ ∘ f) := by
  rcases hf with ⟨f', hf', hlp, hh1⟩
  exact ⟨starRingEnd ℂ ∘ f', fun x ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hf' x),
    memLp_two_conj hlp, hh1.conj⟩

/-- Closure of `IsSobolevH3` under complex conjugation. -/
theorem IsSobolevH3.conj {f : ℝ → ℂ} (hf : IsSobolevH3 f) : IsSobolevH3 (starRingEnd ℂ ∘ f) := by
  rcases hf with ⟨f', hf', hlp, hh2⟩
  exact ⟨starRingEnd ℂ ∘ f', fun x ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hf' x),
    memLp_two_conj hlp, hh2.conj⟩

/-- Closure of `IsSobolevH4` under complex conjugation. -/
theorem IsSobolevH4.conj {f : ℝ → ℂ} (hf : IsSobolevH4 f) : IsSobolevH4 (starRingEnd ℂ ∘ f) := by
  rcases hf with ⟨f', hf', hlp, hh3⟩
  exact ⟨starRingEnd ℂ ∘ f', fun x ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hf' x),
    memLp_two_conj hlp, hh3.conj⟩

/-- Closure of `IsSobolevH1` under scalar multiplication. -/
theorem IsSobolevH1.const_mul {f : ℝ → ℂ} (hf : IsSobolevH1 f) (a : ℂ) :
    IsSobolevH1 (fun x ↦ a * f x) := by
  rcases hf with ⟨f', hf', hlp, hlp'⟩
  exact ⟨fun x ↦ a * f' x, fun x ↦ (hf' x).const_mul a, hlp.const_mul a, hlp'.const_mul a⟩

/-- Closure of `IsSobolevH2` under scalar multiplication. -/
theorem IsSobolevH2.const_mul {f : ℝ → ℂ} (hf : IsSobolevH2 f) (a : ℂ) :
    IsSobolevH2 (fun x ↦ a * f x) := by
  rcases hf with ⟨f', hf', hlp, hh1⟩
  exact ⟨fun x ↦ a * f' x, fun x ↦ (hf' x).const_mul a, hlp.const_mul a, hh1.const_mul a⟩

/-- Closure of `IsSobolevH3` under scalar multiplication. -/
theorem IsSobolevH3.const_mul {f : ℝ → ℂ} (hf : IsSobolevH3 f) (a : ℂ) :
    IsSobolevH3 (fun x ↦ a * f x) := by
  rcases hf with ⟨f', hf', hlp, hh2⟩
  exact ⟨fun x ↦ a * f' x, fun x ↦ (hf' x).const_mul a, hlp.const_mul a, hh2.const_mul a⟩

/-- Closure of `IsSobolevH4` under scalar multiplication. -/
theorem IsSobolevH4.const_mul {f : ℝ → ℂ} (hf : IsSobolevH4 f) (a : ℂ) :
    IsSobolevH4 (fun x ↦ a * f x) := by
  rcases hf with ⟨f', hf', hlp, hh3⟩
  exact ⟨fun x ↦ a * f' x, fun x ↦ (hf' x).const_mul a, hlp.const_mul a, hh3.const_mul a⟩

/-- Closure of `IsSobolevH1` under addition. -/
theorem IsSobolevH1.add {f g : ℝ → ℂ} (hf : IsSobolevH1 f) (hg : IsSobolevH1 g) :
    IsSobolevH1 (fun x ↦ f x + g x) := by
  rcases hf with ⟨f', hf', hlp, hlp'⟩; rcases hg with ⟨g', hg', glp, glp'⟩
  exact ⟨fun x ↦ f' x + g' x, fun x ↦ (hf' x).add (hg' x), hlp.add glp, hlp'.add glp'⟩

/-- Closure of `IsSobolevH2` under addition. -/
theorem IsSobolevH2.add {f g : ℝ → ℂ} (hf : IsSobolevH2 f) (hg : IsSobolevH2 g) :
    IsSobolevH2 (fun x ↦ f x + g x) := by
  rcases hf with ⟨f', hf', hlp, hh1⟩; rcases hg with ⟨g', hg', glp, gh1⟩
  exact ⟨fun x ↦ f' x + g' x, fun x ↦ (hf' x).add (hg' x), hlp.add glp, hh1.add gh1⟩

/-- Closure of `IsSobolevH3` under addition. -/
theorem IsSobolevH3.add {f g : ℝ → ℂ} (hf : IsSobolevH3 f) (hg : IsSobolevH3 g) :
    IsSobolevH3 (fun x ↦ f x + g x) := by
  rcases hf with ⟨f', hf', hlp, hh2⟩; rcases hg with ⟨g', hg', glp, gh2⟩
  exact ⟨fun x ↦ f' x + g' x, fun x ↦ (hf' x).add (hg' x), hlp.add glp, hh2.add gh2⟩

/-- Closure of `IsSobolevH4` under addition. -/
theorem IsSobolevH4.add {f g : ℝ → ℂ} (hf : IsSobolevH4 f) (hg : IsSobolevH4 g) :
    IsSobolevH4 (fun x ↦ f x + g x) := by
  rcases hf with ⟨f', hf', hlp, hh3⟩; rcases hg with ⟨g', hg', glp, gh3⟩
  exact ⟨fun x ↦ f' x + g' x, fun x ↦ (hf' x).add (hg' x), hlp.add glp, hh3.add gh3⟩

/-- Closure of `IsSobolevH1` under negation. -/
theorem IsSobolevH1.neg {f : ℝ → ℂ} (hf : IsSobolevH1 f) : IsSobolevH1 (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

/-- Closure of `IsSobolevH2` under negation. -/
theorem IsSobolevH2.neg {f : ℝ → ℂ} (hf : IsSobolevH2 f) : IsSobolevH2 (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

/-- Closure of `IsSobolevH3` under negation. -/
theorem IsSobolevH3.neg {f : ℝ → ℂ} (hf : IsSobolevH3 f) : IsSobolevH3 (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

/-- Closure of `IsSobolevH4` under negation. -/
theorem IsSobolevH4.neg {f : ℝ → ℂ} (hf : IsSobolevH4 f) : IsSobolevH4 (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

private lemma hasDerivAt_comp_mul_left {f f' : ℝ → ℂ} (hf' : ∀ x, HasDerivAt f (f' x) x)
    (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ f (c * y)) ((c : ℂ) * f' (c * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
  simpa [Function.comp_def, Complex.real_smul] using (hf' (c * x)).scomp x h1

/-- Closure of `IsSobolevH1` under nonzero spatial dilation `x ↦ f (c * x)`. -/
theorem IsSobolevH1.comp_mul_left {f : ℝ → ℂ} (hf : IsSobolevH1 f) {c : ℝ} (hc : c ≠ 0) :
    IsSobolevH1 (fun x : ℝ ↦ f (c * x)) := by
  rcases hf with ⟨f', hf', hlp, hlp'⟩
  exact ⟨fun x ↦ (c : ℂ) * f' (c * x), hasDerivAt_comp_mul_left hf' c,
    memLp_two_comp_mul_left hlp hc, (memLp_two_comp_mul_left hlp' hc).const_mul (c : ℂ)⟩

/-- Closure of `IsSobolevH2` under nonzero spatial dilation `x ↦ f (c * x)`. -/
theorem IsSobolevH2.comp_mul_left {f : ℝ → ℂ} (hf : IsSobolevH2 f) {c : ℝ} (hc : c ≠ 0) :
    IsSobolevH2 (fun x : ℝ ↦ f (c * x)) := by
  rcases hf with ⟨f', hf', hlp, hh1⟩
  exact ⟨fun x ↦ (c : ℂ) * f' (c * x), hasDerivAt_comp_mul_left hf' c,
    memLp_two_comp_mul_left hlp hc, (hh1.comp_mul_left hc).const_mul (c : ℂ)⟩

/-- Closure of `IsSobolevH3` under nonzero spatial dilation `x ↦ f (c * x)`. -/
theorem IsSobolevH3.comp_mul_left {f : ℝ → ℂ} (hf : IsSobolevH3 f) {c : ℝ} (hc : c ≠ 0) :
    IsSobolevH3 (fun x : ℝ ↦ f (c * x)) := by
  rcases hf with ⟨f', hf', hlp, hh2⟩
  exact ⟨fun x ↦ (c : ℂ) * f' (c * x), hasDerivAt_comp_mul_left hf' c,
    memLp_two_comp_mul_left hlp hc, (hh2.comp_mul_left hc).const_mul (c : ℂ)⟩

/-- Closure of `IsSobolevH4` under nonzero spatial dilation `x ↦ f (c * x)`. -/
theorem IsSobolevH4.comp_mul_left {f : ℝ → ℂ} (hf : IsSobolevH4 f) {c : ℝ} (hc : c ≠ 0) :
    IsSobolevH4 (fun x : ℝ ↦ f (c * x)) := by
  rcases hf with ⟨f', hf', hlp, hh3⟩
  exact ⟨fun x ↦ (c : ℂ) * f' (c * x), hasDerivAt_comp_mul_left hf' c,
    memLp_two_comp_mul_left hlp hc, (hh3.comp_mul_left hc).const_mul (c : ℂ)⟩

private lemma hasDerivAt_norm_sq_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ ‖f y‖ ^ 2) (2 * (f x * starRingEnd ℂ f').re) x := by
  have hsum := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf |>.fun_pow 2).fun_add
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf |>.fun_pow 2)
  dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hsum
  have hfun : (fun y : ℝ ↦ (f y).re ^ 2 + (f y).im ^ 2) = fun y : ℝ ↦ ‖f y‖ ^ 2 := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hder : ((2 : ℕ) : ℝ) * (f x).re ^ (2 - 1) * f'.re +
      ((2 : ℕ) : ℝ) * (f x).im ^ (2 - 1) * f'.im = 2 * (f x * starRingEnd ℂ f').re := by
    simp [Complex.mul_re]; ring
  rwa [hfun, hder] at hsum

private lemma abs_two_mul_re_mul_conj_le (z w : ℂ) :
    |2 * (z * starRingEnd ℂ w).re| ≤ 2 * (‖z‖ * ‖w‖) := by
  rw [abs_mul, abs_of_nonneg zero_le_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc |(z * starRingEnd ℂ w).re| ≤ ‖z * starRingEnd ℂ w‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]

private lemma integrable_deriv_norm_sq {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    Integrable (fun x : ℝ ↦ 2 * (f x * starRingEnd ℂ (deriv f x)).re) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ 2 * (f x * starRingEnd ℂ (deriv f x)).re) volume :=
    (Complex.reCLM.continuous.comp_aestronglyMeasurable
      (hf.memLp.aestronglyMeasurable.mul
        (memLp_two_conj hf.memLp_deriv).aestronglyMeasurable)).const_mul 2
  exact ((integrable_norm_mul_norm_of_memLp hf.memLp hf.memLp_deriv).const_mul 2).mono' hmeas
    (ae_of_all _ fun x ↦ abs_two_mul_re_mul_conj_le (f x) (deriv f x))

/-- **1D Sobolev Embedding ($+\infty$ limit)**: every $f \in H^1(\mathbb{R})$ satisfies
$f(x) \to 0$ as $x \to +\infty$. -/
theorem IsSobolevH1.tendsto_atTop_zero {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    Tendsto f atTop (𝓝 0) := by
  have hsq_int := (memLp_two_iff_integrable_sq_norm hf.memLp.aestronglyMeasurable).mp hf.memLp
  have hsq_lim : Tendsto (fun x : ℝ ↦ ‖f x‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ ↦ hasDerivAt_norm_sq_of_hasDerivAt (hf.hasDerivAt_deriv x))
      (integrable_deriv_norm_sq hf).integrableOn hsq_int.integrableOn
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

/-- **1D Sobolev Embedding ($-\infty$ limit)**: every $f \in H^1(\mathbb{R})$ satisfies
$f(x) \to 0$ as $x \to -\infty$. -/
theorem IsSobolevH1.tendsto_atBot_zero {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    Tendsto f atBot (𝓝 0) := by
  have hneg : IsSobolevH1 (fun x : ℝ ↦ f (-x)) := by
    simpa using hf.comp_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
  simpa [Function.comp_def] using hneg.tendsto_atTop_zero.comp tendsto_neg_atBot_atTop

/-- **Sharp 1D Sobolev $L^\infty$ inequality**:
$\|f(x)\|^2 \le \|f\|_{L^2(\mathbb{R})} \|f'\|_{L^2(\mathbb{R})}$. -/
theorem IsSobolevH1.norm_sq_le_sqrt_mul_sqrt {f : ℝ → ℂ} (hf : IsSobolevH1 f) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ Real.sqrt (∫ y : ℝ, ‖f y‖ ^ 2) * Real.sqrt (∫ y : ℝ, ‖deriv f y‖ ^ 2) := by
  let g' : ℝ → ℝ := fun y ↦ 2 * (f y * starRingEnd ℂ (deriv f y)).re
  have hg'_int : Integrable g' := integrable_deriv_norm_sq hf
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ ‖f t‖ ^ 2) (g' y) y :=
    fun y ↦ hasDerivAt_norm_sq_of_hasDerivAt (hf.hasDerivAt_deriv y)
  have htop : Tendsto (fun t : ℝ ↦ ‖f t‖ ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp
      (tendsto_zero_iff_norm_tendsto_zero.mp hf.tendsto_atTop_zero)
  have hbot : Tendsto (fun t : ℝ ↦ ‖f t‖ ^ 2) atBot (𝓝 0) := by
    simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp
      (tendsto_zero_iff_norm_tendsto_zero.mp hf.tendsto_atBot_zero)
  have hIoi : ∫ y in Ioi x, g' y = 0 - ‖f x‖ ^ 2 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y) hg'_int.integrableOn htop
  have hIic : ∫ y in Iic x, g' y = ‖f x‖ ^ 2 - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hderiv y) hg'_int.integrableOn hbot
  have h1 : ‖f x‖ ^ 2 ≤ ∫ y in Ioi x, ‖g' y‖ := by
    have hle : -(∫ y in Ioi x, g' y) ≤ ‖∫ y in Ioi x, g' y‖ := neg_le_abs _
    linarith [norm_integral_le_integral_norm (f := g') (μ := volume.restrict (Ioi x))]
  have h2 : ‖f x‖ ^ 2 ≤ ∫ y in Iic x, ‖g' y‖ := by
    have hle : ∫ y in Iic x, g' y ≤ ‖∫ y in Iic x, g' y‖ := le_abs_self _
    linarith [norm_integral_le_integral_norm (f := g') (μ := volume.restrict (Iic x))]
  have hsum : (∫ y in Iic x, ‖g' y‖) + (∫ y in Ioi x, ‖g' y‖) = ∫ y : ℝ, ‖g' y‖ := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg'_int.norm.integrableOn hg'_int.norm.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hbound : ∫ y : ℝ, ‖g' y‖ ≤ 2 * ∫ y : ℝ, ‖f y‖ * ‖deriv f y‖ := by
    rw [← integral_const_mul]
    exact integral_mono hg'_int.norm
      ((integrable_norm_mul_norm_of_memLp hf.memLp hf.memLp_deriv).const_mul 2)
      fun y ↦ abs_two_mul_re_mul_conj_le (f y) (deriv f y)
  linarith [integral_norm_mul_norm_le_sqrt_mul_sqrt hf.memLp hf.memLp_deriv]

/-- Additive Sobolev $L^\infty$ bound $\|f(x)\|^2 \le \|f\|_{L^2}^2 + \|f'\|_{L^2}^2$. -/
theorem IsSobolevH1.norm_sq_le {f : ℝ → ℂ} (hf : IsSobolevH1 f) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ (∫ y : ℝ, ‖f y‖ ^ 2) + ∫ y : ℝ, ‖deriv f y‖ ^ 2 := by
  have hA : 0 ≤ ∫ y : ℝ, ‖f y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ y : ℝ, ‖deriv f y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq := sq_nonneg (Real.sqrt (∫ y : ℝ, ‖f y‖ ^ 2) - Real.sqrt (∫ y : ℝ, ‖deriv f y‖ ^ 2))
  nlinarith [hf.norm_sq_le_sqrt_mul_sqrt x, Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- Uniform boundedness of every $f \in H^1(\mathbb{R})$ on $\mathbb{R}$. -/
theorem IsSobolevH1.exists_norm_le {f : ℝ → ℂ} (hf : IsSobolevH1 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f x‖ ≤ M := by
  refine ⟨Real.sqrt ((∫ y : ℝ, ‖f y‖ ^ 2) + ∫ y : ℝ, ‖deriv f y‖ ^ 2), Real.sqrt_nonneg _,
    fun x ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (f x))]
  exact Real.sqrt_le_sqrt (hf.norm_sq_le x)

/-- Weighted Sobolev scattering space $H^{4,2}(\mathbb{R})$ consisting of $f \in H^4(\mathbb{R})$
with $(1 + x^2)^2 \sum_{k=0}^4 \|\partial_x^k f(x)\|^2 \in L^1(\mathbb{R})$. -/
def IsWeightedSobolevH4 (f : ℝ → ℂ) : Prop :=
  IsSobolevH4 f ∧
    Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ 2 *
      (‖f x‖ ^ 2 + ‖deriv f x‖ ^ 2 + ‖deriv (deriv f) x‖ ^ 2 +
        ‖deriv (deriv (deriv f)) x‖ ^ 2 + ‖deriv (deriv (deriv (deriv f))) x‖ ^ 2))

@[simp] theorem isWeightedSobolevH4_iff (f : ℝ → ℂ) :
    IsWeightedSobolevH4 f ↔
      IsSobolevH4 f ∧
        Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ 2 *
          (‖f x‖ ^ 2 + ‖deriv f x‖ ^ 2 + ‖deriv (deriv f) x‖ ^ 2 +
            ‖deriv (deriv (deriv f)) x‖ ^ 2 + ‖deriv (deriv (deriv (deriv f))) x‖ ^ 2)) := Iff.rfl

/-- Weighted $H^{4,2}(\mathbb{R})$ norm
$\left(\int_{\mathbb{R}} (1 + x^2)^2 \sum_{k=0}^4 \|\partial_x^k f(x)\|^2\,dx\right)^{1/2}$. -/
noncomputable def weightedSobolevH4Norm (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x : ℝ, (1 + x ^ 2) ^ 2 *
    (‖f x‖ ^ 2 + ‖deriv f x‖ ^ 2 + ‖deriv (deriv f) x‖ ^ 2 +
      ‖deriv (deriv (deriv f)) x‖ ^ 2 + ‖deriv (deriv (deriv (deriv f))) x‖ ^ 2))

/-- Definitional unfolding of `weightedSobolevH4Norm`. -/
theorem weightedSobolevH4Norm_def (f : ℝ → ℂ) :
    weightedSobolevH4Norm f =
      Real.sqrt (∫ x : ℝ, (1 + x ^ 2) ^ 2 *
        (‖f x‖ ^ 2 + ‖deriv f x‖ ^ 2 + ‖deriv (deriv f) x‖ ^ 2 +
          ‖deriv (deriv (deriv f)) x‖ ^ 2 + ‖deriv (deriv (deriv (deriv f))) x‖ ^ 2)) := rfl

/-- Nonnegativity of `weightedSobolevH4Norm`. -/
lemma weightedSobolevH4Norm_nonneg (f : ℝ → ℂ) : 0 ≤ weightedSobolevH4Norm f :=
  Real.sqrt_nonneg _

/-- The zero function belongs to `IsSobolevH4`. -/
theorem isSobolevH4_zero : IsSobolevH4 (fun _ : ℝ ↦ (0 : ℂ)) :=
  ⟨0, fun _ ↦ hasDerivAt_const _ _, MemLp.zero, 0, fun _ ↦ hasDerivAt_const _ _, MemLp.zero,
    0, fun _ ↦ hasDerivAt_const _ _, MemLp.zero, 0, fun _ ↦ hasDerivAt_const _ _, MemLp.zero,
    MemLp.zero⟩

/-- The zero function belongs to `IsSobolevH3`. -/
theorem isSobolevH3_zero : IsSobolevH3 (fun _ : ℝ ↦ (0 : ℂ)) := isSobolevH4_zero.isSobolevH3

/-- The zero function belongs to `IsWeightedSobolevH4`. -/
theorem isWeightedSobolevH4_zero : IsWeightedSobolevH4 (fun _ : ℝ ↦ (0 : ℂ)) := by
  refine ⟨isSobolevH4_zero, ?_⟩
  have h0 : deriv (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext fun x ↦ deriv_const x 0
  simp [h0]

@[simp] theorem weightedSobolevH4Norm_zero : weightedSobolevH4Norm (fun _ : ℝ ↦ (0 : ℂ)) = 0 := by
  have h0 : deriv (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext fun x ↦ deriv_const x 0
  simp [weightedSobolevH4Norm, h0]

end SpatialFourierAndSobolev

/-! ### 2. Self-Similar Gauge NLS, Perturbation Spaces, and Small-Time Scattering -/

section PerturbationSpacesAndScattering

open Complex MeasureTheory
open scoped ENNReal FourierTransform Topology

/-- Algebraic PDE residual $i \psi_t + \psi_{xx} + \sigma (|\psi|^2 - a^2 / t) \psi / 2$ for the
self-similar gauge-modulated $1\mathrm{D}$ cubic NLS equation. -/
noncomputable def selfSimilarGaugeNLSResidual (σ a t : ℝ) (ψ ψ_t ψ_xx : ℂ) : ℂ :=
  I * ψ_t + ψ_xx + ((σ * (Complex.normSq ψ - a ^ 2 / t) / 2 : ℝ) : ℂ) * ψ

/-- Unfolding lemma for `selfSimilarGaugeNLSResidual`. -/
theorem selfSimilarGaugeNLSResidual_def (σ a t : ℝ) (ψ ψ_t ψ_xx : ℂ) :
    selfSimilarGaugeNLSResidual σ a t ψ ψ_t ψ_xx =
      I * ψ_t + ψ_xx + ((σ * (Complex.normSq ψ - a ^ 2 / t) / 2 : ℝ) : ℂ) * ψ := rfl

/-- Pointwise PDE predicate for $i \psi_t + \psi_{xx} + \sigma (|\psi|^2 - a^2 / t) \psi / 2 = 0$,
including explicit $t \neq 0$ and classical first temporal and second spatial differentiability. -/
def SatisfiesSelfSimilarGaugeNLS (σ a : ℝ) (ψ : ℝ → ℝ → ℂ) (t x : ℝ) : Prop :=
  t ≠ 0 ∧
    DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
    DifferentiableAt ℝ (ψ t) x ∧
    DifferentiableAt ℝ (deriv (ψ t)) x ∧
    selfSimilarGaugeNLSResidual σ a t (ψ t x)
      (deriv (fun s ↦ ψ s x) t) (deriv (deriv (ψ t)) x) = 0

@[simp] theorem satisfiesSelfSimilarGaugeNLS_iff {σ a : ℝ} {ψ : ℝ → ℝ → ℂ} {t x : ℝ} :
    SatisfiesSelfSimilarGaugeNLS σ a ψ t x ↔
      t ≠ 0 ∧
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
        DifferentiableAt ℝ (ψ t) x ∧
        DifferentiableAt ℝ (deriv (ψ t)) x ∧
        selfSimilarGaugeNLSResidual σ a t (ψ t x)
          (deriv (fun s ↦ ψ s x) t) (deriv (deriv (ψ t)) x) = 0 := Iff.rfl

/-- Fundamental self-similar profile $\psi_a(t, x) = a \frac{e^{i x^2 / (4t)}}{\sqrt{t}}$. -/
noncomputable def selfSimilarNLS (a t x : ℝ) : ℂ :=
  (a : ℂ) * (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ))

/-- Unfolding lemma for `selfSimilarNLS`. -/
theorem selfSimilarNLS_def (a t x : ℝ) :
    selfSimilarNLS a t x =
      (a : ℂ) * (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)) := rfl

@[simp] theorem selfSimilarNLS_zero_param (t x : ℝ) : selfSimilarNLS 0 t x = 0 := by
  simp [selfSimilarNLS]

@[simp] theorem selfSimilarNLS_zero_space (a t : ℝ) :
    selfSimilarNLS a t 0 = (a : ℂ) / (Real.sqrt t : ℂ) := by
  simp [selfSimilarNLS, div_eq_mul_inv]

/-- $L^2$-Plancherel spatial Fourier transform in PDE convention:
$\widehat{f}^{\mathrm{PDE}}(\xi) = (\mathcal{F} f)(\xi / (2\pi))$ for $f \in L^2(\mathbb{R})$. -/
noncomputable def pdeFourierL2 (f : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) : ℂ :=
  (𝓕 f) (ξ / (2 * Real.pi))

/-- Definitional unfolding of `pdeFourierL2`. -/
theorem pdeFourierL2_def (f : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) :
    pdeFourierL2 f ξ = (𝓕 f) (ξ / (2 * Real.pi)) := rfl

/-- Scaling by `(2 * Real.pi)⁻¹` is quasi-measure-preserving for Lebesgue measure on `ℝ`. -/
lemma quasiMeasurePreserving_div_two_pi :
    QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ / (2 * Real.pi)) volume volume := by
  have hr : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have h := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hr
  have hfun : ((2 * Real.pi)⁻¹ • · : ℝ → ℝ) = fun ξ ↦ ξ / (2 * Real.pi) := by
    ext ξ; rw [smul_eq_mul, div_eq_inv_mul]
  rwa [hfun] at h

/-- Almost-everywhere vanishing of `pdeFourierL2 0`. -/
theorem pdeFourierL2_zero_ae : pdeFourierL2 0 =ᵐ[volume] 0 := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (0 : Lp ℂ 2 (volume : Measure ℝ))
  have hG : G = 0 := (Lp.fourierTransformₗᵢ ℝ ℂ).map_zero
  have h0 : (G : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
    rw [hG]; exact Lp.coeFn_zero ℂ 2 volume
  exact quasiMeasurePreserving_div_two_pi.ae_eq_comp h0

/-- Weighted low-frequency $L^\infty$ seminorm
$\||\xi|^{2\gamma} \widehat{f}(\xi)\|_{L^\infty(\xi^2 \le 1)} \in [0, \infty]$. -/
noncomputable def weightedLowFreqFourierL2 (γ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  eLpNorm (fun ξ : ℝ ↦ ((|ξ| ^ (2 * γ) : ℝ) : ℂ) * pdeFourierL2 f ξ)
    ⊤ (volume.restrict {ξ : ℝ | ξ ^ 2 ≤ 1})

/-- Definitional unfolding of `weightedLowFreqFourierL2`. -/
theorem weightedLowFreqFourierL2_def (γ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weightedLowFreqFourierL2 γ f =
      eLpNorm (fun ξ : ℝ ↦ ((|ξ| ^ (2 * γ) : ℝ) : ℂ) * pdeFourierL2 f ξ)
        ⊤ (volume.restrict {ξ : ℝ | ξ ^ 2 ≤ 1}) := rfl

@[simp] theorem weightedLowFreqFourierL2_zero (γ : ℝ) : weightedLowFreqFourierL2 γ 0 = 0 := by
  rw [weightedLowFreqFourierL2_def]
  have h0 : (fun ξ : ℝ ↦ ((|ξ| ^ (2 * γ) : ℝ) : ℂ) * pdeFourierL2 0 ξ) =ᵐ[
      volume.restrict {ξ : ℝ | ξ ^ 2 ≤ 1}] (0 : ℝ → ℂ) := by
    filter_upwards [ae_restrict_of_ae pdeFourierL2_zero_ae] with ξ hξ; simp [hξ]
  rw [eLpNorm_congr_ae h0, eLpNorm_zero]

/-- Extended norm $\|f\|_{X^\gamma} \in [0, \infty]$ on $X^\gamma$. -/
noncomputable def spaceXNorm (γ : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (MemLp f 2 volume)
  if hf : MemLp f 2 volume then
    eLpNorm f 2 volume + weightedLowFreqFourierL2 γ (hf.toLp f)
  else ⊤

/-- Definitional unfolding of `spaceXNorm` when `MemLp f 2 volume` holds. -/
theorem spaceXNorm_of_memLp (γ : ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    spaceXNorm γ f = eLpNorm f 2 volume + weightedLowFreqFourierL2 γ (hf.toLp f) := by
  unfold spaceXNorm; simp [hf]

@[simp] theorem spaceXNorm_zero (γ : ℝ) : spaceXNorm γ (fun _ ↦ 0) = 0 := by
  unfold spaceXNorm
  split_ifs with hf
  · have h0 : hf.toLp (fun _ : ℝ ↦ (0 : ℂ)) = 0 := MemLp.toLp_zero hf
    rw [h0, weightedLowFreqFourierL2_zero]
    change eLpNorm (0 : ℝ → ℂ) 2 volume + 0 = 0
    simp
  · exact absurd (MemLp.zero (p := 2) (μ := volume)) hf

/-- Membership predicate for the initial-perturbation space $X^\gamma$. -/
def MemSpaceX (γ : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ hf : MemLp f 2 volume, weightedLowFreqFourierL2 γ (hf.toLp f) ≠ ⊤

@[simp] theorem memSpaceX_iff {γ : ℝ} {f : ℝ → ℂ} :
    MemSpaceX γ f ↔ ∃ hf : MemLp f 2 volume, weightedLowFreqFourierL2 γ (hf.toLp f) ≠ ⊤ := Iff.rfl

/-- `spaceXNorm γ f ≠ ⊤` holds iff `MemSpaceX γ f`. -/
theorem spaceXNorm_ne_top_iff {γ : ℝ} {f : ℝ → ℂ} :
    spaceXNorm γ f ≠ ⊤ ↔ MemSpaceX γ f := by
  unfold spaceXNorm
  by_cases hf : MemLp f 2 volume
  · simp [hf, hf.eLpNorm_ne_top]
  · simp [hf]

/-- Finiteness `spaceXNorm γ f < ⊤` from `MemSpaceX γ f`. -/
theorem MemSpaceX.spaceXNorm_lt_top {γ : ℝ} {f : ℝ → ℂ} (hf : MemSpaceX γ f) :
    spaceXNorm γ f < ⊤ := (spaceXNorm_ne_top_iff.mpr hf).lt_top

/-- The zero function belongs to `MemSpaceX γ`. -/
theorem memSpaceX_zero (γ : ℝ) : MemSpaceX γ (fun _ ↦ 0) :=
  spaceXNorm_ne_top_iff.mp (by rw [spaceXNorm_zero]; exact ENNReal.zero_ne_top)

/-- Extended time-slice norm entering $Y^{\gamma,\delta}$. -/
noncomputable def spaceYTimeSliceNorm (γ δ : ℝ) (g : ℝ → ℝ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (MemLp (g t) 2 volume)
  if hg : MemLp (g t) 2 volume then
    eLpNorm (g t) 2 volume +
      ENNReal.ofReal (1 / t ^ δ) * weightedLowFreqFourierL2 γ (hg.toLp (g t))
  else ⊤

/-- Definitional unfolding of `spaceYTimeSliceNorm` when `MemLp (g t) 2 volume` holds. -/
theorem spaceYTimeSliceNorm_of_memLp (γ δ : ℝ) {g : ℝ → ℝ → ℂ} {t : ℝ}
    (hg : MemLp (g t) 2 volume) :
    spaceYTimeSliceNorm γ δ g t =
      eLpNorm (g t) 2 volume +
        ENNReal.ofReal (1 / t ^ δ) * weightedLowFreqFourierL2 γ (hg.toLp (g t)) := by
  unfold spaceYTimeSliceNorm; simp [hg]

@[simp] theorem spaceYTimeSliceNorm_zero (γ δ t : ℝ) :
    spaceYTimeSliceNorm γ δ (fun _ _ ↦ 0) t = 0 := by
  unfold spaceYTimeSliceNorm
  split_ifs with hg
  · have h0 : hg.toLp (fun _ : ℝ ↦ (0 : ℂ)) = 0 := MemLp.toLp_zero hg
    rw [h0, weightedLowFreqFourierL2_zero]
    change eLpNorm (0 : ℝ → ℂ) 2 volume + ENNReal.ofReal (1 / t ^ δ) * 0 = 0
    simp
  · exact absurd (MemLp.zero (p := 2) (μ := volume)) hg

/-- Membership predicate for the time-evolution perturbation space $Y^{\gamma,\delta}$. -/
def MemSpaceY (γ δ : ℝ) (g : ℝ → ℝ → ℂ) : Prop :=
  (∀ t ≥ 1, MemSpaceX γ (g t)) ∧
    (⨆ t : Set.Ici (1 : ℝ), spaceYTimeSliceNorm γ δ g t) < ⊤ ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioi 1), MemLp (g t) ⊤ volume) ∧
    ∫⁻ t in Set.Ioi (1 : ℝ), (eLpNorm (g t) ⊤ volume) ^ (4 : ℝ) < ⊤

@[simp] theorem memSpaceY_iff {γ δ : ℝ} {g : ℝ → ℝ → ℂ} :
    MemSpaceY γ δ g ↔
      (∀ t ≥ 1, MemSpaceX γ (g t)) ∧
        (⨆ t : Set.Ici (1 : ℝ), spaceYTimeSliceNorm γ δ g t) < ⊤ ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioi 1), MemLp (g t) ⊤ volume) ∧
        ∫⁻ t in Set.Ioi (1 : ℝ), (eLpNorm (g t) ⊤ volume) ^ (4 : ℝ) < ⊤ := Iff.rfl

/-- The zero spacetime function belongs to `MemSpaceY γ δ`. -/
theorem memSpaceY_zero (γ δ : ℝ) : MemSpaceY γ δ (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ memSpaceX_zero γ, by simp, ae_of_all _ fun _ ↦ MemLp.zero, ?_⟩
  have hzero : (fun _ : ℝ ↦ (eLpNorm (fun _ : ℝ ↦ (0 : ℂ)) ⊤ volume) ^ (4 : ℝ)) =
      fun _ ↦ (0 : ℝ≥0∞) := by ext _; change (eLpNorm (0 : ℝ → ℂ) ⊤ volume) ^ (4 : ℝ) = 0; simp
  rw [hzero]; simp

/-- Pseudo-conformal (lens) transformation
$\psi(t, x) = \frac{e^{i x^2 / (4t)}}{\sqrt{t}}(a + \overline{u}(1/t, x/t))$. -/
noncomputable def pseudoConformalNLS (a : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)) *
    ((a : ℂ) + starRingEnd ℂ (u (1 / t) (x / t)))

/-- Definitional unfolding of `pseudoConformalNLS`. -/
theorem pseudoConformalNLS_def (a : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    pseudoConformalNLS a u t x =
      (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)) *
        ((a : ℂ) + starRingEnd ℂ (u (1 / t) (x / t))) := rfl

@[simp] theorem pseudoConformalNLS_zero (a t x : ℝ) :
    pseudoConformalNLS a (fun _ _ ↦ 0) t x = selfSimilarNLS a t x := by
  unfold pseudoConformalNLS selfSimilarNLS; simp only [map_zero, add_zero]; ring

@[simp] theorem pseudoConformalNLS_one (a : ℝ) (u : ℝ → ℝ → ℂ) (x : ℝ) :
    pseudoConformalNLS a u 1 x =
      cexp (I * ((x : ℂ) ^ 2 / 4)) * ((a : ℂ) + starRingEnd ℂ (u 1 x)) := by
  simp [pseudoConformalNLS]

/-- Decomposition of `pseudoConformalNLS` into `selfSimilarNLS` plus perturbation. -/
theorem pseudoConformalNLS_eq_selfSimilarNLS_add (a : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    pseudoConformalNLS a u t x =
      selfSimilarNLS a t x +
        (cexp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)) *
          starRingEnd ℂ (u (1 / t) (x / t)) := by
  unfold pseudoConformalNLS selfSimilarNLS; ring

/-- Exact recovery of `u 1 x` from `pseudoConformalNLS a u 1 x`. -/
theorem recover_perturbation_at_one (a : ℝ) (u : ℝ → ℝ → ℂ) (x : ℝ) :
    u 1 x =
      starRingEnd ℂ (cexp (-I * ((x : ℂ) ^ 2 / 4)) * pseudoConformalNLS a u 1 x - (a : ℂ)) := by
  rw [pseudoConformalNLS_one, ← mul_assoc, ← Complex.exp_add,
    show -I * ((x : ℂ) ^ 2 / 4) + I * ((x : ℂ) ^ 2 / 4) = 0 by ring,
    Complex.exp_zero, one_mul, add_sub_cancel_left, Complex.conj_conj]

/-- Complex conjugate of `pseudoConformalNLS a u t x`. -/
theorem conj_pseudoConformalNLS (a : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    starRingEnd ℂ (pseudoConformalNLS a u t x) =
      (cexp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (Real.sqrt t : ℂ)) *
        ((a : ℂ) + u (1 / t) (x / t)) := by
  unfold pseudoConformalNLS
  rw [map_mul, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
  congr 2
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by simpa using Complex.conj_ofReal (4 : ℝ)
  simp [h4]

/-- Complex conjugation preserves `MemLp · 2 volume`. -/
theorem memLp_conj {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun y ↦ starRingEnd ℂ (f y)) 2 volume :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by simp)

/-- Corrected small-time free-Schrödinger radiation term
$\frac{e^{i \sigma a^2 \log \sqrt{t}}}{\sqrt{-4\pi i}}\,\widehat{\overline{u_+}}(-x/2)$ with the
conjugated stationary-phase denominator $\overline{\sqrt{4\pi i}} = \sqrt{-4\pi i}$. -/
noncomputable def correctedScatteringTerm (σ a : ℝ) (u_plus : ℝ → ℂ)
    (hu_plus : MemLp u_plus 2 volume) (t x : ℝ) : ℂ :=
  (cexp (I * ((σ * a ^ 2 * Real.log (Real.sqrt t) : ℝ) : ℂ)) /
    ((-4 * (Real.pi : ℂ) * I) ^ (1 / 2 : ℂ))) *
    pdeFourierL2 ((memLp_conj hu_plus).toLp (fun y ↦ starRingEnd ℂ (u_plus y))) (-x / 2)

/-- Definitional unfolding of `correctedScatteringTerm`. -/
theorem correctedScatteringTerm_def (σ a : ℝ) (u_plus : ℝ → ℂ)
    (hu_plus : MemLp u_plus 2 volume) (t x : ℝ) :
    correctedScatteringTerm σ a u_plus hu_plus t x =
      (cexp (I * ((σ * a ^ 2 * Real.log (Real.sqrt t) : ℝ) : ℂ)) /
        ((-4 * (Real.pi : ℂ) * I) ^ (1 / 2 : ℂ))) *
        pdeFourierL2 ((memLp_conj hu_plus).toLp (fun y ↦ starRingEnd ℂ (u_plus y))) (-x / 2) := rfl

/-- Trace-normalized small-time radiation term
$e^{i \sigma a^2 \log \sqrt{t}}\,\overline{\widehat{f_+}(x/2)}$ for an arbitrary Fourier
representative `f_hat` (in particular an $L^2$-Plancherel representative of `f_plus`). -/
noncomputable def normalizedL2ScatteringTerm (σ a : ℝ) (f_hat : ℝ → ℂ) (t x : ℝ) : ℂ :=
  cexp (I * ((σ * a ^ 2 * Real.log (Real.sqrt t) : ℝ) : ℂ)) *
    starRingEnd ℂ (f_hat (x / 2))

/-- Definitional unfolding of `normalizedL2ScatteringTerm`. -/
theorem normalizedL2ScatteringTerm_def (σ a : ℝ) (f_hat : ℝ → ℂ) (t x : ℝ) :
    normalizedL2ScatteringTerm σ a f_hat t x =
      cexp (I * ((σ * a ^ 2 * Real.log (Real.sqrt t) : ℝ) : ℂ)) *
        starRingEnd ℂ (f_hat (x / 2)) := rfl

@[simp] theorem normalizedL2ScatteringTerm_zero (σ a t x : ℝ) :
    normalizedL2ScatteringTerm σ a (fun _ ↦ 0) t x = 0 := by
  simp [normalizedL2ScatteringTerm]

/-- Trace-normalized $O(t^{1/4})$ small-time $L^2$ scattering bound for a Fourier representative
`f_hat`, matching the $t = 0$ trace differential system with curvature
$\overline{\widehat{f_+}(x/2)} e^{i a^2 \log|x|}$ without requiring $f_+ \in L^1(\mathbb{R})$. -/
def HasNormalizedL2SmallTimeScatteringBound (σ a C : ℝ) (f_hat : ℝ → ℂ)
    (ψ : ℝ → ℝ → ℂ) : Prop :=
  0 ≤ C ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
        normalizedL2ScatteringTerm σ a f_hat t x) 2 volume ≤
        ENNReal.ofReal (C * t ^ (1 / 4 : ℝ))

@[simp] theorem hasNormalizedL2SmallTimeScatteringBound_iff {σ a C : ℝ} {f_hat : ℝ → ℂ}
    {ψ : ℝ → ℝ → ℂ} :
    HasNormalizedL2SmallTimeScatteringBound σ a C f_hat ψ ↔
      0 ≤ C ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
            normalizedL2ScatteringTerm σ a f_hat t x) 2 volume ≤
            ENNReal.ofReal (C * t ^ (1 / 4 : ℝ)) := Iff.rfl

/-- `HasNormalizedL2SmallTimeScatteringBound` is invariant under almost-everywhere equality of the
Fourier representative `f_hat`. -/
theorem hasNormalizedL2SmallTimeScatteringBound_congr_ae {σ a C : ℝ} {f_hat g_hat : ℝ → ℂ}
    {ψ : ℝ → ℝ → ℂ} (hfg : f_hat =ᵐ[volume] g_hat) :
    HasNormalizedL2SmallTimeScatteringBound σ a C f_hat ψ ↔
      HasNormalizedL2SmallTimeScatteringBound σ a C g_hat ψ := by
  have hdiv : (fun x : ℝ ↦ f_hat (x / 2)) =ᵐ[volume] (fun x : ℝ ↦ g_hat (x / 2)) := by
    have hq : QuasiMeasurePreserving (fun x : ℝ ↦ x / 2) volume volume := by
      have h := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
        (inv_ne_zero (two_ne_zero (α := ℝ)))
      have hfun : ((2 : ℝ)⁻¹ • · : ℝ → ℝ) = fun x ↦ x / 2 := by
        ext x; rw [smul_eq_mul, div_eq_inv_mul]
      rwa [hfun] at h
    exact hq.ae_eq_comp hfg
  simp only [hasNormalizedL2SmallTimeScatteringBound_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have heq : (fun x ↦ ψ t x - selfSimilarNLS a t x - normalizedL2ScatteringTerm σ a f_hat t x) =ᵐ[
      volume] fun x ↦ ψ t x - selfSimilarNLS a t x - normalizedL2ScatteringTerm σ a g_hat t x := by
    filter_upwards [hdiv] with x hx
    simp only [normalizedL2ScatteringTerm_def, hx]
  rw [eLpNorm_congr_ae heq]

/-- Trace-normalized small-time radiation term
$e^{i \sigma a^2 \log \sqrt{t}}\,\overline{\widehat{f_+}(x/2)}$ for $f_+ = (4\pi i)^{-1/2} u_+$. -/
noncomputable def normalizedScatteringTerm (σ a : ℝ) (f_plus : ℝ → ℂ) (t x : ℝ) : ℂ :=
  cexp (I * ((σ * a ^ 2 * Real.log (Real.sqrt t) : ℝ) : ℂ)) *
    starRingEnd ℂ (spatialFourierTransform f_plus (x / 2))

/-- Definitional unfolding of `normalizedScatteringTerm`. -/
theorem normalizedScatteringTerm_def (σ a : ℝ) (f_plus : ℝ → ℂ) (t x : ℝ) :
    normalizedScatteringTerm σ a f_plus t x =
      cexp (I * ((σ * a ^ 2 * Real.log (Real.sqrt t) : ℝ) : ℂ)) *
        starRingEnd ℂ (spatialFourierTransform f_plus (x / 2)) := rfl

/-- `normalizedScatteringTerm` is the specialization of `normalizedL2ScatteringTerm` to the $L^1$
Fourier integral `spatialFourierTransform f_plus`. -/
theorem normalizedScatteringTerm_eq_normalizedL2ScatteringTerm (σ a : ℝ) (f_plus : ℝ → ℂ)
    (t x : ℝ) :
    normalizedScatteringTerm σ a f_plus t x =
      normalizedL2ScatteringTerm σ a (spatialFourierTransform f_plus) t x := rfl

/-- Corrected $O(t^{1/4})$ small-time $L^2$ scattering bound with denominator $\sqrt{-4\pi i}$. -/
def HasCorrectedSmallTimeScatteringBound (σ a C : ℝ) (u_plus : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  0 ≤ C ∧
    ∃ hu_plus : MemLp u_plus 2 volume,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
          correctedScatteringTerm σ a u_plus hu_plus t x) 2 volume ≤
          ENNReal.ofReal (C * t ^ (1 / 4 : ℝ))

@[simp] theorem hasCorrectedSmallTimeScatteringBound_iff {σ a C : ℝ} {u_plus : ℝ → ℂ}
    {ψ : ℝ → ℝ → ℂ} :
    HasCorrectedSmallTimeScatteringBound σ a C u_plus ψ ↔
      0 ≤ C ∧
        ∃ hu_plus : MemLp u_plus 2 volume,
          ∀ t ∈ Set.Ioc (0 : ℝ) 1,
            eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
              correctedScatteringTerm σ a u_plus hu_plus t x) 2 volume ≤
              ENNReal.ofReal (C * t ^ (1 / 4 : ℝ)) := Iff.rfl

/-- Trace-normalized $O(t^{1/4})$ small-time $L^2$ scattering bound matching the $t = 0$ trace
differential system with curvature $\overline{\widehat{f_+}(x/2)} e^{i a^2 \log|x|}$. -/
def HasNormalizedSmallTimeScatteringBound (σ a C : ℝ) (f_plus : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  0 ≤ C ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
        normalizedScatteringTerm σ a f_plus t x) 2 volume ≤
        ENNReal.ofReal (C * t ^ (1 / 4 : ℝ))

@[simp] theorem hasNormalizedSmallTimeScatteringBound_iff {σ a C : ℝ} {f_plus : ℝ → ℂ}
    {ψ : ℝ → ℝ → ℂ} :
    HasNormalizedSmallTimeScatteringBound σ a C f_plus ψ ↔
      0 ≤ C ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          eLpNorm (fun x ↦ ψ t x - selfSimilarNLS a t x -
            normalizedScatteringTerm σ a f_plus t x) 2 volume ≤
            ENNReal.ofReal (C * t ^ (1 / 4 : ℝ)) := Iff.rfl

/-- `HasNormalizedSmallTimeScatteringBound` agrees with `HasNormalizedL2SmallTimeScatteringBound`
evaluated at `spatialFourierTransform f_plus`. -/
theorem hasNormalizedSmallTimeScatteringBound_iff_l2 {σ a C : ℝ} {f_plus : ℝ → ℂ}
    {ψ : ℝ → ℝ → ℂ} :
    HasNormalizedSmallTimeScatteringBound σ a C f_plus ψ ↔
      HasNormalizedL2SmallTimeScatteringBound σ a C (spatialFourierTransform f_plus) ψ := Iff.rfl

end PerturbationSpacesAndScattering

/-! ### 3. Symmetric Improper Integrals and Canonical Distributional Derivative Fourier Transform -/

section DistributionalDerivFourier

open Complex Filter MeasureTheory Set
open scoped Topology

/-- Componentwise $1\mathrm{D}$ spatial Fourier transform of a real 3-vector field. -/
noncomputable def realVecFourierTransform (F : ℝ → Fin 3 → ℝ) (ξ : ℝ) : Fin 3 → ℂ :=
  fun i ↦ spatialFourierTransform (fun x ↦ (F x i : ℂ)) ξ

/-- Componentwise $1\mathrm{D}$ spatial Fourier transform of a complex 3-vector field. -/
noncomputable def complexVecFourierTransform (F : ℝ → Fin 3 → ℂ) (ξ : ℝ) : Fin 3 → ℂ :=
  fun i ↦ spatialFourierTransform (fun x ↦ F x i) ξ

@[simp] lemma realVecFourierTransform_apply (F : ℝ → Fin 3 → ℝ) (ξ : ℝ) (i : Fin 3) :
    realVecFourierTransform F ξ i = spatialFourierTransform (fun x ↦ (F x i : ℂ)) ξ := rfl

@[simp] lemma complexVecFourierTransform_apply (F : ℝ → Fin 3 → ℂ) (ξ : ℝ) (i : Fin 3) :
    complexVecFourierTransform F ξ i = spatialFourierTransform (fun x ↦ F x i) ξ := rfl

/-- Identification of `realVecFourierTransform F` with `complexVecFourierTransform` on
`(F x i : ℂ)`. -/
lemma realVecFourierTransform_eq_complexVecFourierTransform (F : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    realVecFourierTransform F ξ = complexVecFourierTransform (fun x i ↦ (F x i : ℂ)) ξ := rfl

/-- Convergence of the symmetric improper integral
$\lim_{R \to +\infty} \int_{-R}^R f(x)\,dx = I$. -/
def HasImproperIntegral (f : ℝ → ℂ) (I : ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f x) atTop (𝓝 I)

@[simp] theorem hasImproperIntegral_iff {f : ℝ → ℂ} {I : ℂ} :
    HasImproperIntegral f I ↔ Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f x) atTop (𝓝 I) := Iff.rfl

/-- Symmetric improper integral value $\lim_{R \to +\infty} \int_{-R}^R f(x)\,dx$ when convergent,
guarded to `0` otherwise. -/
noncomputable def improperIntegral (f : ℝ → ℂ) : ℂ :=
  @dite _ (∃ I : ℂ, HasImproperIntegral f I) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `improperIntegral`. -/
theorem improperIntegral_def (f : ℝ → ℂ) :
    improperIntegral f =
      @dite _ (∃ I : ℂ, HasImproperIntegral f I) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Evaluation of `improperIntegral f` from `HasImproperIntegral f I`. -/
theorem HasImproperIntegral.improperIntegral_eq {f : ℝ → ℂ} {I : ℂ}
    (hf : HasImproperIntegral f I) : improperIntegral f = I := by
  have hex : ∃ J : ℂ, HasImproperIntegral f J := ⟨I, hf⟩
  unfold improperIntegral
  rw [dite_eq_left hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hf

/-- Every Lebesgue integrable function `f : ℝ → ℂ` satisfies `HasImproperIntegral f (∫ x, f x)`. -/
theorem hasImproperIntegral_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    HasImproperIntegral f (∫ x : ℝ, f x) :=
  intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id

/-- Guarded jump $\lim_{x \to 0^+} F(x) - \lim_{x \to 0^-} F(x)$ of a vector field at the origin,
returning `0` if either one-sided limit fails to exist. -/
noncomputable def originJump (F : ℝ → Fin 3 → ℂ) : Fin 3 → ℂ :=
  @dite _ ((∃ F_plus : Fin 3 → ℂ, Tendsto F (𝓝[>] 0) (𝓝 F_plus)) ∧
      (∃ F_minus : Fin 3 → ℂ, Tendsto F (𝓝[<] 0) (𝓝 F_minus)))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.1 - Classical.choose h.2)
    (fun _ ↦ 0)

/-- Evaluation of `originJump F` when both one-sided limits exist at `0`. -/
theorem originJump_of_tendsto {F : ℝ → Fin 3 → ℂ} {F_plus F_minus : Fin 3 → ℂ}
    (hplus : Tendsto F (𝓝[>] 0) (𝓝 F_plus)) (hminus : Tendsto F (𝓝[<] 0) (𝓝 F_minus)) :
    originJump F = F_plus - F_minus := by
  have hex : (∃ P, Tendsto F (𝓝[>] 0) (𝓝 P)) ∧ (∃ M, Tendsto F (𝓝[<] 0) (𝓝 M)) :=
    ⟨⟨F_plus, hplus⟩, ⟨F_minus, hminus⟩⟩
  unfold originJump
  rw [dite_eq_left hex]
  rw [tendsto_nhds_unique (Classical.choose_spec hex.1) hplus,
    tendsto_nhds_unique (Classical.choose_spec hex.2) hminus]

/-- `originJump F = 0` whenever `F` is continuous at `0`. -/
theorem originJump_eq_zero_of_continuousAt {F : ℝ → Fin 3 → ℂ} (hcont : ContinuousAt F 0) :
    originJump F = 0 := by
  rw [originJump_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

/-- Symmetric improper Fourier integral $\lim_{R \to +\infty} \int_{-R}^R e^{-i x \xi} h(x)\,dx$,
guarded to `0` when divergent. -/
noncomputable def improperFourierIntegral (h : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  improperIntegral (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * h x)

/-- Definitional unfolding of `improperFourierIntegral`. -/
theorem improperFourierIntegral_def (h : ℝ → ℂ) (ξ : ℝ) :
    improperFourierIntegral h ξ =
      improperIntegral (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * h x) := rfl

/-- Evaluation of `improperFourierIntegral` from `HasImproperIntegral`. -/
theorem improperFourierIntegral_of_hasImproperIntegral {h : ℝ → ℂ} {ξ : ℝ} {L : ℂ}
    (hL : HasImproperIntegral (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * h x) L) :
    improperFourierIntegral h ξ = L :=
  hL.improperIntegral_eq

/-- For `h ∈ L¹(ℝ)`, `improperFourierIntegral h ξ` equals `spatialFourierTransform h ξ`. -/
theorem improperFourierIntegral_eq_spatialFourierTransform_of_integrable {h : ℝ → ℂ}
    (hh : Integrable h) (ξ : ℝ) :
    improperFourierIntegral h ξ = spatialFourierTransform h ξ :=
  (hasImproperIntegral_of_integrable ((integrable_cexp_neg_I_mul_iff ξ).mpr hh)).improperIntegral_eq

/-- Canonical spatial Fourier transform of the distributional spatial derivative $\partial_x F$ of
a complex 3-vector field $F : \mathbb{R} \to \mathbb{C}^3$:
$(\mathcal{F}\partial_x^{\mathrm{dist}} F)_i(\xi) = (\Delta_0 F)_i +
\lim_{R \to +\infty} \int_{-R}^R e^{-i x \xi} \partial_x F_i(x)\,dx$. -/
noncomputable def distributionalDerivFourier (F : ℝ → Fin 3 → ℂ) (ξ : ℝ) : Fin 3 → ℂ :=
  fun i ↦ originJump F i + improperFourierIntegral (deriv (fun x ↦ F x i)) ξ

@[simp] lemma distributionalDerivFourier_apply (F : ℝ → Fin 3 → ℂ) (ξ : ℝ) (i : Fin 3) :
    distributionalDerivFourier F ξ i =
      originJump F i + improperFourierIntegral (deriv (fun x ↦ F x i)) ξ := rfl

/-- Canonical spatial Fourier transform of the distributional spatial derivative $\partial_x T$ of
a real 3-vector field $T : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def realDistributionalDerivFourier (T : ℝ → Fin 3 → ℝ) (ξ : ℝ) : Fin 3 → ℂ :=
  distributionalDerivFourier (fun x i ↦ (T x i : ℂ)) ξ

@[simp] lemma realDistributionalDerivFourier_eq_distributionalDerivFourier
    (T : ℝ → Fin 3 → ℝ) (ξ : ℝ) :
    realDistributionalDerivFourier T ξ =
      distributionalDerivFourier (fun x i ↦ (T x i : ℂ)) ξ := rfl

/-- When $F$ is continuous at $0$ and the improper Fourier integral of $\partial_x F_i$ converges to
$L_i$ at $\xi$, `distributionalDerivFourier F ξ = L`. -/
theorem distributionalDerivFourier_of_continuousAt_of_hasImproperIntegral
    {F : ℝ → Fin 3 → ℂ} {ξ : ℝ} {L : Fin 3 → ℂ} (hcont : ContinuousAt F 0)
    (himp : ∀ i : Fin 3, HasImproperIntegral
      (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * deriv (fun y ↦ F y i) x) (L i)) :
    distributionalDerivFourier F ξ = L := by
  ext i
  simp [distributionalDerivFourier, originJump_eq_zero_of_continuousAt hcont,
    improperFourierIntegral_of_hasImproperIntegral (himp i)]

/-- When $T : \mathbb{R} \to \mathbb{R}^3$ is differentiable on $\mathbb{R}$ with derivative $T'$
whose improper Fourier integral converges to $L_i$ at $\xi$,
`realDistributionalDerivFourier T ξ = L`. -/
theorem realDistributionalDerivFourier_of_continuousAt_of_hasImproperIntegral
    {T : ℝ → Fin 3 → ℝ} {T' : ℝ → Fin 3 → ℝ} {ξ : ℝ} {L : Fin 3 → ℂ}
    (hT : ∀ x, HasDerivAt T (T' x) x)
    (himp : ∀ i : Fin 3, HasImproperIntegral
      (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * (T' x i : ℂ)) (L i)) :
    realDistributionalDerivFourier T ξ = L := by
  have hcont : ContinuousAt (fun x i ↦ (T x i : ℂ)) 0 :=
    continuousAt_pi.mpr fun i ↦ Complex.continuous_ofReal.continuousAt.comp
      ((hasDerivAt_pi.mp (hT 0)) i).continuousAt
  refine distributionalDerivFourier_of_continuousAt_of_hasImproperIntegral hcont fun i ↦ ?_
  have hder : ∀ x : ℝ, deriv (fun y : ℝ ↦ (T y i : ℂ)) x = (T' x i : ℂ) :=
    fun x ↦ (HasDerivAt.ofReal_comp ((hasDerivAt_pi.mp (hT x)) i)).deriv
  simpa [hder] using himp i

/-- When $F$ has one-sided limits $F_+, F_-$ at $0$, is differentiable on
$\mathbb{R} \setminus \{0\}$ with derivative $F_{\mathrm{reg}}$, and $F_{\mathrm{reg}}$ is
componentwise integrable on $\mathbb{R}$,
`distributionalDerivFourier F ξ = (F_+ - F_-) + complexVecFourierTransform F_reg ξ`. -/
theorem distributionalDerivFourier_of_tendsto_of_integrable
    {F F_reg : ℝ → Fin 3 → ℂ} {F_plus F_minus : Fin 3 → ℂ}
    (hplus : Tendsto F (𝓝[>] 0) (𝓝 F_plus)) (hminus : Tendsto F (𝓝[<] 0) (𝓝 F_minus))
    (hderiv : ∀ x ≠ 0, HasDerivAt F (F_reg x) x)
    (hint : ∀ i : Fin 3, Integrable (fun x ↦ F_reg x i)) (ξ : ℝ) :
    distributionalDerivFourier F ξ = (F_plus - F_minus) + complexVecFourierTransform F_reg ξ := by
  ext i
  have hae : deriv (fun x ↦ F x i) =ᵐ[volume] fun x ↦ F_reg x i := by
    filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬x ≠ 0} = 0 by simp)] with x hx
    exact ((hasDerivAt_pi.mp (hderiv x hx)) i).deriv
  have hint_der : Integrable (deriv (fun x ↦ F x i)) := (hint i).congr hae.symm
  have hfour_eq : spatialFourierTransform (deriv (fun x ↦ F x i)) ξ =
      spatialFourierTransform (fun x ↦ F_reg x i) ξ :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  simp [distributionalDerivFourier, originJump_of_tendsto hplus hminus,
    improperFourierIntegral_eq_spatialFourierTransform_of_integrable hint_der ξ, hfour_eq]

/-- **Distributional Fourier Integration-by-Parts Identity**: for any piecewise-$C^1$ field
$F : \mathbb{R} \to \mathbb{C}^3$ with $F, F_{\mathrm{reg}} \in L^1(\mathbb{R})$ and one-sided
limits $F(0^+), F(0^-)$ at the origin,
`distributionalDerivFourier F ξ = (I * ξ) • complexVecFourierTransform F ξ` for all
$\xi \in \mathbb{R}$. -/
theorem distributionalDerivFourier_eq_I_mul_complexVecFourierTransform
    {F F_reg : ℝ → Fin 3 → ℂ} {F_plus F_minus : Fin 3 → ℂ}
    (hplus : Tendsto F (𝓝[>] 0) (𝓝 F_plus)) (hminus : Tendsto F (𝓝[<] 0) (𝓝 F_minus))
    (hderiv : ∀ x ≠ 0, HasDerivAt F (F_reg x) x)
    (hF_int : ∀ i : Fin 3, Integrable (fun x ↦ F x i))
    (hreg_int : ∀ i : Fin 3, Integrable (fun x ↦ F_reg x i)) (ξ : ℝ) :
    distributionalDerivFourier F ξ = (I * (ξ : ℂ)) • complexVecFourierTransform F ξ := by
  rw [distributionalDerivFourier_of_tendsto_of_integrable hplus hminus hderiv hreg_int ξ]
  ext i
  let g : ℝ → ℂ := fun x ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * F x i
  let g' : ℝ → ℂ := fun x ↦
    (-I * (ξ : ℂ)) * (cexp (-I * (x : ℂ) * (ξ : ℂ)) * F x i) +
      cexp (-I * (x : ℂ) * (ξ : ℂ)) * F_reg x i
  have hexp_cont : Continuous (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)
  have hg_deriv : ∀ x ≠ 0, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ cexp (-I * (y : ℂ) * (ξ : ℂ)))
        ((-I * (ξ : ℂ)) * cexp (-I * (x : ℂ) * (ξ : ℂ))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -I * (y : ℂ) * (ξ : ℂ)) (-I * (ξ : ℂ)) x := by
        convert ((HasDerivAt.ofReal_comp (hasDerivAt_id' x)).const_mul (-I)).mul_const (ξ : ℂ)
          using 1
        push_cast; ring
      simpa [mul_comm] using hlin.cexp
    convert hexp.mul ((hasDerivAt_pi.mp (hderiv x hx)) i) using 1
    simp only [g']; ring
  have hg_int : Integrable g := (integrable_cexp_neg_I_mul_iff ξ).mpr (hF_int i)
  have hg'_int : Integrable g' :=
    (((integrable_cexp_neg_I_mul_iff ξ).mpr (hF_int i)).const_mul (-I * (ξ : ℂ))).add
      ((integrable_cexp_neg_I_mul_iff ξ).mpr (hreg_int i))
  have hg_top : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 1)
      (fun x hx ↦ hg_deriv x (by linarith [mem_Ioi.mp hx]))
      hg'_int.integrableOn hg_int.integrableOn
  let gp : ℝ → ℂ := Function.update g 0 (F_plus i)
  have hgp_eq : ∀ᶠ x in 𝓝[>] (0 : ℝ), gp x = g x :=
    eventually_nhdsWithin_of_forall fun x hx ↦ Function.update_of_ne hx.ne' _ _
  have hIci_set : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext y; simp [le_iff_eq_or_lt, eq_comm]
  have hgp_cont0 : ContinuousWithinAt gp (Ici 0) 0 := by
    rw [ContinuousWithinAt, hIci_set, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds gp 0, ?_⟩
    rw [show gp 0 = F_plus i from Function.update_self 0 (F_plus i) g]
    have hexp0 : Tendsto (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hexp_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (F_plus i)) := by
      simpa [g] using hexp0.mul (tendsto_pi_nhds.mp hplus i)
    exact hg0.congr' (hgp_eq.mono fun _ hx ↦ hx.symm)
  have hgp_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt gp (g' x) x := fun x hx ↦
    (hg_deriv x hx.ne').congr_of_eventuallyEq
      ((eventually_ne_nhds hx.ne').mono fun y hy ↦ Function.update_of_ne hy _ _)
  have hgp_top : Tendsto gp atTop (𝓝 0) :=
    hg_top.congr' ((eventually_gt_atTop 0).mono fun y hy ↦ (Function.update_of_ne hy.ne' _ _).symm)
  have hIoi : ∫ x in Ioi (0 : ℝ), g' x = 0 - F_plus i := by
    simpa [gp] using integral_Ioi_of_hasDerivAt_of_tendsto hgp_cont0 hgp_deriv
      hg'_int.integrableOn hgp_top
  have hg_bot : Tendsto g atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -1)
      (fun x hx ↦ hg_deriv x (by linarith [mem_Iic.mp hx]))
      hg'_int.integrableOn hg_int.integrableOn
  let gm : ℝ → ℂ := Function.update g 0 (F_minus i)
  have hgm_eq : ∀ᶠ x in 𝓝[<] (0 : ℝ), gm x = g x :=
    eventually_nhdsWithin_of_forall fun x hx ↦ Function.update_of_ne hx.out.ne _ _
  have hIic_set : Iic (0 : ℝ) = insert 0 (Iio 0) := by ext y; simp [le_iff_eq_or_lt]
  have hgm_cont0 : ContinuousWithinAt gm (Iic 0) 0 := by
    rw [ContinuousWithinAt, hIic_set, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds gm 0, ?_⟩
    rw [show gm 0 = F_minus i from Function.update_self 0 (F_minus i) g]
    have hexp0 : Tendsto (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ))) (𝓝[<] 0) (𝓝 1) := by
      simpa using (hexp_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hg0 : Tendsto g (𝓝[<] 0) (𝓝 (F_minus i)) := by
      simpa [g] using hexp0.mul (tendsto_pi_nhds.mp hminus i)
    exact hg0.congr' (hgm_eq.mono fun _ hx ↦ hx.symm)
  have hgm_deriv : ∀ x ∈ Iio (0 : ℝ), HasDerivAt gm (g' x) x := fun x hx ↦
    (hg_deriv x hx.out.ne).congr_of_eventuallyEq
      ((eventually_ne_nhds hx.out.ne).mono fun y hy ↦ Function.update_of_ne hy _ _)
  have hgm_bot : Tendsto gm atBot (𝓝 0) :=
    hg_bot.congr' ((eventually_lt_atBot 0).mono fun y hy ↦ (Function.update_of_ne hy.ne _ _).symm)
  have hIic : ∫ x in Iic (0 : ℝ), g' x = F_minus i - 0 := by
    simpa [gm] using integral_Iic_of_hasDerivAt_of_tendsto hgm_cont0 hgm_deriv
      hg'_int.integrableOn hgm_bot
  have htot : ∫ x : ℝ, g' x = F_minus i - F_plus i := by
    have hunion := setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) (b := 0) le_rfl)
      measurableSet_Ioi hg'_int.integrableOn hg'_int.integrableOn
    rw [Iic_union_Ioi, setIntegral_univ, hIic, hIoi] at hunion
    rw [hunion]; ring
  have hsplit : ∫ x : ℝ, g' x =
      (-I * (ξ : ℂ)) * spatialFourierTransform (fun x ↦ F x i) ξ +
        spatialFourierTransform (fun x ↦ F_reg x i) ξ := by
    dsimp only [g', spatialFourierTransform]
    rw [integral_add
      (((integrable_cexp_neg_I_mul_iff ξ).mpr (hF_int i)).const_mul (-I * (ξ : ℂ)))
      ((integrable_cexp_neg_I_mul_iff ξ).mpr (hreg_int i)), integral_const_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    complexVecFourierTransform_apply]
  linear_combination hsplit.symm.trans htot

/-- Lebesgue a.e. strong measurability of `distributionalDerivFourier F` whenever $F$ is continuous
at $0$, $\partial_x F$ is continuous, and the improper Fourier integral of $\partial_x F_i$
converges at every $\xi \neq 0$. -/
theorem aestronglyMeasurable_distributionalDerivFourier_of_continuousAt
    {F : ℝ → Fin 3 → ℂ} (hcont : ContinuousAt F 0)
    (hderiv_cont : ∀ i : Fin 3, Continuous (deriv (fun x ↦ F x i)))
    (hconv : ∀ ξ : ℝ, ξ ≠ 0 → ∀ i : Fin 3, ∃ L : ℂ, HasImproperIntegral
      (fun x : ℝ ↦ cexp (-I * (x : ℂ) * (ξ : ℂ)) * deriv (fun y ↦ F y i) x) L) :
    AEStronglyMeasurable (distributionalDerivFourier F) volume := by
  let fn : ℕ → ℝ → Fin 3 → ℂ := fun n ξ i ↦
    ∫ x in (-(n : ℝ))..(n : ℝ), cexp (-I * (x : ℂ) * (ξ : ℂ)) * deriv (fun y ↦ F y i) x
  have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable (fn n) volume := fun n ↦ by
    have hcont_fn : Continuous (fn n) := continuous_pi fun i ↦ by
      have hjoint : Continuous (Function.uncurry fun (ξ x : ℝ) ↦
          cexp (-I * (x : ℂ) * (ξ : ℂ)) * deriv (fun y ↦ F y i) x) :=
        (Complex.continuous_exp.comp (((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp continuous_fst)))).mul
              ((hderiv_cont i).comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
    exact hcont_fn.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hfn_meas ?_
  filter_upwards [ae_iff.mpr (show volume {ξ : ℝ | ¬ξ ≠ 0} = 0 by simp)] with ξ hξ
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  obtain ⟨L, hL⟩ := hconv ξ hξ i
  have heq : distributionalDerivFourier F ξ i = L := by
    simp [distributionalDerivFourier, originJump_eq_zero_of_continuousAt hcont,
      improperFourierIntegral_of_hasImproperIntegral hL]
  rw [heq]
  exact hL.comp tendsto_natCast_atTop_atTop

end DistributionalDerivFourier

end VortexFilament

end
