module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.Location
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Euclidean Differential Entropy, Entropy Power, Gaussian Densities, and Fisher Information

Lebesgue probability densities, moments, mass-preserving dilations, isotropic Gaussian densities,
Shannon differential entropy, Shannon entropy power, Fisher information, Gaussian maximum entropy,
and Cramér–Rao inequalities on finite-dimensional real inner product spaces `E`, with unconditional
1D bridges to `diffEntropy`, `locationFisherInfo`, and the 1D Shannon entropy power inequality on
`ℝ` and `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `IsProbabilityDensity`, `densityFirstMoment`, `densitySecondMoment`, `HasFiniteSecondMoment`,
  `densitySecondMoment_pos`, `dilateDensity`, `integral_dilateDensity`,
  `isProbabilityDensity_dilateDensity`, `densitySecondMoment_dilateDensity`,
  `integral_rpow_dilateDensity`, `fderiv_dilateDensity`, `isotropicGaussianPDF`,
  `isProbabilityDensity_isotropicGaussianPDF`, `densityFirstMoment_isotropicGaussianPDF`,
  `densitySecondMoment_isotropicGaussianPDF`, `fderiv_log_isotropicGaussianPDF`.
- `shannonDiffEntropy`, `shannonEntropyPower`, `densityFisherInfo`, `fisherInfoQuot`,
  `mul_norm_fderiv_log_sq_eq_div`, `fisherInfo_eq_fisherInfoQuot`,
  `shannonDiffEntropy_dilateDensity`, `shannonEntropyPower_dilateDensity`,
  `fisherInfo_dilateDensity`, `fisherInfoQuot_dilateDensity`,
  `shannonDiffEntropy_isotropicGaussianPDF`, `shannonEntropyPower_isotropicGaussianPDF`,
  `fisherInfo_isotropicGaussianPDF`, `fisherInfoQuot_isotropicGaussianPDF`,
  `neg_integral_fderiv_log_apply_self_isotropicGaussianPDF`,
  `shannonDiffEntropy_le_gaussian_of_secondMoment`, `shannonEntropyPower_le_gaussian`,
  `cramerRao_ineq`, `cramerRao_eq_iff`, `integrable_deriv_of_fisherInfoQuot`,
  `memLp_id_two_withDensity_real`, `integrable_mul_log_of_diffEntropy_ne_bot_ne_top`,
  `shannonDiffEntropy_eq_toReal_diffEntropy_real`,
  `locationFisherInfo_withDensity_eq_fisherInfoQuot_real`,
  `two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_real`,
  `one_le_variance_mul_fisherInfoQuot_real`,
  `two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_fin1`,
  `one_le_densitySecondMoment_mul_fisherInfoQuot_fin1`,
  `HasLocationScore.linear_diffEntropy_le_conv`,
  `HasLocationScore.exp_two_mul_diffEntropy_add_le_conv`.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section DensitiesAndMoments
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- `f : E → ℝ` is a Lebesgue probability density: nonnegative, integrable, and of unit mass. -/
def IsProbabilityDensity (f : E → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1

theorem isProbabilityDensity_def (f : E → ℝ) :
    IsProbabilityDensity f ↔ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 := Iff.rfl

@[simp, grind =] theorem isProbabilityDensity_iff {f : E → ℝ} :
    IsProbabilityDensity f ↔ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 := Iff.rfl

theorem IsProbabilityDensity.nonneg {f : E → ℝ} (hf : IsProbabilityDensity f) (x : E) : 0 ≤ f x :=
  hf.1 x

theorem IsProbabilityDensity.integrable {f : E → ℝ} (hf : IsProbabilityDensity f) :
    Integrable f volume := hf.2.1

theorem IsProbabilityDensity.integral_eq_one {f : E → ℝ} (hf : IsProbabilityDensity f) :
    ∫ x, f x = 1 := hf.2.2

/-- `volume.withDensity (ENNReal.ofReal ∘ f)` is a probability measure for a density `f`. -/
theorem IsProbabilityDensity.isProbabilityMeasure_withDensity {f : E → ℝ}
    (hf : IsProbabilityDensity f) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]⟩

/-- Non-tautology witness: `0` is not a Lebesgue probability density. -/
theorem not_isProbabilityDensity_zero : ¬ IsProbabilityDensity (0 : E → ℝ) := fun h ↦ by
  have h1 := h.integral_eq_one; simp at h1

/-- Non-tautology witness: `fun _ ↦ -1` is not a Lebesgue probability density. -/
theorem not_isProbabilityDensity_const_neg_one : ¬ IsProbabilityDensity (fun _ : E ↦ (-1 : ℝ)) :=
  fun h ↦ by linarith [h.nonneg 0]

/-- Raw first moment (mean vector) `∫ x, f x • x` of `f : E → ℝ`. -/
def densityFirstMoment (f : E → ℝ) : E := ∫ x, f x • x

theorem densityFirstMoment_def (f : E → ℝ) : densityFirstMoment f = ∫ x, f x • x := rfl

@[simp, grind =] theorem densityFirstMoment_apply (f : E → ℝ) :
    densityFirstMoment f = ∫ x, f x • x := rfl

/-- Raw second moment `∫ x, ‖x‖ ^ 2 * f x` of `f : E → ℝ`. -/
def densitySecondMoment (f : E → ℝ) : ℝ := ∫ x, ‖x‖ ^ 2 * f x

theorem densitySecondMoment_def (f : E → ℝ) : densitySecondMoment f = ∫ x, ‖x‖ ^ 2 * f x := rfl

@[simp, grind =] theorem densitySecondMoment_apply (f : E → ℝ) :
    densitySecondMoment f = ∫ x, ‖x‖ ^ 2 * f x := rfl

theorem densitySecondMoment_nonneg {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ densitySecondMoment f :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg ‖x‖) (hf x)

/-- `f : E → ℝ` is a Lebesgue probability density with integrable second moment `‖x‖² f(x)`. -/
def HasFiniteSecondMoment (f : E → ℝ) : Prop :=
  IsProbabilityDensity f ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume

theorem hasFiniteSecondMoment_def (f : E → ℝ) : HasFiniteSecondMoment f ↔
    IsProbabilityDensity f ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume := Iff.rfl

@[simp, grind =] theorem hasFiniteSecondMoment_iff {f : E → ℝ} : HasFiniteSecondMoment f ↔
    IsProbabilityDensity f ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume := Iff.rfl

theorem HasFiniteSecondMoment.isProbabilityDensity {f : E → ℝ} (hf : HasFiniteSecondMoment f) :
    IsProbabilityDensity f := hf.1

theorem HasFiniteSecondMoment.integrable_norm_sq_mul {f : E → ℝ} (hf : HasFiniteSecondMoment f) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume := hf.2

/-- Strict positivity of `densitySecondMoment` when `0 < finrank ℝ E` (`HasFiniteSecondMoment`). -/
theorem densitySecondMoment_pos {f : E → ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hf : HasFiniteSecondMoment f) : 0 < densitySecondMoment f := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  refine (densitySecondMoment_nonneg hf.1.nonneg).lt_of_ne' fun h0 ↦ ?_
  have hae : (fun x : E ↦ ‖x‖ ^ 2 * f x) =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hf.1.nonneg x)) hf.2).mp h0
  have hzero : volume ({(0 : E)} : Set E) = 0 := by
    have hsub := Measure.addHaar_submodule (volume : Measure E) (⊥ : Submodule ℝ E)
      (bot_lt_top (α := Submodule ℝ E)).ne
    rwa [show ((⊥ : Submodule ℝ E) : Set E) = {(0 : E)} from Submodule.bot_coe] at hsub
  have hf0 : f =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae, (ae_iff.mpr (by simp [hzero]) : ∀ᵐ x : E ∂volume, x ≠ 0)] with x hx hxn
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hxn))
  linarith [hf.1.integral_eq_one, show ∫ x, f x = 0 by rw [integral_congr_ae hf0, integral_zero]]

/-- Non-tautology witness on `ℝ`: the Cauchy density has unit mass but infinite second moment. -/
theorem isProbabilityDensity_cauchy_not_hasFiniteSecondMoment :
    IsProbabilityDensity (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) ∧
      ¬ HasFiniteSecondMoment (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) := by
  have hfun : (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) = fun x ↦ π⁻¹ * (1 + x ^ 2)⁻¹ :=
    funext fun x ↦ by rw [mul_inv, mul_comm]
  refine ⟨⟨fun _ ↦ by positivity, hfun ▸ integrable_inv_one_add_sq.const_mul π⁻¹, by
    rw [hfun, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ pi_ne_zero]⟩,
    fun hfin ↦ ?_⟩
  have hconst : IntegrableOn (fun _ : ℝ ↦ (2 * π)⁻¹) (Ici (1 : ℝ)) volume :=
    hfin.2.integrableOn.mono' aestronglyMeasurable_const <| by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs, mul_inv, mul_inv,
        show x ^ 2 * (π⁻¹ * (1 + x ^ 2)⁻¹) = (x ^ 2 * (1 + x ^ 2)⁻¹) * π⁻¹ by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith [Set.mem_Ici.mp hx]
  rcases (integrableOn_const_iff (by finiteness)).mp hconst with h0 | hlt
  · exact absurd (eNorm_eq_zero.mp h0) (inv_ne_zero (by positivity))
  · exact absurd hlt (by simp [Real.volume_Ici])
end DensitiesAndMoments

section Dilation
section DilationBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mass-preserving spatial dilation `|a|^n * f(a • x)` for `a ≠ 0`, guarded to `0` at `a = 0`. -/
def dilateDensity (a : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  if a = 0 then 0 else |a| ^ Module.finrank ℝ E * f (a • x)

theorem dilateDensity_def (a : ℝ) (f : E → ℝ) (x : E) :
    dilateDensity a f x = if a = 0 then 0 else |a| ^ Module.finrank ℝ E * f (a • x) := rfl

@[simp, grind =] theorem dilateDensity_apply (a : ℝ) (f : E → ℝ) (x : E) :
    dilateDensity a f x = if a = 0 then 0 else |a| ^ Module.finrank ℝ E * f (a • x) := rfl

theorem dilateDensity_of_pos {a : ℝ} (ha : 0 < a) (f : E → ℝ) (x : E) :
    dilateDensity a f x = a ^ Module.finrank ℝ E * f (a • x) := by simp [ha.ne', abs_of_pos ha]

theorem dilateDensity_nonneg (a : ℝ) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E) :
    0 ≤ dilateDensity a f x := by
  rw [dilateDensity_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (abs_nonneg a) _) (hf (a • x))

/-- Fréchet derivative of a mass-preserving dilation (`a > 0`). -/
theorem fderiv_dilateDensity {a : ℝ} (ha : 0 < a) (f : E → ℝ) (x : E) :
    fderiv ℝ (dilateDensity a f) x = a ^ (Module.finrank ℝ E + 1) • fderiv ℝ f (a • x) := by
  have hfun : dilateDensity a f = (a ^ Module.finrank ℝ E) • fun y ↦ f (a • y) :=
    funext fun y ↦ by rw [dilateDensity_of_pos ha, Pi.smul_apply, smul_eq_mul]
  rw [hfun, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul, pow_succ]
end DilationBasic
section DilationMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
/-- Mass-preserving dilation preserves total Lebesgue integral for every `a ≠ 0`. -/
theorem integral_dilateDensity {a : ℝ} (ha : a ≠ 0) (f : E → ℝ) :
    ∫ x, dilateDensity a f x = ∫ x, f x := by
  simp_rw [dilateDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  rw [integral_const_mul, Measure.integral_comp_smul volume f a, smul_eq_mul, abs_inv, abs_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (abs_ne_zero.mpr ha))]

/-- Mass-preserving dilation preserves Lebesgue probability densities for `a ≠ 0`. -/
theorem isProbabilityDensity_dilateDensity {a : ℝ} (ha : a ≠ 0) {f : E → ℝ}
    (hf : IsProbabilityDensity f) : IsProbabilityDensity (dilateDensity a f) :=
  ⟨dilateDensity_nonneg a hf.nonneg,
    ((hf.integrable.comp_smul ha).const_mul (|a| ^ Module.finrank ℝ E)).congr
      (ae_of_all _ fun x ↦ by simp [ha]),
    (integral_dilateDensity ha f).trans hf.integral_eq_one⟩

/-- Mass-preserving dilation preserves finite second moment for `a ≠ 0`. -/
theorem hasFiniteSecondMoment_dilateDensity {a : ℝ} (ha : a ≠ 0) {f : E → ℝ}
    (hf : HasFiniteSecondMoment f) : HasFiniteSecondMoment (dilateDensity a f) :=
  ⟨isProbabilityDensity_dilateDensity ha hf.1,
    ((hf.2.comp_smul ha).const_mul (|a| ^ Module.finrank ℝ E / a ^ 2)).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [dilateDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [ha])⟩

/-- Second-moment scaling under mass-preserving dilation (`a > 0`). -/
theorem densitySecondMoment_dilateDensity {a : ℝ} (ha : 0 < a) (f : E → ℝ) :
    densitySecondMoment (dilateDensity a f) = a ^ (-2 : ℝ) * densitySecondMoment f := by
  have hrew : (fun x : E ↦ ‖x‖ ^ 2 * dilateDensity a f x) =
      fun x ↦ (a ^ Module.finrank ℝ E * a ^ (-2 : ℝ)) * (‖a • x‖ ^ 2 * f (a • x)) :=
    funext fun x ↦ by
      rw [dilateDensity_of_pos ha, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg ha.le, rpow_natCast]
      field_simp [ha.ne']
  rw [densitySecondMoment_def, densitySecondMoment_def, hrew, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y : E ↦ ‖y‖ ^ 2 * f y) a (hR := ha.le),
    smul_eq_mul]; field_simp [pow_ne_zero (Module.finrank ℝ E) ha.ne']

/-- `Lᵖ` power-integral scaling under mass-preserving dilation (`a > 0`). -/
theorem integral_rpow_dilateDensity {a : ℝ} (ha : 0 < a) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (p : ℝ) :
    ∫ x, (dilateDensity a f x) ^ p =
      a ^ ((Module.finrank ℝ E : ℝ) * (p - 1)) * ∫ x, (f x) ^ p := by
  have hrew : (fun x : E ↦ (dilateDensity a f x) ^ p) =
      fun x ↦ (a ^ Module.finrank ℝ E) ^ p * (f (a • x)) ^ p := funext fun x ↦ by
    rw [dilateDensity_of_pos ha, mul_rpow (pow_nonneg ha.le _) (hf (a • x))]
  rw [hrew, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y : E ↦ (f y) ^ p) a (hR := ha.le),
    smul_eq_mul, ← mul_assoc, ← rpow_natCast a (Module.finrank ℝ E), ← rpow_mul ha.le,
    ← rpow_neg ha.le, ← rpow_add ha]; congr 2; ring
end DilationMeasure
end Dilation

section IsotropicGaussian
section IsotropicGaussianBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Centered isotropic Gaussian density `M_σ(x) = (2πσ)^(-n/2) exp(-‖x‖² / (2σ))` for `σ > 0`,
defined via `TauCeti.heatKernel (σ / 2)` and guarded to `0` for `σ ≤ 0`. -/
def isotropicGaussianPDF (σ : ℝ) (x : E) : ℝ := if 0 < σ then TauCeti.heatKernel (σ / 2) x else 0

theorem isotropicGaussianPDF_def (σ : ℝ) (x : E) :
    isotropicGaussianPDF σ x = if 0 < σ then TauCeti.heatKernel (σ / 2) x else 0 := rfl

theorem isotropicGaussianPDF_of_pos {σ : ℝ} (hσ : 0 < σ) (x : E) :
    isotropicGaussianPDF σ x = TauCeti.heatKernel (σ / 2) x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hσ h

theorem isotropicGaussianPDF_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) (x : E) :
    isotropicGaussianPDF σ x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hσ.not_gt

@[simp, grind =] theorem isotropicGaussianPDF_apply {σ : ℝ} (hσ : 0 < σ) (x : E) :
    isotropicGaussianPDF σ x =
      (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * σ)) := by
  rw [isotropicGaussianPDF_of_pos hσ, TauCeti.heatKernel_apply]; congr 2 <;> ring

theorem isotropicGaussianPDF_pos {σ : ℝ} (hσ : 0 < σ) (x : E) : 0 < isotropicGaussianPDF σ x :=
  isotropicGaussianPDF_of_pos hσ x ▸ TauCeti.heatKernel_pos (half_pos hσ) x

theorem isotropicGaussianPDF_nonneg (σ : ℝ) (x : E) : 0 ≤ isotropicGaussianPDF σ x := by
  by_cases hσ : 0 < σ
  · exact (isotropicGaussianPDF_pos hσ x).le
  · rw [isotropicGaussianPDF_of_nonpos (le_of_not_gt hσ)]

theorem isotropicGaussianPDF_neg (σ : ℝ) (x : E) :
    isotropicGaussianPDF σ (-x) = isotropicGaussianPDF σ x := by
  rw [isotropicGaussianPDF_def, isotropicGaussianPDF_def]; split_ifs
  · exact TauCeti.heatKernel_neg (σ / 2) x
  · rfl

/-- Smoothness (`C^k`) of `isotropicGaussianPDF σ` for every `σ : ℝ`. -/
theorem contDiff_isotropicGaussianPDF (σ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (isotropicGaussianPDF σ : E → ℝ) := by
  by_cases hσ : 0 < σ
  · exact (funext (isotropicGaussianPDF_of_pos hσ) :
      (isotropicGaussianPDF σ : E → ℝ) = TauCeti.heatKernel (σ / 2)) ▸
      TauCeti.contDiff_heatKernel (σ / 2)
  · exact (funext fun x ↦ isotropicGaussianPDF_of_nonpos (le_of_not_gt hσ) x :
      (isotropicGaussianPDF σ : E → ℝ) = fun _ ↦ 0) ▸ contDiff_const

/-- Log-gradient of the isotropic Gaussian (`σ > 0`): `D(log M_σ)(x) = -(σ⁻¹) • innerSL ℝ x`. -/
theorem fderiv_log_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) (x : E) :
    fderiv ℝ (fun y : E ↦ Real.log (isotropicGaussianPDF σ y)) x = -(σ⁻¹) • innerSL ℝ x := by
  set c : ℝ := (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2); have hc : 0 < c := by positivity
  have hlog : (fun y : E ↦ Real.log (isotropicGaussianPDF σ y)) =
      fun y ↦ Real.log c + (-(2 * σ)⁻¹) * ‖y‖ ^ 2 := funext fun y ↦ by
    rw [isotropicGaussianPDF_apply hσ, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [hlog, fderiv_const_add, fderiv_const_mul (hasStrictFDerivAt_norm_sq x).differentiableAt,
    fderiv_norm_sq_apply, show (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x from
      (Nat.cast_smul_eq_nsmul ℝ 2 _).symm, smul_smul]; congr 1; field_simp [hσ.ne']

private lemma mul_log_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) (f : E → ℝ) (x : E) :
    f x * Real.log (isotropicGaussianPDF σ x) =
      (-(Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * σ)) * f x -
        (2 * σ)⁻¹ * (‖x‖ ^ 2 * f x) := by
  rw [isotropicGaussianPDF_apply hσ, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_exp]; ring

private lemma norm_sq_mul_isotropicGaussianPDF_comp [FiniteDimensional ℝ E] {σ : ℝ} (hσ : 0 < σ) :
    (fun x : E ↦ ‖x‖ ^ 2 * isotropicGaussianPDF σ x) ∘
        ((stdOrthonormalBasis ℝ E).repr.symm ∘ WithLp.toLp 2) =
      fun y : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i : Fin (Module.finrank ℝ E),
        y i ^ 2 * ∏ j : Fin (Module.finrank ℝ E), gaussianPDFReal 0 σ.toNNReal (y j) := by
  funext y; simp only [Function.comp_apply]
  have hnorm : ‖(stdOrthonormalBasis ℝ E).repr.symm (WithLp.toLp 2 y)‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ E), y j ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  have hterm (j : Fin (Module.finrank ℝ E)) : gaussianPDFReal 0 σ.toNNReal (y j) =
      (2 * π * σ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y j) ^ 2 / (2 * σ)) := by
    rw [gaussianPDFReal_def]; dsimp only
    rw [sub_zero, Real.coe_toNNReal σ hσ.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  rw [hnorm, Finset.sum_mul]; congr 1; funext i; congr 1
  rw [isotropicGaussianPDF_apply hσ, hnorm]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_natCast ((2 * π * σ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (by positivity),
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]; congr 2; ring
end IsotropicGaussianBasic

section IsotropicGaussianMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Integrability of `isotropicGaussianPDF σ` for every `σ : ℝ`. -/
theorem integrable_isotropicGaussianPDF (σ : ℝ) :
    Integrable (isotropicGaussianPDF σ : E → ℝ) volume := by
  by_cases hσ : 0 < σ
  · exact (funext (isotropicGaussianPDF_of_pos hσ) :
      (isotropicGaussianPDF σ : E → ℝ) = TauCeti.heatKernel (σ / 2)) ▸
      TauCeti.integrable_heatKernel (half_pos hσ)
  · exact (funext fun x ↦ isotropicGaussianPDF_of_nonpos (le_of_not_gt hσ) x :
      (isotropicGaussianPDF σ : E → ℝ) = fun _ ↦ 0) ▸ integrable_zero _ _ _

/-- Unit mass `∫ M_σ = 1` for `σ > 0`. -/
theorem integral_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : E, isotropicGaussianPDF σ x = 1 := by
  simp_rw [isotropicGaussianPDF_of_pos hσ]; exact TauCeti.integral_heatKernel (half_pos hσ)

/-- `isotropicGaussianPDF σ` is a Lebesgue probability density for `σ > 0`. -/
theorem isProbabilityDensity_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityDensity (isotropicGaussianPDF σ : E → ℝ) :=
  ⟨isotropicGaussianPDF_nonneg σ, integrable_isotropicGaussianPDF σ,
    integral_isotropicGaussianPDF hσ⟩

/-- Zero first moment `densityFirstMoment (isotropicGaussianPDF σ) = 0`. -/
theorem densityFirstMoment_isotropicGaussianPDF (σ : ℝ) :
    densityFirstMoment (isotropicGaussianPDF σ : E → ℝ) = 0 := by
  rw [densityFirstMoment_def]
  have hneg : ∫ x : E, isotropicGaussianPDF σ x • x = -(∫ x : E, isotropicGaussianPDF σ x • x) := by
    let e := LinearIsometryEquiv.neg ℝ (E := E)
    have hcomp := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x : E ↦ isotropicGaussianPDF σ x • x)
    have hpt : (fun x : E ↦ isotropicGaussianPDF σ (e x) • e x) =
        fun x ↦ -(isotropicGaussianPDF σ x • x) := funext fun x ↦ by
      change isotropicGaussianPDF σ (-x) • (-x) = _; rw [isotropicGaussianPDF_neg, smul_neg]
    rw [hpt, integral_neg] at hcomp; exact hcomp.symm
  exact (smul_eq_zero.mp (show (2 : ℝ) • (∫ x : E, isotropicGaussianPDF σ x • x) = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg)).resolve_left two_ne_zero

private lemma integrable_coord_sq_mul_prod_gaussian {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (i : Fin n) :
    Integrable (fun y : Fin n → ℝ ↦
      y i ^ 2 * ∏ j : Fin n, gaussianPDFReal 0 σ.toNNReal (y j)) volume ∧
    (∫ y : Fin n → ℝ, y i ^ 2 * ∏ j : Fin n, gaussianPDFReal 0 σ.toNNReal (y j)) = σ := by
  classical
  have hσ_ne : σ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ).ne'
  let g : Fin n → ℝ → ℝ := fun j t ↦
    if j = i then t ^ 2 * gaussianPDFReal 0 σ.toNNReal t else gaussianPDFReal 0 σ.toNNReal t
  have hrew : (fun y : Fin n → ℝ ↦ y i ^ 2 * ∏ j : Fin n, gaussianPDFReal 0 σ.toNNReal (y j)) =
      fun y ↦ ∏ j : Fin n, g j (y j) := funext fun y ↦ by
    have he : ∏ j ∈ Finset.univ.erase i, g j (y j) =
        ∏ j ∈ Finset.univ.erase i, gaussianPDFReal 0 σ.toNNReal (y j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
    rw [← Finset.mul_prod_erase _ (fun j ↦ g j (y j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j ↦ gaussianPDFReal 0 σ.toNNReal (y j)) (Finset.mem_univ i),
      he]; simp [g, mul_assoc]
  have hg_int (j : Fin n) : Integrable (g j) volume := by
    by_cases hji : j = i
    · exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) hσ_ne).mp ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)).congr
        (ae_of_all _ fun t ↦ by simp [g, hji, smul_eq_mul, mul_comm])
    · exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) hσ_ne).mp (integrable_const (1 : ℝ))).congr (ae_of_all _ fun t ↦ by simp [g, hji])
  refine ⟨hrew ▸ Integrable.fintype_prod hg_int, ?_⟩
  rw [hrew, integral_fintype_prod_volume_eq_prod,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ t, g j t) (Finset.mem_univ i),
    Finset.prod_eq_one fun j hj ↦ by
      simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
      exact integral_gaussianPDFReal_eq_one 0 hσ_ne, mul_one]
  simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [show ∫ t : ℝ, t ^ 2 * gaussianPDFReal 0 σ.toNNReal t =
      ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 σ.toNNReal by
    rw [integral_gaussianReal_eq_integral_smul hσ_ne]
    congr 1; funext t; rw [smul_eq_mul, mul_comm],
    TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal σ hσ.le]; ring

private lemma norm_sq_mul_isotropicGaussianPDF_aux {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * isotropicGaussianPDF σ x) volume ∧
      densitySecondMoment (isotropicGaussianPDF σ : E → ℝ) = (Module.finrank ℝ E : ℝ) * σ := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  let mp := e.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ E)))
  let emb := e.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).measurableEmbedding
  refine ⟨(mp.integrable_comp_emb emb).mp (by
    rw [norm_sq_mul_isotropicGaussianPDF_comp hσ]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_sq_mul_prod_gaussian hσ i).1), ?_⟩
  rw [densitySecondMoment_def, ← mp.integral_comp emb]
  change ∫ y, ((fun x : E ↦ ‖x‖ ^ 2 * isotropicGaussianPDF σ x) ∘ (e ∘ WithLp.toLp 2)) y = _
  rw [norm_sq_mul_isotropicGaussianPDF_comp hσ, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_sq_mul_prod_gaussian hσ i).1]
  simp_rw [(integrable_coord_sq_mul_prod_gaussian hσ _).2]; simp [Finset.sum_const, nsmul_eq_mul]

/-- Integrability of `‖x‖² M_σ(x)` for every `σ : ℝ`. -/
theorem integrable_norm_sq_mul_isotropicGaussianPDF (σ : ℝ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * isotropicGaussianPDF σ x) volume := by
  by_cases hσ : 0 < σ
  · exact (norm_sq_mul_isotropicGaussianPDF_aux hσ).1
  · exact (funext fun x ↦ by rw [isotropicGaussianPDF_of_nonpos (le_of_not_gt hσ), mul_zero] :
      (fun x : E ↦ ‖x‖ ^ 2 * isotropicGaussianPDF σ x) = fun _ ↦ 0) ▸ integrable_zero _ _ _

/-- For `σ > 0`, `isotropicGaussianPDF σ` has finite second moment. -/
theorem hasFiniteSecondMoment_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    HasFiniteSecondMoment (isotropicGaussianPDF σ : E → ℝ) :=
  ⟨isProbabilityDensity_isotropicGaussianPDF hσ, integrable_norm_sq_mul_isotropicGaussianPDF σ⟩

/-- Closed-form second moment `densitySecondMoment (isotropicGaussianPDF σ) = finrank ℝ E * σ`. -/
theorem densitySecondMoment_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    densitySecondMoment (isotropicGaussianPDF σ : E → ℝ) = (Module.finrank ℝ E : ℝ) * σ :=
  (norm_sq_mul_isotropicGaussianPDF_aux hσ).2
end IsotropicGaussianMeasure
end IsotropicGaussian

section EntropyAndFisher
/-- Pointwise log-gradient identity for differentiable `f` with `0 < f x`. -/
theorem mul_norm_fderiv_log_sq_eq_div {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x) :
    f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 = ‖fderiv ℝ f x‖ ^ 2 / f x := by
  rw [(hf.hasFDerivAt.log hpos.ne').fderiv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, inv_pow]; field_simp [hpos.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Euclidean Shannon differential entropy `h(f) = -∫ x, f x * log (f x)` of `f : E → ℝ`. -/
def shannonDiffEntropy (f : E → ℝ) : ℝ := -∫ x, f x * Real.log (f x)

theorem shannonDiffEntropy_def (f : E → ℝ) :
    shannonDiffEntropy f = -∫ x, f x * Real.log (f x) := rfl

@[simp, grind =] theorem shannonDiffEntropy_apply (f : E → ℝ) :
    shannonDiffEntropy f = -∫ x, f x * Real.log (f x) := rfl

/-- Euclidean Shannon entropy power `exp((2 / n) * h(f))` for `n = finrank ℝ E ≠ 0`, else `0`. -/
def shannonEntropyPower (f : E → ℝ) : ℝ :=
  if Module.finrank ℝ E = 0 then 0
  else Real.exp (2 / (Module.finrank ℝ E : ℝ) * shannonDiffEntropy f)

theorem shannonEntropyPower_def (f : E → ℝ) :
    shannonEntropyPower f = if Module.finrank ℝ E = 0 then 0
      else Real.exp (2 / (Module.finrank ℝ E : ℝ) * shannonDiffEntropy f) := rfl

@[simp, grind =] theorem shannonEntropyPower_apply (f : E → ℝ) :
    shannonEntropyPower f = if Module.finrank ℝ E = 0 then 0
      else Real.exp (2 / (Module.finrank ℝ E : ℝ) * shannonDiffEntropy f) := rfl

theorem shannonEntropyPower_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) (f : E → ℝ) :
    shannonEntropyPower f = Real.exp (2 / (Module.finrank ℝ E : ℝ) * shannonDiffEntropy f) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hdim.ne'

theorem shannonEntropyPower_pos (hdim : 0 < Module.finrank ℝ E) (f : E → ℝ) :
    0 < shannonEntropyPower f := shannonEntropyPower_of_finrank_pos hdim f ▸ Real.exp_pos _

/-- Euclidean Fisher information in score-norm form: `I(f) = ∫ x, f x * ‖D (log ∘ f) x‖ ^ 2`. -/
def densityFisherInfo (f : E → ℝ) : ℝ := ∫ x, f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2

theorem densityFisherInfo_def (f : E → ℝ) :
    densityFisherInfo f = ∫ x, f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 := rfl

@[simp, grind =] theorem fisherInfo_apply (f : E → ℝ) :
    densityFisherInfo f = ∫ x, f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 := rfl

/-- Euclidean Fisher information in quotient form: `∫ x in {x | 0 < f x}, ‖D f x‖ ^ 2 / f x`. -/
def fisherInfoQuot (f : E → ℝ) : ℝ := ∫ x in {x : E | 0 < f x}, ‖fderiv ℝ f x‖ ^ 2 / f x

theorem fisherInfoQuot_def (f : E → ℝ) :
    fisherInfoQuot f = ∫ x in {x : E | 0 < f x}, ‖fderiv ℝ f x‖ ^ 2 / f x := rfl

@[simp, grind =] theorem fisherInfoQuot_apply (f : E → ℝ) :
    fisherInfoQuot f = ∫ x in {x : E | 0 < f x}, ‖fderiv ℝ f x‖ ^ 2 / f x := rfl

theorem fisherInfo_nonneg {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ densityFisherInfo f :=
  integral_nonneg fun x ↦ mul_nonneg (hf x) (sq_nonneg _)

theorem fisherInfoQuot_nonneg {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ fisherInfoQuot f :=
  setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (hf x))

/-- Equivalence of `densityFisherInfo` and `fisherInfoQuot` for a nonnegative differentiable
density. -/
theorem fisherInfo_eq_fisherInfoQuot {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_diff : Differentiable ℝ f) : densityFisherInfo f = fisherInfoQuot f := by
  rw [densityFisherInfo_def, fisherInfoQuot_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x : E | 0 < f x}) fun x hx ↦ by
      have hfx : f x = 0 := le_antisymm (not_lt.mp hx) (hf_nn x); simp [hfx]]
  exact setIntegral_congr_fun (isOpen_lt continuous_const hf_diff.continuous).measurableSet
    fun x hx ↦ mul_norm_fderiv_log_sq_eq_div (hf_diff x) hx

/-- Shannon differential entropy scaling under mass-preserving dilation (`a > 0`). -/
theorem shannonDiffEntropy_dilateDensity {a : ℝ} (ha : 0 < a) {f : E → ℝ}
    (hf : IsProbabilityDensity f) (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    shannonDiffEntropy (dilateDensity a f) =
      shannonDiffEntropy f - (Module.finrank ℝ E : ℝ) * Real.log a := by
  set n := Module.finrank ℝ E; rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
  have hrew : (fun x : E ↦ dilateDensity a f x * Real.log (dilateDensity a f x)) =
      fun x ↦ a ^ n * (f (a • x) * ((n : ℝ) * Real.log a)) +
        a ^ n * (f (a • x) * Real.log (f (a • x))) := funext fun x ↦ by
    rw [dilateDensity_of_pos ha]
    rcases (hf.nonneg (a • x)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_mul (pow_pos ha n).ne' hpos.ne', Real.log_pow]; ring
  rw [hrew, integral_add (((hf.integrable.comp_smul ha.ne').mul_const _).const_mul _)
      ((hlog.comp_smul ha.ne').const_mul _), integral_const_mul, integral_const_mul,
    integral_mul_const, Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le),
    Measure.integral_comp_smul_of_nonneg volume (fun y ↦ f y * Real.log (f y)) a (hR := ha.le),
    smul_eq_mul, smul_eq_mul, hf.integral_eq_one, mul_one,
    mul_inv_cancel_left₀ (pow_pos ha n).ne', mul_inv_cancel_left₀ (pow_pos ha n).ne']; ring

/-- Shannon entropy power scaling under mass-preserving dilation (`a > 0`). -/
theorem shannonEntropyPower_dilateDensity {a : ℝ} (ha : 0 < a) (hdim : 0 < Module.finrank ℝ E)
    {f : E → ℝ} (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    shannonEntropyPower (dilateDensity a f) = a ^ (-2 : ℝ) * shannonEntropyPower f := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [shannonEntropyPower_of_finrank_pos hdim, shannonEntropyPower_of_finrank_pos hdim,
    shannonDiffEntropy_dilateDensity ha hf hlog, mul_sub,
    show 2 / (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * Real.log a) =
      2 * Real.log a by field_simp [hn], sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp _),
    show -(2 * Real.log a) = Real.log a * (-2 : ℝ) by ring, ← Real.rpow_def_of_pos ha]

/-- Quotient Fisher information scaling under mass-preserving dilation (`a > 0`). -/
theorem fisherInfoQuot_dilateDensity {a : ℝ} (ha : 0 < a) (f : E → ℝ) :
    fisherInfoQuot (dilateDensity a f) = a ^ 2 * fisherInfoQuot f := by
  rw [fisherInfoQuot_def, fisherInfoQuot_def]
  have hset : a • {x : E | 0 < dilateDensity a f x} = {y : E | 0 < f y} := by
    ext y; rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    change 0 < dilateDensity a f (a⁻¹ • y) ↔ 0 < f y
    rw [dilateDensity_of_pos ha, smul_inv_smul₀ ha.ne',
      mul_pos_iff_of_pos_left (pow_pos ha (Module.finrank ℝ E))]
  have hrew : (fun x : E ↦ ‖fderiv ℝ (dilateDensity a f) x‖ ^ 2 / dilateDensity a f x) =
      fun x ↦ a ^ (Module.finrank ℝ E + 2) * (‖fderiv ℝ f (a • x)‖ ^ 2 / f (a • x)) :=
    funext fun x ↦ by
      rw [fderiv_dilateDensity ha, dilateDensity_of_pos ha, norm_smul,
        Real.norm_of_nonneg (pow_nonneg ha.le _), mul_pow,
        show (a ^ (Module.finrank ℝ E + 1)) ^ 2 * ‖fderiv ℝ f (a • x)‖ ^ 2 =
          a ^ Module.finrank ℝ E * (a ^ (Module.finrank ℝ E + 2) * ‖fderiv ℝ f (a • x)‖ ^ 2) by
            ring, mul_div_mul_left _ _ (pow_pos ha (Module.finrank ℝ E)).ne', mul_div_assoc]
  rw [hrew, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ ‖fderiv ℝ f y‖ ^ 2 / f y) _ ha,
    hset, smul_eq_mul, ← mul_assoc, pow_add]; field_simp [(pow_pos ha (Module.finrank ℝ E)).ne']

/-- Score-norm Fisher information scaling under mass-preserving dilation (`a > 0`). -/
theorem fisherInfo_dilateDensity {a : ℝ} (ha : 0 < a) {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_cont : Continuous f) :
    densityFisherInfo (dilateDensity a f) = a ^ 2 * densityFisherInfo f := by
  rw [densityFisherInfo_def, densityFisherInfo_def]
  have hrew : (fun x : E ↦
      dilateDensity a f x * ‖fderiv ℝ (fun y ↦ Real.log (dilateDensity a f y)) x‖ ^ 2) =
      fun x ↦ a ^ (Module.finrank ℝ E + 2) *
        (f (a • x) * ‖fderiv ℝ (fun y ↦ Real.log (f y)) (a • x)‖ ^ 2) := funext fun x ↦ by
    rw [dilateDensity_of_pos ha]
    rcases (hf_nn (a • x)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hev : (fun y ↦ Real.log (dilateDensity a f y)) =ᶠ[𝓝 x]
          fun y ↦ Real.log (a ^ Module.finrank ℝ E) + Real.log (f (a • y)) := by
        filter_upwards [(isOpen_lt continuous_const
          (hf_cont.comp (continuous_const_smul a))).mem_nhds hpos] with y hy
        change 0 < f (a • y) at hy
        rw [dilateDensity_of_pos ha, Real.log_mul (pow_pos ha _).ne' hy.ne']
      rw [hev.fderiv_eq, fderiv_const_add, fderiv_comp_smul (f := fun z ↦ Real.log (f z)) a,
        norm_smul, Real.norm_of_nonneg ha.le, mul_pow, pow_add]; ring
  rw [hrew, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun y ↦ f y * ‖fderiv ℝ (fun z ↦ Real.log (f z)) y‖ ^ 2) a (hR := ha.le),
    smul_eq_mul, ← mul_assoc, pow_add]; field_simp [(pow_pos ha (Module.finrank ℝ E)).ne']

private lemma integral_mul_log_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : HasFiniteSecondMoment f) (hm2 : densitySecondMoment f = (Module.finrank ℝ E : ℝ) * σ) :
    Integrable (fun x ↦ f x * Real.log (isotropicGaussianPDF σ x)) volume ∧
      ∫ x, f x * Real.log (isotropicGaussianPDF σ x) =
        -(Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * σ) := by
  simp_rw [mul_log_isotropicGaussianPDF hσ]
  refine ⟨(hf.1.integrable.const_mul _).sub (hf.2.const_mul _), ?_⟩
  rw [integral_sub (hf.1.integrable.const_mul _) (hf.2.const_mul _), integral_const_mul,
    integral_const_mul, hf.1.integral_eq_one, mul_one, ← densitySecondMoment_def, hm2,
    show 2 * π * Real.exp 1 * σ = (2 * π * σ) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; field_simp [hσ.ne']; ring

/-- Closed-form Shannon differential entropy `h(M_σ) = (n / 2) * log (2πeσ)` (`σ > 0`). -/
theorem shannonDiffEntropy_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    shannonDiffEntropy (isotropicGaussianPDF σ : E → ℝ) =
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * σ) := by
  rw [shannonDiffEntropy_def, (integral_mul_log_isotropicGaussianPDF hσ
    (hasFiniteSecondMoment_isotropicGaussianPDF hσ)
    (densitySecondMoment_isotropicGaussianPDF hσ)).2]; ring

/-- Closed-form Shannon entropy power `N(M_σ) = 2πeσ` (`σ > 0`, `n > 0`). -/
theorem shannonEntropyPower_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ)
    (hdim : 0 < Module.finrank ℝ E) :
    shannonEntropyPower (isotropicGaussianPDF σ : E → ℝ) = 2 * π * Real.exp 1 * σ := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [shannonEntropyPower_of_finrank_pos hdim, shannonDiffEntropy_isotropicGaussianPDF hσ,
    show 2 / (Module.finrank ℝ E : ℝ) *
      ((Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * σ)) =
      Real.log (2 * π * Real.exp 1 * σ) by field_simp [hn], Real.exp_log (by positivity)]

/-- Closed-form Fisher information `I(M_σ) = finrank ℝ E / σ` (`σ > 0`). -/
theorem fisherInfo_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    densityFisherInfo (isotropicGaussianPDF σ : E → ℝ) = (Module.finrank ℝ E : ℝ) / σ := by
  rw [densityFisherInfo_def]
  simp_rw [fderiv_log_isotropicGaussianPDF hσ, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hσ), innerSL_apply_norm, mul_pow,
    show ∀ x : E, isotropicGaussianPDF σ x * ((σ⁻¹) ^ 2 * ‖x‖ ^ 2) =
      (σ⁻¹) ^ 2 * (‖x‖ ^ 2 * isotropicGaussianPDF σ x) from fun _ ↦ by ring]
  rw [integral_const_mul, ← densitySecondMoment_def, densitySecondMoment_isotropicGaussianPDF hσ]
  field_simp [hσ.ne']

/-- Closed-form quotient Fisher information `I_quot(M_σ) = finrank ℝ E / σ` (`σ > 0`). -/
theorem fisherInfoQuot_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    fisherInfoQuot (isotropicGaussianPDF σ : E → ℝ) = (Module.finrank ℝ E : ℝ) / σ := by
  rw [← fisherInfo_eq_fisherInfoQuot (isotropicGaussianPDF_nonneg σ)
      ((contDiff_isotropicGaussianPDF σ (k := 1)).differentiable one_ne_zero),
    fisherInfo_isotropicGaussianPDF hσ]

/-- Gaussian score-position identity `-∫ D(log M_σ)(x)(x) M_σ(x) = finrank ℝ E` (`σ > 0`). -/
theorem neg_integral_fderiv_log_apply_self_isotropicGaussianPDF {σ : ℝ} (hσ : 0 < σ) :
    -∫ x : E, fderiv ℝ (fun y ↦ Real.log (isotropicGaussianPDF σ y)) x x *
        isotropicGaussianPDF σ x = (Module.finrank ℝ E : ℝ) := by
  simp_rw [fderiv_log_isotropicGaussianPDF hσ, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul,
    show ∀ x : E, -(σ⁻¹) * ‖x‖ ^ 2 * isotropicGaussianPDF σ x =
      -(σ⁻¹ * (‖x‖ ^ 2 * isotropicGaussianPDF σ x)) from fun _ ↦ by ring]
  rw [integral_neg, neg_neg, integral_const_mul, ← densitySecondMoment_def,
    densitySecondMoment_isotropicGaussianPDF hσ]; field_simp [hσ.ne']

/-- **Euclidean Gaussian maximum-entropy inequality**: `h(f) ≤ (n/2) log(2πe E(f)/n)`. -/
theorem shannonDiffEntropy_le_gaussian_of_secondMoment {f : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    shannonDiffEntropy f ≤
      (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (2 * π * Real.exp 1 * (densitySecondMoment f / (Module.finrank ℝ E : ℝ))) := by
  set σ : ℝ := densitySecondMoment f / (Module.finrank ℝ E : ℝ)
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hdim
  have hσ_pos : 0 < σ := div_pos (densitySecondMoment_pos hdim hf) hn_pos
  obtain ⟨hfg_int, hfg_val⟩ := integral_mul_log_isotropicGaussianPDF hσ_pos hf
    (by dsimp only [σ]; field_simp [hn_pos.ne'])
  have hint_le : ∫ x, (f x - isotropicGaussianPDF σ x) ≤
      ∫ x, (f x * Real.log (f x) - f x * Real.log (isotropicGaussianPDF σ x)) :=
    integral_mono (hf.1.integrable.sub (integrable_isotropicGaussianPDF σ)) (hlog.sub hfg_int)
      fun x ↦ Real.sub_le_mul_log_sub_mul_log (hf.1.nonneg x) (isotropicGaussianPDF_nonneg σ x)
        fun h0 ↦ absurd h0 (isotropicGaussianPDF_pos hσ_pos x).ne'
  rw [integral_sub hf.1.integrable (integrable_isotropicGaussianPDF σ), integral_sub hlog hfg_int,
    hf.1.integral_eq_one, integral_isotropicGaussianPDF hσ_pos, sub_self, hfg_val] at hint_le
  rw [shannonDiffEntropy_def]; linarith

/-- **Gaussian upper bound on Shannon entropy power**: `N(f) ≤ 2πe * E(f) / finrank ℝ E`. -/
theorem shannonEntropyPower_le_gaussian {f : E → ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hf : HasFiniteSecondMoment f) (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    shannonEntropyPower f ≤
      2 * π * Real.exp 1 * (densitySecondMoment f / (Module.finrank ℝ E : ℝ)) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hdim
  have hE_pos : 0 < densitySecondMoment f := densitySecondMoment_pos hdim hf
  rw [shannonEntropyPower_of_finrank_pos hdim]
  refine (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
    (shannonDiffEntropy_le_gaussian_of_secondMoment hdim hf hlog)
    (by positivity : (0 : ℝ) ≤ 2 / Module.finrank ℝ E)).trans_eq
    (by field_simp [hn_pos.ne']))).trans_eq (Real.exp_log (by positivity))

private lemma cramerRao_defect_eq {f : E → ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hf : HasFiniteSecondMoment f)
    (hI : Integrable (fun x ↦ f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2) volume)
    (hibp : ∫ x, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x = -(Module.finrank ℝ E : ℝ)) :
    Integrable (fun x ↦ f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x +
        ((Module.finrank ℝ E : ℝ) / densitySecondMoment f) • innerSL ℝ x‖ ^ 2) volume ∧
      ∫ x, f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x +
          ((Module.finrank ℝ E : ℝ) / densitySecondMoment f) • innerSL ℝ x‖ ^ 2 =
        densityFisherInfo f - (Module.finrank ℝ E : ℝ) ^ 2 / densitySecondMoment f := by
  set n : ℝ := (Module.finrank ℝ E : ℝ); set m2 : ℝ := densitySecondMoment f; set c : ℝ := n / m2
  have hm2_pos : 0 < m2 := densitySecondMoment_pos hdim hf
  have hdual (x : E) : ‖fderiv ℝ (fun y ↦ Real.log (f y)) x + c • innerSL ℝ x‖ ^ 2 =
      ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 +
        2 * c * fderiv ℝ (fun y ↦ Real.log (f y)) x x + c ^ 2 * ‖x‖ ^ 2 := by
    set L := fderiv ℝ (fun y ↦ Real.log (f y)) x; set φ := (InnerProductSpace.toDual ℝ E).symm
    have hmap : φ (L + c • innerSL ℝ x) = φ L + c • x := by
      rw [map_add, map_smul]; congr 2; exact (InnerProductSpace.toDual ℝ E).symm_apply_apply x
    rw [← φ.norm_map, hmap, norm_add_sq_real, φ.norm_map, inner_smul_right,
      InnerProductSpace.toDual_symm_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hcross : Integrable (fun x ↦ fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x) volume :=
    Integrable.of_integral_ne_zero (hibp ▸ neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hdim.ne'))
  have h12 : Integrable (fun x ↦ f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 +
      2 * c * (fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x)) volume :=
    hI.add (hcross.const_mul (2 * c))
  have hfun : (fun x ↦ f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x + c • innerSL ℝ x‖ ^ 2) =
      fun x ↦ (f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2 +
        2 * c * (fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x)) +
      c ^ 2 * (‖x‖ ^ 2 * f x) := funext fun x ↦ by rw [hdual x]; ring
  refine ⟨hfun ▸ h12.add (hf.2.const_mul (c ^ 2)), ?_⟩
  rw [hfun, integral_add h12 (hf.2.const_mul (c ^ 2)), integral_add hI (hcross.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, hibp, ← densityFisherInfo_def,
    ← densitySecondMoment_def]
  dsimp only [c, m2]; field_simp [hm2_pos.ne']; ring

/-- **Euclidean Cramér–Rao inequality**:
`(finrank ℝ E)^2 ≤ densitySecondMoment f * densityFisherInfo f`
under finite second moment, finite Fisher information, and score-position IBP. -/
theorem cramerRao_ineq {f : E → ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hf : HasFiniteSecondMoment f)
    (hI : Integrable (fun x ↦ f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2) volume)
    (hibp : ∫ x, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x = -(Module.finrank ℝ E : ℝ)) :
    (Module.finrank ℝ E : ℝ) ^ 2 ≤ densitySecondMoment f * densityFisherInfo f := by
  have hdiv : (Module.finrank ℝ E : ℝ) ^ 2 / densitySecondMoment f ≤ densityFisherInfo f :=
    sub_nonneg.mp ((cramerRao_defect_eq hdim hf hI hibp).2 ▸
      integral_nonneg fun x ↦ mul_nonneg (hf.1.nonneg x) (sq_nonneg _))
  rwa [div_le_iff₀ (densitySecondMoment_pos hdim hf), mul_comm] at hdiv

/-- **Equality characterization in the Euclidean Cramér–Rao inequality**: equality holds iff a.e.
on `{f ≠ 0}` the log-gradient equals `-(finrank ℝ E / densitySecondMoment f) • innerSL ℝ x`. -/
theorem cramerRao_eq_iff {f : E → ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hf : HasFiniteSecondMoment f)
    (hI : Integrable (fun x ↦ f x * ‖fderiv ℝ (fun y ↦ Real.log (f y)) x‖ ^ 2) volume)
    (hibp : ∫ x, fderiv ℝ (fun y ↦ Real.log (f y)) x x * f x = -(Module.finrank ℝ E : ℝ)) :
    (Module.finrank ℝ E : ℝ) ^ 2 = densitySecondMoment f * densityFisherInfo f ↔
      ∀ᵐ x : E ∂volume, f x ≠ 0 →
        fderiv ℝ (fun y ↦ Real.log (f y)) x =
          -((Module.finrank ℝ E : ℝ) / densitySecondMoment f) • innerSL ℝ x := by
  obtain ⟨hint, hdef⟩ := cramerRao_defect_eq hdim hf hI hibp
  rw [show (Module.finrank ℝ E : ℝ) ^ 2 = densitySecondMoment f * densityFisherInfo f ↔
        densityFisherInfo f - (Module.finrank ℝ E : ℝ) ^ 2 / densitySecondMoment f = 0 by
      rw [sub_eq_zero, eq_div_iff (densitySecondMoment_pos hdim hf).ne', mul_comm, eq_comm],
    ← hdef, integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (hf.1.nonneg x) (sq_nonneg _)) hint]
  refine ⟨fun hae ↦ hae.mono fun x hx hfx ↦ ?_, fun hae ↦ hae.mono fun x hx ↦ ?_⟩
  · have hnorm := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hfx)
    rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at hnorm; simpa [neg_smul] using hnorm
  · by_cases hfx : f x = 0
    · simp [hfx]
    · simp [hx hfx, neg_smul]
end EntropyAndFisher

section OneDimBridge
private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) : ‖fderiv ℝ f x‖ = |deriv f x| := by
  rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

/-- Any 1D Lebesgue probability density with integrable `(deriv f)² / f` has integrable
`deriv f`. -/
theorem integrable_deriv_of_fisherInfoQuot {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hJ : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) : Integrable (deriv f) volume := by
  refine ((hf.integrable.add hJ).div_const 2).mono' (measurable_deriv f).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases (hf.nonneg x).eq_or_lt with h0 | hpos
  · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y ↦ h0.symm ▸ hf.nonneg y)]; simp [← h0]
  · have h2 := (div_le_div_iff_of_pos_right hpos).mpr
      (by nlinarith [sq_nonneg (|deriv f x| - f x), sq_abs (deriv f x)] :
        2 * |deriv f x| * f x ≤ f x ^ 2 + (deriv f x) ^ 2)
    rw [mul_div_cancel_right₀ _ hpos.ne', show (f x ^ 2 + (deriv f x) ^ 2) / f x =
      f x + (deriv f x) ^ 2 / f x by field_simp [hpos.ne']] at h2
    dsimp only [Pi.add_apply]; linarith

/-- Any 1D Lebesgue probability density whose induced measure has finite `diffEntropy` (`≠ ⊥` and
`≠ ⊤`) automatically has integrable `x ↦ f x * Real.log (f x)`. -/
theorem integrable_mul_log_of_diffEntropy_ne_bot_ne_top {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hbot : diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≠ ⊥)
    (htop : diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≠ ⊤) :
    Integrable (fun x ↦ f x * Real.log (f x)) volume := by
  have hg_am : AEMeasurable (fun x ↦ (f x).toNNReal) volume :=
    hf.integrable.aestronglyMeasurable.aemeasurable.real_toNNReal
  have hpe : TauCeti.potentialEnergy (fun x ↦ f x * Real.log (f x)) volume =
      -diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    rw [diffEntropy_def, relDiffEntropy_def, neg_neg,
      show (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
        volume.withDensity fun x ↦ ((f x).toNNReal : ℝ≥0∞) from rfl,
      TauCeti.boltzmannEntropy_withDensity hg_am]
    congr 1; funext x; simp [hf.nonneg x]
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * Real.log (f x)) volume :=
    Real.continuous_mul_log.comp_aestronglyMeasurable hf.integrable.aestronglyMeasurable
  refine (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot hmeas).mpr ?_
  rw [hpe]; exact ⟨by simpa using hbot, by simpa using htop⟩

/-- Bridge between Euclidean `shannonDiffEntropy f` on `ℝ` and `InformationTheory.diffEntropy`. -/
theorem shannonDiffEntropy_eq_toReal_diffEntropy_real {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    shannonDiffEntropy f =
      (diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal := by
  have hg_am : AEMeasurable (fun x ↦ (f x).toNNReal) volume :=
    hf.integrable.aestronglyMeasurable.aemeasurable.real_toNNReal
  rw [diffEntropy_def, relDiffEntropy_def,
    show (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun x ↦ ((f x).toNNReal : ℝ≥0∞) from rfl,
    TauCeti.boltzmannEntropy_withDensity hg_am,
    show (fun x : ℝ ↦ ((f x).toNNReal : ℝ) * Real.log (f x).toNNReal) =
      fun x ↦ f x * Real.log (f x) from funext fun x ↦ by simp [hf.nonneg x],
    TauCeti.potentialEnergy_of_integrable hlog, ← EReal.coe_neg, EReal.toReal_coe,
    shannonDiffEntropy_def]

/-- Bridge between `locationFisherInfo (volume.withDensity (ofReal ∘ f))` and `fisherInfoQuot f`
on `ℝ` for a differentiable probability density with integrable `(deriv f)² / f`. -/
theorem locationFisherInfo_withDensity_eq_fisherInfoQuot_real {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : IsProbabilityDensity f)
    (hJ : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    (locationFisherInfo (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal =
      fisherInfoQuot f := by
  rw [locationFisherInfo_withDensity_of_differentiable hf_diff hf.nonneg hf.integral_eq_one
      (integrable_deriv_of_fisherInfoQuot hf hJ) hJ,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hf.nonneg x)),
    fisherInfoQuot_def, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hfx : f x = 0 := le_antisymm (not_lt.mp hx) (hf.nonneg x); simp [hfx]]
  congr 1; funext x; rw [norm_fderiv_real_eq_abs_deriv, sq_abs]

/-- A differentiable 1D probability density with finite second moment satisfies
`MemLp id 2 (volume.withDensity (ENNReal.ofReal ∘ f))`. -/
theorem memLp_id_two_withDensity_real {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : HasFiniteSecondMoment f) :
    MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,
    integrable_withDensity_iff_integrable_smul' hf_diff.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hf.2.congr (ae_of_all _ fun x ↦ by
    simp [ENNReal.toReal_ofReal (hf.1.nonneg x), Real.norm_eq_abs, sq_abs, mul_comm])

/-- **Unconditional 1D Stam isoperimetric inequality** on `ℝ`: `2πe ≤ N(f) * I_quot(f)`. -/
theorem two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_real {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hJ : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    2 * π * Real.exp 1 ≤ shannonEntropyPower f * fisherInfoQuot f := by
  have hstam := (hasLocationScore_withDensity_of_differentiable hf_diff hf.1.nonneg
    hf.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hf.1 hJ)
    hJ).two_pi_exp_one_le_exp_mul_locationFisherInfo (memLp_id_two_withDensity_real hf_diff hf)
  rw [locationFisherInfo_withDensity_eq_fisherInfoQuot_real hf_diff hf.1 hJ,
    ← shannonDiffEntropy_eq_toReal_diffEntropy_real hf.1 hlog] at hstam
  simpa [shannonEntropyPower_of_finrank_pos (by simp : 0 < Module.finrank ℝ ℝ)] using hstam

/-- **Unconditional 1D Cramér–Rao inequality** on `ℝ` (variance and second-moment forms). -/
theorem one_le_variance_mul_fisherInfoQuot_real {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : HasFiniteSecondMoment f) (hJ : Integrable (fun x ↦ (deriv f x) ^ 2 / f x) volume) :
    1 ≤ ProbabilityTheory.variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) *
        fisherInfoQuot f ∧
      1 ≤ densitySecondMoment f * fisherInfoQuot f := by
  have hscore := hasLocationScore_withDensity_of_differentiable hf_diff hf.1.nonneg
    hf.1.integral_eq_one (integrable_deriv_of_fisherInfoQuot hf.1 hJ) hJ
  let _ := hscore.isProbabilityMeasure; have h2 := memLp_id_two_withDensity_real hf_diff hf
  have hcr := hscore.one_le_locationFisherInfo_mul_variance h2
  rw [locationFisherInfo_withDensity_eq_fisherInfoQuot_real hf_diff hf.1 hJ, mul_comm] at hcr
  have hvar_le : ProbabilityTheory.variance id
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≤ densitySecondMoment f := by
    rw [variance_eq_sub h2, densitySecondMoment_def,
      integral_withDensity_eq_integral_toReal_smul hf_diff.continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show ∫ x, (ENNReal.ofReal (f x)).toReal • (id ^ 2) x = ∫ x, ‖x‖ ^ 2 * f x from
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simp [ENNReal.toReal_ofReal (hf.1.nonneg x), Real.norm_eq_abs, sq_abs, mul_comm])]
    linarith [sq_nonneg (∫ x, id x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)))]
  exact ⟨hcr, hcr.trans (mul_le_mul_of_nonneg_right hvar_le (fisherInfoQuot_nonneg hf.1.nonneg))⟩

/-- Canonical linear isometry equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`,
sending `t ↦ t • e₀`. -/
noncomputable def realToEuclideanFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (LinearIsometryEquiv.toSpanUnitSingleton (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (by simp)).trans (LinearIsometryEquiv.ofTop (EuclideanSpace ℝ (Fin 1)) _ (by
      rw [Submodule.span_singleton_eq_top_iff]
      intro v; refine ⟨v 0, ?_⟩; ext i; rw [Fin.eq_zero i]; simp))

/-- Transport of differentiability, probability density, Fisher quotient integrability, Shannon
entropy power, and quotient Fisher information along `realToEuclideanFin1`. -/
theorem fin1_transport_density {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : IsProbabilityDensity f) (hJ : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume) :
    Differentiable ℝ (f ∘ realToEuclideanFin1) ∧ IsProbabilityDensity (f ∘ realToEuclideanFin1) ∧
      Integrable (fun t ↦ (deriv (f ∘ realToEuclideanFin1) t) ^ 2 /
        (f ∘ realToEuclideanFin1) t) volume ∧
      shannonEntropyPower (f ∘ realToEuclideanFin1) = shannonEntropyPower f ∧
      fisherInfoQuot (f ∘ realToEuclideanFin1) = fisherInfoQuot f := by
  set e := realToEuclideanFin1
  have hmp := e.measurePreserving; have hemb := e.toHomeomorph.measurableEmbedding
  have hnorm (t : ℝ) : |deriv (f ∘ e) t| = ‖fderiv ℝ f (e t)‖ := by
    rw [← norm_fderiv_real_eq_abs_deriv,
      fderiv_comp t (hf_diff (e t)) e.differentiable.differentiableAt, e.fderiv,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  have hg_prob : IsProbabilityDensity (f ∘ e) := ⟨fun t ↦ hf.nonneg (e t),
    (hmp.integrable_comp_emb hemb).mpr hf.integrable,
    (hmp.integral_comp hemb f).trans hf.integral_eq_one⟩
  refine ⟨hf_diff.comp e.differentiable, hg_prob,
    ((hmp.integrable_comp_emb hemb).mpr hJ).congr
      (ae_of_all _ fun t ↦ by simp only [Function.comp_apply, ← hnorm t, sq_abs]),
    by rw [shannonEntropyPower_of_finrank_pos (by simp), shannonEntropyPower_of_finrank_pos
         (by simp), shannonDiffEntropy_def, shannonDiffEntropy_def,
         ← hmp.integral_comp hemb (fun x ↦ f x * Real.log (f x))]; simp,
    by rw [fisherInfoQuot_def, fisherInfoQuot_def,
         setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
           have h0 : f (e t) = 0 := le_antisymm (not_lt.mp ht) (hg_prob.nonneg t); simp [h0],
         setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
           have h0 : f x = 0 := le_antisymm (not_lt.mp hx) (hf.nonneg x); simp [h0],
         ← hmp.integral_comp hemb (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x)]
       congr 1; funext t; simp only [Function.comp_apply, norm_fderiv_real_eq_abs_deriv, hnorm]⟩

/-- Transport of finite second moment along `realToEuclideanFin1`. -/
theorem hasFiniteSecondMoment_comp_realToEuclideanFin1 {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : HasFiniteSecondMoment f) :
    HasFiniteSecondMoment (f ∘ realToEuclideanFin1) ∧
      densitySecondMoment (f ∘ realToEuclideanFin1) = densitySecondMoment f := by
  set e := realToEuclideanFin1
  have hmp := e.measurePreserving; have hemb := e.toHomeomorph.measurableEmbedding
  refine ⟨⟨⟨fun t ↦ hf.1.nonneg (e t), (hmp.integrable_comp_emb hemb).mpr hf.1.integrable,
    (hmp.integral_comp hemb f).trans hf.1.integral_eq_one⟩,
    ((hmp.integrable_comp_emb hemb).mpr hf.2).congr
      (ae_of_all _ fun t ↦ by simp [Function.comp_apply, e.norm_map])⟩,
    by rw [densitySecondMoment_def, densitySecondMoment_def, ← hmp.integral_comp hemb]
       congr 1; funext t; simp [Function.comp_apply, e.norm_map]⟩

/-- Invariance of `shannonEntropyPower` under `realToEuclideanFin1`. -/
theorem shannonEntropyPower_comp_realToEuclideanFin1 (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    shannonEntropyPower (f ∘ realToEuclideanFin1) = shannonEntropyPower f := by
  rw [shannonEntropyPower_of_finrank_pos (by simp), shannonEntropyPower_of_finrank_pos (by simp),
    shannonDiffEntropy_def, shannonDiffEntropy_def,
    ← realToEuclideanFin1.measurePreserving.integral_comp
      realToEuclideanFin1.toHomeomorph.measurableEmbedding (fun x ↦ f x * Real.log (f x))]
  simp

/-- **Unconditional 1D Stam inequality on `EuclideanSpace ℝ (Fin 1)`**: `2πe ≤ N(f) * I_quot(f)`. -/
theorem two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_fin1
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : HasFiniteSecondMoment f) (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hJ : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume) :
    2 * π * Real.exp 1 ≤ shannonEntropyPower f * fisherInfoQuot f := by
  obtain ⟨hg_diff, _, hg_J, hg_pow, hg_fish⟩ := fin1_transport_density hf_diff hf.1 hJ
  obtain ⟨hg_m2, _⟩ := hasFiniteSecondMoment_comp_realToEuclideanFin1 hf
  rw [← hg_pow, ← hg_fish]
  exact two_pi_exp_one_le_shannonEntropyPower_mul_fisherInfoQuot_real hg_diff hg_m2
    ((realToEuclideanFin1.measurePreserving.integrable_comp_emb
      realToEuclideanFin1.toHomeomorph.measurableEmbedding).mpr hlog) hg_J

/-- **Unconditional 1D Cramér–Rao on `EuclideanSpace ℝ (Fin 1)`**: `1 ≤ E(f) * I_quot(f)`. -/
theorem one_le_densitySecondMoment_mul_fisherInfoQuot_fin1
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : HasFiniteSecondMoment f) (hJ : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / f x) volume) :
    1 ≤ densitySecondMoment f * fisherInfoQuot f := by
  obtain ⟨hg_diff, _, hg_J, _, hg_fish⟩ := fin1_transport_density hf_diff hf.1 hJ
  obtain ⟨hg_m2, hg_m2_eq⟩ := hasFiniteSecondMoment_comp_realToEuclideanFin1 hf
  rw [← hg_m2_eq, ← hg_fish]; exact (one_le_variance_mul_fisherInfoQuot_real hg_diff hg_m2 hg_J).2

private lemma memLp_id_two_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ2.comp_measurePreserving measurePreserving_fst).add
    (hν2.comp_measurePreserving measurePreserving_snd)

private lemma conv_gaussianReal_split (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : 0 < t) :
    (μ ∗ gaussianReal 0 (a * t).toNNReal) ∗ (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal) =
      (μ ∗ ν) ∗ gaussianReal 0 t.toNNReal := by
  set G₁ := gaussianReal 0 (a * t).toNNReal
  set G₂ := gaussianReal 0 ((1 - a) * t).toNNReal
  calc (μ ∗ G₁) ∗ (ν ∗ G₂)
      = μ ∗ (G₁ ∗ (ν ∗ G₂)) := Measure.conv_assoc μ G₁ (ν ∗ G₂)
    _ = μ ∗ ((G₁ ∗ ν) ∗ G₂) := by rw [← Measure.conv_assoc G₁ ν G₂]
    _ = μ ∗ ((ν ∗ G₁) ∗ G₂) := by rw [Measure.conv_comm G₁ ν]
    _ = μ ∗ (ν ∗ (G₁ ∗ G₂)) := by rw [Measure.conv_assoc ν G₁ G₂]
    _ = (μ ∗ ν) ∗ (G₁ ∗ G₂) := (Measure.conv_assoc μ ν (G₁ ∗ G₂)).symm
    _ = (μ ∗ ν) ∗ gaussianReal 0 t.toNNReal := by
        dsimp only [G₁, G₂]
        rw [gaussianReal_conv_gaussianReal, add_zero,
          ← Real.toNNReal_add (mul_pos ha0 ht).le (mul_pos (sub_pos.mpr ha1) ht).le,
          show a * t + (1 - a) * t = t by ring]

private lemma tendsto_klDiv_conv_gaussianReal_scaled {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (klDiv (P ∗ gaussianReal 0 (c * t).toNNReal)
        (gaussianReal (∫ x, x ∂P) (ProbabilityTheory.variance id P + c * t).toNNReal)).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun t : ℝ ↦ ProbabilityTheory.variance id P / (2 * c * t))
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hct : 0 < c * t := mul_pos hc ht
    have hkl := ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg id P) (by positivity)) (klDiv_conv_gaussianReal_add_le h2 hct)
    rwa [show 2 * (c * t) = 2 * c * t by ring] at hkl
  · rw [show (fun t : ℝ ↦ ProbabilityTheory.variance id P / (2 * c * t)) =
        fun t ↦ (ProbabilityTheory.variance id P / (2 * c)) * t⁻¹ from funext fun _ ↦ by ring]
    simpa using tendsto_inv_atTop_zero.const_mul (ProbabilityTheory.variance id P / (2 * c))

private lemma tendsto_log_div_add_const (V c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.log (V / t + c)) atTop (𝓝 (Real.log c)) := by
  have h1 : Tendsto (fun t : ℝ ↦ V / t + c) atTop (𝓝 c) := by
    rw [show (fun t : ℝ ↦ V / t + c) = fun t ↦ V * t⁻¹ + c from funext fun _ ↦ by ring]
    simpa using (tendsto_inv_atTop_zero.const_mul V).add_const c
  exact (Real.continuousAt_log hc.ne').tendsto.comp h1

/-- **Linearized 1D Shannon Entropy Power Inequality** (Stam 1959 / Lieb): for probability
measures `μ, ν` on `ℝ` with Stein location scores and finite second moments, and every
`a ∈ (0, 1)`,
`a * (diffEntropy μ).toReal + (1 - a) * (diffEntropy ν).toReal -
  2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a)) ≤ (diffEntropy (μ ∗ ν)).toReal`. -/
theorem HasLocationScore.linear_diffEntropy_le_conv
    {μ ν : Measure ℝ} {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a * (diffEntropy μ).toReal + (1 - a) * (diffEntropy ν).toReal -
        2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a)) ≤
      (diffEntropy (μ ∗ ν)).toReal := by
  let _ := hμ.isProbabilityMeasure; let _ := hν.isProbabilityMeasure
  have hb0 : 0 < 1 - a := sub_pos.mpr ha1
  have hμν : HasLocationScore (μ ∗ ν) (convLocationScore hμ ν) := hμ.conv ν
  have hμν2 : MemLp id 2 (μ ∗ ν) := memLp_id_two_conv hμ2 hν2
  let φ : ℝ → ℝ := fun t ↦
    (diffEntropy ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)).toReal -
      a * (diffEntropy (μ ∗ gaussianReal 0 (a * t).toNNReal)).toReal -
      (1 - a) * (diffEntropy (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt φ
      (2⁻¹ * ((locationFisherInfo ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)).toReal -
        a ^ 2 * (locationFisherInfo (μ ∗ gaussianReal 0 (a * t).toNNReal)).toReal -
        (1 - a) ^ 2 * (locationFisherInfo (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal))
      t := by
    have hdR := hasDerivAt_toReal_diffEntropy_conv_gaussianReal hμν2 ht
    have hdP := ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal hμ2 (mul_pos ha0 ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).const_mul a
    have hdQ := ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal hν2 (mul_pos hb0 ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (1 - a))).const_mul (1 - a)
    exact ((hdR.sub hdP).sub hdQ).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t (ht : 0 < t) ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 < t := by rwa [interior_Ioi] at ht
    rw [(hderiv t ht0).deriv]
    have hat : (a * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos ha0 ht0)).ne'
    have hbt : ((1 - a) * t).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hb0 ht0)).ne'
    have hP := hasLocationScore_gaussianSmoothedScore μ hat
    have hQ := hasLocationScore_gaussianSmoothedScore ν hbt
    have hid := hP.toReal_locationFisherInfo_conv_add_integral_sq hQ
      (hP.conv (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)) a
    have hsq : 0 ≤ ∫ p, (a * gaussianSmoothedScore μ hat p.1 +
        (1 - a) * gaussianSmoothedScore ν hbt p.2 -
        convLocationScore hP (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal) (p.1 + p.2)) ^ 2
        ∂((μ ∗ gaussianReal 0 (a * t).toNNReal).prod
          (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle : (locationFisherInfo ((μ ∗ gaussianReal 0 (a * t).toNNReal) ∗
        (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal))).toReal ≤
        a ^ 2 * (locationFisherInfo (μ ∗ gaussianReal 0 (a * t).toNNReal)).toReal +
        (1 - a) ^ 2 * (locationFisherInfo (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal := by
      linarith
    rw [conv_gaussianReal_split μ ν ha0 ha1 ht0] at hle
    linarith
  have hlim_top : Tendsto φ atTop (𝓝 (-(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))))) := by
    set Vμν := ProbabilityTheory.variance id (μ ∗ ν)
    set Vμ := ProbabilityTheory.variance id μ
    set Vν := ProbabilityTheory.variance id ν
    have hVμν_nn : 0 ≤ Vμν := variance_nonneg id (μ ∗ ν)
    have hVμ_nn : 0 ≤ Vμ := variance_nonneg id μ
    have hVν_nn : 0 ≤ Vν := variance_nonneg id ν
    have hlog_lim : Tendsto (fun t : ℝ ↦ 2⁻¹ * (Real.log (Vμν / t + 1) -
        a * Real.log (Vμ / t + a) - (1 - a) * Real.log (Vν / t + (1 - a)))) atTop
        (𝓝 (-(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))))) := by
      have h := (((tendsto_log_div_add_const Vμν 1 one_pos).sub
        ((tendsto_log_div_add_const Vμ a ha0).const_mul a)).sub
        ((tendsto_log_div_add_const Vν (1 - a) hb0).const_mul (1 - a))).const_mul (2⁻¹ : ℝ)
      rwa [Real.log_one, show 2⁻¹ * (0 - a * Real.log a - (1 - a) * Real.log (1 - a)) =
        -(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))) by ring] at h
    have hklR : Tendsto (fun t : ℝ ↦ (klDiv ((μ ∗ ν) ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂(μ ∗ ν)) (Vμν + t).toNNReal)).toReal) atTop (𝓝 0) := by
      simpa [one_mul] using tendsto_klDiv_conv_gaussianReal_scaled hμν2 one_pos
    have hklP := (tendsto_klDiv_conv_gaussianReal_scaled hμ2 ha0).const_mul a
    have hklQ := (tendsto_klDiv_conv_gaussianReal_scaled hν2 hb0).const_mul (1 - a)
    have htot := ((hlog_lim.sub hklR).add hklP).add hklQ
    simp only [mul_zero, sub_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hc_pos : 0 < 2 * π * Real.exp 1 * t := by positivity
    have hR := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμν2 ht
    have hP := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμ2 (mul_pos ha0 ht)
    have hQ := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hν2 (mul_pos hb0 ht)
    have hL1 : Real.log (2 * π * Real.exp 1 * (Vμν + t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (Vμν / t + 1) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']
    have hL2 : Real.log (2 * π * Real.exp 1 * (Vμ + a * t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (Vμ / t + a) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']
    have hL3 : Real.log (2 * π * Real.exp 1 * (Vν + (1 - a) * t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (Vν / t + (1 - a)) := by
      rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']
    dsimp only [φ]; rw [hR, hP, hQ, hL1, hL2, hL3]; ring
  have hlow (ε : ℝ) (hε : 0 < ε) :
      -(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))) ≤ φ ε :=
    le_of_tendsto hlim_top ((eventually_ge_atTop ε).mono fun T hT ↦
      hanti hε (hε.trans_le hT) hT)
  have hscale (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos hc ht)
  have hlim_zero : Tendsto φ (𝓝[>] 0)
      (𝓝 ((diffEntropy (μ ∗ ν)).toReal - a * (diffEntropy μ).toReal -
        (1 - a) * (diffEntropy ν).toReal)) :=
    ((hμν.tendsto_toReal_diffEntropy_conv_gaussianReal hμν2).sub
      (((hμ.tendsto_toReal_diffEntropy_conv_gaussianReal hμ2).comp (hscale a ha0)).const_mul a)).sub
      (((hν.tendsto_toReal_diffEntropy_conv_gaussianReal hν2).comp
        (hscale (1 - a) hb0)).const_mul (1 - a))
  have hfin := ge_of_tendsto hlim_zero (eventually_nhdsWithin_of_forall hlow)
  linarith

/-- **Unconditional 1D Shannon Entropy Power Inequality** (measure-level, Stam 1959): for
probability measures `μ, ν` on `ℝ` with Stein location scores and finite second moments,
`Real.exp (2 * (diffEntropy μ).toReal) + Real.exp (2 * (diffEntropy ν).toReal) ≤
  Real.exp (2 * (diffEntropy (μ ∗ ν)).toReal)`. -/
theorem HasLocationScore.exp_two_mul_diffEntropy_add_le_conv
    {μ ν : Measure ℝ} {ρ_μ : Lp ℝ 2 μ} {ρ_ν : Lp ℝ 2 ν}
    (hμ : HasLocationScore μ ρ_μ) (hν : HasLocationScore ν ρ_ν)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    Real.exp (2 * (diffEntropy μ).toReal) + Real.exp (2 * (diffEntropy ν).toReal) ≤
      Real.exp (2 * (diffEntropy (μ ∗ ν)).toReal) := by
  set Nμ : ℝ := Real.exp (2 * (diffEntropy μ).toReal)
  set Nν : ℝ := Real.exp (2 * (diffEntropy ν).toReal)
  have hNμ : 0 < Nμ := Real.exp_pos _
  have hNν : 0 < Nν := Real.exp_pos _
  have hsum : 0 < Nμ + Nν := add_pos hNμ hNν
  set a : ℝ := Nμ / (Nμ + Nν)
  have ha0 : 0 < a := div_pos hNμ hsum
  have ha1 : a < 1 := (div_lt_one hsum).mpr (by linarith)
  have h1a : 1 - a = Nν / (Nμ + Nν) := by dsimp only [a]; field_simp [hsum.ne']; ring
  have hlin := hμ.linear_diffEntropy_le_conv hν hμ2 hν2 ha0 ha1
  have hloga : Real.log a = 2 * (diffEntropy μ).toReal - Real.log (Nμ + Nν) := by
    dsimp only [a]; rw [Real.log_div hNμ.ne' hsum.ne', Real.log_exp]
  have hlog1a : Real.log (1 - a) = 2 * (diffEntropy ν).toReal - Real.log (Nμ + Nν) := by
    rw [h1a, Real.log_div hNν.ne' hsum.ne', Real.log_exp]
  rw [hloga, hlog1a] at hlin
  have hlog_le : Real.log (Nμ + Nν) ≤ 2 * (diffEntropy (μ ∗ ν)).toReal := by linarith
  exact (Real.exp_log hsum).symm.trans_le (Real.exp_le_exp.mpr hlog_le)
end OneDimBridge
end InformationTheory
