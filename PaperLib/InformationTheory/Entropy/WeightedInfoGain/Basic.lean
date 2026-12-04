module

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Weighted Differential Entropy, Information Gain, and Gaussian Kernel Asymptotics

General weighted differential information gain `h_μ(P) - Σ_{μ, w}(P)`, kernel-normalized weights,
exact closed-form univariate Gaussian weighted information gain via product-of-Gaussians
conjugacy, global target optimality, variance-scale monotonicity, and complete asymptotic regime
classification (`κ < 1/2`, `κ = 1/2`, `1/2 < κ < 1`, `κ = 1`, `1 < κ`, and `κ = 0`).

## Main definitions

- `PaperLib.InformationTheory.weightedInfoGain`: weighted differential information gain
  `h_μ(P) - Σ_{μ, w}(P)` of a density `P` under weight `w` relative to reference measure `μ`.
- `PaperLib.InformationTheory.normalizedWeight`: kernel-normalized weight
  `x ↦ (∫ y, k y * P y ∂μ)⁻¹ * k x`.
- `PaperLib.InformationTheory.gaussianKernel`: unnormalized Gaussian similarity kernel centered at
  `γ` with bandwidth variance `vφ`.
- `PaperLib.InformationTheory.gaussianWeight`: normalized Gaussian kernel weight relative to prior
  Gaussian density `gaussianPDFReal m v`.
- `PaperLib.InformationTheory.symmGaussianInfoGain`: sample-size parameterized symmetric Gaussian
  information gain for posterior `N(xbar, σ^2 / n)` and kernel variance `σ^p / n^κ`.

## Main results

- General identities: `PaperLib.InformationTheory.weightedInfoGain_eq_integral`,
  `PaperLib.InformationTheory.weightedInfoGain_eq_integral_sub`,
  `PaperLib.InformationTheory.integral_normalizedWeight_mul`.
- Univariate Gaussian identities:
  `PaperLib.InformationTheory.densityDiffEntropy_gaussianPDFReal`,
  `PaperLib.InformationTheory.integral_gaussianKernel_mul_gaussianPDFReal`,
  `PaperLib.InformationTheory.gaussianWeight_mul_gaussianPDFReal`,
  `PaperLib.InformationTheory.weightedInfoGain_gaussianPDFReal_eq`.
- Symmetric Gaussian structural properties:
  `PaperLib.InformationTheory.symmGaussianInfoGain_eq`,
  `PaperLib.InformationTheory.symmGaussianInfoGain_le_target`,
  `PaperLib.InformationTheory.symmGaussianInfoGain_eq_target_iff`,
  `PaperLib.InformationTheory.monotoneOn_symmGaussianInfoGain_sigma`,
  `PaperLib.InformationTheory.antitoneOn_symmGaussianInfoGain_n`.
- Asymptotic regimes: `PaperLib.InformationTheory.isEquivalent_symmGaussianInfoGain_sublinear`,
  `PaperLib.InformationTheory.isEquivalent_symmGaussianInfoGain_linear`,
  `PaperLib.InformationTheory.isEquivalent_symmGaussianInfoGain_superlinear`,
  `PaperLib.InformationTheory.tendsto_symmGaussianInfoGain_atBot`,
  `PaperLib.InformationTheory.tendsto_symmGaussianInfoGain_half`,
  `PaperLib.InformationTheory.tendsto_symmGaussianInfoGain_lt_half`,
  `PaperLib.InformationTheory.tendsto_symmGaussianInfoGain_zero_kappa`.

## References

- S. Guiașu, *Weighted entropy*, Reports on Mathematical Physics 2 (1971), 165–179.
  `doi:10.1016/0034-4877(71)90002-4`
- S. Guiașu, *Grouping data by using the weighted entropy*, Journal of Statistical Planning and
  Inference (1986). `doi:10.1016/0378-3758(86)90085-6`
- Y. Suhov, I. Stuhl, S. Yasaei Sekeh, and M. Kelbert, *Basic inequalities for weighted entropies*,
  Aequationes Mathematicae 90 (2016), 817–848. `doi:10.1007/s00010-015-0396-5`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience, 2006.
  `doi:10.1002/047174882x`
- I. Vajda, *Theory of Statistical Inference and Information*, Kluwer Academic Publishers, 1989.
-/

public section

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### 1. General weighted differential information gain and normalized weights -/

section GeneralWeightedInfoGain
variable {α : Type*} [MeasurableSpace α]

/-- Weighted differential information gain `h_μ(P) - Σ_{μ, w}(P)` of density `P` under weight
`w` relative to reference measure `μ`. -/
noncomputable def weightedInfoGain (μ : Measure α) (w P : α → ℝ) : ℝ :=
  densityDiffEntropy μ P - weightedDiffEntropy μ w P

/-- Definitional unfolding of `weightedInfoGain`. -/
theorem weightedInfoGain_def (μ : Measure α) (w P : α → ℝ) :
    weightedInfoGain μ w P = densityDiffEntropy μ P - weightedDiffEntropy μ w P := by rfl

/-- Unit weight yields zero weighted information gain. -/
@[simp, grind =] theorem weightedInfoGain_one_left (μ : Measure α) (P : α → ℝ) :
    weightedInfoGain μ 1 P = 0 := by
  simp [weightedInfoGain_def]

/-- Zero density yields zero weighted information gain. -/
@[simp, grind =] theorem weightedInfoGain_zero_right (μ : Measure α) (w : α → ℝ) :
    weightedInfoGain μ w 0 = 0 := by
  simp [weightedInfoGain_def]

/-- Zero reference measure yields zero weighted information gain. -/
@[simp, grind =] theorem weightedInfoGain_zero_measure (w P : α → ℝ) :
    weightedInfoGain (0 : Measure α) w P = 0 := by
  simp [weightedInfoGain_def, weightedDiffEntropy_def]

/-- `weightedInfoGain` respects `μ`-a.e. equality in both `w` and `P`. -/
theorem weightedInfoGain_congr_ae {μ : Measure α} {w₁ w₂ P₁ P₂ : α → ℝ}
    (hw : w₁ =ᵐ[μ] w₂) (hP : P₁ =ᵐ[μ] P₂) :
    weightedInfoGain μ w₁ P₁ = weightedInfoGain μ w₂ P₂ := by
  rw [weightedInfoGain_def, weightedInfoGain_def, densityDiffEntropy_congr_ae hP,
    weightedDiffEntropy_congr_ae hw hP]

/-- Integral representation of `weightedInfoGain` for `μ`-a.e. nonnegative measurable weights
under integrability of `P log P` and `w P log P`. -/
theorem weightedInfoGain_eq_integral {μ : Measure α} {w P : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hP_log : Integrable (fun x ↦ P x * Real.log (P x)) μ)
    (hwP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ) :
    weightedInfoGain μ w P = -∫ x, (1 - w x) * (P x * Real.log (P x)) ∂μ := by
  rw [weightedInfoGain_def, densityDiffEntropy_def,
    weightedDiffEntropy_eq_neg_integral hw_meas hw_nonneg,
    show (-∫ x, P x * Real.log (P x) ∂μ) - (-∫ x, w x * (P x * Real.log (P x)) ∂μ) =
      -(∫ x, P x * Real.log (P x) ∂μ - ∫ x, w x * (P x * Real.log (P x)) ∂μ) by ring,
    ← integral_sub hP_log hwP_log]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Difference-form integral representation of `weightedInfoGain`. -/
theorem weightedInfoGain_eq_integral_sub {μ : Measure α} {w P : α → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hP_log : Integrable (fun x ↦ P x * Real.log (P x)) μ)
    (hwP_log : Integrable (fun x ↦ w x * (P x * Real.log (P x))) μ) :
    weightedInfoGain μ w P = ∫ x, (w x - 1) * (P x * Real.log (P x)) ∂μ := by
  rw [weightedInfoGain_eq_integral hw_meas hw_nonneg hP_log hwP_log, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Kernel-normalized weight `x ↦ (∫ y, k y * P y ∂μ)⁻¹ * k x` for kernel `k` and density `P`. -/
noncomputable def normalizedWeight (μ : Measure α) (k P : α → ℝ) : α → ℝ :=
  fun x ↦ (∫ y, k y * P y ∂μ)⁻¹ * k x

/-- Definitional unfolding of `normalizedWeight`. -/
theorem normalizedWeight_def (μ : Measure α) (k P : α → ℝ) :
    normalizedWeight μ k P = fun x ↦ (∫ y, k y * P y ∂μ)⁻¹ * k x := by rfl

/-- Pointwise evaluation of `normalizedWeight`. -/
@[grind =] theorem normalizedWeight_apply (μ : Measure α) (k P : α → ℝ) (x : α) :
    normalizedWeight μ k P x = (∫ y, k y * P y ∂μ)⁻¹ * k x := by rfl

/-- `normalizedWeight` respects `μ`-a.e. equality in both `k` and `P`. -/
theorem normalizedWeight_congr_ae {μ : Measure α} {k₁ k₂ P₁ P₂ : α → ℝ}
    (hk : k₁ =ᵐ[μ] k₂) (hP : P₁ =ᵐ[μ] P₂) :
    normalizedWeight μ k₁ P₁ =ᵐ[μ] normalizedWeight μ k₂ P₂ := by
  have hint : ∫ y, k₁ y * P₁ y ∂μ = ∫ y, k₂ y * P₂ y ∂μ :=
    integral_congr_ae (hk.mp (hP.mono fun _ hPx hkx ↦ by simp only [hkx, hPx]))
  filter_upwards [hk] with x hkx
  simp only [normalizedWeight_apply, hint, hkx]

/-- `normalizedWeight μ k P` integrates to `1` against `P` whenever `∫ y, k y * P y ∂μ ≠ 0`. -/
theorem integral_normalizedWeight_mul {μ : Measure α} {k P : α → ℝ}
    (hZ : ∫ y, k y * P y ∂μ ≠ 0) :
    ∫ x, normalizedWeight μ k P x * P x ∂μ = 1 := by
  simp_rw [normalizedWeight_apply, mul_assoc]
  rw [integral_const_mul, inv_mul_cancel₀ hZ]

/-- Pointwise nonnegativity of `normalizedWeight μ k P` when `k` is nonnegative and `P` is
`μ`-a.e. nonnegative. -/
theorem normalizedWeight_nonneg {μ : Measure α} {k P : α → ℝ}
    (hk : ∀ x, 0 ≤ k x) (hP : 0 ≤ᵐ[μ] P) (x : α) :
    0 ≤ normalizedWeight μ k P x := by
  rw [normalizedWeight_apply]
  have hZ : 0 ≤ ∫ y, k y * P y ∂μ :=
    integral_nonneg_of_ae (hP.mono fun y hy ↦ mul_nonneg (hk y) hy)
  exact mul_nonneg (inv_nonneg.mpr hZ) (hk x)

end GeneralWeightedInfoGain

/-! ### 2. Univariate Gaussian differential entropy, kernel weights, and product identity -/

section UnivariateGaussian

private lemma integral_gaussianPDFReal_mul_log_gaussianPDFReal
    (m₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ gaussianPDFReal m₁ v₁ x * Real.log (gaussianPDFReal m v x)) volume ∧
      ∫ x, gaussianPDFReal m₁ v₁ x * Real.log (gaussianPDFReal m v x) =
        -2⁻¹ * Real.log (2 * π * v) - ((v₁ : ℝ) + (m₁ - m) ^ 2) / (2 * v) := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlog : ∀ x : ℝ,
      Real.log (gaussianPDFReal m v x) =
        -2⁻¹ * Real.log (2 * π * v) - (2 * (v : ℝ))⁻¹ * (x - m) ^ 2 := by
    intro x
    rw [gaussianPDFReal, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hfn : (fun x ↦ gaussianPDFReal m₁ v₁ x * Real.log (gaussianPDFReal m v x)) =
      fun x ↦ (-2⁻¹ * Real.log (2 * π * v)) * gaussianPDFReal m₁ v₁ x -
        (2 * (v : ℝ))⁻¹ * (gaussianPDFReal m₁ v₁ x * (x - m) ^ 2) := by
    ext x
    rw [hlog x]
    ring
  have hint1 : Integrable (gaussianPDFReal m₁ v₁) volume := integrable_gaussianPDFReal m₁ v₁
  have hint2 : Integrable (fun x ↦ gaussianPDFReal m₁ v₁ x * (x - m) ^ 2) volume := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv₁).mp
        (integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) m)
  refine ⟨?_, ?_⟩
  · rw [hfn]
    exact (hint1.const_mul _).sub (hint2.const_mul _)
  · rw [hfn, integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one m₁ hv₁]
    have hsq : ∫ x, gaussianPDFReal m₁ v₁ x * (x - m) ^ 2 = (v₁ : ℝ) + (m₁ - m) ^ 2 := by
      have hsmul : ∫ x, gaussianPDFReal m₁ v₁ x * (x - m) ^ 2 =
          ∫ x, (x - m) ^ 2 ∂gaussianReal m₁ v₁ := by
        simpa only [smul_eq_mul] using
          (integral_gaussianReal_eq_integral_smul (μ := m₁) (v := v₁)
            (f := fun x ↦ (x - m) ^ 2) hv₁).symm
      rw [hsmul, integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m,
        variance_id_gaussianReal, integral_id_gaussianReal]
    rw [hsq]
    ring

/-- Closed-form Lebesgue differential entropy of the univariate Gaussian density
`gaussianPDFReal m v` for nonzero variance `v ≠ 0`: `2⁻¹ * log (2 * π * exp 1 * v)`. -/
theorem densityDiffEntropy_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    densityDiffEntropy volume (gaussianPDFReal m v) =
      2⁻¹ * Real.log (2 * π * Real.exp 1 * v) := by
  have hlog := (integral_gaussianPDFReal_mul_log_gaussianPDFReal m hv m hv).1
  have hwd : weightedMeasure volume (gaussianPDFReal m v) = gaussianReal m v := by
    rw [gaussianReal_of_var_ne_zero m hv, weightedMeasure_def]
    rfl
  have hbridge := relDiffEntropy_withDensity_eq_densityDiffEntropy
    (measurable_gaussianPDFReal m v).aemeasurable
    (ae_of_all _ (gaussianPDFReal_nonneg m v)) hlog
  rw [hwd, ← diffEntropy_def, diffEntropy_gaussianReal m hv, EReal.coe_eq_coe_iff] at hbridge
  exact hbridge.symm

/-- Unnormalized Gaussian similarity kernel centered at `γ` with bandwidth variance `vφ`. -/
noncomputable def gaussianKernel (γ : ℝ) (vφ : ℝ≥0) (μ : ℝ) : ℝ :=
  Real.exp (-(μ - γ) ^ 2 / (2 * (vφ : ℝ)))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (γ : ℝ) (vφ : ℝ≥0) :
    gaussianKernel γ vφ = fun μ ↦ Real.exp (-(μ - γ) ^ 2 / (2 * (vφ : ℝ))) := by rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[grind =] theorem gaussianKernel_apply (γ : ℝ) (vφ : ℝ≥0) (μ : ℝ) :
    gaussianKernel γ vφ μ = Real.exp (-(μ - γ) ^ 2 / (2 * (vφ : ℝ))) := by rfl

/-- `gaussianKernel` is strictly positive everywhere. -/
theorem gaussianKernel_pos (γ : ℝ) (vφ : ℝ≥0) (μ : ℝ) : 0 < gaussianKernel γ vφ μ :=
  Real.exp_pos _

/-- `gaussianKernel γ vφ` is measurable. -/
@[fun_prop] theorem measurable_gaussianKernel (γ : ℝ) (vφ : ℝ≥0) :
    Measurable (gaussianKernel γ vφ) := by
  rw [gaussianKernel_def]
  fun_prop

/-- Normalized Gaussian kernel weight relative to prior Gaussian density `gaussianPDFReal m v`. -/
noncomputable def gaussianWeight (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vφ : ℝ≥0) : ℝ → ℝ :=
  normalizedWeight volume (gaussianKernel γ vφ) (gaussianPDFReal m v)

/-- Definitional unfolding of `gaussianWeight`. -/
theorem gaussianWeight_def (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vφ : ℝ≥0) :
    gaussianWeight m v γ vφ =
      normalizedWeight volume (gaussianKernel γ vφ) (gaussianPDFReal m v) := by rfl

/-- Pointwise evaluation of `gaussianWeight`. -/
@[grind =] theorem gaussianWeight_apply (m : ℝ) (v : ℝ≥0) (γ : ℝ) (vφ : ℝ≥0) (μ : ℝ) :
    gaussianWeight m v γ vφ μ =
      (∫ y, gaussianKernel γ vφ y * gaussianPDFReal m v y)⁻¹ * gaussianKernel γ vφ μ := by rfl

private lemma gaussianKernel_mul_gaussianPDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (γ : ℝ) {vφ : ℝ≥0} (hvφ : vφ ≠ 0) (μ : ℝ) :
    gaussianKernel γ vφ μ * gaussianPDFReal m v μ =
      (Real.sqrt ((vφ : ℝ) / (v + vφ)) * Real.exp (-(γ - m) ^ 2 / (2 * ((v : ℝ) + vφ)))) *
        gaussianPDFReal ((m * vφ + γ * v) / (vφ + v))
          ⟨((v : ℝ) * vφ) / (v + vφ), by positivity⟩ μ := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hvφ' : (0 : ℝ) < vφ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvφ)
  let vTilde : ℝ≥0 := ⟨((v : ℝ) * vφ) / (v + vφ), by positivity⟩
  have hvTilde_coe : (vTilde : ℝ) = ((v : ℝ) * vφ) / (v + vφ) := rfl
  change gaussianKernel γ vφ μ * gaussianPDFReal m v μ =
    (Real.sqrt ((vφ : ℝ) / (v + vφ)) * Real.exp (-(γ - m) ^ 2 / (2 * ((v : ℝ) + vφ)))) *
      gaussianPDFReal ((m * vφ + γ * v) / (vφ + v)) vTilde μ
  rw [gaussianKernel_apply, gaussianPDFReal, gaussianPDFReal, hvTilde_coe]
  have hpref : (Real.sqrt (2 * π * (v : ℝ)))⁻¹ =
      Real.sqrt ((vφ : ℝ) / (v + vφ)) *
        (Real.sqrt (2 * π * (((v : ℝ) * vφ) / (v + vφ))))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [inv_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
  have hexp : Real.exp (-(μ - γ) ^ 2 / (2 * (vφ : ℝ))) *
      Real.exp (-(μ - m) ^ 2 / (2 * (v : ℝ))) =
      Real.exp (-(γ - m) ^ 2 / (2 * ((v : ℝ) + vφ))) *
        Real.exp (-(μ - (m * vφ + γ * v) / (vφ + v)) ^ 2 /
          (2 * (((v : ℝ) * vφ) / (v + vφ)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc Real.exp (-(μ - γ) ^ 2 / (2 * (vφ : ℝ))) *
        ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(μ - m) ^ 2 / (2 * (v : ℝ))))
      = (Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
          (Real.exp (-(μ - γ) ^ 2 / (2 * (vφ : ℝ))) *
            Real.exp (-(μ - m) ^ 2 / (2 * (v : ℝ)))) := by ring
    _ = (Real.sqrt ((vφ : ℝ) / (v + vφ)) *
          (Real.sqrt (2 * π * (((v : ℝ) * vφ) / (v + vφ))))⁻¹) *
          (Real.exp (-(γ - m) ^ 2 / (2 * ((v : ℝ) + vφ))) *
            Real.exp (-(μ - (m * vφ + γ * v) / (vφ + v)) ^ 2 /
              (2 * (((v : ℝ) * vφ) / (v + vφ))))) := by rw [hpref, hexp]
    _ = _ := by ring

/-- Exact normalizing integral of the Gaussian kernel against a univariate Gaussian density. -/
theorem integral_gaussianKernel_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (γ : ℝ) {vφ : ℝ≥0} (hvφ : vφ ≠ 0) :
    ∫ y, gaussianKernel γ vφ y * gaussianPDFReal m v y =
      Real.sqrt ((vφ : ℝ) / (v + vφ)) * Real.exp (-(γ - m) ^ 2 / (2 * ((v : ℝ) + vφ))) := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hvφ' : (0 : ℝ) < vφ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvφ)
  let vTilde : ℝ≥0 := ⟨((v : ℝ) * vφ) / (v + vφ), by positivity⟩
  have hvTilde_pos : (0 : ℝ) < ((v : ℝ) * vφ) / (v + vφ) := by positivity
  have hvTilde : vTilde ≠ 0 := NNReal.coe_ne_zero.mp hvTilde_pos.ne'
  simp_rw [gaussianKernel_mul_gaussianPDFReal_eq m hv γ hvφ]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hvTilde, mul_one]

/-- Product-of-Gaussians conjugacy identity: multiplying `gaussianPDFReal m v` by
`gaussianWeight m v γ vφ` yields the posterior Gaussian density with precision-weighted mean
`(m * vφ + γ * v) / (vφ + v)` and harmonic-sum variance `(v * vφ) / (v + vφ)`. -/
theorem gaussianWeight_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (γ : ℝ) {vφ : ℝ≥0} (hvφ : vφ ≠ 0) (μ : ℝ) :
    gaussianWeight m v γ vφ μ * gaussianPDFReal m v μ =
      gaussianPDFReal ((m * vφ + γ * v) / (vφ + v))
        ⟨(v * vφ) / (v + vφ), by positivity⟩ μ := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hvφ' : (0 : ℝ) < vφ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvφ)
  rw [gaussianWeight_apply, mul_assoc, gaussianKernel_mul_gaussianPDFReal_eq m hv γ hvφ,
    integral_gaussianKernel_mul_gaussianPDFReal m hv γ hvφ, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- Exact closed-form weighted information gain for a univariate Gaussian density under a
normalized Gaussian kernel weight. -/
theorem weightedInfoGain_gaussianPDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (γ : ℝ) {vφ : ℝ≥0} (hvφ : vφ ≠ 0) :
    weightedInfoGain volume (gaussianWeight m v γ vφ) (gaussianPDFReal m v) =
      2⁻¹ * ((v : ℝ) / (v + vφ)) - 2⁻¹ * ((γ - m) ^ 2 / v) * ((v : ℝ) / (v + vφ)) ^ 2 := by
  have _hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have _hvφ' : (0 : ℝ) < vφ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvφ)
  let mTilde : ℝ := (m * vφ + γ * v) / (vφ + v)
  let vTilde : ℝ≥0 := ⟨(v * vφ) / (v + vφ), by positivity⟩
  have hvTilde_pos : (0 : ℝ) < (v * vφ) / (v + vφ) := by positivity
  have hvTilde : vTilde ≠ 0 := NNReal.coe_ne_zero.mp hvTilde_pos.ne'
  have hvTilde_coe : (vTilde : ℝ) = (v * vφ) / (v + vφ) := rfl
  have hw_meas : AEMeasurable (gaussianWeight m v γ vφ) volume := by
    unfold gaussianWeight normalizedWeight
    fun_prop
  have hZ_pos : 0 < ∫ y, gaussianKernel γ vφ y * gaussianPDFReal m v y := by
    rw [integral_gaussianKernel_mul_gaussianPDFReal m hv γ hvφ]
    positivity
  have hw_nonneg : 0 ≤ᵐ[volume] gaussianWeight m v γ vφ := ae_of_all _ fun x ↦ by
    rw [gaussianWeight_apply]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (gaussianKernel_pos γ vφ x).le
  have hw_eq : (fun x ↦ gaussianWeight m v γ vφ x *
      (gaussianPDFReal m v x * Real.log (gaussianPDFReal m v x))) =
      fun x ↦ gaussianPDFReal mTilde vTilde x * Real.log (gaussianPDFReal m v x) :=
    funext fun x ↦ by rw [← mul_assoc, gaussianWeight_mul_gaussianPDFReal m hv γ hvφ x]
  rw [weightedInfoGain_def, densityDiffEntropy_gaussianPDFReal m hv,
    weightedDiffEntropy_eq_neg_integral hw_meas hw_nonneg, hw_eq,
    (integral_gaussianPDFReal_mul_log_gaussianPDFReal mTilde hvTilde m hv).2,
    show 2 * π * Real.exp 1 * (v : ℝ) = (2 * π * v) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, hvTilde_coe]
  dsimp only [mTilde]
  field_simp
  ring

end UnivariateGaussian

/-! ### 3. Parameterized symmetric Gaussian information gain and structural properties -/

section SymmetricGaussian

/-- Sample-size parameterized symmetric Gaussian information gain with sample mean `xbar`,
standard deviation `σ`, target `γ`, sample size `n`, variance exponent `p`, and kernel
exponent `κ`, corresponding to `v = σ ^ 2 / n` and `vφ = σ ^ p / n ^ κ` for `0 < σ` and
`0 < n`. -/
noncomputable def symmGaussianInfoGain (xbar σ γ : ℝ) (n : ℕ) (p κ : ℝ) : ℝ :=
  weightedInfoGain volume
    (gaussianWeight xbar (σ ^ 2 / n).toNNReal γ (σ ^ p / (n : ℝ) ^ κ).toNNReal)
    (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal)

/-- Definitional unfolding of `symmGaussianInfoGain`. -/
theorem symmGaussianInfoGain_def (xbar σ γ : ℝ) (n : ℕ) (p κ : ℝ) :
    symmGaussianInfoGain xbar σ γ n p κ =
      weightedInfoGain volume
        (gaussianWeight xbar (σ ^ 2 / n).toNNReal γ (σ ^ p / (n : ℝ) ^ κ).toNNReal)
        (gaussianPDFReal xbar (σ ^ 2 / n).toNNReal) := by rfl

/-- Exact algebraic closed form of `symmGaussianInfoGain` for `0 < σ` and `0 < n`. -/
theorem symmGaussianInfoGain_eq (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    {n : ℕ} (hn : 0 < n) (p κ : ℝ) :
    symmGaussianInfoGain xbar σ γ n p κ =
      2⁻¹ * (σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)) -
        2⁻¹ * ((γ - xbar) / σ * Real.sqrt n) ^ 2 *
          (σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < σ ^ 2 / (n : ℝ) := by positivity
  have hvφ_pos : 0 < σ ^ p / (n : ℝ) ^ κ := by positivity
  have hv_ne : (σ ^ 2 / (n : ℝ)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hvφ_ne : (σ ^ p / (n : ℝ) ^ κ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvφ_pos).ne'
  rw [symmGaussianInfoGain_def, weightedInfoGain_gaussianPDFReal_eq xbar hv_ne γ hvφ_ne,
    Real.coe_toNNReal _ hv_pos.le, Real.coe_toNNReal _ hvφ_pos.le]
  have hratio : (σ ^ 2 / (n : ℝ)) / (σ ^ 2 / (n : ℝ) + σ ^ p / (n : ℝ) ^ κ) =
      σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n) := by
    rw [Real.rpow_sub hσ, Real.rpow_two]
    field_simp
  have hmean : ((γ - xbar) / σ * Real.sqrt n) ^ 2 = (γ - xbar) ^ 2 / (σ ^ 2 / (n : ℝ)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hn'.le]
    field_simp
  rw [hratio, hmean]

/-- Global target optimality: `symmGaussianInfoGain` is maximized when the sample mean `xbar`
coincides with the target `γ`. -/
theorem symmGaussianInfoGain_le_target (xbar σ γ : ℝ) (n : ℕ) (p κ : ℝ) :
    symmGaussianInfoGain xbar σ γ n p κ ≤ symmGaussianInfoGain γ σ γ n p κ := by
  set v : ℝ≥0 := (σ ^ 2 / (n : ℝ)).toNNReal
  set vφ : ℝ≥0 := (σ ^ p / (n : ℝ) ^ κ).toNNReal
  by_cases hv : v = 0
  · simp [symmGaussianInfoGain_def, v, hv]
  · by_cases hvφ : vφ = 0
    · have hw_one : ∀ m : ℝ, gaussianWeight m v γ 0 = 1 := fun m ↦ by
        ext μ
        have hk : gaussianKernel γ 0 = 1 := by
          ext y
          simp [gaussianKernel_apply]
        rw [gaussianWeight_apply, hk]
        simp [integral_gaussianPDFReal_eq_one m hv]
      simp [symmGaussianInfoGain_def, v, vφ, hvφ, hw_one]
    · rw [symmGaussianInfoGain_def, symmGaussianInfoGain_def,
        weightedInfoGain_gaussianPDFReal_eq xbar hv γ hvφ,
        weightedInfoGain_gaussianPDFReal_eq γ hv γ hvφ]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        mul_zero, zero_mul, sub_zero]
      exact sub_le_self _ (by positivity)

/-- Unique target attainment: for `0 < σ` and `0 < n`, `symmGaussianInfoGain` attains its
target maximum if and only if `xbar = γ`. -/
theorem symmGaussianInfoGain_eq_target_iff (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    {n : ℕ} (hn : 0 < n) (p κ : ℝ) :
    symmGaussianInfoGain xbar σ γ n p κ = symmGaussianInfoGain γ σ γ n p κ ↔ xbar = γ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu_pos : 0 < σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n) := by
    positivity
  have hzero : 2⁻¹ * ((γ - γ) / σ * Real.sqrt n) ^ 2 *
      (σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)) ^ 2 = 0 := by
    simp
  have h2 : (2⁻¹ : ℝ) ≠ 0 := by norm_num
  have hsqrt : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn'
  rw [symmGaussianInfoGain_eq xbar hσ γ hn p κ, symmGaussianInfoGain_eq γ hσ γ hn p κ,
    hzero, sub_zero, sub_eq_self, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff,
    mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp only [h2, hσ.ne', hsqrt, hu_pos.ne', or_false, false_or, eq_comm]

/-- Variance-scale monotonicity: for `1 ≤ p ≤ 2`, `σ ↦ symmGaussianInfoGain xbar σ γ n p κ`
is monotone non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_symmGaussianInfoGain_sigma (xbar γ : ℝ) (n : ℕ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (κ : ℝ) :
    MonotoneOn (fun σ ↦ symmGaussianInfoGain xbar σ γ n p κ) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  dsimp only
  rw [Set.mem_Ioi] at hσ₁ hσ₂
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [symmGaussianInfoGain_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [symmGaussianInfoGain_eq xbar hσ₁ γ hn p κ, symmGaussianInfoGain_eq xbar hσ₂ γ hn p κ]
  let u : ℝ → ℝ := fun σ ↦ σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)
  have hu_le : u σ₁ ≤ u σ₂ := by
    have hu_eq : ∀ {σ : ℝ}, 0 < σ →
        u σ = 1 - (n : ℝ) / (σ ^ (2 - p) * (n : ℝ) ^ κ + n) := fun hσ ↦ by
      dsimp only [u]
      field_simp
      ring
    rw [hu_eq hσ₁, hu_eq hσ₂]
    have hp2' : 0 ≤ 2 - p := sub_nonneg.mpr hp2
    have hrpow : σ₁ ^ (2 - p) ≤ σ₂ ^ (2 - p) := Real.rpow_le_rpow hσ₁.le hle hp2'
    have hden1 : 0 < σ₁ ^ (2 - p) * (n : ℝ) ^ κ + n := by positivity
    exact sub_le_sub_left (div_le_div_of_nonneg_left hn'.le hden1 (by gcongr)) 1
  have hdiv_le : u σ₂ / σ₂ ≤ u σ₁ / σ₁ := by
    have hdiv_eq : ∀ {σ : ℝ}, 0 < σ →
        u σ / σ = (n : ℝ) ^ κ / (σ * (n : ℝ) ^ κ + n * σ ^ (p - 1)) := fun {σ} hσ ↦ by
      dsimp only [u]
      have hsp : σ ^ (2 - p) * σ ^ (p - 1) = σ := by
        rw [← Real.rpow_add hσ, show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]
      have hsp_ne : σ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
      calc (σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)) / σ
          = (σ ^ (2 - p) * (n : ℝ) ^ κ * σ ^ (p - 1)) /
              (σ * (σ ^ (2 - p) * (n : ℝ) ^ κ + n) * σ ^ (p - 1)) := by
            field_simp
        _ = ((σ ^ (2 - p) * σ ^ (p - 1)) * (n : ℝ) ^ κ) /
              (σ * ((σ ^ (2 - p) * σ ^ (p - 1)) * (n : ℝ) ^ κ + n * σ ^ (p - 1))) := by
            ring
        _ = (σ * (n : ℝ) ^ κ) / (σ * (σ * (n : ℝ) ^ κ + n * σ ^ (p - 1))) := by rw [hsp]
        _ = (n : ℝ) ^ κ / (σ * (n : ℝ) ^ κ + n * σ ^ (p - 1)) := by
            rw [mul_div_mul_left _ _ hσ.ne']
    rw [hdiv_eq hσ₁, hdiv_eq hσ₂]
    have hp1' : 0 ≤ p - 1 := sub_nonneg.mpr hp1
    have hrpow : σ₁ ^ (p - 1) ≤ σ₂ ^ (p - 1) := Real.rpow_le_rpow hσ₁.le hle hp1'
    have hnum : 0 ≤ (n : ℝ) ^ κ := by positivity
    have hden1 : 0 < σ₁ * (n : ℝ) ^ κ + n * σ₁ ^ (p - 1) := by positivity
    exact div_le_div_of_nonneg_left hnum hden1 (by gcongr)
  have _hdiv2_nonneg : 0 ≤ u σ₂ / σ₂ := by
    dsimp only [u]
    positivity
  have hsq_le : (u σ₂ / σ₂) ^ 2 ≤ (u σ₁ / σ₁) ^ 2 := by gcongr
  have hterm_eq : ∀ {σ : ℝ}, 0 < σ →
      2⁻¹ * ((γ - xbar) / σ * Real.sqrt n) ^ 2 * (u σ) ^ 2 =
        (2⁻¹ * (γ - xbar) ^ 2 * n) * (u σ / σ) ^ 2 := fun {_σ} _hσ ↦ by
    rw [mul_pow, div_pow, Real.sq_sqrt hn'.le]
    ring
  rw [hterm_eq hσ₁, hterm_eq hσ₂]
  have hcoeff : 0 ≤ 2⁻¹ * (γ - xbar) ^ 2 * (n : ℝ) := by positivity
  have hpenalty : (2⁻¹ * (γ - xbar) ^ 2 * n) * (u σ₂ / σ₂) ^ 2 ≤
      (2⁻¹ * (γ - xbar) ^ 2 * n) * (u σ₁ / σ₁) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le hcoeff
  linarith

/-- Sample-size antitonicity: for `1 / 2 ≤ κ ≤ 1` and `0 < σ`, the map
`n ↦ symmGaussianInfoGain xbar σ γ n p κ` is antitone on `Set.Ici 1` for every `xbar, γ, p`. -/
theorem antitoneOn_symmGaussianInfoGain_n (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (γ p : ℝ) {κ : ℝ} (hκ₀ : 1 / 2 ≤ κ) (hκ₁ : κ ≤ 1) :
    AntitoneOn (fun n : ℕ ↦ symmGaussianInfoGain xbar σ γ n p κ) (Set.Ici 1) := by
  intro n₁ hn₁ n₂ hn₂ hle
  dsimp only
  rw [Set.mem_Ici] at hn₁ hn₂
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le Nat.zero_lt_one hn₁
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le Nat.zero_lt_one hn₂
  have hn₁' : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos
  have hn₂' : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂_pos
  have hle' : (n₁ : ℝ) ≤ n₂ := Nat.cast_le.mpr hle
  have hsp : 0 < σ ^ (2 - p) := Real.rpow_pos_of_pos hσ (2 - p)
  rw [symmGaussianInfoGain_eq xbar hσ γ hn₁_pos p κ,
    symmGaussianInfoGain_eq xbar hσ γ hn₂_pos p κ]
  let u : ℕ → ℝ := fun n ↦
    σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)
  have hu_le : u n₂ ≤ u n₁ := by
    have hu_eq : ∀ {n : ℕ}, (0 : ℝ) < n →
        u n = σ ^ (2 - p) / (σ ^ (2 - p) + (n : ℝ) ^ (1 - κ)) := fun {n} hn ↦ by
      dsimp only [u]
      have hnk : (n : ℝ) = (n : ℝ) ^ κ * (n : ℝ) ^ (1 - κ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn, add_sub_cancel]
      have hden : σ ^ (2 - p) * (n : ℝ) ^ κ + (n : ℝ) =
          (n : ℝ) ^ κ * (σ ^ (2 - p) + (n : ℝ) ^ (1 - κ)) := by
        calc σ ^ (2 - p) * (n : ℝ) ^ κ + (n : ℝ)
            = σ ^ (2 - p) * (n : ℝ) ^ κ + (n : ℝ) ^ κ * (n : ℝ) ^ (1 - κ) := by rw [← hnk]
          _ = (n : ℝ) ^ κ * (σ ^ (2 - p) + (n : ℝ) ^ (1 - κ)) := by ring
      have hnk_ne : (n : ℝ) ^ κ ≠ 0 := (Real.rpow_pos_of_pos hn κ).ne'
      calc σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)
          = (n : ℝ) ^ κ * σ ^ (2 - p) /
              ((n : ℝ) ^ κ * (σ ^ (2 - p) + (n : ℝ) ^ (1 - κ))) := by
            rw [hden]
            ring
        _ = σ ^ (2 - p) / (σ ^ (2 - p) + (n : ℝ) ^ (1 - κ)) :=
            mul_div_mul_left _ _ hnk_ne
    rw [hu_eq hn₁', hu_eq hn₂']
    have hrpow : (n₁ : ℝ) ^ (1 - κ) ≤ (n₂ : ℝ) ^ (1 - κ) :=
      Real.rpow_le_rpow hn₁'.le hle' (sub_nonneg.mpr hκ₁)
    have hden1 : 0 < σ ^ (2 - p) + (n₁ : ℝ) ^ (1 - κ) := by positivity
    exact div_le_div_of_nonneg_left hsp.le hden1 (by gcongr)
  have hsqrt_le : Real.sqrt n₁ * u n₁ ≤ Real.sqrt n₂ * u n₂ := by
    have hsqrt_eq : ∀ {n : ℕ}, (0 : ℝ) < n →
        Real.sqrt n * u n =
          σ ^ (2 - p) /
            (σ ^ (2 - p) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (1 / 2 - κ)) := fun {n} hn ↦ by
      dsimp only [u]
      have hnum : Real.sqrt n * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn, add_comm]
      have hden1 : (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hn]
        congr 1
        ring
      have hden2 : (n : ℝ) = (n : ℝ) ^ (κ + 1 / 2) * (n : ℝ) ^ (1 / 2 - κ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn]
        congr 1
        ring
      have hden : σ ^ (2 - p) * (n : ℝ) ^ κ + (n : ℝ) =
          (n : ℝ) ^ (κ + 1 / 2) *
            (σ ^ (2 - p) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (1 / 2 - κ)) := by
        calc σ ^ (2 - p) * (n : ℝ) ^ κ + (n : ℝ)
            = σ ^ (2 - p) * ((n : ℝ) ^ (κ + 1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) +
                (n : ℝ) ^ (κ + 1 / 2) * (n : ℝ) ^ (1 / 2 - κ) := by
              rw [← hden1, ← hden2]
          _ = (n : ℝ) ^ (κ + 1 / 2) *
                (σ ^ (2 - p) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (1 / 2 - κ)) := by ring
      have hpow_ne : (n : ℝ) ^ (κ + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
      calc Real.sqrt n * (σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n))
          = (σ ^ (2 - p) * (Real.sqrt n * (n : ℝ) ^ κ)) /
              (σ ^ (2 - p) * (n : ℝ) ^ κ + n) := by ring
        _ = ((n : ℝ) ^ (κ + 1 / 2) * σ ^ (2 - p)) /
              ((n : ℝ) ^ (κ + 1 / 2) *
                (σ ^ (2 - p) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (1 / 2 - κ))) := by
            rw [hnum, hden]
            ring
        _ = σ ^ (2 - p) /
              (σ ^ (2 - p) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (1 / 2 - κ)) :=
            mul_div_mul_left _ _ hpow_ne
    rw [hsqrt_eq hn₁', hsqrt_eq hn₂']
    have hr1 : (n₂ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n₁ : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn₁' hle' (by norm_num)
    have hr2 : (n₂ : ℝ) ^ (1 / 2 - κ) ≤ (n₁ : ℝ) ^ (1 / 2 - κ) :=
      Real.rpow_le_rpow_of_nonpos hn₁' hle' (sub_nonpos.mpr hκ₀)
    have hden2 : 0 < σ ^ (2 - p) * (n₂ : ℝ) ^ (-(1 / 2 : ℝ)) + (n₂ : ℝ) ^ (1 / 2 - κ) := by
      positivity
    exact div_le_div_of_nonneg_left hsp.le hden2 (by gcongr)
  have _hsqrt1_nonneg : 0 ≤ Real.sqrt n₁ * u n₁ := by
    dsimp only [u]
    positivity
  have hsq_le : (Real.sqrt n₁ * u n₁) ^ 2 ≤ (Real.sqrt n₂ * u n₂) ^ 2 := by gcongr
  have hterm_eq : ∀ n : ℕ,
      2⁻¹ * ((γ - xbar) / σ * Real.sqrt n) ^ 2 * (u n) ^ 2 =
        (2⁻¹ * ((γ - xbar) / σ) ^ 2) * (Real.sqrt n * u n) ^ 2 := fun n ↦ by ring
  change 2⁻¹ * u n₂ - 2⁻¹ * ((γ - xbar) / σ * Real.sqrt n₂) ^ 2 * (u n₂) ^ 2 ≤
    2⁻¹ * u n₁ - 2⁻¹ * ((γ - xbar) / σ * Real.sqrt n₁) ^ 2 * (u n₁) ^ 2
  rw [hterm_eq n₁, hterm_eq n₂]
  have hcoeff : 0 ≤ 2⁻¹ * ((γ - xbar) / σ) ^ 2 := by positivity
  have hpenalty : (2⁻¹ * ((γ - xbar) / σ) ^ 2) * (Real.sqrt n₁ * u n₁) ^ 2 ≤
      (2⁻¹ * ((γ - xbar) / σ) ^ 2) * (Real.sqrt n₂ * u n₂) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le hcoeff
  linarith

/-- Concrete benchmark at the target (`xbar = γ`, `σ = 1`, `n = 1`, `p = 2`, `κ = 1`):
the symmetric Gaussian information gain equals `4⁻¹`. -/
private theorem symmGaussianInfoGain_benchmark_at_target (γ : ℝ) :
    symmGaussianInfoGain γ 1 γ 1 2 1 = 4⁻¹ := by
  rw [symmGaussianInfoGain_eq γ zero_lt_one γ zero_lt_one 2 1]
  norm_num

/-- Concrete benchmark away from the target (`xbar = 0`, `γ = 2`, `σ = 1`, `n = 1`, `p = 2`,
`κ = 1`): when `(γ - xbar) ^ 2 = 4 > v + vφ = 2`, the weighted information gain is
strictly negative (`-4⁻¹`). -/
private theorem symmGaussianInfoGain_benchmark_mismatched :
    symmGaussianInfoGain 0 1 2 1 2 1 = -4⁻¹ := by
  rw [symmGaussianInfoGain_eq 0 zero_lt_one 2 zero_lt_one 2 1]
  norm_num

end SymmetricGaussian

/-! ### 4. Asymptotic regimes as `n → ∞` -/

section Asymptotics

private lemma tendsto_natCast_rpow_atTop_nhds_zero {r : ℝ} (hr : r < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, neg_neg] using h

private lemma tendsto_natCast_inv_atTop_nhds_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sub_sq_div_atTop {xbar : ℕ → ℝ} {μ γ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hμγ : μ ≠ γ) :
    Tendsto (fun n : ℕ ↦ (γ - xbar n) ^ 2 / (γ - μ) ^ 2) atTop (𝓝 1) := by
  have hgm_ne : (γ - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμγ.symm)
  have h := (((tendsto_const_nhds (x := γ)).sub hx).pow 2).div_const ((γ - μ) ^ 2)
  rw [div_self hgm_ne] at h
  exact h

private lemma symmGaussianInfoGain_eq_sublinear_form
    (xbar : ℝ) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {n : ℕ} (hn : 0 < n) (p κ : ℝ) :
    let B : ℝ := σ ^ (2 - p) / (1 + σ ^ (2 - p) * (n : ℝ) ^ (κ - 1))
    symmGaussianInfoGain xbar σ γ n p κ =
      2⁻¹ * (n : ℝ) ^ (κ - 1) * B -
        2⁻¹ * ((γ - xbar) ^ 2 / σ ^ 2) * (n : ℝ) ^ (2 * κ - 1) * B ^ 2 := by
  intro B
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [symmGaussianInfoGain_eq xbar hσ γ hn p κ]
  have hn_pow : (n : ℝ) ^ κ = (n : ℝ) * (n : ℝ) ^ (κ - 1) := by
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn', add_sub_cancel]
  have hR : σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n) =
      (n : ℝ) ^ (κ - 1) * B := by
    rw [hn_pow]
    dsimp only [B]
    have hden : 1 + σ ^ (2 - p) * (n : ℝ) ^ (κ - 1) ≠ 0 := by positivity
    field_simp
    ring
  have hn_sq : (n : ℝ) * ((n : ℝ) ^ (κ - 1)) ^ 2 = (n : ℝ) ^ (2 * κ - 1) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (κ - 1)) 2, ← Real.rpow_mul hn'.le,
      ← Real.rpow_add hn']
    congr 1
    ring
  rw [hR, mul_pow, mul_pow, div_pow, Real.sq_sqrt hn'.le]
  calc 2⁻¹ * ((n : ℝ) ^ (κ - 1) * B) -
        2⁻¹ * ((γ - xbar) ^ 2 / σ ^ 2 * n) * (((n : ℝ) ^ (κ - 1)) ^ 2 * B ^ 2)
      = 2⁻¹ * (n : ℝ) ^ (κ - 1) * B -
          2⁻¹ * ((γ - xbar) ^ 2 / σ ^ 2) * ((n : ℝ) * ((n : ℝ) ^ (κ - 1)) ^ 2) * B ^ 2 := by
        ring
    _ = _ := by rw [hn_sq]

private lemma tendsto_sublinear_factor (σ p : ℝ) {κ : ℝ} (hκ : κ < 1) :
    Tendsto (fun n : ℕ ↦ σ ^ (2 - p) / (1 + σ ^ (2 - p) * (n : ℝ) ^ (κ - 1)))
      atTop (𝓝 (σ ^ (2 - p))) := by
  have hrpow := tendsto_natCast_rpow_atTop_nhds_zero (sub_neg.mpr hκ)
  have hden : Tendsto (fun n : ℕ ↦ 1 + σ ^ (2 - p) * (n : ℝ) ^ (κ - 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := σ ^ (2 - p))).mul hrpow)
    rw [mul_zero, add_zero] at h
    exact h
  have h := (tendsto_const_nhds (x := σ ^ (2 - p))).div hden one_ne_zero
  rw [div_one] at h
  exact h

/-- Sublinear regime (`0 < κ < 1`): when `xbar n → μ ≠ γ`, the weighted information gain is
asymptotically equivalent to `-2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)) * n ^ (2 * κ - 1)`. -/
theorem isEquivalent_symmGaussianInfoGain_sublinear
    {xbar : ℕ → ℝ} {σ γ μ : ℝ} (p : ℝ) {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hμγ : μ ≠ γ) (hσ : 0 < σ)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) ~[atTop]
      fun n : ℕ ↦ -2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)) * (n : ℝ) ^ (2 * κ - 1) := by
  refine isEquivalent_of_tendsto_one ?_
  set C : ℝ := -2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p))
  have hC_ne : C ≠ 0 := by
    have _hgm : γ - μ ≠ 0 := sub_ne_zero.mpr hμγ.symm
    positivity
  let B : ℕ → ℝ := fun n ↦ σ ^ (2 - p) / (1 + σ ^ (2 - p) * (n : ℝ) ^ (κ - 1))
  let G : ℕ → ℝ := fun n ↦
    (2⁻¹ * B n / C) * (n : ℝ) ^ (-κ) +
      ((γ - xbar n) ^ 2 / (γ - μ) ^ 2) * (B n ^ 2 / (σ ^ 2 * σ ^ (2 * (1 - p))))
  have hev : (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ /
      (C * (n : ℝ) ^ (2 * κ - 1))) =ᶠ[atTop] G := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [symmGaussianInfoGain_eq_sublinear_form (xbar n) hσ γ hn p κ]
    change (2⁻¹ * (n : ℝ) ^ (κ - 1) * B n -
        2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * (n : ℝ) ^ (2 * κ - 1) * B n ^ 2) /
        (C * (n : ℝ) ^ (2 * κ - 1)) = G n
    have hpow_div : (n : ℝ) ^ (κ - 1) / (n : ℝ) ^ (2 * κ - 1) = (n : ℝ) ^ (-κ) := by
      rw [← Real.rpow_sub hn']
      congr 1
      ring
    have hpow_ne : (n : ℝ) ^ (2 * κ - 1) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
    have _hgm_ne : (γ - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμγ.symm)
    have hsp_ne : σ ^ (2 * (1 - p)) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
    have hC_eq : C = -2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)) := rfl
    dsimp only [G]
    rw [sub_div, sub_eq_add_neg]
    congr 1
    · rw [← hpow_div]
      field_simp
    · rw [hC_eq]
      field_simp
  have hB : Tendsto B atTop (𝓝 (σ ^ (2 - p))) := tendsto_sublinear_factor σ p hκ₁
  have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-κ)) atTop (𝓝 0) :=
    tendsto_natCast_rpow_atTop_nhds_zero (neg_neg_of_pos hκ₀)
  have ht1 : Tendsto (fun n : ℕ ↦ (2⁻¹ * B n / C) * (n : ℝ) ^ (-κ)) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hB).div_const C).mul hnk
    rw [mul_zero] at h
    exact h
  have hmean : Tendsto (fun n : ℕ ↦ (γ - xbar n) ^ 2 / (γ - μ) ^ 2) atTop (𝓝 1) :=
    tendsto_sub_sq_div_atTop hx hμγ
  have hsig : Tendsto (fun n : ℕ ↦ B n ^ 2 / (σ ^ 2 * σ ^ (2 * (1 - p)))) atTop (𝓝 1) := by
    have hlim : (σ ^ (2 - p)) ^ 2 / (σ ^ 2 * σ ^ (2 * (1 - p))) = 1 := by
      rw [← Real.rpow_natCast (σ ^ (2 - p)) 2, ← Real.rpow_mul hσ.le, ← Real.rpow_two σ,
        ← Real.rpow_add hσ, show (2 - p) * (2 : ℕ) = 2 + 2 * (1 - p) by ring,
        div_self (Real.rpow_pos_of_pos hσ _).ne']
    have h := (hB.pow 2).div_const (σ ^ 2 * σ ^ (2 * (1 - p)))
    rw [hlim] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦ ((γ - xbar n) ^ 2 / (γ - μ) ^ 2) *
      (B n ^ 2 / (σ ^ 2 * σ ^ (2 * (1 - p))))) atTop (𝓝 1) := by
    have h := hmean.mul hsig
    rw [one_mul] at h
    exact h
  have hG : Tendsto G atTop (𝓝 1) := by
    have h := ht1.add ht2
    rw [zero_add] at h
    exact h
  exact (tendsto_congr' hev).mpr hG

/-- Linear regime (`κ = 1`): when `xbar n → μ ≠ γ`, the weighted information gain is
asymptotically equivalent to
`-2⁻¹ * (γ - μ) ^ 2 * (σ ^ (1 - p) / (σ ^ (2 - p) + 1)) ^ 2 * n`. -/
theorem isEquivalent_symmGaussianInfoGain_linear
    {xbar : ℕ → ℝ} {σ γ μ : ℝ} (p : ℝ) {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hμγ : μ ≠ γ) (hσ : 0 < σ) (hκ : κ = 1) :
    (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) ~[atTop]
      fun n : ℕ ↦ -2⁻¹ * (γ - μ) ^ 2 * (σ ^ (1 - p) / (σ ^ (2 - p) + 1)) ^ 2 * (n : ℝ) := by
  subst hκ
  refine isEquivalent_of_tendsto_one ?_
  set A : ℝ := σ ^ (2 - p) / (σ ^ (2 - p) + 1)
  set C : ℝ := -2⁻¹ * (γ - μ) ^ 2 * (σ ^ (1 - p) / (σ ^ (2 - p) + 1)) ^ 2
  have hC_ne : C ≠ 0 := by
    have _hgm : γ - μ ≠ 0 := sub_ne_zero.mpr hμγ.symm
    positivity
  have hAC : A ^ 2 / σ ^ 2 = (σ ^ (1 - p) / (σ ^ (2 - p) + 1)) ^ 2 := by
    dsimp only [A]
    rw [div_pow, div_pow, div_div, mul_comm _ (σ ^ 2), ← div_div,
      ← Real.rpow_natCast (σ ^ (2 - p)) 2, ← Real.rpow_mul hσ.le, ← Real.rpow_two σ,
      ← Real.rpow_sub hσ, show (2 - p) * (2 : ℕ) - 2 = (1 - p) * (2 : ℕ) by ring,
      Real.rpow_mul hσ.le, Real.rpow_natCast]
  let G : ℕ → ℝ := fun n ↦ (2⁻¹ * A / C) * (n : ℝ)⁻¹ + (γ - xbar n) ^ 2 / (γ - μ) ^ 2
  have hev : (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p 1 / (C * (n : ℝ))) =ᶠ[atTop]
      G := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [symmGaussianInfoGain_eq (xbar n) hσ γ hn p 1, Real.rpow_one]
    have hR : σ ^ (2 - p) * (n : ℝ) / (σ ^ (2 - p) * (n : ℝ) + n) = A := by
      dsimp only [A]
      field_simp
    rw [hR, mul_pow, div_pow, Real.sq_sqrt hn'.le]
    have hC_eq : C = -2⁻¹ * (γ - μ) ^ 2 * (A ^ 2 / σ ^ 2) := by
      rw [hAC]
    have _hgm_ne : (γ - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμγ.symm)
    have hA_ne : A ≠ 0 := by dsimp only [A]; positivity
    dsimp only [G]
    rw [sub_div, sub_eq_add_neg]
    congr 1
    · field_simp
    · rw [hC_eq]
      field_simp
  have ht1 : Tendsto (fun n : ℕ ↦ (2⁻¹ * A / C) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2⁻¹ * A / C)).mul tendsto_natCast_inv_atTop_nhds_zero
    rw [mul_zero] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦ (γ - xbar n) ^ 2 / (γ - μ) ^ 2) atTop (𝓝 1) :=
    tendsto_sub_sq_div_atTop hx hμγ
  have hG : Tendsto G atTop (𝓝 1) := by
    have h := ht1.add ht2
    rw [zero_add] at h
    exact h
  exact (tendsto_congr' hev).mpr hG

/-- Superlinear regime (`1 < κ`): when `xbar n → μ ≠ γ`, the weighted information gain is
asymptotically equivalent to `-2⁻¹ * ((γ - μ) / σ) ^ 2 * n`. -/
theorem isEquivalent_symmGaussianInfoGain_superlinear
    {xbar : ℕ → ℝ} {σ γ μ : ℝ} (p : ℝ) {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hμγ : μ ≠ γ) (hσ : 0 < σ) (hκ : 1 < κ) :
    (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) ~[atTop]
      fun n : ℕ ↦ -2⁻¹ * ((γ - μ) / σ) ^ 2 * (n : ℝ) := by
  refine isEquivalent_of_tendsto_one ?_
  set C : ℝ := -2⁻¹ * ((γ - μ) / σ) ^ 2
  have hC_ne : C ≠ 0 := by
    have _hgm : γ - μ ≠ 0 := sub_ne_zero.mpr hμγ.symm
    positivity
  let R : ℕ → ℝ := fun n ↦
    σ ^ (2 - p) * (n : ℝ) ^ κ / (σ ^ (2 - p) * (n : ℝ) ^ κ + n)
  let G : ℕ → ℝ := fun n ↦
    (2⁻¹ * R n / C) * (n : ℝ)⁻¹ + ((γ - xbar n) ^ 2 / (γ - μ) ^ 2) * R n ^ 2
  have hev : (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ / (C * (n : ℝ))) =ᶠ[atTop]
      G := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [symmGaussianInfoGain_eq (xbar n) hσ γ hn p κ]
    change (2⁻¹ * R n - 2⁻¹ * ((γ - xbar n) / σ * Real.sqrt n) ^ 2 * R n ^ 2) /
        (C * (n : ℝ)) = G n
    rw [mul_pow, div_pow, Real.sq_sqrt hn'.le]
    have hC_eq : C = -2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) := by
      dsimp only [C]
      rw [div_pow]
    have _hgm_ne : (γ - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμγ.symm)
    dsimp only [G]
    rw [sub_div, sub_eq_add_neg]
    congr 1
    · field_simp
    · rw [hC_eq]
      field_simp
  have hR : Tendsto R atTop (𝓝 1) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - κ)) atTop (𝓝 0) :=
      tendsto_natCast_rpow_atTop_nhds_zero (sub_neg.mpr hκ)
    have hR_eq : R =ᶠ[atTop] fun n : ℕ ↦ 1 / (1 + (σ ^ (2 - p))⁻¹ * (n : ℝ) ^ (1 - κ)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn1k : (n : ℝ) = (n : ℝ) ^ κ * (n : ℝ) ^ (1 - κ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn', add_sub_cancel]
      have hsp_ne : σ ^ (2 - p) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
      have hnk_ne : (n : ℝ) ^ κ ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
      have _hden_ne : 1 + (σ ^ (2 - p))⁻¹ * (n : ℝ) ^ (1 - κ) ≠ 0 := by positivity
      calc R n
          = σ ^ (2 - p) * (n : ℝ) ^ κ /
              (σ ^ (2 - p) * (n : ℝ) ^ κ + (n : ℝ) ^ κ * (n : ℝ) ^ (1 - κ)) := by
            dsimp only [R]
            rw [← hn1k]
        _ = 1 / (1 + (σ ^ (2 - p))⁻¹ * (n : ℝ) ^ (1 - κ)) := by
            field_simp
    have hlim : Tendsto (fun n : ℕ ↦ 1 / (1 + (σ ^ (2 - p))⁻¹ * (n : ℝ) ^ (1 - κ)))
        atTop (𝓝 1) := by
      have hden_lim : Tendsto (fun n : ℕ ↦ 1 + (σ ^ (2 - p))⁻¹ * (n : ℝ) ^ (1 - κ))
          atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (σ ^ (2 - p))⁻¹)).mul hrpow)
        rw [mul_zero, add_zero] at h
        exact h
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim one_ne_zero
      rw [div_one] at h
      exact h
    exact (tendsto_congr' hR_eq).mpr hlim
  have ht1 : Tendsto (fun n : ℕ ↦ (2⁻¹ * R n / C) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hR).div_const C).mul
      tendsto_natCast_inv_atTop_nhds_zero
    rw [mul_one, mul_zero] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦ ((γ - xbar n) ^ 2 / (γ - μ) ^ 2) * R n ^ 2)
      atTop (𝓝 1) := by
    have h := (tendsto_sub_sq_div_atTop hx hμγ).mul (hR.pow 2)
    rw [one_pow, mul_one] at h
    exact h
  have hG : Tendsto G atTop (𝓝 1) := by
    have h := ht1.add ht2
    rw [zero_add] at h
    exact h
  exact (tendsto_congr' hev).mpr hG

/-- Divergence to `-∞` whenever `1 / 2 < κ` and `xbar n → μ ≠ γ`. -/
theorem tendsto_symmGaussianInfoGain_atBot
    {xbar : ℕ → ℝ} {σ γ μ : ℝ} (p : ℝ) {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hμγ : μ ≠ γ) (hσ : 0 < σ) (hκ : 1 / 2 < κ) :
    Tendsto (fun n ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) atTop atBot := by
  have _hgm : γ - μ ≠ 0 := sub_ne_zero.mpr hμγ.symm
  rw [← tendsto_neg_atTop_iff]
  rcases lt_trichotomy κ 1 with hκ1 | rfl | hκ1
  · have heq := (isEquivalent_symmGaussianInfoGain_sublinear p hx hμγ hσ
      (by linarith) hκ1).neg
    rw [heq.tendsto_atTop_iff]
    have hc : 0 < 2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)) := by positivity
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * κ - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa only [neg_mul, neg_neg] using hrpow.const_mul_atTop hc
  · have heq := (isEquivalent_symmGaussianInfoGain_linear p hx hμγ hσ rfl).neg
    rw [heq.tendsto_atTop_iff]
    have hc : 0 < 2⁻¹ * (γ - μ) ^ 2 * (σ ^ (1 - p) / (σ ^ (2 - p) + 1)) ^ 2 := by positivity
    simpa only [neg_mul, neg_neg] using tendsto_natCast_atTop_atTop.const_mul_atTop hc
  · have heq := (isEquivalent_symmGaussianInfoGain_superlinear p hx hμγ hσ hκ1).neg
    rw [heq.tendsto_atTop_iff]
    have hc : 0 < 2⁻¹ * ((γ - μ) / σ) ^ 2 := by positivity
    simpa only [neg_mul, neg_neg] using tendsto_natCast_atTop_atTop.const_mul_atTop hc

/-- Critical boundary regime `κ = 1 / 2`: `symmGaussianInfoGain` converges to the finite
limit `-2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p))`. -/
theorem tendsto_symmGaussianInfoGain_half
    {xbar : ℕ → ℝ} {σ μ : ℝ} (γ p : ℝ) {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hσ : 0 < σ) (hκ : κ = 1 / 2) :
    Tendsto (fun n ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) atTop
      (𝓝 (-2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)))) := by
  subst hκ
  let B : ℕ → ℝ := fun n ↦ σ ^ (2 - p) / (1 + σ ^ (2 - p) * (n : ℝ) ^ ((1 / 2 : ℝ) - 1))
  let G : ℕ → ℝ := fun n ↦
    2⁻¹ * (n : ℝ) ^ ((1 / 2 : ℝ) - 1) * B n -
      2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * 1 * B n ^ 2
  have hev : (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p (1 / 2)) =ᶠ[atTop] G := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [symmGaussianInfoGain_eq_sublinear_form (xbar n) hσ γ hn p (1 / 2)]
    have hexp : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [hexp, Real.rpow_zero]
  have hB : Tendsto B atTop (𝓝 (σ ^ (2 - p))) :=
    tendsto_sublinear_factor σ p (by norm_num)
  have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_natCast_rpow_atTop_nhds_zero (by norm_num)
  have ht1 : Tendsto (fun n : ℕ ↦ 2⁻¹ * (n : ℝ) ^ ((1 / 2 : ℝ) - 1) * B n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hnp).mul hB
    rw [mul_zero, zero_mul] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦ 2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * 1 * B n ^ 2) atTop
      (𝓝 (2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)))) := by
    have hlim : 2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) * 1 * (σ ^ (2 - p)) ^ 2 =
        2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)) := by
      rw [← Real.rpow_natCast (σ ^ (2 - p)) 2, ← Real.rpow_mul hσ.le,
        show 2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) * 1 * σ ^ ((2 - p) * (2 : ℕ)) =
          2⁻¹ * (γ - μ) ^ 2 * (σ ^ ((2 - p) * (2 : ℕ)) / σ ^ 2) by ring,
        ← Real.rpow_two σ, ← Real.rpow_sub hσ]
      congr 2
      ring
    have h := (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul
      ((((tendsto_const_nhds (x := γ)).sub hx).pow 2).div_const (σ ^ 2))).mul
      (tendsto_const_nhds (x := (1 : ℝ)))).mul (hB.pow 2)
    rw [hlim] at h
    exact h
  have hG : Tendsto G atTop (𝓝 (-2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)))) := by
    have h := ht1.sub ht2
    rw [zero_sub] at h
    have hneg : -(2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p))) =
        -2⁻¹ * (γ - μ) ^ 2 * σ ^ (2 * (1 - p)) := by ring
    rw [hneg] at h
    exact h
  exact (tendsto_congr' hev).mpr hG

/-- Sub-critical regime `κ < 1 / 2`: `symmGaussianInfoGain` converges to `0`. -/
theorem tendsto_symmGaussianInfoGain_lt_half
    {xbar : ℕ → ℝ} {σ μ : ℝ} (γ p : ℝ) {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hσ : 0 < σ) (hκ : κ < 1 / 2) :
    Tendsto (fun n ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n ↦ σ ^ (2 - p) / (1 + σ ^ (2 - p) * (n : ℝ) ^ (κ - 1))
  let G : ℕ → ℝ := fun n ↦
    2⁻¹ * (n : ℝ) ^ (κ - 1) * B n -
      2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * (n : ℝ) ^ (2 * κ - 1) * B n ^ 2
  have hev : (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) =ᶠ[atTop] G := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact symmGaussianInfoGain_eq_sublinear_form (xbar n) hσ γ hn p κ
  have hB : Tendsto B atTop (𝓝 (σ ^ (2 - p))) :=
    tendsto_sublinear_factor σ p (by linarith)
  have hnp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (κ - 1)) atTop (𝓝 0) :=
    tendsto_natCast_rpow_atTop_nhds_zero (by linarith)
  have hnp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * κ - 1)) atTop (𝓝 0) :=
    tendsto_natCast_rpow_atTop_nhds_zero (by linarith)
  have ht1 : Tendsto (fun n : ℕ ↦ 2⁻¹ * (n : ℝ) ^ (κ - 1) * B n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hnp1).mul hB
    rw [mul_zero, zero_mul] at h
    exact h
  have ht2 : Tendsto (fun n : ℕ ↦
      2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * (n : ℝ) ^ (2 * κ - 1) * B n ^ 2) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul
      ((((tendsto_const_nhds (x := γ)).sub hx).pow 2).div_const (σ ^ 2))).mul
      hnp2).mul (hB.pow 2)
    rw [mul_zero, zero_mul] at h
    exact h
  have hG : Tendsto G atTop (𝓝 0) := by
    have h := ht1.sub ht2
    rw [sub_zero] at h
    exact h
  exact (tendsto_congr' hev).mpr hG

/-- Fixed-bandwidth regime `κ = 0`: when `(γ - μ) ^ 2 ≠ σ ^ p`, `symmGaussianInfoGain` is
asymptotically equivalent to `2⁻¹ * σ ^ (2 - p) * (1 - (γ - μ) ^ 2 * σ ^ (-p)) * n⁻¹`. -/
theorem tendsto_symmGaussianInfoGain_zero_kappa
    {xbar : ℕ → ℝ} {σ γ μ p : ℝ} {κ : ℝ}
    (hx : Tendsto xbar atTop (𝓝 μ)) (hσ : 0 < σ) (hκ : κ = 0)
    (hneq : (γ - μ) ^ 2 ≠ σ ^ p) :
    (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p κ) ~[atTop]
      fun n : ℕ ↦ 2⁻¹ * σ ^ (2 - p) * (1 - (γ - μ) ^ 2 * σ ^ (-p)) * (n : ℝ)⁻¹ := by
  subst hκ
  refine isEquivalent_of_tendsto_one ?_
  set C : ℝ := 2⁻¹ * σ ^ (2 - p) * (1 - (γ - μ) ^ 2 * σ ^ (-p))
  have hC_ne : C ≠ 0 := by
    have hsp_pos : 0 < σ ^ p := Real.rpow_pos_of_pos hσ p
    have hsub_ne : 1 - (γ - μ) ^ 2 * σ ^ (-p) ≠ 0 := by
      intro h0
      have h1 : (γ - μ) ^ 2 * σ ^ (-p) = 1 := by linarith
      rw [Real.rpow_neg hσ.le, mul_inv_eq_one₀ hsp_pos.ne'] at h1
      exact hneq h1
    positivity
  let B : ℕ → ℝ := fun n ↦ σ ^ (2 - p) / (1 + σ ^ (2 - p) * (n : ℝ) ^ ((0 : ℝ) - 1))
  let G : ℕ → ℝ := fun n ↦ (2⁻¹ * B n - 2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * B n ^ 2) / C
  have hev : (fun n : ℕ ↦ symmGaussianInfoGain (xbar n) σ γ n p 0 / (C * (n : ℝ)⁻¹)) =ᶠ[atTop]
      G := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have _hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [symmGaussianInfoGain_eq_sublinear_form (xbar n) hσ γ hn p 0]
    have hexp1 : (0 : ℝ) - 1 = -1 := by norm_num
    have hexp2 : (2 : ℝ) * 0 - 1 = -1 := by norm_num
    change (2⁻¹ * (n : ℝ) ^ ((0 : ℝ) - 1) * B n -
        2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * (n : ℝ) ^ ((2 : ℝ) * 0 - 1) * B n ^ 2) /
        (C * (n : ℝ)⁻¹) = G n
    rw [hexp1, hexp2, Real.rpow_neg_one]
    dsimp only [G]
    field_simp
  have hB : Tendsto B atTop (𝓝 (σ ^ (2 - p))) :=
    tendsto_sublinear_factor σ p zero_lt_one
  have hlim : (2⁻¹ * σ ^ (2 - p) - 2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) * (σ ^ (2 - p)) ^ 2) / C = 1 := by
    have hnum_eq : 2⁻¹ * σ ^ (2 - p) - 2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) * (σ ^ (2 - p)) ^ 2 = C := by
      dsimp only [C]
      have hdiv : (σ ^ (2 - p)) ^ 2 / σ ^ 2 = σ ^ (2 - p) * σ ^ (-p) := by
        rw [← Real.rpow_natCast (σ ^ (2 - p)) 2, ← Real.rpow_mul hσ.le, ← Real.rpow_two σ,
          ← Real.rpow_sub hσ, ← Real.rpow_add hσ]
        congr 1
        ring
      calc 2⁻¹ * σ ^ (2 - p) - 2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) * (σ ^ (2 - p)) ^ 2
          = 2⁻¹ * σ ^ (2 - p) - 2⁻¹ * (γ - μ) ^ 2 * ((σ ^ (2 - p)) ^ 2 / σ ^ 2) := by ring
        _ = 2⁻¹ * σ ^ (2 - p) - 2⁻¹ * (γ - μ) ^ 2 * (σ ^ (2 - p) * σ ^ (-p)) := by rw [hdiv]
        _ = 2⁻¹ * σ ^ (2 - p) * (1 - (γ - μ) ^ 2 * σ ^ (-p)) := by ring
    rw [hnum_eq, div_self hC_ne]
  have hnum : Tendsto (fun n ↦ 2⁻¹ * B n - 2⁻¹ * ((γ - xbar n) ^ 2 / σ ^ 2) * B n ^ 2) atTop
      (𝓝 (2⁻¹ * σ ^ (2 - p) - 2⁻¹ * ((γ - μ) ^ 2 / σ ^ 2) * (σ ^ (2 - p)) ^ 2)) :=
    ((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hB).sub
      (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul
        ((((tendsto_const_nhds (x := γ)).sub hx).pow 2).div_const (σ ^ 2))).mul (hB.pow 2))
  have hG : Tendsto G atTop (𝓝 1) := by
    have h := hnum.div_const C
    rw [hlim] at h
    exact h
  exact (tendsto_congr' hev).mpr hG

end Asymptotics

end PaperLib.InformationTheory
