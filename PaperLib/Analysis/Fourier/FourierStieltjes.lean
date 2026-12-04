module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.Topology.Algebra.PontryaginDual
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Fourier-Stieltjes Transforms and Convolution of Complex Measures

This module develops the Fourier-Stieltjes transform, conjugate-reflection involution, and
convolution algebra of finite-variation complex Borel measures on commutative topological groups
and Euclidean spaces.

## Main declarations

* `MeasureTheory.ComplexMeasure.rnDerivComplex`: Radon-Nikodym density $d\mu / d|\mu|$.
* `MeasureTheory.ComplexMeasure.fourierStieltjes`,
  `MeasureTheory.ComplexMeasure.addFourierStieltjes`: Fourier-Stieltjes transform
  $\hat\mu(\chi) = \int_G \overline{\chi(x)}\,d\mu(x)$.
* `MeasureTheory.ComplexMeasure.euclidFourierStieltjes`: Euclidean Fourier-Stieltjes transform
  $\hat\mu(y) = \int_{\mathbb{R}^d} e^{-2\pi i \langle x, y \rangle}\,d\mu(x)$.
* `MeasureTheory.ComplexMeasure.conjReflect`: conjugate-reflection
  $\tilde\mu(E) = \overline{\mu(-E)}$.
* `MeasureTheory.ComplexMeasure.conv`, `MeasureTheory.ComplexMeasure.convIter`: convolution
  $\mu * \nu$ and $n$-fold convolution powers $\mu^{*n}$.
-/

public section

open scoped MeasureTheory ENNReal NNReal ComplexConjugate FourierTransform RealInnerProductSpace
  Pointwise
open MeasureTheory VectorMeasure

namespace MeasureTheory.ComplexMeasure

noncomputable section

section RadonNikodym

variable {α : Type*} [MeasurableSpace α]

/-- The complex Radon-Nikodym derivative $d\mu / d|\mu|$ of a complex measure $\mu$ with respect
to its total variation measure $|\mu|$. -/
@[expose]
def rnDerivComplex (μ : ComplexMeasure α) (x : α) : ℂ :=
  ⟨SignedMeasure.rnDeriv μ.re μ.variation x, SignedMeasure.rnDeriv μ.im μ.variation x⟩

/-- Definitional formula for `rnDerivComplex`. -/
theorem rnDerivComplex_def (μ : ComplexMeasure α) (x : α) :
    rnDerivComplex μ x =
      ⟨SignedMeasure.rnDeriv μ.re μ.variation x, SignedMeasure.rnDeriv μ.im μ.variation x⟩ := rfl

private lemma clm_absolutelyContinuous_variation (μ : ComplexMeasure α) (L : ℂ →L[ℝ] ℝ) :
    mapRangeL L μ ≪ᵥ μ.variation.toENNRealVectorMeasure := by
  intro s hs
  by_cases hsm : MeasurableSet s
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hsm] at hs
    have h0 : μ s = 0 := by
      rw [← eNorm_eq_zero]; exact le_antisymm ((eNorm_measure_le_variation μ s).trans hs.le) zero_le
    rw [mapRangeL_apply, h0, _root_.map_zero]
  · simp [not_measurable _ hsm]

/-- The complex Radon-Nikodym derivative `rnDerivComplex μ` is integrable with respect to
`μ.variation`. -/
theorem integrable_rnDerivComplex (μ : ComplexMeasure α) :
    Integrable (rnDerivComplex μ) μ.variation := by
  have hre : Integrable (fun x ↦ (SignedMeasure.rnDeriv μ.re μ.variation x : ℂ)) μ.variation :=
    (SignedMeasure.integrable_rnDeriv μ.re μ.variation).ofReal
  have him :
      Integrable (fun x ↦ (SignedMeasure.rnDeriv μ.im μ.variation x : ℂ) * Complex.I)
        μ.variation :=
    ((SignedMeasure.integrable_rnDeriv μ.im μ.variation).ofReal (𝕜 := ℂ)).mul_const Complex.I
  convert hre.add him using 1; ext x; apply Complex.ext <;> simp [rnDerivComplex]

/-- Polar decomposition identity $\mu = |\mu|.\mathrm{withDensity}_v\,(d\mu / d|\mu|)$ for any
complex measure $\mu$. -/
theorem withDensityᵥ_rnDerivComplex (μ : ComplexMeasure α) :
    μ.variation.withDensityᵥ (rnDerivComplex μ) = μ := by
  ext s hs; rw [withDensityᵥ_apply (integrable_rnDerivComplex μ) hs]
  have hre := congr_arg (fun ν : SignedMeasure α ↦ ν s) (SignedMeasure.withDensityᵥ_rnDeriv_eq
    μ.re μ.variation (clm_absolutelyContinuous_variation μ Complex.reCLM))
  have him := congr_arg (fun ν : SignedMeasure α ↦ ν s) (SignedMeasure.withDensityᵥ_rnDeriv_eq
    μ.im μ.variation (clm_absolutelyContinuous_variation μ Complex.imCLM))
  rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at hre him
  apply Complex.ext
  · have h_int :=
      integral_re (μ := μ.variation.restrict s) (integrable_rnDerivComplex μ).integrableOn
    rw [RCLike.re_eq_complex_re] at h_int; rw [← h_int]; exact hre
  · have h_int :=
      integral_im (μ := μ.variation.restrict s) (integrable_rnDerivComplex μ).integrableOn
    rw [RCLike.im_eq_complex_im] at h_int; rw [← h_int]; exact him

/-- Almost everywhere with respect to `μ.variation`, the Radon-Nikodym derivative
`rnDerivComplex μ` has extended norm $1$. -/
theorem ae_enorm_rnDerivComplex_eq_one (μ : ComplexMeasure α) :
    ∀ᵐ x ∂μ.variation, ‖rnDerivComplex μ x‖ₑ = 1 := by
  have hvar : μ.variation = μ.variation.withDensity (fun x ↦ ‖rnDerivComplex μ x‖ₑ) := by
    conv_lhs => rw [← withDensityᵥ_rnDerivComplex μ]
    exact Measure.variation_withDensityᵥ (integrable_rnDerivComplex μ)
  have h1 : μ.variation.withDensity (fun x ↦ ‖rnDerivComplex μ x‖ₑ) =
      μ.variation.withDensity 1 := by rw [← hvar, withDensity_one]
  exact (withDensity_eq_iff (integrable_rnDerivComplex μ).eNorm.aemeasurable
    aemeasurable_const (integrable_rnDerivComplex μ).2.ne).mp h1

/-- Almost everywhere with respect to `μ.variation`, the Radon-Nikodym derivative
`rnDerivComplex μ` has norm $1$. -/
theorem ae_norm_rnDerivComplex_eq_one (μ : ComplexMeasure α) :
    ∀ᵐ x ∂μ.variation, ‖rnDerivComplex μ x‖ = 1 := by
  filter_upwards [ae_enorm_rnDerivComplex_eq_one μ] with x hx
  rwa [← ofReal_norm, ENNReal.ofReal_eq_one] at hx

/-- Almost everywhere with respect to `μ.variation`, the Radon-Nikodym derivative
`rnDerivComplex μ` has norm at most $1$. -/
theorem ae_norm_rnDerivComplex_le_one (μ : ComplexMeasure α) :
    ∀ᵐ x ∂μ.variation, ‖rnDerivComplex μ x‖ ≤ 1 := by
  filter_upwards [ae_norm_rnDerivComplex_eq_one μ] with x hx
  exact hx.le

private lemma integral_mul_rnDerivComplex (μ : ComplexMeasure α) (g : α → ℂ) :
    ∫ x, g x * rnDerivComplex μ x ∂μ.variation =
      ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  conv_rhs => rw [← withDensityᵥ_rnDerivComplex μ]
  exact (integral_mul_withDensityᵥ (integrable_rnDerivComplex μ)).symm

private lemma norm_integral_unit_mul_rnDerivComplex_le (μ : ComplexMeasure α) {u : α → ℂ}
    (hu : ∀ x, ‖u x‖ = 1) :
    ‖∫ x, u x * rnDerivComplex μ x ∂μ.variation‖ ≤ μ.variation.real Set.univ := by
  have hnorm : Integrable (fun x ↦ ‖u x * rnDerivComplex μ x‖) μ.variation := by
    simpa [hu] using (integrable_rnDerivComplex μ).norm
  calc ‖∫ x, u x * rnDerivComplex μ x ∂μ.variation‖
      ≤ ∫ x, ‖u x * rnDerivComplex μ x‖ ∂μ.variation := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : α, (1 : ℝ) ∂μ.variation := by
        refine integral_mono_ae hnorm (integrable_const 1) ?_
        filter_upwards [ae_norm_rnDerivComplex_le_one μ] with x hx; simpa [hu] using hx
    _ = μ.variation.real Set.univ := by simp

private lemma integral_unit_mul_rnDerivComplex_add [TopologicalSpace α] [BorelSpace α]
    (μ ν : ComplexMeasure α) {u : α → ℂ} (hu_cont : Continuous u) (hu_norm : ∀ x, ‖u x‖ = 1) :
    ∫ x, u x * rnDerivComplex (μ + ν) x ∂(μ + ν).variation =
      (∫ x, u x * rnDerivComplex μ x ∂μ.variation) +
        ∫ x, u x * rnDerivComplex ν x ∂ν.variation := by
  have hint (ρ : ComplexMeasure α) : ρ.Integrable u :=
    Integrable.of_bound hu_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by simp [hu_norm])
  rw [integral_mul_rnDerivComplex, integral_mul_rnDerivComplex, integral_mul_rnDerivComplex,
    integral_add_vectorMeasure (hint μ) (hint ν)]

private lemma integral_mul_rnDerivComplex_smul (c : ℂ) (μ : ComplexMeasure α) (u : α → ℂ) :
    ∫ x, u x * rnDerivComplex (c • μ) x ∂(c • μ).variation =
      c * ∫ x, u x * rnDerivComplex μ x ∂μ.variation := by
  have hsmul : c • μ = μ.variation.withDensityᵥ (c • rnDerivComplex μ) := by
    conv_lhs => rw [← withDensityᵥ_rnDerivComplex μ]
    exact (withDensityᵥ_smul' (rnDerivComplex μ) c).symm
  rw [integral_mul_rnDerivComplex, hsmul,
    integral_mul_withDensityᵥ ((integrable_rnDerivComplex μ).smul c), ← integral_const_mul]
  congr 1 with x; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma dirac_eq_withDensityᵥ (x : α) (c : ℂ) :
    (VectorMeasure.dirac x c : ComplexMeasure α) = (Measure.dirac x).withDensityᵥ (fun _ ↦ c) := by
  ext s hs
  by_cases hx : x ∈ s
  · simp [VectorMeasure.dirac_apply_of_mem hs hx, withDensityᵥ_apply (integrable_const c) hs, hx]
  · have hzero : (Measure.dirac x) s = 0 := by
      rw [Measure.dirac_apply' x hs, Set.indicator_of_notMem hx]
    rw [VectorMeasure.dirac_apply_of_notMem hx,
      withDensityᵥ_apply (integrable_const c) hs, setIntegral_measure_zero _ hzero]

private lemma integrable_indicator_mul {β : Type*} [MeasurableSpace β] {m : Measure α}
    {s : Set β} (hs : MeasurableSet s) {g : α → β} (hg : Measurable g) {k : α → ℂ}
    (hk : Integrable k m) :
    Integrable (fun p ↦ s.indicator (fun _ ↦ (1 : ℂ)) (g p) * k p) m :=
  hk.norm.mono' (((measurable_const.indicator hs).comp hg).aestronglyMeasurable.mul hk.1)
    (ae_of_all _ fun p ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
        (by by_cases h : g p ∈ s <;> simp [h]))

end RadonNikodym

section FourierStieltjesGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Fourier-Stieltjes transform $\hat\mu(\chi) = \int_G \overline{\chi(x)}\,d\mu(x)$ of a
complex Borel measure $\mu$ on a commutative topological group $G$, evaluated at
$\chi \in \widehat{G}$. -/
@[expose]
def fourierStieltjes (μ : ComplexMeasure G) (χ : PontryaginDual G) : ℂ :=
  ∫ x, star (χ x : ℂ) * rnDerivComplex μ x ∂μ.variation

/-- Definitional formula for `fourierStieltjes`. -/
theorem fourierStieltjes_def (μ : ComplexMeasure G) (χ : PontryaginDual G) :
    fourierStieltjes μ χ = ∫ x, star (χ x : ℂ) * rnDerivComplex μ x ∂μ.variation := rfl

@[simp]
theorem fourierStieltjes_zero (χ : PontryaginDual G) :
    fourierStieltjes (0 : ComplexMeasure G) χ = 0 := by simp [fourierStieltjes, variation_zero]

/-- The Fourier-Stieltjes transform is bounded in norm by the total variation $|\mu|(G)$. -/
theorem norm_fourierStieltjes_le (μ : ComplexMeasure G) (χ : PontryaginDual G) :
    ‖fourierStieltjes μ χ‖ ≤ μ.variation.real Set.univ :=
  norm_integral_unit_mul_rnDerivComplex_le μ fun x ↦ by simp [Circle.norm_coe]

/-- Fourier-Stieltjes transform of a complex measure given by an integrable density
$f \in L^1(m)$. -/
theorem fourierStieltjes_withDensityᵥ {m : Measure G} {f : G → ℂ} (hf : Integrable f m)
    (χ : PontryaginDual G) :
    fourierStieltjes (m.withDensityᵥ f) χ = ∫ x, star (χ x : ℂ) * f x ∂m := by
  rw [fourierStieltjes_def, integral_mul_rnDerivComplex, integral_mul_withDensityᵥ hf]

/-- Fourier-Stieltjes transform of a complex Dirac measure $\delta_{g, c}$. -/
theorem fourierStieltjes_dirac [BorelSpace G] (g : G) (c : ℂ) (χ : PontryaginDual G) :
    fourierStieltjes (VectorMeasure.dirac g c) χ = c * star (χ g : ℂ) := by
  rw [dirac_eq_withDensityᵥ, fourierStieltjes_withDensityᵥ (integrable_const c) χ]
  have hstr : StronglyMeasurable (fun x : G ↦ star (χ x : ℂ) * c) :=
    (Continuous.mul (by fun_prop) continuous_const).stronglyMeasurable
  rw [integral_dirac' _ g hstr, mul_comm]

/-- Additivity of the Fourier-Stieltjes transform on `ComplexMeasure G`. -/
theorem fourierStieltjes_add [BorelSpace G] (μ ν : ComplexMeasure G) (χ : PontryaginDual G) :
    fourierStieltjes (μ + ν) χ = fourierStieltjes μ χ + fourierStieltjes ν χ :=
  integral_unit_mul_rnDerivComplex_add μ ν (by fun_prop) fun x ↦ by simp [Circle.norm_coe]

/-- Complex linearity of the Fourier-Stieltjes transform under scalar multiplication. -/
theorem fourierStieltjes_smul (c : ℂ) (μ : ComplexMeasure G) (χ : PontryaginDual G) :
    fourierStieltjes (c • μ) χ = c * fourierStieltjes μ χ :=
  integral_mul_rnDerivComplex_smul c μ _

end FourierStieltjesGroup

section AddFourierStieltjesGroup

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Fourier-Stieltjes transform
$\hat\mu(\chi) = \int_G \overline{\chi(x)}\,d\mu(x)$ of a complex Borel measure $\mu$ on an
additive commutative topological group $G$, evaluated at
$\chi \in \widehat{\mathrm{Multiplicative}(G)}$. -/
@[expose]
def addFourierStieltjes (μ : ComplexMeasure G) (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  ∫ x, star (χ (Multiplicative.ofAdd x) : ℂ) * rnDerivComplex μ x ∂μ.variation

/-- Definitional formula for `addFourierStieltjes`. -/
theorem addFourierStieltjes_def (μ : ComplexMeasure G) (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes μ χ =
      ∫ x, star (χ (Multiplicative.ofAdd x) : ℂ) * rnDerivComplex μ x ∂μ.variation := rfl

@[simp]
theorem addFourierStieltjes_zero (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes (0 : ComplexMeasure G) χ = 0 := by
  simp [addFourierStieltjes, variation_zero]

/-- Additive Fourier-Stieltjes transform of a complex measure with an integrable density. -/
theorem addFourierStieltjes_withDensityᵥ {m : Measure G} {f : G → ℂ} (hf : Integrable f m)
    (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes (m.withDensityᵥ f) χ =
      ∫ x, star (χ (Multiplicative.ofAdd x) : ℂ) * f x ∂m := by
  rw [addFourierStieltjes_def, integral_mul_rnDerivComplex, integral_mul_withDensityᵥ hf]

/-- Additive Fourier-Stieltjes transform of a complex Dirac measure $\delta_{g, c}$. -/
theorem addFourierStieltjes_dirac [BorelSpace G] (g : G) (c : ℂ)
    (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes (VectorMeasure.dirac g c) χ =
      c * star (χ (Multiplicative.ofAdd g) : ℂ) := by
  rw [dirac_eq_withDensityᵥ, addFourierStieltjes_withDensityᵥ (integrable_const c) χ]
  have hcont : Continuous (fun x : G ↦ star (χ (Multiplicative.ofAdd x) : ℂ) * c) :=
    (Continuous.mul
      (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).star continuous_const)
  rw [integral_dirac' _ g hcont.stronglyMeasurable, mul_comm]

end AddFourierStieltjesGroup

section EuclidFourierStieltjes

variable {d : ℕ}

/-- The Euclidean Fourier-Stieltjes transform
$\hat\mu(y) = \int_{\mathbb{R}^d} e^{-2\pi i \langle x, y \rangle}\,d\mu(x)$ of a complex
Borel measure $\mu$ on $\mathbb{R}^d$. -/
@[expose]
def euclidFourierStieltjes (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, (Real.fourierChar (-⟪x, y⟫) : ℂ) * rnDerivComplex μ x ∂μ.variation

/-- Definitional formula for `euclidFourierStieltjes`. -/
theorem euclidFourierStieltjes_def (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes μ y =
      ∫ x, (Real.fourierChar (-⟪x, y⟫) : ℂ) * rnDerivComplex μ x ∂μ.variation := rfl

@[simp]
theorem euclidFourierStieltjes_zero (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (0 : ComplexMeasure (EuclideanSpace ℝ (Fin d))) y = 0 := by
  simp [euclidFourierStieltjes, variation_zero]

/-- The Euclidean Fourier-Stieltjes transform is bounded in norm by the total variation
$|\mu|(\mathbb{R}^d)$. -/
theorem norm_euclidFourierStieltjes_le (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖euclidFourierStieltjes μ y‖ ≤ μ.variation.real Set.univ :=
  norm_integral_unit_mul_rnDerivComplex_le μ fun _ ↦ Circle.norm_coe _

/-- Euclidean Fourier-Stieltjes transform of a complex measure with an integrable density with
respect to an arbitrary Borel measure $m$. -/
theorem euclidFourierStieltjes_withDensityᵥ_measure
    {m : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f m) (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (m.withDensityᵥ f) y =
      ∫ x, (Real.fourierChar (-⟪x, y⟫) : ℂ) * f x ∂m := by
  rw [euclidFourierStieltjes_def, integral_mul_rnDerivComplex, integral_mul_withDensityᵥ hf]

/-- For $f \in L^1(\mathbb{R}^d)$, the Euclidean Fourier-Stieltjes transform of $f\,dx$ agrees
with the Fourier transform $\mathcal{F} f$. -/
theorem euclidFourierStieltjes_withDensityᵥ {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f) (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (volume.withDensityᵥ f) y = 𝓕 f y := by
  rw [euclidFourierStieltjes_withDensityᵥ_measure hf y, Real.fourier_eq]; rfl

/-- Euclidean Fourier-Stieltjes transform of a complex Dirac measure $\delta_{x, c}$. -/
theorem euclidFourierStieltjes_dirac (x : EuclideanSpace ℝ (Fin d)) (c : ℂ)
    (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (VectorMeasure.dirac x c) y =
      c * (Real.fourierChar (-⟪x, y⟫) : ℂ) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      (Real.fourierChar (-⟪z, y⟫) : ℂ) * c) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (Continuous.neg (continuous_id.inner continuous_const)))).mul continuous_const
  rw [dirac_eq_withDensityᵥ, euclidFourierStieltjes_withDensityᵥ_measure (integrable_const c) y,
    integral_dirac' (fun z : EuclideanSpace ℝ (Fin d) ↦
      (Real.fourierChar (-⟪z, y⟫) : ℂ) * c) x hcont.stronglyMeasurable, mul_comm]

/-- Additivity of the Euclidean Fourier-Stieltjes transform. -/
theorem euclidFourierStieltjes_add (μ ν : ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (μ + ν) y =
      euclidFourierStieltjes μ y + euclidFourierStieltjes ν y :=
  integral_unit_mul_rnDerivComplex_add μ ν (by fun_prop) fun _ ↦ Circle.norm_coe _

/-- Complex linearity of the Euclidean Fourier-Stieltjes transform under scalar multiplication. -/
theorem euclidFourierStieltjes_smul (c : ℂ) (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (c • μ) y = c * euclidFourierStieltjes μ y :=
  integral_mul_rnDerivComplex_smul c μ _

/-- Continuity of the Euclidean Fourier-Stieltjes transform $\hat\mu : \mathbb{R}^d \to \mathbb{C}$
for every complex Borel measure $\mu$. -/
theorem continuous_euclidFourierStieltjes (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    Continuous (euclidFourierStieltjes μ) := by
  refine MeasureTheory.continuous_of_dominated (μ := μ.variation)
    (bound := fun x ↦ ‖rnDerivComplex μ x‖) ?_ ?_ (integrable_rnDerivComplex μ).norm ?_
  · exact fun y ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (integrable_rnDerivComplex μ).aestronglyMeasurable
  · exact fun y ↦ ae_of_all _ fun x ↦ by simp [Circle.norm_coe]
  · exact ae_of_all _ fun x ↦ (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (Continuous.neg (continuous_const.inner continuous_id)))).mul continuous_const

end EuclidFourierStieltjes

section ConjReflect

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- The conjugate-reflection involution $\tilde\mu(E) = \overline{\mu(-E)}$ on complex measures
over an additive commutative group. -/
@[expose]
def conjReflect (μ : ComplexMeasure G) : ComplexMeasure G :=
  (μ.variation.map Neg.neg).withDensityᵥ (fun x ↦ star (rnDerivComplex μ (-x)))

/-- Definitional formula for `conjReflect`. -/
theorem conjReflect_def (μ : ComplexMeasure G) :
    conjReflect μ =
      (μ.variation.map Neg.neg).withDensityᵥ (fun x ↦ star (rnDerivComplex μ (-x))) := rfl

private lemma integrable_conjReflect_density [MeasurableNeg G] (μ : ComplexMeasure G) :
    Integrable (fun x ↦ star (rnDerivComplex μ (-x))) (μ.variation.map Neg.neg) := by
  change Integrable (fun x ↦ star (rnDerivComplex μ (-x))) (μ.variation.map (MeasurableEquiv.neg G))
  rw [(MeasurableEquiv.neg G).measurableEmbedding.integrable_map_iff]
  have hstar : Integrable (fun x ↦ star (rnDerivComplex μ x)) μ.variation :=
    (integrable_rnDerivComplex μ).norm.mono'
      (continuous_star.comp_aestronglyMeasurable (integrable_rnDerivComplex μ).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp)
  simpa [Function.comp_def] using hstar

/-- Evaluation of `conjReflect μ` on a measurable set $s$: $\tilde\mu(s) = \overline{\mu(-s)}$. -/
theorem conjReflect_apply [MeasurableNeg G] (μ : ComplexMeasure G) {s : Set G}
    (hs : MeasurableSet s) : conjReflect μ s = star (μ (-s)) := by
  rw [conjReflect_def, withDensityᵥ_apply (integrable_conjReflect_density μ) hs]
  change ∫ x in s, star (rnDerivComplex μ (-x)) ∂(μ.variation.map (MeasurableEquiv.neg G)) = _
  rw [(MeasurableEquiv.neg G).measurableEmbedding.setIntegral_map]
  simp only [MeasurableEquiv.neg_apply, neg_neg]
  have hpre : (Neg.neg : G → G) ⁻¹' s = -s := rfl
  rw [hpre]; simp only [RCLike.star_def]
  rw [integral_conj, ← withDensityᵥ_apply (integrable_rnDerivComplex μ) hs.neg,
    withDensityᵥ_rnDerivComplex]

/-- Total variation measure of `conjReflect μ`. -/
theorem variation_conjReflect [MeasurableNeg G] (μ : ComplexMeasure G) :
    (conjReflect μ).variation = μ.variation.map Neg.neg := by
  rw [conjReflect_def, Measure.variation_withDensityᵥ (integrable_conjReflect_density μ)]
  have hae : (fun x ↦ ‖star (rnDerivComplex μ (-x))‖ₑ) =ᵐ[μ.variation.map Neg.neg] 1 := by
    change (fun x ↦ ‖star (rnDerivComplex μ (-x))‖ₑ) =ᵐ[μ.variation.map (MeasurableEquiv.neg G)] 1
    rw [Filter.EventuallyEq, (MeasurableEquiv.neg G).measurableEmbedding.ae_map_iff]
    filter_upwards [ae_enorm_rnDerivComplex_eq_one μ] with x hx; simpa using hx
  rw [withDensity_congr_ae hae, withDensity_one]

/-- Conjugate-reflection preserves total variation on `Set.univ`. -/
theorem variation_conjReflect_univ [MeasurableNeg G] (μ : ComplexMeasure G) :
    (conjReflect μ).variation Set.univ = μ.variation Set.univ := by
  rw [variation_conjReflect, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ]

/-- Conjugate-reflection preserves real total variation on `Set.univ`. -/
theorem variation_real_conjReflect_univ [MeasurableNeg G] (μ : ComplexMeasure G) :
    (conjReflect μ).variation.real Set.univ = μ.variation.real Set.univ := by
  simp [measureReal_def, variation_conjReflect_univ]

/-- Conjugate-reflection conjugates the Fourier-Stieltjes transform on an additive commutative
topological group. -/
theorem fourierStieltjes_conjReflect [TopologicalSpace G] [IsTopologicalAddGroup G]
    [BorelSpace G] (μ : ComplexMeasure G) (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes (conjReflect μ) χ = star (addFourierStieltjes μ χ) := by
  rw [conjReflect_def, addFourierStieltjes_withDensityᵥ (integrable_conjReflect_density μ) χ,
    addFourierStieltjes_def]
  change ∫ x, star (χ (Multiplicative.ofAdd x) : ℂ) * star (rnDerivComplex μ (-x))
    ∂(μ.variation.map (MeasurableEquiv.neg G)) = _
  rw [(MeasurableEquiv.neg G).measurableEmbedding.integral_map]
  have h_integrand :
      (fun x : G ↦ star (χ (Multiplicative.ofAdd ((MeasurableEquiv.neg G) x)) : ℂ) *
        star (rnDerivComplex μ (-(MeasurableEquiv.neg G) x))) =
      fun x : G ↦ starRingEnd ℂ
        (star (χ (Multiplicative.ofAdd x) : ℂ) * rnDerivComplex μ x) := by
    ext x; simp only [MeasurableEquiv.neg_apply, neg_neg, ofAdd_neg, map_inv]
    calc star (((χ (Multiplicative.ofAdd x))⁻¹ : Circle) : ℂ) * star (rnDerivComplex μ x)
        = star (star (χ (Multiplicative.ofAdd x) : ℂ)) * star (rnDerivComplex μ x) := by
          rw [Circle.coe_inv_eq_conj, RCLike.star_def]
      _ = star (star (χ (Multiplicative.ofAdd x) : ℂ) * rnDerivComplex μ x) :=
          (star_mul' _ _).symm
      _ = starRingEnd ℂ (star (χ (Multiplicative.ofAdd x) : ℂ) * rnDerivComplex μ x) := by
          rw [RCLike.star_def]
  rw [h_integrand]
  change ∫ x, starRingEnd ℂ _ ∂μ.variation = starRingEnd ℂ (∫ x, _ ∂μ.variation)
  exact integral_conj

/-- Conjugate-reflection conjugates the Euclidean Fourier-Stieltjes transform:
$\widehat{\tilde\mu}(y) = \overline{\hat\mu(y)}$. -/
theorem euclidFourierStieltjes_conjReflect {d : ℕ}
    (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (conjReflect μ) y = star (euclidFourierStieltjes μ y) := by
  rw [conjReflect_def,
    euclidFourierStieltjes_withDensityᵥ_measure (integrable_conjReflect_density μ) y,
    euclidFourierStieltjes_def]
  change ∫ x, (Real.fourierChar (-⟪x, y⟫) : ℂ) * star (rnDerivComplex μ (-x))
    ∂(μ.variation.map (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)))) = _
  rw [(MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding.integral_map]
  have h_integrand :
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.fourierChar (-⟪(MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))) x, y⟫) : ℂ) *
          star (rnDerivComplex μ (-(MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))) x))) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        starRingEnd ℂ ((Real.fourierChar (-⟪x, y⟫) : ℂ) * rnDerivComplex μ x) := by
    ext x; simp only [MeasurableEquiv.neg_apply, inner_neg_left, neg_neg]
    rw [map_mul, ← RCLike.star_def, Circle.star_addChar (-⟪x, y⟫), neg_neg]
  rw [h_integrand]
  change ∫ x, starRingEnd ℂ _ ∂μ.variation = starRingEnd ℂ (∫ x, _ ∂μ.variation)
  exact integral_conj

end ConjReflect

section ConvolutionDef

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- Convolution $\mu * \nu$ of two finite-variation complex Borel measures on a commutative
measurable group, defined as the pushforward under addition of
$(d\mu/d|\mu| \otimes d\nu/d|\nu|)\,(|\mu| \times |\nu|)$. -/
@[expose]
def conv (μ ν : ComplexMeasure G) : ComplexMeasure G :=
  ((μ.variation.prod ν.variation).withDensityᵥ
    (fun p : G × G ↦ rnDerivComplex μ p.1 * rnDerivComplex ν p.2)).map (fun p : G × G ↦ p.1 + p.2)

/-- Definitional formula for `conv`. -/
theorem conv_def (μ ν : ComplexMeasure G) :
    conv μ ν =
      ((μ.variation.prod ν.variation).withDensityᵥ
        (fun p : G × G ↦ rnDerivComplex μ p.1 * rnDerivComplex ν p.2)).map
        (fun p : G × G ↦ p.1 + p.2) := rfl

end ConvolutionDef

section Convolution

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]
  [SecondCountableTopology G] in
private lemma integrable_rnDerivComplex_prod (μ ν : ComplexMeasure G) :
    Integrable (fun p : G × G ↦ rnDerivComplex μ p.1 * rnDerivComplex ν p.2)
      (μ.variation.prod ν.variation) :=
  ((integrable_rnDerivComplex μ).norm.mul_prod (integrable_rnDerivComplex ν).norm).mono'
    ((integrable_rnDerivComplex μ).aestronglyMeasurable.comp_fst.mul
      (integrable_rnDerivComplex ν).aestronglyMeasurable.comp_snd)
    (ae_of_all _ fun p ↦ by simp)

/-- Extended-nonnegative submultiplicativity of total variation under convolution:
$|\mu * \nu|(G) \le |\mu|(G)\,|\nu|(G)$. -/
theorem variation_conv_univ_le (μ ν : ComplexMeasure G) :
    (conv μ ν).variation Set.univ ≤ μ.variation Set.univ * ν.variation Set.univ := by
  let ρ := (μ.variation.prod ν.variation).withDensityᵥ
    (fun p : G × G ↦ rnDerivComplex μ p.1 * rnDerivComplex ν p.2)
  have hmap : (conv μ ν).variation Set.univ ≤ ρ.variation Set.univ :=
    (VectorMeasure.variation_map_le Set.univ).trans_eq
      (by rw [Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ])
  have hae1 : ∀ᵐ p ∂(μ.variation.prod ν.variation), ‖rnDerivComplex μ p.1‖ₑ = 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_enorm_rnDerivComplex_eq_one μ)
  have hae2 : ∀ᵐ p ∂(μ.variation.prod ν.variation), ‖rnDerivComplex ν p.2‖ₑ = 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_enorm_rnDerivComplex_eq_one ν)
  have heq : (fun p : G × G ↦ ‖rnDerivComplex μ p.1 * rnDerivComplex ν p.2‖ₑ) =ᵐ[
      μ.variation.prod ν.variation] 1 := by
    filter_upwards [hae1, hae2] with p hp1 hp2; simp [hp1, hp2]
  refine hmap.trans ?_
  rw [Measure.variation_withDensityᵥ (integrable_rnDerivComplex_prod μ ν),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_congr_ae heq,
    Pi.one_def, lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, one_mul]

/-- Submultiplicativity of real total variation under convolution:
$|\mu * \nu|(G) \le |\mu|(G)\,|\nu|(G)$. -/
theorem variation_conv_le (μ ν : ComplexMeasure G) :
    (conv μ ν).variation.real Set.univ ≤ μ.variation.real Set.univ * ν.variation.real Set.univ := by
  simp only [measureReal_def]; rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (variation_conv_univ_le μ ν)

private lemma integral_conv_of_bounded (μ ν : ComplexMeasure G) {φ : G → ℂ}
    (hφ_meas : Measurable φ) (C : ℝ) (hφ_bound : ∀ z, ‖φ z‖ ≤ C) :
    ∫ z, φ z * rnDerivComplex (conv μ ν) z ∂(conv μ ν).variation =
      ∫ x, ∫ y, φ (x + y) * (rnDerivComplex μ x * rnDerivComplex ν y)
        ∂ν.variation ∂μ.variation := by
  let ρ := (μ.variation.prod ν.variation).withDensityᵥ
    (fun p : G × G ↦ rnDerivComplex μ p.1 * rnDerivComplex ν p.2)
  have hφ_int2 : ρ.Integrable (φ ∘ fun p : G × G ↦ p.1 + p.2) :=
    Integrable.of_bound (hφ_meas.comp measurable_add).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hφ_bound _)
  have hint_prod :
      Integrable (fun p : G × G ↦ φ (p.1 + p.2) * (rnDerivComplex μ p.1 * rnDerivComplex ν p.2))
        (μ.variation.prod ν.variation) :=
    ((integrable_rnDerivComplex_prod μ ν).norm.const_mul (max C 0)).mono'
      ((hφ_meas.comp measurable_add).aestronglyMeasurable.mul
        (integrable_rnDerivComplex_prod μ ν).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hφ_bound _).trans (le_max_left C 0)) (norm_nonneg _))
  rw [integral_mul_rnDerivComplex, conv_def,
    VectorMeasure.integral_map measurable_add hφ_meas.aestronglyMeasurable hφ_int2,
    integral_mul_withDensityᵥ (integrable_rnDerivComplex_prod μ ν), integral_prod _ hint_prod]

/-- Set-evaluation formula for `conv μ ν` on a measurable set $s$. -/
theorem conv_apply (μ ν : ComplexMeasure G) {s : Set G} (hs : MeasurableSet s) :
    conv μ ν s =
      ∫ x, ∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) *
        (rnDerivComplex μ x * rnDerivComplex ν y) ∂ν.variation ∂μ.variation := by
  have hlhs : conv μ ν s =
      ∫ z, s.indicator (fun _ ↦ (1 : ℂ)) z * rnDerivComplex (conv μ ν) z ∂(conv μ ν).variation := by
    have h1 : conv μ ν s = ∫ z in s, rnDerivComplex (conv μ ν) z ∂(conv μ ν).variation := by
      conv_lhs => rw [← withDensityᵥ_rnDerivComplex (conv μ ν)]
      rw [withDensityᵥ_apply (integrable_rnDerivComplex (conv μ ν)) hs]
    rw [h1, ← integral_indicator hs]; congr 1 with z; by_cases hz : z ∈ s <;> simp [hz]
  rw [hlhs]
  exact integral_conv_of_bounded μ ν (measurable_const.indicator hs) 1 fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]

/-- Commutativity of convolution: $\mu * \nu = \nu * \mu$. -/
theorem conv_comm (μ ν : ComplexMeasure G) : conv μ ν = conv ν μ := by
  ext s hs; rw [conv_apply μ ν hs, conv_apply ν μ hs]
  rw [integral_integral_swap (integrable_indicator_mul hs measurable_add
    (integrable_rnDerivComplex_prod μ ν))]
  congr 1 with y; congr 1 with x
  rw [add_comm x y, mul_comm (rnDerivComplex μ x) (rnDerivComplex ν y)]

/-- Convolution of two Dirac measures: $\delta_{x, a} * \delta_{y, b} = \delta_{x + y, a b}$. -/
theorem conv_dirac_dirac (x y : G) (a b : ℂ) :
    conv (VectorMeasure.dirac x a) (VectorMeasure.dirac y b) =
      VectorMeasure.dirac (x + y) (a * b) := by
  ext s hs; rw [conv_apply _ _ hs]
  have hdir (u : G) (c : ℂ) (g : G → ℂ) (hg : Measurable g) :
      ∫ v, g v * rnDerivComplex (VectorMeasure.dirac u c) v
        ∂(VectorMeasure.dirac u c).variation = g u * c := by
    rw [integral_mul_rnDerivComplex, dirac_eq_withDensityᵥ,
      integral_mul_withDensityᵥ (integrable_const c),
      integral_dirac' (fun v ↦ g v * c) u (hg.mul measurable_const).stronglyMeasurable]
  have h_inner (u : G) :
      ∫ v, s.indicator (fun _ ↦ (1 : ℂ)) (u + v) *
        (rnDerivComplex (VectorMeasure.dirac x a) u *
          rnDerivComplex (VectorMeasure.dirac y b) v)
        ∂(VectorMeasure.dirac y b).variation =
      (s.indicator (fun _ ↦ (1 : ℂ)) (u + y) * b) *
        rnDerivComplex (VectorMeasure.dirac x a) u := by
    have hm1 : Measurable (fun v : G ↦ s.indicator (fun _ ↦ (1 : ℂ)) (u + v) *
        rnDerivComplex (VectorMeasure.dirac x a) u) :=
      ((measurable_const.indicator hs).comp (Measurable.add measurable_const measurable_id)).mul
        measurable_const
    rw [show (fun v ↦ s.indicator (fun _ ↦ (1 : ℂ)) (u + v) *
        (rnDerivComplex (VectorMeasure.dirac x a) u * rnDerivComplex (VectorMeasure.dirac y b) v)) =
        fun v ↦ (s.indicator (fun _ ↦ (1 : ℂ)) (u + v) *
          rnDerivComplex (VectorMeasure.dirac x a) u) *
          rnDerivComplex (VectorMeasure.dirac y b) v by ext v; ring, hdir y b _ hm1]
    ring
  simp_rw [h_inner]
  have hm2 : Measurable (fun u : G ↦ s.indicator (fun _ ↦ (1 : ℂ)) (u + y) * b) :=
    ((measurable_const.indicator hs).comp (Measurable.add measurable_id measurable_const)).mul
      measurable_const
  rw [hdir x a _ hm2]
  by_cases hxy : x + y ∈ s
  · simp [VectorMeasure.dirac_apply_of_mem, hs, hxy, mul_comm]
  · simp [VectorMeasure.dirac_apply_of_notMem, hxy]

/-- Left unit identity for convolution: $\delta_{0, 1} * \mu = \mu$. -/
theorem conv_dirac_left (μ : ComplexMeasure G) :
    conv (VectorMeasure.dirac 0 1) μ = μ := by
  ext s hs; rw [conv_apply _ _ hs]
  rw [show (fun x ↦ ∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) *
        (rnDerivComplex (VectorMeasure.dirac 0 1) x * rnDerivComplex μ y) ∂μ.variation) =
      fun x ↦ (∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) * rnDerivComplex μ y ∂μ.variation) *
        rnDerivComplex (VectorMeasure.dirac 0 1) x by
      ext x; rw [← integral_mul_const]; congr 1 with y; ring,
    integral_mul_rnDerivComplex, dirac_eq_withDensityᵥ,
    integral_mul_withDensityᵥ (integrable_const (1 : ℂ))]
  let d₀ : G → ℂ := (integrable_rnDerivComplex μ).1.mk (rnDerivComplex μ)
  have hd₀_ae : rnDerivComplex μ =ᵐ[μ.variation] d₀ := (integrable_rnDerivComplex μ).1.ae_eq_mk
  have h_str : StronglyMeasurable
      (fun x : G ↦ (∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) * d₀ y ∂μ.variation) * (1 : ℂ)) := by
    have h_joint : StronglyMeasurable (Function.uncurry fun x y : G ↦
        s.indicator (fun _ ↦ (1 : ℂ)) (x + y) * d₀ y) :=
      ((measurable_const.indicator hs).comp measurable_add).stronglyMeasurable.mul
        ((integrable_rnDerivComplex μ).1.stronglyMeasurable_mk.comp_measurable measurable_snd)
    exact (h_joint.integral_prod_right (ν := μ.variation)).mul
      (stronglyMeasurable_const (b := (1 : ℂ)))
  have h_dir :
      ∫ x : G, (∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) * d₀ y ∂μ.variation) * (1 : ℂ)
        ∂Measure.dirac (0 : G) =
      (∫ y, s.indicator (fun _ ↦ (1 : ℂ)) ((0 : G) + y) * d₀ y ∂μ.variation) * (1 : ℂ) :=
    @integral_dirac' G ℂ _ _ _ _ _ (0 : G) h_str
  rw [show (fun x : G ↦ (∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) * rnDerivComplex μ y
      ∂μ.variation) * (1 : ℂ)) =
      fun x : G ↦ (∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (x + y) * d₀ y ∂μ.variation) * (1 : ℂ) by
    ext x; exact congr_arg (· * (1 : ℂ))
      (integral_congr_ae (hd₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])), h_dir, mul_one]
  simp only [zero_add]
  have h_eq0 : (fun y ↦ s.indicator (fun _ ↦ (1 : ℂ)) y * d₀ y) =ᵐ[μ.variation]
      s.indicator (rnDerivComplex μ) := by
    filter_upwards [hd₀_ae] with y hy; by_cases hys : y ∈ s <;> simp [hys, hy]
  rw [integral_congr_ae h_eq0, integral_indicator hs]
  conv_rhs => rw [← withDensityᵥ_rnDerivComplex μ]
  rw [withDensityᵥ_apply (integrable_rnDerivComplex μ) hs]

/-- Right unit identity for convolution: $\mu * \delta_{0, 1} = \mu$. -/
theorem conv_dirac_right (μ : ComplexMeasure G) :
    conv μ (VectorMeasure.dirac 0 1) = μ := by rw [conv_comm, conv_dirac_left]

/-- Multiplicativity of the Fourier-Stieltjes transform under convolution:
$\widehat{\mu * \nu}(\chi) = \hat\mu(\chi)\,\hat\nu(\chi)$. -/
theorem fourierStieltjes_conv (μ ν : ComplexMeasure G)
    (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes (conv μ ν) χ =
      addFourierStieltjes μ χ * addFourierStieltjes ν χ := by
  have hcont : Continuous (fun x : G ↦ star (χ (Multiplicative.ofAdd x) : ℂ)) :=
    (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).star
  rw [addFourierStieltjes_def, addFourierStieltjes_def, addFourierStieltjes_def,
    integral_conv_of_bounded μ ν hcont.measurable 1 (fun x ↦ by simp [Circle.norm_coe]),
    show (fun x ↦ ∫ y, star (χ (Multiplicative.ofAdd (x + y)) : ℂ) *
        (rnDerivComplex μ x * rnDerivComplex ν y) ∂ν.variation) =
      fun x ↦ (star (χ (Multiplicative.ofAdd x) : ℂ) * rnDerivComplex μ x) *
        ∫ y, star (χ (Multiplicative.ofAdd y) : ℂ) * rnDerivComplex ν y ∂ν.variation by
      ext x; rw [← integral_const_mul]; congr 1 with y
      simp only [ofAdd_add, map_mul, Circle.coe_mul, star_mul']; ring,
    integral_mul_const]

/-- Multiplicativity of the Euclidean Fourier-Stieltjes transform under convolution:
$\widehat{\mu * \nu}(y) = \hat\mu(y)\,\hat\nu(y)$. -/
theorem euclidFourierStieltjes_conv {d : ℕ}
    (μ ν : ComplexMeasure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (conv μ ν) y =
      euclidFourierStieltjes μ y * euclidFourierStieltjes ν y := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (Real.fourierChar (-⟪x, y⟫) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (Continuous.neg (continuous_id.inner continuous_const)))
  rw [euclidFourierStieltjes_def, euclidFourierStieltjes_def, euclidFourierStieltjes_def,
    integral_conv_of_bounded μ ν hcont.measurable 1 (fun x ↦ by simp [Circle.norm_coe]),
    show (fun x ↦ ∫ z, (Real.fourierChar (-⟪x + z, y⟫) : ℂ) *
        (rnDerivComplex μ x * rnDerivComplex ν z) ∂ν.variation) =
      fun x ↦ ((Real.fourierChar (-⟪x, y⟫) : ℂ) * rnDerivComplex μ x) *
        ∫ z, (Real.fourierChar (-⟪z, y⟫) : ℂ) * rnDerivComplex ν z ∂ν.variation by
      ext x; rw [← integral_const_mul]; congr 1 with z
      rw [inner_add_left, neg_add, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]; ring,
    integral_mul_const]

/-- Convolution of an $L^1(\mathbb{R}^d)$ density measure with any complex Borel measure is
again given by an $L^1(\mathbb{R}^d)$ density. -/
theorem exists_withDensityᵥ_conv_left {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f) (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable g ∧ conv (volume.withDensityᵥ f) μ = volume.withDensityᵥ g := by
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := hf.1.mk f
  have hf₀_int : Integrable f₀ := hf.congr hf.1.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.1.stronglyMeasurable_mk.measurable
  let H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p ↦ f₀ (p.1 - p.2) * rnDerivComplex μ p.2
  have hH_meas : AEStronglyMeasurable H (volume.prod μ.variation) :=
    (hf₀_meas.comp measurable_sub).aestronglyMeasurable.mul
      (integrable_rnDerivComplex μ).aestronglyMeasurable.comp_snd
  have hH_int : Integrable H (volume.prod μ.variation) := by
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hH_meas.eNorm]
    have h_inner : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫⁻ z, ‖H (z, y)‖ₑ ∂volume = ‖rnDerivComplex μ y‖ₑ * ∫⁻ z, ‖f₀ z‖ₑ ∂volume := fun y ↦ by
      simp only [H, eNorm_mul]; rw [lintegral_mul_const' _ _ eNorm_ne_top, mul_comm]
      exact congr_arg _ (lintegral_sub_right_eq_self (fun z ↦ ‖f₀ z‖ₑ) y)
    simp_rw [h_inner]; rw [lintegral_mul_const' _ _ hf₀_int.2.ne]
    exact ENNReal.mul_lt_top (integrable_rnDerivComplex μ).2 hf₀_int.2
  refine ⟨fun z ↦ ∫ y, H (z, y) ∂μ.variation, hH_int.integral_prod_left, ?_⟩
  rw [WithDensityᵥEq.congr_ae hf.1.ae_eq_mk]; ext s hs
  rw [conv_apply _ _ hs, withDensityᵥ_apply hH_int.integral_prod_left hs, ← integral_indicator hs]
  have h_swap1 := integrable_indicator_mul hs measurable_add
    (integrable_rnDerivComplex_prod (volume.withDensityᵥ f₀) μ)
  have h_swap2 := integrable_indicator_mul hs measurable_add
    ((hf₀_int.norm.mul_prod (integrable_rnDerivComplex μ).norm).mono'
      (hf₀_meas.aestronglyMeasurable.comp_fst.mul
        (integrable_rnDerivComplex μ).aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun p ↦ by simp))
  have h_lhs_sub :
      (∫ u, ∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (u + y) *
        (rnDerivComplex (volume.withDensityᵥ f₀) u * rnDerivComplex μ y)
        ∂μ.variation ∂(volume.withDensityᵥ f₀).variation) =
      ∫ u, ∫ y, s.indicator (fun _ ↦ (1 : ℂ)) (u + y) * (f₀ u * rnDerivComplex μ y)
        ∂μ.variation ∂volume := by
    rw [integral_integral_swap h_swap1]; conv_rhs => rw [integral_integral_swap h_swap2]
    congr 1 with y
    rw [show (fun u ↦ s.indicator (fun _ ↦ (1 : ℂ)) (u + y) *
          (rnDerivComplex (volume.withDensityᵥ f₀) u * rnDerivComplex μ y)) =
        fun u ↦ (s.indicator (fun _ ↦ (1 : ℂ)) (u + y) * rnDerivComplex μ y) *
          rnDerivComplex (volume.withDensityᵥ f₀) u by ext u; ring,
      show (fun u ↦ s.indicator (fun _ ↦ (1 : ℂ)) (u + y) * (f₀ u * rnDerivComplex μ y)) =
        fun u ↦ (s.indicator (fun _ ↦ (1 : ℂ)) (u + y) * rnDerivComplex μ y) * f₀ u by
        ext u; ring,
      integral_mul_rnDerivComplex, integral_mul_withDensityᵥ hf₀_int]
  have h_rhs_eq :
      ∫ z, s.indicator (fun w ↦ ∫ y, H (w, y) ∂μ.variation) z ∂volume =
        ∫ y, ∫ z, s.indicator (fun _ ↦ (1 : ℂ)) z * H (z, y) ∂volume ∂μ.variation := by
    rw [show (fun z ↦ s.indicator (fun w ↦ ∫ y, H (w, y) ∂μ.variation) z) =
        fun z ↦ ∫ y, s.indicator (fun _ ↦ (1 : ℂ)) z * H (z, y) ∂μ.variation by
      ext z; by_cases hz : z ∈ s <;> simp [hz],
      integral_integral_swap (integrable_indicator_mul hs measurable_fst hH_int)]
  rw [h_lhs_sub, integral_integral_swap h_swap2, h_rhs_eq]; congr 1 with y
  simpa [H, add_sub_cancel_right] using MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun z ↦ s.indicator (fun _ ↦ (1 : ℂ)) z * (f₀ (z - y) * rnDerivComplex μ y)) y

/-- Convolution of any complex Borel measure with an $L^1(\mathbb{R}^d)$ density measure is
again given by an $L^1(\mathbb{R}^d)$ density. -/
theorem exists_withDensityᵥ_conv_right {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f) (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d))) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable g ∧ conv μ (volume.withDensityᵥ f) = volume.withDensityᵥ g := by
  obtain ⟨g, hg_int, hg_eq⟩ := exists_withDensityᵥ_conv_left hf μ
  exact ⟨g, hg_int, by rw [conv_comm, hg_eq]⟩

end Convolution

section ConvIterDef

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- The $n$-fold convolution power $\mu^{*n}$ of a complex Borel measure $\mu$, with
$\mu^{*0} = \delta_{0, 1}$ and $\mu^{*(n + 1)} = \mu^{*n} * \mu$. -/
@[expose]
def convIter (μ : ComplexMeasure G) : ℕ → ComplexMeasure G
  | 0 => VectorMeasure.dirac 0 1
  | n + 1 => conv (convIter μ n) μ

@[simp]
theorem convIter_zero (μ : ComplexMeasure G) : convIter μ 0 = VectorMeasure.dirac 0 1 := rfl

@[simp]
theorem convIter_succ (μ : ComplexMeasure G) (n : ℕ) :
    convIter μ (n + 1) = conv (convIter μ n) μ := rfl

end ConvIterDef

section ConvIterProps

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- First convolution power equals the measure itself: $\mu^{*1} = \mu$. -/
theorem convIter_one (μ : ComplexMeasure G) : convIter μ 1 = μ := by
  rw [convIter_succ, convIter_zero, conv_dirac_left]

/-- Total variation bound for $n$-fold convolution powers:
$|\mu^{*n}|(G) \le |\mu|(G)^n$. -/
theorem variation_convIter_le (μ : ComplexMeasure G) (n : ℕ) :
    (convIter μ n).variation.real Set.univ ≤ (μ.variation.real Set.univ) ^ n := by
  induction n with
  | zero => simp [convIter_zero, VectorMeasure.variation_dirac, measureReal_def]
  | succ n ih =>
    rw [convIter_succ, pow_succ]
    exact (variation_conv_le (convIter μ n) μ).trans
      (mul_le_mul_of_nonneg_right ih measureReal_nonneg)

/-- Fourier-Stieltjes transform of an $n$-fold convolution power:
$\widehat{\mu^{*n}}(\chi) = \hat\mu(\chi)^n$. -/
theorem fourierStieltjes_convIter (μ : ComplexMeasure G) (n : ℕ)
    (χ : PontryaginDual (Multiplicative G)) :
    addFourierStieltjes (convIter μ n) χ = (addFourierStieltjes μ χ) ^ n := by
  induction n with
  | zero => rw [convIter_zero, addFourierStieltjes_dirac, pow_zero]; simp
  | succ n ih => rw [convIter_succ, fourierStieltjes_conv, ih, pow_succ]

/-- Euclidean Fourier-Stieltjes transform of an $n$-fold convolution power:
$\widehat{\mu^{*n}}(y) = \hat\mu(y)^n$. -/
theorem euclidFourierStieltjes_convIter {d : ℕ}
    (μ : ComplexMeasure (EuclideanSpace ℝ (Fin d))) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    euclidFourierStieltjes (convIter μ n) y = (euclidFourierStieltjes μ y) ^ n := by
  induction n with
  | zero => rw [convIter_zero, euclidFourierStieltjes_dirac, pow_zero]; simp
  | succ n ih => rw [convIter_succ, euclidFourierStieltjes_conv, ih, pow_succ]

/-- Every positive convolution power of an $L^1(\mathbb{R}^d)$ density measure is given by an
$L^1(\mathbb{R}^d)$ density. -/
theorem exists_withDensityᵥ_convIter_succ {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f) {n : ℕ} (hn : 0 < n) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable g ∧ convIter (volume.withDensityᵥ f) n = volume.withDensityᵥ g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [convIter_succ]
  exact exists_withDensityᵥ_conv_right hf (convIter (volume.withDensityᵥ f) k)

end ConvIterProps

end

end MeasureTheory.ComplexMeasure

end
