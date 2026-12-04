module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# F. and M. Riesz Theorem on the Unit Circle

This module establishes the Fourier-coefficient API, Fourier uniqueness, and the classical
F. and M. Riesz theorem for complex Borel measures on the unit circle `AddCircle (1 : ℝ)`,
proved strictly under standard Lean axioms via an elementary Herglotz–Poisson approximation
argument.

## Main declarations

* `MeasureTheory.ComplexMeasure.circleFourierCoeff`: the `n`-th Fourier coefficient
  `∫ᵛ x, fourier (-n) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]` of a complex Borel measure `μ`
  on `AddCircle (1 : ℝ)`.
* `MeasureTheory.ComplexMeasure.circleFourierCoeff_def`, `circleFourierCoeff_zero`,
  `circleFourierCoeff_add`, `circleFourierCoeff_neg`, `circleFourierCoeff_sub`,
  `circleFourierCoeff_smul`, `circleFourierCoeff_withDensityᵥ`,
  `circleFourierCoeff_haarAddCircle_withDensityᵥ`: algebraic and `withDensityᵥ` API.
* `MeasureTheory.ComplexMeasure.eq_zero_of_forall_circleFourierCoeff_eq_zero`,
  `MeasureTheory.ComplexMeasure.ext_circleFourierCoeff`: Fourier uniqueness for complex
  Borel measures on `AddCircle (1 : ℝ)`.
* `absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_nonneg` and
  `absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_lt_zero`: F. and M. Riesz
  theorem in both sign conventions.
* `variation_absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_nonneg` and
  `variation_absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_lt_zero`:
  total-variation corollaries `μ.variation ≪ AddCircle.haarAddCircle`.
-/

public section
open scoped Pointwise

noncomputable section

open scoped ENNReal NNReal Topology ComplexConjugate CompactlySupported
open MeasureTheory Filter Set

namespace MeasureTheory.ComplexMeasure

/-! ### Fourier coefficients of complex Borel measures on `AddCircle (1 : ℝ)` -/

/-- The `n`-th Fourier coefficient of a complex Borel measure `μ` on `AddCircle (1 : ℝ)`,
defined as `∫ᵛ x, fourier (-n) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]` so that
`(AddCircle.haarAddCircle.withDensityᵥ f).circleFourierCoeff n = fourierCoeff f n`. -/
def circleFourierCoeff (μ : ComplexMeasure (AddCircle (1 : ℝ))) (n : ℤ) : ℂ :=
  ∫ᵛ x, fourier (-n) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Defining formula for `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (μ : ComplexMeasure (AddCircle (1 : ℝ))) (n : ℤ) :
    μ.circleFourierCoeff n = ∫ᵛ x, fourier (-n) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rfl

/-! ### Private integration helpers for complex measures -/

private abbrev mulℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private lemma variation_le_re_im_totalVariation {X : Type*} [MeasurableSpace X]
    (μ : ComplexMeasure X) :
    μ.variation ≤ μ.re.totalVariation + μ.im.totalVariation := by
  refine MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_
  calc
    ‖μ s‖ₑ = ‖(μ.re s : ℂ) + (μ.im s : ℂ) * Complex.I‖ₑ := by
      congr 1; exact (Complex.re_add_im (μ s)).symm
    _ ≤ ‖(μ.re s : ℂ)‖ₑ + ‖(μ.im s : ℂ) * Complex.I‖ₑ := eNorm_add_le _ _
    _ = ‖μ.re s‖ₑ + ‖μ.im s‖ₑ := by
      simp [eNorm_eq_nnNorm, Complex.nnNorm_real]
    _ ≤ μ.re.totalVariation s + μ.im.totalVariation s :=
      add_le_add (MeasureTheory.SignedMeasure.eNorm_le_totalVariation μ.re s)
        (MeasureTheory.SignedMeasure.eNorm_le_totalVariation μ.im s)

private lemma isFiniteMeasure_variation {X : Type*} [MeasurableSpace X]
    (μ : ComplexMeasure X) : IsFiniteMeasure μ.variation :=
  isFiniteMeasure_of_le (μ.re.totalVariation + μ.im.totalVariation)
    (variation_le_re_im_totalVariation μ)

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    (m : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure m]
    {f : AddCircle (1 : ℝ) → E} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_of_continuous_circle (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (f : C(AddCircle (1 : ℝ), ℂ)) : μ.Integrable f := by
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  exact integrable_of_continuous μ.variation f.continuous

private lemma ae_mul_eq_of_ae_withDensityᵥ {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g f₁ f₂ : X → ℂ} (hg : Integrable g ν)
    (h : f₁ =ᵐ[(ν.withDensityᵥ g).variation] f₂) :
    (fun x ↦ f₁ x * g x) =ᵐ[ν] (fun x ↦ f₂ x * g x) := by
  rw [Measure.variation_withDensityᵥ hg] at h
  have h' := (ae_withDensity_iff' hg.aestronglyMeasurable.eNorm).mp h
  filter_upwards [h'] with x hx
  by_cases hgx : g x = 0
  · simp [hgx]
  · rw [hx (by simpa using hgx)]

private lemma lintegral_mul_eq_lintegral_variation_withDensityᵥ
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {g φ : X → ℂ}
    (hg : Integrable g ν) (hφ : AEStronglyMeasurable φ (ν.withDensityᵥ g).variation) :
    ∫⁻ x, ‖φ x * g x‖ₑ ∂ν = ∫⁻ x, ‖φ x‖ₑ ∂(ν.withDensityᵥ g).variation := by
  set φ' := hφ.mk φ
  have hφ'm : StronglyMeasurable φ' := hφ.stronglyMeasurable_mk
  have hmk := ae_mul_eq_of_ae_withDensityᵥ hg hφ.ae_eq_mk
  calc
    ∫⁻ x, ‖φ x * g x‖ₑ ∂ν = ∫⁻ x, ‖φ' x * g x‖ₑ ∂ν :=
      lintegral_congr_ae (hmk.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)
    _ = ∫⁻ x, ‖φ' x‖ₑ ∂(ν.withDensityᵥ g).variation := by
      rw [Measure.variation_withDensityᵥ hg,
        lintegral_withDensity_eq_lintegral_mul₀' hg.aestronglyMeasurable.eNorm
          hφ'm.eNorm.aemeasurable]
      exact lintegral_congr fun x ↦ by simp [eNorm_mul, mul_comm]
    _ = ∫⁻ x, ‖φ x‖ₑ ∂(ν.withDensityᵥ g).variation :=
      lintegral_congr_ae (hφ.ae_eq_mk.symm.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)

private lemma integrable_mul_of_withDensityᵥ {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g f : X → ℂ} (hg : Integrable g ν)
    (hf : (ν.withDensityᵥ g).Integrable f) :
    Integrable (fun x ↦ f x * g x) ν := by
  refine ⟨(hf.1.stronglyMeasurable_mk.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr
    (ae_mul_eq_of_ae_withDensityᵥ hg hf.1.ae_eq_mk).symm, ?_⟩
  rw [HasFiniteIntegral, lintegral_mul_eq_lintegral_variation_withDensityᵥ hg hf.1]
  exact hf.2

private lemma integral_mul_withDensityᵥ {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {g : X → ℂ} (hg : Integrable g ν)
    {f : X → ℂ} (hf : (ν.withDensityᵥ g).Integrable f) :
    ∫ᵛ x, f x ∂[mulℂ; ν.withDensityᵥ g] = ∫ x, f x * g x ∂ν := by
  set m : Measure X := (ν.withDensityᵥ g).variation
  refine Integrable.induction
    (P := fun f ↦ ∫ᵛ x, f x ∂[mulℂ; ν.withDensityᵥ g] = ∫ x, f x * g x ∂ν)
    ?_ ?_ ?_ ?_ hf
  · intro c s hs hms
    have : IsFiniteMeasure (m.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hms⟩
    have h1 : ∫ᵛ x, s.indicator (fun _ ↦ c) x ∂[mulℂ; ν.withDensityᵥ g] =
        c * ν.withDensityᵥ g s := by
      rw [VectorMeasure.integral_indicator hs, VectorMeasure.setIntegral_const]
      rfl
    rw [h1, withDensityᵥ_apply hg hs, ← integral_const_mul, ← integral_indicator hs]
    congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    rw [VectorMeasure.integral_add hf₁ hf₂, h₁, h₂,
      ← integral_add (integrable_mul_of_withDensityᵥ hg hf₁)
        (integrable_mul_of_withDensityᵥ hg hf₂)]
    congr 1; ext x; simp [add_mul]
  · have hL : Continuous (fun φ : Lp ℂ 1 m ↦ ∫ᵛ x, φ x ∂[mulℂ; ν.withDensityᵥ g]) :=
      VectorMeasure.continuous_integral
    have hR : Continuous (fun φ : Lp ℂ 1 m ↦ ∫ x, φ x * g x ∂ν) := by
      refine Metric.continuous_iff.mpr fun φ ε hε ↦ ⟨ε, hε, fun ψ hψ ↦ ?_⟩
      have hφ := integrable_mul_of_withDensityᵥ hg (L1.integrable_coeFn φ)
      have hψi := integrable_mul_of_withDensityᵥ hg (L1.integrable_coeFn ψ)
      rw [dist_eq_norm, ← integral_sub hψi hφ]
      have hsub_int : Integrable (fun x ↦ (ψ x - φ x) * g x) ν := by
        convert hψi.sub hφ using 1; ext x; simp [Pi.sub_apply, sub_mul]
      calc
        ‖∫ x, (ψ x * g x - φ x * g x) ∂ν‖
            ≤ ∫ x, ‖(ψ x - φ x) * g x‖ ∂ν := by
              simpa [sub_mul] using norm_integral_le_integral_norm
                (f := fun x ↦ (ψ x - φ x) * g x) (μ := ν)
        _ = (∫⁻ x, ‖(ψ x - φ x) * g x‖ₑ ∂ν).toReal := by
              rw [← ofReal_integral_norm_eq_lintegral_eNorm hsub_int,
                ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        _ = (∫⁻ x, ‖(ψ - φ) x‖ₑ ∂m).toReal := by
              congr 1
              calc
                ∫⁻ x, ‖(ψ x - φ x) * g x‖ₑ ∂ν = ∫⁻ x, ‖(ψ - φ) x * g x‖ₑ ∂ν :=
                  lintegral_congr_ae
                    ((ae_mul_eq_of_ae_withDensityᵥ hg (Lp.coeFn_sub ψ φ).symm).mono fun x hx ↦
                      congrArg (‖·‖ₑ) hx)
                _ = ∫⁻ x, ‖(ψ - φ) x‖ₑ ∂m :=
                  lintegral_mul_eq_lintegral_variation_withDensityᵥ hg
                    (Lp.aestronglyMeasurable (ψ - φ))
        _ = dist ψ φ := by
              rw [dist_eq_norm, Lp.norm_def,
                eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (ψ - φ))]
        _ < ε := hψ
    exact isClosed_eq hL hR
  · intro f₁ f₂ hEq _ h₁
    rw [← VectorMeasure.integral_congr_ae hEq, h₁]
    exact integral_congr_ae (ae_mul_eq_of_ae_withDensityᵥ hg hEq)

private lemma eq_four_withDensityᵥ {X : Type*} [MeasurableSpace X] (μ : ComplexMeasure X) :
    μ = μ.re.toJordanDecomposition.posPart.withDensityᵥ (fun _ ↦ (1 : ℂ))
      - μ.re.toJordanDecomposition.negPart.withDensityᵥ (fun _ ↦ (1 : ℂ))
      + μ.im.toJordanDecomposition.posPart.withDensityᵥ (fun _ ↦ Complex.I)
      - μ.im.toJordanDecomposition.negPart.withDensityᵥ (fun _ ↦ Complex.I) := by
  ext s hs
  have hre := μ.re.apply_eq_posPart_real_sub_negPart_real hs
  have him := μ.im.apply_eq_posPart_real_sub_negPart_real hs
  simp only [sub_apply, add_apply, withDensityᵥ_apply (integrable_const _) hs,
    setIntegral_const, Complex.real_smul, mul_one]
  rw [← Complex.re_add_im (μ s)]
  change (μ.re s : ℂ) + (μ.im s : ℂ) * Complex.I = _
  rw [hre, him]
  push_cast; ring

private lemma integral_mul_eq_four_parts {X : Type*} [MeasurableSpace X]
    (μ : ComplexMeasure X) {f : X → ℂ}
    (hf₁ : Integrable f μ.re.toJordanDecomposition.posPart)
    (hf₂ : Integrable f μ.re.toJordanDecomposition.negPart)
    (hf₃ : Integrable f μ.im.toJordanDecomposition.posPart)
    (hf₄ : Integrable f μ.im.toJordanDecomposition.negPart) :
    ∫ᵛ x, f x ∂[mulℂ; μ] =
      (∫ x, f x ∂μ.re.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.re.toJordanDecomposition.negPart) +
      Complex.I * (∫ x, f x ∂μ.im.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.im.toJordanDecomposition.negPart) := by
  set μ₁ := μ.re.toJordanDecomposition.posPart
  set μ₂ := μ.re.toJordanDecomposition.negPart
  set ν₁ := μ.im.toJordanDecomposition.posPart
  set ν₂ := μ.im.toJordanDecomposition.negPart
  have hi₁ : (μ₁.withDensityᵥ (fun _ ↦ (1 : ℂ))).Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ (integrable_const _)]
    simpa using hf₁
  have hi₂ : (μ₂.withDensityᵥ (fun _ ↦ (1 : ℂ))).Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ (integrable_const _)]
    simpa using hf₂
  have hi₃ : (ν₁.withDensityᵥ (fun _ ↦ Complex.I)).Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ (integrable_const _)]
    simpa [eNorm_eq_nnNorm] using hf₃
  have hi₄ : (ν₂.withDensityᵥ (fun _ ↦ Complex.I)).Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ (integrable_const _)]
    simpa [eNorm_eq_nnNorm] using hf₄
  conv_lhs => rw [eq_four_withDensityᵥ μ]
  rw [VectorMeasure.integral_sub_vectorMeasure ((hi₁.sub_vectorMeasure hi₂).add_vectorMeasure hi₃)
      hi₄,
    VectorMeasure.integral_add_vectorMeasure (hi₁.sub_vectorMeasure hi₂) hi₃,
    VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂,
    integral_mul_withDensityᵥ μ₁ (integrable_const _) hi₁,
    integral_mul_withDensityᵥ μ₂ (integrable_const _) hi₂,
    integral_mul_withDensityᵥ ν₁ (integrable_const _) hi₃,
    integral_mul_withDensityᵥ ν₂ (integrable_const _) hi₄]
  simp only [mul_one, integral_mul_const]; ring

private lemma integral_mul_eq_four_parts_of_continuous (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    ∫ᵛ x, f x ∂[mulℂ; μ] =
      (∫ x, f x ∂μ.re.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.re.toJordanDecomposition.negPart) +
      Complex.I * (∫ x, f x ∂μ.im.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.im.toJordanDecomposition.negPart) :=
  integral_mul_eq_four_parts μ
    (integrable_of_continuous _ f.continuous) (integrable_of_continuous _ f.continuous)
    (integrable_of_continuous _ f.continuous) (integrable_of_continuous _ f.continuous)

private lemma integral_mul_smul_vectorMeasure_of_continuous
    (c : ℂ) (μ : ComplexMeasure (AddCircle (1 : ℝ))) (f : C(AddCircle (1 : ℝ), ℂ)) :
    ∫ᵛ x, f x ∂[mulℂ; c • μ] = c * ∫ᵛ x, f x ∂[mulℂ; μ] := by
  set μ₁ := μ.re.toJordanDecomposition.posPart
  set μ₂ := μ.re.toJordanDecomposition.negPart
  set ν₁ := μ.im.toJordanDecomposition.posPart
  set ν₂ := μ.im.toJordanDecomposition.negPart
  have hdec : c • μ = μ₁.withDensityᵥ (fun _ ↦ c) - μ₂.withDensityᵥ (fun _ ↦ c) +
      ν₁.withDensityᵥ (fun _ ↦ c * Complex.I) - ν₂.withDensityᵥ (fun _ ↦ c * Complex.I) := by
    conv_lhs => rw [eq_four_withDensityᵥ μ]
    simp only [smul_sub, smul_add, ← withDensityᵥ_smul, Pi.smul_def, smul_eq_mul, mul_one]
    rfl
  have hi₁ := integrable_of_continuous_circle (μ₁.withDensityᵥ (fun _ ↦ c)) f
  have hi₂ := integrable_of_continuous_circle (μ₂.withDensityᵥ (fun _ ↦ c)) f
  have hi₃ := integrable_of_continuous_circle (ν₁.withDensityᵥ (fun _ ↦ c * Complex.I)) f
  have hi₄ := integrable_of_continuous_circle (ν₂.withDensityᵥ (fun _ ↦ c * Complex.I)) f
  rw [hdec,
    VectorMeasure.integral_sub_vectorMeasure ((hi₁.sub_vectorMeasure hi₂).add_vectorMeasure hi₃)
      hi₄,
    VectorMeasure.integral_add_vectorMeasure (hi₁.sub_vectorMeasure hi₂) hi₃,
    VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂,
    integral_mul_withDensityᵥ μ₁ (integrable_const _) hi₁,
    integral_mul_withDensityᵥ μ₂ (integrable_const _) hi₂,
    integral_mul_withDensityᵥ ν₁ (integrable_const _) hi₃,
    integral_mul_withDensityᵥ ν₂ (integrable_const _) hi₄,
    integral_mul_eq_four_parts_of_continuous μ f]
  simp only [integral_mul_const]; ring

private def integralLinearMap (μ : ComplexMeasure (AddCircle (1 : ℝ))) :
    C(AddCircle (1 : ℝ), ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∫ᵛ x, g x ∂[mulℂ; μ]
  map_add' g₁ g₂ := VectorMeasure.integral_add
    (integrable_of_continuous_circle μ g₁) (integrable_of_continuous_circle μ g₂)
  map_smul' c g := by
    rw [RingHom.id_apply, integral_mul_eq_four_parts_of_continuous μ (c • g),
      integral_mul_eq_four_parts_of_continuous μ g]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]; ring

private lemma continuous_integralLinearMap (μ : ComplexMeasure (AddCircle (1 : ℝ))) :
    Continuous (integralLinearMap μ) := by
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  refine Metric.continuous_iff.mpr fun g ε hε ↦ ?_
  set C : ℝ := ‖mulℂ‖ * μ.variation.real Set.univ + 1
  have hCpos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hCpos, fun h hh ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hle : ‖integralLinearMap μ (h - g)‖ ≤ ‖h - g‖ * ‖mulℂ‖ * μ.variation.real Set.univ := by
    refine VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖h - g‖) ?_
    filter_upwards with x
    exact ContinuousMap.norm_coe_le_norm (h - g) x
  have hdist : ‖h - g‖ < ε / C := by simpa [dist_eq_norm] using hh
  calc
    ‖integralLinearMap μ (h - g)‖ ≤ (‖mulℂ‖ * μ.variation.real Set.univ) * ‖h - g‖ := by linarith
    _ ≤ C * ‖h - g‖ := by nlinarith [norm_nonneg (h - g)]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-! ### Algebraic and `withDensityᵥ` API for `circleFourierCoeff` -/

/-- The zero complex measure has all Fourier coefficients equal to `0`. -/
@[simp]
theorem circleFourierCoeff_zero (n : ℤ) :
    (0 : ComplexMeasure (AddCircle (1 : ℝ))).circleFourierCoeff n = 0 := by
  simp [circleFourierCoeff_def]

/-- `circleFourierCoeff` is additive in the measure. -/
@[simp]
theorem circleFourierCoeff_add (μ ν : ComplexMeasure (AddCircle (1 : ℝ))) (n : ℤ) :
    (μ + ν).circleFourierCoeff n = μ.circleFourierCoeff n + ν.circleFourierCoeff n := by
  simp only [circleFourierCoeff_def]
  exact VectorMeasure.integral_add_vectorMeasure
    (integrable_of_continuous_circle μ (fourier (-n)))
    (integrable_of_continuous_circle ν (fourier (-n)))

/-- `circleFourierCoeff` respects negation of the measure. -/
@[simp]
theorem circleFourierCoeff_neg (μ : ComplexMeasure (AddCircle (1 : ℝ))) (n : ℤ) :
    (-μ).circleFourierCoeff n = -μ.circleFourierCoeff n := by
  rw [circleFourierCoeff_def, circleFourierCoeff_def, VectorMeasure.integral_neg_vectorMeasure]

/-- `circleFourierCoeff` respects subtraction of measures. -/
@[simp]
theorem circleFourierCoeff_sub (μ ν : ComplexMeasure (AddCircle (1 : ℝ))) (n : ℤ) :
    (μ - ν).circleFourierCoeff n = μ.circleFourierCoeff n - ν.circleFourierCoeff n := by
  simp only [circleFourierCoeff_def]
  exact VectorMeasure.integral_sub_vectorMeasure
    (integrable_of_continuous_circle μ (fourier (-n)))
    (integrable_of_continuous_circle ν (fourier (-n)))

/-- `circleFourierCoeff` is `ℂ`-homogeneous in the measure. -/
@[simp]
theorem circleFourierCoeff_smul (c : ℂ) (μ : ComplexMeasure (AddCircle (1 : ℝ))) (n : ℤ) :
    (c • μ).circleFourierCoeff n = c * μ.circleFourierCoeff n :=
  integral_mul_smul_vectorMeasure_of_continuous c μ (fourier (-n))

/-- The `n`-th Fourier coefficient of an absolutely continuous complex measure
`ν.withDensityᵥ f` is `∫ x, fourier (-n) x * f x ∂ν`. -/
theorem circleFourierCoeff_withDensityᵥ (ν : Measure (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f ν) (n : ℤ) :
    circleFourierCoeff (ν.withDensityᵥ f) n = ∫ x, fourier (-n) x * f x ∂ν := by
  rw [circleFourierCoeff_def]
  exact integral_mul_withDensityᵥ ν hf
    (integrable_of_continuous_circle (ν.withDensityᵥ f) (fourier (-n)))

/-- For `f ∈ L¹(haarAddCircle)`, the `n`-th Fourier coefficient of
`AddCircle.haarAddCircle.withDensityᵥ f` agrees with `fourierCoeff f n`. -/
theorem circleFourierCoeff_haarAddCircle_withDensityᵥ {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    circleFourierCoeff (AddCircle.haarAddCircle.withDensityᵥ f) n = fourierCoeff f n := by
  rw [circleFourierCoeff_withDensityᵥ _ hf n, fourierCoeff]
  rfl

/-! ### Fourier uniqueness for complex Borel measures -/

/-- **Fourier uniqueness for complex Borel measures on `AddCircle (1 : ℝ)`**: if all Fourier
coefficients of `μ` vanish, then `μ = 0`. -/
theorem eq_zero_of_forall_circleFourierCoeff_eq_zero
    (μ : ComplexMeasure (AddCircle (1 : ℝ))) (hμ : ∀ n : ℤ, μ.circleFourierCoeff n = 0) :
    μ = 0 := by
  have hker : (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure ≤
      LinearMap.ker (integralLinearMap μ) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (show IsClosed (LinearMap.ker (integralLinearMap μ) : Set C(AddCircle (1 : ℝ), ℂ)) from
        isClosed_eq (continuous_integralLinearMap μ) continuous_const)
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change ∫ᵛ x, fourier k x ∂[mulℂ; μ] = 0
    simpa [circleFourierCoeff_def] using hμ (-k)
  have hvanish : ∀ f : C_c(AddCircle (1 : ℝ), ℝ),
      (∫ x, f x ∂μ.re.toJordanDecomposition.posPart =
          ∫ x, f x ∂μ.re.toJordanDecomposition.negPart) ∧
      (∫ x, f x ∂μ.im.toJordanDecomposition.posPart =
          ∫ x, f x ∂μ.im.toJordanDecomposition.negPart) := fun f ↦ by
    let fℂ : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have h0 : integralLinearMap μ fℂ = 0 :=
      hker (by rw [span_fourier_closure_eq_top]; trivial)
    change ∫ᵛ x, fℂ x ∂[mulℂ; μ] = 0 at h0
    rw [integral_mul_eq_four_parts_of_continuous μ fℂ] at h0
    have hof : ∀ (m : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure m],
        ∫ x, (f x : ℂ) ∂m = Complex.ofReal (∫ x, f x ∂m) := fun m _ ↦
      Complex.ofRealCLM.integral_comp_comm (integrable_of_continuous m f.continuous)
    simp only [fℂ, ContinuousMap.coe_mk, hof] at h0
    constructor
    · have hre : ∫ x, f x ∂μ.re.toJordanDecomposition.posPart -
          ∫ x, f x ∂μ.re.toJordanDecomposition.negPart = 0 := by
        simpa using congrArg Complex.re h0
      exact sub_eq_zero.mp hre
    · have him : ∫ x, f x ∂μ.im.toJordanDecomposition.posPart -
          ∫ x, f x ∂μ.im.toJordanDecomposition.negPart = 0 := by
        simpa using congrArg Complex.im h0
      exact sub_eq_zero.mp him
  have hre : μ.re.toJordanDecomposition.posPart = μ.re.toJordanDecomposition.negPart :=
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ (hvanish f).1
  have him : μ.im.toJordanDecomposition.posPart = μ.im.toJordanDecomposition.negPart :=
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ (hvanish f).2
  rw [eq_four_withDensityᵥ μ, hre, him]
  simp

/-- Two complex Borel measures on `AddCircle (1 : ℝ)` with identical Fourier coefficients are
equal. -/
theorem ext_circleFourierCoeff {μ ν : ComplexMeasure (AddCircle (1 : ℝ))}
    (h : ∀ n : ℤ, μ.circleFourierCoeff n = ν.circleFourierCoeff n) : μ = ν :=
  sub_eq_zero.mp (eq_zero_of_forall_circleFourierCoeff_eq_zero (μ - ν) fun n ↦ by
    rw [circleFourierCoeff_sub, h n, sub_self])

/-! ### Herglotz and Poisson kernels on `AddCircle (1 : ℝ)` -/

private def circleChar (ξ : AddCircle (1 : ℝ)) : ℂ := (AddCircle.toCircle ξ : ℂ)

private lemma norm_circleChar (ξ : AddCircle (1 : ℝ)) : ‖circleChar ξ‖ = 1 :=
  Circle.norm_coe _

private lemma circleChar_ne_zero (ξ : AddCircle (1 : ℝ)) : circleChar ξ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_circleChar]; exact one_ne_zero)

private lemma continuous_circleChar : Continuous circleChar :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma injective_circleChar : Function.Injective circleChar :=
  Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

private lemma fourier_nat_eq_pow_circleChar (k : ℕ) (ξ : AddCircle (1 : ℝ)) :
    fourier (k : ℤ) ξ = circleChar ξ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, fourier_one, pow_succ]; rfl

private lemma fourier_neg_nat_eq_inv_pow_circleChar (k : ℕ) (ξ : AddCircle (1 : ℝ)) :
    fourier (-(k : ℤ)) ξ = (circleChar ξ)⁻¹ ^ k := by
  have h1 : fourier (-(k : ℤ)) ξ * fourier (k : ℤ) ξ = 1 := by
    rw [← fourier_add, neg_add_cancel, fourier_zero]
  rw [fourier_nat_eq_pow_circleChar] at h1
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left h1

private lemma circleChar_re_sq_add_im_sq (ξ : AddCircle (1 : ℝ)) :
    (circleChar ξ).re ^ 2 + (circleChar ξ).im ^ 2 = 1 := by
  have h : Complex.normSq (circleChar ξ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleChar, one_pow]
  rw [Complex.normSq_apply] at h
  nlinarith

private lemma norm_sub_mul_circleChar_sq (r : ℝ) (ξ ζ : AddCircle (1 : ℝ)) :
    ‖circleChar ξ - (r : ℂ) * circleChar ζ‖ ^ 2 =
      (1 - r) ^ 2 + r * ‖circleChar ξ - circleChar ζ‖ ^ 2 := by
  have hw := circleChar_re_sq_add_im_sq ξ
  have hz := circleChar_re_sq_add_im_sq ζ
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (1 - r) * hw + r * (r - 1) * hz

private lemma norm_sub_mul_circleChar_ge {r : ℝ} (hr0 : 0 ≤ r) (ξ ζ : AddCircle (1 : ℝ)) :
    1 - r ≤ ‖circleChar ξ - (r : ℂ) * circleChar ζ‖ := by
  have h := norm_sub_norm_le (circleChar ξ) ((r : ℂ) * circleChar ζ)
  rw [norm_circleChar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one] at h
  exact h

private lemma sub_mul_circleChar_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ξ ζ : AddCircle (1 : ℝ)) : circleChar ξ - (r : ℂ) * circleChar ζ ≠ 0 := fun h0 ↦ by
  have h := norm_sub_mul_circleChar_ge hr0 ξ ζ
  rw [h0, norm_zero] at h
  linarith

private def herglotzKernel (r : ℝ) (ξ ζ : AddCircle (1 : ℝ)) : ℂ :=
  (circleChar ξ + (r : ℂ) * circleChar ζ) / (circleChar ξ - (r : ℂ) * circleChar ζ)

private def poissonKernel (r : ℝ) (ξ ζ : AddCircle (1 : ℝ)) : ℝ :=
  (1 - r ^ 2) / ‖circleChar ξ - (r : ℂ) * circleChar ζ‖ ^ 2

private lemma herglotzKernel_re (r : ℝ) (ξ ζ : AddCircle (1 : ℝ)) :
    (herglotzKernel r ξ ζ).re = poissonKernel r ξ ζ := by
  have hw := circleChar_re_sq_add_im_sq ξ
  have hz := circleChar_re_sq_add_im_sq ζ
  rw [herglotzKernel, poissonKernel, Complex.div_re, Complex.normSq_eq_norm_sq,
    ← add_div, div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination hw - r ^ 2 * hz

private lemma poissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ξ ζ : AddCircle (1 : ℝ)) : 0 ≤ poissonKernel r ξ ζ :=
  div_nonneg (by nlinarith) (sq_nonneg _)

private lemma continuous_herglotzKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ herglotzKernel r p.1 p.2) :=
  Continuous.div
    ((continuous_circleChar.comp continuous_fst).add
      (continuous_const.mul (continuous_circleChar.comp continuous_snd)))
    ((continuous_circleChar.comp continuous_fst).sub
      (continuous_const.mul (continuous_circleChar.comp continuous_snd)))
    (fun p ↦ sub_mul_circleChar_ne_zero hr0 hr1 p.1 p.2)

private lemma continuous_poissonKernel_left {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ζ : AddCircle (1 : ℝ)) : Continuous (fun ξ ↦ poissonKernel r ξ ζ) := by
  have hfun : (fun ξ ↦ poissonKernel r ξ ζ) = fun ξ ↦ (herglotzKernel r ξ ζ).re :=
    funext fun ξ ↦ (herglotzKernel_re r ξ ζ).symm
  rw [hfun]
  exact Complex.continuous_re.comp
    ((continuous_herglotzKernel hr0 hr1).comp (continuous_id.prodMk continuous_const))

private def herglotzPartialSum (r : ℝ) (M : ℕ) (ξ ζ : AddCircle (1 : ℝ)) : ℂ :=
  1 + 2 * ∑ k ∈ Finset.range M,
    (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
      fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ

private lemma herglotzKernel_sub_partialSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (M : ℕ) (ξ ζ : AddCircle (1 : ℝ)) :
    ‖herglotzKernel r ξ ζ - herglotzPartialSum r M ξ ζ‖ ≤ 2 * r ^ (M + 1) / (1 - r) := by
  set q : ℂ := (r : ℂ) * (circleChar ξ)⁻¹ * circleChar ζ
  have hqnorm : ‖q‖ = r := by simp [q, norm_circleChar, Real.norm_of_nonneg hr0]
  have hq1 : 1 - q ≠ 0 := fun h0 ↦ by
    have : ‖q‖ = 1 := by rw [← sub_eq_zero.mp h0]; simp
    linarith
  have hwne := circleChar_ne_zero ξ
  have hKeq : herglotzKernel r ξ ζ = (1 + q) / (1 - q) := by
    rw [herglotzKernel]
    have hd := sub_mul_circleChar_ne_zero hr0 hr1 ξ ζ
    field_simp [hwne, hd, hq1]
    simp only [q]
    field_simp [hwne]
  have hterm : ∀ k : ℕ,
      (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
        fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ = q ^ (k + 1) := fun k ↦ by
    rw [fourier_neg_nat_eq_inv_pow_circleChar, fourier_nat_eq_pow_circleChar]
    simp only [q, mul_pow]
  have hPeq : herglotzPartialSum r M ξ ζ = 1 + 2 * ∑ k ∈ Finset.range M, q ^ (k + 1) := by
    simp only [herglotzPartialSum, hterm]
  have hgeom : (1 - q) * (∑ k ∈ Finset.range M, q ^ (k + 1)) = q - q ^ (M + 1) := by
    have hmul : ∑ k ∈ Finset.range M, q ^ (k + 1) = q * ∑ k ∈ Finset.range M, q ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' q k
    rw [hmul, ← mul_assoc, mul_comm (1 - q) q, mul_assoc, mul_comm (1 - q), geom_sum_mul_neg]
    ring
  have hdiff : herglotzKernel r ξ ζ - herglotzPartialSum r M ξ ζ =
      2 * q ^ (M + 1) / (1 - q) := by
    rw [hKeq, hPeq, div_sub' hq1]
    congr 1
    linear_combination -2 * hgeom
  rw [hdiff, norm_div, norm_mul, norm_pow, hqnorm, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hden : 1 - r ≤ ‖1 - q‖ := by simpa [hqnorm] using norm_sub_norm_le (1 : ℂ) q
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden

private lemma integral_herglotzKernel_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ζ : AddCircle (1 : ℝ)) :
    ∫ ξ, herglotzKernel r ξ ζ ∂AddCircle.haarAddCircle = 1 := by
  have hbound : ∀ M : ℕ,
      ‖(∫ ξ, herglotzKernel r ξ ζ ∂AddCircle.haarAddCircle) - 1‖ ≤
        2 * r ^ (M + 1) / (1 - r) := fun M ↦ by
    have hterm_int : ∀ k ∈ Finset.range M,
        Integrable (fun ξ : AddCircle (1 : ℝ) ↦
          (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
            fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ) AddCircle.haarAddCircle :=
      fun k _ ↦ integrable_of_continuous _ (by fun_prop)
    have hsum_zero : ∫ ξ, ∑ k ∈ Finset.range M,
        (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
          fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ ∂AddCircle.haarAddCircle = 0 := by
      rw [integral_finsetSum _ hterm_int]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hzero : ∫ ξ, fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ
          ∂AddCircle.haarAddCircle = 0 := by
        have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) ((k + 1 : ℕ) : ℤ)
        have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [Pi.single_eq_of_ne hne] at hc
        simpa [fourierCoeff] using hc
      rw [integral_mul_const, integral_const_mul, hzero, mul_zero, zero_mul]
    have hp_int : ∫ ξ, herglotzPartialSum r M ξ ζ ∂AddCircle.haarAddCircle = 1 := by
      simp only [herglotzPartialSum]
      rw [integral_add (integrable_const _) ((integrable_finsetSum _ hterm_int).const_mul 2),
        integral_const_mul, hsum_zero, mul_zero, add_zero, integral_const]
      simp
    have hK_int : Integrable (fun ξ ↦ herglotzKernel r ξ ζ) AddCircle.haarAddCircle :=
      integrable_of_continuous _
        ((continuous_herglotzKernel hr0 hr1).comp (continuous_id.prodMk continuous_const))
    have hP_int : Integrable (fun ξ ↦ herglotzPartialSum r M ξ ζ) AddCircle.haarAddCircle :=
      integrable_of_continuous _ (by unfold herglotzPartialSum; fun_prop)
    rw [← hp_int, ← integral_sub hK_int hP_int]
    calc
      ‖∫ ξ, (herglotzKernel r ξ ζ - herglotzPartialSum r M ξ ζ) ∂AddCircle.haarAddCircle‖
          ≤ ∫ ξ, ‖herglotzKernel r ξ ζ - herglotzPartialSum r M ξ ζ‖ ∂AddCircle.haarAddCircle :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (1 : ℝ), (2 * r ^ (M + 1) / (1 - r)) ∂AddCircle.haarAddCircle :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun ξ ↦ herglotzKernel_sub_partialSum hr0 hr1 M ξ ζ)
      _ = 2 * r ^ (M + 1) / (1 - r) := by simp
  have htend : Tendsto (fun M : ℕ ↦ 2 * r ^ (M + 1) / (1 - r)) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_add_atTop_nat 1)).const_mul 2).div_const (1 - r)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' htend hbound))

private lemma integral_poissonKernel_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ζ : AddCircle (1 : ℝ)) :
    ∫ ξ, poissonKernel r ξ ζ ∂AddCircle.haarAddCircle = 1 := by
  have hK_int : Integrable (fun ξ ↦ herglotzKernel r ξ ζ) AddCircle.haarAddCircle :=
    integrable_of_continuous _
      ((continuous_herglotzKernel hr0 hr1).comp (continuous_id.prodMk continuous_const))
  have hre : ∫ ξ, (herglotzKernel r ξ ζ).re ∂AddCircle.haarAddCircle =
      (∫ ξ, herglotzKernel r ξ ζ ∂AddCircle.haarAddCircle).re :=
    Complex.reCLM.integral_comp_comm hK_int
  rw [integral_herglotzKernel_eq_one hr0 hr1 ζ, Complex.one_re] at hre
  exact (integral_congr_ae (ae_of_all _ fun ξ ↦ (herglotzKernel_re r ξ ζ).symm)).trans hre

private def herglotzIntegral (v : C(AddCircle (1 : ℝ), ℝ)) (r : ℝ)
    (ζ : AddCircle (1 : ℝ)) : ℂ :=
  ∫ ξ, herglotzKernel r ξ ζ * (v ξ : ℂ) ∂AddCircle.haarAddCircle

private lemma continuous_herglotzIntegral (v : C(AddCircle (1 : ℝ), ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (herglotzIntegral v r) := by
  have hcont : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      herglotzKernel r p.1 p.2 * (v p.1 : ℂ)) :=
    (continuous_herglotzKernel hr0 hr1).mul
      ((Complex.continuous_ofReal.comp v.continuous).comp continuous_fst)
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hcont.continuousOn
  refine continuous_of_dominated (bound := fun _ ↦ C)
    (fun ζ ↦ (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun ζ ↦ ae_of_all _ fun ξ ↦ hC (ξ, ζ) (mem_univ _))
    (integrable_const C)
    (ae_of_all _ fun ξ ↦ hcont.comp (continuous_const.prodMk continuous_id))

private lemma herglotzIntegral_re (v : C(AddCircle (1 : ℝ), ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ζ : AddCircle (1 : ℝ)) :
    (herglotzIntegral v r ζ).re =
      ∫ ξ, poissonKernel r ξ ζ * v ξ ∂AddCircle.haarAddCircle := by
  have hint : Integrable (fun ξ ↦ herglotzKernel r ξ ζ * (v ξ : ℂ)) AddCircle.haarAddCircle :=
    integrable_of_continuous _
      (((continuous_herglotzKernel hr0 hr1).comp (continuous_id.prodMk continuous_const)).mul
        (Complex.continuous_ofReal.comp v.continuous))
  change Complex.reCLM (∫ ξ, herglotzKernel r ξ ζ * (v ξ : ℂ) ∂AddCircle.haarAddCircle) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  change (herglotzKernel r ξ ζ * (v ξ : ℂ)).re = poissonKernel r ξ ζ * v ξ
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    herglotzKernel_re r ξ ζ]

private lemma herglotzIntegral_re_nonneg (v : C(AddCircle (1 : ℝ), ℝ))
    (hv : ∀ ξ, 0 ≤ v ξ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ζ : AddCircle (1 : ℝ)) :
    0 ≤ (herglotzIntegral v r ζ).re := by
  rw [herglotzIntegral_re v hr0 hr1 ζ]
  exact integral_nonneg fun ξ ↦ mul_nonneg (poissonKernel_nonneg hr0 hr1 ξ ζ) (hv ξ)

private lemma exists_radius_herglotzIntegral_re_sub_lt (v : C(AddCircle (1 : ℝ), ℝ)) :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ ζ, |(herglotzIntegral v r ζ).re - v ζ| < 1 := by
  have hunif : ∃ δ > 0, ∀ ξ ζ : AddCircle (1 : ℝ),
      ‖circleChar ξ - circleChar ζ‖ < δ → |v ξ - v ζ| < 1 / 2 := by
    by_contra h; push Not at h
    have hseq : ∀ n : ℕ, ∃ p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
        ‖circleChar p.1 - circleChar p.2‖ < 1 / (n + 1 : ℝ) ∧ 1 / 2 ≤ |v p.1 - v p.2| :=
      fun n ↦ by
        obtain ⟨ξ, ζ, h1, h2⟩ := h (1 / (n + 1 : ℝ)) (by positivity)
        exact ⟨(ξ, ζ), h1, h2⟩
    choose p hp1 hp2 using hseq
    obtain ⟨q, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (p n))
    have hchar_lim := ((continuous_circleChar.comp continuous_fst).sub
      (continuous_circleChar.comp continuous_snd)).norm.continuousAt.tendsto.comp hlim
    have hzero_lim : Tendsto (fun n ↦ ‖circleChar (p (φ n)).1 - circleChar (p (φ n)).2‖)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hp1 (φ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have hqeq : q.1 = q.2 := injective_circleChar (sub_eq_zero.mp (norm_eq_zero.mp
      (tendsto_nhds_unique hchar_lim hzero_lim)))
    have hge : 1 / 2 ≤ |v q.1 - v q.2| := ge_of_tendsto'
      (((v.continuous.comp continuous_fst).sub (v.continuous.comp continuous_snd)).abs.continuousAt
        |>.tendsto.comp hlim) (fun n ↦ hp2 (φ n))
    rw [hqeq, sub_self, abs_zero] at hge; linarith
  obtain ⟨δ, hδpos, hδ⟩ := hunif
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ v.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0 (mem_univ _))
  set A : ℝ := 4 * M / δ ^ 2 + 1
  have hApos : 0 < A := by positivity
  set r : ℝ := max (3 / 4 : ℝ) (1 - 1 / (4 * A))
  have hr_half : 1 / 2 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt1 : r < 1 := max_lt (by norm_num) (by
    have hpos : 0 < 1 / (4 * A) := by positivity
    linarith)
  have hr_nonneg : 0 ≤ r := by linarith
  refine ⟨r, ⟨hr_half, hr_lt1⟩, fun ζ ↦ ?_⟩
  rw [herglotzIntegral_re v hr_nonneg hr_lt1 ζ]
  have hPcont := continuous_poissonKernel_left hr_nonneg hr_lt1 ζ
  have hPint : Integrable (fun ξ ↦ poissonKernel r ξ ζ) AddCircle.haarAddCircle :=
    integrable_of_continuous _ hPcont
  have hsub : (∫ ξ, poissonKernel r ξ ζ * v ξ ∂AddCircle.haarAddCircle) - v ζ =
      ∫ ξ, poissonKernel r ξ ζ * (v ξ - v ζ) ∂AddCircle.haarAddCircle := by
    have hvζ : v ζ = ∫ ξ, poissonKernel r ξ ζ * v ζ ∂AddCircle.haarAddCircle := by
      rw [integral_mul_const, integral_poissonKernel_eq_one hr_nonneg hr_lt1 ζ, one_mul]
    have h1 : Integrable (fun ξ ↦ poissonKernel r ξ ζ * v ξ) AddCircle.haarAddCircle :=
      integrable_of_continuous _ (hPcont.mul v.continuous)
    have h2 : Integrable (fun ξ ↦ poissonKernel r ξ ζ * v ζ) AddCircle.haarAddCircle :=
      integrable_of_continuous _ (hPcont.mul continuous_const)
    conv_lhs => rw [hvζ]
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  rw [hsub]
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hpt : ∀ ξ : AddCircle (1 : ℝ), |poissonKernel r ξ ζ * (v ξ - v ζ)| ≤
      (1 / 2) * poissonKernel r ξ ζ + 4 * M * (1 - r ^ 2) / δ ^ 2 := fun ξ ↦ by
    have hP0 := poissonKernel_nonneg hr_nonneg hr_lt1 ξ ζ
    rw [abs_mul, abs_of_nonneg hP0]
    by_cases hlt : ‖circleChar ξ - circleChar ζ‖ < δ
    · have hvlt := (hδ ξ ζ hlt).le
      have h2nonneg : 0 ≤ 4 * M * (1 - r ^ 2) / δ ^ 2 := by positivity
      nlinarith
    · push Not at hlt
      have hden : δ ^ 2 / 2 ≤ ‖circleChar ξ - (r : ℂ) * circleChar ζ‖ ^ 2 := by
        rw [norm_sub_mul_circleChar_sq]
        have : δ ^ 2 ≤ ‖circleChar ξ - circleChar ζ‖ ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 - r)]
      have hPbound : poissonKernel r ξ ζ ≤ 2 * (1 - r ^ 2) / δ ^ 2 := by
        rw [poissonKernel]
        have := div_le_div_of_nonneg_left h1r2_pos.le (by positivity) hden
        linarith [show (1 - r ^ 2) / (δ ^ 2 / 2) = 2 * (1 - r ^ 2) / δ ^ 2 by ring]
      have hvbound : |v ξ - v ζ| ≤ 2 * M := by
        have h1 : |v ξ| ≤ M := by simpa [Real.norm_eq_abs] using hM ξ (mem_univ _)
        have h2 : |v ζ| ≤ M := by simpa [Real.norm_eq_abs] using hM ζ (mem_univ _)
        linarith [abs_sub (v ξ) (v ζ)]
      have hmul : poissonKernel r ξ ζ * |v ξ - v ζ| ≤ (2 * (1 - r ^ 2) / δ ^ 2) * (2 * M) :=
        mul_le_mul hPbound hvbound (abs_nonneg _) (by positivity)
      linarith [show (2 * (1 - r ^ 2) / δ ^ 2) * (2 * M) = 4 * M * (1 - r ^ 2) / δ ^ 2 by ring]
  have hrhs_int : Integrable (fun ξ ↦ (1 / 2) * poissonKernel r ξ ζ +
      4 * M * (1 - r ^ 2) / δ ^ 2) AddCircle.haarAddCircle :=
    integrable_of_continuous _ ((continuous_const.mul hPcont).add continuous_const)
  have habs_le : |∫ ξ, poissonKernel r ξ ζ * (v ξ - v ζ) ∂AddCircle.haarAddCircle| ≤
      1 / 2 + 4 * M * (1 - r ^ 2) / δ ^ 2 := by
    calc
      |∫ ξ, poissonKernel r ξ ζ * (v ξ - v ζ) ∂AddCircle.haarAddCircle|
          ≤ ∫ ξ, |poissonKernel r ξ ζ * (v ξ - v ζ)| ∂AddCircle.haarAddCircle := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun ξ ↦ poissonKernel r ξ ζ * (v ξ - v ζ)) (μ := AddCircle.haarAddCircle)
      _ ≤ ∫ ξ, ((1 / 2) * poissonKernel r ξ ζ + 4 * M * (1 - r ^ 2) / δ ^ 2)
            ∂AddCircle.haarAddCircle :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hrhs_int (ae_of_all _ hpt)
      _ = 1 / 2 + 4 * M * (1 - r ^ 2) / δ ^ 2 := by
            rw [integral_add (hPint.const_mul (1 / 2))
              (integrable_const (4 * M * (1 - r ^ 2) / δ ^ 2)), integral_const_mul,
              integral_poissonKernel_eq_one hr_nonneg hr_lt1 ζ, mul_one, integral_const]
            simp
  have h1sub : 1 - r ≤ 1 / (4 * A) := by linarith [le_max_right (3 / 4 : ℝ) (1 - 1 / (4 * A))]
  have hAbound : A * (1 - r ^ 2) ≤ 1 / 2 := calc
    A * (1 - r ^ 2) ≤ A * (2 * (1 - r)) := mul_le_mul_of_nonneg_left (by nlinarith) hApos.le
    _ ≤ A * (2 * (1 / (4 * A))) := mul_le_mul_of_nonneg_left (by linarith) hApos.le
    _ = 1 / 2 := by field_simp [hApos.ne']; ring
  have hMA : 4 * M / δ ^ 2 < A := by dsimp only [A]; linarith
  have hstrict : (4 * M / δ ^ 2) * (1 - r ^ 2) < A * (1 - r ^ 2) :=
    mul_lt_mul_of_pos_right hMA h1r2_pos
  linarith [show 4 * M * (1 - r ^ 2) / δ ^ 2 = (4 * M / δ ^ 2) * (1 - r ^ 2) by ring]

/-! ### Analytic trigonometric polynomial approximation and exponential closure -/

private def analyticTrigClosure : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
  (Submodule.span ℂ (Set.range (fun k : ℕ ↦ fourier (T := (1 : ℝ)) (k : ℤ)))).topologicalClosure

private lemma isClosed_analyticTrigClosure :
    IsClosed (analyticTrigClosure : Set C(AddCircle (1 : ℝ), ℂ)) :=
  Submodule.isClosed_topologicalClosure _

private lemma one_mem_analyticTrigClosure : (1 : C(AddCircle (1 : ℝ), ℂ)) ∈ analyticTrigClosure :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by ext x; simp⟩)

private lemma mul_mem_analyticTrigClosure {f g : C(AddCircle (1 : ℝ), ℂ)}
    (hf : f ∈ analyticTrigClosure) (hg : g ∈ analyticTrigClosure) :
    f * g ∈ analyticTrigClosure := by
  set S₀ := Submodule.span ℂ (Set.range (fun k : ℕ ↦ fourier (T := (1 : ℝ)) (k : ℤ)))
  have hmul_right : ∀ a ∈ S₀, ∀ b ∈ S₀, a * b ∈ S₀ := fun a ha ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨j, rfl⟩ b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨j + k, by ext x; simp [Nat.cast_add]⟩
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact S₀.add_mem hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact S₀.smul_mem c hx
    · intro b _; simp
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact S₀.add_mem (hx b hb) (hy b hb)
    · intro c x _ hx b hb; rw [smul_mul_assoc]; exact S₀.smul_mem c (hx b hb)
  have hright : ∀ a ∈ S₀, a * g ∈ analyticTrigClosure := fun a ha ↦
    closure_minimal (s := (S₀ : Set C(AddCircle (1 : ℝ), ℂ)))
      (t := {b | a * b ∈ analyticTrigClosure})
      (fun b hb ↦ Submodule.le_topologicalClosure S₀ (hmul_right a ha b hb))
      (IsClosed.preimage (continuous_const.mul continuous_id) isClosed_analyticTrigClosure) hg
  exact closure_minimal (s := (S₀ : Set C(AddCircle (1 : ℝ), ℂ)))
    (t := {a | a * g ∈ analyticTrigClosure}) hright
    (IsClosed.preimage (continuous_id.mul continuous_const) isClosed_analyticTrigClosure) hf

private lemma pow_mem_analyticTrigClosure {f : C(AddCircle (1 : ℝ), ℂ)}
    (hf : f ∈ analyticTrigClosure) (n : ℕ) : f ^ n ∈ analyticTrigClosure := by
  induction n with
  | zero => exact one_mem_analyticTrigClosure
  | succ n ih => rw [pow_succ]; exact mul_mem_analyticTrigClosure ih hf

private lemma herglotzIntegral_mem_analyticTrigClosure (v : C(AddCircle (1 : ℝ), ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (⟨herglotzIntegral v r, continuous_herglotzIntegral v hr0 hr1⟩ :
      C(AddCircle (1 : ℝ), ℂ)) ∈ analyticTrigClosure := by
  let H : C(AddCircle (1 : ℝ), ℂ) := ⟨herglotzIntegral v r, continuous_herglotzIntegral v hr0 hr1⟩
  let p : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun M ↦
    (∫ ξ, (v ξ : ℂ) ∂AddCircle.haarAddCircle) • fourier (T := (1 : ℝ)) 0 +
      ∑ k ∈ Finset.range M,
        (2 * (r : ℂ) ^ (k + 1) *
          ∫ ξ, fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ * (v ξ : ℂ)
            ∂AddCircle.haarAddCircle) • fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ)
  have hp_mem : ∀ M, p M ∈ analyticTrigClosure := fun M ↦
    analyticTrigClosure.add_mem
      (analyticTrigClosure.smul_mem _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨0, rfl⟩)))
      (analyticTrigClosure.sum_mem fun k _ ↦ analyticTrigClosure.smul_mem _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k + 1, rfl⟩)))
  have hp_tendsto : Tendsto p atTop (𝓝 H) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := ∫ ξ, |v ξ| ∂AddCircle.haarAddCircle
    have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
    have h1r : 0 < 1 - r := by linarith
    have htend : Tendsto (fun M : ℕ ↦ 2 * r ^ (M + 1) / (1 - r) * C) atTop (𝓝 0) := by
      simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (tendsto_add_atTop_nat 1)).const_mul 2).div_const (1 - r)).mul_const C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun M hM ↦ ?_⟩
    have hdist : ‖p M - H‖ ≤ 2 * r ^ (M + 1) / (1 - r) * C := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ζ
      have hterm_int : ∀ k ∈ Finset.range M,
          Integrable (fun ξ : AddCircle (1 : ℝ) ↦
            (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
              fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ * (v ξ : ℂ))
            AddCircle.haarAddCircle := fun k _ ↦ integrable_of_continuous _ (by fun_prop)
      have hp_eq : p M ζ =
          ∫ ξ, herglotzPartialSum r M ξ ζ * (v ξ : ℂ) ∂AddCircle.haarAddCircle := by
        have hsum_eq : ∫ ξ, (2 * ∑ k ∈ Finset.range M,
            (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
              fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ) * (v ξ : ℂ)
            ∂AddCircle.haarAddCircle =
            ∑ k ∈ Finset.range M,
              (2 * (r : ℂ) ^ (k + 1) *
                ∫ ξ, fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ * (v ξ : ℂ)
                  ∂AddCircle.haarAddCircle) * fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ := by
          have hrw : (fun ξ : AddCircle (1 : ℝ) ↦ (2 * ∑ k ∈ Finset.range M,
              (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
                fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ) * (v ξ : ℂ)) =
              fun ξ ↦ 2 * ∑ k ∈ Finset.range M,
                ((r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
                  fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ * (v ξ : ℂ)) := by
            ext ξ; rw [mul_assoc, Finset.sum_mul]
          rw [hrw, integral_const_mul, integral_finsetSum _ hterm_int, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hreorder : (fun ξ : AddCircle (1 : ℝ) ↦
              (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
                fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ * (v ξ : ℂ)) =
              fun ξ ↦ ((r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ) *
                (fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ * (v ξ : ℂ)) := by ext ξ; ring
          rw [hreorder, integral_const_mul]; ring
        have hsplit : (fun ξ ↦ herglotzPartialSum r M ξ ζ * (v ξ : ℂ)) =
            fun ξ ↦ (v ξ : ℂ) + (2 * ∑ k ∈ Finset.range M,
              (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
                fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ) * (v ξ : ℂ) := by
          ext ξ; simp only [herglotzPartialSum]; ring
        have hv_int : Integrable (fun ξ ↦ (v ξ : ℂ)) AddCircle.haarAddCircle :=
          integrable_of_continuous _ (Complex.continuous_ofReal.comp v.continuous)
        have h2_int : Integrable (fun ξ : AddCircle (1 : ℝ) ↦ (2 * ∑ k ∈ Finset.range M,
            (r : ℂ) ^ (k + 1) * fourier (T := (1 : ℝ)) (-(k + 1 : ℕ) : ℤ) ξ *
              fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) ζ) * (v ξ : ℂ))
            AddCircle.haarAddCircle := integrable_of_continuous _ (by fun_prop)
        rw [hsplit, integral_add hv_int h2_int, hsum_eq]
        simp [p]
      have hker_int : Integrable (fun ξ ↦ herglotzKernel r ξ ζ * (v ξ : ℂ))
          AddCircle.haarAddCircle := integrable_of_continuous _
        (((continuous_herglotzKernel hr0 hr1).comp (continuous_id.prodMk continuous_const)).mul
          (Complex.continuous_ofReal.comp v.continuous))
      have hP_int : Integrable (fun ξ ↦ herglotzPartialSum r M ξ ζ * (v ξ : ℂ))
          AddCircle.haarAddCircle :=
        integrable_of_continuous _ (by unfold herglotzPartialSum; fun_prop)
      change ‖p M ζ - herglotzIntegral v r ζ‖ ≤ 2 * r ^ (M + 1) / (1 - r) * C
      rw [norm_sub_rev, hp_eq, herglotzIntegral, ← integral_sub hker_int hP_int]
      calc
        ‖∫ ξ, (herglotzKernel r ξ ζ * (v ξ : ℂ) - herglotzPartialSum r M ξ ζ * (v ξ : ℂ))
            ∂AddCircle.haarAddCircle‖
            ≤ ∫ ξ, ‖(herglotzKernel r ξ ζ - herglotzPartialSum r M ξ ζ) * (v ξ : ℂ)‖
                ∂AddCircle.haarAddCircle := by
              simpa [sub_mul] using norm_integral_le_integral_norm
                (f := fun ξ ↦ herglotzKernel r ξ ζ * (v ξ : ℂ) -
                  herglotzPartialSum r M ξ ζ * (v ξ : ℂ)) (μ := AddCircle.haarAddCircle)
        _ ≤ ∫ ξ, (2 * r ^ (M + 1) / (1 - r)) * |v ξ| ∂AddCircle.haarAddCircle := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                ((integrable_of_continuous _ v.continuous.abs).const_mul _)
                (ae_of_all _ fun ξ ↦ ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (herglotzKernel_sub_partialSum hr0 hr1 M ξ ζ) (abs_nonneg _)
        _ = 2 * r ^ (M + 1) / (1 - r) * C := integral_const_mul _ _
    have hlt := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt (by simpa [dist_eq_norm] using hdist) hlt
  exact IsClosed.mem_of_tendsto isClosed_analyticTrigClosure hp_tendsto
    (Eventually.of_forall hp_mem)

private lemma exp_neg_mem_analyticTrigClosure {h : C(AddCircle (1 : ℝ), ℂ)}
    (hh : h ∈ analyticTrigClosure) :
    (⟨fun ζ ↦ Complex.exp (-h ζ), Complex.continuous_exp.comp h.continuous.neg⟩ :
      C(AddCircle (1 : ℝ), ℂ)) ∈ analyticTrigClosure := by
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun ζ ↦ Complex.exp (-h ζ), Complex.continuous_exp.comp h.continuous.neg⟩
  let q : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun n ↦
    ∑ m ∈ Finset.range n, ((m.factorial : ℂ)⁻¹) • ((-h) ^ m)
  have hq_mem : ∀ n, q n ∈ analyticTrigClosure := fun n ↦
    analyticTrigClosure.sum_mem fun m _ ↦
      analyticTrigClosure.smul_mem _
        (pow_mem_analyticTrigClosure (analyticTrigClosure.neg_mem hh) m)
  have hq_tendsto : Tendsto q atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ ‖-h‖ ^ n / (n.factorial : ℝ) * 2) atTop (𝓝 0) := by
      simpa using (Real.summable_pow_div_factorial ‖-h‖).tendsto_atTop_zero.mul_const 2
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * ‖-h‖)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hnorm_le : ‖g - q n‖ ≤ ‖-h‖ ^ n / (n.factorial : ℝ) * 2 := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ζ
      have hζ_le : ‖-h ζ‖ ≤ ‖-h‖ := ContinuousMap.norm_coe_le_norm (-h) ζ
      have hcond : ‖-h ζ‖ / (n.succ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < n.succ) (by norm_num : (0 : ℝ) < 2)]
        have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
        have : (n : ℝ) < n.succ := by simp
        linarith
      have hqval : q n ζ = ∑ m ∈ Finset.range n, (-h ζ) ^ m / (m.factorial : ℂ) := by
        simp [q, ContinuousMap.sum_apply, div_eq_inv_mul]
      change ‖Complex.exp (-h ζ) - q n ζ‖ ≤ ‖-h‖ ^ n / (n.factorial : ℝ) * 2
      rw [hqval]
      exact (Complex.exp_bound' (x := -h ζ) (n := n) hcond).trans (by gcongr)
    have hlt := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hnorm_le) hlt
  exact IsClosed.mem_of_tendsto isClosed_analyticTrigClosure hq_tendsto
    (Eventually.of_forall hq_mem)

/-! ### Core F. and M. Riesz theorem -/

private lemma measure_compact_eq_zero_of_integral_fourier_nat_eq_zero
    (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (hμ : ∀ k : ℕ, ∫ᵛ x, fourier (k : ℤ) x ∂[mulℂ; μ] = 0)
    {K : Set (AddCircle (1 : ℝ))} (hK : IsCompact K) (hK0 : AddCircle.haarAddCircle K = 0) :
    μ K = 0 := by
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  have hker : analyticTrigClosure ≤ LinearMap.ker (integralLinearMap μ) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (show IsClosed (LinearMap.ker (integralLinearMap μ) : Set C(AddCircle (1 : ℝ), ℂ)) from
        isClosed_eq (continuous_integralLinearMap μ) continuous_const)
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hμ k
  have hstep : ∀ N : ℕ,
      ∃ (U : Set (AddCircle (1 : ℝ))) (v : C(AddCircle (1 : ℝ), ℝ)) (r : ℝ),
        (∀ x ∈ U, ∃ y ∈ K, ‖circleChar x - circleChar y‖ < 1 / (N + 1 : ℝ)) ∧
        (∀ x, 0 ≤ v x) ∧ (∀ x ∈ K, v x = (N + 1 : ℝ)) ∧ (∀ x, x ∉ U → v x = 0) ∧
        (∫ x, v x ∂AddCircle.haarAddCircle ≤ 1 / (N + 1 : ℝ) ^ 2) ∧
        r ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ ζ, |(herglotzIntegral v r ζ).re - v ζ| < 1 := fun N ↦ by
    let W : Set (AddCircle (1 : ℝ)) :=
      ⋃ y ∈ K, {x : AddCircle (1 : ℝ) | ‖circleChar x - circleChar y‖ < 1 / (N + 1 : ℝ)}
    have hWopen : IsOpen W := isOpen_biUnion fun y _ ↦
      isOpen_lt (continuous_circleChar.sub continuous_const).norm continuous_const
    have hKW : K ⊆ W := fun y hy ↦ mem_biUnion hy (by
      simp only [mem_ofPred_eq, sub_self, norm_zero]; positivity)
    obtain ⟨V, hKV, hVopen, hVlt⟩ := Set.exists_isOpen_lt_of_lt K _ (by
      rw [hK0]; exact ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (N + 1 : ℝ) ^ 3))
    let U := V ∩ W
    have hUopen : IsOpen U := hVopen.inter hWopen
    have hKU : K ⊆ U := subset_inter hKV hKW
    have hUlt : AddCircle.haarAddCircle U < ENNReal.ofReal (1 / (N + 1 : ℝ) ^ 3) :=
      (measure_mono inter_subset_left).trans_lt hVlt
    obtain ⟨u, hu0, hu1, hu01⟩ := exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl
      hK.isClosed (Set.disjoint_compl_left_iff_subset.mpr hKU)
    let v : C(AddCircle (1 : ℝ), ℝ) := ((N + 1 : ℝ) : ℝ) • u
    have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ mul_nonneg (by positivity) (hu01 x).1
    have hv_K : ∀ x ∈ K, v x = (N + 1 : ℝ) := fun x hx ↦ by simp [v, hu1 hx]
    have hv_compl : ∀ x, x ∉ U → v x = 0 := fun x hx ↦ by simp [v, hu0 hx]
    have hv_int : ∫ x, v x ∂AddCircle.haarAddCircle ≤ 1 / (N + 1 : ℝ) ^ 2 := by
      calc
        ∫ x, v x ∂AddCircle.haarAddCircle
            ≤ ∫ x, U.indicator (fun _ ↦ (N + 1 : ℝ)) x ∂AddCircle.haarAddCircle :=
              integral_mono_of_nonneg (ae_of_all _ hv_nonneg)
                ((integrable_const _).indicator hUopen.measurableSet) (ae_of_all _ fun x ↦ by
                  by_cases hx : x ∈ U
                  · simp only [indicator_of_mem hx, v, ContinuousMap.smul_apply, smul_eq_mul]
                    nlinarith [(hu01 x).2]
                  · simp [indicator_of_notMem hx, hv_compl x hx])
        _ = AddCircle.haarAddCircle.real U * (N + 1 : ℝ) := by
              rw [integral_indicator hUopen.measurableSet, setIntegral_const, smul_eq_mul]
        _ ≤ (1 / (N + 1 : ℝ) ^ 3) * (N + 1 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [measureReal_def]
              have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUlt.le
              rwa [ENNReal.toReal_ofReal (by positivity)] at hle
        _ = 1 / (N + 1 : ℝ) ^ 2 := by field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]
    obtain ⟨r, hr, hr_approx⟩ := exists_radius_herglotzIntegral_re_sub_lt v
    refine ⟨U, v, r, fun x hx ↦ ?_, hv_nonneg, hv_K, hv_compl, hv_int, hr, hr_approx⟩
    obtain ⟨y, hyK, hy⟩ := mem_iUnion₂.mp hx.2
    exact ⟨y, hyK, hy⟩
  choose U v r hUW hv_nonneg hv_K hv_compl hv_int hr hr_approx using hstep
  let g : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun N ↦
    ⟨fun ζ ↦ Complex.exp (-herglotzIntegral (v N) (r N) ζ),
      Complex.continuous_exp.comp
        (continuous_herglotzIntegral (v N) (by linarith [(hr N).1]) (hr N).2).neg⟩
  have hg_zero : ∀ N, ∫ᵛ ζ, g N ζ ∂[mulℂ; μ] = 0 := fun N ↦
    hker (exp_neg_mem_analyticTrigClosure
      (herglotzIntegral_mem_analyticTrigClosure (v N) (by linarith [(hr N).1]) (hr N).2))
  have hg_bound : ∀ N ζ, ‖g N ζ‖ ≤ 1 := fun N ζ ↦ by
    change ‖Complex.exp (-herglotzIntegral (v N) (r N) ζ)‖ ≤ 1
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (herglotzIntegral_re_nonneg (v N) (hv_nonneg N) (by linarith [(hr N).1]) (hr N).2 ζ))
  have hg_lim : ∀ ζ, Tendsto (fun N ↦ g N ζ) atTop
      (𝓝 (Kᶜ.indicator (fun _ ↦ (1 : ℂ)) ζ)) := fun ζ ↦ by
    by_cases hζ : ζ ∈ K
    · rw [indicator_of_notMem (by simpa using hζ), tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      change ‖Complex.exp (-herglotzIntegral (v N) (r N) ζ)‖ ≤ Real.exp (-(N : ℝ))
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp (hr_approx N ζ)).1, hv_K N ζ hζ])
    · rw [indicator_of_mem (by simpa using hζ)]
      have hH_zero : Tendsto (fun N ↦ herglotzIntegral (v N) (r N) ζ) atTop (𝓝 0) := by
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · have h0 : ∀ N, herglotzIntegral (v N) (r N) ζ = 0 := fun N ↦ by
            have hv0 : ∀ ξ, v N ξ = 0 := fun ξ ↦ hv_compl N ξ (fun hx ↦ (hUW N ξ hx).choose_spec.1)
            simp [herglotzIntegral, hv0]
          simp [h0]
        · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hKne
            (f := fun y ↦ ‖circleChar y - circleChar ζ‖)
            ((continuous_circleChar.sub continuous_const).norm.continuousOn)
          set δ : ℝ := ‖circleChar y₀ - circleChar ζ‖
          have hδpos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦
            hζ (injective_circleChar hEq ▸ hy₀))
          rw [tendsto_zero_iff_norm_tendsto_zero]
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
          have hev : ∀ᶠ N in atTop,
              ‖herglotzIntegral (v N) (r N) ζ‖ ≤ (8 / δ) * (1 / (N + 1 : ℝ) ^ 2) := by
            filter_upwards [eventually_ge_atTop N₀] with N hN
            have hinv : 1 / (N + 1 : ℝ) < δ / 2 := by
              have h1 : 2 / δ < (N + 1 : ℝ) := by
                have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
              rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              linarith [(div_lt_iff₀ hδpos).mp h1]
            have hpt : ∀ ξ : AddCircle (1 : ℝ),
                ‖herglotzKernel (r N) ξ ζ * (v N ξ : ℂ)‖ ≤ (8 / δ) * v N ξ := fun ξ ↦ by
              by_cases hξU : ξ ∈ U N
              · obtain ⟨y, hyK, hxy⟩ := hUW N ξ hξU
                have hdy : δ ≤ ‖circleChar y - circleChar ζ‖ := hmin hyK
                have hdx : δ / 2 ≤ ‖circleChar ξ - circleChar ζ‖ := by
                  have htri := norm_sub_le_norm_sub_add_norm_sub
                    (circleChar y) (circleChar ξ) (circleChar ζ)
                  rw [norm_sub_rev (circleChar y) (circleChar ξ)] at htri
                  linarith
                have hden : δ / 4 ≤ ‖circleChar ξ - (r N : ℂ) * circleChar ζ‖ := by
                  have hden_sq : (δ / 4) ^ 2 ≤ ‖circleChar ξ - (r N : ℂ) * circleChar ζ‖ ^ 2 := by
                    rw [norm_sub_mul_circleChar_sq]
                    have : (δ / 2) ^ 2 ≤ ‖circleChar ξ - circleChar ζ‖ ^ 2 := by nlinarith
                    nlinarith [(hr N).1, sq_nonneg (1 - r N)]
                  nlinarith [norm_nonneg (circleChar ξ - (r N : ℂ) * circleChar ζ)]
                have hnum : ‖circleChar ξ + (r N : ℂ) * circleChar ζ‖ ≤ 2 := by
                  calc
                    ‖circleChar ξ + (r N : ℂ) * circleChar ζ‖
                        ≤ ‖circleChar ξ‖ + ‖(r N : ℂ) * circleChar ζ‖ := norm_add_le _ _
                    _ = 1 + r N := by
                        rw [norm_circleChar, norm_mul, Complex.norm_real,
                          Real.norm_of_nonneg (by linarith [(hr N).1]), norm_circleChar, mul_one]
                    _ ≤ 2 := by linarith [(hr N).2]
                have hKbound : ‖herglotzKernel (r N) ξ ζ‖ ≤ 8 / δ := by
                  rw [herglotzKernel, norm_div]
                  calc
                    ‖circleChar ξ + (r N : ℂ) * circleChar ζ‖ /
                        ‖circleChar ξ - (r N : ℂ) * circleChar ζ‖
                        ≤ 2 / (δ / 4) := div_le_div₀ (by norm_num) hnum (by positivity) hden
                    _ = 8 / δ := by ring
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv_nonneg N ξ)]
                exact mul_le_mul_of_nonneg_right hKbound (hv_nonneg N ξ)
              · simp [hv_compl N ξ hξU]
            calc
              ‖herglotzIntegral (v N) (r N) ζ‖
                  ≤ ∫ ξ, ‖herglotzKernel (r N) ξ ζ * (v N ξ : ℂ)‖ ∂AddCircle.haarAddCircle :=
                    norm_integral_le_integral_norm _
              _ ≤ ∫ ξ, (8 / δ) * v N ξ ∂AddCircle.haarAddCircle :=
                    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                      ((integrable_of_continuous _ (v N).continuous).const_mul _) (ae_of_all _ hpt)
              _ = (8 / δ) * ∫ ξ, v N ξ ∂AddCircle.haarAddCircle := integral_const_mul _ _
              _ ≤ (8 / δ) * (1 / (N + 1 : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left (hv_int N) (by positivity)
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev ?_
          have hsq : Tendsto (fun N : ℕ ↦ 1 / (N + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
            simpa [div_pow] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
          simpa using hsq.const_mul (8 / δ)
      have hneg : Tendsto (fun N ↦ -herglotzIntegral (v N) (r N) ζ) atTop (𝓝 0) := by
        simpa using hH_zero.neg
      have hexp := (Complex.continuous_exp.tendsto 0).comp hneg
      simpa [g, Function.comp_def] using hexp
  have hlim_int : Tendsto (fun N ↦ ∫ᵛ ζ, g N ζ ∂[mulℂ; μ]) atTop
      (𝓝 (∫ᵛ ζ, Kᶜ.indicator (fun _ ↦ (1 : ℂ)) ζ ∂[mulℂ; μ])) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun N ↦ (g N).continuous.aestronglyMeasurable)
      ⟨1, Eventually.of_forall fun N ↦ ae_of_all _ (hg_bound N)⟩ (ae_of_all _ hg_lim)
  have hKc : ∫ᵛ ζ, Kᶜ.indicator (fun _ ↦ (1 : ℂ)) ζ ∂[mulℂ; μ] = 0 :=
    tendsto_nhds_unique hlim_int (by simp [hg_zero])
  have hμKc : μ Kᶜ = 0 := by
    rw [VectorMeasure.integral_indicator hK.measurableSet.compl,
      VectorMeasure.setIntegral_const] at hKc
    simpa [mulℂ] using hKc
  have hμuniv : μ Set.univ = 0 := by
    have h1 : ∫ᵛ ζ, (1 : ℂ) ∂[mulℂ; μ] = μ Set.univ := by
      rw [VectorMeasure.integral_const]; simp [mulℂ]
    rw [← h1]; simpa using hμ 0
  have hadd : μ K + μ Kᶜ = μ Set.univ := by
    rw [← VectorMeasure.of_union disjoint_compl_right hK.measurableSet hK.measurableSet.compl,
      union_compl_self]
  rw [hμKc, add_zero, hμuniv] at hadd
  exact hadd

private lemma signed_apply_eq_zero_of_compact_eq_zero (s : SignedMeasure (AddCircle (1 : ℝ)))
    {E : Set (AddCircle (1 : ℝ))} (hE : MeasurableSet E)
    (hK : ∀ K ⊆ E, IsCompact K → s K = 0) : s E = 0 := by
  set m₁ := s.toJordanDecomposition.posPart
  set m₂ := s.toJordanDecomposition.negPart
  have hKeq : ∀ K ⊆ E, IsCompact K → m₁ K = m₂ K := fun K hKE hKc ↦ by
    have h0 := hK K hKE hKc
    rw [s.apply_eq_posPart_real_sub_negPart_real hKc.measurableSet] at h0
    have hreal : m₁.real K = m₂.real K := sub_eq_zero.mp h0
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top m₁ K) (measure_ne_top m₂ K)] at hreal
  have hEq : m₁ E = m₂ E := le_antisymm
    (le_of_forall_lt fun r hr ↦ by
      obtain ⟨K, hKE, hKc, hKr⟩ :=
        MeasurableSet.exists_lt_isCompact_of_ne_top hE (measure_ne_top m₁ E) hr
      exact hKr.trans_le ((hKeq K hKE hKc).le.trans (measure_mono hKE)))
    (le_of_forall_lt fun r hr ↦ by
      obtain ⟨K, hKE, hKc, hKr⟩ :=
        MeasurableSet.exists_lt_isCompact_of_ne_top hE (measure_ne_top m₂ E) hr
      exact hKr.trans_le ((hKeq K hKE hKc).symm.le.trans (measure_mono hKE)))
  rw [s.apply_eq_posPart_real_sub_negPart_real hE, measureReal_def, measureReal_def, hEq, sub_self]

private lemma absolutelyContinuous_of_integral_fourier_nat_eq_zero
    (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (hμ : ∀ k : ℕ, ∫ᵛ x, fourier (k : ℤ) x ∂[mulℂ; μ] = 0) :
    μ ≪ᵥ (AddCircle.haarAddCircle (T := 1)).toENNRealVectorMeasure := by
  intro E hE0
  by_cases hE : MeasurableSet E; swap
  · exact VectorMeasure.not_measurable μ hE
  have hEhaar : AddCircle.haarAddCircle E = 0 := by
    simpa [Measure.toENNRealVectorMeasure_apply_measurable hE] using hE0
  have hcomp : ∀ K ⊆ E, IsCompact K → μ K = 0 := fun K hKE hK ↦
    measure_compact_eq_zero_of_integral_fourier_nat_eq_zero μ hμ hK
      (measure_mono_null hKE hEhaar)
  have hre0 : μ.re E = 0 := signed_apply_eq_zero_of_compact_eq_zero μ.re hE
    fun K hKE hK ↦ congrArg Complex.re (hcomp K hKE hK)
  have him0 : μ.im E = 0 := signed_apply_eq_zero_of_compact_eq_zero μ.im hE
    fun K hKE hK ↦ congrArg Complex.im (hcomp K hKE hK)
  rw [← Complex.re_add_im (μ E)]
  change (μ.re E : ℂ) + (μ.im E : ℂ) * Complex.I = 0
  rw [hre0, him0]; simp

private lemma variation_absolutelyContinuous_of_ac {X : Type*} [MeasurableSpace X]
    {μ : ComplexMeasure X} {ν : Measure X} (h : μ ≪ᵥ ν.toENNRealVectorMeasure) :
    μ.variation ≪ ν := by
  intro s hs
  set t := toMeasurable ν s
  have ht : MeasurableSet t := measurableSet_toMeasurable ν s
  have ht0 : ν t = 0 := by rwa [measure_toMeasurable]
  have hres : μ.restrict t = 0 := by
    ext u hu
    rw [VectorMeasure.restrict_apply _ ht hu, zero_apply]
    refine h ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable (hu.inter ht)]
    exact measure_mono_null inter_subset_right ht0
  have hvt : μ.variation t = 0 := by
    calc
      μ.variation t = (μ.variation.restrict t) Set.univ := (Measure.restrict_apply_univ t).symm
      _ = (μ.restrict t).variation Set.univ := by rw [VectorMeasure.variation_restrict ht]
      _ = 0 := by rw [hres]; simp
  exact measure_mono_null (subset_toMeasurable ν s) hvt

/-! ### Public F. and M. Riesz theorems -/

/-- **F. and M. Riesz theorem (nonnegative-index vanishing)**: if a complex Borel measure `μ`
on `AddCircle (1 : ℝ)` satisfies `μ.circleFourierCoeff n = 0` for all `n : ℕ`, then `μ` is
absolutely continuous with respect to normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_nonneg
    (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (hμ : ∀ n : ℕ, μ.circleFourierCoeff (n : ℤ) = 0) :
    μ ≪ᵥ (AddCircle.haarAddCircle (T := 1)).toENNRealVectorMeasure := by
  let e : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := MeasurableEquiv.neg _
  let μ' : ComplexMeasure (AddCircle (1 : ℝ)) := μ.map e
  have hμ' : ∀ k : ℕ, ∫ᵛ x, fourier (k : ℤ) x ∂[mulℂ; μ'] = 0 := fun k ↦ by
    rw [VectorMeasure.integral_map_equiv e]
    have hfn : (fun x : AddCircle (1 : ℝ) ↦ fourier (T := (1 : ℝ)) (k : ℤ) (e x)) =
        fun x ↦ fourier (T := (1 : ℝ)) (-(k : ℤ)) x := by
      ext x; change fourier (k : ℤ) (-x) = fourier (-(k : ℤ)) x; simp [fourier_apply]
    rw [hfn]; exact hμ k
  have hac' := absolutelyContinuous_of_integral_fourier_nat_eq_zero μ' hμ'
  intro E hE0
  by_cases hE : MeasurableSet E; swap
  · exact VectorMeasure.not_measurable μ hE
  have hEhaar : AddCircle.haarAddCircle E = 0 := by
    simpa [Measure.toENNRealVectorMeasure_apply_measurable hE] using hE0
  have hneg_meas : MeasurableSet (-E) := hE.neg
  have h0 := hac' (by
    rw [Measure.toENNRealVectorMeasure_apply_measurable hneg_meas, Measure.measure_neg]
    exact hEhaar)
  have hpre : e ⁻¹' (-E) = E := by ext x; simp [e]
  simpa [μ', VectorMeasure.map_apply _ e.measurable hneg_meas, hpre] using h0

/-- **F. and M. Riesz theorem (negative-index vanishing)**: if a complex Borel measure `μ`
on `AddCircle (1 : ℝ)` satisfies `μ.circleFourierCoeff n = 0` for all `n < 0`, then `μ` is
absolutely continuous with respect to normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_lt_zero
    (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (hμ : ∀ n : ℤ, n < 0 → μ.circleFourierCoeff n = 0) :
    μ ≪ᵥ (AddCircle.haarAddCircle (T := 1)).toENNRealVectorMeasure := by
  let μ' : ComplexMeasure (AddCircle (1 : ℝ)) := μ.withDensity (fourier (1 : ℤ)) mulℂ
  set μ₁ := μ.re.toJordanDecomposition.posPart
  set μ₂ := μ.re.toJordanDecomposition.negPart
  set ν₁ := μ.im.toJordanDecomposition.posPart
  set ν₂ := μ.im.toJordanDecomposition.negPart
  have hf1 : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x) μ₁ :=
    integrable_of_continuous _ (fourier (1 : ℤ)).continuous
  have hf2 : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x) μ₂ :=
    integrable_of_continuous _ (fourier (1 : ℤ)).continuous
  have hf3 : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x * Complex.I) ν₁ :=
    integrable_of_continuous _ ((fourier (1 : ℤ)).continuous.mul continuous_const)
  have hf4 : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x * Complex.I) ν₂ :=
    integrable_of_continuous _ ((fourier (1 : ℤ)).continuous.mul continuous_const)
  have hμ'_dec : μ' =
      μ₁.withDensityᵥ (fun x ↦ fourier (1 : ℤ) x) - μ₂.withDensityᵥ (fun x ↦ fourier (1 : ℤ) x) +
      ν₁.withDensityᵥ (fun x ↦ fourier (1 : ℤ) x * Complex.I) -
      ν₂.withDensityᵥ (fun x ↦ fourier (1 : ℤ) x * Complex.I) := by
    ext s hs
    rw [VectorMeasure.withDensity_apply (integrable_of_continuous_circle μ (fourier 1)),
      ← VectorMeasure.integral_indicator hs,
      integral_mul_eq_four_parts μ (hf1.indicator hs) (hf2.indicator hs)
        ((integrable_of_continuous _ (fourier (1 : ℤ)).continuous).indicator hs)
        ((integrable_of_continuous _ (fourier (1 : ℤ)).continuous).indicator hs)]
    simp only [sub_apply, add_apply, withDensityᵥ_apply hf1 hs, withDensityᵥ_apply hf2 hs,
      withDensityᵥ_apply hf3 hs, withDensityᵥ_apply hf4 hs, integral_indicator hs,
      integral_mul_const]
    ring
  have hμ' : ∀ k : ℕ, ∫ᵛ x, fourier (k : ℤ) x ∂[mulℂ; μ'] = 0 := fun k ↦ by
    have hi₁ := integrable_of_continuous_circle
      (μ₁.withDensityᵥ (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x)) (fourier (k : ℤ))
    have hi₂ := integrable_of_continuous_circle
      (μ₂.withDensityᵥ (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x)) (fourier (k : ℤ))
    have hi₃ := integrable_of_continuous_circle
      (ν₁.withDensityᵥ (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x * Complex.I))
      (fourier (k : ℤ))
    have hi₄ := integrable_of_continuous_circle
      (ν₂.withDensityᵥ (fun x : AddCircle (1 : ℝ) ↦ fourier (1 : ℤ) x * Complex.I))
      (fourier (k : ℤ))
    rw [hμ'_dec,
      VectorMeasure.integral_sub_vectorMeasure ((hi₁.sub_vectorMeasure hi₂).add_vectorMeasure hi₃)
        hi₄,
      VectorMeasure.integral_add_vectorMeasure (hi₁.sub_vectorMeasure hi₂) hi₃,
      VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂,
      integral_mul_withDensityᵥ μ₁ hf1 hi₁, integral_mul_withDensityᵥ μ₂ hf2 hi₂,
      integral_mul_withDensityᵥ ν₁ hf3 hi₃, integral_mul_withDensityᵥ ν₂ hf4 hi₄]
    have hmul : ∀ x : AddCircle (1 : ℝ),
        fourier (k : ℤ) x * fourier (1 : ℤ) x = fourier ((k + 1 : ℕ) : ℤ) x := fun x ↦ by
      rw [← fourier_add, Nat.cast_add, Nat.cast_one]
    have hmulI : ∀ x : AddCircle (1 : ℝ),
        fourier (k : ℤ) x * (fourier (1 : ℤ) x * Complex.I) =
          fourier ((k + 1 : ℕ) : ℤ) x * Complex.I := fun x ↦ by rw [← mul_assoc, hmul]
    simp_rw [hmul, hmulI, integral_mul_const]
    have htarget : ∫ᵛ x, fourier ((k + 1 : ℕ) : ℤ) x ∂[mulℂ; μ] = 0 := by
      simpa [circleFourierCoeff_def] using hμ (-(k + 1 : ℕ) : ℤ) (by omega)
    rw [integral_mul_eq_four_parts_of_continuous μ (fourier ((k + 1 : ℕ) : ℤ))] at htarget
    linear_combination htarget
  have hvar' : μ'.variation ≪ AddCircle.haarAddCircle :=
    variation_absolutelyContinuous_of_ac
      (absolutelyContinuous_of_integral_fourier_nat_eq_zero μ' hμ')
  have hvar_eq : μ'.variation = μ.variation := by
    have hi : μ.Integrable (fourier (1 : ℤ)) := integrable_of_continuous_circle μ (fourier 1)
    rw [VectorMeasure.variation_withDensity hi (fun x y ↦ by simp [mulℂ]),
      VectorMeasure.variation_transpose_eq μ mulℂ (fun x y ↦ by simp [mulℂ])]
    have hone : (fun x : AddCircle (1 : ℝ) ↦ ‖fourier (1 : ℤ) x‖ₑ) = 1 := by
      ext x; rw [fourier_one]; simp
    rw [hone, withDensity_one]
  intro E hE0
  by_cases hE : MeasurableSet E; swap
  · exact VectorMeasure.not_measurable μ hE
  have hEhaar : AddCircle.haarAddCircle E = 0 := by
    simpa [Measure.toENNRealVectorMeasure_apply_measurable hE] using hE0
  have hμvar : μ.variation E = 0 := by rw [← hvar_eq]; exact hvar' hEhaar
  have hle := μ.eNorm_measure_le_variation E
  rw [hμvar, nonpos_iff_eq_zero, eNorm_eq_zero] at hle
  exact hle

/-- Total-variation form of the F. and M. Riesz theorem when `μ.circleFourierCoeff n = 0`
for all `n ≥ 0`. -/
theorem variation_absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_nonneg
    (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (hμ : ∀ n : ℕ, μ.circleFourierCoeff (n : ℤ) = 0) :
    μ.variation ≪ AddCircle.haarAddCircle :=
  variation_absolutelyContinuous_of_ac
    (absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_nonneg μ hμ)

/-- Total-variation form of the F. and M. Riesz theorem when `μ.circleFourierCoeff n = 0`
for all `n < 0`. -/
theorem variation_absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_lt_zero
    (μ : ComplexMeasure (AddCircle (1 : ℝ)))
    (hμ : ∀ n : ℤ, n < 0 → μ.circleFourierCoeff n = 0) :
    μ.variation ≪ AddCircle.haarAddCircle :=
  variation_absolutelyContinuous_of_ac
    (absolutelyContinuous_haarAddCircle_of_circleFourierCoeff_eq_zero_of_lt_zero μ hμ)

end MeasureTheory.ComplexMeasure
