module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Complex Standard Gaussian, Mutual Information Chain Rule, and UatF Lower Bound

This module develops the complex standard normal distribution
`InformationTheory.complexStdGaussian`, the mutual information chain rule for independent random
variables and finite mutually independent families, and the complex Gaussian "Use-and-then-Forget"
(UatF) mutual information lower bound together with its zero-gain base case and AWGN sharpness
theorems.

## Main declarations

* `InformationTheory.complexStdGaussian`, `InformationTheory.complexStdGaussian_def`,
  `InformationTheory.instIsProbabilityMeasureComplexStdGaussian`,
  `InformationTheory.instIsGaussianComplexStdGaussian`,
  `InformationTheory.memLp_id_complexStdGaussian`,
  `InformationTheory.integral_id_complexStdGaussian`,
  `InformationTheory.integral_norm_sq_complexStdGaussian`,
  `InformationTheory.complexStdGaussian_eq_withDensity`,
  `InformationTheory.lintegral_exp_sub_complexStdGaussian`,
  `InformationTheory.integral_exp_sub_complexStdGaussian`: circularly symmetric standard complex
  normal distribution $\mathcal{CN}(0, 1)$ on `ℂ`, its Lebesgue density, moments, and Gaussian
  exponential tilt identity.
* `InformationTheory.mutualInfoRV_prod_left_of_indepFun`,
  `InformationTheory.mutualInfoRV_fin_eq_sum_cond_of_iIndepFun`: binary and finite-product mutual
  information chain rules under input independence.
* `InformationTheory.mutualInfoRV_complexGaussian_add_uncorrelated_ge`,
  `InformationTheory.mutualInfoRV_complexGaussian_add_uncorrelated_ge_of_le`,
  `InformationTheory.logb_two_le_toReal_mutualInfoRV_complexGaussian_add_uncorrelated`,
  `InformationTheory.mutualInfoRV_ne_top_of_add_complexGaussian`: complex Gaussian UatF mutual
  information lower bound in nats and bits for a standard complex Gaussian signal corrupted by
  uncorrelated finite-power noise, and mutual information finiteness under additive complex
  Gaussian noise.
* `InformationTheory.mutualInfoRV_complexGaussian_add_indepFun_zero_gain`,
  `InformationTheory.mutualInfoRV_complexGaussian_awgn_eq`,
  `InformationTheory.mutualInfoRV_complexGaussian_awgn_prod_eq`: zero-gain base case and
  exact scalar/vector AWGN capacity sharpness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Complex standard normal distribution -/

section ComplexStdGaussian

/-- The **standard circularly symmetric complex normal distribution** $\mathcal{CN}(0, 1)$ on `ℂ`,
defined as the single-coordinate projection of the one-dimensional proper complex Gaussian law
`properComplexGaussianMeasure (0 : Unit → ℂ) 1`. -/
noncomputable def complexStdGaussian : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun z ↦ z ())

/-- Definitional unfolding of `complexStdGaussian`. -/
theorem complexStdGaussian_def :
    complexStdGaussian = (properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun z ↦ z ()) :=
  (rfl)

/-- `complexStdGaussian` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureComplexStdGaussian :
    IsProbabilityMeasure complexStdGaussian := by
  rw [complexStdGaussian_def]
  infer_instance

/-- `complexStdGaussian` is a Gaussian measure on `ℂ` (viewed as a real vector space). -/
instance instIsGaussianComplexStdGaussian : IsGaussian complexStdGaussian := by
  let L : (Unit → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj ()
  change IsGaussian ((properComplexGaussianMeasure (0 : Unit → ℂ) 1).map L)
  infer_instance

/-- The identity map on `ℂ` belongs to `L^p(complexStdGaussian)` for every `p ≠ ∞`. -/
theorem memLp_id_complexStdGaussian (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (id : ℂ → ℂ) p complexStdGaussian :=
  IsGaussian.memLp_id _ p hp

/-- The mean of `complexStdGaussian` is zero: `∫ z : ℂ, z ∂complexStdGaussian = 0`. -/
@[simp, grind =]
theorem integral_id_complexStdGaussian :
    ∫ z : ℂ, z ∂complexStdGaussian = 0 := by
  rw [complexStdGaussian_def, integral_map (measurable_pi_apply ()).aemeasurable
    (by fun_prop)]
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()).integral_comp_comm
      (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : Unit → ℂ) 1))

/-- The second moment of `complexStdGaussian` equals `1`:
`∫ z : ℂ, ‖z‖ ^ 2 ∂complexStdGaussian = 1`. -/
@[simp, grind =]
theorem integral_norm_sq_complexStdGaussian :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂complexStdGaussian = 1 := by
  rw [complexStdGaussian_def, integral_map (measurable_pi_apply ()).aemeasurable
    (by fun_prop)]
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
    (C := (1 : Matrix Unit Unit ℂ)) Matrix.PosSemidef.one ()
  simpa using h

private lemma posDef_ofReal_smul_one_unit {εSq : ℝ} (hε : 0 < εSq) :
    ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ)).PosDef := by
  have heq : (εSq : ℂ) • (1 : Matrix Unit Unit ℂ) = Matrix.diagonal (fun _ ↦ (εSq : ℂ)) := by
    ext i j
    simp
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨hε, rfl⟩

private lemma properComplexGaussianPDFReal_unit (c s : ℂ) {εSq : ℝ} (hε : 0 < εSq) :
    properComplexGaussianPDFReal (fun _ : Unit ↦ c) ((εSq : ℂ) • 1) (fun _ : Unit ↦ s) =
      Real.exp (-(‖s - c‖ ^ 2 / εSq)) / (Real.pi * εSq) := by
  have hC := posDef_ofReal_smul_one_unit hε
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC]
  have hεc : (εSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hinv : ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ))⁻¹ =
      (εSq⁻¹ : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    simp [hεc]
  have hdet : ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ)).det = (εSq : ℂ) := by
    rw [Matrix.det_smul, Fintype.card_unit, pow_one, Matrix.det_one, mul_one]
  have hquad :
      (star (fun _ : Unit ↦ s - c) ⬝ᵥ ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ))⁻¹ *ᵥ
        (fun _ : Unit ↦ s - c)).re = ‖s - c‖ ^ 2 / εSq := by
    have hconj : star (s - c) * ((εSq⁻¹ : ℂ) * (s - c)) =
        (((‖s - c‖ ^ 2 / εSq : ℝ)) : ℂ) := by
      calc star (s - c) * ((εSq⁻¹ : ℂ) * (s - c))
          = (εSq⁻¹ : ℂ) * (star (s - c) * (s - c)) := by ring
        _ = (εSq⁻¹ : ℂ) * ((‖s - c‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        _ = ((‖s - c‖ ^ 2 / εSq : ℝ) : ℂ) := by push_cast; ring
    have hsum_dot : (star (fun _ : Unit ↦ s - c) ⬝ᵥ
        ((εSq⁻¹ : ℂ) • (1 : Matrix Unit Unit ℂ)) *ᵥ (fun _ : Unit ↦ s - c)) =
        star (s - c) * ((εSq⁻¹ : ℂ) * (s - c)) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hinv, hsum_dot, hconj, Complex.ofReal_re]
  rw [hdet, Complex.ofReal_re, Fintype.card_unit, pow_one]
  congr 1; congr 1
  change -((star (fun _ : Unit ↦ s - c) ⬝ᵥ ((εSq : ℂ) • 1)⁻¹ *ᵥ (fun _ : Unit ↦ s - c)).re) =
    -(‖s - c‖ ^ 2 / εSq)
  rw [hquad]

/-- `complexStdGaussian` has Lebesgue density `s ↦ exp (-‖s‖ ^ 2) / π` on `ℂ`. -/
theorem complexStdGaussian_eq_withDensity :
    complexStdGaussian =
      volume.withDensity (fun s : ℂ ↦ ENNReal.ofReal (Real.exp (-(‖s‖ ^ 2)) / Real.pi)) := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  have hdens : properComplexGaussianMeasure (0 : Unit → ℂ) 1 =
      volume.withDensity (properComplexGaussianPDF 0 1) :=
    properComplexGaussianMeasure_eq_withDensity (0 : Unit → ℂ) Matrix.PosDef.one
  have he_map : (volume.withDensity (properComplexGaussianPDF 0 1)).map e =
      volume.withDensity (fun s : ℂ ↦ properComplexGaussianPDF 0 1 (e.symm s)) := by
    rw [e.map_withDensity, (volume_preserving_funUnique Unit ℂ).map_eq]
  rw [complexStdGaussian_def]
  change (properComplexGaussianMeasure (0 : Unit → ℂ) 1).map e = _
  rw [hdens, he_map]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [properComplexGaussianPDF_eq_ofReal]
  have h1 := properComplexGaussianPDFReal_unit 0 s zero_lt_one
  simp only [Complex.ofReal_one, one_smul, sub_zero, div_one, mul_one] at h1
  change ENNReal.ofReal (properComplexGaussianPDFReal 0 1 (fun _ : Unit ↦ s)) = _
  rw [show (0 : Unit → ℂ) = fun _ : Unit ↦ (0 : ℂ) from rfl, h1]

/-- Extended-nonnegative Gaussian exponential tilt integral under `complexStdGaussian`:
`∫⁻ s, ENNReal.ofReal (exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)) ∂complexStdGaussian = ENNReal.ofReal εSq`.
-/
theorem lintegral_exp_sub_complexStdGaussian (c : ℂ) {εSq : ℝ} (hε : 0 < εSq) :
    ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)) ∂complexStdGaussian =
      ENNReal.ofReal εSq := by
  rw [complexStdGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hmul : (fun s : ℂ ↦ ENNReal.ofReal (Real.exp (-(‖s‖ ^ 2)) / Real.pi) *
      ENNReal.ofReal (Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq))) =
      fun s : ℂ ↦ ENNReal.ofReal εSq * properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
        (fun _ : Unit ↦ s) := by
    funext s
    rw [← ENNReal.ofReal_mul (by positivity), properComplexGaussianPDF_eq_ofReal,
      ← ENNReal.ofReal_mul hε.le, properComplexGaussianPDFReal_unit c s hε]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have he : Real.exp (-(‖s‖ ^ 2)) * Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq) =
        Real.exp (-(‖s - c‖ ^ 2 / εSq)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (Real.exp (-(‖s‖ ^ 2)) / Real.pi) * Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)
        = (Real.exp (-(‖s‖ ^ 2)) * Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)) / Real.pi := by ring
      _ = Real.exp (-(‖s - c‖ ^ 2 / εSq)) / Real.pi := by rw [he]
      _ = εSq * (Real.exp (-(‖s - c‖ ^ 2 / εSq)) / (Real.pi * εSq)) := by
          field_simp [hε.ne', hpi]
  change ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (-(‖s‖ ^ 2)) / Real.pi) *
      ENNReal.ofReal (Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)) ∂volume = ENNReal.ofReal εSq
  rw [hmul, lintegral_const_mul _ (by fun_prop)]
  have hvol : ∫⁻ s : ℂ, properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
      (fun _ : Unit ↦ s) ∂volume =
      ∫⁻ z : Unit → ℂ, properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1) z ∂volume := by
    have hv := (volume_preserving_funUnique Unit ℂ).symm
    have hl := hv.lintegral_comp
      (measurable_properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1))
    have hpt : (fun s : ℂ ↦ properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
        (fun _ : Unit ↦ s)) =
        fun s : ℂ ↦ properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
          (Equiv.funUnique Unit ℂ |>.symm s) := by
      funext s
      congr 1
    rw [hpt]
    exact hl
  rw [hvol, lintegral_properComplexGaussianPDF_eq_one _ (posDef_ofReal_smul_one_unit hε), mul_one]

/-- Gaussian exponential tilt integral under `complexStdGaussian`: for any `c : ℂ` and `εSq > 0`,
`∫ s : ℂ, Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq) ∂complexStdGaussian = εSq`. -/
theorem integral_exp_sub_complexStdGaussian (c : ℂ) {εSq : ℝ} (hε : 0 < εSq) :
    ∫ s : ℂ, Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq) ∂complexStdGaussian = εSq := by
  have hl := lintegral_exp_sub_complexStdGaussian c hε
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop), hl, ENNReal.toReal_ofReal hε.le]

end ComplexStdGaussian

/-! ### 2. Mutual information chain rule for independent inputs -/

section ChainRule

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfoRV_comp_measurableEquiv_left {Ω α₁ α₂ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α₁} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e : α₁ ≃ᵐ α₂) :
    mutualInfoRV (e ∘ X) Y P = mutualInfoRV X Y P := by
  let e' : α₁ × β ≃ᵐ α₂ × β := e.prodCongr (.refl β)
  have hmap : (P.map fun ω ↦ (e (X ω), Y ω)) = (P.map fun ω ↦ (X ω, Y ω)).map e' := by
    rw [AEMeasurable.map_map_of_aemeasurable e'.measurable.aemeasurable (hX.prodMk hY)]
    rfl
  have hfst : (P.map fun ω ↦ (X ω, Y ω)).fst.map e = P.map (e ∘ X) := by
    rw [Measure.fst_map_prodMk₀ hX hY,
      AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hX]
  have hsnd : (P.map fun ω ↦ (X ω, Y ω)).snd.map id = P.map Y := by
    rw [Measure.snd_map_prodMk₀ hX hY, Measure.map_id]
  have hprod : ((P.map fun ω ↦ (X ω, Y ω)).fst.prod (P.map fun ω ↦ (X ω, Y ω)).snd).map e' =
      (P.map (e ∘ X)).prod (P.map Y) := by
    have he'_coe : (⇑e' : α₁ × β → α₂ × β) = Prod.map e id := rfl
    rw [he'_coe, ← Measure.map_prod_map _ _ e.measurable measurable_id, hfst, hsnd]
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def]
  change klDiv (P.map fun ω ↦ (e (X ω), Y ω))
      ((P.map fun ω ↦ (e (X ω), Y ω)).fst.prod (P.map fun ω ↦ (e (X ω), Y ω)).snd) = _
  have h_eX : AEMeasurable (fun ω ↦ e (X ω)) P := e.measurable.aemeasurable.comp_aemeasurable hX
  rw [Measure.fst_map_prodMk₀ h_eX hY, Measure.snd_map_prodMk₀ h_eX hY,
    hmap, show (fun ω ↦ e (X ω)) = e ∘ X from rfl, ← hprod, klDiv_map_measurableEquiv]

private lemma mutualInfoRV_comp_measurableEquiv_right {Ω α β₁ β₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β₁}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e : β₁ ≃ᵐ β₂) :
    mutualInfoRV X (e ∘ Y) P = mutualInfoRV X Y P := by
  rw [mutualInfoRV_comm hX (e.measurable.aemeasurable.comp_aemeasurable hY),
    mutualInfoRV_comp_measurableEquiv_left hY hX e, mutualInfoRV_comm hY hX]

private lemma map_reassoc_prod_prod {α₁ α₂ β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    (ν₁ : Measure α₁) (ν₂ : Measure α₂) (ν₃ : Measure β)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    ((ν₁.prod ν₂).prod ν₃).map
        (fun p : (α₁ × α₂) × β ↦ ((p.1.1, p.2), p.1.2)) =
      (ν₁.prod ν₃).prod ν₂ := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hm : Measurable (fun p : (α₁ × α₂) × β ↦ ((p.1.1, p.2), p.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  rw [Measure.map_apply hm (hs.prod ht), ← lintegral_indicator_one (hm (hs.prod ht))]
  have hind : (fun p : (α₁ × α₂) × β ↦
      (((fun p : (α₁ × α₂) × β ↦ ((p.1.1, p.2), p.1.2)) ⁻¹' s ×ˢ t).indicator
        (fun _ ↦ (1 : ℝ≥0∞))) p) =
      fun p : (α₁ × α₂) × β ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1, p.2) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1.2 := by
    funext ⟨⟨x₁, x₂⟩, y⟩
    by_cases h1 : (x₁, y) ∈ s <;> by_cases h2 : x₂ ∈ t <;> simp [h1, h2]
  have hm_prod : Measurable (fun p : (α₁ × α₂) × β ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1, p.2) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1.2) :=
    ((measurable_const.indicator hs).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_const.indicator ht).comp (measurable_snd.comp measurable_fst))
  change ∫⁻ p : (α₁ × α₂) × β,
      (((fun p : (α₁ × α₂) × β ↦ ((p.1.1, p.2), p.1.2)) ⁻¹' s ×ˢ t).indicator
        (fun _ ↦ (1 : ℝ≥0∞))) p ∂((ν₁.prod ν₂).prod ν₃) = _
  rw [hind, lintegral_prod _ hm_prod.aemeasurable]
  have h1 : ∀ p : α₁ × α₂,
      ∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, y) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 ∂ν₃ =
        (∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, y) ∂ν₃) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := fun p ↦
    lintegral_mul_const _ (measurable_const.indicator (hs.preimage measurable_prodMk_left))
  simp_rw [h1]
  have hm1 : Measurable (fun x₁ : α₁ ↦
      ∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₁, y) ∂ν₃) :=
    (measurable_const.indicator hs).lintegral_prod_right'
  have hm12 : Measurable (fun p : α₁ × α₂ ↦
      (∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, y) ∂ν₃) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) :=
    (hm1.comp measurable_fst).mul ((measurable_const.indicator ht).comp measurable_snd)
  rw [lintegral_prod _ hm12.aemeasurable]
  have h2 : ∀ x₁ : α₁,
      ∫⁻ x₂ : α₂, (∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₁, y) ∂ν₃) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) x₂ ∂ν₂ =
        (∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₁, y) ∂ν₃) * ν₂ t := fun x₁ ↦ by
    rw [lintegral_const_mul _ (measurable_const.indicator ht),
      lintegral_indicator_const ht, one_mul]
  simp_rw [h2, lintegral_mul_const _ hm1]
  congr 1
  rw [← lintegral_prod _ (measurable_const.indicator hs).aemeasurable,
    lintegral_indicator_const hs, one_mul]

/-- **Mutual information chain rule for independent inputs**: when `X₁` and `X₂` are independent
under a probability measure `P`,
`I(X₁, X₂; Y) = I(X₁; Y) + I(X₂; Y, X₁)`. -/
theorem mutualInfoRV_prod_left_of_indepFun {Ω α₁ α₂ β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y : Ω → β}
    (hX1 : AEMeasurable X₁ P) (hX2 : AEMeasurable X₂ P) (hY : AEMeasurable Y P)
    (hind : X₁ ⟂ᵢ[P] X₂) :
    mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P =
      mutualInfoRV X₁ Y P + mutualInfoRV X₂ (fun ω ↦ (Y ω, X₁ ω)) P := by
  let e : (α₁ × α₂) × β ≃ᵐ (α₁ × β) × α₂ :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst) }
  let μ : Measure ((α₁ × α₂) × β) := P.map fun ω ↦ ((X₁ ω, X₂ ω), Y ω)
  let ρ : Measure ((α₁ × β) × α₂) := P.map fun ω ↦ ((X₁ ω, Y ω), X₂ ω)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hmap_lhs : μ.map e = ρ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable ((hX1.prodMk hX2).prodMk hY)]
    rfl
  have hprod_ind : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁).prod (P.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX1 hX2).mp hind
  have hfst_lhs : μ.fst = (P.map X₁).prod (P.map X₂) := by
    rw [Measure.fst_map_prodMk₀ (hX1.prodMk hX2) hY, hprod_ind]
  have hsnd_lhs : μ.snd = P.map Y := Measure.snd_map_prodMk₀ (hX1.prodMk hX2) hY
  have hmap_ref : (μ.fst.prod μ.snd).map e = ((P.map X₁).prod (P.map Y)).prod (P.map X₂) := by
    rw [hfst_lhs, hsnd_lhs]
    exact map_reassoc_prod_prod (P.map X₁) (P.map X₂) (P.map Y)
  have hfst_ρ : ρ.fst = P.map fun ω ↦ (X₁ ω, Y ω) :=
    Measure.fst_map_prodMk₀ (hX1.prodMk hY) hX2
  have hsnd_ρ : ρ.snd = P.map X₂ := Measure.snd_map_prodMk₀ (hX1.prodMk hY) hX2
  have hswap : mutualInfoRV X₂ (fun ω ↦ (Y ω, X₁ ω)) P =
      mutualInfoRV (fun ω ↦ (X₁ ω, Y ω)) X₂ P := by
    rw [mutualInfoRV_comm hX2 (hY.prodMk hX1)]
    exact (mutualInfoRV_comp_measurableEquiv_left (hY.prodMk hX1) hX2
      MeasurableEquiv.prodComm).symm
  rw [mutualInfoRV_def, mutualInfo_def]
  change klDiv μ (μ.fst.prod μ.snd) = _
  rw [← klDiv_map_measurableEquiv μ (μ.fst.prod μ.snd) e, hmap_lhs, hmap_ref,
    klDiv_prod_eq_mutualInfo_add ρ ((P.map X₁).prod (P.map Y)) (P.map X₂),
    hsnd_ρ, klDiv_self, add_zero, hfst_ρ]
  have hmi1 : mutualInfo ρ = mutualInfoRV (fun ω ↦ (X₁ ω, Y ω)) X₂ P := by
    rw [mutualInfoRV_def, mutualInfo_def, hfst_ρ, hsnd_ρ]
  have hkl2 : klDiv (P.map fun ω ↦ (X₁ ω, Y ω)) ((P.map X₁).prod (P.map Y)) =
      mutualInfoRV X₁ Y P := by
    rw [mutualInfoRV_def, mutualInfo_def, ← Measure.fst_map_prodMk₀ hX1 hY,
      ← Measure.snd_map_prodMk₀ hX1 hY]
  rw [hmi1, hkl2, add_comm, hswap]

private lemma mutualInfoRV_subsingleton_left {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [Subsingleton α]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV X Y P = 0 := by
  rw [mutualInfoRV_eq_zero_iff_indepFun hX hY, IndepFun_iff_Indep]
  have hm : MeasurableSpace.comap X inferInstance = (⊥ : MeasurableSpace Ω) := by
    refine le_antisymm ?_ bot_le
    rintro s ⟨t, _, rfl⟩
    rcases Set.eq_empty_or_nonempty t with rfl | ⟨a, ha⟩
    · simp [MeasurableSet.empty]
    · have ht : t = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x a ▸ ha
      simp [ht, MeasurableSet.univ]
  rw [hm]
  exact indep_bot_left _

/-- **Finite-product mutual information chain rule**: for a finite mutually independent family
`X : ∀ i : Fin n, Ω → α i` under a probability measure `P` and any `Y : Ω → β`,
`I(X; Y) = ∑ i : Fin n, I(X i; Y, (X j)_{j < i})`. -/
theorem mutualInfoRV_fin_eq_sum_cond_of_iIndepFun {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (X : ∀ i : Fin n, Ω → α i) {Y : Ω → β}
      (_ : ∀ i, AEMeasurable (X i) P) (_ : AEMeasurable Y P) (_ : iIndepFun X P),
      mutualInfoRV (fun ω (i : Fin n) ↦ X i ω) Y P =
        ∑ i : Fin n, mutualInfoRV (X i)
          (fun ω ↦ (Y ω, fun j : Fin i.1 ↦ X (Fin.castLE i.2.le j) ω)) P
  | 0, α, _, X, Y, hX, hY, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact mutualInfoRV_subsingleton_left _ Y (.of_eval hX) hY
  | n + 1, α, _, X, Y, hX, hY, hind => by
    let e_succ : (∀ j : Fin n, α ((Fin.last n).succAbove j)) ≃ᵐ (∀ j : Fin n, α j.castSucc) :=
      MeasurableEquiv.piCongrRight fun j ↦
        MeasurableEquiv.cast (congrArg α (Fin.succAbove_last_apply j))
          (by rw [Fin.succAbove_last_apply j])
    let e_split : (∀ i : Fin (n + 1), α i) ≃ᵐ
        ((∀ j : Fin n, α j.castSucc) × α (Fin.last n)) :=
      (MeasurableEquiv.piFinSuccAbove α (Fin.last n)).trans
        (MeasurableEquiv.prodComm.trans
          (e_succ.prodCongr (MeasurableEquiv.refl (α (Fin.last n)))))
    have he_comp : e_split ∘ (fun ω (i : Fin (n + 1)) ↦ X i ω) =
        fun ω ↦ (fun j : Fin n ↦ X j.castSucc ω, X (Fin.last n) ω) := by
      funext ω
      apply Prod.ext
      · ext j
        have heq_idx : (Fin.last n).succAbove j = j.castSucc := Fin.succAbove_last_apply j
        change cast (congrArg α heq_idx) (X ((Fin.last n).succAbove j) ω) = X j.castSucc ω
        exact cast_eq_iff_heq.mpr (by rw [heq_idx])
      · rfl
    let X_init : Ω → (∀ j : Fin n, α j.castSucc) := fun ω j ↦ X j.castSucc ω
    let X_last : Ω → α (Fin.last n) := X (Fin.last n)
    have hX_init_aem : AEMeasurable X_init P := .of_eval fun j ↦ hX j.castSucc
    have hX_last_aem : AEMeasurable X_last P := hX (Fin.last n)
    have hind_split : X_init ⟂ᵢ[P] X_last := by
      let S : Finset (Fin (n + 1)) := Finset.Iio (Fin.last n)
      let T : Finset (Fin (n + 1)) := {Fin.last n}
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Iio]; exact lt_irrefl _
      have hsub := hind.indepFun_finset₀ S T hdisj hX
      let φ : (∀ i : ↥S, α i.1) → (∀ j : Fin n, α j.castSucc) := fun g j ↦
        g ⟨j.castSucc, Finset.mem_Iio.mpr (Fin.castSucc_lt_last j)⟩
      let ψ : (∀ i : ↥T, α i.1) → α (Fin.last n) := fun g ↦
        g ⟨Fin.last n, Finset.mem_singleton_self _⟩
      exact ProbabilityTheory.IndepFun.comp (φ := φ) (ψ := ψ) hsub
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (measurable_pi_apply _)
    have hind_init : iIndepFun (fun j : Fin n ↦ X j.castSucc) P :=
      ProbabilityTheory.iIndepFun.precomp (Fin.castSucc_injective n) hind
    have hrec := mutualInfoRV_fin_eq_sum_cond_of_iIndepFun (n := n) (α := fun j ↦ α j.castSucc)
      (fun j ↦ X j.castSucc) (fun j ↦ hX j.castSucc) hY hind_init
    have hlast_eq : mutualInfoRV X_last (fun ω ↦ (Y ω, X_init ω)) P =
        mutualInfoRV (X (Fin.last n))
          (fun ω ↦ (Y ω, fun j : Fin (Fin.last n).1 ↦
            X (Fin.castLE (Fin.last n).2.le j) ω)) P := by
      let ec : (∀ j : Fin n, α j.castSucc) ≃ᵐ
          (∀ j : Fin (Fin.last n).1, α (Fin.castLE (Fin.last n).2.le j)) :=
        MeasurableEquiv.piCongrRight fun j ↦
          MeasurableEquiv.cast (congrArg α (Fin.ext rfl)) (by rfl)
      have hec_eq : ((MeasurableEquiv.refl β).prodCongr ec) ∘ (fun ω ↦ (Y ω, X_init ω)) =
          fun ω ↦ (Y ω, fun j : Fin (Fin.last n).1 ↦
            X (Fin.castLE (Fin.last n).2.le j) ω) := by
        funext ω; ext <;> rfl
      rw [← hec_eq]
      exact (mutualInfoRV_comp_measurableEquiv_right hX_last_aem (hY.prodMk hX_init_aem)
        ((MeasurableEquiv.refl β).prodCongr ec)).symm
    have hrec' : mutualInfoRV (fun ω (i : Fin n) ↦ X i.castSucc ω) Y P =
        ∑ i : Fin n, mutualInfoRV (X i.castSucc)
          (fun ω ↦ (Y ω, fun j : Fin i.castSucc.1 ↦
            X (Fin.castLE i.castSucc.2.le j) ω)) P := by
      simpa [Fin.castLE_castSucc] using hrec
    rw [← mutualInfoRV_comp_measurableEquiv_left (.of_eval hX) hY e_split, he_comp,
      mutualInfoRV_prod_left_of_indepFun hX_init_aem hX_last_aem hY hind_split,
      hrec', hlast_eq, ← Fin.sum_univ_castSucc
        (f := fun i : Fin (n + 1) ↦ mutualInfoRV (X i)
          (fun ω ↦ (Y ω, fun j : Fin i.1 ↦ X (Fin.castLE i.2.le j) ω)) P)]

end ChainRule

/-! ### 3. Complex Gaussian UatF mutual information lower bound -/

section ComplexGaussianUatF

private noncomputable def complexToEuclid2 : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := by simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa using Complex.continuous_re
    · simpa using Complex.continuous_im
  continuous_invFun := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))).mul
          continuous_const
    refine (h0.add h1).congr fun x ↦ ?_
    apply Complex.ext <;> simp

@[simp]
private lemma complexToEuclid2_apply (z : ℂ) :
    complexToEuclid2 z = WithLp.toLp 2 ![z.re, z.im] := rfl

private lemma inner_complexToEuclid2_self (z : ℂ) :
    ⟪complexToEuclid2 z, complexToEuclid2 z⟫ = ‖z‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [complexToEuclid2_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

private lemma posDef_half_smul_one_fin2 {σSq : ℝ} (hσ : 0 < σSq) :
    ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (half_pos hσ)

private lemma toEuclideanLin_smul_one {n : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (r • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v = r • v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma inv_smul_one_fin2 {r : ℝ} (hr : r ≠ 0) :
    ((r / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 / r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have h1 : (r / 2) * (2 / r) = 1 := by field_simp [hr]
  rw [h1, one_smul]

private lemma map_complexToEuclid2_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P) :
    (P.map Z).map complexToEuclid2 =
      multivariateGaussian 0 ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hC : ((σSq : ℂ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 hσ.le)
  have hm := map_finTwo_re_im_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()
  have h0 : (!₂[((0 : Unit → ℂ) ()).re, ((0 : Unit → ℂ) ()).im] : EuclideanSpace ℝ (Fin 2)) =
      0 := by
    ext i
    fin_cases i <;> simp
  rw [h0] at hm
  have heq : (fun ω ↦ complexToEuclid2 (Z ω)) =
      (fun z : Unit → ℂ ↦ WithLp.toLp 2 ![(z ()).re, (z ()).im]) ∘ (fun ω (_ : Unit) ↦ Z ω) := rfl
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable complexToEuclid2.continuous.measurable.aemeasurable
    hZ_aem]
  change Measure.map (fun ω ↦ complexToEuclid2 (Z ω)) P = _
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_law.aemeasurable, hZ_law.map_eq]
  simpa using hm

private lemma map_complexToEuclid2_translate_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (g : ℂ) :
    ((P.map Z).map (fun z ↦ g + z)).map complexToEuclid2 =
      multivariateGaussian (complexToEuclid2 g)
        ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hS := posDef_half_smul_one_fin2 hσ
  have hcomp : complexToEuclid2 ∘ (fun z : ℂ ↦ g + z) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x +
        complexToEuclid2 g) ∘ complexToEuclid2 := by
    funext z
    simp [map_add, add_comm]
  rw [Measure.map_map complexToEuclid2.continuous.measurable (measurable_const_add g), hcomp,
    ← Measure.map_map (by fun_prop) complexToEuclid2.continuous.measurable,
    map_complexToEuclid2_of_properComplexGaussian hσ hZ_law]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS.posSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (complexToEuclid2 g)
  simpa using haff

private lemma klDiv_translate_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℂ} {σSq v₂ : ℝ}
    (hσ : 0 < σSq) (hv₂ : 0 < v₂)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (g : ℂ) :
    klDiv ((P.map Z).map (fun z ↦ g + z))
        ((properComplexGaussianMeasure (0 : Unit → ℂ) ((v₂ : ℂ) • 1)).map (fun z ↦ z ())) =
      ENNReal.ofReal (Real.log (v₂ / σSq) - 1 + (σSq + ‖g‖ ^ 2) / v₂) := by
  let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) := complexToEuclid2.toHomeomorph.toMeasurableEquiv
  let ν₂ : Measure ℂ :=
    (properComplexGaussianMeasure (0 : Unit → ℂ) ((v₂ : ℂ) • 1)).map (fun z ↦ z ())
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := (σSq / 2) • 1
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (v₂ / 2) • 1
  have hS₁ : S₁.PosDef := posDef_half_smul_one_fin2 hσ
  have hS₂ : S₂.PosDef := posDef_half_smul_one_fin2 hv₂
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  have hprobZ : IsProbabilityMeasure (P.map Z) := inferInstance
  have hprob₁ : IsProbabilityMeasure ((P.map Z).map (fun z ↦ g + z)) := inferInstance
  have hprob₂ : IsProbabilityMeasure ν₂ := inferInstance
  have hmap₁ : ((P.map Z).map (fun z ↦ g + z)).map e =
      multivariateGaussian (complexToEuclid2 g) S₁ :=
    map_complexToEuclid2_translate_properComplexGaussian hσ hZ_law g
  have hmap₂ : ν₂.map e = multivariateGaussian 0 S₂ := by
    have hlaw_id : HasLaw (fun (z : Unit → ℂ) (_ : Unit) ↦ z ())
        (properComplexGaussianMeasure 0 ((v₂ : ℂ) • 1))
        (properComplexGaussianMeasure (0 : Unit → ℂ) ((v₂ : ℂ) • 1)) :=
      HasLaw.id
    have hm := map_complexToEuclid2_of_properComplexGaussian hv₂ hlaw_id
    simpa [ν₂, e, S₂] using hm
  rw [← klDiv_map_measurableEquiv _ _ e, hmap₁, hmap₂, klDiv_multivariateGaussian _ _ hS₁ hS₂]
  congr 1
  have hdet₁ : S₁.det = (σSq / 2) ^ 2 := by simp [S₁, Fintype.card_fin]
  have hdet₂ : S₂.det = (v₂ / 2) ^ 2 := by simp [S₂, Fintype.card_fin]
  have hinv₂ : S₂⁻¹ = (2 / v₂) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_smul_one_fin2 hv₂.ne'
  have htrace : (S₂⁻¹ * S₁).trace = 2 * (σSq / v₂) := by
    rw [hinv₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [hv₂.ne']
    ring
  have hquad : ⟪0 - complexToEuclid2 g, S₂⁻¹.toEuclideanLin (0 - complexToEuclid2 g)⟫ =
      (2 / v₂) * ‖g‖ ^ 2 := by
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hinv₂,
      toEuclideanLin_smul_one, real_inner_smul_right, inner_complexToEuclid2_self]
  have hdet_ratio : Real.log (S₂.det / S₁.det) = 2 * Real.log (v₂ / σSq) := by
    rw [hdet₁, hdet₂]
    have hr : (v₂ / 2) ^ 2 / (σSq / 2) ^ 2 = (v₂ / σSq) ^ 2 := by
      field_simp [hσ.ne']
    rw [hr, Real.log_pow]
    ring
  rw [hdet_ratio, Fintype.card_fin, htrace, hquad]
  field_simp [hv₂.ne']
  ring

private lemma add_kernel_apply (νZ : Measure ℂ) [IsProbabilityMeasure νZ] (z : ℂ) :
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)) z =
      νZ.map (fun w ↦ z + w) := by
  ext s hs
  rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_apply measurable_add hs,
    Measure.map_apply measurable_prodMk_left (measurable_add hs),
    Measure.map_apply (measurable_const_add z) hs]
  rfl

private lemma prod_map_shift_eq_compProd {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {G Z : Ω → ℂ}
    (hX : AEMeasurable X P) (hG : AEMeasurable G P)
    (hZ : AEMeasurable Z P) (hind : (fun ω ↦ (X ω, G ω)) ⟂ᵢ[P] Z) :
    P.map (fun ω ↦ ((X ω, G ω), G ω + Z ω)) =
      (P.map fun ω ↦ (X ω, G ω)) ⊗ₘ
        (((Kernel.id ×ₖ Kernel.const ℂ (P.map Z)).map
          (fun q : ℂ × ℂ ↦ q.1 + q.2)).prodMkLeft α) := by
  let μXG := P.map fun ω ↦ (X ω, G ω)
  let νZ := P.map Z
  let κ : Kernel (α × ℂ) ℂ :=
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)).prodMkLeft α
  have hμXG_prob : IsProbabilityMeasure μXG := inferInstance
  have hνZ_prob : IsProbabilityMeasure νZ := inferInstance
  have hκ_apply : ∀ p : α × ℂ, κ p = νZ.map (fun z ↦ p.2 + z) := fun p ↦ by
    rw [Kernel.prodMkLeft_apply, add_kernel_apply]
  have hprod : P.map (fun ω ↦ ((X ω, G ω), Z ω)) = μXG.prod νZ :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hG) hZ).mp hind
  have hf : Measurable (fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_fst).add measurable_snd)
  have hcomp : P.map (fun ω ↦ ((X ω, G ω), G ω + Z ω)) = (μXG.prod νZ).map
      (fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable ((hX.prodMk hG).prodMk hZ)]
    rfl
  rw [hcomp]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.compProd_apply hs, ← lintegral_indicator_one (hf hs)]
  have hind_hm : Measurable (fun q : (α × ℂ) × ℂ ↦
      ((fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) q) :=
    measurable_const.indicator (hf hs)
  change ∫⁻ q : (α × ℂ) × ℂ,
      (((fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞))) q ∂(μXG.prod νZ) =
      ∫⁻ p : α × ℂ, κ p (Prod.mk p ⁻¹' s) ∂μXG
  rw [lintegral_prod _ hind_hm.aemeasurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [hκ_apply p, ← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
  symm
  rw [show ∫⁻ a : ℂ, (Prod.mk p ⁻¹' s).indicator 1 a ∂(νZ.map fun z ↦ p.2 + z) =
      ∫⁻ a : ℂ, (Prod.mk p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
        ∂(νZ.map fun z ↦ p.2 + z) from rfl,
    lintegral_map (measurable_const.indicator (hs.preimage measurable_prodMk_left))
      (measurable_const_add p.2)]
  rfl

/-- **Mutual information finiteness under additive complex Gaussian noise**: whenever `G ∈ L²(P)`
and `Z ~ CN(0, σSq)` (`σSq > 0`) is independent of `(X, G)`, the mutual information
`I(X; G + Z)` is finite (`≠ ∞`). -/
theorem mutualInfoRV_ne_top_of_add_complexGaussian {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {G Z : Ω → ℂ} {σSq : ℝ}
    (hX : AEMeasurable X P) (hG : MemLp G 2 P) (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hind : (fun ω ↦ (X ω, G ω)) ⟂ᵢ[P] Z) :
    mutualInfoRV X (fun ω ↦ G ω + Z ω) P ≠ ∞ := by
  have hG_aem : AEMeasurable G P := hG.aestronglyMeasurable.aemeasurable
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  let μXG := P.map fun ω ↦ (X ω, G ω)
  let νZ := P.map Z
  let κ : Kernel (α × ℂ) ℂ :=
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)).prodMkLeft α
  let η : Kernel (α × ℂ) ℂ := Kernel.const (α × ℂ) νZ
  have hμXG_prob : IsProbabilityMeasure μXG := inferInstance
  have hνZ_prob : IsProbabilityMeasure νZ := inferInstance
  have hρ_prob : IsProbabilityMeasure (P.map fun ω ↦ (X ω, G ω + Z ω)) := inferInstance
  have hle_kl : mutualInfoRV X (fun ω ↦ G ω + Z ω) P ≤
      klDiv (P.map fun ω ↦ (X ω, G ω + Z ω)) ((P.map X).prod νZ) := by
    rw [mutualInfoRV_def]
    have hfst : (P.map fun ω ↦ (X ω, G ω + Z ω)).fst = P.map X :=
      Measure.fst_map_prodMk₀ hX (hG_aem.add hZ_aem)
    simpa [hfst] using mutualInfo_le_klDiv_fst_prod (P.map fun ω ↦ (X ω, G ω + Z ω)) νZ
  let projMap : (α × ℂ) × ℂ → α × ℂ := fun q ↦ (q.1.1, q.2)
  have hπ : Measurable projMap := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hmap_num : (μXG ⊗ₘ κ).map projMap = P.map fun ω ↦ (X ω, G ω + Z ω) := by
    have hsh : P.map (fun ω ↦ ((X ω, G ω), G ω + Z ω)) = μXG ⊗ₘ κ :=
      prod_map_shift_eq_compProd hX hG_aem hZ_aem hind
    have hm1 := hπ.aemeasurable.map_map_of_aemeasurable
      ((hX.prodMk hG_aem).prodMk (hG_aem.add hZ_aem))
    exact (congrArg (Measure.map projMap) hsh.symm).trans hm1
  have hmap_den : (μXG ⊗ₘ η).map projMap = (P.map X).prod νZ := by
    rw [Measure.compProd_const]
    have h1 : (μXG.prod νZ).map projMap = μXG.fst.prod νZ := by
      have hπ_eq : projMap = Prod.map Prod.fst id := rfl
      rw [hπ_eq, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
        Measure.fst]
    rw [h1, Measure.fst_map_prodMk₀ hX hG_aem]
  have hdpi : klDiv (P.map fun ω ↦ (X ω, G ω + Z ω)) ((P.map X).prod νZ) ≤
      klDiv (μXG ⊗ₘ κ) (μXG ⊗ₘ η) := by
    rw [← hmap_num, ← hmap_den]
    exact klDiv_map_le _ _ hπ
  have hchain : klDiv (μXG ⊗ₘ κ) (μXG ⊗ₘ η) = ∫⁻ p : α × ℂ, klDiv (κ p) νZ ∂μXG := by
    rw [TauCeti.klDiv_compProd_right]
    rfl
  have hkl_val : ∀ p : α × ℂ, klDiv (κ p) νZ = ENNReal.ofReal (‖p.2‖ ^ 2 / σSq) := fun p ↦ by
    have hκp : κ p = νZ.map (fun z ↦ p.2 + z) := by
      rw [Kernel.prodMkLeft_apply, add_kernel_apply]
    let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) := complexToEuclid2.toHomeomorph.toMeasurableEquiv
    let S := (σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hS : S.PosDef := posDef_half_smul_one_fin2 hσ
    have hmap₁ : (κ p).map e = multivariateGaussian (complexToEuclid2 p.2) S := by
      rw [hκp]
      exact map_complexToEuclid2_translate_properComplexGaussian hσ hZ_law p.2
    have hmap₂ : νZ.map e = multivariateGaussian 0 S :=
      map_complexToEuclid2_of_properComplexGaussian hσ hZ_law
    have hinv : S⁻¹ = (2 / σSq) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_smul_one_fin2 hσ.ne'
    have hprob_κp : IsProbabilityMeasure (κ p) := by rw [hκp]; infer_instance
    rw [← klDiv_map_measurableEquiv _ _ e, hmap₁, hmap₂,
      klDiv_multivariateGaussian_same_cov _ _ hS, zero_sub, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, hinv, toEuclideanLin_smul_one, real_inner_smul_right,
      inner_complexToEuclid2_self]
    congr 1; ring
  have hlint_eq : ∫⁻ p : α × ℂ, klDiv (κ p) νZ ∂μXG =
      ∫⁻ ω, ENNReal.ofReal (‖G ω‖ ^ 2 / σSq) ∂P := by
    simp_rw [hkl_val]
    let fn : α × ℂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖p.2‖ ^ 2 / σSq)
    have hfn : Measurable fn := ((measurable_norm.comp measurable_snd).pow_const 2 |>.div_const
      σSq).ennreal_ofReal
    exact lintegral_map' hfn.aemeasurable (hX.prodMk hG_aem)
  have hint_top : ∫⁻ ω, ENNReal.ofReal (‖G ω‖ ^ 2 / σSq) ∂P < ∞ := by
    have hint : Integrable (fun ω ↦ ‖G ω‖ ^ 2 / σSq) P := hG.norm.integrable_sq.div_const σSq
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.hasFiniteIntegral
  exact ne_top_of_le_ne_top hint_top.ne (hle_kl.trans (hdpi.trans (hchain.trans hlint_eq).le))

/-- **Complex Gaussian Use-and-then-Forget (UatF) lower bound** (variance upper-bound form):
for a standard complex Gaussian signal `S ~ CN(0, 1)` corrupted by square-integrable uncorrelated
noise `W` (`E[S * conj W] = 0`, `E[‖W‖^2] ≤ σSq` with `σSq > 0`),
`log (1 + ‖a‖^2 / σSq) ≤ I(S; a * S + W)`. -/
theorem mutualInfoRV_complexGaussian_add_uncorrelated_ge_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S W : Ω → ℂ} (a : ℂ) {σSq : ℝ}
    (hS_law : HasLaw S complexStdGaussian P)
    (hW_meas : AEMeasurable W P) (hW_mem : MemLp W 2 P) (hσ : 0 < σSq)
    (hW_var : ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ σSq)
    (hSW : ∫ ω, S ω * star (W ω) ∂P = 0) :
    ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 / σSq)) ≤
      mutualInfoRV S (fun ω ↦ a * S ω + W ω) P := by
  let Y : Ω → ℂ := fun ω ↦ a * S ω + W ω
  let d : ℝ := ‖a‖ ^ 2 + σSq
  have hd : 0 < d := by positivity
  let εSq : ℝ := σSq / d
  have hε : 0 < εSq := div_pos hσ hd
  let c : ℂ := star a / (d : ℂ)
  let f : ℂ × ℂ → ℝ := fun p ↦ ‖p.1‖ ^ 2 - ‖p.1 - c * p.2‖ ^ 2 / εSq
  have hf_meas : Measurable f :=
    (measurable_norm.comp measurable_fst |>.pow_const 2).sub
      (((measurable_norm.comp (measurable_fst.sub (measurable_const.mul measurable_snd))).pow_const
        2).div_const εSq)
  let ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (S ω, Y ω)
  have hY_aem : AEMeasurable Y P := (hS_law.aemeasurable.const_mul a).add hW_meas
  have hS_mem : MemLp S 2 P := hS_law.memLp_comp (memLp_id_complexStdGaussian 2 (by simp))
  have hY_mem : MemLp Y 2 P := (hS_mem.const_mul a).add hW_mem
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hS_marg : ρ.fst = complexStdGaussian := by
    rw [Measure.fst_map_prodMk₀ hS_law.aemeasurable hY_aem, hS_law.map_eq]
  have hY_marg_prob : IsProbabilityMeasure ρ.snd := inferInstance
  have hf_int_ρ : Integrable f ρ := by
    rw [integrable_map_measure hf_meas.aestronglyMeasurable
      (hS_law.aemeasurable.prodMk hY_aem)]
    exact hS_mem.norm.integrable_sq.sub
      ((hS_mem.sub (hY_mem.const_mul c)).norm.integrable_sq.div_const εSq)
  have hexp_lint : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (f p)) ∂(ρ.fst.prod ρ.snd) =
      ENNReal.ofReal εSq := by
    rw [hS_marg, lintegral_prod_symm _ hf_meas.exp.ennreal_ofReal.aemeasurable]
    have hinner : ∀ y : ℂ,
        ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (f (s, y))) ∂complexStdGaussian =
          ENNReal.ofReal εSq := fun y ↦ by
      simpa [f] using lintegral_exp_sub_complexStdGaussian (c * y) hε
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hexp_int : Integrable (fun p : ℂ × ℂ ↦ Real.exp (f p)) (ρ.fst.prod ρ.snd) := by
    refine ⟨hf_meas.exp.aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ p : ℂ × ℂ, ‖Real.exp (f p)‖ₑ ∂(ρ.fst.prod ρ.snd) = ENNReal.ofReal εSq := by
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hexp_lint
    rw [HasFiniteIntegral, hfin]
    exact ENNReal.ofReal_lt_top
  have hexp_val : ∫ p : ℂ × ℂ, Real.exp (f p) ∂(ρ.fst.prod ρ.snd) = εSq := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hf_meas.exp.aestronglyMeasurable, hexp_lint, ENNReal.toReal_ofReal hε.le]
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := ρ) (ν := ρ.fst.prod ρ.snd) hf_int_ρ hexp_int
  rw [hexp_val, ← mutualInfo_def, ← mutualInfoRV_def] at hdv
  have hS_sq : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1 := by
    have hcomp := hS_law.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
    simpa [Function.comp_def] using hcomp.trans integral_norm_sq_complexStdGaussian
  have hnorm_sub : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re :=
    fun u v ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have hca : (1 : ℂ) - c * a = (εSq : ℂ) := by
    have hstar_a : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc (1 : ℂ) - (star a / (d : ℂ)) * a
        = 1 - (star a * a) / (d : ℂ) := by ring
      _ = 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) / (d : ℂ) := by rw [hstar_a]
      _ = (((d - ‖a‖ ^ 2 : ℝ) / d : ℝ) : ℂ) := by
          have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
          push_cast; field_simp [hd0]
      _ = (εSq : ℂ) := by simp [d, εSq]
  have hdiff_eq : ∀ ω, S ω - c * Y ω = (εSq : ℂ) * S ω - c * W ω := fun ω ↦ by
    calc S ω - c * (a * S ω + W ω) = (1 - c * a) * S ω - c * W ω := by ring
      _ = (εSq : ℂ) * S ω - c * W ω := by rw [hca]
  have hcross_int : Integrable (fun ω ↦ ((εSq : ℂ) * star c) * (S ω * star (W ω))) P :=
    (hS_mem.integrable_mul hW_mem.star).const_mul _
  have hcross : ∫ ω, 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re ∂P = 0 := by
    have hpt : (fun ω ↦ 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re) =
        fun ω ↦ 2 * (((εSq : ℂ) * star c) * (S ω * star (W ω))).re := by
      funext ω; congr 2; rw [star_mul']; ring
    rw [hpt, integral_const_mul]
    have hre := Complex.reCLM.integral_comp_comm hcross_int
    have hre' : ∫ ω, (((εSq : ℂ) * star c) * (S ω * star (W ω))).re ∂P =
        (((εSq : ℂ) * star c) * ∫ ω, S ω * star (W ω) ∂P).re := by
      change ∫ ω, Complex.reCLM (((εSq : ℂ) * star c) * (S ω * star (W ω))) ∂P = _
      rw [hre, Complex.reCLM_apply,
        integral_const_mul ((εSq : ℂ) * star c) (fun ω ↦ S ω * star (W ω))]
    rw [hre', hSW, mul_zero, Complex.zero_re, mul_zero]
  have hS_term_int : Integrable (fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2) P :=
    (hS_mem.const_mul (εSq : ℂ)).norm.integrable_sq
  have hW_term_int : Integrable (fun ω ↦ ‖c * W ω‖ ^ 2) P :=
    (hW_mem.const_mul c).norm.integrable_sq
  have hcross_real_int : Integrable (fun ω ↦ 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re) P := by
    have hpt : (fun ω ↦ 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re) =
        fun ω ↦ 2 * (((εSq : ℂ) * star c) * (S ω * star (W ω))).re := by
      funext ω; congr 2; rw [star_mul']; ring
    rw [hpt]
    exact (Complex.reCLM.integrable_comp hcross_int).const_mul 2
  have herr_var : ∫ ω, ‖S ω - c * Y ω‖ ^ 2 ∂P ≤ εSq ^ 2 + ‖c‖ ^ 2 * σSq := by
    have hpt : (fun ω ↦ ‖S ω - c * Y ω‖ ^ 2) =
        fun ω ↦ (‖(εSq : ℂ) * S ω‖ ^ 2 + ‖c * W ω‖ ^ 2) -
          2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re := by
      funext ω; rw [hdiff_eq, hnorm_sub]
    rw [hpt, integral_sub (f := fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2 + ‖c * W ω‖ ^ 2)
        (hS_term_int.add hW_term_int) hcross_real_int,
      integral_add (f := fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2) hS_term_int hW_term_int,
      hcross, sub_zero]
    have h1 : ∫ ω, ‖(εSq : ℂ) * S ω‖ ^ 2 ∂P = εSq ^ 2 := by
      have hpt1 : (fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2) = fun ω ↦ εSq ^ 2 * ‖S ω‖ ^ 2 := by
        funext ω; rw [norm_mul, Complex.norm_of_nonneg hε.le, mul_pow]
      rw [hpt1, integral_const_mul, hS_sq, mul_one]
    have h2 : ∫ ω, ‖c * W ω‖ ^ 2 ∂P = ‖c‖ ^ 2 * ∫ ω, ‖W ω‖ ^ 2 ∂P := by
      have hpt2 : (fun ω ↦ ‖c * W ω‖ ^ 2) = fun ω ↦ ‖c‖ ^ 2 * ‖W ω‖ ^ 2 := by
        funext ω; rw [norm_mul, mul_pow]
      rw [hpt2, integral_const_mul]
    rw [h1, h2]
    gcongr
  have hnorm_c : ‖c‖ ^ 2 = ‖a‖ ^ 2 / d ^ 2 := by
    simp only [c, norm_div, norm_star, Complex.norm_of_nonneg hd.le, div_pow]
  have hquad_le : (∫ ω, ‖S ω - c * Y ω‖ ^ 2 ∂P) / εSq ≤ 1 := by
    rw [div_le_one hε]
    calc ∫ ω, ‖S ω - c * Y ω‖ ^ 2 ∂P
        ≤ εSq ^ 2 + ‖c‖ ^ 2 * σSq := herr_var
      _ = εSq := by rw [hnorm_c]; simp only [εSq, d]; field_simp [hd.ne']; ring
  have hf_int_val : 0 ≤ ∫ p : ℂ × ℂ, f p ∂ρ := by
    rw [integral_map (hS_law.aemeasurable.prodMk hY_aem) hf_meas.aestronglyMeasurable]
    change 0 ≤ ∫ ω, ‖S ω‖ ^ 2 - ‖S ω - c * Y ω‖ ^ 2 / εSq ∂P
    have hdiff_int : Integrable (fun ω ↦ ‖S ω - c * Y ω‖ ^ 2 / εSq) P :=
      (hS_mem.sub (hY_mem.const_mul c)).norm.integrable_sq.div_const εSq
    rw [integral_sub hS_mem.norm.integrable_sq hdiff_int, hS_sq, integral_div]
    linarith
  have hlog_eq : Real.log (1 + ‖a‖ ^ 2 / σSq) = -Real.log εSq := by
    have h1 : 1 + ‖a‖ ^ 2 / σSq = εSq⁻¹ := by
      simp only [εSq, d, inv_div]; field_simp [hσ.ne']; ring
    rw [h1, Real.log_inv]
  have hdv_le : Real.log (1 + ‖a‖ ^ 2 / σSq) ≤ ∫ p : ℂ × ℂ, f p ∂ρ - Real.log εSq := by
    rw [hlog_eq]; linarith
  exact (ENNReal.ofReal_le_ofReal hdv_le).trans hdv

/-- **Complex Gaussian UatF lower bound** (exact noise power form): for `S ~ CN(0, 1)`,
square-integrable `W` with `E[S * conj W] = 0` and `E[‖W‖^2] = σSq > 0`,
`log (1 + ‖a‖^2 / σSq) ≤ I(S; a * S + W)`. -/
theorem mutualInfoRV_complexGaussian_add_uncorrelated_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S W : Ω → ℂ} (a : ℂ) {σSq : ℝ}
    (hS_law : HasLaw S complexStdGaussian P)
    (hW_meas : AEMeasurable W P) (hW_mem : MemLp W 2 P) (hσ : 0 < σSq)
    (hW_var : ∫ ω, ‖W ω‖ ^ 2 ∂P = σSq)
    (hSW : ∫ ω, S ω * star (W ω) ∂P = 0) :
    ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 / σSq)) ≤
      mutualInfoRV S (fun ω ↦ a * S ω + W ω) P :=
  mutualInfoRV_complexGaussian_add_uncorrelated_ge_of_le a hS_law hW_meas hW_mem hσ
    hW_var.le hSW

/-- **Complex Gaussian UatF lower bound in bits**: under finite mutual information,
`log₂ (1 + ‖a‖^2 / σSq) ≤ I(S; a * S + W) / log 2`. -/
theorem logb_two_le_toReal_mutualInfoRV_complexGaussian_add_uncorrelated {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S W : Ω → ℂ} (a : ℂ) {σSq : ℝ}
    (hS_law : HasLaw S complexStdGaussian P)
    (hW_meas : AEMeasurable W P) (hW_mem : MemLp W 2 P) (hσ : 0 < σSq)
    (hW_var : ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ σSq)
    (hSW : ∫ ω, S ω * star (W ω) ∂P = 0)
    (hfin : mutualInfoRV S (fun ω ↦ a * S ω + W ω) P ≠ ∞) :
    Real.logb 2 (1 + ‖a‖ ^ 2 / σSq) ≤
      (mutualInfoRV S (fun ω ↦ a * S ω + W ω) P).toReal / Real.log 2 := by
  have hle := mutualInfoRV_complexGaussian_add_uncorrelated_ge_of_le a hS_law hW_meas hW_mem
    hσ hW_var hSW
  have hreal : Real.log (1 + ‖a‖ ^ 2 / σSq) ≤
      (mutualInfoRV S (fun ω ↦ a * S ω + W ω) P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hreal (Real.log_pos one_lt_two).le

end ComplexGaussianUatF

/-! ### 4. Zero-gain specialization and AWGN sharpness -/

section ZeroGainAndAWGN

/-- **Independent zero-gain base case**: when `a = 0` and `S` is independent of `W`,
`I(S; 0 * S + W) = 0`. -/
theorem mutualInfoRV_complexGaussian_add_indepFun_zero_gain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S W : Ω → ℂ}
    (hS_meas : AEMeasurable S P) (hW_meas : AEMeasurable W P) (hind : S ⟂ᵢ[P] W) :
    mutualInfoRV S (fun ω ↦ (0 : ℂ) * S ω + W ω) P = 0 := by
  have heq : (fun ω ↦ (0 : ℂ) * S ω + W ω) = W := by funext ω; simp
  rw [heq, mutualInfoRV_eq_zero_iff_indepFun hS_meas hW_meas]
  exact hind

private lemma mutualInfoRV_add_complexGaussian_le_of_memLp {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {g : α → ℂ} {Z : Ω → ℂ} {σSq : ℝ}
    (hX : AEMeasurable X P) (hg : Measurable g) (hg_mem : MemLp (fun ω ↦ g (X ω)) 2 P)
    (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hind : X ⟂ᵢ[P] Z) :
    mutualInfoRV X (fun ω ↦ g (X ω) + Z ω) P ≤
      ENNReal.ofReal (Real.log (1 + (∫ ω, ‖g (X ω)‖ ^ 2 ∂P) / σSq)) := by
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  let P_normSq : ℝ := ∫ ω, ‖g (X ω)‖ ^ 2 ∂P
  have hP_nn : 0 ≤ P_normSq := integral_nonneg fun ω ↦ sq_nonneg _
  let v₂ : ℝ := σSq + P_normSq
  have hv₂ : 0 < v₂ := by positivity
  let μX := P.map X
  let νZ := P.map Z
  let ν₂ : Measure ℂ :=
    (properComplexGaussianMeasure (0 : Unit → ℂ) ((v₂ : ℂ) • 1)).map (fun z ↦ z ())
  have hμX_prob : IsProbabilityMeasure μX := inferInstance
  have hνZ_prob : IsProbabilityMeasure νZ := inferInstance
  have hν₂_prob : IsProbabilityMeasure ν₂ := inferInstance
  let κ : Kernel α ℂ :=
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)).comap g hg
  have hκ_apply : ∀ x : α, κ x = νZ.map (fun z ↦ g x + z) := fun x ↦ by
    rw [Kernel.comap_apply, add_kernel_apply]
  have hprod : P.map (fun ω ↦ (X ω, Z ω)) = μX.prod νZ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hZ_aem).mp hind
  have hf : Measurable (fun q : α × ℂ ↦ (q.1, g q.1 + q.2)) :=
    measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
  have hjoint : P.map (fun ω ↦ (X ω, g (X ω) + Z ω)) = μX ⊗ₘ κ := by
    have hcomp : P.map (fun ω ↦ (X ω, g (X ω) + Z ω)) = (μX.prod νZ).map
        (fun q : α × ℂ ↦ (q.1, g q.1 + q.2)) := by
      rw [← hprod, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hX.prodMk hZ_aem)]
      rfl
    rw [hcomp]
    ext s hs
    rw [Measure.map_apply hf hs, Measure.compProd_apply hs, ← lintegral_indicator_one (hf hs)]
    have hind_hm : Measurable (fun q : α × ℂ ↦
        ((fun q : α × ℂ ↦ (q.1, g q.1 + q.2)) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) :=
      measurable_const.indicator (hf hs)
    change ∫⁻ q : α × ℂ, (((fun q : α × ℂ ↦ (q.1, g q.1 + q.2)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞))) q ∂(μX.prod νZ) = ∫⁻ x : α, κ x (Prod.mk x ⁻¹' s) ∂μX
    rw [lintegral_prod _ hind_hm.aemeasurable]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hκ_apply x, ← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
    symm
    rw [show ∫⁻ a : ℂ, (Prod.mk x ⁻¹' s).indicator 1 a ∂(νZ.map fun z ↦ g x + z) =
        ∫⁻ a : ℂ, (Prod.mk x ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
          ∂(νZ.map fun z ↦ g x + z) from rfl,
      lintegral_map (measurable_const.indicator (hs.preimage measurable_prodMk_left))
        (measurable_const_add (g x))]
    rfl
  have hρ_prob : IsProbabilityMeasure (P.map fun ω ↦ (X ω, g (X ω) + Z ω)) := inferInstance
  have hle_kl : mutualInfoRV X (fun ω ↦ g (X ω) + Z ω) P ≤
      klDiv (P.map fun ω ↦ (X ω, g (X ω) + Z ω)) (μX.prod ν₂) := by
    rw [mutualInfoRV_def]
    have hfst : (P.map fun ω ↦ (X ω, g (X ω) + Z ω)).fst = μX :=
      Measure.fst_map_prodMk₀ hX ((hg.aemeasurable.comp_aemeasurable hX).add hZ_aem)
    simpa [hfst] using mutualInfo_le_klDiv_fst_prod (P.map fun ω ↦ (X ω, g (X ω) + Z ω)) ν₂
  have hchain : klDiv (μX ⊗ₘ κ) (μX ⊗ₘ Kernel.const α ν₂) =
      ∫⁻ x : α, klDiv (κ x) ν₂ ∂μX := by
    rw [TauCeti.klDiv_compProd_right]
    rfl
  have hkl_x : ∀ x : α,
      klDiv (κ x) ν₂ = ENNReal.ofReal (Real.log (v₂ / σSq) - 1 + (σSq + ‖g x‖ ^ 2) / v₂) :=
    fun x ↦ by rw [hκ_apply x]; exact klDiv_translate_complexGaussian hσ hv₂ hZ_law (g x)
  have hlint_eq : ∫⁻ x : α, klDiv (κ x) ν₂ ∂μX =
      ∫⁻ ω, ENNReal.ofReal (Real.log (v₂ / σSq) - 1 + (σSq + ‖g (X ω)‖ ^ 2) / v₂) ∂P := by
    simp_rw [hkl_x]
    have hm : Measurable (fun x : α ↦
        ENNReal.ofReal (Real.log (v₂ / σSq) - 1 + (σSq + ‖g x‖ ^ 2) / v₂)) :=
      ((measurable_const.add (measurable_norm.comp hg |>.pow_const 2)).div_const v₂ |>.const_add
        (Real.log (v₂ / σSq) - 1)).ennreal_ofReal
    exact lintegral_map' hm.aemeasurable hX
  have hnonneg : ∀ ω, 0 ≤ Real.log (v₂ / σSq) - 1 + (σSq + ‖g (X ω)‖ ^ 2) / v₂ := fun ω ↦ by
    have ht : 0 < σSq / v₂ := div_pos hσ hv₂
    have hlog := Real.log_le_sub_one_of_pos ht
    have hlog_inv : Real.log (σSq / v₂) = -Real.log (v₂ / σSq) := by
      rw [← inv_div v₂ σSq, Real.log_inv]
    rw [hlog_inv] at hlog
    have hpow : 0 ≤ ‖g (X ω)‖ ^ 2 / v₂ := by positivity
    linarith [show (σSq + ‖g (X ω)‖ ^ 2) / v₂ = σSq / v₂ + ‖g (X ω)‖ ^ 2 / v₂ from by ring]
  have hint : Integrable (fun ω ↦ Real.log (v₂ / σSq) - 1 + (σSq + ‖g (X ω)‖ ^ 2) / v₂) P :=
    (integrable_const _).add (((integrable_const σSq).add hg_mem.norm.integrable_sq).div_const v₂)
  have hofReal : ∫⁻ ω, ENNReal.ofReal (Real.log (v₂ / σSq) - 1 +
      (σSq + ‖g (X ω)‖ ^ 2) / v₂) ∂P =
      ENNReal.ofReal (∫ ω, (Real.log (v₂ / σSq) - 1 + (σSq + ‖g (X ω)‖ ^ 2) / v₂) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)).symm
  have hint_val : ∫ ω, (Real.log (v₂ / σSq) - 1 + (σSq + ‖g (X ω)‖ ^ 2) / v₂) ∂P =
      Real.log (1 + P_normSq / σSq) := by
    have hdiv_int : Integrable (fun ω ↦ (σSq + ‖g (X ω)‖ ^ 2) / v₂) P :=
      ((integrable_const σSq).add hg_mem.norm.integrable_sq).div_const v₂
    rw [integral_add (f := fun _ ↦ Real.log (v₂ / σSq) - 1) (integrable_const _) hdiv_int,
      MeasureTheory.integral_const, smul_eq_mul, integral_div,
      integral_add (f := fun _ ↦ σSq) (integrable_const _) hg_mem.norm.integrable_sq,
      MeasureTheory.integral_const, smul_eq_mul]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hfrac : (σSq + P_normSq) / v₂ = 1 := div_self hv₂.ne'
    have hlog_eq : v₂ / σSq = 1 + P_normSq / σSq := by simp only [v₂]; field_simp [hσ.ne']
    change Real.log (v₂ / σSq) - 1 + (σSq + P_normSq) / v₂ = Real.log (1 + P_normSq / σSq)
    rw [hfrac, hlog_eq]; ring
  rw [← hjoint, Measure.compProd_const] at hchain
  exact hle_kl.trans (le_of_eq (hchain.trans (hlint_eq.trans (hofReal.trans (by rw [hint_val])))))

private lemma integral_norm_sq_properComplexGaussian_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P = σSq := by
  have hC : ((σSq : ℂ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 hσ)
  have hcomp := hZ_law.integral_comp (f := fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2)
    ((continuous_apply ()).norm.pow 2).aestronglyMeasurable
  have hval := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()
  simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Complex.ofReal_re] at hval
  exact hcomp.trans hval

/-- **Scalar AWGN sharpness**: when `S ~ CN(0, 1)` and `Z ~ CN(0, σSq)` (`σSq > 0`) are
independent, `I(S; a * S + Z) = log (1 + ‖a‖^2 / σSq)`. -/
theorem mutualInfoRV_complexGaussian_awgn_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S Z : Ω → ℂ} (a : ℂ) {σSq : ℝ}
    (hS_law : HasLaw S complexStdGaussian P)
    (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hind : S ⟂ᵢ[P] Z) :
    mutualInfoRV S (fun ω ↦ a * S ω + Z ω) P =
      ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 / σSq)) := by
  have hS_mem : MemLp S 2 P := hS_law.memLp_comp (memLp_id_complexStdGaussian 2 (by simp))
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  have hZ_mem : MemLp Z 2 P := by
    have hm := memLp_apply_properComplexGaussianMeasure (0 : Unit → ℂ) ((σSq : ℂ) • 1) () 2
      (by simp)
    simpa [Function.comp_def] using hZ_law.memLp_comp hm
  have hS_int0 : ∫ ω, S ω ∂P = 0 := by
    have hcomp := hS_law.integral_comp (f := id) (by fun_prop)
    simpa [Function.comp_def] using hcomp.trans integral_id_complexStdGaussian
  have hSZ : ∫ ω, S ω * star (Z ω) ∂P = 0 := by
    have hind' : S ⟂ᵢ[P] (fun ω ↦ star (Z ω)) :=
      hind.comp measurable_id continuous_star.measurable
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind'
      hS_mem.aestronglyMeasurable hZ_mem.star.aestronglyMeasurable]
    change (∫ ω, S ω ∂P) * ∫ ω, star (Z ω) ∂P = 0
    rw [hS_int0, zero_mul]
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = σSq :=
    integral_norm_sq_properComplexGaussian_unit hσ.le hZ_law
  have hge := mutualInfoRV_complexGaussian_add_uncorrelated_ge a hS_law hZ_aem hZ_mem hσ hZ_var hSZ
  have hle := mutualInfoRV_add_complexGaussian_le_of_memLp hS_law.aemeasurable
    (g := fun z : ℂ ↦ a * z) (measurable_const.mul measurable_id) (hS_mem.const_mul a) hσ hZ_law
    hind
  have haS_var : ∫ ω, ‖a * S ω‖ ^ 2 ∂P = ‖a‖ ^ 2 := by
    have hpt : (fun ω ↦ ‖a * S ω‖ ^ 2) = fun ω ↦ ‖a‖ ^ 2 * ‖S ω‖ ^ 2 := by
      funext ω; rw [norm_mul, mul_pow]
    have hS_sq : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1 := by
      have hcomp := hS_law.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
      simpa [Function.comp_def] using hcomp.trans integral_norm_sq_complexStdGaussian
    rw [hpt, integral_const_mul, hS_sq, mul_one]
  change mutualInfoRV S (fun ω ↦ a * S ω + Z ω) P ≤
      ENNReal.ofReal (Real.log (1 + (∫ ω, ‖a * S ω‖ ^ 2 ∂P) / σSq)) at hle
  rw [haS_var] at hle
  exact le_antisymm hle hge

private lemma memLp_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have hadd := (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hfun : (fun ω ↦ ∑ i ∈ insert a t, f i ω) =
          (fun ω ↦ f a ω) + (fun ω ↦ ∑ i ∈ t, f i ω) := by
        funext ω; exact Finset.sum_insert ha
      rwa [hfun]

private lemma integral_norm_sq_finset_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι)
    {S : ι → Ω → ℂ} (a : ι → ℂ)
    (hS_law : ∀ i, HasLaw (S i) complexStdGaussian P)
    (hS_indep : iIndepFun S P) :
    ∫ ω, ‖∑ i ∈ s, a i * S i ω‖ ^ 2 ∂P = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  have hS_mem (i : ι) : MemLp (S i) 2 P :=
    (hS_law i).memLp_comp (memLp_id_complexStdGaussian 2 (by simp))
  have hS_int0 (i : ι) : ∫ ω, S i ω ∂P = 0 := by
    have hcomp := (hS_law i).integral_comp (f := id) (by fun_prop)
    simpa [Function.comp_def] using hcomp.trans integral_id_complexStdGaussian
  have hS_sq (i : ι) : ∫ ω, ‖S i ω‖ ^ 2 ∂P = 1 := by
    have hcomp := (hS_law i).integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
    simpa [Function.comp_def] using hcomp.trans integral_norm_sq_complexStdGaussian
  have hcross : ∀ i j : ι,
      ∫ ω, S i ω * star (S j ω) ∂P = if i = j then 1 else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij
      have hpt : (fun ω ↦ S i ω * star (S i ω)) = fun ω ↦ ((‖S i ω‖ ^ 2 : ℝ) : ℂ) := by
        funext ω; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hpt, integral_complex_ofReal, hS_sq i, Complex.ofReal_one]
    · have hind_ij : (S i) ⟂ᵢ[P] (fun ω ↦ star (S j ω)) :=
        (hS_indep.indepFun hij).comp measurable_id continuous_star.measurable
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_ij
        (hS_mem i).aestronglyMeasurable (hS_mem j).star.aestronglyMeasurable]
      change (∫ ω, S i ω ∂P) * ∫ ω, star (S j ω) ∂P = 0
      rw [hS_int0 i, zero_mul]
  have hpt : (fun ω ↦ ‖∑ i ∈ s, a i * S i ω‖ ^ 2) =
      fun ω ↦ (∑ i ∈ s, ∑ j ∈ s, (a i * star (a j)) * (S i ω * star (S j ω))).re := by
    funext ω
    have hsq := Complex.normSq_eq_conj_mul_self (z := ∑ i ∈ s, a i * S i ω)
    have heq : star (∑ i ∈ s, a i * S i ω) * (∑ i ∈ s, a i * S i ω) =
        ∑ i ∈ s, ∑ j ∈ s, (a i * star (a j)) * (S i ω * star (S j ω)) := by
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), hsq]
    congr 1
  have hint_ij (i j : ι) : Integrable (fun ω ↦ (a i * star (a j)) * (S i ω * star (S j ω))) P :=
    ((hS_mem i).integrable_mul (hS_mem j).star).const_mul _
  have hint_j (i : ι) : Integrable (fun ω ↦ ∑ j ∈ s, (a i * star (a j)) *
      (S i ω * star (S j ω))) P :=
    integrable_finsetSum s fun j _ ↦ hint_ij i j
  have hre : ∫ ω, (∑ i ∈ s, ∑ j ∈ s, (a i * star (a j)) * (S i ω * star (S j ω))).re ∂P =
      (∫ ω, ∑ i ∈ s, ∑ j ∈ s, (a i * star (a j)) * (S i ω * star (S j ω)) ∂P).re := by
    have hint_sum : Integrable (fun ω ↦ ∑ i ∈ s, ∑ j ∈ s,
        (a i * star (a j)) * (S i ω * star (S j ω))) P :=
      integrable_finsetSum s fun i _ ↦ hint_j i
    simpa [Function.comp_def] using (Complex.reCLM.integral_comp_comm hint_sum)
  rw [hpt, hre, integral_finsetSum s fun i _ ↦ hint_j i]
  simp_rw [integral_finsetSum s fun j _ ↦ hint_ij _ j, integral_const_mul, hcross]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun hni ↦ absurd hi hni)]
  simp only [↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Vector AWGN sharpness**: for a finite family `S : Fin C → Ω → ℂ` of mutually independent
`CN(0, 1)` inputs independent of `Z ~ CN(0, σSq)` (`σSq > 0`),
`I(S; ∑ c, a c * S c + Z) = log (1 + (∑ c, ‖a c‖^2) / σSq)`. -/
theorem mutualInfoRV_complexGaussian_awgn_prod_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : ℕ} {S : Fin C → Ω → ℂ} (a : Fin C → ℂ)
    {Z : Ω → ℂ} {σSq : ℝ}
    (hS_law : ∀ c, HasLaw (S c) complexStdGaussian P) (hS_indep : iIndepFun S P)
    (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hind : (fun ω c ↦ S c ω) ⟂ᵢ[P] Z) :
    mutualInfoRV (fun ω c ↦ S c ω) (fun ω ↦ (∑ c : Fin C, a c * S c ω) + Z ω) P =
      ENNReal.ofReal (Real.log (1 + (∑ c : Fin C, ‖a c‖ ^ 2) / σSq)) := by
  let Y : Ω → ℂ := fun ω ↦ (∑ c : Fin C, a c * S c ω) + Z ω
  have hS_aem : ∀ c, AEMeasurable (S c) P := fun c ↦ (hS_law c).aemeasurable
  have hS_mem : ∀ c, MemLp (S c) 2 P := fun c ↦
    (hS_law c).memLp_comp (memLp_id_complexStdGaussian 2 (by simp))
  have hS_int0 : ∀ c, ∫ ω, S c ω ∂P = 0 := fun c ↦ by
    have hcomp := (hS_law c).integral_comp (f := id) (by fun_prop)
    simpa [Function.comp_def] using hcomp.trans integral_id_complexStdGaussian
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  have hZ_mem : MemLp Z 2 P := by
    have hm := memLp_apply_properComplexGaussianMeasure (0 : Unit → ℂ) ((σSq : ℂ) • 1) () 2
      (by simp)
    simpa [Function.comp_def] using hZ_law.memLp_comp hm
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = σSq :=
    integral_norm_sq_properComplexGaussian_unit hσ.le hZ_law
  have hg_meas : Measurable (fun v : Fin C → ℂ ↦ ∑ c : Fin C, a c * v c) :=
    Finset.measurable_sum _ fun c _ ↦ measurable_const.mul (measurable_pi_apply c)
  have hg_mem : MemLp (fun ω ↦ ∑ c : Fin C, a c * S c ω) 2 P :=
    memLp_finset_sum_complex Finset.univ fun c _ ↦ (hS_mem c).const_mul (a c)
  have hle := mutualInfoRV_add_complexGaussian_le_of_memLp (.of_eval hS_aem) hg_meas hg_mem hσ
    hZ_law hind
  have hnorm_sum : ∫ ω, ‖∑ c : Fin C, a c * S c ω‖ ^ 2 ∂P = ∑ c : Fin C, ‖a c‖ ^ 2 :=
    integral_norm_sq_finset_sum_of_iIndepFun Finset.univ a hS_law hS_indep
  rw [hnorm_sum] at hle
  have hY_aem : AEMeasurable Y P := hg_mem.aestronglyMeasurable.aemeasurable.add hZ_aem
  have hchain := mutualInfoRV_fin_eq_sum_cond_of_iIndepFun S hS_aem hY_aem hS_indep
  let tailPower : ℕ → ℝ := fun k ↦
    σSq + ∑ b ∈ Finset.univ.filter (fun b : Fin C ↦ k ≤ b.1), ‖a b‖ ^ 2
  have htail_pos : ∀ k, 0 < tailPower k := fun k ↦ by
    have hnn : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin C ↦ k ≤ b.1), ‖a b‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have htail_step : ∀ c : Fin C,
      tailPower c.1 = ‖a c‖ ^ 2 + tailPower (c.1 + 1) := fun c ↦ by
    simp only [tailPower]
    have hfilt : Finset.univ.filter (fun b : Fin C ↦ c.1 ≤ b.1) =
        insert c (Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hc_not : c ∉ Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1) := by simp
    rw [hfilt, Finset.sum_insert hc_not]; ring
  have hterm_ge : ∀ c : Fin C,
      ENNReal.ofReal (Real.log (tailPower c.1 / tailPower (c.1 + 1))) ≤
        mutualInfoRV (S c) (fun ω ↦ (Y ω, fun j : Fin c.1 ↦ S (Fin.castLE c.2.le j) ω)) P := by
    intro c
    let cancelMap : ℂ × (Fin c.1 → ℂ) → ℂ := fun q ↦
      q.1 - ∑ j : Fin c.1, a (Fin.castLE c.2.le j) * q.2 j
    have hcancel_meas : Measurable cancelMap :=
      measurable_fst.sub (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
    have hhist_aem : AEMeasurable (fun ω ↦ (Y ω, fun j : Fin c.1 ↦ S (Fin.castLE c.2.le j) ω)) P :=
      hY_aem.prodMk (.of_eval fun j ↦ hS_aem (Fin.castLE c.2.le j))
    have hdpi := mutualInfoRV_comp_le (hS_aem c) hhist_aem measurable_id hcancel_meas
    let T : Finset (Fin C) := Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1)
    let Wc : Ω → ℂ := fun ω ↦ (∑ b ∈ T, a b * S b ω) + Z ω
    have hcancel_eq : (cancelMap ∘ fun ω ↦ (Y ω, fun j : Fin c.1 ↦ S (Fin.castLE c.2.le j) ω)) =
        fun ω ↦ a c * S c ω + Wc ω := by
      funext ω
      simp only [Function.comp_apply, cancelMap, Y, Wc, T]
      have hsplit : ∑ b : Fin C, a b * S b ω =
          (∑ j : Fin c.1, a (Fin.castLE c.2.le j) * S (Fin.castLE c.2.le j) ω) +
          a c * S c ω +
          ∑ b ∈ Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1), a b * S b ω := by
        have hlt : ∑ j : Fin c.1, a (Fin.castLE c.2.le j) * S (Fin.castLE c.2.le j) ω =
            ∑ b ∈ Finset.univ.filter (fun b : Fin C ↦ b.1 < c.1), a b * S b ω := by
          refine Finset.sum_bij (fun j _ ↦ Fin.castLE c.2.le j)
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun j₁ _ j₂ _ heq ↦ Fin.ext (Fin.val_castLE c.2.le j₁ ▸
              Fin.val_castLE c.2.le j₂ ▸ congrArg Fin.val heq))
            (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hlt]
        have hpart : (Finset.univ : Finset (Fin C)) =
            Finset.univ.filter (fun b : Fin C ↦ b.1 < c.1) ∪
            ({c} ∪ Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1)) := by
          ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]; omega
        have hd1 : Disjoint (Finset.univ.filter (fun b : Fin C ↦ b.1 < c.1))
            ({c} ∪ Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1)) := by
          rw [Finset.disjoint_left]; intro b hb1 hb2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton] at hb1 hb2
          rcases hb2 with rfl | hb2 <;> omega
        have hd2 : Disjoint ({c} : Finset (Fin C))
            (Finset.univ.filter (fun b : Fin C ↦ c.1 + 1 ≤ b.1)) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_filter]; omega
        conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
        ring
      rw [hsplit]; ring
    have hXT_mem : MemLp (fun ω ↦ ∑ b ∈ T, a b * S b ω) 2 P :=
      memLp_finset_sum_complex T fun b _ ↦ (hS_mem b).const_mul (a b)
    have hWc_mem : MemLp Wc 2 P := hXT_mem.add hZ_mem
    have hWc_aem : AEMeasurable Wc P := hWc_mem.aestronglyMeasurable.aemeasurable
    have hXT_indep_Z : (fun ω ↦ ∑ b ∈ T, a b * S b ω) ⟂ᵢ[P] Z :=
      hind.comp
        (Finset.measurable_sum T fun b _ ↦ measurable_const.mul (measurable_pi_apply b))
        measurable_id
    have hSc_indep_Z : S c ⟂ᵢ[P] Z :=
      hind.comp (measurable_pi_apply c) measurable_id
    have hXT_int0 : ∫ ω, ∑ b ∈ T, a b * S b ω ∂P = 0 := by
      rw [integral_finsetSum T fun b _ ↦ ((hS_mem b).integrable (by norm_num)).const_mul _]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [integral_const_mul, hS_int0 b, mul_zero]
    have hWc_var : ∫ ω, ‖Wc ω‖ ^ 2 ∂P = tailPower (c.1 + 1) := by
      have hnorm_add : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * star v).re :=
        fun u v ↦ by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
      have hpt : (fun ω ↦ ‖Wc ω‖ ^ 2) = fun ω ↦
          (‖∑ b ∈ T, a b * S b ω‖ ^ 2 + ‖Z ω‖ ^ 2) +
            2 * ((∑ b ∈ T, a b * S b ω) * star (Z ω)).re := by
        funext ω; simp only [Wc, hnorm_add]
      have hcross_int : Integrable (fun ω ↦ (∑ b ∈ T, a b * S b ω) * star (Z ω)) P :=
        hXT_mem.integrable_mul hZ_mem.star
      have hcross_re_int : Integrable (fun ω ↦
          2 * ((∑ b ∈ T, a b * S b ω) * star (Z ω)).re) P :=
        (Complex.reCLM.integrable_comp hcross_int).const_mul 2
      have hcross0 : ∫ ω, 2 * ((∑ b ∈ T, a b * S b ω) * star (Z ω)).re ∂P = 0 := by
        rw [integral_const_mul]
        have hre := Complex.reCLM.integral_comp_comm hcross_int
        have h0 : ∫ ω, (∑ b ∈ T, a b * S b ω) * star (Z ω) ∂P = 0 := by
          have hind' : (fun ω ↦ ∑ b ∈ T, a b * S b ω) ⟂ᵢ[P] (fun ω ↦ star (Z ω)) :=
            hXT_indep_Z.comp measurable_id continuous_star.measurable
          rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind'
            hXT_mem.aestronglyMeasurable hZ_mem.star.aestronglyMeasurable]
          change (∫ ω, ∑ b ∈ T, a b * S b ω ∂P) * ∫ ω, star (Z ω) ∂P = 0
          rw [hXT_int0, zero_mul]
        have hre' : ∫ ω, ((∑ b ∈ T, a b * S b ω) * star (Z ω)).re ∂P =
            (∫ ω, (∑ b ∈ T, a b * S b ω) * star (Z ω) ∂P).re := by
          change ∫ ω, Complex.reCLM ((∑ b ∈ T, a b * S b ω) * star (Z ω)) ∂P = _
          rw [hre]; rfl
        rw [hre', h0, Complex.zero_re, mul_zero]
      have hsq_sum_int := hXT_mem.norm.integrable_sq.add hZ_mem.norm.integrable_sq
      rw [hpt, integral_add (f := fun ω ↦ ‖∑ b ∈ T, a b * S b ω‖ ^ 2 + ‖Z ω‖ ^ 2)
          hsq_sum_int hcross_re_int,
        integral_add (f := fun ω ↦ ‖∑ b ∈ T, a b * S b ω‖ ^ 2)
          hXT_mem.norm.integrable_sq hZ_mem.norm.integrable_sq, hcross0, add_zero,
        integral_norm_sq_finset_sum_of_iIndepFun T a hS_law hS_indep, hZ_var]
      simp [tailPower, T, add_comm]
    have hScWc : ∫ ω, S c ω * star (Wc ω) ∂P = 0 := by
      have hpt : (fun ω ↦ S c ω * star (Wc ω)) = fun ω ↦
          (∑ b ∈ T, star (a b) * (S c ω * star (S b ω))) + S c ω * star (Z ω) := by
        funext ω
        simp only [Wc, star_add, star_sum, star_mul', mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ ↦ by ring
      have hint_b (b : Fin C) : Integrable (fun ω ↦ star (a b) * (S c ω * star (S b ω))) P :=
        ((hS_mem c).integrable_mul (hS_mem b).star).const_mul _
      have hint_sum : Integrable (fun ω ↦ ∑ b ∈ T, star (a b) * (S c ω * star (S b ω))) P :=
        integrable_finsetSum T fun b _ ↦ hint_b b
      have hScZ : ∫ ω, S c ω * star (Z ω) ∂P = 0 := by
        have hind' : (S c) ⟂ᵢ[P] (fun ω ↦ star (Z ω)) :=
          hSc_indep_Z.comp measurable_id continuous_star.measurable
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind'
          (hS_mem c).aestronglyMeasurable hZ_mem.star.aestronglyMeasurable]
        change (∫ ω, S c ω ∂P) * ∫ ω, star (Z ω) ∂P = 0
        rw [hS_int0 c, zero_mul]
      have hsum0 : ∫ ω, ∑ b ∈ T, star (a b) * (S c ω * star (S b ω)) ∂P = 0 := by
        rw [integral_finsetSum T fun b _ ↦ hint_b b]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hcb : c ≠ b := by intro heq; subst heq; simp [T] at hb
        rw [integral_const_mul]
        have hind_cb : (S c) ⟂ᵢ[P] (fun ω ↦ star (S b ω)) :=
          (hS_indep.indepFun hcb).comp measurable_id continuous_star.measurable
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_cb
          (hS_mem c).aestronglyMeasurable (hS_mem b).star.aestronglyMeasurable]
        change star (a b) * ((∫ ω, S c ω ∂P) * ∫ ω, star (S b ω) ∂P) = 0
        rw [hS_int0 c, zero_mul, mul_zero]
      rw [hpt, integral_add (f := fun ω ↦ ∑ b ∈ T, star (a b) * (S c ω * star (S b ω)))
          (g := fun ω ↦ S c ω * star (Z ω)) hint_sum ((hS_mem c).integrable_mul hZ_mem.star),
        hsum0, hScZ, add_zero]
    have hge := mutualInfoRV_complexGaussian_add_uncorrelated_ge (a c) (hS_law c) hWc_aem hWc_mem
      (htail_pos (c.1 + 1)) hWc_var hScWc
    have hratio : 1 + ‖a c‖ ^ 2 / tailPower (c.1 + 1) = tailPower c.1 / tailPower (c.1 + 1) := by
      rw [htail_step c]; field_simp [(htail_pos (c.1 + 1)).ne']; ring
    rw [hratio] at hge
    rw [hcancel_eq] at hdpi
    exact hge.trans hdpi
  have hsum_ge : ∑ c : Fin C, ENNReal.ofReal (Real.log (tailPower c.1 / tailPower (c.1 + 1))) ≤
      mutualInfoRV (fun ω c ↦ S c ω) Y P := by
    rw [hchain]
    exact Finset.sum_le_sum fun c _ ↦ hterm_ge c
  have hnonneg : ∀ c ∈ (Finset.univ : Finset (Fin C)),
      0 ≤ Real.log (tailPower c.1 / tailPower (c.1 + 1)) := fun c _ ↦ by
    apply Real.log_nonneg
    rw [one_le_div (htail_pos (c.1 + 1)), htail_step c]
    linarith [sq_nonneg ‖a c‖]
  have hsum_eq : ∑ c : Fin C, ENNReal.ofReal (Real.log (tailPower c.1 / tailPower (c.1 + 1))) =
      ENNReal.ofReal (Real.log (1 + (∑ c : Fin C, ‖a c‖ ^ 2) / σSq)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
    congr 1
    have hlog_div : ∀ c : Fin C,
        Real.log (tailPower c.1 / tailPower (c.1 + 1)) =
          Real.log (tailPower c.1) - Real.log (tailPower (c.1 + 1)) := fun c ↦
      Real.log_div (htail_pos c.1).ne' (htail_pos (c.1 + 1)).ne'
    simp_rw [hlog_div]
    have htele : ∑ c : Fin C, (Real.log (tailPower c.1) - Real.log (tailPower (c.1 + 1))) =
        Real.log (tailPower 0) - Real.log (tailPower C) := by
      rw [Fin.sum_univ_eq_sum_range
          (fun k ↦ Real.log (tailPower k) - Real.log (tailPower (k + 1))) C,
        Finset.sum_range_sub' (fun k ↦ Real.log (tailPower k)) C]
    have h0 : tailPower 0 = σSq + ∑ c : Fin C, ‖a c‖ ^ 2 := by simp [tailPower]
    have hC : tailPower C = σSq := by
      have hfilt : Finset.univ.filter (fun b : Fin C ↦ C ≤ b.1) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact Nat.not_le_of_gt b.2
      simp [tailPower, hfilt]
    rw [htele, h0, hC, ← Real.log_div (by positivity) hσ.ne']
    congr 1; field_simp [hσ.ne']
  rw [hsum_eq] at hsum_ge
  exact le_antisymm hle hsum_ge

end ZeroGainAndAWGN

end InformationTheory
