module

public import PaperLib.Probability.PointProcess.MaxConditioning
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.Density

import TauCeti.Probability.ConditionalProbability

/-!
# Conditional Marginal Law and Residual Laplace Functional for Maximum Conditioning

This module derives the marginal conditional distribution, density, and residual Laplace functional
consequences of the master joint disintegration identity
`ProbabilityTheory.cond_lintegral_poissonSampleNonempty_max_and_rest` for a rate-`r` finite Poisson
sample `P := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)` with a measurable score
`g : α → ℝ` having an atomless pushforward `Q.map g`:

1. Conditioned on `poissonSampleNonempty`, `poissonSampleMax g` has law `(Q.map g).withDensity`
   with Radon–Nikodym derivative `x₀ ↦ ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) 1 x₀)`
   and, whenever `Q.map g = volume.withDensity (ENNReal.ofReal ∘ f₀)`, has Lebesgue PDF
   `condMaxScorePDFReal r (cdf (Q.map g)) f₀`.
2. Conditioned on `poissonSampleNonempty` and `poissonSampleMax g = x₀`, the residual point measure
   `poissonSampleRestMeasure g` has conditional Laplace functional
   `f ↦ exp (-r * ∫ y in g ⁻¹' Set.Iio x₀, (1 - exp (-f y)) ∂Q)`, expressed both in `ℝ≥0∞` via
   `ENNReal.expNeg` and as real Bochner expectations against bounded measurable test functions `B`
   of the maximum score and nonnegative measurable test functions `f` on the point space.

## Main declarations

- `ProbabilityTheory.cond_hasLaw_poissonSampleMax`,
  `ProbabilityTheory.cond_hasPDF_poissonSampleMax`,
  `ProbabilityTheory.cond_pdf_poissonSampleMax`: conditional law and density of `poissonSampleMax g`
  with respect to `Q.map g`.
- `ProbabilityTheory.cond_hasLaw_poissonSampleMax_withDensity`,
  `ProbabilityTheory.cond_hasPDF_poissonSampleMax_withDensity`,
  `ProbabilityTheory.cond_pdf_poissonSampleMax_withDensity`: conditional law and Lebesgue PDF when
  `Q.map g` has a nonnegative real density `f₀`.
- `ProbabilityTheory.cond_hasPDF_poissonSampleMax_of_hasPDF`,
  `ProbabilityTheory.cond_pdf_poissonSampleMax_of_hasPDF`: conditional Lebesgue PDF when
  `HasPDF g Q`.
- `ProbabilityTheory.lintegral_expNeg_rest_poissonSample`,
  `ProbabilityTheory.cond_lintegral_expNeg_rest_poissonSample`,
  `ProbabilityTheory.cond_lintegral_expNeg_rest_poissonSample_eq`: `ℝ≥0∞` conditional Laplace
  functional identities for `poissonSampleRestMeasure g`.
- `ProbabilityTheory.integral_exp_neg_rest_poissonSample`,
  `ProbabilityTheory.cond_integral_exp_neg_rest_poissonSample`,
  `ProbabilityTheory.cond_integral_exp_neg_rest_poissonSample_eq`,
  `ProbabilityTheory.cond_integral_exp_neg_rest_poissonSample_withDensity`: real Bochner Laplace
  functional expectations for `poissonSampleRestMeasure g`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Conditional Marginal Law and Density of the Maximum Score -/

section MarginalLaw

variable {α : Type*} [MeasurableSpace α]

private theorem isProbabilityMeasure_finitePoissonLaw_cond (Q : Measure α)
    [IsProbabilityMeasure Q] (r : ℝ≥0) {g : α → ℝ} (hg : Measurable g) (x₀ : ℝ) :
    IsProbabilityMeasure
      (finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
        (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀))) := by
  by_cases h : Q (g ⁻¹' Set.Iic x₀) = 0
  · have hmap : Q.map g (Set.Iic x₀) = 0 := by rwa [Measure.map_apply hg measurableSet_Iic]
    rw [hmap, ENNReal.toNNReal_zero, mul_zero, finitePoissonLaw_zero]
    exact Measure.dirac.isProbabilityMeasure
  · have : IsProbabilityMeasure (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) :=
      cond_isProbabilityMeasure h
    infer_instance

private theorem preimage_Iio_ae_eq_Iic (Q : Measure α) {g : α → ℝ} (hg : Measurable g)
    [NullSingletonClass (Q.map g)] (x₀ : ℝ) :
    (g ⁻¹' Set.Iio x₀ : Set α) =ᵐ[Q] g ⁻¹' Set.Iic x₀ := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hdiff : g ⁻¹' Set.Iio x₀ \ g ⁻¹' Set.Iic x₀ = ∅ := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iio, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact le_of_lt
    simp [hdiff]
  · have hdiff : g ⁻¹' Set.Iic x₀ \ g ⁻¹' Set.Iio x₀ = g ⁻¹' {x₀} := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff,
        not_lt]
      exact le_antisymm_iff.symm
    rw [hdiff, ← Measure.map_apply hg (measurableSet_singleton x₀), measure_singleton]

private theorem condMaxScorePDFReal_one_measurable (Q : Measure α) (g : α → ℝ) (r : ℝ≥0) :
    Measurable fun x₀ : ℝ ↦ condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀ := by
  simp only [condMaxScorePDFReal_apply, mul_one]
  exact ((measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul ((monotone_cdf (Q.map g)).measurable.sub measurable_const)))).div_const
    _)

private theorem aemeasurable_condMaxScorePDFReal (μ : Measure ℝ) (r : ℝ≥0) {f₀ : ℝ → ℝ}
    (hf₀ : AEMeasurable f₀ volume) :
    AEMeasurable (fun x₀ : ℝ ↦ condMaxScorePDFReal r (cdf μ) f₀ x₀) volume := by
  have hfun : (fun x₀ : ℝ ↦ condMaxScorePDFReal r (cdf μ) f₀ x₀) =
      fun x₀ ↦ ((r : ℝ) * f₀ x₀) * Real.exp ((r : ℝ) * (cdf μ x₀ - 1)) /
        (1 - Real.exp (-(r : ℝ))) := by
    funext x₀
    simp only [condMaxScorePDFReal_apply]
  rw [hfun]
  have h1 : AEMeasurable (fun x₀ : ℝ ↦ (r : ℝ) * f₀ x₀) volume := hf₀.const_mul _
  have h2 : Measurable fun x₀ : ℝ ↦ Real.exp ((r : ℝ) * (cdf μ x₀ - 1)) :=
    Real.measurable_exp.comp
      (measurable_const.mul ((monotone_cdf μ).measurable.sub measurable_const))
  exact (h1.mul h2.aemeasurable).div_const _

private theorem cond_lintegral_poissonSampleMax (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (poissonSampleMax g p)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫⁻ x₀ : ℝ,
        ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) * F x₀
        ∂(Q.map g) := by
  let G : ℝ → Measure α → ℝ≥0∞ := fun x _ ↦ F x
  have hG : Measurable (Function.uncurry G) := hF.comp measurable_fst
  have hdis := cond_lintegral_poissonSampleNonempty_max_and_rest Q hg hr hG
  refine hdis.trans ?_
  refine lintegral_congr fun x₀ ↦ ?_
  have := isProbabilityMeasure_finitePoissonLaw_cond Q r hg x₀
  simp [G, condMaxScorePDFReal_apply]

/-- Conditioned on `poissonSampleNonempty`, the maximum score `poissonSampleMax g` has law
`(Q.map g).withDensity` with density `condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1)`. -/
theorem cond_hasLaw_poissonSampleMax (Q : Measure α) [IsProbabilityMeasure Q] {g : α → ℝ}
    (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r) :
    HasLaw (poissonSampleMax g)
      ((Q.map g).withDensity fun x₀ ↦
        ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀))
      (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) := by
  refine ⟨(measurable_poissonSampleMax hg).aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_poissonSampleMax hg) hs,
    ← lintegral_indicator_one (hs.preimage (measurable_poissonSampleMax hg)),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  have hind : (fun p : ℕ × (ℕ → α) ↦
        (poissonSampleMax g ⁻¹' s).indicator (1 : ℕ × (ℕ → α) → ℝ≥0∞) p) =
      fun p ↦ s.indicator (1 : ℝ → ℝ≥0∞) (poissonSampleMax g p) := rfl
  rw [hind, cond_lintegral_poissonSampleMax Q hg hr (measurable_one.indicator hs)]
  refine lintegral_congr fun x₀ ↦ ?_
  by_cases hx : x₀ ∈ s <;> simp [hx]

/-- Conditioned on `poissonSampleNonempty`, `poissonSampleMax g` admits a density with respect to
the base score distribution `Q.map g`. -/
theorem cond_hasPDF_poissonSampleMax (Q : Measure α) [IsProbabilityMeasure Q] {g : α → ℝ}
    (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r) :
    HasPDF (poissonSampleMax g)
      (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty])
      (Q.map g) :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (condMaxScorePDFReal_one_measurable Q g r)).aemeasurable
    (cond_hasLaw_poissonSampleMax Q hg hr)

/-- Identification of the conditional density of `poissonSampleMax g` with respect to `Q.map g`. -/
theorem cond_pdf_poissonSampleMax (Q : Measure α) [IsProbabilityMeasure Q] {g : α → ℝ}
    (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r) :
    pdf (poissonSampleMax g)
        (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty])
        (Q.map g) =ᵐ[Q.map g]
      fun x₀ ↦ ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (condMaxScorePDFReal_one_measurable Q g r)).aemeasurable
    (cond_hasLaw_poissonSampleMax Q hg hr)

private theorem nullSingletonClass_of_eq_withDensity {μ : Measure ℝ}
    {ρ : ℝ → ℝ≥0∞} (hμ : μ = volume.withDensity ρ) : NullSingletonClass μ :=
  ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (measurableSet_singleton x)]
    simp⟩

/-- When `Q.map g` has Lebesgue density `f₀`, the conditional law of `poissonSampleMax g` given
`poissonSampleNonempty` has Lebesgue density `condMaxScorePDFReal r (cdf (Q.map g)) f₀`. -/
theorem cond_hasLaw_poissonSampleMax_withDensity (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {r : ℝ≥0} (hr : 0 < r) {f₀ : ℝ → ℝ}
    (hf₀ : AEMeasurable f₀ volume)
    (hQ : Q.map g = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :
    HasLaw (poissonSampleMax g)
      (volume.withDensity fun x₀ ↦
        ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) f₀ x₀))
      (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) := by
  have : NullSingletonClass (Q.map g) := nullSingletonClass_of_eq_withDensity hQ
  have hlaw := cond_hasLaw_poissonSampleMax Q hg hr
  have hm1 : AEMeasurable (fun x₀ : ℝ ↦ ENNReal.ofReal (f₀ x₀)) volume := hf₀.ennreal_ofReal
  have hm2 : Measurable fun x₀ : ℝ ↦
      ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) :=
    ENNReal.measurable_ofReal.comp (condMaxScorePDFReal_one_measurable Q g r)
  have hmul_eq : (fun x₀ : ℝ ↦ ENNReal.ofReal (f₀ x₀)) *
      (fun x₀ : ℝ ↦ ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀)) =
      fun x₀ : ℝ ↦ ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) f₀ x₀) := by
    funext x₀
    have hnn : 0 ≤ condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀ :=
      condMaxScorePDFReal_nonneg r.coe_nonneg _ (by norm_num)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul' hnn, condMaxScorePDFReal_apply,
      condMaxScorePDFReal_apply, mul_one]
    congr 1
    ring
  refine ⟨hlaw.aemeasurable, ?_⟩
  rw [hlaw.map_eq]
  nth_rw 1 [hQ]
  rw [← withDensity_mul₀ hm1 hm2.aemeasurable, hmul_eq]

/-- When `Q.map g` has a Lebesgue density `f₀`, `poissonSampleMax g` satisfies `HasPDF` with
respect to Lebesgue measure `volume` under conditioning on `poissonSampleNonempty`. -/
theorem cond_hasPDF_poissonSampleMax_withDensity (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {r : ℝ≥0} (hr : 0 < r) {f₀ : ℝ → ℝ}
    (hf₀ : AEMeasurable f₀ volume)
    (hQ : Q.map g = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :
    HasPDF (poissonSampleMax g)
      (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_condMaxScorePDFReal (Q.map g) r hf₀).ennreal_ofReal
    (cond_hasLaw_poissonSampleMax_withDensity Q hg hr hf₀ hQ)

/-- Identification of the Lebesgue conditional PDF of `poissonSampleMax g` when `Q.map g` has
Lebesgue density `f₀`. -/
theorem cond_pdf_poissonSampleMax_withDensity (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) {r : ℝ≥0} (hr : 0 < r) {f₀ : ℝ → ℝ}
    (hf₀ : AEMeasurable f₀ volume)
    (hQ : Q.map g = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :
    pdf (poissonSampleMax g)
        (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty])
        volume =ᵐ[volume]
      fun x₀ ↦ ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) f₀ x₀) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_condMaxScorePDFReal (Q.map g) r hf₀).ennreal_ofReal
    (cond_hasLaw_poissonSampleMax_withDensity Q hg hr hf₀ hQ)

/-- When `g` itself satisfies `HasPDF g Q`, `poissonSampleMax g` has a Lebesgue conditional PDF
given `poissonSampleNonempty`. -/
theorem cond_hasPDF_poissonSampleMax_of_hasPDF (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [HasPDF g Q] {r : ℝ≥0} (hr : 0 < r) :
    HasPDF (poissonSampleMax g)
      (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) := by
  have hQ : Q.map g = volume.withDensity (pdf g Q volume) := map_eq_withDensity_pdf g Q volume
  have : NullSingletonClass (Q.map g) := nullSingletonClass_of_eq_withDensity hQ
  have hlaw := cond_hasLaw_poissonSampleMax Q hg hr
  have hm2 : Measurable fun x₀ : ℝ ↦
      ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) :=
    ENNReal.measurable_ofReal.comp (condMaxScorePDFReal_one_measurable Q g r)
  have hlaw_vol : HasLaw (poissonSampleMax g)
      (volume.withDensity (pdf g Q volume * fun x₀ : ℝ ↦
        ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀)))
      (((poissonMeasure r).prod
        (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) := by
    refine ⟨hlaw.aemeasurable, ?_⟩
    rw [hlaw.map_eq]
    nth_rw 1 [hQ]
    rw [← withDensity_mul₀ (measurable_pdf g Q volume).aemeasurable hm2.aemeasurable]
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    ((measurable_pdf g Q volume).mul hm2).aemeasurable hlaw_vol

/-- Identification of the Lebesgue conditional PDF of `poissonSampleMax g` when `HasPDF g Q`. -/
theorem cond_pdf_poissonSampleMax_of_hasPDF (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [HasPDF g Q] {r : ℝ≥0} (hr : 0 < r) :
    pdf (poissonSampleMax g)
        (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty])
        volume =ᵐ[volume]
      fun x₀ ↦ ENNReal.ofReal
        (condMaxScorePDFReal r (cdf (Q.map g)) (fun x ↦ (pdf g Q volume x).toReal) x₀) := by
  have hQ : Q.map g = volume.withDensity (pdf g Q volume) := map_eq_withDensity_pdf g Q volume
  have : NullSingletonClass (Q.map g) := nullSingletonClass_of_eq_withDensity hQ
  have hlaw := cond_hasLaw_poissonSampleMax Q hg hr
  have hm2 : Measurable fun x₀ : ℝ ↦
      ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) :=
    ENNReal.measurable_ofReal.comp (condMaxScorePDFReal_one_measurable Q g r)
  have hlaw_vol : HasLaw (poissonSampleMax g)
      (volume.withDensity (pdf g Q volume * fun x₀ : ℝ ↦
        ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀)))
      (((poissonMeasure r).prod
        (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) := by
    refine ⟨hlaw.aemeasurable, ?_⟩
    rw [hlaw.map_eq]
    nth_rw 1 [hQ]
    rw [← withDensity_mul₀ (measurable_pdf g Q volume).aemeasurable hm2.aemeasurable]
  have hpdf := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    ((measurable_pdf g Q volume).mul hm2).aemeasurable hlaw_vol
  have hae_lt : ∀ᵐ x₀ ∂volume, pdf g Q volume x₀ < ⊤ := pdf.ae_lt_top
  refine hpdf.trans ?_
  filter_upwards [hae_lt] with x₀ hx₀
  have hnn : 0 ≤ condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀ :=
    condMaxScorePDFReal_nonneg r.coe_nonneg _ (by norm_num)
  rw [Pi.mul_apply, ← ENNReal.ofReal_toReal hx₀.ne, ← ENNReal.ofReal_mul' hnn,
    condMaxScorePDFReal_apply, condMaxScorePDFReal_apply, mul_one]
  congr 1
  ring

end MarginalLaw

/-! ### Conditional Laplace Functional and Exponential Expectations of the Residual Process -/

section LaplaceFunctional

variable {α : Type*} [MeasurableSpace α]

private theorem lintegral_expNeg_finitePoissonLaw_cond (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] (r : ℝ≥0)
    {f : α → ℝ≥0∞} (hf : Measurable f) (x₀ : ℝ) :
    ∫⁻ η, (ENNReal.expNeg (∫⁻ y, f y ∂η) : ℝ≥0∞)
        ∂finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
          (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) =
      (ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞) := by
  by_cases h0 : Q (g ⁻¹' Set.Iic x₀) = 0
  · have hmap0 : Q.map g (Set.Iic x₀) = 0 := by rwa [Measure.map_apply hg measurableSet_Iic]
    have hIio0 : Q (g ⁻¹' Set.Iio x₀) = 0 :=
      measure_mono_null (Set.preimage_mono Set.Iio_subset_Iic_self) h0
    have hres0 : Q.restrict (g ⁻¹' Set.Iio x₀) = 0 := by rwa [Measure.restrict_eq_zero]
    have hm : Measurable fun η : Measure α ↦ (ENNReal.expNeg (∫⁻ y, f y ∂η) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral measurable_id hf
    rw [hmap0, ENNReal.toNNReal_zero, mul_zero, finitePoissonLaw_zero, lintegral_dirac' _ hm,
      lintegral_zero_measure, ENNReal.expNeg_zero, hres0, lintegral_zero_measure, mul_zero,
      ENNReal.expNeg_zero]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) :=
      cond_isProbabilityMeasure h0
    have hlap := TauCeti.Probability.laplaceFunctional_finitePoissonLaw
      (r * (Q.map g (Set.Iic x₀)).toNNReal) (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) hf
    rw [Measure.laplaceFunctional_def] at hlap
    simp only [id_eq] at hlap
    rw [hlap]
    congr 2
    have hq_eq : Q.map g (Set.Iic x₀) = Q (g ⁻¹' Set.Iic x₀) :=
      Measure.map_apply hg measurableSet_Iic
    have hcoe : ((r * (Q.map g (Set.Iic x₀)).toNNReal : ℝ≥0) : ℝ≥0∞) =
        (r : ℝ≥0∞) * Q (g ⁻¹' Set.Iic x₀) := by
      rw [ENNReal.coe_mul, hq_eq, ENNReal.coe_toNNReal (measure_ne_top Q _)]
    have hsmul :
        ((r * (Q.map g (Set.Iic x₀)).toNNReal : ℝ≥0) : ℝ≥0∞) •
          ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀) =
          (r : ℝ≥0∞) • Q.restrict (g ⁻¹' Set.Iio x₀) := by
      rw [hcoe, ProbabilityTheory.cond, smul_smul, mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top Q _), mul_one,
        Measure.restrict_congr_set (preimage_Iio_ae_eq_Iic Q hg x₀)]
    rw [hsmul, lintegral_smul_measure, smul_eq_mul]

/-- Extended-real Laplace functional identity over the nonempty event `poissonSampleNonempty`. -/
theorem lintegral_expNeg_rest_poissonSample (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] (r : ℝ≥0)
    {B : ℝ → ℝ≥0∞} (hB : Measurable B) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in poissonSampleNonempty,
        B (poissonSampleMax g p) *
          (ENNReal.expNeg (∫⁻ y, f y ∂poissonSampleRestMeasure g p) : ℝ≥0∞)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) =
      (r : ℝ≥0∞) * ∫⁻ x₀ : ℝ,
        B x₀ * ENNReal.ofReal (Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1))) *
          (ENNReal.expNeg ((r : ℝ≥0∞) *
            ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞)
        ∂(Q.map g) := by
  let G : ℝ → Measure α → ℝ≥0∞ := fun x₀ η ↦ B x₀ * (ENNReal.expNeg (∫⁻ y, f y ∂η) : ℝ≥0∞)
  have hm_exp : Measurable fun η : Measure α ↦ (ENNReal.expNeg (∫⁻ z, f z ∂η) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id hf
  have hG : Measurable (Function.uncurry G) :=
    (hB.comp measurable_fst).mul (hm_exp.comp measurable_snd)
  have hdis := lintegral_poissonSampleNonempty_max_and_rest Q hg r hG
  rw [hdis]
  congr 1
  have hrhs_meas : Measurable fun x₀ : ℝ ↦
      B x₀ * ENNReal.ofReal (Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1))) *
        (ENNReal.expNeg ((r : ℝ≥0∞) *
          ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞) := by
    have h1 : Measurable fun x₀ : ℝ ↦
        ENNReal.ofReal (Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((monotone_cdf (Q.map g)).measurable.sub measurable_const)))
    have h2_mono : Monotone fun x₀ : ℝ ↦
        ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q := by
      intro x₀ x₁ hx
      exact lintegral_mono'
        (Measure.restrict_mono (Set.preimage_mono (Set.Iio_subset_Iio hx)) le_rfl) le_rfl
    have h2 : Measurable fun x₀ : ℝ ↦
        (ENNReal.expNeg ((r : ℝ≥0∞) *
          ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul h2_mono.measurable))
    exact (hB.mul h1).mul h2
  rw [lintegral_map hrhs_meas hg]
  refine lintegral_congr fun y ↦ ?_
  have hconst : ∀ η : Measure α, G (g y) η =
      B (g y) * (ENNReal.expNeg (∫⁻ z, f z ∂η) : ℝ≥0∞) := fun _ ↦ rfl
  simp_rw [hconst, lintegral_const_mul _ hm_exp,
    lintegral_expNeg_finitePoissonLaw_cond Q hg r hf (g y)]
  rw [← Measure.real_def, ← cdf_eq_real]
  ring

/-- Conditioned on `poissonSampleNonempty`, the joint extended-real Laplace expectation of
`(poissonSampleMax g, poissonSampleRestMeasure g)` disintegrates against `Q.map g`. -/
theorem cond_lintegral_expNeg_rest_poissonSample (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ → ℝ≥0∞} (hB : Measurable B) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p,
        B (poissonSampleMax g p) *
          (ENNReal.expNeg (∫⁻ y, f y ∂poissonSampleRestMeasure g p) : ℝ≥0∞)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫⁻ x₀ : ℝ,
        B x₀ * ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) *
          (ENNReal.expNeg ((r : ℝ≥0∞) *
            ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞)
        ∂(Q.map g) := by
  let G : ℝ → Measure α → ℝ≥0∞ := fun x₀ η ↦ B x₀ * (ENNReal.expNeg (∫⁻ y, f y ∂η) : ℝ≥0∞)
  have hm_exp : Measurable fun η : Measure α ↦ (ENNReal.expNeg (∫⁻ z, f z ∂η) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral measurable_id hf
  have hG : Measurable (Function.uncurry G) :=
    (hB.comp measurable_fst).mul (hm_exp.comp measurable_snd)
  rw [cond_lintegral_poissonSampleNonempty_max_and_rest Q hg hr hG]
  refine lintegral_congr fun x₀ ↦ ?_
  have hconst : ∀ η : Measure α, G x₀ η =
      B x₀ * (ENNReal.expNeg (∫⁻ y, f y ∂η) : ℝ≥0∞) := fun _ ↦ rfl
  simp_rw [hconst, lintegral_const_mul _ hm_exp,
    lintegral_expNeg_finitePoissonLaw_cond Q hg r hf x₀, condMaxScorePDFReal_apply, mul_one]
  ring

/-- Conditional `ℝ≥0∞` Laplace expectation of `poissonSampleRestMeasure g` expressed directly as an
integral against the conditional law of `poissonSampleMax g`. -/
theorem cond_lintegral_expNeg_rest_poissonSample_eq (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ → ℝ≥0∞} (hB : Measurable B) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p,
        B (poissonSampleMax g p) *
          (ENNReal.expNeg (∫⁻ y, f y ∂poissonSampleRestMeasure g p) : ℝ≥0∞)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫⁻ x₀ : ℝ,
        B x₀ *
          (ENNReal.expNeg ((r : ℝ≥0∞) *
            ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞)
        ∂((((poissonMeasure r).prod
          (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]).map
            (poissonSampleMax g)) := by
  have hlaw := cond_hasLaw_poissonSampleMax Q hg hr
  have h2_mono : Monotone fun x₀ : ℝ ↦
      ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q := by
    intro x₀ x₁ hx
    exact lintegral_mono'
      (Measure.restrict_mono (Set.preimage_mono (Set.Iio_subset_Iio hx)) le_rfl) le_rfl
  have h2 : Measurable fun x₀ : ℝ ↦
      (ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ y in g ⁻¹' Set.Iio x₀, 1 - (ENNReal.expNeg (f y) : ℝ≥0∞) ∂Q) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul h2_mono.measurable))
  have hd : Measurable fun x₀ : ℝ ↦
      ENNReal.ofReal (condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀) :=
    ENNReal.measurable_ofReal.comp (condMaxScorePDFReal_one_measurable Q g r)
  rw [hlaw.map_eq, lintegral_withDensity_eq_lintegral_mul _ hd (hB.fun_mul h2),
    cond_lintegral_expNeg_rest_poissonSample Q hg hr hB hf]
  refine lintegral_congr fun x₀ ↦ ?_
  rw [Pi.mul_apply]
  ring

private theorem integrable_of_poissonSampleRestMeasure (g : α → ℝ) (p : ℕ × (ℕ → α))
    {f : α → ℝ} (hf : Measurable f) :
    Integrable f (poissonSampleRestMeasure g p) := by
  rcases p with ⟨_ | n, x⟩
  · simp [poissonSampleRestMeasure_apply_zero]
  · have hsum : poissonSampleRestMeasure g (n + 1, x) =
        ∑ i ∈ Finset.range (n + 1),
          if i = poissonSampleArgmax g (n + 1, x) then 0 else Measure.dirac (x i) := by
      ext s hs
      rw [poissonSampleRestMeasure_apply]
      simp only [sum_apply]
      have hflt : (Finset.range (n + 1)).filter
          (fun i ↦ i ≠ poissonSampleArgmax g (n + 1, x)) =
          (Finset.range (n + 1)).erase (poissonSampleArgmax g (n + 1, x)) := by
        ext i
        simp [and_comm]
      rw [← hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i = poissonSampleArgmax g (n + 1, x) <;> simp [h]
    rw [hsum]
    refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
    by_cases h : i = poissonSampleArgmax g (n + 1, x)
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      exact integrable_zero_measure
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      refine ⟨hf.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_dirac' _ hf.eNorm]
      exact eNorm_lt_top

private theorem measurable_integral_poissonSampleRestMeasure {g : α → ℝ} (hg : Measurable g)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    Measurable fun p : ℕ × (ℕ → α) ↦ ∫ y, f y ∂poissonSampleRestMeasure g p := by
  have heq : (fun p : ℕ × (ℕ → α) ↦ ∫ y, f y ∂poissonSampleRestMeasure g p) =
      fun p ↦ (∫⁻ y, ENNReal.ofReal (f y) ∂poissonSampleRestMeasure g p).toReal := by
    funext p
    have hint := integrable_of_poissonSampleRestMeasure g p hf
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hint.aestronglyMeasurable]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral hf.ennreal_ofReal).comp
      (measurable_poissonSampleRestMeasure hg))

private theorem expNeg_ofReal {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal ht, ENNReal.expNeg_coe, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_mk, Real.coe_toNNReal _ (Real.exp_pos _).le]

private theorem expNeg_lintegral_ofReal_rest_eq_exp (g : α → ℝ) (p : ℕ × (ℕ → α))
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    ((ENNReal.expNeg (∫⁻ y, ENNReal.ofReal (f y) ∂poissonSampleRestMeasure g p) : ℝ≥0∞)).toReal =
      Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) := by
  have hint := integrable_of_poissonSampleRestMeasure g p hf
  have hI_nn : 0 ≤ ∫ y, f y ∂poissonSampleRestMeasure g p := integral_nonneg hf_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn),
    expNeg_ofReal hI_nn, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem expNeg_lintegral_ofReal_Iio_eq_exp (Q : Measure α) [IsProbabilityMeasure Q]
    (g : α → ℝ) (r : ℝ≥0) {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (x₀ : ℝ) :
    ((ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ y in g ⁻¹' Set.Iio x₀,
          1 - (ENNReal.expNeg (ENNReal.ofReal (f y)) : ℝ≥0∞) ∂Q) : ℝ≥0∞)).toReal =
      Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) := by
  have hfun_eq : (fun y : α ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (f y)) : ℝ≥0∞)) =
      fun y ↦ ENNReal.ofReal (1 - Real.exp (-f y)) := by
    funext y
    rw [expNeg_ofReal (hf_nn y), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  have hint : IntegrableOn (fun y : α ↦ 1 - Real.exp (-f y)) (g ⁻¹' Set.Iio x₀) Q := by
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound
      ((measurable_const.sub (Real.measurable_exp.comp hf.neg)).aestronglyMeasurable) 1
      (Eventually.of_forall fun y ↦ ?_)
    have h0 : 0 ≤ 1 - Real.exp (-f y) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn y)))
    have h1 : 1 - Real.exp (-f y) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hnn : 0 ≤ᵐ[Q.restrict (g ⁻¹' Set.Iio x₀)] fun y ↦ 1 - Real.exp (-f y) :=
    Eventually.of_forall fun y ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn y)))
  have hI_nn : 0 ≤ ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q :=
    integral_nonneg_of_ae hnn
  rw [hfun_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_mul r.coe_nonneg,
    expNeg_ofReal (mul_nonneg r.coe_nonneg hI_nn), ENNReal.toReal_ofReal (Real.exp_pos _).le,
    neg_mul]

private theorem measurable_setIntegral_one_sub_exp_neg (Q : Measure α) [IsProbabilityMeasure Q]
    (g : α → ℝ) {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    Measurable fun x₀ : ℝ ↦ ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q := by
  have hint : Integrable (fun y : α ↦ 1 - Real.exp (-f y)) Q := by
    refine Integrable.of_bound
      ((measurable_const.sub (Real.measurable_exp.comp hf.neg)).aestronglyMeasurable) 1
      (Eventually.of_forall fun y ↦ ?_)
    have h0 : 0 ≤ 1 - Real.exp (-f y) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn y)))
    have h1 : 1 - Real.exp (-f y) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hmono : Monotone fun x₀ : ℝ ↦ ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q := by
    intro x₀ x₁ hx
    exact setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun y ↦
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn y))))
      (Eventually.of_forall fun _ hy ↦ lt_of_lt_of_le hy hx)
  exact hmono.measurable

private theorem integral_exp_neg_rest_poissonSample_nonneg (Q : Measure α)
    [IsProbabilityMeasure Q] {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)]
    (r : ℝ≥0) {K : ℝ → ℝ} (hK : Measurable K) (hK_nn : ∀ x, 0 ≤ K x) {f : α → ℝ}
    (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ p in poissonSampleNonempty,
        K (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) =
      (r : ℝ) * ∫ x₀ : ℝ,
        K x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)
        ∂(Q.map g) := by
  let P : Measure (ℕ × (ℕ → α)) := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
  have hP_nonneg : ∀ p, 0 ≤ K (poissonSampleMax g p) *
      Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) :=
    fun p ↦ mul_nonneg (hK_nn _) (Real.exp_pos _).le
  have hLHS_meas : Measurable fun p : ℕ × (ℕ → α) ↦
      K (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) :=
    (hK.comp (measurable_poissonSampleMax hg)).mul
      (Real.measurable_exp.comp (measurable_integral_poissonSampleRestMeasure hg hf hf_nn).neg)
  have hI_meas := measurable_setIntegral_one_sub_exp_neg Q g hf hf_nn
  have hRHS_meas : Measurable fun x₀ : ℝ ↦
      K x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
        Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) :=
    ((hK.mul (Real.measurable_exp.comp
      (measurable_const.mul ((monotone_cdf (Q.map g)).measurable.sub measurable_const)))).mul
      (Real.measurable_exp.comp (measurable_const.mul hI_meas)))
  have hRHS_nonneg : ∀ x₀ : ℝ, 0 ≤ K x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
      Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) :=
    fun x₀ ↦ mul_nonneg (mul_nonneg (hK_nn _) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hlin := lintegral_expNeg_rest_poissonSample Q hg r (hK.ennreal_ofReal) hf.ennreal_ofReal
  have hL_eq :
      ∫⁻ p in poissonSampleNonempty,
          ENNReal.ofReal (K (poissonSampleMax g p) *
            Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)) ∂P =
        ∫⁻ p in poissonSampleNonempty,
          ENNReal.ofReal (K (poissonSampleMax g p)) *
            (ENNReal.expNeg (∫⁻ y, ENNReal.ofReal (f y) ∂poissonSampleRestMeasure g p) : ℝ≥0∞)
          ∂P := by
    refine lintegral_congr fun p ↦ ?_
    rw [ENNReal.ofReal_mul (hK_nn _), ← expNeg_lintegral_ofReal_rest_eq_exp g p hf hf_nn,
      ENNReal.ofReal_toReal ENNReal.coe_ne_top]
  have hR_eq :
      ∫⁻ x₀ : ℝ,
          ENNReal.ofReal (K x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
            Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q))
          ∂(Q.map g) =
        ∫⁻ x₀ : ℝ,
          ENNReal.ofReal (K x₀) * ENNReal.ofReal (Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1))) *
            (ENNReal.expNeg ((r : ℝ≥0∞) *
              ∫⁻ y in g ⁻¹' Set.Iio x₀,
                1 - (ENNReal.expNeg (ENNReal.ofReal (f y)) : ℝ≥0∞) ∂Q) : ℝ≥0∞)
          ∂(Q.map g) := by
    refine lintegral_congr fun x₀ ↦ ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hK_nn _) (Real.exp_pos _).le),
      ENNReal.ofReal_mul (hK_nn _),
      ← expNeg_lintegral_ofReal_Iio_eq_exp Q g r hf hf_nn x₀,
      ENNReal.ofReal_toReal ENNReal.coe_ne_top]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hP_nonneg)
      hLHS_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hRHS_nonneg)
      hRHS_meas.aestronglyMeasurable,
    hL_eq, hlin, ← hR_eq, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem integrable_exp_neg_rest_poissonSample
    {g : α → ℝ} (hg : Measurable g) {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ}
    (hB_bdd : ∀ x, |B x| ≤ C) {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (μ : Measure (ℕ × (ℕ → α))) [IsFiniteMeasure μ] :
    Integrable (fun p : ℕ × (ℕ → α) ↦
      B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)) μ := by
  refine Integrable.of_bound
    (((hB.comp (measurable_poissonSampleMax hg)).mul
      (Real.measurable_exp.comp
        (measurable_integral_poissonSampleRestMeasure hg hf hf_nn).neg)).aestronglyMeasurable)
    (max C 0) (Eventually.of_forall fun p ↦ ?_)
  have hexp_le : Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf_nn))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |B (poissonSampleMax g p)| * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
      ≤ |B (poissonSampleMax g p)| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ ≤ max C 0 := by rw [mul_one]; exact (hB_bdd _).trans (le_max_left _ _)

private theorem integrable_rhs_exp_neg_rest (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (r : ℝ≥0) {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ} (hB_bdd : ∀ x, |B x| ≤ C)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    Integrable (fun x₀ : ℝ ↦
      B x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
        Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)) (Q.map g) := by
  have hI_meas := measurable_setIntegral_one_sub_exp_neg Q g hf hf_nn
  have hm : Measurable fun x₀ : ℝ ↦
      B x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
        Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) :=
    (hB.mul (Real.measurable_exp.comp
      (measurable_const.mul ((monotone_cdf (Q.map g)).measurable.sub measurable_const)))).mul
      (Real.measurable_exp.comp (measurable_const.mul hI_meas))
  refine Integrable.of_bound hm.aestronglyMeasurable (max C 0) (Eventually.of_forall fun x₀ ↦ ?_)
  have hcdf1 : cdf (Q.map g) x₀ ≤ 1 := cdf_le_one _ _
  have hexp1 : Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos r.coe_nonneg (sub_nonpos.mpr hcdf1))
  have hI_nn : 0 ≤ ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q :=
    integral_nonneg_of_ae (Eventually.of_forall fun y ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn y))))
  have hexp2 : Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.coe_nonneg) hI_nn)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc |B x₀| * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
        Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)
      ≤ |B x₀| * 1 * Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _))
          (Real.exp_pos _).le
    _ ≤ |B x₀| * 1 * 1 :=
        mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (abs_nonneg _) zero_le_one)
    _ ≤ max C 0 := by rw [mul_one, mul_one]; exact (hB_bdd x₀).trans (le_max_left _ _)

/-- Real Bochner Laplace functional identity over `poissonSampleNonempty` for any bounded
measurable test function `B` of the maximum score and nonnegative measurable `f` on points. -/
theorem integral_exp_neg_rest_poissonSample (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] (r : ℝ≥0)
    {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ} (hB_bdd : ∀ x, |B x| ≤ C)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ p in poissonSampleNonempty,
        B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) =
      (r : ℝ) * ∫ x₀ : ℝ,
        B x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)
        ∂(Q.map g) := by
  let Bp : ℝ → ℝ := fun x ↦ max (B x) 0
  let Bn : ℝ → ℝ := fun x ↦ max (-B x) 0
  have hBp_meas : Measurable Bp := hB.max measurable_const
  have hBn_meas : Measurable Bn := hB.neg.max measurable_const
  have hBp_bdd : ∀ x, Bp x ≤ max C 0 := fun x ↦
    max_le ((le_abs_self _).trans ((hB_bdd x).trans (le_max_left _ _))) (le_max_right _ _)
  have hBn_bdd : ∀ x, Bn x ≤ max C 0 := fun x ↦
    max_le ((neg_le_abs _).trans ((hB_bdd x).trans (le_max_left _ _))) (le_max_right _ _)
  have hBp_abs : ∀ x, |Bp x| ≤ max C 0 := fun x ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact hBp_bdd x
  have hBn_abs : ∀ x, |Bn x| ≤ max C 0 := fun x ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact hBn_bdd x
  have hpos := integral_exp_neg_rest_poissonSample_nonneg Q hg r hBp_meas
    (fun _ ↦ le_max_right _ _) hf hf_nn
  have hneg := integral_exp_neg_rest_poissonSample_nonneg Q hg r hBn_meas
    (fun _ ↦ le_max_right _ _) hf hf_nn
  have hsub_L : (fun p : ℕ × (ℕ → α) ↦
        B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)) =
      fun p ↦ Bp (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) -
        Bn (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) := by
    funext p
    have hB_eq : B (poissonSampleMax g p) = Bp (poissonSampleMax g p) - Bn (poissonSampleMax g p) :=
      (max_zero_sub_max_neg_zero_eq_self _).symm
    rw [hB_eq, sub_mul]
  have hsub_R : (fun x₀ : ℝ ↦
        B x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)) =
      fun x₀ ↦ Bp x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) -
        Bn x₀ * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q) := by
    funext x₀
    have hB_eq : B x₀ = Bp x₀ - Bn x₀ := (max_zero_sub_max_neg_zero_eq_self _).symm
    rw [hB_eq]
    ring
  rw [hsub_L, hsub_R,
    integral_sub (integrable_exp_neg_rest_poissonSample hg hBp_meas hBp_abs hf hf_nn _)
      (integrable_exp_neg_rest_poissonSample hg hBn_meas hBn_abs hf hf_nn _),
    integral_sub (integrable_rhs_exp_neg_rest Q r hBp_meas hBp_abs hf hf_nn)
      (integrable_rhs_exp_neg_rest Q r hBn_meas hBn_abs hf hf_nn),
    hpos, hneg, mul_sub]

/-- Conditioned on `poissonSampleNonempty`, real Bochner expectation of `B (poissonSampleMax g) *
exp (-∫ f d(poissonSampleRestMeasure g))` expressed as an integral against `Q.map g`. -/
theorem cond_integral_exp_neg_rest_poissonSample (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ} (hB_bdd : ∀ x, |B x| ≤ C)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ p, B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫ x₀ : ℝ,
        B x₀ * condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀ *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)
        ∂(Q.map g) := by
  let P : Measure (ℕ × (ℕ → α)) := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
  have hden_pos : 0 < 1 - Real.exp (-(r : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hcond_eq :
      ∫ p, B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
          ∂(P[| poissonSampleNonempty]) =
        (P.real poissonSampleNonempty)⁻¹ *
          ∫ p in poissonSampleNonempty,
            B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p) ∂P := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, Measure.real_def,
      ENNReal.toReal_inv]
  have hP_real : P.real poissonSampleNonempty = 1 - Real.exp (-(r : ℝ)) := by
    rw [Measure.real_def, measure_poissonSampleNonempty, ENNReal.toReal_ofReal hden_pos.le]
  rw [hcond_eq, hP_real, integral_exp_neg_rest_poissonSample Q hg r hB hB_bdd hf hf_nn,
    ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  simp only [condMaxScorePDFReal_apply, mul_one]
  ring

/-- Conditional Laplace expectation of `poissonSampleRestMeasure g` given `poissonSampleMax g`,
expressed as an integral against the conditional distribution of `poissonSampleMax g`. -/
theorem cond_integral_exp_neg_rest_poissonSample_eq (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ} (hB_bdd : ∀ x, |B x| ≤ C)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ p, B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫ x₀ : ℝ,
        B x₀ * Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)
        ∂(Measure.map (poissonSampleMax g)
          (((poissonMeasure r).prod
            (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty])) := by
  have hlaw := cond_hasLaw_poissonSampleMax Q hg hr
  have hd_meas : Measurable fun x₀ : ℝ ↦
      condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀ :=
    condMaxScorePDFReal_one_measurable Q g r
  have hd_nn : 0 ≤ᵐ[Q.map g] fun x₀ : ℝ ↦
      condMaxScorePDFReal r (cdf (Q.map g)) (fun _ ↦ 1) x₀ :=
    Eventually.of_forall fun _ ↦ condMaxScorePDFReal_nonneg r.coe_nonneg _ (by norm_num)
  rw [hlaw.map_eq,
    TauCeti.Probability.integral_withDensity_ofReal hd_meas.aemeasurable hd_nn,
    cond_integral_exp_neg_rest_poissonSample Q hg hr hB hB_bdd hf hf_nn]
  refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  ring

/-- Lebesgue-density form of `cond_integral_exp_neg_rest_poissonSample` when `Q.map g` has a
nonnegative real density `f₀`. -/
theorem cond_integral_exp_neg_rest_poissonSample_withDensity (Q : Measure α)
    [IsProbabilityMeasure Q] {g : α → ℝ} (hg : Measurable g) {r : ℝ≥0} (hr : 0 < r)
    {f₀ : ℝ → ℝ} (hf₀ : AEMeasurable f₀ volume) (hf₀_nn : ∀ᵐ x ∂volume, 0 ≤ f₀ x)
    (hQ : Q.map g = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    {B : ℝ → ℝ} (hB : Measurable B) {C : ℝ} (hB_bdd : ∀ x, |B x| ≤ C)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ p, B (poissonSampleMax g p) * Real.exp (- ∫ y, f y ∂poissonSampleRestMeasure g p)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫ x₀ : ℝ,
        condMaxScorePDFReal r (cdf (Q.map g)) f₀ x₀ * B x₀ *
          Real.exp (-(r : ℝ) * ∫ y in g ⁻¹' Set.Iio x₀, (1 - Real.exp (-f y)) ∂Q)
        ∂volume := by
  have : NullSingletonClass (Q.map g) := nullSingletonClass_of_eq_withDensity hQ
  have hlaw := cond_hasLaw_poissonSampleMax_withDensity Q hg hr hf₀ hQ
  have hd_meas : AEMeasurable (fun x₀ : ℝ ↦ condMaxScorePDFReal r (cdf (Q.map g)) f₀ x₀) volume :=
    aemeasurable_condMaxScorePDFReal (Q.map g) r hf₀
  have hd_nn : 0 ≤ᵐ[volume] fun x₀ : ℝ ↦ condMaxScorePDFReal r (cdf (Q.map g)) f₀ x₀ :=
    hf₀_nn.mono fun _ hx₀ ↦ condMaxScorePDFReal_nonneg r.coe_nonneg _ hx₀
  rw [cond_integral_exp_neg_rest_poissonSample_eq Q hg hr hB hB_bdd hf hf_nn, hlaw.map_eq,
    TauCeti.Probability.integral_withDensity_ofReal hd_meas hd_nn]
  refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_assoc]

end LaplaceFunctional

end ProbabilityTheory
