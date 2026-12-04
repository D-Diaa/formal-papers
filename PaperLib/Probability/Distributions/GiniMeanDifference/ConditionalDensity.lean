module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib

import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Skew-Symmetric Densities, Diagonal Conditional CDFs, and Bivariate Extrema Densities

This module develops the measure-theoretic theory connecting Azzalini skew-symmetric densities,
diagonal regular conditional cumulative distribution functions `x ↦ F_{X | Y = x}(x)` constructed
via `ProbabilityTheory.condDistrib`, stress–strength reliability `P(X ≤ Y)`, conditional selection
densities, and the Arellano-Valle–Genton probability density formulas for the pointwise maximum and
minimum of two real random variables with marginal densities and tie-free joint law.

## Main declarations

- `PaperLib.ProbabilityTheory.IsSkewingFunction`,
  `PaperLib.ProbabilityTheory.skewSymmetricPDFReal`: Azzalini skewing functions and skew-symmetric
  densities `x ↦ 2 * f x * π x`, with
  `PaperLib.ProbabilityTheory.isSkewingFunction_cdf_comp_mul`,
  `PaperLib.ProbabilityTheory.isSkewingFunction_cdf_gaussianReal`,
  `PaperLib.ProbabilityTheory.not_isSkewingFunction_const_one`, Azzalini's integration identities
  `PaperLib.ProbabilityTheory.integral_mul_eq_half_of_ae_even_of_ae_skew` and
  `PaperLib.ProbabilityTheory.integral_mul_eq_half_of_even_of_isSkewingFunction`,
  `PaperLib.ProbabilityTheory.integral_skewSymmetricPDFReal_eq_one`, and
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_withDensity_skewSymmetricPDFReal`.
- `PaperLib.ProbabilityTheory.diagCondCDF`: diagonal regular conditional CDF
  `diagCondCDF X Y P x = cdf (condDistrib X Y P x) x`, with
  `PaperLib.ProbabilityTheory.measurable_diagCondCDF` and bridges
  `PaperLib.ProbabilityTheory.diagCondCDF_ae_eq_of_condDistrib_ae_eq`,
  `PaperLib.ProbabilityTheory.diagCondCDF_ae_eq_volume_of_condDistrib_ae_eq`,
  `PaperLib.ProbabilityTheory.pdf_mul_diagCondCDF_ae_eq_of_condDistrib_ae_eq`,
  `PaperLib.ProbabilityTheory.IndepFun.diagCondCDF_ae_eq_cdf`, and
  `PaperLib.ProbabilityTheory.IdentDistrib.diagCondCDF_ae_eq`.
- `PaperLib.ProbabilityTheory.stressStrength`, `PaperLib.ProbabilityTheory.condLePDFReal`,
  `PaperLib.ProbabilityTheory.condLeMeasure`: stress–strength reliability and conditional selection
  laws, with `PaperLib.ProbabilityTheory.stressStrength_add_symm_of_ae_ne`,
  `PaperLib.ProbabilityTheory.setIntegral_diagCondCDF_map_Iic`,
  `PaperLib.ProbabilityTheory.integral_diagCondCDF_map_eq_stressStrength`,
  `PaperLib.ProbabilityTheory.integral_pdf_mul_diagCondCDF_eq_stressStrength`,
  `PaperLib.ProbabilityTheory.integral_condLePDFReal_eq_one`, and
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_condLeMeasure`.
- `PaperLib.ProbabilityTheory.cdf_max_eq_setIntegral_Iic`,
  `PaperLib.ProbabilityTheory.map_max_eq_withDensity`,
  `PaperLib.ProbabilityTheory.hasPDF_max_of_ae_ne`,
  `PaperLib.ProbabilityTheory.pdf_max_toReal_ae_eq`,
  `PaperLib.ProbabilityTheory.map_min_eq_withDensity`,
  `PaperLib.ProbabilityTheory.hasPDF_min_of_ae_ne`,
  `PaperLib.ProbabilityTheory.pdf_min_toReal_ae_eq`,
  `PaperLib.ProbabilityTheory.pdf_min_toReal_ae_eq_sub_max`:
  Arellano-Valle–Genton density formulas for `max X Y` and `min X Y`.
- `PaperLib.ProbabilityTheory.integrable_mul_pdf_mul_diagCondCDF`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_eq_integral_diagCondCDF`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_eq_condLeMeasure`,
  `PaperLib.ProbabilityTheory.hasPDF_coord_of_hasPDF_euclideanSpace`,
  `PaperLib.ProbabilityTheory.ae_ne_coord_of_hasPDF_euclideanSpace`: pairwise absolute-difference
  formulas and coordinate properties for `EuclideanSpace ℝ (Fin n)` random vectors with joint
  densities.
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Azzalini skewing functions and skew-symmetric densities -/

/-- An Azzalini skewing function on `ℝ`: a `[0, 1]`-valued function `π` satisfying the reflection
relation `π (-x) = 1 - π x` for all `x : ℝ`. -/
def IsSkewingFunction (π : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ π x ∧ π x ≤ 1) ∧ ∀ x, π (-x) = 1 - π x

/-- Definitional unfolding of `IsSkewingFunction`. -/
theorem isSkewingFunction_def (π : ℝ → ℝ) :
    IsSkewingFunction π ↔ (∀ x, 0 ≤ π x ∧ π x ≤ 1) ∧ ∀ x, π (-x) = 1 - π x := Iff.rfl

/-- Characterization of `IsSkewingFunction`. -/
theorem isSkewingFunction_iff {π : ℝ → ℝ} :
    IsSkewingFunction π ↔ (∀ x, 0 ≤ π x ∧ π x ≤ 1) ∧ ∀ x, π (-x) = 1 - π x := Iff.rfl

/-- An Azzalini skewing function takes nonnegative values. -/
theorem IsSkewingFunction.nonneg {π : ℝ → ℝ} (hπ : IsSkewingFunction π) (x : ℝ) : 0 ≤ π x :=
  (hπ.1 x).1

/-- An Azzalini skewing function is bounded above by `1`. -/
theorem IsSkewingFunction.le_one {π : ℝ → ℝ} (hπ : IsSkewingFunction π) (x : ℝ) : π x ≤ 1 :=
  (hπ.1 x).2

/-- Reflection identity `π (-x) = 1 - π x` for an Azzalini skewing function. -/
theorem IsSkewingFunction.apply_neg {π : ℝ → ℝ} (hπ : IsSkewingFunction π) (x : ℝ) :
    π (-x) = 1 - π x := hπ.2 x

/-- Every Azzalini skewing function takes the value `1 / 2` at the origin. -/
theorem IsSkewingFunction.apply_zero {π : ℝ → ℝ} (hπ : IsSkewingFunction π) : π 0 = 1 / 2 := by
  have h := hπ.apply_neg 0; rw [neg_zero] at h; linarith

/-- For any negation-invariant, atomless probability measure `μ` on `ℝ` and any scalar `c : ℝ`,
the linearly rescaled cumulative distribution function `x ↦ cdf μ (c * x)` is an Azzalini skewing
function. -/
theorem isSkewingFunction_cdf_comp_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] [NullSingletonClass μ] (c : ℝ) :
    IsSkewingFunction (fun x ↦ cdf μ (c * x)) := by
  refine ⟨fun x ↦ ⟨cdf_nonneg μ (c * x), cdf_le_one μ (c * x)⟩, fun x ↦ ?_⟩
  have hneg : cdf μ.neg (c * x) = 1 - cdf μ (-(c * x)) :=
    Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-(c * x)))
  rw [Measure.neg_eq_self μ] at hneg
  dsimp only
  rw [mul_neg]
  linarith

/-- Positive benchmark: the standard normal cumulative distribution function
`cdf (gaussianReal 0 1)` is an Azzalini skewing function. -/
theorem isSkewingFunction_cdf_gaussianReal : IsSkewingFunction (cdf (gaussianReal 0 1)) := by
  have hneg : (gaussianReal 0 1).IsNegInvariant :=
    ⟨by simpa only [Measure.neg_def, neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hatom : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  simpa only [one_mul] using isSkewingFunction_cdf_comp_mul (gaussianReal 0 1) 1

/-- Negative benchmark: the constant function `1` is not an Azzalini skewing function. -/
theorem not_isSkewingFunction_const_one : ¬ IsSkewingFunction (fun _ ↦ (1 : ℝ)) := fun h ↦ by
  have h0 := h.apply_zero; norm_num at h0

/-- Azzalini's skew-symmetric probability density function `x ↦ 2 * f x * π x` built from a base
density `f` and a skewing function `π`. -/
def skewSymmetricPDFReal (f π : ℝ → ℝ) (x : ℝ) : ℝ := 2 * f x * π x

/-- Definitional unfolding of `skewSymmetricPDFReal`. -/
theorem skewSymmetricPDFReal_def (f π : ℝ → ℝ) :
    skewSymmetricPDFReal f π = fun x ↦ 2 * f x * π x := by rfl

@[simp, grind =]
theorem skewSymmetricPDFReal_apply (f π : ℝ → ℝ) (x : ℝ) :
    skewSymmetricPDFReal f π x = 2 * f x * π x := by rfl

/-- `skewSymmetricPDFReal f π x` is nonnegative whenever `f x` and `π x` are nonnegative. -/
theorem skewSymmetricPDFReal_nonneg {f π : ℝ → ℝ} {x : ℝ} (hf : 0 ≤ f x) (hπ : 0 ≤ π x) :
    0 ≤ skewSymmetricPDFReal f π x := by
  rw [skewSymmetricPDFReal_apply]; positivity

/-- Measurability of `skewSymmetricPDFReal f π` from measurability of `f` and `π`. -/
@[fun_prop]
theorem measurable_skewSymmetricPDFReal {f π : ℝ → ℝ} (hf : Measurable f) (hπ : Measurable π) :
    Measurable (skewSymmetricPDFReal f π) := by
  rw [skewSymmetricPDFReal_def]; fun_prop

private lemma integrable_mul_of_ae_unit_interval {f π : ℝ → ℝ} (hf_int : Integrable f volume)
    (hπ_meas : AEStronglyMeasurable π volume) (hπ_bdd : ∀ᵐ x ∂volume, 0 ≤ π x ∧ π x ≤ 1) :
    Integrable (fun x ↦ f x * π x) volume := by
  refine hf_int.mono (hf_int.aestronglyMeasurable.mul hπ_meas) ?_
  filter_upwards [hπ_bdd] with x hx
  rw [norm_mul, Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg (f x)) hx.2

private lemma isProbabilityMeasure_withDensity_ofReal {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ x, g x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_one, ENNReal.ofReal_one]

/-- **Azzalini's lemma (almost-everywhere form)**: if `f : ℝ → ℝ` is Lebesgue-integrable and
almost everywhere even, and `π : ℝ → ℝ` is almost everywhere `[0, 1]`-valued with
`π (-x) = 1 - π x` almost everywhere, then `∫ x, f x * π x = (∫ x, f x) / 2`. -/
theorem integral_mul_eq_half_of_ae_even_of_ae_skew {f π : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_even : (fun x ↦ f (-x)) =ᵐ[volume] f) (hπ_meas : AEStronglyMeasurable π volume)
    (hπ : ∀ᵐ x ∂volume, 0 ≤ π x ∧ π x ≤ 1 ∧ π (-x) = 1 - π x) :
    ∫ x, f x * π x = (∫ x, f x) / 2 := by
  have hprod_int : Integrable (fun x ↦ f x * π x) volume :=
    integrable_mul_of_ae_unit_interval hf_int hπ_meas (hπ.mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
  have hneg : ∫ x, f (-x) * π (-x) = ∫ x, f x * π x :=
    integral_neg_eq_self (fun x ↦ f x * π x) volume
  have hcongr : ∫ x, f (-x) * π (-x) = ∫ x, (f x - f x * π x) := by
    refine integral_congr_ae ?_
    filter_upwards [hf_even, hπ] with x hfx hπx using by rw [hfx, hπx.2.2]; ring
  rw [hcongr, integral_sub hf_int hprod_int] at hneg
  linarith

/-- **Azzalini's lemma**: if `f : ℝ → ℝ` is Lebesgue-integrable and almost everywhere even, and
`π : ℝ → ℝ` is a measurable Azzalini skewing function, then `∫ x, f x * π x = (∫ x, f x) / 2`. -/
theorem integral_mul_eq_half_of_even_of_isSkewingFunction {f π : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_even : (fun x ↦ f (-x)) =ᵐ[volume] f)
    (hπ_meas : AEStronglyMeasurable π volume) (hπ : IsSkewingFunction π) :
    ∫ x, f x * π x = (∫ x, f x) / 2 :=
  integral_mul_eq_half_of_ae_even_of_ae_skew hf_int hf_even hπ_meas
    (ae_of_all _ fun x ↦ ⟨hπ.nonneg x, hπ.le_one x, hπ.apply_neg x⟩)

/-- Almost-everywhere skewing version of unit normalization for `skewSymmetricPDFReal`. -/
theorem integral_skewSymmetricPDFReal_eq_one_of_ae {f π : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_even : (fun x ↦ f (-x)) =ᵐ[volume] f) (hf_one : ∫ x, f x = 1)
    (hπ_meas : AEStronglyMeasurable π volume)
    (hπ : ∀ᵐ x ∂volume, 0 ≤ π x ∧ π x ≤ 1 ∧ π (-x) = 1 - π x) :
    ∫ x, skewSymmetricPDFReal f π x = 1 := by
  have hrew : (fun x ↦ skewSymmetricPDFReal f π x) = fun x ↦ 2 * (f x * π x) := by
    ext x; simp [mul_assoc]
  rw [hrew, integral_const_mul,
    integral_mul_eq_half_of_ae_even_of_ae_skew hf_int hf_even hπ_meas hπ, hf_one]
  norm_num

/-- If `f` is an almost everywhere even integrable function with `∫ x, f x = 1` and `π` is a
measurable Azzalini skewing function, then `skewSymmetricPDFReal f π` integrates to `1`. -/
theorem integral_skewSymmetricPDFReal_eq_one {f π : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_even : (fun x ↦ f (-x)) =ᵐ[volume] f) (hf_one : ∫ x, f x = 1)
    (hπ_meas : AEStronglyMeasurable π volume) (hπ : IsSkewingFunction π) :
    ∫ x, skewSymmetricPDFReal f π x = 1 :=
  integral_skewSymmetricPDFReal_eq_one_of_ae hf_int hf_even hf_one hπ_meas
    (ae_of_all _ fun x ↦ ⟨hπ.nonneg x, hπ.le_one x, hπ.apply_neg x⟩)

/-- A nonnegative, almost everywhere even probability density `f` skewed by a measurable Azzalini
skewing function `π` induces a probability measure on `ℝ` via `volume.withDensity`. -/
theorem isProbabilityMeasure_withDensity_skewSymmetricPDFReal {f π : ℝ → ℝ}
    (hf_nonneg : 0 ≤ᵐ[volume] f) (hf_int : Integrable f volume)
    (hf_even : (fun x ↦ f (-x)) =ᵐ[volume] f) (hf_one : ∫ x, f x = 1)
    (hπ_meas : AEStronglyMeasurable π volume) (hπ : IsSkewingFunction π) :
    IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (skewSymmetricPDFReal f π x))) := by
  have hskew_int : Integrable (skewSymmetricPDFReal f π) volume := by
    have hprod := integrable_mul_of_ae_unit_interval hf_int hπ_meas
      (ae_of_all _ fun x ↦ ⟨hπ.nonneg x, hπ.le_one x⟩)
    simpa [skewSymmetricPDFReal_def, mul_assoc] using hprod.const_mul (2 : ℝ)
  have hskew_nn : 0 ≤ᵐ[volume] skewSymmetricPDFReal f π := by
    filter_upwards [hf_nonneg] with x hx using skewSymmetricPDFReal_nonneg hx (hπ.nonneg x)
  exact isProbabilityMeasure_withDensity_ofReal hskew_int hskew_nn
    (integral_skewSymmetricPDFReal_eq_one hf_int hf_even hf_one hπ_meas hπ)

/-! ### Diagonal conditional CDF, stress–strength reliability, and selection density -/

section CondDensity

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Diagonal regular conditional cumulative distribution function
`x ↦ F_{X | Y = x}(x) = (condDistrib X Y P x).real (Set.Iic x)`, defined via
`ProbabilityTheory.condDistrib` and `ProbabilityTheory.cdf`. -/
noncomputable def diagCondCDF (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) : ℝ :=
  cdf (condDistrib X Y P x) x

/-- Definitional unfolding of `diagCondCDF`. -/
theorem diagCondCDF_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    diagCondCDF X Y P = fun x ↦ cdf (condDistrib X Y P x) x := by rfl

@[simp, grind =]
theorem diagCondCDF_apply (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    diagCondCDF X Y P x = cdf (condDistrib X Y P x) x := by rfl

/-- Evaluation of `diagCondCDF X Y P x` as the real conditional mass of `Set.Iic x`. -/
theorem diagCondCDF_eq_real (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    diagCondCDF X Y P x = (condDistrib X Y P x).real (Iic x) := by
  rw [diagCondCDF_apply, cdf_eq_real]

/-- `diagCondCDF` takes nonnegative values everywhere. -/
theorem diagCondCDF_nonneg (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    0 ≤ diagCondCDF X Y P x := cdf_nonneg _ _

/-- `diagCondCDF` is bounded above by `1` everywhere. -/
theorem diagCondCDF_le_one (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    diagCondCDF X Y P x ≤ 1 := cdf_le_one _ _

/-- `diagCondCDF` is invariant under `P`-almost-everywhere modification of `X` and `Y`. -/
theorem diagCondCDF_congr_ae {X X' Y Y' : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    diagCondCDF X Y P = diagCondCDF X' Y' P := by
  ext x; rw [diagCondCDF_apply, diagCondCDF_apply, condDistrib_congr hX hY]

/-- Joint measurability of `x ↦ diagCondCDF X Y P x` as a Borel function `ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_diagCondCDF (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (diagCondCDF X Y P) := by
  have h_eq : diagCondCDF X Y P =
      fun x ↦ ((condDistrib X Y P x) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1})).toReal := by
    ext x; rw [diagCondCDF_eq_real, measureReal_def]; rfl
  rw [h_eq]
  exact (Kernel.measurable_kernel_prodMk_left
    (measurableSet_le measurable_snd measurable_fst)).ennreal_toReal

/-- Bridge from `P.map Y`-a.e. identification of `condDistrib X Y P` with a kernel `κ` to
`P.map Y`-a.e. identification of `diagCondCDF X Y P`. -/
theorem diagCondCDF_ae_eq_of_condDistrib_ae_eq {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {κ : Kernel ℝ ℝ} (hκ : condDistrib X Y P =ᵐ[P.map Y] κ) :
    (fun x ↦ diagCondCDF X Y P x) =ᵐ[P.map Y] fun x ↦ cdf (κ x) x := by
  filter_upwards [hκ] with x hx using by rw [diagCondCDF_apply, hx]

/-- Bridge from `P.map Y`-a.e. identification of `condDistrib X Y P` with a kernel `κ` to
Lebesgue-a.e. identification of `diagCondCDF X Y P` when `Y` has an almost everywhere strictly
positive Lebesgue density. -/
theorem diagCondCDF_ae_eq_volume_of_condDistrib_ae_eq {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] [HasPDF Y P volume] (hpos : ∀ᵐ x ∂volume, 0 < pdf Y P volume x)
    {κ : Kernel ℝ ℝ} (hκ : condDistrib X Y P =ᵐ[P.map Y] κ) :
    (fun x ↦ diagCondCDF X Y P x) =ᵐ[volume] fun x ↦ cdf (κ x) x := by
  have hac : (volume : Measure ℝ) ≪ P.map Y := by
    rw [map_eq_withDensity_pdf Y P volume]
    exact withDensity_absolutelyContinuous' (measurable_pdf Y P volume).aemeasurable
      (hpos.mono fun _ hx ↦ hx.ne')
  exact hac.ae_eq (diagCondCDF_ae_eq_of_condDistrib_ae_eq hκ)

/-- Density-weighted bridge from `P.map Y`-a.e. identification of `condDistrib X Y P` with `κ` to
Lebesgue-a.e. equality after multiplying by `(pdf Y P volume x).toReal`, requiring no positivity
assumption on the marginal density. -/
theorem pdf_mul_diagCondCDF_ae_eq_of_condDistrib_ae_eq {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] [HasPDF Y P volume] {κ : Kernel ℝ ℝ}
    (hκ : condDistrib X Y P =ᵐ[P.map Y] κ) :
    (fun x ↦ (pdf Y P volume x).toReal * diagCondCDF X Y P x) =ᵐ[volume]
      fun x ↦ (pdf Y P volume x).toReal * cdf (κ x) x := by
  have hnull : (P.map Y) {x | condDistrib X Y P x ≠ κ x} = 0 := hκ
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  rw [map_eq_setLIntegral_pdf Y P volume hN_meas,
    lintegral_eq_zero_iff (measurable_pdf Y P volume)] at hN_zero
  filter_upwards [(ae_restrict_iff' hN_meas).mp hN_zero] with x hx
  by_cases hxN : x ∈ N
  · simp [hx hxN]
  · rw [diagCondCDF_apply, show condDistrib X Y P x = κ x from not_not.mp fun hne ↦ hxN (hsub hne)]

/-- For independent random variables `X` and `Y` on a probability space, `diagCondCDF X Y P`
agrees `P.map Y`-almost everywhere with the unconditional CDF `cdf (P.map X)`. -/
theorem IndepFun.diagCondCDF_ae_eq_cdf {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (fun x ↦ diagCondCDF X Y P x) =ᵐ[P.map Y] fun x ↦ cdf (P.map X) x := by
  have hcond : condDistrib X Y P =ᵐ[P.map Y] Kernel.const ℝ (P.map X) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hY hX ?_
    rw [Measure.compProd_const, (indepFun_iff_map_prod_eq_prod_map_map hY hX).mp hXY.symm]
  filter_upwards [diagCondCDF_ae_eq_of_condDistrib_ae_eq hcond] with x hx using by simpa using hx

private lemma IdentDistrib.condDistrib_ae_eq {X₁ Y₁ : Ω → ℝ} {X₂ Y₂ : Ω' → ℝ}
    {P₁ : Measure Ω} {P₂ : Measure Ω'} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P₁ P₂) :
    condDistrib X₁ Y₁ P₁ =ᵐ[P₁.map Y₁] condDistrib X₂ Y₂ P₂ := by
  have hX₁ : AEMeasurable X₁ P₁ := measurable_fst.comp_aemeasurable h.aemeasurable_fst
  have hY₁ : AEMeasurable Y₁ P₁ := measurable_snd.comp_aemeasurable h.aemeasurable_fst
  have hX₂ : AEMeasurable X₂ P₂ := measurable_fst.comp_aemeasurable h.aemeasurable_snd
  have hY₂ : AEMeasurable Y₂ P₂ := measurable_snd.comp_aemeasurable h.aemeasurable_snd
  have hswap : P₁.map (fun ω ↦ (Y₁ ω, X₁ ω)) = P₂.map (fun ω ↦ (Y₂ ω, X₂ ω)) :=
    (h.comp measurable_swap).map_eq
  have hY : P₁.map Y₁ = P₂.map Y₂ := (h.comp measurable_snd).map_eq
  refine condDistrib_ae_eq_of_measure_eq_compProd hY₁ hX₁ ?_
  rw [hswap, ← compProd_map_condDistrib hY₂ hX₂, hY]

/-- If `(X₁, Y₁)` under `P₁` has the same joint distribution as `(X₂, Y₂)` under `P₂`, then
`diagCondCDF X₁ Y₁ P₁` agrees `P₁.map Y₁`-almost everywhere with `diagCondCDF X₂ Y₂ P₂`. -/
theorem IdentDistrib.diagCondCDF_ae_eq {X₁ Y₁ : Ω → ℝ} {X₂ Y₂ : Ω' → ℝ}
    {P₁ : Measure Ω} {P₂ : Measure Ω'} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P₁ P₂) :
    (fun x ↦ diagCondCDF X₁ Y₁ P₁ x) =ᵐ[P₁.map Y₁] fun x ↦ diagCondCDF X₂ Y₂ P₂ x :=
  diagCondCDF_ae_eq_of_condDistrib_ae_eq (IdentDistrib.condDistrib_ae_eq h)

/-- Stress–strength reliability `P.real {ω | X ω ≤ Y ω}` of a pair of real random variables. -/
noncomputable def stressStrength (X Y : Ω → ℝ) (P : Measure Ω) : ℝ := P.real {ω | X ω ≤ Y ω}

/-- Definitional unfolding of `stressStrength`. -/
theorem stressStrength_def (X Y : Ω → ℝ) (P : Measure Ω) :
    stressStrength X Y P = P.real {ω | X ω ≤ Y ω} := by rfl

/-- `stressStrength` is always nonnegative. -/
theorem stressStrength_nonneg (X Y : Ω → ℝ) (P : Measure Ω) : 0 ≤ stressStrength X Y P :=
  measureReal_nonneg

/-- On a probability space, `stressStrength X Y P` is at most `1`. -/
theorem stressStrength_le_one (X Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    stressStrength X Y P ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Stress–strength reliability depends only on the joint distribution of `(X, Y)`. -/
theorem IdentDistrib.stressStrength_eq {X₁ Y₁ : Ω → ℝ} {X₂ Y₂ : Ω' → ℝ}
    {P₁ : Measure Ω} {P₂ : Measure Ω'}
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P₁ P₂) :
    stressStrength X₁ Y₁ P₁ = stressStrength X₂ Y₂ P₂ := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  rw [stressStrength_def, stressStrength_def,
    show {ω | X₁ ω ≤ Y₁ ω} = (fun ω ↦ (X₁ ω, Y₁ ω)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} from rfl,
    show {ω | X₂ ω ≤ Y₂ ω} = (fun ω ↦ (X₂ ω, Y₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} from rfl,
    ← map_measureReal_apply_of_aemeasurable h.aemeasurable_fst hs,
    ← map_measureReal_apply_of_aemeasurable h.aemeasurable_snd hs, h.map_eq]

private lemma ae_eq_setOf_pair {X X' Y Y' : Ω → ℝ} {P : Measure Ω}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') (R : ℝ → ℝ → Prop) :
    {ω | R (X ω) (Y ω)} =ᵐ[P] {ω | R (X' ω) (Y' ω)} := by
  filter_upwards [hX, hY] with ω h1 h2 using by simp [h1, h2]

/-- When `X` and `Y` are almost everywhere measurable and almost surely distinct on a probability
space, their complementary stress–strength reliabilities sum to `1`. -/
theorem stressStrength_add_symm_of_ae_ne {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (htie : P {ω | X ω = Y ω} = 0) :
    stressStrength X Y P + stressStrength Y X P = 1 := by
  let X' := hX.mk X
  let Y' := hY.mk Y
  have htie' : P {ω | X' ω = Y' ω} = 0 := by
    rwa [← measure_congr (ae_eq_setOf_pair hX.ae_eq_mk hY.ae_eq_mk Eq)]
  have hlt₂ : {ω | Y' ω ≤ X' ω} =ᵐ[P] {ω | Y' ω < X' ω} := by
    rw [show {ω | Y' ω ≤ X' ω} = {ω | Y' ω < X' ω} ∪ {ω | X' ω = Y' ω} by
      ext ω; simp [le_iff_lt_or_eq, eq_comm]]
    exact union_ae_eq_left_of_ae_eq_empty ((ae_eq_empty).mpr htie')
  rw [stressStrength_def, stressStrength_def,
    measureReal_congr (ae_eq_setOf_pair hX.ae_eq_mk hY.ae_eq_mk (· ≤ ·)),
    measureReal_congr ((ae_eq_setOf_pair hY.ae_eq_mk hX.ae_eq_mk (· ≤ ·)).trans hlt₂),
    ← measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2)
      (measurableSet_lt hY.measurable_mk hX.measurable_mk),
    show {ω | X' ω ≤ Y' ω} ∪ {ω | Y' ω < X' ω} = univ by ext ω; simp [le_or_gt], probReal_univ]

private lemma setIntegral_diagCondCDF_map {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ y in s, diagCondCDF X Y P y ∂(P.map Y) = P.real {ω | Y ω ∈ s ∧ X ω ≤ Y ω} := by
  let g : ℝ → ℝ≥0∞ := fun y ↦ (condDistrib X Y P y) (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1})
  have hg_meas : Measurable g :=
    Kernel.measurable_kernel_prodMk_left (measurableSet_le measurable_snd measurable_fst)
  have hg_lt : ∀ᵐ y ∂(P.map Y).restrict s, g y < ∞ := ae_of_all _ fun _ ↦ measure_lt_top _ _
  have hdiag : diagCondCDF X Y P = fun y ↦ (g y).toReal := by
    ext y; rw [diagCondCDF_eq_real, measureReal_def]; rfl
  rw [hdiag, integral_toReal hg_meas.aemeasurable hg_lt]
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ≤ p.1}
  have hE : MeasurableSet E :=
    (measurable_fst hs).inter (measurableSet_le measurable_snd measurable_fst)
  have hind : ∀ y : ℝ, (condDistrib X Y P y) (Prod.mk y ⁻¹' E) = s.indicator g y := fun y ↦ by
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy, show Prod.mk y ⁻¹' E = Prod.mk y ⁻¹' {p : ℝ × ℝ | p.2 ≤ p.1} by
        ext z; simp [E, hy]]
    · rw [indicator_of_notMem hy, show Prod.mk y ⁻¹' E = ∅ by ext z; simp [E, hy], measure_empty]
  have hlint : ∫⁻ y in s, g y ∂(P.map Y) = P {ω | Y ω ∈ s ∧ X ω ≤ Y ω} := by
    rw [← lintegral_indicator hs]
    simp_rw [← hind]
    rw [← Measure.compProd_apply hE, compProd_map_condDistrib hY hX,
      Measure.map_apply_of_aemeasurable (hY.prodMk hX) hE]
    rfl
  rw [hlint, measureReal_def]

/-- Disintegration of the joint event `{ω | Y ω ≤ t ∧ X ω ≤ Y ω}` over the initial ray `Set.Iic t`
with respect to `P.map Y`. -/
theorem setIntegral_diagCondCDF_map_Iic {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (t : ℝ) :
    ∫ y in Iic t, diagCondCDF X Y P y ∂(P.map Y) = P.real {ω | Y ω ≤ t ∧ X ω ≤ Y ω} :=
  setIntegral_diagCondCDF_map hX hY measurableSet_Iic

/-- Disintegration identity expressing the stress–strength reliability `P(X ≤ Y)` as the integral
of the diagonal conditional CDF `diagCondCDF X Y P` against `P.map Y`. -/
theorem integral_diagCondCDF_map_eq_stressStrength {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫ y, diagCondCDF X Y P y ∂(P.map Y) = stressStrength X Y P := by
  rw [← setIntegral_univ, setIntegral_diagCondCDF_map hX hY MeasurableSet.univ]
  simp [stressStrength_def]

/-- Integrability of `(pdf Y P volume x).toReal * diagCondCDF X Y P x` with respect to Lebesgue
measure whenever `Y` has a Lebesgue density. -/
theorem integrable_pdf_mul_diagCondCDF {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    [HasPDF Y P volume] :
    Integrable (fun x ↦ (pdf Y P volume x).toReal * diagCondCDF X Y P x) volume := by
  have hmeas : Measurable (diagCondCDF X Y P) := measurable_diagCondCDF X Y P
  rw [show (fun x ↦ (pdf Y P volume x).toReal * diagCondCDF X Y P x) =
      fun x ↦ (pdf Y P volume x).toReal • diagCondCDF X Y P x from rfl,
    pdf.integrable_pdf_smul_iff (μ := volume) hmeas.aestronglyMeasurable]
  refine Integrable.of_bound
    (hmeas.comp_aemeasurable (HasPDF.aemeasurable Y P volume)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (diagCondCDF_nonneg X Y P (Y ω))]
  exact diagCondCDF_le_one X Y P (Y ω)

private lemma setIntegral_pdf_mul_diagCondCDF_Iic {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) [HasPDF Y P volume] (t : ℝ) :
    ∫ x in Iic t, (pdf Y P volume x).toReal * diagCondCDF X Y P x =
      P.real {ω | Y ω ≤ t ∧ X ω ≤ Y ω} := by
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have hmeas : Measurable ((Iic t).indicator (diagCondCDF X Y P)) :=
    (measurable_diagCondCDF X Y P).indicator measurableSet_Iic
  calc
    ∫ x in Iic t, (pdf Y P volume x).toReal * diagCondCDF X Y P x
      = ∫ x, (pdf Y P volume x).toReal • (Iic t).indicator (diagCondCDF X Y P) x := by
        rw [← integral_indicator measurableSet_Iic]
        congr 1 with x; by_cases hx : x ∈ Iic t <;> simp [hx]
    _ = ∫ ω, (Iic t).indicator (diagCondCDF X Y P) (Y ω) ∂P :=
        pdf.integral_pdf_smul hmeas.aestronglyMeasurable
    _ = ∫ y in Iic t, diagCondCDF X Y P y ∂(P.map Y) := by
        rw [← integral_map hY hmeas.aestronglyMeasurable, integral_indicator measurableSet_Iic]
    _ = P.real {ω | Y ω ≤ t ∧ X ω ≤ Y ω} := setIntegral_diagCondCDF_map_Iic hX hY t

/-- When `Y` possesses a Lebesgue density, the stress–strength reliability `P(X ≤ Y)` equals
`∫ x, (pdf Y P volume x).toReal * diagCondCDF X Y P x`. -/
theorem integral_pdf_mul_diagCondCDF_eq_stressStrength {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [HasPDF Y P volume] (hX : AEMeasurable X P) :
    ∫ x, (pdf Y P volume x).toReal * diagCondCDF X Y P x = stressStrength X Y P := by
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have hmeas : Measurable (diagCondCDF X Y P) := measurable_diagCondCDF X Y P
  calc
    ∫ x, (pdf Y P volume x).toReal * diagCondCDF X Y P x
      = ∫ ω, diagCondCDF X Y P (Y ω) ∂P := pdf.integral_pdf_smul hmeas.aestronglyMeasurable
    _ = ∫ y, diagCondCDF X Y P y ∂(P.map Y) := (integral_map hY hmeas.aestronglyMeasurable).symm
    _ = stressStrength X Y P := integral_diagCondCDF_map_eq_stressStrength hX hY

/-- Conditional selection density
`(pdf Y P volume x).toReal * diagCondCDF X Y P x / stressStrength X Y P` representing the density
of `Y` conditioned on the event `{X ≤ Y}` when `0 < stressStrength X Y P`. -/
noncomputable def condLePDFReal (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) : ℝ :=
  (pdf Y P volume x).toReal * diagCondCDF X Y P x / stressStrength X Y P

/-- Definitional unfolding of `condLePDFReal`. -/
theorem condLePDFReal_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    condLePDFReal X Y P =
      fun x ↦ (pdf Y P volume x).toReal * diagCondCDF X Y P x / stressStrength X Y P := by rfl

@[simp, grind =]
theorem condLePDFReal_apply (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    condLePDFReal X Y P x =
      (pdf Y P volume x).toReal * diagCondCDF X Y P x / stressStrength X Y P := by rfl

/-- Measure on `ℝ` with Lebesgue density `condLePDFReal X Y P`. -/
noncomputable def condLeMeasure (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (condLePDFReal X Y P x))

/-- Definitional unfolding of `condLeMeasure`. -/
theorem condLeMeasure_def (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    condLeMeasure X Y P = volume.withDensity (fun x ↦ ENNReal.ofReal (condLePDFReal X Y P x)) := by
  rfl

/-- `condLePDFReal` is nonnegative everywhere on `ℝ`. -/
theorem condLePDFReal_nonneg (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    0 ≤ condLePDFReal X Y P x :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (diagCondCDF_nonneg X Y P x))
    (stressStrength_nonneg X Y P)

/-- Borel measurability of `condLePDFReal X Y P`. -/
@[fun_prop]
theorem measurable_condLePDFReal (X Y : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (condLePDFReal X Y P) := by
  rw [condLePDFReal_def]
  exact (((measurable_pdf Y P volume).ennreal_toReal).mul
    (measurable_diagCondCDF X Y P)).div_const _

/-- When `X` is a.e. measurable, `Y` has a Lebesgue density, and `0 < stressStrength X Y P`, the
conditional selection density `condLePDFReal X Y P` integrates to `1` over `ℝ`. -/
theorem integral_condLePDFReal_eq_one {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF Y P volume] (hX : AEMeasurable X P) (hR : 0 < stressStrength X Y P) :
    ∫ x, condLePDFReal X Y P x = 1 := by
  rw [condLePDFReal_def, integral_div, integral_pdf_mul_diagCondCDF_eq_stressStrength hX,
    div_self hR.ne']

/-- Under `0 < stressStrength X Y P`, `condLeMeasure X Y P` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_condLeMeasure {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF Y P volume] (hX : AEMeasurable X P) (hR : 0 < stressStrength X Y P) :
    IsProbabilityMeasure (condLeMeasure X Y P) := by
  rw [condLeMeasure_def]
  exact isProbabilityMeasure_withDensity_ofReal
    ((integrable_pdf_mul_diagCondCDF (X := X) (Y := Y) (P := P)).div_const _)
    (ae_of_all _ (condLePDFReal_nonneg X Y P))
    (integral_condLePDFReal_eq_one hX hR)

/-- `condLeMeasure` depends only on the joint distribution of `(X, Y)` when `Y₁` has a Lebesgue
density. -/
theorem IdentDistrib.condLeMeasure_eq {X₁ Y₁ : Ω → ℝ} {X₂ Y₂ : Ω' → ℝ}
    {P₁ : Measure Ω} {P₂ : Measure Ω'} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    [HasPDF Y₁ P₁ volume]
    (h : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P₁ P₂) :
    condLeMeasure X₁ Y₁ P₁ = condLeMeasure X₂ Y₂ P₂ := by
  have hY : P₁.map Y₁ = P₂.map Y₂ := (h.comp measurable_snd).map_eq
  have hpdf : pdf Y₁ P₁ volume = pdf Y₂ P₂ volume := by rw [pdf_def, pdf_def, hY]
  rw [condLeMeasure_def, condLeMeasure_def]
  refine withDensity_congr_ae
    ((pdf_mul_diagCondCDF_ae_eq_of_condDistrib_ae_eq (IdentDistrib.condDistrib_ae_eq h)).mono
      fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [condLePDFReal_apply, condLePDFReal_apply, diagCondCDF_apply X₂ Y₂ P₂ x, hx, hpdf,
    IdentDistrib.stressStrength_eq h]

/-! ### Arellano-Valle–Genton bivariate maximum/minimum densities and pairwise expectation -/

private lemma map_eq_withDensity_of_cdf_eq {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hg_int : Integrable g volume) (hg_nn : 0 ≤ᵐ[volume] g)
    (hcdf : ∀ t, cdf (P.map Z) t = ∫ x in Iic t, g x) :
    P.map Z = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [← ofReal_cdf (P.map Z) t, hcdf t, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_restrict_of_ae hg_nn)]

private lemma pdf_toReal_ae_eq_of_map_eq_withDensity {Z : Ω → ℝ} {P : Measure Ω}
    [HasPDF Z P volume] {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hmap : P.map Z = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :
    (fun x ↦ (pdf Z P volume x).toReal) =ᵐ[volume] g := by
  have hae := (pdf.eq_of_map_eq_withDensity' _ hg_meas.ennreal_ofReal.aemeasurable).mp hmap
  filter_upwards [hae] with x hx using by rw [hx, ENNReal.toReal_ofReal (hg_nn x)]

/-- Cumulative distribution function of `max X Y` expressed as the integral over `(-∞, t]` of
`f_X(x) F_{Y | X = x}(x) + f_Y(x) F_{X | Y = x}(x)` when `X` and `Y` have marginal Lebesgue
densities and `P {ω | X ω = Y ω} = 0`. -/
theorem cdf_max_eq_setIntegral_Iic {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) (t : ℝ) :
    cdf (P.map (fun ω ↦ max (X ω) (Y ω))) t =
      ∫ x in Iic t, ((pdf X P volume x).toReal * diagCondCDF Y X P x +
        (pdf Y P volume x).toReal * diagCondCDF X Y P x) := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  let X' := hX.mk X
  let Y' := hY.mk Y
  rw [Measure.cdf_map P _ (hX.max hY) t]
  have hA := ae_eq_setOf_pair hX.ae_eq_mk hY.ae_eq_mk fun a b ↦ a ≤ t ∧ b ≤ a
  have hB := ae_eq_setOf_pair hY.ae_eq_mk hX.ae_eq_mk fun b a ↦ b ≤ t ∧ a ≤ b
  have hM : ((fun ω ↦ max (X ω) (Y ω)) ⁻¹' Iic t) =ᵐ[P]
      ({ω | X' ω ≤ t ∧ Y' ω ≤ X' ω} ∪ {ω | Y' ω ≤ t ∧ X' ω ≤ Y' ω}) := by
    filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk] with ω h1 h2
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, h1, h2, max_le_iff]
    refine ⟨fun ⟨hx, hy⟩ ↦ (le_total (Y' ω) (X' ω)).imp (⟨hx, ·⟩) (⟨hy, ·⟩), ?_⟩
    rintro (⟨hx, hle⟩ | ⟨hy, hle⟩)
    · exact ⟨hx, hle.trans hx⟩
    · exact ⟨hle.trans hy, hy⟩
  have hdisj : AEDisjoint P {ω | X' ω ≤ t ∧ Y' ω ≤ X' ω} {ω | Y' ω ≤ t ∧ X' ω ≤ Y' ω} := by
    refine measure_mono_null (t := {ω | X' ω = Y' ω}) (fun _ ⟨h1, h2⟩ ↦ le_antisymm h2.2 h1.2) ?_
    rwa [← measure_congr (ae_eq_setOf_pair hX.ae_eq_mk hY.ae_eq_mk Eq)]
  have hB_meas : MeasurableSet {ω | Y' ω ≤ t ∧ X' ω ≤ Y' ω} :=
    (measurableSet_le hY.measurable_mk measurable_const).inter
      (measurableSet_le hX.measurable_mk hY.measurable_mk)
  rw [measureReal_congr hM, measureReal_union₀ hB_meas.nullMeasurableSet hdisj,
    ← measureReal_congr hA, ← measureReal_congr hB,
    ← setIntegral_pdf_mul_diagCondCDF_Iic hY t, ← setIntegral_pdf_mul_diagCondCDF_Iic hX t,
    ← integral_add integrable_pdf_mul_diagCondCDF.integrableOn
      integrable_pdf_mul_diagCondCDF.integrableOn]

/-- Arellano-Valle–Genton law representation of `max X Y` as a `withDensity` measure when `X` and
`Y` have marginal Lebesgue densities and `P {ω | X ω = Y ω} = 0`. -/
theorem map_max_eq_withDensity {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    P.map (fun ω ↦ max (X ω) (Y ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((pdf X P volume x).toReal * diagCondCDF Y X P x +
          (pdf Y P volume x).toReal * diagCondCDF X Y P x)) :=
  map_eq_withDensity_of_cdf_eq
    (integrable_pdf_mul_diagCondCDF.add integrable_pdf_mul_diagCondCDF)
    (ae_of_all _ fun x ↦
      add_nonneg (mul_nonneg ENNReal.toReal_nonneg (diagCondCDF_nonneg Y X P x))
        (mul_nonneg ENNReal.toReal_nonneg (diagCondCDF_nonneg X Y P x)))
    (cdf_max_eq_setIntegral_Iic htie)

/-- If `X` and `Y` possess marginal Lebesgue densities and `P {ω | X ω = Y ω} = 0`, then their
pointwise maximum `max X Y` possesses a Lebesgue density. -/
theorem hasPDF_max_of_ae_ne {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    HasPDF (fun ω ↦ max (X ω) (Y ω)) P volume :=
  hasPDF_of_map_eq_withDensity
    ((HasPDF.aemeasurable X P volume).max (HasPDF.aemeasurable Y P volume)) _
    ((((measurable_pdf X P volume).ennreal_toReal.mul (measurable_diagCondCDF Y X P)).add
      ((measurable_pdf Y P volume).ennreal_toReal.mul
        (measurable_diagCondCDF X Y P))).ennreal_ofReal).aemeasurable
    (map_max_eq_withDensity htie)

/-- Arellano-Valle–Genton density formula for `max X Y`: almost everywhere with respect to Lebesgue
measure, `(pdf (max X Y) P volume x).toReal` equals
`(pdf X P volume x).toReal * diagCondCDF Y X P x + (pdf Y P volume x).toReal * diagCondCDF X Y P x`.
-/
theorem pdf_max_toReal_ae_eq {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    (fun x ↦ (pdf (fun ω ↦ max (X ω) (Y ω)) P volume x).toReal) =ᵐ[volume]
      fun x ↦ (pdf X P volume x).toReal * diagCondCDF Y X P x +
        (pdf Y P volume x).toReal * diagCondCDF X Y P x := by
  have : HasPDF (fun ω ↦ max (X ω) (Y ω)) P volume := hasPDF_max_of_ae_ne htie
  exact pdf_toReal_ae_eq_of_map_eq_withDensity
    (((measurable_pdf X P volume).ennreal_toReal.mul (measurable_diagCondCDF Y X P)).add
      ((measurable_pdf Y P volume).ennreal_toReal.mul (measurable_diagCondCDF X Y P)))
    (fun x ↦ add_nonneg (mul_nonneg ENNReal.toReal_nonneg (diagCondCDF_nonneg Y X P x))
      (mul_nonneg ENNReal.toReal_nonneg (diagCondCDF_nonneg X Y P x)))
    (map_max_eq_withDensity htie)

private lemma integrable_pdf_toReal {Z : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    [HasPDF Z P volume] :
    Integrable (fun x ↦ (pdf Z P volume x).toReal) volume := by
  simpa using (pdf.integrable_pdf_smul_iff (X := Z) (μ := volume)
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const.aestronglyMeasurable).mpr
    (integrable_const (1 : ℝ))

private lemma setIntegral_pdf_toReal_Iic {Z : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF Z P volume] (t : ℝ) :
    ∫ x in Iic t, (pdf Z P volume x).toReal = P.real {ω | Z ω ≤ t} := by
  have hZ : AEMeasurable Z P := HasPDF.aemeasurable Z P volume
  have hmap : P.map Z = volume.withDensity (fun x ↦ ENNReal.ofReal (pdf Z P volume x).toReal) := by
    rw [map_eq_withDensity_pdf Z P volume]
    exact withDensity_congr_ae pdf.ofReal_toReal_ae_eq.symm
  have hreal := TauCeti.Probability.measureReal_withDensity_ofReal
    (μ := volume) (ρ := fun x ↦ (pdf Z P volume x).toReal) (s := Iic t)
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) measurableSet_Iic
    (measurable_pdf Z P volume).ennreal_toReal.aemeasurable.restrict
  rw [← hmap, map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic] at hreal
  exact hreal.symm

/-- Arellano-Valle–Genton law representation of `min X Y` as a `withDensity` measure when `X` and
`Y` have marginal Lebesgue densities and `P {ω | X ω = Y ω} = 0`. -/
theorem map_min_eq_withDensity {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    P.map (fun ω ↦ min (X ω) (Y ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((pdf X P volume x).toReal * (1 - diagCondCDF Y X P x) +
          (pdf Y P volume x).toReal * (1 - diagCondCDF X Y P x))) := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have hg_int : Integrable (fun x ↦
      (pdf X P volume x).toReal * (1 - diagCondCDF Y X P x) +
        (pdf Y P volume x).toReal * (1 - diagCondCDF X Y P x)) volume :=
    (integrable_mul_of_ae_unit_interval (integrable_pdf_toReal (Z := X) (P := P))
      (measurable_const.sub (measurable_diagCondCDF Y X P)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ⟨sub_nonneg.mpr (diagCondCDF_le_one Y X P x),
        sub_le_self _ (diagCondCDF_nonneg Y X P x)⟩)).fun_add
    (integrable_mul_of_ae_unit_interval (integrable_pdf_toReal (Z := Y) (P := P))
      (measurable_const.sub (measurable_diagCondCDF X Y P)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ⟨sub_nonneg.mpr (diagCondCDF_le_one X Y P x),
        sub_le_self _ (diagCondCDF_nonneg X Y P x)⟩))
  refine map_eq_withDensity_of_cdf_eq hg_int (ae_of_all _ fun x ↦ add_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (diagCondCDF_le_one Y X P x)))
      (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (diagCondCDF_le_one X Y P x)))) fun t ↦ ?_
  let X' := hX.mk X; let Y' := hY.mk Y
  have hmin_set : (fun ω ↦ min (X ω) (Y ω)) ⁻¹' Iic t =ᵐ[P] ({ω | X' ω ≤ t} ∪ {ω | Y' ω ≤ t}) := by
    filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk] with ω h1 h2 using by simp [X', Y', h1, h2]
  have hmax_set : (fun ω ↦ max (X ω) (Y ω)) ⁻¹' Iic t =ᵐ[P] ({ω | X' ω ≤ t} ∩ {ω | Y' ω ≤ t}) := by
    filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk] with ω h1 h2 using by simp [X', Y', h1, h2]
  have hu := measureReal_union_add_inter (μ := P) (s := {ω | X' ω ≤ t})
    (measurableSet_le hY.measurable_mk measurable_const)
  rw [← measureReal_congr hmin_set, ← measureReal_congr hmax_set,
    ← measureReal_congr (ae_eq_setOf_pair hX.ae_eq_mk (ae_eq_refl X) fun a _ ↦ a ≤ t),
    ← measureReal_congr (ae_eq_setOf_pair hY.ae_eq_mk (ae_eq_refl Y) fun b _ ↦ b ≤ t)] at hu
  rw [Measure.cdf_map P _ (hX.min hY) t,
    show P.real ((fun ω ↦ min (X ω) (Y ω)) ⁻¹' Iic t) =
      P.real {ω | X ω ≤ t} + P.real {ω | Y ω ≤ t} -
        P.real ((fun ω ↦ max (X ω) (Y ω)) ⁻¹' Iic t) by linarith,
    ← setIntegral_pdf_toReal_Iic (Z := X) t, ← setIntegral_pdf_toReal_Iic (Z := Y) t,
    ← Measure.cdf_map P _ (hX.max hY) t, cdf_max_eq_setIntegral_Iic htie t,
    ← integral_add (integrable_pdf_toReal (Z := X)).integrableOn
      (integrable_pdf_toReal (Z := Y)).integrableOn,
    ← integral_sub
      ((integrable_pdf_toReal (Z := X)).integrableOn.fun_add
        (integrable_pdf_toReal (Z := Y)).integrableOn)
      (integrable_pdf_mul_diagCondCDF.integrableOn.fun_add
        integrable_pdf_mul_diagCondCDF.integrableOn)]
  exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring

/-- If `X` and `Y` possess marginal Lebesgue densities and `P {ω | X ω = Y ω} = 0`, then their
pointwise minimum `min X Y` possesses a Lebesgue density. -/
theorem hasPDF_min_of_ae_ne {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    HasPDF (fun ω ↦ min (X ω) (Y ω)) P volume :=
  hasPDF_of_map_eq_withDensity
    ((HasPDF.aemeasurable X P volume).min (HasPDF.aemeasurable Y P volume)) _
    ((((measurable_pdf X P volume).ennreal_toReal.mul
        (measurable_const.sub (measurable_diagCondCDF Y X P))).add
      ((measurable_pdf Y P volume).ennreal_toReal.mul
        (measurable_const.sub (measurable_diagCondCDF X Y P)))).ennreal_ofReal).aemeasurable
    (map_min_eq_withDensity htie)

/-- Arellano-Valle–Genton density formula for `min X Y`: almost everywhere with respect to Lebesgue
measure, `(pdf (min X Y) P volume x).toReal` equals
`(pdf X P volume x).toReal * (1 - diagCondCDF Y X P x) +
  (pdf Y P volume x).toReal * (1 - diagCondCDF X Y P x)`. -/
theorem pdf_min_toReal_ae_eq {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    (fun x ↦ (pdf (fun ω ↦ min (X ω) (Y ω)) P volume x).toReal) =ᵐ[volume]
      fun x ↦ (pdf X P volume x).toReal * (1 - diagCondCDF Y X P x) +
        (pdf Y P volume x).toReal * (1 - diagCondCDF X Y P x) := by
  have : HasPDF (fun ω ↦ min (X ω) (Y ω)) P volume := hasPDF_min_of_ae_ne htie
  exact pdf_toReal_ae_eq_of_map_eq_withDensity
    (((measurable_pdf X P volume).ennreal_toReal.mul
        (measurable_const.sub (measurable_diagCondCDF Y X P))).add
      ((measurable_pdf Y P volume).ennreal_toReal.mul
        (measurable_const.sub (measurable_diagCondCDF X Y P))))
    (fun x ↦ add_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (diagCondCDF_le_one Y X P x)))
      (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (diagCondCDF_le_one X Y P x))))
    (map_min_eq_withDensity htie)

/-- Sum relation `f_{min(X,Y)}(x) = f_X(x) + f_Y(x) - f_{max(X,Y)}(x)` almost everywhere on `ℝ`. -/
theorem pdf_min_toReal_ae_eq_sub_max {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [HasPDF X P volume] [HasPDF Y P volume] (htie : P {ω | X ω = Y ω} = 0) :
    (fun x ↦ (pdf (fun ω ↦ min (X ω) (Y ω)) P volume x).toReal) =ᵐ[volume]
      fun x ↦ (pdf X P volume x).toReal + (pdf Y P volume x).toReal -
        (pdf (fun ω ↦ max (X ω) (Y ω)) P volume x).toReal := by
  filter_upwards [pdf_min_toReal_ae_eq htie, pdf_max_toReal_ae_eq htie] with x hmin hmax
  rw [hmin, hmax]; ring

private lemma integrable_mul_pdf_toReal {Z : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    [HasPDF Z P volume] (hZ_int : Integrable Z P) :
    Integrable (fun x ↦ x * (pdf Z P volume x).toReal) volume := by
  have h := (pdf.integrable_pdf_smul_iff (X := Z) (μ := volume)
    (f := id) measurable_id.aestronglyMeasurable).mpr hZ_int
  simpa [mul_comm] using h

/-- If `X` is integrable under `P` and possesses a Lebesgue density, then
`x ↦ x * ((pdf X P volume x).toReal * diagCondCDF Y X P x)` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_mul_pdf_mul_diagCondCDF {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    [HasPDF X P volume] (hX_int : Integrable X P) :
    Integrable (fun x ↦ x * ((pdf X P volume x).toReal * diagCondCDF Y X P x)) volume := by
  have hdom : Integrable (fun x ↦ x * (pdf X P volume x).toReal) volume :=
    integrable_mul_pdf_toReal hX_int
  have hmeas : Measurable (fun x ↦ x * ((pdf X P volume x).toReal * diagCondCDF Y X P x)) :=
    measurable_id.mul (((measurable_pdf X P volume).ennreal_toReal).mul
      (measurable_diagCondCDF Y X P))
  refine hdom.mono hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [show x * ((pdf X P volume x).toReal * diagCondCDF Y X P x) =
      (x * (pdf X P volume x).toReal) * diagCondCDF Y X P x by ring,
    norm_mul, Real.norm_of_nonneg (diagCondCDF_nonneg Y X P x)]
  exact mul_le_of_le_one_right (norm_nonneg (x * (pdf X P volume x).toReal))
    (diagCondCDF_le_one Y X P x)

/-- First-moment integrability of `id` under `condLeMeasure X Y P` whenever `Y` is integrable under
`P` and possesses a Lebesgue density. -/
theorem integrable_id_condLeMeasure {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    [HasPDF Y P volume] (hY_int : Integrable Y P) :
    Integrable id (condLeMeasure X Y P) := by
  rw [condLeMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_condLePDFReal X Y P).aemeasurable
    (ae_of_all _ (condLePDFReal_nonneg X Y P))]
  refine ((integrable_mul_pdf_mul_diagCondCDF (X := Y) (Y := X) hY_int).div_const
    (stressStrength X Y P)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [condLePDFReal_apply, id_eq, smul_eq_mul]; ring

private lemma integrable_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

/-- Closed-form integral representation of the expected absolute difference `∫ ω, |X ω - Y ω| ∂P`
in terms of the marginal densities and diagonal conditional CDFs of `X` and `Y`. -/
theorem integral_abs_sub_eq_integral_diagCondCDF {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [HasPDF X P volume] [HasPDF Y P volume]
    (htie : P {ω | X ω = Y ω} = 0) (hX_int : Integrable X P) (hY_int : Integrable Y P) :
    ∫ ω, |X ω - Y ω| ∂P =
      ∫ x, x * (2 * (pdf X P volume x).toReal * diagCondCDF Y X P x +
        2 * (pdf Y P volume x).toReal * diagCondCDF X Y P x -
        (pdf X P volume x).toReal - (pdf Y P volume x).toReal) := by
  have : HasPDF (fun ω ↦ max (X ω) (Y ω)) P volume := hasPDF_max_of_ae_ne htie
  have : HasPDF (fun ω ↦ min (X ω) (Y ω)) P volume := hasPDF_min_of_ae_ne htie
  have habs : (fun ω ↦ |X ω - Y ω|) = fun ω ↦ max (X ω) (Y ω) - min (X ω) (Y ω) := by
    ext ω; rw [abs_sub_comm]; exact (max_sub_min_eq_abs (X ω) (Y ω)).symm
  have hmax_eq : ∫ ω, max (X ω) (Y ω) ∂P =
      ∫ x, (x * ((pdf X P volume x).toReal * diagCondCDF Y X P x) +
        x * ((pdf Y P volume x).toReal * diagCondCDF X Y P x)) := by
    rw [← pdf.integral_mul_eq_integral (X := fun ω ↦ max (X ω) (Y ω))]
    exact integral_congr_ae
      ((pdf_max_toReal_ae_eq htie).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; ring)
  have hmin_eq : ∫ ω, min (X ω) (Y ω) ∂P =
      ∫ x, ((x * (pdf X P volume x).toReal + x * (pdf Y P volume x).toReal) -
        (x * ((pdf X P volume x).toReal * diagCondCDF Y X P x) +
          x * ((pdf Y P volume x).toReal * diagCondCDF X Y P x))) := by
    rw [← pdf.integral_mul_eq_integral (X := fun ω ↦ min (X ω) (Y ω))]
    exact integral_congr_ae
      ((pdf_min_toReal_ae_eq htie).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; ring)
  have hi_sum := (integrable_mul_pdf_mul_diagCondCDF (Y := Y) hX_int).fun_add
    (integrable_mul_pdf_mul_diagCondCDF (Y := X) hY_int)
  have hi_rem := integrable_fun_sub
    ((integrable_mul_pdf_toReal hX_int).fun_add (integrable_mul_pdf_toReal hY_int)) hi_sum
  rw [habs, integral_sub
      (show Integrable (fun ω ↦ max (X ω) (Y ω)) P from hX_int.sup hY_int)
      (show Integrable (fun ω ↦ min (X ω) (Y ω)) P from hX_int.inf hY_int),
    hmax_eq, hmin_eq, ← integral_sub hi_sum hi_rem]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma mul_stressStrength_integral_condLeMeasure {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hR : 0 < stressStrength X Y P) :
    2 * stressStrength X Y P * (∫ x, x ∂condLeMeasure X Y P) =
      2 * ∫ x, x * ((pdf Y P volume x).toReal * diagCondCDF X Y P x) := by
  rw [condLeMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_condLePDFReal X Y P).aemeasurable (ae_of_all _ (condLePDFReal_nonneg X Y P))]
  have hrew : (fun x ↦ condLePDFReal X Y P x • x) =
      fun x ↦ (x * ((pdf Y P volume x).toReal * diagCondCDF X Y P x)) /
        stressStrength X Y P := by ext x; simp only [condLePDFReal_apply, smul_eq_mul]; ring
  rw [hrew, integral_div]; field_simp [hR.ne']

/-- Closed-form expectation identity expressing `∫ ω, |X ω - Y ω| ∂P` in terms of the
stress–strength reliabilities and first moments of the conditional selection laws
`condLeMeasure Y X P` and `condLeMeasure X Y P`. -/
theorem integral_abs_sub_eq_condLeMeasure {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [HasPDF X P volume] [HasPDF Y P volume]
    (htie : P {ω | X ω = Y ω} = 0) (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hR_XY : 0 < stressStrength X Y P) (hR_YX : 0 < stressStrength Y X P) :
    ∫ ω, |X ω - Y ω| ∂P =
      2 * stressStrength Y X P * (∫ x, x ∂condLeMeasure Y X P) +
        2 * stressStrength X Y P * (∫ x, x ∂condLeMeasure X Y P) -
        (∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P) := by
  have hi₂ := ((integrable_mul_pdf_mul_diagCondCDF (Y := Y) hX_int).const_mul 2).fun_add
    ((integrable_mul_pdf_mul_diagCondCDF (Y := X) hY_int).const_mul 2)
  have hiX := integrable_mul_pdf_toReal hX_int
  rw [integral_abs_sub_eq_integral_diagCondCDF htie hX_int hY_int,
    mul_stressStrength_integral_condLeMeasure hR_YX,
    mul_stressStrength_integral_condLeMeasure hR_XY,
    ← pdf.integral_mul_eq_integral (X := X), ← pdf.integral_mul_eq_integral (X := Y),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_mul_pdf_mul_diagCondCDF (Y := Y) hX_int).const_mul 2)
      ((integrable_mul_pdf_mul_diagCondCDF (Y := X) hY_int).const_mul 2),
    ← integral_sub hi₂ hiX,
    ← integral_sub (integrable_fun_sub hi₂ hiX) (integrable_mul_pdf_toReal hY_int)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-! ### Coordinate densities and tie-freeness for Euclidean random vectors -/

/-- Every coordinate `ω ↦ Z ω i` of a random vector `Z : Ω → EuclideanSpace ℝ (Fin n)` with a
joint Lebesgue density possesses a univariate Lebesgue density. -/
theorem hasPDF_coord_of_hasPDF_euclideanSpace {n : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} [SFinite P] [HasPDF Z P volume] (i : Fin n) :
    HasPDF (fun ω ↦ Z ω i) P volume := by
  have hqmp : QuasiMeasurePreserving (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) volume volume :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure ℝ)) i).comp
      (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving
  exact pdf.quasiMeasurePreserving_hasPDF' Z hqmp

/-- Distinct coordinates of a random vector `Z : Ω → EuclideanSpace ℝ (Fin n)` with a joint
Lebesgue density are almost surely distinct under `P`. -/
theorem ae_ne_coord_of_hasPDF_euclideanSpace {n : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} [HasPDF Z P volume] {i j : Fin n} (hij : i ≠ j) :
    P {ω | Z ω i = Z ω j} = 0 := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i).toLinearMap - (EuclideanSpace.proj j).toLinearMap
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker L
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem; simp [L, hij.symm] at hmem
  have hmap_zero : (P.map Z) (K : Set _) = 0 :=
    HasPDF.absolutelyContinuous (Measure.addHaar_submodule volume K hK_ne_top)
  rw [Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable Z P volume)
    (Submodule.isClosed_of_finiteDimensional K).measurableSet,
    show Z ⁻¹' (K : Set (EuclideanSpace ℝ (Fin n))) = {ω | Z ω i = Z ω j} by
      ext ω; simp [K, L, LinearMap.mem_ker, sub_eq_zero]] at hmap_zero
  exact hmap_zero

end CondDensity

end PaperLib.ProbabilityTheory
