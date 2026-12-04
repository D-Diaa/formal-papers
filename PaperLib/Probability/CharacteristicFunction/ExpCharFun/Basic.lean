module

public import PaperLib.Statistics.Asymptotic.EmpiricalCharFun
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.ComplexMGF

import PaperLib.Analysis.Bochner.WienerAtom
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Real/Imaginary Characteristic Function Calculus, Exponential/Gamma Laws, and Simultaneous ECF SLLN

This module develops elementary real/imaginary characteristic function calculus, explicit rational
characteristic function formulas and identities for scale-parametrized exponential and shape-2 gamma
distributions, trigonometric decompositions of the empirical characteristic function, and the
simultaneous almost sure strong law of large numbers for empirical characteristic functions without
any finite-moment hypothesis.

## Main declarations

* `PaperLib.MeasureTheory.charFun_re_eq_integral_cos`,
  `PaperLib.MeasureTheory.charFun_im_eq_integral_sin`: real and imaginary parts of a real measure's
  characteristic function as cosine and sine integrals.
* `PaperLib.MeasureTheory.charFun_im_eq_zero_of_map_neg_eq`,
  `PaperLib.MeasureTheory.charFun_im_eq_zero_iff_map_neg_eq`,
  `PaperLib.MeasureTheory.charFun_eq_ofReal_re_of_map_neg_eq`: symmetry characterization and real
  characteristic functions for symmetric measures.
* `PaperLib.MeasureTheory.charFun_sub_eq_mul_conj_of_indepFun`,
  `PaperLib.MeasureTheory.charFun_sub_re_of_indepFun`,
  `PaperLib.MeasureTheory.charFun_sub_im_of_indepFun`,
  `PaperLib.MeasureTheory.charFun_sub_eq_ofReal_re_mul_conj_of_indepFun`,
  `PaperLib.MeasureTheory.charFun_sub_re_of_map_neg_eq`,
  `PaperLib.MeasureTheory.charFun_sub_im_of_map_neg_eq`,
  `PaperLib.MeasureTheory.charFun_add_eq_mul_of_indepFun`,
  `PaperLib.MeasureTheory.charFun_add_eq_mul_of_indepFun_re`,
  `PaperLib.MeasureTheory.charFun_add_eq_mul_of_indepFun_im`: characteristic function decompositions
  for independent differences and sums, with symmetric-component specializations.
* `PaperLib.ProbabilityTheory.exponentialPDFReal_inv`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_inv`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_inv_re`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_inv_im`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_inv_im_sub_mul_re`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_one`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_one_re`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_one_im`,
  `PaperLib.ProbabilityTheory.charFun_expMeasure_one_im_sub_mul_re`: scale-parametrized exponential
  density, characteristic function parts, algebraic identity, and unit-scale specializations.
* `PaperLib.ProbabilityTheory.integrable_cexp_gammaMeasure_inv`,
  `PaperLib.ProbabilityTheory.complexMGF_id_gammaMeasure_inv`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_inv`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_inv`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_inv_re`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_inv_im`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_inv_rel`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_one`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_one_re`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_one_im`,
  `PaperLib.ProbabilityTheory.charFun_gammaMeasure_two_one_rel`,
  `PaperLib.ProbabilityTheory.charFun_sub_expMeasure_inv_eq_zero`,
  `PaperLib.ProbabilityTheory.charFun_div_sub_expMeasure_inv_eq_zero`,
  `PaperLib.ProbabilityTheory.charFun_sub_gammaMeasure_two_inv_eq_zero`,
  `PaperLib.ProbabilityTheory.charFun_div_sub_gammaMeasure_two_inv_eq_zero`: scale-parametrized
  gamma complex MGF and characteristic function, shape-2 real/imaginary formulas, algebraic
  identity, unit-scale specializations, and symmetric-difference identities for exponential and
  shape-2 gamma laws.
* `PaperLib.ProbabilityTheory.empiricalCharFun_re_eq_cos`,
  `PaperLib.ProbabilityTheory.empiricalCharFun_im_eq_sin`,
  `PaperLib.ProbabilityTheory.continuous_charFun_real`,
  `PaperLib.ProbabilityTheory.uniformContinuous_charFun_real`,
  `PaperLib.ProbabilityTheory.uniformContinuous_charFun_real_re`,
  `PaperLib.ProbabilityTheory.uniformContinuous_charFun_real_im`,
  `PaperLib.ProbabilityTheory.ae_tendsto_uniform_empiricalCharFun_Icc`,
  `PaperLib.ProbabilityTheory.ae_tendsto_sSup_empiricalCharFun_Icc`,
  `PaperLib.ProbabilityTheory.ae_tendsto_empiricalCharFun`,
  `PaperLib.ProbabilityTheory.ae_tendsto_empiricalCharFun_re`,
  `PaperLib.ProbabilityTheory.ae_tendsto_empiricalCharFun_im`: empirical CF trigonometric
  decompositions, uniform continuity of real characteristic functions and their cosine/sine parts,
  compact-interval uniform a.s. SLLN, and simultaneous a.s. SLLN for all `t : ℝ` without
  finite-mean hypotheses.

## References

* Andrey Feuerverger and Roman A. Mureika, *The Empirical Characteristic Function and Its
  Applications*, The Annals of Statistics 5 (1977), 88–97. DOI: `10.1214/aos/1176343742`.
* Norbert Henze and Simos G. Meintanis, *Recent and classical tests for exponentiality: a partial
  review with comparisons*, Metrika 61 (2005), 29–45. DOI: `10.1007/s001840400322`.
* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999.
  DOI: `10.1002/9780470316962`.
* Aad W. van der Vaart and Jon A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  Series in Statistics, Springer, New York, 1996. DOI: `10.1007/978-1-4757-2545-2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### 1. Real and imaginary CF parts, symmetry, and independent differences -/

namespace PaperLib.MeasureTheory

private lemma integrable_cexp_real_mul_I {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- The real part of the characteristic function of a finite real measure equals the cosine
integral `∫ x, Real.cos (t * x) ∂μ`. -/
theorem charFun_re_eq_integral_cos {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hfun : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((t * x : ℝ) * Complex.I) := by
    ext x; push_cast; rfl
  rw [hfun]
  have hir : (∫ x, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ).re =
      ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I)).re ∂μ :=
    (integral_re (integrable_cexp_real_mul_I (μ := μ) t)).symm
  refine hir.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  exact Complex.exp_ofReal_mul_I_re (t * x)

/-- The imaginary part of the characteristic function of a finite real measure equals the sine
integral `∫ x, Real.sin (t * x) ∂μ`. -/
theorem charFun_im_eq_integral_sin {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).im = ∫ x, Real.sin (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hfun : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((t * x : ℝ) * Complex.I) := by
    ext x; push_cast; rfl
  rw [hfun]
  have hii : (∫ x, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ).im =
      ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I)).im ∂μ :=
    (integral_im (integrable_cexp_real_mul_I (μ := μ) t)).symm
  refine hii.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  exact Complex.exp_ofReal_mul_I_im (t * x)

/-- A symmetric real measure (`μ.map Neg.neg = μ`) has vanishing imaginary CF part. -/
theorem charFun_im_eq_zero_of_map_neg_eq {μ : Measure ℝ} (hμ : μ.map Neg.neg = μ) (t : ℝ) :
    (charFun μ t).im = 0 := by
  have h := congrArg Complex.im (by simpa only [hμ] using (charFun_map_neg μ t).symm)
  simp only [Complex.conj_im] at h
  linarith

/-- A finite Borel measure on `ℝ` is symmetric around zero (`μ.map Neg.neg = μ`) if and only if
the imaginary part of its characteristic function vanishes everywhere. -/
theorem charFun_im_eq_zero_iff_map_neg_eq {μ : Measure ℝ} [IsFiniteMeasure μ] :
    (∀ t : ℝ, (charFun μ t).im = 0) ↔ μ.map Neg.neg = μ := by
  refine ⟨fun h ↦ Measure.ext_of_charFun (funext fun t ↦ ?_),
    fun h t ↦ charFun_im_eq_zero_of_map_neg_eq h t⟩
  rw [charFun_map_neg]
  exact Complex.ext rfl (by simp [h t])

/-- A symmetric real measure (`μ.map Neg.neg = μ`) has real-valued characteristic function
equal to the coercion of its real part. -/
theorem charFun_eq_ofReal_re_of_map_neg_eq {μ : Measure ℝ} (hμ : μ.map Neg.neg = μ) (t : ℝ) :
    charFun μ t = ((charFun μ t).re : ℂ) :=
  Complex.ext rfl (by simp [charFun_im_eq_zero_of_map_neg_eq hμ t])

/-- Characteristic function of the difference of two independent random vectors in a
second-countable inner product space. -/
theorem charFun_sub_eq_mul_conj_of_indepFun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X Y : Ω → E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (t : E) :
    charFun (P.map fun ω ↦ X ω - Y ω) t = charFun (P.map X) t * star (charFun (P.map Y) t) := by
  have hXnegY : X ⟂ᵢ[P] (-Y) := hXY.comp measurable_id measurable_neg
  have hadd := congrFun (hXnegY.charFun_map_fun_add_eq_mul hX hY.neg) t
  have hsub : (fun ω ↦ X ω - Y ω) = (fun ω ↦ X ω + (-Y) ω) := by
    ext ω; exact sub_eq_add_neg _ _
  rw [hsub, hadd, Pi.mul_apply,
    show (-Y : Ω → E) = Neg.neg ∘ Y from rfl,
    ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hY,
    charFun_map_neg, Complex.star_def]

/-- Real part of the characteristic function of a difference of independent random vectors. -/
theorem charFun_sub_re_of_indepFun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X Y : Ω → E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (t : E) :
    (charFun (P.map fun ω ↦ X ω - Y ω) t).re =
      (charFun (P.map X) t).re * (charFun (P.map Y) t).re +
        (charFun (P.map X) t).im * (charFun (P.map Y) t).im := by
  rw [charFun_sub_eq_mul_conj_of_indepFun hX hY hXY t]
  simp [sub_eq_add_neg]

/-- Imaginary part of the characteristic function of a difference of independent random vectors. -/
theorem charFun_sub_im_of_indepFun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X Y : Ω → E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (t : E) :
    (charFun (P.map fun ω ↦ X ω - Y ω) t).im =
      (charFun (P.map X) t).im * (charFun (P.map Y) t).re -
        (charFun (P.map X) t).re * (charFun (P.map Y) t).im := by
  rw [charFun_sub_eq_mul_conj_of_indepFun hX hY hXY t]
  simp
  ring

private lemma map_neg_map_eq_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hXsym : P.map (fun ω ↦ -X ω) = P.map X) :
    (P.map X).map Neg.neg = P.map X := by
  rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX]
  exact hXsym

/-- Characteristic function of `X - Y` for independent real random variables when `X` is
symmetric (`P.map (-X) = P.map X`). -/
theorem charFun_sub_eq_ofReal_re_mul_conj_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (hXsym : P.map (fun ω ↦ -X ω) = P.map X)
    (t : ℝ) :
    charFun (P.map fun ω ↦ X ω - Y ω) t =
      ((charFun (P.map X) t).re : ℂ) * star (charFun (P.map Y) t) := by
  rw [charFun_sub_eq_mul_conj_of_indepFun hX hY hXY t,
    ← charFun_eq_ofReal_re_of_map_neg_eq (map_neg_map_eq_of_map_neg_eq hX hXsym) t]

/-- Real part of `charFun (P.map (X - Y))` for independent `X, Y : Ω → ℝ` with symmetric `X`. -/
theorem charFun_sub_re_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hXsym : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    (charFun (P.map fun ω ↦ X ω - Y ω) t).re =
      (charFun (P.map X) t).re * (charFun (P.map Y) t).re := by
  rw [charFun_sub_re_of_indepFun hX hY hXY t,
    charFun_im_eq_zero_of_map_neg_eq (map_neg_map_eq_of_map_neg_eq hX hXsym) t]
  ring

/-- Imaginary part of `charFun (P.map (X - Y))` for independent `X, Y : Ω → ℝ` with symmetric
`X`. -/
theorem charFun_sub_im_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hXsym : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    (charFun (P.map fun ω ↦ X ω - Y ω) t).im =
      -(charFun (P.map X) t).re * (charFun (P.map Y) t).im := by
  rw [charFun_sub_im_of_indepFun hX hY hXY t,
    charFun_im_eq_zero_of_map_neg_eq (map_neg_map_eq_of_map_neg_eq hX hXsym) t]
  ring

/-- Characteristic function of `X + Y` for independent real random variables when `X` is
symmetric (`P.map (-X) = P.map X`). -/
theorem charFun_add_eq_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hXsym : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    charFun (P.map fun ω ↦ X ω + Y ω) t =
      ((charFun (P.map X) t).re : ℂ) * charFun (P.map Y) t := by
  have hadd := congrFun (hXY.charFun_map_fun_add_eq_mul hX hY) t
  rw [Pi.mul_apply,
    charFun_eq_ofReal_re_of_map_neg_eq (map_neg_map_eq_of_map_neg_eq hX hXsym) t] at hadd
  exact hadd

/-- Real part of `charFun (P.map (X + Y))` for independent `X, Y : Ω → ℝ` with symmetric `X`. -/
theorem charFun_add_eq_mul_of_indepFun_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hXsym : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    (charFun (P.map fun ω ↦ X ω + Y ω) t).re =
      (charFun (P.map X) t).re * (charFun (P.map Y) t).re := by
  rw [charFun_add_eq_mul_of_indepFun hX hY hXY hXsym t]
  simp

/-- Imaginary part of `charFun (P.map (X + Y))` for independent `X, Y : Ω → ℝ` with symmetric
`X`. -/
theorem charFun_add_eq_mul_of_indepFun_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hXsym : P.map (fun ω ↦ -X ω) = P.map X) (t : ℝ) :
    (charFun (P.map fun ω ↦ X ω + Y ω) t).im =
      (charFun (P.map X) t).re * (charFun (P.map Y) t).im := by
  rw [charFun_add_eq_mul_of_indepFun hX hY hXY hXsym t]
  simp

end PaperLib.MeasureTheory

/-! ### 2. Exponential and Gamma(2) characteristic function identities -/

namespace PaperLib.ProbabilityTheory

private lemma one_div_sub_mul_I_re (a b : ℝ) :
    ((1 : ℂ) / ((a : ℂ) - (b : ℂ) * Complex.I)).re = a / (a ^ 2 + b ^ 2) := by
  have hz : (a : ℂ) - (b : ℂ) * Complex.I = ⟨a, -b⟩ := by
    apply Complex.ext <;> simp
  rw [hz, one_div, Complex.inv_re, Complex.normSq_mk]
  ring

private lemma one_div_sub_mul_I_im (a b : ℝ) :
    ((1 : ℂ) / ((a : ℂ) - (b : ℂ) * Complex.I)).im = b / (a ^ 2 + b ^ 2) := by
  have hz : (a : ℂ) - (b : ℂ) * Complex.I = ⟨a, -b⟩ := by
    apply Complex.ext <;> simp
  rw [hz, one_div, Complex.inv_im, Complex.normSq_mk]
  ring

/-- Scale-parametrized exponential PDF on `0 ≤ x`: `exponentialPDFReal θ⁻¹ x = θ⁻¹ * exp (-x / θ)`,
holding unconditionally in `θ : ℝ` (representing the density of `Exp(θ)` when `0 < θ`). -/
theorem exponentialPDFReal_inv {θ x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal θ⁻¹ x = θ⁻¹ * Real.exp (-x / θ) := by
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hx, Real.rpow_one, Real.Gamma_one, div_one,
    sub_self, Real.rpow_zero, mul_one]
  congr 2
  ring

/-- Characteristic function of the scale-`θ` exponential distribution `expMeasure θ⁻¹` (`0 < θ`).
-/
theorem charFun_expMeasure_inv {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    charFun (expMeasure θ⁻¹) t = (1 : ℂ) / (1 - Complex.I * (t : ℂ) * (θ : ℂ)) := by
  rw [TauCeti.Probability.charFun_expMeasure (inv_pos.mpr hθ) t]
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  push_cast
  field_simp

/-- Real part of `charFun (expMeasure θ⁻¹) t` for `0 < θ`. -/
theorem charFun_expMeasure_inv_re {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (charFun (expMeasure θ⁻¹) t).re = 1 / (1 + (θ * t) ^ 2) := by
  rw [charFun_expMeasure_inv hθ t,
    show 1 - Complex.I * (t : ℂ) * (θ : ℂ) = ((1 : ℝ) : ℂ) - ((θ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    one_div_sub_mul_I_re, one_pow]

/-- Imaginary part of `charFun (expMeasure θ⁻¹) t` for `0 < θ`. -/
theorem charFun_expMeasure_inv_im {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (charFun (expMeasure θ⁻¹) t).im = θ * t / (1 + (θ * t) ^ 2) := by
  rw [charFun_expMeasure_inv hθ t,
    show 1 - Complex.I * (t : ℂ) * (θ : ℂ) = ((1 : ℝ) : ℂ) - ((θ * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    one_div_sub_mul_I_im, one_pow]

/-- Characteristic-function characterizing equation `S(t) - θ t C(t) = 0` for the scale-`θ`
exponential law (`0 < θ`). -/
theorem charFun_expMeasure_inv_im_sub_mul_re {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (charFun (expMeasure θ⁻¹) t).im - θ * t * (charFun (expMeasure θ⁻¹) t).re = 0 := by
  rw [charFun_expMeasure_inv_im hθ t, charFun_expMeasure_inv_re hθ t]
  ring

/-- Characteristic function of the unit exponential distribution `expMeasure 1`. -/
theorem charFun_expMeasure_one (t : ℝ) :
    charFun (expMeasure 1) t = (1 : ℂ) / (1 - Complex.I * (t : ℂ)) := by
  rw [← inv_one, charFun_expMeasure_inv one_pos t]; simp

/-- Real part of `charFun (expMeasure 1) t`. -/
theorem charFun_expMeasure_one_re (t : ℝ) :
    (charFun (expMeasure 1) t).re = 1 / (1 + t ^ 2) := by
  simpa using charFun_expMeasure_inv_re one_pos t

/-- Imaginary part of `charFun (expMeasure 1) t`. -/
theorem charFun_expMeasure_one_im (t : ℝ) :
    (charFun (expMeasure 1) t).im = t / (1 + t ^ 2) := by
  simpa using charFun_expMeasure_inv_im one_pos t

/-- Characteristic-function identity `S(t) - t C(t) = 0` for the unit exponential law. -/
theorem charFun_expMeasure_one_im_sub_mul_re (t : ℝ) :
    (charFun (expMeasure 1) t).im - t * (charFun (expMeasure 1) t).re = 0 := by
  simpa using charFun_expMeasure_inv_im_sub_mul_re one_pos t

/-- Integrability of `x ↦ Complex.exp (z * x)` under `gammaMeasure κ θ⁻¹` on the half-plane
`z.re < θ⁻¹` (`0 < κ`, `0 < θ`). -/
theorem integrable_cexp_gammaMeasure_inv {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) {z : ℂ}
    (hz : z.re < θ⁻¹) :
    Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) (gammaMeasure κ θ⁻¹) := by
  have hmem : z.re ∈ integrableExpSet id (gammaMeasure κ θ⁻¹) := by
    rwa [TauCeti.Probability.integrableExpSet_id_gammaMeasure hκ (inv_pos.mpr hθ)]
  rw [← integrable_norm_iff (by fun_prop : Continuous _).aestronglyMeasurable]
  simpa [integrableExpSet, Complex.norm_exp] using hmem

/-- Complex moment-generating function of the shape-`κ`, scale-`θ` gamma distribution
`gammaMeasure κ θ⁻¹` on `z.re < θ⁻¹` (`0 < κ`, `0 < θ`). -/
theorem complexMGF_id_gammaMeasure_inv {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) {z : ℂ}
    (hz : z.re < θ⁻¹) :
    complexMGF id (gammaMeasure κ θ⁻¹) z = (1 - (θ : ℂ) * z) ^ (-(κ : ℂ)) := by
  rw [TauCeti.Probability.complexMGF_id_gammaMeasure hκ (inv_pos.mpr hθ) hz]
  push_cast
  rw [div_inv_eq_mul, mul_comm]

/-- Characteristic function of the shape-`κ`, scale-`θ` gamma distribution
`gammaMeasure κ θ⁻¹` (`0 < κ`, `0 < θ`). -/
theorem charFun_gammaMeasure_inv {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (t : ℝ) :
    charFun (gammaMeasure κ θ⁻¹) t = (1 - Complex.I * (t : ℂ) * (θ : ℂ)) ^ (-(κ : ℂ)) := by
  rw [TauCeti.Probability.charFun_gammaMeasure hκ (inv_pos.mpr hθ) t]
  push_cast
  rw [div_inv_eq_mul]

/-- Characteristic function of the shape-2, scale-`θ` gamma distribution `gammaMeasure 2 θ⁻¹`
(`0 < θ`). -/
theorem charFun_gammaMeasure_two_inv {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    charFun (gammaMeasure 2 θ⁻¹) t = (1 : ℂ) / (1 - Complex.I * (t : ℂ) * (θ : ℂ)) ^ 2 := by
  rw [charFun_gammaMeasure_inv zero_lt_two hθ t, Complex.cpow_neg,
    show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_cast, Complex.cpow_natCast, one_div]

private lemma one_sub_I_mul_sq_eq (u : ℝ) :
    (1 - Complex.I * (u : ℂ)) ^ 2 =
      ((1 - u ^ 2 : ℝ) : ℂ) - ((2 * u : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [sq]
  ring

/-- Real part of `charFun (gammaMeasure 2 θ⁻¹) t` for `0 < θ`. -/
theorem charFun_gammaMeasure_two_inv_re {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (charFun (gammaMeasure 2 θ⁻¹) t).re = (1 - (θ * t) ^ 2) / (1 + (θ * t) ^ 2) ^ 2 := by
  rw [charFun_gammaMeasure_two_inv hθ t,
    show 1 - Complex.I * (t : ℂ) * (θ : ℂ) = 1 - Complex.I * ((θ * t : ℝ) : ℂ) by
      push_cast; ring,
    one_sub_I_mul_sq_eq, one_div_sub_mul_I_re]
  have hden : (1 - (θ * t) ^ 2) ^ 2 + (2 * (θ * t)) ^ 2 = (1 + (θ * t) ^ 2) ^ 2 := by ring
  rw [hden]

/-- Imaginary part of `charFun (gammaMeasure 2 θ⁻¹) t` for `0 < θ`. -/
theorem charFun_gammaMeasure_two_inv_im {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (charFun (gammaMeasure 2 θ⁻¹) t).im = 2 * (θ * t) / (1 + (θ * t) ^ 2) ^ 2 := by
  rw [charFun_gammaMeasure_two_inv hθ t,
    show 1 - Complex.I * (t : ℂ) * (θ : ℂ) = 1 - Complex.I * ((θ * t : ℝ) : ℂ) by
      push_cast; ring,
    one_sub_I_mul_sq_eq, one_div_sub_mul_I_im]
  have hden : (1 - (θ * t) ^ 2) ^ 2 + (2 * (θ * t)) ^ 2 = (1 + (θ * t) ^ 2) ^ 2 := by ring
  rw [hden]

/-- Characteristic-function identity `(1 - (θ t)^2) S(t) - 2 (θ t) C(t) = 0` for the
`Gamma(2, θ)` law (`0 < θ`). -/
theorem charFun_gammaMeasure_two_inv_rel {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (1 - (θ * t) ^ 2) * (charFun (gammaMeasure 2 θ⁻¹) t).im -
      2 * (θ * t) * (charFun (gammaMeasure 2 θ⁻¹) t).re = 0 := by
  rw [charFun_gammaMeasure_two_inv_im hθ t, charFun_gammaMeasure_two_inv_re hθ t]
  ring

/-- Characteristic function of `gammaMeasure 2 1`. -/
theorem charFun_gammaMeasure_two_one (t : ℝ) :
    charFun (gammaMeasure 2 1) t = (1 : ℂ) / (1 - Complex.I * (t : ℂ)) ^ 2 := by
  simpa using charFun_gammaMeasure_two_inv one_pos t

/-- Real part of `charFun (gammaMeasure 2 1) t`. -/
theorem charFun_gammaMeasure_two_one_re (t : ℝ) :
    (charFun (gammaMeasure 2 1) t).re = (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := by
  simpa using charFun_gammaMeasure_two_inv_re one_pos t

/-- Imaginary part of `charFun (gammaMeasure 2 1) t`. -/
theorem charFun_gammaMeasure_two_one_im (t : ℝ) :
    (charFun (gammaMeasure 2 1) t).im = 2 * t / (1 + t ^ 2) ^ 2 := by
  simpa using charFun_gammaMeasure_two_inv_im one_pos t

/-- Characteristic-function identity `(1 - t^2) S(t) - 2 t C(t) = 0` for `gammaMeasure 2 1`. -/
theorem charFun_gammaMeasure_two_one_rel (t : ℝ) :
    (1 - t ^ 2) * (charFun (gammaMeasure 2 1) t).im -
      2 * t * (charFun (gammaMeasure 2 1) t).re = 0 := by
  simpa using charFun_gammaMeasure_two_inv_rel one_pos t

/-- Symmetric-difference CF identity `S_{V - U}(t) + θ t C_{V - U}(t) = 0` for independent
real random variables `V, U` when `V` is symmetric around zero and `U ~ Exp(θ)` (`0 < θ`). -/
theorem charFun_sub_expMeasure_inv_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V U : Ω → ℝ} (hV : AEMeasurable V P) (hU : AEMeasurable U P)
    (hVU : V ⟂ᵢ[P] U) (hVsym : P.map (fun ω ↦ -V ω) = P.map V) {θ : ℝ} (hθ : 0 < θ)
    (hUlaw : P.map U = expMeasure θ⁻¹) (t : ℝ) :
    (charFun (P.map fun ω ↦ V ω - U ω) t).im +
      θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0 := by
  rw [PaperLib.MeasureTheory.charFun_sub_im_of_map_neg_eq hV hU hVU hVsym t,
    PaperLib.MeasureTheory.charFun_sub_re_of_map_neg_eq hV hU hVU hVsym t, hUlaw,
    show -(charFun (P.map V) t).re * (charFun (expMeasure θ⁻¹) t).im +
        θ * t * ((charFun (P.map V) t).re * (charFun (expMeasure θ⁻¹) t).re) =
      -(charFun (P.map V) t).re *
        ((charFun (expMeasure θ⁻¹) t).im - θ * t * (charFun (expMeasure θ⁻¹) t).re) by ring,
    charFun_expMeasure_inv_im_sub_mul_re hθ t, mul_zero]

/-- Standardized symmetric-difference CF identity `S_{(V - U)/θ}(t) + t C_{(V - U)/θ}(t) = 0`
for independent `V, U` with symmetric `V` and `U ~ Exp(θ)` (`0 < θ`). -/
theorem charFun_div_sub_expMeasure_inv_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V U : Ω → ℝ} (hV : AEMeasurable V P) (hU : AEMeasurable U P)
    (hVU : V ⟂ᵢ[P] U) (hVsym : P.map (fun ω ↦ -V ω) = P.map V) {θ : ℝ} (hθ : 0 < θ)
    (hUlaw : P.map U = expMeasure θ⁻¹) (t : ℝ) :
    (charFun (P.map fun ω ↦ (V ω - U ω) / θ) t).im +
      t * (charFun (P.map fun ω ↦ (V ω - U ω) / θ) t).re = 0 := by
  have hdiv : (fun ω ↦ (V ω - U ω) / θ) = (fun ω ↦ θ⁻¹ * (V ω - U ω)) :=
    funext fun _ ↦ div_eq_inv_mul _ _
  have hθt : θ * (θ⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  rw [hdiv, charFun_map_mul_comp (f := fun ω ↦ V ω - U ω) (hV.sub hU) θ⁻¹ t]
  have hid := charFun_sub_expMeasure_inv_eq_zero hV hU hVU hVsym hθ hUlaw (θ⁻¹ * t)
  rwa [hθt] at hid

/-- Symmetric-difference CF identity `(1 - (θ t)^2) S_{V - U}(t) + 2 (θ t) C_{V - U}(t) = 0` for
independent `V, U` with symmetric `V` and `U ~ Gamma(2, θ)` (`0 < θ`). -/
theorem charFun_sub_gammaMeasure_two_inv_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V U : Ω → ℝ} (hV : AEMeasurable V P) (hU : AEMeasurable U P)
    (hVU : V ⟂ᵢ[P] U) (hVsym : P.map (fun ω ↦ -V ω) = P.map V) {θ : ℝ} (hθ : 0 < θ)
    (hUlaw : P.map U = gammaMeasure 2 θ⁻¹) (t : ℝ) :
    (1 - (θ * t) ^ 2) * (charFun (P.map fun ω ↦ V ω - U ω) t).im +
      2 * (θ * t) * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0 := by
  rw [PaperLib.MeasureTheory.charFun_sub_im_of_map_neg_eq hV hU hVU hVsym t,
    PaperLib.MeasureTheory.charFun_sub_re_of_map_neg_eq hV hU hVU hVsym t, hUlaw,
    show (1 - (θ * t) ^ 2) * (-(charFun (P.map V) t).re * (charFun (gammaMeasure 2 θ⁻¹) t).im) +
        2 * (θ * t) * ((charFun (P.map V) t).re * (charFun (gammaMeasure 2 θ⁻¹) t).re) =
      -(charFun (P.map V) t).re *
        ((1 - (θ * t) ^ 2) * (charFun (gammaMeasure 2 θ⁻¹) t).im -
          2 * (θ * t) * (charFun (gammaMeasure 2 θ⁻¹) t).re) by ring,
    charFun_gammaMeasure_two_inv_rel hθ t, mul_zero]

/-- Standardized symmetric-difference CF identity
`(1 - t^2) S_{(V - U)/θ}(t) + 2 t C_{(V - U)/θ}(t) = 0` for independent `V, U` with symmetric `V`
and `U ~ Gamma(2, θ)` (`0 < θ`). -/
theorem charFun_div_sub_gammaMeasure_two_inv_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {V U : Ω → ℝ} (hV : AEMeasurable V P)
    (hU : AEMeasurable U P) (hVU : V ⟂ᵢ[P] U) (hVsym : P.map (fun ω ↦ -V ω) = P.map V)
    {θ : ℝ} (hθ : 0 < θ) (hUlaw : P.map U = gammaMeasure 2 θ⁻¹) (t : ℝ) :
    (1 - t ^ 2) * (charFun (P.map fun ω ↦ (V ω - U ω) / θ) t).im +
      2 * t * (charFun (P.map fun ω ↦ (V ω - U ω) / θ) t).re = 0 := by
  have hdiv : (fun ω ↦ (V ω - U ω) / θ) = (fun ω ↦ θ⁻¹ * (V ω - U ω)) :=
    funext fun _ ↦ div_eq_inv_mul _ _
  have hθt : θ * (θ⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
  rw [hdiv, charFun_map_mul_comp (f := fun ω ↦ V ω - U ω) (hV.sub hU) θ⁻¹ t]
  have hid := charFun_sub_gammaMeasure_two_inv_eq_zero hV hU hVU hVsym hθ hUlaw (θ⁻¹ * t)
  rwa [hθt] at hid

end PaperLib.ProbabilityTheory

/-! ### 3. Empirical CF trig decomposition and simultaneous a.s. SLLN -/

namespace PaperLib.ProbabilityTheory

/-- Real part of `empiricalCharFun x n t` as the average of `Real.cos (t * x j)`. -/
theorem empiricalCharFun_re_eq_cos (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (empiricalCharFun x n t).re = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.cos (t * x j) := by
  rw [empiricalCharFun_def,
    show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Complex.I * (t : ℂ) * (x j : ℂ) = ((t * x j : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `empiricalCharFun x n t` as the average of `Real.sin (t * x j)`. -/
theorem empiricalCharFun_im_eq_sin (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (empiricalCharFun x n t).im = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.sin (t * x j) := by
  rw [empiricalCharFun_def,
    show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Complex.I * (t : ℂ) * (x j : ℂ) = ((t * x j : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- Continuity of the characteristic function of any finite real measure. -/
theorem continuous_charFun_real {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Continuous (charFun μ) :=
  _root_.MeasureTheory.continuous_charFun

/-- Uniform continuity of the characteristic function of any finite real measure. -/
theorem uniformContinuous_charFun_real {μ : Measure ℝ} [IsFiniteMeasure μ] :
    UniformContinuous (charFun μ) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hlim : Tendsto (fun h : ℝ ↦ ∫ x : ℝ, ‖Complex.exp (Complex.I * h * x) - 1‖ ∂μ)
      (𝓝 0) (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Eventually.of_forall fun h ↦ (by fun_prop : Continuous fun x : ℝ ↦
        ‖Complex.exp (Complex.I * (h : ℂ) * (x : ℂ)) - 1‖).aestronglyMeasurable)
      (Eventually.of_forall fun h ↦ ae_of_all _ fun x ↦ ?_)
      (integrable_const (2 : ℝ) : Integrable (fun _ : ℝ ↦ (2 : ℝ)) μ)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc
        ‖Complex.exp (Complex.I * (h : ℂ) * (x : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (h : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          rw [show Complex.I * (h : ℂ) * (x : ℂ) = ((h * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    · have h0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) - 1‖ = 0 := by simp
      simpa only [h0] using ((by fun_prop : Continuous fun h : ℝ ↦
        ‖Complex.exp (Complex.I * (h : ℂ) * (x : ℂ)) - 1‖).tendsto 0)
  rw [integral_zero] at hlim
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
  refine ⟨δ, hδ_pos, fun {t s} hts ↦ ?_⟩
  rw [Complex.dist_eq]
  have hint_cexp (u : ℝ) : Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [show (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hsub : charFun μ t - charFun μ s =
      ∫ x : ℝ, Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * ((t - s : ℝ) : ℂ) * (x : ℂ)) - 1) ∂μ := by
    rw [charFun_apply_real, charFun_apply_real, ← integral_sub (hint_cexp t) (hint_cexp s)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    · push_cast; ring
    · ring
  have hnorm : ‖charFun μ t - charFun μ s‖ ≤
      ∫ x : ℝ, ‖Complex.exp (Complex.I * ((t - s : ℝ) : ℂ) * (x : ℂ)) - 1‖ ∂μ := by
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [norm_mul, show Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hbound := hδ (by simpa [Real.dist_eq] using hts)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbound
  exact hnorm.trans_lt hbound

/-- Uniform continuity of the real cosine part `t ↦ (charFun μ t).re` of any finite real measure. -/
theorem uniformContinuous_charFun_real_re {μ : Measure ℝ} [IsFiniteMeasure μ] :
    UniformContinuous (fun t : ℝ ↦ (charFun μ t).re) :=
  Complex.reCLM.uniformContinuous.comp uniformContinuous_charFun_real

/-- Uniform continuity of the imaginary sine part `t ↦ (charFun μ t).im` of any finite real
measure. -/
theorem uniformContinuous_charFun_real_im {μ : Measure ℝ} [IsFiniteMeasure μ] :
    UniformContinuous (fun t : ℝ ↦ (charFun μ t).im) :=
  Complex.imCLM.uniformContinuous.comp uniformContinuous_charFun_real

private def tailInd (M : ℕ) (x : ℝ) : ℝ :=
  if (M : ℝ) < |x| then 1 else 0

private lemma measurable_tailInd (M : ℕ) : Measurable (tailInd M) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    measurable_const measurable_const

private lemma tailInd_nonneg (M : ℕ) (x : ℝ) : 0 ≤ tailInd M x := by
  dsimp only [tailInd]; split_ifs <;> norm_num

private lemma norm_tailInd_le_one (M : ℕ) (x : ℝ) : ‖tailInd M x‖ ≤ 1 := by
  dsimp only [tailInd]; split_ifs <;> norm_num

private lemma integral_tailInd {μ : Measure ℝ} (M : ℕ) :
    ∫ x, tailInd M x ∂μ = μ.real {x : ℝ | (M : ℝ) < |x|} := by
  have hset : MeasurableSet {x : ℝ | (M : ℝ) < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hfun : tailInd M = Set.indicator {x : ℝ | (M : ℝ) < |x|} 1 := by
    ext x; simp [tailInd, Set.indicator]
  rw [hfun, integral_indicator_one hset]

private lemma norm_cexp_sub_cexp_le_tailInd (t q x : ℝ) (M : ℕ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      |t - q| * (M : ℝ) + 2 * tailInd M x := by
  by_cases hx : (M : ℝ) < |x|
  · have htail : tailInd M x = 1 := by dsimp only [tailInd]; rw [ite_eq_left hx]
    have hnorm1 : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hnorm2 : ‖Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    calc
      ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖
        ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ +
            ‖Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm1, hnorm2]; norm_num
      _ ≤ |t - q| * (M : ℝ) + 2 * tailInd M x := by
          rw [htail]; nlinarith [abs_nonneg (t - q), Nat.cast_nonneg (α := ℝ) M]
  · have hxle : |x| ≤ (M : ℝ) := not_lt.mp hx
    have hfact :
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
            (Complex.exp (Complex.I * (((t - q) * x : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnormq : ‖Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hfact, norm_mul, hnormq, one_mul]
    calc
      ‖Complex.exp (Complex.I * (((t - q) * x : ℝ) : ℂ)) - 1‖
        ≤ ‖(t - q) * x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |t - q| * |x| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |t - q| * (M : ℝ) := mul_le_mul_of_nonneg_left hxle (abs_nonneg _)
      _ ≤ |t - q| * (M : ℝ) + 2 * tailInd M x := by
          linarith [tailInd_nonneg M x]

private lemma norm_empiricalCharFun_sub_le (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t q : ℝ) (M : ℕ) :
    ‖empiricalCharFun x n t - empiricalCharFun x n q‖ ≤
      |t - q| * (M : ℝ) + 2 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, tailInd M (x j)) := by
  rw [empiricalCharFun_def, empiricalCharFun_def, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ j ∈ Finset.range n,
          (Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) -
            Complex.exp (Complex.I * (q : ℂ) * (x j : ℂ)))‖ ≤
        ∑ j ∈ Finset.range n, (|t - q| * (M : ℝ) + 2 * tailInd M (x j)) :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ norm_cexp_sub_cexp_le_tailInd t q (x j) M)
  have hsum' :
      ∑ j ∈ Finset.range n, (|t - q| * (M : ℝ) + 2 * tailInd M (x j)) =
        (n : ℝ) * (|t - q| * (M : ℝ)) + 2 * ∑ j ∈ Finset.range n, tailInd M (x j) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    (n : ℝ)⁻¹ *
        ‖∑ j ∈ Finset.range n,
            (Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) -
              Complex.exp (Complex.I * (q : ℂ) * (x j : ℂ)))‖
      ≤ (n : ℝ)⁻¹ *
          ((n : ℝ) * (|t - q| * (M : ℝ)) + 2 * ∑ j ∈ Finset.range n, tailInd M (x j)) :=
        mul_le_mul_of_nonneg_left (hsum.trans_eq hsum') (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = |t - q| * (M : ℝ) + 2 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, tailInd M (x j)) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]; ring

private lemma ae_tendsto_empiricalCharFun_at_rat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) (q : ℚ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ empiricalCharFun (fun j ↦ Z j ω) n q)
        atTop (𝓝 (charFun (P.map (Z 0)) q)) := by
  have hcos_int : Integrable (fun ω ↦ Real.cos ((q : ℝ) * Z 0 ω)) P :=
    Integrable.of_bound
      ((continuous_cos.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
        (hZm 0)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by simpa using Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun ω ↦ Real.sin ((q : ℝ) * Z 0 ω)) P :=
    Integrable.of_bound
      ((continuous_sin.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
        (hZm 0)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by simpa using Real.abs_sin_le_one _)
  have hcos_meas : Measurable (fun x : ℝ ↦ Real.cos ((q : ℝ) * x)) := by fun_prop
  have hsin_meas : Measurable (fun x : ℝ ↦ Real.sin ((q : ℝ) * x)) := by fun_prop
  have hcos_slln := strong_law_ae_real (fun i ω ↦ Real.cos ((q : ℝ) * Z i ω)) hcos_int
    (fun i j hij ↦ (hZind hij).comp hcos_meas hcos_meas)
    (fun i ↦ (hZid i).comp hcos_meas)
  have hsin_slln := strong_law_ae_real (fun i ω ↦ Real.sin ((q : ℝ) * Z i ω)) hsin_int
    (fun i j hij ↦ (hZind hij).comp hsin_meas hsin_meas)
    (fun i ↦ (hZid i).comp hsin_meas)
  have hcos_mean : ∫ ω, Real.cos ((q : ℝ) * Z 0 ω) ∂P = (charFun (P.map (Z 0)) q).re := by
    rw [← integral_map (hZm 0) hcos_meas.aestronglyMeasurable,
      PaperLib.MeasureTheory.charFun_re_eq_integral_cos]
  have hsin_mean : ∫ ω, Real.sin ((q : ℝ) * Z 0 ω) ∂P = (charFun (P.map (Z 0)) q).im := by
    rw [← integral_map (hZm 0) hsin_meas.aestronglyMeasurable,
      PaperLib.MeasureTheory.charFun_im_eq_integral_sin]
  filter_upwards [hcos_slln, hsin_slln] with ω hωc hωs
  have hre : Tendsto (fun n : ℕ ↦ (empiricalCharFun (fun j ↦ Z j ω) n q).re)
      atTop (𝓝 (charFun (P.map (Z 0)) q).re) := by
    simp only [div_eq_inv_mul] at hωc
    rw [hcos_mean] at hωc
    simpa [empiricalCharFun_re_eq_cos] using hωc
  have him : Tendsto (fun n : ℕ ↦ (empiricalCharFun (fun j ↦ Z j ω) n q).im)
      atTop (𝓝 (charFun (P.map (Z 0)) q).im) := by
    simp only [div_eq_inv_mul] at hωs
    rw [hsin_mean] at hωs
    simpa [empiricalCharFun_im_eq_sin] using hωs
  have hcomb :
      Tendsto (fun n : ℕ ↦
          ((empiricalCharFun (fun j ↦ Z j ω) n q).re : ℂ) +
            ((empiricalCharFun (fun j ↦ Z j ω) n q).im : ℂ) * Complex.I)
        atTop
        (𝓝 (((charFun (P.map (Z 0)) q).re : ℂ) +
          ((charFun (P.map (Z 0)) q).im : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul tendsto_const_nhds)
  simpa [Complex.re_add_im] using hcomb

private lemma ae_tendsto_tailInd_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) (M : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, tailInd M (Z j ω))
        atTop (𝓝 ((P.map (Z 0)).real {x : ℝ | (M : ℝ) < |x|})) := by
  have hint : Integrable (fun ω ↦ tailInd M (Z 0 ω)) P :=
    Integrable.of_bound
      ((measurable_tailInd M).comp_aemeasurable (hZm 0)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ norm_tailInd_le_one M (Z 0 ω))
  have hslln := strong_law_ae_real (fun i ω ↦ tailInd M (Z i ω)) hint
    (fun i j hij ↦ (hZind hij).comp (measurable_tailInd M) (measurable_tailInd M))
    (fun i ↦ (hZid i).comp (measurable_tailInd M))
  have hmean : ∫ ω, tailInd M (Z 0 ω) ∂P =
      (P.map (Z 0)).real {x : ℝ | (M : ℝ) < |x|} := by
    rw [← integral_map (hZm 0) (measurable_tailInd M).aestronglyMeasurable, integral_tailInd]
  filter_upwards [hslln] with ω hω
  simpa only [div_eq_inv_mul, mul_comm, hmean] using hω

private lemma tendsto_measureReal_tail_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun M : ℕ ↦ μ.real {x : ℝ | (M : ℝ) < |x|}) atTop (𝓝 0) := by
  let A : ℕ → Set ℝ := fun M ↦ {x : ℝ | (M : ℝ) < |x|}
  have hmeas : ∀ M, NullMeasurableSet (A M) μ := fun M ↦
    (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
  have hanti : Antitone A := fun m n hmn x hx ↦ by
    change (n : ℝ) < |x| at hx
    change (m : ℝ) < |x|
    exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hx
  have hinter : ⋂ M : ℕ, A M = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A]
    obtain ⟨M, hM⟩ := exists_nat_gt |x|
    exact ⟨M, not_lt.mpr hM.le⟩
  have hlim : Tendsto (fun M : ℕ ↦ μ (A M)) atTop (𝓝 0) := by
    have h0 := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ (A 0)⟩
    rwa [hinter, measure_empty] at h0
  have h0 : Tendsto (fun M : ℕ ↦ (μ (A M)).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  exact h0

/-- **Compact-interval uniform almost sure strong law for the empirical characteristic function**:
for pairwise independent identically distributed real random variables `(Z i)` (with NO finite-mean
hypothesis), outside a single null set the empirical characteristic function converges uniformly on
every compact interval `[-T, T]` to `charFun (P.map (Z 0))`. -/
theorem ae_tendsto_uniform_empiricalCharFun_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (-T) T,
      ‖empiricalCharFun (fun j ↦ Z j ω) n t - charFun (P.map (Z 0)) t‖ < ε := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ,
      Tendsto (fun n : ℕ ↦ empiricalCharFun (fun j ↦ Z j ω) n q)
        atTop (𝓝 (charFun (P.map (Z 0)) q)) :=
    ae_all_iff.mpr fun q ↦ ae_tendsto_empiricalCharFun_at_rat hZm hZind hZid q
  have htail : ∀ᵐ ω ∂P, ∀ M : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, tailInd M (Z j ω))
        atTop (𝓝 ((P.map (Z 0)).real {x : ℝ | (M : ℝ) < |x|})) :=
    ae_all_iff.mpr fun M ↦ ae_tendsto_tailInd_avg hZm hZind hZid M
  have htail_zero := tendsto_measureReal_tail_atTop (P.map (Z 0))
  filter_upwards [hrat, htail] with ω hω_rat hω_tail
  intro T ε hε
  obtain ⟨M, hM⟩ := ((tendsto_order.1 htail_zero).2 (ε / 8) (by positivity)).exists
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuous_iff.mp (uniformContinuous_charFun_real (μ := P.map (Z 0)))
      (ε / 4) (by positivity)
  let δ : ℝ := min δ₁ (ε / (4 * ((M : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hcover : Set.Icc (-T) T ⊆ ⋃ q : ℚ, Metric.ball (q : ℝ) δ := fun t _ ↦ by
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt t hδ_pos
    exact Set.mem_iUnion.mpr ⟨q, by simpa [Metric.mem_ball, dist_comm] using hq⟩
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -T) (b := T)).elim_finite_subcover
    (fun q : ℚ ↦ Metric.ball (q : ℝ) δ) (fun _ ↦ Metric.isOpen_ball) hcover
  choose N_fn hN_fn using fun q : ℚ ↦ Metric.tendsto_atTop.mp (hω_rat q) (ε / 4) (by positivity)
  let N₁ : ℕ := S.sup N_fn
  obtain ⟨N₂, hN₂⟩ := ((tendsto_order.1 (hω_tail M)).2 (ε / 8) hM).exists_forall_of_atTop
  refine ⟨max 1 (max N₁ N₂), fun n hn t ht ↦ ?_⟩
  have htu : t ∈ ⋃ q ∈ S, Metric.ball (q : ℝ) δ := hS ht
  simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball, Real.dist_eq] at htu
  obtain ⟨q, hqS, htq_lt⟩ := htu
  have hφ_close : dist (charFun (P.map (Z 0)) q) (charFun (P.map (Z 0)) t) < ε / 4 :=
    hδ₁ (by simpa [Real.dist_eq, abs_sub_comm] using htq_lt.trans_le (min_le_left _ _))
  have hM_mul : |t - (q : ℝ)| * (M : ℝ) < ε / 4 := by
    by_cases hM0 : M = 0
    · subst hM0; rw [Nat.cast_zero, mul_zero]; exact div_pos hε (by norm_num)
    · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      calc
        |t - (q : ℝ)| * (M : ℝ)
          < δ * (M : ℝ) := mul_lt_mul_of_pos_right htq_lt hMpos
        _ ≤ (ε / (4 * ((M : ℝ) + 1))) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hMpos.le
        _ < (ε / (4 * ((M : ℝ) + 1))) * ((M : ℝ) + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 4 := by field_simp
  have hn1 : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hn)
  have hN1 : N_fn q ≤ n :=
    (Finset.le_sup hqS).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hbound := norm_empiricalCharFun_sub_le (fun j ↦ Z j ω) hn1 t q M
  have htail_n : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, tailInd M (Z j ω) < ε / 8 := hN₂ n hN2
  have hrat_n : dist (empiricalCharFun (fun j ↦ Z j ω) n q) (charFun (P.map (Z 0)) q) < ε / 4 :=
    hN_fn q n hN1
  rw [Complex.dist_eq] at hrat_n hφ_close
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (empiricalCharFun (fun j ↦ Z j ω) n t)
    (empiricalCharFun (fun j ↦ Z j ω) n q)
    (charFun (P.map (Z 0)) t)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (empiricalCharFun (fun j ↦ Z j ω) n q)
    (charFun (P.map (Z 0)) q)
    (charFun (P.map (Z 0)) t)
  linarith

/-- **Compact-interval supremum strong law for the empirical characteristic function**: for
every `0 ≤ T`, the supremum over `t ∈ Set.Icc (-T) T` of
`‖empiricalCharFun (fun j ↦ Z j ω) n t - charFun (P.map (Z 0)) t‖` converges to `0` as `n → ∞`
almost surely simultaneously in all `T ≥ 0`, without any finite-mean hypothesis. -/
theorem ae_tendsto_sSup_empiricalCharFun_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun n : ℕ ↦
          sSup ((fun t : ℝ ↦ ‖empiricalCharFun (fun j ↦ Z j ω) n t - charFun (P.map (Z 0)) t‖) ''
            Set.Icc (-T) T))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_uniform_empiricalCharFun_Icc hZm hZind hZid] with ω hω
  intro T hT
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hω T (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne : ((fun t : ℝ ↦
      ‖empiricalCharFun (fun j ↦ Z j ω) n t - charFun (P.map (Z 0)) t‖) ''
        Set.Icc (-T) T).Nonempty := ⟨_, 0, ⟨by linarith, hT⟩, rfl⟩
  have hle : sSup ((fun t : ℝ ↦
      ‖empiricalCharFun (fun j ↦ Z j ω) n t - charFun (P.map (Z 0)) t‖) ''
        Set.Icc (-T) T) ≤ ε / 2 :=
    csSup_le hne fun _ ⟨t, ht, hrt⟩ ↦ hrt ▸ (hN n hn t ht).le
  have hnn : 0 ≤ sSup ((fun t : ℝ ↦
      ‖empiricalCharFun (fun j ↦ Z j ω) n t - charFun (P.map (Z 0)) t‖) ''
        Set.Icc (-T) T) :=
    le_csSup_of_le ⟨ε / 2, fun _ ⟨t, ht, hrt⟩ ↦ hrt ▸ (hN n hn t ht).le⟩
      ⟨0, ⟨by linarith, hT⟩, rfl⟩ (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Simultaneous almost sure strong law for the empirical characteristic function**: for pairwise
independent identically distributed real random variables `(Z i)` (with NO finite-mean hypothesis),
outside a single null set the empirical characteristic function converges pointwise at every
frequency `t : ℝ` to `charFun (P.map (Z 0)) t`. -/
theorem ae_tendsto_empiricalCharFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ empiricalCharFun (fun j ↦ Z j ω) n t)
        atTop (𝓝 (charFun (P.map (Z 0)) t)) := by
  filter_upwards [ae_tendsto_uniform_empiricalCharFun_Icc hZm hZind hZid] with ω hω t
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hω |t| ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa [Complex.dist_eq] using hN n hn t ⟨neg_abs_le t, le_abs_self t⟩

/-- Simultaneous almost sure SLLN for the real part of the empirical characteristic function. -/
theorem ae_tendsto_empiricalCharFun_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ (empiricalCharFun (fun j ↦ Z j ω) n t).re)
        atTop (𝓝 (charFun (P.map (Z 0)) t).re) := by
  filter_upwards [ae_tendsto_empiricalCharFun hZm hZind hZid] with ω hω t
  exact (Complex.continuous_re.continuousAt.tendsto).comp (hω t)

/-- Simultaneous almost sure SLLN for the imaginary part of the empirical characteristic
function. -/
theorem ae_tendsto_empiricalCharFun_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZm : ∀ i, AEMeasurable (Z i) P)
    (hZind : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hZid : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ (empiricalCharFun (fun j ↦ Z j ω) n t).im)
        atTop (𝓝 (charFun (P.map (Z 0)) t).im) := by
  filter_upwards [ae_tendsto_empiricalCharFun hZm hZind hZid] with ω hω t
  exact (Complex.continuous_im.continuousAt.tendsto).comp (hω t)

end PaperLib.ProbabilityTheory

/-! ### 4. Concrete non-degenerate witnesses -/

namespace PaperLib.ProbabilityTheory

/-- Concrete witness for the unit exponential law at `t = 1`: exact real and imaginary parts
`1 / 2`, nonvanishing imaginary part, and characterizing identity `im - 1 * re = 0`. -/
private theorem charFun_expMeasure_one_witness :
    (charFun (expMeasure 1) 1).re = 1 / 2 ∧
      (charFun (expMeasure 1) 1).im = 1 / 2 ∧
      (charFun (expMeasure 1) 1).im ≠ 0 ∧
      (charFun (expMeasure 1) 1).im - 1 * (charFun (expMeasure 1) 1).re = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charFun_expMeasure_one_re]; norm_num
  · rw [charFun_expMeasure_one_im]; norm_num
  · rw [charFun_expMeasure_one_im]; norm_num
  · exact charFun_expMeasure_one_im_sub_mul_re 1

/-- Concrete witness for the `Gamma(2, 1)` law at `t = 2`: exact nonzero real and imaginary
parts `-3 / 25` and `4 / 25`, and exact quadratic identity `(1 - 2^2) * im - 2 * 2 * re = 0`. -/
private theorem charFun_gammaMeasure_two_one_witness :
    (charFun (gammaMeasure 2 1) 2).re = -3 / 25 ∧
      (charFun (gammaMeasure 2 1) 2).im = 4 / 25 ∧
      (charFun (gammaMeasure 2 1) 2).im ≠ 0 ∧
      (1 - (2 : ℝ) ^ 2) * (charFun (gammaMeasure 2 1) 2).im -
        2 * 2 * (charFun (gammaMeasure 2 1) 2).re = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charFun_gammaMeasure_two_one_re]; norm_num
  · rw [charFun_gammaMeasure_two_one_im]; norm_num
  · rw [charFun_gammaMeasure_two_one_im]; norm_num
  · exact charFun_gammaMeasure_two_one_rel 2

/-- Concrete composed-error witness `ε = V - U` with independent `V ~ N(0, 1)` and `U ~ Exp(1)`
on the product space `(gaussianReal 0 1).prod (expMeasure 1)`: at `t = 1`, `S_ε(1) + C_ε(1) = 0`
while `S_ε(1) ≠ 0` and `C_ε(1) ≠ 0`. -/
private theorem charFun_sub_gaussianReal_expMeasure_one_witness :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (expMeasure 1)
    let ε : ℝ × ℝ → ℝ := fun ω ↦ ω.1 - ω.2
    (charFun (P.map ε) 1).im + 1 * (charFun (P.map ε) 1).re = 0 ∧
      (charFun (P.map ε) 1).im ≠ 0 ∧ (charFun (P.map ε) 1).re ≠ 0 := by
  intro P ε
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hfst : AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) P := measurable_fst.aemeasurable
  have hsnd : AEMeasurable (Prod.snd : ℝ × ℝ → ℝ) P := measurable_snd.aemeasurable
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  have hsym : P.map (fun ω ↦ -ω.1) = P.map Prod.fst := by
    rw [measurePreserving_fst.map_eq,
      show (fun ω : ℝ × ℝ ↦ -ω.1) = ((-1 : ℝ) * ·) ∘ Prod.fst by ext ω; simp,
      ← Measure.map_map (by fun_prop) measurable_fst, measurePreserving_fst.map_eq,
      gaussianReal_map_const_mul]
    simp
  have him : (charFun (P.map ε) 1).im =
      -(charFun (gaussianReal 0 1) 1).re * (charFun (expMeasure 1) 1).im := by
    have h := PaperLib.MeasureTheory.charFun_sub_im_of_map_neg_eq hfst hsnd hind hsym 1
    rwa [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq] at h
  have hre : (charFun (P.map ε) 1).re =
      (charFun (gaussianReal 0 1) 1).re * (charFun (expMeasure 1) 1).re := by
    have h := PaperLib.MeasureTheory.charFun_sub_re_of_map_neg_eq hfst hsnd hind hsym 1
    rwa [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq] at h
  have hgauss : (charFun (gaussianReal 0 1) 1).re = Real.exp (-(1 / 2)) := by
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
      one_mul, one_pow, zero_sub]
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.exp_ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [him, hre, one_mul,
      show -(charFun (gaussianReal 0 1) 1).re * (charFun (expMeasure 1) 1).im +
          (charFun (gaussianReal 0 1) 1).re * (charFun (expMeasure 1) 1).re =
        -(charFun (gaussianReal 0 1) 1).re *
          ((charFun (expMeasure 1) 1).im - 1 * (charFun (expMeasure 1) 1).re) by ring,
      charFun_expMeasure_one_im_sub_mul_re, mul_zero]
  · rw [him, hgauss, charFun_expMeasure_one_im]; norm_num
  · rw [hre, hgauss, charFun_expMeasure_one_re]; positivity

end PaperLib.ProbabilityTheory

end
