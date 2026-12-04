module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.SubtractiveDither
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex Subtractive Dithering, Schuchman Invariance, and Rate-Distortion Variance

This module extends `PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.SubtractiveDither`
to complex-scalar coordinatewise subtractive dithered uniform quantization on `ℂ` under standard
Lean axioms:

1. **Complex dither error and product uniform dither law**: `complexDitherQuantError Δ z δ`
   applies `ditherQuantError Δ` independently to the real and imaginary parts, and
   `complexDitherMeasure Δ` pushes forward `(uniformMeasure (-Δ / 2) (Δ / 2)).prod
   (uniformMeasure (-Δ / 2) (Δ / 2))` to `ℂ`.
2. **Complex Schuchman invariance and independence**: pushing `complexDitherMeasure Δ` forward
   through `complexDitherQuantError Δ z` yields `complexDitherMeasure Δ` for every deterministic
   input `z : ℂ`, and for independent complex source `z` and dither `δ` whose real and imaginary
   components are independent and satisfy Schuchman's condition, `complexDitherQuantError Δ (z ω)
   (δ ω)` is independent of `z`.
3. **Complex second moment and cell-width variance law**: `∫ δ, ‖complexDitherQuantError Δ z δ‖²
   ∂(complexDitherMeasure Δ) = Δ ^ 2 / 6`, yielding `(κ ^ 2 / 3) * lam * 2 ^ (-b)` when
   `Δ = 2 * κ * √(lam / 2) / 2 ^ (b / 2)`.
4. **Non-vacuity and sharpness witnesses**: concrete evaluation at `Δ = 2`,
   `z = 1 / 3 + (2 / 3) * I` and an undithered (`δ = 0`) input-dependence witness.

## Main declarations

* `PaperLib.InformationTheory.complexDitherQuantError`,
  `PaperLib.InformationTheory.measurable_complexDitherQuantError`
* `PaperLib.InformationTheory.complexDitherMeasure`,
  `PaperLib.InformationTheory.isProbabilityMeasure_complexDitherMeasure`
* `PaperLib.InformationTheory.map_complexDitherQuantError_eq_complexDitherMeasure`,
  `PaperLib.InformationTheory.indepFun_fst_ditherQuantError_uniformMeasure`,
  `PaperLib.InformationTheory.indepFun_complexDitherQuantError`
* `PaperLib.InformationTheory.integral_sq_ditherQuantError_const`,
  `PaperLib.InformationTheory.integral_normSq_complexDitherQuantError`,
  `PaperLib.InformationTheory.complexDither_cellWidth_variance`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.InformationTheory

section ComplexDither

/-- Coordinatewise complex subtractive-dithered uniform quantization error on `ℂ`, applying
`ditherQuantError Δ` independently to the real and imaginary parts. -/
noncomputable def complexDitherQuantError (Δ : ℝ) (z δ : ℂ) : ℂ :=
  ⟨ditherQuantError Δ z.re δ.re, ditherQuantError Δ z.im δ.im⟩

/-- Definitional unfolding of `PaperLib.InformationTheory.complexDitherQuantError`. -/
theorem complexDitherQuantError_def (Δ : ℝ) (z δ : ℂ) :
    complexDitherQuantError Δ z δ =
      ⟨ditherQuantError Δ z.re δ.re, ditherQuantError Δ z.im δ.im⟩ := by rfl

/-- Real part of `complexDitherQuantError`. -/
@[simp, grind =]
theorem complexDitherQuantError_re (Δ : ℝ) (z δ : ℂ) :
    (complexDitherQuantError Δ z δ).re = ditherQuantError Δ z.re δ.re := by rfl

/-- Imaginary part of `complexDitherQuantError`. -/
@[simp, grind =]
theorem complexDitherQuantError_im (Δ : ℝ) (z δ : ℂ) :
    (complexDitherQuantError Δ z δ).im = ditherQuantError Δ z.im δ.im := by rfl

/-- Additive real/imaginary representation of `complexDitherQuantError`. -/
theorem complexDitherQuantError_eq_add_mul_I (Δ : ℝ) (z δ : ℂ) :
    complexDitherQuantError Δ z δ =
      (ditherQuantError Δ z.re δ.re : ℂ) +
        (ditherQuantError Δ z.im δ.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- Squared modulus identity `‖complexDitherQuantError Δ z δ‖² = e_re² + e_im²`. -/
theorem complexDitherQuantError_normSq (Δ : ℝ) (z δ : ℂ) :
    Complex.normSq (complexDitherQuantError Δ z δ) =
      ditherQuantError Δ z.re δ.re ^ 2 + ditherQuantError Δ z.im δ.im ^ 2 := by
  rw [Complex.normSq_apply, complexDitherQuantError_re, complexDitherQuantError_im, sq, sq]

private lemma continuous_realProdToComplex :
    Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- Borel measurability of `δ ↦ complexDitherQuantError Δ z δ`. -/
@[fun_prop]
theorem measurable_complexDitherQuantError (Δ : ℝ) (z : ℂ) :
    Measurable (complexDitherQuantError Δ z) := by
  rw [show complexDitherQuantError Δ z = fun δ ↦
      (ditherQuantError Δ z.re δ.re : ℂ) +
        (ditherQuantError Δ z.im δ.im : ℂ) * Complex.I from
    funext (complexDitherQuantError_eq_add_mul_I Δ z)]
  have hre : Measurable (fun δ : ℂ ↦ ditherQuantError Δ z.re δ.re) :=
    (measurable_ditherQuantError Δ).comp
      ((measurable_const.prodMk Complex.measurable_re))
  have him : Measurable (fun δ : ℂ ↦ ditherQuantError Δ z.im δ.im) :=
    (measurable_ditherQuantError Δ).comp
      ((measurable_const.prodMk Complex.measurable_im))
  exact (Complex.continuous_ofReal.measurable.comp hre).add
    ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const)

/-- Product uniform dither probability measure on `ℂ` with independent real and imaginary parts
distributed according to `TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)`. -/
noncomputable def complexDitherMeasure (Δ : ℝ) : Measure ℂ :=
  ((TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)).prod
      (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))).map
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Definitional unfolding of `PaperLib.InformationTheory.complexDitherMeasure`. -/
theorem complexDitherMeasure_def (Δ : ℝ) :
    complexDitherMeasure Δ =
      ((TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)).prod
        (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))).map
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by rfl

/-- For `Δ > 0`, `complexDitherMeasure Δ` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_complexDitherMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    IsProbabilityMeasure (complexDitherMeasure Δ) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_realProdToComplex.measurable.aemeasurable).mpr inferInstance

/-- **Complex Schuchman invariance**: pushing `complexDitherMeasure Δ` forward through
`complexDitherQuantError Δ z` yields `complexDitherMeasure Δ` for all `z : ℂ` and `Δ > 0`. -/
theorem map_complexDitherQuantError_eq_complexDitherMeasure {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    (complexDitherMeasure Δ).map (complexDitherQuantError Δ z) = complexDitherMeasure Δ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hsch := satisfiesSchuchmanCondition_uniformMeasure hΔ
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ : Measurable φ := continuous_realProdToComplex.measurable
  have hre : Measurable (fun x : ℝ ↦ ditherQuantError Δ z.re x) :=
    (measurable_ditherQuantError Δ).comp (measurable_const.prodMk measurable_id)
  have him : Measurable (fun y : ℝ ↦ ditherQuantError Δ z.im y) :=
    (measurable_ditherQuantError Δ).comp (measurable_const.prodMk measurable_id)
  rw [complexDitherMeasure_def, Measure.map_map (measurable_complexDitherQuantError Δ z) hφ]
  have hcomp : complexDitherQuantError Δ z ∘ φ =
      φ ∘ Prod.map (fun x ↦ ditherQuantError Δ z.re x) (fun y ↦ ditherQuantError Δ z.im y) := by
    funext p; apply Complex.ext <;> simp [φ]
  rw [hcomp, ← Measure.map_map hφ (hre.prodMap him), ← Measure.map_prod_map _ _ hre him,
    hsch.map_ditherQuantError_const z.re, hsch.map_ditherQuantError_const z.im]

/-- Independence of source and quantization error under product `μ.prod (uniformMeasure (-Δ/2)
(Δ/2))` for any real source probability measure `μ`. -/
theorem indepFun_fst_ditherQuantError_uniformMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {Δ : ℝ} (hΔ : 0 < Δ) :
    IndepFun Prod.fst (fun p : ℝ × ℝ ↦ ditherQuantError Δ p.1 p.2)
      (μ.prod (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))) := by
  set ν := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hsch : SatisfiesSchuchmanCondition Δ ((μ.prod ν).map Prod.snd) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact satisfiesSchuchmanCondition_uniformMeasure hΔ
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (μ.prod ν) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ,
      measure_univ, one_smul, one_smul]
    exact Measure.map_id
  exact (hsch.indepFun_ditherQuantError measurable_fst measurable_snd hind).symm

private lemma iIndepFun_fin2_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Fin 2 → Ω → α}
    (hind : f 0 ⟂ᵢ[P] f 1) :
    iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    have hinter : (⋂ i ∈ S, f i ⁻¹' s i) = f 0 ⁻¹' s 0 ∩ f 1 ⁻¹' s 1 := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, hS, Finset.mem_univ,
        true_implies, Fin.forall_fin_two]
    rw [hinter, hS, Fin.prod_univ_two]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) (s 0) (s 1) (hs 0 h0) (hs 1 h1)
  · have hS : S = {0} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hS]
  · have hS : S = {1} := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hS]
  · have hS : S = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp [hS]

/-- **Complex Schuchman independence**: for independent complex random variables `z, δ : Ω → ℂ`
whose real and imaginary dither parts are independent and satisfy `SatisfiesSchuchmanCondition Δ`,
`ω ↦ complexDitherQuantError Δ (z ω) (δ ω)` is statistically independent of `z`. -/
theorem indepFun_complexDitherQuantError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℝ} (hΔ : 0 < Δ)
    {z δ : Ω → ℂ} (hz : Measurable z) (hδ : Measurable δ) (hind : z ⟂ᵢ[P] δ)
    (hδ_re_im : (fun ω ↦ (δ ω).re) ⟂ᵢ[P] (fun ω ↦ (δ ω).im))
    (hsch_re : SatisfiesSchuchmanCondition Δ (P.map fun ω ↦ (δ ω).re))
    (hsch_im : SatisfiesSchuchmanCondition Δ (P.map fun ω ↦ (δ ω).im)) :
    (fun ω ↦ complexDitherQuantError Δ (z ω) (δ ω)) ⟂ᵢ[P] z := by
  let toFin2 : ℂ → (Fin 2 → ℝ) := fun w i ↦ if i = 0 then w.re else w.im
  let fromFin2 : (Fin 2 → ℝ) → ℂ := fun v ↦ (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hto : Measurable toFin2 := Measurable.of_eval fun i ↦ by
    fin_cases i
    · simpa [toFin2] using Complex.measurable_re
    · simpa [toFin2] using Complex.measurable_im
  have hfrom : Measurable fromFin2 :=
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply 0)).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply 1)).mul measurable_const)
  let yVec : Ω → Fin 2 → ℝ := toFin2 ∘ z
  let dVec : Ω → Fin 2 → ℝ := toFin2 ∘ δ
  have hyVec : Measurable yVec := hto.comp hz
  have hdVec : Measurable dVec := hto.comp hδ
  have hindVec : yVec ⟂ᵢ[P] dVec := hind.comp hto hto
  have hd_indep : iIndepFun (fun i ω ↦ dVec ω i) P := by
    refine iIndepFun_fin2_of_indepFun ?_
    simpa [dVec, toFin2] using hδ_re_im
  have hsch_vec : ∀ i : Fin 2, SatisfiesSchuchmanCondition Δ (P.map fun ω ↦ dVec ω i) := by
    intro i; fin_cases i
    · simpa [dVec, toFin2] using hsch_re
    · simpa [dVec, toFin2] using hsch_im
  have hvec := indepFun_vecDitherQuantError hΔ hyVec hdVec hindVec hd_indep hsch_vec
  have hcomp := hvec.comp hfrom hfrom
  have hl : (fromFin2 ∘ fun ω ↦ vecDitherQuantError Δ (yVec ω) (dVec ω)) =
      fun ω ↦ complexDitherQuantError Δ (z ω) (δ ω) := by
    funext ω; apply Complex.ext <;> simp [fromFin2, yVec, dVec, toFin2]
  have hr : (fromFin2 ∘ yVec) = z := by
    funext ω; apply Complex.ext <;> simp [fromFin2, yVec, toFin2]
  rwa [hl, hr] at hcomp

/-- Exact scalar second moment `∫ δ, ditherQuantError Δ y₀ δ ^ 2 ∂(uniformMeasure (-Δ/2) (Δ/2))
= Δ ^ 2 / 12` for any deterministic real input `y₀` and `Δ > 0`. -/
theorem integral_sq_ditherQuantError_const {Δ : ℝ} (hΔ : 0 < Δ) (y₀ : ℝ) :
    ∫ δ, ditherQuantError Δ y₀ δ ^ 2 ∂(TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) =
      Δ ^ 2 / 12 := by
  set ν := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hsch := satisfiesSchuchmanCondition_uniformMeasure hΔ
  have hmeas : Measurable (fun δ : ℝ ↦ ditherQuantError Δ y₀ δ) :=
    (measurable_ditherQuantError Δ).comp (measurable_const.prodMk measurable_id)
  have hint_id : Integrable (id : ℝ → ℝ) ν :=
    TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  have hmean : ∫ x, id x ∂ν = 0 := by
    change ∫ x, x ∂ν = 0
    rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
  have hvar := TauCeti.Probability.variance_id_uniformMeasure (by linarith : -Δ / 2 < Δ / 2)
  rw [ProbabilityTheory.variance_eq_sub (MemLp.of_bound hint_id.aestronglyMeasurable (Δ / 2) (by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      rw [Real.norm_eq_abs]; dsimp only [id_eq]
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)),
    hmean] at hvar
  simp only [Pi.pow_apply, id_eq, zero_pow two_ne_zero, sub_zero] at hvar
  have hmap := integral_map (μ := ν) hmeas.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).aestronglyMeasurable
  rw [hsch.map_ditherQuantError_const y₀] at hmap
  rw [← hmap, show ∫ x : ℝ, x ^ 2 ∂ν = Δ ^ 2 / 12 from by linarith [hvar]]

/-- Exact complex quantization variance: `E[‖complexDitherQuantError Δ z δ‖²] = Δ ^ 2 / 6`
for every `z : ℂ` and `Δ > 0`. -/
theorem integral_normSq_complexDitherQuantError {Δ : ℝ} (hΔ : 0 < Δ) (z : ℂ) :
    ∫ δ, Complex.normSq (complexDitherQuantError Δ z δ) ∂(complexDitherMeasure Δ) =
      Δ ^ 2 / 6 := by
  set ν := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hint : AEStronglyMeasurable (fun δ ↦ Complex.normSq (complexDitherQuantError Δ z δ))
      (complexDitherMeasure Δ) :=
    (Complex.continuous_normSq.measurable.comp
      (measurable_complexDitherQuantError Δ z)).aestronglyMeasurable
  rw [complexDitherMeasure_def] at hint ⊢
  rw [integral_map continuous_realProdToComplex.measurable.aemeasurable hint]
  have hfn : (fun p : ℝ × ℝ ↦
      Complex.normSq (complexDitherQuantError Δ z ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) =
      fun p : ℝ × ℝ ↦
        ditherQuantError Δ z.re p.1 ^ 2 + ditherQuantError Δ z.im p.2 ^ 2 := by
    ext p
    rw [complexDitherQuantError_normSq]
    simp
  have hf₁ : Integrable (fun p : ℝ × ℝ ↦ ditherQuantError Δ z.re p.1 ^ 2) (ν.prod ν) := by
    refine Integrable.of_bound
      ((((measurable_ditherQuantError Δ).comp (measurable_const.prodMk measurable_id)).comp
        measurable_fst).pow_const 2).aestronglyMeasurable
      ((Δ / 2) ^ 2) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ditherQuantError_le hΔ z.re p.1) 2
  have hf₂ : Integrable (fun p : ℝ × ℝ ↦ ditherQuantError Δ z.im p.2 ^ 2) (ν.prod ν) := by
    refine Integrable.of_bound
      ((((measurable_ditherQuantError Δ).comp (measurable_const.prodMk measurable_id)).comp
        measurable_snd).pow_const 2).aestronglyMeasurable
      ((Δ / 2) ^ 2) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ditherQuantError_le hΔ z.im p.2) 2
  rw [hfn, integral_add hf₁ hf₂, integral_prod _ hf₁, integral_prod _ hf₂]
  simp only [integral_const, probReal_univ, one_smul]
  rw [show ∫ x, ditherQuantError Δ z.re x ^ 2 ∂ν = Δ ^ 2 / 12 from
      integral_sq_ditherQuantError_const hΔ z.re,
    show ∫ y, ditherQuantError Δ z.im y ^ 2 ∂ν = Δ ^ 2 / 12 from
      integral_sq_ditherQuantError_const hΔ z.im]
  ring

/-- **Rate-distortion cell-width variance law**: when the quantizer cell width satisfies
`Δ = (2 * κ * Real.sqrt (lam / 2)) / (2 : ℝ) ^ (b / 2)` for `κ > 0` and `lam > 0`, the complex
dithered error variance equals `(κ ^ 2 / 3) * lam * (2 : ℝ) ^ (-b)`. -/
theorem complexDither_cellWidth_variance {κ lam b Δ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hΔ : Δ = (2 * κ * Real.sqrt (lam / 2)) / (2 : ℝ) ^ (b / 2)) (z : ℂ) :
    ∫ δ, Complex.normSq (complexDitherQuantError Δ z δ) ∂(complexDitherMeasure Δ) =
      (κ ^ 2 / 3) * lam * (2 : ℝ) ^ (-b) := by
  have hpowPos : 0 < (2 : ℝ) ^ (b / 2) := Real.rpow_pos_of_pos two_pos _
  have hsqrtPos : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.mpr (half_pos hlam)
  have hΔPos : 0 < Δ := by
    rw [hΔ]
    exact div_pos (mul_pos (mul_pos two_pos hκ) hsqrtPos) hpowPos
  rw [integral_normSq_complexDitherQuantError hΔPos z, hΔ, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (half_pos hlam).le, ← Real.rpow_two ((2 : ℝ) ^ (b / 2)),
    ← Real.rpow_mul two_pos.le, show (b / 2) * 2 = b by ring, div_div,
    Real.rpow_neg two_pos.le b]
  field_simp
  ring

end ComplexDither

section Witnesses

/-- Non-vacuity witness: exact complex quantization variance `2 / 3` at `Δ = 2` and
`z = ⟨1 / 3, 2 / 3⟩`. -/
private theorem integral_normSq_complexDitherQuantError_witness :
    ∫ δ, Complex.normSq (complexDitherQuantError 2 ⟨1 / 3, 2 / 3⟩ δ)
      ∂(complexDitherMeasure 2) = 2 / 3 := by
  rw [integral_normSq_complexDitherQuantError two_pos]
  norm_num

/-- Sharpness counterexample: without dither (`δ = 0`), the complex quantization error
depends on the source value (`complexDitherQuantError 2 ⟨1 / 3, 0⟩ 0 ≠
complexDitherQuantError 2 ⟨2 / 3, 0⟩ 0`). -/
private theorem complexDitherQuantError_zero_ne_witness :
    complexDitherQuantError 2 ⟨1 / 3, 0⟩ 0 ≠ complexDitherQuantError 2 ⟨2 / 3, 0⟩ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [complexDitherQuantError_re, Complex.zero_re, ditherQuantError_zero_dither] at hre
  have h1 : midriseStaircase 2 (1 / 3 : ℝ) = 1 := by
    have hmem : (1 / 3 : ℝ) ∈ Set.Ico (((0 : ℤ) : ℝ) * 2) ((((0 : ℤ) : ℝ) + 1) * 2) := by
      norm_num
    simpa using midriseStaircase_eq_of_mem_Ico two_pos hmem
  have h2 : midriseStaircase 2 (2 / 3 : ℝ) = 1 := by
    have hmem : (2 / 3 : ℝ) ∈ Set.Ico (((0 : ℤ) : ℝ) * 2) ((((0 : ℤ) : ℝ) + 1) * 2) := by
      norm_num
    simpa using midriseStaircase_eq_of_mem_Ico two_pos hmem
  rw [h1, h2] at hre
  norm_num at hre

end Witnesses

end PaperLib.InformationTheory

end
