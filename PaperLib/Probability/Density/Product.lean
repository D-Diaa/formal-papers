module

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.PDF

/-!
# Product Density of Independent Positive Random Variables

This module defines the multiplicative-convolution Lebesgue density `ProbabilityTheory.mulDensity`
and its real-valued counterpart `ProbabilityTheory.mulPDFReal` for independent positive real random
variables, and establishes the measure pushforward identity, Lebesgue integrability, probability
normalization, `MeasureTheory.HasPDF` / `MeasureTheory.pdf` formulas, strict positivity under
open-interval support, and a concrete `Exp(1) * Uniform(1, 2)` witness.

## Main declarations

* `ProbabilityTheory.mulDensity`, `ProbabilityTheory.mulDensity_def`,
  `ProbabilityTheory.mulDensity_apply`, `ProbabilityTheory.mulDensity_of_pos`,
  `ProbabilityTheory.mulDensity_of_nonpos`, `ProbabilityTheory.measurable_mulDensity`:
  extended-nonnegative product density and basic properties.
* `ProbabilityTheory.mulPDFReal`, `ProbabilityTheory.mulPDFReal_def`,
  `ProbabilityTheory.mulPDFReal_apply`, `ProbabilityTheory.mulPDFReal_of_pos`,
  `ProbabilityTheory.mulPDFReal_of_nonpos`, `ProbabilityTheory.mulPDFReal_nonneg`,
  `ProbabilityTheory.measurable_mulPDFReal`: real-valued product density and basic properties.
* `ProbabilityTheory.mulDensity_ofReal_eq_of_integrableOn`,
  `ProbabilityTheory.mulDensity_ofReal_eq`: identification of `mulDensity` on
  `ENNReal.ofReal`-lifted nonnegative densities with `ENNReal.ofReal ∘ mulPDFReal`.
* `ProbabilityTheory.map_mul_right_withDensity_Ioi`,
  `ProbabilityTheory.map_mul_withDensity_Ioi`: half-line scaling and product pushforward formulas.
* `ProbabilityTheory.map_mul_withDensity_ofReal`, `ProbabilityTheory.integrable_mulPDFReal`,
  `ProbabilityTheory.lintegral_ofReal_mulPDFReal_eq`,
  `ProbabilityTheory.lintegral_ofReal_mulPDFReal_eq_one`: pushforward measure identity,
  integrability, total-mass formula, and normalization for real densities on `(0, ∞)`.
* `ProbabilityTheory.IndepFun.hasPDF_mul_left`, `ProbabilityTheory.IndepFun.hasPDF_mul_right`,
  `ProbabilityTheory.hasPDF_mul_of_indepFun`, `ProbabilityTheory.pdf_mul_of_indepFun`,
  `ProbabilityTheory.hasLaw_mul_of_indepFun`, `ProbabilityTheory.pdf_mul_of_indepFun_ofReal`:
  `MeasureTheory.HasPDF`, `ProbabilityTheory.HasLaw`, and `MeasureTheory.pdf` for independent
  products.
* `ProbabilityTheory.mulPDFReal_eq_integral_Ioo`, `ProbabilityTheory.mulPDFReal_pos_of_pos`:
  bounded-interval restriction and strict positivity on `(0, ∞)`.
* `ProbabilityTheory.mulPDFReal_exp_uniform_nonneg`,
  `ProbabilityTheory.mulPDFReal_exp_uniform_eq`, `ProbabilityTheory.mulPDFReal_exp_uniform_pos`,
  `ProbabilityTheory.hasLaw_mul_exp_uniform`: concrete non-vacuity witness for
  `Exp(1) * Uniform(1, 2)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definitions and basic properties -/

/-- Extended-nonnegative product density of two densities `f, g : ℝ → ℝ≥0∞` supported on
`(0, ∞)`, defined by `z ↦ ∫⁻ w in Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w)` for `0 < z`
and `0` for `z ≤ 0`. -/
def mulDensity (f g : ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  if 0 < z then ∫⁻ w in Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w) ∂volume else 0

/-- Unapplied definitional unfolding of `ProbabilityTheory.mulDensity`. -/
theorem mulDensity_def (f g : ℝ → ℝ≥0∞) :
    mulDensity f g = fun z ↦
      if 0 < z then ∫⁻ w in Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w) ∂volume else 0 :=
  (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.mulDensity`. -/
@[simp]
theorem mulDensity_apply (f g : ℝ → ℝ≥0∞) (z : ℝ) :
    mulDensity f g z =
      if 0 < z then ∫⁻ w in Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w) ∂volume else 0 :=
  (rfl)

/-- On `(0, ∞)`, `ProbabilityTheory.mulDensity` evaluates to the integral over `Set.Ioi 0`. -/
theorem mulDensity_of_pos (f g : ℝ → ℝ≥0∞) {z : ℝ} (hz : 0 < z) :
    mulDensity f g z = ∫⁻ w in Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w) ∂volume := by
  rw [mulDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]

/-- On `(-∞, 0]`, `ProbabilityTheory.mulDensity` vanishes identically. -/
theorem mulDensity_of_nonpos (f g : ℝ → ℝ≥0∞) {z : ℝ} (hz : z ≤ 0) :
    mulDensity f g z = 0 := by
  rw [mulDensity_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hz h).elim]

/-- If `f, g : ℝ → ℝ≥0∞` are Borel measurable, then `ProbabilityTheory.mulDensity f g` is Borel
measurable. -/
@[fun_prop]
theorem measurable_mulDensity {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (mulDensity f g) := by
  have hprod : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.2⁻¹ * g p.2 * f (p.1 / p.2) :=
    ((measurable_snd.inv.ennreal_ofReal.mul (hg.comp measurable_snd)).mul
      (hf.comp (measurable_fst.div measurable_snd)))
  have hint : Measurable fun z : ℝ ↦
      ∫⁻ w in Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w) ∂volume :=
    hprod.lintegral_prod_right'
  simpa only [mulDensity_def] using hint.ite measurableSet_Ioi measurable_const

/-- Real-valued product density of two densities `f, g : ℝ → ℝ` supported on `(0, ∞)`, defined by
`z ↦ ∫ w in Set.Ioi 0, w⁻¹ * g w * f (z / w)` for `0 < z` and `0` for `z ≤ 0`. -/
def mulPDFReal (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  if 0 < z then ∫ w in Set.Ioi 0, w⁻¹ * g w * f (z / w) ∂volume else 0

/-- Unapplied definitional unfolding of `ProbabilityTheory.mulPDFReal`. -/
theorem mulPDFReal_def (f g : ℝ → ℝ) :
    mulPDFReal f g = fun z ↦
      if 0 < z then ∫ w in Set.Ioi 0, w⁻¹ * g w * f (z / w) ∂volume else 0 :=
  (rfl)

/-- Pointwise evaluation formula for `ProbabilityTheory.mulPDFReal`. -/
@[simp]
theorem mulPDFReal_apply (f g : ℝ → ℝ) (z : ℝ) :
    mulPDFReal f g z =
      if 0 < z then ∫ w in Set.Ioi 0, w⁻¹ * g w * f (z / w) ∂volume else 0 :=
  (rfl)

/-- On `(0, ∞)`, `ProbabilityTheory.mulPDFReal` evaluates to the Bochner integral over
`Set.Ioi 0`. -/
theorem mulPDFReal_of_pos (f g : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    mulPDFReal f g z = ∫ w in Set.Ioi 0, w⁻¹ * g w * f (z / w) ∂volume := by
  rw [mulPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]

/-- On `(-∞, 0]`, `ProbabilityTheory.mulPDFReal` vanishes identically. -/
theorem mulPDFReal_of_nonpos (f g : ℝ → ℝ) {z : ℝ} (hz : z ≤ 0) :
    mulPDFReal f g z = 0 := by
  rw [mulPDFReal_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hz h).elim]

/-- Whenever `f` and `g` are nonnegative on `(0, ∞)`, `ProbabilityTheory.mulPDFReal f g` is
everywhere nonnegative on `ℝ`. -/
theorem mulPDFReal_nonneg {f g : ℝ → ℝ} (hf : ∀ x > 0, 0 ≤ f x) (hg : ∀ w > 0, 0 ≤ g w)
    (z : ℝ) : 0 ≤ mulPDFReal f g z := by
  by_cases hz : 0 < z
  · rw [mulPDFReal_of_pos f g hz]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hw0.le) (hg w hw0)) (hf (z / w) (div_pos hz hw0))
  · rw [mulPDFReal_of_nonpos f g (not_lt.mp hz)]

/-- If `f, g : ℝ → ℝ` are Borel measurable, then `ProbabilityTheory.mulPDFReal f g` is Borel
measurable. -/
@[fun_prop]
theorem measurable_mulPDFReal {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (mulPDFReal f g) := by
  have hprod : StronglyMeasurable fun p : ℝ × ℝ ↦ p.2⁻¹ * g p.2 * f (p.1 / p.2) :=
    ((measurable_snd.inv.mul (hg.comp measurable_snd)).mul
      (hf.comp (measurable_fst.div measurable_snd))).stronglyMeasurable
  have hint : Measurable fun z : ℝ ↦
      ∫ w in Set.Ioi 0, w⁻¹ * g w * f (z / w) ∂volume :=
    hprod.integral_prod_right'.measurable
  simpa only [mulPDFReal_def] using hint.ite measurableSet_Ioi measurable_const

private lemma ofReal_mul_integrand_ae_eq (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg_nn : ∀ w > 0, 0 ≤ g w) (z : ℝ) :
    (fun w ↦ ENNReal.ofReal w⁻¹ * ENNReal.ofReal (g w) * ENNReal.ofReal (f (z / w)))
      =ᵐ[volume.restrict (Set.Ioi 0)]
      fun w ↦ ENNReal.ofReal (w⁻¹ * g w * f (z / w)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw0 : 0 < w := hw
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hw0.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hw0.le) (hg_nn w hw0))]

/-- When `f` and `g` are nonnegative on `(0, ∞)` and the product integrand at `z > 0` is
integrable on `(0, ∞)`, `ProbabilityTheory.mulDensity` agrees with
`ENNReal.ofReal (mulPDFReal f g z)`. -/
theorem mulDensity_ofReal_eq_of_integrableOn {f g : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hg_nn : ∀ w > 0, 0 ≤ g w) {z : ℝ}
    (hint : 0 < z → IntegrableOn (fun w ↦ w⁻¹ * g w * f (z / w)) (Set.Ioi 0) volume) :
    mulDensity (fun x ↦ ENNReal.ofReal (f x)) (fun w ↦ ENNReal.ofReal (g w)) z =
      ENNReal.ofReal (mulPDFReal f g z) := by
  by_cases hz : 0 < z
  · rw [mulDensity_of_pos _ _ hz, mulPDFReal_of_pos _ _ hz,
      lintegral_congr_ae (ofReal_mul_integrand_ae_eq f hg_nn z)]
    have hae : ∀ᵐ w ∂volume.restrict (Set.Ioi 0), 0 ≤ w⁻¹ * g w * f (z / w) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 < w := hw
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hw0.le) (hg_nn w hw0))
        (hf_nn (z / w) (div_pos hz hw0))
    exact (ofReal_integral_eq_lintegral_ofReal (hint hz) hae).symm
  · have hz' : z ≤ 0 := not_lt.mp hz
    rw [mulDensity_of_nonpos _ _ hz', mulPDFReal_of_nonpos _ _ hz', ENNReal.ofReal_zero]

/-- When `f` and `g` are Borel measurable, nonnegative on `(0, ∞)`, and `mulDensity` is finite at
`z`, `ProbabilityTheory.mulDensity` agrees with `ENNReal.ofReal (mulPDFReal f g z)`. -/
theorem mulDensity_ofReal_eq {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hg_nn : ∀ w > 0, 0 ≤ g w) {z : ℝ}
    (hfin : mulDensity (fun x ↦ ENNReal.ofReal (f x)) (fun w ↦ ENNReal.ofReal (g w)) z ≠ ⊤) :
    mulDensity (fun x ↦ ENNReal.ofReal (f x)) (fun w ↦ ENNReal.ofReal (g w)) z =
      ENNReal.ofReal (mulPDFReal f g z) := by
  refine mulDensity_ofReal_eq_of_integrableOn hf_nn hg_nn fun hz ↦ ?_
  have hmeas : AEStronglyMeasurable (fun w ↦ w⁻¹ * g w * f (z / w))
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.inv.mul hg).mul (hf.comp (measurable_const.div measurable_id)))
      |>.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hnorm : (fun w ↦ ‖w⁻¹ * g w * f (z / w)‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun w ↦ ENNReal.ofReal w⁻¹ * ENNReal.ofReal (g w) * ENNReal.ofReal (f (z / w)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    have hnn : 0 ≤ w⁻¹ * g w * f (z / w) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hw0.le) (hg_nn w hw0))
        (hf_nn (z / w) (div_pos hz hw0))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hw0.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hw0.le) (hg_nn w hw0))]
  rw [lintegral_congr_ae hnorm,
    ← mulDensity_of_pos (fun x ↦ ENNReal.ofReal (f x)) (fun w ↦ ENNReal.ofReal (g w)) hz]
  exact hfin.lt_top

/-! ### Measure pushforward identities on `(0, ∞)` and `ℝ` -/

/-- Pushing forward a Lebesgue density measure on `(0, ∞)` by positive right-multiplication
`x ↦ x * w` (`0 < w`) gives the Lebesgue density measure on `(0, ∞)` weighted by
`z ↦ ENNReal.ofReal w⁻¹ * f (z / w)`. -/
theorem map_mul_right_withDensity_Ioi (f : ℝ → ℝ≥0∞) {w : ℝ} (hw : 0 < w) :
    ((volume.restrict (Set.Ioi 0)).withDensity f).map (· * w) =
      (volume.restrict (Set.Ioi 0)).withDensity fun z ↦ ENNReal.ofReal w⁻¹ * f (z / w) := by
  let g : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal w⁻¹ * f (z / w)
  have himage : (· * w) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext z
    refine ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ mul_pos hx hw,
      fun hz ↦ ⟨z / w, div_pos hz hw, div_mul_cancel₀ z hw.ne'⟩⟩
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (· * w) w (Set.Ioi 0) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).mul_const w).hasDerivWithinAt
  have hinj : InjOn (· * w) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_right_cancel₀ hw.ne' h
  have hweight : (fun t ↦ ENNReal.ofReal |w| * g (t * w)) = f := by
    ext t
    dsimp only [g]
    rw [abs_of_pos hw, mul_div_cancel_right₀ t hw.ne', ← mul_assoc,
      ← ENNReal.ofReal_mul hw.le, mul_inv_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (φ := (· * w))
    (φ' := fun _ ↦ w) (f := g) measurableSet_Ioi hderiv hinj
  rwa [hweight, himage] at hmap

/-- Pushing forward the product of two half-line Lebesgue density measures
`(volume.restrict (Set.Ioi 0)).withDensity f` and `(volume.restrict (Set.Ioi 0)).withDensity g`
along `(x, w) ↦ x * w` gives `(volume.restrict (Set.Ioi 0)).withDensity (mulDensity f g)`. -/
theorem map_mul_withDensity_Ioi {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (((volume.restrict (Set.Ioi 0)).withDensity f).prod
        ((volume.restrict (Set.Ioi 0)).withDensity g)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      (volume.restrict (Set.Ioi 0)).withDensity (mulDensity f g) := by
  let μ := (volume.restrict (Set.Ioi 0)).withDensity f
  let ν := (volume.restrict (Set.Ioi 0)).withDensity g
  ext s hs
  rw [Measure.map_apply measurable_mul hs, Measure.prod_apply_symm (measurable_mul hs),
    withDensity_apply _ hs]
  have hmeas_slice : Measurable fun w : ℝ ↦
      μ ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
    measurable_measure_prodMk_right (measurable_mul hs)
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hmeas_slice]
  simp only [Pi.mul_apply]
  have hslice_ae : (fun w : ℝ ↦ g w *
      μ ((fun x ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)))
      =ᵐ[volume.restrict (Set.Ioi 0)]
      fun w : ℝ ↦ ∫⁻ z in s ∩ Set.Ioi 0, ENNReal.ofReal w⁻¹ * g w * f (z / w) ∂volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    have hpre : ((fun x : ℝ ↦ (x, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) =
        (· * w) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (measurable_mul_const w) hs,
      map_mul_right_withDensity_Ioi f hw0, withDensity_apply _ hs,
      Measure.restrict_restrict hs]
    have hfz : Measurable fun z : ℝ ↦ ENNReal.ofReal w⁻¹ * f (z / w) :=
      measurable_const.mul (hf.comp (measurable_id.div_const w))
    rw [← lintegral_const_mul (g w) hfz]
    refine lintegral_congr fun z ↦ ?_
    ring
  rw [lintegral_congr_ae hslice_ae]
  have hswap_meas : Measurable (Function.uncurry fun (w z : ℝ) ↦
      ENNReal.ofReal w⁻¹ * g w * f (z / w)) :=
    ((measurable_fst.inv.ennreal_ofReal.mul (hg.comp measurable_fst)).mul
      (hf.comp (measurable_snd.div measurable_fst)))
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable, Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun z hz ↦ ?_
  exact (mulDensity_of_pos f g hz.2).symm

private lemma withDensity_ofReal_eq_restrict_Ioi {f : ℝ → ℝ}
    (hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), f x = 0) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      (volume.restrict (Set.Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (f x) := by
  rw [← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae ?_
  have hzero : ∀ᵐ x ∂volume, x ∈ Set.Iic (0 : ℝ) → f x = 0 :=
    (ae_restrict_iff' measurableSet_Iic).mp hf_zero
  filter_upwards [hzero] with x hx
  by_cases hpos : 0 < x
  · simp [Set.mem_Ioi.mpr hpos]
  · simp [Set.mem_Ioi.not.mpr hpos, hx (not_lt.mp hpos)]

private lemma withDensity_ofReal_mulPDFReal_eq_restrict_Ioi (f g : ℝ → ℝ) :
    volume.withDensity (fun z ↦ ENNReal.ofReal (mulPDFReal f g z)) =
      (volume.restrict (Set.Ioi 0)).withDensity fun z ↦ ENNReal.ofReal (mulPDFReal f g z) := by
  rw [← withDensity_indicator measurableSet_Ioi]
  congr 1
  ext z
  by_cases hz : 0 < z
  · simp [Set.mem_Ioi.mpr hz]
  · simp [Set.mem_Ioi.not.mpr hz, hz]

private lemma lintegral_ofReal_Ioi_lt_top {f : ℝ → ℝ} (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (f x) ∂volume < ∞ := by
  have hnorm : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume.restrict (Set.Ioi 0)] fun x ↦ ‖f x‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x hx)]
  rw [lintegral_congr_ae hnorm]
  exact hf_int.2

private lemma lintegral_mulDensity_ofReal_eq_mul {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z, mulDensity (fun x ↦ ENNReal.ofReal (f x)) (fun w ↦ ENNReal.ofReal (g w)) z ∂volume =
      (∫⁻ x in Set.Ioi 0, ENNReal.ofReal (f x) ∂volume) *
        (∫⁻ w in Set.Ioi 0, ENNReal.ofReal (g w) ∂volume) := by
  let F := fun x : ℝ ↦ ENNReal.ofReal (f x)
  let G := fun w : ℝ ↦ ENNReal.ofReal (g w)
  have huniv := congrArg (fun m : Measure ℝ ↦ m Set.univ)
    (map_mul_withDensity_Ioi hf.ennreal_ofReal hg.ennreal_ofReal)
  rw [Measure.map_apply measurable_mul MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hind : ∫⁻ z, mulDensity F G z ∂volume =
      ∫⁻ z in Set.Ioi 0, mulDensity F G z ∂volume := by
    symm
    refine setLIntegral_eq_of_support_subset fun z hz ↦ ?_
    rw [Function.mem_support, ne_eq] at hz
    by_contra hnot
    exact hz (mulDensity_of_nonpos F G (not_lt.mp hnot))
  rw [hind, ← huniv]

private lemma ae_mulDensity_ofReal_eq {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hg_nn : ∀ w > 0, 0 ≤ g w)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume) :
    mulDensity (fun x ↦ ENNReal.ofReal (f x)) (fun w ↦ ENNReal.ofReal (g w))
      =ᵐ[volume] fun z ↦ ENNReal.ofReal (mulPDFReal f g z) := by
  have htot : ∫⁻ z, mulDensity (fun x ↦ ENNReal.ofReal (f x))
      (fun w ↦ ENNReal.ofReal (g w)) z ∂volume < ∞ := by
    rw [lintegral_mulDensity_ofReal_eq_mul hf hg]
    exact ENNReal.mul_lt_top (lintegral_ofReal_Ioi_lt_top hf_nn hf_int)
      (lintegral_ofReal_Ioi_lt_top hg_nn hg_int)
  have hae_fin : ∀ᵐ z ∂volume, mulDensity (fun x ↦ ENNReal.ofReal (f x))
      (fun w ↦ ENNReal.ofReal (g w)) z < ∞ :=
    ae_lt_top (measurable_mulDensity hf.ennreal_ofReal hg.ennreal_ofReal) htot.ne
  exact hae_fin.mono fun z hz ↦ mulDensity_ofReal_eq hf hg hf_nn hg_nn hz.ne

/-- Total `ℝ≥0∞` mass of `mulPDFReal f g` equals the product of the positive-half-line masses of
`f` and `g`, provided `f` and `g` are measurable, nonnegative on `(0, ∞)`, and integrable on
`(0, ∞)`. -/
theorem lintegral_ofReal_mulPDFReal_eq {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hg_nn : ∀ w > 0, 0 ≤ g w)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume) :
    ∫⁻ z, ENNReal.ofReal (mulPDFReal f g z) ∂volume =
      (∫⁻ x in Set.Ioi 0, ENNReal.ofReal (f x) ∂volume) *
        (∫⁻ w in Set.Ioi 0, ENNReal.ofReal (g w) ∂volume) := by
  rw [← lintegral_congr_ae (ae_mulDensity_ofReal_eq hf hg hf_nn hg_nn hf_int hg_int),
    lintegral_mulDensity_ofReal_eq_mul hf hg]

/-- If `f` and `g` are measurable, nonnegative on `(0, ∞)`, and integrable on `(0, ∞)`, then
`ProbabilityTheory.mulPDFReal f g` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mulPDFReal {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hg_nn : ∀ w > 0, 0 ≤ g w)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume) :
    Integrable (mulPDFReal f g) volume := by
  refine ⟨(measurable_mulPDFReal hf hg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hnorm : (fun z ↦ ‖mulPDFReal f g z‖ₑ) = fun z ↦ ENNReal.ofReal (mulPDFReal f g z) := by
    ext z
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mulPDFReal_nonneg hf_nn hg_nn z)]
  rw [hnorm, lintegral_ofReal_mulPDFReal_eq hf hg hf_nn hg_nn hf_int hg_int]
  exact ENNReal.mul_lt_top (lintegral_ofReal_Ioi_lt_top hf_nn hf_int)
    (lintegral_ofReal_Ioi_lt_top hg_nn hg_int)

/-- Pushforward measure identity for real-valued Lebesgue densities `f, g : ℝ → ℝ` supported on
`(0, ∞)`: the product measure pushforward under `(x, w) ↦ x * w` has density
`z ↦ ENNReal.ofReal (mulPDFReal f g z)`. -/
theorem map_mul_withDensity_ofReal {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), f x = 0)
    (hg_zero : ∀ᵐ w ∂volume.restrict (Set.Iic 0), g w = 0) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).prod
        (volume.withDensity fun w ↦ ENNReal.ofReal (g w))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity fun z ↦ ENNReal.ofReal (mulPDFReal f g z) := by
  rw [withDensity_ofReal_eq_restrict_Ioi hf_zero, withDensity_ofReal_eq_restrict_Ioi hg_zero,
    map_mul_withDensity_Ioi hf.ennreal_ofReal hg.ennreal_ofReal]
  have hae := ae_mulDensity_ofReal_eq hf hg (fun x _ ↦ hf_nn x) (fun w _ ↦ hg_nn w)
    hf_int.integrableOn hg_int.integrableOn
  rw [withDensity_congr_ae (ae_restrict_of_ae hae),
    ← withDensity_ofReal_mulPDFReal_eq_restrict_Ioi f g]

private lemma integrable_of_lintegral_ofReal_eq_one {f : ℝ → ℝ} (hf : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_one : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1) :
    Integrable f volume := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hn : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) :=
    funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]
  rw [hn, hf_one]
  exact ENNReal.one_lt_top

private lemma lintegral_Ioi_ofReal_eq_one {f : ℝ → ℝ}
    (hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), f x = 0)
    (hf_one : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (f x) ∂volume = 1 := by
  have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) (withDensity_ofReal_eq_restrict_Ioi hf_zero)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf_one] at h1
  exact h1.symm

/-- If `f` and `g` are measurable nonnegative probability densities vanishing Lebesgue-a.e. on
`(-∞, 0]` and each integrating to `1`, then `ENNReal.ofReal ∘ mulPDFReal f g` also integrates to
`1`. -/
theorem lintegral_ofReal_mulPDFReal_eq_one {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), f x = 0)
    (hg_zero : ∀ᵐ w ∂volume.restrict (Set.Iic 0), g w = 0)
    (hf_one : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1)
    (hg_one : ∫⁻ w, ENNReal.ofReal (g w) ∂volume = 1) :
    ∫⁻ z, ENNReal.ofReal (mulPDFReal f g z) ∂volume = 1 := by
  rw [lintegral_ofReal_mulPDFReal_eq hf hg (fun x _ ↦ hf_nn x) (fun w _ ↦ hg_nn w)
      (integrable_of_lintegral_ofReal_eq_one hf hf_nn hf_one).integrableOn
      (integrable_of_lintegral_ofReal_eq_one hg hg_nn hg_one).integrableOn,
    lintegral_Ioi_ofReal_eq_one hf_zero hf_one,
    lintegral_Ioi_ofReal_eq_one hg_zero hg_one, one_mul]

/-! ### Products of independent real random variables -/

/-- If `X` and `Y` are independent real-valued random variables on a finite measure space, `X`
admits a Lebesgue density, and `Y` is a.e. measurable and a.s. nonzero, then `X * Y` admits a
Lebesgue density. -/
theorem IndepFun.hasPDF_mul_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P) [HasPDF X P]
    (hY : AEMeasurable Y P) (hY_ne : ∀ᵐ ω ∂P, Y ω ≠ 0) :
    HasPDF (X * Y) P := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  rw [Real.hasPDF_iff_of_aemeasurable (hX.mul hY), hXY.map_mul_eq_map_mconv_map₀ hX hY,
    Measure.mconv]
  refine Measure.AbsolutelyContinuous.mk fun s hs hs_null ↦ ?_
  rw [Measure.map_apply measurable_mul hs, Measure.prod_apply_symm (measurable_mul hs)]
  have hY_map : ∀ᵐ y ∂(P.map Y), y ≠ 0 := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using
      (ae_map_iff hY (measurableSet_singleton (0 : ℝ)).compl).mpr hY_ne
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hY_map] with y hy
  simp only [Pi.zero_apply]
  have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) = (· * y) ⁻¹' s := rfl
  rw [hpre]
  have hac : P.map X ≪ volume := HasPDF.absolutelyContinuous
  refine hac ?_
  rw [← Measure.map_apply (measurable_mul_const y) hs, Real.map_volume_mul_right hy,
    smul_apply, smul_eq_mul, hs_null, mul_zero]

/-- If `X` and `Y` are independent real-valued random variables on a finite measure space, `Y`
admits a Lebesgue density, and `X` is a.e. measurable and a.s. nonzero, then `X * Y` admits a
Lebesgue density. -/
theorem IndepFun.hasPDF_mul_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P)
    (hX_ne : ∀ᵐ ω ∂P, X ω ≠ 0) [HasPDF Y P] :
    HasPDF (X * Y) P := by
  rw [mul_comm X Y]
  exact hXY.symm.hasPDF_mul_left hX hX_ne

/-- If `X` and `Y` are independent real-valued random variables on a finite measure space and both
admit Lebesgue densities, then `X * Y` admits a Lebesgue density. -/
theorem hasPDF_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P) [HasPDF X P] [HasPDF Y P] :
    HasPDF (X * Y) P := by
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have hY_ne : ∀ᵐ ω ∂P, Y ω ≠ 0 := by
    rw [ae_iff]
    have h0 : P {ω | ¬Y ω ≠ 0} = (P.map Y) {0} := by
      rw [Measure.map_apply_of_aemeasurable hY (measurableSet_singleton (0 : ℝ))]
      congr 1
      ext ω
      simp
    have hac : P.map Y ≪ volume := HasPDF.absolutelyContinuous
    rw [h0]
    exact hac (measure_singleton (0 : ℝ))
  exact hXY.hasPDF_mul_left hY hY_ne

private lemma map_eq_withDensity_restrict_Ioi_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} [HasPDF X P] (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    P.map X = (volume.restrict (Set.Ioi 0)).withDensity (pdf X P volume) := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hIic : (P.map X) (Set.Iic 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hX_pos)
    exact not_lt.mpr hω
  rw [map_eq_withDensity_pdf X P volume] at hIic ⊢
  have hzero := (withDensity_apply_eq_zero (measurable_pdf X P volume)).mp hIic
  rw [← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae ?_
  have hzero' : ∀ᵐ x ∂volume, x ∈ Set.Iic (0 : ℝ) → pdf X P volume x = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hzero
    simp only [not_imp] at hx
    exact ⟨hx.2, hx.1⟩
  filter_upwards [hzero'] with x hx
  by_cases hpos : 0 < x
  · simp [Set.mem_Ioi.mpr hpos]
  · simp [Set.mem_Ioi.not.mpr hpos, hx (not_lt.mp hpos)]

/-- For two independent almost-surely positive real-valued random variables `X` and `Y` with
Lebesgue densities, the Lebesgue density of `X * Y` is given almost everywhere by
`ProbabilityTheory.mulDensity (pdf X P volume) (pdf Y P volume)`. -/
theorem pdf_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P) [HasPDF X P] [HasPDF Y P]
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) :
    pdf (X * Y) P volume =ᵐ[volume] mulDensity (pdf X P volume) (pdf Y P volume) := by
  have : HasPDF (X * Y) P := hasPDF_mul_of_indepFun hXY
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hY : AEMeasurable Y P := HasPDF.aemeasurable Y P volume
  have hmap : P.map (X * Y) =
      volume.withDensity (mulDensity (pdf X P volume) (pdf Y P volume)) := by
    rw [hXY.map_mul_eq_map_mconv_map₀ hX hY, Measure.mconv,
      map_eq_withDensity_restrict_Ioi_of_ae_pos hX_pos,
      map_eq_withDensity_restrict_Ioi_of_ae_pos hY_pos,
      map_mul_withDensity_Ioi (measurable_pdf X P volume) (measurable_pdf Y P volume),
      ← withDensity_indicator measurableSet_Ioi]
    congr 1
    ext z
    by_cases hz : 0 < z
    · simp [Set.mem_Ioi.mpr hz]
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hz),
        mulDensity_of_nonpos _ _ (not_lt.mp hz)]
  exact (pdf.eq_of_map_eq_withDensity' (mulDensity (pdf X P volume) (pdf Y P volume))
    (measurable_mulDensity (measurable_pdf X P volume)
      (measurable_pdf Y P volume)).aemeasurable).mp hmap

/-- If `X` and `Y` are independent real-valued random variables with real-valued densities `f` and
`g` supported on `(0, ∞)`, then `X * Y` has law
`volume.withDensity (fun z ↦ ENNReal.ofReal (mulPDFReal f g z))`. -/
theorem hasLaw_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), f x = 0)
    (hg_zero : ∀ᵐ w ∂volume.restrict (Set.Iic 0), g w = 0)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hY : HasLaw Y (volume.withDensity fun w ↦ ENNReal.ofReal (g w)) P)
    (hXY : IndepFun X Y P) :
    HasLaw (X * Y) (volume.withDensity fun z ↦ ENNReal.ofReal (mulPDFReal f g z)) P := by
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hX.map_eq hf.aemeasurable
      (ae_of_all _ hf_nn)
  have hg_int : Integrable g volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hY.map_eq hg.aemeasurable
      (ae_of_all _ hg_nn)
  refine ⟨hX.aemeasurable.mul hY.aemeasurable, ?_⟩
  rw [hXY.map_mul_eq_map_mconv_map₀ hX.aemeasurable hY.aemeasurable, Measure.mconv,
    hX.map_eq, hY.map_eq]
  exact map_mul_withDensity_ofReal hf hg hf_nn hg_nn hf_int hg_int hf_zero hg_zero

/-- If `X` and `Y` are independent real-valued random variables with real-valued densities `f` and
`g` supported on `(0, ∞)`, then the Lebesgue density of `X * Y` agrees almost everywhere with
`z ↦ ENNReal.ofReal (mulPDFReal f g z)`. -/
theorem pdf_mul_of_indepFun_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), f x = 0)
    (hg_zero : ∀ᵐ w ∂volume.restrict (Set.Iic 0), g w = 0)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hY : HasLaw Y (volume.withDensity fun w ↦ ENNReal.ofReal (g w)) P)
    (hXY : IndepFun X Y P) :
    pdf (X * Y) P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (mulPDFReal f g z) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_mulPDFReal hf hg).ennreal_ofReal.aemeasurable
    (hasLaw_mul_of_indepFun hf hg hf_nn hg_nn hf_zero hg_zero hX hY hXY)

/-! ### Bounded-interval restriction and strict positivity -/

/-- When `0 ≤ a` and `g` vanishes on `(0, ∞) \ [a, b]`, `ProbabilityTheory.mulPDFReal f g z` for
`z > 0` reduces to the integral over `(a, b)`. -/
theorem mulPDFReal_eq_integral_Ioo {f g : ℝ → ℝ} {a b z : ℝ} (ha : 0 ≤ a)
    (hg_supp : ∀ w ∈ Set.Ioi 0, w ∉ Set.Icc a b → g w = 0) (hz : 0 < z) :
    mulPDFReal f g z = ∫ w in Set.Ioo a b, w⁻¹ * g w * f (z / w) ∂volume := by
  rw [mulPDFReal_of_pos f g hz, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ w ∂volume, w ≠ a ∧ w ≠ b :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne] with w hw
  by_cases hIoo : w ∈ Set.Ioo a b
  · have hIoi : w ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt ha hIoo.1
    rw [Set.indicator_of_mem hIoi, Set.indicator_of_mem hIoo]
  · rw [Set.indicator_of_notMem hIoo]
    by_cases hIoi : w ∈ Set.Ioi (0 : ℝ)
    · have hnot_Icc : w ∉ Set.Icc a b := fun hmem ↦
        hIoo ⟨lt_of_le_of_ne hmem.1 (Ne.symm hw.1), lt_of_le_of_ne hmem.2 hw.2⟩
      rw [Set.indicator_of_mem hIoi, hg_supp w hIoi hnot_Icc, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem hIoi]

/-- If `f` is strictly positive on `(0, ∞)`, `g` is nonnegative on `(0, ∞)` and strictly positive on
`(a, b) ⊆ (0, ∞)` with `a < b`, and the product integrand at `z > 0` is integrable on `(0, ∞)`,
then `0 < mulPDFReal f g z`. -/
theorem mulPDFReal_pos_of_pos {f g : ℝ → ℝ} {a b z : ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) (hab : a < b) (ha : 0 ≤ a)
    (hg_nn : ∀ w > 0, 0 ≤ g w) (hg_pos : ∀ w ∈ Set.Ioo a b, 0 < g w) (hz : 0 < z)
    (hint : IntegrableOn (fun w ↦ w⁻¹ * g w * f (z / w)) (Set.Ioi 0) volume) :
    0 < mulPDFReal f g z := by
  rw [mulPDFReal_of_pos f g hz]
  have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi 0)] fun w ↦ w⁻¹ * g w * f (z / w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hw0.le) (hg_nn w hw0))
      (hf_pos (z / w) (div_pos hz hw0)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nn hint]
  have hsub : Set.Ioo a b ⊆ Function.support (fun w ↦ w⁻¹ * g w * f (z / w)) ∩ Set.Ioi 0 := by
    intro w hw
    have hw0 : 0 < w := lt_of_le_of_lt ha hw.1
    refine ⟨Function.mem_support.mpr ?_, hw0⟩
    exact (mul_pos (mul_pos (inv_pos.mpr hw0) (hg_pos w hw)) (hf_pos (z / w) (div_pos hz hw0))).ne'
  have hvol : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact hvol.trans_le (measure_mono hsub)

/-! ### Non-vacuity witness: `Exp(1) * Uniform(1, 2)` -/

private lemma uniformPDFReal_one_two_nonneg (w : ℝ) :
    0 ≤ TauCeti.Probability.uniformPDFReal 1 2 w := by
  by_cases hw : w ∈ Set.Ioc (1 : ℝ) 2
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hw]
    norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hw]

/-- The product density
`mulPDFReal (exponentialPDFReal 1) (TauCeti.Probability.uniformPDFReal 1 2)` is everywhere
nonnegative on `ℝ`. -/
theorem mulPDFReal_exp_uniform_nonneg (z : ℝ) :
    0 ≤ mulPDFReal (exponentialPDFReal 1) (TauCeti.Probability.uniformPDFReal 1 2) z :=
  mulPDFReal_nonneg (fun x _ ↦ exponentialPDFReal_nonneg zero_lt_one x)
    (fun w _ ↦ uniformPDFReal_one_two_nonneg w) z

/-- For every `z > 0`,
`mulPDFReal (exponentialPDFReal 1) (TauCeti.Probability.uniformPDFReal 1 2) z` reduces to
`∫ w in Set.Ioo 1 2, w⁻¹ * Real.exp (-(z / w))`. -/
theorem mulPDFReal_exp_uniform_eq {z : ℝ} (hz : 0 < z) :
    mulPDFReal (exponentialPDFReal 1) (TauCeti.Probability.uniformPDFReal 1 2) z =
      ∫ w in Set.Ioo (1 : ℝ) 2, w⁻¹ * Real.exp (-(z / w)) ∂volume := by
  rw [mulPDFReal_eq_integral_Ioo (a := 1) (b := 2) zero_le_one (fun w _ hnot ↦ ?_) hz]
  · refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw_ioc : w ∈ Set.Ioc (1 : ℝ) 2 := ⟨hw.1, hw.2.le⟩
    have hzw : 0 ≤ z / w := (div_pos hz (lt_trans zero_lt_one hw.1)).le
    rw [TauCeti.Probability.uniformPDFReal_of_mem hw_ioc,
      exponentialPDFReal, gammaPDFReal]
    simp [hzw]
    norm_num
  · refine TauCeti.Probability.uniformPDFReal_of_notMem fun hmem ↦ hnot ⟨hmem.1.le, hmem.2⟩

private lemma integrableOn_exp_uniform {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun w ↦ w⁻¹ * TauCeti.Probability.uniformPDFReal 1 2 w *
      exponentialPDFReal 1 (z / w)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun w ↦ w⁻¹ * TauCeti.Probability.uniformPDFReal 1 2 w *
      exponentialPDFReal 1 (z / w)) (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.inv.mul TauCeti.Probability.measurable_uniformPDFReal).mul
      ((measurable_exponentialPDFReal 1).comp (measurable_const.div measurable_id)))
      |>.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ w : ℝ, w ∈ Set.Ioi (0 : ℝ) →
      ‖w⁻¹ * TauCeti.Probability.uniformPDFReal 1 2 w * exponentialPDFReal 1 (z / w)‖ₑ ≤
        (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := by
    intro w hw
    by_cases hmem : w ∈ Set.Ioc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hmem, TauCeti.Probability.uniformPDFReal_of_mem hmem]
      have hzw : 0 ≤ z / w := (div_pos hz (lt_trans zero_lt_one hmem.1)).le
      have hexp : exponentialPDFReal 1 (z / w) ≤ 1 := by
        rw [exponentialPDFReal, gammaPDFReal]
        simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
          hzw, ↓reduceIte, one_mul]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hzw)
      have hnonneg : 0 ≤ w⁻¹ * (2 - 1)⁻¹ * exponentialPDFReal 1 (z / w) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hw.le) (by norm_num))
          (exponentialPDFReal_nonneg zero_lt_one (z / w))
      have hprod : w⁻¹ * (2 - 1)⁻¹ ≤ 1 := by
        have hinv : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmem.1.le
        linarith
      have hle1 : w⁻¹ * (2 - 1)⁻¹ * exponentialPDFReal 1 (z / w) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hprod
          (exponentialPDFReal_nonneg zero_lt_one (z / w))).trans (by simpa using hexp)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg, ENNReal.ofReal_le_one]
      exact hle1
    · rw [Set.indicator_of_notMem hmem, TauCeti.Probability.uniformPDFReal_of_notMem hmem,
        mul_zero, zero_mul, eNorm_zero]
  calc
    ∫⁻ w in Set.Ioi 0,
        ‖w⁻¹ * TauCeti.Probability.uniformPDFReal 1 2 w * exponentialPDFReal 1 (z / w)‖ₑ ∂volume
        ≤ ∫⁻ w in Set.Ioi 0, (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hle)
    _ ≤ ∫⁻ w, (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂volume :=
          setLIntegral_le_lintegral _ _
    _ = volume (Set.Ioc (1 : ℝ) 2) := lintegral_indicator_one measurableSet_Ioc
    _ < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

/-- For every `z > 0`,
`mulPDFReal (exponentialPDFReal 1) (TauCeti.Probability.uniformPDFReal 1 2) z` is strictly
positive. -/
theorem mulPDFReal_exp_uniform_pos {z : ℝ} (hz : 0 < z) :
    0 < mulPDFReal (exponentialPDFReal 1) (TauCeti.Probability.uniformPDFReal 1 2) z := by
  refine mulPDFReal_pos_of_pos (a := 1) (b := 2)
    (fun x hx ↦ exponentialPDFReal_pos zero_lt_one hx) (by norm_num) zero_le_one
    (fun w _ ↦ uniformPDFReal_one_two_nonneg w) (fun w hw ↦ ?_) hz (integrableOn_exp_uniform hz)
  rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hw.1, hw.2.le⟩]
  norm_num

/-- Non-vacuity witness on `(expMeasure 1).prod (uniformMeasure 1 2)`: the coordinate
projections are independent, their product has law
`volume.withDensity (fun z ↦ ENNReal.ofReal (mulPDFReal (exponentialPDFReal 1)
(uniformPDFReal 1 2) z))`, `HasPDF`, and total probability mass `1`. -/
theorem hasLaw_mul_exp_uniform :
    let P := (expMeasure 1).prod (TauCeti.Probability.uniformMeasure 1 2)
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P ∧
      HasLaw (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (volume.withDensity fun z ↦
          ENNReal.ofReal (mulPDFReal (exponentialPDFReal 1)
            (TauCeti.Probability.uniformPDFReal 1 2) z)) P ∧
      HasPDF (fun p : ℝ × ℝ ↦ p.1 * p.2) P ∧
      ∫⁻ z, ENNReal.ofReal (mulPDFReal (exponentialPDFReal 1)
        (TauCeti.Probability.uniformPDFReal 1 2) z) ∂volume = 1 := by
  intro P
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure 1) P := measurePreserving_fst.hasLaw
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure 1 2) P :=
    measurePreserving_snd.hasLaw
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).2 HasLaw.id
  have hunif_eq : TauCeti.Probability.uniformMeasure 1 2 =
      volume.withDensity fun w ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 1 2 w) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1
    ext w
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal w
  have hf_nn : ∀ x, 0 ≤ exponentialPDFReal 1 x := exponentialPDFReal_nonneg zero_lt_one
  have hf_zero : ∀ᵐ x ∂volume.restrict (Set.Iic 0), exponentialPDFReal 1 x = 0 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    rw [exponentialPDFReal, gammaPDFReal]
    simp [not_le.mpr hx]
  have hg_zero : ∀ᵐ w ∂volume.restrict (Set.Iic 0),
      TauCeti.Probability.uniformPDFReal 1 2 w = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    exact TauCeti.Probability.uniformPDFReal_of_notMem fun hmem ↦
      not_lt.mpr (hw.trans zero_le_one) hmem.1
  have hX' : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) P := hfst
  have hY' : HasLaw (Prod.snd : ℝ × ℝ → ℝ)
      (volume.withDensity fun w ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 1 2 w)) P :=
    hunif_eq ▸ hsnd
  have hlaw : HasLaw (fun p : ℝ × ℝ ↦ p.1 * p.2)
      (volume.withDensity fun z ↦
        ENNReal.ofReal (mulPDFReal (exponentialPDFReal 1)
          (TauCeti.Probability.uniformPDFReal 1 2) z)) P :=
    hasLaw_mul_of_indepFun (measurable_exponentialPDFReal 1)
      TauCeti.Probability.measurable_uniformPDFReal hf_nn uniformPDFReal_one_two_nonneg
      hf_zero hg_zero hX' hY' hindep
  have hpdf : HasPDF (fun p : ℝ × ℝ ↦ p.1 * p.2) P :=
    TauCeti.Probability.hasPDF_of_hasLaw_withDensity
      (measurable_mulPDFReal (measurable_exponentialPDFReal 1)
        TauCeti.Probability.measurable_uniformPDFReal).ennreal_ofReal.aemeasurable hlaw
  have hg_one : ∫⁻ w, ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 1 2 w) ∂volume = 1 := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hunif_eq
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  have hone : ∫⁻ z, ENNReal.ofReal (mulPDFReal (exponentialPDFReal 1)
      (TauCeti.Probability.uniformPDFReal 1 2) z) ∂volume = 1 :=
    lintegral_ofReal_mulPDFReal_eq_one (measurable_exponentialPDFReal 1)
      TauCeti.Probability.measurable_uniformPDFReal hf_nn uniformPDFReal_one_two_nonneg
      hf_zero hg_zero (lintegral_exponentialPDF_eq_one zero_lt_one) hg_one
  exact ⟨hindep, hlaw, hpdf, hone⟩

end ProbabilityTheory
