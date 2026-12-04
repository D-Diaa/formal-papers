module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import PaperLib.Probability.Cdf.LevyDistance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maassen Representation and Boundary Support Criteria for Boolean Convolution

This module develops the Maassen map `ρ ↦ Φ(ρ)` assigning to each Borel probability measure `ρ`
on `ℝ` the unique Borel probability measure `μ = Φ(ρ)` whose reciprocal Cauchy transform satisfies
`F_μ(z) = z - G_ρ(z)` (equivalently `K_μ(z) = G_ρ(z)`) on the upper half-plane `ℂ⁺`, together
with:
1. Exact first and second moments `∫ x dμ = 0` and `∫ x^2 dμ = 1` for every `μ = Φ(ρ)`, and the
   canonical symmetric Bernoulli witness `Φ(δ_0) = symBernoulli`.
2. Conjugacy under normalized Boolean powers: `D_{1/√n} (Φ(ρ)^{⊎ n}) = Φ(D_{1/√n} ρ)`.
3. Elementary Stieltjes–Perron boundary vanishing and simple-pole atom extraction criteria
   (used to analyze atomic measures and spectral gaps in Boolean convolution).

## Main declarations

* `PaperLib.ProbabilityTheory.maassenMeasure`: the Maassen image `Φ(ρ)` characterized by
  `F_{Φ(ρ)}(z) = z - G_ρ(z)` on `ℂ⁺`.
* `PaperLib.ProbabilityTheory.recipCauchyTransform_maassenMeasure`,
  `PaperLib.ProbabilityTheory.eq_maassenMeasure_of_recipCauchyTransform`,
  `PaperLib.ProbabilityTheory.selfEnergy_maassenMeasure`: analytic characterizations of `Φ(ρ)`.
* `PaperLib.ProbabilityTheory.recipCauchyTransform_symBernoulli`,
  `PaperLib.ProbabilityTheory.maassenMeasure_dirac_zero`: explicit evaluation `F_b(z) = z - z⁻¹`
  and `Φ(δ_0) = symBernoulli`.
* `PaperLib.ProbabilityTheory.normalizedBooleanPow_maassenMeasure`: conjugacy
  `(booleanConvPow (maassenMeasure ρ) n).map ((1 / √n) * ·) =`
  `maassenMeasure (ρ.map ((1 / √n) * ·))`.
* `PaperLib.ProbabilityTheory.integrable_sq_maassenMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_maassenMeasure`,
  `PaperLib.ProbabilityTheory.integral_sq_maassenMeasure`: every `Φ(ρ)` has finite second moment
  with mean `0` and variance `1`.
* `PaperLib.ProbabilityTheory.measure_Icc_eq_zero_of_continuousOn_cauchyTransform_im_zero`:
  if `G_μ` extends continuously to `[a, b] × [0, d]` with zero imaginary part on `[a, b]`,
  then `μ([a, b]) = 0`.
* `PaperLib.ProbabilityTheory.measureReal_singleton_eq_inv_deriv_of_recipCauchyTransform_hasDerivAt`
  states that if `F_μ` extends to `F` with `F(ξ) = 0` and `HasDerivAt F d ξ` (`d > 0`), then
  `μ.real {ξ} = d⁻¹`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set ProbabilityTheory
open scoped Topology ENNReal Real

namespace PaperLib.ProbabilityTheory

/-! ### The Maassen measure `Φ(ρ)` -/

private lemma tendsto_cauchyTransform_div_mul_I (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Tendsto (fun y : ℝ ↦ cauchyTransform ρ ((y : ℂ) * I) / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hb := norm_cauchyTransform_le (μ := ρ) hz
  rw [probReal_univ, one_div] at hb
  have him_eq : ((y : ℂ) * I).im = y := by simp
  rw [him_eq] at hb
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos hy]
  calc ‖cauchyTransform ρ ((y : ℂ) * I)‖ / y ≤ y⁻¹ / y := by gcongr
    _ = (y ^ 2)⁻¹ := by field_simp [hy.ne']

private lemma existsUnique_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → recipCauchyTransform μ z = z - cauchyTransform ρ z := by
  have hρ0 : ρ ≠ 0 := IsProbabilityMeasure.ne_zero ρ
  refine existsUnique_isProbabilityMeasure_recipCauchyTransform_eq ?_ ?_ ?_
  · exact differentiableOn_id.sub differentiableOn_cauchyTransform
  · intro z hz
    have hneg := im_cauchyTransform_neg hρ0 hz
    rw [Complex.sub_im]
    linarith
  · have h1 : Tendsto (fun y : ℝ ↦ (1 : ℂ) - cauchyTransform ρ ((y : ℂ) * I) / ((y : ℂ) * I))
        atTop (𝓝 ((1 : ℂ) - 0)) := tendsto_const_nhds.sub (tendsto_cauchyTransform_div_mul_I ρ)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
    rw [sub_div, div_self hyI]

/-- The **Maassen measure** `Φ(ρ)` of a Borel probability measure `ρ` on `ℝ`: the unique
Borel probability measure `μ` with `F_μ(z) = z - G_ρ(z)` (equivalently `K_μ(z) = G_ρ(z)`)
on `ℂ⁺`. For non-probability measures, returns `Measure.dirac 0`. -/
def maassenMeasure (ρ : Measure ℝ) : Measure ℝ :=
  @dite _ (IsProbabilityMeasure ρ) (Classical.propDecidable _)
    (fun h ↦
      let _ := h
      Classical.choose (existsUnique_maassenMeasure ρ).exists)
    (fun _ ↦ Measure.dirac 0)

/-- `maassenMeasure ρ` is a probability measure whenever `ρ` is. -/
instance isProbabilityMeasure_maassenMeasure (ρ : Measure ℝ) [hρ : IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (maassenMeasure ρ) := by
  unfold maassenMeasure
  rw [dite_eq_left hρ]
  exact (Classical.choose_spec (existsUnique_maassenMeasure ρ).exists).1

/-- Analytic characterization of the Maassen measure: `F_{Φ(ρ)}(z) = z - G_ρ(z)` for `z ∈ ℂ⁺`. -/
theorem recipCauchyTransform_maassenMeasure (ρ : Measure ℝ) [hρ : IsProbabilityMeasure ρ]
    {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform (maassenMeasure ρ) z = z - cauchyTransform ρ z := by
  unfold maassenMeasure
  rw [dite_eq_left hρ]
  exact (Classical.choose_spec (existsUnique_maassenMeasure ρ).exists).2 z hz

/-- Equivalently, `K_{Φ(ρ)}(z) = G_ρ(z)` for `z ∈ ℂ⁺`. -/
theorem selfEnergy_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (maassenMeasure ρ) z = cauchyTransform ρ z := by
  rw [selfEnergy_def, recipCauchyTransform_maassenMeasure ρ hz]
  ring

/-- Uniqueness characterization of the Maassen map: any Borel probability measure `μ` whose
reciprocal Cauchy transform satisfies `F_μ(z) = z - G_ρ(z)` on `ℂ⁺` equals `maassenMeasure ρ`. -/
theorem eq_maassenMeasure_of_recipCauchyTransform {ρ μ : Measure ℝ}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (h : ∀ z : ℂ, 0 < z.im → recipCauchyTransform μ z = z - cauchyTransform ρ z) :
    μ = maassenMeasure ρ :=
  Measure.ext_of_recipCauchyTransform fun z hz ↦ by
    rw [h z hz, recipCauchyTransform_maassenMeasure ρ hz]

/-- Reciprocal Cauchy transform of the symmetric Bernoulli law `symBernoulli` on `ℂ⁺`:
`F_b(z) = z - z⁻¹`. -/
theorem recipCauchyTransform_symBernoulli {z : ℂ} (hz : 0 < z.im) :
    recipCauchyTransform symBernoulli z = z - z⁻¹ := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hzm1 : z - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.zero_im] at this
    linarith
  have hzp1 : z + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
    linarith
  have hG : cauchyTransform symBernoulli z = z / (z ^ 2 - 1) := by
    rw [cauchyTransform_eq_integral, integral_symBernoulli]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_neg, sub_neg_eq_add]
    have hsq : z ^ 2 - 1 ≠ 0 := by
      have : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
      rw [this]; exact mul_ne_zero hzm1 hzp1
    field_simp [hzm1, hzp1, hsq]
    ring
  rw [recipCauchyTransform_def, hG, inv_div]
  field_simp [hz_ne]

/-- Non-degenerate evaluation witness for `maassenMeasure`: the Maassen image of `δ_0` is the
symmetric Bernoulli law `symBernoulli = (1 / 2) δ_{-1} + (1 / 2) δ_1`. -/
@[simp]
theorem maassenMeasure_dirac_zero :
    maassenMeasure (Measure.dirac 0) = symBernoulli :=
  (eq_maassenMeasure_of_recipCauchyTransform fun z hz ↦ by
    simp [recipCauchyTransform_symBernoulli hz]).symm

/-- **Conjugacy of the Maassen map with normalized Boolean powers.**
For every probability measure `ρ` and every `n : ℕ` with `0 < n`,
`D_{1/√n} (Φ(ρ)^{⊎ n}) = Φ(D_{1/√n} ρ)`. -/
theorem normalizedBooleanPow_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {n : ℕ} (hn : 0 < n) :
    (booleanConvPow (maassenMeasure ρ) n).map (fun x : ℝ ↦ (Real.sqrt n)⁻¹ * x) =
      maassenMeasure (ρ.map (fun x : ℝ ↦ (Real.sqrt n)⁻¹ * x)) := by
  set c : ℝ := (Real.sqrt n)⁻¹
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hc_pos : 0 < c := inv_pos.2 hsqn_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have : IsProbabilityMeasure (ρ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure ((booleanConvPow (maassenMeasure ρ) n).map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  have hzc : 0 < (z / (c : ℂ)).im := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hc_pos) hz
  rw [recipCauchyTransform_map_mul _ hc_ne,
    recipCauchyTransform_booleanConvPow (maassenMeasure ρ) n hzc,
    recipCauchyTransform_maassenMeasure ρ hzc,
    recipCauchyTransform_maassenMeasure (ρ.map (fun x : ℝ ↦ c * x)) hz,
    cauchyTransform_map_mul ρ hc_ne]
  have hc2 : (c : ℂ) * (n : ℂ) = (c : ℂ)⁻¹ := by
    have hreal : c * (n : ℝ) = c⁻¹ := by
      dsimp only [c]
      rw [inv_inv, inv_mul_eq_iff_eq_mul₀ hsqn_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast hreal
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_ne
  calc (c : ℂ) * ((n : ℂ) * (z / (c : ℂ) - cauchyTransform ρ (z / (c : ℂ))) -
          ((n : ℂ) - 1) * (z / (c : ℂ)))
      = (c : ℂ) * (z / (c : ℂ)) - ((c : ℂ) * (n : ℂ)) * cauchyTransform ρ (z / (c : ℂ)) := by ring
    _ = z - (c : ℂ)⁻¹ * cauchyTransform ρ (z / (c : ℂ)) := by
        rw [mul_div_cancel₀ z hc', hc2]

/-! ### Exact first and second moments of `maassenMeasure ρ` -/

/-- For any probability measure `ρ`, `Φ(ρ)` has finite second moment (`Integrable (· ^ 2)`). -/
theorem integrable_sq_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Integrable (fun x : ℝ ↦ x ^ 2) (maassenMeasure ρ) := by
  set μ := maassenMeasure ρ
  have h_ident (y : ℝ) (hy : 0 < y) :
      ∫ x, (y ^ 2 * x ^ 2) / (x ^ 2 + y ^ 2) ∂μ =
        y ^ 2 * (1 - y * (-(cauchyTransform μ ((y : ℂ) * I)).im)) := by
    have h1 : -(cauchyTransform μ ((y : ℂ) * I)).im = ∫ x, y / (x ^ 2 + y ^ 2) ∂μ := by
      rw [im_cauchyTransform, neg_neg]
      congr 1; ext x
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Complex.mul_im, sub_zero, add_zero]
    rw [h1, ← integral_const_mul]
    have hmeas1 : Measurable (fun x : ℝ ↦ y * (y / (x ^ 2 + y ^ 2))) :=
      measurable_const.mul
        (measurable_const.div ((measurable_id.pow_const 2).add measurable_const))
    have hint1 : Integrable (fun x : ℝ ↦ y * (y / (x ^ 2 + y ^ 2))) μ := by
      refine Integrable.of_bound hmeas1.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [mul_div_assoc', ← sq, div_le_one (by positivity)]
      nlinarith [sq_nonneg x]
    have hsub : 1 - ∫ x, y * (y / (x ^ 2 + y ^ 2)) ∂μ =
        ∫ x, (1 - y * (y / (x ^ 2 + y ^ 2))) ∂μ := by
      rw [integral_sub (integrable_const 1) hint1, integral_const]
      simp [probReal_univ]
    rw [hsub, ← integral_const_mul]
    congr 1; ext x
    have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have h_rhs_le (y : ℝ) (hy : 0 < y) :
      y ^ 2 * (1 - y * (-(cauchyTransform μ ((y : ℂ) * I)).im)) ≤ 1 + 2 / y ^ 2 := by
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
    have hF : recipCauchyTransform μ ((y : ℂ) * I) =
        (y : ℂ) * I - cauchyTransform ρ ((y : ℂ) * I) :=
      recipCauchyTransform_maassenMeasure ρ hz
    set a : ℝ := (cauchyTransform ρ ((y : ℂ) * I)).re
    set b : ℝ := -(cauchyTransform ρ ((y : ℂ) * I)).im
    have hb_pos : 0 < b := by
      dsimp only [b]
      linarith [im_cauchyTransform_neg (IsProbabilityMeasure.ne_zero ρ) hz]
    have hG_norm : ‖cauchyTransform ρ ((y : ℂ) * I)‖ ≤ y⁻¹ := by
      simpa [probReal_univ, one_div] using norm_cauchyTransform_le (μ := ρ) hz
    have ha_sq : a ^ 2 ≤ y⁻¹ ^ 2 := by
      have hre : |a| ≤ ‖cauchyTransform ρ ((y : ℂ) * I)‖ := Complex.abs_re_le_norm _
      calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
        _ ≤ ‖cauchyTransform ρ ((y : ℂ) * I)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre 2
        _ ≤ y⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG_norm 2
    have hb_le : b ≤ y⁻¹ := by
      have him : |b| ≤ ‖cauchyTransform ρ ((y : ℂ) * I)‖ := by
        simpa only [b, abs_neg] using Complex.abs_im_le_norm (cauchyTransform ρ ((y : ℂ) * I))
      exact (le_abs_self b).trans (him.trans hG_norm)
    have hF_re : (recipCauchyTransform μ ((y : ℂ) * I)).re = -a := by
      rw [hF]; simp [a]
    have hF_im : (recipCauchyTransform μ ((y : ℂ) * I)).im = y + b := by
      rw [hF]; simp [b, sub_eq_add_neg]
    have hF_ns : Complex.normSq (recipCauchyTransform μ ((y : ℂ) * I)) = a ^ 2 + (y + b) ^ 2 := by
      rw [Complex.normSq_apply, hF_re, hF_im]; ring
    have hGμ_im : -(cauchyTransform μ ((y : ℂ) * I)).im = (y + b) / (a ^ 2 + (y + b) ^ 2) := by
      have hGinv : cauchyTransform μ ((y : ℂ) * I) = (recipCauchyTransform μ ((y : ℂ) * I))⁻¹ := by
        rw [recipCauchyTransform_def, inv_inv]
      rw [hGinv, Complex.inv_im, hF_im, hF_ns]
      ring
    rw [hGμ_im]
    have hden_pos : 0 < a ^ 2 + (y + b) ^ 2 := by positivity
    have hden_ge : y ^ 2 ≤ a ^ 2 + (y + b) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hstep : 1 - y * ((y + b) / (a ^ 2 + (y + b) ^ 2)) =
        (a ^ 2 + b * (y + b)) / (a ^ 2 + (y + b) ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    rw [hstep]
    have hnum_le : a ^ 2 + b * (y + b) ≤ 1 + 2 / y ^ 2 := by
      have h1 : b * y ≤ 1 := by
        calc b * y ≤ y⁻¹ * y := mul_le_mul_of_nonneg_right hb_le hy.le
          _ = 1 := inv_mul_cancel₀ hy.ne'
      have h2 : b ^ 2 ≤ y⁻¹ ^ 2 := pow_le_pow_left₀ hb_pos.le hb_le 2
      have h3 : y⁻¹ ^ 2 = 1 / y ^ 2 := by field_simp [hy.ne']
      have h4 : a ^ 2 ≤ 1 / y ^ 2 := h3 ▸ ha_sq
      have h5 : b ^ 2 ≤ 1 / y ^ 2 := h3 ▸ h2
      have h6 : 2 / y ^ 2 = 1 / y ^ 2 + 1 / y ^ 2 := by ring
      nlinarith
    calc y ^ 2 * ((a ^ 2 + b * (y + b)) / (a ^ 2 + (y + b) ^ 2))
        = (y ^ 2 / (a ^ 2 + (y + b) ^ 2)) * (a ^ 2 + b * (y + b)) := by ring
      _ ≤ 1 * (1 + 2 / y ^ 2) := by
          refine mul_le_mul ?_ hnum_le (by positivity) zero_le_one
          exact (div_le_one hden_pos).2 hden_ge
      _ = 1 + 2 / y ^ 2 := one_mul _
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal ((((n : ℝ) + 1) ^ 2 * x ^ 2) / (x ^ 2 + ((n : ℝ) + 1) ^ 2))
  have hf_meas (n : ℕ) : AEMeasurable (f n) μ := by dsimp only [f]; fun_prop
  have hf_mono : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x) := ae_of_all _ fun x m n hmn ↦ by
    dsimp only [f]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact pow_le_pow_left₀ hm.le this 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : ((n : ℝ) + 1) ^ 2 * x ^ 2 * (x ^ 2 + ((m : ℝ) + 1) ^ 2) -
        ((m : ℝ) + 1) ^ 2 * x ^ 2 * (x ^ 2 + ((n : ℝ) + 1) ^ 2) =
        x ^ 4 * (((n : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2) := by ring
    have hnn : 0 ≤ x ^ 4 * (((n : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hle)
    linarith
  have hf_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (ENNReal.ofReal (x ^ 2))) :=
    ae_of_all _ fun x ↦ by
      dsimp only [f]
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (x ^ 2 + ((n : ℝ) + 1) ^ 2))
          atTop (𝓝 (1 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (x ^ 2 / ((n : ℝ) + 1) ^ 2 + 1))
            atTop (𝓝 ((1 : ℝ) / (0 + 1))) := by
          refine tendsto_const_nhds.div ?_ (by norm_num)
          have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
            have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            exact tendsto_inv_atTop_zero.comp hsq
          simpa [div_eq_mul_inv] using
            ((tendsto_const_nhds (x := x ^ 2)).mul hinv).add tendsto_const_nhds
        simp only [zero_add, div_one] at h1
        refine h1.congr fun n ↦ ?_
        have hpos : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hpos]
      have hmul := hratio.mul_const (x ^ 2)
      rw [one_mul] at hmul
      exact hmul.congr fun n ↦ by ring
  have hmon := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tendsto
  have hle3 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤ ENNReal.ofReal 3 := by
    refine le_of_tendsto hmon (Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmeas_fn : Measurable (fun x : ℝ ↦
        (((n : ℝ) + 1) ^ 2 * x ^ 2) / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) :=
      (measurable_const.mul (measurable_id.pow_const 2)).div
        ((measurable_id.pow_const 2).add measurable_const)
    have hint_fn : Integrable (fun x : ℝ ↦
        (((n : ℝ) + 1) ^ 2 * x ^ 2) / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) μ := by
      refine Integrable.of_bound hmeas_fn.aestronglyMeasurable (((n : ℝ) + 1) ^ 2)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fn (ae_of_all _ fun x ↦ by positivity),
      h_ident ((n : ℝ) + 1) hn]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h_rhs_le ((n : ℝ) + 1) hn
    have h2 : 2 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    linarith
  have heq : ∫⁻ x, ‖x ^ 2‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg x)
  rw [heq]
  exact lt_of_le_of_lt hle3 ENNReal.ofReal_lt_top

/-- Every Maassen measure `Φ(ρ)` has integrable identity (`Integrable id (Φ(ρ))`). -/
theorem integrable_id_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Integrable (fun x : ℝ ↦ x) (maassenMeasure ρ) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_sq_maassenMeasure ρ)).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  change ‖x‖ ≤ (1 : ℝ) + x ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Every Maassen measure `Φ(ρ)` has mean zero (`∫ x, x ∂Φ(ρ) = 0`) and second moment one
(`∫ x, x ^ 2 ∂Φ(ρ) = 1`). -/
theorem integral_id_and_sq_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (∫ x, x ∂maassenMeasure ρ = 0) ∧ (∫ x, x ^ 2 ∂maassenMeasure ρ = 1) := by
  set μ := maassenMeasure ρ
  set m₁ : ℝ := ∫ x, x ∂μ
  set m₂ : ℝ := ∫ x, x ^ 2 ∂μ
  have h1 : Integrable (fun x : ℝ ↦ x ^ 1) μ := by simpa using integrable_id_maassenMeasure ρ
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_maassenMeasure ρ
  have hGρ_lim : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) * cauchyTransform ρ ((y : ℂ) * I))
      atTop (𝓝 (1 : ℂ)) := tendsto_mul_I_mul_cauchyTransform_one (μ := ρ)
  have hGρ_div : Tendsto (fun y : ℝ ↦ cauchyTransform ρ ((y : ℂ) * I) / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := tendsto_cauchyTransform_div_mul_I ρ
  have hkey : Tendsto (fun y : ℝ ↦
      ((y : ℂ) * I) ^ 3 * (resolventTransform μ ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹))
      atTop (𝓝 (-1 : ℂ)) := by
    have hquot : Tendsto (fun y : ℝ ↦
        -(((y : ℂ) * I) * cauchyTransform ρ ((y : ℂ) * I)) /
          (1 - cauchyTransform ρ ((y : ℂ) * I) / ((y : ℂ) * I)))
        atTop (𝓝 (-(1 : ℂ) / (1 - 0))) :=
      hGρ_lim.neg.div (tendsto_const_nhds.sub hGρ_div) (by norm_num)
    simp only [sub_zero, div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : 0 < ((y : ℂ) * I).im := by simpa using hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero hy0 I_ne_zero
    have hF := recipCauchyTransform_maassenMeasure ρ hz
    have hFne : (y : ℂ) * I - cauchyTransform ρ ((y : ℂ) * I) ≠ 0 := by
      intro h0
      have := im_cauchyTransform_neg (IsProbabilityMeasure.ne_zero ρ) hz
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.zero_im] at him
      linarith
    have hres : resolventTransform μ ((y : ℂ) * I) =
        -((y : ℂ) * I - cauchyTransform ρ ((y : ℂ) * I))⁻¹ := by
      have : cauchyTransform μ ((y : ℂ) * I) =
          ((y : ℂ) * I - cauchyTransform ρ ((y : ℂ) * I))⁻¹ := by
        rw [← hF, recipCauchyTransform_def, inv_inv]
      rw [cauchyTransform_def] at this
      linear_combination -this
    rw [hres]
    have h1sub : (1 : ℂ) - cauchyTransform ρ ((y : ℂ) * I) / ((y : ℂ) * I) =
        ((y : ℂ) * I - cauchyTransform ρ ((y : ℂ) * I)) / ((y : ℂ) * I) := by
      rw [sub_div, div_self hyI]
    rw [h1sub]
    field_simp [hyI, hFne]
    ring
  have hm1_eq : m₁ = 0 := by
    have h_exp1 := tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := μ) (r := 1) h1
    simp only [pow_one] at h_exp1
    have h_exp1' : Tendsto (fun y : ℝ ↦
        ((y : ℂ) * I) ^ 2 * (resolventTransform μ ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹))
        atTop (𝓝 (-((m₁ : ℂ)))) := by
      refine h_exp1.congr fun y ↦ ?_
      simp [probReal_univ]
    have hinv : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      have hy : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      have h := hy.mul_const I⁻¹
      rw [zero_mul] at h
      exact h.congr fun y ↦ by rw [mul_inv, mul_comm]
    have hzero : Tendsto (fun y : ℝ ↦
        ((y : ℂ) * I) ^ 2 * (resolventTransform μ ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹))
        atTop (𝓝 (0 : ℂ)) := by
      have hmul := hinv.mul hkey
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
      field_simp [hyI]
    have huniq : -((m₁ : ℂ)) = 0 := tendsto_nhds_unique h_exp1' hzero
    exact_mod_cast neg_eq_zero.1 huniq
  have hm2_eq : m₂ = 1 := by
    have h_exp2 := tendsto_mul_I_pow_mul_resolventTransform_add_sum (μ := μ) (r := 2) h2
    have h_exp2' : Tendsto (fun y : ℝ ↦
        ((y : ℂ) * I) ^ 3 * (resolventTransform μ ((y : ℂ) * I) + ((y : ℂ) * I)⁻¹))
        atTop (𝓝 (-((m₂ : ℂ)))) := by
      refine h_exp2.congr fun y ↦ ?_
      simp [Finset.sum_range_succ, probReal_univ, show ∫ x, x ∂μ = 0 from hm1_eq]
    have huniq : -((m₂ : ℂ)) = -1 := tendsto_nhds_unique h_exp2' hkey
    exact_mod_cast neg_inj.1 huniq
  exact ⟨hm1_eq, hm2_eq⟩

/-- Every Maassen measure `Φ(ρ)` has mean zero: `∫ x, x ∂Φ(ρ) = 0`. -/
theorem integral_id_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∫ x, x ∂maassenMeasure ρ = 0 :=
  (integral_id_and_sq_maassenMeasure ρ).1

/-- Every Maassen measure `Φ(ρ)` has second moment one: `∫ x, x ^ 2 ∂Φ(ρ) = 1`. -/
theorem integral_sq_maassenMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∫ x, x ^ 2 ∂maassenMeasure ρ = 1 :=
  (integral_id_and_sq_maassenMeasure ρ).2

/-! ### Stieltjes–Perron boundary vanishing and simple-pole atom extraction -/

/-- **Boundary vanishing criterion for the Cauchy transform.**
If `μ` is a finite measure on `ℝ` and `G : ℂ → ℂ` agrees with `cauchyTransform μ` on `ℂ⁺`,
is continuous on `[a, b] × [0, d]` (`a < b`, `0 < d`), and has `(G u).im = 0` for all
`u ∈ [a, b]`, then `μ (Icc a b) = 0`. -/
theorem measure_Icc_eq_zero_of_continuousOn_cauchyTransform_im_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] {G : ℂ → ℂ} {a b d : ℝ}
    (hab : a < b) (hd : 0 < d)
    (heq : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, G z = cauchyTransform μ z)
    (hcont : ContinuousOn (fun z ↦ (G z).im) (Icc a b ×ℂ Icc 0 d))
    (hzero : ∀ u ∈ Icc a b, (G (u : ℂ)).im = 0) :
    μ (Icc a b) = 0 := by
  have hatom (u : ℝ) (hu : u ∈ Icc a b) : μ.real {u} = 0 := by
    have hlim1 := tendsto_mul_im_resolventTransform (μ := μ) u
    have hlim2 : Tendsto (fun η : ℝ ↦ η * (-(G ((u : ℂ) + (η : ℂ) * I)).im))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have harg : Tendsto (fun η : ℝ ↦ ((u : ℂ) + (η : ℂ) * I))
          (𝓝[>] (0 : ℝ)) (𝓝[Icc a b ×ℂ Icc 0 d] (u : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds)
        · filter_upwards [Ioo_mem_nhdsGT hd] with η hη
          refine ⟨?_, ?_⟩
          · simpa using hu
          · simpa using ⟨hη.1.le, hη.2.le⟩
      have hu_mem : (u : ℂ) ∈ (Icc a b ×ℂ Icc 0 d : Set ℂ) :=
        ⟨by simpa using hu, by simp [hd.le]⟩
      have hG_im := ((hcont (u : ℂ) hu_mem).tendsto.comp harg).neg
      rw [hzero u hu, neg_zero] at hG_im
      have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul hG_im
    have hcongr : (fun η : ℝ ↦ η * (resolventTransform μ ((u : ℂ) + (η : ℂ) * I)).im) =ᶠ[𝓝[>] 0]
        fun η : ℝ ↦ η * (-(G ((u : ℂ) + (η : ℂ) * I)).im) := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hz : ((u : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hη
      rw [heq _ hz, cauchyTransform_def, Complex.neg_im, neg_neg]
    exact tendsto_nhds_unique hlim1 (hlim2.congr' hcongr.symm)
  have hIoo : μ.real (Ioo a b) = 0 := by
    have hinv := tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab
    rw [hatom a ⟨le_rfl, hab.le⟩, hatom b ⟨hab.le, le_rfl⟩] at hinv
    simp only [add_zero, zero_div] at hinv
    have hK : IsCompact ((Icc a b : Set ℝ) ×ℂ (Icc 0 d : Set ℝ)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have huc := hK.uniformContinuousOn_of_continuous hcont
    have hzero_int : Tendsto (fun η : ℝ ↦ π⁻¹ * ∫ x in a..b, (resolventTransform μ (x + η * I)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hba : 0 < b - a := sub_pos.2 hab
      set ε' : ℝ := ε * π / (2 * (b - a))
      have hε' : 0 < ε' := by positivity
      obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hd)] with η hη
      have hη_pos : 0 < η := hη.1
      have hη_lt_δ : η < δ := lt_of_lt_of_le hη.2 (min_le_left _ _)
      have hη_lt_d : η < d := lt_of_lt_of_le hη.2 (min_le_right _ _)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos)]
      have hbound : ∀ x ∈ uIoc a b,
          ‖(resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im‖ ≤ ε' := by
        intro x hx
        have hxIcc : x ∈ Icc a b := uIoc_subset_uIcc hx |> fun h ↦ by rwa [uIcc_of_le hab.le] at h
        have hz : ((x : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by
          simpa using hη_pos
        have hmem1 : ((x : ℂ) + (η : ℂ) * I) ∈ (Icc a b ×ℂ Icc 0 d : Set ℂ) :=
          ⟨by simpa using hxIcc, by simpa using ⟨hη_pos.le, hη_lt_d.le⟩⟩
        have hmem2 : (x : ℂ) ∈ (Icc a b ×ℂ Icc 0 d : Set ℂ) :=
          ⟨by simpa using hxIcc, by simp [hd.le]⟩
        have hdist : dist ((x : ℂ) + (η : ℂ) * I) (x : ℂ) < δ := by
          simpa [Complex.dist_eq, abs_of_pos hη_pos] using hη_lt_δ
        have hlt := hunif _ hmem1 _ hmem2 hdist
        simp only [Real.dist_eq, hzero x hxIcc, sub_zero] at hlt
        have heq_im : (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im =
            -(G ((x : ℂ) + (η : ℂ) * I)).im := by
          rw [heq _ hz, cauchyTransform_def, Complex.neg_im, neg_neg]
        rw [heq_im, Real.norm_eq_abs, abs_neg]
        exact hlt.le
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs, abs_of_pos hba] at hint_le
      calc π⁻¹ * |∫ x in a..b, (resolventTransform μ (x + η * I)).im|
          ≤ π⁻¹ * (ε' * (b - a)) := by gcongr
        _ = ε / 2 := by dsimp only [ε']; field_simp [Real.pi_pos.ne', hba.ne']
        _ < ε := half_lt_self hε
    exact tendsto_nhds_unique hinv hzero_int
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hsplit : μ.real (Icc a b) = μ.real (Ioo a b) + μ.real {a} + μ.real {b} := by
    rw [← Ico_union_right hab.le, ← Ioo_union_left hab,
      measureReal_union (by simp [hab.ne']) (measurableSet_singleton b),
      measureReal_union (by simp) (measurableSet_singleton a)]
  rw [hsplit, hIoo, hatom a ⟨le_rfl, hab.le⟩, hatom b ⟨hab.le, le_rfl⟩]
  ring

/-- **Simple-zero atom extraction for the reciprocal Cauchy transform.**
If `μ` is a finite measure on `ℝ`, `F : ℂ → ℂ` agrees with `recipCauchyTransform μ` on `ℂ⁺`,
`F(ξ) = 0`, and `F` has real derivative `d > 0` at `ξ : ℝ` (`HasDerivAt F (d : ℂ) (ξ : ℂ)`),
then `μ.real {ξ} = d⁻¹`. -/
theorem measureReal_singleton_eq_inv_deriv_of_recipCauchyTransform_hasDerivAt
    {μ : Measure ℝ} [IsFiniteMeasure μ] {F : ℂ → ℂ} {ξ d : ℝ} (hd : 0 < d)
    (heq : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F z = recipCauchyTransform μ z)
    (hF0 : F (ξ : ℂ) = 0) (hderiv : HasDerivAt F (d : ℂ) (ξ : ℂ)) :
    μ.real {ξ} = d⁻¹ := by
  have hlim1 := tendsto_mul_im_resolventTransform (μ := μ) ξ
  have hslope : Tendsto (fun η : ℝ ↦ (F ((ξ : ℂ) + (η : ℂ) * I) - F (ξ : ℂ)) / ((η : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (d : ℂ)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hderiv
    have harg : Tendsto (fun η : ℝ ↦ ((ξ : ℂ) + (η : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝[≠] (ξ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds)
      · filter_upwards [self_mem_nhdsWithin] with η hη
        intro heq_z
        have him : η = 0 := by
          have := congrArg Complex.im heq_z
          simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] using this
        exact hη.ne' him
    have hcomp := h1.comp harg
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  rw [hF0] at hslope
  have hinv := hslope.inv₀ (Complex.ofReal_ne_zero.2 hd.ne')
  have hre := (Complex.continuous_re.tendsto ((d : ℂ)⁻¹)).comp hinv
  have hd_re : ((d : ℂ)⁻¹).re = d⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hd_re] at hre
  have hcongr : (fun η : ℝ ↦ η * (resolventTransform μ ((ξ : ℂ) + (η : ℂ) * I)).im) =ᶠ[𝓝[>] 0]
      fun η : ℝ ↦ (((F ((ξ : ℂ) + (η : ℂ) * I) - 0) / ((η : ℂ) * I))⁻¹).re := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hz : ((ξ : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by simpa using hη
    rw [sub_zero, inv_div, heq _ hz, recipCauchyTransform_def, div_inv_eq_mul,
      cauchyTransform_def, mul_neg, Complex.neg_re, Complex.mul_re, Complex.mul_re,
      Complex.mul_im]
    simp
  exact tendsto_nhds_unique hlim1 (hre.congr' hcongr.symm)

end PaperLib.ProbabilityTheory

end
