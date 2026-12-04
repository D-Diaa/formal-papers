module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Stable.Basic

import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Stable(1, ±1) and Cauchy Characteristic-Function Algebra and Closure Identities

This module records explicit characteristic-function formulas for the maximally skewed `α = 1`
stable laws `stableMeasure 1 1 1 0` and `stableMeasure 1 (-1) 1 0`, the standard Cauchy law
`cauchyMeasure 0 1`, and the product measure
`(stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0)`, together with the closure identities
for independent `(X, Y) ~ Stab(1, 1) ⊗ Stab(1, 1)`:

* `-X ~ Stab(1, -1)`;
* `(X, -Y) ~ Stab(1, 1) ⊗ Stab(1, -1)`;
* `(X + Y) / 2 - (2 / π) * log 2 ~ Stab(1, 1)`;
* `(X - Y) / 2 ~ Cauchy(0, 1)`;
* `cdf (law (max X Y)) t = (cdf (Stab(1, 1)) t) ^ 2`.

## Main declarations

* `TauCeti.Probability.charFun_stableMeasure_one_one`,
  `TauCeti.Probability.charFun_stableMeasure_one_neg_one`,
  `TauCeti.Probability.charFun_cauchyMeasure_zero_one`,
  `TauCeti.Probability.charFun_map_toLp_stableMeasure_one_one_prod_neg_one`,
  `TauCeti.Probability.integral_exp_prod_stableMeasure_one_one_neg_one`.
* `ProbabilityTheory.HasLaw.neg_stableMeasure_one_neg_one`,
  `ProbabilityTheory.HasLaw.prodMk_neg_stableMeasure_one_one_neg_one`,
  `ProbabilityTheory.HasLaw.average_sub_log_two_stableMeasure_one_one`,
  `ProbabilityTheory.HasLaw.half_sub_cauchyMeasure_zero_one`,
  `ProbabilityTheory.cdf_map_max_stableMeasure_one_one`.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- Exact characteristic function of `stableMeasure 1 1 1 0` for all `x : ℝ` (including `x = 0`):
`charFun (stableMeasure 1 1 1 0) x =`
`Complex.exp (-|x| * (1 + Complex.I * (2 / Real.pi) * Real.sign x * Real.log |x|))`. -/
theorem charFun_stableMeasure_one_one (x : ℝ) :
    charFun (stableMeasure 1 1 1 0) x =
      Complex.exp (-|x| * (1 + Complex.I * (2 / Real.pi) * Real.sign x * Real.log |x|)) := by
  rw [charFun_stableMeasure ⟨one_pos, one_le_two⟩ (by norm_num)]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, NNReal.coe_one, one_mul]
  congr 1
  by_cases hx : x = 0
  · subst hx; simp
  · rw [stableCharacteristicExponent_one 1 x]
    have hsign : |x| * Real.sign x = x := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [abs_of_neg h, Real.sign_of_neg h]; ring
      · rw [abs_of_pos h, Real.sign_of_pos h]; ring
    have h_eq : ((2 * (1 : ℝ) / Real.pi * x * Real.log |x| : ℝ) : ℂ) =
        ((|x| : ℝ) : ℂ) * (2 / (Real.pi : ℂ) * (Real.sign x : ℂ) * (Real.log |x| : ℂ)) := by
      push_cast
      have hsignC : ((|x| : ℝ) : ℂ) * (Real.sign x : ℂ) = (x : ℂ) := by
        rw [← Complex.ofReal_mul, hsign]
      calc (2 : ℂ) * 1 / (Real.pi : ℂ) * (x : ℂ) * (Real.log |x| : ℂ)
          = 2 / (Real.pi : ℂ) * (((|x| : ℝ) : ℂ) * (Real.sign x : ℂ)) * (Real.log |x| : ℂ) := by
            rw [hsignC]; ring
        _ = ((|x| : ℝ) : ℂ) * (2 / (Real.pi : ℂ) * (Real.sign x : ℂ) * (Real.log |x| : ℂ)) := by
            ring
    rw [h_eq]; ring

/-- Exact characteristic function of `stableMeasure 1 (-1) 1 0` for all `x : ℝ` (including
`x = 0`):
`charFun (stableMeasure 1 (-1) 1 0) x =`
`Complex.exp (-|x| * (1 - Complex.I * (2 / Real.pi) * Real.sign x * Real.log |x|))`. -/
theorem charFun_stableMeasure_one_neg_one (x : ℝ) :
    charFun (stableMeasure 1 (-1) 1 0) x =
      Complex.exp (-|x| * (1 - Complex.I * (2 / Real.pi) * Real.sign x * Real.log |x|)) := by
  rw [charFun_stableMeasure ⟨one_pos, one_le_two⟩ (by norm_num)]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, NNReal.coe_one, one_mul]
  congr 1
  by_cases hx : x = 0
  · subst hx; simp
  · rw [stableCharacteristicExponent_one (-1) x]
    have hsign : |x| * Real.sign x = x := by
      rcases lt_or_gt_of_ne hx with h | h
      · rw [abs_of_neg h, Real.sign_of_neg h]; ring
      · rw [abs_of_pos h, Real.sign_of_pos h]; ring
    have h_eq : ((2 * (-1 : ℝ) / Real.pi * x * Real.log |x| : ℝ) : ℂ) =
        -((|x| : ℝ) : ℂ) * (2 / (Real.pi : ℂ) * (Real.sign x : ℂ) * (Real.log |x| : ℂ)) := by
      push_cast
      have hsignC : ((|x| : ℝ) : ℂ) * (Real.sign x : ℂ) = (x : ℂ) := by
        rw [← Complex.ofReal_mul, hsign]
      calc (2 : ℂ) * (-1) / (Real.pi : ℂ) * (x : ℂ) * (Real.log |x| : ℂ)
          = -(2 / (Real.pi : ℂ) * (((|x| : ℝ) : ℂ) * (Real.sign x : ℂ)) * (Real.log |x| : ℂ)) := by
            rw [hsignC]; ring
        _ = -((|x| : ℝ) : ℂ) * (2 / (Real.pi : ℂ) * (Real.sign x : ℂ) * (Real.log |x| : ℂ)) := by
            ring
    rw [h_eq]; ring

/-- Exact characteristic function of the standard Cauchy law `cauchyMeasure 0 1`:
`charFun (cauchyMeasure 0 1) x = Complex.exp (-|x|)`. -/
theorem charFun_cauchyMeasure_zero_one (x : ℝ) :
    charFun (ProbabilityTheory.cauchyMeasure 0 1) x = Complex.exp (-|x|) := by
  rw [charFun_cauchyMeasure]; simp

/-- Characteristic function of the product measure
`(stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0)` in `WithLp 2 (ℝ × ℝ)`. -/
theorem charFun_map_toLp_stableMeasure_one_one_prod_neg_one (t : WithLp 2 (ℝ × ℝ)) :
    charFun (((stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0)).map (WithLp.toLp 2)) t =
      charFun (stableMeasure 1 1 1 0) (WithLp.ofLp t).1 *
        charFun (stableMeasure 1 (-1) 1 0) (WithLp.ofLp t).2 := by
  let _ := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩
    (by norm_num : |(1 : ℝ)| ≤ 1) 1 0
  let _ := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩
    (by norm_num : |(-1 : ℝ)| ≤ 1) 1 0
  exact charFun_prod t

/-- Bivariate Fourier integral of `(stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0)` on
`ℝ × ℝ`: `∫ p : ℝ × ℝ, exp (I * (x₁ * p.1 + x₂ * p.2))` equals
`charFun (stableMeasure 1 1 1 0) x₁ * charFun (stableMeasure 1 (-1) 1 0) x₂`. -/
theorem integral_exp_prod_stableMeasure_one_one_neg_one (x₁ x₂ : ℝ) :
    (∫ p : ℝ × ℝ,
        Complex.exp (Complex.I * ((x₁ : ℂ) * (p.1 : ℂ) + (x₂ : ℂ) * (p.2 : ℂ)))
        ∂((stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0))) =
      charFun (stableMeasure 1 1 1 0) x₁ * charFun (stableMeasure 1 (-1) 1 0) x₂ := by
  let _ := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩
    (by norm_num : |(1 : ℝ)| ≤ 1) 1 0
  let _ := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩
    (by norm_num : |(-1 : ℝ)| ≤ 1) 1 0
  have h_eq : (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((x₁ : ℂ) * (p.1 : ℂ) + (x₂ : ℂ) * (p.2 : ℂ)))) =
      fun p : ℝ × ℝ ↦
        Complex.exp ((x₁ : ℂ) * (p.1 : ℂ) * Complex.I) *
          Complex.exp ((x₂ : ℂ) * (p.2 : ℂ) * Complex.I) := by
    ext p; rw [← Complex.exp_add]; congr 1; ring
  rw [h_eq, MeasureTheory.integral_prod_mul
    (f := fun u : ℝ ↦ Complex.exp ((x₁ : ℂ) * (u : ℂ) * Complex.I))
    (g := fun v : ℝ ↦ Complex.exp ((x₂ : ℂ) * (v : ℂ) * Complex.I))]
  simp only [charFun_apply_real]

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

private lemma hasLaw_fst_of_prod {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] {P : Measure Ω} {μ : Measure 𝓧} {ν : Measure 𝓨}
    [IsProbabilityMeasure ν] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) : HasLaw X μ P where
  aemeasurable := measurable_fst.comp_aemeasurable hXY.aemeasurable
  map_eq := by
    have hmap := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY.aemeasurable
    change Measure.map (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) P = μ
    rw [← hmap, hXY.map_eq, Measure.map_fst_prod, measure_univ, one_smul]

private lemma hasLaw_snd_of_prod {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] {P : Measure Ω} {μ : Measure 𝓧} {ν : Measure 𝓨}
    [IsProbabilityMeasure μ] [SFinite ν] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) : HasLaw Y ν P where
  aemeasurable := measurable_snd.comp_aemeasurable hXY.aemeasurable
  map_eq := by
    have hmap := AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY.aemeasurable
    change Measure.map (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) P = ν
    rw [← hmap, hXY.map_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- If `(X, Y)` has law `(stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)`, then `-X` has law
`stableMeasure 1 (-1) 1 0`. -/
theorem HasLaw.neg_stableMeasure_one_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)) P) :
    HasLaw (fun ω ↦ -X ω) (stableMeasure 1 (-1) 1 0) P := by
  let _ := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩
    (by norm_num : |(1 : ℝ)| ≤ 1) 1 0
  simpa only [neg_zero] using hasLaw_neg_stableMeasure (hasLaw_fst_of_prod hXY)

private lemma hasLaw_indep_of_prod_stableMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)) P) :
    IsProbabilityMeasure (stableMeasure 1 1 1 0) ∧
      IsProbabilityMeasure P ∧
      HasLaw X (stableMeasure 1 1 1 0) P ∧
      HasLaw Y (stableMeasure 1 1 1 0) P ∧
      X ⟂ᵢ[P] Y := by
  let hS : IsProbabilityMeasure (stableMeasure 1 1 1 0) :=
    isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩ (by norm_num : |(1 : ℝ)| ≤ 1) 1 0
  let hP : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hX := hasLaw_fst_of_prod hXY
  have hY := hasLaw_snd_of_prod hXY
  exact ⟨hS, hP, hX, hY, (indepFun_iff_hasLaw_prodMk_prod hX hY).mpr hXY⟩

/-- If `(X, Y)` has law `(stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)`, then `(X, -Y)`
has law `(stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0)`. -/
theorem HasLaw.prodMk_neg_stableMeasure_one_one_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)) P) :
    HasLaw (fun ω ↦ (X ω, -Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 (-1) 1 0)) P := by
  obtain ⟨hS, hP, hX, hY, hind⟩ := hasLaw_indep_of_prod_stableMeasure hXY
  have hind_neg : X ⟂ᵢ[P] (fun ω ↦ -Y ω) := hind.comp measurable_id measurable_neg
  have hnegY : HasLaw (fun ω ↦ -Y ω) (stableMeasure 1 (-1) 1 0) P := by
    simpa only [neg_zero] using hasLaw_neg_stableMeasure hY
  exact (indepFun_iff_hasLaw_prodMk_prod hX hnegY).mp hind_neg

/-- If `(X, Y)` has law `(stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)`, then
`(X + Y) / 2 - (2 / Real.pi) * Real.log 2` has law `stableMeasure 1 1 1 0`. -/
theorem HasLaw.average_sub_log_two_stableMeasure_one_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)) P) :
    HasLaw (fun ω ↦ (X ω + Y ω) / 2 - (2 / Real.pi) * Real.log 2)
      (stableMeasure 1 1 1 0) P := by
  obtain ⟨hS, hP, hX, hY, hind⟩ := hasLaw_indep_of_prod_stableMeasure hXY
  have hm_eq : stableS1Location 1 1 (2 : ℝ≥0) ((4 / Real.pi) * Real.log 2) =
      stableS1Location 1 1 1 0 + stableS1Location 1 1 1 0 := by
    rw [stableS1Location_one, stableS1Location_one]
    simp only [NNReal.coe_ofNat, NNReal.coe_one, Real.log_one]; ring
  have hadd : HasLaw (X + Y) (stableMeasure 1 1 (2 : ℝ≥0) ((4 / Real.pi) * Real.log 2)) P :=
    hind.hasLaw_add_stableMeasure hX hY ⟨one_pos, one_le_two⟩ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hm_eq
  have haff := hasLaw_affine_stableMeasure (-(2 / Real.pi * Real.log 2)) (1 / 2)
    (Or.inl (by norm_num)) hadd
  have hskew : Real.sign (1 / 2 : ℝ) * 1 = 1 := by simp [Real.sign_of_pos]
  have hscale : ‖(1 / 2 : ℝ)‖₊ * (2 : ℝ≥0) = 1 := by ext; simp
  have hloc : -(2 / Real.pi * Real.log 2) + 1 / 2 * ((4 / Real.pi) * Real.log 2) = 0 := by ring
  rw [hskew, hscale, hloc] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; ring

/-- If `(X, Y)` has law `(stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)`, then
`(X - Y) / 2` has law `cauchyMeasure 0 1`. -/
theorem HasLaw.half_sub_cauchyMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)) P) :
    HasLaw (fun ω ↦ (X ω - Y ω) / 2) (cauchyMeasure 0 1) P := by
  obtain ⟨hS, hP, hX, hY, hind⟩ := hasLaw_indep_of_prod_stableMeasure hXY
  have hnegY : HasLaw (fun ω ↦ -Y ω) (stableMeasure 1 (-1) 1 0) P := by
    simpa only [neg_zero] using hasLaw_neg_stableMeasure hY
  have hind_neg : X ⟂ᵢ[P] (fun ω ↦ -Y ω) := hind.comp measurable_id measurable_neg
  have hm_eq : stableS1Location 1 0 (2 : ℝ≥0) 0 =
      stableS1Location 1 1 1 0 + stableS1Location 1 (-1) 1 0 := by
    simp [stableS1Location_one]
  have hsub : HasLaw (X + fun ω ↦ -Y ω) (stableMeasure 1 0 (2 : ℝ≥0) 0) P :=
    hind_neg.hasLaw_add_stableMeasure hX hnegY ⟨one_pos, one_le_two⟩ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hm_eq
  rw [stableMeasure_one_zero] at hsub
  have haff := hasLaw_affine_cauchyMeasure (a := 0) (b := 1 / 2) hsub
  have hscale : ‖(1 / 2 : ℝ)‖₊ * (2 : ℝ≥0) = 1 := by ext; simp
  have hloc : (0 : ℝ) + 1 / 2 * 0 = 0 := by ring
  rw [hscale, hloc] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; ring

/-- If `(X, Y)` has law `(stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)`, then the CDF of
`max X Y` at `t` equals `(cdf (stableMeasure 1 1 1 0) t) ^ 2`. -/
theorem cdf_map_max_stableMeasure_one_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      ((stableMeasure 1 1 1 0).prod (stableMeasure 1 1 1 0)) P) (t : ℝ) :
    cdf (P.map fun ω ↦ max (X ω) (Y ω)) t = cdf (stableMeasure 1 1 1 0) t ^ 2 := by
  obtain ⟨hS, hP, hX, hY, hind⟩ := hasLaw_indep_of_prod_stableMeasure hXY
  have hmax_meas : AEMeasurable (fun ω ↦ max (X ω) (Y ω)) P :=
    hX.aemeasurable.sup hY.aemeasurable
  have hinter : {ω | max (X ω) (Y ω) ≤ t} =
      (X ⁻¹' Set.Iic t) ∩ (Y ⁻¹' Set.Iic t) := by ext ω; simp [max_le_iff]
  have hP_inter : P ((X ⁻¹' Set.Iic t) ∩ (Y ⁻¹' Set.Iic t)) =
      P (X ⁻¹' Set.Iic t) * P (Y ⁻¹' Set.Iic t) :=
    hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic
  have hX_cdf : P.real (X ⁻¹' Set.Iic t) = cdf (stableMeasure 1 1 1 0) t := by
    have h1 := hX.measureReal_eq (p := fun x ↦ x ∈ Set.Iic t) measurableSet_Iic
    rw [cdf_eq_real]
    exact h1
  have hY_cdf : P.real (Y ⁻¹' Set.Iic t) = cdf (stableMeasure 1 1 1 0) t := by
    have h1 := hY.measureReal_eq (p := fun x ↦ x ∈ Set.Iic t) measurableSet_Iic
    rw [cdf_eq_real]
    exact h1
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hmax_meas measurableSet_Iic]
  have hpre : (fun ω ↦ max (X ω) (Y ω)) ⁻¹' Set.Iic t = {ω | max (X ω) (Y ω) ≤ t} := rfl
  rw [hpre, hinter, Measure.real, hP_inter, ENNReal.toReal_mul]
  change P.real (X ⁻¹' Set.Iic t) * P.real (Y ⁻¹' Set.Iic t) = cdf (stableMeasure 1 1 1 0) t ^ 2
  rw [hX_cdf, hY_cdf, sq]

end ProbabilityTheory
