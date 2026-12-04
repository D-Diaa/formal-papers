module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Distributions.Sums

/-!
# Uniform-Product Distributions and Exponential-of-Negative-Gamma Laws

This module develops the distribution theory of finite products of independent standard uniform
random variables `U i ∼ U(0, 1)`, together with the closely linked exponential-of-negative-Gamma
pushforwards `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))` for `0 < a` and `0 < r`.

At order `d = 0`, `uniformProdMeasure 0 = Measure.dirac 1`. At order `d = 1`,
`uniformProdMeasure 1 = TauCeti.Probability.uniformMeasure 0 1`. For `1 ≤ d`, taking negative
logarithms turns `∏ i, U i` into a `gammaMeasure d 1` sum of `d` independent `Exp(1)` variables,
so `uniformProdMeasure d = (gammaMeasure d 1).map (fun x ↦ Real.exp (-x))`, with Lebesgue density
`(-Real.log z) ^ (d - 1) / (d - 1)!` on `(0, 1)`, closed-form CDF
`z * ∑ j < d, (-Real.log z) ^ j / j!` on `(0, 1]`, and Poisson-tail duality.

## Main declarations

- Unit-interval symmetry & cube bridges: `uniformMeasure_zero_one_eq_restrict_{Ioc,Icc,Ioo}`,
  `ae_mem_Ioo_uniformMeasure_zero_one`, `map_one_sub_uniformMeasure_zero_one`,
  `HasLaw.one_sub_of_uniformMeasure_zero_one`, `pi_uniformMeasure_zero_one_eq_restrict_{Icc,Ioo}`,
  `map_one_sub_pi_uniformMeasure_zero_one`, `ae_mem_Ioo_pi_uniformMeasure_zero_one`.
- Log–exponential duality: `map_neg_log_uniformMeasure_zero_one`,
  `map_neg_log_div_uniformMeasure_zero_one`, `map_exp_neg_expMeasure_one`,
  `map_exp_neg_mul_expMeasure`, `HasLaw.{neg_log,neg_log_div}_of_uniformMeasure_zero_one`,
  `HasLaw.exp_neg_of_expMeasure_one`, `map_neg_log_pi_uniformMeasure_zero_one`,
  `map_exp_neg_pi_expMeasure_one`, `map_neg_log_prod_pi_uniformMeasure_zero_one`,
  `iIndepFun.hasLaw_neg_log_prod_uniformMeasure_zero_one`.
- Exponential-of-negative-Gamma laws (`0 < a`, `0 < r`):
  `ae_mem_Ioo_map_exp_neg_gammaMeasure`, `nullSingletonClass_map_exp_neg_gammaMeasure`,
  `map_exp_neg_gammaMeasure_eq_withDensity`, `cdf_map_exp_neg_gammaMeasure`,
  `support_map_exp_neg_gammaMeasure`, `{integrable,integral}_rpow_map_exp_neg_gammaMeasure{,_iff}`,
  `map_neg_log_map_exp_neg_gammaMeasure`,
  `{integrable,integral}_neg_log_rpow_map_exp_neg_gammaMeasure{,_iff}`.
- Uniform-product laws, densities & convolution: `uniformProdMeasure{,_def,_zero,_one}`,
  `uniformProdPDFReal{,_def}`, `uniformProdPDF{,_eq_ofReal}`, `map_prod_pi_uniformMeasure_zero_one`,
  `uniformProdMeasure_eq_{map_exp_neg_gammaMeasure,withDensity,withDensity_restrict_Ioo}`,
  `support_uniformProdMeasure{,_zero}`, `hasPDF_of_hasLaw_uniformProdMeasure`,
  `pdf_eq_uniformProdPDF_of_hasLaw_uniformProdMeasure`, `rnDeriv_uniformProdMeasure`,
  `uniformProdMeasure_{mconv_uniformProdMeasure,succ}`, `IndepFun.hasLaw_mul_uniformProdMeasure`,
  `iIndepFun.hasLaw_{finset_prod,prod,prod_one_sub}_uniformMeasure_zero_one`.
- CDF, antiderivatives, cube reduction & moments: `cdf_uniformProdMeasure_{eq,of_mem_Ioc}`,
  `cdf_uniformProdMeasure_eq_{one_sub_regularizedGamma,poissonMeasure_Iic}`,
  `measureReal_Ioi_uniformProdMeasure_eq_poissonMeasure`, `continuous_cdf_uniformProdMeasure`,
  `intervalIntegrable_neg_log_pow_zero`,
  `integral_neg_log_pow{_div_factorial,_div_factorial_one,_one}`,
  `integrable_uniformProdMeasure_iff`, `integral_uniformProdMeasure_eq{,_intervalIntegral}`,
  `{lintegral,integrable,integral}_comp_prod_pi_uniformMeasure{,_iff}`,
  `setIntegral_Icc_{comp_prod,comp_prod_one_sub,prod_comp_prod,prod_comp_prod_one_sub}`,
  `iIndepFun.integral_comp_prod_uniformMeasure_zero_one`,
  `{integrable,integral}_rpow_uniformProdMeasure{,_iff}`, `variance_id_uniformProdMeasure`,
  `{integrable,integral}_neg_log_rpow_uniformProdMeasure{,_iff}`,
  `integral_one_sub_pow_uniformProdMeasure`, `setIntegral_Icc_one_sub_prod_one_sub_pow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Unit-Interval Symmetry and Cube Bridges -/

section UnitIntervalSymmetry

/-- `TauCeti.Probability.uniformMeasure 0 1` equals Lebesgue measure restricted to `Set.Ioc 0 1`. -/
theorem uniformMeasure_zero_one_eq_restrict_Ioc :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioc 0 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- `TauCeti.Probability.uniformMeasure 0 1` equals Lebesgue measure restricted to `Set.Icc 0 1`. -/
theorem uniformMeasure_zero_one_eq_restrict_Icc :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Icc 0 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioc]; exact Measure.restrict_congr_set Ioc_ae_eq_Icc

/-- `TauCeti.Probability.uniformMeasure 0 1` equals Lebesgue measure restricted to `Set.Ioo 0 1`. -/
theorem uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo 0 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioc]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

/-- A standard uniform variable lies in the open unit interval `Set.Ioo 0 1` almost everywhere. -/
theorem ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact ae_restrict_mem measurableSet_Ioo

/-- The reflection `x ↦ 1 - x` preserves `TauCeti.Probability.uniformMeasure 0 1`. -/
@[simp]
theorem map_one_sub_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf; ext x
  rw [Measure.cdf_map _ _ hm.aemeasurable, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  by_cases h0 : x ≤ 0
  · rw [ite_eq_left h0]
    have hzero : (fun t : ℝ ↦ 1 - t) ⁻¹' Iic x =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with t ht
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [ht.2]
    rw [measureReal_congr hzero, measureReal_empty]
  · push Not at h0; rw [ite_eq_right (not_le.mpr h0)]
    by_cases h1 : 1 ≤ x
    · rw [ite_eq_left h1]
      have hfull : (fun t : ℝ ↦ 1 - t) ⁻¹' Iic x =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
          Set.univ := by
        filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with t ht
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; linarith [ht.1]
      rw [measureReal_congr hfull, probReal_univ]
    · push Not at h1; rw [ite_eq_right (not_le.mpr h1)]
      have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Iic x = Ici (1 - x) := by
        ext t; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
      rw [hpre, Measure.real,
        TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith : 0 ≤ 1 - x),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - (1 - x)) / (1 - 0))]
      ring

/-- If `U` is standard uniform on `[0, 1]`, so is `1 - U`. -/
theorem HasLaw.one_sub_of_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ 1 - U ω) (TauCeti.Probability.uniformMeasure 0 1) P :=
  (HasLaw.mk (by fun_prop) map_one_sub_uniformMeasure_zero_one).fun_comp hU

section CubeBridges

variable {ι : Type*} [Fintype ι]

/-- The product of `ι` copies of `uniformMeasure 0 1` equals Lebesgue measure on `ι → ℝ`
restricted to the closed unit cube `Set.Icc (0 : ι → ℝ) 1`. -/
theorem pi_uniformMeasure_zero_one_eq_restrict_Icc :
    Measure.pi (fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) =
      (volume : Measure (ι → ℝ)).restrict (Icc (0 : ι → ℝ) 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Icc, ← Measure.restrict_pi_pi, pi_univ_Icc]; rfl

/-- The product of `ι` copies of `uniformMeasure 0 1` equals Lebesgue measure on `ι → ℝ`
restricted to the open unit cube `Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1`. -/
theorem pi_uniformMeasure_zero_one_eq_restrict_Ioo :
    Measure.pi (fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) =
      (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo, ← Measure.restrict_pi_pi]; rfl

/-- Coordinatewise reflection `u i ↦ 1 - u i` preserves the product of standard uniform laws. -/
theorem map_one_sub_pi_uniformMeasure_zero_one :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u (i : ι) ↦ 1 - u i) =
      Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1 := by
  rw [Measure.pi_map_pi (f := fun _ x ↦ 1 - x) (fun _ ↦ by fun_prop)]
  exact congrArg Measure.pi (funext fun _ ↦ map_one_sub_uniformMeasure_zero_one)

/-- Almost every point under the product of standard uniform laws has every coordinate in
`Set.Ioo 0 1`. -/
theorem ae_mem_Ioo_pi_uniformMeasure_zero_one :
    ∀ᵐ u ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : ι, u i ∈ Ioo (0 : ℝ) 1 := by
  rw [pi_uniformMeasure_zero_one_eq_restrict_Ioo]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with u hu
  exact fun i ↦ hu i (mem_univ i)

end CubeBridges

end UnitIntervalSymmetry

/-! ### 2. Log–Exponential Duality -/

section LogExpDuality

/-- Taking `-Real.log` of a standard uniform law yields the unit exponential law `expMeasure 1`. -/
@[simp]
theorem map_neg_log_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ -Real.log u) = expMeasure 1 := by
  have hm : Measurable (fun u : ℝ ↦ -Real.log u) := by fun_prop
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ -Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  apply Measure.eq_of_cdf; ext t
  rw [Measure.cdf_map _ _ hm.aemeasurable, cdf_expMeasure_eq one_pos]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, one_mul]
    have hpre : (fun u : ℝ ↦ -Real.log u) ⁻¹' Iic t =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        Ici (Real.exp (-t)) := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      simp only [mem_preimage, mem_Iic, mem_Ici, neg_le]
      exact ⟨fun h ↦ (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hu.1),
        fun h ↦ by rw [← Real.exp_log hu.1] at h; exact Real.exp_le_exp.mp h⟩
    rw [measureReal_congr hpre, Measure.real,
      TauCeti.Probability.uniformMeasure_Ici zero_lt_one (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by rw [sub_zero, div_one, sub_nonneg, Real.exp_le_one_iff]; linarith)]
    ring
  · rw [ite_eq_right ht]
    have hzero : (fun u : ℝ ↦ -Real.log u) ⁻¹' Iic t =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [Real.log_neg hu.1 hu.2]
    rw [measureReal_congr hzero, measureReal_empty]

/-- Scaling `-Real.log u` by `r⁻¹` turns `uniformMeasure 0 1` into `expMeasure r` for `0 < r`. -/
theorem map_neg_log_div_uniformMeasure_zero_one {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ -Real.log u / r) = expMeasure r := by
  have hcomp : (fun u : ℝ ↦ -Real.log u / r) =
      (fun x : ℝ ↦ r⁻¹ * x) ∘ (fun u : ℝ ↦ -Real.log u) := by
    ext u; simp [div_eq_inv_mul, mul_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_neg_log_uniformMeasure_zero_one,
    expMeasure, expMeasure, TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hr),
    div_inv_eq_mul, one_mul]

/-- Pushing `expMeasure 1` forward by `x ↦ Real.exp (-x)` gives `uniformMeasure 0 1`. -/
@[simp]
theorem map_exp_neg_expMeasure_one :
    (expMeasure 1).map (fun x : ℝ ↦ Real.exp (-x)) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [← map_neg_log_uniformMeasure_zero_one, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
  simp [Real.exp_log hu.1]

/-- Pushing `expMeasure r` (`0 < r`) forward by `x ↦ Real.exp (-(r * x))` gives
`uniformMeasure 0 1`. -/
theorem map_exp_neg_mul_expMeasure {r : ℝ} (hr : 0 < r) :
    (expMeasure r).map (fun x : ℝ ↦ Real.exp (-(r * x))) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hscale : (expMeasure r).map (fun x : ℝ ↦ r * x) = expMeasure 1 := by
    rw [expMeasure, expMeasure, TauCeti.Probability.gammaMeasure_map_const_mul hr, div_self hr.ne']
  have hcomp : (fun x : ℝ ↦ Real.exp (-(r * x))) = (fun y : ℝ ↦ Real.exp (-y)) ∘ (r * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hscale, map_exp_neg_expMeasure_one]

/-- If `U ∼ U(0, 1)`, then `-Real.log U ∼ Exp(1)`. -/
theorem HasLaw.neg_log_of_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -Real.log (U ω)) (expMeasure 1) P :=
  (HasLaw.mk (by fun_prop) map_neg_log_uniformMeasure_zero_one).fun_comp hU

/-- If `U ∼ U(0, 1)` and `0 < r`, then `-Real.log U / r ∼ Exp(r)`. -/
theorem HasLaw.neg_log_div_of_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -Real.log (U ω) / r) (expMeasure r) P :=
  (HasLaw.mk (by fun_prop) (map_neg_log_div_uniformMeasure_zero_one hr)).fun_comp hU

/-- If `E ∼ Exp(1)`, then `Real.exp (-E) ∼ U(0, 1)`. -/
theorem HasLaw.exp_neg_of_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ℝ} (hE : HasLaw E (expMeasure 1) P) :
    HasLaw (fun ω ↦ Real.exp (-E ω)) (TauCeti.Probability.uniformMeasure 0 1) P :=
  (HasLaw.mk (by fun_prop) map_exp_neg_expMeasure_one).fun_comp hE

section ProductLogExp

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise `-Real.log` pushes the product of standard uniform laws to the product of unit
exponential laws. -/
theorem map_neg_log_pi_uniformMeasure_zero_one :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u (i : ι) ↦ -Real.log (u i)) =
      Measure.pi fun _ : ι ↦ expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [Measure.pi_map_pi (f := fun _ u ↦ -Real.log u) (fun _ ↦ by fun_prop)]
  exact congrArg Measure.pi (funext fun _ ↦ map_neg_log_uniformMeasure_zero_one)

/-- Coordinatewise `Real.exp (- ·)` pushes the product of unit exponential laws to the product of
standard uniform laws. -/
theorem map_exp_neg_pi_expMeasure_one :
    (Measure.pi fun _ : ι ↦ expMeasure 1).map (fun x (i : ι) ↦ Real.exp (-x i)) =
      Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [Measure.pi_map_pi (f := fun _ x ↦ Real.exp (-x)) (fun _ ↦ by fun_prop)]
  exact congrArg Measure.pi (funext fun _ ↦ map_exp_neg_expMeasure_one)

/-- On a nonempty finite index type, `-Real.log (∏ i, u i)` under the product of standard uniform
laws has the Erlang law `gammaMeasure (Fintype.card ι) 1`. -/
theorem map_neg_log_prod_pi_uniformMeasure_zero_one [Nonempty ι] :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun u : ι → ℝ ↦ -Real.log (∏ i : ι, u i)) =
      gammaMeasure (Fintype.card ι) 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hae : (fun u : ι → ℝ ↦ -Real.log (∏ i : ι, u i)) =ᵐ[
      Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1]
      (fun x : ι → ℝ ↦ ∑ i : ι, x i) ∘ (fun u (i : ι) ↦ -Real.log (u i)) := by
    filter_upwards [ae_mem_Ioo_pi_uniformMeasure_zero_one] with u hu
    simp only [Function.comp_apply]
    rw [Real.log_prod (fun i _ ↦ (hu i).1.ne'), Finset.sum_neg_distrib]
  rw [Measure.map_congr hae, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_neg_log_pi_uniformMeasure_zero_one,
    TauCeti.Probability.map_sum_pi_expMeasure (ι := ι) one_pos]

/-- For a nonempty finite independent family of standard uniform variables `U i ∼ U(0, 1)`, the
negative log-product `-Real.log (∏ i, U i)` has law `gammaMeasure (Fintype.card ι) 1`. -/
theorem iIndepFun.hasLaw_neg_log_prod_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    [Nonempty ι] {P : Measure Ω} {U : ι → Ω → ℝ} (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -Real.log (∏ i : ι, U i ω)) (gammaMeasure (Fintype.card ι) 1) P := by
  have := hindep.isProbabilityMeasure
  have hpi : HasLaw (fun ω i ↦ U i ω)
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) P := by
    refine ⟨AEMeasurable.of_eval fun i ↦ (hU i).aemeasurable, ?_⟩
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hU i).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hU i).map_eq)
  exact (HasLaw.mk (by fun_prop) map_neg_log_prod_pi_uniformMeasure_zero_one).fun_comp hpi

end ProductLogExp

end LogExpDuality

/-! ### 3. Exponential-of-Negative-Gamma Pushforwards -/

section ExpNegGamma

variable {a r : ℝ}

/-- Pushing any Gamma measure forward by `x ↦ Real.exp (-x)` concentrates on `Set.Ioo 0 1`. -/
theorem ae_mem_Ioo_map_exp_neg_gammaMeasure (a r : ℝ) :
    ∀ᵐ z ∂((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))), z ∈ Ioo (0 : ℝ) 1 := by
  apply (ae_map_iff (by fun_prop) measurableSet_Ioo).2
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩

/-- Pushing any Gamma measure forward by `x ↦ Real.exp (-x)` vanishes on singletons. -/
instance nullSingletonClass_map_exp_neg_gammaMeasure (a r : ℝ) :
    NullSingletonClass ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) := by
  refine ⟨fun z ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  by_cases hz : 0 < z
  · have hpre : (fun x : ℝ ↦ Real.exp (-x)) ⁻¹' {z} = {-Real.log z} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by linarith [congrArg Real.log h, Real.log_exp (-x)],
        fun h ↦ by rw [h, neg_neg, Real.exp_log hz]⟩
    rw [hpre, measure_singleton]
  · have hpre : (fun x : ℝ ↦ Real.exp (-x)) ⁻¹' {z} = ∅ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun h ↦ hz (h ▸ Real.exp_pos _)
    rw [hpre, measure_empty]

/-- Pushing `gammaMeasure a r` forward by `x ↦ Real.exp (-x)` yields the weighted Lebesgue measure
with density `r ^ a / Real.Gamma a * z ^ (r - 1) * (-Real.log z) ^ (a - 1)` on `Set.Ioo 0 1`. -/
theorem map_exp_neg_gammaMeasure_eq_withDensity (a r : ℝ) :
    (gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x)) =
      volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal
        (if z ∈ Ioo (0 : ℝ) 1 then
          r ^ a / Real.Gamma a * z ^ (r - 1) * (-Real.log z) ^ (a - 1)
        else 0)) := by
  let f : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (if z ∈ Ioo (0 : ℝ) 1 then
      r ^ a / Real.Gamma a * z ^ (r - 1) * (-Real.log z) ^ (a - 1) else 0)
  have him : (fun x : ℝ ↦ Real.exp (-x)) '' Ioi 0 = Ioo 0 1 := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨-Real.log z, neg_pos.mpr (Real.log_neg hz.1 hz.2),
      by dsimp only; rw [neg_neg, Real.exp_log hz.1]⟩⟩
    rintro ⟨x, hx, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  have hinj : InjOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) :=
    fun x _ y _ hxy ↦ neg_inj.mp (Real.exp_injective hxy)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) (Ioi 0) x :=
    fun x _ ↦ ((hasDerivAt_neg x).exp.congr_deriv (by simp)).hasDerivWithinAt
  have hweight : (fun x : ℝ ↦ gammaPDF a r x) =ᵐ[volume.restrict (Ioi 0)]
      (fun x : ℝ ↦ ENNReal.ofReal |-Real.exp (-x)| * f (Real.exp (-x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxIoo : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    rw [gammaPDF_of_nonneg hx.le, abs_neg, abs_of_pos (Real.exp_pos _)]
    dsimp [f]
    rw [ite_eq_left hxIoo, Real.log_exp, neg_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hrx : Real.exp (-x) * (Real.exp (-x)) ^ (r - 1) = Real.exp (-(r * x)) := by
      calc Real.exp (-x) * (Real.exp (-x)) ^ (r - 1)
          = (Real.exp (-x)) ^ (1 : ℝ) * (Real.exp (-x)) ^ (r - 1) := by rw [Real.rpow_one]
        _ = (Real.exp (-x)) ^ (1 + (r - 1)) := (Real.rpow_add (Real.exp_pos _) 1 (r - 1)).symm
        _ = Real.exp (-(r * x)) := by rw [← Real.exp_mul]; ring_nf
    rw [← hrx]; ring
  have hleft : (gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x)) =
      ((volume.restrict (Ioi 0)).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal |-Real.exp (-x)| * f (Real.exp (-x)))).map
          (fun x : ℝ ↦ Real.exp (-x)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi, withDensity_congr_ae hweight]
  rw [hleft, TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
    him, ← withDensity_indicator measurableSet_Ioo]
  refine congrArg volume.withDensity (funext fun z ↦ ?_)
  by_cases hz : z ∈ Ioo (0 : ℝ) 1 <;> [simp [f, hz.1, hz.2]; simp [f, mem_Ioo.not.mp hz]]

/-- Closed-form CDF of `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))` for `0 < a` and `0 < r`. -/
theorem cdf_map_exp_neg_gammaMeasure (ha : 0 < a) (hr : 0 < r) (z : ℝ) :
    cdf ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) z =
      if z ≤ 0 then 0 else if 1 ≤ z then 1 else
        1 - TauCeti.regularizedGamma a (r * (-Real.log z)) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have : IsProbabilityMeasure ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [Measure.cdf_map _ _ (by fun_prop)]
  by_cases hz0 : z ≤ 0
  · rw [ite_eq_left hz0]
    have hzero : (fun x : ℝ ↦ Real.exp (-x)) ⁻¹' Iic z = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hz0.trans_lt (Real.exp_pos _)
    rw [hzero, measureReal_empty]
  · push Not at hz0; rw [ite_eq_right (not_le.mpr hz0)]
    by_cases hz1 : 1 ≤ z
    · rw [ite_eq_left hz1]
      have hfull : (fun x : ℝ ↦ Real.exp (-x)) ⁻¹' Iic z =ᵐ[gammaMeasure a r] Set.univ := by
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).le.trans hz1
      rw [measureReal_congr hfull, probReal_univ]
    · push Not at hz1; rw [ite_eq_right (not_le.mpr hz1)]
      have hpre : (fun x : ℝ ↦ Real.exp (-x)) ⁻¹' Iic z = Ici (-Real.log z) := by
        ext x; simp only [mem_preimage, mem_Iic, mem_Ici]
        exact ⟨fun h ↦ by linarith [Real.log_le_log (Real.exp_pos _) h, Real.log_exp (-x)],
          fun h ↦ (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hz0)⟩
      rw [hpre, measureReal_congr Ioi_ae_eq_Ici.symm,
        TauCeti.Probability.measureReal_Ioi_gammaMeasure ha hr (-Real.log z)]

/-- The topological support of `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))` is `[0, 1]` for
`0 < a` and `0 < r`. -/
theorem support_map_exp_neg_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))).support = Icc (0 : ℝ) 1 := by
  rw [map_exp_neg_gammaMeasure_eq_withDensity a r]
  have hsupp : Function.support (fun z : ℝ ↦ ENNReal.ofReal (if z ∈ Ioo (0 : ℝ) 1 then
      r ^ a / Real.Gamma a * z ^ (r - 1) * (-Real.log z) ^ (a - 1) else 0)) = Ioo (0 : ℝ) 1 := by
    ext z; simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    refine ⟨fun h ↦ by by_contra hz; rw [ite_eq_right hz] at h; exact lt_irrefl 0 h, fun hz ↦ ?_⟩
    rw [ite_eq_left hz]
    have hz0 : 0 < z := hz.1
    have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hlog : 0 < -Real.log z := neg_pos.mpr (Real.log_neg hz.1 hz.2)
    positivity
  have hmeas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (if z ∈ Ioo (0 : ℝ) 1 then
      r ^ a / Real.Gamma a * z ^ (r - 1) * (-Real.log z) ^ (a - 1) else 0)) :=
    (Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const).ennreal_ofReal
  rw [Measure.support_withDensity_eq_closure hmeas isOpen_Ioo hsupp, closure_Ioo zero_ne_one]

/-- A real power `z ↦ z ^ q` is integrable under `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))`
if and only if `-r < q`. -/
theorem integrable_rpow_map_exp_neg_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (q : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ q) ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) ↔
      -r < q := by
  have hm : Measurable (fun x : ℝ ↦ Real.exp (-x)) := by fun_prop
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  have heq : ((fun z : ℝ ↦ z ^ q) ∘ fun x : ℝ ↦ Real.exp (-x)) =
      fun x : ℝ ↦ Real.exp ((-q) * x) := by
    ext x; simp only [Function.comp_apply, ← Real.exp_mul]; ring_nf
  rw [heq]
  exact ⟨fun h ↦ not_le.mp fun hle ↦ TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure
      ha hr (by linarith) h,
    fun hq ↦ TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr (by linarith)⟩

/-- For `-r < q`, the `q`-th real-power moment of `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))`
is `(r / (r + q)) ^ a`. -/
theorem integral_rpow_map_exp_neg_gammaMeasure (ha : 0 < a) (hr : 0 < r) {q : ℝ} (hq : -r < q) :
    ∫ z : ℝ, z ^ q ∂((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) =
      (r / (r + q)) ^ a := by
  have hm : Measurable (fun x : ℝ ↦ Real.exp (-x)) := by fun_prop
  rw [integral_map hm.aemeasurable (by fun_prop)]
  have heq : ((fun z : ℝ ↦ z ^ q) ∘ fun x : ℝ ↦ Real.exp (-x)) =
      fun x : ℝ ↦ Real.exp ((-q) * x) := by
    ext x; simp only [Function.comp_apply, ← Real.exp_mul]; ring_nf
  change ∫ x : ℝ, ((fun z : ℝ ↦ z ^ q) ∘ fun x : ℝ ↦ Real.exp (-x)) x ∂gammaMeasure a r = _
  rw [heq]
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hr (t := -q) (by linarith)
  simp only [mgf, id_eq] at hmgf
  rw [hmgf, Real.rpow_neg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hr.le)),
    ← Real.inv_rpow (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hr.le))]
  have hrq : 0 < r + q := by linarith
  congr 1; rw [neg_div, sub_neg_eq_add]; field_simp

/-- Pushing `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))` back by `z ↦ -Real.log z` recovers
`gammaMeasure a r`. -/
theorem map_neg_log_map_exp_neg_gammaMeasure (a r : ℝ) :
    ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))).map (fun z : ℝ ↦ -Real.log z) =
      gammaMeasure a r := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards with x; simp

/-- `z ↦ (-Real.log z) ^ p` is integrable under `(gammaMeasure a r).map (fun x ↦ Real.exp (-x))`
if and only if `-a < p`. -/
theorem integrable_neg_log_rpow_map_exp_neg_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (p : ℝ) :
    Integrable (fun z : ℝ ↦ (-Real.log z) ^ p)
        ((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) ↔
      -a < p := by
  have h := TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr p
  rw [← map_neg_log_map_exp_neg_gammaMeasure a r,
    integrable_map_measure (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def] using h

/-- For `-a < p`, `∫ z, (-Real.log z) ^ p ∂((gammaMeasure a r).map (fun x ↦ Real.exp (-x)))`
equals `r ^ (-p) * Real.Gamma (a + p) / Real.Gamma a`. -/
theorem integral_neg_log_rpow_map_exp_neg_gammaMeasure (ha : 0 < a) (hr : 0 < r) {p : ℝ}
    (hp : -a < p) :
    ∫ z : ℝ, (-Real.log z) ^ p ∂((gammaMeasure a r).map (fun x : ℝ ↦ Real.exp (-x))) =
      r ^ (-p) * Real.Gamma (a + p) / Real.Gamma a := by
  have h := TauCeti.Probability.integral_rpow_gammaMeasure ha hr hp
  rw [← map_neg_log_map_exp_neg_gammaMeasure a r,
    integral_map (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def] using h

end ExpNegGamma

/-! ### 4. Uniform-Product Measures and Densities -/

section UniformProductMeasure

/-- The law of the product of `d` independent `U(0, 1)` random variables. At `d = 0` this is the
point mass `Measure.dirac 1`; at `d = 1` it is `TauCeti.Probability.uniformMeasure 0 1`. -/
@[expose] def uniformProdMeasure (d : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ ∏ i, u i)

/-- Unfolds `ProbabilityTheory.uniformProdMeasure` to its product-measure pushforward. -/
theorem uniformProdMeasure_def (d : ℕ) :
    uniformProdMeasure d =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ ∏ i, u i) :=
  rfl

/-- The real-valued density of `uniformProdMeasure d` for `1 ≤ d`, supported on `Set.Ioo 0 1` and
vanishing at `d = 0` and outside `Set.Ioo 0 1`. -/
@[expose] def uniformProdPDFReal (d : ℕ) (z : ℝ) : ℝ :=
  if 1 ≤ d ∧ z ∈ Ioo (0 : ℝ) 1 then (-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ) else 0

/-- Unfolds `ProbabilityTheory.uniformProdPDFReal`. -/
theorem uniformProdPDFReal_def (d : ℕ) (z : ℝ) :
    uniformProdPDFReal d z =
      if 1 ≤ d ∧ z ∈ Ioo (0 : ℝ) 1 then (-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ) else 0 :=
  rfl

/-- The `ℝ≥0∞`-valued density of `uniformProdMeasure d` (`1 ≤ d`). -/
@[expose] def uniformProdPDF (d : ℕ) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (uniformProdPDFReal d z)

/-- Expresses `uniformProdPDF` as `ENNReal.ofReal` of `uniformProdPDFReal`. -/
theorem uniformProdPDF_eq_ofReal (d : ℕ) (z : ℝ) :
    uniformProdPDF d z = ENNReal.ofReal (uniformProdPDFReal d z) := rfl

/-- Inside `Set.Ioo 0 1` for `1 ≤ d`, `uniformProdPDFReal d z` is
`(-Real.log z) ^ (d - 1) / (d - 1)!`. -/
@[simp]
theorem uniformProdPDFReal_of_mem {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    uniformProdPDFReal d z = (-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
  rw [uniformProdPDFReal_def, ite_eq_left ⟨hd, hz⟩]

/-- At `d = 0`, `uniformProdPDFReal 0 z` vanishes everywhere. -/
@[simp]
theorem uniformProdPDFReal_zero (z : ℝ) : uniformProdPDFReal 0 z = 0 := by
  rw [uniformProdPDFReal_def, ite_eq_right]; rintro ⟨h, _⟩; omega

/-- Outside `Set.Ioo 0 1`, `uniformProdPDFReal d z` vanishes. -/
@[simp]
theorem uniformProdPDFReal_of_notMem {d : ℕ} {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) :
    uniformProdPDFReal d z = 0 := by
  rw [uniformProdPDFReal_def, ite_eq_right]; exact fun h ↦ hz h.2

/-- On `Set.Ioo 0 1`, `uniformProdPDFReal 1 z = 1`. -/
theorem uniformProdPDFReal_one {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    uniformProdPDFReal 1 z = 1 := by
  simp [uniformProdPDFReal_of_mem le_rfl hz]

/-- `uniformProdPDFReal` is nonnegative everywhere. -/
theorem uniformProdPDFReal_nonneg (d : ℕ) (z : ℝ) : 0 ≤ uniformProdPDFReal d z := by
  rw [uniformProdPDFReal_def]; split_ifs with h
  · have hlog : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos h.2.1.le h.2.2.le); positivity
  · exact le_rfl

/-- Converting `uniformProdPDF d z` back to `ℝ` recovers `uniformProdPDFReal d z`. -/
@[simp]
theorem toReal_uniformProdPDF (d : ℕ) (z : ℝ) :
    (uniformProdPDF d z).toReal = uniformProdPDFReal d z := by
  rw [uniformProdPDF_eq_ofReal, ENNReal.toReal_ofReal (uniformProdPDFReal_nonneg d z)]

/-- For `1 ≤ d` and `z ∈ Set.Ioo 0 1`, `uniformProdPDFReal d z` is strictly positive. -/
theorem uniformProdPDFReal_pos {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < uniformProdPDFReal d z := by
  rw [uniformProdPDFReal_of_mem hd hz]
  have hlog : 0 < -Real.log z := neg_pos.mpr (Real.log_neg hz.1 hz.2); positivity

/-- For `1 ≤ d`, `0 < uniformProdPDFReal d z` if and only if `z ∈ Set.Ioo 0 1`. -/
@[simp]
theorem uniformProdPDFReal_pos_iff {d : ℕ} (hd : 1 ≤ d) {z : ℝ} :
    0 < uniformProdPDFReal d z ↔ z ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ?_, uniformProdPDFReal_pos hd⟩
  by_contra hz; rw [uniformProdPDFReal_of_notMem hz] at h; exact lt_irrefl 0 h

/-- `uniformProdPDFReal d` is measurable. -/
@[fun_prop]
theorem measurable_uniformProdPDFReal (d : ℕ) : Measurable (uniformProdPDFReal d) := by
  by_cases hd : 1 ≤ d
  · have heq : uniformProdPDFReal d =
        (Ioo (0 : ℝ) 1).indicator (fun z ↦ (-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)) := by
      ext z; by_cases hz : z ∈ Ioo (0 : ℝ) 1 <;> simp [hd, hz]
    rw [heq]
    exact (by fun_prop : Measurable fun z : ℝ ↦
      (-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)).indicator measurableSet_Ioo
  · have heq : uniformProdPDFReal d = fun _ ↦ 0 := by
      ext z; simp [uniformProdPDFReal_def, hd]
    rw [heq]; exact measurable_const

/-- `uniformProdPDF d` is measurable. -/
@[fun_prop]
theorem measurable_uniformProdPDF (d : ℕ) : Measurable (uniformProdPDF d) :=
  (measurable_uniformProdPDFReal d).ennreal_ofReal

/-- `uniformProdPDFReal d` is continuous on `Set.Ioo 0 1`. -/
@[fun_prop]
theorem continuousOn_uniformProdPDFReal (d : ℕ) :
    ContinuousOn (uniformProdPDFReal d) (Ioo 0 1) := by
  by_cases hd : 1 ≤ d
  · have hcont : ContinuousOn
        (fun z : ℝ ↦ (-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)) (Ioo 0 1) :=
      ((continuousOn_id.log (s := Ioo 0 1) fun z hz ↦ hz.1.ne').neg.pow _).div_const _
    exact hcont.congr fun z hz ↦ uniformProdPDFReal_of_mem hd hz
  · exact continuousOn_const.congr fun z _ ↦ by
      rw [uniformProdPDFReal_def, ite_eq_right]; exact fun h ↦ hd h.1

private lemma measurable_pi_prod (ι : Type*) [Fintype ι] :
    Measurable (fun u : ι → ℝ ↦ ∏ i, u i) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i

/-- `uniformProdMeasure d` is a probability measure for every `d : ℕ`. -/
instance isProbabilityMeasure_uniformProdMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformProdMeasure d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_prod (Fin d)).aemeasurable).mpr inferInstance

/-- At order `0`, `uniformProdMeasure 0` is the Dirac mass at `1`. -/
@[simp]
theorem uniformProdMeasure_zero : uniformProdMeasure 0 = Measure.dirac 1 := by
  rw [uniformProdMeasure_def, Measure.pi_of_empty, Measure.map_dirac' (by fun_prop)]; simp

/-- At order `1`, `uniformProdMeasure 1` is `TauCeti.Probability.uniformMeasure 0 1`. -/
@[simp]
theorem uniformProdMeasure_one : uniformProdMeasure 1 = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [uniformProdMeasure_def]
  have heq : (fun u : Fin 1 → ℝ ↦ ∏ i, u i) = Function.eval 0 := by ext u; simp
  rw [heq]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1) 0).map_eq

/-- Pushing the product of `ι` copies of `uniformMeasure 0 1` forward by `u ↦ ∏ i, u i` gives
`uniformProdMeasure (Fintype.card ι)`. -/
theorem map_prod_pi_uniformMeasure_zero_one {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ ∏ i, u i) =
      uniformProdMeasure (Fintype.card ι) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let m := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hmp : MeasurePreserving m
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ TauCeti.Probability.uniformMeasure 0 1)
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) e
  rw [uniformProdMeasure_def, ← hmp.map_eq, Measure.map_map (by fun_prop) m.measurable]
  congr 1; ext u
  exact (Fintype.prod_equiv e u (m u) fun j ↦ by
    simp only [m, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]).symm

/-- For `1 ≤ d`, `uniformProdMeasure d` agrees with the exponential-of-negative-Gamma law
`(gammaMeasure d 1).map (fun x ↦ Real.exp (-x))`. -/
theorem uniformProdMeasure_eq_map_exp_neg_gammaMeasure {d : ℕ} (hd : 1 ≤ d) :
    uniformProdMeasure d = (gammaMeasure (d : ℝ) 1).map (fun x : ℝ ↦ Real.exp (-x)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [← Fintype.card_fin d, ← map_neg_log_prod_pi_uniformMeasure_zero_one (ι := Fin d),
    Fintype.card_fin, uniformProdMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).symm
  filter_upwards [ae_mem_Ioo_pi_uniformMeasure_zero_one] with u hu
  simp [Real.exp_log (Finset.prod_pos fun i _ ↦ (hu i).1)]

/-- For `1 ≤ d`, `uniformProdMeasure d` is Lebesgue measure weighted by `uniformProdPDF d`. -/
theorem uniformProdMeasure_eq_withDensity {d : ℕ} (hd : 1 ≤ d) :
    uniformProdMeasure d = volume.withDensity (uniformProdPDF d) := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd,
    map_exp_neg_gammaMeasure_eq_withDensity (d : ℝ) 1]
  refine congrArg volume.withDensity (funext fun z ↦ ?_)
  rw [uniformProdPDF_eq_ofReal]
  by_cases hz : z ∈ Ioo (0 : ℝ) 1
  · rw [uniformProdPDFReal_of_mem hd hz]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp [hz.1, hz.2, Real.Gamma_nat_eq_factorial, div_eq_inv_mul]
  · rw [uniformProdPDFReal_of_notMem hz]; simp [mem_Ioo.not.mp hz]

/-- For `1 ≤ d`, `uniformProdMeasure d` equals `volume.restrict (Ioo 0 1)` weighted by
`uniformProdPDF d`. -/
theorem uniformProdMeasure_eq_withDensity_restrict_Ioo {d : ℕ} (hd : 1 ≤ d) :
    uniformProdMeasure d = (volume.restrict (Ioo 0 1)).withDensity (uniformProdPDF d) := by
  have hind : uniformProdPDF d = (Ioo (0 : ℝ) 1).indicator (uniformProdPDF d) := by
    ext z; by_cases hz : z ∈ Ioo (0 : ℝ) 1 <;> simp [hz, uniformProdPDF_eq_ofReal]
  rw [uniformProdMeasure_eq_withDensity hd]
  conv_lhs => rw [hind]
  rw [withDensity_indicator measurableSet_Ioo]

/-- Every `uniformProdMeasure d` (`d : ℕ`) is supported on `Set.Ioc 0 1` almost surely. -/
theorem ae_mem_Ioc_uniformProdMeasure (d : ℕ) :
    ∀ᵐ z ∂uniformProdMeasure d, z ∈ Ioc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd]
    exact (ae_mem_Ioo_map_exp_neg_gammaMeasure _ _).mono fun _ h ↦ Ioo_subset_Ioc_self h

/-- For `1 ≤ d`, `uniformProdMeasure d` is supported on `Set.Ioo 0 1` almost surely. -/
theorem ae_mem_Ioo_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ z ∂uniformProdMeasure d, z ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd]
  exact ae_mem_Ioo_map_exp_neg_gammaMeasure _ _

/-- Positive-order uniform-product laws vanish on singletons. -/
instance nullSingletonClass_uniformProdMeasure (d : ℕ) [NeZero d] :
    NullSingletonClass (uniformProdMeasure d) := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure (Nat.pos_of_ne_zero (NeZero.ne d))]
  infer_instance

/-- Positive-order uniform-product laws are atomless (`MeasureTheory.IsAtomless`). -/
theorem isAtomless_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    MeasureTheory.IsAtomless (uniformProdMeasure d) := by
  have : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  rw [MeasureTheory.isAtomless_iff_nullSingletonClass]; infer_instance

/-- The topological support of `uniformProdMeasure 0` is `{1}`. -/
theorem support_uniformProdMeasure_zero : (uniformProdMeasure 0).support = {1} := by
  rw [uniformProdMeasure_zero]
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed isClosed_singleton (by simp)) ?_
  rw [Measure.support_eq_forall_isOpen]
  intro x hx u hxu _
  simp only [mem_singleton_iff] at hx
  rw [hx] at hxu
  simp [hxu]

/-- For `1 ≤ d`, the topological support of `uniformProdMeasure d` is `Set.Icc 0 1`. -/
@[simp]
theorem support_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    (uniformProdMeasure d).support = Icc (0 : ℝ) 1 := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd]
  exact support_map_exp_neg_gammaMeasure (Nat.cast_pos.mpr hd) one_pos

/-- A random variable with law `uniformProdMeasure d` (`1 ≤ d`) admits a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_uniformProdMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {d : ℕ} (hd : 1 ≤ d) (hZ : HasLaw Z (uniformProdMeasure d) P) :
    HasPDF Z P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_uniformProdPDF d).aemeasurable
    (uniformProdMeasure_eq_withDensity hd ▸ hZ)

/-- The Lebesgue PDF of a random variable with law `uniformProdMeasure d` (`1 ≤ d`) is
`uniformProdPDF d` almost everywhere. -/
theorem pdf_eq_uniformProdPDF_of_hasLaw_uniformProdMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {d : ℕ} (hd : 1 ≤ d) (hZ : HasLaw Z (uniformProdMeasure d) P) :
    pdf Z P =ᵐ[volume] uniformProdPDF d :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_uniformProdPDF d).aemeasurable
    (uniformProdMeasure_eq_withDensity hd ▸ hZ)

/-- The Radon–Nikodym derivative of `uniformProdMeasure d` (`1 ≤ d`) against Lebesgue measure is
`uniformProdPDF d` almost everywhere. -/
theorem rnDeriv_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    (uniformProdMeasure d).rnDeriv volume =ᵐ[volume] uniformProdPDF d := by
  rw [uniformProdMeasure_eq_withDensity hd]
  exact Measure.rnDeriv_withDensity volume (measurable_uniformProdPDF d)

/-- For `1 ≤ d`, `uniformProdPDF d` has Lebesgue integral `1`. -/
@[simp]
theorem lintegral_uniformProdPDF_eq_one {d : ℕ} (hd : 1 ≤ d) :
    ∫⁻ z, uniformProdPDF d z = 1 := by
  have h := measure_univ (μ := uniformProdMeasure d)
  rwa [uniformProdMeasure_eq_withDensity hd, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- `uniformProdPDFReal d` is integrable on `ℝ` for every `d : ℕ`. -/
theorem integrable_uniformProdPDFReal (d : ℕ) : Integrable (uniformProdPDFReal d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun z ↦ (uniformProdPDFReal_zero z).symm)
  · exact TauCeti.Probability.integrable_of_eq_withDensity
      (uniformProdMeasure_eq_withDensity hd)
      (measurable_uniformProdPDFReal d).aemeasurable
      (ae_of_all _ (uniformProdPDFReal_nonneg d))

/-- For `1 ≤ d`, `∫ z, uniformProdPDFReal d z = 1`. -/
@[simp]
theorem integral_uniformProdPDFReal {d : ℕ} (hd : 1 ≤ d) :
    ∫ z, uniformProdPDFReal d z = 1 := by
  have h := integral_eq_lintegral_of_nonneg_ae (μ := volume)
    (ae_of_all _ (uniformProdPDFReal_nonneg d))
    (measurable_uniformProdPDFReal d).aestronglyMeasurable
  rw [h]; simp_rw [← uniformProdPDF_eq_ofReal]; simp [lintegral_uniformProdPDF_eq_one hd]

/-- Pushing the product of `uniformProdMeasure m` and `uniformProdMeasure n` forward by
multiplication gives `uniformProdMeasure (m + n)`. -/
theorem map_mul_prod_uniformProdMeasure (m n : ℕ) :
    ((uniformProdMeasure m).prod (uniformProdMeasure n)).map (fun z : ℝ × ℝ ↦ z.1 * z.2) =
      uniformProdMeasure (m + n) := by
  have hprod : (uniformProdMeasure m).prod (uniformProdMeasure n) =
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)).map
          (Prod.map (fun u : Fin m → ℝ ↦ ∏ i, u i) (fun v : Fin n → ℝ ↦ ∏ j, v j)) := by
    rw [uniformProdMeasure_def, uniformProdMeasure_def,
      Measure.map_prod_map _ _ (measurable_pi_prod _) (measurable_pi_prod _)]
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)) :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)).symm
  rw [← hmp.map_eq, Measure.map_map (by fun_prop) e.measurable]
  have hcomp : ((fun z : ℝ × ℝ ↦ z.1 * z.2) ∘
        Prod.map (fun u : Fin m → ℝ ↦ ∏ i, u i) (fun v : Fin n → ℝ ↦ ∏ j, v j)) ∘ e =
      fun w : Fin m ⊕ Fin n → ℝ ↦ ∏ k, w k := by
    ext w
    simp only [Function.comp_apply, Prod.map_apply, e, MeasurableEquiv.coe_sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi_apply, Fintype.prod_sum_type]
  rw [hcomp, map_prod_pi_uniformMeasure_zero_one, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

/-- Multiplicative convolution of uniform-product laws adds their orders. -/
@[simp]
theorem uniformProdMeasure_mconv_uniformProdMeasure (m n : ℕ) :
    uniformProdMeasure m ∗ₘ uniformProdMeasure n = uniformProdMeasure (m + n) :=
  map_mul_prod_uniformProdMeasure m n

/-- Appending one independent standard uniform factor increments the order of
`uniformProdMeasure`. -/
theorem uniformProdMeasure_succ (d : ℕ) :
    uniformProdMeasure (d + 1) =
      uniformProdMeasure d ∗ₘ TauCeti.Probability.uniformMeasure 0 1 := by
  rw [← uniformProdMeasure_one, uniformProdMeasure_mconv_uniformProdMeasure]

/-- The product of two independent uniform-product variables of orders `m` and `n` has law
`uniformProdMeasure (m + n)`. -/
theorem IndepFun.hasLaw_mul_uniformProdMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m n : ℕ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformProdMeasure m) P) (hY : HasLaw Y (uniformProdMeasure n) P) :
    HasLaw (fun ω ↦ X ω * Y ω) (uniformProdMeasure (m + n)) P := by
  rw [← uniformProdMeasure_mconv_uniformProdMeasure]; exact hXY.hasLaw_fun_mul hX hY

/-- A finite product of independent standard uniform variables indexed by `s : Finset ι` has law
`uniformProdMeasure s.card`. -/
theorem iIndepFun.hasLaw_finset_prod_uniformMeasure_zero_one {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ι → Ω → ℝ} (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∏ i ∈ s, U i ω) (uniformProdMeasure s.card) P := by
  classical
  have := hindep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, uniformProdMeasure_zero]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | @insert i s hi ih =>
    have hindep0 : IndepFun (U i) (∏ j ∈ s, U j) P :=
      (hindep.indepFun_finsetProd_of_notMem₀ (fun j ↦ (hU j).aemeasurable) hi).symm
    have hindep' : IndepFun (U i) (fun ω ↦ ∏ j ∈ s, U j ω) P := by
      convert hindep0 using 1; ext ω; simp
    have hUi : HasLaw (U i) (uniformProdMeasure 1) P := by simpa [uniformProdMeasure_one] using hU i
    have hprod := hindep'.hasLaw_mul_uniformProdMeasure hUi ih
    simpa [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm] using hprod

/-- A finite product of independent standard uniform variables indexed by `[Fintype ι]` has law
`uniformProdMeasure (Fintype.card ι)`. -/
theorem iIndepFun.hasLaw_prod_uniformMeasure_zero_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {U : ι → Ω → ℝ} (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ ∏ i : ι, U i ω) (uniformProdMeasure (Fintype.card ι)) P :=
  hindep.hasLaw_finset_prod_uniformMeasure_zero_one hU Finset.univ

/-- A finite product `∏ i, (1 - U i)` of complements of independent standard uniform variables
has law `uniformProdMeasure (Fintype.card ι)`. -/
theorem iIndepFun.hasLaw_prod_one_sub_uniformMeasure_zero_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {U : ι → Ω → ℝ} (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ ∏ i : ι, (1 - U i ω)) (uniformProdMeasure (Fintype.card ι)) P :=
  (hindep.comp (fun _ x ↦ 1 - x) (fun _ ↦ by fun_prop)).hasLaw_prod_uniformMeasure_zero_one
    fun i ↦ (hU i).one_sub_of_uniformMeasure_zero_one

/-- For `1 ≤ d`, pushing `uniformProdMeasure d` forward by `-Real.log` gives `gammaMeasure d 1`. -/
theorem map_neg_log_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    (uniformProdMeasure d).map (fun z : ℝ ↦ -Real.log z) = gammaMeasure (d : ℝ) 1 := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd]
  exact map_neg_log_map_exp_neg_gammaMeasure d 1

end UniformProductMeasure

/-! ### 5. CDF, Partial Log-Power Antiderivatives, and Poisson-Tail Duality -/

section CdfAndPoissonDuality

/-- Closed-form CDF of `uniformProdMeasure d` for `1 ≤ d`. -/
theorem cdf_uniformProdMeasure_eq {d : ℕ} (hd : 1 ≤ d) (z : ℝ) :
    cdf (uniformProdMeasure d) z =
      if z ≤ 0 then 0 else if 1 ≤ z then 1 else
        z * ∑ j ∈ Finset.range d, (-Real.log z) ^ j / (j.factorial : ℝ) := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd,
    cdf_map_exp_neg_gammaMeasure (Nat.cast_pos.mpr hd) one_pos z]
  by_cases hz0 : z ≤ 0
  · simp [hz0]
  · push Not at hz0
    by_cases hz1 : 1 ≤ z
    · simp [hz0.not_ge, hz1]
    · push Not at hz1
      simp only [hz0.not_ge, ↓reduceIte, hz1.not_ge, one_mul]
      have hlog : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz0.le hz1.le)
      rw [TauCeti.regularizedGamma_natCast (by omega) hlog, sub_sub_cancel, neg_neg,
        Real.exp_log hz0]

/-- On `Set.Ioc 0 1` (`1 ≤ d`), the CDF of `uniformProdMeasure d` equals
`z * ∑ j ∈ Finset.range d, (-Real.log z) ^ j / j!`. -/
theorem cdf_uniformProdMeasure_of_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    cdf (uniformProdMeasure d) z =
      z * ∑ j ∈ Finset.range d, (-Real.log z) ^ j / (j.factorial : ℝ) := by
  rw [cdf_uniformProdMeasure_eq hd z, ite_eq_right (not_le.mpr hz.1)]
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; simp [Finset.sum_range_succ']
  · rw [ite_eq_right (not_le.mpr hz1)]

/-- On `Set.Ioc 0 1` (`1 ≤ d`), `cdf (uniformProdMeasure d) z` equals
`1 - TauCeti.regularizedGamma d (-Real.log z)`. -/
theorem cdf_uniformProdMeasure_eq_one_sub_regularizedGamma {d : ℕ} (hd : 1 ≤ d)
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    cdf (uniformProdMeasure d) z = 1 - TauCeti.regularizedGamma d (-Real.log z) := by
  have hlog : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2)
  rw [cdf_uniformProdMeasure_of_mem_Ioc hd hz,
    TauCeti.regularizedGamma_natCast (by omega) hlog, neg_neg, Real.exp_log hz.1]; ring

/-- Poisson-tail duality: for `1 ≤ d` and `z ∈ Set.Ioc 0 1`, `cdf (uniformProdMeasure d) z`
equals `Po((-Real.log z).toNNReal).real (Iic (d - 1))`. -/
theorem cdf_uniformProdMeasure_eq_poissonMeasure_Iic {d : ℕ} (hd : 1 ≤ d)
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    cdf (uniformProdMeasure d) z = Po((-Real.log z).toNNReal).real (Iic (d - 1)) := by
  have hlog : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2)
  rw [cdf_uniformProdMeasure_eq_one_sub_regularizedGamma hd hz,
    TauCeti.Probability.poissonMeasure_real_Iic, Real.coe_toNNReal _ hlog,
    ← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel hd]

/-- Upper-tail Poisson duality on `Set.Ioc 0 1`:
`(uniformProdMeasure d).real (Ioi z) = Po((-Real.log z).toNNReal).real {k | d ≤ k}`. -/
theorem measureReal_Ioi_uniformProdMeasure_eq_poissonMeasure {d : ℕ} (hd : 1 ≤ d)
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    (uniformProdMeasure d).real (Ioi z) = Po((-Real.log z).toNNReal).real {k | d ≤ k} := by
  have hlog : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2)
  have hset : {k : ℕ | d ≤ k} = {k : ℕ | d - 1 < k} := by ext k; simp only [mem_ofPred_eq]; omega
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_uniformProdMeasure_eq_one_sub_regularizedGamma hd hz, hset,
    TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma, Real.coe_toNNReal _ hlog,
    ← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel hd]; ring

/-- For `1 ≤ d`, the CDF of `uniformProdMeasure d` is continuous on `ℝ`. -/
theorem continuous_cdf_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    Continuous (cdf (uniformProdMeasure d)) := by
  have : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  exact Measure.continuous_cdf_of_noAtoms (uniformProdMeasure d)

/-- `z' ↦ (-Real.log z') ^ m` is interval integrable on `0..z` for every `0 ≤ z` and `m : ℕ`. -/
theorem intervalIntegrable_neg_log_pow_zero {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    IntervalIntegrable (fun z' : ℝ ↦ (-Real.log z') ^ m) volume 0 z := by
  have h01 : IntervalIntegrable (fun z' : ℝ ↦ (-Real.log z') ^ m) volume 0 (min z 1) := by
    have hcongr : IntegrableOn (fun z' : ℝ ↦ (-Real.log z') ^ m / (m.factorial : ℝ))
        (Ioc 0 (min z 1)) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (integrable_uniformProdPDFReal (m + 1)).integrableOn.congr_fun
        (fun t ht ↦ uniformProdPDFReal_of_mem (Nat.succ_pos m)
          ⟨ht.1, ht.2.trans_le (min_le_right z 1)⟩) measurableSet_Ioo
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_min hz zero_le_one)).mpr
      ((hcongr.mul_const (m.factorial : ℝ)).congr (ae_of_all _ fun t ↦ div_mul_cancel₀ _ hfac))
  rcases le_or_gt z 1 with hz1 | hz1
  · rwa [min_eq_left hz1] at h01
  · rw [min_eq_right hz1.le] at h01
    exact h01.trans (ContinuousOn.intervalIntegrable_of_Icc hz1.le
      (((continuousOn_id.log (s := Icc 1 z) fun t ht ↦
        (zero_lt_one.trans_le ht.1).ne').neg).pow m))

/-- Partial antiderivative of `(-Real.log z') ^ m / m!` on `[0, z]` for `z ∈ Set.Ioc 0 1`. -/
theorem integral_neg_log_pow_div_factorial {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    ∫ z' in (0 : ℝ)..z, (-Real.log z') ^ m / (m.factorial : ℝ) =
      z * ∑ j ∈ Finset.range (m + 1), (-Real.log z) ^ j / (j.factorial : ℝ) := by
  have hd : 1 ≤ m + 1 := Nat.succ_pos m
  have hcdf : cdf (uniformProdMeasure (m + 1)) z =
      ∫ z' in Iic z, uniformProdPDFReal (m + 1) z' := by
    rw [cdf_eq_real, uniformProdMeasure_eq_withDensity hd]
    exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun _ ↦ uniformProdPDFReal_nonneg (m + 1) _) measurableSet_Iic
      (integrable_uniformProdPDFReal (m + 1)).integrableOn.aestronglyMeasurable.aemeasurable
  have hIic : ∫ z' in Iic z, uniformProdPDFReal (m + 1) z' =
      ∫ z' in Ioo 0 z, uniformProdPDFReal (m + 1) z' := by
    have hleft : ∫ z' in Iic (0 : ℝ), uniformProdPDFReal (m + 1) z' = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        uniformProdPDFReal_of_notMem fun h ↦ not_lt_of_ge ht h.1
    rw [← Iic_union_Ioc_eq_Iic hz.1.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrable_uniformProdPDFReal (m + 1)).integrableOn
        (integrable_uniformProdPDFReal (m + 1)).integrableOn, hleft, zero_add,
      integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ z' in Ioo 0 z, uniformProdPDFReal (m + 1) z' =
      ∫ z' in Ioo 0 z, (-Real.log z') ^ m / (m.factorial : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      uniformProdPDFReal_of_mem hd ⟨ht.1, ht.2.trans_le hz.2⟩
  rw [← cdf_uniformProdMeasure_of_mem_Ioc hd hz, hcdf, hIic, hcongr,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]

/-- `∫ z' in 0..1, (-Real.log z') ^ m / m! = 1`. -/
theorem integral_neg_log_pow_div_factorial_one (m : ℕ) :
    ∫ z' in (0 : ℝ)..1, (-Real.log z') ^ m / (m.factorial : ℝ) = 1 := by
  rw [integral_neg_log_pow_div_factorial ⟨zero_lt_one, le_rfl⟩ m, one_mul, Real.log_one, neg_zero]
  simp [Finset.sum_range_succ']

/-- `∫ z' in 0..1, (-Real.log z') ^ m = m!`. -/
@[simp]
theorem integral_neg_log_pow_one (m : ℕ) :
    ∫ z' in (0 : ℝ)..1, (-Real.log z') ^ m = (m.factorial : ℝ) := by
  have h := integral_neg_log_pow_div_factorial_one m
  rw [intervalIntegral.integral_div] at h
  exact (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mp h

end CdfAndPoissonDuality

/-! ### 6. Cube Integral Reduction and Exact Moments -/

section ReductionAndMoments

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `uniformProdMeasure d` (`1 ≤ d`) is equivalent to Lebesgue integrability
of `((-Real.log z) ^ (d - 1) / (d - 1)!) • φ z` on `Set.Ioo 0 1`. -/
theorem integrable_uniformProdMeasure_iff {d : ℕ} (hd : 1 ≤ d) (φ : ℝ → E) :
    Integrable φ (uniformProdMeasure d) ↔
      IntegrableOn (fun z : ℝ ↦
        ((-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)) • φ z) (Ioo 0 1) := by
  rw [uniformProdMeasure_eq_withDensity hd]
  change Integrable φ (volume.withDensity fun z ↦ ENNReal.ofReal (uniformProdPDFReal d z)) ↔ _
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_uniformProdPDFReal d).aemeasurable
      (ae_of_all _ (uniformProdPDFReal_nonneg d)),
    ← integrableOn_univ, ← union_compl_self (Ioo (0 : ℝ) 1), integrableOn_union]
  have hcompl : IntegrableOn (fun z : ℝ ↦ uniformProdPDFReal d z • φ z) (Ioo (0 : ℝ) 1)ᶜ :=
    integrableOn_zero.congr_fun
      (fun z hz ↦ by simp [uniformProdPDFReal_of_notMem hz]) measurableSet_Ioo.compl
  have hcongr := integrableOn_congr_fun (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun z ↦ uniformProdPDFReal d z • φ z)
    (g := fun z ↦ ((-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)) • φ z)
    (fun z hz ↦ by dsimp only; rw [uniformProdPDFReal_of_mem hd hz]) measurableSet_Ioo
  exact ⟨fun h ↦ hcongr.mp h.1, fun h ↦ ⟨hcongr.mpr h, hcompl⟩⟩

/-- Integrating `φ` against `uniformProdMeasure d` (`1 ≤ d`) equals integrating
`((-Real.log z) ^ (d - 1) / (d - 1)!) • φ z` over `Set.Ioo 0 1`. -/
theorem integral_uniformProdMeasure_eq {d : ℕ} (hd : 1 ≤ d) (φ : ℝ → E) :
    ∫ z, φ z ∂uniformProdMeasure d =
      ∫ z in Ioo (0 : ℝ) 1, ((-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)) • φ z := by
  rw [uniformProdMeasure_eq_withDensity hd]
  change ∫ z, φ z ∂(volume.withDensity fun z ↦ ENNReal.ofReal (uniformProdPDFReal d z)) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal
      (measurable_uniformProdPDFReal d).aemeasurable
      (ae_of_all _ (uniformProdPDFReal_nonneg d)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 1)
      (fun z hz ↦ by simp [uniformProdPDFReal_of_notMem hz])]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by rw [uniformProdPDFReal_of_mem hd hz]

/-- Interval-integral form of `integral_uniformProdMeasure_eq` over `0..1`. -/
theorem integral_uniformProdMeasure_eq_intervalIntegral {d : ℕ} (hd : 1 ≤ d) (φ : ℝ → E) :
    ∫ z, φ z ∂uniformProdMeasure d =
      ∫ z in (0 : ℝ)..1, ((-Real.log z) ^ (d - 1) / ((d - 1).factorial : ℝ)) • φ z := by
  rw [integral_uniformProdMeasure_eq hd, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Unconditional `lintegral` reduction for `φ (∏ i, u i)` under the product of `ι` standard
uniform laws (`[Fintype ι] [Nonempty ι]`). -/
theorem lintegral_comp_prod_pi_uniformMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ (∏ i : ι, u i) ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((-Real.log z) ^ (Fintype.card ι - 1) /
          ((Fintype.card ι - 1).factorial : ℝ)) * φ z := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [← lintegral_map hφ (measurable_pi_prod ι), map_prod_pi_uniformMeasure_zero_one,
    uniformProdMeasure_eq_withDensity hd,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_uniformProdPDF _) hφ,
    ← setLIntegral_univ, ← union_compl_self (Ioo (0 : ℝ) 1),
    lintegral_union measurableSet_Ioo.compl disjoint_compl_right,
    setLIntegral_eq_zero measurableSet_Ioo.compl (fun z hz ↦ by
      simp [uniformProdPDF_eq_ofReal, uniformProdPDFReal_of_notMem hz]), add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  simp [uniformProdPDF_eq_ofReal, uniformProdPDFReal_of_mem hd hz]

private lemma aeStronglyMeasurable_uniformProd_of_Ioo {E' : Type*} [NormedAddCommGroup E']
    {d : ℕ} (hd : 1 ≤ d) {φ : ℝ → E'} (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    AEStronglyMeasurable φ (uniformProdMeasure d) := by
  rw [uniformProdMeasure_eq_withDensity_restrict_Ioo hd]
  exact hφ.mono_ac (withDensity_absolutelyContinuous _ _)

private lemma aeStronglyMeasurable_map_prod_pi {E' : Type*} [NormedAddCommGroup E']
    {ι : Type*} [Fintype ι] [Nonempty ι] {φ : ℝ → E'}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    AEStronglyMeasurable φ
      ((Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1).map fun u ↦ ∏ i, u i) := by
  rw [map_prod_pi_uniformMeasure_zero_one]
  exact aeStronglyMeasurable_uniformProd_of_Ioo Fintype.card_pos hφ

/-- Integrability equivalence for `φ (∏ i, u i)` under the product of `ι` standard uniform laws
(`[Fintype ι] [Nonempty ι]`). -/
theorem integrable_comp_prod_pi_uniformMeasure_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ℝ → E} (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    Integrable (fun u : ι → ℝ ↦ φ (∏ i : ι, u i))
        (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) ↔
      IntegrableOn (fun z : ℝ ↦
        ((-Real.log z) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) • φ z)
        (Ioo 0 1) := by
  change Integrable (φ ∘ fun u : ι → ℝ ↦ ∏ i, u i) _ ↔ _
  rw [← integrable_map_measure (aeStronglyMeasurable_map_prod_pi hφ)
      (measurable_pi_prod ι).aemeasurable,
    map_prod_pi_uniformMeasure_zero_one, integrable_uniformProdMeasure_iff Fintype.card_pos]

/-- Integral reduction for `φ (∏ i, u i)` under the product of `ι` standard uniform laws
(`[Fintype ι] [Nonempty ι]`). -/
theorem integral_comp_prod_pi_uniformMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ℝ → E} (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    ∫ u, φ (∏ i : ι, u i) ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∫ z in Ioo (0 : ℝ) 1,
        ((-Real.log z) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) • φ z := by
  rw [← integral_map (measurable_pi_prod ι).aemeasurable (aeStronglyMeasurable_map_prod_pi hφ),
    map_prod_pi_uniformMeasure_zero_one, integral_uniformProdMeasure_eq Fintype.card_pos]

/-- Cube integral reduction: integrating `φ (∏ i, u i)` over the closed unit cube
`Set.Icc (0 : ι → ℝ) 1` reduces to a 1-dimensional integral over `0..1`. -/
theorem setIntegral_Icc_comp_prod {ι : Type*} [Fintype ι] [Nonempty ι] {φ : ℝ → E}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    ∫ u in Icc (0 : ι → ℝ) 1, φ (∏ i : ι, u i) =
      ∫ z in (0 : ℝ)..1,
        ((-Real.log z) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) • φ z := by
  rw [← pi_uniformMeasure_zero_one_eq_restrict_Icc, integral_comp_prod_pi_uniformMeasure hφ,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- Reflected cube integral reduction: integrating `φ (∏ i, (1 - x i))` over
`Set.Icc (0 : ι → ℝ) 1` reduces to the same 1-dimensional integral over `0..1`. -/
theorem setIntegral_Icc_comp_prod_one_sub {ι : Type*} [Fintype ι] [Nonempty ι] {φ : ℝ → E}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    ∫ x in Icc (0 : ι → ℝ) 1, φ (∏ i : ι, (1 - x i)) =
      ∫ z in (0 : ℝ)..1,
        ((-Real.log z) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) • φ z := by
  have hm : Measurable (fun x : ι → ℝ ↦ (fun i ↦ 1 - x i)) :=
    measurable_pi_iff.mpr fun _ ↦ by fun_prop
  have hae : AEStronglyMeasurable (fun u : ι → ℝ ↦ φ (∏ i, u i))
      ((Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x (i : ι) ↦ 1 - x i)) := by
    rw [map_one_sub_pi_uniformMeasure_zero_one]
    have hqmp : QuasiMeasurePreserving (fun u : ι → ℝ ↦ ∏ i, u i)
        (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1)
        (uniformProdMeasure (Fintype.card ι)) := by
      rw [← map_prod_pi_uniformMeasure_zero_one (ι := ι)]
      exact (measurable_pi_prod ι).quasiMeasurePreserving _
    exact (aeStronglyMeasurable_uniformProd_of_Ioo Fintype.card_pos hφ).comp_quasiMeasurePreserving
      hqmp
  have href : ∫ x, φ (∏ i : ι, (1 - x i))
      ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ∫ u, φ (∏ i : ι, u i)
      ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure 0 1) := by
    conv_rhs => rw [← map_one_sub_pi_uniformMeasure_zero_one (ι := ι)]
    exact (integral_map hm.aemeasurable hae).symm
  rw [← pi_uniformMeasure_zero_one_eq_restrict_Icc, href, integral_comp_prod_pi_uniformMeasure hφ,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma prod_cube_eq_prod_pi_uniform (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    (volume : Measure ((ι₁ → ℝ) × (ι₂ → ℝ))).restrict
        (Icc (0 : ι₁ → ℝ) 1 ×ˢ Icc (0 : ι₂ → ℝ) 1) =
      (Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    pi_uniformMeasure_zero_one_eq_restrict_Icc, pi_uniformMeasure_zero_one_eq_restrict_Icc]

private lemma map_prod_pi_uniform_prod_eq_withDensity (ι₁ ι₂ : Type*) [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] :
    ((Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
      (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1)).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ (∏ i, p.1 i, ∏ j, p.2 j)) =
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).withDensity (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (uniformProdPDFReal (Fintype.card ι₁) q.1 *
          uniformProdPDFReal (Fintype.card ι₂) q.2)) := by
  have hmap : ((Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
      (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1)).map
        (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ (∏ i, p.1 i, ∏ j, p.2 j)) =
      (uniformProdMeasure (Fintype.card ι₁)).prod (uniformProdMeasure (Fintype.card ι₂)) := by
    rw [← map_prod_pi_uniformMeasure_zero_one (ι := ι₁),
      ← map_prod_pi_uniformMeasure_zero_one (ι := ι₂),
      Measure.map_prod_map _ _ (measurable_pi_prod ι₁) (measurable_pi_prod ι₂)]; rfl
  rw [hmap, uniformProdMeasure_eq_withDensity_restrict_Ioo Fintype.card_pos,
    uniformProdMeasure_eq_withDensity_restrict_Ioo Fintype.card_pos,
    prod_withDensity (measurable_uniformProdPDF _) (measurable_uniformProdPDF _),
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine congrArg _ (funext fun q ↦ ?_)
  simp [uniformProdPDF_eq_ofReal,
    ENNReal.ofReal_mul (uniformProdPDFReal_nonneg (Fintype.card ι₁) q.1)]

/-- Joint two-cube integral reduction for `Φ (∏ i, p.1 i) (∏ j, p.2 j)`. -/
theorem setIntegral_Icc_prod_comp_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] {Φ : ℝ → ℝ → E}
    (hΦ : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Φ q.1 q.2)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ∫ p in Icc (0 : ι₁ → ℝ) 1 ×ˢ Icc (0 : ι₂ → ℝ) 1, Φ (∏ i : ι₁, p.1 i) (∏ j : ι₂, p.2 j) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (uniformProdPDFReal (Fintype.card ι₁) q.1 * uniformProdPDFReal (Fintype.card ι₂) q.2) •
          Φ q.1 q.2 := by
  have hprod_meas : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ (∏ i, p.1 i, ∏ j, p.2 j)) :=
    ((measurable_pi_prod ι₁).comp measurable_fst).prodMk
      ((measurable_pi_prod ι₂).comp measurable_snd)
  have hΦ' : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Φ q.1 q.2)
      (((Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1)).map
          (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ (∏ i, p.1 i, ∏ j, p.2 j))) := by
    rw [map_prod_pi_uniform_prod_eq_withDensity]
    exact hΦ.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [prod_cube_eq_prod_pi_uniform]
  change ∫ p : (ι₁ → ℝ) × (ι₂ → ℝ), (fun q : ℝ × ℝ ↦ Φ q.1 q.2) (∏ i, p.1 i, ∏ j, p.2 j) ∂_ = _
  rw [← integral_map hprod_meas.aemeasurable hΦ', map_prod_pi_uniform_prod_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun q ↦ mul_nonneg (uniformProdPDFReal_nonneg _ _)
        (uniformProdPDFReal_nonneg _ _))]

/-- Joint two-cube integral reduction for reflected products `∏ i, (1 - p.1 i)` and
`∏ j, (1 - p.2 j)`. -/
theorem setIntegral_Icc_prod_comp_prod_one_sub {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] {Φ : ℝ → ℝ → E}
    (hΦ : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Φ q.1 q.2)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))) :
    ∫ p in Icc (0 : ι₁ → ℝ) 1 ×ˢ Icc (0 : ι₂ → ℝ) 1,
        Φ (∏ i : ι₁, (1 - p.1 i)) (∏ j : ι₂, (1 - p.2 j)) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (uniformProdPDFReal (Fintype.card ι₁) q.1 * uniformProdPDFReal (Fintype.card ι₂) q.2) •
          Φ q.1 q.2 := by
  have hm1 : Measurable (fun u : ι₁ → ℝ ↦ (fun i ↦ 1 - u i)) :=
    measurable_pi_iff.mpr fun _ ↦ by fun_prop
  have hm2 : Measurable (fun v : ι₂ → ℝ ↦ (fun j ↦ 1 - v j)) :=
    measurable_pi_iff.mpr fun _ ↦ by fun_prop
  have hprod_meas : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ (∏ i, p.1 i, ∏ j, p.2 j)) :=
    ((measurable_pi_prod ι₁).comp measurable_fst).prodMk
      ((measurable_pi_prod ι₂).comp measurable_snd)
  have href : ((Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
      (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1)).map
        (Prod.map (fun u (i : ι₁) ↦ 1 - u i) (fun v (j : ι₂) ↦ 1 - v j)) =
      (Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1) := by
    rw [← Measure.map_prod_map _ _ hm1 hm2,
      map_one_sub_pi_uniformMeasure_zero_one, map_one_sub_pi_uniformMeasure_zero_one]
  have hae : AEStronglyMeasurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ Φ (∏ i, p.1 i) (∏ j, p.2 j))
      (((Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1)).map
          (Prod.map (fun u (i : ι₁) ↦ 1 - u i) (fun v (j : ι₂) ↦ 1 - v j))) := by
    rw [href]
    have hqmp : QuasiMeasurePreserving (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ (∏ i, p.1 i, ∏ j, p.2 j))
        ((Measure.pi fun _ : ι₁ ↦ TauCeti.Probability.uniformMeasure 0 1).prod
          (Measure.pi fun _ : ι₂ ↦ TauCeti.Probability.uniformMeasure 0 1))
        ((volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).withDensity (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (uniformProdPDFReal (Fintype.card ι₁) q.1 *
            uniformProdPDFReal (Fintype.card ι₂) q.2))) := by
      rw [← map_prod_pi_uniform_prod_eq_withDensity]; exact hprod_meas.quasiMeasurePreserving _
    exact (hΦ.mono_ac (withDensity_absolutelyContinuous _ _)).comp_quasiMeasurePreserving hqmp
  rw [← setIntegral_Icc_prod_comp_prod hΦ, prod_cube_eq_prod_pi_uniform]
  conv_rhs => rw [← href, integral_map (hm1.prodMap hm2).aemeasurable hae]
  rfl

/-- Random-variable expectation reduction for a nonempty finite independent family of standard
uniform variables `U i ∼ U(0, 1)`. -/
theorem iIndepFun.integral_comp_prod_uniformMeasure_zero_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {U : ι → Ω → ℝ} (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) {φ : ℝ → E}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1))) :
    ∫ ω, φ (∏ i : ι, U i ω) ∂P =
      ∫ z in (0 : ℝ)..1,
        ((-Real.log z) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) • φ z := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hlaw := hindep.hasLaw_prod_uniformMeasure_zero_one hU
  change ∫ ω, (φ ∘ fun ω ↦ ∏ i : ι, U i ω) ω ∂P = _
  rw [hlaw.integral_comp (aeStronglyMeasurable_uniformProd_of_Ioo hd hφ),
    integral_uniformProdMeasure_eq_intervalIntegral hd]

end Transfer

/-! #### Moments of `uniformProdMeasure` -/

/-- For `1 ≤ d`, `z ↦ z ^ q` is integrable under `uniformProdMeasure d` if and only if `-1 < q`. -/
@[simp]
theorem integrable_rpow_uniformProdMeasure_iff {d : ℕ} (hd : 1 ≤ d) (q : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ q) (uniformProdMeasure d) ↔ -1 < q := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd]
  exact integrable_rpow_map_exp_neg_gammaMeasure_iff (Nat.cast_pos.mpr hd) one_pos q

/-- For every `d : ℕ` (including `d = 0`) and `-1 < q`, the `q`-th real-power moment of
`uniformProdMeasure d` is `((1 + q) ^ d)⁻¹`. -/
theorem integral_rpow_uniformProdMeasure (d : ℕ) {q : ℝ} (hq : -1 < q) :
    ∫ z : ℝ, z ^ q ∂uniformProdMeasure d = ((1 + q) ^ d)⁻¹ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [uniformProdMeasure_zero]
  · rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd,
      integral_rpow_map_exp_neg_gammaMeasure (Nat.cast_pos.mpr hd) one_pos hq,
      one_div, Real.inv_rpow (by linarith), Real.rpow_natCast]

/-- For every `d n : ℕ`, the `n`-th raw moment of `uniformProdMeasure d` is
`((n + 1 : ℝ) ^ d)⁻¹`. -/
@[simp]
theorem integral_pow_uniformProdMeasure (d n : ℕ) :
    ∫ z : ℝ, z ^ n ∂uniformProdMeasure d = ((n + 1 : ℝ) ^ d)⁻¹ := by
  have h := integral_rpow_uniformProdMeasure d (q := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [Real.rpow_natCast, add_comm] using h

/-- The mean of `uniformProdMeasure d` is `((2 : ℝ) ^ d)⁻¹`. -/
@[simp]
theorem integral_id_uniformProdMeasure (d : ℕ) :
    ∫ z : ℝ, z ∂uniformProdMeasure d = ((2 : ℝ) ^ d)⁻¹ := by
  have h := integral_pow_uniformProdMeasure d 1
  simp only [pow_one, Nat.cast_one] at h
  norm_num only at h
  exact h

/-- The second raw moment of `uniformProdMeasure d` is `((3 : ℝ) ^ d)⁻¹`. -/
theorem integral_sq_uniformProdMeasure (d : ℕ) :
    ∫ z : ℝ, z ^ 2 ∂uniformProdMeasure d = ((3 : ℝ) ^ d)⁻¹ := by
  have h := integral_pow_uniformProdMeasure d 2
  simp only [Nat.cast_ofNat] at h
  norm_num only at h
  exact h

/-- The variance of `uniformProdMeasure d` is `((3 : ℝ) ^ d)⁻¹ - ((4 : ℝ) ^ d)⁻¹`. -/
@[simp]
theorem variance_id_uniformProdMeasure (d : ℕ) :
    Var[id; uniformProdMeasure d] = ((3 : ℝ) ^ d)⁻¹ - ((4 : ℝ) ^ d)⁻¹ := by
  have hmem : MemLp id 2 (uniformProdMeasure d) := by
    refine (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).2 ?_
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_mem_Ioc_uniformProdMeasure d] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)]; nlinarith [hz.1, hz.2]
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq, integral_sq_uniformProdMeasure, integral_id_uniformProdMeasure]
  have hpow : (((2 : ℝ) ^ d)⁻¹) ^ 2 = ((4 : ℝ) ^ d)⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  rw [hpow]

/-- For `1 ≤ d`, `z ↦ (-Real.log z) ^ p` is integrable under `uniformProdMeasure d` if and only if
`-(d : ℝ) < p`. -/
@[simp]
theorem integrable_neg_log_rpow_uniformProdMeasure_iff {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    Integrable (fun z : ℝ ↦ (-Real.log z) ^ p) (uniformProdMeasure d) ↔ -(d : ℝ) < p := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd]
  exact integrable_neg_log_rpow_map_exp_neg_gammaMeasure_iff (Nat.cast_pos.mpr hd) one_pos p

/-- For `1 ≤ d` and `-(d : ℝ) < p`, `∫ z, (-Real.log z) ^ p ∂uniformProdMeasure d` equals
`Real.Gamma (d + p) / (d - 1)!`. -/
theorem integral_neg_log_rpow_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) < p) :
    ∫ z : ℝ, (-Real.log z) ^ p ∂uniformProdMeasure d =
      Real.Gamma ((d : ℝ) + p) / ((d - 1).factorial : ℝ) := by
  rw [uniformProdMeasure_eq_map_exp_neg_gammaMeasure hd,
    integral_neg_log_rpow_map_exp_neg_gammaMeasure (Nat.cast_pos.mpr hd) one_pos hp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp [Real.Gamma_nat_eq_factorial]

/-- Exact binomial expansion for `∫ z, (1 - z) ^ k ∂uniformProdMeasure d` for all `d k : ℕ`. -/
theorem integral_one_sub_pow_uniformProdMeasure (d k : ℕ) :
    ∫ z : ℝ, (1 - z) ^ k ∂uniformProdMeasure d =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) / ((j + 1 : ℝ) ^ d) := by
  have hpow_int (j : ℕ) :
      Integrable (fun z : ℝ ↦ (-1 : ℝ) ^ j * (k.choose j : ℝ) * z ^ j) (uniformProdMeasure d) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_mem_Ioc_uniformProdMeasure d] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1.le j)]; exact pow_le_one₀ hz.1.le hz.2
  have hexp (z : ℝ) : (1 - z) ^ k =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * z ^ j := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ hpow_int j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_pow_uniformProdMeasure, div_eq_mul_inv]

/-- Interval-integral evaluation of `∫ z in 0..1, (1 - z) ^ k * (-Real.log z) ^ m / m!` for all
`m k : ℕ`. -/
theorem intervalIntegral_one_sub_pow_mul_neg_log_pow_div_factorial (m k : ℕ) :
    ∫ z in (0 : ℝ)..1, (1 - z) ^ k * (-Real.log z) ^ m / (m.factorial : ℝ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) / ((j + 1 : ℝ) ^ (m + 1)) := by
  have hd : 1 ≤ m + 1 := Nat.succ_pos m
  have h := integral_one_sub_pow_uniformProdMeasure (m + 1) k
  rw [integral_uniformProdMeasure_eq_intervalIntegral hd] at h
  simp only [Nat.add_sub_cancel, smul_eq_mul] at h
  rw [← h]; refine intervalIntegral.integral_congr fun z _ ↦ ?_; ring

/-- Unit-cube Pareto-record expectation identity: for any nonempty finite index type `ι` and
`k : ℕ`, `∫ x in Set.Icc (0 : ι → ℝ) 1, (1 - ∏ i, (1 - x i)) ^ k` reduces to
`((Fintype.card ι - 1)!)⁻¹ * ∫ z in 0..1, (1 - z) ^ k * (-Real.log z) ^ (Fintype.card ι - 1)`. -/
theorem setIntegral_Icc_one_sub_prod_one_sub_pow {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℕ) :
    ∫ x in Icc (0 : ι → ℝ) 1, (1 - ∏ i : ι, (1 - x i)) ^ k =
      ((Fintype.card ι - 1).factorial : ℝ)⁻¹ *
        ∫ z in (0 : ℝ)..1, (1 - z) ^ k * (-Real.log z) ^ (Fintype.card ι - 1) := by
  have h := setIntegral_Icc_comp_prod_one_sub (ι := ι) (φ := fun z : ℝ ↦ (1 - z) ^ k) (by fun_prop)
  simp only [smul_eq_mul] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_; ring

end ReductionAndMoments

/-! ### 7. Active Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: at order `2` and `z = 1 / 2`, `cdf (uniformProdMeasure 2) (1 / 2)` equals
`(1 + Real.log 2) / 2`. -/
theorem cdf_uniformProdMeasure_two_half :
    cdf (uniformProdMeasure 2) (1 / 2) = (1 + Real.log 2) / 2 := by
  rw [cdf_uniformProdMeasure_of_mem_Ioc (by decide) ⟨by norm_num, by norm_num⟩]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, one_div, Real.log_inv]
  ring

/-- Positive witness: at order `2`, `∫ z, (1 - z) ∂uniformProdMeasure 2 = 3 / 4`. -/
theorem integral_one_sub_uniformProdMeasure_two :
    ∫ z : ℝ, (1 - z) ∂uniformProdMeasure 2 = 3 / 4 := by
  have h := integral_one_sub_pow_uniformProdMeasure 2 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h; exact h

/-- Positive witness: at order `2`, `Var[id; uniformProdMeasure 2] = 7 / 144`. -/
theorem variance_id_uniformProdMeasure_two :
    Var[id; uniformProdMeasure 2] = 7 / 144 := by
  rw [variance_id_uniformProdMeasure]; norm_num

/-- Sharpness witness for `-1 < q`: for `1 ≤ d`, `z ↦ z⁻¹` is not
`uniformProdMeasure d`-integrable. -/
theorem not_integrable_inv_uniformProdMeasure {d : ℕ} (hd : 1 ≤ d) :
    ¬ Integrable (fun z : ℝ ↦ z⁻¹) (uniformProdMeasure d) := by
  have heq : (fun z : ℝ ↦ z⁻¹) =ᵐ[uniformProdMeasure d] fun z : ℝ ↦ z ^ (-1 : ℝ) := by
    filter_upwards [ae_mem_Ioo_uniformProdMeasure hd] with z _; rw [Real.rpow_neg_one]
  rw [integrable_congr heq, integrable_rpow_uniformProdMeasure_iff hd (-1)]; exact lt_irrefl _

/-- Sharpness witness for `1 ≤ d`: at `d = 0`, `z ↦ z⁻¹` IS integrable under
`uniformProdMeasure 0 = Measure.dirac 1`. -/
theorem integrable_inv_uniformProdMeasure_zero :
    Integrable (fun z : ℝ ↦ z⁻¹) (uniformProdMeasure 0) := by
  rw [uniformProdMeasure_zero]; exact integrable_dirac (by simp)

/-- Concrete `iIndepFun` witness on `Fin 2 → ℝ`: `u 0 * u 1` under the product of two `U(0, 1)`
laws has law `uniformProdMeasure 2`. -/
theorem hasLaw_mul_pi_fin_two_uniformProdMeasure :
    HasLaw (fun u : Fin 2 → ℝ ↦ u 0 * u 1) (uniformProdMeasure 2)
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  have hindep := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1)
    (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hlaw := hindep.hasLaw_prod_uniformMeasure_zero_one
    (fun i ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw)
  simpa [Fin.prod_univ_two] using hlaw

end Witnesses

end ProbabilityTheory

end
