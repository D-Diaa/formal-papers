module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalised Gauss Invariant Measures, Functional Equation, and Measure-Preserving Dynamics

This module constructs the one-parameter family of generalised Gauss densities `ρ_α`, cumulative
distribution functions `G_α`, and Borel probability measures `μ_α` supported on `[0, 1]`, proves
Gauss's telescoping logarithmic functional equation, and establishes exact Borel invariance of
`μ_N` under the generalised Gauss map `T_N` (`N ≥ 1`) together with the stationary
Gauss–Kuzmin–Lévy partial-quotient digit law.

## Main declarations

- `GenContFract.genGaussNormConst`, `GenContFract.genGaussDensity`, `GenContFract.gaussDensity`,
  `GenContFract.genGaussCDF`, `GenContFract.gaussCDF`, `GenContFract.genGaussMeasure`,
  `GenContFract.gaussMeasure`: normalizing constant, densities, cumulative distribution functions,
  and Borel probability measures supported on `[0, 1]`.
- `GenContFract.setIntegral_inv_add_Icc`, `GenContFract.setIntegral_inv_add_Ioc`,
  `GenContFract.setIntegral_inv_add_Icc_eq_log_div`,
  `GenContFract.setIntegral_inv_add_Ioc_eq_log_div`, `GenContFract.setIntegral_genGaussDensity_Icc`,
  `GenContFract.isProbabilityMeasure_genGaussMeasure`, `GenContFract.hasSum_genGaussCDF_sub`,
  `GenContFract.tsum_genGaussCDF_sub`: exact interval integrals, probability normalization
  (`0 < α`), and Gauss's telescoping logarithmic functional equation.
- `GenContFract.measurePreserving_genGaussMap`,
  `GenContFract.measurePreserving_iterate_genGaussMap`, `GenContFract.measurePreserving_gaussMap`,
  `GenContFract.genGaussMeasure_real_genGaussDigit_iterate_eq`,
  `GenContFract.gaussMeasure_real_gaussDigit_iterate_eq`: exact invariance under `genGaussMap N`
  (`1 ≤ N`) and the stationary Gauss–Kuzmin–Lévy partial-quotient digit distribution.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

section DensityAndCDF

/-- The normalizing constant `c_α = (Real.log (1 + 1 / α))⁻¹` of the generalised Gauss density at
scale parameter `α`. -/
noncomputable def genGaussNormConst (α : ℝ) : ℝ :=
  (Real.log (1 + 1 / α))⁻¹

/-- Definitional unfolding of `GenContFract.genGaussNormConst`. -/
theorem genGaussNormConst_def (α : ℝ) : genGaussNormConst α = (Real.log (1 + 1 / α))⁻¹ := by rfl

/-- At scale parameter `0`, `genGaussNormConst 0 = 0`. -/
@[simp, grind =]
theorem genGaussNormConst_zero : genGaussNormConst 0 = 0 := by simp [genGaussNormConst]

/-- At unit scale `1`, `genGaussNormConst 1 = (Real.log 2)⁻¹`. -/
@[simp, grind =]
theorem genGaussNormConst_one : genGaussNormConst 1 = (Real.log 2)⁻¹ := by
  rw [genGaussNormConst_def]
  norm_num

private lemma log_one_add_one_div_pos {α : ℝ} (hα : 0 < α) :
    0 < Real.log (1 + 1 / α) :=
  Real.log_pos (by linarith [one_div_pos.mpr hα])

/-- For `0 < α`, the normalizing constant `genGaussNormConst α` is strictly positive. -/
theorem genGaussNormConst_pos {α : ℝ} (hα : 0 < α) : 0 < genGaussNormConst α :=
  inv_pos.mpr (log_one_add_one_div_pos hα)

/-- For `0 ≤ α`, the normalizing constant `genGaussNormConst α` is nonnegative. -/
theorem genGaussNormConst_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ genGaussNormConst α := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp
  · exact (genGaussNormConst_pos hpos).le

/-- For `0 < α`, `genGaussNormConst α` is nonzero. -/
theorem genGaussNormConst_ne_zero {α : ℝ} (hα : 0 < α) : genGaussNormConst α ≠ 0 :=
  (genGaussNormConst_pos hα).ne'

/-- Normalization cancellation `genGaussNormConst α * Real.log (1 + 1 / α) = 1` for `0 < α`. -/
theorem genGaussNormConst_mul_log {α : ℝ} (hα : 0 < α) :
    genGaussNormConst α * Real.log (1 + 1 / α) = 1 :=
  inv_mul_cancel₀ (log_one_add_one_div_pos hα).ne'

/-- The generalised Gauss density `ρ_α(x) = c_α / (α + x)` at scale parameter `α`. -/
noncomputable def genGaussDensity (α x : ℝ) : ℝ :=
  genGaussNormConst α / (α + x)

/-- Definitional unfolding of `GenContFract.genGaussDensity`. -/
theorem genGaussDensity_def (α x : ℝ) : genGaussDensity α x = genGaussNormConst α / (α + x) := by
  rfl

/-- Explicit product-inverse formula for `genGaussDensity α x`. -/
theorem genGaussDensity_eq (α x : ℝ) :
    genGaussDensity α x = (Real.log (1 + 1 / α) * (α + x))⁻¹ := by
  rw [genGaussDensity_def, genGaussNormConst_def, div_eq_mul_inv, mul_inv]

/-- At scale parameter `0`, the generalised Gauss density vanishes identically. -/
@[simp, grind =]
theorem zero_genGaussDensity (x : ℝ) : genGaussDensity 0 x = 0 := by simp [genGaussDensity]

/-- For `0 < α` and `-α < x`, `genGaussDensity α x` is strictly positive. -/
theorem genGaussDensity_pos_of_neg_lt {α x : ℝ} (hα : 0 < α) (hx : -α < x) :
    0 < genGaussDensity α x :=
  div_pos (genGaussNormConst_pos hα) (by linarith)

/-- For `0 < α` and `0 ≤ x`, `genGaussDensity α x` is strictly positive. -/
theorem genGaussDensity_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 < genGaussDensity α x :=
  genGaussDensity_pos_of_neg_lt hα (by linarith)

/-- For `0 < α` and `0 ≤ x`, `genGaussDensity α x` is nonnegative. -/
theorem genGaussDensity_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 ≤ genGaussDensity α x :=
  (genGaussDensity_pos hα hx).le

/-- Global Borel measurability of `genGaussDensity α`. -/
theorem measurable_genGaussDensity (α : ℝ) : Measurable (genGaussDensity α) := by
  have h : genGaussDensity α = fun x ↦ genGaussNormConst α / (α + x) :=
    funext (genGaussDensity_def α)
  rw [h]
  exact measurable_const.div (measurable_const.add measurable_id)

/-- For `0 < α`, `genGaussDensity α` is continuous on `[0, ∞)`. -/
theorem continuousOn_genGaussDensity_Ici {α : ℝ} (hα : 0 < α) :
    ContinuousOn (genGaussDensity α) (Ici 0) :=
  continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx ↦ by
    linarith [mem_Ici.mp hx]

/-- For `0 < α` and `0 ≤ a`, `genGaussDensity α` is continuous on `[a, b]`. -/
theorem continuousOn_genGaussDensity_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ContinuousOn (genGaussDensity α) (Icc a b) :=
  (continuousOn_genGaussDensity_Ici hα).mono fun _ hx ↦ ha.trans hx.1

/-- For `0 < α`, `genGaussDensity α` is continuous on `[0, 1]`. -/
theorem continuousOn_genGaussDensity_unit {α : ℝ} (hα : 0 < α) :
    ContinuousOn (genGaussDensity α) (Icc 0 1) :=
  continuousOn_genGaussDensity_Icc hα le_rfl

/-- For `0 < α` and `0 ≤ a`, `genGaussDensity α` is Lebesgue integrable on `[a, b]`. -/
theorem integrableOn_genGaussDensity_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    IntegrableOn (genGaussDensity α) (Icc a b) volume :=
  (continuousOn_genGaussDensity_Icc hα ha).integrableOn_Icc

/-- For `0 < α` and `0 ≤ a`, `genGaussDensity α` is Lebesgue integrable on `(a, b]`. -/
theorem integrableOn_genGaussDensity_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    IntegrableOn (genGaussDensity α) (Ioc a b) volume :=
  (integrableOn_genGaussDensity_Icc hα ha).mono_set Ioc_subset_Icc_self

/-- For `0 < α`, `genGaussDensity α` is Lebesgue integrable on `[0, 1]`. -/
theorem integrableOn_genGaussDensity_unit {α : ℝ} (hα : 0 < α) :
    IntegrableOn (genGaussDensity α) (Icc 0 1) volume :=
  integrableOn_genGaussDensity_Icc hα le_rfl

/-- Gauss's classical invariant density `ρ_1(x) = ((Real.log 2) * (1 + x))⁻¹`. -/
noncomputable def gaussDensity (x : ℝ) : ℝ :=
  genGaussDensity 1 x

/-- Definitional unfolding of `GenContFract.gaussDensity`. -/
theorem gaussDensity_def (x : ℝ) : gaussDensity x = genGaussDensity 1 x := by rfl

/-- Explicit formula `gaussDensity x = (Real.log 2 * (1 + x))⁻¹`. -/
theorem gaussDensity_eq {x : ℝ} : gaussDensity x = (Real.log 2 * (1 + x))⁻¹ := by
  rw [gaussDensity_def, genGaussDensity_eq]
  norm_num

/-- Quotient form `gaussDensity x = 1 / (Real.log 2 * (1 + x))`. -/
theorem gaussDensity_eq_one_div {x : ℝ} : gaussDensity x = 1 / (Real.log 2 * (1 + x)) := by
  rw [gaussDensity_eq, one_div]

/-- For `0 ≤ x`, `gaussDensity x` is strictly positive. -/
theorem gaussDensity_pos {x : ℝ} (hx : 0 ≤ x) : 0 < gaussDensity x :=
  genGaussDensity_pos zero_lt_one hx

/-- For `0 ≤ x`, `gaussDensity x` is nonnegative. -/
theorem gaussDensity_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussDensity x :=
  genGaussDensity_nonneg zero_lt_one hx

/-- Global Borel measurability of `gaussDensity`. -/
theorem measurable_gaussDensity : Measurable gaussDensity :=
  measurable_genGaussDensity 1

/-- The generalised Gauss cumulative distribution function
`G_α(x) = Real.log (1 + x / α) / Real.log (1 + 1 / α)`. -/
noncomputable def genGaussCDF (α x : ℝ) : ℝ :=
  Real.log (1 + x / α) / Real.log (1 + 1 / α)

/-- Definitional unfolding of `GenContFract.genGaussCDF`. -/
theorem genGaussCDF_def (α x : ℝ) :
    genGaussCDF α x = Real.log (1 + x / α) / Real.log (1 + 1 / α) := by rfl

/-- Product form `genGaussCDF α x = genGaussNormConst α * Real.log (1 + x / α)`. -/
theorem genGaussCDF_eq_mul_normConst (α x : ℝ) :
    genGaussCDF α x = genGaussNormConst α * Real.log (1 + x / α) := by
  rw [genGaussCDF_def, genGaussNormConst_def, div_eq_inv_mul]

/-- Logarithmic difference form `genGaussCDF α x = c_α * (log (α + x) - log α)` for `0 < α` and
`-α < x`. -/
theorem genGaussCDF_eq_mul_log_sub {α x : ℝ} (hα : 0 < α) (hx : -α < x) :
    genGaussCDF α x = genGaussNormConst α * (Real.log (α + x) - Real.log α) := by
  have hα0 : α ≠ 0 := hα.ne'
  have hαx : 0 < α + x := by linarith
  rw [genGaussCDF_eq_mul_normConst]
  congr 1
  have h1 : 1 + x / α = (α + x) / α := by field_simp
  rw [h1, Real.log_div hαx.ne' hα0]

/-- Value of `genGaussCDF α` at `0`: `genGaussCDF α 0 = 0`. -/
@[simp, grind =]
theorem genGaussCDF_zero (α : ℝ) : genGaussCDF α 0 = 0 := by simp [genGaussCDF]

/-- At scale parameter `0`, the generalised Gauss CDF vanishes identically. -/
@[simp, grind =]
theorem zero_genGaussCDF (x : ℝ) : genGaussCDF 0 x = 0 := by simp [genGaussCDF]

/-- Normalization `genGaussCDF α 1 = 1` for `0 < α`. -/
theorem genGaussCDF_one {α : ℝ} (hα : 0 < α) : genGaussCDF α 1 = 1 :=
  div_self (log_one_add_one_div_pos hα).ne'

/-- For `0 < α`, `genGaussCDF α` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_genGaussCDF_Ici {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (genGaussCDF α) (Ici 0) := by
  intro x hx y _ hxy
  rw [genGaussCDF_def, genGaussCDF_def]
  refine div_lt_div_of_pos_right ?_ (log_one_add_one_div_pos hα)
  have hxpos : 0 < 1 + x / α := by
    have : 0 ≤ x / α := div_nonneg hx hα.le
    linarith
  exact Real.log_lt_log hxpos (by linarith [div_lt_div_of_pos_right hxy hα])

/-- For `0 < α`, `genGaussCDF α` is monotone on `[0, ∞)`. -/
theorem monotoneOn_genGaussCDF_Ici {α : ℝ} (hα : 0 < α) :
    MonotoneOn (genGaussCDF α) (Ici 0) :=
  (strictMonoOn_genGaussCDF_Ici hα).monotoneOn

/-- For `0 < α` and `0 ≤ x`, `genGaussCDF α x` is nonnegative. -/
theorem genGaussCDF_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 ≤ genGaussCDF α x := by
  rw [← genGaussCDF_zero α]
  exact monotoneOn_genGaussCDF_Ici hα le_rfl hx hx

/-- For `0 < α` and `0 < x`, `genGaussCDF α x` is strictly positive. -/
theorem genGaussCDF_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < genGaussCDF α x := by
  rw [← genGaussCDF_zero α]
  exact strictMonoOn_genGaussCDF_Ici hα le_rfl hx.le hx

/-- For `0 < α` and `x ∈ [0, 1]`, `genGaussCDF α x ≤ 1`. -/
theorem genGaussCDF_le_one {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    genGaussCDF α x ≤ 1 := by
  rw [← genGaussCDF_one hα]
  exact monotoneOn_genGaussCDF_Ici hα hx.1 zero_le_one hx.2

/-- For `0 < α` and `x ∈ [0, 1]`, `genGaussCDF α x ∈ [0, 1]`. -/
theorem genGaussCDF_mem_Icc {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    genGaussCDF α x ∈ Icc (0 : ℝ) 1 :=
  ⟨genGaussCDF_nonneg hα hx.1, genGaussCDF_le_one hα hx⟩

/-- Derivative identity `G_α'(x) = ρ_α(x)` for `0 < α` and `-α < x`. -/
theorem hasDerivAt_genGaussCDF {α x : ℝ} (hα : 0 < α) (hx : -α < x) :
    HasDerivAt (genGaussCDF α) (genGaussDensity α x) x := by
  have hα0 : α ≠ 0 := hα.ne'
  have hpos : 0 < 1 + x / α := by
    have : 0 < (α + x) / α := div_pos (by linarith) hα
    have heq : 1 + x / α = (α + x) / α := by field_simp
    rwa [heq]
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t / α) (1 / α) x := by
    simpa using (hasDerivAt_id x).div_const α |>.const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t / α)) ((1 / α) / (1 + x / α)) x :=
    hinner.log hpos.ne'
  have hsimp : genGaussNormConst α * ((1 / α) / (1 + x / α)) = genGaussDensity α x := by
    rw [genGaussDensity_def]
    have hax : α + x ≠ 0 := by linarith
    field_simp
  rw [← hsimp, (funext (genGaussCDF_eq_mul_normConst α) :
    genGaussCDF α = fun t ↦ genGaussNormConst α * Real.log (1 + t / α))]
  exact hlog.const_mul (genGaussNormConst α)

/-- Gauss's classical cumulative distribution function `G_1(x) = Real.log (1 + x) / Real.log 2`. -/
noncomputable def gaussCDF (x : ℝ) : ℝ :=
  genGaussCDF 1 x

/-- Definitional unfolding of `GenContFract.gaussCDF`. -/
theorem gaussCDF_def (x : ℝ) : gaussCDF x = genGaussCDF 1 x := by rfl

/-- Explicit logarithmic formula `gaussCDF x = Real.log (1 + x) / Real.log 2`. -/
theorem gaussCDF_eq {x : ℝ} : gaussCDF x = Real.log (1 + x) / Real.log 2 := by
  rw [gaussCDF_def, genGaussCDF_def]
  norm_num

/-- Value of `gaussCDF` at `0`: `gaussCDF 0 = 0`. -/
@[simp, grind =]
theorem gaussCDF_zero : gaussCDF 0 = 0 :=
  genGaussCDF_zero 1

/-- Value of `gaussCDF` at `1`: `gaussCDF 1 = 1`. -/
@[simp, grind =]
theorem gaussCDF_one : gaussCDF 1 = 1 :=
  genGaussCDF_one zero_lt_one

/-- `gaussCDF` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_gaussCDF_Ici : StrictMonoOn gaussCDF (Ici 0) :=
  strictMonoOn_genGaussCDF_Ici zero_lt_one

/-- For `0 ≤ x`, `gaussCDF x` is nonnegative. -/
theorem gaussCDF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussCDF x :=
  genGaussCDF_nonneg zero_lt_one hx

/-- For `x ∈ [0, 1]`, `gaussCDF x ≤ 1`. -/
theorem gaussCDF_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : gaussCDF x ≤ 1 :=
  genGaussCDF_le_one zero_lt_one hx

/-- The generalised Gauss Borel measure `μ_α` on `ℝ`, supported on `[0, 1]` with Lebesgue density
`genGaussDensity α`. -/
noncomputable def genGaussMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (genGaussDensity α x)

/-- Definitional unfolding of `GenContFract.genGaussMeasure`. -/
theorem genGaussMeasure_def (α : ℝ) :
    genGaussMeasure α =
      (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (genGaussDensity α x) := by
  rfl

/-- Gauss's classical invariant Borel probability measure `μ_1` on `ℝ`, supported on `[0, 1]` with
density `((Real.log 2) * (1 + x))⁻¹`. -/
noncomputable def gaussMeasure : Measure ℝ :=
  genGaussMeasure 1

/-- Definitional unfolding of `GenContFract.gaussMeasure`. -/
theorem gaussMeasure_def : gaussMeasure = genGaussMeasure 1 := by rfl

end DensityAndCDF

section IntegralsAndProbability

/-- Exact integral of `(α + t)⁻¹` over `(a, b]` (`0 < α`, `0 ≤ a ≤ b`). -/
theorem setIntegral_inv_add_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Ioc a b, (α + t)⁻¹ = Real.log (α + b) - Real.log (α + a) := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.log (α + t))
    (fun t ht ↦ ?_) ?_
  · rw [uIcc_of_le hab] at ht
    have hpos : 0 < α + t := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).const_add α).log hpos.ne'
  · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
    dsimp
    linarith [ht.1]

/-- Exact integral of `(α + t)⁻¹` over `[a, b]` (`0 < α`, `0 ≤ a ≤ b`). -/
theorem setIntegral_inv_add_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Icc a b, (α + t)⁻¹ = Real.log (α + b) - Real.log (α + a) := by
  rw [integral_Icc_eq_integral_Ioc, setIntegral_inv_add_Ioc hα ha hab]

/-- Logarithmic-ratio form of `setIntegral_inv_add_Icc`. -/
theorem setIntegral_inv_add_Icc_eq_log_div {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Icc a b, (α + t)⁻¹ = Real.log ((α + b) / (α + a)) := by
  rw [setIntegral_inv_add_Icc hα ha hab, Real.log_div (by linarith) (by linarith)]

/-- Logarithmic-ratio form of `setIntegral_inv_add_Ioc`. -/
theorem setIntegral_inv_add_Ioc_eq_log_div {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Ioc a b, (α + t)⁻¹ = Real.log ((α + b) / (α + a)) := by
  rw [integral_Icc_eq_integral_Ioc.symm, setIntegral_inv_add_Icc_eq_log_div hα ha hab]

/-- Fundamental theorem of calculus for `genGaussDensity` over `[a, b]` (`0 < α`, `0 ≤ a ≤ b`). -/
theorem setIntegral_genGaussDensity_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Icc a b, genGaussDensity α t = genGaussCDF α b - genGaussCDF α a := by
  have heq : genGaussDensity α = fun t : ℝ ↦ genGaussNormConst α * (α + t)⁻¹ :=
    funext fun t ↦ div_eq_mul_inv (genGaussNormConst α) (α + t)
  rw [heq, integral_const_mul, setIntegral_inv_add_Icc hα ha hab,
    genGaussCDF_eq_mul_log_sub hα (by linarith : -α < b),
    genGaussCDF_eq_mul_log_sub hα (by linarith : -α < a)]
  ring

/-- Fundamental theorem of calculus for `genGaussDensity` over `(a, b]` (`0 < α`, `0 ≤ a ≤ b`). -/
theorem setIntegral_genGaussDensity_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in Ioc a b, genGaussDensity α t = genGaussCDF α b - genGaussCDF α a := by
  rw [← integral_Icc_eq_integral_Ioc, setIntegral_genGaussDensity_Icc hα ha hab]

/-- Probability normalization `∫ t in [0, 1], genGaussDensity α t = 1` for `0 < α`. -/
theorem setIntegral_genGaussDensity_unit {α : ℝ} (hα : 0 < α) :
    ∫ t in Icc (0 : ℝ) 1, genGaussDensity α t = 1 := by
  rw [setIntegral_genGaussDensity_Icc hα le_rfl zero_le_one, genGaussCDF_one hα, genGaussCDF_zero,
    sub_zero]

/-- Classical normalization `∫ t in [0, 1], gaussDensity t = 1`. -/
theorem setIntegral_gaussDensity_unit :
    ∫ t in Icc (0 : ℝ) 1, gaussDensity t = 1 :=
  setIntegral_genGaussDensity_unit zero_lt_one

/-- Evaluation of `genGaussMeasure α` on a Borel set `A` as the `ENNReal.ofReal` integral of
`genGaussDensity α` over `A ∩ [0, 1]` (`0 < α`). -/
theorem genGaussMeasure_apply {α : ℝ} (hα : 0 < α) {A : Set ℝ} (hA : MeasurableSet A) :
    genGaussMeasure α A = ENNReal.ofReal (∫ t in A ∩ Icc 0 1, genGaussDensity α t) := by
  rw [genGaussMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hint : Integrable (genGaussDensity α) (volume.restrict (A ∩ Icc 0 1)) :=
    (integrableOn_genGaussDensity_unit hα).mono_set inter_subset_right
  have hnn : 0 ≤ᵐ[volume.restrict (A ∩ Icc 0 1)] genGaussDensity α :=
    ae_restrict_of_forall_mem (hA.inter measurableSet_Icc) fun _ ht ↦
      genGaussDensity_nonneg hα ht.2.1
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

/-- Real-valued evaluation of `(genGaussMeasure α).real A` on a Borel set `A` as the Lebesgue
integral of `genGaussDensity α` over `A ∩ [0, 1]` (`0 < α`). -/
theorem genGaussMeasure_real_apply {α : ℝ} (hα : 0 < α) {A : Set ℝ} (hA : MeasurableSet A) :
    (genGaussMeasure α).real A = ∫ t in A ∩ Icc 0 1, genGaussDensity α t := by
  rw [measureReal_def, genGaussMeasure_apply hα hA]
  exact ENNReal.toReal_ofReal <|
    setIntegral_nonneg (hA.inter measurableSet_Icc) fun _ ht ↦ genGaussDensity_nonneg hα ht.2.1

/-- At `α = 0`, `genGaussMeasure 0` is the zero measure. -/
@[simp, grind =]
theorem genGaussMeasure_zero_left : genGaussMeasure 0 = 0 := by
  simp [genGaussMeasure]

/-- For `0 < α`, `genGaussMeasure α` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_genGaussMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (genGaussMeasure α) := by
  refine ⟨?_⟩
  rw [genGaussMeasure_apply hα MeasurableSet.univ, univ_inter,
    setIntegral_genGaussDensity_unit hα, ENNReal.ofReal_one]

/-- Gauss's classical invariant measure `gaussMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussMeasure : IsProbabilityMeasure gaussMeasure :=
  isProbabilityMeasure_genGaussMeasure zero_lt_one

/-- Non-vacuity and non-tautology witness: `genGaussMeasure α` is a probability measure for some
`α : ℝ` (`α = 1`) and fails to be a probability measure for another (`α = 0`). -/
theorem exists_isProbabilityMeasure_genGaussMeasure_and_not :
    (∃ α : ℝ, IsProbabilityMeasure (genGaussMeasure α)) ∧
      ∃ α : ℝ, ¬ IsProbabilityMeasure (genGaussMeasure α) := by
  refine ⟨⟨1, isProbabilityMeasure_genGaussMeasure zero_lt_one⟩, ⟨0, fun h ↦ ?_⟩⟩
  have huniv := h.measure_univ
  rw [genGaussMeasure_zero_left, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact zero_ne_one huniv

/-- `genGaussMeasure α` assigns measure `0` to the complement of `[0, 1]`. -/
@[simp, grind =]
theorem genGaussMeasure_compl_Icc (α : ℝ) : genGaussMeasure α (Icc 0 1)ᶜ = 0 := by
  rw [genGaussMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- `(genGaussMeasure α).real` assigns `0` to the complement of `[0, 1]`. -/
@[simp, grind =]
theorem genGaussMeasure_real_compl_Icc (α : ℝ) : (genGaussMeasure α).real (Icc 0 1)ᶜ = 0 := by
  simp [measureReal_def]

/-- Restriction of `genGaussMeasure α` to `[0, 1]` leaves every set's measure unchanged. -/
theorem genGaussMeasure_inter_Icc (α : ℝ) (S : Set ℝ) :
    genGaussMeasure α (S ∩ Icc 0 1) = genGaussMeasure α S := by
  have hdiff : genGaussMeasure α (S \ Icc 0 1) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (genGaussMeasure_compl_Icc α)
  have hadd :=
    measure_inter_add_sdiff S (μ := genGaussMeasure α) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rwa [hdiff, add_zero] at hadd

/-- Real-valued restriction identity
`(genGaussMeasure α).real (S ∩ [0, 1]) = (genGaussMeasure α).real S`. -/
theorem genGaussMeasure_real_inter_Icc (α : ℝ) (S : Set ℝ) :
    (genGaussMeasure α).real (S ∩ Icc 0 1) = (genGaussMeasure α).real S := by
  simp [measureReal_def, genGaussMeasure_inter_Icc]

/-- Every singleton has `genGaussMeasure α` equal to `0` (`genGaussMeasure α` is non-atomic). -/
@[simp, grind =]
theorem genGaussMeasure_singleton (α x : ℝ) : genGaussMeasure α {x} = 0 := by
  rw [genGaussMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  have h0 : (volume.restrict (Icc (0 : ℝ) 1)).restrict {x} = 0 := by
    rw [Measure.restrict_eq_zero]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
  rw [h0, lintegral_zero_measure]

/-- Real-valued singleton measure `(genGaussMeasure α).real {x} = 0`. -/
@[simp, grind =]
theorem genGaussMeasure_real_singleton (α x : ℝ) : (genGaussMeasure α).real {x} = 0 := by
  simp [measureReal_def]

/-- The classical Gauss measure assigns zero mass to `(Icc 0 1)ᶜ`. -/
@[simp, grind =]
theorem gaussMeasure_compl_Icc : gaussMeasure (Icc 0 1)ᶜ = 0 :=
  genGaussMeasure_compl_Icc 1

/-- The classical Gauss measure is non-atomic: every singleton has measure zero. -/
@[simp, grind =]
theorem gaussMeasure_singleton (x : ℝ) : gaussMeasure {x} = 0 :=
  genGaussMeasure_singleton 1 x

/-- For `x < 0`, `genGaussMeasure α (Iic x) = 0`. -/
theorem genGaussMeasure_Iic_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    genGaussMeasure α (Iic x) = 0 := by
  rw [← genGaussMeasure_inter_Icc]
  have hemp : Iic x ∩ Icc (0 : ℝ) 1 = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hy.2.1.not_gt (lt_of_le_of_lt hy.1 hx)
  rw [hemp, measure_empty]

/-- For `0 < α` and `1 ≤ x`, `genGaussMeasure α (Iic x) = 1`. -/
theorem genGaussMeasure_Iic_of_one_le {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    genGaussMeasure α (Iic x) = 1 := by
  have := isProbabilityMeasure_genGaussMeasure hα
  rw [← genGaussMeasure_inter_Icc]
  have heq : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
    inter_eq_right.mpr fun y hy ↦ hy.2.trans hx
  have huniv := genGaussMeasure_inter_Icc α univ
  rw [univ_inter] at huniv
  rw [heq, huniv, measure_univ]

/-- For `0 < α` and `0 ≤ a ≤ b ≤ 1`,
`(genGaussMeasure α).real [a, b] = genGaussCDF α b - genGaussCDF α a`. -/
theorem genGaussMeasure_real_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    (genGaussMeasure α).real (Icc a b) = genGaussCDF α b - genGaussCDF α a := by
  rw [genGaussMeasure_real_apply hα measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), setIntegral_genGaussDensity_Icc hα ha hab]

/-- For `0 < α` and `0 ≤ a ≤ b ≤ 1`,
`genGaussMeasure α [a, b] = ENNReal.ofReal (genGaussCDF α b - genGaussCDF α a)`. -/
theorem genGaussMeasure_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    genGaussMeasure α (Icc a b) = ENNReal.ofReal (genGaussCDF α b - genGaussCDF α a) := by
  rw [genGaussMeasure_apply hα measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), setIntegral_genGaussDensity_Icc hα ha hab]

/-- For `0 < α` and `0 ≤ a ≤ b ≤ 1`,
`(genGaussMeasure α).real (a, b] = genGaussCDF α b - genGaussCDF α a`. -/
theorem genGaussMeasure_real_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    (genGaussMeasure α).real (Ioc a b) = genGaussCDF α b - genGaussCDF α a := by
  rw [genGaussMeasure_real_apply hα measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    setIntegral_genGaussDensity_Ioc hα ha hab]

/-- For `0 < α` and `0 ≤ a ≤ b ≤ 1`,
`genGaussMeasure α (a, b] = ENNReal.ofReal (genGaussCDF α b - genGaussCDF α a)`. -/
theorem genGaussMeasure_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    genGaussMeasure α (Ioc a b) = ENNReal.ofReal (genGaussCDF α b - genGaussCDF α a) := by
  rw [genGaussMeasure_apply hα measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    setIntegral_genGaussDensity_Ioc hα ha hab]

/-- Cumulative distribution identity `genGaussMeasure α [0, x] = ENNReal.ofReal (genGaussCDF α x)`
for `0 < α` and `x ∈ [0, 1]`. -/
theorem genGaussMeasure_Icc_zero {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    genGaussMeasure α (Icc 0 x) = ENNReal.ofReal (genGaussCDF α x) := by
  rw [genGaussMeasure_Icc hα le_rfl hx.1 hx.2, genGaussCDF_zero, sub_zero]

/-- Real cumulative distribution identity `(genGaussMeasure α).real [0, x] = genGaussCDF α x`
for `0 < α` and `x ∈ [0, 1]`. -/
theorem genGaussMeasure_real_Icc_zero {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    (genGaussMeasure α).real (Icc 0 x) = genGaussCDF α x := by
  rw [genGaussMeasure_real_Icc hα le_rfl hx.1 hx.2, genGaussCDF_zero, sub_zero]

/-- Sublevel cumulative distribution identity
`genGaussMeasure α (-∞, x] = ENNReal.ofReal (genGaussCDF α x)` for `0 < α` and `x ∈ [0, 1]`. -/
theorem genGaussMeasure_Iic {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    genGaussMeasure α (Iic x) = ENNReal.ofReal (genGaussCDF α x) := by
  rw [← genGaussMeasure_inter_Icc]
  have heq : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩, fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans hx.2⟩⟩
  rw [heq, genGaussMeasure_Icc_zero hα hx]

/-- Real sublevel cumulative distribution identity
`(genGaussMeasure α).real (-∞, x] = genGaussCDF α x` for `0 < α` and `x ∈ [0, 1]`. -/
theorem genGaussMeasure_real_Iic {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    (genGaussMeasure α).real (Iic x) = genGaussCDF α x := by
  rw [measureReal_def, genGaussMeasure_Iic hα hx,
    ENNReal.toReal_ofReal (genGaussCDF_nonneg hα hx.1)]

/-- Classical interval identity `gaussMeasure.real [a, b] = gaussCDF b - gaussCDF a` for
`0 ≤ a ≤ b ≤ 1`. -/
theorem gaussMeasure_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Icc a b) = gaussCDF b - gaussCDF a :=
  genGaussMeasure_real_Icc zero_lt_one ha hab hb

/-- Classical interval identity `gaussMeasure.real (a, b] = gaussCDF b - gaussCDF a` for
`0 ≤ a ≤ b ≤ 1`. -/
theorem gaussMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioc a b) = gaussCDF b - gaussCDF a :=
  genGaussMeasure_real_Ioc zero_lt_one ha hab hb

/-- Classical cumulative distribution identity `gaussMeasure.real [0, x] = gaussCDF x` for
`x ∈ [0, 1]`. -/
theorem gaussMeasure_real_Icc_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussMeasure.real (Icc 0 x) = gaussCDF x :=
  genGaussMeasure_real_Icc_zero zero_lt_one hx

end IntegralsAndProbability

section TelescopingFunctionalEquation

private lemma genGaussCDF_sub_eq_telescope {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (j : ℕ) :
    genGaussCDF α (α / (α + j)) - genGaussCDF α (α / (α + j + x)) =
      genGaussNormConst α * Real.log ((α + j + x) / (α + j)) -
        genGaussNormConst α * Real.log ((α + (j + 1 : ℕ) + x) / (α + (j + 1 : ℕ))) := by
  have hα0 : α ≠ 0 := hα.ne'
  have h1 : 0 < α + j := by positivity
  have h2 : 0 < α + j + x := by positivity
  have h3 : 0 < α + j + 1 := by positivity
  have h4 : 0 < α + j + 1 + x := by positivity
  rw [genGaussCDF_eq_mul_normConst, genGaussCDF_eq_mul_normConst]
  have eqA : 1 + (α / (α + j)) / α = (α + j + 1) / (α + j) := by
    have : α + j ≠ 0 := h1.ne'
    field_simp
  have eqB : 1 + (α / (α + j + x)) / α = (α + j + 1 + x) / (α + j + x) := by
    have : α + j + x ≠ 0 := h2.ne'
    field_simp
    ring
  have eqC : α + (j + 1 : ℕ) = α + j + 1 := by push_cast; ring
  have eqD : α + (j + 1 : ℕ) + x = α + j + 1 + x := by push_cast; ring
  rw [eqA, eqB, eqD, eqC,
    Real.log_div h3.ne' h1.ne', Real.log_div h4.ne' h2.ne',
    Real.log_div h2.ne' h1.ne', Real.log_div h4.ne' h3.ne']
  ring

private lemma genGaussCDF_sub_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ genGaussCDF α (α / (α + j)) - genGaussCDF α (α / (α + j + x)) := by
  rw [sub_nonneg]
  have hj : 0 < α + (j : ℝ) := by positivity
  exact monotoneOn_genGaussCDF_Ici hα (show 0 ≤ _ by positivity) (show 0 ≤ _ by positivity)
    (div_le_div_of_nonneg_left hα.le hj (by linarith))

/-- Finite partial-sum telescoping identity for `genGaussCDF α` (`0 < α`, `0 ≤ x`). -/
theorem sum_range_genGaussCDF_sub {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (M : ℕ) :
    (∑ j ∈ Finset.range M,
      (genGaussCDF α (α / (α + j)) - genGaussCDF α (α / (α + j + x)))) =
      genGaussCDF α x - genGaussNormConst α * Real.log (1 + x / (α + M)) := by
  let f : ℕ → ℝ := fun j ↦ genGaussNormConst α * Real.log ((α + j + x) / (α + j))
  have hcongr : ∀ j : ℕ,
      genGaussCDF α (α / (α + j)) - genGaussCDF α (α / (α + j + x)) = f j - f (j + 1) :=
    genGaussCDF_sub_eq_telescope hα hx
  simp_rw [hcongr]
  rw [Finset.sum_range_sub' f M]
  have hf0 : f 0 = genGaussCDF α x := by
    simp only [f, Nat.cast_zero, add_zero, genGaussCDF_eq_mul_normConst]
    have hα0 : α ≠ 0 := hα.ne'
    congr 2
    field_simp
  have hfM : f M = genGaussNormConst α * Real.log (1 + x / (α + M)) := by
    simp only [f]
    have hM0 : α + (M : ℝ) ≠ 0 := by positivity
    congr 2
    field_simp
  rw [hf0, hfM]

/-- Generalised Gauss telescoping functional equation for any real parameter `0 < α` and `0 ≤ x`:
`∑_{j=0}^∞ (G_α(α / (α + j)) - G_α(α / (α + j + x))) = G_α(x)`. -/
theorem hasSum_genGaussCDF_sub_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    HasSum (fun j : ℕ ↦ genGaussCDF α (α / (α + j)) - genGaussCDF α (α / (α + j + x)))
      (genGaussCDF α x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (genGaussCDF_sub_nonneg hα hx)]
  simp_rw [sum_range_genGaussCDF_sub hα hx]
  have hdiv : Tendsto (fun M : ℕ ↦ x / (α + (M : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun M : ℕ ↦ 1 + x / (α + (M : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (1 + x / (α + (M : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hrem : Tendsto (fun M : ℕ ↦ genGaussNormConst α * Real.log (1 + x / (α + (M : ℝ))))
      atTop (𝓝 0) := by
    simpa using hlog.const_mul (genGaussNormConst α)
  simpa using tendsto_const_nhds.sub hrem

/-- `tsum` form of `hasSum_genGaussCDF_sub_of_pos` for `0 < α` and `0 ≤ x`. -/
theorem tsum_genGaussCDF_sub_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (∑' j : ℕ, (genGaussCDF α (α / (α + j)) - genGaussCDF α (α / (α + j + x)))) =
      genGaussCDF α x :=
  (hasSum_genGaussCDF_sub_of_pos hα hx).tsum_eq

/-- Generalised Gauss telescoping functional equation at integer scale `1 ≤ N` and `x ∈ [0, 1]`. -/
theorem hasSum_genGaussCDF_sub {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun j : ℕ ↦
        genGaussCDF (N : ℝ) ((N : ℝ) / ((N : ℝ) + j)) -
          genGaussCDF (N : ℝ) ((N : ℝ) / ((N : ℝ) + j + x)))
      (genGaussCDF (N : ℝ) x) :=
  hasSum_genGaussCDF_sub_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) hx.1

/-- `tsum` form of Gauss's telescoping functional equation at integer scale `1 ≤ N` and
`x ∈ [0, 1]`. -/
theorem tsum_genGaussCDF_sub {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑' j : ℕ,
      (genGaussCDF (N : ℝ) ((N : ℝ) / ((N : ℝ) + j)) -
        genGaussCDF (N : ℝ) ((N : ℝ) / ((N : ℝ) + j + x)))) =
      genGaussCDF (N : ℝ) x :=
  (hasSum_genGaussCDF_sub hN hx).tsum_eq

end TelescopingFunctionalEquation

section MeasurePreservingAndDigitLaw

/-- Global Borel measurability of `genGaussMap α` on `ℝ`. -/
theorem measurable_genGaussMap (α : ℝ) : Measurable (genGaussMap α) := by
  have heq : (genGaussMap α : ℝ → ℝ) = fun x ↦ Int.fract (α / x) :=
    funext (genGaussMap_def α)
  rw [heq]
  exact (measurable_const.div measurable_id).fract

/-- Global Borel measurability of `gaussMap` on `ℝ`. -/
theorem measurable_gaussMap : Measurable (gaussMap : ℝ → ℝ) := by
  have heq : (gaussMap : ℝ → ℝ) = genGaussMap 1 := funext gaussMap_def
  rw [heq]
  exact measurable_genGaussMap 1

/-- Global Borel measurability of `genGaussDigit α : ℝ → ℤ`. -/
theorem measurable_genGaussDigit (α : ℝ) : Measurable (genGaussDigit α : ℝ → ℤ) := by
  have heq : (genGaussDigit α : ℝ → ℤ) = fun x ↦ ⌊α / x⌋ :=
    funext (genGaussDigit_def α)
  rw [heq]
  exact (measurable_const.div measurable_id).floor

/-- Global Borel measurability of `gaussDigit : ℝ → ℤ`. -/
theorem measurable_gaussDigit : Measurable (gaussDigit : ℝ → ℤ) := by
  have heq : (gaussDigit : ℝ → ℤ) = genGaussDigit 1 := funext gaussDigit_def
  rw [heq]
  exact measurable_genGaussDigit 1

/-- Global Borel measurability of `genGaussBranch α b` on `ℝ`. -/
theorem measurable_genGaussBranch (α b : ℝ) : Measurable (genGaussBranch α b) := by
  have heq : (genGaussBranch α b : ℝ → ℝ) = fun x ↦ α / (b + x) :=
    funext (genGaussBranch_def α b)
  rw [heq]
  exact measurable_const.div (measurable_const.add measurable_id)

/-- Global Borel measurability of `gaussBranch b` on `ℝ`. -/
theorem measurable_gaussBranch (b : ℝ) : Measurable (gaussBranch b : ℝ → ℝ) := by
  have heq : (gaussBranch b : ℝ → ℝ) = genGaussBranch 1 b := funext (gaussBranch_def b)
  rw [heq]
  exact measurable_genGaussBranch 1 b

/-- Exact invariance of `genGaussMeasure N` under `genGaussMap N` for every integer scale
`1 ≤ N`. -/
theorem measurePreserving_genGaussMap {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (genGaussMap (N : ℝ)) (genGaussMeasure (N : ℝ))
      (genGaussMeasure (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have : IsProbabilityMeasure (genGaussMeasure (N : ℝ)) :=
    isProbabilityMeasure_genGaussMeasure hNpos
  refine ⟨measurable_genGaussMap (N : ℝ), ?_⟩
  symm
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_genGaussMap (N : ℝ)) measurableSet_Iic]
  rcases lt_or_ge x 0 with hxneg | hx0
  · rw [genGaussMeasure_Iic_of_neg (N : ℝ) hxneg, preimage_genGaussMap_Iic_of_neg hxneg,
      measure_empty]
  rcases lt_or_ge x 1 with hx1 | hxge1
  · have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
    rw [genGaussMeasure_Iic hNpos hxIcc, ← genGaussMeasure_inter_Icc (N : ℝ) (_ ⁻¹' _),
      preimage_genGaussMap_Iic_inter_Icc hN hx0 hx1]
    have h0_union :
        genGaussMeasure (N : ℝ)
          ({0} ∪ ⋃ j : ℕ, Icc ((N : ℝ) / ((N : ℝ) + j + x)) ((N : ℝ) / ((N : ℝ) + j))) =
        genGaussMeasure (N : ℝ)
          (⋃ j : ℕ, Icc ((N : ℝ) / ((N : ℝ) + j + x)) ((N : ℝ) / ((N : ℝ) + j))) := by
      refine le_antisymm ?_ (measure_mono subset_union_right)
      calc
        genGaussMeasure (N : ℝ)
            ({0} ∪ ⋃ j : ℕ, Icc ((N : ℝ) / ((N : ℝ) + j + x)) ((N : ℝ) / ((N : ℝ) + j))) ≤
            genGaussMeasure (N : ℝ) {0} +
              genGaussMeasure (N : ℝ)
                (⋃ j : ℕ, Icc ((N : ℝ) / ((N : ℝ) + j + x)) ((N : ℝ) / ((N : ℝ) + j))) :=
          measure_union_le _ _
        _ = genGaussMeasure (N : ℝ)
              (⋃ j : ℕ, Icc ((N : ℝ) / ((N : ℝ) + j + x)) ((N : ℝ) / ((N : ℝ) + j))) := by
          rw [genGaussMeasure_singleton, zero_add]
    rw [h0_union,
      measure_iUnion (pairwiseDisjoint_Icc_genGauss_sublevel hN hx0 hx1)
        (fun _ ↦ measurableSet_Icc)]
    have hterm : ∀ j : ℕ,
        genGaussMeasure (N : ℝ) (Icc ((N : ℝ) / ((N : ℝ) + j + x)) ((N : ℝ) / ((N : ℝ) + j))) =
          ENNReal.ofReal
            (genGaussCDF (N : ℝ) ((N : ℝ) / ((N : ℝ) + j)) -
              genGaussCDF (N : ℝ) ((N : ℝ) / ((N : ℝ) + j + x))) := by
      intro j
      have hdj : (0 : ℝ) < (N : ℝ) + j := by positivity
      have hdjx : (0 : ℝ) < (N : ℝ) + j + x := by positivity
      refine genGaussMeasure_Icc hNpos (by positivity) ?_ ?_
      · exact div_le_div_of_nonneg_left hNpos.le hdj (by linarith)
      · rw [div_le_one hdj]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    simp_rw [hterm]
    have hsum := hasSum_genGaussCDF_sub hN hxIcc
    rw [← ENNReal.ofReal_tsum_of_nonneg (genGaussCDF_sub_nonneg hNpos hx0) hsum.summable,
      hsum.tsum_eq]
  · rw [genGaussMeasure_Iic_of_one_le hNpos hxge1, preimage_genGaussMap_Iic_of_one_le hxge1,
      measure_univ]

/-- Every iterate `(genGaussMap N)^[n]` preserves `genGaussMeasure N` for `1 ≤ N`. -/
theorem measurePreserving_iterate_genGaussMap {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    MeasurePreserving ((genGaussMap (N : ℝ))^[n]) (genGaussMeasure (N : ℝ))
      (genGaussMeasure (N : ℝ)) :=
  (measurePreserving_genGaussMap hN).iterate n

/-- Preimage invariance `genGaussMeasure N (genGaussMap N ⁻¹' A) = genGaussMeasure N A` for every
Borel set `A` and `1 ≤ N`. -/
theorem genGaussMeasure_preimage_genGaussMap {N : ℕ} (hN : 1 ≤ N) {A : Set ℝ}
    (hA : MeasurableSet A) :
    genGaussMeasure (N : ℝ) (genGaussMap (N : ℝ) ⁻¹' A) = genGaussMeasure (N : ℝ) A :=
  (measurePreserving_genGaussMap hN).measure_preimage hA.nullMeasurableSet

/-- Iterated preimage invariance
`genGaussMeasure N ((genGaussMap N)^[n] ⁻¹' A) = genGaussMeasure N A` for every Borel set `A` and
`1 ≤ N`. -/
theorem genGaussMeasure_preimage_iterate_genGaussMap {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    genGaussMeasure (N : ℝ) ((genGaussMap (N : ℝ))^[n] ⁻¹' A) = genGaussMeasure (N : ℝ) A :=
  (measurePreserving_iterate_genGaussMap hN n).measure_preimage hA.nullMeasurableSet

/-- Classical Gauss invariance theorem: `gaussMap` preserves `gaussMeasure`. -/
theorem measurePreserving_gaussMap :
    MeasurePreserving (gaussMap : ℝ → ℝ) gaussMeasure gaussMeasure := by
  have heq : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext x
    rw [gaussMap_def, Nat.cast_one]
  have hmeq : gaussMeasure = genGaussMeasure ((1 : ℕ) : ℝ) := by
    rw [gaussMeasure_def, Nat.cast_one]
  rw [heq, hmeq]
  exact measurePreserving_genGaussMap le_rfl

/-- Every iterate `gaussMap^[n]` preserves `gaussMeasure`. -/
theorem measurePreserving_iterate_gaussMap (n : ℕ) :
    MeasurePreserving ((gaussMap : ℝ → ℝ)^[n]) gaussMeasure gaussMeasure :=
  measurePreserving_gaussMap.iterate n

/-- Non-vacuity and non-tautology witness for `MeasurePreserving · gaussMeasure gaussMeasure`:
`gaussMap` preserves `gaussMeasure`, whereas the constant map `fun _ ↦ 2` does not. -/
theorem exists_measurePreserving_gaussMeasure_and_not :
    (∃ f : ℝ → ℝ, MeasurePreserving f gaussMeasure gaussMeasure) ∧
      ∃ f : ℝ → ℝ, ¬ MeasurePreserving f gaussMeasure gaussMeasure := by
  refine ⟨⟨gaussMap, measurePreserving_gaussMap⟩, ⟨fun _ ↦ 2, fun h ↦ ?_⟩⟩
  have hpre := h.measure_preimage (s := Icc (0 : ℝ) 1) measurableSet_Icc.nullMeasurableSet
  have hemp : (fun _ : ℝ ↦ (2 : ℝ)) ⁻¹' Icc 0 1 = ∅ := by
    ext x
    simp
  have h1 : gaussMeasure (Icc 0 1) = 1 := by
    rw [gaussMeasure_def, genGaussMeasure_Icc_zero zero_lt_one ⟨zero_le_one, le_rfl⟩,
      genGaussCDF_one zero_lt_one, ENNReal.ofReal_one]
  rw [hemp, measure_empty, h1] at hpre
  exact zero_ne_one hpre

/-- Global characterization of positive digits: for `0 < α`, `z : ℝ`, and `1 ≤ k`,
`genGaussDigit α z = k` if and only if `z ∈ (α / (k + 1), α / k]`. -/
theorem genGaussDigit_eq_iff_mem_Ioc_of_pos {α : ℝ} (hα : 0 < α) (z : ℝ) {k : ℤ} (hk : 1 ≤ k) :
    genGaussDigit α z = k ↔ z ∈ Ioc (α / ((k : ℝ) + 1)) (α / (k : ℝ)) := by
  rcases lt_or_ge 0 z with hzpos | hzle
  · exact genGaussDigit_eq_iff_mem_Ioc hzpos hk
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    constructor
    · intro hdig
      have hdiv : α / z ≤ 0 := div_nonpos_of_nonneg_of_nonpos hα.le hzle
      have hsum := genGaussDigit_add_genGaussMap α z
      have hmap := genGaussMap_nonneg α z
      have hle : (genGaussDigit α z : ℝ) ≤ 0 := by linarith
      rw [hdig] at hle
      linarith
    · intro hzmem
      have : 0 < z := lt_trans (div_pos hα hkpos) hzmem.1
      linarith

private lemma genGaussCDF_div_sub_div {α : ℝ} (hα : 0 < α) {u : ℝ} (hu : 0 < u) :
    genGaussCDF α (α / u) - genGaussCDF α (α / (u + 1)) =
      Real.log (1 + 1 / (u * (u + 2))) / Real.log (1 + 1 / α) := by
  have hα0 : α ≠ 0 := hα.ne'
  have hu0 : u ≠ 0 := hu.ne'
  have hu1 : 0 < u + 1 := by linarith
  have hu2 : 0 < u + 2 := by linarith
  rw [genGaussCDF_def, genGaussCDF_def, ← sub_div]
  congr 1
  have eq1 : 1 + (α / u) / α = (u + 1) / u := by
    field_simp
  have eq2 : 1 + (α / (u + 1)) / α = (u + 2) / (u + 1) := by
    have : u + 1 ≠ 0 := hu1.ne'
    field_simp
    ring
  rw [eq1, eq2, ← Real.log_div (div_pos hu1 hu).ne' (div_pos hu2 hu1).ne']
  congr 1
  have : u * (u + 2) ≠ 0 := mul_ne_zero hu0 hu2.ne'
  have : u + 1 ≠ 0 := hu1.ne'
  field_simp
  ring

/-- Stationary Gauss–Kuzmin–Lévy digit distribution in `ℝ`-valued probability form for integer
digits `k : ℤ` (`N ≤ k`). -/
theorem genGaussMeasure_real_genGaussDigit_iterate_eq_int {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {k : ℤ}
    (hk : (N : ℤ) ≤ k) :
    (genGaussMeasure (N : ℝ)).real
        {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = k} =
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hk1 : 1 ≤ k := le_trans (by exact_mod_cast hN) hk
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hNpos hkN
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hset :
      {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = k} =
        ((genGaussMap (N : ℝ))^[n] ⁻¹' Ioc ((N : ℝ) / ((k : ℝ) + 1)) ((N : ℝ) / (k : ℝ))) ∩
          Icc 0 1 := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage,
      genGaussDigit_eq_iff_mem_Ioc_of_pos hNpos _ hk1, and_comm]
  rw [hset, genGaussMeasure_real_inter_Icc,
    (measurePreserving_iterate_genGaussMap hN n).measureReal_preimage
      measurableSet_Ioc.nullMeasurableSet,
    genGaussMeasure_real_Ioc hNpos (by positivity)
      (div_le_div_of_nonneg_left hNpos.le hkpos (by linarith)) ((div_le_one hkpos).mpr hkN),
    genGaussCDF_div_sub_div hNpos hkpos]

/-- Stationary Gauss–Kuzmin–Lévy digit distribution in `ENNReal` measure form for `k : ℤ`
(`N ≤ k`). -/
theorem genGaussMeasure_genGaussDigit_iterate_eq_int {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {k : ℤ}
    (hk : (N : ℤ) ≤ k) :
    genGaussMeasure (N : ℝ)
        {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = k} =
      ENNReal.ofReal
        (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have := isProbabilityMeasure_genGaussMeasure hNpos
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    genGaussMeasure_real_genGaussDigit_iterate_eq_int hN n hk]

/-- Stationary Gauss–Kuzmin–Lévy digit distribution in `ℝ`-valued probability form for
natural-number digits `k : ℕ` (`N ≤ k`). -/
theorem genGaussMeasure_real_genGaussDigit_iterate_eq {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {k : ℕ}
    (hk : N ≤ k) :
    (genGaussMeasure (N : ℝ)).real
        {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = (k : ℤ)} =
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ)) := by
  simpa using genGaussMeasure_real_genGaussDigit_iterate_eq_int hN n (k := (k : ℤ))
    (by exact_mod_cast hk)

/-- Stationary Gauss–Kuzmin–Lévy digit distribution in `ENNReal` measure form for `k : ℕ`
(`N ≤ k`). -/
theorem genGaussMeasure_genGaussDigit_iterate_eq {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {k : ℕ}
    (hk : N ≤ k) :
    genGaussMeasure (N : ℝ)
        {y : ℝ | y ∈ Icc 0 1 ∧ genGaussDigit (N : ℝ) ((genGaussMap (N : ℝ))^[n] y) = (k : ℤ)} =
      ENNReal.ofReal
        (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log (1 + 1 / (N : ℝ))) := by
  simpa using genGaussMeasure_genGaussDigit_iterate_eq_int hN n (k := (k : ℤ))
    (by exact_mod_cast hk)

/-- Classical Gauss–Kuzmin–Lévy stationary digit law (`N = 1`) in `ℝ`-valued probability form for
`k : ℤ` (`1 ≤ k`). -/
theorem gaussMeasure_real_gaussDigit_iterate_eq_int (n : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    gaussMeasure.real {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = k} =
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 := by
  have h1 : (gaussMap : ℝ → ℝ) = genGaussMap ((1 : ℕ) : ℝ) := by
    ext x
    rw [gaussMap_def, Nat.cast_one]
  have h2 : (gaussDigit : ℝ → ℤ) = genGaussDigit ((1 : ℕ) : ℝ) := by
    ext x
    rw [gaussDigit_def, Nat.cast_one]
  have h3 : gaussMeasure = genGaussMeasure ((1 : ℕ) : ℝ) := by
    rw [gaussMeasure_def, Nat.cast_one]
  rw [h1, h2, h3, genGaussMeasure_real_genGaussDigit_iterate_eq_int le_rfl n (by simpa using hk)]
  norm_num

/-- Classical Gauss–Kuzmin–Lévy stationary digit law (`N = 1`) in `ENNReal` measure form for
`k : ℤ` (`1 ≤ k`). -/
theorem gaussMeasure_gaussDigit_iterate_eq_int (n : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    gaussMeasure {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = k} =
      ENNReal.ofReal (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    gaussMeasure_real_gaussDigit_iterate_eq_int n hk]

/-- Classical Gauss–Kuzmin–Lévy stationary digit law (`N = 1`) in `ℝ`-valued probability form for
`k : ℕ` (`1 ≤ k`). -/
theorem gaussMeasure_real_gaussDigit_iterate_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    gaussMeasure.real {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} =
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 := by
  simpa using gaussMeasure_real_gaussDigit_iterate_eq_int n (k := (k : ℤ)) (by exact_mod_cast hk)

/-- Classical Gauss–Kuzmin–Lévy stationary digit law (`N = 1`) in `ENNReal` measure form for
`k : ℕ` (`1 ≤ k`). -/
theorem gaussMeasure_gaussDigit_iterate_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    gaussMeasure {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} =
      ENNReal.ofReal (Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2) := by
  simpa using gaussMeasure_gaussDigit_iterate_eq_int n (k := (k : ℤ)) (by exact_mod_cast hk)

end MeasurePreservingAndDigitLaw

end GenContFract
