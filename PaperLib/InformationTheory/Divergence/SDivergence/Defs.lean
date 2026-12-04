module

public import PaperLib.InformationTheory.Renyi.Salicru

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# S-Divergence, Density Power Divergence, and Cressie–Read Power Divergence Definitions

Exponents, power moments, pointwise generators, and integral density divergences for the
two-parameter Ghosh–Basu $S$-divergence family (`sDivergence`), the one-parameter Basu–Harris–Hjort–
Jones density power divergence (`densityPowerDivergence`), and the Cressie–Read power divergence
subfamily (`powerDivergence`), together with continuous boundary limits across the logarithmic
regimes $A(\alpha, \lambda) = 0$, $B(\alpha, \lambda) = 0$, and $\alpha \to 0^+$, and exact bridges
to relative entropy (`densityRelEntropy`), $L^2$ squared distance, and Hellinger contrast
(`densityHellingerContrast`).

## Main definitions

* `PaperLib.InformationTheory.sDivParamA`, `PaperLib.InformationTheory.sDivParamB`: auxiliary
  exponents $A(\alpha, \lambda) = 1 + \lambda(1 - \alpha)$ and
  $B(\alpha, \lambda) = \alpha - \lambda(1 - \alpha)$.
* `PaperLib.InformationTheory.densityPowerMoment`: $(1 + \alpha)$-th density power moment
  $\int f^{1+\alpha}\,\mathrm{d}\nu$.
* `PaperLib.InformationTheory.dpdIntegrand`, `PaperLib.InformationTheory.densityPowerDivergence`:
  pointwise generator and integral density power divergence.
* `PaperLib.InformationTheory.sDivIntegrand`, `PaperLib.InformationTheory.sDivergence`,
  `PaperLib.InformationTheory.powerDivergence`: pointwise generator, two-parameter
  $S$-divergence, and Cressie–Read power divergence.

## Main results

* Exponent identities and positivity criteria:
  `PaperLib.InformationTheory.sDivParamA_add_sDivParamB`,
  `PaperLib.InformationTheory.sDivParamA_eq_zero_iff`,
  `PaperLib.InformationTheory.sDivParamB_eq_zero_iff`,
  `PaperLib.InformationTheory.sDivParamA_pos_iff_of_lt_one`,
  `PaperLib.InformationTheory.sDivParamB_pos_iff_of_lt_one`,
  `PaperLib.InformationTheory.sDivParamA_pos_iff_of_one_lt`,
  `PaperLib.InformationTheory.sDivParamB_pos_iff_of_one_lt`.
* Power-moment properties:
  `PaperLib.InformationTheory.densityPowerMoment_zero_of_isProbDensity`,
  `PaperLib.InformationTheory.densityPowerMoment_nonneg`,
  `PaperLib.InformationTheory.densityPowerMoment_smul`,
  `PaperLib.InformationTheory.densityPowerMoment_pos_of_isProbDensity`.
* Continuous boundary limits:
  `PaperLib.InformationTheory.tendsto_sDivIntegrand_paramA_zero`,
  `PaperLib.InformationTheory.continuousAt_sDivIntegrand_paramA_zero`,
  `PaperLib.InformationTheory.tendsto_sDivIntegrand_paramB_zero`,
  `PaperLib.InformationTheory.continuousAt_sDivIntegrand_paramB_zero`,
  `PaperLib.InformationTheory.tendsto_dpdIntegrand_right_zero`.
* Special-case bridges:
  `PaperLib.InformationTheory.densityPowerDivergence_zero_eq_densityRelEntropy`,
  `PaperLib.InformationTheory.sDivergence_lambda_zero_eq_densityPowerDivergence`,
  `PaperLib.InformationTheory.sDivergence_zero_zero_eq_densityRelEntropy`,
  `PaperLib.InformationTheory.sDivergence_alpha_zero_eq_powerDivergence`,
  `PaperLib.InformationTheory.sDivergence_one_eq_integral_sq`,
  `PaperLib.InformationTheory.densityPowerDivergence_one_eq_integral_sq`,
  `PaperLib.InformationTheory.sDivergence_zero_neg_half_eq_sq_sqrt`,
  `PaperLib.InformationTheory.sDivergence_zero_neg_half_eq_four_mul_densityHellingerContrast`.

## References

* A. Ghosh and A. Basu, *A New Family of Divergences Originating From Model Adequacy Tests and
  Application to Robust Statistical Inference*, IEEE Trans. Inform. Theory **64** (2018),
  DOI `10.1109/tit.2018.2794537`.
* A. Basu, I. R. Harris, N. L. Hjort, and M. C. Jones, *Robust and efficient estimation by
  minimising a density power divergence*, Biometrika **85** (1998), 549–559,
  DOI `10.1093/biomet/85.3.549`.
* N. Cressie and T. R. C. Read, *Multinomial Goodness-Of-Fit Tests*, J. Roy. Statist. Soc. Ser. B
  **46** (1984), 440–464, DOI `10.1111/j.2517-6161.1984.tb01318.x`.
-/

public section

open Filter InformationTheory MeasureTheory Real Set

namespace PaperLib.InformationTheory

/-! ### Exponents and density power moment -/

section Params

/-- First exponent `A(α, l) = 1 + l * (1 - α)` of the `S`-divergence family. -/
def sDivParamA (α l : ℝ) : ℝ := 1 + l * (1 - α)

theorem sDivParamA_def (α l : ℝ) : sDivParamA α l = 1 + l * (1 - α) := by rfl

@[simp, grind =] theorem sDivParamA_zero_right (α : ℝ) : sDivParamA α 0 = 1 := by
  simp [sDivParamA_def]

@[simp, grind =] theorem sDivParamA_one_left (l : ℝ) : sDivParamA 1 l = 1 := by
  simp [sDivParamA_def]

@[simp, grind =] theorem sDivParamA_zero_left (l : ℝ) : sDivParamA 0 l = 1 + l := by
  simp [sDivParamA_def]

/-- Second exponent `B(α, l) = α - l * (1 - α)` of the `S`-divergence family. -/
def sDivParamB (α l : ℝ) : ℝ := α - l * (1 - α)

theorem sDivParamB_def (α l : ℝ) : sDivParamB α l = α - l * (1 - α) := by rfl

@[simp, grind =] theorem sDivParamB_zero_right (α : ℝ) : sDivParamB α 0 = α := by
  simp [sDivParamB_def]

@[simp, grind =] theorem sDivParamB_one_left (l : ℝ) : sDivParamB 1 l = 1 := by
  simp [sDivParamB_def]

@[simp, grind =] theorem sDivParamB_zero_left (l : ℝ) : sDivParamB 0 l = -l := by
  simp [sDivParamB_def]

/-- Conservation identity `A(α, l) + B(α, l) = 1 + α` for the `S`-divergence exponents. -/
@[simp, grind =] theorem sDivParamA_add_sDivParamB (α l : ℝ) :
    sDivParamA α l + sDivParamB α l = 1 + α := by
  rw [sDivParamA_def, sDivParamB_def]; ring

theorem sDivParamB_of_sDivParamA_eq_zero {α l : ℝ} (hA : sDivParamA α l = 0) :
    sDivParamB α l = 1 + α := by
  linarith [sDivParamA_add_sDivParamB α l]

theorem sDivParamA_of_sDivParamB_eq_zero {α l : ℝ} (hB : sDivParamB α l = 0) :
    sDivParamA α l = 1 + α := by
  linarith [sDivParamA_add_sDivParamB α l]

/-- When `α ≠ 1`, `sDivParamA α l = 0` holds if and only if `l = -1 / (1 - α)`. -/
theorem sDivParamA_eq_zero_iff {α l : ℝ} (hα : α ≠ 1) :
    sDivParamA α l = 0 ↔ l = -1 / (1 - α) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα.symm
  rw [sDivParamA_def]
  constructor <;> intro h
  · exact eq_div_of_mul_eq h1α (by linarith)
  · rw [h, div_mul_cancel₀ _ h1α]; ring

theorem sDivParamA_neg_one_div_one_sub {α : ℝ} (hα : α ≠ 1) :
    sDivParamA α (-1 / (1 - α)) = 0 :=
  (sDivParamA_eq_zero_iff hα).2 rfl

/-- When `α ≠ 1`, `sDivParamB α l = 0` holds if and only if `l = α / (1 - α)`. -/
theorem sDivParamB_eq_zero_iff {α l : ℝ} (hα : α ≠ 1) :
    sDivParamB α l = 0 ↔ l = α / (1 - α) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 hα.symm
  rw [sDivParamB_def]
  constructor <;> intro h
  · exact eq_div_of_mul_eq h1α (by linarith)
  · rw [h, div_mul_cancel₀ _ h1α]; ring

theorem sDivParamB_div_one_sub {α : ℝ} (hα : α ≠ 1) :
    sDivParamB α (α / (1 - α)) = 0 :=
  (sDivParamB_eq_zero_iff hα).2 rfl

/-- Positivity characterization of `sDivParamA`: `0 < sDivParamA α l ↔ -1 < l * (1 - α)`. -/
theorem sDivParamA_pos_iff {α l : ℝ} : 0 < sDivParamA α l ↔ -1 < l * (1 - α) := by
  rw [sDivParamA_def]; constructor <;> intro h <;> linarith

/-- Positivity characterization of `sDivParamB`: `0 < sDivParamB α l ↔ l * (1 - α) < α`. -/
theorem sDivParamB_pos_iff {α l : ℝ} : 0 < sDivParamB α l ↔ l * (1 - α) < α := by
  rw [sDivParamB_def]; constructor <;> intro h <;> linarith

/-- For `α < 1`, `0 < sDivParamA α l` holds if and only if `-1 / (1 - α) < l`. -/
theorem sDivParamA_pos_iff_of_lt_one {α l : ℝ} (hα : α < 1) :
    0 < sDivParamA α l ↔ -1 / (1 - α) < l := by
  rw [sDivParamA_pos_iff, div_lt_iff₀ (sub_pos.2 hα)]

/-- For `α < 1`, `0 < sDivParamB α l` holds if and only if `l < α / (1 - α)`. -/
theorem sDivParamB_pos_iff_of_lt_one {α l : ℝ} (hα : α < 1) :
    0 < sDivParamB α l ↔ l < α / (1 - α) := by
  rw [sDivParamB_pos_iff, lt_div_iff₀ (sub_pos.2 hα)]

/-- For `1 < α`, `0 < sDivParamA α l` holds if and only if `l < -1 / (1 - α)`. -/
theorem sDivParamA_pos_iff_of_one_lt {α l : ℝ} (hα : 1 < α) :
    0 < sDivParamA α l ↔ l < -1 / (1 - α) := by
  rw [sDivParamA_pos_iff, lt_div_iff_of_neg (sub_neg.2 hα)]

/-- For `1 < α`, `0 < sDivParamB α l` holds if and only if `α / (1 - α) < l`. -/
theorem sDivParamB_pos_iff_of_one_lt {α l : ℝ} (hα : 1 < α) :
    0 < sDivParamB α l ↔ α / (1 - α) < l := by
  rw [sDivParamB_pos_iff, div_lt_iff_of_neg (sub_neg.2 hα)]

/-- Whenever both `sDivParamA α l` and `sDivParamB α l` are positive, `0 < 1 + α`. -/
theorem one_add_pos_of_sDivParam_pos {α l : ℝ} (hA : 0 < sDivParamA α l)
    (hB : 0 < sDivParamB α l) : 0 < 1 + α := by
  linarith [sDivParamA_add_sDivParamB α l]

end Params

section PowerMoment

variable {X : Type*} [MeasurableSpace X]

/-- The `(1 + α)`-th **density power moment** `∫ x, f x ^ (1 + α) ∂ν` of `f` with respect to `ν`. -/
noncomputable def densityPowerMoment (ν : Measure X) (α : ℝ) (f : X → ℝ) : ℝ :=
  ∫ x, f x ^ (1 + α) ∂ν

theorem densityPowerMoment_def (ν : Measure X) (α : ℝ) (f : X → ℝ) :
    densityPowerMoment ν α f = ∫ x, f x ^ (1 + α) ∂ν := by rfl

@[simp, grind =] theorem densityPowerMoment_zero (ν : Measure X) (f : X → ℝ) :
    densityPowerMoment ν 0 f = ∫ x, f x ∂ν := by
  simp [densityPowerMoment_def]

/-- At `α = 0`, any `ν`-probability density has unit `densityPowerMoment`. -/
theorem densityPowerMoment_zero_of_isProbDensity {ν : Measure X} {f : X → ℝ}
    (hf : IsProbDensity ν f) : densityPowerMoment ν 0 f = 1 := by
  rw [densityPowerMoment_zero, hf.integral_eq_one]

/-- Nonnegativity of `densityPowerMoment` for `ν`-a.e. nonnegative functions. -/
theorem densityPowerMoment_nonneg {ν : Measure X} (α : ℝ) {f : X → ℝ} (hf : ∀ᵐ x ∂ν, 0 ≤ f x) :
    0 ≤ densityPowerMoment ν α f := by
  rw [densityPowerMoment_def]
  exact integral_nonneg_of_ae (hf.mono fun _ hx ↦ Real.rpow_nonneg hx _)

private lemma const_mul_rpow_of_nonneg {c y z : ℝ} (hc : 0 ≤ c) (hz : z ≠ 0) :
    (c * y) ^ z = c ^ z * y ^ z := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [Real.zero_rpow hz]
  · rcases le_or_gt 0 y with hy | hy
    · exact Real.mul_rpow hc_pos.le hy
    · have hcy : c * y < 0 := mul_neg_of_pos_of_neg hc_pos hy
      rw [Real.rpow_def_of_neg hcy, Real.rpow_def_of_pos hc_pos, Real.rpow_def_of_neg hy,
        Real.log_mul hc_pos.ne' hy.ne, add_mul, Real.exp_add, mul_assoc]

/-- Positive homogeneity of `densityPowerMoment`: for `0 ≤ c` and `-1 < α`, scaling `f` by `c`
multiplies `densityPowerMoment ν α f` by `c ^ (1 + α)`. -/
theorem densityPowerMoment_smul {ν : Measure X} {α c : ℝ} (hc : 0 ≤ c) (hα : -1 < α)
    (f : X → ℝ) :
    densityPowerMoment ν α (fun x ↦ c * f x) = c ^ (1 + α) * densityPowerMoment ν α f := by
  have h1α : 1 + α ≠ 0 := by linarith
  simp_rw [densityPowerMoment_def, const_mul_rpow_of_nonneg hc h1α, integral_const_mul]

/-- Strict positivity of `densityPowerMoment` for a `ν`-probability density `f` when `0 ≤ α` and
`x ↦ f x ^ (1 + α)` is `ν`-integrable. -/
theorem densityPowerMoment_pos_of_isProbDensity {ν : Measure X} {α : ℝ} (hα : 0 ≤ α) {f : X → ℝ}
    (hf : IsProbDensity ν f) (hint : Integrable (fun x ↦ f x ^ (1 + α)) ν) :
    0 < densityPowerMoment ν α f := by
  have h1α : 1 + α ≠ 0 := by linarith
  refine lt_of_le_of_ne (densityPowerMoment_nonneg α hf.ae_nonneg) fun h0 ↦ ?_
  have hnn : ∀ᵐ x ∂ν, 0 ≤ f x ^ (1 + α) := hf.ae_nonneg.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0.symm
  have hf0 : f =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae0, hf.ae_nonneg] with x hx hfx
    exact (Real.rpow_eq_zero hfx h1α).1 hx
  have h1 := hf.integral_eq_one
  rw [integral_congr_ae hf0, integral_zero] at h1
  exact zero_ne_one h1

end PowerMoment

/-! ### Pointwise generators and integral divergences -/

section GeneratorsAndDivergences

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise generator of the Basu–Harris–Hjort–Jones **density power divergence** of order `α`:
`u * log (u / v)` at `α = 0`, and `v ^ (1 + α) - ((1 + α) / α) * v ^ α * u + (1 / α) * u ^ (1 + α)`
for `α ≠ 0`. -/
noncomputable def dpdIntegrand (α u v : ℝ) : ℝ :=
  if α = 0 then u * Real.log (u / v)
  else v ^ (1 + α) - ((1 + α) / α) * v ^ α * u + (1 / α) * u ^ (1 + α)

theorem dpdIntegrand_def (α u v : ℝ) :
    dpdIntegrand α u v = if α = 0 then u * Real.log (u / v)
      else v ^ (1 + α) - ((1 + α) / α) * v ^ α * u + (1 / α) * u ^ (1 + α) := by rfl

@[simp, grind =] theorem dpdIntegrand_zero (u v : ℝ) :
    dpdIntegrand 0 u v = u * Real.log (u / v) := by
  simp [dpdIntegrand_def]

theorem dpdIntegrand_of_ne_zero {α : ℝ} (hα : α ≠ 0) (u v : ℝ) :
    dpdIntegrand α u v = v ^ (1 + α) - ((1 + α) / α) * v ^ α * u + (1 / α) * u ^ (1 + α) := by
  rw [dpdIntegrand_def, ite_eq_right hα]

@[simp, grind =] theorem dpdIntegrand_self {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    dpdIntegrand α u u = 0 := by
  have h1α : 1 + α ≠ 0 := by linarith
  by_cases hα0 : α = 0
  · subst hα0
    by_cases hu0 : u = 0 <;> simp [hu0]
  · rw [dpdIntegrand_of_ne_zero hα0]
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp [Real.zero_rpow h1α, Real.zero_rpow hα0]
    · have hmul : u ^ α * u = u ^ (1 + α) := by
        rw [← Real.rpow_add_one hu_pos.ne', add_comm]
      rw [mul_assoc, hmul]
      field_simp [hα0]; ring

/-- The Basu–Harris–Hjort–Jones **density power divergence** `∫ x, dpdIntegrand α (g x) (f x) ∂ν`
between `g` and `f` with respect to `ν`. -/
noncomputable def densityPowerDivergence (ν : Measure X) (α : ℝ) (g f : X → ℝ) : ℝ :=
  ∫ x, dpdIntegrand α (g x) (f x) ∂ν

theorem densityPowerDivergence_def (ν : Measure X) (α : ℝ) (g f : X → ℝ) :
    densityPowerDivergence ν α g f = ∫ x, dpdIntegrand α (g x) (f x) ∂ν := by rfl

/-- Pointwise generator of the Ghosh–Basu **`S`-divergence** with parameters `(α, l)`, extended
across the logarithmic boundary regimes `sDivParamA α l = 0` and `sDivParamB α l = 0`. -/
noncomputable def sDivIntegrand (α l u v : ℝ) : ℝ :=
  if sDivParamA α l = 0 then
    v ^ (1 + α) * Real.log (v / u) - (1 / (1 + α)) * (v ^ (1 + α) - u ^ (1 + α))
  else if sDivParamB α l = 0 then
    u ^ (1 + α) * Real.log (u / v) - (1 / (1 + α)) * (u ^ (1 + α) - v ^ (1 + α))
  else
    (1 / sDivParamA α l) * v ^ (1 + α) -
      ((1 + α) / (sDivParamA α l * sDivParamB α l)) * v ^ sDivParamB α l * u ^ sDivParamA α l +
      (1 / sDivParamB α l) * u ^ (1 + α)

theorem sDivIntegrand_def (α l u v : ℝ) :
    sDivIntegrand α l u v =
      if sDivParamA α l = 0 then
        v ^ (1 + α) * Real.log (v / u) - (1 / (1 + α)) * (v ^ (1 + α) - u ^ (1 + α))
      else if sDivParamB α l = 0 then
        u ^ (1 + α) * Real.log (u / v) - (1 / (1 + α)) * (u ^ (1 + α) - v ^ (1 + α))
      else
        (1 / sDivParamA α l) * v ^ (1 + α) -
          ((1 + α) / (sDivParamA α l * sDivParamB α l)) * v ^ sDivParamB α l * u ^ sDivParamA α l +
          (1 / sDivParamB α l) * u ^ (1 + α) := by rfl

theorem sDivIntegrand_of_paramA_eq_zero {α l : ℝ} (hA : sDivParamA α l = 0) (u v : ℝ) :
    sDivIntegrand α l u v =
      v ^ (1 + α) * Real.log (v / u) - (1 / (1 + α)) * (v ^ (1 + α) - u ^ (1 + α)) := by
  rw [sDivIntegrand_def, ite_eq_left hA]

theorem sDivIntegrand_of_paramB_eq_zero {α l : ℝ} (hA : sDivParamA α l ≠ 0)
    (hB : sDivParamB α l = 0) (u v : ℝ) :
    sDivIntegrand α l u v =
      u ^ (1 + α) * Real.log (u / v) - (1 / (1 + α)) * (u ^ (1 + α) - v ^ (1 + α)) := by
  rw [sDivIntegrand_def, ite_eq_right hA, ite_eq_left hB]

theorem sDivIntegrand_of_ne_zero {α l : ℝ} (hA : sDivParamA α l ≠ 0) (hB : sDivParamB α l ≠ 0)
    (u v : ℝ) :
    sDivIntegrand α l u v =
      (1 / sDivParamA α l) * v ^ (1 + α) -
        ((1 + α) / (sDivParamA α l * sDivParamB α l)) * v ^ sDivParamB α l * u ^ sDivParamA α l +
        (1 / sDivParamB α l) * u ^ (1 + α) := by
  rw [sDivIntegrand_def, ite_eq_right hA, ite_eq_right hB]

@[simp, grind =] theorem sDivIntegrand_self {α l u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    sDivIntegrand α l u u = 0 := by
  have h1α : 1 + α ≠ 0 := by linarith
  by_cases hA : sDivParamA α l = 0
  · rw [sDivIntegrand_of_paramA_eq_zero hA, sub_self, mul_zero, sub_zero]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [Real.zero_rpow h1α]
    · simp [hu0]
  · by_cases hB : sDivParamB α l = 0
    · rw [sDivIntegrand_of_paramB_eq_zero hA hB, sub_self, mul_zero, sub_zero]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [Real.zero_rpow h1α]
      · simp [hu0]
    · rw [sDivIntegrand_of_ne_zero hA hB]
      rcases hu.eq_or_lt with rfl | hu_pos
      · simp [Real.zero_rpow h1α, Real.zero_rpow hA, Real.zero_rpow hB]
      · have hprod : u ^ sDivParamB α l * u ^ sDivParamA α l = u ^ (1 + α) := by
          rw [← Real.rpow_add hu_pos, add_comm, sDivParamA_add_sDivParamB]
        rw [mul_assoc, hprod]
        have h0 : sDivParamB α l - (1 + α) + sDivParamA α l = 0 := by
          linarith [sDivParamA_add_sDivParamB α l]
        field_simp [hA, hB]; simp [h0]

/-- At `l = 0` and `α ≠ 0`, `sDivIntegrand α 0` coincides with `dpdIntegrand α`. -/
@[simp, grind =] theorem sDivIntegrand_lambda_zero {α : ℝ} (hα : α ≠ 0) (u v : ℝ) :
    sDivIntegrand α 0 u v = dpdIntegrand α u v := by
  have hA : sDivParamA α 0 ≠ 0 := by simp
  have hB : sDivParamB α 0 ≠ 0 := by simpa using hα
  rw [sDivIntegrand_of_ne_zero hA hB, dpdIntegrand_of_ne_zero hα, sDivParamA_zero_right,
    sDivParamB_zero_right, Real.rpow_one, one_div_one, one_mul, one_mul]

/-- The Ghosh–Basu **`S`-divergence** `∫ x, sDivIntegrand α l (g x) (f x) ∂ν` between densities `g`
and `f` with respect to `ν`. -/
noncomputable def sDivergence (ν : Measure X) (α l : ℝ) (g f : X → ℝ) : ℝ :=
  ∫ x, sDivIntegrand α l (g x) (f x) ∂ν

theorem sDivergence_def (ν : Measure X) (α l : ℝ) (g f : X → ℝ) :
    sDivergence ν α l g f = ∫ x, sDivIntegrand α l (g x) (f x) ∂ν := by rfl

/-- The **Cressie–Read power divergence** `sDivergence ν 0 l g f` (the `α = 0` subfamily of
`sDivergence`). -/
noncomputable def powerDivergence (ν : Measure X) (l : ℝ) (g f : X → ℝ) : ℝ :=
  sDivergence ν 0 l g f

theorem powerDivergence_def (ν : Measure X) (l : ℝ) (g f : X → ℝ) :
    powerDivergence ν l g f = sDivergence ν 0 l g f := by rfl

end GeneratorsAndDivergences

/-! ### Continuous boundary limits -/

section BoundaryLimits

private lemma tendsto_rpow_sub_one_div_nhdsNE_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ (r ^ t - 1) / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Real.log r)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ r ^ t) (Real.log r * 1 * r ^ (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_rpow hr
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero

private lemma tendsto_sDiv_core {c u v : ℝ} (hc : c ≠ 0) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun t : ℝ ↦
        (1 / t) * v ^ c - (c / (t * (c - t))) * v ^ (c - t) * u ^ t + (1 / (c - t)) * u ^ c)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (v ^ c * Real.log (v / u) - (1 / c) * (v ^ c - u ^ c))) := by
  have hsub_cont : ContinuousAt (fun t : ℝ ↦ c - t) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have hsub_ne : ∀ᶠ t in nhdsWithin 0 {(0 : ℝ)}ᶜ, c - t ≠ 0 :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hsub_cont.tendsto)
      |>.eventually_ne hc
  have ht_ne : ∀ᶠ t in nhdsWithin 0 {(0 : ℝ)}ᶜ, t ≠ 0 := self_mem_nhdsWithin
  have hslope := (tendsto_rpow_sub_one_div_nhdsNE_zero (div_pos hu hv)).const_mul (-v ^ c)
  have h2_cont : ContinuousAt (fun t : ℝ ↦ (u ^ c - v ^ (c - t) * u ^ t) / (c - t)) 0 := by
    fun_prop (disch := positivity)
  have h2 : Tendsto (fun t : ℝ ↦ (u ^ c - v ^ (c - t) * u ^ t) / (c - t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((u ^ c - v ^ c * u ^ (0 : ℝ)) / (c - 0))) := by
    simpa only [sub_zero] using h2_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_eq : -v ^ c * Real.log (u / v) + (u ^ c - v ^ c * u ^ (0 : ℝ)) / (c - 0) =
      v ^ c * Real.log (v / u) - (1 / c) * (v ^ c - u ^ c) := by
    rw [Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne', Real.rpow_zero]
    field_simp [hc]; ring
  rw [← hlim_eq]
  refine (hslope.add h2).congr' ?_
  filter_upwards [ht_ne, hsub_ne] with t ht hct
  have hrpow : v ^ (c - t) * u ^ t = v ^ c * (u / v) ^ t := by
    rw [sub_eq_add_neg, Real.rpow_add hv, Real.rpow_neg hv.le, Real.div_rpow hu.le hv.le]
    ring
  rw [mul_assoc (c / (t * (c - t))), hrpow]
  field_simp [ht, hct]; ring

/-- Punctured limit of `sDivIntegrand α l u v` as `l → -1 / (1 - α)` (`sDivParamA α l → 0`). -/
theorem tendsto_sDivIntegrand_paramA_zero {α u v : ℝ} (hα : α ≠ 1) (hα1 : 1 + α ≠ 0)
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun l ↦ sDivIntegrand α l u v)
      (nhdsWithin (-1 / (1 - α)) {-1 / (1 - α)}ᶜ)
      (nhds (v ^ (1 + α) * Real.log (v / u) - (1 / (1 + α)) * (v ^ (1 + α) - u ^ (1 + α)))) := by
  have hA_cont : Continuous (sDivParamA α) := by
    rw [funext (sDivParamA_def α)]; fun_prop
  have hA_map : Tendsto (sDivParamA α) (nhdsWithin (-1 / (1 - α)) {-1 / (1 - α)}ᶜ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hAt := (hA_cont.continuousAt (x := -1 / (1 - α))).tendsto
      rw [sDivParamA_neg_one_div_one_sub hα] at hAt
      exact hAt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with l hl
      exact mt (sDivParamA_eq_zero_iff hα).1 hl
  have hB_cont : Continuous (sDivParamB α) := by
    rw [funext (sDivParamB_def α)]; fun_prop
  have hB0 : sDivParamB α (-1 / (1 - α)) = 1 + α :=
    sDivParamB_of_sDivParamA_eq_zero (sDivParamA_neg_one_div_one_sub hα)
  have hB_ne : ∀ᶠ l in nhdsWithin (-1 / (1 - α)) {-1 / (1 - α)}ᶜ, sDivParamB α l ≠ 0 :=
    ((hB_cont.continuousAt (x := -1 / (1 - α))).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (hB0.symm ▸ hα1)
  have hA_ne : ∀ᶠ l in nhdsWithin (-1 / (1 - α)) {-1 / (1 - α)}ᶜ, sDivParamA α l ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with l hl using mt (sDivParamA_eq_zero_iff hα).1 hl
  refine ((tendsto_sDiv_core hα1 hu hv).comp hA_map).congr' ?_
  filter_upwards [hA_ne, hB_ne] with l hlA hlB
  dsimp only [Function.comp_apply]
  have hB_eq : 1 + α - sDivParamA α l = sDivParamB α l := by
    linarith [sDivParamA_add_sDivParamB α l]
  rw [hB_eq, sDivIntegrand_of_ne_zero hlA hlB]

/-- Continuity of `l ↦ sDivIntegrand α l u v` across the boundary `l = -1 / (1 - α)` where
`sDivParamA α l = 0`. -/
theorem continuousAt_sDivIntegrand_paramA_zero {α u v : ℝ} (hα : α ≠ 1) (hα1 : 1 + α ≠ 0)
    (hu : 0 < u) (hv : 0 < v) :
    ContinuousAt (fun l ↦ sDivIntegrand α l u v) (-1 / (1 - α)) := by
  rw [← continuousWithinAt_compl_self]
  simpa only [ContinuousWithinAt, sDivIntegrand_of_paramA_eq_zero
    (sDivParamA_neg_one_div_one_sub hα)] using tendsto_sDivIntegrand_paramA_zero hα hα1 hu hv

/-- Punctured limit of `sDivIntegrand α l u v` as `l → α / (1 - α)` (`sDivParamB α l → 0`). -/
theorem tendsto_sDivIntegrand_paramB_zero {α u v : ℝ} (hα : α ≠ 1) (hα1 : 1 + α ≠ 0)
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun l ↦ sDivIntegrand α l u v)
      (nhdsWithin (α / (1 - α)) {α / (1 - α)}ᶜ)
      (nhds (u ^ (1 + α) * Real.log (u / v) - (1 / (1 + α)) * (u ^ (1 + α) - v ^ (1 + α)))) := by
  have hB_cont : Continuous (sDivParamB α) := by
    rw [funext (sDivParamB_def α)]; fun_prop
  have hB_map : Tendsto (sDivParamB α) (nhdsWithin (α / (1 - α)) {α / (1 - α)}ᶜ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hBt := (hB_cont.continuousAt (x := α / (1 - α))).tendsto
      rw [sDivParamB_div_one_sub hα] at hBt
      exact hBt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with l hl
      exact mt (sDivParamB_eq_zero_iff hα).1 hl
  have hA_cont : Continuous (sDivParamA α) := by
    rw [funext (sDivParamA_def α)]; fun_prop
  have hA0 : sDivParamA α (α / (1 - α)) = 1 + α :=
    sDivParamA_of_sDivParamB_eq_zero (sDivParamB_div_one_sub hα)
  have hA_ne : ∀ᶠ l in nhdsWithin (α / (1 - α)) {α / (1 - α)}ᶜ, sDivParamA α l ≠ 0 :=
    ((hA_cont.continuousAt (x := α / (1 - α))).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_ne (hA0.symm ▸ hα1)
  have hB_ne : ∀ᶠ l in nhdsWithin (α / (1 - α)) {α / (1 - α)}ᶜ, sDivParamB α l ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with l hl using mt (sDivParamB_eq_zero_iff hα).1 hl
  refine ((tendsto_sDiv_core hα1 hv hu).comp hB_map).congr' ?_
  filter_upwards [hA_ne, hB_ne] with l hlA hlB
  dsimp only [Function.comp_apply]
  have hA_eq : 1 + α - sDivParamB α l = sDivParamA α l := by
    linarith [sDivParamA_add_sDivParamB α l]
  rw [hA_eq, sDivIntegrand_of_ne_zero hlA hlB]; ring

/-- Continuity of `l ↦ sDivIntegrand α l u v` across the boundary `l = α / (1 - α)` where
`sDivParamB α l = 0`. -/
theorem continuousAt_sDivIntegrand_paramB_zero {α u v : ℝ} (hα : α ≠ 1) (hα1 : 1 + α ≠ 0)
    (hu : 0 < u) (hv : 0 < v) :
    ContinuousAt (fun l ↦ sDivIntegrand α l u v) (α / (1 - α)) := by
  have hA0 : sDivParamA α (α / (1 - α)) ≠ 0 := by
    rw [sDivParamA_of_sDivParamB_eq_zero (sDivParamB_div_one_sub hα)]; exact hα1
  rw [← continuousWithinAt_compl_self]
  simpa only [ContinuousWithinAt, sDivIntegrand_of_paramB_eq_zero hA0 (sDivParamB_div_one_sub hα)]
    using tendsto_sDivIntegrand_paramB_zero hα hα1 hu hv

/-- Right-hand limit of `dpdIntegrand α u v` as `α → 0⁺`: for `0 < u` and `0 < v`,
`dpdIntegrand α u v → u * Real.log (u / v) - (u - v)`. -/
theorem tendsto_dpdIntegrand_right_zero {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun α ↦ dpdIntegrand α u v) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (u * Real.log (u / v) - (u - v))) := by
  have h1_cont : ContinuousAt (fun α : ℝ ↦ v ^ (1 + α) - v ^ α * u) 0 := by
    fun_prop (disch := positivity)
  have h1 : Tendsto (fun α : ℝ ↦ v ^ (1 + α) - v ^ α * u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (v ^ (1 + (0 : ℝ)) - v ^ (0 : ℝ) * u)) :=
    h1_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hu_sl := (tendsto_rpow_sub_one_div_nhdsNE_zero hu).mono_left (nhdsGT_le_nhdsNE 0)
  have hv_sl := (tendsto_rpow_sub_one_div_nhdsNE_zero hv).mono_left (nhdsGT_le_nhdsNE 0)
  have hlim_eq : (v ^ (1 + (0 : ℝ)) - v ^ (0 : ℝ) * u) + u * (Real.log u - Real.log v) =
      u * Real.log (u / v) - (u - v) := by
    rw [Real.log_div hu.ne' hv.ne', add_zero, Real.rpow_one, Real.rpow_zero]; ring
  rw [← hlim_eq]
  refine (h1.add ((hu_sl.sub hv_sl).const_mul u)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_ne : α ≠ 0 := (Set.mem_Ioi.1 hα).ne'
  have hpow : u ^ (1 + α) = u * u ^ α := by rw [add_comm, Real.rpow_add_one hu.ne']; ring
  rw [dpdIntegrand_of_ne_zero hα_ne, hpow]
  field_simp [hα_ne]; ring

end BoundaryLimits

/-! ### Special-case bridges -/

section Bridges

variable {X : Type*} [MeasurableSpace X]

/-- At `α = 0`, `densityPowerDivergence` coincides with `densityRelEntropy`. -/
@[simp, grind =] theorem densityPowerDivergence_zero_eq_densityRelEntropy
    (ν : Measure X) (g f : X → ℝ) :
    densityPowerDivergence ν 0 g f = densityRelEntropy ν g f := by
  simp only [densityPowerDivergence_def, dpdIntegrand_zero, densityRelEntropy_def]

/-- At `l = 0` and `α ≠ 0`, `sDivergence ν α 0 g f` coincides with
`densityPowerDivergence ν α g f`. -/
theorem sDivergence_lambda_zero_eq_densityPowerDivergence (ν : Measure X) {α : ℝ} (hα : α ≠ 0)
    (g f : X → ℝ) :
    sDivergence ν α 0 g f = densityPowerDivergence ν α g f := by
  simp only [sDivergence_def, densityPowerDivergence_def, sDivIntegrand_lambda_zero hα]

/-- At `(α, l) = (0, 0)`, for `ν`-probability densities `g` and `f` with integrable log-likelihood
ratio `x ↦ g x * Real.log (g x / f x)`, `sDivergence ν 0 0 g f` equals `densityRelEntropy ν g f`. -/
theorem sDivergence_zero_zero_eq_densityRelEntropy {ν : Measure X} {g f : X → ℝ}
    (hg : IsProbDensity ν g) (hf : IsProbDensity ν f)
    (hint : Integrable (fun x ↦ g x * Real.log (g x / f x)) ν) :
    sDivergence ν 0 0 g f = densityRelEntropy ν g f := by
  have hA : sDivParamA 0 0 ≠ 0 := by simp
  have hB : sDivParamB 0 0 = 0 := by simp
  have h_eq : (fun x ↦ sDivIntegrand 0 0 (g x) (f x)) =
      fun x ↦ g x * Real.log (g x / f x) - (g x - f x) := by
    ext x
    rw [sDivIntegrand_of_paramB_eq_zero hA hB]
    simp
  have hg_sub_f : Integrable (fun x ↦ g x - f x) ν := hg.integrable.sub hf.integrable
  rw [sDivergence_def, h_eq, integral_sub hint hg_sub_f,
    integral_sub hg.integrable hf.integrable, hg.integral_eq_one, hf.integral_eq_one,
    sub_self, sub_zero, densityRelEntropy_def]

/-- At `α = 0`, `sDivergence ν 0 l g f` is `powerDivergence ν l g f`. -/
@[simp, grind =] theorem sDivergence_alpha_zero_eq_powerDivergence
    (ν : Measure X) (l : ℝ) (g f : X → ℝ) :
    sDivergence ν 0 l g f = powerDivergence ν l g f := by rfl

/-- At `α = 1`, `sDivergence ν 1 l g f` reduces for every `l : ℝ` to the squared `L²(ν)` distance
`∫ x, (f x - g x) ^ 2 ∂ν`. -/
theorem sDivergence_one_eq_integral_sq (ν : Measure X) (l : ℝ) (g f : X → ℝ) :
    sDivergence ν 1 l g f = ∫ x, (f x - g x) ^ 2 ∂ν := by
  have hA : sDivParamA 1 l ≠ 0 := by simp
  have hB : sDivParamB 1 l ≠ 0 := by simp
  rw [sDivergence_def]
  congr 1; ext x
  rw [sDivIntegrand_of_ne_zero hA hB, sDivParamA_one_left, sDivParamB_one_left]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11, Real.rpow_two, Real.rpow_two, Real.rpow_one, Real.rpow_one]; ring

/-- At `α = 1`, `densityPowerDivergence ν 1 g f` reduces to the squared `L²(ν)` distance
`∫ x, (f x - g x) ^ 2 ∂ν`. -/
theorem densityPowerDivergence_one_eq_integral_sq (ν : Measure X) (g f : X → ℝ) :
    densityPowerDivergence ν 1 g f = ∫ x, (f x - g x) ^ 2 ∂ν := by
  rw [← sDivergence_lambda_zero_eq_densityPowerDivergence ν one_ne_zero,
    sDivergence_one_eq_integral_sq]

/-- At `(α, l) = (0, -1 / 2)`, for `ν`-a.e. nonnegative functions `g` and `f`,
`sDivergence ν 0 (-1 / 2) g f = 2 * ∫ x, (√(f x) - √(g x)) ^ 2 ∂ν`. -/
theorem sDivergence_zero_neg_half_eq_sq_sqrt {ν : Measure X} {g f : X → ℝ}
    (hg : ∀ᵐ x ∂ν, 0 ≤ g x) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) :
    sDivergence ν 0 (-1 / 2) g f = 2 * ∫ x, (√(f x) - √(g x)) ^ 2 ∂ν := by
  have hA : sDivParamA 0 (-1 / 2) = 1 / 2 := by rw [sDivParamA_zero_left]; norm_num
  have hB : sDivParamB 0 (-1 / 2) = 1 / 2 := by rw [sDivParamB_zero_left]; norm_num
  rw [sDivergence_def, ← integral_const_mul]
  refine integral_congr_ae (hg.mp (hf.mono fun x hfx hgx ↦ ?_))
  dsimp only
  rw [sDivIntegrand_of_ne_zero (by linarith) (by linarith), hA, hB, add_zero, Real.rpow_one,
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, sub_sq, Real.sq_sqrt hfx,
    Real.sq_sqrt hgx]
  ring

private lemma integrable_sqrt_mul_of_isProbDensity {ν : Measure X} {g f : X → ℝ}
    (hg : IsProbDensity ν g) (hf : IsProbDensity ν f) :
    Integrable (fun x ↦ √(g x * f x)) ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ √(g x * f x)) ν :=
    ((hg.aemeasurable.mul hf.aemeasurable).sqrt).aestronglyMeasurable
  have hdom : Integrable (fun x ↦ (g x + f x) / 2) ν :=
    (hg.integrable.add hf.integrable).div_const 2
  refine hdom.mono' hmeas ?_
  filter_upwards [hg.ae_nonneg, hf.ae_nonneg] with x hgx hfx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hgx]
  have hsq : 0 ≤ (√(g x) - √(f x)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hgx, Real.sq_sqrt hfx] at hsq
  linarith

/-- At `(α, l) = (0, -1 / 2)`, for `ν`-probability densities `g` and `f`,
`sDivergence ν 0 (-1 / 2) g f = 4 * densityHellingerContrast ν g f`. -/
theorem sDivergence_zero_neg_half_eq_four_mul_densityHellingerContrast {ν : Measure X}
    {g f : X → ℝ} (hg : IsProbDensity ν g) (hf : IsProbDensity ν f) :
    sDivergence ν 0 (-1 / 2) g f = 4 * densityHellingerContrast ν g f := by
  rw [sDivergence_zero_neg_half_eq_sq_sqrt hg.ae_nonneg hf.ae_nonneg]
  have hae : (fun x ↦ (√(f x) - √(g x)) ^ 2) =ᵐ[ν]
      fun x ↦ (f x + g x) - 2 * √(g x * f x) := by
    filter_upwards [hg.ae_nonneg, hf.ae_nonneg] with x hgx hfx
    show (√(f x) - √(g x)) ^ 2 = (f x + g x) - 2 * √(g x * f x)
    rw [sub_sq, Real.sq_sqrt hfx, Real.sq_sqrt hgx, mul_comm (2 * √(f x)) (√(g x)),
      ← mul_assoc, mul_comm (√(g x)) 2, mul_assoc, ← Real.sqrt_mul hgx]
    ring
  have hfg_int : Integrable (fun x ↦ f x + g x) ν := hf.integrable.add hg.integrable
  have hsqrt := integrable_sqrt_mul_of_isProbDensity hg hf
  rw [integral_congr_ae hae, integral_sub hfg_int (hsqrt.const_mul 2),
    integral_add hf.integrable hg.integrable, integral_const_mul, hf.integral_eq_one,
    hg.integral_eq_one, densityHellingerContrast_def]
  ring

end Bridges

end PaperLib.InformationTheory
