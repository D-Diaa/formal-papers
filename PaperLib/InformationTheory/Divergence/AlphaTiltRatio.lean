module

public import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# $\alpha$-Geometric and $\alpha$-Mixture Tilt Ratios and Normalized Tilt Measures

Pointwise and integral bounds, strict positivity, integrability, $L^1$-normalization, and tilted
probability measures for $\alpha$-geometric tilts $q^\alpha p^{1-\alpha}$ and $\alpha$-mixture
tilts $k_0 (m / p)^{\alpha - 1}$ with respect to a reference measure $\nu$ on a measurable space
`Y`.

## Main declarations

* `InformationTheory.alphaGeoTilt`, `InformationTheory.alphaGeoTilt_def`,
  `InformationTheory.alphaGeoTilt_apply`, `InformationTheory.alphaGeoTilt_zero`,
  `InformationTheory.alphaGeoTilt_nonneg`, `InformationTheory.measurable_alphaGeoTilt`,
  `InformationTheory.aemeasurable_alphaGeoTilt`, `InformationTheory.alphaGeoTilt_le_linear_comb`,
  `InformationTheory.integrable_alphaGeoTilt`, `InformationTheory.integral_alphaGeoTilt_le_rpow`,
  `InformationTheory.integral_alphaGeoTilt_pos`: definition, measurability, pointwise Young bound,
  integrability, Hölder-type integral bound, and strict positivity for $\alpha$-geometric tilts.
* `InformationTheory.normAlphaGeoTilt`, `InformationTheory.normAlphaGeoTilt_def`,
  `InformationTheory.normAlphaGeoTilt_apply`, `InformationTheory.normAlphaGeoTilt_nonneg`,
  `InformationTheory.measurable_normAlphaGeoTilt`, `InformationTheory.integrable_normAlphaGeoTilt`,
  `InformationTheory.integral_normAlphaGeoTilt_eq_one`: normalized $\alpha$-geometric tilt density.
* `InformationTheory.alphaMixtureTilt`, `InformationTheory.alphaMixtureTilt_def`,
  `InformationTheory.alphaMixtureTilt_apply`,
  `InformationTheory.alphaMixtureTilt_eq_mul_div_rpow`,
  `InformationTheory.alphaMixtureTilt_nonneg`,
  `InformationTheory.alphaMixtureTilt_le_inv_mul_alphaGeoTilt`,
  `InformationTheory.measurable_alphaMixtureTilt`,
  `InformationTheory.aemeasurable_alphaMixtureTilt`,
  `InformationTheory.integrable_alphaMixtureTilt`,
  `InformationTheory.integral_alphaMixtureTilt_le`,
  `InformationTheory.integral_alphaMixtureTilt_pos`: definition, power-inversion identity,
  domination by geometric tilts, integrability, integral bound, and strict positivity for
  $\alpha$-mixture tilts.
* `InformationTheory.normAlphaMixtureTilt`, `InformationTheory.normAlphaMixtureTilt_def`,
  `InformationTheory.normAlphaMixtureTilt_apply`, `InformationTheory.normAlphaMixtureTilt_nonneg`,
  `InformationTheory.measurable_normAlphaMixtureTilt`,
  `InformationTheory.integrable_normAlphaMixtureTilt`,
  `InformationTheory.integral_normAlphaMixtureTilt_eq_one`: normalized $\alpha$-mixture tilt
  density.
* `InformationTheory.alphaTiltMeasure`, `InformationTheory.alphaTiltMeasure_def`,
  `InformationTheory.alphaTiltMeasure_apply`,
  `InformationTheory.isProbabilityMeasure_alphaTiltMeasure`,
  `InformationTheory.alphaTiltMeasure_geo_isProbabilityMeasure`,
  `InformationTheory.alphaTiltMeasure_mixture_isProbabilityMeasure`: tilted probability measures.
* `InformationTheory.exists_bool_alphaTilt_witness`: explicit Bernoulli witness on `Bool`.
-/

public section

open Filter MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### $\alpha$-Geometric tilts -/

section GeoTilt

/-- Pointwise $\alpha$-geometric tilt $q(y)^\alpha p(y)^{1-\alpha}$ of two functions
`q, p : Y → ℝ` at exponent `α : ℝ`. -/
noncomputable def alphaGeoTilt {Y : Type*} (α : ℝ) (q p : Y → ℝ) (y : Y) : ℝ :=
  q y ^ α * p y ^ (1 - α)

/-- Definitional unfolding of `alphaGeoTilt` as a function. -/
theorem alphaGeoTilt_def {Y : Type*} (α : ℝ) (q p : Y → ℝ) :
    alphaGeoTilt α q p = fun y ↦ q y ^ α * p y ^ (1 - α) := by rfl

/-- Pointwise evaluation of `alphaGeoTilt`. -/
@[simp, grind =]
theorem alphaGeoTilt_apply {Y : Type*} (α : ℝ) (q p : Y → ℝ) (y : Y) :
    alphaGeoTilt α q p y = q y ^ α * p y ^ (1 - α) := by rfl

/-- At exponent `0`, the $\alpha$-geometric tilt reduces to `p`. -/
theorem alphaGeoTilt_zero {Y : Type*} (q p : Y → ℝ) (y : Y) :
    alphaGeoTilt 0 q p y = p y := by
  rw [alphaGeoTilt_apply, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]

/-- Pointwise nonnegativity of `alphaGeoTilt` whenever `q y` and `p y` are nonnegative. -/
theorem alphaGeoTilt_nonneg {Y : Type*} (α : ℝ) {q p : Y → ℝ} {y : Y}
    (hq : 0 ≤ q y) (hp : 0 ≤ p y) :
    0 ≤ alphaGeoTilt α q p y := by
  rw [alphaGeoTilt_apply]
  exact mul_nonneg (Real.rpow_nonneg hq α) (Real.rpow_nonneg hp (1 - α))

/-- Measurability of `alphaGeoTilt` from measurability of `q` and `p`. -/
@[fun_prop]
theorem measurable_alphaGeoTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ) {q p : Y → ℝ}
    (hq : Measurable q) (hp : Measurable p) :
    Measurable (alphaGeoTilt α q p) := by
  rw [alphaGeoTilt_def]
  exact (hq.pow_const α).mul (hp.pow_const (1 - α))

/-- Almost-everywhere measurability of `alphaGeoTilt` from that of `q` and `p`. -/
@[fun_prop]
theorem aemeasurable_alphaGeoTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ) {q p : Y → ℝ}
    {ν : Measure Y} (hq : AEMeasurable q ν) (hp : AEMeasurable p ν) :
    AEMeasurable (alphaGeoTilt α q p) ν := by
  rw [alphaGeoTilt_def]
  exact (hq.pow_const α).mul (hp.pow_const (1 - α))

/-- **Pointwise Young upper bound**: for `α ∈ (0, 1)` and `q y, p y ≥ 0`,
`alphaGeoTilt α q p y ≤ α * q y + (1 - α) * p y`. -/
theorem alphaGeoTilt_le_linear_comb {Y : Type*} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {q p : Y → ℝ} {y : Y} (hq : 0 ≤ q y) (hp : 0 ≤ p y) :
    alphaGeoTilt α q p y ≤ α * q y + (1 - α) * p y := by
  rw [alphaGeoTilt_apply]
  exact rpow_mul_rpow_le_linear_comb hα hq hp

/-- Integrability of `alphaGeoTilt α q p` for `α ∈ [0, 1)` from `ν`-a.e. nonnegativity and
integrability of `q` and `p`. -/
theorem integrable_alphaGeoTilt {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {q p : Y → ℝ} {ν : Measure Y}
    (hq : ∀ᵐ y ∂ν, 0 ≤ q y) (hp : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    Integrable (alphaGeoTilt α q p) ν := by
  rcases hα.1.eq_or_lt with rfl | hα₀
  · have heq : alphaGeoTilt 0 q p = p := funext (alphaGeoTilt_zero q p)
    rw [heq]
    exact hp_int
  · have hmeas : AEStronglyMeasurable (alphaGeoTilt α q p) ν :=
      (aemeasurable_alphaGeoTilt α hq_int.aemeasurable hp_int.aemeasurable).aestronglyMeasurable
    refine ((hq_int.const_mul α).add (hp_int.const_mul (1 - α))).mono' hmeas ?_
    filter_upwards [hq, hp] with y hyq hyp
    rw [Real.norm_of_nonneg (alphaGeoTilt_nonneg α hyq hyp)]
    exact alphaGeoTilt_le_linear_comb ⟨hα₀, hα.2⟩ hyq hyp

/-- **Hölder-Young integral bound**: for `α ∈ [0, 1)` and `ν`-integrable, `ν`-a.e. nonnegative
`q` and `p`, `∫ y, alphaGeoTilt α q p y ∂ν ≤ (∫ y, q y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α)`. -/
theorem integral_alphaGeoTilt_le_rpow {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {q p : Y → ℝ} {ν : Measure Y}
    (hq : ∀ᵐ y ∂ν, 0 ≤ q y) (hp : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) :
    ∫ y, alphaGeoTilt α q p y ∂ν ≤ (∫ y, q y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α) := by
  rcases hα.1.eq_or_lt with rfl | hα₀
  · have heq : alphaGeoTilt 0 q p = p := funext (alphaGeoTilt_zero q p)
    rw [heq, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
  · set Q : ℝ := ∫ y, q y ∂ν
    set P : ℝ := ∫ y, p y ∂ν
    have hQ_nn : 0 ≤ Q := integral_nonneg_of_ae hq
    have hP_nn : 0 ≤ P := integral_nonneg_of_ae hp
    rcases hQ_nn.eq_or_lt with hQ0 | hQ_pos
    · have hq0 : q =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hq hq_int).1 hQ0.symm
      have hae0 : alphaGeoTilt α q p =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hq0] with y hy
        rw [Pi.zero_apply] at hy
        rw [alphaGeoTilt_apply, hy, Real.zero_rpow hα₀.ne', zero_mul]
      rw [integral_congr_ae hae0, integral_zero, ← hQ0, Real.zero_rpow hα₀.ne', zero_mul]
    · rcases hP_nn.eq_or_lt with hP0 | hP_pos
      · have hp0 : p =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hp hp_int).1 hP0.symm
        have h1α : 1 - α ≠ 0 := (sub_pos.2 hα.2).ne'
        have hae0 : alphaGeoTilt α q p =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hp0] with y hy
          rw [Pi.zero_apply] at hy
          rw [alphaGeoTilt_apply, hy, Real.zero_rpow h1α, mul_zero]
        rw [integral_congr_ae hae0, integral_zero, ← hP0, Real.zero_rpow h1α, mul_zero]
      · set Z : ℝ := Q ^ α * P ^ (1 - α)
        have hZ_pos : 0 < Z := mul_pos (Real.rpow_pos_of_pos hQ_pos α)
          (Real.rpow_pos_of_pos hP_pos (1 - α))
        have hpt : (fun y ↦ alphaGeoTilt α q p y / Z) ≤ᵐ[ν]
            fun y ↦ α * (q y / Q) + (1 - α) * (p y / P) := by
          filter_upwards [hq, hp] with y hyq hyp
          have hY := alphaGeoTilt_le_linear_comb (q := fun z ↦ q z / Q) (p := fun z ↦ p z / P)
            ⟨hα₀, hα.2⟩ (div_nonneg hyq hQ_pos.le) (div_nonneg hyp hP_pos.le)
          rw [alphaGeoTilt_apply, Real.div_rpow hyq hQ_pos.le,
            Real.div_rpow hyp hP_pos.le, div_mul_div_comm] at hY
          exact hY
        have hintL : Integrable (fun y ↦ alphaGeoTilt α q p y / Z) ν :=
          (integrable_alphaGeoTilt hα hq hp hq_int hp_int).div_const Z
        have hintR : Integrable (fun y ↦ α * (q y / Q) + (1 - α) * (p y / P)) ν :=
          ((hq_int.div_const Q).const_mul α).add ((hp_int.div_const P).const_mul (1 - α))
        have hmono := integral_mono_ae hintL hintR hpt
        rw [integral_div, integral_add ((hq_int.div_const Q).const_mul α)
          ((hp_int.div_const P).const_mul (1 - α)), integral_const_mul,
          integral_const_mul, integral_div, integral_div, div_self hQ_pos.ne',
          div_self hP_pos.ne', mul_one, mul_one, add_sub_cancel] at hmono
        exact (div_le_one hZ_pos).1 hmono

/-- **Strict positivity of `alphaGeoTilt` integral**: for `α ∈ [0, 1)`, if `0 ≤ p` `ν`-a.e.,
`q > 0` `ν`-a.e. where `p ≠ 0`, `q` and `p` are integrable, and `0 < ∫ y, p y ∂ν`, then
`0 < ∫ y, alphaGeoTilt α q p y ∂ν`. -/
theorem integral_alphaGeoTilt_pos {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {q p : Y → ℝ} {ν : Measure Y}
    (hq_pos : ∀ᵐ y ∂ν, p y ≠ 0 → 0 < q y) (hp : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν)
    (hp_pos : 0 < ∫ y, p y ∂ν) :
    0 < ∫ y, alphaGeoTilt α q p y ∂ν := by
  rcases hα.1.eq_or_lt with rfl | hα₀
  · have heq : alphaGeoTilt 0 q p = p := funext (alphaGeoTilt_zero q p)
    rwa [heq]
  · have h1α : 0 < 1 - α := sub_pos.2 hα.2
    have hnn : ∀ᵐ y ∂ν, 0 ≤ alphaGeoTilt α q p y := by
      filter_upwards [hq_pos, hp] with y hyq hyp
      rcases hyp.eq_or_lt with hp0 | hp_lt
      · rw [alphaGeoTilt_apply, ← hp0, Real.zero_rpow h1α.ne', mul_zero]
      · exact alphaGeoTilt_nonneg α (hyq hp_lt.ne').le hp_lt.le
    have hmeas : AEStronglyMeasurable (alphaGeoTilt α q p) ν :=
      (aemeasurable_alphaGeoTilt α hq_int.aemeasurable hp_int.aemeasurable).aestronglyMeasurable
    have hint : Integrable (alphaGeoTilt α q p) ν := by
      refine ((hq_int.norm.const_mul α).add (hp_int.const_mul (1 - α))).mono' hmeas ?_
      filter_upwards [hq_pos, hp] with y hyq hyp
      dsimp only [Pi.add_apply]
      rcases hyp.eq_or_lt with hp0 | hp_lt
      · rw [alphaGeoTilt_apply, ← hp0, Real.zero_rpow h1α.ne', mul_zero, norm_zero]
        exact add_nonneg (mul_nonneg hα₀.le (norm_nonneg _)) (mul_nonneg h1α.le le_rfl)
      · have hq0 : 0 < q y := hyq hp_lt.ne'
        rw [Real.norm_of_nonneg (alphaGeoTilt_nonneg α hq0.le hp_lt.le),
          Real.norm_of_nonneg hq0.le]
        exact alphaGeoTilt_le_linear_comb ⟨hα₀, hα.2⟩ hq0.le hp_lt.le
    have hsupp_p : 0 < ν (Function.support p) :=
      (integral_pos_iff_support_of_nonneg_ae hp hp_int).1 hp_pos
    have hsub : ∀ᵐ y ∂ν, y ∈ Function.support p → y ∈ Function.support (alphaGeoTilt α q p) := by
      filter_upwards [hq_pos, hp] with y hyq hyp hp_ne
      have hp_lt : 0 < p y := hyp.lt_of_ne' hp_ne
      have hq_lt : 0 < q y := hyq hp_ne
      rw [Function.mem_support, alphaGeoTilt_apply]
      exact (mul_pos (Real.rpow_pos_of_pos hq_lt α) (Real.rpow_pos_of_pos hp_lt (1 - α))).ne'
    have hsupp_tilt : 0 < ν (Function.support (alphaGeoTilt α q p)) :=
      hsupp_p.trans_le (measure_mono_ae hsub)
    exact (integral_pos_iff_support_of_nonneg_ae hnn hint).2 hsupp_tilt

end GeoTilt

/-! ### Normalized $\alpha$-geometric tilts -/

section NormGeoTilt

/-- $L^1(\nu)$-normalized $\alpha$-geometric tilt density
`(∫ z, alphaGeoTilt α q p z ∂ν)⁻¹ * alphaGeoTilt α q p y`. -/
noncomputable def normAlphaGeoTilt {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) (y : Y) : ℝ :=
  (∫ z, alphaGeoTilt α q p z ∂ν)⁻¹ * alphaGeoTilt α q p y

/-- Definitional unfolding of `normAlphaGeoTilt` as a function. -/
theorem normAlphaGeoTilt_def {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) :
    normAlphaGeoTilt α q p ν = fun y ↦ (∫ z, alphaGeoTilt α q p z ∂ν)⁻¹ * alphaGeoTilt α q p y := by
  rfl

/-- Pointwise evaluation of `normAlphaGeoTilt`. -/
@[simp, grind =]
theorem normAlphaGeoTilt_apply {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (q p : Y → ℝ) (ν : Measure Y) (y : Y) :
    normAlphaGeoTilt α q p ν y = (∫ z, alphaGeoTilt α q p z ∂ν)⁻¹ * alphaGeoTilt α q p y := by
  rfl

/-- Pointwise nonnegativity of `normAlphaGeoTilt` from `ν`-a.e. nonnegativity and pointwise
nonnegativity of `q` and `p` at `y`. -/
theorem normAlphaGeoTilt_nonneg {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {q p : Y → ℝ} {ν : Measure Y} (hq_ae : ∀ᵐ z ∂ν, 0 ≤ q z) (hp_ae : ∀ᵐ z ∂ν, 0 ≤ p z)
    {y : Y} (hq : 0 ≤ q y) (hp : 0 ≤ p y) :
    0 ≤ normAlphaGeoTilt α q p ν y := by
  rw [normAlphaGeoTilt_apply]
  have hZ : 0 ≤ ∫ z, alphaGeoTilt α q p z ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hq_ae, hp_ae] with z hqz hpz
    exact alphaGeoTilt_nonneg α hqz hpz
  exact mul_nonneg (inv_nonneg.2 hZ) (alphaGeoTilt_nonneg α hq hp)

/-- Measurability of `normAlphaGeoTilt`. -/
@[fun_prop]
theorem measurable_normAlphaGeoTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {q p : Y → ℝ} (ν : Measure Y) (hq : Measurable q) (hp : Measurable p) :
    Measurable (normAlphaGeoTilt α q p ν) := by
  rw [normAlphaGeoTilt_def]
  exact (measurable_alphaGeoTilt α hq hp).const_mul _

/-- Integrability of `normAlphaGeoTilt` whenever `alphaGeoTilt α q p` is `ν`-integrable. -/
theorem integrable_normAlphaGeoTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {q p : Y → ℝ} {ν : Measure Y} (h_int : Integrable (alphaGeoTilt α q p) ν) :
    Integrable (normAlphaGeoTilt α q p ν) ν := by
  rw [normAlphaGeoTilt_def]
  exact h_int.const_mul _

/-- Unit total integral of `normAlphaGeoTilt` when the normalizing integral is nonzero. -/
theorem integral_normAlphaGeoTilt_eq_one {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {q p : Y → ℝ} {ν : Measure Y} (hne : ∫ z, alphaGeoTilt α q p z ∂ν ≠ 0) :
    ∫ y, normAlphaGeoTilt α q p ν y ∂ν = 1 := by
  rw [normAlphaGeoTilt_def, integral_const_mul, inv_mul_cancel₀ hne]

end NormGeoTilt

/-! ### $\alpha$-Mixture tilts -/

section MixtureTilt

/-- Pointwise $\alpha$-mixture tilt `k₀ y * (m y / p y) ^ (α - 1)` for functions
`k₀, m, p : Y → ℝ` and exponent `α : ℝ`. -/
noncomputable def alphaMixtureTilt {Y : Type*} (α : ℝ) (k₀ m p : Y → ℝ) (y : Y) : ℝ :=
  k₀ y * (m y / p y) ^ (α - 1)

/-- Definitional unfolding of `alphaMixtureTilt` as a function. -/
theorem alphaMixtureTilt_def {Y : Type*} (α : ℝ) (k₀ m p : Y → ℝ) :
    alphaMixtureTilt α k₀ m p = fun y ↦ k₀ y * (m y / p y) ^ (α - 1) := by rfl

/-- Pointwise evaluation of `alphaMixtureTilt`. -/
@[simp, grind =]
theorem alphaMixtureTilt_apply {Y : Type*} (α : ℝ) (k₀ m p : Y → ℝ) (y : Y) :
    alphaMixtureTilt α k₀ m p y = k₀ y * (m y / p y) ^ (α - 1) := by rfl

/-- Inverted-ratio representation `k₀ y * (p y / m y) ^ (1 - α)` for `alphaMixtureTilt` when
`0 ≤ m y`, `0 ≤ p y`, and `α < 1`. -/
theorem alphaMixtureTilt_eq_mul_div_rpow {Y : Type*} {α : ℝ} (k₀ m p : Y → ℝ) {y : Y}
    (hm : 0 ≤ m y) (hp : 0 ≤ p y) (hα : α < 1) :
    alphaMixtureTilt α k₀ m p y = k₀ y * (p y / m y) ^ (1 - α) := by
  rw [alphaMixtureTilt_apply]
  have h1α : 0 < 1 - α := sub_pos.2 hα
  have hα1 : α - 1 = -(1 - α) := by ring
  rw [hα1, Real.rpow_neg (div_nonneg hm hp), ← Real.inv_rpow (div_nonneg hm hp), inv_div]

/-- Pointwise nonnegativity of `alphaMixtureTilt` when `0 ≤ k₀ y`, `0 ≤ m y`, and `0 ≤ p y`. -/
theorem alphaMixtureTilt_nonneg {Y : Type*} (α : ℝ) {k₀ m p : Y → ℝ} {y : Y}
    (hk₀ : 0 ≤ k₀ y) (hm : 0 ≤ m y) (hp : 0 ≤ p y) :
    0 ≤ alphaMixtureTilt α k₀ m p y := by
  rw [alphaMixtureTilt_apply]
  exact mul_nonneg hk₀ (Real.rpow_nonneg (div_nonneg hm hp) (α - 1))

/-- **Pointwise mixture-to-geometric tilt domination**: if `0 < w`, `w * k₀ y ≤ m y`, `0 ≤ m y`,
`0 ≤ p y`, and `α < 1`, then `alphaMixtureTilt α k₀ m p y ≤ w⁻¹ * alphaGeoTilt α m p y`. -/
theorem alphaMixtureTilt_le_inv_mul_alphaGeoTilt {Y : Type*} {α w : ℝ}
    {k₀ m p : Y → ℝ} {y : Y} (hw : 0 < w) (hkm : w * k₀ y ≤ m y)
    (hm : 0 ≤ m y) (hp : 0 ≤ p y) (hα : α < 1) :
    alphaMixtureTilt α k₀ m p y ≤ w⁻¹ * alphaGeoTilt α m p y := by
  have h1α : 0 < 1 - α := sub_pos.2 hα
  rcases hm.eq_or_lt with hm0 | hm_pos
  · rw [alphaMixtureTilt_apply, ← hm0, zero_div, Real.zero_rpow (sub_ne_zero.2 hα.ne), mul_zero]
    exact mul_nonneg (inv_nonneg.2 hw.le) (alphaGeoTilt_nonneg α hm hp)
  · rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [alphaMixtureTilt_apply, ← hp0, div_zero, Real.zero_rpow (sub_ne_zero.2 hα.ne),
        mul_zero, alphaGeoTilt_apply, ← hp0, Real.zero_rpow h1α.ne', mul_zero, mul_zero]
    · rw [alphaMixtureTilt_eq_mul_div_rpow k₀ m p hm hp hα,
        Real.div_rpow hp_pos.le hm_pos.le]
      have hk_le : k₀ y ≤ w⁻¹ * m y := (le_inv_mul_iff₀ hw).2 hkm
      have hrpow_nn : 0 ≤ p y ^ (1 - α) / m y ^ (1 - α) :=
        div_nonneg (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hm_pos.le _)
      refine (mul_le_mul_of_nonneg_right hk_le hrpow_nn).trans_eq ?_
      have hm_eq : m y / m y ^ (1 - α) = m y ^ α := by
        nth_rw 1 [← Real.rpow_one (m y)]
        rw [← Real.rpow_sub hm_pos, sub_sub_cancel]
      rw [alphaGeoTilt_apply]
      calc
        w⁻¹ * m y * (p y ^ (1 - α) / m y ^ (1 - α))
          = w⁻¹ * ((m y / m y ^ (1 - α)) * p y ^ (1 - α)) := by ring
        _ = w⁻¹ * (m y ^ α * p y ^ (1 - α)) := by rw [hm_eq]

/-- Measurability of `alphaMixtureTilt` from measurability of `k₀`, `m`, and `p`. -/
@[fun_prop]
theorem measurable_alphaMixtureTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {k₀ m p : Y → ℝ} (hk₀ : Measurable k₀) (hm : Measurable m) (hp : Measurable p) :
    Measurable (alphaMixtureTilt α k₀ m p) := by
  rw [alphaMixtureTilt_def]
  exact hk₀.mul ((hm.div hp).pow_const (α - 1))

/-- Almost-everywhere measurability of `alphaMixtureTilt` from that of `k₀`, `m`, and `p`. -/
@[fun_prop]
theorem aemeasurable_alphaMixtureTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {k₀ m p : Y → ℝ} {ν : Measure Y}
    (hk₀ : AEMeasurable k₀ ν) (hm : AEMeasurable m ν) (hp : AEMeasurable p ν) :
    AEMeasurable (alphaMixtureTilt α k₀ m p) ν := by
  rw [alphaMixtureTilt_def]
  exact hk₀.mul ((hm.div hp).pow_const (α - 1))

/-- Integrability of `alphaMixtureTilt α k₀ m p` for `α ∈ [0, 1)` under the domination condition
`w * k₀ ≤ m` and integrability of `m` and `p`. -/
theorem integrable_alphaMixtureTilt {Y : Type*} [MeasurableSpace Y] {α w : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hw : 0 < w) {k₀ m p : Y → ℝ} {ν : Measure Y}
    (hk₀_meas : AEMeasurable k₀ ν) (hk₀_nn : ∀ᵐ y ∂ν, 0 ≤ k₀ y)
    (hkm : ∀ᵐ y ∂ν, w * k₀ y ≤ m y) (hm_nn : ∀ᵐ y ∂ν, 0 ≤ m y) (hp_nn : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hm_int : Integrable m ν) (hp_int : Integrable p ν) :
    Integrable (alphaMixtureTilt α k₀ m p) ν := by
  have hmeas : AEStronglyMeasurable (alphaMixtureTilt α k₀ m p) ν :=
    (aemeasurable_alphaMixtureTilt α hk₀_meas hm_int.aemeasurable
      hp_int.aemeasurable).aestronglyMeasurable
  refine ((integrable_alphaGeoTilt hα hm_nn hp_nn hm_int hp_int).const_mul w⁻¹).mono' hmeas ?_
  filter_upwards [hk₀_nn, hkm, hm_nn, hp_nn] with y hky hle hmy hpy
  rw [Real.norm_of_nonneg (alphaMixtureTilt_nonneg α hky hmy hpy)]
  exact alphaMixtureTilt_le_inv_mul_alphaGeoTilt hw hle hmy hpy hα.2

/-- **Integral bound for `alphaMixtureTilt`**: for `α ∈ [0, 1)` and `w * k₀ ≤ m` `ν`-a.e.,
`∫ y, alphaMixtureTilt α k₀ m p y ∂ν ≤ w⁻¹ * (∫ y, m y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α)`. -/
theorem integral_alphaMixtureTilt_le {Y : Type*} [MeasurableSpace Y] {α w : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hw : 0 < w) {k₀ m p : Y → ℝ} {ν : Measure Y}
    (hk₀_meas : AEMeasurable k₀ ν) (hk₀_nn : ∀ᵐ y ∂ν, 0 ≤ k₀ y)
    (hkm : ∀ᵐ y ∂ν, w * k₀ y ≤ m y) (hm_nn : ∀ᵐ y ∂ν, 0 ≤ m y) (hp_nn : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hm_int : Integrable m ν) (hp_int : Integrable p ν) :
    ∫ y, alphaMixtureTilt α k₀ m p y ∂ν ≤
      w⁻¹ * (∫ y, m y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α) := by
  have hintL := integrable_alphaMixtureTilt hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn hm_int hp_int
  have hintR := (integrable_alphaGeoTilt hα hm_nn hp_nn hm_int hp_int).const_mul w⁻¹
  have hle : (alphaMixtureTilt α k₀ m p) ≤ᵐ[ν] fun y ↦ w⁻¹ * alphaGeoTilt α m p y := by
    filter_upwards [hkm, hm_nn, hp_nn] with y hle hmy hpy
    exact alphaMixtureTilt_le_inv_mul_alphaGeoTilt hw hle hmy hpy hα.2
  calc
    ∫ y, alphaMixtureTilt α k₀ m p y ∂ν
      ≤ ∫ y, w⁻¹ * alphaGeoTilt α m p y ∂ν := integral_mono_ae hintL hintR hle
    _ = w⁻¹ * ∫ y, alphaGeoTilt α m p y ∂ν := integral_const_mul _ _
    _ ≤ w⁻¹ * ((∫ y, m y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left
          (integral_alphaGeoTilt_le_rpow hα hm_nn hp_nn hm_int hp_int) (inv_nonneg.2 hw.le)
    _ = w⁻¹ * (∫ y, m y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α) := (mul_assoc _ _ _).symm

/-- **Strict positivity of `alphaMixtureTilt` integral**: for `α ∈ [0, 1)`, if `0 < p` implies
`0 < k₀` and `0 < m` `ν`-a.e. and `0 < ∫ y, p y ∂ν`, then
`0 < ∫ y, alphaMixtureTilt α k₀ m p y ∂ν`. -/
theorem integral_alphaMixtureTilt_pos {Y : Type*} [MeasurableSpace Y] {α w : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hw : 0 < w) {k₀ m p : Y → ℝ} {ν : Measure Y}
    (hk₀_meas : AEMeasurable k₀ ν) (hk₀_nn : ∀ᵐ y ∂ν, 0 ≤ k₀ y)
    (hkm : ∀ᵐ y ∂ν, w * k₀ y ≤ m y) (hm_nn : ∀ᵐ y ∂ν, 0 ≤ m y) (hp_nn : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hm_int : Integrable m ν) (hp_int : Integrable p ν)
    (h_supp : ∀ᵐ y ∂ν, 0 < p y → 0 < k₀ y ∧ 0 < m y) (hp_pos : 0 < ∫ y, p y ∂ν) :
    0 < ∫ y, alphaMixtureTilt α k₀ m p y ∂ν := by
  have hnn : ∀ᵐ y ∂ν, 0 ≤ alphaMixtureTilt α k₀ m p y := by
    filter_upwards [hk₀_nn, hm_nn, hp_nn] with y hky hmy hpy
    exact alphaMixtureTilt_nonneg α hky hmy hpy
  have hint := integrable_alphaMixtureTilt hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn hm_int hp_int
  have hsupp_p : 0 < ν (Function.support p) :=
    (integral_pos_iff_support_of_nonneg_ae hp_nn hp_int).1 hp_pos
  have hsub : ∀ᵐ y ∂ν,
      y ∈ Function.support p → y ∈ Function.support (alphaMixtureTilt α k₀ m p) := by
    filter_upwards [hp_nn, h_supp] with y hpy hsupp hp_ne
    have hp_lt : 0 < p y := hpy.lt_of_ne' hp_ne
    obtain ⟨hk_lt, hm_lt⟩ := hsupp hp_lt
    rw [Function.mem_support, alphaMixtureTilt_apply]
    exact (mul_pos hk_lt (Real.rpow_pos_of_pos (div_pos hm_lt hp_lt) (α - 1))).ne'
  have hsupp_tilt : 0 < ν (Function.support (alphaMixtureTilt α k₀ m p)) :=
    hsupp_p.trans_le (measure_mono_ae hsub)
  exact (integral_pos_iff_support_of_nonneg_ae hnn hint).2 hsupp_tilt

end MixtureTilt

/-! ### Normalized $\alpha$-mixture tilts -/

section NormMixtureTilt

/-- $L^1(\nu)$-normalized $\alpha$-mixture tilt density
`(∫ z, alphaMixtureTilt α k₀ m p z ∂ν)⁻¹ * alphaMixtureTilt α k₀ m p y`. -/
noncomputable def normAlphaMixtureTilt {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (k₀ m p : Y → ℝ) (ν : Measure Y) (y : Y) : ℝ :=
  (∫ z, alphaMixtureTilt α k₀ m p z ∂ν)⁻¹ * alphaMixtureTilt α k₀ m p y

/-- Definitional unfolding of `normAlphaMixtureTilt` as a function. -/
theorem normAlphaMixtureTilt_def {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (k₀ m p : Y → ℝ) (ν : Measure Y) :
    normAlphaMixtureTilt α k₀ m p ν =
      fun y ↦ (∫ z, alphaMixtureTilt α k₀ m p z ∂ν)⁻¹ * alphaMixtureTilt α k₀ m p y := by
  rfl

/-- Pointwise evaluation of `normAlphaMixtureTilt`. -/
@[simp, grind =]
theorem normAlphaMixtureTilt_apply {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (k₀ m p : Y → ℝ) (ν : Measure Y) (y : Y) :
    normAlphaMixtureTilt α k₀ m p ν y =
      (∫ z, alphaMixtureTilt α k₀ m p z ∂ν)⁻¹ * alphaMixtureTilt α k₀ m p y := by
  rfl

/-- Pointwise nonnegativity of `normAlphaMixtureTilt` from `ν`-a.e. nonnegativity and pointwise
nonnegativity of `k₀`, `m`, and `p` at `y`. -/
theorem normAlphaMixtureTilt_nonneg {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {k₀ m p : Y → ℝ} {ν : Measure Y} (hk₀_ae : ∀ᵐ z ∂ν, 0 ≤ k₀ z)
    (hm_ae : ∀ᵐ z ∂ν, 0 ≤ m z) (hp_ae : ∀ᵐ z ∂ν, 0 ≤ p z)
    {y : Y} (hk₀ : 0 ≤ k₀ y) (hm : 0 ≤ m y) (hp : 0 ≤ p y) :
    0 ≤ normAlphaMixtureTilt α k₀ m p ν y := by
  rw [normAlphaMixtureTilt_apply]
  have hZ : 0 ≤ ∫ z, alphaMixtureTilt α k₀ m p z ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hk₀_ae, hm_ae, hp_ae] with z hkz hmz hpz
    exact alphaMixtureTilt_nonneg α hkz hmz hpz
  exact mul_nonneg (inv_nonneg.2 hZ) (alphaMixtureTilt_nonneg α hk₀ hm hp)

/-- Measurability of `normAlphaMixtureTilt`. -/
@[fun_prop]
theorem measurable_normAlphaMixtureTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {k₀ m p : Y → ℝ} (ν : Measure Y)
    (hk₀ : Measurable k₀) (hm : Measurable m) (hp : Measurable p) :
    Measurable (normAlphaMixtureTilt α k₀ m p ν) := by
  rw [normAlphaMixtureTilt_def]
  exact (measurable_alphaMixtureTilt α hk₀ hm hp).const_mul _

/-- Integrability of `normAlphaMixtureTilt` whenever `alphaMixtureTilt α k₀ m p` is
`ν`-integrable. -/
theorem integrable_normAlphaMixtureTilt {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {k₀ m p : Y → ℝ} {ν : Measure Y} (h_int : Integrable (alphaMixtureTilt α k₀ m p) ν) :
    Integrable (normAlphaMixtureTilt α k₀ m p ν) ν := by
  rw [normAlphaMixtureTilt_def]
  exact h_int.const_mul _

/-- Unit total integral of `normAlphaMixtureTilt` when the normalizing integral is nonzero. -/
theorem integral_normAlphaMixtureTilt_eq_one {Y : Type*} [MeasurableSpace Y] (α : ℝ)
    {k₀ m p : Y → ℝ} {ν : Measure Y} (hne : ∫ z, alphaMixtureTilt α k₀ m p z ∂ν ≠ 0) :
    ∫ y, normAlphaMixtureTilt α k₀ m p ν y ∂ν = 1 := by
  rw [normAlphaMixtureTilt_def, integral_const_mul, inv_mul_cancel₀ hne]

end NormMixtureTilt

/-! ### Tilted probability measures -/

section TiltMeasures

/-- Normalized tilted measure obtained by reweighting `ν` by the normalized nonnegative density
`y ↦ (∫ z, φ z ∂ν)⁻¹ * φ y`. -/
noncomputable def alphaTiltMeasure {Y : Type*} [MeasurableSpace Y]
    (φ : Y → ℝ) (ν : Measure Y) : Measure Y :=
  ν.withDensity (fun y ↦ ENNReal.ofReal ((∫ z, φ z ∂ν)⁻¹ * φ y))

/-- Definitional unfolding of `alphaTiltMeasure`. -/
theorem alphaTiltMeasure_def {Y : Type*} [MeasurableSpace Y]
    (φ : Y → ℝ) (ν : Measure Y) :
    alphaTiltMeasure φ ν =
      ν.withDensity (fun y ↦ ENNReal.ofReal ((∫ z, φ z ∂ν)⁻¹ * φ y)) := by
  rfl

/-- Evaluation of `alphaTiltMeasure` on a measurable set. -/
@[simp, grind =]
theorem alphaTiltMeasure_apply {Y : Type*} [MeasurableSpace Y]
    (φ : Y → ℝ) (ν : Measure Y) {s : Set Y} (hs : MeasurableSet s) :
    alphaTiltMeasure φ ν s =
      ∫⁻ y in s, ENNReal.ofReal ((∫ z, φ z ∂ν)⁻¹ * φ y) ∂ν := by
  rw [alphaTiltMeasure_def, withDensity_apply _ hs]

/-- **Probability-measure criterion for `alphaTiltMeasure`**: if `φ` is `ν`-a.e. nonnegative,
`ν`-integrable, and has strictly positive integral, then `alphaTiltMeasure φ ν` is a probability
measure. -/
theorem isProbabilityMeasure_alphaTiltMeasure {Y : Type*} [MeasurableSpace Y]
    {φ : Y → ℝ} {ν : Measure Y} (hφ_nn : ∀ᵐ y ∂ν, 0 ≤ φ y) (hφ_int : Integrable φ ν)
    (hφ_pos : 0 < ∫ y, φ y ∂ν) :
    IsProbabilityMeasure (alphaTiltMeasure φ ν) := by
  set Z : ℝ := ∫ z, φ z ∂ν
  have hg_nn : ∀ᵐ y ∂ν, 0 ≤ Z⁻¹ * φ y :=
    hφ_nn.mono fun _ hy ↦ mul_nonneg (inv_nonneg.2 hφ_pos.le) hy
  have hg_int : Integrable (fun y ↦ Z⁻¹ * φ y) ν := hφ_int.const_mul Z⁻¹
  have hg_one : ∫ y, Z⁻¹ * φ y ∂ν = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ hφ_pos.ne']
  refine ⟨?_⟩
  rw [alphaTiltMeasure_apply _ _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_one, ENNReal.ofReal_one]

/-- The $\alpha$-geometric tilted measure `alphaTiltMeasure (alphaGeoTilt α q p) ν` is a
probability measure for `α ∈ [0, 1)` under `ν`-integrable nonnegative `q, p` with `0 < ∫ p` and
`p ≠ 0 → 0 < q` `ν`-a.e. -/
theorem alphaTiltMeasure_geo_isProbabilityMeasure {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) {q p : Y → ℝ} {ν : Measure Y}
    (hq_nn : ∀ᵐ y ∂ν, 0 ≤ q y) (hp_nn : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hq_pos : ∀ᵐ y ∂ν, p y ≠ 0 → 0 < q y)
    (hq_int : Integrable q ν) (hp_int : Integrable p ν) (hp_pos : 0 < ∫ y, p y ∂ν) :
    IsProbabilityMeasure (alphaTiltMeasure (alphaGeoTilt α q p) ν) := by
  have hnn : ∀ᵐ y ∂ν, 0 ≤ alphaGeoTilt α q p y := by
    filter_upwards [hq_nn, hp_nn] with y hyq hyp
    exact alphaGeoTilt_nonneg α hyq hyp
  exact isProbabilityMeasure_alphaTiltMeasure hnn
    (integrable_alphaGeoTilt hα hq_nn hp_nn hq_int hp_int)
    (integral_alphaGeoTilt_pos hα hq_pos hp_nn hq_int hp_int hp_pos)

/-- The $\alpha$-mixture tilted measure `alphaTiltMeasure (alphaMixtureTilt α k₀ m p) ν` is a
probability measure for `α ∈ [0, 1)` under `w * k₀ ≤ m`, integrability of `m, p`, `0 < ∫ p`,
and `0 < p → 0 < k₀ ∧ 0 < m` `ν`-a.e. -/
theorem alphaTiltMeasure_mixture_isProbabilityMeasure {Y : Type*} [MeasurableSpace Y] {α w : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hw : 0 < w) {k₀ m p : Y → ℝ} {ν : Measure Y}
    (hk₀_meas : AEMeasurable k₀ ν) (hk₀_nn : ∀ᵐ y ∂ν, 0 ≤ k₀ y)
    (hkm : ∀ᵐ y ∂ν, w * k₀ y ≤ m y) (hm_nn : ∀ᵐ y ∂ν, 0 ≤ m y) (hp_nn : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hm_int : Integrable m ν) (hp_int : Integrable p ν)
    (h_supp : ∀ᵐ y ∂ν, 0 < p y → 0 < k₀ y ∧ 0 < m y) (hp_pos : 0 < ∫ y, p y ∂ν) :
    IsProbabilityMeasure (alphaTiltMeasure (alphaMixtureTilt α k₀ m p) ν) := by
  have hnn : ∀ᵐ y ∂ν, 0 ≤ alphaMixtureTilt α k₀ m p y := by
    filter_upwards [hk₀_nn, hm_nn, hp_nn] with y hky hmy hpy
    exact alphaMixtureTilt_nonneg α hky hmy hpy
  exact isProbabilityMeasure_alphaTiltMeasure hnn
    (integrable_alphaMixtureTilt hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn hm_int hp_int)
    (integral_alphaMixtureTilt_pos hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn hm_int hp_int h_supp
      hp_pos)

end TiltMeasures

/-! ### Concrete Bernoulli non-vacuity witness -/

section Witnesses

/-- **Concrete Bernoulli non-vacuity witness on `Bool`**: for the fair Bernoulli reference
measure on `Bool`, `α = 1 / 2`, `w = 1 / 2`, and non-constant strictly positive functions
`k₀`, `m`, `p` satisfying `w * k₀ ≤ m`, both the geometric and mixture tilt integrals are strictly
positive, both tilted measures are probability measures, and the mixture upper bound holds. -/
theorem exists_bool_alphaTilt_witness :
    ∃ (α w : ℝ) (k₀ m p : Bool → ℝ) (ν : Measure Bool),
      α ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < w ∧
      (∀ y, 0 ≤ k₀ y ∧ w * k₀ y ≤ m y ∧ 0 ≤ m y ∧ 0 < p y) ∧
      0 < ∫ y, alphaGeoTilt α m p y ∂ν ∧
      0 < ∫ y, alphaMixtureTilt α k₀ m p y ∂ν ∧
      IsProbabilityMeasure (alphaTiltMeasure (alphaGeoTilt α m p) ν) ∧
      IsProbabilityMeasure (alphaTiltMeasure (alphaMixtureTilt α k₀ m p) ν) ∧
      ∫ y, alphaMixtureTilt α k₀ m p y ∂ν ≤
        w⁻¹ * (∫ y, m y ∂ν) ^ α * (∫ y, p y ∂ν) ^ (1 - α) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ν : Measure Bool := bernoulliMeasure true false q
  let k₀ : Bool → ℝ := fun b ↦ if b then 1 else 2
  let m : Bool → ℝ := fun b ↦ if b then 1 else 4
  let p : Bool → ℝ := fun b ↦ if b then 4 else 1
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hpt : ∀ y : Bool, 0 ≤ k₀ y ∧ (1 / 2 : ℝ) * k₀ y ≤ m y ∧ 0 ≤ m y ∧ 0 < p y := by
    intro y
    cases y <;> norm_num [k₀, m, p]
  have hk₀_meas : AEMeasurable k₀ ν := (measurable_of_countable k₀).aemeasurable
  have hk₀_nn : ∀ᵐ y ∂ν, 0 ≤ k₀ y := Filter.Eventually.of_forall fun y ↦ (hpt y).1
  have hkm : ∀ᵐ y ∂ν, (1 / 2 : ℝ) * k₀ y ≤ m y := Filter.Eventually.of_forall fun y ↦ (hpt y).2.1
  have hm_nn : ∀ᵐ y ∂ν, 0 ≤ m y := Filter.Eventually.of_forall fun y ↦ (hpt y).2.2.1
  have hp_nn : ∀ᵐ y ∂ν, 0 ≤ p y := Filter.Eventually.of_forall fun y ↦ (hpt y).2.2.2.le
  have hm_pos_ae : ∀ᵐ y ∂ν, p y ≠ 0 → 0 < m y := Filter.Eventually.of_forall fun y _ ↦ by
    cases y <;> norm_num [m]
  have h_supp : ∀ᵐ y ∂ν, 0 < p y → 0 < k₀ y ∧ 0 < m y :=
    Filter.Eventually.of_forall fun y _ ↦ by cases y <;> norm_num [k₀, m]
  have hm_int : Integrable m ν := integrable_bernoulliMeasure true false q m
  have hp_int : Integrable p ν := integrable_bernoulliMeasure true false q p
  have hp_pos : 0 < ∫ y, p y ∂ν := by
    rw [integral_bernoulliMeasure]
    norm_num [q, p]
  refine ⟨1 / 2, 1 / 2, k₀, m, p, ν, hα, hw, hpt, ?_, ?_, ?_, ?_, ?_⟩
  · exact integral_alphaGeoTilt_pos hα hm_pos_ae hp_nn hm_int hp_int hp_pos
  · exact integral_alphaMixtureTilt_pos hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn hm_int hp_int
      h_supp hp_pos
  · exact alphaTiltMeasure_geo_isProbabilityMeasure hα hm_nn hp_nn hm_pos_ae hm_int hp_int hp_pos
  · exact alphaTiltMeasure_mixture_isProbabilityMeasure hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn
      hm_int hp_int h_supp hp_pos
  · exact integral_alphaMixtureTilt_le hα hw hk₀_meas hk₀_nn hkm hm_nn hp_nn hm_int hp_int

end Witnesses

end InformationTheory
