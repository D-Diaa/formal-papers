module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Quantile

/-!
# Exponential Quantiles and Exponential-Weight Change of Variables

This module develops the exponential quantile function `ProbabilityTheory.expQuantile` of a
real-valued random variable `Y : Ω → ℝ` under a measure `μ : Measure Ω`, defined at level
`D : ℝ` as the `(1 - Real.exp (-D))`-quantile of the pushforward law of `|Y|`:
`expQuantile μ Y D = (μ.map (fun ω ↦ |Y ω|)).quantile (1 - Real.exp (-D))`.

In tail-quantile and concentration analysis, indexing the quantile of `|Y|` by `1 - exp (-D)`
places the exponential tail threshold `ℙ(|Y| > expQuantile μ Y D) ≤ exp (-D)` at rate `D`, while
calibrating the standard rate-`1` exponential law `expMeasure 1` to satisfy
`expQuantile (expMeasure 1) id D = D` for all `D ≥ 0`. Moreover, pushing forward the unit
exponential distribution along `t ↦ 1 - exp (-t)` to the uniform law on `(0, 1)` shows that
`t ↦ expQuantile μ Y t` is a measure-preserving transport from `expMeasure 1` to the law of
`|Y|`, yielding an exact exponential-weight change-of-variables formula for `∫ ω, |Y ω| ∂μ` and
general measurable functions of `|Y|`.

## Main declarations

* `ProbabilityTheory.expQuantile`, `ProbabilityTheory.expQuantile_def`,
  `ProbabilityTheory.expQuantile_eq_quantile_abs`, `ProbabilityTheory.expQuantile_of_nonpos`:
  definition, unfolding identities, and vanishing at nonpositive levels.
* `ProbabilityTheory.expQuantile_eq_sInf`, `ProbabilityTheory.expQuantile_le_iff`,
  `ProbabilityTheory.lt_expQuantile_iff`, `ProbabilityTheory.expQuantile_nonneg`,
  `ProbabilityTheory.monotoneOn_expQuantile`, `ProbabilityTheory.expQuantile_mono`,
  `ProbabilityTheory.monotone_expQuantile`, `ProbabilityTheory.measurable_expQuantile`:
  infimum representation, Galois characterization, nonnegativity, monotonicity, and measurability.
* `ProbabilityTheory.measureReal_abs_le_expQuantile`,
  `ProbabilityTheory.measureReal_abs_gt_le_exp_neg`,
  `ProbabilityTheory.expQuantile_le_of_measureReal_abs_gt_le`,
  `ProbabilityTheory.lt_expQuantile_of_measureReal_abs_le_lt`,
  `ProbabilityTheory.le_expQuantile_of_measureReal_abs_le_lt`: tail probability bounds and
  sufficient comparison criteria.
* `ProbabilityTheory.expQuantile_congr_ae`, `ProbabilityTheory.expQuantile_congr_identDistrib`,
  `ProbabilityTheory.expQuantile_abs`, `ProbabilityTheory.expQuantile_neg`,
  `ProbabilityTheory.expQuantile_const`, `ProbabilityTheory.expQuantile_zero`,
  `ProbabilityTheory.expQuantile_const_mul`, `ProbabilityTheory.expQuantile_pow`,
  `ProbabilityTheory.expQuantile_abs_rpow`, `ProbabilityTheory.expQuantile_rpow`,
  `ProbabilityTheory.expQuantile_mono_ae`: congruence, invariance, scaling, and power identities.
* `ProbabilityTheory.expMeasure_one_eq_withDensity_Ioi`,
  `ProbabilityTheory.measurePreserving_one_sub_exp_neg`,
  `ProbabilityTheory.measurePreserving_expQuantile`,
  `ProbabilityTheory.measurePreserving_expQuantile_withDensity`,
  `ProbabilityTheory.integrable_expQuantile_expMeasure_iff`,
  `ProbabilityTheory.integrableOn_exp_neg_mul_expQuantile_iff`,
  `ProbabilityTheory.integral_expQuantile_expMeasure`,
  `ProbabilityTheory.setIntegral_exp_neg_mul_expQuantile`,
  `ProbabilityTheory.integral_comp_expQuantile_expMeasure`,
  `ProbabilityTheory.setIntegral_exp_neg_smul_expQuantile`,
  `ProbabilityTheory.setIntegral_quantile_abs_eq_integral_abs`,
  `ProbabilityTheory.lintegral_exp_neg_mul_expQuantile`: exponential-measure pushforward and
  change-of-variables integral bridges.
* `ProbabilityTheory.expQuantile_id_rademacherMeasure`,
  `ProbabilityTheory.expQuantile_id_expMeasure`,
  `ProbabilityTheory.expQuantile_id_expMeasure_one`,
  `ProbabilityTheory.exists_strict_mono_expQuantile`: Rademacher, exponential, and discrete
  two-level jump witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Definition and core Galois properties -/

section Core

/-- The exponential quantile of a real-valued map `Y : Ω → ℝ` under a measure `μ : Measure Ω` at
level `D : ℝ`, defined as the `(1 - Real.exp (-D))`-quantile of the pushforward law of `|Y|`. -/
noncomputable def expQuantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (D : ℝ) : ℝ :=
  (μ.map (fun ω ↦ |Y ω|)).quantile (1 - Real.exp (-D))

/-- Function-level unfolding of `ProbabilityTheory.expQuantile`. -/
theorem expQuantile_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    expQuantile μ Y = fun D ↦ (μ.map (fun ω ↦ |Y ω|)).quantile (1 - Real.exp (-D)) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.expQuantile` as a quantile of `μ.map (|Y ·|)`. -/
@[grind =]
theorem expQuantile_eq_quantile_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (D : ℝ) :
    expQuantile μ Y D = (μ.map (fun ω ↦ |Y ω|)).quantile (1 - Real.exp (-D)) :=
  (rfl)

/-- At any nonpositive level `D ≤ 0`, `ProbabilityTheory.expQuantile` equals `0`. -/
@[simp]
theorem expQuantile_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) {D : ℝ} (hD : D ≤ 0) :
    expQuantile μ Y D = 0 := by
  rw [expQuantile_eq_quantile_abs]
  exact Measure.quantile_of_nonpos _ (by linarith [Real.one_le_exp (neg_nonneg.mpr hD)])

private lemma one_sub_exp_neg_pos {D : ℝ} (hD : 0 < D) : 0 < 1 - Real.exp (-D) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hD))

private lemma one_sub_exp_neg_lt_one (D : ℝ) : 1 - Real.exp (-D) < 1 :=
  sub_lt_self 1 (Real.exp_pos (-D))

private lemma one_sub_exp_neg_mem_Ioo {D : ℝ} (hD : 0 < D) :
    1 - Real.exp (-D) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨one_sub_exp_neg_pos hD, one_sub_exp_neg_lt_one D⟩

private lemma aemeasurable_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y μ) : AEMeasurable (fun ω ↦ |Y ω|) μ :=
  continuous_abs.measurable.comp_aemeasurable hY

private lemma isProbabilityMeasure_map_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    IsProbabilityMeasure (μ.map (fun ω ↦ |Y ω|)) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_abs hY)).mpr inferInstance

/-- **Galois characterization of `ProbabilityTheory.expQuantile`.** For `0 < D`,
`expQuantile μ Y D ≤ y ↔ 1 - Real.exp (-D) ≤ μ.real {ω | |Y ω| ≤ y}`. -/
theorem expQuantile_le_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {D : ℝ} (hD : 0 < D) {y : ℝ} :
    expQuantile μ Y D ≤ y ↔ 1 - Real.exp (-D) ≤ μ.real {ω | |Y ω| ≤ y} := by
  rw [expQuantile_eq_quantile_abs,
    Measure.quantile_le_iff _ (one_sub_exp_neg_pos hD) (one_sub_exp_neg_lt_one D),
    Measure.cdf_map μ (fun ω ↦ |Y ω|) (aemeasurable_abs hY) y]
  rfl

/-- Infimum representation of `ProbabilityTheory.expQuantile`: for a probability measure `μ`,
an a.e. measurable `Y`, and `0 < D`,
`expQuantile μ Y D = sInf {y | 1 - exp (-D) ≤ μ.real {ω | |Y ω| ≤ y}}`. -/
theorem expQuantile_eq_sInf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {D : ℝ} (hD : 0 < D) :
    expQuantile μ Y D = sInf {y : ℝ | 1 - Real.exp (-D) ≤ μ.real {ω | |Y ω| ≤ y}} := by
  have hmem : expQuantile μ Y D ∈ {y : ℝ | 1 - Real.exp (-D) ≤ μ.real {ω | |Y ω| ≤ y}} :=
    (expQuantile_le_iff μ hY hD).mp le_rfl
  exact (IsLeast.csInf_eq ⟨hmem, fun y hy ↦ (expQuantile_le_iff μ hY hD).mpr hy⟩).symm

/-- Strict Galois characterization of `ProbabilityTheory.expQuantile` for `0 < D`. -/
theorem lt_expQuantile_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {D : ℝ} (hD : 0 < D) {y : ℝ} :
    y < expQuantile μ Y D ↔ μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D) := by
  simpa only [not_le] using (expQuantile_le_iff μ hY hD (y := y)).not

/-- `ProbabilityTheory.expQuantile` is always nonnegative. -/
theorem expQuantile_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (D : ℝ) :
    0 ≤ expQuantile μ Y D := by
  rcases le_or_gt D 0 with hD | hD
  · rw [expQuantile_of_nonpos μ Y hD]
  · have : IsProbabilityMeasure (μ.map (fun ω ↦ |Y ω|)) := isProbabilityMeasure_map_abs μ hY
    have hae : ∀ᵐ x ∂(μ.map (fun ω ↦ |Y ω|)), x ∈ Set.Ici (0 : ℝ) :=
      (ae_map_iff (aemeasurable_abs hY) measurableSet_Ici).mpr
        (ae_of_all _ fun ω ↦ abs_nonneg (Y ω))
    rw [expQuantile_eq_quantile_abs]
    exact Set.OrdConnected.quantile_mem ordConnected_Ici hae
      (one_sub_exp_neg_pos hD) (one_sub_exp_neg_lt_one D)

/-- `ProbabilityTheory.expQuantile` is monotone in `D` on `(0, ∞)`. -/
theorem monotoneOn_expQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    MonotoneOn (expQuantile μ Y) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hle
  rw [expQuantile_eq_quantile_abs, expQuantile_eq_quantile_abs]
  refine Measure.monotoneOn_quantile _ (one_sub_exp_neg_mem_Ioo hD₁)
    (one_sub_exp_neg_mem_Ioo hD₂) ?_
  linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]

/-- Pointwise monotonicity of `ProbabilityTheory.expQuantile` for positive levels
`0 < D₁ ≤ D₂`. -/
theorem expQuantile_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD : D₁ ≤ D₂) :
    expQuantile μ Y D₁ ≤ expQuantile μ Y D₂ :=
  monotoneOn_expQuantile μ Y hD₁ (hD₁.trans_le hD) hD

/-- Global monotonicity of `ProbabilityTheory.expQuantile` in the level `D : ℝ` for an a.e.
measurable random variable on a probability space. -/
theorem monotone_expQuantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    Monotone (expQuantile μ Y) := by
  intro D₁ D₂ hD
  rcases le_or_gt D₁ 0 with h1 | h1
  · rw [expQuantile_of_nonpos μ Y h1]
    exact expQuantile_nonneg μ hY D₂
  · exact expQuantile_mono μ Y h1 hD

/-- Measurability of `D ↦ expQuantile μ Y D`. -/
@[fun_prop]
theorem measurable_expQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    Measurable (expQuantile μ Y) := by
  have heq : expQuantile μ Y =
      fun D ↦ (μ.map (fun ω ↦ |Y ω|)).quantile (1 - Real.exp (-D)) :=
    expQuantile_def μ Y
  rw [heq]
  exact (Measure.measurable_quantile _).comp (by fun_prop)

/-- The closed ball `{ω | |Y ω| ≤ expQuantile μ Y D}` has probability at least
`1 - Real.exp (-D)`. -/
theorem measureReal_abs_le_expQuantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (D : ℝ) :
    1 - Real.exp (-D) ≤ μ.real {ω | |Y ω| ≤ expQuantile μ Y D} := by
  have hcdf := Measure.le_cdf_quantile (μ.map (fun ω ↦ |Y ω|)) (one_sub_exp_neg_lt_one D)
  rw [← expQuantile_eq_quantile_abs, Measure.cdf_map μ (fun ω ↦ |Y ω|) (aemeasurable_abs hY)]
    at hcdf
  exact hcdf

/-- Tail exceedance bound: `μ.real {ω | expQuantile μ Y D < |Y ω|} ≤ Real.exp (-D)`. -/
theorem measureReal_abs_gt_le_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (D : ℝ) :
    μ.real {ω | expQuantile μ Y D < |Y ω|} ≤ Real.exp (-D) := by
  have : IsProbabilityMeasure (μ.map (fun ω ↦ |Y ω|)) := isProbabilityMeasure_map_abs μ hY
  have htail : μ.real {ω | expQuantile μ Y D < |Y ω|} =
      1 - μ.real {ω | |Y ω| ≤ expQuantile μ Y D} := by
    have hpre : {ω | expQuantile μ Y D < |Y ω|} =
        (fun ω ↦ |Y ω|) ⁻¹' Set.Ioi (expQuantile μ Y D) := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable (aemeasurable_abs hY) measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf,
      Measure.cdf_map μ (fun ω ↦ |Y ω|) (aemeasurable_abs hY)]
    rfl
  linarith [measureReal_abs_le_expQuantile μ hY D]

/-- Upper comparison criterion from a tail exceedance bound: if `0 ≤ y` and
`μ.real {ω | y < |Y ω|} ≤ Real.exp (-D)`, then `expQuantile μ Y D ≤ y`. -/
theorem expQuantile_le_of_measureReal_abs_gt_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {D y : ℝ} (hy : 0 ≤ y) (h : μ.real {ω | y < |Y ω|} ≤ Real.exp (-D)) :
    expQuantile μ Y D ≤ y := by
  rcases le_or_gt D 0 with hD | hD
  · rwa [expQuantile_of_nonpos μ Y hD]
  · have : IsProbabilityMeasure (μ.map (fun ω ↦ |Y ω|)) := isProbabilityMeasure_map_abs μ hY
    have htail : μ.real {ω | y < |Y ω|} = 1 - μ.real {ω | |Y ω| ≤ y} := by
      have hpre : {ω | y < |Y ω|} = (fun ω ↦ |Y ω|) ⁻¹' Set.Ioi y := rfl
      rw [hpre, ← map_measureReal_apply_of_aemeasurable (aemeasurable_abs hY) measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf,
        Measure.cdf_map μ (fun ω ↦ |Y ω|) (aemeasurable_abs hY)]
      rfl
    exact (expQuantile_le_iff μ hY hD).mpr (by linarith)

/-- Strict lower comparison criterion from a ball probability bound: if
`μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D)`, then `y < expQuantile μ Y D`. -/
theorem lt_expQuantile_of_measureReal_abs_le_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {D y : ℝ} (h : μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D)) :
    y < expQuantile μ Y D := by
  have hpos : 0 < 1 - Real.exp (-D) := measureReal_nonneg.trans_lt h
  have hD : 0 < D := by
    by_contra! hle
    linarith [Real.one_le_exp (neg_nonneg.mpr hle)]
  exact (lt_expQuantile_iff μ hY hD).mpr h

/-- Non-strict lower comparison criterion from a ball probability bound: if
`μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D)`, then `y ≤ expQuantile μ Y D`. -/
theorem le_expQuantile_of_measureReal_abs_le_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {D y : ℝ} (h : μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D)) :
    y ≤ expQuantile μ Y D :=
  (lt_expQuantile_of_measureReal_abs_le_lt μ hY h).le

end Core

/-! ### Congruence, invariance, scaling, and power transformations -/

section Transformations

/-- Almost-everywhere equal random variables have identical exponential quantiles. -/
theorem expQuantile_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y Z : Ω → ℝ} (hYZ : Y =ᵐ[μ] Z) (D : ℝ) :
    expQuantile μ Y D = expQuantile μ Z D := by
  rw [expQuantile_eq_quantile_abs, expQuantile_eq_quantile_abs,
    Measure.map_congr (hYZ.mono fun ω hω ↦ congrArg abs hω)]

/-- Identically distributed random variables have identical exponential quantiles. -/
theorem expQuantile_congr_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {Y : Ω → ℝ} {Z : Ω' → ℝ} (h : IdentDistrib Y Z μ ν) (D : ℝ) :
    expQuantile μ Y D = expQuantile ν Z D := by
  have hmap : μ.map (fun ω ↦ |Y ω|) = ν.map (fun ω' ↦ |Z ω'|) :=
    (h.comp continuous_abs.measurable).map_eq
  rw [expQuantile_eq_quantile_abs, expQuantile_eq_quantile_abs, hmap]

/-- Replacing `Y` by `fun ω ↦ |Y ω|` leaves `ProbabilityTheory.expQuantile` unchanged. -/
@[simp]
theorem expQuantile_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (D : ℝ) :
    expQuantile μ (fun ω ↦ |Y ω|) D = expQuantile μ Y D := by
  simp only [expQuantile_eq_quantile_abs, abs_abs]

/-- Negating `Y` leaves `ProbabilityTheory.expQuantile` unchanged. -/
@[simp]
theorem expQuantile_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (D : ℝ) :
    expQuantile μ (fun ω ↦ -Y ω) D = expQuantile μ Y D := by
  simp only [expQuantile_eq_quantile_abs, abs_neg]

/-- For a probability measure `μ`, the exponential quantile of a constant variable `c` equals
`|c|` for `0 < D` and `0` for `D ≤ 0`. -/
@[simp]
theorem expQuantile_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c D : ℝ) :
    expQuantile μ (fun _ ↦ c) D = if 0 < D then |c| else 0 := by
  split_ifs with hD
  · refine le_antisymm ?_ ?_
    · rw [expQuantile_le_iff μ aemeasurable_const hD]
      have hset : {ω : Ω | |c| ≤ |c|} = Set.univ := by
        ext ω
        simp
      rw [hset, probReal_univ]
      linarith [Real.exp_pos (-D)]
    · by_contra! hlt
      have hbig := measureReal_abs_le_expQuantile μ (aemeasurable_const (b := c)) D
      have hset : {ω : Ω | |c| ≤ expQuantile μ (fun _ ↦ c) D} = ∅ := by
        ext ω
        simp [hlt.not_ge]
      rw [hset, measureReal_empty] at hbig
      exact (one_sub_exp_neg_pos hD).not_ge hbig
  · exact expQuantile_of_nonpos μ _ (not_lt.mp hD)

/-- The exponential quantile of the zero function vanishes at every level `D : ℝ`. -/
@[simp]
theorem expQuantile_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : ℝ) :
    expQuantile μ (0 : Ω → ℝ) D = 0 := by
  change expQuantile μ (fun _ ↦ (0 : ℝ)) D = 0
  rw [expQuantile_const, abs_zero, ite_self]

/-- Positive-homogeneous absolute scaling of `ProbabilityTheory.expQuantile`:
`expQuantile μ (fun ω ↦ c * Y ω) D = |c| * expQuantile μ Y D`. -/
theorem expQuantile_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) (c D : ℝ) :
    expQuantile μ (fun ω ↦ c * Y ω) D = |c| * expQuantile μ Y D := by
  rcases le_or_gt D 0 with hD | hD
  · rw [expQuantile_of_nonpos μ _ hD, expQuantile_of_nonpos μ _ hD, mul_zero]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_mul, abs_zero]
      exact expQuantile_zero μ D
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      have hY' : AEMeasurable (fun ω ↦ c * Y ω) μ := hY.const_mul c
      have hiff : ∀ y : ℝ,
          expQuantile μ (fun ω ↦ c * Y ω) D ≤ y ↔ |c| * expQuantile μ Y D ≤ y := fun y ↦ by
        rw [expQuantile_le_iff μ hY' hD, ← le_div_iff₀' hcpos, expQuantile_le_iff μ hY hD]
        have hset : {ω | |c * Y ω| ≤ y} = {ω | |Y ω| ≤ y / |c|} := by
          ext ω
          simp only [Set.mem_ofPred_eq, abs_mul, le_div_iff₀' hcpos]
        rw [hset]
      exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Natural-power equivariance of `ProbabilityTheory.expQuantile` for `1 ≤ r`:
`expQuantile μ (fun ω ↦ Y ω ^ r) D = (expQuantile μ Y D) ^ r`. -/
theorem expQuantile_pow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {r : ℕ} (hr : 1 ≤ r) (D : ℝ) :
    expQuantile μ (fun ω ↦ Y ω ^ r) D = (expQuantile μ Y D) ^ r := by
  have hr0 : r ≠ 0 := by omega
  rcases le_or_gt D 0 with hD | hD
  · rw [expQuantile_of_nonpos μ _ hD, expQuantile_of_nonpos μ _ hD, zero_pow hr0]
  · have hq0 : 0 ≤ expQuantile μ Y D := expQuantile_nonneg μ hY D
    have hY' : AEMeasurable (fun ω ↦ Y ω ^ r) μ := hY.pow_const r
    have hqp0 : 0 ≤ expQuantile μ (fun ω ↦ Y ω ^ r) D := expQuantile_nonneg μ hY' D
    refine le_antisymm ?_ ?_
    · rw [expQuantile_le_iff μ hY' hD]
      have hset : {ω | |Y ω ^ r| ≤ (expQuantile μ Y D) ^ r} =
          {ω | |Y ω| ≤ expQuantile μ Y D} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_pow]
        exact pow_le_pow_iff_left₀ (abs_nonneg _) hq0 hr0
      rw [hset]
      exact measureReal_abs_le_expQuantile μ hY D
    · by_contra! hlt
      set q' := expQuantile μ (fun ω ↦ Y ω ^ r) D
      set y := q' ^ ((r : ℝ)⁻¹)
      have hy0 : 0 ≤ y := Real.rpow_nonneg hqp0 _
      have hyr : y ^ r = q' := by
        dsimp [y]
        exact Real.rpow_inv_natCast_pow hqp0 hr0
      have hy_lt : y < expQuantile μ Y D := by
        by_contra! hge
        have hpow : (expQuantile μ Y D) ^ r ≤ q' := by
          rw [← hyr]
          exact pow_le_pow_left₀ hq0 hge r
        exact hlt.not_ge hpow
      have hsmall : μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D) :=
        (lt_expQuantile_iff μ hY hD).mp hy_lt
      have hset : {ω | |Y ω ^ r| ≤ q'} = {ω | |Y ω| ≤ y} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_pow, ← hyr]
        exact pow_le_pow_iff_left₀ (abs_nonneg _) hy0 hr0
      have hbig : 1 - Real.exp (-D) ≤ μ.real {ω | |Y ω ^ r| ≤ q'} :=
        measureReal_abs_le_expQuantile μ hY' D
      rw [hset] at hbig
      exact hsmall.not_ge hbig

/-- Real-power equivariance of `ProbabilityTheory.expQuantile` applied to `|Y|` for `0 < r`:
`expQuantile μ (fun ω ↦ |Y ω| ^ r) D = (expQuantile μ Y D) ^ r`. -/
theorem expQuantile_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {r : ℝ} (hr : 0 < r) (D : ℝ) :
    expQuantile μ (fun ω ↦ |Y ω| ^ r) D = (expQuantile μ Y D) ^ r := by
  rcases le_or_gt D 0 with hD | hD
  · rw [expQuantile_of_nonpos μ _ hD, expQuantile_of_nonpos μ _ hD, Real.zero_rpow hr.ne']
  · have hq0 : 0 ≤ expQuantile μ Y D := expQuantile_nonneg μ hY D
    have hY' : AEMeasurable (fun ω ↦ |Y ω| ^ r) μ := (aemeasurable_abs hY).pow_const r
    have hqp0 : 0 ≤ expQuantile μ (fun ω ↦ |Y ω| ^ r) D := expQuantile_nonneg μ hY' D
    refine le_antisymm ?_ ?_
    · rw [expQuantile_le_iff μ hY' hD]
      have hset : {ω | |(|Y ω| ^ r)| ≤ (expQuantile μ Y D) ^ r} =
          {ω | |Y ω| ≤ expQuantile μ Y D} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow_iff (abs_nonneg _) hq0 hr
      rw [hset]
      exact measureReal_abs_le_expQuantile μ hY D
    · by_contra! hlt
      set q' := expQuantile μ (fun ω ↦ |Y ω| ^ r) D
      set y := q' ^ r⁻¹
      have hy0 : 0 ≤ y := Real.rpow_nonneg hqp0 _
      have hyr : y ^ r = q' := Real.rpow_inv_rpow hqp0 hr.ne'
      have hy_lt : y < expQuantile μ Y D := by
        by_contra! hge
        have hpow : (expQuantile μ Y D) ^ r ≤ q' := by
          rw [← hyr]
          exact Real.rpow_le_rpow hq0 hge hr.le
        exact hlt.not_ge hpow
      have hsmall : μ.real {ω | |Y ω| ≤ y} < 1 - Real.exp (-D) :=
        (lt_expQuantile_iff μ hY hD).mp hy_lt
      have hset : {ω | |(|Y ω| ^ r)| ≤ q'} = {ω | |Y ω| ≤ y} := by
        ext ω
        simp only [Set.mem_ofPred_eq, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← hyr]
        exact Real.rpow_le_rpow_iff (abs_nonneg _) hy0 hr
      have hbig : 1 - Real.exp (-D) ≤ μ.real {ω | |(|Y ω| ^ r)| ≤ q'} :=
        measureReal_abs_le_expQuantile μ hY' D
      rw [hset] at hbig
      exact hsmall.not_ge hbig

/-- Real-power equivariance of `ProbabilityTheory.expQuantile` for a.e. nonnegative `Y` and
`0 < r`: `expQuantile μ (fun ω ↦ Y ω ^ r) D = (expQuantile μ Y D) ^ r`. -/
theorem expQuantile_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hY_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Y ω) {r : ℝ} (hr : 0 < r) (D : ℝ) :
    expQuantile μ (fun ω ↦ Y ω ^ r) D = (expQuantile μ Y D) ^ r := by
  have hae : (fun ω ↦ Y ω ^ r) =ᵐ[μ] fun ω ↦ |Y ω| ^ r := by
    filter_upwards [hY_nonneg] with ω hω
    rw [abs_of_nonneg hω]
  rw [expQuantile_congr_ae μ hae D, expQuantile_abs_rpow μ hY hr D]

/-- Almost-everywhere domination `|Y| ≤ |Z|` implies `expQuantile μ Y D ≤ expQuantile μ Z D`. -/
theorem expQuantile_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y Z : Ω → ℝ}
    (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) (hYZ : ∀ᵐ ω ∂μ, |Y ω| ≤ |Z ω|) (D : ℝ) :
    expQuantile μ Y D ≤ expQuantile μ Z D := by
  rcases le_or_gt D 0 with hD | hD
  · rw [expQuantile_of_nonpos μ Y hD, expQuantile_of_nonpos μ Z hD]
  · rw [expQuantile_le_iff μ hY hD]
    refine (measureReal_abs_le_expQuantile μ hZ D).trans ?_
    have hsub : μ {ω | |Z ω| ≤ expQuantile μ Z D} ≤ μ {ω | |Y ω| ≤ expQuantile μ Z D} := by
      refine measure_mono_ae ?_
      filter_upwards [hYZ] with ω hω hz
      exact hω.trans hz
    exact ENNReal.toReal_mono (measure_ne_top μ _) hsub

end Transformations

/-! ### Exponential-measure pushforward and integral bridges -/

section IntegralBridge

/-- The unit-rate exponential distribution `expMeasure 1` equals the measure on `ℝ` with density
`ENNReal.ofReal (Real.exp (-t))` with respect to `volume.restrict (Set.Ioi 0)`. -/
theorem expMeasure_one_eq_withDensity_Ioi :
    expMeasure 1 =
      (volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-t))) := by
  ext s hs
  rw [withDensity_apply _ hs]
  have hdef : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [hdef, withDensity_apply _ hs]
  have hset : s = (s ∩ Set.Iio 0) ∪ (s ∩ Set.Ici 0) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici]
    exact ⟨fun ht ↦ (lt_or_ge t 0).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ ⟨ht, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (s ∩ Set.Iio 0) (s ∩ Set.Ici 0) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ (h1.2.trans_le h2.2).ne rfl
  have hleft : ∫⁻ a in s ∩ Set.Iio 0, exponentialPDF 1 a ∂volume = 0 := by
    rw [setLIntegral_congr_fun (hs.inter measurableSet_Iio)
      fun t ht ↦ exponentialPDF_of_neg ht.2, lintegral_zero]
  have hae : (s ∩ Set.Ici 0 : Set ℝ) =ᵐ[volume] s ∩ Set.Ioi 0 := by
    have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [h0] with t ht
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ lt_of_le_of_ne h ht.symm, le_of_lt⟩
  conv_lhs =>
    rw [hset, lintegral_union (hs.inter measurableSet_Ici) hdisj, hleft, zero_add,
      Measure.restrict_congr_set hae]
  rw [Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht ↦ ?_
  simp [exponentialPDF_of_nonneg ht.2.le]

/-- The change of variables `t ↦ 1 - Real.exp (-t)` pushes `expMeasure 1` forward to Lebesgue
measure restricted to `(0, 1)`. -/
theorem measurePreserving_one_sub_exp_neg :
    MeasurePreserving (fun t : ℝ ↦ 1 - Real.exp (-t))
      (expMeasure 1) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hm : Measurable (fun t : ℝ ↦ 1 - Real.exp (-t)) := by fun_prop
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure ((expMeasure 1).map (fun t ↦ 1 - Real.exp (-t))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨hm, Measure.ext_of_Iic _ _ fun x ↦ ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hx1 : 0 < 1 - x := by linarith
    have hpre : (fun t : ℝ ↦ 1 - Real.exp (-t)) ⁻¹' Set.Iic x =
        Set.Iic (-Real.log (1 - x)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [sub_le_comm, ← Real.log_le_iff_le_exp hx1, le_neg]
    have hlog : -Real.log (1 - x) < 0 := by
      linarith [Real.log_pos (by linarith : 1 < 1 - x)]
    have hnull : (expMeasure 1) (Set.Iic (-Real.log (1 - x))) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_right hlog.not_ge, ENNReal.ofReal_zero]
    have hinter : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      rintro ⟨htx, ht0, _⟩
      linarith
    rw [hpre, hnull, hinter, measure_empty]
  · rcases lt_or_ge x 1 with hx1 | hx1
    · have h1x : 0 < 1 - x := sub_pos.mpr hx1
      have hpre : (fun t : ℝ ↦ 1 - Real.exp (-t)) ⁻¹' Set.Iic x =
          Set.Iic (-Real.log (1 - x)) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic]
        rw [sub_le_comm, ← Real.log_le_iff_le_exp h1x, le_neg]
      have hlog : 0 ≤ -Real.log (1 - x) := by
        have : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith)
        linarith
      have hmass : (expMeasure 1) (Set.Iic (-Real.log (1 - x))) = ENNReal.ofReal x := by
        rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, ite_eq_left hlog, one_mul, neg_neg,
          Real.exp_log h1x, sub_sub_cancel]
      have hinter : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 x := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨htx, ht0, _⟩ ↦ ⟨ht0, htx⟩, fun ⟨ht0, htx⟩ ↦ ⟨htx, ht0, htx.trans_lt hx1⟩⟩
      rw [hpre, hmass, hinter, Real.volume_Ioc, sub_zero]
    · have hpre : (fun t : ℝ ↦ 1 - Real.exp (-t)) ⁻¹' Set.Iic x = Set.univ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        linarith [Real.exp_pos (-t)]
      have hinter : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, and_iff_right_iff_imp]
        intro ht
        exact ht.2.le.trans hx1
      rw [hpre, measure_univ, hinter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Pushing forward the unit exponential law `expMeasure 1` along `expQuantile μ Y` yields
the law of `|Y|` under `μ`. -/
theorem measurePreserving_expQuantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    MeasurePreserving (expQuantile μ Y) (expMeasure 1) (μ.map (fun ω ↦ |Y ω|)) := by
  have : IsProbabilityMeasure (μ.map (fun ω ↦ |Y ω|)) := isProbabilityMeasure_map_abs μ hY
  have hcomp : expQuantile μ Y =
      (μ.map (fun ω ↦ |Y ω|)).quantile ∘ (fun t : ℝ ↦ 1 - Real.exp (-t)) := by
    ext t
    exact expQuantile_eq_quantile_abs μ Y t
  rw [hcomp]
  exact (Measure.measurePreserving_quantile _).comp measurePreserving_one_sub_exp_neg

/-- Measure-preserving transport of the `exp (-t)`-weighted measure on `(0, ∞)` to the law of
`|Y|` along `expQuantile μ Y`. -/
theorem measurePreserving_expQuantile_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    MeasurePreserving (expQuantile μ Y)
      ((volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-t))))
      (μ.map (fun ω ↦ |Y ω|)) := by
  rw [← expMeasure_one_eq_withDensity_Ioi]
  exact measurePreserving_expQuantile μ hY

/-- Integrability of `expQuantile μ Y` under `expMeasure 1` is equivalent to integrability of
`Y` under `μ`. -/
theorem integrable_expQuantile_expMeasure_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    Integrable (expQuantile μ Y) (expMeasure 1) ↔ Integrable Y μ := by
  have h1 : Integrable (expQuantile μ Y) (expMeasure 1) ↔
      Integrable (id : ℝ → ℝ) (μ.map (fun ω ↦ |Y ω|)) :=
    (measurePreserving_expQuantile μ hY).integrable_comp aestronglyMeasurable_id
  have h2 : Integrable (id : ℝ → ℝ) (μ.map (fun ω ↦ |Y ω|)) ↔
      Integrable (fun ω ↦ |Y ω|) μ :=
    integrable_map_measure aestronglyMeasurable_id (aemeasurable_abs hY)
  have h3 : Integrable (fun ω ↦ |Y ω|) μ ↔ Integrable Y μ := by
    simpa only [Real.norm_eq_abs] using integrable_norm_iff hY.aestronglyMeasurable
  exact h1.trans (h2.trans h3)

/-- Integrability of `t ↦ Real.exp (-t) * expQuantile μ Y t` on `(0, ∞)` is equivalent to
integrability of `Y` under `μ`. -/
theorem integrableOn_exp_neg_mul_expQuantile_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    IntegrableOn (fun t ↦ Real.exp (-t) * expQuantile μ Y t) (Set.Ioi 0) ↔ Integrable Y μ := by
  rw [← integrable_expQuantile_expMeasure_iff μ hY, expMeasure_one_eq_withDensity_Ioi,
    IntegrableOn]
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  have hlt : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ENNReal.ofReal (Real.exp (-t)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hm hlt]
  refine integrable_congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

/-- Exponential-quantile expectation identity:
`∫ t, expQuantile μ Y t ∂(expMeasure 1) = ∫ ω, |Y ω| ∂μ`. -/
theorem integral_expQuantile_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫ t, expQuantile μ Y t ∂(expMeasure 1) = ∫ ω, |Y ω| ∂μ := by
  have hmap : (expMeasure 1).map (expQuantile μ Y) = μ.map (fun ω ↦ |Y ω|) :=
    (measurePreserving_expQuantile μ hY).map_eq
  calc
    ∫ t, expQuantile μ Y t ∂(expMeasure 1)
        = ∫ x, (x : ℝ) ∂((expMeasure 1).map (expQuantile μ Y)) :=
          (integral_map (measurable_expQuantile μ Y).aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, (x : ℝ) ∂(μ.map (fun ω ↦ |Y ω|)) := by rw [hmap]
    _ = ∫ ω, |Y ω| ∂μ :=
          integral_map (aemeasurable_abs hY) aestronglyMeasurable_id

/-- Exponential-weight change-of-variables formula on `(0, ∞)`:
`∫ t in Set.Ioi 0, Real.exp (-t) * expQuantile μ Y t = ∫ ω, |Y ω| ∂μ`. -/
theorem setIntegral_exp_neg_mul_expQuantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫ t in Set.Ioi 0, Real.exp (-t) * expQuantile μ Y t = ∫ ω, |Y ω| ∂μ := by
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  have hlt : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ENNReal.ofReal (Real.exp (-t)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  calc
    ∫ t in Set.Ioi 0, Real.exp (-t) * expQuantile μ Y t
        = ∫ t in Set.Ioi 0, (ENNReal.ofReal (Real.exp (-t))).toReal • expQuantile μ Y t := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    _ = ∫ t, expQuantile μ Y t ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun t ↦ ENNReal.ofReal (Real.exp (-t)))) :=
          (integral_withDensity_eq_integral_toReal_smul hm hlt _).symm
    _ = ∫ t, expQuantile μ Y t ∂(expMeasure 1) := by
          rw [← expMeasure_one_eq_withDensity_Ioi]
    _ = ∫ ω, |Y ω| ∂μ := integral_expQuantile_expMeasure μ hY

/-- General pushforward expectation identity along `expQuantile μ Y` under `expMeasure 1`. -/
theorem integral_comp_expQuantile_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {f : ℝ → E} (hf : AEStronglyMeasurable f (μ.map (fun ω ↦ |Y ω|))) :
    ∫ t, f (expQuantile μ Y t) ∂(expMeasure 1) = ∫ ω, f |Y ω| ∂μ := by
  have hmp := measurePreserving_expQuantile μ hY
  have h1 : ∫ t, f (expQuantile μ Y t) ∂(expMeasure 1) =
      ∫ x, f x ∂(μ.map (fun ω ↦ |Y ω|)) := by
    rw [← hmp.map_eq]
    rw [integral_map (measurable_expQuantile μ Y).aemeasurable (hmp.map_eq ▸ hf)]
  exact h1.trans (integral_map (aemeasurable_abs hY) hf)

/-- General exponential-weight change-of-variables formula on `(0, ∞)` for a vector-valued
observable `f : ℝ → E`:
`∫ t in Set.Ioi 0, Real.exp (-t) • f (expQuantile μ Y t) = ∫ ω, f |Y ω| ∂μ`. -/
theorem setIntegral_exp_neg_smul_expQuantile {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {f : ℝ → E} (hf : AEStronglyMeasurable f (μ.map (fun ω ↦ |Y ω|))) :
    ∫ t in Set.Ioi 0, Real.exp (-t) • f (expQuantile μ Y t) = ∫ ω, f |Y ω| ∂μ := by
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  have hlt : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ENNReal.ofReal (Real.exp (-t)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  calc
    ∫ t in Set.Ioi 0, Real.exp (-t) • f (expQuantile μ Y t)
        = ∫ t in Set.Ioi 0, (ENNReal.ofReal (Real.exp (-t))).toReal • f (expQuantile μ Y t) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    _ = ∫ t, f (expQuantile μ Y t) ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun t ↦ ENNReal.ofReal (Real.exp (-t)))) :=
          (integral_withDensity_eq_integral_toReal_smul hm hlt _).symm
    _ = ∫ t, f (expQuantile μ Y t) ∂(expMeasure 1) := by
          rw [← expMeasure_one_eq_withDensity_Ioi]
    _ = ∫ ω, f |Y ω| ∂μ := integral_comp_expQuantile_expMeasure μ hY hf

/-- Uniform-level quantile integral for `|Y|` over `(0, 1)`:
`∫ u in Set.Ioo 0 1, (μ.map (fun ω ↦ |Y ω|)).quantile u = ∫ ω, |Y ω| ∂μ`. -/
theorem setIntegral_quantile_abs_eq_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (μ.map (fun ω ↦ |Y ω|)).quantile u = ∫ ω, |Y ω| ∂μ := by
  have : IsProbabilityMeasure (μ.map (fun ω ↦ |Y ω|)) := isProbabilityMeasure_map_abs μ hY
  rw [Measure.setIntegral_quantile_eq_integral]
  exact integral_map (aemeasurable_abs hY) aestronglyMeasurable_id

/-- Nonnegative Lebesgue-integral form of the exponential-weight identity, valid unconditionally
even when `Y` is not Bochner integrable:
`∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t) * expQuantile μ Y t) =
  ∫⁻ ω, ENNReal.ofReal |Y ω| ∂μ`. -/
theorem lintegral_exp_neg_mul_expQuantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t) * expQuantile μ Y t) =
      ∫⁻ ω, ENNReal.ofReal |Y ω| ∂μ := by
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  have hq : Measurable (fun t ↦ ENNReal.ofReal (expQuantile μ Y t)) :=
    (measurable_expQuantile μ Y).ennreal_ofReal
  have hofReal : Measurable ENNReal.ofReal := by fun_prop
  have heq : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t) * expQuantile μ Y t) =
      ∫⁻ t in Set.Ioi 0,
        ((fun t ↦ ENNReal.ofReal (Real.exp (-t))) *
          fun t ↦ ENNReal.ofReal (expQuantile μ Y t)) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact ENNReal.ofReal_mul (Real.exp_pos _).le
  rw [heq, ← lintegral_withDensity_eq_lintegral_mul _ hm hq, ← expMeasure_one_eq_withDensity_Ioi,
    ← lintegral_map hofReal (measurable_expQuantile μ Y),
    (measurePreserving_expQuantile μ hY).map_eq,
    lintegral_map' hofReal.aemeasurable (aemeasurable_abs hY)]

end IntegralBridge

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness: for the Rademacher law, `expQuantile rademacherMeasure id D = 1` for every
`0 < D`. -/
@[simp]
theorem expQuantile_id_rademacherMeasure {D : ℝ} (hD : 0 < D) :
    expQuantile TauCeti.Probability.rademacherMeasure id D = 1 := by
  have hae : (fun x : ℝ ↦ |id x|) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp
  rw [← expQuantile_abs, expQuantile_congr_ae _ hae D, expQuantile_const,
    ite_eq_left_iff.mpr (fun h ↦ absurd hD h), abs_one]

/-- Calibration witness: for the rate-`r` exponential distribution (`0 < r`),
`expQuantile (expMeasure r) id D = D / r` for every `0 ≤ D`. -/
theorem expQuantile_id_expMeasure {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    expQuantile (expMeasure r) id D = D / r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rcases hD.eq_or_lt with rfl | hDpos
  · simp
  · have hpos : 0 < D / r := div_pos hDpos hr
    have hneg : (expMeasure r) (Set.Iio 0) = 0 := by
      have hdef : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
      rw [hdef, withDensity_apply _ measurableSet_Iio,
        setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ exponentialPDF_of_neg hx,
        lintegral_zero]
    have hball (y : ℝ) (hy : 0 ≤ y) :
        (expMeasure r).real {x : ℝ | |id x| ≤ y} = 1 - Real.exp (-(r * y)) := by
      have hm_le : (expMeasure r) {x : ℝ | |id x| ≤ y} ≤ (expMeasure r) (Set.Iic y) :=
        measure_mono fun x hx ↦ (le_abs_self x).trans hx
      have hm_ge : (expMeasure r) (Set.Iic y) ≤ (expMeasure r) {x : ℝ | |id x| ≤ y} := by
        have hsub : Set.Iic y ⊆ Set.Iio 0 ∪ {x : ℝ | |id x| ≤ y} := fun x hx ↦ by
          rcases lt_or_ge x 0 with hx0 | hx0
          · exact Or.inl hx0
          · exact Or.inr (by simpa [abs_of_nonneg hx0] using hx)
        calc
          (expMeasure r) (Set.Iic y) ≤ (expMeasure r) (Set.Iio 0 ∪ {x : ℝ | |id x| ≤ y}) :=
            measure_mono hsub
          _ ≤ (expMeasure r) (Set.Iio 0) + (expMeasure r) {x : ℝ | |id x| ≤ y} :=
            measure_union_le _ _
          _ = (expMeasure r) {x : ℝ | |id x| ≤ y} := by rw [hneg, zero_add]
      have heq : (expMeasure r) {x : ℝ | |id x| ≤ y} = (expMeasure r) (Set.Iic y) :=
        le_antisymm hm_le hm_ge
      rw [Measure.real_def, heq, ← Measure.real_def, ← cdf_eq_real,
        cdf_expMeasure_eq hr, ite_eq_left hy]
    refine le_antisymm ?_ ?_
    · rw [expQuantile_le_iff (expMeasure r) aemeasurable_id hDpos, hball (D / r) hpos.le,
        mul_div_cancel₀ _ hr.ne']
    · have hq0 : 0 ≤ expQuantile (expMeasure r) id D :=
        expQuantile_nonneg (expMeasure r) aemeasurable_id D
      have hbig := measureReal_abs_le_expQuantile (expMeasure r) aemeasurable_id D
      rw [hball _ hq0] at hbig
      have hexp : Real.exp (-(r * expQuantile (expMeasure r) id D)) ≤ Real.exp (-D) := by
        linarith
      rw [Real.exp_le_exp, neg_le_neg_iff] at hexp
      exact (div_le_iff₀' hr).mpr hexp

/-- Unit-rate calibration witness: `expQuantile (expMeasure 1) id D = D` for every `0 ≤ D`. -/
theorem expQuantile_id_expMeasure_one {D : ℝ} (hD : 0 ≤ D) :
    expQuantile (expMeasure 1) id D = D := by
  simpa only [div_one] using expQuantile_id_expMeasure one_pos hD

/-- Strict-jump witness: there exists a probability measure on `ℝ` (namely the symmetric two-level
atomic law on `{±1, ±2}` with equal mass `1/4` at each atom) whose exponential quantile strictly
increases from `D₁ = 1 / 2` to `D₂ = 2`. -/
theorem exists_strict_mono_expQuantile :
    ∃ (μ : Measure ℝ) (D₁ D₂ : ℝ),
      IsProbabilityMeasure μ ∧ 0 < D₁ ∧ D₁ < D₂ ∧
        expQuantile μ id D₁ < expQuantile μ id D₂ := by
  let w : ℝ≥0 := 1 / 4
  let μ : Measure ℝ :=
    w • Measure.dirac (-2) + w • Measure.dirac (-1) + w • Measure.dirac 1 + w • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ]
    have hw : (w : ℝ≥0∞) = 4⁻¹ := by simp [w]
    rw [ENNReal.smul_def, smul_eq_mul, mul_one, hw]
    calc
      (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4⁻¹ * 4 := by ring
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hreal (y : ℝ) : μ.real {x : ℝ | |id x| ≤ y} =
      if y < 1 then 0 else if y < 2 then 1 / 2 else 1 := by
    simp only [id_eq]
    let s : Set ℝ := {x : ℝ | |x| ≤ y}
    change μ.real s = if y < 1 then 0 else if y < 2 then 1 / 2 else 1
    have hs : MeasurableSet s := measurableSet_le continuous_abs.measurable measurable_const
    have hdirac (a : ℝ) : (Measure.dirac a).real s = if |a| ≤ y then 1 else 0 := by
      rw [Measure.real_def, Measure.dirac_apply' _ hs]
      by_cases hy : |a| ≤ y <;> simp [s, hy]
    have hadd (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
        (ν₁ + ν₂).real s = ν₁.real s + ν₂.real s := by
      simp only [Measure.real_def, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.toReal_add (measure_ne_top ν₁ s) (measure_ne_top ν₂ s)
    have hsmul (a : ℝ) :
        (w • Measure.dirac a).real s = (w : ℝ) * (Measure.dirac a).real s := by
      simp only [Measure.real_def, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hsum : μ.real s =
        (w : ℝ) * (Measure.dirac (-2 : ℝ)).real s +
        (w : ℝ) * (Measure.dirac (-1 : ℝ)).real s +
        (w : ℝ) * (Measure.dirac (1 : ℝ)).real s +
        (w : ℝ) * (Measure.dirac (2 : ℝ)).real s := by
      dsimp only [μ]
      rw [hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul]
    rw [hsum, hdirac (-2), hdirac (-1), hdirac 1, hdirac 2]
    norm_num only
    by_cases hy1 : y < 1
    · have h1' : ¬ (1 : ℝ) ≤ y := not_le.mpr hy1
      have h2' : ¬ (2 : ℝ) ≤ y := by linarith
      simp [hy1, h1', h2']
    · have h1' : (1 : ℝ) ≤ y := le_of_not_gt hy1
      by_cases hy2 : y < 2
      · have h2' : ¬ (2 : ℝ) ≤ y := not_le.mpr hy2
        simp only [hy1, ↓reduceIte, hy2, h1', h2']
        norm_num [w]
      · have h2' : (2 : ℝ) ≤ y := le_of_not_gt hy2
        simp only [hy1, ↓reduceIte, hy2, h1', h2']
        norm_num [w]
  have hq1 : expQuantile μ id (1 / 2) ≤ 1 := by
    rw [expQuantile_le_iff μ aemeasurable_id (by norm_num), hreal 1]
    have hexp : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    norm_num
    linarith
  have hq2 : 1 < expQuantile μ id 2 := by
    rw [lt_expQuantile_iff μ aemeasurable_id (by norm_num), hreal 1]
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp_neg : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg]
      have : (Real.exp 2)⁻¹ < (3 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp2
      linarith
    norm_num
    linarith
  exact ⟨μ, 1 / 2, 2, hprob, by norm_num, by norm_num, hq1.trans_lt hq2⟩

end Witnesses

end ProbabilityTheory
