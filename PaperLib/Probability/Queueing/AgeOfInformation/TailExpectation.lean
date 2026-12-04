module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.HasLaw

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional Tail Expectations and Mean Residual Life

This module defines the conditional tail expectation $\mathbb{E}[X \mid X > s]$ and the mean
residual life $\mathbb{E}[X - s \mid X > s]$ of a real-valued random variable `X` with respect to
a measure `μ`, establishes their general measure-theoretic properties, and evaluates both
quantities in closed form for exponential and uniform laws.

## Main definitions

* `PaperLib.ProbabilityTheory.condTailExpectation`: conditional expectation
  `∫ ω, X ω ∂(μ[|X ⁻¹' Set.Ioi s])`.
* `PaperLib.ProbabilityTheory.condTailExcess`: conditional excess expectation
  `condTailExpectation μ X s - s`.

## Main results

* `PaperLib.ProbabilityTheory.condTailExpectation_def`,
  `PaperLib.ProbabilityTheory.condTailExcess_def`: definitional unfolding lemmas.
* `PaperLib.ProbabilityTheory.condTailExpectation_eq_setIntegral_div`,
  `PaperLib.ProbabilityTheory.condTailExcess_eq_integral_sub`: set-integral and excess-integral
  formulas.
* `PaperLib.ProbabilityTheory.condTailExpectation_const`,
  `PaperLib.ProbabilityTheory.condTailExpectation_nonneg_of_ae_nonneg`,
  `PaperLib.ProbabilityTheory.le_condTailExpectation_of_pos`,
  `PaperLib.ProbabilityTheory.condTailExcess_nonneg_of_pos`,
  `PaperLib.ProbabilityTheory.condTailExpectation_le_of_ae_le`,
  `PaperLib.ProbabilityTheory.condTailExpectation_mono`: basic bounds, nonnegativity, and threshold
  monotonicity.
* `PaperLib.ProbabilityTheory.HasLaw.condTailExpectation_eq`: distributional invariance under
  `HasLaw`.
* `PaperLib.ProbabilityTheory.measureReal_Ioi_pos_of_hasLaw_expMeasure`,
  `PaperLib.ProbabilityTheory.condTailExpectation_of_hasLaw_expMeasure`,
  `PaperLib.ProbabilityTheory.condTailExcess_of_hasLaw_expMeasure`: closed-form exponential
  memoryless tail expectation `s + r⁻¹` and constant conditional excess `r⁻¹`.
* `PaperLib.ProbabilityTheory.measureReal_Ioi_pos_of_hasLaw_uniformMeasure`,
  `PaperLib.ProbabilityTheory.condTailExpectation_of_hasLaw_uniformMeasure`,
  `PaperLib.ProbabilityTheory.condTailExcess_of_hasLaw_uniformMeasure`: closed-form uniform tail
  expectation `(s + b) / 2` and linear conditional excess `(b - s) / 2`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
* S. I. Resnick, *Extreme Values, Regular Variation and Point Processes*, Springer, 1987.
  DOI: `10.1007/978-0-387-75953-1`.
* R. D. Yates, Y. Sun, D. R. Brown, S. K. Kaul, E. Modiano, and S. Ulukus,
  *Age of Information: An Introduction and Survey*,
  IEEE J. Sel. Areas Commun., 2021. DOI: `10.1109/jsac.2021.3065072`.
* M. Costa, M. Codreanu, and A. Ephremides,
  *On the Age of Information in Status Update Systems With Packet Management*,
  IEEE Trans. Inf. Theory, 2016. DOI: `10.1109/tit.2016.2533395`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-- The conditional tail expectation $\mathbb{E}[X \mid X > s]$ of a real-valued function `X`
with respect to a measure `μ` above threshold `s`, defined as the Bochner integral of `X` against
the conditional measure `μ[|X ⁻¹' Set.Ioi s]`. -/
@[expose] noncomputable def condTailExpectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, X ω ∂(μ[|X ⁻¹' Set.Ioi s])

/-- The conditional tail excess $\mathbb{E}[X - s \mid X > s]$ of a real-valued function `X` with
respect to a measure `μ` at threshold `s`, defined as `condTailExpectation μ X s - s`. -/
@[expose] noncomputable def condTailExcess {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : ℝ :=
  condTailExpectation μ X s - s

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.condTailExpectation`. -/
theorem condTailExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) :
    condTailExpectation μ X s = ∫ ω, X ω ∂(μ[|X ⁻¹' Set.Ioi s]) :=
  rfl

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.condTailExcess`. -/
theorem condTailExcess_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) :
    condTailExcess μ X s = condTailExpectation μ X s - s :=
  rfl

private lemma measure_ne_zero_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Set Ω} (hpos : 0 < μ.real A) : μ A ≠ 0 := by
  intro h0
  simp [measureReal_def, h0] at hpos

private lemma integrable_cond_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Integrable X μ) {A : Set Ω}
    (hpos : 0 < μ.real A) : Integrable X (μ[|A]) := by
  rw [_root_.ProbabilityTheory.cond]
  exact hX.restrict.smul_measure (ENNReal.inv_ne_top.mpr (measure_ne_zero_of_measureReal_pos hpos))

/-- Expresses the conditional tail expectation of `X` above `s` under a measure `μ` as the
reciprocal tail mass `(μ.real (X ⁻¹' Set.Ioi s))⁻¹` times the set integral over
`X ⁻¹' Set.Ioi s`. -/
theorem condTailExpectation_eq_setIntegral_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) :
    condTailExpectation μ X s =
      (μ.real (X ⁻¹' Set.Ioi s))⁻¹ * ∫ ω in X ⁻¹' Set.Ioi s, X ω ∂μ := by
  rw [condTailExpectation_def, _root_.ProbabilityTheory.cond, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def]

/-- Expresses the conditional tail excess of an integrable random variable `X` above `s` as the
conditional expectation `∫ ω, (X ω - s) ∂(μ[|X ⁻¹' Set.Ioi s])` whenever the tail event
`X ⁻¹' Set.Ioi s` has positive probability. -/
theorem condTailExcess_eq_integral_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {s : ℝ} (hpos : 0 < μ.real (X ⁻¹' Set.Ioi s)) :
    condTailExcess μ X s = ∫ ω, (X ω - s) ∂(μ[|X ⁻¹' Set.Ioi s]) := by
  have hprob : IsProbabilityMeasure (μ[|X ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hpos)
  have hX_cond : Integrable X (μ[|X ⁻¹' Set.Ioi s]) :=
    integrable_cond_of_measureReal_pos hX hpos
  rw [condTailExcess_def, condTailExpectation_def,
    integral_sub hX_cond (integrable_const s)]
  simp

/-- The conditional tail expectation of a constant function `c` above `s` equals `c` whenever the
event `{ω : Ω | s < c}` has positive measure. -/
theorem condTailExpectation_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (c s : ℝ) (hpos : 0 < μ.real {_ω : Ω | s < c}) :
    condTailExpectation μ (fun _ ↦ c) s = c := by
  have hne : μ ((fun _ : Ω ↦ c) ⁻¹' Set.Ioi s) ≠ 0 :=
    measure_ne_zero_of_measureReal_pos hpos
  have hprob : IsProbabilityMeasure (μ[|(fun _ : Ω ↦ c) ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure hne
  rw [condTailExpectation_def]
  simp

/-- The conditional tail expectation of an almost everywhere nonnegative function is nonnegative. -/
theorem condTailExpectation_nonneg_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : 0 ≤ᵐ[μ] X) (s : ℝ) :
    0 ≤ condTailExpectation μ X s := by
  rw [condTailExpectation_def]
  exact integral_nonneg_of_ae (hX.filter_mono cond_absolutelyContinuous.ae_le)

/-- The conditional tail expectation of an integrable random variable `X` above `s` is at least
`s` whenever the tail event `X ⁻¹' Set.Ioi s` has positive probability. -/
theorem le_condTailExpectation_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {s : ℝ} (hpos : 0 < μ.real (X ⁻¹' Set.Ioi s)) :
    s ≤ condTailExpectation μ X s := by
  have hprob : IsProbabilityMeasure (μ[|X ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hpos)
  have hX_cond : Integrable X (μ[|X ⁻¹' Set.Ioi s]) :=
    integrable_cond_of_measureReal_pos hX hpos
  have hnull : NullMeasurableSet (X ⁻¹' Set.Ioi s) μ :=
    hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hae : ∀ᵐ ω ∂(μ[|X ⁻¹' Set.Ioi s]), s ≤ X ω :=
    (ae_cond_mem₀ hnull).mono fun _ hω ↦ le_of_lt hω
  have hint := integral_mono_ae (integrable_const s) hX_cond hae
  rw [condTailExpectation_def]
  simpa using hint

/-- The conditional tail excess of an integrable random variable `X` at threshold `s` is nonnegative
whenever the tail event `X ⁻¹' Set.Ioi s` has positive probability. -/
theorem condTailExcess_nonneg_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {s : ℝ} (hpos : 0 < μ.real (X ⁻¹' Set.Ioi s)) :
    0 ≤ condTailExcess μ X s := by
  rw [condTailExcess_def, sub_nonneg]
  exact le_condTailExpectation_of_pos hX hpos

/-- If `X ≤ M` almost everywhere under `μ` and the tail event `X ⁻¹' Set.Ioi s` has positive
probability, then the conditional tail expectation of `X` above `s` is at most `M`. -/
theorem condTailExpectation_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {s M : ℝ} (hpos : 0 < μ.real (X ⁻¹' Set.Ioi s)) (hM : ∀ᵐ ω ∂μ, X ω ≤ M) :
    condTailExpectation μ X s ≤ M := by
  have hprob : IsProbabilityMeasure (μ[|X ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hpos)
  have hX_cond : Integrable X (μ[|X ⁻¹' Set.Ioi s]) :=
    integrable_cond_of_measureReal_pos hX hpos
  have hae : ∀ᵐ ω ∂(μ[|X ⁻¹' Set.Ioi s]), X ω ≤ M :=
    hM.filter_mono cond_absolutelyContinuous.ae_le
  have hint := integral_mono_ae hX_cond (integrable_const M) hae
  rw [condTailExpectation_def]
  simpa using hint

/-- Monotonicity of conditional tail expectation in the threshold: if `s₁ ≤ s₂` and the upper
tail event `X ⁻¹' Set.Ioi s₂` has positive probability, then
`condTailExpectation μ X s₁ ≤ condTailExpectation μ X s₂`. -/
theorem condTailExpectation_mono {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hpos : 0 < μ.real (X ⁻¹' Set.Ioi s₂)) :
    condTailExpectation μ X s₁ ≤ condTailExpectation μ X s₂ := by
  set A₁ : Set Ω := X ⁻¹' Set.Ioi s₁
  set A₂ : Set Ω := X ⁻¹' Set.Ioi s₂
  have hsub : A₂ ⊆ A₁ := fun _ hω ↦ lt_of_le_of_lt hs hω
  have hp₂ : 0 < μ.real A₂ := hpos
  have hp₁ : 0 < μ.real A₁ := lt_of_lt_of_le hp₂ (measureReal_mono hsub)
  have hA₁ : NullMeasurableSet A₁ μ := hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hA₂ : NullMeasurableSet A₂ μ := hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hA₃ : NullMeasurableSet (A₁ \ A₂) μ := hA₁.diff hA₂
  have hmass_add : μ.real A₂ + μ.real (A₁ \ A₂) = μ.real A₁ := by
    have hm := measure_inter_add_sdiff₀ A₁ hA₂
    rw [Set.inter_eq_right.mpr hsub] at hm
    have hreal := congrArg ENNReal.toReal hm
    rwa [ENNReal.toReal_add (measure_ne_top μ A₂) (measure_ne_top μ (A₁ \ A₂))] at hreal
  have hint_sdiff : ∫ ω in A₁ \ A₂, X ω ∂μ =
      (∫ ω in A₁, X ω ∂μ) - ∫ ω in A₂, X ω ∂μ :=
    setIntegral_sdiff₀ hA₂ hX.integrableOn hsub
  have hint_ub : ∫ ω in A₁ \ A₂, X ω ∂μ ≤ μ.real (A₁ \ A₂) * s₂ := by
    have hae : ∀ᵐ ω ∂(μ.restrict (A₁ \ A₂)), X ω ≤ s₂ := by
      refine (ae_restrict_mem₀ hA₃).mono fun ω hω ↦ ?_
      exact le_of_not_gt hω.2
    have hmono := integral_mono_ae hX.integrableOn integrableOn_const hae
    simpa [Measure.real, smul_eq_mul] using hmono
  have hint_lb : μ.real A₂ * s₂ ≤ ∫ ω in A₂, X ω ∂μ := by
    have hle := le_condTailExpectation_of_pos hX hpos
    rw [condTailExpectation_eq_setIntegral_div] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hp₂.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp₂.ne', one_mul] at hmul
  have hI₁ : ∫ ω in A₁, X ω ∂μ =
      (∫ ω in A₂, X ω ∂μ) + ∫ ω in A₁ \ A₂, X ω ∂μ := by
    linarith [hint_sdiff]
  have hcross : μ.real A₂ * ∫ ω in A₁, X ω ∂μ ≤ μ.real A₁ * ∫ ω in A₂, X ω ∂μ := by
    have h1 : μ.real A₂ * ∫ ω in A₁ \ A₂, X ω ∂μ ≤
        μ.real A₂ * (μ.real (A₁ \ A₂) * s₂) :=
      mul_le_mul_of_nonneg_left hint_ub hp₂.le
    have h2 : μ.real (A₁ \ A₂) * (μ.real A₂ * s₂) ≤
        μ.real (A₁ \ A₂) * ∫ ω in A₂, X ω ∂μ :=
      mul_le_mul_of_nonneg_left hint_lb measureReal_nonneg
    calc μ.real A₂ * ∫ ω in A₁, X ω ∂μ
        = μ.real A₂ * ((∫ ω in A₂, X ω ∂μ) + ∫ ω in A₁ \ A₂, X ω ∂μ) := by rw [hI₁]
      _ = μ.real A₂ * ∫ ω in A₂, X ω ∂μ + μ.real A₂ * ∫ ω in A₁ \ A₂, X ω ∂μ := by ring
      _ ≤ μ.real A₂ * ∫ ω in A₂, X ω ∂μ + μ.real A₂ * (μ.real (A₁ \ A₂) * s₂) :=
          add_le_add_right h1 _
      _ = μ.real A₂ * ∫ ω in A₂, X ω ∂μ + μ.real (A₁ \ A₂) * (μ.real A₂ * s₂) := by ring
      _ ≤ μ.real A₂ * ∫ ω in A₂, X ω ∂μ + μ.real (A₁ \ A₂) * ∫ ω in A₂, X ω ∂μ :=
          add_le_add_right h2 _
      _ = (μ.real A₂ + μ.real (A₁ \ A₂)) * ∫ ω in A₂, X ω ∂μ := by ring
      _ = μ.real A₁ * ∫ ω in A₂, X ω ∂μ := by rw [hmass_add]
  rw [condTailExpectation_eq_setIntegral_div, condTailExpectation_eq_setIntegral_div]
  have hdiv := div_le_div_of_nonneg_right hcross (mul_pos hp₁ hp₂).le
  have hlhs : (μ.real A₂ * ∫ ω in A₁, X ω ∂μ) / (μ.real A₁ * μ.real A₂) =
      (μ.real A₁)⁻¹ * ∫ ω in A₁, X ω ∂μ := by
    field_simp [hp₁.ne', hp₂.ne']
  have hrhs : (μ.real A₁ * ∫ ω in A₂, X ω ∂μ) / (μ.real A₁ * μ.real A₂) =
      (μ.real A₂)⁻¹ * ∫ ω in A₂, X ω ∂μ := by
    field_simp [hp₁.ne', hp₂.ne']
  rwa [hlhs, hrhs] at hdiv

/-- Distributional invariance of conditional tail expectation: if `X` has law `ν` under `μ`,
then `condTailExpectation μ X s = condTailExpectation ν id s`. -/
theorem HasLaw.condTailExpectation_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X ν μ) (s : ℝ) :
    condTailExpectation μ X s = condTailExpectation ν id s := by
  simpa only [condTailExpectation_def, Set.preimage_id, id_eq] using
    (hX.cond measurableSet_Ioi).integral_eq

/-- For a random variable `X` with exponential law of positive rate `r`, the upper tail
`X ⁻¹' Set.Ioi s` has positive probability for every `0 ≤ s`. -/
theorem measureReal_Ioi_pos_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {r : ℝ} (hX : HasLaw X (expMeasure r) μ)
    (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    0 < μ.real (X ⁻¹' Set.Ioi s) := by
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi,
    hX.map_eq, ← measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure hr s,
    ite_eq_left hs]
  exact Real.exp_pos _

/-- The conditional tail expectation of an exponential random variable of positive rate `r`
above `s ≥ 0` is `s + r⁻¹` (memoryless property). -/
theorem condTailExpectation_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {r : ℝ} (hX : HasLaw X (expMeasure r) μ)
    (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    condTailExpectation μ X s = s + r⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint_id : Integrable (fun y : ℝ ↦ y) (expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hint : Integrable (fun y : ℝ ↦ y + s) (expMeasure r) :=
    hint_id.add (integrable_const s)
  have hmap : ((expMeasure r)[|Set.Ioi s]).map (fun x ↦ x - s) = expMeasure r :=
    TauCeti.Probability.map_sub_cond_expMeasure hr hs
  have hint_cond : Integrable (fun y : ℝ ↦ y + s)
      (((expMeasure r)[|Set.Ioi s]).map (fun x ↦ x - s)) := by
    rwa [hmap]
  rw [HasLaw.condTailExpectation_eq hX s, condTailExpectation_def]
  simp only [Set.preimage_id, id_eq]
  have hsub : ∫ x, x ∂((expMeasure r)[|Set.Ioi s]) =
      ∫ x, ((x - s) + s) ∂((expMeasure r)[|Set.Ioi s]) := by
    congr 1
    funext x
    ring
  rw [hsub, ← integral_map (by fun_prop) hint_cond.aestronglyMeasurable, hmap,
    integral_add hint_id (integrable_const s),
    TauCeti.Probability.integral_id_expMeasure hr, integral_const, probReal_univ, one_smul,
    add_comm]

/-- The conditional tail excess of an exponential random variable of positive rate `r` at any
nonnegative threshold `s` is constant and equal to `r⁻¹`. -/
theorem condTailExcess_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {r : ℝ} (hX : HasLaw X (expMeasure r) μ)
    (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    condTailExcess μ X s = r⁻¹ := by
  rw [condTailExcess_def, condTailExpectation_of_hasLaw_expMeasure hX hr hs,
    add_sub_cancel_left]

/-- For a random variable `X` distributed uniformly on `(a, b]`, the upper tail `X ⁻¹' Set.Ioi s`
has positive probability whenever `s < b`. -/
theorem measureReal_Ioi_pos_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {a b : ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) μ)
    (hab : a < b) {s : ℝ} (hsb : s < b) :
    0 < μ.real (X ⁻¹' Set.Ioi s) := by
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi,
    hX.map_eq, TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Ioi s ∩ Set.Ioc a b = Set.Ioc (max a s) b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, max_lt_iff]
    tauto
  have h1 : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hab.le)
  have h2 : 0 ≤ b - max a s := sub_nonneg.mpr (max_le hab.le hsb.le)
  rw [hinter, Real.volume_Ioc, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab),
    ← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1 h2)]
  exact mul_pos (inv_pos.mpr (sub_pos.mpr hab)) (sub_pos.mpr (max_lt hab hsb))

/-- The conditional tail expectation of a uniform random variable on `(a, b]` above `s ∈ [a, b)`
equals the midpoint `(s + b) / 2`. -/
theorem condTailExpectation_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {a b : ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) μ)
    {s : ℝ} (has : a ≤ s) (hsb : s < b) :
    condTailExpectation μ X s = (s + b) / 2 := by
  have hab : a < b := lt_of_le_of_lt has hsb
  have hinter : Set.Ioi s ∩ Set.Ioc a b = Set.Ioc s b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, has.trans_lt h1, h2⟩⟩
  have hmeas : (TauCeti.Probability.uniformMeasure a b) (Set.Ioi s) =
      (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - s) := by
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
  have hcond : (TauCeti.Probability.uniformMeasure a b)[|Set.Ioi s] =
      TauCeti.Probability.uniformMeasure s b := by
    have hpos_ba : ENNReal.ofReal (b - a) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    rw [_root_.ProbabilityTheory.cond, hmeas, TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioi, hinter,
      smul_smul, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.inv_ne_top.mpr hpos_ba)), inv_inv, mul_right_comm,
      ENNReal.mul_inv_cancel hpos_ba ENNReal.ofReal_ne_top, one_mul,
      ← TauCeti.Probability.uniformMeasure_eq_smul]
  rw [HasLaw.condTailExpectation_eq hX s, condTailExpectation_def]
  simp only [Set.preimage_id, id_eq]
  rw [hcond, TauCeti.Probability.integral_id_uniformMeasure hsb]

/-- The conditional tail excess of a uniform random variable on `(a, b]` at `s ∈ [a, b)` equals
`(b - s) / 2`. -/
theorem condTailExcess_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {a b : ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) μ)
    {s : ℝ} (has : a ≤ s) (hsb : s < b) :
    condTailExcess μ X s = (b - s) / 2 := by
  rw [condTailExcess_def, condTailExpectation_of_hasLaw_uniformMeasure hX has hsb]
  ring

end PaperLib.ProbabilityTheory
