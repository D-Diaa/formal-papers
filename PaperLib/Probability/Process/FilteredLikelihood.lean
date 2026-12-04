module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Martingale.Basic

/-!
# Filtered Likelihood Ratios and Predictable Hellinger Increments

This module defines the discrete-time filtered Radon–Nikodym density process, the one-step
likelihood ratio, and the predictable Hellinger increment associated with two measures along a
filtration, establishes the martingale property of the filtered density process and Bayes'
one-step conditional expectation change-of-measure formula, and derives the countable step-kernel
Hellinger series representation.

## Main declarations

- `ProbabilityTheory.filteredRnDeriv`, `ProbabilityTheory.likelihoodRatioStep`,
  `ProbabilityTheory.predictableHellingerStep`: filtered Radon–Nikodym density process, one-step
  likelihood ratio, and predictable Hellinger increment, with `_def`, `@[simp]` `_apply`,
  measurability, nonnegativity, and integrability APIs.
- `ProbabilityTheory.ae_of_ae_of_trim_ac`: transfer of measurable almost-everywhere properties
  under trimmed absolute continuity.
- `ProbabilityTheory.martingale_filteredRnDeriv`: martingale property of `filteredRnDeriv ℱ P Q`
  under `Q` assuming local absolute continuity at every finite horizon.
- `ProbabilityTheory.condExp_mul_likelihoodRatioStep_ae_eq`,
  `ProbabilityTheory.condExp_likelihoodRatioStep_ae_eq_one`: Bayes' one-step conditional
  expectation identity and unit conditional mean of the one-step likelihood ratio.
- `ProbabilityTheory.predictableHellingerStep_ae_eq_two_mul_one_sub`,
  `ProbabilityTheory.predictableHellingerStep_ae_eq_two_mul_one_sub_inv_sqrt`: `Q`- and
  `P`-conditional-expectation formulas for `predictableHellingerStep`.
- `ProbabilityTheory.summable_sq_sqrt_sub_of_hasSum`,
  `ProbabilityTheory.predictableHellingerStep_ae_eq_tsum_sq_sqrt`: summability and explicit
  countable step-kernel Hellinger series formula for `predictableHellingerStep`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Filtered Radon–Nikodym process, likelihood ratio step, and predictable Hellinger step -/

section DefinitionsAndMartingale

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Filtered Radon–Nikodym density process**: `filteredRnDeriv ℱ P Q n ω` is the real-valued
Radon–Nikodym derivative `((P.trim (ℱ.le n)).rnDeriv (Q.trim (ℱ.le n)) ω).toReal` on `ℱ n`. -/
noncomputable def filteredRnDeriv (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ((P.trim (ℱ.le n)).rnDeriv (Q.trim (ℱ.le n)) ω).toReal

/-- Function-level unfolding of `filteredRnDeriv`. -/
theorem filteredRnDeriv_def (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (n : ℕ) :
    filteredRnDeriv ℱ P Q n = fun ω ↦ ((P.trim (ℱ.le n)).rnDeriv (Q.trim (ℱ.le n)) ω).toReal := by
  unfold filteredRnDeriv; rfl

@[simp, grind =]
theorem filteredRnDeriv_apply (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (n : ℕ) (ω : Ω) :
    filteredRnDeriv ℱ P Q n ω = ((P.trim (ℱ.le n)).rnDeriv (Q.trim (ℱ.le n)) ω).toReal := by
  unfold filteredRnDeriv; rfl

/-- **One-step likelihood ratio**: `likelihoodRatioStep ℱ P Q k ω` is
`filteredRnDeriv ℱ P Q (k + 1) ω / filteredRnDeriv ℱ P Q k ω` (with `0 / 0 = 0`). -/
noncomputable def likelihoodRatioStep (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) : Ω → ℝ :=
  fun ω ↦ filteredRnDeriv ℱ P Q (k + 1) ω / filteredRnDeriv ℱ P Q k ω

/-- Function-level unfolding of `likelihoodRatioStep`. -/
theorem likelihoodRatioStep_def (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) :
    likelihoodRatioStep ℱ P Q k =
      fun ω ↦ filteredRnDeriv ℱ P Q (k + 1) ω / filteredRnDeriv ℱ P Q k ω := by
  unfold likelihoodRatioStep; rfl

@[simp, grind =]
theorem likelihoodRatioStep_apply (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) (ω : Ω) :
    likelihoodRatioStep ℱ P Q k ω =
      filteredRnDeriv ℱ P Q (k + 1) ω / filteredRnDeriv ℱ P Q k ω := by
  unfold likelihoodRatioStep; rfl

/-- **Predictable Hellinger increment**: `predictableHellingerStep ℱ P Q k` is the `ℱ k`-conditional
expectation under `Q` of `(1 - √(likelihoodRatioStep ℱ P Q k)) ^ 2`. -/
noncomputable def predictableHellingerStep (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) :
    Ω → ℝ :=
  Q[fun ω ↦ (1 - Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2 | ℱ k]

/-- Function-level unfolding of `predictableHellingerStep`. -/
theorem predictableHellingerStep_def (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) :
    predictableHellingerStep ℱ P Q k =
      Q[fun ω ↦ (1 - Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2 | ℱ k] := by
  unfold predictableHellingerStep; rfl

@[simp, grind =]
theorem predictableHellingerStep_apply (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) (ω : Ω) :
    predictableHellingerStep ℱ P Q k ω =
      Q[fun ω' ↦ (1 - Real.sqrt (likelihoodRatioStep ℱ P Q k ω')) ^ 2 | ℱ k] ω := by
  unfold predictableHellingerStep; rfl

/-- `filteredRnDeriv ℱ P Q n` is `ℱ n`-strongly measurable. -/
theorem stronglyMeasurable_filteredRnDeriv (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (n : ℕ) :
    StronglyMeasurable[ℱ n] (filteredRnDeriv ℱ P Q n) :=
  (@Measure.measurable_rnDeriv Ω (ℱ n) (P.trim (ℱ.le n))
    (Q.trim (ℱ.le n))).ennreal_toReal.stronglyMeasurable

/-- `filteredRnDeriv ℱ P Q` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_filteredRnDeriv (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) :
    StronglyAdapted ℱ (filteredRnDeriv ℱ P Q) :=
  stronglyMeasurable_filteredRnDeriv ℱ P Q

/-- `likelihoodRatioStep ℱ P Q k` is `ℱ (k + 1)`-strongly measurable. -/
theorem stronglyMeasurable_likelihoodRatioStep (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (likelihoodRatioStep ℱ P Q k) :=
  (stronglyMeasurable_filteredRnDeriv ℱ P Q (k + 1)).div
    ((stronglyMeasurable_filteredRnDeriv ℱ P Q k).mono (ℱ.mono (Nat.le_succ k)))

/-- `predictableHellingerStep ℱ P Q k` is `ℱ k`-strongly measurable. -/
theorem stronglyMeasurable_predictableHellingerStep (ℱ : Filtration ℕ m₀) (P Q : Measure Ω)
    (k : ℕ) : StronglyMeasurable[ℱ k] (predictableHellingerStep ℱ P Q k) :=
  stronglyMeasurable_condExp

/-- `filteredRnDeriv ℱ P Q n` is pointwise nonnegative. -/
theorem filteredRnDeriv_nonneg (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (n : ℕ) (ω : Ω) :
    0 ≤ filteredRnDeriv ℱ P Q n ω :=
  ENNReal.toReal_nonneg

/-- `likelihoodRatioStep ℱ P Q k` is pointwise nonnegative. -/
theorem likelihoodRatioStep_nonneg (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) (ω : Ω) :
    0 ≤ likelihoodRatioStep ℱ P Q k ω :=
  div_nonneg (filteredRnDeriv_nonneg ℱ P Q (k + 1) ω) (filteredRnDeriv_nonneg ℱ P Q k ω)

/-- `predictableHellingerStep ℱ P Q k` is `Q`-almost everywhere nonnegative. -/
theorem predictableHellingerStep_ae_nonneg_right (ℱ : Filtration ℕ m₀) (P Q : Measure Ω) (k : ℕ) :
    ∀ᵐ ω ∂Q, 0 ≤ predictableHellingerStep ℱ P Q k ω := by
  let _ : MeasurableSpace Ω := m₀
  exact condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- Transfer a sub-$\sigma$-algebra measurable almost-everywhere property from `Q` to `P` when
`P.trim hm ≪ Q.trim hm`. -/
theorem ae_of_ae_of_trim_ac {P Q : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (hac : P.trim hm ≪ Q.trim hm) {p : Ω → Prop} (hp : MeasurableSet[m] {ω | p ω})
    (hQ : ∀ᵐ ω ∂Q, p ω) : ∀ᵐ ω ∂P, p ω := by
  let _ : MeasurableSpace Ω := m₀
  rw [ae_iff] at hQ ⊢
  change Q {ω | p ω}ᶜ = 0 at hQ
  change P {ω | p ω}ᶜ = 0
  rw [← trim_measurableSet_eq hm hp.compl] at hQ ⊢
  exact hac hQ

/-- Under `P.trim (ℱ.le k) ≪ Q.trim (ℱ.le k)`, `predictableHellingerStep ℱ P Q k` is `P`-almost
everywhere nonnegative. -/
theorem predictableHellingerStep_ae_nonneg_left {ℱ : Filtration ℕ m₀} {P Q : Measure Ω} {k : ℕ}
    (hk : P.trim (ℱ.le k) ≪ Q.trim (ℱ.le k)) :
    ∀ᵐ ω ∂P, 0 ≤ predictableHellingerStep ℱ P Q k ω :=
  ae_of_ae_of_trim_ac (ℱ.le k) hk
    (measurableSet_le measurable_const
      (stronglyMeasurable_predictableHellingerStep ℱ P Q k).measurable)
    (predictableHellingerStep_ae_nonneg_right ℱ P Q k)

/-- `filteredRnDeriv ℱ P Q n` is `Q`-integrable whenever `P` is a finite measure. -/
theorem integrable_filteredRnDeriv (ℱ : Filtration ℕ m₀) (P Q : Measure Ω)
    [IsFiniteMeasure P] (n : ℕ) : Integrable (filteredRnDeriv ℱ P Q n) Q := by
  let _ : MeasurableSpace Ω := m₀
  have hPt : IsFiniteMeasure (P.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  refine integrable_of_integrable_trim (ℱ.le n) ?_
  exact @integrable_toReal_of_lintegral_ne_top Ω (ℱ n) (Q.trim (ℱ.le n)) _
    (@Measure.measurable_rnDeriv Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))).aemeasurable
    (@Measure.lintegral_rnDeriv_lt_top Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) hPt).ne

/-- Change-of-measure formula for Lebesgue integrals of `ℱ n`-measurable `ℝ≥0∞`-valued functions
using `filteredRnDeriv ℱ P Q n`. -/
theorem lintegral_filteredRnDeriv_mul {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {n : ℕ} (hn : P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    {f : Ω → ℝ≥0∞} (hf : Measurable[ℱ n] f) :
    ∫⁻ ω, ENNReal.ofReal (filteredRnDeriv ℱ P Q n ω) * f ω ∂Q = ∫⁻ ω, f ω ∂P := by
  let _ : MeasurableSpace Ω := m₀
  have hPt : IsFiniteMeasure (P.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hQt : IsFiniteMeasure (Q.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hZm : Measurable[ℱ n] fun ω ↦ ENNReal.ofReal (filteredRnDeriv ℱ P Q n ω) * f ω :=
    (stronglyMeasurable_filteredRnDeriv ℱ P Q n).measurable.ennreal_ofReal.mul hf
  rw [← lintegral_trim (μ := Q) (ℱ.le n) hZm, ← lintegral_trim (μ := P) (ℱ.le n) hf]
  have hae : (fun ω ↦ ENNReal.ofReal (filteredRnDeriv ℱ P Q n ω) * f ω) =ᵐ[Q.trim (ℱ.le n)]
      fun ω ↦ (P.trim (ℱ.le n)).rnDeriv (Q.trim (ℱ.le n)) ω * f ω := by
    filter_upwards [@Measure.rnDeriv_ne_top Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) _]
      with ω htop
    rw [filteredRnDeriv_apply, ENNReal.ofReal_toReal htop]
  rw [lintegral_congr_ae hae]
  exact @lintegral_rnDeriv_mul Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) inferInstance hn f
    hf.aemeasurable

/-- An `ℱ n`-strongly measurable real function `f` is `P`-integrable if and only if
`filteredRnDeriv ℱ P Q n * f` is `Q`-integrable. -/
theorem integrable_filteredRnDeriv_mul_iff {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {n : ℕ} (hn : P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ n] f) :
    Integrable (fun ω ↦ filteredRnDeriv ℱ P Q n ω * f ω) Q ↔ Integrable f P := by
  let _ : MeasurableSpace Ω := m₀
  have hPt : IsFiniteMeasure (P.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hQt : IsFiniteMeasure (Q.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hsm_mul : StronglyMeasurable[ℱ n] (fun ω ↦ filteredRnDeriv ℱ P Q n ω * f ω) :=
    (stronglyMeasurable_filteredRnDeriv ℱ P Q n).mul hf
  have htrimQ : Integrable (fun ω ↦ filteredRnDeriv ℱ P Q n ω * f ω) Q ↔
      Integrable (fun ω ↦ filteredRnDeriv ℱ P Q n ω * f ω) (Q.trim (ℱ.le n)) :=
    ⟨fun h ↦ h.trim (ℱ.le n) hsm_mul, integrable_of_integrable_trim (ℱ.le n)⟩
  have htrimP : Integrable f (P.trim (ℱ.le n)) ↔ Integrable f P :=
    ⟨integrable_of_integrable_trim (ℱ.le n), fun h ↦ h.trim (ℱ.le n) hf⟩
  exact htrimQ.trans ((@integrable_toReal_rnDeriv_mul_iff Ω (ℱ n) (P.trim (ℱ.le n))
    (Q.trim (ℱ.le n)) inferInstance inferInstance hn f).trans htrimP)

/-- Change-of-measure formula for Bochner integrals of `ℱ n`-strongly measurable functions using
`filteredRnDeriv ℱ P Q n`. -/
theorem integral_filteredRnDeriv_mul {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {n : ℕ} (hn : P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ n] f) :
    ∫ ω, filteredRnDeriv ℱ P Q n ω * f ω ∂Q = ∫ ω, f ω ∂P := by
  let _ : MeasurableSpace Ω := m₀
  have hPt : IsFiniteMeasure (P.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hQt : IsFiniteMeasure (Q.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
  have hsm_mul : StronglyMeasurable[ℱ n] (fun ω ↦ filteredRnDeriv ℱ P Q n ω * f ω) :=
    (stronglyMeasurable_filteredRnDeriv ℱ P Q n).mul hf
  rw [integral_trim (μ := Q) (ℱ.le n) hsm_mul, integral_trim (μ := P) (ℱ.le n) hf]
  exact @integral_toReal_rnDeriv_mul Ω (ℱ n) (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))
    inferInstance inferInstance hn f

/-- Set-integral change-of-measure formula for `ℱ n`-strongly measurable functions on
`ℱ n`-measurable sets using `filteredRnDeriv ℱ P Q n`. -/
theorem setIntegral_filteredRnDeriv_mul {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {n : ℕ} (hn : P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ n] f) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫ ω in s, filteredRnDeriv ℱ P Q n ω * f ω ∂Q = ∫ ω in s, f ω ∂P := by
  let _ : MeasurableSpace Ω := m₀
  rw [← integral_indicator (ℱ.le n s hs), ← integral_indicator (ℱ.le n s hs),
    ← integral_filteredRnDeriv_mul hn (hf.indicator hs)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ s <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hω,
    not_false_eq_true, mul_zero]

/-- **Filtered Radon–Nikodym martingale property**: when `P, Q` are finite measures with
`P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)` for all `n`, `filteredRnDeriv ℱ P Q` is an `ℱ`-martingale
under `Q`. -/
theorem martingale_filteredRnDeriv {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) :
    Martingale (filteredRnDeriv ℱ P Q) ℱ Q := by
  let _ : MeasurableSpace Ω := m₀
  refine ⟨stronglyAdapted_filteredRnDeriv ℱ P Q, fun i j hij ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i)
    (integrable_filteredRnDeriv ℱ P Q j)
    (fun _ _ _ ↦ (integrable_filteredRnDeriv ℱ P Q i).integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_filteredRnDeriv ℱ P Q i).aestronglyMeasurable).symm
  have h1 := setIntegral_filteredRnDeriv_mul (hloc i) (f := fun _ ↦ (1 : ℝ))
    stronglyMeasurable_const hs
  have h2 := setIntegral_filteredRnDeriv_mul (hloc j) (f := fun _ ↦ (1 : ℝ))
    stronglyMeasurable_const (ℱ.mono hij s hs)
  simpa only [mul_one] using h1.trans h2.symm

/-- Under `P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)`, `filteredRnDeriv ℱ P Q n` is `P`-almost
everywhere strictly positive. -/
theorem ae_pos_filteredRnDeriv {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {n : ℕ} (hn : P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) :
    ∀ᵐ ω ∂P, 0 < filteredRnDeriv ℱ P Q n ω := by
  let _ : MeasurableSpace Ω := m₀
  let s : Set Ω := {ω | filteredRnDeriv ℱ P Q n ω = 0}
  have hs_n : MeasurableSet[ℱ n] s :=
    measurableSet_eq_fun (stronglyMeasurable_filteredRnDeriv ℱ P Q n).measurable measurable_const
  have h1_m : Measurable[ℱ n] (s.indicator (1 : Ω → ℝ≥0∞)) :=
    (@measurable_const ℝ≥0∞ Ω _ (ℱ n) 1).indicator hs_n
  have hPs : P s = 0 := by
    rw [← lintegral_indicator_one (ℱ.le n s hs_n), ← lintegral_filteredRnDeriv_mul hn h1_m]
    refine (lintegral_eq_zero_iff' ((stronglyMeasurable_filteredRnDeriv ℱ P Q n).mono (ℱ.le n)
      |>.measurable.ennreal_ofReal.mul (h1_m.mono (ℱ.le n) le_rfl)).aemeasurable).mpr
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ s
    · have hz : filteredRnDeriv ℱ P Q n ω = 0 := hω
      dsimp only [Pi.mul_apply, Pi.zero_apply]
      rw [hz, ENNReal.ofReal_zero, zero_mul]
    · dsimp only [Pi.mul_apply, Pi.zero_apply]
      rw [Set.indicator_of_notMem hω, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hPs
  exact le_antisymm (not_lt.mp hω) (filteredRnDeriv_nonneg ℱ P Q n ω)

/-- Under local absolute continuity, `likelihoodRatioStep ℱ P Q k` is `P`-almost everywhere
strictly positive. -/
theorem ae_pos_likelihoodRatioStep {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    ∀ᵐ ω ∂P, 0 < likelihoodRatioStep ℱ P Q k ω := by
  let _ : MeasurableSpace Ω := m₀
  filter_upwards [ae_pos_filteredRnDeriv (hloc k), ae_pos_filteredRnDeriv (hloc (k + 1))]
    with ω h0 h1
  exact div_pos h1 h0

/-- Under local absolute continuity, `filteredRnDeriv ℱ P Q k * likelihoodRatioStep ℱ P Q k` agrees
`Q`-almost everywhere with `filteredRnDeriv ℱ P Q (k + 1)`. -/
theorem filteredRnDeriv_mul_likelihoodRatioStep_ae_eq {ℱ : Filtration ℕ m₀}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    ∀ᵐ ω ∂Q, filteredRnDeriv ℱ P Q k ω * likelihoodRatioStep ℱ P Q k ω =
      filteredRnDeriv ℱ P Q (k + 1) ω := by
  let _ : MeasurableSpace Ω := m₀
  let s : Set Ω := {ω | filteredRnDeriv ℱ P Q k ω = 0}
  have hs_k : MeasurableSet[ℱ k] s :=
    measurableSet_eq_fun (stronglyMeasurable_filteredRnDeriv ℱ P Q k).measurable measurable_const
  have hs : MeasurableSet s := ℱ.le k s hs_k
  have hm := martingale_filteredRnDeriv hloc
  have hint_s : ∫ ω in s, filteredRnDeriv ℱ P Q (k + 1) ω ∂Q = 0 := by
    rw [← hm.setIntegral_eq (Nat.le_succ k) hs_k,
      setIntegral_congr_fun hs (fun ω (hω : ω ∈ s) ↦ hω), integral_zero]
  have hae0 : ∀ᵐ ω ∂Q.restrict s, filteredRnDeriv ℱ P Q (k + 1) ω = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ filteredRnDeriv_nonneg ℱ P Q (k + 1) ω)
      (integrable_filteredRnDeriv ℱ P Q (k + 1)).integrableOn).mp hint_s
  filter_upwards [(ae_restrict_iff' hs).mp hae0] with ω hω
  rw [likelihoodRatioStep_apply]
  by_cases hz : filteredRnDeriv ℱ P Q k ω = 0
  · rw [hz, hω hz, zero_mul]
  · exact mul_div_cancel₀ _ hz

/-- Under local absolute continuity, `likelihoodRatioStep ℱ P Q k` is `Q`-integrable. -/
theorem integrable_likelihoodRatioStep {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    Integrable (likelihoodRatioStep ℱ P Q k) Q := by
  let _ : MeasurableSpace Ω := m₀
  refine ⟨(stronglyMeasurable_likelihoodRatioStep ℱ P Q k).mono (ℱ.le (k + 1))
    |>.aestronglyMeasurable, ?_⟩
  let s : Set Ω := {ω | 0 < filteredRnDeriv ℱ P Q k ω}
  have hs_k : MeasurableSet[ℱ k] s :=
    measurableSet_lt measurable_const (stronglyMeasurable_filteredRnDeriv ℱ P Q k).measurable
  let f : Ω → ℝ≥0∞ := s.indicator fun ω ↦ (ENNReal.ofReal (filteredRnDeriv ℱ P Q k ω))⁻¹
  have hf_k : Measurable[ℱ k] f :=
    (stronglyMeasurable_filteredRnDeriv ℱ P Q k).measurable.ennreal_ofReal.inv.indicator hs_k
  have hpoint : ∀ ω, ‖likelihoodRatioStep ℱ P Q k ω‖ₑ =
      ENNReal.ofReal (filteredRnDeriv ℱ P Q (k + 1) ω) * f ω := fun ω ↦ by
    dsimp only [f]
    rw [Real.eNorm_eq_ofReal (likelihoodRatioStep_nonneg ℱ P Q k ω), likelihoodRatioStep_apply]
    by_cases hpos : 0 < filteredRnDeriv ℱ P Q k ω
    · have hmem : ω ∈ s := hpos
      rw [Set.indicator_of_mem hmem, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
    · have hz : filteredRnDeriv ℱ P Q k ω = 0 :=
        le_antisymm (not_lt.mp hpos) (filteredRnDeriv_nonneg ℱ P Q k ω)
      have hnot : ω ∉ s := hpos
      rw [Set.indicator_of_notMem hnot, hz, div_zero, ENNReal.ofReal_zero, mul_zero]
  simp_rw [HasFiniteIntegral, hpoint]
  rw [lintegral_filteredRnDeriv_mul (hloc (k + 1)) (hf_k.mono (ℱ.mono (Nat.le_succ k)) le_rfl),
    ← lintegral_filteredRnDeriv_mul (hloc k) hf_k]
  refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun ω ↦ ?_).trans_lt
    (by rw [lintegral_one]; exact measure_lt_top Q Set.univ)
  dsimp only [f]
  by_cases hpos : 0 < filteredRnDeriv ℱ P Q k ω
  · have hmem : ω ∈ s := hpos
    have hne0 : ENNReal.ofReal (filteredRnDeriv ℱ P Q k ω) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [Set.indicator_of_mem hmem, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top]
  · have hnot : ω ∉ s := hpos
    rw [Set.indicator_of_notMem hnot, mul_zero]
    exact zero_le_one

/-- **Bayes' one-step conditional expectation identity**: for an `ℱ (k + 1)`-strongly measurable
function `φ` that is `P`-integrable and satisfies `Integrable (φ * likelihoodRatioStep ℱ P Q k) Q`,
`P[φ | ℱ k] =ᵐ[P] Q[φ * likelihoodRatioStep ℱ P Q k | ℱ k]`. -/
theorem condExp_mul_likelihoodRatioStep_ae_eq {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) {k : ℕ} {φ : Ω → ℝ}
    (hφ_sm : StronglyMeasurable[ℱ (k + 1)] φ) (hφ_int : Integrable φ P)
    (hφα_int : Integrable (fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω) Q) :
    P[φ | ℱ k] =ᵐ[P] Q[fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω | ℱ k] := by
  let _ : MeasurableSpace Ω := m₀
  have hZ1φ_int : Integrable (fun ω ↦ filteredRnDeriv ℱ P Q (k + 1) ω * φ ω) Q :=
    (integrable_filteredRnDeriv_mul_iff (hloc (k + 1)) hφ_sm).mpr hφ_int
  have hZ0φα_ae :
      (filteredRnDeriv ℱ P Q k * fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω) =ᵐ[Q]
        fun ω ↦ filteredRnDeriv ℱ P Q (k + 1) ω * φ ω := by
    filter_upwards [filteredRnDeriv_mul_likelihoodRatioStep_ae_eq hloc k] with ω hω
    dsimp only [Pi.mul_apply]
    calc filteredRnDeriv ℱ P Q k ω * (φ ω * likelihoodRatioStep ℱ P Q k ω)
      _ = (filteredRnDeriv ℱ P Q k ω * likelihoodRatioStep ℱ P Q k ω) * φ ω := by ring
      _ = filteredRnDeriv ℱ P Q (k + 1) ω * φ ω := by rw [hω]
  have hZ0φα_int : Integrable
      (filteredRnDeriv ℱ P Q k * fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω) Q :=
    hZ1φ_int.congr hZ0φα_ae.symm
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_filteredRnDeriv ℱ P Q k) hZ0φα_int hφα_int
  have hZg_int : Integrable
      (fun ω ↦ filteredRnDeriv ℱ P Q k ω *
        Q[fun ω' ↦ φ ω' * likelihoodRatioStep ℱ P Q k ω' | ℱ k] ω) Q :=
    integrable_condExp.congr hpull
  have hgP_int : Integrable (Q[fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω | ℱ k]) P :=
    (integrable_filteredRnDeriv_mul_iff (hloc k) stronglyMeasurable_condExp).mp hZg_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hφ_int
    (fun _ _ _ ↦ hgP_int.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hpull_s : ∀ᵐ ω ∂Q.restrict s,
      filteredRnDeriv ℱ P Q k ω * Q[fun ω' ↦ φ ω' * likelihoodRatioStep ℱ P Q k ω' | ℱ k] ω =
        Q[filteredRnDeriv ℱ P Q k * fun ω' ↦ φ ω' * likelihoodRatioStep ℱ P Q k ω' | ℱ k] ω :=
    ae_restrict_of_ae hpull.symm
  rw [← setIntegral_filteredRnDeriv_mul (hloc k) stronglyMeasurable_condExp hs,
    integral_congr_ae hpull_s,
    setIntegral_condExp (ℱ.le k) hZ0φα_int hs,
    integral_congr_ae (ae_restrict_of_ae hZ0φα_ae),
    setIntegral_filteredRnDeriv_mul (hloc (k + 1)) hφ_sm (ℱ.mono (Nat.le_succ k) s hs)]

/-- Under local absolute continuity, the `Q`-conditional expectation of
`likelihoodRatioStep ℱ P Q k` given `ℱ k` equals `1` `P`-almost everywhere. -/
theorem condExp_likelihoodRatioStep_ae_eq_one {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    Q[likelihoodRatioStep ℱ P Q k | ℱ k] =ᵐ[P] (1 : Ω → ℝ) := by
  let _ : MeasurableSpace Ω := m₀
  have h := condExp_mul_likelihoodRatioStep_ae_eq hloc (k := k) (φ := fun _ ↦ 1)
    stronglyMeasurable_const (integrable_const 1)
    (by simpa only [one_mul] using integrable_likelihoodRatioStep hloc k)
  filter_upwards [h] with ω hω
  rw [condExp_const (ℱ.le k)] at hω
  simpa only [one_mul, Pi.one_apply] using hω.symm

/-- Under local absolute continuity, `√(likelihoodRatioStep ℱ P Q k)` is `Q`-integrable. -/
theorem integrable_sqrt_likelihoodRatioStep {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    Integrable (fun ω ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) Q := by
  let _ : MeasurableSpace Ω := m₀
  refine ((integrable_const (1 : ℝ)).add (integrable_likelihoodRatioStep hloc k)).mono'
    (((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).mono (ℱ.le (k + 1))).measurable.sqrt
      |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  have hs : 0 ≤ (Real.sqrt (likelihoodRatioStep ℱ P Q k ω) - 1) ^ 2 := sq_nonneg _
  have hsq : Real.sqrt (likelihoodRatioStep ℱ P Q k ω) ^ 2 = likelihoodRatioStep ℱ P Q k ω :=
    Real.sq_sqrt (likelihoodRatioStep_nonneg ℱ P Q k ω)
  nlinarith

/-- Under local absolute continuity, `predictableHellingerStep ℱ P Q k` agrees `P`-almost
everywhere with `2 * (1 - Q[√(likelihoodRatioStep ℱ P Q k) | ℱ k])`. -/
theorem predictableHellingerStep_ae_eq_two_mul_one_sub {ℱ : Filtration ℕ m₀}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    predictableHellingerStep ℱ P Q k =ᵐ[P]
      fun ω ↦ 2 * (1 - Q[fun ω' ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω') | ℱ k] ω) := by
  let _ : MeasurableSpace Ω := m₀
  have hexpand : (fun ω ↦ (1 - Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2) =
      (((fun _ ↦ (1 : ℝ)) - (2 : ℝ) • fun ω ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) +
        likelihoodRatioStep ℱ P Q k) := by
    ext ω
    have hsq := Real.sq_sqrt (likelihoodRatioStep_nonneg ℱ P Q k ω)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hint_s := integrable_sqrt_likelihoodRatioStep hloc k
  have hint_α := integrable_likelihoodRatioStep hloc k
  have hQ_add : predictableHellingerStep ℱ P Q k =ᵐ[Q]
      fun ω ↦ (1 - 2 * Q[fun ω' ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω') | ℱ k] ω) +
        Q[likelihoodRatioStep ℱ P Q k | ℱ k] ω := by
    rw [predictableHellingerStep_def, hexpand]
    have h1 := condExp_add ((integrable_const (1 : ℝ)).sub (hint_s.smul (2 : ℝ))) hint_α (ℱ k)
    have h2 := condExp_sub (integrable_const (1 : ℝ)) (hint_s.smul (2 : ℝ)) (ℱ k)
    have h3 := condExp_smul (μ := Q) (2 : ℝ)
      (f := fun ω ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) (ℱ k)
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3
    rw [e1, e2, condExp_const (ℱ.le k), e3]
  have hP_add : predictableHellingerStep ℱ P Q k =ᵐ[P]
      fun ω ↦ (1 - 2 * Q[fun ω' ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω') | ℱ k] ω) +
        Q[likelihoodRatioStep ℱ P Q k | ℱ k] ω :=
    ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_eq_fun (stronglyMeasurable_predictableHellingerStep ℱ P Q k).measurable
        (((stronglyMeasurable_const.sub (stronglyMeasurable_condExp.const_mul 2)).add
          stronglyMeasurable_condExp).measurable))
      hQ_add
  filter_upwards [hP_add, condExp_likelihoodRatioStep_ae_eq_one hloc k] with ω h1 h2
  simp only [Pi.one_apply] at h2
  linarith

/-- Under local absolute continuity, `predictableHellingerStep ℱ P Q k` agrees `P`-almost
everywhere with `2 * (1 - P[(√(likelihoodRatioStep ℱ P Q k))⁻¹ | ℱ k])`. -/
theorem predictableHellingerStep_ae_eq_two_mul_one_sub_inv_sqrt {ℱ : Filtration ℕ m₀}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    predictableHellingerStep ℱ P Q k =ᵐ[P]
      fun ω ↦ 2 * (1 - P[fun ω' ↦ (Real.sqrt (likelihoodRatioStep ℱ P Q k ω'))⁻¹ | ℱ k] ω) := by
  let _ : MeasurableSpace Ω := m₀
  let φ : Ω → ℝ := fun ω ↦ (Real.sqrt (likelihoodRatioStep ℱ P Q k ω))⁻¹
  have hφ_sm : StronglyMeasurable[ℱ (k + 1)] φ :=
    (stronglyMeasurable_likelihoodRatioStep ℱ P Q k).measurable.sqrt.inv.stronglyMeasurable
  have hmul_eq : (fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω) =
      fun ω ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω) := by
    ext ω
    dsimp only [φ]
    by_cases hs : Real.sqrt (likelihoodRatioStep ℱ P Q k ω) = 0
    · have hx0 : likelihoodRatioStep ℱ P Q k ω = 0 :=
        (Real.sqrt_eq_zero (likelihoodRatioStep_nonneg ℱ P Q k ω)).mp hs
      rw [hs, hx0, inv_zero, mul_zero]
    · nth_rw 2 [← Real.mul_self_sqrt (likelihoodRatioStep_nonneg ℱ P Q k ω)]
      rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hφα_int : Integrable (fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω) Q := by
    rw [hmul_eq]
    exact integrable_sqrt_likelihoodRatioStep hloc k
  have hφ_int : Integrable φ P := by
    rw [← integrable_filteredRnDeriv_mul_iff (hloc (k + 1)) hφ_sm]
    have hae : (fun ω ↦ filteredRnDeriv ℱ P Q (k + 1) ω * φ ω) =ᵐ[Q]
        fun ω ↦ filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω) := by
      filter_upwards [filteredRnDeriv_mul_likelihoodRatioStep_ae_eq hloc k] with ω hω
      calc filteredRnDeriv ℱ P Q (k + 1) ω * φ ω
        _ = filteredRnDeriv ℱ P Q k ω * (φ ω * likelihoodRatioStep ℱ P Q k ω) := by
            rw [← hω]; ring
        _ = filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω) := by
            rw [congr_fun hmul_eq ω]
    refine Integrable.congr ?_ hae.symm
    refine ((integrable_filteredRnDeriv ℱ P Q k).add
      (integrable_filteredRnDeriv ℱ P Q (k + 1))).mono'
      (((stronglyMeasurable_filteredRnDeriv ℱ P Q k).mono (ℱ.le k)).mul
        (((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).mono
          (ℱ.le (k + 1))).measurable.sqrt.stronglyMeasurable)).aestronglyMeasurable ?_
    filter_upwards [filteredRnDeriv_mul_likelihoodRatioStep_ae_eq hloc k] with ω hω
    have hnn0 := filteredRnDeriv_nonneg ℱ P Q k ω
    have hnn1 := filteredRnDeriv_nonneg ℱ P Q (k + 1) ω
    rw [Real.norm_of_nonneg (mul_nonneg hnn0 (Real.sqrt_nonneg _)), Pi.add_apply]
    have hsq : (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2 =
        filteredRnDeriv ℱ P Q k ω * filteredRnDeriv ℱ P Q (k + 1) ω := by
      calc (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2
        _ = filteredRnDeriv ℱ P Q k ω *
            (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω) ^ 2) := by ring
        _ = filteredRnDeriv ℱ P Q k ω * filteredRnDeriv ℱ P Q (k + 1) ω := by
            rw [Real.sq_sqrt (likelihoodRatioStep_nonneg ℱ P Q k ω), hω]
    have hdiff : 0 ≤ (filteredRnDeriv ℱ P Q k ω - filteredRnDeriv ℱ P Q (k + 1) ω) ^ 2 :=
      sq_nonneg _
    have hsum_sq : (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2 ≤
        (filteredRnDeriv ℱ P Q k ω + filteredRnDeriv ℱ P Q (k + 1) ω) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsum_sq (add_nonneg hnn0 hnn1)
  have hbayes := condExp_mul_likelihoodRatioStep_ae_eq hloc hφ_sm hφ_int hφα_int
  rw [hmul_eq] at hbayes
  filter_upwards [predictableHellingerStep_ae_eq_two_mul_one_sub hloc k, hbayes] with ω h1 h2
  rw [h1, h2]

end DefinitionsAndMartingale

/-! ### 2. Countable step-kernel Hellinger representation -/

section CountableStepKernel

/-- For nonnegative families `p, q : A → ℝ` with finite sums `s₁, s₂`, the squared Hellinger
differences `(√(p a) - √(q a)) ^ 2` are summable. -/
theorem summable_sq_sqrt_sub_of_hasSum {A : Type*} {p q : A → ℝ} {s₁ s₂ : ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hq_nn : ∀ a, 0 ≤ q a) (hp : HasSum p s₁) (hq : HasSum q s₂) :
    Summable fun a ↦ (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun a ↦ ?_) (hp.summable.add hq.summable)
  have h1 : Real.sqrt (p a) ^ 2 = p a := Real.sq_sqrt (hp_nn a)
  have h2 : Real.sqrt (q a) ^ 2 = q a := Real.sq_sqrt (hq_nn a)
  have hprod : 0 ≤ Real.sqrt (p a) * Real.sqrt (q a) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma summable_sqrt_mul_of_hasSum {A : Type*} {p q : A → ℝ} {s₁ s₂ : ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hq_nn : ∀ a, 0 ≤ q a) (hp : HasSum p s₁) (hq : HasSum q s₂) :
    Summable fun a ↦ Real.sqrt (p a * q a) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun a ↦ ?_)
    ((hp.summable.add hq.summable).mul_left (1 / 2 : ℝ))
  rw [Real.sqrt_mul (hp_nn a)]
  have h1 : Real.sqrt (p a) ^ 2 = p a := Real.sq_sqrt (hp_nn a)
  have h2 : Real.sqrt (q a) ^ 2 = q a := Real.sq_sqrt (hq_nn a)
  nlinarith [sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a))]

private lemma tsum_sq_sqrt_sub_eq_two_mul_one_sub {A : Type*} {p q : A → ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hq_nn : ∀ a, 0 ≤ q a) (hp : HasSum p 1) (hq : HasSum q 1) :
    ∑' a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 = 2 * (1 - ∑' a, Real.sqrt (p a * q a)) := by
  have hsqrt := summable_sqrt_mul_of_hasSum hp_nn hq_nn hp hq
  have hpt : (fun a ↦ (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2) =
      fun a ↦ (p a + q a) - 2 * Real.sqrt (p a * q a) := by
    ext a
    rw [sub_sq, Real.sq_sqrt (hp_nn a), Real.sq_sqrt (hq_nn a), Real.sqrt_mul (hp_nn a)]
    ring
  rw [hpt, Summable.tsum_sub (hp.summable.add hq.summable) (hsqrt.mul_left 2),
    Summable.tsum_add hp.summable hq.summable, tsum_mul_left, hp.tsum_eq, hq.tsum_eq]
  ring

private lemma measurable_eval_of_countable {Ω A : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {m' : MeasurableSpace Ω} (hm : m ≤ m') {Y : Ω → A} (hY : Measurable[m'] Y)
    {f : Ω → A → ℝ} (hf : ∀ a, Measurable[m] fun ω ↦ f ω a) :
    Measurable[m'] fun ω ↦ f ω (Y ω) := by
  intro U hU
  have heq : (fun ω ↦ f ω (Y ω)) ⁻¹' U = ⋃ a : A, ((fun ω ↦ f ω a) ⁻¹' U ∩ Y ⁻¹' {a}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨Y ω, h, rfl⟩, fun ⟨a, ha, hYa⟩ ↦ hYa ▸ ha⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦
    (hm _ (hf a hU)).inter (hY (measurableSet_singleton a))

private lemma lintegral_restrict_preimage_singleton_eq {Ω A : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y : Ω → A} (hY : Measurable[m₀] Y)
    {a : A} {f : Ω → ℝ} (hf_m : Measurable[m] f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_ce : μ[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | m] =ᵐ[μ] f)
    {h : Ω → ℝ≥0∞} (hh : Measurable[m] h) :
    ∫⁻ ω in Y ⁻¹' {a}, h ω ∂μ = ∫⁻ ω, h ω * ENNReal.ofReal (f ω) ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  have hYa : MeasurableSet (Y ⁻¹' {a}) := hY (measurableSet_singleton a)
  have h1_int : Integrable ((Y ⁻¹' {a}).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hYa
  have hf_int : Integrable f μ := integrable_condExp.congr hf_ce
  have hμ_eq : (μ.restrict (Y ⁻¹' {a})).trim hm =
      (μ.trim hm).withDensity fun ω ↦ ENNReal.ofReal (f ω) := by
    refine @Measure.ext Ω m _ _ fun B hB ↦ ?_
    rw [trim_measurableSet_eq hm hB, Measure.restrict_apply (hm B hB),
      @withDensity_apply Ω m (μ.trim hm) _ B hB,
      setLIntegral_trim hm hf_m.ennreal_ofReal hB,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ fun ω ↦ hf_nn ω),
      ← integral_congr_ae (ae_restrict_of_ae hf_ce),
      setIntegral_condExp hm h1_int hB, setIntegral_indicator hYa]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact (ofReal_measureReal (μ := μ)).symm
  have hLHS : ∫⁻ ω in Y ⁻¹' {a}, h ω ∂μ = ∫⁻ ω, h ω ∂(μ.restrict (Y ⁻¹' {a})).trim hm :=
    (lintegral_trim (μ := μ.restrict (Y ⁻¹' {a})) hm hh).symm
  have hRHS : ∫⁻ ω, h ω ∂(μ.trim hm).withDensity (fun ω ↦ ENNReal.ofReal (f ω)) =
      ∫⁻ ω, h ω * ENNReal.ofReal (f ω) ∂μ := by
    rw [@lintegral_withDensity_eq_lintegral_mul₀ Ω m (μ.trim hm) _
      hf_m.ennreal_ofReal.aemeasurable _ hh.aemeasurable]
    have hcomm : (fun ω ↦ ((fun x ↦ ENNReal.ofReal (f x)) * h) ω) =
        fun ω ↦ h ω * ENNReal.ofReal (f ω) := funext fun ω ↦ mul_comm _ _
    rw [hcomm]
    exact lintegral_trim (μ := μ) hm (hh.mul hf_m.ennreal_ofReal)
  rw [hLHS, hμ_eq, hRHS]

private lemma ae_mul_eq_zero_of_step_kernel_eq_zero {Ω A : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {ℱ : Filtration ℕ m₀} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) {k : ℕ} {Y : Ω → A}
    (hY_k1 : Measurable[ℱ (k + 1)] Y) {p q : Ω → A → ℝ}
    (hp_m : ∀ a, Measurable[ℱ k] fun ω ↦ p ω a) (hq_m : ∀ a, Measurable[ℱ k] fun ω ↦ q ω a)
    (hp_nn : ∀ ω a, 0 ≤ p ω a) (hq_nn : ∀ ω a, 0 ≤ q ω a)
    (hp_le1 : ∀ ω a, p ω a ≤ 1)
    (hp_ce : ∀ a, P[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P] fun ω ↦ p ω a)
    (hq_ce : ∀ a, Q[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[Q] fun ω ↦ q ω a) :
    ∀ᵐ ω ∂Q, ∀ a : A, q ω a = 0 → filteredRnDeriv ℱ P Q k ω * p ω a = 0 := by
  let _ : MeasurableSpace Ω := m₀
  have hY : Measurable Y := hY_k1.mono (ℱ.le (k + 1)) le_rfl
  refine ae_all_iff.mpr fun a ↦ ?_
  let S₀ : Set Ω := {ω | q ω a = 0}
  have hS₀_k : MeasurableSet[ℱ k] S₀ := measurableSet_eq_fun (hq_m a) measurable_const
  have hS₀ : MeasurableSet S₀ := ℱ.le k S₀ hS₀_k
  have hYa_k1 : MeasurableSet[ℱ (k + 1)] (Y ⁻¹' {a}) := hY_k1 (measurableSet_singleton a)
  have hQ0 : Q (S₀ ∩ Y ⁻¹' {a}) = 0 := by
    have h1 := lintegral_restrict_preimage_singleton_eq (ℱ.le k) (μ := Q) hY (hq_m a)
      (fun ω ↦ hq_nn ω a) (hq_ce a) (h := S₀.indicator 1)
      ((@measurable_const ℝ≥0∞ Ω _ (ℱ k) 1).indicator hS₀_k)
    simp only [lintegral_indicator hS₀, Measure.restrict_restrict hS₀, Pi.one_apply,
      lintegral_one, Measure.restrict_apply_univ] at h1
    rw [h1]
    refine (lintegral_eq_zero_iff' (((@measurable_const ℝ≥0∞ Ω _ (ℱ k) 1).indicator hS₀_k).mono
      (ℱ.le k) le_rfl |>.mul ((hq_m a).mono (ℱ.le k) le_rfl).ennreal_ofReal).aemeasurable).mpr
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ S₀
    · have hqω : q ω a = 0 := hω
      simp [hqω]
    · simp [Set.indicator_of_notMem hω]
  have hP0 : P (S₀ ∩ Y ⁻¹' {a}) = 0 := by
    have hm_inter : MeasurableSet[ℱ (k + 1)] (S₀ ∩ Y ⁻¹' {a}) :=
      (ℱ.mono (Nat.le_succ k) S₀ hS₀_k).inter hYa_k1
    rw [← trim_measurableSet_eq (ℱ.le (k + 1)) hm_inter] at hQ0 ⊢
    exact hloc (k + 1) hQ0
  have hP_int : ∫ ω in S₀, p ω a ∂P = 0 := by
    have h1 := lintegral_restrict_preimage_singleton_eq (ℱ.le k) (μ := P) hY (hp_m a)
      (fun ω ↦ hp_nn ω a) (hp_ce a) (h := S₀.indicator 1)
      ((@measurable_const ℝ≥0∞ Ω _ (ℱ k) 1).indicator hS₀_k)
    simp only [lintegral_indicator hS₀, Measure.restrict_restrict hS₀, Pi.one_apply,
      lintegral_one, Measure.restrict_apply_univ, hP0] at h1
    have hlin0 : ∫⁻ ω in S₀, ENNReal.ofReal (p ω a) ∂P = 0 := by
      rw [← lintegral_indicator hS₀]
      convert h1.symm using 1
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ S₀ <;> simp [hω]
    have hp_int : Integrable (fun ω ↦ p ω a) P :=
      Integrable.of_bound ((hp_m a).mono (ℱ.le k) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hp_nn ω a)]; exact hp_le1 ω a)
    have hof := ofReal_integral_eq_lintegral_ofReal (hp_int.integrableOn (s := S₀))
      (ae_of_all _ fun ω ↦ hp_nn ω a)
    rw [hlin0, ENNReal.ofReal_eq_zero] at hof
    exact le_antisymm hof (setIntegral_nonneg hS₀ fun ω _ ↦ hp_nn ω a)
  have hQ_int : ∫ ω in S₀, filteredRnDeriv ℱ P Q k ω * p ω a ∂Q = 0 := by
    rw [setIntegral_filteredRnDeriv_mul (hloc k) (hp_m a).stronglyMeasurable hS₀_k, hP_int]
  have hZp_int : Integrable (fun ω ↦ filteredRnDeriv ℱ P Q k ω * p ω a) Q := by
    refine (integrable_filteredRnDeriv ℱ P Q k).mono'
      (((stronglyMeasurable_filteredRnDeriv ℱ P Q k).mul (hp_m a).stronglyMeasurable).mono
        (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (filteredRnDeriv_nonneg ℱ P Q k ω) (hp_nn ω a))]
    exact mul_le_of_le_one_right (filteredRnDeriv_nonneg ℱ P Q k ω) (hp_le1 ω a)
  exact (ae_restrict_iff' hS₀).mp ((setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun ω ↦ mul_nonneg (filteredRnDeriv_nonneg ℱ P Q k ω) (hp_nn ω a))
    hZp_int.integrableOn).mp hQ_int)

private lemma filteredRnDeriv_succ_ae_eq_step_kernel {Ω A : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {ℱ : Filtration ℕ m₀} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) {k : ℕ} {Y : Ω → A}
    (hF_eq : ℱ (k + 1) = ℱ k ⊔ MeasurableSpace.comap Y inferInstance) {p q : Ω → A → ℝ}
    (hp_m : ∀ a, Measurable[ℱ k] fun ω ↦ p ω a) (hq_m : ∀ a, Measurable[ℱ k] fun ω ↦ q ω a)
    (hp_nn : ∀ ω a, 0 ≤ p ω a) (hq_nn : ∀ ω a, 0 ≤ q ω a) (hp_le1 : ∀ ω a, p ω a ≤ 1)
    (hp_ce : ∀ a, P[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P] fun ω ↦ p ω a)
    (hq_ce : ∀ a, Q[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[Q] fun ω ↦ q ω a) :
    filteredRnDeriv ℱ P Q (k + 1) =ᵐ[Q]
      fun ω ↦ filteredRnDeriv ℱ P Q k ω * (p ω (Y ω) / q ω (Y ω)) := by
  let _ : MeasurableSpace Ω := m₀
  have hY_k1 : Measurable[ℱ (k + 1)] Y := by
    rw [hF_eq]; exact measurable_iff_comap_le.mpr le_sup_right
  have hY : Measurable Y := hY_k1.mono (ℱ.le (k + 1)) le_rfl
  have hq0_imp := ae_mul_eq_zero_of_step_kernel_eq_zero hloc hY_k1 hp_m hq_m hp_nn hq_nn hp_le1
    hp_ce hq_ce
  let Ztilde : Ω → ℝ := fun ω ↦ filteredRnDeriv ℱ P Q k ω * (p ω (Y ω) / q ω (Y ω))
  have hZtilde_nn : ∀ ω, 0 ≤ Ztilde ω := fun ω ↦
    mul_nonneg (filteredRnDeriv_nonneg ℱ P Q k ω) (div_nonneg (hp_nn ω (Y ω)) (hq_nn ω (Y ω)))
  have hZtilde_m : Measurable[ℱ (k + 1)] Ztilde :=
    ((stronglyMeasurable_filteredRnDeriv ℱ P Q k).measurable.mono (ℱ.mono (Nat.le_succ k))
      le_rfl).mul
      ((measurable_eval_of_countable (ℱ.mono (Nat.le_succ k)) hY_k1 hp_m).div
        (measurable_eval_of_countable (ℱ.mono (Nat.le_succ k)) hY_k1 hq_m))
  have hZtilde_atom : ∀ (B : Set Ω), MeasurableSet[ℱ k] B → ∀ a : A,
      ∫⁻ ω in B ∩ Y ⁻¹' {a}, ENNReal.ofReal (Ztilde ω) ∂Q = P (B ∩ Y ⁻¹' {a}) := fun B hB a ↦ by
    let g : Ω → ℝ≥0∞ := B.indicator fun ω ↦
      ENNReal.ofReal (filteredRnDeriv ℱ P Q k ω * (p ω a / q ω a))
    have hg_m : Measurable[ℱ k] g :=
      ((stronglyMeasurable_filteredRnDeriv ℱ P Q k).measurable.mul
        ((hp_m a).div (hq_m a))).ennreal_ofReal.indicator hB
    have h_on_atom : ∫⁻ ω in B ∩ Y ⁻¹' {a}, ENNReal.ofReal (Ztilde ω) ∂Q =
        ∫⁻ ω in Y ⁻¹' {a}, g ω ∂Q := by
      rw [← Measure.restrict_restrict (ℱ.le k B hB), ← lintegral_indicator (ℱ.le k B hB)]
      refine setLIntegral_congr_fun (hY (measurableSet_singleton a)) fun ω hω ↦ ?_
      have hYa : Y ω = a := hω
      by_cases hωB : ω ∈ B <;> simp [g, Ztilde, hYa, hωB]
    rw [h_on_atom, lintegral_restrict_preimage_singleton_eq (ℱ.le k) (μ := Q) hY (hq_m a)
      (fun ω ↦ hq_nn ω a) (hq_ce a) hg_m]
    have hae_mul : (fun ω ↦ g ω * ENNReal.ofReal (q ω a)) =ᵐ[Q]
        fun ω ↦ ENNReal.ofReal (filteredRnDeriv ℱ P Q k ω) *
          (B.indicator (fun ω' ↦ ENNReal.ofReal (p ω' a)) ω) := by
      filter_upwards [hq0_imp] with ω hω
      by_cases hωB : ω ∈ B
      · simp only [g, Set.indicator_of_mem hωB]
        rw [← ENNReal.ofReal_mul (mul_nonneg (filteredRnDeriv_nonneg ℱ P Q k ω)
          (div_nonneg (hp_nn ω a) (hq_nn ω a))),
          ← ENNReal.ofReal_mul (filteredRnDeriv_nonneg ℱ P Q k ω)]
        congr 1
        by_cases hqa : q ω a = 0
        · rw [hqa, mul_zero, hω a hqa]
        · rw [mul_assoc, div_mul_cancel₀ _ hqa]
      · simp only [g, Set.indicator_of_notMem hωB, zero_mul, mul_zero]
    rw [lintegral_congr_ae hae_mul,
      lintegral_filteredRnDeriv_mul (hloc k) ((hp_m a).ennreal_ofReal.indicator hB)]
    have hP_atom := lintegral_restrict_preimage_singleton_eq (ℱ.le k) (μ := P) hY (hp_m a)
      (fun ω ↦ hp_nn ω a) (hp_ce a) (h := B.indicator 1)
      ((@measurable_const ℝ≥0∞ Ω _ (ℱ k) 1).indicator hB)
    simp only [lintegral_indicator (ℱ.le k B hB), Measure.restrict_restrict (ℱ.le k B hB),
      Pi.one_apply, lintegral_one, Measure.restrict_apply_univ] at hP_atom
    rw [hP_atom]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hωB : ω ∈ B <;> simp [hωB]
  have hZtilde_rect : ∀ (B : Set Ω), MeasurableSet[ℱ k] B → ∀ (S : Set A), MeasurableSet S →
      ∫⁻ ω in B ∩ Y ⁻¹' S, ENNReal.ofReal (Ztilde ω) ∂Q = P (B ∩ Y ⁻¹' S) := fun B hB S _ ↦ by
    have hdecomp : B ∩ Y ⁻¹' S = ⋃ a : S, (B ∩ Y ⁻¹' {(a : A)}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff,
        Subtype.exists]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Y ω, h2, h1, rfl⟩, fun ⟨a, haS, h1, h2⟩ ↦ ⟨h1, h2 ▸ haS⟩⟩
    have hdisj : Pairwise fun a b : S ↦ Disjoint (B ∩ Y ⁻¹' {(a : A)}) (B ∩ Y ⁻¹' {(b : A)}) :=
      fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (Subtype.ext (ha.2.symm.trans hb.2))
    have hmeas : ∀ a : S, MeasurableSet (B ∩ Y ⁻¹' {(a : A)}) := fun a ↦
      (ℱ.le k B hB).inter (hY (measurableSet_singleton (a : A)))
    rw [hdecomp, lintegral_iUnion hmeas hdisj, measure_iUnion hdisj hmeas]
    exact tsum_congr fun a ↦ hZtilde_atom B hB a
  have hwd_eq : @Measure.withDensity Ω (ℱ (k + 1)) (Q.trim (ℱ.le (k + 1)))
      (fun ω ↦ ENNReal.ofReal (Ztilde ω)) = P.trim (ℱ.le (k + 1)) := by
    let C : Set (Set Ω) :=
      {E | ∃ B S, MeasurableSet[ℱ k] B ∧ MeasurableSet S ∧ E = B ∩ Y ⁻¹' S}
    have hgen : ℱ (k + 1) = MeasurableSpace.generateFrom C := by
      rw [hF_eq]
      apply le_antisymm
      · refine sup_le (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
            ⟨B, Set.univ, hB, MeasurableSet.univ, by simp⟩)
          (fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, S, MeasurableSet.univ, hS, by simp⟩)
      · refine MeasurableSpace.generateFrom_le fun _ ⟨B, S, hB, hS, hEq⟩ ↦ hEq ▸ ?_
        exact ((le_sup_left : ℱ k ≤ _) B hB).inter
          ((le_sup_right : MeasurableSpace.comap Y inferInstance ≤ _) _ ⟨S, hS, rfl⟩)
    have hpi : IsPiSystem C := by
      rintro _ ⟨B₁, S₁, hB₁, hS₁, rfl⟩ _ ⟨B₂, S₂, hB₂, hS₂, rfl⟩ _
      exact ⟨B₁ ∩ B₂, S₁ ∩ S₂, hB₁.inter hB₂, hS₁.inter hS₂, by ext ω; simp; tauto⟩
    have hwd_fin : @IsFiniteMeasure Ω (ℱ (k + 1))
        (@Measure.withDensity Ω (ℱ (k + 1)) (Q.trim (ℱ.le (k + 1)))
          fun ω ↦ ENNReal.ofReal (Ztilde ω)) := by
      refine @IsFiniteMeasure.mk Ω (ℱ (k + 1)) _ ?_
      rw [@withDensity_apply Ω (ℱ (k + 1)) (Q.trim (ℱ.le (k + 1))) _ Set.univ MeasurableSet.univ,
        setLIntegral_trim (ℱ.le (k + 1)) hZtilde_m.ennreal_ofReal MeasurableSet.univ]
      have huniv := hZtilde_rect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
      simp only [Set.preimage_univ, Set.inter_univ] at huniv
      rw [huniv]
      exact measure_lt_top P Set.univ
    refine @ext_of_generate_finite Ω (ℱ (k + 1)) _ _ C hgen hpi hwd_fin ?_ ?_
    · rintro _ ⟨B, S, hB, hS, rfl⟩
      have hBS_k1 : MeasurableSet[ℱ (k + 1)] (B ∩ Y ⁻¹' S) :=
        (ℱ.mono (Nat.le_succ k) B hB).inter (hY_k1 hS)
      rw [@withDensity_apply Ω (ℱ (k + 1)) (Q.trim (ℱ.le (k + 1))) _ _ hBS_k1,
        setLIntegral_trim (ℱ.le (k + 1)) hZtilde_m.ennreal_ofReal hBS_k1,
        trim_measurableSet_eq (ℱ.le (k + 1)) hBS_k1]
      exact hZtilde_rect B hB S hS
    · rw [@withDensity_apply Ω (ℱ (k + 1)) (Q.trim (ℱ.le (k + 1))) _ Set.univ MeasurableSet.univ,
        setLIntegral_trim (ℱ.le (k + 1)) hZtilde_m.ennreal_ofReal MeasurableSet.univ,
        trim_measurableSet_eq (ℱ.le (k + 1)) MeasurableSet.univ]
      have huniv := hZtilde_rect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
      simpa only [Set.preimage_univ, Set.inter_univ] using huniv
  have hQt : IsFiniteMeasure (Q.trim (ℱ.le (k + 1))) := isFiniteMeasure_trim (ℱ.le (k + 1))
  have hrn := @Measure.rnDeriv_withDensity Ω (ℱ (k + 1)) (Q.trim (ℱ.le (k + 1))) _
    (fun ω ↦ ENNReal.ofReal (Ztilde ω)) hZtilde_m.ennreal_ofReal
  rw [hwd_eq] at hrn
  have htrim_ae : filteredRnDeriv ℱ P Q (k + 1) =ᵐ[Q.trim (ℱ.le (k + 1))] Ztilde := by
    filter_upwards [hrn] with ω hω
    rw [filteredRnDeriv_apply, hω, ENNReal.toReal_ofReal (hZtilde_nn ω)]
  exact ae_eq_of_ae_eq_trim htrim_ae

/-- **Countable step-kernel Hellinger formula**: if `ℱ (k + 1) = ℱ k ⊔ comap Y _`, where `Y` takes
values in a countable measurable space `A` with measurable singletons, and `p, q : Ω → A → ℝ` are
`ℱ k`-measurable conditional probability kernels for `Y` under `P` and `Q`, then
`predictableHellingerStep ℱ P Q k` equals `∑' a, (√(p ω a) - √(q ω a)) ^ 2` `P`-almost
everywhere. -/
theorem predictableHellingerStep_ae_eq_tsum_sq_sqrt {Ω A : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {ℱ : Filtration ℕ m₀} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    {k : ℕ} {Y : Ω → A}
    (hF_eq : ℱ (k + 1) = ℱ k ⊔ MeasurableSpace.comap Y inferInstance)
    {p q : Ω → A → ℝ}
    (hp_m : ∀ a, Measurable[ℱ k] fun ω ↦ p ω a)
    (hq_m : ∀ a, Measurable[ℱ k] fun ω ↦ q ω a)
    (hp_nn : ∀ ω a, 0 ≤ p ω a) (hq_nn : ∀ ω a, 0 ≤ q ω a)
    (hp_sum : ∀ ω, HasSum (p ω) 1) (hq_sum : ∀ ω, HasSum (q ω) 1)
    (hp_ce : ∀ a, P[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P] fun ω ↦ p ω a)
    (hq_ce : ∀ a, Q[(Y ⁻¹' {a}).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[Q] fun ω ↦ q ω a) :
    predictableHellingerStep ℱ P Q k =ᵐ[P]
      fun ω ↦ ∑' a : A, (Real.sqrt (p ω a) - Real.sqrt (q ω a)) ^ 2 := by
  let _ : MeasurableSpace Ω := m₀
  have hY_k1 : Measurable[ℱ (k + 1)] Y := by
    rw [hF_eq]; exact measurable_iff_comap_le.mpr le_sup_right
  have hY : Measurable Y := hY_k1.mono (ℱ.le (k + 1)) le_rfl
  have hp_le1 : ∀ ω a, p ω a ≤ 1 := fun ω a ↦ by
    rw [← (hp_sum ω).tsum_eq]
    exact (hp_sum ω).summable.le_tsum a fun b _ ↦ hp_nn ω b
  have hZ1_ae := filteredRnDeriv_succ_ae_eq_step_kernel hloc hF_eq hp_m hq_m hp_nn hq_nn hp_le1
    hp_ce hq_ce
  let Spos : Set Ω := {ω | 0 < filteredRnDeriv ℱ P Q k ω}
  have hSpos_k : MeasurableSet[ℱ k] Spos :=
    measurableSet_lt measurable_const (stronglyMeasurable_filteredRnDeriv ℱ P Q k).measurable
  let H : Ω → ℝ := fun ω ↦ ∑' a : A, Real.sqrt (p ω a * q ω a)
  have hH_m : Measurable[ℱ k] H := by
    let _ : MeasurableSpace Ω := ℱ k
    exact Measurable.tsum fun a ↦ ((hp_m a).mul (hq_m a)).sqrt
  have hH_nn : ∀ ω, 0 ≤ H ω := fun ω ↦ tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hH_le1 : ∀ ω, H ω ≤ 1 := fun ω ↦ by
    have hsum_pq := (hp_sum ω).summable.add (hq_sum ω).summable
    have h1 : H ω ≤ ∑' a : A, (1 / 2 : ℝ) * (p ω a + q ω a) :=
      Summable.tsum_le_tsum (fun a ↦ by
        rw [Real.sqrt_mul (hp_nn ω a)]
        nlinarith [sq_nonneg (Real.sqrt (p ω a) - Real.sqrt (q ω a)),
          Real.sq_sqrt (hp_nn ω a), Real.sq_sqrt (hq_nn ω a)])
        (summable_sqrt_mul_of_hasSum (hp_nn ω) (hq_nn ω) (hp_sum ω) (hq_sum ω))
        (hsum_pq.mul_left (1 / 2 : ℝ))
    rw [tsum_mul_left, Summable.tsum_add (hp_sum ω).summable (hq_sum ω).summable,
      (hp_sum ω).tsum_eq, (hq_sum ω).tsum_eq] at h1
    linarith
  have hce_sqrt : Q[fun ω ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω) | ℱ k] =ᵐ[Q]
      Spos.indicator H := by
    have hSH_int : Integrable (Spos.indicator H) Q :=
      (Integrable.of_bound (hH_m.mono (ℱ.le k) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hH_nn ω)]; exact hH_le1 ω)).indicator
        (ℱ.le k Spos hSpos_k)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k)
      (integrable_sqrt_likelihoodRatioStep hloc k)
      (fun _ _ _ ↦ hSH_int.integrableOn) (fun B hB _ ↦ ?_)
      (hH_m.stronglyMeasurable.indicator hSpos_k).aestronglyMeasurable).symm
    have hLHS_nn : 0 ≤ ∫ ω in B, Spos.indicator H ω ∂Q :=
      setIntegral_nonneg (ℱ.le k B hB) fun ω _ ↦ by
        by_cases hω : ω ∈ Spos <;> simp [hω, hH_nn ω]
    have hRHS_nn : 0 ≤ ∫ ω in B, Real.sqrt (likelihoodRatioStep ℱ P Q k ω) ∂Q :=
      setIntegral_nonneg (ℱ.le k B hB) fun _ _ ↦ Real.sqrt_nonneg _
    refine (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hSH_int.integrableOn
        (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ Spos <;> simp [hω, hH_nn ω]),
      ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_likelihoodRatioStep hloc k).integrableOn
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
    have hae_sqrt : ∀ᵐ ω ∂Q,
        ENNReal.ofReal (Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) =
          Spos.indicator (fun ω' ↦ ENNReal.ofReal (Real.sqrt (p ω' (Y ω') / q ω' (Y ω')))) ω := by
      filter_upwards [hZ1_ae] with ω hω
      rw [likelihoodRatioStep_apply, hω]
      by_cases hpos : 0 < filteredRnDeriv ℱ P Q k ω
      · have hmem : ω ∈ Spos := hpos
        rw [Set.indicator_of_mem hmem, mul_div_cancel_left₀ _ hpos.ne']
      · have hnot : ω ∉ Spos := hpos
        have hz : filteredRnDeriv ℱ P Q k ω = 0 :=
          le_antisymm (not_lt.mp hpos) (filteredRnDeriv_nonneg ℱ P Q k ω)
        rw [Set.indicator_of_notMem hnot, hz, div_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae (ae_restrict_of_ae hae_sqrt)]
    have hBS_k : MeasurableSet[ℱ k] (B ∩ Spos) := hB.inter hSpos_k
    have hdecomp_BS : B ∩ Spos = ⋃ a : A, ((B ∩ Spos) ∩ Y ⁻¹' {a}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨Y ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hdisj_BS : Pairwise fun a b : A ↦
        Disjoint ((B ∩ Spos) ∩ Y ⁻¹' {a}) ((B ∩ Spos) ∩ Y ⁻¹' {b}) :=
      fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.2.symm.trans hb.2)
    have hmeas_BS : ∀ a : A, MeasurableSet ((B ∩ Spos) ∩ Y ⁻¹' {a}) := fun a ↦
      (ℱ.le k _ hBS_k).inter (hY (measurableSet_singleton a))
    have hRHS_eq : ∫⁻ ω in B,
          Spos.indicator (fun ω' ↦ ENNReal.ofReal (Real.sqrt (p ω' (Y ω') / q ω' (Y ω')))) ω ∂Q =
        ∫⁻ ω in B ∩ Spos, ENNReal.ofReal (Real.sqrt (p ω (Y ω) / q ω (Y ω))) ∂Q := by
      rw [lintegral_indicator (ℱ.le k Spos hSpos_k),
        Measure.restrict_restrict (ℱ.le k Spos hSpos_k), Set.inter_comm]
    rw [hRHS_eq, hdecomp_BS, lintegral_iUnion hmeas_BS hdisj_BS]
    have hterm : ∀ a : A,
        ∫⁻ ω in (B ∩ Spos) ∩ Y ⁻¹' {a},
            ENNReal.ofReal (Real.sqrt (p ω (Y ω) / q ω (Y ω))) ∂Q =
          ∫⁻ ω in B ∩ Spos, ENNReal.ofReal (Real.sqrt (p ω a * q ω a)) ∂Q := fun a ↦ by
      let u : Ω → ℝ≥0∞ := (B ∩ Spos).indicator fun ω ↦ ENNReal.ofReal (Real.sqrt (p ω a / q ω a))
      have hu_m : Measurable[ℱ k] u :=
        ((hp_m a).div (hq_m a)).sqrt.ennreal_ofReal.indicator hBS_k
      have h1 : ∫⁻ ω in (B ∩ Spos) ∩ Y ⁻¹' {a},
            ENNReal.ofReal (Real.sqrt (p ω (Y ω) / q ω (Y ω))) ∂Q =
          ∫⁻ ω in Y ⁻¹' {a}, u ω ∂Q := by
        rw [← Measure.restrict_restrict (ℱ.le k _ hBS_k), ← lintegral_indicator (ℱ.le k _ hBS_k)]
        refine setLIntegral_congr_fun (hY (measurableSet_singleton a)) fun ω hω ↦ ?_
        have hYa : Y ω = a := hω
        by_cases hmem : ω ∈ B ∩ Spos <;> simp [u, hYa, hmem]
      rw [h1, lintegral_restrict_preimage_singleton_eq (ℱ.le k) (μ := Q) hY (hq_m a)
        (fun ω ↦ hq_nn ω a) (hq_ce a) hu_m, ← lintegral_indicator (ℱ.le k _ hBS_k)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hmem : ω ∈ B ∩ Spos
      · simp only [u, Set.indicator_of_mem hmem]
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        by_cases hqa : q ω a = 0
        · simp [hqa]
        · have hqpos : 0 < q ω a := lt_of_le_of_ne (hq_nn ω a) (Ne.symm hqa)
          rw [Real.sqrt_div (hp_nn ω a), Real.sqrt_mul (hp_nn ω a), div_mul_eq_mul_div,
            div_eq_iff (Real.sqrt_pos.mpr hqpos).ne', mul_assoc, Real.mul_self_sqrt hqpos.le]
      · simp [u, Set.indicator_of_notMem hmem]
    simp_rw [hterm]
    rw [← lintegral_tsum (f := fun a ω ↦ ENNReal.ofReal (Real.sqrt (p ω a * q ω a))) fun a ↦
      (((hp_m a).mul (hq_m a)).sqrt.ennreal_ofReal.mono (ℱ.le k) le_rfl).aemeasurable]
    have hLHS_eq : ∫⁻ ω in B, ENNReal.ofReal (Spos.indicator H ω) ∂Q =
        ∫⁻ ω in B ∩ Spos, ENNReal.ofReal (H ω) ∂Q := by
      have hind : (fun ω ↦ ENNReal.ofReal (Spos.indicator H ω)) =
          Spos.indicator fun ω ↦ ENNReal.ofReal (H ω) := by
        ext ω; by_cases hω : ω ∈ Spos <;> simp [hω]
      rw [hind, lintegral_indicator (ℱ.le k Spos hSpos_k),
        Measure.restrict_restrict (ℱ.le k Spos hSpos_k), Set.inter_comm]
    rw [hLHS_eq]
    refine setLIntegral_congr_fun (ℱ.le k _ hBS_k) fun ω _ ↦ ?_
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
      (summable_sqrt_mul_of_hasSum (hp_nn ω) (hq_nn ω) (hp_sum ω) (hq_sum ω))
  have hce_sqrt_P : Q[fun ω ↦ Real.sqrt (likelihoodRatioStep ℱ P Q k ω) | ℱ k] =ᵐ[P]
      Spos.indicator H :=
    ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_eq_fun stronglyMeasurable_condExp.measurable (hH_m.indicator hSpos_k))
      hce_sqrt
  filter_upwards [predictableHellingerStep_ae_eq_two_mul_one_sub hloc k, hce_sqrt_P,
    ae_pos_filteredRnDeriv (hloc k)] with ω hd hce hpos
  have hmem : ω ∈ Spos := hpos
  rw [hd, hce, Set.indicator_of_mem hmem]
  exact (tsum_sq_sqrt_sub_eq_two_mul_one_sub (hp_nn ω) (hq_nn ω) (hp_sum ω) (hq_sum ω)).symm

end CountableStepKernel

end ProbabilityTheory
