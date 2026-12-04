module

public import PaperLib.Probability.Coupling.InhomogeneousChain
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Strict and Weak Hesitant Adaptive Search, Quantile Lower Bounds, and Hitting Expectations

This module formalizes general Hesitant Adaptive Search (HAS) with an arbitrary Borel probability
sampling distribution `ρ : Measure ℝ` and measurable bettering probability `b : ℝ → ℝ` (Bulger and
Wood 1998; Zabinsky 1995), covering both the strict improving-set version (`f(x) < y`,
`strictHasStepKernel`) and the weak improving-set version (`f(x) ≤ y`, `weakHasStepKernel`):

1. **Conditional lower-level measures and HAS transition kernels**:
   `strictCondMeasure`, `weakCondMeasure`, `strictHasJumpKernel`, `weakHasJumpKernel`,
   `strictHasStepKernel`, `weakHasStepKernel`, `strictHasChainMeasure`, and
   `weakHasChainMeasure`, together with probability-measure and almost-sure antitone path
   properties.
2. **General Borel quantile lower bound**:
   `le_measureReal_setOf_measureReal_Iio_lt`: for any Borel probability measure `ρ` on `ℝ` and any
   `t ∈ [0, 1]`, `t ≤ ρ.real {w | ρ.real (Iio w) < t}` without continuity or atomlessness
   hypotheses.
3. **Tonelli logarithmic hitting-time bound for strict HAS**:
   using `Kernel.meanSetHittingTime_le_of_superharmonic`,
   `Kernel.lintegral_hittingAfter_markovChainLaw_eq`, and a `ℝ≥0∞`-valued Tonelli integral on
   `Set.Ioc p₀ m`, we prove `one_add_lintegral_firstBelowTime_strictHasChainMeasure_le` and
   `one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le`:
   `1 + 𝔼[τ_{y₀}] ≤ 1 + (1 / B) * Real.log (1 / p₀)` whenever `0 < p₀ ≤ ρ.real (Iic y₀)` and
   `B ≤ b y` for `y > y₀` (`0 < B ≤ 1`).
4. **Finite-domain harmonic bounds (strict and weak)** and **inhomogeneous comparison bridges**:
   `one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le_finite_card`
   (`1 + 𝔼[τ_{y₀}] < 2 + (1 / B) * Real.log M` for a uniform finite domain of size `M`),
   `one_add_toReal_lintegral_firstBelowTime_weakHasChainMeasure_le_harmonic`
   (`1 + 𝔼[τ_{y₀}] < 1 + 1 / B + (1 / B) * Real.log M` on `M` distinct values), and
   `isStochasticallyDominated_inhomogeneousChain_markovChainLaw` (comparing any inhomogeneous chain
   against a homogeneous `markovChainLaw`), plus concrete non-vacuity and sharpness witnesses.

## Main declarations (in `PaperLib.ProbabilityTheory`)

* `strictCondMeasure`, `weakCondMeasure`, `strictHasJumpKernel`, `weakHasJumpKernel`,
  `strictHasStepKernel`, `weakHasStepKernel`, `strictHasChainMeasure`, `weakHasChainMeasure`.
* `ae_antitone_strictHasChainMeasure`, `ae_antitone_weakHasChainMeasure`.
* `le_measureReal_setOf_measureReal_Iio_lt`.
* `meanSetHittingTime_strictHasStepKernel_le`,
  `one_add_lintegral_firstBelowTime_strictHasChainMeasure_le`,
  `one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le`,
  `one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le_finite_card`,
  `one_add_toReal_lintegral_firstBelowTime_weakHasChainMeasure_le_harmonic`.
* `isStochasticallyDominated_inhomogeneousChain_markovChainLaw`,
  `isStochasticallyDominated_inhomogeneousChain_markovChainLaw_right`.
* `exists_strictHas_dirac_finite_hitting_lt`, `exists_weakHas_hitting_ge_strictHas`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Conditional Lower Measures and General HAS Transition Kernels -/

section KernelsAndChains

private lemma clamp_nonneg (t : ℝ) : 0 ≤ max (0 : ℝ) (min 1 t) := le_max_left _ _

private lemma clamp_le_one (t : ℝ) : max (0 : ℝ) (min 1 t) ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma le_clamp_of_le {B t : ℝ} (hB1 : B ≤ 1) (hBt : B ≤ t) :
    B ≤ max (0 : ℝ) (min 1 t) :=
  le_max_of_le_right (le_min hB1 hBt)

private lemma measurable_clamp : Measurable (fun t : ℝ ↦ max (0 : ℝ) (min 1 t)) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- Normalized restriction of `ρ : Measure ℝ` to the strict lower ray `Set.Iio y = (-∞, y)`. -/
def strictCondMeasure (ρ : Measure ℝ) (y : ℝ) : Measure ℝ :=
  ρ[|Set.Iio y]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictCondMeasure`. -/
theorem strictCondMeasure_def (ρ : Measure ℝ) (y : ℝ) :
    strictCondMeasure ρ y = ρ[|Set.Iio y] := (rfl)

/-- Normalized restriction of `ρ : Measure ℝ` to the weak lower ray `Set.Iic y = (-∞, y]`. -/
def weakCondMeasure (ρ : Measure ℝ) (y : ℝ) : Measure ℝ :=
  ρ[|Set.Iic y]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weakCondMeasure`. -/
theorem weakCondMeasure_def (ρ : Measure ℝ) (y : ℝ) :
    weakCondMeasure ρ y = ρ[|Set.Iic y] := (rfl)

/-- `PaperLib.ProbabilityTheory.strictCondMeasure ρ y` is a probability measure whenever `ρ` is a
probability measure and `0 < ρ.real (Set.Iio y)`. -/
theorem isProbabilityMeasure_strictCondMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {y : ℝ}
    (hy : 0 < ρ.real (Set.Iio y)) : IsProbabilityMeasure (strictCondMeasure ρ y) := by
  rw [strictCondMeasure_def]
  have hpos : ρ (Set.Iio y) ≠ 0 := by
    intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hy; exact hy.false
  exact cond_isProbabilityMeasure hpos

/-- `PaperLib.ProbabilityTheory.weakCondMeasure ρ y` is a probability measure whenever `ρ` is a
probability measure and `0 < ρ.real (Set.Iic y)`. -/
theorem isProbabilityMeasure_weakCondMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {y : ℝ}
    (hy : 0 < ρ.real (Set.Iic y)) : IsProbabilityMeasure (weakCondMeasure ρ y) := by
  rw [weakCondMeasure_def]
  have hpos : ρ (Set.Iic y) ≠ 0 := by
    intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hy; exact hy.false
  exact cond_isProbabilityMeasure hpos

private lemma measurable_measure_inter_Iio (ρ : Measure ℝ) [IsFiniteMeasure ρ] {s : Set ℝ}
    (hs : MeasurableSet s) : Measurable fun y : ℝ ↦ ρ (Set.Iio y ∩ s) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 ∧ p.2 ∈ s} :=
    (measurableSet_lt measurable_snd measurable_fst).inter (hs.preimage measurable_snd)
  rw [show (fun y : ℝ ↦ ρ (Set.Iio y ∩ s)) = fun y ↦
      ∫⁻ z, ({p : ℝ × ℝ | p.2 < p.1 ∧ p.2 ∈ s}).indicator 1 (y, z) ∂ρ from funext fun y ↦ by
    rw [show (fun z ↦ ({p : ℝ × ℝ | p.2 < p.1 ∧ p.2 ∈ s}).indicator
        (1 : ℝ × ℝ → ℝ≥0∞) (y, z)) = (Set.Iio y ∩ s).indicator 1 from by
        ext z; by_cases hz : z < y ∧ z ∈ s <;> simp [hz],
      lintegral_indicator_one (measurableSet_Iio.inter hs)]]
  exact (measurable_one.indicator hS).lintegral_prod_right'

private lemma measurable_measure_inter_Iic (ρ : Measure ℝ) [IsFiniteMeasure ρ] {s : Set ℝ}
    (hs : MeasurableSet s) : Measurable fun y : ℝ ↦ ρ (Set.Iic y ∩ s) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ∈ s} :=
    (measurableSet_le measurable_snd measurable_fst).inter (hs.preimage measurable_snd)
  rw [show (fun y : ℝ ↦ ρ (Set.Iic y ∩ s)) = fun y ↦
      ∫⁻ z, ({p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ∈ s}).indicator 1 (y, z) ∂ρ from funext fun y ↦ by
    rw [show (fun z ↦ ({p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ∈ s}).indicator
        (1 : ℝ × ℝ → ℝ≥0∞) (y, z)) = (Set.Iic y ∩ s).indicator 1 from by
        ext z; by_cases hz : z ≤ y ∧ z ∈ s <;> simp [hz],
      lintegral_indicator_one (measurableSet_Iic.inter hs)]]
  exact (measurable_one.indicator hS).lintegral_prod_right'

/-- Strict improving-set jump kernel for HAS: at `y`, equals `strictCondMeasure ρ y` when `ρ` is a
probability measure and `0 < ρ.real (Set.Iio y)`, and falls back to `Measure.dirac y` otherwise so
that it is unconditionally a Markov kernel. -/
def strictHasJumpKernel (ρ : Measure ℝ) : Kernel ℝ ℝ where
  toFun y := by
    classical exact if IsProbabilityMeasure ρ ∧ 0 < ρ.real (Set.Iio y) then
      strictCondMeasure ρ y
    else Measure.dirac y
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    by_cases hρ : IsProbabilityMeasure ρ
    · have hnum := measurable_measure_inter_Iio ρ hs
      have hden : Measurable fun y : ℝ ↦ ρ (Set.Iio y) := by
        simpa using measurable_measure_inter_Iio ρ MeasurableSet.univ
      have hcond : Measurable fun y : ℝ ↦ strictCondMeasure ρ y s := by
        rw [show (fun y : ℝ ↦ strictCondMeasure ρ y s) = fun y ↦
            (ρ (Set.Iio y))⁻¹ * ρ (Set.Iio y ∩ s) from funext fun y ↦ by
          rw [strictCondMeasure_def, ProbabilityTheory.cond_apply measurableSet_Iio]]
        exact hden.inv.mul hnum
      simp_rw [apply_ite (fun m : Measure ℝ ↦ m s), hρ, true_and]
      exact Measurable.ite
        (measurableSet_lt measurable_const (ENNReal.measurable_toReal.comp hden))
        hcond ((Kernel.id).measurable_coe hs)
    · simp_rw [apply_ite (fun m : Measure ℝ ↦ m s), hρ, false_and, ite_false]
      exact (Kernel.id).measurable_coe hs

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictHasJumpKernel`. -/
theorem strictHasJumpKernel_def (ρ : Measure ℝ) (y : ℝ) :
    strictHasJumpKernel ρ y =
      (by classical exact if IsProbabilityMeasure ρ ∧ 0 < ρ.real (Set.Iio y) then
        strictCondMeasure ρ y else Measure.dirac y) := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.strictHasJumpKernel` on the active domain.
-/
@[simp, grind =]
theorem strictHasJumpKernel_apply (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {y : ℝ}
    (hy : 0 < ρ.real (Set.Iio y)) :
    strictHasJumpKernel ρ y = strictCondMeasure ρ y := by
  classical rw [strictHasJumpKernel_def]; exact ite_eq_left ⟨‹_›, hy⟩

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.strictHasJumpKernel` outside the active
domain. -/
theorem strictHasJumpKernel_apply_of_not (ρ : Measure ℝ) {y : ℝ}
    (h : ¬ (IsProbabilityMeasure ρ ∧ 0 < ρ.real (Set.Iio y))) :
    strictHasJumpKernel ρ y = Measure.dirac y := by
  classical rw [strictHasJumpKernel_def]; exact ite_eq_right h

/-- `PaperLib.ProbabilityTheory.strictHasJumpKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelStrictHasJumpKernel (ρ : Measure ℝ) :
    IsMarkovKernel (strictHasJumpKernel ρ) := by
  refine ⟨fun y ↦ ?_⟩
  classical rw [strictHasJumpKernel_def]; split_ifs with h
  · exact @isProbabilityMeasure_strictCondMeasure ρ h.1 y h.2
  · infer_instance

/-- Weak improving-set jump kernel for HAS: at `y`, equals `weakCondMeasure ρ y` when `ρ` is a
probability measure and `0 < ρ.real (Set.Iic y)`, and falls back to `Measure.dirac y` otherwise. -/
def weakHasJumpKernel (ρ : Measure ℝ) : Kernel ℝ ℝ where
  toFun y := by
    classical exact if IsProbabilityMeasure ρ ∧ 0 < ρ.real (Set.Iic y) then
      weakCondMeasure ρ y
    else Measure.dirac y
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    by_cases hρ : IsProbabilityMeasure ρ
    · have hnum := measurable_measure_inter_Iic ρ hs
      have hden : Measurable fun y : ℝ ↦ ρ (Set.Iic y) := by
        simpa using measurable_measure_inter_Iic ρ MeasurableSet.univ
      have hcond : Measurable fun y : ℝ ↦ weakCondMeasure ρ y s := by
        rw [show (fun y : ℝ ↦ weakCondMeasure ρ y s) = fun y ↦
            (ρ (Set.Iic y))⁻¹ * ρ (Set.Iic y ∩ s) from funext fun y ↦ by
          rw [weakCondMeasure_def, ProbabilityTheory.cond_apply measurableSet_Iic]]
        exact hden.inv.mul hnum
      simp_rw [apply_ite (fun m : Measure ℝ ↦ m s), hρ, true_and]
      exact Measurable.ite
        (measurableSet_lt measurable_const (ENNReal.measurable_toReal.comp hden))
        hcond ((Kernel.id).measurable_coe hs)
    · simp_rw [apply_ite (fun m : Measure ℝ ↦ m s), hρ, false_and, ite_false]
      exact (Kernel.id).measurable_coe hs

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weakHasJumpKernel`. -/
theorem weakHasJumpKernel_def (ρ : Measure ℝ) (y : ℝ) :
    weakHasJumpKernel ρ y =
      (by classical exact if IsProbabilityMeasure ρ ∧ 0 < ρ.real (Set.Iic y) then
        weakCondMeasure ρ y else Measure.dirac y) := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.weakHasJumpKernel` on the active domain. -/
@[simp, grind =]
theorem weakHasJumpKernel_apply (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {y : ℝ}
    (hy : 0 < ρ.real (Set.Iic y)) :
    weakHasJumpKernel ρ y = weakCondMeasure ρ y := by
  classical rw [weakHasJumpKernel_def]; exact ite_eq_left ⟨‹_›, hy⟩

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.weakHasJumpKernel` outside the active
domain. -/
theorem weakHasJumpKernel_apply_of_not (ρ : Measure ℝ) {y : ℝ}
    (h : ¬ (IsProbabilityMeasure ρ ∧ 0 < ρ.real (Set.Iic y))) :
    weakHasJumpKernel ρ y = Measure.dirac y := by
  classical rw [weakHasJumpKernel_def]; exact ite_eq_right h

/-- `PaperLib.ProbabilityTheory.weakHasJumpKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelWeakHasJumpKernel (ρ : Measure ℝ) :
    IsMarkovKernel (weakHasJumpKernel ρ) := by
  refine ⟨fun y ↦ ?_⟩
  classical rw [weakHasJumpKernel_def]; split_ifs with h
  · exact @isProbabilityMeasure_weakCondMeasure ρ h.1 y h.2
  · infer_instance

/-- One-step transition kernel for strict HAS with sampling distribution `ρ` and measurable
bettering probability `b : ℝ → ℝ` (clamped to `[0, 1]`). -/
def strictHasStepKernel (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) : Kernel ℝ ℝ where
  toFun y :=
    ENNReal.ofReal (1 - max (0 : ℝ) (min 1 (b y))) • Measure.dirac y +
      ENNReal.ofReal (max (0 : ℝ) (min 1 (b y))) • strictHasJumpKernel ρ y
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hc : Measurable (fun y ↦ max (0 : ℝ) (min 1 (b y))) := measurable_clamp.comp hb
    simp_rw [add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hc)).mul
      ((Kernel.id).measurable_coe hs)).add
      ((ENNReal.measurable_ofReal.comp hc).mul ((strictHasJumpKernel ρ).measurable_coe hs))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictHasStepKernel`. -/
@[simp, grind =]
theorem strictHasStepKernel_apply (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) (y : ℝ) :
    strictHasStepKernel ρ hb y =
      ENNReal.ofReal (1 - max (0 : ℝ) (min 1 (b y))) • Measure.dirac y +
        ENNReal.ofReal (max (0 : ℝ) (min 1 (b y))) • strictHasJumpKernel ρ y := (rfl)

/-- `PaperLib.ProbabilityTheory.strictHasStepKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelStrictHasStepKernel (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) :
    IsMarkovKernel (strictHasStepKernel ρ hb) := ⟨fun y ↦ ⟨by
  rw [strictHasStepKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (clamp_le_one (b y))) (clamp_nonneg (b y)),
    sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- One-step transition kernel for weak HAS with sampling distribution `ρ` and measurable
bettering probability `b : ℝ → ℝ` (clamped to `[0, 1]`). -/
def weakHasStepKernel (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) : Kernel ℝ ℝ where
  toFun y :=
    ENNReal.ofReal (1 - max (0 : ℝ) (min 1 (b y))) • Measure.dirac y +
      ENNReal.ofReal (max (0 : ℝ) (min 1 (b y))) • weakHasJumpKernel ρ y
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hc : Measurable (fun y ↦ max (0 : ℝ) (min 1 (b y))) := measurable_clamp.comp hb
    simp_rw [add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hc)).mul
      ((Kernel.id).measurable_coe hs)).add
      ((ENNReal.measurable_ofReal.comp hc).mul ((weakHasJumpKernel ρ).measurable_coe hs))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weakHasStepKernel`. -/
@[simp, grind =]
theorem weakHasStepKernel_apply (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) (y : ℝ) :
    weakHasStepKernel ρ hb y =
      ENNReal.ofReal (1 - max (0 : ℝ) (min 1 (b y))) • Measure.dirac y +
        ENNReal.ofReal (max (0 : ℝ) (min 1 (b y))) • weakHasJumpKernel ρ y := (rfl)

/-- `PaperLib.ProbabilityTheory.weakHasStepKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelWeakHasStepKernel (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) :
    IsMarkovKernel (weakHasStepKernel ρ hb) := ⟨fun y ↦ ⟨by
  rw [weakHasStepKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (clamp_le_one (b y))) (clamp_nonneg (b y)),
    sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- Path law on `ℕ → ℝ` for strict HAS initialized at `ρ` with transition kernel
`strictHasStepKernel ρ hb`. -/
def strictHasChainMeasure (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) : Measure (ℕ → ℝ) :=
  markovChainLaw ρ (strictHasStepKernel ρ hb)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictHasChainMeasure`. -/
theorem strictHasChainMeasure_def (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) :
    strictHasChainMeasure ρ hb = markovChainLaw ρ (strictHasStepKernel ρ hb) := (rfl)

/-- Path law on `ℕ → ℝ` for weak HAS initialized at `ρ` with transition kernel
`weakHasStepKernel ρ hb`. -/
def weakHasChainMeasure (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) : Measure (ℕ → ℝ) :=
  markovChainLaw ρ (weakHasStepKernel ρ hb)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.weakHasChainMeasure`. -/
theorem weakHasChainMeasure_def (ρ : Measure ℝ) {b : ℝ → ℝ} (hb : Measurable b) :
    weakHasChainMeasure ρ hb = markovChainLaw ρ (weakHasStepKernel ρ hb) := (rfl)

/-- `PaperLib.ProbabilityTheory.strictHasChainMeasure` is a probability measure whenever `ρ` is. -/
theorem isProbabilityMeasure_strictHasChainMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {b : ℝ → ℝ} (hb : Measurable b) :
    IsProbabilityMeasure (strictHasChainMeasure ρ hb) := by
  rw [strictHasChainMeasure_def]; infer_instance

/-- `PaperLib.ProbabilityTheory.weakHasChainMeasure` is a probability measure whenever `ρ` is. -/
theorem isProbabilityMeasure_weakHasChainMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {b : ℝ → ℝ} (hb : Measurable b) :
    IsProbabilityMeasure (weakHasChainMeasure ρ hb) := by
  rw [weakHasChainMeasure_def]; infer_instance

private lemma ae_le_strictHasJumpKernel (ρ : Measure ℝ) (y : ℝ) :
    ∀ᵐ z ∂strictHasJumpKernel ρ y, z ≤ y := by
  classical rw [strictHasJumpKernel_def]; split_ifs with h
  · rw [strictCondMeasure_def, ae_iff, ProbabilityTheory.cond_apply measurableSet_Iio]
    have hinter : Set.Iio y ∩ {z : ℝ | ¬ z ≤ y} = ∅ := by
      ext z; simp only [mem_inter_iff, Set.mem_Iio, Set.mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and, not_not]; intro hlt; exact hlt.le
    rw [hinter, measure_empty, mul_zero]
  · simp

private lemma ae_le_weakHasJumpKernel (ρ : Measure ℝ) (y : ℝ) :
    ∀ᵐ z ∂weakHasJumpKernel ρ y, z ≤ y := by
  classical rw [weakHasJumpKernel_def]; split_ifs with h
  · rw [weakCondMeasure_def, ae_iff, ProbabilityTheory.cond_apply measurableSet_Iic]
    have hinter : Set.Iic y ∩ {z : ℝ | ¬ z ≤ y} = ∅ := by ext z; simp
    rw [hinter, measure_empty, mul_zero]
  · simp

private lemma ae_le_step_of_jump {κ : Kernel ℝ ℝ} (hκ : ∀ y : ℝ, ∀ᵐ z ∂κ y, z ≤ y) (b : ℝ → ℝ)
    (y : ℝ) :
    ∀ᵐ z ∂(ENNReal.ofReal (1 - max (0 : ℝ) (min 1 (b y))) • Measure.dirac y +
      ENNReal.ofReal (max (0 : ℝ) (min 1 (b y))) • κ y), z ≤ y := by
  rw [ae_iff, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 : Measure.dirac y {z : ℝ | ¬ z ≤ y} = 0 := by
    rw [show {z : ℝ | ¬ z ≤ y} = (Set.Iic y)ᶜ from rfl,
      Measure.dirac_apply' _ measurableSet_Iic.compl]
    simp
  have h2 : κ y {z : ℝ | ¬ z ≤ y} = 0 := ae_iff.mp (hκ y)
  rw [h1, h2, mul_zero, mul_zero, add_zero]

private lemma ae_antitone_markovChainLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] (hκ : ∀ y : ℝ, ∀ᵐ z ∂κ y, z ≤ y) :
    ∀ᵐ ω ∂markovChainLaw ν κ, Antitone ω := by
  refine (ae_all_iff.mpr fun n ↦ ?_).mono fun ω hω ↦ antitone_nat_of_succ_le hω
  have hpair := markovChainLaw_map_pair_succ ν κ n
  have _ : IsProbabilityMeasure ((markovChainLaw ν κ).map (fun ω : ℕ → ℝ ↦ ω n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (X := fun _ ↦ ℝ) n).aemeasurable).mpr inferInstance
  have hae : ∀ᵐ p ∂((markovChainLaw ν κ).map (fun ω : ℕ → ℝ ↦ (ω n, ω (n + 1)))),
      p.2 ≤ p.1 := by
    rw [hpair]
    exact Measure.ae_compProd_of_ae_ae (measurableSet_le measurable_snd measurable_fst)
      (Filter.Eventually.of_forall hκ)
  exact (ae_map_iff ((measurable_pi_apply (X := fun _ ↦ ℝ) n).prodMk
    (measurable_pi_apply (X := fun _ ↦ ℝ) (n + 1))).aemeasurable
    (measurableSet_le measurable_snd measurable_fst)).mp hae

/-- Almost every trajectory under `PaperLib.ProbabilityTheory.strictHasChainMeasure` is antitone. -/
theorem ae_antitone_strictHasChainMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {b : ℝ → ℝ} (hb : Measurable b) :
    ∀ᵐ ω ∂strictHasChainMeasure ρ hb, Antitone ω :=
  ae_antitone_markovChainLaw (fun y ↦ ae_le_step_of_jump (ae_le_strictHasJumpKernel ρ) b y)

/-- Almost every trajectory under `PaperLib.ProbabilityTheory.weakHasChainMeasure` is antitone. -/
theorem ae_antitone_weakHasChainMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {b : ℝ → ℝ} (hb : Measurable b) :
    ∀ᵐ ω ∂weakHasChainMeasure ρ hb, Antitone ω :=
  ae_antitone_markovChainLaw (fun y ↦ ae_le_step_of_jump (ae_le_weakHasJumpKernel ρ) b y)

end KernelsAndChains

/-! ### 2. General Borel Quantile Lower Bound -/

section QuantileLowerBound

/-- **General Borel quantile lower bound**: for any Borel probability measure `ρ` on `ℝ` and any
`t ∈ [0, 1]`, the sublevel quantile region `{w : ℝ | ρ.real (Set.Iio w) < t}` has `ρ`-measure
at least `t`, with no continuity or atomlessness hypotheses on `ρ`. -/
theorem le_measureReal_setOf_measureReal_Iio_lt (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ ρ.real {w : ℝ | ρ.real (Set.Iio w) < t} := by
  by_cases htpos : t = 0
  · subst htpos; exact measureReal_nonneg
  replace htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htpos)
  let A : Set ℝ := {w : ℝ | ρ.real (Set.Iio w) < t}
  have hA_down : ∀ {w₁ w₂ : ℝ}, w₁ ≤ w₂ → w₂ ∈ A → w₁ ∈ A := fun hle hw₂ ↦
    lt_of_le_of_lt (measureReal_mono (Set.Iio_subset_Iio hle)) hw₂
  have hA_ne : A.Nonempty := by
    have hbot : Tendsto (fun n : ℕ ↦ ρ (Set.Iio (-(n : ℝ)))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, Set.Iio (-(n : ℝ))) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_Iio, mem_empty_iff_false, iff_false, not_forall, not_lt]
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact ⟨n, by linarith⟩
      conv_rhs => rw [← measure_empty (μ := ρ), ← hinter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iio.nullMeasurableSet)
        (fun i j hij ↦ Set.Iio_subset_Iio
          (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]))
        ⟨0, measure_ne_top ρ _⟩
    have hbot_real : Tendsto (fun n : ℕ ↦ ρ.real (Set.Iio (-(n : ℝ)))) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ ↦ (ρ (Set.Iio (-(n : ℝ)))).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal)
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hbot
    obtain ⟨N, hN⟩ := (hbot_real.eventually (gt_mem_nhds htpos)).exists
    exact ⟨-(N : ℝ), hN⟩
  by_cases hA_univ : A = Set.univ
  · rw [show {w : ℝ | ρ.real (Set.Iio w) < t} = A from rfl, hA_univ,
      measureReal_def, measure_univ, ENNReal.toReal_one]
    exact ht1
  have hA_bdd : BddAbove A := by
    have ⟨u, hu⟩ : ∃ u, u ∉ A := by
      by_contra! h; exact hA_univ (Set.eq_univ_of_forall h)
    exact ⟨u, fun w hw ↦ le_of_not_gt fun hlt ↦ hu (hA_down hlt.le hw)⟩
  set s : ℝ := sSup A
  by_cases hs : s ∈ A
  · have hA_eq : A = Set.Iic s := by
      ext w; exact ⟨fun hw ↦ le_csSup hA_bdd hw, fun hw ↦ hA_down hw hs⟩
    rw [show {w : ℝ | ρ.real (Set.Iio w) < t} = A from rfl, hA_eq]
    by_contra! hlt
    have hIic_eq : Set.Iic s = ⋂ n : ℕ, Set.Iio (s + 1 / ((n : ℝ) + 1)) := by
      ext w
      simp only [Set.mem_Iic, mem_iInter, Set.mem_Iio]
      refine ⟨fun hw n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], fun hw ↦ ?_⟩
      by_contra! hsw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hsw)
      have := hw n
      linarith
    have htop : Tendsto (fun n : ℕ ↦ ρ (Set.Iio (s + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ρ (Set.Iic s))) := by
      conv_rhs => rw [hIic_eq]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iio.nullMeasurableSet)
        (fun i j hij ↦ Set.Iio_subset_Iio (by
          have hle : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
          linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < i + 1) hle]))
        ⟨0, measure_ne_top ρ _⟩
    have htop_real : Tendsto (fun n : ℕ ↦ ρ.real (Set.Iio (s + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ρ.real (Set.Iic s))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top ρ (Set.Iic s))).tendsto.comp htop
    obtain ⟨N, hN⟩ := (htop_real.eventually (gt_mem_nhds hlt)).exists
    have hle := le_csSup hA_bdd hN
    linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  · have hA_eq : A = Set.Iio s := by
      ext w
      refine ⟨fun hw ↦ lt_of_le_of_ne (le_csSup hA_bdd hw) (fun heq ↦ hs (heq ▸ hw)), fun hw ↦ ?_⟩
      obtain ⟨u, huA, hwu⟩ := exists_lt_of_lt_csSup hA_ne hw
      exact hA_down hwu.le huA
    rw [show {w : ℝ | ρ.real (Set.Iio w) < t} = A from rfl, hA_eq]
    have hIio_eq : Set.Iio s = ⋃ n : ℕ, Set.Iio (s - 1 / ((n : ℝ) + 1)) := by
      ext w
      simp only [Set.mem_Iio, mem_iUnion]
      refine ⟨fun hw ↦ ?_, fun ⟨n, hn⟩ ↦ by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
      exact ⟨n, by linarith⟩
    have hbot : Tendsto (fun n : ℕ ↦ ρ (Set.Iio (s - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ρ (Set.Iio s))) := by
      conv_rhs => rw [hIio_eq]
      exact tendsto_measure_iUnion_atTop fun i j hij ↦ Set.Iio_subset_Iio (by
        have hle : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < i + 1) hle])
    have hbot_real : Tendsto (fun n : ℕ ↦ ρ.real (Set.Iio (s - 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ρ.real (Set.Iio s))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top ρ (Set.Iio s))).tendsto.comp hbot
    have hle_t : ρ.real (Set.Iio s) ≤ t := by
      refine le_of_tendsto hbot_real (Filter.Eventually.of_forall fun n ↦ le_of_lt ?_)
      have hmem : s - 1 / ((n : ℝ) + 1) ∈ A := by
        rw [hA_eq]; simp only [Set.mem_Iio]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact hmem
    by_contra! hlt
    exact hs hlt

end QuantileLowerBound

/-! ### 3. Tonelli Superharmonic Hitting-Time Bound for Strict HAS -/

section TonelliBound

private lemma measurable_measureReal_Iio (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Measurable fun w : ℝ ↦ ρ.real (Set.Iio w) :=
  (show Monotone (fun w ↦ ρ.real (Set.Iio w)) from
    fun _ _ h ↦ measureReal_mono (Set.Iio_subset_Iio h)).measurable

private lemma lintegral_Ioc_ofReal_eq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nonneg : ∀ s ∈ Set.Ioc a b, 0 ≤ f s) :
    ∫⁻ s in Set.Ioc a b, ENNReal.ofReal (f s) = ENNReal.ofReal (∫ s in a..b, f s) := by
  have hint : IntegrableOn f (Set.Ioc a b) volume :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hf_nonneg))]

private lemma lintegral_Ioc_inv_eq_log {p x : ℝ} (hp : 0 < p) (hpx : p ≤ x) :
    ∫⁻ s in Set.Ioc p x, ENNReal.ofReal (1 / s) = ENNReal.ofReal (Real.log (x / p)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ 1 / s) (Set.Icc p x) := fun s hs ↦
    (continuousAt_const.div continuousAt_id (lt_of_lt_of_le hp hs.1).ne').continuousWithinAt
  rw [lintegral_Ioc_ofReal_eq hpx hcont (fun _ hs ↦ div_nonneg zero_le_one (lt_trans hp hs.1).le)]
  congr 1
  simpa only [one_div] using integral_inv_of_pos hp (lt_of_lt_of_le hp hpx)

private lemma lintegral_Ioc_sub_div_eq {p m : ℝ} (hp : 0 < p) (hpm : p ≤ m) :
    ∫⁻ s in Set.Ioc p m, ENNReal.ofReal ((m - s) / s) =
      ENNReal.ofReal (m * Real.log (m / p) - (m - p)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (m - s) / s) (Set.Icc p m) := fun s hs ↦
    ((continuousAt_const.sub continuousAt_id).div continuousAt_id
      (lt_of_lt_of_le hp hs.1).ne').continuousWithinAt
  rw [lintegral_Ioc_ofReal_eq hpm hcont
    (fun _ hs ↦ div_nonneg (sub_nonneg.mpr hs.2) (lt_trans hp hs.1).le)]
  congr 1
  have hint₁ : IntervalIntegrable (fun s : ℝ ↦ m * s⁻¹) volume p m :=
    (ContinuousOn.mul continuousOn_const
      ((continuousOn_inv₀ (G₀ := ℝ)).mono fun s hs ↦ show s ≠ 0 by
        rcases Set.mem_uIcc.mp hs with h | h <;> linarith [hp, hpm, h.1, h.2])).intervalIntegrable
  have hint₂ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume p m :=
    continuousOn_const.intervalIntegrable
  have heq : Set.EqOn (fun s : ℝ ↦ (m - s) / s) (fun s : ℝ ↦ m * s⁻¹ - 1) (Set.uIcc p m) :=
    fun s hs ↦ by
      have hs_pos : 0 < s := by
        rcases Set.mem_uIcc.mp hs with h | h <;> linarith [hp, hpm, h.1, h.2]
      field_simp [hs_pos.ne']
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub hint₁ hint₂,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hp (lt_of_lt_of_le hp hpm),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma lintegral_log_ratio_restrict_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {y₀ : ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ ρ.real (Set.Iic y₀))
    {A : Set ℝ} (hA : MeasurableSet A) (hIic_sub : Set.Iic y₀ ⊆ A)
    {m : ℝ} (hm : m = ρ.real A) (hAm_sub : ∀ w, w ∉ A → m ≤ ρ.real (Set.Iio w))
    (hAw_le : ∀ w ∈ A, ρ.real (Set.Iio w) ≤ m) :
    ∫⁻ w in A, (Set.Ioi y₀).indicator
      (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀))) w ∂ρ ≤
      ENNReal.ofReal (m * Real.log (m / p₀)) := by
  have hm_ge : p₀ ≤ m := hp₀_le.trans (hm ▸ measureReal_mono hIic_sub)
  have hm_le_one : m ≤ 1 := hm ▸ measureReal_le_one
  have h1_le : ∫⁻ w in A, (Set.Ioi y₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂ρ ≤
      ENNReal.ofReal (m - p₀) := by
    have hsplit : A ∩ Set.Ioi y₀ = A \ Set.Iic y₀ := by
      ext w; simp [Set.mem_sdiff, not_le]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_comm, hsplit, setLIntegral_one,
      measure_sdiff hIic_sub measurableSet_Iic.nullMeasurableSet (measure_ne_top ρ _),
      show ρ A = ENNReal.ofReal m from by rw [hm, ofReal_measureReal],
      show ρ (Set.Iic y₀) = ENNReal.ofReal (ρ.real (Set.Iic y₀)) from
        (ofReal_measureReal (measure_ne_top ρ _)).symm,
      ← ENNReal.ofReal_sub _ measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlog_le : ∫⁻ w in A, (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal (Real.log (ρ.real (Set.Iio w) / p₀))) w ∂ρ ≤
      ENNReal.ofReal (m * Real.log (m / p₀) - (m - p₀)) := by
    let F : ℝ → ℝ := fun w ↦ ρ.real (Set.Iio w)
    let K : ℝ → ℝ → ℝ≥0∞ := fun w s ↦ if s ≤ F w then ENNReal.ofReal (1 / s) else 0
    have hF_meas : Measurable F := measurable_measureReal_Iio ρ
    have hK_meas : Measurable (Function.uncurry K) :=
      Measurable.ite (measurableSet_le measurable_snd (hF_meas.comp measurable_fst))
        (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_snd)) measurable_const
    have hpt : ∀ w ∈ A, (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal (Real.log (F w / p₀))) w ≤
        ∫⁻ s in Set.Ioc p₀ m, K w s := fun w hwA ↦ by
      by_cases hw : y₀ < w
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]
        have hp₀F : p₀ ≤ F w :=
          hp₀_le.trans (measureReal_mono (Set.Iic_subset_Iio.mpr hw))
        rw [← lintegral_Ioc_inv_eq_log hp₀ hp₀F, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Set.Ioc p₀ (F w)
        · simp [K, hs, Set.Ioc_subset_Ioc_right (hAw_le w hwA) hs, hs.2]
        · rw [Set.indicator_of_notMem hs]; exact bot_le
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    have hstep1 : ∫⁻ w in A, (Set.Ioi y₀).indicator
          (fun w ↦ ENNReal.ofReal (Real.log (F w / p₀))) w ∂ρ ≤
        ∫⁻ w in A, (∫⁻ s in Set.Ioc p₀ m, K w s) ∂ρ :=
      lintegral_mono_ae (ae_restrict_of_forall_mem (μ := ρ) hA hpt)
    have hstep2 : ∫⁻ w in A, (∫⁻ s in Set.Ioc p₀ m, K w s) ∂ρ =
        ∫⁻ s in Set.Ioc p₀ m, ∫⁻ w in A, K w s ∂ρ := by
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc p₀ m)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      exact lintegral_lintegral_swap (μ := ρ.restrict A) (ν := volume.restrict (Set.Ioc p₀ m))
        hK_meas.aemeasurable
    have hstep3 : ∫⁻ s in Set.Ioc p₀ m, ∫⁻ w in A, K w s ∂ρ ≤
        ∫⁻ s in Set.Ioc p₀ m, ENNReal.ofReal ((m - s) / s) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
      have hs_pos : 0 < s := lt_trans hp₀ hs.1
      have hsub_meas : MeasurableSet {w : ℝ | s ≤ F w} :=
        measurableSet_Ici.preimage hF_meas
      have hK_eq : (∫⁻ w in A, K w s ∂ρ) =
          ENNReal.ofReal (1 / s) * ρ (A \ {w : ℝ | F w < s}) := by
        rw [show (fun w ↦ K w s) =
            {w : ℝ | s ≤ F w}.indicator (fun _ ↦ ENNReal.ofReal (1 / s)) from
          funext fun w ↦ by by_cases h : s ≤ F w <;> simp [K, h],
          setLIntegral_indicator hsub_meas, setLIntegral_const]
        congr 1
        rw [show {w : ℝ | s ≤ F w} ∩ A = A \ {w : ℝ | F w < s} by
          ext w; simp [Set.mem_sdiff, not_lt, and_comm]]
      rw [hK_eq]
      have hlt_sub : {w : ℝ | F w < s} ⊆ A := fun w hw ↦ by
        by_contra hwA
        change F w < s at hw
        linarith [hs.2, hw, hAm_sub w hwA]
      have hq : s ≤ ρ.real {w : ℝ | F w < s} :=
        le_measureReal_setOf_measureReal_Iio_lt ρ hs_pos.le (hs.2.trans hm_le_one)
      have hdiff : ρ (A \ {w : ℝ | F w < s}) ≤ ENNReal.ofReal (m - s) := by
        rw [measure_sdiff hlt_sub (measurableSet_Iio.preimage hF_meas).nullMeasurableSet
            (measure_ne_top ρ _),
          show ρ A = ENNReal.ofReal m from by rw [hm, ofReal_measureReal],
          show ρ {w : ℝ | F w < s} = ENNReal.ofReal (ρ.real {w : ℝ | F w < s}) from
            (ofReal_measureReal (measure_ne_top ρ _)).symm,
          ← ENNReal.ofReal_sub _ measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal (1 / s) * ρ (A \ {w : ℝ | F w < s})
          ≤ ENNReal.ofReal (1 / s) * ENNReal.ofReal (m - s) := by gcongr
        _ = ENNReal.ofReal ((m - s) / s) := by
            rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hs_pos.le)]
            congr 1; ring
    exact (hstep1.trans_eq hstep2).trans (hstep3.trans_eq (lintegral_Ioc_sub_div_eq hp₀ hm_ge))
  have hsum_pt : ∀ w, (Set.Ioi y₀).indicator
      (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀))) w ≤
      (Set.Ioi y₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) w +
      (Set.Ioi y₀).indicator (fun w ↦ ENNReal.ofReal (Real.log (ρ.real (Set.Iio w) / p₀))) w := by
    intro w
    by_cases hw : y₀ < w
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]
      exact ENNReal.ofReal_add_le.trans (by simp)
    · simp [hw]
  calc ∫⁻ w in A, (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀))) w ∂ρ
      ≤ ∫⁻ w in A, ((Set.Ioi y₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) w +
          (Set.Ioi y₀).indicator
            (fun w ↦ ENNReal.ofReal (Real.log (ρ.real (Set.Iio w) / p₀))) w) ∂ρ :=
        lintegral_mono hsum_pt
    _ = ∫⁻ w in A, (Set.Ioi y₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂ρ +
        ∫⁻ w in A, (Set.Ioi y₀).indicator
          (fun w ↦ ENNReal.ofReal (Real.log (ρ.real (Set.Iio w) / p₀))) w ∂ρ :=
        lintegral_add_left (measurable_const.indicator measurableSet_Ioi) _
    _ ≤ ENNReal.ofReal (m - p₀) + ENNReal.ofReal (m * Real.log (m / p₀) - (m - p₀)) :=
        add_le_add h1_le hlog_le
    _ = ENNReal.ofReal (m * Real.log (m / p₀)) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hm_ge)]
        · congr 1; ring
        · have hm_pos : 0 < m := lt_of_lt_of_le hp₀ hm_ge
          have h1 : 1 - p₀ / m ≤ Real.log (m / p₀) := by
            simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hp₀)
          have : m - p₀ ≤ m * Real.log (m / p₀) := by
            calc m - p₀ = m * (1 - p₀ / m) := by field_simp [hm_pos.ne']
              _ ≤ m * Real.log (m / p₀) := mul_le_mul_of_nonneg_left h1 hm_pos.le
          exact sub_nonneg.mpr this

/-- Superharmonic pointwise bound for the strict HAS mean hitting time of `Set.Iic y₀`:
if `0 < p₀ ≤ ρ.real (Set.Iic y₀)` and `B ≤ b y` (`0 < B ≤ 1`) for every `y > y₀`, then
`meanSetHittingTime (strictHasStepKernel ρ hb) (Set.Iic y₀) y` is at most
`(1 / B) * (1 + log (ρ.real (Iio y) / p₀))` for `y > y₀` (and `0` for `y ≤ y₀`). -/
theorem meanSetHittingTime_strictHasStepKernel_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {b : ℝ → ℝ} (hb : Measurable b) {y₀ p₀ B : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : p₀ ≤ ρ.real (Set.Iic y₀)) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hb_ge : ∀ y, y₀ < y → B ≤ b y) (y : ℝ) :
    (strictHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ≤
      (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal ((1 / B) * (1 + Real.log (ρ.real (Set.Iio w) / p₀)))) y := by
  let g : ℝ → ℝ≥0∞ := (Set.Ioi y₀).indicator
    (fun w ↦ ENNReal.ofReal ((1 / B) * (1 + Real.log (ρ.real (Set.Iio w) / p₀))))
  have hg : Measurable g := Measurable.indicator (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_const.add
      (Real.measurable_log.comp ((measurable_measureReal_Iio ρ).div_const p₀))))) measurableSet_Ioi
  refine (strictHasStepKernel ρ hb).meanSetHittingTime_le_of_superharmonic measurableSet_Iic
    hg (fun z hz ↦ ?_) y
  have hz_gt : y₀ < z := lt_of_not_ge hz
  set m : ℝ := ρ.real (Set.Iio z)
  have hm_ge : p₀ ≤ m := hp₀_le.trans (measureReal_mono (Set.Iic_subset_Iio.mpr hz_gt))
  have hm_pos : 0 < m := lt_of_lt_of_le hp₀ hm_ge
  have hjump_int : ENNReal.ofReal (1 / B) + ∫⁻ w, g w ∂strictHasJumpKernel ρ z ≤ g z := by
    rw [strictHasJumpKernel_apply ρ hm_pos, strictCondMeasure_def, ProbabilityTheory.cond,
      lintegral_smul_measure]
    have hrest := lintegral_log_ratio_restrict_le ρ hp₀ hp₀_le measurableSet_Iio
      (Set.Iic_subset_Iio.mpr hz_gt) rfl
      (fun w hw ↦ measureReal_mono (Set.Iio_subset_Iio (not_lt.mp hw)))
      (fun w hw ↦ measureReal_mono (Set.Iio_subset_Iio hw.le))
    have hg_eq : ∀ w, g w = ENNReal.ofReal (1 / B) * (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀))) w := fun w ↦ by
      by_cases hw : y₀ < w
      · simp only [g, Set.indicator_of_mem (Set.mem_Ioi.mpr hw),
          ENNReal.ofReal_mul (div_nonneg zero_le_one hB0.le)]
      · simp [g, hw]
    have hint_le : ∫⁻ w in Set.Iio z, g w ∂ρ ≤
        ENNReal.ofReal (1 / B) * ENNReal.ofReal (m * Real.log (m / p₀)) := by
      have hmeas_ind : Measurable ((Set.Ioi y₀).indicator
          (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀)))) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.add
          (Real.measurable_log.comp ((measurable_measureReal_Iio ρ).div_const p₀)))).indicator
          measurableSet_Ioi
      simp_rw [hg_eq]
      rw [lintegral_const_mul _ hmeas_ind]
      gcongr
    have hcond_le : (ρ (Set.Iio z))⁻¹ * ∫⁻ w in Set.Iio z, g w ∂ρ ≤
        ENNReal.ofReal ((1 / B) * Real.log (m / p₀)) := by
      calc (ρ (Set.Iio z))⁻¹ * ∫⁻ w in Set.Iio z, g w ∂ρ
          ≤ (ENNReal.ofReal m)⁻¹ *
            (ENNReal.ofReal (1 / B) * ENNReal.ofReal (m * Real.log (m / p₀))) := by
              rw [show ρ (Set.Iio z) = ENNReal.ofReal m from
                (ofReal_measureReal (measure_ne_top ρ _)).symm]
              gcongr
        _ = ENNReal.ofReal (1 / B) *
              ((ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (m * Real.log (m / p₀))) := by
              ring
        _ = ENNReal.ofReal (1 / B) * ENNReal.ofReal (Real.log (m / p₀)) := by
              congr 1
              rw [← ENNReal.ofReal_inv_of_pos hm_pos,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
              congr 1; field_simp [hm_pos.ne']
        _ = ENNReal.ofReal ((1 / B) * Real.log (m / p₀)) :=
              (ENNReal.ofReal_mul (div_nonneg zero_le_one hB0.le)).symm
    calc ENNReal.ofReal (1 / B) + (ρ (Set.Iio z))⁻¹ * ∫⁻ w in Set.Iio z, g w ∂ρ
        ≤ ENNReal.ofReal (1 / B) + ENNReal.ofReal ((1 / B) * Real.log (m / p₀)) := by gcongr
      _ = ENNReal.ofReal ((1 / B) * (1 + Real.log (m / p₀))) := by
          rw [← ENNReal.ofReal_add (div_nonneg zero_le_one hB0.le)
            (mul_nonneg (div_nonneg zero_le_one hB0.le)
              (Real.log_nonneg ((one_le_div hp₀).mpr hm_ge)))]
          congr 1; ring
      _ = g z := by simp [g, hz_gt, m]
  set q : ℝ := max (0 : ℝ) (min 1 (b z))
  have hq0 : 0 ≤ q := clamp_nonneg (b z)
  have hq1 : q ≤ 1 := clamp_le_one (b z)
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q * ENNReal.ofReal (1 / B) := by
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by rw [mul_one_div]; exact (one_le_div hB0).mpr (le_clamp_of_le hB1 (hb_ge z hz_gt)))
  rw [strictHasStepKernel_apply, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hg]
  calc 1 + (ENNReal.ofReal (1 - q) * g z + ENNReal.ofReal q * ∫⁻ w, g w ∂strictHasJumpKernel ρ z)
      ≤ ENNReal.ofReal q * ENNReal.ofReal (1 / B) +
          (ENNReal.ofReal (1 - q) * g z +
            ENNReal.ofReal q * ∫⁻ w, g w ∂strictHasJumpKernel ρ z) := by
        gcongr
    _ = ENNReal.ofReal (1 - q) * g z +
          ENNReal.ofReal q * (ENNReal.ofReal (1 / B) + ∫⁻ w, g w ∂strictHasJumpKernel ρ z) := by
        ring
    _ ≤ ENNReal.ofReal (1 - q) * g z + ENNReal.ofReal q * g z := by gcongr
    _ = g z := by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel,
          ENNReal.ofReal_one, one_mul]

/-- **Extended-real Tonelli hitting-time bound for strict HAS**: for any Borel probability measure
`ρ` on `ℝ`, target level `y₀` with `0 < p₀ ≤ ρ.real (Set.Iic y₀)`, and measurable bettering
probability `b` bounded below by `B ∈ (0, 1]` on `(y₀, ∞)`,
`1 + 𝔼[firstBelowTime y₀] ≤ 1 + ENNReal.ofReal ((1 / B) * Real.log (1 / p₀))`. -/
theorem one_add_lintegral_firstBelowTime_strictHasChainMeasure_le (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {b : ℝ → ℝ} (hb : Measurable b) {y₀ p₀ B : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : p₀ ≤ ρ.real (Set.Iic y₀)) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hb_ge : ∀ y, y₀ < y → B ≤ b y) :
    1 + ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb ≤
      1 + ENNReal.ofReal ((1 / B) * Real.log (1 / p₀)) := by
  rw [strictHasChainMeasure_def,
    show (fun ω : ℕ → ℝ ↦ ENat.toENNReal (firstBelowTime y₀ ω)) =
      fun ω ↦ ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω) from rfl,
    (strictHasStepKernel ρ hb).lintegral_hittingAfter_markovChainLaw_eq ρ measurableSet_Iic]
  have hpt : ∫⁻ y, (strictHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ∂ρ ≤
      ∫⁻ y, (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal ((1 / B) * (1 + Real.log (ρ.real (Set.Iio w) / p₀)))) y ∂ρ :=
    lintegral_mono (meanSetHittingTime_strictHasStepKernel_le ρ hb hp₀ hp₀_le hB0 hB1 hb_ge)
  have hmeas_ind : Measurable ((Set.Ioi y₀).indicator
      (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.add
      (Real.measurable_log.comp ((measurable_measureReal_Iio ρ).div_const p₀)))).indicator
      measurableSet_Ioi
  have hmul : ∫⁻ y, (Set.Ioi y₀).indicator
      (fun w ↦ ENNReal.ofReal ((1 / B) * (1 + Real.log (ρ.real (Set.Iio w) / p₀)))) y ∂ρ =
      ENNReal.ofReal (1 / B) * ∫⁻ y, (Set.Ioi y₀).indicator
        (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀))) y ∂ρ := by
    rw [← lintegral_const_mul _ hmeas_ind]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y₀ < y
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
        ENNReal.ofReal_mul (div_nonneg zero_le_one hB0.le)]
    · simp [hy]
  have hlog : ∫⁻ y, (Set.Ioi y₀).indicator
      (fun w ↦ ENNReal.ofReal (1 + Real.log (ρ.real (Set.Iio w) / p₀))) y ∂ρ ≤
      ENNReal.ofReal (Real.log (1 / p₀)) := by
    rw [← setLIntegral_univ]
    have hres := lintegral_log_ratio_restrict_le ρ hp₀ hp₀_le MeasurableSet.univ
      (Set.subset_univ _) (by simp [measureReal_def]) (fun _ h ↦ absurd (Set.mem_univ _) h)
      (fun _ _ ↦ measureReal_le_one)
    simpa using hres
  have hmul_le : ∫⁻ y, (strictHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ∂ρ ≤
      ENNReal.ofReal ((1 / B) * Real.log (1 / p₀)) := by
    refine hpt.trans ?_
    rw [hmul, ENNReal.ofReal_mul (div_nonneg zero_le_one hB0.le)]
    gcongr
  gcongr

/-- **Real-valued Tonelli hitting-time bound for strict HAS**: under the hypotheses of
`one_add_lintegral_firstBelowTime_strictHasChainMeasure_le`, the expected hitting time is finite
and satisfies `1 + (𝔼[firstBelowTime y₀]).toReal ≤ 1 + (1 / B) * Real.log (1 / p₀)`. -/
theorem one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {b : ℝ → ℝ} (hb : Measurable b) {y₀ p₀ B : ℝ} (hp₀ : 0 < p₀)
    (hp₀_le : p₀ ≤ ρ.real (Set.Iic y₀)) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hb_ge : ∀ y, y₀ < y → B ≤ b y) :
    (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb ≠ ⊤) ∧
    1 + (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb).toReal ≤
      1 + (1 / B) * Real.log (1 / p₀) := by
  have hle := one_add_lintegral_firstBelowTime_strictHasChainMeasure_le ρ hb hp₀ hp₀_le hB0 hB1
    hb_ge
  have hlt_top : ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb < ⊤ := by
    have h1 : 1 + ∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb < ⊤ :=
      lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
    exact lt_of_le_of_lt le_add_self h1
  refine ⟨hlt_top.ne, ?_⟩
  have hnonneg : 0 ≤ (1 / B) * Real.log (1 / p₀) :=
    mul_nonneg (div_nonneg zero_le_one hB0.le)
      (Real.log_nonneg ((one_le_div hp₀).mpr (hp₀_le.trans measureReal_le_one)))
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add ENNReal.one_ne_top hlt_top.ne,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hnonneg] at hreal
  exact hreal

end TonelliBound

/-! ### 4. Finite-Domain Harmonic Bounds and Inhomogeneous Comparison Bridges -/

section FiniteAndComparison

/-- **Finite-domain bound for strict HAS**: if `ρ` is a probability measure assigning probability at
least `1 / M` (`M : ℕ`, `0 < M`) to `Set.Iic y₀`, then
`1 + (𝔼[firstBelowTime y₀]).toReal < 2 + (1 / B) * Real.log M`. -/
theorem one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le_finite_card
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {b : ℝ → ℝ} (hb : Measurable b)
    {y₀ B : ℝ} {M : ℕ} (hM : 0 < M) (hρ₀ : (1 : ℝ) / M ≤ ρ.real (Set.Iic y₀))
    (hB0 : 0 < B) (hB1 : B ≤ 1) (hb_ge : ∀ y, y₀ < y → B ≤ b y) :
    (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb ≠ ⊤) ∧
    1 + (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂strictHasChainMeasure ρ hb).toReal <
      2 + (1 / B) * Real.log M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨hfin, hle⟩ := one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le
    ρ hb (div_pos zero_lt_one hM_pos) hρ₀ hB0 hB1 hb_ge
  rw [one_div_one_div] at hle
  exact ⟨hfin, by linarith⟩

private lemma harmonic_sum_range_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, ((harmonic i : ℝ) + 1) = (m : ℝ) * (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    ring

private lemma harmonic_sum_Ico_add_one {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.Ico 1 m, ((harmonic i : ℝ) + 1) = (m : ℝ) * (harmonic m : ℝ) - 1 := by
  have hadd : (harmonic 0 : ℝ) + 1 + ∑ i ∈ Finset.Ico 1 m, ((harmonic i : ℝ) + 1) =
      ∑ i ∈ Finset.range m, ((harmonic i : ℝ) + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  rw [harmonic_sum_range_add_one] at hadd
  have h0 : (harmonic 0 : ℝ) + 1 = 1 := by simp
  linarith

private lemma harmonic_nonneg_real (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  rw [harmonic_eq_sum_Icc]; positivity

private lemma one_le_harmonic_of_pos {m : ℕ} (hm : 0 < m) : (1 : ℝ) ≤ harmonic m := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ j ih =>
    rw [harmonic_succ]; push_cast
    have hj := ih (Nat.succ_pos j)
    rw [Nat.succ_eq_add_one] at hj
    linarith [show (0 : ℝ) < ((j : ℝ) + 1 + 1)⁻¹ by positivity]

private lemma rank_lt_rank {V : Finset ℝ} {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ V) (hv₁₂ : v₁ < v₂) :
    (V.filter (· < v₁)).card < (V.filter (· < v₂)).card :=
  Finset.card_lt_card
    ⟨fun _ hw ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hv₁₂⟩,
      fun hsub ↦ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hv₁, hv₁₂⟩))).2.false⟩

private lemma injOn_rank (V : Finset ℝ) : Set.InjOn (fun y ↦ (V.filter (· < y)).card) V :=
  fun v₁ hv₁ v₂ hv₂ heq ↦ by
    rcases lt_trichotomy v₁ v₂ with h | rfl | h
    · exact absurd heq (rank_lt_rank hv₁ h).ne
    · rfl
    · exact absurd heq.symm (rank_lt_rank hv₂ h).ne

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (A : Set ℝ) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma lintegral_finset_sum_measure {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ x, f x ∂m i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

/-- **Finite-domain harmonic bound for weak HAS** on a uniform finite value set `V : Finset ℝ` of
size `M = V.card` (`0 < M`) and target `y₀ ∈ V`: when `ρ = (1 / M : ℝ≥0∞) • ∑ v ∈ V, dirac v`
and `B ≤ b y` (`0 < B ≤ 1`) for `y > y₀`,
`1 + (𝔼[firstBelowTime y₀]).toReal < 1 + 1 / B + (1 / B) * Real.log M`. -/
theorem one_add_toReal_lintegral_firstBelowTime_weakHasChainMeasure_le_harmonic
    {V : Finset ℝ} (hV : V.Nonempty) (y₀ : ℝ) (hy₀ : y₀ ∈ V)
    {b : ℝ → ℝ} (hb : Measurable b) {B : ℝ}
    (hB0 : 0 < B) (hB1 : B ≤ 1) (hb_ge : ∀ y, y₀ < y → B ≤ b y) :
    let ρ : Measure ℝ := ((V.card : ℝ≥0∞)⁻¹) • ∑ v ∈ V, Measure.dirac v
    IsProbabilityMeasure ρ ∧ ∀ [IsProbabilityMeasure ρ],
      (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂weakHasChainMeasure ρ hb ≠ ⊤) ∧
      1 + (∫⁻ ω, ENat.toENNReal (firstBelowTime y₀ ω) ∂weakHasChainMeasure ρ hb).toReal <
        1 + 1 / B + (1 / B) * Real.log V.card := by
  intro ρ
  have hcard_pos : 0 < V.card := hV.card_pos
  have hcard_ne : (V.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_top : (V.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hprob : IsProbabilityMeasure ρ := ⟨by
    change (((V.card : ℝ≥0∞)⁻¹ • ∑ v ∈ V, Measure.dirac v) : Measure ℝ) Set.univ = 1
    rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
    simp [ENNReal.inv_mul_cancel hcard_ne hcard_top]⟩
  refine ⟨hprob, ?_⟩
  intro _
  let rank : ℝ → ℕ := fun y ↦ (V.filter (· < y)).card
  have hrank_meas : Measurable rank :=
    (show Monotone rank from fun _ _ h ↦ Finset.card_le_card fun _ hv ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hv).2 h⟩).measurable
  have hrank_pos : ∀ y ∈ V, y₀ < y → 0 < rank y := fun y _ hy_gt ↦
    Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hy_gt⟩⟩
  let g : ℝ → ℝ≥0∞ := fun y ↦
    if y ≤ y₀ then 0
    else if y ∈ V then ENNReal.ofReal ((1 / B) * ((harmonic (rank y) : ℝ) + 1))
    else ⊤
  have hg : Measurable g := by
    classical
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite V.measurableSet
        ((measurable_from_nat (f := fun i : ℕ ↦
          ENNReal.ofReal ((1 / B) * ((harmonic i : ℝ) + 1)))).comp hrank_meas)
        measurable_const)
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ (1 / B) * ((harmonic i : ℝ) + 1) := fun i ↦
    mul_nonneg (div_nonneg zero_le_one hB0.le) (add_nonneg (harmonic_nonneg_real i) zero_le_one)
  have hmean_le : ∀ y ∈ V,
      (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ≤ g y := fun z _ ↦ by
    refine (weakHasStepKernel ρ hb).meanSetHittingTime_le_of_superharmonic measurableSet_Iic
      hg (fun z hz ↦ ?_) z
    have hz_gt : y₀ < z := lt_of_not_ge hz
    by_cases hz_in : z ∈ V
    · have hj_pos : 0 < rank z := hrank_pos z hz_in hz_gt
      have hIic_card : (V.filter (· ≤ z)).card = rank z + 1 := by
        have hpart : V.filter (· ≤ z) = insert z (V.filter (· < z)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hv, hvz⟩ ↦ ?_,
            fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hz_in, heq ▸ le_rfl⟩) fun ⟨hv, hlt⟩ ↦ ⟨hv, hlt.le⟩⟩
          rcases eq_or_lt_of_le hvz with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hv, hlt⟩
        rw [hpart, Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_filter.mp h).2.false)]
      have hρ_Iic : ρ (Set.Iic z) = ((rank z + 1 : ℕ) : ℝ≥0∞) / V.card := by
        change (((V.card : ℝ≥0∞)⁻¹ • ∑ v ∈ V, Measure.dirac v) : Measure ℝ) (Set.Iic z) = _
        rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
        simp_rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply,
          Set.mem_Iic]
        rw [Finset.sum_boole, hIic_card, div_eq_mul_inv, mul_comm]
      have hρ_Iic_pos : 0 < ρ.real (Set.Iic z) := by
        rw [measureReal_def, hρ_Iic, ENNReal.toReal_div, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast]
        positivity
      have hsum_pos_V : ∑ v ∈ V.filter (· < z), g v ≤
          ENNReal.ofReal ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1)) := by
        let Spos := (V.filter (· < z)).filter (fun v ↦ y₀ < v)
        calc ∑ v ∈ V.filter (· < z), g v
            = ∑ v ∈ Spos, g v := by
              rw [← Finset.sum_filter_add_sum_filter_not (V.filter (· < z)) (fun v ↦ y₀ < v)]
              have h0sum : ∑ v ∈ (V.filter (· < z)).filter (fun v ↦ ¬ y₀ < v), g v = 0 :=
                Finset.sum_eq_zero fun v hv ↦ by
                  simp [g, not_lt.mp (Finset.mem_filter.mp hv).2]
              rw [h0sum, add_zero]
          _ = ∑ v ∈ Spos, ENNReal.ofReal ((1 / B) * ((harmonic (rank v) : ℝ) + 1)) :=
              Finset.sum_congr rfl fun v hv ↦ by
                have hv' := Finset.mem_filter.mp hv
                simp [g, not_le.mpr hv'.2, (Finset.mem_filter.mp hv'.1).1]
          _ = ∑ i ∈ Spos.image rank, ENNReal.ofReal ((1 / B) * ((harmonic i : ℝ) + 1)) := by
              rw [Finset.sum_image (fun v₁ hv₁ v₂ hv₂ h ↦ injOn_rank V
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1 h)]
          _ ≤ ∑ i ∈ Finset.Ico 1 (rank z),
                ENNReal.ofReal ((1 / B) * ((harmonic i : ℝ) + 1)) :=
              Finset.sum_le_sum_of_subset fun i hi ↦ by
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
                obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
                obtain ⟨hvV, hvz⟩ := Finset.mem_filter.mp hv1
                exact Finset.mem_Ico.mpr ⟨hrank_pos v hvV hv2, rank_lt_rank hvV hvz⟩
          _ = ENNReal.ofReal (∑ i ∈ Finset.Ico 1 (rank z),
                ((1 / B) * ((harmonic i : ℝ) + 1))) :=
              (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nonneg i).symm
          _ = ENNReal.ofReal ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1)) := by
              rw [← Finset.mul_sum, harmonic_sum_Ico_add_one hj_pos]
      have hjump_int : ∫⁻ w, g w ∂weakHasJumpKernel ρ z =
          ((rank z + 1 : ℕ) : ℝ≥0∞)⁻¹ * (∑ v ∈ V.filter (· < z), g v + g z) := by
        rw [weakHasJumpKernel_apply ρ hρ_Iic_pos, weakCondMeasure_def, ProbabilityTheory.cond,
          lintegral_smul_measure, smul_eq_mul, hρ_Iic]
        have hrestrict : ρ.restrict (Set.Iic z) =
            (V.card : ℝ≥0∞)⁻¹ • ∑ v ∈ V.filter (· ≤ z), Measure.dirac v := by
          ext s hs
          rw [Measure.restrict_apply hs]
          change (((V.card : ℝ≥0∞)⁻¹ • ∑ v ∈ V, Measure.dirac v) : Measure ℝ)
              (s ∩ Set.Iic z) =
            (((V.card : ℝ≥0∞)⁻¹ • ∑ v ∈ V.filter (· ≤ z), Measure.dirac v) : Measure ℝ) s
          simp only [smul_apply, finset_sum_measure_apply, smul_eq_mul]
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hvz : v ≤ z
          · simp only [hvz, ↓reduceIte, Measure.dirac_apply' _ (hs.inter measurableSet_Iic),
              Measure.dirac_apply' _ hs]
            by_cases hvs : v ∈ s <;> simp [hvz, hvs]
          · simp only [hvz, ↓reduceIte, Measure.dirac_apply' _ (hs.inter measurableSet_Iic)]
            simp [hvz]
        rw [hrestrict, lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure]
        simp_rw [lintegral_dirac' _ hg]
        have hsplit_sum : ∑ v ∈ V.filter (· ≤ z), g v = ∑ v ∈ V.filter (· < z), g v + g z := by
          have hpart : V.filter (· ≤ z) = insert z (V.filter (· < z)) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert]
            refine ⟨fun ⟨hv, hvz⟩ ↦ ?_,
              fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hz_in, heq ▸ le_rfl⟩) fun ⟨hv, hlt⟩ ↦ ⟨hv, hlt.le⟩⟩
            rcases eq_or_lt_of_le hvz with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hv, hlt⟩
          rw [hpart, Finset.sum_insert (fun h ↦ (Finset.mem_filter.mp h).2.false), add_comm]
        rw [hsplit_sum, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hcard_top))
            (Or.inl (ENNReal.inv_ne_top.mpr hcard_ne)),
          inv_inv, mul_comm (V.card : ℝ≥0∞), mul_assoc, ← mul_assoc (V.card : ℝ≥0∞),
          ENNReal.mul_inv_cancel hcard_ne hcard_top, one_mul]
      set q : ℝ := max (0 : ℝ) (min 1 (b z))
      have hq0 : 0 ≤ q := clamp_nonneg (b z)
      have hq1 : q ≤ 1 := clamp_le_one (b z)
      have hBq : B ≤ q := le_clamp_of_le hB1 (hb_ge z hz_gt)
      have h1h : (1 : ℝ) ≤ harmonic (rank z) := one_le_harmonic_of_pos hj_pos
      have hh1 : 0 ≤ (1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) :=
        mul_nonneg (div_nonneg zero_le_one hB0.le)
          (sub_nonneg.mpr (by nlinarith [show (1 : ℝ) ≤ rank z by exact_mod_cast hj_pos]))
      have hstep_real : 1 + (1 - q) * ((1 / B) * ((harmonic (rank z) : ℝ) + 1)) +
          q / (rank z + 1 : ℝ) * ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
            (1 / B) * ((harmonic (rank z) : ℝ) + 1)) ≤
          (1 / B) * ((harmonic (rank z) : ℝ) + 1) := by
        have hLHS_id : (1 - q) * ((1 / B) * ((harmonic (rank z) : ℝ) + 1)) +
              q / (rank z + 1 : ℝ) * ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
                (1 / B) * ((harmonic (rank z) : ℝ) + 1)) =
            (1 / B) * ((harmonic (rank z) : ℝ) + 1) - q / B := by
          field_simp [hB0.ne', (show (rank z : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [add_assoc, hLHS_id]
        linarith [(one_le_div hB0).mpr hBq]
      have hgz : g z = ENNReal.ofReal ((1 / B) * ((harmonic (rank z) : ℝ) + 1)) := by
        simp [g, not_le.mpr hz_gt, hz_in]
      have hqinv : (((rank z + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (rank z + 1 : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        push_cast; rfl
      have hmul_sum : ENNReal.ofReal (1 / (rank z + 1 : ℝ)) * (∑ v ∈ V.filter (· < z), g v + g z) ≤
          ENNReal.ofReal (1 / (rank z + 1 : ℝ) *
            ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
              (1 / B) * ((harmonic (rank z) : ℝ) + 1))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hh1 (hterm_nonneg (rank z))]
        gcongr
        exact hgz.le
      rw [weakHasStepKernel_apply, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, lintegral_dirac' _ hg, hjump_int]
      have hsub1 : ENNReal.ofReal (1 - q) * g z =
          ENNReal.ofReal ((1 - q) * ((1 / B) * ((harmonic (rank z) : ℝ) + 1))) := by
        rw [hgz, ENNReal.ofReal_mul (sub_nonneg.mpr hq1)]
      have hsub2 : ENNReal.ofReal q * (((rank z + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (∑ v ∈ V.filter (· < z), g v + g z)) ≤
          ENNReal.ofReal (q * (1 / (rank z + 1 : ℝ) *
            ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
              (1 / B) * ((harmonic (rank z) : ℝ) + 1)))) := by
        rw [hqinv, ENNReal.ofReal_mul hq0]; gcongr
      calc 1 + (ENNReal.ofReal (1 - q) * g z +
            ENNReal.ofReal q * (((rank z + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              (∑ v ∈ V.filter (· < z), g v + g z)))
          ≤ ENNReal.ofReal 1 +
              ENNReal.ofReal ((1 - q) * ((1 / B) * ((harmonic (rank z) : ℝ) + 1))) +
              ENNReal.ofReal (q * (1 / (rank z + 1 : ℝ) *
                ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
                  (1 / B) * ((harmonic (rank z) : ℝ) + 1)))) := by
            rw [ENNReal.ofReal_one, add_assoc, hsub1]; gcongr
        _ = ENNReal.ofReal (1 + (1 - q) * ((1 / B) * ((harmonic (rank z) : ℝ) + 1)) +
              q / (rank z + 1 : ℝ) * ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
                (1 / B) * ((harmonic (rank z) : ℝ) + 1))) := by
            have hnnA : 0 ≤ (1 - q) * ((1 / B) * ((harmonic (rank z) : ℝ) + 1)) :=
              mul_nonneg (sub_nonneg.mpr hq1) (hterm_nonneg (rank z))
            have hnnB : 0 ≤ q * (1 / (rank z + 1 : ℝ) *
                ((1 / B) * ((rank z : ℝ) * (harmonic (rank z) : ℝ) - 1) +
                  (1 / B) * ((harmonic (rank z) : ℝ) + 1))) :=
              mul_nonneg hq0 (mul_nonneg (by positivity) (add_nonneg hh1 (hterm_nonneg (rank z))))
            rw [← ENNReal.ofReal_add zero_le_one hnnA,
              ← ENNReal.ofReal_add (add_nonneg zero_le_one hnnA) hnnB]
            congr 1; ring
        _ ≤ g z := hgz ▸ ENNReal.ofReal_le_ofReal hstep_real
    · simp [g, not_le.mpr hz_gt, hz_in]
  rw [weakHasChainMeasure_def,
    show (fun ω : ℕ → ℝ ↦ ENat.toENNReal (firstBelowTime y₀ ω)) =
      fun ω ↦ ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.Iic y₀) 0 ω) from rfl,
    (weakHasStepKernel ρ hb).lintegral_hittingAfter_markovChainLaw_eq ρ measurableSet_Iic]
  have hρ_int : ∫⁻ y, (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ∂ρ ≤
      ENNReal.ofReal ((1 / B) * (1 + Real.log V.card - 1 / V.card)) := by
    change ∫⁻ y, (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y
        ∂(((V.card : ℝ≥0∞)⁻¹ • ∑ v ∈ V, Measure.dirac v) : Measure ℝ) ≤ _
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure]
    have hsum_le : ∑ v ∈ V, ∫⁻ y, (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y
        ∂Measure.dirac v ≤ ∑ v ∈ V, g v :=
      Finset.sum_le_sum fun v hv ↦ by
        rw [lintegral_dirac' _ (Kernel.measurable_meanSetHittingTime _ measurableSet_Iic)]
        exact hmean_le v hv
    have hgv_sum : ∑ v ∈ V, g v ≤
        ENNReal.ofReal ((1 / B) * ((V.card : ℝ) * Real.log V.card + V.card - 1)) := by
      let Vpos := V.filter (fun v ↦ y₀ < v)
      calc ∑ v ∈ V, g v
          = ∑ v ∈ Vpos, g v := by
            rw [← Finset.sum_filter_add_sum_filter_not V (fun v ↦ y₀ < v)]
            have h0 : ∑ v ∈ V.filter (fun v ↦ ¬ y₀ < v), g v = 0 :=
              Finset.sum_eq_zero fun v hv ↦ by simp [g, not_lt.mp (Finset.mem_filter.mp hv).2]
            rw [h0, add_zero]
        _ = ∑ v ∈ Vpos, ENNReal.ofReal ((1 / B) * ((harmonic (rank v) : ℝ) + 1)) :=
            Finset.sum_congr rfl fun v hv ↦ by
              have hv' := Finset.mem_filter.mp hv
              simp [g, not_le.mpr hv'.2, hv'.1]
        _ = ∑ i ∈ Vpos.image rank, ENNReal.ofReal ((1 / B) * ((harmonic i : ℝ) + 1)) := by
            rw [Finset.sum_image (fun v₁ hv₁ v₂ hv₂ h ↦ injOn_rank V
              (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 h)]
        _ ≤ ∑ i ∈ Finset.Ico 1 V.card,
              ENNReal.ofReal ((1 / B) * ((harmonic i : ℝ) + 1)) :=
            Finset.sum_le_sum_of_subset fun i hi ↦ by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
              obtain ⟨hvV, hvy⟩ := Finset.mem_filter.mp hv
              exact Finset.mem_Ico.mpr ⟨hrank_pos v hvV hvy, Finset.card_lt_card
                ⟨fun w hw ↦ (Finset.mem_filter.mp hw).1,
                  fun hsub ↦ (Finset.mem_filter.mp (hsub hvV)).2.false⟩⟩
        _ = ENNReal.ofReal (∑ i ∈ Finset.Ico 1 V.card, ((1 / B) * ((harmonic i : ℝ) + 1))) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nonneg i).symm
        _ ≤ ENNReal.ofReal ((1 / B) * ((V.card : ℝ) * Real.log V.card + V.card - 1)) := by
            rw [← Finset.mul_sum, harmonic_sum_Ico_add_one hcard_pos]
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hB0.le)
            have := harmonic_le_one_add_log V.card
            have : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
            nlinarith
    rw [show (V.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (V.card : ℝ)) from by
      rw [← ENNReal.ofReal_natCast, one_div,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hcard_pos)]]
    calc ENNReal.ofReal (1 / (V.card : ℝ)) * ∑ v ∈ V, ∫⁻ y,
          (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ∂Measure.dirac v
        ≤ ENNReal.ofReal (1 / (V.card : ℝ)) *
            ENNReal.ofReal ((1 / B) * ((V.card : ℝ) * Real.log V.card + V.card - 1)) := by
          gcongr; exact hsum_le.trans hgv_sum
      _ = ENNReal.ofReal ((1 / B) * (1 + Real.log V.card - 1 / V.card)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcard_real_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hcard_pos
          field_simp [hcard_real_pos.ne', hB0.ne']; ring
  have hlt_top : ∫⁻ y, (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ∂ρ < ⊤ :=
    hρ_int.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlt_top.ne, ?_⟩
  have hnn : 0 ≤ (1 / B) * (1 + Real.log V.card - 1 / V.card) := by
    have hcard1 : (1 : ℝ) ≤ V.card := by exact_mod_cast hcard_pos
    have hlog0 : 0 ≤ Real.log V.card := Real.log_nonneg hcard1
    have hinv1 : (1 : ℝ) / V.card ≤ 1 := div_le_one_of_le₀ hcard1 (by positivity)
    exact mul_nonneg (div_nonneg zero_le_one hB0.le) (by linarith)
  have hreal_int :
      (∫⁻ y, (weakHasStepKernel ρ hb).meanSetHittingTime (Set.Iic y₀) y ∂ρ).toReal ≤
        (1 / B) * (1 + Real.log V.card - 1 / V.card) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ_int
    rwa [ENNReal.toReal_ofReal hnn] at h
  have hcard_real_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hcard_pos
  have hneg : (0 : ℝ) < (1 / B) * (1 / V.card) := by positivity
  linarith [show (1 / B) * (1 + Real.log V.card - 1 / V.card) =
    1 / B + (1 / B) * Real.log V.card - (1 / B) * (1 / V.card) by ring]

private lemma ae_mem_markovChainLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {S : Set ℝ} (hS : MeasurableSet S)
    (hμ₀ : μ₀ Sᶜ = 0) (hκS : ∀ z ∈ S, κ z Sᶜ = 0) :
    ∀ᵐ ω ∂markovChainLaw μ₀ κ, ∀ n : ℕ, ω n ∈ S := by
  let P := markovChainLaw μ₀ κ
  refine ae_all_iff.mpr fun n ↦ ?_
  induction n with
  | zero =>
    have h0 : ∀ᵐ x ∂(P.map (fun ω : ℕ → ℝ ↦ ω 0)), x ∈ S := by
      rw [markovChainLaw_map_eval_zero, ae_iff]; exact hμ₀
    exact ae_of_ae_map (measurable_pi_apply (X := fun _ ↦ ℝ) 0).aemeasurable h0
  | succ n ih =>
    have _ : IsProbabilityMeasure (P.map (fun ω : ℕ → ℝ ↦ ω n)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (X := fun _ ↦ ℝ) n).aemeasurable).mpr inferInstance
    have hmem_n : ∀ᵐ x ∂(P.map (fun ω : ℕ → ℝ ↦ ω n)), x ∈ S :=
      (ae_map_iff (measurable_pi_apply (X := fun _ ↦ ℝ) n).aemeasurable hS).mpr ih
    have hpair : ∀ᵐ p ∂(P.map (fun ω : ℕ → ℝ ↦ (ω n, ω (n + 1)))), p.2 ∈ S := by
      rw [markovChainLaw_map_pair_succ]
      refine Measure.ae_compProd_of_ae_ae (hS.preimage measurable_snd) ?_
      filter_upwards [hmem_n] with x hx
      rw [ae_iff]; exact hκS x hx
    exact (ae_map_iff ((measurable_pi_apply (X := fun _ ↦ ℝ) n).prodMk
      (measurable_pi_apply (X := fun _ ↦ ℝ) (n + 1))).aemeasurable
      (hS.preimage measurable_snd)).mp hpair

/-- Inhomogeneous comparison against a homogeneous `markovChainLaw` (standard form, monotonicity
on `κA`). -/
theorem isStochasticallyDominated_inhomogeneousChain_markovChainLaw {μA₀ μB₀ : Measure ℝ}
    [IsProbabilityMeasure μA₀] [IsProbabilityMeasure μB₀]
    {κA : ℕ → Kernel ℝ ℝ} [∀ n, IsMarkovKernel (κA n)]
    {κB : Kernel ℝ ℝ} [IsMarkovKernel κB]
    {S : Set ℝ} (hS : MeasurableSet S)
    (hμA₀ : μA₀ Sᶜ = 0) (hμB₀ : μB₀ Sᶜ = 0)
    (hκAS : ∀ n, ∀ z ∈ S, κA n z Sᶜ = 0) (hκBS : ∀ z ∈ S, κB z Sᶜ = 0)
    (hinit : IsStochasticallyDominated μA₀ μB₀)
    (hdom : ∀ n, ∀ z ∈ S, IsStochasticallyDominated (κA n z) (κB z))
    (hmono : ∀ n, ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ →
      IsStochasticallyDominated (κA n z₁) (κA n z₂)) :
    ∀ k : ℕ, IsStochasticallyDominated
      ((inhomogeneousChainMeasure μA₀ κA).map fun ω ↦ ω k)
      ((markovChainLaw μB₀ κB).map fun ω ↦ ω k) := by
  let PA := inhomogeneousChainMeasure μA₀ κA
  let PB := markovChainLaw μB₀ κB
  have _ : IsProbabilityMeasure PA := isProbabilityMeasure_inhomogeneousChainMeasure μA₀ κA
  have hmemA := ae_mem_inhomogeneousChainMeasure μA₀ κA hS hμA₀ hκAS
  have hmemB := ae_mem_markovChainLaw hS hμB₀ hκBS
  intro k
  induction k with
  | zero => simpa [PA, PB, markovChainLaw_map_eval_zero] using hinit
  | succ k ih =>
    rw [map_eval_succ_inhomogeneousChainMeasure, markovChainLaw_map_eval_succ]
    have _ : IsProbabilityMeasure (PA.map fun ω ↦ ω k) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (X := fun _ ↦ ℝ) k).aemeasurable).mpr inferInstance
    have hAS : (PA.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemA.mono fun ω h ↦ by simpa using h k)
    have hBS : (PB.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemB.mono fun ω h ↦ by simpa using h k)
    exact isStochasticallyDominated_bind_of_dominates_of_monotoneOn ih hS hAS hBS (hdom k)
      (hmono k)

/-- Inhomogeneous comparison against a homogeneous `markovChainLaw` (symmetric form, monotonicity
on `κB`). -/
theorem isStochasticallyDominated_inhomogeneousChain_markovChainLaw_right {μA₀ μB₀ : Measure ℝ}
    [IsProbabilityMeasure μA₀] [IsProbabilityMeasure μB₀]
    {κA : ℕ → Kernel ℝ ℝ} [∀ n, IsMarkovKernel (κA n)]
    {κB : Kernel ℝ ℝ} [IsMarkovKernel κB]
    {S : Set ℝ} (hS : MeasurableSet S)
    (hμA₀ : μA₀ Sᶜ = 0) (hμB₀ : μB₀ Sᶜ = 0)
    (hκAS : ∀ n, ∀ z ∈ S, κA n z Sᶜ = 0) (hκBS : ∀ z ∈ S, κB z Sᶜ = 0)
    (hinit : IsStochasticallyDominated μA₀ μB₀)
    (hdom : ∀ n, ∀ z ∈ S, IsStochasticallyDominated (κA n z) (κB z))
    (hmono : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≤ z₂ →
      IsStochasticallyDominated (κB z₁) (κB z₂)) :
    ∀ k : ℕ, IsStochasticallyDominated
      ((inhomogeneousChainMeasure μA₀ κA).map fun ω ↦ ω k)
      ((markovChainLaw μB₀ κB).map fun ω ↦ ω k) := by
  let PA := inhomogeneousChainMeasure μA₀ κA
  let PB := markovChainLaw μB₀ κB
  have _ : IsProbabilityMeasure PA := isProbabilityMeasure_inhomogeneousChainMeasure μA₀ κA
  have hmemA := ae_mem_inhomogeneousChainMeasure μA₀ κA hS hμA₀ hκAS
  have hmemB := ae_mem_markovChainLaw hS hμB₀ hκBS
  intro k
  induction k with
  | zero => simpa [PA, PB, markovChainLaw_map_eval_zero] using hinit
  | succ k ih =>
    rw [map_eval_succ_inhomogeneousChainMeasure, markovChainLaw_map_eval_succ]
    have _ : IsProbabilityMeasure (PA.map fun ω ↦ ω k) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply (X := fun _ ↦ ℝ) k).aemeasurable).mpr inferInstance
    have hAS : (PA.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemA.mono fun ω h ↦ by simpa using h k)
    have hBS : (PB.map fun ω ↦ ω k) Sᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hS.compl]
      exact ae_iff.mp (hmemB.mono fun ω h ↦ by simpa using h k)
    exact isStochasticallyDominated_bind_of_dominates_of_monotoneOn_right ih hS hAS hBS (hdom k)
      hmono

end FiniteAndComparison

/-! ### 5. Non-Vacuity and Strict vs. Weak Separation Witnesses -/

section Witnesses

private noncomputable def twoPointUniform : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)

private lemma isProbabilityMeasure_twoPointUniform : IsProbabilityMeasure twoPointUniform := ⟨by
  rw [twoPointUniform, smul_apply, add_apply, smul_eq_mul, measure_univ,
    measure_univ, ← two_mul, mul_one]
  exact @ENNReal.inv_mul_cancel 2 (by norm_num) (by norm_num)⟩

private lemma twoPointUniform_apply_of_mem_of_notMem {s : Set ℝ} (hs : MeasurableSet s)
    (h0 : (0 : ℝ) ∈ s) (h1 : (1 : ℝ) ∉ s) : twoPointUniform s = 2⁻¹ := by
  rw [twoPointUniform, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem h0, Measure.dirac_apply' (1 : ℝ) hs, indicator_of_notMem h1,
    add_zero, mul_one]

private lemma twoPointUniform_apply_of_mem_of_mem {s : Set ℝ}
    (h0 : (0 : ℝ) ∈ s) (h1 : (1 : ℝ) ∈ s) : twoPointUniform s = 1 := by
  rw [twoPointUniform, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem h0, Measure.dirac_apply_of_mem h1, ← two_mul, mul_one]
  exact @ENNReal.inv_mul_cancel 2 (by norm_num) (by norm_num)

private lemma twoPointUniform_apply_of_notMem {s : Set ℝ} (hs : MeasurableSet s)
    (h0 : (0 : ℝ) ∉ s) (h1 : (1 : ℝ) ∉ s) : twoPointUniform s = 0 := by
  rw [twoPointUniform, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' (0 : ℝ) hs, Measure.dirac_apply' (1 : ℝ) hs,
    indicator_of_notMem h0, indicator_of_notMem h1, add_zero, mul_zero]

/-- Active witness on `{0, 1}` for
`one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le`:
uniform law `ρ = (1/2)(δ_0 + δ_1)`, `b ≡ 1/2`, target `y₀ = 0` (`p₀ = 1/2`, `B = 1/2`) has
strictly finite expected hitting time bounded below `2 + 2 log 2`. -/
theorem exists_strictHas_dirac_finite_hitting_lt :
    ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ) (b : ℝ → ℝ) (hb : Measurable b),
      ∀ [IsProbabilityMeasure ρ],
      (∫⁻ ω, ENat.toENNReal (firstBelowTime 0 ω) ∂strictHasChainMeasure ρ hb ≠ ⊤) ∧
      1 + (∫⁻ ω, ENat.toENNReal (firstBelowTime 0 ω) ∂strictHasChainMeasure ρ hb).toReal <
        2 + (1 / (1 / 2 : ℝ)) * Real.log 2 := by
  refine ⟨twoPointUniform, isProbabilityMeasure_twoPointUniform, fun _ ↦ 1 / 2,
    measurable_const, ?_⟩
  intro _
  have hρ₀ : (1 : ℝ) / (2 : ℕ) ≤ twoPointUniform.real (Set.Iic 0) := by
    rw [measureReal_def, twoPointUniform_apply_of_mem_of_notMem measurableSet_Iic
      (by norm_num) (by norm_num), ENNReal.toReal_inv]
    norm_num
  exact one_add_toReal_lintegral_firstBelowTime_strictHasChainMeasure_le_finite_card
    twoPointUniform measurable_const (by norm_num : 0 < (2 : ℕ)) hρ₀
    (B := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (fun _ _ ↦ le_rfl)

/-- Separation witness between strict and weak HAS: on the two-point uniform distribution
`ρ = (1/2)(δ_0 + δ_1)` with `b ≡ 1`, strict HAS hits `0` at time `0` or `1`, whereas weak HAS has
jump probability `1/2` of staying at `1`, giving strictly smaller `time-1` hitting probability. -/
theorem exists_weakHas_hitting_ge_strictHas :
    ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ) (b : ℝ → ℝ) (hb : Measurable b),
      ((weakHasChainMeasure ρ hb).map fun ω ↦ ω 1) (Set.Iic 0) <
        ((strictHasChainMeasure ρ hb).map fun ω ↦ ω 1) (Set.Iic 0) := by
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  let b : ℝ → ℝ := fun _ ↦ 1
  have hb : Measurable b := measurable_const
  refine ⟨twoPointUniform, isProbabilityMeasure_twoPointUniform, b, hb, ?_⟩
  have hb0 : max (0 : ℝ) (min 1 (b 0)) = 1 := by simp [b]
  have hb1 : max (0 : ℝ) (min 1 (b 1)) = 1 := by simp [b]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hW : ((weakHasChainMeasure twoPointUniform hb).map fun ω ↦ ω 1) (Set.Iic 0) =
      (3 : ℝ≥0∞) / 4 := by
    rw [weakHasChainMeasure_def, markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero,
      Measure.bind_apply measurableSet_Iic (weakHasStepKernel twoPointUniform hb).aemeasurable]
    nth_rw 1 [twoPointUniform]
    rw [lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ ((weakHasStepKernel twoPointUniform hb).measurable_coe measurableSet_Iic),
      lintegral_dirac' _ ((weakHasStepKernel twoPointUniform hb).measurable_coe measurableSet_Iic)]
    have h0_val : weakHasStepKernel twoPointUniform hb 0 (Set.Iic 0) = 1 := by
      have hρ0 : 0 < twoPointUniform.real (Set.Iic 0) := by
        rw [measureReal_def, twoPointUniform_apply_of_mem_of_notMem measurableSet_Iic
          (by norm_num) (by norm_num), ENNReal.toReal_inv]; norm_num
      rw [weakHasStepKernel_apply, hb0, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_smul, zero_add, one_smul, weakHasJumpKernel_apply twoPointUniform hρ0,
        weakCondMeasure_def, ProbabilityTheory.cond_apply measurableSet_Iic, Set.inter_self,
        twoPointUniform_apply_of_mem_of_notMem measurableSet_Iic (by norm_num) (by norm_num),
        inv_inv]
      exact @ENNReal.mul_inv_cancel 2 (by norm_num) (by norm_num)
    have h1_val : weakHasStepKernel twoPointUniform hb 1 (Set.Iic 0) = 2⁻¹ := by
      have hρ1 : 0 < twoPointUniform.real (Set.Iic 1) := by
        rw [measureReal_def, twoPointUniform_apply_of_mem_of_mem (by norm_num) (by norm_num),
          ENNReal.toReal_one]; norm_num
      rw [weakHasStepKernel_apply, hb1, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_smul, zero_add, one_smul, weakHasJumpKernel_apply twoPointUniform hρ1,
        weakCondMeasure_def, ProbabilityTheory.cond_apply measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr zero_le_one),
        twoPointUniform_apply_of_mem_of_mem (by norm_num) (by norm_num), inv_one, one_mul,
        twoPointUniform_apply_of_mem_of_notMem measurableSet_Iic (by norm_num) (by norm_num)]
    rw [h0_val, h1_val, smul_eq_mul, hhalf, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 2 : ℝ) * (1 + 1 / 2) = 3 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hS : ((strictHasChainMeasure twoPointUniform hb).map fun ω ↦ ω 1) (Set.Iic 0) = 1 := by
    rw [strictHasChainMeasure_def, markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero,
      Measure.bind_apply measurableSet_Iic (strictHasStepKernel twoPointUniform hb).aemeasurable]
    nth_rw 1 [twoPointUniform]
    rw [lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _
        ((strictHasStepKernel twoPointUniform hb).measurable_coe measurableSet_Iic),
      lintegral_dirac' _
        ((strictHasStepKernel twoPointUniform hb).measurable_coe measurableSet_Iic)]
    have h0_val : strictHasStepKernel twoPointUniform hb 0 (Set.Iic 0) = 1 := by
      have hnot :
          ¬ (IsProbabilityMeasure twoPointUniform ∧ 0 < twoPointUniform.real (Set.Iio 0)) := by
        rintro ⟨_, hlt⟩
        rw [measureReal_def, twoPointUniform_apply_of_notMem measurableSet_Iio
          (by norm_num) (by norm_num), ENNReal.toReal_zero] at hlt
        exact hlt.false
      rw [strictHasStepKernel_apply, hb0, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_smul, zero_add, one_smul, strictHasJumpKernel_apply_of_not twoPointUniform hnot,
        Measure.dirac_apply_of_mem (by norm_num : (0 : ℝ) ∈ Set.Iic 0)]
    have h1_val : strictHasStepKernel twoPointUniform hb 1 (Set.Iic 0) = 1 := by
      have hρ1 : 0 < twoPointUniform.real (Set.Iio 1) := by
        rw [measureReal_def, twoPointUniform_apply_of_mem_of_notMem measurableSet_Iio
          (by norm_num) (by norm_num), ENNReal.toReal_inv]; norm_num
      rw [strictHasStepKernel_apply, hb1, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_one,
        zero_smul, zero_add, one_smul, strictHasJumpKernel_apply twoPointUniform hρ1,
        strictCondMeasure_def, ProbabilityTheory.cond_apply measurableSet_Iio,
        twoPointUniform_apply_of_mem_of_notMem measurableSet_Iio (by norm_num) (by norm_num),
        twoPointUniform_apply_of_mem_of_notMem (measurableSet_Iio.inter measurableSet_Iic)
          (by norm_num) (by norm_num), inv_inv]
      exact @ENNReal.mul_inv_cancel 2 (by norm_num) (by norm_num)
    rw [h0_val, h1_val, ← two_mul, smul_eq_mul, mul_one]
    exact @ENNReal.inv_mul_cancel 2 (by norm_num) (by norm_num)
  rw [hW, hS]
  rw [show (3 : ℝ≥0∞) / 4 = ENNReal.ofReal (3 / 4) from by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

end Witnesses

end PaperLib.ProbabilityTheory
