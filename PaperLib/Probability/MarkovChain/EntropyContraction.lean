module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Entropy Contraction for Markov Kernels, Discrete Adjoints, and Polarized Walks

This module develops relative-entropy contraction for Markov transition kernels, discrete
time-reversal adjoints on finite state spaces, and the polarized down-up Markov chain on
hypercube subsets:

1. **Entropy contraction and mixing times**:
   `ProbabilityTheory.Kernel.SatisfiesEntropyContraction` with rate `ρ`, non-contraction at rate
   `0` via data processing (`ProbabilityTheory.Kernel.satisfiesEntropyContraction_zero`), rate
   monotonicity, submultiplicativity of contraction defects under kernel composition
   (`ProbabilityTheory.Kernel.SatisfiesEntropyContraction.comp`), exponential decay along powers
   preserving a stationary measure (`ProbabilityTheory.Kernel.SatisfiesEntropyContraction.pow`),
   single-start total-variation mixing times (`ProbabilityTheory.Kernel.mixingTimeFrom`), and
   `Bool` separation witnesses for constant and identity kernels.
2. **Finite-state discrete adjoint (time-reversal) kernels**:
   `ProbabilityTheory.Kernel.discreteAdjoint` with Markovianity, detailed-balance / Bayes law
   (`ProbabilityTheory.Kernel.discreteAdjoint_bayes`), and pushforward inversion
   (`ProbabilityTheory.Kernel.discreteAdjoint_comp_pushforward`).
3. **Hypercube wedges, slices, and the polarized down-up walk**:
   `ProbabilityTheory.hypercubeWedge`, `ProbabilityTheory.hypercubeSlice`,
   `ProbabilityTheory.subsetWedge`, `ProbabilityTheory.subsetSlice`, the coordinate-flip
   equivalence `ProbabilityTheory.boolToSubsetEquiv`, the stochastic down operator
   `ProbabilityTheory.polarDownMatrix` and `ProbabilityTheory.polarDownKernel`, its adjoint up
   kernel `ProbabilityTheory.polarUpKernel`, and the stationary composite chain
   `ProbabilityTheory.polarizedWalkKernel`.

## Main declarations

* `ProbabilityTheory.Kernel.SatisfiesEntropyContraction`,
  `ProbabilityTheory.Kernel.satisfiesEntropyContraction_def`,
  `ProbabilityTheory.Kernel.satisfiesEntropyContraction_iff`,
  `ProbabilityTheory.Kernel.satisfiesEntropyContraction_zero`,
  `ProbabilityTheory.Kernel.SatisfiesEntropyContraction.mono`,
  `ProbabilityTheory.Kernel.SatisfiesEntropyContraction.comp`,
  `ProbabilityTheory.Kernel.SatisfiesEntropyContraction.pow`.
* `ProbabilityTheory.Kernel.tvMixingTimeFrom`,
  `ProbabilityTheory.Kernel.tvMixingTimeFrom_def`,
  `ProbabilityTheory.Kernel.tvMixingTimeFrom_le_of_tvDist_le`,
  `ProbabilityTheory.Kernel.tvMixingTimeFrom_zero_of_tvDist_le`,
  `ProbabilityTheory.Kernel.tvDist_tvMixingTimeFrom_le`.
* `ProbabilityTheory.Kernel.uniformBoolMeasure`,
  `ProbabilityTheory.Kernel.satisfiesEntropyContraction_const`,
  `ProbabilityTheory.Kernel.satisfiesEntropyContraction_const_uniformBool`,
  `ProbabilityTheory.Kernel.not_satisfiesEntropyContraction_id_uniformBool`.
* `ProbabilityTheory.Kernel.discreteAdjoint`,
  `ProbabilityTheory.Kernel.discreteAdjoint_def`,
  `ProbabilityTheory.Kernel.discreteAdjoint_apply`,
  `ProbabilityTheory.Kernel.discreteAdjoint_apply_singleton`,
  `ProbabilityTheory.Kernel.isMarkovKernel_discreteAdjoint`,
  `ProbabilityTheory.Kernel.discreteAdjoint_bayes`,
  `ProbabilityTheory.Kernel.discreteAdjoint_comp_pushforward`.
* `ProbabilityTheory.hypercubeWedge`, `ProbabilityTheory.hypercubeSlice`,
  `ProbabilityTheory.subsetWedge`, `ProbabilityTheory.subsetSlice`,
  `ProbabilityTheory.boolToSubsetEquiv`,
  `ProbabilityTheory.card_boolToSubsetEquiv_eq_hammingDist`,
  `ProbabilityTheory.map_hypercubeWedge_eq_subsetWedge`,
  `ProbabilityTheory.map_hypercubeSlice_eq_subsetSlice`.
* `ProbabilityTheory.polarDownMatrix`, `ProbabilityTheory.isStochasticMatrix_polarDownMatrix`,
  `ProbabilityTheory.polarDownNNRealMatrix`, `ProbabilityTheory.polarDownKernel`,
  `ProbabilityTheory.polarDownKernel_def`, `ProbabilityTheory.isMarkovKernel_polarDownKernel`,
  `ProbabilityTheory.polarUpKernel`, `ProbabilityTheory.polarizedWalkKernel`,
  `ProbabilityTheory.isMarkovKernel_polarizedWalkKernel`,
  `ProbabilityTheory.invariant_polarizedWalkKernel`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Entropy contraction and mixing times for Markov kernels -/

namespace Kernel

section EntropyContraction

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- A kernel `κ : Kernel α β` satisfies relative-entropy contraction at rate `ρ` with respect
to a reference measure `μ` if for every probability measure `ν ≪ μ`,
`D(κ ∘ₘ ν ‖ κ ∘ₘ μ) ≤ ENNReal.ofReal (1 - ρ) * D(ν ‖ μ)`. -/
def SatisfiesEntropyContraction (κ : Kernel α β) (μ : Measure α) (ρ : ℝ) : Prop :=
  ∀ (ν : Measure α) [IsProbabilityMeasure ν], ν ≪ μ →
    InformationTheory.klDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤
      ENNReal.ofReal (1 - ρ) * InformationTheory.klDiv ν μ

/-- Definitional equality for `SatisfiesEntropyContraction`. -/
theorem satisfiesEntropyContraction_def (κ : Kernel α β) (μ : Measure α) (ρ : ℝ) :
    κ.SatisfiesEntropyContraction μ ρ =
      ∀ (ν : Measure α) [IsProbabilityMeasure ν], ν ≪ μ →
        InformationTheory.klDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤
          ENNReal.ofReal (1 - ρ) * InformationTheory.klDiv ν μ :=
  rfl

/-- Unfolding equivalence for `SatisfiesEntropyContraction`. -/
@[simp]
theorem satisfiesEntropyContraction_iff (κ : Kernel α β) (μ : Measure α) (ρ : ℝ) :
    κ.SatisfiesEntropyContraction μ ρ ↔
      ∀ (ν : Measure α) [IsProbabilityMeasure ν], ν ≪ μ →
        InformationTheory.klDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤
          ENNReal.ofReal (1 - ρ) * InformationTheory.klDiv ν μ :=
  Iff.rfl

/-- Every Markov kernel satisfies entropy contraction at rate `0` with respect to any finite
measure, by the data-processing inequality for Kullback–Leibler divergence. -/
theorem satisfiesEntropyContraction_zero (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsFiniteMeasure μ] :
    κ.SatisfiesEntropyContraction μ 0 := by
  intro ν _ _
  simpa only [sub_zero, ENNReal.ofReal_one, one_mul] using
    InformationTheory.klDiv_comp_right_le ν μ κ

/-- Entropy contraction is antitone in the contraction rate `ρ`: larger contraction rates imply
smaller ones. -/
theorem SatisfiesEntropyContraction.mono {κ : Kernel α β} {μ : Measure α} {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (h : κ.SatisfiesEntropyContraction μ ρ₂) :
    κ.SatisfiesEntropyContraction μ ρ₁ := by
  intro ν hν hνμ
  refine (h ν hνμ).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hρ 1)

/-- Composition of contracting kernels multiplies contraction defects `(1 - ρ₁)` and `(1 - ρ₂)`
whenever `ρ₁ ≤ 1` and `ρ₂ ≤ 1`. -/
theorem SatisfiesEntropyContraction.comp {κ : Kernel α β} {η : Kernel β γ} [IsMarkovKernel κ]
    {μ : Measure α} {ρ₁ ρ₂ : ℝ} (hκ : κ.SatisfiesEntropyContraction μ ρ₁)
    (hη : η.SatisfiesEntropyContraction (κ ∘ₘ μ) ρ₂) (hρ₁ : ρ₁ ≤ 1) (hρ₂ : ρ₂ ≤ 1) :
    (η ∘ₖ κ).SatisfiesEntropyContraction μ (1 - (1 - ρ₁) * (1 - ρ₂)) := by
  intro ν _ hνμ
  rw [← Measure.comp_assoc, ← Measure.comp_assoc]
  have hcomp_ac : κ ∘ₘ ν ≪ κ ∘ₘ μ := hνμ.comp_right κ
  calc
    InformationTheory.klDiv (η ∘ₘ (κ ∘ₘ ν)) (η ∘ₘ (κ ∘ₘ μ))
        ≤ ENNReal.ofReal (1 - ρ₂) * InformationTheory.klDiv (κ ∘ₘ ν) (κ ∘ₘ μ) :=
      hη (κ ∘ₘ ν) hcomp_ac
    _ ≤ ENNReal.ofReal (1 - ρ₂) * (ENNReal.ofReal (1 - ρ₁) * InformationTheory.klDiv ν μ) :=
      mul_le_mul_of_nonneg_left (hκ ν hνμ) zero_le
    _ = (ENNReal.ofReal (1 - ρ₂) * ENNReal.ofReal (1 - ρ₁)) * InformationTheory.klDiv ν μ :=
      (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (1 - (1 - (1 - ρ₁) * (1 - ρ₂))) * InformationTheory.klDiv ν μ := by
      have h1 : 0 ≤ 1 - ρ₁ := sub_nonneg.mpr hρ₁
      have h2 : 0 ≤ 1 - ρ₂ := sub_nonneg.mpr hρ₂
      have hmul : ENNReal.ofReal (1 - ρ₂) * ENNReal.ofReal (1 - ρ₁) =
          ENNReal.ofReal ((1 - ρ₂) * (1 - ρ₁)) := by
        rw [ENNReal.ofReal_eq_coe_nnreal h2, ENNReal.ofReal_eq_coe_nnreal h1,
          ENNReal.ofReal_eq_coe_nnreal (mul_nonneg h2 h1), ← ENNReal.coe_mul]
        congr 1
      rw [hmul]
      congr 2
      ring

/-- Iterating a `μ`-invariant Markov kernel with entropy contraction rate `ρ ≤ 1` for `t` steps
yields entropy contraction rate `1 - (1 - ρ) ^ t`. -/
theorem SatisfiesEntropyContraction.pow_contraction {κ : Kernel α α} [IsMarkovKernel κ]
    {μ : Measure α} {ρ : ℝ} (hκ : κ.SatisfiesEntropyContraction μ ρ)
    (hinv : κ.Invariant μ) (hρ : ρ ≤ 1) (t : ℕ) :
    (κ ^ t).SatisfiesEntropyContraction μ (1 - (1 - ρ) ^ t) := by
  induction t with
  | zero =>
    intro ν _ _
    simp only [pow_zero, Kernel.one_def, Measure.id_comp, sub_self, sub_zero,
      ENNReal.ofReal_one, one_mul, le_rfl]
  | succ t ih =>
    rw [Kernel.pow_add, pow_one]
    have h1 : 1 - (1 - ρ) ^ t ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hρ) t)
    have hcomp := hκ.comp (by simpa only [hinv.def] using ih) hρ h1
    have hrate : 1 - (1 - ρ) * (1 - (1 - (1 - ρ) ^ t)) = 1 - (1 - ρ) ^ (t + 1) := by ring
    rwa [hrate] at hcomp

/-- Exponential decay of relative entropy along powers of a `μ`-invariant Markov kernel
satisfying entropy contraction at rate `ρ ≤ 1`. -/
theorem SatisfiesEntropyContraction.pow {κ : Kernel α α} [IsMarkovKernel κ]
    {μ : Measure α} {ρ : ℝ} (hκ : κ.SatisfiesEntropyContraction μ ρ)
    (hinv : κ.Invariant μ) (hρ : ρ ≤ 1) (t : ℕ) (ν : Measure α)
    [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    InformationTheory.klDiv ((κ ^ t) ∘ₘ ν) μ ≤
      ENNReal.ofReal ((1 - ρ) ^ t) * InformationTheory.klDiv ν μ := by
  have h := (hκ.pow_contraction hinv hρ t) ν hνμ
  rw [hinv.pow_comp t] at h
  simpa only [sub_sub_cancel] using h

/-- First step `t` at which the total-variation distance between `(κ ^ t) ∘ₘ ν` and `μ` is at
most `ε`. -/
noncomputable def tvMixingTimeFrom (κ : Kernel α α) (μ ν : Measure α) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | MeasureTheory.tvDist ((κ ^ t) ∘ₘ ν) μ ≤ ε}

/-- Definitional equality for `tvMixingTimeFrom`. -/
theorem tvMixingTimeFrom_def (κ : Kernel α α) (μ ν : Measure α) (ε : ℝ) :
    κ.tvMixingTimeFrom μ ν ε = sInf {t : ℕ | MeasureTheory.tvDist ((κ ^ t) ∘ₘ ν) μ ≤ ε} :=
  rfl

/-- Upper bound criterion for `tvMixingTimeFrom`: if `tvDist ((κ ^ t) ∘ₘ ν) μ ≤ ε`, then
`κ.tvMixingTimeFrom μ ν ε ≤ t`. -/
theorem tvMixingTimeFrom_le_of_tvDist_le (κ : Kernel α α) (μ ν : Measure α) {ε : ℝ} {t : ℕ}
    (ht : MeasureTheory.tvDist ((κ ^ t) ∘ₘ ν) μ ≤ ε) :
    κ.tvMixingTimeFrom μ ν ε ≤ t :=
  Nat.sInf_le ht

/-- If the initial total-variation distance `tvDist ν μ` is already at most `ε`, then
`κ.tvMixingTimeFrom μ ν ε = 0`. -/
theorem tvMixingTimeFrom_zero_of_tvDist_le (κ : Kernel α α) (μ ν : Measure α) {ε : ℝ}
    (h0 : MeasureTheory.tvDist ν μ ≤ ε) :
    κ.tvMixingTimeFrom μ ν ε = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  simpa only [Set.mem_ofPred_eq, pow_zero, Kernel.one_def, Measure.id_comp] using h0

/-- Attainment of the total-variation mixing threshold at `κ.tvMixingTimeFrom μ ν ε` whenever
some step achieves distance at most `ε`. -/
theorem tvDist_tvMixingTimeFrom_le (κ : Kernel α α) (μ ν : Measure α) {ε : ℝ}
    (h : ∃ t : ℕ, MeasureTheory.tvDist ((κ ^ t) ∘ₘ ν) μ ≤ ε) :
    MeasureTheory.tvDist ((κ ^ κ.tvMixingTimeFrom μ ν ε) ∘ₘ ν) μ ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | MeasureTheory.tvDist ((κ ^ t) ∘ₘ ν) μ ≤ ε}.Nonempty from h)

end EntropyContraction

section BoolWitnesses

/-- Uniform probability measure on `Bool`, assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

/-- Definitional equality for `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure = (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false :=
  rfl

instance isProbabilityMeasure_uniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  rw [uniformBoolMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num,
    one_smul]

/-- Any constant probability kernel `Kernel.const α μ` satisfies entropy contraction at rate
`1` with respect to `μ`. -/
theorem satisfiesEntropyContraction_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (Kernel.const α μ).SatisfiesEntropyContraction μ 1 := by
  intro ν _ _
  have hcomp : ∀ (π : Measure α) [IsProbabilityMeasure π], Kernel.const α μ ∘ₘ π = μ := by
    intro π _
    rw [Measure.comp_eq_comp_const_apply, Kernel.const_comp', Kernel.const_apply]
  rw [hcomp ν, hcomp μ, InformationTheory.klDiv_self μ]
  exact zero_le

/-- Positive witness: the constant kernel `Kernel.const Bool uniformBoolMeasure` satisfies
entropy contraction at rate `1` with respect to `uniformBoolMeasure`. -/
theorem satisfiesEntropyContraction_const_uniformBool :
    (Kernel.const Bool uniformBoolMeasure).SatisfiesEntropyContraction uniformBoolMeasure 1 :=
  satisfiesEntropyContraction_const uniformBoolMeasure

/-- Negative witness: `Kernel.id : Kernel Bool Bool` fails entropy contraction with respect to
`uniformBoolMeasure` for every strictly positive rate `ρ > 0`. -/
theorem not_satisfiesEntropyContraction_id_uniformBool {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ (Kernel.id : Kernel Bool Bool).SatisfiesEntropyContraction uniformBoolMeasure ρ := by
  intro hcon
  have hac : Measure.dirac true ≪ uniformBoolMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [uniformBoolMeasure_def, add_apply, smul_apply, smul_apply,
      add_eq_zero, smul_eq_zero, smul_eq_zero] at hs
    rcases hs.1 with hzero | hdir
    · exfalso
      have : (2⁻¹ : ℝ≥0) ≠ 0 := by norm_num
      exact this hzero
    · exact hdir
  have hineq := hcon (Measure.dirac true) hac
  rw [Measure.id_comp, Measure.id_comp, uniformBoolMeasure_def,
    InformationTheory.klDiv_dirac_midpoint_of_ne (by decide : (true : Bool) ≠ false)] at hineq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_pos : 0 < ENNReal.ofReal (Real.log 2) := ENNReal.ofReal_pos.mpr hlog2_pos
  have hlt1 : ENNReal.ofReal (1 - ρ) < 1 :=
    ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 hρ)
  have hstrict :
      ENNReal.ofReal (1 - ρ) * ENNReal.ofReal (Real.log 2) < ENNReal.ofReal (Real.log 2) := by
    simpa only [one_mul] using
      ENNReal.mul_lt_mul_left hkl_pos.ne' ENNReal.ofReal_ne_top hlt1
  exact (not_le_of_gt hstrict) hineq

end BoolWitnesses

/-! ### 2. Finite-state discrete adjoint (time-reversal) kernel -/

section DiscreteAdjoint

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma comp_singleton_eq_sum {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) (y : β) :
    (κ ∘ₘ μ) {y} = ∑ x : α, μ {x} * κ x {y} := by
  rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Time-reversal (Bayes) adjoint kernel `κ.discreteAdjoint μ : Kernel β α` of a kernel
`κ : Kernel α β` with respect to a prior measure `μ : Measure α`. On atoms `y` with
`(κ ∘ₘ μ) {y} = 0`, it defaults to `μ`. -/
noncomputable def discreteAdjoint {α β : Type*}
    [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) : Kernel β α :=
  Kernel.ofFunOfCountable fun y ↦
    if (κ ∘ₘ μ) {y} = 0 then μ
    else ∑ x : α, ((μ {x} * κ x {y}) / (κ ∘ₘ μ) {y}) • Measure.dirac x

/-- Definitional equality for `discreteAdjoint`. -/
theorem discreteAdjoint_def {α β : Type*}
    [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) :
    κ.discreteAdjoint μ =
      Kernel.ofFunOfCountable fun y ↦
        if (κ ∘ₘ μ) {y} = 0 then μ
        else ∑ x : α, ((μ {x} * κ x {y}) / (κ ∘ₘ μ) {y}) • Measure.dirac x :=
  rfl

/-- Row measure evaluation of `discreteAdjoint`. -/
theorem discreteAdjoint_apply {α β : Type*}
    [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) (y : β) :
    κ.discreteAdjoint μ y =
      if (κ ∘ₘ μ) {y} = 0 then μ
      else ∑ x : α, ((μ {x} * κ x {y}) / (κ ∘ₘ μ) {y}) • Measure.dirac x :=
  rfl

/-- Singleton transition mass of `κ.discreteAdjoint μ`. -/
@[simp]
theorem discreteAdjoint_apply_singleton {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) (y : β) (x : α) :
    κ.discreteAdjoint μ y {x} =
      if (κ ∘ₘ μ) {y} = 0 then μ {x} else (μ {x} * κ x {y}) / (κ ∘ₘ μ) {y} := by
  rw [discreteAdjoint_apply]
  split_ifs with hy
  · rfl
  · rw [finset_sum_measure_apply, Finset.sum_eq_single x]
    · simp [smul_apply, smul_eq_mul]
    · intro x' _ hx'
      simp [smul_apply, smul_eq_mul, Measure.dirac_apply' x' (measurableSet_singleton x), hx']
    · intro hx
      exact absurd (Finset.mem_univ x) hx

/-- The discrete adjoint of a Markov kernel with respect to a probability measure is a Markov
kernel. -/
instance isMarkovKernel_discreteAdjoint {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    IsMarkovKernel (κ.discreteAdjoint μ) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [discreteAdjoint_apply]
  split_ifs with hy
  · exact measure_univ
  · rw [finset_sum_measure_apply]
    simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one, div_eq_mul_inv,
      ← Finset.sum_mul, ← comp_singleton_eq_sum μ κ y, ← div_eq_mul_inv]
    exact ENNReal.div_self hy (measure_ne_top (κ ∘ₘ μ) {y})

/-- Detailed balance / Bayes rule for the discrete adjoint kernel:
`(κ ∘ₘ μ) {y} * (κ.discreteAdjoint μ y {x}) = μ {x} * κ x {y}`. -/
theorem discreteAdjoint_bayes {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (x : α) (y : β) :
    (κ ∘ₘ μ) {y} * (κ.discreteAdjoint μ y {x}) = μ {x} * κ x {y} := by
  by_cases hy : (κ ∘ₘ μ) {y} = 0
  · rw [hy, zero_mul]
    have hsum : ∑ x' : α, μ {x'} * κ x' {y} = 0 := by
      rw [← comp_singleton_eq_sum μ κ y, hy]
    exact ((Finset.sum_eq_zero_iff.mp hsum) x (Finset.mem_univ x)).symm
  · rw [discreteAdjoint_apply_singleton, ite_eq_right hy]
    exact ENNReal.mul_div_cancel' (fun h ↦ (hy h).elim)
      (fun h ↦ absurd h (measure_ne_top (κ ∘ₘ μ) {y}))

/-- Pushing forward `κ ∘ₘ μ` along `κ.discreteAdjoint μ` recovers `μ`. -/
theorem discreteAdjoint_comp_pushforward {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    κ.discreteAdjoint μ ∘ₘ (κ ∘ₘ μ) = μ := by
  apply Measure.ext_iff_singleton.mpr
  intro x
  rw [comp_singleton_eq_sum (κ ∘ₘ μ) (κ.discreteAdjoint μ) x]
  simp_rw [discreteAdjoint_bayes μ κ x]
  rw [← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]

end DiscreteAdjoint

end Kernel

/-! ### 3. Hypercube wedges, slices, and the polarized down-up walk -/

section HypercubeWedgesSlices

/-- The `k`-wedge in the `n`-dimensional Boolean hypercube centered at `x₀`, defined as the
Hamming ball `TauCeti.hammingBall x₀ k`. -/
noncomputable def hypercubeWedge {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) : Finset (Fin n → Bool) :=
  TauCeti.hammingBall x₀ k

/-- Definitional equality for `hypercubeWedge`. -/
theorem hypercubeWedge_def {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) :
    hypercubeWedge x₀ k = TauCeti.hammingBall x₀ k :=
  rfl

/-- The `k`-slice (Hamming sphere) in the `n`-dimensional Boolean hypercube centered at `x₀`,
defined as `TauCeti.hammingSphere x₀ k`. -/
noncomputable def hypercubeSlice {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) : Finset (Fin n → Bool) :=
  TauCeti.hammingSphere x₀ k

/-- Definitional equality for `hypercubeSlice`. -/
theorem hypercubeSlice_def {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) :
    hypercubeSlice x₀ k = TauCeti.hammingSphere x₀ k :=
  rfl

/-- The `k`-wedge of subsets of `Fin n`, consisting of all `s : Finset (Fin n)` with
`s.card ≤ k`. -/
def subsetWedge (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun s ↦ s.card ≤ k

/-- Definitional equality for `subsetWedge`. -/
theorem subsetWedge_def (n k : ℕ) :
    subsetWedge n k = Finset.univ.filter fun s : Finset (Fin n) ↦ s.card ≤ k :=
  rfl

/-- The `k`-slice (uniform family) of subsets of `Fin n`, consisting of all `k`-element
subsets `Finset.powersetCard k Finset.univ`. -/
def subsetSlice (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard k Finset.univ

/-- Definitional equality for `subsetSlice`. -/
theorem subsetSlice_def (n k : ℕ) :
    subsetSlice n k = Finset.powersetCard k Finset.univ :=
  rfl

/-- Bijection between `Fin n → Bool` and `Finset (Fin n)` centered at `x₀`, mapping `x` to
the set of coordinates `{i | x i ≠ x₀ i}` where `x` differs from `x₀`. -/
def boolToSubsetEquiv {n : ℕ} (x₀ : Fin n → Bool) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i ↦ x i ≠ x₀ i
  invFun s i := if i ∈ s then !x₀ i else x₀ i
  left_inv x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> cases x₀ i <;> simp
  right_inv s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s <;> simp [hi]

/-- Forward application formula for `boolToSubsetEquiv`. -/
@[simp]
theorem boolToSubsetEquiv_apply {n : ℕ} (x₀ x : Fin n → Bool) :
    boolToSubsetEquiv x₀ x = Finset.univ.filter fun i ↦ x i ≠ x₀ i :=
  rfl

/-- Inverse application formula for `boolToSubsetEquiv`. -/
@[simp]
theorem boolToSubsetEquiv_symm_apply {n : ℕ} (x₀ : Fin n → Bool) (s : Finset (Fin n))
    (i : Fin n) :
    (boolToSubsetEquiv x₀).symm s i = if i ∈ s then !x₀ i else x₀ i :=
  rfl

/-- Membership characterization for `hypercubeWedge`. -/
@[simp]
theorem mem_hypercubeWedge_iff {n : ℕ} {x₀ x : Fin n → Bool} {k : ℕ} :
    x ∈ hypercubeWedge x₀ k ↔ hammingDist x₀ x ≤ k :=
  TauCeti.mem_hammingBall

/-- Membership characterization for `hypercubeSlice`. -/
@[simp]
theorem mem_hypercubeSlice_iff {n : ℕ} {x₀ x : Fin n → Bool} {k : ℕ} :
    x ∈ hypercubeSlice x₀ k ↔ hammingDist x₀ x = k :=
  TauCeti.mem_hammingSphere

/-- The center `x₀` always belongs to `hypercubeWedge x₀ k`. -/
theorem self_mem_hypercubeWedge {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) :
    x₀ ∈ hypercubeWedge x₀ k :=
  TauCeti.self_mem_hammingBall x₀ k

/-- Every `k`-slice `hypercubeSlice x₀ k` is contained in `hypercubeWedge x₀ k`. -/
theorem hypercubeSlice_subset_hypercubeWedge {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) :
    hypercubeSlice x₀ k ⊆ hypercubeWedge x₀ k := by
  intro x hx
  rw [mem_hypercubeWedge_iff]
  exact le_of_eq (mem_hypercubeSlice_iff.mp hx)

/-- Membership characterization for `subsetWedge`. -/
@[simp]
theorem mem_subsetWedge_iff {n k : ℕ} {s : Finset (Fin n)} :
    s ∈ subsetWedge n k ↔ s.card ≤ k := by
  simp [subsetWedge_def]

/-- Membership characterization for `subsetSlice`. -/
@[simp]
theorem mem_subsetSlice_iff {n k : ℕ} {s : Finset (Fin n)} :
    s ∈ subsetSlice n k ↔ s.card = k := by
  simp [subsetSlice_def]

/-- Cardinality of the `k`-slice `subsetSlice n k`. -/
@[simp]
theorem card_subsetSlice (n k : ℕ) :
    (subsetSlice n k).card = n.choose k := by
  simp [subsetSlice_def]

/-- The cardinality of `boolToSubsetEquiv x₀ x` equals the Hamming distance `hammingDist x₀ x`. -/
theorem card_boolToSubsetEquiv_eq_hammingDist {n : ℕ} (x₀ x : Fin n → Bool) :
    (boolToSubsetEquiv x₀ x).card = hammingDist x₀ x := by
  rw [boolToSubsetEquiv_apply, hammingDist_comm]
  rfl

/-- Mapping `hypercubeWedge x₀ k` under `boolToSubsetEquiv x₀` yields `subsetWedge n k`. -/
@[simp]
theorem map_hypercubeWedge_eq_subsetWedge {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) :
    (hypercubeWedge x₀ k).map (boolToSubsetEquiv x₀).toEmbedding = subsetWedge n k := by
  ext s
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_hypercubeWedge_iff,
    mem_subsetWedge_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [card_boolToSubsetEquiv_eq_hammingDist]
  · intro hs
    refine ⟨(boolToSubsetEquiv x₀).symm s, ?_, Equiv.apply_symm_apply _ _⟩
    rw [← card_boolToSubsetEquiv_eq_hammingDist, Equiv.apply_symm_apply]
    exact hs

/-- Mapping `hypercubeSlice x₀ k` under `boolToSubsetEquiv x₀` yields `subsetSlice n k`. -/
@[simp]
theorem map_hypercubeSlice_eq_subsetSlice {n : ℕ} (x₀ : Fin n → Bool) (k : ℕ) :
    (hypercubeSlice x₀ k).map (boolToSubsetEquiv x₀).toEmbedding = subsetSlice n k := by
  ext s
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_hypercubeSlice_iff,
    mem_subsetSlice_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [card_boolToSubsetEquiv_eq_hammingDist]
  · intro hs
    refine ⟨(boolToSubsetEquiv x₀).symm s, ?_, Equiv.apply_symm_apply _ _⟩
    rw [← card_boolToSubsetEquiv_eq_hammingDist, Equiv.apply_symm_apply]
    exact hs

end HypercubeWedgesSlices

section PolarizedWalk

/-- Transition matrix on `Finset (Fin n)` of the polarized down step: from `S`, choose a
uniform coordinate `i ∈ Fin n` and transition to `S.erase i` (staying at `S` with probability
`(n - S.card) / n` when `i ∉ S`). -/
noncomputable def polarDownMatrix (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun S T ↦
    if T = S then ((n - S.card : ℕ) : ℝ) / (n : ℝ)
    else if ∃ i ∈ S, T = S.erase i then (1 : ℝ) / (n : ℝ)
    else 0

/-- Definitional equality for `polarDownMatrix`. -/
theorem polarDownMatrix_def (n : ℕ) :
    polarDownMatrix n = Matrix.of fun S T ↦
      if T = S then ((n - S.card : ℕ) : ℝ) / (n : ℝ)
      else if ∃ i ∈ S, T = S.erase i then (1 : ℝ) / (n : ℝ)
      else 0 :=
  rfl

/-- Entrywise formula for `polarDownMatrix`. -/
@[simp]
theorem polarDownMatrix_apply (n : ℕ) (S T : Finset (Fin n)) :
    polarDownMatrix n S T =
      if T = S then ((n - S.card : ℕ) : ℝ) / (n : ℝ)
      else if ∃ i ∈ S, T = S.erase i then (1 : ℝ) / (n : ℝ)
      else 0 :=
  rfl

/-- Every entry of `polarDownMatrix n` is nonnegative. -/
theorem polarDownMatrix_nonneg (n : ℕ) (S T : Finset (Fin n)) :
    0 ≤ polarDownMatrix n S T := by
  rw [polarDownMatrix_apply]
  split_ifs <;> positivity

/-- For every `0 < n`, `polarDownMatrix n` is a row-stochastic matrix. -/
theorem isStochasticMatrix_polarDownMatrix (n : ℕ) (hn : 0 < n) :
    IsStochasticMatrix (polarDownMatrix n) := by
  refine ⟨polarDownMatrix_nonneg n, fun S ↦ ?_⟩
  let E : Finset (Finset (Fin n)) := S.image fun i ↦ S.erase i
  have hS_not_mem : S ∉ E := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    have hnot : i ∉ S.erase i := Finset.notMem_erase i S
    rw [heq] at hnot
    exact hnot hi
  have hmem_E : ∀ T, (∃ i ∈ S, T = S.erase i) ↔ T ∈ E := by
    intro T
    simp only [E, Finset.mem_image, eq_comm]
  have hinj : Set.InjOn (fun i ↦ S.erase i) S := by
    intro i hi j hj hij
    dsimp only at hij
    by_contra hne
    have himem : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
    rw [← hij] at himem
    exact Finset.notMem_erase i S himem
  have hcard_E : E.card = S.card := Finset.card_image_of_injOn hinj
  have hsplit : ∀ T : Finset (Fin n),
      polarDownMatrix n S T =
        (if T = S then ((n - S.card : ℕ) : ℝ) / (n : ℝ) else 0) +
          (if T ∈ E then (1 : ℝ) / (n : ℝ) else 0) := by
    intro T
    rw [polarDownMatrix_apply]
    by_cases hTS : T = S
    · subst hTS
      simp [hS_not_mem]
    · simp only [hTS, ↓reduceIte, hmem_E T, zero_add]
  have hsum_diag :
      (∑ T : Finset (Fin n), if T = S then ((n - S.card : ℕ) : ℝ) / (n : ℝ) else 0) =
        ((n - S.card : ℕ) : ℝ) / (n : ℝ) := by
    simp
  have hsum_erase :
      (∑ T : Finset (Fin n), if T ∈ E then (1 : ℝ) / (n : ℝ) else 0) =
        (S.card : ℝ) / (n : ℝ) := by
    simp [Finset.sum_ite_mem, hcard_E, nsmul_eq_mul, div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun T _ ↦ hsplit T, Finset.sum_add_distrib, hsum_diag, hsum_erase]
  have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_sub hle, ← add_div, sub_add_cancel, div_self hn_ne]

/-- Nonnegative real transition matrix of the polarized down step on `Finset (Fin n)`. -/
noncomputable def polarDownNNRealMatrix (n : ℕ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ≥0 :=
  Matrix.of fun S T ↦ ⟨polarDownMatrix n S T, polarDownMatrix_nonneg n S T⟩

/-- Definitional equality for `polarDownNNRealMatrix`. -/
theorem polarDownNNRealMatrix_def (n : ℕ) :
    polarDownNNRealMatrix n =
      Matrix.of fun S T ↦ ⟨polarDownMatrix n S T, polarDownMatrix_nonneg n S T⟩ :=
  rfl

/-- Entrywise formula for `polarDownNNRealMatrix`. -/
@[simp]
theorem polarDownNNRealMatrix_apply (n : ℕ) (S T : Finset (Fin n)) :
    polarDownNNRealMatrix n S T = ⟨polarDownMatrix n S T, polarDownMatrix_nonneg n S T⟩ :=
  rfl

/-- Real coercion of `polarDownNNRealMatrix` entries. -/
theorem coe_polarDownNNRealMatrix_apply (n : ℕ) (S T : Finset (Fin n)) :
    ((polarDownNNRealMatrix n S T : ℝ≥0) : ℝ) = polarDownMatrix n S T :=
  rfl

/-- For every `0 < n`, `polarDownNNRealMatrix n` belongs to `Matrix.rowStochastic`. -/
theorem mem_rowStochastic_polarDownNNRealMatrix (n : ℕ) (hn : 0 < n) :
    polarDownNNRealMatrix n ∈ Matrix.rowStochastic ℝ≥0 (Finset (Fin n)) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun _ _ ↦ zero_le, funext fun S ↦ ?_⟩
  apply NNReal.coe_injective
  simp_rw [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, NNReal.coe_sum,
    coe_polarDownNNRealMatrix_apply, NNReal.coe_one]
  exact (isStochasticMatrix_polarDownMatrix n hn).row_sum S

/-- Polarized down Markov kernel on `Finset (Fin n)` for `0 < n`, constructed from
`polarDownMatrix n` via `Matrix.rowStochastic.toKernel`. -/
noncomputable def polarDownKernel (n : ℕ) (hn : 0 < n) :
    Kernel (Finset (Fin n)) (Finset (Fin n)) :=
  Matrix.rowStochastic.toKernel
    ⟨polarDownNNRealMatrix n, mem_rowStochastic_polarDownNNRealMatrix n hn⟩

/-- Definitional equality for `polarDownKernel`. -/
theorem polarDownKernel_def (n : ℕ) (hn : 0 < n) :
    polarDownKernel n hn =
      Matrix.rowStochastic.toKernel
        ⟨polarDownNNRealMatrix n, mem_rowStochastic_polarDownNNRealMatrix n hn⟩ :=
  rfl

/-- `polarDownKernel n hn` is a Markov kernel. -/
instance isMarkovKernel_polarDownKernel (n : ℕ) (hn : 0 < n) :
    IsMarkovKernel (polarDownKernel n hn) := by
  dsimp only [polarDownKernel]
  infer_instance

/-- Singleton transition mass of `polarDownKernel n hn`. -/
@[simp]
theorem polarDownKernel_apply_singleton (n : ℕ) (hn : 0 < n) (S T : Finset (Fin n)) :
    polarDownKernel n hn S {T} = ENNReal.ofReal (polarDownMatrix n S T) := by
  rw [polarDownKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  change ((polarDownNNRealMatrix n S T : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (polarDownMatrix n S T)
  rw [polarDownNNRealMatrix_apply, ENNReal.ofReal_eq_coe_nnreal (polarDownMatrix_nonneg n S T)]
  rfl

/-- Polarized up Markov kernel with respect to a measure `μ` on `Finset (Fin n)`, defined as
the discrete adjoint of `polarDownKernel n hn`. -/
noncomputable def polarUpKernel {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n))) :
    Kernel (Finset (Fin n)) (Finset (Fin n)) :=
  (polarDownKernel n hn).discreteAdjoint μ

/-- Definitional equality for `polarUpKernel`. -/
theorem polarUpKernel_def {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n))) :
    polarUpKernel hn μ = (polarDownKernel n hn).discreteAdjoint μ :=
  rfl

/-- `polarUpKernel hn μ` is a Markov kernel whenever `μ` is a probability measure. -/
instance isMarkovKernel_polarUpKernel {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n)))
    [IsProbabilityMeasure μ] : IsMarkovKernel (polarUpKernel hn μ) := by
  rw [polarUpKernel_def]
  infer_instance

/-- Polarized down-up walk kernel `polarUpKernel hn μ ∘ₖ polarDownKernel n hn` on
`Finset (Fin n)`. -/
noncomputable def polarizedWalkKernel {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n))) :
    Kernel (Finset (Fin n)) (Finset (Fin n)) :=
  polarUpKernel hn μ ∘ₖ polarDownKernel n hn

/-- Definitional equality for `polarizedWalkKernel`. -/
theorem polarizedWalkKernel_def {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n))) :
    polarizedWalkKernel hn μ = polarUpKernel hn μ ∘ₖ polarDownKernel n hn :=
  rfl

/-- `polarizedWalkKernel hn μ` is a Markov kernel whenever `μ` is a probability measure. -/
instance isMarkovKernel_polarizedWalkKernel {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n)))
    [IsProbabilityMeasure μ] : IsMarkovKernel (polarizedWalkKernel hn μ) := by
  rw [polarizedWalkKernel_def]
  infer_instance

/-- Every probability measure `μ` on `Finset (Fin n)` is invariant under
`polarizedWalkKernel hn μ`. -/
theorem invariant_polarizedWalkKernel {n : ℕ} (hn : 0 < n) (μ : Measure (Finset (Fin n)))
    [IsProbabilityMeasure μ] : (polarizedWalkKernel hn μ).Invariant μ := by
  rw [Kernel.Invariant, polarizedWalkKernel_def, ← Measure.comp_assoc, polarUpKernel_def]
  exact Kernel.discreteAdjoint_comp_pushforward μ (polarDownKernel n hn)

end PolarizedWalk

end ProbabilityTheory
