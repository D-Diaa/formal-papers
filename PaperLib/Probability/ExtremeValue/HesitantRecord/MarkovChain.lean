module

public import PaperLib.Probability.ExtremeValue.HesitantRecord.ExpRecord
public import PaperLib.Probability.ExtremeValue.HesitantRecord.PowerLaw
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# HASPLID Markov Chain, Record Infinitude, and Discrete Strong Markov Disintegration

This module constructs the Hesitant Adaptive Search with Power-Law Improvement Distribution
($\mathrm{HASPLID}(\alpha, \lambda; \rho)$) Markov chain on $\mathbb{R}^{\mathbb{N}}$ via
Ionescu–Tulcea trajectory measures (`ProbabilityTheory.Kernel.trajMeasure`), proves almost-sure
path regularity and infinitude of strict lower records, and establishes the discrete strong Markov
disintegration at every strict lower-record time `nthLowerRecordTime · k`:

1. **Bettering probability, transition kernels, and trajectory measure**:
   `betteringProb`, `betteringUnitInterval`, `hesitantJumpKernel`, `hesitantStepKernel`,
   `hesitantTrajKernel`, `hesitantChainMeasure`, and `hesitantWaitingKernel`.
2. **Lower-record path counters**:
   `lowerInterRecordTime`, `lowerRecordCount`, and `lowerRecordCountAbove`, built on
   `IsStrictLowerRecord`, `nthLowerRecordTime`, and `nthLowerRecordValue` from
   `PaperLib.Probability.ExtremeValue.HesitantRecord.ExpRecord`.
3. **Almost-sure path properties and one-step disintegration**:
   almost-sure antitone paths (`ae_antitone_hesitantChainMeasure`), everywhere positive range CDF
   (`ae_cdf_pos_hesitantChainMeasure`), strict-decrease equivalence
   (`ae_succ_lt_iff_ne_hesitantChainMeasure`), one-step hesitate/jump identities
   (`lintegral_hesitantChainMeasure_hesitate_step`, `lintegral_hesitantChainMeasure_jump_step`),
   and almost-sure infinitude of strict lower records
   (`ae_infinite_isStrictLowerRecord_hesitantChainMeasure`).
4. **Discrete strong Markov disintegration at `nthLowerRecordTime · k`**:
   joint disintegration (`lintegral_nthLowerRecord_step`, `lintegral_nthLowerRecord_single_step`),
   conditional geometric inter-record laws (`prob_lowerInterRecordTime_eq_given_recordValue`,
   `probReal_lowerInterRecordTime_gt_given_recordValue`,
   `condDistrib_lowerInterRecordTime_sub_one`), initial record law
   (`hasLaw_nthLowerRecordValue_zero`), embedded Markov evolution
   (`lintegral_nthLowerRecordValue_succ`), and $\alpha$-invariance
   (`map_prefixLowerRecordValues_hesitantChainMeasure_eq`).

## Main declarations (in `PaperLib.ProbabilityTheory`)

* `betteringProb`, `betteringUnitInterval`, `hesitantJumpKernel`, `hesitantStepKernel`,
  `hesitantTrajKernel`, `hesitantChainMeasure`, `isProbabilityMeasure_hesitantChainMeasure`,
  `hesitantWaitingKernel`.
* `lowerInterRecordTime`, `lowerRecordCount`, `lowerRecordCountAbove`.
* `ae_antitone_hesitantChainMeasure`, `ae_cdf_pos_hesitantChainMeasure`,
  `ae_succ_lt_iff_ne_hesitantChainMeasure`, `lintegral_hesitantChainMeasure_hesitate_step`,
  `lintegral_hesitantChainMeasure_jump_step`,
  `ae_infinite_isStrictLowerRecord_hesitantChainMeasure`,
  `ae_strictMono_nthLowerRecordTime_hesitantChainMeasure`,
  `ae_strictAnti_nthLowerRecordValue_hesitantChainMeasure`,
  `ae_pos_lowerInterRecordTime_hesitantChainMeasure`.
* `lintegral_nthLowerRecord_step`, `lintegral_nthLowerRecord_single_step`,
  `prob_lowerInterRecordTime_eq_given_recordValue`,
  `probReal_lowerInterRecordTime_gt_given_recordValue`,
  `condDistrib_lowerInterRecordTime_sub_one`, `hasLaw_nthLowerRecordValue_zero`,
  `lintegral_nthLowerRecordValue_succ`, `map_prefixLowerRecordValues_hesitantChainMeasure_eq`.

## References

* Z. B. Zabinsky, D. W. Bulger, and C. Khompatraporn, *Stopping and restarting strategy for
  stochastic sequential search in global optimization*, Journal of Global Optimization 46 (2010),
  273–286.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Bettering Probability, Transition Kernels, and Trajectory Measure -/

section KernelsAndMeasure

/-- The HASPLID bettering probability `(cdf ρ y) ^ α` when `0 ≤ α` and `0 < cdf ρ y`, totalized
to `0` outside this domain. -/
def betteringProb (ρ : Measure ℝ) (α y : ℝ) : ℝ :=
  if 0 ≤ α ∧ 0 < cdf ρ y then (cdf ρ y) ^ α else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.betteringProb`. -/
theorem betteringProb_def (ρ : Measure ℝ) (α y : ℝ) :
    betteringProb ρ α y = if 0 ≤ α ∧ 0 < cdf ρ y then (cdf ρ y) ^ α else 0 := (rfl)

/-- Evaluation of `PaperLib.ProbabilityTheory.betteringProb` on `0 ≤ α` and `0 < cdf ρ y`. -/
@[simp, grind =]
theorem betteringProb_of_nonneg_of_pos {ρ : Measure ℝ} {α y : ℝ} (hα : 0 ≤ α)
    (hy : 0 < cdf ρ y) : betteringProb ρ α y = (cdf ρ y) ^ α := ite_eq_left ⟨hα, hy⟩

/-- For `α < 0`, `PaperLib.ProbabilityTheory.betteringProb` vanishes. -/
@[simp]
theorem betteringProb_of_neg {ρ : Measure ℝ} {α : ℝ} (hα : α < 0) (y : ℝ) :
    betteringProb ρ α y = 0 := ite_eq_right fun h ↦ absurd h.1 hα.not_ge

/-- At any point `y` with `cdf ρ y = 0`, `PaperLib.ProbabilityTheory.betteringProb` vanishes. -/
@[simp]
theorem betteringProb_of_cdf_eq_zero {ρ : Measure ℝ} (α : ℝ) {y : ℝ} (hy : cdf ρ y = 0) :
    betteringProb ρ α y = 0 := ite_eq_right fun h ↦ absurd (hy ▸ h.2) (lt_irrefl 0)

/-- `PaperLib.ProbabilityTheory.betteringProb` is unconditionally nonnegative. -/
theorem betteringProb_nonneg (ρ : Measure ℝ) (α y : ℝ) : 0 ≤ betteringProb ρ α y := by
  rw [betteringProb_def]; split_ifs with h <;> [exact Real.rpow_nonneg h.2.le α; exact le_rfl]

/-- `PaperLib.ProbabilityTheory.betteringProb` is unconditionally at most `1`. -/
theorem betteringProb_le_one (ρ : Measure ℝ) (α y : ℝ) : betteringProb ρ α y ≤ 1 := by
  rw [betteringProb_def]; split_ifs with h
  · exact Real.rpow_le_one (cdf_nonneg ρ y) (cdf_le_one ρ y) h.1
  · exact zero_le_one

/-- `PaperLib.ProbabilityTheory.betteringProb` is strictly positive when `0 ≤ α` and `0 < cdf ρ y`.
-/
theorem betteringProb_pos {ρ : Measure ℝ} {α y : ℝ} (hα : 0 ≤ α) (hy : 0 < cdf ρ y) :
    0 < betteringProb ρ α y := by
  rw [betteringProb_of_nonneg_of_pos hα hy]; exact Real.rpow_pos_of_pos hy α

/-- `PaperLib.ProbabilityTheory.betteringProb ρ α` is Borel measurable for all `ρ` and `α`. -/
@[fun_prop]
theorem measurable_betteringProb (ρ : Measure ℝ) (α : ℝ) : Measurable (betteringProb ρ α) := by
  rw [show betteringProb ρ α = fun y ↦ if 0 ≤ α ∧ 0 < cdf ρ y then (cdf ρ y) ^ α else 0 from
    funext (betteringProb_def ρ α)]
  by_cases hα : 0 ≤ α
  · simp_rw [hα, true_and]
    exact Measurable.ite (measurableSet_lt measurable_const (monotone_cdf ρ).measurable)
      ((Real.continuous_rpow_const hα).measurable.comp (monotone_cdf ρ).measurable) measurable_const
  · simp [hα]

/-- Pointwise bettering probability coerced to `unitInterval`. -/
def betteringUnitInterval (ρ : Measure ℝ) (α y : ℝ) : unitInterval :=
  ⟨betteringProb ρ α y, betteringProb_nonneg ρ α y, betteringProb_le_one ρ α y⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.betteringUnitInterval`. -/
theorem betteringUnitInterval_def (ρ : Measure ℝ) (α y : ℝ) :
    (betteringUnitInterval ρ α y : ℝ) = betteringProb ρ α y := (rfl)

/-- The conditional power-law jump kernel for HASPLID: at `y`, it equals
`condPowerLawMeasure ρ lam y` when `0 < lam`, `IsProbabilityMeasure ρ`, and `0 < cdf ρ y`, and
falls back to `Measure.dirac y` otherwise so that it is unconditionally a Markov kernel. -/
def hesitantJumpKernel (ρ : Measure ℝ) (lam : ℝ) : Kernel ℝ ℝ where
  toFun y := by
    classical exact if 0 < lam ∧ IsProbabilityMeasure ρ ∧ 0 < cdf ρ y then
      condPowerLawMeasure ρ lam y
    else Measure.dirac y
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    by_cases hρ : 0 < lam ∧ IsProbabilityMeasure ρ
    · rcases hρ with ⟨hlam, hprob⟩
      have _ : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
        isProbabilityMeasure_powerLawMeasure ρ hlam
      have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ∈ s} :=
        (measurableSet_le measurable_snd measurable_fst).inter (hs.preimage measurable_snd)
      have hnum : Measurable fun y : ℝ ↦ powerLawMeasure ρ lam (Set.Iic y ∩ s) := by
        rw [show (fun y : ℝ ↦ powerLawMeasure ρ lam (Set.Iic y ∩ s)) = fun y ↦
            ∫⁻ z, ({p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ∈ s}).indicator 1 (y, z)
              ∂powerLawMeasure ρ lam from funext fun y ↦ by
          rw [show (fun z ↦ ({p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.2 ∈ s}).indicator
              (1 : ℝ × ℝ → ℝ≥0∞) (y, z)) = (Set.Iic y ∩ s).indicator 1 from by
              ext z; by_cases hz : z ≤ y ∧ z ∈ s <;> simp [hz],
            lintegral_indicator_one (measurableSet_Iic.inter hs)]]
        exact (measurable_one.indicator hS).lintegral_prod_right'
      have hden : Measurable fun y : ℝ ↦ powerLawMeasure ρ lam (Set.Iic y) := by
        rw [show (fun y : ℝ ↦ powerLawMeasure ρ lam (Set.Iic y)) = fun y ↦
            ENNReal.ofReal (cdf (powerLawMeasure ρ lam) y) from
          funext fun y ↦ (ofReal_cdf (powerLawMeasure ρ lam) y).symm]
        exact ENNReal.measurable_ofReal.comp (monotone_cdf _).measurable
      have hcond : Measurable fun y : ℝ ↦ condPowerLawMeasure ρ lam y s := by
        rw [show (fun y : ℝ ↦ condPowerLawMeasure ρ lam y s) = fun y ↦
            (powerLawMeasure ρ lam (Set.Iic y))⁻¹ *
              powerLawMeasure ρ lam (Set.Iic y ∩ s) from funext fun y ↦ by
          rw [condPowerLawMeasure_def, ProbabilityTheory.cond_apply measurableSet_Iic]]
        exact hden.inv.mul hnum
      rw [show (fun y : ℝ ↦ (if 0 < lam ∧ IsProbabilityMeasure ρ ∧ 0 < cdf ρ y then
            condPowerLawMeasure ρ lam y else Measure.dirac y) s) = fun y ↦
          if 0 < cdf ρ y then condPowerLawMeasure ρ lam y s else Measure.dirac y s from
        funext fun y ↦ by by_cases hy : 0 < cdf ρ y <;> simp [hlam, hprob, hy]]
      exact Measurable.ite (measurableSet_lt measurable_const (monotone_cdf ρ).measurable)
        hcond ((Kernel.id).measurable_coe hs)
    · rw [show (fun y : ℝ ↦ (if 0 < lam ∧ IsProbabilityMeasure ρ ∧ 0 < cdf ρ y then
            condPowerLawMeasure ρ lam y else Measure.dirac y) s) = fun y ↦ Measure.dirac y s from
        funext fun y ↦ by rw [ite_eq_right (fun ⟨hl, hp, _⟩ ↦ hρ ⟨hl, hp⟩)]]
      exact (Kernel.id).measurable_coe hs

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantJumpKernel`. -/
theorem hesitantJumpKernel_def (ρ : Measure ℝ) (lam y : ℝ) :
    hesitantJumpKernel ρ lam y =
      (by classical exact if 0 < lam ∧ IsProbabilityMeasure ρ ∧ 0 < cdf ρ y then
        condPowerLawMeasure ρ lam y else Measure.dirac y) := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hesitantJumpKernel` on the active domain. -/
@[simp, grind =]
theorem hesitantJumpKernel_apply (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {lam y : ℝ}
    (hlam : 0 < lam) (hy : 0 < cdf ρ y) :
    hesitantJumpKernel ρ lam y = condPowerLawMeasure ρ lam y := by
  classical rw [hesitantJumpKernel_def]; exact ite_eq_left ⟨hlam, ‹_›, hy⟩

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hesitantJumpKernel` outside the active
domain. -/
theorem hesitantJumpKernel_apply_of_not (ρ : Measure ℝ) {lam y : ℝ}
    (h : ¬ (0 < lam ∧ IsProbabilityMeasure ρ ∧ 0 < cdf ρ y)) :
    hesitantJumpKernel ρ lam y = Measure.dirac y := by
  classical rw [hesitantJumpKernel_def]; exact ite_eq_right h

/-- `PaperLib.ProbabilityTheory.hesitantJumpKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelHesitantJumpKernel (ρ : Measure ℝ) (lam : ℝ) :
    IsMarkovKernel (hesitantJumpKernel ρ lam) := by
  refine ⟨fun y ↦ ?_⟩; classical rw [hesitantJumpKernel_def]; split_ifs with h
  · exact @isProbabilityMeasure_condPowerLawMeasure ρ h.2.1 lam y h.1 h.2.2
  · infer_instance

/-- The one-step HASPLID($\alpha, \lambda; \rho$) Markov transition kernel: from `y`, stays at `y`
with probability `1 - betteringProb ρ α y` and jumps according to `hesitantJumpKernel ρ lam y`
with probability `betteringProb ρ α y`. -/
def hesitantStepKernel (ρ : Measure ℝ) (α lam : ℝ) : Kernel ℝ ℝ where
  toFun y :=
    ENNReal.ofReal (1 - betteringProb ρ α y) • Measure.dirac y +
      ENNReal.ofReal (betteringProb ρ α y) • hesitantJumpKernel ρ lam y
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hprob : Measurable (betteringProb ρ α) := measurable_betteringProb ρ α
    rw [show (fun y : ℝ ↦ (ENNReal.ofReal (1 - betteringProb ρ α y) • Measure.dirac y +
            ENNReal.ofReal (betteringProb ρ α y) • hesitantJumpKernel ρ lam y) s) =
        fun y ↦ ENNReal.ofReal (1 - betteringProb ρ α y) * Measure.dirac y s +
          ENNReal.ofReal (betteringProb ρ α y) * hesitantJumpKernel ρ lam y s from funext fun y ↦ by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hprob)).mul
      ((Kernel.id).measurable_coe hs)).add
      ((ENNReal.measurable_ofReal.comp hprob).mul ((hesitantJumpKernel ρ lam).measurable_coe hs))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantStepKernel`. -/
theorem hesitantStepKernel_def (ρ : Measure ℝ) (α lam y : ℝ) :
    hesitantStepKernel ρ α lam y = ENNReal.ofReal (1 - betteringProb ρ α y) • Measure.dirac y +
      ENNReal.ofReal (betteringProb ρ α y) • hesitantJumpKernel ρ lam y := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hesitantStepKernel`. -/
@[simp, grind =]
theorem hesitantStepKernel_apply (ρ : Measure ℝ) (α lam y : ℝ) :
    hesitantStepKernel ρ α lam y = ENNReal.ofReal (1 - betteringProb ρ α y) • Measure.dirac y +
      ENNReal.ofReal (betteringProb ρ α y) • hesitantJumpKernel ρ lam y := (rfl)

/-- `PaperLib.ProbabilityTheory.hesitantStepKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelHesitantStepKernel (ρ : Measure ℝ) (α lam : ℝ) :
    IsMarkovKernel (hesitantStepKernel ρ α lam) := ⟨fun y ↦ ⟨by
  rw [hesitantStepKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr
      (betteringProb_le_one ρ α y)) (betteringProb_nonneg ρ α y),
    sub_add_cancel, ENNReal.ofReal_one]⟩⟩

/-- Time-`n` history-indexed transition kernel of HASPLID($\alpha, \lambda; \rho$), depending on
a finite trajectory `Finset.Iic n → ℝ` only through its terminal coordinate `x ⟨n, _⟩`. -/
def hesitantTrajKernel (ρ : Measure ℝ) (α lam : ℝ) (n : ℕ) : Kernel (Finset.Iic n → ℝ) ℝ :=
  (hesitantStepKernel ρ α lam).comap (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩)
    (measurable_pi_apply _)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantTrajKernel`. -/
theorem hesitantTrajKernel_def (ρ : Measure ℝ) (α lam : ℝ) (n : ℕ) :
    hesitantTrajKernel ρ α lam n =
      (hesitantStepKernel ρ α lam).comap (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _) := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hesitantTrajKernel`. -/
@[simp, grind =]
theorem hesitantTrajKernel_apply (ρ : Measure ℝ) (α lam : ℝ) (n : ℕ) (x : Finset.Iic n → ℝ) :
    hesitantTrajKernel ρ α lam n x =
      hesitantStepKernel ρ α lam (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) := (rfl)

/-- `PaperLib.ProbabilityTheory.hesitantTrajKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelHesitantTrajKernel (ρ : Measure ℝ) (α lam : ℝ) (n : ℕ) :
    IsMarkovKernel (hesitantTrajKernel ρ α lam n) := by
  rw [hesitantTrajKernel_def]; infer_instance

/-- The Ionescu–Tulcea trajectory measure on `ℕ → ℝ` for HASPLID($\alpha, \lambda; \rho$),
initialized at `powerLawMeasure ρ lam` and evolved by `hesitantTrajKernel ρ α lam`. -/
def hesitantChainMeasure (ρ : Measure ℝ) (α lam : ℝ) : Measure (ℕ → ℝ) :=
  Kernel.trajMeasure (powerLawMeasure ρ lam) (hesitantTrajKernel ρ α lam)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantChainMeasure`. -/
theorem hesitantChainMeasure_def (ρ : Measure ℝ) (α lam : ℝ) :
    hesitantChainMeasure ρ α lam =
      Kernel.trajMeasure (powerLawMeasure ρ lam) (hesitantTrajKernel ρ α lam) := (rfl)

private lemma hesitantChainMeasure_eq_zero (ρ : Measure ℝ) (α lam : ℝ)
    (h : ¬ (0 < lam ∧ IsProbabilityMeasure ρ)) : hesitantChainMeasure ρ α lam = 0 := by
  have h0 : powerLawMeasure ρ lam = 0 := by
    rcases not_and_or.mp h with hl | hp
    · exact powerLawMeasure_of_nonpos ρ (not_lt.mp hl)
    · exact powerLawMeasure_of_not_isProbabilityMeasure ρ hp lam
  rw [hesitantChainMeasure_def, Kernel.trajMeasure, h0, Measure.map_zero]
  ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_zero_measure]; rfl

/-- When `ρ` is a probability measure and `0 < lam`,
`PaperLib.ProbabilityTheory.hesitantChainMeasure`
is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_hesitantChainMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (hesitantChainMeasure ρ α lam) := by
  have _ : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  rw [hesitantChainMeasure_def]; infer_instance

/-- `PaperLib.ProbabilityTheory.hesitantChainMeasure` is unconditionally a finite measure. -/
instance instIsFiniteMeasureHesitantChainMeasure (ρ : Measure ℝ) (α lam : ℝ) :
    IsFiniteMeasure (hesitantChainMeasure ρ α lam) := by
  by_cases h : 0 < lam ∧ IsProbabilityMeasure ρ
  · rcases h with ⟨hlam, hprob⟩
    have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
      @isProbabilityMeasure_hesitantChainMeasure ρ hprob α lam hlam
    infer_instance
  · rw [hesitantChainMeasure_eq_zero ρ α lam h]; infer_instance

/-- The initial coordinate `ω ↦ ω 0` under `hesitantChainMeasure ρ α lam` pushes forward to
`powerLawMeasure ρ lam`. -/
@[simp]
theorem map_eval_zero_hesitantChainMeasure (ρ : Measure ℝ) (α lam : ℝ) :
    (hesitantChainMeasure ρ α lam).map (fun ω : ℕ → ℝ ↦ ω 0) = powerLawMeasure ρ lam := by
  let e : (Finset.Iic (0 : ℕ) → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique _
  have hpref : (hesitantChainMeasure ρ α lam).map (frestrictLe 0) =
      (powerLawMeasure ρ lam).map e.symm := by
    rw [hesitantChainMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [show (fun ω : ℕ → ℝ ↦ ω 0) = e ∘ frestrictLe 0 from funext fun _ ↦ rfl,
    ← Measure.map_map e.measurable (measurable_frestrictLe 0), hpref,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

private lemma measure_eq_tsum_ite_singleton (μ : Measure ℕ) (s : Set ℕ)
    [DecidablePred (· ∈ s)] : μ s = ∑' d : ℕ, if d ∈ s then μ {d} else 0 := by
  conv_lhs => rw [(Set.biUnion_of_singleton s).symm]
  rw [measure_biUnion (Set.to_countable s) (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _), _root_.tsum_subtype s (fun d ↦ μ {d})]
  exact tsum_congr fun d ↦ by simp [Set.indicator_apply]

/-- Kernel on `ℝ → ℕ` sending `y` to the geometric distribution with parameter
`betteringUnitInterval ρ α y`. -/
def hesitantWaitingKernel (ρ : Measure ℝ) (α : ℝ) : Kernel ℝ ℕ where
  toFun y := geometricMeasure (betteringUnitInterval ρ α y)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp_rw [measure_eq_tsum_ite_singleton _ s]
    refine Measurable.tsum fun d ↦ ?_
    by_cases hd : d ∈ s
    · rw [show (fun y : ℝ ↦ if d ∈ s then
            geometricMeasure (betteringUnitInterval ρ α y) {d} else 0) =
          fun y ↦ if betteringProb ρ α y = 0 then (if d = 0 then 1 else 0)
            else ENNReal.ofReal ((1 - betteringProb ρ α y) ^ d * betteringProb ρ α y) from
          funext fun y ↦ by
            rw [ite_eq_left hd]; by_cases hp : betteringUnitInterval ρ α y = 0
            · have hp' : betteringProb ρ α y = 0 := congrArg Subtype.val hp
              rw [ite_eq_left hp', hp, TauCeti.Probability.geometricMeasure_zero,
                Measure.dirac_apply' _ (measurableSet_singleton d)]
              by_cases hd0 : d = 0 <;> simp [hd0]
            · have hp' : betteringProb ρ α y ≠ 0 := fun h ↦ hp (Subtype.ext h)
              rw [ite_eq_right hp', geometricMeasure_singleton hp d, betteringUnitInterval_def]]
      have hprob := measurable_betteringProb ρ α
      exact Measurable.ite (hprob (measurableSet_singleton 0)) measurable_const
        (ENNReal.measurable_ofReal.comp (((measurable_const.sub hprob).pow_const d).mul hprob))
    · simp_rw [ite_eq_right (fun h : d ∈ s ↦ hd h)]; exact measurable_const

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hesitantWaitingKernel`. -/
theorem hesitantWaitingKernel_def (ρ : Measure ℝ) (α y : ℝ) :
    hesitantWaitingKernel ρ α y = geometricMeasure (betteringUnitInterval ρ α y) := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hesitantWaitingKernel`. -/
@[simp, grind =]
theorem hesitantWaitingKernel_apply (ρ : Measure ℝ) (α y : ℝ) :
    hesitantWaitingKernel ρ α y = geometricMeasure (betteringUnitInterval ρ α y) := (rfl)

/-- `PaperLib.ProbabilityTheory.hesitantWaitingKernel` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelHesitantWaitingKernel (ρ : Measure ℝ) (α : ℝ) :
    IsMarkovKernel (hesitantWaitingKernel ρ α) :=
  ⟨fun y ↦ by rw [hesitantWaitingKernel_apply]; infer_instance⟩

end KernelsAndMeasure

/-! ### 2. Lower-Record Path Counters and Measurability -/

section RecordCounters

/-- Inter-record waiting time `nthLowerRecordTime Y (k + 1) - nthLowerRecordTime Y k` between
the `k`-th and `(k + 1)`-th strict lower records of `Y : ℕ → ℝ`. -/
def lowerInterRecordTime (Y : ℕ → ℝ) (k : ℕ) : ℕ :=
  nthLowerRecordTime Y (k + 1) - nthLowerRecordTime Y k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lowerInterRecordTime`. -/
theorem lowerInterRecordTime_def (Y : ℕ → ℝ) (k : ℕ) :
    lowerInterRecordTime Y k = nthLowerRecordTime Y (k + 1) - nthLowerRecordTime Y k := (rfl)

/-- `lowerInterRecordTime · k` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_lowerInterRecordTime (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ lowerInterRecordTime Y k) :=
  (measurable_nthLowerRecordTime (k + 1)).sub (measurable_nthLowerRecordTime k)

/-- Number of strict lower records of `Y : ℕ → ℝ` among indices `{0, ..., j - 1}`. -/
def lowerRecordCount (Y : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical exact (Finset.range j).sum fun i ↦ if IsStrictLowerRecord Y i then 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lowerRecordCount`. -/
theorem lowerRecordCount_def (Y : ℕ → ℝ) (j : ℕ) :
    lowerRecordCount Y j =
      (by classical exact (Finset.range j).sum fun i ↦
        if IsStrictLowerRecord Y i then 1 else 0) := (rfl)

/-- Sum formula for `PaperLib.ProbabilityTheory.lowerRecordCount` with an arbitrary `DecidablePred`.
-/
theorem lowerRecordCount_eq_sum (Y : ℕ → ℝ) (j : ℕ) [DecidablePred (IsStrictLowerRecord Y)] :
    lowerRecordCount Y j =
      (Finset.range j).sum fun i ↦ if IsStrictLowerRecord Y i then 1 else 0 := by
  classical rw [lowerRecordCount_def]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : IsStrictLowerRecord Y i <;> simp [h]

/-- `PaperLib.ProbabilityTheory.lowerRecordCount Y j` equals `Nat.count (IsStrictLowerRecord Y) j`.
-/
theorem lowerRecordCount_eq_count (Y : ℕ → ℝ) (j : ℕ) [DecidablePred (IsStrictLowerRecord Y)] :
    lowerRecordCount Y j = Nat.count (IsStrictLowerRecord Y) j := by
  rw [lowerRecordCount_eq_sum, Nat.count_eq_card_filter_range, Finset.card_filter]

/-- At `j = 0`, `PaperLib.ProbabilityTheory.lowerRecordCount Y 0 = 0`. -/
@[simp, grind =]
theorem lowerRecordCount_zero (Y : ℕ → ℝ) : lowerRecordCount Y 0 = 0 := by
  classical simp [lowerRecordCount_eq_sum]

/-- At `j = 1`, `PaperLib.ProbabilityTheory.lowerRecordCount Y 1 = 1` (since `0` is always a strict
lower
record). -/
@[simp, grind =]
theorem lowerRecordCount_one (Y : ℕ → ℝ) : lowerRecordCount Y 1 = 1 := by
  classical rw [lowerRecordCount_eq_sum, Finset.sum_range_one]; simp [isStrictLowerRecord_zero]

/-- Successor recurrence for `PaperLib.ProbabilityTheory.lowerRecordCount`. -/
theorem lowerRecordCount_succ (Y : ℕ → ℝ) (j : ℕ) [Decidable (IsStrictLowerRecord Y j)] :
    lowerRecordCount Y (j + 1) =
      lowerRecordCount Y j + if IsStrictLowerRecord Y j then 1 else 0 := by
  classical rw [lowerRecordCount_eq_sum, lowerRecordCount_eq_sum, Finset.sum_range_succ]
  congr 1; by_cases h : IsStrictLowerRecord Y j <;> simp [h]

private lemma measurableSet_isStrictLowerRecord (j : ℕ) :
    MeasurableSet {y : ℕ → ℝ | IsStrictLowerRecord y j} := by
  rw [show {y : ℕ → ℝ | IsStrictLowerRecord y j} = ⋂ m : Fin j, {y : ℕ → ℝ | y j < y m.1} from
    by ext y; simp [isStrictLowerRecord_iff, Fin.forall_iff]]
  exact MeasurableSet.iInter fun m ↦
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply m.1)

/-- `lowerRecordCount · j` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_lowerRecordCount (j : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ lowerRecordCount Y j) := by
  classical
  rw [show (fun Y : ℕ → ℝ ↦ lowerRecordCount Y j) =
      fun Y ↦ (Finset.range j).sum fun i ↦ if IsStrictLowerRecord Y i then 1 else 0 from
    funext fun Y ↦ lowerRecordCount_eq_sum Y j]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_isStrictLowerRecord i) measurable_const measurable_const

/-- Number of strict lower record indices `k : ℕ` with record value strictly above `y`. -/
def lowerRecordCountAbove (Y : ℕ → ℝ) (y : ℝ) : ℕ :=
  {k : ℕ | y < nthLowerRecordValue Y k}.ncard

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lowerRecordCountAbove`. -/
theorem lowerRecordCountAbove_def (Y : ℕ → ℝ) (y : ℝ) :
    lowerRecordCountAbove Y y = {k : ℕ | y < nthLowerRecordValue Y k}.ncard := (rfl)

end RecordCounters

/-! ### 3. Almost-Sure Path Properties, One-Step Identities, and Record Infinitude -/

section PathPropertiesAndInfinitude

private lemma ae_hesitantStepKernel_of {ρ : Measure ℝ} {α lam y : ℝ} {p : ℝ → Prop}
    (h1 : p y) (h2 : ∀ᵐ z ∂hesitantJumpKernel ρ lam y, p z) :
    ∀ᵐ z ∂hesitantStepKernel ρ α lam y, p z := by
  rw [hesitantStepKernel_apply, ae_iff, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hd : Measure.dirac y {z : ℝ | ¬ p z} = 0 := by rw [← ae_iff]; simpa using h1
  simp [hd, ae_iff.mp h2]

private lemma ae_le_hesitantStepKernel (ρ : Measure ℝ) (α lam y : ℝ) :
    ∀ᵐ z ∂hesitantStepKernel ρ α lam y, z ≤ y := by
  refine ae_hesitantStepKernel_of le_rfl ?_; classical rw [hesitantJumpKernel_def]
  split_ifs <;> [exact ae_le_condPowerLawMeasure ρ lam y; simp]

private lemma ae_cdf_pos_hesitantStepKernel (ρ : Measure ℝ) (α lam : ℝ) {y : ℝ}
    (hy : 0 < cdf ρ y) : ∀ᵐ z ∂hesitantStepKernel ρ α lam y, 0 < cdf ρ z := by
  refine ae_hesitantStepKernel_of hy ?_; classical rw [hesitantJumpKernel_def]
  split_ifs <;> [exact ae_cdf_pos_condPowerLawMeasure ρ lam y; simpa using hy]

private lemma measurable_lintegral_condPowerLawMeasure_prod (ρ : Measure ℝ) (lam : ℝ)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    Measurable fun y : ℝ ↦ ∫⁻ z, G y z ∂condPowerLawMeasure ρ lam y := by
  by_cases hρ : 0 < lam ∧ IsProbabilityMeasure ρ
  · rcases hρ with ⟨hlam, hprob⟩
    rw [show (fun y : ℝ ↦ ∫⁻ z, G y z ∂condPowerLawMeasure ρ lam y) = fun y ↦
        if 0 < cdf ρ y then ∫⁻ z, G y z ∂hesitantJumpKernel ρ lam y else 0 from funext fun y ↦ by
      by_cases hy : 0 < cdf ρ y
      · rw [ite_eq_left hy, hesitantJumpKernel_apply ρ hlam hy]
      · rw [ite_eq_right hy, condPowerLawMeasure_eq_zero_of_cdf_eq_zero ρ
          (le_antisymm (not_lt.mp hy) (cdf_nonneg ρ y)), lintegral_zero_measure]]
    exact Measurable.ite (measurableSet_lt measurable_const (monotone_cdf ρ).measurable)
      (hG.lintegral_kernel_prod_right') measurable_const
  · rw [show (fun y : ℝ ↦ ∫⁻ z, G y z ∂condPowerLawMeasure ρ lam y) = 0 from funext fun y ↦ by
      rcases not_and_or.mp hρ with hl | hp
      · rw [condPowerLawMeasure_of_nonpos ρ (not_lt.mp hl) y, lintegral_zero_measure]; rfl
      · rw [condPowerLawMeasure_of_not_isProbabilityMeasure ρ hp lam y,
          lintegral_zero_measure]; rfl]
    exact measurable_const

/-- Almost every trajectory under `PaperLib.ProbabilityTheory.hesitantChainMeasure` is
non-increasing
(`Antitone`). -/
theorem ae_antitone_hesitantChainMeasure (ρ : Measure ℝ) (α lam : ℝ) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, Antitone ω := by
  by_cases hρ : 0 < lam ∧ IsProbabilityMeasure ρ
  · rcases hρ with ⟨hlam, _⟩
    have _ := isProbabilityMeasure_powerLawMeasure ρ hlam
    refine ae_all_iff.mpr (fun n ↦ ?_) |>.mono fun ω hω ↦ antitone_nat_of_succ_le hω
    let last : (Finset.Iic n → ℝ) → ℝ := fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩
    have hcomp : ∀ᵐ p ∂((hesitantChainMeasure ρ α lam).map (frestrictLe n) ⊗ₘ
        hesitantTrajKernel ρ α lam n), p.2 ≤ last p.1 :=
      Measure.ae_compProd_of_ae_ae (measurableSet_le measurable_snd
        ((measurable_pi_apply _).comp measurable_fst)) (ae_of_all _ fun x ↦ by
        rw [hesitantTrajKernel_apply]; exact ae_le_hesitantStepKernel ρ α lam (last x))
    rw [hesitantChainMeasure_def, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      at hcomp
    exact ae_of_ae_map (p := fun p : (Finset.Iic n → ℝ) × ℝ ↦ p.2 ≤ last p.1) (by fun_prop) hcomp
  · simp [hesitantChainMeasure_eq_zero ρ α lam hρ]

/-- Almost every trajectory under `PaperLib.ProbabilityTheory.hesitantChainMeasure` remains strictly
above
the essential infimum of `ρ` (`0 < cdf ρ (ω n)` for all `n`). -/
theorem ae_cdf_pos_hesitantChainMeasure (ρ : Measure ℝ) (α lam : ℝ) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, ∀ n : ℕ, 0 < cdf ρ (ω n) := by
  by_cases hρ : 0 < lam ∧ IsProbabilityMeasure ρ
  · rcases hρ with ⟨hlam, _⟩
    have _ := isProbabilityMeasure_powerLawMeasure ρ hlam
    refine ae_all_iff.mpr fun n ↦ ?_
    induction n with
    | zero =>
      have h0 := ae_cdf_pos_powerLawMeasure ρ lam
      rw [← map_eval_zero_hesitantChainMeasure ρ α lam] at h0
      exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h0
    | succ n ih =>
      let last : (Finset.Iic n → ℝ) → ℝ := fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩
      have hlast : Measurable last := measurable_pi_apply _
      have ihn : ∀ᵐ x ∂((hesitantChainMeasure ρ α lam).map (frestrictLe n)),
          0 < cdf ρ (last x) := (ae_map_iff (measurable_frestrictLe n).aemeasurable
        (measurableSet_lt measurable_const ((monotone_cdf ρ).measurable.comp hlast))).mpr ih
      have hcomp : ∀ᵐ p ∂((hesitantChainMeasure ρ α lam).map (frestrictLe n) ⊗ₘ
          hesitantTrajKernel ρ α lam n), 0 < cdf ρ p.2 := by
        refine Measure.ae_compProd_of_ae_ae (measurableSet_lt measurable_const
          ((monotone_cdf ρ).measurable.comp measurable_snd)) ?_
        filter_upwards [ihn] with x hx
        rw [hesitantTrajKernel_apply]; exact ae_cdf_pos_hesitantStepKernel ρ α lam hx
      rw [hesitantChainMeasure_def, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
        at hcomp
      exact ae_of_ae_map (p := fun p : (Finset.Iic n → ℝ) × ℝ ↦ 0 < cdf ρ p.2) (by fun_prop) hcomp
  · simp [hesitantChainMeasure_eq_zero ρ α lam hρ]

/-- Almost everywhere under `PaperLib.ProbabilityTheory.hesitantChainMeasure`, `ω (n + 1) < ω n` is
equivalent to `ω (n + 1) ≠ ω n` for all `n : ℕ`. -/
theorem ae_succ_lt_iff_ne_hesitantChainMeasure (ρ : Measure ℝ) (α lam : ℝ) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, ∀ n : ℕ, ω (n + 1) < ω n ↔ ω (n + 1) ≠ ω n := by
  filter_upwards [ae_antitone_hesitantChainMeasure ρ α lam] with ω hω n
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (hω (Nat.le_succ n)) hne⟩

private lemma piLE_factor_tuple {n : ℕ} {φ : (ℕ → ℝ) → ℝ≥0∞}
    (hφ : Measurable[Filtration.piLE n] φ) :
    ∃ φ₀ : (Finset.Iic n → ℝ) → ℝ≥0∞, Measurable φ₀ ∧ φ = φ₀ ∘ frestrictLe n := by
  let pad : (Finset.Iic n → ℝ) → (ℕ → ℝ) :=
    fun x k ↦ if h : k ≤ n then x ⟨k, Finset.mem_Iic.2 h⟩ else 0
  have hpad : Measurable pad := by
    refine measurable_pi_iff.mpr fun k ↦ ?_; dsimp only [pad]
    split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
  refine ⟨φ ∘ pad, (hφ.mono (Filtration.piLE.le n) le_rfl).comp hpad, ?_⟩
  funext ω; exact (hφ.dependsOn_of_piLE fun k hk ↦ by simp [pad, Set.mem_Iic.mp hk]).symm

private lemma lintegral_hesitantChainMeasure_step_split (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    {φ : (ℕ → ℝ) → ℝ≥0∞} (hφ : Measurable[Filtration.piLE n] φ)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    ∫⁻ ω, φ ω * G (ω n) (ω (n + 1)) ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φ ω * (ENNReal.ofReal (1 - betteringProb ρ α (ω n)) * G (ω n) (ω n) +
          ENNReal.ofReal (betteringProb ρ α (ω n)) *
            ∫⁻ z, G (ω n) z ∂condPowerLawMeasure ρ lam (ω n))
        ∂hesitantChainMeasure ρ α lam := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure (powerLawMeasure ρ lam) :=
    isProbabilityMeasure_powerLawMeasure ρ hlam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  obtain ⟨φ₀, hφ₀, rfl⟩ := piLE_factor_tuple hφ
  let last : (Finset.Iic n → ℝ) → ℝ := fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hlast : Measurable last := measurable_pi_apply _
  let H₁ : (Finset.Iic n → ℝ) × ℝ → ℝ≥0∞ := fun p ↦ φ₀ p.1 * G (last p.1) p.2
  have hH₁ : Measurable H₁ :=
    (hφ₀.comp measurable_fst).mul (hG.comp ((hlast.comp measurable_fst).prodMk measurable_snd))
  let H₂ : (Finset.Iic n → ℝ) → ℝ≥0∞ := fun x ↦ φ₀ x *
    (ENNReal.ofReal (1 - betteringProb ρ α (last x)) * G (last x) (last x) +
      ENNReal.ofReal (betteringProb ρ α (last x)) *
        ∫⁻ z, G (last x) z ∂condPowerLawMeasure ρ lam (last x))
  have hH₂ : Measurable H₂ := hφ₀.mul (((ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_betteringProb ρ α))).comp hlast).mul
      (hG.comp (hlast.prodMk hlast)) |>.add (((ENNReal.measurable_ofReal.comp
        (measurable_betteringProb ρ α)).comp hlast).mul
        ((measurable_lintegral_condPowerLawMeasure_prod ρ lam hG).comp hlast)))
  have hlhs : ∫⁻ ω, (φ₀ ∘ frestrictLe n) ω * G (ω n) (ω (n + 1)) ∂P =
      ∫⁻ x, φ₀ x * ∫⁻ z, G (last x) z ∂hesitantStepKernel ρ α lam (last x)
        ∂(P.map (frestrictLe n)) := by
    change ∫⁻ ω, H₁ (frestrictLe n ω, ω (n + 1)) ∂P = _
    have hcp : P.map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
        P.map (frestrictLe n) ⊗ₘ hesitantTrajKernel ρ α lam n := by
      dsimp only [P]; rw [hesitantChainMeasure_def,
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    rw [← lintegral_map hH₁ (by fun_prop : Measurable fun ω : ℕ → ℝ ↦ (frestrictLe n ω, ω (n + 1))),
      hcp, Measure.lintegral_compProd hH₁]
    refine lintegral_congr fun x ↦ ?_; dsimp only [H₁]
    have hf_meas : Measurable (fun z : ℝ ↦ G (last x) z) :=
      hG.comp (measurable_const.prodMk measurable_id)
    rw [hesitantTrajKernel_apply, lintegral_const_mul _ hf_meas]
  have hae_x : ∀ᵐ x ∂(P.map (frestrictLe n)), 0 < cdf ρ (last x) :=
    (ae_map_iff (measurable_frestrictLe n).aemeasurable
      (measurableSet_lt measurable_const ((monotone_cdf ρ).measurable.comp hlast))).mpr
      ((ae_cdf_pos_hesitantChainMeasure ρ α lam).mono fun ω hω ↦ hω n)
  have hinner : ∀ᵐ x ∂(P.map (frestrictLe n)),
      φ₀ x * ∫⁻ z, G (last x) z ∂hesitantStepKernel ρ α lam (last x) = H₂ x := by
    filter_upwards [hae_x] with x hx
    have hf_meas : Measurable (fun z : ℝ ↦ G (last x) z) :=
      hG.comp (measurable_const.prodMk measurable_id)
    rw [hesitantStepKernel_apply, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hf_meas, hesitantJumpKernel_apply ρ hlam hx]; rfl
  rw [hlhs, lintegral_congr_ae hinner, lintegral_map hH₂ (measurable_frestrictLe n)]; rfl

private lemma lintegral_hesitantChainMeasure_hesitate_step_prod (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    (n : ℕ) {φ : (ℕ → ℝ) → ℝ≥0∞} (hφ : Measurable[Filtration.piLE n] φ)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    ∫⁻ ω, φ ω * (if ω (n + 1) < ω n then 0 else G (ω n) (ω (n + 1)))
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φ ω * (ENNReal.ofReal (1 - betteringProb ρ α (ω n)) * G (ω n) (ω n))
        ∂hesitantChainMeasure ρ α lam := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun y z ↦ if z < y then 0 else G y z
  have hF : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const hG
  rw [lintegral_hesitantChainMeasure_step_split ρ α hlam n hφ (G := F) hF]
  refine lintegral_congr_ae ((ae_cdf_pos_hesitantChainMeasure ρ α lam).mono fun ω _ ↦ ?_)
  have hjmp_ae : (fun z ↦ F (ω n) z) =ᵐ[condPowerLawMeasure ρ lam (ω n)] 0 :=
    (ae_lt_condPowerLawMeasure ρ hρ lam (ω n)).mono fun z hz ↦ by simp [F, hz]
  simp [F, lintegral_congr_ae hjmp_ae]

private lemma lintegral_hesitantChainMeasure_jump_step_prod (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    (n : ℕ) {φ : (ℕ → ℝ) → ℝ≥0∞} (hφ : Measurable[Filtration.piLE n] φ)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    ∫⁻ ω, φ ω * (if ω (n + 1) < ω n then G (ω n) (ω (n + 1)) else 0)
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φ ω * (ENNReal.ofReal (betteringProb ρ α (ω n)) *
          ∫⁻ z, G (ω n) z ∂condPowerLawMeasure ρ lam (ω n))
        ∂hesitantChainMeasure ρ α lam := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun y z ↦ if z < y then G y z else 0
  have hF : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hG measurable_const
  rw [lintegral_hesitantChainMeasure_step_split ρ α hlam n hφ (G := F) hF]
  refine lintegral_congr_ae ((ae_cdf_pos_hesitantChainMeasure ρ α lam).mono fun ω _ ↦ ?_)
  have hjmp_ae : (fun z ↦ F (ω n) z) =ᵐ[condPowerLawMeasure ρ lam (ω n)] fun z ↦ G (ω n) z :=
    (ae_lt_condPowerLawMeasure ρ hρ lam (ω n)).mono fun z hz ↦ ite_eq_left hz
  simp [F, lintegral_congr_ae hjmp_ae]

/-- One-step hesitation disintegration: conditioning a `Filtration.piLE n`-measurable factor `φ`
against staying (`¬ (ω (n + 1) < ω n)`) at step `n` multiplies `φ ω` by
`ENNReal.ofReal (1 - betteringProb ρ α (ω n)) * g (ω n)`. -/
theorem lintegral_hesitantChainMeasure_hesitate_step (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (n : ℕ)
    {φ : (ℕ → ℝ) → ℝ≥0∞} (hφ : Measurable[Filtration.piLE n] φ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, φ ω * (if ω (n + 1) < ω n then 0 else g (ω (n + 1)))
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φ ω * (ENNReal.ofReal (1 - betteringProb ρ α (ω n)) * g (ω n))
        ∂hesitantChainMeasure ρ α lam :=
  lintegral_hesitantChainMeasure_hesitate_step_prod ρ α hlam hρ n hφ (G := fun _ z ↦ g z)
    (hg.comp measurable_snd)

/-- One-step jump disintegration: conditioning a `Filtration.piLE n`-measurable factor `φ`
against a strict decrease `ω (n + 1) < ω n` at step `n` yields `ENNReal.ofReal (betteringProb ρ α
(ω n)) * ∫⁻ z, g z ∂condPowerLawMeasure ρ lam (ω n)`. -/
theorem lintegral_hesitantChainMeasure_jump_step (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (n : ℕ)
    {φ : (ℕ → ℝ) → ℝ≥0∞} (hφ : Measurable[Filtration.piLE n] φ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, φ ω * (if ω (n + 1) < ω n then g (ω (n + 1)) else 0)
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φ ω * (ENNReal.ofReal (betteringProb ρ α (ω n)) *
          ∫⁻ z, g z ∂condPowerLawMeasure ρ lam (ω n))
        ∂hesitantChainMeasure ρ α lam :=
  lintegral_hesitantChainMeasure_jump_step_prod ρ α hlam hρ n hφ (G := fun _ z ↦ g z)
    (hg.comp measurable_snd)

private def stayInd (m N : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range N, (if ω (m + i + 1) < ω (m + i) then 0 else 1)

private lemma stayInd_succ (m N : ℕ) (ω : ℕ → ℝ) :
    stayInd m (N + 1) ω = stayInd m N ω * (if ω (m + N + 1) < ω (m + N) then 0 else 1) := by
  simp [stayInd, Finset.prod_range_succ]

private lemma stayInd_eq_one_iff (m N : ℕ) (ω : ℕ → ℝ) :
    stayInd m N ω = 1 ↔ ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i)) := by
  induction N with
  | zero => simp [stayInd]
  | succ N ih =>
    rw [stayInd_succ]; by_cases hN : ω (m + N + 1) < ω (m + N)
    · simp only [hN, ↓reduceIte, mul_zero, zero_ne_one, false_iff, not_forall, not_not]
      exact ⟨N, Nat.lt_succ_self N, hN⟩
    · simp only [hN, ↓reduceIte, mul_one, ih]
      refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl <;> [exact h i hlt; exact hN]

private lemma stayInd_eq_zero_of_not (m N : ℕ) {ω : ℕ → ℝ}
    (h : ¬ ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i))) : stayInd m N ω = 0 := by
  push Not at h; obtain ⟨i, hi, hlt⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp [hlt])

private lemma stayInd_eq_eval_at_add (m N : ℕ) {ω : ℕ → ℝ} (hanti : Antitone ω)
    (hstay : stayInd m N ω = 1) : ω (m + N) = ω m := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hall := (stayInd_eq_one_iff m (N + 1) ω).mp hstay
    have hprev := ih ((stayInd_eq_one_iff m N ω).mpr fun i hi ↦ hall i (Nat.lt_succ_of_lt hi))
    have hstep : ω (m + N + 1) = ω (m + N) :=
      le_antisymm (hanti (Nat.le_succ (m + N))) (not_lt.mp (hall N (Nat.lt_succ_self N)))
    simpa [Nat.add_assoc] using hstep.trans hprev

private lemma measurable_piLE_eval {n k : ℕ} (hk : k ≤ n) :
    Measurable[Filtration.piLE n] (fun ω : ℕ → ℝ ↦ ω k) := by
  have hpi : Measurable (fun x : Finset.Iic n → ℝ ↦ x ⟨k, Finset.mem_Iic.2 hk⟩) :=
    measurable_pi_apply _
  have hfr : Measurable[Filtration.piLE n] (frestrictLe (π := fun _ : ℕ ↦ ℝ) n) := by
    rw [Filtration.piLE_eq_comap_frestrictLe n]
    exact @comap_measurable (ℕ → ℝ) (Finset.Iic n → ℝ) MeasurableSpace.pi (frestrictLe n)
  exact hpi.comp hfr

private lemma measurable_piLE_ite {m : ℕ} {β : Type*} [MeasurableSpace β]
    {p : (ℕ → ℝ) → Prop} [DecidablePred p] (hp : MeasurableSet[Filtration.piLE m] {ω | p ω})
    {a b : (ℕ → ℝ) → β} (ha : Measurable[Filtration.piLE m] a)
    (hb : Measurable[Filtration.piLE m] b) :
    Measurable[Filtration.piLE m] (fun ω ↦ if p ω then a ω else b ω) := by
  intro t ht
  rw [show (fun ω ↦ if p ω then a ω else b ω) ⁻¹' t =
      ({ω | p ω} ∩ a ⁻¹' t) ∪ ({ω | p ω}ᶜ ∩ b ⁻¹' t) from by ext ω; by_cases h : p ω <;> simp [h]]
  exact (hp.inter (ha ht)).union (hp.compl.inter (hb ht))

private lemma measurableSet_piLE_lt {m : ℕ} {f g : (ℕ → ℝ) → ℝ}
    (hf : Measurable[Filtration.piLE m] f) (hg : Measurable[Filtration.piLE m] g) :
    MeasurableSet[Filtration.piLE m] {ω | f ω < g ω} :=
  @measurableSet_lt _ _ _ _ _ (Filtration.piLE m) _ _ _ _ _ hf hg

private lemma measurable_piLE_stayInd (m N : ℕ) :
    Measurable[Filtration.piLE (m + N)] (stayInd m N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    rw [show stayInd m (N + 1) = fun ω ↦ stayInd m N ω *
        (if ω (m + N + 1) < ω (m + N) then 0 else 1) from funext (stayInd_succ m N)]
    exact (ih.mono (Filtration.piLE.mono (by omega)) le_rfl).mul
      (measurable_piLE_ite (measurableSet_piLE_lt (measurable_piLE_eval (by omega))
        (measurable_piLE_eval (by omega))) measurable_const measurable_const)

private lemma lintegral_hesitantChainMeasure_stayInd (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (m N : ℕ)
    {φ₀ : (ℕ → ℝ) → ℝ≥0∞} (hφ₀ : Measurable[Filtration.piLE m] φ₀) :
    ∫⁻ ω, φ₀ ω * stayInd m N ω ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φ₀ ω * (ENNReal.ofReal (1 - betteringProb ρ α (ω m))) ^ N
        ∂hesitantChainMeasure ρ α lam := by
  let P := hesitantChainMeasure ρ α lam
  induction N generalizing φ₀ with
  | zero => simp [stayInd]
  | succ N ih =>
    have hae_const : (fun ω ↦ (φ₀ ω * stayInd m N ω) *
          (ENNReal.ofReal (1 - betteringProb ρ α (ω (m + N))) * 1)) =ᵐ[P]
        fun ω ↦ (φ₀ ω * ENNReal.ofReal (1 - betteringProb ρ α (ω m))) * stayInd m N ω := by
      filter_upwards [ae_antitone_hesitantChainMeasure ρ α lam] with ω hanti
      by_cases hstay : stayInd m N ω = 1
      · rw [stayInd_eq_eval_at_add m N hanti hstay]; ring
      · simp [stayInd_eq_zero_of_not m N fun hall ↦ hstay ((stayInd_eq_one_iff m N ω).mpr hall)]
    have hstep := lintegral_hesitantChainMeasure_hesitate_step ρ α hlam hρ (m + N)
      ((hφ₀.mono (Filtration.piLE.mono (Nat.le_add_right m N)) le_rfl).mul
        (measurable_piLE_stayInd m N)) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) measurable_const
    have hφ₁_meas : Measurable[Filtration.piLE m]
        (fun ω ↦ φ₀ ω * ENNReal.ofReal (1 - betteringProb ρ α (ω m))) :=
      hφ₀.mul ((ENNReal.measurable_ofReal.comp
        (measurable_const.sub (measurable_betteringProb ρ α))).comp (measurable_piLE_eval le_rfl))
    calc ∫⁻ ω, φ₀ ω * stayInd m (N + 1) ω ∂P
        = ∫⁻ ω, (φ₀ ω * stayInd m N ω) * (if ω (m + N + 1) < ω (m + N) then 0 else 1) ∂P :=
          lintegral_congr fun ω ↦ by rw [stayInd_succ, mul_assoc]
      _ = ∫⁻ ω, (φ₀ ω * ENNReal.ofReal (1 - betteringProb ρ α (ω m))) * stayInd m N ω ∂P := by
          simpa [Nat.add_assoc] using hstep.trans (lintegral_congr_ae hae_const)
      _ = ∫⁻ ω, φ₀ ω * (ENNReal.ofReal (1 - betteringProb ρ α (ω m))) ^ (N + 1) ∂P := by
          rw [ih hφ₁_meas]; refine lintegral_congr fun ω ↦ ?_; rw [pow_succ', mul_assoc]

/-- Almost surely under `PaperLib.ProbabilityTheory.hesitantChainMeasure` with `0 ≤ α`, `0 < lam`,
and
continuous `cdf ρ`, there are infinitely many strict lower records. -/
theorem ae_infinite_isStrictLowerRecord_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, {j : ℕ | IsStrictLowerRecord ω j}.Infinite := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  have hjmp_after : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ i : ℕ, ω (m + i + 1) < ω (m + i) := fun m ↦ by
    let F : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun N ω ↦ (ENNReal.ofReal (1 - betteringProb ρ α (ω m))) ^ N
    have hF_meas (N : ℕ) : Measurable (F N) := ((ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_betteringProb ρ α))).comp
        (measurable_pi_apply m)).pow_const N
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 0) := by
      filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
      have hsub_nn := sub_nonneg.mpr (betteringProb_le_one ρ α (ω m))
      simpa only [F, Function.comp_def, ENNReal.ofReal_zero, ENNReal.ofReal_pow hsub_nn] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one
          hsub_nn (sub_lt_self 1 (betteringProb_pos hα (hω m))))
    have htend : Tendsto (fun N ↦ ∫⁻ ω, F N ω ∂P) atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hF_meas
        (fun N ↦ ae_of_all _ fun ω ↦ pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr
          (by linarith [betteringProb_nonneg ρ α (ω m)]))) (by simp) hlim
    have hstay_eq (N : ℕ) :
        P {ω : ℕ → ℝ | ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i))} = ∫⁻ ω, F N ω ∂P := by
      have hind : {ω : ℕ → ℝ | ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i))}.indicator
            (1 : (ℕ → ℝ) → ℝ≥0∞) = stayInd m N := by
        ext ω; by_cases h : ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i))
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          rw [ite_eq_left h, (stayInd_eq_one_iff m N ω).mpr h]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
          rw [ite_eq_right h, stayInd_eq_zero_of_not m N h]
      have hset_meas : MeasurableSet {ω : ℕ → ℝ | ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i))} := by
        rw [show {ω : ℕ → ℝ | ∀ i < N, ¬ (ω (m + i + 1) < ω (m + i))} =
            ⋂ i : Fin N, {ω | ¬ (ω (m + i.1 + 1) < ω (m + i.1))} from by
          ext ω; simp [Fin.forall_iff]]
        exact MeasurableSet.iInter fun i ↦ (measurableSet_lt (measurable_pi_apply (m + i.1 + 1))
          (measurable_pi_apply (m + i.1))).compl
      rw [← lintegral_indicator_one hset_meas, hind]
      simpa [F] using lintegral_hesitantChainMeasure_stayInd ρ α hlam hρ m N
        (measurable_const : Measurable[Filtration.piLE m] (fun _ ↦ (1 : ℝ≥0∞)))
    have hnull : P {ω : ℕ → ℝ | ∀ i : ℕ, ¬ (ω (m + i + 1) < ω (m + i))} = 0 := le_antisymm
      (ge_of_tendsto htend (Eventually.of_forall fun N ↦ (hstay_eq N).symm ▸
        measure_mono fun ω hω i _ ↦ hω i)) bot_le
    filter_upwards [show ∀ᵐ ω ∂P, ¬ ∀ i : ℕ, ¬ (ω (m + i + 1) < ω (m + i)) from by
      rw [ae_iff]; simpa using hnull] with ω hω; push Not at hω; exact hω
  filter_upwards [ae_antitone_hesitantChainMeasure ρ α lam, ae_all_iff.mpr hjmp_after]
    with ω hanti hstep
  refine infinite_isStrictLowerRecord_of_forall_exists_lt fun m ↦ ?_
  obtain ⟨i, hi⟩ := hstep m; exact ⟨m + i + 1, hi.trans_le (hanti (by omega))⟩

/-- Almost surely under `PaperLib.ProbabilityTheory.hesitantChainMeasure`, the strict lower record
times
`nthLowerRecordTime ω` are strictly increasing. -/
theorem ae_strictMono_nthLowerRecordTime_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, StrictMono (nthLowerRecordTime ω) :=
  (ae_infinite_isStrictLowerRecord_hesitantChainMeasure ρ hα hlam hρ).mono fun _ hinf ↦
    strictMono_nthLowerRecordTime hinf

/-- Almost surely under `PaperLib.ProbabilityTheory.hesitantChainMeasure`, the strict lower record
values
`nthLowerRecordValue ω` are strictly decreasing. -/
theorem ae_strictAnti_nthLowerRecordValue_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, StrictAnti (nthLowerRecordValue ω) :=
  (ae_infinite_isStrictLowerRecord_hesitantChainMeasure ρ hα hlam hρ).mono fun _ hinf ↦
    strictAnti_nthLowerRecordValue hinf

/-- Almost surely under `PaperLib.ProbabilityTheory.hesitantChainMeasure`, every inter-record
waiting time
`lowerInterRecordTime ω k` is strictly positive. -/
theorem ae_pos_lowerInterRecordTime_hesitantChainMeasure (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, ∀ k : ℕ, 0 < lowerInterRecordTime ω k := by
  filter_upwards [ae_strictMono_nthLowerRecordTime_hesitantChainMeasure ρ hα hlam hρ]
    with ω hmono k
  rw [lowerInterRecordTime_def]; exact Nat.sub_pos_of_lt (hmono (Nat.lt_succ_self k))

end PathPropertiesAndInfinitude

/-! ### 4. Discrete Strong Markov Disintegration at `nthLowerRecordTime · k` -/

section StrongMarkovDisintegration

private lemma measurableSet_piLE_isStrictLowerRecord {u m : ℕ} (hum : u ≤ m) :
    MeasurableSet[Filtration.piLE m] {ω : ℕ → ℝ | IsStrictLowerRecord ω u} := by
  rw [show {ω : ℕ → ℝ | IsStrictLowerRecord ω u} = ⋂ v : Fin u, {ω : ℕ → ℝ | ω u < ω v.1} from
    by ext ω; simp [isStrictLowerRecord_iff, Fin.forall_iff]]
  exact MeasurableSet.iInter fun v ↦
    measurableSet_piLE_lt (measurable_piLE_eval hum) (measurable_piLE_eval (v.2.le.trans hum))

private lemma measurable_piLE_lowerRecordCount {j m : ℕ} (hjm : j ≤ m) :
    Measurable[Filtration.piLE m] (fun ω : ℕ → ℝ ↦ lowerRecordCount ω j) := by
  classical
  rw [show (fun ω : ℕ → ℝ ↦ lowerRecordCount ω j) = fun ω ↦
      (Finset.range j).sum fun u ↦ if IsStrictLowerRecord ω u then 1 else 0 from
    funext fun ω ↦ lowerRecordCount_eq_sum ω j]
  refine @Finset.measurable_sum _ _ _ _ _ _ (Filtration.piLE m) _ _ fun u hu ↦ ?_
  exact measurable_piLE_ite
    (measurableSet_piLE_isStrictLowerRecord ((Finset.mem_range.mp hu).le.trans hjm))
    measurable_const measurable_const

private def prefixRecVal (m i : ℕ) (ω : ℕ → ℝ) : ℝ := by
  classical exact (Finset.range (m + 1)).sum fun j ↦
    if IsStrictLowerRecord ω j ∧ lowerRecordCount ω j = i then ω j else 0

private lemma measurable_piLE_prefixRecVal (m i : ℕ) :
    Measurable[Filtration.piLE m] (prefixRecVal m i) := by
  classical
  rw [show prefixRecVal m i = fun ω ↦ (Finset.range (m + 1)).sum fun j ↦
      if IsStrictLowerRecord ω j ∧ lowerRecordCount ω j = i then ω j else 0 from
    funext fun ω ↦ by rw [prefixRecVal]]
  refine @Finset.measurable_sum _ _ _ _ _ _ (Filtration.piLE m) _ _ fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  convert measurable_piLE_ite (p := fun ω ↦ IsStrictLowerRecord ω j ∧ lowerRecordCount ω j = i)
    ((measurableSet_piLE_isStrictLowerRecord hjm).inter
      ((measurable_piLE_lowerRecordCount hjm) (measurableSet_singleton i)))
    (measurable_piLE_eval hjm) measurable_const

private lemma nthLowerRecordTime_eq_of_isStrictLowerRecord_count {ω : ℕ → ℝ} {m k : ℕ}
    (hrec : IsStrictLowerRecord ω m) (hcnt : lowerRecordCount ω m = k) :
    nthLowerRecordTime ω k = m := by
  classical
  rw [lowerRecordCount_eq_count] at hcnt
  rw [nthLowerRecordTime_def, ← hcnt, Nat.nth_count hrec]

private lemma isStrictLowerRecord_nthLowerRecordTime_and_count {ω : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictLowerRecord ω j}.Infinite) (k : ℕ) :
    IsStrictLowerRecord ω (nthLowerRecordTime ω k) ∧
      lowerRecordCount ω (nthLowerRecordTime ω k) = k := by
  classical
  refine ⟨isStrictLowerRecord_nthLowerRecordTime hinf k, ?_⟩
  rw [lowerRecordCount_eq_count, nthLowerRecordTime_def]
  exact Nat.count_nth_of_infinite hinf k

private lemma prefixRecVal_eq_nthLowerRecordValue {ω : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictLowerRecord ω j}.Infinite) {k m i : ℕ}
    (hm : nthLowerRecordTime ω k = m) (hik : i ≤ k) :
    prefixRecVal m i ω = nthLowerRecordValue ω i := by
  classical
  let j₀ := nthLowerRecordTime ω i
  have hj₀_mem : j₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hm ▸ (strictMono_nthLowerRecordTime hinf).monotone hik))
  have hj₀_cond := isStrictLowerRecord_nthLowerRecordTime_and_count hinf i
  rw [prefixRecVal, Finset.sum_eq_single j₀]
  · simp [hj₀_cond, nthLowerRecordValue_def, j₀]
  · intro j _ hne; by_cases hc : IsStrictLowerRecord ω j ∧ lowerRecordCount ω j = i
    · exact False.elim (hne (nthLowerRecordTime_eq_of_isStrictLowerRecord_count hc.1 hc.2).symm)
    · simp [hc]
  · intro habs; exact False.elim (habs hj₀_mem)

private lemma nthLowerRecord_next_of_firstDrop {ω : ℕ → ℝ} (hanti : Antitone ω)
    (hinf : {j : ℕ | IsStrictLowerRecord ω j}.Infinite) {k m d : ℕ}
    (hk : nthLowerRecordTime ω k = m)
    (hstay : stayInd m d ω = 1) (hdrop : ω (m + d + 1) < ω (m + d)) :
    lowerInterRecordTime ω k = d + 1 ∧ nthLowerRecordValue ω (k + 1) = ω (m + d + 1) := by
  classical
  have hrec_m : IsStrictLowerRecord ω m := hk ▸ isStrictLowerRecord_nthLowerRecordTime hinf k
  have hcnt_m : Nat.count (IsStrictLowerRecord ω) m = k := by
    rw [← hk, nthLowerRecordTime_def]; exact Nat.count_nth_of_infinite hinf k
  have hconst : ∀ i ≤ d, ω (m + i) = ω m := fun i hi ↦
    stayInd_eq_eval_at_add m i hanti ((stayInd_eq_one_iff m i ω).mpr fun j hj ↦
      (stayInd_eq_one_iff m d ω).mp hstay j (hj.trans_le hi))
  have hnot_between : ∀ j, m < j → j < m + d + 1 → ¬ IsStrictLowerRecord ω j := fun j hm hj h ↦ by
    have hlt := (isStrictLowerRecord_iff ω j).mp h m hm
    rw [show j = m + (j - m) by omega, hconst (j - m) (by omega)] at hlt; exact lt_irrefl _ hlt
  have hrec_next : IsStrictLowerRecord ω (m + d + 1) := by
    rw [isStrictLowerRecord_iff]; intro u hu
    have hdrop' : ω (m + d + 1) < ω m := by rwa [hconst d le_rfl] at hdrop
    rcases lt_or_ge u m with hum | hmu
    · exact hdrop'.trans ((isStrictLowerRecord_iff ω m).mp hrec_m u hum)
    · rw [show u = m + (u - m) by omega, hconst (u - m) (by omega)]; exact hdrop'
  have hfilter : {j ∈ Finset.range (m + d + 1) | IsStrictLowerRecord ω j} =
      insert m {j ∈ Finset.range m | IsStrictLowerRecord ω j} := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨hj, hrec⟩; rcases lt_trichotomy j m with hjm | rfl | hmj
      · exact Or.inr ⟨hjm, hrec⟩
      · exact Or.inl rfl
      · exact False.elim (hnot_between j hmj hj hrec)
    · rintro (rfl | ⟨hjm, hrec⟩) <;> [exact ⟨by omega, hrec_m⟩; exact ⟨by omega, hrec⟩]
  have hcnt_next : Nat.count (IsStrictLowerRecord ω) (m + d + 1) = k + 1 := by
    rw [Nat.count_eq_card_filter_range, hfilter, Finset.card_insert_of_notMem,
      ← Nat.count_eq_card_filter_range, hcnt_m]; simp
  have htime_next : nthLowerRecordTime ω (k + 1) = m + d + 1 := by
    rw [nthLowerRecordTime_def, ← hcnt_next, Nat.nth_count hrec_next]
  refine ⟨?_, by rw [nthLowerRecordValue_def, htime_next]⟩
  rw [lowerInterRecordTime_def, htime_next, hk]; omega

private lemma firstDrop_of_nthLowerRecord_eq {ω : ℕ → ℝ} (hanti : Antitone ω)
    (hinf : {j : ℕ | IsStrictLowerRecord ω j}.Infinite) {k m d : ℕ}
    (hk : nthLowerRecordTime ω k = m) (hd : lowerInterRecordTime ω k = d + 1) :
    stayInd m d ω = 1 ∧ ω (m + d + 1) < ω (m + d) := by
  classical
  have hmono := strictMono_nthLowerRecordTime hinf
  have htime_next : nthLowerRecordTime ω (k + 1) = m + d + 1 := by
    have hlt := hmono (Nat.lt_succ_self k); rw [lowerInterRecordTime_def, hk] at hd; omega
  have hrec_next : IsStrictLowerRecord ω (m + d + 1) :=
    htime_next ▸ isStrictLowerRecord_nthLowerRecordTime hinf (k + 1)
  refine ⟨(stayInd_eq_one_iff m d ω).mpr fun i hi hdrop ↦ ?_,
    (isStrictLowerRecord_iff ω (m + d + 1)).mp hrec_next (m + d) (Nat.lt_succ_self _)⟩
  have hrec_mid : IsStrictLowerRecord ω (m + i + 1) := (isStrictLowerRecord_iff _ _).mpr
    fun u hu ↦ hdrop.trans_le (hanti (by omega))
  set r := Nat.count (IsStrictLowerRecord ω) (m + i + 1)
  have hr : nthLowerRecordTime ω r = m + i + 1 := by
    rw [nthLowerRecordTime_def]; exact Nat.nth_count hrec_mid
  have hlt1 : k < r := hmono.lt_iff_lt.mp (by rw [hk, hr]; omega)
  have hlt2 : r < k + 1 := hmono.lt_iff_lt.mp (by rw [hr, htime_next]; omega)
  omega

private lemma tsum_ofReal_betteringProb_geom {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1) :
    (∑' d : ℕ, ENNReal.ofReal (b * (1 - b) ^ d)) = 1 := by
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb_le
  rw [show (fun d : ℕ ↦ ENNReal.ofReal (b * (1 - b) ^ d)) =
      fun d ↦ ENNReal.ofReal b * (ENNReal.ofReal (1 - b)) ^ d from funext fun d ↦ by
        rw [ENNReal.ofReal_mul hb_pos.le, ENNReal.ofReal_pow h1b_nn],
    ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  nth_rw 1 [← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_sub _ h1b_nn, show (1 : ℝ) - (1 - b) = b by ring]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top

private lemma lintegral_nthLowerRecord_step_piece (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (m d : ℕ)
    {φm : (ℕ → ℝ) → ℝ≥0∞} (hφm : Measurable[Filtration.piLE m] φm)
    {Gd : ℝ → ℝ → ℝ≥0∞} (hGd : Measurable (fun p : ℝ × ℝ ↦ Gd p.1 p.2)) :
    ∫⁻ ω, (φm ω * stayInd m d ω) *
          (if ω (m + d + 1) < ω (m + d) then Gd (ω m) (ω (m + d + 1)) else 0)
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, φm ω * (ENNReal.ofReal (betteringProb ρ α (ω m) *
          (1 - betteringProb ρ α (ω m)) ^ d) *
          ∫⁻ z, Gd (ω m) z ∂condPowerLawMeasure ρ lam (ω m))
        ∂hesitantChainMeasure ρ α lam := by
  let P := hesitantChainMeasure ρ α lam
  have hprod_meas : Measurable[Filtration.piLE (m + d)] (fun ω ↦ φm ω * stayInd m d ω) :=
    (hφm.mono (Filtration.piLE.mono (Nat.le_add_right m d)) le_rfl).mul
      (measurable_piLE_stayInd m d)
  have hswap1 : (fun ω ↦ (φm ω * stayInd m d ω) *
        (if ω (m + d + 1) < ω (m + d) then Gd (ω m) (ω (m + d + 1)) else 0)) =ᵐ[P]
      fun ω ↦ (φm ω * stayInd m d ω) *
        (if ω (m + d + 1) < ω (m + d) then Gd (ω (m + d)) (ω (m + d + 1)) else 0) :=
    (ae_antitone_hesitantChainMeasure ρ α lam).mono fun ω hanti ↦ by
      dsimp only; by_cases hs : stayInd m d ω = 1
      · rw [stayInd_eq_eval_at_add m d hanti hs]
      · simp [stayInd_eq_zero_of_not m d fun hall ↦ hs ((stayInd_eq_one_iff m d ω).mpr hall)]
  have hswap2 : (fun ω ↦ (φm ω * stayInd m d ω) * (ENNReal.ofReal (betteringProb ρ α (ω (m + d))) *
        ∫⁻ z, Gd (ω (m + d)) z ∂condPowerLawMeasure ρ lam (ω (m + d)))) =ᵐ[P]
      fun ω ↦ (φm ω * (ENNReal.ofReal (betteringProb ρ α (ω m)) *
        ∫⁻ z, Gd (ω m) z ∂condPowerLawMeasure ρ lam (ω m))) * stayInd m d ω :=
    (ae_antitone_hesitantChainMeasure ρ α lam).mono fun ω hanti ↦ by
      dsimp only; by_cases hs : stayInd m d ω = 1
      · rw [stayInd_eq_eval_at_add m d hanti hs]; ring
      · simp [stayInd_eq_zero_of_not m d fun hall ↦ hs ((stayInd_eq_one_iff m d ω).mpr hall)]
  have hstay_meas : Measurable[Filtration.piLE m]
      (fun ω ↦ φm ω * (ENNReal.ofReal (betteringProb ρ α (ω m)) *
        ∫⁻ z, Gd (ω m) z ∂condPowerLawMeasure ρ lam (ω m))) :=
    hφm.mul (((ENNReal.measurable_ofReal.comp (measurable_betteringProb ρ α)).comp
      (measurable_piLE_eval le_rfl)).mul ((measurable_lintegral_condPowerLawMeasure_prod ρ lam
        hGd).comp (measurable_piLE_eval le_rfl)))
  rw [lintegral_congr_ae hswap1,
    lintegral_hesitantChainMeasure_jump_step_prod ρ α hlam hρ (m + d) hprod_meas hGd,
    lintegral_congr_ae hswap2, lintegral_hesitantChainMeasure_stayInd ρ α hlam hρ m d hstay_meas]
  refine lintegral_congr fun ω ↦ ?_
  have h1b_nn := sub_nonneg.mpr (betteringProb_le_one ρ α (ω m))
  simp only [ENNReal.ofReal_mul (betteringProb_nonneg ρ α (ω m)), ENNReal.ofReal_pow h1b_nn]; ring

private lemma tsum_prefixRec_eq {k : ℕ} {ω : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictLowerRecord ω j}.Infinite)
    (f_hist : (Fin (k + 1) → ℝ) → ℝ≥0∞) (g : ℕ → ℝ≥0∞)
    [DecidablePred fun m ↦ IsStrictLowerRecord ω m ∧ lowerRecordCount ω m = k] :
    (∑' m : ℕ, (if IsStrictLowerRecord ω m ∧ lowerRecordCount ω m = k then
        f_hist (fun i : Fin (k + 1) ↦ prefixRecVal m i.1 ω) else 0) * g m) =
      f_hist (fun i ↦ nthLowerRecordValue ω i.1) * g (nthLowerRecordTime ω k) := by
  set m₀ := nthLowerRecordTime ω k
  rw [tsum_eq_single m₀ fun m' hm' ↦ by
    have hnot : ¬ (IsStrictLowerRecord ω m' ∧ lowerRecordCount ω m' = k) := fun h ↦
      hm' (nthLowerRecordTime_eq_of_isStrictLowerRecord_count h.1 h.2).symm
    simp [ite_eq_right hnot]]
  have hm₀_cond := isStrictLowerRecord_nthLowerRecordTime_and_count hinf k
  have hhist_eq : (fun i : Fin (k + 1) ↦ prefixRecVal m₀ i.1 ω) =
      fun i : Fin (k + 1) ↦ nthLowerRecordValue ω i.1 :=
    funext fun i ↦ prefixRecVal_eq_nthLowerRecordValue hinf rfl (Nat.le_of_lt_succ i.2)
  rw [ite_eq_left hm₀_cond, hhist_eq]

/-- **Discrete strong Markov disintegration at the `k`-th strict lower record time**:
disintegrates the joint law of `(lowerInterRecordTime ω k, nthLowerRecordValue ω (k + 1))`
given the prefix record history `(nthLowerRecordValue ω 0, ..., nthLowerRecordValue ω k)` into a
geometric waiting-time distribution with parameter `betteringProb ρ α (nthLowerRecordValue ω k)`
paired with the jump distribution `condPowerLawMeasure ρ lam (nthLowerRecordValue ω k)`. -/
theorem lintegral_nthLowerRecord_step (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {f_hist : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f_hist)
    {F : ℝ → ℕ → ℝ → ℝ≥0∞} (hF : Measurable (fun p : ℝ × ℕ × ℝ ↦ F p.1 p.2.1 p.2.2)) :
    ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          F (nthLowerRecordValue ω k) (lowerInterRecordTime ω k) (nthLowerRecordValue ω (k + 1))
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          (∑' d : ℕ,
            ENNReal.ofReal (betteringProb ρ α (nthLowerRecordValue ω k) *
              (1 - betteringProb ρ α (nthLowerRecordValue ω k)) ^ d) *
            ∫⁻ z, F (nthLowerRecordValue ω k) (d + 1) z
              ∂condPowerLawMeasure ρ lam (nthLowerRecordValue ω k))
        ∂hesitantChainMeasure ρ α lam := by
  classical
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let φ : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun m ω ↦
    if IsStrictLowerRecord ω m ∧ lowerRecordCount ω m = k then
      f_hist (fun i : Fin (k + 1) ↦ prefixRecVal m i.1 ω) else 0
  have hφ_meas (m : ℕ) : Measurable[Filtration.piLE m] (φ m) := by
    have hhist : Measurable[Filtration.piLE m] (fun ω (i : Fin (k + 1)) ↦ prefixRecVal m i.1 ω) :=
      @Measurable.of_eval (ℕ → ℝ) (Fin (k + 1)) (fun _ ↦ ℝ) (Filtration.piLE m) _ _
        fun i ↦ measurable_piLE_prefixRecVal m i.1
    have hcomp : Measurable[Filtration.piLE m]
        (fun ω ↦ f_hist (fun i : Fin (k + 1) ↦ prefixRecVal m i.1 ω)) := hf.comp hhist
    convert measurable_piLE_ite (p := fun ω ↦ IsStrictLowerRecord ω m ∧ lowerRecordCount ω m = k)
      ((measurableSet_piLE_isStrictLowerRecord le_rfl).inter
        ((measurable_piLE_lowerRecordCount le_rfl) (measurableSet_singleton k)))
      hcomp measurable_const
  let term : ℕ → ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun m d ω ↦ (φ m ω * stayInd m d ω) *
    (if ω (m + d + 1) < ω (m + d) then F (ω m) (d + 1) (ω (m + d + 1)) else 0)
  let rhsTerm : ℕ → ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun m d ω ↦ φ m ω *
    (ENNReal.ofReal (betteringProb ρ α (ω m) * (1 - betteringProb ρ α (ω m)) ^ d) *
      ∫⁻ z, F (ω m) (d + 1) z ∂condPowerLawMeasure ρ lam (ω m))
  have hF_d (d : ℕ) : Measurable (fun p : ℝ × ℝ ↦ F p.1 (d + 1) p.2) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hterm_meas (m d : ℕ) : Measurable (term m d) :=
    (((hφ_meas m).mono (Filtration.piLE.le m) le_rfl).mul
      ((measurable_piLE_stayInd m d).mono (Filtration.piLE.le (m + d)) le_rfl)).mul
      (Measurable.ite (measurableSet_lt (measurable_pi_apply (m + d + 1))
        (measurable_pi_apply (m + d))) ((hF_d d).comp (Measurable.prodMk (measurable_pi_apply m)
          (measurable_pi_apply (m + d + 1)))) measurable_const)
  have hrhs_meas (m d : ℕ) : Measurable (rhsTerm m d) :=
    ((hφ_meas m).mono (Filtration.piLE.le m) le_rfl).mul ((ENNReal.measurable_ofReal.comp
        (((measurable_betteringProb ρ α).comp (measurable_pi_apply m)).mul ((measurable_const.sub
          ((measurable_betteringProb ρ α).comp (measurable_pi_apply m))).pow_const d))).mul
        ((measurable_lintegral_condPowerLawMeasure_prod ρ lam
          (G := fun y z ↦ F y (d + 1) z) (hF_d d)).comp (measurable_pi_apply m)))
  have hG_ae : ∀ᵐ ω ∂P, Antitone ω ∧ {j : ℕ | IsStrictLowerRecord ω j}.Infinite :=
    (ae_antitone_hesitantChainMeasure ρ α lam).and
      (ae_infinite_isStrictLowerRecord_hesitantChainMeasure ρ hα hlam hρ)
  have hlhs_ae : (fun ω ↦ f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
        F (nthLowerRecordValue ω k) (lowerInterRecordTime ω k) (nthLowerRecordValue ω (k + 1)))
      =ᵐ[P] fun ω ↦ ∑' m : ℕ, ∑' d : ℕ, term m d ω := by
    filter_upwards [hG_ae] with ω ⟨hanti, hinf⟩
    have hpos_int : 0 < lowerInterRecordTime ω k := by
      rw [lowerInterRecordTime_def]
      exact Nat.sub_pos_of_lt (strictMono_nthLowerRecordTime hinf (Nat.lt_succ_self k))
    set d₀ := lowerInterRecordTime ω k - 1
    have hd₀_eq : lowerInterRecordTime ω k = d₀ + 1 := by omega
    set m₀ := nthLowerRecordTime ω k
    obtain ⟨hstay0, hdrop0⟩ := firstDrop_of_nthLowerRecord_eq hanti hinf rfl hd₀_eq
    have hval_succ := (nthLowerRecord_next_of_firstDrop hanti hinf rfl hstay0 hdrop0).2
    rw [tsum_eq_single m₀ fun m' hm' ↦ by
        have hnot : ¬ (IsStrictLowerRecord ω m' ∧ lowerRecordCount ω m' = k) := fun h ↦
          hm' (nthLowerRecordTime_eq_of_isStrictLowerRecord_count h.1 h.2).symm
        simp [term, φ, ite_eq_right hnot],
      tsum_eq_single d₀ fun d' hd' ↦ by
        rcases lt_or_gt_of_ne hd' with hlt | hgt
        · dsimp only [term]
          rw [ite_eq_right ((stayInd_eq_one_iff m₀ d₀ ω).mp hstay0 d' hlt), mul_zero]
        · simp [term, stayInd_eq_zero_of_not m₀ d' (by push Not; exact ⟨d₀, hgt, hdrop0⟩)]]
    have hm₀_cond := isStrictLowerRecord_nthLowerRecordTime_and_count hinf k
    have hhist_eq : (fun i : Fin (k + 1) ↦ prefixRecVal m₀ i.1 ω) =
        fun i : Fin (k + 1) ↦ nthLowerRecordValue ω i.1 :=
      funext fun i ↦ prefixRecVal_eq_nthLowerRecordValue hinf rfl (Nat.le_of_lt_succ i.2)
    dsimp only [term, φ]; rw [ite_eq_left hm₀_cond, ite_eq_left hdrop0, hhist_eq, hstay0, mul_one,
      hd₀_eq, nthLowerRecordValue_def ω k, hval_succ]
  have hrhs_ae : (fun ω ↦ ∑' m : ℕ, ∑' d : ℕ, rhsTerm m d ω) =ᵐ[P]
      fun ω ↦ f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
        (∑' d : ℕ, ENNReal.ofReal (betteringProb ρ α (nthLowerRecordValue ω k) *
            (1 - betteringProb ρ α (nthLowerRecordValue ω k)) ^ d) *
          ∫⁻ z, F (nthLowerRecordValue ω k) (d + 1) z
            ∂condPowerLawMeasure ρ lam (nthLowerRecordValue ω k)) := by
    filter_upwards [hG_ae] with ω ⟨_, hinf⟩
    have hsum_m := tsum_prefixRec_eq hinf f_hist (fun m ↦ ∑' d : ℕ,
      ENNReal.ofReal (betteringProb ρ α (ω m) * (1 - betteringProb ρ α (ω m)) ^ d) *
        ∫⁻ z, F (ω m) (d + 1) z ∂condPowerLawMeasure ρ lam (ω m))
    simp only [rhsTerm, φ, ENNReal.tsum_mul_left] at hsum_m ⊢
    rw [nthLowerRecordValue_def ω k]; exact hsum_m
  rw [lintegral_congr_ae hlhs_ae,
    lintegral_tsum (fun m ↦ (Measurable.tsum fun d ↦ hterm_meas m d).aemeasurable)]
  simp_rw [show ∀ m, ∫⁻ ω, ∑' d : ℕ, term m d ω ∂P = ∫⁻ ω, ∑' d : ℕ, rhsTerm m d ω ∂P from
    fun m ↦ by
      rw [lintegral_tsum (fun d ↦ (hterm_meas m d).aemeasurable),
        lintegral_tsum (fun d ↦ (hrhs_meas m d).aemeasurable)]
      exact tsum_congr fun d ↦ lintegral_nthLowerRecord_step_piece ρ (α := α) hlam hρ m d
        (hφ_meas m) (Gd := fun y z ↦ F y (d + 1) z) (hF_d d)]
  rw [← lintegral_tsum (fun m ↦ (Measurable.tsum fun d ↦ hrhs_meas m d).aemeasurable)]
  exact lintegral_congr_ae hrhs_ae

/-- Single-step Markov disintegration at `nthLowerRecordTime · k` conditioned on the `k`-th
record value `nthLowerRecordValue · k`. -/
theorem lintegral_nthLowerRecord_single_step (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    {F : ℝ → ℕ → ℝ → ℝ≥0∞} (hF : Measurable (fun p : ℝ × ℕ × ℝ ↦ F p.1 p.2.1 p.2.2)) :
    ∫⁻ ω, h (nthLowerRecordValue ω k) *
          F (nthLowerRecordValue ω k) (lowerInterRecordTime ω k) (nthLowerRecordValue ω (k + 1))
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, h (nthLowerRecordValue ω k) *
          (∑' d : ℕ,
            ENNReal.ofReal (betteringProb ρ α (nthLowerRecordValue ω k) *
              (1 - betteringProb ρ α (nthLowerRecordValue ω k)) ^ d) *
            ∫⁻ z, F (nthLowerRecordValue ω k) (d + 1) z
              ∂condPowerLawMeasure ρ lam (nthLowerRecordValue ω k))
        ∂hesitantChainMeasure ρ α lam := by
  let f_hist : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun x ↦ h (x (Fin.last k))
  simpa [f_hist] using lintegral_nthLowerRecord_step ρ hα hlam hρ k
    (hh.comp (measurable_pi_apply (Fin.last k))) hF

/-- Conditional geometric probability mass formula for the inter-record waiting time
`lowerInterRecordTime ω k` given the current record value `nthLowerRecordValue ω k`. -/
theorem prob_lowerInterRecordTime_eq_given_recordValue (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k d : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    hesitantChainMeasure ρ α lam
        {ω | nthLowerRecordValue ω k ∈ A ∧ lowerInterRecordTime ω k = d + 1} =
      ∫⁻ y in A,
        ENNReal.ofReal (betteringProb ρ α y * (1 - betteringProb ρ α y) ^ d)
        ∂((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let h : ℝ → ℝ≥0∞ := A.indicator (1 : ℝ → ℝ≥0∞)
  let F : ℝ → ℕ → ℝ → ℝ≥0∞ := fun _ m _ ↦ if m = d + 1 then 1 else 0
  have hF : Measurable (fun p : ℝ × ℕ × ℝ ↦ F p.1 p.2.1 p.2.2) := Measurable.ite
    (measurable_fst.comp measurable_snd (measurableSet_singleton (d + 1)))
    measurable_const measurable_const
  have hmeas_set : MeasurableSet
      {ω : ℕ → ℝ | nthLowerRecordValue ω k ∈ A ∧ lowerInterRecordTime ω k = d + 1} :=
    (hA.preimage (measurable_nthLowerRecordValue k)).inter
      ((measurable_lowerInterRecordTime k) (measurableSet_singleton (d + 1)))
  have hind : {ω : ℕ → ℝ | nthLowerRecordValue ω k ∈ A ∧ lowerInterRecordTime ω k = d + 1}.indicator
        (1 : (ℕ → ℝ) → ℝ≥0∞) = fun ω ↦ h (nthLowerRecordValue ω k) * F (nthLowerRecordValue ω k)
          (lowerInterRecordTime ω k) (nthLowerRecordValue ω (k + 1)) := by
    ext ω; by_cases h1 : nthLowerRecordValue ω k ∈ A <;>
      by_cases h2 : lowerInterRecordTime ω k = d + 1 <;> simp [h, F, h1, h2]
  have hcollapse : (fun ω ↦ h (nthLowerRecordValue ω k) * (∑' m : ℕ, ENNReal.ofReal
          (betteringProb ρ α (nthLowerRecordValue ω k) *
            (1 - betteringProb ρ α (nthLowerRecordValue ω k)) ^ m) *
          ∫⁻ z, F (nthLowerRecordValue ω k) (m + 1) z
            ∂condPowerLawMeasure ρ lam (nthLowerRecordValue ω k))) =ᵐ[P]
      fun ω ↦ h (nthLowerRecordValue ω k) * ENNReal.ofReal (betteringProb ρ α
          (nthLowerRecordValue ω k) * (1 - betteringProb ρ α (nthLowerRecordValue ω k)) ^ d) := by
    filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
    have hcdf : 0 < cdf ρ (nthLowerRecordValue ω k) := by
      rw [nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k)
    have _ : IsProbabilityMeasure (condPowerLawMeasure ρ lam (nthLowerRecordValue ω k)) :=
      isProbabilityMeasure_condPowerLawMeasure ρ hlam hcdf
    rw [tsum_eq_single d fun m hm ↦ by
        dsimp only [F]; rw [ite_eq_right (by omega), lintegral_zero, mul_zero]]
    simp [F, measure_univ]
  have hg_meas : Measurable fun y : ℝ ↦
      h y * ENNReal.ofReal (betteringProb ρ α y * (1 - betteringProb ρ α y) ^ d) :=
    (measurable_one.indicator hA).mul (ENNReal.measurable_ofReal.comp
      ((measurable_betteringProb ρ α).mul
        ((measurable_const.sub (measurable_betteringProb ρ α)).pow_const d)))
  rw [← lintegral_indicator_one hmeas_set, hind, lintegral_nthLowerRecord_single_step ρ hα hlam hρ k
      (measurable_one.indicator hA) hF, lintegral_congr_ae hcollapse,
    ← lintegral_map hg_meas (measurable_nthLowerRecordValue k), ← lintegral_indicator hA]
  exact lintegral_congr fun y ↦ by by_cases hy : y ∈ A <;> simp [h, hy]

private lemma ae_cdf_pos_map_nthLowerRecordValue (ρ : Measure ℝ) (α lam : ℝ) (k : ℕ) :
    ∀ᵐ y ∂((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)), 0 < cdf ρ y :=
  (ae_map_iff (measurable_nthLowerRecordValue k).aemeasurable
    (measurableSet_lt measurable_const (monotone_cdf ρ).measurable)).mpr
    ((ae_cdf_pos_hesitantChainMeasure ρ α lam).mono fun ω hω ↦ by
      rw [nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k))

/-- Conditional geometric distribution of `lowerInterRecordTime ω k - 1` given
`nthLowerRecordValue ω k`: `condDistrib` equals `PaperLib.ProbabilityTheory.hesitantWaitingKernel`
almost
surely under the law of `nthLowerRecordValue · k`. -/
theorem condDistrib_lowerInterRecordTime_sub_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    condDistrib (fun ω ↦ lowerInterRecordTime ω k - 1) (fun ω ↦ nthLowerRecordValue ω k)
        (hesitantChainMeasure ρ α lam) =ᵐ[(hesitantChainMeasure ρ α lam).map
          (fun ω ↦ nthLowerRecordValue ω k)]
      hesitantWaitingKernel ρ α := by
  have _ := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let W : (ℕ → ℝ) → ℕ := fun ω ↦ lowerInterRecordTime ω k - 1
  have hW_meas : Measurable W := (measurable_lowerInterRecordTime k).sub measurable_const
  change condDistrib W (fun ω ↦ nthLowerRecordValue ω k) (hesitantChainMeasure ρ α lam) =ᵐ[_] _
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_nthLowerRecordValue k) hW_meas (Measure.ext_prod fun {s t} hs _ ↦ ?_)
  rw [Measure.map_apply ((measurable_nthLowerRecordValue k).prodMk hW_meas) (hs.prod .of_discrete),
    Measure.compProd_apply_prod hs .of_discrete]
  have hpre_eq : (fun ω ↦ (nthLowerRecordValue ω k, W ω)) ⁻¹' (s ×ˢ t)
      =ᵐ[hesitantChainMeasure ρ α lam] ⋃ d ∈ t,
        {ω | nthLowerRecordValue ω k ∈ s ∧ lowerInterRecordTime ω k = d + 1} := by
    filter_upwards [ae_pos_lowerInterRecordTime_hesitantChainMeasure ρ hα hlam hρ] with ω hpos
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, W]
    exact ⟨fun ⟨hsω, htω⟩ ↦ ⟨lowerInterRecordTime ω k - 1, htω, hsω, by have := hpos k; omega⟩,
      fun ⟨d, hd, hsω, hdt⟩ ↦ ⟨hsω, by simpa [hdt] using hd⟩⟩
  have hdisj : Pairwise (Disjoint on fun d : ℕ ↦
      {ω | nthLowerRecordValue ω k ∈ s ∧ lowerInterRecordTime ω k = d + 1}) := fun d₁ d₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (by have h := h1.2.symm.trans h2.2; omega)
  classical
  rw [measure_congr hpre_eq, measure_biUnion (Set.to_countable t) (fun a _ b _ hab ↦ hdisj hab)
      (fun d _ ↦ (hs.preimage (measurable_nthLowerRecordValue k)).inter
        ((measurable_lowerInterRecordTime k) (measurableSet_singleton (d + 1)))),
    _root_.tsum_subtype t (fun d ↦ (hesitantChainMeasure ρ α lam)
      {ω | nthLowerRecordValue ω k ∈ s ∧ lowerInterRecordTime ω k = d + 1})]
  simp_rw [Set.indicator_apply, prob_lowerInterRecordTime_eq_given_recordValue ρ hα hlam hρ k _ hs]
  have hmeas_term (d : ℕ) : Measurable fun y : ℝ ↦
      if d ∈ t then ENNReal.ofReal (betteringProb ρ α y * (1 - betteringProb ρ α y) ^ d)
      else 0 := by
    by_cases hd : d ∈ t
    · simp only [hd, ↓reduceIte]; exact ENNReal.measurable_ofReal.comp
        ((measurable_betteringProb ρ α).mul ((measurable_const.sub
          (measurable_betteringProb ρ α)).pow_const d))
    · simp only [hd, ↓reduceIte, measurable_const]
  rw [show (∑' d : ℕ, if d ∈ t then ∫⁻ y in s, ENNReal.ofReal (betteringProb ρ α y *
        (1 - betteringProb ρ α y) ^ d) ∂((hesitantChainMeasure ρ α lam).map
          (fun ω ↦ nthLowerRecordValue ω k)) else 0) =
      ∑' d : ℕ, ∫⁻ y in s, (if d ∈ t then ENNReal.ofReal (betteringProb ρ α y *
        (1 - betteringProb ρ α y) ^ d) else 0) ∂((hesitantChainMeasure ρ α lam).map
          (fun ω ↦ nthLowerRecordValue ω k)) from
      tsum_congr fun d ↦ by by_cases hd : d ∈ t <;> simp [hd],
    ← lintegral_tsum fun d ↦ (hmeas_term d).aemeasurable]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [ae_cdf_pos_map_nthLowerRecordValue ρ α lam k] with y hy _
  have hp : betteringUnitInterval ρ α y ≠ 0 := fun h0 ↦
    (betteringProb_pos hα hy).ne' (congrArg Subtype.val h0)
  rw [hesitantWaitingKernel_apply, measure_eq_tsum_ite_singleton _ t]
  refine tsum_congr fun d ↦ ?_; by_cases hd : d ∈ t
  · simp only [hd, ↓reduceIte, geometricMeasure_singleton hp d, betteringUnitInterval_def]; ring_nf
  · simp only [hd, ↓reduceIte]

/-- Upper-tail geometric probability for the inter-record waiting time `lowerInterRecordTime ω k`
given `nthLowerRecordValue ω k ∈ A`:
`P.real {ω | nthLowerRecordValue ω k ∈ A ∧ d < lowerInterRecordTime ω k} =
  ∫ y in A, (1 - betteringProb ρ α y) ^ d ∂(P.map (nthLowerRecordValue · k))`. -/
theorem probReal_lowerInterRecordTime_gt_given_recordValue (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) (k d : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    (hesitantChainMeasure ρ α lam).real
        {ω | nthLowerRecordValue ω k ∈ A ∧ d < lowerInterRecordTime ω k} =
      ∫ y in A, (1 - betteringProb ρ α y) ^ d
        ∂((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) := by
  let P := hesitantChainMeasure ρ α lam
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let μ := P.map (fun ω ↦ nthLowerRecordValue ω k)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_nthLowerRecordValue k).aemeasurable).mpr inferInstance
  let W : (ℕ → ℝ) → ℕ := fun ω ↦ lowerInterRecordTime ω k - 1
  have hW_meas : Measurable W := (measurable_lowerInterRecordTime k).sub measurable_const
  have hcomp : P.map (fun ω ↦ (nthLowerRecordValue ω k, W ω)) = μ ⊗ₘ hesitantWaitingKernel ρ α := by
    rw [← Measure.compProd_congr (condDistrib_lowerInterRecordTime_sub_one ρ hα hlam hρ k)]
    exact (compProd_map_condDistrib (measurable_nthLowerRecordValue k).aemeasurable
      hW_meas.aemeasurable).symm
  have hpre_eq : {ω | nthLowerRecordValue ω k ∈ A ∧ d < lowerInterRecordTime ω k} =ᵐ[P]
      (fun ω ↦ (nthLowerRecordValue ω k, W ω)) ⁻¹' (A ×ˢ {n : ℕ | d ≤ n}) :=
    (ae_pos_lowerInterRecordTime_hesitantChainMeasure ρ hα hlam hρ).mono fun ω hpos ↦ by
      have := hpos k
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, and_congr_right_iff, W]
      exact fun _ ↦ by omega
  have hmeas_enn : P {ω | nthLowerRecordValue ω k ∈ A ∧ d < lowerInterRecordTime ω k} =
      ∫⁻ y in A, (hesitantWaitingKernel ρ α y) {n | d ≤ n} ∂μ := by
    rw [measure_congr hpre_eq, ← Measure.map_apply
        ((measurable_nthLowerRecordValue k).prodMk hW_meas) (hA.prod .of_discrete),
      hcomp, Measure.compProd_apply_prod hA .of_discrete]
  have hint : IntegrableOn (fun y : ℝ ↦ (1 - betteringProb ρ α y) ^ d) A μ := by
    refine (Integrable.of_bound ((((measurable_const.sub
      (measurable_betteringProb ρ α)).pow_const d)).aestronglyMeasurable)
      1 (ae_of_all _ fun y ↦ ?_)).integrableOn
    have hnn := sub_nonneg.mpr (betteringProb_le_one ρ α y)
    have hle1 : (1 - betteringProb ρ α y) ^ d ≤ 1 :=
      pow_le_one₀ hnn (by linarith [betteringProb_nonneg ρ α y])
    change ‖(1 - betteringProb ρ α y) ^ d‖ ≤ 1; rwa [Real.norm_of_nonneg (pow_nonneg hnn d)]
  have hnn_int : 0 ≤ᵐ[μ.restrict A] fun y : ℝ ↦ (1 - betteringProb ρ α y) ^ d :=
    ae_of_all _ fun y ↦ pow_nonneg (sub_nonneg.mpr (betteringProb_le_one ρ α y)) d
  have hae_tail : ∀ᵐ y ∂μ, (hesitantWaitingKernel ρ α y) {n | d ≤ n} =
      ENNReal.ofReal ((1 - betteringProb ρ α y) ^ d) := by
    filter_upwards [ae_cdf_pos_map_nthLowerRecordValue ρ α lam k] with y hy
    have hp : betteringUnitInterval ρ α y ≠ 0 := fun h0 ↦
      (betteringProb_pos hα hy).ne' (congrArg Subtype.val h0)
    have hreal := TauCeti.Probability.geometricMeasure_real_Ici hp d
    rw [measureReal_def, betteringUnitInterval_def] at hreal
    rw [hesitantWaitingKernel_apply, ← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal]
  rw [← ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg (integral_nonneg_of_ae hnn_int),
    ofReal_measureReal, hmeas_enn, setLIntegral_congr_fun_ae hA (hae_tail.mono fun y hy _ ↦ hy),
    ofReal_integral_eq_lintegral_ofReal hint hnn_int]

/-- The initial lower record value `nthLowerRecordValue · 0` under `hesitantChainMeasure ρ α lam`
has law `powerLawMeasure ρ lam`. -/
theorem hasLaw_nthLowerRecordValue_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasLaw (fun ω : ℕ → ℝ ↦ nthLowerRecordValue ω 0) (powerLawMeasure ρ lam)
      (hesitantChainMeasure ρ α lam) := by
  have _ := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  refine ⟨(measurable_nthLowerRecordValue 0).aemeasurable, ?_⟩
  rw [show (fun ω : ℕ → ℝ ↦ nthLowerRecordValue ω 0) = fun ω ↦ ω 0 from
    funext nthLowerRecordValue_zero, map_eval_zero_hesitantChainMeasure]

/-- **Embedded Markov evolution of strict lower record values**: conditioned on the prefix of
record values `(nthLowerRecordValue ω 0, ..., nthLowerRecordValue ω k)`, the `(k + 1)`-st record
value `nthLowerRecordValue ω (k + 1)` is distributed according to `hesitantJumpKernel ρ lam
(nthLowerRecordValue ω k)`, independently of the hesitation parameter `α ≥ 0`. -/
theorem lintegral_nthLowerRecordValue_succ (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {f_hist : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f_hist)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) * g (nthLowerRecordValue ω (k + 1))
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          ∫⁻ z, g z ∂hesitantJumpKernel ρ lam (nthLowerRecordValue ω k)
        ∂hesitantChainMeasure ρ α lam := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let F : ℝ → ℕ → ℝ → ℝ≥0∞ := fun _ _ z ↦ g z
  have hF : Measurable (fun p : ℝ × ℕ × ℝ ↦ F p.1 p.2.1 p.2.2) :=
    hg.comp (measurable_snd.comp measurable_snd)
  refine (lintegral_nthLowerRecord_step ρ hα hlam hρ k hf hF).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
  have hcdf : 0 < cdf ρ (nthLowerRecordValue ω k) := by rw [nthLowerRecordValue_def]; exact hω _
  have htsum := tsum_ofReal_betteringProb_geom (betteringProb_pos hα hcdf)
    (betteringProb_le_one ρ α (nthLowerRecordValue ω k))
  dsimp only [F]; rw [ENNReal.tsum_mul_right, htsum, one_mul, hesitantJumpKernel_apply ρ hlam hcdf]

/-- **$\alpha$-invariance of the strict lower-record value process**: for all `0 ≤ α₁` and `0 ≤ α₂`,
every finite prefix `(nthLowerRecordValue · 0, ..., nthLowerRecordValue · k)` has the exact same
joint distribution under `hesitantChainMeasure ρ α₁ lam` and `hesitantChainMeasure ρ α₂ lam`. -/
theorem map_prefixLowerRecordValues_hesitantChainMeasure_eq (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α₁ α₂ lam : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    (hesitantChainMeasure ρ α₁ lam).map
        (fun ω (i : Fin (k + 1)) ↦ nthLowerRecordValue ω i.1) =
      (hesitantChainMeasure ρ α₂ lam).map
        (fun ω (i : Fin (k + 1)) ↦ nthLowerRecordValue ω i.1) := by
  induction k with
  | zero =>
    let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hfun : (fun ω (i : Fin 1) ↦ nthLowerRecordValue ω i.1) =
        e ∘ (fun ω ↦ nthLowerRecordValue ω 0) := by funext ω i; simp [e, Fin.eq_zero i]
    rw [hfun, ← Measure.map_map e.measurable (measurable_nthLowerRecordValue 0),
      ← Measure.map_map e.measurable (measurable_nthLowerRecordValue 0),
      (hasLaw_nthLowerRecordValue_zero ρ α₁ hlam).map_eq,
      (hasLaw_nthLowerRecordValue_zero ρ α₂ hlam).map_eq]
  | succ k ih =>
    let P₁ := hesitantChainMeasure ρ α₁ lam; let P₂ := hesitantChainMeasure ρ α₂ lam
    let _ : IsProbabilityMeasure P₁ := isProbabilityMeasure_hesitantChainMeasure ρ α₁ hlam
    let _ : IsProbabilityMeasure P₂ := isProbabilityMeasure_hesitantChainMeasure ρ α₂ hlam
    let pref (n : ℕ) (ω : ℕ → ℝ) (i : Fin (n + 1)) : ℝ := nthLowerRecordValue ω i.1
    have hpref_meas (n : ℕ) : Measurable (pref n) :=
      measurable_pi_iff.mpr fun i ↦ measurable_nthLowerRecordValue i.1
    let e : ℝ × (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 2) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
    have hcomp : pref (k + 1) = e ∘ fun ω ↦ (nthLowerRecordValue ω (k + 1), pref k ω) := by
      funext ω i; simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.lastCases (by simp [pref]) (fun j ↦ ?_) i
      dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]; simp [pref]
    have hpair_meas := (measurable_nthLowerRecordValue (k + 1)).prodMk (hpref_meas k)
    have hpair_eq : P₁.map (fun ω ↦ (nthLowerRecordValue ω (k + 1), pref k ω)) =
        P₂.map (fun ω ↦ (nthLowerRecordValue ω (k + 1), pref k ω)) := by
      refine Measure.ext_prod fun {B S} hB hS ↦ ?_
      rw [Measure.map_apply hpair_meas (hB.prod hS), Measure.map_apply hpair_meas (hB.prod hS)]
      have hind (P : Measure (ℕ → ℝ)) :
          P ((fun ω ↦ (nthLowerRecordValue ω (k + 1), pref k ω)) ⁻¹' (B ×ˢ S)) =
            ∫⁻ ω, S.indicator 1 (pref k ω) *
              B.indicator 1 (nthLowerRecordValue ω (k + 1)) ∂P := by
        rw [← lintegral_indicator_one ((hB.prod hS).preimage hpair_meas)]
        refine lintegral_congr fun ω ↦ ?_; by_cases h1 : pref k ω ∈ S <;>
          by_cases h2 : nthLowerRecordValue ω (k + 1) ∈ B <;> simp [h1, h2]
      have hint_rhs (P : Measure (ℕ → ℝ)) :
          ∫⁻ ω, S.indicator 1 (pref k ω) *
              ∫⁻ z, B.indicator 1 z ∂hesitantJumpKernel ρ lam (nthLowerRecordValue ω k) ∂P =
            ∫⁻ x in S, hesitantJumpKernel ρ lam (x (Fin.last k)) B ∂(P.map (pref k)) := by
        simp_rw [lintegral_indicator_one hB]
        change ∫⁻ ω, S.indicator 1 (pref k ω) *
            hesitantJumpKernel ρ lam (pref k ω (Fin.last k)) B ∂P = _
        have hm : Measurable fun x : Fin (k + 1) → ℝ ↦
            S.indicator 1 x * hesitantJumpKernel ρ lam (x (Fin.last k)) B :=
          (measurable_one.indicator hS).mul (((hesitantJumpKernel ρ lam).measurable_coe hB).comp
            (measurable_pi_apply (Fin.last k)))
        rw [← lintegral_map hm (hpref_meas k), ← lintegral_indicator hS]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
      rw [hind P₁, hind P₂, lintegral_nthLowerRecordValue_succ ρ hα₁ hlam hρ k
          (measurable_one.indicator hS) (measurable_one.indicator hB),
        lintegral_nthLowerRecordValue_succ ρ hα₂ hlam hρ k (measurable_one.indicator hS)
          (measurable_one.indicator hB), hint_rhs P₁, hint_rhs P₂, ih]
    change P₁.map (pref (k + 1)) = P₂.map (pref (k + 1))
    rw [hcomp, ← Measure.map_map e.measurable hpair_meas,
      ← Measure.map_map e.measurable hpair_meas, hpair_eq]

end StrongMarkovDisintegration

end PaperLib.ProbabilityTheory

end
