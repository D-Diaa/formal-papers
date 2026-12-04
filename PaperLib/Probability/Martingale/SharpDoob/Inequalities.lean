module

public import PaperLib.Probability.BrownianMotion.AzemaYor.TimeChange
public import PaperLib.Probability.Martingale.SharpDoob.Qualitative
public import PaperLib.Probability.Martingale.Trajectorial.Pathwise
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Sharp Continuous-Time Doob $L^p$ and $L^2$ Inequalities, Optimality, and Brownian Coincidence

This module builds on `PaperLib.Probability.Martingale.SharpDoob.Qualitative` and
`PaperLib.Probability.BrownianMotion.AzemaYor.TimeChange` to establish the sharp continuous-time
Doob $L^p$ ($1 < p$) and $L^2$ maximal inequalities with exact equality characterizations,
Cox–Burkholder–Peškir consequences, constant optimality, and unconditional Brownian
Itô-to-pathwise coincidence:

1. **Sharp continuous-time Doob $L^p$ and $L^2$ inequalities**:
   `ProbabilityTheory.sharp_doob_lp_ineq_and_eq_iff`,
   `ProbabilityTheory.integral_sub_sq_eq_sub_sub_two_mul_integral_mul`,
   `ProbabilityTheory.sharp_doob_l2_ineq`,
   `ProbabilityTheory.sharp_doob_l2_iff_sharp_doob_lp_two_of_martingale`, and
   `ProbabilityTheory.sharp_doob_l2_strict_improvement`.
2. **Cox–Burkholder–Peškir $L^2$, classical Doob $L^2$, attainment, and constant optimality**:
   `ProbabilityTheory.cox_burkholder_peskir_l2_ineq_and_eq_iff`,
   `ProbabilityTheory.doob_l2_ineq_and_eq_iff`,
   `ProbabilityTheory.exists_continuous_pos_martingale_attaining_sharp_doob_l2`,
   `ProbabilityTheory.doob_l2_constant_two_optimal`, and
   `ProbabilityTheory.cox_burkholder_peskir_constants_optimal`.
3. **Unconditional Brownian Itô-to-pathwise coincidence and `[Nontrivial]` separation witness**:
   `IsFilteredPreBrownianReal.itoIntegral_eq_pathwiseLeftStieltjesIntegral_runningMax`,
   `IsFilteredPreBrownianReal.integral_pathwiseLeftStieltjesIntegral_runningMax_eq_zero`,
   and `ProbabilityTheory.exists_nontrivial_sharp_doob_separation_witness`.

## Main declarations

* `ProbabilityTheory.sharp_doob_lp_ineq_and_eq_iff`,
  `ProbabilityTheory.integral_sub_sq_eq_sub_sub_two_mul_integral_mul`,
  `ProbabilityTheory.sharp_doob_l2_ineq`,
  `ProbabilityTheory.sharp_doob_l2_ineq_of_doob_meyer`,
  `ProbabilityTheory.sharp_doob_l2_iff_sharp_doob_lp_two_of_martingale`,
  `ProbabilityTheory.sharp_doob_l2_strict_improvement`,
  `ProbabilityTheory.cox_burkholder_peskir_l2_ineq_and_eq_iff`,
  `ProbabilityTheory.doob_l2_ineq_and_eq_iff`,
  `ProbabilityTheory.exists_continuous_pos_martingale_attaining_sharp_doob_l2`,
  `ProbabilityTheory.doob_l2_constant_two_optimal`,
  `ProbabilityTheory.cox_burkholder_peskir_constants_optimal`.
* `IsFilteredPreBrownianReal.itoIntegral_eq_pathwiseLeftStieltjesIntegral_runningMax`,
  `IsFilteredPreBrownianReal.integral_pathwiseLeftStieltjesIntegral_runningMax_eq_zero`,
  `ProbabilityTheory.exists_nontrivial_sharp_doob_separation_witness`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Sharp Continuous-Time Doob $L^p$ & $L^2$ Inequalities and Consequences -/

namespace ProbabilityTheory

section SharpDoobLpAndL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma integral_rpow_eq_eLpNorm_rpow {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nn : 0 ≤ᵐ[P] f) (hf : MemLp f (ENNReal.ofReal p) P) :
    ∫ ω, f ω ^ p ∂P = (eLpNorm f (ENNReal.ofReal p) P).toReal ^ p := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P = eLpNorm f (ENNReal.ofReal p) P ^ p := by
    have hc : ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P = ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P :=
      lintegral_congr_ae (hf_nn.mono fun ω hω ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp.le])
    rw [hc, h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (hf_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)
    (hf.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable, hlint,
    ENNReal.toReal_rpow]

private lemma integral_sq_eq_eLpNorm_two_sq {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal 2) P) :
    ∫ ω, f ω ^ 2 ∂P = (eLpNorm f (ENNReal.ofReal 2) P).toReal ^ 2 := by
  have h1 := integral_rpow_eq_eLpNorm_rpow (P := P) (f := fun ω ↦ |f ω|) (p := 2) zero_lt_two
    (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (f ω)) hf.abs
  have habs : eLpNorm (fun ω ↦ |f ω|) (ENNReal.ofReal 2) P = eLpNorm f (ENNReal.ofReal 2) P := by
    simpa only [Real.norm_eq_abs] using
      eLpNorm_norm (f := f) (p := ENNReal.ofReal 2) (μ := P) hf.aestronglyMeasurable
  rw [habs] at h1
  simpa only [Real.rpow_two, sq_abs] using h1

private lemma eLpNorm_le_eLpNorm_runningMax {S : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {p : ℝ}
    (ht : t ≤ T) (hS_nn : ∀ u ω, 0 ≤ S u ω) (hS_cad : ∀ ω, IsCadlag (S · ω))
    (hSt_lp : MemLp (S t) (ENNReal.ofReal p) P)
    (hBar_lp : MemLp (processRunningMax S T) (ENNReal.ofReal p) P) :
    (eLpNorm (S t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal :=
  ENNReal.toReal_mono hBar_lp.eLpNorm_ne_top <|
    eLpNorm_mono_real hSt_lp.aestronglyMeasurable fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn t ω)]
      exact le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) ⟨bot_le, ht⟩

private lemma integral_sub_sq_eq_eLpNorm_two_sq {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal 2) P) (hg : MemLp g (ENNReal.ofReal 2) P) :
    ∫ ω, (f ω - g ω) ^ 2 ∂P = (eLpNorm (fun ω ↦ f ω - g ω) (ENNReal.ofReal 2) P).toReal ^ 2 :=
  integral_sq_eq_eLpNorm_two_sq (hf.sub hg)

/-- **Sharp Continuous-Time Doob $L^p$ Inequality** with exact equality characterization for a
nonnegative càdlàg submartingale `S = M + A` (`M` martingale, `A` increasing right-continuous with
`A 0 = 0`, `1 < p`, `0 < ‖bar S_T‖_p`):
`‖bar S_T‖_p ≤ (p / (p - 1)) * ‖S_T‖_p - (1 / (p - 1)) * (‖S_0‖_p^p / ‖bar S_T‖_p^{p - 1})`,
with equality iff `∀ t ∈ Icc 0 T, A t =ᵐ[P] 0`, `bar S` is a.s. continuous on `[0, T]`, and
`∃ α ∈ Ico 1 (p / (p - 1)), processRunningMax S T =ᵐ[P] α • S T`. -/
theorem sharp_doob_lp_ineq_and_eq_iff [IsProbabilityMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    (hS : Submartingale S ℱ P) (hM : Martingale M ℱ P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) (hM_cad : ∀ ω, IsCadlag (M · ω))
    (hS0_lp : MemLp (S 0) (ENNReal.ofReal p) P)
    (hST_lp : MemLp (S T) (ENNReal.ofReal p) P)
    (hBar_lp : MemLp (processRunningMax S T) (ENNReal.ofReal p) P)
    (hBar_pos : 0 < (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal)
    (hA_int : Integrable (fun ω ↦ S 0 ω ^ (p - 1) * A T ω) P)
    (hM_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr hp).le)
      (M · ω) T) P)
    (hM_st_zero : ∫ ω, pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr hp).le)
      (M · ω) T ∂P = 0)
    (hA_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr hp).le)
      (A · ω) T) P) :
    (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal ≤
        (p / (p - 1)) * (eLpNorm (S T) (ENNReal.ofReal p) P).toReal -
        (1 / (p - 1)) *
          ((eLpNorm (S 0) (ENNReal.ofReal p) P).toReal ^ p /
            (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal ^ (p - 1)) ∧
      ((eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal =
          (p / (p - 1)) * (eLpNorm (S T) (ENNReal.ofReal p) P).toReal -
          (1 / (p - 1)) *
            ((eLpNorm (S 0) (ENNReal.ofReal p) P).toReal ^ p /
              (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal ^ (p - 1)) ↔
        (∀ t ∈ Icc 0 T, A t =ᵐ[P] 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (processRunningMax S · ω) (Icc 0 T)) ∧
          ∃ α ∈ Ico (1 : ℝ) (p / (p - 1)), processRunningMax S T =ᵐ[P] α • S T) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p - 1 := sub_pos.mpr hp
  let nBar := (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal
  let nST := (eLpNorm (S T) (ENNReal.ofReal p) P).toReal
  let nS0 := (eLpNorm (S 0) (ENNReal.ofReal p) P).toReal
  have hST_pos : 0 < nST :=
    eLpNorm_pos_of_submartingale_runningMax_pos hS hS_nn hS_cad hp0 hST_lp hBar_pos
  have hbar_nn : 0 ≤ᵐ[P] processRunningMax S T :=
    Filter.Eventually.of_forall fun ω ↦
      (hS_nn 0 ω).trans (le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) ⟨bot_le, bot_le⟩)
  have hbar_rpow : ∫ ω, processRunningMax S T ω ^ p ∂P = nBar ^ p :=
    integral_rpow_eq_eLpNorm_rpow hp0 hbar_nn hBar_lp
  have hS0_rpow : ∫ ω, S 0 ω ^ p ∂P = nS0 ^ p :=
    integral_rpow_eq_eLpNorm_rpow hp0 (Filter.Eventually.of_forall (hS_nn 0)) hS0_lp
  have hqual := qualitative_doob_lp_ineq_and_eq_iff hp hS.stronglyAdapted hM hA_mono hA0 hA_rc hSMA
    hS_nn hS_cad hM_cad hS0_lp hST_lp hBar_lp hA_int hM_st_int hM_st_zero hA_st_int
  have hhold := integral_rpow_sub_one_mul_le_eLpNorm hp hbar_nn
    (Filter.Eventually.of_forall (hS_nn T)) hBar_lp hST_lp
  have hhold_iff := integral_rpow_sub_one_mul_eq_eLpNorm_iff hp hbar_nn
    (Filter.Eventually.of_forall (hS_nn T)) hBar_lp hST_lp hBar_pos hST_pos
  have hA_term_nn : 0 ≤ ∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (Real.rpow_nonneg (hS_nn 0 ω) _)
      (by rw [← hA0 ω]; exact hA_mono ω zero_le)
  have hq_fac : 0 < p / (p - 1) := div_pos hp0 hq0
  have hBar_q_pos : 0 < nBar ^ (p - 1) := Real.rpow_pos_of_pos hBar_pos _
  have hBar_p_eq : nBar ^ p = nBar ^ (p - 1) * nBar := by
    rw [mul_comm, ← Real.rpow_one_add' hBar_pos.le (by linarith), add_sub_cancel]
  have hmul_rhs : nBar ^ (p - 1) *
        ((p / (p - 1)) * nST - (1 / (p - 1)) * (nS0 ^ p / nBar ^ (p - 1))) =
      (p / (p - 1)) * (nBar ^ (p - 1) * nST) - (1 / (p - 1)) * nS0 ^ p := by
    field_simp [hBar_q_pos.ne']
  have hrpow_le : nBar ^ p ≤ (p / (p - 1)) * (nBar ^ (p - 1) * nST) - (1 / (p - 1)) * nS0 ^ p := by
    have h1 := hqual.1; rw [hbar_rpow, hS0_rpow] at h1; nlinarith [hhold, hA_term_nn, hq_fac]
  have hineq : nBar ≤ (p / (p - 1)) * nST - (1 / (p - 1)) * (nS0 ^ p / nBar ^ (p - 1)) := by
    apply le_of_mul_le_mul_left _ hBar_q_pos; rw [← hBar_p_eq, hmul_rhs]; exact hrpow_le
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun ⟨hA0_ae, hcont, α, hα_mem, hα_ae⟩ ↦ ?_⟩⟩
  · have hrpow_eq : nBar ^ p =
        (p / (p - 1)) * (nBar ^ (p - 1) * nST) - (1 / (p - 1)) * nS0 ^ p := by
      have hm := congrArg (nBar ^ (p - 1) * ·) heq; rwa [← hBar_p_eq, hmul_rhs] at hm
    have hq1 := hqual.1; rw [hbar_rpow, hS0_rpow] at hq1
    have hA_term0 : ∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P = 0 := by nlinarith [hhold, hA_term_nn, hq_fac]
    have hhold_eq : ∫ ω, processRunningMax S T ω ^ (p - 1) * S T ω ∂P =
        nBar ^ (p - 1) * nST := by nlinarith [hhold, hA_term0, hq_fac]
    have hqual_eq : ∫ ω, processRunningMax S T ω ^ p ∂P =
        -(p / (p - 1)) * (∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P) +
        (p / (p - 1)) * (∫ ω, processRunningMax S T ω ^ (p - 1) * S T ω ∂P) -
        (1 / (p - 1)) * (∫ ω, S 0 ω ^ p ∂P) := by
      rw [hbar_rpow, hS0_rpow, hA_term0, hhold_eq]; linarith
    obtain ⟨hA_all0, hcont⟩ := hqual.2.mp hqual_eq
    obtain ⟨α, hα_pos, hα_ae⟩ := hhold_iff.mp hhold_eq
    have hS0_pos : 0 < nS0 := by
      have hM0_eq : ∀ ω, M 0 ω = S 0 ω := fun ω ↦ by linarith [hSMA 0 ω, hA0 ω]
      have hST_eq_MT : S T =ᵐ[P] M T :=
        (hA_all0 T ⟨bot_le, le_rfl⟩).mono fun ω hω ↦ by
          rw [hSMA T ω, show A T ω = 0 from hω, add_zero]
      have hint_M : ∫ ω, S T ω ∂P = ∫ ω, S 0 ω ∂P := by
        rw [integral_congr_ae hST_eq_MT,
          show ∫ ω, M T ω ∂P = ∫ ω, M 0 ω ∂P by
            simpa only [Measure.restrict_univ] using
              (hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm]
        simp_rw [hM0_eq]
      by_contra hle
      have hS0_ae0 : S 0 =ᵐ[P] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp
          ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg)
            |>.resolve_right hS0_lp.eLpNorm_ne_top)
      have hint_T0 : ∫ ω, S T ω ∂P = 0 := by rw [hint_M, integral_congr_ae hS0_ae0]; simp
      have hST_ae0 : S T =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (hS_nn T) (hS.integrable T)).mp hint_T0
      rw [show nST = (eLpNorm (S T) (ENNReal.ofReal p) P).toReal from rfl,
        eLpNorm_congr_ae hST_ae0, eLpNorm_zero, ENNReal.toReal_zero] at hST_pos
      exact lt_irrefl 0 hST_pos
    have hnorm_rel : nBar = α * nST := by
      dsimp only [nBar, nST]
      rw [eLpNorm_congr_ae hα_ae, eLpNorm_const_smul, Real.eNorm_eq_ofReal hα_pos.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le]
    have h1_le_α : 1 ≤ α := by
      have hle := eLpNorm_le_eLpNorm_runningMax (le_rfl : T ≤ T) hS_nn hS_cad hST_lp hBar_lp
      change nST ≤ nBar at hle; rw [hnorm_rel] at hle; nlinarith [hST_pos]
    have hα_lt : α < p / (p - 1) := by
      have hpos_term : 0 < (1 / (p - 1)) * (nS0 ^ p / nBar ^ (p - 1)) :=
        mul_pos (div_pos one_pos hq0) (div_pos (Real.rpow_pos_of_pos hS0_pos p) hBar_q_pos)
      change nBar = (p / (p - 1)) * nST - (1 / (p - 1)) * (nS0 ^ p / nBar ^ (p - 1)) at heq
      rw [hnorm_rel] at heq; nlinarith [hST_pos]
    exact ⟨hA_all0, hcont, α, ⟨h1_le_α, hα_lt⟩, hα_ae⟩
  · have hqual_eq := hqual.2.mpr ⟨hA0_ae, hcont⟩
    have hhold_eq := hhold_iff.mpr ⟨α, zero_lt_one.trans_le hα_mem.1, hα_ae⟩
    have hA_term0 : ∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P = 0 := by
      have h0 : (fun ω ↦ S 0 ω ^ (p - 1) * A T ω) =ᵐ[P] 0 :=
        (hA0_ae T ⟨bot_le, le_rfl⟩).mono fun ω hω ↦ by simp [show A T ω = 0 from hω]
      rw [integral_congr_ae h0]; exact integral_zero _ _
    rw [hbar_rpow, hS0_rpow, hA_term0, hhold_eq] at hqual_eq
    apply mul_left_cancel₀ hBar_q_pos.ne'
    change nBar ^ (p - 1) * nBar = nBar ^ (p - 1) *
      ((p / (p - 1)) * nST - (1 / (p - 1)) * (nS0 ^ p / nBar ^ (p - 1)))
    rw [← hBar_p_eq, hmul_rhs]; linarith

/-- **$L^2$ orthogonality identity for a submartingale `S = M + A`**:
`∫ (S_T - S_0)^2 = ∫ S_T^2 - ∫ S_0^2 - 2 ∫ S_0 A_T`. -/
theorem integral_sub_sq_eq_sub_sub_two_mul_integral_mul [IsFiniteMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hM : Martingale M ℱ P) (hA0 : ∀ ω, A 0 ω = 0) (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS0_l2 : MemLp (S 0) (ENNReal.ofReal 2) P)
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P)
    (hMT_l2 : MemLp (M T) (ENNReal.ofReal 2) P) :
    ∫ ω, (S T ω - S 0 ω) ^ 2 ∂P =
      ∫ ω, S T ω ^ 2 ∂P - ∫ ω, S 0 ω ^ 2 ∂P - 2 * ∫ ω, S 0 ω * A T ω ∂P := by
  have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hS0_2 : MemLp (S 0) 2 P := h2eq ▸ hS0_l2
  have hST_2 : MemLp (S T) 2 P := h2eq ▸ hST_l2
  have hMT_2 : MemLp (M T) 2 P := h2eq ▸ hMT_l2
  have hM0_eq : S 0 = M 0 := funext fun ω ↦ by linarith [hSMA 0 ω, hA0 ω]
  have hM0_2 : MemLp (M 0) 2 P := hM0_eq ▸ hS0_2
  have hAT_2 : MemLp (A T) 2 P :=
    (hST_2.sub hMT_2).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply]; linarith [hSMA T ω])
  have hS0_Mdiff_int : Integrable (S 0 * (M T - M 0)) P := hS0_2.integrable_mul (hMT_2.sub hM0_2)
  have hS0_AT_int : Integrable (fun ω ↦ S 0 ω * A T ω) P := hS0_2.integrable_mul hAT_2
  have hS0_Mdiff_zero : ∫ ω, S 0 ω * (M T ω - M 0 ω) ∂P = 0 := by
    have hsm : StronglyMeasurable[ℱ 0] (S 0) := hM0_eq ▸ hM.stronglyAdapted 0
    have hcond_M : P[M T - M 0 | ℱ 0] =ᵐ[P] 0 := by
      have h1 := condExp_sub (hM.integrable T) (hM.integrable 0) (ℱ 0)
      have h2 := hM.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ T)
      have h3 := condExp_of_stronglyMeasurable (ℱ.le 0) (hM.stronglyAdapted 0) (hM.integrable 0)
      filter_upwards [h1, h2] with ω h1ω h2ω
      change P[M T - M 0 | ℱ 0] ω = 0
      rw [h1ω]; simp only [Pi.sub_apply, h2ω, h3, sub_self]
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm hS0_Mdiff_int
      ((hM.integrable T).sub (hM.integrable 0))
    have hzero : P[S 0 * (M T - M 0) | ℱ 0] =ᵐ[P] 0 := by
      filter_upwards [hpull, hcond_M] with ω hpω hcω
      change P[S 0 * (M T - M 0) | ℱ 0] ω = 0
      rw [hpω]; simp [show P[M T - M 0 | ℱ 0] ω = 0 from hcω]
    change ∫ ω, (S 0 * (M T - M 0)) ω ∂P = 0
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae hzero]; exact integral_zero _ _
  have hpw : ∀ ω, (S T ω - S 0 ω) ^ 2 =
      S T ω ^ 2 - S 0 ω ^ 2 - 2 * (S 0 ω * (M T ω - M 0 ω)) - 2 * (S 0 ω * A T ω) := fun ω ↦ by
    have h := hSMA T ω; have h0 : S 0 ω = M 0 ω := congrFun hM0_eq ω; rw [h, h0]; ring
  let fa : Ω → ℝ := fun ω ↦ S T ω ^ 2 - S 0 ω ^ 2
  let fb : Ω → ℝ := fun ω ↦ 2 * (S 0 ω * (M T ω - M 0 ω))
  let fc : Ω → ℝ := fun ω ↦ 2 * (S 0 ω * A T ω)
  have ha : Integrable fa P := hST_2.integrable_sq.sub hS0_2.integrable_sq
  have hb : Integrable fb P := hS0_Mdiff_int.const_mul 2
  have hc : Integrable fc P := hS0_AT_int.const_mul 2
  simp_rw [hpw]
  change ∫ ω, (fa ω - fb ω - fc ω) ∂P = _
  rw [integral_sub (show Integrable (fun ω ↦ fa ω - fb ω) P from ha.sub hb) hc,
    integral_sub ha hb, integral_sub hST_2.integrable_sq hS0_2.integrable_sq,
    integral_const_mul, integral_const_mul, hS0_Mdiff_zero, mul_zero, sub_zero]

/-- **Sharp Continuous-Time Doob $L^2$ Inequality** via Doob–Meyer decomposition `S = M + A`
and pathwise Stieltjes integration: `‖bar S_T‖_2 ≤ ‖S_T‖_2 + ‖S_T - S_0‖_2`. -/
theorem sharp_doob_l2_ineq_of_doob_meyer [IsProbabilityMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS : Submartingale S ℱ P) (hM : Martingale M ℱ P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) (hM_cad : ∀ ω, IsCadlag (M · ω))
    (hS0_l2 : MemLp (S 0) (ENNReal.ofReal 2) P)
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P)
    (hMT_l2 : MemLp (M T) (ENNReal.ofReal 2) P)
    (hBar_l2 : MemLp (processRunningMax S T) (ENNReal.ofReal 2) P)
    (hM_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (M · ω) T) P)
    (hM_st_zero : ∫ ω, pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (M · ω) T ∂P = 0)
    (hA_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (A · ω) T) P) :
    (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ≤
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal +
        (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal := by
  have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hAT_l2 : MemLp (A T) 2 P :=
    ((h2eq ▸ hST_l2).sub (h2eq ▸ hMT_l2)).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply]; linarith [hSMA T ω])
  have hA_int : Integrable (fun ω ↦ S 0 ω ^ ((2 : ℝ) - 1) * A T ω) P := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (h2eq ▸ hS0_l2).integrable_mul hAT_l2
  have hqual := (qualitative_doob_lp_ineq_and_eq_iff one_lt_two hS.stronglyAdapted hM hA_mono hA0
    hA_rc hSMA hS_nn hS_cad hM_cad hS0_l2 hST_l2 hBar_l2 hA_int hM_st_int hM_st_zero hA_st_int).1
  have hbar_nn : 0 ≤ᵐ[P] processRunningMax S T :=
    Filter.Eventually.of_forall fun ω ↦
      (hS_nn 0 ω).trans (le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) ⟨bot_le, bot_le⟩)
  have hhold := integral_rpow_sub_one_mul_le_eLpNorm one_lt_two hbar_nn
    (Filter.Eventually.of_forall (hS_nn T)) hBar_l2 hST_l2
  have horth := integral_sub_sq_eq_sub_sub_two_mul_integral_mul hM hA0 hSMA hS0_l2 hST_l2 hMT_l2
  have hsq_bar := integral_sq_eq_eLpNorm_two_sq hBar_l2
  have hsq_ST := integral_sq_eq_eLpNorm_two_sq hST_l2
  have hsq_S0 := integral_sq_eq_eLpNorm_two_sq hS0_l2
  have hsq_diff := integral_sub_sq_eq_eLpNorm_two_sq hST_l2 hS0_l2
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hqual hhold
  simp only [Real.rpow_two, Real.rpow_one, div_one] at hqual hhold
  have hsq_le : ((eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal -
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal) ^ 2 ≤
      (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal ^ 2 := by
    nlinarith [hqual, hhold, horth, hsq_bar, hsq_ST, hsq_S0, hsq_diff]
  have habs := sq_le_sq.mp hsq_le
  rw [abs_of_nonneg ENNReal.toReal_nonneg] at habs
  linarith [(le_abs_self _).trans habs]

private def dyadicGridTime (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  uniformNNRealGrid T n ⟨min k (2 ^ n), Nat.lt_succ_of_le (Nat.min_le_right k (2 ^ n))⟩

private lemma monotone_dyadicGridTime (T : ℝ≥0) (n : ℕ) : Monotone (dyadicGridTime T n) :=
  fun _ _ hij ↦ (isGridPartition_uniformNNRealGrid T n).monotone
    (Fin.mk_le_mk.mpr (min_le_min_right (2 ^ n) hij))

private lemma dyadicGridTime_step (T : ℝ≥0) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicGridTime T (n + 1) (2 * k) = dyadicGridTime T n k := by
  have h2k : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
  apply NNReal.coe_injective
  simp only [dyadicGridTime, uniformNNRealGrid_apply]
  rw [Nat.min_eq_left hk, Nat.min_eq_left h2k]
  push_cast; rw [pow_succ']; ring

private lemma tendsto_dyadic_partialSups_runningMax {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    Tendsto (fun n ↦ partialSups (fun k ↦ f (dyadicGridTime T n k)) (2 ^ n)) atTop
      (𝓝 (processRunningMax (fun t _ ↦ f t) T ())) := by
  have hmono : Monotone fun n ↦ partialSups (fun k ↦ f (dyadicGridTime T n k)) (2 ^ n) := by
    refine monotone_nat_of_le_succ fun n ↦ partialSups_le _ (2 ^ n) _ fun k hk ↦ ?_
    have h2k : 2 * k ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
    rw [← dyadicGridTime_step T n k hk]
    exact le_partialSups_of_le (fun j ↦ f (dyadicGridTime T (n + 1) j)) h2k
  have hle : ∀ n, partialSups (fun k ↦ f (dyadicGridTime T n k)) (2 ^ n) ≤
      processRunningMax (fun t _ ↦ f t) T () := fun n ↦
    partialSups_le _ (2 ^ n) _ fun k _ ↦ le_processRunningMax_of_mem_Icc_of_isCadlag
      (X := fun t _ ↦ f t) (ω := ()) hf ((isGridPartition_uniformNNRealGrid T n).mem_Icc _)
  have hbdd : BddAbove (range fun n ↦ partialSups (fun k ↦ f (dyadicGridTime T n k)) (2 ^ n)) :=
    ⟨processRunningMax (fun t _ ↦ f t) T (), by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hsup : ⨆ n, partialSups (fun k ↦ f (dyadicGridTime T n k)) (2 ^ n) =
      processRunningMax (fun t _ ↦ f t) T () := by
    refine le_antisymm (ciSup_le hle) ?_
    rw [processRunningMax_le_iff_of_isCadlag (X := fun t _ ↦ f t) (ω := ()) hf]
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · refine le_trans ?_ (le_ciSup hbdd 0)
      have hT : f t = f (dyadicGridTime t 0 (2 ^ 0)) := by simp [dyadicGridTime]
      rw [hT]
      exact le_partialSups_of_le (fun k ↦ f (dyadicGridTime t 0 k)) le_rfl
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_gt, hδ_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htT).mp
        ((hf.isRightContinuous t) (Ioi_mem_nhds (sub_lt_self (f t) hε)))
      have hT_pos : (0 : ℝ) < T := NNReal.coe_pos.mpr (bot_le.trans_lt htT)
      let m : ℝ≥0 := min δ T
      have htm : (t : ℝ) < m := NNReal.coe_lt_coe.mpr (lt_min hδ_gt htT)
      have hmT : (m : ℝ) ≤ T := NNReal.coe_le_coe.mpr (min_le_right δ T)
      have htend0 : Tendsto (fun n : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div, div_eq_mul_inv] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (T : ℝ))
      obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds (sub_pos.mpr htm))).exists
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let k : ℕ := Nat.floor ((t : ℝ) * (2 : ℝ) ^ n / T) + 1
      have hk_gt : (t : ℝ) < (k : ℝ) * T / (2 : ℝ) ^ n := by
        have hfl : (t : ℝ) * (2 : ℝ) ^ n / T < (k : ℝ) := by
          dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
        rw [lt_div_iff₀ h2n]; exact (div_lt_iff₀ hT_pos).mp hfl
      have hk_lt : (k : ℝ) * T / (2 : ℝ) ^ n < m := by
        have hfl : ((k - 1 : ℕ) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ n / T := by
          dsimp only [k]; exact Nat.floor_le (by positivity)
        have h1 : ((k - 1 : ℕ) : ℝ) * T / (2 : ℝ) ^ n ≤ t := by
          rw [div_le_iff₀ h2n]; exact (le_div_iff₀ hT_pos).mp hfl
        have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by dsimp only [k]; push_cast; ring
        rw [hk_cast, add_mul, one_mul, add_div]; linarith
      have hk_le : k ≤ 2 ^ n := by
        have h1 : (k : ℝ) * T / (2 : ℝ) ^ n < T := hk_lt.trans_le hmT
        have h2 : (k : ℝ) < (2 : ℝ) ^ n := by
          nlinarith [(div_lt_iff₀ h2n).mp h1]
        exact_mod_cast h2.le
      have hmem_Ioo : dyadicGridTime T n k ∈ Ioo t δ := by
        have hval : (dyadicGridTime T n k : ℝ) = (k : ℝ) * T / (2 : ℝ) ^ n := by
          simp only [dyadicGridTime, uniformNNRealGrid_apply, Nat.min_eq_left hk_le]
          push_cast; ring
        refine ⟨NNReal.coe_lt_coe.mp (hval ▸ hk_gt),
          NNReal.coe_lt_coe.mp (hval ▸ hk_lt.trans_le (NNReal.coe_le_coe.mpr (min_le_left δ T)))⟩
      have hgt : f t - ε < f (dyadicGridTime T n k) := hδ_sub hmem_Ioo
      have hle_sup : f (dyadicGridTime T n k) ≤
          ⨆ j, partialSups (fun i ↦ f (dyadicGridTime T j i)) (2 ^ j) :=
        (le_partialSups_of_le (fun i ↦ f (dyadicGridTime T n i)) hk_le).trans (le_ciSup hbdd n)
      linarith
  rw [← hsup]
  exact tendsto_atTop_ciSup hmono hbdd

/-- **Sharp Continuous-Time Doob $L^2$ Inequality**: for every nonnegative càdlàg $L^2$
submartingale `S` on `[0, T]` over a finite measure space,
`‖bar S_T‖_2 ≤ ‖S_T‖_2 + ‖S_T - S_0‖_2`, together with `MemLp (processRunningMax S T) 2 P`.
Proved unconditionally via nested dyadic discretization and monotone convergence, without
requiring a Doob–Meyer decomposition or pathwise Stieltjes integration. -/
theorem sharp_doob_l2_ineq [IsFiniteMeasure P]
    {S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS : Submartingale S ℱ P) (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω))
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P) :
    MemLp (processRunningMax S T) (ENNReal.ofReal 2) P ∧
      (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ≤
        (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal +
          (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal := by
  have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hST_2 : MemLp (S T) 2 P := h2eq ▸ hST_l2
  let 𝒢 : ℕ → Filtration ℕ mΩ := fun n ↦
    ⟨fun k ↦ ℱ (dyadicGridTime T n k), fun _ _ hjk ↦ ℱ.mono (monotone_dyadicGridTime T n hjk),
      fun k ↦ ℱ.le (dyadicGridTime T n k)⟩
  let M : ℕ → Ω → ℝ := fun n ω ↦ partialSups (fun k ↦ S (dyadicGridTime T n k) ω) (2 ^ n)
  have hdisc_sub (n : ℕ) : Submartingale (fun k ω ↦ S (dyadicGridTime T n k) ω) (𝒢 n) P :=
    ⟨fun k ↦ hS.stronglyAdapted (dyadicGridTime T n k),
      fun _ _ hjk ↦ hS.ae_le_condExp (monotone_dyadicGridTime T n hjk),
      fun k ↦ hS.integrable (dyadicGridTime T n k)⟩
  have hM_eq (n : ℕ) : partialSups (fun k ω ↦ S (dyadicGridTime T n k) ω) (2 ^ n) = M n :=
    funext fun ω ↦ Pi.partialSups_apply _ _ _
  have hS0_eq (n : ℕ) : (fun ω ↦ S (dyadicGridTime T n 0) ω) = S 0 :=
    funext fun ω ↦ by simp [dyadicGridTime]
  have hST_eq (n : ℕ) : (fun ω ↦ S (dyadicGridTime T n (2 ^ n)) ω) = S T :=
    funext fun ω ↦ by simp [dyadicGridTime]
  have hM_nn (n : ℕ) (ω : Ω) : 0 ≤ M n ω :=
    (hS_nn 0 ω).trans (by
      have h0 : dyadicGridTime T n 0 = 0 := by simp [dyadicGridTime]
      rw [← h0]
      exact le_partialSups_of_le (fun k ↦ S (dyadicGridTime T n k) ω) (Nat.zero_le _))
  have hM_meas (n : ℕ) : Measurable (M n) := by
    rw [← hM_eq n]
    exact (((hdisc_sub n).stronglyAdapted.partialSups (2 ^ n)).mono ((𝒢 n).le (2 ^ n))).measurable
  have hM_mono : Monotone M := fun m n hmn ω ↦ by
    have hm : Monotone fun j ↦ partialSups (fun k ↦ S (dyadicGridTime T j k) ω) (2 ^ j) := by
      refine monotone_nat_of_le_succ fun j ↦ partialSups_le _ (2 ^ j) _ fun k hk ↦ ?_
      have h2k : 2 * k ≤ 2 ^ (j + 1) := by rw [pow_succ']; omega
      rw [← dyadicGridTime_step T j k hk]
      exact le_partialSups_of_le (fun i ↦ S (dyadicGridTime T (j + 1) i) ω) h2k
    exact hm hmn
  have hM_en_mono {m n : ℕ} (hmn : m ≤ n) (ω : Ω) : ‖M m ω‖ₑ ^ (2 : ℝ) ≤ ‖M n ω‖ₑ ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow (by
      rw [Real.eNorm_of_nonneg (hM_nn m ω), Real.eNorm_of_nonneg (hM_nn n ω)]
      exact ENNReal.ofReal_le_ofReal (hM_mono hmn ω)) zero_le_two
  have hbar_lim (ω : Ω) : Tendsto (fun n ↦ M n ω) atTop (𝓝 (processRunningMax S T ω)) :=
    tendsto_dyadic_partialSups_runningMax (hS_cad ω) T
  have hbar_meas : Measurable (processRunningMax S T) :=
    measurable_of_tendsto_metrizable hM_meas (tendsto_pi_nhds.mpr hbar_lim)
  have hM_sup (ω : Ω) : ‖processRunningMax S T ω‖ₑ ^ (2 : ℝ) = ⨆ n, ‖M n ω‖ₑ ^ (2 : ℝ) :=
    tendsto_nhds_unique
      ((((ENNReal.continuous_rpow_const (y := 2)).comp continuous_eNorm).tendsto _).comp
        (hbar_lim ω))
      (tendsto_atTop_iSup fun _ _ hmn ↦ hM_en_mono hmn ω)
  have hdisc_bd (n : ℕ) :
      eLpNorm (M n) 2 P ≤ eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P := by
    have h := (hdisc_sub n).eLpNorm_partialSups_le_add_two
      (.of_forall fun ω ↦ hS_nn _ ω) (2 ^ n) (by simpa only [hST_eq n] using hST_2)
    simpa only [hM_eq n, hS0_eq n, hST_eq n, Pi.sub_def] using h
  have hS0_2 : MemLp (S 0) 2 P := by
    have h0le : ∀ ω, |S 0 ω| ≤ M 0 ω := fun ω ↦ by
      rw [abs_of_nonneg (hS_nn 0 ω)]
      have h0 : dyadicGridTime T 0 0 = 0 := by simp [dyadicGridTime]
      simpa only [h0] using
        le_partialSups_of_le (fun k ↦ S (dyadicGridTime T 0 k) ω) (Nat.zero_le _)
    have hS0_sm : AEStronglyMeasurable (S 0) P :=
      ((hS.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
    have hsub0 := (hdisc_sub 0).eLpNorm_partialSups_le_of_nonneg
      (.of_forall fun ω ↦ hS_nn _ ω) (2 ^ 0) (p := 2) (by norm_num) (by norm_num)
      (by simpa only [hST_eq 0] using hST_2)
    rw [hM_eq 0, hST_eq 0] at hsub0
    have hsub21 : (2 : ℝ≥0∞) - 1 = 1 := by norm_cast
    have h0_fin : eLpNorm (M 0) 2 P < ⊤ :=
      lt_of_le_of_lt hsub0 (by
        rw [hsub21, div_one]
        exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top hST_2.eLpNorm_lt_top)
    exact lt_of_le_of_lt (eLpNorm_mono_real hS0_sm fun ω ↦ by
      simpa only [Real.norm_eq_abs] using h0le ω) h0_fin
  have hRHS_ne_top :
      eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hST_2.eLpNorm_ne_top, (hST_2.sub hS0_2).eLpNorm_ne_top⟩
  have hbar_enn :
      eLpNorm (processRunningMax S T) 2 P ≤
        eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P := by
    have hlint_eq : ∫⁻ ω, ‖processRunningMax S T ω‖ₑ ^ (2 : ℝ) ∂P =
        ⨆ n, ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P := by
      rw [← lintegral_iSup (fun n ↦ (hM_meas n).eNorm.pow_const 2)
        (fun _ _ hmn ω ↦ hM_en_mono hmn ω)]
      exact lintegral_congr hM_sup
    have hpow_le (n : ℕ) : ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P ≤
        (eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P) ^ (2 : ℝ) := by
      have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hM_meas n).aestronglyMeasurable
      rw [ENNReal.toReal_ofNat] at h1
      have h2 : ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm (M n) 2 P ^ (2 : ℝ) := by
        calc ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P
            = ((∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
          _ = eLpNorm (M n) 2 P ^ (2 : ℝ) := by rw [← h1]
      rw [h2]
      exact ENNReal.rpow_le_rpow (hdisc_bd n) zero_le_two
    have hbar_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hbar_meas.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat] at hbar_eq
    rw [hbar_eq, hlint_eq]
    calc (⨆ n, ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))
        ≤ ((eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P) ^ (2 : ℝ)) ^
            (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow (iSup_le hpow_le) (by norm_num)
      _ = eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  have hBar_2 : MemLp (processRunningMax S T) 2 P :=
    lt_of_le_of_lt hbar_enn hRHS_ne_top.lt_top
  refine ⟨h2eq ▸ hBar_2, ?_⟩
  rw [h2eq]
  calc (eLpNorm (processRunningMax S T) 2 P).toReal
      ≤ (eLpNorm (S T) 2 P + eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P).toReal :=
        ENNReal.toReal_mono hRHS_ne_top hbar_enn
    _ = (eLpNorm (S T) 2 P).toReal + (eLpNorm (fun ω ↦ S T ω - S 0 ω) 2 P).toReal :=
        ENNReal.toReal_add hST_2.eLpNorm_ne_top (hST_2.sub hS0_2).eLpNorm_ne_top

/-- For a martingale (`A T = 0`), the sharp $L^2$ bound `‖bar S_T‖_2 ≤ ‖S_T‖_2 + ‖S_T - S_0‖_2`
is algebraically equivalent to the sharp $L^p$ bound at `p = 2`:
`‖bar S_T‖_2 ≤ 2 ‖S_T‖_2 - ‖S_0‖_2^2 / ‖bar S_T‖_2`. -/
theorem sharp_doob_l2_iff_sharp_doob_lp_two_of_martingale [IsFiniteMeasure P]
    {S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hS : Martingale S ℱ P)
    (hS_nn : ∀ t ω, 0 ≤ S t ω) (hS_cad : ∀ ω, IsCadlag (S · ω))
    (hS0_l2 : MemLp (S 0) (ENNReal.ofReal 2) P)
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P)
    (hBar_l2 : MemLp (processRunningMax S T) (ENNReal.ofReal 2) P) :
    ((eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ≤
        (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal +
          (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal) ↔
      ((eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ≤
        2 * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal -
          (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2 /
            (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal) := by
  have horth := integral_sub_sq_eq_sub_sub_two_mul_integral_mul (A := 0) hS
    (fun _ ↦ rfl) (fun _ _ ↦ (add_zero _).symm) hS0_l2 hST_l2 hST_l2
  simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero] at horth
  have hsq_diff := integral_sub_sq_eq_eLpNorm_two_sq hST_l2 hS0_l2
  have hsq_ST := integral_sq_eq_eLpNorm_two_sq hST_l2
  have hsq_S0 := integral_sq_eq_eLpNorm_two_sq hS0_l2
  have hdiff_eq : (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal =
      Real.sqrt ((eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ^ 2 -
        (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2) := by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg]; congr 1; linarith
  have hS0_le_ST : (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ≤
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal := by
    have habs := sq_le_sq.mp (show (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2 ≤
        (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ^ 2 by
      nlinarith [horth, hsq_diff, hsq_ST, hsq_S0,
        sq_nonneg (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal])
    rwa [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at habs
  have hS0_le_bar := eLpNorm_le_eLpNorm_runningMax (zero_le : (0 : ℝ≥0) ≤ T) hS_nn hS_cad hS0_l2
    hBar_l2
  rw [hdiff_eq, ← doobPsi_two_le_iff ENNReal.toReal_nonneg hS0_le_bar hS0_le_ST, doobPsi_two,
    div_mul_eq_div_div_swap]
  constructor <;> intro h <;> linarith

/-- **Strict improvement of the sharp $L^2$ bound over the $p = 2$ specialization** for a true
submartingale with `0 < ∫ S_0 A_T`: `‖S_T - S_0‖_2 < √(‖S_T‖_2^2 - ‖S_0‖_2^2)`. -/
theorem sharp_doob_l2_strict_improvement [IsFiniteMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hM : Martingale M ℱ P) (hA0 : ∀ ω, A 0 ω = 0) (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS0_l2 : MemLp (S 0) (ENNReal.ofReal 2) P)
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P)
    (hMT_l2 : MemLp (M T) (ENNReal.ofReal 2) P)
    (hpos : 0 < ∫ ω, S 0 ω * A T ω ∂P) :
    (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal <
      Real.sqrt ((eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ^ 2 -
        (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2) := by
  have horth := integral_sub_sq_eq_sub_sub_two_mul_integral_mul hM hA0 hSMA hS0_l2 hST_l2 hMT_l2
  have hsq_diff := integral_sub_sq_eq_eLpNorm_two_sq hST_l2 hS0_l2
  have hsq_ST := integral_sq_eq_eLpNorm_two_sq hST_l2
  have hsq_S0 := integral_sq_eq_eLpNorm_two_sq hS0_l2
  rw [← Real.sqrt_sq ENNReal.toReal_nonneg]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- **Cox–Burkholder–Peškir $L^2$ inequality with exact equality characterization**:
`∫ bar S_T^2 ≤ 4 ∫ S_T^2 - 2 ∫ S_0^2`, with equality iff `processRunningMax S T =ᵐ[P] 0`. -/
theorem cox_burkholder_peskir_l2_ineq_and_eq_iff [IsProbabilityMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS : Submartingale S ℱ P) (hM : Martingale M ℱ P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) (hM_cad : ∀ ω, IsCadlag (M · ω))
    (hS0_l2 : MemLp (S 0) (ENNReal.ofReal 2) P)
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P)
    (hMT_l2 : MemLp (M T) (ENNReal.ofReal 2) P)
    (hBar_l2 : MemLp (processRunningMax S T) (ENNReal.ofReal 2) P)
    (hM_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (M · ω) T) P)
    (hM_st_zero : ∫ ω, pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (M · ω) T ∂P = 0)
    (hA_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (A · ω) T) P) :
    ∫ ω, processRunningMax S T ω ^ 2 ∂P ≤ 4 * (∫ ω, S T ω ^ 2 ∂P) - 2 * (∫ ω, S 0 ω ^ 2 ∂P) ∧
      (∫ ω, processRunningMax S T ω ^ 2 ∂P = 4 * (∫ ω, S T ω ^ 2 ∂P) - 2 * (∫ ω, S 0 ω ^ 2 ∂P) ↔
        processRunningMax S T =ᵐ[P] 0) := by
  have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hl2 := (sharp_doob_l2_ineq hS hS_nn hS_cad hST_l2).2
  have horth := integral_sub_sq_eq_sub_sub_two_mul_integral_mul hM hA0 hSMA hS0_l2 hST_l2 hMT_l2
  have hsq_bar := integral_sq_eq_eLpNorm_two_sq hBar_l2
  have hsq_ST := integral_sq_eq_eLpNorm_two_sq hST_l2
  have hsq_S0 := integral_sq_eq_eLpNorm_two_sq hS0_l2
  have hsq_diff := integral_sub_sq_eq_eLpNorm_two_sq hST_l2 hS0_l2
  have hA_term_nn : 0 ≤ ∫ ω, S 0 ω * A T ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hS_nn 0 ω) (by rw [← hA0 ω]; exact hA_mono ω zero_le)
  have hbar_sq_le : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ^ 2 ≤
      ((eLpNorm (S T) (ENNReal.ofReal 2) P).toReal +
        (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hl2 2
  have hineq : ∫ ω, processRunningMax S T ω ^ 2 ∂P ≤
      4 * (∫ ω, S T ω ^ 2 ∂P) - 2 * (∫ ω, S 0 ω ^ 2 ∂P) := by
    nlinarith [hbar_sq_le, hsq_bar, hsq_ST, hsq_S0, hsq_diff, horth, hA_term_nn,
      sq_nonneg ((eLpNorm (S T) (ENNReal.ofReal 2) P).toReal -
        (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal)]
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun hbar0 ↦ ?_⟩⟩
  · have hbar_n0 : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal = 0 := by
      by_contra hne
      have hBar_pos : 0 < (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hdiff_eq_ST : (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal =
          (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by
          nlinarith [hbar_sq_le, hsq_bar, hsq_ST, hsq_S0, hsq_diff, horth, hA_term_nn, heq]))
      have hS0_sq0 : ∫ ω, S 0 ω ^ 2 ∂P = 0 := by
        nlinarith [horth, hsq_diff, hsq_ST, hsq_S0, hdiff_eq_ST, hA_term_nn]
      have hS0_norm0 : (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal = 0 :=
        sq_eq_zero_iff.mp (by linarith [hsq_S0, hS0_sq0])
      have hS0_ae0 : S 0 =ᵐ[P] 0 :=
        (eLpNorm_eq_zero_iff (by norm_num)).mp
          ((ENNReal.toReal_eq_zero_iff _).mp hS0_norm0 |>.resolve_right hS0_l2.eLpNorm_ne_top)
      have hAT_l2 : MemLp (A T) 2 P :=
        ((h2eq ▸ hST_l2).sub (h2eq ▸ hMT_l2)).ae_eq (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Pi.sub_apply]; linarith [hSMA T ω])
      have hA_int : Integrable (fun ω ↦ S 0 ω ^ ((2 : ℝ) - 1) * A T ω) P := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
          (h2eq ▸ hS0_l2).integrable_mul hAT_l2
      have hsharp := sharp_doob_lp_ineq_and_eq_iff one_lt_two hS hM hA_mono hA0 hA_rc hSMA hS_nn
        hS_cad hM_cad hS0_l2 hST_l2 hBar_l2 hBar_pos hA_int hM_st_int hM_st_zero hA_st_int
      have hsharp_eq : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal =
          2 / (2 - 1) * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal -
          1 / (2 - 1) * ((eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ (2 : ℝ) /
            (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ^ ((2 : ℝ) - 1)) := by
        rw [hS0_norm0, Real.zero_rpow two_ne_zero, zero_div, mul_zero, sub_zero,
          show (2 : ℝ) / (2 - 1) = 2 by norm_num]
        exact (sq_eq_sq₀ ENNReal.toReal_nonneg
          (mul_nonneg zero_le_two ENNReal.toReal_nonneg)).mp
          (by linarith [hsq_bar, hsq_ST, hS0_sq0, heq])
      obtain ⟨hA_all0, _, _, _, _⟩ := hsharp.2.mp hsharp_eq
      have hST_eq_MT : S T =ᵐ[P] M T :=
        (hA_all0 T ⟨bot_le, le_rfl⟩).mono fun ω hω ↦ by
          rw [hSMA T ω, show A T ω = 0 from hω, add_zero]
      have hint_T0 : ∫ ω, S T ω ∂P = 0 := by
        rw [integral_congr_ae hST_eq_MT,
          show ∫ ω, M T ω ∂P = ∫ ω, M 0 ω ∂P by
            simpa only [Measure.restrict_univ] using
              (hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm]
        simp_rw [show ∀ ω, M 0 ω = S 0 ω from fun ω ↦ by linarith [hSMA 0 ω, hA0 ω]]
        rw [integral_congr_ae hS0_ae0]; exact integral_zero _ _
      have hST_ae0 : S T =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (hS_nn T) (hS.integrable T)).mp hint_T0
      have hST_pos := eLpNorm_pos_of_submartingale_runningMax_pos hS hS_nn hS_cad zero_lt_two
        hST_l2 hBar_pos
      rw [eLpNorm_congr_ae hST_ae0, eLpNorm_zero, ENNReal.toReal_zero] at hST_pos
      exact lt_irrefl 0 hST_pos
    exact (eLpNorm_eq_zero_iff (by norm_num)).mp
      ((ENNReal.toReal_eq_zero_iff _).mp hbar_n0 |>.resolve_right hBar_l2.eLpNorm_ne_top)
  · have hST_ae0 : S T =ᵐ[P] 0 := hbar0.mono fun ω hω ↦
      le_antisymm ((le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω)
        ⟨bot_le, le_rfl⟩).trans_eq hω) (hS_nn T ω)
    have hS0_ae0 : S 0 =ᵐ[P] 0 := hbar0.mono fun ω hω ↦
      le_antisymm ((le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω)
        ⟨bot_le, bot_le⟩).trans_eq hω) (hS_nn 0 ω)
    have h0_bar : (fun ω ↦ processRunningMax S T ω ^ 2) =ᵐ[P] 0 :=
      hbar0.mono fun ω hω ↦ by simp [show processRunningMax S T ω = 0 from hω]
    have h0_ST : (fun ω ↦ S T ω ^ 2) =ᵐ[P] 0 :=
      hST_ae0.mono fun ω hω ↦ by simp [show S T ω = 0 from hω]
    have h0_S0 : (fun ω ↦ S 0 ω ^ 2) =ᵐ[P] 0 :=
      hS0_ae0.mono fun ω hω ↦ by simp [show S 0 ω = 0 from hω]
    rw [integral_congr_ae h0_bar, integral_congr_ae h0_ST, integral_congr_ae h0_S0]
    simp

/-- **Classical continuous-time `(Doob-L^2)` inequality with exact equality characterization**:
`‖bar S_T‖_2 ≤ 2 ‖S_T‖_2`, with equality iff `processRunningMax S T =ᵐ[P] 0`. -/
theorem doob_l2_ineq_and_eq_iff [IsProbabilityMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS : Submartingale S ℱ P) (hM : Martingale M ℱ P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) (hM_cad : ∀ ω, IsCadlag (M · ω))
    (hS0_l2 : MemLp (S 0) (ENNReal.ofReal 2) P)
    (hST_l2 : MemLp (S T) (ENNReal.ofReal 2) P)
    (hMT_l2 : MemLp (M T) (ENNReal.ofReal 2) P)
    (hBar_l2 : MemLp (processRunningMax S T) (ENNReal.ofReal 2) P)
    (hM_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (M · ω) T) P)
    (hM_st_zero : ∫ ω, pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (M · ω) T ∂P = 0)
    (hA_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
      (rpowStieltjes (runningMaxStieltjes (hS_cad ω))
        (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) (sub_pos.mpr one_lt_two).le)
      (A · ω) T) P) :
    (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ≤
        2 * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ∧
      ((eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal =
          2 * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ↔
        processRunningMax S T =ᵐ[P] 0) := by
  have hcbp := cox_burkholder_peskir_l2_ineq_and_eq_iff hS hM hA_mono hA0 hA_rc hSMA hS_nn
    hS_cad hM_cad hS0_l2 hST_l2 hMT_l2 hBar_l2 hM_st_int hM_st_zero hA_st_int
  have hsq_bar := integral_sq_eq_eLpNorm_two_sq hBar_l2
  have hsq_ST := integral_sq_eq_eLpNorm_two_sq hST_l2
  have hS0_nn : 0 ≤ ∫ ω, S 0 ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hineq : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ≤
      2 * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal := by
    have habs := sq_le_sq.mp (show (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ^ 2
        ≤ (2 * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal) ^ 2 by
      nlinarith [hcbp.1, hsq_bar, hsq_ST, hS0_nn])
    rwa [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)] at habs
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun hbar0 ↦ ?_⟩⟩
  · have hbar_sq : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal ^ 2 =
        4 * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ^ 2 := by rw [heq]; ring
    have hS0_0 : ∫ ω, S 0 ω ^ 2 ∂P = 0 := by linarith [hcbp.1, hsq_bar, hsq_ST, hS0_nn, hbar_sq]
    exact hcbp.2.mp (by linarith [hsq_bar, hsq_ST, hS0_0, hbar_sq])
  · have hST_ae0 : S T =ᵐ[P] 0 := hbar0.mono fun ω hω ↦
      le_antisymm ((le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω)
        ⟨bot_le, le_rfl⟩).trans_eq hω) (hS_nn T ω)
    rw [eLpNorm_congr_ae hbar0, eLpNorm_congr_ae hST_ae0, eLpNorm_zero, ENNReal.toReal_zero,
      mul_zero]

/-- **Sharpness / attainment of the sharp Doob $L^2$ inequality**: for every `0 < x₀ ≤ x₁` and
`0 < T`, there exists a continuous positive martingale `S` with `‖S_0‖_2 = x₀`, `‖S_T‖_2 = x₁`,
and `‖bar S_T‖_2 = ‖S_T‖_2 + ‖S_T - S_0‖_2`. -/
theorem exists_continuous_pos_martingale_attaining_sharp_doob_l2 {x₀ x₁ : ℝ} {T : ℝ≥0}
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
      (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧ (∀ ω, S 0 ω = x₀) ∧
      Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
      (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal = x₀ ∧
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal = x₁ ∧
      (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal =
        (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal +
          (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, S, α, hα_mem, hcont, hpos, hS0, hmart, hmem, hn0, hnT, hbar_eq, hlp⟩ :=
    exists_continuous_pos_martingale_attaining_sharp_doob_lp one_lt_two hx₀ hx₁ hT
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_mem.1
  have horth := integral_sub_sq_eq_sub_sub_two_mul_integral_mul (A := 0) hmart
    (fun _ ↦ rfl) (fun _ _ ↦ (add_zero _).symm) (hmem 0) (hmem T) (hmem T)
  simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero] at horth
  have hsq_diff := integral_sub_sq_eq_eLpNorm_two_sq (hmem T) (hmem 0)
  have hsq_ST := integral_sq_eq_eLpNorm_two_sq (hmem T)
  have hsq_S0 := integral_sq_eq_eLpNorm_two_sq (hmem 0)
  have hdiff_eq : (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal =
      Real.sqrt ((eLpNorm (S T) (ENNReal.ofReal 2) P).toReal ^ 2 -
        (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2) := by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg]; congr 1; linarith
  have hpsi_eq : doobPsi 2 (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal
      (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal =
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal := by
    rw [doobPsi_two, div_mul_eq_div_div_swap]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, div_one] at hlp
    linarith
  have hS0_le_bar : (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ≤
      (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal := by
    have h1 : processRunningMax S T =ᵐ[P] α • S T := Filter.Eventually.of_forall hbar_eq
    rw [eLpNorm_congr_ae h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal hα_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le, hn0, hnT]
    nlinarith [hα_mem.1, hx₀, hx₁]
  have hS0_le_ST : (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ≤
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal := by rw [hn0, hnT]; exact hx₁
  have heq_l2 : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal =
      (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal +
        (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal := by
    rw [hdiff_eq]
    exact (strictMonoOn_doobPsi one_lt_two ENNReal.toReal_nonneg).injOn hS0_le_bar
      (hS0_le_ST.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      (hpsi_eq.trans (doobPsi_two_inv ENNReal.toReal_nonneg hS0_le_ST).symm)
  exact ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hS0, hmart, hmem, hn0, hnT, heq_l2⟩

/-- **Optimality of the constant `2` in `(Doob-L^2)`** (Dubins–Gilat): for every `C < 2` and
`0 < T`, there exists a continuous positive `L²` martingale `S` on `[0, T]` with
`C * ‖S_T‖_2 < ‖bar S_T‖_2`. -/
theorem doob_l2_constant_two_optimal {C : ℝ} (hC : C < 2) {T : ℝ≥0} (hT : 0 < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
      (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
      Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
      C * (eLpNorm (S T) (ENNReal.ofReal 2) P).toReal <
        (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal := by
  let α : ℝ := (max 1 C + 2) / 2
  have h1_le_α : 1 ≤ α := by dsimp [α]; linarith [le_max_left 1 C]
  have hC_lt_α : C < α := by dsimp [α]; linarith [le_max_right 1 C]
  have hα_lt_2 : α < 2 := by dsimp [α]; linarith [max_lt one_lt_two hC]
  have hden_pos : 0 < α * (2 - α) := mul_pos (zero_lt_one.trans_le h1_le_α) (sub_pos.mpr hα_lt_2)
  let x₁ : ℝ := (1 / (α * (2 - α))) ^ ((1 : ℝ) / 2)
  have hx₁_ge_1 : 1 ≤ x₁ :=
    Real.one_le_rpow ((one_le_div hden_pos).mpr (by nlinarith [sq_nonneg (α - 1)])) (by norm_num)
  obtain ⟨Ω, mΩ, P, hP, ℱ, S, α', hα'_mem, hcont, hpos, _, hmart, hmem, hn0, hnT, hbar_eq, hlp⟩ :=
    exists_continuous_pos_martingale_attaining_sharp_doob_lp one_lt_two one_pos hx₁_ge_1 hT
  have hα'_pos : 0 < α' := zero_lt_one.trans_le hα'_mem.1
  have hBar_eq : (eLpNorm (processRunningMax S T) (ENNReal.ofReal 2) P).toReal = α' * x₁ := by
    have hsmul : processRunningMax S T =ᵐ[P] α' • S T := Filter.Eventually.of_forall hbar_eq
    rw [eLpNorm_congr_ae hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hα'_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα'_pos.le, hnT]
  have hα'_eq : α' = α := by
    have huniq := existsUnique_azemaYor_alpha one_lt_two one_pos hx₁_ge_1
    have hα_sol : α ∈ Ico 1 ((2 : ℝ) / (2 - 1)) ∧
        ((1 : ℝ) ^ (2 : ℝ) / (α ^ ((2 : ℝ) - 1) * (2 - (2 - 1) * α))) ^ ((1 : ℝ) / 2) = x₁ := by
      refine ⟨⟨h1_le_α, by norm_num; exact hα_lt_2⟩, ?_⟩
      rw [show (2 : ℝ) - 1 = 1 by norm_num]
      simp only [Real.rpow_one, Real.one_rpow, one_mul]; rfl
    have hα'_sol : α' ∈ Ico 1 ((2 : ℝ) / (2 - 1)) ∧
        ((1 : ℝ) ^ (2 : ℝ) / (α' ^ ((2 : ℝ) - 1) * (2 - (2 - 1) * α'))) ^ ((1 : ℝ) / 2) = x₁ := by
      refine ⟨hα'_mem, ?_⟩
      rw [hBar_eq, hn0, hnT] at hlp
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at hlp ⊢
      simp only [Real.rpow_one, Real.rpow_two, div_one, one_pow, one_mul] at hlp ⊢
      have hx₁_pos : 0 < x₁ := zero_lt_one.trans_le hx₁_ge_1
      have hden' : α' * (2 - α') = 1 / x₁ ^ 2 := by
        have hmul := congrArg (α' * x₁ * ·) hlp
        field_simp [hα'_pos.ne', hx₁_pos.ne'] at hmul ⊢; linarith
      rw [hden', one_div_one_div, ← Real.rpow_two, ← Real.rpow_mul hx₁_pos.le]; norm_num
    exact huniq.unique hα'_sol hα_sol
  refine ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hmart, hmem, ?_⟩
  rw [hnT, hBar_eq, hα'_eq]
  exact mul_lt_mul_of_pos_right hC_lt_α (zero_lt_one.trans_le hx₁_ge_1)

/-- **Optimality of BOTH constants `4` and `2` in the Cox–Burkholder–Peškir $L^2$ inequality**:
for any `T > 0`:
1. for every `C₁ < 4`, there exists a continuous positive `L²` martingale `S` with
   `C₁ * ∫ S_T^2 - 2 * ∫ S_0^2 < ∫ bar S_T^2`;
2. for every `C₂ > 2`, there exists a continuous positive `L²` martingale `S` with
   `4 * ∫ S_T^2 - C₂ * ∫ S_0^2 < ∫ bar S_T^2`. -/
theorem cox_burkholder_peskir_constants_optimal {T : ℝ≥0} (hT : 0 < T) :
    (∀ C₁ : ℝ, C₁ < 4 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
        (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
        Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
        MemLp (processRunningMax S T) (ENNReal.ofReal 2) P ∧
        C₁ * (∫ ω, S T ω ^ 2 ∂P) - 2 * (∫ ω, S 0 ω ^ 2 ∂P) <
          ∫ ω, processRunningMax S T ω ^ 2 ∂P) ∧
    (∀ C₂ : ℝ, 2 < C₂ →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
        (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
        Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
        MemLp (processRunningMax S T) (ENNReal.ofReal 2) P ∧
        4 * (∫ ω, S T ω ^ 2 ∂P) - C₂ * (∫ ω, S 0 ω ^ 2 ∂P) <
          ∫ ω, processRunningMax S T ω ^ 2 ∂P) := by
  have helper : ∀ {x₁ : ℝ}, 1 ≤ x₁ →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
        (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
        Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
        MemLp (processRunningMax S T) (ENNReal.ofReal 2) P ∧
        ∫ ω, S 0 ω ^ 2 ∂P = 1 ∧
        ∫ ω, S T ω ^ 2 ∂P = x₁ ^ 2 ∧
        ∫ ω, processRunningMax S T ω ^ 2 ∂P = (x₁ + Real.sqrt (x₁ ^ 2 - 1)) ^ 2 := by
    intro x₁ hx₁
    obtain ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, _, hmart, hmem, hn0, hnT, heq_l2⟩ :=
      exists_continuous_pos_martingale_attaining_sharp_doob_l2 one_pos hx₁ hT
    have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hbar_abs : processRunningMax S T =
        fun ω ↦ sSup ((fun t ↦ |S t ω|) '' Icc 0 T) := funext fun ω ↦ by
      rw [processRunningMax_def]; congr 1; ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, abs_of_pos (hpos t ω)⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (abs_of_pos (hpos t ω)).symm⟩
    have hBar_l2 : MemLp (processRunningMax S T) (ENNReal.ofReal 2) P := by
      rw [h2eq, hbar_abs]
      exact hmart.memLp_sSup_abs_Icc (.of_forall hcont) T (h2eq ▸ hmem T)
    have horth := integral_sub_sq_eq_sub_sub_two_mul_integral_mul (A := 0) hmart
      (fun _ ↦ rfl) (fun _ _ ↦ (add_zero _).symm) (hmem 0) (hmem T) (hmem T)
    simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero] at horth
    have hsq_bar := integral_sq_eq_eLpNorm_two_sq hBar_l2
    have hsq_ST := integral_sq_eq_eLpNorm_two_sq (hmem T)
    have hsq_S0 := integral_sq_eq_eLpNorm_two_sq (hmem 0)
    have hsq_diff := integral_sub_sq_eq_eLpNorm_two_sq (hmem T) (hmem 0)
    have hdiff_eq : (eLpNorm (fun ω ↦ S T ω - S 0 ω) (ENNReal.ofReal 2) P).toReal =
        Real.sqrt (x₁ ^ 2 - 1) := by
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg]; congr 1
      rw [hn0] at hsq_S0; rw [hnT] at hsq_ST; linarith
    refine ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hmart, hmem, hBar_l2, ?_, ?_, ?_⟩
    · rw [hsq_S0, hn0]; norm_num
    · rw [hsq_ST, hnT]
    · rw [hsq_bar, heq_l2, hnT, hdiff_eq]
  constructor
  · intro C₁ hC₁
    let δ : ℝ := 4 - C₁
    have hδ : 0 < δ := sub_pos.mpr hC₁
    let x₁ : ℝ := max 2 (2 / Real.sqrt δ)
    have hx₁_ge_2 : 2 ≤ x₁ := le_max_left _ _
    have hx₁_ge_1 : 1 ≤ x₁ := by linarith
    obtain ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hmart, hmem, hBar_l2, h0, hTsq, hbar⟩ :=
      helper hx₁_ge_1
    refine ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hmart, hmem, hBar_l2, ?_⟩
    rw [h0, hTsq, hbar]
    have hsub_nn : 0 ≤ x₁ ^ 2 - 1 := by nlinarith
    have hsq_rt : Real.sqrt (x₁ ^ 2 - 1) ^ 2 = x₁ ^ 2 - 1 := Real.sq_sqrt hsub_nn
    have hrt_gt : x₁ - 1 / x₁ < Real.sqrt (x₁ ^ 2 - 1) := by
      have h1 : (x₁ - 1 / x₁) ^ 2 < x₁ ^ 2 - 1 := by
        have hx0 : (0 : ℝ) < x₁ := by linarith
        have hsq : (1 / x₁) ^ 2 < 1 := by
          rw [div_pow, one_pow, div_lt_one (sq_pos_of_pos hx0)]; nlinarith
        have hid : (x₁ - 1 / x₁) ^ 2 = x₁ ^ 2 - 2 + (1 / x₁) ^ 2 := by
          field_simp [hx0.ne']; ring
        linarith
      rw [← hsq_rt] at h1
      have hnn : 0 ≤ x₁ - 1 / x₁ := by
        have : 1 / x₁ ≤ 1 := (div_le_one (by linarith)).mpr hx₁_ge_1; linarith
      nlinarith [Real.sqrt_nonneg (x₁ ^ 2 - 1)]
    have hδx : 4 ≤ δ * x₁ ^ 2 := by
      have hrtδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      have hx_ge : 2 / Real.sqrt δ ≤ x₁ := le_max_right _ _
      have h1 : 2 ≤ x₁ * Real.sqrt δ := (div_le_iff₀ hrtδ).mp hx_ge
      have h2 : (2 : ℝ) ^ 2 ≤ (x₁ * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ zero_le_two h1 2
      rw [mul_pow, Real.sq_sqrt hδ.le] at h2; nlinarith
    have hmul : 2 * x₁ * (x₁ - 1 / x₁) = 2 * x₁ ^ 2 - 2 := by
      have hx0 : x₁ ≠ 0 := by linarith
      field_simp [hx0]
    have hexp : (x₁ + Real.sqrt (x₁ ^ 2 - 1)) ^ 2 =
        2 * x₁ ^ 2 - 1 + 2 * x₁ * Real.sqrt (x₁ ^ 2 - 1) := by
      nlinarith [hsq_rt]
    have hgt : 4 * x₁ ^ 2 - 3 < (x₁ + Real.sqrt (x₁ ^ 2 - 1)) ^ 2 := by
      nlinarith [hexp, hrt_gt, hmul, hx₁_ge_2]
    nlinarith [hδx, show C₁ = 4 - δ by dsimp [δ]; ring]
  · intro C₂ hC₂
    let ε : ℝ := C₂ - 2
    have hε : 0 < ε := sub_pos.mpr hC₂
    let t : ℝ := max 1 (1 / Real.sqrt ε)
    have ht_ge_1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := by linarith
    let y₁ : ℝ := Real.sqrt (1 + t ^ 2)
    have hy₁_ge_1 : 1 ≤ y₁ := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by nlinarith)
    obtain ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hmart, hmem, hBar_l2, h0, hTsq, hbar⟩ :=
      helper hy₁_ge_1
    refine ⟨Ω, mΩ, P, hP, ℱ, S, hcont, hpos, hmart, hmem, hBar_l2, ?_⟩
    rw [h0, hTsq, hbar]
    have hy₁_sq : y₁ ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hrt_eq : Real.sqrt (y₁ ^ 2 - 1) = t := by
      rw [hy₁_sq, add_sub_cancel_left, Real.sqrt_sq ht_pos.le]
    rw [hrt_eq, hy₁_sq]
    have hC₂_eq : C₂ = 2 + ε := by dsimp [ε]; ring
    have ht_sq_ge : 1 / ε ≤ t ^ 2 := by
      have h1 : 1 / Real.sqrt ε ≤ t := le_max_right _ _
      have h2 : (1 / Real.sqrt ε) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt hε.le] at h2
    have hεt : 1 ≤ ε * t ^ 2 := by
      have h := (div_le_iff₀ hε).mp ht_sq_ge
      linarith
    have hy_gt : t + 1 / (2 * t) - 1 / (2 * t ^ 3) < y₁ := by
      have hsub_nn : 0 ≤ t + 1 / (2 * t) - 1 / (2 * t ^ 3) := by
        have h1 : 1 / (2 * t ^ 3) ≤ 1 / (2 * t) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        linarith
      have hsq_lt : (t + 1 / (2 * t) - 1 / (2 * t ^ 3)) ^ 2 < 1 + t ^ 2 := by
        have hdiff : (1 + t ^ 2) - (t + 1 / (2 * t) - 1 / (2 * t ^ 3)) ^ 2 =
            (3 * t ^ 4 + 2 * t ^ 2 - 1) / (4 * t ^ 6) := by
          field_simp [ht_pos.ne']; ring
        have hnum : 0 < 3 * t ^ 4 + 2 * t ^ 2 - 1 := by nlinarith
        have hpos_diff : 0 < (3 * t ^ 4 + 2 * t ^ 2 - 1) / (4 * t ^ 6) :=
          div_pos hnum (by positivity)
        linarith
      rw [← hy₁_sq] at hsq_lt
      nlinarith [hy₁_ge_1]
    have hmul_gt : 2 * t * (t + 1 / (2 * t) - 1 / (2 * t ^ 3)) = 2 * t ^ 2 + 1 - 1 / t ^ 2 := by
      field_simp [ht_pos.ne']
    have h1_t2 : 1 / t ^ 2 ≤ ε := (div_le_iff₀ (sq_pos_of_pos ht_pos)).mpr (by linarith)
    nlinarith [hy₁_sq, hy_gt, hmul_gt, h1_t2, hC₂_eq]

end SharpDoobLpAndL2

end ProbabilityTheory

/-! ### 2. Unconditional Brownian Itô-to-Pathwise Coincidence and Separation Witness -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section BrownianPathwiseCoincidence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma eLpNorm_timeMeasure_dyadic_tendsto_zero {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure P]
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_cont : ∀ ω, ContinuousOn (H · ω) (Icc 0 T))
    (hH_mono : ∀ ω, MonotoneOn (H · ω) (Icc 0 T))
    (hH0_lp : MemLp (H 0) 2 P) (hHT_lp : MemLp (H T) 2 P) :
    let n : ℕ → ℕ := fun m ↦ 2 ^ m
    let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((min j (2 ^ m) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ m
    let a : ℕ → ℕ → Ω → ℝ := fun m j ω ↦ H (τ m j) ω
    Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  intro n τ a
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := fun i _ j _ hij ↦ by
    dsimp [τ]; gcongr
  have hτ_le (m j : ℕ) : τ m j ≤ T := by
    dsimp [τ]; rw [div_le_iff₀ (by positivity)]
    have h1 : ((min j (2 ^ m) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ m := by
      exact_mod_cast min_le_right j (2 ^ m)
    simpa [mul_comm] using mul_le_mul_right h1 T
  have hτ_zero (m : ℕ) : τ m 0 = 0 := by simp [τ]
  have hτ_last (m : ℕ) : τ m (n m) = T := by
    dsimp [τ, n]
    rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  have hdom_mem : MemLp (fun p : ℝ≥0 × Ω ↦ 2 * (|H 0 p.2| + |H T p.2|)) 2 μ :=
    ((hH0_lp.abs.add hHT_lp.abs).const_mul 2).comp_snd (timeMeasure T)
  have hnull : μ ((Ioc 0 T)ᶜ ×ˢ (univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have hmem_Ioc_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ∈ Ioc 0 T := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    exact by_contra fun hnot ↦ hp ⟨hnot, trivial⟩
  have hbound (m : ℕ) : ∀ᵐ p : ℝ≥0 × Ω ∂μ,
      ‖simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2‖ₑ ^ (2 : ℝ) ≤
        ‖2 * (|H 0 p.2| + |H T p.2|)‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hmem_Ioc_ae] with ⟨u, ω⟩ hu
    have hu_Icc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2⟩
    have hH_bd (s : ℝ≥0) (hs : s ∈ Icc 0 T) : |H s ω| ≤ |H 0 ω| + |H T ω| := by
      have h1 : H 0 ω ≤ H s ω := hH_mono ω ⟨bot_le, bot_le⟩ hs hs.1
      have h2 : H s ω ≤ H T ω := hH_mono ω hs ⟨bot_le, le_rfl⟩ hs.2
      rw [abs_le]; constructor <;> linarith [neg_abs_le (H 0 ω), le_abs_self (H T ω),
        abs_nonneg (H 0 ω), abs_nonneg (H T ω)]
    have hsh_bd : |simpleHolding (τ m) (n m) (a m) u ω| ≤ |H 0 ω| + |H T ω| := by
      by_cases hex : ∃ j < n m, u ∈ Ioc (τ m j) (τ m (j + 1))
      · obtain ⟨j, hj, hju⟩ := hex
        rw [simpleHolding_of_mem_Ioc (hτ_mono m) hj hju]
        exact hH_bd (τ m j) ⟨bot_le, hτ_le m j⟩
      · have hzero : simpleHolding (τ m) (n m) (a m) u ω = 0 := by
          rw [simpleHolding_def]
          exact Finset.sum_eq_zero fun j hj ↦
            Set.indicator_of_notMem (fun hju ↦ hex ⟨j, Finset.mem_range.mp hj, hju⟩) _
        rw [hzero, abs_zero]; positivity
    have hdiff : ‖simpleHolding (τ m) (n m) (a m) u ω - H u ω‖ ≤ 2 * (|H 0 ω| + |H T ω|) := by
      rw [Real.norm_eq_abs]
      calc |simpleHolding (τ m) (n m) (a m) u ω - H u ω|
          ≤ |simpleHolding (τ m) (n m) (a m) u ω| + |H u ω| := abs_sub _ _
        _ ≤ (|H 0 ω| + |H T ω|) + (|H 0 ω| + |H T ω|) := add_le_add hsh_bd (hH_bd u hu_Icc)
        _ = 2 * (|H 0 ω| + |H T ω|) := by ring
    refine ENNReal.rpow_le_rpow ?_ zero_le_two
    rw [eNorm_le_iff_norm_le]
    exact hdiff.trans (le_abs_self _)
  have hlim_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ,
      Tendsto (fun m ↦ ‖simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2‖ₑ ^ (2 : ℝ))
        atTop (𝓝 0) := by
    filter_upwards [hmem_Ioc_ae] with ⟨u, ω⟩ hu
    have hreal : Tendsto (fun m ↦ simpleHolding (τ m) (n m) (a m) u ω) atTop (𝓝 (H u ω)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp (hH_cont ω) u ⟨hu.1.le, hu.2⟩ ε hε
      have hdiv_tend : Tendsto (fun m : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa [one_div, div_eq_mul_inv] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (T : ℝ))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiv_tend δ hδ
      refine ⟨N, fun m hm ↦ ?_⟩
      have hmesh : (T : ℝ) / (2 : ℝ) ^ m < δ := by
        have h1 := hN m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have hEx : ∃ j < n m, u ∈ Ioc (τ m j) (τ m (j + 1)) := by
        have hstep (k : ℕ) (hk : k ≤ n m) :
            u ≤ τ m k → ∃ j < k, u ∈ Ioc (τ m j) (τ m (j + 1)) := by
          induction k with
          | zero => intro hle; exact absurd (hu.1.trans_le hle) (by simp [hτ_zero])
          | succ k ih =>
            intro hle
            by_cases hk' : u ≤ τ m k
            · obtain ⟨j, hj, hmem⟩ := ih (Nat.le_of_succ_le hk) hk'
              exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
            · exact ⟨k, Nat.lt_succ_self k, ⟨lt_of_not_ge hk', hle⟩⟩
        exact hstep (n m) le_rfl (by rw [hτ_last]; exact hu.2)
      obtain ⟨j, hj, hju⟩ := hEx
      rw [simpleHolding_of_mem_Ioc (hτ_mono m) hj hju]
      have hdist : dist (τ m j) u < δ := by
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hju.1.le)),
          neg_sub]
        have hle : (u : ℝ) - (τ m j : ℝ) ≤ (τ m (j + 1) : ℝ) - (τ m j : ℝ) := by
          linarith [NNReal.coe_le_coe.mpr hju.2]
        have hdiff_eq : (τ m (j + 1) : ℝ) - (τ m j : ℝ) = (T : ℝ) / (2 : ℝ) ^ m := by
          dsimp [τ]
          rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le]
          push_cast; ring
        linarith
      exact hclose (τ m j) ⟨bot_le, hτ_le m j⟩ hdist
    have hsub0 : Tendsto (fun m ↦ simpleHolding (τ m) (n m) (a m) u ω - H u ω) atTop (𝓝 0) := by
      simpa only [sub_self] using hreal.sub (tendsto_const_nhds (x := H u ω))
    have h0 : Tendsto (fun m ↦ ‖simpleHolding (τ m) (n m) (a m) u ω - H u ω‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto (0 : ℝ)).comp hsub0
    have hpow := (ENNReal.continuous_rpow_const (y := (2 : ℝ)).tendsto (0 : ℝ≥0∞)).comp h0
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos zero_lt_two] using hpow
  have hlint_fin : ∫⁻ p : ℝ≥0 × Ω, ‖2 * (|H 0 p.2| + |H T p.2|)‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    have h := hdom_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hdom_mem.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat] at h
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl ⊤ h
  have hH_sm : AEStronglyMeasurable (Function.uncurry H) μ :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have ha_sm (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    hH_pred.stronglyAdapted (τ m j)
  have hsh_sm (m : ℕ) :
      AEStronglyMeasurable (Function.uncurry (simpleHolding (τ m) (n m) (a m))) μ :=
    ((isStronglyPredictable_simpleHolding (ha_sm m)).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  have hdiff_sm (m : ℕ) :
      AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2)
        μ :=
    (hsh_sm m).sub hH_sm
  have hlint_tend : Tendsto
      (fun m ↦ ∫⁻ p : ℝ≥0 × Ω, ‖simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2‖ₑ ^ (2 : ℝ) ∂μ)
      atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence'
        (bound := fun p : ℝ≥0 × Ω ↦ ‖2 * (|H 0 p.2| + |H T p.2|)‖ₑ ^ (2 : ℝ))
        (fun m ↦ (hdiff_sm m).eNorm.pow_const (2 : ℝ))
        hbound hlint_fin hlim_ae
  have heq_elp (m : ℕ) :
      eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2 μ =
        (∫⁻ p : ℝ≥0 × Ω, ‖simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2‖ₑ ^ (2 : ℝ) ∂μ) ^
          ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hdiff_sm m)]
    simp only [ENNReal.toReal_ofNat]
  have hfun_eq :
      (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2)
        2 μ) =
      fun m ↦
        (∫⁻ p : ℝ≥0 × Ω, ‖simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2‖ₑ ^ (2 : ℝ) ∂μ) ^
          ((1 : ℝ) / 2) :=
    funext heq_elp
  rw [show (timeMeasure T).prod P = μ from rfl, hfun_eq]
  have hhalf :=
    (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2).tendsto (0 : ℝ≥0∞)).comp hlint_tend
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hhalf
  exact hhalf

/-- **Unconditional Brownian Itô-to-pathwise coincidence for monotone functions of the running
maximum**: for a continuous filtered pre-Brownian motion `W`, any `x₀ : ℝ`, any continuous
monotone `φ : ℝ → ℝ` on `[x₀, ∞)` such that `t ↦ φ (processRunningMax (x₀ + W) t)` is
`BrownianIntegrable ℱ P` and square-integrable at every time, the Brownian Itô integral
`hW.itoIntegral (fun t ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)) T` coincides
`P`-a.e. with `pathwiseLeftStieltjesIntegral` against `W · ω` on `[0, T]`. -/
theorem itoIntegral_eq_pathwiseLeftStieltjesIntegral_runningMax
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (x₀ : ℝ) {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Ici x₀)) (hφ_cont : ContinuousOn φ (Ici x₀))
    (hH_bi : BrownianIntegrable ℱ P
      (fun t ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)))
    (hH_l2 : ∀ t : ℝ≥0, MemLp (fun ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)) 2 P)
    (T : ℝ≥0) :
    hW.itoIntegral (fun t ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)) T =ᵐ[P]
      fun ω ↦ pathwiseLeftStieltjesIntegral
        (compStieltjes (runningMaxStieltjes (f := fun t ↦ x₀ + W t ω)
            (continuous_const.add (hcont ω)).isCadlag) (φ := φ)
          (by
            rw [runningMaxStieltjes_apply, processRunningMax_zero, h0 ω, add_zero]
            exact hφ_mono)
          (by
            rw [runningMaxStieltjes_apply, processRunningMax_zero, h0 ω, add_zero]
            exact hφ_cont))
        (W · ω) T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₀ + W t ω
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ φ (processRunningMax S t ω)
  have hS_cont (ω : Ω) : Continuous (S · ω) := continuous_const.add (hcont ω)
  have hS_cad (ω : Ω) : IsCadlag (S · ω) := (hS_cont ω).isCadlag
  have hbar_cont (ω : Ω) : Continuous (processRunningMax S · ω) :=
    continuous_iff_continuousAt.mpr fun t ↦
      continuousAt_processRunningMax_of_continuousAt (hS_cad ω) (hS_cont ω).continuousAt
  have hbar_ge (t : ℝ≥0) (ω : Ω) : x₀ ≤ processRunningMax S t ω := by
    have h1 := le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) (t := 0) (T := t)
      ⟨bot_le, bot_le⟩
    simpa [S, h0 ω] using h1
  have hH_cont (ω : Ω) : ContinuousOn (H · ω) (Icc 0 T) :=
    hφ_cont.comp (hbar_cont ω).continuousOn fun u _ ↦ hbar_ge u ω
  have hH_mono (ω : Ω) : MonotoneOn (H · ω) (Icc 0 T) := fun s _ t _ hst ↦
    hφ_mono (hbar_ge s ω) (hbar_ge t ω) (monotone_processRunningMax_of_isCadlag (hS_cad ω) hst)
  let n : ℕ → ℕ := fun m ↦ 2 ^ m
  let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((min j (2 ^ m) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ m
  let a : ℕ → ℕ → Ω → ℝ := fun m j ω ↦ H (τ m j) ω
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := fun i _ j _ hij ↦ by
    dsimp [τ]; gcongr
  have hτ_le (m j : ℕ) : τ m j ≤ T := by
    dsimp [τ]; rw [div_le_iff₀ (by positivity)]
    have h1 : ((min j (2 ^ m) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ m := by
      exact_mod_cast min_le_right j (2 ^ m)
    simpa [mul_comm] using mul_le_mul_right h1 T
  have herr := eLpNorm_timeMeasure_dyadic_tendsto_zero (T := T) hH_bi.isStronglyPredictable
    hH_cont hH_mono (hH_l2 0) (hH_l2 T)
  have hgains_l2 := (hW.isBrownianItoIntegral_itoIntegral (.of_forall hcont)
    hH_bi).tendsto_simpleGains T n τ a hτ_mono
    (fun m j _ ↦ hH_bi.isStronglyPredictable.stronglyAdapted (τ m j))
    (fun m j _ ↦ hH_l2 (τ m j)) herr
  have hmeas : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a m) W T) atTop
      (hW.itoIntegral H T) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hgains_l2
  let G (ω : Ω) : StieltjesFunction ℝ≥0 :=
    compStieltjes (runningMaxStieltjes (hS_cad ω)) (φ := φ)
      (by
        rw [runningMaxStieltjes_apply, processRunningMax_zero, show S 0 ω = x₀ by simp [S, h0 ω]]
        exact hφ_mono)
      (by
        rw [runningMaxStieltjes_apply, processRunningMax_zero, show S 0 ω = x₀ by simp [S, h0 ω]]
        exact hφ_cont)
  have hsum_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ m) (n m) (a m) W T ω =
        leftItoSum (G ω) (W · ω) (uniformNNRealGrid T m) := by
    rw [simpleGains_def, leftItoSum_def]
    symm
    refine Finset.sum_nbij (fun i : Fin (2 ^ m) ↦ (i : ℕ))
      (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun i _ j _ hij ↦ Fin.ext hij)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ ?_
    have hτi : τ m i = uniformNNRealGrid T m i.castSucc := by
      rw [uniformNNRealGrid_apply]; dsimp [τ]
      rw [min_eq_left i.isLt.le]
    have hτi1 : τ m ((i : ℕ) + 1) = uniformNNRealGrid T m i.succ := by
      rw [uniformNNRealGrid_apply]; dsimp [τ]
      rw [min_eq_left (Nat.succ_le_of_lt i.isLt)]
    rw [min_eq_left (hτ_le m ((i : ℕ) + 1)), min_eq_left (hτ_le m i), hτi, hτi1]
    have hGeq : G ω (uniformNNRealGrid T m i.castSucc) = a m (i : ℕ) ω := by
      rw [← hτi]
      rfl
    rw [hGeq]
  have hmeas' : TendstoInMeasure P
      (fun m ω ↦ leftItoSum (G ω) (W · ω) (uniformNNRealGrid T m)) atTop (hW.itoIntegral H T) := by
    have hfun : (fun m ω ↦ leftItoSum (G ω) (W · ω) (uniformNNRealGrid T m)) =
        fun m ↦ simpleGains (τ m) (n m) (a m) W T :=
      funext fun m ↦ funext fun ω ↦ (hsum_eq m ω).symm
    rw [hfun]; exact hmeas
  exact ae_eq_pathwiseLeftStieltjesIntegral_of_tendstoInMeasure G
    (.of_forall fun ω ↦ (hcont ω).isCadlag)
    (.of_forall fun _ m ↦ isGridPartition_uniformNNRealGrid T m)
    (.of_forall fun _ ↦ tendsto_partitionMesh_uniformNNRealGrid T) hmeas'

/-- **Zero expectation of the Brownian pathwise Stieltjes running-maximum integral**: under the
hypotheses of `itoIntegral_eq_pathwiseLeftStieltjesIntegral_runningMax`, the pathwise Stieltjes
integral of `φ (bar (x₀ + W))` against `W` over `[0, T]` is integrable and has expectation `0`. -/
theorem integral_pathwiseLeftStieltjesIntegral_runningMax_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (x₀ : ℝ) {φ : ℝ → ℝ}
    (hφ_mono : MonotoneOn φ (Ici x₀)) (hφ_cont : ContinuousOn φ (Ici x₀))
    (hH_bi : BrownianIntegrable ℱ P
      (fun t ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)))
    (hH_l2 : ∀ t : ℝ≥0, MemLp (fun ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)) 2 P)
    (T : ℝ≥0) :
    Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral
        (compStieltjes (runningMaxStieltjes (f := fun t ↦ x₀ + W t ω)
            (continuous_const.add (hcont ω)).isCadlag) (φ := φ)
          (by
            rw [runningMaxStieltjes_apply, processRunningMax_zero, h0 ω, add_zero]
            exact hφ_mono)
          (by
            rw [runningMaxStieltjes_apply, processRunningMax_zero, h0 ω, add_zero]
            exact hφ_cont))
        (W · ω) T) P ∧
      ∫ ω, pathwiseLeftStieltjesIntegral
        (compStieltjes (runningMaxStieltjes (f := fun t ↦ x₀ + W t ω)
            (continuous_const.add (hcont ω)).isCadlag) (φ := φ)
          (by
            rw [runningMaxStieltjes_apply, processRunningMax_zero, h0 ω, add_zero]
            exact hφ_mono)
          (by
            rw [runningMaxStieltjes_apply, processRunningMax_zero, h0 ω, add_zero]
            exact hφ_cont))
        (W · ω) T ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae := hW.itoIntegral_eq_pathwiseLeftStieltjesIntegral_runningMax hcont h0 x₀
    hφ_mono hφ_cont hH_bi hH_l2 T
  have hint : Integrable
      (hW.itoIntegral (fun t ω ↦ φ (processRunningMax (fun u ω' ↦ x₀ + W u ω') t ω)) T) P :=
    (hW.memLp_itoIntegral (.of_forall hcont) hH_bi T).integrable one_le_two
  exact ⟨hint.congr hae,
    (integral_congr_ae hae.symm).trans
      (hW.integral_itoIntegral_eq_zero (.of_forall hcont) hH_bi T)⟩

end BrownianPathwiseCoincidence

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

section SeparationWitness

/-- **Domain-authentic `[Nontrivial]` separation witness for the sharp Doob $L^2$ inequality**:
1. There exists a continuous positive $L^2$ martingale on a nontrivial probability space attaining
   exact equality in `sharp_doob_lp_ineq_and_eq_iff` at `p = 2` (with `‖S_0‖_2 = 1`, `‖S_1‖_2 = 2`);
2. There exists a continuous positive $L^2$ submartingale on a nontrivial probability space with
   strict inequality in `sharp_doob_lp_ineq_and_eq_iff` at `p = 2`. -/
theorem exists_nontrivial_sharp_doob_separation_witness :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
        (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
        Martingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
        (eLpNorm (processRunningMax S 1) (ENNReal.ofReal 2) P).toReal =
          2 * (eLpNorm (S 1) (ENNReal.ofReal 2) P).toReal -
            (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2 /
              (eLpNorm (processRunningMax S 1) (ENNReal.ofReal 2) P).toReal) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℝ≥0 _) (S : ℝ≥0 → Ω → ℝ),
        (∀ ω, Continuous (S · ω)) ∧ (∀ t ω, 0 < S t ω) ∧
        Submartingale S ℱ P ∧ (∀ t, MemLp (S t) (ENNReal.ofReal 2) P) ∧
        (eLpNorm (processRunningMax S 1) (ENNReal.ofReal 2) P).toReal <
          2 * (eLpNorm (S 1) (ENNReal.ofReal 2) P).toReal -
            (eLpNorm (S 0) (ENNReal.ofReal 2) P).toReal ^ 2 /
              (eLpNorm (processRunningMax S 1) (ENNReal.ofReal 2) P).toReal) := by
  constructor
  · obtain ⟨Ω, mΩ, P, hP, ℱ, S, _, _, hcont, hpos, _, hmart, hmem, hn0, hn1, _, hlp⟩ :=
      exists_continuous_pos_martingale_attaining_sharp_doob_lp one_lt_two one_pos
        (by norm_num : (1 : ℝ) ≤ 2) zero_lt_one
    have hnt : Nontrivial Ω := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hconst : S 1 = S 0 := by
        have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
        rw [Measure.restrict_univ] at hset
        ext ω
        have hconst1 : S 1 = fun _ ↦ S 1 ω :=
          funext fun ω' ↦ congrArg (S 1) (Subsingleton.elim ω' ω)
        have hconst0 : S 0 = fun _ ↦ S 0 ω :=
          funext fun ω' ↦ congrArg (S 0) (Subsingleton.elim ω' ω)
        rw [hconst1, hconst0, integral_const, integral_const, probReal_univ, one_smul, one_smul]
          at hset
        exact hset.symm
      rw [hconst, hn0] at hn1
      norm_num at hn1
    refine ⟨Ω, mΩ, hnt, P, hP, ℱ, S, hcont, hpos, hmart, hmem, ?_⟩
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, div_one, one_mul]
      at hlp
    exact hlp.symm
  · let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    have hP : IsProbabilityMeasure P := ⟨by
      simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
        mul_one]
      rw [← ENNReal.add_halves 1]; norm_num⟩
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let S : ℝ≥0 → Bool → ℝ := fun t _ ↦ 1 + (t : ℝ)
    have hS_cont (ω : Bool) : Continuous (S · ω) := continuous_const.add NNReal.continuous_coe
    have hS_pos (t : ℝ≥0) (ω : Bool) : 0 < S t ω := by dsimp [S]; positivity
    have hS_sub : Submartingale S ℱ P :=
      ⟨fun _ ↦ stronglyMeasurable_const,
       fun i j hij ↦ by
         have hce : P[S j | ℱ i] = S j :=
           condExp_of_stronglyMeasurable (ℱ.le i) stronglyMeasurable_const (integrable_const _)
         rw [hce]
         exact Filter.Eventually.of_forall fun _ ↦ by
           dsimp [S]; linarith [NNReal.coe_le_coe.mpr hij],
       fun _ ↦ integrable_const _⟩
    have hS_lp (t : ℝ≥0) : MemLp (S t) (ENNReal.ofReal 2) P := memLp_const _
    have hbar1 (ω : Bool) : processRunningMax S 1 ω = 2 := by
      refine le_antisymm
        ((processRunningMax_le_iff_of_isCadlag (hS_cont ω).isCadlag 1 2).mpr fun t ht ↦ ?_) ?_
      · dsimp [S]; linarith [show (t : ℝ) ≤ 1 from NNReal.coe_le_coe.mpr ht.2]
      · have hle := le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cont ω).isCadlag
          (t := 1) (T := 1) ⟨bot_le, le_rfl⟩
        have hval : S 1 ω = 2 := by simp [S]; norm_num
        linarith
    have hnorm_const (c : ℝ) (hc : 0 ≤ c) :
        (eLpNorm (fun _ : Bool ↦ c) (ENNReal.ofReal 2) P).toReal = c := by
      rw [eLpNorm_const c (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]
    refine ⟨Bool, inferInstance, inferInstance, P, hP, ℱ, S, hS_cont, hS_pos, hS_sub, hS_lp, ?_⟩
    have hS0 : S 0 = fun _ ↦ (1 : ℝ) := by ext; simp [S]
    have hS1 : S 1 = fun _ ↦ (2 : ℝ) := by ext; simp [S]; norm_num
    have hB1 : processRunningMax S 1 = fun _ ↦ (2 : ℝ) := funext hbar1
    rw [hS0, hS1, hB1, hnorm_const 1 zero_le_one, hnorm_const 2 zero_le_two]
    norm_num

end SeparationWitness

end ProbabilityTheory

end
