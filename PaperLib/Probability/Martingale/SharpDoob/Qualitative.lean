module

public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Martingale.CountableStopping

/-!
# Qualitative Continuous-Time Doob $L^p$ Inequality and $L^p$ Hölder Equality

This module establishes the measure-theoretic and pathwise-Stieltjes foundations for the sharp
continuous-time Doob $L^p$ ($1 < p$) maximal inequalities:

1. **Real $L^p$ Hölder equality characterization**:
   `MeasureTheory.integral_rpow_sub_one_mul_le_eLpNorm`,
   `MeasureTheory.integral_rpow_sub_one_mul_eq_eLpNorm_iff`, and submartingale/martingale
   running-maximum positivity propagation
   (`MeasureTheory.eLpNorm_pos_of_submartingale_runningMax_pos`,
   `MeasureTheory.eLpNorm_zero_pos_of_martingale_runningMax_pos`).
2. **Stieltjes integration by parts for increasing processes & qualitative Doob $L^p$**:
   Tonelli–Fubini identity
   `ProbabilityTheory.pathwiseLeftStieltjesIntegral_stieltjes_eq_add_integral`,
   the lower bound `ProbabilityTheory.mul_le_pathwiseLeftStieltjesIntegral_stieltjes`, and the
   continuous-time qualitative Doob $L^p$ inequality
   `ProbabilityTheory.qualitative_doob_lp_ineq_and_eq_iff` with exact equality iff $A \equiv 0$
   a.e. on $[0, T]$ and $\bar S$ is a.s. continuous on $[0, T]$.

## Main declarations

* `MeasureTheory.integral_rpow_sub_one_mul_le_eLpNorm`,
  `MeasureTheory.integral_rpow_sub_one_mul_eq_eLpNorm_iff`,
  `MeasureTheory.eLpNorm_pos_of_submartingale_runningMax_pos`,
  `MeasureTheory.eLpNorm_zero_pos_of_martingale_runningMax_pos`.
* `ProbabilityTheory.pathwiseLeftStieltjesIntegral_stieltjes_eq_add_integral`,
  `ProbabilityTheory.mul_le_pathwiseLeftStieltjesIntegral_stieltjes`,
  `ProbabilityTheory.runningMaxStieltjes_zero_nonneg`,
  `ProbabilityTheory.qualitative_doob_lp_ineq_and_eq_iff`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Real $L^p$ Hölder Equality Characterization and Positivity Propagation -/

namespace MeasureTheory

section RealHolderEquality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma lintegral_ofReal_rpow_eq_eLpNorm {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have hc : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (f ω) ^ p ∂μ :=
    lintegral_congr_ae (hf_nn.mono fun ω hω ↦ by dsimp only; rw [Real.eNorm_eq_ofReal hω])
  rw [h1, hc, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma holderConjugate_div_sub_one {p : ℝ} (hp : 1 < p) :
    (p / (p - 1)).HolderConjugate p :=
  (Real.holderConjugate_iff.mpr ⟨hp, by
    field_simp [(sub_pos.mpr hp).ne', (zero_lt_one.trans hp).ne']; ring⟩).symm

private lemma lintegral_ofReal_rpow_sub_one_pow {f : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hq0 : 0 < p - 1 := sub_pos.mpr hp
  rw [← lintegral_ofReal_rpow_eq_eLpNorm (zero_lt_one.trans hp) hf_nn hf]
  refine lintegral_congr_ae (hf_nn.mono fun ω hω ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_rpow_of_nonneg hω hq0.le, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']

private lemma integrable_rpow_sub_one_mul_of_memLp {f g : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ f ω ^ (p - 1) * g ω) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfin : ∫⁻ ω, ‖f ω ^ (p - 1) * g ω‖ₑ ∂μ < ⊤ := by
    have hc : ∫⁻ ω, ‖f ω ^ (p - 1) * g ω‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) * ENNReal.ofReal (g ω) ∂μ :=
      lintegral_congr_ae ((hf_nn.and hg_nn).mono fun ω ⟨h1, h2⟩ ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg h1 _) h2),
          ENNReal.ofReal_mul (Real.rpow_nonneg h1 _)])
    rw [hc]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ (holderConjugate_div_sub_one hp)
      (hf.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal
      hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans_lt ?_
    rw [lintegral_ofReal_rpow_sub_one_pow hp hf_nn hf,
      lintegral_ofReal_rpow_eq_eLpNorm hp0 hg_nn hg]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hf.eLpNorm_ne_top).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.rpow_lt_top_of_nonneg hp0.le hg.eLpNorm_ne_top).ne)
  exact ⟨(hf.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable.mul
    hg.aestronglyMeasurable, hfin⟩

private lemma integral_rpow_sub_one_mul_eq_toReal {f g : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ ω, f ω ^ (p - 1) * g ω ∂μ =
      (∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) * ENNReal.ofReal (g ω) ∂μ).toReal := by
  have hprod_nn : 0 ≤ᵐ[μ] fun ω ↦ f ω ^ (p - 1) * g ω :=
    (hf_nn.and hg_nn).mono fun ω ⟨h1, h2⟩ ↦ mul_nonneg (Real.rpow_nonneg h1 _) h2
  rw [integral_eq_lintegral_of_nonneg_ae hprod_nn
    (integrable_rpow_sub_one_mul_of_memLp hp hf_nn hg_nn hf hg).aestronglyMeasurable]
  congr 1
  exact lintegral_congr_ae ((hf_nn.and hg_nn).mono fun ω ⟨h1, _⟩ ↦
    ENNReal.ofReal_mul (Real.rpow_nonneg h1 _))

/-- Real $L^p$ Hölder inequality for `f ^ (p - 1) * g` with `1 < p` and `f, g ≥ 0` a.e. -/
theorem integral_rpow_sub_one_mul_le_eLpNorm {f g : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ ω, f ω ^ (p - 1) * g ω ∂μ ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ (p - 1) *
        (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p - 1 := sub_pos.mpr hp
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (holderConjugate_div_sub_one hp)
    (hf.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).ennreal_ofReal
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_ofReal_rpow_sub_one_pow hp hf_nn hf, lintegral_ofReal_rpow_eq_eLpNorm hp0 hg_nn hg,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show p * (1 / (p / (p - 1))) = p - 1 by field_simp [hp0.ne', hq0.ne'],
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hle
  rw [integral_rpow_sub_one_mul_eq_toReal hp hf_nn hg_nn hf hg]
  have htop : eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) * eLpNorm g (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le hf.eLpNorm_ne_top) hg.eLpNorm_ne_top
  exact (ENNReal.toReal_mono htop hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_rpow])

/-- Exact equality characterization in real $L^p$ Hölder for `f ^ (p - 1) * g` (`1 < p`) when
both `f` and `g` have positive $L^p$ norm: equality holds iff `f =ᵐ[μ] c • g` for some `c > 0`
(necessarily `c = ‖f‖_p / ‖g‖_p`). -/
theorem integral_rpow_sub_one_mul_eq_eLpNorm_iff {f g : Ω → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_pos : 0 < (eLpNorm f (ENNReal.ofReal p) μ).toReal)
    (hg_pos : 0 < (eLpNorm g (ENNReal.ofReal p) μ).toReal) :
    ∫ ω, f ω ^ (p - 1) * g ω ∂μ =
        (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ (p - 1) *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal ↔
      ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] c • g := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p - 1 := sub_pos.mpr hp
  have hconj := holderConjugate_div_sub_one hp
  have hF_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω ^ (p - 1))) μ :=
    (hf.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal
  have hG_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (g ω)) μ :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF_pow := lintegral_ofReal_rpow_sub_one_pow hp hf_nn hf
  have hG_pow := lintegral_ofReal_rpow_eq_eLpNorm hp0 hg_nn hg
  have hFp_ne0 : ∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ ≠ 0 := by
    rw [hF_pow]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hf_pos)
      hf.eLpNorm_ne_top).ne'
  have hGp_ne0 : ∫⁻ ω, ENNReal.ofReal (g ω) ^ p ∂μ ≠ 0 := by
    rw [hG_pow]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hg_pos)
      hg.eLpNorm_ne_top).ne'
  have hFp_top : ∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ ≠ ⊤ := by
    rw [hF_pow]; exact ENNReal.rpow_ne_top_of_nonneg hp0.le hf.eLpNorm_ne_top
  have hGp_top : ∫⁻ ω, ENNReal.ofReal (g ω) ^ p ∂μ ≠ ⊤ := by
    rw [hG_pow]; exact ENNReal.rpow_ne_top_of_nonneg hp0.le hg.eLpNorm_ne_top
  have hrhs_top :
      (∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) *
        (∫⁻ ω, ENNReal.ofReal (g ω) ^ p ∂μ) ^ (1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hFp_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hGp_top)
  constructor
  · intro heq
    have hlhs_top : ∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) * ENNReal.ofReal (g ω) ∂μ ≠ ⊤ :=
      ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hF_meas hG_meas).trans_lt hrhs_top.lt_top).ne
    have hrhs_eq : (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ (p - 1) *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal =
        ((∫⁻ ω, ENNReal.ofReal (f ω ^ (p - 1)) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) *
          (∫⁻ ω, ENNReal.ofReal (g ω) ^ p ∂μ) ^ (1 / p)).toReal := by
      rw [hF_pow, hG_pow, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show p * (1 / (p / (p - 1))) = p - 1 by field_simp [hp0.ne', hq0.ne'],
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.toReal_mul, ENNReal.toReal_rpow]
    rw [integral_rpow_sub_one_mul_eq_toReal hp hf_nn hg_nn hf hg, hrhs_eq,
      ENNReal.toReal_eq_toReal_iff' hlhs_top hrhs_top] at heq
    have hae := (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hconj hF_meas hG_meas
      hFp_top hGp_top hFp_ne0 hGp_ne0).mp heq
    refine ⟨(eLpNorm f (ENNReal.ofReal p) μ).toReal / (eLpNorm g (ENNReal.ofReal p) μ).toReal,
      div_pos hf_pos hg_pos, ?_⟩
    filter_upwards [hae, hf_nn, hg_nn] with ω hω hfω hgω
    have hω' : (eLpNorm f (ENNReal.ofReal p) μ ^ p)⁻¹ * ENNReal.ofReal (f ω ^ p) =
        (eLpNorm g (ENNReal.ofReal p) μ ^ p)⁻¹ * ENNReal.ofReal (g ω ^ p) := by
      simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, hF_pow, hG_pow] at hω
      rwa [← ENNReal.ofReal_rpow_of_nonneg hfω hq0.le, ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ hq0.ne', ENNReal.ofReal_rpow_of_nonneg hfω hp0.le,
        ENNReal.ofReal_rpow_of_nonneg hgω hp0.le] at hω
    have htr := congrArg ENNReal.toReal hω'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hfω _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hgω _)] at htr
    have hpow : f ω ^ p = ((eLpNorm f (ENNReal.ofReal p) μ).toReal /
        (eLpNorm g (ENNReal.ofReal p) μ).toReal * g ω) ^ p := by
      rw [Real.mul_rpow (div_nonneg hf_pos.le hg_pos.le) hgω, Real.div_rpow hf_pos.le hg_pos.le]
      field_simp [(Real.rpow_pos_of_pos hf_pos p).ne', (Real.rpow_pos_of_pos hg_pos p).ne']
        at htr ⊢
      linarith
    exact (Real.rpow_left_inj hfω (mul_nonneg (div_nonneg hf_pos.le hg_pos.le) hgω) hp0.ne').mp hpow
  · rintro ⟨c, hc, hfg⟩
    have hnorm : (eLpNorm f (ENNReal.ofReal p) μ).toReal =
        c * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
      rw [eLpNorm_congr_ae hfg, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    have hg_rpow : ∫ ω, g ω ^ p ∂μ = (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p := by
      rw [integral_eq_lintegral_of_nonneg_ae (hg_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)
        (hg.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable,
        lintegral_congr_ae (hg_nn.mono fun ω hω ↦ (ENNReal.ofReal_rpow_of_nonneg hω hp0.le).symm),
        hG_pow, ENNReal.toReal_rpow]
    have hcongr : ∫ ω, f ω ^ (p - 1) * g ω ∂μ = c ^ (p - 1) * ∫ ω, g ω ^ p ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((hfg.and hg_nn).mono fun ω ⟨h1, h2⟩ ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      dsimp only
      rw [h1, Real.mul_rpow hc.le h2, mul_assoc,
        show g ω ^ (p - 1) * g ω = g ω ^ p by
          rw [mul_comm, ← Real.rpow_one_add' h2 (by linarith), add_sub_cancel]]
    rw [hcongr, hg_rpow, hnorm, Real.mul_rpow hc.le hg_pos.le, mul_assoc,
      show (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ (p - 1) *
          (eLpNorm g (ENNReal.ofReal p) μ).toReal =
        (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p by
        rw [mul_comm, ← Real.rpow_one_add' hg_pos.le (by linarith), add_sub_cancel]]

end RealHolderEquality

section PositivityPropagation

/-- For a nonnegative càdlàg submartingale `S`, if `0 < ‖bar S_T‖_p` then `0 < ‖S_T‖_p`. -/
theorem eLpNorm_pos_of_submartingale_runningMax_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0 → Ω → ℝ}
    (hS : Submartingale S ℱ P) (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) {T : ℝ≥0} {p : ℝ} (hp : 0 < p)
    (hST_lp : MemLp (S T) (ENNReal.ofReal p) P)
    (hBar_pos : 0 < (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal) :
    0 < (eLpNorm (S T) (ENNReal.ofReal p) P).toReal := by
  by_contra hle
  have hST_ae0 : S T =ᵐ[P] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp
      ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg)
        |>.resolve_right hST_lp.eLpNorm_ne_top)
  have hS_t_ae0 : ∀ t : ℝ≥0, t ≤ T → S t =ᵐ[P] 0 := fun t ht ↦ by
    filter_upwards [hS.ae_le_condExp ht,
      (condExp_congr_ae hST_ae0).trans (Filter.EventuallyEq.of_eq condExp_zero)] with ω hleω h0ω
    exact le_antisymm (hleω.trans_eq h0ω) (hS_nn t ω)
  let Q := {q : ℚ // (0 : ℝ) ≤ q}
  have hQ_ae0 : ∀ᵐ ω ∂P, ∀ q : Q, S (min (⟨q.1, q.2⟩ : ℝ≥0) T) ω = 0 :=
    ae_all_iff.mpr fun q ↦ hS_t_ae0 _ (min_le_right _ _)
  have hBar_ae0 : processRunningMax S T =ᵐ[P] 0 := by
    filter_upwards [hQ_ae0, hST_ae0] with ω hQω hTω
    refine le_antisymm ((processRunningMax_le_iff_of_isCadlag (hS_cad ω) T 0).mpr fun t ht ↦ ?_)
      ((hS_nn 0 ω).trans (le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) ⟨bot_le, bot_le⟩))
    rcases ht.2.eq_or_lt with rfl | htT
    · exact le_of_eq hTω
    · have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨T, htT⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, htδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htT).mp
        (Filter.inter_mem ((hS_cad ω).isRightContinuous t (Metric.ball_mem_nhds _ hε))
          (Ioo_mem_nhdsGT htT))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr htδ)
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hq1.le
      let r : ℝ≥0 := ⟨q, hq0⟩
      have hmem := hsub (show r ∈ Ioo t δ from ⟨NNReal.coe_lt_coe.mp hq1, NNReal.coe_lt_coe.mp hq2⟩)
      have hdist : |S r ω - S t ω| < ε := by
        have hball : S r ω ∈ Metric.ball (S t ω) ε := hmem.1
        simpa only [Metric.mem_ball, Real.dist_eq] using hball
      have hSr : S r ω = 0 := by
        have hqeq := hQω ⟨q, hq0⟩; rwa [min_eq_left hmem.2.2.le] at hqeq
      rw [hSr, zero_sub, abs_neg, abs_of_nonneg (hS_nn t ω)] at hdist
      simpa using hdist
  rw [eLpNorm_congr_ae hBar_ae0, eLpNorm_zero, ENNReal.toReal_zero] at hBar_pos
  exact lt_irrefl 0 hBar_pos

/-- For a nonnegative càdlàg martingale `S`, if `0 < ‖bar S_T‖_p` then `0 < ‖S_0‖_p`. -/
theorem eLpNorm_zero_pos_of_martingale_runningMax_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0 → Ω → ℝ}
    (hS : Martingale S ℱ P) (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) {T : ℝ≥0} {p : ℝ} (hp : 0 < p)
    (hS0_lp : MemLp (S 0) (ENNReal.ofReal p) P)
    (hST_lp : MemLp (S T) (ENNReal.ofReal p) P)
    (hBar_pos : 0 < (eLpNorm (processRunningMax S T) (ENNReal.ofReal p) P).toReal) :
    0 < (eLpNorm (S 0) (ENNReal.ofReal p) P).toReal := by
  by_contra hle
  have hS0_ae0 : S 0 =ᵐ[P] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp
      ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg)
        |>.resolve_right hS0_lp.eLpNorm_ne_top)
  have hint_T0 : ∫ ω, S T ω ∂P = 0 := by
    have hset := hS.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    rw [Measure.restrict_univ] at hset
    rw [← hset, integral_congr_ae hS0_ae0]; simp
  have hST_ae0 : S T =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ hS_nn T ω) (hS.integrable T)).mp hint_T0
  have hST_pos := eLpNorm_pos_of_submartingale_runningMax_pos hS.submartingale hS_nn hS_cad hp
    hST_lp hBar_pos
  rw [eLpNorm_congr_ae hST_ae0, eLpNorm_zero, ENNReal.toReal_zero] at hST_pos
  exact lt_irrefl 0 hST_pos

end PositivityPropagation

end MeasureTheory

/-! ### 2. Stieltjes Integration by Parts for Increasing Processes & Qualitative Doob $L^p$ -/

namespace ProbabilityTheory

section StieltjesIncreasingIBP

private lemma isFiniteMeasure_stieltjes_restrict_Ioc (g : StieltjesFunction ℝ≥0) (T : ℝ≥0) :
    IsFiniteMeasure (g.measure.restrict (Ioc 0 T)) :=
  ⟨by rw [Measure.restrict_apply_univ, g.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma isCadlag_of_stieltjesFunction (g : StieltjesFunction ℝ≥0) : IsCadlag (g : ℝ≥0 → ℝ) :=
  ⟨fun t ↦ continuousWithinAt_Ioi_iff_Ici.mpr (g.right_continuous t),
    fun t ↦ ⟨_, g.mono.tendsto_nhdsLT t⟩⟩

/-- **Stieltjes integration by parts for two `StieltjesFunction ℝ≥0`s (`a 0 = 0`)**:
`pathwiseLeftStieltjesIntegral g a T = g 0 * a T + ∫ t in Ioc 0 T, (leftLim g t - g 0) ∂a.measure`.
Proved by Tonelli–Fubini on `{(s, t) ∈ (0, T]² | s < t}`. -/
theorem pathwiseLeftStieltjesIntegral_stieltjes_eq_add_integral (g a : StieltjesFunction ℝ≥0)
    (ha0 : a 0 = 0) (T : ℝ≥0) :
    pathwiseLeftStieltjesIntegral g a T =
      g 0 * a T + ∫ t in Ioc 0 T, (Function.leftLim g t - g 0) ∂a.measure := by
  let μ : Measure ℝ≥0 := g.measure.restrict (Ioc 0 T)
  let ν : Measure ℝ≥0 := a.measure.restrict (Ioc 0 T)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_stieltjes_restrict_Ioc g T
  have hν : IsFiniteMeasure ν := isFiniteMeasure_stieltjes_restrict_Ioc a T
  let E : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_fst measurable_snd
  have hleft : ∫⁻ s, ν (Prod.mk s ⁻¹' E) ∂μ =
      ENNReal.ofReal (g T * a T - g 0 * a T - ∫ s in Ioc 0 T, a s ∂g.measure) := by
    have hsec (s : ℝ≥0) (hs : s ∈ Ioc 0 T) :
        ν (Prod.mk s ⁻¹' E) = ENNReal.ofReal (a T - a s) := by
      have hset : Prod.mk s ⁻¹' E ∩ Ioc 0 T = Ioc s T := by
        ext t; simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨hst, _, htT⟩ ↦ ⟨hst, htT⟩, fun ⟨hst, htT⟩ ↦ ⟨hst, hs.1.trans hst, htT⟩⟩
      have hmeas_sec : MeasurableSet (Prod.mk s ⁻¹' E) :=
        hE.preimage (measurable_const.prodMk measurable_id)
      change (a.measure.restrict (Ioc 0 T)) (Prod.mk s ⁻¹' E) = ENNReal.ofReal (a T - a s)
      rw [Measure.restrict_apply hmeas_sec, hset, a.measure_Ioc]
    have hint_a : Integrable (a : ℝ≥0 → ℝ) μ :=
      integrableOn_of_isCadlag g (isCadlag_of_stieltjesFunction a) T
    have hsub_int : Integrable (fun s ↦ a T - a s) μ := (integrable_const (a T)).sub hint_a
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc hsec),
      ← ofReal_integral_eq_lintegral_ofReal hsub_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ sub_nonneg.mpr (a.mono hs.2))]
    congr 1
    rw [integral_sub (integrable_const (a T)) hint_a, integral_const, smul_eq_mul, Measure.real,
      show μ univ = ENNReal.ofReal (g T - g 0) by rw [Measure.restrict_apply_univ, g.measure_Ioc],
      ENNReal.toReal_ofReal (sub_nonneg.mpr (g.mono zero_le))]
    ring
  have hright : ∫⁻ t, μ ((fun s ↦ (s, t)) ⁻¹' E) ∂ν =
      ENNReal.ofReal (∫ t in Ioc 0 T, (Function.leftLim g t - g 0) ∂a.measure) := by
    have hsec (t : ℝ≥0) (ht : t ∈ Ioc 0 T) :
        μ ((fun s ↦ (s, t)) ⁻¹' E) = ENNReal.ofReal (Function.leftLim g t - g 0) := by
      have hset : (fun s ↦ (s, t)) ⁻¹' E ∩ Ioc 0 T = Ioo 0 t := by
        ext s
        simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc,
          Set.mem_Ioo]
        exact ⟨fun ⟨hst, hs0, _⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨hst, hs0, hst.le.trans ht.2⟩⟩
      have hmeas_sec : MeasurableSet ((fun s ↦ (s, t)) ⁻¹' E) :=
        hE.preimage (measurable_id.prodMk measurable_const)
      change (g.measure.restrict (Ioc 0 T)) ((fun s ↦ (s, t)) ⁻¹' E) =
        ENNReal.ofReal (Function.leftLim g t - g 0)
      rw [Measure.restrict_apply hmeas_sec, hset, g.measure_Ioo]
    have hint_ll : Integrable (fun t ↦ Function.leftLim g t - g 0) ν :=
      (integrableOn_leftLim_of_isCadlag a (isCadlag_of_stieltjesFunction g) T).sub
        (integrable_const (g 0))
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc hsec),
      ← ofReal_integral_eq_lintegral_ofReal hint_ll
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          sub_nonneg.mpr (g.mono.le_leftLim ht.1))]
  have heq : ENNReal.ofReal (g T * a T - g 0 * a T - ∫ s in Ioc 0 T, a s ∂g.measure) =
      ENNReal.ofReal (∫ t in Ioc 0 T, (Function.leftLim g t - g 0) ∂a.measure) := by
    rw [← hleft, ← Measure.prod_apply hE, Measure.prod_apply_symm hE, hright]
  have hnn_lhs : 0 ≤ g T * a T - g 0 * a T - ∫ s in Ioc 0 T, a s ∂g.measure := by
    have h1 := setIntegral_mono_on (integrableOn_of_isCadlag g (isCadlag_of_stieltjesFunction a) T)
      (integrable_const (a T)) measurableSet_Ioc fun s hs ↦ a.mono hs.2
    rw [setIntegral_const, smul_eq_mul, Measure.real, g.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (g.mono zero_le))] at h1
    linarith
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hnn_lhs
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      sub_nonneg.mpr (g.mono.le_leftLim ht.1))).mp heq
  rw [pathwiseLeftStieltjesIntegral_def, ha0, mul_zero, sub_zero]; linarith

/-- Lower bound `g 0 * a T ≤ pathwiseLeftStieltjesIntegral g a T` for two `StieltjesFunction ℝ≥0`s
with `a 0 = 0`, together with exact equality characterization. -/
theorem mul_le_pathwiseLeftStieltjesIntegral_stieltjes (g a : StieltjesFunction ℝ≥0)
    (ha0 : a 0 = 0) (T : ℝ≥0) :
    g 0 * a T ≤ pathwiseLeftStieltjesIntegral g a T ∧
      (pathwiseLeftStieltjesIntegral g a T = g 0 * a T ↔
        ∫ t in Ioc 0 T, (Function.leftLim g t - g 0) ∂a.measure = 0) := by
  have h := pathwiseLeftStieltjesIntegral_stieltjes_eq_add_integral g a ha0 T
  have hnn : 0 ≤ ∫ t in Ioc 0 T, (Function.leftLim g t - g 0) ∂a.measure :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ sub_nonneg.mpr (g.mono.le_leftLim ht.1)
  exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

end StieltjesIncreasingIBP

section QualitativeDoobLp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private def mkStieltjes {a : ℝ≥0 → ℝ} (hmono : Monotone a) (hrc : IsRightContinuous a) :
    StieltjesFunction ℝ≥0 where
  toFun := a
  mono' := hmono
  right_continuous' t := continuousWithinAt_Ioi_iff_Ici.mp (hrc t)

private def gridExcessIdx (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ε : ℝ) (ω : Ω) :
    Fin (2 ^ n + 1) :=
  sInf ({i : Fin (2 ^ n + 1) |
    S 0 ω + ε ≤ processRunningMax S (uniformNNRealGrid T n i) ω} ∪ {Fin.last (2 ^ n)})

private def gridExcessTime (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ε : ℝ) (ω : Ω) : ℝ≥0 :=
  uniformNNRealGrid T n (gridExcessIdx S T n ε ω)

private lemma gridExcessIdx_mem (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ε : ℝ) (ω : Ω) :
    S 0 ω + ε ≤ processRunningMax S (gridExcessTime S T n ε ω) ω ∨
      gridExcessIdx S T n ε ω = Fin.last (2 ^ n) := by
  let s : Set (Fin (2 ^ n + 1)) :=
    {i : Fin (2 ^ n + 1) |
      S 0 ω + ε ≤ processRunningMax S (uniformNNRealGrid T n i) ω} ∪ {Fin.last (2 ^ n)}
  have hmem : gridExcessIdx S T n ε ω ∈ s :=
    Set.Nonempty.csInf_mem ⟨Fin.last (2 ^ n), Or.inr rfl⟩ (Set.toFinite s)
  exact hmem

private lemma gridExcessIdx_le_of_ge {S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {n : ℕ} {ε : ℝ} {ω : Ω}
    {i : Fin (2 ^ n + 1)} (hi : S 0 ω + ε ≤ processRunningMax S (uniformNNRealGrid T n i) ω) :
    gridExcessIdx S T n ε ω ≤ i :=
  csInf_le (OrderBot.bddBelow _) (Or.inl hi)

private lemma gridExcessTime_le (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ε : ℝ) (ω : Ω) :
    gridExcessTime S T n ε ω ≤ T :=
  ((isGridPartition_uniformNNRealGrid T n).mem_Icc _).2

private lemma isStoppingTime_gridExcessTime {S : ℝ≥0 → Ω → ℝ}
    (hS_adapt : StronglyAdapted ℱ S) (hS_cad : ∀ ω, IsCadlag (S · ω))
    (T : ℝ≥0) (n : ℕ) (ε : ℝ) :
    IsStoppingTime ℱ (fun ω ↦ (gridExcessTime S T n ε ω : WithTop ℝ≥0)) := by
  intro t
  have hbar_adapt := hS_adapt.processRunningMax_of_isRightContinuous
    (fun ω ↦ (hS_cad ω).isRightContinuous)
  by_cases hTt : T ≤ t
  · have huniv : {ω | (gridExcessTime S T n ε ω : WithTop ℝ≥0) ≤ t} = Set.univ :=
      eq_univ_of_forall fun ω ↦ WithTop.coe_le_coe.mpr ((gridExcessTime_le S T n ε ω).trans hTt)
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : {ω | (gridExcessTime S T n ε ω : WithTop ℝ≥0) ≤ t} =
        ⋃ i ∈ {i : Fin (2 ^ n + 1) | uniformNNRealGrid T n i ≤ t},
          {ω | S 0 ω + ε ≤ processRunningMax S (uniformNNRealGrid T n i) ω} := by
      ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_iUnion, exists_prop]
      refine ⟨fun hle ↦ ?_, fun ⟨i, hi_le, hi_ge⟩ ↦
        ((isGridPartition_uniformNNRealGrid T n).monotone (gridExcessIdx_le_of_ge hi_ge)).trans
          hi_le⟩
      rcases gridExcessIdx_mem S T n ε ω with hge | hlast
      · exact ⟨gridExcessIdx S T n ε ω, hle, hge⟩
      · have hT : gridExcessTime S T n ε ω = T := by
          rw [gridExcessTime, hlast, (isGridPartition_uniformNNRealGrid T n).last_eq]
        exact absurd (hT ▸ hle) hTt
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i hi ↦
      measurableSet_le (((hS_adapt 0).mono (ℱ.mono bot_le)).measurable.add measurable_const)
        ((hbar_adapt _).mono (ℱ.mono hi)).measurable

private lemma countable_range_gridExcessTime (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ε : ℝ) :
    (range (fun ω ↦ (gridExcessTime S T n ε ω : WithTop ℝ≥0))).Countable := by
  refine (Set.to_countable
    (range fun i : Fin (2 ^ n + 1) ↦ (uniformNNRealGrid T n i : WithTop ℝ≥0))).mono ?_
  rintro x ⟨ω, rfl⟩
  exact ⟨gridExcessIdx S T n ε ω, rfl⟩

private lemma tendsto_max_processRunningMax_gridExcessTime_zero {S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) {ω : Ω} (hcont : ContinuousOn (processRunningMax S · ω) (Icc 0 T)) :
    Tendsto (fun n ↦ max (processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε)) 0)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) η hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T)) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmesh : (partitionMesh (uniformNNRealGrid T n) : ℝ) < δ := by
    have := hN n hn
    rwa [NNReal.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at this
  have hle : processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε) < η := by
    let j := gridExcessIdx S T n ε ω
    by_cases hlt : processRunningMax S (gridExcessTime S T n ε ω) ω < S 0 ω + ε
    · linarith
    · have hge : S 0 ω + ε ≤ processRunningMax S (gridExcessTime S T n ε ω) ω := not_lt.mp hlt
      have hj_pos : 0 < j.val := by
        by_contra h0
        have hj0 : gridExcessIdx S T n ε ω = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
        have hzero : gridExcessTime S T n ε ω = 0 := by
          rw [gridExcessTime, hj0, (isGridPartition_uniformNNRealGrid T n).zero_eq]
        rw [hzero, processRunningMax_zero] at hge; linarith
      let i : Fin (2 ^ n) := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hi_lt : processRunningMax S (uniformNNRealGrid T n i.castSucc) ω < S 0 ω + ε := by
        by_contra! hi_ge
        have : j.val ≤ i.val := gridExcessIdx_le_of_ge hi_ge
        dsimp [i] at this; omega
      have hdist_t : dist (uniformNNRealGrid T n j) (uniformNNRealGrid T n i.castSucc) < δ := by
        rw [show j = i.succ from (Fin.ext (Nat.sub_add_cancel hj_pos)).symm, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
            ((isGridPartition_uniformNNRealGrid T n).monotone (Fin.castSucc_le_succ i))))]
        exact (coe_sub_coe_le_partitionMesh
          (isGridPartition_uniformNNRealGrid T n).monotone i).trans_lt hmesh
      have hdist_val := hclose _ ((isGridPartition_uniformNNRealGrid T n).mem_Icc _) _
        ((isGridPartition_uniformNNRealGrid T n).mem_Icc _) hdist_t
      rw [Real.dist_eq] at hdist_val
      change processRunningMax S (uniformNNRealGrid T n j) ω - (S 0 ω + ε) < η
      linarith [(abs_lt.mp hdist_val).2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]; exact max_lt hle hη

/-- Nonnegativity of `runningMaxStieltjes hf 0` from `0 ≤ f 0`. -/
theorem runningMaxStieltjes_zero_nonneg {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (hf0 : 0 ≤ f 0) :
    0 ≤ runningMaxStieltjes hf 0 := by
  rw [runningMaxStieltjes_apply, processRunningMax_zero]; exact hf0

private lemma processRunningMax_unit_eq (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    processRunningMax (fun u _ ↦ S u ω) t () = processRunningMax S t ω := rfl

/-- **Continuous-time Qualitative Doob $L^p$ Inequality** with exact equality characterization for
a nonnegative càdlàg submartingale `S = M + A` (`M` martingale, `A` increasing right-continuous
with `A 0 = 0`, `1 < p`):
`∫ bar S_T^p ≤ -(p/(p-1)) ∫ S_0^{p-1} A_T + (p/(p-1)) ∫ bar S_T^{p-1} S_T - (1/(p-1)) ∫ S_0^p`,
with equality iff `∀ t ∈ Icc 0 T, A t =ᵐ[P] 0` and `∀ᵐ ω ∂P, ContinuousOn (bar S · ω) (Icc 0 T)`. -/
theorem qualitative_doob_lp_ineq_and_eq_iff [IsProbabilityMeasure P]
    {S M A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    (hS_adapt : StronglyAdapted ℱ S)
    (hM : Martingale M ℱ P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hSMA : ∀ t ω, S t ω = M t ω + A t ω)
    (hS_nn : ∀ t ω, 0 ≤ S t ω)
    (hS_cad : ∀ ω, IsCadlag (S · ω)) (hM_cad : ∀ ω, IsCadlag (M · ω))
    (hS0_lp : MemLp (S 0) (ENNReal.ofReal p) P)
    (hST_lp : MemLp (S T) (ENNReal.ofReal p) P)
    (hBar_lp : MemLp (processRunningMax S T) (ENNReal.ofReal p) P)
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
    ∫ ω, processRunningMax S T ω ^ p ∂P ≤
        -(p / (p - 1)) * (∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P) +
        (p / (p - 1)) * (∫ ω, processRunningMax S T ω ^ (p - 1) * S T ω ∂P) -
        (1 / (p - 1)) * (∫ ω, S 0 ω ^ p ∂P) ∧
      (∫ ω, processRunningMax S T ω ^ p ∂P =
          -(p / (p - 1)) * (∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P) +
          (p / (p - 1)) * (∫ ω, processRunningMax S T ω ^ (p - 1) * S T ω ∂P) -
          (1 / (p - 1)) * (∫ ω, S 0 ω ^ p ∂P) ↔
        (∀ t ∈ Icc 0 T, A t =ᵐ[P] 0) ∧
          (∀ᵐ ω ∂P, ContinuousOn (processRunningMax S · ω) (Icc 0 T))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p - 1 := sub_pos.mpr hp
  have hq_nn : 0 ≤ p - 1 := hq0.le
  let g (ω : Ω) : StieltjesFunction ℝ≥0 :=
    rpowStieltjes (runningMaxStieltjes (hS_cad ω))
      (runningMaxStieltjes_zero_nonneg (hS_cad ω) (hS_nn 0 ω)) hq_nn
  let aSt (ω : Ω) : StieltjesFunction ℝ≥0 := mkStieltjes (hA_mono ω) (hA_rc ω)
  have hsplit (ω : Ω) : pathwiseLeftStieltjesIntegral (g ω) (S · ω) T =
      pathwiseLeftStieltjesIntegral (g ω) (M · ω) T +
        pathwiseLeftStieltjesIntegral (g ω) (A · ω) T := by
    rw [show (S · ω) = (M · ω) + (A · ω) from funext fun t ↦ hSMA t ω]
    exact pathwiseLeftStieltjesIntegral_add_right (g ω)
      (integrableOn_of_isCadlag (g ω) (hM_cad ω) T)
      (integrableOn_of_isCadlag (g ω) (isCadlag_of_stieltjesFunction (aSt ω)) T)
  have hpw (ω : Ω) := processRunningMax_rpow_le_pathwiseLeftStieltjesIntegral (hS_cad ω) (hS_nn 0 ω)
    hp T
  have hA_ibp (ω : Ω) := mul_le_pathwiseLeftStieltjesIntegral_stieltjes (g ω) (aSt ω) (hA0 ω) T
  have hbar_nn : 0 ≤ᵐ[P] processRunningMax S T :=
    Filter.Eventually.of_forall fun ω ↦
      (hS_nn 0 ω).trans (le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) ⟨bot_le, bot_le⟩)
  have hint_bar_p : Integrable (fun ω ↦ processRunningMax S T ω ^ p) P :=
    (hBar_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).congr
      (hbar_nn.mono fun ω hω ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg hω, ENNReal.toReal_ofReal hp0.le])
  have hint_S0_p : Integrable (fun ω ↦ S 0 ω ^ p) P :=
    (hS0_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg (hS_nn 0 ω), ENNReal.toReal_ofReal hp0.le])
  have hint_prod : Integrable (fun ω ↦ processRunningMax S T ω ^ (p - 1) * S T ω) P :=
    integrable_rpow_sub_one_mul_of_memLp hp hbar_nn
      (Filter.Eventually.of_forall (hS_nn T)) hBar_lp hST_lp
  let D₁ (ω : Ω) : ℝ := (p / (p - 1)) * (processRunningMax S T ω ^ (p - 1) * S T ω) -
    (1 / (p - 1)) * S 0 ω ^ p - (p / (p - 1)) * pathwiseLeftStieltjesIntegral (g ω) (S · ω) T -
    processRunningMax S T ω ^ p
  let D₂ (ω : Ω) : ℝ :=
    (p / (p - 1)) * (pathwiseLeftStieltjesIntegral (g ω) (A · ω) T - S 0 ω ^ (p - 1) * A T ω)
  have hD₁_nn (ω : Ω) : 0 ≤ D₁ ω := by
    have h1 := (hpw ω).1
    simp only [runningMaxStieltjes_apply, processRunningMax_unit_eq, processRunningMax_zero] at h1
    change 0 ≤ _ - _; linarith
  have hD₂_nn (ω : Ω) : 0 ≤ D₂ ω := by
    have h2 := (hA_ibp ω).1
    simp only [g, aSt, rpowStieltjes_apply, runningMaxStieltjes_apply, processRunningMax_zero,
      mkStieltjes] at h2
    exact mul_nonneg (div_nonneg hp0.le hq_nn) (sub_nonneg.mpr h2)
  have hS_st_int : Integrable (fun ω ↦ pathwiseLeftStieltjesIntegral (g ω) (S · ω) T) P :=
    (hM_st_int.add hA_st_int).congr (Filter.Eventually.of_forall fun ω ↦ (hsplit ω).symm)
  have hD₁_int : Integrable D₁ P :=
    (((hint_prod.const_mul _).sub (hint_S0_p.const_mul _)).sub (hS_st_int.const_mul _)).sub
      hint_bar_p
  have hD₂_int : Integrable D₂ P := (hA_st_int.sub hA_int).const_mul _
  have hdecomp :
      (-(p / (p - 1)) * (∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P) +
        (p / (p - 1)) * (∫ ω, processRunningMax S T ω ^ (p - 1) * S T ω ∂P) -
        (1 / (p - 1)) * (∫ ω, S 0 ω ^ p ∂P)) -
      ∫ ω, processRunningMax S T ω ^ p ∂P = (∫ ω, D₁ ω ∂P) + (∫ ω, D₂ ω ∂P) := by
    have hS_int_eq : ∫ ω, pathwiseLeftStieltjesIntegral (g ω) (S · ω) T ∂P =
        ∫ ω, pathwiseLeftStieltjesIntegral (g ω) (A · ω) T ∂P := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
        integral_add hM_st_int hA_st_int, hM_st_zero, zero_add]
    let fa : Ω → ℝ := fun ω ↦ (p / (p - 1)) * (processRunningMax S T ω ^ (p - 1) * S T ω)
    let fb : Ω → ℝ := fun ω ↦ (1 / (p - 1)) * S 0 ω ^ p
    let fc : Ω → ℝ := fun ω ↦ (p / (p - 1)) * pathwiseLeftStieltjesIntegral (g ω) (S · ω) T
    have ha : Integrable fa P := hint_prod.const_mul _
    have hb : Integrable fb P := hint_S0_p.const_mul _
    have hc : Integrable fc P := hS_st_int.const_mul _
    have hI₁ : ∫ ω, D₁ ω ∂P =
        (p / (p - 1)) * (∫ ω, processRunningMax S T ω ^ (p - 1) * S T ω ∂P) -
        (1 / (p - 1)) * (∫ ω, S 0 ω ^ p ∂P) -
        (p / (p - 1)) * (∫ ω, pathwiseLeftStieltjesIntegral (g ω) (A · ω) T ∂P) -
        ∫ ω, processRunningMax S T ω ^ p ∂P := by
      change ∫ ω, (fa ω - fb ω - fc ω - processRunningMax S T ω ^ p) ∂P = _
      rw [integral_sub (show Integrable (fun ω ↦ fa ω - fb ω - fc ω) P from (ha.sub hb).sub hc)
          hint_bar_p,
        integral_sub (show Integrable (fun ω ↦ fa ω - fb ω) P from ha.sub hb) hc,
        integral_sub ha hb]
      simp only [fa, fb, fc, integral_const_mul, hS_int_eq]
    have hI₂ : ∫ ω, D₂ ω ∂P =
        (p / (p - 1)) * ((∫ ω, pathwiseLeftStieltjesIntegral (g ω) (A · ω) T ∂P) -
          (∫ ω, S 0 ω ^ (p - 1) * A T ω ∂P)) := by
      dsimp only [D₂]; rw [integral_const_mul, integral_sub hA_st_int hA_int]
    rw [hI₁, hI₂]; ring
  have hI₁_nn : 0 ≤ ∫ ω, D₁ ω ∂P := integral_nonneg hD₁_nn
  have hI₂_nn : 0 ≤ ∫ ω, D₂ ω ∂P := integral_nonneg hD₂_nn
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨hA_zero, hcont⟩ ↦ ?_⟩⟩
  · have hD₁_ae0 : D₁ =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg hD₁_nn hD₁_int).mp (by linarith)
    have hD₂_ae0 : D₂ =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg hD₂_nn hD₂_int).mp (by linarith)
    have hcont : ∀ᵐ ω ∂P, ContinuousOn (processRunningMax S · ω) (Icc 0 T) := by
      filter_upwards [hD₁_ae0] with ω hω
      refine (hpw ω).2.mp ?_
      simp only [runningMaxStieltjes_apply, processRunningMax_unit_eq, processRunningMax_zero]
      change D₁ ω = 0 at hω; dsimp only [D₁] at hω; linarith
    have hA_supp : ∀ᵐ ω ∂P,
        ∫ t in Ioc 0 T, (Function.leftLim (g ω) t - g ω 0) ∂(aSt ω).measure = 0 := by
      filter_upwards [hD₂_ae0] with ω hω
      change D₂ ω = 0 at hω; dsimp only [D₂] at hω
      have hdiff0 : pathwiseLeftStieltjesIntegral (g ω) (A · ω) T = S 0 ω ^ (p - 1) * A T ω := by
        linarith [(mul_eq_zero.mp hω).resolve_left (div_pos hp0 hq0).ne']
      exact (hA_ibp ω).2.mp (by simpa [g, aSt, mkStieltjes] using hdiff0)
    have hA_T_nn (ω : Ω) : 0 ≤ A T ω := by rw [← hA0 ω]; exact hA_mono ω zero_le
    have h1_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
    have hAT_int : Integrable (A T) P := by
      rw [show A T = fun ω ↦ S T ω - M T ω from funext fun ω ↦ by linarith [hSMA T ω]]
      exact (hST_lp.integrable h1_le_p).sub (hM.integrable T)
    have hBar_int : Integrable (processRunningMax S T) P := hBar_lp.integrable h1_le_p
    have hS0_int : Integrable (S 0) P := hS0_lp.integrable h1_le_p
    have hbar_adapt := hS_adapt.processRunningMax_of_isRightContinuous
      (fun ω ↦ (hS_cad ω).isRightContinuous)
    have hAT_le_eps : ∀ ε : ℝ, 0 < ε → ∫ ω, A T ω ∂P ≤ ε := fun ε hε ↦ by
      have hA_stop_eq (n : ℕ) : ∀ᵐ ω ∂P, A T ω = A (gridExcessTime S T n ε ω) ω := by
        filter_upwards [hA_supp] with ω hω
        by_cases hlt : gridExcessTime S T n ε ω < T
        · have hge : S 0 ω + ε ≤ processRunningMax S (gridExcessTime S T n ε ω) ω := by
            rcases gridExcessIdx_mem S T n ε ω with h | hlast
            · exact h
            · have hT : gridExcessTime S T n ε ω = T := by
                rw [gridExcessTime, hlast, (isGridPartition_uniformNNRealGrid T n).last_eq]
              rw [hT] at hlt
              exact absurd hlt (lt_irrefl T)
          let δ : ℝ := (S 0 ω + ε) ^ (p - 1) - S 0 ω ^ (p - 1)
          have hδ_pos : 0 < δ :=
            sub_pos.mpr (Real.rpow_lt_rpow (hS_nn 0 ω) (lt_add_of_pos_right _ hε) hq0)
          have hsub : Ioc (gridExcessTime S T n ε ω) T ⊆ Ioc 0 T := Ioc_subset_Ioc_left bot_le
          have hlow : ∀ t ∈ Ioc (gridExcessTime S T n ε ω) T,
              δ ≤ Function.leftLim (g ω) t - g ω 0 := fun t ht ↦ by
            have h1 := (g ω).mono.le_leftLim ht.1
            have h2 : (S 0 ω + ε) ^ (p - 1) ≤ g ω (gridExcessTime S T n ε ω) :=
              Real.rpow_le_rpow (by linarith [hS_nn 0 ω]) hge hq_nn
            have hg0 : g ω 0 = S 0 ω ^ (p - 1) := by simp [g]
            linarith
          have hint_g : IntegrableOn (fun t ↦ Function.leftLim (g ω) t - g ω 0) (Ioc 0 T)
              (aSt ω).measure :=
            (integrableOn_leftLim_of_isCadlag (aSt ω) (isCadlag_of_stieltjesFunction (g ω)) T).sub
              (by
                have := isFiniteMeasure_stieltjes_restrict_Ioc (aSt ω) T
                exact integrable_const _)
          have hge_int : δ * (A T ω - A (gridExcessTime S T n ε ω) ω) ≤
              ∫ t in Ioc 0 T, (Function.leftLim (g ω) t - g ω 0) ∂(aSt ω).measure := by
            have h1 : δ * (A T ω - A (gridExcessTime S T n ε ω) ω) =
                ∫ _ in Ioc (gridExcessTime S T n ε ω) T, δ ∂(aSt ω).measure := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, (aSt ω).measure_Ioc]
              change (A T ω - A (gridExcessTime S T n ε ω) ω) * δ =
                (ENNReal.ofReal (A T ω - A (gridExcessTime S T n ε ω) ω)).toReal * δ
              rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hA_mono ω hlt.le))]
            rw [h1]
            have : IsFiniteMeasure ((aSt ω).measure.restrict (Ioc (gridExcessTime S T n ε ω) T)) :=
              ⟨by
                rw [Measure.restrict_apply_univ, (aSt ω).measure_Ioc]
                exact ENNReal.ofReal_lt_top⟩
            exact (setIntegral_mono_on (integrable_const δ) (hint_g.mono_set hsub)
              measurableSet_Ioc hlow).trans (setIntegral_mono_set hint_g
                (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
                  sub_nonneg.mpr ((g ω).mono.le_leftLim ht.1)) hsub.eventuallySubset)
          rw [hω] at hge_int
          exact le_antisymm (by linarith [nonpos_of_mul_nonpos_right hge_int hδ_pos])
            (hA_mono ω hlt.le)
        · rw [le_antisymm (gridExcessTime_le S T n ε ω) (not_lt.mp hlt)]
      have hsm_bar (n : ℕ) :
          StronglyMeasurable (fun ω ↦ processRunningMax S (gridExcessTime S T n ε ω) ω) :=
        (hbar_adapt.stronglyMeasurable_stoppedValue_of_countable_range
          (isStoppingTime_gridExcessTime hS_adapt hS_cad T n ε)
          (countable_range_gridExcessTime S T n ε)).mono
          (isStoppingTime_gridExcessTime hS_adapt hS_cad T n ε).measurableSpace_le
      have hbound_n (n : ℕ) : ∫ ω, A T ω ∂P ≤ ε +
          ∫ ω, max (processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε)) 0 ∂P := by
        let σ : Ω → WithTop ℝ≥0 := fun ω ↦ (gridExcessTime S T n ε ω : WithTop ℝ≥0)
        have hσ_st := isStoppingTime_gridExcessTime hS_adapt hS_cad T n ε
        have hσ_ct := countable_range_gridExcessTime S T n ε
        have hσ_le : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0) :=
          fun ω ↦ WithTop.coe_le_coe.mpr (gridExcessTime_le S T n ε ω)
        have hMσ_int : Integrable (stoppedValue M σ) P :=
          hM.integrable_stoppedValue_of_countable_range hσ_st hσ_ct hσ_le
        have hMσ_exp : ∫ ω, stoppedValue M σ ω ∂P = ∫ ω, S 0 ω ∂P := by
          rw [integral_congr_ae (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
              hσ_st hσ_le hσ_ct), integral_condExp hσ_st.measurableSpace_le,
            show ∫ ω, M T ω ∂P = ∫ ω, M 0 ω ∂P by
              simpa only [Measure.restrict_univ] using
                (hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm]
          simp_rw [show ∀ ω, M 0 ω = S 0 ω from fun ω ↦ by linarith [hSMA 0 ω, hA0 ω]]
        have hbar_σ_int :
            Integrable (fun ω ↦ processRunningMax S (gridExcessTime S T n ε ω) ω) P :=
          hBar_int.mono' (hsm_bar n).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ((hS_nn 0 ω).trans
              (le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω) ⟨bot_le, bot_le⟩))]
            exact monotone_processRunningMax_of_isCadlag (hS_cad ω) (gridExcessTime_le S T n ε ω))
        let fmax : Ω → ℝ := fun ω ↦
          max (processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε)) 0
        have hS0ε_int : Integrable (fun ω ↦ S 0 ω + ε) P := hS0_int.add (integrable_const ε)
        have hmax_int : Integrable fmax P := (hbar_σ_int.sub hS0ε_int).sup (integrable_const 0)
        have hle_ae : (fun ω ↦ stoppedValue M σ ω + A T ω) ≤ᵐ[P]
            fun ω ↦ (S 0 ω + ε) + fmax ω := by
          filter_upwards [hA_stop_eq n] with ω hAeq
          have hval : stoppedValue M σ ω + A T ω = S (gridExcessTime S T n ε ω) ω := by
            change M (gridExcessTime S T n ε ω) ω + A T ω = _; rw [hAeq, hSMA]
          have hS_le := le_processRunningMax_of_mem_Icc_of_isCadlag (hS_cad ω)
            (t := gridExcessTime S T n ε ω) (T := gridExcessTime S T n ε ω) ⟨bot_le, le_rfl⟩
          dsimp only [fmax]
          linarith [le_max_left (processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε)) 0]
        have hint_le := integral_mono_ae (hMσ_int.add hAT_int) (hS0ε_int.add hmax_int) hle_ae
        change (∫ ω, (stoppedValue M σ ω + A T ω) ∂P) ≤
          ∫ ω, ((S 0 ω + ε) + fmax ω) ∂P at hint_le
        rw [integral_add hMσ_int hAT_int, hMσ_exp, integral_add hS0ε_int hmax_int,
          integral_add hS0_int (integrable_const ε), integral_const, probReal_univ, one_smul]
          at hint_le
        linarith
      have htend0 : Tendsto (fun n ↦
          ∫ ω, max (processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε)) 0 ∂P)
          atTop (𝓝 0) := by
        simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ := P)
          (bound := fun ω ↦ processRunningMax S T ω)
          (F := fun n ω ↦ max (processRunningMax S (gridExcessTime S T n ε ω) ω - (S 0 ω + ε)) 0)
          (f := fun _ ↦ (0 : ℝ))
          (fun n ↦ ((hsm_bar n).aestronglyMeasurable.sub
            (hS0_int.aestronglyMeasurable.add aestronglyMeasurable_const)).sup
            aestronglyMeasurable_const) hBar_int
          (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le (by
              have := monotone_processRunningMax_of_isCadlag (hS_cad ω)
                (gridExcessTime_le S T n ε ω)
              linarith [hS_nn 0 ω]) ((hS_nn 0 ω).trans (le_processRunningMax_of_mem_Icc_of_isCadlag
                (hS_cad ω) ⟨bot_le, bot_le⟩)))
          (hcont.mono fun ω hω ↦ tendsto_max_processRunningMax_gridExcessTime_zero hε hω)
      exact ge_of_tendsto (by simpa using htend0.const_add ε)
        (Filter.Eventually.of_forall hbound_n)
    have hAT_ae0 : A T =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg hA_T_nn hAT_int).mp
        (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hAT_le_eps ε hε)
          (integral_nonneg hA_T_nn))
    refine ⟨fun t ht ↦ hAT_ae0.mono fun ω hω ↦ ?_, hcont⟩
    change A t ω = 0
    exact le_antisymm ((hA_mono ω ht.2).trans_eq hω) (by rw [← hA0 ω]; exact hA_mono ω bot_le)
  · have hD₁_ae0 : D₁ =ᵐ[P] 0 := hcont.mono fun ω hω ↦ by
      have heq_pw := (hpw ω).2.mpr hω
      simp only [runningMaxStieltjes_apply, processRunningMax_unit_eq, processRunningMax_zero]
        at heq_pw
      change D₁ ω = 0; dsimp only [D₁]; linarith
    have hD₂_ae0 : D₂ =ᵐ[P] 0 := (hA_zero T ⟨bot_le, le_rfl⟩).mono fun ω hω ↦ by
      change A T ω = 0 at hω
      have hint0 : ∫ t in Ioc 0 T, A t ω ∂(g ω).measure = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
          le_antisymm ((hA_mono ω ht.2).trans_eq hω) (by rw [← hA0 ω]; exact hA_mono ω bot_le)
      change D₂ ω = 0; dsimp only [D₂]
      rw [pathwiseLeftStieltjesIntegral_def, hA0 ω, hω, hint0]; ring
    rw [integral_congr_ae hD₁_ae0, integral_congr_ae hD₂_ae0] at hdecomp
    simp only [Pi.zero_apply, integral_zero, add_zero] at hdecomp; linarith

end QualitativeDoobLp

end ProbabilityTheory

end
