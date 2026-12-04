module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.Martingale.HardySpace.Basic
public import PaperLib.Probability.Martingale.HardySpace.DavisDecomposition
public import PaperLib.Probability.Martingale.HardySpace.Inequalities
public import PaperLib.Probability.Martingale.HardySpace.LowerInequalities

import PaperLib.Probability.Martingale.Transform.Basic
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Burkholder–Rosenthal Inequality and Five-Way Regular-Filtration Equivalence

This module completes the discrete martingale Hardy space inequality suite of Weisz
(*Martingale Hardy Spaces and Their Applications in Fourier Analysis*, Ch. 2) in Lean with
standard axioms:

1. **Burkholder–Rosenthal inequality ($2 \le p < \infty$)**:
   - `MeasureTheory.hardySpaceBurkholderRosenthalConst`: explicit constant $C_p^{\mathrm{BR}} > 0$
     (with $C_2^{\mathrm{BR}} = 1$).
   - `MeasureTheory.Martingale.eMartingaleHardySNorm_le_burkholderRosenthal`:
     $\|S(M)\|_p \le C_p^{\mathrm{BR}}\,(\|s(M)\|_p + \|d^*(M)\|_p)$ for all martingales `M`
     and $2 \le p < \infty$.
   - `MeasureTheory.Martingale.eMartingaleHardyMaxNorm_le_burkholderRosenthal`:
     maximal consequence $\|M^*\|_p \le C_p^{1/p} C_p^{\mathrm{BR}}\,(\|s(M)\|_p + \|d^*(M)\|_p)$
     when $M_0 = 0$ a.e.
   - `MeasureTheory.StronglyAdapted.eMartingaleHardysNorm_add_jump_le_eMartingaleHardySNorm`:
     converse bound $\|s(f)\|_p + \|d^*(f)\|_p \le ((p/2)^{1/2} + 1)\,\|S(f)\|_p$
     ($2 \le p < \infty$), giving two-sided equivalence $H_p^S \sim_p H_p^s \cap \mathcal{BD}_p$.
2. **Lemma 2.20 regular-filtration embeddings & complete 5-way equivalence ($0 < p < \infty$)**:
   - `MeasureTheory.StronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular_quadVar`:
     $\|f\|_{\mathcal{Q}_p} \le (2 R)^{1/p}\,\|f\|_{H_p^S}$ ($0 < p < \infty$).
   - `MeasureTheory.StronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular_max`:
     $\|f\|_{\mathcal{P}_p} \le (2 R)^{1/p}\,\|f\|_{H_p^*}$ ($0 < p < \infty$).
   - `MeasureTheory.Martingale.regular_hardy_five_way_equiv`: uniform pairwise equivalence across
     all five Hardy quasinorms ($H_p^s$, $H_p^S$, $\mathcal{Q}_p$, $H_p^*$, $\mathcal{P}_p$) for
     every martingale with $M_0 = 0$ a.e. on an $R$-regular filtration for all $0 < p < \infty$.
3. **`Bool` fair-coin and biased-coin witnesses**:
   - `MeasureTheory.exists_fairCoin_regular_five_way_witness`: exact evaluation of all six norms
     on `fairCoinWalk` across $p \in \{1/2, 1, 3/2, 2, 3\}$.
   - `MeasureTheory.exists_biasedCoin_jump_essential_for_burkholderRosenthal`: biased-coin
     counterexample showing $\|d^*(M)\|_p$ cannot be omitted from Burkholder–Rosenthal without
     filtration regularity.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Burkholder–Rosenthal inequality ($2 \le p < \infty$) -/

section BurkholderRosenthal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Explicit constant $C_p^{\mathrm{BR}} > 0$ for the discrete Burkholder–Rosenthal inequality
$\|S(M)\|_p \le C_p^{\mathrm{BR}}\,(\|s(M)\|_p + \|d^*(M)\|_p)$ ($2 \le p < \infty$). -/
@[expose] def hardySpaceBurkholderRosenthalConst (p : ℝ) : ℝ :=
  if p ≤ 2 then 1
  else (2 * max
    (2 * (discreteBdgConst (p / 2) * (2 : ℝ) ^ (5 * p / 4 - 2) + (2 : ℝ) ^ (p / 2 - 1)))
    ((discreteBdgConst (p / 2) * (2 : ℝ) ^ (5 * p / 4 - 2)) ^ 2)) ^ (1 / p)

theorem hardySpaceBurkholderRosenthalConst_def (p : ℝ) :
    hardySpaceBurkholderRosenthalConst p =
      if p ≤ 2 then 1
      else (2 * max
        (2 * (discreteBdgConst (p / 2) * (2 : ℝ) ^ (5 * p / 4 - 2) + (2 : ℝ) ^ (p / 2 - 1)))
        ((discreteBdgConst (p / 2) * (2 : ℝ) ^ (5 * p / 4 - 2)) ^ 2)) ^ (1 / p) := rfl

@[simp, grind =]
theorem hardySpaceBurkholderRosenthalConst_two : hardySpaceBurkholderRosenthalConst 2 = 1 := by
  simp [hardySpaceBurkholderRosenthalConst_def]

theorem hardySpaceBurkholderRosenthalConst_pos (p : ℝ) :
    0 < hardySpaceBurkholderRosenthalConst p := by
  rw [hardySpaceBurkholderRosenthalConst_def]; split_ifs with hp
  · norm_num
  · have hp0 : 0 < p := by linarith [not_le.mp hp]
    have hbdg : 0 < discreteBdgConst (p / 2) := discreteBdgConst_pos (p / 2)
    positivity

private lemma rpow_add_le_mul_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h1 := (convexOn_rpow hq).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hmul := mul_le_mul_of_nonneg_left h1 h2q.le
  rw [← Real.mul_rpow (by norm_num) (by positivity)] at hmul
  have hLHS : 2 * (1 / 2 * a + 1 / 2 * b) = a + b := by ring
  have hRHS : (2 : ℝ) ^ q * (1 / 2 * a ^ q + 1 / 2 * b ^ q) = 2 ^ (q - 1) * (a ^ q + b ^ q) := by
    have h2 : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [h2]; ring
  rwa [hLHS, hRHS] at hmul

private lemma finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

private lemma eLpNorm_real_lt_top_of_rpow_lt_top {f : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hf_sm : AEStronglyMeasurable f μ) (hf_int : ∫⁻ ω, f ω ^ p ∂μ < ⊤) :
    ∀ᵐ ω ∂μ, f ω < ⊤ :=
  (ae_lt_top' (hf_sm.aemeasurable.pow_const p) hf_int.ne).mono fun ω hω ↦ by
    by_contra! htop; rw [top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hω; exact lt_irrefl ⊤ hω

private noncomputable def condQuadVarReal (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, μ[fun ω' ↦ (f (k + 1) ω' - f k ω') ^ 2 | ℱ k] ω

private lemma condQuadVarReal_nonneg (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (n : ℕ) : 0 ≤ᵐ[μ] condQuadVarReal f ℱ μ n := by
  have hk : ∀ k ∈ Finset.range n,
      0 ≤ᵐ[μ] μ[fun ω' ↦ (f (k + 1) ω' - f k ω') ^ 2 | ℱ k] :=
    fun _ _ ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr hk] with ω hω
  exact Finset.sum_nonneg hω

private lemma condQuadVarReal_ae_eq_condQuadVarUpTo_sq [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hf_int : ∀ k, Integrable (fun ω' ↦ (f (k + 1) ω' - f k ω') ^ 2) μ) (n : ℕ) :
    (fun ω ↦ ENNReal.ofReal (condQuadVarReal f ℱ μ n ω)) =ᵐ[μ]
      fun ω ↦ martingaleCondQuadVarUpTo f ℱ μ n ω ^ (2 : ℝ) := by
  have hk : ∀ k ∈ Finset.range n,
      (fun ω ↦ ENNReal.ofReal (μ[fun ω' ↦ (f (k + 1) ω' - f k ω') ^ 2 | ℱ k] ω)) =ᵐ[μ]
        extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) := fun k _ ↦ by
    have h1 := (extCondExp_ofReal_ae_eq (ℱ.le k) (.of_forall fun _ ↦ sq_nonneg _)
      (hf_int k)).symm
    have hfn : (fun ω' ↦ ENNReal.ofReal ((f (k + 1) ω' - f k ω') ^ 2)) =
        fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2 := funext fun ω' ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hfn] at h1; exact h1
  have hce_nn : ∀ k ∈ Finset.range n,
      ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ (f (k + 1) ω' - f k ω') ^ 2 | ℱ k] ω :=
    fun k _ ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr hk,
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr hce_nn] with ω hω hnn
  rw [condQuadVarReal, ENNReal.ofReal_sum_of_nonneg hnn, martingaleCondQuadVarUpTo_sq]
  exact Finset.sum_congr rfl fun k hkn ↦ hω k hkn

private lemma martingale_quadraticVariation_sub_condQuadVarReal [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hsq_int : ∀ k, Integrable (fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2) μ) :
    Martingale (fun n ω ↦ quadraticVariation M n ω - condQuadVarReal M ℱ μ n ω) ℱ μ := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ quadraticVariation M n ω - condQuadVarReal M ℱ μ n ω
  have hadp : StronglyAdapted ℱ Y := fun n ↦ by
    have hqv : StronglyMeasurable[ℱ n] (quadraticVariation M n) :=
      hM.stronglyAdapted.quadraticVariation n
    have hcv : StronglyMeasurable[ℱ n] (condQuadVarReal M ℱ μ n) := by
      rw [show condQuadVarReal M ℱ μ n =
          ∑ k ∈ Finset.range n, μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] by
        ext ω; simp [condQuadVarReal]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hk).le)
    exact hqv.sub hcv
  have hint : ∀ n, Integrable (Y n) μ := fun n ↦ by
    have hqv : Integrable (quadraticVariation M n) μ := by
      rw [show quadraticVariation M n =
          fun ω ↦ ∑ k ∈ Finset.range n, ‖M (k + 1) ω - M k ω‖ ^ 2 from
        funext fun ω ↦ quadraticVariation_def M n ω]
      exact integrable_finsetSum (f := fun k ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) _ fun k _ ↦ by
        simpa only [Real.norm_eq_abs, sq_abs] using hsq_int k
    have hcv : Integrable (condQuadVarReal M ℱ μ n) μ := by
      rw [show condQuadVarReal M ℱ μ n =
          fun ω ↦ ∑ k ∈ Finset.range n, μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω from rfl]
      exact integrable_finsetSum (f := fun k ω ↦
        μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω) _ fun k _ ↦ integrable_condExp
    exact hqv.sub hcv
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hdiff : Y (k + 1) - Y k = (fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2) -
      μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] := by
    ext ω
    simp only [Y, Pi.sub_apply, quadraticVariation_def, condQuadVarReal,
      Finset.sum_range_succ, Real.norm_eq_abs, sq_abs]
    ring
  rw [hdiff]
  have hsub := condExp_sub (hsq_int k) (integrable_condExp (m := ℱ k) (μ := μ)
    (f := fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2)) (ℱ k)
  have hce2 := condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
    (integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2))
  filter_upwards [hsub] with ω hω1
  rw [hce2] at hω1
  simp only [Pi.sub_apply, Pi.zero_apply] at hω1 ⊢; linarith

/-- **Burkholder–Rosenthal inequality ($2 \le p < \infty$)**: for every martingale `M` on a finite
measure space, $\|S(M)\|_p \le C_p^{\mathrm{BR}}\,\bigl(\|s(M)\|_p + \|d^*(M)\|_p\bigr)$. -/
theorem Martingale.eMartingaleHardySNorm_le_burkholderRosenthal [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 2 ≤ p) :
    eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (hardySpaceBurkholderRosenthalConst p) *
        (eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) +
          eMartingaleJumpNorm M (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [hardySpaceBurkholderRosenthalConst_two, ENNReal.ofReal_one, one_mul,
      show ENNReal.ofReal 2 = 2 by norm_num,
      eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm hM.stronglyAdapted]
    exact le_self_add
  rcases eq_top_or_lt_top (eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p)) with htop | hs_top
  · rw [htop, top_add, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (hardySpaceBurkholderRosenthalConst_pos p)).ne']
    exact le_top
  rcases eq_top_or_lt_top (eMartingaleJumpNorm M (ENNReal.ofReal p) μ) with htop | hd_top
  · rw [htop, add_top, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (hardySpaceBurkholderRosenthalConst_pos p)).ne']
    exact le_top
  have hs_p : ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hs_top.ne
    rw [eMartingaleHardysNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
      ENNReal.ofReal_ne_top (aestronglyMeasurable_martingaleCondQuadVar M ℱ μ),
      ENNReal.toReal_ofReal hp0.le] at h1
    simp_rw [eNorm_eq_self] at h1
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hd_p : ∫⁻ ω, martingaleMaxJump M ω ^ p ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hd_top.ne
    rw [eMartingaleJumpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
      ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaxJump,
      ENNReal.toReal_ofReal hp0.le] at h1
    simp_rw [eNorm_eq_self] at h1
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hd_ae_lt : ∀ᵐ ω ∂μ, martingaleMaxJump M ω < ⊤ :=
    eLpNorm_real_lt_top_of_rpow_lt_top hp0
      hM.stronglyAdapted.aestronglyMeasurable_martingaleMaxJump hd_p
  let D : Ω → ℝ := fun ω ↦ (martingaleMaxJump M ω).toReal
  have hD_nn : ∀ ω, 0 ≤ D ω := fun _ ↦ ENNReal.toReal_nonneg
  have hD_meas : Measurable D :=
    ENNReal.measurable_toReal.comp hM.stronglyAdapted.measurable_martingaleMaxJump
  have hD_Lp : MemLp D (ENNReal.ofReal p) μ := by
    refine (integrable_norm_rpow_iff hD_meas.aestronglyMeasurable hp_ne0
      ENNReal.ofReal_ne_top).mp ⟨(hD_meas.norm.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ENNReal.toReal_ofReal hp0.le]
    exact (lintegral_mono_ae (hd_ae_lt.mono fun ω hω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (hD_nn ω), ← ENNReal.ofReal_rpow_of_nonneg (hD_nn ω) hp0.le,
        ENNReal.ofReal_toReal hω.ne])).trans_lt hd_p
  have hD_int : Integrable (fun ω ↦ D ω ^ p) μ := by
    have h1 := (integrable_norm_rpow_iff hD_meas.aestronglyMeasurable hp_ne0
      ENNReal.ofReal_ne_top).mpr hD_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hD_nn ω)])
  have hdiff_le_D : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ D ω := fun k ↦
    hd_ae_lt.mono fun ω hω ↦ by
      have h1 : ‖M (k + 1) ω - M k ω‖ₑ ≤ martingaleMaxJump M ω := by
        simpa only [martingaleDiff_succ, Pi.sub_apply] using le_martingaleMaxJump M (k + 1) ω
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hω.ne] at h1
  have hsq_int : ∀ k, Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ := fun k ↦ by
    have hD2 : MemLp D 2 μ := hD_Lp.mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp)
    have hdiff_sm : AEStronglyMeasurable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ :=
      ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k))).pow 2).aestronglyMeasurable
    exact hD2.integrable_sq.mono' hdiff_sm ((hdiff_le_D k).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (M (k + 1) ω - M k ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  let q : ℝ := p / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  let Y : ℕ → Ω → ℝ := fun n ω ↦ quadraticVariation M n ω - condQuadVarReal M ℱ μ n ω
  have hY_mg : Martingale Y ℱ μ := martingale_quadraticVariation_sub_condQuadVarReal hM hsq_int
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω ↦ by simp [Y, quadraticVariation_zero, condQuadVarReal]
  have hS_sup : ∫⁻ ω, martingaleQuadVar M ω ^ p ∂μ =
      ⨆ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ := by
    rw [show (fun ω ↦ martingaleQuadVar M ω ^ p) =
        fun ω ↦ ⨆ N : ℕ, martingaleQuadVarUpTo M N ω ^ p from funext fun ω ↦ by
      rw [martingaleQuadVar_def, ENNReal.iSup_rpow_of_nonneg hp0.le]]
    exact lintegral_iSup
      (fun N ↦ (hM.stronglyAdapted.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl
        |>.pow_const p)
      fun _ _ hmn ω ↦ ENNReal.rpow_le_rpow (monotone_martingaleQuadVarUpTo M ω hmn) hp0.le
  set Cq : ℝ := discreteBdgConst q
  set K : ℝ := Cq * (2 : ℝ) ^ (5 * p / 4 - 2)
  have hCq_pos : 0 < Cq := discreteBdgConst_pos q
  have hK_pos : 0 < K := by positivity
  have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ ≤
      ENNReal.ofReal (2 * (K + (2 : ℝ) ^ (p / 2 - 1))) *
        ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ +
        ENNReal.ofReal (K ^ 2) * ∫⁻ ω, martingaleMaxJump M ω ^ p ∂μ := fun N ↦ by
    let S_r : Ω → ℝ := fun ω ↦ quadraticVariation M N ω
    let s_r : Ω → ℝ := fun ω ↦ condQuadVarReal M ℱ μ N ω
    let Ystar : Ω → ℝ := partialSups (fun k ω ↦ |Y k ω|) N
    have hS_r_nn : ∀ ω, 0 ≤ S_r ω := fun ω ↦ quadraticVariation_nonneg M N ω
    have hS_r_meas : Measurable S_r :=
      ((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable
    have hs_r_meas : Measurable s_r := by
      change Measurable (fun ω ↦ ∑ k ∈ Finset.range N,
        μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω)
      exact Finset.measurable_sum _ fun k _ ↦
        stronglyMeasurable_condExp.measurable.mono (ℱ.le k) le_rfl
    have hYstar_meas : Measurable Ystar := by
      rw [show Ystar = (Finset.Iic N).sup' Finset.nonempty_Iic fun k ω ↦ ‖Y k ω‖ from
        funext fun ω ↦ by simp [Ystar, partialSups_apply, Finset.sup'_apply, Real.norm_eq_abs]]
      exact Finset.measurable_sup' _ fun k _ ↦
        ((hY_mg.stronglyMeasurable k).mono (ℱ.le k)).norm.measurable
    have hs_r_ae_eq := condQuadVarReal_ae_eq_condQuadVarUpTo_sq (ℱ := ℱ) hsq_int N
    have hs_r_nn := condQuadVarReal_nonneg (μ := μ) M ℱ N
    have hce_nn : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N,
        0 ≤ μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
        fun k _ ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    have hdiff_ae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N, |M (k + 1) ω - M k ω| ≤ D ω :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦ hdiff_le_D k
    have hS_r_le_D : S_r ≤ᵐ[μ] fun ω ↦ (N : ℝ) * D ω ^ 2 :=
      hdiff_ae.mono fun ω hω ↦ by
        dsimp only [S_r]; rw [quadraticVariation_def]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω k hk) 2
    have hD2_Lq : MemLp (fun ω ↦ D ω ^ 2) (ENNReal.ofReal q) μ := by
      refine (integrable_norm_rpow_iff (hD_meas.pow_const 2).aestronglyMeasurable
        hq_ne0 ENNReal.ofReal_ne_top).mp
        ⟨((hD_meas.pow_const 2).norm.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, ENNReal.toReal_ofReal hq0.le]
      refine hD_int.hasFiniteIntegral.mono' (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (D ω) 2,
        ← Real.rpow_mul (hD_nn ω), show ((2 : ℕ) : ℝ) * q = p by dsimp only [q]; push_cast; ring]
    have hS_r_Lq : MemLp S_r (ENNReal.ofReal q) μ :=
      (hD2_Lq.const_mul (N : ℝ)).mono' hS_r_meas.aestronglyMeasurable
        (hS_r_le_D.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (hS_r_nn ω)]; exact hω)
    have hs_r_Lq : MemLp s_r (ENNReal.ofReal q) μ := by
      refine (integrable_norm_rpow_iff hs_r_meas.aestronglyMeasurable hq_ne0
        ENNReal.ofReal_ne_top).mp ⟨(hs_r_meas.norm.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, ENNReal.toReal_ofReal hq0.le]
      exact (lintegral_mono_ae ((hs_r_ae_eq.and hs_r_nn).mono fun ω ⟨heq, hnn⟩ ↦ by
        dsimp only at heq
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg hnn, ← ENNReal.ofReal_rpow_of_nonneg hnn hq0.le, heq,
          ← ENNReal.rpow_mul, show (2 : ℝ) * q = p by dsimp only [q]; ring]
        exact ENNReal.rpow_le_rpow (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar M ℱ μ N ω)
          hp0.le)).trans_lt hs_p
    have hS_r_int : Integrable (fun ω ↦ S_r ω ^ q) μ := by
      have h1 := (integrable_norm_rpow_iff hS_r_meas.aestronglyMeasurable hq_ne0
        ENNReal.ofReal_ne_top).mpr hS_r_Lq
      rw [ENNReal.toReal_ofReal hq0.le] at h1
      exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hS_r_nn ω)])
    have hs_r_int : Integrable (fun ω ↦ s_r ω ^ q) μ := by
      have h1 := (integrable_norm_rpow_iff hs_r_meas.aestronglyMeasurable hq_ne0
        ENNReal.ofReal_ne_top).mpr hs_r_Lq
      rw [ENNReal.toReal_ofReal hq0.le] at h1
      exact h1.congr (hs_r_nn.mono fun ω hnn ↦ by dsimp only; rw [Real.norm_of_nonneg hnn])
    have hYstar_int : Integrable (fun ω ↦ Ystar ω ^ q) μ := by
      have hY_le : Ystar ≤ᵐ[μ] fun ω ↦ S_r ω + s_r ω := by
        filter_upwards [hce_nn] with ω hce
        simpa only [Ystar, Pi.partialSups_apply] using
          partialSups_le (fun k ↦ |Y k ω|) N (S_r ω + s_r ω) fun k hk ↦ by
            have hqv_k : quadraticVariation M k ω ≤ S_r ω := by
              dsimp only [S_r]; rw [quadraticVariation_def, quadraticVariation_def]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
                fun _ _ _ ↦ sq_nonneg _
            have hcv_nn_k : 0 ≤ condQuadVarReal M ℱ μ k ω :=
              Finset.sum_nonneg fun j hj ↦ hce j (Finset.mem_range.mpr
                ((Finset.mem_range.mp hj).trans_le hk))
            have hcv_k : condQuadVarReal M ℱ μ k ω ≤ s_r ω := by
              change ∑ j ∈ Finset.range k, _ ≤ ∑ j ∈ Finset.range N, _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
                fun j hj _ ↦ hce j hj
            dsimp only [Y]; rw [abs_sub_le_iff]
            constructor <;> linarith [quadraticVariation_nonneg M k ω]
      have hY_nn : ∀ ω, 0 ≤ Ystar ω := fun ω ↦
        (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |Y k ω'|) (Nat.zero_le N) ω)
      have hY_Lq : MemLp Ystar (ENNReal.ofReal q) μ :=
        (hS_r_Lq.add hs_r_Lq).mono' hYstar_meas.aestronglyMeasurable (hY_le.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (hY_nn ω), Pi.add_apply]; exact hω)
      have h1 := (integrable_norm_rpow_iff hYstar_meas.aestronglyMeasurable hq_ne0
        ENNReal.ofReal_ne_top).mpr hY_Lq
      rw [ENNReal.toReal_ofReal hq0.le] at h1
      exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hY_nn ω)])
    have hqvY_ae : ∀ᵐ ω ∂μ, Real.sqrt (quadraticVariation Y N ω) ≤
        Real.sqrt 2 * (D ω * Real.sqrt (S_r ω) + s_r ω) := by
      filter_upwards [hdiff_ae, hce_nn, hs_r_nn] with ω hdiff hce hsnn
      have hqv_le : quadraticVariation Y N ω ≤ 2 * (D ω * Real.sqrt (S_r ω) + s_r ω) ^ 2 := by
        rw [quadraticVariation_def]
        have hterm : ∀ k ∈ Finset.range N, ‖Y (k + 1) ω - Y k ω‖ ^ 2 ≤
            2 * (M (k + 1) ω - M k ω) ^ 4 +
              2 * μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ^ 2 := fun k _ ↦ by
          have hd : Y (k + 1) ω - Y k ω = (M (k + 1) ω - M k ω) ^ 2 -
              μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω := by
            simp only [Y, quadraticVariation_def, condQuadVarReal, Finset.sum_range_succ,
              Real.norm_eq_abs, sq_abs]
            ring
          rw [Real.norm_eq_abs, sq_abs, hd]
          nlinarith [sq_nonneg ((M (k + 1) ω - M k ω) ^ 2 +
            μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω)]
        have h1 : ∑ k ∈ Finset.range N, (M (k + 1) ω - M k ω) ^ 4 ≤ D ω ^ 2 * S_r ω := by
          dsimp only [S_r]; rw [quadraticVariation_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hdk : (M (k + 1) ω - M k ω) ^ 2 ≤ D ω ^ 2 := by
            rw [← sq_abs (M (k + 1) ω - M k ω)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdiff k hk) 2
          calc (M (k + 1) ω - M k ω) ^ 4
              = (M (k + 1) ω - M k ω) ^ 2 * (M (k + 1) ω - M k ω) ^ 2 := by ring
            _ ≤ D ω ^ 2 * (M (k + 1) ω - M k ω) ^ 2 :=
                mul_le_mul_of_nonneg_right hdk (sq_nonneg _)
            _ = D ω ^ 2 * ‖M (k + 1) ω - M k ω‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        have h2 : ∑ k ∈ Finset.range N,
            μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ^ 2 ≤ s_r ω ^ 2 :=
          finset_sum_sq_le_sq_sum (Finset.range N) hce
        have h3 : (D ω * Real.sqrt (S_r ω)) ^ 2 + s_r ω ^ 2 ≤
            (D ω * Real.sqrt (S_r ω) + s_r ω) ^ 2 := by
          have : 0 ≤ 2 * (D ω * Real.sqrt (S_r ω)) * s_r ω :=
            mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (hD_nn ω) (Real.sqrt_nonneg _))) hsnn
          linarith [show (D ω * Real.sqrt (S_r ω) + s_r ω) ^ 2 =
            (D ω * Real.sqrt (S_r ω)) ^ 2 + s_r ω ^ 2 +
            2 * (D ω * Real.sqrt (S_r ω)) * s_r ω by ring]
        calc ∑ k ∈ Finset.range N, ‖Y (k + 1) ω - Y k ω‖ ^ 2
            ≤ ∑ k ∈ Finset.range N, (2 * (M (k + 1) ω - M k ω) ^ 4 +
                2 * μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ^ 2) :=
              Finset.sum_le_sum hterm
          _ = 2 * ∑ k ∈ Finset.range N, (M (k + 1) ω - M k ω) ^ 4 +
              2 * ∑ k ∈ Finset.range N, μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ 2 * (D ω ^ 2 * S_r ω) + 2 * s_r ω ^ 2 := by gcongr
          _ = 2 * ((D ω * Real.sqrt (S_r ω)) ^ 2 + s_r ω ^ 2) := by
              rw [mul_pow, Real.sq_sqrt (hS_r_nn ω)]; ring
          _ ≤ 2 * (D ω * Real.sqrt (S_r ω) + s_r ω) ^ 2 := by gcongr
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2)
        (add_nonneg (mul_nonneg (hD_nn ω) (Real.sqrt_nonneg _)) hsnn)), mul_pow,
        Real.sq_sqrt zero_le_two]
      exact Real.sqrt_le_sqrt hqv_le
    have hqvY_rpow_ae : ∀ᵐ ω ∂μ, quadraticVariation Y N ω ^ (q / 2) ≤
        2 ^ (q / 2) * 2 ^ (q - 1) * (D ω ^ q * Real.sqrt (S_r ω) ^ q + s_r ω ^ q) := by
      filter_upwards [hqvY_ae, hs_r_nn] with ω hω hsnn
      have h1 : quadraticVariation Y N ω ^ (q / 2) = Real.sqrt (quadraticVariation Y N ω) ^ q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (quadraticVariation_nonneg Y N ω)]; congr 1; ring
      have h2 := Real.rpow_le_rpow (Real.sqrt_nonneg _) hω hq0.le
      rw [Real.mul_rpow (Real.sqrt_nonneg _)
          (add_nonneg (mul_nonneg (hD_nn ω) (Real.sqrt_nonneg _)) hsnn),
        Real.sqrt_eq_rpow 2, ← Real.rpow_mul zero_le_two,
        show (1 / 2 : ℝ) * q = q / 2 by ring] at h2
      change Real.sqrt (quadraticVariation Y N ω) ^ q ≤
        (2 : ℝ) ^ (q / 2) * (D ω * Real.sqrt (S_r ω) + s_r ω) ^ q at h2
      have h3 := rpow_add_le_mul_rpow (mul_nonneg (hD_nn ω) (Real.sqrt_nonneg (S_r ω))) hsnn hq1.le
      rw [Real.mul_rpow (hD_nn ω) (Real.sqrt_nonneg (S_r ω))] at h3
      have h4 : (2 : ℝ) ^ (q / 2) * (D ω * Real.sqrt (S_r ω) + s_r ω) ^ q ≤
          2 ^ (q / 2) * 2 ^ (q - 1) * (D ω ^ q * Real.sqrt (S_r ω) ^ q + s_r ω ^ q) := by
        calc (2 : ℝ) ^ (q / 2) * (D ω * Real.sqrt (S_r ω) + s_r ω) ^ q
            ≤ 2 ^ (q / 2) * (2 ^ (q - 1) * (D ω ^ q * Real.sqrt (S_r ω) ^ q + s_r ω ^ q)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 2 ^ (q / 2) * 2 ^ (q - 1) * (D ω ^ q * Real.sqrt (S_r ω) ^ q + s_r ω ^ q) := by
              ring
      exact h1.trans_le (h2.trans h4)
    have hDS_int : Integrable (fun ω ↦ D ω ^ q * Real.sqrt (S_r ω) ^ q) μ := by
      have hsm : AEStronglyMeasurable (fun ω ↦ D ω ^ q * Real.sqrt (S_r ω) ^ q) μ :=
        ((hD_meas.pow_const q).mul ((Real.continuous_sqrt.measurable.comp hS_r_meas).pow_const q))
          |>.aestronglyMeasurable
      refine ((hD_int.const_mul (1 / 2)).add (hS_r_int.const_mul (1 / 2))).mono' hsm
        (.of_forall fun ω ↦ ?_)
      have ha2 : (D ω ^ q) ^ 2 = D ω ^ p := by
        rw [← Real.rpow_natCast (D ω ^ q) 2, ← Real.rpow_mul (hD_nn ω)]; congr 1
        dsimp only [q]; push_cast; ring
      have hb2 : (Real.sqrt (S_r ω) ^ q) ^ 2 = S_r ω ^ q := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (hS_r_nn ω)]
        congr 1; push_cast; ring
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hD_nn ω) q)
          (Real.rpow_nonneg (Real.sqrt_nonneg _) q))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (D ω ^ q - Real.sqrt (S_r ω) ^ q)]
    have hqvY_int : Integrable (fun ω ↦ quadraticVariation Y N ω ^ (q / 2)) μ := by
      have hsm : AEStronglyMeasurable (fun ω ↦ quadraticVariation Y N ω ^ (q / 2)) μ :=
        ((((hY_mg.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable).pow_const
          (q / 2)).aestronglyMeasurable
      exact ((hDS_int.add hs_r_int).const_mul (2 ^ (q / 2) * 2 ^ (q - 1))).mono' hsm
        (hqvY_rpow_ae.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg Y N ω) _)]
          exact hω)
    have hbdg := hY_mg.integral_partialSups_abs_rpow_le_quadraticVariation (.of_forall hY0)
      hq1.le N hqvY_int
    have hSr_split : ∫ ω, S_r ω ^ q ∂μ ≤
        2 ^ (q - 1) * ∫ ω, Ystar ω ^ q ∂μ + 2 ^ (q - 1) * ∫ ω, s_r ω ^ q ∂μ := by
      rw [← mul_add, ← integral_add hYstar_int hs_r_int, ← integral_const_mul]
      refine integral_mono_ae hS_r_int ((hYstar_int.add hs_r_int).const_mul _)
        (hs_r_nn.mono fun ω hsnn ↦ ?_)
      have hYN_le : S_r ω ≤ Ystar ω + s_r ω := by
        have hY_le_N : |Y N ω| ≤ Ystar ω := le_partialSups_of_le (fun k ω' ↦ |Y k ω'|) le_rfl ω
        have : S_r ω = Y N ω + s_r ω := by dsimp only [Y, S_r, s_r]; ring
        linarith [le_abs_self (Y N ω)]
      have hY_nn : 0 ≤ Ystar ω :=
        (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |Y k ω'|) (Nat.zero_le N) ω)
      exact (Real.rpow_le_rpow (hS_r_nn ω) hYN_le hq0.le).trans
        (rpow_add_le_mul_rpow hY_nn hsnn hq1.le)
    have hqvY_int_le : ∫ ω, quadraticVariation Y N ω ^ (q / 2) ∂μ ≤
        2 ^ (q / 2) * 2 ^ (q - 1) *
          (∫ ω, D ω ^ q * Real.sqrt (S_r ω) ^ q ∂μ + ∫ ω, s_r ω ^ q ∂μ) := by
      rw [← integral_add hDS_int hs_r_int, ← integral_const_mul]
      exact integral_mono_ae hqvY_int ((hDS_int.add hs_r_int).const_mul _) hqvY_rpow_ae
    have hK_eq : 2 ^ (q - 1) * Cq * (2 ^ (q / 2) * 2 ^ (q - 1)) = K := by
      dsimp only [K, Cq, q]
      have hpow : (2 : ℝ) ^ (p / 2 - 1) * ((2 : ℝ) ^ (p / 2 / 2) * (2 : ℝ) ^ (p / 2 - 1)) =
          (2 : ℝ) ^ (5 * p / 4 - 2) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
      linear_combination Cq * hpow
    have hAM_int : K * ∫ ω, D ω ^ q * Real.sqrt (S_r ω) ^ q ∂μ ≤
        (1 / 2) * ∫ ω, S_r ω ^ q ∂μ + (1 / 2) * K ^ 2 * ∫ ω, D ω ^ p ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hS_r_int.const_mul _) (hD_int.const_mul _)]
      refine integral_mono (hDS_int.const_mul K) ((hS_r_int.const_mul _).add
        (hD_int.const_mul _)) fun ω ↦ ?_
      have ha2 : (Real.sqrt (S_r ω) ^ q) ^ 2 = S_r ω ^ q := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (hS_r_nn ω)]
        congr 1; push_cast; ring
      have hb2 : (D ω ^ q) ^ 2 = D ω ^ p := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hD_nn ω)]; congr 1
        dsimp only [q]; push_cast; ring
      nlinarith [sq_nonneg (Real.sqrt (S_r ω) ^ q - K * D ω ^ q)]
    have hI_bound : ∫ ω, S_r ω ^ q ∂μ ≤
        2 * (K + (2 : ℝ) ^ (p / 2 - 1)) * ∫ ω, s_r ω ^ q ∂μ + K ^ 2 * ∫ ω, D ω ^ p ∂μ := by
      have h1 : 2 ^ (q - 1) * ∫ ω, Ystar ω ^ q ∂μ ≤
          K * ∫ ω, D ω ^ q * Real.sqrt (S_r ω) ^ q ∂μ + K * ∫ ω, s_r ω ^ q ∂μ := by
        calc 2 ^ (q - 1) * ∫ ω, Ystar ω ^ q ∂μ
            ≤ 2 ^ (q - 1) * (Cq * ∫ ω, quadraticVariation Y N ω ^ (q / 2) ∂μ) :=
              mul_le_mul_of_nonneg_left hbdg (by positivity)
          _ ≤ 2 ^ (q - 1) * (Cq * (2 ^ (q / 2) * 2 ^ (q - 1) *
                (∫ ω, D ω ^ q * Real.sqrt (S_r ω) ^ q ∂μ + ∫ ω, s_r ω ^ q ∂μ))) := by gcongr
          _ = K * ∫ ω, D ω ^ q * Real.sqrt (S_r ω) ^ q ∂μ + K * ∫ ω, s_r ω ^ q ∂μ := by
              rw [← hK_eq]; ring
      dsimp only [q] at hSr_split h1 ⊢; linarith
    have hLHS : ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ =
        ENNReal.ofReal (∫ ω, S_r ω ^ q ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hS_r_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (hS_r_nn ω) q)]
      refine lintegral_congr fun ω ↦ ?_
      rw [martingaleQuadVarUpTo_def, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (hS_r_nn ω),
        show (1 / 2 : ℝ) * p = q by dsimp only [q]; ring]
    have hs_r_le : ENNReal.ofReal (∫ ω, s_r ω ^ q ∂μ) ≤
        ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hs_r_int
        (hs_r_nn.mono fun ω hnn ↦ Real.rpow_nonneg hnn q)]
      refine lintegral_mono_ae ((hs_r_ae_eq.and hs_r_nn).mono fun ω ⟨heq, hnn⟩ ↦ ?_)
      dsimp only at heq
      rw [← ENNReal.ofReal_rpow_of_nonneg hnn hq0.le, heq, ← ENNReal.rpow_mul,
        show (2 : ℝ) * q = p by dsimp only [q]; ring]
      exact ENNReal.rpow_le_rpow (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar M ℱ μ N ω)
        hp0.le
    have hD_le : ENNReal.ofReal (∫ ω, D ω ^ p ∂μ) ≤ ∫⁻ ω, martingaleMaxJump M ω ^ p ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hD_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (hD_nn ω) p)]
      refine lintegral_mono_ae (hd_ae_lt.mono fun ω hω ↦ ?_)
      rw [← ENNReal.ofReal_rpow_of_nonneg (hD_nn ω) hp0.le, ENNReal.ofReal_toReal hω.ne]
    rw [hLHS]; refine (ENNReal.ofReal_le_ofReal hI_bound).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg_of_ae
          (hs_r_nn.mono fun ω hnn ↦ Real.rpow_nonneg hnn q)))
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ Real.rpow_nonneg (hD_nn ω) p)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
  set A : ℝ := max (2 * (K + (2 : ℝ) ^ (p / 2 - 1))) (K ^ 2)
  have hA_pos : 0 < A := lt_of_lt_of_le (sq_pos_of_pos hK_pos) (le_max_right _ _)
  have hS_rpow_le : ∫⁻ ω, martingaleQuadVar M ω ^ p ∂μ ≤
      ENNReal.ofReal (2 * A) * (eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) +
        eMartingaleJumpNorm M (ENNReal.ofReal p) μ) ^ p := by
    have hN_le' : ∀ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ ≤
        ENNReal.ofReal A * (∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ +
          ∫⁻ ω, martingaleMaxJump M ω ^ p ∂μ) := fun N ↦ (hN_le N).trans (by
      have hA1 : 2 * (K + (2 : ℝ) ^ (p / 2 - 1)) ≤ A :=
        le_max_left (2 * (K + (2 : ℝ) ^ (p / 2 - 1))) (K ^ 2)
      have hA2 : K ^ 2 ≤ A := le_max_right (2 * (K + (2 : ℝ) ^ (p / 2 - 1))) (K ^ 2)
      rw [mul_add (ENNReal.ofReal A)]
      exact add_le_add
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA1) _)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA2) _))
    have hs_norm_eq : ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ =
        eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ^ p := by
      rw [eMartingaleHardysNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
        ENNReal.ofReal_ne_top (aestronglyMeasurable_martingaleCondQuadVar M ℱ μ),
        ENNReal.toReal_ofReal hp0.le]
      simp_rw [eNorm_eq_self]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hd_norm_eq : ∫⁻ ω, martingaleMaxJump M ω ^ p ∂μ =
        eMartingaleJumpNorm M (ENNReal.ofReal p) μ ^ p := by
      rw [eMartingaleJumpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
        ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaxJump,
        ENNReal.toReal_ofReal hp0.le]
      simp_rw [eNorm_eq_self]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hS_sup]; refine (iSup_le hN_le').trans ?_
    rw [hs_norm_eq, hd_norm_eq, ENNReal.ofReal_mul zero_le_two,
      mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal A), mul_assoc]
    refine mul_le_mul_right ?_ (ENNReal.ofReal A)
    rw [show ENNReal.ofReal 2 = 2 by norm_num, two_mul]
    exact add_le_add (ENNReal.rpow_le_rpow le_self_add hp0.le)
      (ENNReal.rpow_le_rpow le_add_self hp0.le)
  rw [eMartingaleHardySNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar, ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow hS_rpow_le (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one, hardySpaceBurkholderRosenthalConst_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)]

/-- **Maximal Burkholder–Rosenthal inequality ($2 \le p < \infty$)**: for every martingale `M` with
`M 0 =ᵐ[μ] 0`, $\|M^*\|_p \le C_p^{1/p}\,C_p^{\mathrm{BR}}\,\bigl(\|s(M)\|_p + \|d^*(M)\|_p\bigr)$.
-/
theorem Martingale.eMartingaleHardyMaxNorm_le_burkholderRosenthal [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 2 ≤ p) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (discreteBdgConst p) ^ (1 / p) *
        ENNReal.ofReal (hardySpaceBurkholderRosenthalConst p) *
        (eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) +
          eMartingaleJumpNorm M (ENNReal.ofReal p) μ) := by
  have h1 := hM.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm hM0 (by linarith)
  have h2 := hM.eMartingaleHardySNorm_le_burkholderRosenthal hp
  exact (h1.trans (by gcongr)).trans_eq (mul_assoc _ _ _).symm

/-- **Converse Burkholder–Rosenthal inequality ($2 \le p < \infty$)**: for every adapted process
`f`, $\|s(f)\|_p + \|d^*(f)\|_p \le ((p / 2)^{1/2} + 1)\,\|S(f)\|_p$. -/
theorem StronglyAdapted.eMartingaleHardysNorm_add_jump_le_eMartingaleHardySNorm
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) {p : ℝ} (hp : 2 ≤ p) :
    eMartingaleHardysNorm f ℱ μ (ENNReal.ofReal p) + eMartingaleJumpNorm f (ENNReal.ofReal p) μ ≤
      (ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ) + 1) * eMartingaleHardySNorm f (ENNReal.ofReal p) μ :=
  (add_le_add (eMartingaleHardysNorm_le_eMartingaleHardySNorm_of_two_le hf hp)
    (eMartingaleJumpNorm_le_eMartingaleHardySNorm hf (ENNReal.ofReal p))).trans_eq
    (by rw [add_mul, one_mul])

end BurkholderRosenthal

/-! ### 2. Regular-filtration Lemma 2.20 embeddings and 5-way equivalence ($0 < p < \infty$) -/

section RegularFiveWay

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma regular_predControl_of_quadBound [IsFiniteMeasure μ] {R : ℝ}
    (hReg : ℱ.IsRegular μ R) {p : ℝ} (hp0 : 0 < p) {X : ℕ → Ω → ℝ≥0∞} {U : Ω → ℝ≥0∞}
    (hX_m : ∀ k, Measurable[ℱ (k + 1)] (X k)) (hU_sm : AEStronglyMeasurable U μ)
    (hU_bound : ∫⁻ ω, ⨆ k : ℕ, extCondExp (ℱ k) μ (fun ω' ↦ X k ω' ^ p) ω ∂μ ≤
      2 * ∫⁻ ω, U ω ^ p ∂μ) :
    ∃ ϱ : ℕ → Ω → ℝ≥0∞, IsPredictableControl ℱ ϱ ∧ (∀ n : ℕ, X n ≤ᵐ[μ] ϱ n) ∧
      eLpNorm (predictableControlLim ϱ) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (2 * R) ^ (1 / p) * eLpNorm U (ENNReal.ofReal p) μ := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  let E : ℕ → Ω → ℝ≥0∞ := fun k ↦ extCondExp (ℱ k) μ (fun ω' ↦ X k ω' ^ p)
  let ϱ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal R ^ (1 / p) * ⨆ k ∈ Finset.Iic n, E k ω ^ (1 / p)
  have hϱ_pred : IsPredictableControl ℱ ϱ :=
    ⟨fun n ↦ Measurable.const_mul (Measurable.biSup _ (Finset.countable_toSet _) fun k hk ↦
        ((measurable_extCondExp (ℱ k) μ _).mono (ℱ.mono (Finset.mem_Iic.mp hk))
          le_rfl).pow_const (1 / p)) _,
      fun ω _ _ hmn ↦ mul_le_mul_right (biSup_mono (Finset.Iic_subset_Iic.mpr hmn)) _⟩
  have hϱ_ctrl : ∀ n : ℕ, X n ≤ᵐ[μ] ϱ n := fun n ↦ by
    have hreg := hReg.ae_le_extCondExp ((hX_m n).pow_const p)
    refine hreg.mono fun ω hω ↦ ?_
    have h1 := ENNReal.rpow_le_rpow hω (one_div_nonneg.mpr hp0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)] at h1
    exact h1.trans (mul_le_mul_right
      (le_biSup (fun k ↦ E k ω ^ (1 / p)) (Finset.mem_Iic.mpr le_rfl)) _)
  refine ⟨ϱ, hϱ_pred, hϱ_ctrl, ?_⟩
  have hlim_eq : ∀ ω, predictableControlLim ϱ ω ^ p = ENNReal.ofReal R * ⨆ k : ℕ, E k ω :=
    fun ω ↦ by
    have hsup_eq : (⨆ n : ℕ, ⨆ k ∈ Finset.Iic n, E k ω ^ (1 / p)) = ⨆ k : ℕ, E k ω ^ (1 / p) :=
      le_antisymm (iSup_le fun _ ↦ iSup₂_le fun k _ ↦ le_iSup (fun j ↦ E j ω ^ (1 / p)) k)
        (iSup_le fun k ↦ le_iSup_of_le k (le_biSup (fun j ↦ E j ω ^ (1 / p))
          (Finset.mem_Iic.mpr le_rfl)))
    rw [predictableControlLim_def]
    simp only [ϱ, ← ENNReal.mul_iSup]
    rw [hsup_eq, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.iSup_rpow_of_nonneg hp0.le]
    congr 1; refine iSup_congr fun k ↦ ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hϱ_pred.aestronglyMeasurable_lim,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hU_sm,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_eq_self, hlim_eq]
  have hlint : ∫⁻ ω, ENNReal.ofReal R * ⨆ k : ℕ, E k ω ∂μ ≤
      ENNReal.ofReal (2 * R) * ∫⁻ ω, U ω ^ p ∂μ := by
    rw [lintegral_const_mul'' _ (AEMeasurable.iSup fun k ↦
      ((measurable_extCondExp (ℱ k) μ _).mono (ℱ.le k) le_rfl).aemeasurable)]
    refine (by gcongr : ENNReal.ofReal R * ∫⁻ ω, ⨆ k : ℕ, E k ω ∂μ ≤
      ENNReal.ofReal R * (2 * ∫⁻ ω, U ω ^ p ∂μ)).trans_eq ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal R) 2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two]
  exact (ENNReal.rpow_le_rpow hlint (one_div_nonneg.mpr hp0.le)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le))

/-- Under an $R$-regular filtration, $\|f\|_{\mathcal{Q}_p} \le (2 R)^{1/p}\,\|f\|_{H_p^S}$ for
every adapted process `f` and every $0 < p < \infty$ (via the conditional maximal bound). -/
theorem StronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular_quadVar [IsFiniteMeasure μ] {R : ℝ}
    {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardyQNorm f ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (2 * R) ^ (1 / p) * eMartingaleHardySNorm f (ENNReal.ofReal p) μ := by
  obtain ⟨ϱ, hϱ_pred, hϱ_ctrl, hnorm⟩ := regular_predControl_of_quadBound hReg hp0
    (fun k ↦ hf.measurable_martingaleQuadVarUpTo (k + 1)) hf.aestronglyMeasurable_martingaleQuadVar
    (hf.lintegral_iSup_extCondExp_quadVar_rpow_le hp0)
  rw [eMartingaleHardyQNorm_def, eMartingaleHardySNorm_def]
  exact (iInf₂_le ϱ ⟨hϱ_pred, hϱ_ctrl⟩).trans hnorm

/-- Under an $R$-regular filtration, $\|f\|_{\mathcal{P}_p} \le (2 R)^{1/p}\,\|f\|_{H_p^*}$ for
every adapted process `f` and every $0 < p < \infty$ (via the conditional maximal bound). -/
theorem StronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular_max [IsFiniteMeasure μ] {R : ℝ}
    {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardyPNorm f ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (2 * R) ^ (1 / p) * eMartingaleHardyMaxNorm f (ENNReal.ofReal p) μ := by
  obtain ⟨ϱ, hϱ_pred, hϱ_ctrl, hnorm⟩ := regular_predControl_of_quadBound hReg hp0
    (fun k ↦ by let _ : MeasurableSpace Ω := ℱ (k + 1); exact (hf (k + 1)).measurable.eNorm)
    hf.aestronglyMeasurable_martingaleMaximal
    (hf.lintegral_iSup_extCondExp_norm_rpow_le hp0)
  rw [eMartingaleHardyPNorm_def, eMartingaleHardyMaxNorm_def]
  exact (iInf₂_le ϱ ⟨hϱ_pred, hϱ_ctrl⟩).trans hnorm

/-- Under $R$-regularity, $\|M\|_{H_p^s} \lesssim_{p, R} \|M\|_{H_p^S}$ across the full range
$0 < p < \infty$. -/
theorem Martingale.eMartingaleHardysNorm_le_of_isRegular_quadVar [IsFiniteMeasure μ] {R : ℝ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hReg : ℱ.IsRegular μ R) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (2 * R) ^ (1 / p) *
        eMartingaleHardySNorm M (ENNReal.ofReal p) μ :=
  ((hM.eMartingaleHardysNorm_le_eMartingaleHardyQNorm hp0).trans (by
    gcongr
    exact hM.stronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular_quadVar hReg hp0)).trans_eq
    (mul_assoc _ _ _).symm

/-- Under $R$-regularity, $\|M\|_{H_p^S} \lesssim_{p, R} \|M\|_{H_p^*}$ for every martingale `M`
with `M 0 =ᵐ[μ] 0` across the full range $0 < p < \infty$ (including $0 < p < 1$). -/
theorem Martingale.eMartingaleHardySNorm_le_of_isRegular_max [IsFiniteMeasure μ] {R : ℝ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) (hReg : ℱ.IsRegular μ R)
    {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (discreteLowerBdgConst p)) *
        ENNReal.ofReal (2 * R) ^ (1 / p) *
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ :=
  ((hM.eMartingaleHardySNorm_le_eMartingaleHardyPNorm hM0 hp0).trans (by
    gcongr; exact hM.stronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular_max hReg hp0)).trans_eq
    (mul_assoc _ _ _).symm

/-- Under $R$-regularity, $\|M\|_{H_p^s} \lesssim_{p, R} \|M\|_{H_p^*}$ for every martingale `M`
with `M 0 =ᵐ[μ] 0` across the full range $0 < p < \infty$. -/
theorem Martingale.eMartingaleHardysNorm_le_of_isRegular_max [IsFiniteMeasure μ] {R : ℝ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) (hReg : ℱ.IsRegular μ R)
    {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (discreteLowerBdgConst p)) *
        ENNReal.ofReal (2 * R) ^ (1 / p) *
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ :=
  ((hM.eMartingaleHardysNorm_le_eMartingaleHardyPNorm hM0 hp0).trans (by
    gcongr; exact hM.stronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular_max hReg hp0)).trans_eq
    (mul_assoc _ _ _).symm

/-- Under $R$-regularity, $\|M\|_{\mathcal{Q}_p} \lesssim_{p, R} \|M\|_{H_p^*}$ for every
martingale `M` with `M 0 =ᵐ[μ] 0` across the full range $0 < p < \infty$. -/
theorem Martingale.eMartingaleHardyQNorm_le_of_isRegular_max [IsFiniteMeasure μ] {R : ℝ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) (hReg : ℱ.IsRegular μ R)
    {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal R ^ (1 / 2 : ℝ) *
        ((if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
          else ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (discreteLowerBdgConst p)) *
          ENNReal.ofReal (2 * R) ^ (1 / p)) *
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ :=
  ((hM.stronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular hReg _).trans (by
    gcongr; exact hM.eMartingaleHardysNorm_le_of_isRegular_max hM0 hReg hp0)).trans_eq
    (mul_assoc _ _ _).symm

/-- Under $R$-regularity, $\|M\|_{\mathcal{P}_p} \lesssim_{p, R} \|M\|_{H_p^S}$ for every
martingale `M` with `M 0 =ᵐ[μ] 0` across the full range $0 < p < \infty$. -/
theorem Martingale.eMartingaleHardyPNorm_le_of_isRegular_quadVar [IsFiniteMeasure μ] {R : ℝ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) (hReg : ℱ.IsRegular μ R)
    {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (2 * R) ^ (1 / p) *
        ((if p < 2 then ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p)
          else ENNReal.ofReal (discreteBdgConst p) ^ (1 / p)) *
          ENNReal.ofReal (2 * R) ^ (1 / p)) *
        eMartingaleHardySNorm M (ENNReal.ofReal p) μ := by
  calc eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p)
      ≤ ENNReal.ofReal (2 * R) ^ (1 / p) * eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ :=
        hM.stronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular_max hReg hp0
    _ ≤ ENNReal.ofReal (2 * R) ^ (1 / p) *
          ((if p < 2 then ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p)
            else ENNReal.ofReal (discreteBdgConst p) ^ (1 / p)) *
            (ENNReal.ofReal (2 * R) ^ (1 / p) *
              eMartingaleHardySNorm M (ENNReal.ofReal p) μ)) := by
        gcongr
        exact (hM.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm hM0 hp0).trans (by
          gcongr; exact hM.stronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular_quadVar hReg hp0)
    _ = _ := by ring

/-- Explicit uniform 5-way equivalence constant $C_{p, R}^{\mathrm{reg}} \ge 1$ on $R$-regular
filtrations for all $0 < p < \infty$, obtained as the product of $\max(1, c_k)$ around the cycle
$H_p^s \to H_p^S \to \mathcal{Q}_p \to H_p^* \to \mathcal{P}_p \to H_p^s$. -/
@[expose] def regularFiveWayConst (p R : ℝ) : ℝ :=
  max 1 (R ^ (1 / 2 : ℝ)) *
    max 1 ((2 * R) ^ (1 / p)) *
    max 1 (if p < 2 then (1 + 8 / (2 - p)) ^ (1 / p) else discreteBdgConst p ^ (1 / p)) *
    max 1 ((2 * R) ^ (1 / p)) *
    max 1 (if p < 2 then (1 + 2 / (2 - p)) ^ (1 / p)
      else (p / 2) ^ (1 / 2 : ℝ) * discreteLowerBdgConst p)

theorem regularFiveWayConst_def (p R : ℝ) :
    regularFiveWayConst p R =
      max 1 (R ^ (1 / 2 : ℝ)) *
        max 1 ((2 * R) ^ (1 / p)) *
        max 1 (if p < 2 then (1 + 8 / (2 - p)) ^ (1 / p) else discreteBdgConst p ^ (1 / p)) *
        max 1 ((2 * R) ^ (1 / p)) *
        max 1 (if p < 2 then (1 + 2 / (2 - p)) ^ (1 / p)
          else (p / 2) ^ (1 / 2 : ℝ) * discreteLowerBdgConst p) := rfl

theorem one_le_regularFiveWayConst (p R : ℝ) : 1 ≤ regularFiveWayConst p R := by
  rw [regularFiveWayConst_def]
  have hmul : ∀ {x y : ℝ}, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun hx hy ↦ by nlinarith
  exact hmul (hmul (hmul (hmul (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (le_max_left _ _)) (le_max_left _ _)

theorem regularFiveWayConst_pos (p R : ℝ) : 0 < regularFiveWayConst p R :=
  zero_lt_one.trans_le (one_le_regularFiveWayConst p R)

/-- Five-tuple indexing the martingale Hardy space quasinorms:
`0 ↦ H_p^s`, `1 ↦ H_p^S`, `2 ↦ 𝒬_p`, `3 ↦ H_p^*`, `4 ↦ 𝒫_p`. -/
@[expose] def hardyFiveNorm (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ℝ≥0∞) : Fin 5 → ℝ≥0∞ :=
  ![eMartingaleHardysNorm M ℱ μ p,
    eMartingaleHardySNorm M p μ,
    eMartingaleHardyQNorm M ℱ μ p,
    eMartingaleHardyMaxNorm M p μ,
    eMartingaleHardyPNorm M ℱ μ p]

private lemma cycle_five_bound {N : Fin 5 → ℝ≥0∞} {m01 m12 m23 m34 m40 : ℝ}
    (hm01 : 1 ≤ m01) (hm12 : 1 ≤ m12) (hm23 : 1 ≤ m23) (hm34 : 1 ≤ m34) (hm40 : 1 ≤ m40)
    (h01 : N 1 ≤ ENNReal.ofReal m01 * N 0) (h12 : N 2 ≤ ENNReal.ofReal m12 * N 1)
    (h23 : N 3 ≤ ENNReal.ofReal m23 * N 2) (h34 : N 4 ≤ ENNReal.ofReal m34 * N 3)
    (h40 : N 0 ≤ ENNReal.ofReal m40 * N 4) :
    ∀ i j : Fin 5, N i ≤ ENNReal.ofReal (m01 * m12 * m23 * m34 * m40) * N j := by
  let c : Fin 5 → ℝ≥0∞ := fun a ↦ match a with
    | 0 => ENNReal.ofReal m01
    | 1 => ENNReal.ofReal m12
    | 2 => ENNReal.ofReal m23
    | 3 => ENNReal.ofReal m34
    | 4 => ENNReal.ofReal m40
  have hc1 : ∀ a : Fin 5, 1 ≤ c a := fun a ↦ by
    fin_cases a <;> dsimp only [c] <;> rw [← ENNReal.ofReal_one] <;>
      exact ENNReal.ofReal_le_ofReal (by assumption)
  have hstep : ∀ a : Fin 5, N (a + 1) ≤ c a * N a := fun a ↦ by
    fin_cases a <;> simpa [c] using ‹_›
  have hprod_eq : ∏ a : Fin 5, c a = ENNReal.ofReal (m01 * m12 * m23 * m34 * m40) := by
    rw [Fin.prod_univ_five]
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hwalk : ∀ (k : ℕ) (j : Fin 5), k < 5 →
      N (j + Fin.ofNat 5 k) ≤ (∏ a : Fin 5, c a) * N j := fun k j hk ↦ by
    have hrec : ∀ m : ℕ, N (j + Fin.ofNat 5 m) ≤
        (∏ r ∈ Finset.range m, c (j + Fin.ofNat 5 r)) * N j := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hstep (j + Fin.ofNat 5 m)
        have hsucc : j + Fin.ofNat 5 m + 1 = j + Fin.ofNat 5 (m + 1) := by
          ext; simp [Fin.val_add]; omega
        rw [hsucc] at h1
        refine h1.trans ((by gcongr : c (j + Fin.ofNat 5 m) * N (j + Fin.ofNat 5 m) ≤
          c (j + Fin.ofNat 5 m) *
            ((∏ r ∈ Finset.range m, c (j + Fin.ofNat 5 r)) * N j)).trans_eq ?_)
        rw [Finset.prod_range_succ]; ring
    refine (hrec k).trans ?_
    gcongr
    have hinj : ∀ r₁ ∈ Finset.range k, ∀ r₂ ∈ Finset.range k,
        j + Fin.ofNat 5 r₁ = j + Fin.ofNat 5 r₂ → r₁ = r₂ := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have h1 := congrArg Fin.val (add_left_cancel heq)
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt ((Finset.mem_range.mp hr₁).trans hk),
        Nat.mod_eq_of_lt ((Finset.mem_range.mp hr₂).trans hk)] using h1
    rw [← Finset.prod_image (f := c) hinj]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun a _ _ ↦ hc1 a
  intro i j
  have hdiff := hwalk (i - j).val j (i - j).isLt
  have hij : j + Fin.ofNat 5 (i - j).val = i := by
    ext; simp [Fin.val_add, Fin.val_sub]; omega
  rwa [hij, hprod_eq] at hdiff

/-- **Complete 5-way Hardy space equivalence on regular filtrations** ($0 < p < \infty$):
on any $R$-regular filtration, every martingale `M` with `M 0 =ᵐ[μ] 0` satisfies pairwise uniform
norm comparability $N_i \le C_{p, R}^{\mathrm{reg}}\, N_j$ and mutual finiteness
$N_i < \infty \iff N_j < \infty$ across all five spaces $H_p^s$, $H_p^S$, $\mathcal{Q}_p$,
$H_p^*$, and $\mathcal{P}_p$. -/
theorem Martingale.regular_hardy_five_way_equiv [IsFiniteMeasure μ] {R : ℝ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) (hReg : ℱ.IsRegular μ R)
    {p : ℝ} (hp0 : 0 < p) :
    (∀ i j : Fin 5,
      hardyFiveNorm M ℱ μ (ENNReal.ofReal p) i ≤
        ENNReal.ofReal (regularFiveWayConst p R) * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) j) ∧
    (∀ i j : Fin 5,
      hardyFiveNorm M ℱ μ (ENNReal.ofReal p) i < ⊤ ↔
        hardyFiveNorm M ℱ μ (ENNReal.ofReal p) j < ⊤) := by
  let c01 := max 1 (R ^ (1 / 2 : ℝ))
  let c12 := max 1 ((2 * R) ^ (1 / p))
  let c23 := max 1 (if p < 2 then (1 + 8 / (2 - p)) ^ (1 / p) else discreteBdgConst p ^ (1 / p))
  let c34 := max 1 ((2 * R) ^ (1 / p))
  let c40 := max 1 (if p < 2 then (1 + 2 / (2 - p)) ^ (1 / p)
    else (p / 2) ^ (1 / 2 : ℝ) * discreteLowerBdgConst p)
  have h01 : hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 1 ≤
      ENNReal.ofReal c01 * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 0 := by
    change eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal c01 * eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p)
    refine (hM.stronglyAdapted.eMartingaleHardySNorm_le_of_isRegular hReg _).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hReg.1.le (by norm_num)]
    gcongr; exact le_max_right _ _
  have h12 : hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 2 ≤
      ENNReal.ofReal c12 * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 1 := by
    change eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal c12 * eMartingaleHardySNorm M (ENNReal.ofReal p) μ
    refine (hM.stronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular_quadVar hReg hp0).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hReg.1]) (one_div_nonneg.mpr hp0.le)]
    gcongr; exact le_max_right _ _
  have h23 : hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 3 ≤
      ENNReal.ofReal c23 * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 2 := by
    change eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal c23 * eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p)
    refine (hM.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm hM0 hp0).trans ?_
    gcongr
    dsimp only [c23]; split_ifs with hlt
    · have h2p : 0 < 2 - p := sub_pos.mpr hlt
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · rw [ENNReal.ofReal_rpow_of_nonneg (discreteBdgConst_pos p).le (one_div_nonneg.mpr hp0.le)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have h34 : hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 4 ≤
      ENNReal.ofReal c34 * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 3 := by
    change eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal c34 * eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ
    refine (hM.stronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular_max hReg hp0).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hReg.1]) (one_div_nonneg.mpr hp0.le)]
    gcongr; exact le_max_right _ _
  have h40 : hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 0 ≤
      ENNReal.ofReal c40 * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) 4 := by
    change eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal c40 * eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p)
    refine (hM.eMartingaleHardysNorm_le_eMartingaleHardyPNorm hM0 hp0).trans ?_
    gcongr
    dsimp only [c40]; split_ifs with hlt
    · have h2p : 0 < 2 - p := sub_pos.mpr hlt
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hbound : ∀ i j : Fin 5, hardyFiveNorm M ℱ μ (ENNReal.ofReal p) i ≤
      ENNReal.ofReal (regularFiveWayConst p R) * hardyFiveNorm M ℱ μ (ENNReal.ofReal p) j :=
    cycle_five_bound (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) h01 h12 h23 h34 h40
  refine ⟨hbound, fun i j ↦ ⟨fun hj ↦ ?_, fun hi ↦ ?_⟩⟩
  · exact (hbound j i).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj)
  · exact (hbound i j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi)

end RegularFiveWay

/-! ### 3. Fair-coin and biased-coin witnesses on `Bool` -/

section Witnesses

private lemma eLpNorm_eq_one_of_enorm_ae_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ≥0∞} (hg_sm : AEStronglyMeasurable g μ)
    (hg1 : g =ᵐ[μ] 1) {p : ℝ} (hp0 : 0 < p) : eLpNorm g (ENNReal.ofReal p) μ = 1 := by
  have h1 : eLpNorm (fun _ : Ω ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal p) μ = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top aestronglyMeasurable_const, ENNReal.toReal_ofReal hp0.le]
    simp [measure_univ]
  exact (eLpNorm_congr_eNorm_ae hg_sm aestronglyMeasurable_const (hg1.mono fun ω hω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]; exact hω)).trans h1

/-- **Fair-coin five-way equivalence and Burkholder–Rosenthal witness on `Bool`**:
for `fairCoinWalk` under `fairCoinFiltration` and the fair Bernoulli measure across all regimes
$p \in \{1/2, 1, 3/2, 2, 3\}$, all five Hardy quasinorms ($H_p^s$, $H_p^S$, $H_p^*$,
$\mathcal{Q}_p$, $\mathcal{P}_p$) and the jump norm $\|d^*\|_p$ equal `1` identically, and both
the 5-way regular equivalence and Burkholder–Rosenthal hold non-trivially. -/
theorem exists_fairCoin_regular_five_way_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧ ℱ.IsRegular μ 2 ∧
      ∀ p ∈ ({(1 / 2 : ℝ), (1 : ℝ), (3 / 2 : ℝ), (2 : ℝ), (3 : ℝ)} : Set ℝ),
        eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) = 1 ∧
        eMartingaleHardySNorm M (ENNReal.ofReal p) μ = 1 ∧
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ = 1 ∧
        eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) = 1 ∧
        eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) = 1 ∧
        eMartingaleJumpNorm M (ENNReal.ofReal p) μ = 1 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hS_eq : ∀ b, martingaleQuadVar fairCoinWalk b = 1 := fun b ↦ le_antisymm (iSup_le fun n ↦ by
    rw [martingaleQuadVarUpTo_def, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr ?_); rw [quadraticVariation_def]
    cases n with
    | zero => simp
    | succ _ =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
        cases b <;> simp [fairCoinWalk_succ]), zero_add]
      cases b <;> simp [fairCoinWalk_succ, fairCoinWalk_zero])
    (le_trans (by rw [martingaleQuadVarUpTo_def, quadraticVariation_def]; cases b <;>
      simp [fairCoinWalk_succ, fairCoinWalk_zero])
      (martingaleQuadVarUpTo_le_martingaleQuadVar _ 1 b))
  have hmax_eq : ∀ b, martingaleMaximal fairCoinWalk b = 1 := fun b ↦ le_antisymm
    (iSup_le fun k ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        cases k with
        | zero => simp [fairCoinWalk_zero]
        | succ _ => cases b <;> simp [fairCoinWalk_succ]))
    (le_trans (by cases b <;> simp [fairCoinWalk_succ]) (le_martingaleMaximal fairCoinWalk 1 b))
  have hd_eq : ∀ b, martingaleMaxJump fairCoinWalk b = 1 := fun b ↦ le_antisymm
    (iSup_le fun k ↦ by
      cases k with
      | zero => simp [martingaleDiff_zero]
      | succ k => cases k with
        | zero => cases b <;> simp [martingaleDiff_succ, fairCoinWalk_succ, fairCoinWalk_zero]
        | succ _ => cases b <;> simp [martingaleDiff_succ, fairCoinWalk_succ])
    (le_trans (by cases b <;> simp [martingaleDiff_succ, fairCoinWalk_succ, fairCoinWalk_zero])
      (le_martingaleMaxJump fairCoinWalk 1 b))
  have hs_ae : martingaleCondQuadVar fairCoinWalk fairCoinFiltration μ =ᵐ[μ] 1 := by
    have hc0 : extCondExp (fairCoinFiltration 0) μ
        (fun b' ↦ ‖fairCoinWalk 1 b' - fairCoinWalk 0 b'‖ₑ ^ 2) =ᵐ[μ] 1 := by
      have hfn : (fun b' ↦ ‖fairCoinWalk 1 b' - fairCoinWalk 0 b'‖ₑ ^ 2) =
          fun _ ↦ ENNReal.ofReal (1 : ℝ) := funext fun b' ↦ by
        cases b' <;> simp [fairCoinWalk_succ, fairCoinWalk_zero]
      rw [hfn]
      have h1 := extCondExp_ofReal_ae_eq (m := fairCoinFiltration 0) (μ := μ)
        (fairCoinFiltration.le 0) (.of_forall fun _ ↦ zero_le_one) (integrable_const (1 : ℝ))
      refine h1.trans (.of_forall fun b ↦ ?_)
      simp
    have hc_succ : ∀ k, extCondExp (fairCoinFiltration (k + 1)) μ
        (fun b' ↦ ‖fairCoinWalk (k + 2) b' - fairCoinWalk (k + 1) b'‖ₑ ^ 2) = 0 := fun k ↦ by
      have hfn : (fun b' ↦ ‖fairCoinWalk (k + 2) b' - fairCoinWalk (k + 1) b'‖ₑ ^ 2) = 0 :=
        funext fun b' ↦ by cases b' <;> simp [fairCoinWalk_succ]
      rw [hfn]; ext b; exact extCondExp_zero _ _ b
    refine hc0.mono fun b hb ↦ ?_
    rw [martingaleCondQuadVar_def]
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_trans ?_ (le_iSup _ 1))
    · cases n with
      | zero => simp
      | succ n =>
        rw [martingaleCondQuadVarUpTo_def, Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
          rw [hc_succ k, Pi.zero_apply]), zero_add, hb, Pi.one_apply, ENNReal.one_rpow]
    · rw [martingaleCondQuadVarUpTo_def, Finset.sum_range_one, hb, Pi.one_apply, ENNReal.one_rpow]
  have hQ_ctrl : IsPredQuadControl fairCoinWalk fairCoinFiltration μ (fun _ _ ↦ 1) :=
    ⟨⟨fun _ ↦ measurable_const, fun _ _ _ _ ↦ le_rfl⟩, fun n ↦ .of_forall fun b ↦ by
      rw [martingaleQuadVarUpTo_def, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr ?_); rw [quadraticVariation_def]
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
        cases b <;> simp [fairCoinWalk_succ]), zero_add]
      cases b <;> simp [fairCoinWalk_succ, fairCoinWalk_zero]⟩
  have hP_ctrl : IsPredMaxControl fairCoinWalk fairCoinFiltration μ (fun _ _ ↦ 1) :=
    ⟨⟨fun _ ↦ measurable_const, fun _ _ _ _ ↦ le_rfl⟩, fun n ↦ .of_forall fun b ↦ by
      cases b <;> simp [fairCoinWalk_succ]⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    .of_forall fairCoinWalk_zero, isRegular_fairCoinFiltration, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hs1 : eMartingaleHardysNorm fairCoinWalk fairCoinFiltration μ (ENNReal.ofReal p) = 1 := by
    rw [eMartingaleHardysNorm_def]
    exact eLpNorm_eq_one_of_enorm_ae_one
      (aestronglyMeasurable_martingaleCondQuadVar fairCoinWalk fairCoinFiltration μ) hs_ae hp0
  have hS1 : eMartingaleHardySNorm fairCoinWalk (ENNReal.ofReal p) μ = 1 := by
    rw [eMartingaleHardySNorm_def]
    exact eLpNorm_eq_one_of_enorm_ae_one
      martingale_fairCoinWalk.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar
      (.of_forall hS_eq) hp0
  have hmax1 : eMartingaleHardyMaxNorm fairCoinWalk (ENNReal.ofReal p) μ = 1 := by
    rw [eMartingaleHardyMaxNorm_def]
    exact eLpNorm_eq_one_of_enorm_ae_one
      martingale_fairCoinWalk.stronglyAdapted.aestronglyMeasurable_martingaleMaximal
      (.of_forall hmax_eq) hp0
  have hd1 : eMartingaleJumpNorm fairCoinWalk (ENNReal.ofReal p) μ = 1 := by
    rw [eMartingaleJumpNorm_def]
    exact eLpNorm_eq_one_of_enorm_ae_one
      martingale_fairCoinWalk.stronglyAdapted.aestronglyMeasurable_martingaleMaxJump
      (.of_forall hd_eq) hp0
  have hlim1 : predictableControlLim (fun (_ : ℕ) (_ : Bool) ↦ (1 : ℝ≥0∞)) = fun _ ↦ 1 :=
    funext fun _ ↦ by simp [predictableControlLim_def]
  have hQ1 : eMartingaleHardyQNorm fairCoinWalk fairCoinFiltration μ (ENNReal.ofReal p) = 1 := by
    refine le_antisymm ?_ (hS1 ▸ eMartingaleHardySNorm_le_eMartingaleHardyQNorm
      martingale_fairCoinWalk.stronglyAdapted _)
    rw [eMartingaleHardyQNorm_def]
    refine (iInf₂_le (fun _ _ ↦ 1) hQ_ctrl).trans_eq ?_
    rw [hlim1]
    exact eLpNorm_eq_one_of_enorm_ae_one aestronglyMeasurable_const (.of_forall fun _ ↦ rfl) hp0
  have hP1 : eMartingaleHardyPNorm fairCoinWalk fairCoinFiltration μ (ENNReal.ofReal p) = 1 := by
    refine le_antisymm ?_ (hmax1 ▸ eMartingaleHardyMaxNorm_le_eMartingaleHardyPNorm
      martingale_fairCoinWalk.stronglyAdapted (.of_forall fairCoinWalk_zero) _)
    rw [eMartingaleHardyPNorm_def]
    refine (iInf₂_le (fun _ _ ↦ 1) hP_ctrl).trans_eq ?_
    rw [hlim1]
    exact eLpNorm_eq_one_of_enorm_ae_one aestronglyMeasurable_const (.of_forall fun _ ↦ rfl) hp0
  exact ⟨hs1, hS1, hmax1, hQ1, hP1, hd1⟩

/-- **Essentiality of the jump term in Burkholder–Rosenthal**: for any candidate constant `C : ℝ`,
there exist a biased Bernoulli measure `μ` on `Bool` and a zero-initial `fairCoinFiltration`
martingale `M` such that $\|S(M)\|_4 > C\,\|s(M)\|_4$, proving that $\|d^*(M)\|_p$ cannot be
omitted from Burkholder–Rosenthal without filtration regularity. -/
theorem exists_biasedCoin_jump_essential_for_burkholderRosenthal (C : ℝ) :
    ∃ (μ : Measure Bool) (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M fairCoinFiltration μ ∧ M 0 =ᵐ[μ] 0 ∧
      ENNReal.ofReal C * eMartingaleHardysNorm M fairCoinFiltration μ (ENNReal.ofReal 4) <
        eMartingaleHardySNorm M (ENNReal.ofReal 4) μ := by
  let ε : ℝ := min (1 / 4) (1 / (8 * (max C 1) ^ 4))
  have hε_pos : 0 < ε := by
    have : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_C : ε ≤ 1 / (8 * (max C 1) ^ 4) := min_le_right _ _
  have hε_le_one : ε ≤ 1 := hε_le_quarter.trans (by norm_num)
  have h1mε_pos : 0 < 1 - ε := by linarith
  let p0 : unitInterval := ⟨ε, hε_pos.le, hε_le_one⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p0
  let M : ℕ → Bool → ℝ := fun n b ↦ match n with
    | 0 => 0
    | _ + 1 => if b then 1 else -ε / (1 - ε)
  have hM_mg : Martingale M fairCoinFiltration μ := by
    refine martingale_of_setIntegral_eq_succ (fun n ↦ by
      cases n with
      | zero => rw [fairCoinFiltration_zero]; exact stronglyMeasurable_const
      | succ _ => rw [fairCoinFiltration_succ]; exact measurable_from_top.stronglyMeasurable)
      (fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) fun i s hs ↦ ?_
    cases i with
    | zero =>
      rw [fairCoinFiltration_zero] at hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [setIntegral_univ, μ, ProbabilityTheory.integral_bernoulliMeasure, M, p0]
        norm_num; field_simp [h1mε_pos.ne']; ring
    | succ _ => exact setIntegral_congr_fun (fairCoinFiltration.le _ s hs) fun b _ ↦ rfl
  have hS_lb : ENNReal.ofReal ε ^ (1 / 4 : ℝ) ≤ eMartingaleHardySNorm M (ENNReal.ofReal 4) μ := by
    have hpt : ENNReal.ofReal ε ≤ ∫⁻ b, martingaleQuadVar M b ^ (4 : ℝ) ∂μ := by
      have hS_true : martingaleQuadVar M true = 1 := le_antisymm (iSup_le fun n ↦ by
        rw [martingaleQuadVarUpTo_def, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr ?_); rw [quadraticVariation_def]
        cases n with
        | zero => simp
        | succ _ =>
          rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by simp [M]), zero_add]
          simp [M])
        (le_trans (by rw [martingaleQuadVarUpTo_def, quadraticVariation_def]; simp [M])
          (martingaleQuadVarUpTo_le_martingaleQuadVar M 1 true))
      have hμ_true : μ {true} = ENNReal.ofReal ε := by
        dsimp only [μ, p0]
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
          rfl (by simp), ← ENNReal.ofReal_coe_nnreal]
        rfl
      calc ENNReal.ofReal ε
          = ∫⁻ b in ({true} : Set Bool), (1 : ℝ≥0∞) ∂μ := by
            rw [setLIntegral_const, one_mul, hμ_true]
        _ = ∫⁻ b in ({true} : Set Bool), martingaleQuadVar M b ^ (4 : ℝ) ∂μ :=
            setLIntegral_congr_fun (measurableSet_singleton true) fun b hb ↦ by
              rw [Set.mem_singleton_iff.mp hb, hS_true, ENNReal.one_rpow]
        _ ≤ ∫⁻ b, martingaleQuadVar M b ^ (4 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
    rw [eMartingaleHardySNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
      ENNReal.ofReal_ne_top hM_mg.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar,
      ENNReal.toReal_ofReal (by norm_num)]
    simp_rw [eNorm_eq_self]
    exact ENNReal.rpow_le_rpow hpt (by norm_num)
  have hs_ub : eMartingaleHardysNorm M fairCoinFiltration μ (ENNReal.ofReal 4) ≤
      ENNReal.ofReal (2 * ε) ^ (1 / 2 : ℝ) := by
    have hs_ae : martingaleCondQuadVar M fairCoinFiltration μ ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (2 * ε) ^ (1 / 2 : ℝ) := by
      have hc0 : extCondExp (fairCoinFiltration 0) μ
          (fun b' ↦ ‖M 1 b' - M 0 b'‖ₑ ^ 2) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (2 * ε) := by
        have hfn : (fun b' ↦ ‖M 1 b' - M 0 b'‖ₑ ^ 2) = fun b' ↦ ENNReal.ofReal (M 1 b' ^ 2) :=
          funext fun b' ↦ by
            rw [show M 0 b' = 0 from rfl, sub_zero, Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [hfn]
        have h1 := extCondExp_ofReal_ae_eq (m := fairCoinFiltration 0) (μ := μ)
          (f := fun b' ↦ M 1 b' ^ 2) (fairCoinFiltration.le 0) (.of_forall fun _ ↦ sq_nonneg _)
          (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)
        refine h1.mono fun b hb ↦ ?_
        have hbot : μ[fun b' ↦ M 1 b' ^ 2 | fairCoinFiltration 0] b =
            ∫ b', M 1 b' ^ 2 ∂μ := by
          rw [fairCoinFiltration_zero]; simp [condExp_bot]
        dsimp only at hb; rw [hb, hbot]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [μ, ProbabilityTheory.integral_bernoulliMeasure, M, p0]; norm_num
        have hcalc : ε + (1 - ε) * (-ε / (1 - ε)) ^ 2 = ε / (1 - ε) := by
          field_simp [h1mε_pos.ne']; ring
        rw [hcalc]
        exact (div_le_iff₀ h1mε_pos).mpr (by nlinarith)
      have hc_succ : ∀ k, extCondExp (fairCoinFiltration (k + 1)) μ
          (fun b' ↦ ‖M (k + 2) b' - M (k + 1) b'‖ₑ ^ 2) = 0 := fun k ↦ by
        have hfn : (fun b' ↦ ‖M (k + 2) b' - M (k + 1) b'‖ₑ ^ 2) = 0 := funext fun b' ↦ by
          simp [M]
        rw [hfn]; ext b; exact extCondExp_zero _ _ b
      refine hc0.mono fun b hb ↦ ?_
      rw [martingaleCondQuadVar_def]; refine iSup_le fun n ↦ ?_
      cases n with
      | zero => simp
      | succ n =>
        rw [martingaleCondQuadVarUpTo_def, Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
          rw [hc_succ k, Pi.zero_apply]), zero_add]
        exact ENNReal.rpow_le_rpow hb (by norm_num)
    rw [eMartingaleHardysNorm_def]
    refine (eLpNorm_mono_eNorm_ae (g := fun _ ↦ ENNReal.ofReal (2 * ε) ^ (1 / 2 : ℝ))
      (aestronglyMeasurable_martingaleCondQuadVar M fairCoinFiltration μ)
      (hs_ae.mono fun b hb ↦ by rwa [eNorm_eq_self, eNorm_eq_self])).trans ?_
    rw [eLpNorm_const' (c := ENNReal.ofReal (2 * ε) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top]
    simp only [eNorm_eq_self, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), measure_univ,
      ENNReal.one_rpow, mul_one]
    exact le_rfl
  refine ⟨μ, M, inferInstance, hM_mg, .of_forall fun _ ↦ rfl, ?_⟩
  refine lt_of_le_of_lt (by gcongr :
      ENNReal.ofReal C * eMartingaleHardysNorm M fairCoinFiltration μ (ENNReal.ofReal 4) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (2 * ε) ^ (1 / 2 : ℝ)))
    (lt_of_lt_of_le ?_ hS_lb)
  rcases le_or_gt C 0 with hC0 | hC0
  · rw [ENNReal.ofReal_eq_zero.mpr hC0, zero_mul]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hε_pos.le (by norm_num),
    ← ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε_pos _)]
  have hpow4 : (C * (2 * ε) ^ (1 / 2 : ℝ)) ^ 4 < ε := by
    have hpow2 : ((2 * ε) ^ (1 / 2 : ℝ)) ^ 4 = (2 * ε) ^ 2 := by
      rw [← Real.rpow_natCast ((2 * ε) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, hpow2]
    have hmaxC : C ^ 4 ≤ (max C 1) ^ 4 :=
      pow_le_pow_left₀ hC0.le (le_max_left _ _) 4
    have hmax_pos : 0 < (max C 1) ^ 4 :=
      pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) 4
    calc C ^ 4 * (2 * ε) ^ 2
        = (4 * C ^ 4 * ε) * ε := by ring
      _ ≤ (4 * (max C 1) ^ 4 * (1 / (8 * (max C 1) ^ 4))) * ε := by gcongr
      _ = (1 / 2) * ε := by field_simp [hmax_pos.ne']; norm_num
      _ < ε := by linarith
  calc C * (2 * ε) ^ (1 / 2 : ℝ)
      = ((C * (2 * ε) ^ (1 / 2 : ℝ)) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    _ < ε ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (pow_nonneg (by positivity) 4) hpow4 (by norm_num)

end Witnesses

end MeasureTheory

