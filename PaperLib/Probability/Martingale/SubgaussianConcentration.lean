module

public import PaperLib.Probability.Martingale.TailSubgaussian
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Conditional Tail Sub-Gaussian Martingale Concentration and Dyadic Scale Bounds

This module establishes conditional truncated exponential MGF bounds, Freedman-type exponential
supermartingales, and fixed-parameter as well as dyadic-grid martingale concentration inequalities
under random predictable $(\beta_i^2, K_i)$-tail sub-Gaussianity:

1. **Conditional truncated exponential MGF bound**
   (`ProbabilityTheory.condExp_exp_mul_le_of_condTailSubgaussian`): via dyadic partitioning of the
   predictable parameters $(v, K, \nu)$ on ratio $r = 33 / 32$, on the predictable cutoff event
   $\mathcal{A}(\lambda) = \{\lambda J v \sqrt{K} \le 1 / 8\}$ with
   $J = \max(1, K^{-1}\log(v^2 K / \nu^2))$,
   $\mathbb{E}[\mathbf{1}_{\mathcal{A}(\lambda)} \exp(\lambda D - 9\lambda^2\nu^2) \mid m] \le 1$
   almost surely for all $\lambda \ge 0$.
2. **Freedman exponential supermartingale and fixed-parameter tail bound**
   (`MeasureTheory.tailSubgaussianExpProcess`,
   `MeasureTheory.supermartingale_tailSubgaussianExpProcess`,
   `MeasureTheory.integral_tailSubgaussianExpProcess_le_one`,
   `MeasureTheory.measureReal_mul_gt_inter_cutoff_le_exp`): for a martingale $(M_n)$ with
   $M_0 = 0$ and conditionally $(v_i^2, K_i)$-tail sub-Gaussian increments of conditional variance
   $\le w_i^2$, the truncated exponential process
   $Z_n(\lambda) = \exp(\lambda M_n - 9\lambda^2 \sum_{i < n} w_i^2)
   \prod_{i < n} \mathbf{1}_{\mathcal{A}_i(\lambda)}$
   is a nonnegative supermartingale with expectation $\le 1$, yielding
   $\mathbb{P}^{\mathrm{real}}(\{\lambda M_n > 9\lambda^2 \sum_{i < n} w_i^2 + \alpha\} \cap
   \bigcap_{i < n} \mathcal{A}_i(\lambda)) \le \mathrm{e}^{-\alpha}$.
3. **Dyadic grid union bound over random scales**
   (`MeasureTheory.tailSubgaussianMaxScale`, `MeasureTheory.tailSubgaussianLamMin`,
   `MeasureTheory.tailSubgaussianLamStar`, `MeasureTheory.tailSubgaussianScaleEvent`,
   `MeasureTheory.measureReal_gt_inter_scaleEvent_le`,
   `MeasureTheory.measureReal_abs_gt_inter_scaleEvent_le`): union bound over
   $\lambda \in \{\mathrm{e}^{-B}, \mathrm{e}^{-B+1}, \dots, \mathrm{e}^B\}$ on the scale event
   $\mathcal{B} = \{\mathrm{e}^{-B} \le \min(\lambda^*, \lambda_{\min}) \le
   \max(\lambda^*, \lambda_{\min}) \le \mathrm{e}^B\}$.

For the Hilbert-space inner-product specialization and `Bool` non-vacuity / sharpness witnesses,
see `PaperLib.Probability.Martingale.SubgaussianVector`.

## Main declarations

* `ProbabilityTheory.condExp_exp_mul_le_of_condTailSubgaussian`
* `MeasureTheory.tailSubgaussianExpProcess`,
  `MeasureTheory.supermartingale_tailSubgaussianExpProcess`,
  `MeasureTheory.integral_tailSubgaussianExpProcess_le_one`,
  `MeasureTheory.measureReal_mul_gt_inter_cutoff_le_exp`
* `MeasureTheory.tailSubgaussianMaxScale`, `MeasureTheory.tailSubgaussianLamMin`,
  `MeasureTheory.tailSubgaussianLamStar`, `MeasureTheory.tailSubgaussianScaleEvent`,
  `MeasureTheory.measureReal_gt_inter_scaleEvent_le`,
  `MeasureTheory.measureReal_abs_gt_inter_scaleEvent_le`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

section MeasurabilityHelpers

variable {Ω : Type*}

private lemma measurableSet_eq_const_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (c : ℝ) :
    MeasurableSet[m] {ω | f ω = c} := by
  let _ : MeasurableSpace Ω := m
  exact hf.measurable (measurableSet_singleton c)

private lemma measurableSet_const_le_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (c : ℝ) :
    MeasurableSet[m] {ω | c ≤ f ω} := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_le measurable_const hf.measurable

private lemma measurableSet_le_const_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (c : ℝ) :
    MeasurableSet[m] {ω | f ω ≤ c} := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_le hf.measurable measurable_const

private lemma measurableSet_const_lt_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (c : ℝ) :
    MeasurableSet[m] {ω | c < f ω} := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_lt measurable_const hf.measurable

private lemma measurableSet_lt_const_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (c : ℝ) :
    MeasurableSet[m] {ω | f ω < c} := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_lt hf.measurable measurable_const

private lemma measurableSet_Ico_of_stronglyMeasurable {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (a b : ℝ) :
    MeasurableSet[m] {ω | a ≤ f ω ∧ f ω < b} :=
  (measurableSet_const_le_of_stronglyMeasurable hf a).inter
    (measurableSet_lt_const_of_stronglyMeasurable hf b)

end MeasurabilityHelpers

namespace ProbabilityTheory

/-! ### 1. Conditional truncated exponential MGF bound -/

section ConditionalTruncatedMGF

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma exists_zpow_le_lt {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    ∃ n : ℤ, r ^ n ≤ x ∧ x < r ^ (n + 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  let n : ℤ := Int.floor (Real.log x / Real.log r)
  refine ⟨n, ?_, ?_⟩
  · have h2 : (n : ℝ) * Real.log r ≤ Real.log x := (le_div_iff₀ hlogr).mp (Int.floor_le _)
    rwa [← Real.exp_le_exp, Real.exp_log hx, show (n : ℝ) * Real.log r =
      Real.log (r ^ (n : ℝ)) from (Real.log_rpow hr_pos _).symm,
      Real.exp_log (Real.rpow_pos_of_pos hr_pos _), Real.rpow_intCast] at h2
  · have h2 : Real.log x < ((n + 1 : ℤ) : ℝ) * Real.log r := by
      push_cast; exact (div_lt_iff₀ hlogr).mp (Int.lt_floor_add_one _)
    rwa [← Real.exp_lt_exp, Real.exp_log hx, show ((n + 1 : ℤ) : ℝ) * Real.log r =
      Real.log (r ^ ((n + 1 : ℤ) : ℝ)) from (Real.log_rpow hr_pos _).symm,
      Real.exp_log (Real.rpow_pos_of_pos hr_pos _), Real.rpow_intCast] at h2

private lemma disjoint_Ico_zpow {r : ℝ} (hr : 1 < r) {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (Set.Ico (r ^ m) (r ^ (m + 1))) (Set.Ico (r ^ n) (r ^ (n + 1))) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have hpow : r ^ (m + 1) ≤ r ^ n := zpow_le_zpow_right₀ hr.le (Int.add_one_le_of_lt hlt)
    linarith [hx1.2, hx2.1]
  · have hpow : r ^ (n + 1) ≤ r ^ m := zpow_le_zpow_right₀ hr.le (Int.add_one_le_of_lt hlt)
    linarith [hx2.2, hx1.1]

private lemma threshold_le_four_mul_scale {v K ν vhi Khi νhi : ℝ}
    (hv0 : 0 < v) (hK0 : 1 ≤ K) (hν0 : 0 < ν) (hvhi0 : 0 ≤ vhi) (hKhi0 : 0 ≤ Khi)
    (hv_hi : vhi ≤ (33 / 32 : ℝ) * v) (hK_hi : Khi ≤ (33 / 32 : ℝ) * K) (hν_hi : ν ≤ νhi) :
    let J := max 1 ((1 / K) * Real.log (v ^ 2 * K / ν ^ 2))
    vhi * √(4 * Real.log (vhi * Khi / νhi)) + vhi * √(2 * Khi) ≤ 4 * J * v * √K := by
  intro J
  have hK_pos : 0 < K := by linarith
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hJ_log : Real.log (v ^ 2 * K / ν ^ 2) ≤ K * J := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ)
      ((1 / K) * Real.log (v ^ 2 * K / ν ^ 2))) hK_pos.le
    have h2 : K * ((1 / K) * Real.log (v ^ 2 * K / ν ^ 2)) = Real.log (v ^ 2 * K / ν ^ 2) := by
      field_simp [hK_pos.ne']
    linarith
  have hlog_K : Real.log K ≤ K * J := by
    have h1 : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK_pos; nlinarith
  have hratio : vhi * Khi / νhi ≤ (33 / 32 : ℝ) ^ 2 * (v * K / ν) := by
    have h1 : vhi * Khi ≤ (33 / 32 : ℝ) * v * ((33 / 32 : ℝ) * K) :=
      mul_le_mul hv_hi hK_hi hKhi0 (by positivity)
    have h2 : vhi * Khi / νhi ≤ vhi * Khi / ν :=
      div_le_div_of_nonneg_left (mul_nonneg hvhi0 hKhi0) hν0 hν_hi
    have h3 : vhi * Khi / ν ≤ ((33 / 32 : ℝ) * v * ((33 / 32 : ℝ) * K)) / ν :=
      div_le_div_of_nonneg_right h1 hν0.le
    linarith [show ((33 / 32 : ℝ) * v * ((33 / 32 : ℝ) * K)) / ν =
      (33 / 32 : ℝ) ^ 2 * (v * K / ν) by ring]
  have hlogr : Real.log (33 / 32 : ℝ) ≤ 1 / 32 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 33 / 32); linarith
  have hlog_num : 4 * Real.log (vhi * Khi / νhi) ≤ (17 / 4 : ℝ) * K * J := by
    by_cases hpos : 0 < vhi * Khi / νhi
    · have hlog_le : Real.log (vhi * Khi / νhi) ≤
          Real.log ((33 / 32 : ℝ) ^ 2 * (v * K / ν)) := Real.log_le_log hpos hratio
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
      have hlog_split : 4 * Real.log (v * K / ν) =
          2 * Real.log (v ^ 2 * K / ν ^ 2) + 2 * Real.log K := by
        have heq : (v * K / ν) ^ 2 = (v ^ 2 * K / ν ^ 2) * K := by field_simp [hν0.ne']
        have hpow : 2 * Real.log (v * K / ν) = Real.log ((v * K / ν) ^ 2) :=
          (Real.log_pow _ 2).symm
        rw [show 4 * Real.log (v * K / ν) = 2 * (2 * Real.log (v * K / ν)) by ring, hpow,
          heq, Real.log_mul (by positivity) hK_pos.ne']
        ring
      have hKJ1 : 1 ≤ K * J := by nlinarith
      linarith
    · have hlog_neg : Real.log (vhi * Khi / νhi) = 0 := by
        rcases eq_or_lt_of_le (not_lt.mp hpos) with h0 | hlt0
        · simp [h0]
        · exact False.elim (hlt0.not_ge
            (div_nonneg (mul_nonneg hvhi0 hKhi0) (hν0.le.trans hν_hi)))
      rw [hlog_neg, mul_zero]; positivity
  have hsqrt1 : √(4 * Real.log (vhi * Khi / νhi)) ≤ (21 / 10 : ℝ) * J * √K := by
    have h1 : √(4 * Real.log (vhi * Khi / νhi)) ≤ √(((17 / 4 : ℝ) * J) * K) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) (zero_le_one.trans hJ1))] at h1
    have h2 : √((17 / 4 : ℝ) * J) = √(17 / 4 : ℝ) * √J := Real.sqrt_mul (by norm_num) J
    rw [h2] at h1
    have hsqrtJ : √J ≤ J := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h3 : √(17 / 4 : ℝ) ≤ (21 / 10 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc
      √(4 * Real.log (vhi * Khi / νhi)) ≤ √(17 / 4 : ℝ) * √J * √K := h1
      _ ≤ (21 / 10 : ℝ) * J * √K := by gcongr
  have hsqrt2 : √(2 * Khi) ≤ (3 / 2 : ℝ) * J * √K := by
    have h1 : √(2 * Khi) ≤ √((33 / 16 : ℝ) * K) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √((33 / 16 : ℝ) * K) = √(33 / 16 : ℝ) * √K := Real.sqrt_mul (by norm_num) K
    rw [h2] at h1
    have h3 : √(33 / 16 : ℝ) ≤ (3 / 2 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc
      √(2 * Khi) ≤ √(33 / 16 : ℝ) * √K := h1
      _ ≤ (3 / 2 : ℝ) * √K := by gcongr
      _ ≤ (3 / 2 : ℝ) * J * √K := by nlinarith [Real.sqrt_nonneg K]
  calc
    vhi * √(4 * Real.log (vhi * Khi / νhi)) + vhi * √(2 * Khi)
        ≤ ((33 / 32 : ℝ) * v) * ((21 / 10 : ℝ) * J * √K) +
            ((33 / 32 : ℝ) * v) * ((3 / 2 : ℝ) * J * √K) :=
          add_le_add (mul_le_mul hv_hi hsqrt1 (Real.sqrt_nonneg _) (by positivity))
            (mul_le_mul hv_hi hsqrt2 (Real.sqrt_nonneg _) (by positivity))
    _ = (33 / 32 : ℝ) * ((21 / 10 : ℝ) + 3 / 2) * (J * v * √K) := by ring
    _ ≤ 4 * (J * v * √K) := by
          have : 0 ≤ J * v * √K :=
            mul_nonneg (mul_nonneg (by positivity) hv0.le) (Real.sqrt_nonneg _)
          nlinarith
    _ = 4 * J * v * √K := by ring

private lemma lintegral_piece_le_measure_of_zero {U : Set Ω} {D ν : Ω → ℝ} {A : Set Ω} {lam : ℝ}
    (hD_ae : ∀ᵐ ω ∂P.restrict U, D ω = 0) :
    ∫⁻ ω in U, ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2)) ∂P ≤ P U := by
  classical
  have hpt : (fun ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2))) ≤ᵐ[P.restrict U] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hD_ae] with ω hω
    refine ENNReal.ofReal_le_one.mpr ?_
    have h_ind : A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
      rw [Set.indicator_apply]; split_ifs <;> norm_num
    have h_exp : Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2) ≤ 1 := by
      rw [hω, mul_zero, zero_sub, Real.exp_le_one_iff]
      nlinarith [sq_nonneg lam, sq_nonneg (ν ω)]
    exact (mul_le_mul h_ind h_exp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  exact (lintegral_mono_ae hpt).trans_eq (by rw [lintegral_one, Measure.restrict_apply_univ])

private lemma lintegral_piece_le_measure_of_box [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {U : Set Ω} (hU_m : MeasurableSet[m] U)
    {D v K ν : Ω → ℝ} (hD_meas : AEStronglyMeasurable D P) (hD_int : Integrable D P)
    (hD2 : Integrable (fun ω ↦ D ω ^ 2) P) (hν_meas : StronglyMeasurable[m] ν)
    (hcond_var : P[fun ω ↦ D ω ^ 2 | m] ≤ᵐ[P] fun ω ↦ ν ω ^ 2)
    (hcond_tail : IsCondTailSubgaussian m P D v K) {lam : ℝ} (hlam : 0 ≤ lam) {b c d : ℤ}
    (hU_sub : U ⊆
      MeasureTheory.tailSubgaussianCutoff (MeasureTheory.tailSubgaussianScale v K ν) v K (1 / 8)
        lam ∩ {ω | 1 ≤ K ω} ∩
      {ω | (33 / 32 : ℝ) ^ b ≤ v ω ∧ v ω < (33 / 32 : ℝ) ^ (b + 1)} ∩
      {ω | (33 / 32 : ℝ) ^ c ≤ K ω ∧ K ω < (33 / 32 : ℝ) ^ (c + 1)} ∩
      {ω | (33 / 32 : ℝ) ^ d ≤ ν ω ∧ ν ω < (33 / 32 : ℝ) ^ (d + 1)}) :
    let A := MeasureTheory.tailSubgaussianCutoff
      (MeasureTheory.tailSubgaussianScale v K ν) v K (1 / 8) lam
    ∫⁻ ω in U, ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2)) ∂P ≤ P U := by
  intro A
  classical
  have hU_mΩ : MeasurableSet[mΩ] U := hm U hU_m
  by_cases hPU : P U = 0
  · rw [hPU, Measure.restrict_eq_zero.mpr hPU, lintegral_zero_measure]
  obtain ⟨ω₀, hω₀⟩ : U.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    exact hPU (by rw [hem, measure_empty])
  let r : ℝ := 33 / 32
  let v_hi : ℝ := r ^ (b + 1); let K_hi : ℝ := r ^ (c + 1)
  let ν_lo : ℝ := r ^ d; let ν_hi : ℝ := r ^ (d + 1)
  have hr_pos : 0 < r := by norm_num [r]
  have hv_hi_pos : 0 < v_hi := zpow_pos hr_pos _
  have hK_hi_ge : 1 ≤ K_hi := (hU_sub hω₀).1.1.1.2.trans (hU_sub hω₀).1.2.2.le
  have hν_lo_pos : 0 < ν_lo := zpow_pos hr_pos _
  have hν_hi_pos : 0 < ν_hi := zpow_pos hr_pos _
  let PU : Measure[mΩ] Ω := P[|U]
  have : IsProbabilityMeasure PU := cond_isProbabilityMeasure hPU
  have hPU_real_pos : 0 < P.real U := ENNReal.toReal_pos hPU (measure_ne_top P U)
  have htail_PU : IsTailSubgaussian PU D v_hi K_hi := by
    refine (isTailSubgaussian_def PU D v_hi K_hi).mpr ⟨?_, fun A₀ hA₀ ↦ ?_⟩
    · have hmean : ∫ ω in U, D ω ∂P = 0 := by
        rw [← setIntegral_condExp hm hD_int hU_m]
        exact setIntegral_eq_zero_of_ae_eq_zero (hcond_tail.condExp_eq_zero.mono fun _ h _ ↦ h)
      dsimp only [PU, ProbabilityTheory.cond]; rw [integral_smul_measure, hmean, smul_zero]
    · have hs_null : NullMeasurableSet {ω | A₀ < |D ω|} P :=
        (continuous_abs.measurable.comp_aemeasurable hD_meas.aemeasurable).nullMeasurable
          measurableSet_Ioi
      have hind_int : Integrable (Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const 1).indicator₀ hs_null
      have hce_int : ∫ ω in U, Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ)) ω ∂P =
          ∫ ω in U, P[Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ)) | m] ω ∂P :=
        (setIntegral_condExp hm hind_int hU_m).symm
      have hle_set : ∫ ω in U, P[Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ)) | m] ω ∂P ≤
          P.real U * (Real.exp K_hi * Real.exp (-A₀ ^ 2 / (2 * v_hi ^ 2))) := by
        have hmono : ∫ ω in U, P[Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ)) | m] ω ∂P ≤
            ∫ ω in U, (Real.exp K_hi * Real.exp (-A₀ ^ 2 / (2 * v_hi ^ 2)) : ℝ) ∂P := by
          refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
            (integrableOn_const (by finiteness)) ?_
          filter_upwards [ae_restrict_of_ae (hcond_tail.condExp_indicator_abs_gt_le hA₀),
            ae_restrict_mem hU_mΩ] with ω hce hωU
          have hbox := hU_sub hωU
          have hv_pos : 0 < v ω := lt_of_lt_of_le (zpow_pos hr_pos _) hbox.1.1.2.1
          have hv_sq : v ω ^ 2 ≤ v_hi ^ 2 := pow_le_pow_left₀ hv_pos.le hbox.1.1.2.2.le 2
          have hdiv_le : A₀ ^ 2 / (2 * v_hi ^ 2) ≤ A₀ ^ 2 / (2 * v ω ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
          have hexp2 : Real.exp (-A₀ ^ 2 / (2 * v ω ^ 2)) ≤
              Real.exp (-A₀ ^ 2 / (2 * v_hi ^ 2)) := by
            rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]; exact hdiv_le
          exact hce.trans (mul_le_mul (Real.exp_le_exp.mpr hbox.1.2.2.le) hexp2
            (Real.exp_pos _).le (Real.exp_pos _).le)
        exact hmono.trans_eq (by rw [setIntegral_const, smul_eq_mul])
      have hlhs : ∫ ω in U, Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ)) ω ∂P =
          P.real (U ∩ {ω | A₀ < |D ω|}) := by
        rw [← integral_indicator hU_mΩ, show U.indicator (Set.indicator {ω | A₀ < |D ω|}
          (fun _ ↦ (1 : ℝ))) = (U ∩ {ω | A₀ < |D ω|}).indicator (fun _ ↦ (1 : ℝ)) from by
            ext ω; by_cases h1 : ω ∈ U <;> by_cases h2 : A₀ < |D ω| <;>
              simp [Set.mem_ofPred_eq, h1, h2],
          integral_indicator₀ (hU_mΩ.nullMeasurableSet.inter hs_null), setIntegral_const,
          smul_eq_mul, mul_one]
      have hPU_meas : PU.real {ω | A₀ < |D ω|} =
          (P.real U)⁻¹ * P.real (U ∩ {ω | A₀ < |D ω|}) := by
        dsimp only [PU, Measure.real, ProbabilityTheory.cond]
        simp only [smul_apply, Measure.restrict_apply' hU_mΩ, Set.inter_comm, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [hPU_meas, ← hlhs, hce_int]
      calc
        (P.real U)⁻¹ * ∫ ω in U, P[Set.indicator {ω | A₀ < |D ω|} (fun _ ↦ (1 : ℝ)) | m] ω ∂P
            ≤ (P.real U)⁻¹ * (P.real U * (Real.exp K_hi * Real.exp (-A₀ ^ 2 / (2 * v_hi ^ 2)))) :=
              mul_le_mul_of_nonneg_left hle_set (inv_nonneg.mpr measureReal_nonneg)
        _ = Real.exp K_hi * Real.exp (-A₀ ^ 2 / (2 * v_hi ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hPU_real_pos.ne', one_mul]
  have hvar_PU : ∫ ω, D ω ^ 2 ∂PU ≤ ν_hi ^ 2 := by
    have hν_int : IntegrableOn (fun ω ↦ ν ω ^ 2) U P := by
      refine IntegrableOn.of_bound (measure_lt_top P U)
        ((hν_meas.mono hm).pow 2).aestronglyMeasurable.restrict (ν_hi ^ 2) ?_
      filter_upwards [ae_restrict_mem hU_mΩ] with ω hωU
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ ((zpow_pos hr_pos _).le.trans (hU_sub hωU).2.1)
        (hU_sub hωU).2.2.le 2
    have hle_set : ∫ ω in U, D ω ^ 2 ∂P ≤ P.real U * ν_hi ^ 2 := by
      rw [← setIntegral_condExp hm hD2 hU_m]
      calc
        ∫ ω in U, P[fun ω ↦ D ω ^ 2 | m] ω ∂P ≤ ∫ ω in U, ν ω ^ 2 ∂P :=
          setIntegral_mono_ae_restrict integrable_condExp.integrableOn hν_int
            (ae_restrict_of_ae hcond_var)
        _ ≤ ∫ ω in U, ν_hi ^ 2 ∂P := by
          refine setIntegral_mono_ae_restrict hν_int (integrableOn_const (by finiteness)) ?_
          filter_upwards [ae_restrict_mem hU_mΩ] with ω hωU
          exact pow_le_pow_left₀ ((zpow_pos hr_pos _).le.trans (hU_sub hωU).2.1)
            (hU_sub hωU).2.2.le 2
        _ = P.real U * ν_hi ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    dsimp only [PU, ProbabilityTheory.cond]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def]
    calc
      (P.real U)⁻¹ * ∫ ω in U, D ω ^ 2 ∂P ≤ (P.real U)⁻¹ * (P.real U * ν_hi ^ 2) :=
        mul_le_mul_of_nonneg_left hle_set (inv_nonneg.mpr measureReal_nonneg)
      _ = ν_hi ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hPU_real_pos.ne', one_mul]
  let A_hi : ℝ := v_hi * √(4 * Real.log (v_hi * K_hi / ν_hi)) + v_hi * √(2 * K_hi)
  have hlamA_hi : lam * A_hi ≤ 1 / 2 := by
    have hbox0 := hU_sub hω₀
    have hv0 : 0 < v ω₀ := lt_of_lt_of_le (zpow_pos hr_pos _) hbox0.1.1.2.1
    have hν0 : 0 < ν ω₀ := lt_of_lt_of_le (zpow_pos hr_pos _) hbox0.2.1
    have hv_hi_le : v_hi ≤ r * v ω₀ := by
      have : v_hi = r * r ^ b := by
        dsimp only [v_hi]; rw [zpow_add₀ hr_pos.ne', zpow_one, mul_comm]
      rw [this]; exact mul_le_mul_of_nonneg_left hbox0.1.1.2.1 hr_pos.le
    have hK_hi_le : K_hi ≤ r * K ω₀ := by
      have : K_hi = r * r ^ c := by
        dsimp only [K_hi]; rw [zpow_add₀ hr_pos.ne', zpow_one, mul_comm]
      rw [this]; exact mul_le_mul_of_nonneg_left hbox0.1.2.1 hr_pos.le
    have hth : A_hi ≤ 4 * MeasureTheory.tailSubgaussianScale v K ν ω₀ * v ω₀ * √(K ω₀) := by
      rw [MeasureTheory.tailSubgaussianScale_apply]
      exact threshold_le_four_mul_scale hv0 hbox0.1.1.1.2 hν0 hv_hi_pos.le
        (zero_le_one.trans hK_hi_ge) hv_hi_le hK_hi_le hbox0.2.2.le
    have hcut := hbox0.1.1.1.1; rw [MeasureTheory.mem_tailSubgaussianCutoff] at hcut
    calc
      lam * A_hi ≤ lam * (4 * MeasureTheory.tailSubgaussianScale v K ν ω₀ * v ω₀ * √(K ω₀)) :=
        mul_le_mul_of_nonneg_left hth hlam
      _ = 4 * (lam * MeasureTheory.tailSubgaussianScale v K ν ω₀ * v ω₀ * √(K ω₀)) := by ring
      _ ≤ 4 * (1 / 8) := mul_le_mul_of_nonneg_left hcut (by norm_num)
      _ = 1 / 2 := by norm_num
  obtain ⟨hexp_int, hexp_le⟩ := integral_exp_mul_le_of_isTailSubgaussian_sharp
    (hD_meas.mono_ac cond_absolutelyContinuous) htail_PU hv_hi_pos hK_hi_ge hν_hi_pos hvar_PU
    le_rfl hlam hlamA_hi
  have h56_r : (56 / 9 : ℝ) * lam ^ 2 * ν_hi ^ 2 ≤ 9 * lam ^ 2 * ν_lo ^ 2 := by
    have hνeq : ν_hi ^ 2 = r ^ 2 * ν_lo ^ 2 := by
      dsimp only [ν_hi, ν_lo]; rw [zpow_add₀ hr_pos.ne', zpow_one, mul_pow, mul_comm]
    have hnn : 0 ≤ lam ^ 2 * ν_lo ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hνeq]; dsimp only [r]; nlinarith
  have hf_pt : ∀ ω ∈ U, ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-9 * lam ^ 2 * ν_lo ^ 2)) *
        ENNReal.ofReal (Real.exp (lam * D ω)) := fun ω hωU ↦ by
    have h_ind : A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
      rw [Set.indicator_apply]; split_ifs <;> norm_num
    have hν_sq : ν_lo ^ 2 ≤ ν ω ^ 2 := pow_le_pow_left₀ hν_lo_pos.le (hU_sub hωU).2.1 2
    have hexp_le' : Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2) ≤
        Real.exp (-9 * lam ^ 2 * ν_lo ^ 2) * Real.exp (lam * D ω) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_nonneg lam]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_left (Real.exp_pos _).le h_ind).trans hexp_le')
  have hPU_rest : P.restrict U = (P U) • PU := by
    dsimp only [PU, ProbabilityTheory.cond]
    rw [smul_smul, ENNReal.mul_inv_cancel hPU (measure_ne_top P U), one_smul]
  have hlin_PU : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * D ω)) ∂PU =
      ENNReal.ofReal (∫ ω, Real.exp (lam * D ω) ∂PU) :=
    (ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  calc
    ∫⁻ ω in U, ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2)) ∂P
        ≤ ∫⁻ ω in U, ENNReal.ofReal (Real.exp (-9 * lam ^ 2 * ν_lo ^ 2)) *
            ENNReal.ofReal (Real.exp (lam * D ω)) ∂P :=
          setLIntegral_mono_ae' hU_mΩ (ae_of_all _ hf_pt)
    _ = (P U) * ENNReal.ofReal (Real.exp (-9 * lam ^ 2 * ν_lo ^ 2) *
          ∫ ω, Real.exp (lam * D ω) ∂PU) := by
          rw [hPU_rest, lintegral_smul_measure, lintegral_const_mul'' _
            (hexp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal), hlin_PU,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, smul_eq_mul]
    _ ≤ (P U) * 1 := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_one.mpr ?_) bot_le
          calc
            Real.exp (-9 * lam ^ 2 * ν_lo ^ 2) * ∫ ω, Real.exp (lam * D ω) ∂PU
                ≤ Real.exp (-9 * lam ^ 2 * ν_lo ^ 2) *
                    Real.exp ((56 / 9 : ℝ) * lam ^ 2 * ν_hi ^ 2) :=
                  mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
            _ = Real.exp (-9 * lam ^ 2 * ν_lo ^ 2 + (56 / 9 : ℝ) * lam ^ 2 * ν_hi ^ 2) :=
                  (Real.exp_add _ _).symm
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
    _ = P U := mul_one _

/-- **Conditional truncated exponential MGF bound**: on the cutoff event
`𝒜(lam) = tailSubgaussianCutoff (tailSubgaussianScale v K ν) v K (1 / 8) lam`,
`𝒜(lam).indicator 1 * exp (lam * D - 9 * lam ^ 2 * ν ^ 2)` is integrable and has conditional
expectation `≤ᵐ[P] 1` given `m`. -/
theorem condExp_exp_mul_le_of_condTailSubgaussian [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {D v K ν : Ω → ℝ}
    (hD_meas : AEStronglyMeasurable D P) (hD2 : Integrable (fun ω ↦ D ω ^ 2) P)
    (hv_meas : StronglyMeasurable[m] v) (hK_meas : StronglyMeasurable[m] K)
    (hν_meas : StronglyMeasurable[m] ν)
    (hv_nn : ∀ᵐ ω ∂P, 0 ≤ v ω) (hv_zero : ∀ᵐ ω ∂P, v ω = 0 → D ω = 0)
    (hK_ge : ∀ᵐ ω ∂P, 1 ≤ K ω) (hν_nn : ∀ᵐ ω ∂P, 0 ≤ ν ω)
    (hcond_var : P[fun ω ↦ D ω ^ 2 | m] ≤ᵐ[P] fun ω ↦ ν ω ^ 2)
    (hcond_tail : IsCondTailSubgaussian m P D v K) {lam : ℝ} (hlam : 0 ≤ lam) :
    let J := MeasureTheory.tailSubgaussianScale v K ν
    let A := MeasureTheory.tailSubgaussianCutoff J v K (1 / 8) lam
    Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2)) P ∧
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2) | m] ≤ᵐ[P] 1 := by
  intro J A
  classical
  let f : Ω → ℝ := fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω *
    Real.exp (lam * D ω - 9 * lam ^ 2 * ν ω ^ 2)
  have hJ_meas : StronglyMeasurable[m] J :=
    MeasureTheory.stronglyMeasurable_tailSubgaussianScale hv_meas hK_meas hν_meas
  have hA_m : MeasurableSet[m] A :=
    MeasureTheory.measurableSet_tailSubgaussianCutoff hJ_meas hv_meas hK_meas (1 / 8) lam
  have hA_mΩ : MeasurableSet[mΩ] A := hm A hA_m
  have hD_int : Integrable D P :=
    ((memLp_two_iff_integrable_sq hD_meas).mpr hD2).integrable one_le_two
  have hf_meas : AEStronglyMeasurable f P :=
    (aestronglyMeasurable_const.indicator hA_mΩ).mul
      (Real.continuous_exp.measurable.comp_aemeasurable ((hD_meas.aemeasurable.const_mul lam).sub
        (((hν_meas.mono hm).aemeasurable.pow_const 2).const_mul
          (9 * lam ^ 2)))).aestronglyMeasurable
  let r : ℝ := 33 / 32
  have hr_gt : 1 < r := by norm_num [r]
  have hr_pos : 0 < r := by norm_num [r]
  let piece : Option (Option (ℤ × ℤ × ℤ)) → Set Ω
    | none => A ∩ {ω | v ω = 0}
    | some none => A ∩ {ω | 0 < v ω ∧ ν ω = 0}
    | some (some (b, c, d)) => A ∩ {ω | 1 ≤ K ω} ∩
        {ω | r ^ b ≤ v ω ∧ v ω < r ^ (b + 1)} ∩
        {ω | r ^ c ≤ K ω ∧ K ω < r ^ (c + 1)} ∩
        {ω | r ^ d ≤ ν ω ∧ ν ω < r ^ (d + 1)}
  have hpiece_m : ∀ p, MeasurableSet[m] (piece p) := by
    rintro (_ | _ | ⟨b, c, d⟩)
    · exact hA_m.inter (measurableSet_eq_const_of_stronglyMeasurable hv_meas 0)
    · exact hA_m.inter ((measurableSet_const_lt_of_stronglyMeasurable hv_meas 0).inter
        (measurableSet_eq_const_of_stronglyMeasurable hν_meas 0))
    · exact (((hA_m.inter (measurableSet_const_le_of_stronglyMeasurable hK_meas 1)).inter
        (measurableSet_Ico_of_stronglyMeasurable hv_meas (r ^ b) (r ^ (b + 1)))).inter
        (measurableSet_Ico_of_stronglyMeasurable hK_meas (r ^ c) (r ^ (c + 1)))).inter
        (measurableSet_Ico_of_stronglyMeasurable hν_meas (r ^ d) (r ^ (d + 1)))
  have hpiece_disj : Pairwise (Function.onFun Disjoint piece) := by
    rintro p₁ p₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases p₁ with _ | _ | ⟨b₁, c₁, d₁⟩ <;> rcases p₂ with _ | _ | ⟨b₂, c₂, d₂⟩
    · exact hne rfl
    · exact h2.2.1.ne' h1.2
    · exact (lt_of_lt_of_le (zpow_pos hr_pos _) h2.1.1.2.1).ne' h1.2
    · exact h1.2.1.ne' h2.2
    · exact hne rfl
    · exact (lt_of_lt_of_le (zpow_pos hr_pos _) h2.2.1).ne' h1.2.2
    · exact (lt_of_lt_of_le (zpow_pos hr_pos _) h1.1.1.2.1).ne' h2.2
    · exact (lt_of_lt_of_le (zpow_pos hr_pos _) h1.2.1).ne' h2.2.2
    · have hb : b₁ ≠ b₂ ∨ c₁ ≠ c₂ ∨ d₁ ≠ d₂ := by
        by_contra! h; exact hne (by simp [h.1, h.2.1, h.2.2])
      rcases hb with hne_b | hne_c | hne_d
      · exact (disjoint_Ico_zpow hr_gt hne_b).notMem_of_mem_left h1.1.1.2 h2.1.1.2
      · exact (disjoint_Ico_zpow hr_gt hne_c).notMem_of_mem_left h1.1.2 h2.1.2
      · exact (disjoint_Ico_zpow hr_gt hne_d).notMem_of_mem_left h1.2 h2.2
  have hpiece_le : ∀ p (U : Set Ω), U ⊆ piece p → MeasurableSet[m] U →
      ∫⁻ ω in U, ENNReal.ofReal (f ω) ∂P ≤ P U := by
    intro p U hU_sub hU_m
    rcases p with _ | _ | ⟨b, c, d⟩
    · refine lintegral_piece_le_measure_of_zero ?_
      filter_upwards [ae_restrict_of_ae hv_zero, ae_restrict_mem (hm U hU_m)] with ω h0 hU
      exact h0 (hU_sub hU).2
    · have hD2_zero : ∫ ω in U, D ω ^ 2 ∂P = 0 := by
        rw [← setIntegral_condExp hm hD2 hU_m]
        have hle : ∫ ω in U, P[fun ω ↦ D ω ^ 2 | m] ω ∂P ≤ ∫ ω in U, (0 : ℝ) ∂P := by
          refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
            (integrableOn_const (by finiteness)) ?_
          filter_upwards [ae_restrict_of_ae hcond_var, ae_restrict_mem (hm U hU_m)] with ω hcv hU
          simpa [(hU_sub hU).2.2] using hcv
        rw [setIntegral_condExp hm hD2 hU_m]
        rw [setIntegral_condExp hm hD2 hU_m, integral_zero] at hle
        exact le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
      have hD_ae : ∀ᵐ ω ∂P.restrict U, D ω = 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          hD2.integrableOn).mp hD2_zero).mono fun ω hω ↦ sq_eq_zero_iff.mp hω
      exact lintegral_piece_le_measure_of_zero hD_ae
    · exact lintegral_piece_le_measure_of_box hm hU_m hD_meas hD_int hD2 hν_meas hcond_var
        hcond_tail hlam hU_sub
  have hcover_ae : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ ⋃ p, piece p := by
    filter_upwards [hv_nn, hK_ge, hν_nn] with ω hv0 hK1 hν0 hωA
    rcases hv0.eq_or_lt with hv_eq | hv_pos
    · exact Set.mem_iUnion.mpr ⟨none, hωA, hv_eq.symm⟩
    · rcases hν0.eq_or_lt with hν_eq | hν_pos
      · exact Set.mem_iUnion.mpr ⟨some none, hωA, hv_pos, hν_eq.symm⟩
      · obtain ⟨b, hb⟩ := exists_zpow_le_lt hr_gt hv_pos
        obtain ⟨c, hc⟩ := exists_zpow_le_lt hr_gt (zero_lt_one.trans_le hK1)
        obtain ⟨d, hd⟩ := exists_zpow_le_lt hr_gt hν_pos
        exact Set.mem_iUnion.mpr ⟨some (some (b, c, d)), ⟨⟨⟨⟨hωA, hK1⟩, hb⟩, hc⟩, hd⟩⟩
  have hset_lint : ∀ T : Set Ω, MeasurableSet[m] T →
      ∫⁻ ω in T, ENNReal.ofReal (f ω) ∂P ≤ P T := fun T hT_m ↦ by
    have hT_mΩ : MeasurableSet[mΩ] T := hm T hT_m
    have hUnion_eq : ∫⁻ ω in T, ENNReal.ofReal (f ω) ∂P =
        ∫⁻ ω in ⋃ p, (T ∩ piece p), ENNReal.ofReal (f ω) ∂P := by
      have hU_mΩ : MeasurableSet[mΩ] (⋃ p, (T ∩ piece p)) :=
        MeasurableSet.iUnion fun p ↦ hT_mΩ.inter (hm _ (hpiece_m p))
      rw [← lintegral_indicator hT_mΩ, ← lintegral_indicator hU_mΩ]
      refine lintegral_congr_ae (hcover_ae.mono fun ω hcov ↦ ?_)
      by_cases hωT : ω ∈ T
      · by_cases hωA : ω ∈ A
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov hωA)
          have hmem : ω ∈ ⋃ p, (T ∩ piece p) := Set.mem_iUnion.mpr ⟨p, hωT, hp⟩
          simp [hωT, hmem]
        · have hfz : ENNReal.ofReal (f ω) = 0 := by simp [f, hωA]
          by_cases hmem : ω ∈ ⋃ p, (T ∩ piece p) <;> simp [hωT, hmem, hfz]
      · have hnot : ω ∉ ⋃ p, (T ∩ piece p) := by
          simp only [Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and]
          exact fun _ h ↦ absurd h hωT
        simp [hωT, hnot]
    rw [hUnion_eq, lintegral_iUnion (fun p ↦ hT_mΩ.inter (hm _ (hpiece_m p)))
      (fun p₁ p₂ hne ↦ (hpiece_disj hne).mono Set.inter_subset_right Set.inter_subset_right)]
    calc
      ∑' p, ∫⁻ ω in T ∩ piece p, ENNReal.ofReal (f ω) ∂P
          ≤ ∑' p, P (T ∩ piece p) :=
            tsum_le_tsum fun p ↦ hpiece_le p (T ∩ piece p) Set.inter_subset_right
              (hT_m.inter (hpiece_m p))
      _ = P (⋃ p, (T ∩ piece p)) :=
          (measure_iUnion (fun p₁ p₂ hne ↦ (hpiece_disj hne).mono Set.inter_subset_right
            Set.inter_subset_right) (fun p ↦ hT_mΩ.inter (hm _ (hpiece_m p)))).symm
      _ ≤ P T := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> positivity
  have hf_int : Integrable f P := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_def]
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn _)]
    have h1 := hset_lint Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    exact h1.trans_lt (measure_lt_top P Set.univ)
  refine ⟨hf_int, ?_⟩
  let B : Set Ω := {ω | (1 : ℝ) < P[f | m] ω}
  have hB_m : MeasurableSet[m] B :=
    measurableSet_const_lt_of_stronglyMeasurable stronglyMeasurable_condExp 1
  have hPB : P B = 0 := by
    by_contra hne
    let g : Ω → ℝ := P[f | m]
    let hdiff : Ω → ℝ := fun ω ↦ g ω - 1
    have hpos : 0 < ∫ ω in B, hdiff ω ∂P := by
      have hsupp : Function.support hdiff ∩ B = B := by
        ext ω; simp only [Set.mem_inter_iff, Function.mem_support, hdiff,
          Set.mem_ofPred_eq, B, g]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨sub_ne_zero.mpr h.ne', h⟩⟩
      have hint_diff : IntegrableOn hdiff B P :=
        (integrable_condExp.sub (integrable_const (1 : ℝ))).integrableOn
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem (hm B hB_m)).mono fun ω hω ↦ sub_nonneg.mpr (le_of_lt hω)) hint_diff]
      rwa [hsupp, pos_iff_ne_zero]
    have hle_B : ∫ ω in B, g ω ∂P ≤ P.real B := by
      rw [setIntegral_condExp hm hf_int hB_m,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.restrict]
      exact (ENNReal.toReal_mono (measure_ne_top P B) (hset_lint B hB_m)).trans_eq rfl
    dsimp only [hdiff] at hpos
    rw [integral_sub integrable_condExp.integrableOn (integrableOn_const (by finiteness)),
      setIntegral_const, smul_eq_mul, mul_one] at hpos
    linarith
  rw [EventuallyLE, ae_iff]
  refine (congr_arg P ?_).trans hPB
  ext ω; simp [B, f]

end ConditionalTruncatedMGF

end ProbabilityTheory

namespace MeasureTheory

/-! ### 2. Freedman exponential supermartingale and fixed-parameter tail bound -/

section FreedmanSupermartingale

variable {Ω : Type*}

/-- The truncated exponential process
`exp (lam * M n ω - C * lam ^ 2 * ∑ i < n, w i ω ^ 2) * (⋂ i < n, A i lam).indicator 1 ω`. -/
def tailSubgaussianExpProcess (M : ℕ → Ω → ℝ) (w : ℕ → Ω → ℝ)
    (A : ℕ → ℝ → Set Ω) (C lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * M n ω - C * lam ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2) *
    (⋂ i ∈ Finset.range n, A i lam).indicator (fun _ ↦ (1 : ℝ)) ω

/-- Definitional equation for `MeasureTheory.tailSubgaussianExpProcess`. -/
theorem tailSubgaussianExpProcess_def (M : ℕ → Ω → ℝ) (w : ℕ → Ω → ℝ)
    (A : ℕ → ℝ → Set Ω) (C lam : ℝ) (n : ℕ) (ω : Ω) :
    tailSubgaussianExpProcess M w A C lam n ω =
      Real.exp (lam * M n ω - C * lam ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2) *
        (⋂ i ∈ Finset.range n, A i lam).indicator (fun _ ↦ (1 : ℝ)) ω := (rfl)

/-- Value of `MeasureTheory.tailSubgaussianExpProcess` at time `0`. -/
@[simp, grind =]
theorem tailSubgaussianExpProcess_zero (M : ℕ → Ω → ℝ) (w : ℕ → Ω → ℝ)
    (A : ℕ → ℝ → Set Ω) (C lam : ℝ) (ω : Ω) :
    tailSubgaussianExpProcess M w A C lam 0 ω = Real.exp (lam * M 0 ω) := by
  simp [tailSubgaussianExpProcess_def]

/-- Nonnegativity of `MeasureTheory.tailSubgaussianExpProcess`. -/
theorem tailSubgaussianExpProcess_nonneg (M : ℕ → Ω → ℝ) (w : ℕ → Ω → ℝ)
    (A : ℕ → ℝ → Set Ω) (C lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ tailSubgaussianExpProcess M w A C lam n ω := by
  classical
  dsimp only [tailSubgaussianExpProcess]
  refine mul_nonneg (Real.exp_pos _).le ?_
  rw [Set.indicator_apply]; split_ifs <;> norm_num

/-- Multiplicative one-step recurrence for `MeasureTheory.tailSubgaussianExpProcess`. -/
theorem tailSubgaussianExpProcess_succ (M : ℕ → Ω → ℝ) (w : ℕ → Ω → ℝ)
    (A : ℕ → ℝ → Set Ω) (C lam : ℝ) (k : ℕ) (ω : Ω) :
    tailSubgaussianExpProcess M w A C lam (k + 1) ω =
      tailSubgaussianExpProcess M w A C lam k ω *
        ((A k lam).indicator (fun _ ↦ (1 : ℝ)) ω *
          Real.exp (lam * (M (k + 1) ω - M k ω) - C * lam ^ 2 * w k ω ^ 2)) := by
  dsimp only [tailSubgaussianExpProcess]
  have hexp : Real.exp (lam * M (k + 1) ω -
        C * lam ^ 2 * ∑ i ∈ Finset.range (k + 1), w i ω ^ 2) =
      Real.exp (lam * M k ω - C * lam ^ 2 * ∑ i ∈ Finset.range k, w i ω ^ 2) *
        Real.exp (lam * (M (k + 1) ω - M k ω) - C * lam ^ 2 * w k ω ^ 2) := by
    rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
  have hset : (⋂ i ∈ Finset.range (k + 1), A i lam) =
      (⋂ i ∈ Finset.range k, A i lam) ∩ A k lam := by
    ext x; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
    refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩,
      fun ⟨h1, h2⟩ i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact h1 i hlt
    · exact h2
  have hind : (⋂ i ∈ Finset.range (k + 1), A i lam).indicator (fun _ ↦ (1 : ℝ)) ω =
      (⋂ i ∈ Finset.range k, A i lam).indicator (fun _ ↦ (1 : ℝ)) ω *
        (A k lam).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [hset]
    by_cases h1 : ω ∈ ⋂ i ∈ Finset.range k, A i lam <;> by_cases h2 : ω ∈ A k lam
    · have h12 : ω ∈ (⋂ i ∈ Finset.range k, A i lam) ∩ A k lam := ⟨h1, h2⟩
      rw [Set.indicator_of_mem h12, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
    · have h12 : ω ∉ (⋂ i ∈ Finset.range k, A i lam) ∩ A k lam := fun h ↦ h2 h.2
      rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h2, mul_zero]
    · have h12 : ω ∉ (⋂ i ∈ Finset.range k, A i lam) ∩ A k lam := fun h ↦ h1 h.1
      rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1, zero_mul]
    · have h12 : ω ∉ (⋂ i ∈ Finset.range k, A i lam) ∩ A k lam := fun h ↦ h1 h.1
      rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1, zero_mul]
  rw [hexp, hind]; ring

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Freedman exponential supermartingale for conditionally tail sub-Gaussian martingales**. -/
theorem supermartingale_tailSubgaussianExpProcess [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M v K w : ℕ → Ω → ℝ}
    (hM0 : M 0 =ᵐ[P] 0) (hM_adp : StronglyAdapted ℱ M)
    (hv_meas : ∀ i, StronglyMeasurable[ℱ i] (v i))
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i))
    (hw_meas : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hv_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ v i ω)
    (hv_zero : ∀ i, ∀ᵐ ω ∂P, v i ω = 0 → M (i + 1) ω - M i ω = 0)
    (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω) (hw_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) P)
    (hcond_var : ∀ i, P[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2)
    (hcond_tail : ∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
      (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
    Supermartingale (tailSubgaussianExpProcess M w 𝒜 9 lam) ℱ P := by
  intro J 𝒜
  classical
  let Z := tailSubgaussianExpProcess M w 𝒜 9 lam
  have hadp : StronglyAdapted ℱ Z := fun n ↦ by
    have hw_m : StronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, w i ω ^ 2) := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.range n, w i ω ^ 2) =
        ∑ i ∈ Finset.range n, fun ω ↦ w i ω ^ 2 by ext ω; simp]
      exact Finset.stronglyMeasurable_sum _ fun i hi ↦
        ((hw_meas i).mono (ℱ.mono (Finset.mem_range.mp hi).le)).pow 2
    have hA_m : MeasurableSet[ℱ n] (⋂ i ∈ Finset.range n, 𝒜 i lam) :=
      MeasurableSet.biInter (Finset.range n).countable_toSet fun i hi ↦
        ℱ.mono (Finset.mem_range.mp hi).le _ (measurableSet_tailSubgaussianCutoff
          (stronglyMeasurable_tailSubgaussianScale (hv_meas i) (hK_meas i) (hw_meas i))
          (hv_meas i) (hK_meas i) (1 / 8) lam)
    have hexp : StronglyMeasurable[ℱ n]
        (fun ω ↦ Real.exp (lam * M n ω - 9 * lam ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2)) :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hM_adp n).const_mul lam).sub (hw_m.const_mul (9 * lam ^ 2)))
    exact hexp.mul (stronglyMeasurable_const.indicator hA_m)
  have hstep : ∀ k, Integrable (Z k) P → Integrable (Z (k + 1)) P ∧
      P[Z (k + 1) | ℱ k] ≤ᵐ[P] Z k := fun k hZk_int ↦ by
    have hD_meas : AEStronglyMeasurable (fun ω ↦ M (k + 1) ω - M k ω) P :=
      (((hM_adp (k + 1)).mono (ℱ.le (k + 1))).sub ((hM_adp k).mono (ℱ.le k))).aestronglyMeasurable
    obtain ⟨hYk_int, hYk_ce⟩ := ProbabilityTheory.condExp_exp_mul_le_of_condTailSubgaussian
      (ℱ.le k) hD_meas (hD2 k) (hv_meas k) (hK_meas k) (hw_meas k) (hv_nn k) (hv_zero k)
      (hK_ge k) (hw_nn k) (hcond_var k) (hcond_tail k) hlam
    let Yk : Ω → ℝ := fun ω ↦ (𝒜 k lam).indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (lam * (M (k + 1) ω - M k ω) - 9 * lam ^ 2 * w k ω ^ 2)
    have hYk_nn : ∀ ω, 0 ≤ Yk ω := fun ω ↦ by
      dsimp only [Yk]; rw [Set.indicator_apply]; split_ifs <;> positivity
    have hZk1_eq : Z (k + 1) = fun ω ↦ Z k ω * Yk ω := by
      ext ω; exact tailSubgaussianExpProcess_succ M w 𝒜 9 lam k ω
    let ZN : ℕ → Ω → ℝ := fun N ω ↦ min (Z k ω) (N : ℝ)
    have hZN_sm : ∀ N : ℕ, StronglyMeasurable[ℱ k] (ZN N) := fun N ↦ by
      let _ : MeasurableSpace Ω := ℱ k
      exact (hadp k).inf stronglyMeasurable_const
    have hZN_int_bound : ∀ N : ℕ, ∫ ω, ZN N ω * Yk ω ∂P ≤ ∫ ω, Z k ω ∂P := fun N ↦ by
      have hZN_nn : ∀ ω, 0 ≤ ZN N ω := fun ω ↦
        le_min (tailSubgaussianExpProcess_nonneg _ _ _ _ _ _ _) (Nat.cast_nonneg N)
      have hZN_int : Integrable (ZN N) P := hZk_int.mono'
        ((hZN_sm N).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hZN_nn ω)]
          exact min_le_left _ _)
      have hprod_int : Integrable (fun ω ↦ ZN N ω * Yk ω) P :=
        hYk_int.bdd_mul ((hZN_sm N).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hZN_nn ω)]; exact min_le_right _ _)
      have hce_le : P[fun ω ↦ ZN N ω * Yk ω | ℱ k] ≤ᵐ[P] ZN N := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hZN_sm N) hprod_int hYk_int,
          hYk_ce] with ω heq hle
        simp only [Pi.mul_apply, Pi.one_apply] at heq hle
        change P[ZN N * Yk | ℱ k] ω ≤ ZN N ω
        rw [heq]
        exact (mul_le_mul_of_nonneg_left hle (hZN_nn ω)).trans_eq (mul_one _)
      calc
        ∫ ω, ZN N ω * Yk ω ∂P = ∫ ω, P[fun ω ↦ ZN N ω * Yk ω | ℱ k] ω ∂P :=
          (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, ZN N ω ∂P := integral_mono_ae integrable_condExp hZN_int hce_le
        _ ≤ ∫ ω, Z k ω ∂P := integral_mono hZN_int hZk_int fun ω ↦ min_le_left _ _
    have hZk1_int : Integrable (Z (k + 1)) P := by
      refine ⟨((hadp (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable, ?_⟩
      dsimp only [Z]
      rw [hasFiniteIntegral_def]
      simp_rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (tailSubgaussianExpProcess_nonneg M w 𝒜 9 lam (k + 1) _)]
      have htend : Tendsto (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (ZN N ω * Yk ω) ∂P) atTop
          (𝓝 (∫⁻ ω, ENNReal.ofReal (Z (k + 1) ω) ∂P)) := by
        refine lintegral_tendsto_of_tendsto_of_monotone (fun N ↦
          (((hZN_sm N).mono (ℱ.le k)).aestronglyMeasurable.aemeasurable.mul
            hYk_int.aestronglyMeasurable.aemeasurable).ennreal_ofReal)
          (ae_of_all _ fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hmn)) (hYk_nn ω)))
          (ae_of_all _ fun ω ↦ (ENNReal.continuous_ofReal.tendsto _).comp (by
            rw [hZk1_eq]; refine Tendsto.mul_const _ ?_
            rw [tendsto_atTop_nhds]; intro U hU hmem
            obtain ⟨N, hN⟩ := exists_nat_ge (Z k ω)
            exact ⟨N, fun n hn ↦ by
              rwa [show ZN n ω = Z k ω from min_eq_left (hN.trans (Nat.cast_le.mpr hn))]⟩))
      have hle_top : ∫⁻ ω, ENNReal.ofReal (Z (k + 1) ω) ∂P ≤ ENNReal.ofReal (∫ ω, Z k ω ∂P) := by
        refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
        have hZN_int : Integrable (fun ω ↦ ZN N ω * Yk ω) P :=
          hYk_int.bdd_mul
            (((hadp k).mono (ℱ.le k)).inf stronglyMeasurable_const).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (le_min (tailSubgaussianExpProcess_nonneg _ _ _ _ _ _ _)
                (Nat.cast_nonneg N))]; exact min_le_right _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hZN_int (ae_of_all _ fun ω ↦
          mul_nonneg (le_min (tailSubgaussianExpProcess_nonneg _ _ _ _ _ _ _) (Nat.cast_nonneg N))
            (hYk_nn ω))]
        exact ENNReal.ofReal_le_ofReal (hZN_int_bound N)
      exact hle_top.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hZk1_int, ?_⟩
    have hce_mul : P[Z (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ Z k ω * P[Yk | ℱ k] ω := by
      have hZk1_mul : Z (k + 1) = Z k * Yk := hZk1_eq
      rw [hZk1_mul]
      exact condExp_mul_of_stronglyMeasurable_left (hadp k) (hZk1_mul ▸ hZk1_int) hYk_int
    filter_upwards [hce_mul, hYk_ce] with ω heq hle
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hle (tailSubgaussianExpProcess_nonneg _ _ _ _ _ _ _)).trans_eq
      (mul_one _)
  have hint : ∀ k, Integrable (Z k) P := fun k ↦ by
    induction k with
    | zero => exact (integrable_const (1 : ℝ)).congr (hM0.mono fun ω hω ↦ by simp [Z, hω])
    | succ k ih => exact (hstep k ih).1
  exact supermartingale_nat hadp hint fun k ↦ (hstep k (hint k)).2

/-- Unit-expectation bound `∫ ω, tailSubgaussianExpProcess ... n ω ∂P ≤ 1`. -/
theorem integral_tailSubgaussianExpProcess_le_one [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M v K w : ℕ → Ω → ℝ}
    (hM0 : M 0 =ᵐ[P] 0) (hM_adp : StronglyAdapted ℱ M)
    (hv_meas : ∀ i, StronglyMeasurable[ℱ i] (v i))
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i))
    (hw_meas : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hv_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ v i ω)
    (hv_zero : ∀ i, ∀ᵐ ω ∂P, v i ω = 0 → M (i + 1) ω - M i ω = 0)
    (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω) (hw_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) P)
    (hcond_var : ∀ i, P[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2)
    (hcond_tail : ∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
      (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i))
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
    ∫ ω, tailSubgaussianExpProcess M w 𝒜 9 lam n ω ∂P ≤ 1 := by
  intro J 𝒜
  have hsm := supermartingale_tailSubgaussianExpProcess hM0 hM_adp hv_meas hK_meas hw_meas hv_nn
    hv_zero hK_ge hw_nn hD2 hcond_var hcond_tail hlam
  have h0 : tailSubgaussianExpProcess M w 𝒜 9 lam 0 =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    hM0.mono fun ω hω ↦ by simp [tailSubgaussianExpProcess_zero, hω]
  calc
    ∫ ω, tailSubgaussianExpProcess M w 𝒜 9 lam n ω ∂P
        = ∫ ω, P[tailSubgaussianExpProcess M w 𝒜 9 lam n | ℱ 0] ω ∂P :=
          (integral_condExp (ℱ.le 0)).symm
    _ ≤ ∫ ω, tailSubgaussianExpProcess M w 𝒜 9 lam 0 ω ∂P :=
          integral_mono_ae integrable_condExp (hsm.integrable 0)
            (hsm.condExp_ae_le (Nat.zero_le n))
    _ = 1 := by rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Fixed-`lam` Chernoff tail bound on the cutoff intersection event. -/
theorem measureReal_mul_gt_inter_cutoff_le_exp [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M v K w : ℕ → Ω → ℝ}
    (hM0 : M 0 =ᵐ[P] 0) (hM_adp : StronglyAdapted ℱ M)
    (hv_meas : ∀ i, StronglyMeasurable[ℱ i] (v i))
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i))
    (hw_meas : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hv_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ v i ω)
    (hv_zero : ∀ i, ∀ᵐ ω ∂P, v i ω = 0 → M (i + 1) ω - M i ω = 0)
    (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω) (hw_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) P)
    (hcond_var : ∀ i, P[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2)
    (hcond_tail : ∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
      (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i))
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) (α : ℝ) :
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
    P.real ({ω | 9 * lam ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2 + α < lam * M n ω} ∩
      ⋂ i ∈ Finset.range n, 𝒜 i lam) ≤ Real.exp (-α) := by
  intro J 𝒜
  have hsm := supermartingale_tailSubgaussianExpProcess hM0 hM_adp hv_meas hK_meas hw_meas hv_nn
    hv_zero hK_ge hw_nn hD2 hcond_var hcond_tail hlam
  have hle1 := integral_tailSubgaussianExpProcess_le_one hM0 hM_adp hv_meas hK_meas hw_meas hv_nn
    hv_zero hK_ge hw_nn hD2 hcond_var hcond_tail hlam n
  have hsub : {ω | 9 * lam ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2 + α < lam * M n ω} ∩
      (⋂ i ∈ Finset.range n, 𝒜 i lam) ⊆
      {ω | Real.exp α ≤ tailSubgaussianExpProcess M w 𝒜 9 lam n ω} := by
    intro ω ⟨hlt, hmem⟩
    simp only [Set.mem_ofPred_eq, tailSubgaussianExpProcess_def] at hlt ⊢
    rw [Set.indicator_of_mem hmem, mul_one, Real.exp_le_exp]; linarith
  have hmeas : Real.exp α * P.real {ω | Real.exp α ≤ tailSubgaussianExpProcess M w 𝒜 9 lam n ω} ≤
      1 := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦
        tailSubgaussianExpProcess_nonneg M w 𝒜 9 lam n ω)
        (hsm.integrable n) (Real.exp α)).trans hle1
  have hreal : P.real {ω | Real.exp α ≤ tailSubgaussianExpProcess M w 𝒜 9 lam n ω} ≤
      Real.exp (-α) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos α)]; exact hmeas
  exact (measureReal_mono hsub).trans hreal

end FreedmanSupermartingale

/-! ### 3. Dyadic grid union bound over random scales -/

section DyadicUnionBound

variable {Ω : Type*}

/-- Running maximum scale `sup_{i < n} (J i ω * v i ω * √(K i ω))` floored at `0`. -/
def tailSubgaussianMaxScale (J v K : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range n).fold max 0 (fun i ↦ J i ω * v i ω * √(K i ω))

/-- Definitional equation for `MeasureTheory.tailSubgaussianMaxScale`. -/
theorem tailSubgaussianMaxScale_def (J v K : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    tailSubgaussianMaxScale J v K n ω =
      (Finset.range n).fold max 0 (fun i ↦ J i ω * v i ω * √(K i ω)) := (rfl)

/-- Value of `MeasureTheory.tailSubgaussianMaxScale` at `n = 0`. -/
@[simp, grind =]
theorem tailSubgaussianMaxScale_zero (J v K : ℕ → Ω → ℝ) (ω : Ω) :
    tailSubgaussianMaxScale J v K 0 ω = 0 := by
  simp [tailSubgaussianMaxScale_def]

/-- Recurrence for `MeasureTheory.tailSubgaussianMaxScale` at `n + 1`. -/
theorem tailSubgaussianMaxScale_succ (J v K : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    tailSubgaussianMaxScale J v K (n + 1) ω =
      max (tailSubgaussianMaxScale J v K n ω) (J n ω * v n ω * √(K n ω)) := by
  dsimp only [tailSubgaussianMaxScale]
  rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, max_comm]

/-- `MeasureTheory.tailSubgaussianMaxScale` is always nonnegative. -/
theorem tailSubgaussianMaxScale_nonneg (J v K : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ tailSubgaussianMaxScale J v K n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [tailSubgaussianMaxScale_succ]; exact le_max_of_le_left ih

/-- Each step scale `J i ω * v i ω * √(K i ω)` for `i < n` is bounded by
`MeasureTheory.tailSubgaussianMaxScale J v K n ω`. -/
theorem le_tailSubgaussianMaxScale (J v K : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (ω : Ω) :
    J i ω * v i ω * √(K i ω) ≤ tailSubgaussianMaxScale J v K n ω := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tailSubgaussianMaxScale_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact le_max_of_le_left (ih hlt)
    · exact le_max_right _ _

/-- Strong measurability of `MeasureTheory.tailSubgaussianMaxScale` with respect to `m`. -/
theorem stronglyMeasurable_tailSubgaussianMaxScale {m : MeasurableSpace Ω}
    {J v K : ℕ → Ω → ℝ} {n : ℕ}
    (hJ : ∀ i < n, StronglyMeasurable[m] (J i))
    (hv : ∀ i < n, StronglyMeasurable[m] (v i))
    (hK : ∀ i < n, StronglyMeasurable[m] (K i)) :
    StronglyMeasurable[m] (tailSubgaussianMaxScale J v K n) := by
  induction n with
  | zero =>
    have h0 : tailSubgaussianMaxScale J v K 0 = fun _ ↦ (0 : ℝ) :=
      funext (tailSubgaussianMaxScale_zero J v K)
    rw [h0]; exact stronglyMeasurable_const
  | succ n ih =>
    have hrec : tailSubgaussianMaxScale J v K (n + 1) =
        fun ω ↦ max (tailSubgaussianMaxScale J v K n ω) (J n ω * v n ω * √(K n ω)) :=
      funext (tailSubgaussianMaxScale_succ J v K n)
    rw [hrec]
    have hJn := hJ n (Nat.lt_succ_self n)
    have hvn := hv n (Nat.lt_succ_self n)
    have hKn := hK n (Nat.lt_succ_self n)
    have hsqrt : StronglyMeasurable[m] (fun ω ↦ √(K n ω)) := by
      let _ : MeasurableSpace Ω := m
      exact hKn.measurable.sqrt.stronglyMeasurable
    exact (ih (fun i hi ↦ hJ i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hv i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hK i (Nat.lt_succ_of_lt hi))).sup ((hJn.mul hvn).mul hsqrt)

/-- Minimal cutoff parameter `λ_min(ω) = c₀ / tailSubgaussianMaxScale J v K n ω`. -/
def tailSubgaussianLamMin (J v K : ℕ → Ω → ℝ) (c₀ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  c₀ / tailSubgaussianMaxScale J v K n ω

/-- Definitional equation for `MeasureTheory.tailSubgaussianLamMin`. -/
theorem tailSubgaussianLamMin_def (J v K : ℕ → Ω → ℝ) (c₀ : ℝ) (n : ℕ) (ω : Ω) :
    tailSubgaussianLamMin J v K c₀ n ω = c₀ / tailSubgaussianMaxScale J v K n ω := (rfl)

/-- Pointwise evaluation of `MeasureTheory.tailSubgaussianLamMin`. -/
@[simp, grind =]
theorem tailSubgaussianLamMin_apply (J v K : ℕ → Ω → ℝ) (c₀ : ℝ) (n : ℕ) (ω : Ω) :
    tailSubgaussianLamMin J v K c₀ n ω = c₀ / tailSubgaussianMaxScale J v K n ω := (rfl)

/-- Nonnegativity of `MeasureTheory.tailSubgaussianLamMin` when `0 ≤ c₀`. -/
theorem tailSubgaussianLamMin_nonneg (J v K : ℕ → Ω → ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (n : ℕ) (ω : Ω) :
    0 ≤ tailSubgaussianLamMin J v K c₀ n ω :=
  div_nonneg hc₀ (tailSubgaussianMaxScale_nonneg J v K n ω)

/-- Strong measurability of `MeasureTheory.tailSubgaussianLamMin` with respect to `m`. -/
theorem stronglyMeasurable_tailSubgaussianLamMin {m : MeasurableSpace Ω}
    {J v K : ℕ → Ω → ℝ} {n : ℕ}
    (hJ : ∀ i < n, StronglyMeasurable[m] (J i))
    (hv : ∀ i < n, StronglyMeasurable[m] (v i))
    (hK : ∀ i < n, StronglyMeasurable[m] (K i)) (c₀ : ℝ) :
    StronglyMeasurable[m] (tailSubgaussianLamMin J v K c₀ n) :=
  stronglyMeasurable_const.div (stronglyMeasurable_tailSubgaussianMaxScale hJ hv hK)

/-- Variance-optimal exponential parameter `λ*(ω) = √(α / ∑ i ∈ range n, w i ω ^ 2)`. -/
def tailSubgaussianLamStar (w : ℕ → Ω → ℝ) (n : ℕ) (α : ℝ) (ω : Ω) : ℝ :=
  √(α / ∑ i ∈ Finset.range n, w i ω ^ 2)

/-- Definitional equation for `MeasureTheory.tailSubgaussianLamStar`. -/
theorem tailSubgaussianLamStar_def (w : ℕ → Ω → ℝ) (n : ℕ) (α : ℝ) (ω : Ω) :
    tailSubgaussianLamStar w n α ω = √(α / ∑ i ∈ Finset.range n, w i ω ^ 2) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.tailSubgaussianLamStar`. -/
@[simp, grind =]
theorem tailSubgaussianLamStar_apply (w : ℕ → Ω → ℝ) (n : ℕ) (α : ℝ) (ω : Ω) :
    tailSubgaussianLamStar w n α ω = √(α / ∑ i ∈ Finset.range n, w i ω ^ 2) := (rfl)

/-- Nonnegativity of `MeasureTheory.tailSubgaussianLamStar`. -/
theorem tailSubgaussianLamStar_nonneg (w : ℕ → Ω → ℝ) (n : ℕ) (α : ℝ) (ω : Ω) :
    0 ≤ tailSubgaussianLamStar w n α ω :=
  Real.sqrt_nonneg _

/-- Strong measurability of `MeasureTheory.tailSubgaussianLamStar` with respect to `m`. -/
theorem stronglyMeasurable_tailSubgaussianLamStar {m : MeasurableSpace Ω}
    {w : ℕ → Ω → ℝ} {n : ℕ} (hw : ∀ i < n, StronglyMeasurable[m] (w i)) (α : ℝ) :
    StronglyMeasurable[m] (tailSubgaussianLamStar w n α) := by
  have hsum : StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ Finset.range n, w i ω ^ 2) := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.range n, w i ω ^ 2) =
      ∑ i ∈ Finset.range n, fun ω ↦ w i ω ^ 2 by ext ω; simp]
    exact Finset.stronglyMeasurable_sum _ fun i hi ↦ (hw i (Finset.mem_range.mp hi)).pow 2
  have hdiv : StronglyMeasurable[m] (fun ω ↦ α / ∑ i ∈ Finset.range n, w i ω ^ 2) :=
    stronglyMeasurable_const.div hsum
  let _ : MeasurableSpace Ω := m
  exact hdiv.measurable.sqrt.stronglyMeasurable

/-- The dyadic-grid scale event `{ω | exp (-B) ≤ min (lamStar ω) (lamMin ω) ∧
max (lamStar ω) (lamMin ω) ≤ exp B}`. -/
def tailSubgaussianScaleEvent (lamStar lamMin : Ω → ℝ) (B : ℕ) : Set Ω :=
  {ω | Real.exp (-(B : ℝ)) ≤ min (lamStar ω) (lamMin ω) ∧
    max (lamStar ω) (lamMin ω) ≤ Real.exp (B : ℝ)}

/-- Definitional equation for `MeasureTheory.tailSubgaussianScaleEvent`. -/
theorem tailSubgaussianScaleEvent_def (lamStar lamMin : Ω → ℝ) (B : ℕ) :
    tailSubgaussianScaleEvent lamStar lamMin B =
      {ω | Real.exp (-(B : ℝ)) ≤ min (lamStar ω) (lamMin ω) ∧
        max (lamStar ω) (lamMin ω) ≤ Real.exp (B : ℝ)} := (rfl)

/-- Membership equivalence for `MeasureTheory.tailSubgaussianScaleEvent`. -/
@[simp, grind =]
theorem mem_tailSubgaussianScaleEvent (lamStar lamMin : Ω → ℝ) (B : ℕ) (ω : Ω) :
    ω ∈ tailSubgaussianScaleEvent lamStar lamMin B ↔
      Real.exp (-(B : ℝ)) ≤ min (lamStar ω) (lamMin ω) ∧
        max (lamStar ω) (lamMin ω) ≤ Real.exp (B : ℝ) := Iff.rfl

/-- `m`-measurability of `MeasureTheory.tailSubgaussianScaleEvent`. -/
theorem measurableSet_tailSubgaussianScaleEvent {m : MeasurableSpace Ω}
    {lamStar lamMin : Ω → ℝ} (h1 : StronglyMeasurable[m] lamStar)
    (h2 : StronglyMeasurable[m] lamMin) (B : ℕ) :
    MeasurableSet[m] (tailSubgaussianScaleEvent lamStar lamMin B) := by
  have heq : tailSubgaussianScaleEvent lamStar lamMin B =
      ({ω | Real.exp (-(B : ℝ)) ≤ lamStar ω} ∩ {ω | Real.exp (-(B : ℝ)) ≤ lamMin ω}) ∩
        ({ω | lamStar ω ≤ Real.exp (B : ℝ)} ∩ {ω | lamMin ω ≤ Real.exp (B : ℝ)}) := by
    ext ω
    simp only [mem_tailSubgaussianScaleEvent, Set.mem_inter_iff, Set.mem_ofPred_eq,
      le_min_iff, max_le_iff]
  rw [heq]
  exact ((measurableSet_const_le_of_stronglyMeasurable h1 (Real.exp (-(B : ℝ)))).inter
    (measurableSet_const_le_of_stronglyMeasurable h2 (Real.exp (-(B : ℝ))))).inter
    ((measurableSet_le_const_of_stronglyMeasurable h1 (Real.exp (B : ℝ))).inter
      (measurableSet_le_const_of_stronglyMeasurable h2 (Real.exp (B : ℝ))))

private lemma exists_int_mem_Icc_exp_le_and_le_exp_one_mul {B : ℕ} {x : ℝ}
    (hlo : Real.exp (-(B : ℝ)) ≤ x) (hhi : x ≤ Real.exp (B : ℝ)) :
    ∃ k ∈ Finset.Icc (-B : ℤ) B, Real.exp (k : ℝ) ≤ x ∧ x ≤ Real.exp 1 * Real.exp (k : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hlo
  let k : ℤ := ⌊Real.log x⌋
  refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Int.le_floor]
    exact_mod_cast Real.exp_le_exp.mp (hlo.trans_eq (Real.exp_log hx_pos).symm)
  · have h1 : (k : ℝ) ≤ Real.log x := Int.floor_le _
    have h2 : Real.log x ≤ (B : ℝ) :=
      (Real.log_le_log hx_pos hhi).trans_eq (Real.log_exp (B : ℝ))
    exact Int.cast_le.mp (h1.trans h2)
  · exact (Real.exp_le_exp.mpr (Int.floor_le _)).trans_eq (Real.exp_log hx_pos)
  · have hlt : Real.log x < (k : ℝ) + 1 := Int.lt_floor_add_one _
    calc
      x = Real.exp (Real.log x) := (Real.exp_log hx_pos).symm
      _ ≤ Real.exp (1 + (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp (k : ℝ) := Real.exp_add 1 (k : ℝ)

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Dyadic grid union bound over random sub-Gaussian scales**: on the event
`ℬ = tailSubgaussianScaleEvent lamStar lamMin B` where both `lamStar = √(α / ∑_{i < n} w_i^2)`
and `lamMin = (1 / 8) / sup_{i < n} (J_i v_i √K_i)` lie in `[e^{-B}, e^B]`,
`P.real ({10 e * (lamStar * ∑_{i < n} w_i^2 + α / lamMin) < M n} ∩ ℬ) ≤ (2 B + 1) e^{-α}`. -/
theorem measureReal_gt_inter_scaleEvent_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M v K w : ℕ → Ω → ℝ}
    (hM0 : M 0 =ᵐ[P] 0) (hM_adp : StronglyAdapted ℱ M)
    (hv_meas : ∀ i, StronglyMeasurable[ℱ i] (v i))
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i))
    (hw_meas : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hv_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ v i ω)
    (hv_zero : ∀ i, ∀ᵐ ω ∂P, v i ω = 0 → M (i + 1) ω - M i ω = 0)
    (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω) (hw_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) P)
    (hcond_var : ∀ i, P[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2)
    (hcond_tail : ∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
      (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i))
    (n : ℕ) (B : ℕ) {α : ℝ} (hα : 0 < α) :
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let lamStar := tailSubgaussianLamStar w n α
    let lamMin := tailSubgaussianLamMin J v K (1 / 8) n
    let ℬ := tailSubgaussianScaleEvent lamStar lamMin B
    P.real ({ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 +
        α / lamMin ω) < M n ω} ∩ ℬ) ≤
      (2 * (B : ℝ) + 1) * Real.exp (-α) := by
  intro J lamStar lamMin ℬ
  let 𝒜 := fun i ↦ tailSubgaussianCutoff (J i) (v i) (K i) (1 / 8)
  let E_good : Set Ω := {ω | ∀ i ∈ Finset.range n, 0 ≤ v i ω}
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E_good := by
    filter_upwards [ae_all_iff.mpr hv_nn] with ω hω i _
    exact hω i
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsub : {ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 +
      α / lamMin ω) < M n ω} ∩ ℬ ∩ E_good ⊆
      ⋃ k ∈ Finset.Icc (-B : ℤ) B,
        ({ω | 9 * (Real.exp (k : ℝ)) ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2 + α <
          Real.exp (k : ℝ) * M n ω} ∩ ⋂ i ∈ Finset.range n, 𝒜 i (Real.exp (k : ℝ))) := by
    rintro ω ⟨⟨hM_gt, hℬ⟩, hgood⟩
    dsimp only [Set.mem_ofPred_eq] at hM_gt hgood
    rw [mem_tailSubgaussianScaleEvent] at hℬ
    obtain ⟨hlow, hhigh⟩ := hℬ
    let V : ℝ := ∑ i ∈ Finset.range n, w i ω ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlamStar_lo : Real.exp (-(B : ℝ)) ≤ lamStar ω := hlow.trans (min_le_left _ _)
    have hlamStar_hi : lamStar ω ≤ Real.exp (B : ℝ) := (le_max_left _ _).trans hhigh
    have hlamMin_lo : Real.exp (-(B : ℝ)) ≤ lamMin ω := hlow.trans (min_le_right _ _)
    have hlamMin_hi : lamMin ω ≤ Real.exp (B : ℝ) := (le_max_right _ _).trans hhigh
    have hlamStar_pos : 0 < lamStar ω := lt_of_lt_of_le (Real.exp_pos _) hlamStar_lo
    have hlamMin_pos : 0 < lamMin ω := lt_of_lt_of_le (Real.exp_pos _) hlamMin_lo
    let S : ℝ := tailSubgaussianMaxScale J v K n ω
    have hS_nn : 0 ≤ S := tailSubgaussianMaxScale_nonneg J v K n ω
    have hS_pos : 0 < S := by
      rcases hS_nn.eq_or_lt with hS0 | hS_lt
      · exfalso
        have hS0' : tailSubgaussianMaxScale J v K n ω = 0 := hS0.symm
        have h0 : lamMin ω = 0 := by
          dsimp only [lamMin, tailSubgaussianLamMin]; rw [hS0', div_zero]
        linarith
      · exact hS_lt
    have hlamMin_mul : lamMin ω * S = 1 / 8 := by
      dsimp only [lamMin, tailSubgaussianLamMin, S]
      exact div_mul_cancel₀ _ hS_pos.ne'
    have hmem_cut : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamMin ω → ω ∈ ⋂ i ∈ Finset.range n, 𝒜 i lam := by
      intro lam hlam0 hlam_le
      rw [Set.mem_iInter₂]; intro i hi
      rw [mem_tailSubgaussianCutoff]
      have hfac : 0 ≤ J i ω * v i ω * √(K i ω) :=
        mul_nonneg (mul_nonneg (tailSubgaussianScale_nonneg _ _ _ _) (hgood i hi))
          (Real.sqrt_nonneg _)
      have hle_S : J i ω * v i ω * √(K i ω) ≤ S :=
        le_tailSubgaussianMaxScale J v K (Finset.mem_range.mp hi) ω
      calc
        lam * J i ω * v i ω * √(K i ω) = lam * (J i ω * v i ω * √(K i ω)) := by ring
        _ ≤ lamMin ω * (J i ω * v i ω * √(K i ω)) := mul_le_mul_of_nonneg_right hlam_le hfac
        _ ≤ lamMin ω * S := mul_le_mul_of_nonneg_left hle_S hlamMin_pos.le
        _ = 1 / 8 := hlamMin_mul
    have hV_pos : 0 < V := by
      rcases hV_nn.eq_or_lt with hV0 | hV_lt
      · exfalso
        have hV0' : ∑ i ∈ Finset.range n, w i ω ^ 2 = 0 := hV0.symm
        have h0 : lamStar ω = 0 := by
          dsimp only [lamStar, tailSubgaussianLamStar]; rw [hV0', div_zero, Real.sqrt_zero]
        linarith
      · exact hV_lt
    have hlamStar_sq : lamStar ω ^ 2 = α / V := by
      dsimp only [lamStar, tailSubgaussianLamStar, V]; exact Real.sq_sqrt (div_nonneg hα.le hV_nn)
    have hα_div_star : α / lamStar ω = lamStar ω * V := by
      have h1 : lamStar ω ^ 2 * V = α := by rw [hlamStar_sq, div_mul_cancel₀ _ hV_pos.ne']
      rw [← h1]; field_simp [hlamStar_pos.ne']
    rcases le_or_gt (lamStar ω) (lamMin ω) with h_le | h_gt
    · obtain ⟨k, hk_mem, hlk, huk⟩ :=
        exists_int_mem_Icc_exp_le_and_le_exp_one_mul hlamStar_lo hlamStar_hi
      let lam : ℝ := Real.exp (k : ℝ)
      have hlam_pos : 0 < lam := Real.exp_pos _
      have hinv_le : α / lam ≤ Real.exp 1 * (α / lamStar ω) := by
        rw [div_le_iff₀ hlam_pos]
        calc
          α = (α / lamStar ω) * lamStar ω := (div_mul_cancel₀ _ hlamStar_pos.ne').symm
          _ ≤ (α / lamStar ω) * (Real.exp 1 * lam) :=
              mul_le_mul_of_nonneg_left huk (div_nonneg hα.le hlamStar_pos.le)
          _ = Real.exp 1 * (α / lamStar ω) * lam := by ring
      have h9_le : 9 * lam * V + α / lam ≤
          10 * Real.exp 1 * (lamStar ω * V + α / lamMin ω) := by
        have h1 : 9 * lam * V ≤ 9 * lamStar ω * V := by nlinarith
        have h2 : α / lam ≤ Real.exp 1 * (lamStar ω * V) := by rwa [hα_div_star] at hinv_le
        have h3 : (9 + Real.exp 1) * (lamStar ω * V) ≤ 10 * Real.exp 1 * (lamStar ω * V) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlamStar_pos.le hV_nn)
        have h4 : 0 ≤ 10 * Real.exp 1 * (α / lamMin ω) :=
          mul_nonneg (by positivity) (div_nonneg hα.le hlamMin_pos.le)
        nlinarith
      have hM_lt : 9 * lam ^ 2 * V + α < lam * M n ω := by
        have hlt1 : 9 * lam * V + α / lam < M n ω := h9_le.trans_lt hM_gt
        have hmul := mul_lt_mul_of_pos_left hlt1 hlam_pos
        have heq : lam * (9 * lam * V + α / lam) = 9 * lam ^ 2 * V + α := by
          field_simp [hlam_pos.ne']
        rwa [heq] at hmul
      exact Set.mem_biUnion hk_mem ⟨hM_lt, hmem_cut lam hlam_pos.le (hlk.trans h_le)⟩
    · obtain ⟨k, hk_mem, hlk, huk⟩ :=
        exists_int_mem_Icc_exp_le_and_le_exp_one_mul hlamMin_lo hlamMin_hi
      let lam : ℝ := Real.exp (k : ℝ)
      have hlam_pos : 0 < lam := Real.exp_pos _
      have hinv_le : α / lam ≤ Real.exp 1 * (α / lamMin ω) := by
        rw [div_le_iff₀ hlam_pos]
        calc
          α = (α / lamMin ω) * lamMin ω := (div_mul_cancel₀ _ hlamMin_pos.ne').symm
          _ ≤ (α / lamMin ω) * (Real.exp 1 * lam) :=
              mul_le_mul_of_nonneg_left huk (div_nonneg hα.le hlamMin_pos.le)
          _ = Real.exp 1 * (α / lamMin ω) * lam := by ring
      have h9_le : 9 * lam * V + α / lam ≤
          10 * Real.exp 1 * (lamStar ω * V + α / lamMin ω) := by
        have h1 : 9 * lam * V ≤ 9 * lamStar ω * V := by nlinarith [h_gt.le]
        have h2 : 9 * (lamStar ω * V) ≤ 10 * Real.exp 1 * (lamStar ω * V) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlamStar_pos.le hV_nn)
        have h3 : Real.exp 1 * (α / lamMin ω) ≤ 10 * Real.exp 1 * (α / lamMin ω) := by
          nlinarith [div_nonneg hα.le hlamMin_pos.le]
        nlinarith
      have hM_lt : 9 * lam ^ 2 * V + α < lam * M n ω := by
        have hlt1 : 9 * lam * V + α / lam < M n ω := h9_le.trans_lt hM_gt
        have hmul := mul_lt_mul_of_pos_left hlt1 hlam_pos
        have heq : lam * (9 * lam * V + α / lam) = 9 * lam ^ 2 * V + α := by
          field_simp [hlam_pos.ne']
        rwa [heq] at hmul
      exact Set.mem_biUnion hk_mem ⟨hM_lt, hmem_cut lam hlam_pos.le hlk⟩
  have hae_le : ({ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 +
      α / lamMin ω) < M n ω} ∩ ℬ) ≤ᵐ[P]
      ⋃ k ∈ Finset.Icc (-B : ℤ) B,
        ({ω | 9 * (Real.exp (k : ℝ)) ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2 + α <
          Real.exp (k : ℝ) * M n ω} ∩ ⋂ i ∈ Finset.range n, 𝒜 i (Real.exp (k : ℝ))) := by
    filter_upwards [hE_ae] with ω hωg hωm
    exact hsub ⟨hωm, hωg⟩
  have hcard : ((Finset.Icc (-B : ℤ) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ (B : ℤ) + 1 - (-B : ℤ) := by omega
    have hcast : (((B : ℤ) + 1 - (-B : ℤ)).toNat : ℝ) = ((B : ℤ) + 1 - (-B : ℤ) : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]; push_cast; ring
  calc
    P.real ({ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 +
        α / lamMin ω) < M n ω} ∩ ℬ)
        ≤ P.real (⋃ k ∈ Finset.Icc (-B : ℤ) B,
            ({ω | 9 * (Real.exp (k : ℝ)) ^ 2 * ∑ i ∈ Finset.range n, w i ω ^ 2 + α <
              Real.exp (k : ℝ) * M n ω} ∩ ⋂ i ∈ Finset.range n, 𝒜 i (Real.exp (k : ℝ)))) :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_le)
    _ ≤ ∑ k ∈ Finset.Icc (-B : ℤ) B, P.real ({ω | 9 * (Real.exp (k : ℝ)) ^ 2 *
          ∑ i ∈ Finset.range n, w i ω ^ 2 + α < Real.exp (k : ℝ) * M n ω} ∩
          ⋂ i ∈ Finset.range n, 𝒜 i (Real.exp (k : ℝ))) :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-B : ℤ) B, Real.exp (-α) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_mul_gt_inter_cutoff_le_exp hM0 hM_adp
            hv_meas hK_meas hw_meas hv_nn hv_zero hK_ge hw_nn hD2 hcond_var hcond_tail
            (Real.exp_pos (k : ℝ)).le n α
    _ = ((Finset.Icc (-B : ℤ) B).card : ℝ) * Real.exp (-α) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (B : ℝ) + 1) * Real.exp (-α) := by rw [hcard]

/-- **Two-sided dyadic grid union bound over random sub-Gaussian scales**. -/
theorem measureReal_abs_gt_inter_scaleEvent_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M v K w : ℕ → Ω → ℝ}
    (hM0 : M 0 =ᵐ[P] 0) (hM_adp : StronglyAdapted ℱ M)
    (hv_meas : ∀ i, StronglyMeasurable[ℱ i] (v i))
    (hK_meas : ∀ i, StronglyMeasurable[ℱ i] (K i))
    (hw_meas : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hv_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ v i ω)
    (hv_zero : ∀ i, ∀ᵐ ω ∂P, v i ω = 0 → M (i + 1) ω - M i ω = 0)
    (hK_ge : ∀ i, ∀ᵐ ω ∂P, 1 ≤ K i ω) (hw_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ w i ω)
    (hD2 : ∀ i, Integrable (fun ω ↦ (M (i + 1) ω - M i ω) ^ 2) P)
    (hcond_var : ∀ i, P[fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2)
    (hcond_tail : ∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
      (fun ω ↦ M (i + 1) ω - M i ω) (v i) (K i))
    (n : ℕ) (B : ℕ) {α : ℝ} (hα : 0 < α) :
    let J := fun i ↦ tailSubgaussianScale (v i) (K i) (w i)
    let lamStar := tailSubgaussianLamStar w n α
    let lamMin := tailSubgaussianLamMin J v K (1 / 8) n
    let ℬ := tailSubgaussianScaleEvent lamStar lamMin B
    P.real ({ω | 10 * Real.exp 1 * (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 +
        α / lamMin ω) < |M n ω|} ∩ ℬ) ≤
      2 * ((2 * (B : ℝ) + 1) * Real.exp (-α)) := by
  intro J lamStar lamMin ℬ
  have hM0_neg : (-M) 0 =ᵐ[P] 0 := hM0.mono fun ω hω ↦ by simp [hω]
  have hv_zero_neg : ∀ i, ∀ᵐ ω ∂P, v i ω = 0 → (-M) (i + 1) ω - (-M) i ω = 0 := fun i ↦
    (hv_zero i).mono fun ω hω hv0 ↦ by
      simp only [Pi.neg_apply]; rw [neg_sub_neg, sub_eq_zero]; exact (sub_eq_zero.mp (hω hv0)).symm
  have hD2_neg : ∀ i, Integrable (fun ω ↦ ((-M) (i + 1) ω - (-M) i ω) ^ 2) P := fun i ↦
    (hD2 i).congr (ae_of_all _ fun ω ↦ by simp only [Pi.neg_apply]; ring_nf)
  have hcond_var_neg : ∀ i,
      P[fun ω ↦ ((-M) (i + 1) ω - (-M) i ω) ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω ^ 2 := fun i ↦ by
    have heq : (fun ω ↦ ((-M) (i + 1) ω - (-M) i ω) ^ 2) = fun ω ↦ (M (i + 1) ω - M i ω) ^ 2 :=
      funext fun ω ↦ by simp only [Pi.neg_apply]; ring
    rw [heq]; exact hcond_var i
  have hcond_tail_neg : ∀ i, ProbabilityTheory.IsCondTailSubgaussian (ℱ i) P
      (fun ω ↦ (-M) (i + 1) ω - (-M) i ω) (v i) (K i) := fun i ↦ by
    have heq : (fun ω ↦ (-M) (i + 1) ω - (-M) i ω) = -(fun ω ↦ M (i + 1) ω - M i ω) :=
      funext fun ω ↦ by simp only [Pi.neg_apply]; ring
    rw [heq]; exact (hcond_tail i).neg
  have hpos := measureReal_gt_inter_scaleEvent_le hM0 hM_adp hv_meas hK_meas hw_meas hv_nn
    hv_zero hK_ge hw_nn hD2 hcond_var hcond_tail n B hα
  have hneg := measureReal_gt_inter_scaleEvent_le hM0_neg hM_adp.neg hv_meas hK_meas hw_meas
    hv_nn hv_zero_neg hK_ge hw_nn hD2_neg hcond_var_neg hcond_tail_neg n B hα
  let R : Ω → ℝ := fun ω ↦ 10 * Real.exp 1 *
    (lamStar ω * ∑ i ∈ Finset.range n, w i ω ^ 2 + α / lamMin ω)
  have hsub : {ω | R ω < |M n ω|} ∩ ℬ ⊆
      ({ω | R ω < M n ω} ∩ ℬ) ∪ ({ω | R ω < (-M) n ω} ∩ ℬ) := by
    rintro ω ⟨hlt, hωℬ⟩
    dsimp only [Set.mem_ofPred_eq, Pi.neg_apply] at hlt ⊢
    rcases lt_abs.mp hlt with h1 | h2
    · exact Or.inl ⟨h1, hωℬ⟩
    · exact Or.inr ⟨h2, hωℬ⟩
  calc
    P.real ({ω | R ω < |M n ω|} ∩ ℬ)
        ≤ P.real (({ω | R ω < M n ω} ∩ ℬ) ∪ ({ω | R ω < (-M) n ω} ∩ ℬ)) := measureReal_mono hsub
    _ ≤ P.real ({ω | R ω < M n ω} ∩ ℬ) + P.real ({ω | R ω < (-M) n ω} ∩ ℬ) :=
        measureReal_union_le _ _
    _ ≤ (2 * (B : ℝ) + 1) * Real.exp (-α) + (2 * (B : ℝ) + 1) * Real.exp (-α) :=
        add_le_add hpos hneg
    _ = 2 * ((2 * (B : ℝ) + 1) * Real.exp (-α)) := by ring

end DyadicUnionBound

end MeasureTheory

end
