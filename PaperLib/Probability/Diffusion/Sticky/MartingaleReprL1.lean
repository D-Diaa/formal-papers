module

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# `L¹` Brownian Martingale Representation Theorem

This module extends the finite-horizon Brownian Martingale Representation Theorem from square-
integrable random variables (`MemLp ξ 2 P`, proved in
`PaperLib.Probability.StochasticCalculus.MartingaleRepresentation`) to arbitrary integrable
terminal random variables (`Integrable ξ P`) on raw filtrations satisfying
`ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`, without right-continuity or ambient
null-completion assumptions on `ℱ`.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_locallyBrownianIntegrable_condExp_ae_eq_of_integrable`: `L¹`
  Brownian martingale representation for conditional expectations `P[ξ | ℱ t]` (`t ≤ T`) and
  terminal `ξ`.
* `PaperLib.ProbabilityTheory.exists_locallyBrownianIntegrable_martingale_ae_eq`: `L¹` Brownian
  martingale representation for any `(ℱ, P)`-martingale `M` on `[0, T]`.
* `PaperLib.ProbabilityTheory.exists_wiener_l1_martingale_repr`: `[Nontrivial]` Wiener-space
  witness representing `|W 1|`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Smooth convex test function and weighted Itô energy estimate -/

section SmoothEnergyEstimate

private def smoothHypotSubOne (x : ℝ) : ℝ := Real.sqrt (x ^ 2 + 1) - 1

private lemma smoothHypotSubOne_props (x : ℝ) :
    smoothHypotSubOne 0 = 0 ∧ 0 ≤ smoothHypotSubOne x ∧ smoothHypotSubOne x ≤ |x| :=
  ⟨by simp [smoothHypotSubOne],
   sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])),
   sub_le_iff_le_add.mpr
     (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩)⟩

private lemma contDiff_smoothHypotSubOne : ContDiff ℝ 2 smoothHypotSubOne := by
  unfold smoothHypotSubOne
  have h1 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 + 1) :=
    ((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2).add contDiff_const
  exact (h1.sqrt fun _ ↦ by positivity).sub contDiff_const

private lemma hasDerivAt_sqrt_sq_add_one (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + 1)) (x / Real.sqrt (x ^ 2 + 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (1 : ℝ)
  convert HasDerivAt.sqrt h1 (by positivity) using 1; field_simp

private lemma deriv_smoothHypotSubOne (x : ℝ) :
    deriv smoothHypotSubOne x = x / Real.sqrt (x ^ 2 + 1) := by
  unfold smoothHypotSubOne
  exact ((hasDerivAt_sqrt_sq_add_one x).sub_const (1 : ℝ)).deriv

private lemma abs_deriv_smoothHypotSubOne_le_one (x : ℝ) : |deriv smoothHypotSubOne x| ≤ 1 := by
  rw [deriv_smoothHypotSubOne, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma deriv_deriv_smoothHypotSubOne (x : ℝ) :
    deriv (deriv smoothHypotSubOne) x = ((Real.sqrt (x ^ 2 + 1)) ^ 3)⁻¹ := by
  rw [funext deriv_smoothHypotSubOne]
  have hs_pos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hd : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt (y ^ 2 + 1))
      ((1 * Real.sqrt (x ^ 2 + 1) - x * (x / Real.sqrt (x ^ 2 + 1))) /
        Real.sqrt (x ^ 2 + 1) ^ 2) x :=
    (hasDerivAt_id' x).div (hasDerivAt_sqrt_sq_add_one x) hs_pos.ne'
  rw [hd.deriv]; have := hs_pos.ne'; field_simp; nlinarith [hs_sq]

private lemma deriv_deriv_smoothHypotSubOne_bounds (x : ℝ) :
    0 ≤ deriv (deriv smoothHypotSubOne) x ∧ deriv (deriv smoothHypotSubOne) x ≤ 1 ∧
      (|x| ≤ 1 → 1 / 8 ≤ deriv (deriv smoothHypotSubOne) x) := by
  rw [deriv_deriv_smoothHypotSubOne]
  refine ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀
    (Real.one_le_sqrt.mpr (by linarith [sq_nonneg x]))), fun hx ↦ ?_⟩
  rw [one_div]; refine inv_anti₀ (by positivity) ?_
  have hs_le : Real.sqrt (x ^ 2 + 1) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_abs x, abs_nonneg x]⟩
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_le 3).trans_eq (by norm_num)

private lemma ito_weighted_energy_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioc 0 T,
        (1 / 2) * deriv (deriv smoothHypotSubOne) (hW.itoIntegral H s ω) * (H s ω) ^ 2 ∂nnvolume)
      P ∧
    (∫ ω, (∫ s in Ioc 0 T,
        (1 / 2) * deriv (deriv smoothHypotSubOne) (hW.itoIntegral H s ω) * (H s ω) ^ 2 ∂nnvolume)
      ∂P) ≤ ∫ ω, |hW.itoIntegral H T ω| ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := hW.itoIntegral H
  have hM_ito : IsItoProcess ℱ W P M 0 H :=
    ⟨hW, hc, hW.isStronglyPredictable_itoIntegral hc hH, hW.ae_continuous_itoIntegral hc hH,
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero,
      hH.locallyBrownianIntegrable, by
        filter_upwards [hW.itoIntegral_zero_ae_eq hc hH,
          hW.localItoIntegral_eq_itoIntegral_indist hc hH] with ω h0 hloc t
        dsimp only [Pi.zero_apply] at h0 ⊢
        change hW.itoIntegral H t ω = hW.itoIntegral H 0 ω + _ + _; rw [h0, hloc t]; simp⟩
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv smoothHypotSubOne (M s ω) * H s ω
  have hG_pred : IsStronglyPredictable ℱ G :=
    ((contDiff_smoothHypotSubOne.continuous_deriv (by norm_num)).comp_stronglyMeasurable
      hM_ito.isStronglyPredictable_X).mul hH.isStronglyPredictable
  have hG_bi : BrownianIntegrable ℱ P G := ⟨hG_pred, fun S ↦
    (hH.memLp S).mono (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [Function.uncurry, G]; rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_deriv_smoothHypotSubOne_le_one _)
          (abs_nonneg _)).trans_eq (one_mul _))⟩
  let Q : Ω → ℝ := fun ω ↦ ∫ s in Ioc 0 T,
    (1 / 2) * deriv (deriv smoothHypotSubOne) (M s ω) * (H s ω) ^ 2 ∂nnvolume
  have hQ_ae : Q =ᵐ[P] fun ω ↦ smoothHypotSubOne (M T ω) - hW.itoIntegral G T ω := by
    filter_upwards [(hM_ito.comp_contDiff contDiff_smoothHypotSubOne).eq_indist.ae_eq_eval T,
      hW.itoIntegral_zero_ae_eq hc hH,
      (hW.localItoIntegral_eq_itoIntegral_indist hc hG_bi).ae_eq_eval T] with ω hcT h0 hlocG
    dsimp only [Pi.zero_apply] at h0
    have hM0 : smoothHypotSubOne (M 0 ω) = 0 := by
      change smoothHypotSubOne (hW.itoIntegral H 0 ω) = 0
      rw [h0, (smoothHypotSubOne_props 0).1]
    have hd : (∫ s in Ioc 0 T, (deriv smoothHypotSubOne (M s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
        (1 / 2) * deriv (deriv smoothHypotSubOne) (M s ω) * (H s ω) ^ 2) ∂nnvolume) = Q ω := by
      simp [Q]
    have hlocG' : hM_ito.isFilteredPreBrownian.localItoIntegral G T ω = hW.itoIntegral G T ω :=
      hlocG
    change smoothHypotSubOne (M T ω) = smoothHypotSubOne (M 0 ω) + _ +
      hM_ito.isFilteredPreBrownian.localItoIntegral G T ω at hcT
    rw [hM0, zero_add, hd, hlocG'] at hcT; linarith
  have hMT_int := (hW.memLp_itoIntegral hc hH T).integrable one_le_two
  have hψ_int : Integrable (fun ω ↦ smoothHypotSubOne (M T ω)) P :=
    hMT_int.norm.mono' (contDiff_smoothHypotSubOne.continuous.comp_aestronglyMeasurable
      hMT_int.aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothHypotSubOne_props _).2.1, Real.norm_eq_abs]
        exact (smoothHypotSubOne_props _).2.2)
  have hIG_int := (hW.memLp_itoIntegral hc hG_bi T).integrable one_le_two
  refine ⟨(hψ_int.sub hIG_int).congr hQ_ae.symm, ?_⟩
  rw [integral_congr_ae hQ_ae, integral_sub hψ_int hIG_int,
    hW.integral_itoIntegral_eq_zero hc hG_bi T, sub_zero]
  exact integral_mono hψ_int (hMT_int.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
    fun ω ↦ (smoothHypotSubOne_props (M T ω)).2.2

end SmoothEnergyEstimate

/-! ### 2. Dyadic `L¹` truncation, Borel–Cantelli energy envelope, and localization -/

section L1Approximation

private lemma tsum_geometric_ofReal_lt_top {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) :
    ∑' k : ℕ, ENNReal.ofReal (c * r ^ k) < ∞ := by
  by_cases hc0 : 0 ≤ c
  · simp_rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_pow hr0]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr hr1)))
  · push Not at hc0
    simp [fun k : ℕ ↦ ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hc0.le (pow_nonneg hr0 k))]

private lemma exists_trunc_seq_l1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_int : Integrable ξ P) :
    ∃ ξseq : ℕ → Ω → ℝ, (∀ k, StronglyMeasurable[ℱ T] (ξseq k)) ∧
      (∀ k, MemLp (ξseq k) 2 P) ∧ (∀ k, ∫ ω, |ξseq k ω - ξ ω| ∂P ≤ (1 / 32 : ℝ) ^ k) := by
  let raw (m : ℕ) : Ω → ℝ := {ω | |ξ ω| ≤ (m : ℝ)}.indicator ξ
  have hraw_sm (m : ℕ) : StronglyMeasurable[ℱ T] (raw m) :=
    hξ_meas.indicator (measurableSet_le hξ_meas.norm.measurable measurable_const)
  have hraw_lp (m : ℕ) : MemLp (raw m) 2 P :=
    MemLp.of_bound ((hraw_sm m).mono (ℱ.le T)).aestronglyMeasurable m (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [raw]
      by_cases h : |ξ ω| ≤ (m : ℝ) <;>
        [rwa [indicator_of_mem h]; (rw [indicator_of_notMem h, abs_zero]; positivity)])
  have hlim : Tendsto (fun m ↦ ∫ ω, |raw m ω - ξ ω| ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |ξ ω|)
      (fun m ↦ (((hraw_sm m).sub hξ_meas).mono (ℱ.le T) |>.norm).aestronglyMeasurable)
      (hξ_int.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
      (fun m ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]; dsimp [raw]
        by_cases h : |ξ ω| ≤ (m : ℝ) <;>
          [ (rw [indicator_of_mem h, sub_self, abs_zero]; exact abs_nonneg _);
            rw [indicator_of_notMem h, zero_sub, abs_neg] ])
      (.of_forall fun ω ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨M, hM⟩ := exists_nat_ge |ξ ω|
        filter_upwards [eventually_ge_atTop M] with m hm
        dsimp [raw]; rw [indicator_of_mem (hM.trans (Nat.cast_le.mpr hm)), sub_self, abs_zero])
  have hex (k : ℕ) : ∃ m : ℕ, ∫ ω, |raw m ω - ξ ω| ∂P ≤ (1 / 32 : ℝ) ^ k :=
    (hlim.eventually (Iic_mem_nhds (by positivity))).exists
  choose φ hφ using hex
  exact ⟨fun k ↦ raw (φ k), fun k ↦ hraw_sm (φ k), fun k ↦ hraw_lp (φ k), hφ⟩

private def stepEnergySum {Ω : Type*} (Zseq : ℕ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k * (Zseq (k + 1) s ω - Zseq k s ω) ^ 2)

private def limitIntegrand {Ω : Type*} (T : ℝ≥0) (Zseq : ℕ → ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if s ≤ T ∧ stepEnergySum Zseq s ω < ∞ then
    Zseq 0 s ω + ∑' k : ℕ, (Zseq (k + 1) s ω - Zseq k s ω) else 0

private def domEnvelope {Ω : Type*} (T : ℝ≥0) (Zseq : ℕ → ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if s ≤ T ∧ stepEnergySum Zseq s ω < ∞ then
    |Zseq 0 s ω| + 2 * Real.sqrt (stepEnergySum Zseq s ω).toReal else 0

private lemma ae_lintegral_stepEnergySum_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {Zseq : ℕ → ℝ≥0 → Ω → ℝ} (hZseq : ∀ k, BrownianIntegrable ℱ P (Zseq k))
    (hL1_step : ∀ k, ∫ ω, |hW.itoIntegral (Zseq (k + 1) - Zseq k) T ω| ∂P ≤ 4 * (1 / 32 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, ∫⁻ s in Ioc 0 T, stepEnergySum Zseq s ω ∂nnvolume < ∞ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ΔZ (k : ℕ) : ℝ≥0 → Ω → ℝ := Zseq (k + 1) - Zseq k
  have hΔZ (k : ℕ) : BrownianIntegrable ℱ P (ΔZ k) := (hZseq (k + 1)).sub (hZseq k)
  let M (k : ℕ) : ℝ≥0 → Ω → ℝ := hW.itoIntegral (ΔZ k)
  let Q (k : ℕ) (ω : Ω) : ℝ := ∫ s in Ioc 0 T,
    (1 / 2) * deriv (deriv smoothHypotSubOne) (M k s ω) * (ΔZ k s ω) ^ 2 ∂nnvolume
  have hA_sum : (∑' k : ℕ, P {ω | ∃ t ≤ T, (1 : ℝ) < ‖M k t ω‖}) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun k : ℕ ↦
      ENNReal.ofReal (4 * (1 / 32 : ℝ) ^ k)) fun k ↦ ?_)
      (tsum_geometric_ofReal_lt_top (by norm_num) (by norm_num) 4))
    have hmax := (hW.martingale_itoIntegral hc (hΔZ k)).mul_measure_exists_le_norm_lt_le (T := T)
      ((hW.ae_continuous_itoIntegral hc (hΔZ k)).mono fun _ hω _ _ ↦
        hω.continuousAt.continuousWithinAt) (1 : ℝ≥0)
    simp only [ENNReal.coe_one, one_mul, NNReal.coe_one, Real.norm_eq_abs] at hmax
    exact hmax.trans (ENNReal.ofReal_le_ofReal (hL1_step k))
  have hB_sum : (∑' k : ℕ, P {ω | (1 / 16 : ℝ) ^ k ≤ Q k ω}) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun k : ℕ ↦
      ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k)) fun k ↦ ?_)
      (tsum_geometric_ofReal_lt_top (by norm_num) (by norm_num) 4))
    obtain ⟨hQ_int, hQ_le⟩ := ito_weighted_energy_le hW hc (hΔZ k) T
    have hQ_nn (ω : Ω) : 0 ≤ Q k ω := integral_nonneg fun _ ↦ mul_nonneg
      (mul_nonneg (by norm_num) (deriv_deriv_smoothHypotSubOne_bounds _).1) (sq_nonneg _)
    have hmarkov := mul_meas_ge_le_lintegral₀
      (hQ_int.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ((1 / 16 : ℝ) ^ k))
    have hset : {ω | ENNReal.ofReal ((1 / 16 : ℝ) ^ k) ≤ ENNReal.ofReal (Q k ω)} =
        {ω | (1 / 16 : ℝ) ^ k ≤ Q k ω} := by
      ext ω; exact ENNReal.ofReal_le_ofReal_iff (hQ_nn ω)
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hQ_int (.of_forall hQ_nn)] at hmarkov
    have hprod : ENNReal.ofReal ((1 / 16 : ℝ) ^ k) * P {ω | (1 / 16 : ℝ) ^ k ≤ Q k ω} ≤
        ENNReal.ofReal ((1 / 16 : ℝ) ^ k) * ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) :=
      hmarkov.trans ((ENNReal.ofReal_le_ofReal (hQ_le.trans (hL1_step k))).trans_eq <| by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← mul_assoc, mul_comm ((1 / 16 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num)
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hprod
  filter_upwards [ae_eventually_notMem hA_sum, ae_eventually_notMem hB_sum,
    ae_all_iff.mpr fun k ↦ (hΔZ k).locallyBrownianIntegrable.ae_integrableOn_sq]
    with ω hAω hBω hsqω
  obtain ⟨K, hK⟩ := (hAω.and hBω).exists_forall_of_atTop
  have hmeas_term (k : ℕ) : Measurable (fun s : ℝ≥0 ↦
      ENNReal.ofReal ((4 : ℝ) ^ k * (ΔZ k s ω) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp <| measurable_const.mul <|
      (((hΔZ k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2
  unfold stepEnergySum
  change ∫⁻ s in Ioc 0 T,
    (∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k * (ΔZ k s ω) ^ 2)) ∂nnvolume < ∞
  rw [lintegral_tsum fun k ↦ (hmeas_term k).aemeasurable]
  have hdom_k (k : ℕ) :
      (∫⁻ s in Ioc 0 T, ENNReal.ofReal ((4 : ℝ) ^ k * (ΔZ k s ω) ^ 2) ∂nnvolume) ≤
      (if k < K then ENNReal.ofReal ((4 : ℝ) ^ k * ∫ s in Ioc 0 T, (ΔZ k s ω) ^ 2 ∂nnvolume)
        else 0) + ENNReal.ofReal (16 * (1 / 4 : ℝ) ^ k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hsqω k T).const_mul ((4 : ℝ) ^ k))
      (.of_forall fun _ ↦ by positivity), integral_const_mul]
    by_cases hk : k < K
    · rw [ite_eq_left hk]; exact le_self_add
    · rw [ite_eq_right hk, zero_add]
      obtain ⟨hM_le, hQ_lt⟩ := hK k (le_of_not_gt hk)
      have hM_bd (s : ℝ≥0) (hs : s ∈ Ioc 0 T) : |M k s ω| ≤ 1 :=
        le_of_not_gt fun hgt ↦ hM_le ⟨s, hs.2, by simpa [Real.norm_eq_abs] using hgt⟩
      have hint_w : IntegrableOn (fun s ↦
          (1 / 2) * deriv (deriv smoothHypotSubOne) (M k s ω) * (ΔZ k s ω) ^ 2)
          (Ioc 0 T) nnvolume :=
        ((hsqω k T).const_mul (1 / 2)).mono'
          ((((((contDiff_smoothHypotSubOne.deriv'
            (n := 1)).continuous_deriv_one.comp_stronglyMeasurable
            (hW.isStronglyPredictable_itoIntegral hc (hΔZ k))).mono
              ℱ.predictable_le_prod).measurable.comp
                (measurable_id.prodMk measurable_const)).const_mul (1 / 2)).aestronglyMeasurable.mul
            (hsqω k T).aestronglyMeasurable)
          (.of_forall fun s ↦ by
            obtain ⟨hnn, hle1, -⟩ := deriv_deriv_smoothHypotSubOne_bounds (M k s ω)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnn)
              (sq_nonneg _))]
            nlinarith [sq_nonneg (ΔZ k s ω)])
      have hsq_le : ∫ s in Ioc 0 T, (ΔZ k s ω) ^ 2 ∂nnvolume ≤ 16 * Q k ω := by
        dsimp [Q]; rw [← integral_const_mul]
        refine setIntegral_mono_on (hsqω k T) (hint_w.const_mul 16) measurableSet_Ioc
          fun s hs ↦ ?_
        have hlow := (deriv_deriv_smoothHypotSubOne_bounds _).2.2 (hM_bd s hs)
        nlinarith [sq_nonneg (ΔZ k s ω)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQ_le' : Q k ω ≤ (1 / 16 : ℝ) ^ k := le_of_not_ge hQ_lt
      calc (4 : ℝ) ^ k * ∫ s in Ioc 0 T, (ΔZ k s ω) ^ 2 ∂nnvolume
          ≤ (4 : ℝ) ^ k * (16 * (1 / 16 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (hsq_le.trans (by linarith)) (by positivity)
        _ = 16 * (1 / 4 : ℝ) ^ k := by
            rw [← mul_assoc, mul_comm ((4 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num
  refine lt_of_le_of_lt (tsum_le_tsum hdom_k) ?_
  rw [tsum_add]
  refine ENNReal.add_lt_top.mpr ⟨?_, tsum_geometric_ofReal_lt_top (by norm_num) (by norm_num) 16⟩
  rw [tsum_eq_sum (s := range K) fun k hk ↦ ite_eq_right (by simpa [Finset.mem_range] using hk)]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ by
    split_ifs; exacts [ENNReal.ofReal_lt_top, ENNReal.zero_lt_top]

private lemma abs_delta_le_half_pow {a : ℕ → ℝ} {S : ℝ≥0∞}
    (hS_eq : S = ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k * (a k) ^ 2)) (hS_fin : S < ∞) (k : ℕ) :
    |a k| ≤ (1 / 2 : ℝ) ^ k * Real.sqrt S.toReal := by
  have hle : ENNReal.ofReal ((4 : ℝ) ^ k * (a k) ^ 2) ≤ S := hS_eq ▸
    (CompleteLattice.summable (f := fun i ↦ ENNReal.ofReal ((4 : ℝ) ^ i * (a i) ^ 2))).le_tsum k
      fun _ _ ↦ bot_le
  have hreal : (4 : ℝ) ^ k * (a k) ^ 2 ≤ S.toReal := by
    have := ENNReal.toReal_mono hS_fin.ne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hsq : (a k) ^ 2 ≤ ((1 / 2 : ℝ) ^ k * Real.sqrt S.toReal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    have h4 : (4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
  exact abs_le_of_sq_le_sq hsq (by positivity)

private lemma measurable_stepEnergySum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Zseq : ℕ → ℝ≥0 → Ω → ℝ}
    (hZseq : ∀ k, BrownianIntegrable ℱ P (Zseq k)) :
    Measurable[ℱ.predictable] (Function.uncurry (stepEnergySum Zseq)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact Measurable.tsum fun k ↦ ENNReal.continuous_ofReal.measurable.comp <|
    measurable_const.mul <|
      (((hZseq (k + 1)).sub (hZseq k)).isStronglyPredictable.measurable.pow_const 2)

private lemma isStronglyPredictable_limit_and_dom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0) {Zseq : ℕ → ℝ≥0 → Ω → ℝ}
    (hZseq : ∀ k, BrownianIntegrable ℱ P (Zseq k)) :
    IsStronglyPredictable ℱ (limitIntegrand T Zseq) ∧
      IsStronglyPredictable ℱ (domEnvelope T Zseq) := by
  have hS_meas := measurable_stepEnergySum hZseq
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hcond : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ T ∧ stepEnergySum Zseq p.1 p.2 < ∞} :=
    (ℱ.measurable_fst_predictable measurableSet_Iic).inter
      (measurableSet_lt hS_meas measurable_const)
  have htsum : Measurable (fun p : ℝ≥0 × Ω ↦ ∑' k : ℕ, (Zseq (k + 1) p.1 p.2 - Zseq k p.1 p.2)) :=
    Measurable.tsum fun k ↦ ((hZseq (k + 1)).sub (hZseq k)).isStronglyPredictable.measurable
  refine ⟨by unfold limitIntegrand
             exact (((hZseq 0).isStronglyPredictable.measurable.add htsum).ite
               hcond measurable_const).stronglyMeasurable,
          by unfold domEnvelope
             exact (((hZseq 0).isStronglyPredictable.measurable.norm.add
               (measurable_const.mul (Real.continuous_sqrt.measurable.comp
                 (ENNReal.measurable_toReal.comp hS_meas)))).ite
                   hcond measurable_const).stronglyMeasurable⟩

private lemma limitIntegrand_pointwise_props {Ω : Type*} {T : ℝ≥0} {Zseq : ℕ → ℝ≥0 → Ω → ℝ}
    {s : ℝ≥0} {ω : Ω} (hsT : s ≤ T) (hfin : stepEnergySum Zseq s ω < ∞) :
    |limitIntegrand T Zseq s ω| ≤ domEnvelope T Zseq s ω ∧
      (∀ k, |Zseq k s ω| ≤ domEnvelope T Zseq s ω) ∧
      Tendsto (fun k ↦ Zseq k s ω) atTop (𝓝 (limitIntegrand T Zseq s ω)) := by
  classical
  have hcond : s ≤ T ∧ stepEnergySum Zseq s ω < ∞ := ⟨hsT, hfin⟩
  let d (k : ℕ) : ℝ := Zseq (k + 1) s ω - Zseq k s ω
  have hdom (k : ℕ) : |d k| ≤ (1 / 2 : ℝ) ^ k * Real.sqrt (stepEnergySum Zseq s ω).toReal :=
    abs_delta_le_half_pow rfl hfin k
  have hsum_geom :
      Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * Real.sqrt (stepEnergySum Zseq s ω).toReal) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum_abs : Summable (fun k : ℕ ↦ |d k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdom hsum_geom
  have hsum : Summable d := hsum_abs.of_abs
  have htsum_le : ∑' k : ℕ, |d k| ≤ 2 * Real.sqrt (stepEnergySum Zseq s ω).toReal :=
    (hsum_abs.tsum_le_tsum hdom hsum_geom).trans_eq
      (tsum_mul_right.trans (by rw [tsum_geometric_two]))
  have hZ_eq : limitIntegrand T Zseq s ω = Zseq 0 s ω + ∑' k : ℕ, d k := by
    unfold limitIntegrand; exact ite_eq_left hcond
  have hB_eq : domEnvelope T Zseq s ω =
      |Zseq 0 s ω| + 2 * Real.sqrt (stepEnergySum Zseq s ω).toReal := by
    unfold domEnvelope; exact ite_eq_left hcond
  have htel (k : ℕ) : Zseq 0 s ω + ∑ j ∈ range k, d j = Zseq k s ω := by
    dsimp [d]; rw [Finset.sum_range_sub (fun j ↦ Zseq j s ω) k]; ring
  refine ⟨?_, fun k ↦ ?_, hZ_eq ▸ (tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat).congr htel⟩
  · rw [hZ_eq, hB_eq]
    have hnorm : |∑' k : ℕ, d k| ≤ ∑' k : ℕ, |d k| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    linarith [hnorm.trans htsum_le, abs_add_le (Zseq 0 s ω) (∑' k : ℕ, d k)]
  · rw [← htel k, hB_eq]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
      ((hsum_abs.sum_le_tsum (range k) fun _ _ ↦ abs_nonneg _).trans htsum_le)
    linarith [abs_add_le (Zseq 0 s ω) (∑ j ∈ range k, d j)]

private lemma locallyBrownianIntegrable_dom_and_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {Zseq : ℕ → ℝ≥0 → Ω → ℝ} (hZseq : ∀ k, BrownianIntegrable ℱ P (Zseq k))
    (hS_ae : ∀ᵐ ω ∂P, ∫⁻ s in Ioc 0 T, stepEnergySum Zseq s ω ∂nnvolume < ∞) :
    LocallyBrownianIntegrable ℱ P (domEnvelope T Zseq) ∧
      LocallyBrownianIntegrable ℱ P (limitIntegrand T Zseq) := by
  classical
  obtain ⟨hZ_pred, hB_pred⟩ := isStronglyPredictable_limit_and_dom T hZseq
  have hS_meas := measurable_stepEnergySum hZseq
  have hB_loc : LocallyBrownianIntegrable ℱ P (domEnvelope T Zseq) := by
    refine ⟨hB_pred, ?_⟩
    filter_upwards [(hZseq 0).locallyBrownianIntegrable.ae_integrableOn_sq, hS_ae]
      with ω hZ0_sq hSω S'
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hB_aem : AEStronglyMeasurable (fun s ↦ domEnvelope T Zseq s ω)
        (nnvolume.restrict (Ioc 0 S')) :=
      (((hB_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hB_aem).mpr ⟨hB_aem.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    have hdom_sq (s : ℝ≥0) : ENNReal.ofReal ((domEnvelope T Zseq s ω) ^ 2) ≤
        if s ≤ T then
          2 * ENNReal.ofReal ((Zseq 0 s ω) ^ 2) + 8 * stepEnergySum Zseq s ω
        else 0 := by
      unfold domEnvelope
      by_cases hsT : s ≤ T
      · rw [ite_eq_left hsT]
        by_cases hfin : stepEnergySum Zseq s ω < ∞
        · rw [ite_eq_left ⟨hsT, hfin⟩]
          have hsq : (|Zseq 0 s ω| + 2 * Real.sqrt (stepEnergySum Zseq s ω).toReal) ^ 2 ≤
              2 * (Zseq 0 s ω) ^ 2 + 8 * (stepEnergySum Zseq s ω).toReal := by
            have := sq_nonneg (|Zseq 0 s ω| - 2 * Real.sqrt (stepEnergySum Zseq s ω).toReal)
            nlinarith [sq_abs (Zseq 0 s ω), Real.sq_sqrt (stepEnergySum Zseq s ω).toReal_nonneg]
          refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin.ne]; simp
        · rw [ite_eq_right fun h ↦ hfin h.2]; simp
      · rw [ite_eq_right hsT, ite_eq_right fun h ↦ hsT h.1]; simp
    have h1 : ∫⁻ s in Ioc 0 S', (if s ≤ T then 2 * ENNReal.ofReal ((Zseq 0 s ω) ^ 2) +
          8 * stepEnergySum Zseq s ω else 0) ∂nnvolume ≤
        ∫⁻ s in Ioc 0 T, (2 * ENNReal.ofReal ((Zseq 0 s ω) ^ 2) +
          8 * stepEnergySum Zseq s ω) ∂nnvolume := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs1 : s ∈ Ioc 0 S'
      · rw [indicator_of_mem hs1]
        by_cases hsT : s ≤ T
        · have hmemT : s ∈ Ioc 0 T := ⟨hs1.1, hsT⟩
          rw [ite_eq_left hsT, indicator_of_mem hmemT]
        · have hnotT : s ∉ Ioc 0 T := fun h ↦ hsT h.2
          rw [ite_eq_right hsT, indicator_of_notMem hnotT]
      · rw [indicator_of_notMem hs1]; positivity
    refine lt_of_le_of_lt (lintegral_mono hdom_sq) (lt_of_le_of_lt h1 ?_)
    have hS_m : Measurable (fun s ↦ stepEnergySum Zseq s ω) :=
      (hS_meas.mono ℱ.predictable_le_prod le_rfl).comp (measurable_id.prodMk measurable_const)
    have hZ0_m : Measurable (fun s ↦ ENNReal.ofReal ((Zseq 0 s ω) ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp <|
        (((hZseq 0).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).pow_const 2
    rw [lintegral_add_left (hZ0_m.const_mul 2), lintegral_const_mul _ hZ0_m,
      lintegral_const_mul _ hS_m,
      ← ofReal_integral_eq_lintegral_ofReal (hZ0_sq T) (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (by finiteness) hSω⟩
  refine ⟨hB_loc, ⟨hZ_pred, hB_loc.ae_memLp.mono fun ω hBω S' ↦ (hBω S').mono
    (((hZ_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hc' : s ≤ T ∧ stepEnergySum Zseq s ω < ∞
      · exact (limitIntegrand_pointwise_props hc'.1 hc'.2).1.trans (le_abs_self _)
      · unfold limitIntegrand domEnvelope; rw [ite_eq_right hc', ite_eq_right hc'])⟩⟩

private lemma exists_locallyBrownianIntegrable_of_seq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {Zseq : ℕ → ℝ≥0 → Ω → ℝ} (hZseq : ∀ k, BrownianIntegrable ℱ P (Zseq k))
    (hS_ae : ∀ᵐ ω ∂P, ∫⁻ s in Ioc 0 T, stepEnergySum Zseq s ω ∂nnvolume < ∞) :
    ∃ Z : ℝ≥0 → Ω → ℝ, LocallyBrownianIntegrable ℱ P Z ∧ (∀ t > T, ∀ ω, Z t ω = 0) ∧
      ∀ t ≤ T, TendstoInMeasure P (fun k ↦ hW.itoIntegral (Zseq k) t) atTop
        (hW.localItoIntegral Z t) := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hB_loc, hZ_loc⟩ := locallyBrownianIntegrable_dom_and_limit hZseq hS_ae
  have hS_meas := measurable_stepEnergySum hZseq
  refine ⟨limitIntegrand T Zseq, hZ_loc,
    fun t ht ω ↦ by unfold limitIntegrand; exact ite_eq_right fun h ↦ (not_le_of_gt ht) h.1,
    fun t ht ↦ ?_⟩
  obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ := hB_loc.exists_isLocalizingSequence_brownianIntegrable
  let Zcut (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τ n ω then limitIntegrand T Zseq s ω else 0
  let Zkcut (n k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τ n ω then Zseq k s ω else 0
  have hZcut_bi (n : ℕ) : BrownianIntegrable ℱ P (Zcut n) := by
    have hp := hZ_loc.isStronglyPredictable.ite_le (hτ_loc.isStoppingTime n)
    refine ⟨hp, fun S' ↦ ((hτ_bi n).memLp S').mono
      (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change ‖if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then limitIntegrand T Zseq p.1 p.2 else 0‖ ≤
      ‖if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then domEnvelope T Zseq p.1 p.2 else 0‖
    by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ n p.2
    · rw [ite_eq_left hle, ite_eq_left hle, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hc' : p.1 ≤ T ∧ stepEnergySum Zseq p.1 p.2 < ∞
      · exact (limitIntegrand_pointwise_props hc'.1 hc'.2).1.trans (le_abs_self _)
      · unfold limitIntegrand domEnvelope; rw [ite_eq_right hc', ite_eq_right hc']
    · rw [ite_eq_right hle, ite_eq_right hle]
  have hZkcut_bi (n k : ℕ) : BrownianIntegrable ℱ P (Zkcut n k) :=
    (hZseq k).ite_le (hτ_loc.isStoppingTime n)
  have hS_fin_prod :
      ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t).prod P), p.1 ≤ T ∧ stepEnergySum Zseq p.1 p.2 < ∞ := by
    have hs_mem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t).prod P), p.1 ∈ Ioc 0 t := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hS_fin_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasure t, stepEnergySum Zseq s ω < ∞ :=
      hS_ae.mono fun ω hSω ↦ ae_lt_top
        ((hS_meas.mono ℱ.predictable_le_prod le_rfl).comp (measurable_id.prodMk measurable_const))
        (lt_of_le_of_lt (by
          rw [timeMeasure_def, ← nnvolume_def]
          exact lintegral_mono' (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) le_rfl)
          hSω).ne
    have h1 : ∀ᵐ q : Ω × ℝ≥0 ∂(P.prod (timeMeasure t)), stepEnergySum Zseq q.2 q.1 < ∞ :=
      (Measure.ae_prod_iff_ae_ae (((hS_meas.mono ℱ.predictable_le_prod le_rfl).comp
        measurable_swap) (measurableSet_lt measurable_id measurable_const))).mpr hS_fin_ae
    exact hs_mem.and ((Measure.measurePreserving_swap (μ := timeMeasure t)
      (ν := P)).quasiMeasurePreserving.ae h1) |>.mono fun p ⟨hp, hf⟩ ↦ ⟨hp.2.trans ht, hf⟩
  have hstage_prob (n : ℕ) : TendstoInMeasure P (fun k ↦ hW.itoIntegral (Zkcut n k) t) atTop
      (hW.itoIntegral (Zcut n) t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
        (fun k ↦ (hW.memLp_itoIntegral hc (hZkcut_bi n k) t).sub
          (hW.memLp_itoIntegral hc (hZcut_bi n) t)) ?_)
    have hiso (k : ℕ) : ∫ ω, (hW.itoIntegral (Zkcut n k) t ω - hW.itoIntegral (Zcut n) t ω) ^ 2
          ∂P = ∫ p, (Zkcut n k p.1 p.2 - Zcut n p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
      change _ = ∫ p, ((Zkcut n k - Zcut n) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)
      rw [← hW.integral_sq_itoIntegral hc ((hZkcut_bi n k).sub (hZcut_bi n)) t]
      exact integral_congr_ae <| ((hW.itoIntegral_sub_indist hc (hZkcut_bi n k)
        (hZcut_bi n)).ae_eq_eval t).symm.mono fun ω hω ↦ by
          dsimp only [Pi.sub_apply] at hω ⊢; rw [hω]
    refine (?_ : Tendsto (fun k ↦ ∫ p, (Zkcut n k p.1 p.2 - Zcut n p.1 p.2) ^ 2
        ∂((timeMeasure t).prod P)) atTop (𝓝 0)).congr fun k ↦ (hiso k).symm
    rw [show (0 : ℝ) = ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod P) from
      (integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ≥0 × Ω ↦ 4 *
        (if (p.1 : WithTop ℝ≥0) ≤ τ n p.2 then domEnvelope T Zseq p.1 p.2 else 0) ^ 2)
      (fun k ↦ (((hZkcut_bi n k).sub (hZcut_bi n)).memLp_timeMeasure
        t).integrable_sq.aestronglyMeasurable)
      (((hτ_bi n).memLp_timeMeasure t).integrable_sq.const_mul 4)
      (fun k ↦ hS_fin_prod.mono fun p hp ↦ ?_) (hS_fin_prod.mono fun p hp ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Zkcut, Zcut]
      by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ n p.2
      · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
        obtain ⟨hbZ, hbZk, -⟩ := limitIntegrand_pointwise_props hp.1 hp.2
        have hsum_bd : |Zseq k p.1 p.2 - limitIntegrand T Zseq p.1 p.2| ≤
            2 * domEnvelope T Zseq p.1 p.2 := (abs_sub _ _).trans (by linarith [hbZk k])
        nlinarith [sq_abs (Zseq k p.1 p.2 - limitIntegrand T Zseq p.1 p.2),
          abs_nonneg (Zseq k p.1 p.2 - limitIntegrand T Zseq p.1 p.2), abs_nonneg (Zseq k p.1 p.2)]
      · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle, sub_self, zero_pow two_ne_zero]
        positivity
    · dsimp only [Zkcut, Zcut]
      by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ n p.2
      · simp_rw [ite_eq_left hle]
        simpa using ((limitIntegrand_pointwise_props hp.1 hp.2).2.2.sub_const
          (limitIntegrand T Zseq p.1 p.2)).pow 2
      · simp_rw [ite_eq_right hle, sub_self, zero_pow two_ne_zero]; exact tendsto_const_nhds
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  let A (n : ℕ) : Set Ω := {ω | τ n ω ≤ (t : WithTop ℝ≥0)}
  have hA_inter : P (⋂ n : ℕ, A n) = 0 :=
    measure_mono_null (t := {ω | ¬ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)})
      (fun ω hω htop ↦ by
        obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
        exact hn.not_ge (mem_iInter.mp hω n)) hτ_loc.tendsto_top
  have hA_lim : Tendsto (fun n ↦ P (A n)) atTop (𝓝 0) := hA_inter ▸ tendsto_measure_iInter_atTop
    (fun n ↦ (ℱ.le t _ (hτ_loc.isStoppingTime n t)).nullMeasurableSet)
    (fun _ _ hij _ hω ↦ (hτ_mono hij _).trans hω) ⟨0, measure_ne_top P _⟩
  obtain ⟨n, hn⟩ := (hA_lim.eventually (Iio_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp
    ((tendstoInMeasure_iff_norm.mp (hstage_prob n)) ε hε)) (δ / 2)
    (ENNReal.half_pos hδ.ne')] with k hk
  have hae_sub : {ω | ε ≤ ‖hW.itoIntegral (Zseq k) t ω -
        hW.localItoIntegral (limitIntegrand T Zseq) t ω‖} ≤ᵐ[P]
      (A n ∪ {ω | ε ≤ ‖hW.itoIntegral (Zkcut n k) t ω - hW.itoIntegral (Zcut n) t ω‖} : Set Ω) := by
    filter_upwards [(hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hZ_loc
        (hτ_loc.isStoppingTime n) (hZcut_bi n)).ae_eq_eval t,
      (hW.stoppedProcess_itoIntegral_indist hc (hZseq k)
        (hτ_loc.isStoppingTime n)).ae_eq_eval t] with ω hZω hZkω hmem
    by_cases hωA : ω ∈ A n
    · exact Or.inl hωA
    · have hlt : (t : WithTop ℝ≥0) ≤ τ n ω :=
        (lt_of_not_ge (show ¬ τ n ω ≤ (t : WithTop ℝ≥0) from hωA)).le
      rw [stoppedProcess_eq_of_le hlt] at hZω hZkω
      refine Or.inr ?_
      change ε ≤ ‖hW.itoIntegral (Zkcut n k) t ω - hW.itoIntegral (Zcut n) t ω‖
      dsimp only [Zcut, Zkcut]
      rwa [← hZω, ← hZkω]
  exact (measure_mono_ae hae_sub).trans
    ((measure_union_le _ _).trans ((add_le_add hn.le hk).trans_eq (ENNReal.add_halves δ)))

end L1Approximation

/-! ### 3. Public `L¹` Brownian Martingale Representation API and Wiener Witness -/

namespace PaperLib.ProbabilityTheory

section MartingaleReprL1Public

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **`L¹` Brownian Martingale Representation Theorem**: for an a.s. continuous filtered Brownian
motion `(ℱ, W, P)` on `[0, T]` with `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`, every
`ℱ T`-strongly measurable integrable random variable `ξ ∈ L¹(P)` admits a predictable integrand
`Z ∈ LocallyBrownianIntegrable ℱ P` vanishing strictly after `T` such that
`P[ξ | ℱ t] =ᵐ[P] E[ξ] + ∫₀ᵗ Z_s dW_s` for all `t ≤ T`, and in particular
`ξ =ᵐ[P] E[ξ] + ∫₀ᵀ Z_s dW_s`. -/
theorem exists_locallyBrownianIntegrable_condExp_ae_eq_of_integrable
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_int : Integrable ξ P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, LocallyBrownianIntegrable ℱ P Z ∧
      (∀ t > T, ∀ ω, Z t ω = 0) ∧
      (∀ t ≤ T, P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.localItoIntegral Z t ω) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.localItoIntegral Z T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ξseq, hξseq_m, hξseq_2, hξseq_err⟩ := exists_trunc_seq_l1 hξ_meas hξ_int
  choose Zseq hZseq_bi _ hZseq_repr using fun k ↦
    hW.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral hc hmeas hnat
      (hξseq_m k) (hξseq_2 k)
  have hL1_step (k : ℕ) :
      ∫ ω, |hW.itoIntegral (Zseq (k + 1) - Zseq k) T ω| ∂P ≤ 4 * (1 / 32 : ℝ) ^ k := by
    have h1 := hξseq_err (k + 1); have h2 := hξseq_err k
    have hi_abs_step : Integrable (fun ω ↦ |ξseq (k + 1) ω - ξseq k ω|) P :=
      (((hξseq_2 (k + 1)).integrable one_le_two).sub ((hξseq_2 k).integrable one_le_two)).norm.congr
        (.of_forall fun _ ↦ Real.norm_eq_abs _)
    have hi_abs1 : Integrable (fun ω ↦ |ξseq (k + 1) ω - ξ ω|) P :=
      (((hξseq_2 (k + 1)).integrable one_le_two).sub hξ_int).norm.congr
        (.of_forall fun _ ↦ Real.norm_eq_abs _)
    have hi_abs2 : Integrable (fun ω ↦ |ξseq k ω - ξ ω|) P :=
      (((hξseq_2 k).integrable one_le_two).sub hξ_int).norm.congr
        (.of_forall fun _ ↦ Real.norm_eq_abs _)
    have hstep_ξ : ∫ ω, |ξseq (k + 1) ω - ξseq k ω| ∂P ≤ 2 * (1 / 32 : ℝ) ^ k := by
      have htri : ∫ ω, |ξseq (k + 1) ω - ξseq k ω| ∂P ≤
          (∫ ω, |ξseq (k + 1) ω - ξ ω| ∂P) + ∫ ω, |ξseq k ω - ξ ω| ∂P := by
        rw [← integral_add hi_abs1 hi_abs2]
        refine integral_mono hi_abs_step (hi_abs1.add hi_abs2) fun ω ↦ ?_
        dsimp only [Pi.add_apply]
        simpa [sub_sub_sub_cancel_right] using abs_sub (ξseq (k + 1) ω - ξ ω) (ξseq k ω - ξ ω)
      have hpow : (1 / 32 : ℝ) ^ (k + 1) ≤ (1 / 32 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      linarith
    have hc_le : |(∫ ω', ξseq (k + 1) ω' ∂P) - ∫ ω', ξseq k ω' ∂P| ≤
        ∫ ω, |ξseq (k + 1) ω - ξseq k ω| ∂P := by
      rw [← integral_sub ((hξseq_2 (k + 1)).integrable one_le_two)
        ((hξseq_2 k).integrable one_le_two)]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ ξseq (k + 1) ω - ξseq k ω)
    have hI_ae : (fun ω ↦ |hW.itoIntegral (Zseq (k + 1) - Zseq k) T ω|) ≤ᵐ[P]
        fun ω ↦ |ξseq (k + 1) ω - ξseq k ω| +
          |(∫ ω', ξseq (k + 1) ω' ∂P) - ∫ ω', ξseq k ω' ∂P| := by
      filter_upwards [(hW.itoIntegral_sub_indist hc (hZseq_bi (k + 1))
        (hZseq_bi k)).ae_eq_eval T, hZseq_repr (k + 1), hZseq_repr k] with ω hsub hr1 hr2
      dsimp only [Pi.sub_apply] at hsub
      rw [show hW.itoIntegral (Zseq (k + 1) - Zseq k) T ω = (ξseq (k + 1) ω - ξseq k ω) -
        ((∫ ω', ξseq (k + 1) ω' ∂P) - ∫ ω', ξseq k ω' ∂P) by rw [hsub]; linarith]
      exact abs_sub _ _
    have hI_int : Integrable (fun ω ↦ |hW.itoIntegral (Zseq (k + 1) - Zseq k) T ω|) P :=
      ((hW.memLp_itoIntegral hc ((hZseq_bi (k + 1)).sub (hZseq_bi k)) T).integrable
        one_le_two).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
    calc ∫ ω, |hW.itoIntegral (Zseq (k + 1) - Zseq k) T ω| ∂P
        ≤ ∫ ω, (|ξseq (k + 1) ω - ξseq k ω| +
            |(∫ ω', ξseq (k + 1) ω' ∂P) - ∫ ω', ξseq k ω' ∂P|) ∂P :=
          integral_mono_ae hI_int (hi_abs_step.add (integrable_const _)) hI_ae
      _ = (∫ ω, |ξseq (k + 1) ω - ξseq k ω| ∂P) +
            |(∫ ω', ξseq (k + 1) ω' ∂P) - ∫ ω', ξseq k ω' ∂P| := by
          rw [integral_add hi_abs_step (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ 4 * (1 / 32 : ℝ) ^ k := by linarith
  obtain ⟨Z, hZ_loc, hZ_zero, hZ_prob⟩ := exists_locallyBrownianIntegrable_of_seq hW hc hZseq_bi
    (ae_lintegral_stepEnergySum_lt_top hW hc hZseq_bi hL1_step)
  have hξ_eLp : Tendsto (fun k ↦ eLpNorm (ξseq k - ξ) 1 P) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 32 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hdiff := ((hξseq_2 k).integrable one_le_two).sub hξ_int
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hdiff]
    exact ENNReal.ofReal_le_ofReal ((integral_congr_ae (.of_forall fun ω ↦
      Real.norm_eq_abs (ξseq k ω - ξ ω))).trans_le (hξseq_err k))
  have hmean_tend : Tendsto (fun k ↦ ∫ ω', ξseq k ω' ∂P) atTop (𝓝 (∫ ω', ξ ω' ∂P)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (by norm_num)).eventually (Iio_mem_nhds hε)] with k hk
    rw [Real.dist_eq, ← integral_sub ((hξseq_2 k).integrable one_le_two) hξ_int]
    refine (?_ : |∫ ω', (ξseq k ω' - ξ ω') ∂P| ≤ ∫ ω', |ξseq k ω' - ξ ω'| ∂P).trans_lt
      ((hξseq_err k).trans_lt hk)
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω' ↦ ξseq k ω' - ξ ω')
  have hce (t : ℝ≥0) (ht : t ≤ T) :
      P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.localItoIntegral Z t ω := by
    have hce_l1 : Tendsto (fun k ↦ eLpNorm (P[ξseq k | ℱ t] - P[ξ | ℱ t]) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_eLp (fun _ ↦ bot_le)
        fun k ↦ by
          rw [eLpNorm_congr_ae (condExp_sub ((hξseq_2 k).integrable one_le_two) hξ_int (ℱ t)).symm]
          exact eLpNorm_condExp_le_eLpNorm _ le_rfl
    obtain ⟨ψ, hψ, hae_ito⟩ := (hZ_prob t ht).exists_seq_tendsto_ae
    obtain ⟨χ, hχ, hae_ce⟩ :=
      ((tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hce_l1).comp
        hψ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hae_ito, hae_ce, ae_all_iff.mpr fun k ↦
      hW.condExp_ae_eq_integral_add_itoIntegral_of_repr hc (hZseq_bi k) (hZseq_repr k) ht]
      with ω hIω hceω hrek
    exact tendsto_nhds_unique hceω
      (((hmean_tend.comp (hψ.comp hχ).tendsto_atTop).add (hIω.comp hχ.tendsto_atTop)).congr
        fun j ↦ (hrek (ψ (χ j))).symm)
  refine ⟨Z, hZ_loc, hZ_zero, hce, ?_⟩
  have hT_eq : P[ξ | ℱ T] = ξ := condExp_of_stronglyMeasurable (ℱ.le T) hξ_meas hξ_int
  exact (hce T le_rfl).mono fun ω hω ↦ (congrFun hT_eq ω).symm.trans hω

/-- **`L¹` Brownian Martingale Representation Theorem (`Martingale` form)**: every `(ℱ, P)`-
martingale `M` on `[0, T]` under `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T` admits a
predictable integrand `Z ∈ LocallyBrownianIntegrable ℱ P` vanishing strictly after `T` such that
`M t =ᵐ[P] E[M 0] + ∫₀ᵗ Z_s dW_s` for all `t ≤ T`. -/
theorem exists_locallyBrownianIntegrable_martingale_ae_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, LocallyBrownianIntegrable ℱ P Z ∧
      (∀ t > T, ∀ ω, Z t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + hW.localItoIntegral Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, hZ, hZ0, hce, -⟩ := exists_locallyBrownianIntegrable_condExp_ae_eq_of_integrable
    hW hc hmeas hnat (hM.stronglyAdapted T) (hM.integrable T)
  have hmean : ∫ ω', M T ω' ∂P = ∫ ω', M 0 ω' ∂P := by
    simpa only [Measure.restrict_univ] using
      (hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm
  refine ⟨Z, hZ, hZ0, fun t ht ↦ ?_⟩
  filter_upwards [(hM.condExp_ae_eq ht).symm, hce t ht] with ω h1 h2
  rw [h1, h2, hmean]

end MartingaleReprL1Public

/-! ### 4. Domain-authentic `[Nontrivial]` Wiener-space witness -/

/-- **Wiener-space `L¹` martingale representation witness**: on the nontrivial infinite-horizon
Wiener space, the terminal absolute Brownian displacement `|W 1|` has strictly positive mean and
admits an `L¹` predictable stochastic integral representation on `[0, 1]`. -/
theorem exists_wiener_l1_martingale_repr :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (Z : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      LocallyBrownianIntegrable ℱ P Z ∧ (∀ t > (1 : ℝ≥0), ∀ ω, Z t ω = 0) ∧
      0 < ∫ ω, |W 1 ω| ∂P ∧
      (∀ t ≤ (1 : ℝ≥0),
        P[fun ω ↦ |W 1 ω| | ℱ t] =ᵐ[P]
          fun ω ↦ (∫ ω', |W 1 ω'| ∂P) + hW.localItoIntegral Z t ω) ∧
      (fun ω ↦ |W 1 ω|) =ᵐ[P] fun ω ↦ (∫ ω', |W 1 ω'| ∂P) + hW.localItoIntegral Z 1 ω := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  let ξ : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ |gluedWienerProcess 1 ω|
  have hξ_m : StronglyMeasurable[ℱ 1] ξ := (Filtration.stronglyAdapted_natural hm 1).norm
  have hξ_int : Integrable ξ stdWienerInfinitePi :=
    ((hW.memLp_eval 1 (by simp)).integrable one_le_two).norm.congr
      (.of_forall fun _ ↦ Real.norm_eq_abs _)
  obtain ⟨Z, hZ, hZ0, hce, hterm⟩ :=
    exists_locallyBrownianIntegrable_condExp_ae_eq_of_integrable hW hc hm
      (ℱ.le_nullAugment stdWienerInfinitePi 1) hξ_m hξ_int
  have hpos : 0 < ∫ ω, ξ ω ∂stdWienerInfinitePi := by
    by_contra hle
    have h0 := le_antisymm (le_of_not_gt hle) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hξ_int).mp h0
    have hsq0 : ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2
        ∂stdWienerInfinitePi = 0 := by
      have hae_sq : (fun ω ↦ (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2)
          =ᵐ[stdWienerInfinitePi] fun _ ↦ (0 : ℝ) := hae0.mono fun ω hω ↦ by
        dsimp only [Pi.zero_apply] at hω; simp [abs_eq_zero.mp hω, gluedWienerProcess_zero]
      rw [integral_congr_ae hae_sq]; simp
    have hsq1 : ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2
        ∂stdWienerInfinitePi = 1 := by
      simpa using hW.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
    linarith
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hW, Z,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    continuous_gluedWienerProcess, hZ, hZ0, hpos, hce, hterm⟩

end PaperLib.ProbabilityTheory

end
end
