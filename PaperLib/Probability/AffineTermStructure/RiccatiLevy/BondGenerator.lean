module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.BondTimeCont

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Right-Differentiability and Continuity of Bond Infinitesimal Mechanisms

This module formalizes, defining the
infinitesimal discounted cumulant mechanisms `bondGenF R P` and `bondGenR R P`, proving
right-differentiability at `t = 0^+` of `t ↦ bondPhi R P t.toNNReal lam` and
`t ↦ bondPsi R P t.toNNReal lam` via resolvent integration of semiflow difference quotients,
identifying `(bondGenF (B u), bondGenR (B u)) = (A' u, B' u)`, and proving continuity of both
mechanisms on `[0, ∞)`.

## Main declarations

* `ProbabilityTheory.bondGenF`, `ProbabilityTheory.bondGenR`.
* `ProbabilityTheory.bondGenF_eq_derivWithin_A_on_B`,
  `ProbabilityTheory.bondGenR_eq_derivWithin_B_on_B`.
* `ProbabilityTheory.hasDerivWithinAt_bondPhi_zero`,
  `ProbabilityTheory.hasDerivWithinAt_bondPsi_zero`.
* `ProbabilityTheory.continuousOn_bondGenF`, `ProbabilityTheory.continuousOn_bondGenR`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma mul_exp_neg_le_inv_pos_gen {b y : ℝ} (hb : 0 < b) (_hy : 0 ≤ y) :
    y * Real.exp (-b * y) ≤ 1 / b := by
  have hm := mul_le_mul_of_nonneg_right
    (show b * y ≤ Real.exp (b * y) by linarith [Real.add_one_le_exp (b * y)])
    (Real.exp_pos (-b * y)).le
  rw [← Real.exp_add, show b * y + -b * y = 0 by ring, Real.exp_zero, mul_assoc] at hm
  exact (le_div_iff₀' hb).mpr hm

/-- Infinitesimal immigration-type exponent `bondGenF R P lam` at `t = 0^+`. -/
def bondGenF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (lam : ℝ) : ℝ :=
  derivWithin (fun t : ℝ ↦ bondPhi R P t.toNNReal lam) (Ici 0) 0

/-- Infinitesimal linear-rate exponent `bondGenR R P lam` at `t = 0^+`. -/
def bondGenR {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ≥0 → Ω → ℝ) (P : ℝ → Measure Ω) (lam : ℝ) : ℝ :=
  derivWithin (fun t : ℝ ↦ bondPsi R P t.toNNReal lam) (Ici 0) 0

private lemma continuousAt_diffQuotient_of_hasDerivAt {f : ℝ → ℝ} {d w : ℝ}
    (hd : HasDerivAt f d w) :
    ContinuousAt (fun u : ℝ ↦ if u = w then d else (f u - f w) / (u - w)) w := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  intro U hU
  have hU' : U ∈ 𝓝 d := by
    simpa only [↓reduceIte] using hU
  have hmem : ∀ᶠ u in 𝓝[≠] w, slope f w u ∈ U := hsl hU'
  rw [eventually_nhdsWithin_iff] at hmem
  refine hmem.mono fun u hu ↦ ?_
  dsimp only [mem_preimage]
  split_ifs with heq
  · exact mem_of_mem_nhds hU'
  · have hsl_u := hu heq
    rwa [slope_def_module, smul_eq_mul, inv_mul_eq_div] at hsl_u

private lemma tendsto_integral_shift_sub_div {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} :
    Tendsto (fun h : ℝ ↦ (∫ s in (0 : ℝ)..δ, (g (s + h) - g s)) / h)
      (𝓝[>] 0) (𝓝 (g δ - g 0)) := by
  let G (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, g s
  have hG_d0 : HasDerivAt G (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 0)
      hg.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG_dδ : HasDerivAt G (g δ) δ :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) 0 δ)
      hg.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hdiff := hG_dδ.tendsto_slope_zero_right.sub hG_d0.tendsto_slope_zero_right
  refine hdiff.congr' (eventually_nhdsWithin_of_forall fun h (_hh : 0 < h) ↦ ?_)
  dsimp only
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ g (s + h)) volume 0 δ :=
    (hg.comp (continuous_id.add continuous_const)).intervalIntegrable (μ := volume) 0 δ
  rw [zero_add, intervalIntegral.integral_sub hi1 (hg.intervalIntegrable (μ := volume) 0 δ),
    intervalIntegral.integral_comp_add_right g h, zero_add]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 h) (hg.intervalIntegrable (μ := volume) h (δ + h))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 δ) (hg.intervalIntegrable (μ := volume) δ (δ + h))
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  dsimp only [G] at hG0 ⊢
  rw [hG0, sub_zero, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div, ← sub_div]
  exact congrArg (fun z ↦ z / h) (by linarith)

private lemma spatial_deriv_meas_and_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    (T : ℝ≥0) {w : ℝ} (hw : 0 < w) :
    (∀ u > 0, Measurable (fun s : ℝ ↦ deriv (bondPhi R P s.toNNReal) u) ∧
      Measurable (fun s : ℝ ↦ deriv (bondPsi R P s.toNNReal) u)) ∧
    ∃ C_T ≥ 0, ∀ s ∈ Icc (0 : ℝ) (T : ℝ), ∀ u ∈ Icc (w / 2) (2 * w),
      |deriv (bondPhi R P s.toNNReal) u| ≤ C_T ∧
      |deriv (bondPsi R P s.toNNReal) u| ≤ C_T := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hm_phi : Measurable (fun s : ℝ ↦ deriv (bondPhi R P s.toNNReal) u) := by
      have hseq : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
          (bondPhi R P s.toNNReal (u + 1 / ((n : ℝ) + 1)) - bondPhi R P s.toNNReal u))
          atTop (𝓝 (deriv (bondPhi R P s.toNNReal) u)) := fun s ↦ by
        have hd := (analyticOnNhd_bondPhi hM s.toNNReal u hu).differentiableAt.hasDerivAt
        have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n))
        refine (hd.tendsto_slope_zero_right.comp ht).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [smul_eq_mul, one_div, inv_inv]
      exact measurable_of_tendsto_metrizable (fun n ↦
        (continuous_const.mul
          (((continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
            (by positivity)).comp continuous_real_toNNReal).sub
            ((continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
              hu.le).comp continuous_real_toNNReal))).measurable)
        (tendsto_pi_nhds.mpr hseq)
    have hm_psi : Measurable (fun s : ℝ ↦ deriv (bondPsi R P s.toNNReal) u) := by
      have hseq : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
          (bondPsi R P s.toNNReal (u + 1 / ((n : ℝ) + 1)) - bondPsi R P s.toNNReal u))
          atTop (𝓝 (deriv (bondPsi R P s.toNNReal) u)) := fun s ↦ by
        have hd := (analyticOnNhd_bondPsi hM s.toNNReal u hu).differentiableAt.hasDerivAt
        have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n))
        refine (hd.tendsto_slope_zero_right.comp ht).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [smul_eq_mul, one_div, inv_inv]
      exact measurable_of_tendsto_metrizable (fun n ↦
        (continuous_const.mul
          (((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
            (by positivity)).comp continuous_real_toNNReal).sub
            ((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
              hu.le).comp continuous_real_toNNReal))).measurable)
        (tendsto_pi_nhds.mpr hseq)
    exact ⟨hm_phi, hm_psi⟩
  · have hc_sum : Continuous (fun s : ℝ ↦
        bondPhi R P s.toNNReal (2 * w) + bondPsi R P s.toNNReal (2 * w)) :=
      ((continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        (by positivity)).comp continuous_real_toNNReal).add
      ((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        (by positivity)).comp continuous_real_toNNReal)
    obtain ⟨M_sum, _, hM_le⟩ :=
      (isCompact_Icc.image_of_continuousOn
        (hc_sum.continuousOn : ContinuousOn _ (Icc (0 : ℝ) (T : ℝ)))).isBounded.exists_pos_norm_le
    let C_T : ℝ := (4 / w) * Real.exp M_sum
    refine ⟨C_T, by positivity, fun s hs u hu ↦ ?_⟩
    have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hw) hu.1
    obtain ⟨hd_phi, hd_sum⟩ := deriv_bondPhi_bondPsi_eq hM hA_c1 hB_c1 hA0 hB0 hmart s.toNNReal
      hu_pos
    have hM_s : bondPhi R P s.toNNReal (2 * w) + bondPsi R P s.toNNReal (2 * w) ≤ M_sum := by
      have hn := hM_le _ ⟨s, hs, rfl⟩
      rw [Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans hn
    have hmono := monotoneOn_bondPhi_and_add hM hA_c1 hB_c1 hA0 hB0 hmart s.toNNReal
    have hphi_le_M : bondPhi R P s.toNNReal u ≤ M_sum := by
      have h1 := hmono.1 hu_pos.le (by positivity : 0 ≤ 2 * w) hu.2
      have h2 := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart s.toNNReal (by positivity : 0 ≤ 2 * w)
      linarith
    have hsum_le_M : bondPhi R P s.toNNReal u + bondPsi R P s.toNNReal u ≤ M_sum :=
      (hmono.2 hu_pos.le (by positivity : 0 ≤ 2 * w) hu.2).trans hM_s
    have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
    have hint_bd : ∀ (x : ℝ), 0 ≤ x →
        0 ≤ ∫ ω, R s.toNNReal ω *
          Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - u * R s.toNNReal ω)
          ∂(P x) ∧
        (∫ ω, R s.toNNReal ω *
          Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - u * R s.toNNReal ω)
          ∂(P x)) ≤ 2 / w := fun x hx ↦ by
      let _ := hM.isProbabilityMeasure hx
      have hnn : ∀ᵐ ω ∂(P x), 0 ≤ R s.toNNReal ω *
          Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - u * R s.toNNReal ω) :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ mul_nonneg (hω s.toNNReal) (Real.exp_pos _).le
      have hle_ae : ∀ᵐ ω ∂(P x), R s.toNNReal ω *
          Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - u * R s.toNNReal ω) ≤
          2 / w :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ by
          have hI := intervalIntegral.integral_nonneg (μ := volume) s.toNNReal.coe_nonneg
            fun r _ ↦ hω r.toNNReal
          have he : Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) -
              u * R s.toNNReal ω) ≤ Real.exp (-(w / 2) * R s.toNNReal ω) :=
            Real.exp_le_exp.mpr (by nlinarith [hu.1, hω s.toNNReal])
          exact (mul_le_mul_of_nonneg_left he (hω s.toNNReal)).trans
            ((mul_exp_neg_le_inv_pos_gen (half_pos hw) (hω s.toNNReal)).trans_eq
              (by field_simp [hw.ne']))
      have hsm_int : StronglyMeasurable (fun ω ↦ R s.toNNReal ω *
          Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - u * R s.toNNReal ω)) :=
        ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _)).mul
          (Real.continuous_exp.comp_stronglyMeasurable
            (((hadp_I s.toNNReal).mono (ℱ.le _)).neg.sub
              (((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _)).const_mul u)))
      have hint : Integrable (fun ω ↦ R s.toNNReal ω *
          Real.exp (-(∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - u * R s.toNNReal ω))
          (P x) :=
        Integrable.of_bound hsm_int.aestronglyMeasurable (2 / w)
          ((hnn.and hle_ae).mono fun ω ⟨h1, h2⟩ ↦ by
            rw [Real.norm_of_nonneg h1]
            exact h2)
      exact ⟨integral_nonneg_of_ae hnn,
        (integral_mono_ae hint (integrable_const (2 / w)) hle_ae).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])⟩
    obtain ⟨h0_nn, h0_le⟩ := hint_bd 0 le_rfl
    obtain ⟨h1_nn, h1_le⟩ := hint_bd 1 zero_le_one
    have hd_phi_nn : 0 ≤ deriv (bondPhi R P s.toNNReal) u := by
      rw [hd_phi]
      exact mul_nonneg (Real.exp_pos _).le h0_nn
    have hd_phi_le : deriv (bondPhi R P s.toNNReal) u ≤ (2 / w) * Real.exp M_sum := by
      rw [hd_phi]
      exact (mul_le_mul (Real.exp_le_exp.mpr hphi_le_M) h0_le h0_nn (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    have hd_sum_nn : 0 ≤ deriv (bondPhi R P s.toNNReal) u + deriv (bondPsi R P s.toNNReal) u := by
      rw [hd_sum]
      exact mul_nonneg (Real.exp_pos _).le h1_nn
    have hd_sum_le :
        deriv (bondPhi R P s.toNNReal) u + deriv (bondPsi R P s.toNNReal) u ≤
          (2 / w) * Real.exp M_sum := by
      rw [hd_sum]
      exact (mul_le_mul (Real.exp_le_exp.mpr hsum_le_M) h1_le h1_nn (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg hd_phi_nn]
      dsimp only [C_T]
      have hdiff_w : 4 / w - 2 / w = 2 / w := by ring
      have hc2 : (2 / w) * Real.exp M_sum ≤ (4 / w) * Real.exp M_sum :=
        mul_le_mul_of_nonneg_right (by linarith [div_pos zero_lt_two hw, hdiff_w])
          (Real.exp_pos _).le
      exact hd_phi_le.trans hc2
    · rw [abs_le]
      dsimp only [C_T]
      have hc_eq : 2 * ((2 / w) * Real.exp M_sum) = (4 / w) * Real.exp M_sum := by ring
      refine ⟨?_, ?_⟩
      · linarith
      · linarith

private lemma resolvent_bondGen_formulas
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {w : ℝ} (hw : 0 < w) {δ : ℝ} (hδ : 0 < δ)
    (hIψ_pos : 0 < ∫ s in (0 : ℝ)..δ, deriv (bondPsi R P s.toNNReal) w) :
    let I_ψ := ∫ s in (0 : ℝ)..δ, deriv (bondPsi R P s.toNNReal) w
    let I_φ := ∫ s in (0 : ℝ)..δ, deriv (bondPhi R P s.toNNReal) w
    let r_w := (bondPsi R P δ.toNNReal w - w) / I_ψ
    let f_w := (bondPhi R P δ.toNNReal w - r_w * I_φ) / δ
    HasDerivWithinAt (fun t : ℝ ↦ bondPsi R P t.toNNReal w) r_w (Ici 0) 0 ∧
    HasDerivWithinAt (fun t : ℝ ↦ bondPhi R P t.toNNReal w) f_w (Ici 0) 0 := by
  intro I_ψ I_φ r_w f_w
  obtain ⟨hm_d, C_δ, _, hC_bd⟩ :=
    spatial_deriv_meas_and_bound hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      δ.toNNReal hw
  let K_ψ (h s : ℝ) : ℝ :=
    if bondPsi R P h.toNNReal w = w then deriv (bondPsi R P s.toNNReal) w
    else (bondPsi R P s.toNNReal (bondPsi R P h.toNNReal w) - bondPsi R P s.toNNReal w) /
      (bondPsi R P h.toNNReal w - w)
  let K_φ (h s : ℝ) : ℝ :=
    if bondPsi R P h.toNNReal w = w then deriv (bondPhi R P s.toNNReal) w
    else (bondPhi R P s.toNNReal (bondPsi R P h.toNNReal w) - bondPhi R P s.toNNReal w) /
      (bondPsi R P h.toNNReal w - w)
  have hpsi_tend_w : Tendsto (fun h : ℝ ↦ bondPsi R P h.toNNReal w) (𝓝[>] 0) (𝓝 w) := by
    have hc : Continuous (fun h : ℝ ↦ bondPsi R P h.toNNReal w) :=
      (continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        hw.le).comp continuous_real_toNNReal
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.toNNReal_zero, bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hw.le] at ht
  have hev_in : ∀ᶠ h : ℝ in 𝓝[>] 0, bondPsi R P h.toNNReal w ∈ Icc (w / 2) (2 * w) := by
    have hopen : Ioo (w / 2) (2 * w) ∈ 𝓝 w :=
      Ioo_mem_nhds (half_lt_self hw) (by linarith)
    exact (hpsi_tend_w.eventually hopen).mono fun _ hh ↦ Ioo_subset_Icc_self hh
  have hKψ_meas : ∀ h : ℝ, 0 < h → Measurable (K_ψ h) := fun h _ ↦ by
    dsimp only [K_ψ]
    split_ifs with heq
    · exact (hm_d w hw).2
    · exact ((((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
          (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart h.toNNReal hw.le)).comp
          continuous_real_toNNReal).sub
        ((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hw.le).comp
          continuous_real_toNNReal)).div_const _).measurable
  have hKφ_meas : ∀ h : ℝ, 0 < h → Measurable (K_φ h) := fun h _ ↦ by
    dsimp only [K_φ]
    split_ifs with heq
    · exact (hm_d w hw).1
    · exact ((((continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
          (bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart h.toNNReal hw.le)).comp
          continuous_real_toNNReal).sub
        ((continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hw.le).comp
          continuous_real_toNNReal)).div_const _).measurable
  have hs_in_δ : ∀ s ∈ Set.uIoc (0 : ℝ) δ, s ∈ Icc (0 : ℝ) (δ.toNNReal : ℝ) := fun s hs ↦ by
    rw [Set.uIoc_of_le hδ.le] at hs
    rw [Real.coe_toNNReal δ hδ.le]
    exact ⟨hs.1.le, hs.2⟩
  have hK_bd : ∀ {h : ℝ}, bondPsi R P h.toNNReal w ∈ Icc (w / 2) (2 * w) →
      ∀ s ∈ Icc (0 : ℝ) (δ.toNNReal : ℝ), |K_ψ h s| ≤ C_δ ∧ |K_φ h s| ≤ C_δ :=
    fun {h} hh s hs ↦ by
      have hw_mem : w ∈ Icc (w / 2) (2 * w) := ⟨(half_lt_self hw).le, by linarith⟩
      refine ⟨?_, ?_⟩
      · dsimp only [K_ψ]
        split_ifs with heq
        · exact (hC_bd s hs w hw_mem).2
        · have hne : bondPsi R P h.toNNReal w - w ≠ 0 := sub_ne_zero.mpr heq
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := Icc (w / 2) (2 * w)) (f := bondPsi R P s.toNNReal)
            (fun u hu ↦ ((analyticOnNhd_bondPsi hM s.toNNReal u
              (lt_of_lt_of_le (half_pos hw) hu.1)).differentiableAt.hasDerivAt).hasDerivWithinAt)
            (fun u hu ↦ by
              rw [Real.norm_eq_abs]
              exact (hC_bd s hs u hu).2)
            (convex_Icc (w / 2) (2 * w)) hw_mem hh
          simp only [Real.norm_eq_abs] at hmv
          rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
          exact hmv
      · dsimp only [K_φ]
        split_ifs with heq
        · exact (hC_bd s hs w hw_mem).1
        · have hne : bondPsi R P h.toNNReal w - w ≠ 0 := sub_ne_zero.mpr heq
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := Icc (w / 2) (2 * w)) (f := bondPhi R P s.toNNReal)
            (fun u hu ↦ ((analyticOnNhd_bondPhi hM s.toNNReal u
              (lt_of_lt_of_le (half_pos hw) hu.1)).differentiableAt.hasDerivAt).hasDerivWithinAt)
            (fun u hu ↦ by
              rw [Real.norm_eq_abs]
              exact (hC_bd s hs u hu).1)
            (convex_Icc (w / 2) (2 * w)) hw_mem hh
          simp only [Real.norm_eq_abs] at hmv
          rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
          exact hmv
  have hJψ_lim : Tendsto (fun h : ℝ ↦ ∫ s in (0 : ℝ)..δ, K_ψ h s) (𝓝[>] 0) (𝓝 I_ψ) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_δ)
      (eventually_nhdsWithin_of_forall fun h hh ↦ (hKψ_meas h hh).aestronglyMeasurable)
      (hev_in.mono fun h hh ↦ Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hK_bd hh s (hs_in_δ s hs)).1)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ ?_)
    have hd := (analyticOnNhd_bondPsi hM s.toNNReal w hw).differentiableAt.hasDerivAt
    have hcomp := (continuousAt_diffQuotient_of_hasDerivAt hd).tendsto.comp hpsi_tend_w
    simp only [↓reduceIte] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  have hJφ_lim : Tendsto (fun h : ℝ ↦ ∫ s in (0 : ℝ)..δ, K_φ h s) (𝓝[>] 0) (𝓝 I_φ) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_δ)
      (eventually_nhdsWithin_of_forall fun h hh ↦ (hKφ_meas h hh).aestronglyMeasurable)
      (hev_in.mono fun h hh ↦ Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hK_bd hh s (hs_in_δ s hs)).2)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ ?_)
    have hd := (analyticOnNhd_bondPhi hM s.toNNReal w hw).differentiableAt.hasDerivAt
    have hcomp := (continuousAt_diffQuotient_of_hasDerivAt hd).tendsto.comp hpsi_tend_w
    simp only [↓reduceIte] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  have hshift_ψ : Tendsto
      (fun h : ℝ ↦ (∫ s in (0 : ℝ)..δ,
        (bondPsi R P (s + h).toNNReal w - bondPsi R P s.toNNReal w)) / h)
      (𝓝[>] 0) (𝓝 (bondPsi R P δ.toNNReal w - w)) := by
    have hg_cont : Continuous (fun s : ℝ ↦ bondPsi R P s.toNNReal w) :=
      (continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hw.le).comp
        continuous_real_toNNReal
    have ht := tendsto_integral_shift_sub_div hg_cont (δ := δ)
    rwa [Real.toNNReal_zero, bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hw.le] at ht
  have hprod_ψ : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ((bondPsi R P h.toNNReal w - w) / h) * (∫ s in (0 : ℝ)..δ, K_ψ h s) =
        (∫ s in (0 : ℝ)..δ, (bondPsi R P (s + h).toNNReal w - bondPsi R P s.toNNReal w)) / h :=
    eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hδ.le] at hs
      have hadd_nn : (s + h).toNNReal = h.toNNReal + s.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add, Real.coe_toNNReal (s + h) (add_nonneg hs.1 hh.le),
          Real.coe_toNNReal h hh.le, Real.coe_toNNReal s hs.1, add_comm]
      have hsemi := bondPsi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        h.toNNReal s.toNNReal hw.le
      dsimp only [K_ψ]
      rw [hadd_nn, hsemi]
      split_ifs with heq
      · rw [heq]
        ring
      · have hne : bondPsi R P h.toNNReal w - w ≠ 0 := sub_ne_zero.mpr heq
        field_simp [hne, hh.ne']
  have hquot_ψ : Tendsto (fun h : ℝ ↦ (bondPsi R P h.toNNReal w - w) / h) (𝓝[>] 0) (𝓝 r_w) := by
    have hdiv := hshift_ψ.div hJψ_lim hIψ_pos.ne'
    refine hdiv.congr' ((hprod_ψ.and
      (Ioi_mem_nhds hIψ_pos |> hJψ_lim.eventually)).mono fun h ⟨hp, hJ_pos⟩ ↦ ?_)
    change ((∫ s in (0 : ℝ)..δ,
      (bondPsi R P (s + h).toNNReal w - bondPsi R P s.toNNReal w)) / h) /
        (∫ s in (0 : ℝ)..δ, K_ψ h s) = _
    rw [← hp, mul_div_cancel_right₀ _ (mem_Ioi.mp hJ_pos).ne']
  have hshift_φ : Tendsto
      (fun h : ℝ ↦ (∫ s in (0 : ℝ)..δ,
        (bondPhi R P (s + h).toNNReal w - bondPhi R P s.toNNReal w)) / h)
      (𝓝[>] 0) (𝓝 (bondPhi R P δ.toNNReal w)) := by
    have hg_cont : Continuous (fun s : ℝ ↦ bondPhi R P s.toNNReal w) :=
      (continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hw.le).comp
        continuous_real_toNNReal
    have ht := tendsto_integral_shift_sub_div hg_cont (δ := δ)
    rwa [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hw.le, sub_zero] at ht
  have hprod_φ' : ∀ᶠ h : ℝ in 𝓝[>] 0,
      bondPhi R P h.toNNReal w / h =
        ((∫ s in (0 : ℝ)..δ, (bondPhi R P (s + h).toNNReal w - bondPhi R P s.toNNReal w)) / h -
          ((bondPsi R P h.toNNReal w - w) / h) * (∫ s in (0 : ℝ)..δ, K_φ h s)) / δ := by
    filter_upwards [hev_in, self_mem_nhdsWithin] with h hh_in hh_pos
    have hint_K : IntervalIntegrable (K_φ h) volume 0 δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
      exact IntegrableOn.of_bound measure_Ioc_lt_top (hKφ_meas h hh_pos).aestronglyMeasurable C_δ
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs]
          have hs_u : s ∈ Set.uIoc 0 δ := by rwa [Set.uIoc_of_le hδ.le]
          exact (hK_bd hh_in s (hs_in_δ s hs_u)).2)
    have hid : δ * (bondPhi R P h.toNNReal w / h) +
        ((bondPsi R P h.toNNReal w - w) / h) * (∫ s in (0 : ℝ)..δ, K_φ h s) =
        (∫ s in (0 : ℝ)..δ, (bondPhi R P (s + h).toNNReal w - bondPhi R P s.toNNReal w)) / h := by
      have hconst_eq : δ * (bondPhi R P h.toNNReal w / h) =
          ∫ _ in (0 : ℝ)..δ, (bondPhi R P h.toNNReal w / h) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hconst_eq, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add intervalIntegrable_const (hint_K.const_mul _),
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hδ.le] at hs
      have hadd_nn : (s + h).toNNReal = h.toNNReal + s.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add, Real.coe_toNNReal (s + h) (add_nonneg hs.1 hh_pos.le),
          Real.coe_toNNReal h hh_pos.le, Real.coe_toNNReal s hs.1, add_comm]
      have hsemi := bondPhi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        h.toNNReal s.toNNReal hw.le
      dsimp only [K_φ]
      rw [hadd_nn, hsemi]
      split_ifs with heq
      · rw [heq]
        ring
      · have hne : bondPsi R P h.toNNReal w - w ≠ 0 := sub_ne_zero.mpr heq
        field_simp [hne, hh_pos.ne']
        ring
    rw [← hid, add_sub_cancel_right, mul_div_cancel_left₀ _ hδ.ne']
  have hquot_φ : Tendsto (fun h : ℝ ↦ bondPhi R P h.toNNReal w / h) (𝓝[>] 0) (𝓝 f_w) :=
    ((hshift_φ.sub (hquot_ψ.mul hJφ_lim)).div_const δ).congr'
      (hprod_φ'.mono fun _ h ↦ h.symm)
  have hsdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext u
    simp [lt_iff_le_and_ne, eq_comm]
  have hd_ψ : HasDerivWithinAt (fun t : ℝ ↦ bondPsi R P t.toNNReal w) r_w (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff]
    refine hquot_ψ.congr' (eventually_nhdsWithin_of_forall fun h (_hh : 0 < h) ↦ ?_)
    rw [slope_def_module, sub_zero, Real.toNNReal_zero,
      bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hw.le, smul_eq_mul, inv_mul_eq_div]
  have hd_φ : HasDerivWithinAt (fun t : ℝ ↦ bondPhi R P t.toNNReal w) f_w (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff]
    refine hquot_φ.congr' (eventually_nhdsWithin_of_forall fun h (_hh : 0 < h) ↦ ?_)
    rw [slope_def_module, sub_zero, Real.toNNReal_zero,
      bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hw.le, sub_zero, smul_eq_mul, inv_mul_eq_div]
  exact ⟨hd_ψ, hd_φ⟩

/-- Identification `bondGenF R P (B u) = derivWithin A (Ici 0) u` for all `u ≥ 0`. -/
theorem bondGenF_eq_derivWithin_A_on_B
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {u : ℝ} (hu : 0 ≤ u) :
    bondGenF R P (B u) = derivWithin A (Ici 0) u := by
  obtain ⟨hdA, _⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hA_c1
  have hd_u0 : HasDerivWithinAt A (derivWithin A (Ici 0) u) (Ici 0) ((0 : ℝ) + u) := by
    rw [zero_add]
    exact (hdA u hu).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t + u) (Ici 0) (Ici 0) :=
    fun _ ht ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) hu)
  have hd_shift : HasDerivWithinAt (fun t : ℝ ↦ A (t + u) - A u) (derivWithin A (Ici 0) u)
      (Ici 0) 0 := by
    have h1 := hd_u0.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const u).hasDerivWithinAt hmaps
    simpa [zero_add] using h1.sub_const (A u)
  have hd_phi : HasDerivWithinAt (fun t : ℝ ↦ bondPhi R P t.toNNReal (B u))
      (derivWithin A (Ici 0) u) (Ici 0) 0 :=
    hd_shift.congr (fun t (ht : t ∈ Ici (0 : ℝ)) ↦ by
      rw [bondPhi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart t.toNNReal hu,
        Real.coe_toNNReal t (mem_Ici.mp ht)])
      (by
        rw [Real.toNNReal_zero, bondPhi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart 0 hu,
          NNReal.coe_zero, zero_add, sub_self])
  exact hd_phi.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Identification `bondGenR R P (B u) = derivWithin B (Ici 0) u` for all `u ≥ 0`. -/
theorem bondGenR_eq_derivWithin_B_on_B
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {u : ℝ} (hu : 0 ≤ u) :
    bondGenR R P (B u) = derivWithin B (Ici 0) u := by
  obtain ⟨hdB, _⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hB_c1
  have hd_u0 : HasDerivWithinAt B (derivWithin B (Ici 0) u) (Ici 0) ((0 : ℝ) + u) := by
    rw [zero_add]
    exact (hdB u hu).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t + u) (Ici 0) (Ici 0) :=
    fun _ ht ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) hu)
  have hd_shift : HasDerivWithinAt (fun t : ℝ ↦ B (t + u)) (derivWithin B (Ici 0) u) (Ici 0) 0 := by
    have h1 := hd_u0.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const u).hasDerivWithinAt hmaps
    exact (h1.congr (fun _ _ ↦ rfl) rfl).congr_deriv (mul_one _)
  have hd_psi : HasDerivWithinAt (fun t : ℝ ↦ bondPsi R P t.toNNReal (B u))
      (derivWithin B (Ici 0) u) (Ici 0) 0 :=
    hd_shift.congr (fun t (ht : t ∈ Ici (0 : ℝ)) ↦ by
      rw [bondPsi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart t.toNNReal hu,
        Real.coe_toNNReal t (mem_Ici.mp ht)])
      (by
        rw [Real.toNNReal_zero, bondPsi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart 0 hu,
          NNReal.coe_zero, zero_add])
  exact hd_psi.derivWithin (uniqueDiffWithinAt_Ici 0)

private lemma exists_pos_resolvent_window
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {w : ℝ} (hw : 0 < w) :
    ∃ δ > 0, 0 < ∫ s in (0 : ℝ)..δ, deriv (bondPsi R P s.toNNReal) w := by
  have hd_lim := (tendsto_deriv_bondPhi_bondPsi_zero hM hstoch hA_c1 hB_c1 hA0 hB0 hmart hw).2
  have htnn : Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
    simpa [Real.toNNReal_zero] using continuous_real_toNNReal.tendsto 0
  have hc0 : Tendsto (fun s : ℝ ↦ deriv (bondPsi R P s.toNNReal) w) (𝓝 (0 : ℝ)) (𝓝 1) :=
    (hd_lim.comp htnn).congr fun _ ↦ rfl
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hc0 (1 / 2) (by norm_num))
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  obtain ⟨hm_d, C_δ, _, hC_bd⟩ :=
    spatial_deriv_meas_and_bound hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      δ.toNNReal hw
  have hint : IntervalIntegrable (fun s : ℝ ↦ deriv (bondPsi R P s.toNNReal) w) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
    exact IntegrableOn.of_bound measure_Ioc_lt_top (hm_d w hw).2.aestronglyMeasurable C_δ
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hs_c : s ∈ Icc (0 : ℝ) (δ.toNNReal : ℝ) := by
          rw [Real.coe_toNNReal δ hδ_pos.le]
          exact ⟨hs.1.le, hs.2⟩
        exact (hC_bd s hs_c w ⟨(half_lt_self hw).le, by linarith⟩).2)
  have hge : ∫ _ in (0 : ℝ)..δ, (1 / 2 : ℝ) ≤
      ∫ s in (0 : ℝ)..δ, deriv (bondPsi R P s.toNNReal) w :=
    intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const hint fun s hs ↦ by
      have hd := hδ₁ (y := s) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (half_lt_self hδ₁_pos))
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge
  exact ⟨δ, hδ_pos, lt_of_lt_of_le (by positivity) hge⟩

/-- Right-differentiability at `t = 0` of `t ↦ bondPhi R P t.toNNReal lam` for all `lam ≥ 0`. -/
theorem hasDerivWithinAt_bondPhi_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun t : ℝ ↦ bondPhi R P t.toNNReal lam) (bondGenF R P lam) (Ici 0) 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · obtain ⟨hdA, _⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hA_c1
    have hd0 := (hdA 0 self_mem_Ici).hasDerivWithinAt
    have hd_phi : HasDerivWithinAt (fun t : ℝ ↦ bondPhi R P t.toNNReal 0)
        (derivWithin A (Ici 0) 0) (Ici 0) 0 :=
      hd0.congr (fun t (ht : t ∈ Ici (0 : ℝ)) ↦ by
        have h := bondPhi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart t.toNNReal le_rfl
        simp only [hB0, add_zero, hA0, sub_zero, Real.coe_toNNReal t (mem_Ici.mp ht)] at h
        exact h)
        (by rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl, hA0])
    have heq : bondGenF R P 0 = derivWithin A (Ici 0) 0 :=
      hd_phi.derivWithin (uniqueDiffWithinAt_Ici 0)
    rwa [heq]
  · obtain ⟨δ, hδ_pos, hI_pos⟩ :=
      exists_pos_resolvent_window hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam_pos
    obtain ⟨_, hd_φ⟩ :=
      resolvent_bondGen_formulas hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        hlam_pos hδ_pos hI_pos
    have heq : bondGenF R P lam = _ := hd_φ.derivWithin (uniqueDiffWithinAt_Ici 0)
    rwa [heq]

/-- Right-differentiability at `t = 0` of `t ↦ bondPsi R P t.toNNReal lam` for all `lam ≥ 0`. -/
theorem hasDerivWithinAt_bondPsi_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    HasDerivWithinAt (fun t : ℝ ↦ bondPsi R P t.toNNReal lam) (bondGenR R P lam) (Ici 0) 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · obtain ⟨hdB, _⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hB_c1
    have hd0 := (hdB 0 self_mem_Ici).hasDerivWithinAt
    have hd_psi : HasDerivWithinAt (fun t : ℝ ↦ bondPsi R P t.toNNReal 0)
        (derivWithin B (Ici 0) 0) (Ici 0) 0 :=
      hd0.congr (fun t (ht : t ∈ Ici (0 : ℝ)) ↦ by
        have h := bondPsi_eq_on_B hM hA_c1 hB_c1 hA0 hB0 hmart t.toNNReal le_rfl
        simp only [hB0, add_zero, Real.coe_toNNReal t (mem_Ici.mp ht)] at h
        exact h)
        (by rw [Real.toNNReal_zero, bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl, hB0])
    have heq : bondGenR R P 0 = derivWithin B (Ici 0) 0 :=
      hd_psi.derivWithin (uniqueDiffWithinAt_Ici 0)
    rwa [heq]
  · obtain ⟨δ, hδ_pos, hI_pos⟩ :=
      exists_pos_resolvent_window hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam_pos
    obtain ⟨hd_ψ, _⟩ :=
      resolvent_bondGen_formulas hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        hlam_pos hδ_pos hI_pos
    have heq : bondGenR R P lam = _ := hd_ψ.derivWithin (uniqueDiffWithinAt_Ici 0)
    rwa [heq]

private lemma continuousAt_bondGenF_bondGenR_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ContinuousAt (bondGenF R P) w₀ ∧ ContinuousAt (bondGenR R P) w₀ := by
  obtain ⟨δ, hδ_pos, hI₀_pos⟩ :=
    exists_pos_resolvent_window hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hw₀
  obtain ⟨hm_d, C_δ, _, hC_bd⟩ :=
    spatial_deriv_meas_and_bound hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      δ.toNNReal hw₀
  let I_ψ_fn (w : ℝ) : ℝ := ∫ s in (0 : ℝ)..δ, deriv (bondPsi R P s.toNNReal) w
  let I_φ_fn (w : ℝ) : ℝ := ∫ s in (0 : ℝ)..δ, deriv (bondPhi R P s.toNNReal) w
  have hs_in_δ : ∀ s ∈ Set.uIoc (0 : ℝ) δ, s ∈ Icc (0 : ℝ) (δ.toNNReal : ℝ) := fun s hs ↦ by
    rw [Set.uIoc_of_le hδ_pos.le] at hs
    rw [Real.coe_toNNReal δ hδ_pos.le]
    exact ⟨hs.1.le, hs.2⟩
  have hopen : Ioo (w₀ / 2) (2 * w₀) ∈ 𝓝 w₀ := Ioo_mem_nhds (half_lt_self hw₀) (by linarith)
  have hc_Iψ : ContinuousAt I_ψ_fn w₀ := by
    rw [ContinuousAt]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_δ)
      ((Filter.eventually_of_mem hopen) fun w hw ↦
        (hm_d w (lt_of_lt_of_le (half_pos hw₀) hw.1.le)).2.aestronglyMeasurable)
      ((Filter.eventually_of_mem hopen) fun w hw ↦ Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hC_bd s (hs_in_δ s hs) w (Ioo_subset_Icc_self hw)).2)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ by
        have hcd : ContDiffOn ℝ 1 (bondPsi R P s.toNNReal) (Ioi 0) :=
          (analyticOnNhd_bondPsi hM s.toNNReal).contDiffOn (uniqueDiffOn_Ioi 0)
        exact ((hcd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
          (Ioi_mem_nhds hw₀)).tendsto)
  have hc_Iφ : ContinuousAt I_φ_fn w₀ := by
    rw [ContinuousAt]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_δ)
      ((Filter.eventually_of_mem hopen) fun w hw ↦
        (hm_d w (lt_of_lt_of_le (half_pos hw₀) hw.1.le)).1.aestronglyMeasurable)
      ((Filter.eventually_of_mem hopen) fun w hw ↦ Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hC_bd s (hs_in_δ s hs) w (Ioo_subset_Icc_self hw)).1)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ by
        have hcd : ContDiffOn ℝ 1 (bondPhi R P s.toNNReal) (Ioi 0) :=
          (analyticOnNhd_bondPhi hM s.toNNReal).contDiffOn (uniqueDiffOn_Ioi 0)
        exact ((hcd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
          (Ioi_mem_nhds hw₀)).tendsto)
  have hev_pos : ∀ᶠ w : ℝ in 𝓝 w₀, 0 < w ∧ 0 < I_ψ_fn w :=
    (eventually_gt_nhds hw₀).and (Ioi_mem_nhds hI₀_pos |> hc_Iψ.eventually)
  let R_expr (w : ℝ) : ℝ := (bondPsi R P δ.toNNReal w - w) / I_ψ_fn w
  let F_expr (w : ℝ) : ℝ := (bondPhi R P δ.toNNReal w - R_expr w * I_φ_fn w) / δ
  have hc_R : ContinuousAt R_expr w₀ :=
    (((analyticOnNhd_bondPsi hM δ.toNNReal w₀ hw₀).continuousAt.sub continuousAt_id).div
      hc_Iψ hI₀_pos.ne')
  have hc_F : ContinuousAt F_expr w₀ :=
    (((analyticOnNhd_bondPhi hM δ.toNNReal w₀ hw₀).continuousAt.sub (hc_R.mul hc_Iφ)).div_const δ)
  have hev_eq : ∀ᶠ w : ℝ in 𝓝 w₀, bondGenR R P w = R_expr w ∧ bondGenF R P w = F_expr w :=
    hev_pos.mono fun w ⟨hw_pos, hIw_pos⟩ ↦ by
      obtain ⟨hd_ψ, hd_φ⟩ :=
        resolvent_bondGen_formulas hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
          hw_pos hδ_pos hIw_pos
      exact ⟨hd_ψ.derivWithin (uniqueDiffWithinAt_Ici 0),
        hd_φ.derivWithin (uniqueDiffWithinAt_Ici 0)⟩
  exact ⟨hc_F.congr (hev_eq.mono fun _ h ↦ h.2.symm),
    hc_R.congr (hev_eq.mono fun _ h ↦ h.1.symm)⟩

/-- Continuity of `bondGenF R P` on `[0, ∞)`. -/
theorem continuousOn_bondGenF
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    ContinuousOn (bondGenF R P) (Ici 0) := by
  intro w hw
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · obtain ⟨_, _, _, _, δ₀, hδ₀_pos, _, _, hstrict, _, _, _⟩ :=
      bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
    obtain ⟨_, hcA'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hA_c1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.mp (hcA' 0 self_mem_Ici) ε hε
    let η : ℝ := min (δ₀ / 2) (η₁ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (half_pos hη₁_pos)
    have hη_le_δ₀ : η ≤ δ₀ := (min_le_left _ _).trans (half_lt_self hδ₀_pos).le
    have hBη_pos : 0 < B η := by
      rw [← hB0]
      exact hstrict ⟨le_rfl, hδ₀_pos.le⟩ ⟨hη_pos.le, hη_le_δ₀⟩ hη_pos
    refine ⟨B η, hBη_pos, fun v hv_nn hv_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv_nn] at hv_dist
    have hv_mem : v ∈ B '' Icc 0 η := by
      have hsub := intermediate_value_Icc hη_pos.le (hB_c1.continuousOn.mono fun u hu ↦ hu.1)
      rw [hB0] at hsub
      exact hsub ⟨hv_nn, hv_dist.le⟩
    rcases hv_mem with ⟨u, hu, rfl⟩
    have hf_u := bondGenF_eq_derivWithin_A_on_B hM hA_c1 hB_c1 hA0 hB0 hmart hu.1
    have hf_0 := bondGenF_eq_derivWithin_A_on_B hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl
    rw [hB0] at hf_0
    rw [hf_u, hf_0]
    exact hη₁ hu.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₁_pos)))
  · exact (continuousAt_bondGenF_bondGenR_pos hM hstoch hfeller_decay
      hA_c1 hB_c1 hA0 hB0 hmart hw_pos).1.continuousWithinAt

/-- Continuity of `bondGenR R P` on `[0, ∞)`. -/
theorem continuousOn_bondGenR
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    ContinuousOn (bondGenR R P) (Ici 0) := by
  intro w hw
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · obtain ⟨_, _, _, _, δ₀, hδ₀_pos, _, _, hstrict, _, _, _⟩ :=
      bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
    obtain ⟨_, hcB'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hB_c1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.mp (hcB' 0 self_mem_Ici) ε hε
    let η : ℝ := min (δ₀ / 2) (η₁ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (half_pos hη₁_pos)
    have hη_le_δ₀ : η ≤ δ₀ := (min_le_left _ _).trans (half_lt_self hδ₀_pos).le
    have hBη_pos : 0 < B η := by
      rw [← hB0]
      exact hstrict ⟨le_rfl, hδ₀_pos.le⟩ ⟨hη_pos.le, hη_le_δ₀⟩ hη_pos
    refine ⟨B η, hBη_pos, fun v hv_nn hv_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv_nn] at hv_dist
    have hv_mem : v ∈ B '' Icc 0 η := by
      have hsub := intermediate_value_Icc hη_pos.le (hB_c1.continuousOn.mono fun u hu ↦ hu.1)
      rw [hB0] at hsub
      exact hsub ⟨hv_nn, hv_dist.le⟩
    rcases hv_mem with ⟨u, hu, rfl⟩
    have hr_u := bondGenR_eq_derivWithin_B_on_B hM hA_c1 hB_c1 hA0 hB0 hmart hu.1
    have hr_0 := bondGenR_eq_derivWithin_B_on_B hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl
    rw [hB0] at hr_0
    rw [hr_u, hr_0]
    exact hη₁ hu.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₁_pos)))
  · exact (continuousAt_bondGenF_bondGenR_pos hM hstoch hfeller_decay
      hA_c1 hB_c1 hA0 hB0 hmart hw_pos).2.continuousWithinAt

end ProbabilityTheory

end
