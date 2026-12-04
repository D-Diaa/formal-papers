module

public import PaperLib.Probability.Process.FilteredLikelihood

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Martingale.Convergence

/-!
# Discrete-Time Predictable Absolute Continuity

This module proves the discrete-time Kabanov–Liptser–Shiryaev / Jacod–Shiryaev predictable
absolute continuity theorem characterizing `P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le)` via
the `P`-almost sure summability of `predictableHellingerStep ℱ P Q`, together with product
Bernoulli separation witnesses on `ℕ → Bool`.

## Main declarations

- `ProbabilityTheory.absolutelyContinuous_trim_iSup_iff_ae_summable_predictableHellingerStep`:
  discrete-time Kabanov–Liptser–Shiryaev / Jacod–Shiryaev predictable absolute continuity theorem.
- `ProbabilityTheory.exists_nontrivial_absolutelyContinuous_trim_iSup`,
  `ProbabilityTheory.exists_nontrivial_not_absolutelyContinuous_trim_iSup`: product Bernoulli
  separation witnesses on `ℕ → Bool`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Discrete-time predictable absolute continuity theorem -/

section PredictableAbsoluteContinuityTheorem

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private lemma trimmed_rnDeriv_convergence {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) :
    let hmInf : (⨆ n, ℱ n) ≤ m₀ := iSup_le ℱ.le
    let PInf := P.trim hmInf
    let QInf := Q.trim hmInf
    let μInf := PInf + QInf
    let ℱInf : @Filtration Ω ℕ _ (⨆ n, ℱ n) := ⟨ℱ.seq, ℱ.mono', le_iSup ℱ.seq⟩
    let pInf : Ω → ℝ := fun ω ↦ (@Measure.rnDeriv Ω (⨆ n, ℱ n) PInf μInf ω).toReal
    let qInf : Ω → ℝ := fun ω ↦ (@Measure.rnDeriv Ω (⨆ n, ℱ n) QInf μInf ω).toReal
    (∀ᵐ ω ∂μInf, Tendsto (fun n ↦ μInf[pInf | ℱInf n] ω) atTop (𝓝 (pInf ω))) ∧
      (∀ᵐ ω ∂μInf, Tendsto (fun n ↦ μInf[qInf | ℱInf n] ω) atTop (𝓝 (qInf ω))) ∧
      (∀ n, ∀ᵐ ω ∂μInf, filteredRnDeriv ℱ P Q n ω * μInf[qInf | ℱInf n] ω =
        μInf[pInf | ℱInf n] ω) := by
  intro hmInf PInf QInf μInf ℱInf pInf qInf
  let _ : MeasurableSpace Ω := ⨆ n, ℱ n
  have hPInf : IsFiniteMeasure PInf := @isFiniteMeasure_trim Ω (⨆ n, ℱ n) m₀ P hmInf _
  have hQInf : IsFiniteMeasure QInf := @isFiniteMeasure_trim Ω (⨆ n, ℱ n) m₀ Q hmInf _
  have hPμ : PInf ≪ μInf := Measure.AbsolutelyContinuous.rfl.add_right QInf
  have hQμ : QInf ≪ μInf := Measure.AbsolutelyContinuous.rfl.add_right' PInf
  have hp_sm : StronglyMeasurable[⨆ n, ℱInf n] pInf :=
    (Measure.measurable_rnDeriv PInf μInf).ennreal_toReal.stronglyMeasurable
  have hq_sm : StronglyMeasurable[⨆ n, ℱInf n] qInf :=
    (Measure.measurable_rnDeriv QInf μInf).ennreal_toReal.stronglyMeasurable
  have hp_int : Integrable pInf μInf :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv PInf μInf).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top PInf μInf).ne
  have hq_int : Integrable qInf μInf :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv QInf μInf).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top QInf μInf).ne
  refine ⟨hp_int.tendsto_ae_condExp hp_sm, hq_int.tendsto_ae_condExp hq_sm, fun n ↦ ?_⟩
  have htrimP : PInf.trim (ℱInf.le n) = P.trim (ℱ.le n) := trim_trim
  have htrimQ : QInf.trim (ℱInf.le n) = Q.trim (ℱ.le n) := trim_trim
  have hlocInf : PInf.trim (ℱInf.le n) ≪ QInf.trim (ℱInf.le n) := by
    rw [htrimP, htrimQ]; exact hloc n
  have hp_rn := toReal_rnDeriv_trim (ℱInf.le n) hPμ
  have hq_rn := toReal_rnDeriv_trim (ℱInf.le n) hQμ
  have hPn : IsFiniteMeasure (PInf.trim (ℱInf.le n)) := isFiniteMeasure_trim (ℱInf.le n)
  have hQn : IsFiniteMeasure (QInf.trim (ℱInf.le n)) := isFiniteMeasure_trim (ℱInf.le n)
  have hμn : IsFiniteMeasure (μInf.trim (ℱInf.le n)) := isFiniteMeasure_trim (ℱInf.le n)
  have hmul_rn := @Measure.rnDeriv_mul_rnDeriv Ω (ℱ n) (PInf.trim (ℱInf.le n))
    (QInf.trim (ℱInf.le n)) (μInf.trim (ℱInf.le n)) inferInstance inferInstance inferInstance
    hlocInf
  have hZ_eq : filteredRnDeriv ℱ P Q n =
      fun ω ↦ ((PInf.trim (ℱInf.le n)).rnDeriv (QInf.trim (ℱInf.le n)) ω).toReal := by
    ext ω; rw [filteredRnDeriv_apply, htrimP, htrimQ]
  have htrim_ae : (fun ω ↦ filteredRnDeriv ℱ P Q n ω * μInf[qInf | ℱInf n] ω) =ᵐ[
      μInf.trim (ℱInf.le n)] μInf[pInf | ℱInf n] := by
    filter_upwards [hp_rn, hq_rn, hmul_rn] with ω hpω hqω hmω
    rw [hZ_eq, ← hqω, ← hpω, ← ENNReal.toReal_mul, ← Pi.mul_apply, hmω]
  exact ae_eq_of_ae_eq_trim htrim_ae

private lemma ae_bdd_inv_sqrt_of_ac_iSup {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hac : P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le)) :
    ∀ᵐ ω ∂P, ∃ c > 0, ∃ M : ℕ, ∀ n,
      c ≤ (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹ ∧
        (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹ ≤ M := by
  let hmInf : (⨆ n, ℱ n) ≤ m₀ := iSup_le ℱ.le
  obtain ⟨hp_lim, hq_lim, hZ_rel⟩ := trimmed_rnDeriv_convergence hloc
  let _ : MeasurableSpace Ω := ⨆ n, ℱ n
  let PInf : Measure Ω := @Measure.trim Ω (⨆ n, ℱ n) m₀ P hmInf
  let QInf : Measure Ω := @Measure.trim Ω (⨆ n, ℱ n) m₀ Q hmInf
  let μInf : Measure Ω := PInf + QInf
  have hPInf : IsFiniteMeasure PInf := @isFiniteMeasure_trim Ω (⨆ n, ℱ n) m₀ P hmInf _
  have hQInf : IsFiniteMeasure QInf := @isFiniteMeasure_trim Ω (⨆ n, ℱ n) m₀ Q hmInf _
  have hPμ : PInf ≪ μInf := Measure.AbsolutelyContinuous.rfl.add_right QInf
  have hQμ : QInf ≪ μInf := Measure.AbsolutelyContinuous.rfl.add_right' PInf
  let pInf : Ω → ℝ := fun ω ↦ (PInf.rnDeriv μInf ω).toReal
  let qInf : Ω → ℝ := fun ω ↦ (QInf.rnDeriv μInf ω).toReal
  have hp_pos : ∀ᵐ ω ∂PInf, 0 < pInf ω := by
    let sp : Set Ω := {ω | pInf ω = 0}
    have hsp : MeasurableSet sp :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv PInf μInf).ennreal_toReal measurable_const
    have h0 : PInf.real sp = 0 := by
      rw [← Measure.setIntegral_toReal_rnDeriv hPμ sp,
        setIntegral_congr_fun hsp (fun ω (hω : ω ∈ sp) ↦ hω), integral_zero]
    have hPsp : PInf sp = 0 :=
      (measureReal_eq_zero_iff (μ := PInf) (h := measure_ne_top PInf sp)).mp h0
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ le_antisymm (not_lt.mp hω) ENNReal.toReal_nonneg) hPsp
  have hq_pos_Q : ∀ᵐ ω ∂QInf, 0 < qInf ω := by
    let sq : Set Ω := {ω | qInf ω = 0}
    have hsq : MeasurableSet sq :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv QInf μInf).ennreal_toReal measurable_const
    have h0 : QInf.real sq = 0 := by
      rw [← Measure.setIntegral_toReal_rnDeriv hQμ sq,
        setIntegral_congr_fun hsq (fun ω (hω : ω ∈ sq) ↦ hω), integral_zero]
    have hQsq : QInf sq = 0 :=
      (measureReal_eq_zero_iff (μ := QInf) (h := measure_ne_top QInf sq)).mp h0
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ le_antisymm (not_lt.mp hω) ENNReal.toReal_nonneg) hQsq
  have hZ_pos_P : ∀ᵐ ω ∂P, ∀ n, 0 < filteredRnDeriv ℱ P Q n ω :=
    ae_all_iff.mpr fun n ↦ ae_pos_filteredRnDeriv (hloc n)
  have h_ae_PInf : ∀ᵐ ω ∂PInf, 0 < pInf ω ∧ 0 < qInf ω ∧
      Tendsto (fun n ↦ filteredRnDeriv ℱ P Q n ω) atTop (𝓝 (pInf ω / qInf ω)) := by
    filter_upwards [hp_pos, hac hq_pos_Q, hPμ hp_lim, hPμ hq_lim,
      ae_all_iff.mpr fun n ↦ hPμ (hZ_rel n)] with ω hp0 hq0 hpl hql hrel
    refine ⟨hp0, hq0, ?_⟩
    have hdiv := hpl.div hql hq0.ne'
    refine hdiv.congr' ?_
    filter_upwards [hql.eventually (lt_mem_nhds hq0)] with n hqn_pos
    exact ((eq_div_iff hqn_pos.ne').mpr (hrel n)).symm
  have h_ae_P : ∀ᵐ ω ∂P, 0 < pInf ω ∧ 0 < qInf ω ∧
      Tendsto (fun n ↦ filteredRnDeriv ℱ P Q n ω) atTop (𝓝 (pInf ω / qInf ω)) := by
    let _ : MeasurableSpace Ω := m₀
    exact measure_eq_zero_of_trim_eq_zero hmInf h_ae_PInf
  let _ : MeasurableSpace Ω := m₀
  filter_upwards [h_ae_P, hZ_pos_P] with ω ⟨hp0, hq0, hlim⟩ hZpos
  have hlim_u : Tendsto (fun n ↦ (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹) atTop
      (𝓝 ((Real.sqrt (pInf ω / qInf ω))⁻¹)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).inv₀
      (Real.sqrt_pos.mpr (div_pos hp0 hq0)).ne'
  obtain ⟨B, hB⟩ := hlim_u.bddAbove_range
  obtain ⟨M, hM⟩ := exists_nat_ge (max B 0)
  have hu_pos : ∀ n, 0 < (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹ :=
    fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hZpos n))
  have hlim_pos : 0 < (Real.sqrt (pInf ω / qInf ω))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (div_pos hp0 hq0))
  obtain ⟨N, hN⟩ :=
    (hlim_u.eventually (lt_mem_nhds (half_lt_self hlim_pos))).exists_forall_of_atTop
  let S : Finset ℝ := insert ((Real.sqrt (pInf ω / qInf ω))⁻¹ / 2)
    ((Finset.range N).image fun n ↦ (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS_ne, (Finset.lt_min'_iff S hS_ne).mpr fun x hx ↦ ?_, M, fun n ↦ ⟨?_, ?_⟩⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact half_pos hlim_pos
    · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩
      exact hu_pos j
  · by_cases hn : n < N
    · exact Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · exact (Finset.min'_le S _ (Finset.mem_insert_self _ _)).trans (hN n (not_lt.mp hn)).le
  · exact (hB ⟨n, rfl⟩).trans ((le_max_left B 0).trans hM)

private lemma ac_iSup_of_ae_not_tendsto_atTop {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hnot : ∀ᵐ ω ∂P, ¬ Tendsto (fun n ↦ filteredRnDeriv ℱ P Q n ω) atTop atTop) :
    P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le) := by
  let hmInf : (⨆ n, ℱ n) ≤ m₀ := iSup_le ℱ.le
  obtain ⟨hp_lim, hq_lim, hZ_rel⟩ := trimmed_rnDeriv_convergence hloc
  let _ : MeasurableSpace Ω := ⨆ n, ℱ n
  let PInf : Measure Ω := @Measure.trim Ω (⨆ n, ℱ n) m₀ P hmInf
  let QInf : Measure Ω := @Measure.trim Ω (⨆ n, ℱ n) m₀ Q hmInf
  let μInf : Measure Ω := PInf + QInf
  let ℱInf : @Filtration Ω ℕ _ (⨆ n, ℱ n) := ⟨ℱ.seq, ℱ.mono', le_iSup ℱ.seq⟩
  have hPInf : IsFiniteMeasure PInf := @isFiniteMeasure_trim Ω (⨆ n, ℱ n) m₀ P hmInf _
  have hQInf : IsFiniteMeasure QInf := @isFiniteMeasure_trim Ω (⨆ n, ℱ n) m₀ Q hmInf _
  have hPμ : PInf ≪ μInf := Measure.AbsolutelyContinuous.rfl.add_right QInf
  have hQμ : QInf ≪ μInf := Measure.AbsolutelyContinuous.rfl.add_right' PInf
  let pInf : Ω → ℝ := fun ω ↦ (PInf.rnDeriv μInf ω).toReal
  let qInf : Ω → ℝ := fun ω ↦ (QInf.rnDeriv μInf ω).toReal
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  have hp_pos : ∀ᵐ ω ∂PInf, 0 < pInf ω := by
    let sp : Set Ω := {ω | pInf ω = 0}
    have hsp : MeasurableSet sp :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv PInf μInf).ennreal_toReal measurable_const
    have h0 : PInf.real sp = 0 := by
      rw [← Measure.setIntegral_toReal_rnDeriv hPμ sp,
        setIntegral_congr_fun hsp (fun ω (hω : ω ∈ sp) ↦ hω), integral_zero]
    have hPsp : PInf sp = 0 :=
      (measureReal_eq_zero_iff (μ := PInf) (h := measure_ne_top PInf sp)).mp h0
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ le_antisymm (not_lt.mp hω) ENNReal.toReal_nonneg) hPsp
  have hq0_on_s : ∀ᵐ ω ∂μInf, ω ∈ s → qInf ω = 0 := by
    have h0 : ∫ ω in s, qInf ω ∂μInf = 0 := by
      rw [Measure.setIntegral_toReal_rnDeriv hQμ s, measureReal_def, hQs, ENNReal.toReal_zero]
    have hq_int : Integrable qInf μInf :=
      integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv QInf μInf).aemeasurable
        (Measure.lintegral_rnDeriv_lt_top QInf μInf).ne
    exact (ae_restrict_iff' hs).mp ((setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hq_int.integrableOn).mp h0)
  have hdiv_s : ∀ᵐ ω ∂PInf, ω ∈ s →
      Tendsto (fun n ↦ filteredRnDeriv ℱ P Q n ω) atTop atTop := by
    filter_upwards [hp_pos, hPμ hq0_on_s, hPμ hp_lim, hPμ hq_lim,
      ae_all_iff.mpr fun n ↦ hPμ (hZ_rel n)] with ω hp0 hqs hpl hql hrel hωs
    change Tendsto (fun n ↦ μInf[qInf | ℱInf n] ω) atTop (𝓝 (qInf ω)) at hql
    rw [hqs hωs] at hql
    refine tendsto_atTop.mpr fun B ↦ ?_
    let δ : ℝ := pInf ω / (2 * max B 1)
    have hδ : 0 < δ := div_pos hp0 (by positivity)
    filter_upwards [hpl.eventually (lt_mem_nhds (half_lt_self hp0)),
      hql.eventually (gt_mem_nhds hδ)] with n hpn hqn
    have hZn_pos : 0 ≤ filteredRnDeriv ℱ P Q n ω := filteredRnDeriv_nonneg ℱ P Q n ω
    have hrel_n : filteredRnDeriv ℱ P Q n ω * μInf[qInf | ℱInf n] ω = μInf[pInf | ℱInf n] ω :=
      hrel n
    have hpn' : pInf ω / 2 < μInf[pInf | ℱInf n] ω := hpn
    have hprod : filteredRnDeriv ℱ P Q n ω * δ ≥ pInf ω / 2 := by
      have h1 : filteredRnDeriv ℱ P Q n ω * μInf[qInf | ℱInf n] ω ≤
          filteredRnDeriv ℱ P Q n ω * δ :=
        mul_le_mul_of_nonneg_left hqn.le hZn_pos
      linarith
    have hB_le : δ * B ≤ pInf ω / 2 := by
      have hm : B ≤ max B 1 := le_max_left B 1
      have hm1 : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      calc δ * B ≤ δ * max B 1 := mul_le_mul_of_nonneg_left hm hδ.le
        _ = pInf ω / 2 := by
          dsimp only [δ]
          field_simp [hm1.ne']
    nlinarith
  let _ : MeasurableSpace Ω := m₀
  have hdiv_P : ∀ᵐ ω ∂P, ω ∈ s → Tendsto (fun n ↦ filteredRnDeriv ℱ P Q n ω) atTop atTop :=
    measure_eq_zero_of_trim_eq_zero hmInf hdiv_s
  have hnot_s : ∀ᵐ ω ∂P, ω ∉ s := by
    filter_upwards [hdiv_P, hnot] with ω h1 h2 hωs
    exact h2 (h1 hωs)
  have hPs : P s = 0 := by
    rw [ae_iff] at hnot_s
    exact measure_mono_null (fun _ h ↦ not_not.mpr h) hnot_s
  change P.trim hmInf s = 0
  rwa [trim_measurableSet_eq hmInf hs]

private lemma inv_sqrt_filteredRnDeriv_integrable_and_step {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) :
    (∀ n, Integrable (fun ω ↦ (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹) P) ∧
      ∀ k, P[fun ω ↦ (Real.sqrt (filteredRnDeriv ℱ P Q (k + 1) ω))⁻¹ | ℱ k] =ᵐ[P]
        fun ω ↦ (Real.sqrt (filteredRnDeriv ℱ P Q k ω))⁻¹ *
          (1 - predictableHellingerStep ℱ P Q k ω / 2) := by
  let _ : MeasurableSpace Ω := m₀
  let U : ℕ → Ω → ℝ := fun n ω ↦ (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹
  have hU_sm : ∀ n, StronglyMeasurable[ℱ n] (U n) := fun n ↦
    (stronglyMeasurable_filteredRnDeriv ℱ P Q n).measurable.sqrt.inv.stronglyMeasurable
  have hU_int : ∀ n, Integrable (U n) P := fun n ↦ by
    rw [← integrable_filteredRnDeriv_mul_iff (hloc n) (hU_sm n)]
    refine ((integrable_const (1 : ℝ)).add (integrable_filteredRnDeriv ℱ P Q n)).mono'
      (((stronglyMeasurable_filteredRnDeriv ℱ P Q n).mul (hU_sm n)).mono (ℱ.le n)
        |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have hZnn := filteredRnDeriv_nonneg ℱ P Q n ω
    have hmul : filteredRnDeriv ℱ P Q n ω * U n ω = Real.sqrt (filteredRnDeriv ℱ P Q n ω) := by
      dsimp only [U]
      by_cases hs : Real.sqrt (filteredRnDeriv ℱ P Q n ω) = 0
      · rw [(Real.sqrt_eq_zero hZnn).mp hs, zero_mul, Real.sqrt_zero]
      · nth_rw 1 [← Real.mul_self_sqrt hZnn]
        rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
    rw [hmul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (filteredRnDeriv ℱ P Q n ω) - 1), Real.sq_sqrt hZnn]
  refine ⟨hU_int, fun k ↦ ?_⟩
  let φ : Ω → ℝ := fun ω ↦ (Real.sqrt (likelihoodRatioStep ℱ P Q k ω))⁻¹
  have hU_prod : U (k + 1) =ᵐ[P] U k * φ := by
    filter_upwards [ae_pos_filteredRnDeriv (hloc k)] with ω hZk
    dsimp only [U, φ, Pi.mul_apply]
    rw [← mul_inv, ← Real.sqrt_mul (filteredRnDeriv_nonneg ℱ P Q k ω),
      likelihoodRatioStep_apply, mul_div_cancel₀ _ hZk.ne']
  have hφ_int : Integrable φ P := by
    have hφ_sm : StronglyMeasurable[ℱ (k + 1)] φ :=
      (stronglyMeasurable_likelihoodRatioStep ℱ P Q k).measurable.sqrt.inv.stronglyMeasurable
    rw [← integrable_filteredRnDeriv_mul_iff (hloc (k + 1)) hφ_sm]
    refine ((integrable_filteredRnDeriv ℱ P Q k).add
      (integrable_filteredRnDeriv ℱ P Q (k + 1))).mono'
      (((stronglyMeasurable_filteredRnDeriv ℱ P Q (k + 1)).mul hφ_sm).mono (ℱ.le (k + 1))
        |>.aestronglyMeasurable) ?_
    filter_upwards [filteredRnDeriv_mul_likelihoodRatioStep_ae_eq hloc k] with ω hω
    have hnn0 := filteredRnDeriv_nonneg ℱ P Q k ω
    have hnn1 := filteredRnDeriv_nonneg ℱ P Q (k + 1) ω
    have hnnα := likelihoodRatioStep_nonneg ℱ P Q k ω
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 (inv_nonneg.mpr (Real.sqrt_nonneg _))),
      Pi.add_apply]
    have hprod_eq : filteredRnDeriv ℱ P Q (k + 1) ω * φ ω =
        filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω) := by
      dsimp only [φ]
      rw [← hω, mul_assoc]
      congr 1
      by_cases hs : Real.sqrt (likelihoodRatioStep ℱ P Q k ω) = 0
      · rw [(Real.sqrt_eq_zero hnnα).mp hs, zero_mul, Real.sqrt_zero]
      · nth_rw 1 [← Real.mul_self_sqrt hnnα]
        rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]
    rw [hprod_eq]
    have hsq_eq : (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2 =
        filteredRnDeriv ℱ P Q k ω * filteredRnDeriv ℱ P Q (k + 1) ω := by
      calc (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2
        _ = filteredRnDeriv ℱ P Q k ω *
            (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω) ^ 2) := by ring
        _ = filteredRnDeriv ℱ P Q k ω * filteredRnDeriv ℱ P Q (k + 1) ω := by
            rw [Real.sq_sqrt hnnα, hω]
    have hsq : (filteredRnDeriv ℱ P Q k ω * Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2 ≤
        (filteredRnDeriv ℱ P Q k ω + filteredRnDeriv ℱ P Q (k + 1) ω) ^ 2 := by
      rw [hsq_eq]
      nlinarith [sq_nonneg (filteredRnDeriv ℱ P Q k ω - filteredRnDeriv ℱ P Q (k + 1) ω)]
    exact le_of_sq_le_sq hsq (add_nonneg hnn0 hnn1)
  have hpull := condExp_mul_of_stronglyMeasurable_left (hU_sm k)
    ((hU_int (k + 1)).congr hU_prod) hφ_int
  filter_upwards [condExp_congr_ae hU_prod, hpull,
    predictableHellingerStep_ae_eq_two_mul_one_sub_inv_sqrt hloc k] with ω e1 e2 e3
  rw [e1, e2, Pi.mul_apply, e3]
  ring

private lemma ae_summable_of_ac_iSup {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hac : P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le)) :
    ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ predictableHellingerStep ℱ P Q k ω := by
  let _ : MeasurableSpace Ω := m₀
  let U : ℕ → Ω → ℝ := fun n ω ↦ (Real.sqrt (filteredRnDeriv ℱ P Q n ω))⁻¹
  have hU_sm : ∀ n, StronglyMeasurable[ℱ n] (U n) := fun n ↦
    (stronglyMeasurable_filteredRnDeriv ℱ P Q n).measurable.sqrt.inv.stronglyMeasurable
  have hU_nn : ∀ n ω, 0 ≤ U n ω := fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨hU_int, hU_step⟩ := inv_sqrt_filteredRnDeriv_integrable_and_step hloc
  have hM_fin : ∀ M : ℕ, ∀ᵐ ω ∂P, (∀ j, U j ω ≤ M) →
      (∑' k : ℕ, ENNReal.ofReal (U k ω * predictableHellingerStep ℱ P Q k ω)) < ∞ := fun M ↦ by
    let E : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range (k + 1), {ω | U j ω ≤ M}
    have hE_m : ∀ k, MeasurableSet[ℱ k] (E k) := fun k ↦
      Finset.measurableSet_biInter _ fun j hj ↦
        measurableSet_le ((hU_sm j).mono (ℱ.mono (Finset.mem_range_succ_iff.mp hj))).measurable
          measurable_const
    have hE_anti : ∀ k, E (k + 1) ⊆ E k := fun k ω hω ↦ by
      simp only [E, Set.mem_iInter] at hω ⊢
      exact fun j hj ↦ hω j (Finset.range_mono (Nat.le_succ (k + 1)) hj)
    have hUd_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ U k ω * predictableHellingerStep ℱ P Q k ω := fun k ↦ by
      filter_upwards [predictableHellingerStep_ae_nonneg_left (hloc k)] with ω hd
      exact mul_nonneg (hU_nn k ω) hd
    have hUd_int : ∀ k, Integrable (fun ω ↦ U k ω * predictableHellingerStep ℱ P Q k ω) P :=
      fun k ↦ by
        have hlin : (fun ω ↦ U k ω * predictableHellingerStep ℱ P Q k ω) =ᵐ[P]
            fun ω ↦ 2 * (U k ω - P[U (k + 1) | ℱ k] ω) := by
          filter_upwards [hU_step k] with ω hω
          linarith
        exact (((hU_int k).sub integrable_condExp).const_mul 2).congr hlin.symm
    have hstep_int : ∀ k, (1 / 2 : ℝ) *
        ∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P ≤
          (∫ ω in E k, U k ω ∂P) - ∫ ω in E (k + 1), U (k + 1) ω ∂P := fun k ↦ by
      have hmono : ∫ ω in E (k + 1), U (k + 1) ω ∂P ≤ ∫ ω in E k, U (k + 1) ω ∂P :=
        setIntegral_mono_set (hU_int (k + 1)).integrableOn
          (ae_of_all _ fun ω ↦ hU_nn (k + 1) ω) (ae_of_all _ (hE_anti k))
      have hce : ∫ ω in E k, U (k + 1) ω ∂P =
          (∫ ω in E k, U k ω ∂P) -
            (1 / 2 : ℝ) * ∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P := by
        rw [← setIntegral_condExp (ℱ.le k) (hU_int (k + 1)) (hE_m k),
          integral_congr_ae (ae_restrict_of_ae (hU_step k))]
        have heq : (fun ω ↦ U k ω * (1 - predictableHellingerStep ℱ P Q k ω / 2)) =
            fun ω ↦ U k ω - (1 / 2 : ℝ) * (U k ω * predictableHellingerStep ℱ P Q k ω) := by
          ext ω; ring
        rw [heq, integral_sub (hU_int k).integrableOn ((hUd_int k).const_mul (1 / 2)).integrableOn,
          integral_const_mul]
      linarith
    let EInf : Set Ω := {ω | ∀ j, U j ω ≤ M}
    have hEInf_m : MeasurableSet EInf := by
      have : EInf = ⋂ j : ℕ, {ω | U j ω ≤ M} := by ext ω; simp [EInf]
      rw [this]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le ((hU_sm j).mono (ℱ.le j)).measurable measurable_const
    have hEInf_sub : ∀ k, EInf ⊆ E k := fun k ω hω ↦ by
      simp only [E, Set.mem_iInter]
      exact fun j _ ↦ hω j
    have htsum_le : ∫⁻ ω in EInf,
        (∑' k : ℕ, ENNReal.ofReal (U k ω * predictableHellingerStep ℱ P Q k ω)) ∂P ≤
          ENNReal.ofReal (2 * M) := by
      rw [lintegral_tsum
        (f := fun k ω ↦ ENNReal.ofReal (U k ω * predictableHellingerStep ℱ P Q k ω))
        fun k ↦ ((((hU_sm k).mul (stronglyMeasurable_predictableHellingerStep ℱ P Q k)).mono
          (ℱ.le k)).measurable.ennreal_ofReal).aemeasurable,
        ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ ?_
      have hterm_le : ∀ k, ∫⁻ ω in EInf,
          ENNReal.ofReal (U k ω * predictableHellingerStep ℱ P Q k ω) ∂P ≤
            ENNReal.ofReal (∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P) :=
        fun k ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hUd_int k).integrableOn
            (ae_restrict_of_ae (hUd_nn k))]
          exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set (hUd_int k).integrableOn
            (ae_restrict_of_ae (hUd_nn k)) (ae_of_all _ (hEInf_sub k)))
      have htele : ∑ k ∈ Finset.range N,
          ∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P ≤ 2 * M := by
        have hsum_step : ∑ k ∈ Finset.range N,
            ((1 / 2 : ℝ) * ∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P) ≤
              (∫ ω in E 0, U 0 ω ∂P) - ∫ ω in E N, U N ω ∂P := by
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            linarith [hstep_int n]
        rw [← Finset.mul_sum] at hsum_step
        have hE0_le : ∫ ω in E 0, U 0 ω ∂P ≤ M := by
          have h1 : ∫ ω in E 0, U 0 ω ∂P ≤ ∫ _ in E 0, (M : ℝ) ∂P :=
            setIntegral_mono_on (hU_int 0).integrableOn integrableOn_const (ℱ.le 0 _ (hE_m 0))
              fun ω hω ↦ by
                simp only [E, Set.mem_iInter] at hω
                exact hω 0 (Finset.mem_range.mpr Nat.zero_lt_one)
          have h2 : ∫ _ in E 0, (M : ℝ) ∂P = P.real (E 0) * M := by
            rw [setIntegral_const, smul_eq_mul]
          have h3 : P.real (E 0) ≤ 1 := by
            simpa [measureReal_def] using
              ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := E 0))
          nlinarith
        have hEN_nn : 0 ≤ ∫ ω in E N, U N ω ∂P :=
          setIntegral_nonneg (ℱ.le N _ (hE_m N)) fun ω _ ↦ hU_nn N ω
        linarith
      calc ∑ k ∈ Finset.range N,
            ∫⁻ ω in EInf, ENNReal.ofReal (U k ω * predictableHellingerStep ℱ P Q k ω) ∂P
        _ ≤ ∑ k ∈ Finset.range N,
            ENNReal.ofReal (∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ENNReal.ofReal (∑ k ∈ Finset.range N,
            ∫ ω in E k, U k ω * predictableHellingerStep ℱ P Q k ω ∂P) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            integral_nonneg_of_ae (ae_restrict_of_ae (hUd_nn k))]
        _ ≤ ENNReal.ofReal (2 * M) := ENNReal.ofReal_le_ofReal htele
    have hae_fin : ∀ᵐ ω ∂P.restrict EInf,
        (∑' k : ℕ, ENNReal.ofReal (U k ω * predictableHellingerStep ℱ P Q k ω)) < ∞ :=
      ae_lt_top (Measurable.tsum fun k ↦
        (((hU_sm k).mul (stronglyMeasurable_predictableHellingerStep ℱ P Q k)).mono (ℱ.le k))
          |>.measurable.ennreal_ofReal)
        (htsum_le.trans_lt ENNReal.ofReal_lt_top).ne
    exact (ae_restrict_iff' hEInf_m).mp hae_fin
  filter_upwards [ae_bdd_inv_sqrt_of_ac_iSup hloc hac, ae_all_iff.mpr hM_fin,
    ae_all_iff.mpr fun k ↦ predictableHellingerStep_ae_nonneg_left (hloc k)]
    with ω ⟨c, hc_pos, M, hM⟩ hfin hd_nn
  have hfin_M := hfin M (fun j ↦ (hM j).2)
  have hsum_Ud : Summable fun k : ℕ ↦ U k ω * predictableHellingerStep ℱ P Q k ω :=
    (ENNReal.summable_toReal hfin_M.ne).congr fun k ↦
      ENNReal.toReal_ofReal (mul_nonneg (hU_nn k ω) (hd_nn k))
  have hsum_cd : Summable fun k : ℕ ↦ c * predictableHellingerStep ℱ P Q k ω :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hc_pos.le (hd_nn k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hM k).1 (hd_nn k)) hsum_Ud
  simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_cd.mul_left c⁻¹

private lemma psi_algebraic_estimates {x : ℝ} (hx : 0 ≤ x) :
    |(x - 1) / (x + 1)| ≤ 1 ∧
      (x - 1) / 2 ≤ x * ((x - 1) / (x + 1)) ∧
      x * ((x - 1) / (x + 1)) - (x - 1) / 2 ≤ (1 - Real.sqrt x) ^ 2 ∧
      x * ((x - 1) / (x + 1)) ^ 2 ≤ 2 * (1 - Real.sqrt x) ^ 2 ∧
      (x ∉ Set.Icc (1 / 4 : ℝ) 4 → x ≤ 4 * (1 - Real.sqrt x) ^ 2) := by
  let s : ℝ := Real.sqrt x
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg x
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx
  have hx1_pos : 0 < x + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hx1_pos, div_le_one hx1_pos, abs_le]
    constructor <;> linarith
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2), mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ hx1_pos]
    nlinarith [sq_nonneg (x - 1)]
  · have hident : ((1 - s) ^ 2 - (x * ((x - 1) / (x + 1)) - (x - 1) / 2)) * (2 * (x + 1)) =
        (s - 1) ^ 4 := by
      rw [← hs_sq]; field_simp [hx1_pos.ne']; ring
    have hnn : 0 ≤ ((1 - s) ^ 2 - (x * ((x - 1) / (x + 1)) - (x - 1) / 2)) * (2 * (x + 1)) := by
      rw [hident]; positivity
    have hsub := nonneg_of_mul_nonneg_left hnn (by positivity : 0 < 2 * (x + 1))
    linarith
  · have hident : (2 * (1 - s) ^ 2 - x * ((x - 1) / (x + 1)) ^ 2) * (x + 1) ^ 2 =
        (1 - s) ^ 2 * (s ^ 2 * (s - 1) ^ 2 + 2 * s ^ 2 + 2) := by
      rw [← hs_sq]; field_simp [hx1_pos.ne']; ring
    have hnn : 0 ≤ (2 * (1 - s) ^ 2 - x * ((x - 1) / (x + 1)) ^ 2) * (x + 1) ^ 2 := by
      rw [hident]; positivity
    have hsub := nonneg_of_mul_nonneg_left hnn (by positivity : 0 < (x + 1) ^ 2)
    linarith
  · intro hout
    have hfact : 4 * (1 - s) ^ 2 - x = (3 * s - 2) * (s - 2) := by rw [← hs_sq]; ring
    by_cases hlt : x < 1 / 4
    · have hs_lt : s < 1 / 2 := by nlinarith
      nlinarith
    · have hgt : 4 < x := lt_of_not_ge fun hle ↦ hout ⟨not_lt.mp hlt, hle⟩
      have hs_gt : 2 < s := by nlinarith
      nlinarith

private lemma abs_log_sub_two_psi_le {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 4) :
    |Real.log x - 2 * ((x - 1) / (x + 1))| ≤ 16 * ((x - 1) / (x + 1)) ^ 2 := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hx_nn : 0 ≤ x := by linarith
  let s : ℝ := Real.sqrt x
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg x
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx_nn
  have hs_lo : 1 / 2 ≤ s := by nlinarith
  have hs_hi : s ≤ 2 := by nlinarith
  have hs_pos : 0 < s := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hlog_eq : Real.log x = 2 * Real.log s := by
    rw [← hs_sq, Real.log_pow, Nat.cast_ofNat]
  have hup_log : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
  have hlo_log : (s - 1) / s ≤ Real.log s := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
    rw [Real.log_inv] at hinv
    have : 1 - s⁻¹ = (s - 1) / s := by field_simp [hs_pos.ne']
    linarith
  have hpsi_lb : (s - 1) ^ 2 ≤ 4 * ((x - 1) / (x + 1)) ^ 2 := by
    have h2 : x + 1 ≤ 2 * (s + 1) := by
      have : 2 * (s + 1) - (s ^ 2 + 1) = 2 - (s - 1) ^ 2 := by ring
      nlinarith
    have h3 : 0 ≤ 4 * (s + 1) ^ 2 - (x + 1) ^ 2 := by nlinarith
    have hident : (4 * ((x - 1) / (x + 1)) ^ 2 - (s - 1) ^ 2) * (x + 1) ^ 2 =
        (s - 1) ^ 2 * (4 * (s + 1) ^ 2 - (x + 1) ^ 2) := by
      rw [← hs_sq]; field_simp [hx1_pos.ne']; ring
    have hnn : 0 ≤ (4 * ((x - 1) / (x + 1)) ^ 2 - (s - 1) ^ 2) * (x + 1) ^ 2 := by
      rw [hident]; exact mul_nonneg (sq_nonneg _) h3
    have hsub := nonneg_of_mul_nonneg_left hnn (by positivity : 0 < (x + 1) ^ 2)
    linarith
  rw [abs_le]
  constructor
  · have hdiff : 2 * ((x - 1) / (x + 1)) - 2 * ((s - 1) / s) =
        2 * (s - 1) ^ 2 / (s * (x + 1)) := by
      rw [← hs_sq]; field_simp [hs_pos.ne', hx1_pos.ne']; ring
    have hden : (1 / 2 : ℝ) ≤ s * (x + 1) := by nlinarith
    have hquot : 2 * (s - 1) ^ 2 / (s * (x + 1)) ≤ 4 * (s - 1) ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < s * (x + 1))]
      nlinarith [sq_nonneg (s - 1)]
    linarith
  · have hdiff : 2 * (s - 1) - 2 * ((x - 1) / (x + 1)) =
        2 * s * (s - 1) ^ 2 / (x + 1) := by
      rw [← hs_sq]; field_simp [hx1_pos.ne']; ring
    have hquot : 2 * s * (s - 1) ^ 2 / (x + 1) ≤ 4 * (s - 1) ^ 2 := by
      rw [div_le_iff₀ hx1_pos]
      nlinarith [sq_nonneg (s - 1)]
    linarith

private lemma integrable_one_sub_sqrt_likelihoodRatioStep_sq {ℱ : Filtration ℕ m₀}
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) (k : ℕ) :
    Integrable (fun ω ↦ (1 - Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2) Q := by
  let _ : MeasurableSpace Ω := m₀
  have hsm : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ (1 - Real.sqrt (likelihoodRatioStep ℱ P Q k ω)) ^ 2) :=
    (stronglyMeasurable_const.sub
      (stronglyMeasurable_likelihoodRatioStep ℱ P Q k).measurable.sqrt.stronglyMeasurable).pow 2
  refine ((integrable_const (1 : ℝ)).add (integrable_likelihoodRatioStep hloc k)).mono'
    (hsm.mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [Real.sqrt_nonneg (likelihoodRatioStep ℱ P Q k ω),
    Real.sq_sqrt (likelihoodRatioStep_nonneg ℱ P Q k ω)]

private lemma ae_drift_and_summable_sq_psi {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hsum : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ predictableHellingerStep ℱ P Q k ω) :
    let Y : ℕ → Ω → ℝ := fun k ω ↦
      (likelihoodRatioStep ℱ P Q k ω - 1) / (likelihoodRatioStep ℱ P Q k ω + 1)
    (∀ k, ∀ᵐ ω ∂P, 0 ≤ P[Y k | ℱ k] ω ∧ P[Y k | ℱ k] ω ≤ predictableHellingerStep ℱ P Q k ω) ∧
      (∀ᵐ ω ∂P, Summable fun k : ℕ ↦ (Y k ω) ^ 2) := by
  intro Y
  let _ : MeasurableSpace Ω := m₀
  have hY_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k ↦
    ((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).sub stronglyMeasurable_const).div
      ((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).add stronglyMeasurable_const)
  have hY_abs : ∀ k ω, |Y k ω| ≤ 1 := fun k ω ↦
    (psi_algebraic_estimates (likelihoodRatioStep_nonneg ℱ P Q k ω)).1
  have hY_intP : ∀ k, Integrable (Y k) P := fun k ↦
    Integrable.of_bound ((hY_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_abs k ω)
  have hY_drift : ∀ k, ∀ᵐ ω ∂P,
      0 ≤ P[Y k | ℱ k] ω ∧ P[Y k | ℱ k] ω ≤ predictableHellingerStep ℱ P Q k ω := fun k ↦ by
    have hYα_int : Integrable (fun ω ↦ Y k ω * likelihoodRatioStep ℱ P Q k ω) Q :=
      (integrable_likelihoodRatioStep hloc k).bdd_mul (c := 1)
        ((hY_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_abs k ω)
    have hbayes := condExp_mul_likelihoodRatioStep_ae_eq hloc (hY_sm k) (hY_intP k) hYα_int
    have hhalf_int : Integrable (fun ω ↦ (likelihoodRatioStep ℱ P Q k ω - 1) / 2) Q :=
      ((integrable_likelihoodRatioStep hloc k).sub (integrable_const 1)).div_const 2
    have hhalf_zero : Q[fun ω ↦ (likelihoodRatioStep ℱ P Q k ω - 1) / 2 | ℱ k] =ᵐ[P] 0 := by
      have h1 : Q[fun ω ↦ (1 / 2 : ℝ) • (likelihoodRatioStep ℱ P Q k ω - 1) | ℱ k] =ᵐ[Q]
          (1 / 2 : ℝ) • (Q[likelihoodRatioStep ℱ P Q k | ℱ k] - Q[fun _ ↦ (1 : ℝ) | ℱ k]) := by
        refine (condExp_smul (μ := Q) (1 / 2 : ℝ)
          (f := fun ω ↦ likelihoodRatioStep ℱ P Q k ω - 1) (ℱ k)).trans ?_
        filter_upwards [condExp_sub (integrable_likelihoodRatioStep hloc k)
          (integrable_const 1) (ℱ k)] with ω hsub
        change Q[fun ω ↦ likelihoodRatioStep ℱ P Q k ω - 1 | ℱ k] ω =
          Q[likelihoodRatioStep ℱ P Q k | ℱ k] ω - Q[fun _ ↦ (1 : ℝ) | ℱ k] ω at hsub
        simp only [Pi.smul_apply, Pi.sub_apply]
        rw [hsub]
      have h1P := ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
        (measurableSet_eq_fun stronglyMeasurable_condExp.measurable
          ((stronglyMeasurable_condExp.sub stronglyMeasurable_condExp).const_smul (1 / 2 : ℝ)
            |>.measurable)) h1
      have heq_fn : (fun ω ↦ (likelihoodRatioStep ℱ P Q k ω - 1) / 2) =
          fun ω ↦ (1 / 2 : ℝ) • (likelihoodRatioStep ℱ P Q k ω - 1) := by
        ext ω; simp only [smul_eq_mul]; ring
      rw [heq_fn]
      filter_upwards [h1P, condExp_likelihoodRatioStep_ae_eq_one hloc k] with ω e1 e2
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul] at e1 e2 ⊢
      rw [e1, e2, condExp_const (ℱ.le k)]
      ring
    have hlo_Q : Q[fun ω ↦ (likelihoodRatioStep ℱ P Q k ω - 1) / 2 | ℱ k] ≤ᵐ[Q]
        Q[fun ω ↦ Y k ω * likelihoodRatioStep ℱ P Q k ω | ℱ k] :=
      condExp_mono hhalf_int hYα_int (ae_of_all _ fun ω ↦ by
        have h := (psi_algebraic_estimates (likelihoodRatioStep_nonneg ℱ P Q k ω)).2.1
        dsimp only [Y]; linarith)
    have hhi_Q : Q[fun ω ↦ Y k ω * likelihoodRatioStep ℱ P Q k ω -
        (likelihoodRatioStep ℱ P Q k ω - 1) / 2 | ℱ k] ≤ᵐ[Q] predictableHellingerStep ℱ P Q k := by
      rw [predictableHellingerStep_def]
      exact condExp_mono (hYα_int.sub hhalf_int)
        (integrable_one_sub_sqrt_likelihoodRatioStep_sq hloc k) (ae_of_all _ fun ω ↦ by
          have h := (psi_algebraic_estimates (likelihoodRatioStep_nonneg ℱ P Q k ω)).2.2.1
          dsimp only [Y]; linarith)
    have hsub_Q := condExp_sub hYα_int hhalf_int (ℱ k)
    have hlo_P := ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_le stronglyMeasurable_condExp.measurable
        stronglyMeasurable_condExp.measurable) hlo_Q
    have hhi_P := ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_le stronglyMeasurable_condExp.measurable
        (stronglyMeasurable_predictableHellingerStep ℱ P Q k).measurable) hhi_Q
    have hsub_P := ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_eq_fun stronglyMeasurable_condExp.measurable
        (stronglyMeasurable_condExp.sub stronglyMeasurable_condExp).measurable) hsub_Q
    filter_upwards [hbayes, hhalf_zero, hlo_P, hhi_P, hsub_P] with ω eb ez elo ehi esub
    change Q[fun ω ↦ Y k ω * likelihoodRatioStep ℱ P Q k ω -
        (likelihoodRatioStep ℱ P Q k ω - 1) / 2 | ℱ k] ω =
      Q[fun ω ↦ Y k ω * likelihoodRatioStep ℱ P Q k ω | ℱ k] ω -
        Q[fun ω ↦ (likelihoodRatioStep ℱ P Q k ω - 1) / 2 | ℱ k] ω at esub
    simp only [Pi.zero_apply] at ez
    exact ⟨by linarith, by linarith⟩
  have hY2_ce : ∀ k, ∀ᵐ ω ∂P,
      P[fun ω' ↦ (Y k ω') ^ 2 | ℱ k] ω ≤ 2 * predictableHellingerStep ℱ P Q k ω := fun k ↦ by
    have hY2_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ (Y k ω) ^ 2) := (hY_sm k).pow 2
    have hY2_bdd : ∀ ω, (Y k ω) ^ 2 ≤ 1 := fun ω ↦ by
      nlinarith [hY_abs k ω, abs_nonneg (Y k ω), sq_abs (Y k ω)]
    have hY2_intP : Integrable (fun ω ↦ (Y k ω) ^ 2) P :=
      Integrable.of_bound (hY2_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hY2_bdd ω)
    have hY2α_int : Integrable (fun ω ↦ (Y k ω) ^ 2 * likelihoodRatioStep ℱ P Q k ω) Q :=
      (integrable_likelihoodRatioStep hloc k).bdd_mul (c := 1)
        (hY2_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hY2_bdd ω)
    have hbayes := condExp_mul_likelihoodRatioStep_ae_eq hloc hY2_sm hY2_intP hY2α_int
    have hle_Q : Q[fun ω ↦ (Y k ω) ^ 2 * likelihoodRatioStep ℱ P Q k ω | ℱ k] ≤ᵐ[Q]
        (2 : ℝ) • predictableHellingerStep ℱ P Q k := by
      rw [predictableHellingerStep_def]
      refine (condExp_mono hY2α_int
        ((integrable_one_sub_sqrt_likelihoodRatioStep_sq hloc k).smul (2 : ℝ))
        (ae_of_all _ fun ω ↦ ?_)).trans_eq (condExp_smul (μ := Q) (2 : ℝ) _ (ℱ k))
      have h := (psi_algebraic_estimates (likelihoodRatioStep_nonneg ℱ P Q k ω)).2.2.2.1
      dsimp only [Y, Pi.smul_apply, smul_eq_mul]
      linarith
    have hle_P := ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_le stronglyMeasurable_condExp.measurable
        ((stronglyMeasurable_predictableHellingerStep ℱ P Q k).const_smul (2 : ℝ)).measurable)
      hle_Q
    filter_upwards [hbayes, hle_P] with ω eb el
    dsimp only [Pi.smul_apply, smul_eq_mul] at el
    linarith
  let S2 : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, (Y k ω) ^ 2
  have hS2_ad : StronglyAdapted ℱ S2 := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      ((hY_sm k).pow 2).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hS2_int : ∀ n, Integrable (S2 n) P := fun n ↦
    Integrable.of_bound ((hS2_ad n).mono (ℱ.le n)).aestronglyMeasurable n
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ k ∈ Finset.range n, (Y k ω) ^ 2
          _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              nlinarith [hY_abs k ω, abs_nonneg (Y k ω), sq_abs (Y k ω)]
          _ = n := by simp)
  have hS2_mono : ∀ᵐ ω ∂P, ∀ n, S2 n ω ≤ S2 (n + 1) ω :=
    ae_of_all _ fun ω n ↦ by
      simp only [S2, Finset.sum_range_succ]
      linarith [sq_nonneg (Y n ω)]
  have hS2_bdd : ∀ᵐ ω ∂P, ∀ n, |S2 (n + 1) ω - S2 n ω| ≤ (1 : ℝ≥0) :=
    ae_of_all _ fun ω n ↦ by
      simp only [S2, Finset.sum_range_succ, add_sub_cancel_left,
        abs_of_nonneg (sq_nonneg (Y n ω)), NNReal.coe_one]
      nlinarith [hY_abs n ω, abs_nonneg (Y n ω), sq_abs (Y n ω)]
  have hS2_pred : ∀ n, S2 (n + 1) - S2 n = fun ω ↦ (Y n ω) ^ 2 := fun n ↦ by
    ext ω; simp only [S2, Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨hY_drift, ?_⟩
  filter_upwards [tendsto_sum_indicator_atTop_iff hS2_mono hS2_ad hS2_int hS2_bdd,
    ae_all_iff.mpr hY2_ce, hsum,
    ae_all_iff.mpr fun k ↦ predictableHellingerStep_ae_nonneg_left (hloc k)]
    with ω hiff hce hsum_ω hd_nn
  by_contra hnsum
  have hdiv_S2 : Tendsto (fun n ↦ S2 n ω) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ sq_nonneg (Y k ω)) |>.mp hnsum
  have hdiv_pred := hiff.mp hdiv_S2
  have hpred_bdd : ∀ n, predictablePart S2 ℱ P n ω ≤
      2 * ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω := fun n ↦ by
    simp only [predictablePart, Finset.sum_apply, hS2_pred]
    calc ∑ k ∈ Finset.range n, P[fun ω' ↦ (Y k ω') ^ 2 | ℱ k] ω
      _ ≤ ∑ k ∈ Finset.range n, 2 * predictableHellingerStep ℱ P Q k ω :=
        Finset.sum_le_sum fun k _ ↦ hce k
      _ = 2 * ∑ k ∈ Finset.range n, predictableHellingerStep ℱ P Q k ω :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω :=
        mul_le_mul_of_nonneg_left (hsum_ω.sum_le_tsum (Finset.range n) fun k _ ↦ hd_nn k)
          zero_le_two
  exact not_bddAbove_of_tendsto_atTop hdiv_pred ⟨_, Set.forall_mem_range.mpr hpred_bdd⟩

private lemma ae_eventually_mem_Icc_likelihoodRatioStep {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hsum : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ predictableHellingerStep ℱ P Q k ω) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, likelihoodRatioStep ℱ P Q k ω ∈ Set.Icc (1 / 4 : ℝ) 4 := by
  let _ : MeasurableSpace Ω := m₀
  let sOut : ℕ → Set Ω := fun n ↦
    match n with
    | 0 => ∅
    | k + 1 => {ω | likelihoodRatioStep ℱ P Q k ω ∉ Set.Icc (1 / 4 : ℝ) 4}
  have hsOut_m : ∀ n, MeasurableSet[ℱ n] (sOut n) := fun n ↦ by
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ k =>
      exact ((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).measurable
        measurableSet_Icc).compl
  have hsOut_ce : ∀ k, ∀ᵐ ω ∂P,
      P[(sOut (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω ≤
        4 * predictableHellingerStep ℱ P Q k ω := fun k ↦ by
    let φ : Ω → ℝ := (sOut (k + 1)).indicator 1
    have hφ_sm : StronglyMeasurable[ℱ (k + 1)] φ :=
      stronglyMeasurable_const.indicator (hsOut_m (k + 1))
    have hφ_intP : Integrable φ P :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hsOut_m (k + 1)))
    have hφα_int : Integrable (fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω) Q :=
      (integrable_likelihoodRatioStep hloc k).bdd_mul (c := 1)
        (hφ_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by dsimp only [φ]; by_cases h : ω ∈ sOut (k + 1) <;> simp [h])
    have hbayes := condExp_mul_likelihoodRatioStep_ae_eq hloc hφ_sm hφ_intP hφα_int
    have hle_Q : Q[fun ω ↦ φ ω * likelihoodRatioStep ℱ P Q k ω | ℱ k] ≤ᵐ[Q]
        (4 : ℝ) • predictableHellingerStep ℱ P Q k := by
      rw [predictableHellingerStep_def]
      refine (condExp_mono hφα_int
        ((integrable_one_sub_sqrt_likelihoodRatioStep_sq hloc k).smul (4 : ℝ))
        (ae_of_all _ fun ω ↦ ?_)).trans_eq (condExp_smul (μ := Q) (4 : ℝ) _ (ℱ k))
      dsimp only [φ, Pi.smul_apply, smul_eq_mul]
      by_cases hmem : ω ∈ sOut (k + 1)
      · rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
        exact (psi_algebraic_estimates (likelihoodRatioStep_nonneg ℱ P Q k ω)).2.2.2.2 hmem
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        positivity
    have hle_P := ae_of_ae_of_trim_ac (ℱ.le k) (hloc k)
      (measurableSet_le stronglyMeasurable_condExp.measurable
        ((stronglyMeasurable_predictableHellingerStep ℱ P Q k).const_smul (4 : ℝ)).measurable)
      hle_Q
    filter_upwards [hbayes, hle_P] with ω eb el
    dsimp only [Pi.smul_apply, smul_eq_mul] at el
    linarith
  filter_upwards [ae_mem_limsup_atTop_iff P hsOut_m, ae_all_iff.mpr hsOut_ce, hsum,
    ae_all_iff.mpr fun k ↦ predictableHellingerStep_ae_nonneg_left (hloc k)]
    with ω hbc hce hsum_ω hd_nn
  have hnot_lim : ω ∉ limsup sOut atTop := by
    intro hmem
    have hdiv := hbc.mp hmem
    have hbdd : ∀ n, (∑ k ∈ Finset.range n,
        P[(sOut (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω) ≤
          4 * ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω := fun n ↦ by
      calc ∑ k ∈ Finset.range n, P[(sOut (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω
        _ ≤ ∑ k ∈ Finset.range n, 4 * predictableHellingerStep ℱ P Q k ω :=
          Finset.sum_le_sum fun k _ ↦ hce k
        _ = 4 * ∑ k ∈ Finset.range n, predictableHellingerStep ℱ P Q k ω :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω :=
          mul_le_mul_of_nonneg_left (hsum_ω.sum_le_tsum (Finset.range n) fun k _ ↦ hd_nn k)
            (by positivity)
    exact not_bddAbove_of_tendsto_atTop hdiv ⟨_, Set.forall_mem_range.mpr hbdd⟩
  rw [limsup_eq_iInf_iSup_of_nat] at hnot_lim
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall,
    not_exists] at hnot_lim
  obtain ⟨N, hN⟩ := hnot_lim
  rw [Filter.eventually_atTop]
  exact ⟨N, fun k hk ↦ not_not.mp (hN (k + 1) (by omega))⟩

private lemma ac_iSup_of_ae_summable {ℱ : Filtration ℕ m₀} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hsum : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ predictableHellingerStep ℱ P Q k ω) :
    P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le) := by
  let _ : MeasurableSpace Ω := m₀
  let Y : ℕ → Ω → ℝ := fun k ω ↦
    (likelihoodRatioStep ℱ P Q k ω - 1) / (likelihoodRatioStep ℱ P Q k ω + 1)
  have hY_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k ↦
    ((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).sub stronglyMeasurable_const).div
      ((stronglyMeasurable_likelihoodRatioStep ℱ P Q k).add stronglyMeasurable_const)
  have hY_abs : ∀ k ω, |Y k ω| ≤ 1 := fun k ω ↦
    (psi_algebraic_estimates (likelihoodRatioStep_nonneg ℱ P Q k ω)).1
  obtain ⟨hY_drift, hY2_sum⟩ := ae_drift_and_summable_sq_psi hloc hsum
  have hα_Icc := ae_eventually_mem_Icc_likelihoodRatioStep hloc hsum
  let F : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω
  have hF_ad : StronglyAdapted ℱ F := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hY_sm k).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hF_int : ∀ n, Integrable (F n) P := fun n ↦
    Integrable.of_bound ((hF_ad n).mono (ℱ.le n)).aestronglyMeasurable n
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ k ∈ Finset.range n, Y k ω|
          _ ≤ ∑ k ∈ Finset.range n, |Y k ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hY_abs k ω
          _ = n := by simp)
  have hF_diff_norm : ∀ᵐ ω ∂P, ∀ n, ‖F (n + 1) ω - F n ω‖ ≤ (1 : ℝ≥0) :=
    ae_of_all _ fun ω n ↦ by
      simp only [F, Finset.sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs, NNReal.coe_one]
      exact hY_abs n ω
  have hM_bdd_raw := martingalePart_bdd_difference (μ := P) ℱ hF_diff_norm
  have hM_bdd : ∀ᵐ ω ∂P, ∀ n, |martingalePart F ℱ P (n + 1) ω -
      martingalePart F ℱ P n ω| ≤ (2 : ℝ≥0) := by
    filter_upwards [hM_bdd_raw] with ω hω n
    simpa [Real.norm_eq_abs] using hω n
  have hM_not_top := (martingale_martingalePart hF_ad hF_int).ae_not_tendsto_atTop_atTop hM_bdd
  have hF_step : ∀ k, F (k + 1) - F k = Y k := fun k ↦ by
    ext ω; simp only [F, Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]
  refine ac_iSup_of_ae_not_tendsto_atTop hloc ?_
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_pos_filteredRnDeriv (hloc n),
    ae_all_iff.mpr hY_drift, hsum, hY2_sum, hα_Icc, hM_not_top]
    with ω hZpos hdrift hsum_d hsum_Y2 hIcc hnotM hZdiv
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hIcc
  let C_init : ℝ := ∑ k ∈ Finset.range K,
    |Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω|
  let C_total : ℝ := Real.log (filteredRnDeriv ℱ P Q 0 ω) + C_init +
    16 * (∑' k : ℕ, (Y k ω) ^ 2) + 2 * ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω
  have hlog_ub : ∀ n ≥ K, Real.log (filteredRnDeriv ℱ P Q n ω) ≤
      C_total + 2 * martingalePart F ℱ P n ω := fun n hn ↦ by
    have htele : Real.log (filteredRnDeriv ℱ P Q n ω) - Real.log (filteredRnDeriv ℱ P Q 0 ω) =
        ∑ k ∈ Finset.range n, Real.log (likelihoodRatioStep ℱ P Q k ω) := by
      clear hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, likelihoodRatioStep_apply,
          Real.log_div (hZpos (m + 1)).ne' (hZpos m).ne']
        ring
    have hrem : (∑ k ∈ Finset.range n, (Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω)) ≤
        C_init + 16 * ∑' k : ℕ, (Y k ω) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ hn]
      have h1 : (∑ k ∈ Finset.range K, (Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω)) ≤
          C_init := Finset.sum_le_sum fun k _ ↦ le_abs_self _
      have h2 : (∑ k ∈ Finset.Ico K n, (Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω)) ≤
          16 * ∑' k : ℕ, (Y k ω) ^ 2 := by
        calc ∑ k ∈ Finset.Ico K n, (Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω)
          _ ≤ ∑ k ∈ Finset.Ico K n, |Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
          _ ≤ ∑ k ∈ Finset.Ico K n, 16 * (Y k ω) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ abs_log_sub_two_psi_le (hK k (Finset.mem_Ico.mp hk).1)
          _ = 16 * ∑ k ∈ Finset.Ico K n, (Y k ω) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ 16 * ∑' k : ℕ, (Y k ω) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (hsum_Y2.sum_le_tsum _ fun k _ ↦ sq_nonneg _) (by positivity)
      linarith
    have hpred_le : predictablePart F ℱ P n ω ≤
        ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω := by
      simp only [predictablePart, Finset.sum_apply, hF_step]
      calc ∑ k ∈ Finset.range n, P[Y k | ℱ k] ω
        _ ≤ ∑ k ∈ Finset.range n, predictableHellingerStep ℱ P Q k ω :=
          Finset.sum_le_sum fun k _ ↦ (hdrift k).2
        _ ≤ ∑' k : ℕ, predictableHellingerStep ℱ P Q k ω :=
          hsum_d.sum_le_tsum _ fun k _ ↦ (hdrift k).1.trans (hdrift k).2
    have hF_decomp : F n ω = martingalePart F ℱ P n ω + predictablePart F ℱ P n ω := by
      simp only [martingalePart, Pi.sub_apply, sub_add_cancel]
    have hsum_split : (∑ k ∈ Finset.range n, Real.log (likelihoodRatioStep ℱ P Q k ω)) =
        (∑ k ∈ Finset.range n, (Real.log (likelihoodRatioStep ℱ P Q k ω) - 2 * Y k ω)) +
          2 * F n ω := by
      simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib, sub_add_cancel]
    linarith
  have hlog_div : Tendsto (fun n ↦ Real.log (filteredRnDeriv ℱ P Q n ω)) atTop atTop :=
    Real.tendsto_log_atTop.comp hZdiv
  refine hnotM (tendsto_atTop.mpr fun B ↦ ?_)
  filter_upwards [Filter.eventually_ge_atTop K,
    hlog_div.eventually (Filter.mem_atTop (C_total + 2 * B))] with n hnK hlogB
  linarith [hlog_ub n hnK]

/-- **Discrete-time Kabanov–Liptser–Shiryaev / Jacod–Shiryaev predictable absolute continuity
theorem**: for probability measures `P, Q` on `(Ω, m₀)` and a filtration `ℱ : Filtration ℕ m₀`
satisfying `P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)` for every `n : ℕ`, `P` is absolutely continuous with
respect to `Q` on `⨆ n, ℱ n` if and only if `predictableHellingerStep ℱ P Q · ω` is summable for
`P`-almost every `ω`. -/
theorem absolutelyContinuous_trim_iSup_iff_ae_summable_predictableHellingerStep
    {ℱ : Filtration ℕ m₀} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hloc : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) :
    P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le) ↔
      ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ predictableHellingerStep ℱ P Q k ω :=
  ⟨ae_summable_of_ac_iSup hloc, ac_iSup_of_ae_summable hloc⟩

end PredictableAbsoluteContinuityTheorem

/-! ### 2. Product Bernoulli separation witnesses on `ℕ → Bool` -/

section ProductBernoulliWitnesses

private def coordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq n := ⨆ i ≤ n, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi ↦ hi.trans h
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma coordFiltration_succ (k : ℕ) :
    coordFiltration (k + 1) =
      coordFiltration k ⊔ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (k + 1)) inferInstance := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
    (sup_le (coordFiltration.mono (Nat.le_succ k)) (le_iSup₂_of_le (k + 1) le_rfl le_rfl))
  rcases Nat.le_succ_iff.mp hi with hik | rfl
  · exact le_sup_of_le_left (le_iSup₂_of_le i hik le_rfl)
  · exact le_sup_right

private lemma iSup_coordFiltration :
    (⨆ n, coordFiltration n) = (inferInstance : MeasurableSpace (ℕ → Bool)) := by
  refine le_antisymm (iSup_le coordFiltration.le) ?_
  change (⨆ i : ℕ, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) ≤ _
  exact iSup_le fun i ↦ le_iSup_of_le i (le_iSup₂_of_le i le_rfl le_rfl)

private lemma coordFiltration_eq_comap (n : ℕ) :
    coordFiltration n =
      MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : Fin (n + 1)) ↦ ω i.1) inferInstance := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
  · have hcomp : (fun ω : ℕ → Bool ↦ ω i) =
        (fun f : Fin (n + 1) → Bool ↦ f ⟨i, Nat.lt_succ_of_le hi⟩) ∘
          (fun (ω : ℕ → Bool) (j : Fin (n + 1)) ↦ ω j.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · change MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : Fin (n + 1)) ↦ ω i.1)
        (⨆ i : Fin (n + 1), MeasurableSpace.comap (fun f : Fin (n + 1) → Bool ↦ f i) inferInstance)
      ≤ coordFiltration n
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le i.1 (Nat.le_of_lt_succ i.2) le_rfl

private def coordCyl (n : ℕ) (x : Fin (n + 1) → Bool) : Set (ℕ → Bool) :=
  (Finset.range (n + 1) : Set ℕ).pi fun i ↦ if h : i < n + 1 then {x ⟨i, h⟩} else Set.univ

private lemma mem_coordCyl_iff {n : ℕ} {x : Fin (n + 1) → Bool} {ω : ℕ → Bool} :
    ω ∈ coordCyl n x ↔ (fun i : Fin (n + 1) ↦ ω i.1) = x := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa [i.2] using h i.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
  · have hlt : i < n + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    simpa [hlt] using congr_fun h ⟨i, hlt⟩

private lemma measurableSet_coordCyl (n : ℕ) (x : Fin (n + 1) → Bool) :
    MeasurableSet (coordCyl n x) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ by
    split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ]

private noncomputable def prodBernoulli (p : ℕ → unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun n ↦ bernoulliMeasure true false (p n)

private instance (p : ℕ → unitInterval) : IsProbabilityMeasure (prodBernoulli p) := by
  unfold prodBernoulli; infer_instance

private lemma bernoulliMeasure_singleton_real (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)

private lemma bernoulliMeasure_singleton_pos {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : Bool) :
    0 < bernoulliMeasure true false p {b} := by
  have hreal : 0 < (bernoulliMeasure true false p).real {b} := by
    rw [bernoulliMeasure_singleton_real]; split_ifs <;> linarith
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal
  exact lt_irrefl 0 hreal

private lemma prodBernoulli_coordCyl_inter_succ (p : ℕ → unitInterval) (k : ℕ)
    (x : Fin (k + 1) → Bool) (b : Bool) :
    prodBernoulli p (coordCyl k x ∩ (fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {b}) =
      bernoulliMeasure true false (p (k + 1)) {b} * prodBernoulli p (coordCyl k x) := by
  let t : ℕ → Set Bool := fun i ↦
    if i = k + 1 then {b} else if h : i < k + 1 then {x ⟨i, h⟩} else Set.univ
  have hset : coordCyl k x ∩ (fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {b} =
      ((insert (k + 1) (Finset.range (k + 1)) : Finset ℕ) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_inter_iff, mem_coordCyl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_range, t]
    refine ⟨?_, fun h ↦ ⟨funext fun i ↦ ?_, by simpa using h (k + 1) (Or.inl rfl)⟩⟩
    · rintro ⟨hx, hb⟩ i (rfl | hi)
      · simpa using hb
      · simpa [Nat.ne_of_lt hi, hi] using congr_fun hx ⟨i, hi⟩
    · simpa [Nat.ne_of_lt i.2, i.2] using h i.1 (Or.inr i.2)
  rw [hset, prodBernoulli, Measure.infinitePi_pi (μ := _) fun _ _ ↦ by
      dsimp only [t]; split_ifs <;> [exact measurableSet_singleton _;
        exact measurableSet_singleton _; exact MeasurableSet.univ],
    Finset.prod_insert Finset.notMem_range_self]
  have h1 : t (k + 1) = {b} := by simp [t]
  rw [h1, coordCyl, Measure.infinitePi_pi (μ := _) fun _ _ ↦ by
      split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ]]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [t, Nat.ne_of_lt (Finset.mem_range.mp hi)]

private lemma prodBernoulli_local_ac {p q : ℕ → unitInterval}
    (hq : ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1) (n : ℕ) :
    (prodBernoulli p).trim (coordFiltration.le n) ≪
      (prodBernoulli q).trim (coordFiltration.le n) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  rw [trim_measurableSet_eq (coordFiltration.le n) hs] at hQs ⊢
  rw [coordFiltration_eq_comap] at hs
  obtain ⟨t, _, rfl⟩ := hs
  have h_empty : (fun (ω : ℕ → Bool) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' t = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hmem
    let x : Fin (n + 1) → Bool := fun i ↦ ω i.1
    have hsub : coordCyl n x ⊆ (fun (ω' : ℕ → Bool) (i : Fin (n + 1)) ↦ ω' i.1) ⁻¹' t :=
      fun ω' hω' ↦ by rw [Set.mem_preimage, mem_coordCyl_iff.mp hω']; exact hmem
    have hne : prodBernoulli q (coordCyl n x) ≠ 0 := by
      rw [prodBernoulli, coordCyl, Measure.infinitePi_pi (μ := _) fun _ _ ↦ by
          split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ]]
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
      simp only [Finset.mem_range.mp hi, ↓reduceDIte]
      exact (bernoulliMeasure_singleton_pos (hq i).1 (hq i).2 _).ne'
    exact hne (le_antisymm (hQs ▸ measure_mono hsub) zero_le)
  rw [h_empty, measure_empty]

private lemma prodBernoulli_condExp_succ (p : ℕ → unitInterval) (k : ℕ) (b : Bool) :
    (prodBernoulli p)[((fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {b}).indicator (1 : (ℕ → Bool) → ℝ) |
      coordFiltration k] =ᵐ[prodBernoulli p]
      fun _ ↦ if b then (p (k + 1) : ℝ) else 1 - (p (k + 1) : ℝ) := by
  have hm_ev : MeasurableSet ((fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {b}) :=
    (measurable_pi_apply (k + 1)) (measurableSet_singleton b)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (coordFiltration.le k)
    ((integrable_const (1 : ℝ)).indicator hm_ev) (fun _ _ _ ↦ integrableOn_const)
    (fun s hs _ ↦ ?_) aestronglyMeasurable_const).symm
  rw [setIntegral_const, smul_eq_mul, integral_indicator hm_ev, Measure.restrict_restrict hm_ev,
    Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one, ← bernoulliMeasure_singleton_real]
  have hmeas_mul : prodBernoulli p (s ∩ (fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹' {b}) =
      bernoulliMeasure true false (p (k + 1)) {b} * prodBernoulli p s := by
    rw [coordFiltration_eq_comap] at hs
    obtain ⟨t, _, rfl⟩ := hs
    classical
    let F : Finset (Fin (k + 1) → Bool) := t.toFinset
    have hs_eq : (fun (ω : ℕ → Bool) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' t =
        ⋃ x ∈ F, coordCyl k x := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, mem_coordCyl_iff, F, Set.mem_toFinset]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hx, heq⟩ ↦ heq ▸ hx⟩
    have hdisj : Set.PairwiseDisjoint (F : Set (Fin (k + 1) → Bool)) (coordCyl k) :=
      fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ hx hy ↦
        hxy ((mem_coordCyl_iff.mp hx).symm.trans (mem_coordCyl_iff.mp hy))
    rw [hs_eq, Set.iUnion₂_inter,
      measure_biUnion_finset (fun _ hx _ hy hxy ↦
        (hdisj hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left)
        fun x _ ↦ (measurableSet_coordCyl k x).inter hm_ev,
      measure_biUnion_finset hdisj fun x _ ↦ measurableSet_coordCyl k x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ prodBernoulli_coordCyl_inter_succ p k x b
  rw [measureReal_def, measureReal_def, measureReal_def, hmeas_mul, ENNReal.toReal_mul, mul_comm]

private lemma prodBernoulli_predictableHellingerStep {p q : ℕ → unitInterval}
    (hq : ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1) (k : ℕ) :
    predictableHellingerStep coordFiltration (prodBernoulli p) (prodBernoulli q) k
      =ᵐ[prodBernoulli p]
      fun _ ↦ (Real.sqrt (p (k + 1) : ℝ) - Real.sqrt (q (k + 1) : ℝ)) ^ 2 +
        (Real.sqrt (1 - (p (k + 1) : ℝ)) - Real.sqrt (1 - (q (k + 1) : ℝ))) ^ 2 := by
  let p_ker : (ℕ → Bool) → Bool → ℝ :=
    fun _ b ↦ if b then (p (k + 1) : ℝ) else 1 - (p (k + 1) : ℝ)
  let q_ker : (ℕ → Bool) → Bool → ℝ :=
    fun _ b ↦ if b then (q (k + 1) : ℝ) else 1 - (q (k + 1) : ℝ)
  have hstep := predictableHellingerStep_ae_eq_tsum_sq_sqrt
    (prodBernoulli_local_ac (p := p) hq) (k := k) (Y := fun ω : ℕ → Bool ↦ ω (k + 1))
    (coordFiltration_succ k) (p := p_ker) (q := q_ker)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ b ↦ by dsimp [p_ker]; split_ifs <;> [exact (p _).2.1; exact sub_nonneg.mpr (p _).2.2])
    (fun _ b ↦ by dsimp [q_ker]; split_ifs <;> [exact (q _).2.1; exact sub_nonneg.mpr (q _).2.2])
    (fun _ ↦ by simpa [p_ker] using hasSum_fintype (p_ker (fun _ ↦ false)))
    (fun _ ↦ by simpa [q_ker] using hasSum_fintype (q_ker (fun _ ↦ false)))
    (fun b ↦ prodBernoulli_condExp_succ p k b) (fun b ↦ prodBernoulli_condExp_succ q k b)
  filter_upwards [hstep] with ω hω
  rw [hω, tsum_fintype, Fintype.sum_bool]
  simp only [p_ker, q_ker, ↓reduceIte, Bool.false_eq_true]

private lemma prodBernoulli_ne_of_apply_zero_ne {p q : ℕ → unitInterval}
    (hne : (p 0 : ℝ) ≠ (q 0 : ℝ)) : prodBernoulli p ≠ prodBernoulli q := by
  intro heq
  let s : Set (ℕ → Bool) := (({0} : Finset ℕ) : Set ℕ).pi fun _ ↦ {true}
  have hreal : ∀ r : ℕ → unitInterval, (prodBernoulli r).real s = (r 0 : ℝ) := fun r ↦ by
    rw [measureReal_def, prodBernoulli,
      Measure.infinitePi_pi (μ := _) fun _ _ ↦ measurableSet_singleton _,
      Finset.prod_singleton, ← measureReal_def, bernoulliMeasure_singleton_real]
    simp
  exact hne (by rw [← hreal p, ← hreal q, heq])

/-- Product coin-flip separation witness (absolute continuity branch): on `ℕ → Bool` with the
canonical coordinate filtration `ℱ`, there exist distinct probability measures `P ≠ Q` such that
`⨆ n, ℱ n = inferInstance`, `P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)` for every `n`, and
`P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le)`. -/
theorem exists_nontrivial_absolutelyContinuous_trim_iSup :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P Q : Measure (ℕ → Bool)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
        (⨆ n, ℱ n) = (inferInstance : MeasurableSpace (ℕ → Bool)) ∧
        (∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) ∧
        P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le) := by
  let p : ℕ → unitInterval := fun n ↦ ⟨1 / 2 + 1 / (4 * ((n : ℝ) + 1)), by
    have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    exact ⟨by positivity, by linarith⟩⟩
  let q : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
  have hq : ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1 := fun _ ↦ by norm_num [q]
  have hloc := prodBernoulli_local_ac (p := p) hq
  refine ⟨coordFiltration, prodBernoulli p, prodBernoulli q, inferInstance, inferInstance,
    prodBernoulli_ne_of_apply_zero_ne (by norm_num [p, q]), iSup_coordFiltration, hloc, ?_⟩
  rw [absolutelyContinuous_trim_iSup_iff_ae_summable_predictableHellingerStep hloc]
  filter_upwards [ae_all_iff.mpr (prodBernoulli_predictableHellingerStep (p := p) hq)] with ω hω
  have hsq_le : ∀ u : ℝ, 1 / 4 ≤ u →
      (Real.sqrt u - Real.sqrt (1 / 2)) ^ 2 ≤ (u - 1 / 2) ^ 2 := fun u hu ↦ by
    have hsu : 1 / 2 ≤ Real.sqrt u := by
      nlinarith [Real.sqrt_nonneg u, Real.sq_sqrt (by linarith : 0 ≤ u)]
    have hs2 : 1 / 2 ≤ Real.sqrt (1 / 2) := by
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hprod : (Real.sqrt u - Real.sqrt (1 / 2)) * (Real.sqrt u + Real.sqrt (1 / 2)) =
        u - 1 / 2 := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt (1 / 2)),
      sq_nonneg (Real.sqrt u + Real.sqrt (1 / 2) - 1)]
  have hdom : Summable fun k : ℕ ↦ (1 / 8 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by rw [hω k]; positivity) (fun k ↦ ?_) hdom
  rw [hω k, show (p (k + 1) : ℝ) = 1 / 2 + 1 / (4 * ((k : ℝ) + 2)) by
      simp only [p, Nat.cast_add, Nat.cast_one]; ring,
    show (q (k + 1) : ℝ) = 1 / 2 from rfl,
    show (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ = 1 / ((k : ℝ) + 2) ^ 2 by
      simp only [Nat.cast_add, Nat.cast_ofNat, one_div]]
  have hpos : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hstep : 1 / (4 * ((k : ℝ) + 2)) ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have h1 := hsq_le (1 / 2 + 1 / (4 * ((k : ℝ) + 2)))
    (by linarith [show 0 ≤ 1 / (4 * ((k : ℝ) + 2)) by positivity])
  have h2 := hsq_le (1 - (1 / 2 + 1 / (4 * ((k : ℝ) + 2)))) (by linarith)
  have hcalc : (1 / 2 + 1 / (4 * ((k : ℝ) + 2)) - 1 / 2) ^ 2 +
      (1 - (1 / 2 + 1 / (4 * ((k : ℝ) + 2))) - 1 / 2) ^ 2 =
        (1 / 8 : ℝ) * (1 / ((k : ℝ) + 2) ^ 2) := by
    field_simp [show (k : ℝ) + 2 ≠ 0 by linarith]; ring
  linarith

/-- Product coin-flip separation witness (failure of global absolute continuity): on `ℕ → Bool`
with the canonical coordinate filtration `ℱ`, there exist distinct probability measures `P ≠ Q`
such that `⨆ n, ℱ n = inferInstance` and `P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)` for every `n`, yet
`¬ P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le)`. -/
theorem exists_nontrivial_not_absolutelyContinuous_trim_iSup :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P Q : Measure (ℕ → Bool)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
        (⨆ n, ℱ n) = (inferInstance : MeasurableSpace (ℕ → Bool)) ∧
        (∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) ∧
        ¬ P.trim (iSup_le ℱ.le) ≪ Q.trim (iSup_le ℱ.le) := by
  let p : ℕ → unitInterval := fun _ ↦ ⟨3 / 4, by norm_num⟩
  let q : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
  have hq : ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1 := fun _ ↦ by norm_num [q]
  have hloc := prodBernoulli_local_ac (p := p) hq
  refine ⟨coordFiltration, prodBernoulli p, prodBernoulli q, inferInstance, inferInstance,
    prodBernoulli_ne_of_apply_zero_ne (by norm_num [p, q]), iSup_coordFiltration, hloc, ?_⟩
  rw [absolutelyContinuous_trim_iSup_iff_ae_summable_predictableHellingerStep hloc]
  intro hsum
  obtain ⟨ω, hsum_ω, hconst⟩ :=
    (hsum.and (ae_all_iff.mpr (prodBernoulli_predictableHellingerStep (p := p) hq))).exists
  let c : ℝ := (Real.sqrt (3 / 4) - Real.sqrt (1 / 2)) ^ 2 +
    (Real.sqrt (1 - 3 / 4) - Real.sqrt (1 - 1 / 2)) ^ 2
  have hc_pos : 0 < c := by
    have hne : Real.sqrt (3 / 4) ≠ Real.sqrt (1 / 2) := fun heq ↦ by
      have hsq := congr_arg (· ^ 2) heq
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
    have h1 : 0 < (Real.sqrt (3 / 4) - Real.sqrt (1 / 2)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hc0 : c = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hsum_ω.congr fun k ↦ hconst k).tendsto_atTop_zero
  linarith

end ProductBernoulliWitnesses

end ProbabilityTheory
