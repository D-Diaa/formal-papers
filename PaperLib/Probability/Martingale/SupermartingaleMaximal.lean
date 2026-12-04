module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Continuous-Time Supermartingale Ville Maximal Inequalities and Fractional Moments

This module establishes continuous-time Ville maximal inequalities and fractional-moment
integrability (`0 ≤ r < 1`) for `P`-almost surely continuous nonnegative supermartingales on a
finite measure space, together with the running-maximum `iSup` bridge and a domain-authentic
`[Nontrivial]` witness.

## Main declarations

* `ProbabilityTheory.processRunningMax_eq_iSup_Icc`.
* `MeasureTheory.Supermartingale.measureReal_processRunningMax_gt_le`,
  `MeasureTheory.Supermartingale.measureReal_iSup_gt_le`,
  `MeasureTheory.Supermartingale.measureReal_processRunningMax_ge_le`,
  `MeasureTheory.Supermartingale.integrable_one_add_processRunningMax_rpow`,
  `MeasureTheory.Supermartingale.integrable_one_add_iSup_rpow`.
* `MeasureTheory.Supermartingale.exists_nontrivial_ville_maximal_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-- Bridge identifying `processRunningMax X T ω` with `⨆ t : Icc (0 : ℝ≥0) T, X t ω`. -/
theorem processRunningMax_eq_iSup_Icc {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningMax X T ω = ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω := by
  rw [processRunningMax_def, Set.image_eq_range]; rfl

end ProbabilityTheory

section ContinuousVillePrivate

private noncomputable def dyadicGridTime (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicGridTime_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicGridTime T k) :=
  fun _ _ hij ↦ by dsimp [dyadicGridTime]; gcongr

private lemma dyadicGridTime_le (T : ℝ≥0) (k j : ℕ) : dyadicGridTime T k j ≤ T := by
  dsimp [dyadicGridTime]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma dyadicGridTime_step (T : ℝ≥0) (k j : ℕ) :
    dyadicGridTime T k j = dyadicGridTime T (k + 1) (2 * j) := by
  dsimp [dyadicGridTime]
  rw [pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat, pow_succ']; field_simp

private noncomputable def dyadicRunningMax {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (k : ℕ)
    (ω : Ω) : ℝ := partialSups (fun j ↦ X (dyadicGridTime T k j) ω) (2 ^ k)

private lemma dyadicRunningMax_mono {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    Monotone (fun k ↦ dyadicRunningMax X T k ω) := monotone_nat_of_le_succ fun k ↦ by
  dsimp [dyadicRunningMax]; rw [partialSups_apply, partialSups_apply]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  rw [dyadicGridTime_step T k j]
  exact Finset.le_sup' (f := fun i ↦ X (dyadicGridTime T (k + 1) i) ω)
    (by simp only [Finset.mem_Iic, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)

private lemma sSup_Icc_eq_iSup_dyadic {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : Continuous (fun t ↦ X t ω)) (T : ℝ≥0) :
    processRunningMax X T ω = ⨆ k : ℕ, dyadicRunningMax X T k ω := by
  have hle (k j : ℕ) : X (dyadicGridTime T k j) ω ≤ processRunningMax X T ω :=
    le_processRunningMax_of_mem_Icc hf ⟨zero_le, dyadicGridTime_le T k j⟩
  have hbdd_k : BddAbove (range fun k : ℕ ↦ dyadicRunningMax X T k ω) := by
    refine ⟨processRunningMax X T ω, ?_⟩; rintro _ ⟨k, rfl⟩
    dsimp [dyadicRunningMax]; rw [partialSups_apply]; exact Finset.sup'_le _ _ fun j _ ↦ hle k j
  apply le_antisymm
  · rw [processRunningMax_def]
    refine csSup_le ⟨X 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
    let toNN (x : Set.Icc (0 : ℝ) T) : ℝ≥0 := ⟨x.1, x.2.1⟩
    have htoNN : Continuous toNN := Continuous.subtype_mk continuous_subtype_val fun x ↦ x.2.1
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
      ((hf.comp htoNN).continuousAt (x := t_real)) ε hε
    obtain ⟨x, hdist, hx_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
    obtain ⟨k, j, rfl⟩ := mem_iUnion.mp hx_mem
    have hx_eq : toNN (dyadicPoint T.coe_nonneg k j) = dyadicGridTime T k j := by
      ext; dsimp [toNN, dyadicGridTime]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
      simp [coe_dyadicPoint, mul_div_assoc]; rfl
    have hlt : |X (dyadicGridTime T k j) ω - X t ω| < ε := by
      have h0 := hclose (Metric.mem_ball.mp hdist)
      rw [Real.dist_eq] at h0
      change |X (toNN (dyadicPoint T.coe_nonneg k j)) ω - X (toNN t_real) ω| < ε at h0
      rwa [hx_eq, show toNN t_real = t by ext; rfl] at h0
    have hfj : X (dyadicGridTime T k j) ω ≤ ⨆ m : ℕ, dyadicRunningMax X T m ω := by
      refine le_trans ?_ (le_ciSup hbdd_k k)
      dsimp [dyadicRunningMax]; rw [partialSups_apply]
      exact Finset.le_sup' (f := fun i ↦ X (dyadicGridTime T k i) ω)
        (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
    linarith [(abs_lt.mp hlt).1]
  · refine ciSup_le fun k ↦ ?_
    dsimp [dyadicRunningMax]; rw [partialSups_apply]; exact Finset.sup'_le _ _ fun j _ ↦ hle k j

private lemma discrete_supermartingale_ville {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    (hX0 : ∀ n, 0 ≤ᵐ[μ] X n) (N : ℕ) {l : ℝ} (hl : 0 < l) :
    μ.real {ω | l ≤ partialSups X N ω} ≤ (∫ ω, X 0 ω ∂μ) / l := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ max (X n ω) 0
  have hadp : StronglyAdapted ℱ Y := fun n ↦ by
    let : MeasurableSpace Ω := ℱ n; exact (hX.stronglyMeasurable n).sup stronglyMeasurable_const
  have hae (n : ℕ) : X n =ᵐ[μ] Y n :=
    (hX0 n).mono fun _ hω ↦ (max_eq_left (hω : 0 ≤ X n _)).symm
  have hY : Supermartingale Y ℱ μ := hX.congr hadp hae
  have hset : ({ω | l ≤ partialSups X N ω} : Set Ω) =ᵐ[μ] {ω | l ≤ partialSups Y N ω} :=
    (ae_all_iff.mpr hae).mono fun ω hω ↦ by
      have hfn : (fun n ↦ X n ω) = fun n ↦ Y n ω := funext hω
      simp only [mem_ofPred_eq, Pi.partialSups_apply, hfn]
  rw [measureReal_congr hset, integral_congr_ae (hae 0), le_div_iff₀ hl, mul_comm]
  let E : Set Ω := {ω | l ≤ partialSups Y N ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const <| by
    rw [partialSups_apply]
    exact (Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦
      (hY.stronglyAdapted j).mono (ℱ.le j)).measurable
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn Y (Ici l) 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd (ω : Ω) : τ ω ≤ N := WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have host := hY.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ)) hτ
    (fun _ ↦ bot_le) hbdd
  have hneg_τ : stoppedValue (-Y) τ = -stoppedValue Y τ := by ext ω; simp [stoppedValue]
  simp only [stoppedValue_const, hneg_τ, Pi.neg_apply] at host
  rw [integral_neg, integral_neg, neg_le_neg_iff] at host
  have hle := integral_mono ((integrable_const l).indicator hE_meas)
    (integrable_neg_iff.mp (hneg_τ ▸ hY.neg.integrable_stoppedValue hτ hbdd)) fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω]
        have hex : ∃ j ∈ Icc 0 N, Y j ω ∈ Ici l := by
          by_contra! hlt
          exact not_lt_of_ge (by simpa only [E, mem_ofPred_eq, Pi.partialSups_apply] using hω) <| by
            rw [partialSups_apply, Finset.sup'_lt_iff]
            exact fun k hk ↦ lt_of_not_ge (hlt k ⟨Nat.zero_le k, Finset.mem_Iic.mp hk⟩)
        exact stoppedValue_hittingBtwn_mem (u := Y) (s := Ici l) (n := 0) (m := N) hex
      · rw [indicator_of_notMem hω]; exact le_max_right _ _
  rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
  exact hle.trans host

end ContinuousVillePrivate

namespace MeasureTheory.Supermartingale

section ContinuousVille

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- **Continuous-time Ville maximal inequality (`processRunningMax`, strict threshold)**: for a
nonnegative `P`-a.s. continuous `(ℱ, P)`-supermartingale `X` on a finite measure space, every
horizon `T : ℝ≥0`, and every `0 < m`,
`P.real {ω | m < processRunningMax X T ω} ≤ (∫ ω, X 0 ω ∂P) / m`. -/
theorem measureReal_processRunningMax_gt_le (hX : Supermartingale X ℱ P)
    (hX0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (T : ℝ≥0) {m : ℝ} (hm : 0 < m) :
    P.real {ω | m < processRunningMax X T ω} ≤ (∫ ω, X 0 ω ∂P) / m := by
  let 𝒢 (k : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (dyadicGridTime T k j), fun _ _ hij ↦ ℱ.mono (dyadicGridTime_mono T k hij),
      fun _ ↦ ℱ.le _⟩
  have hville (k : ℕ) : P.real {ω | m ≤ dyadicRunningMax X T k ω} ≤ (∫ ω, X 0 ω ∂P) / m := by
    have h := discrete_supermartingale_ville (ℱ := 𝒢 k)
      ⟨fun _ ↦ hX.stronglyAdapted _, fun _ _ hij ↦ hX.condExp_ae_le (dyadicGridTime_mono T k hij),
        fun _ ↦ hX.integrable _⟩ (fun _ ↦ hX0 _) (2 ^ k) hm
    simpa only [dyadicRunningMax, Pi.partialSups_apply, dyadicGridTime, min_eq_left (Nat.zero_le _),
      Nat.cast_zero, zero_mul, zero_div] using h
  have hunion_le : P.real (⋃ k : ℕ, {ω | m ≤ dyadicRunningMax X T k ω}) ≤ (∫ ω, X 0 ω ∂P) / m :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop (μ := P) fun _ _ hij _ hω ↦
        hω.trans (dyadicRunningMax_mono X T _ hij))) (.of_forall hville)
  have hsub_ae : ({ω | m < processRunningMax X T ω} : Set Ω) ≤ᵐ[P]
      ⋃ k : ℕ, {ω | m ≤ dyadicRunningMax X T k ω} := by
    filter_upwards [hc] with ω hω hlt
    rw [sSup_Icc_eq_iSup_dyadic hω T] at hlt
    have hbdd : BddAbove (range fun k : ℕ ↦ dyadicRunningMax X T k ω) := by
      refine ⟨processRunningMax X T ω, ?_⟩; rintro _ ⟨k, rfl⟩
      dsimp [dyadicRunningMax]; rw [partialSups_apply]
      exact Finset.sup'_le _ _ fun j _ ↦
        le_processRunningMax_of_mem_Icc hω ⟨zero_le, dyadicGridTime_le T k j⟩
    obtain ⟨k, hk⟩ := (lt_ciSup_iff hbdd).mp hlt
    exact mem_iUnion.mpr ⟨k, hk.le⟩
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans hunion_le

/-- **Continuous-time Ville maximal inequality (`⨆ t : Icc 0 T`, strict threshold)**. -/
theorem measureReal_iSup_gt_le (hX : Supermartingale X ℱ P)
    (hX0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (T : ℝ≥0) {m : ℝ} (hm : 0 < m) :
    P.real {ω | m < ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω} ≤ (∫ ω, X 0 ω ∂P) / m := by
  simpa only [processRunningMax_eq_iSup_Icc] using
    hX.measureReal_processRunningMax_gt_le hX0 hc T hm

/-- **Continuous-time Ville maximal inequality (weak threshold `m ≤ processRunningMax X T ω`)**. -/
theorem measureReal_processRunningMax_ge_le (hX : Supermartingale X ℱ P)
    (hX0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (T : ℝ≥0) {m : ℝ} (hm : 0 < m) :
    P.real {ω | m ≤ processRunningMax X T ω} ≤ (∫ ω, X 0 ω ∂P) / m := by
  let a (n : ℕ) : ℝ := m * (1 - 1 / ((n : ℝ) + 2))
  have ha_lim : Tendsto a atTop (𝓝 m) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    simpa [a] using h1.const_mul m
  refine ge_of_tendsto (tendsto_const_nhds.div ha_lim hm.ne') (.of_forall fun n ↦ ?_)
  have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hpos : 0 < a n := mul_pos hm (sub_pos.mpr h1)
  have hlt : a n < m := by
    dsimp [a]
    have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  exact (measureReal_mono fun _ hω ↦ hlt.trans_le hω).trans
    (hX.measureReal_processRunningMax_gt_le hX0 hc T hpos)

/-- **Fractional-moment integrability of the running maximum of a continuous nonnegative
supermartingale (`processRunningMax` form)**: for `0 ≤ r < 1`,
`fun ω ↦ (1 + processRunningMax X T ω) ^ r` is `P`-integrable. -/
theorem integrable_one_add_processRunningMax_rpow (hX : Supermartingale X ℱ P)
    (hX0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (T : ℝ≥0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (fun ω ↦ (1 + processRunningMax X T ω) ^ r) P := by
  have hSk_sm (k : ℕ) : StronglyMeasurable (dyadicRunningMax X T k) := by
    rw [show dyadicRunningMax X T k = partialSups (fun j ↦ X (dyadicGridTime T k j)) (2 ^ k) by
      ext ω; exact (Pi.partialSups_apply _ _ _).symm, partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦
      (hX.stronglyAdapted (dyadicGridTime T k j)).mono (ℱ.le _)
  have hM_aem : AEStronglyMeasurable (processRunningMax X T) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_sm k).aestronglyMeasurable) <| by
      filter_upwards [hc] with ω hω
      rw [sSup_Icc_eq_iSup_dyadic hω T]
      exact tendsto_atTop_ciSup (dyadicRunningMax_mono X T ω)
        ⟨processRunningMax X T ω, by
          rintro _ ⟨k, rfl⟩; dsimp [dyadicRunningMax]; rw [partialSups_apply]
          exact Finset.sup'_le _ _ fun j _ ↦
            le_processRunningMax_of_mem_Icc hω ⟨zero_le, dyadicGridTime_le T k j⟩⟩
  have hM_nn : ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω := by
    filter_upwards [hc, hX0 0] with ω hω h0
    exact (h0 : 0 ≤ X 0 ω).trans (le_processRunningMax_of_mem_Icc hω ⟨le_rfl, zero_le⟩)
  have hf_aem : AEStronglyMeasurable (fun ω ↦ (1 + processRunningMax X T ω) ^ r) P :=
    (Real.continuous_rpow_const (q := r) hr0).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hM_aem)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  have hf_nn : 0 ≤ᵐ[P] fun ω ↦ (1 + processRunningMax X T ω) ^ r :=
    hM_nn.mono fun _ hω ↦ Real.rpow_nonneg (by linarith) r
  refine ⟨hf_aem, (hasFiniteIntegral_iff_ofReal hf_nn).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt P hf_nn hf_aem.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · refine (setLIntegral_mono (g := fun _ ↦ P univ) measurable_const
      fun _ _ ↦ measure_mono (subset_univ _)).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top (measure_lt_top P univ) ENNReal.ofReal_lt_top
  · let C : ℝ := 2 * ∫ ω, X 0 ω ∂P
    have hC0 : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg_of_ae (hX0 0))
    have hbound : ∀ u ∈ Ioi (2 : ℝ),
        P {ω | u < (1 + processRunningMax X T ω) ^ r} ≤ ENNReal.ofReal (C * u ^ (-(1 / r))) :=
      fun u hu ↦ by
        have hu2 : (2 : ℝ) < u := hu; have hu0 : 0 < u := by linarith
        have hur_ge : u ≤ u ^ (1 / r) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by linarith) ((one_lt_div hr_pos).mpr hr1).le
        have hsub : ({ω | u < (1 + processRunningMax X T ω) ^ r} : Set Ω) ≤ᵐ[P]
            {ω | u ^ (1 / r) - 1 < processRunningMax X T ω} :=
          hM_nn.mono fun ω hω hlt ↦ by
            have hlt' : u < (1 + processRunningMax X T ω) ^ r := hlt
            have hpow := Real.rpow_lt_rpow hu0.le hlt' (one_div_pos.mpr hr_pos)
            rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hpow
            change u ^ (1 / r) - 1 < processRunningMax X T ω; linarith
        calc P {ω | u < (1 + processRunningMax X T ω) ^ r}
            ≤ P {ω | u ^ (1 / r) - 1 < processRunningMax X T ω} := measure_mono_ae hsub
          _ = ENNReal.ofReal (P.real {ω | u ^ (1 / r) - 1 < processRunningMax X T ω}) :=
              (ofReal_measureReal (s := _)).symm
          _ ≤ ENNReal.ofReal ((∫ ω, X 0 ω ∂P) / (u ^ (1 / r) - 1)) :=
              ENNReal.ofReal_le_ofReal
                (hX.measureReal_processRunningMax_gt_le hX0 hc T (by linarith))
          _ ≤ ENNReal.ofReal (C * u ^ (-(1 / r))) := ENNReal.ofReal_le_ofReal <| by
              rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv]
              exact (div_le_div_of_nonneg_left (integral_nonneg_of_ae (hX0 0)) (by positivity)
                (by linarith : (1 / 2) * u ^ (1 / r) ≤ u ^ (1 / r) - 1)).trans_eq
                (by dsimp [C]; ring)
    have hint : IntegrableOn (fun u : ℝ ↦ C * u ^ (-(1 / r))) (Ioi 2) volume :=
      (integrableOn_Ioi_rpow_of_lt (by rw [neg_lt_neg_iff]; exact (one_lt_div hr_pos).mpr hr1)
        (by norm_num)).const_mul C
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      hbound u hu)).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
      fun u hu ↦ mul_nonneg hC0 (Real.rpow_nonneg (by linarith [show (2 : ℝ) < u from hu]) _))]
    exact ENNReal.ofReal_lt_top

/-- **Fractional-moment integrability of `1 + ⨆ t : Icc 0 T, X t ω`** for a continuous nonnegative
supermartingale (`0 ≤ r < 1`). -/
theorem integrable_one_add_iSup_rpow (hX : Supermartingale X ℱ P)
    (hX0 : ∀ t, 0 ≤ᵐ[P] X t) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (T : ℝ≥0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Integrable (fun ω ↦ (1 + ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ r) P := by
  simpa only [← processRunningMax_eq_iSup_Icc] using
    hX.integrable_one_add_processRunningMax_rpow hX0 hc T hr0 hr1

/-- **Domain-authentic `[Nontrivial]` witness**: on `Bool` equipped with the uniform probability
measure and constant filtration, the continuous nonnegative supermartingale
`X_t(b) = (if b then 1 else 0) * exp(-t)` attains exact equality in the Ville maximal bound at
threshold `m = 1` on `[0, 1]` and has integrable `(1 + M_1)^{1/2}`. -/
theorem exists_nontrivial_ville_maximal_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsFiniteMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Supermartingale X ℱ P ∧ (∀ t, 0 ≤ᵐ[P] X t) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      P.real {ω | (1 : ℝ) ≤ processRunningMax X 1 ω} = (∫ ω, X 0 ω ∂P) / 1 ∧
      Integrable (fun ω ↦ (1 + processRunningMax X 1 ω) ^ (1 / 2 : ℝ)) P := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsFiniteMeasure P := ⟨by simp [P]⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let X : ℝ≥0 → Bool → ℝ := fun t b ↦ (if b then (1 : ℝ) else 0) * Real.exp (-(t : ℝ))
  have hsm (t : ℝ≥0) : StronglyMeasurable[ℱ t] (X t) :=
    (measurable_of_finite (X t)).stronglyMeasurable
  have hint (t : ℝ≥0) : Integrable (X t) P := Integrable.of_finite
  have hsup : Supermartingale X ℱ P := by
    refine ⟨hsm, fun s t hst ↦ ?_, hint⟩
    have hce : P[X t | ℱ s] = X t := condExp_of_stronglyMeasurable (ℱ.le s) (hsm t) (hint t)
    rw [hce]
    refine .of_forall fun b ↦ ?_
    dsimp [X]
    refine mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hst))) ?_
    split_ifs <;> norm_num
  have hnn (t : ℝ≥0) : 0 ≤ᵐ[P] X t := .of_forall fun b ↦ by
    dsimp [X]; refine mul_nonneg ?_ (Real.exp_pos _).le; split_ifs <;> norm_num
  have hcont : ∀ᵐ b ∂P, Continuous (fun t ↦ X t b) := .of_forall fun b ↦
    continuous_const.mul (Real.continuous_exp.comp (NNReal.continuous_coe.neg))
  have hmax (b : Bool) : processRunningMax X 1 b = if b then 1 else 0 := by
    rw [processRunningMax_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨X 0 b, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, -, rfl⟩
      dsimp [X]
      have hexp : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
      split_ifs <;> nlinarith
    · refine le_csSup ((isCompact_Icc.image (continuous_const.mul
        (Real.continuous_exp.comp NNReal.continuous_coe.neg))).bddAbove) ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
      simp [X]
  have hEq : P.real {b | (1 : ℝ) ≤ processRunningMax X 1 b} = (∫ b, X 0 b ∂P) / 1 := by
    have hset : {b : Bool | (1 : ℝ) ≤ processRunningMax X 1 b} = {true} := by
      ext b; rw [mem_ofPred_eq, hmax b]; cases b <;> simp
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hint1 : Integrable (X 0) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have hint2 : Integrable (X 0) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    rw [hset, div_one, Measure.real_def, integral_add_measure hint1 hint2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [P, X]
  exact ⟨Bool, inferInstance, P, hP, ℱ, X, inferInstance, hsup, hnn, hcont, hEq,
    hsup.integrable_one_add_processRunningMax_rpow hnn hcont 1 (by norm_num) (by norm_num)⟩

end ContinuousVille

end MeasureTheory.Supermartingale

end
end
