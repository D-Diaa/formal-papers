module

public import PaperLib.Probability.ContactProcessPhaseTransition.GraphicalMarkov
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Finite-Graph Extinction Time, Attractiveness Tail Bounds, and Exponential Limit Law

This module under standard Lean axioms defines the full-occupancy extinction time random variable
`ProbabilityTheory.contactExtinctionTime` on `ProbabilityTheory.ContactGraphicalSample`, proves
its measurability, tail/CDF formulas, integrability, and layer-cake expectation identity with
`ProbabilityTheory.contactExpectedExtinctionTime`, and establishes subgraph monotonicity,
universal attractiveness bounds, and the asymptotic memorylessness criterion for convergence in
distribution to the unit exponential law.

## Main declarations

* `ProbabilityTheory.contactExtinctionTime`, `ProbabilityTheory.contactExtinctionTime_def`,
  `ProbabilityTheory.contactExtinctionTime_nonneg`,
  `ProbabilityTheory.contactExtinctionTime_le_of_infectedSet_eq_empty`,
  `ProbabilityTheory.measurable_contactExtinctionTime`.
* `ProbabilityTheory.ae_contactExtinctionTime_le_iff`,
  `ProbabilityTheory.prob_lt_contactExtinctionTime_eq_contactSemigroup`,
  `ProbabilityTheory.prob_contactExtinctionTime_le_eq_one_sub`.
* `ProbabilityTheory.integrableOn_contactSemigroup_univ`,
  `ProbabilityTheory.integrable_contactExtinctionTime`,
  `ProbabilityTheory.integral_contactExtinctionTime_eq`,
  `ProbabilityTheory.contactExpectedExtinctionTime_eq_zero_of_isEmpty`,
  `ProbabilityTheory.contactExpectedExtinctionTime_mono_graph`,
  `SimpleGraph.Hom.contactExpectedExtinctionTime_le_of_injective`,
  `ProbabilityTheory.one_le_contactExpectedExtinctionTime`,
  `ProbabilityTheory.contactExpectedExtinctionTime_pos`.
* `ProbabilityTheory.contactSemigroup_univ_add_le`,
  `ProbabilityTheory.contactSemigroup_univ_nat_mul_le`,
  `ProbabilityTheory.prob_contactExtinctionTime_le_le_div_expected`,
  `ProbabilityTheory.contactExpectedExtinctionTime_le_exp_card_add_two_mul`.
* `ProbabilityTheory.contactSemigroup_univ_mul_sub_add_le`,
  `ProbabilityTheory.tendsto_prob_contactExtinctionTime_div_expected_gt`,
  `ProbabilityTheory.tendsto_cdf_contactExtinctionTime_div_expected`,
  `ProbabilityTheory.tendstoInDistribution_contactExtinctionTime_div_expected`.
* `ProbabilityTheory.prob_contactExtinctionTime_le_of_unique`,
  `ProbabilityTheory.hasLaw_contactExtinctionTime_unique`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory SimpleGraph TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Extinction time random variable, measurability, and expectation identity -/

section ExtinctionTimeBasic

variable {V W : Type*}

/-- Full-occupancy extinction time $\tau_G(\omega) = \inf \{t \ge 0 : \xi_t^V(\omega) = \emptyset\}$
of the contact process on `G` at infection rate `rate` on the canonical Poisson graphical space. -/
def contactExtinctionTime (G : SimpleGraph V) (rate : ℝ) (ω : ContactGraphicalSample V) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t = ∅}

/-- Definitional infimum formula for `contactExtinctionTime G rate ω`. -/
theorem contactExtinctionTime_def (G : SimpleGraph V) (rate : ℝ) (ω : ContactGraphicalSample V) :
    contactExtinctionTime G rate ω =
      sInf {t : ℝ | 0 ≤ t ∧ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t = ∅} := rfl

/-- Nonnegativity `0 ≤ contactExtinctionTime G rate ω` for every graphical sample `ω`. -/
theorem contactExtinctionTime_nonneg (G : SimpleGraph V) (rate : ℝ)
    (ω : ContactGraphicalSample V) : 0 ≤ contactExtinctionTime G rate ω :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

private lemma infectedSet_eq_empty_of_le {G : SimpleGraph V} {rate s t : ℝ}
    {ω : ContactGraphicalSample V} (hs : 0 ≤ s) (hst : s ≤ t)
    (he : (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ s = ∅) :
    (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t = ∅ := by
  by_contra hne
  obtain ⟨_, u, hu, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hs hst).mp hp
  have hw : w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ s := ⟨u, hu, hpw⟩
  rw [he] at hw; exact hw

/-- If the full-occupancy infected set is empty at time `t ≥ 0`, then
`contactExtinctionTime G rate ω ≤ t`. -/
theorem contactExtinctionTime_le_of_infectedSet_eq_empty {G : SimpleGraph V} {rate t : ℝ}
    {ω : ContactGraphicalSample V} (ht : 0 ≤ t)
    (he : (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t = ∅) :
    contactExtinctionTime G rate ω ≤ t :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨ht, he⟩

private lemma infectedSet_eq_empty_of_contactExtinctionTime_lt {G : SimpleGraph V} {rate t : ℝ}
    {ω : ContactGraphicalSample V}
    (hex : ∃ T : ℝ, 0 ≤ T ∧ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ T = ∅)
    (hlt : contactExtinctionTime G rate ω < t) :
    (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t = ∅ := by
  have hne : {s : ℝ | 0 ≤ s ∧
      (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ s = ∅}.Nonempty := hex
  obtain ⟨_, ⟨hs0, hse⟩, hst⟩ := exists_lt_of_csInf_lt hne hlt
  exact infectedSet_eq_empty_of_le hs0 hst.le hse

/-- Measurability of `contactExtinctionTime G rate` on any countable vertex type `V`. -/
theorem measurable_contactExtinctionTime [Countable V] (G : SimpleGraph V) (rate : ℝ) :
    Measurable (contactExtinctionTime G rate) := by
  refine measurable_of_Iio fun t ↦ ?_
  by_cases ht : t ≤ 0
  · rw [show contactExtinctionTime G rate ⁻¹' Set.Iio t = ∅ from Set.eq_empty_of_forall_notMem
      fun ω h ↦ not_lt.mpr (ht.trans (contactExtinctionTime_nonneg G rate ω)) h]
    exact MeasurableSet.empty
  · push Not at ht
    have heq : contactExtinctionTime G rate ⁻¹' Set.Iio t =
        globalSurvivalEvent G rate Set.univ ∪
          ⋃ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < t},
            {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate
              Set.univ (q.1 : ℝ)).Nonempty}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, mem_globalSurvivalEvent_iff,
        Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty,
        Subtype.exists]
      refine ⟨fun hlt ↦ ?_, ?_⟩
      · by_cases hsurv : ∀ s : ℝ, 0 ≤ s →
            ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ s).Nonempty
        · exact Or.inl hsurv
        · right; push Not at hsurv; obtain ⟨T, hT0, hTe⟩ := hsurv
          have hne : {s : ℝ | 0 ≤ s ∧
              (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ s = ∅}.Nonempty :=
            ⟨T, hT0, hTe⟩
          obtain ⟨s, ⟨hs0, hse⟩, hst⟩ := exists_lt_of_csInf_lt hne hlt
          obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
          exact ⟨q, ⟨hs0.trans hsq.le, hqt⟩, infectedSet_eq_empty_of_le hs0 hsq.le hse⟩
      · rintro (hsurv | ⟨q, ⟨hq0, hqt⟩, hqe⟩)
        · have hemp : {s : ℝ | 0 ≤ s ∧
              (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ s = ∅} = ∅ :=
            Set.eq_empty_of_forall_notMem fun s ⟨hs0, hse⟩ ↦ (hsurv s hs0).ne_empty hse
          rw [contactExtinctionTime_def, hemp, Real.sInf_empty]; exact ht
        · exact (contactExtinctionTime_le_of_infectedSet_eq_empty hq0 hqe).trans_lt hqt
    rw [heq]
    exact (measurableSet_globalSurvivalEvent G rate Set.univ).union <|
      MeasurableSet.iUnion fun q ↦ (measurableSet_nonempty_infectedSet G rate Set.univ
        (ft := fun _ ↦ (q.1 : ℝ)) measurable_const).compl

/-- Almost surely on any finite graph `G`, extinction by time `t ≥ 0` holds if and only if the
full-occupancy infected set at time `t` is empty, simultaneously for all `t ≥ 0`. -/
theorem ae_contactExtinctionTime_le_iff [Finite V] (G : SimpleGraph V) (rate : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ t : ℝ, 0 ≤ t →
      (contactExtinctionTime G rate ω ≤ t ↔
        (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t = ∅) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hzero : contactGraphicalMeasure V (globalSurvivalEvent G rate Set.univ) = 0 := by
    have hr : (contactGraphicalMeasure V).real (globalSurvivalEvent G rate Set.univ) = 0 := by
      simpa only [Finset.coe_univ] using
        (contactGraphicalMeasure_real_globalSurvivalEvent_eq_contactTheta G rate Finset.univ).trans
          (contactTheta_eq_zero_of_finite G rate Finset.univ)
    exact (ENNReal.toReal_eq_zero_iff _).mp hr |>.resolve_right (measure_ne_top _ _)
  have hae_ext : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∃ T : ℝ, 0 ≤ T ∧ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ T = ∅ := by
    have hnot : ∀ᵐ ω ∂(contactGraphicalMeasure V), ω ∉ globalSurvivalEvent G rate Set.univ := by
      rw [ae_iff]; convert hzero using 2; ext ω; simp
    filter_upwards [hnot] with ω hω
    simp only [mem_globalSurvivalEvent_iff, not_forall, Set.not_nonempty_iff_eq_empty] at hω
    obtain ⟨T, hT0, hTe⟩ := hω; exact ⟨T, hT0, hTe⟩
  filter_upwards [hae_ext, ae_nonexplosive_contactGraphicalMeasure] with ω hex hlim t ht
  refine ⟨fun hle ↦ ?_, contactExtinctionTime_le_of_infectedSet_eq_empty ht⟩
  by_contra hne
  obtain ⟨v, u, hu, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hgt_ex : ∃ n : ℕ, t < recoveryArrival v n ω := by
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp (hlim (.inl v)) (t + 1).toNNReal).exists
    have hm' : t + 1 ≤ (arrival streamCoord m (ω (.inl v)) : ℝ) :=
      (Real.le_coe_toNNReal (t + 1)).trans (by exact_mod_cast hm)
    have hval : recoveryArrival v m ω = (arrival streamCoord (m + 1) (ω (.inl v)) : ℝ) := by
      rw [recoveryArrival_def, streamArrival_def, ite_eq_left one_pos, div_one,
        coe_arrival_streamCoord]
    have hmono : (arrival streamCoord m (ω (.inl v)) : ℝ) ≤
        (arrival streamCoord (m + 1) (ω (.inl v)) : ℝ) := by
      rw [coe_arrival_streamCoord, coe_arrival_streamCoord]
      exact monotone_streamPartialSum (ω (.inl v)) (Nat.le_succ m)
    exact ⟨m, by linarith⟩
  classical
  let k : ℕ := Nat.find hgt_ex
  have hk_gt : t < recoveryArrival v k ω := Nat.find_spec hgt_ex
  let t' : ℝ := (t + recoveryArrival v k ω) / 2
  have hfree : (canonicalHarrisEnv rate ω).IsRecoveryFree v t t' :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ ⟨h1, h2⟩ hτ ↦ by
      obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω v τ).mp hτ
      rcases lt_or_ge m k with hmk | hkm
      · exact hp.not_mem_recoveries_right
          ⟨m, le_antisymm (not_lt.mp (Nat.find_min hgt_ex hmk)) h1⟩
      · have hge : recoveryArrival v k ω ≤ recoveryArrival v m ω :=
          monotone_streamArrival 1 (ω (.inl v)) hkm
        dsimp only [t'] at h2; linarith
  have hv_mem : v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t' :=
    ⟨u, hu, hp.trans (.residence (by dsimp only [t']; linarith) hfree)⟩
  rw [infectedSet_eq_empty_of_contactExtinctionTime_lt hex
    (hle.trans_lt (by dsimp only [t']; linarith))] at hv_mem
  exact hv_mem

/-- On any finite graph `G`, the strict upper-tail probability `P(τ_G > t)` for `t ≥ 0` equals
`contactSemigroup G rate t contactSurvObs Finset.univ`. -/
theorem prob_lt_contactExtinctionTime_eq_contactSemigroup [Fintype V] (G : SimpleGraph V)
    (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (contactGraphicalMeasure V).real {ω | t < contactExtinctionTime G rate ω} =
      contactSemigroup G rate t contactSurvObs Finset.univ := by
  have hae : {ω | t < contactExtinctionTime G rate ω} =ᵐ[contactGraphicalMeasure V]
      {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t).Nonempty} := by
    filter_upwards [ae_contactExtinctionTime_le_iff G rate] with ω hω
    rw [← not_le, hω t ht, Set.nonempty_iff_ne_empty]
  rw [measureReal_def, measure_congr hae, ← measureReal_def]
  simpa only [Finset.coe_univ] using
    contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup G rate Finset.univ ht

/-- On any finite graph `G`, the cumulative distribution probability `P(τ_G ≤ t)` for `t ≥ 0`
equals `1 - contactSemigroup G rate t contactSurvObs Finset.univ`. -/
theorem prob_contactExtinctionTime_le_eq_one_sub [Fintype V] (G : SimpleGraph V)
    (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (contactGraphicalMeasure V).real {ω | contactExtinctionTime G rate ω ≤ t} =
      1 - contactSemigroup G rate t contactSurvObs Finset.univ := by
  have hmeas : MeasurableSet {ω | contactExtinctionTime G rate ω ≤ t} :=
    measurableSet_le (measurable_contactExtinctionTime G rate) measurable_const
  have hsum := measureReal_compl (μ := contactGraphicalMeasure V) hmeas
  rw [show {ω | contactExtinctionTime G rate ω ≤ t}ᶜ = {ω | t < contactExtinctionTime G rate ω}
      from by ext ω; simp, probReal_univ,
    prob_lt_contactExtinctionTime_eq_contactSemigroup G rate ht] at hsum
  linarith

/-- On any finite graph `G` and any infection rate `rate : ℝ`, the full-occupancy survival
function `t ↦ contactSemigroup G rate t contactSurvObs Finset.univ` is integrable on `(0, ∞)`. -/
theorem integrableOn_contactSemigroup_univ [Fintype V] (G : SimpleGraph V) (rate : ℝ) :
    IntegrableOn (fun t ↦ contactSemigroup G rate t contactSurvObs Finset.univ)
      (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨δ, ⟨_, hδ1⟩, _, hbd⟩ := exists_contactSemigroup_one_contactSurvObs_le G rate
  let r : ℝ := max (1 - δ) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt (by linarith) (by norm_num)
  refine ((integrableOn_exp_mul_Ioi (Real.log_neg hr_pos hr_lt) 0).const_mul r⁻¹).mono'
    (continuous_jumpSemigroup_eval (contactJumpRate G rate) contactSurvObs
      Finset.univ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (contactSemigroup_contactSurvObs_nonneg G rate ht.le _)]
  calc contactSemigroup G rate t contactSurvObs Finset.univ
      ≤ r ^ ⌊t⌋₊ := (hbd Finset.univ ht.le).trans
          (pow_le_pow_left₀ (sub_nonneg.mpr hδ1) (le_max_left _ _) ⌊t⌋₊)
    _ = r ^ (⌊t⌋₊ : ℝ) := (Real.rpow_natCast r ⌊t⌋₊).symm
    _ ≤ r ^ (t - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le (Nat.sub_one_lt_floor t).le
    _ = Real.exp (Real.log r * (t - 1)) := Real.rpow_def_of_pos hr_pos (t - 1)
    _ = Real.exp (-Real.log r) * Real.exp (Real.log r * t) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = r⁻¹ * Real.exp (Real.log r * t) := by rw [Real.exp_neg, Real.exp_log hr_pos]

/-- Integrability of `contactExtinctionTime G rate` under `contactGraphicalMeasure V` on every
finite graph `G`. -/
theorem integrable_contactExtinctionTime [Finite V] (G : SimpleGraph V) (rate : ℝ) :
    Integrable (contactExtinctionTime G rate) (contactGraphicalMeasure V) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hm := measurable_contactExtinctionTime G rate
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (contactExtinctionTime_nonneg G rate)),
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (contactExtinctionTime_nonneg G rate))
      hm.aemeasurable]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      contactGraphicalMeasure V {ω | t < contactExtinctionTime G rate ω} =
        ENNReal.ofReal (contactSemigroup G rate t contactSurvObs Finset.univ) := fun t ht ↦ by
    rw [← prob_lt_contactExtinctionTime_eq_contactSemigroup G rate ht.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  exact (integrableOn_contactSemigroup_univ G rate).lintegral_lt_top

/-- Layer-cake identity: on any finite graph `G`, the expectation of `contactExtinctionTime G rate`
under `contactGraphicalMeasure V` equals `contactExpectedExtinctionTime G rate`. -/
theorem integral_contactExtinctionTime_eq [Fintype V] (G : SimpleGraph V) (rate : ℝ) :
    ∫ ω, contactExtinctionTime G rate ω ∂(contactGraphicalMeasure V) =
      contactExpectedExtinctionTime G rate := by
  rw [(integrable_contactExtinctionTime G rate).integral_eq_integral_meas_lt
    (ae_of_all _ (contactExtinctionTime_nonneg G rate)), contactExpectedExtinctionTime_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    prob_lt_contactExtinctionTime_eq_contactSemigroup G rate ht.le

/-- On an empty vertex type, `contactExpectedExtinctionTime G rate = 0`. -/
theorem contactExpectedExtinctionTime_eq_zero_of_isEmpty [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) (rate : ℝ) : contactExpectedExtinctionTime G rate = 0 := by
  rw [contactExpectedExtinctionTime_def, Finset.univ_eq_empty]; simp

/-- Spanning-subgraph monotonicity of `contactExpectedExtinctionTime`: if `G₁ ≤ G₂`, then
`contactExpectedExtinctionTime G₁ rate ≤ contactExpectedExtinctionTime G₂ rate`. -/
theorem contactExpectedExtinctionTime_mono_graph [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) (rate : ℝ) :
    contactExpectedExtinctionTime G₁ rate ≤ contactExpectedExtinctionTime G₂ rate :=
  setIntegral_mono_on (integrableOn_contactSemigroup_univ G₁ rate)
    (integrableOn_contactSemigroup_univ G₂ rate) measurableSet_Ioi fun _ ht ↦
    contactSemigroup_le_of_le contactSurvObs_mono hG le_rfl ht.le Finset.univ

/-- Injective graph homomorphism monotonicity of `contactExpectedExtinctionTime`: if `f : H →g G`
is injective between finite graphs, then `E[τ_H] ≤ E[τ_G]`. -/
theorem _root_.SimpleGraph.Hom.contactExpectedExtinctionTime_le_of_injective [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G) (hf : Function.Injective f) (rate : ℝ) :
    contactExpectedExtinctionTime H rate ≤ contactExpectedExtinctionTime G rate :=
  setIntegral_mono_on (integrableOn_contactSemigroup_univ H rate)
    (integrableOn_contactSemigroup_univ G rate) measurableSet_Ioi fun _ ht ↦
    (f.contactSemigroup_contactSurvObs_le_of_injective hf rate ht.le Finset.univ).trans
      (contactSurvObs_mono.contactSemigroup ht.le (Finset.subset_univ _))

/-- Universal lower bound `1 ≤ contactExpectedExtinctionTime G rate` on every nonempty finite
graph `G` and every infection rate `rate : ℝ`. -/
theorem one_le_contactExpectedExtinctionTime [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (rate : ℝ) : 1 ≤ contactExpectedExtinctionTime G rate := by
  let f : (⊥ : SimpleGraph Unit) →g G := ⟨fun _ ↦ Classical.arbitrary V, fun h ↦ False.elim h⟩
  simpa only [contactExpectedExtinctionTime_eq_one_of_unique (⊥ : SimpleGraph Unit) rate] using
    f.contactExpectedExtinctionTime_le_of_injective (fun _ _ _ ↦ Subsingleton.elim _ _) rate

/-- Positivity `0 < contactExpectedExtinctionTime G rate` on every nonempty finite graph `G`. -/
theorem contactExpectedExtinctionTime_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) (rate : ℝ) :
    0 < contactExpectedExtinctionTime G rate :=
  zero_lt_one.trans_le (one_le_contactExpectedExtinctionTime G rate)

end ExtinctionTimeBasic

/-! ### Attractiveness submultiplicativity, geometric tail bound, and exponential upper bound -/

section AttractivenessBounds

variable {V : Type*}

private lemma setIntegral_Ioi_le_geom {f : ℝ → ℝ} {a h C q : ℝ}
    (hh : 0 < h) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf_int : IntegrableOn f (Set.Ioi a) volume) (hf_nn : ∀ s, a < s → 0 ≤ f s)
    (hf_bd : ∀ (k : ℕ) (s : ℝ), a + (k : ℝ) * h < s → s ≤ a + ((k + 1 : ℕ) : ℝ) * h →
      f s ≤ C * q ^ k) :
    ∫ s in Set.Ioi a, f s ≤ h * C / (1 - q) := by
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h)
  have hcover : Set.Ioi a = ⋃ k : ℕ, I k := by
    ext s; simp only [Set.mem_Ioi, Set.mem_iUnion, I, Set.mem_Ioc]
    refine ⟨fun hs ↦ ?_, fun ⟨k, hk1, _⟩ ↦
      lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh.le)) hk1⟩
    rcases eq_or_lt_of_le (Nat.floor_le (div_pos (sub_pos.mpr hs) hh).le) with heq | hlt
    · have hfl_pos : 0 < ⌊(s - a) / h⌋₊ := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at heq
        linarith [div_pos (sub_pos.mpr hs) hh]
      refine ⟨⌊(s - a) / h⌋₊ - 1, ?_, by
        rw [Nat.sub_add_cancel hfl_pos, heq, div_mul_cancel₀ (s - a) hh.ne']; linarith⟩
      have hmul := mul_lt_mul_of_pos_right
        (show ((⌊(s - a) / h⌋₊ - 1 : ℕ) : ℝ) < (⌊(s - a) / h⌋₊ : ℝ) by
          exact_mod_cast Nat.sub_lt hfl_pos one_pos) hh
      rw [heq, div_mul_cancel₀ (s - a) hh.ne'] at hmul; linarith
    · exact ⟨⌊(s - a) / h⌋₊, by linarith [(lt_div_iff₀ hh).mp hlt], by
        have := (div_le_iff₀ hh).mp (Nat.lt_floor_add_one ((s - a) / h)).le
        push_cast; linarith⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦
    Set.disjoint_left.mpr fun s hi hj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := mul_le_mul_of_nonneg_right (show ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) by
          exact_mod_cast Nat.succ_le_of_lt hlt) hh.le
        linarith [hi.2, hj.1]
      · have := mul_le_mul_of_nonneg_right (show ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) by
          exact_mod_cast Nat.succ_le_of_lt hgt) hh.le
        linarith [hj.2, hi.1]
  have hpiece (k : ℕ) : ∫ s in I k, f s ≤ h * C * q ^ k := by
    have hconst : ∫ _ in I k, (C * q ^ k) = h * C * q ^ k := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        show (a + ((k + 1 : ℕ) : ℝ) * h) - (a + (k : ℝ) * h) = h by push_cast; ring,
        ENNReal.toReal_ofReal hh.le]; ring
    exact (setIntegral_mono_on (hf_int.mono_set (hcover ▸ Set.subset_iUnion I k))
      (integrableOn_const (by simp)) measurableSet_Ioc
      fun s hs ↦ hf_bd k s hs.1 hs.2).trans_eq hconst
  have hgeom : Summable (fun k : ℕ ↦ h * C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (h * C)
  have hsumm : Summable (fun k : ℕ ↦ ∫ s in I k, f s) :=
    Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      hf_nn s (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh.le)) hs.1))
      hpiece hgeom
  rw [hcover, integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj (hcover ▸ hf_int)]
  calc ∑' k : ℕ, ∫ s in I k, f s
      ≤ ∑' k : ℕ, h * C * q ^ k := hsumm.tsum_le_tsum hpiece hgeom
    _ = (h * C) * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = h * C / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Submultiplicativity of full-occupancy survival on finite graphs: for `s, t ≥ 0`,
$(P_{s + t}^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(V) \le
(P_s^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(V) \,
(P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(V)$. -/
theorem contactSemigroup_univ_add_le [Fintype V] (G : SimpleGraph V) (rate : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    contactSemigroup G rate (s + t) contactSurvObs Finset.univ ≤
      contactSemigroup G rate s contactSurvObs Finset.univ *
        contactSemigroup G rate t contactSurvObs Finset.univ := by
  rw [contactSemigroup_add]
  let q : ℝ := contactSemigroup G rate t contactSurvObs Finset.univ
  have hle (η : Finset V) :
      contactSemigroup G rate t contactSurvObs η ≤ (q • contactSurvObs) η := by
    by_cases hη : η.Nonempty
    · simp only [Pi.smul_apply, smul_eq_mul, contactSurvObs_of_nonempty hη, mul_one, q]
      exact contactSurvObs_mono.contactSemigroup ht (Finset.subset_univ η)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hη, contactSemigroup_empty, contactSurvObs_empty,
        Pi.smul_apply, smul_eq_mul, contactSurvObs_empty, mul_zero]
  refine (contactSemigroup_mono_fun G rate hs hle Finset.univ).trans_eq ?_
  rw [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def, mul_comm]

/-- Iterated geometric survival upper bound on finite graphs: for `t ≥ 0` and `k : ℕ`,
$(P_{k t}^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(V) \le
((P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(V))^k$. -/
theorem contactSemigroup_univ_nat_mul_le [Fintype V] (G : SimpleGraph V) (rate : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    contactSemigroup G rate ((k : ℝ) * t) contactSurvObs Finset.univ ≤
      (contactSemigroup G rate t contactSurvObs Finset.univ) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, contactSemigroup_zero, pow_zero]
    exact contactSurvObs_le_one Finset.univ
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (contactSemigroup_univ_add_le G rate (mul_nonneg (Nat.cast_nonneg k) ht) ht).trans
      (mul_le_mul_of_nonneg_right ih (contactSemigroup_contactSurvObs_nonneg G rate ht Finset.univ))

/-- Attractiveness geometric domination bound: on any nonempty finite graph `G` and any `t ≥ 0`,
$\mathbb{P}(\tau_G \le t) \le t / \mathbb{E}[\tau_G]$. -/
theorem prob_contactExtinctionTime_le_le_div_expected [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (contactGraphicalMeasure V).real {ω | contactExtinctionTime G rate ω ≤ t} ≤
      t / contactExpectedExtinctionTime G rate := by
  rw [prob_contactExtinctionTime_le_eq_one_sub G rate ht,
    le_div_iff₀ (contactExpectedExtinctionTime_pos G rate)]
  let q : ℝ := contactSemigroup G rate t contactSurvObs Finset.univ
  change (1 - q) * contactExpectedExtinctionTime G rate ≤ t
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hq_eq : q = 1 := by
      dsimp only [q]; rw [contactSemigroup_zero, contactSurvObs_of_nonempty Finset.univ_nonempty]
    rw [hq_eq]; simp
  · by_cases hq_eq : q = 1
    · rw [hq_eq, sub_self, zero_mul]; exact ht_pos.le
    · have hq_lt : q < 1 :=
        lt_of_le_of_ne (contactSemigroup_contactSurvObs_le_one G rate ht Finset.univ) hq_eq
      have hE_le : contactExpectedExtinctionTime G rate ≤ t / (1 - q) := by
        rw [contactExpectedExtinctionTime_def]
        simpa only [mul_one] using setIntegral_Ioi_le_geom (C := 1) ht_pos
          (contactSemigroup_contactSurvObs_nonneg G rate ht Finset.univ) hq_lt
          (integrableOn_contactSemigroup_univ G rate)
          (fun s hs ↦ contactSemigroup_contactSurvObs_nonneg G rate hs.le Finset.univ)
          (fun k s hs _ ↦ by
            rw [zero_add] at hs
            simpa only [one_mul] using
              (contactSemigroup_contactSurvObs_anti G rate
                (mul_nonneg (Nat.cast_nonneg k) ht_pos.le) hs.le Finset.univ).trans
                (contactSemigroup_univ_nat_mul_le G rate ht_pos.le k))
      have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
      calc (1 - q) * contactExpectedExtinctionTime G rate
          ≤ (1 - q) * (t / (1 - q)) := mul_le_mul_of_nonneg_left hE_le h1q.le
        _ = t := mul_div_cancel₀ t h1q.ne'

/-- Universal exponential upper bound on the expected extinction time: on any finite simple graph
`G = (V, E)` and any `rate ≥ 0`,
$\mathbb{E}_{G, \lambda}[\tau_G] \le \exp(|V| + 2 \lambda |E|)$. -/
theorem contactExpectedExtinctionTime_le_exp_card_add_two_mul [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {rate : ℝ} (hrate : 0 ≤ rate) :
    contactExpectedExtinctionTime G rate ≤
      Real.exp ((Fintype.card V : ℝ) + 2 * rate * (G.edgeFinset.card : ℝ)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [contactExpectedExtinctionTime_eq_zero_of_isEmpty]; exact (Real.exp_pos _).le
  · classical
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let S_rec : Finset (ContactStreamIndex V) := Finset.univ.image Sum.inl
    let S_arr : Finset (ContactStreamIndex V) :=
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).image Sum.inr
    let S : Finset (ContactStreamIndex V) := S_rec ∪ S_arr
    let F : ContactStreamIndex V → Set (ℕ → ℝ)
      | .inl _ => (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Iic 1
      | .inr _ => (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi rate
    let E : Set (ContactGraphicalSample V) := (S : Set (ContactStreamIndex V)).pi F
    have hE_sub : E ⊆ {ω | contactExtinctionTime G rate ω ≤ 1} := by
      intro ω hω
      refine contactExtinctionTime_le_of_infectedSet_eq_empty zero_le_one ?_
      by_contra hne
      obtain ⟨_, _, _, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hno_rec (x : V) (hfree : (canonicalHarrisEnv rate ω).IsRecoveryFree x 0 1) : False := by
        have hmem : Sum.inl x ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
        have hval : recoveryArrival x 0 ω = max (ω (.inl x) 0) 0 := by
          simp [recoveryArrival_def, streamArrival_def, streamPartialSum_succ,
            streamPartialSum_zero]
        exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree (recoveryArrival x 0 ω)
          (hval ▸ ⟨le_max_right _ _, max_le (hω (.inl x) hmem) zero_le_one⟩) ⟨0, rfl⟩
      have hno_arr (x y : V) (m : ℝ) (hm1 : m ≤ 1)
          (harr : (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y m) : False := by
        rcases (hasActiveArrow_canonicalHarrisEnv_iff G rate ω x y m).mp harr with
          ⟨hadj, hrpos, n, rfl⟩
        have hmem : Sum.inr (x, y) ∈ S := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
        have h0le := monotone_streamArrival rate (ω (.inr (x, y))) (Nat.zero_le n)
        have h1lt : 1 < streamArrival rate 0 (ω (.inr (x, y))) := by
          rw [streamArrival_def, ite_eq_left hrpos, streamPartialSum_succ, streamPartialSum_zero,
            zero_add, one_lt_div hrpos]
          exact lt_max_of_lt_left (hω (.inr (x, y)) hmem)
        linarith
      cases hp with
      | residence _ hfree => exact hno_rec _ hfree
      | arrowStep _ hm1 _ harr _ => exact hno_arr _ _ _ hm1 harr
    have hF_meas (i : ContactStreamIndex V) : MeasurableSet (F i) := by
      rcases i with _ | _ <;> [exact measurable_pi_apply 0 measurableSet_Iic;
        exact measurable_pi_apply 0 measurableSet_Ioi]
    have hdisj : Disjoint S_rec S_arr := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rcases Finset.mem_image.mp hi1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
    have hrec_prob (u : V) : poissonStreamMeasure (F (.inl u)) =
        ENNReal.ofReal (1 - Real.exp (-1)) := by
      rw [show F (.inl u) = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Iic 1 from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic, poissonStreamMeasure_def,
        Measure.infinitePi_map_eval]
      have hcomp := measure_compl (μ := expMeasure 1) (s := Set.Iic (1 : ℝ))
        measurableSet_Iic (measure_ne_top _ _)
      rw [Set.compl_Iic, measure_univ, measure_Ioi_expMeasure one_pos, ite_eq_left zero_le_one,
        one_mul] at hcomp
      have h1 : expMeasure 1 (Set.Iic 1) = 1 - ENNReal.ofReal (Real.exp (-1)) :=
        ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by
          rw [add_comm, hcomp, tsub_add_cancel_of_le (by
            rw [← measure_univ (μ := expMeasure 1)]; exact measure_mono (Set.subset_univ _))])
      rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    have harr_prob (p : V × V) : poissonStreamMeasure (F (.inr p)) =
        ENNReal.ofReal (Real.exp (-rate)) := by
      rw [show F (.inr p) = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi rate from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, poissonStreamMeasure_def,
        Measure.infinitePi_map_eval, measure_Ioi_expMeasure one_pos, ite_eq_left hrate, one_mul]
    have hcard_arr : S_arr.card = 2 * G.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      have hfilt : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card =
          ∑ v : V, G.degree v := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun v _ ↦ by
          rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
      rw [hfilt, G.sum_degrees_eq_twice_card_edges]
      congr 1; apply congrArg Finset.card; ext e; simp
    have h1e_nn : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have hE_prob : (contactGraphicalMeasure V).real E =
        (1 - Real.exp (-1)) ^ Fintype.card V * (Real.exp (-rate)) ^ (2 * G.edgeFinset.card) := by
      rw [measureReal_def, contactGraphicalMeasure_def,
        Measure.infinitePi_pi _ fun i _ ↦ hF_meas i, Finset.prod_union hdisj]
      have hp1 : ∏ i ∈ S_rec, poissonStreamMeasure (F i) =
          ENNReal.ofReal ((1 - Real.exp (-1)) ^ Fintype.card V) := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (1 - Real.exp (-1))) fun i hi ↦ by
              rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩; exact hrec_prob u,
          Finset.prod_const, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_univ, ENNReal.ofReal_pow h1e_nn]
      have hp2 : ∏ i ∈ S_arr, poissonStreamMeasure (F i) =
          ENNReal.ofReal ((Real.exp (-rate)) ^ (2 * G.edgeFinset.card)) := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (Real.exp (-rate))) fun i hi ↦ by
              rcases Finset.mem_image.mp hi with ⟨p, _, rfl⟩; exact harr_prob p,
          Finset.prod_const, hcard_arr, ENNReal.ofReal_pow (Real.exp_nonneg _)]
      rw [hp1, hp2, ← ENNReal.ofReal_mul (pow_nonneg h1e_nn _),
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg h1e_nn _) (pow_nonneg (Real.exp_nonneg _) _))]
    have hexp_le : Real.exp (-1) ≤ 1 - Real.exp (-1) := by
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
      linarith
    have hlower : Real.exp (-((Fintype.card V : ℝ) + 2 * rate * (G.edgeFinset.card : ℝ))) ≤
        (contactGraphicalMeasure V).real {ω | contactExtinctionTime G rate ω ≤ 1} := by
      calc Real.exp (-((Fintype.card V : ℝ) + 2 * rate * (G.edgeFinset.card : ℝ)))
          = (Real.exp (-1)) ^ Fintype.card V * (Real.exp (-rate)) ^ (2 * G.edgeFinset.card) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; push_cast; ring
        _ ≤ (1 - Real.exp (-1)) ^ Fintype.card V *
              (Real.exp (-rate)) ^ (2 * G.edgeFinset.card) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le _) (pow_nonneg (Real.exp_nonneg _) _)
        _ = (contactGraphicalMeasure V).real E := hE_prob.symm
        _ ≤ (contactGraphicalMeasure V).real {ω | contactExtinctionTime G rate ω ≤ 1} :=
            measureReal_mono hE_sub
    have h1 := hlower.trans (prob_contactExtinctionTime_le_le_div_expected G rate zero_le_one)
    rw [le_div_iff₀ (contactExpectedExtinctionTime_pos G rate), Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h1
    exact h1

end AttractivenessBounds

/-! ### Asymptotic memorylessness and convergence in distribution to `Exp(1)` -/

section ExponentialLimitLaw

private lemma integral_infectedFinset_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (rate : ℝ) (f : Finset V → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    contactSemigroup G rate u f Finset.univ =
      ∑ A : Finset V, (contactGraphicalMeasure V).real
        {ω | (Finset.univ.filter fun v ↦
            @decide (v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ u)
              (Classical.propDecidable _)) = A} * f A := by
  classical
  let X : ContactGraphicalSample V → Finset V := fun ω ↦
    Finset.univ.filter fun v ↦
      @decide (v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ u)
        (Classical.propDecidable _)
  have hX_meas (A : Finset V) : MeasurableSet {ω | X ω = A} := by
    have heq : {ω | X ω = A} = ⋂ v : V, if v ∈ A then
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ u}
      else {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ u}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, X, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact forall_congr' fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
    rw [heq]
    exact MeasurableSet.iInter fun v ↦ by
      split_ifs
      · exact measurableSet_mem_infectedSet G rate Set.univ v (ft := fun _ ↦ u) measurable_const
      · exact (measurableSet_mem_infectedSet G rate Set.univ v
          (ft := fun _ ↦ u) measurable_const).compl
  have hpoint (ω : ContactGraphicalSample V) :
      f (X ω) = ∑ A : Finset V, Set.indicator {ω' | X ω' = A} (fun _ ↦ f A) ω := by
    rw [Finset.sum_eq_single (X ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | X ω' = X ω} from rfl)]
    · intro A _ hA; exact Set.indicator_of_notMem (show ω ∉ {ω' | X ω' = A} from hA.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← integral_canonicalHarrisEnv_eq_contactSemigroup G rate f Finset.univ hu]
  simp only [Finset.coe_univ]
  change ∫ ω, f (X ω) ∂(contactGraphicalMeasure V) = _
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun A _ ↦ (integrable_const (f A)).indicator (hX_meas A)]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [integral_indicator (hX_meas A), setIntegral_const, smul_eq_mul]

/-- Approximate memorylessness inequality for full-occupancy survival on a finite graph: if every
nonempty initial configuration `A` couples to full occupancy by time `a ≥ 0` except with
probability at most `ε`, then for all `u ≥ 0` and `v ≥ a`,
$S(u) S(v) - S(u + v) \le \varepsilon + (S(u) - S(u + a))$. -/
theorem contactSemigroup_univ_mul_sub_add_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (rate : ℝ) {a u v ε : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hav : a ≤ v)
    (hcoup : ∀ A : Set V, A.Nonempty →
      (contactGraphicalMeasure V).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate A a).Nonempty ∧
          (canonicalHarrisEnv rate ω).infectedSet G rate A a ≠
            (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ a} ≤ ε) :
    contactSemigroup G rate u contactSurvObs Finset.univ *
        contactSemigroup G rate v contactSurvObs Finset.univ -
      contactSemigroup G rate (u + v) contactSurvObs Finset.univ ≤
      ε + (contactSemigroup G rate u contactSurvObs Finset.univ -
        contactSemigroup G rate (u + a) contactSurvObs Finset.univ) := by
  classical
  have hε0 : 0 ≤ ε := measureReal_nonneg.trans (hcoup Set.univ Set.univ_nonempty)
  let p : Finset V → ℝ := fun A ↦ (contactGraphicalMeasure V).real
    {ω | (Finset.univ.filter fun x ↦
        @decide (x ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ u)
          (Classical.propDecidable _)) = A}
  let S (t : ℝ) : ℝ := contactSemigroup G rate t contactSurvObs Finset.univ
  let q (A : Finset V) (t : ℝ) : ℝ := contactSemigroup G rate t contactSurvObs A
  let N : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  have hSu : S u = ∑ A ∈ N, p A := by
    have h1 := integral_infectedFinset_eq_sum G rate contactSurvObs hu
    change S u = ∑ A : Finset V, p A * contactSurvObs A at h1
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A.Nonempty
    · rw [ite_eq_left hA, contactSurvObs_of_nonempty hA, mul_one]
    · rw [ite_eq_right hA, Finset.not_nonempty_iff_eq_empty.mp hA, contactSurvObs_empty, mul_zero]
  have hSadd (w : ℝ) : S (u + w) = ∑ A ∈ N, p A * q A w := by
    have h1 : S (u + w) = contactSemigroup G rate u (fun A ↦ q A w) Finset.univ := by
      dsimp only [S, q]; rw [contactSemigroup_add]
    rw [h1, integral_infectedFinset_eq_sum G rate (fun A ↦ q A w) hu, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A.Nonempty
    · rw [ite_eq_left hA]
    · rw [ite_eq_right hA, Finset.not_nonempty_iff_eq_empty.mp hA,
        show q ∅ w = 0 by dsimp only [q]; simp, mul_zero]
  have hstep (A : Finset V) (hA : A.Nonempty) : S v - q A v ≤ ε + (1 - q A a) := by
    have hv : 0 ≤ v := ha.trans hav
    let E1 := {ω : ContactGraphicalSample V |
      ((canonicalHarrisEnv rate ω).infectedSet G rate Set.univ v).Nonempty}
    let E2 := {ω : ContactGraphicalSample V |
      ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) v).Nonempty}
    let E3 := {ω : ContactGraphicalSample V |
      ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) a).Nonempty ∧
      (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) a ≠
        (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ a}
    let E4 := {ω : ContactGraphicalSample V |
      ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) a).Nonempty}ᶜ
    have hsub : E1 ⊆ E2 ∪ (E3 ∪ E4) := fun ω hω1 ↦ by
      by_cases hω2 : ω ∈ E2
      · exact Or.inl hω2
      · right
        by_cases hωa : ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) a).Nonempty
        · refine Or.inl ⟨hωa, fun heq ↦ hω2 ?_⟩
          change ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set V) v).Nonempty
          rw [HarrisEnv.infectedSet_eq_infectedSet_timeShift ha hav, heq,
            ← HarrisEnv.infectedSet_eq_infectedSet_timeShift ha hav]
          exact hω1
        · exact Or.inr hωa
    have hE1 : (contactGraphicalMeasure V).real E1 = S v := by
      simpa only [Finset.coe_univ] using
        contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup G rate Finset.univ hv
    have hE4 : (contactGraphicalMeasure V).real E4 = 1 - q A a := by
      rw [measureReal_compl (measurableSet_nonempty_infectedSet G rate (A : Set V)
        (ft := fun _ ↦ a) measurable_const), probReal_univ,
        contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup G rate A ha]
    have hle := (measureReal_mono (μ := contactGraphicalMeasure V) hsub).trans
      ((measureReal_union_le (μ := contactGraphicalMeasure V) E2 (E3 ∪ E4)).trans
        (add_le_add le_rfl (measureReal_union_le (μ := contactGraphicalMeasure V) E3 E4)))
    rw [hE1, contactGraphicalMeasure_real_nonempty_infectedSet_eq_contactSemigroup G rate A hv,
      hE4] at hle
    linarith [hcoup (A : Set V) hA]
  change S u * S v - S (u + v) ≤ ε + (S u - S (u + a))
  have hlhs : S u * S v - S (u + v) = ∑ A ∈ N, p A * (S v - q A v) := by
    rw [hSu, hSadd v, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : S u - S (u + a) = ∑ A ∈ N, p A * (1 - q A a) := by
    rw [hSu, hSadd a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_le : ∑ A ∈ N, p A * (S v - q A v) ≤ ∑ A ∈ N, p A * (ε + (1 - q A a)) :=
    Finset.sum_le_sum fun A hA ↦
      mul_le_mul_of_nonneg_left (hstep A (Finset.mem_filter.mp hA).2) measureReal_nonneg
  have hsplit : ∑ A ∈ N, p A * (ε + (1 - q A a)) = S u * ε + (S u - S (u + a)) := by
    rw [hrhs, hSu, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [mul_le_of_le_one_left hε0
    (contactSemigroup_contactSurvObs_le_one G rate hu Finset.univ)]

private lemma integral_Ioi_le_self_of_submul {g : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hg_mean : ∫ s in Set.Ioi (0 : ℝ), g s = 1)
    (hg_submul : ∀ s₁ s₂, 0 ≤ s₁ → 0 ≤ s₂ → g (s₁ + s₂) ≤ g s₁ * g s₂) :
    ∫ s in Set.Ioi u, g s ≤ g u := by
  have hpre : (fun s : ℝ ↦ s + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by ext s; simp
  have hmp : MeasurePreserving (MeasurableEquiv.addRight u) (volume.restrict (Set.Ioi 0))
      (volume.restrict (Set.Ioi u)) := by
    simpa only [MeasurableEquiv.coe_addRight, hpre] using
      (measurePreserving_add_right volume u).restrict_preimage (s := Set.Ioi u) measurableSet_Ioi
  rw [(hmp.integral_comp' g).symm]
  have hint_sh : IntegrableOn (fun s ↦ g (s + u)) (Set.Ioi 0) volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.addRight u).measurableEmbedding).mpr
      (hg_int.mono_set (Set.Ioi_subset_Ioi hu))
  calc ∫ s in Set.Ioi (0 : ℝ), g (s + u)
      ≤ ∫ s in Set.Ioi (0 : ℝ), g s * g u :=
        setIntegral_mono_on hint_sh (hg_int.mul_const (g u)) measurableSet_Ioi fun s hs ↦
          hg_submul s u hs.le hu
    _ = g u := by rw [integral_mul_const, hg_mean, one_mul]

private lemma abs_tail_sub_le_of_approx_memoryless {g : ℝ → ℝ} {d e : ℝ} (hd0 : 0 ≤ d) (he0 : 0 ≤ e)
    (hg_cont : Continuous g) (hg_nn : ∀ s, 0 ≤ s → 0 ≤ g s) (hg_le1 : ∀ s, 0 ≤ s → g s ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0)) (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hg_mean : ∫ s in Set.Ioi (0 : ℝ), g s = 1)
    (hg_submul : ∀ s₁ s₂, 0 ≤ s₁ → 0 ≤ s₂ → g (s₁ + s₂) ≤ g s₁ * g s₂)
    (hg_mem : ∀ s₁ s₂, 0 ≤ s₁ → d ≤ s₂ → g s₁ * g s₂ - g (s₁ + s₂) ≤ e + (g s₁ - g (s₁ + d)))
    (K : ℕ) {u : ℝ} (hu : d ≤ u) :
    |(1 - ∫ s in (0 : ℝ)..u, g s) - g u| ≤ 4 * (1 / 2 : ℝ) ^ K + 2 * (K : ℝ) * e + d := by
  let G : ℝ → ℝ := fun r ↦ 1 - ∫ s in (0 : ℝ)..r, g s
  have hG_eq (r : ℝ) (hr : 0 ≤ r) : G r = ∫ s in Set.Ioi r, g s := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 r ∪ Set.Ioi r := (Set.Ioc_union_Ioi_eq_Ioi hr).symm
    have hsum : 1 = (∫ s in Set.Ioc 0 r, g s) + ∫ s in Set.Ioi r, g s := by
      rw [← hg_mean, hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hr))]
    rw [show G r = 1 - ∫ s in Set.Ioc 0 r, g s by
      dsimp only [G]; rw [intervalIntegral.integral_of_le hr]]; linarith
  have hg2 : g 2 ≤ 1 / 2 := by
    have hconst : ∫ _ in Set.Ioc (0 : ℝ) 2, g 2 = 2 * g 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by norm_num)]
    have h1 : 2 * g 2 ≤ ∫ s in Set.Ioc (0 : ℝ) 2, g s := hconst ▸
      setIntegral_mono_on (integrableOn_const (by simp))
        (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
        fun s hs ↦ hg_anti hs.1.le (by norm_num) hs.2
    have h2 : ∫ s in Set.Ioc (0 : ℝ) 2, g s ≤ 1 := hg_mean ▸
      setIntegral_mono_set hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hg_nn s hs.le)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    linarith
  have hg_even (m : ℕ) : g (2 * (m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simpa using hg_le1 0 le_rfl
    | succ m ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
      exact (hg_submul (2 * (m : ℝ)) 2 (by positivity) (by norm_num)).trans
        (mul_le_mul ih hg2 (hg_nn 2 (by norm_num)) (by positivity))
  let R : ℝ := 2 * (K : ℝ)
  have hR0 : 0 ≤ R := by positivity
  have hGR_le : G R ≤ 4 * (1 / 2 : ℝ) ^ K := by
    rw [hG_eq R hR0]
    exact (setIntegral_Ioi_le_geom (a := R) (h := 2) (C := (1 / 2 : ℝ) ^ K) (q := 1 / 2)
      two_pos (by norm_num) (by norm_num) (hg_int.mono_set (Set.Ioi_subset_Ioi hR0))
      (fun s hs ↦ hg_nn s (hR0.trans hs.le)) fun k s hs _ ↦ by
        have heq : R + (k : ℝ) * 2 = 2 * ((K + k : ℕ) : ℝ) := by dsimp only [R]; push_cast; ring
        have h0 : 0 ≤ 2 * ((K + k : ℕ) : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg _)
        rw [heq] at hs
        exact (hg_anti h0 (h0.trans hs.le) hs.le).trans
          ((hg_even (K + k)).trans_eq (pow_add _ K k))).trans_eq (by ring)
  have hu0 : 0 ≤ u := hd0.trans hu
  have h1 : IntervalIntegrable (fun s ↦ g s * g u) volume 0 R :=
    (hg_cont.mul continuous_const).intervalIntegrable 0 R
  have h2 : IntervalIntegrable (fun s ↦ g (s + u)) volume 0 R :=
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 R
  have h3 : IntervalIntegrable (fun s ↦ g (s + d)) volume 0 R :=
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 R
  have hmem_int : ∫ s in (0 : ℝ)..R, (g s * g u - g (s + u)) ≤
      ∫ s in (0 : ℝ)..R, (e + (g s - g (s + d))) :=
    intervalIntegral.integral_mono_on hR0 (h1.sub h2)
      ((continuous_const.intervalIntegrable 0 R).add ((hg_cont.intervalIntegrable 0 R).sub h3))
      fun s hs ↦ hg_mem s u hs.1 hu
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_add_right, zero_add,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 R)
      ((hg_cont.intervalIntegrable 0 R).sub h3),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 R) h3,
    intervalIntegral.integral_comp_add_right, zero_add] at hmem_int
  have hshift_u : ∫ s in u..(R + u), g s ≤ G u := by
    rw [hG_eq u hu0, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set (hg_int.mono_set (Set.Ioi_subset_Ioi hu0))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hg_nn s (hu0.trans hs.le))
      (Eventually.of_forall fun s hs ↦ hs.1)
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 R)
    (hg_cont.intervalIntegrable (μ := volume) R (R + d))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 d)
    (hg_cont.intervalIntegrable (μ := volume) d (R + d))
  have htail_nn : 0 ≤ ∫ s in R..(R + d), g s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ hg_nn s (hR0.trans hs.1)
  have hhead_le : ∫ s in (0 : ℝ)..d, g s ≤ d :=
    (intervalIntegral.integral_mono_on hd0 (hg_cont.intervalIntegrable 0 d)
      (continuous_const.intervalIntegrable 0 d) fun s hs ↦ hg_le1 s hs.1).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one])
  have hGR_nn : 0 ≤ G R := hG_eq R hR0 ▸
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hg_nn s (hR0.trans hs.le)
  have hGu_le : G u ≤ g u :=
    hG_eq u hu0 ▸ integral_Ioi_le_self_of_submul hu0 hg_int hg_mean hg_submul
  have hmul_ge : g u - G R ≤ (1 - G R) * g u := by nlinarith [hg_le1 u hu0]
  have hη0 : 0 ≤ 4 * (1 / 2 : ℝ) ^ K + 2 * (K : ℝ) * e + d := by positivity
  rw [abs_le]; dsimp only [G, R] at *
  exact ⟨by linarith, by linarith⟩

private lemma abs_sub_exp_neg_of_submul_approx_memoryless
    {g : ℝ → ℝ} {d e t : ℝ} (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hdt : d ≤ t)
    (hg_cont : Continuous g) (hg_nn : ∀ s, 0 ≤ s → 0 ≤ g s) (hg_le1 : ∀ s, 0 ≤ s → g s ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0)) (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hg_mean : ∫ s in Set.Ioi (0 : ℝ), g s = 1)
    (hg_submul : ∀ s₁ s₂, 0 ≤ s₁ → 0 ≤ s₂ → g (s₁ + s₂) ≤ g s₁ * g s₂)
    (hg_mem : ∀ s₁ s₂, 0 ≤ s₁ → d ≤ s₂ → g s₁ * g s₂ - g (s₁ + s₂) ≤ e + (g s₁ - g (s₁ + d)))
    (K : ℕ) :
    |g t - Real.exp (-t)| ≤
      2 * (4 * (1 / 2 : ℝ) ^ K + 2 * (K : ℝ) * e + d) +
        Real.exp (-t) * (Real.exp d * d + |Real.exp d - 1|) := by
  let G : ℝ → ℝ := fun u ↦ 1 - ∫ s in (0 : ℝ)..u, g s
  let η : ℝ := 4 * (1 / 2 : ℝ) ^ K + 2 * (K : ℝ) * e + d
  have hη0 : 0 ≤ η := by dsimp only [η]; positivity
  have hη_bound (u : ℝ) (hu : d ≤ u) : |G u - g u| ≤ η :=
    abs_tail_sub_le_of_approx_memoryless hd0 he0 hg_cont hg_nn hg_le1 hg_anti hg_int hg_mean
      hg_submul hg_mem K hu
  have hG_deriv (u : ℝ) : HasDerivAt G (-g u) u :=
    ((hasDerivAt_const u (1 : ℝ)).fun_sub (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 u) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 u))
      hg_cont.continuousAt)).congr_deriv (by ring)
  let φ : ℝ → ℝ := fun u ↦ Real.exp u * G u
  have hφ_deriv (u : ℝ) : HasDerivAt φ (Real.exp u * (G u - g u)) u :=
    ((Real.hasDerivAt_exp u).mul (hG_deriv u)).congr_deriv (by ring)
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun u ↦ (hG_deriv u).continuousAt
  have hφ_diff : |φ t - φ d| ≤ η * Real.exp t := by
    rw [show φ t - φ d = ∫ u in d..t, Real.exp u * (G u - g u) from
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hφ_deriv u)
        ((Real.continuous_exp.mul (hG_cont.sub hg_cont)).intervalIntegrable d t)).symm]
    refine (intervalIntegral.abs_integral_le_integral_abs hdt).trans ?_
    have h2 : ∫ u in d..t, |Real.exp u * (G u - g u)| ≤ ∫ u in d..t, Real.exp u * η :=
      intervalIntegral.integral_mono_on hdt
        ((Real.continuous_exp.mul (hG_cont.sub hg_cont)).abs.intervalIntegrable d t)
        ((Real.continuous_exp.mul continuous_const).intervalIntegrable d t) fun u hu ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos u)]
          exact mul_le_mul_of_nonneg_left (hη_bound u hu.1) (Real.exp_nonneg u)
    have h3 : ∫ u in d..t, Real.exp u * η = η * (Real.exp t - Real.exp d) := by
      rw [intervalIntegral.integral_mul_const, integral_exp]; ring
    exact h2.trans (h3.trans_le (by nlinarith [Real.exp_pos d]))
  have hGd_bound : |G d - 1| ≤ d := by
    rw [show G d - 1 = -(∫ s in (0 : ℝ)..d, g s) by dsimp only [G]; ring, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hd0 fun s hs ↦ hg_nn s hs.1)]
    exact (intervalIntegral.integral_mono_on hd0 (hg_cont.intervalIntegrable 0 d)
      (continuous_const.intervalIntegrable 0 d) fun s hs ↦ hg_le1 s hs.1).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one])
  have hφd_bound : |φ d - 1| ≤ Real.exp d * d + |Real.exp d - 1| := by
    rw [show φ d - 1 = Real.exp d * (G d - 1) + (Real.exp d - 1) by dsimp only [φ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos d)]
    exact add_le_add (mul_le_mul_of_nonneg_left hGd_bound (Real.exp_nonneg d)) le_rfl
  have hGt_bound : |G t - Real.exp (-t)| ≤
      η + Real.exp (-t) * (Real.exp d * d + |Real.exp d - 1|) := by
    have hφt : |φ t - 1| ≤ η * Real.exp t + (Real.exp d * d + |Real.exp d - 1|) := by
      calc |φ t - 1| = |(φ t - φ d) + (φ d - 1)| := by ring_nf
        _ ≤ |φ t - φ d| + |φ d - 1| := abs_add_le _ _
        _ ≤ η * Real.exp t + (Real.exp d * d + |Real.exp d - 1|) := add_le_add hφ_diff hφd_bound
    have hmul := mul_le_mul_of_nonneg_left hφt (Real.exp_nonneg (-t))
    have hlhs : Real.exp (-t) * |φ t - 1| = |G t - Real.exp (-t)| := by
      conv_lhs => rw [← abs_of_pos (Real.exp_pos (-t)), ← abs_mul]
      congr 1; dsimp only [φ]
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one]
    have hrhs : Real.exp (-t) * (η * Real.exp t + (Real.exp d * d + |Real.exp d - 1|)) =
        η + Real.exp (-t) * (Real.exp d * d + |Real.exp d - 1|) := by
      rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rwa [hlhs, hrhs] at hmul
  calc |g t - Real.exp (-t)|
      = |(g t - G t) + (G t - Real.exp (-t))| := by ring_nf
    _ ≤ |g t - G t| + |G t - Real.exp (-t)| := abs_add_le _ _
    _ ≤ η + (η + Real.exp (-t) * (Real.exp d * d + |Real.exp d - 1|)) :=
        add_le_add (by rw [abs_sub_comm]; exact hη_bound t hdt) hGt_bound
    _ = 2 * η + Real.exp (-t) * (Real.exp d * d + |Real.exp d - 1|) := by ring

private lemma tendsto_exp_neg_of_submul_approx_memoryless
    (f : ℕ → ℝ → ℝ) (δ ε : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hε0 : ∀ n, 0 ≤ ε n)
    (hf_cont : ∀ n, Continuous (f n)) (hf_nn : ∀ n t, 0 ≤ t → 0 ≤ f n t)
    (hf_le1 : ∀ n t, 0 ≤ t → f n t ≤ 1) (hf_anti : ∀ n, AntitoneOn (f n) (Set.Ici 0))
    (hf_int : ∀ n, IntegrableOn (f n) (Set.Ioi 0) volume)
    (hf_mean : ∀ n, ∫ t in Set.Ioi (0 : ℝ), f n t = 1)
    (hf_submul : ∀ n s t, 0 ≤ s → 0 ≤ t → f n (s + t) ≤ f n s * f n t)
    (hf_mem : ∀ n s t, 0 ≤ s → δ n ≤ t →
      f n s * f n t - f n (s + t) ≤ ε n + (f n s - f n (s + δ n)))
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hε_tend : Tendsto ε atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ f n t) atTop (𝓝 (Real.exp (-t))) := by
  rw [Metric.tendsto_atTop]
  intro γ hγ
  have hpow : Tendsto (fun K : ℕ ↦ 8 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 8
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hpow).2 (γ / 2) (half_pos hγ)).exists
  have herr_tend : Tendsto (fun n ↦ 2 * (2 * (K : ℝ) * ε n + δ n) +
      Real.exp (-t) * (Real.exp (δ n) * δ n + |Real.exp (δ n) - 1|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 2 * (2 * (K : ℝ) * ε n + δ n)) atTop (𝓝 0) := by
      simpa using ((hε_tend.const_mul (2 * (K : ℝ))).add hδ_tend).const_mul 2
    have h2 : Tendsto (fun n ↦ Real.exp (δ n) * δ n) atTop (𝓝 0) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp hδ_tend).mul hδ_tend
    have h3 : Tendsto (fun n ↦ |Real.exp (δ n) - 1|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, Real.exp_zero, sub_self, abs_zero] using
        (((Real.continuous_exp.tendsto 0).comp hδ_tend).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    simpa using h1.add ((h2.add h3).const_mul (Real.exp (-t)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((((tendsto_order.mp hδ_tend).2 t ht).mono
    fun _ hn ↦ hn.le).and ((tendsto_order.mp herr_tend).2 (γ / 2) (half_pos hγ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hb := abs_sub_exp_neg_of_submul_approx_memoryless (hδ0 n) (hε0 n) (hN n hn).1
    (hf_cont n) (hf_nn n) (hf_le1 n) (hf_anti n) (hf_int n) (hf_mean n) (hf_submul n) (hf_mem n) K
  linarith [(hN n hn).2]

/-- Asymptotic exponential upper tail for normalized extinction times: if `a n = o(E[τ_{G n}])`
and every nonempty initial subset couples to full occupancy by time `a n` with failure probability
at most `ε n → 0`, then for every `t > 0`,
$\mathbb{P}(\tau_{G_n} / \mathbb{E}[\tau_{G_n}] > t) \to e^{-t}$. -/
theorem tendsto_prob_contactExtinctionTime_div_expected_gt
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) (rate : ℝ) (a ε : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun n ↦ a n / contactExpectedExtinctionTime (G n) rate) atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hcoup : ∀ n (A : Set (V n)), A.Nonempty →
      (contactGraphicalMeasure (V n)).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet (G n) rate A (a n)).Nonempty ∧
          (canonicalHarrisEnv rate ω).infectedSet (G n) rate A (a n) ≠
            (canonicalHarrisEnv rate ω).infectedSet (G n) rate Set.univ (a n)} ≤ ε n)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ (contactGraphicalMeasure (V n)).real
        {ω | t < contactExtinctionTime (G n) rate ω / contactExpectedExtinctionTime (G n) rate})
      atTop (𝓝 (Real.exp (-t))) := by
  let β (n : ℕ) : ℝ := contactExpectedExtinctionTime (G n) rate
  have hβ_pos (n : ℕ) : 0 < β n := contactExpectedExtinctionTime_pos (G n) rate
  let f (n : ℕ) (s : ℝ) : ℝ := contactSemigroup (G n) rate (s * β n) contactSurvObs Finset.univ
  have hprob_eq (n : ℕ) :
      (contactGraphicalMeasure (V n)).real
        {ω | t < contactExtinctionTime (G n) rate ω / β n} = f n t := by
    rw [show {ω | t < contactExtinctionTime (G n) rate ω / β n} =
        {ω | t * β n < contactExtinctionTime (G n) rate ω} from by
          ext ω; simp [lt_div_iff₀ (hβ_pos n)]]
    exact prob_lt_contactExtinctionTime_eq_contactSemigroup (G n) rate
      (mul_nonneg ht.le (hβ_pos n).le)
  have hf_mean (n : ℕ) : ∫ s in Set.Ioi (0 : ℝ), f n s = 1 := by
    have hcomp := integral_comp_mul_right_Ioi (a := (0 : ℝ))
      (fun u ↦ contactSemigroup (G n) rate u contactSurvObs Finset.univ) (hβ_pos n)
    simp only [zero_mul, smul_eq_mul] at hcomp
    rw [← contactExpectedExtinctionTime_def] at hcomp
    have : ∫ s in Set.Ioi (0 : ℝ), f n s = (β n)⁻¹ * β n := by simpa only [f, β] using hcomp
    rw [this, inv_mul_cancel₀ (hβ_pos n).ne']
  have hf_int (n : ℕ) : IntegrableOn (f n) (Set.Ioi 0) volume := by
    let h := fun u : ℝ ↦ contactSemigroup (G n) rate u contactSurvObs Finset.univ
    have hcomp := ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_contactSemigroup_univ (G n) rate)).comp_mul_right' (hβ_pos n).ne'
    have heq : (fun s : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) h (s * β n)) =
        Set.indicator (Set.Ioi (0 : ℝ)) (f n) := funext fun s ↦ by
      by_cases hs : 0 < s
      · rw [Set.indicator_of_mem (mul_pos hs (hβ_pos n)), Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem (fun hm ↦ hs ((mul_pos_iff_of_pos_right (hβ_pos n)).mp hm)),
          Set.indicator_of_notMem hs]
    rw [heq] at hcomp; exact (integrable_indicator_iff measurableSet_Ioi).mp hcomp
  exact (tendsto_exp_neg_of_submul_approx_memoryless f (fun n ↦ a n / β n) ε
    (fun n ↦ div_nonneg (ha_nonneg n) (hβ_pos n).le)
    (fun n ↦ measureReal_nonneg.trans (hcoup n Set.univ Set.univ_nonempty))
    (fun n ↦ (continuous_jumpSemigroup_eval (contactJumpRate (G n) rate) contactSurvObs
      Finset.univ).comp (continuous_id.mul continuous_const))
    (fun n s hs ↦ contactSemigroup_contactSurvObs_nonneg (G n) rate
      (mul_nonneg hs (hβ_pos n).le) Finset.univ)
    (fun n s hs ↦ contactSemigroup_contactSurvObs_le_one (G n) rate
      (mul_nonneg hs (hβ_pos n).le) Finset.univ)
    (fun n s₁ hs₁ _ _ h12 ↦ contactSemigroup_contactSurvObs_anti (G n) rate
      (mul_nonneg hs₁ (hβ_pos n).le) (mul_le_mul_of_nonneg_right h12 (hβ_pos n).le) Finset.univ)
    hf_int hf_mean
    (fun n s₁ s₂ hs₁ hs₂ ↦ by
      dsimp only [f]; rw [add_mul]
      exact contactSemigroup_univ_add_le (G n) rate
        (mul_nonneg hs₁ (hβ_pos n).le) (mul_nonneg hs₂ (hβ_pos n).le))
    (fun n s₁ s₂ hs₁ hs₂ ↦ by
      dsimp only [f] at hs₂ ⊢
      rw [add_mul, add_mul, div_mul_cancel₀ _ (hβ_pos n).ne']
      exact contactSemigroup_univ_mul_sub_add_le (G n) rate (ha_nonneg n)
        (mul_nonneg hs₁ (hβ_pos n).le) ((div_le_iff₀ (hβ_pos n)).mp hs₂) (hcoup n))
    ha_div hε ht).congr fun n ↦ (hprob_eq n).symm

/-- Pointwise CDF convergence of normalized extinction times `τ_{G n} / E[τ_{G n}]` to the unit
exponential law `expMeasure 1` at every `x : ℝ`. -/
theorem tendsto_cdf_contactExtinctionTime_div_expected
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) (rate : ℝ) (a ε : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun n ↦ a n / contactExpectedExtinctionTime (G n) rate) atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hcoup : ∀ n (A : Set (V n)), A.Nonempty →
      (contactGraphicalMeasure (V n)).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet (G n) rate A (a n)).Nonempty ∧
          (canonicalHarrisEnv rate ω).infectedSet (G n) rate A (a n) ≠
            (canonicalHarrisEnv rate ω).infectedSet (G n) rate Set.univ (a n)} ≤ ε n)
    (x : ℝ) :
    Tendsto (fun n ↦ cdf ((contactGraphicalMeasure (V n)).map
        (fun ω ↦ contactExtinctionTime (G n) rate ω / contactExpectedExtinctionTime (G n) rate)) x)
      atTop (𝓝 (cdf (expMeasure 1) x)) := by
  let X (n : ℕ) (ω : ContactGraphicalSample (V n)) : ℝ :=
    contactExtinctionTime (G n) rate ω / contactExpectedExtinctionTime (G n) rate
  have hX (n : ℕ) : Measurable (X n) := (measurable_contactExtinctionTime (G n) rate).div_const _
  have hcdf_eq (n : ℕ) : cdf ((contactGraphicalMeasure (V n)).map (X n)) x =
      (contactGraphicalMeasure (V n)).real {ω | X n ω ≤ x} :=
    Measure.cdf_map (contactGraphicalMeasure (V n)) (X n) (hX n).aemeasurable x
  change Tendsto (fun n ↦ cdf ((contactGraphicalMeasure (V n)).map (X n)) x) atTop _
  simp_rw [hcdf_eq]
  rw [cdf_expMeasure_eq one_pos x]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_le.mpr hx)]
    have heq (n : ℕ) : (contactGraphicalMeasure (V n)).real {ω | X n ω ≤ x} = 0 := by
      rw [show {ω | X n ω ≤ x} = ∅ from Set.eq_empty_of_forall_notMem fun ω h ↦ not_le.mpr
        (hx.trans_le (div_nonneg (contactExtinctionTime_nonneg (G n) rate ω)
          (contactExpectedExtinctionTime_pos (G n) rate).le)) h, measureReal_empty]
    simp_rw [heq]; exact tendsto_const_nhds
  · rw [ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self]
    have heq (n : ℕ) : (contactGraphicalMeasure (V n)).real {ω | X n ω ≤ 0} = 0 := by
      rw [show {ω | X n ω ≤ 0} = {ω | contactExtinctionTime (G n) rate ω ≤ 0} from by
          ext ω; simp [X, div_le_iff₀ (contactExpectedExtinctionTime_pos (G n) rate)],
        prob_contactExtinctionTime_le_eq_one_sub (G n) rate le_rfl, contactSemigroup_zero,
        contactSurvObs_of_nonempty Finset.univ_nonempty, sub_self]
    simp_rw [heq]; exact tendsto_const_nhds
  · rw [ite_eq_left hx.le, one_mul]
    have hcompl (n : ℕ) : (contactGraphicalMeasure (V n)).real {ω | X n ω ≤ x} =
        1 - (contactGraphicalMeasure (V n)).real {ω | x < X n ω} := by
      have hmeas : MeasurableSet {ω | X n ω ≤ x} := measurableSet_le (hX n) measurable_const
      have h1 := measureReal_compl (μ := contactGraphicalMeasure (V n)) hmeas
      rw [probReal_univ, show {ω | X n ω ≤ x}ᶜ = {ω | x < X n ω} from by ext ω; simp] at h1
      linarith
    simp_rw [hcompl]
    exact tendsto_const_nhds.sub
      (tendsto_prob_contactExtinctionTime_div_expected_gt G rate a ε ha_nonneg ha_div hε hcoup hx)

/-- Convergence in distribution of normalized extinction times `τ_{G n} / E[τ_{G n}]` to any
unit-rate exponential random variable `Z` under asymptotic memorylessness. -/
theorem tendstoInDistribution_contactExtinctionTime_div_expected
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) (rate : ℝ) (a ε : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun n ↦ a n / contactExpectedExtinctionTime (G n) rate) atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hcoup : ∀ n (A : Set (V n)), A.Nonempty →
      (contactGraphicalMeasure (V n)).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet (G n) rate A (a n)).Nonempty ∧
          (canonicalHarrisEnv rate ω).infectedSet (G n) rate A (a n) ≠
            (canonicalHarrisEnv rate ω).infectedSet (G n) rate Set.univ (a n)} ≤ ε n)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {Z : Ω' → ℝ} (hZ : HasLaw Z (expMeasure 1) Q) :
    TendstoInDistribution
      (fun n ω ↦ contactExtinctionTime (G n) rate ω / contactExpectedExtinctionTime (G n) rate)
      atTop Z (fun n ↦ contactGraphicalMeasure (V n)) Q := by
  refine TendstoInDistribution.of_tendsto_cdf
    (fun n ↦ ((measurable_contactExtinctionTime (G n) rate).div_const _).aemeasurable)
    hZ.aemeasurable fun x ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_cdf_contactExtinctionTime_div_expected G rate a ε ha_nonneg ha_div hε hcoup x

end ExponentialLimitLaw

/-! ### Exact single-vertex law and non-vacuity witnesses -/

section Witnesses

variable {V : Type*}

/-- Exact extinction-time CDF on a single-vertex graph (`Unique V`): for every `t ≥ 0` and every
infection rate `rate : ℝ`, $\mathbb{P}(\tau_G \le t) = 1 - e^{-t}$. -/
theorem prob_contactExtinctionTime_le_of_unique [Unique V] (G : SimpleGraph V) (rate : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (contactGraphicalMeasure V).real {ω | contactExtinctionTime G rate ω ≤ t} =
      1 - Real.exp (-t) := by
  have hbot : G = ⊥ := by ext u v; rw [Subsingleton.elim u v]; simp
  subst hbot
  have huniv : (Finset.univ : Finset V) = {default} := by
    ext x; simp [Subsingleton.elim x default]
  rw [prob_contactExtinctionTime_le_eq_one_sub (⊥ : SimpleGraph V) rate ht]
  have hq : contactJumpRate (⊥ : SimpleGraph V) rate = contactJumpRate (⊥ : SimpleGraph V) 0 := by
    classical ext ξ η; simp [contactJumpRate_def]
  have hsem : contactSemigroup (⊥ : SimpleGraph V) rate t contactSurvObs Finset.univ =
      contactSemigroup (⊥ : SimpleGraph V) 0 t contactSurvObs Finset.univ := by
    simp only [contactSemigroup_def, hq]
  rw [hsem, ← exhaustionSurvProb_eq_contactSemigroup (⊥ : SimpleGraph V) 0 ht Finset.univ,
    huniv, ← exhaustionSurvProbVert_apply,
    exhaustionSurvProbVert_eq_exp_neg_of_nonpos (⊥ : SimpleGraph V) le_rfl ht default]

/-- Exact unit-exponential law witness: on any single-vertex graph (`Unique V`) and for every
infection rate `rate : ℝ`, `contactExtinctionTime G rate` has law `expMeasure 1`. -/
theorem hasLaw_contactExtinctionTime_unique [Unique V] (G : SimpleGraph V) (rate : ℝ) :
    HasLaw (contactExtinctionTime G rate) (expMeasure 1) (contactGraphicalMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable (contactExtinctionTime G rate) := measurable_contactExtinctionTime G rate
  refine ⟨hm.aemeasurable, ?_⟩
  have _ : IsProbabilityMeasure ((contactGraphicalMeasure V).map (contactExtinctionTime G rate)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map (contactGraphicalMeasure V) (contactExtinctionTime G rate) hm.aemeasurable x,
    cdf_expMeasure_eq one_pos x]
  change (contactGraphicalMeasure V).real {ω | contactExtinctionTime G rate ω ≤ x} = _
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, one_mul, prob_contactExtinctionTime_le_of_unique G rate hx]
  · rw [ite_eq_right hx, show {ω | contactExtinctionTime G rate ω ≤ x} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω h ↦ not_le.mpr
        ((not_le.mp hx).trans_le (contactExtinctionTime_nonneg G rate ω)) h, measureReal_empty]

end Witnesses

end ProbabilityTheory
