module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.Ballot
public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.MixedPoisson
public import PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.PoissonBridge

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Finite-Time Zero-Reserve Cramér–Takács–Seal Ruin Formula and Stop-Loss Connection

This module proves the classical finite-time zero-reserve Cramér–Takács–Seal ruin formula and its
stop-loss premium representation for homogeneous compound Poisson risk processes, extends them to
scaled-interarrival mixed Poisson Cox processes with a concrete non-vacuity witness, and re-exports
the deterministic continuous Takács ballot theorem
(`PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.Ballot`), the Poisson
simplex-to-uniform and stop-loss bridges
(`PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.PoissonBridge`), and the time-changed
Lefèvre–Picard mixed Poisson generalization
(`PaperLib.Probability.Renewal.FiniteTimeZeroReserveRuin.MixedPoisson`):

1. **Homogeneous compound Poisson risk processes**: for `λ > 0`, `c > 0`, `T > 0`, and nonnegative
   i.i.d. claims `U` independent of `Exp(λ)` inter-arrivals,
   * `N(T)` has Poisson law `poissonMeasure (λ.toNNReal * T.toNNReal)`
     (`ProbabilityTheory.hasLaw_arrivalEpochCount_poissonMeasure`),
   * `1 - strictRuinHorizonProb P 0 c N U T = ∫ ω, max (1 - S_T(ω) / (c * T)) 0 ∂P`,
   * `strictRuinHorizonProb P 0 c N U T = (c * T)⁻¹ * ∫ ω, min (S_T(ω)) (c * T) ∂P`,
   * `strictRuinHorizonProb P 0 c N U T` equals
     `1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T), P.real {S_T ≤ x}` (Cramér's CDF-integral formula),
   * `strictRuinHorizonProb P 0 c N U T = (c * T)⁻¹ * ((∫ S_T) - ∫ callPayoff (c * T) S_T)`
     whenever `S_T` is integrable.
2. **Scaled-interarrival mixed Poisson corollaries and non-vacuity witness**:
   * `ProbabilityTheory.one_sub_strictRuinHorizonProb_zero_scaledMixedPoisson_eq_integral_max`,
     `ProbabilityTheory.strictRuinHorizonProb_zero_scaledMixedPoisson_eq_one_sub_setIntegral_cdf`,
     `ProbabilityTheory.strictRuinHorizonProb_zero_scaledMixedPoisson_eq_sub_callPayoff`, and
     `ProbabilityTheory.finiteTimeZeroReserveRuin_witness`.
3. **Time-changed mixed Poisson risk processes (re-exported from `MixedPoisson`)**:
   * `ProbabilityTheory.mixedPoissonCount`, `ProbabilityTheory.hasLaw_mixedPoissonCount`, and the
     corresponding Lefèvre–Picard Cramér–Takács–Seal and stop-loss formulas.

## Main declarations

* `ProbabilityTheory.hasLaw_arrivalEpochCount_poissonMeasure`,
  `ProbabilityTheory.one_sub_strictRuinHorizonProb_zero_eq_integral_max`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_eq_integral_min`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_eq_one_sub_setIntegral_cdf`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_eq_sub_callPayoff`: Poisson count law and
  finite-time zero-reserve Cramér–Takács–Seal and stop-loss formulas for homogeneous compound
  Poisson risk processes.
* `ProbabilityTheory.one_sub_strictRuinHorizonProb_zero_scaledMixedPoisson_eq_integral_max`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_scaledMixedPoisson_eq_one_sub_setIntegral_cdf`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_scaledMixedPoisson_eq_sub_callPayoff`,
  `ProbabilityTheory.finiteTimeZeroReserveRuin_witness`: scaled-interarrival mixed Poisson
  corollaries and concrete non-vacuity witness.
* Re-exported from `Ballot`, `PoissonBridge`, and `MixedPoisson`:
  `ProbabilityTheory.volume_ballotSurvSet`, `ProbabilityTheory.measureReal_uniformArrivalSurv_iid`,
  `ProbabilityTheory.mixedPoissonCount`, `ProbabilityTheory.hasLaw_mixedPoissonCount`,
  `ProbabilityTheory.one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_integral_min`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_one_sub_setIntegral_cdf`,
  `ProbabilityTheory.strictRuinHorizonProb_zero_mixedPoisson_eq_sub_callPayoff`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Common helpers for arrival counts and aggregate claims -/

section Helpers

private lemma measurable_arrivalCount_at_set {Ω : Type*} [MeasurableSpace Ω]
    {T_arr : ℕ → Ω → ℝ} (hT_meas : ∀ k, Measurable (T_arr k)) (t : ℝ) (n : ℕ) :
    MeasurableSet {ω | (∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) ∧
      T_arr n ω ≤ t ∧ t < T_arr (n + 1) ω} := by
  have h1 : MeasurableSet {ω | ∀ k, 0 < T_arr (k + 1) ω - T_arr k ω} := by
    rw [show {ω | ∀ k, 0 < T_arr (k + 1) ω - T_arr k ω} =
        ⋂ k, {ω | 0 < T_arr (k + 1) ω - T_arr k ω} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((hT_meas (k + 1)).sub (hT_meas k))
  exact h1.inter ((measurableSet_le (hT_meas n) measurable_const).inter
    (measurableSet_lt measurable_const (hT_meas (n + 1))))

private lemma aemeasurable_count_and_sum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hae : ∀ᵐ ω ∂P, (∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) ∧
      Tendsto (fun k ↦ T_arr k ω) atTop atTop)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) :
    AEMeasurable (N T) P ∧ AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω) P := by
  let A : ℕ → Set Ω := fun n ↦
    {ω | (∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) ∧ T_arr n ω ≤ T ∧ T < T_arr (n + 1) ω}
  have hA_meas : ∀ n, MeasurableSet (A n) := measurable_arrivalCount_at_set hT_meas T
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦
    Set.disjoint_left.mpr fun ω hm hn ↦ by
      have hsm : StrictMono (fun k ↦ T_arr k ω) := strictMono_nat_of_lt_succ fun k ↦ by
        linarith [hm.1 k]
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [hm.2.2, hn.2.1, hsm.monotone (show m + 1 ≤ n by omega)]
      · linarith [hn.2.2, hm.2.1, hsm.monotone (show n + 1 ≤ m by omega)]
  let N_m : Ω → ℕ := fun ω ↦ ⨆ n : ℕ, (A n).indicator (fun _ ↦ n) ω
  have hNm_eq : ∀ n ω, ω ∈ A n → N_m ω = n := fun n ω hω ↦ by
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      by_cases hk : ω ∈ A k
      · obtain rfl : k = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) hk hω
        rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
    · have hbdd : BddAbove (Set.range fun k ↦ (A k).indicator (fun _ ↦ k) ω) := by
        refine ⟨n, ?_⟩
        rintro y ⟨k, rfl⟩
        by_cases hk : ω ∈ A k
        · obtain rfl : k = n := by
            by_contra hne
            exact Set.disjoint_left.mp (hA_disj hne) hk hω
          dsimp only; rw [Set.indicator_of_mem hk]
        · dsimp only; rw [Set.indicator_of_notMem hk]; exact Nat.zero_le n
      exact le_trans (by rw [Set.indicator_of_mem hω]) (le_ciSup hbdd n)
  have hNm_meas : Measurable N_m :=
    Measurable.iSup fun n ↦ measurable_const.indicator (hA_meas n)
  have hNT_ae : N T =ᵐ[P] N_m := by
    filter_upwards [hae] with ω ⟨hpos, htop⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop (T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | T_arr k ω ≤ T} :=
      ⟨K, fun k (hk : T_arr k ω ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | T_arr k ω ≤ T} := by simp [h0 ω, hT]
    set n := N T ω
    have hn_def : n = sSup {k : ℕ | T_arr k ω ≤ T} := hN T ω
    have hn_le : T_arr n ω ≤ T := hn_def ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
    have hn_gt : T < T_arr (n + 1) ω := by
      by_contra! hle
      rw [hn_def] at hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    rw [hNm_eq n ω ⟨hpos, hn_le, hn_gt⟩]
  have hsum_meas : Measurable fun ω ↦ ∑ i ∈ Finset.range (N_m ω), U i ω :=
    (measurable_from_prod_countable_right
      (f := fun q : ℕ × Ω ↦ ∑ i ∈ Finset.range q.1, U i q.2)
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦ hU_meas i).comp
      (hNm_meas.prodMk measurable_id)
  have hsum_ae : (fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ Finset.range (N_m ω), U i ω :=
    hNT_ae.mono fun ω hω ↦ by dsimp only; rw [hω]
  exact ⟨hNm_meas.aemeasurable.congr hNT_ae.symm,
    hsum_meas.aemeasurable.congr hsum_ae.symm⟩

private lemma integrable_max_one_sub_div_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX_meas : AEMeasurable X P)
    (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Integrable (fun ω ↦ max (1 - X ω / a) 0) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (((aemeasurable_const.sub (hX_meas.div_const a)).max aemeasurable_const).aestronglyMeasurable)
    ?_
  filter_upwards [hX_nn] with ω hω
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self 1 (div_nonneg hω ha.le)) zero_le_one

private lemma ae_nonneg_seq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {μU : Measure ℝ} (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ U i ω := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hμU_nn : ∀ᵐ x ∂μU, x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ Set.mem_Iio.mpr (not_le.mp hx)) h_supp
  exact ((hU_law i).ae_iff measurableSet_Ici.mem).mpr hμU_nn

private lemma arrival_surv_iff_F_arr {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    {w u : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (htop : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, w j) atTop atTop) :
    (∀ t ∈ Set.Icc 0 T,
      (∑ i ∈ Finset.range (sSup {k : ℕ | (∑ j ∈ Finset.range k, w j) ≤ t}), u i) ≤ c * t) ↔
      ∃ n : ℕ, (∑ j ∈ Finset.range n, w j) ≤ T ∧ T < (∑ j ∈ Finset.range (n + 1), w j) ∧
        ∀ k ≤ n, (∑ i ∈ Finset.range k, u i) ≤ c * (∑ j ∈ Finset.range k, w j) := by
  let S_arr : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, w j
  let N_can : ℝ → ℕ := fun r ↦ sSup {k : ℕ | S_arr k ≤ r}
  have hsm : StrictMono S_arr := strictMono_nat_of_lt_succ fun k ↦ by
    simp only [S_arr, Finset.sum_range_succ]; linarith [hpos k]
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop (T + 1)).exists_forall_of_atTop
  have hbdd : BddAbove {k : ℕ | S_arr k ≤ T} :=
    ⟨K, fun k (hk : S_arr k ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
  have h0_mem : 0 ∈ {k : ℕ | S_arr k ≤ T} := by simp [S_arr, hT]
  set n0 := N_can T
  have hn0_le : S_arr n0 ≤ T := Nat.sSup_mem ⟨0, h0_mem⟩ hbdd
  have hn0_gt : T < S_arr (n0 + 1) := by
    by_contra! hle
    exact Nat.not_succ_le_self n0 (le_csSup hbdd hle)
  have hN_k : ∀ k : ℕ, N_can (S_arr k) = k := fun k ↦ by
    have hset : {m : ℕ | S_arr m ≤ S_arr k} = {m : ℕ | m ≤ k} := by
      ext m; simp [hsm.le_iff_le]
    rw [show N_can (S_arr k) = sSup {m : ℕ | S_arr m ≤ S_arr k} from rfl, hset]
    exact le_antisymm (csSup_le ⟨0, Nat.zero_le k⟩ fun _ hk ↦ hk)
      (le_csSup ⟨k, fun _ hk ↦ hk⟩ (Set.mem_ofPred_eq.mpr le_rfl))
  have hNk_mem : ∀ {r} (hr : r ∈ Set.Icc 0 T), N_can r ≤ n0 ∧ S_arr (N_can r) ≤ r :=
    fun {r} hr ↦ by
    have hbdd_r : BddAbove {k : ℕ | S_arr k ≤ r} :=
      ⟨K, fun k (hk : S_arr k ≤ r) ↦ by by_contra! hgt; linarith [hK k hgt.le, hr.2]⟩
    have h0_r : 0 ∈ {k : ℕ | S_arr k ≤ r} := by simp [S_arr, hr.1]
    exact ⟨csSup_le ⟨0, h0_r⟩ fun k hk ↦ le_csSup hbdd (hk.trans hr.2),
      Nat.sSup_mem ⟨0, h0_r⟩ hbdd_r⟩
  refine ⟨fun hsurv ↦ ⟨n0, hn0_le, hn0_gt, fun k hk ↦ ?_⟩,
    fun ⟨m, hle, hgt, hk_le⟩ r hr ↦ ?_⟩
  · have hk_nn : 0 ≤ S_arr k := by simpa [S_arr] using hsm.monotone (Nat.zero_le k)
    simpa [N_can, S_arr, hN_k k] using hsurv (S_arr k) ⟨hk_nn, (hsm.monotone hk).trans hn0_le⟩
  · have hm_eq : m = n0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [hgt, hn0_le, hsm.monotone (show m + 1 ≤ n0 by omega)]
      · linarith [hn0_gt, hle, hsm.monotone (show n0 + 1 ≤ m by omega)]
    subst hm_eq
    obtain ⟨hNle, hSle⟩ := hNk_mem hr
    exact (hk_le (N_can r) hNle).trans (mul_le_mul_of_nonneg_left hSle hc.le)

private lemma measurableSet_F_arr (c T : ℝ) :
    MeasurableSet (⋃ n : ℕ,
      {p : (ℕ → ℝ) × (ℕ → ℝ) | (∀ k, 0 < p.1 k) ∧
        (∑ j ∈ Finset.range n, p.1 j) ≤ T ∧ T < (∑ j ∈ Finset.range (n + 1), p.1 j) ∧
        ∀ k ≤ n, (∑ i ∈ Finset.range k, p.2 i) ≤
          c * (∑ j ∈ Finset.range k, p.1 j)}) := by
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hpos_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} := by
    rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} =
        ⋂ k, {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 < p.1 k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_fst)
  have hle_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) |
      (∑ j ∈ Finset.range n, p.1 j) ≤ T} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
      measurable_const
  have hgt_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) |
      T < ∑ j ∈ Finset.range (n + 1), p.1 j} :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
  have hstep_m : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k ≤ n,
      (∑ i ∈ Finset.range k, p.2 i) ≤ c * ∑ j ∈ Finset.range k, p.1 j} := by
    rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k ≤ n,
          (∑ i ∈ Finset.range k, p.2 i) ≤ c * ∑ j ∈ Finset.range k, p.1 j} =
        ⋂ k : Fin (n + 1), {p : (ℕ → ℝ) × (ℕ → ℝ) |
          (∑ i ∈ Finset.range k.val, p.2 i) ≤ c * ∑ j ∈ Finset.range k.val, p.1 j} by
      ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h k ↦ h k.val (Nat.le_of_lt_succ k.isLt),
        fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le
      (Finset.measurable_sum (Finset.range k.val) fun i _ ↦
        (measurable_pi_apply i).comp measurable_snd)
      (measurable_const.mul (Finset.measurable_sum (Finset.range k.val) fun j _ ↦
        (measurable_pi_apply j).comp measurable_fst))
  rw [show {p : (ℕ → ℝ) × (ℕ → ℝ) | (∀ k, 0 < p.1 k) ∧
        (∑ j ∈ Finset.range n, p.1 j) ≤ T ∧ T < (∑ j ∈ Finset.range (n + 1), p.1 j) ∧
        ∀ k ≤ n, (∑ i ∈ Finset.range k, p.2 i) ≤
          c * (∑ j ∈ Finset.range k, p.1 j)} =
      {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k, 0 < p.1 k} ∩
        ({p : (ℕ → ℝ) × (ℕ → ℝ) | (∑ j ∈ Finset.range n, p.1 j) ≤ T} ∩
          ({p : (ℕ → ℝ) × (ℕ → ℝ) | T < ∑ j ∈ Finset.range (n + 1), p.1 j} ∩
            {p : (ℕ → ℝ) × (ℕ → ℝ) | ∀ k ≤ n,
              (∑ i ∈ Finset.range k, p.2 i) ≤ c * ∑ j ∈ Finset.range k, p.1 j})) by
    ext p; simp]
  exact hpos_m.inter (hle_m.inter (hgt_m.inter hstep_m))

private lemma canonical_poisson_ae_pos_top {lam : ℝ} (hlam : 0 < lam) :
    let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
    let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
    ∀ᵐ w ∂P_Δ, (∀ k, 0 < w k) ∧ Tendsto (fun k ↦ S_arr k w) atTop atTop := by
  intro P_Δ S_arr
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hind_Δ : iIndepFun (fun k (w : ℕ → ℝ) ↦ S_arr (k + 1) w - S_arr k w) P_Δ := by
    simpa [S_arr, Finset.sum_range_succ] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure lam) (X := fun _ x ↦ x)
        fun _ ↦ measurable_id
  have hstep := ae_tendsto_arrival_atTop_of_exp (P := P_Δ) (T_arr := S_arr) hlam
    (fun _ ↦ Finset.sum_range_zero _) hind_Δ
    (fun k ↦ by
      simpa [S_arr, Finset.sum_range_succ] using
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) k).hasLaw)
  filter_upwards [hstep] with w ⟨hpos, htop⟩
  exact ⟨fun k ↦ by simpa [S_arr, Finset.sum_range_succ] using hpos k, htop⟩

private lemma canonical_exp_product_aemeasurable_sum {lam : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) {T : ℝ} (hT : 0 ≤ T) :
    let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
    let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
    let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
    let N_can : ℝ → (ℕ → ℝ) → ℕ := arrivalEpochCount S_arr
    AEMeasurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range (N_can T p.1), p.2 i)
      (P_Δ.prod P_U) := by
  intro P_Δ P_U S_arr N_can
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have h := aemeasurable_count_and_sum_ae (P := P_Δ.prod P_U) (N := fun t p ↦ N_can t p.1)
    (T_arr := fun k p ↦ S_arr k p.1) (U := fun i p ↦ p.2 i) hT
    (fun k ↦ Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
    (fun _ ↦ Finset.sum_range_zero _)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (canonical_poisson_ae_pos_top hlam)]
        with ⟨w, u⟩ ⟨hpos, htop⟩
      exact ⟨fun k ↦ by simpa [S_arr, Finset.sum_range_succ] using hpos k, htop⟩)
    (fun _ _ ↦ arrivalEpochCount_apply _ _ _)
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd)
  exact h.2

end Helpers

/-! ### Homogeneous compound Poisson Cramér–Takács–Seal formulas -/

section HomogeneousPoisson

/-- For a Poisson arrival process with i.i.d. `expMeasure lam` inter-arrivals (`0 < lam`), the
arrival count `N T` at horizon `0 < T` has law `poissonMeasure (lam.toNNReal * T.toNNReal)`. -/
theorem hasLaw_arrivalEpochCount_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 < T) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) :
    HasLaw (N T) (poissonMeasure (lam.toNNReal * T.toNNReal)) P := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
  let Δ : Ω → ℕ → ℝ := fun ω k ↦ T_arr (k + 1) ω - T_arr k ω
  have hΔ_meas : Measurable Δ := measurable_pi_iff.mpr fun k ↦ (hT_meas (k + 1)).sub (hT_meas k)
  have hΔ_law_inf : HasLaw Δ P_Δ P := hΔ_indep.hasLaw_infinitePi hΔ_law hΔ_meas.aemeasurable
  have hae : ∀ᵐ ω ∂P, (∀ k, 0 < Δ ω k) ∧ Tendsto (fun k ↦ T_arr k ω) atTop atTop :=
    ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law
  have hmeas : AEMeasurable (N T) P :=
    (aemeasurable_count_and_sum_ae (U := fun _ _ ↦ (0 : ℝ)) hT.le hT_meas h0 hae hN
      (fun _ ↦ measurable_const)).1
  have hsum_T : ∀ (ω : Ω) (n : ℕ), ∑ j ∈ Finset.range n, Δ ω j = T_arr n ω := fun ω n ↦ by
    induction n with
    | zero => simp [h0 ω]
    | succ n ih => simp only [Finset.sum_range_succ, Δ, ih]; ring
  refine ⟨hmeas, Measure.ext_of_singleton fun n ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton n)]
  let C_n : Set (ℕ → ℝ) :=
    {w | (∀ k, 0 < w k) ∧ (∑ j ∈ Finset.range n, w j) ≤ T ∧ T < ∑ j ∈ Finset.range (n + 1), w j}
  have hCn_meas : MeasurableSet C_n := by
    rw [show C_n = (⋂ k, {w | 0 < w k}) ∩
        ({w | (∑ j ∈ Finset.range n, w j) ≤ T} ∩
          {w | T < ∑ j ∈ Finset.range (n + 1), w j}) by ext w; simp [C_n]]
    exact (MeasurableSet.iInter fun k ↦
        measurableSet_lt measurable_const (measurable_pi_apply k)).inter
      ((measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
        measurable_const).inter
      (measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)))
  have hpre_ae : N T ⁻¹' {n} =ᵐ[P] Δ ⁻¹' C_n := by
    filter_upwards [hae] with ω ⟨hpos, htop⟩
    have hsm : StrictMono (fun k ↦ T_arr k ω) := strictMono_nat_of_lt_succ fun k ↦ by
      linarith [hpos k]
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop (T + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {k : ℕ | T_arr k ω ≤ T} :=
      ⟨K, fun k (hk : T_arr k ω ≤ T) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
    have h0_mem : 0 ∈ {k : ℕ | T_arr k ω ≤ T} := by simp [h0 ω, hT.le]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, C_n, Set.mem_ofPred_eq,
      hsum_T ω]
    constructor
    · rintro rfl
      refine ⟨hpos, hN T ω ▸ Nat.sSup_mem ⟨0, h0_mem⟩ hbdd, ?_⟩
      by_contra! hle
      rw [hN T ω] at hle
      exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
    · rintro ⟨_, hle, hgt⟩
      rw [hN T ω]
      have hset : {k : ℕ | T_arr k ω ≤ T} = {k : ℕ | k ≤ n} := by
        ext k; simp only [Set.mem_ofPred_eq]
        refine ⟨fun hk ↦ ?_, fun hk ↦ (hsm.monotone hk).trans hle⟩
        by_contra! hk_gt
        linarith [hgt, hsm.monotone (show n + 1 ≤ k by omega)]
      rw [hset]
      exact le_antisymm (csSup_le ⟨0, Nat.zero_le n⟩ fun _ hk ↦ hk)
        (le_csSup ⟨n, fun _ hk ↦ hk⟩ (Set.mem_ofPred_eq.mpr le_rfl))
  rw [measure_congr hpre_ae, ← Measure.map_apply hΔ_meas hCn_meas, hΔ_law_inf.map_eq,
    canonical_poisson_count_prob hlam hT n, poissonMeasure_singleton]
  simp [hlam.le, hT.le]

/-- **Cramér–Takács–Seal finite-time zero-reserve survival formula** for homogeneous compound
Poisson risk processes: for `0 < lam`, `0 < c`, `0 < T`, and nonnegative i.i.d. claims `U` of law
`μU` independent of `Exp(lam)` inter-arrivals,
`1 - strictRuinHorizonProb P 0 c N U T` equals
`∫ ω, max (1 - (∑ i ∈ Finset.range (N T ω), U i ω) / (c * T)) 0 ∂P`. -/
theorem one_sub_strictRuinHorizonProb_zero_eq_integral_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {lam c T : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hT : 0 < T) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P) :
    1 - strictRuinHorizonProb P 0 c N U T =
      ∫ ω, max (1 - (∑ i ∈ Finset.range (N T ω), U i ω) / (c * T)) 0 ∂P := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  let P_Δ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
  let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
  let Δ : Ω → ℕ → ℝ := fun ω k ↦ T_arr (k + 1) ω - T_arr k ω
  let Φ : Ω → (ℕ → ℝ) × (ℕ → ℝ) := fun ω ↦ (Δ ω, fun i ↦ U i ω)
  have hΔ_meas : Measurable Δ := measurable_pi_iff.mpr fun k ↦ (hT_meas (k + 1)).sub (hT_meas k)
  have hU_vec : Measurable (fun ω i ↦ U i ω) := measurable_pi_iff.mpr hU_meas
  have hΦ_meas : Measurable Φ := hΔ_meas.prodMk hU_vec
  have hΦ_law : HasLaw Φ (P_Δ.prod P_U) P := by
    refine ⟨hΦ_meas.aemeasurable, ?_⟩
    rw [h_indep.map_prod_eq_prod_map_map hΔ_meas.aemeasurable hU_vec.aemeasurable,
      (hΔ_indep.hasLaw_infinitePi hΔ_law hΔ_meas.aemeasurable).map_eq,
      (hU_indep.hasLaw_infinitePi hU_law hU_vec.aemeasurable).map_eq]
  have hae_Δ : ∀ᵐ ω ∂P, (∀ k, 0 < Δ ω k) ∧ Tendsto (fun k ↦ T_arr k ω) atTop atTop :=
    ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law
  have hsum_T : ∀ (ω : Ω) (n : ℕ), ∑ j ∈ Finset.range n, Δ ω j = T_arr n ω := fun ω n ↦ by
    induction n with
    | zero => simp [h0 ω]
    | succ n ih => simp only [Finset.sum_range_succ, Δ, ih]; ring
  let S_arr : ℕ → (ℕ → ℝ) → ℝ := fun k w ↦ ∑ j ∈ Finset.range k, w j
  let N_can : ℝ → (ℕ → ℝ) → ℕ := arrivalEpochCount S_arr
  have hN_eq : ∀ (ω : Ω) (t : ℝ), N t ω = N_can t (Δ ω) := fun ω t ↦ by
    simp only [N_can, arrivalEpochCount_apply, S_arr, hN t ω, hsum_T ω]
  let Surv_can : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | ∀ t ∈ Set.Icc 0 T, (∑ i ∈ Finset.range (N_can t p.1), p.2 i) ≤ c * t}
  let F_arr : Set ((ℕ → ℝ) × (ℕ → ℝ)) := ⋃ n : ℕ,
    {p | (∀ k, 0 < p.1 k) ∧ S_arr n p.1 ≤ T ∧ T < S_arr (n + 1) p.1 ∧
      ∀ k ≤ n, (∑ i ∈ Finset.range k, p.2 i) ≤ c * S_arr k p.1}
  have hF_meas : MeasurableSet F_arr := measurableSet_F_arr c T
  have hSurv_can_ae : Surv_can =ᵐ[P_Δ.prod P_U] F_arr := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (canonical_poisson_ae_pos_top hlam)] with
      ⟨w, u⟩ ⟨hpos, htop⟩
    simpa [Surv_can, F_arr, N_can, arrivalEpochCount_apply, S_arr, hpos] using
      propext (arrival_surv_iff_F_arr hc hT.le hpos htop)
  have hCompl_ae : (strictRuinHorizonEvent 0 c N U T)ᶜ =ᵐ[P] Φ ⁻¹' F_arr := by
    filter_upwards [hae_Δ] with ω ⟨hpos, htop⟩
    have htop_Δ : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, Δ ω j) atTop atTop := by
      simpa only [hsum_T ω] using htop
    have hsurv_iff : ω ∉ strictRuinHorizonEvent 0 c N U T ↔
        ∀ t ∈ Set.Icc 0 T, (∑ i ∈ Finset.range (N t ω), U i ω) ≤ c * t := by
      simp [mem_strictRuinHorizonEvent_iff, riskReserve_apply]
    simp only [Set.mem_compl_iff, Set.mem_preimage, F_arr, Set.mem_iUnion,
      Set.mem_ofPred_eq, Φ]
    have hstep := arrival_surv_iff_F_arr hc hT.le (u := fun i ↦ U i ω) hpos htop_Δ
    simp only [hN_eq ω, N_can, arrivalEpochCount_apply, S_arr] at hsurv_iff ⊢
    refine hsurv_iff.trans (hstep.trans ?_)
    exact ⟨fun ⟨n, h1, h2, h3⟩ ↦ ⟨n, hpos, h1, h2, h3⟩, fun ⟨n, _, h1, h2, h3⟩ ↦ ⟨n, h1, h2, h3⟩⟩
  have hRuin_ae : strictRuinHorizonEvent 0 c N U T =ᵐ[P] (Φ ⁻¹' F_arr)ᶜ := by
    filter_upwards [hCompl_ae] with ω hω
    simp only [Set.mem_compl_iff] at hω ⊢
    rw [← not_iff_not, not_not]
    exact hω
  have hSurv_prob : 1 - strictRuinHorizonProb P 0 c N U T =
      ((P_Δ.prod P_U) Surv_can).toReal := by
    rw [strictRuinHorizonProb_apply, measureReal_congr hRuin_ae,
      probReal_compl_eq_one_sub (hF_meas.preimage hΦ_meas), sub_sub_cancel,
      measureReal_def, ← Measure.map_apply hΦ_meas hF_meas, hΦ_law.map_eq,
      measure_congr hSurv_can_ae]
  let X : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω
  have hX_meas : AEMeasurable X P :=
    (aemeasurable_count_and_sum_ae hT.le hT_meas h0 hae_Δ hN hU_meas).2
  have hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω := by
    filter_upwards [ae_nonneg_seq_of_hasLaw hU_law h_supp] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have hcan_sum_meas : AEMeasurable
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range (N_can T p.1), p.2 i)
      (P_Δ.prod P_U) :=
    canonical_exp_product_aemeasurable_sum hlam hT.le
  let g_max : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun p ↦
    max (1 - (∑ i ∈ Finset.range (N_can T p.1), p.2 i) / (c * T)) 0
  have hg_aemeas : AEMeasurable (fun p ↦ ENNReal.ofReal (g_max p)) (P_Δ.prod P_U) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_const.sub (hcan_sum_meas.div_const (c * T))).max aemeasurable_const)
  have hint_max : Integrable (fun ω ↦ max (1 - X ω / (c * T)) 0) P :=
    integrable_max_one_sub_div_ae (mul_pos hc hT) hX_meas hX_nn
  have hmax_nn : ∀ᵐ ω ∂P, 0 ≤ max (1 - X ω / (c * T)) 0 :=
    ae_of_all _ fun _ ↦ le_max_right _ _
  have hcomp_eq : (fun ω ↦ ENNReal.ofReal (g_max (Φ ω))) =
      fun ω ↦ ENNReal.ofReal (max (1 - X ω / (c * T)) 0) := by
    ext ω; dsimp only [g_max, X, Φ]; rw [hN_eq ω T]
  rw [hSurv_prob, canonical_poisson_surv_eq_lintegral hlam hc hT h_supp,
    ← hΦ_law.lintegral_comp hg_aemeas, hcomp_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_max hmax_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hmax_nn)]

/-- **Cramér–Takács–Seal truncated-claim formula**:
`strictRuinHorizonProb P 0 c N U T` equals
`(c * T)⁻¹ * ∫ ω, min (∑ i ∈ Finset.range (N T ω), U i ω) (c * T) ∂P`. -/
theorem strictRuinHorizonProb_zero_eq_integral_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {lam c T : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hT : 0 < T) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P) :
    strictRuinHorizonProb P 0 c N U T =
      (c * T)⁻¹ * ∫ ω, min (∑ i ∈ Finset.range (N T ω), U i ω) (c * T) ∂P := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hae : ∀ᵐ ω ∂P, (∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) ∧
      Tendsto (fun k ↦ T_arr k ω) atTop atTop :=
    ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law
  have hX_meas := (aemeasurable_count_and_sum_ae hT.le hT_meas h0 hae hN hU_meas).2
  have hX_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ Finset.range (N T ω), U i ω := by
    filter_upwards [ae_nonneg_seq_of_hasLaw hU_law h_supp] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have h1 := one_sub_strictRuinHorizonProb_zero_eq_integral_max hlam hc hT hT_meas h0 hΔ_indep
    hΔ_law hN hU_meas hU_indep hU_law h_supp h_indep
  have h2 := one_sub_integral_max_div_eq_integral_min (mul_pos hc hT) hX_meas hX_nn
  linarith

/-- **Cramér–Takács–Seal CDF-integral formula**:
`strictRuinHorizonProb P 0 c N U T` equals
`1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T), P.real {ω | S_T ω ≤ x}` where
`S_T ω = ∑ i ∈ Finset.range (N T ω), U i ω`. -/
theorem strictRuinHorizonProb_zero_eq_one_sub_setIntegral_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {lam c T : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hT : 0 < T) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P) :
    strictRuinHorizonProb P 0 c N U T =
      1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T),
        P.real {ω | ∑ i ∈ Finset.range (N T ω), U i ω ≤ x} := by
  let _ : IsProbabilityMeasure μU := (hU_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hae : ∀ᵐ ω ∂P, (∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) ∧
      Tendsto (fun k ↦ T_arr k ω) atTop atTop :=
    ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law
  have hX_meas := (aemeasurable_count_and_sum_ae hT.le hT_meas h0 hae hN hU_meas).2
  have hX_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ Finset.range (N T ω), U i ω := by
    filter_upwards [ae_nonneg_seq_of_hasLaw hU_law h_supp] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have h1 := one_sub_strictRuinHorizonProb_zero_eq_integral_max hlam hc hT hT_meas h0 hΔ_indep
    hΔ_law hN hU_meas hU_indep hU_law h_supp h_indep
  have h2 := integral_max_one_sub_div_eq_setIntegral_cdf (mul_pos hc hT) hX_meas hX_nn
  linarith

/-- **Finite-time zero-reserve stop-loss connection**:
whenever the aggregate claim `S_T ω = ∑ i ∈ Finset.range (N T ω), U i ω` is `P`-integrable,
`strictRuinHorizonProb P 0 c N U T` equals
`(c * T)⁻¹ * ((∫ ω, S_T ω ∂P) - ∫ ω, callPayoff (c * T) (S_T ω) ∂P)`. -/
theorem strictRuinHorizonProb_zero_eq_sub_callPayoff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {lam c T : ℝ} {μU : Measure ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hT : 0 < T) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P)
    (h_supp : μU (Set.Iio 0) = 0)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ U i ω) P)
    (h_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω) P) :
    strictRuinHorizonProb P 0 c N U T =
      (c * T)⁻¹ * ((∫ ω, ∑ i ∈ Finset.range (N T ω), U i ω ∂P) -
        ∫ ω, callPayoff (c * T) (∑ i ∈ Finset.range (N T ω), U i ω) ∂P) := by
  rw [strictRuinHorizonProb_zero_eq_integral_min hlam hc hT hT_meas h0 hΔ_indep hΔ_law hN
      hU_meas hU_indep hU_law h_supp h_indep,
    integral_min_eq_integral_sub_callPayoff h_int]

end HomogeneousPoisson

/-! ### Scaled-interarrival mixed Poisson corollaries -/

section ScaledMixedPoisson

private lemma scaledMixedPoisson_ae_eq_count_and_ruin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Λ : Ω → ℝ≥0} {E U T_arr : ℕ → Ω → ℝ} {N : ℝ → Ω → ℕ} {c T : ℝ}
    (hΛ_pos : ∀ᵐ ω ∂P, 0 < Λ ω)
    (hT_eq : ∀ k ω, T_arr k ω = ∑ j ∈ Finset.range k, E j ω / (Λ ω : ℝ))
    (hN_eq : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) :
    (∀ᵐ ω ∂P, ∀ t : ℝ, N t ω = mixedPoissonCount Λ E t ω) ∧
      strictRuinHorizonEvent 0 c N U T =ᵐ[P]
        strictRuinHorizonEvent 0 c (mixedPoissonCount Λ E) U T := by
  have hae_N : ∀ᵐ ω ∂P, ∀ t : ℝ, N t ω = mixedPoissonCount Λ E t ω := by
    filter_upwards [hΛ_pos] with ω hω t
    have hpos : (0 : ℝ) < (Λ ω : ℝ) := NNReal.coe_pos.mpr hω
    simp only [hN_eq t ω, mixedPoissonCount_apply, arrivalEpochCount_apply, hT_eq,
      ← Finset.sum_div, div_le_iff₀' hpos]
  refine ⟨hae_N, ?_⟩
  filter_upwards [hae_N] with ω hω
  simp only [mem_strictRuinHorizonEvent_iff, riskReserve_apply, hω]

/-- **Scaled-interarrival mixed Poisson Cramér–Takács–Seal survival formula**: when `Λ > 0`
almost surely and arrival epochs are `T_arr k ω = ∑ j < k, E j ω / (Λ ω : ℝ)` with counting
process `N = arrivalEpochCount T_arr`, the finite-time zero-reserve survival probability equals
`∫ ω, max (1 - (∑ i ∈ Finset.range (N T ω), U i ω) / (c * T)) 0 ∂P`. -/
theorem one_sub_strictRuinHorizonProb_zero_scaledMixedPoisson_eq_integral_max
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {T_arr : ℕ → Ω → ℝ} {N : ℝ → Ω → ℕ}
    {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P) (hΛ_pos : ∀ᵐ ω ∂P, 0 < Λ ω)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hT_eq : ∀ k ω, T_arr k ω = ∑ j ∈ Finset.range k, E j ω / (Λ ω : ℝ))
    (hN_eq : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P) :
    1 - strictRuinHorizonProb P 0 c N U T =
      ∫ ω, max (1 - (∑ i ∈ Finset.range (N T ω), U i ω) / (c * T)) 0 ∂P := by
  have ⟨hae_N, hE_ev⟩ := scaledMixedPoisson_ae_eq_count_and_ruin (U := U) (c := c) (T := T)
    hΛ_pos hT_eq hN_eq
  have h_int_ae : (fun ω ↦ max (1 - (∑ i ∈ Finset.range (N T ω), U i ω) / (c * T)) 0) =ᵐ[P]
      fun ω ↦ max (1 - (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) / (c * T)) 0 :=
    hae_N.mono fun ω hω ↦ by dsimp only; rw [hω T]
  rw [strictRuinHorizonProb_apply, measureReal_congr hE_ev, ← strictRuinHorizonProb_apply,
    integral_congr_ae h_int_ae]
  exact one_sub_strictRuinHorizonProb_zero_mixedPoisson_eq_integral_max hc hT hΛ_meas hΛ_law
    hE_meas hE_indep hE_law hU_meas hU_indep hU_law h_supp h_indep_EU h_indep_Λ

/-- **Scaled-interarrival mixed Poisson CDF-integral formula**: under `∀ᵐ ω ∂P, 0 < Λ ω`,
`strictRuinHorizonProb P 0 c N U T` equals
`1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T), P.real {ω | S_T ω ≤ x}` where
`S_T ω = ∑ i ∈ Finset.range (N T ω), U i ω`. -/
theorem strictRuinHorizonProb_zero_scaledMixedPoisson_eq_one_sub_setIntegral_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {T_arr : ℕ → Ω → ℝ} {N : ℝ → Ω → ℕ}
    {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P) (hΛ_pos : ∀ᵐ ω ∂P, 0 < Λ ω)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hT_eq : ∀ k ω, T_arr k ω = ∑ j ∈ Finset.range k, E j ω / (Λ ω : ℝ))
    (hN_eq : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P) :
    strictRuinHorizonProb P 0 c N U T =
      1 - (c * T)⁻¹ * ∫ x in Set.Ioc 0 (c * T),
        P.real {ω | ∑ i ∈ Finset.range (N T ω), U i ω ≤ x} := by
  have ⟨hae_N, hE_ev⟩ := scaledMixedPoisson_ae_eq_count_and_ruin (U := U) (c := c) (T := T)
    hΛ_pos hT_eq hN_eq
  have hcdf_eq : (fun x : ℝ ↦ P.real {ω | ∑ i ∈ Finset.range (N T ω), U i ω ≤ x}) =
      fun x : ℝ ↦ P.real {ω | ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω ≤ x} :=
    funext fun x ↦ measureReal_congr (hae_N.mono fun ω hω ↦ by simp [hω T])
  rw [strictRuinHorizonProb_apply, measureReal_congr hE_ev, ← strictRuinHorizonProb_apply, hcdf_eq]
  exact strictRuinHorizonProb_zero_mixedPoisson_eq_one_sub_setIntegral_cdf hc hT hΛ_meas hΛ_law
    hE_meas hE_indep hE_law hU_meas hU_indep hU_law h_supp h_indep_EU h_indep_Λ

/-- **Scaled-interarrival mixed Poisson stop-loss connection formula**: under `∀ᵐ ω ∂P, 0 < Λ ω`
and `Integrable (fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω) P`,
`strictRuinHorizonProb P 0 c N U T` equals
`(c * T)⁻¹ * ((∫ ω, S_T ω ∂P) - ∫ ω, callPayoff (c * T) (S_T ω) ∂P)` where
`S_T ω = ∑ i ∈ Finset.range (N T ω), U i ω`. -/
theorem strictRuinHorizonProb_zero_scaledMixedPoisson_eq_sub_callPayoff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Λ : Ω → ℝ≥0} {E U : ℕ → Ω → ℝ} {T_arr : ℕ → Ω → ℝ} {N : ℝ → Ω → ℕ}
    {ρ : Measure ℝ≥0} {μU : Measure ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T)
    (hΛ_meas : Measurable Λ) (hΛ_law : HasLaw Λ ρ P) (hΛ_pos : ∀ᵐ ω ∂P, 0 < Λ ω)
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hT_eq : ∀ k ω, T_arr k ω = ∑ j ∈ Finset.range k, E j ω / (Λ ω : ℝ))
    (hN_eq : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) μU P) (h_supp : μU (Set.Iio 0) = 0)
    (h_indep_EU : IndepFun (fun ω k ↦ E k ω) (fun ω i ↦ U i ω) P)
    (h_indep_Λ : IndepFun Λ (fun ω ↦ (fun k ↦ E k ω, fun i ↦ U i ω)) P)
    (h_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω) P) :
    strictRuinHorizonProb P 0 c N U T =
      (c * T)⁻¹ * ((∫ ω, ∑ i ∈ Finset.range (N T ω), U i ω ∂P) -
        ∫ ω, callPayoff (c * T) (∑ i ∈ Finset.range (N T ω), U i ω) ∂P) := by
  have ⟨hae_N, hE_ev⟩ := scaledMixedPoisson_ae_eq_count_and_ruin (U := U) (c := c) (T := T)
    hΛ_pos hT_eq hN_eq
  have hX_eq : (fun ω ↦ ∑ i ∈ Finset.range (N T ω), U i ω) =ᵐ[P]
      fun ω ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω :=
    hae_N.mono fun ω hω ↦ by dsimp only; rw [hω T]
  have hcall_eq : (fun ω ↦ callPayoff (c * T) (∑ i ∈ Finset.range (N T ω), U i ω)) =ᵐ[P]
      fun ω ↦ callPayoff (c * T) (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) :=
    hX_eq.mono fun ω hω ↦ by exact congrArg (callPayoff (c * T)) hω
  have h_int' : Integrable (fun ω ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) P :=
    h_int.congr hX_eq
  rw [strictRuinHorizonProb_apply, measureReal_congr hE_ev, ← strictRuinHorizonProb_apply,
    integral_congr_ae hX_eq, integral_congr_ae hcall_eq]
  exact strictRuinHorizonProb_zero_mixedPoisson_eq_sub_callPayoff hc hT hΛ_meas hΛ_law hE_meas
    hE_indep hE_law hU_meas hU_indep hU_law h_supp h_indep_EU h_indep_Λ h_int'

end ScaledMixedPoisson

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness: on the canonical product probability space
`Measure.dirac (1 : ℝ≥0)` × `infinitePi (expMeasure 1)` × `infinitePi (Measure.dirac 1)`,
the mixed Poisson finite-time zero-reserve hypotheses hold non-vacuously, verifying the
Cramér–Takács–Seal count law and stop-loss connection formula simultaneously. -/
theorem finiteTimeZeroReserveRuin_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Λ : Ω → ℝ≥0) (E U : ℕ → Ω → ℝ) (c T : ℝ),
      0 < c ∧ 0 < T ∧
      HasLaw (mixedPoissonCount Λ E T)
        (mixedPoissonMeasure ((Measure.dirac (1 : ℝ≥0)).map (· * T.toNNReal))) P ∧
      strictRuinHorizonProb P 0 c (mixedPoissonCount Λ E) U T =
        (c * T)⁻¹ * ((∫ ω, ∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω ∂P) -
          ∫ ω, callPayoff (c * T) (∑ i ∈ Finset.range (mixedPoissonCount Λ E T ω), U i ω) ∂P) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let ρ : Measure ℝ≥0 := Measure.dirac 1
  let μU : Measure ℝ := Measure.dirac 1
  let P_E : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let P_U : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μU
  let Ω := ℝ≥0 × ((ℕ → ℝ) × (ℕ → ℝ))
  let P : Measure Ω := ρ.prod (P_E.prod P_U)
  let Λ : Ω → ℝ≥0 := Prod.fst
  let E : ℕ → Ω → ℝ := fun k q ↦ q.2.1 k
  let U : ℕ → Ω → ℝ := fun i q ↦ q.2.2 i
  have hΛ_meas : Measurable Λ := measurable_fst
  have hE_meas : ∀ k, Measurable (E k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hE_vec : Measurable (fun q : Ω ↦ fun k ↦ E k q) := measurable_fst.comp measurable_snd
  have hU_vec : Measurable (fun q : Ω ↦ fun i ↦ U i q) := measurable_snd.comp measurable_snd
  have hΛ_law : HasLaw Λ ρ P :=
    ⟨hΛ_meas.aemeasurable, by
      change (ρ.prod (P_E.prod P_U)).map Prod.fst = ρ
      rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hE_map : P.map (fun q : Ω ↦ fun k ↦ E k q) = P_E := by
    change (ρ.prod (P_E.prod P_U)).map (Prod.fst ∘ Prod.snd) = P_E
    rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hU_map : P.map (fun q : Ω ↦ fun i ↦ U i q) = P_U := by
    change (ρ.prod (P_E.prod P_U)).map (Prod.snd ∘ Prod.snd) = P_U
    rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P := fun k ↦
    ⟨(hE_meas k).aemeasurable, by
      change P.map (eval k ∘ fun q : Ω ↦ fun j ↦ E j q) = expMeasure 1
      rw [← Measure.map_map (measurable_pi_apply k) hE_vec, hE_map]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).map_eq⟩
  have hU_law : ∀ i, HasLaw (U i) μU P := fun i ↦
    ⟨(hU_meas i).aemeasurable, by
      change P.map (eval i ∘ fun q : Ω ↦ fun j ↦ U j q) = μU
      rw [← Measure.map_map (measurable_pi_apply i) hU_vec, hU_map]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μU) i).map_eq⟩
  have hE_indep : iIndepFun E P :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map hE_meas).mpr <| by
      rw [hE_map]
      exact congrArg Measure.infinitePi (funext fun k ↦ (hE_law k).map_eq.symm)
  have hU_indep : iIndepFun U P :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas).mpr <| by
      rw [hU_map]
      exact congrArg Measure.infinitePi (funext fun i ↦ (hU_law i).map_eq.symm)
  have h_indep_EU : IndepFun (fun q k ↦ E k q) (fun q i ↦ U i q) P :=
    (indepFun_iff_map_prod_eq_prod_map_map hE_vec.aemeasurable hU_vec.aemeasurable).mpr <| by
      rw [hE_map, hU_map]
      change (ρ.prod (P_E.prod P_U)).map Prod.snd = P_E.prod P_U
      rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h_indep_Λ : IndepFun Λ (fun q ↦ (fun k ↦ E k q, fun i ↦ U i q)) P :=
    (indepFun_iff_map_prod_eq_prod_map_map hΛ_meas.aemeasurable
      (hE_vec.prodMk hU_vec).aemeasurable).mpr <| by
      change (ρ.prod (P_E.prod P_U)).map id =
        ((ρ.prod (P_E.prod P_U)).map Prod.fst).prod ((ρ.prod (P_E.prod P_U)).map Prod.snd)
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
  have h_indep_ΛE : IndepFun Λ (fun q k ↦ E k q) P :=
    h_indep_Λ.comp measurable_id measurable_fst
  have h_supp : μU (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hN_law := hasLaw_mixedPoissonCount (P := P) zero_le_one hΛ_meas hΛ_law hE_meas hE_indep
    hE_law h_indep_ΛE
  have hN_int : Integrable (fun q ↦ (mixedPoissonCount Λ E 1 q : ℝ)) P := by
    have hmix_int : Integrable (fun k : ℕ ↦ (k : ℝ))
        (mixedPoissonMeasure (ρ.map (· * (1 : ℝ).toNNReal))) :=
      integrable_natCast_mixedPoissonMeasure_iff.mpr <| by
        rw [integrable_map_measure (by fun_prop) (by fun_prop)]
        exact integrable_dirac (by simp)
    have hmap_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map (mixedPoissonCount Λ E 1)) := by
      rwa [hN_law.map_eq]
    exact (integrable_map_measure hmap_int.aestronglyMeasurable hN_law.aemeasurable).mp hmap_int
  have hU_ae : ∀ᵐ q ∂P, ∀ i, U i q = 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hm : ∀ᵐ x ∂μU, x ∈ ({(1 : ℝ)} : Set ℝ) := by
      rw [ae_iff, show {a : ℝ | a ∉ ({(1 : ℝ)} : Set ℝ)} = ({(1 : ℝ)} : Set ℝ)ᶜ from rfl,
        Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)).compl]
      simp
    exact ((hU_law i).ae_iff (measurableSet_singleton (1 : ℝ)).mem).mpr hm
  have hsum_ae : (fun q ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E 1 q), U i q) =ᵐ[P]
      fun q ↦ (mixedPoissonCount Λ E 1 q : ℝ) := by
    filter_upwards [hU_ae] with q hq
    simp [hq]
  have h_int : Integrable (fun q ↦ ∑ i ∈ Finset.range (mixedPoissonCount Λ E 1 q), U i q) P :=
    hN_int.congr hsum_ae.symm
  refine ⟨Ω, inferInstance, P, inferInstance, Λ, E, U, 2, 1, by norm_num, zero_lt_one, ?_, ?_⟩
  · simpa [ρ] using hN_law
  · exact strictRuinHorizonProb_zero_mixedPoisson_eq_sub_callPayoff (by norm_num) zero_lt_one
      hΛ_meas hΛ_law hE_meas hE_indep hE_law hU_meas hU_indep hU_law h_supp h_indep_EU
      h_indep_Λ h_int

end Witness

end ProbabilityTheory

end
