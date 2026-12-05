module

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonGraphical
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Hostile-Environment Supermartingales and Geodesic Hitting Bounds

Reusable tools for continuous-time contact processes on countable graphs and trees: Poisson
graphical stream-restart and past-truncation operators, additive weighted observables and
generator drift, hostile-environment supermartingale hitting upper bounds on acyclic graphs,
sink-avoiding subgraphs, and geodesic hitting lower bounds.

## Main declarations

* `ProbabilityTheory.streamPartialSum_eq_sum`, `ProbabilityTheory.goodSampleSet`,
  `ProbabilityTheory.ae_mem_goodSampleSet`, `ProbabilityTheory.ae_noMarkAt_sample`,
  `ProbabilityTheory.sampShift`, `ProbabilityTheory.sampTrunc`,
  `ProbabilityTheory.measurable_sampShift`, `ProbabilityTheory.measurable_sampTrunc`,
  `ProbabilityTheory.measurePreserving_sampShift`,
  `ProbabilityTheory.indepFun_sampTrunc_sampShift`,
  `ProbabilityTheory.hasOpenPath_sampTrunc_iff`, `ProbabilityTheory.hasOpenPath_sampShift_iff`.
* `ProbabilityTheory.contactAdditiveWeight`,
  `ProbabilityTheory.contactGenerator_contactAdditiveWeight`,
  `ProbabilityTheory.contactGenerator_contactAdditiveWeight_le`,
  `ProbabilityTheory.weightedDistObs`, `ProbabilityTheory.graphDistToSet`,
  `ProbabilityTheory.normTreeShellWeightObs`.
* `ProbabilityTheory.hostileDecayFactor`,
  `ProbabilityTheory.exists_unique_adj_dist_lt_of_isAcyclic`,
  `ProbabilityTheory.hittingEvent`, `ProbabilityTheory.measurableSet_hittingEvent`,
  `ProbabilityTheory.contactGraphicalMeasure_real_hittingEvent_le`.
* `ProbabilityTheory.sinkAvoidingGraph`, `ProbabilityTheory.mp_updateCoord`,
  `ProbabilityTheory.hasOpenPath_sinkAvoidingGraph_of_agree`,
  `ProbabilityTheory.pow_div_one_add_le_contactGraphicalMeasure_real_hittingEvent`.
-/

noncomputable section

open Filter MeasureTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Poisson stream restart and past-truncation helpers -/

public section StreamRestartHelpers

/-- Explicit finite-sum formula for `streamPartialSum`. -/
theorem streamPartialSum_eq_sum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Finset.sum_range_succ]

private def stNN (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := Real.toNNReal (w k)

private theorem meas_stNN (k : ℕ) : Measurable (stNN k) := (measurable_pi_apply k).real_toNNReal

private theorem iIndep_stNN : iIndepFun stNN poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_real_toNNReal

private theorem hasLaw_stNN (k : ℕ) :
    HasLaw (fun w ↦ (stNN k w : ℝ)) (expMeasure (1 : ℝ≥0)) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨(meas_stNN k).coe_nnreal_real.aemeasurable, ?_⟩
  change poissonStreamMeasure.map ((fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) ∘ fun w ↦ w k) = _
  rw [← Measure.map_map measurable_real_toNNReal.coe_nnreal_real (measurable_pi_apply k),
    poissonStreamMeasure_def, Measure.infinitePi_map_eval, Measure.map_congr
      ((ae_pos_expMeasure 1).mono fun x hx ↦ Real.coe_toNNReal x hx.le), Measure.map_id',
    NNReal.coe_one]

private theorem arrival_stNN_eq (n : ℕ) (w : ℕ → ℝ) :
    (arrival stNN n w : ℝ) = streamPartialSum n w := by
  rw [streamPartialSum_eq_sum]; simp [arrival_def, stNN, Real.coe_toNNReal']

private theorem tendsto_arrival_stNN_iff (w : ℕ → ℝ) :
    Tendsto (fun n ↦ arrival stNN n w) atTop atTop ↔
      Tendsto (fun n ↦ streamPartialSum n w) atTop atTop := by
  simp_rw [tendsto_atTop_atTop, ← arrival_stNN_eq]
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h (Real.toNNReal b)
    exact ⟨N, fun n hn ↦ (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr (hN n hn))⟩
  · obtain ⟨N, hN⟩ := h (b : ℝ)
    exact ⟨N, fun n hn ↦ NNReal.coe_le_coe.mp (hN n hn)⟩

private theorem ae_pos_psm : ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, 0 < w k := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ae_all_iff.mpr fun k ↦ ae_of_ae_map (measurable_pi_apply k).aemeasurable ?_
  rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]; exact ae_pos_expMeasure 1

private def stShift (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) : ℝ := (renewalRestart stNN t n w : ℝ)

private def stTrunc (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < renewalCountNat stNN t w then max (w n) 0 else (t : ℝ) + 1

private theorem meas_stShift (t : ℝ≥0) : Measurable (stShift t) :=
  measurable_pi_iff.mpr fun
    | 0 => by simpa [stShift, renewalRestart_zero] using
        (measurable_renewalExcess meas_stNN t).coe_nnreal_real
    | n + 1 => by
      have : (fun x ↦ stShift t x (n + 1)) = fun x ↦ (renewalUnusedTail stNN t x n : ℝ) :=
        funext fun x ↦ by simp [stShift, renewalRestart_succ, renewalUnusedTail_apply,
          Nat.add_right_comm]
      rw [this]; exact ((measurable_pi_apply n).comp
        (measurable_renewalUnusedTail meas_stNN t)).coe_nnreal_real

private theorem meas_stTrunc (t : ℝ≥0) : Measurable (stTrunc t) :=
  measurable_pi_iff.mpr fun n ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_renewalCountNat meas_stNN t))
      ((measurable_pi_apply n).max measurable_const) measurable_const

private theorem mp_stShift (t : ℝ≥0) :
    MeasurePreserving (stShift t) poissonStreamMeasure poissonStreamMeasure where
  measurable := meas_stShift t
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hid := identDistrib_renewalRestart_of_expMeasure meas_stNN iIndep_stNN hasLaw_stNN t
    have hcoe : Measurable fun (f : ℕ → ℝ≥0) (n : ℕ) ↦ (f n : ℝ) :=
      measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).coe_nnreal_real
    exact (hid.comp hcoe).map_eq.trans ((Measure.map_congr (ae_pos_psm.mono fun w hw ↦
      funext fun n ↦ Real.coe_toNNReal (w n) (hw n).le)).trans Measure.map_id')

private theorem indep_stTrunc_stShift (t : ℝ≥0) :
    IndepFun (stTrunc t) (stShift t) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let join : ℝ × (ℕ → ℝ≥0) → (ℕ → ℝ) := fun p ↦ fun | 0 => p.1 | n + 1 => (p.2 n : ℝ)
  have hjoin : Measurable join := measurable_pi_iff.mpr fun
    | 0 => measurable_fst | n + 1 => ((measurable_pi_apply n).comp measurable_snd).coe_nnreal_real
  let Y : (ℕ → ℝ) → ℝ × (ℕ → ℝ≥0) := fun w ↦
    ((renewalExcess stNN t w : ℝ), renewalUnusedTail stNN t w)
  have hY : Measurable Y := (measurable_renewalExcess meas_stNN t).coe_nnreal_real.prodMk
    (measurable_renewalUnusedTail meas_stNN t)
  have hsh : stShift t = join ∘ Y := funext fun w ↦ funext fun n ↦ by
    cases n <;> simp [stShift, join, Y, renewalRestart_zero, renewalRestart_succ,
      renewalUnusedTail_apply, Nat.add_right_comm]
  let L : Measure (ℝ × (ℕ → ℝ≥0)) := (expMeasure (1 : ℝ≥0)).prod
    (Measure.infinitePi fun _ : ℕ ↦ poissonStreamMeasure.map (stNN 0))
  have hlaw := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
    meas_stNN iIndep_stNN hasLaw_stNN
  have hcnt (n : ℕ) : MeasurableSet {w | renewalCountNat stNN t w = n} :=
    measurable_renewalCountNat meas_stNN t (measurableSet_singleton n)
  have hdisj {S : Set (ℕ → ℝ)} : Pairwise fun i j ↦
      Disjoint (S ∩ {w | renewalCountNat stNN t w = i})
        (S ∩ {w | renewalCountNat stNN t w = j}) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2)
  have hunion (S : Set (ℕ → ℝ)) : S = ⋃ n : ℕ, (S ∩ {w | renewalCountNat stNN t w = n}) := by
    ext; simp
  have hL_map : L.map join = poissonStreamMeasure := by
    have hmapY : poissonStreamMeasure.map Y = L := by
      ext C hC; rw [Measure.map_apply hY hC, hunion (Y ⁻¹' C),
        measure_iUnion hdisj fun n ↦ (hY hC).inter (hcnt n)]
      simp_rw [show ∀ n, poissonStreamMeasure (Y ⁻¹' C ∩ {w | renewalCountNat stNN t w = n}) =
          poissonStreamMeasure (Set.univ ∩ {w | renewalCountNat stNN t w = n}) * L C from fun n ↦ by
        simpa [Measure.map_apply hY hC, Measure.restrict_apply (hY hC), L, Y] using
          congrArg (fun ν : Measure _ ↦ ν C) (hlaw n MeasurableSet.univ t), ENNReal.tsum_mul_right]
      rw [← measure_iUnion hdisj fun n ↦ MeasurableSet.univ.inter (hcnt n), ← hunion Set.univ,
        measure_univ, one_mul]
    rw [← hmapY, Measure.map_map hjoin hY, ← hsh, (mp_stShift t).map_eq]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  rw [show stTrunc t ⁻¹' A ∩ stShift t ⁻¹' B = stTrunc t ⁻¹' A ∩ Y ⁻¹' (join ⁻¹' B) from by
        rw [hsh, Set.preimage_comp],
    hunion (stTrunc t ⁻¹' A ∩ Y ⁻¹' (join ⁻¹' B)),
    measure_iUnion hdisj fun n ↦ ((meas_stTrunc t hA).inter (hY (hjoin hB))).inter (hcnt n)]
  have hterm (n : ℕ) : poissonStreamMeasure
      ((stTrunc t ⁻¹' A ∩ Y ⁻¹' (join ⁻¹' B)) ∩ {w | renewalCountNat stNN t w = n}) =
      poissonStreamMeasure (stTrunc t ⁻¹' A ∩ {w | renewalCountNat stNN t w = n}) *
        poissonStreamMeasure B := by
    let pad (v : Fin n → ℝ≥0) (k : ℕ) : ℝ := if hk : k < n then (v ⟨k, hk⟩ : ℝ) else (t : ℝ) + 1
    have hpad : Measurable pad := measurable_pi_iff.mpr fun k ↦ by
      by_cases hk : k < n
      · simpa [pad, hk] using (measurable_pi_apply (⟨k, hk⟩ : Fin n)).coe_nnreal_real
      · simp [pad, hk]
    have hslice : stTrunc t ⁻¹' A ∩ {w | renewalCountNat stNN t w = n} =
        {w | (fun i : Fin n ↦ stNN i w) ∈ pad ⁻¹' A ∧ renewalCountNat stNN t w = n} := by
      ext w
      have hpad_eq (hn : renewalCountNat stNN t w = n) :
          pad (fun i : Fin n ↦ stNN i w) = stTrunc t w := funext fun k ↦ by
        by_cases hk : k < n <;> simp [pad, stTrunc, hn, hk, stNN, Real.coe_toNNReal']
      exact ⟨fun ⟨ha, hn⟩ ↦ ⟨by simpa [Set.mem_preimage, hpad_eq hn] using ha, hn⟩,
        fun ⟨ha, hn⟩ ↦ ⟨by simpa [Set.mem_preimage, hpad_eq hn] using ha, hn⟩⟩
    have hs := congrArg (fun ν : Measure (ℝ × (ℕ → ℝ≥0)) ↦ ν (join ⁻¹' B)) (hlaw n (hpad hA) t)
    change (poissonStreamMeasure.restrict _).map Y (join ⁻¹' B) =
      (poissonStreamMeasure _ • L) (join ⁻¹' B) at hs
    rw [Measure.map_apply hY (hjoin hB), Measure.restrict_apply (hY (hjoin hB)),
      ← hslice, smul_apply, smul_eq_mul] at hs
    rw [show (stTrunc t ⁻¹' A ∩ Y ⁻¹' (join ⁻¹' B)) ∩ {w | renewalCountNat stNN t w = n} =
        Y ⁻¹' (join ⁻¹' B) ∩ (stTrunc t ⁻¹' A ∩ {w | renewalCountNat stNN t w = n}) by
          ext; simp only [Set.mem_inter_iff]; tauto, hs, ← Measure.map_apply hjoin hB, hL_map]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  rw [← measure_iUnion hdisj fun n ↦ (meas_stTrunc t hA).inter (hcnt n), ← hunion (stTrunc t ⁻¹' A),
    ← Measure.map_apply (meas_stShift t) hB, (mp_stShift t).map_eq]

private theorem mem_range_streamArrival_stTrunc_iff {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival stNN n w) atTop atTop)
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) {τ : ℝ} (hτ : τ ≤ (t : ℝ)) :
    (∃ n : ℕ, streamArrival r n (stTrunc (Real.toNNReal r * t) w) = τ) ↔
      ∃ n : ℕ, streamArrival r n w = τ := by
  let rt : ℝ≥0 := Real.toNNReal r * t
  have hrt : (rt : ℝ) = r * (t : ℝ) := by simp [rt, Real.coe_toNNReal r hr.le]
  have hlt_eq (k : ℕ) (hk : k ≤ renewalCountNat stNN rt w) :
      streamPartialSum k (stTrunc rt w) = streamPartialSum k w := by
    rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [stTrunc, (Finset.mem_range.mp hj).trans_le hk]
  constructor <;> rintro ⟨n, hn⟩ <;> by_cases hlt : n < renewalCountNat stNN rt w
  · refine ⟨n, ?_⟩
    simp only [streamArrival_def, hr, ↓reduceIte] at hn ⊢
    rwa [hlt_eq (n + 1) (Nat.succ_le_of_lt hlt)] at hn
  · have ht1 : max (stTrunc rt w n) 0 = (rt : ℝ) + 1 := by
      rw [stTrunc, ite_eq_right hlt, max_eq_left (by positivity)]
    have hgt : (rt : ℝ) < streamPartialSum (n + 1) (stTrunc rt w) := by
      linarith [streamPartialSum_nonneg n (stTrunc rt w), streamPartialSum_succ n (stTrunc rt w)]
    rw [hrt] at hgt; simp only [streamArrival_def, hr, ↓reduceIte] at hn
    linarith [(lt_div_iff₀ hr).mpr (by linarith : (t : ℝ) * r < streamPartialSum (n + 1) _)]
  · refine ⟨n, ?_⟩
    simp only [streamArrival_def, hr, ↓reduceIte] at hn ⊢
    rwa [hlt_eq (n + 1) (Nat.succ_le_of_lt hlt)]
  · have hgt : (rt : ℝ) < streamPartialSum (n + 1) w := by
      rw [← arrival_stNN_eq]
      exact_mod_cast not_le.mp fun h ↦
        (Nat.lt_succ_of_le (not_lt.mp hlt)).not_ge ((le_renewalCountNat_iff hw).mpr h)
    rw [hrt] at hgt; simp only [streamArrival_def, hr, ↓reduceIte] at hn
    linarith [(lt_div_iff₀ hr).mpr (by linarith : (t : ℝ) * r < streamPartialSum (n + 1) w)]

private theorem mem_range_streamArrival_stShift_iff {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival stNN n w) atTop atTop)
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (hno : ∀ n : ℕ, streamArrival r n w ≠ (t : ℝ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ n : ℕ, streamArrival r n (stShift (Real.toNNReal r * t) w) = τ) ↔
      ∃ m : ℕ, streamArrival r m w = (t : ℝ) + τ := by
  let rt : ℝ≥0 := Real.toNNReal r * t
  have hrt : (rt : ℝ) = r * (t : ℝ) := by simp [rt, Real.coe_toNNReal r hr.le]
  have hps (n : ℕ) : (rt : ℝ) + streamPartialSum (n + 1) (stShift rt w) =
      streamPartialSum (renewalCountNat stNN rt w + n + 1) w := by
    rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
    simpa [NNReal.coe_add, arrival_def, stShift, stNN, Real.coe_toNNReal',
      max_eq_left (NNReal.coe_nonneg _)] using
      congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (add_arrival_renewalRestart hw rt n)
  constructor
  · rintro ⟨n, hn⟩; refine ⟨renewalCountNat stNN rt w + n, ?_⟩
    have h1 := hps n; rw [hrt] at h1; simp only [streamArrival_def, hr, ↓reduceIte] at hn ⊢
    rw [← h1, add_div, mul_div_cancel_left₀ _ hr.ne', hn]
  · rintro ⟨m, hm⟩
    have hgt_t : (t : ℝ) < streamArrival r m w :=
      hτ.eq_or_lt.elim (fun h ↦ (hno m (by simpa [← h] using hm)).elim) (fun _ ↦ by linarith)
    have hgt_ps : (rt : ℝ) < streamPartialSum (m + 1) w := by
      rw [hrt]; simp only [streamArrival_def, hr, ↓reduceIte] at hgt_t
      linarith [(lt_div_iff₀ hr).mp hgt_t]
    have hcm : renewalCountNat stNN rt w ≤ m := by
      by_contra hlt; have hle : streamPartialSum (m + 1) w ≤ (rt : ℝ) := by
        rw [← arrival_stNN_eq]
        exact_mod_cast (le_renewalCountNat_iff hw).mp (Nat.succ_le_of_lt (not_le.mp hlt))
      linarith
    refine ⟨m - renewalCountNat stNN rt w, ?_⟩
    have h1 := hps (m - renewalCountNat stNN rt w)
    rw [show renewalCountNat stNN rt w + (m - renewalCountNat stNN rt w) + 1 = m + 1 by omega,
      hrt] at h1
    simp only [streamArrival_def, hr, ↓reduceIte] at hm ⊢
    have hm' : streamPartialSum (m + 1) w = r * ((t : ℝ) + τ) := by rw [← hm]; field_simp [hr.ne']
    rw [show streamPartialSum (m - renewalCountNat stNN rt w + 1) (stShift rt w) = r * τ by
      linarith, mul_div_cancel_left₀ _ hr.ne']

private theorem indepFun_pi_coordwise {ι γ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace γ]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f g : (i : ι) → Ω i → γ} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, IndepFun (f i) (g i) (μ i)) :
    IndepFun (fun (ω : ∀ i, Ω i) i ↦ f i (ω i)) (fun (ω : ∀ i, Ω i) i ↦ g i (ω i))
      (Measure.infinitePi μ) := by
  let X : (i : ι) → Bool → (∀ i, Ω i) → γ := fun i b ω ↦ if b then g i (ω i) else f i (ω i)
  have hXm : ∀ i b, Measurable (X i b) := fun i b ↦ by
    cases b <;> [exact (hf i).comp (measurable_pi_apply i);
      exact (hg i).comp (measurable_pi_apply i)]
  have h1 : iIndepFun (fun i ω ↦ (X i · ω)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun i x (b : Bool) ↦ if b then g i x else f i x)
      (fun i ↦ measurable_pi_iff.mpr fun b ↦ by cases b <;> [exact hf i; exact hg i])
  have h2 (i : ι) : iIndepFun (X i) (Measure.infinitePi μ) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S E hE
    have hmp := measurePreserving_eval_infinitePi μ i
    have hm_b (b : Bool) (hb : b ∈ S) :
        MeasurableSet ((fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) := by
      cases b <;> [exact hf i (hE false hb); exact hg i (hE true hb)]
    have hm_int : MeasurableSet
        (⋂ b ∈ (S : Set Bool), (fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) :=
      MeasurableSet.biInter S.countable_toSet fun b hb ↦ hm_b b hb
    have hprod : ∏ b ∈ S, Measure.infinitePi μ (X i b ⁻¹' E b) =
        ∏ b ∈ S, μ i ((fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) :=
      Finset.prod_congr rfl fun b hb ↦ hmp.measure_preimage (hm_b b hb).nullMeasurableSet
    rw [show ⋂ b ∈ S, X i b ⁻¹' E b = Function.eval i ⁻¹'
        (⋂ b ∈ (S : Set Bool), (fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) from by
          ext; simp [X],
      hmp.measure_preimage hm_int.nullMeasurableSet, hprod]
    by_cases ht : true ∈ S <;> by_cases hf' : false ∈ S
    · rw [show S = {false, true} by ext b; cases b <;> simp [ht, hf'],
        Finset.prod_pair (by decide : false ≠ true),
        show (⋂ b ∈ (({false, true} : Finset Bool) : Set Bool),
            (fun x : Ω i ↦ if b then g i x else f i x) ⁻¹' E b) =
            f i ⁻¹' E false ∩ g i ⁻¹' E true by ext x; simp [Bool.forall_bool]]
      exact (hfg i).measure_inter_preimage_eq_mul (E false) (E true) (hE false hf') (hE true ht)
    · rw [show S = {true} by ext b; cases b <;> simp [ht, hf']]; simp
    · rw [show S = {false} by ext b; cases b <;> simp [ht, hf']]; simp
    · rw [show S = ∅ by ext b; cases b <;> simp [ht, hf']]; simp
  exact ((iIndepFun_uncurry' hXm h1 h2).indepFun_set {p : ι × Bool | p.2 = false}
    {p : ι × Bool | p.2 = true}
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2))
    (fun p ↦ hXm p.1 p.2)).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i, false), rfl⟩ : _))
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨(i, true), rfl⟩ : _))

/-- Almost-sure set of canonical graphical samples whose inter-arrival increments are strictly
positive and whose partial sums diverge to `+∞` on every clock stream. -/
@[expose] def goodSampleSet (V : Type*) : Set (ContactGraphicalSample V) :=
  {ω | ∀ i : ContactStreamIndex V, (∀ k : ℕ, 0 < ω i k) ∧
    Tendsto (fun n ↦ streamPartialSum n (ω i)) atTop atTop}

/-- Definitional expansion of `goodSampleSet`. -/
theorem goodSampleSet_def (V : Type*) :
    goodSampleSet V = {ω | ∀ i : ContactStreamIndex V, (∀ k : ℕ, 0 < ω i k) ∧
      Tendsto (fun n ↦ streamPartialSum n (ω i)) atTop atTop} := rfl

/-- Membership characterization of `goodSampleSet V`. -/
theorem mem_goodSampleSet_iff {V : Type*} {ω : ContactGraphicalSample V} :
    ω ∈ goodSampleSet V ↔ ∀ i : ContactStreamIndex V, (∀ k : ℕ, 0 < ω i k) ∧
      Tendsto (fun n ↦ streamPartialSum n (ω i)) atTop atTop := Iff.rfl

/-- Almost every canonical graphical sample lies in `goodSampleSet V`. -/
theorem ae_mem_goodSampleSet {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ω ∈ goodSampleSet V :=
  ae_all_iff.mpr fun i ↦ by
    have hmap : (contactGraphicalMeasure V).map (fun ω ↦ ω i) = poissonStreamMeasure := by
      rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
    have h1 : ∀ᵐ w ∂poissonStreamMeasure, (∀ k : ℕ, 0 < w k) ∧
        Tendsto (fun n ↦ streamPartialSum n w) atTop atTop :=
      ae_pos_psm.and ((ae_tendsto_arrival_atTop_of_expMeasure iIndep_stNN hasLaw_stNN).mono
        fun w hw ↦ (tendsto_arrival_stNN_iff w).mp hw)
    rw [← hmap] at h1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1

/-- Almost surely no recovery or transmission arrow mark occurs at a fixed nonnegative time `t`. -/
theorem ae_noMarkAt_sample {V : Type*} [Countable V] (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (∀ u : V, t ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : V, (t, 0) ∉ (canonicalHarrisEnv rate ω).arrows u v) := by
  have hcoord (i : ContactStreamIndex V) {r : ℝ} (hr : 0 < r) (n : ℕ) :
      ∀ᵐ ω ∂(contactGraphicalMeasure V), streamArrival r n (ω i) ≠ t := by
    rw [ae_iff, show {ω : ContactGraphicalSample V | ¬ streamArrival r n (ω i) ≠ t} =
        (fun ω ↦ ω i) ⁻¹' {w | streamArrival r n w = t} from by ext; simp,
      ← Measure.map_apply (measurable_pi_apply i)
        (measurable_streamArrival r n (measurableSet_singleton t)),
      contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
    exact poissonStreamMeasure_streamArrival_eq_zero hr n t
  have harr : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (u v : V) (n : ℕ), (arrowArrival rate u v n ω).1 ≠ t := by
    by_cases hrate : 0 < rate
    · exact ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun n ↦
        hcoord (.inr (u, v)) hrate n
    · exact ae_of_all _ fun _ _ _ _ ↦ by
        simp only [arrowArrival_def, streamArrival_def, hrate, ↓reduceIte]
        linarith
  filter_upwards [ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun n ↦ hcoord (.inl u) one_pos n, harr]
    with ω hr ha
  exact ⟨fun u ⟨n, hn⟩ ↦ hr u n hn, fun u v ⟨n, hn⟩ ↦ ha u v n (congrArg Prod.fst hn)⟩

/-- Post-`t` renewal restart of a canonical graphical sample `ω`, advancing every recovery stream
by `t` and every transmission stream by `Real.toNNReal rate * t`. -/
def sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => stShift t (ω (.inl u))
  | .inr p => stShift (Real.toNNReal rate * t) (ω (.inr p))

/-- Past truncation of a canonical graphical sample `ω` at time `t`, retaining all recovery and
transmission marks up to time `t` and pushing subsequent marks strictly past `t`. -/
def sampTrunc {V : Type*} (rate : ℝ) (t : ℝ≥0) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => stTrunc t (ω (.inl u))
  | .inr p => stTrunc (Real.toNNReal rate * t) (ω (.inr p))

/-- Measurability of the graphical stream restart map `sampShift rate t`. -/
theorem meas_sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    Measurable (sampShift (V := V) rate t) :=
  measurable_pi_iff.mpr fun i ↦ by
    cases i <;> [exact (meas_stShift t).comp (measurable_pi_apply _);
      exact (meas_stShift _).comp (measurable_pi_apply _)]

/-- Measurability of the graphical past-truncation map `sampTrunc rate t`. -/
theorem meas_sampTrunc {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    Measurable (sampTrunc (V := V) rate t) :=
  measurable_pi_iff.mpr fun i ↦ by
    cases i <;> [exact (meas_stTrunc t).comp (measurable_pi_apply _);
      exact (meas_stTrunc _).comp (measurable_pi_apply _)]

/-- Alias for `meas_sampShift` following standard Mathlib naming. -/
theorem measurable_sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    Measurable (sampShift (V := V) rate t) := meas_sampShift rate t

/-- Alias for `meas_sampTrunc` following standard Mathlib naming. -/
theorem measurable_sampTrunc {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    Measurable (sampTrunc (V := V) rate t) := meas_sampTrunc rate t

/-- `sampShift rate t` preserves `contactGraphicalMeasure V`. -/
theorem mp_sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    MeasurePreserving (sampShift (V := V) rate t)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) where
  measurable := meas_sampShift rate t
  map_eq := by
    rw [contactGraphicalMeasure_def]
    refine Measure.eq_infinitePi (fun _ ↦ poissonStreamMeasure) fun s A hA ↦ ?_
    rw [Measure.map_apply (meas_sampShift rate t)
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i),
      show sampShift rate t ⁻¹' (s : Set (ContactStreamIndex V)).pi A =
        (s : Set (ContactStreamIndex V)).pi fun i ↦ match i with
          | .inl _ => stShift t ⁻¹' A i | .inr _ => stShift (Real.toNNReal rate * t) ⁻¹' A i from
        by ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
           exact forall₂_congr fun i _ ↦ by cases i <;> rfl,
      Measure.infinitePi_pi _ fun i _ ↦ by
        cases i <;> [exact meas_stShift t (hA _); exact meas_stShift _ (hA _)]]
    exact Finset.prod_congr rfl fun i _ ↦ by
      cases i <;> [rw [← Measure.map_apply (meas_stShift t) (hA _), (mp_stShift t).map_eq];
        rw [← Measure.map_apply (meas_stShift _) (hA _), (mp_stShift _).map_eq]]

/-- Past truncation `sampTrunc rate t` and post-`t` restart `sampShift rate t` are independent
under `contactGraphicalMeasure V`. -/
theorem indep_sampTrunc_sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    IndepFun (sampTrunc (V := V) rate t) (sampShift (V := V) rate t)
      (contactGraphicalMeasure V) := by
  let f : ContactStreamIndex V → (ℕ → ℝ) → (ℕ → ℝ) := fun
    | .inl _ => stTrunc t | .inr _ => stTrunc (Real.toNNReal rate * t)
  let g : ContactStreamIndex V → (ℕ → ℝ) → (ℕ → ℝ) := fun
    | .inl _ => stShift t | .inr _ => stShift (Real.toNNReal rate * t)
  rw [show sampTrunc (V := V) rate t = fun ω i ↦ f i (ω i) from by funext ω i; cases i <;> rfl,
    show sampShift (V := V) rate t = fun ω i ↦ g i (ω i) from by funext ω i; cases i <;> rfl,
    contactGraphicalMeasure_def]
  exact indepFun_pi_coordwise (fun i ↦ by cases i <;> [exact meas_stTrunc t; exact meas_stTrunc _])
    (fun i ↦ by cases i <;> [exact meas_stShift t; exact meas_stShift _])
    (fun i ↦ by cases i <;> [exact indep_stTrunc_stShift t; exact indep_stTrunc_stShift _])

/-- Alias for `mp_sampShift` following standard Mathlib naming. -/
theorem measurePreserving_sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    MeasurePreserving (sampShift (V := V) rate t)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) := mp_sampShift rate t

/-- Alias for `indep_sampTrunc_sampShift` following standard Mathlib naming. -/
theorem indepFun_sampTrunc_sampShift {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    IndepFun (sampTrunc (V := V) rate t) (sampShift (V := V) rate t)
      (contactGraphicalMeasure V) := indep_sampTrunc_sampShift rate t

/-- Shifting a good graphical sample with no recovery mark at `t` shifts the unit-rate recovery
arrival stream at `x` by `t`. -/
theorem exists_streamArrival_sampShift_inl_iff {V : Type*} {rate : ℝ} {t : ℝ≥0}
    {ω : ContactGraphicalSample V} (hω : ω ∈ goodSampleSet V) {x : V}
    (hno : (t : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries x) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ n : ℕ, streamArrival 1 n (sampShift rate t ω (.inl x)) = τ) ↔
      ∃ m : ℕ, streamArrival 1 m (ω (.inl x)) = (t : ℝ) + τ := by
  simpa [sampShift] using mem_range_streamArrival_stShift_iff
    ((tendsto_arrival_stNN_iff _).mpr (hω (.inl x)).2) one_pos t (fun n hn ↦ hno ⟨n, hn⟩) hτ

/-- Shifting a good graphical sample with no `(x, y)` arrow mark at `t` shifts the rate-`rate`
transmission arrival stream on `(x, y)` by `t`. -/
theorem exists_streamArrival_sampShift_inr_iff {V : Type*} {rate : ℝ} (hrate : 0 < rate)
    {t : ℝ≥0} {ω : ContactGraphicalSample V} (hω : ω ∈ goodSampleSet V) {x y : V}
    (hno : ((t : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows x y) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ n : ℕ, streamArrival rate n (sampShift rate t ω (.inr (x, y))) = τ) ↔
      ∃ m : ℕ, streamArrival rate m (ω (.inr (x, y))) = (t : ℝ) + τ := by
  simpa [sampShift] using mem_range_streamArrival_stShift_iff
    ((tendsto_arrival_stNN_iff _).mpr (hω (.inr (x, y))).2) hrate t
    (fun n hn ↦ hno ⟨n, Prod.ext hn rfl⟩) hτ

/-- Truncating a good graphical sample at `t` preserves recovery times at or before `t`. -/
theorem mem_recoveries_canonicalHarrisEnv_sampTrunc_iff {V : Type*} {rate : ℝ} {t : ℝ≥0}
    {ω : ContactGraphicalSample V} (hω : ω ∈ goodSampleSet V) {x : V} {τ : ℝ}
    (hτ : τ ≤ (t : ℝ)) :
    τ ∈ (canonicalHarrisEnv rate (sampTrunc rate t ω)).recoveries x ↔
      τ ∈ (canonicalHarrisEnv rate ω).recoveries x := by
  simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, sampTrunc] using
    mem_range_streamArrival_stTrunc_iff ((tendsto_arrival_stNN_iff _).mpr (hω (.inl x)).2)
      one_pos t hτ

/-- Shifting a good graphical sample with no recovery mark at `t` shifts recovery times at `x`
by `t`. -/
theorem mem_recoveries_canonicalHarrisEnv_sampShift_iff {V : Type*} {rate : ℝ} {t : ℝ≥0}
    {ω : ContactGraphicalSample V} (hω : ω ∈ goodSampleSet V) {x : V}
    (hno : (t : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries x) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ∈ (canonicalHarrisEnv rate (sampShift rate t ω)).recoveries x ↔
      (t : ℝ) + τ ∈ (canonicalHarrisEnv rate ω).recoveries x := by
  simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] using
    exists_streamArrival_sampShift_inl_iff hω hno hτ

/-- Truncating a good graphical sample at `t` preserves active transmission arrows at or before
`t`. -/
theorem hasActiveArrow_canonicalHarrisEnv_sampTrunc_iff {V : Type*} {G : SimpleGraph V}
    {rate : ℝ} (hrate : 0 < rate) {t : ℝ≥0} {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodSampleSet V) {x y : V} {τ : ℝ} (hτ : τ ≤ (t : ℝ)) :
    (canonicalHarrisEnv rate (sampTrunc rate t ω)).HasActiveArrow G rate x y τ ↔
      (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y τ := by
  simp only [hasActiveArrow_canonicalHarrisEnv_iff, sampTrunc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    mem_range_streamArrival_stTrunc_iff ((tendsto_arrival_stNN_iff _).mpr (hω (.inr (x, y))).2)
      hrate t hτ

/-- Shifting a good graphical sample with no `(x, y)` arrow mark at `t` shifts active transmission
arrows from `x` to `y` by `t`. -/
theorem hasActiveArrow_canonicalHarrisEnv_sampShift_iff {V : Type*} {G : SimpleGraph V}
    {rate : ℝ} (hrate : 0 < rate) {t : ℝ≥0} {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodSampleSet V) {x y : V}
    (hno : ((t : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows x y) {τ : ℝ} (hτ : 0 ≤ τ) :
    (canonicalHarrisEnv rate (sampShift rate t ω)).HasActiveArrow G rate x y τ ↔
      (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y ((t : ℝ) + τ) := by
  simp only [hasActiveArrow_canonicalHarrisEnv_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_streamArrival_sampShift_inr_iff hrate hω hno hτ

private theorem hasOpenPath_shift_of_maps {V : Type*} {ω₁ ω₂ : HarrisEnv V} {G : SimpleGraph V}
    {rate δ s t : ℝ} {u v : V}
    (hrec : ∀ x τ, s ≤ τ → τ ≤ t → τ + δ ∈ ω₂.recoveries x → τ ∈ ω₁.recoveries x)
    (harr : ∀ x y τ, s ≤ τ → τ ≤ t →
      ω₁.HasActiveArrow G rate x y τ → ω₂.HasActiveArrow G rate x y (τ + δ))
    (hp : ω₁.HasOpenPath G rate s u t v) : ω₂.HasOpenPath G rate (s + δ) u (t + δ) v := by
  induction hp with
  | @residence a b x hab hf =>
    refine .residence (by linarith) ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦ ?_)
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf (τ - δ)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (hrec x (τ - δ) (by linarith [hτ.1]) (by linarith [hτ.2]) (by simpa using hm))
  | @arrowStep a m b x y _ ham hmb hf ha _ ih =>
    refine .arrowStep (by linarith) (by linarith)
      ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦ ?_)
      (harr x y m ham hmb ha)
      (ih (fun z τ h1 h2 ↦ hrec z τ (ham.trans h1) h2)
        (fun z w τ h1 h2 ↦ harr z w τ (ham.trans h1) h2))
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf (τ - δ)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (hrec x (τ - δ) (by linarith [hτ.1]) (by linarith [hτ.2]) (by simpa using hm))

/-- Open paths ending at or before `t` are preserved by past truncation `sampTrunc rate t` on
`goodSampleSet V`. -/
theorem hasOpenPath_sampTrunc_iff {V : Type*} {G : SimpleGraph V} {rate : ℝ}
    (hrate : 0 < rate) {t : ℝ≥0} {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodSampleSet V) {s t' : ℝ} (ht' : t' ≤ (t : ℝ)) {u v : V} :
    (canonicalHarrisEnv rate (sampTrunc rate t ω)).HasOpenPath G rate s u t' v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate s u t' v := by
  constructor <;> intro hp
  · simpa using hasOpenPath_shift_of_maps (δ := 0)
      (fun x τ _ h2 h ↦ by
        rw [add_zero] at h
        exact (mem_recoveries_canonicalHarrisEnv_sampTrunc_iff hω (h2.trans ht')).mpr h)
      (fun x y τ _ h2 h ↦ by
        rw [add_zero]
        exact (hasActiveArrow_canonicalHarrisEnv_sampTrunc_iff hrate hω (h2.trans ht')).mp h) hp
  · simpa using hasOpenPath_shift_of_maps (δ := 0)
      (fun x τ _ h2 h ↦ by
        rw [add_zero] at h
        exact (mem_recoveries_canonicalHarrisEnv_sampTrunc_iff hω (h2.trans ht')).mp h)
      (fun x y τ _ h2 h ↦ by
        rw [add_zero]
        exact (hasActiveArrow_canonicalHarrisEnv_sampTrunc_iff hrate hω (h2.trans ht')).mpr h) hp

/-- Open paths starting at or after `0` in `sampShift rate t ω` correspond to open paths shifted
by `t` in `ω`, for `ω ∈ goodSampleSet V` with no marks at time `t`. -/
theorem hasOpenPath_sampShift_iff {V : Type*} {G : SimpleGraph V} {rate : ℝ}
    (hrate : 0 < rate) {t : ℝ≥0} {ω : ContactGraphicalSample V} (hω : ω ∈ goodSampleSet V)
    (hno : (∀ u : V, (t : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : V, ((t : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v))
    {s s' : ℝ} (hs : 0 ≤ s) {u v : V} :
    (canonicalHarrisEnv rate (sampShift rate t ω)).HasOpenPath G rate s u s' v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate ((t : ℝ) + s) u ((t : ℝ) + s') v := by
  constructor <;> intro hp
  · simpa [add_comm] using hasOpenPath_shift_of_maps (δ := (t : ℝ))
      (fun x τ h1 _ h ↦ by
        rw [add_comm] at h
        exact (mem_recoveries_canonicalHarrisEnv_sampShift_iff hω (hno.1 x) (hs.trans h1)).mpr h)
      (fun x y τ h1 _ h ↦ by
        rw [add_comm]
        exact (hasActiveArrow_canonicalHarrisEnv_sampShift_iff hrate hω (hno.2 x y)
          (hs.trans h1)).mp h) hp
  · simpa [add_sub_cancel_left] using hasOpenPath_shift_of_maps (δ := -(t : ℝ))
      (fun x τ h1 _ h ↦ by
        rw [← sub_eq_add_neg] at h
        have h' := (mem_recoveries_canonicalHarrisEnv_sampShift_iff hω (hno.1 x) (by linarith)).mp h
        rwa [add_sub_cancel] at h')
      (fun x y τ h1 _ h ↦ by
        rw [← sub_eq_add_neg]
        refine (hasActiveArrow_canonicalHarrisEnv_sampShift_iff hrate hω (hno.2 x y)
          (by linarith)).mpr ?_
        rwa [add_sub_cancel]) hp

end StreamRestartHelpers

@[expose] public section

/-! ### Additive weighted observables and generator drift -/

section AdditiveWeight

variable {V W : Type*}

/-- Additive weighted observable $\sum_{x \in \xi} w(x)$ on finite configurations `Finset W`. -/
def contactAdditiveWeight (w : W → ℝ) (ξ : Finset W) : ℝ := ∑ x ∈ ξ, w x

/-- Definitional expansion of `contactAdditiveWeight`. -/
theorem contactAdditiveWeight_def (w : W → ℝ) (ξ : Finset W) :
    contactAdditiveWeight w ξ = ∑ x ∈ ξ, w x := rfl

@[simp, grind =] theorem contactAdditiveWeight_empty (w : W → ℝ) :
    contactAdditiveWeight w ∅ = 0 := by simp [contactAdditiveWeight]

@[simp, grind =] theorem contactAdditiveWeight_singleton (w : W → ℝ) (x : W) :
    contactAdditiveWeight w {x} = w x := by simp [contactAdditiveWeight]

/-- Nonnegativity of `contactAdditiveWeight` for nonnegative weights. -/
theorem contactAdditiveWeight_nonneg {w : W → ℝ} (hw : ∀ x, 0 ≤ w x) (ξ : Finset W) :
    0 ≤ contactAdditiveWeight w ξ := Finset.sum_nonneg fun x _ ↦ hw x

/-- Inclusion monotonicity of `contactAdditiveWeight` for nonnegative weights. -/
theorem contactAdditiveWeight_mono {w : W → ℝ} (hw : ∀ x, 0 ≤ w x) :
    Monotone (contactAdditiveWeight w) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ hw x

/-- Exact contact generator identity for additive weighted observables on a finite graph:
$\mathcal{L}_{H, \lambda}\!\left(\sum_{x \in \xi} w(x)\right) =
\sum_{x \in \xi} \left(-w(x) + \lambda \sum_{y \sim x} \mathbf{1}_{y \notin \xi} w(y)\right)$
for $\lambda \ge 0$. -/
theorem contactGenerator_contactAdditiveWeight [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [H.LocallyFinite] {rate : ℝ} (hrate : 0 ≤ rate)
    (w : W → ℝ) (ξ : Finset W) :
    contactGenerator H rate (contactAdditiveWeight w) ξ =
      ∑ x ∈ ξ, (-w x + rate * ∑ y ∈ H.neighborFinset x, if y ∈ ξ then 0 else w y) := by
  classical
  rw [contactGenerator_apply, max_eq_left hrate]
  have hrec : ∑ u : W, (contactAdditiveWeight w (contactRecoveryJump u ξ) -
      contactAdditiveWeight w ξ) = ∑ x ∈ ξ, (-w x) := by
    have ht (u : W) : contactAdditiveWeight w (contactRecoveryJump u ξ) -
        contactAdditiveWeight w ξ = if u ∈ ξ then -w u else 0 := by
      rw [contactRecoveryJump_def]; by_cases hu : u ∈ ξ
      · simp only [hu, ↓reduceIte, contactAdditiveWeight]; linarith [Finset.add_sum_erase ξ w hu]
      · simp [hu]
    simp_rw [ht]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have harr : ∑ u : W, ∑ v : W, Set.indicator {p : W × W | H.Adj p.1 p.2}
      (fun p ↦ contactAdditiveWeight w (contactArrowJump H p.1 p.2 ξ) -
        contactAdditiveWeight w ξ) (u, v) =
      ∑ x ∈ ξ, ∑ y ∈ H.neighborFinset x, if y ∈ ξ then 0 else w y := by
    have hu (u : W) : ∑ v : W, Set.indicator {p : W × W | H.Adj p.1 p.2}
        (fun p ↦ contactAdditiveWeight w (contactArrowJump H p.1 p.2 ξ) -
          contactAdditiveWeight w ξ) (u, v) =
        if u ∈ ξ then ∑ y ∈ H.neighborFinset u, if y ∈ ξ then 0 else w y else 0 := by
      by_cases h : u ∈ ξ
      · rw [ite_eq_left h]
        have hv (v : W) : Set.indicator {p : W × W | H.Adj p.1 p.2}
            (fun p ↦ contactAdditiveWeight w (contactArrowJump H p.1 p.2 ξ) -
              contactAdditiveWeight w ξ) (u, v) =
            if v ∈ H.neighborFinset u then (if v ∈ ξ then 0 else w v) else 0 := by
          by_cases hadj : H.Adj u v
          · rw [Set.indicator_of_mem (show (u, v) ∈ {p : W × W | H.Adj p.1 p.2} from hadj),
              ite_eq_left ((H.mem_neighborFinset u v).mpr hadj), contactArrowJump_def,
              ite_eq_left ⟨h, hadj⟩]
            by_cases hv : v ∈ ξ
            · simp [hv, Finset.insert_eq_of_mem hv]
            · simp [hv, contactAdditiveWeight, Finset.sum_insert hv]
          · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : W × W | H.Adj p.1 p.2} from hadj),
              ite_eq_right (by rwa [H.mem_neighborFinset])]
        simp_rw [hv]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hadj : H.Adj u v
        · rw [Set.indicator_of_mem (show (u, v) ∈ {p : W × W | H.Adj p.1 p.2} from hadj)]
          simp [contactArrowJump_def, h]
        · exact Set.indicator_of_notMem (show (u, v) ∉ {p : W × W | H.Adj p.1 p.2} from hadj) _
    simp_rw [hu]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrec, harr, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Upper bound for the contact generator on nonnegative additive weighted observables:
for $\lambda \ge 0$ and $w \ge 0$,
$\mathcal{L}_{H, \lambda}\!\left(\sum_{x \in \xi} w(x)\right) \le
\sum_{x \in \xi} \left(-w(x) + \lambda \sum_{y \sim x} w(y)\right)$. -/
theorem contactGenerator_contactAdditiveWeight_le [Fintype W] (H : SimpleGraph W)
    [H.LocallyFinite] {rate : ℝ} (hrate : 0 ≤ rate) {w : W → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ξ : Finset W) :
    contactGenerator H rate (contactAdditiveWeight w) ξ ≤
      ∑ x ∈ ξ, (-w x + rate * ∑ y ∈ H.neighborFinset x, w y) := by
  classical
  rw [contactGenerator_contactAdditiveWeight H hrate w ξ]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsum : (∑ y ∈ H.neighborFinset x, if y ∈ ξ then 0 else w y) ≤
      ∑ y ∈ H.neighborFinset x, w y :=
    Finset.sum_le_sum fun y _ ↦ by split_ifs <;> [exact hw y; exact le_rfl]
  linarith [mul_le_mul_of_nonneg_left hsum hrate]

/-- Distance-weighted additive observable $\sum_{x \in \xi} \theta^{d_G(f(x), y)}$. -/
def weightedDistObs (G : SimpleGraph V) (y : V) (θ : ℝ) (f : W → V) (ξ : Finset W) : ℝ :=
  contactAdditiveWeight (fun x ↦ θ ^ G.dist (f x) y) ξ

/-- Definitional expansion of `weightedDistObs`. -/
theorem weightedDistObs_def (G : SimpleGraph V) (y : V) (θ : ℝ) (f : W → V) (ξ : Finset W) :
    weightedDistObs G y θ f ξ = contactAdditiveWeight (fun x ↦ θ ^ G.dist (f x) y) ξ := rfl

@[simp, grind =] theorem weightedDistObs_empty (G : SimpleGraph V) (y : V) (θ : ℝ) (f : W → V) :
    weightedDistObs G y θ f ∅ = 0 := contactAdditiveWeight_empty _

@[simp, grind =] theorem weightedDistObs_singleton (G : SimpleGraph V) (y : V) (θ : ℝ) (f : W → V)
    (x : W) : weightedDistObs G y θ f {x} = θ ^ G.dist (f x) y :=
  contactAdditiveWeight_singleton _ x

/-- Nonnegativity of `weightedDistObs` for `0 ≤ θ`. -/
theorem weightedDistObs_nonneg (G : SimpleGraph V) (y : V) {θ : ℝ} (hθ : 0 ≤ θ) (f : W → V)
    (ξ : Finset W) : 0 ≤ weightedDistObs G y θ f ξ :=
  contactAdditiveWeight_nonneg (fun _ ↦ pow_nonneg hθ _) ξ

/-- Graph distance from `x` to a target set `S ⊆ V`, defined as `(⨅ s ∈ S, G.edist x s).toNat`. -/
def graphDistToSet (G : SimpleGraph V) (S : Set V) (x : V) : ℕ := (⨅ s ∈ S, G.edist x s).toNat

/-- Definitional expansion of `graphDistToSet`. -/
theorem graphDistToSet_def (G : SimpleGraph V) (S : Set V) (x : V) :
    graphDistToSet G S x = (⨅ s ∈ S, G.edist x s).toNat := rfl

@[simp] theorem graphDistToSet_of_mem (G : SimpleGraph V) {S : Set V} {x : V} (hx : x ∈ S) :
    graphDistToSet G S x = 0 := by
  rw [graphDistToSet_def, le_zero_iff.mp ((biInf_le (fun s ↦ G.edist x s) hx).trans (by simp)),
    ENat.toNat_zero]

@[simp] theorem graphDistToSet_singleton (G : SimpleGraph V) (y x : V) :
    graphDistToSet G {y} x = G.dist x y := by simp [graphDistToSet_def, SimpleGraph.dist]

/-- Normalized shell weight observable
$\sum_{x \in \xi,\, f(x) \notin S} \theta^{d_G(f(x), S) - 1}$, matching the root-excluded
exponential shell functional for trees. -/
def normTreeShellWeightObs (G : SimpleGraph V) (S : Set V) (θ : ℝ) (f : W → V)
    (ξ : Finset W) : ℝ := by
  classical exact ∑ x ∈ ξ, if f x ∈ S then 0 else θ ^ (graphDistToSet G S (f x) - 1)

/-- Definitional expansion of `normTreeShellWeightObs` under decidable membership in `S`. -/
theorem normTreeShellWeightObs_def (G : SimpleGraph V) (S : Set V) [DecidablePred (· ∈ S)]
    (θ : ℝ) (f : W → V) (ξ : Finset W) :
    normTreeShellWeightObs G S θ f ξ =
      ∑ x ∈ ξ, if f x ∈ S then 0 else θ ^ (graphDistToSet G S (f x) - 1) := by
  classical exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- `normTreeShellWeightObs` is an instance of `contactAdditiveWeight`. -/
theorem normTreeShellWeightObs_eq_contactAdditiveWeight (G : SimpleGraph V) (S : Set V)
    [DecidablePred (· ∈ S)] (θ : ℝ) (f : W → V) (ξ : Finset W) :
    normTreeShellWeightObs G S θ f ξ =
      contactAdditiveWeight (fun x ↦ if f x ∈ S then 0 else θ ^ (graphDistToSet G S (f x) - 1))
        ξ := normTreeShellWeightObs_def G S θ f ξ

@[simp, grind =] theorem normTreeShellWeightObs_empty (G : SimpleGraph V) (S : Set V) (θ : ℝ)
    (f : W → V) : normTreeShellWeightObs G S θ f ∅ = 0 := by classical simp [normTreeShellWeightObs]

/-- Nonnegativity of `normTreeShellWeightObs` for `0 ≤ θ`. -/
theorem normTreeShellWeightObs_nonneg (G : SimpleGraph V) (S : Set V) {θ : ℝ} (hθ : 0 ≤ θ)
    (f : W → V) (ξ : Finset W) : 0 ≤ normTreeShellWeightObs G S θ f ξ := by
  classical rw [normTreeShellWeightObs_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hθ _]

end AdditiveWeight

/-! ### Hostile-environment supermartingale and hitting upper bound -/

section HostileTree

/-- Hostile-environment decay factor $\theta(\lambda, \delta) =
\frac{2\lambda}{1 + \sqrt{1 - 4\delta}}$ solving
$\lambda \theta^{-1} + (\delta / \lambda)\theta = 1$. -/
def hostileDecayFactor (lam δ : ℝ) : ℝ := 2 * lam / (1 + Real.sqrt (1 - 4 * δ))

/-- Definitional expansion of `hostileDecayFactor`. -/
theorem hostileDecayFactor_def (lam δ : ℝ) :
    hostileDecayFactor lam δ = 2 * lam / (1 + Real.sqrt (1 - 4 * δ)) := rfl

/-- Positivity of `hostileDecayFactor lam δ` for `0 < lam`. -/
theorem hostileDecayFactor_pos {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) :
    0 < hostileDecayFactor lam δ :=
  div_pos (by linarith) (by linarith [Real.sqrt_nonneg (1 - 4 * δ)])

/-- Upper bound `hostileDecayFactor lam δ ≤ 2 * lam` for `0 < lam`. -/
theorem hostileDecayFactor_le_two_mul {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) :
    hostileDecayFactor lam δ ≤ 2 * lam :=
  div_le_self (by linarith) (by linarith [Real.sqrt_nonneg (1 - 4 * δ)])

/-- Characteristic quadratic identity
$\lambda \theta^{-1} + (\delta / \lambda)\theta = 1$ for $\theta = \mathrm{hostileDecayFactor}
(\lambda, \delta)$ when $\lambda > 0$ and $\delta \le 1/4$. -/
theorem hostileDecayFactor_char_eq {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ≤ 1 / 4) :
    lam * (hostileDecayFactor lam δ)⁻¹ + (δ / lam) * hostileDecayFactor lam δ = 1 := by
  set s : ℝ := Real.sqrt (1 - 4 * δ)
  have hs_sq : s ^ 2 = 1 - 4 * δ := Real.sq_sqrt (by linarith)
  have h1s : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 - 4 * δ)]
  rw [hostileDecayFactor_def]
  change lam * (2 * lam / (1 + s))⁻¹ + (δ / lam) * (2 * lam / (1 + s)) = 1
  field_simp [hlam.ne', h1s.ne']; nlinarith [hs_sq]

private theorem path_length_eq_dist_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {a b : V} (p : G.Path a b) : p.1.length = G.dist a b := by
  classical
  have : Subsingleton (G.Path a b) := SimpleGraph.isAcyclic_iff_subsingleton_path.mp hG a b
  obtain ⟨q, hq⟩ := p.1.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by rw [Subsingleton.elim p q.toPath, ← hq]; exact q.length_bypass_le_length)
    (SimpleGraph.dist_le p.1)

/-- Tree neighbor distance dichotomy on acyclic graphs: for `x ≠ y` reachable from `y`, there
exists a unique neighbor `u₀` of `x` with `G.dist u₀ y < G.dist x y` (satisfying
`G.dist u₀ y + 1 = G.dist x y`), and every other neighbor `u` of `x` satisfies
`G.dist u y = G.dist x y + 1`. -/
theorem exists_unique_adj_dist_lt_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {x y : V} (hxy : G.Reachable x y) (hne : x ≠ y) :
    ∃ u₀ : V, G.Adj x u₀ ∧ G.dist u₀ y + 1 = G.dist x y ∧
      ∀ u : V, G.Adj x u → u ≠ u₀ → G.dist u y = G.dist x y + 1 := by
  classical
  obtain ⟨w, _⟩ := hxy.exists_walk_length_eq_dist; let p : G.Path x y := w.toPath
  have hp_len : p.1.length = G.dist x y := path_length_eq_dist_of_isAcyclic hG p
  cases hwalk : p.1 with
  | nil => exact (hne rfl).elim
  | @cons _ u₀ _ hadj₀ w₀ =>
    have hp_nd := p.2.support_nodup; rw [hwalk, SimpleGraph.Walk.support_cons] at hp_nd
    obtain ⟨hx_not, hw₀_nd⟩ := List.nodup_cons.mp hp_nd
    refine ⟨u₀, hadj₀, by rw [← hp_len, hwalk, SimpleGraph.Walk.length_cons,
      ← path_length_eq_dist_of_isAcyclic hG ⟨w₀, SimpleGraph.Walk.IsPath.mk' hw₀_nd⟩],
      fun u hadj hu_ne ↦ ?_⟩
    have hu_not : u ∉ p.1.support := by
      rw [hwalk, SimpleGraph.Walk.support_cons, List.mem_cons]; rintro (rfl | hu_mem)
      · exact hadj.ne rfl
      · let q₁ := w₀.takeUntil u hu_mem
        have heq := congrArg (fun r : G.Path x u ↦ r.1.length)
          (Subsingleton.elim (h := SimpleGraph.isAcyclic_iff_subsingleton_path.mp hG x u)
            ⟨SimpleGraph.Walk.cons hadj₀ q₁, ((SimpleGraph.Walk.IsPath.mk' hw₀_nd).takeUntil
              hu_mem).cons (fun hx ↦ hx_not (w₀.support_takeUntil_subset_support hu_mem hx))⟩
            ⟨hadj.toWalk, SimpleGraph.Walk.IsPath.of_adj hadj⟩)
        have hq₁_pos : 0 < q₁.length := by
          cases hq₁_eq : q₁ with | nil => exact (hu_ne rfl).elim | cons _ _ => simp
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.length_nil] at heq; omega
    simpa [hp_len] using (path_length_eq_dist_of_isAcyclic hG
      ⟨SimpleGraph.Walk.cons hadj.symm p.1, p.2.cons hu_not⟩).symm

/-- Graphical hitting event: starting from `{x}` at time `0`, vertex `y` becomes infected at some
nonnegative time `t ≥ 0`. -/
def hittingEvent {V : Type*} (G : SimpleGraph V) (lam : ℝ) (x y : V) :
    Set (ContactGraphicalSample V) :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ y ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {x} t}

/-- Definitional expansion of `hittingEvent`. -/
theorem hittingEvent_def {V : Type*} (G : SimpleGraph V) (lam : ℝ) (x y : V) :
    hittingEvent G lam x y =
      {ω | ∃ t : ℝ, 0 ≤ t ∧ y ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {x} t} := rfl

@[simp, grind =] theorem mem_hittingEvent_iff {V : Type*} {G : SimpleGraph V} {lam : ℝ} {x y : V}
    {ω : ContactGraphicalSample V} :
    ω ∈ hittingEvent G lam x y ↔
      ∃ t : ℝ, 0 ≤ t ∧ y ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {x} t := Iff.rfl

private theorem exists_gt_infected_on_Ico {V : Type*} {G : SimpleGraph V} {lam : ℝ}
    {A : Set V} {y : V} {s : ℝ} {ω : ContactGraphicalSample V}
    (hy : y ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A s) :
    ∃ τ : ℝ, s < τ ∧ ∀ t, s ≤ t → t < τ →
      y ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t := by
  obtain ⟨u, huA, hp⟩ := (HarrisEnv.mem_infectedSet).mp hy
  have hno : ∀ n : ℕ, recoveryArrival y n ω ≠ s := fun n hn ↦ hp.not_mem_recoveries_right ⟨n, hn⟩
  by_cases hex : ∃ n : ℕ, s < recoveryArrival y n ω
  · classical
    let k := Nat.find hex
    refine ⟨recoveryArrival y k ω, Nat.find_spec hex, fun t hst ht_lt ↦
      ⟨u, huA, hp.trans (.residence hst ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
        fun r hr hmem ↦ ?_))⟩⟩
    obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff lam ω y r).mp hmem
    rcases lt_or_ge m k with hmk | hkm
    · exact hno m (le_antisymm (not_lt.mp (Nat.find_min hex hmk)) hr.1)
    · have hmono : recoveryArrival y k ω ≤ recoveryArrival y m ω := by
        simpa [recoveryArrival_def] using monotone_streamArrival 1 (ω (.inl y)) hkm
      linarith [hr.2]
  · push Not at hex
    refine ⟨s + 1, lt_add_one s, fun t hst _ ↦ ⟨u, huA, hp.trans (.residence hst
      ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun r hr hmem ↦ ?_))⟩⟩
    obtain ⟨m, rfl⟩ := (mem_recoveries_canonicalHarrisEnv_iff lam ω y r).mp hmem
    exact hno m (le_antisymm (hex m) hr.1)

/-- Measurability of `hittingEvent` on any countable vertex type `V`. -/
theorem measurableSet_hittingEvent {V : Type*} [Countable V] (G : SimpleGraph V) (lam : ℝ)
    (x y : V) : MeasurableSet (hittingEvent G lam x y) := by
  rw [show hittingEvent G lam x y = ⋃ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ)},
      {ω | y ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {x} (q.1 : ℝ)} from by
    ext ω; simp only [mem_hittingEvent_iff, Set.mem_iUnion, Subtype.exists, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun ⟨q, hq, hy⟩ ↦ ⟨(q : ℝ), hq, hy⟩⟩
    obtain ⟨τ, htτ, hstay⟩ := exists_gt_infected_on_Ico hy
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn htτ
    exact ⟨q, ht.trans hq₁.le, hstay (q : ℝ) hq₁.le hq₂⟩]
  exact MeasurableSet.iUnion fun q ↦
    measurableSet_mem_infectedSet G lam {x} y (ft := fun _ ↦ (q.1 : ℝ)) measurable_const

private theorem contactGenerator_weightedDistObs_nonpos {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) [G.LocallyFinite] {lam δ : ℝ} (hlam : 0 < lam) (hδ : δ ≤ 1 / 4)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ δ / lam ^ 2) {y : V} {F : Finset V}
    (hreach : ∀ v ∈ F, G.Reachable v y) (ξ : Finset ↥(F : Set V)) :
    let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
    contactGenerator (G.induce (F : Set V)) lam
      (weightedDistObs G y (hostileDecayFactor lam δ) Subtype.val) ξ ≤ 0 := by
  classical
  let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
  let H := G.induce (F : Set V); let θ := hostileDecayFactor lam δ
  have hθpos : 0 < θ := hostileDecayFactor_pos hlam δ
  have hchar : lam * θ⁻¹ + (δ / lam) * θ = 1 := hostileDecayFactor_char_eq hlam hδ
  refine (contactGenerator_contactAdditiveWeight_le H hlam.le
    (fun _ ↦ pow_nonneg hθpos.le _) ξ).trans (Finset.sum_nonpos fun z _ ↦ ?_)
  have hcard : ((H.neighborFinset z).card : ℝ) ≤ δ / lam ^ 2 := by
    have hle := Finset.card_le_card (show (H.neighborFinset z).image Subtype.val ⊆
        G.neighborFinset z.1 from fun _ hw ↦ let ⟨v, hv, h⟩ := Finset.mem_image.mp hw
          h ▸ (G.mem_neighborFinset z.1 v.1).mpr ((H.mem_neighborFinset z v).mp hv))
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      G.card_neighborFinset_eq_degree] at hle
    exact (Nat.cast_le.mpr hle).trans (hdeg z.1)
  by_cases hzy : z.1 = y
  · have hsum : ∑ u ∈ H.neighborFinset z, θ ^ G.dist u.1 y =
        ((H.neighborFinset z).card : ℝ) * θ := by
      rw [Finset.sum_congr rfl fun u hu ↦ by
        rw [G.dist_eq_one_iff_adj.mpr (hzy ▸ ((H.mem_neighborFinset z u).mp hu).symm), pow_one],
        Finset.sum_const, nsmul_eq_mul]
    have h1 : lam * (((H.neighborFinset z).card : ℝ) * θ) ≤ (δ / lam) * θ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hθpos.le) hlam.le).trans_eq
        (by field_simp [hlam.ne'])
    rw [hsum, hzy, SimpleGraph.dist_self, pow_zero]; linarith [mul_pos hlam (inv_pos.mpr hθpos)]
  · obtain ⟨u₀, _, hu₀, hother⟩ := exists_unique_adj_dist_lt_of_isAcyclic hG (hreach z.1 z.2) hzy
    let A := (H.neighborFinset z).filter fun u ↦ u.1 = u₀
    let B := (H.neighborFinset z).filter fun u ↦ u.1 ≠ u₀
    have hA_card : (A.card : ℝ) ≤ 1 := by
      have h1 : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        Subtype.ext (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
      exact_mod_cast h1
    have hA_sum : ∑ u ∈ A, θ ^ G.dist u.1 y ≤ θ⁻¹ * θ ^ G.dist z.1 y := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ θ⁻¹ * θ ^ G.dist z.1 y) fun u hu ↦ by
          rw [(Finset.mem_filter.mp hu).2, ← hu₀, pow_succ', inv_mul_cancel_left₀ hθpos.ne'],
        Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hA_card (by positivity)).trans_eq (one_mul _)
    have hB_card : (B.card : ℝ) ≤ δ / lam ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard
    have hB_sum : ∑ u ∈ B, θ ^ G.dist u.1 y ≤ (δ / lam ^ 2) * (θ * θ ^ G.dist z.1 y) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ θ * θ ^ G.dist z.1 y) fun u hu ↦ by
          have hm := Finset.mem_filter.mp hu
          rw [hother u.1 ((H.mem_neighborFinset z u).mp hm.1) hm.2, pow_succ'],
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hB_card (by positivity)
    have hsum_le := (Finset.sum_filter_add_sum_filter_not (H.neighborFinset z)
      (fun u ↦ u.1 = u₀) (fun u ↦ θ ^ G.dist u.1 y)).symm ▸ add_le_add hA_sum hB_sum
    have hmul : lam * ∑ u ∈ H.neighborFinset z, θ ^ G.dist u.1 y ≤ θ ^ G.dist z.1 y := by
      calc lam * ∑ u ∈ H.neighborFinset z, θ ^ G.dist u.1 y
          ≤ lam * (θ⁻¹ * θ ^ G.dist z.1 y + (δ / lam ^ 2) * (θ * θ ^ G.dist z.1 y)) :=
            mul_le_mul_of_nonneg_left hsum_le hlam.le
        _ = (lam * θ⁻¹ + (δ / lam) * θ) * θ ^ G.dist z.1 y := by field_simp [hlam.ne']
        _ = θ ^ G.dist z.1 y := by rw [hchar, one_mul]
    linarith

private theorem contactSemigroup_le_of_contactGenerator_nonpos {W : Type*} [Fintype W]
    (H : SimpleGraph W) (lam : ℝ) {f : Finset W → ℝ}
    (hf : ∀ η, contactGenerator H lam f η ≤ 0) {t : ℝ} (ht : 0 ≤ t) (ξ : Finset W) :
    contactSemigroup H lam t f ξ ≤ f ξ := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ contactSemigroup H lam u f ξ)
      (contactSemigroup H lam s (contactGenerator H lam f) ξ) s :=
    hasDerivAt_jumpSemigroup_backward (contactJumpRate H lam) f ξ s
  have hanti : AntitoneOn (fun s ↦ contactSemigroup H lam s f ξ) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
      (Differentiable.differentiableOn fun s ↦ (hd s).differentiableAt)
      fun s hs ↦ by rw [(hd s).deriv]; simpa [contactSemigroup_const] using
        contactSemigroup_mono_fun H lam (interior_subset hs) hf ξ
  simpa [contactSemigroup_zero] using hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht

private theorem prob_discreteGridHit_le {W : Type*} [Fintype W] (H : SimpleGraph W) {lam : ℝ}
    (hlam : 0 < lam) {Δ : ℝ} (hΔ : 0 ≤ Δ) (y : W) {f : Finset W → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_one : ∀ ξ, y ∈ ξ → 1 ≤ f ξ)
    (hf_gen : ∀ ξ, contactGenerator H lam f ξ ≤ 0) (j : ℕ) :
    ∀ ξ : Finset W, (contactGraphicalMeasure W).real
      {ω | ∃ k : ℕ, k ≤ j ∧
        y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) ((k : ℝ) * Δ)} ≤ f ξ := by
  classical
  have hno0_imp (ξ : Finset W) (hy : y ∉ ξ) (ω : ContactGraphicalSample W)
      (hno0 : ∀ u v : W, ((0 : ℝ), 0) ∉ (canonicalHarrisEnv lam ω).arrows u v)
      (hy0 : y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) 0) : False := by
    obtain ⟨u, huξ, hp⟩ := (HarrisEnv.mem_infectedSet).mp hy0; cases hp with
    | residence _ _ => exact hy huξ
    | arrowStep h1 h2 _ ha _ =>
      obtain ⟨_, _, n, hn⟩ := (hasActiveArrow_canonicalHarrisEnv_iff H lam ω _ _ _).mp ha
      exact hno0 _ _ ⟨n, Prod.ext (hn.trans (le_antisymm h2 h1)) rfl⟩
  induction j with
  | zero =>
    intro ξ; by_cases hy : y ∈ ξ
    · exact ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp)).trans (hf_one ξ hy)
    · have hae : {ω : ContactGraphicalSample W | ∃ k : ℕ, k ≤ 0 ∧
          y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) ((k : ℝ) * Δ)} =ᵐ[
          contactGraphicalMeasure W] (∅ : Set _) :=
        (ae_noMarkAt_sample (V := W) lam le_rfl).mono fun ω hno ↦ ⟨fun ⟨k, hk, hyk⟩ ↦
          hno0_imp ξ hy ω hno.2 (by simpa [Nat.le_zero.mp hk] using hyk), False.elim⟩
      rw [measureReal_def, measure_congr hae, measure_empty, ENNReal.toReal_zero]; exact hf_nn ξ
  | succ j ih =>
    intro ξ; by_cases hy : y ∈ ξ
    · exact ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp)).trans (hf_one ξ hy)
    · let tΔ : ℝ≥0 := ⟨Δ, hΔ⟩
      let E (η : Finset W) : Set (ContactGraphicalSample W) :=
        {ω | ∃ k : ℕ, k ≤ j ∧
          y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (η : Set W) ((k : ℝ) * Δ)}
      have hE_meas (η : Finset W) : MeasurableSet (E η) := by
        rw [show E η = ⋃ k : Fin (j + 1), {ω | y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam
            (η : Set W) ((k.1 : ℝ) * Δ)} from by
          ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_iff]
          exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, Nat.lt_succ_of_le hk, h⟩,
            fun ⟨k, hk, h⟩ ↦ ⟨k, Nat.le_of_lt_succ hk, h⟩⟩]
        exact MeasurableSet.iUnion fun _ ↦
          measurableSet_mem_infectedSet H lam (η : Set W) y (ft := fun _ ↦ _) measurable_const
      let X (ω : ContactGraphicalSample W) : Finset W := Finset.univ.filter fun v ↦
        @decide (v ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) Δ)
          (Classical.propDecidable _)
      have hX_meas (η : Finset W) : MeasurableSet {ω | X ω = η} := by
        rw [show {ω | X ω = η} =
            (⋂ v ∈ η, {ω | v ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) Δ}) ∩
            (⋂ v ∈ ηᶜ, {ω | v ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) Δ}ᶜ)
            from by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
            Finset.mem_compl, X, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq]
          exact ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hv hm ↦ hv ((h v).mp hm)⟩,
            fun ⟨h1, h2⟩ v ↦ ⟨fun hm ↦ by_contra fun hv ↦ h2 v hv hm, h1 v⟩⟩]
        exact (MeasurableSet.biInter η.countable_toSet fun v _ ↦
          measurableSet_mem_infectedSet H lam _ v (ft := fun _ ↦ Δ) measurable_const).inter
          (MeasurableSet.biInter ηᶜ.countable_toSet fun v _ ↦
            (measurableSet_mem_infectedSet H lam _ v (ft := fun _ ↦ Δ) measurable_const).compl)
      have hae_sub : {ω : ContactGraphicalSample W | ∃ k : ℕ, k ≤ j + 1 ∧
          y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) ((k : ℝ) * Δ)} ≤ᵐ[
          contactGraphicalMeasure W] ⋃ η : Finset W,
            (sampTrunc lam tΔ ⁻¹' {ω' | X ω' = η}) ∩ (sampShift lam tΔ ⁻¹' E η) := by
        filter_upwards [ae_mem_goodSampleSet (V := W), ae_noMarkAt_sample (V := W) lam hΔ,
          ae_noMarkAt_sample (V := W) lam le_rfl] with ω hgood hno hno0 ⟨k, hk, hyk⟩
        cases k with
        | zero => rw [Nat.cast_zero, zero_mul] at hyk; exact (hno0_imp ξ hy ω hno0.2 hyk).elim
        | succ m =>
          refine Set.mem_iUnion.mpr ⟨X (sampTrunc lam tΔ ω), rfl, m, Nat.le_of_succ_le_succ hk, ?_⟩
          obtain ⟨u, huξ, hp⟩ := (HarrisEnv.mem_infectedSet).mp hyk
          rw [show ((m + 1 : ℕ) : ℝ) * Δ = Δ + (m : ℝ) * Δ by push_cast; ring] at hp
          obtain ⟨w, hp1, hp2⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hΔ
            (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hΔ))).mp hp
          refine ⟨w, by simpa [X] using
            ⟨u, huξ, (hasOpenPath_sampTrunc_iff hlam hgood (t := tΔ) le_rfl).mpr hp1⟩,
            (hasOpenPath_sampShift_iff (t := tΔ) hlam hgood hno le_rfl).mpr
              (by rw [add_zero]; exact hp2)⟩
      have hle_sum : (contactGraphicalMeasure W).real {ω | ∃ k : ℕ, k ≤ j + 1 ∧
          y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) ((k : ℝ) * Δ)} ≤
          ∑ η : Finset W, (contactGraphicalMeasure W).real {ω | X ω = η} * f η := by
        refine (show (contactGraphicalMeasure W).real {ω | ∃ k : ℕ, k ≤ j + 1 ∧
            y ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (ξ : Set W) ((k : ℝ) * Δ)} ≤
            ∑ η : Finset W, (contactGraphicalMeasure W).real
              (sampTrunc lam tΔ ⁻¹' {ω' | X ω' = η} ∩ sampShift lam tΔ ⁻¹' E η) from by
          simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
          exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
            ((measure_mono_ae hae_sub).trans
              ((measure_iUnion_le _).trans_eq (tsum_fintype _)))).trans
          (Finset.sum_le_sum fun η _ ↦ ?_)
        rw [measureReal_def, (indep_sampTrunc_sampShift lam tΔ).measure_inter_preimage_eq_mul
          {ω' | X ω' = η} (E η) (hX_meas η) (hE_meas η), ENNReal.toReal_mul,
          (mp_sampShift lam tΔ).measure_preimage (hE_meas η).nullMeasurableSet]
        have hpre_ae : sampTrunc lam tΔ ⁻¹' {ω' | X ω' = η} =ᵐ[contactGraphicalMeasure W]
            {ω | X ω = η} := ae_mem_goodSampleSet.mono fun ω hgood ↦ by
          have hXeq : X (sampTrunc lam tΔ ω) = X ω := by
            ext v
            simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              HarrisEnv.mem_infectedSet]
            exact exists_congr fun u ↦ and_congr_right fun _ ↦
              hasOpenPath_sampTrunc_iff hlam hgood (t := tΔ) le_rfl
          simp [hXeq]
        rw [measure_congr hpre_ae, ← measureReal_def, ← measureReal_def]
        exact mul_le_mul_of_nonneg_left (ih η) measureReal_nonneg
      have hint_eq : ∑ η : Finset W, (contactGraphicalMeasure W).real {ω | X ω = η} * f η =
          contactSemigroup H lam Δ f ξ := by
        rw [← integral_canonicalHarrisEnv_eq_contactSemigroup H lam f ξ hΔ]
        have hdec : (fun ω ↦ f (X ω)) =
            fun ω ↦ ∑ η : Finset W, Set.indicator {ω' | X ω' = η} (fun _ ↦ f η) ω :=
          funext fun ω ↦ by
            rw [Finset.sum_eq_single (X ω)
              (fun η _ hne ↦ Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
              (fun h ↦ (h (Finset.mem_univ _)).elim), Set.indicator_of_mem rfl]
        change _ = ∫ ω, f (X ω) ∂(contactGraphicalMeasure W)
        rw [hdec, integral_finsetSum _ fun η _ ↦ (integrable_const _).indicator (hX_meas η)]
        exact Finset.sum_congr rfl fun η _ ↦ by
          rw [integral_indicator (hX_meas η), setIntegral_const, smul_eq_mul]
      exact (hle_sum.trans_eq hint_eq).trans
        (contactSemigroup_le_of_contactGenerator_nonpos H lam hf_gen hΔ ξ)

private theorem hasOpenPath_iff_exists_finset_induce_reachable {V : Type*} {ω : HarrisEnv V}
    {G : SimpleGraph V} {rate s t : ℝ} {u v : V} :
    ω.HasOpenPath G rate s u t v →
      ∃ (F : Finset V) (hu : u ∈ F) (hv : v ∈ F), (∀ z ∈ F, G.Reachable z v) ∧
        (ω.comap (Subtype.val : ↥(F : Set V) → V)).HasOpenPath
          (G.induce (F : Set V)) rate s ⟨u, hu⟩ t ⟨v, hv⟩ := by
  intro h; classical induction h with
  | @residence s₀ t₀ u₀ hst hfree =>
    exact ⟨{u₀}, Finset.mem_singleton_self u₀, Finset.mem_singleton_self u₀,
      fun z hz ↦ by rw [Finset.mem_singleton.mp hz], .residence hst hfree⟩
  | @arrowStep s₀ m t₀ u₀ w v₀ hsm hmt hfree harrow _ ih =>
    obtain ⟨F₀, hw, hv₀, hreach₀, hp₀⟩ := ih; let F₁ := insert u₀ F₀
    refine ⟨F₁, Finset.mem_insert_self u₀ F₀, Finset.mem_insert_of_mem hv₀, fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ harrow.1.reachable.trans (hreach₀ w hw))
        (hreach₀ z), ?_⟩
    let ι := (G.induceHomOfLE (Finset.coe_subset.mpr (Finset.subset_insert u₀ F₀))).toHom
    exact .arrowStep hsm hmt hfree (⟨harrow.1, harrow.2⟩ :
      (ω.comap Subtype.val).HasActiveArrow (G.induce (F₁ : Set V)) rate ⟨u₀, _⟩ ⟨w, _⟩ m)
      ((show ((ω.comap Subtype.val).comap ι).HasOpenPath
        (G.induce (F₀ : Set V)) rate m ⟨w, hw⟩ t₀ ⟨v₀, hv₀⟩ from hp₀).map_hom ι)

/-- **Hostile-tree hitting probability upper bound**: on any countable locally finite acyclic graph
`G` with vertex degrees bounded by `δ / lam ^ 2` (`0 < lam`, `δ ≤ 1/4`), for any reachable pair
`x, y`, the probability that an infection started at `x` ever reaches `y` is at most
`(hostileDecayFactor lam δ) ^ (G.dist x y)`. -/
theorem contactGraphicalMeasure_real_hittingEvent_le {V : Type*} [Countable V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) [G.LocallyFinite] {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : δ ≤ 1 / 4)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ δ / lam ^ 2) {x y : V} (hxy : G.Reachable x y) :
    (contactGraphicalMeasure V).real (hittingEvent G lam x y) ≤
      (hostileDecayFactor lam δ) ^ (G.dist x y) := by
  classical
  let θ := hostileDecayFactor lam δ; have hθpos : 0 < θ := hostileDecayFactor_pos hlam δ
  have hfin (F : Finset V) (hxF : x ∈ F) (hyF : y ∈ F) (hreach : ∀ v ∈ F, G.Reachable v y) :
      let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
      (contactGraphicalMeasure ↥(F : Set V)).real
        (hittingEvent (G.induce (F : Set V)) lam ⟨x, hxF⟩ ⟨y, hyF⟩) ≤ θ ^ G.dist x y := by
    let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
    let H := G.induce (F : Set V); let x' : ↥(F : Set V) := ⟨x, hxF⟩
    let y' : ↥(F : Set V) := ⟨y, hyF⟩
    have hf_one : ∀ ξ, y' ∈ ξ → 1 ≤ weightedDistObs G y θ Subtype.val ξ := fun ξ hy' ↦ by
      simpa [weightedDistObs_def, contactAdditiveWeight_def, y'] using
        Finset.single_le_sum (f := fun z : ↥(F : Set V) ↦ θ ^ G.dist z.1 y)
          (fun _ _ ↦ pow_nonneg hθpos.le _) hy'
    have hT (T : ℕ) : (contactGraphicalMeasure ↥(F : Set V)).real {ω | ∃ s ∈ Set.Icc (0 : ℝ) T,
        y' ∈ (canonicalHarrisEnv lam ω).infectedSet H lam {x'} s} ≤ θ ^ G.dist x y := by
      let A (m : ℕ) : Set (ContactGraphicalSample ↥(F : Set V)) := {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧
        y' ∈ (canonicalHarrisEnv lam ω).infectedSet H lam {x'} ((k : ℝ) * ((T : ℝ) / 2 ^ m))}
      have hA_mono : Monotone A := fun m₁ m₂ hm ω ⟨k, hk, hyk⟩ ↦ ⟨k * 2 ^ (m₂ - m₁),
        (Nat.mul_le_mul_right _ hk).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hm]), by
          rwa [show ((k * 2 ^ (m₂ - m₁) : ℕ) : ℝ) * ((T : ℝ) / (2 ^ m₂ : ℝ)) =
              (k : ℝ) * ((T : ℝ) / (2 ^ m₁ : ℝ)) by
            push_cast; rw [show (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ (m₂ - m₁) by
              rw [← pow_add, Nat.add_sub_of_le hm]]; field_simp [pow_ne_zero]]⟩
      have hA_union : {ω | ∃ s ∈ Set.Icc (0 : ℝ) (T : ℝ),
            y' ∈ (canonicalHarrisEnv lam ω).infectedSet H lam {x'} s} = ⋃ m : ℕ, A m := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
        refine ⟨fun ⟨s, hs, hys⟩ ↦ ?_, fun ⟨m, k, hk, hyk⟩ ↦ ⟨(k : ℝ) * ((T : ℝ) / 2 ^ m),
          ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ 2 ^ m)
            (by positivity)).trans_eq (mul_div_cancel₀ _ (pow_pos two_pos m).ne')⟩, hyk⟩⟩
        rcases hs.2.eq_or_lt with rfl | hs_lt
        · exact ⟨0, 1, le_rfl, by simpa using hys⟩
        · obtain ⟨τ, hsτ, hstay⟩ := exists_gt_infected_on_Ico hys
          have hTpos : (0 : ℝ) < T := hs.1.trans_lt hs_lt
          let ε := min (τ - s) ((T : ℝ) - s)
          obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min (sub_pos.mpr hsτ)
            (sub_pos.mpr hs_lt)) hTpos) (by norm_num : (1 / 2 : ℝ) < 1)
          let Δ : ℝ := (T : ℝ) / 2 ^ m; have hΔpos : 0 < Δ := div_pos hTpos (pow_pos two_pos m)
          have hstep : Δ < ε := by
            rw [one_div, inv_pow] at hm
            have h1 := mul_lt_mul_of_pos_left hm hTpos
            rw [mul_div_cancel₀ _ hTpos.ne'] at h1
            rwa [← div_eq_mul_inv] at h1
          let k := Nat.floor (s / Δ) + 1
          have hk_gt : s < (k : ℝ) * Δ := (div_lt_iff₀ hΔpos).mp (by
            push_cast [k]; exact Nat.lt_floor_add_one _)
          have hk_le_s : (k : ℝ) * Δ ≤ s + Δ := by
            have hfl := mul_le_mul_of_nonneg_right
              (Nat.floor_le (div_nonneg hs.1 hΔpos.le)) hΔpos.le
            rw [div_mul_cancel₀ _ hΔpos.ne'] at hfl; push_cast [k]; linarith
          have hk_lt_T : (k : ℝ) * Δ < T := by linarith [min_le_right (τ - s) ((T : ℝ) - s)]
          have hk_le : k ≤ 2 ^ m := Nat.le_of_lt (by
            have h2 : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
            dsimp only [Δ] at hk_lt_T; rw [mul_div_assoc', div_lt_iff₀ h2] at hk_lt_T
            exact_mod_cast (by nlinarith : (k : ℝ) < 2 ^ m))
          exact ⟨m, k, hk_le, hstay ((k : ℝ) * Δ) hk_gt.le
            (by linarith [min_le_left (τ - s) ((T : ℝ) - s)])⟩
      refine le_of_tendsto (by rw [hA_union]; exact (ENNReal.continuousAt_toReal
        (measure_ne_top _ _)).tendsto.comp (tendsto_measure_iUnion_atTop hA_mono))
        (Eventually.of_forall fun m ↦ ?_)
      simpa [A, x', measureReal_def] using (prob_discreteGridHit_le H hlam
        (div_nonneg (Nat.cast_nonneg T) (by positivity)) y'
        (weightedDistObs_nonneg G y hθpos.le Subtype.val) hf_one
        (contactGenerator_weightedDistObs_nonpos hG hlam hδ hdeg hreach) (2 ^ m) {x'}).trans_eq
        (weightedDistObs_singleton G y θ Subtype.val x')
    have hB_union : hittingEvent H lam x' y' = ⋃ T : ℕ, {ω | ∃ s ∈ Set.Icc (0 : ℝ) T,
        y' ∈ (canonicalHarrisEnv lam ω).infectedSet H lam {x'} s} := by
      ext ω; simp only [mem_hittingEvent_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨t, ht, h⟩ ↦ let ⟨T, hT⟩ := exists_nat_ge t; ⟨T, t, ⟨ht, hT⟩, h⟩,
        fun ⟨_, s, hs, h⟩ ↦ ⟨s, hs.1, h⟩⟩
    exact le_of_tendsto (by rw [hB_union]; exact (ENNReal.continuousAt_toReal
      (measure_ne_top _ _)).tendsto.comp (tendsto_measure_iUnion_atTop fun _ _ h _ ⟨s, hs, hy⟩ ↦
        ⟨s, ⟨hs.1, hs.2.trans (Nat.cast_le.mpr h)⟩, hy⟩)) (Eventually.of_forall hT)
  have : Nonempty {v : V // G.Reachable v y} := ⟨⟨y, SimpleGraph.Reachable.refl y⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {v : V // G.Reachable v y}
  let F : ℕ → Finset V := fun n ↦ {x, y} ∪ (Finset.range n).image (fun k ↦ (enum k).1)
  have hF_mono : Monotone F := fun _ _ hmn ↦
    Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hmn))
  have hxF (n : ℕ) : x ∈ F n := Finset.mem_union_left _ (by simp)
  have hyF (n : ℕ) : y ∈ F n := Finset.mem_union_left _ (by simp)
  let E (n : ℕ) : Set (ContactGraphicalSample V) :=
    comapGraphicalSample (Subtype.val : ↥(F n : Set V) → V) ⁻¹'
      hittingEvent (G.induce (F n : Set V)) lam ⟨x, hxF n⟩ ⟨y, hyF n⟩
  have hE_mono : Monotone E := fun m n hmn ω ⟨t, ht, _, hu, hp⟩ ↦ by
    rcases Set.mem_singleton_iff.mp hu with rfl
    rw [canonicalHarrisEnv_comapGraphicalSample] at hp
    let ι := (G.induceHomOfLE (Finset.coe_subset.mpr (hF_mono hmn))).toHom
    refine ⟨t, ht, ⟨x, hxF n⟩, rfl, ?_⟩; rw [canonicalHarrisEnv_comapGraphicalSample]
    exact (show (((canonicalHarrisEnv lam ω).comap Subtype.val).comap ι).HasOpenPath
      (G.induce (F m : Set V)) lam 0 ⟨x, hxF m⟩ t ⟨y, hyF m⟩ from hp).map_hom ι
  have hE_union : hittingEvent G lam x y = ⋃ n : ℕ, E n := by
    ext ω; simp only [mem_hittingEvent_iff, Set.mem_iUnion, E, Set.mem_preimage]; constructor
    · rintro ⟨t, ht, _, hu, hp⟩; rw [Set.mem_singleton_iff.mp hu] at hp
      obtain ⟨F₀, hx₀, hy₀, hreach₀, hp₀⟩ := hasOpenPath_iff_exists_finset_induce_reachable hp
      have hex : ∀ v ∈ F₀, ∃ k : ℕ, v ∈ F k := fun v hv ↦
        let ⟨k, hk⟩ := henum ⟨v, hreach₀ v hv⟩
        ⟨k + 1, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), congrArg Subtype.val hk⟩)⟩
      choose idx hidx using hex; let N := F₀.attach.sup fun v ↦ idx v.1 v.2
      let ι := (G.induceHomOfLE (Finset.coe_subset.mpr fun v hv ↦ hF_mono
        (Finset.le_sup (f := fun z : ↥F₀ ↦ idx z.1 z.2) (Finset.mem_attach F₀ ⟨v, hv⟩))
        (hidx v hv))).toHom
      refine ⟨N, t, ht, ⟨x, hxF N⟩, rfl, ?_⟩; rw [canonicalHarrisEnv_comapGraphicalSample]
      exact (show (((canonicalHarrisEnv lam ω).comap Subtype.val).comap ι).HasOpenPath
        (G.induce (F₀ : Set V)) lam 0 ⟨x, hx₀⟩ t ⟨y, hy₀⟩ from hp₀).map_hom ι
    · rintro ⟨n, t, ht, _, hu, hp⟩
      rw [Set.mem_singleton_iff.mp hu, canonicalHarrisEnv_comapGraphicalSample] at hp
      exact ⟨t, ht, x, rfl, hp.map_hom (SimpleGraph.Hom.comap Subtype.val G)⟩
  refine le_of_tendsto (by rw [hE_union]; exact (ENNReal.continuousAt_toReal
    (measure_ne_top _ _)).tendsto.comp (tendsto_measure_iUnion_atTop hE_mono))
    (Eventually.of_forall fun n ↦ ?_)
  let _ : Fintype ↥(F n : Set V) := (F n).fintypeCoeSort
  change (contactGraphicalMeasure V).real (E n) ≤ _
  rw [measureReal_def, (measurePreserving_comapGraphicalSample
      (Subtype.val_injective (p := (· ∈ (F n : Set V))))).measure_preimage
      (measurableSet_hittingEvent (G.induce (F n : Set V)) lam ⟨x, hxF n⟩
        ⟨y, hyF n⟩).nullMeasurableSet, ← measureReal_def]
  exact hfin (F n) (hxF n) (hyF n) fun v hv ↦
    (Finset.mem_union.mp hv).elim (fun h ↦ (Finset.mem_insert.mp h).elim (· ▸ hxy)
      fun h' ↦ by rw [Finset.mem_singleton.mp h']) fun h ↦
        let ⟨k, _, hk⟩ := Finset.mem_image.mp h; hk ▸ (enum k).2

end HostileTree

/-! ### Sink-avoiding subgraph and geodesic hitting lower bound -/

section GeodesicLowerBound

/-- Subgraph of `G` obtained by deleting all edges incident to the sink set `S`. -/
def sinkAvoidingGraph {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `sinkAvoidingGraph`. -/
theorem sinkAvoidingGraph_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    sinkAvoidingGraph G S =
      ⟨fun u v ↦ G.Adj u v ∧ u ∉ S ∧ v ∉ S,
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩, ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩⟩ := rfl

@[simp, grind =] theorem sinkAvoidingGraph_adj {V : Type*} (G : SimpleGraph V) (S : Set V)
    {u v : V} : (sinkAvoidingGraph G S).Adj u v ↔ G.Adj u v ∧ u ∉ S ∧ v ∉ S := Iff.rfl

/-- Deleting edges incident to `S` yields a subgraph of `G`. -/
theorem sinkAvoidingGraph_le {V : Type*} (G : SimpleGraph V) (S : Set V) :
    sinkAvoidingGraph G S ≤ G := fun _ _ h ↦ h.1

/-- `sinkAvoidingGraph G` is antitone in the sink set `S`. -/
theorem sinkAvoidingGraph_anti {V : Type*} (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    sinkAvoidingGraph G T ≤ sinkAvoidingGraph G S :=
  fun _ _ h ↦ ⟨h.1, fun hu ↦ h.2.1 (hST hu), fun hv ↦ h.2.2 (hST hv)⟩

@[simp] theorem sinkAvoidingGraph_empty {V : Type*} (G : SimpleGraph V) :
    sinkAvoidingGraph G ∅ = G := by ext u v; simp

/-- Replacing a single clock stream coordinate with an independent sample from
`poissonStreamMeasure` preserves `contactGraphicalMeasure V`. -/
theorem mp_updateCoord {V : Type*} [DecidableEq (ContactStreamIndex V)]
    (i₀ : ContactStreamIndex V) :
    MeasurePreserving (fun q : (ℕ → ℝ) × ContactGraphicalSample V ↦ Function.update q.2 i₀ q.1)
      (poissonStreamMeasure.prod (contactGraphicalMeasure V)) (contactGraphicalMeasure V) := by
  have hm : Measurable fun q : (ℕ → ℝ) × ContactGraphicalSample V ↦ Function.update q.2 i₀ q.1 :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases h : i = i₀
      · subst h; simpa using measurable_fst
      · simp only [Function.update, h, ↓reduceDIte]
        exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩; rw [contactGraphicalMeasure_def]
  refine Measure.eq_infinitePi (fun _ ↦ poissonStreamMeasure) fun s A hA ↦ ?_
  let B : Set (ℕ → ℝ) := if i₀ ∈ s then A i₀ else Set.univ
  have hpre : (fun q : (ℕ → ℝ) × ContactGraphicalSample V ↦ Function.update q.2 i₀ q.1) ⁻¹'
      (s : Set (ContactStreamIndex V)).pi A = B ×ˢ ((s.erase i₀ : Finset _) : Set _).pi A := by
    ext ⟨w, ω⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, B,
      Finset.mem_erase, Function.update]
    refine ⟨fun h ↦ ⟨by split_ifs with h0 <;> [simpa using h i₀ h0; trivial],
      fun i ⟨hne, hi⟩ ↦ by simpa [hne] using h i hi⟩, fun ⟨h0, hrest⟩ i hi ↦ ?_⟩
    by_cases h : i = i₀
    · subst h; simpa [hi] using h0
    · simpa [h] using hrest i ⟨h, hi⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi (fun _ ↦ poissonStreamMeasure) (fun i _ ↦ hA i)]
  by_cases h0 : i₀ ∈ s
  · simp only [B, h0, ↓reduceIte]
    exact Finset.mul_prod_erase s (fun i ↦ poissonStreamMeasure (A i)) h0
  · simp only [B, h0, ↓reduceIte, measure_univ, one_mul]; rw [Finset.erase_eq_of_notMem h0]

private theorem exp_compete_prob {lam : ℝ} (hlam : 0 < lam) :
    (poissonStreamMeasure.prod poissonStreamMeasure)
      {p : (ℕ → ℝ) × (ℕ → ℝ) | 0 < p.2 0 ∧ p.2 0 < lam * p.1 0} =
      ENNReal.ofReal (lam / (1 + lam)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hev : MeasurePreserving (fun w : ℕ → ℝ ↦ w 0) poissonStreamMeasure (expMeasure 1) := by
    rw [poissonStreamMeasure_def]; exact measurePreserving_eval_infinitePi _ 0
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < lam * p.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
  change (poissonStreamMeasure.prod poissonStreamMeasure)
    ((Prod.map (fun w : ℕ → ℝ ↦ w 0) (fun w : ℕ → ℝ ↦ w 0)) ⁻¹' S) = _
  rw [(hev.prod hev).measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  have hae : (fun y : ℝ ↦ expMeasure 1 ((fun x : ℝ ↦ (x, y)) ⁻¹' S)) =ᵐ[expMeasure 1]
      fun y ↦ ENNReal.ofReal (Real.exp (-lam⁻¹ * y)) := (ae_pos_expMeasure 1).mono fun y hy ↦ by
    dsimp only
    rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' S = Set.Ioi (y / lam) from by
        ext x; simp [S, hy, div_lt_iff₀ hlam, mul_comm x lam],
      measure_Ioi_expMeasure one_pos (y / lam), ite_eq_left (div_nonneg hy.le hlam.le)]
    congr 1; ring_nf
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-lam⁻¹ * y)) (expMeasure 1) := by
    rw [integrable_exp_mul_expMeasure_iff one_pos]; linarith [inv_pos.mpr hlam]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  change ENNReal.ofReal (mgf id (expMeasure 1) (-lam⁻¹)) = _
  rw [mgf_id_expMeasure one_pos (by linarith [inv_pos.mpr hlam])]; congr 1
  rw [sub_neg_eq_add]; field_simp [hlam.ne']; exact add_comm 1 lam

/-- Open paths in `sinkAvoidingGraph G S` starting outside `S` depend only on the recovery
streams outside `S` and arrow streams between vertices outside `S`. -/
theorem hasOpenPath_sinkAvoidingGraph_of_agree {V : Type*} {G : SimpleGraph V}
    {S : Set V} {lam s t : ℝ} {u v : V} {ω₁ ω₂ : ContactGraphicalSample V}
    (hrec : ∀ z ∉ S, ω₁ (.inl z) = ω₂ (.inl z))
    (harr : ∀ a b, a ∉ S → b ∉ S → ω₁ (.inr (a, b)) = ω₂ (.inr (a, b))) (hu : u ∉ S)
    (hp : (canonicalHarrisEnv lam ω₁).HasOpenPath (sinkAvoidingGraph G S) lam s u t v) :
    (canonicalHarrisEnv lam ω₂).HasOpenPath (sinkAvoidingGraph G S) lam s u t v := by
  have hrf {a b : ℝ} {z : V} (hz : z ∉ S)
      (h : (canonicalHarrisEnv lam ω₁).IsRecoveryFree z a b) :
      (canonicalHarrisEnv lam ω₂).IsRecoveryFree z a b :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦ by
      obtain ⟨n, hn⟩ := (mem_recoveries_canonicalHarrisEnv_iff _ _ _ _).mp hm
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp h τ hτ
        ((mem_recoveries_canonicalHarrisEnv_iff _ _ _ _).mpr
          ⟨n, by rwa [recoveryArrival_def, hrec z hz]⟩)
  induction hp with
  | residence hab hfree => exact .residence hab (hrf hu hfree)
  | arrowStep ham hmb hfree ha _ ih =>
    have hw : _ ∉ S := ha.adj.2.2
    refine .arrowStep ham hmb (hrf hu hfree) ?_ (ih hw)
    rw [hasActiveArrow_canonicalHarrisEnv_iff] at ha ⊢
    obtain ⟨hadj, hpos, n, hn⟩ := ha; exact ⟨hadj, hpos, n, by rwa [← harr _ _ hu hw]⟩

private theorem exists_path_sinkAvoidingGraph {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (w : G.Walk a b) (hw : w.IsPath) (havoid : ∀ z ∈ w.support, z ∉ S) :
    ∃ p : (sinkAvoidingGraph G S).Path a b, p.1.length = w.length ∧ p.1.support = w.support := by
  induction w with
  | nil => exact ⟨⟨.nil, .nil⟩, rfl, rfl⟩
  | @cons a b c hadj q ih =>
    have hnd := hw.support_nodup; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    obtain ⟨p', hlen, hsup⟩ := ih (SimpleGraph.Walk.IsPath.mk' hnd.2) fun z hz ↦
      havoid z (by simp [hz])
    exact ⟨⟨.cons ⟨hadj, havoid a (by simp), havoid b (by simp [q.start_mem_support])⟩ p'.1,
      p'.2.cons (hsup ▸ hnd.1)⟩, by change p'.1.length + 1 = q.length + 1; omega,
      by change a :: p'.1.support = a :: q.support; rw [hsup]⟩

private theorem pow_div_one_add_le_hittingEvent_of_path {V : Type*} [Countable V]
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) {G : SimpleGraph V} {x y : V} (p : G.Path x y), p.1.length = n →
      (lam / (1 + lam)) ^ n ≤ (contactGraphicalMeasure V).real (hittingEvent G lam x y) := by
  classical
  intro n; induction n with
  | zero =>
    intro G x y p hlen; cases hp : p.1 with
    | cons _ _ => simp [hp] at hlen
    | nil =>
      rw [pow_zero]
      have hae : hittingEvent G lam x x =ᵐ[contactGraphicalMeasure V] Set.univ :=
        (ae_noMarkAt_sample (V := V) lam le_rfl).mono fun ω hno ↦ ⟨fun _ ↦ trivial,
          fun _ ↦ ⟨0, le_rfl, x, rfl, .residence le_rfl ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr
            fun τ hτ hm ↦ hno.1 x (le_antisymm hτ.2 hτ.1 ▸ hm))⟩⟩
      rw [measureReal_def, measure_congr hae, measure_univ, ENNReal.toReal_one]
  | succ n ih =>
    intro G x y p hlen; cases hp : p.1 with
    | nil => simp [hp] at hlen
    | @cons _ u _ hadj w =>
      have hw_len : w.length = n := by simpa [hp] using hlen
      have hnd := p.2.support_nodup; rw [hp, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      let G' := sinkAvoidingGraph G {x}
      obtain ⟨p', hlen', _⟩ := exists_path_sinkAvoidingGraph (G := G) (S := {x}) w
        (SimpleGraph.Walk.IsPath.mk' hnd.2) fun z hz hzx ↦ hnd.1 (hzx ▸ hz)
      have hstep : ENNReal.ofReal (lam / (1 + lam)) *
          contactGraphicalMeasure V (hittingEvent G' lam u y) ≤
          contactGraphicalMeasure V (hittingEvent G lam x y) := by
        let i₁ : ContactStreamIndex V := .inl x; let i₂ : ContactStreamIndex V := .inr (x, u)
        let f : ((ℕ → ℝ) × (ℕ → ℝ)) × ContactGraphicalSample V → ContactGraphicalSample V :=
          fun q ↦ Function.update (Function.update q.2 i₂ q.1.2) i₁ q.1.1
        have hmp : MeasurePreserving f
            ((poissonStreamMeasure.prod poissonStreamMeasure).prod (contactGraphicalMeasure V))
            (contactGraphicalMeasure V) :=
          ((mp_updateCoord i₁).comp ((MeasurePreserving.id _).prod (mp_updateCoord i₂))).comp
            (MeasureTheory.measurePreserving_prodAssoc _ _ _)
        have hE := measurableSet_hittingEvent G lam x y
        rw [← hmp.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (hmp.measurable hE)]
        let A₁ : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {p | 0 < p.2 0 ∧ p.2 0 < lam * p.1 0}
        have hA₁ : MeasurableSet A₁ :=
          (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
            (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd)
              (measurable_const.mul ((measurable_pi_apply 0).comp measurable_fst)))
        have hpoint : ∀ q ∈ A₁, contactGraphicalMeasure V (hittingEvent G' lam u y) ≤
            contactGraphicalMeasure V (Prod.mk q ⁻¹' (f ⁻¹' hittingEvent G lam x y)) := by
          intro q hq; let τ : ℝ := q.2 0 / lam; have hτpos : 0 < τ := div_pos hq.1 hlam
          let tτ : ℝ≥0 := ⟨τ, hτpos.le⟩
          rw [← (mp_sampShift lam tτ).measure_preimage
            (measurableSet_hittingEvent G' lam u y).nullMeasurableSet]
          refine measure_mono_ae ?_
          filter_upwards [ae_mem_goodSampleSet (V := V), ae_noMarkAt_sample (V := V) lam hτpos.le]
            with ω hgood hno ⟨s, hs, _, hu₀, hp_sh⟩
          rw [Set.mem_singleton_iff.mp hu₀] at hp_sh
          have hp_orig := (hasOpenPath_sampShift_iff (t := tτ) hlam hgood hno le_rfl).mp hp_sh
          rw [add_zero] at hp_orig
          have hp_rep := hasOpenPath_sinkAvoidingGraph_of_agree (S := {x}) (ω₂ := f (q, ω))
            (fun z hz ↦ by
              have hne : z ≠ x := hz
              dsimp only [f, i₁, i₂]
              rw [Function.update_of_ne (by simp [hne]), Function.update_of_ne (by simp)])
            (fun a b ha _ ↦ by
              have hne : a ≠ x := ha
              dsimp only [f, i₁, i₂]
              rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp [hne])])
            hadj.ne.symm hp_orig
          refine ⟨τ + s, by linarith, x, rfl, .arrowStep hτpos.le (by linarith) ?_ ?_
            (hp_rep.mono (sinkAvoidingGraph_le G {x}) le_rfl)⟩
          · refine (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun r hr hrm ↦ ?_
            obtain ⟨k, hk⟩ := (mem_recoveries_canonicalHarrisEnv_iff _ _ _ _).mp hrm
            have h1 : q.1 0 ≤ streamPartialSum (k + 1) q.1 :=
              (le_max_left _ _).trans (Finset.single_le_sum (f := fun j ↦ max (q.1 j) 0)
                (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr (Nat.succ_pos k)))
            have h2 : r = streamPartialSum (k + 1) q.1 := by
              simpa [f, i₁, recoveryArrival_def, streamArrival_def, one_pos] using hk.symm
            have hτlt : τ < q.1 0 :=
              (div_lt_iff₀ hlam).mpr (by linarith [hq.2] : q.2 0 < q.1 0 * lam)
            linarith [hr.2, h1, h2, hτlt]
          · refine (hasActiveArrow_canonicalHarrisEnv_iff _ _ _ _ _ _).mpr ⟨hadj, hlam, 0, ?_⟩
            simp [f, i₁, i₂, streamArrival_def, hlam, streamPartialSum_eq_sum,
              max_eq_left hq.1.le, τ]
        calc ENNReal.ofReal (lam / (1 + lam)) * contactGraphicalMeasure V (hittingEvent G' lam u y)
            = ∫⁻ _ in A₁, contactGraphicalMeasure V (hittingEvent G' lam u y)
                ∂(poissonStreamMeasure.prod poissonStreamMeasure) := by
                  rw [setLIntegral_const, exp_compete_prob hlam, mul_comm]
          _ ≤ ∫⁻ q in A₁, contactGraphicalMeasure V (Prod.mk q ⁻¹' (f ⁻¹' hittingEvent G lam x y))
                ∂(poissonStreamMeasure.prod poissonStreamMeasure) := setLIntegral_mono' hA₁ hpoint
          _ ≤ ∫⁻ q, contactGraphicalMeasure V (Prod.mk q ⁻¹' (f ⁻¹' hittingEvent G lam x y))
                ∂(poissonStreamMeasure.prod poissonStreamMeasure) := setLIntegral_le_lintegral A₁ _
      have hstep_real : (lam / (1 + lam)) *
          (contactGraphicalMeasure V).real (hittingEvent G' lam u y) ≤
          (contactGraphicalMeasure V).real (hittingEvent G lam x y) := by
        have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hstep
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
          ← measureReal_def] at h1
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih p' (hlen'.trans hw_len))
        (by positivity)).trans hstep_real

/-- Trivial geodesic hitting probability lower bound: on any countable graph `G`, for `lam > 0`
and reachable vertices `x` and `y`,
$\mathbb{P}(x \rightsquigarrow y) \ge \left(\frac{\lambda}{1 + \lambda}\right)^{d_G(x, y)}$. -/
theorem pow_div_one_add_le_contactGraphicalMeasure_real_hittingEvent {V : Type*} [Countable V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) {x y : V} (hxy : G.Reachable x y) :
    (lam / (1 + lam)) ^ (G.dist x y) ≤
      (contactGraphicalMeasure V).real (hittingEvent G lam x y) := by
  classical
  obtain ⟨w, hw⟩ := hxy.exists_walk_length_eq_dist
  exact pow_div_one_add_le_hittingEvent_of_path hlam (G.dist x y) w.toPath
    (le_antisymm (hw ▸ w.length_bypass_le_length) (SimpleGraph.dist_le w.toPath.1))

end GeodesicLowerBound

end

end ProbabilityTheory
