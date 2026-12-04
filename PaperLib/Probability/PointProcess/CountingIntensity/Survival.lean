module

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping

import PaperLib.Probability.PointProcess.SpecificEntropy
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Orderly Counting Measures, Jump Times, and Conditional Survival Formula

Defines orderly half-line counting random measures (`IsOrderlyCountingMeasure`), positive jump times
(`countingJumpTime`), and Dirac-sum reconstruction, and establishes the conditional survival
identity (`setIntegral_survival_of_history_intensity`) for history-determined stochastic intensities
via dyadic exponential martingales.

## Main declarations

- `ProbabilityTheory.IsOrderlyCountingMeasure`, `ProbabilityTheory.countingJumpTime`,
  `ProbabilityTheory.measureOfJumpTimes`
- `ProbabilityTheory.countingJumpTime_le_ofReal_iff`,
  `ProbabilityTheory.countingJumpTime_strictMono_of_lt_top`,
  `ProbabilityTheory.restrict_Ioi_eq_sum_dirac_countingJumpTime`
- `ProbabilityTheory.setIntegral_survival_of_history_intensity`
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Orderly Counting Measures and Jump Times -/

section OrderlyCountingMeasure
variable {Ω : Type*} [MeasurableSpace Ω]

/-- An orderly counting random measure on `(0, ∞)`: `P`-a.e. integer-valued on `(0, ∞)`, simple
(`M ω {x} ≤ 1` for all `x > 0`), and finite on every bounded window `(0, T]` (`T ≥ 0`). -/
def IsOrderlyCountingMeasure (M : Ω → Measure ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ((M ω).restrict (Ioi 0)).IsIntegerValued ∧
    (∀ x > 0, M ω {x} ≤ 1) ∧ (∀ T ≥ 0, M ω (Ioc 0 T) < ∞)

/-- Defining equation for `IsOrderlyCountingMeasure`. -/
theorem isOrderlyCountingMeasure_def (M : Ω → Measure ℝ) (P : Measure Ω) :
    IsOrderlyCountingMeasure M P =
      (∀ᵐ ω ∂P, ((M ω).restrict (Ioi 0)).IsIntegerValued ∧
        (∀ x > 0, M ω {x} ≤ 1) ∧ (∀ T ≥ 0, M ω (Ioc 0 T) < ∞)) := rfl

/-- Characterization of `IsOrderlyCountingMeasure`. -/
@[simp, grind =] theorem isOrderlyCountingMeasure_iff {M : Ω → Measure ℝ} {P : Measure Ω} :
    IsOrderlyCountingMeasure M P ↔
      ∀ᵐ ω ∂P, ((M ω).restrict (Ioi 0)).IsIntegerValued ∧
        (∀ x > 0, M ω {x} ≤ 1) ∧ (∀ T ≥ 0, M ω (Ioc 0 T) < ∞) := Iff.rfl

/-- Almost-sure integer-valuedness of `(M ω).restrict (Ioi 0)`. -/
theorem IsOrderlyCountingMeasure.ae_isIntegerValued {M : Ω → Measure ℝ} {P : Measure Ω}
    (h : IsOrderlyCountingMeasure M P) :
    ∀ᵐ ω ∂P, ((M ω).restrict (Ioi 0)).IsIntegerValued := h.mono fun _ hω ↦ hω.1

/-- Almost-sure simplicity `M ω {x} ≤ 1` for all `x > 0`. -/
theorem IsOrderlyCountingMeasure.ae_singleton_le_one {M : Ω → Measure ℝ} {P : Measure Ω}
    (h : IsOrderlyCountingMeasure M P) :
    ∀ᵐ ω ∂P, ∀ x > 0, M ω {x} ≤ 1 := h.mono fun _ hω ↦ hω.2.1

/-- Almost-sure bounded-window finiteness `M ω (Ioc 0 T) < ∞` for all `T ≥ 0`. -/
theorem IsOrderlyCountingMeasure.ae_Ioc_lt_top {M : Ω → Measure ℝ} {P : Measure Ω}
    (h : IsOrderlyCountingMeasure M P) :
    ∀ᵐ ω ∂P, ∀ T ≥ 0, M ω (Ioc 0 T) < ∞ := h.mono fun _ hω ↦ hω.2.2

/-- The `k`-th positive jump time of a measure `μ` on `ℝ`, extracted via `Measure.occurrenceTime`
of `((μ.restrict (Ioi 0)).map Real.toNNReal)`. -/
def countingJumpTime (μ : Measure ℝ) (k : ℕ) : ℝ≥0∞ :=
  ((μ.restrict (Ioi 0)).map Real.toNNReal).occurrenceTime k

/-- Defining equation for `countingJumpTime`. -/
theorem countingJumpTime_def (μ : Measure ℝ) (k : ℕ) :
    countingJumpTime μ k = ((μ.restrict (Ioi 0)).map Real.toNNReal).occurrenceTime k := rfl

/-- Measurability of `μ ↦ countingJumpTime μ k`. -/
@[fun_prop] theorem measurable_countingJumpTime (k : ℕ) :
    Measurable (fun μ : Measure ℝ ↦ countingJumpTime μ k) :=
  (Measure.measurable_occurrenceTime k).comp
    ((Measure.measurable_map Real.toNNReal measurable_real_toNNReal).comp
      (Measure.measurable_restrict measurableSet_Ioi))

/-- Measurability of the jump-time sequence `μ ↦ (countingJumpTime μ ·)`. -/
@[fun_prop] theorem measurable_countingJumpTime_pi :
    Measurable (fun μ : Measure ℝ ↦ countingJumpTime μ) :=
  measurable_pi_iff.mpr measurable_countingJumpTime

/-- Monotonicity of `countingJumpTime μ` in the jump index `k`. -/
theorem monotone_countingJumpTime (μ : Measure ℝ) : Monotone (countingJumpTime μ) :=
  ((μ.restrict (Ioi 0)).map Real.toNNReal).monotone_occurrenceTime

/-- Every jump time of the zero measure is `∞`. -/
@[simp, grind =] theorem countingJumpTime_zero (k : ℕ) :
    countingJumpTime (0 : Measure ℝ) k = ∞ := by
  simp [countingJumpTime_def]

/-- Mass of `(0, t]` equals the `Iic t` mass of `(μ.restrict (Ioi 0)).map Real.toNNReal`. -/
theorem map_toNNReal_restrict_Ioi_Iic (μ : Measure ℝ) (t : ℝ≥0) :
    ((μ.restrict (Ioi 0)).map Real.toNNReal) (Iic t) = μ (Ioc 0 (t : ℝ)) := by
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  congr 1; ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
  exact ⟨fun ⟨hx, h0⟩ ↦ ⟨h0, (Real.toNNReal_le_iff_le_coe).mp hx⟩,
    fun ⟨h0, hx⟩ ↦ ⟨(Real.toNNReal_le_iff_le_coe).mpr hx, h0⟩⟩

private lemma isLocallyFinite_map_toNNReal_restrict_Ioi {μ : Measure ℝ}
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) :
    IsLocallyFiniteMeasure ((μ.restrict (Ioi 0)).map Real.toNNReal) := by
  refine ⟨fun t ↦ ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), ?_⟩⟩
  refine (measure_mono Iio_subset_Iic_self).trans_lt ?_
  rw [map_toNNReal_restrict_Ioi_Iic]; exact hfin (t + 1 : ℝ≥0) (by positivity)

/-- Threshold equivalence for locally finite `μ` on `(0, ∞)`:
`countingJumpTime μ n ≤ ENNReal.ofReal t ↔ (n + 1 : ℝ≥0∞) ≤ μ (Ioc 0 t)` for `0 ≤ t`. -/
theorem countingJumpTime_le_ofReal_iff {μ : Measure ℝ} (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    countingJumpTime μ n ≤ ENNReal.ofReal t ↔ (n + 1 : ℝ≥0∞) ≤ μ (Ioc 0 t) := by
  have := isLocallyFinite_map_toNNReal_restrict_Ioi hfin
  rw [countingJumpTime_def, ENNReal.ofReal_eq_coe_nnreal ht, Measure.occurrenceTime_le_iff,
    map_toNNReal_restrict_Ioi_Iic]
  rfl

/-- Real-valued threshold equivalence for orderly `μ` on `(0, ∞)`:
`countingJumpTime μ n ≤ ENNReal.ofReal t ↔ (n + 1 : ℝ) ≤ μ.real (Ioc 0 t)` for `0 ≤ t`. -/
theorem countingJumpTime_le_ofReal_iff_measureReal {μ : Measure ℝ}
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    countingJumpTime μ n ≤ ENNReal.ofReal t ↔ (n + 1 : ℝ) ≤ μ.real (Ioc 0 t) := by
  rw [countingJumpTime_le_ofReal_iff hfin n ht, measureReal_def,
    ← ENNReal.toReal_le_toReal (by simp) (hfin t ht).ne,
    ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- Positivity of every jump time when `μ (Ioc 0 T) < ∞` for all `T ≥ 0`. -/
theorem countingJumpTime_pos {μ : Measure ℝ} (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) (k : ℕ) :
    0 < countingJumpTime μ k := by
  by_contra hle; push Not at hle
  have h0 : countingJumpTime μ k ≤ ENNReal.ofReal 0 := by simpa using hle
  rw [countingJumpTime_le_ofReal_iff hfin k le_rfl] at h0
  simp at h0

/-- Strict monotonicity of finite jump times for an orderly measure `μ`. -/
theorem countingJumpTime_strictMono_of_lt_top {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, μ {x} ≤ 1)
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) {j k : ℕ} (hjk : j < k)
    (hfin_j : countingJumpTime μ j ≠ ∞) :
    countingJumpTime μ j < countingJumpTime μ k := by
  have hle : countingJumpTime μ j ≤ countingJumpTime μ k := monotone_countingJumpTime μ hjk.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set t : ℝ := (countingJumpTime μ j).toReal
  have ht_pos : 0 < t := ENNReal.toReal_pos (countingJumpTime_pos hfin j).ne' hfin_j
  have ht_eq : ENNReal.ofReal t = countingJumpTime μ j := ENNReal.ofReal_toReal hfin_j
  have hk_le : (k + 1 : ℝ≥0∞) ≤ μ (Ioc 0 t) :=
    (countingJumpTime_le_ofReal_iff hfin k ht_pos.le).mp (ht_eq ▸ heq.ge)
  have hlt_s (s : ℝ) (hs0 : 0 ≤ s) (hst : s < t) : μ (Ioc 0 s) ≤ j := by
    have hnot : ¬ (countingJumpTime μ j ≤ ENNReal.ofReal s) := by
      rw [← ht_eq, ENNReal.ofReal_le_ofReal_iff hs0]; exact hst.not_ge
    rw [countingJumpTime_le_ofReal_iff hfin j hs0] at hnot
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc (by
      rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self]; exact hfin s hs0)
    rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self] at hm
    rw [hm] at hnot ⊢; norm_cast at hnot ⊢; omega
  have hIoo_le : μ (Ioo 0 t) ≤ j := by
    have hseq : Ioo 0 t = ⋃ m : ℕ, Ioc 0 (t - t / ((m : ℝ) + 2)) := by
      ext x; simp only [mem_Ioo, mem_iUnion, mem_Ioc]; constructor
      · rintro ⟨hx0, hxt⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (t / (t - x))
        refine ⟨m, hx0, ?_⟩
        have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have h1 : t / ((m : ℝ) + 2) < t - x := by
          rw [div_lt_iff₀ hpos]
          have h2 : t < (m : ℝ) * (t - x) := (div_lt_iff₀ (sub_pos.mpr hxt)).mp hm
          nlinarith
        linarith
      · rintro ⟨m, hx0, hxm⟩
        exact ⟨hx0, hxm.trans_lt (sub_lt_self t (by positivity))⟩
    have hmono_seq : Monotone (fun m : ℕ ↦ Ioc 0 (t - t / ((m : ℝ) + 2))) := by
      intro a b hab; refine Ioc_subset_Ioc_right ?_
      have : t / ((b : ℝ) + 2) ≤ t / ((a : ℝ) + 2) := by gcongr
      linarith
    rw [hseq, hmono_seq.measure_iUnion]
    refine iSup_le fun m ↦ hlt_s _ ?_ (sub_lt_self t (by positivity))
    have : t / ((m : ℝ) + 2) ≤ t := div_le_self ht_pos.le (by linarith)
    linarith
  have hsplit : Ioc 0 t = Ioo 0 t ∪ {t} := (Ioo_union_right ht_pos).symm
  have hdisj : Disjoint (Ioo 0 t) {t} := disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl
  have hle_j1 : μ (Ioc 0 t) ≤ (j : ℝ≥0∞) + 1 := by
    rw [hsplit, measure_union hdisj (measurableSet_singleton t)]
    exact add_le_add hIoo_le (hsimp t ht_pos)
  have hkj : (k + 1 : ℝ≥0∞) ≤ (j : ℝ≥0∞) + 1 := hk_le.trans hle_j1
  have hkj' : k + 1 ≤ j + 1 := by exact_mod_cast hkj
  omega

/-- Pathwise count reconstruction for an orderly measure `μ`: on `(0, ∞)`, `μ` equals the sum of
Dirac masses at its finite jump times `countingJumpTime μ k`. -/
theorem restrict_Ioi_eq_sum_dirac_countingJumpTime {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) :
    μ.restrict (Ioi 0) = Measure.sum (fun k : ℕ ↦
      if countingJumpTime μ k ≠ ∞ then Measure.dirac (countingJumpTime μ k).toReal else 0) := by
  let ν : Measure ℝ := Measure.sum (fun k : ℕ ↦
    if countingJumpTime μ k ≠ ∞ then Measure.dirac (countingJumpTime μ k).toReal else 0)
  have hν_nonpos (t : ℝ) (ht : t ≤ 0) : ν (Iic t) = 0 := by
    rw [Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_iff]
    intro k; split_ifs with hk
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem]
      simp only [mem_Iic, not_le]
      exact ht.trans_lt (ENNReal.toReal_pos (countingJumpTime_pos hfin k).ne' hk)
    · simp
  have hν_Ioc (t : ℝ) (ht : 0 ≤ t) : ν (Ioc 0 t) = μ (Ioc 0 t) := by
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc (by
      rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self]; exact hfin t ht)
    rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self] at hm
    rw [Measure.sum_apply _ measurableSet_Ioc, hm]
    have hiff (k : ℕ) : (countingJumpTime μ k ≠ ∞ ∧
        (countingJumpTime μ k).toReal ∈ Ioc 0 t) ↔ k < m := by
      constructor
      · rintro ⟨hk, _, hkt⟩
        have hle : countingJumpTime μ k ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal hk]
          exact ENNReal.ofReal_le_ofReal hkt
        rw [countingJumpTime_le_ofReal_iff hfin k ht, hm] at hle
        exact_mod_cast hle
      · intro hkm
        have hle : countingJumpTime μ k ≤ ENNReal.ofReal t := by
          rw [countingJumpTime_le_ofReal_iff hfin k ht, hm]; exact_mod_cast hkm
        have hk : countingJumpTime μ k ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        refine ⟨hk, ENNReal.toReal_pos (countingJumpTime_pos hfin k).ne' hk, ?_⟩
        exact (ENNReal.toReal_le_toReal hk ENNReal.ofReal_ne_top).mpr hle |>.trans_eq
          (ENNReal.toReal_ofReal ht)
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      obtain ⟨hfin_k, hmem⟩ := (hiff k).mpr (Finset.mem_range.mp hk)
      simp [hfin_k, hmem]
    · intro k hk
      have hnot : ¬ (countingJumpTime μ k ≠ ∞ ∧ (countingJumpTime μ k).toReal ∈ Ioc 0 t) :=
        fun h ↦ hk (Finset.mem_range.mpr ((hiff k).mp h))
      split_ifs with hfin_k
      · rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem]
        exact fun hm' ↦ hnot ⟨hfin_k, hm'⟩
      · simp
  have hIic_empty (t : ℝ) (ht : t ≤ 0) : Iic t ∩ Ioi 0 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and,
      not_lt]; intro hx; linarith
  have hμ_Iic (t : ℝ) : (μ.restrict (Ioi 0)) (Iic t) = ν (Iic t) := by
    rcases le_or_gt t 0 with ht | ht
    · rw [Measure.restrict_apply measurableSet_Iic, hIic_empty t ht, measure_empty, hν_nonpos t ht]
    · have hsplit : Iic t = Iic 0 ∪ Ioc 0 t := by
        ext x; simp only [mem_Iic, mem_union, mem_Ioc]; constructor
        · intro hx; rcases le_or_gt x 0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, hx⟩
        · rintro (h0 | ⟨_, hx⟩); · exact h0.trans ht.le
          · exact hx
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ h2.1.not_ge h1
      rw [hsplit, measure_union hdisj measurableSet_Ioc, measure_union hdisj measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Iic, hIic_empty 0 le_rfl,
        measure_empty, hν_nonpos 0 le_rfl, zero_add, zero_add,
        Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self, hν_Ioc t ht.le]
  refine Measure.ext_of_Iic' (μ.restrict (Ioi 0)) ν (fun t ↦ ?_) hμ_Iic
  rcases le_or_gt t 0 with ht | ht
  · rw [Measure.restrict_apply measurableSet_Iic, hIic_empty t ht, measure_empty]
    exact ENNReal.zero_ne_top
  · rw [Measure.restrict_apply measurableSet_Iic,
      show Iic t ∩ Ioi 0 = Ioc 0 t by ext x; simp [and_comm]]
    exact (hfin t ht.le).ne

/-- Almost-sure Dirac-sum reconstruction of `(M ω).restrict (Ioi 0)` from its jump times
`countingJumpTime (M ω) k` for an orderly counting measure `M`. -/
theorem IsOrderlyCountingMeasure.ae_restrict_Ioi_eq_sum_dirac {M : Ω → Measure ℝ} {P : Measure Ω}
    (h : IsOrderlyCountingMeasure M P) :
    ∀ᵐ ω ∂P, (M ω).restrict (Ioi 0) = Measure.sum (fun k : ℕ ↦
      if countingJumpTime (M ω) k ≠ ∞ then
        Measure.dirac (countingJumpTime (M ω) k).toReal else 0) :=
  h.mono fun _ hω ↦ restrict_Ioi_eq_sum_dirac_countingJumpTime hω.1 hω.2.2

/-- Reconstruct a measure on `ℝ` from a sequence of extended jump times `v : ℕ → ℝ≥0∞`. -/
def measureOfJumpTimes (v : ℕ → ℝ≥0∞) : Measure ℝ :=
  Measure.sum (fun k : ℕ ↦ if v k ≠ ∞ then Measure.dirac (v k).toReal else 0)

/-- Defining equation for `measureOfJumpTimes`. -/
theorem measureOfJumpTimes_def (v : ℕ → ℝ≥0∞) :
    measureOfJumpTimes v =
      Measure.sum (fun k : ℕ ↦ if v k ≠ ∞ then Measure.dirac (v k).toReal else 0) := rfl

/-- Measurability of `measureOfJumpTimes`. -/
@[fun_prop] theorem measurable_measureOfJumpTimes : Measurable measureOfJumpTimes := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [measureOfJumpTimes_def, Measure.sum_apply _ hs]
  refine Measurable.tsum fun k ↦ ?_
  have h1 : Measurable fun v : ℕ → ℝ≥0∞ ↦ Measure.dirac (v k).toReal s :=
    (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp (ENNReal.measurable_toReal.comp (measurable_pi_apply k)))
  have hne : MeasurableSet {v : ℕ → ℝ≥0∞ | v k ≠ ∞} :=
    (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl
  have heq : (fun v : ℕ → ℝ≥0∞ ↦ (if v k ≠ ∞ then Measure.dirac (v k).toReal else 0) s) =
      fun v ↦ if v k ≠ ∞ then Measure.dirac (v k).toReal s else 0 := by
    funext v; split_ifs <;> simp
  rw [heq]; exact h1.ite hne measurable_const

/-- Pathwise `ℕ`-count realization for an integer-valued locally finite measure on `(0, ∞)`. -/
theorem orderly_count_nat {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, μ (Ioc 0 t) = n ∧ μ.real (Ioc 0 t) = n := by
  obtain ⟨n, hn⟩ := hint.exists_eq_natCast measurableSet_Ioc (by
    rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self]; exact hfin t ht)
  rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self] at hn
  exact ⟨n, hn, by simp [measureReal_def, hn]⟩

/-- Upper count-jump equivalence `μ.real (Ioc 0 t) ≤ n ↔ ENNReal.ofReal t < countingJumpTime μ n`
for an integer-valued locally finite measure on `(0, ∞)` and `0 ≤ t`. -/
theorem orderly_count_le_iff_lt {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Ioc 0 t) ≤ n ↔ ENNReal.ofReal t < countingJumpTime μ n := by
  obtain ⟨m, hm, hmr⟩ := orderly_count_nat hint hfin ht
  rw [hmr, Nat.cast_le, ← not_lt, ← Nat.add_one_le_iff, ← not_le]
  refine not_congr ?_
  rw [countingJumpTime_le_ofReal_iff hfin n ht, hm]; norm_cast

/-- Exact count characterization `μ.real (Ioc 0 t) = n` in terms of `countingJumpTime` for an
integer-valued locally finite measure on `(0, ∞)` and `0 ≤ t`. -/
theorem orderly_count_eq_iff {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Ioc 0 t) = n ↔
      (∀ j : Fin n, countingJumpTime μ j ≤ ENNReal.ofReal t) ∧
        ENNReal.ofReal t < countingJumpTime μ n := by
  obtain ⟨m, hm, hmr⟩ := orderly_count_nat hint hfin ht
  rw [hmr, Nat.cast_inj]
  constructor
  · rintro rfl; refine ⟨fun j ↦ ?_, (orderly_count_le_iff_lt hint hfin m ht).mp (by rw [hmr])⟩
    rw [countingJumpTime_le_ofReal_iff hfin j ht, hm]; exact_mod_cast j.isLt
  · rintro ⟨hle, hgt⟩
    have h1 : m ≤ n := by
      have hlt := (orderly_count_le_iff_lt hint hfin n ht).mpr hgt
      rw [hmr] at hlt; exact_mod_cast hlt
    cases n with
    | zero => omega
    | succ k =>
      have h2 := (countingJumpTime_le_ofReal_iff hfin k ht).mp (hle ⟨k, Nat.lt_succ_self k⟩)
      rw [hm] at h2; have h2' : k + 1 ≤ m := by exact_mod_cast h2
      omega

private lemma orderly_count_path_properties {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, μ {x} ≤ 1)
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) :
    let f : ℝ → ℕ := fun t ↦ ⌊μ.real (Ioc 0 t)⌋₊
    (∀ t ≥ 0, (f t : ℝ) = μ.real (Ioc 0 t)) ∧
    MonotoneOn f (Ici 0) ∧
    (∀ t ≥ 0, ContinuousWithinAt f (Ici t) t) ∧
    (∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → f x - f y ≤ 1) := by
  intro f
  have hcast (t : ℝ) (ht : 0 ≤ t) : (f t : ℝ) = μ.real (Ioc 0 t) := by
    obtain ⟨n, _, hnr⟩ := orderly_count_nat hint hfin ht
    simp [f, hnr]
  have hmono : MonotoneOn f (Ici 0) := by
    intro a ha b hb hab
    have hle : μ.real (Ioc 0 a) ≤ μ.real (Ioc 0 b) :=
      measureReal_mono (Ioc_subset_Ioc_right hab) (hfin b hb).ne
    rw [← hcast a ha, ← hcast b hb] at hle; exact_mod_cast hle
  have hrc (t : ℝ) (ht : 0 ≤ t) : ContinuousWithinAt f (Ici t) t := by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff]
    set m := f t
    have hm : μ.real (Ioc 0 t) = m := (hcast t ht).symm
    have hlt : ENNReal.ofReal t < countingJumpTime μ m :=
      (orderly_count_le_iff_lt hint hfin m ht).mp (by rw [hm])
    have hgt : ∃ u : ℝ, t < u ∧ ENNReal.ofReal u < countingJumpTime μ m := by
      cases hck : countingJumpTime μ m with
      | top => exact ⟨t + 1, lt_add_one t, ENNReal.ofReal_lt_top⟩
      | coe r =>
        have htr : t < (r : ℝ) := by
          rw [hck, ENNReal.ofReal_lt_coe_iff ht] at hlt; exact hlt
        refine ⟨(t + r) / 2, by linarith, ?_⟩
        rw [ENNReal.ofReal_lt_coe_iff (by linarith)]; linarith
    obtain ⟨u, htu, hu⟩ := hgt
    filter_upwards [Iio_mem_nhds htu] with s hsu hts
    have hs0 : 0 ≤ s := ht.trans hts
    have hle : f s ≤ m := by
      have h1 : ENNReal.ofReal s < countingJumpTime μ m :=
        (ENNReal.ofReal_le_ofReal hsu.le).trans_lt hu
      have h2 := (orderly_count_le_iff_lt hint hfin m hs0).mpr h1
      rw [← hcast s hs0] at h2; exact_mod_cast h2
    exact le_antisymm hle (hmono ht hs0 hts)
  have hjump (x : ℝ) (hx : 0 < x) : ∃ δ > 0, ∀ y, x - δ < y → y < x → f x - f y ≤ 1 := by
    cases hfx : f x with
    | zero => exact ⟨1, zero_lt_one, fun _ _ _ ↦ by omega⟩
    | succ m =>
      have hxm : μ.real (Ioc 0 x) = (m + 1 : ℕ) := by rw [← hcast x hx.le, hfx]
      have hle_m : countingJumpTime μ m ≤ ENNReal.ofReal x :=
        (countingJumpTime_le_ofReal_iff_measureReal hfin m hx.le).mpr (by rw [hxm]; simp)
      have hm_ne : countingJumpTime μ m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_m
      have hm_pos : 0 < (countingJumpTime μ m).toReal :=
        ENNReal.toReal_pos (countingJumpTime_pos hfin m).ne' hm_ne
      have hm_le_x : (countingJumpTime μ m).toReal ≤ x := by
        simpa [ENNReal.toReal_ofReal hx.le] using
          (ENNReal.toReal_le_toReal hm_ne ENNReal.ofReal_ne_top).mpr hle_m
      rcases lt_or_eq_of_le hm_le_x with hlt | heq
      · refine ⟨x - (countingJumpTime μ m).toReal, sub_pos.mpr hlt, fun y hy1 _ ↦ ?_⟩
        have hy0 : 0 ≤ y := by linarith
        have hmy : countingJumpTime μ m ≤ ENNReal.ofReal y := by
          rw [← ENNReal.ofReal_toReal hm_ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
        have hfy := (countingJumpTime_le_ofReal_iff_measureReal hfin m hy0).mp hmy
        rw [← hcast y hy0] at hfy; have hfy' : m + 1 ≤ f y := by exact_mod_cast hfy
        omega
      · cases m with
        | zero => exact ⟨1, zero_lt_one, fun _ _ _ ↦ by omega⟩
        | succ j =>
          have hj_ne : countingJumpTime μ j ≠ ∞ :=
            ne_top_of_le_ne_top hm_ne (monotone_countingJumpTime μ (Nat.le_succ j))
          have hj_lt : countingJumpTime μ j < countingJumpTime μ (j + 1) :=
            countingJumpTime_strictMono_of_lt_top hint hsimp hfin (Nat.lt_succ_self j) hj_ne
          have hj_lt_x : (countingJumpTime μ j).toReal < x := by
            rw [← heq]; exact (ENNReal.toReal_lt_toReal hj_ne hm_ne).mpr hj_lt
          have hj_pos : 0 < (countingJumpTime μ j).toReal :=
            ENNReal.toReal_pos (countingJumpTime_pos hfin j).ne' hj_ne
          refine ⟨x - (countingJumpTime μ j).toReal, sub_pos.mpr hj_lt_x, fun y hy1 _ ↦ ?_⟩
          have hy0 : 0 ≤ y := by linarith
          have hjy : countingJumpTime μ j ≤ ENNReal.ofReal y := by
            rw [← ENNReal.ofReal_toReal hj_ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
          have hfy := (countingJumpTime_le_ofReal_iff_measureReal hfin j hy0).mp hjy
          rw [← hcast y hy0] at hfy; have hfy' : j + 1 ≤ f y := by exact_mod_cast hfy
          omega
  exact ⟨hcast, hmono, hrc, hjump⟩

end OrderlyCountingMeasure

/-! ### Conditional Survival Formula via Dyadic Exponential Martingales -/

section ConditionalSurvival

private abbrev dyadicPtU (s t : ℝ) (k m : ℕ) : ℝ := s + (m : ℝ) * (2 : ℝ)⁻¹ ^ k * (t - s)

private lemma dyadicPtU_mem_Icc {s t : ℝ} (hst : s ≤ t) (k : ℕ) {m : ℕ} (hm : m ≤ 2 ^ k) :
    dyadicPtU s t k m ∈ Icc s t := by
  have hm_le : (m : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), one_mul]
    exact_mod_cast hm
  have hnn : 0 ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ k * (t - s) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hst)
  have hup : (m : ℝ) * (2 : ℝ)⁻¹ ^ k * (t - s) ≤ t - s :=
    mul_le_of_le_one_left (sub_nonneg.mpr hst) hm_le
  exact ⟨by dsimp [dyadicPtU]; linarith, by dsimp [dyadicPtU]; linarith⟩

private lemma dyadicPtU_mono {s t : ℝ} (hst : s ≤ t) (k m : ℕ) :
    dyadicPtU s t k m ≤ dyadicPtU s t k (m + 1) := by
  dsimp [dyadicPtU]; have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have : (0 : ℝ) ≤ t - s := sub_nonneg.mpr hst; gcongr

private lemma dyadicPtU_sum_range_sub (g : ℝ → ℝ) (s t : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 ^ k), (g (dyadicPtU s t k (m + 1)) - g (dyadicPtU s t k m)) =
      g t - g s := by
  rw [Finset.sum_range_sub (fun m ↦ g (dyadicPtU s t k m)),
    show dyadicPtU s t k 0 = s by simp [dyadicPtU],
    show dyadicPtU s t k (2 ^ k) = t by
      dsimp [dyadicPtU]; rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat,
        mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero' ℝ)), one_mul, add_sub_cancel]]

private lemma real_exp_sub_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp x - 1 - x| ≤ 2 * x ^ 2 := by
  have h1 : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at this
    have hle := (abs_le.mp this).2; rw [abs_of_nonneg hx0] at hle
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac] at hle; linarith [sq_nonneg x]
  rw [abs_of_nonneg h1]; linarith [sq_nonneg x]

private lemma integral_mul_eq_zero_of_condExp_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {W D : Ω → ℝ}
    (hW : StronglyMeasurable[m] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) (hD_int : Integrable D P)
    (hD_cond : P[D | m] =ᵐ[P] 0) : ∫ ω, W ω * D ω ∂P = 0 := by
  have hW_int : Integrable (fun ω ↦ W ω * D ω) P :=
    hD_int.bdd_mul (c := C) (hW.mono hm).aestronglyMeasurable (ae_of_all P fun ω ↦ by
      simpa [Real.norm_eq_abs] using hWb ω)
  have h1 : P[W * D | m] =ᵐ[P] 0 :=
    (condExp_mul_of_stronglyMeasurable_left hW hW_int hD_int).trans
      (by filter_upwards [hD_cond] with ω hω; simp [hω])
  have hint : ∫ ω, P[W * D | m] ω ∂P = 0 := by
    rw [integral_congr_ae h1, Pi.zero_def, integral_zero]
  rw [integral_condExp hm] at hint; exact hint

private lemma uniform_unit_jump_on_IccU {f : ℝ → ℕ} {s t : ℝ} (hst : s ≤ t)
    (hmono : MonotoneOn f (Icc s t)) (hrc : ∀ x ∈ Icc s t, ContinuousWithinAt f (Ici x) x)
    (hjump : ∀ x ∈ Icc s t, ∃ ρ > 0, ∀ y ∈ Icc s t, x - ρ < y → y < x → f x - f y ≤ 1) :
    ∃ δ > 0, ∀ a b, s ≤ a → a ≤ b → b ≤ t → b - a < δ → f b - f a ≤ 1 := by
  have hlocal (x : ℝ) : ∃ r > 0, x ∈ Icc s t → ∀ a b,
      s ≤ a → a ≤ b → b ≤ t → |a - x| < r → |b - x| < r → f b - f a ≤ 1 := by
    by_cases hx : x ∈ Icc s t; swap; · exact ⟨1, zero_lt_one, fun h ↦ (hx h).elim⟩
    have hrc_x : ∀ᶠ z in 𝓝[≥] x, f z = f x := by
      simpa [ContinuousWithinAt, nhds_discrete, tendsto_pure] using hrc x hx
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hrc_x)
    obtain ⟨ρ, hρ_pos, hρ⟩ := hjump x hx
    refine ⟨min η ρ, lt_min hη_pos hρ_pos, fun _ a b ha hab hbt hax hbx ↦ ?_⟩
    have h1 := abs_lt.mp (hax.trans_le (min_le_right η ρ))
    have h2 := abs_lt.mp (hbx.trans_le (min_le_left η ρ))
    have hfb : f b ≤ f x := by
      rcases le_or_gt x b with hxb | hbx'
      · exact (hη (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith) hxb).le
      · exact hmono ⟨ha.trans hab, hbt⟩ hx hbx'.le
    have hfa : f x - f a ≤ 1 := by
      rcases lt_or_ge a x with hax' | hxa; · exact hρ a ⟨ha, hab.trans hbt⟩ (by linarith) hax'
      have := hmono hx ⟨ha, hab.trans hbt⟩ hxa; omega
    omega
  choose r hr_pos hr using hlocal; obtain ⟨F, hF_sub, hF_cover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r x / 2)) (fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hr_pos x)))
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · exact False.elim (by simpa using hF_cover (left_mem_Icc.mpr hst))
  refine ⟨F.inf' hF_ne (fun x ↦ r x / 2), (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦
    half_pos (hr_pos x), fun a b ha hab hbt hba ↦ ?_⟩
  obtain ⟨x, hxF, hax⟩ := mem_iUnion₂.mp (hF_cover ⟨ha, hab.trans hbt⟩)
  rw [Metric.mem_ball, Real.dist_eq] at hax; have hba_lt : |b - a| < r x / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith [Finset.inf'_le (fun y ↦ r y / 2) hxF]
  exact hr x (hF_sub x hxF) a b ha hab hbt (by linarith [half_lt_self (hr_pos x)])
    ((by ring_nf : |b - x| = |(b - a) + (a - x)|) ▸
      (abs_add_le _ _).trans_lt (by linarith [add_halves (r x)]))

/-- Pathwise dyadic telescoping convergence for the stopped survival exponential on `[s, t]`. -/
private lemma dyadic_survival_pathwise {n : ℕ} {f : ℝ → ℕ} {A A' : ℝ → ℝ} {s t R : ℝ} (hst : s ≤ t)
    (hfs : f s = n) (hmono_f : MonotoneOn f (Icc s t))
    (hrc_f : ∀ x ∈ Icc s t, ContinuousWithinAt f (Ici x) x)
    (hjump_f : ∀ x ∈ Icc s t, ∃ ρ > 0, ∀ y ∈ Icc s t, x - ρ < y → y < x → f x - f y ≤ 1)
    (hmono_A : MonotoneOn A (Icc s t)) (hcont_A : ContinuousOn A (Icc s t))
    (hAs : A s = 0) (hAR : A t ≤ R) (hA'_mono : MonotoneOn A' (Icc s t))
    (hA'_eq : ∀ a b, s ≤ a → a ≤ b → b ≤ t → f a = n → f b = n → A' b - A' a = A b - A a)
    (hA'_cont : ContinuousOn A' (Icc s t)) :
    let g : ℝ → ℝ := fun x ↦ if f x = n then Real.exp (A x) else 0
    let S (k : ℕ) : ℝ := ∑ m ∈ Finset.range (2 ^ k),
      (if f (dyadicPtU s t k m) = n then Real.exp (A (dyadicPtU s t k m)) else 0) *
        (((f (dyadicPtU s t k (m + 1)) : ℝ) - A' (dyadicPtU s t k (m + 1))) -
          ((f (dyadicPtU s t k m) : ℝ) - A' (dyadicPtU s t k m)))
    (∀ k, |S k| ≤ Real.exp R * (((f t : ℝ) - (f s : ℝ)) + (A' t - A' s))) ∧
    Tendsto S atTop (𝓝 (1 - g t)) := by
  intro g S
  have hA_le_R (x : ℝ) (hx : x ∈ Icc s t) : A x ≤ R :=
    (hmono_A hx (right_mem_Icc.mpr hst) hx.2).trans hAR
  have hstep_bds (k m : ℕ) (hm : m ∈ Finset.range (2 ^ k)) :
      dyadicPtU s t k m ∈ Icc s t ∧ dyadicPtU s t k (m + 1) ∈ Icc s t ∧
      dyadicPtU s t k m ≤ dyadicPtU s t k (m + 1) ∧
      0 ≤ (f (dyadicPtU s t k (m + 1)) : ℝ) - (f (dyadicPtU s t k m) : ℝ) ∧
      0 ≤ A (dyadicPtU s t k (m + 1)) - A (dyadicPtU s t k m) ∧
      0 ≤ A' (dyadicPtU s t k (m + 1)) - A' (dyadicPtU s t k m) := by
    have hm1 : m + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    have h0 := dyadicPtU_mem_Icc hst k ((Nat.le_succ m).trans hm1)
    have h1 := dyadicPtU_mem_Icc hst k hm1; have hle := dyadicPtU_mono hst k m
    exact ⟨h0, h1, hle, sub_nonneg.mpr (Nat.cast_le.mpr (hmono_f h0 h1 hle)),
      sub_nonneg.mpr (hmono_A h0 h1 hle), sub_nonneg.mpr (hA'_mono h0 h1 hle)⟩
  have hsum_fA' (k : ℕ) : ∑ m ∈ Finset.range (2 ^ k),
      (((f (dyadicPtU s t k (m + 1)) : ℝ) - (f (dyadicPtU s t k m) : ℝ)) +
        (A' (dyadicPtU s t k (m + 1)) - A' (dyadicPtU s t k m))) =
      ((f t : ℝ) - (f s : ℝ)) + (A' t - A' s) := by
    rw [Finset.sum_add_distrib, dyadicPtU_sum_range_sub (fun x ↦ (f x : ℝ)) s t k,
      dyadicPtU_sum_range_sub A' s t k]
  constructor
  · intro k
    have hterm (m : ℕ) (hm : m ∈ Finset.range (2 ^ k)) :
        |(if f (dyadicPtU s t k m) = n then Real.exp (A (dyadicPtU s t k m)) else 0) *
          (((f (dyadicPtU s t k (m + 1)) : ℝ) - A' (dyadicPtU s t k (m + 1))) -
            ((f (dyadicPtU s t k m) : ℝ) - A' (dyadicPtU s t k m)))| ≤
        Real.exp R * (((f (dyadicPtU s t k (m + 1)) : ℝ) - (f (dyadicPtU s t k m) : ℝ)) +
          (A' (dyadicPtU s t k (m + 1)) - A' (dyadicPtU s t k m))) := by
      obtain ⟨h0, _, _, hdf, _, hdA'⟩ := hstep_bds k m hm; rw [abs_mul]
      have hfac : |if f (dyadicPtU s t k m) = n then Real.exp (A (dyadicPtU s t k m)) else 0| ≤
          Real.exp R := by
        split_ifs
        · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hA_le_R _ h0)
        · rw [abs_zero]; exact (Real.exp_pos R).le
      have habs : |((f (dyadicPtU s t k (m + 1)) : ℝ) - A' (dyadicPtU s t k (m + 1))) -
          ((f (dyadicPtU s t k m) : ℝ) - A' (dyadicPtU s t k m))| ≤
          ((f (dyadicPtU s t k (m + 1)) : ℝ) - (f (dyadicPtU s t k m) : ℝ)) +
            (A' (dyadicPtU s t k (m + 1)) - A' (dyadicPtU s t k m)) := by
        rw [show ((f (dyadicPtU s t k (m + 1)) : ℝ) - A' (dyadicPtU s t k (m + 1))) -
          ((f (dyadicPtU s t k m) : ℝ) - A' (dyadicPtU s t k m)) =
          ((f (dyadicPtU s t k (m + 1)) : ℝ) - (f (dyadicPtU s t k m) : ℝ)) -
            (A' (dyadicPtU s t k (m + 1)) - A' (dyadicPtU s t k m)) by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hdf, abs_of_nonneg hdA'])
      exact mul_le_mul hfac habs (abs_nonneg _) (Real.exp_pos R).le
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq
      (by rw [← Finset.mul_sum, hsum_fA' k])
  · obtain ⟨δf, hδf_pos, hδf⟩ := uniform_unit_jump_on_IccU hst hmono_f hrc_f hjump_f
    have huc_A := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont_A)
    have huc_A' := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hA'_cont)
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := Real.exp R * (2 * (A t - A s) + 1) + 1
    have hM_pos : 0 < M := by
      have := sub_nonneg.mpr (hmono_A (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
      positivity
    let η : ℝ := min 1 (ε / M); have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε hM_pos)
    obtain ⟨δA, hδA_pos, hδA⟩ := huc_A η hη_pos; obtain ⟨δA', hδA'_pos, hδA'⟩ := huc_A' η hη_pos
    have hstep_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (t - s)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (t - s)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hstep_zero)
      (min δf (min δA δA')) (lt_min hδf_pos (lt_min hδA_pos hδA'_pos))
    refine ⟨K, fun k hk ↦ ?_⟩
    have hv_step (m : ℕ) : dyadicPtU s t k (m + 1) - dyadicPtU s t k m =
        (2 : ℝ)⁻¹ ^ k * (t - s) := by dsimp [dyadicPtU]; push_cast; ring
    have hstep_lt : (2 : ℝ)⁻¹ ^ k * (t - s) < min δf (min δA δA') := by
      have hk0 := hK k hk
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst))] at hk0
    rw [Real.dist_eq, show 1 - g t = ∑ m ∈ Finset.range (2 ^ k),
        (-(g (dyadicPtU s t k (m + 1)) - g (dyadicPtU s t k m))) by
      rw [Finset.sum_neg_distrib, dyadicPtU_sum_range_sub g s t k]; simp [g, hfs, hAs],
      ← Finset.sum_sub_distrib]
    have hterm_bd (m : ℕ) (hm : m ∈ Finset.range (2 ^ k)) :
        |(if f (dyadicPtU s t k m) = n then Real.exp (A (dyadicPtU s t k m)) else 0) *
            (((f (dyadicPtU s t k (m + 1)) : ℝ) - A' (dyadicPtU s t k (m + 1))) -
              ((f (dyadicPtU s t k m) : ℝ) - A' (dyadicPtU s t k m))) -
          (-(g (dyadicPtU s t k (m + 1)) - g (dyadicPtU s t k m)))| ≤
        Real.exp R * (2 * η * (A (dyadicPtU s t k (m + 1)) - A (dyadicPtU s t k m)) +
          if f (dyadicPtU s t k m) = n ∧ f (dyadicPtU s t k (m + 1)) ≠ n then η else 0) := by
      obtain ⟨h0, h1, hle, _, hdA, hdA'⟩ := hstep_bds k m hm
      set xm := dyadicPtU s t k m; set xm1 := dyadicPtU s t k (m + 1)
      have hΔA_lt : A xm1 - A xm < η := by
        have hd : dist xm1 xm < δA := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle), hv_step m]
          exact hstep_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have := hδA xm1 h1 xm h0 hd; rwa [Real.dist_eq, abs_of_nonneg hdA] at this
      have hΔA'_lt : A' xm1 - A' xm < η := by
        have hd : dist xm1 xm < δA' := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle), hv_step m]
          exact hstep_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have := hδA' xm1 h1 xm h0 hd; rwa [Real.dist_eq, abs_of_nonneg hdA'] at this
      by_cases hfm : f xm = n
      · by_cases hfm1 : f xm1 = n
        · have hAeq : A' xm1 - A' xm = A xm1 - A xm := hA'_eq xm xm1 h0.1 hle h1.2 hfm hfm1
          have hsimp : (if f xm = n then Real.exp (A xm) else 0) *
              (((f xm1 : ℝ) - A' xm1) - ((f xm : ℝ) - A' xm)) - (-(g xm1 - g xm)) =
              Real.exp (A xm) * (Real.exp (A xm1 - A xm) - 1 - (A xm1 - A xm)) := by
            simp only [g, hfm, hfm1, ↓reduceIte]
            rw [show ((n : ℝ) - A' xm1) - ((n : ℝ) - A' xm) = -(A' xm1 - A' xm) by ring, hAeq,
              show Real.exp (A xm1) = Real.exp (A xm) * Real.exp (A xm1 - A xm) by
                rw [← Real.exp_add]; congr 1; ring]; ring
          rw [hsimp, abs_mul, abs_of_pos (Real.exp_pos _), ite_eq_right (by simp [hfm1]), add_zero]
          have h1e := real_exp_sub_one_sub_le hdA (hΔA_lt.le.trans (min_le_left _ _))
          have hsq : (A xm1 - A xm) ^ 2 ≤ η * (A xm1 - A xm) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hΔA_lt.le hdA
          have hinner : |Real.exp (A xm1 - A xm) - 1 - (A xm1 - A xm)| ≤
              2 * η * (A xm1 - A xm) := by linarith
          exact mul_le_mul (Real.exp_le_exp.mpr (hA_le_R xm h0)) hinner (abs_nonneg _)
            (Real.exp_pos R).le
        · have hdf_le1 : f xm1 - f xm ≤ 1 := hδf xm xm1 h0.1 hle h1.2
            ((hv_step m).trans_lt (hstep_lt.trans_le (min_le_left _ _)))
          have hdf_mono : f xm ≤ f xm1 := hmono_f h0 h1 hle
          have hfm1_eq : f xm1 = n + 1 := by omega
          have hsimp : (if f xm = n then Real.exp (A xm) else 0) *
              (((f xm1 : ℝ) - A' xm1) - ((f xm : ℝ) - A' xm)) - (-(g xm1 - g xm)) =
              -(Real.exp (A xm) * (A' xm1 - A' xm)) := by
            simp only [g, hfm, hfm1, ↓reduceIte]
            rw [hfm1_eq, Nat.cast_add, Nat.cast_one]; ring
          rw [hsimp, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hdA',
            ite_eq_left ⟨hfm, hfm1⟩]
          have hnn : 0 ≤ 2 * η * (A xm1 - A xm) := by positivity
          exact mul_le_mul (Real.exp_le_exp.mpr (hA_le_R xm h0)) (by linarith) hdA'
            (Real.exp_pos R).le
      · have hfm1 : f xm1 ≠ n := fun heq ↦ by
          have := hmono_f (left_mem_Icc.mpr hst) h0 h0.1; have := hmono_f h0 h1 hle; omega
        simp only [g, hfm, hfm1, ↓reduceIte, zero_mul, sub_self, neg_zero, abs_zero, false_and,
          add_zero]
        positivity
    have hjump_sum_le : (∑ m ∈ Finset.range (2 ^ k),
        if f (dyadicPtU s t k m) = n ∧ f (dyadicPtU s t k (m + 1)) ≠ n then η else 0) ≤ η := by
      let P : ℕ → Prop := fun m ↦ f (dyadicPtU s t k m) = n ∧ f (dyadicPtU s t k (m + 1)) ≠ n
      classical
      have hsub : ((Finset.range (2 ^ k)).filter P).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_range, P] at ha hb
        by_contra hne; rcases lt_or_gt_of_ne hne with hab | hba
        · have hle1 : dyadicPtU s t k (a + 1) ≤ dyadicPtU s t k b := by
            dsimp [dyadicPtU]; have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
            have : (0 : ℝ) ≤ t - s := sub_nonneg.mpr hst; gcongr
          have h0a := dyadicPtU_mem_Icc hst k (Nat.succ_le_of_lt ha.1)
          have h0b := dyadicPtU_mem_Icc hst k ((Nat.le_succ b).trans (Nat.succ_le_of_lt hb.1))
          have h1 : f s ≤ f (dyadicPtU s t k (a + 1)) := hmono_f (left_mem_Icc.mpr hst) h0a h0a.1
          have h2 : f (dyadicPtU s t k (a + 1)) ≤ f (dyadicPtU s t k b) := hmono_f h0a h0b hle1
          exact ha.2.2 (by omega)
        · have hle1 : dyadicPtU s t k (b + 1) ≤ dyadicPtU s t k a := by
            dsimp [dyadicPtU]; have : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
            have : (0 : ℝ) ≤ t - s := sub_nonneg.mpr hst; gcongr
          have h0b := dyadicPtU_mem_Icc hst k (Nat.succ_le_of_lt hb.1)
          have h0a := dyadicPtU_mem_Icc hst k ((Nat.le_succ a).trans (Nat.succ_le_of_lt ha.1))
          have h1 : f s ≤ f (dyadicPtU s t k (b + 1)) := hmono_f (left_mem_Icc.mpr hst) h0b h0b.1
          have h2 : f (dyadicPtU s t k (b + 1)) ≤ f (dyadicPtU s t k a) := hmono_f h0b h0a hle1
          exact hb.2.2 (by omega)
      calc ∑ m ∈ Finset.range (2 ^ k), (if P m then η else 0)
          = (((Finset.range (2 ^ k)).filter P).card : ℝ) * η := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hη_pos.le
        _ = η := one_mul η
    have hsum_le : |∑ m ∈ Finset.range (2 ^ k),
        ((if f (dyadicPtU s t k m) = n then Real.exp (A (dyadicPtU s t k m)) else 0) *
            (((f (dyadicPtU s t k (m + 1)) : ℝ) - A' (dyadicPtU s t k (m + 1))) -
              ((f (dyadicPtU s t k m) : ℝ) - A' (dyadicPtU s t k m))) -
          (-(g (dyadicPtU s t k (m + 1)) - g (dyadicPtU s t k m))))| ≤ (M - 1) * η := by
      calc _ ≤ ∑ m ∈ Finset.range (2 ^ k), Real.exp R *
            (2 * η * (A (dyadicPtU s t k (m + 1)) - A (dyadicPtU s t k m)) +
              if f (dyadicPtU s t k m) = n ∧ f (dyadicPtU s t k (m + 1)) ≠ n then η else 0) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
        _ = Real.exp R * (2 * η * (A t - A s) + ∑ m ∈ Finset.range (2 ^ k),
            if f (dyadicPtU s t k m) = n ∧ f (dyadicPtU s t k (m + 1)) ≠ n then η else 0) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              dyadicPtU_sum_range_sub A s t k]
        _ ≤ Real.exp R * (2 * η * (A t - A s) + η) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hjump_sum_le _) (Real.exp_pos R).le
        _ = (M - 1) * η := by dsimp [M]; ring
    exact hsum_le.trans_lt <| (mul_lt_mul_of_pos_right (by linarith) hη_pos).trans_le <|
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (mul_div_cancel₀ ε hM_pos.ne')

/-- **Conditional survival formula for orderly counting processes with history-determined stochastic
intensity.** On any filtered probability space `(Ω, m, ℱ, P)`, if `M` is an orderly counting
measure whose cumulative count `H t ω = (M ω).real (Ioc 0 t)` has `(ℱ, P)`-stochastic intensity
`lam`, and on the `n`-jump regime `(M ω).real (Ioc 0 s) = n = (M ω).real (Ioc 0 u)` the integrated
intensity `∫ v in Ioc s u, lam v ω` agrees with `∫ v in Ioc s u, Λ n v (countingJumpTime (M ω))`,
then for every `B ∈ ℱ s` contained in `{ω | (M ω).real (Ioc 0 s) = n}` on which the truncated first
`n` jump times `min (countingJumpTime (M ω) j) (ENNReal.ofReal s)` are `ℱ s`-measurable,
`P.real (B ∩ {ω | (M ω).real (Ioc 0 t) = n}) = ∫ ω in B, exp (-∫ u in Ioc s t, Λ n u (T ω)) ∂P`.
-/
theorem setIntegral_survival_of_history_intensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m}
    {M : Ω → Measure ℝ} {H lam : ℝ → Ω → ℝ}
    {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hord : IsOrderlyCountingMeasure M P)
    (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t))
    (hint : IsStochasticIntensity ℱ P H lam)
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    (hΛ_nn : ∀ n t v, 0 ≤ t → 0 ≤ Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hagree : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b →
      (M ω).real (Ioc 0 a) = n → (M ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M ω) j))
    {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {B : Set Ω} (hB : MeasurableSet[ℱ s] B)
    (hBn : B ⊆ {ω | (M ω).real (Ioc 0 s) = n})
    (hT_meas : Measurable[ℱ s]
      (fun ω (j : Fin n) ↦ min (countingJumpTime (M ω) j) (ENNReal.ofReal s))) :
    P.real (B ∩ {ω | (M ω).real (Ioc 0 t) = n}) =
      ∫ ω in B, Real.exp (-(∫ u in Ioc s t, Λ n u (fun j ↦ countingJumpTime (M ω) j))) ∂P := by
  let T : Ω → Fin n → ℝ≥0∞ := fun ω j ↦ min (countingJumpTime (M ω) j) (ENNReal.ofReal s)
  have hT_eq_on_B : ∀ᵐ ω ∂P, ω ∈ B → T ω = fun j : Fin n ↦ countingJumpTime (M ω) j := by
    filter_upwards [hord] with ω hωord hωB
    funext j
    have hle : countingJumpTime (M ω) j ≤ ENNReal.ofReal s := by
      rw [countingJumpTime_le_ofReal_iff_measureReal hωord.2.2 j hs, hBn hωB]
      exact_mod_cast j.isLt
    exact min_eq_left hle
  let A (x : ℝ) (ω : Ω) : ℝ := ∫ u in Ioc s x, Λ n u (T ω)
  let A' (x : ℝ) (ω : Ω) : ℝ := integratedIntensity lam x ω
  let Mproc (x : ℝ) (ω : Ω) : ℝ := compensatedCount H lam x ω
  have hM_mart : Martingale Mproc ℱ P := hint.martingale_compensatedCount
  have hA_meas (x : ℝ) : Measurable[ℱ s] (A x) := by
    have hjoint : Measurable (fun p : (Fin n → ℝ≥0∞) × ℝ ↦ Λ n p.2 p.1) :=
      (hΛ_meas n).comp measurable_swap
    have hsm : StronglyMeasurable (fun v : Fin n → ℝ≥0∞ ↦ ∫ u in Ioc s x, Λ n u v) :=
      hjoint.stronglyMeasurable.integral_prod_right
    exact hsm.measurable.comp hT_meas
  have hA_nn (x : ℝ) (ω : Ω) : 0 ≤ A x ω :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hΛ_nn n u (T ω) (hs.trans hu.1.le)
  have hA_mono (ω : Ω) : MonotoneOn (fun x ↦ A x ω) (Icc s t) := by
    intro a ha b hb hab
    have hsplit : A b ω = A a ω + ∫ u in Ioc a b, Λ n u (T ω) := by
      have hloc := (hΛ_loc n (T ω) b (hs.trans hb.1)).mono_set (Ioc_subset_Ioc_left hs)
      dsimp only [A]
      rw [← Ioc_union_Ioc_eq_Ioc ha.1 hab, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hloc.mono_set (Ioc_subset_Ioc_right hab))
        (hloc.mono_set (Ioc_subset_Ioc_left ha.1))]
    have hnn : 0 ≤ ∫ u in Ioc a b, Λ n u (T ω) :=
      setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        hΛ_nn n u (T ω) ((hs.trans ha.1).trans hu.1.le)
    linarith
  have hA_cont (ω : Ω) : ContinuousOn (fun x ↦ A x ω) (Icc s t) := by
    have hloc := hΛ_loc n (T ω) t (hs.trans hst)
    have hc : ContinuousOn (fun x ↦ ∫ u in Ioc 0 x, Λ n u (T ω)) (Icc 0 t) :=
      intervalIntegral.continuousOn_primitive
        (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hloc)
    have hsub (x : ℝ) (hx : x ∈ Icc s t) : A x ω =
        (∫ u in Ioc 0 x, Λ n u (T ω)) - (∫ u in Ioc 0 s, Λ n u (T ω)) := by
      dsimp only [A]
      rw [← Ioc_union_Ioc_eq_Ioc hs hx.1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hloc.mono_set (Ioc_subset_Ioc_right hst))
        (hloc.mono_set (Ioc_subset_Ioc_left hs |>.trans (Ioc_subset_Ioc_right hx.2))),
        add_sub_cancel_left]
    exact ((hc.mono (Icc_subset_Icc_left hs)).sub continuousOn_const).congr hsub
  have hA'_mono (ω : Ω) : MonotoneOn (fun x ↦ A' x ω) (Icc s t) := by
    intro a ha b hb hab
    have hsub := integratedIntensity_sub_eq_setIntegral_Ioc (hs.trans ha.1) hab
      (hint.integrableOn_Ioc (hs.trans hb.1) ω)
    have hnn : 0 ≤ ∫ u in Ioc a b, lam u ω := setIntegral_nonneg measurableSet_Ioc
      fun u hu ↦ hint.nonneg ((hs.trans ha.1).trans hu.1.le) ω
    dsimp only [A']; linarith
  have hA'_cont (ω : Ω) : ContinuousOn (fun x ↦ A' x ω) (Icc s t) :=
    (intervalIntegral.continuousOn_primitive
      (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hint.integrableOn_Ioc (hs.trans hst) ω)
      ).mono (Icc_subset_Icc_left hs)
  have hH_meas (x : ℝ) : Measurable[ℱ x] (H x) := (hint.stronglyAdapted_process x).measurable
  have hstep_R (R : ℝ) (C : Set Ω) (hC : MeasurableSet[ℱ s] C)
      (hCB : C ⊆ B) (hCR : C ⊆ {ω | A t ω ≤ R}) :
      ∫ ω in C, (if H t ω = n then Real.exp (A t ω) else 0) ∂P = P.real C := by
    let S (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range (2 ^ k),
      (if H (dyadicPtU s t k j) ω = n then Real.exp (A (dyadicPtU s t k j) ω) else 0) *
        (Mproc (dyadicPtU s t k (j + 1)) ω - Mproc (dyadicPtU s t k j) ω)
    have hfactor_sm (k : ℕ) {j : ℕ} (hj0 : j ≤ 2 ^ k) :
        StronglyMeasurable[ℱ (dyadicPtU s t k j)]
          (C.indicator fun ω' ↦ if H (dyadicPtU s t k j) ω' = n then
            Real.exp (A (dyadicPtU s t k j) ω') else 0) := by
      have hvs : s ≤ dyadicPtU s t k j := (dyadicPtU_mem_Icc hst k hj0).1
      have hset : MeasurableSet[ℱ (dyadicPtU s t k j)] {ω' | H (dyadicPtU s t k j) ω' = n} :=
        measurableSet_eq_fun (hH_meas _) (@measurable_const ℝ Ω _ (ℱ _) _)
      have hexp : Measurable[ℱ (dyadicPtU s t k j)]
          (fun ω' ↦ Real.exp (A (dyadicPtU s t k j) ω')) :=
        Real.continuous_exp.measurable.comp ((hA_meas _).mono (ℱ.mono hvs) le_rfl)
      exact ((hexp.ite hset (@measurable_const ℝ Ω _ (ℱ _) _)).indicator
        (ℱ.mono hvs C hC)).stronglyMeasurable
    have hfactor_bound (k : ℕ) {j : ℕ} (hj0 : j ≤ 2 ^ k) (ω : Ω) :
        |C.indicator (fun ω' ↦ if H (dyadicPtU s t k j) ω' = n then
          Real.exp (A (dyadicPtU s t k j) ω') else 0) ω| ≤ Real.exp R := by
      by_cases hω : ω ∈ C
      · rw [Set.indicator_of_mem hω]; split_ifs
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((hA_mono ω (dyadicPtU_mem_Icc hst k hj0)
            (right_mem_Icc.mpr hst) (dyadicPtU_mem_Icc hst k hj0).2).trans (hCR hω))
        · rw [abs_zero]; exact (Real.exp_pos R).le
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos R).le
    have h_term_int (k : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ k)) : Integrable (fun ω ↦
        C.indicator (fun ω' ↦ if H (dyadicPtU s t k j) ω' = n then
          Real.exp (A (dyadicPtU s t k j) ω') else 0) ω *
        (Mproc (dyadicPtU s t k (j + 1)) ω - Mproc (dyadicPtU s t k j) ω)) P := by
      have hj0 : j ≤ 2 ^ k := (Nat.le_succ j).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      exact ((hM_mart.integrable _).sub (hM_mart.integrable _)).bdd_mul (c := Real.exp R)
        ((hfactor_sm k hj0).mono (ℱ.le _)).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hfactor_bound k hj0 ω)
    have hC_eq (k : ℕ) : C.indicator (S k) = fun ω ↦ ∑ j ∈ Finset.range (2 ^ k),
        C.indicator (fun ω' ↦ if H (dyadicPtU s t k j) ω' = n then
          Real.exp (A (dyadicPtU s t k j) ω') else 0) ω *
        (Mproc (dyadicPtU s t k (j + 1)) ω - Mproc (dyadicPtU s t k j) ω) := by
      ext ω; by_cases hω : ω ∈ C <;> simp [S, hω]
    have hSk_meas (k : ℕ) : Measurable[m] (S k) := Finset.measurable_sum _ fun j _ ↦ by
      have hset : MeasurableSet {ω' | H (dyadicPtU s t k j) ω' = n} :=
        measurableSet_eq_fun ((hH_meas _).mono (ℱ.le _) le_rfl) measurable_const
      have hexp : Measurable (fun ω' ↦ Real.exp (A (dyadicPtU s t k j) ω')) :=
        Real.continuous_exp.measurable.comp ((hA_meas _).mono (ℱ.le s) le_rfl)
      exact (hexp.ite hset measurable_const).mul
        (((hM_mart.stronglyMeasurable _).mono (ℱ.le _)).measurable.sub
          ((hM_mart.stronglyMeasurable _).mono (ℱ.le _)).measurable)
    have hSk_int_zero (k : ℕ) : ∫ ω in C, S k ω ∂P = 0 := by
      rw [← integral_indicator (ℱ.le s C hC), hC_eq k,
        integral_finsetSum _ fun j hj ↦ h_term_int k hj]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≤ 2 ^ k := (Nat.le_succ j).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      let xj := dyadicPtU s t k j
      have hD_cond : P[Mproc (dyadicPtU s t k (j + 1)) - Mproc xj | ℱ xj] =ᵐ[P] 0 := by
        have hself := condExp_of_stronglyMeasurable (ℱ.le _) (hM_mart.stronglyMeasurable xj)
          (hM_mart.integrable xj)
        filter_upwards [condExp_sub (hM_mart.integrable (dyadicPtU s t k (j + 1)))
          (hM_mart.integrable xj) (ℱ xj), hM_mart.condExp_ae_eq (dyadicPtU_mono hst k j)]
          with ω h1 h2
        rw [h1, Pi.sub_apply, h2, hself, sub_self, Pi.zero_apply]
      exact integral_mul_eq_zero_of_condExp_eq_zero (ℱ.le xj) (hfactor_sm k hj0)
        (hfactor_bound k hj0) ((hM_mart.integrable _).sub (hM_mart.integrable _)) hD_cond
    have hH_dyadic : ∀ᵐ ω ∂P, (∀ k m, m ≤ 2 ^ k →
        H (dyadicPtU s t k m) ω = (M ω).real (Ioc 0 (dyadicPtU s t k m))) ∧
        H s ω = (M ω).real (Ioc 0 s) ∧ H t ω = (M ω).real (Ioc 0 t) := by
      have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ m : ℕ, m ≤ 2 ^ k →
          H (dyadicPtU s t k m) ω = (M ω).real (Ioc 0 (dyadicPtU s t k m)) := by
        rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro m
        by_cases hm : m ≤ 2 ^ k
        · filter_upwards [hH (dyadicPtU s t k m) (hs.trans (dyadicPtU_mem_Icc hst k hm).1)]
            with ω hω _; exact hω
        · exact ae_of_all P fun _ h ↦ (hm h).elim
      filter_upwards [hall, hH s hs, hH t (hs.trans hst)] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    let bound (ω : Ω) : ℝ := Real.exp R * (|H t ω - H s ω| + |A' t ω - A' s ω|)
    have hbound_int : Integrable bound P :=
      (((hint.integrable_sub s t).norm).add
        (((hint.integrable_integratedIntensity t).sub
          (hint.integrable_integratedIntensity s)).norm)).const_mul _
    have hpath_conv : ∀ᵐ ω ∂(P.restrict C), (∀ k, ‖S k ω‖ ≤ bound ω) ∧
        Tendsto (fun k ↦ S k ω) atTop
          (𝓝 (1 - if H t ω = n then Real.exp (A t ω) else 0)) := by
      filter_upwards [ae_restrict_mem (ℱ.le s C hC), ae_restrict_of_ae hord,
        ae_restrict_of_ae hH_dyadic, ae_restrict_of_ae (hagree n),
        ae_restrict_of_ae hT_eq_on_B] with ω hωC hωord hωH hωag hωT
      obtain ⟨hcast, hmono_f, hrc_f, hjump_f⟩ :=
        orderly_count_path_properties hωord.1 hωord.2.1 hωord.2.2
      let f (x : ℝ) : ℕ := ⌊(M ω).real (Ioc 0 x)⌋₊
      have hfs : f s = n := by
        have h1 := hcast s hs; rw [hBn (hCB hωC)] at h1; exact_mod_cast h1
      have hA'_eq : ∀ a b, s ≤ a → a ≤ b → b ≤ t → f a = n → f b = n →
          A' b ω - A' a ω = A b ω - A a ω := by
        intro a b ha hab _ hfa hfb
        have hma : (M ω).real (Ioc 0 a) = n := by
          rw [← hcast a (hs.trans ha)]; exact congrArg Nat.cast hfa
        have hmb : (M ω).real (Ioc 0 b) = n := by
          rw [← hcast b (hs.trans (ha.trans hab))]; exact congrArg Nat.cast hfb
        have h1 : A' b ω - A' a ω = ∫ u in Ioc a b, lam u ω :=
          integratedIntensity_sub_eq_setIntegral_Ioc (hs.trans ha) hab
            (hint.integrableOn_Ioc (hs.trans (ha.trans hab)) ω)
        have h2 : A b ω - A a ω = ∫ u in Ioc a b, Λ n u (T ω) := by
          have hloc :=
            (hΛ_loc n (T ω) b (hs.trans (ha.trans hab))).mono_set (Ioc_subset_Ioc_left hs)
          dsimp only [A]
          rw [← Ioc_union_Ioc_eq_Ioc ha hab, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
            measurableSet_Ioc (hloc.mono_set (Ioc_subset_Ioc_right hab))
            (hloc.mono_set (Ioc_subset_Ioc_left ha)), add_sub_cancel_left]
        rw [h1, h2, hωT (hCB hωC)]; exact hωag a b (hs.trans ha) hab hma hmb
      have hdyad := dyadic_survival_pathwise hst hfs
        (hmono_f.mono fun x hx ↦ hs.trans hx.1) (fun x hx ↦ hrc_f x (hs.trans hx.1))
        (fun x hx ↦ by
          rcases eq_or_lt_of_le hx.1 with rfl | hsx
          · exact ⟨1, zero_lt_one, fun y hy _ hys ↦ absurd hy.1 hys.not_ge⟩
          · obtain ⟨ρ, hp, hρ⟩ := hjump_f x (hs.trans_lt hsx)
            exact ⟨ρ, hp, fun y _ hy1 hy2 ↦ hρ y hy1 hy2⟩)
        (hA_mono ω) (hA_cont ω) (by simp [A]) (hCR hωC) (hA'_mono ω) hA'_eq (hA'_cont ω)
      have hSk_eq (k : ℕ) : S k ω = ∑ j ∈ Finset.range (2 ^ k),
          (if f (dyadicPtU s t k j) = n then Real.exp (A (dyadicPtU s t k j) ω) else 0) *
            (((f (dyadicPtU s t k (j + 1)) : ℝ) - A' (dyadicPtU s t k (j + 1)) ω) -
              ((f (dyadicPtU s t k j) : ℝ) - A' (dyadicPtU s t k j) ω)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hj0 : j ≤ 2 ^ k := (Nat.le_succ j).trans hj1
        have hH0 : H (dyadicPtU s t k j) ω = (f (dyadicPtU s t k j) : ℝ) :=
          (hωH.1 k j hj0).trans (hcast _ (hs.trans (dyadicPtU_mem_Icc hst k hj0).1)).symm
        have hH1 : H (dyadicPtU s t k (j + 1)) ω = (f (dyadicPtU s t k (j + 1)) : ℝ) :=
          (hωH.1 k (j + 1) hj1).trans (hcast _ (hs.trans (dyadicPtU_mem_Icc hst k hj1).1)).symm
        simp only [Mproc, compensatedCount_apply, A', hH0, hH1, Nat.cast_inj]
      have hHt_iff : H t ω = n ↔ f t = n := by
        rw [hωH.2.2, ← hcast t (hs.trans hst)]; exact Nat.cast_inj
      have hdf_eq : (f t : ℝ) - (f s : ℝ) = H t ω - H s ω := by
        rw [hcast t (hs.trans hst), hcast s hs, hωH.2.1, hωH.2.2]
      have hdf_nn : 0 ≤ H t ω - H s ω := by
        rw [← hdf_eq]; exact sub_nonneg.mpr (Nat.cast_le.mpr (hmono_f hs (hs.trans hst) hst))
      have hdA'_nn : 0 ≤ A' t ω - A' s ω :=
        sub_nonneg.mpr (hA'_mono ω (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
      refine ⟨fun k ↦ ?_, ?_⟩
      · rw [Real.norm_eq_abs, hSk_eq k]
        exact (hdyad.1 k).trans_eq (by
          simp [bound, hdf_eq, abs_of_nonneg hdf_nn, abs_of_nonneg hdA'_nn])
      · simpa only [← hSk_eq, hHt_iff] using hdyad.2
    have hlim_int := tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (hSk_meas k).aestronglyMeasurable) hbound_int.integrableOn
      (fun k ↦ hpath_conv.mono fun _ hω ↦ hω.1 k) (hpath_conv.mono fun _ hω ↦ hω.2)
    have hlim_zero : ∫ ω in C, (1 - if H t ω = n then Real.exp (A t ω) else 0) ∂P = 0 :=
      tendsto_nhds_unique hlim_int (by simpa only [hSk_int_zero] using tendsto_const_nhds)
    have hint_g : IntegrableOn (fun ω ↦ if H t ω = n then Real.exp (A t ω) else 0) C P := by
      have hmeas_g : Measurable (fun ω ↦ if H t ω = n then Real.exp (A t ω) else 0) :=
        (Real.continuous_exp.measurable.comp ((hA_meas t).mono (ℱ.le s) le_rfl)).ite
          (measurableSet_eq_fun ((hH_meas t).mono (ℱ.le t) le_rfl) measurable_const)
          measurable_const
      refine (integrableOn_const (C := Real.exp R) (measure_lt_top P C).ne).mono'
        hmeas_g.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (ℱ.le s C hC)] with ω hω
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hCR hω)
      · rw [abs_zero]; exact (Real.exp_pos R).le
    rw [integral_sub (integrableOn_const (measure_lt_top P C).ne) hint_g,
      setIntegral_const, smul_eq_mul, mul_one, sub_eq_zero] at hlim_zero
    exact hlim_zero.symm
  have hsurv_R (R : ℝ) :
      P.real ((B ∩ {ω | A t ω ≤ R}) ∩ {ω | H t ω = n}) =
      ∫ ω in B ∩ {ω | A t ω ≤ R}, Real.exp (-A t ω) ∂P := by
    let BR : Set Ω := B ∩ {ω | A t ω ≤ R}
    have hBR_meas : MeasurableSet[ℱ s] BR :=
      hB.inter (measurableSet_le (hA_meas t) (@measurable_const ℝ Ω _ (ℱ s) _))
    let gR : Ω → ℝ := BR.indicator fun ω ↦ if H t ω = n then Real.exp (A t ω) else 0
    let fR : Ω → ℝ := BR.indicator fun _ ↦ (1 : ℝ)
    have hgR_meas : Measurable[m] gR :=
      ((Real.continuous_exp.measurable.comp ((hA_meas t).mono (ℱ.le s) le_rfl)).ite
        (measurableSet_eq_fun ((hH_meas t).mono (ℱ.le t) le_rfl) measurable_const)
        measurable_const).indicator (ℱ.le s BR hBR_meas)
    have hgR_bd (ω : Ω) : ‖gR ω‖ ≤ Real.exp R := by
      rw [Real.norm_eq_abs]; dsimp only [gR]; by_cases hω : ω ∈ BR
      · rw [Set.indicator_of_mem hω]; split_ifs
        · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hω.2
        · rw [abs_zero]; exact (Real.exp_pos R).le
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos R).le
    have hgR_int : Integrable gR P :=
      (integrable_const (Real.exp R)).mono' hgR_meas.aestronglyMeasurable (ae_of_all P hgR_bd)
    have hfR_sm : StronglyMeasurable[ℱ s] fR :=
      ((@measurable_const ℝ Ω _ (ℱ s) _).indicator hBR_meas).stronglyMeasurable
    have hcond : P[gR | ℱ s] =ᵐ[P] fR := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hgR_int
        (fun C _ _ ↦ ((integrable_const (1 : ℝ)).indicator (ℱ.le s BR hBR_meas)).integrableOn)
        (fun C hC _ ↦ ?_) hfR_sm.aestronglyMeasurable).symm
      have hCBR : MeasurableSet[ℱ s] (C ∩ BR) := hC.inter hBR_meas
      have h1 : ∫ ω in C, fR ω ∂P = P.real (C ∩ BR) := by
        dsimp only [fR]
        rw [setIntegral_indicator (ℱ.le s BR hBR_meas), setIntegral_const, smul_eq_mul, mul_one,
          Set.inter_comm]
      have h2 : ∫ ω in C, gR ω ∂P =
          ∫ ω in C ∩ BR, (if H t ω = n then Real.exp (A t ω) else 0) ∂P := by
        dsimp only [gR]; rw [setIntegral_indicator (ℱ.le s BR hBR_meas), Set.inter_comm]
      change ∫ ω in C, fR ω ∂P = ∫ ω in C, gR ω ∂P; rw [h1, h2]
      exact (hstep_R R (C ∩ BR) hCBR (inter_subset_right.trans inter_subset_left)
        (inter_subset_right.trans inter_subset_right)).symm
    let W : Ω → ℝ := fun ω ↦ Real.exp (-A t ω)
    have hW_sm : StronglyMeasurable[ℱ s] W :=
      (Real.continuous_exp.measurable.comp (hA_meas t).neg).stronglyMeasurable
    have hW_bd (ω : Ω) : |W ω| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hA_nn t ω))
    have hWgR_int : Integrable (W * gR) P :=
      hgR_int.bdd_mul (c := 1) (hW_sm.mono (ℱ.le s)).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bd ω)
    have hcond_mul : P[W * gR | ℱ s] =ᵐ[P] fun ω ↦ W ω * fR ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hW_sm hWgR_int hgR_int, hcond]
        with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    have hint_eq : ∫ ω, W ω * gR ω ∂P = ∫ ω, W ω * fR ω ∂P := by
      have := integral_congr_ae hcond_mul; rwa [integral_condExp (ℱ.le s)] at this
    have hLHS : ∫ ω, W ω * gR ω ∂P = P.real (BR ∩ {ω | H t ω = n}) := by
      have heq : (fun ω ↦ W ω * gR ω) = (BR ∩ {ω | H t ω = n}).indicator fun _ ↦ (1 : ℝ) := by
        ext ω; by_cases h1 : ω ∈ BR <;> by_cases h2 : H t ω = n
        · simp [W, gR, h1, h2, ← Real.exp_add]
        · simp [W, gR, h1, h2]
        · simp [W, gR, h1, h2]
        · simp [W, gR, h1, h2]
      rw [heq, integral_indicator ((ℱ.le s BR hBR_meas).inter
        (measurableSet_eq_fun ((hH_meas t).mono (ℱ.le t) le_rfl) measurable_const)),
        setIntegral_const, smul_eq_mul, mul_one]
    have hRHS : ∫ ω, W ω * fR ω ∂P = ∫ ω in BR, Real.exp (-A t ω) ∂P := by
      have heq : (fun ω ↦ W ω * fR ω) = BR.indicator (fun ω ↦ Real.exp (-A t ω)) := by
        ext ω; by_cases h1 : ω ∈ BR <;> simp [W, fR, h1]
      rw [heq, integral_indicator (ℱ.le s BR hBR_meas)]
    rw [← hLHS, ← hRHS, hint_eq]
  have hLHS_lim : Tendsto (fun k : ℕ ↦ P.real ((B ∩ {ω | A t ω ≤ (k : ℝ)}) ∩ {ω | H t ω = n}))
      atTop (𝓝 (P.real (B ∩ {ω | H t ω = n}))) := by
    let E (k : ℕ) : Set Ω := (B ∩ {ω | A t ω ≤ (k : ℝ)}) ∩ {ω | H t ω = n}
    have hmono : Monotone E := fun a b hab ↦ inter_subset_inter_left _
      (inter_subset_inter_right _ fun ω (hω : A t ω ≤ (a : ℝ)) ↦ hω.trans (Nat.cast_le.mpr hab))
    have hunion : ⋃ k : ℕ, E k = B ∩ {ω | H t ω = n} := by
      ext ω; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, E]
      exact ⟨fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ let ⟨k, hk⟩ := exists_nat_ge (A t ω); ⟨k, ⟨h1, hk⟩, h2⟩⟩
    have htend : Tendsto (fun k ↦ P (E k)) atTop (𝓝 (P (B ∩ {ω | H t ω = n}))) := by
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    exact ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp htend)
  have hRHS_lim : Tendsto (fun k : ℕ ↦ ∫ ω in B ∩ {ω | A t ω ≤ (k : ℝ)}, Real.exp (-A t ω) ∂P)
      atTop (𝓝 (∫ ω in B, Real.exp (-A t ω) ∂P)) := by
    have hrewrite (k : ℕ) :
        ∫ ω in B ∩ {ω | A t ω ≤ (k : ℝ)}, Real.exp (-A t ω) ∂P =
        ∫ ω in B, ({ω | A t ω ≤ (k : ℝ)}).indicator (fun ω ↦ Real.exp (-A t ω)) ω ∂P := by
      rw [setIntegral_indicator (measurableSet_le ((hA_meas t).mono (ℱ.le s) le_rfl)
        measurable_const), Set.inter_comm]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((Real.continuous_exp.measurable.comp
        ((hA_meas t).mono (ℱ.le s) le_rfl).neg).indicator
        (measurableSet_le ((hA_meas t).mono (ℱ.le s) le_rfl)
          measurable_const)).aestronglyMeasurable)
      (integrableOn_const (measure_lt_top P B).ne)
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_eq_abs]; by_cases hω : A t ω ≤ (k : ℝ)
      · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hA_nn t ω))
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact zero_le_one
    · obtain ⟨N, hN⟩ := exists_nat_ge (A t ω)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦
        Set.indicator_of_mem (hN.trans (Nat.cast_le.mpr hk)) _
  have hH_eq_M : P.real (B ∩ {ω | (M ω).real (Ioc 0 t) = n}) =
      P.real (B ∩ {ω | H t ω = n}) := by
    refine measureReal_congr ?_; filter_upwards [hH t (hs.trans hst)] with ω hω
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hω.trans h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hω.symm.trans h2⟩⟩
  have hRHS_congr : ∫ ω in B, Real.exp (-A t ω) ∂P =
      ∫ ω in B, Real.exp (-(∫ u in Ioc s t, Λ n u (fun j ↦ countingJumpTime (M ω) j))) ∂P := by
    refine setIntegral_congr_ae (ℱ.le s B hB) ?_
    filter_upwards [hT_eq_on_B] with ω hω hωB
    dsimp only [A]; rw [hω hωB]
  rw [hH_eq_M, ← hRHS_congr]
  exact tendsto_nhds_unique hLHS_lim (by simpa only [hsurv_R] using hRHS_lim)

end ConditionalSurvival

end ProbabilityTheory
