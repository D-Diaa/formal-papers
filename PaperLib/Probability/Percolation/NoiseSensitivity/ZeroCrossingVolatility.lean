module

public import PaperLib.Probability.Percolation.NoiseSensitivity.Volatility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Zero-Crossing Characterization of Volatility

Jonasson--Steif zero-crossing equivalence for asymptotic volatility under the stationary
continuous-time hypercube random walk: over finite coordinate sets, a sequence
$f_n : \{-1, 1\}^{\iota_n} \to \alpha$ is volatile if and only if
$\lim_{n \to \infty} \mathbb{P}[C(f_n) = 0] = 0$.

## Main declarations

* `PaperLib.ProbabilityTheory.isVolatileSeq_iff_tendsto_walkCrossingCount_eq_zero`

## References

* I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications
  to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, DOI `10.1007/bf02698830`.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Cambridge
  University Press, 2014, DOI `10.1017/cbo9781139924160`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Auxiliary path-crossing, shift, and time-reversal lemmas -/

section WalkHelpers

private noncomputable def intervalCrossingCount {ι α : Type*} (f : (ι → Spin) → α)
    (a b : ℝ≥0) (w : HypercubeWalkSample ι) : ℕ :=
  pathChangeCount (fun t ↦ f (spinHypercubeWalk w t)) a b

private def GoodWalkEvent (ι : Type*) : Set (HypercubeWalkSample ι) :=
  {w | ∀ i : ι, (w.2 i).IsIntegerValued ∧ ∀ n : ℕ, (w.2 i) (Ioc 0 (n : ℝ≥0)) < ∞}

private lemma map_eval_snd_walk {ι : Type*} (i : ι) :
    (hypercubeWalkMeasure ι).map (fun w : HypercubeWalkSample ι ↦ w.2 i) =
      rateOnePoissonMeasure := by
  have hcomp : (fun w : HypercubeWalkSample ι ↦ w.2 i) =
      (fun η : ι → EdgeClockSpace ↦ η i) ∘ Prod.snd := rfl
  rw [hypercubeWalkMeasure_def, hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma goodWalkEvent_ae {ι : Type*} [Finite ι] :
    ∀ᵐ w ∂hypercubeWalkMeasure ι, w ∈ GoodWalkEvent ι := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  change ∀ᵐ w ∂hypercubeWalkMeasure ι,
    ∀ i : ι, (w.2 i).IsIntegerValued ∧ ∀ n : ℕ, (w.2 i) (Ioc 0 (n : ℝ≥0)) < ∞
  rw [ae_all_iff]; intro i
  have hm : Measurable (fun w : HypercubeWalkSample ι ↦ w.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hint := isPoissonRandomMeasure_rateOnePoissonMeasure.ae_isIntegerValued
  have hfin : ∀ᵐ η ∂rateOnePoissonMeasure, ∀ n : ℕ, η (Ioc 0 (n : ℝ≥0)) < ∞ :=
    ae_all_iff.mpr fun n ↦ isPoissonRandomMeasure_rateOnePoissonMeasure.ae_lt_top
      measurableSet_Ioc measure_Ioc_lt_top
  have hae := hint.and hfin
  rw [← map_eval_snd_walk i] at hae
  exact ae_of_ae_map hm.aemeasurable hae

private lemma goodWalk_measure_Ioc_eq_natCast {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (i : ι) (a b : ℝ≥0) :
    (w.2 i) (Ioc a b) = (⌊((w.2 i) (Ioc a b)).toNNReal⌋₊ : ℝ≥0∞) := by
  have hfin : (w.2 i) (Ioc a b) < ∞ :=
    (measure_mono ((Ioc_subset_Ioc_left (zero_le)).trans
      (Ioc_subset_Ioc_right (Nat.le_ceil b)))).trans_lt ((hw i).2 ⌈b⌉₊)
  obtain ⟨k, hk⟩ := (hw i).1.exists_eq_natCast measurableSet_Ioc hfin
  simp [hk]

private lemma goodWalk_edgeClockCount_add {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (i : ι) {a b : ℝ≥0} (hab : a ≤ b) :
    edgeClockCount (w.2 i) b = edgeClockCount (w.2 i) a + ⌊((w.2 i) (Ioc a b)).toNNReal⌋₊ := by
  have hunion : (w.2 i) (Ioc 0 b) = (w.2 i) (Ioc 0 a) + (w.2 i) (Ioc a b) := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hab,
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  rw [goodWalk_measure_Ioc_eq_natCast hw i 0 b,
    goodWalk_measure_Ioc_eq_natCast hw i 0 a,
    goodWalk_measure_Ioc_eq_natCast hw i a b, ← Nat.cast_add] at hunion
  rw [edgeClockCount_def, edgeClockCount_def]
  exact Nat.cast_injective (R := ℝ≥0∞) hunion

private lemma goodWalk_monotone_edgeClockCount {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (i : ι) : Monotone (edgeClockCount (w.2 i)) := by
  intro a b hab; rw [goodWalk_edgeClockCount_add hw i hab]; exact Nat.le_add_right _ _

private lemma bddAbove_alternation_of_monotone_clock {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) (w : HypercubeWalkSample ι) {a b : ℝ≥0}
    (hmono : ∀ i : ι, MonotoneOn (edgeClockCount (w.2 i)) (Icc a b)) :
    BddAbove {r : ℕ | ∃ t, IsPathAlternation (fun s ↦ f (spinHypercubeWalk w s)) a b r t} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨∑ i : ι, edgeClockCount (w.2 i) b, ?_⟩
  simp only [isPathAlternation_def]
  rintro r ⟨t, ha, hb, ht_mono, hadj⟩
  have hmem_Icc : ∀ k : Fin (r + 1), t k ∈ Icc a b := fun k ↦
    ⟨ha.trans (ht_mono.monotone (Fin.zero_le k)), (ht_mono.monotone (Fin.le_last k)).trans hb⟩
  have hstep : ∀ j : Fin r,
      (∑ i : ι, edgeClockCount (w.2 i) (t j.castSucc)) + 1 ≤
        ∑ i : ι, edgeClockCount (w.2 i) (t j.succ) := by
    intro j
    have hne : ∃ i : ι, edgeClockCount (w.2 i) (t j.castSucc) ≠
        edgeClockCount (w.2 i) (t j.succ) := by
      by_contra hall; push Not at hall
      apply hadj j; congr 1; ext i; simp [spinHypercubeWalk_apply, hall i]
    obtain ⟨i₀, hi₀⟩ := hne
    have hle_all : ∀ i ∈ (Finset.univ : Finset ι),
        edgeClockCount (w.2 i) (t j.castSucc) ≤ edgeClockCount (w.2 i) (t j.succ) := fun i _ ↦
      hmono i (hmem_Icc j.castSucc) (hmem_Icc j.succ)
        (ht_mono (Fin.castSucc_lt_succ (i := j))).le
    exact Nat.succ_le_of_lt (Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ _,
      lt_of_le_of_ne (hle_all i₀ (Finset.mem_univ _)) hi₀⟩)
  have htele : ∀ k : ℕ, (hk : k ≤ r) →
      (∑ i : ι, edgeClockCount (w.2 i) (t 0)) + k ≤
        ∑ i : ι, edgeClockCount (w.2 i) (t ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < r := Nat.lt_of_succ_le hk
      calc (∑ i : ι, edgeClockCount (w.2 i) (t 0)) + (k + 1)
          = ((∑ i : ι, edgeClockCount (w.2 i) (t 0)) + k) + 1 := by omega
        _ ≤ (∑ i : ι, edgeClockCount (w.2 i) (t ⟨k, Nat.lt_succ_of_le hk'.le⟩)) + 1 :=
            Nat.add_le_add_right (ih hk'.le) 1
        _ ≤ ∑ i : ι, edgeClockCount (w.2 i) (t ⟨k + 1, Nat.lt_succ_of_le hk⟩) := hstep ⟨k, hk'⟩
  have hsum_b : (∑ i : ι, edgeClockCount (w.2 i) (t (Fin.last r))) ≤
      ∑ i : ι, edgeClockCount (w.2 i) b :=
    Finset.sum_le_sum fun i _ ↦ hmono i (hmem_Icc (Fin.last r))
      ⟨ha.trans ((ht_mono.monotone (Fin.zero_le _)).trans hb), le_rfl⟩ hb
  exact (Nat.le_add_left r _).trans ((htele r le_rfl).trans hsum_b)

private lemma goodWalk_bddAbove_alternation {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodWalkEvent ι) (a b : ℝ≥0) :
    BddAbove {r : ℕ | ∃ t, IsPathAlternation (fun s ↦ f (spinHypercubeWalk w s)) a b r t} :=
  bddAbove_alternation_of_monotone_clock f w fun i _ _ _ _ hxy ↦
    goodWalk_monotone_edgeClockCount hw i hxy

private lemma goodWalk_intervalCrossingCount_eq_zero_iff {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodWalkEvent ι)
    {a b : ℝ≥0} (hab : a ≤ b) :
    intervalCrossingCount f a b w = 0 ↔
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f (spinHypercubeWalk w s) = f (spinHypercubeWalk w t) :=
  pathChangeCount_eq_zero_iff _ hab (goodWalk_bddAbove_alternation f hw a b)

private lemma goodWalk_intervalCrossingCount_add_le {ι α : Type*} [Finite ι]
    (f : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodWalkEvent ι)
    {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalCrossingCount f a b w + intervalCrossingCount f b c w ≤
      intervalCrossingCount f a c w :=
  pathChangeCount_add_le _ hab hbc (goodWalk_bddAbove_alternation f hw a c)

private noncomputable def shiftClock (s : ℝ≥0) (η : EdgeClockSpace) : EdgeClockSpace :=
  (η.restrict (Ioi s)).map (fun u : ℝ≥0 ↦ u - s)

private lemma measurable_shiftClock (s : ℝ≥0) : Measurable (shiftClock s) := by
  have hsub : Measurable (fun u : ℝ≥0 ↦ u - s) := by fun_prop
  refine Measure.measurable_measure.mpr fun A hA ↦ ?_
  have hfn : (fun η : EdgeClockSpace ↦ shiftClock s η A) =
      fun η : EdgeClockSpace ↦ η ((fun u : ℝ≥0 ↦ u - s) ⁻¹' A ∩ Ioi s) := by
    ext η; simp [shiftClock, Measure.map_apply hsub hA, Measure.restrict_apply (hA.preimage hsub)]
  rw [hfn]
  exact Measure.measurable_coe ((hA.preimage hsub).inter measurableSet_Ioi)

private lemma identDistrib_shiftClock (s : ℝ≥0) :
    IdentDistrib (shiftClock s) id rateOnePoissonMeasure rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hsub : Measurable (fun u : ℝ≥0 ↦ u - s) := by fun_prop
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure rateOnePoissonMeasure (shiftClock s)
      (((((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume).restrict (Ioi s)).map
        (fun u : ℝ≥0 ↦ u - s)) :=
    (isPoissonRandomMeasure_rateOnePoissonMeasure.restrict measurableSet_Ioi).map hsub
  have hint : ((((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume).restrict (Ioi s)).map
      (fun u : ℝ≥0 ↦ u - s) = ((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume := by
    refine Measure.ext_of_Iic' _ _ (fun a ↦ ?_) (fun a ↦ ?_)
    · rw [Measure.map_apply hsub measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hsub)]
      have hpre : (fun u : ℝ≥0 ↦ u - s) ⁻¹' Iic a ∩ Ioi s = Ioc s (s + a) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, tsub_le_iff_left.mp h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨tsub_le_iff_left.mpr h2, h1⟩⟩
      simp [hpre]
    · rw [Measure.map_apply hsub measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hsub)]
      have hpre : (fun u : ℝ≥0 ↦ u - s) ⁻¹' Iic a ∩ Ioi s = Ioc s (s + a) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, tsub_le_iff_left.mp h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨tsub_le_iff_left.mpr h2, h1⟩⟩
      simp [hpre]
  rw [hint] at hprm
  exact hprm.identDistrib isPoissonRandomMeasure_rateOnePoissonMeasure

private noncomputable def revClock (h : ℝ≥0) (η : EdgeClockSpace) : EdgeClockSpace :=
  ((η.restrict (Ioc 0 h)).map (fun u : ℝ≥0 ↦ h - u)) + η.restrict (Ioi h)

private lemma measurable_revClock (h : ℝ≥0) : Measurable (revClock h) := by
  have hsub : Measurable (fun u : ℝ≥0 ↦ h - u) := by fun_prop
  refine Measure.measurable_measure.mpr fun A hA ↦ ?_
  have hfn : (fun η : EdgeClockSpace ↦ revClock h η A) = fun η : EdgeClockSpace ↦
      η ((fun u : ℝ≥0 ↦ h - u) ⁻¹' A ∩ Ioc 0 h) + η (A ∩ Ioi h) := by
    ext η; simp [revClock, Measure.map_apply hsub hA,
      Measure.restrict_apply (hA.preimage hsub), Measure.restrict_apply hA]
  rw [hfn]
  exact (Measure.measurable_coe ((hA.preimage hsub).inter measurableSet_Ioc)).add
    (Measure.measurable_coe (hA.inter measurableSet_Ioi))

private lemma identDistrib_revClock (h : ℝ≥0) :
    IdentDistrib (revClock h) id rateOnePoissonMeasure rateOnePoissonMeasure := by
  have : IsLocallyFiniteMeasure (((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume) :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hsub : Measurable (fun u : ℝ≥0 ↦ h - u) := by fun_prop
  let Λ0 : Measure ℝ≥0 := ((1 : ℝ≥0) : ℝ≥0∞) • TauCeti.nnvolume
  let N : Bool → EdgeClockSpace → EdgeClockSpace := fun b η ↦
    Bool.rec (η.restrict (Ioi h)) ((η.restrict (Ioc 0 h)).map (fun u : ℝ≥0 ↦ h - u)) b
  let Λ : Bool → Measure ℝ≥0 := fun b ↦
    Bool.rec (Λ0.restrict (Ioi h)) ((Λ0.restrict (Ioc 0 h)).map (fun u : ℝ≥0 ↦ h - u)) b
  have hind0 := isPoissonRandomMeasure_rateOnePoissonMeasure.indepFun_restrict
    (s := Ioc 0 h) (t := Ioi h) measurableSet_Ioc measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)
  have hind1 : IndepFun (N true) (N false) rateOnePoissonMeasure :=
    hind0.comp (Measure.measurable_map (fun u : ℝ≥0 ↦ h - u) hsub) measurable_id
  have hind : iIndepFun N rateOnePoissonMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
    · have hS : S = {true, false} := by ext b; cases b <;> simp [ht, hf]
      have hinter_eq : (⋂ i ∈ S, N i ⁻¹' sets i) =
          N true ⁻¹' sets true ∩ N false ⁻¹' sets false := by ext x; simp [hS, and_comm]
      rw [hinter_eq, hS, Finset.prod_pair (by decide : true ≠ false)]
      exact hind1.measure_inter_preimage_eq_mul _ _ (hsets true ht) (hsets false hf)
    · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf]
      simp [hS]
    · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf]
      simp [hS]
    · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf]
      simp [hS]
  have hprm_b : ∀ b : Bool, TauCeti.Probability.IsPoissonRandomMeasure
      rateOnePoissonMeasure (N b) (Λ b) := by
    intro b; cases b
    · exact isPoissonRandomMeasure_rateOnePoissonMeasure.restrict measurableSet_Ioi
    · exact (isPoissonRandomMeasure_rateOnePoissonMeasure.restrict measurableSet_Ioc).map hsub
  have hsum := TauCeti.Probability.isPoissonRandomMeasure_finsetSum
    (s := Finset.univ) (fun b _ ↦ hprm_b b) (hind.precomp Subtype.val_injective)
  have hN_eq : (fun η ↦ ∑ b : Bool, N b η) = revClock h := by
    ext η; simp [revClock, N, add_comm]
  have hint_eq : (∑ b : Bool, Λ b) = Λ0 := by
    refine Measure.ext_of_Iic' _ _ (fun a ↦ ?_) (fun a ↦ ?_)
    · rw [Fintype.sum_bool, add_apply, Measure.map_apply hsub measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hsub),
        Measure.restrict_apply measurableSet_Iic]
      refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
      · exact ne_top_of_le_ne_top (by simp [Λ0])
          (measure_mono (inter_subset_right : _ ⊆ Ioc 0 h))
      · exact ne_top_of_le_ne_top (by simp [Λ0])
          (measure_mono (inter_subset_left : _ ⊆ Iic a))
    · rw [Fintype.sum_bool, add_apply, Measure.map_apply hsub measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hsub),
        Measure.restrict_apply measurableSet_Iic]
      by_cases hha : h ≤ a
      · have h1 : (fun u : ℝ≥0 ↦ h - u) ⁻¹' Iic a ∩ Ioc 0 h = Ioc 0 h := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
          intro _; exact tsub_le_self.trans hha
        have h2 : Iic a ∩ Ioi h = Ioc h a := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]; exact and_comm
        rw [h1, h2]
        simp only [Λ0, smul_apply, TauCeti.nnvolume_Ioc, tsub_zero, smul_eq_mul,
          ENNReal.coe_one, one_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le hha,
          TauCeti.nnvolume_Iic]
      · have hah : a < h := lt_of_not_ge hha
        have h1 : (fun u : ℝ≥0 ↦ h - u) ⁻¹' Iic a ∩ Ioc 0 h = Icc (h - a) h := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦
              ⟨tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp h1), h3⟩,
            fun ⟨h1, h2⟩ ↦
              ⟨tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp h1),
                (tsub_pos_of_lt hah).trans_le h1, h2⟩⟩
        have h2 : Iic a ∩ Ioi h = ∅ := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false,
            not_and]
          intro hua huh; exact not_lt_of_ge hua (hah.trans huh)
        rw [h1, h2]
        simp [Λ0, tsub_tsub_cancel_of_le hah.le]
  rw [hN_eq, hint_eq] at hsum
  exact hsum.identDistrib isPoissonRandomMeasure_rateOnePoissonMeasure

private lemma neg_one_spin_sq : negSpin ^ 2 = 1 :=
  Subtype.ext (by change (negSpin : ℤ) ^ 2 = (1 : ℤ); simp)

private lemma map_mul_pow_neg_one_spinUniformMeasure (k : ℕ) :
    spinUniformMeasure.map (fun s : Spin ↦ s * (-1 : Spin) ^ k) = spinUniformMeasure := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : negSpin ^ (m + m) = 1 := by rw [← two_mul, pow_mul, neg_one_spin_sq, one_pow]
    have hfn : (fun s : Spin ↦ s * (-1 : Spin) ^ (m + m)) = id := by ext s; simp [h1]
    rw [hfn, Measure.map_id]
  · have h1 : negSpin ^ (2 * m + 1) = negSpin := by
      rw [pow_add, pow_mul, neg_one_spin_sq, one_pow, one_mul, pow_one]
    have hfn : (fun s : Spin ↦ s * negSpin ^ (2 * m + 1)) = (Neg.neg : Spin → Spin) := by
      ext s; rw [h1]; change (s : ℤ) * (-1 : ℤ) = -(s : ℤ); ring
    simp [hfn]

private lemma infinitePi_prod_map_arrowProd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
        (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let Φ : ((ι → α) × (ι → β)) → ((i : s) → α × β) := fun p i ↦ (p.1 i, p.2 i)
    have hΦ : Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
        Prod.map (Finset.restrict s) (Finset.restrict s) := by ext p i <;> rfl
    have hpre : e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) := by
      ext p; simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [hΦ, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s
        (fun i : s ↦ μ i) (fun i : s ↦ ν i)).symm.map_eq
    rw [hpre, ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
    exact s.prod_coe_sort (fun i ↦ ((μ i).prod (ν i)) (t i))
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private lemma map_prod_walkTransform_single {K : EdgeClockSpace → ℕ} (hK : Measurable K)
    {T : EdgeClockSpace → EdgeClockSpace} (hT : Measurable T)
    (hT_law : rateOnePoissonMeasure.map T = rateOnePoissonMeasure) :
    (spinUniformMeasure.prod rateOnePoissonMeasure).map
      (fun p : Spin × EdgeClockSpace ↦ (p.1 * (-1 : Spin) ^ K p.2, T p.2)) =
        spinUniformMeasure.prod rateOnePoissonMeasure := by
  let ψ : Spin × EdgeClockSpace → Spin × EdgeClockSpace :=
    fun p ↦ (p.1 * (-1 : Spin) ^ K p.2, T p.2)
  have hmψ : Measurable ψ :=
    ((measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp
      (measurable_fst.prodMk ((measurable_of_countable _).comp (hK.comp measurable_snd)))).prodMk
      (hT.comp measurable_snd)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmψ (hs.prod ht)]
  let ind : Spin × EdgeClockSpace → ℝ≥0∞ := (s ×ˢ t).indicator fun _ ↦ (1 : ℝ≥0∞)
  have hm_ind : Measurable (fun p : Spin × EdgeClockSpace ↦ ind (ψ p)) :=
    ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr (hs.prod ht)).comp hmψ
  have hchar : (spinUniformMeasure.prod rateOnePoissonMeasure) (ψ ⁻¹' (s ×ˢ t)) =
      ∫⁻ p, ind (ψ p) ∂(spinUniformMeasure.prod rateOnePoissonMeasure) := by
    rw [← lintegral_indicator_one (hmψ (hs.prod ht))]; rfl
  rw [hchar, lintegral_prod _ hm_ind.aemeasurable, lintegral_lintegral_swap hm_ind.aemeasurable]
  have hinner : ∀ η : EdgeClockSpace,
      (∫⁻ u : Spin, ind (u * (-1 : Spin) ^ K η, T η) ∂spinUniformMeasure) =
        spinUniformMeasure s * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η) := by
    intro η
    have hsplit : (fun u : Spin ↦ ind (u * (-1 : Spin) ^ K η, T η)) =
        fun u : Spin ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * (-1 : Spin) ^ K η) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η) := by
      ext u
      change (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * negSpin ^ K η, T η) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * negSpin ^ K η) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η)
      by_cases hu : u * negSpin ^ K η ∈ s <;> by_cases hv : T η ∈ t <;>
        simp [Set.mem_prod, hu, hv]
    rw [hsplit,
      lintegral_mul_const (t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η)) (measurable_of_countable _)]
    congr 1
    calc ∫⁻ u : Spin, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u * (-1 : Spin) ^ K η) ∂spinUniformMeasure
        = ∫⁻ u : Spin, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) u
            ∂(spinUniformMeasure.map (fun u : Spin ↦ u * (-1 : Spin) ^ K η)) := by
          rw [lintegral_map ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr hs)
            (measurable_of_countable _)]
      _ = ∫⁻ u : Spin, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂spinUniformMeasure := by
          rw [map_mul_pow_neg_one_spinUniformMeasure]
      _ = spinUniformMeasure s := by rw [lintegral_indicator hs]; simp
  have hinner' : (fun η : EdgeClockSpace ↦ ∫⁻ u : Spin, ind (u * (-1 : Spin) ^ K η, T η)
      ∂spinUniformMeasure) =
      fun η : EdgeClockSpace ↦ spinUniformMeasure s * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η) :=
    funext hinner
  have hm_tT : Measurable (fun η : EdgeClockSpace ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T η)) :=
    ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr ht).comp hT
  rw [hinner', lintegral_const_mul (spinUniformMeasure s) hm_tT,
    ← lintegral_map ((measurable_indicator_const_iff (1 : ℝ≥0∞)).mpr ht) hT, hT_law,
    lintegral_indicator ht]
  simp

private noncomputable def walkTransform {ι : Type*} (K : EdgeClockSpace → ℕ)
    (T : EdgeClockSpace → EdgeClockSpace) (w : HypercubeWalkSample ι) :
    HypercubeWalkSample ι :=
  (fun i ↦ w.1 i * (-1 : Spin) ^ K (w.2 i), fun i ↦ T (w.2 i))

private lemma measurable_walkTransform {ι : Type*} {K : EdgeClockSpace → ℕ} (hK : Measurable K)
    {T : EdgeClockSpace → EdgeClockSpace} (hT : Measurable T) :
    Measurable (walkTransform (ι := ι) K T) := by
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
  · have hm1 : Measurable (fun w : HypercubeWalkSample ι ↦ w.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hm2 : Measurable (fun w : HypercubeWalkSample ι ↦ (-1 : Spin) ^ K (w.2 i)) :=
      (measurable_of_countable (fun k : ℕ ↦ (-1 : Spin) ^ k)).comp
        (hK.comp ((measurable_pi_apply i).comp measurable_snd))
    exact (measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp (hm1.prodMk hm2)
  · exact hT.comp ((measurable_pi_apply i).comp measurable_snd)

private def liftPi {ι α β : Type*} (g : α → β) (z : ι → α) (i : ι) : β := g (z i)

private lemma measurable_liftPi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) : Measurable (liftPi (ι := ι) g) :=
  Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply i)

private lemma infinitePi_map_liftPi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    (Measure.infinitePi fun _ : ι ↦ μ).map (liftPi g) = Measure.infinitePi fun _ : ι ↦ μ.map g :=
  Measure.infinitePi_map_pi (fun _ : ι ↦ μ) (fun _ : ι ↦ hg)

private lemma map_walkTransform {ι : Type*} {K : EdgeClockSpace → ℕ} (hK : Measurable K)
    {T : EdgeClockSpace → EdgeClockSpace} (hT : Measurable T)
    (hT_law : rateOnePoissonMeasure.map T = rateOnePoissonMeasure) :
    (hypercubeWalkMeasure ι).map (walkTransform K T) = hypercubeWalkMeasure ι := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Spin EdgeClockSpace ι
  let ψ : Spin × EdgeClockSpace → Spin × EdgeClockSpace :=
    fun p ↦ (p.1 * (-1 : Spin) ^ K p.2, T p.2)
  have hmψ : Measurable ψ :=
    ((measurable_of_countable (fun q : Spin × Spin ↦ q.1 * q.2)).comp
      (measurable_fst.prodMk ((measurable_of_countable _).comp (hK.comp measurable_snd)))).prodMk
      (hT.comp measurable_snd)
  have hcomp : walkTransform (ι := ι) K T ∘ e = e ∘ liftPi ψ := by
    ext z i <;> rfl
  have hpi_eq :
      (Measure.infinitePi fun _ : ι ↦ (spinUniformMeasure.prod rateOnePoissonMeasure).map ψ) =
        Measure.infinitePi fun _ : ι ↦ spinUniformMeasure.prod rateOnePoissonMeasure :=
    congrArg Measure.infinitePi (funext fun _ ↦ map_prod_walkTransform_single hK hT hT_law)
  rw [hypercubeWalkMeasure_def, hypercubeUniformMeasure_def,
    ← infinitePi_prod_map_arrowProd (fun _ : ι ↦ spinUniformMeasure)
      (fun _ : ι ↦ rateOnePoissonMeasure),
    Measure.map_map (measurable_walkTransform hK hT) e.measurable, hcomp,
    ← Measure.map_map e.measurable (measurable_liftPi hmψ),
    infinitePi_map_liftPi _ hmψ, hpi_eq, infinitePi_prod_map_arrowProd]

private noncomputable def shiftWalk {ι : Type*} (s : ℝ≥0) (w : HypercubeWalkSample ι) :
    HypercubeWalkSample ι :=
  walkTransform (fun η ↦ edgeClockCount η s) (shiftClock s) w

private lemma measurable_shiftWalk {ι : Type*} (s : ℝ≥0) : Measurable (shiftWalk (ι := ι) s) :=
  measurable_walkTransform (measurable_edgeClockCount s) (measurable_shiftClock s)

private lemma map_shiftWalk {ι : Type*} (s : ℝ≥0) :
    (hypercubeWalkMeasure ι).map (shiftWalk s) = hypercubeWalkMeasure ι :=
  map_walkTransform (measurable_edgeClockCount s) (measurable_shiftClock s)
    ((identDistrib_shiftClock s).map_eq.trans Measure.map_id)

private noncomputable def revWalk {ι : Type*} (h : ℝ≥0) (w : HypercubeWalkSample ι) :
    HypercubeWalkSample ι :=
  walkTransform (fun η ↦ edgeClockCount η h) (revClock h) w

private lemma measurable_revWalk {ι : Type*} (h : ℝ≥0) : Measurable (revWalk (ι := ι) h) :=
  measurable_walkTransform (measurable_edgeClockCount h) (measurable_revClock h)

private lemma map_revWalk {ι : Type*} (h : ℝ≥0) :
    (hypercubeWalkMeasure ι).map (revWalk h) = hypercubeWalkMeasure ι :=
  map_walkTransform (measurable_edgeClockCount h) (measurable_revClock h)
    ((identDistrib_revClock h).map_eq.trans Measure.map_id)

private lemma shiftWalk_hypercubeWalk {ι : Type*} {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) (s t : ℝ≥0) :
    spinHypercubeWalk (shiftWalk s w) t = spinHypercubeWalk w (s + t) := by
  ext i
  simp only [spinHypercubeWalk_apply, shiftWalk, walkTransform]
  have hsub : (shiftClock s (w.2 i)) (Ioc 0 t) = (w.2 i) (Ioc s (s + t)) := by
    have hsub_meas : Measurable (fun u : ℝ≥0 ↦ u - s) := by fun_prop
    rw [shiftClock, Measure.map_apply hsub_meas measurableSet_Ioc,
      Measure.restrict_apply (measurableSet_Ioc.preimage hsub_meas)]
    congr 1; ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, tsub_le_iff_left.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨tsub_pos_of_lt h1, tsub_le_iff_left.mpr h2⟩, h1⟩⟩
  have hadd : edgeClockCount (w.2 i) (s + t) =
      edgeClockCount (w.2 i) s + edgeClockCount (shiftClock s (w.2 i)) t := by
    rw [goodWalk_edgeClockCount_add hw i (le_self_add),
      edgeClockCount_def (shiftClock s (w.2 i)), hsub]
  rw [hadd, pow_add, mul_assoc]

private lemma shiftWalk_intervalCrossingCount {ι α : Type*}
    (g : (ι → Spin) → α) {w : HypercubeWalkSample ι} (hw : w ∈ GoodWalkEvent ι)
    (s δ : ℝ≥0) :
    intervalCrossingCount g s (s + δ) w = intervalCrossingCount g 0 δ (shiftWalk s w) := by
  rw [intervalCrossingCount, intervalCrossingCount, pathChangeCount_def, pathChangeCount_def]
  simp only [isPathAlternation_def]
  congr 1; ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ha, hb, hmono, hadj⟩
    refine ⟨fun j ↦ t j - s, (zero_le : (0 : ℝ≥0) ≤ _), tsub_le_iff_left.mpr hb, ?_, ?_⟩
    · intro j k hjk
      have hlt := hmono hjk
      have hsj : s ≤ t j := ha.trans (hmono.monotone (Fin.zero_le j))
      exact tsub_lt_tsub_right_of_le hsj hlt
    · intro j
      have hsj : s ≤ t j.castSucc := ha.trans (hmono.monotone (Fin.zero_le _))
      have hsk : s ≤ t j.succ := ha.trans (hmono.monotone (Fin.zero_le _))
      dsimp only
      rw [shiftWalk_hypercubeWalk hw s, shiftWalk_hypercubeWalk hw s,
        add_tsub_cancel_of_le hsj, add_tsub_cancel_of_le hsk]
      exact hadj j
  · rintro ⟨t, _, hb, hmono, hadj⟩
    refine ⟨fun j ↦ s + t j, le_self_add, add_le_add_right hb s, ?_, ?_⟩
    · intro j k hjk; exact add_lt_add_right (hmono hjk) s
    · intro j; dsimp only
      rw [← shiftWalk_hypercubeWalk hw s, ← shiftWalk_hypercubeWalk hw s]
      exact hadj j

private noncomputable def meshPoint (h : ℝ≥0) : Option ℚ → ℝ≥0
  | none => h
  | some q => min h (Real.toNNReal (max 0 (min 1 (q : ℝ))))

private lemma meshPoint_mem_Icc (h : ℝ≥0) (x : Option ℚ) : meshPoint h x ∈ Icc (0 : ℝ≥0) h := by
  cases x with
  | none => exact ⟨zero_le, le_rfl⟩
  | some q => exact ⟨zero_le, min_le_left _ _⟩

private lemma exists_meshPoint_btwn_upper {t upper h : ℝ≥0} (htu : t < upper)
    (huh : upper ≤ h) (hh1 : h ≤ 1) :
    ∃ x : Option ℚ, t < meshPoint h x ∧ meshPoint h x < upper := by
  obtain ⟨q, htq, hqu⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr htu)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg t).trans htq.le
  have hh1_coe : (h : ℝ) ≤ 1 := by exact_mod_cast hh1
  have hu1_coe : (upper : ℝ) ≤ 1 := (NNReal.coe_le_coe.mpr huh).trans hh1_coe
  have hq1 : (q : ℝ) ≤ 1 := hqu.le.trans hu1_coe
  have hval_lt_u : Real.toNNReal (max 0 (min 1 (q : ℝ))) < upper := by
    rw [max_eq_right (le_min zero_le_one hq0), min_eq_right hq1, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ hq0]
    exact hqu
  have hval_gt : t < Real.toNNReal (max 0 (min 1 (q : ℝ))) := by
    rw [max_eq_right (le_min zero_le_one hq0), min_eq_right hq1, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ hq0]
    exact htq
  have hmin_eq : min h (Real.toNNReal (max 0 (min 1 (q : ℝ)))) =
      Real.toNNReal (max 0 (min 1 (q : ℝ))) :=
    min_eq_right (hval_lt_u.le.trans huh)
  refine ⟨some q, ?_, ?_⟩
  · simp only [meshPoint, hmin_eq]; exact hval_gt
  · simp only [meshPoint, hmin_eq]; exact hval_lt_u

private def clockStaySet {ι α : Type*} (g : (ι → Spin) → α) (h : ℝ≥0) (x : ι → Spin) :
    Set (ι → EdgeClockSpace) :=
  {η | ∀ q : Option ℚ,
    g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (meshPoint h q)) = g x ∧
    g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (h - meshPoint h q)) = g x}

private lemma measurableSet_clockStaySet {ι α : Type*} [Finite ι] (g : (ι → Spin) → α)
    (h : ℝ≥0) (x : ι → Spin) : MeasurableSet (clockStaySet g h x) := by
  have heq : clockStaySet g h x = ⋂ q : Option ℚ,
      ({η : ι → EdgeClockSpace |
          g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (meshPoint h q)) = g x} ∩
       {η : ι → EdgeClockSpace |
          g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (h - meshPoint h q)) = g x}) := by
    ext η; simp [clockStaySet]
  rw [heq]
  have hfin_set : MeasurableSet {y : ι → Spin | g y = g x} :=
    (Set.toFinite {y : ι → Spin | g y = g x}).measurableSet
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.inter ?_ ?_
  · let Φ : (ι → EdgeClockSpace) → (ι → Spin) :=
      fun η i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (meshPoint h q)
    have hΦ : Measurable Φ := Measurable.of_eval fun i ↦
      (measurable_of_countable (fun s : Spin ↦ x i * s)).comp
        ((measurable_of_countable _).comp
          ((measurable_edgeClockCount _).comp (measurable_pi_apply i)))
    exact hΦ hfin_set
  · let Φ : (ι → EdgeClockSpace) → (ι → Spin) :=
      fun η i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (h - meshPoint h q)
    have hΦ : Measurable Φ := Measurable.of_eval fun i ↦
      (measurable_of_countable (fun s : Spin ↦ x i * s)).comp
        ((measurable_of_countable _).comp
          ((measurable_edgeClockCount _).comp (measurable_pi_apply i)))
    exact hΦ hfin_set

private lemma rightCont_edgeClockCount_of_lt_top_bound (η : EdgeClockSpace) {B : ℝ≥0}
    (hfinB : η (Ioc 0 B) < ∞) {t : ℝ≥0} (htB : t < B) :
    ∀ᶠ s in nhdsWithin t (Ici t), edgeClockCount η s = edgeClockCount η t := by
  let A : ℕ → Set ℝ≥0 := fun k ↦ Ioc t (t + (B - t) / ((k : ℝ≥0) + 1))
  have hBt_pos : 0 < B - t := tsub_pos_of_lt htB
  have hA_anti : Antitone A := fun i j hij ↦ Ioc_subset_Ioc_right <|
    add_le_add_right (div_le_div_of_nonneg_left (zero_le (a := B - t)) (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) t
  have hA0_fin : η (A 0) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfinB.ne (measure_mono ?_)
    have h1 : A 0 = Ioc t B := by simp [A, add_tsub_cancel_of_le htB.le]
    rw [h1]; exact Ioc_subset_Ioc (zero_le (a := t)) le_rfl
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, A]
    by_cases htx : t < x
    · obtain ⟨k, hk⟩ := exists_nat_gt (((B : ℝ) - (t : ℝ)) / ((x : ℝ) - (t : ℝ)))
      refine ⟨k, fun hle ↦ ?_⟩
      have hpos : (0 : ℝ) < (x : ℝ) - (t : ℝ) := sub_pos.mpr htx
      have hle' : (x : ℝ) - (t : ℝ) ≤ ((B : ℝ) - (t : ℝ)) / ((k : ℝ) + 1) := by
        have := NNReal.coe_le_coe.mpr hle.2; push_cast [htB.le] at this; linarith
      have hmul : (B : ℝ) - (t : ℝ) < ((k : ℝ) + 1) * ((x : ℝ) - (t : ℝ)) :=
        (div_lt_iff₀ hpos).mp (lt_trans hk (by linarith))
      have hmul2 : ((k : ℝ) + 1) * ((x : ℝ) - (t : ℝ)) ≤ (B : ℝ) - (t : ℝ) := by
        have := (le_div_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hle'; linarith
      linarith
    · exact ⟨0, fun h ↦ htx h.1⟩
  have htend : Tendsto (fun k ↦ η (A k)) atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
      hA_anti ⟨0, hA0_fin⟩
    rwa [hA_inter, measure_empty] at ht
  let m : ℕ := edgeClockCount η t
  have hgt_lt : (η (Ioc 0 t)).toNNReal < (m : ℝ≥0) + 1 := by
    dsimp [m]; rw [edgeClockCount_def]; exact Nat.lt_floor_add_one _
  let ε : ℝ≥0 := ((m : ℝ≥0) + 1) - (η (Ioc 0 t)).toNNReal
  have hε : 0 < ε := tsub_pos_of_lt hgt_lt
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend)) (ε : ℝ) hε
  have hAK_lt : η (A K) < (ε : ℝ≥0∞) := by
    have hfinK : η (A K) ≠ ∞ := ne_top_of_le_ne_top hA0_fin (measure_mono (hA_anti (Nat.zero_le K)))
    have hd := hK K le_rfl
    simp only [Function.comp_apply, ENNReal.toReal_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg ENNReal.toReal_nonneg] at hd
    rw [← ENNReal.ofReal_toReal hfinK, ENNReal.ofReal_lt_coe_iff (by positivity)]
    exact_mod_cast hd
  let δ : ℝ≥0 := (B - t) / ((K : ℝ≥0) + 1)
  have hδ : 0 < δ := div_pos hBt_pos (by positivity)
  filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)] with s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hts
  · rfl
  · have hsub_Ioc : Ioc t s ⊆ A K := Ioc_subset_Ioc_right hs.2.le
    have hadd : η (Ioc 0 s) = η (Ioc 0 t) + η (Ioc t s) := by
      rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := t)) hts.le,
        measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    have hfin_t : η (Ioc 0 t) ≠ ∞ :=
      ne_top_of_le_ne_top hfinB.ne (measure_mono (Ioc_subset_Ioc_right htB.le))
    have hfin_ts : η (Ioc t s) ≠ ∞ :=
      ne_top_of_lt ((measure_mono hsub_Ioc).trans_lt (hAK_lt.trans_le le_top))
    have htoNN : (η (Ioc 0 s)).toNNReal < (m + 1 : ℕ) := by
      push_cast; rw [hadd, ENNReal.toNNReal_add hfin_t hfin_ts]
      have hts_lt : (η (Ioc t s)).toNNReal < ε :=
        (ENNReal.toNNReal_lt_toNNReal hfin_ts ENNReal.coe_ne_top).mpr
          ((measure_mono hsub_Ioc).trans_lt hAK_lt)
      calc (η (Ioc 0 t)).toNNReal + (η (Ioc t s)).toNNReal
          < (η (Ioc 0 t)).toNNReal + ε := add_lt_add_right hts_lt _
        _ = (m : ℝ≥0) + 1 := add_tsub_cancel_of_le hgt_lt.le
    have hle_m : edgeClockCount η s ≤ m := by
      rw [edgeClockCount_def]; exact Nat.le_of_lt_succ ((Nat.floor_lt (zero_le (a := _))).mpr htoNN)
    have hge_m : m ≤ edgeClockCount η s := by
      dsimp [m]; rw [edgeClockCount_def, edgeClockCount_def]
      exact Nat.floor_mono (ENNReal.toNNReal_mono
        (by rw [hadd]; exact ENNReal.add_ne_top.mpr ⟨hfin_t, hfin_ts⟩)
        (measure_mono (Ioc_subset_Ioc_right hts.le)))
    exact le_antisymm hle_m hge_m

private lemma clockStaySet_iff_forall_Icc {ι α : Type*} [Finite ι] (g : (ι → Spin) → α)
    {h : ℝ≥0} (hh1 : h ≤ 1) (x : ι → Spin) {η : ι → EdgeClockSpace}
    (hfin : ∀ i : ι, η i (Ioc 0 1) < ∞) :
    η ∈ clockStaySet g h x ↔
      ∀ t ∈ Icc (0 : ℝ≥0) h, g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) t) = g x := by
  refine ⟨fun hmesh t ht ↦ ?_, fun hall q ↦
    ⟨hall _ (meshPoint_mem_Icc h q), hall _ ⟨zero_le, tsub_le_self⟩⟩⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hth
  · exact (hmesh none).1
  · have ht_lt1 : t < 1 := hth.trans_le hh1
    have hrc : ∀ᶠ s in nhdsWithin t (Ici t),
        (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) s) =
          (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) t) := by
      filter_upwards [Filter.eventually_all.mpr fun i : ι ↦
        rightCont_edgeClockCount_of_lt_top_bound (η i) (hfin i) ht_lt1] with s hs
      ext i; rw [hs i]
    obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp hrc
    let upper : ℝ≥0 := min (t + Real.toNNReal (δ / 2)) h
    have ht_lt_upper : t < upper :=
      lt_min (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr (half_pos hδ_pos))) hth
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_meshPoint_btwn_upper ht_lt_upper (min_le_right _ _) hh1
    have hmem_nhds : meshPoint h q ∈ Metric.ball t δ ∩ Ici t := by
      refine ⟨?_, hq_gt.le⟩
      rw [Metric.mem_ball, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hq_gt.le))]
      have hcoe := NNReal.coe_lt_coe.mpr (hq_lt.trans_le (min_le_left _ _))
      rw [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ_pos).le] at hcoe
      linarith
    have heq_q := hδ_mem hmem_nhds
    have hgx : g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) t) =
        g (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (η i) (meshPoint h q)) :=
      congrArg g heq_q.symm
    exact hgx.trans (hmesh q).1

private lemma intervalCrossingCount_eq_zero_iff_clockStaySet {ι α : Type*} [Finite ι]
    (g : (ι → Spin) → α) {h : ℝ≥0} (hh1 : h ≤ 1) {w : HypercubeWalkSample ι}
    (hw : w ∈ GoodWalkEvent ι) :
    intervalCrossingCount g 0 h w = 0 ↔ w.2 ∈ clockStaySet g h w.1 := by
  have hfin : ∀ i : ι, w.2 i (Ioc 0 1) < ∞ := fun i ↦ by
    simpa using (hw i).2 1
  rw [goodWalk_intervalCrossingCount_eq_zero_iff g hw zero_le,
    clockStaySet_iff_forall_Icc g hh1 _ hfin]
  refine ⟨fun hall t ht ↦ ?_, fun hall s hs t ht ↦ ?_⟩
  · have h0 := hall t ht 0 ⟨zero_le, zero_le⟩
    simp only [spinHypercubeWalk_def, edgeClockCount_zero, pow_zero, mul_one] at h0
    exact h0
  · have hs0 := hall s hs
    have ht0 := hall t ht
    rw [spinHypercubeWalk_def, spinHypercubeWalk_def]
    exact hs0.trans ht0.symm

private lemma prob_intervalCrossingCount_eq_zero {ι α : Type*} [Finite ι]
    (g : (ι → Spin) → α) {h : ℝ≥0} (hh1 : h ≤ 1) :
    (hypercubeWalkMeasure ι).real {w | intervalCrossingCount g 0 h w = 0} =
      (hypercubeWalkMeasure ι).real {w | w.2 ∈ clockStaySet g h w.1} := by
  refine measureReal_congr ?_
  filter_upwards [goodWalkEvent_ae] with w hw
  exact intervalCrossingCount_eq_zero_iff_clockStaySet g hh1 hw

private lemma nnvolume_singleton_eq_zero (a : ℝ≥0) : TauCeti.nnvolume {a} = 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hsub : ({(0 : ℝ≥0)} : Set ℝ≥0) ⊆ Iic 0 := Set.singleton_subset_iff.mpr le_rfl
    exact le_antisymm ((measure_mono hsub).trans (by simp)) bot_le
  · have hpos : 0 < a := pos_iff_ne_zero.mpr ha0
    have hdiff : Ioc 0 a \ Ioo 0 a = {a} := by
      ext u; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff]
      refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ le_antisymm h2 (le_of_not_gt fun hlt ↦ hnot ⟨h1, hlt⟩), ?_⟩
      rintro rfl
      exact ⟨⟨hpos, le_rfl⟩, fun hlt ↦ lt_irrefl u hlt.2⟩
    rw [← hdiff, measure_sdiff Set.Ioo_subset_Ioc_self measurableSet_Ioo.nullMeasurableSet
      (by simp : TauCeti.nnvolume (Ioo 0 a) ≠ ∞)]
    simp

private lemma ae_singleton_eq_zero (a : ℝ≥0) :
    ∀ᵐ η ∂rateOnePoissonMeasure, η {a} = 0 := by
  have hlaw := isPoissonRandomMeasure_rateOnePoissonMeasure.hasLaw
    (measurableSet_singleton a) (by simp)
  simp only [smul_apply, nnvolume_singleton_eq_zero, smul_eq_mul, mul_zero,
    ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac, Nat.cast_zero] at hlaw
  rw [ae_iff]
  have hpre : {η : EdgeClockSpace | η {a} ≠ 0} =
      (fun η : EdgeClockSpace ↦ η {a}) ⁻¹' ({0}ᶜ) := rfl
  rw [hpre, ← Measure.map_apply (Measure.measurable_coe (measurableSet_singleton a))
    (measurableSet_singleton 0).compl]
  erw [hlaw.map_eq]
  rw [Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
  simp

private lemma revWalk_hypercubeWalk_ae {ι : Type*} [Finite ι] {h : ℝ≥0} (hh1 : h ≤ 1) :
    ∀ᵐ w ∂hypercubeWalkMeasure ι,
      w ∈ GoodWalkEvent ι ∧
        ∀ (q : Option ℚ) (b : Bool),
          let t := if b then meshPoint h q else h - meshPoint h q
          spinHypercubeWalk (revWalk h w) t = spinHypercubeWalk w (h - t) := by
  have hatoms : ∀ᵐ w ∂hypercubeWalkMeasure ι,
      ∀ (i : ι) (q : Option ℚ) (b : Bool),
        let t := if b then meshPoint h q else h - meshPoint h q
        (w.2 i) {0} = 0 ∧ (w.2 i) {h} = 0 ∧ (w.2 i) {h - t} = 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro b
    set t : ℝ≥0 := if b then meshPoint h q else h - meshPoint h q
    have hm : Measurable (fun w : HypercubeWalkSample ι ↦ w.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hae := (ae_singleton_eq_zero 0).and
      ((ae_singleton_eq_zero h).and (ae_singleton_eq_zero (h - t)))
    rw [← map_eval_snd_walk i] at hae
    exact ae_of_ae_map hm.aemeasurable hae
  filter_upwards [goodWalkEvent_ae, hatoms] with w hw hat
  refine ⟨hw, fun q b ↦ ?_⟩
  ext i
  set t : ℝ≥0 := if b then meshPoint h q else h - meshPoint h q
  have hth : t ≤ h := by
    cases b <;> simp [t, (meshPoint_mem_Icc h q).2]
  have hsub_meas : Measurable (fun u : ℝ≥0 ↦ h - u) := by fun_prop
  have hrev_val : (revClock h (w.2 i)) (Ioc 0 t) = (w.2 i) (Ioc (h - t) h) := by
    have hdisj :
        (fun u : ℝ≥0 ↦ h - u) ⁻¹' Ioc 0 t ∩ Ioc 0 h = Icc (h - t) h \ ({0} ∪ {h}) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioc, Set.mem_sdiff, mem_Icc,
        Set.mem_union, mem_singleton_iff, not_or]
      refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ?_⟩
      · refine ⟨⟨tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp h2), h4⟩,
          h3.ne', ?_⟩
        intro hu; subst hu; simp at h1
      · have hu_lt : u < h := lt_of_le_of_ne h2 h4
        refine ⟨⟨tsub_pos_of_lt hu_lt,
            tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp h1)⟩,
          pos_iff_ne_zero.mpr h3, h2⟩
    have hdisj2 : Ioc 0 t ∩ Ioi h = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro hut huh; exact not_lt_of_ge (hut.2.trans hth) huh
    have hnull_0h : (w.2 i) ({0} ∪ {h}) = 0 :=
      measure_union_null (hat i q b).1 (hat i q b).2.1
    have hnull_ht : (w.2 i) {h - t} = 0 := (hat i q b).2.2
    have hdiff1 : (w.2 i) (Icc (h - t) h \ ({0} ∪ {h})) = (w.2 i) (Icc (h - t) h) :=
      measure_sdiff_null hnull_0h
    have hdiff2 : (w.2 i) (Icc (h - t) h \ {h - t}) = (w.2 i) (Icc (h - t) h) :=
      measure_sdiff_null hnull_ht
    have hIoc_eq : Icc (h - t) h \ {h - t} = Ioc (h - t) h := by
      ext u; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm h3), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩
    rw [revClock, add_apply, Measure.map_apply hsub_meas measurableSet_Ioc,
      Measure.restrict_apply (measurableSet_Ioc.preimage hsub_meas),
      Measure.restrict_apply measurableSet_Ioc, hdisj, hdisj2, measure_empty, add_zero,
      hdiff1, ← hdiff2, hIoc_eq]
  have hadd : edgeClockCount (w.2 i) h =
      edgeClockCount (w.2 i) (h - t) + edgeClockCount (revClock h (w.2 i)) t := by
    rw [goodWalk_edgeClockCount_add hw i tsub_le_self]
    congr 1
    rw [edgeClockCount_def, hrev_val]
  have hneg_sq : (-1 : Spin) ^ 2 = 1 := by
    change negSpin ^ 2 = 1; exact neg_one_spin_sq
  have hpow_cancel : (-1 : Spin) ^ edgeClockCount (w.2 i) h *
      (-1 : Spin) ^ edgeClockCount (revClock h (w.2 i)) t =
        (-1 : Spin) ^ edgeClockCount (w.2 i) (h - t) := by
    rw [hadd, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, hneg_sq, one_pow, mul_one]
  simp only [spinHypercubeWalk_def, revWalk, walkTransform, mul_assoc, hpow_cancel]

private lemma past_future_indep_walk {ι : Type*} [Finite ι] (h : ℝ≥0) :
    IndepFun
      (fun w : HypercubeWalkSample ι ↦ (w.1, fun i : ι ↦ (w.2 i).restrict (Ioc 0 h)))
      (fun w : HypercubeWalkSample ι ↦ fun i : ι ↦ (w.2 i).restrict (Ioi h))
      (hypercubeWalkMeasure ι) := by
  let res₁ : EdgeClockSpace → EdgeClockSpace := fun η ↦ η.restrict (Ioc 0 h)
  let res₂ : EdgeClockSpace → EdgeClockSpace := fun η ↦ η.restrict (Ioi h)
  have hm_res1 : Measurable res₁ := by
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    have hfn : (fun η : EdgeClockSpace ↦ res₁ η A) = fun η ↦ η (A ∩ Ioc 0 h) := by
      ext η; simp [res₁, Measure.restrict_apply hA]
    rw [hfn]; exact Measure.measurable_coe (hA.inter measurableSet_Ioc)
  have hm_res2 : Measurable res₂ := by
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    have hfn : (fun η : EdgeClockSpace ↦ res₂ η A) = fun η ↦ η (A ∩ Ioi h) := by
      ext η; simp [res₂, Measure.restrict_apply hA]
    rw [hfn]; exact Measure.measurable_coe (hA.inter measurableSet_Ioi)
  have hsingle : IndepFun res₁ res₂ rateOnePoissonMeasure :=
    isPoissonRandomMeasure_rateOnePoissonMeasure.indepFun_restrict
      measurableSet_Ioc measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)
  let Q := Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure
  let Ψ₁ : (ι → EdgeClockSpace) → (ι → EdgeClockSpace) := fun η i ↦ res₁ (η i)
  let Ψ₂ : (ι → EdgeClockSpace) → (ι → EdgeClockSpace) := fun η i ↦ res₂ (η i)
  have hΨ₁ : Measurable Ψ₁ := Measurable.of_eval fun i ↦ hm_res1.comp (measurable_pi_apply i)
  have hΨ₂ : Measurable Ψ₂ := Measurable.of_eval fun i ↦ hm_res2.comp (measurable_pi_apply i)
  have hpair_single : rateOnePoissonMeasure.map (fun η ↦ (res₁ η, res₂ η)) =
      (rateOnePoissonMeasure.map res₁).prod (rateOnePoissonMeasure.map res₂) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply (hm_res1.prodMk hm_res2) (hA.prod hB),
      Measure.map_apply hm_res1 hA, Measure.map_apply hm_res2 hB]
    change rateOnePoissonMeasure (res₁ ⁻¹' A ∩ res₂ ⁻¹' B) = _
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hsingle) A B hA hB
  have hpair_Q : Q.map (fun η ↦ (Ψ₁ η, Ψ₂ η)) = (Q.map Ψ₁).prod (Q.map Ψ₂) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow EdgeClockSpace EdgeClockSpace ι
    let pairRes : EdgeClockSpace → EdgeClockSpace × EdgeClockSpace := fun η ↦ (res₁ η, res₂ η)
    have hm_pairRes : Measurable pairRes := hm_res1.prodMk hm_res2
    have hcomp : (fun η : ι → EdgeClockSpace ↦ (Ψ₁ η, Ψ₂ η)) = e ∘ liftPi pairRes := by
      ext η i <;> rfl
    have hpi2 : (Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure).map Ψ₁ =
        Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure.map res₁ :=
      Measure.infinitePi_map_pi (fun _ : ι ↦ rateOnePoissonMeasure) (fun _ : ι ↦ hm_res1)
    have hpi3 : (Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure).map Ψ₂ =
        Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure.map res₂ :=
      Measure.infinitePi_map_pi (fun _ : ι ↦ rateOnePoissonMeasure) (fun _ : ι ↦ hm_res2)
    dsimp [Q]
    rw [hcomp, ← Measure.map_map e.measurable (measurable_liftPi hm_pairRes),
      infinitePi_map_liftPi _ hm_pairRes,
      show (fun _ : ι ↦ rateOnePoissonMeasure.map pairRes) =
        fun _ : ι ↦ (rateOnePoissonMeasure.map res₁).prod (rateOnePoissonMeasure.map res₂) from
        funext fun _ ↦ hpair_single,
      infinitePi_prod_map_arrowProd, ← hpi2, ← hpi3]
  let Φ₁ : HypercubeWalkSample ι → (ι → Spin) × (ι → EdgeClockSpace) := fun w ↦ (w.1, Ψ₁ w.2)
  let Φ₂ : HypercubeWalkSample ι → (ι → EdgeClockSpace) := fun w ↦ Ψ₂ w.2
  have hm1 : Measurable Φ₁ := measurable_fst.prodMk (hΨ₁.comp measurable_snd)
  have hm2 : Measurable Φ₂ := hΨ₂.comp measurable_snd
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro E₁ E₂ hE₁ hE₂
  have hjoint : (hypercubeWalkMeasure ι).map (fun w ↦ (Φ₁ w, Φ₂ w)) =
      ((hypercubeUniformMeasure ι).prod (Q.map Ψ₁)).prod (Q.map Ψ₂) := by
    refine (Measure.prod_eq fun C₁ C₂ hC₁ hC₂ ↦ ?_).symm
    rw [Measure.map_apply (hm1.prodMk hm2) (hC₁.prod hC₂)]
    let αassoc : (ι → Spin) × ((ι → EdgeClockSpace) × (ι → EdgeClockSpace)) →
        ((ι → Spin) × (ι → EdgeClockSpace)) × (ι → EdgeClockSpace) :=
      fun p ↦ ((p.1, p.2.1), p.2.2)
    have hα : Measurable αassoc :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    let Φmid : HypercubeWalkSample ι →
        (ι → Spin) × ((ι → EdgeClockSpace) × (ι → EdgeClockSpace)) :=
      fun w ↦ (w.1, (Ψ₁ w.2, Ψ₂ w.2))
    have hm_mid : Measurable Φmid := measurable_fst.prodMk ((hΨ₁.prodMk hΨ₂).comp measurable_snd)
    have hpre : (fun w ↦ (Φ₁ w, Φ₂ w)) ⁻¹' (C₁ ×ˢ C₂) =
        Φmid ⁻¹' (αassoc ⁻¹' (C₁ ×ˢ C₂)) := rfl
    have hmap_mid : (hypercubeWalkMeasure ι).map Φmid =
        (hypercubeUniformMeasure ι).prod ((Q.map Ψ₁).prod (Q.map Ψ₂)) := by
      have hmprod : ((hypercubeUniformMeasure ι).prod Q).map
          (Prod.map id (fun η ↦ (Ψ₁ η, Ψ₂ η))) =
          ((hypercubeUniformMeasure ι).map id).prod (Q.map (fun η ↦ (Ψ₁ η, Ψ₂ η))) :=
        (Measure.map_prod_map (hypercubeUniformMeasure ι) Q measurable_id (hΨ₁.prodMk hΨ₂)).symm
      rw [show Φmid = Prod.map id (fun η ↦ (Ψ₁ η, Ψ₂ η)) from rfl, hypercubeWalkMeasure_def]
      exact hmprod.trans (by rw [Measure.map_id, hpair_Q])
    have hmeas_assoc :
        (((hypercubeUniformMeasure ι).prod ((Q.map Ψ₁).prod (Q.map Ψ₂))).map αassoc) =
          ((hypercubeUniformMeasure ι).prod (Q.map Ψ₁)).prod (Q.map Ψ₂) := by
      let _ : Fintype (ι → Spin) := Fintype.ofFinite (ι → Spin)
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hα (hA.prod hB), Measure.prod_prod]
      have hdecomp1 : αassoc ⁻¹' (A ×ˢ B) =
          ⋃ x : ι → Spin, ({x} ×ˢ ((Prod.mk x ⁻¹' A) ×ˢ B)) := by
        ext p; simp [αassoc, Set.mem_iUnion, eq_comm]
      have hdecomp2 : A = ⋃ x : ι → Spin, ({x} ×ˢ (Prod.mk x ⁻¹' A)) := by
        ext q; simp [Set.mem_iUnion, eq_comm]
      have hdisj1 : Pairwise fun x y : ι → Spin ↦
          Disjoint ({x} ×ˢ ((Prod.mk x ⁻¹' A) ×ˢ B)) ({y} ×ˢ ((Prod.mk y ⁻¹' A) ×ˢ B)) := by
        intro x y hxy; rw [Set.disjoint_left]; intro p hp1 hp2
        exact hxy ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hp1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hp2).1))
      have hdisj2 : Pairwise fun x y : ι → Spin ↦
          Disjoint ({x} ×ˢ (Prod.mk x ⁻¹' A)) ({y} ×ˢ (Prod.mk y ⁻¹' A)) := by
        intro x y hxy; rw [Set.disjoint_left]; intro q hq1 hq2
        exact hxy ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hq1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hq2).1))
      have hm1_set : ∀ x : ι → Spin, MeasurableSet ({x} ×ˢ ((Prod.mk x ⁻¹' A) ×ˢ B)) :=
        fun x ↦ (measurableSet_singleton x).prod ((hA.preimage measurable_prodMk_left).prod hB)
      have hm2_set : ∀ x : ι → Spin, MeasurableSet ({x} ×ˢ (Prod.mk x ⁻¹' A)) :=
        fun x ↦ (measurableSet_singleton x).prod (hA.preimage measurable_prodMk_left)
      rw [hdecomp1, measure_iUnion hdisj1 hm1_set]
      conv_rhs => rw [hdecomp2, measure_iUnion hdisj2 hm2_set, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x ↦ ?_
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]
    rw [hpre, ← Measure.map_apply hm_mid (hα (hC₁.prod hC₂)),
      hmap_mid, ← Measure.map_apply hα (hC₁.prod hC₂), hmeas_assoc, Measure.prod_prod]
  have hm_eq : (hypercubeWalkMeasure ι).map Φ₁ = (hypercubeUniformMeasure ι).prod (Q.map Ψ₁) := by
    have hmprod : ((hypercubeUniformMeasure ι).prod Q).map (Prod.map id Ψ₁) =
        ((hypercubeUniformMeasure ι).map id).prod (Q.map Ψ₁) :=
      (Measure.map_prod_map (hypercubeUniformMeasure ι) Q measurable_id hΨ₁).symm
    rw [show Φ₁ = Prod.map id Ψ₁ from rfl, hypercubeWalkMeasure_def]
    exact hmprod.trans (by rw [Measure.map_id])
  have hm2_eq : (hypercubeWalkMeasure ι).map Φ₂ = Q.map Ψ₂ := by
    rw [show Φ₂ = Ψ₂ ∘ Prod.snd from rfl, hypercubeWalkMeasure_def,
      ← Measure.map_map hΨ₂ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  change (hypercubeWalkMeasure ι) ((fun w ↦ (Φ₁ w, Φ₂ w)) ⁻¹' (E₁ ×ˢ E₂)) =
    (hypercubeWalkMeasure ι) (Φ₁ ⁻¹' E₁) * (hypercubeWalkMeasure ι) (Φ₂ ⁻¹' E₂)
  rw [← Measure.map_apply (hm1.prodMk hm2) (hE₁.prod hE₂), hjoint, Measure.prod_prod,
    ← hm_eq, ← hm2_eq, Measure.map_apply hm1 hE₁, Measure.map_apply hm2 hE₂]

private lemma prob_intervalCrossingCount_sq_le_two_mul {ι α : Type*} [Finite ι]
    (g : (ι → Spin) → α) {h : ℝ≥0} (hh2 : 2 * h ≤ 1) :
    ((hypercubeWalkMeasure ι).real {w | intervalCrossingCount g 0 h w = 0}) ^ 2 ≤
      (hypercubeWalkMeasure ι).real {w | intervalCrossingCount g 0 (2 * h) w = 0} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype (ι → Spin) := Fintype.ofFinite (ι → Spin)
  let P := hypercubeWalkMeasure ι
  let U := hypercubeUniformMeasure ι
  let Q := Measure.infinitePi fun _ : ι ↦ rateOnePoissonMeasure
  have hh1 : h ≤ 1 := (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0) ≤ 2)).trans hh2
  let p : (ι → Spin) → ℝ := fun x ↦ Q.real (clockStaySet g h x)
  have hsingle_sum : P.real {w | intervalCrossingCount g 0 h w = 0} =
      ∑ x : ι → Spin, U.real {x} * p x := by
    rw [prob_intervalCrossingCount_eq_zero g hh1]
    have hdecomp : {w : HypercubeWalkSample ι | w.2 ∈ clockStaySet g h w.1} =
        ⋃ x : ι → Spin, ({x} ×ˢ clockStaySet g h x) := by
      ext w; simp [Set.mem_iUnion, eq_comm]
    rw [hdecomp, measureReal_iUnion_fintype
      (fun x y hxy ↦ Set.disjoint_left.mpr fun w hw1 hw2 ↦
        hxy ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hw1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hw2).1)))
      (fun x ↦ (measurableSet_singleton x).prod (measurableSet_clockStaySet g h x))
      (fun _ ↦ measure_ne_top P _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [P, U]
    rw [hypercubeWalkMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  let A : (ι → Spin) → Set (HypercubeWalkSample ι) :=
    fun x ↦ {w | spinHypercubeWalk w h = x ∧ w.2 ∈ clockStaySet g h w.1}
  let B : (ι → Spin) → Set (HypercubeWalkSample ι) :=
    fun x ↦ {w | (fun i ↦ shiftClock h (w.2 i)) ∈ clockStaySet g h x}
  have hA_eq : ∀ x : ι → Spin, P.real (A x) = U.real {x} * p x := by
    intro x
    let Target : Set (HypercubeWalkSample ι) := {x} ×ˢ clockStaySet g h x
    have hTarget_meas : MeasurableSet Target :=
      (measurableSet_singleton x).prod (measurableSet_clockStaySet g h x)
    have hrev_ae : (A x : Set (HypercubeWalkSample ι)) =ᵐ[P]
        {w | revWalk h w ∈ Target} := by
      filter_upwards [revWalk_hypercubeWalk_ae (ι := ι) hh1] with w ⟨_, hrev_q⟩
      simp only [A, Target, revWalk, walkTransform, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, spinHypercubeWalk_def]
      refine and_congr_right fun hx ↦ ?_
      have hx_fun : (fun i ↦ w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) h) = x := hx
      simp only [clockStaySet, Set.mem_ofPred_eq]
      have hr1 : ∀ q, (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (revClock h (w.2 i))
          (meshPoint h q)) = fun i ↦ w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i)
          (h - meshPoint h q) := fun q ↦ by
        ext i
        have h1 := congrFun (hrev_q q true) i
        have hxi : w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) h = x i := congrFun hx_fun i
        simp only [revWalk, walkTransform, spinHypercubeWalk_def, ↓reduceIte] at h1
        rw [← hxi]
        exact congrArg (fun s : Spin ↦ (s : ℤ)) h1
      have hr2 : ∀ q, (fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (revClock h (w.2 i))
          (h - meshPoint h q)) = fun i ↦ w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i)
          (meshPoint h q) := fun q ↦ by
        ext i
        have h2 := congrFun (hrev_q q false) i
        have hxi : w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) h = x i := congrFun hx_fun i
        simp only [revWalk, walkTransform, spinHypercubeWalk_def, Bool.false_eq_true, ↓reduceIte,
          tsub_tsub_cancel_of_le (meshPoint_mem_Icc h q).2] at h2
        rw [← hxi]
        exact congrArg (fun s : Spin ↦ (s : ℤ)) h2
      simp_rw [hr1, hr2]
      refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
      · have hgx : g x = g w.1 := by
          have hnone := (hall none).1
          simp only [meshPoint] at hnone
          exact hx_fun ▸ hnone
        exact fun q ↦ ⟨(hall q).2.trans hgx.symm, (hall q).1.trans hgx.symm⟩
      · have hgw : g w.1 = g x := by
          have hnone := (hall none).1
          simp only [meshPoint, tsub_self, edgeClockCount_zero, pow_zero, mul_one] at hnone
          exact hnone
        exact fun q ↦ ⟨(hall q).2.trans hgw.symm, (hall q).1.trans hgw.symm⟩
    calc P.real (A x)
        = P.real {w | revWalk h w ∈ Target} := measureReal_congr hrev_ae
      _ = (P.map (revWalk h)).real Target :=
          (map_measureReal_apply (measurable_revWalk h) hTarget_meas).symm
      _ = P.real Target := by rw [map_revWalk]
      _ = U.real {x} * p x := by
          dsimp [P, U]
          rw [hypercubeWalkMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hB_eq : ∀ x : ι → Spin, P.real (B x) = p x := by
    intro x
    let sh : (ι → EdgeClockSpace) → (ι → EdgeClockSpace) := fun η i ↦ shiftClock h (η i)
    have hm_sh : Measurable sh :=
      Measurable.of_eval fun i ↦ (measurable_shiftClock h).comp (measurable_pi_apply i)
    have hsh_map : Q.map sh = Q := by
      rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_shiftClock h)]
      exact congrArg Measure.infinitePi
        (funext fun _ ↦ (identDistrib_shiftClock h).map_eq.trans Measure.map_id)
    have hpre : B x = Prod.snd ⁻¹' (sh ⁻¹' clockStaySet g h x) := rfl
    dsimp [P, Q]
    rw [hpre, hypercubeWalkMeasure_def,
      ← map_measureReal_apply measurable_snd ((measurableSet_clockStaySet g h x).preimage hm_sh),
      Measure.map_snd_prod, measure_univ, one_smul,
      ← map_measureReal_apply hm_sh (measurableSet_clockStaySet g h x), hsh_map]
  let mulSpin : Spin × Spin → Spin := fun s ↦ s.1 * s.2
  have hAB_indep : ∀ x : ι → Spin, P.real (A x ∩ B x) = P.real (A x) * P.real (B x) := by
    intro x
    let Φ₁ : HypercubeWalkSample ι → (ι → Spin) × (ι → EdgeClockSpace) :=
      fun w ↦ (w.1, fun i ↦ (w.2 i).restrict (Ioc 0 h))
    let Φ₂ : HypercubeWalkSample ι → (ι → EdgeClockSpace) :=
      fun w ↦ fun i ↦ (w.2 i).restrict (Ioi h)
    let E₁ : Set ((ι → Spin) × (ι → EdgeClockSpace)) :=
      {q | (fun i ↦ q.1 i * (-1 : Spin) ^ edgeClockCount (q.2 i) h) = x ∧
        q.2 ∈ clockStaySet g h q.1}
    let E₂ : Set (ι → EdgeClockSpace) :=
      {ζ | (fun i ↦ (ζ i).map (fun u : ℝ≥0 ↦ u - h)) ∈ clockStaySet g h x}
    have hE₁_meas : MeasurableSet E₁ := by
      have hm_end : Measurable (fun q : (ι → Spin) × (ι → EdgeClockSpace) ↦
          fun i ↦ q.1 i * (-1 : Spin) ^ edgeClockCount (q.2 i) h) :=
        Measurable.of_eval fun i ↦
          show Measurable (mulSpin ∘ fun q : (ι → Spin) × (ι → EdgeClockSpace) ↦
              (q.1 i, (-1 : Spin) ^ edgeClockCount (q.2 i) h)) from
            (measurable_of_countable mulSpin).comp
              (((measurable_pi_apply i).comp measurable_fst).prodMk
                ((measurable_of_countable _).comp ((measurable_edgeClockCount h).comp
                  ((measurable_pi_apply i).comp measurable_snd))))
      have hm_stay : MeasurableSet {q : (ι → Spin) × (ι → EdgeClockSpace) |
          q.2 ∈ clockStaySet g h q.1} := by
        have heq : {q : (ι → Spin) × (ι → EdgeClockSpace) | q.2 ∈ clockStaySet g h q.1} =
            ⋃ y : ι → Spin, ({y} ×ˢ clockStaySet g h y) := by ext q; simp [eq_comm]
        rw [heq]
        exact MeasurableSet.iUnion fun y ↦
          (measurableSet_singleton y).prod (measurableSet_clockStaySet g h y)
      exact (hm_end (measurableSet_singleton x)).inter hm_stay
    have hE₂_meas : MeasurableSet E₂ := by
      have hsub_meas : Measurable (fun u : ℝ≥0 ↦ u - h) := by fun_prop
      have hm_map : Measurable (fun ζ : ι → EdgeClockSpace ↦
          fun i ↦ (ζ i).map (fun u : ℝ≥0 ↦ u - h)) := by
        refine Measurable.of_eval fun i ↦ ?_
        refine Measure.measurable_measure.mpr fun C hC ↦ ?_
        have hfn : (fun ζ : ι → EdgeClockSpace ↦ ((ζ i).map (fun u : ℝ≥0 ↦ u - h)) C) =
            fun ζ ↦ ζ i ((fun u : ℝ≥0 ↦ u - h) ⁻¹' C) := by
          ext ζ; simp [Measure.map_apply hsub_meas hC]
        rw [hfn]
        exact (Measure.measurable_coe (hC.preimage hsub_meas)).comp (measurable_pi_apply i)
      exact hm_map (measurableSet_clockStaySet g h x)
    have hA_pre : A x = Φ₁ ⁻¹' E₁ := by
      ext w
      have hres_cnt : ∀ i : ι, edgeClockCount ((w.2 i).restrict (Ioc 0 h)) h =
          edgeClockCount (w.2 i) h := fun i ↦ by
        simp [edgeClockCount_def, Measure.restrict_apply measurableSet_Ioc]
      have hres_stay : (fun i ↦ (w.2 i).restrict (Ioc 0 h)) ∈ clockStaySet g h w.1 ↔
          w.2 ∈ clockStaySet g h w.1 := by
        simp only [clockStaySet, Set.mem_ofPred_eq]
        refine forall_congr' fun q ↦ ?_
        have hc1 : ∀ i, edgeClockCount ((w.2 i).restrict (Ioc 0 h)) (meshPoint h q) =
            edgeClockCount (w.2 i) (meshPoint h q) := fun i ↦ by
          have hsub : Ioc 0 (meshPoint h q) ⊆ Ioc 0 h :=
            Ioc_subset_Ioc_right (meshPoint_mem_Icc h q).2
          simp [edgeClockCount_def, Measure.restrict_apply measurableSet_Ioc,
            Set.inter_eq_left.mpr hsub]
        have hc2 : ∀ i, edgeClockCount ((w.2 i).restrict (Ioc 0 h)) (h - meshPoint h q) =
            edgeClockCount (w.2 i) (h - meshPoint h q) := fun i ↦ by
          have hsub : Ioc 0 (h - meshPoint h q) ⊆ Ioc 0 h := Ioc_subset_Ioc_right tsub_le_self
          simp [edgeClockCount_def, Measure.restrict_apply measurableSet_Ioc,
            Set.inter_eq_left.mpr hsub]
        simp [hc1, hc2]
      simp [A, Φ₁, E₁, spinHypercubeWalk_def, hres_cnt, hres_stay]
    have hB_pre : B x = Φ₂ ⁻¹' E₂ := rfl
    rw [hA_pre, hB_pre, measureReal_def, measureReal_def, measureReal_def,
      (indepFun_iff_measure_inter_preimage_eq_mul.mp (past_future_indep_walk h))
        E₁ E₂ hE₁_meas hE₂_meas, ENNReal.toReal_mul]
  have htwo_ge : ∑ x : ι → Spin, P.real (A x ∩ B x) ≤
      P.real {w | intervalCrossingCount g 0 (2 * h) w = 0} := by
    have hdisj : Pairwise fun x y : ι → Spin ↦ Disjoint (A x ∩ B x) (A y ∩ B y) := by
      intro x y hxy
      rw [Set.disjoint_left]; intro w hw1 hw2
      exact hxy (hw1.1.1.symm.trans hw2.1.1)
    have hmeas_AB : ∀ x : ι → Spin, MeasurableSet (A x ∩ B x) := by
      intro x
      have hA_m : MeasurableSet (A x) := by
        have hm_end : Measurable (fun w : HypercubeWalkSample ι ↦ spinHypercubeWalk w h) := by
          simp only [spinHypercubeWalk_def]
          exact Measurable.of_eval fun i ↦
            show Measurable (mulSpin ∘ fun w : HypercubeWalkSample ι ↦
                (w.1 i, (-1 : Spin) ^ edgeClockCount (w.2 i) h)) from
              (measurable_of_countable mulSpin).comp
                (((measurable_pi_apply i).comp measurable_fst).prodMk
                  ((measurable_of_countable _).comp ((measurable_edgeClockCount h).comp
                    ((measurable_pi_apply i).comp measurable_snd))))
        have hm_stay : MeasurableSet {w : HypercubeWalkSample ι | w.2 ∈ clockStaySet g h w.1} := by
          have heq : {w : HypercubeWalkSample ι | w.2 ∈ clockStaySet g h w.1} =
              ⋃ y : ι → Spin, ({y} ×ˢ clockStaySet g h y) := by ext w; simp [eq_comm]
          rw [heq]
          exact MeasurableSet.iUnion fun y ↦
            (measurableSet_singleton y).prod (measurableSet_clockStaySet g h y)
        exact (hm_end (measurableSet_singleton x)).inter hm_stay
      have hB_m : MeasurableSet (B x) := by
        have hm_sh : Measurable (fun w : HypercubeWalkSample ι ↦ fun i ↦ shiftClock h (w.2 i)) :=
          Measurable.of_eval fun i ↦
            (measurable_shiftClock h).comp ((measurable_pi_apply i).comp measurable_snd)
        exact hm_sh (measurableSet_clockStaySet g h x)
      exact hA_m.inter hB_m
    rw [← measureReal_iUnion_fintype hdisj hmeas_AB (fun _ ↦ measure_ne_top P _),
      prob_intervalCrossingCount_eq_zero g hh2]
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [goodWalkEvent_ae] with w hw hmem
    rcases Set.mem_iUnion.mp hmem with ⟨x, ⟨hx, hstay1⟩, hstay2⟩
    have hfin : ∀ i : ι, w.2 i (Ioc 0 1) < ∞ := fun i ↦ by simpa using (hw i).2 1
    have hfin_sh : ∀ i : ι, shiftClock h (w.2 i) (Ioc 0 1) < ∞ := by
      intro i
      have hsub_meas : Measurable (fun u : ℝ≥0 ↦ u - h) := by fun_prop
      have hsub : (fun u : ℝ≥0 ↦ u - h) ⁻¹' Ioc 0 1 ∩ Ioi h ⊆
          Ioc 0 ((⌈h⌉₊ + 1 : ℕ) : ℝ≥0) := by
        rintro u ⟨⟨_, hu1⟩, huh⟩
        refine ⟨(zero_le : (0 : ℝ≥0) ≤ h).trans_lt huh, ?_⟩
        have hle1 : u ≤ h + 1 := tsub_le_iff_left.mp hu1
        have hceil : h + 1 ≤ ((⌈h⌉₊ + 1 : ℕ) : ℝ≥0) := by
          push_cast; exact add_le_add_left (Nat.le_ceil h) 1
        exact hle1.trans hceil
      rw [shiftClock, Measure.map_apply hsub_meas measurableSet_Ioc,
        Measure.restrict_apply (measurableSet_Ioc.preimage hsub_meas)]
      exact (measure_mono hsub).trans_lt ((hw i).2 (⌈h⌉₊ + 1))
    change (fun i ↦ shiftClock h (w.2 i)) ∈ clockStaySet g h x at hstay2
    rw [clockStaySet_iff_forall_Icc g hh1 _ hfin] at hstay1
    rw [clockStaySet_iff_forall_Icc g hh1 _ hfin_sh] at hstay2
    rw [clockStaySet_iff_forall_Icc g hh2 _ hfin]
    intro t ht
    by_cases hth : t ≤ h
    · exact hstay1 t ⟨ht.1, hth⟩
    · have hgt : h < t := lt_of_not_ge hth
      have ht_sub : t - h ∈ Icc (0 : ℝ≥0) h :=
        ⟨zero_le, tsub_le_iff_left.mpr (ht.2.trans (by rw [two_mul]))⟩
      rw [spinHypercubeWalk_def] at hx
      have hsh_walk : (fun i ↦ w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) t) =
          fun i ↦ x i * (-1 : Spin) ^ edgeClockCount (shiftClock h (w.2 i)) (t - h) := by
        ext i
        have hstep := congrFun (shiftWalk_hypercubeWalk hw h (t - h)) i
        have hxi : w.1 i * (-1 : Spin) ^ edgeClockCount (w.2 i) h = x i := congrFun hx i
        rw [add_tsub_cancel_of_le hgt.le] at hstep
        simp only [shiftWalk, walkTransform, spinHypercubeWalk_def] at hstep
        rw [← hxi]
        exact congrArg (fun s : Spin ↦ (s : ℤ)) hstep.symm
      have hgx : g x = g w.1 := hx ▸ (hstay1 h ⟨zero_le, le_rfl⟩)
      rw [hsh_walk]
      exact (hstay2 (t - h) ht_sub).trans hgx
  have hU_sum : ∑ x : ι → Spin, U.real {x} = 1 := by
    rw [← measureReal_iUnion_fintype
      (fun x y hxy ↦ Set.disjoint_singleton.mpr hxy) (fun _ ↦ measurableSet_singleton _)
      (fun _ ↦ measure_ne_top U _),
      Set.iUnion_of_singleton, probReal_univ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → Spin))
    (fun x ↦ Real.sqrt (U.real {x})) (fun x ↦ Real.sqrt (U.real {x}) * p x)
  have hcs_lhs : (∑ x : ι → Spin, Real.sqrt (U.real {x}) * (Real.sqrt (U.real {x}) * p x)) =
      ∑ x : ι → Spin, U.real {x} * p x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
  have hcs_rhs1 : (∑ x : ι → Spin, Real.sqrt (U.real {x}) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt measureReal_nonneg]; exact hU_sum
  have hcs_rhs2 : (∑ x : ι → Spin, (Real.sqrt (U.real {x}) * p x) ^ 2) =
      ∑ x : ι → Spin, P.real (A x ∩ B x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, hAB_indep, hA_eq, hB_eq]; ring
  rw [hsingle_sum, ← hcs_lhs]
  calc (∑ x : ι → Spin, Real.sqrt (U.real {x}) * (Real.sqrt (U.real {x}) * p x)) ^ 2
      ≤ (∑ x : ι → Spin, Real.sqrt (U.real {x}) ^ 2) *
          (∑ x : ι → Spin, (Real.sqrt (U.real {x}) * p x) ^ 2) := hcs
    _ = ∑ x : ι → Spin, P.real (A x ∩ B x) := by rw [hcs_rhs1, one_mul, hcs_rhs2]
    _ ≤ P.real {w | intervalCrossingCount g 0 (2 * h) w = 0} := htwo_ge

private lemma prob_intervalCrossingCount_pow_two_pow_le {ι α : Type*} [Finite ι]
    (g : (ι → Spin) → α) (r : ℕ) :
    ((hypercubeWalkMeasure ι).real
      {w | intervalCrossingCount g 0 (1 / ((2 ^ r : ℕ) : ℝ≥0)) w = 0}) ^ (2 ^ r) ≤
      (hypercubeWalkMeasure ι).real {w | walkCrossingCount g w = 0} := by
  have hstep : ∀ k ≤ r,
      ((hypercubeWalkMeasure ι).real
        {w | intervalCrossingCount g 0 (1 / ((2 ^ r : ℕ) : ℝ≥0)) w = 0}) ^ (2 ^ k) ≤
        (hypercubeWalkMeasure ι).real
          {w | intervalCrossingCount g 0 (((2 ^ k : ℕ) : ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0)) w = 0} := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      let h : ℝ≥0 := ((2 ^ k : ℕ) : ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0)
      have hh2 : 2 * h ≤ 1 := by
        have hpow : (2 : ℝ≥0) * (2 ^ k : ℕ) = ((2 ^ (k + 1) : ℕ) : ℝ≥0) := by
          push_cast; rw [pow_succ']
        have hle_pow : ((2 ^ (k + 1) : ℕ) : ℝ≥0) ≤ ((2 ^ r : ℕ) : ℝ≥0) :=
          Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hk)
        have h2h : 2 * h = ((2 ^ (k + 1) : ℕ) : ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0) := by
          dsimp [h]; rw [← mul_div_assoc, hpow]
        rw [h2h]; exact div_le_one_of_le₀ hle_pow zero_le
      calc ((hypercubeWalkMeasure ι).real
            {w | intervalCrossingCount g 0 (1 / ((2 ^ r : ℕ) : ℝ≥0)) w = 0}) ^ (2 ^ (k + 1))
          = (((hypercubeWalkMeasure ι).real
              {w | intervalCrossingCount g 0 (1 / ((2 ^ r : ℕ) : ℝ≥0)) w = 0}) ^ (2 ^ k)) ^ 2 := by
            rw [pow_succ, pow_mul]
        _ ≤ ((hypercubeWalkMeasure ι).real {w | intervalCrossingCount g 0 h w = 0}) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg measureReal_nonneg _) (ih hk_le) 2
        _ ≤ (hypercubeWalkMeasure ι).real {w | intervalCrossingCount g 0 (2 * h) w = 0} :=
            prob_intervalCrossingCount_sq_le_two_mul g hh2
        _ = (hypercubeWalkMeasure ι).real
              {w | intervalCrossingCount g 0
                (((2 ^ (k + 1) : ℕ) : ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0)) w = 0} := by
            have hpow : (2 : ℝ≥0) * (2 ^ k : ℕ) = ((2 ^ (k + 1) : ℕ) : ℝ≥0) := by
              push_cast; rw [pow_succ']
            have h2h : 2 * h = ((2 ^ (k + 1) : ℕ) : ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0) := by
              dsimp [h]; rw [← mul_div_assoc, hpow]
            rw [h2h]
  have h1 := hstep r le_rfl
  have hdiv1 : (((2 ^ r : ℕ) : ℝ≥0) / ((2 ^ r : ℕ) : ℝ≥0)) = 1 :=
    div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos r)))
  rw [hdiv1] at h1
  simpa only [intervalCrossingCount, walkCrossingCount_def] using h1

/-- Jonasson–Steif zero-crossing characterization: over finite coordinate sets, a sequence $f_n$ is
volatile if and only if $\lim_{n \to \infty} \mathbb{P}[C(f_n) = 0] = 0$. -/
theorem isVolatileSeq_iff_tendsto_walkCrossingCount_eq_zero {ι : ℕ → Type*} [∀ n, Finite (ι n)]
    {α : Type*} {f : ∀ n, (ι n → Spin) → α} :
    IsVolatileSeq f ↔ Filter.Tendsto
      (fun n ↦ (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w = 0})
      Filter.atTop (nhds 0) := by
  rw [isVolatileSeq_def]
  refine ⟨fun hvol ↦ ?_, fun hzero m ↦ ?_⟩
  · simpa only [Nat.le_zero] using hvol 0
  · have hpow_all : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih =>
        calc k + 1 + 2 = (k + 2) + 1 := by omega
          _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih (Nat.one_le_two_pow)
          _ = 2 ^ (k + 1 + 1) := by ring
    let r : ℕ := m + 1
    let K : ℕ := 2 ^ r
    have hK_pos : 0 < K := Nat.two_pow_pos r
    have hK_ne : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    have hm_lt_K : m < K := by
      have hpow := hpow_all m
      dsimp [K, r]
      omega
    let δ : ℝ≥0 := 1 / (K : ℝ≥0)
    have hbound_n : ∀ n : ℕ,
        (hypercubeWalkMeasure (ι n)).real {w | walkCrossingCount (f n) w ≤ m} ≤
          (K : ℝ) * ((hypercubeWalkMeasure (ι n)).real
            {w | walkCrossingCount (f n) w = 0}) ^ ((1 : ℝ) / (K : ℝ)) := by
      intro n
      let P := hypercubeWalkMeasure (ι n)
      have hsub_union : {w : HypercubeWalkSample (ι n) | walkCrossingCount (f n) w ≤ m} ⊆
          {w | w ∉ GoodWalkEvent (ι n)} ∪
            ⋃ j : Fin K, {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
              (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w = 0} := by
        intro w hw
        by_cases hgood : w ∈ GoodWalkEvent (ι n)
        · apply Set.mem_union_right
          by_contra hnone
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnone
          have hge1 : ∀ j ∈ (Finset.univ : Finset (Fin K)),
              1 ≤ intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
                (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w := fun j _ ↦
            Nat.one_le_iff_ne_zero.mpr (hnone j)
          have hsum_ge : K ≤ ∑ j : Fin K,
              intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
                (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w := by
            calc K = ∑ _j : Fin K, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum hge1
          have htele : ∀ k ≤ K,
              (∑ j ∈ Finset.range k,
                intervalCrossingCount (f n) ((j : ℝ≥0) * δ) (((j + 1 : ℕ) : ℝ≥0) * δ) w) ≤
                intervalCrossingCount (f n) 0 ((k : ℝ≥0) * δ) w := by
            intro k hk; induction k with
            | zero =>
              have h0 : intervalCrossingCount (f n) 0 0 w = 0 :=
                (goodWalk_intervalCrossingCount_eq_zero_iff (f n) hgood le_rfl).mpr
                  fun s hs t ht ↦ by
                    have hs0 : s = 0 := le_antisymm hs.2 hs.1
                    have ht0 : t = 0 := le_antisymm ht.2 ht.1
                    subst hs0 ht0; rfl
              simp [h0]
            | succ k ih =>
              rw [Finset.sum_range_succ]
              have hadd := goodWalk_intervalCrossingCount_add_le (f n) hgood
                (zero_le : (0 : ℝ≥0) ≤ (k : ℝ≥0) * δ)
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) zero_le)
              exact (Nat.add_le_add_right (ih (Nat.le_of_succ_le hk)) _).trans hadd
          have hK_eq : (K : ℝ≥0) * δ = 1 := mul_one_div_cancel hK_ne
          have hsum_le : (∑ j : Fin K,
              intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
                (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w) ≤ walkCrossingCount (f n) w := by
            rw [Finset.sum_fin_eq_sum_range]
            have hconv : (∑ x ∈ Finset.range K, if _ : x < K then
                intervalCrossingCount (f n) ((x : ℝ≥0) * δ) (((x + 1 : ℕ) : ℝ≥0) * δ) w else 0) =
                ∑ x ∈ Finset.range K,
                  intervalCrossingCount (f n) ((x : ℝ≥0) * δ) (((x + 1 : ℕ) : ℝ≥0) * δ) w :=
              Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
            rw [hconv]
            have h1 := htele K le_rfl
            rw [hK_eq] at h1
            simpa only [intervalCrossingCount, walkCrossingCount_def] using h1
          have hw' : walkCrossingCount (f n) w ≤ m := hw
          omega
        · exact Set.mem_union_left _ hgood
      have hnull : P.real {w | w ∉ GoodWalkEvent (ι n)} = 0 := by
        rw [measureReal_eq_zero_iff]
        simpa [ae_iff] using goodWalkEvent_ae (ι := ι n)
      have hshift_eq : ∀ j : Fin K,
          P.real {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
            (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w = 0} =
            P.real {w | intervalCrossingCount (f n) 0 δ w = 0} := by
        intro j
        have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hK_pos) zero_le
        have hstep_eq : (((j.1 + 1 : ℕ) : ℝ≥0) * δ) = (j.1 : ℝ≥0) * δ + δ := by
          push_cast; ring
        rw [hstep_eq]
        let Target : Set (HypercubeWalkSample (ι n)) :=
          {w | w.2 ∈ clockStaySet (f n) δ w.1}
        have hTarget_meas : MeasurableSet Target := by
          let _ : Fintype (ι n) := Fintype.ofFinite (ι n)
          have heq : Target = ⋃ y : ι n → Spin, ({y} ×ˢ clockStaySet (f n) δ y) := by
            ext w; simp [Target, eq_comm]
          rw [heq]
          exact MeasurableSet.iUnion fun y ↦
            (measurableSet_singleton y).prod (measurableSet_clockStaySet (f n) δ y)
        have hae : {w : HypercubeWalkSample (ι n) |
            intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ) ((j.1 : ℝ≥0) * δ + δ) w = 0} =ᵐ[P]
            {w | shiftWalk ((j.1 : ℝ≥0) * δ) w ∈ Target} := by
          have hae_sh : ∀ᵐ w ∂P, shiftWalk ((j.1 : ℝ≥0) * δ) w ∈ GoodWalkEvent (ι n) := by
            have h1 := goodWalkEvent_ae (ι := ι n)
            rw [← map_shiftWalk ((j.1 : ℝ≥0) * δ)] at h1
            exact ae_of_ae_map (measurable_shiftWalk _).aemeasurable h1
          filter_upwards [goodWalkEvent_ae, hae_sh] with w hw hw_sh
          simp only [shiftWalk_intervalCrossingCount (f n) hw]
          exact intervalCrossingCount_eq_zero_iff_clockStaySet (f n) hδ1 hw_sh
        have hcongr : P.real {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
            ((j.1 : ℝ≥0) * δ + δ) w = 0} =
            P.real {w | shiftWalk ((j.1 : ℝ≥0) * δ) w ∈ Target} :=
          measureReal_congr hae
        change P.real {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
          ((j.1 : ℝ≥0) * δ + δ) w = 0} = P.real {w | intervalCrossingCount (f n) 0 δ w = 0}
        rw [hcongr]
        change P.real (shiftWalk ((j.1 : ℝ≥0) * δ) ⁻¹' Target) =
          P.real {w | intervalCrossingCount (f n) 0 δ w = 0}
        rw [← map_measureReal_apply (measurable_shiftWalk _) hTarget_meas,
          map_shiftWalk, prob_intervalCrossingCount_eq_zero (f n) hδ1]
      have hpow_le := prob_intervalCrossingCount_pow_two_pow_le (f n) r
      have hrpow_le : P.real {w | intervalCrossingCount (f n) 0 δ w = 0} ≤
          (P.real {w | walkCrossingCount (f n) w = 0}) ^ ((1 : ℝ) / (K : ℝ)) := by
        have h1 := Real.rpow_le_rpow (pow_nonneg measureReal_nonneg _) hpow_le
          (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg,
          Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel (Nat.cast_ne_zero.mpr hK_pos.ne'),
          Real.rpow_one] at h1
        dsimp [P, δ, K] at h1 ⊢
        push_cast at h1 ⊢
        exact h1
      calc P.real {w | walkCrossingCount (f n) w ≤ m}
          ≤ P.real ({w | w ∉ GoodWalkEvent (ι n)} ∪
              ⋃ j : Fin K, {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
                (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w = 0}) := measureReal_mono hsub_union
        _ ≤ P.real {w | w ∉ GoodWalkEvent (ι n)} +
              P.real (⋃ j : Fin K, {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
                (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w = 0}) := measureReal_union_le _ _
        _ ≤ 0 + ∑ j : Fin K, P.real {w | intervalCrossingCount (f n) ((j.1 : ℝ≥0) * δ)
              (((j.1 + 1 : ℕ) : ℝ≥0) * δ) w = 0} := by
            rw [hnull]; gcongr; exact measureReal_iUnion_fintype_le _
        _ = (K : ℝ) * P.real {w | intervalCrossingCount (f n) 0 δ w = 0} := by
            simp_rw [hshift_eq]; simp
        _ ≤ (K : ℝ) * (P.real {w | walkCrossingCount (f n) w = 0}) ^ ((1 : ℝ) / (K : ℝ)) := by
            gcongr
    have hrpow_tendsto : Filter.Tendsto
        (fun n ↦ (K : ℝ) * ((hypercubeWalkMeasure (ι n)).real
          {w | walkCrossingCount (f n) w = 0}) ^ ((1 : ℝ) / (K : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun n ↦ ((hypercubeWalkMeasure (ι n)).real
            {w | walkCrossingCount (f n) w = 0}) ^ ((1 : ℝ) / (K : ℝ)))
          Filter.atTop (nhds ((0 : ℝ) ^ ((1 : ℝ) / (K : ℝ)))) :=
        hzero.rpow_const (Or.inr (by positivity))
      rw [Real.zero_rpow (by positivity)] at h1
      simpa using tendsto_const_nhds.mul h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_tendsto
      (fun _ ↦ measureReal_nonneg) hbound_n

end WalkHelpers

end PaperLib.ProbabilityTheory
