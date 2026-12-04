/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.CountableQMatrix
public import PaperLib.Probability.MarkovProcess.JumpChainPath
public import PaperLib.Probability.MarkovProcess.MinimalTransition

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Finite-Time Marginals of Countable-State Continuous-Time Markov Chains

This module identifies the one-dimensional finite-time marginals of the canonical jump-chain path
measure `ProbabilityTheory.QMatrix.ctmcLaw` on `ProbabilityTheory.CTMCPath S` with the minimal
transition kernel `ProbabilityTheory.QMatrix.transProbENN` and its real-valued counterpart
`ProbabilityTheory.QMatrix.transProb`.

## Main declarations

* `ProbabilityTheory.QMatrix.ctmcLaw_eval_eq_transProbENN`:
  `Q.ctmcLaw (some x) {ω | ω t = some y} = Q.transProbENN t x y`.
* `ProbabilityTheory.QMatrix.ctmcLaw_eval_eq_ofReal_transProb`:
  `Q.ctmcLaw (some x) {ω | ω t = some y} = ENNReal.ofReal (Q.transProb t x y)`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.QMatrix

section FiniteMarginals

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

private def jumpAtStepEvent (n : ℕ) (t : ℝ≥0) (y : S) : Set (ℕ → ℝ≥0∞ × Option S) :=
  {h | ∃ k ≤ n, jumpSeqJumpTime h k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < jumpSeqJumpTime h (k + 1) ∧
    (∀ j ≤ k, (h j).2 ≠ none) ∧ (h k).2 = some y}

private def tailAtStepEvent (z : S) (n : ℕ) (s : ℝ≥0) (y : S) : Set (ℕ → ℝ≥0∞ × Option S) :=
  {h' | (z = y ∧ (s : ℝ≥0∞) < (h' 0).1) ∨
    ∃ m ≤ n, jumpSeqJumpTime (fun i ↦ if i = 0 then (0, some z) else h' (i - 1)) (m + 1) ≤
      (s : ℝ≥0∞) ∧
      (s : ℝ≥0∞) < jumpSeqJumpTime (fun i ↦ if i = 0 then (0, some z) else h' (i - 1)) (m + 2) ∧
      (∀ j ≤ m, (h' j).2 ≠ none) ∧ (h' m).2 = some y}

private def prependZero (z : S) (h' : ℕ → ℝ≥0∞ × Option S) : ℕ → ℝ≥0∞ × Option S :=
  fun i ↦ if i = 0 then (0, some z) else h' (i - 1)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_prependZero (z : S) : Measurable (prependZero (S := S) z) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp [prependZero]
  · simp only [prependZero, hi, ↓reduceIte]
    exact measurable_pi_apply (i - 1)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma shift_prependZero (z : S) (h' : ℕ → ℝ≥0∞ × Option S) :
    (fun i ↦ prependZero z h' (i + 1)) = h' := by
  funext i
  simp [prependZero]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpAtStepEvent_prependZero_iff (z : S) (n : ℕ) (s : ℝ≥0) (y : S)
    (h' : ℕ → ℝ≥0∞ × Option S) :
    prependZero z h' ∈ jumpAtStepEvent (n + 1) s y ↔ h' ∈ tailAtStepEvent z n s y := by
  simp only [jumpAtStepEvent, tailAtStepEvent, prependZero, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, h1, h2, h3, h4⟩
    rcases k with _ | m
    · left
      simp only [jumpSeqJumpTime_succ, jumpSeqJumpTime_zero, zero_add, ↓reduceIte] at h2 h4
      exact ⟨Option.some.inj h4, h2⟩
    · right
      refine ⟨m, by omega, h1, h2, fun j hj ↦ ?_, by simpa using h4⟩
      simpa using h3 (j + 1) (by omega)
  · rintro (⟨rfl, hlt⟩ | ⟨m, hm, h1, h2, h3, h4⟩)
    · refine ⟨0, Nat.zero_le (n + 1), by simp, ?_, ?_, rfl⟩
      · simpa only [prependZero, jumpSeqJumpTime_succ, jumpSeqJumpTime_zero, zero_add,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] using hlt
      · intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; simp
    · refine ⟨m + 1, by omega, h1, h2, fun j hj ↦ ?_, by simpa using h4⟩
      rcases j with _ | j
      · simp
      · simpa using h3 j (by omega)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_jumpSeqJumpTime (m : ℕ) :
    Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ jumpSeqJumpTime h m) := by
  induction m with
  | zero =>
      simp only [jumpSeqJumpTime_zero]
      exact measurable_const
  | succ m ih =>
      simp_rw [jumpSeqJumpTime_succ]
      exact ih.add (measurable_fst.comp (measurable_pi_apply (m + 1)))

omit [Countable S] in
private lemma measurableSet_jumpAtStepEvent (n : ℕ) (t : ℝ≥0) (y : S) :
    MeasurableSet (jumpAtStepEvent n t y) := by
  have heq : jumpAtStepEvent n t y =
      ⋃ k ∈ Finset.range (n + 1),
        ({h | jumpSeqJumpTime h k ≤ t} ∩
          {h | (t : ℝ≥0∞) < jumpSeqJumpTime h (k + 1)} ∩
          (⋂ j ∈ Finset.range (k + 1), {h | (h j).2 ≠ none}) ∩
          {h | (h k).2 = some y}) := by
    ext h
    simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    exact ⟨fun ⟨k, hk, h1, h2, h3, h4⟩ ↦ ⟨k, hk, h1, h2, h3, h4⟩,
      fun ⟨k, hk, h1, h2, h3, h4⟩ ↦ ⟨k, hk, h1, h2, h3, h4⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  have hsing : ∀ a : Option S, MeasurableSet ({a} : Set (Option S)) := fun a ↦ by
    cases a with
    | none => exact Option.measurableSet_none
    | some w =>
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton w)
  refine (((measurableSet_le (measurable_jumpSeqJumpTime k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_jumpSeqJumpTime (k + 1)))).inter ?_).inter
    ((hsing (some y)).preimage (measurable_snd.comp (measurable_pi_apply k)))
  exact Finset.measurableSet_biInter _ fun j _ ↦
    (Option.measurableSet_none.preimage (measurable_snd.comp (measurable_pi_apply j))).compl

omit [Countable S] in
private lemma measurableSet_tailAtStepEvent (z : S) (n : ℕ) (s : ℝ≥0) (y : S) :
    MeasurableSet (tailAtStepEvent z n s y) := by
  have heq : tailAtStepEvent z n s y = prependZero z ⁻¹' jumpAtStepEvent (n + 1) s y := by
    ext h'
    exact (jumpAtStepEvent_prependZero_iff z n s y h').symm
  rw [heq]
  exact (measurableSet_jumpAtStepEvent (n + 1) s y).preimage (measurable_prependZero z)

private lemma jumpSeqLaw_jumpAtStepEvent_eq_tail (z : S) (n : ℕ) (s : ℝ≥0) (y : S) :
    Q.jumpSeqLaw (some z) (jumpAtStepEvent (n + 1) s y) =
      ((Q.jumpSeqLaw (some z)).map (fun h i ↦ h (i + 1))) (tailAtStepEvent z n s y) := by
  have hshift_m : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i ↦ h (i + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1)
  rw [Measure.map_apply hshift_m (measurableSet_tailAtStepEvent z n s y)]
  refine measure_congr ?_
  filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some z)] with h h0_eq
  have hpre : prependZero z (fun i ↦ h (i + 1)) = h := by
    funext i
    rcases i with _ | i
    · simp [prependZero, h0_eq]
    · simp [prependZero]
  have hmem : (fun i ↦ h (i + 1)) ∈ tailAtStepEvent z n s y ↔ h ∈ jumpAtStepEvent (n + 1) s y := by
    rw [← jumpAtStepEvent_prependZero_iff, hpre]
  exact hmem.symm

private lemma markovChainLaw_dirac_shift_one (u : ℝ≥0∞) (w : Option S) :
    (markovChainLaw (Measure.dirac (u, w)) Q.jumpHoldKernel).map (fun h i ↦ h (i + 1)) =
      (Q.jumpSeqLaw w).map (fun h i ↦ h (i + 1)) := by
  have hshift_eq :
      (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i ↦ h (i + 1)) =
        (shift (ℝ≥0∞ × Option S))^[1] := by
    funext h i; simp
  rw [jumpSeqLaw_def, hshift_eq,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac (u, w)) Q.jumpHoldKernel 1,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac (0, w)) Q.jumpHoldKernel 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)]
  simp [QMatrix.jumpHoldKernel_apply]

private lemma jumpSeqLaw_jumpAtStepEvent_zero (t : ℝ≥0) (x y : S) :
    Q.jumpSeqLaw (some x) (jumpAtStepEvent 0 t y) = Q.transProbStep 0 t x y := by
  classical
  rw [Q.transProbStep_zero]
  have hae : jumpAtStepEvent 0 t y =ᵐ[Q.jumpSeqLaw (some x)]
      if x = y then {h | (t : ℝ≥0∞) < (h 1).1} else ∅ := by
    filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)] with h h0_eq
    by_cases hxy : x = y
    · subst hxy
      simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Nat.le_zero, ↓reduceIte]
      constructor
      · rintro ⟨k, hk, _, h2, _, _⟩
        obtain rfl : k = 0 := hk
        simpa using h2
      · intro hlt
        exact ⟨0, rfl, by simp, by simpa using hlt,
          fun j hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; simp [h0_eq],
          by simp [h0_eq]⟩
    · simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Nat.le_zero, hxy, ↓reduceIte,
        Set.mem_empty_iff_false]
      simp only [iff_false, not_exists, not_and]
      intro k hk
      obtain rfl : k = 0 := hk
      intro _ _ _ h4
      simp [h0_eq, hxy] at h4
  rw [measure_congr hae]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hpre : {h : ℕ → ℝ≥0∞ × Option S | (t : ℝ≥0∞) < (h 1).1} =
        (fun h ↦ h 1) ⁻¹' (Set.Ioi (t : ℝ≥0∞) ×ˢ Set.univ) := by
      ext h; simp
    have hm1 : MeasurableSet (Set.Ioi (t : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have hstep1 : (Q.jumpSeqLaw (some x)).map (fun h ↦ h 1) =
        (Q.holdMeasure x).prod (Q.jumpStateMeasure x) := by
      rw [jumpSeqLaw_def,
        Measure.markovChainLaw_map_eval (Measure.dirac (0, some x)) Q.jumpHoldKernel 1,
        pow_one, Measure.dirac_bind (Kernel.measurable _)]
      simp [QMatrix.jumpHoldKernel_apply]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hm1, hstep1, Measure.prod_prod,
      measure_univ, mul_one, Q.holdMeasure_Ioi_coe x t]
  · simp [hxy]

private lemma jumpSeqLaw_jumpAtStepEvent (n : ℕ) (t : ℝ≥0) (x y : S) :
    Q.jumpSeqLaw (some x) (jumpAtStepEvent n t y) = Q.transProbStep n t x y := by
  induction n generalizing t x with
  | zero => exact Q.jumpSeqLaw_jumpAtStepEvent_zero t x y
  | succ n ih =>
      classical
      rw [Q.transProbStep_succ]
      have hsplit : jumpAtStepEvent (n + 1) t y =
          jumpAtStepEvent 0 t y ∪
            {h | ∃ m ≤ n, jumpSeqJumpTime h (m + 1) ≤ (t : ℝ≥0∞) ∧
              (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 2) ∧
              (∀ j ≤ m + 1, (h j).2 ≠ none) ∧ (h (m + 1)).2 = some y} := by
        ext h
        simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨k, hk, h1, h2, h3, h4⟩
          rcases k with _ | m
          · exact Or.inl ⟨0, le_rfl, h1, h2, h3, h4⟩
          · exact Or.inr ⟨m, Nat.succ_le_succ_iff.mp hk, h1, h2, h3, h4⟩
        · rintro (⟨k, hk, h1, h2, h3, h4⟩ | ⟨m, hm, h1, h2, h3, h4⟩)
          · exact ⟨k, hk.trans (Nat.zero_le _), h1, h2, h3, h4⟩
          · exact ⟨m + 1, Nat.succ_le_succ hm, h1, h2, h3, h4⟩
      have hdisj : Disjoint (jumpAtStepEvent 0 t y)
          {h | ∃ m ≤ n, jumpSeqJumpTime h (m + 1) ≤ (t : ℝ≥0∞) ∧
            (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 2) ∧
            (∀ j ≤ m + 1, (h j).2 ≠ none) ∧ (h (m + 1)).2 = some y} := by
        rw [Set.disjoint_left]
        rintro h ⟨k, hk, _, h2, _, _⟩ ⟨m, _, h1', _, _, _⟩
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        have hle := (jumpSeqJumpTime_mono h (Nat.succ_le_succ (Nat.zero_le m))).trans h1'
        exact absurd h2 (not_lt.mpr hle)
      have hm_tail : MeasurableSet
          {h : ℕ → ℝ≥0∞ × Option S | ∃ m ≤ n, jumpSeqJumpTime h (m + 1) ≤ (t : ℝ≥0∞) ∧
            (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 2) ∧
            (∀ j ≤ m + 1, (h j).2 ≠ none) ∧ (h (m + 1)).2 = some y} := by
        have hdiff :
            {h : ℕ → ℝ≥0∞ × Option S | ∃ m ≤ n, jumpSeqJumpTime h (m + 1) ≤ (t : ℝ≥0∞) ∧
              (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 2) ∧
              (∀ j ≤ m + 1, (h j).2 ≠ none) ∧ (h (m + 1)).2 = some y} =
            jumpAtStepEvent (n + 1) t y \ jumpAtStepEvent 0 t y := by
          rw [hsplit, Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.mp hdisj).subset]
        rw [hdiff]
        exact (measurableSet_jumpAtStepEvent (n + 1) t y).diff
          (measurableSet_jumpAtStepEvent 0 t y)
      rw [hsplit, measure_union hdisj hm_tail]
      congr 1
      · have h0 := Q.jumpSeqLaw_jumpAtStepEvent_zero t x y
        rw [Q.transProbStep_zero] at h0
        exact h0
      · let E : Set ((ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S)) :=
          {q | q.1.1 ≤ (t : ℝ≥0∞) ∧ ∃ z : S, q.1.2 = some z ∧
            q.2 ∈ jumpAtStepEvent n (t - q.1.1.toNNReal) y}
        have hE_meas : MeasurableSet E := by
          have heq : E =
              ({q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) | q.1.1 ≤ t}) ∩
                ⋃ z : S, ({q | q.1.2 = some z} ∩
                  {q | q.2 ∈ jumpAtStepEvent n (t - q.1.1.toNNReal) y}) := by
            ext q
            simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
          rw [heq]
          refine (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter ?_
          refine MeasurableSet.iUnion fun z ↦ ?_
          have hsing : MeasurableSet ({some z} : Set (Option S)) := by
            simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
              (measurableSet_singleton z)
          refine (hsing.preimage (measurable_snd.comp measurable_fst)).inter ?_
          have heq2 :
              {q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) |
                q.2 ∈ jumpAtStepEvent n (t - q.1.1.toNNReal) y} =
              ⋃ k ∈ Finset.range (n + 1),
                ({q | jumpSeqJumpTime q.2 k ≤ ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞)} ∩
                  {q | ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞) < jumpSeqJumpTime q.2 (k + 1)} ∩
                  (⋂ j ∈ Finset.range (k + 1), {q | (q.2 j).2 ≠ none}) ∩
                  {q | (q.2 k).2 = some y}) := by
            ext q
            simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
              Nat.lt_succ_iff, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
            exact ⟨fun ⟨k, hk, h1, h2, h3, h4⟩ ↦ ⟨k, hk, h1, h2, h3, h4⟩,
              fun ⟨k, hk, h1, h2, h3, h4⟩ ↦ ⟨k, hk, h1, h2, h3, h4⟩⟩
          rw [heq2]
          refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
          have hm_rem : Measurable
              (fun q : (ℝ≥0∞ × Option S) × (ℕ → ℝ≥0∞ × Option S) ↦
                ((t - q.1.1.toNNReal : ℝ≥0) : ℝ≥0∞)) := by
            refine measurable_coe_nnreal_ennreal.comp ?_
            exact measurable_const.sub (ENNReal.measurable_toNNReal.comp
              (measurable_fst.comp measurable_fst))
          have hsing_y : MeasurableSet ({some y} : Set (Option S)) := by
            simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
              (measurableSet_singleton y)
          refine (((measurableSet_le ((measurable_jumpSeqJumpTime k).comp measurable_snd)
            hm_rem).inter
            (measurableSet_lt hm_rem
              ((measurable_jumpSeqJumpTime (k + 1)).comp measurable_snd))).inter ?_).inter
            (hsing_y.preimage
              (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)))
          exact Finset.measurableSet_biInter _ fun j _ ↦
            (Option.measurableSet_none.preimage
              (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))).compl
        have hae_tail :
            {h : ℕ → ℝ≥0∞ × Option S | ∃ m ≤ n, jumpSeqJumpTime h (m + 1) ≤ (t : ℝ≥0∞) ∧
              (t : ℝ≥0∞) < jumpSeqJumpTime h (m + 2) ∧
              (∀ j ≤ m + 1, (h j).2 ≠ none) ∧ (h (m + 1)).2 = some y} =ᵐ[Q.jumpSeqLaw (some x)]
            (fun h ↦ (h 1, fun i ↦ h (i + 1))) ⁻¹' E := by
          filter_upwards [Q.ctmcLaw_jumpSeq_ae_eval_zero (some x)] with h h0_eq
          simp only [E, jumpAtStepEvent, Set.mem_ofPred_eq, Set.mem_preimage]
          constructor
          · rintro ⟨m, hm, h1, h2, h3, h4⟩
            have h1_ne_none : (h 1).2 ≠ none := h3 1 (Nat.le_add_left 1 m)
            obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp h1_ne_none
            have hj1 : jumpSeqJumpTime h 1 = (h 1).1 := by simp
            have hu_le : (h 1).1 ≤ (t : ℝ≥0∞) :=
              hj1 ▸ (jumpSeqJumpTime_mono h (Nat.le_add_left 1 m)).trans h1
            have hu_ne_top : (h 1).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu_le
            have hu_coe : ((h 1).1.toNNReal : ℝ≥0∞) = (h 1).1 := ENNReal.coe_toNNReal hu_ne_top
            have hu_nn : (h 1).1.toNNReal ≤ t := ENNReal.coe_le_coe.mp (hu_coe.symm ▸ hu_le)
            have hshift_time : ∀ r : ℕ,
                jumpSeqJumpTime h (r + 1) = (h 1).1 + jumpSeqJumpTime (fun i ↦ h (i + 1)) r := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr => rw [jumpSeqJumpTime_succ, ihr, jumpSeqJumpTime_succ, add_assoc]
            refine ⟨hu_le, z, hz, m, hm, ?_, ?_, ?_, h4⟩
            · rw [hshift_time m] at h1
              rw [ENNReal.coe_sub]
              exact (ENNReal.add_le_add_iff_left hu_ne_top).mp
                (by simpa [hu_coe, add_tsub_cancel_of_le hu_le] using h1)
            · rw [hshift_time (m + 1)] at h2
              rw [ENNReal.coe_sub]
              exact (ENNReal.add_lt_add_iff_left hu_ne_top).mp
                (by simpa [hu_coe, add_tsub_cancel_of_le hu_le] using h2)
            · intro j hj; exact h3 (j + 1) (Nat.succ_le_succ hj)
          · rintro ⟨hu_le, z, _, m, hm, h1, h2, h3, h4⟩
            have hu_ne_top : (h 1).1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu_le
            have hu_coe : ((h 1).1.toNNReal : ℝ≥0∞) = (h 1).1 := ENNReal.coe_toNNReal hu_ne_top
            have hu_nn : (h 1).1.toNNReal ≤ t := ENNReal.coe_le_coe.mp (hu_coe.symm ▸ hu_le)
            have hshift_time : ∀ r : ℕ,
                jumpSeqJumpTime h (r + 1) = (h 1).1 + jumpSeqJumpTime (fun i ↦ h (i + 1)) r := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr => rw [jumpSeqJumpTime_succ, ihr, jumpSeqJumpTime_succ, add_assoc]
            refine ⟨m, hm, ?_, ?_, ?_, h4⟩
            · rw [hshift_time m]
              calc (h 1).1 + jumpSeqJumpTime (fun i ↦ h (i + 1)) m
                  ≤ (h 1).1 + ((t - (h 1).1.toNNReal : ℝ≥0) : ℝ≥0∞) := by gcongr
                _ = (((h 1).1.toNNReal + (t - (h 1).1.toNNReal) : ℝ≥0) : ℝ≥0∞) := by
                    rw [ENNReal.coe_add, hu_coe]
                _ = (t : ℝ≥0∞) := by rw [add_tsub_cancel_of_le hu_nn]
            · rw [hshift_time (m + 1)]
              calc (t : ℝ≥0∞)
                  = (((h 1).1.toNNReal + (t - (h 1).1.toNNReal) : ℝ≥0) : ℝ≥0∞) := by
                    rw [add_tsub_cancel_of_le hu_nn]
                _ = (h 1).1 + ((t - (h 1).1.toNNReal : ℝ≥0) : ℝ≥0∞) := by
                    rw [ENNReal.coe_add, hu_coe]
                _ < (h 1).1 + jumpSeqJumpTime (fun i ↦ h (i + 1)) (m + 1) :=
                    ENNReal.add_lt_add_left hu_ne_top h2
            · intro j hj
              rcases j with _ | j
              · simp [h0_eq]
              · exact h3 j (Nat.succ_le_succ_iff.mp hj)
        have hm_pair : Measurable
            (fun h : ℕ → ℝ≥0∞ × Option S ↦ (h 1, fun i ↦ h (i + 1))) :=
          (measurable_pi_apply 1).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1))
        have hcomp_eq :
            (markovChainLaw (Measure.dirac (0, some x)) Q.jumpHoldKernel).map
              (fun h ↦ (h 1, fun i ↦ h (i + 1))) =
            ((markovChainLaw (Measure.dirac (0, some x)) Q.jumpHoldKernel).map (fun h ↦ h 1)) ⊗ₘ
              Q.jumpHoldKernel.markovChainKernel := by
          refine Measure.ext_prod fun {A B} hA hB ↦ ?_
          let A₂ : Set (Fin 2 → ℝ≥0∞ × Option S) :=
            Set.pi Set.univ fun i : Fin 2 ↦ if i = 1 then A else Set.univ
          have hA₂ : MeasurableSet A₂ :=
            MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp [hA]
          have hA_pre : (fun h : ℕ → ℝ≥0∞ × Option S ↦ h 1) ⁻¹' A =
              (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin 2 ↦ h i.1) ⁻¹' A₂ := by
            ext h; simp [A₂]
          have hfib : (fun h : ℕ → ℝ≥0∞ × Option S ↦ (h 1, fun i ↦ h (i + 1))) ⁻¹' (A ×ˢ B) =
              ((shift (ℝ≥0∞ × Option S))^[1]) ⁻¹' B ∩
                (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i : Fin 2 ↦ h i.1) ⁻¹' A₂ := by
            rw [← hA_pre]
            ext h
            change h 1 ∈ A ∧ (fun i ↦ h (i + 1)) ∈ B ↔
              (shift (ℝ≥0∞ × Option S) h) ∈ B ∧ h 1 ∈ A
            have hs : shift (ℝ≥0∞ × Option S) h = fun i ↦ h (i + 1) := rfl
            rw [hs, and_comm]
          rw [Measure.map_apply hm_pair (hA.prod hB), Measure.compProd_apply_prod hA hB,
            setLIntegral_map hA (Kernel.measurable_coe _ hB) (measurable_pi_apply 1), hfib,
            ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate 1)),
            ← Measure.map_apply (measurable_shift_iterate 1) hB,
            Measure.markovChainLaw_restrict_map_shift_iterate
              (Measure.dirac (0, some x)) Q.jumpHoldKernel 1 hA₂,
            Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hB (Kernel.aemeasurable _),
            lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply 1), hA_pre]
        rw [measure_congr hae_tail, ← Measure.map_apply hm_pair hE_meas, jumpSeqLaw_def,
          hcomp_eq, Measure.compProd_apply hE_meas]
        have hstep1 :
            (markovChainLaw (Measure.dirac (0, some x)) Q.jumpHoldKernel).map (fun h ↦ h 1) =
              (Q.holdMeasure x).prod (Q.jumpStateMeasure x) := by
          rw [Measure.markovChainLaw_map_eval (Measure.dirac (0, some x)) Q.jumpHoldKernel 1,
            pow_one, Measure.dirac_bind (Kernel.measurable _)]
          simp [QMatrix.jumpHoldKernel_apply]
        rw [hstep1, lintegral_prod]
        swap
        · exact
            (Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left hE_meas).aemeasurable
        have hinner_eq : ∀ u : ℝ≥0∞,
            (∫⁻ w : Option S,
              Q.jumpHoldKernel.markovChainKernel (u, w) {h' | ((u, w), h') ∈ E}
                ∂(Q.jumpStateMeasure x)) =
            if u ≤ (t : ℝ≥0∞) then
              ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                Q.transProbStep n (t - u.toNNReal) z y
            else 0 := by
          intro u
          by_cases hut : u ≤ (t : ℝ≥0∞)
          · simp only [hut, ↓reduceIte]
            rw [← lintegral_add_compl _ Option.measurableSet_none]
            have hnone_e : {h' | ((u, (none : Option S)), h') ∈ E} = ∅ := by
              ext h'; simp [E]
            have hnone_int :
                (∫⁻ w in ({none} : Set (Option S)),
                  Q.jumpHoldKernel.markovChainKernel (u, w) {h' | ((u, w), h') ∈ E}
                    ∂(Q.jumpStateMeasure x)) = 0 := by
              refine setLIntegral_eq_zero Option.measurableSet_none fun w hw ↦ ?_
              rw [Set.mem_singleton_iff] at hw
              subst hw
              simp [hnone_e]
            have hsing_some : ∀ z : S, MeasurableSet ({some z} : Set (Option S)) := fun z ↦ by
              simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
                (measurableSet_singleton z)
            have hcompl_eq : ({none} : Set (Option S))ᶜ =
                ⋃ z : S, ({some z} : Set (Option S)) := by
              ext w; cases w <;> simp
            have hdisj_some :
                Pairwise (Function.onFun Disjoint fun z : S ↦ ({some z} : Set (Option S))) :=
              fun z₁ z₂ hne ↦ Set.disjoint_singleton.mpr ((Option.some_injective S).ne hne)
            rw [hnone_int, zero_add, hcompl_eq,
              lintegral_iUnion (fun z ↦ hsing_some z) hdisj_some]
            refine tsum_congr fun z ↦ ?_
            have hm_w : Measurable
                (fun w : Option S ↦
                  Q.jumpHoldKernel.markovChainKernel (u, w) {h' | ((u, w), h') ∈ E}) :=
              (Q.jumpHoldKernel.markovChainKernel.measurable_kernel_prodMk_left hE_meas).comp
                (measurable_const.prodMk measurable_id)
            rw [Measure.restrict_singleton, lintegral_smul_measure,
              lintegral_dirac' _ hm_w]
            congr 1
            have hslice : {h' | ((u, some z), h') ∈ E} =
                jumpAtStepEvent n (t - u.toNNReal) y := by
              ext h'; simp [E, hut]
            rw [hslice, Kernel.markovChainKernel_apply]
            rcases n with _ | m
            · -- `n = 0`: `jumpAtStepEvent 0` only depends on `(h 0).2` and `(h 1).1`.
              have h0_ae : ∀ᵐ h ∂(markovChainLaw (Measure.dirac (u, some z)) Q.jumpHoldKernel),
                  h 0 = (u, some z) := by
                have hm0 : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ h 0) := measurable_pi_apply 0
                have hsing : MeasurableSet ({(u, some z)} : Set (ℝ≥0∞ × Option S)) := by
                  rw [← Set.singleton_prod_singleton]
                  exact (measurableSet_singleton u).prod (hsing_some z)
                have hpre0 : {h : ℕ → ℝ≥0∞ × Option S | ¬ h 0 = (u, some z)} =
                    (fun h ↦ h 0) ⁻¹' {(u, some z)}ᶜ := rfl
                rw [ae_iff, hpre0, ← Measure.map_apply hm0 hsing.compl,
                  markovChainLaw_map_eval_zero (Measure.dirac (u, some z)) Q.jumpHoldKernel,
                  Measure.dirac_apply' _ hsing.compl]
                simp
              have hae0 : jumpAtStepEvent 0 (t - u.toNNReal) y =ᵐ[
                  markovChainLaw (Measure.dirac (u, some z)) Q.jumpHoldKernel]
                  if z = y then {h | ((t - u.toNNReal : ℝ≥0) : ℝ≥0∞) < (h 1).1} else ∅ := by
                filter_upwards [h0_ae] with h h0_eq
                by_cases hzy : z = y
                · subst hzy
                  simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Nat.le_zero, ↓reduceIte]
                  constructor
                  · rintro ⟨k, hk, _, h2, _, _⟩
                    obtain rfl : k = 0 := hk
                    simpa using h2
                  · intro hlt
                    exact ⟨0, rfl, by simp, by simpa using hlt,
                      fun j hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; simp [h0_eq],
                      by simp [h0_eq]⟩
                · simp only [jumpAtStepEvent, Set.mem_ofPred_eq, Nat.le_zero, hzy, ↓reduceIte,
                    Set.mem_empty_iff_false]
                  simp only [iff_false, not_exists, not_and]
                  intro k hk
                  obtain rfl : k = 0 := hk
                  intro _ _ _ h4
                  simp [h0_eq, hzy] at h4
              rw [measure_congr hae0]
              by_cases hzy : z = y
              · subst hzy
                simp only [↓reduceIte, Q.transProbStep_zero]
                have hpre : {h : ℕ → ℝ≥0∞ × Option S |
                    ((t - u.toNNReal : ℝ≥0) : ℝ≥0∞) < (h 1).1} =
                    (fun h ↦ h 1) ⁻¹'
                      (Set.Ioi ((t - u.toNNReal : ℝ≥0) : ℝ≥0∞) ×ˢ Set.univ) := by
                  ext h; simp
                have hm1 : MeasurableSet
                    (Set.Ioi ((t - u.toNNReal : ℝ≥0) : ℝ≥0∞) ×ˢ (Set.univ : Set (Option S))) :=
                  measurableSet_Ioi.prod MeasurableSet.univ
                have hstep1 :
                    (markovChainLaw (Measure.dirac (u, some z)) Q.jumpHoldKernel).map
                      (fun h ↦ h 1) = (Q.holdMeasure z).prod (Q.jumpStateMeasure z) := by
                  rw [Measure.markovChainLaw_map_eval
                    (Measure.dirac (u, some z)) Q.jumpHoldKernel 1,
                    pow_one, Measure.dirac_bind (Kernel.measurable _)]
                  simp [QMatrix.jumpHoldKernel_apply]
                rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hm1, hstep1,
                  Measure.prod_prod, measure_univ, mul_one, Q.holdMeasure_Ioi_coe z _]
              · simp [hzy]
            · rw [← ih, Q.jumpSeqLaw_jumpAtStepEvent_eq_tail z m (t - u.toNNReal) y,
                ← Q.markovChainLaw_dirac_shift_one u (some z),
                Measure.map_apply
                  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1))
                  (measurableSet_tailAtStepEvent z m (t - u.toNNReal) y)]
              have hae_u :
                  (fun h : ℕ → ℝ≥0∞ × Option S ↦ fun i ↦ h (i + 1)) ⁻¹'
                    tailAtStepEvent z m (t - u.toNNReal) y =ᵐ[
                      markovChainLaw (Measure.dirac (u, some z)) Q.jumpHoldKernel]
                  jumpAtStepEvent (m + 1) (t - u.toNNReal) y := by
                have h0_ae : ∀ᵐ h ∂(markovChainLaw (Measure.dirac (u, some z)) Q.jumpHoldKernel),
                    h 0 = (u, some z) := by
                  have hm0 : Measurable (fun h : ℕ → ℝ≥0∞ × Option S ↦ h 0) := measurable_pi_apply 0
                  have hsing : MeasurableSet ({(u, some z)} : Set (ℝ≥0∞ × Option S)) := by
                    rw [← Set.singleton_prod_singleton]
                    exact (measurableSet_singleton u).prod (hsing_some z)
                  have hpre0 : {h : ℕ → ℝ≥0∞ × Option S | ¬ h 0 = (u, some z)} =
                      (fun h ↦ h 0) ⁻¹' {(u, some z)}ᶜ := rfl
                  rw [ae_iff, hpre0, ← Measure.map_apply hm0 hsing.compl,
                    markovChainLaw_map_eval_zero (Measure.dirac (u, some z)) Q.jumpHoldKernel,
                    Measure.dirac_apply' _ hsing.compl]
                  simp
                filter_upwards [h0_ae] with h h0_eq
                have hpre : prependZero z (fun i ↦ h (i + 1)) =
                    fun i ↦ if i = 0 then (0, some z) else h i := by
                  funext i; rcases i with _ | i <;> simp [prependZero]
                have hmem :
                    (fun i ↦ h (i + 1)) ∈ tailAtStepEvent z m (t - u.toNNReal) y ↔
                      h ∈ jumpAtStepEvent (m + 1) (t - u.toNNReal) y := by
                  rw [← jumpAtStepEvent_prependZero_iff, hpre]
                  simp only [jumpAtStepEvent, Set.mem_ofPred_eq]
                  have hj_eq : ∀ r : ℕ,
                      jumpSeqJumpTime (fun i ↦ if i = 0 then (0, some z) else h i) r =
                        jumpSeqJumpTime h r := by
                    intro r
                    induction r with
                    | zero => simp
                    | succ r ihr => simp [jumpSeqJumpTime_succ, ihr]
                  simp only [hj_eq]
                  constructor
                  · rintro ⟨k, hk, h1, h2, h3, h4⟩
                    refine ⟨k, hk, h1, h2, fun j hj ↦ ?_, ?_⟩
                    · rcases j with _ | j
                      · simp [h0_eq]
                      · simpa using h3 (j + 1) hj
                    · rcases k with _ | k
                      · simp at h4; simp [h0_eq, h4]
                      · simpa using h4
                  · rintro ⟨k, hk, h1, h2, h3, h4⟩
                    refine ⟨k, hk, h1, h2, fun j hj ↦ ?_, ?_⟩
                    · rcases j with _ | j
                      · simp
                      · simpa using h3 (j + 1) hj
                    · rcases k with _ | k
                      · simp [h0_eq] at h4; simp [h4]
                      · simpa using h4
                exact hmem
              exact (measure_congr hae_u).symm
          · rw [ite_eq_right hut]
            have hemp : ∀ w : Option S, Prod.mk (u, w) ⁻¹' E = ∅ := fun w ↦ by
              ext h'
              simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and]
              intro hle
              exact absurd hle hut
            calc (∫⁻ w : Option S,
                  Q.jumpHoldKernel.markovChainKernel (u, w) {h' | ((u, w), h') ∈ E}
                    ∂(Q.jumpStateMeasure x))
                = ∫⁻ _ : Option S, (0 : ℝ≥0∞) ∂(Q.jumpStateMeasure x) :=
                  lintegral_congr fun w ↦ by
                    change Q.jumpHoldKernel.markovChainKernel (u, w) (Prod.mk (u, w) ⁻¹' E) = 0
                    rw [hemp w, measure_empty]
              _ = 0 := lintegral_zero
        refine (lintegral_congr fun u ↦ hinner_eq u).trans ?_
        rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with hrate0 | hrate_pos
        · have hq0 : ∀ z : S, z ≠ x → Q x z = 0 := fun z hzx ↦ by
            have hle := Q.abs_entry_le_totalRate x z
            rw [← hrate0, abs_nonpos_iff] at hle
            exact hle
          rw [Q.holdMeasure_of_totalRate_eq_zero hrate0.symm, lintegral_dirac']
          · by_cases htop : (⊤ : ℝ≥0∞) ≤ (t : ℝ≥0∞)
            · exact absurd htop (not_le.mpr ENNReal.coe_lt_top)
            · simp only [htop, ↓reduceIte]
              symm
              refine setLIntegral_eq_zero measurableSet_Ioo fun u _ ↦ ?_
              have h0 : (fun z : S ↦ if z = x then 0 else
                  ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y) =
                  fun _ ↦ 0 := by
                funext z; by_cases hzx : z = x <;> simp [hzx, hq0]
              rw [h0, tsum_zero, mul_zero]
              rfl
          · refine Measurable.ite (measurableSet_Iic) ?_ measurable_const
            refine Measurable.tsum fun z ↦ measurable_const.mul ?_
            exact (Q.measurable_transProbStep n z y).comp
              (measurable_const.sub ENNReal.measurable_toNNReal)
        · have hhold_eq :
              (∫⁻ u : ℝ≥0∞, if u ≤ (t : ℝ≥0∞) then
                ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                  Q.transProbStep n (t - u.toNNReal) z y
              else 0 ∂(Q.holdMeasure x)) =
              ∫⁻ u in Set.Ioo (0 : ℝ) t,
                ENNReal.ofReal (Real.exp (-Q.totalRate x * u)) *
                  ∑' z : S, if z = x then 0 else
                    ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y := by
            rw [Q.holdMeasure_of_totalRate_pos hrate_pos]
            have hm_ofReal : Measurable (ENNReal.ofReal : ℝ → ℝ≥0∞) := ENNReal.measurable_ofReal
            have hemp_m : Measurable (fun u : ℝ≥0∞ ↦ if u ≤ (t : ℝ≥0∞) then
                ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                  Q.transProbStep n (t - u.toNNReal) z y
              else 0) := by
              refine Measurable.ite measurableSet_Iic ?_ measurable_const
              refine Measurable.tsum fun z ↦ measurable_const.mul ?_
              exact (Q.measurable_transProbStep n z y).comp
                (measurable_const.sub ENNReal.measurable_toNNReal)
            have hpdf : expMeasure (Q.totalRate x) =
                volume.withDensity
                  (fun r ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) r)) := rfl
            rw [lintegral_map hemp_m hm_ofReal, hpdf]
            change (∫⁻ a : ℝ,
              ((fun u : ℝ≥0∞ ↦ if u ≤ (t : ℝ≥0∞) then
                ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                  Q.transProbStep n (t - u.toNNReal) z y
              else 0) ∘ ENNReal.ofReal) a ∂_) = _
            rw [lintegral_withDensity_eq_lintegral_mul volume
                (Measurable.ennreal_ofReal (measurable_exponentialPDFReal (Q.totalRate x)))
                (hemp_m.comp hm_ofReal)]
            simp_rw [Pi.mul_apply, Function.comp_apply]
            rw [← lintegral_add_compl _ (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) t))]
            have hcompl_eq : (Set.Ioo (0 : ℝ) t)ᶜ = Set.Iic (0 : ℝ) ∪ Set.Ici (t : ℝ) := by
              ext u
              simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
                not_and_or, not_lt]
            have hcompl_zero :
                (∫⁻ u in (Set.Ioo (0 : ℝ) t)ᶜ,
                  ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) *
                    (if ENNReal.ofReal u ≤ (t : ℝ≥0∞) then
                      ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                        Q.transProbStep n (t - (ENNReal.ofReal u).toNNReal) z y
                    else 0)) = 0 := by
              refine le_antisymm ?_ zero_le
              rw [hcompl_eq]
              refine (lintegral_union_le _ (Set.Iic (0 : ℝ)) (Set.Ici (t : ℝ))).trans ?_
              have h1 :
                  (∫⁻ u in Set.Iic (0 : ℝ),
                    ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) *
                      (if ENNReal.ofReal u ≤ (t : ℝ≥0∞) then
                        ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                          Q.transProbStep n (t - (ENNReal.ofReal u).toNNReal) z y
                      else 0)) = 0 := by
                rw [setLIntegral_congr Iio_ae_eq_Iic.symm]
                refine setLIntegral_eq_zero measurableSet_Iio fun u hu ↦ ?_
                change exponentialPDF (Q.totalRate x) u * _ = 0
                rw [exponentialPDF_of_neg hu, zero_mul]
              have h2 :
                  (∫⁻ u in Set.Ici (t : ℝ),
                    ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) *
                      (if ENNReal.ofReal u ≤ (t : ℝ≥0∞) then
                        ∑' z : S, (Q.jumpStateMeasure x {some z}) *
                          Q.transProbStep n (t - (ENNReal.ofReal u).toNNReal) z y
                      else 0)) = 0 := by
                rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
                refine setLIntegral_eq_zero measurableSet_Ioi fun u hu ↦ ?_
                have hnot : ¬ ENNReal.ofReal u ≤ (t : ℝ≥0∞) := by
                  rw [not_le, ← ENNReal.ofReal_coe_nnreal]
                  exact (ENNReal.ofReal_lt_ofReal_iff (t.coe_nonneg.trans_lt hu)).mpr hu
                rw [ite_eq_right hnot, mul_zero]
                rfl
              rw [h1, h2, add_zero]
            rw [hcompl_zero, add_zero]
            refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            have hut : ENNReal.ofReal u ≤ (t : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal hu.2.le
            have htoNN : (ENNReal.ofReal u).toNNReal = u.toNNReal := rfl
            have hexp_u : ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) u) =
                ENNReal.ofReal (Q.totalRate x * Real.exp (-Q.totalRate x * u)) := by
              change exponentialPDF (Q.totalRate x) u = _
              rw [exponentialPDF_of_nonneg hu.1.le, neg_mul]
            simp only [hut, ↓reduceIte, htoNN, hexp_u]
            rw [ENNReal.ofReal_mul (Q.totalRate_nonneg x),
              mul_comm (ENNReal.ofReal (Q.totalRate x)), mul_assoc, ← ENNReal.tsum_mul_left]
            congr 1
            refine tsum_congr fun z ↦ ?_
            rw [Q.jumpStateMeasure_singleton_some x z, ite_eq_right hrate_pos.ne']
            by_cases hzx : z = x
            · subst hzx
              simp
            · simp only [hzx, ↓reduceIte, Set.indicator_of_mem, Set.mem_compl_iff,
                Set.mem_singleton_iff, not_false_eq_true]
              rw [ENNReal.ofReal_div_of_pos hrate_pos, div_eq_mul_inv,
                ← mul_assoc, ← mul_assoc,
                mul_comm (ENNReal.ofReal (Q.totalRate x)) (ENNReal.ofReal (Q.rate x z)),
                mul_assoc (ENNReal.ofReal (Q.rate x z)),
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hrate_pos).ne' ENNReal.ofReal_ne_top,
                mul_one]
          exact hhold_eq

/-- For every `t ≥ 0` and `x, y ∈ S`, the path law `Q.ctmcLaw (some x)` assigns probability
`Q.transProbENN t x y` to the event `{ω | ω t = some y}`. -/
theorem ctmcLaw_eval_eq_transProbENN (t : ℝ≥0) (x y : S) :
    Q.ctmcLaw (some x) {ω : CTMCPath S | ω t = some y} = Q.transProbENN t x y := by
  have hsing : MeasurableSet ({some y} : Set (Option S)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton y)
  have hev_meas : MeasurableSet {ω : CTMCPath S | ω t = some y} :=
    hsing.preimage (CTMCPath.measurable_eval t)
  rw [ctmcLaw_def, Measure.map_apply (measurable_jumpSeqToPath (S := S)) hev_meas]
  have hpre : jumpSeqToPath ⁻¹' {ω : CTMCPath S | ω t = some y} =
      ⋃ n : ℕ, jumpAtStepEvent n t y := by
    ext h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, jumpSeqToPath_eq_some_iff, jumpAtStepEvent,
      Set.mem_iUnion]
    exact ⟨fun ⟨n, h1, h2, h3, h4⟩ ↦ ⟨n, n, le_rfl, h1, h2, h3, h4⟩,
      fun ⟨_, k, _, h1, h2, h3, h4⟩ ↦ ⟨k, h1, h2, h3, h4⟩⟩
  have hmono : Monotone (fun n : ℕ ↦ jumpAtStepEvent n t y) := by
    intro m n hmn h ⟨k, hk, rest⟩
    exact ⟨k, hk.trans hmn, rest⟩
  rw [hpre, hmono.measure_iUnion]
  simp_rw [Q.jumpSeqLaw_jumpAtStepEvent]
  exact (Q.transProbENN_eq_iSup_transProbStep t x y).symm

/-- Real-valued form:
`Q.ctmcLaw (some x) {ω | ω t = some y} = ENNReal.ofReal (Q.transProb t x y)`. -/
theorem ctmcLaw_eval_eq_ofReal_transProb (t : ℝ≥0) (x y : S) :
    Q.ctmcLaw (some x) {ω : CTMCPath S | ω t = some y} = ENNReal.ofReal (Q.transProb t x y) := by
  rw [Q.ctmcLaw_eval_eq_transProbENN, Q.ofReal_transProb]

end FiniteMarginals


end ProbabilityTheory.QMatrix
