/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.Controlled.SamplingCoupling

import Mathlib.Probability.Independence.InfinitePi

/-!
# Distributional Equivalence and Row-Wise Array Laws for the Sampling Coupling

This module establishes finite-dimensional distributional equivalence, empirical statistics
pushforward laws, the pointwise stopped-sum transition identity, row-wise array independence, and
the controlled Markov property for the Billingsley-style sampling coupling constructed in
`PaperLib.Probability.MarkovChain.Controlled.SamplingCoupling`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.cmcScaledError`: scaled transition estimation error vector
  `√(N_n(s, l)) * (\hat{M}_n(l, s, t) - M l s t)` indexed by `(S × A) × S`.
* `ProbabilityTheory.cmcPearsonStat`: global Pearson chi-square statistic
  `∑ s, ∑ l, ∑ t, (cmcScaledError X a M n ω ((s, l), t)) ^ 2 / M l s t`.

## Main results

* `ProbabilityTheory.cmcCoupled_measureReal_historyEvent`,
  `ProbabilityTheory.cmcCoupled_measure_historyEvent`: exact cylinder probability equality
  between the coupled process and `(X, a)`.
* `ProbabilityTheory.cmcCoupled_prefix_map_eq`,
  `ProbabilityTheory.cmcCoupled_prefix_comp_map_eq`: finite-horizon prefix and measurable
  functional pushforward law equivalence.
* `ProbabilityTheory.cmcCoupled_visitCount_map_eq`,
  `ProbabilityTheory.cmcCoupled_integral_visitCount_eq`,
  `ProbabilityTheory.cmcCoupled_transitionCount_map_eq`,
  `ProbabilityTheory.cmcCoupled_scaledError_map_eq`,
  `ProbabilityTheory.cmcCoupled_pearsonStat_map_eq`: invariance of empirical visit count,
  transition count, scaled error, and Pearson chi-square laws under the coupling.
* `ProbabilityTheory.cmcCoupled_transitionCount_eq_sum`: pointwise stopped-sum transition
  identity on the coupled sample space.
* `ProbabilityTheory.iIndepFun_cmcCoupledArray`,
  `ProbabilityTheory.cmcCoupledArray_measure_eq`,
  `ProbabilityTheory.cmcCoupledArray_measureReal_eq`: joint independence and marginal transition
  laws of the row-wise next-state array.
* `ProbabilityTheory.isControlledMarkovChain_cmcCoupled_of_stochastic`,
  `ProbabilityTheory.isControlledMarkovChain_cmcCoupled`: the coupled process is a controlled
  Markov chain with respect to its natural filtration.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999),
  `doi:10.1002/9780470316962`.
* O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes*, Springer
  (1996), `doi:10.1007/978-1-4612-0729-0`.
* M. L. Puterman, *Markov Decision Processes*, Wiley (1994), `doi:10.1002/9780470316887`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  `doi:10.1007/978-3-030-61871-1`.
* E. Çinlar, *Probability and Stochastics*, Springer (2011), `doi:10.1007/978-0-387-87859-1`.
-/

public section

open Filter Finset Function MeasureTheory MeasurableSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

universe u

private lemma measureReal_congr_idx {ι : Type*} {F : ι → Type*}
    [∀ i, MeasurableSpace (F i)] (μ : ∀ i, Measure (F i))
    {i j : ι} (hij : i = j) (s : Set (F i)) (t : Set (F j)) (hst : HEq s t) :
    (μ i).real s = (μ j).real t := by
  subst hij; cases hst; rfl

private lemma heq_app_of_eq {ι : Type*} {F : ι → Type*}
    (f : ∀ i, F i) {i j : ι} (hij : i = j) : HEq (f i) (f j) := by
  subst hij; rfl

section DistributionalEquivalence

private lemma cmcCoupledStateIndex_init {S A : Type u}
    {n : ℕ} (w : Fin (n + 2) → S × A) (k : Fin n) :
    cmcCoupledStateIndex w k.castSucc = cmcCoupledStateIndex (Fin.init w) k := by
  classical
  rw [cmcCoupledStateIndex_def, cmcCoupledStateIndex_def,
    cmcPathVisitCount_def, cmcPathVisitCount_def]
  congr 2

private lemma cmcCoupledActionIndex_init {S A : Type u}
    {n : ℕ} (w : Fin (n + 2) → S × A) (k : Fin n) :
    cmcCoupledActionIndex w k.castSucc = cmcCoupledActionIndex (Fin.init w) k := by
  rw [cmcCoupledActionIndex_def, cmcCoupledActionIndex_def]
  congr 2

private lemma cmcCoupledPathFinset_succ {S A : Type u}
    {n : ℕ} (w : Fin (n + 2) → S × A) :
    cmcCoupledPathFinset w =
      insert (cmcCoupledStateIndex w (Fin.last n))
        (insert (cmcCoupledActionIndex w (Fin.last n))
          (cmcCoupledPathFinset (Fin.init w))) := by
  ext idx
  simp only [cmcCoupledPathFinset_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Fin.exists_fin_succ', cmcCoupledStateIndex_init,
    cmcCoupledActionIndex_init]
  tauto

private lemma cmcCoupledPathSet_init_stateIndex {S A : Type u}
    {n : ℕ} (w : Fin (n + 2) → S × A) (k : Fin n) :
    cmcCoupledPathSet w (cmcCoupledStateIndex (Fin.init w) k) =
      cmcCoupledPathSet (Fin.init w) (cmcCoupledStateIndex (Fin.init w) k) := by
  have h1 := cmcCoupledPathSet_stateIndex w k.castSucc
  have h2 := cmcCoupledPathSet_stateIndex (Fin.init w) k
  have hwk : (w ⟨k.castSucc.1 + 1, Nat.succ_lt_succ k.castSucc.2⟩).1 =
      (Fin.init w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).1 := by simp [Fin.init_def]
  rw [hwk, ← h2] at h1
  exact eq_of_heq ((heq_app_of_eq (cmcCoupledPathSet w)
    (cmcCoupledStateIndex_init w k)).symm.trans (heq_of_eq h1))

private lemma cmcCoupledPathSet_init_actionIndex {S A : Type u}
    {n : ℕ} (w : Fin (n + 2) → S × A) (k : Fin n) :
    cmcCoupledPathSet w (cmcCoupledActionIndex (Fin.init w) k) =
      cmcCoupledPathSet (Fin.init w) (cmcCoupledActionIndex (Fin.init w) k) := by
  have h1 := cmcCoupledPathSet_actionIndex w k.castSucc
  have h2 := cmcCoupledPathSet_actionIndex (Fin.init w) k
  have hwk : (w ⟨k.castSucc.1 + 1, Nat.succ_lt_succ k.castSucc.2⟩).2 =
      (Fin.init w ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).2 := by simp [Fin.init_def]
  rw [hwk, ← h2] at h1
  exact eq_of_heq ((heq_app_of_eq (cmcCoupledPathSet w)
    (cmcCoupledActionIndex_init w k)).symm.trans (heq_of_eq h1))

private lemma cmcCoupledMeasure_historyEvent_succ {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (w : Fin (n + 2) → S × A) :
    cmcCoupledMeasure X a M P
        (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) (n + 1) w) =
      cmcCoupledFiberMeasure X a M P (cmcCoupledStateIndex w (Fin.last n))
          {(w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1} *
        cmcCoupledFiberMeasure X a M P (cmcCoupledActionIndex w (Fin.last n))
          {(w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2} *
        cmcCoupledMeasure X a M P
          (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
            n (Fin.init w)) := by
  let w₀ := Fin.init w
  let idxS := cmcCoupledStateIndex w (Fin.last n)
  let idxA := cmcCoupledActionIndex w (Fin.last n)
  have hS_not_mem : idxS ∉ cmcCoupledPathFinset w₀ := by
    simp only [cmcCoupledPathFinset_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by simp [idxS, cmcCoupledStateIndex_def], fun k hk ↦ ?_,
      fun k ↦ by simp [idxS, cmcCoupledStateIndex_def, cmcCoupledActionIndex_def]⟩
    rw [← cmcCoupledStateIndex_init w k] at hk
    have hval : k.1 = n := by simpa using congrArg Fin.val (cmcCoupledStateIndex_injective w hk)
    exact Nat.ne_of_lt k.2 hval
  have hA_not_mem : idxA ∉ cmcCoupledPathFinset w₀ := by
    simp only [cmcCoupledPathFinset_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by simp [idxA, cmcCoupledActionIndex_def],
      fun k ↦ by simp [idxA, cmcCoupledStateIndex_def, cmcCoupledActionIndex_def], fun k hk ↦ ?_⟩
    rw [← cmcCoupledActionIndex_init w k] at hk
    have hval : k.1 = n := by simpa using congrArg Fin.val (cmcCoupledActionIndex_injective w hk)
    exact Nat.ne_of_lt k.2 hval
  have hSA_ne : idxS ≠ idxA := by
    simp [idxS, idxA, cmcCoupledStateIndex_def, cmcCoupledActionIndex_def]
  have hS_not_mem' : idxS ∉ insert idxA (cmcCoupledPathFinset w₀) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hSA_ne, hS_not_mem⟩
  have h_prod_eq : (∏ idx ∈ cmcCoupledPathFinset w₀,
      cmcCoupledFiberMeasure X a M P idx (cmcCoupledPathSet w idx)) =
      ∏ idx ∈ cmcCoupledPathFinset w₀,
        cmcCoupledFiberMeasure X a M P idx (cmcCoupledPathSet w₀ idx) := by
    refine Finset.prod_congr rfl fun idx hidx ↦ ?_
    simp only [cmcCoupledPathFinset_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hidx
    rcases hidx with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hw0 : w 0 = w₀ 0 := by simp [w₀, Fin.init_def]
      rw [cmcCoupledPathSet_inl, cmcCoupledPathSet_inl, hw0]
    · rw [cmcCoupledPathSet_init_stateIndex w k]
    · rw [cmcCoupledPathSet_init_actionIndex w k]
  rw [cmcCoupled_historyEvent_eq_pi, cmcCoupled_historyEvent_eq_pi, cmcCoupledMeasure_def,
    Measure.infinitePi_pi _ (fun idx _ ↦ measurableSet_cmcCoupledPathSet w idx),
    Measure.infinitePi_pi _ (fun idx _ ↦ measurableSet_cmcCoupledPathSet w₀ idx),
    cmcCoupledPathFinset_succ w, Finset.prod_insert hS_not_mem',
    Finset.prod_insert hA_not_mem, h_prod_eq,
    cmcCoupledPathSet_stateIndex, cmcCoupledPathSet_actionIndex]
  simp only [Fin.val_last, mul_assoc]
  rfl

private lemma cmcCoupledFiberMeasure_stateIndex_last {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (w : Fin (n + 2) → S × A)
    (hM : IsStochasticMatrix (Matrix.of fun s' t ↦
      M (Fin.init w ⟨n, Nat.lt_succ_self n⟩).2 s' t)) (t : S) :
    (cmcCoupledFiberMeasure X a M P (cmcCoupledStateIndex w (Fin.last n))).real {t} =
      M (Fin.init w ⟨n, Nat.lt_succ_self n⟩).2 (Fin.init w ⟨n, Nat.lt_succ_self n⟩).1 t := by
  classical
  have h_eq : cmcCoupledStateIndex w (Fin.last n) =
      Sum.inr (Sum.inl (((Fin.init w ⟨n, Nat.lt_succ_self n⟩).1,
        (Fin.init w ⟨n, Nat.lt_succ_self n⟩).2),
        cmcPathVisitCount (Fin.init w) n le_rfl)) := by
    rw [cmcCoupledStateIndex_def, cmcPathVisitCount_def, cmcPathVisitCount_def]
    congr 2
  exact (measureReal_congr_idx (F := CMCCoupledFiber S A)
    (cmcCoupledFiberMeasure X a M P) h_eq {t} {t} HEq.rfl).trans
    (cmcCoupledFiberMeasure_state_measureReal X a M P hM _ t _)

private lemma cmcCoupledFiberMeasure_actionIndex_last {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ j, Measurable (X j)) (ha : ∀ j, Measurable (a j))
    {n : ℕ} (w : Fin (n + 2) → S × A)
    (hpos : 0 < P.real (cmcHistoryEvent X a n (Fin.init w) ∩
      {ω | X (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1})) :
    (cmcCoupledFiberMeasure X a M P (cmcCoupledActionIndex w (Fin.last n))).real
        {(w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2} =
      P.real (cmcHistoryEvent X a (n + 1) w) /
        P.real (cmcHistoryEvent X a n (Fin.init w) ∩
          {ω | X (n + 1) ω = (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1}) := by
  let w₀ := Fin.init w
  let s_next := (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1
  let a_next := (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2
  have h_eq : cmcCoupledActionIndex w (Fin.last n) =
      Sum.inr (Sum.inr ⟨n, (w₀, s_next)⟩) := by
    rw [cmcCoupledActionIndex_def]
    congr 2
  have h_act := cmcCoupledFiberMeasure_action_measureReal X a M P hX ha n w₀ s_next a_next hpos
  have h_inter_eq : cmcHistoryEvent X a n w₀ ∩
      {ω | X (n + 1) ω = s_next ∧ a (n + 1) ω = a_next} =
      cmcHistoryEvent X a (n + 1) w := by
    rw [cmcHistoryEvent_succ]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, w₀, s_next, a_next]; tauto
  rw [h_inter_eq] at h_act
  exact (measureReal_congr_idx (F := CMCCoupledFiber S A)
    (cmcCoupledFiberMeasure X a M P) h_eq {a_next} {a_next} HEq.rfl).trans h_act

private lemma measurable_cmcPrefix {Ω' S A : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace S] [MeasurableSpace A]
    {X : ℕ → Ω' → S} {a : ℕ → Ω' → A}
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) (n : ℕ) :
    Measurable (fun ω (i : Fin (n + 1)) ↦ (X i ω, a i ω)) :=
  measurable_pi_iff.2 fun i ↦ (hX i).prodMk (ha i)

variable {Ω : Type*} {S A : Type u} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Finite-dimensional cylinder probability equality: for every controlled Markov chain `(X, a)`
with transition matrices `M` under `P` and every finite state-action path
`w : Fin (n + 1) → S × A`, the coupled process
`(cmcCoupledState X a M P, cmcCoupledAction X a M P)` under `cmcCoupledMeasure X a M P` assigns
the exact same probability to `w` as `(X, a)` under `P`. -/
theorem cmcCoupled_measureReal_historyEvent
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P)
    (n : ℕ) (w : Fin (n + 1) → S × A) :
    (cmcCoupledMeasure X a M P).real
        (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) n w) =
      P.real (cmcHistoryEvent X a n w) := by
  induction n with
  | zero =>
    have hfin : cmcCoupledPathFinset w = {Sum.inl ()} := by
      ext idx
      simp only [cmcCoupledPathFinset_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim (fun ⟨k, _⟩ ↦ Fin.elim0 k)
        (fun ⟨k, _⟩ ↦ Fin.elim0 k)), Or.inl⟩
    have h_meas : cmcCoupledMeasure X a M P
        (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) 0 w) =
        P (cmcHistoryEvent X a 0 w) := by
      rw [cmcCoupled_historyEvent_eq_pi, hfin, cmcCoupledMeasure_def,
        Measure.infinitePi_pi _ (fun idx _ ↦ measurableSet_cmcCoupledPathSet w idx),
        Finset.prod_singleton, cmcCoupledPathSet_inl,
        cmcCoupledFiberMeasure_inl_eq X a M P (hcmc.measurable_state 0) (hcmc.measurable_action 0),
        Measure.map_apply ((hcmc.measurable_state 0).prodMk (hcmc.measurable_action 0))
          (measurableSet_singleton (w 0)),
        cmcHistoryEvent_zero]
      rfl
    rw [Measure.real, h_meas, Measure.real]
  | succ n ih =>
    let w₀ := Fin.init w
    let sₙ := (w₀ ⟨n, Nat.lt_succ_self n⟩).1
    let lₙ := (w₀ ⟨n, Nat.lt_succ_self n⟩).2
    let s_next := (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).1
    let a_next := (w ⟨n + 1, Nat.lt_succ_self (n + 1)⟩).2
    -- Step 1: Factor the coupled cylinder probability at `n + 1` via the inductive hypothesis.
    have h_step := cmcCoupledMeasure_historyEvent_succ X a M P n w
    have h_real_step : (cmcCoupledMeasure X a M P).real
        (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) (n + 1) w) =
        M lₙ sₙ s_next *
          (cmcCoupledFiberMeasure X a M P (cmcCoupledActionIndex w (Fin.last n))).real {a_next} *
          P.real (cmcHistoryEvent X a n w₀) := by
      rw [Measure.real, h_step, ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real,
        cmcCoupledFiberMeasure_stateIndex_last X a M P w (hcmc.stochastic lₙ) s_next,
        ← Measure.real, ← Measure.real, ih w₀]
    -- Step 2: Match against `P.real (H_n(w₀) ∩ {X_{n+1} = s_next})` (zero vs. positive cases).
    let E : Set Ω := cmcHistoryEvent X a n w₀ ∩ {ω | X (n + 1) ω = s_next}
    have hE_eq : P.real E = M lₙ sₙ s_next * P.real (cmcHistoryEvent X a n w₀) :=
      cmc_measureReal_historyEvent_inter_next_state (hcmc := hcmc) n w₀ s_next
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := E)) with hE0 | hEpos
    · have hE0' : P.real E = 0 := hE0.symm
      have h_prod0 : M lₙ sₙ s_next * P.real (cmcHistoryEvent X a n w₀) = 0 := hE_eq ▸ hE0'
      have h_lhs0 : (cmcCoupledMeasure X a M P).real
          (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) (n + 1) w) = 0 := by
        rw [h_real_step]
        calc M lₙ sₙ s_next *
              (cmcCoupledFiberMeasure X a M P (cmcCoupledActionIndex w (Fin.last n))).real
                {a_next} * P.real (cmcHistoryEvent X a n w₀)
            = (M lₙ sₙ s_next * P.real (cmcHistoryEvent X a n w₀)) *
                (cmcCoupledFiberMeasure X a M P (cmcCoupledActionIndex w (Fin.last n))).real
                  {a_next} := by ring
          _ = 0 := by rw [h_prod0, zero_mul]
      have h_sub : cmcHistoryEvent X a (n + 1) w ⊆ E := by
        rw [cmcHistoryEvent_succ]; exact fun ω hω ↦ ⟨hω.1.1, hω.2⟩
      have h_rhs0 : P.real (cmcHistoryEvent X a (n + 1) w) = 0 :=
        le_antisymm ((measureReal_mono h_sub).trans_eq hE0') measureReal_nonneg
      exact h_lhs0.trans h_rhs0.symm
    · have h_act := cmcCoupledFiberMeasure_actionIndex_last X a M P
        hcmc.measurable_state hcmc.measurable_action w hEpos
      rw [h_real_step, h_act]
      calc M lₙ sₙ s_next * (P.real (cmcHistoryEvent X a (n + 1) w) / P.real E) *
            P.real (cmcHistoryEvent X a n w₀)
          = (M lₙ sₙ s_next * P.real (cmcHistoryEvent X a n w₀)) *
              (P.real (cmcHistoryEvent X a (n + 1) w) / P.real E) := by ring
        _ = P.real E * (P.real (cmcHistoryEvent X a (n + 1) w) / P.real E) := by rw [hE_eq]
        _ = P.real (cmcHistoryEvent X a (n + 1) w) := mul_div_cancel₀ _ hEpos.ne'

/-- Exact `ℝ≥0∞`-valued cylinder measure equality between the coupled process and `(X, a)`. -/
theorem cmcCoupled_measure_historyEvent
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P)
    (n : ℕ) (w : Fin (n + 1) → S × A) :
    cmcCoupledMeasure X a M P
        (cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) n w) =
      P (cmcHistoryEvent X a n w) := by
  have h1 := cmcCoupled_measureReal_historyEvent hcmc n w
  rw [← ENNReal.ofReal_toReal (measure_ne_top (cmcCoupledMeasure X a M P) _),
    ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact congrArg ENNReal.ofReal h1

/-- Finite-horizon prefix pushforward equality: for every `n : ℕ`, the finite state-action
trajectory `fun ω (i : Fin (n + 1)) ↦ (cmcCoupledState X a M P i ω, cmcCoupledAction X a M P i ω)`
under `cmcCoupledMeasure X a M P` has the exact same law on `Fin (n + 1) → S × A` as
`fun ω (i : Fin (n + 1)) ↦ (X i ω, a i ω)` under `P`. -/
theorem cmcCoupled_prefix_map_eq
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (n : ℕ) :
    (cmcCoupledMeasure X a M P).map
        (fun ω (i : Fin (n + 1)) ↦ (cmcCoupledState X a M P i ω, cmcCoupledAction X a M P i ω)) =
      P.map (fun ω (i : Fin (n + 1)) ↦ (X i ω, a i ω)) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  have hm_coupled := measurable_cmcPrefix (measurable_cmcCoupledState X a M P)
    (measurable_cmcCoupledAction X a M P) n
  have hm_orig := measurable_cmcPrefix hcmc.measurable_state hcmc.measurable_action n
  rw [Measure.map_apply hm_coupled (measurableSet_singleton w),
    Measure.map_apply hm_orig (measurableSet_singleton w)]
  have hpre_coupled :
      (fun ω (i : Fin (n + 1)) ↦ (cmcCoupledState X a M P i ω, cmcCoupledAction X a M P i ω)) ⁻¹'
        {w} = cmcHistoryEvent (cmcCoupledState X a M P) (cmcCoupledAction X a M P) n w := by
    ext ω; simp [funext_iff, cmcHistoryEvent_def]
  have hpre_orig :
      (fun ω (i : Fin (n + 1)) ↦ (X i ω, a i ω)) ⁻¹' {w} = cmcHistoryEvent X a n w := by
    ext ω; simp [funext_iff, cmcHistoryEvent_def]
  rw [hpre_coupled, hpre_orig]
  exact cmcCoupled_measure_historyEvent hcmc n w

/-- General measurable prefix pushforward equality: any measurable functional
`g : (Fin (n + 1) → S × A) → β` of the finite trajectory up to time `n` has identical pushforward
law under `cmcCoupledMeasure X a M P` and `P`. -/
theorem cmcCoupled_prefix_comp_map_eq {β : Type*} [MeasurableSpace β]
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (n : ℕ)
    (g : (Fin (n + 1) → S × A) → β) (hg : Measurable g) :
    (cmcCoupledMeasure X a M P).map
        (fun ω ↦ g (fun i : Fin (n + 1) ↦
          (cmcCoupledState X a M P i ω, cmcCoupledAction X a M P i ω))) =
      P.map (fun ω ↦ g (fun i : Fin (n + 1) ↦ (X i ω, a i ω))) := by
  have hm_coupled := measurable_cmcPrefix (measurable_cmcCoupledState X a M P)
    (measurable_cmcCoupledAction X a M P) n
  have hm_orig := measurable_cmcPrefix hcmc.measurable_state hcmc.measurable_action n
  change (cmcCoupledMeasure X a M P).map (g ∘ fun ω (i : Fin (n + 1)) ↦
      (cmcCoupledState X a M P i ω, cmcCoupledAction X a M P i ω)) =
    P.map (g ∘ fun ω (i : Fin (n + 1)) ↦ (X i ω, a i ω))
  rw [← Measure.map_map hg hm_coupled, ← Measure.map_map hg hm_orig,
    cmcCoupled_prefix_map_eq hcmc n]

end DistributionalEquivalence

section EmpiricalStatistics

private noncomputable def prefixVisitCount {S A : Type u} (s : S) (l : A) (n : ℕ)
    (w : Fin (n + 1) → S × A) : ℕ := by
  classical
  exact ∑ i : Fin n, if w ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = (s, l) then 1 else 0

private lemma cmcVisitCount_eq_prefixVisitCount {Ω' : Type*} {S A : Type u}
    (X : ℕ → Ω' → S) (a : ℕ → Ω' → A) (s : S) (l : A) (n : ℕ) :
    cmcVisitCount X a s l n =
      fun ω ↦ prefixVisitCount s l n (fun i : Fin (n + 1) ↦ (X i ω, a i ω)) := by
  classical
  ext ω
  rw [cmcVisitCount_def, prefixVisitCount, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Prod.ext_iff]

private noncomputable def prefixTransitionCount {S A : Type u} (s t : S) (l : A) (n : ℕ)
    (w : Fin (n + 1) → S × A) : ℕ := by
  classical
  exact ∑ i : Fin n,
    if (w ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = s ∧
        (w ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).1 = t ∧
        (w ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2 = l then 1 else 0

private lemma cmcTransitionCount_eq_prefixTransitionCount {Ω' : Type*} {S A : Type u}
    (X : ℕ → Ω' → S) (a : ℕ → Ω' → A) (s t : S) (l : A) (n : ℕ) :
    cmcTransitionCount X a s t l n =
      fun ω ↦ prefixTransitionCount s t l n (fun i : Fin (n + 1) ↦ (X i ω, a i ω)) := by
  classical
  ext ω
  rw [cmcTransitionCount_def, prefixTransitionCount, ← Fin.sum_univ_eq_sum_range]

/-- Scaled transition estimation error vector
`ξ_{s, l, t}(n) = √(N_n(s, l)) * (\hat{M}_n(l, s, t) - M l s t)` indexed by `(S × A) × S`. -/
@[expose] noncomputable def cmcScaledError {Ω' S A : Type*} (X : ℕ → Ω' → S) (a : ℕ → Ω' → A)
    (M : A → S → S → ℝ) (n : ℕ) (ω : Ω') (p : (S × A) × S) : ℝ :=
  Real.sqrt (cmcVisitCount X a p.1.1 p.1.2 n ω) *
    (cmcTransitionEst X a p.1.1 p.2 p.1.2 n ω - M p.1.2 p.1.1 p.2)

/-- Definitional formula for `cmcScaledError`. -/
lemma cmcScaledError_def {Ω' S A : Type*} (X : ℕ → Ω' → S) (a : ℕ → Ω' → A)
    (M : A → S → S → ℝ) (n : ℕ) (ω : Ω') (p : (S × A) × S) :
    cmcScaledError X a M n ω p =
      Real.sqrt (cmcVisitCount X a p.1.1 p.1.2 n ω) *
        (cmcTransitionEst X a p.1.1 p.2 p.1.2 n ω - M p.1.2 p.1.1 p.2) := rfl

/-- Evaluation formula for `cmcScaledError`. -/
@[simp, grind =] lemma cmcScaledError_apply {Ω' S A : Type*} (X : ℕ → Ω' → S) (a : ℕ → Ω' → A)
    (M : A → S → S → ℝ) (n : ℕ) (ω : Ω') (s : S) (l : A) (t : S) :
    cmcScaledError X a M n ω ((s, l), t) =
      Real.sqrt (cmcVisitCount X a s l n ω) *
        (cmcTransitionEst X a s t l n ω - M l s t) := rfl

/-- Global Pearson chi-square statistic
`∑ s, ∑ l, ∑ t, (√(N_n(s, l)) * (\hat{M}_n(l, s, t) - M l s t))^2 / M l s t`. -/
@[expose] noncomputable def cmcPearsonStat {Ω' S A : Type*} [Fintype S] [Fintype A]
    (X : ℕ → Ω' → S) (a : ℕ → Ω' → A) (M : A → S → S → ℝ) (n : ℕ) (ω : Ω') : ℝ :=
  ∑ s : S, ∑ l : A, ∑ t : S, (cmcScaledError X a M n ω ((s, l), t)) ^ 2 / M l s t

/-- Definitional formula for `cmcPearsonStat`. -/
lemma cmcPearsonStat_def {Ω' S A : Type*} [Fintype S] [Fintype A]
    (X : ℕ → Ω' → S) (a : ℕ → Ω' → A) (M : A → S → S → ℝ) (n : ℕ) (ω : Ω') :
    cmcPearsonStat X a M n ω =
      ∑ s : S, ∑ l : A, ∑ t : S, (cmcScaledError X a M n ω ((s, l), t)) ^ 2 / M l s t := rfl

private lemma measurable_cmcScaledError {Ω' S A : Type*} [MeasurableSpace Ω']
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (X : ℕ → Ω' → S) (a : ℕ → Ω' → A) (M : A → S → S → ℝ) (n : ℕ)
    (hX : ∀ i, Measurable (X i)) (ha : ∀ i, Measurable (a i)) :
    Measurable (cmcScaledError X a M n) := by
  refine measurable_pi_iff.2 fun p ↦ ?_
  exact (measurable_from_top.comp (measurable_cmcVisitCount X a hX ha p.1.1 p.1.2 n)).sqrt.mul
    ((measurable_cmcTransitionEst X a hX ha p.1.1 p.2 p.1.2 n).sub_const _)

private noncomputable def prefixScaledError {S A : Type u} (M : A → S → S → ℝ) (n : ℕ)
    (w : Fin (n + 1) → S × A) (p : (S × A) × S) : ℝ :=
  Real.sqrt (prefixVisitCount p.1.1 p.1.2 n w) *
    ((prefixTransitionCount p.1.1 p.2 p.1.2 n w : ℝ) /
      (prefixVisitCount p.1.1 p.1.2 n w : ℝ) - M p.1.2 p.1.1 p.2)

private lemma cmcScaledError_eq_prefixScaledError {Ω' : Type*} {S A : Type u}
    (X : ℕ → Ω' → S) (a : ℕ → Ω' → A) (M : A → S → S → ℝ) (n : ℕ) :
    cmcScaledError X a M n =
      fun ω ↦ prefixScaledError M n (fun i : Fin (n + 1) ↦ (X i ω, a i ω)) := by
  ext ω p
  rw [cmcScaledError_def, cmcTransitionEst_def, prefixScaledError,
    cmcVisitCount_eq_prefixVisitCount, cmcTransitionCount_eq_prefixTransitionCount]

variable {Ω : Type*} {S A : Type u} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Pushforward law equality for empirical state-action visit counts `cmcVisitCount`. -/
theorem cmcCoupled_visitCount_map_eq
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (s : S) (l : A) (n : ℕ) :
    (cmcCoupledMeasure X a M P).map
        (cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n) =
      P.map (cmcVisitCount X a s l n) := by
  rw [cmcVisitCount_eq_prefixVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n,
    cmcVisitCount_eq_prefixVisitCount X a s l n]
  exact cmcCoupled_prefix_comp_map_eq hcmc n (prefixVisitCount s l n)
    (measurable_of_countable _)

/-- Expected empirical state-action visit count equality under `cmcCoupledMeasure X a M P` and
`P`. -/
theorem cmcCoupled_integral_visitCount_eq
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (s : S) (l : A) (n : ℕ) :
    ∫ ω, (cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n ω : ℝ)
        ∂(cmcCoupledMeasure X a M P) =
      ∫ ω, (cmcVisitCount X a s l n ω : ℝ) ∂P := by
  have hm_coupled := measurable_cmcVisitCount (cmcCoupledState X a M P)
    (cmcCoupledAction X a M P) (measurable_cmcCoupledState X a M P)
    (measurable_cmcCoupledAction X a M P) s l n
  have hm_orig := measurable_cmcVisitCount X a hcmc.measurable_state hcmc.measurable_action s l n
  have hcast : ∀ μ : Measure ℕ, AEStronglyMeasurable (fun k : ℕ ↦ (k : ℝ)) μ := fun _ ↦
    (measurable_from_top (f := fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
  rw [← integral_map hm_coupled.aemeasurable (hcast _),
    ← integral_map hm_orig.aemeasurable (hcast _),
    cmcCoupled_visitCount_map_eq hcmc s l n]

/-- Pushforward law equality for empirical transition counts `cmcTransitionCount`. -/
theorem cmcCoupled_transitionCount_map_eq
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (s t : S) (l : A) (n : ℕ) :
    (cmcCoupledMeasure X a M P).map
        (cmcTransitionCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s t l n) =
      P.map (cmcTransitionCount X a s t l n) := by
  rw [cmcTransitionCount_eq_prefixTransitionCount
      (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s t l n,
    cmcTransitionCount_eq_prefixTransitionCount X a s t l n]
  exact cmcCoupled_prefix_comp_map_eq hcmc n (prefixTransitionCount s t l n)
    (measurable_of_countable _)

/-- Pushforward law equality for the scaled transition error vector `cmcScaledError X a M n`
under `cmcCoupledMeasure X a M P` and `P`. -/
theorem cmcCoupled_scaledError_map_eq
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (n : ℕ) :
    (cmcCoupledMeasure X a M P).map
        (cmcScaledError (cmcCoupledState X a M P) (cmcCoupledAction X a M P) M n) =
      P.map (cmcScaledError X a M n) := by
  rw [cmcScaledError_eq_prefixScaledError (cmcCoupledState X a M P) (cmcCoupledAction X a M P),
    cmcScaledError_eq_prefixScaledError X a]
  exact cmcCoupled_prefix_comp_map_eq hcmc n (prefixScaledError M n) (measurable_of_countable _)

/-- Pushforward law equality for the Pearson chi-square statistic `cmcPearsonStat X a M n` under
`cmcCoupledMeasure X a M P` and `P`. -/
theorem cmcCoupled_pearsonStat_map_eq
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) (n : ℕ) :
    (cmcCoupledMeasure X a M P).map
        (cmcPearsonStat (cmcCoupledState X a M P) (cmcCoupledAction X a M P) M n) =
      P.map (cmcPearsonStat X a M n) := by
  let h_stat : (((S × A) × S) → ℝ) → ℝ := fun v ↦
    ∑ s : S, ∑ l : A, ∑ t : S, (v ((s, l), t)) ^ 2 / M l s t
  have hm_stat : Measurable h_stat := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦
      Finset.measurable_sum Finset.univ fun l _ ↦ Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have h_coord : Measurable (fun v : ((S × A) × S) → ℝ ↦ v ((s, l), t)) :=
      measurable_pi_apply ((s, l), t)
    exact (h_coord.pow_const 2).div_const (M l s t)
  have hm_err_orig : Measurable (cmcScaledError X a M n) :=
    measurable_cmcScaledError X a M n hcmc.measurable_state hcmc.measurable_action
  have hm_err_coup :
      Measurable (cmcScaledError (cmcCoupledState X a M P) (cmcCoupledAction X a M P) M n) :=
    measurable_cmcScaledError (cmcCoupledState X a M P) (cmcCoupledAction X a M P) M n
      (measurable_cmcCoupledState X a M P) (measurable_cmcCoupledAction X a M P)
  change (cmcCoupledMeasure X a M P).map
      (h_stat ∘ cmcScaledError (cmcCoupledState X a M P) (cmcCoupledAction X a M P) M n) =
    P.map (h_stat ∘ cmcScaledError X a M n)
  rw [← Measure.map_map hm_stat hm_err_coup, ← Measure.map_map hm_stat hm_err_orig,
    cmcCoupled_scaledError_map_eq hcmc n]

end EmpiricalStatistics

section ArrayRepresentationAndMarkov

/-- Pointwise stopped-sum transition identity on `CMCCoupledSample S A`: for every `s t : S`,
`l : A`, `n : ℕ`, and EVERY `ω : CMCCoupledSample S A`, the empirical transition count
`cmcTransitionCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s t l n ω` equals the
stopped sum over `τ < cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n ω`
of `1_{cmcCoupledArray X a M P s l τ ω = t}`. -/
theorem cmcCoupled_transitionCount_eq_sum {Ω : Type*} {S A : Type u} [MeasurableSpace Ω]
    [DecidableEq S]
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    (s t : S) (l : A) (n : ℕ) (ω : CMCCoupledSample S A) :
    cmcTransitionCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s t l n ω =
      ∑ τ ∈ Finset.range
          (cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n ω),
        if cmcCoupledArray X a M P s l τ ω = t then 1 else 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cmcTransitionCount_succ, cmcVisitCount_succ, ih]
    by_cases h : cmcCoupledState X a M P n ω = s ∧ cmcCoupledAction X a M P n ω = l
    · have hp : cmcCoupledPair X a M P n ω = (s, l) := Prod.ext h.1 h.2
      have h_next : cmcCoupledState X a M P (n + 1) ω =
          cmcCoupledArray X a M P s l
            (cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n ω) ω := by
        rw [cmcCoupledState_succ]
        dsimp only
        rw [hp, cmcCoupledArray_apply]
      have h_cond : (cmcCoupledState X a M P n ω = s ∧
          cmcCoupledState X a M P (n + 1) ω = t ∧ cmcCoupledAction X a M P n ω = l) ↔
          (cmcCoupledArray X a M P s l
            (cmcVisitCount (cmcCoupledState X a M P) (cmcCoupledAction X a M P) s l n ω) ω =
              t) := by
        rw [h_next]
        exact ⟨fun h' ↦ h'.2.1, fun ht ↦ ⟨h.1, ht, h.2⟩⟩
      simp only [h_cond, ite_eq_left h, Finset.sum_range_succ]
    · have h0 : ¬ (cmcCoupledState X a M P n ω = s ∧
          cmcCoupledState X a M P (n + 1) ω = t ∧ cmcCoupledAction X a M P n ω = l) :=
        fun h' ↦ h ⟨h'.1, h'.2.2⟩
      simp [h, h0]

variable {Ω : Type*} {S A : Type u} {mΩ : MeasurableSpace Ω}
  [Fintype S] [MeasurableSpace S] [Fintype A] [MeasurableSpace A]

/-- Joint independence of the row-wise next-state array
`fun (p : (S × A) × ℕ) ω ↦ cmcCoupledArray X a M P p.1.1 p.1.2 p.2 ω` under
`cmcCoupledMeasure X a M P`. -/
theorem iIndepFun_cmcCoupledArray
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    iIndepFun (fun (p : (S × A) × ℕ) (ω : CMCCoupledSample S A) ↦
      cmcCoupledArray X a M P p.1.1 p.1.2 p.2 ω) (cmcCoupledMeasure X a M P) := by
  let g : (S × A) × ℕ → CMCCoupledIndex S A := fun p ↦ Sum.inr (Sum.inl p)
  have hg : Function.Injective g := Sum.inr_injective.comp Sum.inl_injective
  have h_all : iIndepFun (fun (idx : CMCCoupledIndex S A) (ω : CMCCoupledSample S A) ↦ ω idx)
      (cmcCoupledMeasure X a M P) := by
    rw [cmcCoupledMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  exact h_all.precomp hg

variable [MeasurableSingletonClass S]

/-- Marginal `ℝ≥0∞`-valued distribution of `cmcCoupledArray X a M P s l τ` under
`cmcCoupledMeasure X a M P`. -/
theorem cmcCoupledArray_measure_eq
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (s t : S) (l : A) (τ : ℕ) :
    cmcCoupledMeasure X a M P {ω | cmcCoupledArray X a M P s l τ ω = t} =
      ENNReal.ofReal (M l s t) := by
  let idx : CMCCoupledIndex S A := Sum.inr (Sum.inl ((s, l), τ))
  have h_pre : {ω : CMCCoupledSample S A | cmcCoupledArray X a M P s l τ ω = t} =
      (fun ω : CMCCoupledSample S A ↦ ω idx) ⁻¹' {t} := rfl
  rw [h_pre, ← Measure.map_apply (measurable_pi_apply idx) (measurableSet_singleton t),
    cmcCoupledMeasure_def, Measure.infinitePi_map_eval]
  exact cmcCoupledFiberMeasure_state_singleton X a M P (hM l) s t τ

/-- Marginal real transition probability `(cmcCoupledMeasure X a M P).real
{ω | cmcCoupledArray X a M P s l τ ω = t} = M l s t`. -/
theorem cmcCoupledArray_measureReal_eq
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t))
    (s t : S) (l : A) (τ : ℕ) :
    (cmcCoupledMeasure X a M P).real {ω | cmcCoupledArray X a M P s l τ ω = t} = M l s t := by
  rw [Measure.real, cmcCoupledArray_measure_eq X a M P hM s t l τ]
  exact ENNReal.toReal_ofReal ((hM l).nonneg s t)

variable [MeasurableSingletonClass A]

/-- The coupled process `(cmcCoupledState X a M P, cmcCoupledAction X a M P)` under
`cmcCoupledMeasure X a M P` is a controlled Markov chain with transition matrices `M` with
respect to its natural filtration whenever each `M l` is row-stochastic. -/
theorem isControlledMarkovChain_cmcCoupled_of_stochastic
    (X : ℕ → Ω → S) (a : ℕ → Ω → A) (M : A → S → S → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (hM : ∀ l : A, IsStochasticMatrix (Matrix.of fun s t ↦ M l s t)) :
    IsControlledMarkovChain (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
      (cmcNaturalFiltration (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
        (measurable_cmcCoupledState X a M P) (measurable_cmcCoupledAction X a M P))
      M (cmcCoupledMeasure X a M P) := by
  classical
  let Xc := cmcCoupledState X a M P
  let ac := cmcCoupledAction X a M P
  have hXc : ∀ i, Measurable (Xc i) := measurable_cmcCoupledState X a M P
  have hac : ∀ i, Measurable (ac i) := measurable_cmcCoupledAction X a M P
  rw [isControlledMarkovChain_natural_iff_cylinder Xc ac hXc hac M (cmcCoupledMeasure X a M P)]
  refine ⟨hM, fun n w t ↦ ?_⟩
  let sₙ := (w ⟨n, Nat.lt_succ_self n⟩).1
  let lₙ := (w ⟨n, Nat.lt_succ_self n⟩).2
  let idxS : CMCCoupledIndex S A := Sum.inr (Sum.inl ((sₙ, lₙ), cmcPathVisitCount w n le_rfl))
  -- Step 1: Show the next-state coordinate `idxS` is fresh relative to the history finset of `w`.
  have hS_not_mem : idxS ∉ cmcCoupledPathFinset w := by
    simp only [cmcCoupledPathFinset_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨by simp [idxS], fun k hk ↦ ?_, fun k ↦ by simp [idxS, cmcCoupledActionIndex_def]⟩
    rw [cmcCoupledStateIndex_def] at hk
    dsimp only [idxS] at hk
    have hpair : w ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = (sₙ, lₙ) ∧
        cmcPathVisitCount w k.1 (Nat.le_of_lt k.2) = cmcPathVisitCount w n le_rfl := by
      simpa [Prod.ext_iff] using hk
    exact Nat.ne_of_lt (cmcPathVisitCount_lt_of_lt w k.2 le_rfl hpair.1) hpair.2
  -- Step 2: Identify `Xc (n + 1) ω` with the fresh coordinate `ω idxS` on `cmcHistoryEvent`.
  have h_st_of_hist : ∀ ω ∈ cmcHistoryEvent Xc ac n w, Xc (n + 1) ω = ω idxS := by
    intro ω h_hist
    rw [mem_cmcHistoryEvent_iff] at h_hist
    have hn_pair : cmcCoupledPair X a M P n ω = (sₙ, lₙ) :=
      Prod.ext (congrArg Prod.fst (h_hist ⟨n, Nat.lt_succ_self n⟩))
        (congrArg Prod.snd (h_hist ⟨n, Nat.lt_succ_self n⟩))
    have htau := cmcVisitCount_cmcCoupled_eq_pathVisitCount X a M P w ω n le_rfl
      (fun j hj ↦ h_hist ⟨j, Nat.lt_succ_of_le hj⟩)
    change cmcCoupledState X a M P (n + 1) ω = ω idxS
    rw [cmcCoupledState_succ]
    dsimp only
    rw [htau, hn_pair]
  -- Step 3: Express `cmcHistoryEvent ∩ {Xc (n + 1) = t}` as a product cylinder on `insert idxS`.
  have h_inter_eq : cmcHistoryEvent Xc ac n w ∩ {ω | Xc (n + 1) ω = t} =
      ((insert idxS (cmcCoupledPathFinset w) : Finset (CMCCoupledIndex S A)) :
        Set (CMCCoupledIndex S A)).pi (Function.update (cmcCoupledPathSet w) idxS {t}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Finset.mem_insert]
    constructor
    · rintro ⟨h_hist, h_next⟩ idx hidx
      rcases hidx with rfl | h_in
      · rw [Function.update_self, Set.mem_singleton_iff]
        exact (h_st_of_hist ω h_hist) ▸ h_next
      · have hne : idx ≠ idxS := fun h ↦ hS_not_mem (h ▸ h_in)
        rw [Function.update_of_ne hne]
        rw [cmcCoupled_historyEvent_eq_pi, Set.mem_pi] at h_hist
        exact h_hist idx h_in
    · intro hpi
      have h_hist : ω ∈ cmcHistoryEvent Xc ac n w := by
        rw [cmcCoupled_historyEvent_eq_pi, Set.mem_pi]
        intro idx h_in
        have hne : idx ≠ idxS := fun h ↦ hS_not_mem (h ▸ h_in)
        have h_mem := hpi idx (Or.inr h_in)
        rwa [Function.update_of_ne hne] at h_mem
      refine ⟨h_hist, ?_⟩
      have h_mem_t := hpi idxS (Or.inl rfl)
      rw [Function.update_self, Set.mem_singleton_iff] at h_mem_t
      exact (h_st_of_hist ω h_hist).trans h_mem_t
  -- Step 4: Evaluate the infinite product measure on the cylinder and pass to real probabilities.
  have h_meas_upd : ∀ idx ∈ insert idxS (cmcCoupledPathFinset w),
      MeasurableSet (Function.update (cmcCoupledPathSet w) idxS {t} idx) := by
    intro idx _
    by_cases h : idx = idxS
    · subst h; rw [Function.update_self]; exact measurableSet_singleton t
    · rw [Function.update_of_ne h]; exact measurableSet_cmcCoupledPathSet w idx
  have h_meas_eq : cmcCoupledMeasure X a M P (cmcHistoryEvent Xc ac n w ∩ {ω | Xc (n + 1) ω = t}) =
      cmcCoupledFiberMeasure X a M P idxS {t} *
        cmcCoupledMeasure X a M P (cmcHistoryEvent Xc ac n w) := by
    rw [h_inter_eq, cmcCoupled_historyEvent_eq_pi, cmcCoupledMeasure_def,
      Measure.infinitePi_pi (cmcCoupledFiberMeasure X a M P) h_meas_upd,
      Measure.infinitePi_pi (cmcCoupledFiberMeasure X a M P)
        (fun idx _ ↦ measurableSet_cmcCoupledPathSet w idx),
      Finset.prod_insert hS_not_mem, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun idx hidx ↦ ?_
    have hne : idx ≠ idxS := fun h ↦ hS_not_mem (h ▸ hidx)
    rw [Function.update_of_ne hne]
  rw [Measure.real, h_meas_eq, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  exact congrArg (· * (cmcCoupledMeasure X a M P).real (cmcHistoryEvent Xc ac n w))
    (cmcCoupledFiberMeasure_state_measureReal X a M P (hM lₙ) sₙ t _)

/-- The coupled process `(cmcCoupledState X a M P, cmcCoupledAction X a M P)` under
`cmcCoupledMeasure X a M P` is a controlled Markov chain with transition matrices `M` with
respect to its natural filtration. -/
theorem isControlledMarkovChain_cmcCoupled
    {X : ℕ → Ω → S} {a : ℕ → Ω → A} {ℱ : Filtration ℕ mΩ} {M : A → S → S → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hcmc : IsControlledMarkovChain X a ℱ M P) :
    IsControlledMarkovChain (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
      (cmcNaturalFiltration (cmcCoupledState X a M P) (cmcCoupledAction X a M P)
        (measurable_cmcCoupledState X a M P) (measurable_cmcCoupledAction X a M P))
      M (cmcCoupledMeasure X a M P) :=
  isControlledMarkovChain_cmcCoupled_of_stochastic X a M P hcmc.stochastic

end ArrayRepresentationAndMarkov

end ProbabilityTheory
