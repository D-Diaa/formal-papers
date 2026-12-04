/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import PaperLib.Probability.MarkovChain.AbsorbingBellman
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Kolmogorov Path-Space Law and Hitting Expectations for Finite Markov Chains

Let `P : Cslib.Probability.MarkovChain S` be a homogeneous discrete-time Markov chain on a finite
discrete measurable space `S`, and let `T : Set S` be a target subset of states. Using the
Kolmogorov path-space measure `TauCeti.Probability.markovChainLaw` on `ℕ → S` and first hitting
times `MeasureTheory.hittingAfter`, this module identifies the discrete Bellman value vectors
`reachVal`, `sspVal`, and finite-horizon avoidance probabilities `survivalSet` from
`PaperLib.Probability.MarkovChain.AbsorbingBellman` with expectations and probabilities on the
canonical trajectory space `ℕ → S`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.pathLaw`: Kolmogorov probability measure on `ℕ → S` started at `s`
  with transition kernel `ProbabilityTheory.Kernel.ofPMF P.step`.
* `PaperLib.ProbabilityTheory.reachPayoff`: path-space weighted reachability payoff `w(ω_{t*})`
  (`0` if `T` is never reached).
* `PaperLib.ProbabilityTheory.sspPayoff`: path-space cumulative hitting cost
  `∑_{k = 0}^{t*} ENNReal.ofReal (w (ω k))` (`⊤` if `T` is never reached).

## Main results

* `PaperLib.ProbabilityTheory.reachPayoff_of_zero_mem`,
  `PaperLib.ProbabilityTheory.sspPayoff_of_zero_mem`: immediate base-case evaluation when `ω 0 ∈ T`.
* `PaperLib.ProbabilityTheory.pathLaw_real_avoid_eq_survivalSet`: finite-horizon target-avoidance
  probability `(pathLaw P s).real {ω | ∀ k ≤ t, ω k ∉ T}` equals `survivalSet P T t s`.
* `PaperLib.ProbabilityTheory.pathLaw_eventually_mem_eq_one`: under `AllReachSet P T`, trajectories
  hit `T` almost surely (`pathLaw P s {ω | ∃ t, ω t ∈ T} = 1`).
* `PaperLib.ProbabilityTheory.integral_reachPayoff_eq_reachVal`: Bochner expectation of
  `reachPayoff T w` under `pathLaw P s` equals `reachVal P T w s`.
* `PaperLib.ProbabilityTheory.toReal_lintegral_sspPayoff_eq_sspVal`: for `0 ≤ w`, the Lebesgue
  integral `∫⁻ ω, sspPayoff T w ω ∂(pathLaw P s)` is finite and its `.toReal` equals
  `sspVal P T w s`.

## References

* C. Baier and J.-P. Katoen, *Principles of Model Checking* (2008), MIT Press, Cambridge, MA,
  Chapter 10, ISBN 978-0-262-02649-9.
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming* (2014),
  Wiley Series in Probability and Statistics, Chapter 7, ISBN 978-1-118-62587-3,
  doi:10.1002/9780470316887.

## Tags

Markov chain, Kolmogorov extension, hitting time, reachability, stochastic shortest path
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section HittingPayoffs

variable {S : Type*}

/-- Path-space **weighted reachability payoff** `w(ω_{t*}) · 1_{t* < ∞}` where
`t* = hittingAfter (fun n ω ↦ ω n) T 0 ω` is the first hitting time of `T`. -/
@[expose] def reachPayoff (T : Set S) (w : S → ℝ) (ω : ℕ → S) : ℝ :=
  match MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω with
  | some t => w (ω t)
  | none => 0

/-- Path-space **stochastic shortest path (SSP) payoff** `∑_{k = 0}^{t*} w(ω_k)` in `ℝ≥0∞` (`⊤`
when `T` is never reached). -/
@[expose] def sspPayoff (T : Set S) (w : S → ℝ) (ω : ℕ → S) : ℝ≥0∞ :=
  match MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω with
  | some t => ∑ k ∈ Finset.range (t + 1), ENNReal.ofReal (w (ω k))
  | none => ⊤

private def firstHitCylinder (T : Set S) (t : ℕ) : Set (ℕ → S) :=
  {ω : ℕ → S | (∀ k < t, ω k ∉ T) ∧ ω t ∈ T}

private theorem hittingAfter_eq_coe_iff (T : Set S) (t : ℕ) (ω : ℕ → S) :
    MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω = WithTop.some t ↔
      ω ∈ firstHitCylinder T t := by
  rw [congrFun (MeasureTheory.hittingAfter_def (fun n (x : ℕ → S) ↦ x n) T 0) ω]
  dsimp only [firstHitCylinder, Set.mem_ofPred_eq]
  split_ifs with hex
  · have hex' : ({i : ℕ | 0 ≤ i ∧ ω i ∈ T}).Nonempty := hex
    constructor
    · intro heq
      injection heq with heq
      subst heq
      refine ⟨fun k hk hkT ↦ ?_, (Nat.sInf_mem hex').2⟩
      exact not_le_of_gt hk (Nat.sInf_le (s := {i : ℕ | 0 ≤ i ∧ ω i ∈ T}) ⟨Nat.zero_le k, hkT⟩)
    · rintro ⟨hless, hmem⟩
      congr 1
      refine le_antisymm (Nat.sInf_le ⟨Nat.zero_le t, hmem⟩) (le_csInf hex' fun j hj ↦ ?_)
      by_contra! hlt
      exact hless j hlt hj.2
  · constructor
    · intro htop
      exact absurd htop WithTop.top_ne_coe
    · rintro ⟨_, hmem⟩
      exact absurd ⟨t, Nat.zero_le t, hmem⟩ hex

private theorem hittingAfter_of_zero_mem {T : Set S} {ω : ℕ → S} (h0 : ω 0 ∈ T) :
    MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω = WithTop.some 0 :=
  (hittingAfter_eq_coe_iff T 0 ω).mpr ⟨by simp, h0⟩

/-- If `ω 0 ∈ T`, the weighted reachability payoff equals `w (ω 0)` immediately. -/
@[simp] theorem reachPayoff_of_zero_mem {T : Set S} (w : S → ℝ) {ω : ℕ → S} (h0 : ω 0 ∈ T) :
    reachPayoff T w ω = w (ω 0) := by
  simp [reachPayoff, hittingAfter_of_zero_mem h0]

/-- If `ω 0 ∈ T`, the SSP payoff equals `ENNReal.ofReal (w (ω 0))` immediately. -/
@[simp] theorem sspPayoff_of_zero_mem {T : Set S} (w : S → ℝ) {ω : ℕ → S} (h0 : ω 0 ∈ T) :
    sspPayoff T w ω = ENNReal.ofReal (w (ω 0)) := by
  simp [sspPayoff, hittingAfter_of_zero_mem h0]

private theorem hittingAfter_of_zero_notMem {T : Set S} {ω : ℕ → S} (h0 : ω 0 ∉ T) :
    MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω =
      match MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0
          (TauCeti.Probability.shift S ω) with
      | some k => WithTop.some (k + 1)
      | none => ⊤ := by
  cases hh : MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0
      (TauCeti.Probability.shift S ω) with
  | top =>
    change MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω = ⊤
    by_contra hne
    cases hh0 : MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω with
    | top => exact hne hh0
    | coe t =>
      have hc := (hittingAfter_eq_coe_iff T t ω).mp hh0
      rcases t with _ | k
      · exact h0 hc.2
      · have hsh : TauCeti.Probability.shift S ω ∈ firstHitCylinder T k := by
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · simpa [TauCeti.Probability.shift_apply] using hc.1 (j + 1) (by omega)
          · simpa [TauCeti.Probability.shift_apply] using hc.2
        have := (hittingAfter_eq_coe_iff T k (TauCeti.Probability.shift S ω)).mpr hsh
        rw [hh] at this
        exact WithTop.top_ne_coe this
  | coe k =>
    change MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω = WithTop.some (k + 1)
    have hc := (hittingAfter_eq_coe_iff T k (TauCeti.Probability.shift S ω)).mp hh
    refine (hittingAfter_eq_coe_iff T (k + 1) ω).mpr ⟨fun j hj ↦ ?_, ?_⟩
    · rcases j with _ | m
      · exact h0
      · simpa [TauCeti.Probability.shift_apply] using hc.1 m (by omega)
    · simpa [TauCeti.Probability.shift_apply] using hc.2

end HittingPayoffs

section MeasurablePayoffs

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

private theorem measurableSet_firstHitCylinder (T : Set S) (t : ℕ) :
    MeasurableSet (firstHitCylinder T t) := by
  have heq : firstHitCylinder T t =
      (⋂ k ∈ Finset.range t, (fun ω : ℕ → S ↦ ω k) ⁻¹' Tᶜ) ∩ (fun ω : ℕ → S ↦ ω t) ⁻¹' T := by
    ext ω; simp [firstHitCylinder]
  rw [heq]
  refine ((Finset.range t).measurableSet_biInter fun k _ ↦ ?_).inter ?_
  · exact MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
  · exact MeasurableSet.of_discrete.preimage (measurable_pi_apply t)

private theorem measurable_reachPayoff [Countable S] (T : Set S) (w : S → ℝ) :
    Measurable (reachPayoff T w) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hdecomp : reachPayoff T w ⁻¹' Set.Ioi c =
      (⋃ t : ℕ, firstHitCylinder T t ∩ (fun ω : ℕ → S ↦ w (ω t)) ⁻¹' Set.Ioi c) ∪
        ((⋃ t : ℕ, firstHitCylinder T t)ᶜ ∩ {ω : ℕ → S | c < (0 : ℝ)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq, reachPayoff]
    cases hh : MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω with
    | top =>
      have hnot : ∀ t : ℕ, ω ∉ firstHitCylinder T t := fun t ht ↦ by
        have := (hittingAfter_eq_coe_iff T t ω).mpr ht
        rw [hh] at this
        exact WithTop.top_ne_coe this
      simp [hnot]
    | coe t =>
      have hmem : ω ∈ firstHitCylinder T t := (hittingAfter_eq_coe_iff T t ω).mp hh
      change c < w (ω t) ↔ _
      constructor
      · intro hc
        exact Or.inl ⟨t, hmem, hc⟩
      · rintro (⟨t', ht', hc⟩ | ⟨hnot, _⟩)
        · have ht_eq : WithTop.some t' = WithTop.some t :=
            ((hittingAfter_eq_coe_iff T t' ω).mpr ht').symm.trans hh
          cases Option.some.injEq _ _ ▸ ht_eq
          exact hc
        · exact absurd ⟨t, hmem⟩ hnot
  rw [hdecomp]
  refine (MeasurableSet.iUnion fun t ↦ (measurableSet_firstHitCylinder T t).inter ?_).union
    ((MeasurableSet.iUnion (measurableSet_firstHitCylinder T)).compl.inter ?_)
  · exact measurableSet_Ioi.preimage ((measurable_of_countable w).comp (measurable_pi_apply t))
  · by_cases hc : c < 0 <;> simp [hc]

private theorem measurable_sspPayoff [Countable S] (T : Set S) (w : S → ℝ) :
    Measurable (sspPayoff T w) := by
  refine measurable_of_Iio fun c ↦ ?_
  have hdecomp : sspPayoff T w ⁻¹' Set.Iio c =
      (⋃ t : ℕ, firstHitCylinder T t ∩
        (fun ω : ℕ → S ↦ ∑ k ∈ Finset.range (t + 1), ENNReal.ofReal (w (ω k))) ⁻¹' Set.Iio c) ∪
        ((⋃ t : ℕ, firstHitCylinder T t)ᶜ ∩ {ω : ℕ → S | (⊤ : ℝ≥0∞) < c}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq, sspPayoff]
    cases hh : MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω with
    | top =>
      have hnot : ∀ t : ℕ, ω ∉ firstHitCylinder T t := fun t ht ↦ by
        have := (hittingAfter_eq_coe_iff T t ω).mpr ht
        rw [hh] at this
        exact WithTop.top_ne_coe this
      simp [hnot]
    | coe t =>
      have hmem : ω ∈ firstHitCylinder T t := (hittingAfter_eq_coe_iff T t ω).mp hh
      change ∑ k ∈ Finset.range (t + 1), ENNReal.ofReal (w (ω k)) < c ↔ _
      constructor
      · intro hc
        exact Or.inl ⟨t, hmem, hc⟩
      · rintro (⟨t', ht', hc⟩ | ⟨hnot, _⟩)
        · have ht_eq : WithTop.some t' = WithTop.some t :=
            ((hittingAfter_eq_coe_iff T t' ω).mpr ht').symm.trans hh
          cases Option.some.injEq _ _ ▸ ht_eq
          exact hc
        · exact absurd ⟨t, hmem⟩ hnot
  rw [hdecomp]
  refine (MeasurableSet.iUnion fun t ↦ (measurableSet_firstHitCylinder T t).inter ?_).union
    ((MeasurableSet.iUnion (measurableSet_firstHitCylinder T)).compl.inter (by simp))
  refine measurableSet_Iio.preimage (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact ENNReal.measurable_ofReal.comp ((measurable_of_countable w).comp (measurable_pi_apply k))

end MeasurablePayoffs

section PathMeasureBridge

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Kolmogorov path-space probability measure on `ℕ → S` started at `s` for a discrete Markov chain
`P : Cslib.Probability.MarkovChain S`. -/
def pathLaw (P : Cslib.Probability.MarkovChain S) (s : S) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) (ProbabilityTheory.Kernel.ofPMF P.step)

instance (P : Cslib.Probability.MarkovChain S) (s : S) : IsProbabilityMeasure (pathLaw P s) := by
  unfold pathLaw
  infer_instance

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ I, μ i) A = ∑ i ∈ I, μ i A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih => simp [Finset.sum_insert ha, ih]

private theorem lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂∑ i ∈ I, μ i) = ∑ i ∈ I, ∫⁻ x, f x ∂μ i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private theorem integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ I, Integrable f (μ i)) :
    Integrable f (∑ i ∈ I, μ i) ∧ (∫ x, f x ∂∑ i ∈ I, μ i) = ∑ i ∈ I, ∫ x, f x ∂μ i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a J ha ih =>
    obtain ⟨hfJ, hIJ⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a J)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure hfJ, by rw [integral_add_measure hfa hfJ, hIJ]⟩

private theorem integrable_reachPayoff (P : Cslib.Probability.MarkovChain S) (T : Set S)
    (w : S → ℝ) (s : S) : Integrable (reachPayoff T w) (pathLaw P s) := by
  refine Integrable.of_bound (measurable_reachPayoff T w).aestronglyMeasurable ‖w‖
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [reachPayoff]
  cases hh : MeasureTheory.hittingAfter (fun n (x : ℕ → S) ↦ x n) T 0 ω with
  | top => simp
  | coe t => exact norm_le_pi_norm w (ω t)

private theorem pathLaw_map_shift (P : Cslib.Probability.MarkovChain S) (s : S) :
    (pathLaw P s).map (TauCeti.Probability.shift S) =
      ∑ s' : S, (P s s') • pathLaw P s' := by
  let κ := ProbabilityTheory.Kernel.ofPMF P.step
  have hshift := MeasureTheory.Measure.markovChainLaw_map_shift_iterate (Measure.dirac s) κ 1
  rw [Function.iterate_one] at hshift
  have hpow : ((κ ^ 1 : ProbabilityTheory.Kernel S S) ∘ₘ Measure.dirac s) = (P s).toMeasure := by
    rw [pow_one (a := κ), Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _),
      ProbabilityTheory.Kernel.ofPMF_apply]
  have hpmf : (P s).toMeasure = ∑ s' : S, (P s s') • Measure.dirac s' := by
    ext A hA
    rw [(P s).toMeasure_apply hA, tsum_fintype, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    by_cases hs' : s' ∈ A <;> simp [hs']
  rw [pathLaw, hshift, hpow, MeasureTheory.Measure.markovChainLaw_eq_comp, hpmf]
  ext A hA
  rw [Measure.bind_apply hA (ProbabilityTheory.Kernel.aemeasurable _),
    finset_sum_measure_apply, lintegral_finset_sum_measure_aux]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (ProbabilityTheory.Kernel.measurable_coe _ hA),
    ProbabilityTheory.Kernel.markovChainKernel_apply, smul_apply, smul_eq_mul]
  rfl

/-- **Kolmogorov path-space representation of `reachVal`**: when `AllReachSet P T` holds, the
unique Bellman fixed point `reachVal P T w s` equals the path-space Bochner expectation
`∫ ω, reachPayoff T w ω ∂(pathLaw P s)`. -/
theorem integral_reachPayoff_eq_reachVal {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (w : S → ℝ) (s : S) :
    (∫ ω, reachPayoff T w ω ∂pathLaw P s) = reachVal P T w s := by
  let g : S → ℝ := fun x ↦ ∫ ω, reachPayoff T w ω ∂pathLaw P x
  suffices hg : g = reachVal P T w from congrFun hg s
  refine affineBellman_fixedPt_unique hreach (funext fun x ↦ ?_)
  have hae0 : ∀ᵐ ω ∂pathLaw P x, ω 0 = x :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ x
  by_cases hx : x ∈ T
  · rw [affineBellman_of_mem _ _ _ _ hx]
    have hae : reachPayoff T w =ᵐ[pathLaw P x] fun _ ↦ w x := by
      filter_upwards [hae0] with ω hω0
      have hh := hittingAfter_of_zero_mem (hω0.symm ▸ hx)
      rw [reachPayoff, hh]
      exact congrArg w hω0
    symm
    rw [show g x = ∫ ω, reachPayoff T w ω ∂pathLaw P x from rfl, integral_congr_ae hae,
      integral_const, probReal_univ, one_smul]
  · rw [affineBellman_of_notMem _ _ _ _ hx, Pi.zero_apply, zero_add]
    have hae : reachPayoff T w =ᵐ[pathLaw P x]
        fun ω ↦ reachPayoff T w (TauCeti.Probability.shift S ω) := by
      filter_upwards [hae0] with ω hω0
      have hh := hittingAfter_of_zero_notMem (hω0.symm ▸ hx)
      rw [reachPayoff, hh]
      cases hh' : MeasureTheory.hittingAfter (fun n (y : ℕ → S) ↦ y n) T 0
          (TauCeti.Probability.shift S ω) with
      | top => simp [reachPayoff, hh']
      | coe k =>
        simp [reachPayoff, hh', TauCeti.Probability.shift_apply]
    symm
    calc g x
        = ∫ ω, reachPayoff T w (TauCeti.Probability.shift S ω) ∂pathLaw P x :=
          integral_congr_ae hae
      _ = ∫ ω, reachPayoff T w ω ∂((pathLaw P x).map (TauCeti.Probability.shift S)) := by
          rw [integral_map (TauCeti.Probability.measurable_shift.aemeasurable)
            (measurable_reachPayoff T w).aestronglyMeasurable]
      _ = ∫ ω, reachPayoff T w ω ∂(∑ s' : S, (P x s') • pathLaw P s') := by
          rw [pathLaw_map_shift]
      _ = ∑ s' : S, (P x s').toReal * g s' := by
          rw [(integrable_and_integral_finset_sum Finset.univ
            (fun s' ↦ (P x s') • pathLaw P s') fun s' _ ↦
              (integrable_reachPayoff P T w s').smul_measure ((P x).apply_ne_top s')).2]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [integral_smul_measure, smul_eq_mul]
      _ = expectStep P g x := rfl

/-- Finite-horizon target-avoidance identity on Kolmogorov path space: `(pathLaw P s).real` of the
event `{ω | ∀ k ≤ t, ω k ∉ T}` equals `survivalSet P T t s`. -/
theorem pathLaw_real_avoid_eq_survivalSet (P : Cslib.Probability.MarkovChain S) (T : Set S) :
    ∀ (t : ℕ) (s : S),
      (pathLaw P s).real {ω : ℕ → S | ∀ k ≤ t, ω k ∉ T} = survivalSet P T t s
  | 0, s => by
    have hae0 : ∀ᵐ ω ∂pathLaw P s, ω 0 = s :=
      TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ s
    by_cases hs : s ∈ T
    · rw [survivalSet_zero_of_mem P hs]
      have h0 : pathLaw P s {ω : ℕ → S | ∀ k ≤ 0, ω k ∉ T} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae0] with ω hω0 hmem
        exact hmem 0 le_rfl (hω0.symm ▸ hs)
      rw [Measure.real, h0, ENNReal.toReal_zero]
    · rw [survivalSet_zero_of_notMem P hs]
      have hmeas0 : MeasurableSet {ω : ℕ → S | ∀ k ≤ 0, ω k ∉ T} := by
        have heq : {ω : ℕ → S | ∀ k ≤ 0, ω k ∉ T} = (fun ω : ℕ → S ↦ ω 0) ⁻¹' Tᶜ := by
          ext ω; simp
        rw [heq]
        exact MeasurableSet.of_discrete.preimage (measurable_pi_apply 0)
      have hc0 : pathLaw P s {ω : ℕ → S | ∀ k ≤ 0, ω k ∉ T}ᶜ = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae0] with ω hω0 hnot
        apply hnot
        intro k hk0
        obtain rfl : k = 0 := by omega
        simpa [hω0] using hs
      have h1 : pathLaw P s {ω : ℕ → S | ∀ k ≤ 0, ω k ∉ T} = 1 := by
        have hsub := prob_compl_eq_one_sub hmeas0 (μ := pathLaw P s)
        rw [hc0] at hsub
        exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hsub.symm)
      rw [Measure.real, h1, ENNReal.toReal_one]
  | t + 1, s => by
    have hae0 : ∀ᵐ ω ∂pathLaw P s, ω 0 = s :=
      TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ s
    by_cases hs : s ∈ T
    · rw [survivalSet_of_mem P (t + 1) hs]
      have h0 : pathLaw P s {ω : ℕ → S | ∀ k ≤ t + 1, ω k ∉ T} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae0] with ω hω0 hmem
        exact hmem 0 (Nat.zero_le _) (hω0.symm ▸ hs)
      rw [Measure.real, h0, ENNReal.toReal_zero]
    · rw [survivalSet_succ_of_notMem P t hs]
      let A : Set (ℕ → S) := {ω | ∀ k ≤ t, ω k ∉ T}
      have hA : MeasurableSet A := by
        have hA_eq : A = ⋂ k ∈ Finset.range (t + 1), (fun ω : ℕ → S ↦ ω k) ⁻¹' Tᶜ := by
          ext ω; simp [A]
        rw [hA_eq]
        exact (Finset.range (t + 1)).measurableSet_biInter fun k _ ↦
          MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
      have hae_eq : ({ω : ℕ → S | ∀ k ≤ t + 1, ω k ∉ T} : Set (ℕ → S)) =ᵐ[pathLaw P s]
          TauCeti.Probability.shift S ⁻¹' A := by
        filter_upwards [hae0] with ω hω0
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, A]
        refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
        · simpa [TauCeti.Probability.shift_apply] using h (k + 1) (by omega)
        · rcases k with _ | m
          · simpa [hω0] using hs
          · exact h m (by omega)
      have hmeas : pathLaw P s {ω : ℕ → S | ∀ k ≤ t + 1, ω k ∉ T} =
          ∑ s' : S, P s s' * pathLaw P s' A := by
        rw [measure_congr hae_eq,
          ← Measure.map_apply TauCeti.Probability.measurable_shift hA, pathLaw_map_shift,
          finset_sum_measure_apply]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        simp [smul_eq_mul]
      have htop : ∀ s' ∈ (Finset.univ : Finset S), P s s' * pathLaw P s' A ≠ ⊤ := fun s' _ ↦
        ENNReal.mul_ne_top ((P s).apply_ne_top s') (measure_ne_top _ _)
      simp only [Measure.real, hmeas, ENNReal.toReal_sum htop, ENNReal.toReal_mul]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [show (pathLaw P s' A).toReal = (pathLaw P s').real A from rfl,
        pathLaw_real_avoid_eq_survivalSet P T t s']

/-- When `AllReachSet P T` holds, `pathLaw P s` reaches `T` almost surely (`ℙ_s(∃ t, ω_t ∈ T) = 1`).
-/
theorem pathLaw_eventually_mem_eq_one {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (s : S) :
    pathLaw P s {ω : ℕ → S | ∃ t : ℕ, ω t ∈ T} = 1 := by
  suffices hcompl : pathLaw P s {ω : ℕ → S | ∀ t : ℕ, ω t ∉ T} = 0 by
    have heq : {ω : ℕ → S | ∃ t : ℕ, ω t ∈ T} = {ω : ℕ → S | ∀ t : ℕ, ω t ∉ T}ᶜ := by
      ext ω; simp
    have hmeas : MeasurableSet {ω : ℕ → S | ∀ t : ℕ, ω t ∉ T} := by
      have : {ω : ℕ → S | ∀ t : ℕ, ω t ∉ T} = ⋂ t : ℕ, (fun ω : ℕ → S ↦ ω t) ⁻¹' Tᶜ := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun t ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply t)
    rw [heq, prob_compl_eq_one_sub hmeas, hcompl, tsub_zero]
  set k := numLevels P T
  by_cases hk0 : k = 0
  · have hsT : s ∈ T := by
      have h0 : levelIndex P T s ≤ 0 := hk0 ▸ levelIndex_le_numLevels P T s
      exact (levelIndex_eq_zero_iff_of_allReachSet hreach s).mp (by omega)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ s] with ω hω0 hmem
    exact hmem 0 (hω0.symm ▸ hsT)
  · have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - (minPosProb P) ^ k) ^ m)) atTop
        (𝓝 0) := by
      have hlt1 : 1 - (minPosProb P) ^ k < 1 := by linarith [pow_pos (minPosProb_pos P) k]
      have hnn : 0 ≤ 1 - (minPosProb P) ^ k :=
        sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos P).le (minPosProb_le_one P))
      simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1)
    refine le_antisymm (ge_of_tendsto' htend0 fun m ↦ ?_) zero_le
    have hsub : {ω : ℕ → S | ∀ t : ℕ, ω t ∉ T} ⊆ {ω : ℕ → S | ∀ j ≤ k * (m + 1), ω j ∉ T} :=
      fun ω h j _ ↦ h j
    refine (measure_mono hsub).trans ?_
    have hreal := pathLaw_real_avoid_eq_survivalSet P T (k * (m + 1)) s
    have hsurv : survivalSet P T (k * (m + 1)) s ≤
        (1 - (minPosProb P) ^ levelIndex P T s) * (1 - (minPosProb P) ^ k) ^ m :=
      survivalSet_mul_numLevels_le hreach (Nat.succ_pos m) (s := s) rfl
    have hle1 : 1 - (minPosProb P) ^ levelIndex P T s ≤ 1 := by
      linarith [pow_nonneg (minPosProb_pos P).le (levelIndex P T s)]
    have hpow_nn : 0 ≤ (1 - (minPosProb P) ^ k) ^ m :=
      pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos P).le (minPosProb_le_one P))) m
    have hle_m : survivalSet P T (k * (m + 1)) s ≤ (1 - (minPosProb P) ^ k) ^ m := by nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (pathLaw P s) _), ← Measure.real, hreal]
    exact ENNReal.ofReal_le_ofReal hle_m

/-- **Kolmogorov path-space representation of `sspVal`**: when `AllReachSet P T` and `0 ≤ w`, the
Lebesgue integral `∫⁻ ω, sspPayoff T w ω ∂(pathLaw P s)` is finite and its `.toReal` equals the
unique Bellman fixed point `sspVal P T w s`. -/
theorem toReal_lintegral_sspPayoff_eq_sspVal {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (s : S) :
    (∫⁻ ω, sspPayoff T w ω ∂pathLaw P s).toReal = sspVal P T w s ∧
      (∫⁻ ω, sspPayoff T w ω ∂pathLaw P s) ≠ ⊤ := by
  set W : ℝ≥0∞ := ENNReal.ofReal ‖w‖
  have hle_sum : ∀ x : S, (∫⁻ ω, sspPayoff T w ω ∂pathLaw P x) ≤
      W + ∑' t : ℕ, W * ENNReal.ofReal (survivalSet P T t x) := by
    intro x
    have hae_hit : ∀ᵐ ω ∂pathLaw P x, ∃ t : ℕ, ω t ∈ T := by
      rw [ae_iff]
      have heq : {ω : ℕ → S | ¬ ∃ t : ℕ, ω t ∈ T} = {ω : ℕ → S | ∃ t : ℕ, ω t ∈ T}ᶜ := rfl
      have hmeas : MeasurableSet {ω : ℕ → S | ∃ t : ℕ, ω t ∈ T} := by
        have hunion : {ω : ℕ → S | ∃ t : ℕ, ω t ∈ T} =
            ⋃ t : ℕ, (fun ω : ℕ → S ↦ ω t) ⁻¹' T := by ext ω; simp
        rw [hunion]
        exact MeasurableSet.iUnion fun t ↦
          MeasurableSet.of_discrete.preimage (measurable_pi_apply t)
      rw [heq, measure_compl hmeas (measure_ne_top _ _), pathLaw_eventually_mem_eq_one hreach x,
        measure_univ, tsub_self]
    have hae_bound : ∀ᵐ ω ∂pathLaw P x, sspPayoff T w ω ≤
        W + ∑' t : ℕ, Set.indicator {y : ℕ → S | ∀ k ≤ t, y k ∉ T} (fun _ ↦ W) ω := by
      filter_upwards [hae_hit] with ω hhit
      cases hh : MeasureTheory.hittingAfter (fun n (y : ℕ → S) ↦ y n) T 0 ω with
      | top =>
        rcases hhit with ⟨t₀, ht₀⟩
        have hex : ∃ j, 0 ≤ j ∧ ω j ∈ T := ⟨t₀, Nat.zero_le _, ht₀⟩
        rw [congrFun (MeasureTheory.hittingAfter_def (fun n (y : ℕ → S) ↦ y n) T 0) ω,
          ite_eq_left hex] at hh
        exact absurd hh WithTop.coe_ne_top
      | coe n =>
        have hc := (hittingAfter_eq_coe_iff T n ω).mp hh
        have hm_eq : sspPayoff T w ω = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (w (ω k)) := by
          rw [sspPayoff, hh]
        rw [hm_eq]
        have hsum_w : ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (w (ω k)) ≤
            W + (n : ℝ≥0∞) * W := by
          calc ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (w (ω k))
              ≤ ∑ _k ∈ Finset.range (n + 1), W :=
                Finset.sum_le_sum fun k _ ↦
                  ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (norm_le_pi_norm w (ω k)))
            _ = ((n : ℝ≥0∞) + 1) * W := by simp
            _ = W + (n : ℝ≥0∞) * W := by ring
        have hsum_ind : (n : ℝ≥0∞) * W ≤
            ∑' t : ℕ, Set.indicator {y : ℕ → S | ∀ k ≤ t, y k ∉ T} (fun _ ↦ W) ω := by
          calc (n : ℝ≥0∞) * W
              = ∑ _t ∈ Finset.range n, W := by simp
            _ = ∑ t ∈ Finset.range n,
                  Set.indicator {y : ℕ → S | ∀ k ≤ t, y k ∉ T} (fun _ ↦ W) ω := by
                refine Finset.sum_congr rfl fun t ht ↦ ?_
                have hmem : ω ∈ {y : ℕ → S | ∀ k ≤ t, y k ∉ T} := fun k hk ↦
                  hc.1 k (Nat.lt_of_le_of_lt hk (Finset.mem_range.mp ht))
                simp [hmem]
            _ ≤ _ := _root_.sum_le_tsum (Finset.range n)
        exact hsum_w.trans (add_le_add le_rfl hsum_ind)
    have hmeas_avoid : ∀ t : ℕ, MeasurableSet {y : ℕ → S | ∀ k ≤ t, y k ∉ T} := fun t ↦ by
      have heq : {y : ℕ → S | ∀ k ≤ t, y k ∉ T} =
          ⋂ k ∈ Finset.range (t + 1), (fun y : ℕ → S ↦ y k) ⁻¹' Tᶜ := by
        ext y; simp
      rw [heq]
      exact (Finset.range (t + 1)).measurableSet_biInter fun k _ ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
    calc (∫⁻ ω, sspPayoff T w ω ∂pathLaw P x)
        ≤ ∫⁻ ω, (W + ∑' t : ℕ, Set.indicator {y : ℕ → S | ∀ k ≤ t, y k ∉ T} (fun _ ↦ W) ω)
            ∂pathLaw P x := lintegral_mono_ae hae_bound
      _ = W + ∑' t : ℕ, W * pathLaw P x {y : ℕ → S | ∀ k ≤ t, y k ∉ T} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun t ↦ (measurable_const.indicator (hmeas_avoid t)).aemeasurable]
          congr 1
          refine tsum_congr fun t ↦ ?_
          rw [lintegral_indicator (hmeas_avoid t), lintegral_const, Measure.restrict_apply
            MeasurableSet.univ, Set.univ_inter]
      _ = W + ∑' t : ℕ, W * ENNReal.ofReal (survivalSet P T t x) := by
          congr 1
          refine tsum_congr fun t ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top (pathLaw P x) _), ← Measure.real,
            pathLaw_real_avoid_eq_survivalSet P T t x]
  have hfin : ∀ x : S, (∫⁻ ω, sspPayoff T w ω ∂pathLaw P x) ≠ ⊤ := by
    intro x
    set M := Fintype.card S + 1
    set c : ℝ := 1 - (minPosProb P) ^ Fintype.card S
    have hc0 : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos P).le (minPosProb_le_one P))
    have hc1 : c < 1 := by linarith [pow_pos (minPosProb_pos P) (Fintype.card S)]
    have hc_all : ∀ y, survivalSet P T M y ≤ c := fun y ↦ by
      have hy : levelIndex P T y ≤ M := (levelIndex_le_card P T y).trans (Nat.le_succ _)
      have h1 := (survivalSet_antitone P T y hy).trans
        (survivalSet_le_one_sub_pow_levelIndex hreach (s := y) rfl)
      have hpow : (minPosProb P) ^ Fintype.card S ≤ (minPosProb P) ^ levelIndex P T y :=
        pow_le_pow_of_le_one (minPosProb_pos P).le (minPosProb_le_one P) (levelIndex_le_card P T y)
      linarith
    have hgeom : ∀ (q r : ℕ), survivalSet P T (q * M + r) x ≤ c ^ q := by
      intro q r
      induction q with
      | zero => simpa using survivalSet_le_one P T r x
      | succ q ih =>
        calc survivalSet P T ((q + 1) * M + r) x
            = survivalSet P T ((q * M + r) + M) x := congrArg (survivalSet P T · x) (by ring)
          _ ≤ c * survivalSet P T (q * M + r) x := survivalSet_add_le hc_all _ x
          _ ≤ c * c ^ q := mul_le_mul_of_nonneg_left ih hc0
          _ = c ^ (q + 1) := (pow_succ' c q).symm
    have : NeZero M := ⟨Nat.succ_ne_zero _⟩
    have htsum_ne : (∑' t : ℕ, ENNReal.ofReal (survivalSet P T t x)) ≠ ⊤ := by
      rw [← (Nat.divModEquiv M).symm.tsum_eq, tsum_prod']
      refine ne_top_of_le_ne_top (b := ∑' q : ℕ, (M : ℝ≥0∞) * (ENNReal.ofReal c) ^ q) ?_ ?_
      · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have hc_lt : ENNReal.ofReal c < 1 := by
          simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hc1
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top M)
          (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hc_lt).ne')
      · refine tsum_le_tsum fun q ↦ ?_
        rw [tsum_fintype]
        calc ∑ r : Fin M, ENNReal.ofReal (survivalSet P T ((Nat.divModEquiv M).symm (q, r)) x)
            ≤ ∑ _r : Fin M, (ENNReal.ofReal c) ^ q := Finset.sum_le_sum fun r _ ↦ by
              rw [← ENNReal.ofReal_pow hc0]
              exact ENNReal.ofReal_le_ofReal (hgeom q r)
          _ = (M : ℝ≥0∞) * (ENNReal.ofReal c) ^ q := by simp
    refine ne_top_of_le_ne_top ?_ (hle_sum x)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top htsum_ne⟩
  let L : S → ℝ≥0∞ := fun x ↦ ∫⁻ ω, sspPayoff T w ω ∂pathLaw P x
  let g : S → ℝ := fun x ↦ (L x).toReal
  refine ⟨?_, hfin s⟩
  suffices hg : g = sspVal P T w from congrFun hg s
  refine affineBellman_fixedPt_unique hreach (funext fun x ↦ ?_)
  have hae0 : ∀ᵐ ω ∂pathLaw P x, ω 0 = x :=
    TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ x
  by_cases hx : x ∈ T
  · rw [affineBellman_of_mem _ _ _ _ hx]
    have hae : sspPayoff T w =ᵐ[pathLaw P x] fun _ ↦ ENNReal.ofReal (w x) := by
      filter_upwards [hae0] with ω hω0
      have hh := hittingAfter_of_zero_mem (hω0.symm ▸ hx)
      rw [sspPayoff, hh]
      change ∑ k ∈ Finset.range 1, ENNReal.ofReal (w (ω k)) = ENNReal.ofReal (w x)
      simp [hω0]
    have hLx : L x = ENNReal.ofReal (w x) := by
      simp [L, lintegral_congr_ae hae]
    simp [g, hLx, ENNReal.toReal_ofReal (hw x)]
  · rw [affineBellman_of_notMem _ _ _ _ hx]
    have hae : sspPayoff T w =ᵐ[pathLaw P x]
        fun ω ↦ ENNReal.ofReal (w x) + sspPayoff T w (TauCeti.Probability.shift S ω) := by
      filter_upwards [hae0] with ω hω0
      have hh := hittingAfter_of_zero_notMem (hω0.symm ▸ hx)
      cases hh' : MeasureTheory.hittingAfter (fun n (y : ℕ → S) ↦ y n) T 0
          (TauCeti.Probability.shift S ω) with
      | top =>
        rw [hh'] at hh
        change sspPayoff T w ω = _
        rw [sspPayoff, hh, sspPayoff, hh', add_top]
      | coe k =>
        rw [hh'] at hh
        have h1 : sspPayoff T w ω = ∑ j ∈ Finset.range (k + 1 + 1), ENNReal.ofReal (w (ω j)) := by
          rw [sspPayoff, hh]
        have h2 : sspPayoff T w (TauCeti.Probability.shift S ω) =
            ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (w (TauCeti.Probability.shift S ω j)) := by
          rw [sspPayoff, hh']
        rw [h1, h2, Finset.sum_range_succ', hω0, add_comm]
        congr 1
    have hLx : L x = ENNReal.ofReal (w x) + ∑ s' : S, P x s' * L s' := by
      calc L x
          = ∫⁻ ω, (ENNReal.ofReal (w x) + sspPayoff T w (TauCeti.Probability.shift S ω))
              ∂pathLaw P x := lintegral_congr_ae hae
        _ = ENNReal.ofReal (w x) +
              ∫⁻ ω, sspPayoff T w (TauCeti.Probability.shift S ω) ∂pathLaw P x := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal (w x) +
              ∫⁻ ω, sspPayoff T w ω ∂((pathLaw P x).map (TauCeti.Probability.shift S)) := by
            rw [lintegral_map (measurable_sspPayoff T w) TauCeti.Probability.measurable_shift]
        _ = ENNReal.ofReal (w x) + ∑ s' : S, P x s' * L s' := by
            rw [pathLaw_map_shift, lintegral_finset_sum_measure_aux]
            congr 1
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [lintegral_smul_measure, smul_eq_mul]
    have hsum_ne : (∑ s' : S, P x s' * L s') ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun s' _ ↦
        ENNReal.mul_lt_top ((P x).apply_ne_top s').lt_top (hfin s').lt_top).ne
    symm
    calc g x
        = (ENNReal.ofReal (w x) + ∑ s' : S, P x s' * L s').toReal := congrArg ENNReal.toReal hLx
      _ = w x + ∑ s' : S, (P x s').toReal * g s' := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hsum_ne, ENNReal.toReal_ofReal (hw x),
            ENNReal.toReal_sum fun s' _ ↦
              ENNReal.mul_ne_top ((P x).apply_ne_top s') (hfin s')]
          congr 1
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [ENNReal.toReal_mul]
      _ = w x + expectStep P g x := rfl

end PathMeasureBridge

section PrivateWitnesses

-- Non-vacuity witness on `Fin 2` verifying path-space hitting expectations.
example :
    ∃ (P : Cslib.Probability.MarkovChain (Fin 2)) (T : Set (Fin 2)) (w : Fin 2 → ℝ),
      AllReachSet P T ∧
      pathLaw P 1 {ω : ℕ → Fin 2 | ∃ t : ℕ, ω t ∈ T} = 1 ∧
      (∫ ω, reachPayoff T w ω ∂pathLaw P 1) = reachVal P T w 1 := by
  let P : Cslib.Probability.MarkovChain (Fin 2) := ⟨fun _ ↦ PMF.pure 0⟩
  let T : Set (Fin 2) := {0}
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hP1 : P 1 = PMF.pure 0 := rfl
  have hReach : AllReachSet P T := by
    intro x
    fin_cases x
    · exact reachesSet_of_mem rfl
    · exact ⟨0, rfl, Relation.ReflTransGen.single (by simp [hP1])⟩
  exact ⟨P, T, w, hReach, pathLaw_eventually_mem_eq_one hReach 1,
    integral_reachPayoff_eq_reachVal hReach w 1⟩

end PrivateWitnesses

end PaperLib.ProbabilityTheory
