module

public import PaperLib.Probability.InteractingParticle.ExclusionClockSpace
public import PaperLib.Probability.InteractingParticleSystem.ExclusionProcess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Monotone Ring Chains, Good Clock Events, and Finite-Volume Estimates for Exclusion Processes

This file builds on the canonical Poisson bond-clock space in
`PaperLib.Probability.InteractingParticle.ExclusionClockSpace` to prove exponential-series tail
bounds for forward and backward monotone ring chains, construct the canonical full-measure good
clock event on countable site spaces, and establish exact short-time zero-, single-, and
multi-ring probability estimates on finite volumes under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.HasFwdRingChain` and `PaperLib.ProbabilityTheory.HasBwdRingChain`:
  existence of strictly increasing or strictly decreasing `k`-step bond-ring chains in `(s, t]`
  starting from a site `x`.
* `PaperLib.ProbabilityTheory.exclusionGoodClocks`: full-measure good clock event requiring
  positive non-explosive inter-arrivals, absence of simultaneous rings, local finiteness of
  incident rings, and finite forward/backward causal depth.
* `PaperLib.ProbabilityTheory.truncRate` and `PaperLib.ProbabilityTheory.truncTotalRate`:
  finite-volume truncation of a jump-rate kernel `c` to `F × F` and its total bond-ring intensity.
* `PaperLib.ProbabilityTheory.silentRingsEvent`, `PaperLib.ProbabilityTheory.singleRingEvent`,
  and `PaperLib.ProbabilityTheory.multiRingEvent`: short-time zero-, single-, and multi-ring
  events on a finite volume `F` during `(s, s + h]`.

## Main results

* `PaperLib.ProbabilityTheory.measurableSet_hasFwdRingChain` and
  `PaperLib.ProbabilityTheory.measurableSet_hasBwdRingChain`: measurability of forward and
  backward ring-chain events on countable site spaces.
* `PaperLib.ProbabilityTheory.exclusionClockMeasure_hasFwdRingChain_le` and
  `PaperLib.ProbabilityTheory.exclusionClockMeasure_hasBwdRingChain_le`: exponential-series tail
  bounds `(M * T) ^ k / k!` for forward and backward `k`-step ring chains in `(0, T]`.
* `PaperLib.ProbabilityTheory.ae_noRingAt`: almost-sure absence of rings at a prescribed time.
* `PaperLib.ProbabilityTheory.measurableSet_exclusionGoodClocks` and
  `PaperLib.ProbabilityTheory.ae_mem_exclusionGoodClocks`: measurability and full measure of
  `exclusionGoodClocks c` on countable site spaces.
* `PaperLib.ProbabilityTheory.isSymmetricExclusionRate_truncRate` and
  `PaperLib.ProbabilityTheory.exclusionGoodClocks_subset_truncRate`: preservation of symmetric
  exclusion rates and good clock realizations under finite-volume truncation.
* `PaperLib.ProbabilityTheory.measureReal_silentRingsEvent`,
  `PaperLib.ProbabilityTheory.measureReal_singleRingEvent`, and
  `PaperLib.ProbabilityTheory.measureReal_multiRingEvent_le`: exact short-time zero- and
  single-ring probabilities and the quadratic multi-ring bound on finite volumes.

## References

* T. M. Harris, *Additive set-valued Markov processes and graphical methods*, Ann. Probab. 6
  (1978), no. 3, 355–378.
* T. M. Liggett, *Interacting Particle Systems*, Grundlehren der mathematischen Wissenschaften,
  vol. 276, Springer, New York, 1985, Chapters I and VIII.
* C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*, Grundlehren der
  mathematischen Wissenschaften, vol. 320, Springer, Berlin, 1999.
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

variable {S : Type*}

private lemma measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : Measurable fun x ↦ ∑' i, f i x := by
  rw [show (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x from
    funext fun _ ↦ tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private lemma map_eval_clock (p : S × S) :
    (exclusionClockMeasure S).map (fun ω : ExclusionClockSample S ↦ ω p) =
      exclusionStreamMeasure := by rw [exclusionClockMeasure_def, Measure.infinitePi_map_eval]

private lemma mem_range_arrival_shift_iff {w : ℕ → ℝ≥0}
    (hw : Tendsto (fun n ↦ arrival exclusionStreamCoord n w) atTop atTop) {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) {τ : ℝ}
    (hτ : 0 < τ ∨ (τ = 0 ∧ ∀ n : ℕ, exclusionStreamArrival r n w ≠ (t : ℝ))) :
    (∃ n : ℕ, exclusionStreamArrival r n (exclusionStreamShift (Real.toNNReal r * t) w) = τ) ↔
      ∃ m : ℕ, exclusionStreamArrival r m w = (t : ℝ) + τ := by
  set rt : ℝ≥0 := Real.toNNReal r * t; set N := renewalCountNat exclusionStreamCoord rt w
  have hrt : (rt : ℝ) = r * (t : ℝ) := by simp [rt, Real.coe_toNNReal r hr.le]
  have hadd : ∀ n : ℕ,
      r * (t : ℝ) + (arrival exclusionStreamCoord (n + 1) (exclusionStreamShift rt w) : ℝ) =
        (arrival exclusionStreamCoord (N + n + 1) w : ℝ) := fun n ↦ by
    simpa [hrt, NNReal.coe_add, arrival_def, exclusionStreamShift_def, N] using
      congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (add_arrival_renewalRestart hw rt n)
  constructor
  · rintro ⟨n, hn⟩; refine ⟨N + n, ?_⟩
    simp only [exclusionStreamArrival_def, hr, ↓reduceIte] at hn ⊢
    rw [← hadd n, add_div, mul_div_cancel_left₀ _ hr.ne', hn]
  · rintro ⟨m, hm⟩
    have hgt_t : (t : ℝ) < exclusionStreamArrival r m w :=
      hτ.elim (fun hpos ↦ by linarith) fun ⟨h0, hno⟩ ↦ False.elim (hno m (by simpa [h0] using hm))
    simp only [exclusionStreamArrival_def, hr, ↓reduceIte] at hgt_t hm
    have hgt_ps : rt < arrival exclusionStreamCoord (m + 1) w := by
      have := (lt_div_iff₀ hr).mp hgt_t
      exact_mod_cast (by rw [hrt]; linarith :
        (rt : ℝ) < (arrival exclusionStreamCoord (m + 1) w : ℝ))
    have hcm : N ≤ m := by
      by_contra hlt
      exact not_lt_of_ge ((le_renewalCountNat_iff hw).mp (Nat.succ_le_of_lt (not_le.mp hlt))) hgt_ps
    refine ⟨m - N, ?_⟩; simp only [exclusionStreamArrival_def, hr, ↓reduceIte]
    have hps := hadd (m - N); rw [show N + (m - N) + 1 = m + 1 by omega] at hps
    have := (div_eq_iff hr.ne').mp hm
    rw [show (arrival exclusionStreamCoord (m - N + 1) (exclusionStreamShift rt w) : ℝ) = r * τ by
      linarith, mul_div_cancel_left₀ _ hr.ne']

/-! ### Part 1: Forward and Backward Ring Chains and Exponential Tail Bound -/

section RingChains

/-- Existence of a strictly increasing `k`-step chain of bond rings in `(s, t]` starting at `x`. -/
def HasFwdRingChain (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S) (ω : ExclusionClockSample S) :
    Prop :=
  ∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
    v 0 = x ∧ StrictMono τ ∧ (∀ j, s < τ j ∧ τ j ≤ t) ∧ ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
      (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
       ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))

/-- Definitional expansion of `HasFwdRingChain`. -/
theorem hasFwdRingChain_def (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S)
    (ω : ExclusionClockSample S) : HasFwdRingChain c s t k x ω =
      (∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
        v 0 = x ∧ StrictMono τ ∧ (∀ j, s < τ j ∧ τ j ≤ t) ∧
          ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
            (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
             ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))) := by rfl

/-- Existence of a strictly decreasing `k`-step chain of bond rings in `(s, t]` starting at `x`. -/
def HasBwdRingChain (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S) (ω : ExclusionClockSample S) :
    Prop :=
  ∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
    v 0 = x ∧ StrictAnti τ ∧ (∀ j, s < τ j ∧ τ j ≤ t) ∧ ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
      (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
       ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))

/-- Definitional expansion of `HasBwdRingChain`. -/
theorem hasBwdRingChain_def (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S)
    (ω : ExclusionClockSample S) : HasBwdRingChain c s t k x ω =
      (∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
        v 0 = x ∧ StrictAnti τ ∧ (∀ j, s < τ j ∧ τ j ≤ t) ∧
          ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
            (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
             ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))) := by rfl

private lemma measurableSet_ringChain [Countable S] (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S)
    (ord : ℝ → ℝ → Prop) (hord : ∀ {f g : ExclusionClockSample S → ℝ}, Measurable f →
      Measurable g → MeasurableSet {ω | ord (f ω) (g ω)}) :
    MeasurableSet {ω : ExclusionClockSample S |
      ∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
        v 0 = x ∧ (∀ j₁ j₂, j₁ < j₂ → ord (τ j₁) (τ j₂)) ∧ (∀ j, s < τ j ∧ τ j ≤ t) ∧
        ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
          (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
           ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))} := by
  rw [show {ω : ExclusionClockSample S | _} = ⋃ (v : Fin (k + 1) → S) (p : Fin k → S × S)
        (n : Fin k → ℕ), {ω | v 0 = x ∧ (∀ j, 0 < c (p j).1 (p j).2) ∧
          (∀ j, ((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
                ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))} ∩
        (⋂ j₁, ⋂ j₂, ⋂ _ : j₁ < j₂,
          {ω | ord (exclusionArrival c (p j₁) (n j₁) ω) (exclusionArrival c (p j₂) (n j₂) ω)}) ∩
        (⋂ j, ({ω | s < exclusionArrival c (p j) (n j) ω} ∩
          {ω | exclusionArrival c (p j) (n j) ω ≤ t})) by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      hasExclusionRing_iff]
    refine ⟨fun ⟨v, p, τ, hv, hst, hbd, hring⟩ ↦ ?_, fun ⟨v, p, n, ⟨⟨hv, hc, hinc⟩, hst⟩, hbd⟩ ↦
      ⟨v, p, fun j ↦ exclusionArrival c (p j) (n j) ω, hv, hst, hbd,
        fun j ↦ ⟨⟨hc j, n j, rfl⟩, hinc j⟩⟩⟩
    choose n hn using fun j ↦ (hring j).1.2
    exact ⟨v, p, n, ⟨⟨hv, fun j ↦ (hring j).1.1, fun j ↦ (hring j).2⟩,
      fun j₁ j₂ hj ↦ by rw [hn j₁, hn j₂]; exact hst j₁ j₂ hj⟩,
      fun j ↦ by rw [hn j]; exact hbd j⟩]
  exact MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun n ↦
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun j₁ ↦ MeasurableSet.iInter fun j₂ ↦
      MeasurableSet.iInter fun _ ↦ hord (measurable_exclusionArrival c _ _)
        (measurable_exclusionArrival c _ _))).inter (MeasurableSet.iInter fun j ↦
      (measurableSet_lt measurable_const (measurable_exclusionArrival c _ _)).inter
        (measurableSet_le (measurable_exclusionArrival c _ _) measurable_const))

/-- Measurability of `{ω | HasFwdRingChain c s t k x ω}` on countable site spaces. -/
@[measurability]
theorem measurableSet_hasFwdRingChain [Countable S] (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S) :
    MeasurableSet {ω : ExclusionClockSample S | HasFwdRingChain c s t k x ω} :=
  measurableSet_ringChain c s t k x (· < ·) fun hf hg ↦ measurableSet_lt hf hg

/-- Measurability of `{ω | HasBwdRingChain c s t k x ω}` on countable site spaces. -/
@[measurability]
theorem measurableSet_hasBwdRingChain [Countable S] (c : S → S → ℝ) (s t : ℝ) (k : ℕ) (x : S) :
    MeasurableSet {ω : ExclusionClockSample S | HasBwdRingChain c s t k x ω} :=
  measurableSet_ringChain c s t k x (fun a b ↦ b < a) fun hf hg ↦ measurableSet_lt hg hf

private lemma measurableSet_tendsto_arrival_coord :
    MeasurableSet {w : ℕ → ℝ≥0 |
      Tendsto (fun n ↦ arrival exclusionStreamCoord n w) atTop atTop} := by
  rw [show {w : ℕ → ℝ≥0 | _} =
      ⋂ M : ℕ, ⋃ N : ℕ, {w | (M : ℝ≥0) ≤ arrival exclusionStreamCoord N w} by
    ext w; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion]
    exact ⟨fun h M ↦ let ⟨N, hN⟩ := (tendsto_atTop_atTop.mp h) (M : ℝ≥0); ⟨N, hN N le_rfl⟩,
      fun h ↦ tendsto_atTop_atTop.mpr fun b ↦ let ⟨M, hM⟩ := exists_nat_ge b; let ⟨N, hN⟩ := h M
        ⟨N, fun n hn ↦ hM.trans (hN.trans (monotone_arrival exclusionStreamCoord w hn))⟩⟩]
  exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
    measurableSet_le measurable_const (measurable_arrival (fun k ↦ measurable_pi_apply k) N)

private lemma measurable_uncurry_renewalCountNat :
    Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalCountNat exclusionStreamCoord q.1 q.2 :=
  measurable_to_countable' fun n ↦ by
    have htend : MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) |
        Tendsto (fun k ↦ arrival exclusionStreamCoord k q.2) atTop atTop} :=
      measurable_snd measurableSet_tendsto_arrival_coord
    have hma (k : ℕ) : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
        arrival exclusionStreamCoord k q.2 :=
      (measurable_arrival (fun j ↦ measurable_pi_apply j) k).comp measurable_snd
    rw [show (fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalCountNat exclusionStreamCoord q.1 q.2) ⁻¹' {n} =
        ({q : ℝ≥0 × (ℕ → ℝ≥0) | Tendsto (fun k ↦ arrival exclusionStreamCoord k q.2) atTop atTop} ∩
          ({q | arrival exclusionStreamCoord n q.2 ≤ q.1} ∩
           {q | q.1 < arrival exclusionStreamCoord (n + 1) q.2})) ∪
        ({q : ℝ≥0 × (ℕ → ℝ≥0) |
            ¬ Tendsto (fun k ↦ arrival exclusionStreamCoord k q.2) atTop atTop} ∩
          {q | (0 : ℕ) = n}) by
      ext ⟨t, w⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_inter_iff, Set.mem_ofPred]
      by_cases ht : Tendsto (fun k ↦ arrival exclusionStreamCoord k w) atTop atTop <;>
        simp [ht, renewalCountNat_eq_iff]]
    exact (htend.inter ((measurableSet_le (hma n) measurable_fst).inter
      (measurableSet_lt measurable_fst (hma (n + 1))))).union
      (htend.compl.inter (MeasurableSet.const _))

private lemma measurable_uncurry_exclusionStreamShift :
    Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ exclusionStreamShift q.1 q.2 := by
  have hcase : ∀ (F : ℕ → ℝ≥0 × (ℕ → ℝ≥0) → ℝ≥0), (∀ m, Measurable (F m)) →
      Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ F (renewalCountNat exclusionStreamCoord q.1 q.2) q :=
    fun F hF s hs ↦ by
      rw [show (fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
            F (renewalCountNat exclusionStreamCoord q.1 q.2) q) ⁻¹' s =
          ⋃ m : ℕ, ((fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦
            renewalCountNat exclusionStreamCoord q.1 q.2) ⁻¹' {m} ∩ F m ⁻¹' s) by
        ext; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩]
      exact MeasurableSet.iUnion fun m ↦
        (measurable_uncurry_renewalCountNat (measurableSet_singleton m)).inter (hF m hs)
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases k with
  | zero =>
    convert hcase (fun m q ↦ arrival exclusionStreamCoord (m + 1) q.2 - q.1) fun m ↦
      ((measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)).comp measurable_snd).sub
        measurable_fst using 1
    funext ⟨_, _⟩; simp [exclusionStreamShift_def, renewalRestart_zero, renewalExcess_def]
  | succ k =>
    convert hcase (fun m q ↦ exclusionStreamCoord (m + k + 1) q.2) fun m ↦
      (measurable_pi_apply (m + k + 1)).comp measurable_snd using 1
    funext ⟨_, _⟩; simp [exclusionStreamShift_def, renewalRestart_succ]

private def splitCoord [DecidableEq S] (p : S × S) :
    ExclusionClockSample S ≃ᵐ (ℕ → ℝ≥0) × ({q : S × S // q ≠ p} → (ℕ → ℝ≥0)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S × S ↦ ℕ → ℝ≥0) (· = p)).trans
    ((MeasurableEquiv.piUnique (fun _ : {q : S × S // q = p} ↦ ℕ → ℝ≥0)).prodCongr
      (MeasurableEquiv.refl _))

private lemma splitCoord_apply [DecidableEq S] (p : S × S) (ω : ExclusionClockSample S) :
    splitCoord p ω = (ω p, fun q : {q : S × S // q ≠ p} ↦ ω q.1) := by
  ext <;> simp [splitCoord, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique]

private lemma splitCoord_symm_apply [DecidableEq S] (p : S × S) (w : ℕ → ℝ≥0)
    (ωR : {q : S × S // q ≠ p} → (ℕ → ℝ≥0)) (q : S × S) :
    (splitCoord p).symm (w, ωR) q = if h : q = p then w else ωR ⟨q, h⟩ :=
  congrFun ((splitCoord p).symm_apply_eq.mpr (by
    rw [splitCoord_apply]; ext <;> [simp; next r _ => simp [r.2]]) :
    (splitCoord p).symm (w, ωR) = fun q ↦ if h : q = p then w else ωR ⟨q, h⟩) q

private lemma measurePreserving_splitCoord [DecidableEq S] (p : S × S) :
    MeasurePreserving (splitCoord p) (exclusionClockMeasure S)
      (exclusionStreamMeasure.prod
        (Measure.infinitePi fun _ : {q : S × S // q ≠ p} ↦ exclusionStreamMeasure)) :=
  (MeasurePreserving.prod ⟨(MeasurableEquiv.piUnique _).measurable,
    Measure.infinitePi_map_eval (μ := fun _ : {q : S × S // q = p} ↦ exclusionStreamMeasure)
      (i := ⟨p, rfl⟩)⟩ (MeasurePreserving.id _)).comp
    ⟨(MeasurableEquiv.piEquivPiSubtypeProd _ (· = p)).measurable, by
      rw [exclusionClockMeasure_def]
      exact infinitePi_map_pair_domRestrict (fun _ : S × S ↦ exclusionStreamMeasure)
        (disjoint_compl_right (a := {q | q = p}))⟩

private def postArrivalClock (c : S → S → ℝ) (p : S × S) (n : ℕ)
    (ω : ExclusionClockSample S) : ExclusionClockSample S :=
  fun q ↦ @ite _ (q = p) (Classical.propDecidable _) (fun j ↦ ω p (n + 1 + j))
    (exclusionStreamShift (Real.toNNReal (c q.1 q.2 / 2) *
      Real.toNNReal (exclusionArrival c p n ω)) (ω q))

private lemma lintegral_comp_postArrivalClock (c : S → S → ℝ) (p : S × S) (n : ℕ)
    {F : ℝ → ExclusionClockSample S → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (exclusionArrival c p n ω) (postArrivalClock c p n ω) ∂exclusionClockMeasure S =
      ∫⁻ w, (∫⁻ ω', F (exclusionStreamArrival (c p.1 p.2 / 2) n w) ω' ∂exclusionClockMeasure S)
        ∂exclusionStreamMeasure := by
  classical
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) := isProbabilityMeasure_nnrealExpMeasure one_pos
  set r := c p.1 p.2 / 2; set arr := exclusionStreamArrival r n
  let tail (w : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0 := w (n + 1 + j)
  have htail_m : Measurable tail := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (n + 1 + j)
  let μR : Measure ({q : S × S // q ≠ p} → (ℕ → ℝ≥0)) :=
    Measure.infinitePi fun _ ↦ exclusionStreamMeasure
  let shR (t : ℝ≥0) (ωR : {q : S × S // q ≠ p} → (ℕ → ℝ≥0)) (q : {q : S × S // q ≠ p}) :=
    exclusionStreamShift (Real.toNNReal (c q.1.1 q.1.2 / 2) * t) (ωR q)
  let G (z : (ℕ → ℝ≥0) × ({q : S × S // q ≠ p} → (ℕ → ℝ≥0))) : ℝ≥0∞ :=
    F (arr z.1) ((splitCoord p).symm (tail z.1, shR (Real.toNNReal (arr z.1)) z.2))
  have hG : Measurable G :=
    have h1 : Measurable fun z : (ℕ → ℝ≥0) × ({q : S × S // q ≠ p} → (ℕ → ℝ≥0)) ↦ arr z.1 :=
      (measurable_exclusionStreamArrival _ n).comp measurable_fst
    hF.comp (h1.prodMk ((splitCoord p).symm.measurable.comp ((htail_m.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun q ↦ measurable_uncurry_exclusionStreamShift.comp
        ((measurable_const.mul h1.real_toNNReal).prodMk
          ((measurable_pi_apply q).comp measurable_snd))))))
  rw [show (fun ω ↦ F (exclusionArrival c p n ω) (postArrivalClock c p n ω)) =
      fun ω ↦ G (splitCoord p ω) from funext fun ω ↦ by
        dsimp only [G]; rw [splitCoord_apply, exclusionArrival_def]
        refine congrArg (F _) (funext fun q ↦ ?_)
        rw [splitCoord_symm_apply]; dsimp only [postArrivalClock, tail, shR, arr, r]
        by_cases hq : q = p <;> simp [hq, exclusionArrival_def],
    (measurePreserving_splitCoord p).lintegral_comp hG, lintegral_prod G hG.aemeasurable,
    lintegral_congr fun w ↦ by
      have hgm : Measurable fun ωR : {q : S × S // q ≠ p} → (ℕ → ℝ≥0) ↦
          F (arr w) ((splitCoord p).symm (tail w, ωR)) :=
        hF.comp (measurable_const.prodMk
          ((splitCoord p).symm.measurable.comp (measurable_const.prodMk measurable_id)))
      exact (⟨measurable_pi_iff.mpr fun q ↦
          (measurable_exclusionStreamShift _).comp (measurable_pi_apply q), by
        dsimp only [μR, shR]
        rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_exclusionStreamShift _]
        exact congrArg Measure.infinitePi <| funext fun q ↦
          (measurePreserving_exclusionStreamShift _).map_eq⟩ :
          MeasurePreserving (shR (Real.toNNReal (arr w))) μR μR).lintegral_comp hgm]
  have hind : IndepFun arr tail exclusionStreamMeasure := by
    let head (u : Set.Iio (n + 1) → ℝ≥0) : ℝ :=
      if 0 < r then ((∑ i : Fin (n + 1), u ⟨i.1, i.2⟩ : ℝ≥0) : ℝ) / r else -1
    have hhead : Measurable head := by
      by_cases hr : 0 < r
      · simp only [head, hr, ↓reduceIte]
        exact ((Finset.measurable_sum _ fun i _ ↦
          measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio (n + 1))).coe_nnreal_real).div_const r
      · simp only [head, hr, ↓reduceIte]; exact measurable_const
    convert (iIndepFun_exclusionStreamCoord.indepFun_set (Set.Iio (n + 1)) (Set.Ici (n + 1))
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2))
      fun k ↦ measurable_pi_apply k).comp hhead (measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (⟨n + 1 + j, Nat.le_add_right _ _⟩ : Set.Ici (n + 1))) using 1
    · funext w; dsimp only [Function.comp_apply, head, arr]
      rw [exclusionStreamArrival_def, arrival_def]
      split_ifs <;> [exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ) / r)
        (Fin.sum_univ_eq_sum_range (fun k ↦ w k) (n + 1)).symm; rfl]
    · rfl
  have htail_map : exclusionStreamMeasure.map tail = exclusionStreamMeasure := by
    rw [(iIndepFun_exclusionStreamCoord.precomp (g := (n + 1 + ·))
        (fun _ _ h ↦ Nat.add_left_cancel h)).map_fun_eq_infinitePi_map
      fun j ↦ measurable_pi_apply (n + 1 + j), exclusionStreamMeasure_def]
    exact congrArg Measure.infinitePi <| funext fun j ↦
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ nnrealExpMeasure 1) (i := n + 1 + j)
  let K (z : ℝ × (ℕ → ℝ≥0)) : ℝ≥0∞ := ∫⁻ ωR, F z.1 ((splitCoord p).symm (z.2, ωR)) ∂μR
  have hK : Measurable K := (hF.comp ((measurable_fst.comp measurable_fst).prodMk
    ((splitCoord p).symm.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).lintegral_prod_right' (ν :=
        μR)
  rw [show (fun w ↦ ∫⁻ ωR, F (arr w) ((splitCoord p).symm (tail w, ωR)) ∂μR) =
        fun w ↦ K (arr w, tail w) from rfl,
    ← lintegral_map hK ((measurable_exclusionStreamArrival r n).prodMk htail_m),
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_exclusionStreamArrival r n).aemeasurable
      htail_m.aemeasurable).mp hind, htail_map, lintegral_prod K hK.aemeasurable,
    lintegral_congr fun a ↦ by
      have hm : Measurable fun z : (ℕ → ℝ≥0) × ({q : S × S // q ≠ p} → (ℕ → ℝ≥0)) ↦
          F a ((splitCoord p).symm z) :=
        hF.comp (measurable_const.prodMk (splitCoord p).symm.measurable)
      rw [← lintegral_prod _ hm.aemeasurable, ← (measurePreserving_splitCoord p).lintegral_comp hm]]
  simp_rw [MeasurableEquiv.symm_apply_apply]
  exact lintegral_map (hF.lintegral_prod_right' (ν := exclusionClockMeasure S))
    (measurable_exclusionStreamArrival r n)

private def HasFwdPathChain (c : S → S → ℝ) (T : ℝ) (k : ℕ) (v : Fin (k + 1) → S)
    (ω : ExclusionClockSample S) : Prop :=
  ∃ (p : Fin k → S × S) (τ : Fin k → ℝ), StrictMono τ ∧ (∀ j, 0 < τ j ∧ τ j ≤ T) ∧
    ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
      (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
       ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))

private def fwdPathCount (c : S → S → ℝ) :
    (k : ℕ) → (Fin (k + 1) → S) → ℝ → ExclusionClockSample S → ℝ≥0∞
  | 0, _, _, _ => 1
  | k + 1, v, T, ω =>
      let step (p : S × S) : ℝ≥0∞ := if 0 < c p.1 p.2 then ∑' n : ℕ,
        if exclusionArrival c p n ω ≤ T then fwdPathCount c k (fun i ↦ v i.succ)
          (T - exclusionArrival c p n ω) (postArrivalClock c p n ω) else 0 else 0
      step (v 0, v 1) + step (v 1, v 0)

private lemma measurable_postArrivalClock (c : S → S → ℝ) (p : S × S) (n : ℕ) :
    Measurable (postArrivalClock c p n) := measurable_pi_iff.mpr fun q ↦ by
  classical
  by_cases hq : q = p
  · subst hq; simp only [postArrivalClock, ↓reduceIte]
    exact measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (n + 1 + j)).comp (measurable_pi_apply q)
  · simp only [postArrivalClock, hq, ↓reduceIte]
    exact measurable_uncurry_exclusionStreamShift.comp
      ((measurable_const.mul (measurable_exclusionArrival c p n).real_toNNReal).prodMk
        (measurable_pi_apply q))

private lemma measurable_uncurry_fwdPathCount (c : S → S → ℝ) (k : ℕ) (v : Fin (k + 1) → S) :
    Measurable fun z : ℝ × ExclusionClockSample S ↦ fwdPathCount c k v z.1 z.2 := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hstep : ∀ p : S × S, Measurable fun z : ℝ × ExclusionClockSample S ↦
        if 0 < c p.1 p.2 then ∑' n : ℕ, if exclusionArrival c p n z.2 ≤ z.1 then
          fwdPathCount c k (fun i ↦ v i.succ) (z.1 - exclusionArrival c p n z.2)
            (postArrivalClock c p n z.2) else 0 else 0 := fun p ↦ by
      by_cases hcp : 0 < c p.1 p.2
      · simp only [hcp, ↓reduceIte]
        exact measurable_ennreal_tsum fun n ↦ Measurable.ite
          (measurableSet_le ((measurable_exclusionArrival c p n).comp measurable_snd)
            measurable_fst)
          ((ih (fun i ↦ v i.succ)).comp ((measurable_fst.sub
            ((measurable_exclusionArrival c p n).comp measurable_snd)).prodMk
              ((measurable_postArrivalClock c p n).comp measurable_snd))) measurable_const
      · simp only [hcp, ↓reduceIte]; exact measurable_const
    exact (hstep (v 0, v 1)).add (hstep (v 1, v 0))

private def basicGoodClocks (S : Type*) : Set (ExclusionClockSample S) :=
  {ω | ∀ p : S × S, (∀ k : ℕ, 0 < ω p k) ∧
    Tendsto (fun n ↦ arrival exclusionStreamCoord n (ω p)) atTop atTop}

private lemma ae_mem_basicGoodClocks [Countable S] :
    ∀ᵐ ω ∂exclusionClockMeasure S, ω ∈ basicGoodClocks S := ae_all_iff.mpr fun p ↦ by
  have h1 := ae_pos_exclusionStreamMeasure.and ae_tendsto_arrival_exclusionStreamMeasure
  rw [← map_eval_clock p] at h1; exact ae_of_ae_map (measurable_pi_apply p).aemeasurable h1

private lemma arrival_add_shift (w : ℕ → ℝ≥0) (k m : ℕ) :
    arrival exclusionStreamCoord (k + m) w =
      arrival exclusionStreamCoord k w + arrival exclusionStreamCoord m (fun j ↦ w (k + j)) := by
  induction m with
  | zero => simp [arrival_zero]
  | succ m ih => rw [show k + (m + 1) = (k + m) + 1 by omega, arrival_succ (n := k + m),
      arrival_succ (n := m), ih, add_assoc]

private lemma postArrivalClock_mem_basicGoodClocks {c : S → S → ℝ} {p : S × S} {n : ℕ}
    {ω : ExclusionClockSample S} (hω : ω ∈ basicGoodClocks S) :
    postArrivalClock c p n ω ∈ basicGoodClocks S := fun q ↦ by
  classical
  by_cases hq : q = p
  · subst hq; simp only [postArrivalClock, ↓reduceIte]
    refine ⟨fun j ↦ (hω q).1 (n + 1 + j), tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (hω q).2
      (arrival exclusionStreamCoord (n + 1) (ω q) + b)
    exact ⟨N, fun m hm ↦ le_of_add_le_add_left
      (by rw [← arrival_add_shift (ω q) (n + 1) m]; exact hN (n + 1 + m) (by omega))⟩
  · simp only [postArrivalClock, hq, ↓reduceIte]
    set u : ℝ≥0 := Real.toNNReal (c q.1 q.2 / 2) * Real.toNNReal (exclusionArrival c p n ω)
    refine ⟨fun k ↦ ?_, by simpa [arrival_def, exclusionStreamShift_def] using
      tendsto_arrival_renewalRestart (hω q).2 u⟩
    cases k with
    | zero => simpa [exclusionStreamShift_def, renewalRestart_zero] using
        renewalExcess_pos (hω q).2 u
    | succ k => simpa [exclusionStreamShift_def, renewalRestart_succ] using (hω q).1 _

private lemma one_le_fwdPathCount_of_hasFwdPathChain {c : S → S → ℝ} {k : ℕ} {v : Fin (k + 1) → S}
    {T : ℝ} {ω : ExclusionClockSample S} (hω : ω ∈ basicGoodClocks S)
    (hchain : HasFwdPathChain c T k v ω) : 1 ≤ fwdPathCount c k v T ω := by
  classical
  induction k generalizing T ω with
  | zero => simp [fwdPathCount]
  | succ k ih =>
    rcases hchain with ⟨p, τ, hmono, hbd, hring⟩
    have hring0 := (hasExclusionRing_iff c (p 0) (τ 0) ω).mp (hring 0).1
    have hp0_pos : 0 < c (p 0).1 (p 0).2 := hring0.1; obtain ⟨n₀, hn₀⟩ := hring0.2
    have hsub : HasFwdPathChain c (T - τ 0) k (fun i ↦ v i.succ)
        (postArrivalClock c (p 0) n₀ ω) := by
      refine ⟨fun j ↦ p j.succ, fun j ↦ τ j.succ - τ 0,
        fun i j hij ↦ by linarith [hmono (Fin.succ_lt_succ_iff.mpr hij)],
        fun j ↦ ⟨by linarith [hmono (Fin.succ_pos j)], by linarith [(hbd j.succ).2]⟩, fun j ↦
          ⟨(hasExclusionRing_iff _ _ _ _).mpr ⟨((hasExclusionRing_iff _ _ _ _).mp
            (hring j.succ).1).1, ?_⟩, by simpa [Fin.castSucc_succ] using (hring j.succ).2⟩⟩
      have hringj := (hasExclusionRing_iff _ _ _ _).mp (hring j.succ).1
      obtain ⟨m, hm⟩ := hringj.2; have hlt : τ 0 < τ j.succ := hmono (Fin.succ_pos j)
      by_cases hqp : p j.succ = p 0
      · have hnm : n₀ < m := by
          by_contra hle
          have := (strictMono_exclusionArrival hp0_pos (hω (p 0)).1).monotone (not_lt.mp hle)
          rw [hn₀, ← hqp, hm] at this; linarith
        refine ⟨m - (n₀ + 1), ?_⟩
        have h1 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ))
          (arrival_add_shift (ω (p 0)) (n₀ + 1) (m - (n₀ + 1) + 1))
        rw [show n₀ + 1 + (m - (n₀ + 1) + 1) = m + 1 by omega, NNReal.coe_add] at h1
        simp only [exclusionArrival_def, postArrivalClock, hqp, ↓reduceIte,
          exclusionStreamArrival_def, half_pos hp0_pos] at hm hn₀ ⊢
        rw [show (arrival exclusionStreamCoord (m - (n₀ + 1) + 1)
            (fun i ↦ ω (p 0) (n₀ + 1 + i)) : ℝ) =
            (arrival exclusionStreamCoord (m + 1) (ω (p 0)) : ℝ) -
              (arrival exclusionStreamCoord (n₀ + 1) (ω (p 0)) : ℝ) by linarith,
          sub_div, hm, hn₀]
      · obtain ⟨n', hn'⟩ := (mem_range_arrival_shift_iff (hω (p j.succ)).2
          (half_pos hringj.1) (Real.toNNReal (τ 0)) (Or.inl (sub_pos.mpr hlt))).mpr
          ⟨m, by rw [Real.coe_toNNReal _ (hbd 0).1.le, add_sub_cancel,
            ← exclusionArrival_def]; exact hm⟩
        refine ⟨n', ?_⟩
        rw [exclusionArrival_def]; simp only [postArrivalClock, hqp, ↓reduceIte, hn₀]; exact hn'
    have hih := ih (postArrivalClock_mem_basicGoodClocks hω) hsub
    have hstep_le : ∀ q : S × S, p 0 = q → 1 ≤ (if 0 < c q.1 q.2 then ∑' n : ℕ,
        if exclusionArrival c q n ω ≤ T then fwdPathCount c k (fun i ↦ v i.succ)
          (T - exclusionArrival c q n ω) (postArrivalClock c q n ω) else 0 else 0) := fun q hq ↦ by
      subst hq; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hp0_pos)]
      refine hih.trans (le_trans ?_ (le_tsum (f := fun n ↦ if exclusionArrival c (p 0) n ω ≤ T then
        fwdPathCount c k (fun i ↦ v i.succ) (T - exclusionArrival c (p 0) n ω)
          (postArrivalClock c (p 0) n ω) else 0) n₀))
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hn₀.symm ▸ (hbd 0).2)), hn₀]
    rcases (hring 0).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hstep_le (v 0, v 1) (Prod.ext h1 h2)).trans le_self_add
    · exact (hstep_le (v 1, v 0) (Prod.ext h1 h2)).trans le_add_self

private lemma setLIntegral_Ioc_sub_pow_div_factorial {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        (if t ≤ T then ENNReal.ofReal ((T - t) ^ k / (k.factorial : ℝ)) else 0) =
      ENNReal.ofReal (T ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  have hcont : Continuous fun t : ℝ ↦ (T - t) ^ k / (k.factorial : ℝ) := by fun_prop
  rw [show (fun t : ℝ ↦ if t ≤ T then ENNReal.ofReal ((T - t) ^ k / (k.factorial : ℝ)) else 0) =
      (Set.Iic T).indicator fun t ↦ ENNReal.ofReal ((T - t) ^ k / (k.factorial : ℝ)) from
        funext fun t ↦ by by_cases h : t ≤ T <;> simp [Set.indicator, h],
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (Nat.cast_nonneg _)),
    ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -((T - x) ^ (k + 1) / ((k + 1).factorial : ℝ))) (fun t _ ↦ by
        refine (((((hasDerivAt_id t).const_sub T).pow (k + 1)).div_const _).neg).congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [this]; rfl) (hcont.intervalIntegrable 0 T)]
  simp

private lemma lintegral_fwdPathCount_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (v : Fin (k + 1) → S) :
    ∫⁻ ω, fwdPathCount c k v T ω ∂exclusionClockMeasure S ≤
      ENNReal.ofReal ((∏ j : Fin k, c (v j.castSucc) (v j.succ)) * T ^ k / (k.factorial : ℝ)) := by
  induction k generalizing T with
  | zero => simp [fwdPathCount]
  | succ k ih =>
    set W : ℝ := ∏ j : Fin k, c (v j.succ.castSucc) (v j.succ.succ)
    have hW : 0 ≤ W := Finset.prod_nonneg fun j _ ↦ hc.nonneg _ _
    let base (t : ℝ) : ℝ≥0∞ :=
      if t ≤ T then ENNReal.ofReal ((T - t) ^ k / (k.factorial : ℝ)) else 0
    have hbase : Measurable base := Measurable.ite
      (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
    have hterm_meas : ∀ (p : S × S) (n : ℕ), Measurable fun ω ↦
        if exclusionArrival c p n ω ≤ T then fwdPathCount c k (fun i ↦ v i.succ)
          (T - exclusionArrival c p n ω) (postArrivalClock c p n ω) else 0 := fun p n ↦
      Measurable.ite (measurableSet_le (measurable_exclusionArrival c p n) measurable_const)
        ((measurable_uncurry_fwdPathCount c k _).comp
          ((measurable_const.sub (measurable_exclusionArrival c p n)).prodMk
            (measurable_postArrivalClock c p n))) measurable_const
    have hstep_le : ∀ p : S × S,
        ∫⁻ ω, (if 0 < c p.1 p.2 then ∑' n : ℕ, if exclusionArrival c p n ω ≤ T then
          fwdPathCount c k (fun i ↦ v i.succ) (T - exclusionArrival c p n ω)
            (postArrivalClock c p n ω) else 0 else 0) ∂exclusionClockMeasure S ≤
        ENNReal.ofReal (c p.1 p.2 / 2) *
          ENNReal.ofReal (W * T ^ (k + 1) / ((k + 1).factorial : ℝ)) := fun p ↦ by
      by_cases hcp : 0 < c p.1 p.2
      · simp only [hcp, ↓reduceIte]; rw [lintegral_tsum fun n ↦ (hterm_meas p n).aemeasurable]
        let F : ℝ → ExclusionClockSample S → ℝ≥0∞ := fun t ω' ↦
          if t ≤ T then fwdPathCount c k (fun i ↦ v i.succ) (T - t) ω' else 0
        have hF : Measurable (Function.uncurry F) :=
          Measurable.ite (measurableSet_le measurable_fst measurable_const)
            ((measurable_uncurry_fwdPathCount c k (fun i ↦ v i.succ)).comp
              ((measurable_const.sub measurable_fst).prodMk measurable_snd)) measurable_const
        refine (tsum_le_tsum (g := fun n ↦ ∫⁻ w, ENNReal.ofReal W *
            base (exclusionStreamArrival (c p.1 p.2 / 2) n w) ∂exclusionStreamMeasure)
            fun n ↦ ?_).trans ?_
        · rw [lintegral_comp_postArrivalClock c p n hF]; refine lintegral_mono fun w ↦ ?_
          dsimp [F, base]; by_cases hle : exclusionStreamArrival (c p.1 p.2 / 2) n w ≤ T
          · simp only [hle, ↓reduceIte]
            exact (ih (sub_nonneg.mpr hle) (fun i ↦ v i.succ)).trans_eq
              (by rw [← ENNReal.ofReal_mul hW, mul_div_assoc]; rfl)
          · simp [hle]
        · have hWbase : Measurable fun t : ℝ ↦ ENNReal.ofReal W * base t :=
            measurable_const.mul hbase
          rw [lintegral_tsum_exclusionStreamArrival (half_pos hcp) hWbase,
            lintegral_const_mul _ hbase, setLIntegral_Ioc_sub_pow_div_factorial hT k,
            ← ENNReal.ofReal_mul hW, mul_div_assoc]
      · simp [hcp]
    change ∫⁻ ω, (_ + _) ∂exclusionClockMeasure S ≤ _
    rw [lintegral_add_left' ((by
      by_cases hcp : 0 < c (v 0) (v 1)
      · simp only [hcp, ↓reduceIte]; exact measurable_ennreal_tsum fun n ↦ hterm_meas (v 0, v 1) n
      · simp only [hcp, ↓reduceIte]; exact measurable_const) : Measurable _).aemeasurable]
    refine (add_le_add (hstep_le (v 0, v 1)) (hstep_le (v 1, v 0))).trans_eq ?_
    have hnn : 0 ≤ c (v 0) (v 1) / 2 := div_nonneg (hc.nonneg _ _) (by positivity)
    rw [hc.symm (v 1) (v 0), ← add_mul, ← ENNReal.ofReal_add hnn hnn, add_halves,
      ← ENNReal.ofReal_mul (hc.nonneg _ _), Fin.prod_univ_succ]
    congr 1; simp only [W, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_succ]; ring

private lemma tsum_prod_rate_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) (k : ℕ) (x : S) :
    (∑' w : Fin k → S, ENNReal.ofReal (∏ j : Fin k, c ((Fin.cons x w : Fin (k + 1) → S) j.castSucc)
      ((Fin.cons x w : Fin (k + 1) → S) j.succ))) ≤ ENNReal.ofReal (M ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ S)).tsum_eq]
    simp_rw [show ∀ z : S × (Fin k → S), ENNReal.ofReal (∏ j : Fin (k + 1),
          c ((Fin.cons x (Fin.consEquiv _ z) : Fin (k + 2) → S) j.castSucc)
            ((Fin.cons x (Fin.consEquiv _ z) : Fin (k + 2) → S) j.succ)) =
        ENNReal.ofReal (c x z.1) * ENNReal.ofReal (∏ j : Fin k,
          c ((Fin.cons z.1 z.2 : Fin (k + 1) → S) j.castSucc)
            ((Fin.cons z.1 z.2 : Fin (k + 1) → S) j.succ)) from fun ⟨y, w⟩ ↦ by
      rw [Fin.prod_univ_succ, ENNReal.ofReal_mul (hc.nonneg _ _)]
      simp [Fin.consEquiv_apply, Fin.castSucc_succ]]
    rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left]
    refine (tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (ih y) bot_le).trans ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (hc.nonneg x) (hM x).1]
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hM x).2) bot_le).trans_eq
      (by rw [← ENNReal.ofReal_mul hM0, pow_succ'])

private lemma measure_hasFwdPathChain_le [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (v : Fin (k + 1) → S) :
    exclusionClockMeasure S {ω | HasFwdPathChain c T k v ω} ≤
      ENNReal.ofReal ((∏ j : Fin k, c (v j.castSucc) (v j.succ)) * T ^ k / (k.factorial : ℝ)) :=
  ((measure_mono_ae (ae_mem_basicGoodClocks.mono fun _ hω hchain ↦
      one_le_fwdPathCount_of_hasFwdPathChain hω hchain)).trans_eq (one_mul _).symm).trans
    ((mul_meas_ge_le_lintegral₀ ((measurable_uncurry_fwdPathCount c k v).comp
      (measurable_const.prodMk measurable_id)).aemeasurable 1).trans
        (lintegral_fwdPathCount_le hc hT k v))

private lemma tsum_path_bound {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) {T : ℝ} (k : ℕ) (x : S) :
    (∑' w : Fin k → S, ENNReal.ofReal ((∏ j : Fin k,
      c ((Fin.cons x w : Fin (k + 1) → S) j.castSucc)
        ((Fin.cons x w : Fin (k + 1) → S) j.succ)) * T ^ k / (k.factorial : ℝ))) ≤
      ENNReal.ofReal ((M * T) ^ k / (k.factorial : ℝ)) := by
  simp_rw [mul_div_assoc, ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hc.nonneg _ _)]
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_of_nonneg_right (tsum_prod_rate_le hc hM0 hM k x) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hM0 k)]; congr 1; rw [← mul_div_assoc, ← mul_pow]

/-- Exponential-series tail bound for forward `k`-step ring chains in `(0, T]`. -/
theorem exclusionClockMeasure_hasFwdRingChain_le [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (x : S) :
    exclusionClockMeasure S {ω | HasFwdRingChain c 0 T k x ω} ≤
      ENNReal.ofReal ((M * T) ^ k / (k.factorial : ℝ)) :=
  ((measure_mono (s := {ω | HasFwdRingChain c 0 T k x ω})
      (t := ⋃ w : Fin k → S, {ω | HasFwdPathChain c T k (Fin.cons x w) ω})
      fun _ ⟨v, p, τ, hv0, hmono, hbd, hring⟩ ↦ Set.mem_iUnion.mpr
        ⟨fun i ↦ v i.succ, p, τ, hmono, hbd, fun j ↦ by
          have hv : Fin.cons x (fun i : Fin k ↦ v i.succ) = v :=
            funext fun i ↦ by cases i using Fin.cases <;> simp [hv0]
          simpa [hv] using hring j⟩).trans (measure_iUnion_le _)).trans
    ((tsum_le_tsum fun w ↦ measure_hasFwdPathChain_le hc hT k (Fin.cons x w)).trans
      (tsum_path_bound hc hM0 hM k x))

/-- Exponential-series tail bound for backward `k`-step ring chains in `(0, T]`. -/
theorem exclusionClockMeasure_hasBwdRingChain_le [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (x : S) :
    exclusionClockMeasure S {ω | HasBwdRingChain c 0 T k x ω} ≤
      ENNReal.ofReal ((M * T) ^ k / (k.factorial : ℝ)) := by
  have hrev1 (j : Fin k) : (j.castSucc).rev = (j.rev).succ := by ext; simp [Fin.val_rev]; omega
  have hrev2 (j : Fin k) : (j.succ).rev = (j.rev).castSucc := by ext; simp [Fin.val_rev]
  refine ((measure_mono (s := {ω | HasBwdRingChain c 0 T k x ω})
      (t := ⋃ w : Fin k → S,
        {ω | HasFwdPathChain c T k ((Fin.cons x w : Fin (k + 1) → S) ∘ Fin.rev) ω})
      fun _ ⟨v, p, τ, hv0, hanti, hbd, hring⟩ ↦ Set.mem_iUnion.mpr
        ⟨fun i ↦ v i.succ, fun j ↦ p j.rev, fun j ↦ τ j.rev,
          fun i j hij ↦ hanti (Fin.rev_lt_rev.mpr hij), fun j ↦ hbd j.rev, fun j ↦ by
            have hv : (Fin.cons x (fun i : Fin k ↦ v i.succ) : Fin (k + 1) → S) = v :=
              funext fun i ↦ by cases i using Fin.cases <;> simp [hv0]
            exact ⟨(hring j.rev).1, by
              simp only [Function.comp_apply, hv, hrev1 j, hrev2 j]; exact (hring j.rev).2.symm⟩⟩
      ).trans (measure_iUnion_le _)).trans
    ((tsum_le_tsum fun w ↦ ?_).trans (tsum_path_bound hc hM0 hM k x))
  have h := measure_hasFwdPathChain_le hc hT k ((Fin.cons x w : Fin (k + 1) → S) ∘ Fin.rev)
  rwa [Fintype.prod_equiv Fin.revPerm _ (fun j ↦ c ((Fin.cons x w : Fin (k + 1) → S) j.castSucc)
    ((Fin.cons x w : Fin (k + 1) → S) j.succ)) fun j ↦ by
      simp only [Function.comp_apply, Fin.revPerm_apply, hrev1 j, hrev2 j]; exact hc.symm _ _] at h

end RingChains

/-! ### Part 2: Full-Measure Good Clock Event -/

section GoodClocks

/-- Almost surely no bond rings at a prescribed time `t`. -/
theorem ae_noRingAt [Countable S] (c : S → S → ℝ) (t : ℝ) :
    ∀ᵐ ω ∂exclusionClockMeasure S, ∀ p : S × S, ¬ HasExclusionRing c p t ω :=
  ae_all_iff.mpr fun p ↦ by
    by_cases hc : 0 < c p.1 p.2
    · refine ((ae_all_iff (p := fun ω n ↦ exclusionArrival c p n ω ≠ t)).mpr fun n ↦ ?_).mono
        fun _ hω hring ↦ let ⟨_, n, hn⟩ := (hasExclusionRing_iff _ _ _ _).mp hring; hω n hn
      rw [ae_iff, show {ω : ExclusionClockSample S | ¬ exclusionArrival c p n ω ≠ t} =
          (fun ω ↦ ω p) ⁻¹' {w | exclusionStreamArrival (c p.1 p.2 / 2) n w = t} by
            ext; simp [exclusionArrival_def], ← Measure.map_apply (measurable_pi_apply p)
          (measurable_exclusionStreamArrival _ n (measurableSet_singleton t)), map_eval_clock p]
      exact exclusionStreamMeasure_arrival_eq_zero (half_pos hc) n t
    · exact ae_of_all _ fun _ hring ↦ hc ((hasExclusionRing_iff _ _ _ _).mp hring).1

/-- Canonical full-measure good clock event for symmetric exclusion processes under rate `c`. -/
def exclusionGoodClocks (c : S → S → ℝ) : Set (ExclusionClockSample S) :=
  {ω | (∀ p : S × S, (∀ k : ℕ, 0 < ω p k) ∧
        Tendsto (fun n ↦ arrival exclusionStreamCoord n (ω p)) atTop atTop) ∧
      (∀ p₁ p₂ n₁ n₂, 0 < c p₁.1 p₁.2 → 0 < c p₂.1 p₂.2 →
        exclusionArrival c p₁ n₁ ω = exclusionArrival c p₂ n₂ ω → p₁ = p₂ ∧ n₁ = n₂) ∧
      (∀ (x : S) (m : ℕ), {(p, n) : (S × S) × ℕ |
        (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 ∧ exclusionArrival c p n ω ≤ (m : ℝ)}.Finite) ∧
      (∀ (x : S) (m : ℕ), (∃ K : ℕ, ¬ HasFwdRingChain c 0 (m : ℝ) K x ω) ∧
        (∃ K : ℕ, ¬ HasBwdRingChain c 0 (m : ℝ) K x ω))}

/-- Definitional expansion of `exclusionGoodClocks`. -/
theorem exclusionGoodClocks_def (c : S → S → ℝ) : exclusionGoodClocks c =
    {ω | (∀ p : S × S, (∀ k : ℕ, 0 < ω p k) ∧
          Tendsto (fun n ↦ arrival exclusionStreamCoord n (ω p)) atTop atTop) ∧
        (∀ p₁ p₂ n₁ n₂, 0 < c p₁.1 p₁.2 → 0 < c p₂.1 p₂.2 →
          exclusionArrival c p₁ n₁ ω = exclusionArrival c p₂ n₂ ω → p₁ = p₂ ∧ n₁ = n₂) ∧
        (∀ (x : S) (m : ℕ), {(p, n) : (S × S) × ℕ |
          (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 ∧ exclusionArrival c p n ω ≤ (m : ℝ)}.Finite) ∧
        (∀ (x : S) (m : ℕ), (∃ K : ℕ, ¬ HasFwdRingChain c 0 (m : ℝ) K x ω) ∧
          (∃ K : ℕ, ¬ HasBwdRingChain c 0 (m : ℝ) K x ω))} := by rfl

/-- `exclusionGoodClocks c` is measurable on any countable site space. -/
@[measurability]
theorem measurableSet_exclusionGoodClocks [Countable S] (c : S → S → ℝ) :
    MeasurableSet (exclusionGoodClocks c) := by
  have h1 : MeasurableSet (basicGoodClocks S) := by
    rw [show basicGoodClocks S = ⋂ p : S × S, ((⋂ k : ℕ, {ω | (0 : ℝ≥0) < ω p k}) ∩
        ((fun ω ↦ ω p) ⁻¹' {w | Tendsto (fun n ↦ arrival exclusionStreamCoord n w) atTop atTop})) by
          ext; simp [basicGoodClocks]]
    exact MeasurableSet.iInter fun p ↦ (MeasurableSet.iInter fun k ↦
      measurableSet_lt (measurable_const (a := (0 : ℝ≥0)))
        ((measurable_pi_apply k).comp (measurable_pi_apply p))).inter
      (measurable_pi_apply p measurableSet_tendsto_arrival_coord)
  have h2 : MeasurableSet {ω : ExclusionClockSample S | ∀ p₁ p₂ n₁ n₂, 0 < c p₁.1 p₁.2 →
      0 < c p₂.1 p₂.2 → exclusionArrival c p₁ n₁ ω = exclusionArrival c p₂ n₂ ω →
        p₁ = p₂ ∧ n₁ = n₂} := by
    rw [show {ω : ExclusionClockSample S | _} = ⋂ p₁, ⋂ p₂, ⋂ n₁, ⋂ n₂,
        ⋂ _ : 0 < c p₁.1 p₁.2 ∧ 0 < c p₂.1 p₂.2 ∧ ¬ (p₁ = p₂ ∧ n₁ = n₂),
          {ω | exclusionArrival c p₁ n₁ ω ≠ exclusionArrival c p₂ n₂ ω} by
      ext; simp only [Set.mem_ofPred, Set.mem_iInter]
      exact ⟨fun h p₁ p₂ n₁ n₂ ⟨h1, h2, hne⟩ heq ↦ hne (h p₁ p₂ n₁ n₂ h1 h2 heq),
        fun h p₁ p₂ n₁ n₂ h1 h2 heq ↦ by by_contra hne; exact h p₁ p₂ n₁ n₂ ⟨h1, h2, hne⟩ heq⟩]
    exact MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun p₂ ↦
      MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun n₂ ↦
        MeasurableSet.iInter fun _ ↦ (measurableSet_eq_fun (measurable_exclusionArrival c p₁ n₁)
          (measurable_exclusionArrival c p₂ n₂)).compl
  have h3 : MeasurableSet {ω : ExclusionClockSample S | ∀ (x : S) (m : ℕ),
      {(p, n) : (S × S) × ℕ |
        (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 ∧ exclusionArrival c p n ω ≤ (m : ℝ)}.Finite} := by
    rw [show {ω : ExclusionClockSample S | _} = ⋂ x : S, ⋂ m : ℕ, ⋃ F : Finset ((S × S) × ℕ),
        ⋂ a : (S × S) × ℕ, ⋂ _ : (a.1.1 = x ∨ a.1.2 = x) ∧ 0 < c a.1.1 a.1.2 ∧ a ∉ F,
          {ω | ¬ exclusionArrival c a.1 a.2 ω ≤ (m : ℝ)} by
      ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion]
      refine forall₂_congr fun x m ↦ ⟨fun hf ↦ ⟨hf.toFinset, fun a ⟨h1, h2, h3⟩ hle ↦
          h3 (hf.mem_toFinset.mpr ⟨h1, h2, hle⟩)⟩, fun ⟨F, hF⟩ ↦ F.finite_toSet.subset fun a ha ↦
          by by_contra hn; exact hF a ⟨ha.1, ha.2.1, hn⟩ ha.2.2⟩]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iUnion fun F ↦ MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_le (measurable_exclusionArrival c a.1 a.2) measurable_const).compl
  have h4 : MeasurableSet {ω : ExclusionClockSample S | ∀ (x : S) (m : ℕ),
      (∃ K : ℕ, ¬ HasFwdRingChain c 0 (m : ℝ) K x ω) ∧
      (∃ K : ℕ, ¬ HasBwdRingChain c 0 (m : ℝ) K x ω)} := by
    rw [show {ω : ExclusionClockSample S | _} = ⋂ x : S, ⋂ m : ℕ,
        ((⋃ K, {ω | HasFwdRingChain c 0 (m : ℝ) K x ω}ᶜ) ∩
         (⋃ K, {ω | HasBwdRingChain c 0 (m : ℝ) K x ω}ᶜ)) by ext; simp]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun m ↦
      (MeasurableSet.iUnion fun K ↦ (measurableSet_hasFwdRingChain c 0 (m : ℝ) K x).compl).inter
        (MeasurableSet.iUnion fun K ↦ (measurableSet_hasBwdRingChain c 0 (m : ℝ) K x).compl)
  simpa only [exclusionGoodClocks_def, basicGoodClocks, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter h4))

private lemma ae_noSimulRings [Countable S] (c : S → S → ℝ) :
    ∀ᵐ ω ∂exclusionClockMeasure S,
      ∀ p₁ p₂ n₁ n₂, 0 < c p₁.1 p₁.2 → 0 < c p₂.1 p₂.2 →
        exclusionArrival c p₁ n₁ ω = exclusionArrival c p₂ n₂ ω → p₁ = p₂ ∧ n₁ = n₂ :=
  ae_all_iff.mpr fun p₁ ↦ ae_all_iff.mpr fun p₂ ↦ ae_all_iff.mpr fun n₁ ↦ ae_all_iff.mpr fun n₂ ↦ by
    by_cases hc : 0 < c p₁.1 p₁.2 ∧ 0 < c p₂.1 p₂.2
    · by_cases hp : p₁ = p₂
      · subst hp; filter_upwards [ae_mem_basicGoodClocks] with ω hω _ _ heq
        exact ⟨rfl, (strictMono_exclusionArrival hc.1 (hω p₁).1).injective heq⟩
      · let E : Set ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) :=
          {z | exclusionStreamArrival (c p₁.1 p₁.2 / 2) n₁ z.1 =
            exclusionStreamArrival (c p₂.1 p₂.2 / 2) n₂ z.2}
        have hE : MeasurableSet E := measurableSet_eq_fun
          ((measurable_exclusionStreamArrival _ n₁).comp measurable_fst)
          ((measurable_exclusionStreamArrival _ n₂).comp measurable_snd)
        rw [ae_iff]
        refine measure_mono_null (t := (fun ω : ExclusionClockSample S ↦ (ω p₁, ω p₂)) ⁻¹' E)
          (fun ω hω ↦ by
            push Not at hω
            simpa [E, exclusionArrival_def] using hω.2.2.1) ?_
        rw [← Measure.map_apply ((measurable_pi_apply p₁).prodMk (measurable_pi_apply p₂)) hE,
          exclusionClockMeasure_def, Measure.infinitePi_map_eval_prod hp,
          Measure.prod_apply_symm hE]
        simp [fun w₂ : ℕ → ℝ≥0 ↦ show exclusionStreamMeasure ((fun w₁ ↦ (w₁, w₂)) ⁻¹' E) = 0 by
          simpa [E] using exclusionStreamMeasure_arrival_eq_zero (half_pos hc.1) n₁
            (exclusionStreamArrival (c p₂.1 p₂.2 / 2) n₂ w₂)]
    · exact ae_of_all _ fun _ h1' h2' _ ↦ False.elim (hc ⟨h1', h2'⟩)

private lemma tsum_incident_rate_le [DecidableEq S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c)
    {M : ℝ} (hM : ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) (x : S) :
    (∑' p : S × S, if (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 then
      ENNReal.ofReal (c p.1 p.2 / 2) else 0) ≤ ENNReal.ofReal M := by
  have hnn : ∀ y, 0 ≤ c x y / 2 := fun y ↦ div_nonneg (hc.nonneg x y) (by positivity)
  refine (tsum_le_tsum fun p : S × S ↦ (by
    by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = x <;> simp [h1, h2] <;> split_ifs <;> simp :
    (if (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 then ENNReal.ofReal (c p.1 p.2 / 2) else 0) ≤
      (if p.1 = x then ENNReal.ofReal (c p.1 p.2 / 2) else 0) +
      (if p.2 = x then ENNReal.ofReal (c p.1 p.2 / 2) else 0))).trans ?_
  rw [tsum_add,
    show (∑' p : S × S, if p.1 = x then ENNReal.ofReal (c p.1 p.2 / 2) else 0) =
        ∑' y : S, ENNReal.ofReal (c x y / 2) by
      rw [tsum_prod']; simp_rw [show ∀ a : S, (∑' b : S, if a = x then ENNReal.ofReal (c a b / 2)
        else 0) = if a = x then ∑' b : S, ENNReal.ofReal (c a b / 2) else 0 from
          fun a ↦ by by_cases h : a = x <;> simp [h]]; exact tsum_ite_eq x _,
    show (∑' p : S × S, if p.2 = x then ENNReal.ofReal (c p.1 p.2 / 2) else 0) =
        ∑' y : S, ENNReal.ofReal (c x y / 2) by
      rw [tsum_prod']; exact tsum_congr fun a ↦ by rw [tsum_ite_eq x, hc.symm a x],
    ← ENNReal.ofReal_tsum_of_nonneg hnn ((hM x).1.div_const 2),
    ← ENNReal.ofReal_add (tsum_nonneg hnn) (tsum_nonneg hnn), tsum_div_const, add_halves]
  exact ENNReal.ofReal_le_ofReal (hM x).2

private lemma ae_locallyFiniteRings [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) {M : ℝ} (hM : ∀ x, Summable (c x) ∧ ∑' y, c x y ≤ M) :
    ∀ᵐ ω ∂exclusionClockMeasure S, ∀ (x : S) (m : ℕ),
      {(p, n) : (S × S) × ℕ |
        (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 ∧ exclusionArrival c p n ω ≤ (m : ℝ)}.Finite :=
  ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun m ↦ by
    classical
    let g (a : (S × S) × ℕ) (ω : ExclusionClockSample S) : ℝ≥0∞ :=
      if (a.1.1 = x ∨ a.1.2 = x) ∧ 0 < c a.1.1 a.1.2 ∧
        exclusionArrival c a.1 a.2 ω ≤ (m : ℝ) then 1 else 0
    have hg_m : ∀ a, Measurable (g a) := fun a ↦ Measurable.ite ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_le (measurable_exclusionArrival c a.1 a.2)
        measurable_const))) measurable_const measurable_const
    have hint : ∫⁻ ω, (∑' a, g a ω) ∂exclusionClockMeasure S =
        (∑' p : S × S, if (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 then
          ENNReal.ofReal (c p.1 p.2 / 2) else 0) * ENNReal.ofReal (m : ℝ) := by
      rw [lintegral_tsum fun a ↦ (hg_m a).aemeasurable, tsum_prod', ← ENNReal.tsum_mul_right]
      refine tsum_congr fun p ↦ ?_
      by_cases hp : (p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hp)]
        simp_rw [show ∀ n : ℕ, ∫⁻ ω, g (p, n) ω ∂exclusionClockMeasure S =
            ∫⁻ w, (Set.Iic (m : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (exclusionStreamArrival (c p.1 p.2 / 2) n w) ∂exclusionStreamMeasure from fun n ↦ by
          have hfn : Measurable fun w : ℕ → ℝ≥0 ↦ (Set.Iic (m : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (exclusionStreamArrival (c p.1 p.2 / 2) n w) :=
            (measurable_const.indicator measurableSet_Iic).comp
              (measurable_exclusionStreamArrival _ n)
          rw [← map_eval_clock p, lintegral_map hfn (measurable_pi_apply p)]
          exact lintegral_congr fun ω ↦ by
            simp [g, hp.1, hp.2, Set.indicator, exclusionArrival_def]]
        rw [lintegral_tsum_exclusionStreamArrival (half_pos hp.2)
            (measurable_const.indicator measurableSet_Iic),
          lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Set.Iic_inter_Ioi, lintegral_const, one_mul, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero]
      · simp only [hp, ↓reduceIte, zero_mul, g]
        exact tsum_eq_zero_iff.mpr fun n ↦ by
          simp [show ∀ ω, ¬ ((p.1 = x ∨ p.2 = x) ∧ 0 < c p.1 p.2 ∧
            exclusionArrival c p n ω ≤ (m : ℝ)) from fun _ h ↦ hp ⟨h.1, h.2.1⟩]
    have hlt : ∫⁻ ω, (∑' a, g a ω) ∂exclusionClockMeasure S < ⊤ :=
      (hint.le.trans (mul_le_mul_of_nonneg_right (tsum_incident_rate_le hc hM x)
        bot_le)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    filter_upwards [ae_lt_top (measurable_ennreal_tsum hg_m) hlt.ne] with ω hfin
    by_contra hinf
    exact hfin.ne (top_unique <| le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top
      tendsto_const_nhds fun N ↦ by
        obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
        simpa [hFcard] using (Finset.sum_congr rfl fun a ha ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (hFsub ha)) :
            ∑ a ∈ F, g a ω = ∑ _ ∈ F, (1 : ℝ≥0∞)).symm.trans_le (sum_le_tsum F))

/-- Almost every bond-clock realization belongs to `exclusionGoodClocks c`. -/
theorem ae_mem_exclusionGoodClocks [Countable S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c) :
    ∀ᵐ ω ∂exclusionClockMeasure S, ω ∈ exclusionGoodClocks c := by
  obtain ⟨M, hM0, hM⟩ := hc.exists_rowSum_le
  have h4 : ∀ᵐ ω ∂exclusionClockMeasure S, ∀ (x : S) (m : ℕ),
      (∃ K : ℕ, ¬ HasFwdRingChain c 0 (m : ℝ) K x ω) ∧
      (∃ K : ℕ, ¬ HasBwdRingChain c 0 (m : ℝ) K x ω) := ae_all_iff.mpr fun x ↦
    ae_all_iff.mpr fun m ↦
      let htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((M * (m : ℝ)) ^ K / (K.factorial : ℝ)))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp
          (FloorSemiring.tendsto_pow_div_factorial_atTop (M * (m : ℝ)))
      let hkill (P : ℕ → ExclusionClockSample S → Prop)
          (hP : ∀ K, exclusionClockMeasure S {ω | P K ω} ≤
            ENNReal.ofReal ((M * (m : ℝ)) ^ K / (K.factorial : ℝ))) :
          ∀ᵐ ω ∂exclusionClockMeasure S, ∃ K : ℕ, ¬ P K ω := by
        rw [ae_iff, show {ω : ExclusionClockSample S | ¬ ∃ K, ¬ P K ω} = ⋂ K, {ω | P K ω} by
          ext; simp]
        exact le_antisymm (ge_of_tendsto' htend fun K ↦
          (measure_mono (Set.iInter_subset _ K)).trans (hP K)) bot_le
      (hkill _ fun K ↦ exclusionClockMeasure_hasFwdRingChain_le hc hM0 hM
        (Nat.cast_nonneg m) K x).and (hkill _ fun K ↦
        exclusionClockMeasure_hasBwdRingChain_le hc hM0 hM (Nat.cast_nonneg m) K x)
  filter_upwards [ae_mem_basicGoodClocks, ae_noSimulRings c, ae_locallyFiniteRings hc hM, h4]
    with ω ha hb hc' hd using ⟨ha, hb, hc', hd⟩

end GoodClocks

/-! ### Part 3: Finite-Volume Rate Truncation and Short-Time Ring Counts -/

section FiniteVolume

/-- Finite-volume truncation of jump rate `c` supported on `F × F`. -/
def truncRate (c : S → S → ℝ) (F : Finset S) (x y : S) : ℝ :=
  @ite ℝ (x ∈ F ∧ y ∈ F) (Classical.propDecidable _) (c x y) 0

/-- Definitional expansion of `truncRate`. -/
theorem truncRate_def (c : S → S → ℝ) (F : Finset S) (x y : S) :
    truncRate c F x y = @ite ℝ (x ∈ F ∧ y ∈ F) (Classical.propDecidable _) (c x y) 0 := by rfl

/-- Finite-volume truncation preserves `IsSymmetricExclusionRate`. -/
theorem isSymmetricExclusionRate_truncRate {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) : IsSymmetricExclusionRate (truncRate c F) := by
  classical
  obtain ⟨M, hM0, hM⟩ := hc.exists_rowSum_le
  have hnn : ∀ x y, 0 ≤ truncRate c F x y := fun x y ↦ by
    by_cases h : x ∈ F ∧ y ∈ F <;> simp [truncRate_def, h, hc.nonneg]
  refine ⟨fun x ↦ by simp [truncRate_def, hc.diag x], fun x y ↦ by
      by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;> simp [truncRate_def, hx, hy, hc.symm],
    hnn, M, hM0, fun x ↦ ?_⟩
  have hle : ∀ y, truncRate c F x y ≤ c x y := fun y ↦ by
    by_cases h : x ∈ F ∧ y ∈ F <;> simp [truncRate_def, h, hc.nonneg]
  have hs := Summable.of_nonneg_of_le (hnn x) hle (hM x).1
  exact ⟨hs, (hs.tsum_le_tsum hle (hM x).1).trans (hM x).2⟩

/-- Every good clock configuration for `c` is also good for `truncRate c F`. -/
theorem exclusionGoodClocks_subset_truncRate (c : S → S → ℝ) (F : Finset S) :
    exclusionGoodClocks c ⊆ exclusionGoodClocks (truncRate c F) := fun ω hω ↦ by
  classical
  have hpos_eq : ∀ {x y : S}, 0 < truncRate c F x y → 0 < c x y ∧ truncRate c F x y = c x y :=
    fun {x y} h ↦ by
      have hm : x ∈ F ∧ y ∈ F := by by_contra hn; simp [truncRate_def, hn] at h
      have he : truncRate c F x y = c x y := by simp [truncRate_def, hm]
      exact ⟨he ▸ h, he⟩
  have hring : ∀ {p : S × S} {t : ℝ}, HasExclusionRing (truncRate c F) p t ω →
      HasExclusionRing c p t ω := fun h ↦ by
    rcases (hasExclusionRing_iff _ _ _ _).mp h with ⟨hpos, n, hn⟩
    rcases hpos_eq hpos with ⟨hc, he⟩
    exact (hasExclusionRing_iff _ _ _ _).mpr ⟨hc, n, by simpa [exclusionArrival_def, he] using hn⟩
  refine ⟨hω.1, fun p₁ p₂ n₁ n₂ h1 h2 heq ↦
      let ⟨hc1, he1⟩ := hpos_eq h1; let ⟨hc2, he2⟩ := hpos_eq h2
      hω.2.1 p₁ p₂ n₁ n₂ hc1 hc2 (by simpa [exclusionArrival_def, he1, he2] using heq),
    fun x m ↦ (hω.2.2.1 x m).subset fun ⟨p, n⟩ ⟨hi, hpos, hle⟩ ↦
      let ⟨hc, he⟩ := hpos_eq hpos; ⟨hi, hc, by simpa [exclusionArrival_def, he] using hle⟩,
    fun x m ↦ let ⟨⟨Kf, hKf⟩, ⟨Kb, hKb⟩⟩ := hω.2.2.2 x m
      ⟨⟨Kf, fun ⟨v, p, τ, hv, hst, hbd, hr⟩ ↦ hKf ⟨v, p, τ, hv, hst, hbd, fun j ↦
          ⟨hring (hr j).1, (hr j).2⟩⟩⟩,
        ⟨Kb, fun ⟨v, p, τ, hv, hst, hbd, hr⟩ ↦ hKb ⟨v, p, τ, hv, hst, hbd, fun j ↦
          ⟨hring (hr j).1, (hr j).2⟩⟩⟩⟩⟩

/-- Total bond-ring intensity on the finite volume `F`. -/
def truncTotalRate (c : S → S → ℝ) (F : Finset S) : ℝ := (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y

/-- Definitional expansion of `truncTotalRate`. -/
theorem truncTotalRate_def (c : S → S → ℝ) (F : Finset S) :
    truncTotalRate c F = (1 / 2 : ℝ) * ∑ x ∈ F, ∑ y ∈ F, c x y := by rfl

private lemma truncTotalRate_eq_sum_prod (c : S → S → ℝ) (F : Finset S) :
    truncTotalRate c F = ∑ p ∈ F ×ˢ F, c p.1 p.2 / 2 := by
  simp [truncTotalRate_def, Finset.sum_product, Finset.mul_sum, div_eq_inv_mul]

/-- Event that no bond in `F × F` rings in `(s, s + h]`. -/
def silentRingsEvent (c : S → S → ℝ) (F : Finset S) (s h : ℝ) : Set (ExclusionClockSample S) :=
  {ω | ∀ p ∈ F ×ˢ F, ∀ n : ℕ,
    ¬ (0 < c p.1 p.2 ∧ s < exclusionArrival c p n ω ∧ exclusionArrival c p n ω ≤ s + h)}

/-- Definitional expansion of `silentRingsEvent`. -/
theorem silentRingsEvent_def (c : S → S → ℝ) (F : Finset S) (s h : ℝ) :
    silentRingsEvent c F s h = {ω | ∀ p ∈ F ×ˢ F, ∀ n : ℕ,
      ¬ (0 < c p.1 p.2 ∧ s < exclusionArrival c p n ω ∧
        exclusionArrival c p n ω ≤ s + h)} := by rfl

/-- Event that bond `p ∈ F × F` rings once in `(s, s + h]` and no other bond in `F × F` rings. -/
def singleRingEvent (c : S → S → ℝ) (F : Finset S) (s h : ℝ) (p : S × S) :
    Set (ExclusionClockSample S) :=
  {ω | p ∈ F ×ˢ F ∧ 0 < c p.1 p.2 ∧
    (∃! n : ℕ, s < exclusionArrival c p n ω ∧ exclusionArrival c p n ω ≤ s + h) ∧
    ∀ q ∈ F ×ˢ F, q ≠ p → ∀ n : ℕ,
      ¬ (0 < c q.1 q.2 ∧ s < exclusionArrival c q n ω ∧ exclusionArrival c q n ω ≤ s + h)}

/-- Definitional expansion of `singleRingEvent`. -/
theorem singleRingEvent_def (c : S → S → ℝ) (F : Finset S) (s h : ℝ) (p : S × S) :
    singleRingEvent c F s h p = {ω | p ∈ F ×ˢ F ∧ 0 < c p.1 p.2 ∧
      (∃! n : ℕ, s < exclusionArrival c p n ω ∧ exclusionArrival c p n ω ≤ s + h) ∧
      ∀ q ∈ F ×ˢ F, q ≠ p → ∀ n : ℕ,
        ¬ (0 < c q.1 q.2 ∧ s < exclusionArrival c q n ω ∧
          exclusionArrival c q n ω ≤ s + h)} := by rfl

/-- Event that at least two rings occur among bonds in `F × F` during `(s, s + h]`. -/
def multiRingEvent (c : S → S → ℝ) (F : Finset S) (s h : ℝ) : Set (ExclusionClockSample S) :=
  (silentRingsEvent c F s h ∪ ⋃ p ∈ F ×ˢ F, singleRingEvent c F s h p)ᶜ

/-- Definitional expansion of `multiRingEvent`. -/
theorem multiRingEvent_def (c : S → S → ℝ) (F : Finset S) (s h : ℝ) : multiRingEvent c F s h =
    (silentRingsEvent c F s h ∪ ⋃ p ∈ F ×ˢ F, singleRingEvent c F s h p)ᶜ := by rfl

private lemma ae_tendstoOnFinset (F : Finset S) :
    ∀ᵐ ω ∂exclusionClockMeasure S, ∀ p ∈ F ×ˢ F,
      Tendsto (fun n ↦ arrival exclusionStreamCoord n (ω p)) atTop atTop :=
  (ae_all_iff.mpr fun p : (F ×ˢ F : Finset (S × S)) ↦
    ae_of_ae_map (measurable_pi_apply p.1).aemeasurable
      (by rw [map_eval_clock]; exact ae_tendsto_arrival_exclusionStreamMeasure)).mono
    fun _ hω p hp ↦ hω ⟨p, hp⟩

private lemma window_count_iff {r : ℝ} (hr : 0 < r) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    {w : ℕ → ℝ≥0} (htend : Tendsto (fun n ↦ arrival exclusionStreamCoord n w) atTop atTop) :
    let u := Real.toNNReal r * Real.toNNReal h
    let ws := exclusionStreamShift (Real.toNNReal r * Real.toNNReal s) w
    ((∀ n : ℕ, ¬ (s < exclusionStreamArrival r n w ∧ exclusionStreamArrival r n w ≤ s + h)) ↔
      renewalCountNat exclusionStreamCoord u ws = 0) ∧
    ((∃! n : ℕ, s < exclusionStreamArrival r n w ∧ exclusionStreamArrival r n w ≤ s + h) ↔
      renewalCountNat exclusionStreamCoord u ws = 1) := by
  intro u ws; set us := Real.toNNReal r * Real.toNNReal s
  set a := renewalCountNat exclusionStreamCoord us w
  set b := renewalCountNat exclusionStreamCoord (us + u) w
  have hmem : ∀ n : ℕ, (s < exclusionStreamArrival r n w ∧ exclusionStreamArrival r n w ≤ s + h) ↔
      a ≤ n ∧ n < b := fun n ↦ by
    have hus : (us : ℝ) = r * s := by simp [us, Real.coe_toNNReal r hr.le, Real.coe_toNNReal s hs]
    have hu : (u : ℝ) = r * h := by simp [u, Real.coe_toNNReal r hr.le, Real.coe_toNNReal h hh]
    simp only [exclusionStreamArrival_def, hr, ↓reduceIte, lt_div_iff₀ hr, div_le_iff₀ hr]
    refine and_congr ?_ ?_
    · rw [show s * r = (us : ℝ) by linarith, NNReal.coe_lt_coe, ← not_le,
        ← le_renewalCountNat_iff htend]; omega
    · rw [show (s + h) * r = ((us + u : ℝ≥0) : ℝ) by push_cast; linarith, NNReal.coe_le_coe,
        ← le_renewalCountNat_iff htend]; omega
  rw [show renewalCountNat exclusionStreamCoord u ws = b - a by
    rw [show ws = exclusionStreamShift us w from rfl,
      ← renewalCountNat_comp (T := exclusionStreamCoord) (f := exclusionStreamShift us) u w,
      show (fun n ω ↦ exclusionStreamCoord n (exclusionStreamShift us ω)) =
        renewalRestart exclusionStreamCoord us from funext fun n ↦ funext fun ω ↦
          exclusionStreamShift_def us ω n]
    exact renewalCountNat_renewalRestart htend us u]
  simp_rw [hmem]
  exact ⟨⟨fun h ↦ by by_contra hne; exact h a ⟨le_rfl, by omega⟩, fun h n ⟨h1, h2⟩ ↦ by omega⟩,
    ⟨fun ⟨n, ⟨hn1, hn2⟩, hu⟩ ↦ by
      have := hu a ⟨le_rfl, by omega⟩
      by_contra hne; have := hu (a + 1) ⟨by omega, by omega⟩; omega,
      fun h1 ↦ ⟨a, ⟨le_rfl, by omega⟩, fun m ⟨h1', h2'⟩ ↦ by omega⟩⟩⟩

private def countEq (c : S → S → ℝ) (h : ℝ) (p : S × S) (k : ℕ) : Set (ℕ → ℝ≥0) :=
  {w | renewalCountNat exclusionStreamCoord
    (Real.toNNReal (c p.1 p.2 / 2) * Real.toNNReal h) w = k}

private def cylCount (c : S → S → ℝ) (F : Finset S) (h : ℝ) (k : S × S → ℕ) :
    Set (ExclusionClockSample S) :=
  ((F ×ˢ F : Finset (S × S)) : Set (S × S)).pi fun q ↦
    if 0 < c q.1 q.2 then countEq c h q (k q) else Set.univ

private lemma measurableSet_cylCount (c : S → S → ℝ) (F : Finset S) (h : ℝ) (k : S × S → ℕ) :
    MeasurableSet (cylCount c F h k) := MeasurableSet.pi (F ×ˢ F).countable_toSet fun q _ ↦ by
  split_ifs <;> [exact measurable_renewalCountNat (fun j ↦ measurable_pi_apply j) _
    (measurableSet_singleton _); exact MeasurableSet.univ]

private lemma stream_count_real (c : S → S → ℝ) {h : ℝ} (hh : 0 ≤ h) (q : S × S) (k : ℕ) :
    (exclusionStreamMeasure (if 0 < c q.1 q.2 then countEq c h q k else Set.univ)).toReal =
      if 0 < c q.1 q.2 then
        Real.exp (-(c q.1 q.2 / 2 * h)) * (c q.1 q.2 / 2 * h) ^ k / (k.factorial : ℝ) else 1 := by
  by_cases hcq : 0 < c q.1 q.2
  · simp only [hcq, ↓reduceIte, countEq]; change exclusionStreamMeasure.real _ = _
    rw [measureReal_renewalCountNat_eq_of_expMeasure iIndepFun_exclusionStreamCoord
      hasLaw_exclusionStreamCoord_expMeasure]
    simp [Real.coe_toNNReal _ (half_pos hcq).le, Real.coe_toNNReal h hh]
  · simp [hcq]

private lemma stream_count0_real {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c) {h : ℝ}
    (hh : 0 ≤ h) (q : S × S) :
    (exclusionStreamMeasure (if 0 < c q.1 q.2 then countEq c h q 0 else Set.univ)).toReal =
      Real.exp (-(c q.1 q.2 / 2 * h)) := by
  rw [stream_count_real c hh q 0]
  split_ifs with hcq <;> [simp; simp [le_antisymm (not_lt.mp hcq) (hc.nonneg _ _)]]

private def cylOne [DecidableEq S] (c : S → S → ℝ) (F : Finset S) (h : ℝ) (p : S × S) :
    Set (ExclusionClockSample S) :=
  if p ∈ F ×ˢ F ∧ 0 < c p.1 p.2 then cylCount c F h (fun q ↦ if q = p then 1 else 0) else ∅

private lemma measurableSet_cylOne [DecidableEq S] (c : S → S → ℝ) (F : Finset S) (h : ℝ)
    (p : S × S) : MeasurableSet (cylOne c F h p) := by
  dsimp [cylOne]; split_ifs <;> [exact measurableSet_cylCount c F h _; exact MeasurableSet.empty]

private lemma ae_silentRingsEvent_eq (c : S → S → ℝ) (F : Finset S) {s h : ℝ} (hs : 0 ≤ s)
    (hh : 0 ≤ h) : silentRingsEvent c F s h =ᵐ[exclusionClockMeasure S]
      exclusionShiftClock c (Real.toNNReal s) ⁻¹' cylCount c F h (fun _ ↦ 0) := by
  filter_upwards [ae_tendstoOnFinset F] with ω hω
  simp only [silentRingsEvent_def, cylCount, countEq, Set.mem_ofPred, Set.mem_preimage, Set.mem_pi,
    Finset.mem_coe, exclusionShiftClock_apply, exclusionArrival_def]
  refine forall₂_congr fun p hp ↦ ?_
  by_cases hcp : 0 < c p.1 p.2
  · simp only [hcp, ↓reduceIte, true_and, Set.mem_ofPred]
    exact (window_count_iff (half_pos hcp) hs hh (hω p hp)).1
  · simp [hcp]

private lemma ae_singleRingEvent_eq [DecidableEq S] (c : S → S → ℝ) (F : Finset S) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (p : S × S) : singleRingEvent c F s h p =ᵐ[exclusionClockMeasure S]
      exclusionShiftClock c (Real.toNNReal s) ⁻¹' cylOne c F h p := by
  filter_upwards [ae_tendstoOnFinset F] with ω hω
  by_cases hp : p ∈ F ×ˢ F ∧ 0 < c p.1 p.2
  · rw [singleRingEvent_def, cylOne, ite_eq_left_iff.mpr fun h ↦ False.elim (h hp)]
    simp only [hp.1, hp.2, true_and, cylCount, countEq, Set.mem_ofPred, Set.mem_preimage,
      Set.mem_pi, Finset.mem_coe, exclusionShiftClock_apply, exclusionArrival_def]
    refine ⟨fun ⟨h1, hrest⟩ q hq ↦ ?_, fun hall ↦
      ⟨(window_count_iff (half_pos hp.2) hs hh (hω p hp.1)).2.mpr
          (by simpa [hp.2] using hall p hp.1),
        fun q hq hqp n ⟨hcq, hn⟩ ↦ ((window_count_iff (half_pos hcq) hs hh (hω q hq)).1.mpr
          (by simpa [hqp, hcq] using hall q hq)) n hn⟩⟩
    split_ifs with hcq hqp
    · subst hqp; exact (window_count_iff (half_pos hp.2) hs hh (hω q hq)).2.mp h1
    · exact (window_count_iff (half_pos hcq) hs hh (hω q hq)).1.mp fun n hn ↦
        hrest q hq hqp n ⟨hcq, hn⟩
    · trivial
  · rw [singleRingEvent_def, cylOne, ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
    simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨h1, h2, _⟩ ↦ hp ⟨h1, h2⟩

private lemma measureReal_cylCount (c : S → S → ℝ) (F : Finset S) (h : ℝ) (k : S × S → ℕ) :
    (exclusionClockMeasure S).real (cylCount c F h k) =
      ∏ q ∈ F ×ˢ F, (exclusionStreamMeasure
        (if 0 < c q.1 q.2 then countEq c h q (k q) else Set.univ)).toReal := by
  rw [Measure.real, cylCount, exclusionClockMeasure_def, Measure.infinitePi_pi _ fun q _ ↦ by
      split_ifs <;> [exact measurable_renewalCountNat (fun j ↦ measurable_pi_apply j) _
        (measurableSet_singleton _); exact MeasurableSet.univ], ENNReal.toReal_prod]

private lemma measureReal_cylZero {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {h : ℝ} (hh : 0 ≤ h) :
    (exclusionClockMeasure S).real (cylCount c F h (fun _ ↦ 0)) =
      Real.exp (-(truncTotalRate c F * h)) := by
  rw [measureReal_cylCount, Finset.prod_congr rfl fun p _ ↦ stream_count0_real hc hh p,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, truncTotalRate_eq_sum_prod]

private lemma measureReal_cylOne [DecidableEq S] {c : S → S → ℝ}
    (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {h : ℝ} (hh : 0 ≤ h) {p : S × S} (hp : p ∈ F ×ˢ F) :
    (exclusionClockMeasure S).real (cylOne c F h p) =
      (c p.1 p.2 / 2) * h * Real.exp (-(truncTotalRate c F * h)) := by
  by_cases hcp : 0 < c p.1 p.2
  · rw [cylOne, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hp, hcp⟩), measureReal_cylCount,
      ← Finset.mul_prod_erase (F ×ˢ F) _ hp, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      stream_count_real c hh p 1, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcp),
      Finset.prod_congr rfl fun q hq ↦ (by
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hq).1 h)]
        exact stream_count0_real hc hh q :
          (exclusionStreamMeasure (if 0 < c q.1 q.2 then countEq c h q (if q = p then 1 else 0)
            else Set.univ)).toReal = Real.exp (-(c q.1 q.2 / 2 * h)))]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_sum, ← Real.exp_add,
      Finset.add_sum_erase (F ×ˢ F) (fun q ↦ -(c q.1 q.2 / 2 * h)) hp,
      Finset.sum_neg_distrib, ← Finset.sum_mul, truncTotalRate_eq_sum_prod]
  · rw [cylOne, ite_eq_right_iff.mpr fun h ↦ False.elim (hcp h.2)]
    simp [le_antisymm (not_lt.mp hcp) (hc.nonneg _ _)]

/-- Exact probability of observing zero rings in `F × F` during `(s, s + h]`. -/
theorem measureReal_silentRingsEvent {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (exclusionClockMeasure S).real (silentRingsEvent c F s h) =
      Real.exp (-(truncTotalRate c F * h)) := by
  rw [measureReal_congr (ae_silentRingsEvent_eq c F hs hh),
    (measurePreserving_exclusionShiftClock c (Real.toNNReal s)).measureReal_preimage
      (measurableSet_cylCount c F h _).nullMeasurableSet, measureReal_cylZero hc F hh]

/-- Exact probability of observing a single ring on bond `p ∈ F × F` during `(s, s + h]`. -/
theorem measureReal_singleRingEvent {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {p : S × S} (hp : p ∈ F ×ˢ F) :
    (exclusionClockMeasure S).real (singleRingEvent c F s h p) =
      (c p.1 p.2 / 2) * h * Real.exp (-(truncTotalRate c F * h)) := by
  classical
  rw [measureReal_congr (ae_singleRingEvent_eq c F hs hh p),
    (measurePreserving_exclusionShiftClock c (Real.toNNReal s)).measureReal_preimage
      (measurableSet_cylOne c F h p).nullMeasurableSet, measureReal_cylOne hc F hh hp]

/-- Quadratic upper bound `(truncTotalRate c F * h) ^ 2` on the probability of observing two or
more rings in `F × F` during `(s, s + h]`. -/
theorem measureReal_multiRingEvent_le {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (F : Finset S) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (exclusionClockMeasure S).real (multiRingEvent c F s h) ≤ (truncTotalRate c F * h) ^ 2 := by
  classical
  have hae_u : (silentRingsEvent c F s h ∪ ⋃ p ∈ F ×ˢ F, singleRingEvent c F s h p) =ᵐ[
      exclusionClockMeasure S] exclusionShiftClock c (Real.toNNReal s) ⁻¹'
        (cylCount c F h (fun _ ↦ 0) ∪ ⋃ p ∈ F ×ˢ F, cylOne c F h p) := by
    filter_upwards [ae_silentRingsEvent_eq c F hs hh, ae_all_iff.mpr fun p :
        (F ×ˢ F : Finset (S × S)) ↦ ae_singleRingEvent_eq c F hs hh p.1] with _ hsil hsing
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage]
    exact or_congr hsil (exists_congr fun p ↦ exists_congr fun hp ↦ hsing ⟨p, hp⟩)
  have hdisj_one : Set.PairwiseDisjoint ((F ×ˢ F : Finset (S × S)) : Set (S × S)) (cylOne c F h) :=
    fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      dsimp only [cylOne] at h1 h2; split_ifs at h1 h2 with hp1 hp2
      · have ha := h1 p₁ hp1.1; have hb := h2 p₁ hp1.1
        simp only [↓reduceIte, hne, hp1.2, countEq, Set.mem_ofPred] at ha hb; omega
      all_goals first | exact h1 | exact h2
  have hdisj_zero : Disjoint (cylCount c F h (fun _ ↦ 0)) (⋃ p ∈ F ×ˢ F, cylOne c F h p) :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ by
      rcases Set.mem_iUnion₂.mp h1 with ⟨p, hp, h1p⟩; dsimp only [cylOne] at h1p
      split_ifs at h1p with hcp
      · have ha := h0 p hp; have hb := h1p p hp
        simp only [hcp.2, ↓reduceIte, countEq, Set.mem_ofPred] at ha hb; omega
      · exact h1p
  have hmeas_u : MeasurableSet (⋃ p ∈ F ×ˢ F, cylOne c F h p) :=
    Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_cylOne c F h p
  rw [multiRingEvent_def, measureReal_congr hae_u.compl, ← Set.preimage_compl,
    (measurePreserving_exclusionShiftClock c (Real.toNNReal s)).measureReal_preimage
      ((measurableSet_cylCount c F h _).union hmeas_u).compl.nullMeasurableSet,
    probReal_compl_eq_one_sub ((measurableSet_cylCount c F h _).union hmeas_u),
    measureReal_union hdisj_zero hmeas_u (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset hdisj_one (fun p _ ↦ measurableSet_cylOne c F h p),
    measureReal_cylZero hc F hh, Finset.sum_congr rfl fun p hp ↦ measureReal_cylOne hc F hh hp,
    ← Finset.sum_mul, ← Finset.sum_mul, ← truncTotalRate_eq_sum_prod]
  have hx0 : 0 ≤ truncTotalRate c F * h := mul_nonneg
    (truncTotalRate_eq_sum_prod c F ▸ Finset.sum_nonneg fun _ _ ↦ div_nonneg (hc.nonneg _ _)
      (by positivity)) hh
  nlinarith [Real.add_one_le_exp (-(truncTotalRate c F * h))]

end FiniteVolume

end PaperLib.ProbabilityTheory

end
