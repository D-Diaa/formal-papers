module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Basic
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Restart.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Canonical Poisson Bond-Clock Probability Space for Symmetric Exclusion Processes

This file constructs the canonical Poisson bond-clock probability space for symmetric exclusion
processes on an arbitrary site type `S` with jump-rate kernel `c : S → S → ℝ`, built directly on
`TauCeti.Probability.Renewal` under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.exclusionStreamCoord`: coordinate evaluation on a unit-rate
  inter-arrival stream `ℕ → ℝ≥0`.
* `PaperLib.ProbabilityTheory.exclusionStreamMeasure`: unit-rate Poisson inter-arrival stream
  measure `Measure.infinitePi (fun _ ↦ nnrealExpMeasure 1)`.
* `PaperLib.ProbabilityTheory.exclusionStreamArrival`: `n`-th scaled arrival time of a unit-rate
  stream at rate `r` (defaulting to `-1` for `r ≤ 0`).
* `PaperLib.ProbabilityTheory.ExclusionClockSample`: canonical bond-clock sample space
  `(S × S) → (ℕ → ℝ≥0)`.
* `PaperLib.ProbabilityTheory.exclusionClockMeasure`: product probability measure assigning an
  independent unit-rate stream to every ordered bond `p : S × S`.
* `PaperLib.ProbabilityTheory.exclusionArrival`: `n`-th ring time of ordered bond `p` at rate
  `c p.1 p.2 / 2`.
* `PaperLib.ProbabilityTheory.HasExclusionRing`: predicate that bond `p` rings at time `t`.
* `PaperLib.ProbabilityTheory.bondOtherSite` and `PaperLib.ProbabilityTheory.IsIncidentTo`:
  bond endpoint and incidence helpers.
* `PaperLib.ProbabilityTheory.exclusionStreamShift` and
  `PaperLib.ProbabilityTheory.exclusionStreamTrunc`: single-stream exponential restart and past
  truncation at time `t : ℝ≥0`.
* `PaperLib.ProbabilityTheory.exclusionShiftClock` and
  `PaperLib.ProbabilityTheory.exclusionTruncClock`: coordinatewise time shift and past truncation
  on `ExclusionClockSample S`.

## Main results

* `PaperLib.ProbabilityTheory.iIndepFun_exclusionStreamCoord`,
  `PaperLib.ProbabilityTheory.hasLaw_exclusionStreamCoord_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_pos_exclusionStreamMeasure`, and
  `PaperLib.ProbabilityTheory.ae_tendsto_arrival_exclusionStreamMeasure`: basic almost-sure and
  distributional properties of the unit-rate stream measure.
* `PaperLib.ProbabilityTheory.exclusionStreamMeasure_arrival_eq_zero`: atomlessness of scaled
  positive-rate arrival times.
* `PaperLib.ProbabilityTheory.measurePreserving_exclusionStreamShift`,
  `PaperLib.ProbabilityTheory.indepFun_exclusionStreamTrunc_exclusionStreamShift`,
  `PaperLib.ProbabilityTheory.measurePreserving_exclusionShiftClock`, and
  `PaperLib.ProbabilityTheory.indepFun_exclusionTruncClock_exclusionShiftClock`: stationarity and
  past-future independence of time shift and past truncation.
* `PaperLib.ProbabilityTheory.hasExclusionRing_exclusionTruncClock_iff` and
  `PaperLib.ProbabilityTheory.hasExclusionRing_exclusionShiftClock_iff`: ring-set characterizations
  under past truncation and time shift.
* `PaperLib.ProbabilityTheory.lintegral_tsum_exclusionStreamArrival`: one-dimensional Poisson
  intensity (Campbell) identity for scaled arrival times.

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

/-! ### Part 1: Canonical Bond-Clock Space, Measure, and Arrival Times -/

section ClockSpace

/-- Coordinate evaluation `k ↦ w k` on a unit-rate `ℝ≥0`-valued inter-arrival stream. -/
abbrev exclusionStreamCoord (k : ℕ) (w : ℕ → ℝ≥0) : ℝ≥0 := w k

/-- Unit-rate Poisson inter-arrival stream measure on `ℕ → ℝ≥0`. -/
def exclusionStreamMeasure : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1

/-- Definitional expansion of `exclusionStreamMeasure`. -/
theorem exclusionStreamMeasure_def :
    exclusionStreamMeasure = Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1 := by rfl

instance instIsProbabilityMeasureExclusionStreamMeasure :
    IsProbabilityMeasure exclusionStreamMeasure := by
  have := isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [exclusionStreamMeasure_def]; infer_instance

/-- The coordinates of `exclusionStreamMeasure` are mutually independent. -/
theorem iIndepFun_exclusionStreamCoord : iIndepFun exclusionStreamCoord exclusionStreamMeasure := by
  have := isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [exclusionStreamMeasure_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id

/-- Each coordinate under `exclusionStreamMeasure` has the unit-rate exponential law. -/
theorem hasLaw_exclusionStreamCoord_expMeasure (k : ℕ) :
    HasLaw (fun w ↦ (exclusionStreamCoord k w : ℝ)) (expMeasure (1 : ℝ≥0))
      exclusionStreamMeasure := by
  have := isProbabilityMeasure_nnrealExpMeasure one_pos
  refine ⟨(measurable_pi_apply k).coe_nnreal_real.aemeasurable, ?_⟩
  change exclusionStreamMeasure.map (((↑) : ℝ≥0 → ℝ) ∘ fun w ↦ w k) = expMeasure 1
  rw [← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
    exclusionStreamMeasure_def, Measure.infinitePi_map_eval, nnrealExpMeasure_map_coe]

/-- Almost every stream has strictly positive inter-arrivals. -/
theorem ae_pos_exclusionStreamMeasure : ∀ᵐ w ∂exclusionStreamMeasure, ∀ k : ℕ, 0 < w k :=
  ae_all_iff.mpr fun k ↦
    (ae_pos_of_hasLaw_expMeasure (hasLaw_exclusionStreamCoord_expMeasure k)).mono
      fun _ hw ↦ by exact_mod_cast hw

/-- Almost every stream is non-explosive: its arrival times diverge to `+∞`. -/
theorem ae_tendsto_arrival_exclusionStreamMeasure : ∀ᵐ w ∂exclusionStreamMeasure,
    Tendsto (fun n ↦ arrival exclusionStreamCoord n w) atTop atTop :=
  ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_exclusionStreamCoord
    hasLaw_exclusionStreamCoord_expMeasure

/-- The `n`-th arrival time of a unit-rate stream scaled to rate `r` (or `-1` if `r ≤ 0`). -/
def exclusionStreamArrival (r : ℝ) (n : ℕ) (w : ℕ → ℝ≥0) : ℝ :=
  if 0 < r then (arrival exclusionStreamCoord (n + 1) w : ℝ) / r else -1

/-- Definitional expansion of `exclusionStreamArrival`. -/
theorem exclusionStreamArrival_def (r : ℝ) (n : ℕ) (w : ℕ → ℝ≥0) : exclusionStreamArrival r n w =
    if 0 < r then (arrival exclusionStreamCoord (n + 1) w : ℝ) / r else -1 := by rfl

/-- `exclusionStreamArrival r n` is measurable. -/
@[fun_prop]
theorem measurable_exclusionStreamArrival (r : ℝ) (n : ℕ) :
    Measurable (exclusionStreamArrival r n) := by
  by_cases hr : 0 < r
  · rw [show exclusionStreamArrival r n = fun w ↦ (arrival exclusionStreamCoord (n + 1) w : ℝ) / r
      from funext fun _ ↦ by simp [exclusionStreamArrival_def, hr]]
    exact ((measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1)).coe_nnreal_real).div_const r
  · rw [show exclusionStreamArrival r n = fun _ ↦ (-1 : ℝ) from
      funext fun _ ↦ by simp [exclusionStreamArrival_def, hr]]; exact measurable_const

/-- For `r > 0`, every single arrival time hits any fixed point `t` with probability zero. -/
theorem exclusionStreamMeasure_arrival_eq_zero {r : ℝ} (hr : 0 < r) (n : ℕ) (t : ℝ) :
    exclusionStreamMeasure {w | exclusionStreamArrival r n w = t} = 0 := by
  have hlaw := hasLaw_arrival_gammaMeasure iIndepFun_exclusionStreamCoord
    hasLaw_exclusionStreamCoord_expMeasure (Nat.succ_ne_zero n)
  rw [show {w : ℕ → ℝ≥0 | exclusionStreamArrival r n w = t} =
      (fun w ↦ (arrival exclusionStreamCoord (n + 1) w : ℝ)) ⁻¹' {r * t} by
        ext; simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff,
          exclusionStreamArrival_def, hr, ↓reduceIte, div_eq_iff hr.ne', mul_comm],
    ← Measure.map_apply (measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1)).coe_nnreal_real
      (measurableSet_singleton _), hlaw.map_eq, measure_singleton]

/-- Canonical sample space of independent unit-rate exponential streams indexed by `S × S`. -/
abbrev ExclusionClockSample (S : Type*) := (S × S) → (ℕ → ℝ≥0)

/-- Product probability measure assigning an independent unit-rate stream to each bond `p`. -/
def exclusionClockMeasure (S : Type*) : Measure (ExclusionClockSample S) :=
  Measure.infinitePi fun _ : S × S ↦ exclusionStreamMeasure

/-- Definitional expansion of `exclusionClockMeasure`. -/
theorem exclusionClockMeasure_def (S : Type*) :
    exclusionClockMeasure S = Measure.infinitePi fun _ : S × S ↦ exclusionStreamMeasure := by rfl

instance instIsProbabilityMeasureExclusionClockMeasure (S : Type*) :
    IsProbabilityMeasure (exclusionClockMeasure S) := by
  rw [exclusionClockMeasure_def]; infer_instance

private lemma map_eval_clock (p : S × S) :
    (exclusionClockMeasure S).map (fun ω : ExclusionClockSample S ↦ ω p) =
      exclusionStreamMeasure := by rw [exclusionClockMeasure_def, Measure.infinitePi_map_eval]

/-- The `n`-th ring time of ordered bond `p : S × S` scaled to rate `c p.1 p.2 / 2`. -/
def exclusionArrival (c : S → S → ℝ) (p : S × S) (n : ℕ) (ω : ExclusionClockSample S) : ℝ :=
  exclusionStreamArrival (c p.1 p.2 / 2) n (ω p)

/-- Definitional expansion of `exclusionArrival`. -/
theorem exclusionArrival_def (c : S → S → ℝ) (p : S × S) (n : ℕ) (ω : ExclusionClockSample S) :
    exclusionArrival c p n ω = exclusionStreamArrival (c p.1 p.2 / 2) n (ω p) := by rfl

/-- `exclusionArrival c p n` is measurable on `ExclusionClockSample S`. -/
@[fun_prop]
theorem measurable_exclusionArrival (c : S → S → ℝ) (p : S × S) (n : ℕ) :
    Measurable (exclusionArrival c p n) :=
  (measurable_exclusionStreamArrival (c p.1 p.2 / 2) n).comp (measurable_pi_apply p)

/-- When `c p.1 p.2 ≤ 0`, `exclusionArrival c p n ω` defaults to `-1`. -/
theorem exclusionArrival_of_nonpos {c : S → S → ℝ} {p : S × S} (hc : c p.1 p.2 ≤ 0) (n : ℕ)
    (ω : ExclusionClockSample S) : exclusionArrival c p n ω = -1 := by
  simp [exclusionArrival_def, exclusionStreamArrival_def, show ¬ 0 < c p.1 p.2 / 2 by linarith]

/-- Arrival times on a positive-rate bond with positive inter-arrivals are strictly increasing. -/
theorem strictMono_exclusionArrival {c : S → S → ℝ} {p : S × S} (hc : 0 < c p.1 p.2)
    {ω : ExclusionClockSample S} (hpos : ∀ k, 0 < ω p k) :
    StrictMono (fun n ↦ exclusionArrival c p n ω) := strictMono_nat_of_lt_succ fun n ↦ by
  simp only [exclusionArrival_def, exclusionStreamArrival_def, half_pos hc, ↓reduceIte]
  refine div_lt_div_of_pos_right ?_ (half_pos hc)
  rw [arrival_succ (n := n + 1), NNReal.coe_add]
  have h0 : (0 : ℝ) < (ω p (n + 1) : ℝ) := by exact_mod_cast hpos (n + 1)
  linarith

/-- Every arrival time on a positive-rate bond with positive inter-arrivals is strictly positive. -/
theorem exclusionArrival_pos {c : S → S → ℝ} {p : S × S} (hc : 0 < c p.1 p.2)
    {ω : ExclusionClockSample S} (hpos : ∀ k, 0 < ω p k) (n : ℕ) :
    0 < exclusionArrival c p n ω := by
  simp only [exclusionArrival_def, exclusionStreamArrival_def, half_pos hc, ↓reduceIte]
  refine div_pos ?_ (half_pos hc)
  exact_mod_cast (by simpa [arrival_succ, arrival_zero] using hpos 0 :
    (0 : ℝ≥0) < arrival exclusionStreamCoord 1 (ω p)).trans_le
    (monotone_arrival exclusionStreamCoord (ω p) (Nat.succ_le_succ (Nat.zero_le n)))

/-- Bond `p` rings at time `t` under rate `c` and clock sample `ω`. -/
def HasExclusionRing (c : S → S → ℝ) (p : S × S) (t : ℝ) (ω : ExclusionClockSample S) : Prop :=
  0 < c p.1 p.2 ∧ ∃ n : ℕ, exclusionArrival c p n ω = t

/-- Characterization of `HasExclusionRing`. -/
@[grind =]
theorem hasExclusionRing_iff (c : S → S → ℝ) (p : S × S) (t : ℝ)
    (ω : ExclusionClockSample S) :
    HasExclusionRing c p t ω ↔ 0 < c p.1 p.2 ∧ ∃ n : ℕ, exclusionArrival c p n ω = t := by rfl

/-- The endpoint of bond `p` opposite to site `x`. -/
def bondOtherSite [DecidableEq S] (p : S × S) (x : S) : S := if p.1 = x then p.2 else p.1

/-- Definitional expansion of `bondOtherSite`. -/
theorem bondOtherSite_def [DecidableEq S] (p : S × S) (x : S) :
    bondOtherSite p x = if p.1 = x then p.2 else p.1 := by rfl

/-- The opposite endpoint of `(x, y)` at `x` is `y`. -/
@[simp, grind =]
theorem bondOtherSite_fst [DecidableEq S] (x y : S) :
    bondOtherSite (x, y) x = y := by simp [bondOtherSite_def]

/-- The opposite endpoint of `(x, y)` at `y` is `x` when `x ≠ y`. -/
theorem bondOtherSite_snd [DecidableEq S] {x y : S} (h : x ≠ y) :
    bondOtherSite (x, y) y = x := by simp [bondOtherSite_def, h]

/-- Bond `p` is incident to site `x`. -/
def IsIncidentTo (p : S × S) (x : S) : Prop := p.1 = x ∨ p.2 = x

/-- Characterization of `IsIncidentTo`. -/
@[simp, grind =]
theorem isIncidentTo_iff (p : S × S) (x : S) :
    IsIncidentTo p x ↔ p.1 = x ∨ p.2 = x := by rfl

end ClockSpace

/-! ### Part 2: Time Shift, Past Truncation, and Past-Future Independence -/

section ClockSymmetries

/-- Single-stream exponential restart after unit-rate time `t : ℝ≥0`. -/
def exclusionStreamShift (t : ℝ≥0) (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  renewalRestart exclusionStreamCoord t n w

/-- Definitional expansion of `exclusionStreamShift`. -/
theorem exclusionStreamShift_def (t : ℝ≥0) (w : ℕ → ℝ≥0) (n : ℕ) :
    exclusionStreamShift t w n = renewalRestart exclusionStreamCoord t n w := by rfl

/-- Single-stream past truncation retaining arrivals in `[0, t]`. -/
def exclusionStreamTrunc (t : ℝ≥0) (w : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  if n < renewalCountNat exclusionStreamCoord t w then w n else t + 1

/-- Definitional expansion of `exclusionStreamTrunc`. -/
theorem exclusionStreamTrunc_def (t : ℝ≥0) (w : ℕ → ℝ≥0) (n : ℕ) : exclusionStreamTrunc t w n =
    if n < renewalCountNat exclusionStreamCoord t w then w n else t + 1 := by rfl

/-- `exclusionStreamShift t` is measurable. -/
@[fun_prop]
theorem measurable_exclusionStreamShift (t : ℝ≥0) : Measurable (exclusionStreamShift t) :=
  measurable_pi_iff.mpr fun n ↦ measurable_renewalRestart (fun k ↦ measurable_pi_apply k) t n

/-- `exclusionStreamTrunc t` is measurable. -/
@[fun_prop]
theorem measurable_exclusionStreamTrunc (t : ℝ≥0) : Measurable (exclusionStreamTrunc t) :=
  measurable_pi_iff.mpr fun n ↦ Measurable.ite (measurableSet_lt measurable_const
    (measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t))
    (measurable_pi_apply n) measurable_const

/-- `exclusionStreamShift t` preserves `exclusionStreamMeasure`. -/
theorem measurePreserving_exclusionStreamShift (t : ℝ≥0) :
    MeasurePreserving (exclusionStreamShift t) exclusionStreamMeasure exclusionStreamMeasure where
  measurable := measurable_exclusionStreamShift t
  map_eq := by
    have hid := identDistrib_renewalRestart_of_expMeasure (fun k ↦ measurable_pi_apply k)
      iIndepFun_exclusionStreamCoord hasLaw_exclusionStreamCoord_expMeasure t
    rw [show exclusionStreamShift t = fun ω n ↦ renewalRestart exclusionStreamCoord t n ω from
        funext fun w ↦ funext fun n ↦ exclusionStreamShift_def t w n,
      hid.map_eq, show (fun (ω : ℕ → ℝ≥0) n ↦ exclusionStreamCoord n ω) = id from rfl,
      Measure.map_id]

/-- Single-stream past-future independence of `exclusionStreamTrunc t` and
`exclusionStreamShift t`. -/
theorem indepFun_exclusionStreamTrunc_exclusionStreamShift (t : ℝ≥0) :
    IndepFun (exclusionStreamTrunc t) (exclusionStreamShift t) exclusionStreamMeasure := by
  let join : ℝ × (ℕ → ℝ≥0) → (ℕ → ℝ≥0) := fun p n ↦
    match n with | 0 => Real.toNNReal p.1 | n + 1 => p.2 n
  have hjoin : Measurable join := measurable_pi_iff.mpr fun n ↦ by
    cases n <;>
      [exact measurable_fst.real_toNNReal; exact (measurable_pi_apply _).comp measurable_snd]
  let Y (w : ℕ → ℝ≥0) : ℝ × (ℕ → ℝ≥0) :=
    ((renewalExcess exclusionStreamCoord t w : ℝ), renewalUnusedTail exclusionStreamCoord t w)
  have hY : Measurable Y :=
    (measurable_renewalExcess (fun k ↦ measurable_pi_apply k) t).coe_nnreal_real.prodMk
      (measurable_renewalUnusedTail (fun k ↦ measurable_pi_apply k) t)
  have hshift_eq : exclusionStreamShift t = join ∘ Y := funext fun w ↦ funext fun n ↦ by
    cases n <;> simp [exclusionStreamShift_def, join, Y, renewalRestart_zero, renewalRestart_succ,
      renewalUnusedTail_apply, Real.toNNReal_coe, Nat.add_right_comm]
  let L : Measure (ℝ × (ℕ → ℝ≥0)) := (expMeasure (1 : ℝ≥0)).prod
    (Measure.infinitePi fun _ : ℕ ↦ exclusionStreamMeasure.map (exclusionStreamCoord 0))
  have hfactor : ∀ {A B : Set (ℕ → ℝ≥0)}, MeasurableSet A → MeasurableSet B →
      exclusionStreamMeasure (exclusionStreamTrunc t ⁻¹' A ∩ exclusionStreamShift t ⁻¹' B) =
        exclusionStreamMeasure (exclusionStreamTrunc t ⁻¹' A) * L (join ⁻¹' B) :=
    fun {A B} hA hB ↦ by
    let S_n (n : ℕ) :=
      exclusionStreamTrunc t ⁻¹' A ∩ {w | renewalCountNat exclusionStreamCoord t w = n}
    have hSn_m : ∀ n, MeasurableSet (S_n n) := fun n ↦ (measurable_exclusionStreamTrunc t hA).inter
      (measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t (measurableSet_singleton n))
    rw [show exclusionStreamTrunc t ⁻¹' A ∩ exclusionStreamShift t ⁻¹' B =
          ⋃ n : ℕ, (Y ⁻¹' (join ⁻¹' B) ∩ S_n n) by
        ext; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred,
          hshift_eq, Function.comp_apply, S_n]
        exact ⟨fun ⟨ha, hb⟩ ↦ ⟨_, hb, ha, rfl⟩, fun ⟨_, hb, ha, _⟩ ↦ ⟨ha, hb⟩⟩,
      measure_iUnion (f := fun n ↦ Y ⁻¹' (join ⁻¹' B) ∩ S_n n)
        (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.2.symm.trans hj.2.2))
        (fun n ↦ (hY (hjoin hB)).inter (hSn_m n))]
    have hterm : ∀ n : ℕ, exclusionStreamMeasure (Y ⁻¹' (join ⁻¹' B) ∩ S_n n) =
        exclusionStreamMeasure (S_n n) * L (join ⁻¹' B) := fun n ↦ by
      let pad (v : Fin n → ℝ≥0) (k : ℕ) : ℝ≥0 := if hk : k < n then v ⟨k, hk⟩ else t + 1
      have hpad : Measurable pad := measurable_pi_iff.mpr fun k ↦ by
        by_cases hk : k < n <;> simp only [pad, hk, ↓reduceDIte]
        · exact measurable_pi_apply (⟨k, hk⟩ : Fin n)
        · exact measurable_const
      have hslice : S_n n = {w | (fun i : Fin n ↦ exclusionStreamCoord i w) ∈ pad ⁻¹' A ∧
          renewalCountNat exclusionStreamCoord t w = n} := by
        ext w; simp only [S_n, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred]
        refine and_congr_left fun hn ↦ ?_
        rw [show exclusionStreamTrunc t w = pad (fun i : Fin n ↦ exclusionStreamCoord i w) from
          funext fun k ↦ by by_cases hk : k < n <;> simp [exclusionStreamTrunc_def, pad, hn, hk]]
      have h1 := congrArg (fun ν : Measure (ℝ × (ℕ → ℝ≥0)) ↦ ν (join ⁻¹' B))
        (map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
          (fun k ↦ measurable_pi_apply k) iIndepFun_exclusionStreamCoord
          hasLaw_exclusionStreamCoord_expMeasure n (hpad hA) t)
      change (exclusionStreamMeasure.restrict _).map Y (join ⁻¹' B) =
        (exclusionStreamMeasure _ • L) (join ⁻¹' B) at h1
      rwa [Measure.map_apply hY (hjoin hB), Measure.restrict_apply (hY (hjoin hB)),
        ← hslice, smul_apply, smul_eq_mul] at h1
    simp_rw [hterm, ENNReal.tsum_mul_right]
    rw [← measure_iUnion (f := S_n)
        (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)) hSn_m,
      show ⋃ n, S_n n = exclusionStreamTrunc t ⁻¹' A by
        ext; simp only [S_n, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred]
        exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨_, ha, rfl⟩⟩]
  exact indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B hA hB ↦ by
    rw [hfactor hA hB, show L (join ⁻¹' B) =
      exclusionStreamMeasure (exclusionStreamShift t ⁻¹' B) by
      simpa using (hfactor MeasurableSet.univ hB).symm]

/-- Coordinatewise time shift advancing every bond clock by `t : ℝ≥0`. -/
def exclusionShiftClock (c : S → S → ℝ) (t : ℝ≥0) (ω : ExclusionClockSample S) :
    ExclusionClockSample S :=
  fun p ↦ exclusionStreamShift (Real.toNNReal (c p.1 p.2 / 2) * t) (ω p)

/-- Evaluation of `exclusionShiftClock` at a bond `p`. -/
@[grind =]
theorem exclusionShiftClock_apply (c : S → S → ℝ) (t : ℝ≥0) (ω : ExclusionClockSample S)
    (p : S × S) : exclusionShiftClock c t ω p =
      exclusionStreamShift (Real.toNNReal (c p.1 p.2 / 2) * t) (ω p) := by rfl

/-- Coordinatewise past truncation retaining only bond rings in `[0, t]`. -/
def exclusionTruncClock (c : S → S → ℝ) (t : ℝ≥0) (ω : ExclusionClockSample S) :
    ExclusionClockSample S :=
  fun p ↦ exclusionStreamTrunc (Real.toNNReal (c p.1 p.2 / 2) * t) (ω p)

/-- Evaluation of `exclusionTruncClock` at a bond `p`. -/
@[grind =]
theorem exclusionTruncClock_apply (c : S → S → ℝ) (t : ℝ≥0) (ω : ExclusionClockSample S)
    (p : S × S) : exclusionTruncClock c t ω p =
      exclusionStreamTrunc (Real.toNNReal (c p.1 p.2 / 2) * t) (ω p) := by rfl

/-- `exclusionShiftClock c t` is measurable. -/
@[fun_prop]
theorem measurable_exclusionShiftClock (c : S → S → ℝ) (t : ℝ≥0) :
    Measurable (exclusionShiftClock c t) :=
  measurable_pi_iff.mpr fun p ↦ (measurable_exclusionStreamShift _).comp (measurable_pi_apply p)

/-- `exclusionTruncClock c t` is measurable. -/
@[fun_prop]
theorem measurable_exclusionTruncClock (c : S → S → ℝ) (t : ℝ≥0) :
    Measurable (exclusionTruncClock c t) :=
  measurable_pi_iff.mpr fun p ↦ (measurable_exclusionStreamTrunc _).comp (measurable_pi_apply p)

/-- `exclusionShiftClock c t` preserves `exclusionClockMeasure S`. -/
theorem measurePreserving_exclusionShiftClock (c : S → S → ℝ) (t : ℝ≥0) :
    MeasurePreserving (exclusionShiftClock c t)
      (exclusionClockMeasure S) (exclusionClockMeasure S) where
  measurable := measurable_exclusionShiftClock c t
  map_eq := by
    rw [exclusionClockMeasure_def, show exclusionShiftClock c t = fun ω p ↦
        exclusionStreamShift (Real.toNNReal (c p.1 p.2 / 2) * t) (ω p) from rfl,
      Measure.infinitePi_map_pi _ fun _ ↦ measurable_exclusionStreamShift _]
    exact congrArg Measure.infinitePi <| funext fun p ↦
      (measurePreserving_exclusionStreamShift _).map_eq

private lemma iIndepFun_bool_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → α} (h : IndepFun f g μ) :
    iIndepFun (fun (b : Bool) ω ↦ if b then f ω else g ω) μ :=
  iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s A hA ↦ by
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · rw [show s = {true, false} by ext b; cases b <;> simp [ht, hf],
        show (⋂ i ∈ ({true, false} : Finset Bool), (fun ω ↦ if i then f ω else g ω) ⁻¹' A i) =
            f ⁻¹' A true ∩ g ⁻¹' A false by ext; simp [and_comm],
        Finset.prod_pair (by decide : (true : Bool) ≠ false)]
      simpa using (indepFun_iff_measure_inter_preimage_eq_mul.mp h) (A true) (A false)
        (hA true ht) (hA false hf)
    · rw [show s = {true} by ext b; cases b <;> simp [ht, hf]]; simp
    · rw [show s = {false} by ext b; cases b <;> simp [ht, hf]]; simp
    · rw [show s = ∅ by ext b; cases b <;> simp [ht, hf]]; simp

/-- Past-future independence of `exclusionTruncClock c t` and `exclusionShiftClock c t`. -/
theorem indepFun_exclusionTruncClock_exclusionShiftClock (c : S → S → ℝ) (t : ℝ≥0) :
    IndepFun (exclusionTruncClock c t) (exclusionShiftClock c t) (exclusionClockMeasure S) := by
  let X (p : S × S) (b : Bool) (w : ℕ → ℝ≥0) : ℕ → ℝ≥0 :=
    if b then exclusionStreamTrunc (Real.toNNReal (c p.1 p.2 / 2) * t) w
    else exclusionStreamShift (Real.toNNReal (c p.1 p.2 / 2) * t) w
  have hXm : ∀ p b, Measurable fun ω : ExclusionClockSample S ↦ X p b (ω p) := fun p b ↦ by
    cases b <;> [exact (measurable_exclusionStreamShift _).comp (measurable_pi_apply p);
      exact (measurable_exclusionStreamTrunc _).comp (measurable_pi_apply p)]
  have h1 : iIndepFun (fun p (ω : ExclusionClockSample S) ↦ fun b ↦ X p b (ω p))
      (exclusionClockMeasure S) := by
    rw [exclusionClockMeasure_def]
    exact iIndepFun_infinitePi (X := fun p w b ↦ X p b w) fun p ↦ measurable_pi_iff.mpr fun b ↦ by
      cases b <;> [exact measurable_exclusionStreamShift _; exact measurable_exclusionStreamTrunc _]
  have h2 : ∀ p, iIndepFun (fun b (ω : ExclusionClockSample S) ↦ X p b (ω p))
      (exclusionClockMeasure S) := fun p ↦ iIndepFun_bool_of_indepFun
    (indepFun_iff_measure_inter_preimage_eq_mul.mpr fun A B hA hB ↦ by
      have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp
        (indepFun_exclusionStreamTrunc_exclusionStreamShift
          (Real.toNNReal (c p.1 p.2 / 2) * t))) A B hA hB
      rwa [← map_eval_clock p, Measure.map_apply (measurable_pi_apply p)
          ((measurable_exclusionStreamTrunc _ hA).inter (measurable_exclusionStreamShift _ hB)),
        Measure.map_apply (measurable_pi_apply p) (measurable_exclusionStreamTrunc _ hA),
        Measure.map_apply (measurable_pi_apply p) (measurable_exclusionStreamShift _ hB)] at h)
  have hsum : iIndepFun (Sum.elim (fun p (ω : ExclusionClockSample S) ↦ X p true (ω p))
      (fun p (ω : ExclusionClockSample S) ↦ X p false (ω p))) (exclusionClockMeasure S) := by
    convert (iIndepFun_uncurry' hXm h1 h2).precomp (g := Sum.elim (·, true) (·, false))
      (fun a b hab ↦ by cases a <;> cases b <;> simp_all)
    rename_i s _; cases s <;> rfl
  exact hsum.indepFun_fun_sumElim (fun p ↦ hXm p true) (fun p ↦ hXm p false)

private lemma mem_range_arrival_trunc_iff {w : ℕ → ℝ≥0}
    (hw : Tendsto (fun n ↦ arrival exclusionStreamCoord n w) atTop atTop) {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) {τ : ℝ} (hτ : τ ≤ (t : ℝ)) :
    (∃ n : ℕ, exclusionStreamArrival r n (exclusionStreamTrunc (Real.toNNReal r * t) w) = τ) ↔
      ∃ n : ℕ, exclusionStreamArrival r n w = τ := by
  set rt : ℝ≥0 := Real.toNNReal r * t
  have hrt : (rt : ℝ) = r * (t : ℝ) := by simp [rt, Real.coe_toNNReal r hr.le]
  have hle_eq : ∀ k ≤ renewalCountNat exclusionStreamCoord rt w,
      arrival exclusionStreamCoord k (exclusionStreamTrunc rt w) =
        arrival exclusionStreamCoord k w := fun k hk ↦ by
    simpa only [arrival_def] using Finset.sum_congr rfl fun j hj ↦ by
      simp [exclusionStreamTrunc_def, (Finset.mem_range.mp hj).trans_le hk]
  constructor <;> rintro ⟨n, hn⟩ <;> by_cases hlt : n < renewalCountNat exclusionStreamCoord rt w
  · exact ⟨n, by simpa [exclusionStreamArrival_def, hr, hle_eq _ (Nat.succ_le_of_lt hlt)] using hn⟩
  · have hgt : rt < arrival exclusionStreamCoord (n + 1) (exclusionStreamTrunc rt w) := by
      rw [arrival_succ, show exclusionStreamCoord n (exclusionStreamTrunc rt w) = rt + 1 by
        simp [exclusionStreamCoord, exclusionStreamTrunc_def, hlt]]
      exact lt_of_lt_of_le (lt_add_one rt) le_add_self
    simp only [exclusionStreamArrival_def, hr, ↓reduceIte] at hn
    have hgt' : r * (t : ℝ) < (arrival exclusionStreamCoord (n + 1)
        (exclusionStreamTrunc rt w) : ℝ) := hrt ▸ (by exact_mod_cast hgt)
    have := (div_eq_iff hr.ne').mp hn; nlinarith
  · exact ⟨n, by simpa [exclusionStreamArrival_def, hr, hle_eq _ (Nat.succ_le_of_lt hlt)] using hn⟩
  · have hgt : (rt : ℝ) < (arrival exclusionStreamCoord (n + 1) w : ℝ) := by
      exact_mod_cast lt_of_not_ge fun h ↦
        hlt (Nat.lt_of_succ_le ((le_renewalCountNat_iff hw).mpr h))
    simp only [exclusionStreamArrival_def, hr, ↓reduceIte] at hn
    rw [hrt] at hgt; have := (div_eq_iff hr.ne').mp hn; nlinarith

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

/-- Ring-set characterization for `exclusionTruncClock` at times `τ ≤ t`. -/
theorem hasExclusionRing_exclusionTruncClock_iff {c : S → S → ℝ} {p : S × S} {t : ℝ≥0}
    {ω : ExclusionClockSample S}
    (hω : Tendsto (fun n ↦ arrival exclusionStreamCoord n (ω p)) atTop atTop)
    {τ : ℝ} (hτ : τ ≤ (t : ℝ)) :
    HasExclusionRing c p τ (exclusionTruncClock c t ω) ↔ HasExclusionRing c p τ ω := by
  simp only [hasExclusionRing_iff, exclusionArrival_def, exclusionTruncClock_apply]
  exact and_congr_right fun hc ↦ mem_range_arrival_trunc_iff hω (half_pos hc) t hτ

/-- Ring-set characterization for `exclusionShiftClock` at nonnegative times `τ ≥ 0`. -/
theorem hasExclusionRing_exclusionShiftClock_iff {c : S → S → ℝ} {p : S × S} {t : ℝ≥0}
    {ω : ExclusionClockSample S}
    (hω : Tendsto (fun n ↦ arrival exclusionStreamCoord n (ω p)) atTop atTop)
    (hno : ∀ n : ℕ, exclusionArrival c p n ω ≠ (t : ℝ)) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasExclusionRing c p τ (exclusionShiftClock c t ω) ↔ HasExclusionRing c p ((t : ℝ) + τ) ω := by
  simp only [hasExclusionRing_iff, exclusionArrival_def, exclusionShiftClock_apply] at hno ⊢
  exact and_congr_right fun hc ↦ mem_range_arrival_shift_iff hω (half_pos hc) t
    (hτ.lt_or_eq.imp id fun h0 ↦ ⟨h0.symm, hno⟩)

end ClockSymmetries

/-! ### Part 3: 1D Poisson Intensity (Campbell) Identity -/

section PoissonIntensity

/-- 1D Poisson intensity (Campbell) identity for `exclusionStreamMeasure`. -/
theorem lintegral_tsum_exclusionStreamArrival {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∑' n : ℕ, ∫⁻ w, g (exclusionStreamArrival r n w) ∂exclusionStreamMeasure =
      ENNReal.ofReal r * ∫⁻ t in Set.Ioi (0 : ℝ), g t := by
  have hdiv : Measurable fun x : ℝ ↦ x / r := measurable_id.div_const r
  have hgdiv : Measurable fun x : ℝ ↦ g (x / r) := hg.comp hdiv
  have hterm : ∀ n : ℕ, ∫⁻ w, g (exclusionStreamArrival r n w) ∂exclusionStreamMeasure =
      ∫⁻ x in Set.Ioi (0 : ℝ), gammaPDF ((n + 1 : ℕ) : ℝ) 1 x * g (x / r) := fun n ↦ by
    have hlaw := hasLaw_arrival_gammaMeasure iIndepFun_exclusionStreamCoord
      hasLaw_exclusionStreamCoord_expMeasure (Nat.succ_ne_zero n)
    simp_rw [show ∀ w, g (exclusionStreamArrival r n w) =
      g ((arrival exclusionStreamCoord (n + 1) w : ℝ) / r) from
        fun _ ↦ by simp [exclusionStreamArrival_def, hr]]
    rw [← lintegral_map hgdiv
        (measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1)).coe_nnreal_real,
      show exclusionStreamMeasure.map (fun w ↦ (arrival exclusionStreamCoord (n + 1) w : ℝ)) =
        gammaMeasure ((n + 1 : ℕ) : ℝ) 1 by simpa using hlaw.map_eq,
      gammaMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _) hgdiv]; rfl
  have hsum : ∀ x ∈ Set.Ioi (0 : ℝ),
      (∑' n : ℕ, gammaPDF ((n + 1 : ℕ) : ℝ) 1 x * g (x / r)) = g (x / r) := fun x hx ↦ by
    rw [ENNReal.tsum_mul_right]
    simp_rw [show ∀ n : ℕ, gammaPDF ((n + 1 : ℕ) : ℝ) 1 x =
        ENNReal.ofReal (x ^ n / (n.factorial : ℝ) * Real.exp (-x)) from fun n ↦ by
      change ENNReal.ofReal (gammaPDFReal ((n + 1 : ℕ) : ℝ) 1 x) = _
      rw [gammaPDFReal_nat_eq (Nat.succ_le_succ (Nat.zero_le n)) (le_of_lt hx)]
      simp [one_pow, mul_comm, div_eq_mul_inv]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity [le_of_lt hx])
        ((NormedSpace.expSeries_div_summable x).mul_right (Real.exp (-x))), tsum_mul_right,
      show ∑' n : ℕ, x ^ n / (n.factorial : ℝ) = Real.exp x by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have hscale : (volume.restrict (Set.Ioi (0 : ℝ))).map (fun x : ℝ ↦ x / r) =
      ENNReal.ofReal r • volume.restrict (Set.Ioi (0 : ℝ)) := by
    ext A hA
    rw [Measure.map_apply hdiv hA, Measure.restrict_apply (hdiv hA), smul_apply, smul_eq_mul,
      Measure.restrict_apply hA,
      show (fun x : ℝ ↦ x / r) ⁻¹' A ∩ Set.Ioi 0 = (fun x : ℝ ↦ r⁻¹ * x) ⁻¹' (A ∩ Set.Ioi 0) by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, div_eq_inv_mul]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_pos (inv_pos.mpr hr) h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by nlinarith [inv_pos.mpr hr, mul_inv_cancel₀ hr.ne']⟩⟩,
      Real.volume_preimage_mul_left (inv_ne_zero hr.ne'), inv_inv, abs_of_pos hr]
  have hm_prod : ∀ n : ℕ, Measurable fun x : ℝ ↦ gammaPDF ((n + 1 : ℕ) : ℝ) 1 x * g (x / r) :=
    fun n ↦ (measurable_gammaPDF ((n + 1 : ℕ) : ℝ) 1).mul hgdiv
  simp_rw [hterm]
  rw [← lintegral_tsum fun n ↦ (hm_prod n).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi hsum, ← lintegral_map hg hdiv, hscale,
    lintegral_smul_measure]; rfl

end PoissonIntensity

end PaperLib.ProbabilityTheory

end
