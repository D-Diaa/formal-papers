module

public import PaperLib.Probability.Distributions.CompetingExponentials.Basic
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonGraphical
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Renewal.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Count
import TauCeti.Probability.Renewal.Excess.Basic

/-!
# Competing-Exponential Clock Stream Restart

This module develops head/tail stream decomposition, deterministic shift-at-first-arrival
identities, and the competing-exponential restart theorem for networks of independent unit-rate
Poisson clock streams:

1. **Head/tail decomposition and single-stream shifts**:
   dropping (`tailStream`) the initial inter-arrival coordinate of a real clock stream, measure
   preservation between `(expMeasure 1).prod poissonStreamMeasure` and `poissonStreamMeasure`,
   deterministic `shiftStream` identities before (`shiftStream_of_lt_zero`) and at
   (`shiftStream_eq_tailStream_of_zero`) the first arrival, and fiberwise measure preservation
   (`measurePreserving_prod_fiber`).
2. **Clock-network space and competing-exponential restart**:
   product probability space `(StreamNetworkSample E, streamNetworkMeasure E)` of independent
   unit-rate Poisson streams, rate-scaled first arrival `firstArrival`, joint network time shift
   `shiftNetwork`, the conditional joint restart law `hasLaw_cond_firstArrival_prod_shiftNetwork`,
   conditional stationarity `hasLaw_cond_shiftNetwork`, conditional independence
   `indepFun_cond_firstArrival_shiftNetwork`, and pathwise arrival-set correspondence
   `mem_range_streamArrival_shiftNetwork_iff`.

## Main definitions

* `PaperLib.ProbabilityTheory.prependStream`: head-prepending map on real clock streams.
* `PaperLib.ProbabilityTheory.tailStream`: head-dropping map on real clock streams.
* `PaperLib.ProbabilityTheory.StreamNetworkSample`,
  `PaperLib.ProbabilityTheory.streamNetworkMeasure`: canonical product space and measure of
  independent unit-rate Poisson clock streams.
* `PaperLib.ProbabilityTheory.firstArrival`: rate-scaled first arrival time on a clock network.
* `PaperLib.ProbabilityTheory.shiftNetwork`: coordinatewise rate-scaled time shift on a clock
  network.

## Main results

* `PaperLib.ProbabilityTheory.measurePreserving_prependStream`,
  `PaperLib.ProbabilityTheory.measurePreserving_splitHeadTail`: measure-preserving head/tail
  splitting and prepending on `poissonStreamMeasure`.
* `PaperLib.ProbabilityTheory.shiftStream_of_lt_zero`,
  `PaperLib.ProbabilityTheory.shiftStream_eq_tailStream_of_zero`,
  `PaperLib.ProbabilityTheory.measurePreserving_prod_fiber`: deterministic shift identities before
  and at the first arrival, and fiberwise product measure preservation.
* `PaperLib.ProbabilityTheory.hasLaw_eval_streamNetworkMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_streamNetworkMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_firstArrival`: coordinate laws, mutual independence, and
  exponential first-arrival law on the clock network.
* `PaperLib.ProbabilityTheory.hasLaw_cond_firstArrival_prod_shiftNetwork`,
  `PaperLib.ProbabilityTheory.hasLaw_cond_shiftNetwork`,
  `PaperLib.ProbabilityTheory.indepFun_cond_firstArrival_shiftNetwork`: competing-exponential
  restart theorem and conditional independence of the minimum and shifted network.
* `PaperLib.ProbabilityTheory.mem_range_streamArrival_shiftNetwork_iff`,
  `PaperLib.ProbabilityTheory.mem_range_streamArrival_shiftNetwork_self_iff`: pathwise
  arrival-set correspondence under `shiftStream`.

## References

* [J. F. C. Kingman, *Poisson Processes*][kingman_1992]
  (DOI: `10.1093/oso/9780198536932.001.0001`).
* [T. M. Liggett, *Interacting Particle Systems*][liggett_1985]
  (DOI: `10.1007/978-1-4613-8542-4`).
* [P. Brémaud, *Point Processes and Queues*][bremaud_1981]
  (DOI: `10.1007/978-1-4684-9477-8`).
* [E. Reich, *Waiting Times When Queues are in Tandem*][reich_1957]
  (DOI: `10.1214/aoms/1177706889`).
* [S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov
  process*][watanabe_1964] (DOI: `10.4099/jjm1924.34.0_53`).
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Single-Stream Head/Tail Decomposition & Deterministic Shift Identities -/

section SingleStream

/-- Prepend a real inter-arrival value `x` to the head of a real clock stream `w : ℕ → ℝ`. -/
def prependStream (x : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => w n

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.prependStream`. -/
theorem prependStream_def (x : ℝ) (w : ℕ → ℝ) :
    prependStream x w = fun n ↦ match n with
      | 0 => x
      | k + 1 => w k :=
  by rfl

/-- Zeroth coordinate of `prependStream x w`. -/
@[simp, grind =]
theorem prependStream_zero (x : ℝ) (w : ℕ → ℝ) : prependStream x w 0 = x :=
  by rfl

/-- Successor coordinate of `prependStream x w`. -/
@[simp, grind =]
theorem prependStream_succ (x : ℝ) (w : ℕ → ℝ) (n : ℕ) : prependStream x w (n + 1) = w n :=
  by rfl

/-- Joint measurability of `prependStream`. -/
@[fun_prop]
theorem measurable_prependStream : Measurable fun p : ℝ × (ℕ → ℝ) ↦ prependStream p.1 p.2 :=
  measurable_pi_iff.mpr fun k ↦ match k with
    | 0 => measurable_fst
    | k + 1 => (measurable_pi_apply k).comp measurable_snd

/-- Prepending an `expMeasure 1` head to a `poissonStreamMeasure` stream preserves
`poissonStreamMeasure`. -/
theorem measurePreserving_prependStream :
    MeasurePreserving (fun p : ℝ × (ℕ → ℝ) ↦ prependStream p.1 p.2)
      ((expMeasure 1).prod poissonStreamMeasure) poissonStreamMeasure where
  measurable := measurable_prependStream
  map_eq := by
    have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure one_pos
    rw [poissonStreamMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure 1) fun s t ht ↦ ?_
    classical
    let s' : Finset ℕ := s.preimage Nat.succ fun _ _ _ _ h ↦ Nat.succ.inj h
    have hpre : (fun p : ℝ × (ℕ → ℝ) ↦ prependStream p.1 p.2) ⁻¹' (s : Set ℕ).pi t =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ (s' : Set ℕ).pi (fun k ↦ t (k + 1)) := by
      ext ⟨a, w⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s']
      refine ⟨fun h ↦ ⟨by split_ifs with h0 <;> [exact h 0 h0; trivial],
        fun k hk ↦ h (Nat.succ k) (Finset.mem_preimage.mp hk)⟩, fun ⟨h0, hs'⟩ k hk ↦ ?_⟩
      cases k with
      | zero => simpa [prependStream_zero, hk] using h0
      | succ k => exact hs' k (Finset.mem_preimage.mpr hk)
    have hprod : ∏ i ∈ s', expMeasure 1 (t (i + 1)) = ∏ n ∈ s.erase 0, expMeasure 1 (t n) :=
      Finset.prod_bij (fun k _ ↦ Nat.succ k)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, Finset.mem_preimage.mp hk⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ by
          rcases Finset.mem_erase.mp hn with ⟨hn0, hns⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          exact ⟨k, Finset.mem_preimage.mpr hns, rfl⟩) (fun _ _ ↦ rfl)
    rw [Measure.map_apply measurable_prependStream
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
      hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht (k + 1), hprod]
    split_ifs with h0
    · exact Finset.mul_prod_erase s (fun n ↦ expMeasure 1 (t n)) h0
    · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- Drop the initial inter-arrival coordinate `w 0` of a real clock stream `w : ℕ → ℝ`. -/
def tailStream (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  w (n + 1)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.tailStream`. -/
theorem tailStream_def (w : ℕ → ℝ) : tailStream w = fun n ↦ w (n + 1) :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.tailStream`. -/
@[grind =]
theorem tailStream_apply (w : ℕ → ℝ) (n : ℕ) : tailStream w n = w (n + 1) :=
  by rfl

/-- Measurability of `tailStream`. -/
@[fun_prop]
theorem measurable_tailStream : Measurable tailStream :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

private def splitHeadTailEquiv : (ℕ → ℝ) ≃ᵐ ℝ × (ℕ → ℝ) where
  toEquiv :=
    { toFun := fun w ↦ (w 0, tailStream w)
      invFun := fun p ↦ prependStream p.1 p.2
      left_inv := fun w ↦ by
        funext n
        cases n with
        | zero => rfl
        | succ n => rfl
      right_inv := fun ⟨x, w⟩ ↦ by
        ext n
        · rfl
        · rfl }
  measurable_toFun := (measurable_pi_apply 0).prodMk measurable_tailStream
  measurable_invFun := measurable_prependStream

/-- Splitting a `poissonStreamMeasure` stream into its initial coordinate and tail stream
preserves measure into `(expMeasure 1).prod poissonStreamMeasure`. -/
theorem measurePreserving_splitHeadTail :
    MeasurePreserving (fun w : ℕ → ℝ ↦ (w 0, tailStream w))
      poissonStreamMeasure ((expMeasure 1).prod poissonStreamMeasure) :=
  MeasurePreserving.symm splitHeadTailEquiv.symm measurePreserving_prependStream

private lemma streamNNReal_apply (k : ℕ) (w : ℕ → ℝ) :
    streamNNReal k w = Real.toNNReal (w k) :=
  rfl

private lemma shiftStream_zero_eq (t : ℝ≥0) (w : ℕ → ℝ) :
    shiftStream t w 0 = (renewalExcess streamNNReal t w : ℝ) := by
  change (renewalRestart streamNNReal t 0 w : ℝ) = _
  rw [renewalRestart_zero]

private lemma shiftStream_succ_eq (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) :
    shiftStream t w (n + 1) = (renewalRestart streamNNReal t (n + 1) w : ℝ) :=
  rfl

private lemma renewalCountNat_streamNNReal_eq_zero_of_lt {w : ℕ → ℝ} {u : ℝ≥0}
    (hu : (u : ℝ) < w 0) :
    renewalCountNat streamNNReal u w = 0 := by
  by_cases hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop
  · refine (renewalCountNat_eq_iff hw).mpr ⟨by simp, ?_⟩
    have h1 : arrival streamNNReal 1 w = Real.toNNReal (w 0) := by
      simp [arrival_def, streamNNReal_apply]
    rw [h1]
    exact Real.lt_toNNReal_iff_coe_lt.mpr hu
  · exact renewalCountNat_eq_zero_of_not_tendsto streamNNReal hw u

/-- Deterministic identity for `shiftStream u w` when `0 ≤ (u : ℝ) < w 0` and all coordinates
of `w` are positive: the first coordinate becomes `w 0 - (u : ℝ)` and the tail is `tailStream w`. -/
theorem shiftStream_of_lt_zero {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k) {u : ℝ≥0}
    (hu : (u : ℝ) < w 0) :
    shiftStream u w = prependStream (w 0 - (u : ℝ)) (tailStream w) := by
  have hcnt : renewalCountNat streamNNReal u w = 0 :=
    renewalCountNat_streamNNReal_eq_zero_of_lt hu
  have hu_le : u ≤ Real.toNNReal (w 0) :=
    (Real.lt_toNNReal_iff_coe_lt.mpr hu).le
  funext n
  cases n with
  | zero =>
    rw [shiftStream_zero_eq, renewalExcess_def, hcnt, zero_add]
    have h1 : arrival streamNNReal 1 w = Real.toNNReal (w 0) := by
      simp [arrival_def, streamNNReal_apply]
    rw [h1, NNReal.coe_sub hu_le, Real.coe_toNNReal (w 0) (hpos 0).le]
    rfl
  | succ n =>
    rw [shiftStream_succ_eq, renewalRestart_succ, hcnt, zero_add, streamNNReal_apply]
    exact Real.coe_toNNReal (w (n + 1)) (hpos (n + 1)).le

/-- Deterministic identity for `shiftStream` at the first arrival `Real.toNNReal (w 0)`: on a
positive nonexplosive stream `w`, shifting by `Real.toNNReal (w 0)` equals `tailStream w`. -/
theorem shiftStream_eq_tailStream_of_zero {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) :
    shiftStream (Real.toNNReal (w 0)) w = tailStream w := by
  let t : ℝ≥0 := Real.toNNReal (w 0)
  have h1 : arrival streamNNReal 1 w = t := by
    simp [arrival_def, streamNNReal_apply, t]
  have h2 : arrival streamNNReal 2 w = t + Real.toNNReal (w 1) := by
    simp [arrival_def, Finset.sum_range_succ, streamNNReal_apply, t]
  have hcnt : renewalCountNat streamNNReal t w = 1 := by
    refine (renewalCountNat_eq_iff hw).mpr ⟨h1.le, ?_⟩
    rw [h2]
    exact lt_add_of_pos_right t (Real.toNNReal_pos.mpr (hpos 1))
  funext n
  cases n with
  | zero =>
    rw [shiftStream_zero_eq, renewalExcess_def, hcnt, h2, add_tsub_cancel_left]
    exact Real.coe_toNNReal (w 1) (hpos 1).le
  | succ n =>
    rw [shiftStream_succ_eq, renewalRestart_succ, hcnt, streamNNReal_apply,
      show 1 + n + 1 = n + 2 by omega]
    exact Real.coe_toNNReal (w (n + 2)) (hpos (n + 2)).le

/-- Fiberwise measure preservation on products: if `Φ : α → β → γ` is jointly measurable and
`Φ a` is measure-preserving from `ν` to `ρ` for every `a`, then `p ↦ (p.1, Φ p.1 p.2)` is
measure-preserving from `μ.prod ν` to `μ.prod ρ`. -/
theorem measurePreserving_prod_fiber {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {Φ : α → β → γ} (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_mp : ∀ a, MeasurePreserving (Φ a) ν ρ) :
    MeasurePreserving (fun p : α × β ↦ (p.1, Φ p.1 p.2)) (μ.prod ν) (μ.prod ρ) where
  measurable := measurable_fst.prodMk hΦ_meas
  map_eq := by
    let Ψ : α × β → α × γ := fun p ↦ (p.1, Φ p.1 p.2)
    have hΨ : Measurable Ψ := measurable_fst.prodMk hΦ_meas
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hΨ (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage hΨ)]
    have hsec : ∀ a : α, ν (Prod.mk a ⁻¹' (Ψ ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ ρ t) a := by
      intro a
      by_cases ha : a ∈ s
      · have hpre : Prod.mk a ⁻¹' (Ψ ⁻¹' (s ×ˢ t)) = Φ a ⁻¹' t := by
          ext b
          simp [Ψ, ha]
        rw [hpre, Set.indicator_of_mem ha, ← Measure.map_apply (hΦ_mp a).measurable ht,
          (hΦ_mp a).map_eq]
      · have hpre : Prod.mk a ⁻¹' (Ψ ⁻¹' (s ×ˢ t)) = ∅ := by
          ext b
          simp [Ψ, ha]
        rw [hpre, Set.indicator_of_notMem ha, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, mul_comm]

end SingleStream

/-! ### 2. Poisson Clock Networks and Competing-Exponential Restart -/

section NetworkRestart

/-- Canonical sample space `E → ℕ → ℝ` of independent unit-rate exponential inter-arrival
streams indexed by `E`. -/
abbrev StreamNetworkSample (E : Type*) :=
  E → ℕ → ℝ

/-- Canonical product probability measure of independent unit-rate Poisson clock streams indexed
by `E`. -/
def streamNetworkMeasure (E : Type*) : Measure (StreamNetworkSample E) :=
  Measure.infinitePi fun _ : E ↦ poissonStreamMeasure

/-- Definitional expansion of `PaperLib.ProbabilityTheory.streamNetworkMeasure`. -/
theorem streamNetworkMeasure_def (E : Type*) :
    streamNetworkMeasure E = Measure.infinitePi fun _ : E ↦ poissonStreamMeasure :=
  by rfl

/-- `streamNetworkMeasure E` is a probability measure for every index type `E`. -/
instance instIsProbabilityMeasureStreamNetworkMeasure (E : Type*) :
    IsProbabilityMeasure (streamNetworkMeasure E) := by
  rw [streamNetworkMeasure_def]
  infer_instance

/-- Under `streamNetworkMeasure E`, every coordinate stream `ω ↦ ω e` has law
`poissonStreamMeasure`. -/
theorem hasLaw_eval_streamNetworkMeasure {E : Type*} (e : E) :
    HasLaw (fun ω : StreamNetworkSample E ↦ ω e) poissonStreamMeasure
      (streamNetworkMeasure E) := by
  refine ⟨(measurable_pi_apply e).aemeasurable, ?_⟩
  rw [streamNetworkMeasure_def, Measure.infinitePi_map_eval]

/-- Under `streamNetworkMeasure E`, the coordinate streams `e ↦ (fun ω ↦ ω e)` are mutually
independent. -/
theorem iIndepFun_eval_streamNetworkMeasure (E : Type*) :
    iIndepFun (fun (e : E) (ω : StreamNetworkSample E) ↦ ω e) (streamNetworkMeasure E) := by
  rw [streamNetworkMeasure_def]
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

/-- First arrival time of edge `e` at rate `r e` in sample `ω : StreamNetworkSample E`. -/
def firstArrival {E : Type*} (r : E → ℝ) (e : E) (ω : StreamNetworkSample E) : ℝ :=
  streamArrival (r e) 0 (ω e)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.firstArrival`. -/
theorem firstArrival_def {E : Type*} (r : E → ℝ) (e : E) :
    firstArrival r e = fun ω : StreamNetworkSample E ↦ streamArrival (r e) 0 (ω e) :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.firstArrival`. -/
@[grind =]
theorem firstArrival_apply {E : Type*} (r : E → ℝ) (e : E) (ω : StreamNetworkSample E) :
    firstArrival r e ω = streamArrival (r e) 0 (ω e) :=
  by rfl

/-- Measurability of `firstArrival r e`. -/
@[fun_prop]
theorem measurable_firstArrival {E : Type*} (r : E → ℝ) (e : E) :
    Measurable (firstArrival r e) :=
  (measurable_streamArrival (r e) 0).comp (measurable_pi_apply e)

/-- When `0 < r e`, `firstArrival r e` has the exponential law `expMeasure (r e)` under
`streamNetworkMeasure E`. -/
theorem hasLaw_firstArrival {E : Type*} {r : E → ℝ} {e : E} (hr : 0 < r e) :
    HasLaw (firstArrival r e) (expMeasure (r e)) (streamNetworkMeasure E) := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  have hhead : HasLaw (fun ω : StreamNetworkSample E ↦ ω e 0) (expMeasure 1)
      (streamNetworkMeasure E) := by
    have h0 : HasLaw (fun w : ℕ → ℝ ↦ w 0) (expMeasure 1) poissonStreamMeasure :=
      ⟨(measurable_pi_apply 0).aemeasurable, by
        rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
    exact h0.comp (hasLaw_eval_streamNetworkMeasure e)
  have hscale : HasLaw (fun ω : StreamNetworkSample E ↦ (r e)⁻¹ * ω e 0) (expMeasure (r e))
      (streamNetworkMeasure E) := by
    have hinv_pos : 0 < (r e)⁻¹ := inv_pos.mpr hr
    have hmul : HasLaw ((fun x : ℝ ↦ (r e)⁻¹ * x) ∘ fun ω : StreamNetworkSample E ↦ ω e 0)
        ((expMeasure 1).map ((r e)⁻¹ * ·)) (streamNetworkMeasure E) :=
      (hasLaw_map (measurable_const_mul (r e)⁻¹).aemeasurable).comp hhead
    rw [TauCeti.Probability.expMeasure_map_const_mul hinv_pos, one_div, inv_inv] at hmul
    exact hmul
  refine hscale.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hhead] with ω hω
  rw [firstArrival_apply, streamArrival_def, ite_eq_left hr, streamPartialSum_succ,
    streamPartialSum_zero, zero_add, max_eq_left hω.le, div_eq_inv_mul]

/-- Shift all clock streams in `ω : StreamNetworkSample E` forward by time `t` according to the
edge rate function `r : E → ℝ`. -/
def shiftNetwork {E : Type*} (r : E → ℝ) (t : ℝ) (ω : StreamNetworkSample E) (e : E) :
    ℕ → ℝ :=
  shiftStream (Real.toNNReal (r e * t)) (ω e)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.shiftNetwork`. -/
theorem shiftNetwork_def {E : Type*} (r : E → ℝ) (t : ℝ) :
    shiftNetwork r t =
      fun (ω : StreamNetworkSample E) (e : E) ↦
        shiftStream (Real.toNNReal (r e * t)) (ω e) :=
  by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.shiftNetwork`. -/
@[grind =]
theorem shiftNetwork_apply {E : Type*} (r : E → ℝ) (t : ℝ) (ω : StreamNetworkSample E)
    (e : E) :
    shiftNetwork r t ω e = shiftStream (Real.toNNReal (r e * t)) (ω e) :=
  by rfl

private lemma measurable_renewalCountNat_prod :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ renewalCountNat streamNNReal p.1 p.2 := by
  classical
  simp only [funext fun p : ℝ≥0 × (ℕ → ℝ) ↦ renewalCountNat_def streamNNReal p.1 p.2]
  have htend : MeasurableSet
      {p : ℝ≥0 × (ℕ → ℝ) | Tendsto (fun n ↦ arrival streamNNReal n p.2) atTop atTop} :=
    (measurableSet_tendsto atTop (measurable_arrival measurable_streamNNReal)).preimage
      measurable_snd
  refine Measurable.ite htend ?_ measurable_const
  have hcnt : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ renewalCount streamNNReal p.1 p.2 := by
    simp only [funext fun p : ℝ≥0 × (ℕ → ℝ) ↦ renewalCount_def streamNNReal p.1 p.2]
    refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le
      ((measurable_arrival measurable_streamNNReal (n + 1)).comp measurable_snd) measurable_fst
  exact hcnt.ennreal_toReal.nat_floor

private lemma measurable_eval_index_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : α → ℕ} (hN : Measurable N) {f : ℕ → α → β} (hf : ∀ n, Measurable (f n)) :
    Measurable fun a ↦ f (N a) a := by
  intro s hs
  have hpre : (fun a ↦ f (N a) a) ⁻¹' s = ⋃ n : ℕ, (N ⁻¹' {n} ∩ f n ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ha ↦ ⟨N a, rfl, ha⟩, fun ⟨_, hn, ha⟩ ↦ hn ▸ ha⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦
    (hN (measurableSet_singleton n)).inter (hf n hs)

private lemma measurable_shiftStream_prod :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ shiftStream p.1 p.2 := by
  let N : ℝ≥0 × (ℕ → ℝ) → ℕ := fun p ↦ renewalCountNat streamNNReal p.1 p.2
  have hN : Measurable N := measurable_renewalCountNat_prod
  refine measurable_pi_iff.mpr fun n ↦ ?_
  cases n with
  | zero =>
    have heq : (fun p : ℝ≥0 × (ℕ → ℝ) ↦ shiftStream p.1 p.2 0) =
        fun p ↦ ((arrival streamNNReal (N p + 1) p.2 - p.1 : ℝ≥0) : ℝ) := by
      funext p
      rw [shiftStream_zero_eq, renewalExcess_def]
    rw [heq]
    have harr : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ arrival streamNNReal (N p + 1) p.2 :=
      measurable_eval_index_prod (hN.add_const 1) fun k ↦
        (measurable_arrival measurable_streamNNReal k).comp measurable_snd
    exact (harr.sub measurable_fst).coe_nnreal_real
  | succ n =>
    have heq : (fun p : ℝ≥0 × (ℕ → ℝ) ↦ shiftStream p.1 p.2 (n + 1)) =
        fun p ↦ (streamNNReal (N p + n + 1) p.2 : ℝ) := by
      funext p
      rw [shiftStream_succ_eq, renewalRestart_succ]
    rw [heq]
    have hst : Measurable fun p : ℝ≥0 × (ℕ → ℝ) ↦ streamNNReal (N p + n + 1) p.2 :=
      measurable_eval_index_prod ((hN.add_const n).add_const 1) fun k ↦
        (measurable_streamNNReal k).comp measurable_snd
    exact hst.coe_nnreal_real

/-- Joint measurability of `shiftNetwork r` in the shift time and network sample. -/
@[fun_prop]
theorem measurable_shiftNetwork {E : Type*} (r : E → ℝ) :
    Measurable (fun p : ℝ × StreamNetworkSample E ↦ shiftNetwork r p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hpair : Measurable fun p : ℝ × StreamNetworkSample E ↦
      (Real.toNNReal (r e * p.1), p.2 e) :=
    (measurable_fst.const_mul (r e)).real_toNNReal.prodMk
      ((measurable_pi_apply e).comp measurable_snd)
  exact measurable_shiftStream_prod.comp hpair

private def tailNetwork {E : Type*} [DecidableEq E] (B : Finset E)
    (ω : StreamNetworkSample E) (e : E) : ℕ → ℝ :=
  if e ∈ B then tailStream (ω e) else ω e

private lemma measurable_tailNetwork {E : Type*} [DecidableEq E] (B : Finset E) :
    Measurable (tailNetwork B) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ B
  · simp only [tailNetwork, he, ↓reduceIte]
    exact measurable_tailStream.comp (measurable_pi_apply e)
  · simp only [tailNetwork, he, ↓reduceIte]
    exact measurable_pi_apply e

private def prependNetwork {E : Type*} [DecidableEq E] (B : Finset E)
    (x : B → ℝ) (y : StreamNetworkSample E) (e : E) : ℕ → ℝ :=
  if he : e ∈ B then prependStream (x ⟨e, he⟩) (y e) else y e

private lemma measurable_prependNetwork {E : Type*} [DecidableEq E] (B : Finset E) :
    Measurable fun p : (B → ℝ) × StreamNetworkSample E ↦ prependNetwork B p.1 p.2 := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ B
  · simp only [prependNetwork, he, ↓reduceDIte]
    have h1 : Measurable fun p : (B → ℝ) × StreamNetworkSample E ↦ p.1 ⟨e, he⟩ :=
      (measurable_pi_apply (⟨e, he⟩ : B)).comp measurable_fst
    have h2 : Measurable fun p : (B → ℝ) × StreamNetworkSample E ↦ p.2 e :=
      (measurable_pi_apply e).comp measurable_snd
    exact measurable_prependStream.comp (h1.prodMk h2)
  · simp only [prependNetwork, he, ↓reduceDIte]
    exact (measurable_pi_apply e).comp measurable_snd

private def prependFinsetSub {E : Type*} [DecidableEq E] (B I : Finset E)
    (x : B → ℝ) (y : I → ℕ → ℝ) (e : I) : ℕ → ℝ :=
  if he : e.1 ∈ B then prependStream (x ⟨e.1, he⟩) (y e) else y e

private lemma measurable_prependFinsetSub {E : Type*} [DecidableEq E] (B I : Finset E) :
    Measurable fun p : (B → ℝ) × (I → ℕ → ℝ) ↦ prependFinsetSub B I p.1 p.2 := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases he : e.1 ∈ B
  · simp only [prependFinsetSub, he, ↓reduceDIte]
    have h1 : Measurable fun p : (B → ℝ) × (I → ℕ → ℝ) ↦ p.1 ⟨e.1, he⟩ :=
      (measurable_pi_apply (⟨e.1, he⟩ : B)).comp measurable_fst
    have h2 : Measurable fun p : (B → ℝ) × (I → ℕ → ℝ) ↦ p.2 e :=
      (measurable_pi_apply e).comp measurable_snd
    exact measurable_prependStream.comp (h1.prodMk h2)
  · simp only [prependFinsetSub, he, ↓reduceDIte]
    exact (measurable_pi_apply e).comp measurable_snd

private lemma measurePreserving_prependFinsetSub {E : Type*} [DecidableEq E]
    (B I : Finset E) (hBI : B ⊆ I) :
    MeasurePreserving (fun p : (B → ℝ) × (I → ℕ → ℝ) ↦ prependFinsetSub B I p.1 p.2)
      ((Measure.pi fun _ : B ↦ expMeasure 1).prod
        (Measure.pi fun _ : I ↦ poissonStreamMeasure))
      (Measure.pi fun _ : I ↦ poissonStreamMeasure) where
  measurable := measurable_prependFinsetSub B I
  map_eq := by
    have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure one_pos
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    let c : ℝ × (ℕ → ℝ) → ℕ → ℝ := fun q ↦ prependStream q.1 q.2
    let A : Set ((B → ℝ) × (I → ℕ → ℝ)) :=
      (fun p ↦ prependFinsetSub B I p.1 p.2) ⁻¹' Set.univ.pi t
    let g (j : B) (a : ℝ) : ℝ≥0∞ :=
      poissonStreamMeasure (Prod.mk a ⁻¹' (c ⁻¹' t ⟨j.1, hBI j.2⟩))
    rw [Measure.map_apply (measurable_prependFinsetSub B I) (MeasurableSet.univ_pi ht),
      Measure.prod_apply ((MeasurableSet.univ_pi ht).preimage (measurable_prependFinsetSub B I))]
    let B_sub : Finset I := I.attach.filter fun e : I ↦ e.1 ∈ B
    have hsec : ∀ x : B → ℝ, (Measure.pi fun _ : I ↦ poissonStreamMeasure) (Prod.mk x ⁻¹' A) =
        (∏ j : B, g j (x j)) * ∏ e ∈ B_subᶜ, poissonStreamMeasure (t e) := by
      intro x
      have hpre_x : Prod.mk x ⁻¹' A = Set.univ.pi fun e : I ↦
          if he : e.1 ∈ B then Prod.mk (x ⟨e.1, he⟩) ⁻¹' (c ⁻¹' t e) else t e := by
        ext y
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, A,
          prependFinsetSub, c]
        exact forall_congr' fun e ↦ by split_ifs with he <;> rfl
      have hpi : (Measure.pi fun _ : I ↦ poissonStreamMeasure) (Set.univ.pi fun e : I ↦
          if he : e.1 ∈ B then Prod.mk (x ⟨e.1, he⟩) ⁻¹' (c ⁻¹' t e) else t e) =
          ∏ e : I, poissonStreamMeasure
            (if he : e.1 ∈ B then Prod.mk (x ⟨e.1, he⟩) ⁻¹' (c ⁻¹' t e) else t e) :=
        Measure.pi_pi (fun _ : I ↦ poissonStreamMeasure) _
      rw [hpre_x, hpi, ← Finset.prod_mul_prod_compl B_sub
        (fun e : I ↦ poissonStreamMeasure
          (if he : e.1 ∈ B then Prod.mk (x ⟨e.1, he⟩) ⁻¹' (c ⁻¹' t e) else t e))]
      congr 1
      · symm
        refine Finset.prod_bij (fun (j : B) _ ↦ (⟨j.1, hBI j.2⟩ : I))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by dsimp only [g]; rw [dite_eq_left j.2])
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnot : e.1 ∉ B := fun hmem ↦
          (Finset.mem_compl.mp he) (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem⟩)
        rw [dite_eq_right hnot]
    have hmi : ∀ j : B, Measurable (g j) := fun j ↦
      measurable_measure_prodMk_left (ν := poissonStreamMeasure)
        ((ht ⟨j.1, hBI j.2⟩).preimage measurable_prependStream)
    have hmeas_prod : Measurable fun x : B → ℝ ↦ ∏ j : B, g j (x j) :=
      Finset.measurable_prod _ fun j _ ↦ (hmi j).comp (measurable_pi_apply j)
    have hindep : iIndepFun (fun (j : B) (x : B → ℝ) ↦ g j (x j))
        (Measure.pi fun _ : B ↦ expMeasure 1) := by
      rw [← Measure.infinitePi_eq_pi]
      exact iIndepFun_infinitePi hmi
    rw [lintegral_congr hsec, lintegral_mul_const _ hmeas_prod,
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hindep
        fun j ↦ (hmi j).comp (measurable_pi_apply j)]
    have h_int : ∀ j : B,
        ∫⁻ x : B → ℝ, g j (x j) ∂(Measure.pi fun _ : B ↦ expMeasure 1) =
          poissonStreamMeasure (t ⟨j.1, hBI j.2⟩) := fun j ↦ by
      rw [← Measure.infinitePi_eq_pi, ← lintegral_map (hmi j) (measurable_pi_apply j),
        Measure.infinitePi_map_eval,
        ← Measure.prod_apply ((ht ⟨j.1, hBI j.2⟩).preimage measurable_prependStream),
        ← Measure.map_apply measurable_prependStream (ht ⟨j.1, hBI j.2⟩),
        measurePreserving_prependStream.map_eq]
    simp_rw [h_int]
    have hprod_B : (∏ j : B, poissonStreamMeasure (t ⟨j.1, hBI j.2⟩)) =
        ∏ e ∈ B_sub, poissonStreamMeasure (t e) :=
      Finset.prod_bij (fun (j : B) _ ↦ (⟨j.1, hBI j.2⟩ : I))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_B, Finset.prod_mul_prod_compl B_sub (fun e : I ↦ poissonStreamMeasure (t e))]

private lemma measurePreserving_prependNetwork {E : Type*} [DecidableEq E] (B : Finset E) :
    MeasurePreserving (fun p : (B → ℝ) × StreamNetworkSample E ↦ prependNetwork B p.1 p.2)
      ((Measure.pi fun _ : B ↦ expMeasure 1).prod (streamNetworkMeasure E))
      (streamNetworkMeasure E) where
  measurable := measurable_prependNetwork B
  map_eq := by
    have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure one_pos
    rw [streamNetworkMeasure_def]
    refine Measure.eq_infinitePi (fun _ : E ↦ poissonStreamMeasure) fun s t ht ↦ ?_
    classical
    let I : Finset E := s ∪ B
    let resI : StreamNetworkSample E → (I → ℕ → ℝ) := fun y e ↦ y e.1
    have hresI_meas : Measurable resI :=
      measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1
    have hresI_mp : MeasurePreserving resI (streamNetworkMeasure E)
        (Measure.pi fun _ : I ↦ poissonStreamMeasure) := by
      refine ⟨hresI_meas, (Measure.pi_eq fun u hu ↦ ?_).symm⟩
      have hpre : resI ⁻¹' Set.univ.pi u =
          (I : Set E).pi fun e ↦ if he : e ∈ I then u ⟨e, he⟩ else Set.univ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe, resI]
        exact ⟨fun h e he ↦ by simp only [he, ↓reduceDIte]; exact h ⟨e, he⟩,
          fun h e ↦ by simpa [e.2] using h e.1 e.2⟩
      rw [Measure.map_apply hresI_meas (MeasurableSet.univ_pi hu), hpre, streamNetworkMeasure_def,
        Measure.infinitePi_pi _ fun e he ↦ by simp only [he, ↓reduceDIte]; exact hu ⟨e, he⟩]
      exact (Finset.prod_coe_sort I fun e ↦
        poissonStreamMeasure (if he : e ∈ I then u ⟨e, he⟩ else Set.univ)).symm.trans
        (Finset.prod_congr rfl fun e _ ↦ by simp [e.2])
    let t' : E → Set (ℕ → ℝ) := fun e ↦ if e ∈ s then t e else Set.univ
    have ht' : ∀ e : I, MeasurableSet (t' e.1) := fun e ↦ by
      dsimp only [t']
      split_ifs
      · exact ht e.1
      · exact MeasurableSet.univ
    let Φ_sub : (B → ℝ) × StreamNetworkSample E → (I → ℕ → ℝ) :=
      fun p ↦ prependFinsetSub B I p.1 (resI p.2)
    have hcomp_eq : (fun p : (B → ℝ) × StreamNetworkSample E ↦ prependNetwork B p.1 p.2) ⁻¹'
        (s : Set E).pi t =
        Φ_sub ⁻¹' Set.univ.pi (fun e : I ↦ t' e.1) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_const,
        Φ_sub, prependFinsetSub, resI, prependNetwork, t']
      constructor
      · intro h e
        by_cases hes : e.1 ∈ s
        · rw [ite_eq_left hes]
          by_cases heB : e.1 ∈ B
          · rw [dite_eq_left heB]
            simpa [heB] using h e.1 hes
          · rw [dite_eq_right heB]
            simpa [heB] using h e.1 hes
        · rw [ite_eq_right hes]
          trivial
      · intro h e hes
        have heI : e ∈ I := Finset.mem_union_left B hes
        have h1 := h ⟨e, heI⟩
        rw [ite_eq_left hes] at h1
        by_cases heB : e ∈ B
        · rw [dite_eq_left heB] at h1 ⊢
          exact h1
        · rw [dite_eq_right heB] at h1 ⊢
          exact h1
    have hmp_sub : MeasurePreserving Φ_sub
        ((Measure.pi fun _ : B ↦ expMeasure 1).prod (streamNetworkMeasure E))
        (Measure.pi fun _ : I ↦ poissonStreamMeasure) :=
      (measurePreserving_prependFinsetSub B I Finset.subset_union_right).comp
        ((MeasurePreserving.id (Measure.pi fun _ : B ↦ expMeasure 1)).prod hresI_mp)
    have hmp_map := hmp_sub.map_eq
    rw [streamNetworkMeasure_def] at hmp_map
    rw [Measure.map_apply (measurable_prependNetwork B)
        (MeasurableSet.pi s.countable_toSet fun e _ ↦ ht e),
      hcomp_eq, ← Measure.map_apply hmp_sub.measurable (MeasurableSet.univ_pi ht'),
      hmp_map, Measure.pi_pi]
    have hprod_I : (∏ e : I, poissonStreamMeasure (t' e.1)) =
        ∏ e ∈ I, poissonStreamMeasure (t' e) :=
      Finset.prod_coe_sort I fun e ↦ poissonStreamMeasure (t' e)
    rw [hprod_I, ← Finset.prod_sdiff Finset.subset_union_left]
    have hsdiff : (∏ e ∈ I \ s, poissonStreamMeasure (t' e)) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        simp [t', (Finset.mem_sdiff.mp he).2]
    rw [hsdiff, one_mul]
    exact Finset.prod_congr rfl fun e he ↦ by simp [t', he]

private def splitNetworkEquiv {E : Type*} [DecidableEq E] (B : Finset E) :
    StreamNetworkSample E ≃ᵐ (B → ℝ) × StreamNetworkSample E where
  toEquiv :=
    { toFun := fun ω ↦ (fun e : B ↦ ω e.1 0, tailNetwork B ω)
      invFun := fun p ↦ prependNetwork B p.1 p.2
      left_inv := fun ω ↦ by
        funext e n
        by_cases he : e ∈ B
        · simp only [prependNetwork, he, ↓reduceDIte, tailNetwork, ↓reduceIte]
          cases n with
          | zero => rfl
          | succ n => rfl
        · simp [prependNetwork, tailNetwork, he]
      right_inv := fun ⟨x, y⟩ ↦ by
        ext e n
        · simp [prependNetwork, e.2]
        · by_cases he : e ∈ B
          · simp [tailNetwork, prependNetwork, tailStream_apply, he]
          · simp [tailNetwork, prependNetwork, he] }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun e ↦ (measurable_pi_apply 0).comp (measurable_pi_apply e.1)).prodMk
      (measurable_tailNetwork B)
  measurable_invFun := measurable_prependNetwork B

private lemma measurePreserving_splitNetwork {E : Type*} [DecidableEq E] (B : Finset E) :
    MeasurePreserving (fun ω : StreamNetworkSample E ↦ (fun e : B ↦ ω e.1 0, tailNetwork B ω))
      (streamNetworkMeasure E)
      ((Measure.pi fun _ : B ↦ expMeasure 1).prod (streamNetworkMeasure E)) :=
  MeasurePreserving.symm (splitNetworkEquiv B).symm (measurePreserving_prependNetwork B)

private def restartCombine {E : Type*} [DecidableEq E] (r : E → ℝ) (B : Finset E) (e₀ : B)
    (t : ℝ) (z : B → ℝ) (y : StreamNetworkSample E) (e : E) : ℕ → ℝ :=
  if he : e ∈ B then
    if ⟨e, he⟩ = e₀ then y e
    else prependStream (r e * z ⟨e, he⟩) (y e)
  else
    shiftStream (Real.toNNReal (r e * t)) (y e)

private lemma measurable_restartCombine {E : Type*} [DecidableEq E]
    (r : E → ℝ) (B : Finset E) (e₀ : B) :
    Measurable fun q : ℝ × ((B → ℝ) × StreamNetworkSample E) ↦
      restartCombine r B e₀ q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ B
  · simp only [restartCombine, he, ↓reduceDIte]
    by_cases h0 : (⟨e, he⟩ : B) = e₀
    · simp only [h0, ↓reduceIte]
      exact (measurable_pi_apply e).comp measurable_snd.snd
    · simp only [h0, ↓reduceIte]
      have hq : Measurable fun q : ℝ × ((B → ℝ) × StreamNetworkSample E) ↦ q.2.1 :=
        measurable_fst.comp measurable_snd
      have hz : Measurable fun q : ℝ × ((B → ℝ) × StreamNetworkSample E) ↦
          r e * q.2.1 ⟨e, he⟩ :=
        ((measurable_pi_apply (⟨e, he⟩ : B)).comp hq).const_mul (r e)
      have hy : Measurable fun q : ℝ × ((B → ℝ) × StreamNetworkSample E) ↦ q.2.2 e :=
        (measurable_pi_apply e).comp measurable_snd.snd
      exact measurable_prependStream.comp (hz.prodMk hy)
  · simp only [restartCombine, he, ↓reduceDIte]
    have hpair : Measurable fun q : ℝ × ((B → ℝ) × StreamNetworkSample E) ↦
        (Real.toNNReal (r e * q.1), q.2.2 e) :=
      (measurable_fst.const_mul (r e)).real_toNNReal.prodMk
        ((measurable_pi_apply e).comp measurable_snd.snd)
    exact measurable_shiftStream_prod.comp hpair

private lemma measurePreserving_restartCombine_fiber {E : Type*} [DecidableEq E]
    (r : E → ℝ) (B : Finset E) (hr : ∀ e ∈ B, 0 < r e) (e₀ : B) (t : ℝ) :
    MeasurePreserving (fun p : (B → ℝ) × StreamNetworkSample E ↦
        restartCombine r B e₀ t p.1 p.2)
      ((competingExpResidualLaw (fun e : B ↦ r e.1) e₀).prod (streamNetworkMeasure E))
      (streamNetworkMeasure E) := by
  let rB : B → ℝ := fun e ↦ r e.1
  have hrB : ∀ e : B, 0 < rB e := fun e ↦ hr e.1 e.2
  have hprob_res : IsProbabilityMeasure (competingExpResidualLaw rB e₀) :=
    isProbabilityMeasure_competingExpResidualLaw hrB e₀
  let Φ : (B → ℝ) × StreamNetworkSample E → StreamNetworkSample E :=
    fun p ↦ restartCombine r B e₀ t p.1 p.2
  have hΦ : Measurable Φ :=
    (measurable_restartCombine r B e₀).comp (measurable_const.prodMk measurable_id)
  refine ⟨hΦ, ?_⟩
  rw [streamNetworkMeasure_def]
  refine Measure.eq_infinitePi (fun _ : E ↦ poissonStreamMeasure) fun s u hu ↦ ?_
  rw [Measure.map_apply hΦ (MeasurableSet.pi s.countable_toSet fun e _ ↦ hu e),
    Measure.prod_apply ((MeasurableSet.pi s.countable_toSet fun e _ ↦ hu e).preimage hΦ)]
  let V (z : B → ℝ) (e : E) : Set (ℕ → ℝ) :=
    if he : e ∈ B then
      if ⟨e, he⟩ = e₀ then u e
      else (fun w ↦ prependStream (r e * z ⟨e, he⟩) w) ⁻¹' u e
    else
      (shiftStream (Real.toNNReal (r e * t))) ⁻¹' u e
  have hV_meas : ∀ (z : B → ℝ) (e : E), MeasurableSet (V z e) := by
    intro z e
    dsimp only [V]
    split_ifs
    · exact hu e
    · exact (measurable_prependStream.comp (measurable_const.prodMk measurable_id)) (hu e)
    · exact (measurable_shiftStream _) (hu e)
  have hsec : ∀ z : B → ℝ,
      streamNetworkMeasure E (Prod.mk z ⁻¹' (Φ ⁻¹' (s : Set E).pi u)) =
        ∏ e ∈ s, poissonStreamMeasure (V z e) := by
    intro z
    have hpre : Prod.mk z ⁻¹' (Φ ⁻¹' (s : Set E).pi u) = (s : Set E).pi (V z) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Φ, restartCombine, V]
      refine forall₂_congr fun e _ ↦ ?_
      split_ifs <;> rfl
    rw [hpre, streamNetworkMeasure_def, Measure.infinitePi_pi _ fun e _ ↦ hV_meas z e]
  let F (j : B) (a : ℝ) : ℝ≥0∞ :=
    if j = e₀ then 1
    else if _hj : j.1 ∈ s then
      poissonStreamMeasure ((fun w ↦ prependStream (r j.1 * a) w) ⁻¹' u j.1)
    else 1
  let s_out : Finset E := s.filter (· ∉ B)
  let C : ℝ≥0∞ :=
    (if e₀.1 ∈ s then poissonStreamMeasure (u e₀.1) else 1) *
      ∏ e ∈ s_out, poissonStreamMeasure (u e)
  have hprod_eq : ∀ z : B → ℝ,
      (∏ e ∈ s, poissonStreamMeasure (V z e)) = C * ∏ j : B, F j (z j) := by
    intro z
    have hsplit_s : (∏ e ∈ s, poissonStreamMeasure (V z e)) =
        (∏ e ∈ s.filter (· ∈ B), poissonStreamMeasure (V z e)) *
          ∏ e ∈ s_out, poissonStreamMeasure (V z e) :=
      (Finset.prod_filter_mul_prod_filter_not s (· ∈ B)
        fun e ↦ poissonStreamMeasure (V z e)).symm
    have hout : (∏ e ∈ s_out, poissonStreamMeasure (V z e)) =
        ∏ e ∈ s_out, poissonStreamMeasure (u e) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnot : e ∉ B := (Finset.mem_filter.mp he).2
      simp only [V, hnot, ↓reduceDIte]
      rw [← Measure.map_apply (measurable_shiftStream _) (hu e),
        (measurePreserving_shiftStream _).map_eq]
    have hin : (∏ e ∈ s.filter (· ∈ B), poissonStreamMeasure (V z e)) =
        (if e₀.1 ∈ s then poissonStreamMeasure (u e₀.1) else 1) * ∏ j : B, F j (z j) := by
      have hbij : (∏ e ∈ s.filter (· ∈ B), poissonStreamMeasure (V z e)) =
          ∏ j : B, if j.1 ∈ s then poissonStreamMeasure (V z j.1) else 1 := by
        rw [← Finset.prod_filter (s := Finset.univ) (p := fun j : B ↦ j.1 ∈ s)]
        symm
        refine Finset.prod_bij (fun (j : B) _ ↦ j.1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
      have he₀_term : (if e₀.1 ∈ s then poissonStreamMeasure (V z e₀.1) else 1) =
          if e₀.1 ∈ s then poissonStreamMeasure (u e₀.1) else 1 := by
        by_cases hes : e₀.1 ∈ s
        · simp [hes, V, e₀.2]
        · simp [hes]
      have hother_eq :
          (∏ j ∈ Finset.univ.erase e₀,
            if j.1 ∈ s then poissonStreamMeasure (V z j.1) else 1) =
          ∏ j : B, F j (z j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j : B ↦ F j (z j)) (Finset.mem_univ e₀)]
        have hf0 : F e₀ (z e₀) = 1 := by
          dsimp only [F]
          rw [ite_eq_left rfl]
        rw [hf0, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ e₀ := (Finset.mem_erase.mp hj).1
        by_cases hjs : j.1 ∈ s
        · simp [F, V, hj0, hjs, j.2]
        · simp [F, hj0, hjs]
      rw [he₀_term, hother_eq]
    rw [hsplit_s, hout, hin]
    ring
  rw [streamNetworkMeasure_def] at hsec
  rw [lintegral_congr fun z ↦ (hsec z).trans (hprod_eq z)]
  have hF_meas : ∀ j : B, Measurable (F j) := fun j ↦ by
    by_cases hj0 : j = e₀
    · simp only [F, hj0, ↓reduceIte]
      exact measurable_const
    · by_cases hjs : j.1 ∈ s
      · simp only [F, hj0, ↓reduceIte, hjs, ↓reduceDIte]
        exact (measurable_measure_prodMk_left (ν := poissonStreamMeasure)
          ((hu j.1).preimage measurable_prependStream)).comp (measurable_const_mul (r j.1))
      · simp only [F, hj0, ↓reduceIte, hjs, ↓reduceDIte]
        exact measurable_const
  have hmeas_prod : Measurable fun z : B → ℝ ↦ ∏ j : B, F j (z j) :=
    Finset.measurable_prod _ fun j _ ↦ (hF_meas j).comp (measurable_pi_apply j)
  have hindep : iIndepFun (fun (j : B) (z : B → ℝ) ↦ F j (z j))
      (competingExpResidualLaw rB e₀) :=
    (iIndepFun_competingExpResidualLaw hrB e₀).comp F hF_meas
  rw [lintegral_const_mul _ hmeas_prod,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hindep
      fun j ↦ (hF_meas j).comp (measurable_pi_apply j)]
  have hF_int : ∀ j : B,
      ∫⁻ z : B → ℝ, F j (z j) ∂(competingExpResidualLaw rB e₀) =
        if j = e₀ then 1 else if j.1 ∈ s then poissonStreamMeasure (u j.1) else 1 := fun j ↦ by
    by_cases hj0 : j = e₀
    · simp [F, hj0]
    · by_cases hjs : j.1 ∈ s
      · simp only [F, hj0, ↓reduceIte, hjs, ↓reduceDIte]
        have hlaw_j : HasLaw (fun z : B → ℝ ↦ z j) (expMeasure (r j.1))
            (competingExpResidualLaw rB e₀) :=
          hasLaw_coord_competingExpResidualLaw hrB e₀ hj0
        have hscale_j : HasLaw (fun z : B → ℝ ↦ r j.1 * z j) (expMeasure 1)
            (competingExpResidualLaw rB e₀) := by
          have hrj : 0 < r j.1 := hr j.1 j.2
          have hmul : HasLaw ((fun a : ℝ ↦ r j.1 * a) ∘ fun z : B → ℝ ↦ z j)
              ((expMeasure (r j.1)).map (r j.1 * ·)) (competingExpResidualLaw rB e₀) :=
            (hasLaw_map (measurable_const_mul (r j.1)).aemeasurable).comp hlaw_j
          rw [TauCeti.Probability.expMeasure_map_const_mul hrj, div_self hrj.ne'] at hmul
          exact hmul
        have hg_meas : Measurable fun a : ℝ ↦
            poissonStreamMeasure ((fun w ↦ prependStream a w) ⁻¹' u j.1) :=
          measurable_measure_prodMk_left (ν := poissonStreamMeasure)
            ((hu j.1).preimage measurable_prependStream)
        have hmul_meas : Measurable fun z : B → ℝ ↦ r j.1 * z j :=
          (measurable_const_mul (r j.1)).comp (measurable_pi_apply j)
        have hpre_j : ∀ a : ℝ, ((fun w ↦ prependStream a w) ⁻¹' u j.1) =
            Prod.mk a ⁻¹' ((fun p : ℝ × (ℕ → ℝ) ↦ prependStream p.1 p.2) ⁻¹' u j.1) :=
          fun _ ↦ rfl
        rw [← lintegral_map hg_meas hmul_meas, hscale_j.map_eq]
        simp_rw [hpre_j]
        rw [← Measure.prod_apply ((hu j.1).preimage measurable_prependStream),
          ← Measure.map_apply measurable_prependStream (hu j.1),
          measurePreserving_prependStream.map_eq]
      · simp [F, hj0, hjs]
  simp_rw [hF_int]
  have hprod_B :
      C * (∏ j : B, if j = e₀ then (1 : ℝ≥0∞) else
        if j.1 ∈ s then poissonStreamMeasure (u j.1) else 1) =
        ∏ e ∈ s, poissonStreamMeasure (u e) := by
    have hsplit_s : (∏ e ∈ s, poissonStreamMeasure (u e)) =
        (∏ e ∈ s.filter (· ∈ B), poissonStreamMeasure (u e)) *
          ∏ e ∈ s_out, poissonStreamMeasure (u e) :=
      (Finset.prod_filter_mul_prod_filter_not s (· ∈ B) fun e ↦ poissonStreamMeasure (u e)).symm
    have hin : (∏ e ∈ s.filter (· ∈ B), poissonStreamMeasure (u e)) =
        (if e₀.1 ∈ s then poissonStreamMeasure (u e₀.1) else 1) *
          ∏ j : B, if j = e₀ then (1 : ℝ≥0∞) else
            if j.1 ∈ s then poissonStreamMeasure (u j.1) else 1 := by
      have hbij : (∏ e ∈ s.filter (· ∈ B), poissonStreamMeasure (u e)) =
          ∏ j : B, if j.1 ∈ s then poissonStreamMeasure (u j.1) else 1 := by
        rw [← Finset.prod_filter (s := Finset.univ) (p := fun j : B ↦ j.1 ∈ s)]
        refine (Finset.prod_bij (fun (j : B) _ ↦ j.1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hbij, ← Finset.mul_prod_erase Finset.univ
        (fun j : B ↦ if j.1 ∈ s then poissonStreamMeasure (u j.1) else 1) (Finset.mem_univ e₀)]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : B ↦ if j = e₀ then (1 : ℝ≥0∞) else
          if j.1 ∈ s then poissonStreamMeasure (u j.1) else 1) (Finset.mem_univ e₀)]
      simp only [↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hsplit_s, hin]
    ring
  exact hprod_B

private lemma streamPartialSum_eq_sum_of_pos {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k) (n : ℕ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, w k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [streamPartialSum_succ, ih, Finset.sum_range_succ, max_eq_left (hpos n).le]

private lemma firstArrival_eq_div_of_pos {E : Type*} {r : E → ℝ} {e : E}
    (hr : 0 < r e) {ω : StreamNetworkSample E} (hpos : ∀ k, 0 < ω e k) :
    firstArrival r e ω = ω e 0 / r e := by
  rw [firstArrival_apply, streamArrival_def, ite_eq_left hr,
    streamPartialSum_eq_sum_of_pos hpos 1, Finset.sum_range_one]

/-- **Competing-Exponential Stream Restart Theorem.**
Conditional on edge `e₀ : B` winning the race among `W e ω = firstArrival r e.1 ω` (`e : B`),
the pair `(expMin W ω, shiftNetwork r (expMin W ω) ω)` has law
`(expMeasure (∑ e ∈ B, r e)).prod (streamNetworkMeasure E)`. -/
theorem hasLaw_cond_firstArrival_prod_shiftNetwork
    {E : Type*} [Countable E]
    (r : E → ℝ) (B : Finset E) (hB : B.Nonempty) (hr : ∀ e ∈ B, 0 < r e) (e₀ : B) :
    let _ : Nonempty B := hB.coe_sort
    let W : B → StreamNetworkSample E → ℝ := fun e ω ↦ firstArrival r e.1 ω
    let R : ℝ := ∑ e ∈ B, r e
    HasLaw (fun ω ↦ (expMin W ω, shiftNetwork r (expMin W ω) ω))
      ((expMeasure R).prod (streamNetworkMeasure E))
      ((streamNetworkMeasure E)[|{ω | expArgmin W ω = e₀}]) := by
  classical
  intro _ W R
  let P : Measure (StreamNetworkSample E) := streamNetworkMeasure E
  let rB : B → ℝ := fun e ↦ r e.1
  have hrB : ∀ e : B, 0 < rB e := fun e ↦ hr e.1 e.2
  have hR_eq : ∑ e : B, rB e = R := Finset.sum_coe_sort B r
  have hR_pos : 0 < R := Finset.sum_pos hr hB
  have hprob1 : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  have hprob_R : IsProbabilityMeasure (expMeasure R) := isProbabilityMeasure_expMeasure hR_pos
  have hprob_res : IsProbabilityMeasure (competingExpResidualLaw rB e₀) :=
    isProbabilityMeasure_competingExpResidualLaw hrB e₀
  have hW_meas : ∀ e : B, Measurable (W e) := fun e ↦ measurable_firstArrival r e.1
  have hlawW : ∀ e : B, HasLaw (W e) (expMeasure (rB e)) P :=
    fun e ↦ hasLaw_firstArrival (hr e.1 e.2)
  let scaleHead : (B → ℝ) → (B → ℝ) := fun x e ↦
    if 0 < r e.1 then max (x e) 0 / r e.1 else -1
  have hscale_meas : Measurable scaleHead := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    by_cases he : 0 < r e.1
    · simp only [scaleHead, he, ↓reduceIte]
      have hx : Measurable fun x : B → ℝ ↦ x e := measurable_pi_apply e
      exact (hx.max measurable_const).div_const (r e.1)
    · simp only [scaleHead, he, ↓reduceIte]
      exact measurable_const
  have hW_factor : (fun (ω : StreamNetworkSample E) (e : B) ↦ W e ω) =
      scaleHead ∘ fun ω (e : B) ↦ ω e.1 0 := by
    funext ω e
    simp only [Function.comp_apply, W, firstArrival_apply, streamArrival_def, scaleHead]
    split_ifs
    · rw [streamPartialSum_succ, streamPartialSum_zero, zero_add]
    · rfl
  have hsplit_mp := measurePreserving_splitNetwork B
  have hhead_mp : MeasurePreserving (fun ω : StreamNetworkSample E ↦ fun e : B ↦ ω e.1 0)
      P (Measure.pi fun _ : B ↦ expMeasure 1) :=
    measurePreserving_fst.comp hsplit_mp
  have htail_mp : MeasurePreserving (tailNetwork B) P P :=
    measurePreserving_snd.comp hsplit_mp
  have hindep_head_tail : IndepFun (fun (ω : StreamNetworkSample E) (e : B) ↦ ω e.1 0)
      (tailNetwork B) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hhead_mp.measurable.aemeasurable
      htail_mp.measurable.aemeasurable, hhead_mp.map_eq, htail_mp.map_eq]
    exact hsplit_mp.map_eq
  have hindep_W_tail : IndepFun (fun ω e ↦ W e ω) (tailNetwork B) P := by
    rw [hW_factor]
    exact hindep_head_tail.comp hscale_meas measurable_id
  have hindepW : iIndepFun W P := by
    let gCoord (e : B) (a : ℝ) : ℝ := if 0 < r e.1 then max a 0 / r e.1 else -1
    have hgCoord : ∀ e : B, Measurable (gCoord e) := fun e ↦ by
      by_cases he : 0 < r e.1
      · simp only [gCoord, he, ↓reduceIte]
        exact (measurable_id.max measurable_const).div_const (r e.1)
      · simp only [gCoord, he, ↓reduceIte]
        exact measurable_const
    have hind_head : iIndepFun (fun (e : B) (ω : StreamNetworkSample E) ↦ ω e.1 0) P := by
      have hi_pi : iIndepFun (fun (e : B) (x : B → ℝ) ↦ x e)
          (Measure.pi fun _ : B ↦ expMeasure 1) :=
        iIndepFun_pi (μ := fun _ : B ↦ expMeasure 1) fun _ ↦ measurable_id.aemeasurable
      have hmap_head : P.map (fun (ω : StreamNetworkSample E) (e : B) ↦ ω e.1 0) =
          Measure.pi fun _ : B ↦ expMeasure 1 := hhead_mp.map_eq
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s hs ↦ by
        have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi_pi) S (sets := s) hs
        have hpre : ∀ e ∈ S,
            (fun ω : StreamNetworkSample E ↦ ω e.1 0) ⁻¹' s e =
              (fun (ω : StreamNetworkSample E) (e' : B) ↦ ω e'.1 0) ⁻¹'
                ((fun x : B → ℝ ↦ x e) ⁻¹' s e) := fun _ _ ↦ rfl
        let U : Set (B → ℝ) := ⋂ i ∈ S, (fun x : B → ℝ ↦ x i) ⁻¹' s i
        have hU : MeasurableSet U :=
          Finset.measurableSet_biInter S fun e he ↦ (measurable_pi_apply e) (hs e he)
        have hinter : (⋂ i ∈ S, (fun ω : StreamNetworkSample E ↦ ω i.1 0) ⁻¹' s i) =
            (fun (ω : StreamNetworkSample E) (e' : B) ↦ ω e'.1 0) ⁻¹' U := by
          ext ω
          simp [U]
        rw [Finset.prod_congr rfl fun e he ↦ by
            rw [hpre e he, ← Measure.map_apply hhead_mp.measurable
              ((measurable_pi_apply e) (hs e he)), hmap_head],
          ← h1, hinter, ← Measure.map_apply hhead_mp.measurable hU, hmap_head])
    have hW_eq : W = fun e ω ↦ gCoord e ((fun ω : StreamNetworkSample E ↦ ω e.1 0) ω) := by
      funext e ω
      simp only [W, firstArrival_apply, streamArrival_def, gCoord]
      split_ifs
      · rw [streamPartialSum_succ, streamPartialSum_zero, zero_add]
      · rfl
    rw [hW_eq]
    exact hind_head.comp gCoord hgCoord
  let S₀ : Set (StreamNetworkSample E) := {ω | expArgmin W ω = e₀}
  have hS₀_pos : P S₀ ≠ 0 := by
    rw [measure_expArgmin_eq hrB hindepW hlawW e₀, hR_eq]
    exact ENNReal.div_ne_zero.mpr
      ⟨(ENNReal.ofReal_pos.mpr (hr e₀.1 e₀.2)).ne', ENNReal.ofReal_ne_top⟩
  have hS₀_top : P S₀ ≠ ⊤ := measure_ne_top P S₀
  let T : StreamNetworkSample E → ℝ × ((B → ℝ) × StreamNetworkSample E) :=
    fun ω ↦ (expMin W ω, (fun j : B ↦ W j ω - expMin W ω, tailNetwork B ω))
  have hT_meas : Measurable T :=
    (measurable_expMin hW_meas).prodMk
      ((measurable_pi_iff.mpr fun j ↦ (hW_meas j).sub (measurable_expMin hW_meas)).prodMk
        (measurable_tailNetwork B))
  have hT_law : HasLaw T ((expMeasure R).prod ((competingExpResidualLaw rB e₀).prod P))
      (P[|S₀]) := by
    have hT_ae : AEMeasurable T (P[|S₀]) := by
      rw [_root_.ProbabilityTheory.cond]
      exact hT_meas.aemeasurable.restrict.smul_measure _
    refine ⟨hT_ae, ?_⟩
    ext A hA
    rw [Measure.map_apply_of_aemeasurable hT_ae hA]
    let f : ℝ → (B → ℝ) → StreamNetworkSample E → ℝ≥0∞ :=
      fun x z y ↦ A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞) (x, (z, y))
    have hf_meas : Measurable
        (fun p : (ℝ × (B → ℝ)) × StreamNetworkSample E ↦ f p.1.1 p.1.2 p.2) := by
      have hreassoc : Measurable
          (fun p : (ℝ × (B → ℝ)) × StreamNetworkSample E ↦ (p.1.1, (p.1.2, p.2))) :=
        measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      exact (measurable_const.indicator hA).comp hreassoc
    have hdis := lintegral_competingExp_prod hrB hindepW hlawW e₀ (measurable_tailNetwork B)
      hindep_W_tail hf_meas
    rw [htail_mp.map_eq, ← measure_expArgmin_eq hrB hindepW hlawW e₀, hR_eq] at hdis
    change ∫⁻ ω in S₀, (T ⁻¹' A).indicator (1 : StreamNetworkSample E → ℝ≥0∞) ω ∂P =
      P S₀ * ∫⁻ x, ∫⁻ z, ∫⁻ y,
        A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞) (x, (z, y))
        ∂P ∂(competingExpResidualLaw rB e₀) ∂(expMeasure R) at hdis
    rw [lintegral_indicator (hT_meas hA)] at hdis
    simp only [Pi.one_apply, setLIntegral_one] at hdis
    have hres_eq : (P.restrict S₀) (T ⁻¹' A) = P (S₀ ∩ T ⁻¹' A) := by
      rw [Measure.restrict_apply (hT_meas hA), Set.inter_comm]
    rw [hres_eq] at hdis
    rw [_root_.ProbabilityTheory.cond, smul_apply, smul_eq_mul, hres_eq, hdis,
      ← mul_assoc, ENNReal.inv_mul_cancel hS₀_pos hS₀_top, one_mul]
    have hprod_int :
        (∫⁻ x, ∫⁻ z, ∫⁻ y,
          A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞) (x, (z, y))
          ∂P ∂(competingExpResidualLaw rB e₀) ∂(expMeasure R)) =
          ((expMeasure R).prod ((competingExpResidualLaw rB e₀).prod P)) A := by
      have hind_meas : Measurable
          (A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞)) :=
        measurable_const.indicator hA
      have hinner : ∀ x : ℝ,
          (∫⁻ z, ∫⁻ y,
            A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞) (x, (z, y))
            ∂P ∂(competingExpResidualLaw rB e₀)) =
            ∫⁻ p : (B → ℝ) × StreamNetworkSample E,
              A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞) (x, p)
              ∂((competingExpResidualLaw rB e₀).prod P) := fun x ↦
        (lintegral_prod
          (fun p : (B → ℝ) × StreamNetworkSample E ↦
            A.indicator (1 : (ℝ × (B → ℝ) × StreamNetworkSample E) → ℝ≥0∞) (x, p))
          (hind_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      simp_rw [hinner]
      rw [← lintegral_prod _ hind_meas.aemeasurable, lintegral_indicator hA]
      simp
    exact hprod_int
  let Ψ : ℝ × ((B → ℝ) × StreamNetworkSample E) → ℝ × StreamNetworkSample E :=
    fun q ↦ (q.1, restartCombine r B e₀ q.1 q.2.1 q.2.2)
  have hΨ_mp : MeasurePreserving Ψ
      ((expMeasure R).prod ((competingExpResidualLaw rB e₀).prod P))
      ((expMeasure R).prod P) :=
    measurePreserving_prod_fiber (measurable_restartCombine r B e₀)
      (measurePreserving_restartCombine_fiber r B hr e₀)
  have hΨT_law : HasLaw (Ψ ∘ T) ((expMeasure R).prod P) (P[|S₀]) :=
    hΨ_mp.hasLaw.comp hT_law
  have hae_good_P : ∀ᵐ ω ∂P, ∀ e : E, (∀ k : ℕ, 0 < ω e k) ∧
      Tendsto (fun k ↦ arrival streamNNReal k (ω e)) atTop atTop := by
    refine ae_all_iff.mpr fun e ↦ ?_
    have h1 : ∀ᵐ w ∂poissonStreamMeasure, (∀ k : ℕ, 0 < w k) ∧
        Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop :=
      ae_pos_poissonStreamMeasure.and ae_tendsto_arrival_streamNNReal
    rw [← (hasLaw_eval_streamNetworkMeasure e).map_eq] at h1
    exact ae_of_ae_map (measurable_pi_apply e).aemeasurable h1
  have hae_cond : ∀ᵐ ω ∂(P[|S₀]),
      (∀ e : E, (∀ k : ℕ, 0 < ω e k) ∧
        Tendsto (fun k ↦ arrival streamNNReal k (ω e)) atTop atTop) ∧
      expArgmin W ω = e₀ ∧ (∀ j : B, j ≠ e₀ → W e₀ ω < W j ω) := by
    rw [ae_iff, _root_.ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    let S₀' : Set (StreamNetworkSample E) := {ω | ∀ j : B, j ≠ e₀ → W e₀ ω < W j ω}
    have hS₀'_meas : MeasurableSet S₀' := by
      have hset : S₀' = ⋂ j : B, ⋂ (_ : j ≠ e₀), {ω | W e₀ ω < W j ω} := by
        ext ω
        simp [S₀']
      rw [hset]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hW_meas e₀) (hW_meas j)
    have hzero : (P.restrict S₀) {ω | ¬ ((∀ e : E, (∀ k : ℕ, 0 < ω e k) ∧
        Tendsto (fun k ↦ arrival streamNNReal k (ω e)) atTop atTop) ∧
        expArgmin W ω = e₀ ∧ (∀ j : B, j ≠ e₀ → W e₀ ω < W j ω))} = 0 := by
      rw [Measure.restrict_congr_set (ae_expArgmin_eq_iff hrB hindepW hlawW e₀), ← ae_iff]
      filter_upwards [ae_restrict_of_ae hae_good_P, ae_restrict_mem hS₀'_meas] with ω hgood hstrict
      exact ⟨hgood, expArgmin_eq_of_lt hstrict, hstrict⟩
    rw [hzero, mul_zero]
  refine hΨT_law.congr ?_
  filter_upwards [hae_cond] with ω ⟨hgood, hargmin, hstrict⟩
  simp only [Function.comp_apply, Ψ, T, Prod.mk.injEq, true_and]
  funext e
  have hmin_eq : expMin W ω = W e₀ ω := by
    rw [expMin_eq_apply_expArgmin W ω, hargmin]
  have hmin_pos : 0 < expMin W ω := by
    rw [hmin_eq]
    dsimp only [W]
    rw [firstArrival_eq_div_of_pos (hr e₀.1 e₀.2) (hgood e₀.1).1]
    exact div_pos ((hgood e₀.1).1 0) (hr e₀.1 e₀.2)
  by_cases he : e ∈ B
  · by_cases h0 : (⟨e, he⟩ : B) = e₀
    · simp only [restartCombine, he, ↓reduceDIte, h0, ↓reduceIte, tailNetwork, shiftNetwork_apply]
      have hrt_eq : r e * expMin W ω = ω e 0 := by
        rw [hmin_eq, show W e₀ ω = W ⟨e, he⟩ ω from congrArg (fun j ↦ W j ω) h0.symm]
        dsimp only [W]
        rw [firstArrival_eq_div_of_pos (hr e he) (hgood e).1]
        exact mul_div_cancel₀ _ (hr e he).ne'
      rw [hrt_eq]
      exact shiftStream_eq_tailStream_of_zero (hgood e).1 (hgood e).2
    · simp only [restartCombine, he, ↓reduceDIte, h0, ↓reduceIte, tailNetwork, shiftNetwork_apply]
      have hWe : W ⟨e, he⟩ ω = ω e 0 / r e :=
        firstArrival_eq_div_of_pos (hr e he) (hgood e).1
      have hlt : expMin W ω < ω e 0 / r e := by
        rw [← hWe, hmin_eq]
        exact hstrict ⟨e, he⟩ h0
      have hrt_lt : r e * expMin W ω < ω e 0 :=
        (lt_div_iff₀' (hr e he)).mp hlt
      have hrt_nonneg : 0 ≤ r e * expMin W ω :=
        mul_nonneg (hr e he).le hmin_pos.le
      have hnn_lt : ((Real.toNNReal (r e * expMin W ω) : ℝ≥0) : ℝ) < ω e 0 := by
        rwa [Real.coe_toNNReal _ hrt_nonneg]
      rw [shiftStream_of_lt_zero (hgood e).1 hnn_lt, Real.coe_toNNReal _ hrt_nonneg]
      congr 1
      rw [hWe]
      field_simp [(hr e he).ne']
  · simp [restartCombine, he, tailNetwork, shiftNetwork_apply]

/-- Conditional on edge `e₀ : B` winning the race among `W e ω = firstArrival r e.1 ω` (`e : B`),
the shifted clock network `shiftNetwork r (expMin W ω) ω` has law `streamNetworkMeasure E`. -/
theorem hasLaw_cond_shiftNetwork
    {E : Type*} [Countable E]
    (r : E → ℝ) (B : Finset E) (hB : B.Nonempty) (hr : ∀ e ∈ B, 0 < r e) (e₀ : B) :
    let _ : Nonempty B := hB.coe_sort
    let W : B → StreamNetworkSample E → ℝ := fun e ω ↦ firstArrival r e.1 ω
    HasLaw (fun ω ↦ shiftNetwork r (expMin W ω) ω)
      (streamNetworkMeasure E)
      ((streamNetworkMeasure E)[|{ω | expArgmin W ω = e₀}]) := by
  intro _ _
  have hR_pos : 0 < ∑ e ∈ B, r e := Finset.sum_pos hr hB
  have hprob_R : IsProbabilityMeasure (expMeasure (∑ e ∈ B, r e)) :=
    isProbabilityMeasure_expMeasure hR_pos
  exact measurePreserving_snd.hasLaw.comp
    (hasLaw_cond_firstArrival_prod_shiftNetwork r B hB hr e₀)

/-- Conditional on edge `e₀ : B` winning the race among `W e ω = firstArrival r e.1 ω` (`e : B`),
the winning time `expMin W` and shifted clock network `shiftNetwork r (expMin W ω) ω` are
independent. -/
theorem indepFun_cond_firstArrival_shiftNetwork
    {E : Type*} [Countable E]
    (r : E → ℝ) (B : Finset E) (hB : B.Nonempty) (hr : ∀ e ∈ B, 0 < r e) (e₀ : B) :
    let _ : Nonempty B := hB.coe_sort
    let W : B → StreamNetworkSample E → ℝ := fun e ω ↦ firstArrival r e.1 ω
    IndepFun (expMin W) (fun ω ↦ shiftNetwork r (expMin W ω) ω)
      ((streamNetworkMeasure E)[|{ω | expArgmin W ω = e₀}]) := by
  intro _ W
  have hR_pos : 0 < ∑ e ∈ B, r e := Finset.sum_pos hr hB
  have hprob_R : IsProbabilityMeasure (expMeasure (∑ e ∈ B, r e)) :=
    isProbabilityMeasure_expMeasure hR_pos
  have hjoint := hasLaw_cond_firstArrival_prod_shiftNetwork r B hB hr e₀
  have hfst : HasLaw (expMin W) (expMeasure (∑ e ∈ B, r e))
      ((streamNetworkMeasure E)[|{ω | expArgmin W ω = e₀}]) :=
    measurePreserving_fst.hasLaw.comp hjoint
  have hsnd : HasLaw (fun ω ↦ shiftNetwork r (expMin W ω) ω) (streamNetworkMeasure E)
      ((streamNetworkMeasure E)[|{ω | expArgmin W ω = e₀}]) :=
    measurePreserving_snd.hasLaw.comp hjoint
  refine (indepFun_iff_map_prod_eq_prod_map_map hfst.aemeasurable hsnd.aemeasurable).mpr ?_
  rw [hfst.map_eq, hsnd.map_eq, hjoint.map_eq]

/-- Pathwise arrival-set correspondence under `shiftStream`: on a positive nonexplosive stream `w`
with rate `r > 0`, for any `0 ≤ t < τ`, the shifted stream has an arrival at `τ - t` if and only if
`w` has an arrival at `τ`. -/
theorem mem_range_streamArrival_shiftNetwork_iff {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    {r t τ : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hτ : t < τ) :
    (∃ k : ℕ, streamArrival r k (shiftStream (Real.toNNReal (r * t)) w) = τ - t) ↔
      ∃ j : ℕ, streamArrival r j w = τ := by
  let rt : ℝ≥0 := Real.toNNReal (r * t)
  have hrt : (rt : ℝ) = r * t := Real.coe_toNNReal (r * t) (mul_nonneg hr.le ht)
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨streamCount rt w + k, ?_⟩
    have hps := streamPartialSum_shiftStream hw rt k
    rw [hrt] at hps
    simp only [streamArrival_def, hr, ↓reduceIte] at hk ⊢
    rw [← hps, add_div, mul_div_cancel_left₀ _ hr.ne', hk, add_sub_cancel]
  · rintro ⟨j, hj⟩
    simp only [streamArrival_def, hr, ↓reduceIte] at hj
    rw [streamPartialSum_eq_sum_of_pos hpos (j + 1)] at hj
    have hj_ps : streamPartialSum (j + 1) w = r * τ := by
      rw [streamPartialSum_eq_sum_of_pos hpos (j + 1), ← hj]
      field_simp [hr.ne']
    have hgt_ps : (rt : ℝ) < streamPartialSum (j + 1) w := by
      rw [hrt, hj_ps]
      exact mul_lt_mul_of_pos_left hτ hr
    have hcj : streamCount rt w ≤ j := by
      by_contra hlt
      have hle := streamPartialSum_le_of_le_streamCount hw rt (Nat.succ_le_of_lt (not_le.mp hlt))
      linarith
    refine ⟨j - streamCount rt w, ?_⟩
    have hps := streamPartialSum_shiftStream hw rt (j - streamCount rt w)
    have hidx : streamCount rt w + (j - streamCount rt w) + 1 = j + 1 := by omega
    rw [hidx, hrt] at hps
    simp only [streamArrival_def, hr, ↓reduceIte]
    have hdiff : streamPartialSum (j - streamCount rt w + 1) (shiftStream rt w) = r * (τ - t) := by
      linarith
    rw [hdiff, mul_div_cancel_left₀ _ hr.ne']

/-- Pathwise arrival-set correspondence when shifting by the stream's own first arrival
`streamArrival r 0 w`: for any `τ > streamArrival r 0 w`, the shifted stream has an arrival at
`τ - streamArrival r 0 w` if and only if `w` has an arrival at `τ`. -/
theorem mem_range_streamArrival_shiftNetwork_self_iff {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    {r τ : ℝ} (hr : 0 < r) (hτ : streamArrival r 0 w < τ) :
    (∃ k : ℕ, streamArrival r k
        (shiftStream (Real.toNNReal (r * streamArrival r 0 w)) w) =
      τ - streamArrival r 0 w) ↔
      ∃ j : ℕ, streamArrival r j w = τ := by
  have h0_nonneg : 0 ≤ streamArrival r 0 w := by
    rw [streamArrival_def, ite_eq_left hr, streamPartialSum_eq_sum_of_pos hpos 1,
      Finset.sum_range_one]
    exact div_nonneg (hpos 0).le hr.le
  exact mem_range_streamArrival_shiftNetwork_iff hpos hw hr h0_nonneg hτ

end NetworkRestart

end PaperLib.ProbabilityTheory
