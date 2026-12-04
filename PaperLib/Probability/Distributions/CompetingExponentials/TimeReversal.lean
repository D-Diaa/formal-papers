module

public import PaperLib.Probability.Distributions.CompetingExponentials.Restart
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exact Finite-Horizon Time Reversal of Poisson Streams and Networks

This module establishes exact finite-horizon time-reversal invariance for a single unit-rate
Poisson inter-arrival stream (`poissonStreamMeasure`) and for independent networks of unit-rate
Poisson clock streams (`PaperLib.ProbabilityTheory.streamNetworkMeasure E`):

1. **Single-stream time reversal (`PaperLib.ProbabilityTheory.reverseStream`)**:
   given a unit-rate horizon `u : ℝ≥0` and inter-arrival sequence `w : ℕ → ℝ` with
   `N = streamCount u w` arrivals in `[0, u]`, `reverseStream u w` leaves `w` unchanged when
   `N = 0` and reverses the arrival configuration in `[0, u]` when `N ≥ 1` while keeping all
   arrivals strictly after `u` fixed.
2. **Measure preservation (`PaperLib.ProbabilityTheory.measurePreserving_reverseStream`)**:
   partitioning up to a `poissonStreamMeasure`-null set by `N = streamCount u w` and splitting
   `ℕ → ℝ ≃ᵐ (Fin (N + 1) → ℝ) × (ℕ → ℝ)` reduces measure preservation on `{N ≥ 1}` to an
   explicit affine involution `Φ_N` on `Fin (N + 1) → ℝ` with `|(LinearMap.det L_N)⁻¹| = 1`
   preserving the coordinate sum and the open region `U_N`.
3. **Pathwise arrival reversal**
   (`PaperLib.ProbabilityTheory.mem_range_streamArrival_reverseStream_iff`):
   on positive nonexplosive streams, the rate-`r` arrivals of
   `reverseStream (Real.toNNReal (r * t)) w` in `[0, t]` are the reflections `t - τ` of the
   arrivals of `w` in `[0, t]`.
4. **Network time reversal (`PaperLib.ProbabilityTheory.reverseNetwork`,
   `PaperLib.ProbabilityTheory.measurePreserving_reverseNetwork`)**:
   coordinatewise rate-scaled time reversal preserves `streamNetworkMeasure E` for every `E`.

All results are proved from first principles under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.reverseStream`:
  finite-horizon time reversal of a real inter-arrival stream on `[0, u]`.
* `PaperLib.ProbabilityTheory.reverseNetwork`:
  coordinatewise finite-horizon time reversal of a network clock sample over `[0, t]`.

## Main results

* `PaperLib.ProbabilityTheory.reverseStream_def`,
  `PaperLib.ProbabilityTheory.reverseStream_apply`,
  `PaperLib.ProbabilityTheory.measurable_reverseStream`,
  `PaperLib.ProbabilityTheory.streamCount_reverseStream`,
  `PaperLib.ProbabilityTheory.reverseStream_reverseStream`,
  `PaperLib.ProbabilityTheory.ae_noArrivalAt_poissonStreamMeasure`,
  `PaperLib.ProbabilityTheory.mem_range_streamArrival_reverseStream_iff`:
  measurability, arrival-count preservation, involutivity, and reflected arrival correspondence for
  single-stream time reversal.
* `PaperLib.ProbabilityTheory.measurePreserving_reverseStream`:
  finite-horizon time-reversal invariance of `poissonStreamMeasure`.
* `PaperLib.ProbabilityTheory.reverseNetwork_def`,
  `PaperLib.ProbabilityTheory.reverseNetwork_apply`,
  `PaperLib.ProbabilityTheory.measurable_reverseNetwork`,
  `PaperLib.ProbabilityTheory.measurePreserving_reverseNetwork`,
  `PaperLib.ProbabilityTheory.mem_range_streamArrival_reverseNetwork_iff`:
  measurability, time-reversal invariance of `streamNetworkMeasure E`, and edgewise arrival
  correspondence for networks of Poisson clock streams.

## References

* P. Brémaud, *Point Processes and Queues*, Springer, 1981,
  DOI: 10.1007/978-1-4684-9477-8.
* J. F. C. Kingman, *Poisson Processes*, Oxford University Press, 1992,
  DOI: 10.1093/oso/9780198536932.001.0001.
* T. M. Liggett, *Interacting Particle Systems*, Springer, 1985,
  DOI: 10.1007/978-1-4613-8542-4.
* E. Reich, *Waiting times when queues are in tandem*, Ann. Math. Statist. **28** (1957), no. 3,
  768–773, DOI: 10.1214/aoms/1177706889.
* S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov process*,
  Jpn. J. Math. **34** (1964), 53–70, DOI: 10.4099/jjm1924.34.0_53.

## Tags

Poisson process, time reversal, competing exponentials, clock network, measure preservation
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Single-Stream Time Reversal and Pathwise Arrival Correspondence -/

section SingleStream

/-- Finite-horizon time reversal of a real inter-arrival stream `w : ℕ → ℝ` on `[0, u]`,
reversing the `N = streamCount u w` arrivals in `[0, u]` when `N ≥ 1` and leaving all arrivals
strictly after `u` unchanged. -/
def reverseStream (u : ℝ≥0) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if streamCount u w = 0 then w j
  else if j = 0 then (u : ℝ) - streamPartialSum (streamCount u w) w
  else if j < streamCount u w then w (streamCount u w - j)
  else if j = streamCount u w then
    w 0 + (streamPartialSum (streamCount u w + 1) w - (u : ℝ))
  else w j

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.reverseStream`. -/
theorem reverseStream_def (u : ℝ≥0) (w : ℕ → ℝ) :
    reverseStream u w = fun j ↦
      if streamCount u w = 0 then w j
      else if j = 0 then (u : ℝ) - streamPartialSum (streamCount u w) w
      else if j < streamCount u w then w (streamCount u w - j)
      else if j = streamCount u w then
        w 0 + (streamPartialSum (streamCount u w + 1) w - (u : ℝ))
      else w j :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.reverseStream`. -/
@[grind =]
theorem reverseStream_apply (u : ℝ≥0) (w : ℕ → ℝ) (j : ℕ) :
    reverseStream u w j =
      if streamCount u w = 0 then w j
      else if j = 0 then (u : ℝ) - streamPartialSum (streamCount u w) w
      else if j < streamCount u w then w (streamCount u w - j)
      else if j = streamCount u w then
        w 0 + (streamPartialSum (streamCount u w + 1) w - (u : ℝ))
      else w j :=
  (rfl)

private lemma reverseStream_of_count_zero {u : ℝ≥0} {w : ℕ → ℝ} (h0 : streamCount u w = 0)
    (j : ℕ) : reverseStream u w j = w j := by rw [reverseStream_apply, ite_eq_left h0]

private lemma reverseStream_zero_of_count_pos {u : ℝ≥0} {w : ℕ → ℝ} (h0 : streamCount u w ≠ 0) :
    reverseStream u w 0 = (u : ℝ) - streamPartialSum (streamCount u w) w := by
  rw [reverseStream_apply]; split_ifs <;> first | rfl | omega

private lemma reverseStream_of_lt {u : ℝ≥0} {w : ℕ → ℝ} {j : ℕ} (hj0 : j ≠ 0)
    (hjN : j < streamCount u w) : reverseStream u w j = w (streamCount u w - j) := by
  rw [reverseStream_apply]; split_ifs <;> first | rfl | omega

private lemma reverseStream_last_of_count_pos {u : ℝ≥0} {w : ℕ → ℝ} (h0 : streamCount u w ≠ 0) :
    reverseStream u w (streamCount u w) =
      w 0 + (streamPartialSum (streamCount u w + 1) w - (u : ℝ)) := by
  rw [reverseStream_apply]; split_ifs <;> first | rfl | omega

private lemma reverseStream_of_gt {u : ℝ≥0} {w : ℕ → ℝ} {j : ℕ} (hjN : streamCount u w < j) :
    reverseStream u w j = w j := by
  rw [reverseStream_apply]; split_ifs <;> first | rfl | omega

/-- Measurability of `PaperLib.ProbabilityTheory.reverseStream u`. -/
@[fun_prop]
theorem measurable_reverseStream (u : ℝ≥0) : Measurable (reverseStream u) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  let g : ℕ → (ℕ → ℝ) → ℝ := fun n w ↦
    if n = 0 then w j else if j = 0 then (u : ℝ) - streamPartialSum n w
    else if j < n then w (n - j)
    else if j = n then w 0 + (streamPartialSum (n + 1) w - (u : ℝ)) else w j
  have hg : ∀ n, Measurable (g n) := fun n ↦ by
    dsimp only [g]; split_ifs
    · exact measurable_pi_apply j
    · exact measurable_const.sub (measurable_streamPartialSum n)
    · exact measurable_pi_apply (n - j)
    · exact (measurable_pi_apply 0).add ((measurable_streamPartialSum (n + 1)).sub measurable_const)
    · exact measurable_pi_apply j
  intro s hs
  rw [show (fun w ↦ reverseStream u w j) ⁻¹' s = ⋃ n : ℕ, (streamCount u ⁻¹' {n} ∩ g n ⁻¹' s)
    from by
      ext w
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ⟨_, rfl, ?_⟩, fun ⟨n, hn, hw⟩ ↦ ?_⟩
      · rwa [reverseStream_apply] at hw
      · dsimp only [g] at hw
        rwa [reverseStream_apply, hn]]
  exact MeasurableSet.iUnion fun n ↦
    ((measurable_streamCount u) (measurableSet_singleton n)).inter (hg n hs)

private lemma streamPartialSum_eq_sum_of_pos {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k) (n : ℕ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, w k := by
  induction n with
  | zero => simp
  | succ n ih => rw [streamPartialSum_succ, Finset.sum_range_succ, ih, max_eq_left (hpos n).le]

private lemma strictMono_streamPartialSum_of_pos {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k) :
    StrictMono fun n ↦ streamPartialSum n w :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [streamPartialSum_succ, max_eq_left (hpos n).le]; exact lt_add_of_pos_right _ (hpos n)

private lemma nonneg_reverseStream {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (u : ℝ≥0) (j : ℕ) :
    0 ≤ reverseStream u w j := by
  by_cases h0 : streamCount u w = 0
  · rw [reverseStream_of_count_zero h0]; exact (hpos j).le
  · rcases lt_trichotomy j (streamCount u w) with hjN | rfl | hjN
    · by_cases hj0 : j = 0
      · subst hj0; rw [reverseStream_zero_of_count_pos h0]
        linarith [streamPartialSum_le_of_le_streamCount hw u le_rfl]
      · rw [reverseStream_of_lt hj0 hjN]; exact (hpos _).le
    · rw [reverseStream_last_of_count_pos h0]
      linarith [lt_streamPartialSum_of_streamCount_lt hw u (Nat.lt_succ_self (streamCount u w)),
        hpos 0]
    · rw [reverseStream_of_gt hjN]; exact (hpos j).le

private lemma streamPartialSum_reverseStream_of_lt {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (u : ℝ≥0) {k : ℕ}
    (hk : k < streamCount u w) :
    streamPartialSum (k + 1) (reverseStream u w) =
      (u : ℝ) - streamPartialSum (streamCount u w - k) w := by
  have hN0 : streamCount u w ≠ 0 := by omega
  induction k with
  | zero =>
    rw [streamPartialSum_succ, streamPartialSum_zero, zero_add,
      max_eq_left (nonneg_reverseStream hpos hw u 0), reverseStream_zero_of_count_pos hN0,
      Nat.sub_zero]
  | succ k ih =>
    rw [streamPartialSum_succ, ih (by omega), max_eq_left (nonneg_reverseStream hpos hw u (k + 1)),
      reverseStream_of_lt (Nat.succ_ne_zero k) hk,
      show streamCount u w - k = (streamCount u w - (k + 1)) + 1 by omega,
      streamPartialSum_succ, max_eq_left (hpos _).le]; ring

private lemma streamPartialSum_reverseStream_of_ge {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (u : ℝ≥0) {k : ℕ}
    (hk : streamCount u w ≤ k) :
    streamPartialSum (k + 1) (reverseStream u w) = streamPartialSum (k + 1) w := by
  induction k with
  | zero => rw [funext (reverseStream_of_count_zero (by omega) : ∀ j, reverseStream u w j = w j)]
  | succ k ih =>
    rcases hk.eq_or_lt with hEq | hlt
    · have hN0 : streamCount u w ≠ 0 := by omega
      have h1 := streamPartialSum_reverseStream_of_lt hpos hw u (by omega : k < streamCount u w)
      rw [show streamCount u w - k = 1 by omega, streamPartialSum_succ 0, streamPartialSum_zero,
        zero_add, max_eq_left (hpos 0).le] at h1
      rw [streamPartialSum_succ, h1, max_eq_left (nonneg_reverseStream hpos hw u (k + 1)), ← hEq,
        reverseStream_last_of_count_pos hN0]; ring
    · rw [streamPartialSum_succ, ih (by omega),
        max_eq_left (nonneg_reverseStream hpos hw u (k + 1)), reverseStream_of_gt hlt]
      conv_rhs => rw [streamPartialSum_succ, max_eq_left (hpos (k + 1)).le]

private lemma tendsto_arrival_reverseStream {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (u : ℝ≥0) :
    Tendsto (fun n ↦ arrival streamNNReal n (reverseStream u w)) atTop atTop := by
  refine hw.congr' (eventually_atTop.mpr ⟨streamCount u w + 1, fun n hn ↦ ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  ext; rw [arrival_streamNNReal_eq_streamPartialSum, arrival_streamNNReal_eq_streamPartialSum,
    streamPartialSum_reverseStream_of_ge hpos hw u (by omega)]

/-- Time reversal preserves the arrival count `streamCount u` on positive nonexplosive
streams. -/
theorem streamCount_reverseStream {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (u : ℝ≥0) :
    streamCount u (reverseStream u w) = streamCount u w := by
  generalize hN : streamCount u w = N
  refine (renewalCountNat_eq_iff (tendsto_arrival_reverseStream hpos hw u)).mpr ⟨?_, ?_⟩
  · change (arrival streamNNReal N (reverseStream u w) : ℝ) ≤ (u : ℝ)
    rw [arrival_streamNNReal_eq_streamPartialSum]
    cases N with
    | zero => rw [streamPartialSum_zero]; exact NNReal.coe_nonneg u
    | succ m =>
      rw [streamPartialSum_reverseStream_of_lt hpos hw u (by omega : m < streamCount u w),
        show streamCount u w - m = 1 by omega, streamPartialSum_succ 0,
        streamPartialSum_zero, zero_add, max_eq_left (hpos 0).le]
      linarith [hpos 0]
  · change (u : ℝ) < (arrival streamNNReal (N + 1) (reverseStream u w) : ℝ)
    rw [arrival_streamNNReal_eq_streamPartialSum,
      streamPartialSum_reverseStream_of_ge hpos hw u (by omega)]
    exact lt_streamPartialSum_of_streamCount_lt hw u (by omega : streamCount u w < N + 1)

/-- `reverseStream u` is an involution on positive nonexplosive streams. -/
theorem reverseStream_reverseStream {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (u : ℝ≥0) :
    reverseStream u (reverseStream u w) = w := by
  have hN : streamCount u (reverseStream u w) = streamCount u w :=
    streamCount_reverseStream hpos hw u
  funext j
  by_cases h0 : streamCount u w = 0
  · rw [reverseStream_of_count_zero (hN.trans h0), reverseStream_of_count_zero h0]
  · have hy0 : streamCount u (reverseStream u w) ≠ 0 := hN ▸ h0
    rcases lt_trichotomy j (streamCount u w) with hjN | rfl | hjN
    · by_cases hj0 : j = 0
      · subst hj0
        have h1 := streamPartialSum_reverseStream_of_lt hpos hw u
          (by omega : streamCount u w - 1 < streamCount u w)
        rw [show streamCount u w - 1 + 1 = streamCount u w by omega,
          show streamCount u w - (streamCount u w - 1) = 1 by omega, streamPartialSum_succ 0,
          streamPartialSum_zero, zero_add, max_eq_left (hpos 0).le] at h1
        rw [reverseStream_zero_of_count_pos hy0, hN, h1]; ring
      · rw [reverseStream_of_lt hj0 (hN ▸ hjN), hN,
          reverseStream_of_lt (by omega) (by omega),
          show streamCount u w - (streamCount u w - j) = j by omega]
    · rw [← hN, reverseStream_last_of_count_pos hy0, hN,
        streamPartialSum_reverseStream_of_ge hpos hw u le_rfl,
        reverseStream_zero_of_count_pos h0, streamPartialSum_succ (streamCount u w),
        max_eq_left (hpos (streamCount u w)).le]; ring
    · rw [reverseStream_of_gt (hN ▸ hjN), reverseStream_of_gt hjN]

/-- Under `poissonStreamMeasure`, almost surely no partial sum hits `u : ℝ`. -/
theorem ae_noArrivalAt_poissonStreamMeasure (u : ℝ≥0) :
    ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, streamPartialSum (k + 1) w ≠ (u : ℝ) := by
  refine ae_all_iff.mpr fun k ↦ ?_
  rw [ae_iff, show {w : ℕ → ℝ | ¬ streamPartialSum (k + 1) w ≠ (u : ℝ)} =
      {w : ℕ → ℝ | streamArrival 1 k w = (u : ℝ)} from by ext w; simp [streamArrival_def]]
  exact poissonStreamMeasure_streamArrival_eq_zero one_pos k (u : ℝ)

/-- Pathwise arrival-set correspondence under `reverseStream`: on a positive nonexplosive stream
`w`, the rate-`r` arrival times of `reverseStream (Real.toNNReal (r * t)) w` in `[0, t]` are
precisely `t - τ` for the rate-`r` arrival times `τ` of `w` in `[0, t]`. -/
theorem mem_range_streamArrival_reverseStream_iff {w : ℕ → ℝ} (hpos : ∀ k, 0 < w k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) {r t τ : ℝ} (hr : 0 < r)
    (ht : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    (∃ k : ℕ, streamArrival r k (reverseStream (Real.toNNReal (r * t)) w) = τ) ↔
      (∃ k : ℕ, streamArrival r k w = t - τ) := by
  let u : ℝ≥0 := Real.toNNReal (r * t)
  have hu : (u : ℝ) = r * t := Real.coe_toNNReal (r * t) (mul_nonneg hr.le ht)
  have harr : ∀ (s : ℕ → ℝ) (k : ℕ), streamArrival r k s = streamPartialSum (k + 1) s / r :=
    fun s k ↦ by rw [streamArrival_def, ite_eq_left hr]
  set N := streamCount u w
  change (∃ k : ℕ, streamArrival r k (reverseStream u w) = τ) ↔
    (∃ k : ℕ, streamArrival r k w = t - τ)
  constructor
  · rintro ⟨k, hk⟩
    rw [harr] at hk
    have hk_ps : streamPartialSum (k + 1) (reverseStream u w) = r * τ := by
      rw [← hk]; field_simp [hr.ne']
    by_cases hkN : k < N
    · refine ⟨N - 1 - k, ?_⟩
      have h1 := streamPartialSum_reverseStream_of_lt hpos hw u hkN
      rw [show N - k = (N - 1 - k) + 1 by omega, hk_ps, hu] at h1
      rw [harr, show streamPartialSum ((N - 1 - k) + 1) w = r * (t - τ) by linarith,
        mul_div_cancel_left₀ _ hr.ne']
    · have h2 := streamPartialSum_reverseStream_of_ge hpos hw u (not_lt.mp hkN)
      have hlt := lt_streamPartialSum_of_streamCount_lt hw u (by omega : N < k + 1)
      rw [← h2, hk_ps, hu] at hlt; linarith [lt_of_mul_lt_mul_left hlt hr.le]
  · rintro ⟨j, hj⟩
    rw [harr] at hj
    have hj_ps : streamPartialSum (j + 1) w = r * (t - τ) := by
      rw [← hj]; field_simp [hr.ne']
    by_cases hjN : j < N
    · refine ⟨N - 1 - j, ?_⟩
      have h1 := streamPartialSum_reverseStream_of_lt hpos hw u (by omega : N - 1 - j < N)
      rw [show N - (N - 1 - j) = j + 1 by omega, hj_ps, hu] at h1
      rw [harr, h1, show r * t - r * (t - τ) = r * τ by ring, mul_div_cancel_left₀ _ hr.ne']
    · have hlt := lt_streamPartialSum_of_streamCount_lt hw u (by omega : N < j + 1)
      rw [hj_ps, hu] at hlt; linarith [lt_of_mul_lt_mul_left hlt hr.le]

end SingleStream

/-! ### 2. Affine Involution on Finite Prefixes and Measure Preservation -/

section MeasurePreserving

private lemma fin_last_ne_zero (n : ℕ) : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) :=
  Fin.ext_iff.ne.mpr (Nat.succ_ne_zero n)

private lemma fin_mid_ne_zero (n : ℕ) (k : Fin n) : k.succ.castSucc ≠ (0 : Fin (n + 2)) :=
  Fin.ext_iff.ne.mpr (Nat.succ_ne_zero k.val)

private lemma fin_mid_ne_last (n : ℕ) (k : Fin n) : k.succ.castSucc ≠ Fin.last (n + 1) :=
  Fin.ext_iff.ne.mpr (by change k.val + 1 ≠ n + 1; omega)

private def revConst (u : ℝ≥0) (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  if j = 0 then (u : ℝ) else if j = Fin.last (n + 1) then -(u : ℝ) else 0

private def revLinear (n : ℕ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun x j :=
    if j = 0 then - ∑ i : Fin (n + 1), x i.castSucc
    else if j = Fin.last (n + 1) then x 0 + ∑ i : Fin (n + 2), x i
    else x ⟨n + 1 - j.val, by omega⟩
  map_add' x y := by
    ext j; dsimp only [Pi.add_apply]; split_ifs <;> simp [Finset.sum_add_distrib] <;> ring
  map_smul' a x := by
    ext j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> [simp [Finset.mul_sum]; simp [Finset.mul_sum, mul_add]; rfl]

private lemma revLinear_zero (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revLinear n x 0 = - ∑ i : Fin (n + 1), x i.castSucc := rfl

private lemma revLinear_last (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revLinear n x (Fin.last (n + 1)) = x 0 + ∑ i : Fin (n + 2), x i := by
  dsimp only [revLinear, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h1 (fin_last_ne_zero n) | exact absurd rfl h2

private lemma revLinear_mid (n : ℕ) (x : Fin (n + 2) → ℝ) (k : Fin n) :
    revLinear n x k.succ.castSucc = x ⟨n - k.val, by omega⟩ := by
  dsimp only [revLinear, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1 h2
  · exact absurd h1 (fin_mid_ne_zero n k)
  · exact absurd h2 (fin_mid_ne_last n k)
  · exact congrArg x (Fin.ext (by change n + 1 - (k.val + 1) = n - k.val; omega))

private lemma sum_mid_rev (n : ℕ) (x : Fin (n + 2) → ℝ) :
    (∑ k : Fin n, x ⟨n - k.val, by omega⟩) = ∑ k : Fin n, x k.succ.castSucc := by
  have hfn : (fun k : Fin n ↦ x ⟨n - k.val, by omega⟩) =
      fun k : Fin n ↦ x (Fin.revPerm k).succ.castSucc := by
    funext k; exact congrArg x (Fin.ext (by simp [Fin.revPerm]; omega))
  rw [hfn]; exact Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ x k.succ.castSucc)

private lemma sum_revLinear (n : ℕ) (x : Fin (n + 2) → ℝ) :
    ∑ j : Fin (n + 2), revLinear n x j = ∑ i : Fin (n + 2), x i := by
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, revLinear_zero, hlast, revLinear_last]
  simp_rw [Fin.succ_castSucc, revLinear_mid, sum_mid_rev]
  rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦ x i.castSucc), Fin.castSucc_zero]; ring

private lemma prefixSum_revLinear (n : ℕ) (x : Fin (n + 2) → ℝ) :
    ∑ j : Fin (n + 1), revLinear n x j.castSucc = - x 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
  rw [h0, revLinear_zero]; simp_rw [revLinear_mid, sum_mid_rev]
  rw [Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦ x i.castSucc), h0]; ring

private lemma revLinear_invol (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revLinear n (revLinear n x) = x := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [revLinear_zero, prefixSum_revLinear, neg_neg]
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · rw [Fin.succ_castSucc, revLinear_mid]
      have hk_rev : (⟨n - k.val, by omega⟩ : Fin (n + 2)) = (Fin.revPerm k).succ.castSucc :=
        Fin.ext (by simp [Fin.revPerm]; omega)
      rw [hk_rev, revLinear_mid]; exact congrArg x (Fin.ext (by simp [Fin.revPerm]; omega))
    · have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hlast, revLinear_last, revLinear_zero, sum_revLinear, Fin.sum_univ_castSucc (f := x)]
      ring

private def revLinearEquiv (n : ℕ) : (Fin (n + 2) → ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toLinearMap := revLinear n
  invFun := revLinear n
  left_inv := revLinear_invol n
  right_inv := revLinear_invol n

private lemma abs_det_revLinear (n : ℕ) : |(LinearMap.det (revLinear n))⁻¹| = 1 := by
  have hcomp : revLinear n ∘ₗ revLinear n = LinearMap.id := LinearMap.ext (revLinear_invol n)
  have hdet_sq : LinearMap.det (revLinear n) * LinearMap.det (revLinear n) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  rcases mul_self_eq_one_iff.mp hdet_sq with h1 | h1 <;> simp [h1]

private def revAffine (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  revConst u n + revLinear n x

private lemma revConst_last (u : ℝ≥0) (n : ℕ) :
    revConst u n (Fin.last (n + 1)) = -(u : ℝ) := by
  dsimp only [revConst]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h1 (fin_last_ne_zero n) | exact absurd rfl h2

private lemma revConst_mid (u : ℝ≥0) (n : ℕ) (k : Fin n) :
    revConst u n k.succ.castSucc = 0 := by
  dsimp only [revConst]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h1 (fin_mid_ne_zero n k) |
    exact absurd h2 (fin_mid_ne_last n k)

private lemma sum_revConst (u : ℝ≥0) (n : ℕ) : ∑ j : Fin (n + 2), revConst u n j = 0 := by
  have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  have h0 : revConst u n 0 = (u : ℝ) := rfl
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hlast, h0, revConst_last]
  simp_rw [Fin.succ_castSucc, revConst_mid]; simp only [Finset.sum_const_zero]; ring

private lemma prefixSum_revConst (u : ℝ≥0) (n : ℕ) :
    ∑ j : Fin (n + 1), revConst u n j.castSucc = (u : ℝ) := by
  have hc0 : revConst u n 0 = (u : ℝ) := rfl
  rw [Fin.sum_univ_succ, Fin.castSucc_zero, hc0]
  simp_rw [revConst_mid]; simp only [Finset.sum_const_zero, add_zero]

private lemma revLinear_revConst (u : ℝ≥0) (n : ℕ) :
    revLinear n (revConst u n) = - revConst u n := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [Pi.neg_apply, revLinear_zero, prefixSum_revConst]; rfl
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · rw [Fin.succ_castSucc, Pi.neg_apply, revLinear_mid, revConst_mid]
      have hk_rev : (⟨n - k.val, by omega⟩ : Fin (n + 2)) = (Fin.revPerm k).succ.castSucc :=
        Fin.ext (by simp [Fin.revPerm]; omega)
      rw [hk_rev, revConst_mid, neg_zero]
    · have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
      have hc0 : revConst u n 0 = (u : ℝ) := rfl
      rw [hlast, Pi.neg_apply, revLinear_last, sum_revConst, revConst_last, hc0]; ring

private lemma revAffine_invol (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revAffine u n (revAffine u n x) = x := by
  rw [revAffine, revAffine, map_add, revLinear_revConst, revLinear_invol]; abel

private lemma sum_revAffine (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    ∑ j : Fin (n + 2), revAffine u n x j = ∑ i : Fin (n + 2), x i := by
  simp_rw [revAffine, Pi.add_apply, Finset.sum_add_distrib, sum_revConst, sum_revLinear, zero_add]

private lemma prefixSum_revAffine (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    ∑ j : Fin (n + 1), (revAffine u n x) j.castSucc = (u : ℝ) - x 0 := by
  simp_rw [revAffine, Pi.add_apply, Finset.sum_add_distrib, prefixSum_revConst,
    prefixSum_revLinear, sub_eq_add_neg]

private lemma revAffine_zero (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revAffine u n x 0 = (u : ℝ) - ∑ i : Fin (n + 1), x i.castSucc := by
  have hc0 : revConst u n 0 = (u : ℝ) := rfl
  rw [revAffine, Pi.add_apply, revLinear_zero, hc0, sub_eq_add_neg]

private lemma revAffine_last (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revAffine u n x (Fin.last (n + 1)) = x 0 + (∑ i : Fin (n + 2), x i - (u : ℝ)) := by
  rw [revAffine, Pi.add_apply, revLinear_last, revConst_last]; ring

private lemma revAffine_mid (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) (k : Fin n) :
    revAffine u n x k.succ.castSucc = x ⟨n - k.val, by omega⟩ := by
  rw [revAffine, Pi.add_apply, revLinear_mid, revConst_mid, zero_add]

private def revPrefixSet (u : ℝ≥0) (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i : Fin (n + 1), x i.castSucc < (u : ℝ) ∧
    (u : ℝ) < ∑ i : Fin (n + 2), x i}

private lemma measurableSet_revPrefixSet (u : ℝ≥0) (n : ℕ) :
    MeasurableSet (revPrefixSet u n) := by
  rw [show revPrefixSet u n = (⋂ i : Fin (n + 2), {x : Fin (n + 2) → ℝ | 0 < x i}) ∩
      {x : Fin (n + 2) → ℝ | ∑ i : Fin (n + 1), x i.castSucc < (u : ℝ)} ∩
      {x : Fin (n + 2) → ℝ | (u : ℝ) < ∑ i : Fin (n + 2), x i} from by
    ext x; simp [revPrefixSet, and_assoc]]
  refine ((MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (measurableSet_lt
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i.castSucc) measurable_const)).inter
    (measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))

private lemma mem_revPrefixSet_revAffine_of_mem (u : ℝ≥0) (n : ℕ) {x : Fin (n + 2) → ℝ}
    (hx : x ∈ revPrefixSet u n) : revAffine u n x ∈ revPrefixSet u n := by
  rcases hx with ⟨hpos, hpre, htot⟩
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · rw [revAffine_zero]; linarith
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · rw [Fin.succ_castSucc, revAffine_mid]; exact hpos _
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [hlast, revAffine_last]; linarith [hpos 0]
  · rw [prefixSum_revAffine]; linarith [hpos 0]
  · rw [sum_revAffine]; exact htot

private lemma mem_revPrefixSet_revAffine_iff (u : ℝ≥0) (n : ℕ) (x : Fin (n + 2) → ℝ) :
    revAffine u n x ∈ revPrefixSet u n ↔ x ∈ revPrefixSet u n :=
  ⟨fun h ↦ by simpa [revAffine_invol] using mem_revPrefixSet_revAffine_of_mem u n h,
    mem_revPrefixSet_revAffine_of_mem u n⟩

private lemma measurePreserving_revAffine (u : ℝ≥0) (n : ℕ) :
    MeasurePreserving (revAffine u n)
      ((Measure.pi fun _ : Fin (n + 2) ↦ expMeasure 1).restrict (revPrefixSet u n))
      ((Measure.pi fun _ : Fin (n + 2) ↦ expMeasure 1).restrict (revPrefixSet u n)) := by
  classical
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  let μ₀ : Measure (Fin (n + 2) → ℝ) := Measure.pi fun _ : Fin (n + 2) ↦ expMeasure 1
  let U : Set (Fin (n + 2) → ℝ) := revPrefixSet u n
  have hU : MeasurableSet U := measurableSet_revPrefixSet u n
  let g : (Fin (n + 2) → ℝ) → ℝ≥0∞ :=
    fun x ↦ if x ∈ U then ENNReal.ofReal (Real.exp (- ∑ i : Fin (n + 2), x i)) else 0
  have hexp_eq : (expMeasure (1 : ℝ)) = (volume : Measure ℝ).withDensity (exponentialPDF 1) :=
    TauCeti.Probability.expMeasure_eq_withDensity 1
  let _ : SigmaFinite ((volume : Measure ℝ).withDensity (exponentialPDF 1)) := by
    rw [← hexp_eq]; infer_instance
  have hpi : μ₀ = (volume : Measure (Fin (n + 2) → ℝ)).withDensity
      fun x : Fin (n + 2) → ℝ ↦ ∏ i : Fin (n + 2), exponentialPDF 1 (x i) := by
    have h1 := TauCeti.pi_withDensity (fun _ : Fin (n + 2) ↦ (volume : Measure ℝ))
      (f := fun _ ↦ exponentialPDF 1)
      fun _ ↦ (measurable_exponentialPDFReal 1).ennreal_ofReal
    have hvol : (Measure.pi fun _ : Fin (n + 2) ↦ (volume : Measure ℝ)) =
        (volume : Measure (Fin (n + 2) → ℝ)) := volume_pi.symm
    simpa only [μ₀, hexp_eq, hvol] using h1
  have hrest : μ₀.restrict U = (volume : Measure (Fin (n + 2) → ℝ)).withDensity g := by
    rw [hpi, restrict_withDensity hU, ← withDensity_indicator hU]
    congr 1; funext x; by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; simp only [g, hx, ↓reduceIte]
      have hprod : (∏ i : Fin (n + 2), exponentialPDF 1 (x i)) =
          ∏ i : Fin (n + 2), ENNReal.ofReal (Real.exp (- x i)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [exponentialPDF_of_nonneg (hx.1 i).le]; simp
      rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le,
        ← Real.exp_sum, Finset.sum_neg_distrib]
    · rw [Set.indicator_of_notMem hx]; simp [g, hx]
  refine ⟨(continuous_const.add
    (revLinearEquiv n).toContinuousLinearEquiv.continuous).measurable, ?_⟩
  rw [hrest]
  have haff := Measure.map_affine_withDensity (volume : Measure (Fin (n + 2) → ℝ))
    (revLinearEquiv n).toContinuousLinearEquiv (revConst u n) g
  have hfn : revAffine u n = fun x ↦ revConst u n + (revLinearEquiv n).toContinuousLinearEquiv x :=
    rfl
  rw [hfn, haff]; congr 1; funext y
  have hdet : ENNReal.ofReal |(LinearMap.det ((revLinearEquiv n).toContinuousLinearEquiv :
        (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)))⁻¹| = 1 := by
    change ENNReal.ofReal |(LinearMap.det (revLinear n))⁻¹| = 1
    rw [abs_det_revLinear, ENNReal.ofReal_one]
  have harg : (revLinearEquiv n).toContinuousLinearEquiv.symm (y - revConst u n) =
      revAffine u n y := by
    change revLinear n (y - revConst u n) = revConst u n + revLinear n y
    rw [map_sub, revLinear_revConst]; abel
  rw [hdet, one_mul, harg]
  by_cases hy : y ∈ U
  · have hry : revAffine u n y ∈ U := (mem_revPrefixSet_revAffine_iff u n y).mpr hy
    simp only [g, hy, hry, ↓reduceIte, sum_revAffine]
  · have hry : revAffine u n y ∉ U := by rwa [mem_revPrefixSet_revAffine_iff u n y]
    simp [g, hy, hry]

end MeasurePreserving

/-! ### 3. Prefix/Tail Splitting and `measurePreserving_reverseStream` -/

section StreamMeasurePreserving

private def splitPrefixTail (N : ℕ) (w : ℕ → ℝ) : (Fin (N + 1) → ℝ) × (ℕ → ℝ) :=
  (fun i : Fin (N + 1) ↦ w i.val, fun k ↦ w (N + 1 + k))

private def joinPrefixTail (N : ℕ) (p : (Fin (N + 1) → ℝ) × (ℕ → ℝ)) (n : ℕ) : ℝ :=
  if hn : n < N + 1 then p.1 ⟨n, hn⟩ else p.2 (n - (N + 1))

private def splitPrefixTailEquiv (N : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin (N + 1) → ℝ) × (ℕ → ℝ) where
  toEquiv :=
    { toFun := splitPrefixTail N
      invFun := joinPrefixTail N
      left_inv := fun w ↦ funext fun n ↦ by
        dsimp only [joinPrefixTail, splitPrefixTail]; split_ifs with hn
        · rfl
        · exact congrArg w (Nat.add_sub_cancel' (not_lt.mp hn))
      right_inv := fun ⟨x, y⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
        · dsimp only [splitPrefixTail, joinPrefixTail]; split_ifs with hi
          · rfl
          · exact absurd i.isLt hi
        · dsimp only [splitPrefixTail, joinPrefixTail]; split_ifs with hk
          · omega
          · exact congrArg y (Nat.add_sub_cancel_left _ _) }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (N + 1 + k))
  measurable_invFun := measurable_pi_iff.mpr fun n ↦ by
    change Measurable fun p : (Fin (N + 1) → ℝ) × (ℕ → ℝ) ↦ joinPrefixTail N p n
    by_cases hn : n < N + 1
    · rw [show (fun p : (Fin (N + 1) → ℝ) × (ℕ → ℝ) ↦ joinPrefixTail N p n) =
        fun p ↦ p.1 (⟨n, hn⟩ : Fin (N + 1)) from funext fun _ ↦ dite_eq_left hn]
      exact (measurable_pi_apply (⟨n, hn⟩ : Fin (N + 1))).comp measurable_fst
    · rw [show (fun p : (Fin (N + 1) → ℝ) × (ℕ → ℝ) ↦ joinPrefixTail N p n) =
        fun p ↦ p.2 (n - (N + 1)) from funext fun _ ↦ dite_eq_right hn]
      exact (measurable_pi_apply (n - (N + 1))).comp measurable_snd

private lemma measurePreserving_splitPrefixTail (N : ℕ) :
    MeasurePreserving (splitPrefixTailEquiv N) poissonStreamMeasure
      ((Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1).prod poissonStreamMeasure) := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  induction N with
  | zero =>
    let e0 := (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm
    have he0 : MeasurePreserving (Prod.map e0 id) ((expMeasure 1).prod poissonStreamMeasure)
        ((Measure.pi fun _ : Fin 1 ↦ expMeasure 1).prod poissonStreamMeasure) :=
      ((measurePreserving_piUnique (fun _ : Fin 1 ↦ expMeasure 1)).symm _).prod
        (MeasurePreserving.id poissonStreamMeasure)
    have hcomp : (splitPrefixTailEquiv 0 : (ℕ → ℝ) → (Fin 1 → ℝ) × (ℕ → ℝ)) =
        fun w ↦ Prod.map e0 id (w 0, tailStream w) := by
      funext w; refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
      · rw [Fin.eq_zero i]; rfl
      · change w (0 + 1 + k) = tailStream w k
        rw [tailStream_apply, Nat.zero_add, Nat.add_comm]
    rw [hcomp]; exact he0.comp measurePreserving_splitHeadTail
  | succ N ih =>
    let e1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) ↦ ℝ) 0).symm
    have he1 : MeasurePreserving e1
        ((expMeasure 1).prod (Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1))
        (Measure.pi fun _ : Fin (N + 2) ↦ expMeasure 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 2) ↦ expMeasure 1) 0).symm _
    have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc :
          (ℝ × (Fin (N + 1) → ℝ)) × (ℕ → ℝ) ≃ᵐ ℝ × ((Fin (N + 1) → ℝ) × (ℕ → ℝ))).symm
        ((expMeasure 1).prod ((Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1).prod
          poissonStreamMeasure))
        (((expMeasure 1).prod (Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1)).prod
          poissonStreamMeasure) :=
      (measurePreserving_prodAssoc (expMeasure 1)
        (Measure.pi fun _ : Fin (N + 1) ↦ expMeasure 1) poissonStreamMeasure).symm
    have hcomp : (splitPrefixTailEquiv (N + 1) : (ℕ → ℝ) → (Fin (N + 2) → ℝ) × (ℕ → ℝ)) =
        fun w ↦ Prod.map e1 id (MeasurableEquiv.prodAssoc.symm
          (w 0, splitPrefixTailEquiv N (tailStream w))) := by
      funext w; refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
      · change w i.val = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 2) ↦ ℝ) 0).symm
            (w 0, fun j : Fin (N + 1) ↦ tailStream w j.val) i
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        induction i using Fin.cases with
        | zero => rfl
        | succ j => simp [Fin.cons_succ, tailStream_apply]
      · change w (N + 1 + 1 + k) = tailStream w (N + 1 + k)
        rw [tailStream_apply, Nat.add_assoc (N + 1) 1 k, Nat.add_comm 1 k, ← Nat.add_assoc]
    rw [hcomp]
    exact ((he1.prod (MeasurePreserving.id poissonStreamMeasure)).comp
      (hassoc.comp (((MeasurePreserving.id (expMeasure 1)).prod ih).comp
        measurePreserving_splitHeadTail)))

private def goodStreamSet (u : ℝ≥0) : Set (ℕ → ℝ) :=
  {w | (∀ k, 0 < w k) ∧ Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop ∧
    ∀ k, streamPartialSum (k + 1) w ≠ (u : ℝ)}

private lemma measurableSet_goodStreamSet (u : ℝ≥0) : MeasurableSet (goodStreamSet u) := by
  rw [show goodStreamSet u = (⋂ k : ℕ, {w : ℕ → ℝ | 0 < w k}) ∩
      {w : ℕ → ℝ | Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop} ∩
      (⋂ k : ℕ, {w : ℕ → ℝ | streamPartialSum (k + 1) w ≠ (u : ℝ)}) from by
    ext w; simp [goodStreamSet, and_assoc]]
  exact ((MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
      (measurable_pi_apply k)).inter
    (measurableSet_tendsto atTop (measurable_arrival measurable_streamNNReal))).inter
    (MeasurableSet.iInter fun k ↦
      (measurableSet_eq_fun (measurable_streamPartialSum (k + 1)) measurable_const).compl)

private def goodTailSet : Set (ℕ → ℝ) :=
  {y | (∀ m, 0 < y m) ∧ Tendsto (fun m ↦ arrival streamNNReal m y) atTop atTop}

private lemma measurableSet_goodTailSet : MeasurableSet goodTailSet := by
  rw [show goodTailSet = (⋂ m : ℕ, {y : ℕ → ℝ | 0 < y m}) ∩
      {y : ℕ → ℝ | Tendsto (fun m ↦ arrival streamNNReal m y) atTop atTop} from by
    ext y; simp [goodTailSet]]
  exact (MeasurableSet.iInter fun m ↦ measurableSet_lt measurable_const
    (measurable_pi_apply m)).inter
    (measurableSet_tendsto atTop (measurable_arrival measurable_streamNNReal))

private lemma streamPartialSum_joinPrefixTail_of_le {N : ℕ} {x : Fin (N + 1) → ℝ} {y : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) {m : ℕ} (hm : m ≤ N + 1) :
    streamPartialSum m (joinPrefixTail N (x, y)) = ∑ i : Fin m, x ⟨i.val, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [streamPartialSum_succ, ih (by omega), Fin.sum_univ_castSucc,
      show joinPrefixTail N (x, y) m = x ⟨m, hm⟩ from dite_eq_left hm,
      max_eq_left (hx ⟨m, hm⟩).le]; rfl

private lemma arrival_joinPrefixTail_add {N : ℕ} {x : Fin (N + 1) → ℝ} {y : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ m, 0 < y m) (m : ℕ) :
    (arrival streamNNReal (N + 1 + m) (joinPrefixTail N (x, y)) : ℝ) =
      (∑ i : Fin (N + 1), x i) + (arrival streamNNReal m y : ℝ) := by
  rw [arrival_streamNNReal_eq_streamPartialSum, arrival_streamNNReal_eq_streamPartialSum]
  induction m with
  | zero => simpa using streamPartialSum_joinPrefixTail_of_le hx le_rfl
  | succ m ih =>
    rw [← Nat.add_assoc, streamPartialSum_succ, ih, streamPartialSum_succ,
      show joinPrefixTail N (x, y) (N + 1 + m) = y m from
        (dite_eq_right (by omega)).trans (congrArg y (Nat.add_sub_cancel_left _ _)),
      max_eq_left (hy m).le]; ring

private lemma joinPrefixTail_mem_goodStreamSet_inter_count_iff (u : ℝ≥0) (n : ℕ)
    (x : Fin (n + 2) → ℝ) (y : ℕ → ℝ) :
    joinPrefixTail (n + 1) (x, y) ∈ goodStreamSet u ∩ {w | streamCount u w = n + 1} ↔
      x ∈ revPrefixSet u n ∧ y ∈ goodTailSet := by
  let w := joinPrefixTail (n + 1) (x, y)
  constructor
  · rintro ⟨⟨hpos, hw_tend, hno⟩, hcnt⟩
    have hcnt' : streamCount u w = n + 1 := hcnt
    have hx : ∀ i : Fin (n + 2), 0 < x i := fun i ↦ by
      simpa [w, joinPrefixTail, i.isLt] using hpos i.val
    have hy : ∀ m : ℕ, 0 < y m := fun m ↦ by
      simpa [w, joinPrefixTail, show ¬ n + 2 + m < n + 2 by omega] using hpos (n + 2 + m)
    have hy_tend : Tendsto (fun m ↦ arrival streamNNReal m y) atTop atTop := by
      rw [tendsto_atTop_atTop] at hw_tend ⊢; intro b
      obtain ⟨M, hM⟩ := hw_tend (b + Real.toNNReal (∑ i : Fin (n + 2), x i))
      refine ⟨M, fun m hm ↦ ?_⟩
      have hle_real : ((b + Real.toNNReal (∑ i : Fin (n + 2), x i) : ℝ≥0) : ℝ) ≤
          (arrival streamNNReal (n + 2 + m) w : ℝ) := by exact_mod_cast hM (n + 2 + m) (by omega)
      rw [NNReal.coe_add, arrival_joinPrefixTail_add hx hy m,
        Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ (hx i).le)] at hle_real
      exact_mod_cast (by linarith : (b : ℝ) ≤ (arrival streamNNReal m y : ℝ))
    have hpre_lt : streamPartialSum (n + 1) w < (u : ℝ) :=
      lt_of_le_of_ne (streamPartialSum_le_of_le_streamCount hw_tend u (le_of_eq hcnt'.symm)) (hno n)
    have htot_lt : (u : ℝ) < streamPartialSum (n + 2) w :=
      lt_streamPartialSum_of_streamCount_lt hw_tend u (by omega : streamCount u w < n + 2)
    rw [streamPartialSum_joinPrefixTail_of_le hx (by omega)] at hpre_lt
    rw [streamPartialSum_joinPrefixTail_of_le hx le_rfl] at htot_lt
    exact ⟨⟨hx, hpre_lt, htot_lt⟩, ⟨hy, hy_tend⟩⟩
  · rintro ⟨⟨hx, hpre_lt, htot_lt⟩, ⟨hy, hy_tend⟩⟩
    have hpos : ∀ k, 0 < w k := fun k ↦ by
      by_cases hk : k < n + 2
      · simp [w, joinPrefixTail, hk, hx ⟨k, hk⟩]
      · simp [w, joinPrefixTail, hk, hy (k - (n + 2))]
    have hw_tend : Tendsto (fun m ↦ arrival streamNNReal m w) atTop atTop := by
      rw [tendsto_atTop_atTop] at hy_tend ⊢; intro b
      obtain ⟨M, hM⟩ := hy_tend b
      refine ⟨n + 2 + M, fun m hm ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = n + 2 + k := ⟨m - (n + 2), by omega⟩
      have hsum_x : 0 ≤ ∑ i : Fin (n + 2), x i := Finset.sum_nonneg fun i _ ↦ (hx i).le
      have hle_real : (b : ℝ) ≤ (arrival streamNNReal k y : ℝ) := by exact_mod_cast hM k (by omega)
      have hadd := arrival_joinPrefixTail_add hx hy k
      exact_mod_cast (by linarith : (b : ℝ) ≤ (arrival streamNNReal (n + 2 + k) w : ℝ))
    have hps1 : streamPartialSum (n + 1) w = ∑ i : Fin (n + 1), x i.castSucc :=
      streamPartialSum_joinPrefixTail_of_le hx (by omega)
    have hps2 : streamPartialSum (n + 2) w = ∑ i : Fin (n + 2), x i :=
      streamPartialSum_joinPrefixTail_of_le hx le_rfl
    have hcnt : streamCount u w = n + 1 := by
      refine (renewalCountNat_eq_iff hw_tend).mpr ⟨?_, ?_⟩
      · change (arrival streamNNReal (n + 1) w : ℝ) ≤ (u : ℝ)
        rw [arrival_streamNNReal_eq_streamPartialSum, hps1]; exact hpre_lt.le
      · change (u : ℝ) < (arrival streamNNReal (n + 2) w : ℝ)
        rw [arrival_streamNNReal_eq_streamPartialSum, hps2]; exact htot_lt
    have hstrict := strictMono_streamPartialSum_of_pos hpos
    exact ⟨⟨hpos, hw_tend, fun k ↦ by
      by_cases hk : k + 1 ≤ n + 1
      · exact (lt_of_le_of_lt (hstrict.monotone hk) (by rw [hps1]; exact hpre_lt)).ne
      · exact (lt_of_lt_of_le (by rw [hps2]; exact htot_lt)
          (hstrict.monotone (by omega : n + 2 ≤ k + 1))).ne'⟩, hcnt⟩

private lemma splitPrefixTail_reverseStream_eq (u : ℝ≥0) (n : ℕ) {w : ℕ → ℝ}
    (hw : w ∈ goodStreamSet u ∩ {w | streamCount u w = n + 1}) :
    splitPrefixTail (n + 1) (reverseStream u w) =
      (revAffine u n (splitPrefixTail (n + 1) w).1, (splitPrefixTail (n + 1) w).2) := by
  rcases hw with ⟨⟨hpos, _, _⟩, hcnt⟩
  have hcnt' : streamCount u w = n + 1 := hcnt
  have hN0 : streamCount u w ≠ 0 := by omega
  have hps1 : streamPartialSum (n + 1) w = ∑ i : Fin (n + 1), w i.val := by
    rw [streamPartialSum_eq_sum_of_pos hpos (n + 1), Fin.sum_univ_eq_sum_range]
  have hps2 : streamPartialSum (n + 2) w = ∑ i : Fin (n + 2), w i.val := by
    rw [streamPartialSum_eq_sum_of_pos hpos (n + 2), Fin.sum_univ_eq_sum_range]
  ext j
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp only [splitPrefixTail, Fin.val_zero]
      rw [reverseStream_zero_of_count_pos hN0, hcnt', hps1, revAffine_zero]; rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · simp only [splitPrefixTail, Fin.succ_castSucc]
        have hk0 : (k.succ.castSucc : Fin (n + 2)).val ≠ 0 := by simp
        have hkl : (k.succ.castSucc : Fin (n + 2)).val < streamCount u w := by
          rw [hcnt']; change k.val + 1 < n + 1; omega
        rw [reverseStream_of_lt hk0 hkl, hcnt', revAffine_mid]
        exact congrArg w (by change n + 1 - (k.val + 1) = n - k.val; omega)
      · have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [hlast]
        change reverseStream u w (Fin.last (n + 1)).val =
          revAffine u n (fun i ↦ w i.val) (Fin.last (n + 1))
        have hval : (Fin.last (n + 1) : Fin (n + 2)).val = streamCount u w := hcnt'.symm
        rw [hval, reverseStream_last_of_count_pos hN0, hcnt', hps2, revAffine_last]; rfl
  · exact reverseStream_of_gt (by omega)

private lemma map_restrict_reverseStream_eq (u : ℝ≥0) (N : ℕ) :
    (poissonStreamMeasure.restrict (goodStreamSet u ∩ {w | streamCount u w = N})).map
        (reverseStream u) =
      poissonStreamMeasure.restrict (goodStreamSet u ∩ {w | streamCount u w = N}) := by
  let A : Set (ℕ → ℝ) := goodStreamSet u ∩ {w | streamCount u w = N}
  have hA : MeasurableSet A :=
    (measurableSet_goodStreamSet u).inter (measurable_streamCount u (measurableSet_singleton N))
  cases N with
  | zero =>
    have hae : reverseStream u =ᵐ[poissonStreamMeasure.restrict A] id := by
      filter_upwards [ae_restrict_mem hA] with w hw; exact funext (reverseStream_of_count_zero hw.2)
    rw [Measure.map_congr hae, Measure.map_id]
  | succ n =>
    have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure one_pos
    let μ₀ : Measure (Fin (n + 2) → ℝ) := Measure.pi fun _ : Fin (n + 2) ↦ expMeasure 1
    let e := splitPrefixTailEquiv (n + 1)
    have hpre_A : e ⁻¹' (revPrefixSet u n ×ˢ goodTailSet) = A := by
      ext w
      have himg := joinPrefixTail_mem_goodStreamSet_inter_count_iff u n
        (splitPrefixTail (n + 1) w).1 (splitPrefixTail (n + 1) w).2
      have he_inv : joinPrefixTail (n + 1) (splitPrefixTail (n + 1) w) = w := e.left_inv w
      rw [he_inv] at himg
      change (splitPrefixTail (n + 1) w).1 ∈ revPrefixSet u n ∧
        (splitPrefixTail (n + 1) w).2 ∈ goodTailSet ↔ w ∈ A
      exact himg.symm
    have hmp_e : MeasurePreserving e (poissonStreamMeasure.restrict A)
        ((μ₀.restrict (revPrefixSet u n)).prod (poissonStreamMeasure.restrict goodTailSet)) := by
      have h1 := (measurePreserving_splitPrefixTail (n + 1)).restrict_preimage
        ((measurableSet_revPrefixSet u n).prod measurableSet_goodTailSet)
      rwa [hpre_A, ← Measure.prod_restrict] at h1
    have hmp_mid := (measurePreserving_revAffine u n).prod (MeasurePreserving.id
      (poissonStreamMeasure.restrict goodTailSet))
    have hae :
        (fun w ↦ e.symm (Prod.map (revAffine u n) id (e w))) =ᵐ[poissonStreamMeasure.restrict A]
          reverseStream u := by
      filter_upwards [ae_restrict_mem hA] with w hw
      change e.symm (revAffine u n (splitPrefixTail (n + 1) w).1,
        (splitPrefixTail (n + 1) w).2) = reverseStream u w
      rw [← splitPrefixTail_reverseStream_eq u n hw]
      exact e.left_inv (reverseStream u w)
    rw [← Measure.map_congr hae]
    exact ((hmp_e.symm e).comp (hmp_mid.comp hmp_e)).map_eq

/-- Time reversal `reverseStream u` preserves `poissonStreamMeasure` for every `u : ℝ≥0`. -/
theorem measurePreserving_reverseStream (u : ℝ≥0) :
    MeasurePreserving (reverseStream u) poissonStreamMeasure poissonStreamMeasure where
  measurable := measurable_reverseStream u
  map_eq := by
    let G : Set (ℕ → ℝ) := goodStreamSet u
    have hG : MeasurableSet G := measurableSet_goodStreamSet u
    have hG_compl : poissonStreamMeasure Gᶜ = 0 := ae_iff.mp (ae_pos_poissonStreamMeasure.and
      (ae_tendsto_arrival_streamNNReal.and (ae_noArrivalAt_poissonStreamMeasure u)))
    let A : ℕ → Set (ℕ → ℝ) := fun N ↦ G ∩ {w | streamCount u w = N}
    have hA_meas : ∀ N, MeasurableSet (A N) := fun N ↦
      hG.inter (measurable_streamCount u (measurableSet_singleton N))
    have hA_disj : Pairwise fun M N ↦ Disjoint (A M) (A N) := fun M N hMN ↦
      Set.disjoint_left.mpr fun w hM hN ↦ hMN (hM.2.symm.trans hN.2)
    have hA_union : (⋃ N : ℕ, A N) = G := by
      ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, A]
      exact ⟨fun ⟨_, hw, _⟩ ↦ hw, fun hw ↦ ⟨streamCount u w, hw, rfl⟩⟩
    ext S hS
    have hpre_G : poissonStreamMeasure (reverseStream u ⁻¹' S) =
        poissonStreamMeasure (reverseStream u ⁻¹' S ∩ G) := by
      rw [← measure_sdiff_add_inter (reverseStream u ⁻¹' S) hG, Set.sdiff_eq,
        measure_mono_null Set.inter_subset_right hG_compl, zero_add]
    have hS_G : poissonStreamMeasure S = poissonStreamMeasure (S ∩ G) := by
      rw [← measure_sdiff_add_inter S hG, Set.sdiff_eq,
        measure_mono_null Set.inter_subset_right hG_compl, zero_add]
    rw [Measure.map_apply (measurable_reverseStream u) hS, hpre_G, hS_G, ← hA_union,
      Set.inter_iUnion, Set.inter_iUnion, measure_iUnion, measure_iUnion]
    · refine tsum_congr fun N ↦ ?_
      have h1 := congrArg (fun ν : Measure (ℕ → ℝ) ↦ ν S) (map_restrict_reverseStream_eq u N)
      simpa [Measure.map_apply (measurable_reverseStream u) hS,
        Measure.restrict_apply ((measurable_reverseStream u) hS),
        Measure.restrict_apply hS, A] using h1
    · exact fun M N hMN ↦ (hA_disj hMN).mono Set.inter_subset_right Set.inter_subset_right
    · exact fun N ↦ hS.inter (hA_meas N)
    · exact fun M N hMN ↦ (hA_disj hMN).mono Set.inter_subset_right Set.inter_subset_right
    · exact fun N ↦ ((measurable_reverseStream u) hS).inter (hA_meas N)

end StreamMeasurePreserving

/-! ### 4. Network-Level Time Reversal and Concrete Witness -/

section NetworkTimeReversal

/-- Coordinatewise finite-horizon time reversal of a network clock sample
`ω : StreamNetworkSample E` over `[0, t]` with edge rates `r : E → ℝ`. -/
def reverseNetwork {E : Type*} (r : E → ℝ) (t : ℝ) (ω : StreamNetworkSample E) (e : E) : ℕ → ℝ :=
  reverseStream (Real.toNNReal (r e * t)) (ω e)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.reverseNetwork`. -/
theorem reverseNetwork_def {E : Type*} (r : E → ℝ) (t : ℝ) :
    reverseNetwork r t =
      fun (ω : StreamNetworkSample E) (e : E) ↦
        reverseStream (Real.toNNReal (r e * t)) (ω e) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.reverseNetwork`. -/
@[grind =]
theorem reverseNetwork_apply {E : Type*} (r : E → ℝ) (t : ℝ) (ω : StreamNetworkSample E)
    (e : E) :
    reverseNetwork r t ω e = reverseStream (Real.toNNReal (r e * t)) (ω e) :=
  (rfl)

/-- Measurability of `PaperLib.ProbabilityTheory.reverseNetwork r t`. -/
@[fun_prop]
theorem measurable_reverseNetwork {E : Type*} (r : E → ℝ) (t : ℝ) :
    Measurable (reverseNetwork r t) :=
  measurable_pi_iff.mpr fun e ↦
    (measurable_reverseStream (Real.toNNReal (r e * t))).comp (measurable_pi_apply e)

/-- Coordinatewise finite-horizon time reversal `reverseNetwork r t` preserves
`streamNetworkMeasure E` for every index type `E`. -/
theorem measurePreserving_reverseNetwork {E : Type*} (r : E → ℝ) (t : ℝ) :
    MeasurePreserving (reverseNetwork r t) (streamNetworkMeasure E) (streamNetworkMeasure E) where
  measurable := measurable_reverseNetwork r t
  map_eq := by
    rw [streamNetworkMeasure_def, reverseNetwork_def,
      Measure.infinitePi_map_pi (fun _ : E ↦ poissonStreamMeasure)
        fun e ↦ measurable_reverseStream (Real.toNNReal (r e * t))]
    exact congrArg Measure.infinitePi
      (funext fun e ↦ (measurePreserving_reverseStream _).map_eq)

/-- Edgewise arrival-set correspondence under `reverseNetwork`. -/
theorem mem_range_streamArrival_reverseNetwork_iff {E : Type*} {r : E → ℝ} {t τ : ℝ}
    {ω : StreamNetworkSample E} {e : E} (hpos : ∀ k, 0 < ω e k)
    (hw : Tendsto (fun n ↦ arrival streamNNReal n (ω e)) atTop atTop)
    (hr : 0 < r e) (ht : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    (∃ k : ℕ, streamArrival (r e) k (reverseNetwork r t ω e) = τ) ↔
      (∃ k : ℕ, streamArrival (r e) k (ω e) = t - τ) :=
  mem_range_streamArrival_reverseStream_iff hpos hw hr ht hτ0 hτt

private def witnessStream : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1
  | _ + 2 => 5

-- Concrete non-degenerate witness of finite-horizon arrival reversal: for the unit-rate stream
-- with inter-arrivals `(1/2, 1, 5, 5, ...)` and horizon `t = 3`, the two arrivals `{1/2, 3/2}` in
-- `[0, 3]` reverse to `{3/2, 5/2}` while the third arrival `13/2 > 3` is preserved.
example :
    ∃ w : ℕ → ℝ,
      (∀ k, 0 < w k) ∧
      Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop ∧
      (∀ k, streamArrival 1 k w ≠ 3) ∧
      streamCount 3 w = 2 ∧
      (∃ k : ℕ, streamArrival 1 k (reverseStream 3 w) = 3 / 2) ∧
      (∃ k : ℕ, streamArrival 1 k (reverseStream 3 w) = 5 / 2) ∧
      streamArrival 1 2 (reverseStream 3 w) = streamArrival 1 2 w := by
  have hpos : ∀ k, 0 < witnessStream k := fun k ↦ by
    rcases k with _ | _ | _ <;> norm_num [witnessStream]
  have hps_ge : ∀ k : ℕ, streamPartialSum (k + 2) witnessStream = 3 / 2 + 5 * (k : ℝ) := by
    intro k; induction k with
    | zero =>
      rw [streamPartialSum_succ 1, streamPartialSum_succ 0, streamPartialSum_zero,
        zero_add, max_eq_left (hpos 0).le, max_eq_left (hpos 1).le]
      norm_num [witnessStream]
    | succ k ih =>
      rw [streamPartialSum_succ (k + 2), ih, max_eq_left (hpos (k + 2)).le]
      have hk2 : witnessStream (k + 2) = 5 := rfl
      rw [hk2, Nat.cast_succ]; ring
  have hw_tend : Tendsto (fun n ↦ arrival streamNNReal n witnessStream) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; obtain ⟨M, hM⟩ := exists_nat_gt (b : ℝ)
    refine ⟨M + 2, fun n hn ↦ ?_⟩; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have harr : (arrival streamNNReal (k + 2) witnessStream : ℝ) = 3 / 2 + 5 * (k : ℝ) := by
      rw [arrival_streamNNReal_eq_streamPartialSum, hps_ge k]
    have hk_ge : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M ≤ k)
    exact_mod_cast (by linarith : (b : ℝ) ≤ (arrival streamNNReal (k + 2) witnessStream : ℝ))
  have harr1 : ∀ s k, streamArrival 1 k s = streamPartialSum (k + 1) s := fun s k ↦ by
    rw [streamArrival_def, ite_eq_left one_pos, div_one]
  have hno : ∀ k, streamArrival 1 k witnessStream ≠ 3 := fun k ↦ by
    rw [harr1]; cases k with
    | zero =>
      rw [streamPartialSum_succ 0, streamPartialSum_zero, zero_add, max_eq_left (hpos 0).le]
      norm_num [witnessStream]
    | succ k =>
      rw [hps_ge k]; rcases k with _ | k
      · norm_num
      · have _hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; rw [Nat.cast_succ]; nlinarith
  have hcnt : streamCount 3 witnessStream = 2 := by
    refine (renewalCountNat_eq_iff hw_tend).mpr ⟨?_, ?_⟩
    · change (arrival streamNNReal 2 witnessStream : ℝ) ≤ 3
      rw [arrival_streamNNReal_eq_streamPartialSum, hps_ge 0]; norm_num
    · change (3 : ℝ) < (arrival streamNNReal 3 witnessStream : ℝ)
      rw [arrival_streamNNReal_eq_streamPartialSum, hps_ge 1]; norm_num
  have hu3 : Real.toNNReal (1 * 3) = 3 := by ext; norm_num
  have h1 : (∃ k : ℕ, streamArrival 1 k (reverseStream 3 witnessStream) = 3 / 2) ↔
      (∃ k : ℕ, streamArrival 1 k witnessStream = 3 - 3 / 2) := by
    rw [← hu3]; exact mem_range_streamArrival_reverseStream_iff hpos hw_tend one_pos (by norm_num)
      (by norm_num) (by norm_num)
  have h2 : (∃ k : ℕ, streamArrival 1 k (reverseStream 3 witnessStream) = 5 / 2) ↔
      (∃ k : ℕ, streamArrival 1 k witnessStream = 3 - 5 / 2) := by
    rw [← hu3]; exact mem_range_streamArrival_reverseStream_iff hpos hw_tend one_pos (by norm_num)
      (by norm_num) (by norm_num)
  have hex1 : ∃ k : ℕ, streamArrival 1 k witnessStream = 3 - 3 / 2 :=
    ⟨1, by rw [harr1, hps_ge 0]; norm_num⟩
  have hex0 : ∃ k : ℕ, streamArrival 1 k witnessStream = 3 - 5 / 2 := ⟨0, by
    rw [harr1, streamPartialSum_succ 0, streamPartialSum_zero, zero_add,
      max_eq_left (hpos 0).le]
    norm_num [witnessStream]⟩
  have h3 : streamArrival 1 2 (reverseStream 3 witnessStream) =
    streamArrival 1 2 witnessStream := by
    rw [harr1, harr1, streamPartialSum_reverseStream_of_ge hpos hw_tend 3 (by rw [hcnt])]
  exact ⟨witnessStream, hpos, hw_tend, hno, hcnt, h1.mpr hex1, h2.mpr hex0, h3⟩

end NetworkTimeReversal

end PaperLib.ProbabilityTheory
