/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HypothesisTesting.LeCamFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.FinIndex

/-!
# Interval Conditional Sampling Oracle and Adaptive Query Model

Formalization of the interval conditional sampling oracle ($\mathrm{INTCOND}$) on `Fin N`,
deterministic adaptive strategies, finite-horizon padded transcript distributions, halting and
continuation probabilities, query-budget truncation, and general randomized adaptive algorithms
with measurable history actions and expected query complexity (Canonne, Ron, and Servedio, 2015),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- **Interval conditional oracle**: `PaperLib.Statistics.HypothesisTesting.IntervalQuery`,
  `PaperLib.Statistics.HypothesisTesting.IntervalQuery.interval`,
  `PaperLib.Statistics.HypothesisTesting.uniformFin`,
  `PaperLib.Statistics.HypothesisTesting.intervalCondDist`.
- **Adaptive query model & truncation**:
  `PaperLib.Statistics.HypothesisTesting.DetIntervalStrategy`,
  `PaperLib.Statistics.HypothesisTesting.haltOutcome`,
  `PaperLib.Statistics.HypothesisTesting.paddedQuery`,
  `PaperLib.Statistics.HypothesisTesting.transcriptDist`,
  `PaperLib.Statistics.HypothesisTesting.haltProb`,
  `PaperLib.Statistics.HypothesisTesting.contProb`,
  `PaperLib.Statistics.HypothesisTesting.acceptProb`,
  `PaperLib.Statistics.HypothesisTesting.rejectProb`,
  `PaperLib.Statistics.HypothesisTesting.expectedQueries`,
  `PaperLib.Statistics.HypothesisTesting.truncStrategy`,
  `PaperLib.Statistics.HypothesisTesting.RandIntervalAlgorithm`,
  `PaperLib.Statistics.HypothesisTesting.RandIntervalAlgorithm.TestsUniformity`.

## Main results

- `PaperLib.Statistics.HypothesisTesting.isFiniteProbDist_intervalCondDist`: validity of the
  interval conditional distribution.
- `PaperLib.Statistics.HypothesisTesting.isFiniteProbDist_transcriptDist`,
  `PaperLib.Statistics.HypothesisTesting.haltProb_add_haltProb_add_contProb`: normalization and
  probability conservation of finite-horizon transcripts.
- `PaperLib.Statistics.HypothesisTesting.acceptProb_sub_contProb_le`,
  `PaperLib.Statistics.HypothesisTesting.rejectProb_le_haltProb_truncStrategy`: hard query-budget
  truncation bounds.
- `PaperLib.Statistics.HypothesisTesting.rand_contProb_integral_le`: randomized Markov
  truncation bound.

## References

- C. L. Canonne, D. Ron, and R. A. Servedio, *Testing probability distributions using conditional
  samples*, SIAM J. Comput. 44(3), 540–616, 2015.
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, New York, 2009,
  DOI `10.1007/b13794`.
- B. Yu, *Assouad, Fano, and Le Cam*, in *Festschrift for Lucien Le Cam*, Springer, 1997,
  DOI `10.1007/978-1-4612-1880-7_29`.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace PaperLib.Statistics.HypothesisTesting

universe u

/-! ### 1. Interval Conditional Sampling Oracle -/

/-- A nonempty discrete interval query `[left, right]` on `Fin N`, represented by endpoints
`left ≤ right`. -/
@[ext]
structure IntervalQuery (N : ℕ) where
  /-- Left endpoint of the interval query. -/
  left : Fin N
  /-- Right endpoint of the interval query. -/
  right : Fin N
  /-- Endpoint ordering ensuring the interval is nonempty. -/
  le : left ≤ right
  deriving DecidableEq

namespace IntervalQuery

instance (N : ℕ) : Fintype (IntervalQuery N) :=
  Fintype.ofEquiv (Σ a : Fin N, { b : Fin N // a ≤ b })
    { toFun := fun ⟨a, ⟨b, h⟩⟩ ↦ ⟨a, b, h⟩
      invFun := fun q ↦ ⟨q.left, ⟨q.right, q.le⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The canonical singleton interval query `{0} = [0, 0]` on `Fin N` when `N ≥ 1`. -/
@[expose]
def singletonZero {N : ℕ} [NeZero N] : IntervalQuery N :=
  ⟨0, 0, le_rfl⟩

instance {N : ℕ} [NeZero N] : Inhabited (IntervalQuery N) :=
  ⟨singletonZero⟩

/-- The underlying finite subset `I(q) = {x ∈ Fin N | q.left ≤ x ∧ x ≤ q.right}`. -/
@[expose]
def interval {N : ℕ} (q : IntervalQuery N) : Finset (Fin N) :=
  Finset.Icc q.left q.right

/-- Definitional unfolding of `IntervalQuery.interval`. -/
theorem interval_def {N : ℕ} (q : IntervalQuery N) :
    q.interval = Finset.Icc q.left q.right :=
  rfl

/-- Membership characterization for `IntervalQuery.interval`. -/
@[simp]
theorem mem_interval_iff {N : ℕ} (q : IntervalQuery N) (x : Fin N) :
    x ∈ q.interval ↔ q.left ≤ x ∧ x ≤ q.right := by
  rw [q.interval_def]
  exact Finset.mem_Icc

/-- The left endpoint belongs to `q.interval`. -/
theorem left_mem_interval {N : ℕ} (q : IntervalQuery N) : q.left ∈ q.interval :=
  (mem_interval_iff q q.left).mpr ⟨le_rfl, q.le⟩

/-- The right endpoint belongs to `q.interval`. -/
theorem right_mem_interval {N : ℕ} (q : IntervalQuery N) : q.right ∈ q.interval :=
  (mem_interval_iff q q.right).mpr ⟨q.le, le_rfl⟩

/-- Every `IntervalQuery` has a nonempty underlying interval. -/
theorem interval_nonempty {N : ℕ} (q : IntervalQuery N) : q.interval.Nonempty :=
  ⟨q.left, q.left_mem_interval⟩

/-- Cardinality of `q.interval` in terms of its endpoints. -/
theorem card_interval {N : ℕ} (q : IntervalQuery N) :
    q.interval.card = q.right.val - q.left.val + 1 := by
  have hle : q.left.val ≤ q.right.val := q.le
  rw [interval_def, Fin.card_Icc]
  omega

/-- Every `IntervalQuery` interval has cardinality at least `1`. -/
theorem one_le_card_interval {N : ℕ} (q : IntervalQuery N) : 1 ≤ q.interval.card := by
  rw [q.card_interval]
  omega

/-- The interval of `singletonZero` is `{0}`. -/
@[simp]
theorem singletonZero_interval {N : ℕ} [NeZero N] :
    (singletonZero (N := N)).interval = {0} := by
  ext x
  simp only [mem_interval_iff, singletonZero, Finset.mem_singleton]
  exact ⟨fun ⟨h0, hx⟩ ↦ le_antisymm hx h0, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

end IntervalQuery

/-- The uniform distribution `U_N(x) = 1 / N` on `Fin N`. -/
@[expose]
noncomputable def uniformFin (N : ℕ) (_x : Fin N) : ℝ :=
  (1 : ℝ) / (N : ℝ)

/-- Definitional unfolding of `uniformFin`. -/
theorem uniformFin_def (N : ℕ) (x : Fin N) :
    uniformFin N x = (1 : ℝ) / (N : ℝ) :=
  rfl

/-- Applied evaluation of `uniformFin`. -/
@[simp]
theorem uniformFin_apply (N : ℕ) (x : Fin N) :
    uniformFin N x = (1 : ℝ) / (N : ℝ) :=
  rfl

/-- For `N ≥ 1`, `uniformFin N` is a finite probability distribution on `Fin N`. -/
theorem isFiniteProbDist_uniformFin {N : ℕ} [NeZero N] :
    _root_.Statistics.IsFiniteProbDist (uniformFin N) := by
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg N), ?_⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [uniformFin, hN]

/-- The interval conditional distribution `μ(· | I(q))` on `Fin N`, returning `μ(x) / μ(I(q))` on
`I(q)` when `μ(I(q)) > 0`, uniform `1 / |I(q)|` on `I(q)` when `μ(I(q)) = 0`, and `0` outside
`I(q)`. -/
@[expose]
noncomputable def intervalCondDist {N : ℕ} (μ : Fin N → ℝ) (q : IntervalQuery N)
    (x : Fin N) : ℝ :=
  if x ∈ q.interval then
    if 0 < ∑ y ∈ q.interval, μ y then μ x / ∑ y ∈ q.interval, μ y
    else (1 : ℝ) / (q.interval.card : ℝ)
  else 0

/-- Definitional unfolding of `intervalCondDist`. -/
theorem intervalCondDist_def {N : ℕ} (μ : Fin N → ℝ) (q : IntervalQuery N) (x : Fin N) :
    intervalCondDist μ q x =
      if x ∈ q.interval then
        if 0 < ∑ y ∈ q.interval, μ y then μ x / ∑ y ∈ q.interval, μ y
        else (1 : ℝ) / (q.interval.card : ℝ)
      else 0 :=
  rfl

/-- Outside `q.interval`, `intervalCondDist μ q` vanishes. -/
theorem intervalCondDist_eq_zero_of_notMem {N : ℕ} (μ : Fin N → ℝ) (q : IntervalQuery N)
    {x : Fin N} (hx : x ∉ q.interval) :
    intervalCondDist μ q x = 0 := by
  simp [intervalCondDist, show x ∉ q.interval from hx]

/-- Validity of `intervalCondDist`: for every finite probability distribution `μ` and interval
query `q`, `intervalCondDist μ q` is a finite probability distribution supported on `q.interval`. -/
theorem isFiniteProbDist_intervalCondDist {N : ℕ} {μ : Fin N → ℝ}
    (hμ : _root_.Statistics.IsFiniteProbDist μ) (q : IntervalQuery N) :
    _root_.Statistics.IsFiniteProbDist (intervalCondDist μ q) := by
  have hcard_pos : (0 : ℝ) < q.interval.card := by
    exact_mod_cast q.one_le_card_interval
  refine ⟨fun x ↦ ?_, ?_⟩
  · unfold intervalCondDist
    split_ifs with hx hsum
    · exact div_nonneg (hμ.nonneg x) hsum.le
    · positivity
    · exact le_rfl
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ q.interval)]
    have hzero : ∑ x ∈ Finset.univ.filter (· ∉ q.interval), intervalCondDist μ q x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      exact intervalCondDist_eq_zero_of_notMem μ q hx.right
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (· ∈ q.interval) = q.interval := by
      ext x; simp
    rw [hfilt]
    by_cases hsum : 0 < ∑ y ∈ q.interval, μ y
    · have hsum_ne : ∑ y ∈ q.interval, μ y ≠ 0 := hsum.ne'
      calc
        ∑ x ∈ q.interval, intervalCondDist μ q x
            = ∑ x ∈ q.interval, μ x / ∑ y ∈ q.interval, μ y := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              simp [intervalCondDist, hx, hsum]
        _ = (∑ x ∈ q.interval, μ x) / ∑ y ∈ q.interval, μ y := by
              rw [Finset.sum_div]
        _ = 1 := div_self hsum_ne
    · calc
        ∑ x ∈ q.interval, intervalCondDist μ q x
            = ∑ x ∈ q.interval, (1 : ℝ) / (q.interval.card : ℝ) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              simp [intervalCondDist, hx, hsum]
        _ = (q.interval.card : ℝ) * ((1 : ℝ) / (q.interval.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := mul_one_div_cancel hcard_pos.ne'

/-- When `μ` is strictly positive everywhere on `Fin N`, `μ(I(q)) > 0` and
`intervalCondDist μ q x = μ x / ∑ y ∈ q.interval, μ y` for all `x ∈ q.interval`. -/
theorem intervalCondDist_eq_div_of_pos {N : ℕ} {μ : Fin N → ℝ}
    (hμ : ∀ x : Fin N, 0 < μ x) (q : IntervalQuery N) :
    0 < ∑ y ∈ q.interval, μ y ∧
      ∀ x ∈ q.interval, intervalCondDist μ q x = μ x / ∑ y ∈ q.interval, μ y := by
  have hsum : 0 < ∑ y ∈ q.interval, μ y :=
    Finset.sum_pos (fun y _ ↦ hμ y) q.interval_nonempty
  refine ⟨hsum, fun x hx ↦ ?_⟩
  simp [intervalCondDist, hx, hsum]

/-- Specialization of `intervalCondDist` to the uniform distribution `U_N`: it is uniform on
`q.interval` and `0` outside. -/
theorem intervalCondDist_uniformFin {N : ℕ} [NeZero N] (q : IntervalQuery N) (x : Fin N) :
    intervalCondDist (uniformFin N) q x =
      if x ∈ q.interval then (1 : ℝ) / (q.interval.card : ℝ) else 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpos : ∀ y : Fin N, 0 < uniformFin N y := fun _ ↦ div_pos one_pos hN
  obtain ⟨_, hdiv⟩ := intervalCondDist_eq_div_of_pos hpos q
  split_ifs with hx
  · rw [hdiv x hx]
    have hsum : ∑ y ∈ q.interval, uniformFin N y = (q.interval.card : ℝ) / (N : ℝ) := by
      simp [uniformFin, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum, uniformFin_apply]
    have hcard : (q.interval.card : ℝ) ≠ 0 := by
      exact_mod_cast (q.one_le_card_interval.trans_lt' zero_lt_one).ne'
    field_simp [hN.ne', hcard]
  · exact intervalCondDist_eq_zero_of_notMem (uniformFin N) q hx

/-- Specialization of `intervalCondDist` to the singleton interval `{0}`: it puts mass `1` on `0`
and `0` elsewhere. -/
theorem intervalCondDist_singletonZero {N : ℕ} [NeZero N] (μ : Fin N → ℝ) :
    intervalCondDist μ IntervalQuery.singletonZero 0 = 1 ∧
      ∀ x : Fin N, x ≠ 0 → intervalCondDist μ IntervalQuery.singletonZero x = 0 := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · unfold intervalCondDist
    rw [IntervalQuery.singletonZero_interval]
    simp only [Finset.mem_singleton, ↓reduceIte, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one]
    split_ifs with h0
    · exact div_self h0.ne'
    · rfl
  · refine intervalCondDist_eq_zero_of_notMem μ IntervalQuery.singletonZero ?_
    rw [IntervalQuery.singletonZero_interval, Finset.mem_singleton]
    exact hx

/-! ### 2. Adaptive Algorithms, Expected Query Complexity, and Truncation -/

/-- A deterministic adaptive interval-conditional strategy maps finite response histories to either
a halting boolean decision (`Sum.inl b`) or a next interval query (`Sum.inr q`). -/
abbrev DetIntervalStrategy (N : ℕ) : Type :=
  List (Fin N) → Bool ⊕ IntervalQuery N

/-- Scanning prefixes `h.take 0, ..., h.take h.length`, returns `some b` at the first prefix where
`S` halts with `Sum.inl b`, or `none` if `S` queries an interval on every prefix. -/
@[expose]
def haltOutcome {N : ℕ} (S : DetIntervalStrategy N) (h : List (Fin N)) : Option Bool :=
  (List.range (h.length + 1)).findSome? fun k ↦
    match S (h.take k) with
    | Sum.inl b => some b
    | Sum.inr _ => none

private theorem list_findSome?_congr {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    rw [h a (by simp)]
    cases g a with
    | some b => rfl
    | none => exact ih fun x hx ↦ h x (by simp [hx])

private theorem range_findSome_eq_none_iff {α : Type*} (f : ℕ → Option α) (m : ℕ) :
    (List.range m).findSome? f = none ↔ ∀ i < m, f i = none := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.findSome?_append]
    cases h : (List.range m).findSome? f with
    | some b =>
      simp only [Option.some_or, reduceCtorEq, false_iff]
      intro hall
      have hnone : (List.range m).findSome? f = none :=
        ih.mpr fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
      rw [hnone] at h
      exact absurd h (by simp)
    | none =>
      simp only [List.findSome?_singleton, Option.none_or]
      have hall := ih.mp h
      constructor
      · intro hfm i him
        rcases Nat.lt_succ_iff_lt_or_eq.mp him with hi | rfl
        · exact hall i hi
        · exact hfm
      · intro hall'
        exact hall' m (Nat.lt_succ_self m)

private theorem range_findSome_eq_some_iff {α : Type*} (f : ℕ → Option α) (m : ℕ) (a : α) :
    (List.range m).findSome? f = some a ↔
      ∃ k < m, (∀ i < k, f i = none) ∧ f k = some a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.findSome?_append]
    constructor
    · intro h
      cases hprev : (List.range m).findSome? f with
      | some b =>
        rw [hprev] at h
        simp only [Option.some_or, Option.some.injEq] at h
        subst h
        obtain ⟨k, hkm, hnone, hfk⟩ := ih.mp hprev
        exact ⟨k, Nat.lt_succ_of_lt hkm, hnone, hfk⟩
      | none =>
        rw [hprev] at h
        simp only [List.findSome?_singleton, Option.none_or] at h
        exact ⟨m, Nat.lt_succ_self m, (range_findSome_eq_none_iff f m).mp hprev, h⟩
    · rintro ⟨k, hkm, hnone, hfk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hk | rfl
      · have hprev : (List.range m).findSome? f = some a := ih.mpr ⟨k, hk, hnone, hfk⟩
        simp [hprev]
      · have hprev : (List.range k).findSome? f = none :=
          (range_findSome_eq_none_iff f k).mpr hnone
        simp only [hprev, Option.none_or, List.findSome?_singleton, hfk]

/-- Unfolding `haltOutcome` on the empty history. -/
theorem haltOutcome_nil {N : ℕ} (S : DetIntervalStrategy N) :
    haltOutcome S [] = match S [] with | Sum.inl b => some b | Sum.inr _ => none := by
  simp [haltOutcome]

/-- Step update for `haltOutcome` upon appending a single response `x`. -/
theorem haltOutcome_append_singleton {N : ℕ} (S : DetIntervalStrategy N)
    (h : List (Fin N)) (x : Fin N) :
    haltOutcome S (h ++ [x]) =
      match haltOutcome S h with
      | some b => some b
      | none => match S (h ++ [x]) with | Sum.inl b => some b | Sum.inr _ => none := by
  unfold haltOutcome
  rw [List.length_append, List.length_singleton, List.range_succ, List.findSome?_append]
  have hagree :
      ((List.range (h.length + 1)).findSome? fun k ↦
        match S ((h ++ [x]).take k) with | Sum.inl b => some b | Sum.inr _ => none) =
      ((List.range (h.length + 1)).findSome? fun k ↦
        match S (h.take k) with | Sum.inl b => some b | Sum.inr _ => none) := by
    refine list_findSome?_congr fun k hk ↦ ?_
    rw [List.mem_range] at hk
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ hk)]
  rw [hagree]
  cases hres : (List.range (h.length + 1)).findSome? fun k ↦
      match S (h.take k) with | Sum.inl b => some b | Sum.inr _ => none with
  | some b => simp
  | none =>
    simp only [List.findSome?_singleton, Option.none_or]
    have htake : (h ++ [x]).take (h.length + 1) = h ++ [x] := by
      rw [← List.length_singleton (a := x), ← List.length_append, List.take_length]
    rw [htake]

/-- If `haltOutcome S h = some b`, then `haltOutcome S (h ++ [x]) = some b`. -/
theorem haltOutcome_append_singleton_of_some {N : ℕ} (S : DetIntervalStrategy N)
    (h : List (Fin N)) (x : Fin N) {b : Bool} (hb : haltOutcome S h = some b) :
    haltOutcome S (h ++ [x]) = some b := by
  rw [haltOutcome_append_singleton, hb]

/-- If `haltOutcome S (h ++ [x]) = none`, then `haltOutcome S h = none`. -/
theorem haltOutcome_of_append_singleton_none {N : ℕ} (S : DetIntervalStrategy N)
    (h : List (Fin N)) (x : Fin N) (hn : haltOutcome S (h ++ [x]) = none) :
    haltOutcome S h = none := by
  rw [haltOutcome_append_singleton] at hn
  cases hres : haltOutcome S h with
  | none => rfl
  | some b => simp [hres] at hn

/-- Characterization of `haltOutcome S h = some b` via an earliest halting prefix index. -/
theorem haltOutcome_eq_some_iff {N : ℕ} (S : DetIntervalStrategy N) (h : List (Fin N)) (b : Bool) :
    haltOutcome S h = some b ↔
      ∃ k ≤ h.length, (∀ i < k, ∃ q, S (h.take i) = Sum.inr q) ∧ S (h.take k) = Sum.inl b := by
  unfold haltOutcome
  rw [range_findSome_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hnone, hsome⟩
    refine ⟨k, Nat.le_of_lt_succ hk, fun i hik ↦ ?_, ?_⟩
    · specialize hnone i hik
      cases hSi : S (h.take i) with
      | inl b' => simp [hSi] at hnone
      | inr q => exact ⟨q, rfl⟩
    · cases hSk : S (h.take k) with
      | inl b' =>
        simp only [hSk, Option.some.injEq] at hsome
        exact congrArg Sum.inl hsome
      | inr q => simp [hSk] at hsome
  · rintro ⟨k, hk, hinr, hinl⟩
    refine ⟨k, Nat.lt_succ_of_le hk, fun i hik ↦ ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hinr i hik
      simp [hq]
    · simp [hinl]

/-- Characterization of `haltOutcome S h = none`: `S` issues an interval query at every prefix. -/
theorem haltOutcome_eq_none_iff {N : ℕ} (S : DetIntervalStrategy N) (h : List (Fin N)) :
    haltOutcome S h = none ↔ ∀ k ≤ h.length, ∃ q, S (h.take k) = Sum.inr q := by
  unfold haltOutcome
  rw [range_findSome_eq_none_iff]
  constructor
  · intro hall k hk
    specialize hall k (Nat.lt_succ_of_le hk)
    cases hSk : S (h.take k) with
    | inl b => simp [hSk] at hall
    | inr q => exact ⟨q, rfl⟩
  · intro hall k hk
    obtain ⟨q, hq⟩ := hall k (Nat.le_of_lt_succ hk)
    simp [hq]

/-- The padded interval query submitted by deterministic strategy `S` on history `h`: equals `q`
if `S` has not halted on `h` and `S h = Sum.inr q`, and defaults to `{0}` otherwise. -/
@[expose]
def paddedQuery {N : ℕ} [NeZero N] (S : DetIntervalStrategy N) (h : List (Fin N)) :
    IntervalQuery N :=
  match haltOutcome S h, S h with
  | none, Sum.inr q => q
  | _, _ => IntervalQuery.singletonZero

/-- Unfolding `paddedQuery` when `S` has not halted on `h` and `S h = Sum.inr q`. -/
theorem paddedQuery_eq_of_none {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (h : List (Fin N)) {q : IntervalQuery N}
    (hhalt : haltOutcome S h = none) (hS : S h = Sum.inr q) :
    paddedQuery S h = q := by
  simp [paddedQuery, hhalt, hS]

/-- The `t`-step padded transcript distribution `Λ_t(S, μ)` on `Fin t → Fin N`. -/
@[expose]
noncomputable def transcriptDist {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) : (t : ℕ) → (Fin t → Fin N) → ℝ
  | 0, _ => 1
  | t + 1, τ =>
    transcriptDist S μ t (Fin.init τ) *
      intervalCondDist μ (paddedQuery S (List.ofFn (Fin.init τ))) (τ (Fin.last t))

/-- Step unfolding of `transcriptDist` at `t + 1`. -/
theorem transcriptDist_succ {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) (t : ℕ) (τ : Fin (t + 1) → Fin N) :
    transcriptDist S μ (t + 1) τ =
      transcriptDist S μ t (Fin.init τ) *
        intervalCondDist μ (paddedQuery S (List.ofFn (Fin.init τ))) (τ (Fin.last t)) :=
  rfl

private def finSnocEquiv (α : Type*) (t : ℕ) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.fst p.snd
  invFun τ := (Fin.init τ, τ (Fin.last t))
  left_inv p := by
    obtain ⟨a, b⟩ := p
    exact Prod.ext (@Fin.init_snoc t (fun _ ↦ α) b a) (@Fin.snoc_last t (fun _ ↦ α) b a)
  right_inv τ := Fin.snoc_init_self τ

private theorem sum_fin_succ_eq_sum_snoc {α : Type*} [Fintype α] (t : ℕ)
    (f : (Fin (t + 1) → α) → ℝ) :
    ∑ τ : Fin (t + 1) → α, f τ =
      ∑ τ' : Fin t → α, ∑ x : α, f (Fin.snoc τ' x) := by
  rw [← Fintype.sum_equiv (finSnocEquiv α t) (fun p ↦ f (Fin.snoc p.fst p.snd)) f
    (fun _ ↦ rfl)]
  exact Fintype.sum_prod_type (fun p : (Fin t → α) × α ↦ f (Fin.snoc p.fst p.snd))

private theorem list_ofFn_snoc {α : Type*} {t : ℕ} (τ : Fin t → α) (x : α) :
    List.ofFn (Fin.snoc τ x) = List.ofFn τ ++ [x] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1; ext i; exact @Fin.snoc_castSucc t (fun _ ↦ α) x τ i
  · congr 1; exact @Fin.snoc_last t (fun _ ↦ α) x τ

/-- Explicit product formula for `transcriptDist S μ t τ`. -/
theorem transcriptDist_eq_prod {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) : ∀ (t : ℕ) (τ : Fin t → Fin N),
    transcriptDist S μ t τ =
      ∏ i : Fin t, intervalCondDist μ (paddedQuery S ((List.ofFn τ).take i.val)) (τ i)
  | 0, τ => by simp [transcriptDist]
  | t + 1, τ => by
    rw [transcriptDist, transcriptDist_eq_prod S μ t (Fin.init τ), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hinit : List.ofFn (Fin.init τ) = List.ofFn fun j : Fin t ↦ τ j.castSucc := rfl
      have htake : (List.ofFn (Fin.init τ)).take i.val = (List.ofFn τ).take i.val := by
        rw [List.ofFn_succ', List.concat_eq_append, ← hinit, List.take_append_of_le_length]
        rw [List.length_ofFn]
        exact i.isLt.le
      rw [htake]
      rfl
    · have hinit : List.ofFn (Fin.init τ) = List.ofFn fun j : Fin t ↦ τ j.castSucc := rfl
      have htake : (List.ofFn τ).take (Fin.last t).val = List.ofFn (Fin.init τ) := by
        rw [Fin.val_last, List.ofFn_succ', List.concat_eq_append, ← hinit,
          List.take_left' List.length_ofFn]
      rw [htake]

/-- For every deterministic strategy `S`, distribution `μ`, and horizon `t`, `transcriptDist S μ t`
is a finite probability distribution on `Fin t → Fin N`. -/
theorem isFiniteProbDist_transcriptDist {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    ∀ t : ℕ, _root_.Statistics.IsFiniteProbDist (transcriptDist S μ t)
  | 0 => by
    refine ⟨fun _ ↦ by simp [transcriptDist], ?_⟩
    simp [transcriptDist]
  | t + 1 => by
    have ih := isFiniteProbDist_transcriptDist S hμ t
    refine ⟨fun τ ↦ ?_, ?_⟩
    · rw [transcriptDist]
      exact mul_nonneg (ih.nonneg (Fin.init τ))
        ((isFiniteProbDist_intervalCondDist hμ _).nonneg _)
    · rw [sum_fin_succ_eq_sum_snoc]
      calc
        ∑ τ' : Fin t → Fin N, ∑ x : Fin N,
            transcriptDist S μ (t + 1) (Fin.snoc τ' x)
            = ∑ τ' : Fin t → Fin N, ∑ x : Fin N,
                transcriptDist S μ t τ' *
                  intervalCondDist μ (paddedQuery S (List.ofFn τ')) x := by
              refine Finset.sum_congr rfl fun τ' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
              simp [transcriptDist, Fin.init_snoc, Fin.snoc_last]
        _ = ∑ τ' : Fin t → Fin N, transcriptDist S μ t τ' *
                ∑ x : Fin N, intervalCondDist μ (paddedQuery S (List.ofFn τ')) x := by
              refine Finset.sum_congr rfl fun τ' _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ τ' : Fin t → Fin N, transcriptDist S μ t τ' := by
              refine Finset.sum_congr rfl fun τ' _ ↦ ?_
              rw [(isFiniteProbDist_intervalCondDist hμ _).sum_eq_one, mul_one]
        _ = 1 := ih.sum_eq_one

/-- Marginalizing `transcriptDist S μ T` onto the first `k ≤ T` coordinates yields
`transcriptDist S μ k`. -/
theorem transcriptDist_marginal {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    ∀ {k T : ℕ} (hk : k ≤ T) (f : (Fin k → Fin N) → ℝ),
      ∑ τ : Fin T → Fin N, f (fun i : Fin k ↦ τ (Fin.castLE hk i)) * transcriptDist S μ T τ =
        ∑ τ' : Fin k → Fin N, f τ' * transcriptDist S μ k τ'
  | k, 0, hk, f => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rfl
  | k, T + 1, hk, f => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkT : k ≤ T := Nat.lt_succ_iff.mp hlt
      rw [sum_fin_succ_eq_sum_snoc]
      have hstep :
          ∑ τ' : Fin T → Fin N, ∑ x : Fin N,
              f (fun i : Fin k ↦ (Fin.snoc τ' x : Fin (T + 1) → Fin N) (Fin.castLE hk i)) *
                transcriptDist S μ (T + 1) (Fin.snoc τ' x) =
            ∑ τ' : Fin T → Fin N,
              f (fun i : Fin k ↦ τ' (Fin.castLE hkT i)) * transcriptDist S μ T τ' := by
        refine Finset.sum_congr rfl fun τ' _ ↦ ?_
        have hfx : ∀ x : Fin N,
            (fun i : Fin k ↦ (Fin.snoc τ' x : Fin (T + 1) → Fin N) (Fin.castLE hk i)) =
              fun i : Fin k ↦ τ' (Fin.castLE hkT i) := by
          intro x
          ext i
          have hi : (Fin.castLE hk i : Fin (T + 1)) = (Fin.castLE hkT i).castSucc := by
            ext; rfl
          rw [hi, @Fin.snoc_castSucc T (fun _ ↦ Fin N) x τ']
        calc
          ∑ x : Fin N,
              f (fun i : Fin k ↦ (Fin.snoc τ' x : Fin (T + 1) → Fin N) (Fin.castLE hk i)) *
                transcriptDist S μ (T + 1) (Fin.snoc τ' x)
              = ∑ x : Fin N,
                  (f (fun i : Fin k ↦ τ' (Fin.castLE hkT i)) * transcriptDist S μ T τ') *
                    intervalCondDist μ (paddedQuery S (List.ofFn τ')) x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [hfx x, transcriptDist, Fin.init_snoc, Fin.snoc_last, mul_assoc]
          _ = (f (fun i : Fin k ↦ τ' (Fin.castLE hkT i)) * transcriptDist S μ T τ') *
                ∑ x : Fin N, intervalCondDist μ (paddedQuery S (List.ofFn τ')) x := by
                rw [Finset.mul_sum]
          _ = f (fun i : Fin k ↦ τ' (Fin.castLE hkT i)) * transcriptDist S μ T τ' := by
                rw [(isFiniteProbDist_intervalCondDist hμ _).sum_eq_one, mul_one]
      rw [hstep]
      exact transcriptDist_marginal S hμ hkT f
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rfl

/-- Probability of halting with output `b` after at most `t` queries. -/
@[expose]
noncomputable def haltProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) (t : ℕ) (b : Bool) : ℝ :=
  ∑ τ : Fin t → Fin N,
    if haltOutcome S (List.ofFn τ) = some b then transcriptDist S μ t τ else 0

/-- Definitional unfolding of `haltProb`. -/
theorem haltProb_def {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) (t : ℕ) (b : Bool) :
    haltProb S μ t b =
      ∑ τ : Fin t → Fin N,
        if haltOutcome S (List.ofFn τ) = some b then transcriptDist S μ t τ else 0 :=
  rfl

/-- Probability of making strictly more than `t` queries. -/
@[expose]
noncomputable def contProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) (t : ℕ) : ℝ :=
  ∑ τ : Fin t → Fin N,
    if haltOutcome S (List.ofFn τ) = none then transcriptDist S μ t τ else 0

/-- `haltProb` is nonnegative. -/
theorem haltProb_nonneg {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) (b : Bool) :
    0 ≤ haltProb S μ t b := by
  refine Finset.sum_nonneg fun τ _ ↦ ?_
  split_ifs
  · exact (isFiniteProbDist_transcriptDist S hμ t).nonneg τ
  · exact le_rfl

/-- `contProb` is nonnegative. -/
theorem contProb_nonneg {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) :
    0 ≤ contProb S μ t := by
  refine Finset.sum_nonneg fun τ _ ↦ ?_
  split_ifs
  · exact (isFiniteProbDist_transcriptDist S hμ t).nonneg τ
  · exact le_rfl

/-- Probability conservation at horizon `t`: `p_halt(true) + p_halt(false) + p_cont = 1`. -/
theorem haltProb_add_haltProb_add_contProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) :
    haltProb S μ t true + haltProb S μ t false + contProb S μ t = 1 := by
  unfold haltProb contProb
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    ∑ τ : Fin t → Fin N,
        ((if haltOutcome S (List.ofFn τ) = some true then transcriptDist S μ t τ else 0) +
         (if haltOutcome S (List.ofFn τ) = some false then transcriptDist S μ t τ else 0) +
         (if haltOutcome S (List.ofFn τ) = none then transcriptDist S μ t τ else 0))
        = ∑ τ : Fin t → Fin N, transcriptDist S μ t τ := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          cases haltOutcome S (List.ofFn τ) with
          | none => simp
          | some b => cases b <;> simp
    _ = 1 := (isFiniteProbDist_transcriptDist S hμ t).sum_eq_one

/-- `haltProb S μ t b ≤ 1`. -/
theorem haltProb_le_one {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) (b : Bool) :
    haltProb S μ t b ≤ 1 := by
  have h1 := haltProb_add_haltProb_add_contProb S hμ t
  have ht := haltProb_nonneg S hμ t true
  have hf := haltProb_nonneg S hμ t false
  have hc := contProb_nonneg S hμ t
  cases b <;> linarith

/-- `contProb S μ t ≤ 1`. -/
theorem contProb_le_one {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) :
    contProb S μ t ≤ 1 := by
  have h1 := haltProb_add_haltProb_add_contProb S hμ t
  have ht := haltProb_nonneg S hμ t true
  have hf := haltProb_nonneg S hμ t false
  linarith

/-- One-step monotonicity of `haltProb`: `p_halt(t, b) ≤ p_halt(t + 1, b)`. -/
theorem haltProb_mono_step {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) (b : Bool) :
    haltProb S μ t b ≤ haltProb S μ (t + 1) b := by
  unfold haltProb
  rw [sum_fin_succ_eq_sum_snoc]
  calc
    ∑ τ : Fin t → Fin N,
        (if haltOutcome S (List.ofFn τ) = some b then transcriptDist S μ t τ else 0)
      = ∑ τ : Fin t → Fin N, ∑ x : Fin N,
          (if haltOutcome S (List.ofFn τ) = some b then
            transcriptDist S μ (t + 1) (Fin.snoc τ x) else 0) := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          split_ifs with h
          · simp only [transcriptDist, Fin.init_snoc, Fin.snoc_last, ← Finset.mul_sum]
            rw [(isFiniteProbDist_intervalCondDist hμ _).sum_eq_one, mul_one]
          · simp
    _ ≤ ∑ τ : Fin t → Fin N, ∑ x : Fin N,
          (if haltOutcome S (List.ofFn (Fin.snoc τ x)) = some b then
            transcriptDist S μ (t + 1) (Fin.snoc τ x) else 0) := by
          refine Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            rw [list_ofFn_snoc] at h2
            exact h2 (haltOutcome_append_singleton_of_some S (List.ofFn τ) x h1)
          · exact (isFiniteProbDist_transcriptDist S hμ (t + 1)).nonneg _
          · exact le_rfl

/-- Monotonicity of `haltProb` for `t ≤ s`. -/
theorem haltProb_mono {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (b : Bool)
    {t s : ℕ} (hts : t ≤ s) :
    haltProb S μ t b ≤ haltProb S μ s b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (Nat.le_add_right t d)).trans (haltProb_mono_step S hμ (t + d) b)

/-- One-step antitonicity of `contProb`: `p_cont(t + 1) ≤ p_cont(t)`. -/
theorem contProb_anti_step {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) :
    contProb S μ (t + 1) ≤ contProb S μ t := by
  unfold contProb
  rw [sum_fin_succ_eq_sum_snoc]
  calc
    ∑ τ : Fin t → Fin N, ∑ x : Fin N,
        (if haltOutcome S (List.ofFn (Fin.snoc τ x)) = none then
          transcriptDist S μ (t + 1) (Fin.snoc τ x) else 0)
        ≤ ∑ τ : Fin t → Fin N, ∑ x : Fin N,
            (if haltOutcome S (List.ofFn τ) = none then
              transcriptDist S μ (t + 1) (Fin.snoc τ x) else 0) := by
          refine Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            rw [list_ofFn_snoc] at h1
            exact h2 (haltOutcome_of_append_singleton_none S (List.ofFn τ) x h1)
          · exact (isFiniteProbDist_transcriptDist S hμ (t + 1)).nonneg _
          · exact le_rfl
    _ = ∑ τ : Fin t → Fin N,
          if haltOutcome S (List.ofFn τ) = none then transcriptDist S μ t τ else 0 := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          split_ifs with h
          · simp only [transcriptDist, Fin.init_snoc, Fin.snoc_last, ← Finset.mul_sum]
            rw [(isFiniteProbDist_intervalCondDist hμ _).sum_eq_one, mul_one]
          · simp

/-- Antitonicity of `contProb` for `t ≤ s`. -/
theorem contProb_anti {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) {t s : ℕ} (hts : t ≤ s) :
    contProb S μ s ≤ contProb S μ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (contProb_anti_step S hμ (t + d)).trans (ih (Nat.le_add_right t d))

/-- Future halting bound: for `t ≤ s`, `p_halt(s, b) ≤ p_halt(t, b) + p_cont(t)`. -/
theorem haltProb_le_add_contProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (b : Bool)
    {t s : ℕ} (hts : t ≤ s) :
    haltProb S μ s b ≤ haltProb S μ t b + contProb S μ t := by
  have hcons_s := haltProb_add_haltProb_add_contProb S hμ s
  have hcons_t := haltProb_add_haltProb_add_contProb S hμ t
  have hmono := haltProb_mono S hμ (!b) hts
  have hcs : 0 ≤ contProb S μ s := contProb_nonneg S hμ s
  cases b <;> simp only [Bool.not_true, Bool.not_false] at hmono <;> linarith

/-- Acceptance probability `acc(S, μ) = sup_{t ∈ ℕ} p_halt(S, μ, t, true)`. -/
@[expose]
noncomputable def acceptProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) : ℝ :=
  ⨆ t : ℕ, haltProb S μ t true

/-- Rejection probability `rej(S, μ) = sup_{t ∈ ℕ} p_halt(S, μ, t, false)`. -/
@[expose]
noncomputable def rejectProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) : ℝ :=
  ⨆ t : ℕ, haltProb S μ t false

/-- Expected query count `eq(S, μ) = ∑_{t=0}^∞ p_cont(S, μ, t) ∈ [0, ∞]`. -/
@[expose]
noncomputable def expectedQueries {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (contProb S μ t)

/-- Hard query-budget truncation `trunc_T(S)`: agrees with `S` on histories of length `< T`, and
forces halting (converting queries to rejection `false`) on histories of length `≥ T`. -/
@[expose]
def truncStrategy {N : ℕ} (T : ℕ) (S : DetIntervalStrategy N) : DetIntervalStrategy N :=
  fun h ↦
    if h.length < T then S h
    else
      match S h with
      | Sum.inl b => Sum.inl b
      | Sum.inr _ => Sum.inl false

/-- Range of `t ↦ haltProb S μ t b` is bounded above by `1`. -/
theorem bddAbove_haltProb {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) (b : Bool) :
    BddAbove (Set.range fun t : ℕ ↦ haltProb S μ t b) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact haltProb_le_one S hμ t b⟩

/-- `0 ≤ acceptProb S μ` and `acceptProb S μ ≤ 1`. -/
theorem acceptProb_mem_Icc {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    acceptProb S μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact (haltProb_nonneg S hμ 0 true).trans (le_ciSup (bddAbove_haltProb S hμ true) 0)
  · exact ciSup_le fun t ↦ haltProb_le_one S hμ t true

/-- `0 ≤ rejectProb S μ` and `rejectProb S μ ≤ 1`. -/
theorem rejectProb_mem_Icc {N : ℕ} [NeZero N] (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    rejectProb S μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact (haltProb_nonneg S hμ 0 false).trans (le_ciSup (bddAbove_haltProb S hμ false) 0)
  · exact ciSup_le fun t ↦ haltProb_le_one S hμ t false

private theorem haltOutcome_truncStrategy_lt {N : ℕ} (T : ℕ) (S : DetIntervalStrategy N)
    {h : List (Fin N)} (hh : h.length < T) :
    haltOutcome (truncStrategy T S) h = haltOutcome S h := by
  unfold haltOutcome
  refine list_findSome?_congr fun k _ ↦ ?_
  have hlen : (h.take k).length < T := by
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_right k h.length) hh
  simp only [truncStrategy, hlen, ↓reduceIte]

private theorem paddedQuery_truncStrategy_lt {N : ℕ} [NeZero N] (T : ℕ)
    (S : DetIntervalStrategy N) {h : List (Fin N)} (hh : h.length < T) :
    paddedQuery (truncStrategy T S) h = paddedQuery S h := by
  simp only [paddedQuery, haltOutcome_truncStrategy_lt T S hh, truncStrategy, hh, ↓reduceIte]

/-- Transcript agreement under truncation: `Λ_T(trunc_T(S), μ) = Λ_T(S, μ)`. -/
theorem transcriptDist_truncStrategy {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) :
    transcriptDist (truncStrategy T S) μ T = transcriptDist S μ T := by
  ext τ
  rw [transcriptDist_eq_prod, transcriptDist_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlen : ((List.ofFn τ).take i.val).length < T :=
    (List.length_take_le i.val _).trans_lt i.isLt
  rw [paddedQuery_truncStrategy_lt T S hlen]

/-- Characterization of halting with `true` at step `T` for `truncStrategy T S`. -/
theorem haltOutcome_truncStrategy_eq_some_true_iff {N : ℕ} (T : ℕ) (S : DetIntervalStrategy N)
    {h : List (Fin N)} (hh : h.length = T) :
    haltOutcome (truncStrategy T S) h = some true ↔ haltOutcome S h = some true := by
  rw [haltOutcome_eq_some_iff, haltOutcome_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hinr, hinl⟩
    refine ⟨k, hk, fun i hik ↦ ?_, ?_⟩
    · have hikT : i < T := hik.trans_le (hk.trans_eq hh)
      have hlen : (h.take i).length < T := (List.length_take_le i h).trans_lt hikT
      obtain ⟨q, hq⟩ := hinr i hik
      simp only [truncStrategy, hlen, ↓reduceIte] at hq
      exact ⟨q, hq⟩
    · by_cases hlt : (h.take k).length < T
      · simp only [truncStrategy, hlt, ↓reduceIte] at hinl
        exact hinl
      · simp only [truncStrategy, hlt, ↓reduceIte] at hinl
        cases hSk : S (h.take k) with
        | inl b => simp only [hSk, Sum.inl.injEq] at hinl; exact hSk ▸ congrArg Sum.inl hinl
        | inr q => simp [hSk] at hinl
  · rintro ⟨k, hk, hinr, hinl⟩
    refine ⟨k, hk, fun i hik ↦ ?_, ?_⟩
    · have hikT : i < T := hik.trans_le (hk.trans_eq hh)
      have hlen : (h.take i).length < T := (List.length_take_le i h).trans_lt hikT
      obtain ⟨q, hq⟩ := hinr i hik
      simp only [truncStrategy, hlen, ↓reduceIte, hq]
      exact ⟨q, rfl⟩
    · simp only [truncStrategy]
      split_ifs
      · exact hinl
      · simp [hinl]

/-- On any length-`T` history, `truncStrategy T S` never returns `none` for `haltOutcome`. -/
theorem haltOutcome_truncStrategy_ne_none {N : ℕ} (T : ℕ) (S : DetIntervalStrategy N)
    {h : List (Fin N)} (hh : h.length = T) :
    haltOutcome (truncStrategy T S) h ≠ none := by
  intro hnone
  rw [haltOutcome_eq_none_iff] at hnone
  obtain ⟨q, hq⟩ := hnone T (le_of_eq hh.symm)
  have hlen : (h.take T).length = T := by
    rw [List.length_take, hh, min_self]
  simp only [truncStrategy, hlen, lt_self_iff_false, ↓reduceIte] at hq
  cases hST : S (h.take T) <;> simp [hST] at hq

/-- Characterization of halting with `false` at step `T` for `truncStrategy T S`. -/
theorem haltOutcome_truncStrategy_eq_some_false_iff {N : ℕ} (T : ℕ) (S : DetIntervalStrategy N)
    {h : List (Fin N)} (hh : h.length = T) :
    haltOutcome (truncStrategy T S) h = some false ↔
      haltOutcome S h = some false ∨ haltOutcome S h = none := by
  have hne := haltOutcome_truncStrategy_ne_none T S hh
  have htrue := haltOutcome_truncStrategy_eq_some_true_iff T S hh
  cases hres : haltOutcome (truncStrategy T S) h with
  | none => exact (hne hres).elim
  | some b =>
    cases b
    · simp only [true_iff]
      cases hS : haltOutcome S h with
      | none => exact Or.inr rfl
      | some b' =>
        cases b'
        · exact Or.inl rfl
        · exfalso
          have := htrue.mpr hS
          rw [hres] at this
          exact absurd this (by simp)
    · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
      have hStrue : haltOutcome S h = some true := htrue.mp hres
      rw [hStrue]
      exact ⟨by simp, by simp⟩

/-- Exact acceptance probability at horizon `T` after truncation. -/
theorem haltProb_truncStrategy_true {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) :
    haltProb (truncStrategy T S) μ T true = haltProb S μ T true := by
  unfold haltProb
  rw [transcriptDist_truncStrategy]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hlen : (List.ofFn τ).length = T := List.length_ofFn
  simp only [haltOutcome_truncStrategy_eq_some_true_iff T S hlen]

/-- Exact rejection probability at horizon `T` after truncation. -/
theorem haltProb_truncStrategy_false {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    (μ : Fin N → ℝ) :
    haltProb (truncStrategy T S) μ T false = haltProb S μ T false + contProb S μ T := by
  unfold haltProb contProb
  rw [transcriptDist_truncStrategy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hlen : (List.ofFn τ).length = T := List.length_ofFn
  have hiff := haltOutcome_truncStrategy_eq_some_false_iff T S hlen
  cases hres : haltOutcome S (List.ofFn τ) with
  | none =>
    have htr : haltOutcome (truncStrategy T S) (List.ofFn τ) = some false :=
      hiff.mpr (Or.inr hres)
    simp [htr]
  | some b =>
    cases b
    · have htr : haltOutcome (truncStrategy T S) (List.ofFn τ) = some false :=
        hiff.mpr (Or.inl hres)
      simp [htr]
    · have hntr : haltOutcome (truncStrategy T S) (List.ofFn τ) ≠ some false := by
        intro hc
        rcases hiff.mp hc with hfalse | hnone
        · rw [hres] at hfalse; cases hfalse
        · rw [hres] at hnone; cases hnone
      simp [hntr]

/-- Truncation bound for acceptance:
`acc(S, μ) - p_cont(S, μ, T) ≤ p_halt(trunc_T(S), μ, T, true)`. -/
theorem acceptProb_sub_contProb_le {N : ℕ} [NeZero N] (T : ℕ) (S : DetIntervalStrategy N)
    {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    acceptProb S μ - contProb S μ T ≤ haltProb (truncStrategy T S) μ T true := by
  rw [haltProb_truncStrategy_true]
  have hsup : acceptProb S μ ≤ haltProb S μ T true + contProb S μ T := by
    refine ciSup_le fun s ↦ ?_
    rcases le_total s T with hst | hts
    · exact (haltProb_mono S hμ true hst).trans (le_add_of_nonneg_right (contProb_nonneg S hμ T))
    · exact haltProb_le_add_contProb S hμ true hts
  linarith

/-- Truncation bound for rejection: `rej(S, μ) ≤ p_halt(trunc_T(S), μ, T, false)`. -/
theorem rejectProb_le_haltProb_truncStrategy {N : ℕ} [NeZero N] (T : ℕ)
    (S : DetIntervalStrategy N) {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    rejectProb S μ ≤ haltProb (truncStrategy T S) μ T false := by
  rw [haltProb_truncStrategy_false]
  refine ciSup_le fun s ↦ ?_
  rcases le_total s T with hst | hts
  · exact (haltProb_mono S hμ false hst).trans (le_add_of_nonneg_right (contProb_nonneg S hμ T))
  · exact haltProb_le_add_contProb S hμ false hts

/-- Deterministic Markov inequality on continuation probability in `[0, ∞]`. -/
theorem mul_contProb_le_expectedQueries {N : ℕ} [NeZero N] (T : ℕ)
    (S : DetIntervalStrategy N) {μ : Fin N → ℝ} (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    ((T + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (contProb S μ T) ≤ expectedQueries S μ := by
  unfold expectedQueries
  calc
    ((T + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (contProb S μ T)
        = ∑ _t ∈ Finset.range (T + 1), ENNReal.ofReal (contProb S μ T) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range (T + 1), ENNReal.ofReal (contProb S μ t) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_range] at ht
          exact ENNReal.ofReal_le_ofReal (contProb_anti S hμ (Nat.le_of_lt_succ ht))
    _ ≤ ∑' t : ℕ, ENNReal.ofReal (contProb S μ t) := sum_le_tsum (Finset.range (T + 1))

/-- A randomized interval-conditional algorithm over a probability space `(Ω, P)` assigns to each
`ω : Ω` a deterministic adaptive strategy `strategy ω` whose action at every finite history `h` is
measurable. -/
structure RandIntervalAlgorithm (N : ℕ) (Ω : Type u) [MeasurableSpace Ω] where
  /-- Underlying probability measure on `Ω`. -/
  prob : Measure Ω
  /-- Proof that `prob` is a probability measure. -/
  isProb : IsProbabilityMeasure prob
  /-- Family of deterministic adaptive strategies indexed by `ω ∈ Ω`. -/
  strategy : Ω → DetIntervalStrategy N
  /-- Measurability of each history-evaluation event `{ω | strategy ω h = a}`. -/
  measurable_strategy : ∀ (h : List (Fin N)) (a : Bool ⊕ IntervalQuery N),
    MeasurableSet {ω | strategy ω h = a}

namespace RandIntervalAlgorithm

instance {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (A : RandIntervalAlgorithm N Ω) :
    IsProbabilityMeasure A.prob :=
  A.isProb

/-- Expected acceptance probability `acc(A, μ) = ∫ ω, acc(S_ω, μ) ∂P`. -/
@[expose]
noncomputable def acceptProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) : ℝ :=
  ∫ ω, _root_.PaperLib.Statistics.HypothesisTesting.acceptProb (A.strategy ω) μ ∂A.prob

/-- Expected rejection probability `rej(A, μ) = ∫ ω, rej(S_ω, μ) ∂P`. -/
@[expose]
noncomputable def rejectProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) : ℝ :=
  ∫ ω, _root_.PaperLib.Statistics.HypothesisTesting.rejectProb (A.strategy ω) μ ∂A.prob

/-- Expected query complexity `eq(A, μ) = ∫⁻ ω, eq(S_ω, μ) ∂P ∈ [0, ∞]`. -/
@[expose]
noncomputable def expectedQueries {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, _root_.PaperLib.Statistics.HypothesisTesting.expectedQueries (A.strategy ω) μ ∂A.prob

/-- Predicate asserting that `A` `ε`-tests uniformity on `Fin N` with success probability at least
`2 / 3`: `acc(A, U_N) ≥ 2 / 3` and `rej(A, μ) ≥ 2 / 3` whenever `d_TV(μ, U_N) > ε`. -/
@[expose]
def TestsUniformity {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (ε : ℝ) : Prop :=
  (2 / 3 : ℝ) ≤ A.acceptProb (uniformFin N) ∧
    ∀ μ : Fin N → ℝ, _root_.Statistics.IsFiniteProbDist μ →
      ε < _root_.Statistics.finiteTVDist μ (uniformFin N) → (2 / 3 : ℝ) ≤ A.rejectProb μ

end RandIntervalAlgorithm

private theorem measurableSet_haltOutcome_eq_some {N : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (h : List (Fin N)) (b : Bool) :
    MeasurableSet {ω | haltOutcome (A.strategy ω) h = some b} := by
  have heq : {ω | haltOutcome (A.strategy ω) h = some b} =
      ⋃ k ∈ Finset.range (h.length + 1),
        (⋂ i ∈ Finset.range k, ⋃ q : IntervalQuery N,
          {ω | A.strategy ω (h.take i) = Sum.inr q}) ∩
          {ω | A.strategy ω (h.take k) = Sum.inl b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, haltOutcome_eq_some_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_range, Set.mem_iInter, exists_prop]
    constructor
    · rintro ⟨k, hk, hinr, hinl⟩
      exact ⟨k, Nat.lt_succ_of_le hk, hinr, hinl⟩
    · rintro ⟨k, hk, hinr, hinl⟩
      exact ⟨k, Nat.le_of_lt_succ hk, hinr, hinl⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun i _ ↦ ?_
    exact MeasurableSet.iUnion fun q ↦ A.measurable_strategy (h.take i) (Sum.inr q)
  · exact A.measurable_strategy (h.take k) (Sum.inl b)

private theorem measurableSet_haltOutcome_eq_none {N : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (h : List (Fin N)) :
    MeasurableSet {ω | haltOutcome (A.strategy ω) h = none} := by
  have heq : {ω | haltOutcome (A.strategy ω) h = none} =
      ⋂ k ∈ Finset.range (h.length + 1), ⋃ q : IntervalQuery N,
        {ω | A.strategy ω (h.take k) = Sum.inr q} := by
    ext ω
    simp only [Set.mem_ofPred_eq, haltOutcome_eq_none_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_iUnion]
    exact ⟨fun H k hk ↦ H k (Nat.le_of_lt_succ hk), fun H k hk ↦ H k (Nat.lt_succ_of_le hk)⟩
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
  exact MeasurableSet.iUnion fun q ↦ A.measurable_strategy (h.take k) (Sum.inr q)

private theorem measurableSet_paddedQuery_eq {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (h : List (Fin N)) (q : IntervalQuery N) :
    MeasurableSet {ω | paddedQuery (A.strategy ω) h = q} := by
  by_cases hq : q = IntervalQuery.singletonZero
  · subst hq
    have hcomp : {ω | paddedQuery (A.strategy ω) h = IntervalQuery.singletonZero} =
        ({ω | haltOutcome (A.strategy ω) h = none} ∩
          {ω | A.strategy ω h = Sum.inr IntervalQuery.singletonZero}) ∪
        ({ω | haltOutcome (A.strategy ω) h = none}ᶜ ∪
          ⋃ b : Bool, {ω | A.strategy ω h = Sum.inl b}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, paddedQuery]
      cases hh : haltOutcome (A.strategy ω) h <;> cases hs : A.strategy ω h <;> simp
    rw [hcomp]
    refine (MeasurableSet.inter (measurableSet_haltOutcome_eq_none A h)
      (A.measurable_strategy h (Sum.inr IntervalQuery.singletonZero))).union
      ((measurableSet_haltOutcome_eq_none A h).compl.union
        (MeasurableSet.iUnion fun b ↦ A.measurable_strategy h (Sum.inl b)))
  · have hcomp : {ω | paddedQuery (A.strategy ω) h = q} =
        {ω | haltOutcome (A.strategy ω) h = none} ∩ {ω | A.strategy ω h = Sum.inr q} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, paddedQuery]
      cases hh : haltOutcome (A.strategy ω) h <;> cases hs : A.strategy ω h <;>
        simp [Ne.symm hq, eq_comm]
    rw [hcomp]
    exact (measurableSet_haltOutcome_eq_none A h).inter (A.measurable_strategy h (Sum.inr q))

private theorem measurable_transcriptDist_eval {N : ℕ} [NeZero N] {Ω : Type u}
    [MeasurableSpace Ω] (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ)
    (t : ℕ) (τ : Fin t → Fin N) :
    Measurable fun ω ↦ transcriptDist (A.strategy ω) μ t τ := by
  have heq : (fun ω ↦ transcriptDist (A.strategy ω) μ t τ) =
      fun ω ↦ ∏ i : Fin t, ∑ q : IntervalQuery N,
        Set.indicator {ω' | paddedQuery (A.strategy ω') ((List.ofFn τ).take i.val) = q}
          (fun _ ↦ intervalCondDist μ q (τ i)) ω := by
    ext ω
    rw [transcriptDist_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (paddedQuery (A.strategy ω) ((List.ofFn τ).take i.val))]
    · simp
    · intro q _ hne
      simp [Set.indicator, hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heq]
  refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_sum _ fun q _ ↦ ?_
  exact measurable_const.indicator (measurableSet_paddedQuery_eq A ((List.ofFn τ).take i.val) q)

/-- Measurability of `ω ↦ haltProb (A.strategy ω) μ t b`. -/
theorem measurable_haltProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) (t : ℕ) (b : Bool) :
    Measurable fun ω ↦ haltProb (A.strategy ω) μ t b := by
  unfold haltProb
  refine Finset.measurable_sum _ fun τ _ ↦ ?_
  have heq : (fun ω ↦ if haltOutcome (A.strategy ω) (List.ofFn τ) = some b then
      transcriptDist (A.strategy ω) μ t τ else 0) =
      Set.indicator {ω | haltOutcome (A.strategy ω) (List.ofFn τ) = some b}
        (fun ω ↦ transcriptDist (A.strategy ω) μ t τ) := by
    ext ω; simp [Set.indicator]
  rw [heq]
  exact (measurable_transcriptDist_eval A μ t τ).indicator
    (measurableSet_haltOutcome_eq_some A (List.ofFn τ) b)

/-- Measurability of `ω ↦ contProb (A.strategy ω) μ t`. -/
theorem measurable_contProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) (t : ℕ) :
    Measurable fun ω ↦ contProb (A.strategy ω) μ t := by
  unfold contProb
  refine Finset.measurable_sum _ fun τ _ ↦ ?_
  have heq : (fun ω ↦ if haltOutcome (A.strategy ω) (List.ofFn τ) = none then
      transcriptDist (A.strategy ω) μ t τ else 0) =
      Set.indicator {ω | haltOutcome (A.strategy ω) (List.ofFn τ) = none}
        (fun ω ↦ transcriptDist (A.strategy ω) μ t τ) := by
    ext ω; simp [Set.indicator]
  rw [heq]
  exact (measurable_transcriptDist_eval A μ t τ).indicator
    (measurableSet_haltOutcome_eq_none A (List.ofFn τ))

/-- Measurability of `ω ↦ acceptProb (A.strategy ω) μ`. -/
theorem measurable_acceptProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) :
    Measurable fun ω ↦ acceptProb (A.strategy ω) μ :=
  Measurable.iSup fun t ↦ measurable_haltProb A μ t true

/-- Measurability of `ω ↦ rejectProb (A.strategy ω) μ`. -/
theorem measurable_rejectProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) :
    Measurable fun ω ↦ rejectProb (A.strategy ω) μ :=
  Measurable.iSup fun t ↦ measurable_haltProb A μ t false

/-- Measurability of `ω ↦ expectedQueries (A.strategy ω) μ`. -/
theorem measurable_expectedQueries {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) (μ : Fin N → ℝ) :
    Measurable fun ω ↦ expectedQueries (A.strategy ω) μ := by
  have heq : (fun ω ↦ expectedQueries (A.strategy ω) μ) =
      fun ω ↦ ⨆ s : Finset ℕ, ∑ t ∈ s, ENNReal.ofReal (contProb (A.strategy ω) μ t) := by
    ext ω
    unfold expectedQueries
    exact tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun t _ ↦
    (measurable_contProb A μ t).ennreal_ofReal

/-- Integrability of `ω ↦ contProb (A.strategy ω) μ t`. -/
theorem integrable_contProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) {μ : Fin N → ℝ}
    (hμ : _root_.Statistics.IsFiniteProbDist μ) (t : ℕ) :
    Integrable (fun ω ↦ contProb (A.strategy ω) μ t) A.prob := by
  refine Integrable.of_bound (measurable_contProb A μ t).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (contProb_nonneg (A.strategy ω) hμ t)]
  exact contProb_le_one (A.strategy ω) hμ t

/-- Integrability of `ω ↦ acceptProb (A.strategy ω) μ`. -/
theorem integrable_acceptProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) {μ : Fin N → ℝ}
    (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    Integrable (fun ω ↦ acceptProb (A.strategy ω) μ) A.prob := by
  refine Integrable.of_bound (measurable_acceptProb A μ).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  have hmem := acceptProb_mem_Icc (A.strategy ω) hμ
  rw [Real.norm_of_nonneg hmem.left]
  exact hmem.right

/-- Integrability of `ω ↦ rejectProb (A.strategy ω) μ`. -/
theorem integrable_rejectProb {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) {μ : Fin N → ℝ}
    (hμ : _root_.Statistics.IsFiniteProbDist μ) :
    Integrable (fun ω ↦ rejectProb (A.strategy ω) μ) A.prob := by
  refine Integrable.of_bound (measurable_rejectProb A μ).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  have hmem := rejectProb_mem_Icc (A.strategy ω) hμ
  rw [Real.norm_of_nonneg hmem.left]
  exact hmem.right

/-- Integrability of `ω ↦ haltProb (truncStrategy T (A.strategy ω)) μ T b`. -/
theorem integrable_haltProb_truncStrategy {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) {μ : Fin N → ℝ}
    (hμ : _root_.Statistics.IsFiniteProbDist μ) (T : ℕ) (b : Bool) :
    Integrable (fun ω ↦ haltProb (truncStrategy T (A.strategy ω)) μ T b) A.prob := by
  have heq : (fun ω ↦ haltProb (truncStrategy T (A.strategy ω)) μ T b) =
      if b then fun ω ↦ haltProb (A.strategy ω) μ T true
      else fun ω ↦ haltProb (A.strategy ω) μ T false + contProb (A.strategy ω) μ T := by
    ext ω
    cases b
    · simp [haltProb_truncStrategy_false]
    · simp [haltProb_truncStrategy_true]
  rw [heq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hint_f : Integrable (fun ω ↦ haltProb (A.strategy ω) μ T false) A.prob := by
      refine Integrable.of_bound (measurable_haltProb A μ T false).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (haltProb_nonneg (A.strategy ω) hμ T false)]
      exact haltProb_le_one (A.strategy ω) hμ T false
    exact hint_f.add (integrable_contProb A hμ T)
  · simp only [↓reduceIte]
    refine Integrable.of_bound (measurable_haltProb A μ T true).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (haltProb_nonneg (A.strategy ω) hμ T true)]
    exact haltProb_le_one (A.strategy ω) hμ T true

/-- Randomized Markov truncation bound: if `eq(A, μ) ≤ Qexp`, then
`∫ ω, p_cont(S_ω, μ, T) ∂P ≤ Qexp / (T + 1)`. -/
theorem rand_contProb_integral_le {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    (A : RandIntervalAlgorithm N Ω) {μ : Fin N → ℝ}
    (hμ : _root_.Statistics.IsFiniteProbDist μ) (T : ℕ) {Qexp : ℝ} (hQ_nonneg : 0 ≤ Qexp)
    (hQ : A.expectedQueries μ ≤ ENNReal.ofReal Qexp) :
    (∫ ω, contProb (A.strategy ω) μ T ∂A.prob) ≤ Qexp / ((T + 1 : ℕ) : ℝ) := by
  have hint := integrable_contProb A hμ T
  have hlint : ∫⁻ ω, ENNReal.ofReal (contProb (A.strategy ω) μ T) ∂A.prob =
      ENNReal.ofReal (∫ ω, contProb (A.strategy ω) μ T ∂A.prob) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦
      contProb_nonneg (A.strategy ω) hμ T)]
  have hmul : ((T + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (∫ ω, contProb (A.strategy ω) μ T ∂A.prob) ≤
      ENNReal.ofReal Qexp := by
    rw [← hlint, ← lintegral_const_mul _ (measurable_contProb A μ T).ennreal_ofReal]
    calc
      ∫⁻ ω, ((T + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (contProb (A.strategy ω) μ T) ∂A.prob
          ≤ ∫⁻ ω, expectedQueries (A.strategy ω) μ ∂A.prob :=
            lintegral_mono fun ω ↦ mul_contProb_le_expectedQueries T (A.strategy ω) hμ
      _ = A.expectedQueries μ := rfl
      _ ≤ ENNReal.ofReal Qexp := hQ
  have hmul_real : ((T + 1 : ℕ) : ℝ) * (∫ ω, contProb (A.strategy ω) μ T ∂A.prob) ≤ Qexp := by
    have h1 : ENNReal.ofReal (((T + 1 : ℕ) : ℝ) * (∫ ω, contProb (A.strategy ω) μ T ∂A.prob)) ≤
        ENNReal.ofReal Qexp := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      exact hmul
    exact (ENNReal.ofReal_le_ofReal_iff hQ_nonneg).mp h1
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  exact (le_div_iff₀ hTpos).mpr (by linarith)

end HypothesisTesting

end PaperLib.Statistics

end

