module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Kernel.Invariance

/-!
# Multi-Step Lindley Telescoping and Universal Parallel-Queue Lower Bounds

Discrete-time Lindley reflection identities, multi-step unused-service telescoping bounds over
finite horizons, stationary unused-service conservation, the Eryilmaz–Srikant (2012, Lemma 5)
universal quadratic drift lower bound for steady-state parallel queueing systems with exact
`n * Smax` boundary-idle correction, its single-server specialization, and a concrete
`[Nontrivial]` tightness witness on `ℕ`.

## Main declarations

- `ProbabilityTheory.lindleyQueueNext`, `ProbabilityTheory.lindleyUnusedService`,
  `ProbabilityTheory.lindleyQueueNext_cast_add`,
  `ProbabilityTheory.lindleyQueueNext_mul_unusedService`,
  `ProbabilityTheory.lindleyUnusedService_le`, `ProbabilityTheory.lindleyQueueNext_le_add`:
  one-step discrete-time Lindley queue-length update, unused service, work conservation, and
  complementarity.
- `ProbabilityTheory.lindleyTrajectory_telescoping`,
  `ProbabilityTheory.lindleyTrajectory_end_mul_sum_unused_eq`,
  `ProbabilityTheory.lindleyTrajectory_end_mul_sum_unused_le`,
  `ProbabilityTheory.lindleyQueueTrajectory`, `ProbabilityTheory.lindleyUnusedTrajectory`:
  multi-step Lindley trajectory telescoping and cumulative unused-service cross-term bounds.
- `ProbabilityTheory.stationary_sum_unusedService_eq`,
  `ProbabilityTheory.eryilmaz_srikant_parallel_queue_mean_lower_bound`,
  `ProbabilityTheory.eryilmaz_srikant_parallel_queue_lower_bound`,
  `ProbabilityTheory.eryilmaz_srikant_parallel_queue_coord_lower_bound`,
  `ProbabilityTheory.eryilmaz_srikant_single_server_lower_bound`: stationary unused-service
  conservation and universal steady-state expected queue-length lower bounds.
- `ProbabilityTheory.parallelTightWitnessPMF`, `ProbabilityTheory.parallelTightWitnessKernel`,
  `ProbabilityTheory.parallelTightWitnessStationaryPMF`,
  `ProbabilityTheory.parallelTightWitnessStationaryMeasure`,
  `ProbabilityTheory.eryilmaz_srikant_parallel_queue_tightness_witness`,
  `ProbabilityTheory.exists_nontrivial_parallel_queue_tight_witness`: concrete `[Nontrivial]`
  Markov chain witness showing non-vacuity and exact sharpness of the `n * Smax` term.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Discrete-Time Lindley Reflection and Multi-Step Telescoping -/

section LindleyReflectionAndTelescoping

/-- One-step discrete-time Lindley queue-length update `q + a - s`. -/
def lindleyQueueNext (q a s : ℕ) : ℕ := q + a - s

/-- Definitional equation for `ProbabilityTheory.lindleyQueueNext`. -/
lemma lindleyQueueNext_def : lindleyQueueNext = fun q a s ↦ q + a - s := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lindleyQueueNext`. -/
@[simp, grind =] lemma lindleyQueueNext_apply (q a s : ℕ) :
    lindleyQueueNext q a s = q + a - s := rfl

/-- One-step discrete-time Lindley unused service `s - (q + a)`. -/
def lindleyUnusedService (q a s : ℕ) : ℕ := s - (q + a)

/-- Definitional equation for `ProbabilityTheory.lindleyUnusedService`. -/
lemma lindleyUnusedService_def : lindleyUnusedService = fun q a s ↦ s - (q + a) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lindleyUnusedService`. -/
@[simp, grind =] lemma lindleyUnusedService_apply (q a s : ℕ) :
    lindleyUnusedService q a s = s - (q + a) := rfl

/-- Natural-number one-step Lindley conservation identity `q' + s = q + a + u`. -/
lemma lindleyQueueNext_add_eq_add_unusedService (q a s : ℕ) :
    lindleyQueueNext q a s + s = q + a + lindleyUnusedService q a s := by
  simp only [lindleyQueueNext_apply, lindleyUnusedService_apply]; omega

/-- Real-cast one-step Lindley conservation identity
`(lindleyQueueNext q a s : ℝ) = (q : ℝ) + (a : ℝ) - (s : ℝ) + (lindleyUnusedService q a s : ℝ)`. -/
theorem lindleyQueueNext_cast_add (q a s : ℕ) :
    (lindleyQueueNext q a s : ℝ) =
      (q : ℝ) + (a : ℝ) - (s : ℝ) + (lindleyUnusedService q a s : ℝ) := by
  have hnat : ((lindleyQueueNext q a s + s : ℕ) : ℝ) =
      ((q + a + lindleyUnusedService q a s : ℕ) : ℝ) :=
    congrArg Nat.cast (lindleyQueueNext_add_eq_add_unusedService q a s)
  push_cast at hnat
  linarith

/-- One-step Lindley complementarity:
`(lindleyQueueNext q a s : ℝ) * (lindleyUnusedService q a s : ℝ) = 0`. -/
theorem lindleyQueueNext_mul_unusedService (q a s : ℕ) :
    (lindleyQueueNext q a s : ℝ) * (lindleyUnusedService q a s : ℝ) = 0 := by
  simp only [lindleyQueueNext_apply, lindleyUnusedService_apply]
  rcases le_total (q + a) s with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero]

/-- Upper bound `lindleyUnusedService q a s ≤ s` on one-step unused service. -/
theorem lindleyUnusedService_le (q a s : ℕ) : lindleyUnusedService q a s ≤ s :=
  Nat.sub_le s (q + a)

/-- Upper bound `lindleyQueueNext q a s ≤ q + a` on one-step next queue length. -/
theorem lindleyQueueNext_le_add (q a s : ℕ) : lindleyQueueNext q a s ≤ q + a :=
  Nat.sub_le (q + a) s

private lemma lindleyTrajectory_telescoping_of_le (q a s u : ℕ → ℕ) {T : ℕ}
    (hq : ∀ j < T, (q (j + 1) : ℝ) = (q j : ℝ) + (a j : ℝ) - (s j : ℝ) + (u j : ℝ)) :
    ∀ t ≤ T, (q t : ℝ) = (q 0 : ℝ) + (∑ j ∈ Finset.range t, (a j : ℝ)) -
      (∑ j ∈ Finset.range t, (s j : ℝ)) + (∑ j ∈ Finset.range t, (u j : ℝ))
  | 0, _ => by simp
  | t + 1, ht => by
    have ih := lindleyTrajectory_telescoping_of_le q a s u hq t (Nat.le_of_succ_le ht)
    have hstep := hq t (Nat.lt_of_succ_le ht)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- Multi-step Lindley trajectory telescoping identity over `T` slots. -/
theorem lindleyTrajectory_telescoping (q a s u : ℕ → ℕ) (T : ℕ)
    (hq : ∀ j < T, (q (j + 1) : ℝ) = (q j : ℝ) + (a j : ℝ) - (s j : ℝ) + (u j : ℝ)) :
    (q T : ℝ) = (q 0 : ℝ) + (∑ j ∈ Finset.range T, (a j : ℝ)) -
      (∑ j ∈ Finset.range T, (s j : ℝ)) + (∑ j ∈ Finset.range T, (u j : ℝ)) :=
  lindleyTrajectory_telescoping_of_le q a s u hq T le_rfl

/-- Multi-step Lindley terminal-queue times cumulative-unused-service identity for `1 ≤ T`:
`(q T : ℝ) * ∑ j ∈ range T, u j = ∑ i ∈ Ico 1 T, ((a i : ℝ) - s i + u i) * ∑ j ∈ range i, u j`. -/
theorem lindleyTrajectory_end_mul_sum_unused_eq (q a s u : ℕ → ℕ) :
    ∀ {T : ℕ}, 1 ≤ T →
      (∀ j < T, (q (j + 1) : ℝ) = (q j : ℝ) + (a j : ℝ) - (s j : ℝ) + (u j : ℝ)) →
      (∀ j < T, (q (j + 1) : ℝ) * (u j : ℝ) = 0) →
      (q T : ℝ) * (∑ j ∈ Finset.range T, (u j : ℝ)) =
        ∑ i ∈ Finset.Ico 1 T, ((a i : ℝ) - (s i : ℝ) + (u i : ℝ)) *
          (∑ j ∈ Finset.range i, (u j : ℝ))
  | 0, hT, _, _ => by omega
  | 1, _, _, hqu => by
    simp [Finset.range_one, hqu 0 zero_lt_one]
  | T + 2, _, hq, hqu => by
    have hT1 : 1 ≤ T + 1 := Nat.le_add_left 1 T
    have ih := lindleyTrajectory_end_mul_sum_unused_eq q a s u hT1
      (fun j hj ↦ hq j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hqu j (Nat.lt_succ_of_lt hj))
    have hstep := hq (T + 1) (Nat.lt_succ_self (T + 1))
    have hcomp := hqu (T + 1) (Nat.lt_succ_self (T + 1))
    rw [Finset.sum_range_succ, mul_add, hcomp, add_zero, hstep]
    have hsplit : ((q (T + 1) : ℝ) + (a (T + 1) : ℝ) - (s (T + 1) : ℝ) + (u (T + 1) : ℝ)) *
        (∑ j ∈ Finset.range (T + 1), (u j : ℝ)) =
        (q (T + 1) : ℝ) * (∑ j ∈ Finset.range (T + 1), (u j : ℝ)) +
          ((a (T + 1) : ℝ) - (s (T + 1) : ℝ) + (u (T + 1) : ℝ)) *
            (∑ j ∈ Finset.range (T + 1), (u j : ℝ)) := by ring
    rw [hsplit, ih, Finset.sum_Ico_succ_top hT1]

/-- Multi-step Lindley terminal-queue times cumulative-unused-service upper bound for `1 ≤ T`:
`(q T : ℝ) * ∑ j ∈ range T, u j ≤ ∑ i ∈ Ico 1 T, (a i : ℝ) * ∑ j ∈ range i, u j`. -/
theorem lindleyTrajectory_end_mul_sum_unused_le (q a s u : ℕ → ℕ) {T : ℕ} (hT : 1 ≤ T)
    (hq : ∀ j < T, (q (j + 1) : ℝ) = (q j : ℝ) + (a j : ℝ) - (s j : ℝ) + (u j : ℝ))
    (hqu : ∀ j < T, (q (j + 1) : ℝ) * (u j : ℝ) = 0)
    (hus : ∀ j < T, u j ≤ s j) :
    (q T : ℝ) * (∑ j ∈ Finset.range T, (u j : ℝ)) ≤
      ∑ i ∈ Finset.Ico 1 T, (a i : ℝ) * (∑ j ∈ Finset.range i, (u j : ℝ)) := by
  rw [lindleyTrajectory_end_mul_sum_unused_eq q a s u hT hq hqu]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiT : i < T := (Finset.mem_Ico.mp hi).2
  have hus_r : (u i : ℝ) ≤ (s i : ℝ) := Nat.cast_le.mpr (hus i hiT)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range i, (u j : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (u j)
  exact mul_le_mul_of_nonneg_right (by linarith) hsum_nn

/-- Recursive discrete-time Lindley queue-length trajectory from initial backlog `q₀`. -/
def lindleyQueueTrajectory (q₀ : ℕ) (a s : ℕ → ℕ) : ℕ → ℕ
  | 0 => q₀
  | j + 1 => lindleyQueueNext (lindleyQueueTrajectory q₀ a s j) (a j) (s j)

/-- Definitional case split for `ProbabilityTheory.lindleyQueueTrajectory`. -/
lemma lindleyQueueTrajectory_def (q₀ : ℕ) (a s : ℕ → ℕ) (j : ℕ) :
    lindleyQueueTrajectory q₀ a s j = match j with
      | 0 => q₀
      | k + 1 => lindleyQueueNext (lindleyQueueTrajectory q₀ a s k) (a k) (s k) := by
  cases j <;> rfl

/-- Initial value of `ProbabilityTheory.lindleyQueueTrajectory`. -/
@[simp, grind =] lemma lindleyQueueTrajectory_zero (q₀ : ℕ) (a s : ℕ → ℕ) :
    lindleyQueueTrajectory q₀ a s 0 = q₀ := rfl

/-- One-step recurrence of `ProbabilityTheory.lindleyQueueTrajectory`. -/
@[simp, grind =] lemma lindleyQueueTrajectory_succ (q₀ : ℕ) (a s : ℕ → ℕ) (j : ℕ) :
    lindleyQueueTrajectory q₀ a s (j + 1) =
      lindleyQueueNext (lindleyQueueTrajectory q₀ a s j) (a j) (s j) := rfl

/-- Unused-service sequence along `ProbabilityTheory.lindleyQueueTrajectory`. -/
def lindleyUnusedTrajectory (q₀ : ℕ) (a s : ℕ → ℕ) (j : ℕ) : ℕ :=
  lindleyUnusedService (lindleyQueueTrajectory q₀ a s j) (a j) (s j)

/-- Definitional equation for `ProbabilityTheory.lindleyUnusedTrajectory`. -/
lemma lindleyUnusedTrajectory_def (q₀ : ℕ) (a s : ℕ → ℕ) :
    lindleyUnusedTrajectory q₀ a s = fun j ↦
      lindleyUnusedService (lindleyQueueTrajectory q₀ a s j) (a j) (s j) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.lindleyUnusedTrajectory`. -/
@[simp, grind =] lemma lindleyUnusedTrajectory_apply (q₀ : ℕ) (a s : ℕ → ℕ) (j : ℕ) :
    lindleyUnusedTrajectory q₀ a s j =
      lindleyUnusedService (lindleyQueueTrajectory q₀ a s j) (a j) (s j) := rfl

/-- Telescoping balance specialized to `ProbabilityTheory.lindleyQueueTrajectory`. -/
theorem lindleyQueueTrajectory_telescoping (q₀ : ℕ) (a s : ℕ → ℕ) (T : ℕ) :
    (lindleyQueueTrajectory q₀ a s T : ℝ) =
      (q₀ : ℝ) + (∑ j ∈ Finset.range T, (a j : ℝ)) -
        (∑ j ∈ Finset.range T, (s j : ℝ)) +
        (∑ j ∈ Finset.range T, (lindleyUnusedTrajectory q₀ a s j : ℝ)) :=
  lindleyTrajectory_telescoping (lindleyQueueTrajectory q₀ a s) a s
    (lindleyUnusedTrajectory q₀ a s) T fun j _ ↦
    lindleyQueueNext_cast_add (lindleyQueueTrajectory q₀ a s j) (a j) (s j)

/-- Cumulative unused-service cross-term bound specialized to `lindleyQueueTrajectory`. -/
theorem lindleyQueueTrajectory_end_mul_sum_unused_le (q₀ : ℕ) (a s : ℕ → ℕ) {T : ℕ}
    (hT : 1 ≤ T) :
    (lindleyQueueTrajectory q₀ a s T : ℝ) *
        (∑ j ∈ Finset.range T, (lindleyUnusedTrajectory q₀ a s j : ℝ)) ≤
      ∑ i ∈ Finset.Ico 1 T,
        (a i : ℝ) * (∑ j ∈ Finset.range i, (lindleyUnusedTrajectory q₀ a s j : ℝ)) :=
  lindleyTrajectory_end_mul_sum_unused_le (lindleyQueueTrajectory q₀ a s) a s
    (lindleyUnusedTrajectory q₀ a s) hT
    (fun j _ ↦ lindleyQueueNext_cast_add (lindleyQueueTrajectory q₀ a s j) (a j) (s j))
    (fun j _ ↦ lindleyQueueNext_mul_unusedService (lindleyQueueTrajectory q₀ a s j) (a j) (s j))
    (fun j _ ↦ lindleyUnusedService_le (lindleyQueueTrajectory q₀ a s j) (a j) (s j))

end LindleyReflectionAndTelescoping

/-! ### 2. Universal Parallel-Queue Steady-State Drift Lower Bound -/

section ParallelQueueSteadyStateLowerBound

private lemma summable_measureReal_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] :
    Summable (fun y : S ↦ μ.real {y}) ∧ ∑' y : S, μ.real {y} = 1 := by
  have h1 : ∑' y : S, μ {y} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs : Summable (fun y : S ↦ μ.real {y}) :=
    ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun y : S ↦ μ.real {y})
    (fun _ ↦ ENNReal.toReal_nonneg) hs]
  exact (tsum_congr fun y ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {y})]).trans h1

private lemma summable_real_singleton_mul_of_sq {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ}
    (hf2 : Summable (fun x ↦ μ.real {x} * (f x) ^ 2)) :
    Summable (fun x ↦ μ.real {x} * f x) := by
  have h1 : Summable (fun x ↦ μ.real {x}) := (summable_measureReal_singleton μ).1
  refine Summable.of_norm_bounded (h1.add hf2) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg,
    ← measureReal_def]
  have habs : |f x| ≤ 1 + (f x) ^ 2 := by nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
  nlinarith [show 0 ≤ μ.real {x} from ENNReal.toReal_nonneg]

private lemma tsum_mul_ofReal_singleton_eq {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] {g : S → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hs : Summable (fun y ↦ μ.real {y} * g y)) :
    ∑' y, μ {y} * ENNReal.ofReal (g y) = ENNReal.ofReal (∑' y, μ.real {y} * g y) := by
  have hcongr : (fun y ↦ μ {y} * ENNReal.ofReal (g y)) =
      fun y ↦ ENNReal.ofReal (μ.real {y} * g y) := by
    ext y
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ {y})]
  rw [hcongr]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 y)) hs).symm

private lemma summable_and_tsum_stationary_kernel_mul {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hκf : ∀ x, Summable (fun y ↦ (κ x).real {y} * f y))
    (hπf : Summable (fun x ↦ π.real {x} * f x)) :
    Summable (fun x ↦ π.real {x} * ∑' y, (κ x).real {y} * f y) ∧
      ∑' x, π.real {x} * (∑' y, (κ x).real {y} * f y) = ∑' x, π.real {x} * f x := by
  have hinner_nn : ∀ x, 0 ≤ ∑' y, (κ x).real {y} * f y := fun x ↦
    tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 y)
  have h_enn : ∑' x, ENNReal.ofReal (π.real {x} * ∑' y, (κ x).real {y} * f y) =
      ENNReal.ofReal (∑' x, π.real {x} * f x) := by
    calc ∑' x, ENNReal.ofReal (π.real {x} * ∑' y, (κ x).real {y} * f y)
        = ∑' x, π {x} * ENNReal.ofReal (∑' y, (κ x).real {y} * f y) := by
          refine tsum_congr fun x ↦ ?_
          rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top π {x})]
      _ = ∑' x, π {x} * ∑' y, κ x {y} * ENNReal.ofReal (f y) := by
          refine tsum_congr fun x ↦ ?_
          rw [tsum_mul_ofReal_singleton_eq (κ x) hf0 (hκf x)]
      _ = ∑' x, ∑' y, π {x} * (κ x {y} * ENNReal.ofReal (f y)) :=
          tsum_congr fun x ↦ ENNReal.tsum_mul_left.symm
      _ = ∑' y, ∑' x, (π {x} * κ x {y}) * ENNReal.ofReal (f y) := by
          rw [tsum_comm]
          refine tsum_congr fun y ↦ tsum_congr fun x ↦ ?_
          rw [mul_assoc]
      _ = ∑' y, (∑' x, π {x} * κ x {y}) * ENNReal.ofReal (f y) := by
          refine tsum_congr fun y ↦ ?_
          rw [ENNReal.tsum_mul_right]
      _ = ∑' y, π {y} * ENNReal.ofReal (f y) := by
          refine tsum_congr fun y ↦ ?_
          rw [(Kernel.invariant_iff_singleton.mp hπ) y]
      _ = ENNReal.ofReal (∑' y, π.real {y} * f y) :=
          tsum_mul_ofReal_singleton_eq π hf0 hπf
  have hne : (∑' x, ENNReal.ofReal (π.real {x} * ∑' y, (κ x).real {y} * f y)) ≠ ∞ :=
    h_enn ▸ ENNReal.ofReal_ne_top
  have hsumm : Summable (fun x ↦ π.real {x} * ∑' y, (κ x).real {y} * f y) :=
    (ENNReal.summable_toReal hne).congr fun x ↦
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hinner_nn x))
  refine ⟨hsumm, ?_⟩
  have h_enn2 : ENNReal.ofReal (∑' x, π.real {x} * ∑' y, (κ x).real {y} * f y) =
      ENNReal.ofReal (∑' x, π.real {x} * f x) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun x ↦ π.real {x} * ∑' y, (κ x).real {y} * f y)
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hinner_nn x)) hsumm]
    exact h_enn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hinner_nn x))
    (tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 x))).mp h_enn2

private lemma stationary_sum_unusedService_aux {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (QSum : S → ℝ) (hQSum_nonneg : ∀ x, 0 ≤ QSum x)
    (USum : S → S → ℝ) (ε : ℝ)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - ε)
    (hSumm_πQ : Summable (fun x ↦ π.real {x} * QSum x)) :
    Summable (fun x ↦ π.real {x} * (∑' y, (κ x).real {y} * USum x y)) ∧
      ∑' x, π.real {x} * (∑' y, (κ x).real {y} * USum x y) = ε := by
  obtain ⟨hSumm_πKQ, hEq_πKQ⟩ :=
    summable_and_tsum_stationary_kernel_mul κ π hπ hQSum_nonneg hSumm_Q hSumm_πQ
  obtain ⟨hSumm_π, hEq_π⟩ := summable_measureReal_singleton π
  have hinner_eq : ∀ x, (∑' y, (κ x).real {y} * USum x y) =
      (∑' y, (κ x).real {y} * QSum y) - QSum x + ε := fun x ↦ by
    have hsub : (∑' y, (κ x).real {y} * (QSum y - USum x y)) =
        (∑' y, (κ x).real {y} * QSum y) - (∑' y, (κ x).real {y} * USum x y) := by
      simp_rw [mul_sub]
      exact (hSumm_Q x).tsum_sub (hSumm_U x)
    linarith [hDrift1 x]
  have hterm_eq : (fun x ↦ π.real {x} * (∑' y, (κ x).real {y} * USum x y)) =
      fun x ↦ (π.real {x} * (∑' y, (κ x).real {y} * QSum y) - π.real {x} * QSum x) +
        ε * π.real {x} := by
    ext x
    rw [hinner_eq x]
    ring
  rw [hterm_eq]
  have hsumm : Summable (fun x ↦
      (π.real {x} * (∑' y, (κ x).real {y} * QSum y) - π.real {x} * QSum x) + ε * π.real {x}) :=
    (hSumm_πKQ.sub hSumm_πQ).add (hSumm_π.mul_left ε)
  refine ⟨hsumm, ?_⟩
  rw [(hSumm_πKQ.sub hSumm_πQ).tsum_add (hSumm_π.mul_left ε),
    hSumm_πKQ.tsum_sub hSumm_πQ, tsum_mul_left, hEq_πKQ, hEq_π]
  ring

/-- **Stationary unused-service conservation:** under an invariant probability measure `π` with
finite second moment for `QSum` and one-step expected drift `QSum x - ε`, the stationary expected
unused service per slot equals `ε`. -/
theorem stationary_sum_unusedService_eq {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (QSum : S → ℝ) (hQSum_nonneg : ∀ x, 0 ≤ QSum x)
    (USum : S → S → ℝ) (ε : ℝ)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - ε)
    (hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2)) :
    ∑' x, π.real {x} * (∑' y, (κ x).real {y} * USum x y) = ε :=
  (stationary_sum_unusedService_aux κ π hπ QSum hQSum_nonneg USum ε hSumm_Q hSumm_U hDrift1
    (summable_real_singleton_mul_of_sq π hSumm_πQ2)).2

private lemma pointwise_quadratic_drift_identity {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (QSum : S → ℝ) (USum : S → S → ℝ) (ε σsq : ℝ)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_Q2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y) ^ 2))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hSumm_U2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (USum x y) ^ 2))
    (hSumm_QU : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y * USum x y)))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - ε)
    (hDrift2 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 = σsq + ε ^ 2)
    (x : S) :
    (∑' y, (κ x).real {y} * (QSum y) ^ 2) - 2 * (∑' y, (κ x).real {y} * (QSum y * USum x y)) +
      (∑' y, (κ x).real {y} * (USum x y) ^ 2) =
      (QSum x) ^ 2 - 2 * ε * QSum x + (σsq + ε ^ 2) := by
  obtain ⟨hS1, hT1⟩ := summable_measureReal_singleton (κ x)
  have hQ2_s := hSumm_Q2 x
  have hU2_s := hSumm_U2 x
  have hQU_s := hSumm_QU x
  have hQ_s := hSumm_Q x
  have hU_s := hSumm_U x
  have hQx2_s : Summable (fun y ↦ (κ x).real {y} * (QSum x) ^ 2) := hS1.mul_right ((QSum x) ^ 2)
  have hQxQ_s : Summable (fun y ↦ (κ x).real {y} * (QSum x * QSum y)) := by
    simpa only [mul_left_comm] using hQ_s.mul_left (QSum x)
  have hQxU_s : Summable (fun y ↦ (κ x).real {y} * (QSum x * USum x y)) := by
    simpa only [mul_left_comm] using hU_s.mul_left (QSum x)
  have hdiff_s : Summable (fun y ↦ (κ x).real {y} * (QSum y - USum x y - QSum x)) := by
    have hfun : (fun y ↦ (κ x).real {y} * (QSum y - USum x y - QSum x)) =
        fun y ↦ ((κ x).real {y} * QSum y - (κ x).real {y} * USum x y) -
          (κ x).real {y} * QSum x := by ext y; ring
    rw [hfun]
    exact (hQ_s.sub hU_s).sub (hS1.mul_right (QSum x))
  have hdiff_tsum : ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) = -ε := by
    have hfun : (fun y ↦ (κ x).real {y} * (QSum y - USum x y - QSum x)) =
        fun y ↦ (κ x).real {y} * (QSum y - USum x y) - (κ x).real {y} * QSum x := by ext y; ring
    rw [hfun]
    have hsub1 : Summable (fun y ↦ (κ x).real {y} * (QSum y - USum x y)) := by
      simp_rw [mul_sub]; exact hQ_s.sub hU_s
    rw [hsub1.tsum_sub (hS1.mul_right (QSum x)), hDrift1 x, tsum_mul_right, hT1, one_mul]
    ring
  have h2Qx_s : Summable (fun y ↦ (κ x).real {y} * (2 * QSum x * (QSum y - USum x y - QSum x))) :=
    by simpa only [mul_left_comm] using hdiff_s.mul_left (2 * QSum x)
  have h2Qx_tsum : ∑' y, (κ x).real {y} * (2 * QSum x * (QSum y - USum x y - QSum x)) =
      -2 * ε * QSum x := by
    have hfun : (fun y ↦ (κ x).real {y} * (2 * QSum x * (QSum y - USum x y - QSum x))) =
        fun y ↦ (2 * QSum x) * ((κ x).real {y} * (QSum y - USum x y - QSum x)) := by ext y; ring
    rw [hfun, tsum_mul_left, hdiff_tsum]
    ring
  have hsq_s : Summable (fun y ↦ (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2) := by
    have hfun : (fun y ↦ (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2) =
        fun y ↦ ((((κ x).real {y} * (QSum y) ^ 2 + (κ x).real {y} * (USum x y) ^ 2 +
          (κ x).real {y} * (QSum x) ^ 2) - 2 * ((κ x).real {y} * (QSum y * USum x y))) -
          2 * ((κ x).real {y} * (QSum x * QSum y))) +
          2 * ((κ x).real {y} * (QSum x * USum x y)) := by
      ext y; ring
    rw [hfun]
    exact ((((hQ2_s.add hU2_s).add hQx2_s).sub (hQU_s.mul_left 2)).sub
      (hQxQ_s.mul_left 2)).add (hQxU_s.mul_left 2)
  have hlhs_val : ∑' y, (κ x).real {y} * ((QSum y) ^ 2 - 2 * (QSum y * USum x y) + (USum x y) ^ 2) =
      (∑' y, (κ x).real {y} * (QSum y) ^ 2) - 2 * (∑' y, (κ x).real {y} * (QSum y * USum x y)) +
        (∑' y, (κ x).real {y} * (USum x y) ^ 2) := by
    have hfun : (fun y ↦
        (κ x).real {y} * ((QSum y) ^ 2 - 2 * (QSum y * USum x y) + (USum x y) ^ 2)) =
        fun y ↦ ((κ x).real {y} * (QSum y) ^ 2 - 2 * ((κ x).real {y} * (QSum y * USum x y))) +
          (κ x).real {y} * (USum x y) ^ 2 := by ext y; ring
    rw [hfun, (hQ2_s.sub (hQU_s.mul_left 2)).tsum_add hU2_s,
      hQ2_s.tsum_sub (hQU_s.mul_left 2), tsum_mul_left]
  have hrhs_val : ∑' y, (κ x).real {y} * ((QSum x) ^ 2 +
      2 * QSum x * (QSum y - USum x y - QSum x) + (QSum y - USum x y - QSum x) ^ 2) =
      (QSum x) ^ 2 - 2 * ε * QSum x + (σsq + ε ^ 2) := by
    have hfun : (fun y ↦ (κ x).real {y} * ((QSum x) ^ 2 +
        2 * QSum x * (QSum y - USum x y - QSum x) + (QSum y - USum x y - QSum x) ^ 2)) =
        fun y ↦ ((κ x).real {y} * (QSum x) ^ 2 +
          (κ x).real {y} * (2 * QSum x * (QSum y - USum x y - QSum x))) +
          (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 := by ext y; ring
    rw [hfun, (hQx2_s.add h2Qx_s).tsum_add hsq_s, hQx2_s.tsum_add h2Qx_s,
      tsum_mul_right, hT1, one_mul, h2Qx_tsum, hDrift2 x]
    ring
  have htsum_eq : ∑' y, (κ x).real {y} * ((QSum y) ^ 2 - 2 * (QSum y * USum x y) + (USum x y) ^ 2) =
      ∑' y, (κ x).real {y} * ((QSum x) ^ 2 +
        2 * QSum x * (QSum y - USum x y - QSum x) + (QSum y - USum x y - QSum x) ^ 2) :=
    tsum_congr fun y ↦ by ring
  linarith

private lemma stationary_quadratic_drift_lower_bound {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (QSum : S → ℝ) (hQSum_nonneg : ∀ x, 0 ≤ QSum x)
    (USum : S → S → ℝ) (Umax : ℝ) (hUmax : 0 ≤ Umax) (ε σsq : ℝ)
    (hUSum_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y)
    (hUSum_le : ∀ x y, (κ x).real {y} ≠ 0 → USum x y ≤ Umax)
    (hQU_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ QSum y * USum x y)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_Q2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y) ^ 2))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hSumm_U2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (USum x y) ^ 2))
    (hSumm_QU : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y * USum x y)))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - ε)
    (hDrift2 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 = σsq + ε ^ 2)
    (hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2)) :
    (σsq + ε ^ 2 - Umax * ε) / 2 ≤ ε * (∑' x, π.real {x} * QSum x) := by
  have hSumm_πQ := summable_real_singleton_mul_of_sq π hSumm_πQ2
  obtain ⟨hSumm_πKQ2, hEq_πKQ2⟩ := summable_and_tsum_stationary_kernel_mul κ π hπ
    (fun x ↦ sq_nonneg (QSum x)) hSumm_Q2 hSumm_πQ2
  obtain ⟨hSumm_πKU, hEq_πKU⟩ := stationary_sum_unusedService_aux κ π hπ QSum hQSum_nonneg USum ε
    hSumm_Q hSumm_U hDrift1 hSumm_πQ
  obtain ⟨hSumm_π, hEq_π⟩ := summable_measureReal_singleton π
  have hpt : ∀ x, π.real {x} * ((QSum x) ^ 2 + (σsq + ε ^ 2)) ≤
      π.real {x} * ((∑' y, (κ x).real {y} * (QSum y) ^ 2) + 2 * ε * QSum x +
        Umax * (∑' y, (κ x).real {y} * USum x y)) := fun x ↦ by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hid := pointwise_quadratic_drift_identity κ QSum USum ε σsq
      hSumm_Q hSumm_Q2 hSumm_U hSumm_U2 hSumm_QU hDrift1 hDrift2 x
    have hQU_pos : 0 ≤ ∑' y, (κ x).real {y} * (QSum y * USum x y) := by
      refine tsum_nonneg fun y ↦ ?_
      by_cases hy : (κ x).real {y} = 0
      · simp [hy]
      · exact mul_nonneg ENNReal.toReal_nonneg (hQU_nonneg x y hy)
    have hU2_le : ∑' y, (κ x).real {y} * (USum x y) ^ 2 ≤
        Umax * ∑' y, (κ x).real {y} * USum x y := by
      rw [← tsum_mul_left]
      refine (hSumm_U2 x).tsum_le_tsum (fun y ↦ ?_) ((hSumm_U x).mul_left Umax)
      by_cases hy : (κ x).real {y} = 0
      · simp [hy]
      · have h0 := hUSum_nonneg x y hy
        have hle := hUSum_le x y hy
        have hsq : (USum x y) ^ 2 ≤ Umax * USum x y := by
          rw [sq]
          exact mul_le_mul hle le_rfl h0 hUmax
        rw [mul_left_comm Umax]
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    linarith
  have hL_s : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2 + (σsq + ε ^ 2) * π.real {x}) :=
    hSumm_πQ2.add (hSumm_π.mul_left (σsq + ε ^ 2))
  have hR_s : Summable (fun x ↦
      (π.real {x} * (∑' y, (κ x).real {y} * (QSum y) ^ 2) +
        (2 * ε) * (π.real {x} * QSum x)) +
      Umax * (π.real {x} * (∑' y, (κ x).real {y} * USum x y))) :=
    (hSumm_πKQ2.add (hSumm_πQ.mul_left (2 * ε))).add (hSumm_πKU.mul_left Umax)
  have htsum_le := hL_s.tsum_le_tsum (fun x ↦ by
    have hx := hpt x
    linarith) hR_s
  rw [hSumm_πQ2.tsum_add (hSumm_π.mul_left (σsq + ε ^ 2)),
    (hSumm_πKQ2.add (hSumm_πQ.mul_left (2 * ε))).tsum_add (hSumm_πKU.mul_left Umax),
    hSumm_πKQ2.tsum_add (hSumm_πQ.mul_left (2 * ε)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, hEq_π, hEq_πKQ2, hEq_πKU] at htsum_le
  linarith

/-- Divided steady-state expected per-queue backlog form of the Eryilmaz–Srikant (2012, Lemma 5)
parallel-queue lower bound. -/
theorem eryilmaz_srikant_parallel_queue_mean_lower_bound
    {n : ℕ} (hn : 0 < n) {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (QSum : S → ℝ) (hQSum_nonneg : ∀ x, 0 ≤ QSum x) (USum : S → S → ℝ)
    (lam sigmaLamSq : ℝ) (mu sigmaMuSq : Fin n → ℝ) (Smax : ℝ) (hSmax : 0 ≤ Smax)
    (hε : 0 < (∑ l, mu l) - (n : ℝ) * lam)
    (hUSum_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y)
    (hUSum_le : ∀ x y, (κ x).real {y} ≠ 0 → USum x y ≤ (n : ℝ) * Smax)
    (hQU_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ QSum y * USum x y)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_Q2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y) ^ 2))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hSumm_U2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (USum x y) ^ 2))
    (hSumm_QU : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y * USum x y)))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) =
      QSum x - ((∑ l, mu l) - (n : ℝ) * lam))
    (hDrift2 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 =
      (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2)
    (hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2)) :
    ((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2 -
      (n : ℝ) * Smax * ((∑ l, mu l) - (n : ℝ) * lam)) /
      (2 * (n : ℝ) * ((∑ l, mu l) - (n : ℝ) * lam)) ≤
      ∑' x, π.real {x} * (QSum x / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hUmax : 0 ≤ (n : ℝ) * Smax := mul_nonneg hn_pos.le hSmax
  set ε : ℝ := (∑ l, mu l) - (n : ℝ) * lam
  have hbound := stationary_quadratic_drift_lower_bound κ π hπ QSum hQSum_nonneg USum
    ((n : ℝ) * Smax) hUmax ε ((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l))
    hUSum_nonneg hUSum_le hQU_nonneg hSumm_Q hSumm_Q2 hSumm_U hSumm_U2 hSumm_QU
    hDrift1 hDrift2 hSumm_πQ2
  have hnε_pos : 0 < (n : ℝ) * ε := mul_pos hn_pos hε
  have hdiv : ((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ε ^ 2 - (n : ℝ) * Smax * ε) /
      (2 * (n : ℝ) * ε) ≤ (ε * (∑' x, π.real {x} * QSum x)) / ((n : ℝ) * ε) := by
    have h1 := div_le_div_of_nonneg_right hbound hnε_pos.le
    rw [div_div] at h1
    simpa only [mul_assoc] using h1
  have htsum_div : (ε * (∑' x, π.real {x} * QSum x)) / ((n : ℝ) * ε) =
      ∑' x, π.real {x} * (QSum x / (n : ℝ)) := by
    rw [mul_comm (n : ℝ) ε, mul_div_mul_left _ _ hε.ne', div_eq_mul_inv, ← tsum_mul_right]
    simp_rw [div_eq_mul_inv, mul_assoc]
  rwa [htsum_div] at hdiv

/-- **Eryilmaz–Srikant (2012, Lemma 5) universal parallel-queue steady-state drift lower bound.**
For any `n ≥ 1` parallel-server Markov chain `(κ, π)` on a countable measurable state space `S`
with nonnegative total queue length `QSum`, per-step unused service `USum ∈ [0, n * Smax]`,
complementarity `0 ≤ QSum y * USum x y` on transitions, arrival mean `n * lam` and variance
`n * sigmaLamSq`, server service means `mu` and variances `sigmaMuSq`, and positive slack
`ε = (∑ l, mu l) - n * lam > 0`, the steady-state average per-queue backlog satisfies
`ε * ∑' x, π.real {x} * (QSum x / n) ≥
  (n * sigmaLamSq + ∑ l, sigmaMuSq l + ε ^ 2 - n * Smax * ε) / (2 * n)`. -/
theorem eryilmaz_srikant_parallel_queue_lower_bound
    {n : ℕ} (hn : 0 < n) {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (QSum : S → ℝ) (hQSum_nonneg : ∀ x, 0 ≤ QSum x) (USum : S → S → ℝ)
    (lam sigmaLamSq : ℝ) (mu sigmaMuSq : Fin n → ℝ) (Smax : ℝ) (hSmax : 0 ≤ Smax)
    (hε : 0 < (∑ l, mu l) - (n : ℝ) * lam)
    (hUSum_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y)
    (hUSum_le : ∀ x y, (κ x).real {y} ≠ 0 → USum x y ≤ (n : ℝ) * Smax)
    (hQU_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ QSum y * USum x y)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_Q2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y) ^ 2))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hSumm_U2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (USum x y) ^ 2))
    (hSumm_QU : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y * USum x y)))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) =
      QSum x - ((∑ l, mu l) - (n : ℝ) * lam))
    (hDrift2 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 =
      (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2)
    (hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2)) :
    ((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2 -
      (n : ℝ) * Smax * ((∑ l, mu l) - (n : ℝ) * lam)) / (2 * (n : ℝ)) ≤
      ((∑ l, mu l) - (n : ℝ) * lam) * (∑' x, π.real {x} * (QSum x / (n : ℝ))) := by
  have hmean := eryilmaz_srikant_parallel_queue_mean_lower_bound hn κ π hπ QSum hQSum_nonneg
    USum lam sigmaLamSq mu sigmaMuSq Smax hSmax hε hUSum_nonneg hUSum_le hQU_nonneg
    hSumm_Q hSumm_Q2 hSumm_U hSumm_U2 hSumm_QU hDrift1 hDrift2 hSumm_πQ2
  rw [← div_div] at hmean
  exact (div_le_iff₀' hε).mp hmean

/-- Coordinate-level parallel-queue corollary deriving aggregate nonnegativity, `n * Smax`
unused-service cap, and cross-term nonnegativity `0 ≤ (∑ l, q y l) * (∑ l, u x y l)` from
per-server bounds `0 ≤ q y l` and `0 ≤ u x y l ≤ Smax`. -/
theorem eryilmaz_srikant_parallel_queue_coord_lower_bound
    {n : ℕ} (hn : 0 < n) {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (q : S → Fin n → ℝ) (hq_nonneg : ∀ y l, 0 ≤ q y l)
    (u : S → S → Fin n → ℝ)
    (lam sigmaLamSq : ℝ) (mu sigmaMuSq : Fin n → ℝ) (Smax : ℝ) (hSmax : 0 ≤ Smax)
    (hε : 0 < (∑ l, mu l) - (n : ℝ) * lam)
    (hu_nonneg : ∀ x y l, (κ x).real {y} ≠ 0 → 0 ≤ u x y l)
    (hu_le : ∀ x y l, (κ x).real {y} ≠ 0 → u x y l ≤ Smax)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * (∑ l, q y l)))
    (hSumm_Q2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (∑ l, q y l) ^ 2))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * (∑ l, u x y l)))
    (hSumm_U2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (∑ l, u x y l) ^ 2))
    (hSumm_QU : ∀ x, Summable (fun y ↦ (κ x).real {y} * ((∑ l, q y l) * (∑ l, u x y l))))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * ((∑ l, q y l) - (∑ l, u x y l)) =
      (∑ l, q x l) - ((∑ l, mu l) - (n : ℝ) * lam))
    (hDrift2 : ∀ x, ∑' y, (κ x).real {y} * ((∑ l, q y l) - (∑ l, u x y l) - (∑ l, q x l)) ^ 2 =
      (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2)
    (hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (∑ l, q x l) ^ 2)) :
    ((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2 -
      (n : ℝ) * Smax * ((∑ l, mu l) - (n : ℝ) * lam)) / (2 * (n : ℝ)) ≤
      ((∑ l, mu l) - (n : ℝ) * lam) * (∑' x, π.real {x} * ((∑ l, q x l) / (n : ℝ))) := by
  refine eryilmaz_srikant_parallel_queue_lower_bound hn κ π hπ
    (fun y ↦ ∑ l, q y l) (fun y ↦ Finset.sum_nonneg fun l _ ↦ hq_nonneg y l)
    (fun x y ↦ ∑ l, u x y l) lam sigmaLamSq mu sigmaMuSq Smax hSmax hε
    (fun x y hy ↦ Finset.sum_nonneg fun l _ ↦ hu_nonneg x y l hy)
    (fun x y hy ↦ (Finset.sum_le_card_nsmul Finset.univ (u x y) Smax
      fun l _ ↦ hu_le x y l hy).trans_eq (by simp))
    (fun x y hy ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦ hq_nonneg y l)
      (Finset.sum_nonneg fun l _ ↦ hu_nonneg x y l hy))
    hSumm_Q hSumm_Q2 hSumm_U hSumm_U2 hSumm_QU hDrift1 hDrift2 hSumm_πQ2

/-- Single-server (`n = 1`) specialization of
`ProbabilityTheory.eryilmaz_srikant_parallel_queue_lower_bound`. -/
theorem eryilmaz_srikant_single_server_lower_bound
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (QSum : S → ℝ) (hQSum_nonneg : ∀ x, 0 ≤ QSum x)
    (USum : S → S → ℝ) (lam sigmaLamSq : ℝ) (mu sigmaMuSq : Fin 1 → ℝ)
    (Smax : ℝ) (hSmax : 0 ≤ Smax) (hε : 0 < mu 0 - lam)
    (hUSum_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y)
    (hUSum_le : ∀ x y, (κ x).real {y} ≠ 0 → USum x y ≤ Smax)
    (hQU_nonneg : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ QSum y * USum x y)
    (hSumm_Q : ∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y))
    (hSumm_Q2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y) ^ 2))
    (hSumm_U : ∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y))
    (hSumm_U2 : ∀ x, Summable (fun y ↦ (κ x).real {y} * (USum x y) ^ 2))
    (hSumm_QU : ∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y * USum x y)))
    (hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - (mu 0 - lam))
    (hDrift2 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 =
      sigmaLamSq + sigmaMuSq 0 + (mu 0 - lam) ^ 2)
    (hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2)) :
    (sigmaLamSq + sigmaMuSq 0 + (mu 0 - lam) ^ 2 - Smax * (mu 0 - lam)) / 2 ≤
      (mu 0 - lam) * (∑' x, π.real {x} * QSum x) := by
  have h := eryilmaz_srikant_parallel_queue_lower_bound Nat.one_pos κ π hπ QSum hQSum_nonneg USum
    lam sigmaLamSq mu sigmaMuSq Smax hSmax
    (by simpa [Fin.sum_univ_one] using hε)
    hUSum_nonneg
    (by simpa using hUSum_le)
    hQU_nonneg hSumm_Q hSumm_Q2 hSumm_U hSumm_U2 hSumm_QU
    (by simpa [Fin.sum_univ_one] using hDrift1)
    (by simpa [Fin.sum_univ_one] using hDrift2)
    hSumm_πQ2
  simpa [Fin.sum_univ_one] using h

end ParallelQueueSteadyStateLowerBound

/-! ### 3. Concrete `[Nontrivial]` Witness and Sharpness of the `n * Smax` Term -/

section ParallelQueueTightnessWitness

/-- Transition probability mass function on `ℕ` for the symmetric batch-arrival parallel-queue
tightness witness (`p = 1/3` upward jump `+1`, `2/3` reflected downward jump `-1`). -/
noncomputable def parallelTightWitnessPMF (x : ℕ) : PMF ℕ :=
  PMF.ofFinset
    (fun y ↦ if y = x + 1 then ((1 / 3 : ℝ≥0) : ℝ≥0∞)
      else if y = x - 1 then ((2 / 3 : ℝ≥0) : ℝ≥0∞) else 0)
    {x + 1, x - 1}
    (by
      have hne : x + 1 ≠ x - 1 := by omega
      rw [Finset.sum_pair hne]
      simp only [↓reduceIte, ite_eq_right hne.symm, ← ENNReal.coe_add]
      exact congrArg ENNReal.ofNNReal (by norm_num))
    (fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [hy.1, hy.2])

/-- Definitional equation for `ProbabilityTheory.parallelTightWitnessPMF`. -/
lemma parallelTightWitnessPMF_def (x : ℕ) :
    parallelTightWitnessPMF x =
      PMF.ofFinset
        (fun y ↦ if y = x + 1 then ((1 / 3 : ℝ≥0) : ℝ≥0∞)
          else if y = x - 1 then ((2 / 3 : ℝ≥0) : ℝ≥0∞) else 0)
        {x + 1, x - 1}
        (by
          have hne : x + 1 ≠ x - 1 := by omega
          rw [Finset.sum_pair hne]
          simp only [↓reduceIte, ite_eq_right hne.symm, ← ENNReal.coe_add]
          exact congrArg ENNReal.ofNNReal (by norm_num))
        (fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [hy.1, hy.2]) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.parallelTightWitnessPMF`. -/
@[simp, grind =] lemma parallelTightWitnessPMF_apply (x y : ℕ) :
    parallelTightWitnessPMF x y =
      if y = x + 1 then ((1 / 3 : ℝ≥0) : ℝ≥0∞)
      else if y = x - 1 then ((2 / 3 : ℝ≥0) : ℝ≥0∞) else 0 := rfl

/-- Markov transition kernel `Kernel ℕ ℕ` of the symmetric batch-arrival parallel-queue witness. -/
noncomputable def parallelTightWitnessKernel : Kernel ℕ ℕ :=
  Kernel.ofPMF parallelTightWitnessPMF

/-- Definitional equation for `ProbabilityTheory.parallelTightWitnessKernel`. -/
lemma parallelTightWitnessKernel_def :
    parallelTightWitnessKernel = Kernel.ofPMF parallelTightWitnessPMF := rfl

instance : IsMarkovKernel parallelTightWitnessKernel := by
  rw [parallelTightWitnessKernel_def]
  infer_instance

/-- Singleton evaluation of `ProbabilityTheory.parallelTightWitnessKernel`. -/
@[simp, grind =] lemma parallelTightWitnessKernel_apply_singleton (x y : ℕ) :
    parallelTightWitnessKernel x {y} = parallelTightWitnessPMF x y :=
  Kernel.ofPMF_apply_singleton parallelTightWitnessPMF x y

private lemma parallelTightWitnessKernel_real_singleton (x y : ℕ) :
    (parallelTightWitnessKernel x).real {y} =
      if y = x + 1 then (1 : ℝ) / 3 else if y = x - 1 then (2 : ℝ) / 3 else 0 := by
  rw [measureReal_def, parallelTightWitnessKernel_apply_singleton, parallelTightWitnessPMF_apply]
  split_ifs <;> norm_num

private lemma tsum_parallelTightWitnessKernel_mul (x : ℕ) (g : ℕ → ℝ) :
    Summable (fun y ↦ (parallelTightWitnessKernel x).real {y} * g y) ∧
      ∑' y, (parallelTightWitnessKernel x).real {y} * g y =
        (1 / 3 : ℝ) * g (x + 1) + (2 / 3 : ℝ) * g (x - 1) := by
  have hsupp : ∀ y ∉ ({x + 1, x - 1} : Finset ℕ),
      (parallelTightWitnessKernel x).real {y} * g y = 0 := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [parallelTightWitnessKernel_real_singleton, ite_eq_right hy.1, ite_eq_right hy.2, zero_mul]
  have hsum : HasSum (fun y ↦ (parallelTightWitnessKernel x).real {y} * g y)
      ((1 / 3 : ℝ) * g (x + 1) + (2 / 3 : ℝ) * g (x - 1)) := by
    have hne : x + 1 ≠ x - 1 := by omega
    have hfin : ∑ y ∈ ({x + 1, x - 1} : Finset ℕ),
        (parallelTightWitnessKernel x).real {y} * g y =
        (1 / 3 : ℝ) * g (x + 1) + (2 / 3 : ℝ) * g (x - 1) := by
      rw [Finset.sum_pair hne]
      simp only [parallelTightWitnessKernel_real_singleton, ↓reduceIte, ite_eq_right hne.symm]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero hsupp
  exact ⟨hsum.summable, hsum.tsum_eq⟩

/-- Geometric stationary probability mass function `π(k) = 2^{-(k+1)}` on `ℕ` for
`ProbabilityTheory.parallelTightWitnessKernel`. -/
noncomputable def parallelTightWitnessStationaryPMF : PMF ℕ :=
  ⟨fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Definitional equation for `ProbabilityTheory.parallelTightWitnessStationaryPMF`. -/
lemma parallelTightWitnessStationaryPMF_def :
    parallelTightWitnessStationaryPMF =
      ⟨fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k,
        parallelTightWitnessStationaryPMF.2⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.parallelTightWitnessStationaryPMF`. -/
@[simp, grind =] lemma parallelTightWitnessStationaryPMF_apply (k : ℕ) :
    parallelTightWitnessStationaryPMF k = (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := rfl

/-- Geometric stationary probability measure on `ℕ` for
`ProbabilityTheory.parallelTightWitnessKernel`. -/
noncomputable def parallelTightWitnessStationaryMeasure : Measure ℕ :=
  parallelTightWitnessStationaryPMF.toMeasure

/-- Definitional equation for `ProbabilityTheory.parallelTightWitnessStationaryMeasure`. -/
lemma parallelTightWitnessStationaryMeasure_def :
    parallelTightWitnessStationaryMeasure = parallelTightWitnessStationaryPMF.toMeasure := rfl

instance : IsProbabilityMeasure parallelTightWitnessStationaryMeasure := by
  rw [parallelTightWitnessStationaryMeasure_def]
  infer_instance

/-- Real singleton mass `(1 / 2) * (1 / 2) ^ k` of
`ProbabilityTheory.parallelTightWitnessStationaryMeasure`. -/
@[simp, grind =] lemma parallelTightWitnessStationaryMeasure_real_singleton (k : ℕ) :
    parallelTightWitnessStationaryMeasure.real {k} = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [measureReal_def, parallelTightWitnessStationaryMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    parallelTightWitnessStationaryPMF_apply]
  norm_num

/-- Stationarity (`Kernel.Invariant`) of `parallelTightWitnessStationaryMeasure` under
`parallelTightWitnessKernel`. -/
theorem invariant_parallelTightWitnessKernel :
    parallelTightWitnessKernel.Invariant parallelTightWitnessStationaryMeasure := by
  rw [parallelTightWitnessKernel_def, parallelTightWitnessStationaryMeasure_def,
    Kernel.invariant_ofPMF_toMeasure_iff]
  have hhalf : (2⁻¹ : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  intro y
  rcases y with _ | k
  · have hzero : ∀ x ∉ ({0, 1} : Finset ℕ),
        parallelTightWitnessStationaryPMF x * parallelTightWitnessPMF x 0 = 0 := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [parallelTightWitnessPMF_apply,
        ite_eq_right (show (0 : ℕ) ≠ x + 1 by omega),
        ite_eq_right (show (0 : ℕ) ≠ x - 1 by omega), mul_zero]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by omega)]
    simp only [parallelTightWitnessStationaryPMF_apply, parallelTightWitnessPMF_apply]
    rw [ite_eq_right (by decide), ite_eq_left True.intro,
      ite_eq_right (by decide), hhalf]
    simp only [pow_zero, pow_one, mul_one, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact congrArg ENNReal.ofNNReal (by norm_num)
  · have hzero : ∀ x ∉ ({k, k + 2} : Finset ℕ),
        parallelTightWitnessStationaryPMF x * parallelTightWitnessPMF x (k + 1) = 0 :=
      fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [parallelTightWitnessPMF_apply,
          ite_eq_right (show k + 1 ≠ x + 1 by omega),
          ite_eq_right (show k + 1 ≠ x - 1 by omega), mul_zero]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by omega)]
    simp only [parallelTightWitnessStationaryPMF_apply, parallelTightWitnessPMF_apply]
    rw [ite_eq_right (show k + 1 ≠ k + 2 + 1 by omega),
      ite_eq_left (show k + 1 = k + 2 - 1 by omega), hhalf]
    simp only [↓reduceIte]
    set h : ℝ≥0∞ := ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    rw [show h ^ (k + 2) = h ^ k * h ^ 2 by ring, show h ^ (k + 1) = h ^ k * h by ring]
    have hconst : h * ((1 / 3 : ℝ≥0) : ℝ≥0∞) + h * h ^ 2 * ((2 / 3 : ℝ≥0) : ℝ≥0∞) = h * h := by
      dsimp [h]
      simp only [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      exact congrArg ENNReal.ofNNReal (by norm_num)
    calc h * h ^ k * ((1 / 3 : ℝ≥0) : ℝ≥0∞) + h * (h ^ k * h ^ 2) * ((2 / 3 : ℝ≥0) : ℝ≥0∞)
        = h ^ k * (h * ((1 / 3 : ℝ≥0) : ℝ≥0∞) + h * h ^ 2 * ((2 / 3 : ℝ≥0) : ℝ≥0∞)) := by ring
      _ = h ^ k * (h * h) := by rw [hconst]
      _ = h * (h ^ k * h) := by ring

/-- Concrete `[Nontrivial]` witness on `ℕ` for every `n ≥ 1` showing joint consistency of all
hypotheses of `eryilmaz_srikant_parallel_queue_lower_bound`, exact equality in the lower bound,
and strict failure when the `- n * Smax * ε` boundary term is omitted. -/
theorem eryilmaz_srikant_parallel_queue_tightness_witness {n : ℕ} (hn : 0 < n) :
    let κ := parallelTightWitnessKernel
    let π := parallelTightWitnessStationaryMeasure
    let QSum : ℕ → ℝ := fun x ↦ (n : ℝ) * (x : ℝ)
    let USum : ℕ → ℕ → ℝ := fun x y ↦ if x = 0 ∧ y = 0 then (n : ℝ) else 0
    let lam : ℝ := 2 / 3
    let sigmaLamSq : ℝ := 8 / 9 * (n : ℝ)
    let mu : Fin n → ℝ := fun _ ↦ 1
    let sigmaMuSq : Fin n → ℝ := fun _ ↦ 0
    let Smax : ℝ := 1
    let ε : ℝ := (∑ l, mu l) - (n : ℝ) * lam
    Nontrivial ℕ ∧
      κ.Invariant π ∧
      (∀ x, 0 ≤ QSum x) ∧
      0 ≤ Smax ∧
      0 < ε ∧
      (∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y) ∧
      (∀ x y, (κ x).real {y} ≠ 0 → USum x y ≤ (n : ℝ) * Smax) ∧
      (∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ QSum y * USum x y) ∧
      (∀ x, Summable (fun y ↦ (κ x).real {y} * QSum y)) ∧
      (∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y) ^ 2)) ∧
      (∀ x, Summable (fun y ↦ (κ x).real {y} * USum x y)) ∧
      (∀ x, Summable (fun y ↦ (κ x).real {y} * (USum x y) ^ 2)) ∧
      (∀ x, Summable (fun y ↦ (κ x).real {y} * (QSum y * USum x y))) ∧
      (∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - ε) ∧
      (∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 =
        (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ε ^ 2) ∧
      Summable (fun x ↦ π.real {x} * (QSum x) ^ 2) ∧
      (∑' x, π.real {x} * (∑' y, (κ x).real {y} * USum x y) = ε) ∧
      (((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ε ^ 2 - (n : ℝ) * Smax * ε) /
        (2 * (n : ℝ)) = ε * (∑' x, π.real {x} * (QSum x / (n : ℝ)))) ∧
      (ε * (∑' x, π.real {x} * (QSum x / (n : ℝ))) <
        ((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ε ^ 2) / (2 * (n : ℝ))) := by
  intro κ π QSum USum lam sigmaLamSq mu sigmaMuSq Smax ε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQSum_nn : ∀ x, 0 ≤ QSum x := fun x ↦ by dsimp [QSum]; positivity
  have hsum_mu : ∑ l : Fin n, mu l = (n : ℝ) := by
    dsimp only [mu]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_sig : ∑ l : Fin n, sigmaMuSq l = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hε_eq : ε = (n : ℝ) / 3 := by
    dsimp only [ε, lam]
    rw [hsum_mu]
    ring
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hU_nn : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y := fun x y _ ↦ by
    dsimp [USum]; split_ifs <;> positivity
  have hU_le : ∀ x y, (κ x).real {y} ≠ 0 → USum x y ≤ (n : ℝ) * Smax := fun x y _ ↦ by
    dsimp [USum, Smax]; split_ifs <;> nlinarith
  have hQU_nn : ∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ QSum y * USum x y := fun x y _ ↦ by
    dsimp [QSum, USum]; split_ifs with h
    · simp [h.2]
    · simp
  have hDrift1 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) = QSum x - ε := fun x ↦ by
    rw [(tsum_parallelTightWitnessKernel_mul x (fun y ↦ QSum y - USum x y)).2]
    rcases x with _ | k
    · dsimp [QSum, USum]; rw [hε_eq]; norm_num; ring
    · dsimp only [QSum, USum]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show k + 1 - 1 = k by omega, hε_eq]
      push_cast; ring
  have hDrift2 : ∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 =
      (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ε ^ 2 := fun x ↦ by
    rw [(tsum_parallelTightWitnessKernel_mul x (fun y ↦ (QSum y - USum x y - QSum x) ^ 2)).2]
    have hrhs : (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ε ^ 2 = (n : ℝ) ^ 2 := by
      dsimp only [sigmaLamSq]
      rw [hsum_sig, hε_eq]
      ring
    rw [hrhs]
    rcases x with _ | k
    · dsimp [QSum, USum]; norm_num; ring
    · dsimp only [QSum, USum]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show k + 1 - 1 = k by omega]
      push_cast; ring
  have hSumm_πQ2 : Summable (fun x ↦ π.real {x} * (QSum x) ^ 2) := by
    have hgeom : Summable (fun x : ℕ ↦ ((n : ℝ) ^ 2 / 2) * ((x : ℝ) ^ 2 * (1 / 2 : ℝ) ^ x)) :=
      (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
    refine hgeom.congr fun x ↦ ?_
    dsimp [π, QSum]
    rw [parallelTightWitnessStationaryMeasure_real_singleton]
    ring
  have hmean : ∑' x, π.real {x} * (QSum x / (n : ℝ)) = 1 := by
    have hgeom : HasSum (fun x : ℕ ↦ (1 / 2 : ℝ) * ((x : ℝ) * (1 / 2 : ℝ) ^ x))
        ((1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2)) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
    have hcongr : (fun x : ℕ ↦ (1 / 2 : ℝ) * ((x : ℝ) * (1 / 2 : ℝ) ^ x)) =
        fun x ↦ π.real {x} * (QSum x / (n : ℝ)) := by
      ext x
      dsimp [π, QSum]
      rw [parallelTightWitnessStationaryMeasure_real_singleton,
        mul_div_cancel_left₀ _ hn_pos.ne']
      ring
    rw [hcongr] at hgeom
    rw [hgeom.tsum_eq]
    norm_num
  refine ⟨inferInstance, invariant_parallelTightWitnessKernel, hQSum_nn, zero_le_one, hε_pos,
    hU_nn, hU_le, hQU_nn,
    fun x ↦ (tsum_parallelTightWitnessKernel_mul x QSum).1,
    fun x ↦ (tsum_parallelTightWitnessKernel_mul x (fun y ↦ (QSum y) ^ 2)).1,
    fun x ↦ (tsum_parallelTightWitnessKernel_mul x (USum x)).1,
    fun x ↦ (tsum_parallelTightWitnessKernel_mul x (fun y ↦ (USum x y) ^ 2)).1,
    fun x ↦ (tsum_parallelTightWitnessKernel_mul x (fun y ↦ QSum y * USum x y)).1,
    hDrift1, hDrift2, hSumm_πQ2, ?_, ?_, ?_⟩
  · exact stationary_sum_unusedService_eq κ π invariant_parallelTightWitnessKernel
      QSum hQSum_nn USum ε
      (fun x ↦ (tsum_parallelTightWitnessKernel_mul x QSum).1)
      (fun x ↦ (tsum_parallelTightWitnessKernel_mul x (USum x)).1)
      hDrift1 hSumm_πQ2
  · rw [hmean, mul_one, hsum_sig, hε_eq]
    dsimp only [sigmaLamSq, Smax]
    field_simp [hn_pos.ne']
    ring
  · rw [hmean, mul_one, hsum_sig, hε_eq]
    dsimp only [sigmaLamSq]
    have h32 : (n : ℝ) / 3 < (n : ℝ) / 2 := by linarith
    have heq1 : ((n : ℝ) * (8 / 9 * (n : ℝ)) + 0 + ((n : ℝ) / 3) ^ 2) / (2 * (n : ℝ)) =
        (n : ℝ) / 2 := by
      field_simp [hn_pos.ne']
      ring
    linarith

/-- Existential `[Nontrivial S]` non-vacuity and sharpness witness for
`ProbabilityTheory.eryilmaz_srikant_parallel_queue_lower_bound` in any universe `u`. -/
theorem exists_nontrivial_parallel_queue_tight_witness.{u} {n : ℕ} (hn : 0 < n) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (_ : Countable S) (_ : MeasurableSingletonClass S)
      (_ : Nontrivial S) (κ : Kernel S S) (_ : IsMarkovKernel κ) (π : Measure S)
      (_ : IsProbabilityMeasure π) (QSum : S → ℝ) (USum : S → S → ℝ)
      (lam sigmaLamSq : ℝ) (mu sigmaMuSq : Fin n → ℝ) (Smax : ℝ),
      κ.Invariant π ∧
      (∀ x, 0 ≤ QSum x) ∧
      0 ≤ Smax ∧
      0 < (∑ l, mu l) - (n : ℝ) * lam ∧
      (∀ x y, (κ x).real {y} ≠ 0 → 0 ≤ USum x y ∧ USum x y ≤ (n : ℝ) * Smax ∧
        0 ≤ QSum y * USum x y) ∧
      (∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y) =
        QSum x - ((∑ l, mu l) - (n : ℝ) * lam)) ∧
      (∀ x, ∑' y, (κ x).real {y} * (QSum y - USum x y - QSum x) ^ 2 =
        (n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2) ∧
      Summable (fun x ↦ π.real {x} * (QSum x) ^ 2) ∧
      (((n : ℝ) * sigmaLamSq + (∑ l, sigmaMuSq l) + ((∑ l, mu l) - (n : ℝ) * lam) ^ 2 -
        (n : ℝ) * Smax * ((∑ l, mu l) - (n : ℝ) * lam)) / (2 * (n : ℝ)) =
        ((∑ l, mu l) - (n : ℝ) * lam) * (∑' x, π.real {x} * (QSum x / (n : ℝ)))) := by
  have hw := eryilmaz_srikant_parallel_queue_tightness_witness hn
  dsimp only at hw
  rcases hw with ⟨-, hinv, hQnn, hSmax, hε, hUnn, hUle, hQUnn, _, _, _, _, _,
    hD1, hD2, hπQ2, _, heq, _⟩
  let κU : Kernel (ULift.{u} ℕ) (ULift.{u} ℕ) :=
    Kernel.ofPMF (fun x ↦ (parallelTightWitnessPMF x.down).map ULift.up)
  let _ : IsMarkovKernel κU := by dsimp [κU]; infer_instance
  let πU : Measure (ULift.{u} ℕ) := (parallelTightWitnessStationaryPMF.map ULift.up).toMeasure
  let _ : IsProbabilityMeasure πU := by dsimp [πU]; infer_instance
  have hκU_singleton : ∀ x y : ULift.{u} ℕ,
      κU x {y} = parallelTightWitnessKernel x.down {y.down} := fun x y ↦ by
    dsimp [κU]
    rw [Kernel.ofPMF_apply_singleton, PMF.map_apply, parallelTightWitnessKernel_apply_singleton]
    refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq y.down _)
    by_cases ha : a = y.down
    · subst ha; simp
    · have hne : y ≠ ULift.up a := fun h ↦ ha (congrArg ULift.down h).symm
      simp [ha, hne]
  have hκU_real : ∀ x y : ULift.{u} ℕ,
      (κU x).real {y} = (parallelTightWitnessKernel x.down).real {y.down} := fun x y ↦ by
    rw [measureReal_def, hκU_singleton, measureReal_def]
  have hπU_singleton : ∀ x : ULift.{u} ℕ,
      πU {x} = parallelTightWitnessStationaryMeasure {x.down} := fun x ↦ by
    dsimp [πU]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.map_apply,
      parallelTightWitnessStationaryMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x.down)]
    refine (tsum_congr fun a ↦ ?_).trans (tsum_ite_eq x.down _)
    by_cases ha : a = x.down
    · subst ha; simp
    · have hne : x ≠ ULift.up a := fun h ↦ ha (congrArg ULift.down h).symm
      simp [ha, hne]
  have hπU_real : ∀ x : ULift.{u} ℕ,
      πU.real {x} = parallelTightWitnessStationaryMeasure.real {x.down} := fun x ↦ by
    rw [measureReal_def, hπU_singleton, measureReal_def]
  have hinvU : κU.Invariant πU := by
    rw [Kernel.invariant_iff_singleton]
    intro y
    have hinv_down := (Kernel.invariant_iff_singleton.mp hinv) y.down
    calc ∑' x : ULift.{u} ℕ, πU {x} * κU x {y}
        = ∑' x : ULift.{u} ℕ, parallelTightWitnessStationaryMeasure {x.down} *
            parallelTightWitnessKernel x.down {y.down} :=
          tsum_congr fun x ↦ by rw [hπU_singleton x, hκU_singleton x y]
      _ = ∑' a : ℕ, parallelTightWitnessStationaryMeasure {a} *
            parallelTightWitnessKernel a {y.down} :=
          Equiv.ulift.tsum_eq (fun a : ℕ ↦ parallelTightWitnessStationaryMeasure {a} *
            parallelTightWitnessKernel a {y.down})
      _ = parallelTightWitnessStationaryMeasure {y.down} := hinv_down
      _ = πU {y} := (hπU_singleton y).symm
  let QSumU : ULift.{u} ℕ → ℝ := fun x ↦ (n : ℝ) * (x.down : ℝ)
  let USumU : ULift.{u} ℕ → ULift.{u} ℕ → ℝ :=
    fun x y ↦ if x.down = 0 ∧ y.down = 0 then (n : ℝ) else 0
  have hD1U : ∀ x : ULift.{u} ℕ, ∑' y : ULift.{u} ℕ, (κU x).real {y} * (QSumU y - USumU x y) =
      QSumU x - ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3)) := fun x ↦ by
    calc ∑' y : ULift.{u} ℕ, (κU x).real {y} * (QSumU y - USumU x y)
        = ∑' y : ULift.{u} ℕ, (parallelTightWitnessKernel x.down).real {y.down} *
            ((n : ℝ) * (y.down : ℝ) -
              if x.down = 0 ∧ y.down = 0 then (n : ℝ) else 0) :=
          tsum_congr fun y ↦ by rw [hκU_real x y]
      _ = ∑' a : ℕ, (parallelTightWitnessKernel x.down).real {a} *
            ((n : ℝ) * (a : ℝ) - if x.down = 0 ∧ a = 0 then (n : ℝ) else 0) :=
          Equiv.ulift.tsum_eq (fun a : ℕ ↦ (parallelTightWitnessKernel x.down).real {a} *
            ((n : ℝ) * (a : ℝ) - if x.down = 0 ∧ a = 0 then (n : ℝ) else 0))
      _ = QSumU x - ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3)) := hD1 x.down
  have hD2U : ∀ x : ULift.{u} ℕ,
      ∑' y : ULift.{u} ℕ, (κU x).real {y} * (QSumU y - USumU x y - QSumU x) ^ 2 =
        (n : ℝ) * (8 / 9 * (n : ℝ)) + (∑ l : Fin n, (0 : ℝ)) +
          ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3)) ^ 2 := fun x ↦ by
    calc ∑' y : ULift.{u} ℕ, (κU x).real {y} * (QSumU y - USumU x y - QSumU x) ^ 2
        = ∑' y : ULift.{u} ℕ, (parallelTightWitnessKernel x.down).real {y.down} *
            ((n : ℝ) * (y.down : ℝ) -
              (if x.down = 0 ∧ y.down = 0 then (n : ℝ) else 0) -
              (n : ℝ) * (x.down : ℝ)) ^ 2 :=
          tsum_congr fun y ↦ by rw [hκU_real x y]
      _ = ∑' a : ℕ, (parallelTightWitnessKernel x.down).real {a} *
            ((n : ℝ) * (a : ℝ) - (if x.down = 0 ∧ a = 0 then (n : ℝ) else 0) -
              (n : ℝ) * (x.down : ℝ)) ^ 2 :=
          Equiv.ulift.tsum_eq (fun a : ℕ ↦ (parallelTightWitnessKernel x.down).real {a} *
            ((n : ℝ) * (a : ℝ) - (if x.down = 0 ∧ a = 0 then (n : ℝ) else 0) -
              (n : ℝ) * (x.down : ℝ)) ^ 2)
      _ = (n : ℝ) * (8 / 9 * (n : ℝ)) + (∑ l : Fin n, (0 : ℝ)) +
            ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3)) ^ 2 := hD2 x.down
  have hπQ2U : Summable (fun x : ULift.{u} ℕ ↦ πU.real {x} * (QSumU x) ^ 2) := by
    have hcongr : (fun x : ULift.{u} ℕ ↦ πU.real {x} * (QSumU x) ^ 2) =
        fun x ↦ parallelTightWitnessStationaryMeasure.real {x.down} *
          ((n : ℝ) * (x.down : ℝ)) ^ 2 := funext fun x ↦ by rw [hπU_real x]
    rw [hcongr]
    exact (Equiv.ulift.summable_iff (f := fun a : ℕ ↦
      parallelTightWitnessStationaryMeasure.real {a} * ((n : ℝ) * (a : ℝ)) ^ 2)).mpr hπQ2
  have heqU : ((n : ℝ) * (8 / 9 * (n : ℝ)) + (∑ l : Fin n, (0 : ℝ)) +
        ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3)) ^ 2 -
        (n : ℝ) * 1 * ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3))) / (2 * (n : ℝ)) =
      ((∑ l : Fin n, (1 : ℝ)) - (n : ℝ) * (2 / 3)) *
        (∑' x : ULift.{u} ℕ, πU.real {x} * (QSumU x / (n : ℝ))) := by
    have hts : (∑' x : ULift.{u} ℕ, πU.real {x} * (QSumU x / (n : ℝ))) =
        ∑' a : ℕ, parallelTightWitnessStationaryMeasure.real {a} *
          ((n : ℝ) * (a : ℝ) / (n : ℝ)) := by
      have hcongr : (fun x : ULift.{u} ℕ ↦ πU.real {x} * (QSumU x / (n : ℝ))) =
          fun x ↦ parallelTightWitnessStationaryMeasure.real {x.down} *
            ((n : ℝ) * (x.down : ℝ) / (n : ℝ)) := funext fun x ↦ by rw [hπU_real x]
      rw [hcongr]
      exact Equiv.ulift.tsum_eq (fun a : ℕ ↦ parallelTightWitnessStationaryMeasure.real {a} *
        ((n : ℝ) * (a : ℝ) / (n : ℝ)))
    rw [hts]
    exact heq
  exact ⟨ULift.{u} ℕ, inferInstance, inferInstance, inferInstance, inferInstance, κU,
    inferInstance, πU, inferInstance, QSumU, USumU,
    2 / 3, 8 / 9 * (n : ℝ), (fun _ ↦ 1), (fun _ ↦ 0), 1,
    hinvU, fun x ↦ hQnn x.down, hSmax, hε,
    fun x y hy ↦ by
      rw [hκU_real x y] at hy
      exact ⟨hUnn x.down y.down hy, hUle x.down y.down hy, hQUnn x.down y.down hy⟩,
    hD1U, hD2U, hπQ2U, heqU⟩

end ParallelQueueTightnessWitness

end ProbabilityTheory
