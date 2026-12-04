module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import PaperLib.Probability.CoveringHittingTimes.CoverTime
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.CoveringHittingTimes.WalkCover

import PaperLib.Probability.CoveringHittingTimes.CycleCover
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multiple Independent Random Walks: Hitting and Covering Times

Given a homogeneous discrete-time Markov kernel `κ : Kernel S S` on a measurable state space `S`
and a number of walks `k : ℕ`, we model `k` independent trajectories on the product path space
`Fin k → ℕ → S` equipped with the product path law
`ProbabilityTheory.multipleMarkovChainLaw ν κ := Measure.pi (fun i ↦ markovChainLaw (ν i) κ)`,
with its i.i.d. specialization `ProbabilityTheory.iidMarkovChainLaw k μ κ` and deterministic
starting-configuration specialization `ProbabilityTheory.pointMarkovChainLaw u κ`.

Pathwise, the multi-walk hitting time `MeasureTheory.multiHittingTime A ω` is the earliest time at
which at least one of the `k` walks enters `A`, while `MeasureTheory.multiCoverTime A ω` and
`MeasureTheory.multiFullCoverTime ω` record the earliest time by which every target state has been
visited by at least one walk.

On this foundation, we establish:
- Sublevel characterizations, lattice monotonicity/antitonicity, infinite-target divergence,
  single-walk (`k = 1`) and coordinate-projection (`Fin.castSucc`) comparisons, and measurability
  of `multiHittingTime`, `multiCoverTime`, and `multiFullCoverTime`.
- Independence factorization of strict hitting tails under `multipleMarkovChainLaw`,
  `iidMarkovChainLaw`, and `pointMarkovChainLaw`, together with finite union bounds for multi-walk
  covering tails.
- Kernel measurability of `u ↦ pointMarkovChainLaw u κ` and product-law disintegration
  `multipleMarkovChainLaw ν κ = (Measure.pi ν).bind (fun u ↦ pointMarkovChainLaw u κ)`.
- Expected multi-walk subset cover times, global cover times from fixed configurations or i.i.d.
  initial distributions, worst-case multi-walk cover and hitting times, tail-sum expectation
  identities, Tonelli disintegration over starting configurations, single-walk (`k = 1`)
  reductions to `Kernel.meanCoverTime` and `Kernel.meanHittingTime`, antitonicity in the number
  of walks `k`, and an explicit finite-state separation witness on `Fin 2` with `cycleKernel 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.multiHittingTime`, `MeasureTheory.multiCoverTime`,
  `MeasureTheory.multiFullCoverTime`: multi-walk pathwise hitting, subset covering, and global
  covering times, with sublevel characterizations, monotonicity, and measurability.
- `ProbabilityTheory.multipleMarkovChainLaw`, `ProbabilityTheory.iidMarkovChainLaw`,
  `ProbabilityTheory.pointMarkovChainLaw`: product Markov chain path laws, measurability,
  disintegration (`multipleMarkovChainLaw_eq_bind`), tail factorizations, and union bounds.
- `ProbabilityTheory.Kernel.meanMultiSetCoverTime`,
  `ProbabilityTheory.Kernel.meanMultiCoverTimeFrom`,
  `ProbabilityTheory.Kernel.meanMultiCoverTimeDist`,
  `ProbabilityTheory.Kernel.worstMultiCoverTime`,
  `ProbabilityTheory.Kernel.meanMultiHittingTimeFrom`,
  `ProbabilityTheory.Kernel.worstMultiHittingTime`: expected multi-walk cover and hitting times,
  tail-sum formulas, Tonelli disintegration, `k = 1` reductions, antitonicity in `k`, and the
  `cycleKernel 2` speedup witness.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Fin.NatCast

/-! ### Multi-walk pathwise hitting and covering times -/

namespace MeasureTheory

section PathwiseDefs

variable {S : Type*} {k : ℕ}

/-- The **multi-walk hitting time** of a target set `A : Set S` by `k` sample trajectories
`ω : Fin k → ℕ → S`, defined as the earliest time at which at least one walk visits `A`. When
`k = 0`, the empty infimum in `WithTop ℕ` evaluates to `⊤`. -/
noncomputable def multiHittingTime (A : Set S) (ω : Fin k → ℕ → S) : WithTop ℕ :=
  ⨅ i : Fin k, hittingAfter (fun t w ↦ w t) A 0 (ω i)

/-- The **multi-walk subset covering time** of `A : Set S` by `k` sample trajectories
`ω : Fin k → ℕ → S`, defined as the supremum of singleton multi-walk hitting times over `A`. -/
noncomputable def multiCoverTime (A : Set S) (ω : Fin k → ℕ → S) : WithTop ℕ :=
  sSup ((fun y ↦ multiHittingTime {y} ω) '' A)

/-- The **multi-walk global covering time** of the entire state space `Set.univ` by `k` sample
trajectories `ω : Fin k → ℕ → S`. -/
noncomputable def multiFullCoverTime (ω : Fin k → ℕ → S) : WithTop ℕ :=
  multiCoverTime Set.univ ω

/-- Definitional expansion of `multiHittingTime`. -/
theorem multiHittingTime_def (A : Set S) (ω : Fin k → ℕ → S) :
    multiHittingTime A ω = ⨅ i : Fin k, hittingAfter (fun t w ↦ w t) A 0 (ω i) := by
  rfl

/-- Definitional expansion of `multiCoverTime`. -/
theorem multiCoverTime_def (A : Set S) (ω : Fin k → ℕ → S) :
    multiCoverTime A ω = sSup ((fun y ↦ multiHittingTime {y} ω) '' A) := by
  rfl

/-- Definitional expansion of `multiFullCoverTime`. -/
theorem multiFullCoverTime_def (ω : Fin k → ℕ → S) :
    multiFullCoverTime ω = multiCoverTime Set.univ ω := by
  rfl

private lemma coe_lt_withTop_iff_succ_le (t : ℕ) (x : WithTop ℕ) :
    (t : WithTop ℕ) < x ↔ ((t + 1 : ℕ) : WithTop ℕ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    exact WithTop.coe_lt_coe.trans (Nat.succ_le_iff.symm.trans WithTop.coe_le_coe.symm)

/-- Strict upper-tail characterization of `multiHittingTime`: all `k` walks avoid `A` through time
`t` if and only if each individual hitting time strictly exceeds `t`. -/
@[simp, grind =]
theorem coe_lt_multiHittingTime_iff (A : Set S) (t : ℕ) (ω : Fin k → ℕ → S) :
    (t : WithTop ℕ) < multiHittingTime A ω ↔
      ∀ i : Fin k, (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A 0 (ω i) := by
  rw [multiHittingTime_def, coe_lt_withTop_iff_succ_le, le_iInf_iff]
  refine forall_congr' fun i ↦ (coe_lt_withTop_iff_succ_le t _).symm

/-- Sublevel characterization of `multiHittingTime` in terms of individual coordinate hitting
times. -/
theorem multiHittingTime_le_coe_iff_exists_hittingAfter (A : Set S) (t : ℕ) (ω : Fin k → ℕ → S) :
    multiHittingTime A ω ≤ (t : WithTop ℕ) ↔
      ∃ i : Fin k, hittingAfter (fun n w ↦ w n) A 0 (ω i) ≤ (t : WithTop ℕ) := by
  rw [← not_lt, coe_lt_multiHittingTime_iff]
  push Not
  rfl

/-- Sublevel characterization of `multiHittingTime`: at least one of the `k` walks visits `A` at
some time `j ≤ t`. -/
@[simp, grind =]
theorem multiHittingTime_le_coe_iff (A : Set S) (t : ℕ) (ω : Fin k → ℕ → S) :
    multiHittingTime A ω ≤ (t : WithTop ℕ) ↔ ∃ i : Fin k, ∃ j ≤ t, ω i j ∈ A := by
  rw [multiHittingTime_le_coe_iff_exists_hittingAfter]
  refine exists_congr fun i ↦ ?_
  simpa only [Nat.cast_withTop, Set.mem_Icc, Nat.zero_le, true_and] using
    (hittingAfter_le_iff (u := fun n (w : ℕ → S) ↦ w n) (s := A) (n := 0) (i := t) (ω := ω i))

/-- Sublevel characterization of `multiCoverTime`: every state `y ∈ A` is visited by at least one
of the `k` walks by time `t`. -/
@[simp, grind =]
theorem multiCoverTime_le_coe_iff (A : Set S) (t : ℕ) (ω : Fin k → ℕ → S) :
    multiCoverTime A ω ≤ (t : WithTop ℕ) ↔ ∀ y ∈ A, ∃ i : Fin k, ∃ j ≤ t, ω i j = y := by
  rw [multiCoverTime_def, sSup_le_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    multiHittingTime_le_coe_iff, Set.mem_singleton_iff]

/-- Strict upper-tail characterization of `multiCoverTime`: `multiCoverTime A ω` strictly exceeds
`t` if and only if some target state `y ∈ A` has not been hit by any walk by time `t`. -/
theorem coe_lt_multiCoverTime_iff (A : Set S) (t : ℕ) (ω : Fin k → ℕ → S) :
    (t : WithTop ℕ) < multiCoverTime A ω ↔ ∃ y ∈ A, (t : WithTop ℕ) < multiHittingTime {y} ω := by
  rw [← not_le, multiCoverTime_def, sSup_le_iff]
  push Not
  simp only [Set.mem_image, exists_exists_and_eq_and]

/-- Sublevel characterization of `multiFullCoverTime`: every state `y : S` is visited by at least
one of the `k` walks by time `t`. -/
@[simp, grind =]
theorem multiFullCoverTime_le_coe_iff (t : ℕ) (ω : Fin k → ℕ → S) :
    multiFullCoverTime ω ≤ (t : WithTop ℕ) ↔ ∀ y : S, ∃ i : Fin k, ∃ j ≤ t, ω i j = y := by
  simp [multiFullCoverTime_def]

/-- Covering the empty set takes time `0`. -/
@[simp, grind =]
theorem multiCoverTime_empty (ω : Fin k → ℕ → S) : multiCoverTime ∅ ω = 0 := by
  simp [multiCoverTime_def]

/-- Covering a singleton `{y}` coincides with the multi-walk hitting time of `{y}`. -/
@[simp, grind =]
theorem multiCoverTime_singleton (y : S) (ω : Fin k → ℕ → S) :
    multiCoverTime {y} ω = multiHittingTime {y} ω := by
  simp [multiCoverTime_def]

/-- Every target element's singleton multi-walk hitting time is bounded by `multiCoverTime A`. -/
theorem multiHittingTime_singleton_le_multiCoverTime {A : Set S} {y : S} (hy : y ∈ A)
    (ω : Fin k → ℕ → S) : multiHittingTime {y} ω ≤ multiCoverTime A ω :=
  le_sSup (Set.mem_image_of_mem (fun z ↦ multiHittingTime {z} ω) hy)

/-- `multiCoverTime` is monotone in the target subset `A`. -/
theorem multiCoverTime_mono (ω : Fin k → ℕ → S) :
    Monotone (fun A : Set S ↦ multiCoverTime A ω) := fun _ _ hAB ↦
  sSup_le_sSup (Set.image_mono hAB)

/-- `multiHittingTime` is antitone in the target subset `A`. -/
theorem multiHittingTime_anti (ω : Fin k → ℕ → S) :
    Antitone (fun A : Set S ↦ multiHittingTime A ω) := fun _ _ hAB ↦
  iInf_mono fun i ↦ hittingAfter_apply_anti _ 0 (ω i) hAB

/-- Any infinite target set has infinite multi-walk covering time `⊤`. -/
theorem multiCoverTime_eq_top_of_infinite {A : Set S} (hA : A.Infinite) (ω : Fin k → ℕ → S) :
    multiCoverTime A ω = ⊤ := by
  by_contra hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  have hle : multiCoverTime A ω ≤ (t : WithTop ℕ) := by
    rw [← ht]
    exact le_rfl
  rw [multiCoverTime_le_coe_iff] at hle
  have hsub : A ⊆ ⋃ i : Fin k, (fun j ↦ ω i j) '' Set.Iic t := by
    intro y hy
    obtain ⟨i, j, hjt, rfl⟩ := hle y hy
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ hjt⟩
  have hfin : (⋃ i : Fin k, (fun j ↦ ω i j) '' Set.Iic t).Finite :=
    Set.finite_iUnion fun _ ↦ (Set.finite_Iic t).image _
  exact hA (hfin.subset hsub)

/-- Dropping the last walk (`Fin.castSucc`) can only increase `multiHittingTime`. -/
theorem multiHittingTime_le_castSucc (A : Set S) (ω : Fin (k + 1) → ℕ → S) :
    multiHittingTime A ω ≤ multiHittingTime A (fun i : Fin k ↦ ω i.castSucc) :=
  le_iInf fun i ↦ iInf_le (fun j : Fin (k + 1) ↦ hittingAfter (fun t w ↦ w t) A 0 (ω j))
    i.castSucc

/-- Dropping the last walk (`Fin.castSucc`) can only increase `multiCoverTime`. -/
theorem multiCoverTime_le_castSucc (A : Set S) (ω : Fin (k + 1) → ℕ → S) :
    multiCoverTime A ω ≤ multiCoverTime A (fun i : Fin k ↦ ω i.castSucc) := by
  rw [multiCoverTime_def]
  refine sSup_le ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (multiHittingTime_le_castSucc {y} ω).trans
    (multiHittingTime_singleton_le_multiCoverTime hy _)

/-- Dropping the last walk (`Fin.castSucc`) can only increase `multiFullCoverTime`. -/
theorem multiFullCoverTime_le_castSucc (ω : Fin (k + 1) → ℕ → S) :
    multiFullCoverTime ω ≤ multiFullCoverTime (fun i : Fin k ↦ ω i.castSucc) :=
  multiCoverTime_le_castSucc Set.univ ω

/-- Single-walk specialization of `multiHittingTime`. -/
theorem multiHittingTime_finOne (A : Set S) (ω : Fin 1 → ℕ → S) :
    multiHittingTime A ω = hittingAfter (fun t w ↦ w t) A 0 (ω 0) := by
  rw [multiHittingTime_def]
  exact iInf_unique (f := fun i : Fin 1 ↦ hittingAfter (fun t w ↦ w t) A 0 (ω i))

/-- Single-walk specialization of `multiCoverTime`. -/
theorem multiCoverTime_finOne (A : Set S) (ω : Fin 1 → ℕ → S) :
    multiCoverTime A ω = coverAfter (fun t w ↦ w t) A 0 (ω 0) := by
  have hcov : coverAfter (fun t w ↦ w t) A 0 (ω 0) =
      sSup ((fun y ↦ hittingAfter (fun t w ↦ w t) {y} 0 (ω 0)) '' A) :=
    coverAfter_bot_eq_sSup_image (fun t (w : ℕ → S) ↦ w t) A (ω 0)
  rw [multiCoverTime_def, hcov]
  congr 1
  ext x
  simp only [Set.mem_image, multiHittingTime_finOne]

/-- Single-walk specialization of `multiFullCoverTime`. -/
theorem multiFullCoverTime_finOne (ω : Fin 1 → ℕ → S) :
    multiFullCoverTime ω = coverTime (fun t w ↦ w t) (ω 0) := by
  rw [multiFullCoverTime_def, multiCoverTime_finOne, coverTime_def]
  rfl

end PathwiseDefs

section PathwiseMeasurability

variable {S : Type*} [MeasurableSpace S] {k : ℕ}

private lemma measurable_withTopNat_of_Ioi {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → WithTop ℕ}
    (h : ∀ t : ℕ, MeasurableSet {ω | (t : WithTop ℕ) < τ ω}) : Measurable τ := by
  have hle : ∀ t : ℕ, MeasurableSet {ω | τ ω ≤ (t : WithTop ℕ)} := fun t ↦ by
    have heq : {ω | τ ω ≤ (t : WithTop ℕ)} = {ω | (t : WithTop ℕ) < τ ω}ᶜ := by
      ext ω; simp [not_lt]
    rw [heq]
    exact (h t).compl
  refine measurable_to_countable' fun a ↦ ?_
  induction a using WithTop.recTopCoe with
  | top =>
    have heq : τ ⁻¹' {⊤} = ⋂ t : ℕ, {ω | (t : WithTop ℕ) < τ ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      induction τ ω using WithTop.recTopCoe with
      | top => simp
      | coe n =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_lt]
        exact ⟨n, le_rfl⟩
    rw [heq]
    exact MeasurableSet.iInter h
  | coe n =>
    cases n with
    | zero =>
      have heq : τ ⁻¹' {WithTop.some 0} = {ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.cast_withTop]
        exact ⟨fun h0 ↦ h0.le, fun h0 ↦ le_antisymm h0 (by simp)⟩
      rw [heq]
      exact hle 0
    | succ m =>
      have heq : τ ⁻¹' {WithTop.some (m + 1)} =
          {ω | (m : WithTop ℕ) < τ ω} ∩ {ω | τ ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
        induction τ ω using WithTop.recTopCoe with
        | top =>
          have hne : (⊤ : WithTop ℕ) ≠ WithTop.some (m + 1) := WithTop.top_ne_coe
          have hnle : ¬ (⊤ : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) := by simp
          exact iff_of_false hne fun h ↦ hnle h.2
        | coe r =>
          simp only [WithTop.coe_eq_coe, Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe]
          omega
      rw [heq]
      exact (h m).inter (hle (m + 1))

/-- For any measurable target set `A`, the multi-walk hitting time `multiHittingTime A` is
measurable on `Fin k → ℕ → S`. -/
@[fun_prop]
theorem measurable_multiHittingTime {A : Set S} (hA : MeasurableSet A) :
    Measurable (multiHittingTime (k := k) A) := by
  refine measurable_withTopNat_of_Ioi fun t ↦ ?_
  have hsingle : Measurable (hittingAfter (fun n (w : ℕ → S) ↦ w n) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hset : {ω : Fin k → ℕ → S | (t : WithTop ℕ) < multiHittingTime A ω} =
      ⋂ i : Fin k, (fun ω : Fin k → ℕ → S ↦ ω i) ⁻¹'
        {w : ℕ → S | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A 0 w} := by
    ext ω
    simp [coe_lt_multiHittingTime_iff]
  rw [hset]
  exact MeasurableSet.iInter fun i ↦
    ((measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage hsingle).preimage
      (measurable_pi_apply i)

/-- Under `[MeasurableSingletonClass S]`, `multiCoverTime A` is measurable for every target subset
`A : Set S` (finite or infinite). -/
@[fun_prop]
theorem measurable_multiCoverTime [MeasurableSingletonClass S] (A : Set S) :
    Measurable (multiCoverTime (k := k) A) := by
  by_cases hA : A.Finite
  · refine measurable_withTopNat_of_Ioi fun t ↦ ?_
    have hset : {ω : Fin k → ℕ → S | (t : WithTop ℕ) < multiCoverTime A ω} =
        ⋃ y ∈ hA.toFinset, {ω : Fin k → ℕ → S | (t : WithTop ℕ) < multiHittingTime {y} ω} := by
      ext ω
      simp [coe_lt_multiCoverTime_iff, hA.mem_toFinset]
    rw [hset]
    exact MeasurableSet.biUnion hA.toFinset.countable_toSet fun y _ ↦
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage
        (measurable_multiHittingTime (measurableSet_singleton y))
  · have heq : multiCoverTime (k := k) A = fun _ ↦ ⊤ :=
      funext fun ω ↦ multiCoverTime_eq_top_of_infinite hA ω
    rw [heq]
    exact measurable_const

/-- Under `[MeasurableSingletonClass S]`, the global multi-walk covering time `multiFullCoverTime`
is measurable on `Fin k → ℕ → S`. -/
@[fun_prop]
theorem measurable_multiFullCoverTime [MeasurableSingletonClass S] :
    Measurable (multiFullCoverTime (S := S) (k := k)) :=
  measurable_multiCoverTime Set.univ

end PathwiseMeasurability

end MeasureTheory

/-! ### Product path-space laws, independence factorization, and disintegration -/

namespace ProbabilityTheory

section ProductLaws

variable {S : Type*} [MeasurableSpace S]

/-- Product path-space law of `k` independent discrete-time Markov chains with transition kernel `κ`
and respective initial distributions `ν i`. -/
noncomputable def multipleMarkovChainLaw {k : ℕ} (ν : Fin k → Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] : Measure (Fin k → ℕ → S) :=
  Measure.pi fun i ↦ markovChainLaw (ν i) κ

/-- Product path-space law of `k` independent and identically distributed Markov chains with initial
measure `μ` and transition kernel `κ`. -/
noncomputable def iidMarkovChainLaw (k : ℕ) (μ : Measure S) (κ : Kernel S S) [IsMarkovKernel κ] :
    Measure (Fin k → ℕ → S) :=
  multipleMarkovChainLaw (fun _ : Fin k ↦ μ) κ

/-- Product path-space law of `k` independent Markov chains started deterministically at
`u : Fin k → S` with transition kernel `κ`. -/
noncomputable def pointMarkovChainLaw {k : ℕ} (u : Fin k → S) (κ : Kernel S S) [IsMarkovKernel κ] :
    Measure (Fin k → ℕ → S) :=
  multipleMarkovChainLaw (fun i ↦ Measure.dirac (u i)) κ

/-- Definitional expansion of `multipleMarkovChainLaw`. -/
theorem multipleMarkovChainLaw_def {k : ℕ} (ν : Fin k → Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] :
    multipleMarkovChainLaw ν κ = Measure.pi fun i ↦ markovChainLaw (ν i) κ := by
  rfl

/-- Definitional expansion of `iidMarkovChainLaw`. -/
theorem iidMarkovChainLaw_def (k : ℕ) (μ : Measure S) (κ : Kernel S S) [IsMarkovKernel κ] :
    iidMarkovChainLaw k μ κ = multipleMarkovChainLaw (fun _ : Fin k ↦ μ) κ := by
  rfl

/-- Definitional expansion of `pointMarkovChainLaw`. -/
theorem pointMarkovChainLaw_def {k : ℕ} (u : Fin k → S) (κ : Kernel S S) [IsMarkovKernel κ] :
    pointMarkovChainLaw u κ = multipleMarkovChainLaw (fun i ↦ Measure.dirac (u i)) κ := by
  rfl

instance instIsProbabilityMeasureMultipleMarkovChainLaw {k : ℕ} (ν : Fin k → Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (multipleMarkovChainLaw ν κ) := by
  rw [multipleMarkovChainLaw_def]
  infer_instance

instance instIsFiniteMeasureMultipleMarkovChainLaw {k : ℕ} (ν : Fin k → Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] [∀ i, IsFiniteMeasure (ν i)] :
    IsFiniteMeasure (multipleMarkovChainLaw ν κ) := by
  rw [multipleMarkovChainLaw_def]
  infer_instance

instance instIsProbabilityMeasureIidMarkovChainLaw (k : ℕ) (μ : Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidMarkovChainLaw k μ κ) := by
  rw [iidMarkovChainLaw_def]
  infer_instance

instance instIsFiniteMeasureIidMarkovChainLaw (k : ℕ) (μ : Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [IsFiniteMeasure μ] :
    IsFiniteMeasure (iidMarkovChainLaw k μ κ) := by
  rw [iidMarkovChainLaw_def]
  infer_instance

instance instIsProbabilityMeasurePointMarkovChainLaw {k : ℕ} (u : Fin k → S) (κ : Kernel S S)
    [IsMarkovKernel κ] :
    IsProbabilityMeasure (pointMarkovChainLaw u κ) := by
  rw [pointMarkovChainLaw_def]
  infer_instance

/-- Rectangle evaluation of `multipleMarkovChainLaw`. -/
theorem multipleMarkovChainLaw_pi {k : ℕ} (ν : Fin k → Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [∀ i, IsFiniteMeasure (ν i)] (s : Fin k → Set (ℕ → S)) :
    multipleMarkovChainLaw ν κ (Set.univ.pi s) = ∏ i : Fin k, markovChainLaw (ν i) κ (s i) := by
  rw [multipleMarkovChainLaw_def, Measure.pi_pi]

private lemma lintegral_pi_prod_fin {k : ℕ} (ν : Fin k → Measure S) [∀ i, SigmaFinite (ν i)]
    (f : Fin k → S → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ u : Fin k → S, (∏ i : Fin k, f i (u i)) ∂Measure.pi ν =
      ∏ i : Fin k, ∫⁻ x, f i x ∂(ν i) := by
  induction k with
  | zero =>
    have huniv : (Measure.pi ν) Set.univ = 1 := by
      have h := Measure.pi_pi (μ := ν) (fun _ : Fin 0 ↦ (Set.univ : Set S))
      have hpi : (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set S)) = Set.univ := by ext; simp
      rw [hpi, Fin.prod_univ_zero] at h
      exact h
    simp [MeasureTheory.lintegral_const, huniv]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ S) 0
    have hmp := measurePreserving_piFinSuccAbove ν 0
    have hprod : ∀ u : Fin (k + 1) → S,
        ∏ i : Fin (k + 1), f i (u i) =
          f 0 (e u).1 * ∏ j : Fin k, f j.succ ((e u).2 j) := fun u ↦ by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hprod]
    rw [← hmp.lintegral_map_equiv
      (fun p : S × (Fin k → S) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)) e]
    have hmeas_snd : Measurable fun v : Fin k → S ↦ ∏ j : Fin k, f j.succ (v j) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    have hmeas_pair :
        Measurable fun p : S × (Fin k → S) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) :=
      ((hf 0).comp measurable_fst).mul (hmeas_snd.comp measurable_snd)
    rw [lintegral_prod _ hmeas_pair.aemeasurable]
    simp_rw [Fin.succAbove_zero, lintegral_const_mul _ hmeas_snd,
      ih (fun j ↦ ν j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- The map `u ↦ pointMarkovChainLaw u κ` from starting configurations `Fin k → S` to path-space
measures is measurable. -/
@[fun_prop]
theorem measurable_pointMarkovChainLaw {k : ℕ} (κ : Kernel S S) [IsMarkovKernel κ] :
    Measurable (fun u : Fin k → S ↦ pointMarkovChainLaw u κ) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin k ↦ {s : Set (ℕ → S) | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨B, hB, rfl⟩
  have hBm : ∀ i : Fin k, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
  have heq : (fun u : Fin k → S ↦ pointMarkovChainLaw u κ (Set.univ.pi B)) =
      fun u ↦ ∏ i : Fin k, κ.markovChainKernel (u i) (B i) := by
    ext u
    rw [pointMarkovChainLaw_def, multipleMarkovChainLaw_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (κ.markovChainKernel_apply (u i)).symm ▸ rfl
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (Kernel.measurable_coe κ.markovChainKernel (hBm i)).comp (measurable_pi_apply i)

/-- **Disintegration of the multi-walk product path law.** For finite initial measures `ν i`,
`multipleMarkovChainLaw ν κ` equals the Giry bind of `pointMarkovChainLaw · κ` against the product
initial law `Measure.pi ν`. -/
theorem multipleMarkovChainLaw_eq_bind {k : ℕ} (ν : Fin k → Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [∀ i, IsFiniteMeasure (ν i)] :
    multipleMarkovChainLaw ν κ = (Measure.pi ν).bind (fun u ↦ pointMarkovChainLaw u κ) := by
  rw [multipleMarkovChainLaw_def]
  refine Measure.pi_eq fun B hB ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hB)
    (measurable_pointMarkovChainLaw κ).aemeasurable]
  have hpt : ∀ u : Fin k → S,
      pointMarkovChainLaw u κ (Set.univ.pi B) = ∏ i : Fin k, κ.markovChainKernel (u i) (B i) :=
    fun u ↦ by
      rw [pointMarkovChainLaw_def, multipleMarkovChainLaw_pi]
      exact Finset.prod_congr rfl fun i _ ↦ (κ.markovChainKernel_apply (u i)).symm ▸ rfl
  simp_rw [hpt]
  rw [lintegral_pi_prod_fin ν (fun i x ↦ κ.markovChainKernel x (B i))
    (fun i ↦ Kernel.measurable_coe κ.markovChainKernel (hB i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply (hB i)
    κ.markovChainKernel.measurable.aemeasurable]

/-- **Disintegration of the i.i.d. multi-walk product path law.** -/
theorem iidMarkovChainLaw_eq_bind (k : ℕ) (μ : Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [IsFiniteMeasure μ] :
    iidMarkovChainLaw k μ κ =
      (Measure.pi fun _ : Fin k ↦ μ).bind (fun u ↦ pointMarkovChainLaw u κ) :=
  multipleMarkovChainLaw_eq_bind (fun _ : Fin k ↦ μ) κ

/-! ### Independence factorization and union bounds -/

/-- **Independence factorization for multi-walk hitting tails.** Under `multipleMarkovChainLaw ν κ`,
the probability that `multiHittingTime A` strictly exceeds `t` factors as the product of the
individual walk tail probabilities. -/
theorem multipleMarkovChainLaw_coe_lt_multiHittingTime {k : ℕ} (ν : Fin k → Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] [∀ i, IsFiniteMeasure (ν i)] (A : Set S) (t : ℕ) :
    multipleMarkovChainLaw ν κ {ω | (t : WithTop ℕ) < multiHittingTime A ω} =
      ∏ i : Fin k,
        markovChainLaw (ν i) κ {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A 0 w} := by
  have hset : {ω : Fin k → ℕ → S | (t : WithTop ℕ) < multiHittingTime A ω} =
      Set.univ.pi fun _ : Fin k ↦
        {w : ℕ → S | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A 0 w} := by
    ext ω
    simp [coe_lt_multiHittingTime_iff]
  rw [hset, multipleMarkovChainLaw_pi]

/-- **Power factorization for i.i.d. multi-walk hitting tails.** -/
theorem iidMarkovChainLaw_coe_lt_multiHittingTime (k : ℕ) (μ : Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [IsFiniteMeasure μ] (A : Set S) (t : ℕ) :
    iidMarkovChainLaw k μ κ {ω | (t : WithTop ℕ) < multiHittingTime A ω} =
      (markovChainLaw μ κ {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A 0 w}) ^ k := by
  rw [iidMarkovChainLaw_def, multipleMarkovChainLaw_coe_lt_multiHittingTime]
  simp

/-- **Deterministic-start factorization for multi-walk hitting tails.** -/
theorem pointMarkovChainLaw_coe_lt_multiHittingTime {k : ℕ} (u : Fin k → S) (κ : Kernel S S)
    [IsMarkovKernel κ] (A : Set S) (t : ℕ) :
    pointMarkovChainLaw u κ {ω | (t : WithTop ℕ) < multiHittingTime A ω} =
      ∏ i : Fin k,
        markovChainLaw (Measure.dirac (u i)) κ
          {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A 0 w} :=
  multipleMarkovChainLaw_coe_lt_multiHittingTime (fun i ↦ Measure.dirac (u i)) κ A t

/-- **Union bound for multi-walk subset covering tails.** For any finite target set `A : Finset S`,
the probability that `multiCoverTime A` exceeds `t` is bounded above by the sum over `v ∈ A` of
the product of single-walk singleton hitting tail probabilities. -/
theorem multipleMarkovChainLaw_coe_lt_multiCoverTime_le {k : ℕ} (ν : Fin k → Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] [∀ i, IsFiniteMeasure (ν i)] (A : Finset S) (t : ℕ) :
    multipleMarkovChainLaw ν κ {ω | (t : WithTop ℕ) < multiCoverTime (A : Set S) ω} ≤
      ∑ v ∈ A, ∏ i : Fin k,
        markovChainLaw (ν i) κ {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) {v} 0 w} := by
  have hset : {ω : Fin k → ℕ → S | (t : WithTop ℕ) < multiCoverTime (A : Set S) ω} =
      ⋃ v ∈ A, {ω : Fin k → ℕ → S | (t : WithTop ℕ) < multiHittingTime {v} ω} := by
    ext ω
    simp [coe_lt_multiCoverTime_iff]
  rw [hset]
  refine (measure_biUnion_finset_le A _).trans_eq ?_
  exact Finset.sum_congr rfl fun v _ ↦
    multipleMarkovChainLaw_coe_lt_multiHittingTime ν κ {v} t

/-- **Union bound for i.i.d. multi-walk subset covering tails.** -/
theorem iidMarkovChainLaw_coe_lt_multiCoverTime_le (k : ℕ) (μ : Measure S) (κ : Kernel S S)
    [IsMarkovKernel κ] [IsFiniteMeasure μ] (A : Finset S) (t : ℕ) :
    iidMarkovChainLaw k μ κ {ω | (t : WithTop ℕ) < multiCoverTime (A : Set S) ω} ≤
      ∑ v ∈ A,
        (markovChainLaw μ κ {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) {v} 0 w}) ^ k := by
  simpa [iidMarkovChainLaw_def] using
    multipleMarkovChainLaw_coe_lt_multiCoverTime_le (fun _ : Fin k ↦ μ) κ A t

/-- **Union bound for multi-walk global covering tails on a finite state space.** -/
theorem multipleMarkovChainLaw_coe_lt_multiFullCoverTime_le [Fintype S] {k : ℕ}
    (ν : Fin k → Measure S) (κ : Kernel S S) [IsMarkovKernel κ] [∀ i, IsFiniteMeasure (ν i)]
    (t : ℕ) :
    multipleMarkovChainLaw ν κ {ω | (t : WithTop ℕ) < multiFullCoverTime ω} ≤
      ∑ v : S, ∏ i : Fin k,
        markovChainLaw (ν i) κ {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) {v} 0 w} := by
  simpa [multiFullCoverTime_def] using
    multipleMarkovChainLaw_coe_lt_multiCoverTime_le ν κ (Finset.univ : Finset S) t

/-- **Union bound for i.i.d. multi-walk global covering tails on a finite state space.** -/
theorem iidMarkovChainLaw_coe_lt_multiFullCoverTime_le [Fintype S] (k : ℕ) (μ : Measure S)
    (κ : Kernel S S) [IsMarkovKernel κ] [IsFiniteMeasure μ] (t : ℕ) :
    iidMarkovChainLaw k μ κ {ω | (t : WithTop ℕ) < multiFullCoverTime ω} ≤
      ∑ v : S,
        (markovChainLaw μ κ {w | (t : WithTop ℕ) < hittingAfter (fun n w ↦ w n) {v} 0 w}) ^ k := by
  simpa [multiFullCoverTime_def] using
    iidMarkovChainLaw_coe_lt_multiCoverTime_le k μ κ (Finset.univ : Finset S) t

end ProductLaws

end ProbabilityTheory

/-! ### Expected multi-walk covering and hitting times -/

namespace ProbabilityTheory.Kernel

section Expectations

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- Expected multi-walk covering time of a target set `A : Set S` for `k` independent chains with
initial measures `ν : Fin k → Measure S`. -/
noncomputable def meanMultiSetCoverTime {k : ℕ} (A : Set S) (ν : Fin k → Measure S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (multiCoverTime A ω) ∂multipleMarkovChainLaw ν κ

/-- Expected multi-walk global covering time started from a deterministic configuration
`u : Fin k → S`. -/
noncomputable def meanMultiCoverTimeFrom {k : ℕ} (u : Fin k → S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (multiFullCoverTime ω) ∂pointMarkovChainLaw u κ

/-- Expected multi-walk global covering time for `k` independent chains started i.i.d. from `μ`. -/
noncomputable def meanMultiCoverTimeDist (k : ℕ) (μ : Measure S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (multiFullCoverTime ω) ∂iidMarkovChainLaw k μ κ

/-- Worst-case expected multi-walk global covering time over all starting configurations
`u : Fin k → S`. -/
noncomputable def worstMultiCoverTime (k : ℕ) : ℝ≥0∞ :=
  ⨆ u : Fin k → S, κ.meanMultiCoverTimeFrom u

/-- Expected multi-walk hitting time of a target set `A : Set S` started from a deterministic
configuration `u : Fin k → S`. -/
noncomputable def meanMultiHittingTimeFrom {k : ℕ} (u : Fin k → S) (A : Set S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (multiHittingTime A ω) ∂pointMarkovChainLaw u κ

/-- Worst-case expected multi-walk singleton hitting time over all starting configurations
`u : Fin k → S` and target states `y : S`. -/
noncomputable def worstMultiHittingTime (k : ℕ) : ℝ≥0∞ :=
  ⨆ (u : Fin k → S) (y : S), κ.meanMultiHittingTimeFrom u {y}

/-- Definitional expansion of `meanMultiSetCoverTime`. -/
theorem meanMultiSetCoverTime_def {k : ℕ} (A : Set S) (ν : Fin k → Measure S) :
    κ.meanMultiSetCoverTime A ν =
      ∫⁻ ω, ENat.toENNReal (multiCoverTime A ω) ∂multipleMarkovChainLaw ν κ := by
  rfl

/-- Definitional expansion of `meanMultiCoverTimeFrom`. -/
theorem meanMultiCoverTimeFrom_def {k : ℕ} (u : Fin k → S) :
    κ.meanMultiCoverTimeFrom u =
      ∫⁻ ω, ENat.toENNReal (multiFullCoverTime ω) ∂pointMarkovChainLaw u κ := by
  rfl

/-- Definitional expansion of `meanMultiCoverTimeDist`. -/
theorem meanMultiCoverTimeDist_def (k : ℕ) (μ : Measure S) :
    κ.meanMultiCoverTimeDist k μ =
      ∫⁻ ω, ENat.toENNReal (multiFullCoverTime ω) ∂iidMarkovChainLaw k μ κ := by
  rfl

/-- Definitional expansion of `worstMultiCoverTime`. -/
theorem worstMultiCoverTime_def (k : ℕ) :
    κ.worstMultiCoverTime k = ⨆ u : Fin k → S, κ.meanMultiCoverTimeFrom u := by
  rfl

/-- Definitional expansion of `meanMultiHittingTimeFrom`. -/
theorem meanMultiHittingTimeFrom_def {k : ℕ} (u : Fin k → S) (A : Set S) :
    κ.meanMultiHittingTimeFrom u A =
      ∫⁻ ω, ENat.toENNReal (multiHittingTime A ω) ∂pointMarkovChainLaw u κ := by
  rfl

/-- Definitional expansion of `worstMultiHittingTime`. -/
theorem worstMultiHittingTime_def (k : ℕ) :
    κ.worstMultiHittingTime k = ⨆ (u : Fin k → S) (y : S), κ.meanMultiHittingTimeFrom u {y} := by
  rfl

/-- `meanMultiCoverTimeFrom` is the `Set.univ` Dirac specialization of `meanMultiSetCoverTime`. -/
theorem meanMultiCoverTimeFrom_eq_meanMultiSetCoverTime_univ {k : ℕ} (u : Fin k → S) :
    κ.meanMultiCoverTimeFrom u =
      κ.meanMultiSetCoverTime Set.univ (fun i ↦ Measure.dirac (u i)) := by
  rfl

/-- `meanMultiCoverTimeDist` is the `Set.univ` i.i.d. specialization of `meanMultiSetCoverTime`. -/
theorem meanMultiCoverTimeDist_eq_meanMultiSetCoverTime_univ (k : ℕ) (μ : Measure S) :
    κ.meanMultiCoverTimeDist k μ =
      κ.meanMultiSetCoverTime Set.univ (fun _ : Fin k ↦ μ) := by
  rfl

/-- Every starting configuration `u` has mean cover time bounded by `worstMultiCoverTime`. -/
theorem meanMultiCoverTimeFrom_le_worstMultiCoverTime {k : ℕ} (u : Fin k → S) :
    κ.meanMultiCoverTimeFrom u ≤ κ.worstMultiCoverTime k :=
  le_iSup (fun v : Fin k → S ↦ κ.meanMultiCoverTimeFrom v) u

/-- Characterization of upper bounds on `worstMultiCoverTime`. -/
theorem worstMultiCoverTime_le_iff {k : ℕ} {c : ℝ≥0∞} :
    κ.worstMultiCoverTime k ≤ c ↔ ∀ u : Fin k → S, κ.meanMultiCoverTimeFrom u ≤ c :=
  iSup_le_iff

/-- Every configuration-target pair has mean multi-walk hitting time bounded by
`worstMultiHittingTime`. -/
theorem meanMultiHittingTimeFrom_le_worstMultiHittingTime {k : ℕ} (u : Fin k → S) (y : S) :
    κ.meanMultiHittingTimeFrom u {y} ≤ κ.worstMultiHittingTime k :=
  (le_iSup (fun z : S ↦ κ.meanMultiHittingTimeFrom u {z}) y).trans
    (le_iSup (fun v : Fin k → S ↦ ⨆ z : S, κ.meanMultiHittingTimeFrom v {z}) u)

/-- Worst-case multi-walk hitting time is bounded above by worst-case multi-walk cover time. -/
theorem worstMultiHittingTime_le_worstMultiCoverTime (k : ℕ) :
    κ.worstMultiHittingTime k ≤ κ.worstMultiCoverTime k := by
  refine iSup₂_le fun u y ↦ ?_
  refine (lintegral_mono fun ω ↦ ENat.toENNReal_mono ?_).trans
    (κ.meanMultiCoverTimeFrom_le_worstMultiCoverTime u)
  exact multiHittingTime_singleton_le_multiCoverTime (Set.mem_univ y) ω

/-! ### Tail-sum expectation formulas -/

/-- **Tail-sum formula for `meanMultiSetCoverTime`.** Under `[MeasurableSingletonClass S]`, the
expected multi-walk cover time of any subset `A` equals the sum of its strict integer tail
probabilities. -/
theorem meanMultiSetCoverTime_eq_tsum_measure_gt [MeasurableSingletonClass S] {k : ℕ}
    (A : Set S) (ν : Fin k → Measure S) :
    κ.meanMultiSetCoverTime A ν =
      ∑' t : ℕ, multipleMarkovChainLaw ν κ {ω | (t : WithTop ℕ) < multiCoverTime A ω} :=
  lintegral_toENNReal_eq_tsum_measure_gt (multipleMarkovChainLaw ν κ) (measurable_multiCoverTime A)

/-- **Tail-sum formula for `meanMultiCoverTimeFrom`.** -/
theorem meanMultiCoverTimeFrom_eq_tsum_measure_gt [MeasurableSingletonClass S] {k : ℕ}
    (u : Fin k → S) :
    κ.meanMultiCoverTimeFrom u =
      ∑' t : ℕ, pointMarkovChainLaw u κ {ω | (t : WithTop ℕ) < multiFullCoverTime ω} :=
  lintegral_toENNReal_eq_tsum_measure_gt (pointMarkovChainLaw u κ) measurable_multiFullCoverTime

/-- **Tail-sum formula for `meanMultiCoverTimeDist`.** -/
theorem meanMultiCoverTimeDist_eq_tsum_measure_gt [MeasurableSingletonClass S]
    (k : ℕ) (μ : Measure S) :
    κ.meanMultiCoverTimeDist k μ =
      ∑' t : ℕ, iidMarkovChainLaw k μ κ {ω | (t : WithTop ℕ) < multiFullCoverTime ω} :=
  lintegral_toENNReal_eq_tsum_measure_gt (iidMarkovChainLaw k μ κ) measurable_multiFullCoverTime

/-- **Tail-sum formula for `meanMultiHittingTimeFrom`.** -/
theorem meanMultiHittingTimeFrom_eq_tsum_measure_gt {k : ℕ} (u : Fin k → S) {A : Set S}
    (hA : MeasurableSet A) :
    κ.meanMultiHittingTimeFrom u A =
      ∑' t : ℕ, pointMarkovChainLaw u κ {ω | (t : WithTop ℕ) < multiHittingTime A ω} :=
  lintegral_toENNReal_eq_tsum_measure_gt (pointMarkovChainLaw u κ)
    (measurable_multiHittingTime hA)

/-! ### Disintegration and Tonelli bounds -/

private lemma measurable_toENNReal_multiCoverTime [MeasurableSingletonClass S] {k : ℕ}
    (A : Set S) :
    Measurable fun ω : Fin k → ℕ → S ↦ ENat.toENNReal (multiCoverTime A ω) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (measurable_multiCoverTime A)

/-- Measurability of the deterministic-start expected multi-walk subset cover time in the starting
configuration `u : Fin k → S`. -/
@[fun_prop]
theorem measurable_meanMultiSetCoverTime_from [MeasurableSingletonClass S] (k : ℕ) (A : Set S) :
    Measurable (fun u : Fin k → S ↦ κ.meanMultiSetCoverTime A (fun i ↦ Measure.dirac (u i))) := by
  let η : Kernel (Fin k → S) (Fin k → ℕ → S) :=
    { toFun := fun u ↦ pointMarkovChainLaw u κ
      measurable' := measurable_pointMarkovChainLaw κ }
  exact Measurable.lintegral_kernel (κ := η) (measurable_toENNReal_multiCoverTime A)

/-- Measurability of `u ↦ κ.meanMultiCoverTimeFrom u`. -/
@[fun_prop]
theorem measurable_meanMultiCoverTimeFrom [MeasurableSingletonClass S] (k : ℕ) :
    Measurable (fun u : Fin k → S ↦ κ.meanMultiCoverTimeFrom u) :=
  κ.measurable_meanMultiSetCoverTime_from k Set.univ

/-- **Tonelli disintegration of `meanMultiSetCoverTime`.** For finite initial measures `ν i`,
integrating `multiCoverTime A` under `multipleMarkovChainLaw ν κ` coincides with integrating the
deterministic-start expectations over `Measure.pi ν`. -/
theorem meanMultiSetCoverTime_eq_lintegral_from [MeasurableSingletonClass S] {k : ℕ}
    (A : Set S) (ν : Fin k → Measure S) [∀ i, IsFiniteMeasure (ν i)] :
    κ.meanMultiSetCoverTime A ν =
      ∫⁻ u : Fin k → S, κ.meanMultiSetCoverTime A (fun i ↦ Measure.dirac (u i)) ∂Measure.pi ν := by
  rw [meanMultiSetCoverTime_def, multipleMarkovChainLaw_eq_bind ν κ,
    Measure.lintegral_bind (measurable_pointMarkovChainLaw κ).aemeasurable
      (measurable_toENNReal_multiCoverTime A).aemeasurable]
  rfl

/-- **Tonelli disintegration of `meanMultiCoverTimeDist`.** The expected global cover time of `k`
i.i.d. walks started from `μ` equals the expectation of `κ.meanMultiCoverTimeFrom u` under the
product initial distribution `Measure.pi (fun _ : Fin k ↦ μ)`. -/
theorem meanMultiCoverTimeDist_eq_lintegral_from [MeasurableSingletonClass S] (k : ℕ)
    (μ : Measure S) [IsFiniteMeasure μ] :
    κ.meanMultiCoverTimeDist k μ =
      ∫⁻ u : Fin k → S, κ.meanMultiCoverTimeFrom u ∂Measure.pi (fun _ : Fin k ↦ μ) :=
  κ.meanMultiSetCoverTime_eq_lintegral_from Set.univ (fun _ : Fin k ↦ μ)

/-- For any probability initial measure `μ`, the i.i.d. multi-walk expected cover time is bounded
above by the worst-case configuration cover time. -/
theorem meanMultiCoverTimeDist_le_worstMultiCoverTime [MeasurableSingletonClass S] (k : ℕ)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    κ.meanMultiCoverTimeDist k μ ≤ κ.worstMultiCoverTime k := by
  rw [κ.meanMultiCoverTimeDist_eq_lintegral_from k μ]
  calc ∫⁻ u : Fin k → S, κ.meanMultiCoverTimeFrom u ∂Measure.pi (fun _ : Fin k ↦ μ)
      ≤ ∫⁻ _ : Fin k → S, κ.worstMultiCoverTime k ∂Measure.pi (fun _ : Fin k ↦ μ) :=
        lintegral_mono fun u ↦ κ.meanMultiCoverTimeFrom_le_worstMultiCoverTime u
    _ = κ.worstMultiCoverTime k := by
        rw [MeasureTheory.lintegral_const, measure_univ, mul_one]

/-! ### Single-walk specializations (`k = 1`) -/

private lemma measurePreserving_multipleMarkovChainLaw_finOne (ν : Fin 1 → Measure S) :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (ℕ → S))
      (multipleMarkovChainLaw ν κ) (markovChainLaw (ν 0) κ) := by
  have hfn : (fun i : Fin 1 ↦ markovChainLaw (ν i) κ) =
      (fun _ : Fin 1 ↦ markovChainLaw (ν 0) κ) := by
    ext i
    rw [Subsingleton.elim i 0]
  rw [multipleMarkovChainLaw_def, hfn]
  exact measurePreserving_funUnique (markovChainLaw (ν 0) κ) (Fin 1)

/-- Single-walk (`k = 1`) reduction of `meanMultiHittingTimeFrom` to `Kernel.meanSetHittingTime`. -/
theorem meanMultiHittingTimeFrom_one (u : Fin 1 → S) (A : Set S) :
    κ.meanMultiHittingTimeFrom u A = κ.meanSetHittingTime A (u 0) := by
  rw [meanMultiHittingTimeFrom_def, pointMarkovChainLaw_def, meanSetHittingTime_def]
  have hmp := κ.measurePreserving_multipleMarkovChainLaw_finOne (fun i ↦ Measure.dirac (u i))
  have hcomp : ∀ ω : Fin 1 → ℕ → S,
      ENat.toENNReal (multiHittingTime A ω) =
        ENat.toENNReal (hittingAfter (fun n w ↦ w n) A 0
          (MeasurableEquiv.funUnique (Fin 1) (ℕ → S) ω)) := fun ω ↦ by
    rw [multiHittingTime_finOne]
    rfl
  simp_rw [hcomp]
  exact (hmp.lintegral_map_equiv
    (fun w : ℕ → S ↦ ENat.toENNReal (hittingAfter (fun n w ↦ w n) A 0 w))
    (MeasurableEquiv.funUnique (Fin 1) (ℕ → S))).symm

/-- Single-walk (`k = 1`) reduction of singleton `meanMultiHittingTimeFrom` to
`Kernel.meanHittingTime`. -/
theorem meanMultiHittingTimeFrom_one_singleton (u : Fin 1 → S) (y : S) :
    κ.meanMultiHittingTimeFrom u {y} = κ.meanHittingTime (u 0) y := by
  rw [κ.meanMultiHittingTimeFrom_one, meanHittingTime_def]

/-- Single-walk (`k = 1`) reduction of `meanMultiCoverTimeFrom` to `Kernel.meanCoverTime`. -/
theorem meanMultiCoverTimeFrom_one (u : Fin 1 → S) :
    κ.meanMultiCoverTimeFrom u = κ.meanCoverTime (u 0) := by
  rw [meanMultiCoverTimeFrom_def, pointMarkovChainLaw_def, meanCoverTime_def]
  have hmp := κ.measurePreserving_multipleMarkovChainLaw_finOne (fun i ↦ Measure.dirac (u i))
  have hcomp : ∀ ω : Fin 1 → ℕ → S,
      ENat.toENNReal (multiFullCoverTime ω) =
        ENat.toENNReal (coverTime (fun n w ↦ w n)
          (MeasurableEquiv.funUnique (Fin 1) (ℕ → S) ω)) := fun ω ↦ by
    rw [multiFullCoverTime_finOne]
    rfl
  simp_rw [hcomp]
  exact (hmp.lintegral_map_equiv
    (fun w : ℕ → S ↦ ENat.toENNReal (coverTime (fun n w ↦ w n) w))
    (MeasurableEquiv.funUnique (Fin 1) (ℕ → S))).symm

/-- Single-walk (`k = 1`) reduction of `meanMultiCoverTimeDist` to the mixture expectation of
`Kernel.meanCoverTime`. -/
theorem meanMultiCoverTimeDist_one [MeasurableSingletonClass S] (μ : Measure S) :
    κ.meanMultiCoverTimeDist 1 μ = ∫⁻ x, κ.meanCoverTime x ∂μ := by
  rw [meanMultiCoverTimeDist_def, iidMarkovChainLaw_def]
  have hmp := κ.measurePreserving_multipleMarkovChainLaw_finOne (fun _ : Fin 1 ↦ μ)
  have hcomp : ∀ ω : Fin 1 → ℕ → S,
      ENat.toENNReal (multiFullCoverTime ω) =
        ENat.toENNReal (coverTime (fun n w ↦ w n)
          (MeasurableEquiv.funUnique (Fin 1) (ℕ → S) ω)) := fun ω ↦ by
    rw [multiFullCoverTime_finOne]
    rfl
  simp_rw [hcomp]
  rw [← hmp.lintegral_map_equiv
    (fun w : ℕ → S ↦ ENat.toENNReal (coverTime (fun n w ↦ w n) w))
    (MeasurableEquiv.funUnique (Fin 1) (ℕ → S))]
  exact κ.lintegral_coverTime_markovChainLaw_eq μ

/-- Single-walk (`k = 1`) worst-case cover time equals `⨆ x, κ.meanCoverTime x`. -/
theorem worstMultiCoverTime_one :
    κ.worstMultiCoverTime 1 = ⨆ x : S, κ.meanCoverTime x := by
  rw [worstMultiCoverTime_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ ?_
    rw [κ.meanMultiCoverTimeFrom_one]
    exact le_iSup (fun x ↦ κ.meanCoverTime x) (u 0)
  · refine iSup_le fun x ↦ ?_
    calc κ.meanCoverTime x = κ.meanMultiCoverTimeFrom (fun _ : Fin 1 ↦ x) :=
          (κ.meanMultiCoverTimeFrom_one (fun _ : Fin 1 ↦ x)).symm
      _ ≤ ⨆ u : Fin 1 → S, κ.meanMultiCoverTimeFrom u :=
          le_iSup (fun u : Fin 1 → S ↦ κ.meanMultiCoverTimeFrom u) (fun _ : Fin 1 ↦ x)

/-- Single-walk (`k = 1`) worst-case hitting time equals `⨆ x, ⨆ y, κ.meanHittingTime x y`. -/
theorem worstMultiHittingTime_one :
    κ.worstMultiHittingTime 1 = ⨆ (x : S) (y : S), κ.meanHittingTime x y := by
  rw [worstMultiHittingTime_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u y ↦ ?_
    rw [κ.meanMultiHittingTimeFrom_one_singleton]
    exact (le_iSup (fun z ↦ κ.meanHittingTime (u 0) z) y).trans
      (le_iSup (fun x ↦ ⨆ z, κ.meanHittingTime x z) (u 0))
  · refine iSup₂_le fun x y ↦ ?_
    calc κ.meanHittingTime x y = κ.meanMultiHittingTimeFrom (fun _ : Fin 1 ↦ x) {y} :=
          (κ.meanMultiHittingTimeFrom_one_singleton (fun _ : Fin 1 ↦ x) y).symm
      _ ≤ ⨆ (u : Fin 1 → S) (z : S), κ.meanMultiHittingTimeFrom u {z} :=
          (le_iSup (fun z ↦ κ.meanMultiHittingTimeFrom (fun _ : Fin 1 ↦ x) {z}) y).trans
            (le_iSup (fun u : Fin 1 → S ↦ ⨆ z, κ.meanMultiHittingTimeFrom u {z})
              (fun _ : Fin 1 ↦ x))

/-! ### Monotonicity in the number of walks `k` -/

private lemma measurePreserving_multipleMarkovChainLaw_castSucc {k : ℕ}
    (ν : Fin (k + 1) → Measure S) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun (ω : Fin (k + 1) → ℕ → S) (i : Fin k) ↦ ω i.castSucc)
      (multipleMarkovChainLaw ν κ)
      (multipleMarkovChainLaw (fun i : Fin k ↦ ν i.castSucc) κ) := by
  rw [multipleMarkovChainLaw_def, multipleMarkovChainLaw_def]
  exact TauCeti.measurePreserving_pi_comp_embedding
    (fun i : Fin (k + 1) ↦ markovChainLaw (ν i) κ) Fin.castSuccEmb

/-- Adding an independent walk can only decrease `meanMultiSetCoverTime`. -/
theorem meanMultiSetCoverTime_castSucc_le [MeasurableSingletonClass S] {k : ℕ}
    (A : Set S) (ν : Fin (k + 1) → Measure S) [∀ i, IsProbabilityMeasure (ν i)] :
    κ.meanMultiSetCoverTime A ν ≤ κ.meanMultiSetCoverTime A (fun i : Fin k ↦ ν i.castSucc) := by
  rw [meanMultiSetCoverTime_def, meanMultiSetCoverTime_def]
  have hmp := κ.measurePreserving_multipleMarkovChainLaw_castSucc ν
  calc ∫⁻ ω, ENat.toENNReal (multiCoverTime A ω) ∂multipleMarkovChainLaw ν κ
      ≤ ∫⁻ ω, ENat.toENNReal (multiCoverTime A (fun i : Fin k ↦ ω i.castSucc))
          ∂multipleMarkovChainLaw ν κ :=
        lintegral_mono fun ω ↦ ENat.toENNReal_mono (multiCoverTime_le_castSucc A ω)
    _ = ∫⁻ ω', ENat.toENNReal (multiCoverTime A ω')
          ∂multipleMarkovChainLaw (fun i : Fin k ↦ ν i.castSucc) κ :=
        hmp.lintegral_comp (measurable_toENNReal_multiCoverTime A)

/-- Adding an independent walk can only decrease `meanMultiCoverTimeFrom`. -/
theorem meanMultiCoverTimeFrom_castSucc_le [MeasurableSingletonClass S] {k : ℕ}
    (u : Fin (k + 1) → S) :
    κ.meanMultiCoverTimeFrom u ≤ κ.meanMultiCoverTimeFrom (fun i : Fin k ↦ u i.castSucc) :=
  κ.meanMultiSetCoverTime_castSucc_le Set.univ (fun i ↦ Measure.dirac (u i))

/-- Step monotonicity of `meanMultiCoverTimeDist`: `k + 1` i.i.d. walks cover no slower in
expectation than `k` i.i.d. walks. -/
theorem meanMultiCoverTimeDist_succ_le [MeasurableSingletonClass S] (k : ℕ) (μ : Measure S)
    [IsProbabilityMeasure μ] :
    κ.meanMultiCoverTimeDist (k + 1) μ ≤ κ.meanMultiCoverTimeDist k μ :=
  κ.meanMultiSetCoverTime_castSucc_le Set.univ (fun _ : Fin (k + 1) ↦ μ)

/-- `meanMultiCoverTimeDist` is antitone in the number of walks `k`. -/
theorem meanMultiCoverTimeDist_antitone [MeasurableSingletonClass S] (μ : Measure S)
    [IsProbabilityMeasure μ] :
    Antitone (fun k : ℕ ↦ κ.meanMultiCoverTimeDist k μ) :=
  antitone_nat_of_succ_le fun k ↦ κ.meanMultiCoverTimeDist_succ_le k μ

/-- Step monotonicity of `worstMultiCoverTime`. -/
theorem worstMultiCoverTime_succ_le [MeasurableSingletonClass S] (k : ℕ) :
    κ.worstMultiCoverTime (k + 1) ≤ κ.worstMultiCoverTime k := by
  rw [worstMultiCoverTime_le_iff]
  intro u
  exact (κ.meanMultiCoverTimeFrom_castSucc_le u).trans
    (κ.meanMultiCoverTimeFrom_le_worstMultiCoverTime (fun i : Fin k ↦ u i.castSucc))

/-- `worstMultiCoverTime` is antitone in the number of walks `k`. -/
theorem worstMultiCoverTime_antitone [MeasurableSingletonClass S] :
    Antitone (fun k : ℕ ↦ κ.worstMultiCoverTime k) :=
  antitone_nat_of_succ_le fun k ↦ κ.worstMultiCoverTime_succ_le k

/-- Adding an independent walk can only decrease `meanMultiHittingTimeFrom`. -/
theorem meanMultiHittingTimeFrom_castSucc_le {k : ℕ} (u : Fin (k + 1) → S) {A : Set S}
    (hA : MeasurableSet A) :
    κ.meanMultiHittingTimeFrom u A ≤
      κ.meanMultiHittingTimeFrom (fun i : Fin k ↦ u i.castSucc) A := by
  rw [meanMultiHittingTimeFrom_def, meanMultiHittingTimeFrom_def, pointMarkovChainLaw_def,
    pointMarkovChainLaw_def]
  have hmp := κ.measurePreserving_multipleMarkovChainLaw_castSucc (fun i ↦ Measure.dirac (u i))
  have hmeas : Measurable fun ω : Fin k → ℕ → S ↦ ENat.toENNReal (multiHittingTime A ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (measurable_multiHittingTime hA)
  calc ∫⁻ ω, ENat.toENNReal (multiHittingTime A ω)
          ∂multipleMarkovChainLaw (fun i ↦ Measure.dirac (u i)) κ
      ≤ ∫⁻ ω, ENat.toENNReal (multiHittingTime A (fun i : Fin k ↦ ω i.castSucc))
          ∂multipleMarkovChainLaw (fun i ↦ Measure.dirac (u i)) κ :=
        lintegral_mono fun ω ↦ ENat.toENNReal_mono (multiHittingTime_le_castSucc A ω)
    _ = ∫⁻ ω', ENat.toENNReal (multiHittingTime A ω')
          ∂multipleMarkovChainLaw (fun i : Fin k ↦ Measure.dirac (u i.castSucc)) κ :=
        hmp.lintegral_comp hmeas

/-- `worstMultiHittingTime` is antitone in the number of walks `k`. -/
theorem worstMultiHittingTime_antitone [MeasurableSingletonClass S] :
    Antitone (fun k : ℕ ↦ κ.worstMultiHittingTime k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [worstMultiHittingTime_def]
  refine iSup₂_le fun u y ↦ ?_
  exact (κ.meanMultiHittingTimeFrom_castSucc_le u (measurableSet_singleton y)).trans
    (κ.meanMultiHittingTimeFrom_le_worstMultiHittingTime (fun i : Fin k ↦ u i.castSucc) y)

end Expectations

/-! ### Concrete finite-state witness on `Fin 2` -/

section ConcreteWitness

private lemma ae_pi_forall {k : ℕ} {α : Type*} [MeasurableSpace α] {μ : Fin k → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] {p : Fin k → α → Prop}
    (hp : ∀ i, ∀ᵐ x ∂(μ i), p i x) :
    ∀ᵐ ω ∂Measure.pi μ, ∀ i : Fin k, p i (ω i) := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval μ i
  exact hmp.quasiMeasurePreserving.ae (hp i)

/-- Exact configuration cover times for two independent walks on the 2-cycle `cycleKernel 2`:
distinct starting states cover at time `0`, whereas identical starting states cover at time `1`. -/
theorem cycleKernel_two_meanMultiCoverTimeFrom (u : Fin 2 → Fin 2) :
    (cycleKernel 2).meanMultiCoverTimeFrom u = if u 0 = u 1 then 1 else 0 := by
  have hae : ∀ᵐ ω ∂pointMarkovChainLaw u (cycleKernel 2),
      ∀ (i : Fin 2) (t : ℕ), ω i t = u i + (t : Fin 2) := by
    rw [pointMarkovChainLaw_def, multipleMarkovChainLaw_def]
    exact ae_pi_forall fun i ↦ cycleKernel_markovChainLaw_ae_eq 2 (u i)
  rw [meanMultiCoverTimeFrom_def]
  split_ifs with hEq
  · have hval : ∀ᵐ ω ∂pointMarkovChainLaw u (cycleKernel 2),
        ENat.toENNReal (multiFullCoverTime ω) = 1 := by
      filter_upwards [hae] with ω hω
      have hcov : multiFullCoverTime ω = ((1 : ℕ) : WithTop ℕ) := by
        refine le_antisymm ?_ ?_
        · rw [multiFullCoverTime_le_coe_iff]
          intro y
          refine ⟨0, (y - u 0).val, Nat.le_of_lt_succ (y - u 0).isLt, ?_⟩
          rw [hω 0 (y - u 0).val, Fin.cast_val_eq_self, add_sub_cancel]
        · by_contra! hlt
          have hle0 : multiFullCoverTime ω ≤ ((0 : ℕ) : WithTop ℕ) := by
            cases hc : multiFullCoverTime ω with
            | top => simp [hc] at hlt
            | coe m =>
              rw [hc, Nat.cast_withTop, WithTop.coe_lt_coe] at hlt
              rw [Nat.cast_withTop, WithTop.coe_le_coe]
              omega
          rw [multiFullCoverTime_le_coe_iff] at hle0
          obtain ⟨i, j, hj0, hji⟩ := hle0 (u 0 + 1)
          have hj : j = 0 := Nat.le_zero.mp hj0
          subst hj
          have hi : u i = u 0 := by fin_cases i <;> simp [hEq]
          rw [hω i 0, hi] at hji
          have hne : u 0 ≠ u 0 + 1 := by
            generalize hu : u 0 = x
            fin_cases x <;> decide
          simp only [Nat.cast_zero, add_zero] at hji
          exact hne hji
      rw [hcov]
      exact (ENat.toENNReal_coe 1).trans Nat.cast_one
    rw [lintegral_congr_ae hval, MeasureTheory.lintegral_const, measure_univ, mul_one]
  · have hval : ∀ᵐ ω ∂pointMarkovChainLaw u (cycleKernel 2),
        ENat.toENNReal (multiFullCoverTime ω) = 0 := by
      filter_upwards [hae] with ω hω
      have hcov : multiFullCoverTime ω = ((0 : ℕ) : WithTop ℕ) := by
        refine le_antisymm ?_ (by simp)
        rw [multiFullCoverTime_le_coe_iff]
        intro y
        by_cases hy : y = u 0
        · exact ⟨0, 0, le_rfl, by simp [hω 0 0, hy]⟩
        · have hy1 : y = u 1 := by
            generalize hu0 : u 0 = x0 at hEq hy
            generalize hu1 : u 1 = x1 at hEq
            fin_cases y <;> fin_cases x0 <;> fin_cases x1 <;> simp_all
          exact ⟨1, 0, le_rfl, by simp [hω 1 0, hy1]⟩
      rw [hcov]
      exact (ENat.toENNReal_coe 0).trans Nat.cast_zero
    rw [lintegral_congr_ae hval, lintegral_zero]

/-- Worst-case two-walk cover time of `cycleKernel 2` equals `1`. -/
theorem cycleKernel_two_worstMultiCoverTime_two :
    (cycleKernel 2).worstMultiCoverTime 2 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [worstMultiCoverTime_le_iff]
    intro u
    rw [cycleKernel_two_meanMultiCoverTimeFrom]
    split_ifs <;> simp
  · calc (1 : ℝ≥0∞) = (cycleKernel 2).meanMultiCoverTimeFrom ![0, 0] := by
          simp [cycleKernel_two_meanMultiCoverTimeFrom]
      _ ≤ (cycleKernel 2).worstMultiCoverTime 2 :=
          (cycleKernel 2).meanMultiCoverTimeFrom_le_worstMultiCoverTime ![0, 0]

/-- Concrete finite speedup witness on `Fin 2` under the uniform initial measure
`μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_1`: a single walk on `cycleKernel 2` has expected cover time `1`,
whereas two independent walks have expected cover time `2⁻¹ < 1`, strictly below both the
single-walk expectation and the worst-case two-walk cover time. -/
theorem cycleKernel_two_meanMultiCoverTimeDist_uniform :
    let μ : Measure (Fin 2) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    (cycleKernel 2).meanMultiCoverTimeDist 1 μ = 1 ∧
      (cycleKernel 2).meanMultiCoverTimeDist 2 μ = 2⁻¹ ∧
      (cycleKernel 2).meanMultiCoverTimeDist 2 μ < (cycleKernel 2).meanMultiCoverTimeDist 1 μ := by
  intro μ
  have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, hhalves]⟩
  have hμ_sing : ∀ x : Fin 2, μ {x} = 2⁻¹ := fun x ↦ by
    fin_cases x <;> simp [μ]
  have h1 : (cycleKernel 2).meanMultiCoverTimeDist 1 μ = 1 := by
    rw [(cycleKernel 2).meanMultiCoverTimeDist_one μ]
    have hcov : ∀ x : Fin 2, (cycleKernel 2).meanCoverTime x = 1 := fun x ↦ by
      simp [cycleKernel_meanCoverTime 2 x]
    simp_rw [hcov]
    rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
  have h2 : (cycleKernel 2).meanMultiCoverTimeDist 2 μ = 2⁻¹ := by
    rw [(cycleKernel 2).meanMultiCoverTimeDist_eq_lintegral_from 2 μ, lintegral_fintype]
    have hpi_sing : ∀ u : Fin 2 → Fin 2,
        (Measure.pi fun _ : Fin 2 ↦ μ) {u} = 2⁻¹ * 2⁻¹ := fun u ↦ by
      have hset : ({u} : Set (Fin 2 → Fin 2)) = Set.univ.pi fun i : Fin 2 ↦ {u i} := by
        ext v
        simp [funext_iff]
      rw [hset, Measure.pi_pi, Fin.prod_univ_two, hμ_sing, hμ_sing]
    simp_rw [cycleKernel_two_meanMultiCoverTimeFrom, hpi_sing]
    have hsum : (∑ u : Fin 2 → Fin 2, (if u 0 = u 1 then (1 : ℝ≥0∞) else 0) * (2⁻¹ * 2⁻¹)) =
        2 * (2⁻¹ * 2⁻¹ : ℝ≥0∞) := by
      let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
        { toFun := fun p ↦ ![p.1, p.2]
          invFun := fun u ↦ (u 0, u 1)
          left_inv := fun _ ↦ rfl
          right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
      have he0 : ∀ p : Fin 2 × Fin 2, e p 0 = p.1 := fun _ ↦ rfl
      have he1 : ∀ p : Fin 2 × Fin 2, e p 1 = p.2 := fun _ ↦ rfl
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [he0, he1]
    rw [hsum, two_mul, ← mul_add, hhalves, mul_one]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact ENNReal.inv_lt_one.mpr ENNReal.one_lt_two

end ConcreteWitness

end ProbabilityTheory.Kernel

end
