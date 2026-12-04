/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Probability.MarkovChain.Basic

public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Absorbing Finite Markov Chains, Bellman Operators, and Hitting Objectives

Let `P : Cslib.Probability.MarkovChain S` be a homogeneous discrete-time Markov chain on a finite
state space `S`, and let `T : Set S` be a target set of states. Two fundamental quantitative
objectives associated with `T` are **weighted reachability** (terminal payoff `w(s)` upon hitting
`s ∈ T`, `0` if `T` is never reached) and **stochastic shortest path** (cumulative step costs up to
the first hitting time of `T`). Both are governed by affine Bellman operators fixing terminal values
on `T`.

This module develops the discrete theory of absorbing Bellman operators, minimum positive transition
probabilities, shortest-path level partitions, interval contraction rates, and reduced chains
obtained by fixing a state's value under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). For the Kolmogorov path-space representation of `reachVal`, `sspVal`, and
`survivalSet`, see `PaperLib.Probability.MarkovChain.AbsorbingPathLaw`.

## Main definitions

* `PaperLib.ProbabilityTheory.IsAbsorbingSet`, `PaperLib.ProbabilityTheory.ReachesSet`,
  `PaperLib.ProbabilityTheory.AllReachSet`: absorbing subsets and positive-weight reachability.
* `PaperLib.ProbabilityTheory.minPosProb`: smallest positive transition probability (`1` when `S`
  is empty).
* `PaperLib.ProbabilityTheory.ellZero`, `PaperLib.ProbabilityTheory.ReachInSteps`,
  `PaperLib.ProbabilityTheory.levelIndex`, `PaperLib.ProbabilityTheory.numLevels`: shortest-path
  level partition relative to `T` and non-reaching states.
* `PaperLib.ProbabilityTheory.expectStep`, `PaperLib.ProbabilityTheory.subStep`,
  `PaperLib.ProbabilityTheory.affineBellman`, `PaperLib.ProbabilityTheory.reachBellman`,
  `PaperLib.ProbabilityTheory.sspBellman`: one-step expectation, substochastic difference operator,
  and affine / reachability / SSP Bellman operators.
* `PaperLib.ProbabilityTheory.affineBellmanVal`, `PaperLib.ProbabilityTheory.reachVal`,
  `PaperLib.ProbabilityTheory.sspVal`, `PaperLib.ProbabilityTheory.survivalSet`: unique Bellman
  fixed points and finite-horizon avoidance probabilities.
* `PaperLib.ProbabilityTheory.reduceChain`, `PaperLib.ProbabilityTheory.hitBeforeProb`: reduced
  Markov chain making `s` absorbing and probability of hitting `s` before `T`.

## Main results

* `PaperLib.ProbabilityTheory.minPosProb_pos`, `PaperLib.ProbabilityTheory.minPosProb_le_one`,
  `PaperLib.ProbabilityTheory.minPosProb_le_toReal`: bounds on `minPosProb`.
* `PaperLib.ProbabilityTheory.levelIndex_step_pred`,
  `PaperLib.ProbabilityTheory.levelIndex_step_ge`,
  `PaperLib.ProbabilityTheory.survivalSet_le_one_sub_pow_levelIndex`: shortest-path level neighbor
  properties and `1 - δ_min ^ i` absorption bound.
* `PaperLib.ProbabilityTheory.survivalSet_mul_numLevels_le`,
  `PaperLib.ProbabilityTheory.affineBellman_ivi_interval_bound`: `k * t` interval contraction.
* `PaperLib.ProbabilityTheory.affineBellmanVal_isFixedPt`,
  `PaperLib.ProbabilityTheory.affineBellman_fixedPt_unique`,
  `PaperLib.ProbabilityTheory.tendsto_iterate_affineBellman`: unique Bellman fixed point and global
  convergence of value iteration.
* `PaperLib.ProbabilityTheory.affineBellmanVal_insert_eq`,
  `PaperLib.ProbabilityTheory.gt_iff_affineBellman_insert_gt`,
  `PaperLib.ProbabilityTheory.lt_iff_affineBellman_insert_lt`,
  `PaperLib.ProbabilityTheory.affineBellman_encompassing_lower`,
  `PaperLib.ProbabilityTheory.affineBellman_encompassing_upper`: harmonic decomposition on reduced
  chains, exact guess verification, and `δ_min ^ |S|`-encompassing bounds.

## References

* C. Baier and J.-P. Katoen, *Principles of Model Checking* (2008), MIT Press, Chapter 10,
  ISBN 978-0-262-02649-9.
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming* (2014),
  Wiley, Chapter 7, ISBN 978-1-118-62587-3, doi:10.1002/9780470316887.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (2017), 2nd ed., AMS, Chapters 1–2,
  ISBN 978-1-4704-2962-1.

## Tags

Markov chain, Bellman operator, value iteration, reachability, stochastic shortest path, hitting
time
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section ReachabilityAndLevels

variable {S : Type*}

/-- A subset `T : Set S` is **absorbing** for `P : Cslib.Probability.MarkovChain S` if every state
`s ∈ T` transitions deterministically to itself (`P s = PMF.pure s`). -/
@[expose] def IsAbsorbingSet (P : Cslib.Probability.MarkovChain S) (T : Set S) : Prop :=
  ∀ s ∈ T, P s = PMF.pure s

/-- State `s` **reaches** `T` in `P` if there is a finite path of positive-probability transitions
from `s` to some `t ∈ T`. -/
@[expose] def ReachesSet (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) : Prop :=
  ∃ t ∈ T, Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) s t

/-- Every state in `S` reaches `T` along positive-probability transitions of `P`. -/
@[expose] def AllReachSet (P : Cslib.Probability.MarkovChain S) (T : Set S) : Prop :=
  ∀ s : S, ReachesSet P T s

/-- Every state in `T` reaches `T` in zero steps. -/
theorem reachesSet_of_mem {P : Cslib.Probability.MarkovChain S} {T : Set S} {s : S}
    (hs : s ∈ T) : ReachesSet P T s :=
  ⟨s, hs, Relation.ReflTransGen.refl⟩

/-- If `P s s' ≠ 0` and `s'` reaches `T`, then `s` reaches `T`. -/
theorem reachesSet_of_step {P : Cslib.Probability.MarkovChain S} {T : Set S} {s s' : S}
    (hstep : P s s' ≠ 0) (hs' : ReachesSet P T s') : ReachesSet P T s := by
  rcases hs' with ⟨t, ht, hpath⟩
  exact ⟨t, ht, Relation.ReflTransGen.head hstep hpath⟩

/-- Level-`0` base set `ellZero P T` consisting of `T` together with all states that cannot reach
`T` along positive-probability transitions. -/
@[expose] def ellZero (P : Cslib.Probability.MarkovChain S) (T : Set S) : Set S :=
  {s : S | s ∈ T ∨ ¬ ReachesSet P T s}

/-- When `AllReachSet P T` holds, `ellZero P T` coincides with `T`. -/
theorem ellZero_eq_of_allReachSet {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) : ellZero P T = T := by
  ext s
  simp [ellZero, hreach s]

/-- The **reduced Markov chain** obtained from `P` by making state `s` absorbing (`PMF.pure s`)
while keeping all other transition rows unchanged. -/
def reduceChain (P : Cslib.Probability.MarkovChain S) (s : S)
    : Cslib.Probability.MarkovChain S where
  step x := @ite _ (x = s) (Classical.propDecidable _) (PMF.pure s) (P x)

/-- At the made-absorbing state `s`, `reduceChain P s` transitions deterministically to `s`. -/
@[simp] theorem reduceChain_self (P : Cslib.Probability.MarkovChain S) (s : S) :
    reduceChain P s s = PMF.pure s := by
  simp [reduceChain]

/-- Away from `s`, `reduceChain P s` has the same transition distribution as `P`. -/
@[simp] theorem reduceChain_of_ne (P : Cslib.Probability.MarkovChain S) {s x : S} (hx : x ≠ s) :
    reduceChain P s x = P x := by
  simp [reduceChain, hx]

/-- Making `s` absorbing preserves `IsAbsorbingSet` on `insert s T`. -/
theorem IsAbsorbingSet.insert_reduceChain {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hT : IsAbsorbingSet P T) (s : S) :
    IsAbsorbingSet (reduceChain P s) (insert s T) := by
  intro x hx
  by_cases hxs : x = s
  · subst hxs
    exact reduceChain_self P x
  · rcases hx with rfl | hxT
    · exact absurd rfl hxs
    · rw [reduceChain_of_ne P hxs]
      exact hT x hxT

/-- Making `s` absorbing preserves reachability from every state to `insert s T`. -/
theorem AllReachSet.insert_reduceChain {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (s : S) :
    AllReachSet (reduceChain P s) (insert s T) := by
  intro x
  rcases hreach x with ⟨t, ht, hpath⟩
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact reachesSet_of_mem (Set.mem_insert_of_mem s ht)
  | @head a b hab _ ih =>
    by_cases has : a = s
    · subst has
      exact reachesSet_of_mem (Set.mem_insert a T)
    · refine reachesSet_of_step ?_ ih
      simpa [reduceChain_of_ne P has] using hab

private theorem toReal_apply_nonneg (P : Cslib.Probability.MarkovChain S) (s s' : S) :
    0 ≤ (P s s').toReal :=
  ENNReal.toReal_nonneg

private theorem toReal_apply_pos_of_ne_zero (P : Cslib.Probability.MarkovChain S) {s s' : S}
    (h : P s s' ≠ 0) : 0 < (P s s').toReal :=
  ENNReal.toReal_pos h ((P s).apply_ne_top s')

private theorem toReal_apply_le_one (P : Cslib.Probability.MarkovChain S) (s s' : S) :
    (P s s').toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top ((P s).coe_le_one s')

/-- `ReachInSteps P B k s` holds if `s` can reach `B` in at most `k` positive-probability steps. -/
@[expose] def ReachInSteps (P : Cslib.Probability.MarkovChain S) (B : Set S) : ℕ → S → Prop
  | 0, s => s ∈ B
  | k + 1, s => ReachInSteps P B k s ∨ ∃ s', P s s' ≠ 0 ∧ ReachInSteps P B k s'

private theorem reachInSteps_mono {P : Cslib.Probability.MarkovChain S} {B : Set S}
    {j k : ℕ} (hjk : j ≤ k) {s : S} (hs : ReachInSteps P B j s) : ReachInSteps P B k s := by
  induction k, hjk using Nat.le_induction with
  | base => exact hs
  | succ _ _ ih => exact Or.inl ih

section FiniteLevels

variable [Fintype S]

/-- The **smallest positive transition probability** `δ_min(P)` of a finite Markov chain `P`,
equal to `1` when `S` is empty. -/
@[expose] def minPosProb (P : Cslib.Probability.MarkovChain S) : ℝ := by
  classical
  exact if h : ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ P p.1 p.2 ≠ 0).Nonempty then
    (((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ P p.1 p.2 ≠ 0).image
      fun p : S × S ↦ (P p.1 p.2).toReal).min' (h.image _)
  else 1

/-- `minPosProb P` is strictly positive on every finite state space `S`. -/
theorem minPosProb_pos (P : Cslib.Probability.MarkovChain S) : 0 < minPosProb P := by
  classical
  unfold minPosProb
  split_ifs with h
  · have hy := Finset.min'_mem
      (((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ P p.1 p.2 ≠ 0).image
        fun p : S × S ↦ (P p.1 p.2).toReal) (h.image _)
    rcases Finset.mem_image.mp hy with ⟨p, hp, hp_eq⟩
    rw [← hp_eq]
    exact toReal_apply_pos_of_ne_zero P (Finset.mem_filter.mp hp).2
  · exact zero_lt_one

/-- `minPosProb P` is at most `1`. -/
theorem minPosProb_le_one (P : Cslib.Probability.MarkovChain S) : minPosProb P ≤ 1 := by
  classical
  unfold minPosProb
  split_ifs with h
  · rcases h with ⟨p, hp⟩
    exact (Finset.min'_le _ ((P p.1 p.2).toReal)
      (Finset.mem_image_of_mem (fun q : S × S ↦ (P q.1 q.2).toReal) hp)).trans
      (toReal_apply_le_one P p.1 p.2)
  · exact le_rfl

/-- Every positive transition weight `(P s s').toReal` is at least `minPosProb P`. -/
theorem minPosProb_le_toReal {P : Cslib.Probability.MarkovChain S} {s s' : S}
    (h : P s s' ≠ 0) : minPosProb P ≤ (P s s').toReal := by
  classical
  have hmem : (s, s') ∈ (Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ P p.1 p.2 ≠ 0 := by
    simp [h]
  have hne : ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ P p.1 p.2 ≠ 0).Nonempty :=
    ⟨(s, s'), hmem⟩
  simp only [minPosProb, hne, ↓reduceDIte]
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem (fun q : S × S ↦ (P q.1 q.2).toReal) hmem)

/-- Greatest-lower-bound characterization of `minPosProb P` for bounds `c ≤ 1`. -/
theorem le_minPosProb {P : Cslib.Probability.MarkovChain S} {c : ℝ} (hc1 : c ≤ 1)
    (h : ∀ s s', P s s' ≠ 0 → c ≤ (P s s').toReal) : c ≤ minPosProb P := by
  classical
  unfold minPosProb
  split_ifs with hne
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
    exact h a b (Finset.mem_filter.mp hab).2
  · exact hc1

/-- Making a state absorbing never decreases `minPosProb`, since `PMF.pure s` only introduces
transition weight `1 ≥ minPosProb P`. -/
theorem minPosProb_le_reduceChain (P : Cslib.Probability.MarkovChain S) (s : S) :
    minPosProb P ≤ minPosProb (reduceChain P s) := by
  refine le_minPosProb (minPosProb_le_one P) fun a b hne ↦ ?_
  by_cases has : a = s
  · subst has
    classical
    rw [reduceChain_self, PMF.pure_apply] at hne ⊢
    by_cases hba : b = a
    · simp [hba, minPosProb_le_one P]
    · simp [hba] at hne
  · rw [reduceChain_of_ne P has] at hne ⊢
    exact minPosProb_le_toReal hne

private theorem reachInSteps_card_of_reachesSet {P : Cslib.Probability.MarkovChain S} {B : Set S}
    {s : S} (h : ∃ b ∈ B, Relation.ReflTransGen (fun x y ↦ P x y ≠ 0) s b) :
    ReachInSteps P B (Fintype.card S) s := by
  classical
  let layer : ℕ → Finset S := fun k ↦ Finset.univ.filter (ReachInSteps P B k)
  have hmono : ∀ k, layer k ⊆ layer (k + 1) := fun k x hx ↦ by
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Or.inl hx
  have hstab : ∃ k ≤ Fintype.card S, layer k = layer (k + 1) := by
    by_contra! hgrow
    have hcard : ∀ k ≤ Fintype.card S + 1, k ≤ (layer k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m ≤ Fintype.card S := by omega
        have hlt : (layer m).card < (layer (m + 1)).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hmono m, hgrow m hm⟩)
        have := ih (by omega)
        omega
    have h1 := hcard (Fintype.card S + 1) le_rfl
    have h2 : (layer (Fintype.card S + 1)).card ≤ Fintype.card S := Finset.card_le_univ _
    omega
  rcases hstab with ⟨k₀, hk₀, heq⟩
  have hclosed : ∀ x y, P x y ≠ 0 → ReachInSteps P B k₀ y → ReachInSteps P B k₀ x := by
    intro x y hxy hy
    have hx1 : ReachInSteps P B (k₀ + 1) x := Or.inr ⟨y, hxy, hy⟩
    have hmem : x ∈ layer (k₀ + 1) := by simp [layer, hx1]
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  rcases h with ⟨b, hb, hpath⟩
  have hk₀_s : ReachInSteps P B k₀ s := by
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact reachInSteps_mono (Nat.zero_le k₀) hb
    | @head x y hxy _ ih => exact hclosed x y hxy ih
  exact reachInSteps_mono hk₀ hk₀_s

omit [Fintype S] in
private theorem exists_reachInSteps_ellZero [Finite S] (P : Cslib.Probability.MarkovChain S)
    (T : Set S) (s : S) : ∃ k, ReachInSteps P (ellZero P T) k s := by
  cases nonempty_fintype S
  by_cases h : ReachesSet P T s
  · rcases h with ⟨t, ht, hpath⟩
    exact ⟨Fintype.card S, reachInSteps_card_of_reachesSet ⟨t, Or.inl ht, hpath⟩⟩
  · exact ⟨0, Or.inr h⟩

/-- The **shortest-path level index** `levelIndex P T s` of state `s`: `0` on `ellZero P T`
(`T` union states that cannot reach `T`), and the length of a shortest positive-probability path
from `s` to `ellZero P T` otherwise. -/
def levelIndex (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) : ℕ := by
  classical
  exact Nat.find (exists_reachInSteps_ellZero P T s)

/-- Upper bound on `levelIndex P T s` from `k`-step reachability to `ellZero P T`. -/
theorem levelIndex_le_of_reachInSteps (P : Cslib.Probability.MarkovChain S) (T : Set S)
    {k : ℕ} {s : S} (h : ReachInSteps P (ellZero P T) k s) :
    levelIndex P T s ≤ k := by
  classical
  unfold levelIndex
  exact Nat.find_min' _ h

/-- Maximum shortest-path level `numLevels P T` across all states of `S` (`0` when `S` is empty or
all states belong to level `0`). -/
@[expose] def numLevels (P : Cslib.Probability.MarkovChain S) (T : Set S) : ℕ :=
  Finset.univ.sup (levelIndex P T)

/-- Level `0` consists precisely of `ellZero P T`. -/
theorem levelIndex_eq_zero_iff (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) :
    levelIndex P T s = 0 ↔ s ∈ ellZero P T := by
  classical
  unfold levelIndex
  rw [Nat.find_eq_zero]
  rfl

/-- When `AllReachSet P T` holds, `levelIndex P T s = 0 ↔ s ∈ T`. -/
theorem levelIndex_eq_zero_iff_of_allReachSet {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (s : S) :
    levelIndex P T s = 0 ↔ s ∈ T := by
  rw [levelIndex_eq_zero_iff, ellZero_eq_of_allReachSet hreach]

/-- Every state's level index is at most `numLevels P T`. -/
theorem levelIndex_le_numLevels (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) :
    levelIndex P T s ≤ numLevels P T :=
  Finset.le_sup (f := levelIndex P T) (Finset.mem_univ s)

/-- Every state's level index is at most `Fintype.card S`. -/
theorem levelIndex_le_card (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) :
    levelIndex P T s ≤ Fintype.card S := by
  refine levelIndex_le_of_reachInSteps P T ?_
  by_cases h : ReachesSet P T s
  · rcases h with ⟨t, ht, hpath⟩
    exact reachInSteps_card_of_reachesSet ⟨t, Or.inl ht, hpath⟩
  · exact reachInSteps_mono (Nat.zero_le _) (Or.inr h)

/-- `numLevels P T` never exceeds `Fintype.card S`. -/
theorem numLevels_le_card (P : Cslib.Probability.MarkovChain S) (T : Set S) :
    numLevels P T ≤ Fintype.card S :=
  Finset.sup_le fun s _ ↦ levelIndex_le_card P T s

private theorem reachInSteps_levelIndex (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) :
    ReachInSteps P (ellZero P T) (levelIndex P T s) s := by
  classical
  unfold levelIndex
  exact Nat.find_spec (exists_reachInSteps_ellZero P T s)

private theorem not_reachInSteps_of_lt_levelIndex {P : Cslib.Probability.MarkovChain S} {T : Set S}
    {s : S} {j : ℕ} (hj : j < levelIndex P T s) :
    ¬ ReachInSteps P (ellZero P T) j s := by
  classical
  unfold levelIndex at hj
  exact Nat.find_min (exists_reachInSteps_ellZero P T s) hj

/-- **No-skip property of shortest-path levels**: if `levelIndex P T s = i + 1` and `P s s' ≠ 0`,
then `i ≤ levelIndex P T s'`. -/
theorem levelIndex_step_ge {P : Cslib.Probability.MarkovChain S} {T : Set S} {s s' : S} {i : ℕ}
    (hi : levelIndex P T s = i + 1) (hstep : P s s' ≠ 0) :
    i ≤ levelIndex P T s' := by
  by_contra! hlt
  have hs' : ReachInSteps P (ellZero P T) (levelIndex P T s') s' := reachInSteps_levelIndex P T s'
  have hs'_i1 : ReachInSteps P (ellZero P T) (i - 1) s' :=
    reachInSteps_mono (by omega) hs'
  have hs_i : ReachInSteps P (ellZero P T) i s := by
    rw [show i = (i - 1) + 1 by omega]
    exact Or.inr ⟨s', hstep, hs'_i1⟩
  exact not_reachInSteps_of_lt_levelIndex (by omega : i < levelIndex P T s) hs_i

/-- **Predecessor existence for shortest-path levels**: if `levelIndex P T s = i + 1`, then `s` has
at least one positive-probability transition to a state `s'` at level `i`. -/
theorem levelIndex_step_pred {P : Cslib.Probability.MarkovChain S} {T : Set S} {s : S} {i : ℕ}
    (hi : levelIndex P T s = i + 1) :
    ∃ s' : S, P s s' ≠ 0 ∧ levelIndex P T s' = i := by
  have hspec : ReachInSteps P (ellZero P T) (i + 1) s := hi ▸ reachInSteps_levelIndex P T s
  have hnot : ¬ ReachInSteps P (ellZero P T) i s :=
    not_reachInSteps_of_lt_levelIndex (by omega : i < levelIndex P T s)
  rcases hspec with h_i | ⟨s', hstep, hs'⟩
  · exact absurd h_i hnot
  · refine ⟨s', hstep, le_antisymm ?_ (levelIndex_step_ge hi hstep)⟩
    by_contra! hgt
    exact not_reachInSteps_of_lt_levelIndex hgt hs'

/-- Every level `j ≤ numLevels P T` is nonempty whenever `S` is nonempty. -/
theorem exists_levelIndex_eq [Nonempty S] (P : Cslib.Probability.MarkovChain S) (T : Set S)
    {j : ℕ} (hj : j ≤ numLevels P T) : ∃ s : S, levelIndex P T s = j := by
  obtain ⟨s_max, _, hs_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (levelIndex P T)
  change numLevels P T = levelIndex P T s_max at hs_max
  rw [hs_max] at hj
  suffices ∀ m (s : S), levelIndex P T s = m → ∀ j ≤ m, ∃ x : S, levelIndex P T x = j from
    this (levelIndex P T s_max) s_max rfl j hj
  intro m
  induction m with
  | zero =>
    intro s hs j hj0
    obtain rfl : j = 0 := (by omega)
    exact ⟨s, hs⟩
  | succ m ih =>
    intro s hs j hjm
    rcases Nat.of_le_succ hjm with hle | rfl
    · obtain ⟨s', _, hs'⟩ := levelIndex_step_pred hs
      exact ih s' hs' j hle
    · exact ⟨s, hs⟩

/-- `numLevels P T ≤ k` holds if and only if every state has `levelIndex P T s ≤ k`. -/
theorem numLevels_le_iff (P : Cslib.Probability.MarkovChain S) (T : Set S) (k : ℕ) :
    numLevels P T ≤ k ↔ ∀ s : S, levelIndex P T s ≤ k :=
  Finset.sup_le_iff.trans ⟨fun h s ↦ h s (Finset.mem_univ s), fun h s _ ↦ h s⟩

end FiniteLevels

end ReachabilityAndLevels

section BellmanAndContraction

variable {S : Type*} [Fintype S]

/-- One-step expectation `(expectStep P v) s = ∑ s', (P s s').toReal * v s'` of a real vector `v`
under the Markov chain `P`. -/
@[expose] def expectStep (P : Cslib.Probability.MarkovChain S) (v : S → ℝ) (s : S) : ℝ :=
  ∑ s' : S, (P s s').toReal * v s'

/-- Transition weights `(P s s').toReal` sum to `1`. -/
theorem sum_toReal_apply (P : Cslib.Probability.MarkovChain S) (s : S) :
    ∑ s' : S, (P s s').toReal = 1 := by
  have hsum : ∑ s' : S, P s s' = 1 := by rw [← (P s).tsum_coe, tsum_fintype]
  have htop : ∀ s' ∈ (Finset.univ : Finset S), P s s' ≠ ⊤ := fun s' _ ↦ (P s).apply_ne_top s'
  rw [← ENNReal.toReal_sum htop, hsum, ENNReal.toReal_one]

/-- `expectStep P` preserves constant functions. -/
@[simp] theorem expectStep_const (P : Cslib.Probability.MarkovChain S) (c : ℝ) (s : S) :
    expectStep P (fun _ ↦ c) s = c := by
  simp [expectStep, ← Finset.sum_mul, sum_toReal_apply]

/-- `expectStep P` maps `0` to `0`. -/
@[simp] theorem expectStep_zero (P : Cslib.Probability.MarkovChain S) (s : S) :
    expectStep P 0 s = 0 :=
  expectStep_const P 0 s

/-- Linearity of `expectStep P` on sums. -/
theorem expectStep_add (P : Cslib.Probability.MarkovChain S) (u v : S → ℝ) (s : S) :
    expectStep P (u + v) s = expectStep P u s + expectStep P v s := by
  simp only [expectStep, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `expectStep P` on differences. -/
theorem expectStep_sub (P : Cslib.Probability.MarkovChain S) (u v : S → ℝ) (s : S) :
    expectStep P (u - v) s = expectStep P u s - expectStep P v s := by
  simp only [expectStep, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of `expectStep P` under scalar multiplication. -/
theorem expectStep_smul (P : Cslib.Probability.MarkovChain S) (c : ℝ) (v : S → ℝ) (s : S) :
    expectStep P (fun x ↦ c * v x) s = c * expectStep P v s := by
  simp only [expectStep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  ring

/-- Pointwise monotonicity of `expectStep P`. -/
@[gcongr] theorem expectStep_mono {P : Cslib.Probability.MarkovChain S} {u v : S → ℝ}
    (h : ∀ s', u s' ≤ v s') (s : S) :
    expectStep P u s ≤ expectStep P v s :=
  Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (h s') (toReal_apply_nonneg P s s')

/-- At a deterministic transition `P s = PMF.pure u`, `expectStep P v s = v u`. -/
theorem expectStep_of_eq_pure {P : Cslib.Probability.MarkovChain S} {s u : S}
    (h : P s = PMF.pure u) (v : S → ℝ) : expectStep P v s = v u := by
  classical
  simp [expectStep, h, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Row congruence: if `P s = Q s`, then `expectStep P v s = expectStep Q v s`. -/
theorem expectStep_congr_row {P Q : Cslib.Probability.MarkovChain S} {s : S}
    (h : P s = Q s) (v : S → ℝ) : expectStep P v s = expectStep Q v s := by
  simp [expectStep, h]

/-- When `P s = μ`, `expectStep P v s` equals the weighted sum against `μ`. -/
theorem expectStep_of_eq_pmf {P : Cslib.Probability.MarkovChain S} {s : S} {μ : PMF S}
    (h : P s = μ) (v : S → ℝ) :
    expectStep P v s = ∑ s' : S, (μ s').toReal * v s' := by
  simp [expectStep, h]

/-- Splitting `expectStep P v s` at a distinguished state `sStar`. -/
theorem expectStep_eq_add_sum_erase [DecidableEq S] (P : Cslib.Probability.MarkovChain S)
    (v : S → ℝ) (s sStar : S) :
    expectStep P v s = (P s sStar).toReal * v sStar +
      ∑ x ∈ Finset.univ.erase sStar, (P s x).toReal * v x := by
  rw [expectStep, ← Finset.add_sum_erase _ _ (Finset.mem_univ sStar)]

/-- Nonnegativity of `expectStep P v s` when `0 ≤ v` pointwise. -/
theorem expectStep_nonneg {P : Cslib.Probability.MarkovChain S} {v : S → ℝ}
    (hv : ∀ s', 0 ≤ v s') (s : S) : 0 ≤ expectStep P v s := by
  simpa using expectStep_mono hv s

/-- Pointwise upper bound `expectStep P v s ≤ c` when `v ≤ c` everywhere. -/
theorem expectStep_le_of_forall_le {P : Cslib.Probability.MarkovChain S} {v : S → ℝ} {c : ℝ}
    (hv : ∀ s', v s' ≤ c) (s : S) : expectStep P v s ≤ c :=
  (expectStep_mono hv s).trans_eq (expectStep_const P c s)

/-- Pointwise lower bound `c ≤ expectStep P v s` when `c ≤ v` everywhere. -/
theorem le_expectStep_of_forall_ge {P : Cslib.Probability.MarkovChain S} {v : S → ℝ} {c : ℝ}
    (hv : ∀ s', c ≤ v s') (s : S) : c ≤ expectStep P v s :=
  (expectStep_const P c s).symm.trans_le (expectStep_mono hv s)

/-- Non-expansiveness (`1`-Lipschitzness in sup-norm) of `expectStep P`. -/
theorem abs_expectStep_le_norm (P : Cslib.Probability.MarkovChain S) (v : S → ℝ) (s : S) :
    |expectStep P v s| ≤ ‖v‖ := by
  calc |∑ s' : S, (P s s').toReal * v s'|
      ≤ ∑ s' : S, |(P s s').toReal * v s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, (P s s').toReal * |v s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (toReal_apply_nonneg P s s')]
    _ ≤ ∑ s' : S, (P s s').toReal * ‖v‖ :=
        Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm v s') (toReal_apply_nonneg P s s')
    _ = ‖v‖ := by rw [← Finset.sum_mul, sum_toReal_apply, one_mul]

/-- Substochastic step operator `subStep P T`, equal to `0` on `T` and `expectStep P v` outside
`T`. -/
@[expose] def subStep (P : Cslib.Probability.MarkovChain S) (T : Set S) (v : S → ℝ) (s : S) : ℝ :=
  @ite _ (s ∈ T) (Classical.propDecidable _) 0 (expectStep P v s)

/-- `subStep` vanishes at target states `s ∈ T`. -/
@[simp] theorem subStep_of_mem (P : Cslib.Probability.MarkovChain S) {T : Set S} (v : S → ℝ) {s : S}
    (hs : s ∈ T) : subStep P T v s = 0 := by
  simp [subStep, hs]

/-- Outside `T`, `subStep` equals `expectStep P v s`. -/
@[simp]
theorem subStep_of_notMem (P : Cslib.Probability.MarkovChain S) {T : Set S} (v : S → ℝ) {s : S}
    (hs : s ∉ T) : subStep P T v s = expectStep P v s := by
  simp [subStep, hs]

/-- `subStep P T` maps `0` to `0`. -/
@[simp] theorem subStep_zero (P : Cslib.Probability.MarkovChain S) (T : Set S) :
    subStep P T 0 = 0 := by
  ext s
  by_cases hs : s ∈ T <;> simp [hs]

/-- Pointwise monotonicity of `subStep P T`. -/
@[gcongr] theorem subStep_mono {P : Cslib.Probability.MarkovChain S} {T : Set S} {u v : S → ℝ}
    (h : ∀ s', u s' ≤ v s') (s : S) :
    subStep P T u s ≤ subStep P T v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · simp [hs, expectStep_mono h s]

/-- Pointwise additivity of `subStep P T`. -/
theorem subStep_add (P : Cslib.Probability.MarkovChain S) (T : Set S) (u v : S → ℝ) :
    subStep P T (u + v) = subStep P T u + subStep P T v := by
  ext s
  by_cases hs : s ∈ T <;> simp [hs, expectStep_add]

/-- Pointwise homogeneity of `subStep P T`. -/
theorem subStep_smul (P : Cslib.Probability.MarkovChain S) (T : Set S) (c : ℝ) (v : S → ℝ) :
    subStep P T (fun s ↦ c * v s) = fun s ↦ c * subStep P T v s := by
  ext s
  by_cases hs : s ∈ T <;> simp [hs, expectStep_smul]

/-- Pointwise absolute-value bound `|subStep P T v s| ≤ subStep P T (fun x ↦ |v x|) s`. -/
theorem abs_subStep_le (P : Cslib.Probability.MarkovChain S) (T : Set S) (v : S → ℝ) (s : S) :
    |subStep P T v s| ≤ subStep P T (fun x ↦ |v x|) s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · simp only [subStep_of_notMem _ _ hs, expectStep]
    calc |∑ s' : S, (P s s').toReal * v s'|
        ≤ ∑ s' : S, |(P s s').toReal * v s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, (P s s').toReal * |v s'| := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (toReal_apply_nonneg P s s')]

/-- Iterated absolute-value bound `|(subStep P T)^[n] v s| ≤ (subStep P T)^[n] (|v|) s`. -/
theorem abs_subStep_iterate_le (P : Cslib.Probability.MarkovChain S) (T : Set S) :
    ∀ (n : ℕ) (v : S → ℝ) (s : S),
      |(subStep P T)^[n] v s| ≤ (subStep P T)^[n] (fun x ↦ |v x|) s
  | 0, _, _ => le_rfl
  | n + 1, v, s => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (abs_subStep_le P T ((subStep P T)^[n] v) s).trans
      (subStep_mono (fun s' ↦ abs_subStep_iterate_le P T n v s') s)

/-- Iterated monotonicity of `(subStep P T)^[n]`. -/
theorem subStep_iterate_mono {P : Cslib.Probability.MarkovChain S} {T : Set S} (n : ℕ)
    {u v : S → ℝ} (h : ∀ s, u s ≤ v s) :
    ∀ s, (subStep P T)^[n] u s ≤ (subStep P T)^[n] v s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact subStep_mono ih s

/-- Iterated scalar homogeneity of `(subStep P T)^[n]`. -/
theorem subStep_iterate_smul (P : Cslib.Probability.MarkovChain S) (T : Set S) (n : ℕ) (c : ℝ)
    (v : S → ℝ) :
    (subStep P T)^[n] (fun s ↦ c * v s) = fun s ↦ c * (subStep P T)^[n] v s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, subStep_smul, Function.iterate_succ_apply']

/-- `(subStep P T)^[n] 0 = 0` for all `n`. -/
@[simp] theorem subStep_iterate_zero (P : Cslib.Probability.MarkovChain S) (T : Set S) (n : ℕ) :
    (subStep P T)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, subStep_zero]

/-- Finite-horizon **target-avoidance (survival) probability** `survivalSet P T t s`, giving the
probability that `P` started at `s` avoids `T` throughout times `0, …, t`. -/
@[expose] def survivalSet (P : Cslib.Probability.MarkovChain S) (T : Set S) (t : ℕ) : S → ℝ :=
  (subStep P T)^[t] fun s ↦ @ite _ (s ∈ T) (Classical.propDecidable _) 0 1

/-- `survivalSet P T 0` vanishes on `T`. -/
theorem survivalSet_zero_of_mem (P : Cslib.Probability.MarkovChain S) {T : Set S} {s : S}
    (hs : s ∈ T) : survivalSet P T 0 s = 0 := by
  simp [survivalSet, hs]

/-- At `t = 0`, `survivalSet P T 0 s = 1` for `s ∉ T`. -/
theorem survivalSet_zero_of_notMem (P : Cslib.Probability.MarkovChain S) {T : Set S} {s : S}
    (hs : s ∉ T) : survivalSet P T 0 s = 1 := by
  simp [survivalSet, hs]

/-- For `s ∈ T`, `survivalSet P T t s = 0` for all `t`. -/
@[simp] theorem survivalSet_of_mem (P : Cslib.Probability.MarkovChain S) {T : Set S} (t : ℕ) {s : S}
    (hs : s ∈ T) : survivalSet P T t s = 0 := by
  cases t with
  | zero => exact survivalSet_zero_of_mem P hs
  | succ t => rw [survivalSet, Function.iterate_succ_apply', subStep_of_mem _ _ hs]

/-- Step equation for `survivalSet` outside `T`. -/
theorem survivalSet_succ_of_notMem (P : Cslib.Probability.MarkovChain S) {T : Set S} (t : ℕ)
    {s : S} (hs : s ∉ T) :
    survivalSet P T (t + 1) s = expectStep P (survivalSet P T t) s := by
  rw [survivalSet, Function.iterate_succ_apply', subStep_of_notMem _ _ hs]
  rfl

/-- `survivalSet P T t s` is nonnegative. -/
theorem survivalSet_nonneg (P : Cslib.Probability.MarkovChain S) (T : Set S) (t : ℕ) (s : S) :
    0 ≤ survivalSet P T t s := by
  have h0 : ∀ x : S, (0 : S → ℝ) x ≤ @ite _ (x ∈ T) (Classical.propDecidable _) 0 1 := fun x ↦ by
    simp only [Pi.zero_apply]; split_ifs <;> norm_num
  have h := subStep_iterate_mono (P := P) (T := T) t h0 s
  simpa [survivalSet, subStep_iterate_zero] using h

/-- `survivalSet P T t s` is at most `1`. -/
theorem survivalSet_le_one (P : Cslib.Probability.MarkovChain S) (T : Set S) :
    ∀ (t : ℕ) (s : S), survivalSet P T t s ≤ 1
  | 0, s => by by_cases hs : s ∈ T <;> simp [survivalSet, hs]
  | t + 1, s => by
    by_cases hs : s ∈ T
    · simp [hs]
    · rw [survivalSet_succ_of_notMem P t hs]
      exact (expectStep_mono (survivalSet_le_one P T t) s).trans_eq (expectStep_const P 1 s)

/-- `survivalSet P T t s` decreases monotonically in `t`. -/
theorem survivalSet_succ_le (P : Cslib.Probability.MarkovChain S) (T : Set S) (t : ℕ) (s : S) :
    survivalSet P T (t + 1) s ≤ survivalSet P T t s := by
  have h10 : ∀ x, survivalSet P T 1 x ≤ survivalSet P T 0 x := fun x ↦ by
    by_cases hx : x ∈ T
    · simp [hx]
    · rw [survivalSet_zero_of_notMem P hx]
      exact survivalSet_le_one P T 1 x
  have := subStep_iterate_mono (P := P) (T := T) t h10 s
  simpa [survivalSet, ← Function.iterate_add_apply, Nat.add_comm] using this

/-- Antitonicity of `t ↦ survivalSet P T t s`. -/
theorem survivalSet_antitone (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) :
    Antitone fun t ↦ survivalSet P T t s :=
  antitone_nat_of_succ_le fun t ↦ survivalSet_succ_le P T t s

/-- **Markov multiplicative inequality for target avoidance**: if `survivalSet P T m x ≤ c` for all
`x`, then `survivalSet P T (t + m) s ≤ c * survivalSet P T t s`. -/
theorem survivalSet_add_le {P : Cslib.Probability.MarkovChain S} {T : Set S} {m : ℕ} {c : ℝ}
    (hc : ∀ x, survivalSet P T m x ≤ c) (t : ℕ) (s : S) :
    survivalSet P T (t + m) s ≤ c * survivalSet P T t s := by
  have hm_le : ∀ x, survivalSet P T m x ≤ c * survivalSet P T 0 x := fun x ↦ by
    by_cases hx : x ∈ T
    · simp [hx]
    · simpa [survivalSet_zero_of_notMem P hx] using hc x
  have hiter := subStep_iterate_mono (P := P) (T := T) t hm_le s
  rw [subStep_iterate_smul] at hiter
  simpa [survivalSet, Function.iterate_add_apply] using hiter

private theorem expectStep_split_neighbor (P : Cslib.Probability.MarkovChain S) {u : S → ℝ}
    {s sStar : S} {A B : ℝ} (hAB : A ≤ B) (hstep : P s sStar ≠ 0) (hu_star : u sStar ≤ A)
    (hu_all : ∀ x, u x ≤ B) :
    expectStep P u s ≤ minPosProb P * A + (1 - minPosProb P) * B := by
  classical
  have hp_ge : minPosProb P ≤ (P s sStar).toReal := minPosProb_le_toReal hstep
  have hexp : expectStep P u s ≤ (P s sStar).toReal * A + (1 - (P s sStar).toReal) * B := by
    rw [expectStep, ← Finset.add_sum_erase _ _ (Finset.mem_univ sStar)]
    have hrest : ∑ x ∈ Finset.univ.erase sStar, (P s x).toReal * u x ≤
        ∑ x ∈ Finset.univ.erase sStar, (P s x).toReal * B :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hu_all x) (toReal_apply_nonneg P s x)
    have hsum_erase : ∑ x ∈ Finset.univ.erase sStar, (P s x).toReal = 1 - (P s sStar).toReal := by
      have := Finset.add_sum_erase Finset.univ (fun x ↦ (P s x).toReal) (Finset.mem_univ sStar)
      rw [sum_toReal_apply] at this
      linarith
    rw [← Finset.sum_mul, hsum_erase] at hrest
    have hstar : (P s sStar).toReal * u sStar ≤ (P s sStar).toReal * A :=
      mul_le_mul_of_nonneg_left hu_star (toReal_apply_nonneg P s sStar)
    linarith
  nlinarith

/-- **Shortest-path survival bound**: when `AllReachSet P T` holds and `levelIndex P T s = i`,
`survivalSet P T i s ≤ 1 - (minPosProb P) ^ i` (the probability of reaching `T` in `i` steps from
`s` is at least `δ_min ^ i`). -/
theorem survivalSet_le_one_sub_pow_levelIndex {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) :
    ∀ {i : ℕ} {s : S}, levelIndex P T s = i →
      survivalSet P T i s ≤ 1 - (minPosProb P) ^ i
  | 0, s, hi => by
    have hsT : s ∈ T := (levelIndex_eq_zero_iff_of_allReachSet hreach s).mp hi
    simp [hsT]
  | i + 1, s, hi => by
    have hsT : s ∉ T := by
      intro hmem
      have : levelIndex P T s = 0 := (levelIndex_eq_zero_iff_of_allReachSet hreach s).mpr hmem
      omega
    obtain ⟨sStar, hstep, hsStar_lvl⟩ := levelIndex_step_pred hi
    rw [survivalSet_succ_of_notMem P i hsT]
    have hih := survivalSet_le_one_sub_pow_levelIndex hreach hsStar_lvl
    have hpos : 0 ≤ (minPosProb P) ^ i := pow_nonneg (minPosProb_pos P).le i
    calc expectStep P (survivalSet P T i) s
        ≤ minPosProb P * (1 - (minPosProb P) ^ i) + (1 - minPosProb P) * 1 :=
          expectStep_split_neighbor P (by linarith) hstep hih (survivalSet_le_one P T i)
      _ = 1 - (minPosProb P) ^ (i + 1) := by rw [pow_succ']; ring

/-- **Level-refined `k * t` survival bound**: when `AllReachSet P T` holds, `k = numLevels P T`,
`t ≥ 1`, and `levelIndex P T s = i`, avoiding `T` for `k * t` steps has probability at most
`(1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1)`. -/
theorem survivalSet_mul_numLevels_le {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) {t : ℕ} (ht : 1 ≤ t) {i : ℕ} {s : S}
    (hi : levelIndex P T s = i) :
    survivalSet P T (numLevels P T * t) s ≤
      (1 - (minPosProb P) ^ i) * (1 - (minPosProb P) ^ numLevels P T) ^ (t - 1) := by
  set k := numLevels P T
  set δ := minPosProb P
  have hδ0 : 0 ≤ δ := (minPosProb_pos P).le
  have hδ1 : δ ≤ 1 := minPosProb_le_one P
  have hk_all : ∀ x, survivalSet P T k x ≤ 1 - δ ^ k := fun x ↦ by
    have hx_le : levelIndex P T x ≤ k := levelIndex_le_numLevels P T x
    have h1 := survivalSet_antitone P T x hx_le
    have h2 := survivalSet_le_one_sub_pow_levelIndex hreach (s := x) rfl
    have hpow : δ ^ k ≤ δ ^ levelIndex P T x := pow_le_pow_of_le_one hδ0 hδ1 hx_le
    linarith
  have hgeom : ∀ m : ℕ, ∀ x, survivalSet P T (k * m) x ≤ (1 - δ ^ k) ^ m := by
    intro m
    induction m with
    | zero => intro x; simpa using survivalSet_le_one P T 0 x
    | succ m ih =>
      intro x
      rw [Nat.mul_succ]
      calc survivalSet P T (k * m + k) x
          ≤ (1 - δ ^ k) * survivalSet P T (k * m) x := survivalSet_add_le hk_all (k * m) x
        _ ≤ (1 - δ ^ k) * (1 - δ ^ k) ^ m :=
            mul_le_mul_of_nonneg_left (ih x)
              (sub_nonneg.mpr (pow_le_one₀ hδ0 hδ1))
        _ = (1 - δ ^ k) ^ (m + 1) := (pow_succ' _ _).symm
  have hbase : ∀ x, survivalSet P T (k * (t - 1)) x ≤
      (1 - δ ^ k) ^ (t - 1) * survivalSet P T 0 x := fun x ↦ by
    by_cases hx : x ∈ T
    · simp [hx]
    · simpa [survivalSet_zero_of_notMem P hx] using hgeom (t - 1) x
  have hiter := subStep_iterate_mono (P := P) (T := T) k hbase s
  rw [subStep_iterate_smul] at hiter
  have hkt : k + k * (t - 1) = k * t := by
    cases t with
    | zero => omega
    | succ m => simp [Nat.mul_succ, Nat.add_comm]
  have hiter' : survivalSet P T (k * t) s ≤ (1 - δ ^ k) ^ (t - 1) * survivalSet P T k s := by
    rw [← hkt, survivalSet, Function.iterate_add_apply]
    exact hiter
  have hik : i ≤ k := hi ▸ levelIndex_le_numLevels P T s
  have hsi : survivalSet P T k s ≤ 1 - δ ^ i :=
    (survivalSet_antitone P T s hik).trans (survivalSet_le_one_sub_pow_levelIndex hreach hi)
  have hpow_nn : 0 ≤ (1 - δ ^ k) ^ (t - 1) :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ0 hδ1)) _
  nlinarith

/-- Unified **affine Bellman operator** fixing terminal values `term` on `T` and adding stage weight
`stepCost` to the one-step expectation outside `T`. -/
@[expose] def affineBellman (P : Cslib.Probability.MarkovChain S) (T : Set S) (term stepCost : S →
  ℝ)
    (v : S → ℝ) (s : S) : ℝ :=
  @ite _ (s ∈ T) (Classical.propDecidable _) (term s) (stepCost s + expectStep P v s)

/-- Weighted reachability Bellman operator (`stepCost = 0`). -/
abbrev reachBellman (P : Cslib.Probability.MarkovChain S) (T : Set S) (w : S → ℝ) :
    (S → ℝ) → (S → ℝ) :=
  affineBellman P T w 0

/-- Stochastic shortest path (SSP) Bellman operator (`stepCost = w`). -/
abbrev sspBellman (P : Cslib.Probability.MarkovChain S) (T : Set S) (w : S → ℝ) :
    (S → ℝ) → (S → ℝ) :=
  affineBellman P T w w

/-- Evaluation of `affineBellman` on `T`. -/
@[simp] theorem affineBellman_of_mem (P : Cslib.Probability.MarkovChain S) {T : Set S}
    (term stepCost v : S → ℝ) {s : S} (hs : s ∈ T) :
    affineBellman P T term stepCost v s = term s := by
  simp [affineBellman, hs]

/-- Evaluation of `affineBellman` outside `T`. -/
@[simp] theorem affineBellman_of_notMem (P : Cslib.Probability.MarkovChain S) {T : Set S}
    (term stepCost v : S → ℝ) {s : S} (hs : s ∉ T) :
    affineBellman P T term stepCost v s = stepCost s + expectStep P v s := by
  simp [affineBellman, hs]

/-- Evaluation of `reachBellman` on `T`. -/
theorem reachBellman_of_mem (P : Cslib.Probability.MarkovChain S) {T : Set S} (w v : S → ℝ)
    {s : S} (hs : s ∈ T) : reachBellman P T w v s = w s :=
  affineBellman_of_mem P w 0 v hs

/-- Evaluation of `reachBellman` outside `T`. -/
theorem reachBellman_of_notMem (P : Cslib.Probability.MarkovChain S) {T : Set S} (w v : S → ℝ)
    {s : S} (hs : s ∉ T) : reachBellman P T w v s = expectStep P v s := by
  rw [reachBellman, affineBellman_of_notMem P w 0 v hs, Pi.zero_apply, zero_add]

/-- Evaluation of `sspBellman` on `T`. -/
theorem sspBellman_of_mem (P : Cslib.Probability.MarkovChain S) {T : Set S} (w v : S → ℝ)
    {s : S} (hs : s ∈ T) : sspBellman P T w v s = w s :=
  affineBellman_of_mem P w w v hs

/-- Evaluation of `sspBellman` outside `T`. -/
theorem sspBellman_of_notMem (P : Cslib.Probability.MarkovChain S) {T : Set S} (w v : S → ℝ)
    {s : S} (hs : s ∉ T) : sspBellman P T w v s = w s + expectStep P v s :=
  affineBellman_of_notMem P w w v hs

/-- Pointwise monotonicity of `affineBellman`. -/
@[gcongr] theorem affineBellman_mono {P : Cslib.Probability.MarkovChain S} {T : Set S}
    {term stepCost u v : S → ℝ} (h : ∀ s', u s' ≤ v s') (s : S) :
    affineBellman P T term stepCost u s ≤ affineBellman P T term stepCost v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · simp [hs, expectStep_mono h s]

/-- Iterated monotonicity of `affineBellman`. -/
theorem affineBellman_iterate_mono {P : Cslib.Probability.MarkovChain S} {T : Set S}
    {term stepCost : S → ℝ} (n : ℕ) {u v : S → ℝ} (h : ∀ s', u s' ≤ v s') :
    ∀ s, (affineBellman P T term stepCost)^[n] u s ≤ (affineBellman P T term stepCost)^[n] v s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact affineBellman_mono ih s

/-- Differences of `affineBellman` iterates evolve purely via `subStep P T` (cancelling both
`term` and `stepCost`). -/
theorem affineBellman_iterate_sub (P : Cslib.Probability.MarkovChain S) (T : Set S)
    (term stepCost : S → ℝ) :
    ∀ (n : ℕ) (u v : S → ℝ),
      (affineBellman P T term stepCost)^[n + 1] u -
        (affineBellman P T term stepCost)^[n + 1] v =
        (subStep P T)^[n + 1] (u - v)
  | 0, u, v => by
    ext s
    by_cases hs : s ∈ T <;> simp [hs, expectStep_sub]
  | n + 1, u, v => by
    have ih := affineBellman_iterate_sub P T term stepCost n u v
    ext s
    by_cases hs : s ∈ T
    · simp [Function.iterate_succ_apply' _ (n + 1), hs]
    · rw [Pi.sub_apply, Function.iterate_succ_apply' _ (n + 1),
        Function.iterate_succ_apply' _ (n + 1),
        affineBellman_of_notMem _ _ _ _ hs, affineBellman_of_notMem _ _ _ _ hs,
        add_sub_add_left_eq_sub, ← expectStep_sub,
        ih, Function.iterate_succ_apply' _ (n + 1), subStep_of_notMem _ _ hs]

/-- `affineBellman` is `1`-Lipschitz (non-expansive) in the sup-norm. -/
theorem norm_affineBellman_sub_le (P : Cslib.Probability.MarkovChain S) (T : Set S)
    (term stepCost u v : S → ℝ) :
    ‖affineBellman P T term stepCost u - affineBellman P T term stepCost v‖ ≤ ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))]
  intro s
  by_cases hs : s ∈ T
  · simp [hs]
  · simp only [Pi.sub_apply, affineBellman_of_notMem _ _ _ _ hs, add_sub_add_left_eq_sub,
      ← expectStep_sub, Real.norm_eq_abs]
    exact abs_expectStep_le_norm P (u - v) s

/-- **Interval Value Iteration (`IVI`) `k * t` level bound**: if `AllReachSet P T`, `u₀` and `l₀`
agree on `T` and satisfy `|u₀ s - l₀ s| ≤ C` (`0 ≤ C`) outside `T`, then after `k * t` (`t ≥ 1`,
`k = numLevels P T`) Bellman updates, every state `s` at level `i` has interval width at most
`(1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1) * C`. -/
theorem affineBellman_ivi_interval_bound {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost l₀ u₀ : S → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hT_eq : ∀ s ∈ T, u₀ s = l₀ s) (hbound : ∀ s ∉ T, |u₀ s - l₀ s| ≤ C)
    {t : ℕ} (ht : 1 ≤ t) {i : ℕ} {s : S} (hi : levelIndex P T s = i) :
    |(affineBellman P T term stepCost)^[numLevels P T * t] u₀ s -
      (affineBellman P T term stepCost)^[numLevels P T * t] l₀ s| ≤
      (1 - (minPosProb P) ^ i) * (1 - (minPosProb P) ^ numLevels P T) ^ (t - 1) * C := by
  set k := numLevels P T
  by_cases hk0 : k = 0
  · have hi0 : i = 0 := by
      have := levelIndex_le_numLevels P T s
      omega
    subst hi0
    have hsT : s ∈ T := (levelIndex_eq_zero_iff_of_allReachSet hreach s).mp hi
    simp [hk0, hT_eq s hsT]
  · have hkt_pos : 1 ≤ k * t := Nat.mul_pos (Nat.pos_of_ne_zero hk0) ht
    have hdiff : (affineBellman P T term stepCost)^[k * t] u₀ -
        (affineBellman P T term stepCost)^[k * t] l₀ = (subStep P T)^[k * t] (u₀ - l₀) := by
      rw [show k * t = (k * t - 1) + 1 by omega]
      exact affineBellman_iterate_sub P T term stepCost (k * t - 1) u₀ l₀
    have habs0 : ∀ x, |(u₀ - l₀) x| ≤ C * survivalSet P T 0 x := fun x ↦ by
      by_cases hx : x ∈ T
      · simp [hx, hT_eq x hx]
      · simpa [survivalSet_zero_of_notMem P hx] using hbound x hx
    calc |(affineBellman P T term stepCost)^[k * t] u₀ s -
            (affineBellman P T term stepCost)^[k * t] l₀ s|
        = |(subStep P T)^[k * t] (u₀ - l₀) s| := congrArg (fun f : S → ℝ ↦ |f s|) hdiff
      _ ≤ (subStep P T)^[k * t] (fun x ↦ |(u₀ - l₀) x|) s :=
          abs_subStep_iterate_le P T (k * t) (u₀ - l₀) s
      _ ≤ (subStep P T)^[k * t] (fun x ↦ C * survivalSet P T 0 x) s :=
          subStep_iterate_mono (k * t) habs0 s
      _ = C * survivalSet P T (k * t) s := by
          rw [subStep_iterate_smul]
          rfl
      _ ≤ C * ((1 - (minPosProb P) ^ i) * (1 - (minPosProb P) ^ k) ^ (t - 1)) :=
          mul_le_mul_of_nonneg_left (survivalSet_mul_numLevels_le hreach ht hi) hC
      _ = (1 - (minPosProb P) ^ i) * (1 - (minPosProb P) ^ k) ^ (t - 1) * C := by ring

/-- Strict sup-norm contraction of `(affineBellman P T term stepCost)^[Fintype.card S + 1]` with
contraction factor `1 - δ_min ^ |S| < 1` whenever `AllReachSet P T`. -/
theorem contractingWith_affineBellman_iterate {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) :
    ContractingWith
      ⟨1 - (minPosProb P) ^ Fintype.card S,
        sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos P).le (minPosProb_le_one P))⟩
      ((affineBellman P T term stepCost)^[Fintype.card S + 1]) := by
  set δ := minPosProb P
  set N := Fintype.card S
  have hδ0 : 0 < δ := minPosProb_pos P
  have hδ1 : δ ≤ 1 := minPosProb_le_one P
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  · change 1 - δ ^ N < 1
    linarith [pow_pos hδ0 N]
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖(affineBellman P T term stepCost)^[N + 1] u -
        (affineBellman P T term stepCost)^[N + 1] v‖ ≤ (1 - δ ^ N) * ‖u - v‖
    rw [pi_norm_le_iff_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ0.le hδ1)) (norm_nonneg _))]
    intro s
    rw [Pi.sub_apply, Real.norm_eq_abs,
      show (affineBellman P T term stepCost)^[N + 1] u s -
          (affineBellman P T term stepCost)^[N + 1] v s =
        (subStep P T)^[N + 1] (u - v) s from
        congrFun (affineBellman_iterate_sub P T term stepCost N u v) s]
    have hstep1 : ∀ x, |subStep P T (u - v) x| ≤ ‖u - v‖ * survivalSet P T 0 x := fun x ↦ by
      by_cases hx : x ∈ T
      · simp [hx]
      · rw [subStep_of_notMem _ _ hx, survivalSet_zero_of_notMem P hx, mul_one]
        exact abs_expectStep_le_norm P (u - v) x
    have hiter : |(subStep P T)^[N + 1] (u - v) s| ≤ ‖u - v‖ * survivalSet P T N s := by
      rw [Function.iterate_succ_apply]
      exact (abs_subStep_iterate_le P T N _ s).trans
        ((subStep_iterate_mono N hstep1 s).trans_eq (by rw [subStep_iterate_smul]; rfl))
    have hi_le : levelIndex P T s ≤ N := levelIndex_le_card P T s
    have hsurv : survivalSet P T N s ≤ 1 - δ ^ N := by
      have h1 := (survivalSet_antitone P T s hi_le).trans
        (survivalSet_le_one_sub_pow_levelIndex hreach (s := s) rfl)
      have hpow : δ ^ N ≤ δ ^ levelIndex P T s := pow_le_pow_of_le_one hδ0.le hδ1 hi_le
      linarith
    exact hiter.trans (by nlinarith [norm_nonneg (u - v)])

/-- The **unique Bellman fixed-point value vector** `affineBellmanVal P T term stepCost` when
`AllReachSet P T` holds (`0` otherwise). -/
def affineBellmanVal (P : Cslib.Probability.MarkovChain S) (T : Set S) (term stepCost : S → ℝ) :
    S → ℝ := by
  classical
  exact if h : AllReachSet P T then
    (contractingWith_affineBellman_iterate h term stepCost).fixedPoint
      ((affineBellman P T term stepCost)^[Fintype.card S + 1])
  else 0

/-- Weighted reachability value vector `reachVal P T w` on a finite Markov chain. -/
abbrev reachVal (P : Cslib.Probability.MarkovChain S) (T : Set S) (w : S → ℝ) : S → ℝ :=
  affineBellmanVal P T w 0

/-- Stochastic shortest path (SSP) value vector `sspVal P T w` on a finite Markov chain. -/
abbrev sspVal (P : Cslib.Probability.MarkovChain S) (T : Set S) (w : S → ℝ) : S → ℝ :=
  affineBellmanVal P T w w

/-- When `AllReachSet P T` holds, `affineBellmanVal` is a fixed point of `affineBellman`. -/
theorem affineBellmanVal_isFixedPt {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) :
    Function.IsFixedPt (affineBellman P T term stepCost)
      (affineBellmanVal P T term stepCost) := by
  classical
  simp only [affineBellmanVal, hreach, ↓reduceDIte]
  exact (contractingWith_affineBellman_iterate hreach term stepCost).isFixedPt_fixedPoint_iterate

/-- **Uniqueness of the Bellman fixed point**: when `AllReachSet P T` holds, any fixed point `v` of
`affineBellman P T term stepCost` equals `affineBellmanVal P T term stepCost`. -/
theorem affineBellman_fixedPt_unique {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) {term stepCost v : S → ℝ}
    (hv : affineBellman P T term stepCost v = v) :
    v = affineBellmanVal P T term stepCost := by
  classical
  simp only [affineBellmanVal, hreach, ↓reduceDIte]
  exact (contractingWith_affineBellman_iterate hreach term stepCost).fixedPoint_unique
    (Function.IsFixedPt.iterate hv (Fintype.card S + 1))

/-- Evaluation of `affineBellmanVal` at target states `s ∈ T`. -/
@[simp] theorem affineBellmanVal_of_mem {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∈ T) :
    affineBellmanVal P T term stepCost s = term s := by
  rw [← affineBellmanVal_isFixedPt hreach term stepCost, affineBellman_of_mem _ _ _ _ hs]

/-- Bellman equation for `affineBellmanVal` outside `T`. -/
theorem affineBellmanVal_of_notMem {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∉ T) :
    affineBellmanVal P T term stepCost s =
      stepCost s + expectStep P (affineBellmanVal P T term stepCost) s := by
  conv_lhs => rw [← affineBellmanVal_isFixedPt hreach term stepCost]
  exact affineBellman_of_notMem P term stepCost _ hs

/-- **Global convergence of Bellman value iteration**: for every initial vector `v₀ : S → ℝ`,
`(affineBellman P T term stepCost)^[n] v₀` converges to `affineBellmanVal P T term stepCost` as
`n → ∞` whenever `AllReachSet P T`. -/
theorem tendsto_iterate_affineBellman {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost v₀ : S → ℝ) :
    Tendsto (fun n ↦ (affineBellman P T term stepCost)^[n] v₀) atTop
      (𝓝 (affineBellmanVal P T term stepCost)) := by
  set f := affineBellman P T term stepCost
  set vStar := affineBellmanVal P T term stepCost
  set N := Fintype.card S + 1
  have hsub : ∀ r < N, Tendsto (fun q ↦ f^[N * q + r] v₀) atTop (𝓝 vStar) := fun r _ ↦ by
    have h1 : (fun q ↦ f^[N * q + r] v₀) = fun q ↦ (f^[N])^[q] (f^[r] v₀) := by
      ext q; rw [Function.iterate_add_apply, Function.iterate_mul]
    rw [h1]
    classical
    simp only [vStar, affineBellmanVal, hreach, ↓reduceDIte]
    exact (contractingWith_affineBellman_iterate hreach term stepCost).tendsto_iterate_fixedPoint _
  rw [Metric.tendsto_atTop]
  intro ε hε
  choose M hM using fun r : Fin N ↦ (Metric.tendsto_atTop.mp (hsub r.1 r.2)) ε hε
  refine ⟨(Finset.univ.sup M + 1) * N, fun n hn ↦ ?_⟩
  have hN_pos : 0 < N := Nat.succ_pos _
  let r : Fin N := ⟨n % N, Nat.mod_lt n hN_pos⟩
  have hq : M r ≤ n / N := by
    have hmul : (Finset.univ.sup M + 1) * N ≤ (n / N + 1) * N := by
      have := Nat.div_add_mod n N; have := Nat.mod_lt n hN_pos; nlinarith
    exact (Finset.le_sup (Finset.mem_univ r)).trans
      (by have := Nat.le_of_mul_le_mul_right hmul hN_pos; omega)
  have hn_eq : N * (n / N) + r.1 = n := Nat.div_add_mod n N
  rw [← hn_eq]
  exact hM r (n / N) hq

/-- **Subsolution comparison principle**: if `AllReachSet P T` and `l ≤ affineBellman l`, then
`l ≤ affineBellmanVal`. -/
theorem le_affineBellmanVal_of_le_affineBellman {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) {term stepCost l : S → ℝ}
    (hl : ∀ s, l s ≤ affineBellman P T term stepCost l s) (s : S) :
    l s ≤ affineBellmanVal P T term stepCost s := by
  have hiter : ∀ n x, l x ≤ (affineBellman P T term stepCost)^[n] l x := by
    intro n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (hl x).trans (affineBellman_mono ih x)
  have htend := (tendsto_pi_nhds.mp (tendsto_iterate_affineBellman hreach term stepCost l)) s
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hiter n s)

/-- **Supersolution comparison principle**: if `AllReachSet P T` and `affineBellman u ≤ u`, then
`affineBellmanVal ≤ u`. -/
theorem affineBellmanVal_le_of_affineBellman_le {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) {term stepCost u : S → ℝ}
    (hu : ∀ s, affineBellman P T term stepCost u s ≤ u s) (s : S) :
    affineBellmanVal P T term stepCost s ≤ u s := by
  have hiter : ∀ n x, (affineBellman P T term stepCost)^[n] u x ≤ u x := by
    intro n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (affineBellman_mono ih x).trans (hu x)
  have htend := (tendsto_pi_nhds.mp (tendsto_iterate_affineBellman hreach term stepCost u)) s
  exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hiter n s)

end BellmanAndContraction

section ReducedChainGuessing

variable {S : Type*} [Fintype S]

/-- Probability `hitBeforeProb P T s x` of hitting `s` before `T` starting from `x`. -/
def hitBeforeProb (P : Cslib.Probability.MarkovChain S) (T : Set S) (s : S) : S → ℝ :=
  reachVal (reduceChain P s) (insert s T) fun x ↦ @ite _ (x = s) (Classical.propDecidable _) 1 0

private theorem hitBeforeProb_nonneg {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (s x : S) : 0 ≤ hitBeforeProb P T s x := by
  rw [hitBeforeProb, reachVal]
  refine le_affineBellmanVal_of_le_affineBellman (hreach.insert_reduceChain s)
    (l := 0) (fun y ↦ ?_) x
  by_cases hy : y ∈ insert s T
  · rw [affineBellman_of_mem _ _ _ _ hy, Pi.zero_apply]
    split_ifs <;> norm_num
  · simp [hy]

private theorem hitBeforeProb_le_one {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (s x : S) : hitBeforeProb P T s x ≤ 1 := by
  rw [hitBeforeProb, reachVal]
  refine affineBellmanVal_le_of_affineBellman_le (hreach.insert_reduceChain s)
    (u := fun _ ↦ 1) (fun y ↦ ?_) x
  by_cases hy : y ∈ insert s T
  · rw [affineBellman_of_mem _ _ _ _ hy]
    split_ifs <;> norm_num
  · simp [hy]

/-- **Harmonic linear interpolation on reduced Markov chains**: for `s ∉ T` and any guessed value
`γ : ℝ`, the value of `reduceChain P s` with target `insert s T` and weight `γ` at `s` equals
`val_M(x) + (γ - val_M(s)) * hitBeforeProb P T s x`. -/
theorem affineBellmanVal_insert_eq {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∉ T) (γ : ℝ) (x : S) :
    affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost x =
      affineBellmanVal P T term stepCost x +
        (γ - affineBellmanVal P T term stepCost s) * hitBeforeProb P T s x := by
  set v := affineBellmanVal P T term stepCost
  set p := hitBeforeProb P T s
  set g : S → ℝ := fun y ↦ v y + (γ - v s) * p y
  have hQ_reach : AllReachSet (reduceChain P s) (insert s T) := hreach.insert_reduceChain s
  suffices hg : g = affineBellmanVal (reduceChain P s) (insert s T)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost from
    (congrFun hg x).symm
  refine affineBellman_fixedPt_unique hQ_reach (funext fun y ↦ ?_)
  by_cases hys : y = s
  · subst hys
    have hp_self : p y = 1 := by
      simp [p, hitBeforeProb, reachVal, affineBellmanVal_of_mem hQ_reach _ _ (Set.mem_insert y T)]
    simp [g, hp_self]
  · by_cases hyT : y ∈ T
    · have hy_ins : y ∈ insert s T := Set.mem_insert_of_mem s hyT
      have hp_T : p y = 0 := by
        change hitBeforeProb P T s y = 0
        rw [hitBeforeProb, reachVal, affineBellmanVal_of_mem hQ_reach _ _ hy_ins, ite_eq_right hys]
      have hv_T : v y = term y := affineBellmanVal_of_mem hreach term stepCost hyT
      simp [g, hy_ins, hys, hp_T, hv_T]
    · have hy_nins : y ∉ insert s T := fun h ↦ h.elim hys hyT
      have hexp_eq : ∀ f : S → ℝ, expectStep (reduceChain P s) f y = expectStep P f y := fun f ↦ by
        simp [expectStep, reduceChain_of_ne P hys]
      have hv_step : v y = stepCost y + expectStep P v y :=
        affineBellmanVal_of_notMem hreach term stepCost hyT
      have hp_step : p y = expectStep P p y := by
        have := affineBellmanVal_of_notMem hQ_reach
          (fun z ↦ @ite _ (z = s) (Classical.propDecidable _) 1 0) 0 hy_nins
        simpa [p, hitBeforeProb, reachVal, hexp_eq] using this
      rw [affineBellman_of_notMem _ _ _ _ hy_nins, hexp_eq]
      change stepCost y + expectStep P (v + fun z ↦ (γ - v s) * p z) y = v y + (γ - v s) * p y
      rw [expectStep_add, expectStep_smul, ← hp_step]
      linarith

/-- Monotonicity of reduced-chain values with respect to the guessed terminal value `γ` at `s`. -/
theorem affineBellmanVal_insert_mono {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∉ T) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (x : S) :
    affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₁ (term y)) stepCost x ≤
      affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₂ (term y)) stepCost x := by
  rw [affineBellmanVal_insert_eq hreach term stepCost hs γ₁ x,
    affineBellmanVal_insert_eq hreach term stepCost hs γ₂ x]
  have hp0 : 0 ≤ hitBeforeProb P T s x := hitBeforeProb_nonneg hreach s x
  nlinarith

/-- `1`-Lipschitzness of reduced-chain values with respect to the guessed value `γ` at `s`. -/
theorem abs_affineBellmanVal_insert_sub_le {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∉ T) (γ₁ γ₂ : ℝ) (x : S) :
    |affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₁ (term y)) stepCost x -
      affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₂ (term y)) stepCost x| ≤
      |γ₁ - γ₂| := by
  rw [affineBellmanVal_insert_eq hreach term stepCost hs γ₁ x,
    affineBellmanVal_insert_eq hreach term stepCost hs γ₂ x]
  have hsub : affineBellmanVal P T term stepCost x +
        (γ₁ - affineBellmanVal P T term stepCost s) * hitBeforeProb P T s x -
      (affineBellmanVal P T term stepCost x +
        (γ₂ - affineBellmanVal P T term stepCost s) * hitBeforeProb P T s x) =
      (γ₁ - γ₂) * hitBeforeProb P T s x := by ring
  rw [hsub, abs_mul, abs_of_nonneg (hitBeforeProb_nonneg hreach s x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hitBeforeProb_le_one hreach s x)

/-- Substituting the true value `γ = affineBellmanVal P T term stepCost s` leaves the value vector
unchanged everywhere. -/
theorem affineBellmanVal_insert_self_eq {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∉ T) (x : S) :
    affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _)
          (affineBellmanVal P T term stepCost s) (term y)) stepCost x =
      affineBellmanVal P T term stepCost x := by
  rw [affineBellmanVal_insert_eq hreach term stepCost hs _ x, sub_self, zero_mul, add_zero]

private theorem pow_card_le_one_sub_returnProb {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) {s : S} (hs : s ∉ T) :
    (minPosProb P) ^ Fintype.card S ≤ 1 - expectStep P (hitBeforeProb P T s) s := by
  classical
  set p := hitBeforeProb P T s
  set δ := minPosProb P
  have hQ_reach : AllReachSet (reduceChain P s) (insert s T) := hreach.insert_reduceChain s
  have hp_lt_lvl : ∀ j : ℕ, j < levelIndex P T s →
      ∀ y : S, levelIndex P T y = j → δ ^ j ≤ 1 - p y := by
    intro j
    induction j with
    | zero =>
      intro _ y hy0
      have hyT : y ∈ T := (levelIndex_eq_zero_iff_of_allReachSet hreach y).mp hy0
      have hys : y ≠ s := fun h ↦ hs (h ▸ hyT)
      have hp0 : p y = 0 := by
        change hitBeforeProb P T s y = 0
        rw [hitBeforeProb, reachVal,
          affineBellmanVal_of_mem hQ_reach _ _ (Set.mem_insert_of_mem s hyT), ite_eq_right hys]
      simp [hp0]
    | succ m ih =>
      intro hm_lt y hym
      have hys : y ≠ s := by
        intro h
        rw [h] at hym
        omega
      have hyT : y ∉ T := by
        intro hyT
        have : levelIndex P T y = 0 := (levelIndex_eq_zero_iff_of_allReachSet hreach y).mpr hyT
        omega
      have hy_nins : y ∉ insert s T := fun h ↦ h.elim hys hyT
      obtain ⟨yStar, hstep, hyStar_lvl⟩ := levelIndex_step_pred hym
      have hih_star : δ ^ m ≤ 1 - p yStar := ih (by omega) yStar hyStar_lvl
      have hp_eq : p y = expectStep P p y := by
        have := affineBellmanVal_of_notMem hQ_reach
          (fun z ↦ @ite _ (z = s) (Classical.propDecidable _) 1 0) 0 hy_nins
        simpa [p, hitBeforeProb, reachVal, expectStep, reduceChain_of_ne P hys] using this
      have h1sub : 1 - p y = expectStep P (fun z ↦ 1 - p z) y := by
        change 1 - p y = expectStep P ((fun _ ↦ 1) - p) y
        rw [expectStep_sub, expectStep_const, hp_eq]
      rw [h1sub, expectStep, ← Finset.add_sum_erase _ _ (Finset.mem_univ yStar)]
      have hrest_nn : 0 ≤ ∑ z ∈ Finset.univ.erase yStar, (P y z).toReal * (1 - p z) :=
        Finset.sum_nonneg fun z _ ↦
          mul_nonneg (toReal_apply_nonneg P y z) (sub_nonneg.mpr (hitBeforeProb_le_one hreach s z))
      have hstar_ge : δ ^ (m + 1) ≤ (P y yStar).toReal * (1 - p yStar) := by
        rw [pow_succ']
        exact mul_le_mul (minPosProb_le_toReal hstep) hih_star
          (pow_nonneg (minPosProb_pos P).le m) (toReal_apply_nonneg P y yStar)
      linarith
  have hs_pos : 1 ≤ levelIndex P T s := by
    by_contra! h0
    have : levelIndex P T s = 0 := (by omega)
    exact hs ((levelIndex_eq_zero_iff_of_allReachSet hreach s).mp this)
  obtain ⟨sStar, hstep, hsStar_lvl⟩ :=
    levelIndex_step_pred (P := P) (T := T) (s := s) (i := levelIndex P T s - 1) (by omega)
  have hstar_bound : δ ^ (levelIndex P T s - 1) ≤ 1 - p sStar :=
    hp_lt_lvl (levelIndex P T s - 1) (by omega) sStar hsStar_lvl
  have h1sub : 1 - expectStep P p s = expectStep P (fun z ↦ 1 - p z) s := by
    change 1 - expectStep P p s = expectStep P ((fun _ ↦ 1) - p) s
    rw [expectStep_sub, expectStep_const]
  have hret_ge : δ ^ levelIndex P T s ≤ 1 - expectStep P p s := by
    rw [h1sub, expectStep, ← Finset.add_sum_erase _ _ (Finset.mem_univ sStar)]
    have hrest_nn : 0 ≤ ∑ z ∈ Finset.univ.erase sStar, (P s z).toReal * (1 - p z) :=
      Finset.sum_nonneg fun z _ ↦
        mul_nonneg (toReal_apply_nonneg P s z) (sub_nonneg.mpr (hitBeforeProb_le_one hreach s z))
    have hstar_ge : δ ^ levelIndex P T s ≤ (P s sStar).toReal * (1 - p sStar) := by
      rw [show levelIndex P T s = (levelIndex P T s - 1) + 1 by omega, pow_succ']
      exact mul_le_mul (minPosProb_le_toReal hstep) hstar_bound
        (pow_nonneg (minPosProb_pos P).le _) (toReal_apply_nonneg P s sStar)
    linarith
  exact (pow_le_pow_of_le_one (minPosProb_pos P).le (minPosProb_le_one P)
    (levelIndex_le_card P T s)).trans hret_ge

private theorem affineBellman_insert_sub_eq {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) {s : S} (hs : s ∉ T) (γ : ℝ) :
    affineBellman P T term stepCost
        (affineBellmanVal (reduceChain P s) (insert s T)
          (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost) s - γ =
      (affineBellmanVal P T term stepCost s - γ) *
        (1 - expectStep P (hitBeforeProb P T s) s) := by
  rw [affineBellman_of_notMem _ _ _ _ hs]
  have hfun : affineBellmanVal (reduceChain P s) (insert s T)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost =
      affineBellmanVal P T term stepCost +
        fun x ↦ (γ - affineBellmanVal P T term stepCost s) * hitBeforeProb P T s x :=
    funext (affineBellmanVal_insert_eq hreach term stepCost hs γ)
  rw [hfun, expectStep_add, expectStep_smul]
  have hv_step := affineBellmanVal_of_notMem hreach term stepCost hs
  linarith

/-- **Exact one-step Bellman guess verification (lower bound)**: for any `s ∈ S` and guess `γ : ℝ`,
applying one Bellman update of `(P, T)` at `s` to the reduced-chain value vector exceeds `γ` if and
only if the true value at `s` exceeds `γ`. -/
theorem gt_iff_affineBellman_insert_gt {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) (s : S) (γ : ℝ) :
    affineBellman P T term stepCost
        (affineBellmanVal (reduceChain P s) (insert s T)
          (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost) s > γ ↔
      affineBellmanVal P T term stepCost s > γ := by
  by_cases hs : s ∈ T
  · simp [hs, affineBellmanVal_of_mem hreach term stepCost hs]
  · have hpos : 0 < 1 - expectStep P (hitBeforeProb P T s) s :=
      (pow_pos (minPosProb_pos P) (Fintype.card S)).trans_le
        (pow_card_le_one_sub_returnProb hreach hs)
    have hid := affineBellman_insert_sub_eq hreach term stepCost hs γ
    constructor <;> intro h
    · have hmul : 0 < (affineBellmanVal P T term stepCost s - γ) *
          (1 - expectStep P (hitBeforeProb P T s) s) := by linarith
      have hsub := pos_of_mul_pos_left hmul hpos.le
      linarith
    · have hmul : 0 < (affineBellmanVal P T term stepCost s - γ) *
          (1 - expectStep P (hitBeforeProb P T s) s) := mul_pos (by linarith) hpos
      linarith

/-- **Exact one-step Bellman guess verification (upper bound)**: symmetric characterization for
strictly overestimated guesses. -/
theorem lt_iff_affineBellman_insert_lt {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) (s : S) (γ : ℝ) :
    affineBellman P T term stepCost
        (affineBellmanVal (reduceChain P s) (insert s T)
          (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost) s < γ ↔
      affineBellmanVal P T term stepCost s < γ := by
  by_cases hs : s ∈ T
  · simp [hs, affineBellmanVal_of_mem hreach term stepCost hs]
  · have hpos : 0 < 1 - expectStep P (hitBeforeProb P T s) s :=
      (pow_pos (minPosProb_pos P) (Fintype.card S)).trans_le
        (pow_card_le_one_sub_returnProb hreach hs)
    have hid := affineBellman_insert_sub_eq hreach term stepCost hs γ
    constructor <;> intro h
    · have hmul : (affineBellmanVal P T term stepCost s - γ) *
          (1 - expectStep P (hitBeforeProb P T s) s) < 0 := by linarith
      have hsub : affineBellmanVal P T term stepCost s - γ < 0 := by
        by_contra! hnn
        exact not_le_of_gt hmul (mul_nonneg hnn hpos.le)
      linarith
    · have hmul : (affineBellmanVal P T term stepCost s - γ) *
          (1 - expectStep P (hitBeforeProb P T s) s) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hpos
      linarith

/-- **Approximate Bellman guess verification (`δ_min ^ |S|`-encompassing, lower bound)**: if
`f ≤ val_{M[s = γ]}` and `affineBellman f s + δ_min ^ |S| * ε > γ` (`ε > 0`), then
`val_M(s) > γ - ε`. -/
theorem affineBellman_encompassing_lower {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ affineBellmanVal (reduceChain P s) (insert s T)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost x)
    {ε : ℝ} (hε : 0 < ε)
    (hgt : affineBellman P T term stepCost f s + (minPosProb P) ^ Fintype.card S * ε > γ) :
    affineBellmanVal P T term stepCost s > γ - ε := by
  have hmono : affineBellman P T term stepCost f s ≤
      affineBellman P T term stepCost
        (affineBellmanVal (reduceChain P s) (insert s T)
          (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost) s :=
    affineBellman_mono hf s
  by_cases hs : s ∈ T
  · simp only [affineBellman_of_mem _ _ _ _ hs] at hgt
    rw [affineBellmanVal_of_mem hreach term stepCost hs]
    have hpow_le : (minPosProb P) ^ Fintype.card S ≤ 1 :=
      pow_le_one₀ (minPosProb_pos P).le (minPosProb_le_one P)
    nlinarith
  · have hret := pow_card_le_one_sub_returnProb hreach hs
    have hid := affineBellman_insert_sub_eq hreach term stepCost hs γ
    have hpow_pos : 0 < (minPosProb P) ^ Fintype.card S := pow_pos (minPosProb_pos P) _
    by_cases hval : γ ≤ affineBellmanVal P T term stepCost s
    · linarith
    · push Not at hval
      have h1 : (γ - affineBellmanVal P T term stepCost s) *
          (minPosProb P) ^ Fintype.card S ≤
          (γ - affineBellmanVal P T term stepCost s) *
            (1 - expectStep P (hitBeforeProb P T s) s) :=
        mul_le_mul_of_nonneg_left hret (by linarith)
      have h2 : (γ - affineBellmanVal P T term stepCost s) *
          (minPosProb P) ^ Fintype.card S < (minPosProb P) ^ Fintype.card S * ε := by linarith
      have h3 : γ - affineBellmanVal P T term stepCost s < ε := by
        nlinarith
      linarith

/-- **Approximate Bellman guess verification (`δ_min ^ |S|`-encompassing, upper bound)**: symmetric
version for upper bounds `u ≥ val_{M[s = γ]}`. -/
theorem affineBellman_encompassing_upper {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (term stepCost : S → ℝ) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, affineBellmanVal (reduceChain P s) (insert s T)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost x ≤ u x)
    {ε : ℝ} (hε : 0 < ε)
    (hlt : affineBellman P T term stepCost u s - (minPosProb P) ^ Fintype.card S * ε < γ) :
    affineBellmanVal P T term stepCost s < γ + ε := by
  have hmono : affineBellman P T term stepCost
        (affineBellmanVal (reduceChain P s) (insert s T)
          (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (term y)) stepCost) s ≤
      affineBellman P T term stepCost u s :=
    affineBellman_mono hu s
  by_cases hs : s ∈ T
  · simp only [affineBellman_of_mem _ _ _ _ hs] at hlt
    rw [affineBellmanVal_of_mem hreach term stepCost hs]
    have hpow_le : (minPosProb P) ^ Fintype.card S ≤ 1 :=
      pow_le_one₀ (minPosProb_pos P).le (minPosProb_le_one P)
    nlinarith
  · have hret := pow_card_le_one_sub_returnProb hreach hs
    have hid := affineBellman_insert_sub_eq hreach term stepCost hs γ
    have hpow_pos : 0 < (minPosProb P) ^ Fintype.card S := pow_pos (minPosProb_pos P) _
    by_cases hval : affineBellmanVal P T term stepCost s ≤ γ
    · linarith
    · push Not at hval
      have h1 : (affineBellmanVal P T term stepCost s - γ) *
          (minPosProb P) ^ Fintype.card S ≤
          (affineBellmanVal P T term stepCost s - γ) *
            (1 - expectStep P (hitBeforeProb P T s) s) :=
        mul_le_mul_of_nonneg_left hret (by linarith)
      have h2 : (affineBellmanVal P T term stepCost s - γ) *
          (minPosProb P) ^ Fintype.card S < (minPosProb P) ^ Fintype.card S * ε := by linarith
      nlinarith

end ReducedChainGuessing

section PrivateWitnesses

-- Non-vacuity and sharpness check on a 2-state absorbing Markov chain.
example :
    ∃ (P : Cslib.Probability.MarkovChain (Fin 2)) (T : Set (Fin 2)) (w : Fin 2 → ℝ),
      IsAbsorbingSet P T ∧ AllReachSet P T ∧ numLevels P T = 1 ∧
      reachVal P T w 1 = w 0 ∧
      (affineBellman P T w 0
          (affineBellmanVal (reduceChain P 1) (insert 1 T)
            (fun y ↦ @ite _ (y = 1) (Classical.propDecidable _) 0 (w y)) 0) 1 > 0 ↔
        reachVal P T w 1 > 0) := by
  let P : Cslib.Probability.MarkovChain (Fin 2) := ⟨fun _ ↦ PMF.pure 0⟩
  let T : Set (Fin 2) := {0}
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hAbs : IsAbsorbingSet P T := fun x hx ↦ by rcases Set.mem_singleton_iff.mp hx with rfl; rfl
  have hP0 : P 0 = PMF.pure 0 := rfl
  have hP1 : P 1 = PMF.pure 0 := rfl
  have hReach : AllReachSet P T := fun x ↦ by
    fin_cases x
    · exact reachesSet_of_mem rfl
    · exact ⟨0, rfl, Relation.ReflTransGen.single (by simp [hP1])⟩
  have hlvl0 : levelIndex P T 0 = 0 := (levelIndex_eq_zero_iff_of_allReachSet hReach 0).mpr rfl
  have hlvl1 : levelIndex P T 1 = 1 := le_antisymm
    (levelIndex_le_of_reachInSteps P T (Or.inr ⟨0, by simp [hP1], Or.inl rfl⟩))
    (by by_contra! h0; have :=
      (levelIndex_eq_zero_iff_of_allReachSet hReach 1).mp (by omega); simp [T] at this)
  have hnum : numLevels P T = 1 := le_antisymm
    ((numLevels_le_iff P T 1).mpr fun x ↦ by fin_cases x <;> simp [hlvl0, hlvl1])
    (hlvl1 ▸ levelIndex_le_numLevels P T 1)
  have hval0 : reachVal P T w 0 = 1 := by
    simpa [w] using affineBellmanVal_of_mem hReach w 0 (Set.mem_singleton (0 : Fin 2))
  have hval1 : reachVal P T w 1 = 1 := by
    have := affineBellmanVal_of_notMem hReach w 0 (s := 1) (by simp [T])
    simpa [expectStep_of_eq_pure hP1, hval0] using this
  exact ⟨P, T, w, hAbs, hReach, hnum, by simp [hval1, w],
    gt_iff_affineBellman_insert_gt hReach w 0 1 0⟩

end PrivateWitnesses

end PaperLib.ProbabilityTheory
