module

public import PaperLib.Probability.Control.BellmanDuality

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stochastic Shortest Path MDPs: Resolvent, Value Functions, and Bellman Equations

Finite-state Stochastic Shortest Path (SSP) MDPs with absorbing zero-cost target `t : S`,
developed over action-indexed kernels `P : S → A → S → ℝ`, available action sets
`avail : S → Finset A`, stationary randomized and deterministic policies `π : S → A → ℝ`,
non-terminal substochastic transition matrices, Neumann resolvents, uniform contraction bounds,
value functions, Bellman evaluation equations, and subharmonic/superharmonic comparison
principles.

## Main declarations

* `ProbabilityTheory.IsSSPTransitionKernel`, `ProbabilityTheory.IsSSPPolicy`,
  `ProbabilityTheory.detSSPPolicy`, `ProbabilityTheory.isSSPPolicy_detSSPPolicy`,
  `ProbabilityTheory.sspTransitionMatrix`,
  `ProbabilityTheory.isStochasticMatrix_sspTransitionMatrix`,
  `ProbabilityTheory.sspNonTerminalMatrix`, `ProbabilityTheory.pow_sspTransitionMatrix_sub`,
  `ProbabilityTheory.sspImproperProb`, `ProbabilityTheory.IsProperSSPPolicy`: SSP kernels,
  feasible policies, absorbing chains, non-terminal submatrices, and properness.
* `ProbabilityTheory.sum_pow_sspNonTerminalMatrix_le_rpow`, `ProbabilityTheory.sspResolvent`,
  `ProbabilityTheory.summable_pow_sspNonTerminalMatrix`,
  `ProbabilityTheory.one_sub_mul_sspResolvent`,
  `ProbabilityTheory.sspResolvent_mul_one_sub`,
  `ProbabilityTheory.isUnit_one_sub_sspNonTerminalMatrix`,
  `ProbabilityTheory.inv_one_sub_sspNonTerminalMatrix_eq`,
  `ProbabilityTheory.continuousOn_sspImproperProb`,
  `ProbabilityTheory.exists_lt_one_sspImproperProb_le_of_isCompact`,
  `ProbabilityTheory.exists_lt_one_sspImproperProb_le_of_all_proper`: geometric decay, Neumann
  resolvent, and uniform contraction bounds.
* `ProbabilityTheory.sspExpectedStageCost`, `ProbabilityTheory.sspPolicyStageCost`,
  `ProbabilityTheory.sspPolicyValue`, `ProbabilityTheory.sspPolicyQValue`,
  `ProbabilityTheory.sspPolicyValue_eq_sum_sspPolicyQValue`,
  `ProbabilityTheory.sspPolicyValue_bellman_eq`, `ProbabilityTheory.sspPolicyQValue_bellman_eq`,
  `ProbabilityTheory.sspPolicyValue_le_of_subharmonic`,
  `ProbabilityTheory.sspPolicyValue_le_of_superharmonic`: value functions, Bellman equations, and
  subharmonic/superharmonic comparison principles.
-/

@[expose] public section

open Finset Matrix Topology
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Finite SSP Kernels, Stationary Policies, and Non-Terminal Submatrices -/

section SSPDefinitions

variable {S A : Type*}

/-- A transition family `P : S → A → S → ℝ` on a finite state space `S` is a Stochastic Shortest
Path (SSP) transition kernel with target state `t : S` and available action sets `avail` if every
non-terminal state `s ≠ t` has at least one available action and `P s a` is a probability
distribution over `S` for each `a ∈ avail s`. -/
def IsSSPTransitionKernel [Fintype S] (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) :
    Prop :=
  ∀ s ≠ t, (avail s).Nonempty ∧ ∀ a ∈ avail s, (∀ s', 0 ≤ P s a s') ∧ ∑ s', P s a s' = 1

/-- Definitional unfolding of `ProbabilityTheory.IsSSPTransitionKernel`. -/
lemma isSSPTransitionKernel_def [Fintype S] (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) :
    IsSSPTransitionKernel P avail t =
      (∀ s ≠ t, (avail s).Nonempty ∧ ∀ a ∈ avail s, (∀ s', 0 ≤ P s a s') ∧ ∑ s', P s a s' = 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSSPTransitionKernel`. -/
@[simp, grind =]
lemma isSSPTransitionKernel_iff [Fintype S] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} :
    IsSSPTransitionKernel P avail t ↔
      ∀ s ≠ t, (avail s).Nonempty ∧ ∀ a ∈ avail s, (∀ s', 0 ≤ P s a s') ∧ ∑ s', P s a s' = 1 :=
  Iff.rfl

/-- At any non-terminal state `s ≠ t`, an SSP transition kernel has nonempty available actions. -/
lemma IsSSPTransitionKernel.avail_nonempty [Fintype S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} (hP : IsSSPTransitionKernel P avail t) {s : S} (hs : s ≠ t) :
    (avail s).Nonempty :=
  (hP s hs).1

/-- Transition probabilities `P s a s'` are nonnegative for `s ≠ t` and `a ∈ avail s`. -/
lemma IsSSPTransitionKernel.nonneg [Fintype S] {P : S → A → S → ℝ} {avail : S → Finset A}
    {t : S} (hP : IsSSPTransitionKernel P avail t) {s : S} (hs : s ≠ t) {a : A}
    (ha : a ∈ avail s) (s' : S) : 0 ≤ P s a s' :=
  ((hP s hs).2 a ha).1 s'

/-- Transition probabilities `P s a` sum to `1` for `s ≠ t` and `a ∈ avail s`. -/
lemma IsSSPTransitionKernel.sum_eq_one [Fintype S] {P : S → A → S → ℝ} {avail : S → Finset A}
    {t : S} (hP : IsSSPTransitionKernel P avail t) {s : S} (hs : s ≠ t) {a : A}
    (ha : a ∈ avail s) : ∑ s', P s a s' = 1 :=
  ((hP s hs).2 a ha).2

/-- Every `IsMDPTransitionKernel` with nonempty available action sets at non-terminal states defines
an `IsSSPTransitionKernel`. -/
theorem isSSPTransitionKernel_of_isMDPTransitionKernel [Fintype S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {avail : S → Finset A} {t : S}
    (hav : ∀ s ≠ t, (avail s).Nonempty) : IsSSPTransitionKernel P avail t :=
  fun s hs ↦ ⟨hav s hs, fun a _ ↦ ⟨hP.nonneg s a, hP.sum_eq_one s a⟩⟩

/-- A stationary randomized policy `π : S → A → ℝ` is a feasible SSP policy for `(avail, t)` if at
every non-terminal state `s ≠ t`, `π s` is nonnegative, vanishes outside `avail s`, and sums to `1`
over `avail s`. -/
def IsSSPPolicy (avail : S → Finset A) (t : S) (π : S → A → ℝ) : Prop :=
  ∀ s ≠ t, (∀ a ∈ avail s, 0 ≤ π s a) ∧ (∀ a ∉ avail s, π s a = 0) ∧ ∑ a ∈ avail s, π s a = 1

/-- Definitional unfolding of `ProbabilityTheory.IsSSPPolicy`. -/
lemma isSSPPolicy_def (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    IsSSPPolicy avail t π =
      (∀ s ≠ t,
        (∀ a ∈ avail s, 0 ≤ π s a) ∧ (∀ a ∉ avail s, π s a = 0) ∧ ∑ a ∈ avail s, π s a = 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSSPPolicy`. -/
@[simp, grind =]
lemma isSSPPolicy_iff {avail : S → Finset A} {t : S} {π : S → A → ℝ} :
    IsSSPPolicy avail t π ↔
      ∀ s ≠ t,
        (∀ a ∈ avail s, 0 ≤ π s a) ∧ (∀ a ∉ avail s, π s a = 0) ∧ ∑ a ∈ avail s, π s a = 1 :=
  Iff.rfl

/-- Action weights `π s a` of an SSP policy are nonnegative on `avail s` for `s ≠ t`. -/
lemma IsSSPPolicy.nonneg {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hπ : IsSSPPolicy avail t π) {s : S} (hs : s ≠ t) {a : A} (ha : a ∈ avail s) :
    0 ≤ π s a :=
  (hπ s hs).1 a ha

/-- Action weights `π s a` of an SSP policy vanish for `a ∉ avail s` when `s ≠ t`. -/
lemma IsSSPPolicy.eq_zero_of_notMem {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hπ : IsSSPPolicy avail t π) {s : S} (hs : s ≠ t) {a : A} (ha : a ∉ avail s) :
    π s a = 0 :=
  (hπ s hs).2.1 a ha

/-- Action weights `π s a` of an SSP policy are nonnegative for all `a : A` when `s ≠ t`. -/
lemma IsSSPPolicy.nonneg_all {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hπ : IsSSPPolicy avail t π) {s : S} (hs : s ≠ t) (a : A) : 0 ≤ π s a := by
  by_cases ha : a ∈ avail s
  · exact hπ.nonneg hs ha
  · rw [hπ.eq_zero_of_notMem hs ha]

/-- Action weights `π s a` of an SSP policy sum to `1` over `avail s` when `s ≠ t`. -/
lemma IsSSPPolicy.sum_eq_one {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hπ : IsSSPPolicy avail t π) {s : S} (hs : s ≠ t) : ∑ a ∈ avail s, π s a = 1 :=
  (hπ s hs).2.2

/-- On a finite action space `A`, action weights `π s a` sum to `1` over `univ` when `s ≠ t`. -/
lemma IsSSPPolicy.sum_univ_eq_one [Fintype A] {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hπ : IsSSPPolicy avail t π) {s : S} (hs : s ≠ t) : ∑ a : A, π s a = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (avail s)) fun a _ ha ↦
    hπ.eq_zero_of_notMem hs ha]
  exact hπ.sum_eq_one hs

/-- Stationary randomized policy matrix induced by a deterministic decision rule `d : S → A`. -/
noncomputable def detSSPPolicy [DecidableEq S] [DecidableEq A] (avail : S → Finset A)
    (t : S) (d : S → A) (s : S) (a : A) : ℝ :=
  if s ≠ t ∧ a ∈ avail s ∧ d s = a then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.detSSPPolicy`. -/
lemma detSSPPolicy_def [DecidableEq S] [DecidableEq A] (avail : S → Finset A)
    (t : S) (d : S → A) :
    detSSPPolicy avail t d = fun s a ↦ if s ≠ t ∧ a ∈ avail s ∧ d s = a then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.detSSPPolicy`. -/
@[simp, grind =]
lemma detSSPPolicy_apply [DecidableEq S] [DecidableEq A] (avail : S → Finset A)
    (t : S) (d : S → A) (s : S) (a : A) :
    detSSPPolicy avail t d s a = if s ≠ t ∧ a ∈ avail s ∧ d s = a then 1 else 0 :=
  rfl

/-- Every feasible deterministic decision rule `d` induces a valid `IsSSPPolicy`. -/
theorem isSSPPolicy_detSSPPolicy [DecidableEq S] [DecidableEq A] {avail : S → Finset A}
    {t : S} {d : S → A} (hd : ∀ s ≠ t, d s ∈ avail s) :
    IsSSPPolicy avail t (detSSPPolicy avail t d) := by
  intro s hs
  refine ⟨fun a _ ↦ by rw [detSSPPolicy_apply]; split_ifs <;> positivity,
    fun a ha ↦ by rw [detSSPPolicy_apply]; simp [ha], ?_⟩
  rw [Finset.sum_eq_single (d s) (fun a _ had ↦ by rw [detSSPPolicy_apply]; simp [had.symm])
    (fun hnot ↦ False.elim (hnot (hd s hs)))]
  rw [detSSPPolicy_apply]
  simp [hs, hd s hs]

/-- Absorbing Markov transition matrix on `S` induced by `(P, avail, t, π)`. -/
noncomputable def sspTransitionMatrix [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦
    if s = t then (if s' = t then 1 else 0) else ∑ a ∈ avail s, π s a * P s a s'

/-- Definitional unfolding of `ProbabilityTheory.sspTransitionMatrix`. -/
lemma sspTransitionMatrix_def [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) :
    sspTransitionMatrix P avail t π = Matrix.of fun s s' ↦
      if s = t then (if s' = t then 1 else 0) else ∑ a ∈ avail s, π s a * P s a s' :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspTransitionMatrix`. -/
@[simp, grind =]
lemma sspTransitionMatrix_apply [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) (s s' : S) :
    sspTransitionMatrix P avail t π s s' =
      if s = t then (if s' = t then 1 else 0) else ∑ a ∈ avail s, π s a * P s a s' :=
  rfl

/-- Target-row evaluation of `ProbabilityTheory.sspTransitionMatrix`. -/
lemma sspTransitionMatrix_target [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) (s' : S) :
    sspTransitionMatrix P avail t π t s' = if s' = t then 1 else 0 := by
  simp [sspTransitionMatrix_apply]

/-- Non-terminal row evaluation of `ProbabilityTheory.sspTransitionMatrix`. -/
lemma sspTransitionMatrix_of_ne [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) {s : S} (hs : s ≠ t) (s' : S) :
    sspTransitionMatrix P avail t π s s' = ∑ a ∈ avail s, π s a * P s a s' := by
  simp [sspTransitionMatrix_apply, hs]

/-- `sspTransitionMatrix P avail t π` is row-stochastic on `S`. -/
theorem isStochasticMatrix_sspTransitionMatrix [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π) :
    IsStochasticMatrix (sspTransitionMatrix P avail t π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · by_cases hs : s = t
    · subst hs; simp only [sspTransitionMatrix_target]; split_ifs <;> positivity
    · rw [sspTransitionMatrix_of_ne P avail t π hs]
      exact Finset.sum_nonneg fun a ha ↦ mul_nonneg (hπ.nonneg hs ha) (hP.nonneg hs ha s')
  · by_cases hs : s = t
    · subst hs; simp
    · simp_rw [sspTransitionMatrix_of_ne P avail t π hs]
      rw [Finset.sum_comm]
      calc ∑ a ∈ avail s, ∑ s', π s a * P s a s'
          = ∑ a ∈ avail s, π s a * ∑ s', P s a s' :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ a ∈ avail s, π s a * 1 :=
            Finset.sum_congr rfl fun a ha ↦ by rw [hP.sum_eq_one hs ha]
        _ = 1 := by simp [hπ.sum_eq_one hs]

/-- Non-terminal substochastic transition submatrix `Q_π` on `{s : S // s ≠ t}`. -/
noncomputable def sspNonTerminalMatrix (P : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    (π : S → A → ℝ) : Matrix {s : S // s ≠ t} {s : S // s ≠ t} ℝ :=
  Matrix.of fun u v ↦ ∑ a ∈ avail u.1, π u.1 a * P u.1 a v.1

/-- Definitional unfolding of `ProbabilityTheory.sspNonTerminalMatrix`. -/
lemma sspNonTerminalMatrix_def (P : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    (π : S → A → ℝ) :
    sspNonTerminalMatrix P avail t π =
      Matrix.of fun u v ↦ ∑ a ∈ avail u.1, π u.1 a * P u.1 a v.1 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspNonTerminalMatrix`. -/
@[simp, grind =]
lemma sspNonTerminalMatrix_apply (P : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    (π : S → A → ℝ) (u v : {s : S // s ≠ t}) :
    sspNonTerminalMatrix P avail t π u v = ∑ a ∈ avail u.1, π u.1 a * P u.1 a v.1 :=
  rfl

private lemma sum_eq_add_sum_subtype_ne {S : Type*} [Fintype S] [DecidableEq S]
    {M : Type*} [AddCommMonoid M] (t : S) (f : S → M) :
    ∑ s : S, f s = f t + ∑ u : {s : S // s ≠ t}, f u.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t)]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.univ.erase t)]
  refine Finset.sum_bij (fun u _ ↦ (⟨u.1, (Finset.mem_erase.mp u.2).1⟩ : {s : S // s ≠ t}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {s : S // s ≠ t} → S) h))
    (fun u _ ↦ ⟨⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Restriction of `(sspTransitionMatrix P avail t π)^k` to `{s : S // s ≠ t}` equals
`(sspNonTerminalMatrix P avail t π)^k`. -/
theorem pow_sspTransitionMatrix_sub [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ)
    (k : ℕ) (u v : {s : S // s ≠ t}) :
    (sspTransitionMatrix P avail t π ^ k) u.1 v.1 =
      (sspNonTerminalMatrix P avail t π ^ k) u v := by
  induction k generalizing u v with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, sum_eq_add_sum_subtype_ne t]
    simp only [sspTransitionMatrix_target, v.2, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih u w, sspTransitionMatrix_of_ne P avail t π w.2 v.1]
    rfl

/-- Worst-case probability of remaining in non-terminal states after `p = |{s // s ≠ t}|` steps
under stationary policy `π` (`0` when `{s // s ≠ t}` is empty). -/
noncomputable def sspImproperProb [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) : ℝ :=
  let p := Fintype.card {s : S // s ≠ t}
  if h : (Finset.univ : Finset {s : S // s ≠ t}).Nonempty then
    Finset.univ.sup' h (fun u ↦ ∑ v, (sspNonTerminalMatrix P avail t π ^ p) u v)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.sspImproperProb`. -/
lemma sspImproperProb_def [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    sspImproperProb P avail t π =
      let p := Fintype.card {s : S // s ≠ t}
      if h : (Finset.univ : Finset {s : S // s ≠ t}).Nonempty then
        Finset.univ.sup' h (fun u ↦ ∑ v, (sspNonTerminalMatrix P avail t π ^ p) u v)
      else 0 :=
  rfl

/-- Every `p`-step non-terminal row sum is bounded above by `sspImproperProb`. -/
lemma sum_pow_card_le_sspImproperProb [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) (u : {s : S // s ≠ t}) :
    ∑ v, (sspNonTerminalMatrix P avail t π ^ Fintype.card {s : S // s ≠ t}) u v ≤
      sspImproperProb P avail t π := by
  rw [sspImproperProb_def]
  have hne : (Finset.univ : Finset {s : S // s ≠ t}).Nonempty := ⟨u, Finset.mem_univ u⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun w ↦ ∑ v, (sspNonTerminalMatrix P avail t π ^ _) w v) (Finset.mem_univ u)

/-- A stationary policy `π` is a **proper SSP policy** for `(P, avail, t)` if
`IsSSPPolicy avail t π` and `sspImproperProb P avail t π < 1`. -/
def IsProperSSPPolicy [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) : Prop :=
  IsSSPPolicy avail t π ∧ sspImproperProb P avail t π < 1

/-- Definitional unfolding of `ProbabilityTheory.IsProperSSPPolicy`. -/
lemma isProperSSPPolicy_def [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    IsProperSSPPolicy P avail t π = (IsSSPPolicy avail t π ∧ sspImproperProb P avail t π < 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsProperSSPPolicy`. -/
@[simp, grind =]
lemma isProperSSPPolicy_iff [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} :
    IsProperSSPPolicy P avail t π ↔ IsSSPPolicy avail t π ∧ sspImproperProb P avail t π < 1 :=
  Iff.rfl

/-- A proper SSP policy is in particular an `IsSSPPolicy`. -/
lemma IsProperSSPPolicy.isSSPPolicy [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hπ : IsProperSSPPolicy P avail t π) :
    IsSSPPolicy avail t π :=
  hπ.1

/-- For a proper SSP policy, `sspImproperProb P avail t π < 1`. -/
lemma IsProperSSPPolicy.sspImproperProb_lt_one [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hπ : IsProperSSPPolicy P avail t π) :
    sspImproperProb P avail t π < 1 :=
  hπ.2

end SSPDefinitions

/-! ### 2. Geometric Decay, Neumann Resolvent, and Compactness -/

section ResolventAndContinuity

variable {S A : Type*}

private lemma pow_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) (k : ℕ) (u v : ι) : 0 ≤ (Q ^ k) u v := by
  induction k generalizing u v with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (hQ w v)

private lemma sum_pow_add_le_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) (m n : ℕ) {B : ℝ} (hB : ∀ w, ∑ v, (Q ^ n) w v ≤ B) (u : ι) :
    ∑ v, (Q ^ (m + n)) u v ≤ (∑ w, (Q ^ m) u w) * B := by
  rw [pow_add]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hB w) (pow_entry_nonneg hQ m u w)

private lemma sum_pow_le_one_of_sum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : ∀ u v, 0 ≤ Q u v) (hrow : ∀ u, ∑ v, Q u v ≤ 1)
    (k : ℕ) (u : ι) : ∑ v, (Q ^ k) u v ≤ 1 := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    calc ∑ v, (Q ^ (k + 1)) u v
        ≤ (∑ w, (Q ^ k) u w) * 1 := sum_pow_add_le_mul hQ k 1 (fun w ↦ by simpa using hrow w) u
      _ ≤ 1 := by rw [mul_one]; exact ih

private lemma sum_range_mul_div_eq {p N : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N * p), f (k / p) = p * ∑ q ∈ Finset.range N, f q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hcongr : ∀ r ∈ Finset.range p, f ((N * p + r) / p) = f N := fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_range_geom_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (N : ℕ) :
    ∑ q ∈ Finset.range N, ρ ^ q ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hid : (1 - ρ) * ∑ q ∈ Finset.range N, ρ ^ q = 1 - ρ ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hmul : (1 - ρ) * ∑ q ∈ Finset.range N, ρ ^ q ≤ 1 := by
    rw [hid]; linarith [pow_nonneg hρ₀ N]
  rw [← one_div, le_div_iff₀' h1ρ]
  exact hmul

private lemma le_mul_div_add_one {p : ℕ} (hp : 0 < p) (n : ℕ) : n ≤ (n / p + 1) * p := by
  calc n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    _ = (n / p) * p + n % p := by rw [mul_comm]
    _ ≤ (n / p) * p + p := Nat.add_le_add_left (Nat.mod_lt n hp).le _
    _ = (n / p + 1) * p := by ring

private lemma summable_pow_div {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ ρ ^ (k / p)) := by
  refine summable_of_sum_range_le (c := (p : ℝ) * (1 - ρ)⁻¹)
    (fun _ ↦ pow_nonneg hρ₀ _) fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, ρ ^ (k / p)
      ≤ ∑ k ∈ Finset.range ((n / p + 1) * p), ρ ^ (k / p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_mul_div_add_one hp n))
          fun _ _ _ ↦ pow_nonneg hρ₀ _
    _ = p * ∑ q ∈ Finset.range (n / p + 1), ρ ^ q := sum_range_mul_div_eq _
    _ ≤ p * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_range_geom_le hρ₀ hρ₁ _) (Nat.cast_nonneg p)

private lemma tsum_succ_mul_pow_div_le {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p)) ∧
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤ (p : ℝ) ^ 2 / (1 - ρ) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hgeom_sum : ∀ N : ℕ,
      ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q ≤ ((1 - ρ) ^ 2)⁻¹ := fun N ↦ by
    have hid : (1 - ρ) * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q =
        ∑ q ∈ Finset.range N, ρ ^ q - (N : ℝ) * ρ ^ N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring
    have hmul : (1 - ρ) * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q ≤ (1 - ρ)⁻¹ := by
      rw [hid]
      linarith [sum_range_geom_le hρ₀ hρ₁ N, mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hρ₀ N)]
    calc ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q
        = (1 - ρ)⁻¹ * ((1 - ρ) * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1ρ.ne', one_mul]
      _ ≤ (1 - ρ)⁻¹ * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ρ.le)
      _ = ((1 - ρ) ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hblock : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N * p), ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤
        (p : ℝ) ^ 2 * ∑ q ∈ Finset.range N, ((q + 1 : ℕ) : ℝ) * ρ ^ q := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ?_
      have hle : ∀ r ∈ Finset.range p,
          (((N * p + r : ℕ) + 1 : ℕ) : ℝ) * ρ ^ ((N * p + r) / p) ≤
            ((N + 1 : ℕ) : ℝ) * (p : ℝ) * ρ ^ N := fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [add_comm (N * p) r, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ₀ N)
        exact_mod_cast (show r + N * p + 1 ≤ (N + 1) * p by nlinarith)
      calc ∑ r ∈ Finset.range p, (((N * p + r : ℕ) + 1 : ℕ) : ℝ) * ρ ^ ((N * p + r) / p)
          ≤ ∑ _r ∈ Finset.range p, ((N + 1 : ℕ) : ℝ) * (p : ℝ) * ρ ^ N := Finset.sum_le_sum hle
        _ = (p : ℝ) ^ 2 * (((N + 1 : ℕ) : ℝ) * ρ ^ N) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ →
      ∑ k ∈ s₁, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤
        ∑ k ∈ s₂, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) := fun s₁ s₂ hs ↦
    Finset.sum_le_sum_of_subset_of_nonneg hs
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ₀ _)
  have hbound : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) ≤ (p : ℝ) ^ 2 / (1 - ρ) ^ 2 := by
    intro n
    calc ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p)
        ≤ ∑ k ∈ Finset.range ((n / p + 1) * p), ((k + 1 : ℕ) : ℝ) * ρ ^ (k / p) :=
          hsub _ _ (Finset.range_mono (le_mul_div_add_one hp n))
      _ ≤ (p : ℝ) ^ 2 * ∑ q ∈ Finset.range (n / p + 1), ((q + 1 : ℕ) : ℝ) * ρ ^ q := hblock _
      _ ≤ (p : ℝ) ^ 2 * ((1 - ρ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (hgeom_sum _) (sq_nonneg (p : ℝ))
      _ = (p : ℝ) ^ 2 / (1 - ρ) ^ 2 := by rw [div_eq_mul_inv]
  have hsum := summable_of_sum_range_le (c := (p : ℝ) ^ 2 / (1 - ρ) ^ 2)
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ₀ _)) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbound⟩

/-- Every entry of `sspNonTerminalMatrix P avail t π` is nonnegative. -/
lemma sspNonTerminalMatrix_nonneg [Fintype S] {P : S → A → S → ℝ} {avail : S → Finset A}
    {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) (u v : {s : S // s ≠ t}) :
    0 ≤ sspNonTerminalMatrix P avail t π u v :=
  Finset.sum_nonneg fun _ ha ↦ mul_nonneg (hπ.nonneg u.2 ha) (hP.nonneg u.2 ha v.1)

/-- Every row sum of `sspNonTerminalMatrix P avail t π` is at most `1`. -/
lemma sum_sspNonTerminalMatrix_le_one [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) (u : {s : S // s ≠ t}) :
    ∑ v, sspNonTerminalMatrix P avail t π u v ≤ 1 := by
  simp_rw [sspNonTerminalMatrix_apply]
  rw [Finset.sum_comm]
  have hsub : ∀ a ∈ avail u.1, ∑ v : {s : S // s ≠ t}, P u.1 a v.1 ≤ 1 := fun a ha ↦ by
    have hsplit := sum_eq_add_sum_subtype_ne t (P u.1 a)
    linarith [hP.nonneg u.2 ha t, hP.sum_eq_one u.2 ha]
  calc ∑ a ∈ avail u.1, ∑ v : {s : S // s ≠ t}, π u.1 a * P u.1 a v.1
      = ∑ a ∈ avail u.1, π u.1 a * ∑ v : {s : S // s ≠ t}, P u.1 a v.1 :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ avail u.1, π u.1 a * 1 :=
        Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hsub a ha) (hπ.nonneg u.2 ha)
    _ = 1 := by simp [hπ.sum_eq_one u.2]

/-- Every entry of `(sspNonTerminalMatrix P avail t π) ^ k` is nonnegative. -/
lemma pow_sspNonTerminalMatrix_nonneg [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) (k : ℕ) (u v : {s : S // s ≠ t}) :
    0 ≤ (sspNonTerminalMatrix P avail t π ^ k) u v :=
  pow_entry_nonneg (sspNonTerminalMatrix_nonneg hP hπ) k u v

/-- Every row sum of `(sspNonTerminalMatrix P avail t π) ^ k` is at most `1`. -/
lemma sum_pow_sspNonTerminalMatrix_le_one [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) (k : ℕ) (u : {s : S // s ≠ t}) :
    ∑ v, (sspNonTerminalMatrix P avail t π ^ k) u v ≤ 1 :=
  sum_pow_le_one_of_sum_le_one (sspNonTerminalMatrix_nonneg hP hπ)
    (sum_sspNonTerminalMatrix_le_one hP hπ) k u

/-- Geometric decay of `k`-step non-terminal row sums at rate `ρ ^ (k / p)`. -/
theorem sum_pow_sspNonTerminalMatrix_le_rpow [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ)
    (u : {s : S // s ≠ t}) (k : ℕ) :
    ∑ v, (sspNonTerminalMatrix P avail t π ^ k) u v ≤
      ρ ^ (k / Fintype.card {s : S // s ≠ t}) := by
  set Q := sspNonTerminalMatrix P avail t π
  set p := Fintype.card {s : S // s ≠ t}
  have hQ : ∀ x y, 0 ≤ Q x y := sspNonTerminalMatrix_nonneg hP hπ
  have hp_bound : ∀ w, ∑ v, (Q ^ p) w v ≤ ρ := fun w ↦
    (sum_pow_card_le_sspImproperProb P avail t π w).trans hρ
  have hq : ∀ q : ℕ, ∀ w, ∑ v, (Q ^ (q * p)) w v ≤ ρ ^ q := fun q ↦ by
    induction q with
    | zero => intro w; simp [Matrix.one_apply]
    | succ q ih =>
      intro w
      rw [Nat.succ_mul, pow_succ]
      calc ∑ v, (Q ^ (q * p + p)) w v
          ≤ (∑ z, (Q ^ (q * p)) w z) * ρ := sum_pow_add_le_mul hQ (q * p) p hp_bound w
        _ ≤ ρ ^ q * ρ :=
            mul_le_mul_of_nonneg_right (ih w)
              ((Finset.sum_nonneg fun v _ ↦ pow_entry_nonneg hQ p w v).trans (hp_bound w))
  have hk : k = (k / p) * p + k % p := by
    nth_rw 1 [← Nat.div_add_mod k p, mul_comm p (k / p)]
  nth_rw 1 [hk]
  calc ∑ v, (Q ^ ((k / p) * p + k % p)) u v
      ≤ (∑ w, (Q ^ ((k / p) * p)) u w) * 1 :=
        sum_pow_add_le_mul hQ ((k / p) * p) (k % p)
          (fun w ↦ sum_pow_sspNonTerminalMatrix_le_one hP hπ (k % p) w) u
    _ ≤ ρ ^ (k / p) := by rw [mul_one]; exact hq (k / p) u

/-- Entrywise geometric decay `(sspNonTerminalMatrix P avail t π ^ k) u v ≤ ρ ^ (k / p)`. -/
lemma pow_sspNonTerminalMatrix_le_rpow [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsSSPPolicy avail t π)
    {ρ : ℝ} (hρ : sspImproperProb P avail t π ≤ ρ)
    (u v : {s : S // s ≠ t}) (k : ℕ) :
    (sspNonTerminalMatrix P avail t π ^ k) u v ≤
      ρ ^ (k / Fintype.card {s : S // s ≠ t}) :=
  (Finset.single_le_sum (fun w _ ↦ pow_sspNonTerminalMatrix_nonneg hP hπ k u w)
    (Finset.mem_univ v)).trans (sum_pow_sspNonTerminalMatrix_le_rpow hP hπ hρ u k)

/-- Neumann resolvent matrix `R_π = ∑' k : ℕ, Q_π ^ k` on `{s : S // s ≠ t}`. -/
noncomputable def sspResolvent [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    Matrix {s : S // s ≠ t} {s : S // s ≠ t} ℝ :=
  Matrix.of fun u v ↦ ∑' k : ℕ, (sspNonTerminalMatrix P avail t π ^ k) u v

/-- Definitional unfolding of `ProbabilityTheory.sspResolvent`. -/
lemma sspResolvent_def [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) :
    sspResolvent P avail t π =
      Matrix.of fun u v ↦ ∑' k : ℕ, (sspNonTerminalMatrix P avail t π ^ k) u v :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspResolvent`. -/
@[simp, grind =]
lemma sspResolvent_apply [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (avail : S → Finset A)
    (t : S) (π : S → A → ℝ) (u v : {s : S // s ≠ t}) :
    sspResolvent P avail t π u v = ∑' k : ℕ, (sspNonTerminalMatrix P avail t π ^ k) u v :=
  rfl

/-- For a proper SSP policy, `k ↦ (sspNonTerminalMatrix P avail t π ^ k) u v` is summable. -/
theorem summable_pow_sspNonTerminalMatrix [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    (u v : {s : S // s ≠ t}) :
    Summable (fun k : ℕ ↦ (sspNonTerminalMatrix P avail t π ^ k) u v) := by
  have hp : 0 < Fintype.card {s : S // s ≠ t} := Fintype.card_pos_iff.mpr ⟨u⟩
  have hρ₀ : 0 ≤ sspImproperProb P avail t π :=
    (Finset.sum_nonneg fun w _ ↦ pow_sspNonTerminalMatrix_nonneg hP hπ.isSSPPolicy _ u w).trans
      (sum_pow_card_le_sspImproperProb P avail t π u)
  exact Summable.of_nonneg_of_le
    (fun k ↦ pow_sspNonTerminalMatrix_nonneg hP hπ.isSSPPolicy k u v)
    (pow_sspNonTerminalMatrix_le_rpow hP hπ.isSSPPolicy le_rfl u v)
    (summable_pow_div hp hρ₀ hπ.sspImproperProb_lt_one)

/-- Every entry of `sspResolvent P avail t π` is nonnegative. -/
lemma sspResolvent_nonneg [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) (u v : {s : S // s ≠ t}) :
    0 ≤ sspResolvent P avail t π u v :=
  tsum_nonneg fun k ↦ pow_sspNonTerminalMatrix_nonneg hP hπ k u v

/-- Every diagonal entry of `sspResolvent P avail t π` is at least `1` for a proper SSP policy. -/
lemma one_le_sspResolvent_diag [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t π) (u : {s : S // s ≠ t}) :
    1 ≤ sspResolvent P avail t π u u := by
  rw [sspResolvent_apply]
  calc (1 : ℝ) = (sspNonTerminalMatrix P avail t π ^ 0) u u := by simp
    _ ≤ ∑' k : ℕ, (sspNonTerminalMatrix P avail t π ^ k) u u :=
        (summable_pow_sspNonTerminalMatrix hP hπ u u).le_tsum 0
          fun k _ ↦ pow_sspNonTerminalMatrix_nonneg hP hπ.isSSPPolicy k u u

private lemma sum_tsum_pow_eq_tsum_pow_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hsum : ∀ u v, Summable (fun k : ℕ ↦ (Q ^ k) u v)) (u v : ι) :
    (∑ w, Q u w * ∑' k : ℕ, (Q ^ k) w v) = (∑' k : ℕ, (Q ^ k) u v) - (1 : Matrix ι ι ℝ) u v ∧
    (∑ w, (∑' k : ℕ, (Q ^ k) u w) * Q w v) = (∑' k : ℕ, (Q ^ k) u v) - (1 : Matrix ι ι ℝ) u v := by
  have h1 : (∑ w, Q u w * ∑' k : ℕ, (Q ^ k) w v) = ∑' k : ℕ, (Q ^ (k + 1)) u v := by
    have hterm : ∀ w, Q u w * (∑' k : ℕ, (Q ^ k) w v) = ∑' k : ℕ, Q u w * (Q ^ k) w v :=
      fun w ↦ (Summable.tsum_mul_left (a := Q u w) (hsum w v)).symm
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w,
      ← Summable.tsum_finsetSum fun w _ ↦ (hsum w v).mul_left (Q u w)]
    exact tsum_congr fun k ↦ by rw [pow_succ', Matrix.mul_apply]
  have h2 : (∑ w, (∑' k : ℕ, (Q ^ k) u w) * Q w v) = ∑' k : ℕ, (Q ^ (k + 1)) u v := by
    have hterm : ∀ w, (∑' k : ℕ, (Q ^ k) u w) * Q w v = ∑' k : ℕ, (Q ^ k) u w * Q w v :=
      fun w ↦ (Summable.tsum_mul_right (a := Q w v) (hsum u w)).symm
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w,
      ← Summable.tsum_finsetSum fun w _ ↦ (hsum u w).mul_right (Q w v)]
    exact tsum_congr fun k ↦ by rw [pow_succ, Matrix.mul_apply]
  have h0 : (∑' k : ℕ, (Q ^ k) u v) = (1 : Matrix ι ι ℝ) u v + ∑' k : ℕ, (Q ^ (k + 1)) u v := by
    rw [(hsum u v).tsum_eq_zero_add, pow_zero]
  rw [h1, h2, h0, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

/-- Left Neumann resolvent identity `(1 - sspNonTerminalMatrix P avail t π) * sspResolvent = 1`. -/
theorem one_sub_mul_sspResolvent [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t π) :
    (1 - sspNonTerminalMatrix P avail t π) * sspResolvent P avail t π = 1 := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sspResolvent_apply]
  rw [(sum_tsum_pow_eq_tsum_pow_succ _ (summable_pow_sspNonTerminalMatrix hP hπ) u v).1,
    sub_sub_cancel, Matrix.one_apply]

/-- Right Neumann resolvent identity `sspResolvent * (1 - sspNonTerminalMatrix P avail t π) = 1`. -/
theorem sspResolvent_mul_one_sub [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t π) :
    sspResolvent P avail t π * (1 - sspNonTerminalMatrix P avail t π) = 1 := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sspResolvent_apply]
  rw [(sum_tsum_pow_eq_tsum_pow_succ _ (summable_pow_sspNonTerminalMatrix hP hπ) u v).2,
    sub_sub_cancel, Matrix.one_apply]

/-- For a proper SSP policy, `1 - sspNonTerminalMatrix P avail t π` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_sspNonTerminalMatrix [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t π) :
    IsUnit (1 - sspNonTerminalMatrix P avail t π) :=
  ⟨⟨1 - sspNonTerminalMatrix P avail t π, sspResolvent P avail t π,
    one_sub_mul_sspResolvent hP hπ, sspResolvent_mul_one_sub hP hπ⟩, rfl⟩

/-- Exact matrix inverse identity `(1 - sspNonTerminalMatrix P avail t π)⁻¹ = sspResolvent`. -/
theorem inv_one_sub_sspNonTerminalMatrix_eq [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t π) :
    (1 - sspNonTerminalMatrix P avail t π)⁻¹ = sspResolvent P avail t π :=
  Matrix.inv_eq_right_inv (one_sub_mul_sspResolvent hP hπ)

private lemma continuousOn_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) {C : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) C) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matrix_pow {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ} {C : Set X}
    (hM : ∀ u v, ContinuousOn (fun θ ↦ M θ u v) C) (k : ℕ) (u v : ι) :
    ContinuousOn (fun θ ↦ (M θ ^ k) u v) C := by
  induction k generalizing u v with
  | zero => simp [continuousOn_const]
  | succ k ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    exact continuousOn_sum Finset.univ _ fun w _ ↦ (ih u w).mul (hM w v)

private lemma continuousOn_finset_sup' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) {C : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) C) :
    ContinuousOn (fun x ↦ s.sup' hs (fun i ↦ f i x)) C := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hcongr : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
          fun x ↦ f a x ⊔ s.sup' hs' (fun i ↦ f i x) := by
        ext x; exact Finset.sup'_insert hs' _
      rw [hcongr]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `sspImproperProb P avail t (φ θ)` on `C` when `θ ↦ φ θ s a` is continuous on `C`
for every `s ≠ t` and `a ∈ avail s`. -/
theorem continuousOn_sspImproperProb {X : Type*} [TopologicalSpace X] [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) {φ : X → S → A → ℝ} {C : Set X}
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, ContinuousOn (fun θ ↦ φ θ s a) C) :
    ContinuousOn (fun θ ↦ sspImproperProb P avail t (φ θ)) C := by
  by_cases hne : (Finset.univ : Finset {s : S // s ≠ t}).Nonempty
  · have hcongr : (fun θ ↦ sspImproperProb P avail t (φ θ)) = fun θ ↦
        Finset.univ.sup' hne (fun u ↦ ∑ v,
          (sspNonTerminalMatrix P avail t (φ θ) ^ Fintype.card {s : S // s ≠ t}) u v) := by
      ext θ; rw [sspImproperProb_def, dite_eq_left hne]
    rw [hcongr]
    have hQ : ∀ u v : {s : S // s ≠ t},
        ContinuousOn (fun θ ↦ sspNonTerminalMatrix P avail t (φ θ) u v) C := fun u v ↦
      continuousOn_sum (avail u.1) _ fun a ha ↦ (hφ u.1 u.2 a ha).mul continuousOn_const
    exact continuousOn_finset_sup' Finset.univ hne _ fun u _ ↦
      continuousOn_sum Finset.univ _ fun v _ ↦ continuousOn_matrix_pow hQ _ u v
  · have hcongr : (fun θ ↦ sspImproperProb P avail t (φ θ)) = fun _ ↦ 0 := by
      ext θ; rw [sspImproperProb_def, dite_eq_right hne]
    rw [hcongr]
    exact continuousOn_const

/-- On any nonempty compact set `C` where every `φ θ` is proper and continuous on `C`, there exists
a uniform contraction bound `ρ < 1`. -/
theorem exists_lt_one_sspImproperProb_le_of_isCompact {X : Type*} [TopologicalSpace X]
    [Fintype S] [DecidableEq S] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    {φ : X → S → A → ℝ} {C : Set X} (hC : IsCompact C) (hCne : C.Nonempty)
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, ContinuousOn (fun θ ↦ φ θ s a) C)
    (hproper : ∀ θ ∈ C, IsProperSSPPolicy P avail t (φ θ)) :
    ∃ ρ < 1, ∀ θ ∈ C, sspImproperProb P avail t (φ θ) ≤ ρ := by
  obtain ⟨θ₀, hθ₀C, hmax⟩ := hC.exists_isMaxOn hCne (continuousOn_sspImproperProb P avail t hφ)
  exact ⟨sspImproperProb P avail t (φ θ₀), (hproper θ₀ hθ₀C).sspImproperProb_lt_one,
    fun θ hθ ↦ hmax hθ⟩

/-- If every feasible SSP policy is proper, then there exists a uniform sub-unit contraction bound
`ρ < 1` on `sspImproperProb P avail t π` across all feasible SSP policies `π`. -/
theorem exists_lt_one_sspImproperProb_le_of_all_proper [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    (hP : IsSSPTransitionKernel P avail t)
    (hproper : ∀ π : S → A → ℝ, IsSSPPolicy avail t π → IsProperSSPPolicy P avail t π) :
    ∃ ρ < 1, ∀ π : S → A → ℝ, IsSSPPolicy avail t π → sspImproperProb P avail t π ≤ ρ := by
  classical
  by_cases hne : IsEmpty {s : S // s ≠ t}
  · refine ⟨0, zero_lt_one, fun π _ ↦ ?_⟩
    have hnot : ¬ (Finset.univ : Finset {s : S // s ≠ t}).Nonempty := fun ⟨u, _⟩ ↦ hne.false u
    rw [sspImproperProb_def, dite_eq_right hnot]
  · rw [not_isEmpty_iff] at hne
    let X := (u : {s : S // s ≠ t}) → avail u.1 → ℝ
    let C : Set X := {x | ∀ u, (∀ a, 0 ≤ x u a) ∧ ∑ a : avail u.1, x u a = 1}
    have hcont_coord : ∀ u : {s : S // s ≠ t}, ∀ a : avail u.1,
        Continuous (fun x : X ↦ x u a) :=
      fun u a ↦ (continuous_apply a).comp (continuous_apply u)
    have hC_closed : IsClosed C := by
      have hC_eq : C = (⋂ u, ⋂ a, {x : X | 0 ≤ x u a}) ∩
          (⋂ u, {x : X | ∑ a : avail u.1, x u a = 1}) := by
        ext x
        simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨fun u a ↦ (h u).1 a, fun u ↦ (h u).2⟩,
          fun ⟨h1, h2⟩ u ↦ ⟨h1 u, h2 u⟩⟩
      rw [hC_eq]
      refine IsClosed.inter
        (isClosed_iInter fun u ↦ isClosed_iInter fun a ↦
          isClosed_le continuous_const (hcont_coord u a))
        (isClosed_iInter fun u ↦
          isClosed_eq
            (continuousOn_univ.mp
              (continuousOn_sum Finset.univ (fun a (x : X) ↦ x u a)
                fun a _ ↦ (hcont_coord u a).continuousOn))
            continuous_const)
    have hC_le_one : ∀ x ∈ C, ∀ u a, 0 ≤ x u a ∧ x u a ≤ 1 := fun x hx u a ↦ by
      refine ⟨(hx u).1 a, ?_⟩
      calc x u a ≤ ∑ b : avail u.1, x u b :=
            Finset.single_le_sum (fun b _ ↦ (hx u).1 b) (Finset.mem_univ a)
        _ = 1 := (hx u).2
    have hC_bounded : Bornology.IsBounded C := by
      rw [Metric.isBounded_iff]
      refine ⟨1, fun x hx y hy ↦ ?_⟩
      rw [dist_pi_le_iff zero_le_one]
      intro u
      rw [dist_pi_le_iff zero_le_one]
      intro a
      rw [Real.dist_eq, abs_sub_le_iff]
      obtain ⟨hx0, hx1⟩ := hC_le_one x hx u a
      obtain ⟨hy0, hy1⟩ := hC_le_one y hy u a
      constructor <;> linarith
    have hC : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bounded
    let a₀ : ∀ u : {s : S // s ≠ t}, avail u.1 := fun u ↦
      ⟨(hP.avail_nonempty u.2).choose, (hP.avail_nonempty u.2).choose_spec⟩
    let x₀ : X := fun u a ↦ if a = a₀ u then 1 else 0
    have hx₀ : x₀ ∈ C := fun u ↦ by
      refine ⟨fun a ↦ by dsimp only [x₀]; split_ifs <;> positivity, ?_⟩
      rw [Finset.sum_eq_single (a₀ u)
        (fun a _ ha ↦ by dsimp only [x₀]; exact ite_eq_right ha)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ (a₀ u))))]
      simp [x₀]
    have hCne : C.Nonempty := ⟨x₀, hx₀⟩
    let φ : X → S → A → ℝ := fun x s a ↦
      if hs : s = t then 0 else if ha : a ∈ avail s then x ⟨s, hs⟩ ⟨a, ha⟩ else 0
    have hφ_cont : ∀ s ≠ t, ∀ a ∈ avail s, ContinuousOn (fun x ↦ φ x s a) C :=
      fun s hs a ha ↦ by
        have heq : (fun x : X ↦ φ x s a) = fun x : X ↦ x ⟨s, hs⟩ ⟨a, ha⟩ := by
          ext x; simp [φ, hs, ha]
        rw [heq]
        exact (hcont_coord ⟨s, hs⟩ ⟨a, ha⟩).continuousOn
    have hφ_pol : ∀ x ∈ C, IsSSPPolicy avail t (φ x) := fun x hx s hs ↦ by
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, ?_⟩
      · simp only [φ, dite_eq_right hs, dite_eq_left ha]
        exact (hx ⟨s, hs⟩).1 ⟨a, ha⟩
      · simp [φ, hs, ha]
      · have hsum : ∑ a ∈ avail s, φ x s a = ∑ a : avail s, x ⟨s, hs⟩ a := by
          rw [← Finset.sum_coe_sort (avail s)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [φ, hs, a.2]
        rw [hsum]
        exact (hx ⟨s, hs⟩).2
    obtain ⟨ρ, hρ₁, hρ⟩ := exists_lt_one_sspImproperProb_le_of_isCompact hC hCne hφ_cont
      fun x hx ↦ hproper (φ x) (hφ_pol x hx)
    refine ⟨ρ, hρ₁, fun π hπ ↦ ?_⟩
    let x : X := fun u a ↦ π u.1 a.1
    have hx : x ∈ C := fun u ↦ by
      refine ⟨fun a ↦ hπ.nonneg u.2 a.2, ?_⟩
      rw [Finset.sum_coe_sort (avail u.1)]
      exact hπ.sum_eq_one u.2
    have hmat : sspNonTerminalMatrix P avail t π = sspNonTerminalMatrix P avail t (φ x) := by
      ext u v
      simp only [sspNonTerminalMatrix_apply]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp [φ, u.2, ha, x]
    have himp : sspImproperProb P avail t π = sspImproperProb P avail t (φ x) := by
      simp only [sspImproperProb_def, hmat]
    rw [himp]
    exact hρ x hx

end ResolventAndContinuity

/-! ### 3. Value Functions, Bellman Evaluation Equations, and Comparison Principles -/

section ValueFunctionsAndBellman

variable {S A : Type*}

/-- Expected one-step transition cost `∑ s', P s a s' * g s a s'` at `(s, a)`. -/
def sspExpectedStageCost [Fintype S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (s : S) (a : A) : ℝ :=
  ∑ s', P s a s' * g s a s'

/-- Definitional unfolding of `ProbabilityTheory.sspExpectedStageCost`. -/
lemma sspExpectedStageCost_def [Fintype S] (P : S → A → S → ℝ) (g : S → A → S → ℝ) :
    sspExpectedStageCost P g = fun s a ↦ ∑ s', P s a s' * g s a s' :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.sspExpectedStageCost`. -/
@[simp, grind =]
lemma sspExpectedStageCost_apply [Fintype S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (s : S) (a : A) :
    sspExpectedStageCost P g s a = ∑ s', P s a s' * g s a s' :=
  rfl

/-- Policy-averaged one-step cost at a non-terminal state `u : {s : S // s ≠ t}`. -/
def sspPolicyStageCost [Fintype S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) {t : S} (π : S → A → ℝ) (u : {s : S // s ≠ t}) : ℝ :=
  ∑ a ∈ avail u.1, π u.1 a * sspExpectedStageCost P g u.1 a

/-- Definitional unfolding of `ProbabilityTheory.sspPolicyStageCost`. -/
lemma sspPolicyStageCost_def [Fintype S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    (sspPolicyStageCost P g avail (t := t) π) =
      fun u ↦ ∑ a ∈ avail u.1, π u.1 a * sspExpectedStageCost P g u.1 a :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.sspPolicyStageCost`. -/
@[simp, grind =]
lemma sspPolicyStageCost_apply [Fintype S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) {t : S} (π : S → A → ℝ) (u : {s : S // s ≠ t}) :
    sspPolicyStageCost P g avail π u =
      ∑ a ∈ avail u.1, π u.1 a * sspExpectedStageCost P g u.1 a :=
  rfl

/-- Expected total cost `V_π(s)` from state `s` until reaching `t`. -/
noncomputable def sspPolicyValue [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (g : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ) (s : S) : ℝ :=
  if h : s = t then 0 else (sspResolvent P avail t π *ᵥ sspPolicyStageCost P g avail π) ⟨s, h⟩

/-- Definitional unfolding of `ProbabilityTheory.sspPolicyValue`. -/
lemma sspPolicyValue_def [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    sspPolicyValue P g avail t π = fun s ↦
      if h : s = t then 0
      else (sspResolvent P avail t π *ᵥ sspPolicyStageCost P g avail π) ⟨s, h⟩ :=
  rfl

/-- At the target state `t`, `sspPolicyValue` equals `0`. -/
@[simp]
lemma sspPolicyValue_target [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    sspPolicyValue P g avail t π t = 0 := by
  simp [sspPolicyValue_def]

/-- At any non-terminal state `s ≠ t`, `sspPolicyValue` equals the resolvent-cost product. -/
lemma sspPolicyValue_of_ne [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) {s : S} (hs : s ≠ t) :
    sspPolicyValue P g avail t π s =
      (sspResolvent P avail t π *ᵥ sspPolicyStageCost P g avail π) ⟨s, hs⟩ := by
  dsimp only [sspPolicyValue]
  rw [dite_eq_right hs]

/-- State-action value function `Q_π(s, a)` for an SSP policy `π`. -/
noncomputable def sspPolicyQValue [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (g : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  if s = t then 0
  else sspExpectedStageCost P g s a + ∑ s', P s a s' * sspPolicyValue P g avail t π s'

/-- Definitional unfolding of `ProbabilityTheory.sspPolicyQValue`. -/
lemma sspPolicyQValue_def [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    sspPolicyQValue P g avail t π = fun s a ↦
      if s = t then 0
      else sspExpectedStageCost P g s a + ∑ s', P s a s' * sspPolicyValue P g avail t π s' :=
  rfl

/-- At the target state `t`, `sspPolicyQValue` equals `0`. -/
@[simp]
lemma sspPolicyQValue_target [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (g : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ) (a : A) :
    sspPolicyQValue P g avail t π t a = 0 := by
  simp [sspPolicyQValue_def]

/-- At any non-terminal state `s ≠ t`, `sspPolicyQValue` equals immediate expected cost plus
expected continuation value. -/
lemma sspPolicyQValue_of_ne [Fintype S] [DecidableEq S] (P : S → A → S → ℝ) (g : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) {s : S} (hs : s ≠ t) (a : A) :
    sspPolicyQValue P g avail t π s a =
      sspExpectedStageCost P g s a + ∑ s', P s a s' * sspPolicyValue P g avail t π s' := by
  dsimp only [sspPolicyQValue]
  rw [ite_eq_right hs]

private lemma sum_sub_mul_sspPolicyValue [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ)
    (s : S) (a : A) :
    ∑ w : {s' : S // s' ≠ t}, P s a w.1 * sspPolicyValue P g avail t π w.1 =
      ∑ s' : S, P s a s' * sspPolicyValue P g avail t π s' := by
  have hsplit := sum_eq_add_sum_subtype_ne t (fun s' ↦ P s a s' * sspPolicyValue P g avail t π s')
  simp only [sspPolicyValue_target, mul_zero, zero_add] at hsplit
  exact hsplit.symm

/-- Policy value `V_π(s)` equals the `π(s)`-weighted average of `Q_π(s, a)` at `s ≠ t`. -/
theorem sspPolicyValue_eq_sum_sspPolicyQValue [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) :
    sspPolicyValue P g avail t π s =
      ∑ a ∈ avail s, π s a * sspPolicyQValue P g avail t π s a := by
  set u : {z : S // z ≠ t} := ⟨s, hs⟩
  have hmul : ((1 - sspNonTerminalMatrix P avail t π) *ᵥ
      (sspResolvent P avail t π *ᵥ sspPolicyStageCost P g avail (t := t) π)) u =
      sspPolicyStageCost P g avail (t := t) π u := by
    rw [Matrix.mulVec_mulVec, one_sub_mul_sspResolvent hP hπ, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    ← sspPolicyValue_of_ne P g avail t π hs, sub_eq_iff_eq_add] at hmul
  rw [hmul, Matrix.mulVec, dotProduct]
  have hV : ∀ v : {z : S // z ≠ t},
      (sspResolvent P avail t π *ᵥ sspPolicyStageCost P g avail (t := t) π) v =
        sspPolicyValue P g avail t π v.1 :=
    fun v ↦ (sspPolicyValue_of_ne P g avail t π v.2).symm
  simp_rw [sspPolicyStageCost_apply, sspNonTerminalMatrix_apply, hV]
  have hu : u.1 = s := rfl
  rw [hu]
  rw [Finset.sum_congr rfl fun w _ ↦ Finset.sum_mul (avail s) _ _]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sspPolicyQValue_of_ne P g avail t π hs a, mul_add]
  congr 1
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  exact congrArg (π s a * ·) (sum_sub_mul_sspPolicyValue P g avail t π s a)

/-- Bellman evaluation equation for `sspPolicyValue` at non-terminal states `s ≠ t`. -/
theorem sspPolicyValue_bellman_eq [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) :
    sspPolicyValue P g avail t π s =
      ∑ a ∈ avail s, π s a *
        (sspExpectedStageCost P g s a + ∑ s', P s a s' * sspPolicyValue P g avail t π s') := by
  rw [sspPolicyValue_eq_sum_sspPolicyQValue g hP hπ hs]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [sspPolicyQValue_of_ne P g avail t π hs a]

/-- Bellman evaluation equation for `sspPolicyQValue` at non-terminal states `s ≠ t`. -/
theorem sspPolicyQValue_bellman_eq [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {s : S} (hs : s ≠ t) (a : A) :
    sspPolicyQValue P g avail t π s a =
      sspExpectedStageCost P g s a +
        ∑ s', P s a s' * ∑ a' ∈ avail s', π s' a' * sspPolicyQValue P g avail t π s' a' := by
  rw [sspPolicyQValue_of_ne P g avail t π hs a]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hs' : s' = t
  · subst hs'; simp
  · rw [sspPolicyValue_eq_sum_sspPolicyQValue g hP hπ hs']

/-- Subharmonic comparison principle: if `v t ≤ 0` and `v s ≤ T_π v s` for all `s ≠ t`, then
`v s ≤ sspPolicyValue P g avail t π s` for all `s : S`. -/
theorem sspPolicyValue_le_of_subharmonic [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {v : S → ℝ} (hvt : v t ≤ 0)
    (hv : ∀ s ≠ t,
      v s ≤ ∑ a ∈ avail s, π s a * (sspExpectedStageCost P g s a + ∑ s', P s a s' * v s'))
    (s : S) :
    v s ≤ sspPolicyValue P g avail t π s := by
  by_cases hs : s = t
  · subst hs; simpa using hvt
  · set Q := sspNonTerminalMatrix P avail t π
    set R := sspResolvent P avail t π
    set c := sspPolicyStageCost P g avail (t := t) π
    set v_sub : {z : S // z ≠ t} → ℝ := fun u ↦ v u.1
    have hdiff : ∀ u, ((1 - Q) *ᵥ v_sub) u ≤ c u := fun u ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_le_iff_le_add]
      have hsub_le : ∀ a ∈ avail u.1,
          ∑ s' : S, P u.1 a s' * v s' ≤
            ∑ w : {z : S // z ≠ t}, P u.1 a w.1 * v_sub w := fun a ha ↦ by
        have hsplit := sum_eq_add_sum_subtype_ne t (fun s' ↦ P u.1 a s' * v s')
        linarith [mul_nonpos_of_nonneg_of_nonpos (hP.nonneg u.2 ha t) hvt]
      have hstep : v u.1 ≤
          ∑ a ∈ avail u.1, π u.1 a *
            (sspExpectedStageCost P g u.1 a + ∑ w : {z : S // z ≠ t}, P u.1 a w.1 * v_sub w) :=
        (hv u.1 u.2).trans (Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsub_le a ha))
            (hπ.isSSPPolicy.nonneg u.2 ha))
      have hdecomp : ∑ a ∈ avail u.1, π u.1 a *
          (sspExpectedStageCost P g u.1 a + ∑ w : {z : S // z ≠ t}, P u.1 a w.1 * v_sub w) =
          c u + (Q *ᵥ v_sub) u := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← sspPolicyStageCost_apply P g avail (t := t) π u]
        congr 1
        have hmul_in : ∀ a ∈ avail u.1,
            π u.1 a * ∑ w : {z : S // z ≠ t}, P u.1 a w.1 * v_sub w =
              ∑ w : {z : S // z ≠ t}, π u.1 a * (P u.1 a w.1 * v_sub w) :=
          fun a _ ↦ Finset.mul_sum Finset.univ (fun w : {z : S // z ≠ t} ↦ P u.1 a w.1 * v_sub w) _
        rw [Finset.sum_congr rfl hmul_in]
        rw [Finset.sum_comm (s := avail u.1) (t := (Finset.univ : Finset {z : S // z ≠ t}))]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm,
          ← Finset.sum_mul, ← sspNonTerminalMatrix_apply]
      exact hstep.trans_eq hdecomp
    have hmul : (R *ᵥ ((1 - Q) *ᵥ v_sub)) ⟨s, hs⟩ ≤ (R *ᵥ c) ⟨s, hs⟩ :=
      Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hdiff u) (sspResolvent_nonneg hP hπ.isSSPPolicy ⟨s, hs⟩ u)
    rw [Matrix.mulVec_mulVec, sspResolvent_mul_one_sub hP hπ, Matrix.one_mulVec] at hmul
    simpa [sspPolicyValue_of_ne P g avail t π hs] using hmul

/-- Superharmonic comparison principle: if `0 ≤ v t` and `T_π v s ≤ v s` for all `s ≠ t`, then
`sspPolicyValue P g avail t π s ≤ v s` for all `s : S`. -/
theorem sspPolicyValue_le_of_superharmonic [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} (g : S → A → S → ℝ) {avail : S → Finset A} {t : S} {π : S → A → ℝ}
    (hP : IsSSPTransitionKernel P avail t) (hπ : IsProperSSPPolicy P avail t π)
    {v : S → ℝ} (hvt : 0 ≤ v t)
    (hv : ∀ s ≠ t,
      ∑ a ∈ avail s, π s a * (sspExpectedStageCost P g s a + ∑ s', P s a s' * v s') ≤ v s)
    (s : S) :
    sspPolicyValue P g avail t π s ≤ v s := by
  have hneg := sspPolicyValue_le_of_subharmonic (-g) hP hπ (v := -v) (neg_nonpos.mpr hvt)
    (fun s' hs' ↦ by
      calc (-v) s' = -v s' := rfl
        _ ≤ -∑ a ∈ avail s', π s' a *
              (sspExpectedStageCost P g s' a + ∑ s'', P s' a s'' * v s'') :=
            neg_le_neg (hv s' hs')
        _ = ∑ a ∈ avail s', π s' a *
              (sspExpectedStageCost P (-g) s' a + ∑ s'', P s' a s'' * (-v) s'') := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← mul_neg, neg_add]
            congr 1
            simp only [sspExpectedStageCost_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]) s
  have hval : sspPolicyValue P (-g) avail t π s = -sspPolicyValue P g avail t π s := by
    by_cases hs : s = t
    · rw [hs, sspPolicyValue_target, sspPolicyValue_target, neg_zero]
    · rw [sspPolicyValue_of_ne P (-g) avail t π hs, sspPolicyValue_of_ne P g avail t π hs]
      have hstage : sspPolicyStageCost P (-g) avail (t := t) π =
          -sspPolicyStageCost P g avail (t := t) π := by
        ext u
        simp only [sspPolicyStageCost_apply, sspExpectedStageCost_apply, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]
      rw [hstage, Matrix.mulVec_neg, Pi.neg_apply]
  linarith [show (-v) s = -v s from rfl]

end ValueFunctionsAndBellman

end ProbabilityTheory

