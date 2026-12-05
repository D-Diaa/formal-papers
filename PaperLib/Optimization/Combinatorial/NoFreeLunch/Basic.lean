/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Linarith

/-!
# No Free Lunch Theorems for Discrete Black-Box Search

Partial search histories, deterministic adaptive sampling policies, permutation closure (`IsCUP`),
and the Wolpert–Macready / Igel–Toussaint No Free Lunch theorem.

## Main declarations

- `Optimization.SearchData`, `Optimization.emptySearchData`, `Optimization.updateSearchData`,
  `Optimization.sampledSupport`, `Optimization.sampledCount`: partial search histories and support
  counts.
- `Optimization.SamplingPolicy`, `Optimization.IsNonRepeatingPolicy`, `Optimization.policyState`,
  `Optimization.policyQuery`, `Optimization.policyTrace`, `Optimization.obsValueSeq`,
  `Optimization.IsNonRepeatingPolicy.policyQueryEquiv`,
  `Optimization.IsNonRepeatingPolicy.obsValueSeqEquiv`, `Optimization.permPolicy`: deterministic
  adaptive policies, trajectory bijections, and non-adaptive permutation policies.
- `Optimization.domainPermAct`, `Optimization.domainPermActEquiv`, `Optimization.IsCUP`,
  `Optimization.permClosure`, `Optimization.weighted_sum_obsPhi_eq_of_isCUP`,
  `Optimization.sum_obsPhi_eq_of_isCUP`, `Optimization.finsetTraceNFL_iff_isCUP`,
  `Optimization.traceNFL_iff_isCUP`, `Optimization.obsPrefix`,
  `Optimization.sum_obsPrefix_eq_of_isCUP`, `Optimization.avg_obsPhi_eq_of_isCUP`,
  `Optimization.exists_sum_ne_of_not_isCUP`: permutation closure and Wolpert–Macready /
  Igel–Toussaint No Free Lunch characterizations.
-/

namespace Optimization

/-! ### 1. Partial Search Information and Non-Repeating Sampling Policies -/

section SearchDataSection

@[expose] public section

/-- Partial black-box evaluation history on search domain `X` with codomain `Y`. -/
abbrev SearchData (X Y : Type*) : Type _ := X → Option Y

/-- Unfolding of `Optimization.SearchData`. -/
theorem searchData_def (X Y : Type*) : SearchData X Y = (X → Option Y) := rfl

/-- Empty search history recording no evaluations. -/
def emptySearchData {X Y : Type*} : SearchData X Y := fun _ ↦ none

/-- Unfolding of `Optimization.emptySearchData`. -/
theorem emptySearchData_def {X Y : Type*} : (emptySearchData : SearchData X Y) = fun _ ↦ none := rfl

/-- Pointwise evaluation of `emptySearchData`. -/
@[simp, grind =] theorem emptySearchData_apply {X Y : Type*} (x : X) :
    (emptySearchData : SearchData X Y) x = none := rfl

/-- Updating search history `d` with the observation `(x, y)`. -/
def updateSearchData {X Y : Type*} [DecidableEq X]
    (d : SearchData X Y) (x : X) (y : Y) : SearchData X Y :=
  fun z ↦ if z = x then some y else d z

/-- Unfolding of `Optimization.updateSearchData`. -/
theorem updateSearchData_def {X Y : Type*} [DecidableEq X] (d : SearchData X Y) (x : X) (y : Y) :
    updateSearchData d x y = fun z ↦ if z = x then some y else d z := rfl

/-- Pointwise evaluation of `updateSearchData`. -/
@[simp, grind =] theorem updateSearchData_apply {X Y : Type*} [DecidableEq X]
    (d : SearchData X Y) (x : X) (y : Y) (z : X) :
    updateSearchData d x y z = if z = x then some y else d z := rfl

/-- Finite set of domain points already sampled in search history `d`. -/
def sampledSupport {X Y : Type*} [Fintype X] (d : SearchData X Y) : Finset X :=
  Finset.univ.filter fun x ↦ (d x).isSome

/-- Unfolding of `Optimization.sampledSupport`. -/
theorem sampledSupport_def {X Y : Type*} [Fintype X] (d : SearchData X Y) :
    sampledSupport d = Finset.univ.filter fun x ↦ (d x).isSome := rfl

/-- Membership characterization for `sampledSupport`. -/
@[simp, grind =] theorem mem_sampledSupport_iff {X Y : Type*} [Fintype X]
    (d : SearchData X Y) (x : X) : x ∈ sampledSupport d ↔ (d x).isSome := by
  simp [sampledSupport_def]

/-- Sampled support of `emptySearchData` is empty. -/
@[simp, grind =] theorem sampledSupport_emptySearchData {X Y : Type*} [Fintype X] :
    sampledSupport (emptySearchData : SearchData X Y) = ∅ := by ext x; simp

/-- Updating `d` at `x` inserts `x` into `sampledSupport d`. -/
@[simp, grind =] theorem sampledSupport_updateSearchData {X Y : Type*} [Fintype X] [DecidableEq X]
    (d : SearchData X Y) (x : X) (y : Y) :
    sampledSupport (updateSearchData d x y) = insert x (sampledSupport d) := by
  ext z; by_cases hzx : z = x <;> simp [hzx]

/-- Number of distinct domain points recorded in search history `d`. -/
def sampledCount {X Y : Type*} [Fintype X] (d : SearchData X Y) : ℕ := (sampledSupport d).card

/-- Unfolding of `Optimization.sampledCount`. -/
theorem sampledCount_def {X Y : Type*} [Fintype X] (d : SearchData X Y) :
    sampledCount d = (sampledSupport d).card := rfl

/-- Empty search history has `sampledCount = 0`. -/
@[simp, grind =] theorem sampledCount_emptySearchData {X Y : Type*} [Fintype X] :
    sampledCount (emptySearchData : SearchData X Y) = 0 := by simp [sampledCount_def]

/-- Upper bound `sampledCount d ≤ Fintype.card X`. -/
theorem sampledCount_le_card {X Y : Type*} [Fintype X] (d : SearchData X Y) :
    sampledCount d ≤ Fintype.card X := by rw [sampledCount_def]; exact Finset.card_le_univ _

/-- Updating `d` at an unsampled point `(d x).isNone` increments `sampledCount d`. -/
@[simp, grind =] theorem sampledCount_updateSearchData_of_isNone {X Y : Type*} [Fintype X]
    [DecidableEq X] {d : SearchData X Y} {x : X} (hx : (d x).isNone) (y : Y) :
    sampledCount (updateSearchData d x y) = sampledCount d + 1 := by
  rw [sampledCount_def, sampledSupport_updateSearchData, Finset.card_insert_of_notMem
    (by simpa [mem_sampledSupport_iff, ← Option.isNone_iff_eq_none] using hx)]; rfl

/-- Updating `d` at an already-sampled point `(d x).isSome` preserves `sampledCount d`. -/
@[simp, grind =] theorem sampledCount_updateSearchData_of_isSome {X Y : Type*} [Fintype X]
    [DecidableEq X] {d : SearchData X Y} {x : X} (hx : (d x).isSome) (y : Y) :
    sampledCount (updateSearchData d x y) = sampledCount d := by
  rw [sampledCount_def, sampledSupport_updateSearchData, Finset.insert_eq_of_mem
    (mem_sampledSupport_iff d x |>.mpr hx)]; rfl

/-- Whenever `sampledCount d < Fintype.card X`, some `x : X` satisfies `(d x).isNone`. -/
theorem exists_isNone_of_sampledCount_lt {X Y : Type*} [Fintype X] {d : SearchData X Y}
    (hlt : sampledCount d < Fintype.card X) : ∃ x : X, (d x).isNone := by
  by_contra hall; push Not at hall
  have hle : Fintype.card X ≤ sampledCount d := by
    rw [sampledCount_def, ← Finset.card_univ]
    exact Finset.card_le_card fun x _ ↦ by
      cases hx : d x with | none => exact False.elim (hall x (by simp [hx])) | some _ => simp [hx]
  omega

end

end SearchDataSection

section SamplingPolicySection

@[expose] public section

/-- Deterministic adaptive black-box sampling policy mapping `SearchData X Y` to `X`. -/
abbrev SamplingPolicy (X Y : Type*) : Type _ := SearchData X Y → X

/-- Unfolding of `Optimization.SamplingPolicy`. -/
theorem samplingPolicy_def (X Y : Type*) : SamplingPolicy X Y = (SearchData X Y → X) := rfl

/-- Non-repeating sampling policy: either `(d (s d)).isNone` or `sampledCount d = card X`. -/
def IsNonRepeatingPolicy {X Y : Type*} [Fintype X] (s : SamplingPolicy X Y) : Prop :=
  ∀ d, (d (s d)).isNone ∨ sampledCount d = Fintype.card X

/-- Unfolding of `Optimization.IsNonRepeatingPolicy`. -/
theorem isNonRepeatingPolicy_def {X Y : Type*} [Fintype X] (s : SamplingPolicy X Y) :
    IsNonRepeatingPolicy s ↔ ∀ d, (d (s d)).isNone ∨ sampledCount d = Fintype.card X := Iff.rfl

/-- Characterization of `IsNonRepeatingPolicy`. -/
theorem isNonRepeatingPolicy_iff {X Y : Type*} [Fintype X]
    (s : SamplingPolicy X Y) :
    IsNonRepeatingPolicy s ↔ ∀ d, (d (s d)).isNone ∨ sampledCount d = Fintype.card X := Iff.rfl

/-- Search history accumulated after `k` steps of running policy `s` on `f`. -/
def policyState {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) : ℕ → SearchData X Y
  | 0 => emptySearchData
  | k + 1 => let d := policyState s f k; updateSearchData d (s d) (f (s d))

/-- Unfolding of `Optimization.policyState`. -/
theorem policyState_def {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) :
    policyState s f k =
      Nat.rec emptySearchData (fun _ d ↦ updateSearchData d (s d) (f (s d))) k := by
  induction k with | zero => rfl | succ k ih => simp [policyState, ih]

/-- At step `0`, `policyState s f 0` is `emptySearchData`. -/
@[simp, grind =] theorem policyState_zero {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) : policyState s f 0 = emptySearchData := rfl

/-- Query point chosen by policy `s` at step `k` when optimizing `f`. -/
def policyQuery {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) : X := s (policyState s f k)

/-- Unfolding of `Optimization.policyQuery`. -/
theorem policyQuery_def {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) :
    policyQuery s f k = s (policyState s f k) := rfl

/-- Pointwise evaluation of `policyQuery`. -/
theorem policyQuery_apply {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) :
    policyQuery s f k = s (policyState s f k) := rfl

/-- Inductive step of `policyState s f (k + 1)`. -/
@[simp, grind =] theorem policyState_succ {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) :
    policyState s f (k + 1) =
      updateSearchData (policyState s f k) (policyQuery s f k) (f (policyQuery s f k)) := rfl

end

private def recState {X Y : Type*} (step : ℕ → SearchData X Y → SearchData X Y) :
    ℕ → SearchData X Y
  | 0 => emptySearchData
  | k + 1 => step k (recState step k)

private theorem recState_eq_natRec {X Y : Type*}
    (step : ℕ → SearchData X Y → SearchData X Y) (k : ℕ) :
    recState step k = Nat.rec emptySearchData step k := by
  induction k with | zero => rfl | succ k ih => simp [recState, ih]

private theorem isSome_recState_of_update {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (step : ℕ → SearchData X Y → SearchData X Y) (n : ℕ)
    (hstep : ∀ k < n, ∀ d, ∃ v : Y, step k d = updateSearchData d (s d) v)
    (m : ℕ) (hm : m ≤ n) (x : X) :
    (recState step m x).isSome ↔ ∃ j < m, s (recState step j) = x := by
  induction m with
  | zero => simp [recState]
  | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      obtain ⟨v, hv⟩ := hstep m hm_lt (recState step m)
      rw [recState, hv, updateSearchData_apply]
      by_cases hx : x = s (recState step m)
      · subst hx; exact ⟨fun _ ↦ ⟨m, Nat.lt_succ_self m, rfl⟩, fun _ ↦ by simp⟩
      · simp only [ite_eq_right hx, ih (Nat.le_of_lt hm_lt)]
        exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, h⟩, fun ⟨j, hj, h⟩ ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt ↦ ⟨j, hlt, h⟩)
            (fun heq ↦ False.elim (hx (heq ▸ h).symm))⟩

private theorem sampledCount_recState_of_update {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s)
    (step : ℕ → SearchData X Y → SearchData X Y)
    (hstep : ∀ k < Fintype.card X, ∀ d, ∃ v : Y, step k d = updateSearchData d (s d) v)
    (m : ℕ) (hm : m ≤ Fintype.card X) : sampledCount (recState step m) = m := by
  induction m with
  | zero => simp [recState]
  | succ m ih =>
      have hm_lt : m < Fintype.card X := Nat.lt_of_succ_le hm
      rcases hs (recState step m) with hnone | hfull
      · obtain ⟨v, hv⟩ := hstep m hm_lt (recState step m)
        rw [recState, hv, sampledCount_updateSearchData_of_isNone hnone, ih (Nat.le_of_lt hm_lt)]
      · exact False.elim ((by rw [ih (Nat.le_of_lt hm_lt)]; omega :
          sampledCount (recState step m) ≠ Fintype.card X) hfull)

private theorem pairwise_ne_recState_of_update {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s)
    (step : ℕ → SearchData X Y → SearchData X Y)
    (hstep : ∀ k < Fintype.card X, ∀ d, ∃ v : Y, step k d = updateSearchData d (s d) v)
    {j k : ℕ} (hjk : j < k) (hk : k < Fintype.card X) :
    s (recState step j) ≠ s (recState step k) := by
  rcases hs (recState step k) with hnone | hfull
  · have hsome : (recState step k (s (recState step j))).isSome :=
      (isSome_recState_of_update s step (Fintype.card X) hstep k
        (Nat.le_of_lt hk) _).2 ⟨j, hjk, rfl⟩
    intro heq; rw [← heq, Option.isNone_iff_eq_none] at hnone; rw [hnone] at hsome; simp at hsome
  · exact False.elim ((by rw [sampledCount_recState_of_update hs step hstep k
      (Nat.le_of_lt hk)]; omega : sampledCount (recState step k) ≠ Fintype.card X) hfull)

private theorem policyState_eq_recState {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) :
    policyState s f k = recState (fun _ d ↦ updateSearchData d (s d) (f (s d))) k := by
  rw [policyState_def, recState_eq_natRec]

@[expose] public section

/-- A point `x` is recorded in `policyState s f k` iff queried at some step `j < k`. -/
theorem isSome_policyState_iff {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) (x : X) :
    (policyState s f k x).isSome ↔ ∃ j < k, policyQuery s f j = x := by
  simp only [policyQuery_apply, policyState_eq_recState]
  exact isSome_recState_of_update s _ k (fun _ _ d ↦ ⟨f (s d), rfl⟩) k le_rfl x

/-- Every recorded entry in `policyState s f k` agrees with `f`. -/
theorem eq_apply_of_policyState_eq_some {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (k : ℕ) {x : X} {y : Y}
    (hxy : policyState s f k x = some y) : y = f x := by
  induction k with
  | zero => simp at hxy
  | succ k ih =>
      rw [policyState_succ, updateSearchData_apply] at hxy
      split_ifs at hxy with hx
      · subst hx; exact (Option.some.inj hxy).symm
      · exact ih hxy

/-- Trace of the first `m` `(query, value)` pairs observed by policy `s` on `f`. -/
def policyTrace {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (m : ℕ) : List (X × Y) :=
  List.ofFn fun i : Fin m ↦ (policyQuery s f i.1, f (policyQuery s f i.1))

/-- Unfolding of `Optimization.policyTrace`. -/
theorem policyTrace_def {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (m : ℕ) :
    policyTrace s f m =
      List.ofFn fun i : Fin m ↦ (policyQuery s f i.1, f (policyQuery s f i.1)) := rfl

/-- Evaluational equation for `policyTrace`. -/
theorem policyTrace_apply {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (m : ℕ) :
    policyTrace s f m =
      List.ofFn fun i : Fin m ↦ (policyQuery s f i.1, f (policyQuery s f i.1)) := rfl

/-- Inductive step of `policyTrace`. -/
theorem policyTrace_succ {X Y : Type*} [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (m : ℕ) :
    policyTrace s f (m + 1) =
      policyTrace s f m ++ [(policyQuery s f m, f (policyQuery s f m))] := by
  simp only [policyTrace_def, List.ofFn_succ', List.concat_eq_append,
    Fin.val_castSucc, Fin.val_last]

/-- Complete sequence of `Fintype.card X` observed values produced by running `s` on `f`. -/
def obsValueSeq {X Y : Type*} [Fintype X] [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) : Fin (Fintype.card X) → Y :=
  fun i ↦ f (policyQuery s f i.1)

/-- Unfolding of `Optimization.obsValueSeq`. -/
theorem obsValueSeq_def {X Y : Type*} [Fintype X] [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) :
    obsValueSeq s f = fun i ↦ f (policyQuery s f i.1) := rfl

/-- Pointwise evaluation of `obsValueSeq`. -/
@[simp, grind =] theorem obsValueSeq_apply {X Y : Type*} [Fintype X] [DecidableEq X]
    (s : SamplingPolicy X Y) (f : X → Y) (i : Fin (Fintype.card X)) :
    obsValueSeq s f i = f (policyQuery s f i.1) := rfl

/-- After `k ≤ Fintype.card X` steps of a non-repeating policy `s`, `sampledCount` equals `k`. -/
theorem IsNonRepeatingPolicy.sampledCount_policyState {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s) (f : X → Y)
    {k : ℕ} (hk : k ≤ Fintype.card X) : sampledCount (policyState s f k) = k := by
  rw [policyState_eq_recState]
  exact sampledCount_recState_of_update hs _ (fun _ _ d ↦ ⟨f (s d), rfl⟩) k hk

/-- For any non-repeating policy `s`, queries at steps `j < k < Fintype.card X` are distinct. -/
theorem IsNonRepeatingPolicy.pairwise_ne_policyQuery {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s) (f : X → Y)
    {j k : ℕ} (hjk : j < k) (hk : k < Fintype.card X) :
    policyQuery s f j ≠ policyQuery s f k := by
  simp only [policyQuery_apply, policyState_eq_recState]
  exact pairwise_ne_recState_of_update hs _ (fun _ _ d ↦ ⟨f (s d), rfl⟩) hjk hk

/-- Query-order equivalence `Fin (Fintype.card X) ≃ X` induced by a non-repeating policy. -/
noncomputable def IsNonRepeatingPolicy.policyQueryEquiv {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s) (f : X → Y) :
    Fin (Fintype.card X) ≃ X :=
  Equiv.ofBijective (fun i : Fin (Fintype.card X) ↦ policyQuery s f i.1)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab ↦ by
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact False.elim (hs.pairwise_ne_policyQuery f hlt b.2 hab)
      · exact Fin.ext heq
      · exact False.elim (hs.pairwise_ne_policyQuery f hgt a.2 hab.symm), by simp⟩)

/-- Evaluation of `IsNonRepeatingPolicy.policyQueryEquiv`. -/
@[simp, grind =] theorem IsNonRepeatingPolicy.policyQueryEquiv_apply {X Y : Type*}
    [Fintype X] [DecidableEq X] {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s)
    (f : X → Y) (i : Fin (Fintype.card X)) :
    hs.policyQueryEquiv f i = policyQuery s f i.1 := rfl

/-- Explicit trajectory equivalence `(X → Y) ≃ (Fin (Fintype.card X) → Y)` induced by a
non-repeating sampling policy `s`. -/
noncomputable def IsNonRepeatingPolicy.obsValueSeqEquiv {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s) :
    (X → Y) ≃ (Fin (Fintype.card X) → Y) where
  toFun := obsValueSeq s
  invFun y :=
    let step : ℕ → SearchData X Y → SearchData X Y := fun k d ↦
      if hk : k < Fintype.card X then updateSearchData d (s d) (y ⟨k, hk⟩) else d
    let q : Fin (Fintype.card X) ≃ X :=
      Equiv.ofBijective (fun i : Fin (Fintype.card X) ↦ s (Nat.rec emptySearchData step i.1))
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab ↦ by
          have hstep : ∀ k < Fintype.card X, ∀ d, ∃ v : Y, step k d = updateSearchData d (s d) v :=
            fun k hk d ↦ ⟨y ⟨k, hk⟩, dite_eq_left hk⟩
          simp only [← recState_eq_natRec] at hab ⊢
          rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
          · exact False.elim (pairwise_ne_recState_of_update hs step hstep hlt b.2 hab)
          · exact Fin.ext heq
          · exact False.elim
              (pairwise_ne_recState_of_update hs step hstep hgt a.2 hab.symm), by simp⟩)
    y ∘ q.symm
  left_inv f := by
    ext x; dsimp only
    set y := obsValueSeq s f
    set step : ℕ → SearchData X Y → SearchData X Y := fun k d ↦
      if hk : k < Fintype.card X then updateSearchData d (s d) (y ⟨k, hk⟩) else d
    set q : Fin (Fintype.card X) ≃ X :=
      Equiv.ofBijective (fun i : Fin (Fintype.card X) ↦ s (Nat.rec emptySearchData step i.1)) _
    have hst : ∀ k ≤ Fintype.card X, Nat.rec emptySearchData step k = policyState s f k := by
      intro k hk; induction k with | zero => rfl | succ k ih =>
        have hk_lt : k < Fintype.card X := Nat.lt_of_succ_le hk
        change step k (Nat.rec emptySearchData step k) = policyState s f (k + 1)
        simp only [step, dite_eq_left hk_lt, policyState_succ, policyQuery_apply,
          ih (Nat.le_of_lt hk_lt)]; rfl
    obtain ⟨i, hi⟩ := q.surjective x; rw [← hi]
    change y (q.symm (q i)) = f (q i); rw [Equiv.symm_apply_apply]
    simp [y, q, policyQuery_apply, hst i.1 (Nat.le_of_lt i.2)]
  right_inv y := by
    ext i; dsimp only
    set step : ℕ → SearchData X Y → SearchData X Y := fun k d ↦
      if hk : k < Fintype.card X then updateSearchData d (s d) (y ⟨k, hk⟩) else d
    set q : Fin (Fintype.card X) ≃ X :=
      Equiv.ofBijective (fun i : Fin (Fintype.card X) ↦ s (Nat.rec emptySearchData step i.1)) _
    have hst : ∀ k ≤ Fintype.card X,
        policyState s (y ∘ q.symm) k = Nat.rec emptySearchData step k := by
      intro k hk; induction k with | zero => rfl | succ k ih =>
        have hk_lt : k < Fintype.card X := Nat.lt_of_succ_le hk
        change policyState s (y ∘ q.symm) (k + 1) = step k (Nat.rec emptySearchData step k)
        simp only [policyState_succ, policyQuery_apply, ih (Nat.le_of_lt hk_lt), step,
          dite_eq_left hk_lt, show (y ∘ q.symm) (s (Nat.rec emptySearchData step k)) =
            y ⟨k, hk_lt⟩ from congrArg y (q.symm_apply_apply ⟨k, hk_lt⟩)]
    simp only [obsValueSeq_apply, policyQuery_apply, hst i.1 (Nat.le_of_lt i.2)]
    exact congrArg y (q.symm_apply_apply i)

/-- Evaluation of `IsNonRepeatingPolicy.obsValueSeqEquiv`. -/
@[simp, grind =] theorem IsNonRepeatingPolicy.obsValueSeqEquiv_apply {X Y : Type*} [Fintype X]
    [DecidableEq X] {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s) (f : X → Y) :
    hs.obsValueSeqEquiv f = obsValueSeq s f := rfl

/-- For every non-repeating policy `s`, `f ↦ obsValueSeq s f` is a bijection. -/
theorem IsNonRepeatingPolicy.bijective_obsValueSeq {X Y : Type*} [Fintype X] [DecidableEq X]
    {s : SamplingPolicy X Y} (hs : IsNonRepeatingPolicy s) :
    Function.Bijective (obsValueSeq s : (X → Y) → (Fin (Fintype.card X) → Y)) :=
  hs.obsValueSeqEquiv.bijective

/-- Non-adaptive permutation sampling policy associated with `σ : Fin (Fintype.card X) ≃ X`. -/
def permPolicy {X Y : Type*} [Fintype X] [Nonempty X]
    (σ : Fin (Fintype.card X) ≃ X) : SamplingPolicy X Y :=
  fun d ↦ match Fin.find? (fun t : Fin (Fintype.card X) ↦ (d (σ t)).isNone) with
    | some t => σ t | none => σ ⟨0, Fintype.card_pos⟩

/-- Unfolding of `Optimization.permPolicy`. -/
theorem permPolicy_def {X Y : Type*} [Fintype X] [Nonempty X] (σ : Fin (Fintype.card X) ≃ X) :
    permPolicy (Y := Y) σ = fun d ↦
      match Fin.find? (fun t : Fin (Fintype.card X) ↦ (d (σ t)).isNone) with
      | some t => σ t | none => σ ⟨0, Fintype.card_pos⟩ := rfl

/-- Pointwise evaluation of `permPolicy`. -/
@[simp, grind =] theorem permPolicy_apply {X Y : Type*} [Fintype X] [Nonempty X]
    (σ : Fin (Fintype.card X) ≃ X) (d : SearchData X Y) :
    permPolicy σ d = match Fin.find? (fun t : Fin (Fintype.card X) ↦ (d (σ t)).isNone) with
      | some t => σ t | none => σ ⟨0, Fintype.card_pos⟩ := rfl

/-- Every non-adaptive permutation policy `permPolicy σ` is non-repeating. -/
theorem isNonRepeatingPolicy_permPolicy {X Y : Type*} [Fintype X] [Nonempty X]
    (σ : Fin (Fintype.card X) ≃ X) : IsNonRepeatingPolicy (permPolicy (Y := Y) σ) := by
  intro d; by_cases hfull : sampledCount d = Fintype.card X
  · exact Or.inr hfull
  · left
    obtain ⟨x, hx⟩ := exists_isNone_of_sampledCount_lt
      (lt_of_le_of_ne (sampledCount_le_card d) hfull)
    have hex : ∃ t : Fin (Fintype.card X), (d (σ t)).isNone = true := ⟨σ.symm x, by simpa using hx⟩
    rw [permPolicy_apply, Fin.find?_eq_some_find_of_exists hex]; exact Fin.find_spec hex

/-- Running `permPolicy σ` on `f` yields the observation sequence `f ∘ σ`. -/
theorem obsValueSeq_permPolicy {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (σ : Fin (Fintype.card X) ≃ X) (f : X → Y) : obsValueSeq (permPolicy σ) f = f ∘ σ := by
  have hq : ∀ k : ℕ, (hk : k < Fintype.card X) →
      policyQuery (permPolicy (Y := Y) σ) f k = σ ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk
        have hmem : (⟨k, hk⟩ : Fin (Fintype.card X)) ∈
            Fin.find? (fun t : Fin (Fintype.card X) ↦
              ((policyState (permPolicy (Y := Y) σ) f k) (σ t)).isNone) := by
          rw [Fin.mem_find?_iff]; refine ⟨?_, fun j hj hnone ↦ ?_⟩
          · rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none,
              isSome_policyState_iff]
            rintro ⟨j, hj_lt, hj_eq⟩; rw [ih j hj_lt (Nat.lt_trans hj_lt hk)] at hj_eq
            have hval : j = k := congrArg Fin.val (σ.injective hj_eq); omega
          · have hsome : ((policyState (permPolicy (Y := Y) σ) f k) (σ j)).isSome :=
              (isSome_policyState_iff _ _ _ _).2 ⟨j.1, hj, ih j.1 hj (Nat.lt_trans hj hk)⟩
            rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hsome; simp at hsome
        rw [policyQuery_apply, permPolicy_apply, Option.mem_def.mp hmem]
  ext i; rw [obsValueSeq_apply, hq i.1 i.2]; rfl

end

end SamplingPolicySection

/-! ### 2. Permutation Action, Closure Under Permutation (`IsCUP`), and No Free Lunch -/

section PermutationAndNFL

@[expose] public section

/-- Right action of `π : Equiv.Perm X` on objective functions `f : X → Y`, defined by `f ∘ π`. -/
def domainPermAct {X Y : Type*} (π : Equiv.Perm X) (f : X → Y) : X → Y := f ∘ π

/-- Unfolding of `Optimization.domainPermAct`. -/
theorem domainPermAct_def {X Y : Type*} (π : Equiv.Perm X) (f : X → Y) :
    domainPermAct π f = f ∘ π := rfl

/-- Pointwise evaluation of `domainPermAct`. -/
@[simp, grind =] theorem domainPermAct_apply {X Y : Type*} (π : Equiv.Perm X) (f : X → Y) (x : X) :
    domainPermAct π f x = f (π x) := rfl

/-- Composition law for `domainPermAct`. -/
theorem domainPermAct_mul {X Y : Type*} (π₁ π₂ : Equiv.Perm X) (f : X → Y) :
    domainPermAct (π₁ * π₂) f = domainPermAct π₂ (domainPermAct π₁ f) := rfl

/-- Equivalence `(X → Y) ≃ (X → Y)` induced by `domainPermAct π`. -/
def domainPermActEquiv {X Y : Type*} (π : Equiv.Perm X) : (X → Y) ≃ (X → Y) where
  toFun := domainPermAct π
  invFun := domainPermAct π⁻¹
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

/-- Closure under permutation (`IsCUP`): `domainPermAct π f ∈ F` for all `f ∈ F` and `π`. -/
def IsCUP {X Y : Type*} (F : Set (X → Y)) : Prop :=
  ∀ f ∈ F, ∀ π : Equiv.Perm X, domainPermAct π f ∈ F

/-- Unfolding of `Optimization.IsCUP`. -/
theorem isCUP_def {X Y : Type*} (F : Set (X → Y)) :
    IsCUP F ↔ ∀ f ∈ F, ∀ π : Equiv.Perm X, domainPermAct π f ∈ F := Iff.rfl

/-- Characterization of `IsCUP`. -/
theorem isCUP_iff {X Y : Type*} (F : Set (X → Y)) :
    IsCUP F ↔ ∀ f ∈ F, ∀ π : Equiv.Perm X, domainPermAct π f ∈ F := Iff.rfl

/-- `Set.univ` is closed under permutation. -/
theorem isCUP_univ {X Y : Type*} : IsCUP (Set.univ : Set (X → Y)) := fun _ _ _ ↦ Set.mem_univ _

/-- Permutation closure of `F : Set (X → Y)`. -/
def permClosure {X Y : Type*} (F : Set (X → Y)) : Set (X → Y) :=
  {g | ∃ f ∈ F, ∃ π : Equiv.Perm X, domainPermAct π f = g}

/-- Unfolding of `Optimization.permClosure`. -/
theorem permClosure_def {X Y : Type*} (F : Set (X → Y)) :
    permClosure F = {g | ∃ f ∈ F, ∃ π : Equiv.Perm X, domainPermAct π f = g} := rfl

/-- Membership characterization for `permClosure`. -/
@[simp, grind =] theorem mem_permClosure_iff {X Y : Type*} (F : Set (X → Y)) (g : X → Y) :
    g ∈ permClosure F ↔ ∃ f ∈ F, ∃ π : Equiv.Perm X, domainPermAct π f = g := Iff.rfl

/-- Every function class `F` is contained in `permClosure F`. -/
theorem subset_permClosure {X Y : Type*} (F : Set (X → Y)) : F ⊆ permClosure F :=
  fun f hf ↦ ⟨f, hf, 1, rfl⟩

/-- `permClosure F` is closed under permutation. -/
theorem isCUP_permClosure {X Y : Type*} (F : Set (X → Y)) : IsCUP (permClosure F) := by
  rintro g ⟨f, hf, π₁, rfl⟩ π₂; exact ⟨f, hf, π₁ * π₂, rfl⟩

/-- `permClosure F` is the smallest `IsCUP` superset of `F`. -/
theorem permClosure_minimal {X Y : Type*} {F G : Set (X → Y)}
    (hFG : F ⊆ G) (hG : IsCUP G) : permClosure F ⊆ G := by
  rintro g ⟨f, hf, π, rfl⟩; exact hG f (hFG hf) π

/-- `permClosure F = F` if and only if `IsCUP F`. -/
theorem permClosure_eq_self_iff {X Y : Type*} {F : Set (X → Y)} : permClosure F = F ↔ IsCUP F :=
  ⟨fun h ↦ h ▸ isCUP_permClosure F,
   fun hF ↦ Set.Subset.antisymm (permClosure_minimal Set.Subset.rfl hF) (subset_permClosure F)⟩

end

private theorem exists_perm_of_obsValueSeq_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    {s₁ s₂ : SamplingPolicy X Y} (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (f : X → Y) :
    let g := hs₂.obsValueSeqEquiv.symm (obsValueSeq s₁ f)
    ∃ π : Equiv.Perm X, g = domainPermAct π f := by
  intro g
  let π : Equiv.Perm X := (hs₂.policyQueryEquiv g).symm.trans (hs₁.policyQueryEquiv f)
  refine ⟨π, ?_⟩
  have hobs : obsValueSeq s₂ g = obsValueSeq s₁ f :=
    hs₂.obsValueSeqEquiv.apply_symm_apply (obsValueSeq s₁ f)
  ext x; obtain ⟨i, hi⟩ := (hs₂.policyQueryEquiv g).surjective x; rw [← hi]
  have h1 : domainPermAct π f (hs₂.policyQueryEquiv g i) = obsValueSeq s₁ f i := by
    rw [domainPermAct_apply, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  exact (congrFun hobs i).trans h1.symm

private theorem finset_weighted_sum_obsPhi_eq_of_isCUP {X Y : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (X → Y)) (hF : IsCUP (F : Set (X → Y)))
    (w : (X → Y) → ℝ) (hw : ∀ f ∈ F, ∀ π : Equiv.Perm X, w (domainPermAct π f) = w f)
    (s₁ s₂ : SamplingPolicy X Y) (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (Φ : (Fin (Fintype.card X) → Y) → ℝ) :
    ∑ f ∈ F, w f * Φ (obsValueSeq s₁ f) = ∑ f ∈ F, w f * Φ (obsValueSeq s₂ f) := by
  let ψ : (X → Y) ≃ (X → Y) := hs₁.obsValueSeqEquiv.trans hs₂.obsValueSeqEquiv.symm
  refine Finset.sum_bij (fun f _ ↦ ψ f)
    (fun f hf ↦ let ⟨π, hπ⟩ := exists_perm_of_obsValueSeq_eq hs₁ hs₂ f; hπ ▸ hF f hf π)
    (fun _ _ _ _ h ↦ ψ.injective h)
    (fun g hg ↦ ⟨ψ.symm g,
      let ⟨π, hπ⟩ := exists_perm_of_obsValueSeq_eq hs₂ hs₁ g; hπ ▸ hF g hg π,
      ψ.apply_symm_apply g⟩)
    fun f hf ↦ ?_
  obtain ⟨π, hπ⟩ := exists_perm_of_obsValueSeq_eq hs₁ hs₂ f
  rw [show obsValueSeq s₂ (ψ f) = obsValueSeq s₁ f from
    hs₂.obsValueSeqEquiv.apply_symm_apply _, show ψ f = domainPermAct π f from hπ, hw f hf π]

@[expose] public section

/-- Weighted No Free Lunch invariance over an `IsCUP` class `F`. -/
theorem weighted_sum_obsPhi_eq_of_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (hF : IsCUP F)
    (w : (X → Y) → ℝ) (hw : ∀ f ∈ F, ∀ π : Equiv.Perm X, w (domainPermAct π f) = w f)
    (s₁ s₂ : SamplingPolicy X Y) (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (Φ : (Fin (Fintype.card X) → Y) → ℝ) :
    ∑ f ∈ Finset.univ.filter (· ∈ F), w f * Φ (obsValueSeq s₁ f) =
      ∑ f ∈ Finset.univ.filter (· ∈ F), w f * Φ (obsValueSeq s₂ f) := by
  have hset : ((Finset.univ.filter (· ∈ F) : Finset (X → Y)) : Set (X → Y)) = F := by ext f; simp
  have hF' : IsCUP ((Finset.univ.filter (· ∈ F) : Finset (X → Y)) : Set (X → Y)) := by rwa [hset]
  exact finset_weighted_sum_obsPhi_eq_of_isCUP (Finset.univ.filter (· ∈ F)) hF' w
    (fun f hf π ↦ hw f (Finset.mem_filter.mp hf).2 π) s₁ s₂ hs₁ hs₂ Φ

/-- Unweighted No Free Lunch sum invariance over a permutation-closed class `F`. -/
theorem sum_obsPhi_eq_of_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (hF : IsCUP F)
    (s₁ s₂ : SamplingPolicy X Y) (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (Φ : (Fin (Fintype.card X) → Y) → ℝ) :
    ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₁ f) =
      ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₂ f) := by
  simpa using weighted_sum_obsPhi_eq_of_isCUP F hF (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
    s₁ s₂ hs₁ hs₂ Φ

/-- Finset-level No Free Lunch theorem (without `[Fintype Y]`). -/
theorem finsetTraceNFL_iff_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] (F : Finset (X → Y)) :
    (∀ s₁ s₂ : SamplingPolicy X Y, IsNonRepeatingPolicy s₁ → IsNonRepeatingPolicy s₂ →
      ∀ Φ : (Fin (Fintype.card X) → Y) → ℝ,
        ∑ f ∈ F, Φ (obsValueSeq s₁ f) = ∑ f ∈ F, Φ (obsValueSeq s₂ f)) ↔
      IsCUP (F : Set (X → Y)) := by
  classical
  refine ⟨fun hNFL f₀ hf₀ π ↦ ?_, fun hF s₁ s₂ hs₁ hs₂ Φ ↦ by
    simpa using finset_weighted_sum_obsPhi_eq_of_isCUP F hF (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
      s₁ s₂ hs₁ hs₂ Φ⟩
  by_cases hne : Nonempty X
  · let σ₁ : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let σ₂ : Fin (Fintype.card X) ≃ X := σ₁.trans π⁻¹
    let Φ : (Fin (Fintype.card X) → Y) → ℝ := fun y ↦ if y = f₀ ∘ σ₁ then 1 else 0
    have heq := hNFL (permPolicy σ₁) (permPolicy σ₂)
      (isNonRepeatingPolicy_permPolicy σ₁) (isNonRepeatingPolicy_permPolicy σ₂) Φ
    have hsum1 : ∑ f ∈ F, Φ (obsValueSeq (permPolicy σ₁) f) = 1 := by
      rw [Finset.sum_eq_single f₀]
      · simp [Φ, obsValueSeq_permPolicy]
      · intro f _ hff₀; simp only [Φ, obsValueSeq_permPolicy]
        rw [ite_eq_right]; intro hc; apply hff₀; ext x; simpa using congrFun hc (σ₁.symm x)
      · exact fun hnot ↦ False.elim (hnot hf₀)
    obtain ⟨g, hgF, hgΦ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith :
      ∑ f ∈ F, Φ (obsValueSeq (permPolicy σ₂) f) ≠ 0)
    have hgy : obsValueSeq (permPolicy σ₂) g = f₀ ∘ σ₁ := by
      by_contra hne_y; simp [Φ, hne_y] at hgΦ
    rw [obsValueSeq_permPolicy] at hgy
    exact (show domainPermAct π f₀ = g from by
      ext x; simpa [domainPermAct_apply, σ₂] using (congrFun hgy (σ₁.symm (π x))).symm) ▸ hgF
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (domainPermAct π f₀) f₀]; exact hf₀

/-- Wolpert–Macready / Igel–Toussaint No Free Lunch theorem: all non-repeating sampling
policies have identical summed trace performance over `F` iff `IsCUP F`. -/
theorem traceNFL_iff_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] :
    (∀ s₁ s₂ : SamplingPolicy X Y, IsNonRepeatingPolicy s₁ → IsNonRepeatingPolicy s₂ →
      ∀ Φ : (Fin (Fintype.card X) → Y) → ℝ,
        ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₁ f) =
          ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₂ f)) ↔ IsCUP F := by
  have hset : ((Finset.univ.filter (· ∈ F) : Finset (X → Y)) : Set (X → Y)) = F := by ext f; simp
  have hiff := finsetTraceNFL_iff_isCUP (Finset.univ.filter (· ∈ F)); rwa [hset] at hiff

/-- Prefix of length `m ≤ Fintype.card X` of `obsValueSeq s f`. -/
def obsPrefix {X Y : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X Y) (f : X → Y) : Fin m → Y :=
  fun i ↦ obsValueSeq s f (Fin.castLE hm i)

/-- Unfolding of `Optimization.obsPrefix`. -/
theorem obsPrefix_def {X Y : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X Y) (f : X → Y) :
    obsPrefix hm s f = fun i ↦ obsValueSeq s f (Fin.castLE hm i) := rfl

/-- Pointwise evaluation of `obsPrefix`. -/
@[simp, grind =] theorem obsPrefix_apply {X Y : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : m ≤ Fintype.card X) (s : SamplingPolicy X Y) (f : X → Y) (i : Fin m) :
    obsPrefix hm s f i = obsValueSeq s f (Fin.castLE hm i) := rfl

/-- Budgeted `m`-step No Free Lunch invariance over an `IsCUP` class `F`. -/
theorem sum_obsPrefix_eq_of_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (hF : IsCUP F)
    {m : ℕ} (hm : m ≤ Fintype.card X)
    (s₁ s₂ : SamplingPolicy X Y) (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (Φ : (Fin m → Y) → ℝ) :
    ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsPrefix hm s₁ f) =
      ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsPrefix hm s₂ f) :=
  sum_obsPhi_eq_of_isCUP F hF s₁ s₂ hs₁ hs₂ (fun y ↦ Φ (fun i ↦ y (Fin.castLE hm i)))

/-- Uniform-average No Free Lunch invariance over a permutation-closed class `F` (under
extended real division by `|F|`). -/
theorem avg_obsPhi_eq_of_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (hF : IsCUP F)
    (s₁ s₂ : SamplingPolicy X Y) (hs₁ : IsNonRepeatingPolicy s₁) (hs₂ : IsNonRepeatingPolicy s₂)
    (Φ : (Fin (Fintype.card X) → Y) → ℝ) :
    (∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₁ f)) /
        ((Finset.univ.filter (· ∈ F)).card : ℝ) =
      (∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₂ f)) /
        ((Finset.univ.filter (· ∈ F)).card : ℝ) := by
  rw [sum_obsPhi_eq_of_isCUP F hF s₁ s₂ hs₁ hs₂ Φ]

/-- Whenever `¬ IsCUP F`, two non-repeating policies and a trace functional separate `F`. -/
theorem exists_sum_ne_of_not_isCUP {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (F : Set (X → Y)) [DecidablePred (· ∈ F)] (hnot : ¬ IsCUP F) :
    ∃ s₁ s₂ : SamplingPolicy X Y, IsNonRepeatingPolicy s₁ ∧ IsNonRepeatingPolicy s₂ ∧
      ∃ Φ : (Fin (Fintype.card X) → Y) → ℝ,
        ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₁ f) ≠
          ∑ f ∈ Finset.univ.filter (· ∈ F), Φ (obsValueSeq s₂ f) := by
  by_contra h; push Not at h; exact hnot ((traceNFL_iff_isCUP F).mp h)

end

end PermutationAndNFL

end Optimization
