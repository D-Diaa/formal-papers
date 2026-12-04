/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.Enumerative.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite-State Deterministic Transition Dynamic Programming

This module develops finite-state deterministic transition dynamic programming for enumerative
source coding over finite fixed-length word spaces, with all results proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Forward push-forward operator (`InformationTheory.dpAdvance`)**: pushes a state-count
   function `c : σ → ℕ` one step forward across a finite tracked state set `Q : Finset σ` and a
   finite step alphabet `A : Finset α` along a partial transition function
   `step : σ → α → Option σ`.
2. **Iterated dynamic programming tables (`InformationTheory.dpTable`)**: defines `T_m(s₀; t)`
   recursively from the indicator of the initial state `s₀`, together with zero/successor
   evaluations and vanishing off `Q` under state closure.
3. **Extended-run concatenation and exact path counting**: uses Lean's `List.foldlM` on
   `Option σ` directly for extended runs `v.foldlM step s₀`, proves state reachability in `Q`,
   the exact path-count bijection `dpTable_eq_card_filter_foldlM`, accepting-state summation
   `sum_dpTable_eq_card_filter`, and prefix-count identities
   `prefixCount_eq_sum_dpTable_of_suffix_iff`, `prefixCount_filter_foldlM_eq_zero`, and
   `prefixCount_filter_foldlM_eq_sum_dpTable`.
4. **Upper bounds, bit-width complexity, and concrete witnesses**: proves `dpTable_le_sum`,
   `sum_dpTable_le_card_pow`, `dpTable_le_card_pow`, `dpTable_le_one_of_card_le_one`,
   `clog_dpTable_succ_le_one_of_card_le_one`, `clog_dpTable_succ_le`, and
   `clog_dpTable_succ_le_log_add_one`, along with explicit positive and sharpness witnesses.

## Main definitions

* `InformationTheory.dpAdvance`: one-step forward push-forward of a state-count function across
  tracked states `Q` and step alphabet `A` along a partial transition function `step`.
* `InformationTheory.dpTable`: iterated dynamic programming table `T_m(s₀; t)` defined by
  iterating `dpAdvance` from the indicator of `s₀`.

## Main results

* `InformationTheory.dpAdvance_eq_sum_filter`, `InformationTheory.dpAdvance_add`,
  `InformationTheory.dpAdvance_congr`, `InformationTheory.dpAdvance_mono`,
  `InformationTheory.dpAdvance_eq_zero_of_notMem`, `InformationTheory.dpTable_zero`,
  `InformationTheory.dpTable_succ`, `InformationTheory.dpTable_eq_zero_of_notMem`: structural and
  closure properties of `dpAdvance` and `dpTable`.
* `InformationTheory.foldlM_step_append`, `InformationTheory.foldlM_step_append_eq_some_iff`,
  `InformationTheory.foldlM_step_append_singleton_eq_some_iff`,
  `InformationTheory.foldlM_step_mem`,
  `InformationTheory.foldlM_step_mem_of_mem_finsetWordsOfLength`: concatenation and reachability
  laws for partial finite-state runs.
* `InformationTheory.dpTable_eq_card_filter_foldlM`,
  `InformationTheory.sum_dpTable_eq_card_filter`,
  `InformationTheory.prefixCount_eq_sum_dpTable_of_suffix_iff`,
  `InformationTheory.prefixCount_filter_foldlM_eq_zero`,
  `InformationTheory.prefixCount_filter_foldlM_eq_sum_dpTable`: exact path-count bijection and
  enumerative prefix-count identities.
* `InformationTheory.dpTable_le_sum`, `InformationTheory.sum_dpTable_le_card_pow`,
  `InformationTheory.dpTable_le_card_pow`, `InformationTheory.dpTable_le_one_of_card_le_one`,
  `InformationTheory.clog_dpTable_succ_le_one_of_card_le_one`,
  `InformationTheory.clog_dpTable_succ_le`,
  `InformationTheory.clog_dpTable_succ_le_log_add_one`: cardinality and bit-width bounds.
* `InformationTheory.dpTable_noOneOne_witness`, `InformationTheory.dpTable_nonClosed_witness`,
  `InformationTheory.clog_dpTable_succ_le_empty_witness`,
  `InformationTheory.prefixCount_filter_foldlM_bad_letter_witness`: concrete positive and
  hypothesis-sharpness witnesses.

## References

* T. M. Cover, *Enumerative source encoding*, IEEE Trans. Inform. Theory **19** (1973), no. 1,
  73–77, `doi:10.1109/TIT.1973.1054929`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, `doi:10.1002/047174882x`, `ISBN 978-0-471-24195-9`.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, `ISBN 978-0-521-19681-9`.
-/

public section

namespace InformationTheory

section TransitionDPDefs

variable {σ α : Type*}

/-- One-step forward push-forward of a state count function `c : σ → ℕ` across the tracked
state set `Q : Finset σ` and step alphabet `A : Finset α` along a partial transition map
`step : σ → α → Option σ`. -/
@[expose] def dpAdvance [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (c : σ → ℕ) (t : σ) : ℕ :=
  ∑ s ∈ Q, ∑ a ∈ A, if step s a = some t then c s else 0

/-- Definitional unfolding of `InformationTheory.dpAdvance`. -/
lemma dpAdvance_def [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (c : σ → ℕ) (t : σ) :
    dpAdvance Q A step c t = ∑ s ∈ Q, ∑ a ∈ A, if step s a = some t then c s else 0 := rfl

/-- Filtered-sum characterization of `InformationTheory.dpAdvance` summing `c s` over transitions
`(s, a) ∈ Q × A` satisfying `step s a = some t`. -/
lemma dpAdvance_eq_sum_filter [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (c : σ → ℕ) (t : σ) :
    dpAdvance Q A step c t =
      ∑ s ∈ Q, ∑ _a ∈ A.filter (fun a ↦ step s a = some t), c s := by
  simp only [dpAdvance_def, Finset.sum_filter]

/-- Pushing forward across an empty tracked state set `Q = ∅` gives `0`. -/
@[simp, grind =] lemma dpAdvance_empty_states [DecidableEq σ] (A : Finset α)
    (step : σ → α → Option σ) (c : σ → ℕ) (t : σ) :
    dpAdvance ∅ A step c t = 0 := by
  simp only [dpAdvance_def, Finset.sum_empty]

/-- Pushing forward across an empty step alphabet `A = ∅` gives `0`. -/
@[simp, grind =] lemma dpAdvance_empty_alphabet [DecidableEq σ] (Q : Finset σ)
    (step : σ → α → Option σ) (c : σ → ℕ) (t : σ) :
    dpAdvance Q ∅ step c t = 0 := by
  simp only [dpAdvance_def, Finset.sum_empty, Finset.sum_const_zero]

/-- Pushing forward the identically zero state count function yields `0`. -/
@[simp, grind =] lemma dpAdvance_zero [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (t : σ) :
    dpAdvance Q A step 0 t = 0 := by
  simp only [dpAdvance_def, Pi.zero_apply, ite_self, Finset.sum_const_zero]

/-- Pushing forward the constant-zero function `fun _ ↦ 0` yields `0`. -/
@[simp, grind =] lemma dpAdvance_const_zero [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (t : σ) :
    dpAdvance Q A step (fun _ ↦ 0) t = 0 :=
  dpAdvance_zero Q A step t

/-- Additivity of `InformationTheory.dpAdvance` with respect to pointwise sums of state counts. -/
lemma dpAdvance_add [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (c₁ c₂ : σ → ℕ) (t : σ) :
    dpAdvance Q A step (fun s ↦ c₁ s + c₂ s) t =
      dpAdvance Q A step c₁ t + dpAdvance Q A step c₂ t := by
  simp only [dpAdvance_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

/-- Congruence of `InformationTheory.dpAdvance` with respect to transition values on `Q × A`
and state counts on `Q`. -/
lemma dpAdvance_congr [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step₁ step₂ : σ → α → Option σ} {c₁ c₂ : σ → ℕ} {t : σ}
    (hstep : ∀ s ∈ Q, ∀ a ∈ A, step₁ s a = step₂ s a)
    (hc : ∀ s ∈ Q, c₁ s = c₂ s) :
    dpAdvance Q A step₁ c₁ t = dpAdvance Q A step₂ c₂ t := by
  simp only [dpAdvance_def]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  rw [hstep s hs a ha, hc s hs]

/-- Monotonicity of `InformationTheory.dpAdvance` in the state count function on `Q`. -/
lemma dpAdvance_mono [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ} {c₁ c₂ : σ → ℕ} (hc : ∀ s ∈ Q, c₁ s ≤ c₂ s) (t : σ) :
    dpAdvance Q A step c₁ t ≤ dpAdvance Q A step c₂ t := by
  simp only [dpAdvance_def]
  refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs
  · exact hc s hs
  · exact le_rfl

/-- Under state closure on `Q`, `InformationTheory.dpAdvance` vanishes at every state `t ∉ Q`. -/
lemma dpAdvance_eq_zero_of_notMem [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ u, step s a = some u → u ∈ Q)
    (c : σ → ℕ) {t : σ} (ht : t ∉ Q) :
    dpAdvance Q A step c t = 0 := by
  simp only [dpAdvance_def]
  refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun a ha ↦ ?_
  split_ifs with h
  · exact absurd (hclosed s hs a ha t h) ht
  · rfl

/-- Iterated transition dynamic programming table `T_m(s₀; t)`: `T_0(s₀; t)` is the indicator
`1` at `t = s₀` and `0` elsewhere, and `T_{m+1}(s₀; ·) = dpAdvance Q A step (T_m(s₀; ·))`. -/
@[expose] def dpTable [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (s₀ : σ) : ℕ → σ → ℕ
  | 0, t => if t = s₀ then 1 else 0
  | m + 1, t => dpAdvance Q A step (dpTable Q A step s₀ m) t

/-- Definitional unfolding of `InformationTheory.dpTable`. -/
lemma dpTable_def [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (s₀ : σ) (m : ℕ) (t : σ) :
    dpTable Q A step s₀ m t = match m with
      | 0 => if t = s₀ then 1 else 0
      | k + 1 => dpAdvance Q A step (dpTable Q A step s₀ k) t := by
  cases m <;> rfl

/-- Step-`0` dynamic programming table evaluates to `1` at `s₀` and `0` elsewhere. -/
@[simp, grind =] lemma dpTable_zero [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (s₀ t : σ) :
    dpTable Q A step s₀ 0 t = if t = s₀ then 1 else 0 := rfl

/-- One-step push-forward recurrence for `InformationTheory.dpTable`. -/
lemma dpTable_succ [DecidableEq σ] (Q : Finset σ) (A : Finset α)
    (step : σ → α → Option σ) (s₀ : σ) (m : ℕ) (t : σ) :
    dpTable Q A step s₀ (m + 1) t = dpAdvance Q A step (dpTable Q A step s₀ m) t := rfl

/-- Under state closure on `Q` and `s₀ ∈ Q`, `InformationTheory.dpTable` vanishes off `Q`. -/
lemma dpTable_eq_zero_of_notMem [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (m : ℕ) {t : σ} (ht : t ∉ Q) :
    dpTable Q A step s₀ m t = 0 := by
  cases m with
  | zero =>
    simp only [dpTable_zero, ite_eq_right_iff]
    rintro rfl
    exact absurd hs₀ ht
  | succ m =>
    rw [dpTable_succ]
    exact dpAdvance_eq_zero_of_notMem hclosed _ ht

end TransitionDPDefs

section TransitionPaths

variable {σ α : Type*}

/-- Extended runs under `List.foldlM` on `Option σ` satisfy the concatenation law. -/
lemma foldlM_step_append (step : σ → α → Option σ) (s₀ : σ) (u v : List α) :
    (u ++ v).foldlM step s₀ = u.foldlM step s₀ >>= v.foldlM step :=
  List.foldlM_append

/-- If a prefix `u` rejects (`u.foldlM step s₀ = none`), then every extension `u ++ v` also
rejects. -/
lemma foldlM_step_append_of_none {step : σ → α → Option σ} {s₀ : σ} {u : List α}
    (hu : u.foldlM step s₀ = none) (v : List α) :
    (u ++ v).foldlM step s₀ = none := by
  rw [foldlM_step_append, hu]
  rfl

/-- If a prefix `u` reaches state `s`, then the extended run on `u ++ v` equals the run on `v`
starting from `s`. -/
lemma foldlM_step_append_of_some {step : σ → α → Option σ} {s₀ s : σ} {u : List α}
    (hu : u.foldlM step s₀ = some s) (v : List α) :
    (u ++ v).foldlM step s₀ = v.foldlM step s := by
  rw [foldlM_step_append, hu]
  rfl

/-- A concatenated word `u ++ v` reaches `t` from `s₀` if and only if `u` reaches some
intermediate state `s` from which `v` reaches `t`. -/
lemma foldlM_step_append_eq_some_iff {step : σ → α → Option σ} {s₀ t : σ} {u v : List α} :
    (u ++ v).foldlM step s₀ = some t ↔
      ∃ s, u.foldlM step s₀ = some s ∧ v.foldlM step s = some t := by
  rw [foldlM_step_append]
  cases hu : u.foldlM step s₀ with
  | none => simp
  | some s => simp

/-- A snoc-extended word `u ++ [a]` reaches `t` from `s₀` if and only if `u` reaches some
intermediate state `s` with `step s a = some t`. -/
lemma foldlM_step_append_singleton_eq_some_iff {step : σ → α → Option σ} {s₀ t : σ}
    {u : List α} {a : α} :
    (u ++ [a]).foldlM step s₀ = some t ↔
      ∃ s, u.foldlM step s₀ = some s ∧ step s a = some t := by
  simpa only [List.foldlM_cons, List.foldlM_nil, bind_pure] using
    (foldlM_step_append_eq_some_iff (step := step) (s₀ := s₀) (t := t) (u := u) (v := [a]))

/-- Under state closure on `Q`, any run starting in `Q` along a word whose letters belong to `A`
remains in `Q` whenever defined. -/
lemma foldlM_step_mem {Q : Finset σ} {A : Finset α} {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) {v : List α} (hv : ∀ a ∈ v, a ∈ A) {t : σ}
    (ht : v.foldlM step s₀ = some t) : t ∈ Q := by
  induction v generalizing s₀ with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at ht
    rwa [← ht]
  | cons a v ih =>
    rw [List.foldlM_cons] at ht
    cases hstep : step s₀ a with
    | none => simp [hstep] at ht
    | some s₁ =>
      simp only [hstep] at ht
      exact ih (hclosed s₀ hs₀ a (hv a List.mem_cons_self) s₁ hstep)
        (fun b hb ↦ hv b (List.mem_cons_of_mem a hb)) ht

/-- Under state closure on `Q`, any state reached from `s₀ ∈ Q` by a word in
`List.finsetWordsOfLength A m` belongs to `Q`. -/
lemma foldlM_step_mem_of_mem_finsetWordsOfLength [DecidableEq α]
    {Q : Finset σ} {A : Finset α} {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) {m : ℕ} {v : List α}
    (hv : v ∈ List.finsetWordsOfLength A m) {t : σ}
    (ht : v.foldlM step s₀ = some t) : t ∈ Q :=
  foldlM_step_mem hclosed hs₀ (fun _ ha ↦ List.mem_of_mem_of_mem_finsetWordsOfLength hv ha) ht

end TransitionPaths

section TransitionCounting

variable {σ α : Type*}

/-- Under state closure on `Q` and `s₀ ∈ Q`, `dpTable Q A step s₀ m t` equals the number of
length-`m` words over `A` whose run from `s₀` reaches `t`. -/
theorem dpTable_eq_card_filter_foldlM [DecidableEq σ] [DecidableEq α]
    {Q : Finset σ} {A : Finset α} {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (m : ℕ) (t : σ) :
    dpTable Q A step s₀ m t =
      ((List.finsetWordsOfLength A m).filter fun v ↦ v.foldlM step s₀ = some t).card := by
  induction m generalizing t with
  | zero =>
    rw [dpTable_zero, List.finsetWordsOfLength_zero]
    by_cases hts : t = s₀
    · subst hts
      simp only [↓reduceIte, List.foldlM_nil, pure, Finset.filter_singleton,
        Finset.card_singleton]
    · simp only [hts, ↓reduceIte, List.foldlM_nil, pure, Option.some.injEq,
        Finset.filter_singleton, Ne.symm hts, Finset.card_empty]
  | succ m ih =>
    -- Step 1: Decompose length-(m + 1) words reaching `t` by penultimate state `s ∈ Q` and last
    -- letter `a ∈ A`.
    have hdecomp :
        (List.finsetWordsOfLength A (m + 1)).filter (fun v ↦ v.foldlM step s₀ = some t) =
          Q.biUnion fun s ↦
            (A.filter fun a ↦ step s a = some t).biUnion fun a ↦
              ((List.finsetWordsOfLength A m).filter
                fun u ↦ u.foldlM step s₀ = some s).image (· ++ [a]) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hv, hfold⟩
        rw [List.finsetWordsOfLength_succ, Finset.mem_biUnion] at hv
        obtain ⟨u, hu, hua⟩ := hv
        rw [Finset.mem_image] at hua
        obtain ⟨a, ha, rfl⟩ := hua
        obtain ⟨s, hus, hsa⟩ := foldlM_step_append_singleton_eq_some_iff.mp hfold
        have hsQ : s ∈ Q := foldlM_step_mem_of_mem_finsetWordsOfLength hclosed hs₀ hu hus
        exact ⟨s, hsQ, a, ⟨ha, hsa⟩, u, ⟨hu, hus⟩, rfl⟩
      · rintro ⟨s, _, a, ⟨ha, hsa⟩, u, ⟨hu, hus⟩, rfl⟩
        refine ⟨?_, foldlM_step_append_singleton_eq_some_iff.mpr ⟨s, hus, hsa⟩⟩
        rw [List.finsetWordsOfLength_succ, Finset.mem_biUnion]
        exact ⟨u, hu, Finset.mem_image_of_mem _ ha⟩
    -- Step 2: Establish pairwise disjointness across penultimate states `s` and last letters `a`.
    have hdisjQ :
        (↑Q : Set σ).PairwiseDisjoint fun s ↦
          (A.filter fun a ↦ step s a = some t).biUnion fun a ↦
            ((List.finsetWordsOfLength A m).filter
              fun u ↦ u.foldlM step s₀ = some s).image (· ++ [a]) := by
      intro s₁ _ s₂ _ hsne
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hv₁ hv₂
      obtain ⟨a₁, _, u₁, ⟨_, hu₁⟩, rfl⟩ := hv₁
      obtain ⟨a₂, _, u₂, ⟨_, hu₂⟩, hu⟩ := hv₂
      have hu_eq : u₂ = u₁ := (List.append_singleton_inj.mp hu).1
      rw [hu_eq, hu₁, Option.some.injEq] at hu₂
      exact hsne hu₂
    have hdisjA :
        ∀ s ∈ Q,
          (↑(A.filter fun a ↦ step s a = some t) : Set α).PairwiseDisjoint fun a ↦
            ((List.finsetWordsOfLength A m).filter
              fun u ↦ u.foldlM step s₀ = some s).image (· ++ [a]) := by
      intro s _ a₁ _ a₂ _ hane
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      simp only [Finset.mem_image] at hv₁ hv₂
      obtain ⟨u₁, _, rfl⟩ := hv₁
      obtain ⟨u₂, _, hu⟩ := hv₂
      exact hane (List.append_singleton_inj.mp hu).2.symm
    have hinj : ∀ a : α, Function.Injective (fun u : List α ↦ u ++ [a]) :=
      fun a u₁ u₂ h ↦ (List.append_singleton_inj.mp h).1
    -- Step 3: Count fibers via `Finset.card_biUnion` and apply the induction hypothesis.
    rw [dpTable_succ, dpAdvance_eq_sum_filter, hdecomp, Finset.card_biUnion hdisjQ]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.card_biUnion (hdisjA s hs)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_image_of_injective _ (hinj a), ih s]

/-- Under state closure on `Q` and `s₀ ∈ Q`, summing `dpTable Q A step s₀ m t` over `t ∈ F`
counts length-`m` words over `A` reaching a state in `F` from `s₀`. -/
theorem sum_dpTable_eq_card_filter [DecidableEq σ] [DecidableEq α]
    {Q : Finset σ} {A : Finset α} {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (F : Finset σ) (m : ℕ) :
    ∑ t ∈ F, dpTable Q A step s₀ m t =
      ((List.finsetWordsOfLength A m).filter fun v ↦ ∃ t ∈ F, v.foldlM step s₀ = some t).card := by
  have hpart :
      (List.finsetWordsOfLength A m).filter (fun v ↦ ∃ t ∈ F, v.foldlM step s₀ = some t) =
        F.biUnion fun t ↦
          (List.finsetWordsOfLength A m).filter fun v ↦ v.foldlM step s₀ = some t := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hv, t, htF, hfold⟩ ↦ ⟨t, htF, hv, hfold⟩,
      fun ⟨t, htF, hv, hfold⟩ ↦ ⟨hv, t, htF, hfold⟩⟩
  have hdisj :
      (↑F : Set σ).PairwiseDisjoint fun t ↦
        (List.finsetWordsOfLength A m).filter fun v ↦ v.foldlM step s₀ = some t := by
    intro t₁ _ t₂ _ htne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    simp only [Finset.mem_filter] at hv₁ hv₂
    rw [hv₁.2, Option.some.injEq] at hv₂
    exact htne hv₂.2
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun t _ ↦ dpTable_eq_card_filter_foldlM hclosed hs₀ m t

/-- If valid length-`(n - p.length)` suffixes `v` of `p` in `S ⊆ List.finsetWordsOfLength A n`
match runs from `s₀` into `F`, then `prefixCount S p` equals the sum of
`dpTable Q A step s₀ (n - p.length) t` over `t ∈ F`. -/
theorem prefixCount_eq_sum_dpTable_of_suffix_iff [DecidableEq σ] [DecidableEq α]
    {Q : Finset σ} {A : Finset α} {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) {p : List α} (hp : p.length ≤ n) (F : Finset σ)
    (hsuf : ∀ v ∈ List.finsetWordsOfLength A (n - p.length),
      p ++ v ∈ S ↔ ∃ t ∈ F, v.foldlM step s₀ = some t) :
    prefixCount S p = ∑ t ∈ F, dpTable Q A step s₀ (n - p.length) t := by
  rw [prefixCount_eq_card_filter_append hS hp, Finset.filter_congr hsuf,
    sum_dpTable_eq_card_filter hclosed hs₀ F (n - p.length)]

/-- When `S` consists of length-`n` words over `A` whose run from `q₀` lands in `F`, any prefix
`p` on which the run from `q₀` fails (`none`) has prefix count `0`. -/
theorem prefixCount_filter_foldlM_eq_zero [DecidableEq σ] [DecidableEq α]
    {A : Finset α} {step : σ → α → Option σ} {q₀ : σ} {F : Finset σ}
    {n : ℕ} {p : List α} (hp_none : p.foldlM step q₀ = none) :
    prefixCount
      ((List.finsetWordsOfLength A n).filter fun w ↦ ∃ t ∈ F, w.foldlM step q₀ = some t) p = 0 := by
  rw [prefixCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpre
  rw [Finset.mem_filter] at hw
  rcases hpre with ⟨v, rfl⟩
  rcases hw.2 with ⟨t, _, hfold⟩
  rw [foldlM_step_append_of_none hp_none v] at hfold
  cases hfold

/-- When `S` consists of length-`n` words over `A` whose run from `q₀ ∈ Q` lands in `F`, for any
prefix `p` over `A` of length at most `n` reaching `s₀`, `prefixCount S p` equals the sum of
`dpTable Q A step s₀ (n - p.length) t` over `t ∈ F`. -/
theorem prefixCount_filter_foldlM_eq_sum_dpTable [DecidableEq σ] [DecidableEq α]
    {Q : Finset σ} {A : Finset α} {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {q₀ s₀ : σ} (hq₀ : q₀ ∈ Q) (F : Finset σ) {n : ℕ} {p : List α}
    (hpA : ∀ a ∈ p, a ∈ A) (hp : p.length ≤ n) (hp_some : p.foldlM step q₀ = some s₀) :
    prefixCount
      ((List.finsetWordsOfLength A n).filter fun w ↦ ∃ t ∈ F, w.foldlM step q₀ = some t) p =
      ∑ t ∈ F, dpTable Q A step s₀ (n - p.length) t := by
  have hs₀ : s₀ ∈ Q := foldlM_step_mem hclosed hq₀ hpA hp_some
  refine prefixCount_eq_sum_dpTable_of_suffix_iff hclosed hs₀ (Finset.filter_subset _ _) hp F ?_
  intro v hv
  have hp_mem : p ∈ List.finsetWordsOfLength A p.length :=
    List.mem_finsetWordsOfLength.mpr ⟨rfl, hpA⟩
  have hpv_len : p.length + (n - p.length) = n := Nat.add_sub_of_le hp
  have hpv_mem : p ++ v ∈ List.finsetWordsOfLength A n := by
    rw [← hpv_len]
    exact List.append_mem_finsetWordsOfLength hp_mem hv
  simp only [Finset.mem_filter, hpv_mem, true_and, foldlM_step_append_of_some hp_some v]

end TransitionCounting

section ComplexityBounds

variable {σ α : Type*}

/-- Under state closure on `Q` and `s₀ ∈ Q`, every table cell `dpTable Q A step s₀ m t` is at
most the total count summed over `Q`. -/
lemma dpTable_le_sum [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (m : ℕ) (t : σ) :
    dpTable Q A step s₀ m t ≤ ∑ u ∈ Q, dpTable Q A step s₀ m u := by
  by_cases ht : t ∈ Q
  · exact Finset.single_le_sum (fun u _ ↦ Nat.zero_le _) ht
  · rw [dpTable_eq_zero_of_notMem hclosed hs₀ m ht]
    exact Nat.zero_le _

/-- Under state closure on `Q` and `s₀ ∈ Q`, the total state count across `Q` at step `m` is at
most `A.card ^ m`. -/
theorem sum_dpTable_le_card_pow [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (m : ℕ) :
    ∑ u ∈ Q, dpTable Q A step s₀ m u ≤ A.card ^ m := by
  induction m with
  | zero =>
    simp only [dpTable_zero, Finset.sum_ite_eq', hs₀, ↓reduceIte, pow_zero, le_rfl]
  | succ m ih =>
    simp only [dpTable_succ, dpAdvance_def]
    rw [Finset.sum_comm]
    have hstep_le :
        ∀ s ∈ Q,
          (∑ u ∈ Q, ∑ a ∈ A, if step s a = some u then dpTable Q A step s₀ m s else 0) ≤
            A.card * dpTable Q A step s₀ m s := by
      intro s hs
      rw [Finset.sum_comm]
      have hinner :
          ∀ a ∈ A,
            (∑ u ∈ Q, if step s a = some u then dpTable Q A step s₀ m s else 0) ≤
              dpTable Q A step s₀ m s := by
        intro a ha
        cases hsa : step s a with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
        | some v =>
          have hvQ : v ∈ Q := hclosed s hs a ha v hsa
          simp only [Option.some.injEq, Finset.sum_ite_eq, hvQ, ↓reduceIte, le_rfl]
      calc
        ∑ a ∈ A, ∑ u ∈ Q, (if step s a = some u then dpTable Q A step s₀ m s else 0)
            ≤ ∑ _a ∈ A, dpTable Q A step s₀ m s := Finset.sum_le_sum hinner
        _ = A.card * dpTable Q A step s₀ m s := Finset.sum_const_nat (fun _ _ ↦ rfl)
    calc
      ∑ s ∈ Q, ∑ u ∈ Q, ∑ a ∈ A, (if step s a = some u then dpTable Q A step s₀ m s else 0)
          ≤ ∑ s ∈ Q, A.card * dpTable Q A step s₀ m s := Finset.sum_le_sum hstep_le
      _ = A.card * ∑ s ∈ Q, dpTable Q A step s₀ m s := (Finset.mul_sum _ _ _).symm
      _ ≤ A.card * A.card ^ m := Nat.mul_le_mul_left _ ih
      _ = A.card ^ (m + 1) := (pow_succ' A.card m).symm

/-- Under state closure on `Q` and `s₀ ∈ Q`, every table entry at step `m` is at most
`A.card ^ m`. -/
theorem dpTable_le_card_pow [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (m : ℕ) (t : σ) :
    dpTable Q A step s₀ m t ≤ A.card ^ m :=
  (dpTable_le_sum hclosed hs₀ m t).trans (sum_dpTable_le_card_pow hclosed hs₀ m)

/-- When `A.card ≤ 1`, every entry of `dpTable` is at most `1`. -/
theorem dpTable_le_one_of_card_le_one [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (hA : A.card ≤ 1) (m : ℕ) (t : σ) :
    dpTable Q A step s₀ m t ≤ 1 := by
  have hpow : A.card ^ m ≤ 1 := by
    simpa only [one_pow] using Nat.pow_le_pow_left hA m
  exact (dpTable_le_card_pow hclosed hs₀ m t).trans hpow

/-- When `A.card ≤ 1`, every table entry fits in at most `1` bit. -/
theorem clog_dpTable_succ_le_one_of_card_le_one [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (hA : A.card ≤ 1) (m : ℕ) (t : σ) :
    Nat.clog 2 (dpTable Q A step s₀ m t + 1) ≤ 1 := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, pow_one]
  exact Nat.succ_le_succ (dpTable_le_one_of_card_le_one hclosed hs₀ hA m t)

/-- For a nonempty step alphabet `A` (`0 < A.card`) and `m ≤ n`, the bit width of every
entry `dpTable Q A step s₀ m t` is at most `Nat.clog 2 (A.card ^ n + 1)`. -/
theorem clog_dpTable_succ_le [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (hA : 0 < A.card) {m n : ℕ} (hmn : m ≤ n) (t : σ) :
    Nat.clog 2 (dpTable Q A step s₀ m t + 1) ≤ Nat.clog 2 (A.card ^ n + 1) := by
  refine Nat.clog_mono_right 2 (Nat.succ_le_succ ?_)
  exact (dpTable_le_card_pow hclosed hs₀ m t).trans (Nat.pow_le_pow_right hA hmn)

/-- For `2 ≤ A.card` and `m ≤ n`, the bit width `Nat.clog 2 (dpTable Q A step s₀ m t + 1)`
is bounded by `Nat.log 2 (A.card ^ n) + 1`. -/
theorem clog_dpTable_succ_le_log_add_one [DecidableEq σ] {Q : Finset σ} {A : Finset α}
    {step : σ → α → Option σ}
    (hclosed : ∀ s ∈ Q, ∀ a ∈ A, ∀ t, step s a = some t → t ∈ Q)
    {s₀ : σ} (hs₀ : s₀ ∈ Q) (hA : 2 ≤ A.card) {m n : ℕ} (hmn : m ≤ n) (t : σ) :
    Nat.clog 2 (dpTable Q A step s₀ m t + 1) ≤ Nat.log 2 (A.card ^ n) + 1 := by
  have hclog := clog_dpTable_succ_le hclosed hs₀ (by omega) hmn t
  have hlt : A.card ^ n < 2 ^ (Nat.log 2 (A.card ^ n) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (A.card ^ n)
  exact hclog.trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hlt)

end ComplexityBounds

section Witnesses

/-- Positive transition-DP witness for the length-`3` binary no-`11` constraint over `Fin 2`. -/
theorem dpTable_noOneOne_witness :
    let Q : Finset (Fin 2) := Finset.univ
    let A : Finset (Fin 2) := Finset.univ
    let step : Fin 2 → Fin 2 → Option (Fin 2) :=
      fun s a ↦ if s = 1 ∧ a = 1 then none else some a
    let S : Finset (List (Fin 2)) :=
      (List.finsetWordsOfLength A 3).filter fun w ↦ ∃ t ∈ Q, w.foldlM step 0 = some t
    dpTable Q A step 0 3 0 = 3 ∧
      dpTable Q A step 0 3 1 = 2 ∧
      S.card = 5 ∧
      ([1] : List (Fin 2)).foldlM step 0 = some 1 ∧
      dpTable Q A step 1 2 0 = 1 ∧
      dpTable Q A step 1 2 1 = 1 ∧
      prefixCount S [1] = 2 ∧
      ([1, 1] : List (Fin 2)).foldlM step 0 = none ∧
      prefixCount S [1, 1] = 0 := by
  decide

/-- Sharpness witness showing state closure on `Q` cannot be dropped in
`dpTable_eq_card_filter_foldlM`: for `Q = {0, 1} ⊂ ℤ`, `A = {-1, 1}`, and
`step s a = some (s + a)`, state closure fails at `(0, -1)` and `dpTable Q A step 0 2 0 = 1`
strictly undercounts the `2` length-`2` walks `[1, -1]` and `[-1, 1]` from `0` to `0`. -/
theorem dpTable_nonClosed_witness :
    let Q : Finset ℤ := {0, 1}
    let A : Finset ℤ := {-1, 1}
    let step : ℤ → ℤ → Option ℤ := fun s a ↦ some (s + a)
    (0 : ℤ) ∈ Q ∧
      step 0 (-1) = some (-1) ∧
      (-1 : ℤ) ∉ Q ∧
      dpTable Q A step 0 2 0 = 1 ∧
      ((List.finsetWordsOfLength A 2).filter fun v ↦ v.foldlM step 0 = some 0).card = 2 ∧
      dpTable Q A step 0 2 0 ≠
        ((List.finsetWordsOfLength A 2).filter fun v ↦ v.foldlM step 0 = some 0).card := by
  decide

/-- Sharpness witness showing the nonemptiness guard `0 < A.card` cannot be dropped in
`clog_dpTable_succ_le` when `m = 0 < 1 = n`. -/
theorem clog_dpTable_succ_le_empty_witness :
    let Q : Finset (Fin 1) := {0}
    let A : Finset (Fin 1) := ∅
    let step : Fin 1 → Fin 1 → Option (Fin 1) := fun _ _ ↦ none
    (0 : Fin 1) ∈ Q ∧
      Nat.clog 2 (dpTable Q A step 0 0 0 + 1) = 1 ∧
      Nat.clog 2 (A.card ^ 1 + 1) = 0 := by
  decide

/-- Sharpness witness showing `∀ a ∈ p, a ∈ A` cannot be dropped in
`prefixCount_filter_foldlM_eq_sum_dpTable`. -/
theorem prefixCount_filter_foldlM_bad_letter_witness :
    let Q : Finset (Fin 2) := {0}
    let A : Finset (Fin 2) := {0}
    let F : Finset (Fin 2) := {0}
    let step : Fin 2 → Fin 2 → Option (Fin 2) := fun _ _ ↦ some 0
    let S : Finset (List (Fin 2)) :=
      (List.finsetWordsOfLength A 1).filter fun w ↦ ∃ t ∈ F, w.foldlM step 0 = some t
    (0 : Fin 2) ∈ Q ∧
      ([1] : List (Fin 2)).foldlM step 0 = some 0 ∧
      prefixCount S [1] = 0 ∧
      ∑ t ∈ F, dpTable Q A step 0 (1 - ([1] : List (Fin 2)).length) t = 1 := by
  decide

end Witnesses

end InformationTheory
