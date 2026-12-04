/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Temporal.Monitorability
public import PaperLib.Logic.Temporal.Syntax
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

/-!
# Deterministic Rabin Automata, Omega-Regular Languages, and Co-Safety Languages

This module develops deterministic Rabin automata (`DRA`) over infinite words `ℕ → α`,
omega-regular languages, and the prefix theory of co-safety languages on top of Mathlib's
`DFA`, `InformationTheory.IsPrefixFree`, `Filter.atTop`, and
`LTL.{take,IsGoodPrefix,IsCoSafetyProperty}` under standard Lean axioms.

## Main definitions

* `Computability.DRA`: deterministic Rabin automaton over input alphabet `α` and state space `Q`.
* `Computability.DRA.draEvalFrom`, `Computability.DRA.draRun`,
  `Computability.DRA.infOftenStates`: finite-word evaluation, infinite runs, and infinitely often
  visited states.
* `Computability.DRA.IsDRAAcceptingRun`, `Computability.DRA.DRAAccepts`,
  `Computability.DRA.draLanguage`: Rabin acceptance condition and recognized omega-language.
* `Computability.DRA.draReindex`: transport of a `DRA` along a bijection of state spaces.
* `Computability.IsOmegaRegular`: omega-regularity via finite-state deterministic Rabin automata.
* `Computability.IsPrefixOfWord`, `Computability.goodPrefixes`,
  `Computability.IsMinimalGoodPrefix`, `Computability.minimalGoodPrefixes`,
  `Computability.coSafetyExtension`: finite-prefix relations and co-safety extensions.
* `Computability.reachabilityDRA`, `Computability.reachabilityPrefixDFA`: two-state DRA and
  three-state minimal-good-prefix DFA for reachability languages `{w | ∃ n, w n ∈ T}`.

## Main results

* `Computability.DRA.isDRAAcceptingRun_iff_infOften`,
  `Computability.DRA.draAccepts_iff_infOftenStates`: finite-state equivalence between Rabin
  acceptance and the infinitely-often visited state set `infOftenStates`.
* `Computability.DRA.isDRAAcceptingRun_shift_iff`, `Computability.DRA.isDRAAcceptingRun_congr`,
  `Computability.DRA.draAccepts_of_eventually_eq`, `Computability.DRA.draLanguage_reindex`:
  shift invariance, eventual-tail invariance, and reindexing invariance.
* `Computability.isOmegaRegular_iff_exists_fintype_dra`, `Computability.IsOmegaRegular.of_dra`:
  universe-independent finite-state characterization of `IsOmegaRegular`.
* `Computability.isPrefixFree_minimalGoodPrefixes`,
  `Computability.exists_minimalGoodPrefix_of_isGoodPrefix`,
  `Computability.coSafetyExtension_minimalGoodPrefixes_eq`,
  `Computability.isCoSafetyProperty_iff_eq_coSafetyExtension_minimalGoodPrefixes`,
  `Computability.isCoSafetyProperty_coSafetyExtension`,
  `Computability.minimalGoodPrefixes_eq_of_coSafetyExtension_eq`: prefix-freeness and
  characterization of co-safety languages via minimal good prefixes.
* `Computability.draLanguage_reachabilityDRA`, `Computability.isOmegaRegular_eventually`,
  `Computability.isCoSafetyProperty_eventually`,
  `Computability.accepts_reachabilityPrefixDFA_eq_minimalGoodPrefixes`,
  `Computability.exists_nontrivial_dra_accepts_and_not_accepts`: correctness of the reachability
  DRA and minimal-good-prefix DFA and non-degenerate witness.

## References

* M. O. Rabin, *Decidability of second-order theories and automata on infinite trees*,
  Trans. Amer. Math. Soc. **141** (1969), 1–35, doi:10.1090/s0002-9947-1969-0246760-1.
* W. Thomas, *Automata on Infinite Objects*, in *Handbook of Theoretical Computer Science,
  Volume B*, Elsevier, 1990, 133–191, doi:10.1016/b978-0-444-88074-1.50009-3.
* O. Kupferman and M. Y. Vardi, *Model checking of safety properties*,
  Formal Methods in System Design **19** (2001), 291–314, doi:10.1023/A:1011254632723.
* E. Grädel, W. Thomas, and T. Wilke (eds.), *Automata, Logics, and Infinite Games: A Guide to
  Current Research*, Lecture Notes in Computer Science **2500**, Springer, 2002,
  doi:10.1007/3-540-36387-4.
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008,
  ISBN 978-0-262-02649-9, Zbl 1179.68076.

## Tags

deterministic Rabin automaton, omega-regular language, co-safety language, minimal good prefix
-/

public section

universe u v w

namespace Computability

/-! ### Deterministic Rabin Automata -/

/-- A deterministic Rabin automaton (DRA) over input alphabet `α` and state space `Q`.
Each pair `(L, K) ∈ acc` requires `L` to be visited only finitely often and `K` to be
visited infinitely often. -/
@[ext]
structure DRA (α : Type u) (Q : Type v) where
  /-- Initial state of the automaton. -/
  init : Q
  /-- Deterministic transition function from a state and an input letter to the next state. -/
  step : Q → α → Q
  /-- Set of Rabin acceptance pairs `(L, K)`: `L` visited finitely often, `K` infinitely often. -/
  acc : Set (Set Q × Set Q)

namespace DRA

section Basic

variable {α : Type u} {Q : Type v}

/-- Projection of `init` from `DRA.mk`. -/
theorem dra_mk_init (init : Q) (step : Q → α → Q) (acc : Set (Set Q × Set Q)) :
    (DRA.mk init step acc).init = init := rfl

/-- Projection of `step` from `DRA.mk`. -/
theorem dra_mk_step (init : Q) (step : Q → α → Q) (acc : Set (Set Q × Set Q)) :
    (DRA.mk init step acc).step = step := rfl

/-- Projection of `acc` from `DRA.mk`. -/
theorem dra_mk_acc (init : Q) (step : Q → α → Q) (acc : Set (Set Q × Set Q)) :
    (DRA.mk init step acc).acc = acc := rfl

variable (A : DRA α Q)

/-- Evaluate a deterministic Rabin automaton from state `q` along a finite word `w`. -/
def draEvalFrom (q : Q) (w : List α) : Q :=
  w.foldl A.step q

/-- Definitional unfolding of `Computability.DRA.draEvalFrom`. -/
theorem draEvalFrom_def (q : Q) (w : List α) : A.draEvalFrom q w = w.foldl A.step q := by rfl

/-- Evaluating a `DRA` on the empty word returns the starting state. -/
@[simp]
theorem draEvalFrom_nil (q : Q) : A.draEvalFrom q [] = q := by rfl

/-- Evaluating a `DRA` on `a :: w` steps once on `a` and then evaluates `w`. -/
@[simp]
theorem draEvalFrom_cons (q : Q) (a : α) (w : List α) :
    A.draEvalFrom q (a :: w) = A.draEvalFrom (A.step q a) w := by rfl

/-- Evaluating a `DRA` on a concatenation `u ++ v` composes evaluations on `u` and `v`. -/
@[simp]
theorem draEvalFrom_append (q : Q) (u v : List α) :
    A.draEvalFrom q (u ++ v) = A.draEvalFrom (A.draEvalFrom q u) v := by
  simp [draEvalFrom_def, List.foldl_append]

/-- Evaluating a `DRA` on a singleton word `[a]` applies `A.step q a`. -/
theorem draEvalFrom_singleton (q : Q) (a : α) : A.draEvalFrom q [a] = A.step q a := by rfl

/-- The unique infinite state run of `A` on an infinite word `w : ℕ → α`, starting at `A.init`. -/
def draRun (w : ℕ → α) : ℕ → Q
  | 0 => A.init
  | n + 1 => A.step (draRun w n) (w n)

/-- The initial state of `A.draRun w` is `A.init`. -/
@[simp]
theorem draRun_zero (w : ℕ → α) : A.draRun w 0 = A.init := by rfl

/-- Step equation for `A.draRun w` at successor index `n + 1`. -/
@[simp]
theorem draRun_succ (w : ℕ → α) (n : ℕ) :
    A.draRun w (n + 1) = A.step (A.draRun w n) (w n) := by rfl

/-- The `n`-th state of `A.draRun w` equals evaluating `A` from `A.init` on the length-`n` prefix
of `w`. -/
theorem draRun_eq_draEvalFrom (w : ℕ → α) (n : ℕ) :
    A.draRun w n = A.draEvalFrom A.init (List.ofFn fun i : Fin n ↦ w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [draRun_succ, ih, List.ofFn_succ', List.concat_eq_append, draEvalFrom_append,
      draEvalFrom_singleton]
    rfl

/-- The set of states visited infinitely often by the run of `A` on `w`. -/
def infOftenStates (w : ℕ → α) : Set Q :=
  {q | ∃ᶠ n in Filter.atTop, A.draRun w n = q}

/-- Definitional unfolding of `Computability.DRA.infOftenStates`. -/
theorem infOftenStates_def (w : ℕ → α) :
    A.infOftenStates w = {q | ∃ᶠ n in Filter.atTop, A.draRun w n = q} := by rfl

/-- Membership characterization for `Computability.DRA.infOftenStates`. -/
@[simp]
theorem mem_infOftenStates_iff (w : ℕ → α) (q : Q) :
    q ∈ A.infOftenStates w ↔ ∃ᶠ n in Filter.atTop, A.draRun w n = q := by rfl

/-- A state sequence `r : ℕ → Q` satisfies the Rabin acceptance condition of `A` if there is a pair
`(L, K) ∈ A.acc` such that `L` is visited only finitely often and `K` is visited infinitely
often. -/
def IsDRAAcceptingRun (r : ℕ → Q) : Prop :=
  ∃ pair ∈ A.acc,
    (¬ ∃ᶠ n in Filter.atTop, r n ∈ pair.1) ∧ (∃ᶠ n in Filter.atTop, r n ∈ pair.2)

/-- Definitional unfolding of `Computability.DRA.IsDRAAcceptingRun`. -/
theorem isDRAAcceptingRun_def (r : ℕ → Q) :
    A.IsDRAAcceptingRun r =
      (∃ pair ∈ A.acc,
        (¬ ∃ᶠ n in Filter.atTop, r n ∈ pair.1) ∧ (∃ᶠ n in Filter.atTop, r n ∈ pair.2)) := by rfl

/-- Logical characterization of `Computability.DRA.IsDRAAcceptingRun`. -/
theorem isDRAAcceptingRun_iff (r : ℕ → Q) :
    A.IsDRAAcceptingRun r ↔
      ∃ pair ∈ A.acc,
        (¬ ∃ᶠ n in Filter.atTop, r n ∈ pair.1) ∧ (∃ᶠ n in Filter.atTop, r n ∈ pair.2) := by rfl

/-- The deterministic Rabin automaton `A` accepts `w : ℕ → α` if `A.draRun w` is an accepting run.
-/
def DRAAccepts (w : ℕ → α) : Prop :=
  A.IsDRAAcceptingRun (A.draRun w)

/-- Definitional unfolding of `Computability.DRA.DRAAccepts`. -/
theorem draAccepts_def (w : ℕ → α) : A.DRAAccepts w = A.IsDRAAcceptingRun (A.draRun w) := by rfl

/-- Logical characterization of `Computability.DRA.DRAAccepts`. -/
@[simp]
theorem draAccepts_iff (w : ℕ → α) : A.DRAAccepts w ↔ A.IsDRAAcceptingRun (A.draRun w) := by rfl

/-- The omega-language recognized by `A`. -/
def draLanguage : Set (ℕ → α) :=
  {w | A.DRAAccepts w}

/-- Definitional unfolding of `Computability.DRA.draLanguage`. -/
theorem draLanguage_def : A.draLanguage = {w | A.DRAAccepts w} := by rfl

/-- Membership characterization for `Computability.DRA.draLanguage`. -/
@[simp]
theorem mem_draLanguage_iff (w : ℕ → α) : w ∈ A.draLanguage ↔ A.DRAAccepts w := by rfl

private lemma not_frequently_mem_iff_disjoint_infOften [Finite Q] (r : ℕ → Q) (S : Set Q) :
    (¬ ∃ᶠ n in Filter.atTop, r n ∈ S) ↔ Disjoint {q | ∃ᶠ n in Filter.atTop, r n = q} S := by
  constructor
  -- Step 1: Forward direction holds without finiteness by monotonicity of `Filter.Frequently`.
  · intro h
    rw [Set.disjoint_left]
    intro q hq hqS
    exact h (hq.mono fun _ hn ↦ hn ▸ hqS)
  -- Step 2: Backward direction uses finiteness of `Q` to take a uniform cutoff `M = sup N`.
  · intro hDisj hFreq
    have := Fintype.ofFinite Q
    have hBound : ∀ q : Q, ∃ N : ℕ, ∀ n ≥ N, q ∈ S → r n ≠ q := by
      intro q
      by_cases hqS : q ∈ S
      · have hNotFreq : ¬ ∃ᶠ n in Filter.atTop, r n = q :=
          fun hq ↦ Set.disjoint_left.mp hDisj hq hqS
        rw [Filter.not_frequently, Filter.eventually_atTop] at hNotFreq
        obtain ⟨N, hN⟩ := hNotFreq
        exact ⟨N, fun n hn _ ↦ hN n hn⟩
      · exact ⟨0, fun _ _ h ↦ absurd h hqS⟩
    choose N hN using hBound
    let M : ℕ := Finset.univ.sup N
    have hNotMem : ∀ᶠ n in Filter.atTop, r n ∉ S := by
      rw [Filter.eventually_atTop]
      refine ⟨M, fun n hn hMem ↦ ?_⟩
      have hle : N (r n) ≤ M := Finset.le_sup (Finset.mem_univ (r n))
      exact hN (r n) n (le_trans hle hn) hMem rfl
    exact (Filter.not_frequently.mpr hNotMem) hFreq

private lemma frequently_mem_iff_infOften_inter_nonempty [Finite Q] (r : ℕ → Q) (S : Set Q) :
    (∃ᶠ n in Filter.atTop, r n ∈ S) ↔ ({q | ∃ᶠ n in Filter.atTop, r n = q} ∩ S).Nonempty := by
  rw [← not_iff_not, not_frequently_mem_iff_disjoint_infOften, Set.not_nonempty_iff_eq_empty,
    Set.disjoint_iff_inter_eq_empty]

/-- On a finite state space, Rabin acceptance of a run `r` is equivalent to the existence of a
pair `(L, K) ∈ A.acc` whose `L` is disjoint from the infinitely often visited states and whose
`K` meets them. -/
theorem isDRAAcceptingRun_iff_infOften [Finite Q] (r : ℕ → Q) :
    A.IsDRAAcceptingRun r ↔
      ∃ pair ∈ A.acc,
        Disjoint {q | ∃ᶠ n in Filter.atTop, r n = q} pair.1 ∧
          ({q | ∃ᶠ n in Filter.atTop, r n = q} ∩ pair.2).Nonempty := by
  rw [isDRAAcceptingRun_iff]
  refine exists_congr fun pair ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact not_frequently_mem_iff_disjoint_infOften r pair.1
  · exact frequently_mem_iff_infOften_inter_nonempty r pair.2

/-- On a finite state space, `A` accepts `w` if and only if some `(L, K) ∈ A.acc` has `L` disjoint
from `A.infOftenStates w` and `K` intersecting `A.infOftenStates w`. -/
theorem draAccepts_iff_infOftenStates [Finite Q] (w : ℕ → α) :
    A.DRAAccepts w ↔
      ∃ pair ∈ A.acc,
        Disjoint (A.infOftenStates w) pair.1 ∧ (A.infOftenStates w ∩ pair.2).Nonempty := by
  simpa [draAccepts_iff, infOftenStates_def] using A.isDRAAcceptingRun_iff_infOften (A.draRun w)

private lemma frequently_shift_iff (p : ℕ → Prop) (k : ℕ) :
    (∃ᶠ n in Filter.atTop, p (n + k)) ↔ ∃ᶠ n in Filter.atTop, p n := by
  simp only [Filter.frequently_atTop]
  constructor
  · intro h a
    obtain ⟨b, hb, hp⟩ := h a
    exact ⟨b + k, le_trans hb (Nat.le_add_right b k), hp⟩
  · intro h a
    obtain ⟨b, hb, hp⟩ := h (a + k)
    refine ⟨b - k, Nat.le_sub_of_add_le hb, ?_⟩
    rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left k a) hb)]

/-- Shifting a run by any fixed offset `k` preserves Rabin acceptance. -/
theorem isDRAAcceptingRun_shift_iff (r : ℕ → Q) (k : ℕ) :
    A.IsDRAAcceptingRun (fun n ↦ r (n + k)) ↔ A.IsDRAAcceptingRun r := by
  rw [isDRAAcceptingRun_iff, isDRAAcceptingRun_iff]
  refine exists_congr fun pair ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact not_congr (frequently_shift_iff (fun n ↦ r n ∈ pair.1) k)
  · exact frequently_shift_iff (fun n ↦ r n ∈ pair.2) k

/-- Rabin acceptance of a run depends only on its eventual tail. -/
theorem isDRAAcceptingRun_congr {r₁ r₂ : ℕ → Q} (h : r₁ =ᶠ[Filter.atTop] r₂) :
    A.IsDRAAcceptingRun r₁ ↔ A.IsDRAAcceptingRun r₂ := by
  have hmem : ∀ S : Set Q,
      (∃ᶠ n in Filter.atTop, r₁ n ∈ S) ↔ (∃ᶠ n in Filter.atTop, r₂ n ∈ S) :=
    fun S ↦ Filter.frequently_congr (h.mono fun n hn ↦ by rw [hn])
  simp only [isDRAAcceptingRun_iff, hmem]

/-- Acceptance of an infinite word depends only on the tail of its run. -/
theorem draAccepts_iff_of_eventually_eq {w₁ w₂ : ℕ → α}
    (h : A.draRun w₁ =ᶠ[Filter.atTop] A.draRun w₂) :
    A.DRAAccepts w₁ ↔ A.DRAAccepts w₂ :=
  A.isDRAAcceptingRun_congr h

/-- If two runs eventually agree and the first word is accepted, then the second is accepted. -/
theorem draAccepts_of_eventually_eq {w₁ w₂ : ℕ → α} (h : A.draRun w₁ =ᶠ[Filter.atTop] A.draRun w₂)
    (h₁ : A.DRAAccepts w₁) : A.DRAAccepts w₂ :=
  (A.draAccepts_iff_of_eventually_eq h).mp h₁

end Basic

section Reindex

variable {α : Type u} {Q₁ : Type v} {Q₂ : Type w}

/-- Transport a deterministic Rabin automaton along a bijection `e : Q₁ ≃ Q₂` of state spaces. -/
def draReindex (A : DRA α Q₁) (e : Q₁ ≃ Q₂) : DRA α Q₂ where
  init := e A.init
  step q a := e (A.step (e.symm q) a)
  acc := (fun pair ↦ (e '' pair.1, e '' pair.2)) '' A.acc

/-- The initial state of `A.draReindex e` is `e A.init`. -/
@[simp]
theorem draReindex_init (A : DRA α Q₁) (e : Q₁ ≃ Q₂) : (A.draReindex e).init = e A.init := by rfl

/-- The transition function of `A.draReindex e` conjugates `A.step` by `e`. -/
@[simp]
theorem draReindex_step (A : DRA α Q₁) (e : Q₁ ≃ Q₂) (q : Q₂) (a : α) :
    (A.draReindex e).step q a = e (A.step (e.symm q) a) := by rfl

/-- The acceptance pairs of `A.draReindex e` are the componentwise images of `A.acc` under `e`. -/
@[simp]
theorem draReindex_acc (A : DRA α Q₁) (e : Q₁ ≃ Q₂) :
    (A.draReindex e).acc = (fun pair ↦ (e '' pair.1, e '' pair.2)) '' A.acc := by rfl

/-- The run of a reindexed DRA is the pointwise image of the original run under `e`. -/
@[simp]
theorem draRun_reindex (A : DRA α Q₁) (e : Q₁ ≃ Q₂) (w : ℕ → α) (n : ℕ) :
    (A.draReindex e).draRun w n = e (A.draRun w n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Reindexing the state space of a DRA preserves its recognized omega-language. -/
@[simp]
theorem draLanguage_reindex (A : DRA α Q₁) (e : Q₁ ≃ Q₂) :
    (A.draReindex e).draLanguage = A.draLanguage := by
  ext w
  simp only [mem_draLanguage_iff, draAccepts_iff, isDRAAcceptingRun_iff, draReindex_acc,
    Set.mem_image, draRun_reindex]
  constructor
  · rintro ⟨_, ⟨pair, hpair, rfl⟩, hL, hK⟩
    refine ⟨pair, hpair, ?_, ?_⟩
    · simpa [e.injective.mem_set_image] using hL
    · simpa [e.injective.mem_set_image] using hK
  · rintro ⟨pair, hpair, hL, hK⟩
    refine ⟨(e '' pair.1, e '' pair.2), ⟨pair, hpair, rfl⟩, ?_, ?_⟩
    · simpa [e.injective.mem_set_image] using hL
    · simpa [e.injective.mem_set_image] using hK

end Reindex

end DRA

/-! ### Omega-Regular Languages -/

section OmegaRegular

variable {α : Type u}

/-- An omega-language `L : Set (ℕ → α)` is omega-regular if it is recognized by a finite-state
deterministic Rabin automaton. -/
def IsOmegaRegular (L : Set (ℕ → α)) : Prop :=
  ∃ (n : ℕ) (A : DRA α (Fin n)), A.draLanguage = L

/-- Definitional unfolding of `Computability.IsOmegaRegular`. -/
theorem isOmegaRegular_def (L : Set (ℕ → α)) :
    IsOmegaRegular L = (∃ (n : ℕ) (A : DRA α (Fin n)), A.draLanguage = L) := by rfl

/-- Logical characterization of `Computability.IsOmegaRegular`. -/
theorem isOmegaRegular_iff (L : Set (ℕ → α)) :
    IsOmegaRegular L ↔ ∃ (n : ℕ) (A : DRA α (Fin n)), A.draLanguage = L := by rfl

/-- An omega-language is omega-regular if and only if it is recognized by a deterministic Rabin
automaton over some `Fintype` state space in any universe `v`. -/
theorem isOmegaRegular_iff_exists_fintype_dra (L : Set (ℕ → α)) :
    IsOmegaRegular L ↔ ∃ (Q : Type v) (_ : Fintype Q) (A : DRA α Q), A.draLanguage = L := by
  constructor
  · rintro ⟨n, A, rfl⟩
    refine ⟨ULift.{v} (Fin n), inferInstance, A.draReindex Equiv.ulift.symm, ?_⟩
    exact A.draLanguage_reindex Equiv.ulift.symm
  · rintro ⟨Q, _, A, rfl⟩
    refine ⟨Fintype.card Q, A.draReindex (Fintype.equivFin Q), ?_⟩
    exact A.draLanguage_reindex (Fintype.equivFin Q)

/-- The language of any deterministic Rabin automaton with a finite state space is
omega-regular. -/
theorem IsOmegaRegular.of_dra {Q : Type v} [Finite Q] (A : DRA α Q) :
    IsOmegaRegular A.draLanguage := by
  have := Fintype.ofFinite Q
  exact ⟨Fintype.card Q, A.draReindex (Fintype.equivFin Q),
    A.draLanguage_reindex (Fintype.equivFin Q)⟩

end OmegaRegular

/-! ### Good Prefixes, Minimal Good Prefixes, and Co-Safety Languages -/

section CoSafety

variable {α : Type u}

/-- A finite word `u` is a prefix of an infinite word `w : ℕ → α`. -/
def IsPrefixOfWord (u : List α) (w : ℕ → α) : Prop :=
  LTL.take w u.length = u

/-- Definitional unfolding of `Computability.IsPrefixOfWord`. -/
theorem isPrefixOfWord_def (u : List α) (w : ℕ → α) :
    IsPrefixOfWord u w = (LTL.take w u.length = u) := by rfl

/-- Pointwise characterization of `IsPrefixOfWord`. -/
theorem isPrefixOfWord_iff (u : List α) (w : ℕ → α) :
    IsPrefixOfWord u w ↔ ∀ (i : ℕ) (h : i < u.length), w i = u[i] := by
  rw [isPrefixOfWord_def]
  constructor
  · intro h i hi
    have hlen : i < (LTL.take w u.length).length := by simpa [LTL.length_take] using hi
    have heq := congrArg (fun l : List α ↦ l[i]?) h
    simp only [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi, Option.some.injEq,
      LTL.getElem_take] at heq
    exact heq
  · intro h
    refine List.ext_getElem (LTL.length_take w u.length) fun i hi₁ hi₂ ↦ ?_
    rw [LTL.getElem_take]
    exact h i hi₂

/-- Concatenation characterization of `IsPrefixOfWord`. -/
theorem isPrefixOfWord_iff_exists_concat (u : List α) (w : ℕ → α) :
    IsPrefixOfWord u w ↔ ∃ v : ℕ → α, LTL.concat u v = w := by
  rw [isPrefixOfWord_iff, LTL.exists_concat_eq_iff]

/-- The empty word `[]` is a prefix of every infinite word. -/
@[simp]
theorem isPrefixOfWord_nil (w : ℕ → α) : IsPrefixOfWord [] w := by
  simp [isPrefixOfWord_def, LTL.take_zero]

/-- Every finite prefix `LTL.take w n` is a prefix of `w`. -/
@[simp]
theorem isPrefixOfWord_take (w : ℕ → α) (n : ℕ) : IsPrefixOfWord (LTL.take w n) w := by
  simp [isPrefixOfWord_def, LTL.length_take]

/-- If `u` is a prefix of `v` and `v` is a prefix of `w`, then `u` is a prefix of `w`. -/
theorem isPrefixOfWord_of_prefix {u v : List α} {w : ℕ → α} (huv : u <+: v)
    (hv : IsPrefixOfWord v w) : IsPrefixOfWord u w := by
  rw [isPrefixOfWord_iff] at hv ⊢
  obtain ⟨t, rfl⟩ := huv
  intro i hi
  have hi' : i < (u ++ t).length := Nat.lt_of_lt_of_le hi (by simp)
  simpa [List.getElem_append_left hi] using hv i hi'

private lemma take_prefix_of_le (w : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    LTL.take w m <+: LTL.take w n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [LTL.take_add]
  exact List.prefix_append _ _

/-- Any two finite prefixes of the same infinite word are comparable in the prefix order. -/
theorem prefix_or_prefix_of_isPrefixOfWord {u v : List α} {w : ℕ → α}
    (hu : IsPrefixOfWord u w) (hv : IsPrefixOfWord v w) : u <+: v ∨ v <+: u := by
  rw [isPrefixOfWord_def] at hu hv
  rcases le_total u.length v.length with h | h
  · left
    rw [← hu, ← hv]
    exact take_prefix_of_le w h
  · right
    rw [← hu, ← hv]
    exact take_prefix_of_le w h

/-- Over a nonempty alphabet, every finite word extends to an infinite word. -/
theorem exists_word_of_isPrefixOfWord [Nonempty α] (u : List α) :
    ∃ w : ℕ → α, IsPrefixOfWord u w := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨LTL.concat u (fun _ ↦ a), (isPrefixOfWord_iff_exists_concat u _).mpr ⟨fun _ ↦ a, rfl⟩⟩

/-- Bridge between `LTL.IsGoodPrefix` and universal quantification over infinite words extending
`u`. -/
theorem isGoodPrefix_iff_forall_isPrefixOfWord (L : Set (ℕ → α)) (u : List α) :
    LTL.IsGoodPrefix L u ↔ ∀ w : ℕ → α, IsPrefixOfWord u w → w ∈ L := by
  rw [LTL.isGoodPrefix_def]
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := (isPrefixOfWord_iff_exists_concat u w).mp hw
    exact h v
  · intro h v
    exact h (LTL.concat u v) ((isPrefixOfWord_iff_exists_concat u _).mpr ⟨v, rfl⟩)

/-- A finite word `u` is a minimal good prefix for `L` if `u` is a good prefix for `L` and no
proper prefix of `u` is a good prefix for `L`. -/
def IsMinimalGoodPrefix (L : Set (ℕ → α)) (u : List α) : Prop :=
  LTL.IsGoodPrefix L u ∧ ∀ v : List α, v <+: u → v ≠ u → ¬ LTL.IsGoodPrefix L v

/-- Definitional unfolding of `Computability.IsMinimalGoodPrefix`. -/
theorem isMinimalGoodPrefix_def (L : Set (ℕ → α)) (u : List α) :
    IsMinimalGoodPrefix L u =
      (LTL.IsGoodPrefix L u ∧ ∀ v : List α, v <+: u → v ≠ u → ¬ LTL.IsGoodPrefix L v) := by rfl

/-- Logical characterization of `Computability.IsMinimalGoodPrefix`. -/
theorem isMinimalGoodPrefix_iff (L : Set (ℕ → α)) (u : List α) :
    IsMinimalGoodPrefix L u ↔
      LTL.IsGoodPrefix L u ∧ ∀ v : List α, v <+: u → v ≠ u → ¬ LTL.IsGoodPrefix L v := by rfl

/-- The set of all good prefixes of an omega-language `L`. -/
def goodPrefixes (L : Set (ℕ → α)) : Set (List α) :=
  {u | LTL.IsGoodPrefix L u}

/-- Definitional unfolding of `Computability.goodPrefixes`. -/
theorem goodPrefixes_def (L : Set (ℕ → α)) :
    goodPrefixes L = {u | LTL.IsGoodPrefix L u} := by rfl

/-- Membership characterization for `Computability.goodPrefixes`. -/
@[simp]
theorem mem_goodPrefixes_iff (L : Set (ℕ → α)) (u : List α) :
    u ∈ goodPrefixes L ↔ LTL.IsGoodPrefix L u := by rfl

/-- The set of all minimal good prefixes of an omega-language `L`. -/
def minimalGoodPrefixes (L : Set (ℕ → α)) : Set (List α) :=
  {u | IsMinimalGoodPrefix L u}

/-- Definitional unfolding of `Computability.minimalGoodPrefixes`. -/
theorem minimalGoodPrefixes_def (L : Set (ℕ → α)) :
    minimalGoodPrefixes L = {u | IsMinimalGoodPrefix L u} := by rfl

/-- Membership characterization for `Computability.minimalGoodPrefixes`. -/
@[simp]
theorem mem_minimalGoodPrefixes_iff (L : Set (ℕ → α)) (u : List α) :
    u ∈ minimalGoodPrefixes L ↔ IsMinimalGoodPrefix L u := by rfl

/-- The omega-language of all infinite words having some prefix in `P`. -/
def coSafetyExtension (P : Set (List α)) : Set (ℕ → α) :=
  {w | ∃ u ∈ P, IsPrefixOfWord u w}

/-- Definitional unfolding of `Computability.coSafetyExtension`. -/
theorem coSafetyExtension_def (P : Set (List α)) :
    coSafetyExtension P = {w | ∃ u ∈ P, IsPrefixOfWord u w} := by rfl

/-- Membership characterization for `Computability.coSafetyExtension`. -/
@[simp]
theorem mem_coSafetyExtension_iff (P : Set (List α)) (w : ℕ → α) :
    w ∈ coSafetyExtension P ↔ ∃ u ∈ P, IsPrefixOfWord u w := by rfl

/-- The set of minimal good prefixes of any omega-language is prefix-free. -/
theorem isPrefixFree_minimalGoodPrefixes (L : Set (ℕ → α)) :
    InformationTheory.IsPrefixFree (minimalGoodPrefixes L) := by
  intro u hu v hv huv
  rw [mem_minimalGoodPrefixes_iff, isMinimalGoodPrefix_iff] at hu hv
  by_contra hne
  exact hv.2 u huv hne hu.1

/-- Every good prefix of an omega-language has a prefix that is a minimal good prefix. -/
theorem exists_minimalGoodPrefix_of_isGoodPrefix {L : Set (ℕ → α)} {u : List α}
    (hu : LTL.IsGoodPrefix L u) : ∃ v : List α, v <+: u ∧ IsMinimalGoodPrefix L v := by
  classical
  have haux : ∀ n : ℕ, ∀ u : List α, u.length = n → LTL.IsGoodPrefix L u →
      ∃ v : List α, v <+: u ∧ IsMinimalGoodPrefix L v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hlen hgood
      by_cases hprop : ∃ v : List α, v <+: u ∧ v ≠ u ∧ LTL.IsGoodPrefix L v
      · obtain ⟨v, hvu, hne, hvgood⟩ := hprop
        have hlt : v.length < n := by
          rw [← hlen]
          exact lt_of_le_of_ne hvu.length_le fun hlenEq ↦ hne (hvu.eq_of_length hlenEq)
        obtain ⟨w, hwv, hwmin⟩ := ih v.length hlt v rfl hvgood
        exact ⟨w, hwv.trans hvu, hwmin⟩
      · push Not at hprop
        exact ⟨u, List.prefix_rfl, hgood, hprop⟩
  exact haux u.length u rfl hu

/-- Every co-safety language is equal to the co-safety extension of its minimal good prefixes. -/
theorem coSafetyExtension_minimalGoodPrefixes_eq {L : Set (ℕ → α)}
    (hL : LTL.IsCoSafetyProperty L) :
    coSafetyExtension (minimalGoodPrefixes L) = L := by
  ext w
  rw [mem_coSafetyExtension_iff]
  constructor
  · rintro ⟨u, hu, hpref⟩
    exact (isGoodPrefix_iff_forall_isPrefixOfWord L u).mp
      ((mem_minimalGoodPrefixes_iff L u).mp hu).1 w hpref
  · intro hw
    obtain ⟨n, hn⟩ := hL w hw
    obtain ⟨v, hvu, hvmin⟩ := exists_minimalGoodPrefix_of_isGoodPrefix hn
    exact ⟨v, (mem_minimalGoodPrefixes_iff L v).mpr hvmin,
      isPrefixOfWord_of_prefix hvu (isPrefixOfWord_take w n)⟩

/-- An omega-language is a co-safety language if and only if it is the co-safety extension of its
minimal good prefixes. -/
theorem isCoSafetyProperty_iff_eq_coSafetyExtension_minimalGoodPrefixes (L : Set (ℕ → α)) :
    LTL.IsCoSafetyProperty L ↔ coSafetyExtension (minimalGoodPrefixes L) = L := by
  constructor
  · exact coSafetyExtension_minimalGoodPrefixes_eq
  · intro hEq w hw
    rw [← hEq, mem_coSafetyExtension_iff] at hw
    obtain ⟨u, hu, hpref⟩ := hw
    refine ⟨u.length, ?_⟩
    rw [isPrefixOfWord_def] at hpref
    rw [hpref]
    exact ((mem_minimalGoodPrefixes_iff L u).mp hu).1

/-- The co-safety extension of any set of finite words is a co-safety language. -/
theorem isCoSafetyProperty_coSafetyExtension (P : Set (List α)) :
    LTL.IsCoSafetyProperty (coSafetyExtension P) := by
  intro w hw
  rw [mem_coSafetyExtension_iff] at hw
  obtain ⟨u, huP, hpref⟩ := hw
  refine ⟨u.length, ?_⟩
  rw [isPrefixOfWord_def] at hpref
  rw [hpref, isGoodPrefix_iff_forall_isPrefixOfWord]
  intro w' hw'
  exact ⟨u, huP, hw'⟩

/-- Every word in `P` is a good prefix of `coSafetyExtension P`. -/
theorem subset_goodPrefixes_coSafetyExtension (P : Set (List α)) :
    P ⊆ goodPrefixes (coSafetyExtension P) := by
  intro u huP
  rw [mem_goodPrefixes_iff, isGoodPrefix_iff_forall_isPrefixOfWord]
  intro w hw
  exact ⟨u, huP, hw⟩

/-- Over a nonempty alphabet, if `L = coSafetyExtension P` and no word in `P` has a proper good
prefix for `L`, then `P` is precisely the set of minimal good prefixes of `L`. -/
theorem minimalGoodPrefixes_eq_of_coSafetyExtension_eq [Nonempty α]
    {L : Set (ℕ → α)} {P : Set (List α)} (hL : coSafetyExtension P = L)
    (hmin : ∀ u ∈ P, ∀ v : List α, v <+: u → v ≠ u → ¬ LTL.IsGoodPrefix L v) :
    minimalGoodPrefixes L = P := by
  have hsub : P ⊆ minimalGoodPrefixes L := by
    intro u huP
    rw [mem_minimalGoodPrefixes_iff, isMinimalGoodPrefix_iff]
    refine ⟨?_, hmin u huP⟩
    rw [← hL]
    exact subset_goodPrefixes_coSafetyExtension P huP
  ext u
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := exists_word_of_isPrefixOfWord u
    have hwL : w ∈ L :=
      (isGoodPrefix_iff_forall_isPrefixOfWord L u).mp
        ((mem_minimalGoodPrefixes_iff L u).mp hu).1 w hw
    rw [← hL, mem_coSafetyExtension_iff] at hwL
    obtain ⟨p, hpP, hpw⟩ := hwL
    have hpmin : p ∈ minimalGoodPrefixes L := hsub hpP
    rcases prefix_or_prefix_of_isPrefixOfWord hw hpw with hup | hpu
    · have heq := isPrefixFree_minimalGoodPrefixes L u hu p hpmin hup
      exact heq ▸ hpP
    · have heq := isPrefixFree_minimalGoodPrefixes L p hpmin u hu hpu
      exact heq ▸ hpP
  · exact fun huP ↦ hsub huP

end CoSafety

/-! ### Reachability Languages and Concrete Witnesses -/

section Reachability

variable {α : Type u}

/-- Two-state deterministic Rabin automaton accepting `{w : ℕ → α | ∃ n, w n ∈ T}`. -/
noncomputable def reachabilityDRA (T : Set α) : DRA α Bool where
  init := false
  step q a := by classical exact q || decide (a ∈ T)
  acc := {(∅, {true})}

/-- The initial state of `reachabilityDRA T` is `false`. -/
@[simp]
theorem reachabilityDRA_init (T : Set α) : (reachabilityDRA T).init = false := by rfl

/-- Transition formula for `reachabilityDRA T`. -/
theorem reachabilityDRA_step (T : Set α) (q : Bool) (a : α) :
    (reachabilityDRA T).step q a = (by classical exact q || decide (a ∈ T)) := by rfl

/-- The acceptance set of `reachabilityDRA T` is `{(∅, {true})}`. -/
@[simp]
theorem reachabilityDRA_acc (T : Set α) : (reachabilityDRA T).acc = {(∅, {true})} := by rfl

private lemma run_reachabilityDRA_eq_true_iff (T : Set α) (w : ℕ → α) (n : ℕ) :
    (reachabilityDRA T).draRun w n = true ↔ ∃ k < n, w k ∈ T := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [DRA.draRun_succ, reachabilityDRA_step]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨k, hk, hwk⟩ | hwn)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hwk⟩
      · exact ⟨n, Nat.lt_succ_self n, hwn⟩
    · rintro ⟨k, hk, hwk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hwk⟩
      · exact Or.inr hwk

/-- The language of `reachabilityDRA T` is `{w : ℕ → α | ∃ n, w n ∈ T}`. -/
@[simp]
theorem draLanguage_reachabilityDRA (T : Set α) :
    (reachabilityDRA T).draLanguage = {w : ℕ → α | ∃ n : ℕ, w n ∈ T} := by
  ext w
  rw [DRA.mem_draLanguage_iff, DRA.draAccepts_iff, DRA.isDRAAcceptingRun_iff, reachabilityDRA_acc]
  simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_empty_iff_false,
    Filter.frequently_false, not_false_eq_true, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hfreq
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hfreq 0
    obtain ⟨k, _, hwk⟩ := (run_reachabilityDRA_eq_true_iff T w n).mp hn
    exact ⟨k, hwk⟩
  · rintro ⟨k, hwk⟩
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨max N (k + 1), le_max_left _ _, ?_⟩
    rw [run_reachabilityDRA_eq_true_iff]
    exact ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _), hwk⟩

/-- The reachability language `{w : ℕ → α | ∃ n, w n ∈ T}` is omega-regular. -/
theorem isOmegaRegular_eventually (T : Set α) :
    IsOmegaRegular {w : ℕ → α | ∃ n : ℕ, w n ∈ T} := by
  rw [← draLanguage_reachabilityDRA T]
  exact IsOmegaRegular.of_dra (reachabilityDRA T)

/-- The reachability language `{w : ℕ → α | ∃ n, w n ∈ T}` is a co-safety language. -/
theorem isCoSafetyProperty_eventually (T : Set α) :
    LTL.IsCoSafetyProperty {w : ℕ → α | ∃ n : ℕ, w n ∈ T} := by
  rintro w ⟨k, hwk⟩
  refine ⟨k + 1, ?_⟩
  rw [isGoodPrefix_iff_forall_isPrefixOfWord]
  intro w' hw'
  rw [isPrefixOfWord_iff] at hw'
  have hk : k < (LTL.take w (k + 1)).length := by simp [LTL.length_take]
  refine ⟨k, ?_⟩
  have hEq : w' k = w k := by simpa [LTL.getElem_take] using hw' k hk
  rwa [hEq]

/-- Three-state deterministic finite automaton recognizing the minimal good prefixes of
`{w : ℕ → α | ∃ n, w n ∈ T}` whenever `Tᶜ` is nonempty:
state `0` has not yet seen `T`, state `1` has just seen `T` for the first time (accepting), and
state `2` is a non-accepting sink entered after a symbol following the first visit to `T`. -/
noncomputable def reachabilityPrefixDFA (T : Set α) : DFA α (Fin 3) where
  start := 0
  step q a := by
    classical
    exact if q = 0 then (if a ∈ T then 1 else 0) else 2
  accept := {1}

/-- The start state of `reachabilityPrefixDFA T` is `0`. -/
@[simp]
theorem reachabilityPrefixDFA_start (T : Set α) : (reachabilityPrefixDFA T).start = 0 := by rfl

/-- Transition formula for `reachabilityPrefixDFA T`. -/
theorem reachabilityPrefixDFA_step (T : Set α) (q : Fin 3) (a : α) :
    (reachabilityPrefixDFA T).step q a =
      (by classical exact if q = 0 then (if a ∈ T then 1 else 0) else 2) := by rfl

/-- The accepting set of `reachabilityPrefixDFA T` is `{1}`. -/
@[simp]
theorem reachabilityPrefixDFA_accept (T : Set α) : (reachabilityPrefixDFA T).accept = {1} := by rfl

private lemma evalFrom_reachabilityPrefixDFA_of_forall_not_mem (T : Set α) {v : List α}
    (hv : ∀ x ∈ v, x ∉ T) : (reachabilityPrefixDFA T).evalFrom 0 v = 0 := by
  classical
  induction v with
  | nil => simp
  | cons a t ih =>
    rw [DFA.evalFrom_cons, reachabilityPrefixDFA_step]
    have ha : a ∉ T := hv a (by simp)
    simp only [↓reduceIte, ha]
    exact ih fun x hx ↦ hv x (by simp [hx])

private lemma evalFrom_reachabilityPrefixDFA_two (T : Set α) (u : List α) :
    (reachabilityPrefixDFA T).evalFrom 2 u = 2 := by
  classical
  induction u with
  | nil => simp
  | cons a t ih =>
    rw [DFA.evalFrom_cons, reachabilityPrefixDFA_step]
    have hne : (2 : Fin 3) ≠ 0 := by decide
    simpa [hne] using ih

private lemma evalFrom_reachabilityPrefixDFA_eq_one_iff (T : Set α) (u : List α) :
    (reachabilityPrefixDFA T).evalFrom 0 u = 1 ↔
      ∃ (v : List α) (a : α), u = v ++ [a] ∧ (∀ x ∈ v, x ∉ T) ∧ a ∈ T := by
  classical
  constructor
  · induction u with
    | nil =>
      intro h
      rw [DFA.evalFrom_nil] at h
      exact absurd h (by decide)
    | cons b t ih =>
      intro h
      rw [DFA.evalFrom_cons, reachabilityPrefixDFA_step] at h
      simp only [↓reduceIte] at h
      by_cases hb : b ∈ T
      · simp only [hb, ↓reduceIte] at h
        cases t with
        | nil => exact ⟨[], b, rfl, by simp, hb⟩
        | cons c t' =>
          rw [DFA.evalFrom_cons, reachabilityPrefixDFA_step] at h
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          simp only [h10, ↓reduceIte, evalFrom_reachabilityPrefixDFA_two] at h
          exact absurd h (by decide)
      · simp only [hb, ↓reduceIte] at h
        obtain ⟨v, a, rfl, hv, ha⟩ := ih h
        refine ⟨b :: v, a, rfl, ?_, ha⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxv
        · exact hb
        · exact hv x hxv
  · rintro ⟨v, a, rfl, hv, ha⟩
    rw [DFA.evalFrom_of_append, evalFrom_reachabilityPrefixDFA_of_forall_not_mem T hv,
      DFA.evalFrom_singleton, reachabilityPrefixDFA_step]
    simp [ha]

private lemma isGoodPrefix_eventually_iff_of_compl_nonempty {T : Set α} (hT : Tᶜ.Nonempty)
    (u : List α) :
    LTL.IsGoodPrefix {w : ℕ → α | ∃ n : ℕ, w n ∈ T} u ↔ ∃ a ∈ u, a ∈ T := by
  rw [isGoodPrefix_iff_forall_isPrefixOfWord]
  constructor
  · intro hgood
    by_contra hnone
    push Not at hnone
    obtain ⟨b, hb⟩ := hT
    let w : ℕ → α := fun i ↦ if h : i < u.length then u[i] else b
    have hpref : IsPrefixOfWord u w := by
      rw [isPrefixOfWord_iff]
      intro i hi
      simp [w, hi]
    obtain ⟨n, hn⟩ := hgood w hpref
    by_cases hlt : n < u.length
    · simp only [w, hlt, ↓reduceDIte] at hn
      exact hnone u[n] (List.getElem_mem hlt) hn
    · simp only [w, hlt, ↓reduceDIte] at hn
      exact hb hn
  · rintro ⟨a, hau, haT⟩ w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hau
    rw [isPrefixOfWord_iff] at hw
    exact ⟨i, by rwa [hw i hi]⟩

private lemma prefix_of_prefix_append_singleton {p v : List α} {a : α}
    (hpu : p <+: v ++ [a]) (hne : p ≠ v ++ [a]) : p <+: v := by
  obtain ⟨t, ht⟩ := hpu
  cases t using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at ht
    exact absurd ht hne
  | append_singleton t' b =>
    rw [← List.append_assoc] at ht
    exact ⟨t', List.append_inj_left' ht rfl⟩

/-- When `Tᶜ` is nonempty, `reachabilityPrefixDFA T` accepts precisely the minimal good prefixes
of `{w : ℕ → α | ∃ n, w n ∈ T}`. -/
theorem accepts_reachabilityPrefixDFA_eq_minimalGoodPrefixes {T : Set α} (hT : Tᶜ.Nonempty) :
    ((reachabilityPrefixDFA T).accepts : Set (List α)) =
      minimalGoodPrefixes {w : ℕ → α | ∃ n : ℕ, w n ∈ T} := by
  refine Set.ext fun u ↦ ?_
  change u ∈ (reachabilityPrefixDFA T).accepts ↔
    u ∈ minimalGoodPrefixes {w : ℕ → α | ∃ n : ℕ, w n ∈ T}
  rw [DFA.mem_accepts, DFA.eval, reachabilityPrefixDFA_start, reachabilityPrefixDFA_accept,
    Set.mem_singleton_iff, evalFrom_reachabilityPrefixDFA_eq_one_iff,
    mem_minimalGoodPrefixes_iff, isMinimalGoodPrefix_iff,
    isGoodPrefix_eventually_iff_of_compl_nonempty hT]
  constructor
  -- Step 1: Any word `v ++ [a]` with `v` disjoint from `T` and `a ∈ T` is a minimal good prefix.
  · rintro ⟨v, a, rfl, hv, ha⟩
    refine ⟨⟨a, by simp, ha⟩, ?_⟩
    intro p hpu hne
    rw [isGoodPrefix_eventually_iff_of_compl_nonempty hT]
    have hpv := prefix_of_prefix_append_singleton hpu hne
    rintro ⟨x, hxp, hxT⟩
    exact hv x (hpv.subset hxp) hxT
  -- Step 2: Conversely, decompose a minimal good prefix at its final symbol `v ++ [b]`.
  · rintro ⟨⟨a, hau, haT⟩, hmin⟩
    rcases List.eq_nil_or_concat u with rfl | ⟨v, b, rfl⟩
    · simp at hau
    · rw [List.concat_eq_append] at hau hmin ⊢
      have hvNotGood : ¬ LTL.IsGoodPrefix {w : ℕ → α | ∃ n : ℕ, w n ∈ T} v := by
        refine hmin v (List.prefix_append v [b]) ?_
        intro hEq
        have hlen := congrArg List.length hEq
        simp at hlen
      rw [isGoodPrefix_eventually_iff_of_compl_nonempty hT] at hvNotGood
      push Not at hvNotGood
      have hbT : b ∈ T := by
        simp only [List.mem_append, List.mem_singleton] at hau
        rcases hau with hav | rfl
        · exact absurd haT (hvNotGood a hav)
        · exact haT
      exact ⟨v, b, rfl, hvNotGood, hbT⟩

/-- Non-degenerate witness: there exists a deterministic Rabin automaton over `Fin 2` that accepts
at least one infinite word and rejects at least one infinite word. -/
theorem exists_nontrivial_dra_accepts_and_not_accepts :
    ∃ (A : DRA (Fin 2) Bool) (w₁ w₂ : ℕ → Fin 2), A.DRAAccepts w₁ ∧ ¬ A.DRAAccepts w₂ := by
  refine ⟨reachabilityDRA ({1} : Set (Fin 2)), fun _ ↦ 1, fun _ ↦ 0, ?_, ?_⟩
  · have h : (fun _ : ℕ ↦ (1 : Fin 2)) ∈ (reachabilityDRA ({1} : Set (Fin 2))).draLanguage := by
      rw [draLanguage_reachabilityDRA]
      exact ⟨0, rfl⟩
    exact (DRA.mem_draLanguage_iff _ _).mp h
  · intro hAcc
    have h : (fun _ : ℕ ↦ (0 : Fin 2)) ∈ (reachabilityDRA ({1} : Set (Fin 2))).draLanguage :=
      (DRA.mem_draLanguage_iff _ _).mpr hAcc
    rw [draLanguage_reachabilityDRA] at h
    obtain ⟨_, h01⟩ := h
    simp at h01

end Reachability

end Computability
