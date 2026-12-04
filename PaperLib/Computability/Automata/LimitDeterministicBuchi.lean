/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Buchi
public import Mathlib.Computability.DFA

/-!
# Limit-Deterministic Büchi Automata

This module develops limit-deterministic (semi-deterministic) Büchi automata (`LDBA`) over an
arbitrary input alphabet `α : Type u` and state space `σ : Type v` under standard Lean axioms.
States are partitioned into an initial nondeterministic component (`isAccCompᶜ`, allowing both
letter transitions `stepInit` and silent `ε`-transitions `epsStep`) and a deterministic accepting
component (`isAccComp`, closed under `stepAcc` and containing all accepting states `accept`).

## Main definitions

* `LDBA`: limit-deterministic Büchi automaton over alphabet `α` and state space `σ`.
* `LDBA.letterStep`: combined one-letter transition relation using `stepAcc` on `isAccComp` and
  `stepInit` outside `isAccComp`.
* `LDBA.IsLetterRunFrom`, `LDBA.IsEpsRunFrom`, `LDBA.IsAcceptingRun`: `ε`-free letter runs,
  general runs with `ε`-transitions in the initial component, and Büchi acceptance.
* `LDBA.AcceptsFrom`, `LDBA.Accepts`, `LDBA.languageFrom`, `LDBA.language`,
  `LDBA.letterLanguageFrom`, `LDBA.letterLanguage`: acceptance predicates and ω-languages.
* `LDBA.toNBA`: conversion of an `LDBA` to a nondeterministic Büchi automaton (`NBA`).
* `DFA.toLDBA`: canonical embedding of a deterministic finite automaton equipped with a Büchi
  acceptance set as an `ε`-free `LDBA`.
* `LDBA.eventuallyAlwaysTrueLDBA`: three-state `LDBA Bool (Fin 3)` witness recognizing the
  persistence ω-language ◇□ true.

## Main results

* `LDBA.IsEpsRunFrom.mem_isAccComp_of_le`, `LDBA.IsEpsRunFrom.succ_eq_of_mem_isAccComp`:
  permanence and determinism once a run enters the accepting component `isAccComp`.
* `LDBA.IsLetterRunFrom.toIsEpsRunFrom`, `LDBA.isEpsRunFrom_iff_of_epsStep_eq_empty`:
  equivalence of general runs and `ε`-free letter runs when `epsStep` is empty.
* `LDBA.language_toNBA_eq_letterLanguage`, `LDBA.language_toNBA_of_epsStep_eq_empty`:
  ω-language preservation under `LDBA.toNBA`.
* `DFA.mem_language_toLDBA_iff`: ω-language characterization of `DFA.toLDBA`.
* `LDBA.mem_language_eventuallyAlwaysTrueLDBA_iff`: acceptance characterization of the
  persistence witness `LDBA.eventuallyAlwaysTrueLDBA`.

## References

* C. Courcoubetis and M. Yannakakis, *The complexity of probabilistic verification*,
  J. ACM **42** (1995), 857–907, doi:10.1145/210332.210339, Zbl 0885.68109.
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008,
  ISBN 978-0-262-02649-9, Zbl 1179.68076.
* S. Sickert, J. Esparza, S. Jaax, and J. Křetínský, *Limit-deterministic Büchi automata for
  linear temporal logic*, in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer
  Science **9780**, Springer, 2016, 312–332, doi:10.1007/978-3-319-41540-6_17, Zbl 1411.68054.
* J. Esparza, J. Křetínský, J.-F. Raskin, and S. Sickert, *From LTL and limit-deterministic
  Büchi automata to deterministic parity automata*, in *TACAS 2017*, Lecture Notes in Computer
  Science **10205**, Springer, 2017, 426–442, doi:10.1007/978-3-662-54577-5_25.

## Tags

limit-deterministic Büchi automaton, semi-deterministic Büchi automaton, omega-regular language
-/

public section

universe u v w

/-! ### Limit-Deterministic Büchi Automata -/

/-- A Limit-Deterministic Büchi Automaton (`LDBA`) over input alphabet `α` and state space `σ`.
States in `isAccComp` form the deterministic accepting component, while states outside
`isAccComp` form the initial component permitting nondeterministic letter and `ε`-transitions. -/
@[ext]
structure LDBA (α : Type u) (σ : Type v) where
  /-- The deterministic accepting component $Q_{\mathrm{acc}} \subseteq Q$. -/
  isAccComp : Set σ
  /-- Nondeterministic letter transitions on the initial component. -/
  stepInit : σ → α → Set σ
  /-- Silent `ε`-transitions from the initial component. -/
  epsStep : σ → Set σ
  /-- Deterministic letter transition function on the accepting component. -/
  stepAcc : σ → α → σ
  /-- Invariance of the accepting component under `stepAcc`. -/
  stepAcc_mem : ∀ q ∈ isAccComp, ∀ a : α, stepAcc q a ∈ isAccComp
  /-- Set of initial states. -/
  start : Set σ
  /-- Set of Büchi accepting states, contained in `isAccComp`. -/
  accept : Set σ
  /-- Every accepting state belongs to the deterministic accepting component. -/
  accept_subset : accept ⊆ isAccComp

namespace LDBA

variable {α : Type u} {σ : Type v} (A : LDBA α σ)

/-- Combined one-letter successor set: singleton `{A.stepAcc q a}` on `A.isAccComp`, and
`A.stepInit q a` on the initial component. -/
@[expose]
noncomputable def letterStep (q : σ) (a : α) : Set σ := by
  classical
  exact if q ∈ A.isAccComp then {A.stepAcc q a} else A.stepInit q a

/-- Definitional unfolding of `LDBA.letterStep`. -/
lemma letterStep_def (q : σ) (a : α) :
    A.letterStep q a = by
      classical
      exact if q ∈ A.isAccComp then {A.stepAcc q a} else A.stepInit q a := rfl

/-- On states in `A.isAccComp`, `A.letterStep q a` reduces to the singleton `{A.stepAcc q a}`. -/
@[simp, grind =]
theorem letterStep_of_mem_isAccComp {q : σ} (hq : q ∈ A.isAccComp) (a : α) :
    A.letterStep q a = {A.stepAcc q a} := by
  classical
  simp [letterStep, hq]

/-- Outside `A.isAccComp`, `A.letterStep q a` coincides with `A.stepInit q a`. -/
@[simp, grind =]
theorem letterStep_of_notMem_isAccComp {q : σ} (hq : q ∉ A.isAccComp) (a : α) :
    A.letterStep q a = A.stepInit q a := by
  classical
  simp [letterStep, hq]

/-- Any letter successor of a state in `A.isAccComp` remains in `A.isAccComp`. -/
theorem mem_isAccComp_of_mem_letterStep {q q' : σ} {a : α}
    (hq : q ∈ A.isAccComp) (hstep : q' ∈ A.letterStep q a) :
    q' ∈ A.isAccComp := by
  rw [A.letterStep_of_mem_isAccComp hq, Set.mem_singleton_iff] at hstep
  rw [hstep]
  exact A.stepAcc_mem q hq a

/-! ### Runs and ω-languages -/

/-- An `ε`-free letter run `r : ℕ → σ` of `A` on `w : ℕ → α` starting at `q`. -/
@[expose]
def IsLetterRunFrom (q : σ) (w : ℕ → α) (r : ℕ → σ) : Prop :=
  r 0 = q ∧ ∀ i : ℕ, r (i + 1) ∈ A.letterStep (r i) (w i)

/-- Definitional unfolding of `LDBA.IsLetterRunFrom`. -/
lemma isLetterRunFrom_def (q : σ) (w : ℕ → α) (r : ℕ → σ) :
    A.IsLetterRunFrom q w r = (r 0 = q ∧ ∀ i : ℕ, r (i + 1) ∈ A.letterStep (r i) (w i)) := rfl

/-- A general run `(r, k)` of `A` on `w : ℕ → α` starting at `q`, where `k : ℕ → ℕ` records the
strictly increasing step indices at which letters `w i` are read and intermediate steps inside the
initial component follow `A.epsStep`. -/
@[expose]
def IsEpsRunFrom (q : σ) (w : ℕ → α) (r : ℕ → σ) (k : ℕ → ℕ) : Prop :=
  k 0 = 0 ∧ StrictMono k ∧ r 0 = q ∧
    (∀ i : ℕ, r (k i + 1) ∈ A.letterStep (r (k i)) (w i)) ∧
    (∀ i t : ℕ, k i + 1 ≤ t → t < k (i + 1) → r t ∉ A.isAccComp ∧ r (t + 1) ∈ A.epsStep (r t))

/-- Definitional unfolding of `LDBA.IsEpsRunFrom`. -/
lemma isEpsRunFrom_def (q : σ) (w : ℕ → α) (r : ℕ → σ) (k : ℕ → ℕ) :
    A.IsEpsRunFrom q w r k =
      (k 0 = 0 ∧ StrictMono k ∧ r 0 = q ∧
        (∀ i : ℕ, r (k i + 1) ∈ A.letterStep (r (k i)) (w i)) ∧
        (∀ i t : ℕ, k i + 1 ≤ t → t < k (i + 1) →
          r t ∉ A.isAccComp ∧ r (t + 1) ∈ A.epsStep (r t))) := rfl

/-- Büchi acceptance condition on a run `r : ℕ → σ`: `r` visits `A.accept` infinitely often. -/
@[expose]
def IsAcceptingRun (r : ℕ → σ) : Prop :=
  ∀ i : ℕ, ∃ j ≥ i, r j ∈ A.accept

/-- Definitional unfolding of `LDBA.IsAcceptingRun`. -/
lemma isAcceptingRun_def (r : ℕ → σ) :
    A.IsAcceptingRun r = (∀ i : ℕ, ∃ j ≥ i, r j ∈ A.accept) := rfl

/-- `A` accepts infinite word `w` from state `q` if there exists an accepting run from `q`. -/
@[expose]
def AcceptsFrom (q : σ) (w : ℕ → α) : Prop :=
  ∃ (r : ℕ → σ) (k : ℕ → ℕ), A.IsEpsRunFrom q w r k ∧ A.IsAcceptingRun r

/-- Definitional unfolding of `LDBA.AcceptsFrom`. -/
lemma acceptsFrom_def (q : σ) (w : ℕ → α) :
    A.AcceptsFrom q w =
      (∃ (r : ℕ → σ) (k : ℕ → ℕ), A.IsEpsRunFrom q w r k ∧ A.IsAcceptingRun r) := rfl

/-- Language of infinite words accepted by `A` starting from state `q`. -/
@[expose]
def languageFrom (q : σ) : Set (ℕ → α) :=
  {w | A.AcceptsFrom q w}

/-- Definitional unfolding of `LDBA.languageFrom`. -/
lemma languageFrom_def (q : σ) : A.languageFrom q = {w | A.AcceptsFrom q w} := rfl

/-- Membership characterization for `A.languageFrom q`. -/
@[simp, grind =]
theorem mem_languageFrom_iff (q : σ) (w : ℕ → α) :
    w ∈ A.languageFrom q ↔ A.AcceptsFrom q w := Iff.rfl

/-- `A` accepts infinite word `w` if it accepts `w` from some initial state in `A.start`. -/
@[expose]
def Accepts (w : ℕ → α) : Prop :=
  ∃ q ∈ A.start, A.AcceptsFrom q w

/-- Definitional unfolding of `LDBA.Accepts`. -/
lemma accepts_def (w : ℕ → α) : A.Accepts w = (∃ q ∈ A.start, A.AcceptsFrom q w) := rfl

/-- Language of infinite words accepted by `A`. -/
@[expose]
def language : Set (ℕ → α) :=
  {w | A.Accepts w}

/-- Definitional unfolding of `LDBA.language`. -/
lemma language_def : A.language = {w | A.Accepts w} := rfl

/-- Membership characterization for `A.language`. -/
@[simp, grind =]
theorem mem_language_iff (w : ℕ → α) : w ∈ A.language ↔ A.Accepts w := Iff.rfl

/-- Language of infinite words accepted from `q` via `ε`-free letter runs. -/
@[expose]
def letterLanguageFrom (q : σ) : Set (ℕ → α) :=
  {w | ∃ r : ℕ → σ, A.IsLetterRunFrom q w r ∧ A.IsAcceptingRun r}

/-- Definitional unfolding of `LDBA.letterLanguageFrom`. -/
lemma letterLanguageFrom_def (q : σ) :
    A.letterLanguageFrom q =
      {w | ∃ r : ℕ → σ, A.IsLetterRunFrom q w r ∧ A.IsAcceptingRun r} := rfl

/-- Language of infinite words accepted from `A.start` via `ε`-free letter runs. -/
@[expose]
def letterLanguage : Set (ℕ → α) :=
  {w | ∃ q ∈ A.start, w ∈ A.letterLanguageFrom q}

/-- Definitional unfolding of `LDBA.letterLanguage`. -/
lemma letterLanguage_def :
    A.letterLanguage = {w | ∃ q ∈ A.start, w ∈ A.letterLanguageFrom q} := rfl

/-! ### Determinism and permanence in the accepting component -/

variable {A}

private lemma exists_k_eq_of_not_eps {k : ℕ → ℕ} (hk0 : k 0 = 0) {m : ℕ}
    (hnot : ∀ i t : ℕ, k i + 1 ≤ t → t < k (i + 1) → m ≠ t) :
    ∀ (j : ℕ), m ≤ k j → ∃ i : ℕ, k i = m := by
  intro j
  induction j with
  | zero =>
    intro hm
    rw [hk0] at hm
    exact ⟨0, by omega⟩
  | succ j ih =>
    intro hm
    by_cases hle : m ≤ k j
    · exact ih hle
    · by_cases heq : m = k (j + 1)
      · exact ⟨j + 1, heq.symm⟩
      · exact False.elim (hnot j m (by omega) (by omega) rfl)

/-- Once a run of an `LDBA` enters `A.isAccComp` at step `n`, every subsequent step `m ≥ n`
remains in `A.isAccComp`. -/
theorem IsEpsRunFrom.mem_isAccComp_of_le {q : σ} {w : ℕ → α} {r : ℕ → σ} {k : ℕ → ℕ}
    (hr : A.IsEpsRunFrom q w r k) {n m : ℕ} (hn : r n ∈ A.isAccComp) (hnm : n ≤ m) :
    r m ∈ A.isAccComp := by
  obtain ⟨hk0, hmono, -, hletter, heps⟩ := hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    have hacc : r (n + d) ∈ A.isAccComp := ih (Nat.le_add_right n d)
    have hex : ∃ i : ℕ, k i = n + d :=
      exists_k_eq_of_not_eps hk0
        (fun i t h1 h2 heq ↦ (heps i t h1 h2).1 (heq ▸ hacc))
        (n + d) (hmono.id_le (n + d))
    obtain ⟨i, hi⟩ := hex
    rw [← Nat.add_assoc, ← hi]
    exact A.mem_isAccComp_of_mem_letterStep (hi ▸ hacc) (hletter i)

/-- Once a run of an `LDBA` is in `A.isAccComp` at letter index `i`, no `ε`-transitions occur
between `k i` and `k (i + 1)` (so `k (i + 1) = k i + 1`) and the next state is uniquely
determined by `A.stepAcc (r (k i)) (w i)`. -/
theorem IsEpsRunFrom.succ_eq_of_mem_isAccComp {q : σ} {w : ℕ → α} {r : ℕ → σ} {k : ℕ → ℕ}
    (hr : A.IsEpsRunFrom q w r k) {i : ℕ} (hi : r (k i) ∈ A.isAccComp) :
    k (i + 1) = k i + 1 ∧ r (k (i + 1)) = A.stepAcc (r (k i)) (w i) := by
  obtain ⟨-, hmono, -, hletter, heps⟩ := hr
  have hk_lt : k i + 1 ≤ k (i + 1) := hmono (Nat.lt_succ_self i)
  have hnext_mem : r (k i + 1) ∈ A.isAccComp :=
    A.mem_isAccComp_of_mem_letterStep hi (hletter i)
  have hk_eq : k (i + 1) = k i + 1 := by
    by_contra hne
    have hlt : k i + 1 < k (i + 1) := lt_of_le_of_ne hk_lt (Ne.symm hne)
    exact (heps i (k i + 1) le_rfl hlt).1 hnext_mem
  have hstep := hletter i
  rw [A.letterStep_of_mem_isAccComp hi, Set.mem_singleton_iff] at hstep
  exact ⟨hk_eq, hk_eq ▸ hstep⟩

/-- Every `ε`-free letter run embeds as a general run with `k = id`. -/
theorem IsLetterRunFrom.toIsEpsRunFrom {q : σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : A.IsLetterRunFrom q w r) :
    A.IsEpsRunFrom q w r id := by
  refine ⟨rfl, strictMono_id, hr.1, fun i ↦ hr.2 i, fun i t h1 h2 ↦ ?_⟩
  simp only [id_eq] at h1 h2
  omega

/-- When `A.epsStep` is empty everywhere, general runs coincide with `ε`-free letter runs. -/
theorem isEpsRunFrom_iff_of_epsStep_eq_empty (heps : ∀ q : σ, A.epsStep q = ∅)
    (q : σ) (w : ℕ → α) (r : ℕ → σ) :
    (∃ k : ℕ → ℕ, A.IsEpsRunFrom q w r k) ↔ A.IsLetterRunFrom q w r := by
  constructor
  · rintro ⟨k, hk0, hmono, hr0, hletter, hstep⟩
    have hkid : ∀ i : ℕ, k i = i := by
      intro i
      induction i with
      | zero => exact hk0
      | succ i ih =>
        have hlt : k i + 1 ≤ k (i + 1) := hmono (Nat.lt_succ_self i)
        by_contra hne
        have hlt' : k i + 1 < k (i + 1) := lt_of_le_of_ne hlt (by omega)
        have hmem := (hstep i (k i + 1) le_rfl hlt').2
        rw [heps] at hmem
        exact hmem
    refine ⟨hr0, fun i ↦ ?_⟩
    have hli := hletter i
    rw [hkid i] at hli
    exact hli
  · intro hr
    exact ⟨id, hr.toIsEpsRunFrom⟩

/-! ### Conversion to Nondeterministic Büchi Automata -/

variable (A)

/-- Forget the deterministic partition of an `LDBA` to view its letter transitions as an `NBA`. -/
@[expose]
noncomputable def toNBA : NBA α σ where
  step := A.letterStep
  start := A.start
  accept := A.accept

/-- Definitional unfolding of `LDBA.toNBA`. -/
lemma toNBA_def :
    A.toNBA = { step := A.letterStep, start := A.start, accept := A.accept } := rfl

/-- The transition relation of `A.toNBA` is `A.letterStep`. -/
@[simp]
theorem toNBA_step (q : σ) (a : α) : A.toNBA.step q a = A.letterStep q a := rfl

/-- The initial state set of `A.toNBA` is `A.start`. -/
@[simp]
theorem toNBA_start : A.toNBA.start = A.start := rfl

/-- The accepting state set of `A.toNBA` is `A.accept`. -/
@[simp]
theorem toNBA_accept : A.toNBA.accept = A.accept := rfl

/-- The ω-language of `A.toNBA` coincides with the `ε`-free letter language of `A`. -/
theorem language_toNBA_eq_letterLanguage :
    A.toNBA.language = A.letterLanguage := by
  ext w
  simp [NBA.mem_language_iff, NBA.accepts_def, NBA.acceptsFrom_def, NBA.isRunFrom_def,
    NBA.isAcceptingRun_def, letterLanguage, letterLanguageFrom, IsLetterRunFrom, IsAcceptingRun]

/-- For an `ε`-free `LDBA`, `A.toNBA.language` equals `A.language`. -/
theorem language_toNBA_of_epsStep_eq_empty (heps : ∀ q : σ, A.epsStep q = ∅) :
    A.toNBA.language = A.language := by
  rw [A.language_toNBA_eq_letterLanguage]
  ext w
  simp only [letterLanguage, letterLanguageFrom, Set.mem_ofPred_eq, mem_language_iff,
    Accepts, AcceptsFrom]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, hrun, hacc⟩
    exact ⟨r, id, hrun.toIsEpsRunFrom, hacc⟩
  · rintro ⟨r, k, hrun, hacc⟩
    exact ⟨r, (isEpsRunFrom_iff_of_epsStep_eq_empty heps q w r).mp ⟨k, hrun⟩, hacc⟩

end LDBA

/-! ### Embedding Deterministic Büchi Automata into LDBAs -/

namespace DFA

variable {α : Type u} {τ : Type w} (D : DFA α τ)

/-- View a deterministic finite automaton `D` equipped with a Büchi acceptance set `F : Set τ` as
an `LDBA` whose entire state space lies in the deterministic accepting component. -/
@[expose]
def toLDBA (F : Set τ) : LDBA α τ where
  isAccComp := Set.univ
  stepInit _ _ := ∅
  epsStep _ := ∅
  stepAcc := D.step
  stepAcc_mem _ _ _ := Set.mem_univ _
  start := {D.start}
  accept := F
  accept_subset := Set.subset_univ F

/-- Definitional unfolding of `DFA.toLDBA`. -/
lemma toLDBA_def (F : Set τ) :
    D.toLDBA F =
      { isAccComp := Set.univ
        stepInit := fun _ _ ↦ ∅
        epsStep := fun _ ↦ ∅
        stepAcc := D.step
        stepAcc_mem := fun _ _ _ ↦ Set.mem_univ _
        start := {D.start}
        accept := F
        accept_subset := Set.subset_univ F } := rfl

/-- An infinite word `w : ℕ → α` is accepted by `D.toLDBA F` iff the unique deterministic run
`n ↦ D.evalFrom D.start (List.ofFn (fun i : Fin n ↦ w i))` visits `F` infinitely often. -/
theorem mem_language_toLDBA_iff (F : Set τ) (w : ℕ → α) :
    w ∈ (D.toLDBA F).language ↔
      ∀ i : ℕ, ∃ j ≥ i, D.evalFrom D.start (List.ofFn (fun m : Fin j ↦ w m)) ∈ F := by
  have heps : ∀ q : τ, (D.toLDBA F).epsStep q = ∅ := fun _ ↦ rfl
  rw [← (D.toLDBA F).language_toNBA_of_epsStep_eq_empty heps]
  simp only [NBA.mem_language_iff, NBA.accepts_def, NBA.acceptsFrom_def]
  -- Step 1: characterize the unique deterministic letter run from `D.start`.
  have hrun_eq : ∀ r : ℕ → τ,
      (r 0 = D.start ∧ ∀ i : ℕ, r (i + 1) ∈ (D.toLDBA F).letterStep (r i) (w i)) ↔
        r = fun n : ℕ ↦ D.evalFrom D.start (List.ofFn (fun m : Fin n ↦ w m)) := by
    intro r
    have hacc : ∀ q : τ, q ∈ (D.toLDBA F).isAccComp := fun _ ↦ Set.mem_univ _
    simp only [(D.toLDBA F).letterStep_of_mem_isAccComp (hacc _), Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr0, hrstep⟩
      funext n
      induction n with
      | zero => simpa using hr0
      | succ n ih =>
        rw [hrstep n, ih, List.ofFn_succ_last, DFA.evalFrom_append_singleton]
        rfl
    · rintro rfl
      refine ⟨by simp, fun i ↦ ?_⟩
      dsimp only
      rw [List.ofFn_succ_last, DFA.evalFrom_append_singleton]
      rfl
  -- Step 2: match the accepting run condition on the unique run.
  constructor
  · rintro ⟨q, hq, r, hrun, hacc⟩
    rw [LDBA.toNBA_start] at hq
    change q ∈ ({D.start} : Set τ) at hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    change r 0 = D.start ∧ ∀ i : ℕ, r (i + 1) ∈ (D.toLDBA F).letterStep (r i) (w i) at hrun
    rw [hrun_eq] at hrun
    subst hrun
    exact hacc
  · intro hacc
    exact ⟨D.start, rfl, _, (hrun_eq _).mpr rfl, hacc⟩

end DFA

/-! ### Concrete 3-state LDBA witness for persistence `◇□ true` -/

namespace LDBA

/-- Standard 3-state `LDBA Bool (Fin 3)` recognizing the persistence ω-language ◇□ true:
state `0` (initial component) loops on any Boolean letter and can take an `ε`-transition to
state `1` (accepting component), where `1` stays at `1` on `true` and moves to the non-accepting
sink `2` on `false`. -/
@[expose]
def eventuallyAlwaysTrueLDBA : LDBA Bool (Fin 3) where
  isAccComp := {1, 2}
  stepInit q _ := if q = 0 then {0} else ∅
  epsStep q := if q = 0 then {1} else ∅
  stepAcc q b := if q = 1 ∧ b = true then 1 else 2
  stepAcc_mem q _ b := by
    by_cases h : q = 1 ∧ b = true <;> simp [h]
  start := {0}
  accept := {1}
  accept_subset := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simp [hx]

private lemma eventuallyAlwaysTrueLDBA_sink_trap {w : ℕ → Bool} {r : ℕ → Fin 3} {k : ℕ → ℕ}
    (hr : eventuallyAlwaysTrueLDBA.IsEpsRunFrom 0 w r k) {n : ℕ} (h2 : r (k n) = 2) (d : ℕ) :
    k (n + d) = k n + d ∧ r (k (n + d)) = 2 := by
  induction d with
  | zero => exact ⟨by simp, h2⟩
  | succ d ih =>
    have hmem : r (k (n + d)) ∈ eventuallyAlwaysTrueLDBA.isAccComp := by
      simp [eventuallyAlwaysTrueLDBA, ih.2]
    have hs := hr.succ_eq_of_mem_isAccComp hmem
    have hstep2 : eventuallyAlwaysTrueLDBA.stepAcc (r (k (n + d))) (w (n + d)) = 2 := by
      simp [eventuallyAlwaysTrueLDBA, ih.2]
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, hs.1, ih.1]; omega
    · rw [← Nat.add_assoc, hs.2, hstep2]

private lemma eventuallyAlwaysTrueLDBA_ne_two {w : ℕ → Bool} {r : ℕ → Fin 3} {k : ℕ → ℕ}
    (hr : eventuallyAlwaysTrueLDBA.IsEpsRunFrom 0 w r k)
    (hacc : eventuallyAlwaysTrueLDBA.IsAcceptingRun r) (n : ℕ) :
    r (k n) ≠ 2 := by
  intro h2
  obtain ⟨m, hm, hm1⟩ := hacc (k n)
  simp only [eventuallyAlwaysTrueLDBA, Set.mem_singleton_iff] at hm1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have htrap := eventuallyAlwaysTrueLDBA_sink_trap hr h2 d
  have hm1' : r (k (n + d)) = 1 := by rw [htrap.1]; exact hm1
  rw [hm1'] at htrap
  exact absurd htrap.2 (by decide)

/-- `eventuallyAlwaysTrueLDBA` accepts an infinite Boolean word `w : ℕ → Bool` iff `w` is
eventually constantly `true` (`∃ N, ∀ n ≥ N, w n = true`). -/
theorem mem_language_eventuallyAlwaysTrueLDBA_iff (w : ℕ → Bool) :
    w ∈ eventuallyAlwaysTrueLDBA.language ↔ ∃ N : ℕ, ∀ n ≥ N, w n = true := by
  simp only [mem_language_iff, Accepts, AcceptsFrom]
  constructor
  · -- Step 1: an accepting run eventually enters `1` and must read `true` forever after.
    rintro ⟨q, hq, r, k, hr, hacc⟩
    simp only [eventuallyAlwaysTrueLDBA, Set.mem_singleton_iff] at hq
    subst hq
    obtain ⟨j, -, hj1⟩ := hacc 0
    have hmem_acc : r j ∈ eventuallyAlwaysTrueLDBA.isAccComp :=
      eventuallyAlwaysTrueLDBA.accept_subset hj1
    have hstay : ∀ m ≥ j, r m ∈ eventuallyAlwaysTrueLDBA.isAccComp := fun m hm ↦
      hr.mem_isAccComp_of_le hmem_acc hm
    refine ⟨j, fun n hn ↦ ?_⟩
    have hrkn_acc : r (k n) ∈ eventuallyAlwaysTrueLDBA.isAccComp :=
      hstay (k n) (le_trans hn (hr.2.1.id_le n))
    have hrkn_one : r (k n) = 1 := by
      have hne2 := eventuallyAlwaysTrueLDBA_ne_two hr hacc n
      simp only [eventuallyAlwaysTrueLDBA, Set.mem_insert_iff, Set.mem_singleton_iff] at hrkn_acc
      rcases hrkn_acc with h1 | h2
      · exact h1
      · exact False.elim (hne2 h2)
    have hs := hr.succ_eq_of_mem_isAccComp hrkn_acc
    have hne2_next := eventuallyAlwaysTrueLDBA_ne_two hr hacc (n + 1)
    by_contra hwn
    apply hne2_next
    rw [hs.2]
    simp [eventuallyAlwaysTrueLDBA, hrkn_one, hwn]
  · -- Step 2: if `w n = true` for `n ≥ N`, jump from `0` to `1` via `ε` after reading `w N`.
    rintro ⟨N, hN⟩
    let r : ℕ → Fin 3 := fun t ↦ if t ≤ N + 1 then 0 else 1
    let k : ℕ → ℕ := fun i ↦ if i ≤ N then i else i + 1
    refine ⟨0, rfl, r, k, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [k]
    · intro a b hab
      by_cases ha : a ≤ N <;> by_cases hb : b ≤ N <;> simp only [k, ha, hb, ↓reduceIte] <;> omega
    · simp [r]
    · intro i
      by_cases hi : i ≤ N
      · have hnot : r (k i) ∉ eventuallyAlwaysTrueLDBA.isAccComp := by
          simp [eventuallyAlwaysTrueLDBA, r, k, hi, show i ≤ N + 1 by omega]
        rw [eventuallyAlwaysTrueLDBA.letterStep_of_notMem_isAccComp hnot]
        simp [eventuallyAlwaysTrueLDBA, r, k, hi,
          show i ≤ N + 1 by omega, show i + 1 ≤ N + 1 by omega]
      · have hge : N ≤ i := by omega
        have hmem : r (k i) ∈ eventuallyAlwaysTrueLDBA.isAccComp := by
          simp [eventuallyAlwaysTrueLDBA, r, k, hi, show ¬ i + 1 ≤ N + 1 by omega]
        rw [eventuallyAlwaysTrueLDBA.letterStep_of_mem_isAccComp hmem, Set.mem_singleton_iff]
        simp [eventuallyAlwaysTrueLDBA, r, k, hi,
          show ¬ i + 1 ≤ N + 1 by omega, show ¬ i + 2 ≤ N + 1 by omega, hN i hge]
    · intro i t h1 h2
      by_cases hi : i ≤ N
      · by_cases hi1 : i + 1 ≤ N
        · simp only [k, hi, hi1, ↓reduceIte] at h1 h2; omega
        · have hiN : i = N := by omega
          simp only [k, hiN, le_refl, ↓reduceIte, show ¬ N + 1 ≤ N by omega] at h1 h2
          have htN : t = N + 1 := by omega
          rw [htN]
          refine ⟨?_, ?_⟩
          · simp [eventuallyAlwaysTrueLDBA, r]
          · simp [eventuallyAlwaysTrueLDBA, r, show ¬ N + 2 ≤ N + 1 by omega]
      · have hi1 : ¬ i + 1 ≤ N := by omega
        simp only [k, hi, hi1, ↓reduceIte] at h1 h2; omega
    · intro i
      refine ⟨max i (N + 2), le_max_left _ _, ?_⟩
      simp [eventuallyAlwaysTrueLDBA, r, show ¬ max i (N + 2) ≤ N + 1 by omega]

end LDBA
