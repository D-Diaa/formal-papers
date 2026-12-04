module

public import PaperLib.Computability.Automata.MooreAutomaton.Defs

import Mathlib.Tactic.FinCases

/-!
# Moore-Output Nondeterministic Automata: Accessibility and Forced Co-Accessibility

This file develops the state-space pruning operators for Moore-output nondeterministic automata:
transition post-sets and pre-sets, the accessible state set `acSet` and accessible part `ac`,
the monotone forced predecessor operator `forcedPre`, iterative forced co-accessibility `coacIter`,
the co-accessible part `coac`, and the trim automaton `trim`. It also proves finite-state
stabilization of forced co-accessibility, language invariance of `ac`, unconditional
co-accessibility and trimness of `coac` and `trim`, existence of finite-horizon winning strategies,
and non-commutativity of `ac` and `coac`.

## Main definitions

* `PaperLib.MooreAutomaton.post`, `PaperLib.MooreAutomaton.pre`,
  `PaperLib.MooreAutomaton.postSet`, `PaperLib.MooreAutomaton.preSet`: One-step forward and
  backward transition neighborhoods for states and state subsets.
* `PaperLib.MooreAutomaton.acSet`, `PaperLib.MooreAutomaton.ac`,
  `PaperLib.MooreAutomaton.IsAccessible`: Reachable state set, accessible subautomaton, and
  accessibility predicate.
* `PaperLib.MooreAutomaton.forcedPre`, `PaperLib.MooreAutomaton.coacIter`,
  `PaperLib.MooreAutomaton.coacSet`, `PaperLib.MooreAutomaton.coac`,
  `PaperLib.MooreAutomaton.trim`, `PaperLib.MooreAutomaton.IsCoaccessible`,
  `PaperLib.MooreAutomaton.IsTrim`: Forced predecessor operator, co-accessibility iterates,
  co-accessible and trim subautomata, and co-accessibility/trimness predicates.
* `PaperLib.MooreAutomaton.CanForceMarked`: Inductive finite-horizon forced reachability predicate.

## Main results

* `PaperLib.MooreAutomaton.coacIter_mono`, `PaperLib.MooreAutomaton.coacIter_card_succ_eq`,
  `PaperLib.MooreAutomaton.coacSet_eq_coacIter_card`: Monotonicity and finite-state stabilization
  of `coacIter`.
* `PaperLib.MooreAutomaton.language_ac`, `PaperLib.MooreAutomaton.markedLanguage_ac`,
  `PaperLib.MooreAutomaton.ac_isAccessible`, `PaperLib.MooreAutomaton.coac_isCoaccessible`,
  `PaperLib.MooreAutomaton.trim_isTrim`: Language preservation and idempotence properties.
* `PaperLib.MooreAutomaton.mem_coacIter_iff_canForceMarked`,
  `PaperLib.MooreAutomaton.exists_winningStrategy_of_coacSet`: Inductive controlled reachability
  characterization and finite-horizon winning strategy extraction.
* `PaperLib.MooreAutomaton.nonCommuteWitness_trim_isEmpty`,
  `PaperLib.MooreAutomaton.nonCommuteWitness_ac_coac_marked_nonempty`: Four-state counterexample
  showing `ac` and `coac` do not commute.

## References

* C. G. Cassandras and S. Lafortune, *Introduction to Discrete Event Systems*, 3rd ed.,
  Springer, Cham (2021).
* P. J. Ramadge and W. M. Wonham, *Supervisory Control of a Class of Discrete Event Processes*,
  SIAM J. Control Optim. 25 (1987), 206–230, doi:10.1137/0325013.
* P. Tabuada, *Verification and Control of Hybrid Systems: A Symbolic Approach*,
  Springer, New York (2009).

## Tags

moore automaton, accessibility, forced co-accessibility, trim automaton, winning strategy
-/

public section

universe u v w

namespace PaperLib.MooreAutomaton

section PostPre

variable {X : Type u} {U : Type v} {Y : Type w}

/-- The post-set of state `x` under input `u`: all successor states reachable from `x` via `u`. -/
def post (T : MooreAutomaton X U Y) (x : X) (u : U) : Set X :=
  T.trans x u

/-- Definitional equality for `MooreAutomaton.post`. -/
theorem post_def (T : MooreAutomaton X U Y) (x : X) (u : U) :
    T.post x u = T.trans x u := by
  rfl

/-- Membership in `T.post x u`. -/
@[simp, grind =]
theorem mem_post_iff (T : MooreAutomaton X U Y) (x x' : X) (u : U) :
    x' ∈ T.post x u ↔ x' ∈ T.trans x u :=
  Iff.rfl

/-- The pre-set of state `x'` under input `u`: all states with a transition to `x'` via `u`. -/
def pre (T : MooreAutomaton X U Y) (x' : X) (u : U) : Set X :=
  { x | x' ∈ T.trans x u }

/-- Definitional equality for `MooreAutomaton.pre`. -/
theorem pre_def (T : MooreAutomaton X U Y) (x' : X) (u : U) :
    T.pre x' u = { x | x' ∈ T.trans x u } := by
  rfl

/-- Membership in `T.pre x' u`. -/
@[simp, grind =]
theorem mem_pre_iff (T : MooreAutomaton X U Y) (x x' : X) (u : U) :
    x ∈ T.pre x' u ↔ x' ∈ T.trans x u :=
  Iff.rfl

/-- The post-set of a state subset `S` under input `u`. -/
def postSet (T : MooreAutomaton X U Y) (S : Set X) (u : U) : Set X :=
  ⋃ x ∈ S, T.post x u

/-- Definitional equality for `MooreAutomaton.postSet`. -/
theorem postSet_def (T : MooreAutomaton X U Y) (S : Set X) (u : U) :
    T.postSet S u = ⋃ x ∈ S, T.post x u := by
  rfl

/-- Membership in `T.postSet S u`. -/
@[grind =]
theorem mem_postSet_iff (T : MooreAutomaton X U Y) (S : Set X) (u : U) (x' : X) :
    x' ∈ T.postSet S u ↔ ∃ x ∈ S, x' ∈ T.trans x u := by
  simp [postSet_def]

/-- The post-set of a singleton `{x}` under input `u` equals `T.post x u`. -/
@[simp, grind =]
theorem postSet_singleton (T : MooreAutomaton X U Y) (x : X) (u : U) :
    T.postSet {x} u = T.post x u := by
  ext x'
  simp [mem_postSet_iff]

/-- Monotonicity of `T.postSet · u` with respect to set inclusion. -/
theorem postSet_mono (T : MooreAutomaton X U Y) (u : U) :
    Monotone (fun S ↦ T.postSet S u) := by
  intro S₁ S₂ h x' hx'
  rw [mem_postSet_iff] at hx' ⊢
  obtain ⟨x, hxS₁, hx'⟩ := hx'
  exact ⟨x, h hxS₁, hx'⟩

/-- Congruence lemma for `MooreAutomaton.postSet` under subset inclusion. -/
@[gcongr]
theorem postSet_subset_postSet (T : MooreAutomaton X U Y) {S₁ S₂ : Set X} (u : U)
    (h : S₁ ⊆ S₂) : T.postSet S₁ u ⊆ T.postSet S₂ u :=
  T.postSet_mono u h

/-- The pre-set of a state subset `S` under input `u`: states whose `u`-post-set meets `S`. -/
def preSet (T : MooreAutomaton X U Y) (S : Set X) (u : U) : Set X :=
  { x | (T.post x u ∩ S).Nonempty }

/-- Definitional equality for `MooreAutomaton.preSet`. -/
theorem preSet_def (T : MooreAutomaton X U Y) (S : Set X) (u : U) :
    T.preSet S u = { x | (T.post x u ∩ S).Nonempty } := by
  rfl

/-- Characterization of membership in `T.preSet S u` in terms of `Set.Nonempty`. -/
theorem mem_preSet_iff_nonempty (T : MooreAutomaton X U Y) (S : Set X) (u : U) (x : X) :
    x ∈ T.preSet S u ↔ (T.post x u ∩ S).Nonempty :=
  Iff.rfl

/-- Membership in `T.preSet S u`. -/
@[grind =]
theorem mem_preSet_iff (T : MooreAutomaton X U Y) (S : Set X) (u : U) (x : X) :
    x ∈ T.preSet S u ↔ ∃ x' ∈ S, x' ∈ T.trans x u := by
  rw [mem_preSet_iff_nonempty]
  constructor
  · rintro ⟨x', hx'p, hx'S⟩
    exact ⟨x', hx'S, hx'p⟩
  · rintro ⟨x', hx'S, hx't⟩
    exact ⟨x', hx't, hx'S⟩

/-- The pre-set of a singleton `{x'}` under input `u` equals `T.pre x' u`. -/
@[simp, grind =]
theorem preSet_singleton (T : MooreAutomaton X U Y) (x' : X) (u : U) :
    T.preSet {x'} u = T.pre x' u := by
  ext x
  simp [mem_preSet_iff]

/-- Monotonicity of `T.preSet · u` with respect to set inclusion. -/
theorem preSet_mono (T : MooreAutomaton X U Y) (u : U) :
    Monotone (fun S ↦ T.preSet S u) := by
  intro S₁ S₂ h x hx
  rw [mem_preSet_iff] at hx ⊢
  obtain ⟨x', hx'S₁, hx'⟩ := hx
  exact ⟨x', h hx'S₁, hx'⟩

/-- Congruence lemma for `MooreAutomaton.preSet` under subset inclusion. -/
@[gcongr]
theorem preSet_subset_preSet (T : MooreAutomaton X U Y) {S₁ S₂ : Set X} (u : U)
    (h : S₁ ⊆ S₂) : T.preSet S₁ u ⊆ T.preSet S₂ u :=
  T.preSet_mono u h

end PostPre

section Accessibility

variable {X : Type u} {U : Type v} {Y : Type w}

/-- The accessible state set of `T`: states reachable from some initial state by a finite run. -/
def acSet (T : MooreAutomaton X U Y) : Set X :=
  { x | ∃ (l : ℕ) (r : T.Run l), r.state (Fin.last l) = x }

/-- Definitional equality for `MooreAutomaton.acSet`. -/
theorem acSet_def (T : MooreAutomaton X U Y) :
    T.acSet = { x | ∃ (l : ℕ) (r : T.Run l), r.state (Fin.last l) = x } := by
  rfl

/-- Characterization of membership in `T.acSet`. -/
theorem mem_acSet_iff (T : MooreAutomaton X U Y) (x : X) :
    x ∈ T.acSet ↔ ∃ (l : ℕ) (r : T.Run l), r.state (Fin.last l) = x :=
  Iff.rfl

/-- Every initial state of `T` belongs to `T.acSet`. -/
theorem init_subset_acSet (T : MooreAutomaton X U Y) : T.init ⊆ T.acSet :=
  fun x hx ↦ ⟨0, Run.single T x hx, Run.single_state T x hx (Fin.last 0)⟩

/-- Every state visited along a finite run of `T` belongs to `T.acSet`. -/
theorem run_state_mem_acSet {T : MooreAutomaton X U Y} {l : ℕ} (r : T.Run l)
    (t : Fin (l + 1)) : r.state t ∈ T.acSet := by
  have hk : t.val ≤ l := Nat.lt_succ_iff.mp t.isLt
  refine ⟨t.val, r.take t.val hk, ?_⟩
  rw [Run.take_state]
  congr 1

/-- Any transition target of an accessible state is accessible. -/
theorem trans_mem_acSet_of_mem_acSet {T : MooreAutomaton X U Y} {x x' : X} {u : U}
    (hx : x ∈ T.acSet) (hxx' : x' ∈ T.trans x u) : x' ∈ T.acSet := by
  obtain ⟨l, r, rfl⟩ := hx
  exact ⟨l + 1, r.snoc u x' hxx', Run.snoc_state_last r u x' hxx'⟩

/-- The accessible part of `T`, obtained by restricting `T` to `T.acSet`. -/
def ac (T : MooreAutomaton X U Y) : MooreAutomaton T.acSet U Y :=
  T.induce T.acSet

/-- Definitional equality for `MooreAutomaton.ac`. -/
theorem ac_def (T : MooreAutomaton X U Y) : T.ac = T.induce T.acSet := by
  rfl

/-- Initial states of `T.ac`. -/
@[simp, grind =]
theorem ac_init (T : MooreAutomaton X U Y) : T.ac.init = Subtype.val ⁻¹' T.init :=
  T.induce_init T.acSet

/-- Transition targets of `T.ac`. -/
@[simp, grind =]
theorem ac_trans (T : MooreAutomaton X U Y) (x : T.acSet) (u : U) :
    T.ac.trans x u = Subtype.val ⁻¹' T.trans x u :=
  T.induce_trans T.acSet x u

/-- Marked states of `T.ac`. -/
@[simp, grind =]
theorem ac_marked (T : MooreAutomaton X U Y) : T.ac.marked = Subtype.val ⁻¹' T.marked :=
  T.induce_marked T.acSet

/-- Output map of `T.ac`. -/
@[simp, grind =]
theorem ac_output (T : MooreAutomaton X U Y) (x : T.acSet) : T.ac.output x = T.output x :=
  T.induce_output T.acSet x

/-- `T.ac` embeds into `T` as a subautomaton via `Subtype.val`. -/
theorem isSubAutomaton_ac (T : MooreAutomaton X U Y) :
    T.ac.IsSubAutomaton T Subtype.val id id :=
  T.isSubAutomaton_induce T.acSet

/-- An automaton `T` is accessible if every state lies in `T.acSet`. -/
def IsAccessible (T : MooreAutomaton X U Y) : Prop :=
  T.acSet = Set.univ

/-- Definitional equality for `MooreAutomaton.IsAccessible`. -/
theorem isAccessible_def (T : MooreAutomaton X U Y) :
    T.IsAccessible = (T.acSet = Set.univ) := by
  rfl

/-- Characterization of `MooreAutomaton.IsAccessible`. -/
@[simp, grind =]
theorem isAccessible_iff (T : MooreAutomaton X U Y) :
    T.IsAccessible ↔ T.acSet = Set.univ :=
  Iff.rfl

/-- Pointwise characterization of `MooreAutomaton.IsAccessible`. -/
theorem isAccessible_iff_forall (T : MooreAutomaton X U Y) :
    T.IsAccessible ↔ ∀ x, x ∈ T.acSet :=
  Set.eq_univ_iff_forall

private def liftAcRun (T : MooreAutomaton X U Y) {l : ℕ} (r : T.Run l) : T.ac.Run l where
  state t := ⟨r.state t, run_state_mem_acSet r t⟩
  input := r.input
  init_mem := by simpa using r.init_mem
  step_mem t := by simpa using r.step_mem t

private lemma outputWord_liftAcRun (T : MooreAutomaton X U Y) {l : ℕ} (r : T.Run l) :
    (liftAcRun T r).outputWord = r.outputWord := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    rw [Run.getElem_outputWord, Run.getElem_outputWord, ac_output]
    rfl

/-- Restricting to the accessible part preserves the output language. -/
@[simp]
theorem language_ac (T : MooreAutomaton X U Y) : T.ac.language = T.language := by
  apply le_antisymm
  · exact T.induce_language_le T.acSet
  · intro w hw
    obtain ⟨l, r, rfl⟩ := (T.mem_language_iff w).mp hw
    exact (T.ac.mem_language_iff _).mpr ⟨l, liftAcRun T r, outputWord_liftAcRun T r⟩

/-- Restricting to the accessible part preserves the marked output language. -/
@[simp]
theorem markedLanguage_ac (T : MooreAutomaton X U Y) :
    T.ac.markedLanguage = T.markedLanguage := by
  apply le_antisymm
  · exact T.induce_markedLanguage_le T.acSet
  · intro w hw
    obtain ⟨l, r, hr, rfl⟩ := (T.mem_markedLanguage_iff w).mp hw
    refine (T.ac.mem_markedLanguage_iff _).mpr ⟨l, liftAcRun T r, ?_, outputWord_liftAcRun T r⟩
    rw [Run.isMarked_iff, ac_marked]
    simpa [Run.isMarked_iff, liftAcRun] using hr

/-- The accessible part `T.ac` is accessible. -/
theorem ac_isAccessible (T : MooreAutomaton X U Y) : T.ac.IsAccessible := by
  rw [isAccessible_iff_forall]
  intro x
  obtain ⟨l, r, hr⟩ := x.2
  refine ⟨l, liftAcRun T r, ?_⟩
  ext
  exact hr

/-- Restricting a finite automaton to any state subset yields a finite automaton. -/
theorem induce_isFinite {T : MooreAutomaton X U Y} (h : T.IsFinite) (S : Set X) :
    (T.induce S).IsFinite := by
  rw [isFinite_iff] at h ⊢
  exact ⟨@Subtype.finite X h.1 _, h.2⟩

/-- The accessible part of a finite automaton is finite. -/
theorem ac_isFinite {T : MooreAutomaton X U Y} (h : T.IsFinite) : T.ac.IsFinite :=
  induce_isFinite h T.acSet

end Accessibility

section ForcedCoaccessibility

variable {X : Type u} {U : Type v} {Y : Type w}

/-- The forced predecessor operator on state subsets: states already in `S` or having an input `u`
whose `u`-post-set is nonempty and contained in `S`. The intersection clause
`(T.post x u ∩ S).Nonempty` is redundant in the presence of `T.post x u ⊆ S`; see
`mem_forcedPre_iff_nonempty` for the simplified characterization. -/
def forcedPre (T : MooreAutomaton X U Y) (S : Set X) : Set X :=
  S ∪ { x | ∃ u, (T.post x u ∩ S).Nonempty ∧ T.post x u ⊆ S }

/-- Definitional equality for `MooreAutomaton.forcedPre`. -/
theorem forcedPre_def (T : MooreAutomaton X U Y) (S : Set X) :
    T.forcedPre S = S ∪ { x | ∃ u, (T.post x u ∩ S).Nonempty ∧ T.post x u ⊆ S } := by
  rfl

/-- Membership in `T.forcedPre S`. -/
@[grind =]
theorem mem_forcedPre_iff (T : MooreAutomaton X U Y) (S : Set X) (x : X) :
    x ∈ T.forcedPre S ↔ x ∈ S ∨ ∃ u, (T.post x u ∩ S).Nonempty ∧ T.post x u ⊆ S :=
  Iff.rfl

/-- Characterization of `T.forcedPre S` using `(T.post x u).Nonempty`. -/
theorem mem_forcedPre_iff_nonempty (T : MooreAutomaton X U Y) (S : Set X) (x : X) :
    x ∈ T.forcedPre S ↔ x ∈ S ∨ ∃ u, (T.post x u).Nonempty ∧ T.post x u ⊆ S := by
  rw [mem_forcedPre_iff]
  constructor
  · rintro (hx | ⟨u, ⟨x', hx'p, _⟩, hsub⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨u, ⟨x', hx'p⟩, hsub⟩
  · rintro (hx | ⟨u, ⟨x', hx'p⟩, hsub⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨u, ⟨x', hx'p, hsub hx'p⟩, hsub⟩

/-- Any subset `S` is contained in `T.forcedPre S`. -/
theorem subset_forcedPre (T : MooreAutomaton X U Y) (S : Set X) : S ⊆ T.forcedPre S :=
  Set.subset_union_left

/-- Monotonicity of `T.forcedPre` with respect to set inclusion. -/
theorem forcedPre_mono (T : MooreAutomaton X U Y) : Monotone T.forcedPre := by
  intro S₁ S₂ h x hx
  rw [mem_forcedPre_iff] at hx ⊢
  rcases hx with hx | ⟨u, ⟨x', hx'p, hx'S₁⟩, hsub⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨u, ⟨x', hx'p, h hx'S₁⟩, hsub.trans h⟩

/-- Congruence lemma for `MooreAutomaton.forcedPre` under subset inclusion. -/
@[gcongr]
theorem forcedPre_subset_forcedPre (T : MooreAutomaton X U Y) {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    T.forcedPre S₁ ⊆ T.forcedPre S₂ :=
  T.forcedPre_mono h

/-- When `T.trans x u` is a subsingleton containing a state in `S`, `x` lies in `T.forcedPre S`. -/
theorem mem_forcedPre_of_subsingleton {T : MooreAutomaton X U Y} {S : Set X} {x x' : X} {u : U}
    (hsub : (T.trans x u).Subsingleton) (hxx' : x' ∈ T.trans x u) (hx'S : x' ∈ S) :
    x ∈ T.forcedPre S := by
  rw [mem_forcedPre_iff]
  refine Or.inr ⟨u, ⟨x', hxx', hx'S⟩, fun y hy ↦ ?_⟩
  rwa [hsub hy hxx']

/-- Iterated forced co-accessibility sets starting from `T.marked`. -/
def coacIter (T : MooreAutomaton X U Y) : ℕ → Set X
  | 0 => T.marked
  | k + 1 => T.forcedPre (T.coacIter k)

/-- The `0`-th forced co-accessibility iterate is `T.marked`. -/
@[simp, grind =]
theorem coacIter_zero (T : MooreAutomaton X U Y) : T.coacIter 0 = T.marked := by
  rfl

/-- The `(k + 1)`-st forced co-accessibility iterate is `T.forcedPre (T.coacIter k)`. -/
@[simp, grind =]
theorem coacIter_succ (T : MooreAutomaton X U Y) (k : ℕ) :
    T.coacIter (k + 1) = T.forcedPre (T.coacIter k) := by
  rfl

/-- The forced co-accessible state set of `T`, defined as `⋃ k, T.coacIter k`. This captures
uniformly bounded finite-horizon forced co-accessibility (states from which `T.marked` can be
forced in at most `k` steps for some `k : ℕ`), which coincides with the least fixed point of
`T.forcedPre` on finite or finitely branching automata, rather than classical existential
co-accessibility. -/
def coacSet (T : MooreAutomaton X U Y) : Set X :=
  ⋃ k, T.coacIter k

/-- Definitional equality for `MooreAutomaton.coacSet`. -/
theorem coacSet_def (T : MooreAutomaton X U Y) : T.coacSet = ⋃ k, T.coacIter k := by
  rfl

/-- Membership in `T.coacSet`. -/
@[grind =]
theorem mem_coacSet_iff (T : MooreAutomaton X U Y) (x : X) :
    x ∈ T.coacSet ↔ ∃ k, x ∈ T.coacIter k :=
  Set.mem_iUnion

/-- Every marked state of `T` belongs to `T.coacSet`. -/
theorem marked_subset_coacSet (T : MooreAutomaton X U Y) : T.marked ⊆ T.coacSet :=
  fun _ hx ↦ (T.mem_coacSet_iff _).mpr ⟨0, hx⟩

/-- Each iterate `T.coacIter k` is contained in `T.coacSet`. -/
theorem coacIter_subset_coacSet (T : MooreAutomaton X U Y) (k : ℕ) :
    T.coacIter k ⊆ T.coacSet :=
  Set.subset_iUnion T.coacIter k

/-- The forced co-accessible part of `T`, obtained by restricting `T` to `T.coacSet`. -/
def coac (T : MooreAutomaton X U Y) : MooreAutomaton T.coacSet U Y :=
  T.induce T.coacSet

/-- Definitional equality for `MooreAutomaton.coac`. -/
theorem coac_def (T : MooreAutomaton X U Y) : T.coac = T.induce T.coacSet := by
  rfl

/-- Initial states of `T.coac`. -/
@[simp, grind =]
theorem coac_init (T : MooreAutomaton X U Y) : T.coac.init = Subtype.val ⁻¹' T.init :=
  T.induce_init T.coacSet

/-- Transition targets of `T.coac`. -/
@[simp, grind =]
theorem coac_trans (T : MooreAutomaton X U Y) (x : T.coacSet) (u : U) :
    T.coac.trans x u = Subtype.val ⁻¹' T.trans x u :=
  T.induce_trans T.coacSet x u

/-- Marked states of `T.coac`. -/
@[simp, grind =]
theorem coac_marked (T : MooreAutomaton X U Y) : T.coac.marked = Subtype.val ⁻¹' T.marked :=
  T.induce_marked T.coacSet

/-- Output map of `T.coac`. -/
@[simp, grind =]
theorem coac_output (T : MooreAutomaton X U Y) (x : T.coacSet) :
    T.coac.output x = T.output x :=
  T.induce_output T.coacSet x

/-- `T.coac` embeds into `T` as a subautomaton via `Subtype.val`. -/
theorem isSubAutomaton_coac (T : MooreAutomaton X U Y) :
    T.coac.IsSubAutomaton T Subtype.val id id :=
  T.isSubAutomaton_induce T.coacSet

/-- The co-accessible part of a finite automaton is finite. -/
theorem coac_isFinite {T : MooreAutomaton X U Y} (h : T.IsFinite) : T.coac.IsFinite :=
  induce_isFinite h T.coacSet

/-- The trim of `T`, defined as `T.coac.ac`. -/
def trim (T : MooreAutomaton X U Y) : MooreAutomaton T.coac.acSet U Y :=
  T.coac.ac

/-- Definitional equality for `MooreAutomaton.trim`. -/
theorem trim_def (T : MooreAutomaton X U Y) : T.trim = T.coac.ac := by
  rfl

/-- Initial states of `T.trim`. -/
@[simp, grind =]
theorem trim_init (T : MooreAutomaton X U Y) :
    T.trim.init = Subtype.val ⁻¹' (Subtype.val ⁻¹' T.init) := by
  rw [trim_def, ac_init, coac_init]

/-- Transition targets of `T.trim`. -/
@[simp, grind =]
theorem trim_trans (T : MooreAutomaton X U Y) (x : T.coac.acSet) (u : U) :
    T.trim.trans x u = Subtype.val ⁻¹' (Subtype.val ⁻¹' T.trans x.1.1 u) := by
  rw [trim_def, ac_trans, coac_trans]

/-- Marked states of `T.trim`. -/
@[simp, grind =]
theorem trim_marked (T : MooreAutomaton X U Y) :
    T.trim.marked = Subtype.val ⁻¹' (Subtype.val ⁻¹' T.marked) := by
  rw [trim_def, ac_marked, coac_marked]

/-- Output map of `T.trim`. -/
@[simp, grind =]
theorem trim_output (T : MooreAutomaton X U Y) (x : T.coac.acSet) :
    T.trim.output x = T.output x.1.1 := by
  rw [trim_def, ac_output, coac_output]

/-- `T.trim` embeds into `T` as a subautomaton via `Subtype.val ∘ Subtype.val`. -/
theorem isSubAutomaton_trim (T : MooreAutomaton X U Y) :
    T.trim.IsSubAutomaton T (Subtype.val ∘ Subtype.val) id id :=
  (T.isSubAutomaton_coac).comp T.coac.isSubAutomaton_ac

/-- The output language of `T.trim` equals that of `T.coac`. -/
@[simp]
theorem language_trim (T : MooreAutomaton X U Y) : T.trim.language = T.coac.language :=
  T.coac.language_ac

/-- The marked output language of `T.trim` equals that of `T.coac`. -/
@[simp]
theorem markedLanguage_trim (T : MooreAutomaton X U Y) :
    T.trim.markedLanguage = T.coac.markedLanguage :=
  T.coac.markedLanguage_ac

/-- The output language of `T.trim` is contained in that of `T`. -/
theorem trim_language_le (T : MooreAutomaton X U Y) : T.trim.language ≤ T.language := by
  simpa using (T.isSubAutomaton_trim).language_le

/-- The marked output language of `T.trim` is contained in that of `T`. -/
theorem trim_markedLanguage_le (T : MooreAutomaton X U Y) :
    T.trim.markedLanguage ≤ T.markedLanguage := by
  simpa using (T.isSubAutomaton_trim).markedLanguage_le

/-- The trim of a finite automaton is finite. -/
theorem trim_isFinite {T : MooreAutomaton X U Y} (h : T.IsFinite) : T.trim.IsFinite :=
  ac_isFinite (coac_isFinite h)

/-- An automaton `T` is forced co-accessible if every state lies in `T.coacSet`, i.e., every
state admits a bounded finite-horizon strategy forcing arrival in `T.marked` (as opposed to
classical existential co-accessibility). -/
def IsCoaccessible (T : MooreAutomaton X U Y) : Prop :=
  T.coacSet = Set.univ

/-- Definitional equality for `MooreAutomaton.IsCoaccessible`. -/
theorem isCoaccessible_def (T : MooreAutomaton X U Y) :
    T.IsCoaccessible = (T.coacSet = Set.univ) := by
  rfl

/-- Characterization of `MooreAutomaton.IsCoaccessible`. -/
@[simp, grind =]
theorem isCoaccessible_iff (T : MooreAutomaton X U Y) :
    T.IsCoaccessible ↔ T.coacSet = Set.univ :=
  Iff.rfl

/-- Pointwise characterization of `MooreAutomaton.IsCoaccessible`. -/
theorem isCoaccessible_iff_forall (T : MooreAutomaton X U Y) :
    T.IsCoaccessible ↔ ∀ x, x ∈ T.coacSet :=
  Set.eq_univ_iff_forall

/-- An automaton `T` is trim if it is both accessible and co-accessible. -/
def IsTrim (T : MooreAutomaton X U Y) : Prop :=
  T.IsAccessible ∧ T.IsCoaccessible

/-- Definitional equality for `MooreAutomaton.IsTrim`. -/
theorem isTrim_def (T : MooreAutomaton X U Y) :
    T.IsTrim = (T.IsAccessible ∧ T.IsCoaccessible) := by
  rfl

/-- Characterization of `MooreAutomaton.IsTrim`. -/
@[simp, grind =]
theorem isTrim_iff (T : MooreAutomaton X U Y) :
    T.IsTrim ↔ T.IsAccessible ∧ T.IsCoaccessible :=
  Iff.rfl

end ForcedCoaccessibility

section Stabilization

variable {X : Type u} {U : Type v} {Y : Type w}

/-- The sequence `k ↦ T.coacIter k` is monotone (nondecreasing). -/
theorem coacIter_mono (T : MooreAutomaton X U Y) : Monotone T.coacIter :=
  monotone_nat_of_le_succ fun k ↦ T.subset_forcedPre (T.coacIter k)

/-- Congruence lemma for `MooreAutomaton.coacIter` under `≤`. -/
@[gcongr]
theorem coacIter_subset_coacIter (T : MooreAutomaton X U Y) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    T.coacIter k₁ ⊆ T.coacIter k₂ :=
  T.coacIter_mono h

/-- Once two consecutive iterates coincide, all subsequent iterates remain equal to
`T.coacIter k`. -/
theorem coacIter_eq_of_succ_eq {T : MooreAutomaton X U Y} {k m : ℕ}
    (h : T.coacIter (k + 1) = T.coacIter k) (hkm : k ≤ m) :
    T.coacIter m = T.coacIter k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [coacIter_succ, ih, ← coacIter_succ, h]

/-- Once `T.coacIter (k + 1) = T.coacIter k`, the full co-accessible set equals `T.coacIter k`. -/
theorem coacSet_eq_coacIter_of_succ_eq {T : MooreAutomaton X U Y} {k : ℕ}
    (h : T.coacIter (k + 1) = T.coacIter k) : T.coacSet = T.coacIter k := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_coacSet_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rcases le_total m k with hmk | hkm
    · exact T.coacIter_mono hmk hm
    · rwa [← coacIter_eq_of_succ_eq h hkm]
  · exact T.coacIter_subset_coacSet k

/-- Over a finite state space `X`, `coacIter` stabilizes by step `Fintype.card X`. -/
theorem coacIter_card_succ_eq (T : MooreAutomaton X U Y) [Fintype X] :
    T.coacIter (Fintype.card X + 1) = T.coacIter (Fintype.card X) := by
  classical
  by_contra hne
  have hstep : ∀ k ≤ Fintype.card X, T.coacIter k ⊂ T.coacIter (k + 1) := by
    intro k hk
    refine ssubset_iff_subset_ne.mpr ⟨T.coacIter_mono (Nat.le_succ k), ?_⟩
    intro heq
    have h1 := coacIter_eq_of_succ_eq heq.symm (Nat.le_succ_of_le hk)
    have h2 := coacIter_eq_of_succ_eq heq.symm hk
    exact hne (h1.trans h2.symm)
  have hcard : ∀ k ≤ Fintype.card X + 1, k ≤ (T.coacIter k).toFinset.card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k ≤ Fintype.card X := Nat.succ_le_succ_iff.mp hk
      have hss := Set.toFinset_ssubset_toFinset.mpr (hstep k hk')
      have hlt := Finset.card_lt_card hss
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hk')) hlt)
  have hle := hcard (Fintype.card X + 1) le_rfl
  have huniv := (T.coacIter (Fintype.card X + 1)).toFinset.card_le_univ
  omega

/-- Over a finite state space `X`, `T.coacSet` equals `T.coacIter (Fintype.card X)`. -/
theorem coacSet_eq_coacIter_card (T : MooreAutomaton X U Y) [Fintype X] :
    T.coacSet = T.coacIter (Fintype.card X) :=
  coacSet_eq_coacIter_of_succ_eq T.coacIter_card_succ_eq

private lemma preimage_coacIter_subset_induce (T : MooreAutomaton X U Y) (S : Set X)
    (hclosed : ∀ x ∈ S, ∀ k u, T.post x u ⊆ T.coacIter k → T.post x u ⊆ S) (k : ℕ) :
    Subtype.val ⁻¹' T.coacIter k ⊆ (T.induce S).coacIter k := by
  induction k with
  | zero =>
    intro x hx
    simpa [induce_marked] using hx
  | succ k ih =>
    intro x hx
    rw [Set.mem_preimage, coacIter_succ, mem_forcedPre_iff] at hx
    rw [coacIter_succ, mem_forcedPre_iff]
    rcases hx with hx | ⟨u, ⟨x', hx'p, hx'k⟩, hsub⟩
    · exact Or.inl (ih hx)
    · have hsubS : T.post x.1 u ⊆ S := hclosed x.1 x.2 k u hsub
      refine Or.inr ⟨u, ⟨⟨x', hsubS hx'p⟩, ?_, ih hx'k⟩, fun y hy ↦ ?_⟩
      · simpa [induce_trans] using hx'p
      · exact ih (hsub (by simpa [induce_trans] using hy))

/-- The forced co-accessible part `T.coac` is unconditionally co-accessible. -/
theorem coac_isCoaccessible (T : MooreAutomaton X U Y) : T.coac.IsCoaccessible := by
  rw [isCoaccessible_iff_forall]
  intro x
  obtain ⟨k, hk⟩ := (T.mem_coacSet_iff x.1).mp x.2
  refine (T.coac.mem_coacSet_iff x).mpr ⟨k, ?_⟩
  exact preimage_coacIter_subset_induce T T.coacSet
    (fun _ _ k _ hsub ↦ hsub.trans (T.coacIter_subset_coacSet k)) k hk

/-- Restricting a co-accessible automaton to its accessible part preserves co-accessibility. -/
theorem ac_isCoaccessible_of_isCoaccessible {T : MooreAutomaton X U Y} (h : T.IsCoaccessible) :
    T.ac.IsCoaccessible := by
  rw [isCoaccessible_iff_forall] at h ⊢
  intro x
  obtain ⟨k, hk⟩ := (T.mem_coacSet_iff x.1).mp (h x.1)
  refine (T.ac.mem_coacSet_iff x).mpr ⟨k, ?_⟩
  exact preimage_coacIter_subset_induce T T.acSet
    (fun _ hx _ _ _ _ hy ↦ trans_mem_acSet_of_mem_acSet hx hy) k hk

/-- The trim automaton `T.trim` is unconditionally trim (both accessible and co-accessible). -/
theorem trim_isTrim (T : MooreAutomaton X U Y) : T.trim.IsTrim :=
  ⟨T.coac.ac_isAccessible, ac_isCoaccessible_of_isCoaccessible T.coac_isCoaccessible⟩

/-- Controlled finite-horizon reachability of `T.marked`: `T.CanForceMarked k x` holds if from `x`
one can force arrival in `T.marked` in at most `k` steps against adversarial nondeterminism. -/
inductive CanForceMarked (T : MooreAutomaton X U Y) : ℕ → X → Prop
  /-- Any marked state reaches `T.marked` in `0` (and hence in `k`) steps. -/
  | marked {k : ℕ} {x : X} (hx : x ∈ T.marked) : CanForceMarked T k x
  /-- If input `u` has nonempty `u`-post-set whose states can all force arrival in `k` steps, then
  `x` can force arrival in `k + 1` steps. -/
  | step {k : ℕ} {x : X} (u : U) (hne : (T.trans x u).Nonempty)
      (hstep : ∀ x' ∈ T.trans x u, CanForceMarked T k x') :
      CanForceMarked T (k + 1) x

private lemma canForceMarked_succ {T : MooreAutomaton X U Y} {k : ℕ} {x : X}
    (h : T.CanForceMarked k x) : T.CanForceMarked (k + 1) x := by
  induction h with
  | marked hx => exact CanForceMarked.marked hx
  | step u hne _ ih => exact CanForceMarked.step u hne (fun x' hx' ↦ ih x' hx')

/-- Horizon monotonicity of `MooreAutomaton.CanForceMarked`. -/
theorem CanForceMarked.mono {T : MooreAutomaton X U Y} {k m : ℕ} {x : X} (hkm : k ≤ m)
    (h : T.CanForceMarked k x) : T.CanForceMarked m x := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact canForceMarked_succ ih

/-- Equivalence between membership in `T.coacIter k` and `T.CanForceMarked k x`. -/
theorem mem_coacIter_iff_canForceMarked (T : MooreAutomaton X U Y) (k : ℕ) (x : X) :
    x ∈ T.coacIter k ↔ T.CanForceMarked k x := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro hx
      exact CanForceMarked.marked hx
    · intro h
      cases h with
      | marked hx => exact hx
  | succ k ih =>
    constructor
    · intro hx
      rw [coacIter_succ, mem_forcedPre_iff] at hx
      rcases hx with hx | ⟨u, ⟨x', hx'p, _⟩, hsub⟩
      · exact ((ih x).mp hx).mono (Nat.le_succ k)
      · exact CanForceMarked.step u ⟨x', hx'p⟩ (fun y hy ↦ (ih y).mp (hsub hy))
    · intro h
      cases h with
      | marked hx =>
        exact T.coacIter_mono (Nat.zero_le (k + 1)) hx
      | step u hne hstep =>
        rw [coacIter_succ, mem_forcedPre_iff]
        obtain ⟨x', hx'⟩ := hne
        refine Or.inr ⟨u, ⟨x', hx', (ih x').mpr (hstep x' hx')⟩, ?_⟩
        intro y hy
        exact (ih y).mpr (hstep y hy)

/-- One-step elimination for `T.coacIter (k + 1)`: either `x ∈ T.marked` or some input `u` has
nonempty `u`-post-set contained in `T.coacIter k`. -/
theorem mem_coacIter_succ_elim {T : MooreAutomaton X U Y} {k : ℕ} {x : X}
    (hx : x ∈ T.coacIter (k + 1)) :
    x ∈ T.marked ∨ ∃ u, (T.trans x u).Nonempty ∧ T.trans x u ⊆ T.coacIter k := by
  induction k generalizing x with
  | zero =>
    rw [coacIter_succ, mem_forcedPre_iff_nonempty] at hx
    rcases hx with hx | ⟨u, hne, hsub⟩
    · exact Or.inl hx
    · exact Or.inr ⟨u, hne, hsub⟩
  | succ k ih =>
    rw [coacIter_succ, mem_forcedPre_iff_nonempty] at hx
    rcases hx with hx | ⟨u, hne, hsub⟩
    · rcases ih hx with hxm | ⟨u, hne, hsub⟩
      · exact Or.inl hxm
      · exact Or.inr ⟨u, hne, hsub.trans (T.coacIter_mono (Nat.le_succ _))⟩
    · exact Or.inr ⟨u, hne, hsub⟩

/-- Every state in `T.coacSet` admits a stationary feedback strategy `strat : X → U` and a
strictly decreasing rank function `rank : X → ℕ` driving all transitions from `T.coacSet \ T.marked`
back into `T.coacSet` until reaching `T.marked`. -/
theorem exists_winningStrategy_of_coacSet (T : MooreAutomaton X U Y) [Nonempty U] :
    ∃ (strat : X → U) (rank : X → ℕ),
      ∀ x ∈ T.coacSet, x ∉ T.marked →
        (T.trans x (strat x)).Nonempty ∧
          ∀ x' ∈ T.trans x (strat x), x' ∈ T.coacSet ∧ rank x' < rank x := by
  classical
  let rank : X → ℕ := fun x ↦
    if hx : x ∈ T.coacSet then Nat.find ((T.mem_coacSet_iff x).mp hx) else 0
  have hstep : ∀ x, x ∈ T.coacSet → x ∉ T.marked →
      ∃ u, (T.trans x u).Nonempty ∧
        ∀ x' ∈ T.trans x u, x' ∈ T.coacSet ∧ rank x' < rank x := by
    intro x hx hxm
    let k := Nat.find ((T.mem_coacSet_iff x).mp hx)
    have hxk : x ∈ T.coacIter k := Nat.find_spec ((T.mem_coacSet_iff x).mp hx)
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hxm
      rw [hk0, coacIter_zero] at hxk
      exact hxk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hxm' : x ∉ T.coacIter m := Nat.find_min ((T.mem_coacSet_iff x).mp hx) (by omega)
    rw [hm, coacIter_succ, mem_forcedPre_iff_nonempty] at hxk
    rcases hxk with hxm'' | ⟨u, hne, hsub⟩
    · exact absurd hxm'' hxm'
    · refine ⟨u, hne, fun x' hx' ↦ ?_⟩
      have hx'm : x' ∈ T.coacIter m := hsub hx'
      have hx'c : x' ∈ T.coacSet := T.coacIter_subset_coacSet m hx'm
      refine ⟨hx'c, ?_⟩
      have hfind_le : Nat.find ((T.mem_coacSet_iff x').mp hx'c) ≤ m := Nat.find_le hx'm
      have hrx' : rank x' = Nat.find ((T.mem_coacSet_iff x').mp hx'c) := by
        dsimp only [rank]
        split_ifs
        rfl
      have hrx : rank x = k := by
        dsimp only [rank]
        split_ifs
        rfl
      omega
  let strat : X → U := fun x ↦
    if h : x ∈ T.coacSet ∧ x ∉ T.marked then
      Classical.choose (hstep x h.1 h.2)
    else
      Classical.arbitrary U
  refine ⟨strat, rank, fun x hx hxm ↦ ?_⟩
  dsimp only [strat]
  split_ifs with hcond
  · exact Classical.choose_spec (hstep x hcond.1 hcond.2)
  · exact absurd ⟨hx, hxm⟩ hcond

end Stabilization

section Witnesses

/-- A four-state witness showing that `ac` and `coac` do not commute in general. -/
def nonCommuteWitness : MooreAutomaton (Fin 4) Unit Unit where
  init := {0}
  trans x _ := if x = 0 then {1, 3} else if x = 1 then {2} else ∅
  marked := {2}
  output _ := ()

/-- All four states of `nonCommuteWitness` are accessible. -/
theorem nonCommuteWitness_isAccessible : nonCommuteWitness.IsAccessible := by
  rw [isAccessible_iff_forall]
  intro x
  let r0 : nonCommuteWitness.Run 0 := Run.single nonCommuteWitness 0 (Set.mem_singleton 0)
  have hr0 : r0.state (Fin.last 0) = 0 := Run.single_state _ _ _ _
  have h01 : (1 : Fin 4) ∈ nonCommuteWitness.trans (r0.state (Fin.last 0)) () := by
    rw [hr0]
    simp [nonCommuteWitness]
  let r1 : nonCommuteWitness.Run 1 := r0.snoc () 1 h01
  have hr1 : r1.state (Fin.last 1) = 1 := Run.snoc_state_last r0 () 1 h01
  have h03 : (3 : Fin 4) ∈ nonCommuteWitness.trans (r0.state (Fin.last 0)) () := by
    rw [hr0]
    simp [nonCommuteWitness]
  let r3 : nonCommuteWitness.Run 1 := r0.snoc () 3 h03
  have hr3 : r3.state (Fin.last 1) = 3 := Run.snoc_state_last r0 () 3 h03
  have h12 : (2 : Fin 4) ∈ nonCommuteWitness.trans (r1.state (Fin.last 1)) () := by
    rw [hr1]
    simp [nonCommuteWitness]
  let r2 : nonCommuteWitness.Run 2 := r1.snoc () 2 h12
  have hr2 : r2.state (Fin.last 2) = 2 := Run.snoc_state_last r1 () 2 h12
  fin_cases x
  · exact ⟨0, r0, hr0⟩
  · exact ⟨1, r1, hr1⟩
  · exact ⟨2, r2, hr2⟩
  · exact ⟨1, r3, hr3⟩

private lemma nonCommuteWitness_coacIter_one :
    nonCommuteWitness.coacIter 1 = {1, 2} := by
  ext x
  rw [coacIter_succ, coacIter_zero, mem_forcedPre_iff_nonempty]
  fin_cases x <;> simp [nonCommuteWitness, post_def]

private lemma nonCommuteWitness_coacIter_two :
    nonCommuteWitness.coacIter 2 = {1, 2} := by
  rw [coacIter_succ, nonCommuteWitness_coacIter_one]
  ext x
  rw [mem_forcedPre_iff_nonempty]
  fin_cases x <;> simp [nonCommuteWitness, post_def]

/-- The forced co-accessible set of `nonCommuteWitness` is `{1, 2}`. -/
theorem nonCommuteWitness_coacSet : nonCommuteWitness.coacSet = {1, 2} := by
  have hsucc : nonCommuteWitness.coacIter 2 = nonCommuteWitness.coacIter 1 :=
    nonCommuteWitness_coacIter_two.trans nonCommuteWitness_coacIter_one.symm
  rw [coacSet_eq_coacIter_of_succ_eq hsucc, nonCommuteWitness_coacIter_one]

/-- The trim of `nonCommuteWitness` has empty initial state set. -/
theorem nonCommuteWitness_trim_isEmpty : nonCommuteWitness.trim.IsEmpty := by
  rw [isEmpty_iff]
  ext x
  simp only [trim_init, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx0 : x.1.1 = 0 := by simpa [nonCommuteWitness] using hx
  have hxcoac : x.1.1 ∈ ({1, 2} : Set (Fin 4)) := by
    rw [← nonCommuteWitness_coacSet]
    exact x.1.2
  simp [hx0] at hxcoac

/-- The accessible set of `nonCommuteWitness.coac` is empty. -/
theorem nonCommuteWitness_coac_acSet_isEmpty : _root_.IsEmpty nonCommuteWitness.coac.acSet := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨l, r, _⟩ := x.2
  have h0 : (r.state 0).1 = 0 := by
    have hr0 := r.init_mem
    rw [coac_init] at hr0
    exact hr0
  have hcoac : (r.state 0).1 ∈ ({1, 2} : Set (Fin 4)) := by
    rw [← nonCommuteWitness_coacSet]
    exact (r.state 0).2
  simp [h0] at hcoac

/-- Unlike `nonCommuteWitness.trim`, `nonCommuteWitness.ac.coac` retains a nonempty marked state
set. -/
theorem nonCommuteWitness_ac_coac_marked_nonempty :
    nonCommuteWitness.ac.coac.marked.Nonempty := by
  have hx2ac : (2 : Fin 4) ∈ nonCommuteWitness.acSet := by
    rw [nonCommuteWitness_isAccessible]
    exact Set.mem_univ 2
  have hx2m : (⟨2, hx2ac⟩ : nonCommuteWitness.acSet) ∈ nonCommuteWitness.ac.marked := by
    rw [ac_marked, Set.mem_preimage]
    exact Set.mem_singleton 2
  refine ⟨⟨⟨2, hx2ac⟩, nonCommuteWitness.ac.marked_subset_coacSet hx2m⟩, ?_⟩
  simpa [coac_marked] using hx2m

end Witnesses

end PaperLib.MooreAutomaton
