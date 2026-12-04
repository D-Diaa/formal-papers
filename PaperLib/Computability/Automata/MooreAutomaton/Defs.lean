module

public import Mathlib.Computability.Language

/-!
# Moore-Output Nondeterministic Automata: Basic Definitions

This file defines Moore-output nondeterministic automata (transition systems with an initial state
set, a nondeterministic transition relation, a marked state set, and a state-based Moore output
map), together with finite-horizon runs, generated and marked output languages, subautomaton
embeddings, state-set induction, and equivalence reindexing.

## Main definitions

* `PaperLib.MooreAutomaton`: A Moore-output nondeterministic automaton over states `X`, inputs `U`,
  and outputs `Y`.
* `PaperLib.MooreAutomaton.instPartialOrder`: Pointwise inclusion order on automata over fixed
  alphabets and state type with matching output maps.
* `PaperLib.MooreAutomaton.induce`: Restricting an automaton to a subset `S : Set X` of states.
* `PaperLib.MooreAutomaton.IsEmpty`, `PaperLib.MooreAutomaton.IsFinite`,
  `PaperLib.MooreAutomaton.IsDeterministic`: Basic structural predicates on an automaton.
* `PaperLib.MooreAutomaton.IsSubAutomaton`: Injective embedding of one automaton into another.
* `PaperLib.MooreAutomaton.reindex`: Equivalence of automata induced by equivalences on `X`, `U`,
  and `Y`.
* `PaperLib.MooreAutomaton.Run`, `PaperLib.MooreAutomaton.IsRunSeq`: Finite-horizon runs in
  `Fin`-indexed and `ℕ`-indexed forms, together with `Run.outputWord`, `Run.isMarked`, `Run.take`,
  and `Run.snoc`.
* `PaperLib.MooreAutomaton.language`, `PaperLib.MooreAutomaton.markedLanguage`: The output language
  and marked output language of finite-horizon runs.

## Main results

* `PaperLib.MooreAutomaton.markedLanguage_le_language`, `PaperLib.MooreAutomaton.language_mono`,
  `PaperLib.MooreAutomaton.markedLanguage_mono`: Inclusion of marked language in generated language
  and monotonicity under the subautomaton order.
* `PaperLib.MooreAutomaton.IsSubAutomaton.language_le`,
  `PaperLib.MooreAutomaton.IsSubAutomaton.markedLanguage_le`,
  `PaperLib.MooreAutomaton.language_reindex`, `PaperLib.MooreAutomaton.markedLanguage_reindex`:
  Language monotonicity under subautomaton embeddings and transport under equivalence reindexing.
* `PaperLib.MooreAutomaton.Run.isRunSeq_iff_exists_run`: Equivalence between `ℕ`-indexed and
  `Fin`-indexed finite-horizon runs.

## References

* S. Eilenberg, *Automata, Languages, and Machines, Vol. A*, Academic Press, New York (1974),
  ISBN 0-12-234001-9.
* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
  Addison-Wesley, Reading, MA (1979), ISBN 0-201-02988-X.
* P. J. Ramadge and W. M. Wonham, *Supervisory Control of a Class of Discrete Event Processes*,
  SIAM J. Control Optim. 25 (1987), 206–230, doi:10.1137/0325013.

## Tags

moore automaton, nondeterministic automaton, finite-horizon run, marked language, subautomaton
-/

public section

namespace PaperLib

universe u v w u' v' w' u'' v'' w''

/-- A Moore-output nondeterministic automaton over state type `X`, input alphabet `U`, and output
alphabet `Y`. -/
@[ext]
structure MooreAutomaton (X : Type u) (U : Type v) (Y : Type w) where
  /-- The set of initial states. -/
  init : Set X
  /-- The nondeterministic transition relation mapping a state and input to successor states. -/
  trans : X → U → Set X
  /-- The set of marked (accepting) states. -/
  marked : Set X
  /-- The Moore output map associating an output symbol to each state. -/
  output : X → Y

namespace MooreAutomaton

section Basic

variable {X : Type u} {U : Type v} {Y : Type w}

/-- The default automaton over `[Inhabited Y]` has empty initial, transition, and marked sets, and
constant `default` output. -/
instance [Inhabited Y] : Inhabited (MooreAutomaton X U Y) :=
  ⟨{ init := ∅, trans := fun _ _ ↦ ∅, marked := ∅, output := fun _ ↦ default }⟩

/-- Partial order on `MooreAutomaton X U Y` given by pointwise inclusion of `init`, `trans`, and
`marked` together with equality of `output`. -/
instance : PartialOrder (MooreAutomaton X U Y) where
  le T' T := T'.init ⊆ T.init ∧ (∀ x u, T'.trans x u ⊆ T.trans x u) ∧
    T'.marked ⊆ T.marked ∧ T'.output = T.output
  le_refl _ := ⟨Set.Subset.rfl, fun _ _ ↦ Set.Subset.rfl, Set.Subset.rfl, rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun x u ↦ (h₁₂.2.1 x u).trans (h₂₃.2.1 x u),
      h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.trans h₂₃.2.2.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    MooreAutomaton.ext
      (Set.Subset.antisymm h₁₂.1 h₂₁.1)
      (funext fun x ↦ funext fun u ↦ Set.Subset.antisymm (h₁₂.2.1 x u) (h₂₁.2.1 x u))
      (Set.Subset.antisymm h₁₂.2.2.1 h₂₁.2.2.1)
      h₁₂.2.2.2

/-- Definitional equality for `≤` on `MooreAutomaton X U Y`. -/
theorem le_def (T' T : MooreAutomaton X U Y) :
    (T' ≤ T) = (T'.init ⊆ T.init ∧ (∀ x u, T'.trans x u ⊆ T.trans x u) ∧
      T'.marked ⊆ T.marked ∧ T'.output = T.output) := by
  rfl

/-- Characterization of `≤` on `MooreAutomaton X U Y`. -/
theorem le_iff {T' T : MooreAutomaton X U Y} :
    T' ≤ T ↔ T'.init ⊆ T.init ∧ (∀ x u, T'.trans x u ⊆ T.trans x u) ∧
      T'.marked ⊆ T.marked ∧ T'.output = T.output :=
  Iff.rfl

/-- Inclusion of initial states from `T' ≤ T`. -/
theorem init_subset_of_le {T' T : MooreAutomaton X U Y} (h : T' ≤ T) : T'.init ⊆ T.init :=
  h.1

/-- Inclusion of transition targets from `T' ≤ T`. -/
theorem trans_subset_of_le {T' T : MooreAutomaton X U Y} (h : T' ≤ T) (x : X) (u : U) :
    T'.trans x u ⊆ T.trans x u :=
  h.2.1 x u

/-- Inclusion of marked states from `T' ≤ T`. -/
theorem marked_subset_of_le {T' T : MooreAutomaton X U Y} (h : T' ≤ T) : T'.marked ⊆ T.marked :=
  h.2.2.1

/-- Equality of output maps from `T' ≤ T`. -/
theorem output_eq_of_le {T' T : MooreAutomaton X U Y} (h : T' ≤ T) : T'.output = T.output :=
  h.2.2.2

/-- Restrict an automaton `T` to a subset of states `S : Set X` via `Subtype.val`. -/
def induce (T : MooreAutomaton X U Y) (S : Set X) : MooreAutomaton S U Y where
  init := Subtype.val ⁻¹' T.init
  trans x u := Subtype.val ⁻¹' T.trans x u
  marked := Subtype.val ⁻¹' T.marked
  output x := T.output x

/-- Definitional unfolding of `T.induce S`. -/
theorem induce_def (T : MooreAutomaton X U Y) (S : Set X) :
    T.induce S =
      { init := Subtype.val ⁻¹' T.init
        trans := fun x u ↦ Subtype.val ⁻¹' T.trans x u
        marked := Subtype.val ⁻¹' T.marked
        output := fun x ↦ T.output x } := by
  rfl

/-- Initial states of `T.induce S`. -/
@[simp, grind =]
theorem induce_init (T : MooreAutomaton X U Y) (S : Set X) :
    (T.induce S).init = Subtype.val ⁻¹' T.init := by
  rfl

/-- Transition targets of `T.induce S`. -/
@[simp, grind =]
theorem induce_trans (T : MooreAutomaton X U Y) (S : Set X) (x : S) (u : U) :
    (T.induce S).trans x u = Subtype.val ⁻¹' T.trans x u := by
  rfl

/-- Marked states of `T.induce S`. -/
@[simp, grind =]
theorem induce_marked (T : MooreAutomaton X U Y) (S : Set X) :
    (T.induce S).marked = Subtype.val ⁻¹' T.marked := by
  rfl

/-- Output map of `T.induce S`. -/
@[simp, grind =]
theorem induce_output (T : MooreAutomaton X U Y) (S : Set X) (x : S) :
    (T.induce S).output x = T.output x := by
  rfl

/-- An automaton `T` is empty if its initial state set `T.init` is empty. -/
def IsEmpty (T : MooreAutomaton X U Y) : Prop :=
  T.init = ∅

/-- Definitional equality for `MooreAutomaton.IsEmpty`. -/
theorem isEmpty_def (T : MooreAutomaton X U Y) : T.IsEmpty = (T.init = ∅) := by
  rfl

/-- Characterization of `MooreAutomaton.IsEmpty`. -/
@[simp, grind =]
theorem isEmpty_iff (T : MooreAutomaton X U Y) : T.IsEmpty ↔ T.init = ∅ :=
  Iff.rfl

/-- An automaton `T` is finite if both its state type `X` and input type `U` are finite. -/
def IsFinite (_T : MooreAutomaton X U Y) : Prop :=
  Finite X ∧ Finite U

/-- Definitional equality for `MooreAutomaton.IsFinite`. -/
theorem isFinite_def (T : MooreAutomaton X U Y) : T.IsFinite = (Finite X ∧ Finite U) := by
  rfl

/-- Characterization of `MooreAutomaton.IsFinite`. -/
@[simp, grind =]
theorem isFinite_iff (T : MooreAutomaton X U Y) : T.IsFinite ↔ Finite X ∧ Finite U :=
  Iff.rfl

/-- An automaton `T` is deterministic if every `(x, u)` transition target set is a subsingleton. -/
def IsDeterministic (T : MooreAutomaton X U Y) : Prop :=
  ∀ x u, (T.trans x u).Subsingleton

/-- Definitional equality for `MooreAutomaton.IsDeterministic`. -/
theorem isDeterministic_def (T : MooreAutomaton X U Y) :
    T.IsDeterministic = (∀ x u, (T.trans x u).Subsingleton) := by
  rfl

/-- Characterization of `MooreAutomaton.IsDeterministic`. -/
@[grind =]
theorem isDeterministic_iff (T : MooreAutomaton X U Y) :
    T.IsDeterministic ↔ ∀ x u, (T.trans x u).Subsingleton :=
  Iff.rfl

end Basic

section SubAutomaton

variable {X : Type u} {U : Type v} {Y : Type w}
  {X' : Type u'} {U' : Type v'} {Y' : Type w'}
  {X'' : Type u''} {U'' : Type v''} {Y'' : Type w''}

/-- `T'` is a subautomaton of `T` via injective maps `(ιX, ιU, ιY)` if `ιX` maps initial states,
transitions, and marked states of `T'` into those of `T`, and `ιY ∘ T'.output = T.output ∘ ιX`. -/
def IsSubAutomaton (T' : MooreAutomaton X' U' Y') (T : MooreAutomaton X U Y)
    (ιX : X' → X) (ιU : U' → U) (ιY : Y' → Y) : Prop :=
  Function.Injective ιX ∧ Function.Injective ιU ∧ Function.Injective ιY ∧
    (∀ x ∈ T'.init, ιX x ∈ T.init) ∧
    (∀ x u x', x' ∈ T'.trans x u → ιX x' ∈ T.trans (ιX x) (ιU u)) ∧
    (∀ x ∈ T'.marked, ιX x ∈ T.marked) ∧
    (∀ x, ιY (T'.output x) = T.output (ιX x))

/-- Definitional equality for `MooreAutomaton.IsSubAutomaton`. -/
theorem isSubAutomaton_def (T' : MooreAutomaton X' U' Y') (T : MooreAutomaton X U Y)
    (ιX : X' → X) (ιU : U' → U) (ιY : Y' → Y) :
    T'.IsSubAutomaton T ιX ιU ιY =
      (Function.Injective ιX ∧ Function.Injective ιU ∧ Function.Injective ιY ∧
        (∀ x ∈ T'.init, ιX x ∈ T.init) ∧
        (∀ x u x', x' ∈ T'.trans x u → ιX x' ∈ T.trans (ιX x) (ιU u)) ∧
        (∀ x ∈ T'.marked, ιX x ∈ T.marked) ∧
        (∀ x, ιY (T'.output x) = T.output (ιX x))) := by
  rfl

/-- Characterization of `MooreAutomaton.IsSubAutomaton`. -/
theorem isSubAutomaton_iff {T' : MooreAutomaton X' U' Y'} {T : MooreAutomaton X U Y}
    {ιX : X' → X} {ιU : U' → U} {ιY : Y' → Y} :
    T'.IsSubAutomaton T ιX ιU ιY ↔
      Function.Injective ιX ∧ Function.Injective ιU ∧ Function.Injective ιY ∧
        (∀ x ∈ T'.init, ιX x ∈ T.init) ∧
        (∀ x u x', x' ∈ T'.trans x u → ιX x' ∈ T.trans (ιX x) (ιU u)) ∧
        (∀ x ∈ T'.marked, ιX x ∈ T.marked) ∧
        (∀ x, ιY (T'.output x) = T.output (ιX x)) :=
  Iff.rfl

namespace IsSubAutomaton

variable {T' : MooreAutomaton X' U' Y'} {T : MooreAutomaton X U Y}
  {ιX : X' → X} {ιU : U' → U} {ιY : Y' → Y}

/-- The state map of a subautomaton embedding is injective. -/
theorem injective_state (h : T'.IsSubAutomaton T ιX ιU ιY) : Function.Injective ιX :=
  h.1

/-- The input map of a subautomaton embedding is injective. -/
theorem injective_input (h : T'.IsSubAutomaton T ιX ιU ιY) : Function.Injective ιU :=
  h.2.1

/-- The output map of a subautomaton embedding is injective. -/
theorem injective_output (h : T'.IsSubAutomaton T ιX ιU ιY) : Function.Injective ιY :=
  h.2.2.1

/-- A subautomaton embedding maps initial states to initial states. -/
theorem init_mem (h : T'.IsSubAutomaton T ιX ιU ιY) {x : X'} (hx : x ∈ T'.init) :
    ιX x ∈ T.init :=
  h.2.2.2.1 x hx

/-- A subautomaton embedding maps transitions to transitions. -/
theorem trans_mem (h : T'.IsSubAutomaton T ιX ιU ιY) {x : X'} {u : U'} {x' : X'}
    (hx' : x' ∈ T'.trans x u) : ιX x' ∈ T.trans (ιX x) (ιU u) :=
  h.2.2.2.2.1 x u x' hx'

/-- A subautomaton embedding maps marked states to marked states. -/
theorem marked_mem (h : T'.IsSubAutomaton T ιX ιU ιY) {x : X'} (hx : x ∈ T'.marked) :
    ιX x ∈ T.marked :=
  h.2.2.2.2.2.1 x hx

/-- A subautomaton embedding intertwines the output maps. -/
theorem output_eq (h : T'.IsSubAutomaton T ιX ιU ιY) (x : X') :
    ιY (T'.output x) = T.output (ιX x) :=
  h.2.2.2.2.2.2 x

/-- Composition of subautomaton embeddings. -/
theorem comp {T'' : MooreAutomaton X'' U'' Y''}
    {ιX' : X'' → X'} {ιU' : U'' → U'} {ιY' : Y'' → Y'}
    (h : T'.IsSubAutomaton T ιX ιU ιY) (h' : T''.IsSubAutomaton T' ιX' ιU' ιY') :
    T''.IsSubAutomaton T (ιX ∘ ιX') (ιU ∘ ιU') (ιY ∘ ιY') :=
  ⟨h.injective_state.comp h'.injective_state,
    h.injective_input.comp h'.injective_input,
    h.injective_output.comp h'.injective_output,
    fun _ hx ↦ h.init_mem (h'.init_mem hx),
    fun _ _ _ hx' ↦ h.trans_mem (h'.trans_mem hx'),
    fun _ hx ↦ h.marked_mem (h'.marked_mem hx),
    fun x ↦ by simp only [Function.comp_apply, h'.output_eq, h.output_eq]⟩

end IsSubAutomaton

/-- The induced automaton `T.induce S` embeds into `T` as a subautomaton via `Subtype.val`. -/
theorem isSubAutomaton_induce (T : MooreAutomaton X U Y) (S : Set X) :
    (T.induce S).IsSubAutomaton T Subtype.val id id :=
  ⟨Subtype.val_injective, Function.injective_id, Function.injective_id,
    fun _ hx ↦ hx, fun _ _ _ hx' ↦ hx', fun _ hx ↦ hx, fun _ ↦ rfl⟩

/-- Any `T' ≤ T` is a subautomaton of `T` via the identity maps. -/
theorem isSubAutomaton_of_le {T' T : MooreAutomaton X U Y} (h : T' ≤ T) :
    T'.IsSubAutomaton T id id id :=
  ⟨Function.injective_id, Function.injective_id, Function.injective_id,
    fun _ hx ↦ h.1 hx, fun x u _ hx' ↦ h.2.1 x u hx', fun _ hx ↦ h.2.2.1 hx,
    fun x ↦ congrFun h.2.2.2 x⟩

/-- Every automaton is a subautomaton of itself via the identity maps. -/
theorem isSubAutomaton_refl (T : MooreAutomaton X U Y) :
    T.IsSubAutomaton T id id id :=
  isSubAutomaton_of_le le_rfl

end SubAutomaton

section Reindex

variable {X : Type u} {U : Type v} {Y : Type w}
  {X' : Type u'} {U' : Type v'} {Y' : Type w'}
  {X'' : Type u''} {U'' : Type v''} {Y'' : Type w''}

/-- Transport a `MooreAutomaton` along equivalences on its state, input, and output types. -/
def reindex (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y') :
    MooreAutomaton X U Y ≃ MooreAutomaton X' U' Y' where
  toFun T :=
    { init := eX.symm ⁻¹' T.init
      trans := fun x' u' ↦ eX.symm ⁻¹' T.trans (eX.symm x') (eU.symm u')
      marked := eX.symm ⁻¹' T.marked
      output := fun x' ↦ eY (T.output (eX.symm x')) }
  invFun T' :=
    { init := eX ⁻¹' T'.init
      trans := fun x u ↦ eX ⁻¹' T'.trans (eX x) (eU u)
      marked := eX ⁻¹' T'.marked
      output := fun x ↦ eY.symm (T'.output (eX x)) }
  left_inv T := by
    ext x u x' <;> simp [Set.preimage_preimage]
  right_inv T' := by
    ext x' u' x'' <;> simp [Set.preimage_preimage]

/-- Initial states of `reindex eX eU eY T`. -/
@[simp, grind =]
theorem reindex_init (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y') (T : MooreAutomaton X U Y) :
    (reindex eX eU eY T).init = eX.symm ⁻¹' T.init := by
  rfl

/-- Transition targets of `reindex eX eU eY T`. -/
@[simp, grind =]
theorem reindex_trans (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y') (T : MooreAutomaton X U Y)
    (x' : X') (u' : U') :
    (reindex eX eU eY T).trans x' u' = eX.symm ⁻¹' T.trans (eX.symm x') (eU.symm u') := by
  rfl

/-- Marked states of `reindex eX eU eY T`. -/
@[simp, grind =]
theorem reindex_marked (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y') (T : MooreAutomaton X U Y) :
    (reindex eX eU eY T).marked = eX.symm ⁻¹' T.marked := by
  rfl

/-- Output map of `reindex eX eU eY T`. -/
@[simp, grind =]
theorem reindex_output (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y') (T : MooreAutomaton X U Y)
    (x' : X') :
    (reindex eX eU eY T).output x' = eY (T.output (eX.symm x')) := by
  rfl

/-- Reindexing along identity equivalences is the identity equivalence. -/
@[simp]
theorem reindex_refl :
    reindex (Equiv.refl X) (Equiv.refl U) (Equiv.refl Y) = Equiv.refl (MooreAutomaton X U Y) := by
  ext T : 1
  rfl

/-- The inverse of `reindex eX eU eY` is `reindex eX.symm eU.symm eY.symm`. -/
@[simp]
theorem symm_reindex (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y') :
    (reindex eX eU eY).symm = reindex eX.symm eU.symm eY.symm := by
  rfl

/-- Composition of `reindex` equivalences. -/
theorem reindex_trans_equiv (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y')
    (eX' : X' ≃ X'') (eU' : U' ≃ U'') (eY' : Y' ≃ Y'') :
    (reindex eX eU eY).trans (reindex eX' eU' eY') =
      reindex (eX.trans eX') (eU.trans eU') (eY.trans eY') := by
  ext T : 1
  ext <;> simp [Set.preimage_preimage]

/-- Reindexing embeds `T` as a subautomaton of `reindex eX eU eY T`. -/
theorem isSubAutomaton_reindex (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y')
    (T : MooreAutomaton X U Y) :
    T.IsSubAutomaton (reindex eX eU eY T) eX eU eY :=
  ⟨eX.injective, eU.injective, eY.injective,
    fun _ hx ↦ by simpa using hx,
    fun _ _ _ hx' ↦ by simpa using hx',
    fun _ hx ↦ by simpa using hx,
    fun _ ↦ by simp⟩

/-- Reindexing embeds `reindex eX eU eY T` as a subautomaton of `T` via inverse equivalences. -/
theorem isSubAutomaton_reindex_symm (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y')
    (T : MooreAutomaton X U Y) :
    (reindex eX eU eY T).IsSubAutomaton T eX.symm eU.symm eY.symm :=
  ⟨eX.symm.injective, eU.symm.injective, eY.symm.injective,
    fun _ hx ↦ hx,
    fun _ _ _ hx' ↦ hx',
    fun _ hx ↦ hx,
    fun x' ↦ by simp⟩

end Reindex

section Runs

variable {X : Type u} {U : Type v} {Y : Type w}

/-- A finite-horizon run of length `l` (visiting `l + 1` states) in a `MooreAutomaton`. -/
@[ext]
structure Run (T : MooreAutomaton X U Y) (l : ℕ) where
  /-- The sequence of states visited at steps `0, 1, ..., l`. -/
  state : Fin (l + 1) → X
  /-- The sequence of inputs applied at steps `0, 1, ..., l - 1`. -/
  input : Fin l → U
  /-- The initial state belongs to `T.init`. -/
  init_mem : state 0 ∈ T.init
  /-- Each step satisfies the transition relation `T.trans`. -/
  step_mem : ∀ t : Fin l, state t.succ ∈ T.trans (state t.castSucc) (input t)

namespace Run

variable {T : MooreAutomaton X U Y} {l : ℕ}

/-- The output word produced by a run `r : T.Run l`, of length `l + 1`. -/
def outputWord (r : T.Run l) : List Y :=
  List.ofFn (fun t ↦ T.output (r.state t))

/-- Definitional unfolding of `Run.outputWord`. -/
theorem outputWord_def (r : T.Run l) :
    r.outputWord = List.ofFn (fun t ↦ T.output (r.state t)) := by
  rfl

/-- The length of the output word of a length-`l` run is `l + 1`. -/
@[simp]
theorem length_outputWord (r : T.Run l) : r.outputWord.length = l + 1 :=
  List.length_ofFn

/-- The output word of any run is nonempty. -/
theorem outputWord_ne_nil (r : T.Run l) : r.outputWord ≠ [] :=
  List.ne_nil_of_length_pos (by simp)

/-- Indexing into `r.outputWord` returns the Moore output of the corresponding state. -/
@[simp]
theorem getElem_outputWord (r : T.Run l) (i : ℕ) (hi : i < r.outputWord.length) :
    r.outputWord[i] = T.output (r.state ⟨i, by simpa using hi⟩) := by
  simp only [outputWord_def, List.getElem_ofFn]

/-- A run `r : T.Run l` is marked if its final state `r.state (Fin.last l)` belongs to
`T.marked`. -/
def isMarked (r : T.Run l) : Prop :=
  r.state (Fin.last l) ∈ T.marked

/-- Definitional equality for `Run.isMarked`. -/
theorem isMarked_def (r : T.Run l) : r.isMarked = (r.state (Fin.last l) ∈ T.marked) := by
  rfl

/-- Characterization of `Run.isMarked`. -/
theorem isMarked_iff (r : T.Run l) : r.isMarked ↔ r.state (Fin.last l) ∈ T.marked :=
  Iff.rfl

/-- Construct a length-`0` run starting at an initial state `x ∈ T.init`. -/
def single (T : MooreAutomaton X U Y) (x : X) (hx : x ∈ T.init) : T.Run 0 where
  state _ := x
  input t := Fin.elim0 t
  init_mem := hx
  step_mem t := Fin.elim0 t

/-- The state of a length-`0` run `Run.single T x hx` is constantly `x`. -/
@[simp]
theorem single_state (T : MooreAutomaton X U Y) (x : X) (hx : x ∈ T.init) (t : Fin 1) :
    (Run.single T x hx).state t = x := by
  rfl

/-- Output word of a length-`0` run `Run.single T x hx`. -/
@[simp]
theorem outputWord_single (T : MooreAutomaton X U Y) (x : X) (hx : x ∈ T.init) :
    (Run.single T x hx).outputWord = [T.output x] := by
  simp [outputWord, single]

/-- Characterization of `isMarked` for `Run.single T x hx`. -/
@[simp]
theorem isMarked_single_iff (T : MooreAutomaton X U Y) (x : X) (hx : x ∈ T.init) :
    (Run.single T x hx).isMarked ↔ x ∈ T.marked :=
  Iff.rfl

/-- Restrict a run `r : T.Run l` to a prefix of length `k ≤ l`. -/
def take (r : T.Run l) (k : ℕ) (hk : k ≤ l) : T.Run k where
  state t := r.state (Fin.castLE (Nat.succ_le_succ hk) t)
  input t := r.input (Fin.castLE hk t)
  init_mem := r.init_mem
  step_mem t := r.step_mem (Fin.castLE hk t)

/-- State sequence of `r.take k hk`. -/
@[simp]
theorem take_state (r : T.Run l) {k : ℕ} (hk : k ≤ l) (t : Fin (k + 1)) :
    (r.take k hk).state t = r.state (Fin.castLE (Nat.succ_le_succ hk) t) := by
  rfl

/-- Input sequence of `r.take k hk`. -/
@[simp]
theorem take_input (r : T.Run l) {k : ℕ} (hk : k ≤ l) (t : Fin k) :
    (r.take k hk).input t = r.input (Fin.castLE hk t) := by
  rfl

/-- Taking the full length `l` recovers the original run `r`. -/
@[simp]
theorem take_self (r : T.Run l) : r.take l le_rfl = r := by
  ext t <;> rfl

/-- Taking a prefix of a prefix is taking the smaller prefix. -/
theorem take_take (r : T.Run l) {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ l) :
    (r.take k₂ h₂).take k₁ h₁₂ = r.take k₁ (h₁₂.trans h₂) := by
  ext t <;> rfl

/-- The output word of `r.take k hk` is the length-`k + 1` prefix of `r.outputWord`. -/
theorem outputWord_take (r : T.Run l) {k : ℕ} (hk : k ≤ l) :
    (r.take k hk).outputWord = r.outputWord.take (k + 1) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_succ hk)]
  · intro i hi₁ hi₂
    simp [List.getElem_take]

/-- Extend a run `r : T.Run l` by one step with input `u` and valid target state `x`. -/
def snoc (r : T.Run l) (u : U) (x : X) (hx : x ∈ T.trans (r.state (Fin.last l)) u) :
    T.Run (l + 1) where
  state := Fin.snoc r.state x
  input := Fin.snoc r.input u
  init_mem := by
    have h0 : (0 : Fin (l + 2)) = (0 : Fin (l + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact r.init_mem
  step_mem t := by
    induction t using Fin.lastCases with
    | last =>
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hx
    | cast j =>
      have hcast : j.castSucc.castSucc = (j.castSucc : Fin (l + 1)).castSucc := rfl
      have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsucc, hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact r.step_mem j

/-- States at `t.castSucc` in `r.snoc u x hx` agree with `r.state t`. -/
@[simp]
theorem snoc_state_castSucc (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) (t : Fin (l + 1)) :
    (r.snoc u x hx).state t.castSucc = r.state t := by
  simp [snoc]

/-- The final state of `r.snoc u x hx` is `x`. -/
@[simp]
theorem snoc_state_last (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) :
    (r.snoc u x hx).state (Fin.last (l + 1)) = x := by
  simp [snoc]

/-- Inputs at `t.castSucc` in `r.snoc u x hx` agree with `r.input t`. -/
@[simp]
theorem snoc_input_castSucc (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) (t : Fin l) :
    (r.snoc u x hx).input t.castSucc = r.input t := by
  simp [snoc]

/-- The final input of `r.snoc u x hx` is `u`. -/
@[simp]
theorem snoc_input_last (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) :
    (r.snoc u x hx).input (Fin.last l) = u := by
  simp [snoc]

/-- Output word of `r.snoc u x hx`. -/
@[simp]
theorem outputWord_snoc (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) :
    (r.snoc u x hx).outputWord = r.outputWord ++ [T.output x] := by
  rw [outputWord, List.ofFn_succ']
  simp [outputWord]

/-- Taking the prefix of length `l` of `r.snoc u x hx` recovers `r`. -/
@[simp]
theorem take_snoc (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) :
    (r.snoc u x hx).take l (Nat.le_succ l) = r := by
  ext t
  · change (r.snoc u x hx).state t.castSucc = r.state t
    simp
  · change (r.snoc u x hx).input t.castSucc = r.input t
    simp

/-- Marking condition for `r.snoc u x hx`. -/
@[simp]
theorem isMarked_snoc_iff (r : T.Run l) (u : U) (x : X)
    (hx : x ∈ T.trans (r.state (Fin.last l)) u) :
    (r.snoc u x hx).isMarked ↔ x ∈ T.marked := by
  simp [isMarked]

end Run

/-- `ℕ`-indexed finite-horizon run predicate for state sequence `rX : ℕ → X` and input sequence
`rU : ℕ → U` over horizon `l`. -/
def IsRunSeq (T : MooreAutomaton X U Y) (rX : ℕ → X) (rU : ℕ → U) (l : ℕ) : Prop :=
  rX 0 ∈ T.init ∧ ∀ t < l, rX (t + 1) ∈ T.trans (rX t) (rU t)

/-- Definitional equality for `MooreAutomaton.IsRunSeq`. -/
theorem isRunSeq_def (T : MooreAutomaton X U Y) (rX : ℕ → X) (rU : ℕ → U) (l : ℕ) :
    T.IsRunSeq rX rU l = (rX 0 ∈ T.init ∧ ∀ t < l, rX (t + 1) ∈ T.trans (rX t) (rU t)) := by
  rfl

/-- Characterization of `MooreAutomaton.IsRunSeq`. -/
theorem isRunSeq_iff {T : MooreAutomaton X U Y} {rX : ℕ → X} {rU : ℕ → U} {l : ℕ} :
    T.IsRunSeq rX rU l ↔ rX 0 ∈ T.init ∧ ∀ t < l, rX (t + 1) ∈ T.trans (rX t) (rU t) :=
  Iff.rfl

/-- Prefix monotonicity of `IsRunSeq`. -/
theorem IsRunSeq.take {T : MooreAutomaton X U Y} {rX : ℕ → X} {rU : ℕ → U} {l k : ℕ}
    (h : T.IsRunSeq rX rU l) (hk : k ≤ l) : T.IsRunSeq rX rU k :=
  ⟨h.1, fun t ht ↦ h.2 t (lt_of_lt_of_le ht hk)⟩

/-- Extending an `IsRunSeq` by one valid step. -/
theorem IsRunSeq.snoc {T : MooreAutomaton X U Y} {rX : ℕ → X} {rU : ℕ → U} {l : ℕ}
    (h : T.IsRunSeq rX rU l) (hstep : rX (l + 1) ∈ T.trans (rX l) (rU l)) :
    T.IsRunSeq rX rU (l + 1) :=
  ⟨h.1, fun t ht ↦ by
    obtain ht' | rfl := Nat.lt_succ_iff_lt_or_eq.mp ht
    · exact h.2 t ht'
    · exact hstep⟩

namespace Run

variable {T : MooreAutomaton X U Y} {l : ℕ}

/-- Convert a valid `ℕ`-indexed run sequence `T.IsRunSeq rX rU l` into a `T.Run l`. -/
def ofIsRunSeq {rX : ℕ → X} {rU : ℕ → U} (h : T.IsRunSeq rX rU l) : T.Run l where
  state t := rX t
  input t := rU t
  init_mem := h.1
  step_mem t := h.2 t t.isLt

/-- State values of `Run.ofIsRunSeq h`. -/
@[simp]
theorem ofIsRunSeq_state {rX : ℕ → X} {rU : ℕ → U} (h : T.IsRunSeq rX rU l) (t : Fin (l + 1)) :
    (ofIsRunSeq h).state t = rX t := by
  rfl

/-- Input values of `Run.ofIsRunSeq h`. -/
@[simp]
theorem ofIsRunSeq_input {rX : ℕ → X} {rU : ℕ → U} (h : T.IsRunSeq rX rU l) (t : Fin l) :
    (ofIsRunSeq h).input t = rU t := by
  rfl

/-- Extend the state sequence of `r : T.Run l` to `ℕ → X` by repeating the final state after
step `l`. -/
def extendState (r : T.Run l) (t : ℕ) : X :=
  if h : t < l + 1 then r.state ⟨t, h⟩ else r.state (Fin.last l)

/-- Extend the input sequence of `r : T.Run l` to `ℕ → U` using fallback `u₀` for `t ≥ l`. -/
def extendInput (r : T.Run l) (u₀ : U) (t : ℕ) : U :=
  if h : t < l then r.input ⟨t, h⟩ else u₀

/-- `r.extendState` agrees with `r.state` on `Fin (l + 1)`. -/
@[simp]
theorem extendState_fin (r : T.Run l) (t : Fin (l + 1)) :
    r.extendState t = r.state t := by
  simp [extendState, t.isLt]

/-- `r.extendInput u₀` agrees with `r.input` on `Fin l`. -/
@[simp]
theorem extendInput_fin (r : T.Run l) (u₀ : U) (t : Fin l) :
    r.extendInput u₀ t = r.input t := by
  simp [extendInput, t.isLt]

/-- Convert a `T.Run l` into a `T.IsRunSeq` predicate over its extended state and input
sequences. -/
theorem toIsRunSeq (r : T.Run l) (u₀ : U) :
    T.IsRunSeq r.extendState (r.extendInput u₀) l := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simpa [extendState] using r.init_mem
  · have ht1 : t < l + 1 := Nat.lt_succ_of_lt ht
    simp only [extendState, extendInput, dite_eq_left_of_eq_true (eq_true ht),
      dite_eq_left_of_eq_true (eq_true ht1),
      dite_eq_left_of_eq_true (eq_true (Nat.succ_lt_succ ht))]
    exact r.step_mem ⟨t, ht⟩

/-- Converting `r : T.Run l` to `IsRunSeq` and back via `ofIsRunSeq` recovers `r`. -/
@[simp]
theorem ofIsRunSeq_toIsRunSeq (r : T.Run l) (u₀ : U) :
    ofIsRunSeq (r.toIsRunSeq u₀) = r := by
  ext t <;> simp

/-- Existence of a `T.IsRunSeq` extending a given `r : T.Run l` when `U` is nonempty. -/
theorem exists_isRunSeq [Nonempty U] (r : T.Run l) :
    ∃ (rX : ℕ → X) (rU : ℕ → U),
      T.IsRunSeq rX rU l ∧ (∀ t : Fin (l + 1), rX t = r.state t) ∧
        (∀ t : Fin l, rU t = r.input t) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  exact ⟨r.extendState, r.extendInput u₀, r.toIsRunSeq u₀,
    fun t ↦ r.extendState_fin t, fun t ↦ r.extendInput_fin u₀ t⟩

/-- Characterization of `IsRunSeq` in terms of an underlying `Run`. -/
theorem isRunSeq_iff_exists_run {rX : ℕ → X} {rU : ℕ → U} :
    T.IsRunSeq rX rU l ↔
      ∃ r : T.Run l, (∀ t : Fin (l + 1), r.state t = rX t) ∧ (∀ t : Fin l, r.input t = rU t) := by
  constructor
  · intro h
    exact ⟨ofIsRunSeq h, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨r, hX, hU⟩
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa [hX 0] using r.init_mem
    · let t' : Fin l := ⟨t, ht⟩
      have hstep := r.step_mem t'
      simpa [hX t'.succ, hX t'.castSucc, hU t'] using hstep

end Run

end Runs

section Languages

variable {X : Type u} {U : Type v} {Y : Type w}
  {X' : Type u'} {U' : Type v'} {Y' : Type w'}

/-- The output language of a `MooreAutomaton` is the set of output words generated by its finite
runs. -/
def language (T : MooreAutomaton X U Y) : Language Y :=
  { w | ∃ l, ∃ r : T.Run l, r.outputWord = w }

/-- The marked output language of a `MooreAutomaton` is the set of output words generated by its
marked finite runs. -/
def markedLanguage (T : MooreAutomaton X U Y) : Language Y :=
  { w | ∃ l, ∃ r : T.Run l, r.isMarked ∧ r.outputWord = w }

/-- Membership in `T.language`. -/
theorem mem_language_iff (T : MooreAutomaton X U Y) (w : List Y) :
    w ∈ T.language ↔ ∃ l, ∃ r : T.Run l, r.outputWord = w :=
  Iff.rfl

/-- Membership in `T.markedLanguage`. -/
theorem mem_markedLanguage_iff (T : MooreAutomaton X U Y) (w : List Y) :
    w ∈ T.markedLanguage ↔ ∃ l, ∃ r : T.Run l, r.isMarked ∧ r.outputWord = w :=
  Iff.rfl

/-- The marked language of `T` is contained in the full output language of `T`. -/
theorem markedLanguage_le_language (T : MooreAutomaton X U Y) :
    T.markedLanguage ≤ T.language := by
  rintro w ⟨l, r, _, hw⟩
  exact ⟨l, r, hw⟩

/-- The empty word `[]` is never in `T.language`. -/
theorem nil_notMem_language (T : MooreAutomaton X U Y) : [] ∉ T.language := by
  rintro ⟨l, r, hr⟩
  exact r.outputWord_ne_nil hr

/-- The empty word `[]` is never in `T.markedLanguage`. -/
theorem nil_notMem_markedLanguage (T : MooreAutomaton X U Y) : [] ∉ T.markedLanguage :=
  fun h ↦ T.nil_notMem_language (T.markedLanguage_le_language h)

namespace IsSubAutomaton

variable {T' : MooreAutomaton X' U' Y'} {T : MooreAutomaton X U Y}
  {ιX : X' → X} {ιU : U' → U} {ιY : Y' → Y}

/-- Push forward a run `r : T'.Run l` along a subautomaton embedding `T' → T`. -/
def mapRun (h : T'.IsSubAutomaton T ιX ιU ιY) {l : ℕ} (r : T'.Run l) : T.Run l where
  state t := ιX (r.state t)
  input t := ιU (r.input t)
  init_mem := h.init_mem r.init_mem
  step_mem t := h.trans_mem (r.step_mem t)

/-- State values of `h.mapRun r`. -/
@[simp]
theorem mapRun_state (h : T'.IsSubAutomaton T ιX ιU ιY) {l : ℕ} (r : T'.Run l)
    (t : Fin (l + 1)) : (h.mapRun r).state t = ιX (r.state t) := by
  rfl

/-- Input values of `h.mapRun r`. -/
@[simp]
theorem mapRun_input (h : T'.IsSubAutomaton T ιX ιU ιY) {l : ℕ} (r : T'.Run l) (t : Fin l) :
    (h.mapRun r).input t = ιU (r.input t) := by
  rfl

/-- Output word of `h.mapRun r`. -/
@[simp]
theorem outputWord_mapRun (h : T'.IsSubAutomaton T ιX ιU ιY) {l : ℕ} (r : T'.Run l) :
    (h.mapRun r).outputWord = r.outputWord.map ιY := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi' : i < l + 1 := by simpa using hi₁
    rw [Run.getElem_outputWord, List.getElem_map, Run.getElem_outputWord]
    exact (h.output_eq (r.state ⟨i, hi'⟩)).symm

/-- Pushing forward a marked run preserves markedness. -/
theorem isMarked_mapRun (h : T'.IsSubAutomaton T ιX ιU ιY) {l : ℕ} {r : T'.Run l}
    (hr : r.isMarked) : (h.mapRun r).isMarked :=
  h.marked_mem hr

/-- Language inclusion under a subautomaton embedding. -/
theorem language_le (h : T'.IsSubAutomaton T ιX ιU ιY) :
    T'.language.map ιY ≤ T.language := by
  rintro w ⟨w', ⟨l, r, rfl⟩, rfl⟩
  exact ⟨l, h.mapRun r, h.outputWord_mapRun r⟩

/-- Marked language inclusion under a subautomaton embedding. -/
theorem markedLanguage_le (h : T'.IsSubAutomaton T ιX ιU ιY) :
    T'.markedLanguage.map ιY ≤ T.markedLanguage := by
  rintro w ⟨w', ⟨l, r, hr, rfl⟩, rfl⟩
  exact ⟨l, h.mapRun r, h.isMarked_mapRun hr, h.outputWord_mapRun r⟩

end IsSubAutomaton

/-- Restricting to a state subset `S` can only shrink the output language. -/
theorem induce_language_le (T : MooreAutomaton X U Y) (S : Set X) :
    (T.induce S).language ≤ T.language := by
  simpa using (isSubAutomaton_induce T S).language_le

/-- Restricting to a state subset `S` can only shrink the marked output language. -/
theorem induce_markedLanguage_le (T : MooreAutomaton X U Y) (S : Set X) :
    (T.induce S).markedLanguage ≤ T.markedLanguage := by
  simpa using (isSubAutomaton_induce T S).markedLanguage_le

/-- Monotonicity of `MooreAutomaton.language` with respect to `≤`. -/
theorem language_mono : Monotone (language : MooreAutomaton X U Y → Language Y) := by
  intro T' T h
  simpa using (isSubAutomaton_of_le h).language_le

/-- Monotonicity of `MooreAutomaton.markedLanguage` with respect to `≤`. -/
theorem markedLanguage_mono : Monotone (markedLanguage : MooreAutomaton X U Y → Language Y) := by
  intro T' T h
  simpa using (isSubAutomaton_of_le h).markedLanguage_le

/-- Congruence lemma for `MooreAutomaton.language` under `≤`. -/
@[gcongr]
theorem language_le_language {T' T : MooreAutomaton X U Y} (h : T' ≤ T) :
    T'.language ≤ T.language :=
  language_mono h

/-- Congruence lemma for `MooreAutomaton.markedLanguage` under `≤`. -/
@[gcongr]
theorem markedLanguage_le_markedLanguage {T' T : MooreAutomaton X U Y} (h : T' ≤ T) :
    T'.markedLanguage ≤ T.markedLanguage :=
  markedLanguage_mono h

/-- Reindexing an automaton maps its output language by `Language.map eY`. -/
@[simp]
theorem language_reindex (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y')
    (T : MooreAutomaton X U Y) :
    (reindex eX eU eY T).language = T.language.map eY := by
  apply le_antisymm
  · intro w hw
    have hmem : w.map eY.symm ∈ T.language :=
      (isSubAutomaton_reindex_symm eX eU eY T).language_le ⟨w, hw, rfl⟩
    refine ⟨w.map eY.symm, hmem, ?_⟩
    simp [List.map_map]
  · exact (isSubAutomaton_reindex eX eU eY T).language_le

/-- Reindexing an automaton maps its marked output language by `Language.map eY`. -/
@[simp]
theorem markedLanguage_reindex (eX : X ≃ X') (eU : U ≃ U') (eY : Y ≃ Y')
    (T : MooreAutomaton X U Y) :
    (reindex eX eU eY T).markedLanguage = T.markedLanguage.map eY := by
  apply le_antisymm
  · intro w hw
    have hmem : w.map eY.symm ∈ T.markedLanguage :=
      (isSubAutomaton_reindex_symm eX eU eY T).markedLanguage_le ⟨w, hw, rfl⟩
    refine ⟨w.map eY.symm, hmem, ?_⟩
    simp [List.map_map]
  · exact (isSubAutomaton_reindex eX eU eY T).markedLanguage_le

end Languages

section Witnesses

/-- A finite, nonempty, deterministic `Fin 2` automaton whose marked language is strictly smaller
than its full output language. -/
def boolDetWitness : MooreAutomaton (Fin 2) (Fin 2) (Fin 2) where
  init := {0}
  trans _ _ := {1}
  marked := {1}
  output := id

/-- `boolDetWitness` is deterministic. -/
theorem boolDetWitness_isDeterministic : boolDetWitness.IsDeterministic :=
  fun _ _ ↦ Set.subsingleton_singleton

/-- `boolDetWitness` is finite. -/
theorem boolDetWitness_isFinite : boolDetWitness.IsFinite :=
  ⟨inferInstance, inferInstance⟩

/-- `boolDetWitness` is not empty. -/
theorem boolDetWitness_not_isEmpty : ¬ boolDetWitness.IsEmpty :=
  Set.singleton_ne_empty 0

/-- The marked language of `boolDetWitness` is strictly smaller than its output language. -/
theorem boolDetWitness_markedLanguage_lt_language :
    boolDetWitness.markedLanguage < boolDetWitness.language := by
  refine lt_of_le_not_ge (markedLanguage_le_language boolDetWitness) ?_
  intro hle
  have hmem : [0] ∈ boolDetWitness.language := by
    refine ⟨0, Run.single boolDetWitness 0 (Set.mem_singleton 0), ?_⟩
    simp [boolDetWitness]
  obtain ⟨l, r, hr_marked, hr_word⟩ := hle hmem
  have hlen : l + 1 = 1 := by
    have := congrArg List.length hr_word
    simpa using this
  have hl : l = 0 := Nat.succ.inj hlen
  subst hl
  have h0 : r.state 0 = 0 := by simpa [boolDetWitness] using r.init_mem
  have h1 : r.state 0 = 1 := by simpa [Run.isMarked, boolDetWitness] using hr_marked
  exact absurd (h0.symm.trans h1) (by decide)

/-- A finite, nonempty, nondeterministic `Fin 2` automaton with nonempty marked language. -/
def boolNondetWitness : MooreAutomaton (Fin 2) (Fin 2) (Fin 2) where
  init := {0}
  trans _ _ := Set.univ
  marked := {1}
  output := id

/-- `boolNondetWitness` is not deterministic. -/
theorem boolNondetWitness_not_isDeterministic : ¬ boolNondetWitness.IsDeterministic := by
  intro hdet
  have h01 : (0 : Fin 2) = 1 := hdet 0 0 (Set.mem_univ 0) (Set.mem_univ 1)
  exact absurd h01 (by decide)

/-- `boolNondetWitness` is finite. -/
theorem boolNondetWitness_isFinite : boolNondetWitness.IsFinite :=
  ⟨inferInstance, inferInstance⟩

/-- `boolNondetWitness` is not empty. -/
theorem boolNondetWitness_not_isEmpty : ¬ boolNondetWitness.IsEmpty :=
  Set.singleton_ne_empty 0

/-- The marked language of `boolNondetWitness` is nonempty (as a set of words). -/
theorem boolNondetWitness_markedLanguage_nonempty :
    (boolNondetWitness.markedLanguage : Set (List (Fin 2))).Nonempty := by
  let r0 : boolNondetWitness.Run 0 := Run.single boolNondetWitness 0 (Set.mem_singleton 0)
  have hx1 : (1 : Fin 2) ∈ boolNondetWitness.trans (r0.state (Fin.last 0)) 0 := Set.mem_univ 1
  let r1 : boolNondetWitness.Run 1 := r0.snoc 0 1 hx1
  refine ⟨r1.outputWord, 1, r1, ?_, rfl⟩
  rw [Run.isMarked_iff]
  dsimp only [r1]
  rw [Run.snoc_state_last]
  exact Set.mem_singleton 1

/-- The marked language of `boolNondetWitness` is nonzero (`≠ 0`). -/
theorem boolNondetWitness_markedLanguage_ne_zero :
    boolNondetWitness.markedLanguage ≠ 0 := by
  intro hzero
  obtain ⟨w, hw⟩ := boolNondetWitness_markedLanguage_nonempty
  rw [hzero] at hw
  exact Language.notMem_zero w hw

end Witnesses

end MooreAutomaton

end PaperLib
