module

public import PaperLib.Logic.ProofTheory.AbstractRewriting
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation

/-!
# Abstract Machines, Labelled Execution Runs, and Simulation Distillation

This module develops an abstract, universe-polymorphic framework for labelled abstract machines
executing programs (`Code : Type u`) over configurations (`State : Type v`) via transition labels
(`Label : Type w`) partitioned into principal (computational) and search (structural/administrative)
steps:

1. **Abstract machine specification (`AbstractMachine`)**: transition relation
   `step : Label → State → State → Prop`, principal-label classifier `isPrincipal : Label → Bool`,
   initial-state relation `init : Code → State → Prop`, and readback map `readback : State → Code`
   satisfying the readback consistency invariant `init c s → readback s = c`.
2. **Step classification, reachability, and finality (`anyStep`, `principalStep`, `searchStep`,
   `IsInitial`, `IsReachableFrom`, `IsReachable`, `IsFinal`)**: unlabelled single-step reduction,
   principal and search subrelations, initial configurations, reachability from a code or from
   arbitrary initial codes, and finality as `Relation.IsNormalForm M.anyStep`.
3. **Proof-relevant execution runs (`AbstractMachine.Run`)**: inductive transition sequences from
   `s₁` to `s₂`, path concatenation `append`, total length `length`, principal and search step
   counters `principalCount` and `searchCount` with `principalCount + searchCount = length`,
   decidable label multiplicities `labelCount`, embeddings into `Relation.ReflTransGen` and
   `Relation.NStep`, and endpoint reachability preservation.
4. **Abstract distillation / simulation theorem (`Run.exists_nStep_of_reachable`,
   `Run.exists_nStep_of_init`, `Run.exists_reflTransGen_of_init`)**: whenever principal steps from
   reachable states simulate a calculus relation `calcStep` up to a reflexive, transitive
   structural equivalence `streq` that simulates `calcStep`, while reachable search steps preserve
   `readback`, every run from an initial state for `c` distills into an `r.principalCount`-step
   `calcStep`-derivation from `c` up to `streq`.
5. **Non-vacuity witnesses**: concrete machine witnessing both principal and search transitions
   reaching a final state, together with an explicit unreachable state witness.

All results are proved under standard Lean axioms.

## Main declarations

- `AbstractMachine`: universe-polymorphic structure for labelled abstract machines with principal
  and search transitions, initialization, and readback.
- `AbstractMachine.anyStep`, `AbstractMachine.principalStep`, `AbstractMachine.searchStep`:
  unlabelled, principal, and search transition relations.
- `AbstractMachine.IsInitial`, `AbstractMachine.IsReachableFrom`, `AbstractMachine.IsReachable`,
  `AbstractMachine.IsFinal`: initiality, reachability, and finality predicates.
- `AbstractMachine.Run`, `AbstractMachine.Run.length`, `AbstractMachine.Run.append`,
  `AbstractMachine.Run.principalCount`, `AbstractMachine.Run.searchCount`,
  `AbstractMachine.Run.labelCount`, `AbstractMachine.Run.principalCount_add_searchCount`,
  `AbstractMachine.Run.toReflTransGen`, `AbstractMachine.Run.toNStep`,
  `AbstractMachine.Run.isReachable_end`, `AbstractMachine.Run.isReachableFrom_end`:
  proof-relevant execution runs and quantitative step counters.
- `AbstractMachine.Run.exists_nStep_of_reachable`, `AbstractMachine.Run.exists_nStep_of_init`,
  `AbstractMachine.Run.exists_reflTransGen_of_init`: abstract simulation / distillation theorems.
- `AbstractMachine.exists_run_to_isFinal`, `AbstractMachine.exists_not_isReachable`: positive and
  negative non-vacuity witnesses.
-/

public section

universe u v w

/-- An abstract machine executing programs of type `Code` over configurations of type `State` with
labelled transitions in `Label`, partitioned into principal (computational) and search
(administrative) steps via `isPrincipal`, together with an initial-state predicate `init` and a
readback map `readback` inverting `init`. -/
structure AbstractMachine (Code : Type u) (State : Type v) (Label : Type w) where
  /-- Labelled one-step transition relation `step l s₁ s₂`. -/
  step : Label → State → State → Prop
  /-- Classifier distinguishing principal (`true`) from search (`false`) transition labels. -/
  isPrincipal : Label → Bool
  /-- Initialization relation associating initial machine states to source programs. -/
  init : Code → State → Prop
  /-- Readback map decoding machine states back into source programs. -/
  readback : State → Code
  /-- Readback of any initial state for `c` recovers `c`. -/
  init_readback : ∀ {c : Code} {s : State}, init c s → readback s = c

namespace AbstractMachine

section RelationsAndReachability

variable {Code : Type u} {State : Type v} {Label : Type w}
variable (M : AbstractMachine Code State Label)

/-- Unlabelled one-step transition relation: there exists some label `l` with `M.step l s₁ s₂`. -/
def anyStep (s₁ s₂ : State) : Prop :=
  ∃ l, M.step l s₁ s₂

/-- Definitional expansion of `AbstractMachine.anyStep`. -/
theorem anyStep_def (s₁ s₂ : State) :
    M.anyStep s₁ s₂ = ∃ l, M.step l s₁ s₂ :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.anyStep` as existence of a transition label. -/
@[simp, grind =]
theorem anyStep_iff {s₁ s₂ : State} :
    M.anyStep s₁ s₂ ↔ ∃ l, M.step l s₁ s₂ :=
  Iff.rfl

/-- Principal one-step transition relation: there exists a label `l` with `M.isPrincipal l = true`
and `M.step l s₁ s₂`. -/
def principalStep (s₁ s₂ : State) : Prop :=
  ∃ l, M.isPrincipal l = true ∧ M.step l s₁ s₂

/-- Definitional expansion of `AbstractMachine.principalStep`. -/
theorem principalStep_def (s₁ s₂ : State) :
    M.principalStep s₁ s₂ = ∃ l, M.isPrincipal l = true ∧ M.step l s₁ s₂ :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.principalStep`. -/
@[simp, grind =]
theorem principalStep_iff {s₁ s₂ : State} :
    M.principalStep s₁ s₂ ↔ ∃ l, M.isPrincipal l = true ∧ M.step l s₁ s₂ :=
  Iff.rfl

/-- Search one-step transition relation: there exists a label `l` with `M.isPrincipal l = false`
and `M.step l s₁ s₂`. -/
def searchStep (s₁ s₂ : State) : Prop :=
  ∃ l, M.isPrincipal l = false ∧ M.step l s₁ s₂

/-- Definitional expansion of `AbstractMachine.searchStep`. -/
theorem searchStep_def (s₁ s₂ : State) :
    M.searchStep s₁ s₂ = ∃ l, M.isPrincipal l = false ∧ M.step l s₁ s₂ :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.searchStep`. -/
@[simp, grind =]
theorem searchStep_iff {s₁ s₂ : State} :
    M.searchStep s₁ s₂ ↔ ∃ l, M.isPrincipal l = false ∧ M.step l s₁ s₂ :=
  Iff.rfl

/-- A state `s` is initial if it initializes some program `c : Code`. -/
def IsInitial (s : State) : Prop :=
  ∃ c, M.init c s

/-- Definitional expansion of `AbstractMachine.IsInitial`. -/
theorem isInitial_def (s : State) :
    M.IsInitial s = ∃ c, M.init c s :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.IsInitial`. -/
@[simp, grind =]
theorem isInitial_iff {s : State} :
    M.IsInitial s ↔ ∃ c, M.init c s :=
  Iff.rfl

/-- A state `s` is reachable from program `c` if some initial state `s₀` for `c` reduces to `s`
in zero or more `M.anyStep` transitions. -/
def IsReachableFrom (c : Code) (s : State) : Prop :=
  ∃ s₀, M.init c s₀ ∧ Relation.ReflTransGen M.anyStep s₀ s

/-- Definitional expansion of `AbstractMachine.IsReachableFrom`. -/
theorem isReachableFrom_def (c : Code) (s : State) :
    M.IsReachableFrom c s = ∃ s₀, M.init c s₀ ∧ Relation.ReflTransGen M.anyStep s₀ s :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.IsReachableFrom`. -/
@[simp, grind =]
theorem isReachableFrom_iff {c : Code} {s : State} :
    M.IsReachableFrom c s ↔ ∃ s₀, M.init c s₀ ∧ Relation.ReflTransGen M.anyStep s₀ s :=
  Iff.rfl

/-- A state `s` is reachable if it is reachable from some program `c : Code`. -/
def IsReachable (s : State) : Prop :=
  ∃ c, M.IsReachableFrom c s

/-- Definitional expansion of `AbstractMachine.IsReachable`. -/
theorem isReachable_def (s : State) :
    M.IsReachable s = ∃ c, M.IsReachableFrom c s :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.IsReachable`. -/
@[simp, grind =]
theorem isReachable_iff {s : State} :
    M.IsReachable s ↔ ∃ c, M.IsReachableFrom c s :=
  Iff.rfl

/-- A state `s` is final if it is a normal form for `M.anyStep` (admits no outgoing steps). -/
def IsFinal (s : State) : Prop :=
  Relation.IsNormalForm M.anyStep s

/-- Definitional expansion of `AbstractMachine.IsFinal`. -/
theorem isFinal_def (s : State) :
    M.IsFinal s = Relation.IsNormalForm M.anyStep s :=
  propext Iff.rfl

/-- Characterization of `AbstractMachine.IsFinal` via `Relation.IsNormalForm`. -/
@[simp, grind =]
theorem isFinal_iff {s : State} :
    M.IsFinal s ↔ Relation.IsNormalForm M.anyStep s :=
  Iff.rfl

variable {M}

/-- Every unlabelled step decomposes into either a principal step or a search step. -/
theorem anyStep_iff_principalStep_or_searchStep {s₁ s₂ : State} :
    M.anyStep s₁ s₂ ↔ M.principalStep s₁ s₂ ∨ M.searchStep s₁ s₂ := by
  simp only [anyStep_iff, principalStep_iff, searchStep_iff]
  constructor
  · rintro ⟨l, hstep⟩
    cases hp : M.isPrincipal l
    · exact Or.inr ⟨l, hp, hstep⟩
    · exact Or.inl ⟨l, hp, hstep⟩
  · rintro (⟨l, _, hstep⟩ | ⟨l, _, hstep⟩) <;> exact ⟨l, hstep⟩

/-- Every initial state for `c` is reachable from `c`. -/
theorem isReachableFrom_of_init {c : Code} {s : State} (hinit : M.init c s) :
    M.IsReachableFrom c s :=
  ⟨s, hinit, .refl⟩

/-- Reachability from `c` is closed under a single `M.anyStep` transition. -/
theorem isReachableFrom_step {c : Code} {s₁ s₂ : State}
    (hreach : M.IsReachableFrom c s₁) (hstep : M.anyStep s₁ s₂) :
    M.IsReachableFrom c s₂ := by
  rcases hreach with ⟨s₀, hinit, hrtc⟩
  exact ⟨s₀, hinit, hrtc.tail hstep⟩

/-- Reachability from `c` is closed under multi-step `M.anyStep` transitions. -/
theorem isReachableFrom_reflTransGen {c : Code} {s₁ s₂ : State}
    (hreach : M.IsReachableFrom c s₁) (hrtc : Relation.ReflTransGen M.anyStep s₁ s₂) :
    M.IsReachableFrom c s₂ := by
  rcases hreach with ⟨s₀, hinit, hrtc₀⟩
  exact ⟨s₀, hinit, hrtc₀.trans hrtc⟩

/-- Every initial state is reachable. -/
theorem isReachable_of_init {c : Code} {s : State} (hinit : M.init c s) :
    M.IsReachable s :=
  ⟨c, isReachableFrom_of_init hinit⟩

/-- Every `IsInitial` state is reachable. -/
theorem IsInitial.isReachable {s : State} (hinit : M.IsInitial s) :
    M.IsReachable s := by
  rcases hinit with ⟨c, hc⟩
  exact isReachable_of_init hc

/-- Reachability is closed under a single `M.anyStep` transition. -/
theorem isReachable_step {s₁ s₂ : State}
    (hreach : M.IsReachable s₁) (hstep : M.anyStep s₁ s₂) :
    M.IsReachable s₂ := by
  rcases hreach with ⟨c, hc⟩
  exact ⟨c, isReachableFrom_step hc hstep⟩

/-- Reachability is closed under a single labelled transition `M.step l s₁ s₂`. -/
theorem isReachable_of_step_label {l : Label} {s₁ s₂ : State}
    (hreach : M.IsReachable s₁) (hstep : M.step l s₁ s₂) :
    M.IsReachable s₂ :=
  isReachable_step hreach ⟨l, hstep⟩

/-- Reachability is closed under multi-step `M.anyStep` transitions. -/
theorem isReachable_reflTransGen {s₁ s₂ : State}
    (hreach : M.IsReachable s₁) (hrtc : Relation.ReflTransGen M.anyStep s₁ s₂) :
    M.IsReachable s₂ := by
  rcases hreach with ⟨c, hc⟩
  exact ⟨c, isReachableFrom_reflTransGen hc hrtc⟩

/-- A state `s` is final if and only if no state `s'` admits `M.anyStep s s'`. -/
theorem isFinal_iff_not_anyStep {s : State} :
    M.IsFinal s ↔ ∀ s', ¬ M.anyStep s s' :=
  Iff.rfl

/-- A state `s` is final if and only if no transition label `l` and state `s'` satisfy
`M.step l s s'`. -/
theorem isFinal_iff_not_step {s : State} :
    M.IsFinal s ↔ ∀ l s', ¬ M.step l s s' := by
  simp only [isFinal_iff_not_anyStep, anyStep_iff, not_exists]
  exact forall_comm

/-- A state `s` is final if and only if it admits neither principal nor search steps. -/
theorem isFinal_iff_no_principal_and_no_search {s : State} :
    M.IsFinal s ↔ (∀ s', ¬ M.principalStep s s') ∧ (∀ s', ¬ M.searchStep s s') := by
  simp only [isFinal_iff_not_anyStep, anyStep_iff_principalStep_or_searchStep, not_or, forall_and]

end RelationsAndReachability

section ExecutionRuns

variable {Code : Type u} {State : Type v} {Label : Type w}

/-- Proof-relevant finite execution sequence `Run M s₁ s₂` in `M`, recording each transition label
and step witness from configuration `s₁` to configuration `s₂`. -/
inductive Run (M : AbstractMachine Code State Label) : State → State → Type (max v w)
  | nil (s : State) : Run M s s
  | cons {l : Label} {s₁ s₂ s₃ : State} :
      M.step l s₁ s₂ → Run M s₂ s₃ → Run M s₁ s₃

namespace Run

variable {M : AbstractMachine Code State Label}

/-- Total number of transition steps in a run. -/
def length : ∀ {s₁ s₂ : State}, M.Run s₁ s₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ r => r.length + 1

/-- Definitional unfolding of `AbstractMachine.Run.length` on `nil`. -/
theorem length_def_nil (s : State) : (Run.nil s : M.Run s s).length = 0 := by
  rfl

/-- Definitional unfolding of `AbstractMachine.Run.length` on `cons`. -/
theorem length_def_cons {l : Label} {s₁ s₂ s₃ : State}
    (h : M.step l s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).length = r.length + 1 := by
  rfl

/-- Length of the empty run is `0`. -/
@[simp, grind =]
theorem length_nil (s : State) : (Run.nil s : M.Run s s).length = 0 := by
  rfl

/-- Length of `Run.cons h r` is `r.length + 1`. -/
@[simp, grind =]
theorem length_cons {l : Label} {s₁ s₂ s₃ : State}
    (h : M.step l s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).length = r.length + 1 := by
  rfl

/-- Concatenation of two compatible runs `r₁ : M.Run s₁ s₂` and `r₂ : M.Run s₂ s₃`. -/
def append : ∀ {s₁ s₂ s₃ : State}, M.Run s₁ s₂ → M.Run s₂ s₃ → M.Run s₁ s₃
  | _, _, _, .nil _, r₂ => r₂
  | _, _, _, .cons h r₁, r₂ => .cons h (r₁.append r₂)

/-- Definitional unfolding of `AbstractMachine.Run.append` on `nil`. -/
theorem append_def_nil {s₁ s₂ : State} (r : M.Run s₁ s₂) :
    (Run.nil s₁).append r = r := by
  rfl

/-- Definitional unfolding of `AbstractMachine.Run.append` on `cons`. -/
theorem append_def_cons {l : Label} {s₁ s₂ s₃ s₄ : State}
    (h : M.step l s₁ s₂) (r₁ : M.Run s₂ s₃) (r₂ : M.Run s₃ s₄) :
    (Run.cons h r₁).append r₂ = Run.cons h (r₁.append r₂) := by
  rfl

/-- Left identity for `Run.append`. -/
@[simp, grind =]
theorem append_nil_left {s₁ s₂ : State} (r : M.Run s₁ s₂) :
    (Run.nil s₁).append r = r := by
  rfl

/-- Constructor equation for `Run.append` on `cons`. -/
@[simp, grind =]
theorem append_cons {l : Label} {s₁ s₂ s₃ s₄ : State}
    (h : M.step l s₁ s₂) (r₁ : M.Run s₂ s₃) (r₂ : M.Run s₃ s₄) :
    (Run.cons h r₁).append r₂ = Run.cons h (r₁.append r₂) := by
  rfl

/-- Right identity for `Run.append`. -/
@[simp, grind =]
theorem append_nil_right {s₁ s₂ : State} (r : M.Run s₁ s₂) :
    r.append (Run.nil s₂) = r := by
  induction r with
  | nil _ => rfl
  | cons h r ih => simp [ih]

/-- Associativity of `Run.append`. -/
theorem append_assoc {s₁ s₂ s₃ s₄ : State}
    (r₁ : M.Run s₁ s₂) (r₂ : M.Run s₂ s₃) (r₃ : M.Run s₃ s₄) :
    (r₁.append r₂).append r₃ = r₁.append (r₂.append r₃) := by
  induction r₁ with
  | nil _ => rfl
  | cons h r₁ ih => simp [ih]

/-- Length of a concatenated run equals the sum of the lengths. -/
@[simp, grind =]
theorem length_append {s₁ s₂ s₃ : State} (r₁ : M.Run s₁ s₂) (r₂ : M.Run s₂ s₃) :
    (r₁.append r₂).length = r₁.length + r₂.length := by
  induction r₁ with
  | nil _ => simp
  | cons h r₁ ih => simp [ih]; omega

/-- Number of principal transition steps (`M.isPrincipal l = true`) along a run. -/
def principalCount : ∀ {s₁ s₂ : State}, M.Run s₁ s₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, @Run.cons _ _ _ _ l _ _ _ _ r =>
    if M.isPrincipal l = true then r.principalCount + 1 else r.principalCount

/-- Definitional unfolding of `AbstractMachine.Run.principalCount` on `nil`. -/
theorem principalCount_def_nil (s : State) :
    (Run.nil s : M.Run s s).principalCount = 0 := by
  rfl

/-- Definitional unfolding of `AbstractMachine.Run.principalCount` on `cons`. -/
theorem principalCount_def_cons {l : Label} {s₁ s₂ s₃ : State}
    (h : M.step l s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).principalCount =
      if M.isPrincipal l = true then r.principalCount + 1 else r.principalCount := by
  rfl

/-- Principal step count of the empty run is `0`. -/
@[simp, grind =]
theorem principalCount_nil (s : State) :
    (Run.nil s : M.Run s s).principalCount = 0 := by
  rfl

/-- Principal step count of `Run.cons h r`. -/
@[simp, grind =]
theorem principalCount_cons {l : Label} {s₁ s₂ s₃ : State}
    (h : M.step l s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).principalCount =
      if M.isPrincipal l = true then r.principalCount + 1 else r.principalCount := by
  rfl

/-- Principal step count of a concatenated run equals the sum of the principal step counts. -/
@[simp, grind =]
theorem principalCount_append {s₁ s₂ s₃ : State} (r₁ : M.Run s₁ s₂) (r₂ : M.Run s₂ s₃) :
    (r₁.append r₂).principalCount = r₁.principalCount + r₂.principalCount := by
  induction r₁ with
  | nil _ => simp
  | @cons l _ _ _ h r₁ ih =>
    simp only [append_cons, principalCount_cons, ih]
    split_ifs <;> omega

/-- Number of search transition steps (`M.isPrincipal l = false`) along a run. -/
def searchCount : ∀ {s₁ s₂ : State}, M.Run s₁ s₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, @Run.cons _ _ _ _ l _ _ _ _ r =>
    if M.isPrincipal l = false then r.searchCount + 1 else r.searchCount

/-- Definitional unfolding of `AbstractMachine.Run.searchCount` on `nil`. -/
theorem searchCount_def_nil (s : State) :
    (Run.nil s : M.Run s s).searchCount = 0 := by
  rfl

/-- Definitional unfolding of `AbstractMachine.Run.searchCount` on `cons`. -/
theorem searchCount_def_cons {l : Label} {s₁ s₂ s₃ : State}
    (h : M.step l s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).searchCount =
      if M.isPrincipal l = false then r.searchCount + 1 else r.searchCount := by
  rfl

/-- Search step count of the empty run is `0`. -/
@[simp, grind =]
theorem searchCount_nil (s : State) :
    (Run.nil s : M.Run s s).searchCount = 0 := by
  rfl

/-- Search step count of `Run.cons h r`. -/
@[simp, grind =]
theorem searchCount_cons {l : Label} {s₁ s₂ s₃ : State}
    (h : M.step l s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).searchCount =
      if M.isPrincipal l = false then r.searchCount + 1 else r.searchCount := by
  rfl

/-- Search step count of a concatenated run equals the sum of the search step counts. -/
@[simp, grind =]
theorem searchCount_append {s₁ s₂ s₃ : State} (r₁ : M.Run s₁ s₂) (r₂ : M.Run s₂ s₃) :
    (r₁.append r₂).searchCount = r₁.searchCount + r₂.searchCount := by
  induction r₁ with
  | nil _ => simp
  | @cons l _ _ _ h r₁ ih =>
    simp only [append_cons, searchCount_cons, ih]
    split_ifs <;> omega

/-- Every step in a run is either principal or search, so
`principalCount + searchCount = length`. -/
theorem principalCount_add_searchCount {s₁ s₂ : State} (r : M.Run s₁ s₂) :
    r.principalCount + r.searchCount = r.length := by
  induction r with
  | nil _ => simp
  | @cons l _ _ _ h r ih =>
    simp only [principalCount_cons, searchCount_cons, length_cons]
    cases hp : M.isPrincipal l <;> simp <;> omega

/-- Number of occurrences of a specific label `l` along a run. -/
def labelCount [DecidableEq Label] (l : Label) : ∀ {s₁ s₂ : State}, M.Run s₁ s₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, @Run.cons _ _ _ _ l' _ _ _ _ r =>
    if l' = l then r.labelCount l + 1 else r.labelCount l

/-- Definitional unfolding of `AbstractMachine.Run.labelCount` on `nil`. -/
theorem labelCount_def_nil [DecidableEq Label] (l : Label) (s : State) :
    (Run.nil s : M.Run s s).labelCount l = 0 := by
  rfl

/-- Definitional unfolding of `AbstractMachine.Run.labelCount` on `cons`. -/
theorem labelCount_def_cons [DecidableEq Label] (l : Label) {l' : Label} {s₁ s₂ s₃ : State}
    (h : M.step l' s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).labelCount l =
      if l' = l then r.labelCount l + 1 else r.labelCount l := by
  rfl

/-- Label multiplicity of the empty run is `0`. -/
@[simp, grind =]
theorem labelCount_nil [DecidableEq Label] (l : Label) (s : State) :
    (Run.nil s : M.Run s s).labelCount l = 0 := by
  rfl

/-- Label multiplicity of `Run.cons h r`. -/
@[simp, grind =]
theorem labelCount_cons [DecidableEq Label] (l : Label) {l' : Label} {s₁ s₂ s₃ : State}
    (h : M.step l' s₁ s₂) (r : M.Run s₂ s₃) :
    (Run.cons h r).labelCount l =
      if l' = l then r.labelCount l + 1 else r.labelCount l := by
  rfl

/-- Label multiplicity of a concatenated run equals the sum of the label multiplicities. -/
@[simp, grind =]
theorem labelCount_append [DecidableEq Label] (l : Label) {s₁ s₂ s₃ : State}
    (r₁ : M.Run s₁ s₂) (r₂ : M.Run s₂ s₃) :
    (r₁.append r₂).labelCount l = r₁.labelCount l + r₂.labelCount l := by
  induction r₁ with
  | nil _ => simp
  | @cons l' _ _ _ h r₁ ih =>
    simp only [append_cons, labelCount_cons, ih]
    split_ifs <;> omega

/-- Every run `M.Run s₁ s₂` induces a reflexive-transitive reduction
`ReflTransGen M.anyStep s₁ s₂`. -/
theorem toReflTransGen {s₁ s₂ : State} (r : M.Run s₁ s₂) :
    Relation.ReflTransGen M.anyStep s₁ s₂ := by
  induction r with
  | nil _ => exact .refl
  | @cons l _ _ _ h _ ih => exact .head ⟨l, h⟩ ih

/-- Every run `M.Run s₁ s₂` induces an exact `r.length`-step reduction
`Relation.NStep M.anyStep r.length s₁ s₂`. -/
theorem toNStep {s₁ s₂ : State} (r : M.Run s₁ s₂) :
    Relation.NStep M.anyStep r.length s₁ s₂ := by
  induction r with
  | nil s => exact .refl s
  | @cons l _ _ _ h _ ih => exact .head ⟨l, h⟩ ih

/-- If `s₁` is reachable from `c` and `r : M.Run s₁ s₂`, then `s₂` is reachable from `c`. -/
theorem isReachableFrom_end {c : Code} {s₁ s₂ : State}
    (hreach : M.IsReachableFrom c s₁) (r : M.Run s₁ s₂) :
    M.IsReachableFrom c s₂ :=
  isReachableFrom_reflTransGen hreach r.toReflTransGen

/-- If `s₁` is reachable and `r : M.Run s₁ s₂`, then `s₂` is reachable. -/
theorem isReachable_end {s₁ s₂ : State}
    (hreach : M.IsReachable s₁) (r : M.Run s₁ s₂) :
    M.IsReachable s₂ :=
  isReachable_reflTransGen hreach r.toReflTransGen

end Run

end ExecutionRuns

section SimulationDistillation

variable {Code : Type u} {State : Type v} {Label : Type w}
variable {M : AbstractMachine Code State Label}

/-- **Abstract Simulation / Distillation Theorem from a Reachable State**:
given a calculus step relation `calcStep` and a reflexive, transitive structural equivalence
`streq` on `Code` that simulates `calcStep`, if every reachable principal step in `M` projects via
`M.readback` to one `calcStep` up to `streq` and every reachable search step leaves `M.readback`
invariant, then any run `r : M.Run s₁ s₂` starting at a reachable state `s₁` projects to an
exact `r.principalCount`-step `calcStep` reduction from `M.readback s₁` up to `streq`. -/
theorem Run.exists_nStep_of_reachable
    (calcStep : Code → Code → Prop) (streq : Code → Code → Prop)
    (hrefl : ∀ c, streq c c)
    (htrans : ∀ {c₁ c₂ c₃}, streq c₁ c₂ → streq c₂ c₃ → streq c₁ c₃)
    (hsim : ∀ {c₁ c₂ c₂'}, streq c₁ c₂ → calcStep c₂ c₂' → ∃ c₁', calcStep c₁ c₁' ∧ streq c₁' c₂')
    (hprin : ∀ {l s₁ s₂}, M.IsReachable s₁ → M.isPrincipal l = true → M.step l s₁ s₂ →
      ∃ c', calcStep (M.readback s₁) c' ∧ streq c' (M.readback s₂))
    (hsearch : ∀ {l s₁ s₂}, M.IsReachable s₁ → M.isPrincipal l = false → M.step l s₁ s₂ →
      M.readback s₁ = M.readback s₂)
    {s₁ s₂ : State} (hreach : M.IsReachable s₁) (r : M.Run s₁ s₂) :
    ∃ c', Relation.NStep calcStep r.principalCount (M.readback s₁) c' ∧
      streq c' (M.readback s₂) := by
  induction r with
  | nil s =>
    exact ⟨M.readback s, Relation.NStep.refl (M.readback s), hrefl (M.readback s)⟩
  | @cons l s₁ s₂ s₃ hstep r ih =>
    have hreach₂ : M.IsReachable s₂ := isReachable_of_step_label hreach hstep
    rcases ih hreach₂ with ⟨c₂', hsteps₂, hstreq₂⟩
    cases hp : M.isPrincipal l
    · have hrb : M.readback s₁ = M.readback s₂ := hsearch hreach hp hstep
      simp only [Run.principalCount_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c₂', hrb ▸ hsteps₂, hstreq₂⟩
    · rcases hprin hreach hp hstep with ⟨c₁', hcalc₁, hstreq₁⟩
      have hlift : ∀ {n : ℕ} {a b b' : Code},
          streq a b → Relation.NStep calcStep n b b' →
          ∃ a', Relation.NStep calcStep n a a' ∧ streq a' b' := by
        intro n
        induction n with
        | zero =>
          intro a b b' hab hnb
          rcases Relation.nStep_zero_iff.mp hnb with rfl
          exact ⟨a, .refl a, hab⟩
        | succ k ihk =>
          intro a b b' hab hnb
          rcases Relation.nStep_succ_iff.mp hnb with ⟨b₁, hbb₁, hb₁b'⟩
          rcases hsim hab hbb₁ with ⟨a₁, haa₁, ha₁b₁⟩
          rcases ihk ha₁b₁ hb₁b' with ⟨a', ha₁a', ha'b'⟩
          exact ⟨a', .head haa₁ ha₁a', ha'b'⟩
      rcases hlift hstreq₁ hsteps₂ with ⟨c', hsteps', hstreq'⟩
      simp only [Run.principalCount_cons, hp, ↓reduceIte]
      exact ⟨c', .head hcalc₁ hsteps', htrans hstreq' hstreq₂⟩

/-- **Abstract Simulation / Distillation Theorem from an Initial State**:
any run `r : M.Run s₀ s` from an initial state `M.init c s₀` distills into an
`r.principalCount`-step `calcStep`-reduction from `c` to some `c'` related to `M.readback s` by
`streq`. -/
theorem Run.exists_nStep_of_init
    (calcStep : Code → Code → Prop) (streq : Code → Code → Prop)
    (hrefl : ∀ c, streq c c)
    (htrans : ∀ {c₁ c₂ c₃}, streq c₁ c₂ → streq c₂ c₃ → streq c₁ c₃)
    (hsim : ∀ {c₁ c₂ c₂'}, streq c₁ c₂ → calcStep c₂ c₂' → ∃ c₁', calcStep c₁ c₁' ∧ streq c₁' c₂')
    (hprin : ∀ {l s₁ s₂}, M.IsReachable s₁ → M.isPrincipal l = true → M.step l s₁ s₂ →
      ∃ c', calcStep (M.readback s₁) c' ∧ streq c' (M.readback s₂))
    (hsearch : ∀ {l s₁ s₂}, M.IsReachable s₁ → M.isPrincipal l = false → M.step l s₁ s₂ →
      M.readback s₁ = M.readback s₂)
    {c : Code} {s₀ s : State} (hinit : M.init c s₀) (r : M.Run s₀ s) :
    ∃ c', Relation.NStep calcStep r.principalCount c c' ∧ streq c' (M.readback s) := by
  have hreach : M.IsReachable s₀ := isReachable_of_init hinit
  rcases r.exists_nStep_of_reachable calcStep streq hrefl htrans hsim hprin hsearch hreach with
    ⟨c', hsteps, hstreq⟩
  rw [M.init_readback hinit] at hsteps
  exact ⟨c', hsteps, hstreq⟩

/-- Reflexive-transitive corollary of `AbstractMachine.Run.exists_nStep_of_init`: any run
`r : M.Run s₀ s` from an initial state `M.init c s₀` yields `Relation.ReflTransGen calcStep c c'`
for some `c'` with `streq c' (M.readback s)`. -/
theorem Run.exists_reflTransGen_of_init
    (calcStep : Code → Code → Prop) (streq : Code → Code → Prop)
    (hrefl : ∀ c, streq c c)
    (htrans : ∀ {c₁ c₂ c₃}, streq c₁ c₂ → streq c₂ c₃ → streq c₁ c₃)
    (hsim : ∀ {c₁ c₂ c₂'}, streq c₁ c₂ → calcStep c₂ c₂' → ∃ c₁', calcStep c₁ c₁' ∧ streq c₁' c₂')
    (hprin : ∀ {l s₁ s₂}, M.IsReachable s₁ → M.isPrincipal l = true → M.step l s₁ s₂ →
      ∃ c', calcStep (M.readback s₁) c' ∧ streq c' (M.readback s₂))
    (hsearch : ∀ {l s₁ s₂}, M.IsReachable s₁ → M.isPrincipal l = false → M.step l s₁ s₂ →
      M.readback s₁ = M.readback s₂)
    {c : Code} {s₀ s : State} (hinit : M.init c s₀) (r : M.Run s₀ s) :
    ∃ c', Relation.ReflTransGen calcStep c c' ∧ streq c' (M.readback s) := by
  rcases r.exists_nStep_of_init calcStep streq hrefl htrans hsim hprin hsearch hinit with
    ⟨c', hsteps, hstreq⟩
  exact ⟨c', hsteps.to_reflTransGen, hstreq⟩

end SimulationDistillation

section NonVacuityWitnesses

private def witnessMachine : AbstractMachine ℕ (Fin 4) Bool where
  step l s₁ s₂ :=
    (l = false ∧ s₁ = 0 ∧ s₂ = 1) ∨
      (l = true ∧ s₁ = 1 ∧ s₂ = 2)
  isPrincipal l := l
  init c s := s = 0 ∧ c = 0
  readback s := if s = 2 then 1 else 0
  init_readback := by
    rintro c s ⟨rfl, rfl⟩
    rfl

private theorem witnessMachine_anyStep_iff {s₁ s₂ : Fin 4} :
    witnessMachine.anyStep s₁ s₂ ↔ (s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 2) := by
  simp only [anyStep_iff, witnessMachine]
  constructor
  · rintro ⟨l, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨false, Or.inl ⟨rfl, h1, h2⟩⟩
    · exact ⟨true, Or.inr ⟨rfl, h1, h2⟩⟩

/-- Positive non-vacuity witness: there exists a concrete abstract machine admitting an initial
state, a run containing both principal and search transitions, and a reachable final state. -/
theorem exists_run_to_isFinal :
    ∃ (M : AbstractMachine ℕ (Fin 4) Bool) (c : ℕ) (s₀ s : Fin 4) (r : M.Run s₀ s),
      M.init c s₀ ∧ M.IsFinal s ∧ 0 < r.principalCount ∧ 0 < r.searchCount := by
  have hstep01 : witnessMachine.step false 0 1 := Or.inl ⟨rfl, rfl, rfl⟩
  have hstep12 : witnessMachine.step true 1 2 := Or.inr ⟨rfl, rfl, rfl⟩
  let r : witnessMachine.Run 0 2 := .cons hstep01 (.cons hstep12 (.nil 2))
  refine ⟨witnessMachine, 0, 0, 2, r, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [isFinal_iff_not_anyStep]
    intro s' hstep
    rcases witnessMachine_anyStep_iff.mp hstep with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · dsimp [r]
    rw [Run.principalCount_cons, Run.principalCount_cons, Run.principalCount_nil]
    simp [witnessMachine]
  · dsimp [r]
    rw [Run.searchCount_cons, Run.searchCount_cons, Run.searchCount_nil]
    simp [witnessMachine]

/-- Negative non-vacuity witness: there exists a concrete abstract machine and a configuration
that is not reachable from any initial state. -/
theorem exists_not_isReachable :
    ∃ (M : AbstractMachine ℕ (Fin 4) Bool) (s : Fin 4), ¬ M.IsReachable s := by
  refine ⟨witnessMachine, 3, ?_⟩
  rintro ⟨c, s₀, ⟨rfl, _⟩, hrtc⟩
  have hne : ∀ x y : Fin 4, Relation.ReflTransGen witnessMachine.anyStep x y →
      x ≠ 3 → y ≠ 3 := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hx
      have _ := ih hx
      rcases witnessMachine_anyStep_iff.mp hbc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  exact hne 0 3 hrtc (by decide) rfl

end NonVacuityWitnesses

end AbstractMachine
