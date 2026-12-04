module

public import PaperLib.Data.Tree.FullTree
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.Partition

/-!
# Infinite Tree Automata on Full Infinite Trees

Formalizes nondeterministic Büchi, Rabin, and Streett tree automata (`BuchiTreeAutomaton`,
`RabinTreeAutomaton`, `StreettTreeAutomaton`) over full `D`-ary infinite trees (`FullTree D α`),
the Büchi-to-Rabin embedding (`BuchiTreeAutomaton.toRabin_language`), explicit finite-state Rabin
tree automata (`ExplicitRTA`, `ExplicitRTA.toRabin`) together with an injective prefix-free binary
encoding (`encodeExplicitRTA`), and base-case, boundary, and sharpness theorems
(`RabinTreeAutomaton.const_nonempty_and_regular`,
`RabinTreeAutomaton.language_eq_empty_of_pairs_nil`,
`zeroDegree_explicitRTA_empty_pairs_accepts`,
`StreettTreeAutomaton.language_eq_empty_of_finite_univ_empty`, and
`exists_infiniteState_streett_nonempty_no_regular`).

## Main declarations

- **Automata on full infinite trees**: `Computability.BuchiTreeAutomaton`,
  `Computability.RabinTreeAutomaton`, `Computability.StreettTreeAutomaton`, their run,
  initialization, acceptance, and language predicates (`IsRun`, `IsInitialized`, `IsAccepting`,
  `Accepts`, `language`), and `Computability.BuchiTreeAutomaton.toRabin` with
  `Computability.BuchiTreeAutomaton.toRabin_language`.
- **Explicit finite automata and encoding**: `Computability.ExplicitRTA`,
  `Computability.ExplicitRTA.toRabin`, `Computability.encodeTransition`,
  `Computability.encodeTransitions`, `Computability.encodePair`, `Computability.encodePairs`,
  `Computability.encodeExplicitRTA`, and `Computability.encodeExplicitRTA_injective`.
- **Base cases, boundary behavior, and sharpness**:
  `Computability.RabinTreeAutomaton.const_nonempty_and_regular`,
  `Computability.RabinTreeAutomaton.language_eq_empty_of_pairs_nil`,
  `Computability.zeroDegree_explicitRTA_empty_pairs_accepts`,
  `Computability.StreettTreeAutomaton.language_eq_empty_of_finite_univ_empty`,
  `Computability.exists_infiniteState_streett_nonempty_no_regular`.
-/

public section

universe u v

namespace Computability

open Data

/-! ### Section 1: Büchi, Rabin, and Streett Tree Automata on Full Infinite Trees -/

/-- A nondeterministic Büchi tree automaton over full `degree`-ary trees with state type `Q`
and label alphabet `α`. -/
structure BuchiTreeAutomaton (Q : Type u) (α : Type v) where
  /-- Branching degree of input trees. -/
  degree : ℕ
  /-- Set of initial states at the root. -/
  init : Set Q
  /-- Transition relation on `(state, label, successor-state tuple)`. -/
  transitions : Set (Q × α × (Fin degree → Q))
  /-- Set of Büchi accepting states. -/
  accept : Set Q

namespace BuchiTreeAutomaton

variable {Q : Type u} {α : Type v} (B : BuchiTreeAutomaton Q α)

/-- `ρ : FullTree B.degree Q` is a valid run of `B` on `t : FullTree B.degree α`. -/
def IsRun (t : FullTree B.degree α) (ρ : FullTree B.degree Q) : Prop :=
  ∀ u : List (Fin B.degree), (ρ u, t u, fun i : Fin B.degree ↦ ρ (u ++ [i])) ∈ B.transitions

/-- Definitional unfolding of `BuchiTreeAutomaton.IsRun`. -/
lemma isRun_def (t : FullTree B.degree α) (ρ : FullTree B.degree Q) :
    B.IsRun t ρ =
      (∀ u : List (Fin B.degree),
        (ρ u, t u, fun i : Fin B.degree ↦ ρ (u ++ [i])) ∈ B.transitions) := by
  rfl

/-- Characterization of valid runs of a Büchi tree automaton. -/
theorem isRun_iff (t : FullTree B.degree α) (ρ : FullTree B.degree Q) :
    B.IsRun t ρ ↔
      ∀ u : List (Fin B.degree),
        (ρ u, t u, fun i : Fin B.degree ↦ ρ (u ++ [i])) ∈ B.transitions :=
  Iff.rfl

/-- `ρ` is initialized at the root `[]` with an initial state in `B.init`. -/
def IsInitialized (ρ : FullTree B.degree Q) : Prop :=
  ρ [] ∈ B.init

/-- Definitional unfolding of `BuchiTreeAutomaton.IsInitialized`. -/
lemma isInitialized_def (ρ : FullTree B.degree Q) :
    B.IsInitialized ρ = (ρ [] ∈ B.init) := by
  rfl

@[simp, grind =]
theorem isInitialized_iff (ρ : FullTree B.degree Q) :
    B.IsInitialized ρ ↔ ρ [] ∈ B.init :=
  Iff.rfl

/-- Büchi acceptance condition: along every branch `π`, `ρ` visits `B.accept` infinitely often. -/
def IsAccepting (ρ : FullTree B.degree Q) : Prop :=
  ∀ π : Branch B.degree, (FullTree.infOften ρ π ∩ B.accept).Nonempty

/-- Definitional unfolding of `BuchiTreeAutomaton.IsAccepting`. -/
lemma isAccepting_def (ρ : FullTree B.degree Q) :
    B.IsAccepting ρ =
      (∀ π : Branch B.degree, (FullTree.infOften ρ π ∩ B.accept).Nonempty) := by
  rfl

/-- Characterization of accepting runs of a Büchi tree automaton. -/
theorem isAccepting_iff (ρ : FullTree B.degree Q) :
    B.IsAccepting ρ ↔
      ∀ π : Branch B.degree, (FullTree.infOften ρ π ∩ B.accept).Nonempty :=
  Iff.rfl

/-- `B` accepts tree `t` if `t` admits an initialized accepting run `ρ`. -/
def Accepts (t : FullTree B.degree α) : Prop :=
  ∃ ρ : FullTree B.degree Q, B.IsRun t ρ ∧ B.IsInitialized ρ ∧ B.IsAccepting ρ

/-- Definitional unfolding of `BuchiTreeAutomaton.Accepts`. -/
lemma accepts_def (t : FullTree B.degree α) :
    B.Accepts t =
      (∃ ρ : FullTree B.degree Q, B.IsRun t ρ ∧ B.IsInitialized ρ ∧ B.IsAccepting ρ) := by
  rfl

/-- Characterization of tree acceptance by a Büchi tree automaton. -/
theorem accepts_iff (t : FullTree B.degree α) :
    B.Accepts t ↔
      ∃ ρ : FullTree B.degree Q, B.IsRun t ρ ∧ B.IsInitialized ρ ∧ B.IsAccepting ρ :=
  Iff.rfl

/-- The tree language recognized by `B`. -/
def language : Set (FullTree B.degree α) :=
  {t | B.Accepts t}

/-- Definitional unfolding of `BuchiTreeAutomaton.language`. -/
lemma language_def : B.language = {t | B.Accepts t} := by
  rfl

@[simp, grind =]
theorem mem_language_iff (t : FullTree B.degree α) :
    t ∈ B.language ↔ B.Accepts t :=
  Iff.rfl

end BuchiTreeAutomaton

/-- A nondeterministic Rabin tree automaton over full `degree`-ary trees with state type `Q`
and label alphabet `α`. Each pair `(E, F)` in `pairs` requires visiting `E` infinitely often and
`F` only finitely often along a branch. -/
structure RabinTreeAutomaton (Q : Type u) (α : Type v) where
  /-- Branching degree of input trees. -/
  degree : ℕ
  /-- Set of initial states at the root. -/
  init : Set Q
  /-- Transition relation on `(state, label, successor-state tuple)`. -/
  transitions : Set (Q × α × (Fin degree → Q))
  /-- Finite list of Rabin acceptance pairs `(E, F)`. -/
  pairs : List (Set Q × Set Q)

namespace RabinTreeAutomaton

variable {Q : Type u} {α : Type v} (A : RabinTreeAutomaton Q α)

/-- `ρ : FullTree A.degree Q` is a valid run of `A` on `t : FullTree A.degree α`. -/
def IsRun (t : FullTree A.degree α) (ρ : FullTree A.degree Q) : Prop :=
  ∀ u : List (Fin A.degree), (ρ u, t u, fun i : Fin A.degree ↦ ρ (u ++ [i])) ∈ A.transitions

/-- Definitional unfolding of `RabinTreeAutomaton.IsRun`. -/
lemma isRun_def (t : FullTree A.degree α) (ρ : FullTree A.degree Q) :
    A.IsRun t ρ =
      (∀ u : List (Fin A.degree),
        (ρ u, t u, fun i : Fin A.degree ↦ ρ (u ++ [i])) ∈ A.transitions) := by
  rfl

/-- Characterization of valid runs of a Rabin tree automaton. -/
theorem isRun_iff (t : FullTree A.degree α) (ρ : FullTree A.degree Q) :
    A.IsRun t ρ ↔
      ∀ u : List (Fin A.degree),
        (ρ u, t u, fun i : Fin A.degree ↦ ρ (u ++ [i])) ∈ A.transitions :=
  Iff.rfl

/-- `ρ` is initialized at the root `[]` with an initial state in `A.init`. -/
def IsInitialized (ρ : FullTree A.degree Q) : Prop :=
  ρ [] ∈ A.init

/-- Definitional unfolding of `RabinTreeAutomaton.IsInitialized`. -/
lemma isInitialized_def (ρ : FullTree A.degree Q) :
    A.IsInitialized ρ = (ρ [] ∈ A.init) := by
  rfl

@[simp, grind =]
theorem isInitialized_iff (ρ : FullTree A.degree Q) :
    A.IsInitialized ρ ↔ ρ [] ∈ A.init :=
  Iff.rfl

/-- Rabin acceptance condition: along every branch `π`, some pair `p ∈ A.pairs` has `p.1`
visited infinitely often and `p.2` visited only finitely often. -/
def IsAccepting (ρ : FullTree A.degree Q) : Prop :=
  ∀ π : Branch A.degree,
    ∃ p ∈ A.pairs, (FullTree.infOften ρ π ∩ p.1).Nonempty ∧ Disjoint (FullTree.infOften ρ π) p.2

/-- Definitional unfolding of `RabinTreeAutomaton.IsAccepting`. -/
lemma isAccepting_def (ρ : FullTree A.degree Q) :
    A.IsAccepting ρ =
      (∀ π : Branch A.degree,
        ∃ p ∈ A.pairs,
          (FullTree.infOften ρ π ∩ p.1).Nonempty ∧ Disjoint (FullTree.infOften ρ π) p.2) := by
  rfl

/-- Characterization of accepting runs of a Rabin tree automaton. -/
theorem isAccepting_iff (ρ : FullTree A.degree Q) :
    A.IsAccepting ρ ↔
      ∀ π : Branch A.degree,
        ∃ p ∈ A.pairs,
          (FullTree.infOften ρ π ∩ p.1).Nonempty ∧ Disjoint (FullTree.infOften ρ π) p.2 :=
  Iff.rfl

/-- `A` accepts tree `t` if `t` admits an initialized accepting run `ρ`. -/
def Accepts (t : FullTree A.degree α) : Prop :=
  ∃ ρ : FullTree A.degree Q, A.IsRun t ρ ∧ A.IsInitialized ρ ∧ A.IsAccepting ρ

/-- Definitional unfolding of `RabinTreeAutomaton.Accepts`. -/
lemma accepts_def (t : FullTree A.degree α) :
    A.Accepts t =
      (∃ ρ : FullTree A.degree Q, A.IsRun t ρ ∧ A.IsInitialized ρ ∧ A.IsAccepting ρ) := by
  rfl

/-- Characterization of tree acceptance by a Rabin tree automaton. -/
theorem accepts_iff (t : FullTree A.degree α) :
    A.Accepts t ↔
      ∃ ρ : FullTree A.degree Q, A.IsRun t ρ ∧ A.IsInitialized ρ ∧ A.IsAccepting ρ :=
  Iff.rfl

/-- The tree language recognized by `A`. -/
def language : Set (FullTree A.degree α) :=
  {t | A.Accepts t}

/-- Definitional unfolding of `RabinTreeAutomaton.language`. -/
lemma language_def : A.language = {t | A.Accepts t} := by
  rfl

@[simp, grind =]
theorem mem_language_iff (t : FullTree A.degree α) :
    t ∈ A.language ↔ A.Accepts t :=
  Iff.rfl

end RabinTreeAutomaton

/-- A nondeterministic Streett tree automaton over full `degree`-ary trees with state type `Q`
and label alphabet `α`. Each pair `(E, F)` in `pairs` requires that visiting `E` infinitely often
along a branch implies visiting `F` infinitely often along that branch. -/
structure StreettTreeAutomaton (Q : Type u) (α : Type v) where
  /-- Branching degree of input trees. -/
  degree : ℕ
  /-- Set of initial states at the root. -/
  init : Set Q
  /-- Transition relation on `(state, label, successor-state tuple)`. -/
  transitions : Set (Q × α × (Fin degree → Q))
  /-- Finite list of Streett acceptance pairs `(E, F)`. -/
  pairs : List (Set Q × Set Q)

namespace StreettTreeAutomaton

variable {Q : Type u} {α : Type v} (A : StreettTreeAutomaton Q α)

/-- `ρ : FullTree A.degree Q` is a valid run of `A` on `t : FullTree A.degree α`. -/
def IsRun (t : FullTree A.degree α) (ρ : FullTree A.degree Q) : Prop :=
  ∀ u : List (Fin A.degree), (ρ u, t u, fun i : Fin A.degree ↦ ρ (u ++ [i])) ∈ A.transitions

/-- Definitional unfolding of `StreettTreeAutomaton.IsRun`. -/
lemma isRun_def (t : FullTree A.degree α) (ρ : FullTree A.degree Q) :
    A.IsRun t ρ =
      (∀ u : List (Fin A.degree),
        (ρ u, t u, fun i : Fin A.degree ↦ ρ (u ++ [i])) ∈ A.transitions) := by
  rfl

/-- Characterization of valid runs of a Streett tree automaton. -/
theorem isRun_iff (t : FullTree A.degree α) (ρ : FullTree A.degree Q) :
    A.IsRun t ρ ↔
      ∀ u : List (Fin A.degree),
        (ρ u, t u, fun i : Fin A.degree ↦ ρ (u ++ [i])) ∈ A.transitions :=
  Iff.rfl

/-- `ρ` is initialized at the root `[]` with an initial state in `A.init`. -/
def IsInitialized (ρ : FullTree A.degree Q) : Prop :=
  ρ [] ∈ A.init

/-- Definitional unfolding of `StreettTreeAutomaton.IsInitialized`. -/
lemma isInitialized_def (ρ : FullTree A.degree Q) :
    A.IsInitialized ρ = (ρ [] ∈ A.init) := by
  rfl

@[simp, grind =]
theorem isInitialized_iff (ρ : FullTree A.degree Q) :
    A.IsInitialized ρ ↔ ρ [] ∈ A.init :=
  Iff.rfl

/-- Streett acceptance condition: along every branch `π`, for every pair `p ∈ A.pairs`, visiting
`p.1` infinitely often implies visiting `p.2` infinitely often. -/
def IsAccepting (ρ : FullTree A.degree Q) : Prop :=
  ∀ π : Branch A.degree,
    ∀ p ∈ A.pairs, (FullTree.infOften ρ π ∩ p.1).Nonempty → (FullTree.infOften ρ π ∩ p.2).Nonempty

/-- Definitional unfolding of `StreettTreeAutomaton.IsAccepting`. -/
lemma isAccepting_def (ρ : FullTree A.degree Q) :
    A.IsAccepting ρ =
      (∀ π : Branch A.degree,
        ∀ p ∈ A.pairs,
          (FullTree.infOften ρ π ∩ p.1).Nonempty → (FullTree.infOften ρ π ∩ p.2).Nonempty) := by
  rfl

/-- Characterization of accepting runs of a Streett tree automaton. -/
theorem isAccepting_iff (ρ : FullTree A.degree Q) :
    A.IsAccepting ρ ↔
      ∀ π : Branch A.degree,
        ∀ p ∈ A.pairs,
          (FullTree.infOften ρ π ∩ p.1).Nonempty → (FullTree.infOften ρ π ∩ p.2).Nonempty :=
  Iff.rfl

/-- `A` accepts tree `t` if `t` admits an initialized accepting run `ρ`. -/
def Accepts (t : FullTree A.degree α) : Prop :=
  ∃ ρ : FullTree A.degree Q, A.IsRun t ρ ∧ A.IsInitialized ρ ∧ A.IsAccepting ρ

/-- Definitional unfolding of `StreettTreeAutomaton.Accepts`. -/
lemma accepts_def (t : FullTree A.degree α) :
    A.Accepts t =
      (∃ ρ : FullTree A.degree Q, A.IsRun t ρ ∧ A.IsInitialized ρ ∧ A.IsAccepting ρ) := by
  rfl

/-- Characterization of tree acceptance by a Streett tree automaton. -/
theorem accepts_iff (t : FullTree A.degree α) :
    A.Accepts t ↔
      ∃ ρ : FullTree A.degree Q, A.IsRun t ρ ∧ A.IsInitialized ρ ∧ A.IsAccepting ρ :=
  Iff.rfl

/-- The tree language recognized by `A`. -/
def language : Set (FullTree A.degree α) :=
  {t | A.Accepts t}

/-- Definitional unfolding of `StreettTreeAutomaton.language`. -/
lemma language_def : A.language = {t | A.Accepts t} := by
  rfl

@[simp, grind =]
theorem mem_language_iff (t : FullTree A.degree α) :
    t ∈ A.language ↔ A.Accepts t :=
  Iff.rfl

end StreettTreeAutomaton

namespace BuchiTreeAutomaton

variable {Q : Type u} {α : Type v} (B : BuchiTreeAutomaton Q α)

/-- Canonical single-pair embedding of a Büchi tree automaton into a Rabin tree automaton
with `pairs := [(B.accept, ∅)]`. -/
@[expose] def toRabin : RabinTreeAutomaton Q α where
  degree := B.degree
  init := B.init
  transitions := B.transitions
  pairs := [(B.accept, ∅)]

/-- Definitional unfolding of `BuchiTreeAutomaton.toRabin`. -/
lemma toRabin_def :
    B.toRabin =
      { degree := B.degree
        init := B.init
        transitions := B.transitions
        pairs := [(B.accept, ∅)] } := by
  rfl

@[simp, grind =]
theorem toRabin_degree : B.toRabin.degree = B.degree := by
  rfl

@[simp, grind =]
theorem toRabin_init : B.toRabin.init = B.init := by
  rfl

/-- Transition set of `B.toRabin` equals `B.transitions`. -/
theorem toRabin_transitions : B.toRabin.transitions = B.transitions := by
  rfl

@[simp, grind =]
theorem toRabin_pairs : B.toRabin.pairs = [(B.accept, ∅)] := by
  rfl

@[simp, grind =]
theorem toRabin_isRun_iff (t : FullTree B.degree α) (ρ : FullTree B.degree Q) :
    B.toRabin.IsRun t ρ ↔ B.IsRun t ρ :=
  Iff.rfl

@[simp, grind =]
theorem toRabin_isInitialized_iff (ρ : FullTree B.degree Q) :
    B.toRabin.IsInitialized ρ ↔ B.IsInitialized ρ :=
  Iff.rfl

@[simp, grind =]
theorem toRabin_isAccepting_iff (ρ : FullTree B.degree Q) :
    B.toRabin.IsAccepting ρ ↔ B.IsAccepting ρ := by
  dsimp only [RabinTreeAutomaton.IsAccepting, BuchiTreeAutomaton.IsAccepting, toRabin]
  simp

@[simp, grind =]
theorem toRabin_accepts_iff (t : FullTree B.degree α) :
    B.toRabin.Accepts t ↔ B.Accepts t := by
  dsimp only [RabinTreeAutomaton.Accepts, BuchiTreeAutomaton.Accepts,
    RabinTreeAutomaton.IsRun, BuchiTreeAutomaton.IsRun,
    RabinTreeAutomaton.IsInitialized, BuchiTreeAutomaton.IsInitialized,
    RabinTreeAutomaton.IsAccepting, BuchiTreeAutomaton.IsAccepting, toRabin]
  simp

/-- Every Büchi tree automaton recognizes the exact same tree language as its single-pair
Rabin embedding `B.toRabin`. -/
@[simp, grind =]
theorem toRabin_language : B.toRabin.language = B.language := by
  ext t
  exact B.toRabin_accepts_iff t

end BuchiTreeAutomaton

/-! ### Section 2: Explicit Finite Rabin Tree Automata and Binary Encoding -/

/-- Explicit finite combinatorial specification of a Rabin tree automaton on states
`Fin numStates` and input alphabet `Fin alphaSize` over full `degree`-ary trees. -/
@[ext]
structure ExplicitRTA where
  /-- Number of states. -/
  numStates : ℕ
  /-- Size of the input label alphabet. -/
  alphaSize : ℕ
  /-- Branching degree of input trees. -/
  degree : ℕ
  /-- List of initial state indices. -/
  init : List ℕ
  /-- Explicit transition list of triples `(q, a, succs)`. -/
  transitions : List (ℕ × ℕ × List ℕ)
  /-- List of Rabin acceptance pairs `(E, F)` encoded as state-index lists. -/
  pairs : List (List ℕ × List ℕ)

namespace ExplicitRTA

/-- Realizes an `ExplicitRTA` as a `RabinTreeAutomaton (Fin R.numStates) (Fin R.alphaSize)`. -/
@[expose] def toRabin (R : ExplicitRTA) :
    RabinTreeAutomaton (Fin R.numStates) (Fin R.alphaSize) where
  degree := R.degree
  init := {q | q.1 ∈ R.init}
  transitions :=
    {tr | (tr.1.1, tr.2.1.1, List.ofFn (fun i : Fin R.degree ↦ (tr.2.2 i).1)) ∈ R.transitions}
  pairs := R.pairs.map fun p ↦ ({q | q.1 ∈ p.1}, {q | q.1 ∈ p.2})

/-- Definitional unfolding of `ExplicitRTA.toRabin`. -/
lemma toRabin_def (R : ExplicitRTA) :
    R.toRabin =
      { degree := R.degree
        init := {q | q.1 ∈ R.init}
        transitions :=
          {tr |
            (tr.1.1, tr.2.1.1, List.ofFn (fun i : Fin R.degree ↦ (tr.2.2 i).1)) ∈ R.transitions}
        pairs := R.pairs.map fun p ↦ ({q | q.1 ∈ p.1}, {q | q.1 ∈ p.2}) } := by
  rfl

@[simp, grind =]
theorem toRabin_degree (R : ExplicitRTA) : R.toRabin.degree = R.degree := by
  rfl

@[simp, grind =]
theorem toRabin_init (R : ExplicitRTA) : R.toRabin.init = {q | q.1 ∈ R.init} := by
  rfl

/-- Transition set of `R.toRabin`. -/
theorem toRabin_transitions (R : ExplicitRTA) :
    R.toRabin.transitions =
      {tr |
        (tr.1.1, tr.2.1.1, List.ofFn (fun i : Fin R.degree ↦ (tr.2.2 i).1)) ∈ R.transitions} := by
  rfl

@[simp, grind =]
theorem toRabin_pairs (R : ExplicitRTA) :
    R.toRabin.pairs = R.pairs.map fun p ↦ ({q | q.1 ∈ p.1}, {q | q.1 ∈ p.2}) := by
  rfl

/-- Number of Rabin pairs of `R.toRabin` equals `R.pairs.length`. -/
theorem toRabin_pairs_length (R : ExplicitRTA) :
    R.toRabin.pairs.length = R.pairs.length := by
  simp

end ExplicitRTA

/-- Prefix-free binary encoding of a single explicit transition `(q, a, succs)`. -/
def encodeTransition (tr : ℕ × ℕ × List ℕ) : List Bool :=
  encodeBitChunks [encodeBinaryNat tr.1, encodeBinaryNat tr.2.1, encodeBinaryNatList tr.2.2]

/-- Definitional unfolding of `Computability.encodeTransition`. -/
lemma encodeTransition_def (tr : ℕ × ℕ × List ℕ) :
    encodeTransition tr =
      encodeBitChunks
        [encodeBinaryNat tr.1, encodeBinaryNat tr.2.1, encodeBinaryNatList tr.2.2] := by
  rfl

/-- `encodeTransition` is injective. -/
theorem encodeTransition_injective : Function.Injective encodeTransition := by
  intro tr₁ tr₂ h
  have hlist := encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨h1, h2, h3⟩
  exact Prod.ext (encodeBinaryNat_injective h1)
    (Prod.ext (encodeBinaryNat_injective h2) (encodeBinaryNatList_injective h3))

/-- Prefix-free binary encoding of a transition list `List (ℕ × ℕ × List ℕ)`. -/
def encodeTransitions (trs : List (ℕ × ℕ × List ℕ)) : List Bool :=
  encodeBitChunks (trs.map encodeTransition)

/-- Definitional unfolding of `Computability.encodeTransitions`. -/
lemma encodeTransitions_def (trs : List (ℕ × ℕ × List ℕ)) :
    encodeTransitions trs = encodeBitChunks (trs.map encodeTransition) := by
  rfl

/-- `encodeTransitions` is injective. -/
theorem encodeTransitions_injective : Function.Injective encodeTransitions :=
  encodeBitChunks_injective.comp (List.map_injective_iff.mpr encodeTransition_injective)

/-- Prefix-free binary encoding of a single explicit Rabin pair `(E, F)`. -/
def encodePair (p : List ℕ × List ℕ) : List Bool :=
  encodeBitChunks [encodeBinaryNatList p.1, encodeBinaryNatList p.2]

/-- Definitional unfolding of `Computability.encodePair`. -/
lemma encodePair_def (p : List ℕ × List ℕ) :
    encodePair p = encodeBitChunks [encodeBinaryNatList p.1, encodeBinaryNatList p.2] := by
  rfl

/-- `encodePair` is injective. -/
theorem encodePair_injective : Function.Injective encodePair := by
  intro p₁ p₂ h
  have hlist := encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at hlist
  exact Prod.ext (encodeBinaryNatList_injective hlist.1)
    (encodeBinaryNatList_injective hlist.2)

/-- Prefix-free binary encoding of a list of explicit Rabin pairs. -/
def encodePairs (ps : List (List ℕ × List ℕ)) : List Bool :=
  encodeBitChunks (ps.map encodePair)

/-- Definitional unfolding of `Computability.encodePairs`. -/
lemma encodePairs_def (ps : List (List ℕ × List ℕ)) :
    encodePairs ps = encodeBitChunks (ps.map encodePair) := by
  rfl

/-- `encodePairs` is injective. -/
theorem encodePairs_injective : Function.Injective encodePairs :=
  encodeBitChunks_injective.comp (List.map_injective_iff.mpr encodePair_injective)

/-- Canonical prefix-free binary encoding of an `ExplicitRTA` over `List Bool`. -/
def encodeExplicitRTA (R : ExplicitRTA) : List Bool :=
  encodeBitChunks
    [ encodeBinaryNat R.numStates
    , encodeBinaryNat R.alphaSize
    , encodeBinaryNat R.degree
    , encodeBinaryNatList R.init
    , encodeTransitions R.transitions
    , encodePairs R.pairs ]

/-- Definitional unfolding of `Computability.encodeExplicitRTA`. -/
lemma encodeExplicitRTA_def (R : ExplicitRTA) :
    encodeExplicitRTA R =
      encodeBitChunks
        [ encodeBinaryNat R.numStates
        , encodeBinaryNat R.alphaSize
        , encodeBinaryNat R.degree
        , encodeBinaryNatList R.init
        , encodeTransitions R.transitions
        , encodePairs R.pairs ] := by
  rfl

/-- `encodeExplicitRTA` is injective on `ExplicitRTA`. -/
theorem encodeExplicitRTA_injective : Function.Injective encodeExplicitRTA := by
  intro R₁ R₂ h
  have hlist := encodeBitChunks_injective h
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ExplicitRTA.ext (encodeBinaryNat_injective h1) (encodeBinaryNat_injective h2)
    (encodeBinaryNat_injective h3) (encodeBinaryNatList_injective h4)
    (encodeTransitions_injective h5) (encodePairs_injective h6)

/-! ### Section 3: Base Cases, Boundary Behavior, and Sharpness -/

/-- For every branching degree `D : ℕ` and alphabet element `a : α`, the one-state
single-transition Rabin tree automaton over `Unit` with pair `(Set.univ, ∅)` accepts the constant
tree `fun _ ↦ a`, so its language is nonempty and contains a regular tree. -/
theorem RabinTreeAutomaton.const_nonempty_and_regular (D : ℕ) {α : Type v} (a : α) :
    let A : RabinTreeAutomaton Unit α :=
      { degree := D
        init := Set.univ
        transitions := {((), a, fun _ ↦ ())}
        pairs := [(Set.univ, ∅)] }
    A.language.Nonempty ∧ ∃ t ∈ A.language, FullTree.IsRegular t := by
  intro A
  let t : FullTree D α := fun _ ↦ a
  let ρ : FullTree D Unit := fun _ ↦ ()
  have ht : t ∈ A.language := by
    refine ⟨ρ, fun _ ↦ rfl, trivial, fun π ↦ ⟨(Set.univ, ∅), List.mem_cons_self, ?_, ?_⟩⟩
    · refine ⟨(), ?_, trivial⟩
      rw [FullTree.mem_infOften_iff]
      intro N
      exact ⟨N, le_rfl, rfl⟩
    · exact disjoint_bot_right
  exact ⟨⟨t, ht⟩, t, ht, FullTree.isRegular_const a⟩

/-- When `0 < A.degree` and `A.pairs = []`, a Rabin tree automaton recognizes the empty
language. -/
theorem RabinTreeAutomaton.language_eq_empty_of_pairs_nil {Q : Type u} {α : Type v}
    (A : RabinTreeAutomaton Q α) (hD : 0 < A.degree) (hp : A.pairs = []) :
    A.language = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false, mem_language_iff, accepts_iff, not_exists, not_and]
  intro ρ _ _ hAcc
  obtain ⟨p, hpMem, _⟩ := hAcc (fun _ ↦ ⟨0, hD⟩)
  rw [hp] at hpMem
  cases hpMem

/-- When `degree = 0`, an `ExplicitRTA` with `pairs = []` can still have a nonempty language,
because `Branch 0` is empty and the Rabin branch condition holds vacuously; hence `0 < degree`
is necessary for the empty-pairs exclusion above. -/
theorem zeroDegree_explicitRTA_empty_pairs_accepts :
    ∃ R : ExplicitRTA, R.degree = 0 ∧ R.pairs = [] ∧ R.toRabin.language.Nonempty := by
  let R : ExplicitRTA :=
    { numStates := 1
      alphaSize := 1
      degree := 0
      init := [0]
      transitions := [(0, 0, [])]
      pairs := [] }
  refine ⟨R, rfl, rfl, fun _ ↦ (0 : Fin 1), fun _ ↦ (0 : Fin 1), ?_, ?_, ?_⟩
  · intro u
    change ((0 : Fin 1).1, (0 : Fin 1).1, List.ofFn (fun i : Fin 0 ↦ ((0 : Fin 1)).1)) ∈
      [(0, 0, [])]
    simp
  · simp [R, ExplicitRTA.toRabin]
  · intro π
    exact Fin.elim0 (π 0)

/-- For `0 < A.degree`, any finite-state Streett tree automaton containing `(Set.univ, ∅)` in
`A.pairs` has empty language, because `FullTree.infOften ρ π` is nonempty on every finite-state
branch. -/
theorem StreettTreeAutomaton.language_eq_empty_of_finite_univ_empty {Q : Type u} {α : Type v}
    [Finite Q] (A : StreettTreeAutomaton Q α) (hD : 0 < A.degree)
    (hp : (Set.univ, (∅ : Set Q)) ∈ A.pairs) : A.language = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false, mem_language_iff, accepts_iff, not_exists, not_and]
  intro ρ _ _ hAcc
  let π : Branch A.degree := fun _ ↦ ⟨0, hD⟩
  have hne : (FullTree.infOften ρ π ∩ Set.univ).Nonempty := by
    simpa [Set.inter_univ] using FullTree.infOften_nonempty_of_finite ρ π
  obtain ⟨q, _, hqEmpty⟩ := hAcc π (Set.univ, ∅) hp hne
  exact hqEmpty

/-- There exists an infinite-state Streett tree automaton over `Q := List (Fin 2)` with
`degree = 2` and `(Set.univ, ∅) ∈ A.pairs` whose language is nonempty yet contains no regular
tree, showing `[Finite Q]` is necessary for regular-tree basis properties of Streett acceptance
and `infOften`-implication conditions. -/
theorem exists_infiniteState_streett_nonempty_no_regular :
    ∃ A : StreettTreeAutomaton (List (Fin 2)) Bool,
      0 < A.degree ∧ (Set.univ, (∅ : Set (List (Fin 2)))) ∈ A.pairs ∧
      A.language.Nonempty ∧ ∀ t ∈ A.language, ¬ FullTree.IsRegular t := by
  obtain ⟨_, t₀, _, ht₀⟩ := FullTree.exists_regular_and_not_regular
  let A : StreettTreeAutomaton (List (Fin 2)) Bool :=
    { degree := 2
      init := {[]}
      transitions := {tr | tr.2.1 = t₀ tr.1 ∧ ∀ i : Fin 2, tr.2.2 i = tr.1 ++ [i]}
      pairs := [(Set.univ, ∅)] }
  have ht₀Acc : t₀ ∈ A.language := by
    refine ⟨fun u ↦ u, fun u ↦ ⟨rfl, fun _ ↦ rfl⟩, rfl, fun π p _ hne ↦ ?_⟩
    obtain ⟨u, huInf, _⟩ := hne
    rw [FullTree.mem_infOften_iff] at huInf
    obtain ⟨n, hn, heq⟩ := huInf (u.length + 1)
    have hlen : n = u.length := by
      have h := congrArg List.length heq
      simpa [Branch.length_prefix] using h
    omega
  refine ⟨A, (by decide : 0 < 2), List.mem_cons_self, ⟨t₀, ht₀Acc⟩, fun t ht hreg ↦ ?_⟩
  obtain ⟨ρ, hRun, hInit, _⟩ := ht
  have hρ : ∀ u : List (Fin 2), ρ u = u := fun u ↦ by
    induction u using List.reverseRecOn with
    | nil => exact hInit
    | append_singleton u i ih =>
      have hstep := (hRun u).2 i
      rw [ih] at hstep
      exact hstep
  have ht_eq : t = t₀ := by
    ext u
    have hlbl := (hRun u).1
    rw [hρ u] at hlbl
    exact hlbl
  exact ht₀ (ht_eq ▸ hreg)

end Computability
