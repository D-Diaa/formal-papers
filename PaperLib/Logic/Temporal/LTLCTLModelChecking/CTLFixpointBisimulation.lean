module

public import PaperLib.Logic.Temporal.CTLStar
public import PaperLib.Logic.Temporal.BuchiTranslation
public import PaperLib.Logic.Modal.Bisimulation
public import PaperLib.Order.FixedPoint.FixedPointCalculus

import PaperLib.Logic.Temporal.Syntax
import PaperLib.Computability.Automata.Buchi
import PaperLib.Logic.Modal.Defs
import Mathlib.Order.FixedPoints
import Mathlib.Order.Hom.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# LTL Büchi Semantics, Emerson–Clarke Fixed Points, Finite CTL Model Checking, and Bisimulation

This module develops the unified model-checking and fixed-point theory of propositional Linear
Temporal Logic (`LTL`) and Computation Tree Logic (`CTL`) over total Kripke transition systems
(`CTL.KripkeStructure`), built directly on canonical PaperLib and Mathlib carriers:

- **Part 1 (Kripke Transition Systems, Derived CTL Operators, and Preimage Transformers)**:
  canonical aliases `KripkeTransitionSystem`, `LTLFormula`, `CTLFormula`, derived temporal
  modalities `ctlEF`, `ctlAF`, `ctlEG`, `ctlAG`, state satisfaction sets `ctlSatSet`, and
  existential/universal preimage transformers `ctlPreExists` and `ctlPreAll`.
- **Part 2 (LTL One-Step Unfolding Laws and Vardi–Wolper Büchi Bridge)**:
  path-level and language-level unfolding identities for `untilOp`, `release`, `always`, and
  `eventually`, plus the Vardi–Wolper Büchi automaton language bridge and state-space bound.
- **Part 3 (Emerson–Clarke Knaster–Tarski Fixed-Point Characterizations)**:
  monotone predicate transformers and exact `PaperLib.Order.lfp`/`PaperLib.Order.gfp` (and
  `OrderHom.lfp`/`gfp`) characterizations of `EU`, `EG`, `AU`, `AG`, `ER`, `AR`, `EF`, and `AF`
  over arbitrary total Kripke structures.
- **Part 4 (Kleene Stabilization and Verified Finite-State Bottom-Up CTL Model Checking)**:
  finite-lattice Kleene stabilization in at most `Fintype.card W` iterations, exact Kleene–Tarski
  agreement, computable bottom-up `Finset W` labeling (`ctlEvalFinset`), computable decidability
  (`ctlDecideSatisfies`), and `ctl_finiteModelChecking_decidableCorrect`.
- **Part 5 (Bisimulation Invariance of LTL and CTL)**:
  infinite path lifting along `SetRel.IsBisimulationBetween`, `ltl_bisimulation_invariant`, and
  `ctl_bisimulation_invariant`.
- **Part 6 (Non-Vacuity, Strict Fixed-Point, Bisimulation, and Branching Separation Witnesses)**:
  concrete finite Kripke witnesses for strict `lfp < gfp`, cross-frame bisimulation, and
  branching CTL/LTL separation.

All results in this module are proved under standard Lean axioms.
-/

public section

universe u w w₁ w₂

namespace Logic.KripkeTemporalTeam

/-! ### Part 1: Kripke Transition Systems, Derived CTL Operators, and Preimage Transformers -/

section CarriersAndPreimages

variable {AP : Type u} {W : Type w}

/-- Canonical total Kripke transition system carrier, aliasing `CTL.KripkeStructure`. -/
abbrev KripkeTransitionSystem (AP : Type u) (W : Type w) := CTL.KripkeStructure AP W

/-- Canonical propositional LTL formula carrier, aliasing `LTL.Formula`. -/
abbrev LTLFormula (AP : Type u) := LTL.Formula AP

/-- Canonical propositional CTL formula carrier, aliasing `CTL.Formula`. -/
abbrev CTLFormula (AP : Type u) := CTL.Formula AP

/-- Predicate asserting that `π : ℕ → W` is an infinite transition path in `M`. -/
abbrev KripkeTransitionSystem.IsPath (M : KripkeTransitionSystem AP W) (π : ℕ → W) : Prop :=
  CTL.KripkeStructure.IsPath M π

/-- Characterization of infinite paths in a Kripke transition system. -/
theorem KripkeTransitionSystem.isPath_iff {M : KripkeTransitionSystem AP W} {π : ℕ → W} :
    KripkeTransitionSystem.IsPath M π ↔ ∀ n : ℕ, (π n, π (n + 1)) ∈ M.rel :=
  CTL.KripkeStructure.isPath_iff

/-- Predicate asserting that `π : ℕ → W` is an infinite transition path in `M` starting at `w`. -/
abbrev KripkeTransitionSystem.IsPathFrom (M : KripkeTransitionSystem AP W) (w : W)
    (π : ℕ → W) : Prop :=
  CTL.KripkeStructure.IsPathFrom M w π

/-- Characterization of infinite paths starting at a world `w`. -/
theorem KripkeTransitionSystem.isPathFrom_iff {M : KripkeTransitionSystem AP W} {w : W}
    {π : ℕ → W} :
    KripkeTransitionSystem.IsPathFrom M w π ↔
      π 0 = w ∧ KripkeTransitionSystem.IsPath M π :=
  CTL.KripkeStructure.isPathFrom_iff

/-- Every world in a total Kripke transition system emits at least one infinite path. -/
theorem KripkeTransitionSystem.exists_pathFrom (M : KripkeTransitionSystem AP W) (w : W) :
    ∃ π, KripkeTransitionSystem.IsPathFrom M w π :=
  CTL.KripkeStructure.exists_pathFrom M w

/-- LTL satisfaction of `φ` along a trace `π` in the Kripke transition system `M`. -/
abbrev ltlSatisfies (M : KripkeTransitionSystem AP W) (π : ℕ → W) (φ : LTLFormula AP) : Prop :=
  LTL.Formula.Satisfies M.val π φ

/-- Characterization of `ltlSatisfies`. -/
@[simp, grind =]
theorem ltlSatisfies_iff (M : KripkeTransitionSystem AP W) (π : ℕ → W) (φ : LTLFormula AP) :
    ltlSatisfies M π φ ↔ LTL.Formula.Satisfies M.val π φ := Iff.rfl

/-- CTL state satisfaction `M, w ⊨ φ`. -/
abbrev ctlSatisfies (M : KripkeTransitionSystem AP W) (w : W) (φ : CTLFormula AP) : Prop :=
  φ.Satisfies M w

/-- Characterization of `ctlSatisfies`. -/
@[simp, grind =]
theorem ctlSatisfies_iff (M : KripkeTransitionSystem AP W) (w : W) (φ : CTLFormula AP) :
    ctlSatisfies M w φ ↔ φ.Satisfies M w := Iff.rfl

/-- Satisfaction set `⟦φ⟧_M = {w ∈ W | M, w ⊨ φ}` of a CTL formula in `M`. -/
def ctlSatSet (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) : Set W :=
  {w | φ.Satisfies M w}

/-- Definitional unfolding of `ctlSatSet`. -/
lemma ctlSatSet_def (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M φ = {w | φ.Satisfies M w} := by rfl

/-- Membership characterization for `ctlSatSet`. -/
@[simp, grind =]
theorem mem_ctlSatSet_iff (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) (w : W) :
    w ∈ ctlSatSet M φ ↔ φ.Satisfies M w := Iff.rfl

/-- Satisfaction set of `⊤`. -/
@[simp, grind =] theorem ctlSatSet_top (M : KripkeTransitionSystem AP W) :
    ctlSatSet M (.top : CTLFormula AP) = Set.univ := by ext w; simp [ctlSatSet]

/-- Satisfaction set of `⊥`. -/
@[simp, grind =] theorem ctlSatSet_bot (M : KripkeTransitionSystem AP W) :
    ctlSatSet M (.bot : CTLFormula AP) = ∅ := by ext w; simp [ctlSatSet]

/-- Satisfaction set of an atomic proposition. -/
@[simp, grind =] theorem ctlSatSet_atom (M : KripkeTransitionSystem AP W) (p : AP) :
    ctlSatSet M (.atom p) = {w | M.val w p} := by ext w; simp [ctlSatSet]

/-- Satisfaction set of negation. -/
@[simp, grind =] theorem ctlSatSet_neg (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M φ.neg = (ctlSatSet M φ)ᶜ := by ext w; simp [ctlSatSet]

/-- Satisfaction set of conjunction. -/
@[simp, grind =] theorem ctlSatSet_and (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.and ψ) = ctlSatSet M φ ∩ ctlSatSet M ψ := by ext w; simp [ctlSatSet]

/-- Satisfaction set of disjunction. -/
@[simp, grind =] theorem ctlSatSet_or (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.or ψ) = ctlSatSet M φ ∪ ctlSatSet M ψ := by ext w; simp [ctlSatSet]

/-- Derived CTL existential eventually operator `EF φ := E[⊤ U φ]`. -/
def ctlEF (φ : CTLFormula AP) : CTLFormula AP := .eu .top φ

/-- Definitional unfolding of `ctlEF`. -/
lemma ctlEF_def (φ : CTLFormula AP) : ctlEF φ = .eu .top φ := by rfl

/-- Semantics of `EF φ`. -/
@[simp, grind =] theorem ctlSatisfies_ef (M : KripkeTransitionSystem AP W) (w : W)
    (φ : CTLFormula AP) :
    (ctlEF φ).Satisfies M w ↔ ∃ π, M.IsPathFrom w π ∧ ∃ i : ℕ, φ.Satisfies M (π i) := by
  simp [ctlEF]

/-- Derived CTL universal eventually operator `AF φ := A[⊤ U φ]`. -/
def ctlAF (φ : CTLFormula AP) : CTLFormula AP := .au .top φ

/-- Definitional unfolding of `ctlAF`. -/
lemma ctlAF_def (φ : CTLFormula AP) : ctlAF φ = .au .top φ := by rfl

/-- Semantics of `AF φ`. -/
@[simp, grind =] theorem ctlSatisfies_af (M : KripkeTransitionSystem AP W) (w : W)
    (φ : CTLFormula AP) :
    (ctlAF φ).Satisfies M w ↔ ∀ π, M.IsPathFrom w π → ∃ i : ℕ, φ.Satisfies M (π i) := by
  simp [ctlAF]

/-- Derived CTL existential globally operator `EG φ := E[⊥ R φ]`. -/
def ctlEG (φ : CTLFormula AP) : CTLFormula AP := .er .bot φ

/-- Definitional unfolding of `ctlEG`. -/
lemma ctlEG_def (φ : CTLFormula AP) : ctlEG φ = .er .bot φ := by rfl

/-- Semantics of `EG φ`. -/
@[simp, grind =] theorem ctlSatisfies_eg (M : KripkeTransitionSystem AP W) (w : W)
    (φ : CTLFormula AP) :
    (ctlEG φ).Satisfies M w ↔ ∃ π, M.IsPathFrom w π ∧ ∀ i : ℕ, φ.Satisfies M (π i) := by
  simp [ctlEG]

/-- Derived CTL universal globally operator `AG φ := A[⊥ R φ]`. -/
def ctlAG (φ : CTLFormula AP) : CTLFormula AP := .ar .bot φ

/-- Definitional unfolding of `ctlAG`. -/
lemma ctlAG_def (φ : CTLFormula AP) : ctlAG φ = .ar .bot φ := by rfl

/-- Semantics of `AG φ`. -/
@[simp, grind =] theorem ctlSatisfies_ag (M : KripkeTransitionSystem AP W) (w : W)
    (φ : CTLFormula AP) :
    (ctlAG φ).Satisfies M w ↔ ∀ π, M.IsPathFrom w π → ∀ i : ℕ, φ.Satisfies M (π i) := by
  simp [ctlAG]

/-- Existential preimage transformer `Pre_∃(Z) = {w | ∃ v, (w, v) ∈ R ∧ v ∈ Z}`. -/
def ctlPreExists (M : KripkeTransitionSystem AP W) (Z : Set W) : Set W :=
  {w | ∃ v, (w, v) ∈ M.rel ∧ v ∈ Z}

/-- Definitional unfolding of `ctlPreExists`. -/
lemma ctlPreExists_def (M : KripkeTransitionSystem AP W) (Z : Set W) :
    ctlPreExists M Z = {w | ∃ v, (w, v) ∈ M.rel ∧ v ∈ Z} := by rfl

/-- Membership characterization for `ctlPreExists`. -/
@[simp, grind =] theorem mem_ctlPreExists_iff (M : KripkeTransitionSystem AP W) (Z : Set W)
    (w : W) : w ∈ ctlPreExists M Z ↔ ∃ v, (w, v) ∈ M.rel ∧ v ∈ Z := Iff.rfl

/-- Alias for `ctlPreExists` in dot notation on `KripkeTransitionSystem`. -/
abbrev KripkeTransitionSystem.preExists (M : KripkeTransitionSystem AP W) (Z : Set W) : Set W :=
  ctlPreExists M Z

/-- Universal preimage transformer `Pre_∀(Z) = {w | ∀ v, (w, v) ∈ R → v ∈ Z}`. -/
def ctlPreAll (M : KripkeTransitionSystem AP W) (Z : Set W) : Set W :=
  {w | ∀ v, (w, v) ∈ M.rel → v ∈ Z}

/-- Definitional unfolding of `ctlPreAll`. -/
lemma ctlPreAll_def (M : KripkeTransitionSystem AP W) (Z : Set W) :
    ctlPreAll M Z = {w | ∀ v, (w, v) ∈ M.rel → v ∈ Z} := by rfl

/-- Membership characterization for `ctlPreAll`. -/
@[simp, grind =] theorem mem_ctlPreAll_iff (M : KripkeTransitionSystem AP W) (Z : Set W) (w : W) :
    w ∈ ctlPreAll M Z ↔ ∀ v, (w, v) ∈ M.rel → v ∈ Z := Iff.rfl

/-- Alias for `ctlPreAll` in dot notation on `KripkeTransitionSystem`. -/
abbrev KripkeTransitionSystem.preAll (M : KripkeTransitionSystem AP W) (Z : Set W) : Set W :=
  ctlPreAll M Z

/-- Monotonicity of `ctlPreExists`. -/
theorem monotone_ctlPreExists (M : KripkeTransitionSystem AP W) : Monotone (ctlPreExists M) :=
  fun _ _ hXY _ ⟨v, hrel, hv⟩ ↦ ⟨v, hrel, hXY hv⟩

/-- Monotonicity of `ctlPreAll`. -/
theorem monotone_ctlPreAll (M : KripkeTransitionSystem AP W) : Monotone (ctlPreAll M) :=
  fun _ _ hXY _ hw v hrel ↦ hXY (hw v hrel)

/-- `ctlPreExists` distributes over binary unions. -/
theorem ctlPreExists_union (M : KripkeTransitionSystem AP W) (X Y : Set W) :
    ctlPreExists M (X ∪ Y) = ctlPreExists M X ∪ ctlPreExists M Y := by
  ext w; simp only [mem_ctlPreExists_iff, Set.mem_union]
  exact ⟨fun ⟨v, r, h⟩ ↦ h.elim (fun x ↦ Or.inl ⟨v, r, x⟩) (fun y ↦ Or.inr ⟨v, r, y⟩),
    fun h ↦ h.elim (fun ⟨v, r, x⟩ ↦ ⟨v, r, Or.inl x⟩) (fun ⟨v, r, y⟩ ↦ ⟨v, r, Or.inr y⟩)⟩

/-- `ctlPreAll` distributes over binary intersections. -/
theorem ctlPreAll_inter (M : KripkeTransitionSystem AP W) (X Y : Set W) :
    ctlPreAll M (X ∩ Y) = ctlPreAll M X ∩ ctlPreAll M Y := by
  ext w; simp only [mem_ctlPreAll_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
    fun ⟨hX, hY⟩ v hv ↦ ⟨hX v hv, hY v hv⟩⟩

/-- De Morgan duality between `ctlPreAll` and `ctlPreExists`. -/
theorem ctlPreAll_eq_compl_ctlPreExists_compl (M : KripkeTransitionSystem AP W) (Z : Set W) :
    ctlPreAll M Z = (ctlPreExists M Zᶜ)ᶜ := by
  ext w; simp only [mem_ctlPreAll_iff, Set.mem_compl_iff, mem_ctlPreExists_iff]; push Not; rfl

/-- Dual De Morgan identity expressing `ctlPreExists` via `ctlPreAll`. -/
theorem ctlPreExists_eq_compl_ctlPreAll_compl (M : KripkeTransitionSystem AP W) (Z : Set W) :
    ctlPreExists M Z = (ctlPreAll M Zᶜ)ᶜ := by
  ext w; simp only [mem_ctlPreExists_iff, Set.mem_compl_iff, mem_ctlPreAll_iff]; push Not; rfl

/-- Seriality inclusion: every world in `Pre_∀(Z)` also lies in `Pre_∃(Z)`. -/
theorem ctlPreAll_subset_ctlPreExists (M : KripkeTransitionSystem AP W) (Z : Set W) :
    ctlPreAll M Z ⊆ ctlPreExists M Z :=
  fun w hw ↦ let ⟨v, hv⟩ := M.total w; ⟨v, hv, hw v hv⟩

/-- Seriality implies `Pre_∃(Set.univ) = Set.univ`. -/
@[simp, grind =] theorem ctlPreExists_univ (M : KripkeTransitionSystem AP W) :
    ctlPreExists M Set.univ = Set.univ := by
  ext w; simp only [mem_ctlPreExists_iff, Set.mem_univ, and_true, iff_true]; exact M.total w

/-- Seriality implies `Pre_∀(∅) = ∅`. -/
@[simp, grind =] theorem ctlPreAll_empty (M : KripkeTransitionSystem AP W) :
    ctlPreAll M ∅ = ∅ := by
  rw [ctlPreAll_eq_compl_ctlPreExists_compl, Set.compl_empty, ctlPreExists_univ, Set.compl_univ]

/-- Satisfaction set of `EX φ` equals `ctlPreExists M (ctlSatSet M φ)`. -/
@[simp, grind =] theorem ctlSatSet_ex (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M φ.ex = ctlPreExists M (ctlSatSet M φ) := by ext w; simp [ctlSatSet, ctlPreExists]

/-- Satisfaction set of `AX φ` equals `ctlPreAll M (ctlSatSet M φ)`. -/
@[simp, grind =] theorem ctlSatSet_ax (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M φ.ax = ctlPreAll M (ctlSatSet M φ) := by ext w; simp [ctlSatSet, ctlPreAll]

end CarriersAndPreimages

/-! ### Part 2: LTL One-Step Unfolding Laws and Vardi–Wolper Büchi Bridge -/

section LTLUnfoldingAndBuchi

variable {AP : Type u} {W : Type w}

/-- Path-level one-step unfolding equivalence for LTL `untilOp`. -/
theorem ltl_until_unfolding_iff (val : W → AP → Prop) (u : ℕ → W) (φ ψ : LTLFormula AP) :
    LTL.Formula.Satisfies val u (φ.untilOp ψ) ↔ LTL.Formula.Satisfies val u ψ ∨
      (LTL.Formula.Satisfies val u φ ∧ LTL.Formula.Satisfies val u (φ.untilOp ψ).next) :=
  LTL.Formula.satisfies_untilOp_iff_or_next val u φ ψ

/-- Path-level one-step unfolding equivalence for LTL `release`. -/
theorem ltl_release_unfolding_iff (val : W → AP → Prop) (u : ℕ → W) (φ ψ : LTLFormula AP) :
    LTL.Formula.Satisfies val u (φ.release ψ) ↔ LTL.Formula.Satisfies val u ψ ∧
      (LTL.Formula.Satisfies val u φ ∨ LTL.Formula.Satisfies val u (φ.release ψ).next) := by
  rw [LTL.Formula.release_def, LTL.Formula.satisfies_neg, LTL.Formula.satisfies_untilOp_iff_or_next]
  simp only [LTL.Formula.satisfies_neg, LTL.Formula.satisfies_next, not_or, not_and, not_not]; tauto

/-- Path-level one-step unfolding equivalence for LTL `always`. -/
theorem ltl_always_unfolding_iff (val : W → AP → Prop) (u : ℕ → W) (φ : LTLFormula AP) :
    LTL.Formula.Satisfies val u φ.always ↔
      LTL.Formula.Satisfies val u φ ∧ LTL.Formula.Satisfies val u φ.always.next :=
  LTL.Formula.satisfies_always_iff_and_next val u φ

/-- Path-level one-step unfolding equivalence for LTL `eventually`. -/
theorem ltl_eventually_unfolding_iff (val : W → AP → Prop) (u : ℕ → W) (φ : LTLFormula AP) :
    LTL.Formula.Satisfies val u φ.eventually ↔
      LTL.Formula.Satisfies val u φ ∨ LTL.Formula.Satisfies val u φ.eventually.next :=
  LTL.Formula.satisfies_eventually_iff_or_next val u φ

/-- Language-level one-step unfolding identity for LTL `untilOp`. -/
theorem ltl_until_unfolding_eq (val : W → AP → Prop) (φ ψ : LTLFormula AP) :
    LTL.Formula.language val (φ.untilOp ψ) = LTL.Formula.language val ψ ∪
      (LTL.Formula.language val φ ∩ LTL.Formula.language val (φ.untilOp ψ).next) :=
  Set.ext fun u ↦ ltl_until_unfolding_iff val u φ ψ

/-- Language-level one-step unfolding identity for LTL `release`. -/
theorem ltl_release_unfolding_eq (val : W → AP → Prop) (φ ψ : LTLFormula AP) :
    LTL.Formula.language val (φ.release ψ) = LTL.Formula.language val ψ ∩
      (LTL.Formula.language val φ ∪ LTL.Formula.language val (φ.release ψ).next) :=
  Set.ext fun u ↦ ltl_release_unfolding_iff val u φ ψ

/-- Language-level one-step unfolding identity for LTL `always`. -/
theorem ltl_always_unfolding_eq (val : W → AP → Prop) (φ : LTLFormula AP) :
    LTL.Formula.language val φ.always =
      LTL.Formula.language val φ ∩ LTL.Formula.language val φ.always.next :=
  Set.ext fun u ↦ ltl_always_unfolding_iff val u φ

/-- Language-level one-step unfolding identity for LTL `eventually`. -/
theorem ltl_eventually_unfolding_eq (val : W → AP → Prop) (φ : LTLFormula AP) :
    LTL.Formula.language val φ.eventually =
      LTL.Formula.language val φ ∪ LTL.Formula.language val φ.eventually.next :=
  Set.ext fun u ↦ ltl_eventually_unfolding_iff val u φ

/-- Vardi–Wolper Büchi automaton language equivalence for a Kripke transition system. -/
theorem ltl_buchiAutomaton_language_eq [DecidableEq AP] (M : KripkeTransitionSystem AP W)
    (φ : LTLFormula AP) : (φ.toNBA M.val).language = LTL.Formula.language M.val φ :=
  LTL.Formula.language_toNBA M.val φ

/-- Trace acceptance equivalence between `φ.toNBA M.val` and `ltlSatisfies M`. -/
theorem ltl_buchiAutomaton_accepts_iff [DecidableEq AP] (M : KripkeTransitionSystem AP W)
    (φ : LTLFormula AP) (π : ℕ → W) : (φ.toNBA M.val).Accepts π ↔ ltlSatisfies M π φ := by
  have h := congrFun (congrArg Membership.mem (ltl_buchiAutomaton_language_eq M φ)) π
  simpa [NBA.mem_language_iff, LTL.Formula.mem_language_iff, ltlSatisfies_iff] using h

/-- Existential path satisfaction of LTL on `M` equals existence of an accepting Büchi run. -/
theorem ltl_buchiAutomaton_path_accepts_iff [DecidableEq AP] (M : KripkeTransitionSystem AP W)
    (w : W) (φ : LTLFormula AP) :
    (∃ π, M.IsPathFrom w π ∧ ltlSatisfies M π φ) ↔
      ∃ π, M.IsPathFrom w π ∧ (φ.toNBA M.val).Accepts π :=
  ⟨fun ⟨π, hπ, h⟩ ↦ ⟨π, hπ, (ltl_buchiAutomaton_accepts_iff M φ π).mpr h⟩,
   fun ⟨π, hπ, h⟩ ↦ ⟨π, hπ, (ltl_buchiAutomaton_accepts_iff M φ π).mp h⟩⟩

/-- Explicit exponential cardinality bound on the Vardi–Wolper Büchi automaton state space. -/
theorem ltl_buchiAutomaton_card_le [DecidableEq AP] (φ : LTLFormula AP) :
    Fintype.card (LTL.Formula.TableauState φ) ≤ 2 ^ (2 * φ.size) * (2 * φ.size + 1) :=
  LTL.Formula.card_tableauState_le φ

end LTLUnfoldingAndBuchi

/-! ### Part 3: Emerson–Clarke Knaster–Tarski Fixed-Point Characterizations -/

section EmersonClarkeFixedPoints

variable {AP : Type u} {W : Type w}

/-- Monotone step operator for `E[A U B]`: `Z ↦ B ∪ (A ∩ Pre_∃(Z))`. -/
def ctlStepEU (M : KripkeTransitionSystem AP W) (A B : Set W) : Set W →o Set W :=
  ⟨fun Z ↦ B ∪ (A ∩ ctlPreExists M Z), fun _ _ h ↦
    Set.union_subset_union_right B (Set.inter_subset_inter_right A (monotone_ctlPreExists M h))⟩

/-- Evaluation rule for `ctlStepEU`. -/
@[simp, grind =] theorem ctlStepEU_apply (M : KripkeTransitionSystem AP W) (A B Z : Set W) :
    ctlStepEU M A B Z = B ∪ (A ∩ ctlPreExists M Z) := by rfl

/-- Monotone step operator for `EG A`: `Z ↦ A ∩ Pre_∃(Z)`. -/
def ctlStepEG (M : KripkeTransitionSystem AP W) (A : Set W) : Set W →o Set W :=
  ⟨fun Z ↦ A ∩ ctlPreExists M Z, fun _ _ h ↦
    Set.inter_subset_inter_right A (monotone_ctlPreExists M h)⟩

/-- Evaluation rule for `ctlStepEG`. -/
@[simp, grind =] theorem ctlStepEG_apply (M : KripkeTransitionSystem AP W) (A Z : Set W) :
    ctlStepEG M A Z = A ∩ ctlPreExists M Z := by rfl

/-- Monotone step operator for `A[A U B]`: `Z ↦ B ∪ (A ∩ Pre_∀(Z))`. -/
def ctlStepAU (M : KripkeTransitionSystem AP W) (A B : Set W) : Set W →o Set W :=
  ⟨fun Z ↦ B ∪ (A ∩ ctlPreAll M Z), fun _ _ h ↦
    Set.union_subset_union_right B (Set.inter_subset_inter_right A (monotone_ctlPreAll M h))⟩

/-- Evaluation rule for `ctlStepAU`. -/
@[simp, grind =] theorem ctlStepAU_apply (M : KripkeTransitionSystem AP W) (A B Z : Set W) :
    ctlStepAU M A B Z = B ∪ (A ∩ ctlPreAll M Z) := by rfl

/-- Monotone step operator for `AG A`: `Z ↦ A ∩ Pre_∀(Z)`. -/
def ctlStepAG (M : KripkeTransitionSystem AP W) (A : Set W) : Set W →o Set W :=
  ⟨fun Z ↦ A ∩ ctlPreAll M Z, fun _ _ h ↦
    Set.inter_subset_inter_right A (monotone_ctlPreAll M h)⟩

/-- Evaluation rule for `ctlStepAG`. -/
@[simp, grind =] theorem ctlStepAG_apply (M : KripkeTransitionSystem AP W) (A Z : Set W) :
    ctlStepAG M A Z = A ∩ ctlPreAll M Z := by rfl

/-- Monotone step operator for `E[A R B]`: `Z ↦ B ∩ (A ∪ Pre_∃(Z))`. -/
def ctlStepER (M : KripkeTransitionSystem AP W) (A B : Set W) : Set W →o Set W :=
  ⟨fun Z ↦ B ∩ (A ∪ ctlPreExists M Z), fun _ _ h ↦
    Set.inter_subset_inter_right B (Set.union_subset_union_right A (monotone_ctlPreExists M h))⟩

/-- Evaluation rule for `ctlStepER`. -/
@[simp, grind =] theorem ctlStepER_apply (M : KripkeTransitionSystem AP W) (A B Z : Set W) :
    ctlStepER M A B Z = B ∩ (A ∪ ctlPreExists M Z) := by rfl

/-- Monotone step operator for `A[A R B]`: `Z ↦ B ∩ (A ∪ Pre_∀(Z))`. -/
def ctlStepAR (M : KripkeTransitionSystem AP W) (A B : Set W) : Set W →o Set W :=
  ⟨fun Z ↦ B ∩ (A ∪ ctlPreAll M Z), fun _ _ h ↦
    Set.inter_subset_inter_right B (Set.union_subset_union_right A (monotone_ctlPreAll M h))⟩

/-- Evaluation rule for `ctlStepAR`. -/
@[simp, grind =] theorem ctlStepAR_apply (M : KripkeTransitionSystem AP W) (A B Z : Set W) :
    ctlStepAR M A B Z = B ∩ (A ∪ ctlPreAll M Z) := by rfl

private lemma isPathFrom_rec (M : KripkeTransitionSystem AP W) (w : W) (f : W → W)
    (hf : ∀ u, (u, f u) ∈ M.rel) : M.IsPathFrom w (Nat.rec w (fun _ cur ↦ f cur)) :=
  CTL.KripkeStructure.isPathFrom_iff.mpr ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr fun _ ↦ hf _⟩

private lemma mem_of_eu_prefixed (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP)
    {Z : Set W} (hZ : ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreExists M Z) ⊆ Z) :
    ∀ (i : ℕ) (w : W) (π : ℕ → W), M.IsPathFrom w π →
      ψ.Satisfies M (π i) → (∀ j < i, φ.Satisfies M (π j)) → w ∈ Z := by
  intro i
  induction i with
  | zero =>
    intro w π hπ hψ _
    rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, _⟩
    exact hZ (Or.inl (by simpa [h0] using hψ))
  | succ k ih =>
    intro w π hπ hψ hφ
    rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
    have hwφ : w ∈ ctlSatSet M φ := by simpa [h0] using hφ 0 (Nat.zero_lt_succ k)
    have hstep : (w, π 1) ∈ M.rel := by
      have := CTL.KripkeStructure.isPath_iff.mp hpath 0; rwa [h0] at this
    have hmem1 : π 1 ∈ Z := ih (π 1) (LTL.suffix π 1) (M.isPathFrom_suffix hpath 1)
      (by simpa [LTL.suffix_apply, Nat.add_comm] using hψ)
      (fun j hj ↦ by simpa [LTL.suffix_apply, Nat.add_comm] using hφ (j + 1) (Nat.succ_lt_succ hj))
    exact hZ (Or.inr ⟨hwφ, π 1, hstep, hmem1⟩)

/-- Knaster–Tarski least fixed-point characterization of `E[φ U ψ]`. -/
theorem ctlEU_eq_leastFixedPoint (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.eu ψ) =
      PaperLib.Order.lfp (fun Z ↦ ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreExists M Z)) := by
  apply le_antisymm
  · refine PaperLib.Order.le_lfp (fun Z hZ w hw ↦ ?_)
    rcases (CTL.Formula.satisfies_eu M w φ ψ).mp hw with ⟨π, hπ, i, hψ, hφ⟩
    exact mem_of_eu_prefixed M φ ψ hZ i w π hπ hψ hφ
  · refine PaperLib.Order.lfp_le (fun w hw ↦ ?_)
    rw [mem_ctlSatSet_iff, CTL.Formula.satisfies_eu]
    rcases hw with hψ | ⟨hφ, v, hrel, hv⟩
    · obtain ⟨π, hπ⟩ := M.exists_pathFrom w
      rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, _⟩
      exact ⟨π, hπ, 0, by rwa [h0], fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
    · rcases (CTL.Formula.satisfies_eu M v φ ψ).mp hv with ⟨π, hπ, i, hψi, hφj⟩
      rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
      refine ⟨LTL.concat [w] π, M.isPathFrom_concat_cons (by rwa [h0]) hpath, i + 1,
        by simpa [LTL.concat_cons_succ, LTL.concat_nil] using hψi, fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa [LTL.concat_cons_zero] using hφ
      | succ m =>
        simpa [LTL.concat_cons_succ, LTL.concat_nil] using hφj m (Nat.lt_of_succ_lt_succ hj)

/-- Knaster–Tarski least fixed-point characterization of `E[φ U ψ]` via `OrderHom.lfp`. -/
theorem ctlEU_eq_orderHom_lfp (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.eu ψ) = (ctlStepEU M (ctlSatSet M φ) (ctlSatSet M ψ)).lfp := by
  rw [ctlEU_eq_leastFixedPoint]
  exact PaperLib.Order.lfp_eq_orderHom_lfp (ctlStepEU M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone

/-- One-step fixed-point unfolding equation for `E[φ U ψ]`. -/
theorem ctlEU_unfolding_eq (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.eu ψ) =
      ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreExists M (ctlSatSet M (φ.eu ψ))) := by
  rw [ctlEU_eq_leastFixedPoint]
  exact (PaperLib.Order.apply_lfp (ctlStepEU M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone).symm

/-- Knaster–Tarski least fixed-point characterization of `EF φ`. -/
theorem ctlEF_eq_leastFixedPoint (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlEF φ) = PaperLib.Order.lfp (fun Z ↦ ctlSatSet M φ ∪ ctlPreExists M Z) := by
  rw [ctlEF_def, ctlEU_eq_leastFixedPoint, ctlSatSet_top]; simp only [Set.univ_inter]

/-- Knaster–Tarski greatest fixed-point characterization of `E[φ R ψ]`. -/
theorem ctlER_eq_greatestFixedPoint (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.er ψ) =
      PaperLib.Order.gfp (fun Z ↦ ctlSatSet M ψ ∩ (ctlSatSet M φ ∪ ctlPreExists M Z)) := by
  apply le_antisymm
  · refine PaperLib.Order.le_gfp (fun w hw ↦ ?_)
    rcases (CTL.Formula.satisfies_er M w φ ψ).mp hw with ⟨π, hπ, hall | ⟨i, hφi, hψj⟩⟩
    · rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
      refine ⟨by simpa [h0] using hall 0, Or.inr ⟨π 1,
        by simpa [h0] using CTL.KripkeStructure.isPath_iff.mp hpath 0,
        (CTL.Formula.satisfies_er M (π 1) φ ψ).mpr ⟨LTL.suffix π 1, M.isPathFrom_suffix hpath 1,
          Or.inl fun k ↦ by simpa [LTL.suffix_apply] using hall (k + 1)⟩⟩⟩
    · rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
      refine ⟨by simpa [h0] using hψj 0 (Nat.zero_le i), ?_⟩
      cases i with
      | zero => exact Or.inl (by simpa [h0] using hφi)
      | succ k =>
        refine Or.inr ⟨π 1, by simpa [h0] using CTL.KripkeStructure.isPath_iff.mp hpath 0,
          (CTL.Formula.satisfies_er M (π 1) φ ψ).mpr ⟨LTL.suffix π 1, M.isPathFrom_suffix hpath 1,
            Or.inr ⟨k, by simpa [LTL.suffix_apply, Nat.add_comm] using hφi, fun j hj ↦ ?_⟩⟩⟩
        simpa [LTL.suffix_apply, Nat.add_comm] using hψj (j + 1) (Nat.succ_le_succ hj)
  · refine PaperLib.Order.gfp_le (fun Z hZ w hw ↦ ?_)
    classical
    rw [mem_ctlSatSet_iff, CTL.Formula.satisfies_er]
    let nextState : W → W := fun u ↦
      if h : u ∈ Z ∧ ¬ φ.Satisfies M u then Classical.choose ((hZ h.1).2.resolve_left h.2)
      else Classical.choose (M.total u)
    have hnext_rel : ∀ u, (u, nextState u) ∈ M.rel := fun u ↦ by
      dsimp only [nextState]; split_ifs with h
      · exact (Classical.choose_spec ((hZ h.1).2.resolve_left h.2)).1
      · exact Classical.choose_spec (M.total u)
    have hnext_mem : ∀ u, u ∈ Z → ¬ φ.Satisfies M u → nextState u ∈ Z := fun u hu hnφ ↦ by
      dsimp only [nextState]; split_ifs with h
      · exact (Classical.choose_spec ((hZ h.1).2.resolve_left h.2)).2
      · exact False.elim (h ⟨hu, hnφ⟩)
    let π : ℕ → W := Nat.rec w (fun _ cur ↦ nextState cur)
    refine ⟨π, isPathFrom_rec M w nextState hnext_rel, ?_⟩
    by_cases hall : ∀ i : ℕ, π i ∈ Z ∧ ¬ φ.Satisfies M (π i)
    · exact Or.inl (fun i ↦ (hZ (hall i).1).1)
    · right
      have hex : ∃ i : ℕ, ¬ (π i ∈ Z ∧ ¬ φ.Satisfies M (π i)) := not_forall.mp hall
      let m := Nat.find hex
      have hm : ¬ (π m ∈ Z ∧ ¬ φ.Satisfies M (π m)) := Nat.find_spec hex
      have hlt : ∀ j < m, π j ∈ Z ∧ ¬ φ.Satisfies M (π j) := fun j hj ↦
        by_contra fun hnj ↦ Nat.find_min hex hj hnj
      have hmZ : π m ∈ Z := by
        cases hm_eq : m with
        | zero => simpa [π] using hw
        | succ k => exact hnext_mem (π k) (hlt k (by omega)).1 (hlt k (by omega)).2
      refine ⟨m, by_contra fun hnφ ↦ hm ⟨hmZ, hnφ⟩, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le hj with hjlt | rfl
      · exact (hZ (hlt j hjlt).1).1
      · exact (hZ hmZ).1

/-- Knaster–Tarski greatest fixed-point characterization of `EG φ`. -/
theorem ctlEG_eq_greatestFixedPoint (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlEG φ) = PaperLib.Order.gfp (fun Z ↦ ctlSatSet M φ ∩ ctlPreExists M Z) := by
  rw [ctlEG_def, ctlER_eq_greatestFixedPoint, ctlSatSet_bot]; simp only [Set.empty_union]

/-- Knaster–Tarski greatest fixed-point characterization of `EG φ` via `OrderHom.gfp`. -/
theorem ctlEG_eq_orderHom_gfp (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlEG φ) = (ctlStepEG M (ctlSatSet M φ)).gfp := by
  rw [ctlEG_eq_greatestFixedPoint]
  exact PaperLib.Order.gfp_eq_orderHom_gfp (ctlStepEG M (ctlSatSet M φ)).monotone

/-- One-step fixed-point unfolding equation for `EG φ`. -/
theorem ctlEG_unfolding_eq (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlEG φ) = ctlSatSet M φ ∩ ctlPreExists M (ctlSatSet M (ctlEG φ)) := by
  rw [ctlEG_eq_greatestFixedPoint]
  exact (PaperLib.Order.apply_gfp (ctlStepEG M (ctlSatSet M φ)).monotone).symm

/-- Knaster–Tarski least fixed-point characterization of `A[φ U ψ]`. -/
theorem ctlAU_eq_leastFixedPoint (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.au ψ) =
      PaperLib.Order.lfp (fun Z ↦ ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreAll M Z)) := by
  apply le_antisymm
  · refine PaperLib.Order.le_lfp (fun Z hZ w hw ↦ ?_)
    classical
    by_contra hwZ
    have hex_bad : ∀ u, u ∉ Z → φ.Satisfies M u → ∃ v, (u, v) ∈ M.rel ∧ v ∉ Z := fun u huZ huφ ↦ by
      by_contra hall; push Not at hall; exact huZ (hZ (Or.inr ⟨huφ, hall⟩))
    let nextState : W → W := fun u ↦
      if h : u ∉ Z ∧ φ.Satisfies M u then Classical.choose (hex_bad u h.1 h.2)
      else Classical.choose (M.total u)
    have hnext_rel : ∀ u, (u, nextState u) ∈ M.rel := fun u ↦ by
      dsimp only [nextState]; split_ifs with h
      · exact (Classical.choose_spec (hex_bad u h.1 h.2)).1
      · exact Classical.choose_spec (M.total u)
    have hnext_not_mem : ∀ u, u ∉ Z → φ.Satisfies M u → nextState u ∉ Z := fun u huZ huφ ↦ by
      dsimp only [nextState]; split_ifs with h
      · exact (Classical.choose_spec (hex_bad u h.1 h.2)).2
      · exact False.elim (h ⟨huZ, huφ⟩)
    let π : ℕ → W := Nat.rec w (fun _ cur ↦ nextState cur)
    obtain ⟨i, hψi, hφj⟩ :=
      (CTL.Formula.satisfies_au M w φ ψ).mp hw π (isPathFrom_rec M w nextState hnext_rel)
    have hnotZ : ∀ k ≤ i, π k ∉ Z := by
      intro k
      induction k with
      | zero => intro _; simpa [π] using hwZ
      | succ m ih =>
        intro hm; exact hnext_not_mem (π m) (ih (le_of_lt (Nat.lt_of_succ_le hm)))
          (hφj m (Nat.lt_of_succ_le hm))
    exact hnotZ i (le_refl i) (hZ (Or.inl hψi))
  · refine PaperLib.Order.lfp_le (fun w hw ↦ ?_)
    rw [mem_ctlSatSet_iff, CTL.Formula.satisfies_au]
    intro π hπ
    rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
    rcases hw with hψ | ⟨hφ, hall⟩
    · exact ⟨0, by rwa [h0], fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
    · have hrel : (w, π 1) ∈ M.rel := by
        have := CTL.KripkeStructure.isPath_iff.mp hpath 0; rwa [h0] at this
      obtain ⟨k, hψk, hφk⟩ := (CTL.Formula.satisfies_au M (π 1) φ ψ).mp (hall (π 1) hrel)
        (LTL.suffix π 1) (M.isPathFrom_suffix hpath 1)
      refine ⟨k + 1, by simpa [LTL.suffix_apply, Nat.add_comm] using hψk, fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa [h0] using hφ
      | succ m =>
        simpa [LTL.suffix_apply, Nat.add_comm] using hφk m (Nat.lt_of_succ_lt_succ hj)

/-- Knaster–Tarski least fixed-point characterization of `A[φ U ψ]` via `OrderHom.lfp`. -/
theorem ctlAU_eq_orderHom_lfp (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.au ψ) = (ctlStepAU M (ctlSatSet M φ) (ctlSatSet M ψ)).lfp := by
  rw [ctlAU_eq_leastFixedPoint]
  exact PaperLib.Order.lfp_eq_orderHom_lfp (ctlStepAU M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone

/-- One-step fixed-point unfolding equation for `A[φ U ψ]`. -/
theorem ctlAU_unfolding_eq (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.au ψ) =
      ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreAll M (ctlSatSet M (φ.au ψ))) := by
  rw [ctlAU_eq_leastFixedPoint]
  exact (PaperLib.Order.apply_lfp (ctlStepAU M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone).symm

/-- Knaster–Tarski least fixed-point characterization of `AF φ`. -/
theorem ctlAF_eq_leastFixedPoint (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlAF φ) = PaperLib.Order.lfp (fun Z ↦ ctlSatSet M φ ∪ ctlPreAll M Z) := by
  rw [ctlAF_def, ctlAU_eq_leastFixedPoint, ctlSatSet_top]
  simp only [Set.univ_inter]

/-- Knaster–Tarski greatest fixed-point characterization of `A[φ R ψ]`. -/
theorem ctlAR_eq_greatestFixedPoint (M : KripkeTransitionSystem AP W) (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.ar ψ) =
      PaperLib.Order.gfp (fun Z ↦ ctlSatSet M ψ ∩ (ctlSatSet M φ ∪ ctlPreAll M Z)) := by
  apply le_antisymm
  · refine PaperLib.Order.le_gfp (fun w hw ↦ ?_)
    rw [mem_ctlSatSet_iff, CTL.Formula.satisfies_ar] at hw
    have hwψ : ψ.Satisfies M w := by
      obtain ⟨π, hπ⟩ := M.exists_pathFrom w
      rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, _⟩
      rcases hw π hπ with hall | ⟨i, _, hψj⟩
      · simpa [h0] using hall 0
      · simpa [h0] using hψj 0 (Nat.zero_le i)
    refine ⟨hwψ, ?_⟩
    by_cases hwφ : φ.Satisfies M w
    · exact Or.inl hwφ
    · right
      intro v hrel
      rw [mem_ctlSatSet_iff, CTL.Formula.satisfies_ar]
      intro π hπ
      rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
      rcases hw (LTL.concat [w] π) (M.isPathFrom_concat_cons (by rwa [h0]) hpath) with
        hall | ⟨i, hφi, hψj⟩
      · exact Or.inl (fun k ↦ by simpa [LTL.concat_cons_succ, LTL.concat_nil] using hall (k + 1))
      · cases i with
        | zero =>
          simp only [LTL.concat_cons_zero] at hφi
          exact False.elim (hwφ hφi)
        | succ k =>
          refine Or.inr ⟨k, by simpa [LTL.concat_cons_succ, LTL.concat_nil] using hφi,
            fun j hj ↦ ?_⟩
          simpa [LTL.concat_cons_succ, LTL.concat_nil] using hψj (j + 1) (Nat.succ_le_succ hj)
  · refine PaperLib.Order.gfp_le (fun Z hZ w hw ↦ ?_)
    classical
    rw [mem_ctlSatSet_iff, CTL.Formula.satisfies_ar]
    intro π hπ
    rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
    by_cases hall : ∀ i : ℕ, π i ∈ Z
    · exact Or.inl (fun i ↦ (hZ (hall i)).1)
    · right
      have hex : ∃ i : ℕ, π i ∉ Z := not_forall.mp hall
      let m := Nat.find hex
      have hm : π m ∉ Z := Nat.find_spec hex
      have hlt : ∀ j < m, π j ∈ Z := fun j hj ↦ by_contra fun hnj ↦ Nat.find_min hex hj hnj
      have hm_ne : m ≠ 0 := fun hm0 ↦ hm (by simpa [hm0, h0] using hw)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hkφ : φ.Satisfies M (π k) := by
        rcases (hZ (hlt k (by omega))).2 with hφ | hall_k
        · exact hφ
        · have hrel : (π k, π (k + 1)) ∈ M.rel := CTL.KripkeStructure.isPath_iff.mp hpath k
          exact False.elim (hm (by simpa [hk] using hall_k (π (k + 1)) hrel))
      exact ⟨k, hkφ, fun j hj ↦ (hZ (hlt j (by omega))).1⟩

/-- Knaster–Tarski greatest fixed-point characterization of `AG φ`. -/
theorem ctlAG_eq_greatestFixedPoint (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlAG φ) = PaperLib.Order.gfp (fun Z ↦ ctlSatSet M φ ∩ ctlPreAll M Z) := by
  rw [ctlAG_def, ctlAR_eq_greatestFixedPoint, ctlSatSet_bot]
  simp only [Set.empty_union]

/-- Knaster–Tarski greatest fixed-point characterization of `AG φ` via `OrderHom.gfp`. -/
theorem ctlAG_eq_orderHom_gfp (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlAG φ) = (ctlStepAG M (ctlSatSet M φ)).gfp := by
  rw [ctlAG_eq_greatestFixedPoint]
  exact PaperLib.Order.gfp_eq_orderHom_gfp (ctlStepAG M (ctlSatSet M φ)).monotone

/-- One-step fixed-point unfolding equation for `AG φ`. -/
theorem ctlAG_unfolding_eq (M : KripkeTransitionSystem AP W) (φ : CTLFormula AP) :
    ctlSatSet M (ctlAG φ) = ctlSatSet M φ ∩ ctlPreAll M (ctlSatSet M (ctlAG φ)) := by
  rw [ctlAG_eq_greatestFixedPoint]
  exact (PaperLib.Order.apply_gfp (ctlStepAG M (ctlSatSet M φ)).monotone).symm

/-- Combined Emerson–Clarke Knaster–Tarski theorem characterizing `EU`, `EG`, `AU`, and `AG`
as extremal fixed points over an arbitrary total Kripke transition system. -/
theorem ctlEU_eq_leastFixedPoint_ctlEG_greatestFix (M : KripkeTransitionSystem AP W)
    (φ ψ : CTLFormula AP) :
    ctlSatSet M (φ.eu ψ) =
        PaperLib.Order.lfp (fun Z ↦ ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreExists M Z)) ∧
      ctlSatSet M (ctlEG φ) =
        PaperLib.Order.gfp (fun Z ↦ ctlSatSet M φ ∩ ctlPreExists M Z) ∧
      ctlSatSet M (φ.au ψ) =
        PaperLib.Order.lfp (fun Z ↦ ctlSatSet M ψ ∪ (ctlSatSet M φ ∩ ctlPreAll M Z)) ∧
      ctlSatSet M (ctlAG φ) =
        PaperLib.Order.gfp (fun Z ↦ ctlSatSet M φ ∩ ctlPreAll M Z) :=
  ⟨ctlEU_eq_leastFixedPoint M φ ψ, ctlEG_eq_greatestFixedPoint M φ,
    ctlAU_eq_leastFixedPoint M φ ψ, ctlAG_eq_greatestFixedPoint M φ⟩

end EmersonClarkeFixedPoints

/-! ### Part 4: Kleene Stabilization and Verified Finite-State CTL Model Checking -/

section FiniteModelChecking

variable {AP : Type u} {W : Type w}

private lemma finset_iterate_const_of_eq {F : Finset W → Finset W} {S : Finset W} {k : ℕ}
    (hk : F^[k + 1] S = F^[k] S) : ∀ d : ℕ, F^[k + d] S = F^[k] S
  | 0 => by simp
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', finset_iterate_const_of_eq hk d,
      ← Function.iterate_succ_apply' F k S, hk]

private lemma finset_iterate_ne_of_ne [Fintype W] {F : Finset W → Finset W} {S : Finset W}
    (hne : F^[Fintype.card W + 1] S ≠ F^[Fintype.card W] S) {k : ℕ} (hk : k ≤ Fintype.card W) :
    F^[k + 1] S ≠ F^[k] S := fun heq ↦ by
  have h1 := finset_iterate_const_of_eq heq (Fintype.card W - k)
  have h2 := finset_iterate_const_of_eq heq (Fintype.card W + 1 - k)
  rw [Nat.add_sub_cancel' hk] at h1
  rw [Nat.add_sub_cancel' (le_trans hk (Nat.le_succ _))] at h2
  exact hne (h2.trans h1.symm)

/-- Finite-lattice Kleene least fixed-point stabilization in at most `Fintype.card W` steps. -/
theorem finset_kleene_lfp_stabilizes [Fintype W] {F : Finset W → Finset W} (hF : Monotone F) :
    F^[Fintype.card W + 1] ∅ = F^[Fintype.card W] ∅ := by
  by_contra hne
  have hmono : ∀ n, F^[n] ∅ ⊆ F^[n + 1] ∅ := fun n ↦ by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hF ih
  have hcard : ∀ k ≤ Fintype.card W + 1, k ≤ (F^[k] ∅).card := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m ≤ Fintype.card W := Nat.le_of_succ_le_succ hm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hmono m, (finset_iterate_ne_of_ne hne hm').symm⟩)
      have := ih (le_trans hm' (Nat.le_succ _)); omega
  have := hcard (Fintype.card W + 1) (le_refl _)
  have := Finset.card_le_univ (F^[Fintype.card W + 1] ∅); omega

/-- Finite-lattice Kleene greatest fixed-point stabilization in at most `Fintype.card W` steps. -/
theorem finset_kleene_gfp_stabilizes [Fintype W] {F : Finset W → Finset W} (hF : Monotone F) :
    F^[Fintype.card W + 1] Finset.univ = F^[Fintype.card W] Finset.univ := by
  by_contra hne
  have hanti : ∀ n, F^[n + 1] Finset.univ ⊆ F^[n] Finset.univ := fun n ↦ by
    induction n with
    | zero => exact Finset.subset_univ _
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hF ih
  have hcard : ∀ k ≤ Fintype.card W + 1, (F^[k] Finset.univ).card + k ≤ Fintype.card W := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ Fintype.card W := Nat.le_of_succ_le_succ hm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hanti m, finset_iterate_ne_of_ne hne hm'⟩)
      have := ih (le_trans hm' (Nat.le_succ _)); omega
  have := hcard (Fintype.card W + 1) (le_refl _); omega

/-- Exact agreement between finite Kleene iteration from `∅` and Knaster–Tarski
`PaperLib.Order.lfp`. -/
theorem finset_kleene_lfp_eq_lfp [Fintype W] {F : Finset W → Finset W} {G : Set W → Set W}
    (hF : Monotone F) (hG : Monotone G)
    (hcoe : ∀ S : Finset W, ((F S : Finset W) : Set W) = G (S : Set W)) :
    ((F^[Fintype.card W] ∅ : Finset W) : Set W) = PaperLib.Order.lfp G := by
  refine le_antisymm ?_ (PaperLib.Order.lfp_le (by
    rw [← hcoe, ← Function.iterate_succ_apply' F (Fintype.card W) ∅,
      finset_kleene_lfp_stabilizes hF]))
  suffices ∀ n : ℕ, ((F^[n] ∅ : Finset W) : Set W) ≤ PaperLib.Order.lfp G from this _
  intro n; induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hcoe]
    exact (hG ih).trans_eq (PaperLib.Order.apply_lfp hG)

/-- Exact agreement between finite Kleene iteration from `Finset.univ` and `PaperLib.Order.gfp`. -/
theorem finset_kleene_gfp_eq_gfp [Fintype W] {F : Finset W → Finset W} {G : Set W → Set W}
    (hF : Monotone F) (hG : Monotone G)
    (hcoe : ∀ S : Finset W, ((F S : Finset W) : Set W) = G (S : Set W)) :
    ((F^[Fintype.card W] Finset.univ : Finset W) : Set W) = PaperLib.Order.gfp G := by
  refine le_antisymm (PaperLib.Order.le_gfp (by
    rw [← hcoe, ← Function.iterate_succ_apply' F (Fintype.card W) Finset.univ,
      finset_kleene_gfp_stabilizes hF])) ?_
  suffices ∀ n : ℕ, PaperLib.Order.gfp G ≤ ((F^[n] Finset.univ : Finset W) : Set W) from this _
  intro n; induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hcoe]
    exact (PaperLib.Order.apply_gfp hG).symm.trans_le (hG ih)

/-- Computable finite existential preimage transformer on `Finset W`. -/
def ctlPreExistsFinset [Fintype W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)] (Z : Finset W) : Finset W :=
  Finset.univ.filter (fun w ↦ ∃ v ∈ Z, (w, v) ∈ M.rel)

/-- Membership characterization for `ctlPreExistsFinset`. -/
@[simp, grind =] theorem mem_ctlPreExistsFinset_iff [Fintype W]
    (M : KripkeTransitionSystem AP W) [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    (Z : Finset W) (w : W) :
    w ∈ ctlPreExistsFinset M Z ↔ ∃ v ∈ Z, (w, v) ∈ M.rel := by
  simp [ctlPreExistsFinset]

/-- Coercion of `ctlPreExistsFinset` to `Set W` equals `ctlPreExists`. -/
@[simp, grind =]
theorem coe_ctlPreExistsFinset [Fintype W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)] (Z : Finset W) :
    (ctlPreExistsFinset M Z : Set W) = ctlPreExists M (Z : Set W) := by
  ext w
  simp only [ctlPreExistsFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ctlPreExists_iff]
  exact ⟨fun ⟨v, hvZ, hrel⟩ ↦ ⟨v, hrel, hvZ⟩, fun ⟨v, hrel, hvZ⟩ ↦ ⟨v, hvZ, hrel⟩⟩

/-- Monotonicity of `ctlPreExistsFinset`. -/
theorem monotone_ctlPreExistsFinset [Fintype W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)] :
    Monotone (ctlPreExistsFinset M) := by
  intro X Y hXY w hw
  simp only [ctlPreExistsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with ⟨v, hvX, hrel⟩
  exact ⟨v, hXY hvX, hrel⟩

/-- Computable finite universal preimage transformer on `Finset W`. -/
def ctlPreAllFinset [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)] (Z : Finset W) : Finset W :=
  Finset.univ.filter (fun w ↦ ∀ v : W, (w, v) ∈ M.rel → v ∈ Z)

/-- Membership characterization for `ctlPreAllFinset`. -/
@[simp, grind =] theorem mem_ctlPreAllFinset_iff [Fintype W] [DecidableEq W]
    (M : KripkeTransitionSystem AP W) [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    (Z : Finset W) (w : W) :
    w ∈ ctlPreAllFinset M Z ↔ ∀ v : W, (w, v) ∈ M.rel → v ∈ Z := by
  simp [ctlPreAllFinset]

/-- Coercion of `ctlPreAllFinset` to `Set W` equals `ctlPreAll`. -/
@[simp, grind =]
theorem coe_ctlPreAllFinset [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)] (Z : Finset W) :
    (ctlPreAllFinset M Z : Set W) = ctlPreAll M (Z : Set W) := by
  ext w
  simp [ctlPreAllFinset, mem_ctlPreAll_iff]

/-- Monotonicity of `ctlPreAllFinset`. -/
theorem monotone_ctlPreAllFinset [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)] :
    Monotone (ctlPreAllFinset M) := by
  intro X Y hXY w hw
  simp only [ctlPreAllFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact fun v hrel ↦ hXY (hw v hrel)

/-- Computable bottom-up CTL state-labeling evaluator over a finite Kripke transition system. -/
def ctlEvalFinset [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    [∀ w p, Decidable (M.val w p)] : CTLFormula AP → Finset W
  | .top => Finset.univ
  | .bot => ∅
  | .atom p => Finset.univ.filter (fun w ↦ M.val w p)
  | .neg φ => Finset.univ \ ctlEvalFinset M φ
  | .and φ ψ => ctlEvalFinset M φ ∩ ctlEvalFinset M ψ
  | .or φ ψ => ctlEvalFinset M φ ∪ ctlEvalFinset M ψ
  | .ex φ => ctlPreExistsFinset M (ctlEvalFinset M φ)
  | .ax φ => ctlPreAllFinset M (ctlEvalFinset M φ)
  | .eu φ ψ =>
      (fun Z ↦ ctlEvalFinset M ψ ∪ (ctlEvalFinset M φ ∩ ctlPreExistsFinset M Z))^[Fintype.card W]
        ∅
  | .au φ ψ =>
      (fun Z ↦ ctlEvalFinset M ψ ∪ (ctlEvalFinset M φ ∩ ctlPreAllFinset M Z))^[Fintype.card W] ∅
  | .er φ ψ =>
      (fun Z ↦ ctlEvalFinset M ψ ∩ (ctlEvalFinset M φ ∪ ctlPreExistsFinset M Z))^[Fintype.card W]
        Finset.univ
  | .ar φ ψ =>
      (fun Z ↦ ctlEvalFinset M ψ ∩ (ctlEvalFinset M φ ∪ ctlPreAllFinset M Z))^[Fintype.card W]
        Finset.univ

/-- Soundness and completeness of bottom-up finite CTL labeling. -/
theorem ctlEvalFinset_eq_satSet [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    [∀ w p, Decidable (M.val w p)] (φ : CTLFormula AP) :
    (ctlEvalFinset M φ : Set W) = ctlSatSet M φ := by
  induction φ with
  | top | bot => simp [ctlEvalFinset]
  | atom p => ext w; simp [ctlEvalFinset]
  | neg φ ih =>
    ext w
    simp only [ctlEvalFinset, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      true_and, ih, ctlSatSet_neg, Set.mem_compl_iff]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ => simp [ctlEvalFinset, ihφ, ihψ]
  | ex φ ih | ax φ ih => simp [ctlEvalFinset, ih]
  | eu φ ψ ihφ ihψ =>
    rw [ctlEvalFinset, ctlEU_eq_leastFixedPoint]
    refine finset_kleene_lfp_eq_lfp
      (fun _ _ hXY ↦ Finset.union_subset_union Finset.Subset.rfl
        (Finset.inter_subset_inter Finset.Subset.rfl (monotone_ctlPreExistsFinset M hXY)))
      (ctlStepEU M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone (fun S ↦ by simp [ihφ, ihψ])
  | au φ ψ ihφ ihψ =>
    rw [ctlEvalFinset, ctlAU_eq_leastFixedPoint]
    refine finset_kleene_lfp_eq_lfp
      (fun _ _ hXY ↦ Finset.union_subset_union Finset.Subset.rfl
        (Finset.inter_subset_inter Finset.Subset.rfl (monotone_ctlPreAllFinset M hXY)))
      (ctlStepAU M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone (fun S ↦ by simp [ihφ, ihψ])
  | er φ ψ ihφ ihψ =>
    rw [ctlEvalFinset, ctlER_eq_greatestFixedPoint]
    refine finset_kleene_gfp_eq_gfp
      (fun _ _ hXY ↦ Finset.inter_subset_inter Finset.Subset.rfl
        (Finset.union_subset_union Finset.Subset.rfl (monotone_ctlPreExistsFinset M hXY)))
      (ctlStepER M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone (fun S ↦ by simp [ihφ, ihψ])
  | ar φ ψ ihφ ihψ =>
    rw [ctlEvalFinset, ctlAR_eq_greatestFixedPoint]
    refine finset_kleene_gfp_eq_gfp
      (fun _ _ hXY ↦ Finset.inter_subset_inter Finset.Subset.rfl
        (Finset.union_subset_union Finset.Subset.rfl (monotone_ctlPreAllFinset M hXY)))
      (ctlStepAR M (ctlSatSet M φ) (ctlSatSet M ψ)).monotone (fun S ↦ by simp [ihφ, ihψ])

/-- Pointwise soundness and completeness of `ctlEvalFinset`. -/
@[simp, grind =]
theorem mem_ctlEvalFinset_iff [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    [∀ w p, Decidable (M.val w p)] (φ : CTLFormula AP) (w : W) :
    w ∈ ctlEvalFinset M φ ↔ φ.Satisfies M w := by
  have h := congrFun (congrArg Membership.mem (ctlEvalFinset_eq_satSet M φ)) w
  simpa [Finset.mem_coe, mem_ctlSatSet_iff] using h

/-- Computable decision procedure for `CTL.Formula.Satisfies` over finite Kripke transition
systems. -/
def ctlDecideSatisfies [Fintype W] [DecidableEq W] (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    [∀ w p, Decidable (M.val w p)] (φ : CTLFormula AP) (w : W) :
    Decidable (φ.Satisfies M w) :=
  decidable_of_iff (w ∈ ctlEvalFinset M φ) (mem_ctlEvalFinset_iff M φ w)

/-- Boolean agreement of `ctlDecideSatisfies` with `decide (w ∈ ctlEvalFinset M φ)`. -/
@[simp, grind =] theorem decide_ctlDecideSatisfies [Fintype W] [DecidableEq W]
    (M : KripkeTransitionSystem AP W) [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    [∀ w p, Decidable (M.val w p)] (φ : CTLFormula AP) (w : W) :
    @decide (φ.Satisfies M w) (ctlDecideSatisfies M φ w) = decide (w ∈ ctlEvalFinset M φ) := by
  by_cases hw : w ∈ ctlEvalFinset M φ
  · have hsat : φ.Satisfies M w := (mem_ctlEvalFinset_iff M φ w).mp hw
    let _inst := ctlDecideSatisfies M φ w
    simp [hw, hsat]
  · have hnsat : ¬ φ.Satisfies M w := by
      simpa only [mem_ctlEvalFinset_iff] using hw
    let _inst := ctlDecideSatisfies M φ w
    simp [hw, hnsat]

/-- Verified finite-state CTL model checking theorem: bottom-up Kleene labeling in at most
`Fintype.card W` iterations per temporal subformula is exact and yields a computable Boolean
decision procedure for CTL satisfaction. -/
theorem ctl_finiteModelChecking_decidableCorrect [Fintype W] [DecidableEq W]
    (M : KripkeTransitionSystem AP W)
    [DecidableRel (fun u v : W ↦ (u, v) ∈ M.rel)]
    [∀ w p, Decidable (M.val w p)] :
    (∀ φ : CTLFormula AP, (ctlEvalFinset M φ : Set W) = ctlSatSet M φ) ∧
      (∀ (φ : CTLFormula AP) (w : W),
        @decide (φ.Satisfies M w) (ctlDecideSatisfies M φ w) = true ↔ φ.Satisfies M w) := by
  refine ⟨ctlEvalFinset_eq_satSet M, fun φ w ↦ ?_⟩
  let _inst := ctlDecideSatisfies M φ w
  exact decide_eq_true_iff

end FiniteModelChecking

/-! ### Part 5: Bisimulation Invariance of LTL and CTL -/

section BisimulationInvariance

variable {AP : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Valuation of a Kripke transition system presented in modal form `AP → Set W`. -/
def kripkeValSet (M : KripkeTransitionSystem AP W) : AP → Set W :=
  fun p ↦ {w | M.val w p}

/-- Definitional unfolding of `kripkeValSet`. -/
lemma kripkeValSet_def (M : KripkeTransitionSystem AP W) :
    kripkeValSet M = fun p ↦ {w | M.val w p} := by rfl

/-- Membership characterization for `kripkeValSet`. -/
@[simp, grind =]
theorem mem_kripkeValSet_iff (M : KripkeTransitionSystem AP W) (p : AP) (w : W) :
    w ∈ kripkeValSet M p ↔ M.val w p := Iff.rfl

/-- Infinite path lifting along a cross-frame Kripke bisimulation. -/
theorem bisimulation_lift_path {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {B : SetRel W₁ W₂}
    (hB : M₁.rel.IsBisimulationBetween (kripkeValSet M₁) M₂.rel (kripkeValSet M₂) B)
    {w₁ : W₁} {w₂ : W₂} (hw : (w₁, w₂) ∈ B)
    {π₁ : ℕ → W₁} (hπ₁ : M₁.IsPathFrom w₁ π₁) :
    ∃ π₂ : ℕ → W₂, M₂.IsPathFrom w₂ π₂ ∧ ∀ n : ℕ, (π₁ n, π₂ n) ∈ B := by
  rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ₁ with ⟨h0, hpath⟩
  have hrel := CTL.KripkeStructure.isPath_iff.mp hpath
  let step : ∀ n : ℕ, {v : W₂ // (π₁ n, v) ∈ B} → {v : W₂ // (π₁ (n + 1), v) ∈ B} :=
    fun n cur ↦
      ⟨Classical.choose (hB.zig cur.2 (hrel n)),
        (Classical.choose_spec (hB.zig cur.2 (hrel n))).2⟩
  let seq : ∀ n : ℕ, {v : W₂ // (π₁ n, v) ∈ B} := Nat.rec ⟨w₂, h0.symm ▸ hw⟩ step
  refine ⟨fun n ↦ (seq n).1,
    CTL.KripkeStructure.isPathFrom_iff.mpr ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr (fun n ↦ ?_)⟩,
    fun n ↦ (seq n).2⟩
  exact (Classical.choose_spec (hB.zig (seq n).2 (hrel n))).1

/-- Symmetric infinite path lifting from `M₂` back to `M₁` along a Kripke bisimulation. -/
theorem bisimulation_lift_path_symm {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {B : SetRel W₁ W₂}
    (hB : M₁.rel.IsBisimulationBetween (kripkeValSet M₁) M₂.rel (kripkeValSet M₂) B)
    {w₁ : W₁} {w₂ : W₂} (hw : (w₁, w₂) ∈ B)
    {π₂ : ℕ → W₂} (hπ₂ : M₂.IsPathFrom w₂ π₂) :
    ∃ π₁ : ℕ → W₁, M₁.IsPathFrom w₁ π₁ ∧ ∀ n : ℕ, (π₁ n, π₂ n) ∈ B := by
  obtain ⟨π₁, hπ₁, hrel⟩ := bisimulation_lift_path hB.inv hw hπ₂
  exact ⟨π₁, hπ₁, fun n ↦ hrel n⟩

/-- Bisimulation invariance of LTL satisfaction along pointwise bisimulation-related traces. -/
theorem ltl_bisimulation_invariant {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {B : SetRel W₁ W₂}
    (hB : M₁.rel.IsBisimulationBetween (kripkeValSet M₁) M₂.rel (kripkeValSet M₂) B)
    {π₁ : ℕ → W₁} {π₂ : ℕ → W₂} (hπ : ∀ n : ℕ, (π₁ n, π₂ n) ∈ B) (φ : LTLFormula AP) :
    ltlSatisfies M₁ π₁ φ ↔ ltlSatisfies M₂ π₂ φ := by
  induction φ generalizing π₁ π₂ with
  | top | bot => simp [ltlSatisfies]
  | atom p => simpa [ltlSatisfies, mem_kripkeValSet_iff] using hB.val_iff (hπ 0) p
  | and φ ψ ihφ ihψ =>
    simp only [LTL.Formula.satisfies_and]; exact and_congr (ihφ hπ) (ihψ hπ)
  | or φ ψ ihφ ihψ =>
    simp only [LTL.Formula.satisfies_or]; exact or_congr (ihφ hπ) (ihψ hπ)
  | neg φ ih =>
    simp only [LTL.Formula.satisfies_neg]; exact not_congr (ih hπ)
  | next φ ih =>
    simp only [LTL.Formula.satisfies_next]
    exact ih (π₁ := LTL.suffix π₁ 1) (π₂ := LTL.suffix π₂ 1) (fun n ↦ hπ (n + 1))
  | untilOp φ ψ ihφ ihψ =>
    simp only [LTL.Formula.satisfies_untilOp]
    exact ⟨fun ⟨i, hψ, hφ⟩ ↦ ⟨i, (ihψ (fun n ↦ hπ (n + i))).mp hψ,
        fun j hj ↦ (ihφ (fun n ↦ hπ (n + j))).mp (hφ j hj)⟩,
      fun ⟨i, hψ, hφ⟩ ↦ ⟨i, (ihψ (fun n ↦ hπ (n + i))).mpr hψ,
        fun j hj ↦ (ihφ (fun n ↦ hπ (n + j))).mpr (hφ j hj)⟩⟩

/-- Bisimilar states satisfy the same existential-path LTL specifications. -/
theorem ltl_existsPath_bisimilar_invariant {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {w₁ : W₁} {w₂ : W₂}
    (hbis : M₁.rel.BisimilarBetween (kripkeValSet M₁) w₁ M₂.rel (kripkeValSet M₂) w₂)
    (φ : LTLFormula AP) :
    (∃ π₁, M₁.IsPathFrom w₁ π₁ ∧ ltlSatisfies M₁ π₁ φ) ↔
      ∃ π₂, M₂.IsPathFrom w₂ π₂ ∧ ltlSatisfies M₂ π₂ φ := by
  rcases hbis with ⟨B, hB, hw⟩
  constructor
  · rintro ⟨π₁, hπ₁, hsat⟩
    obtain ⟨π₂, hπ₂, hrel⟩ := bisimulation_lift_path hB hw hπ₁
    exact ⟨π₂, hπ₂, (ltl_bisimulation_invariant hB hrel φ).mp hsat⟩
  · rintro ⟨π₂, hπ₂, hsat⟩
    obtain ⟨π₁, hπ₁, hrel⟩ := bisimulation_lift_path_symm hB hw hπ₂
    exact ⟨π₁, hπ₁, (ltl_bisimulation_invariant hB hrel φ).mpr hsat⟩

/-- Bisimilar states satisfy the same universal-path LTL specifications. -/
theorem ltl_forallPath_bisimilar_invariant {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {w₁ : W₁} {w₂ : W₂}
    (hbis : M₁.rel.BisimilarBetween (kripkeValSet M₁) w₁ M₂.rel (kripkeValSet M₂) w₂)
    (φ : LTLFormula AP) :
    (∀ π₁, M₁.IsPathFrom w₁ π₁ → ltlSatisfies M₁ π₁ φ) ↔
      ∀ π₂, M₂.IsPathFrom w₂ π₂ → ltlSatisfies M₂ π₂ φ := by
  rcases hbis with ⟨B, hB, hw⟩
  constructor
  · intro hall π₂ hπ₂
    obtain ⟨π₁, hπ₁, hrel⟩ := bisimulation_lift_path_symm hB hw hπ₂
    exact (ltl_bisimulation_invariant hB hrel φ).mp (hall π₁ hπ₁)
  · intro hall π₁ hπ₁
    obtain ⟨π₂, hπ₂, hrel⟩ := bisimulation_lift_path hB hw hπ₁
    exact (ltl_bisimulation_invariant hB hrel φ).mpr (hall π₂ hπ₂)

/-- Bisimulation invariance of CTL: bisimulation-related worlds satisfy the exact same CTL
formulas. -/
theorem ctl_bisimulation_invariant {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {B : SetRel W₁ W₂}
    (hB : M₁.rel.IsBisimulationBetween (kripkeValSet M₁) M₂.rel (kripkeValSet M₂) B)
    {w₁ : W₁} {w₂ : W₂} (hw : (w₁, w₂) ∈ B) (φ : CTLFormula AP) :
    φ.Satisfies M₁ w₁ ↔ φ.Satisfies M₂ w₂ := by
  induction φ generalizing w₁ w₂ with
  | top | bot => simp
  | atom p => simpa [mem_kripkeValSet_iff] using hB.val_iff hw p
  | neg φ ih => simp [ih hw]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ => simp [ihφ hw, ihψ hw]
  | ex φ ih =>
    simp only [CTL.Formula.satisfies_ex]
    exact ⟨fun ⟨v₁, hv₁, h⟩ ↦ let ⟨v₂, hv₂, hr⟩ := hB.zig hw hv₁; ⟨v₂, hv₂, (ih hr).mp h⟩,
      fun ⟨v₂, hv₂, h⟩ ↦ let ⟨v₁, hv₁, hr⟩ := hB.zag hw hv₂; ⟨v₁, hv₁, (ih hr).mpr h⟩⟩
  | ax φ ih =>
    simp only [CTL.Formula.satisfies_ax]
    exact ⟨fun hall v₂ hv₂ ↦ let ⟨v₁, hv₁, hr⟩ := hB.zag hw hv₂; (ih hr).mp (hall v₁ hv₁),
      fun hall v₁ hv₁ ↦ let ⟨v₂, hv₂, hr⟩ := hB.zig hw hv₁; (ih hr).mpr (hall v₂ hv₂)⟩
  | eu φ ψ ihφ ihψ =>
    simp only [CTL.Formula.satisfies_eu]
    exact ⟨fun ⟨π₁, hπ₁, i, hψ, hφ⟩ ↦
        let ⟨π₂, hπ₂, hr⟩ := bisimulation_lift_path hB hw hπ₁
        ⟨π₂, hπ₂, i, (ihψ (hr i)).mp hψ, fun j hj ↦ (ihφ (hr j)).mp (hφ j hj)⟩,
      fun ⟨π₂, hπ₂, i, hψ, hφ⟩ ↦
        let ⟨π₁, hπ₁, hr⟩ := bisimulation_lift_path_symm hB hw hπ₂
        ⟨π₁, hπ₁, i, (ihψ (hr i)).mpr hψ, fun j hj ↦ (ihφ (hr j)).mpr (hφ j hj)⟩⟩
  | au φ ψ ihφ ihψ =>
    simp only [CTL.Formula.satisfies_au]
    exact ⟨fun hall π₂ hπ₂ ↦
        let ⟨π₁, hπ₁, hr⟩ := bisimulation_lift_path_symm hB hw hπ₂
        let ⟨i, hψ, hφ⟩ := hall π₁ hπ₁
        ⟨i, (ihψ (hr i)).mp hψ, fun j hj ↦ (ihφ (hr j)).mp (hφ j hj)⟩,
      fun hall π₁ hπ₁ ↦
        let ⟨π₂, hπ₂, hr⟩ := bisimulation_lift_path hB hw hπ₁
        let ⟨i, hψ, hφ⟩ := hall π₂ hπ₂
        ⟨i, (ihψ (hr i)).mpr hψ, fun j hj ↦ (ihφ (hr j)).mpr (hφ j hj)⟩⟩
  | er φ ψ ihφ ihψ =>
    simp only [CTL.Formula.satisfies_er]
    exact ⟨fun ⟨π₁, hπ₁, h⟩ ↦ let ⟨π₂, hπ₂, hr⟩ := bisimulation_lift_path hB hw hπ₁
        ⟨π₂, hπ₂, h.elim (fun hall ↦ Or.inl fun i ↦ (ihψ (hr i)).mp (hall i))
          (fun ⟨i, hφ, hψ⟩ ↦ Or.inr ⟨i, (ihφ (hr i)).mp hφ, fun j hj ↦ (ihψ (hr j)).mp (hψ j hj)⟩)⟩,
      fun ⟨π₂, hπ₂, h⟩ ↦ let ⟨π₁, hπ₁, hr⟩ := bisimulation_lift_path_symm hB hw hπ₂
        ⟨π₁, hπ₁, h.elim (fun hall ↦ Or.inl fun i ↦ (ihψ (hr i)).mpr (hall i))
          (fun ⟨i, hφ, hψ⟩ ↦ Or.inr ⟨i, (ihφ (hr i)).mpr hφ,
            fun j hj ↦ (ihψ (hr j)).mpr (hψ j hj)⟩)⟩⟩
  | ar φ ψ ihφ ihψ =>
    simp only [CTL.Formula.satisfies_ar]
    exact ⟨fun hall π₂ hπ₂ ↦ let ⟨π₁, hπ₁, hr⟩ := bisimulation_lift_path_symm hB hw hπ₂
        (hall π₁ hπ₁).elim (fun hψ ↦ Or.inl fun i ↦ (ihψ (hr i)).mp (hψ i))
          (fun ⟨i, hφ, hψ⟩ ↦ Or.inr ⟨i, (ihφ (hr i)).mp hφ, fun j hj ↦ (ihψ (hr j)).mp (hψ j hj)⟩),
      fun hall π₁ hπ₁ ↦ let ⟨π₂, hπ₂, hr⟩ := bisimulation_lift_path hB hw hπ₁
        (hall π₂ hπ₂).elim (fun hψ ↦ Or.inl fun i ↦ (ihψ (hr i)).mpr (hψ i))
          (fun ⟨i, hφ, hψ⟩ ↦ Or.inr ⟨i, (ihφ (hr i)).mpr hφ,
            fun j hj ↦ (ihψ (hr j)).mpr (hψ j hj)⟩)⟩

/-- Bisimilar worlds satisfy the exact same CTL formulas. -/
theorem ctl_bisimilar_invariant {M₁ : KripkeTransitionSystem AP W₁}
    {M₂ : KripkeTransitionSystem AP W₂} {w₁ : W₁} {w₂ : W₂}
    (hbis : M₁.rel.BisimilarBetween (kripkeValSet M₁) w₁ M₂.rel (kripkeValSet M₂) w₂)
    (φ : CTLFormula AP) : φ.Satisfies M₁ w₁ ↔ φ.Satisfies M₂ w₂ :=
  let ⟨_, hB, hw⟩ := hbis; ctl_bisimulation_invariant hB hw φ

end BisimulationInvariance

/-! ### Part 6: Non-Vacuity, Strict Fixed-Point, Bisimulation, and Branching Witnesses -/

section Witnesses

/-- Concrete 2-state Kripke transition system (`0 → 1`, `1 → 1`) witnessing strict separation
`lfp < gfp` for the preimage transformer and exact `EF`/`EG` satisfaction sets. -/
theorem exists_lfp_lt_gfp_ctl_witness :
    ∃ (M : KripkeTransitionSystem Unit (Fin 2)),
      PaperLib.Order.lfp (ctlPreExists M) < PaperLib.Order.gfp (ctlPreExists M) ∧
        ctlSatSet M (ctlEF (.atom ())) = Set.univ ∧
        ctlSatSet M (ctlEG (.atom ())) = {(1 : Fin 2)} := by
  let M : KripkeTransitionSystem Unit (Fin 2) :=
    { rel := {p | p.2 = 1}, total := fun _ ↦ ⟨1, rfl⟩, valSet := fun w ↦ {_p | w = 1} }
  refine ⟨M, ?_, ?_, ?_⟩
  · have hlfp : PaperLib.Order.lfp (ctlPreExists M) = ∅ :=
      le_antisymm (PaperLib.Order.lfp_le fun _ ⟨_, _, hv⟩ ↦ hv) (Set.empty_subset _)
    have hgfp : PaperLib.Order.gfp (ctlPreExists M) = Set.univ :=
      le_antisymm (Set.subset_univ _) (PaperLib.Order.le_gfp fun _ _ ↦ ⟨1, rfl, Set.mem_univ 1⟩)
    rw [hlfp, hgfp]; exact Set.empty_ssubset.mpr ⟨0, Set.mem_univ 0⟩
  · ext w; simp only [mem_ctlSatSet_iff, ctlSatisfies_ef, CTL.Formula.satisfies_atom,
      Set.mem_univ, iff_true]
    exact ⟨fun n ↦ if n = 0 then w else 1, CTL.KripkeStructure.isPathFrom_iff.mpr
      ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr fun n ↦ by simp [M]⟩, 1, rfl⟩
  · ext w; simp only [mem_ctlSatSet_iff, ctlSatisfies_eg, CTL.Formula.satisfies_atom,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨π, hπ, hall⟩ ↦ by
        rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, _⟩
        exact h0 ▸ (hall 0 : π 0 = 1),
      fun hw ↦ hw ▸ ⟨fun _ ↦ 1, CTL.KripkeStructure.isPathFrom_iff.mpr
        ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr fun _ ↦ rfl⟩, fun _ ↦ rfl⟩⟩

/-- Concrete cross-frame bisimulation witness between a nontrivial 2-state complete Kripke
structure on `Fin 2` and the 1-state self-loop on `Unit`. -/
theorem exists_nontrivial_bisimulation_ctl_ltl_witness :
    ∃ (M₂ : KripkeTransitionSystem Unit (Fin 2)) (M₁ : KripkeTransitionSystem Unit Unit)
      (B : SetRel (Fin 2) Unit),
      M₂.rel.IsBisimulationBetween (kripkeValSet M₂) M₁.rel (kripkeValSet M₁) B ∧
        (0 : Fin 2) ≠ (1 : Fin 2) ∧ ((0 : Fin 2), ()) ∈ B ∧ ((1 : Fin 2), ()) ∈ B ∧
        (∀ φ : CTLFormula Unit, φ.Satisfies M₂ 0 ↔ φ.Satisfies M₁ ()) ∧
        (∀ ψ : LTLFormula Unit,
          (∃ π₂, M₂.IsPathFrom 0 π₂ ∧ ltlSatisfies M₂ π₂ ψ) ↔
            ∃ π₁, M₁.IsPathFrom () π₁ ∧ ltlSatisfies M₁ π₁ ψ) := by
  let M₂ : KripkeTransitionSystem Unit (Fin 2) :=
    { rel := Set.univ, total := fun _ ↦ ⟨0, trivial⟩, valSet := fun _ ↦ Set.univ }
  let M₁ : KripkeTransitionSystem Unit Unit :=
    { rel := Set.univ, total := fun _ ↦ ⟨(), trivial⟩, valSet := fun _ ↦ Set.univ }
  have hB : M₂.rel.IsBisimulationBetween (kripkeValSet M₂) M₁.rel (kripkeValSet M₁) Set.univ :=
    SetRel.isBisimulationBetween_iff.mpr fun _ _ _ ↦
      ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ ⟨(), trivial, trivial⟩, fun _ _ ↦ ⟨0, trivial, trivial⟩⟩
  exact ⟨M₂, M₁, Set.univ, hB, by decide, trivial, trivial,
    fun φ ↦ ctl_bisimulation_invariant hB trivial φ,
    fun ψ ↦ ltl_existsPath_bisimilar_invariant ⟨Set.univ, hB, trivial⟩ ψ⟩

/-- Concrete branching `Fin 3` Kripke structure (`0 → 1`, `0 → 2`, `1 → 1`, `2 → 2`, with atom
`()` holding solely at `1`) separating existential and universal CTL modalities as well as
exhibiting both a `◇ p`-path and a `□ ¬ p`-path from `0`. -/
theorem exists_ctl_branching_separation_witness :
    ∃ (M : KripkeTransitionSystem Unit (Fin 3)),
      ((CTL.Formula.atom ()).ex.Satisfies M 0) ∧ (¬ (CTL.Formula.atom ()).ax.Satisfies M 0) ∧
        ((ctlEF (.atom ())).Satisfies M 0) ∧ (¬ (ctlAF (.atom ())).Satisfies M 0) ∧
        ((ctlEG (.atom ())).ex.Satisfies M 0) ∧ (¬ (ctlAG (ctlEF (.atom ()))).Satisfies M 0) ∧
        (∃ π, M.IsPathFrom 0 π ∧ ltlSatisfies M π (LTL.Formula.atom ()).eventually) ∧
        (∃ π, M.IsPathFrom 0 π ∧ ltlSatisfies M π (LTL.Formula.atom ()).neg.always) := by
  let M : KripkeTransitionSystem Unit (Fin 3) :=
    { rel := {p | (p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = 2)) ∨ (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 2)}
      total := fun w ↦ by
        fin_cases w
        · exact ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      valSet := fun w ↦ {_p | w = 1} }
  let π₁ : ℕ → Fin 3 := fun n ↦ if n = 0 then 0 else 1
  have hπ₁ : M.IsPathFrom 0 π₁ := CTL.KripkeStructure.isPathFrom_iff.mpr
    ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr fun n ↦ by
      cases n <;> [exact Or.inl ⟨rfl, Or.inl rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩
  let π₂ : ℕ → Fin 3 := fun n ↦ if n = 0 then 0 else 2
  have hπ₂ : M.IsPathFrom 0 π₂ := CTL.KripkeStructure.isPathFrom_iff.mpr
    ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr fun n ↦ by
      cases n <;> [exact Or.inl ⟨rfl, Or.inr rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl⟩)]⟩
  have htrap2 : ∀ π, M.IsPathFrom 2 π → ∀ i : ℕ, π i = 2 := by
    intro π hπ i; rcases CTL.KripkeStructure.isPathFrom_iff.mp hπ with ⟨h0, hpath⟩
    induction i with
    | zero => exact h0
    | succ k ih =>
      have hstep := CTL.KripkeStructure.isPath_iff.mp hpath k
      rw [ih] at hstep; simp only [M, Set.mem_ofPred_eq] at hstep
      rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h2
  refine ⟨M, (CTL.Formula.satisfies_ex M 0 (.atom ())).mpr
      ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩, (CTL.Formula.satisfies_atom M 1 ()).mpr rfl⟩,
    fun hax ↦ by
      have h2 : (2 : Fin 3) = 1 := (CTL.Formula.satisfies_atom M 2 ()).mp
        ((CTL.Formula.satisfies_ax M 0 (.atom ())).mp hax 2 (Or.inl ⟨rfl, Or.inr rfl⟩))
      exact absurd h2 (by decide),
    (ctlSatisfies_ef M 0 (.atom ())).mpr
      ⟨π₁, hπ₁, 1, (CTL.Formula.satisfies_atom M (π₁ 1) ()).mpr rfl⟩,
    fun haf ↦ by
      obtain ⟨i, hi⟩ := (ctlSatisfies_af M 0 (.atom ())).mp haf π₂ hπ₂
      have hi' : π₂ i = 1 := (CTL.Formula.satisfies_atom M (π₂ i) ()).mp hi
      cases i <;> simp [π₂] at hi',
    (CTL.Formula.satisfies_ex M 0 (ctlEG (.atom ()))).mpr
      ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩, (ctlSatisfies_eg M 1 (.atom ())).mpr
        ⟨fun _ ↦ 1, CTL.KripkeStructure.isPathFrom_iff.mpr
          ⟨rfl, CTL.KripkeStructure.isPath_iff.mpr fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
          fun _ ↦ (CTL.Formula.satisfies_atom M 1 ()).mpr rfl⟩⟩,
    fun hag ↦ by
      obtain ⟨σ, hσ, j, hj⟩ := (ctlSatisfies_ef M 2 (.atom ())).mp
        ((ctlSatisfies_ag M 0 (ctlEF (.atom ()))).mp hag π₂ hπ₂ 1)
      have hj' : σ j = 1 := (CTL.Formula.satisfies_atom M (σ j) ()).mp hj
      rw [htrap2 σ hσ j] at hj'; exact absurd hj' (by decide),
    ⟨π₁, hπ₁, by rw [ltlSatisfies_iff, LTL.Formula.satisfies_eventually]; exact ⟨1, rfl⟩⟩,
    ⟨π₂, hπ₂, by
      rw [ltlSatisfies_iff, LTL.Formula.satisfies_always]
      intro i; simp only [LTL.Formula.satisfies_neg, LTL.Formula.satisfies_atom, LTL.suffix_apply,
        Nat.zero_add]
      change π₂ i ≠ 1
      cases i <;> simp [π₂]⟩⟩

end Witnesses

end Logic.KripkeTemporalTeam
