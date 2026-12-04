/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Contingency

/-!
# Epistemic Modal Propositional Logic and Fitch's Knowability Theorem

This module develops multi-agent Epistemic Modal Propositional Logic (EMPL) over an arbitrary
agent index type `Agent : Type u`, propositional variable type `Atom : Type v`, and possible-world
carrier `W : Type w` equipped with a Mathlib accessibility relation `R : SetRel W W`, an atomic
valuation `V : Atom → Set W`, and an epistemic truth assignment
`K : Agent → EpistemicFormula Agent Atom → Set W`, with all results proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Syntax**: inductive multi-agent formulas `ModalLogic.EpistemicFormula Agent Atom` with atomic
  variables, truth constants, Boolean connectives, alethic modalities (`box`, `dia`), and epistemic
  operators (`knows i φ`), plus derived material biconditional `iff`.
- **Syntactic epistemic and Hintikka–Kripke relational semantics**: structural satisfaction
  `ModalLogic.EpistemicFormula.EpistemicSatisfies R V K w φ` over syntactic epistemic truth sets
  `K : Agent → EpistemicFormula Agent Atom → Set W` (with alias
  `ModalLogic.EpistemicFormula.Satisfies`), Boolean valuation
  `ModalLogic.EpistemicFormula.eval R V K φ w`, validity
  `ModalLogic.EpistemicFormula.Valid R V K φ`, and standard Hintikka–Kripke multi-agent epistemic
  semantics `ModalLogic.EpistemicFormula.KripkeSatisfies R RK V w φ` over agent-indexed epistemic
  accessibility relations `RK : Agent → SetRel W W`, together with a faithful embedding into
  `EpistemicSatisfies`.
- **Contingency-logic embedding**: truth- and validity-preserving translation
  `ModalLogic.EpistemicFormula.ofContingencyFormula` from `ContingencyFormula Atom` into
  `ModalLogic.EpistemicFormula Agent Atom`, bridging `EpistemicSatisfies` with
  `ContingencyFormula.Satisfies` and `Valid` with `ContingencyFormula.ValidInModel`.
- **Reflexivity correspondence and non-reflexive pathologies**: equivalence between reflexivity of
  `R : SetRel W W` (`∀ w : W, (w, w) ∈ R`) and frame validity of `φ → ◇ φ`, together with forced
  knowledge loss and forced knowledge acquisition whenever `ξ → ◇ ξ` fails for `ξ = K_i φ` or
  `ξ = ¬ K_i φ`.
- **Fitch's knowability theorem**: canonical derivation of Moorean unknowability
  (`¬ ◇ K_i (φ ∧ ¬ K_i φ)`) from factivity (`K_i φ → φ`), conjunction distribution
  (`K_i (α ∧ β) → K_i α ∧ K_i β`), and semantic necessitation; Fitch's intuitionistic
  (`φ → ¬¬ K_i φ`) and classical (`φ → K_i φ`) knowability theorems both from Moorean continuity
  and directly from factivity and conjunction distribution (including on reflexive Hintikka–Kripke
  models); and unknowability of contradictions (`¬ ◇ K_i (φ ∧ ¬ φ)`).

## Main definitions

- `ModalLogic.EpistemicFormula`, `ModalLogic.EpistemicFormula.iff`: multi-agent epistemic modal
  syntax and derived biconditional.
- `ModalLogic.EpistemicFormula.EpistemicSatisfies`, `ModalLogic.EpistemicFormula.Satisfies`,
  `ModalLogic.EpistemicFormula.eval`, `ModalLogic.EpistemicFormula.Valid`: syntactic epistemic
  satisfaction, alias, Boolean valuation, and validity on `(R : SetRel W W, V, K)`.
- `ModalLogic.EpistemicFormula.KripkeSatisfies`, `ModalLogic.EpistemicFormula.KripkeValid`,
  `ModalLogic.EpistemicFormula.kripkeEpistemicMap`: standard Hintikka–Kripke multi-agent epistemic
  semantics over `(R, RK, V)` and its embedding into truth-set models.
- `ModalLogic.EpistemicFormula.ofContingencyFormula`: truth-preserving embedding of propositional
  contingency logic `ContingencyFormula` into EMPL.
- `ModalLogic.EpistemicFormula.SatisfiesConst`,
  `ModalLogic.EpistemicFormula.SatisfiesKContMoorean`,
  `ModalLogic.EpistemicFormula.SatisfiesKContConj`, `ModalLogic.EpistemicFormula.SatisfiesDist`,
  `ModalLogic.EpistemicFormula.ClosedUnderValidImp`,
  `ModalLogic.EpistemicFormula.SatisfiesFactivity`,
  `ModalLogic.EpistemicFormula.SatisfiesConjDist`: knowability, epistemic continuity, conjunctive
  agglomeration, implication closure, factivity, and conjunction distribution schemas.

## Main results

- `ModalLogic.EpistemicFormula.epistemicSatisfies_ofContingencyFormula_iff`,
  `ModalLogic.EpistemicFormula.valid_ofContingencyFormula_iff`: satisfaction and model-validity
  bridges from `ContingencyFormula` into EMPL.
- `ModalLogic.EpistemicFormula.valid_imp_dia_of_refl`,
  `ModalLogic.EpistemicFormula.refl_iff_forall_valid_imp_dia`,
  `ModalLogic.EpistemicFormula.forced_knowledge_loss_of_not_imp_dia`,
  `ModalLogic.EpistemicFormula.forced_knowledge_gain_of_not_imp_dia`: reflexivity frame
  correspondence and non-reflexive epistemic pathologies.
- `ModalLogic.EpistemicFormula.satisfiesKContMoorean_of_factivity_conjDist`,
  `ModalLogic.EpistemicFormula.fitch_double_neg_knowability`,
  `ModalLogic.EpistemicFormula.fitch_knowability`,
  `ModalLogic.EpistemicFormula.fitch_knowability_of_factivity_conjDist`,
  `ModalLogic.EpistemicFormula.kripke_fitch_knowability`,
  `ModalLogic.EpistemicFormula.not_dia_knows_and_neg_of_kcont`: canonical and axiomatic forms of
  Fitch's knowability theorem and unknowability of contradictions.
- `ModalLogic.EpistemicFormula.exists_nontrivial_joint_valuation`,
  `ModalLogic.EpistemicFormula.exists_nonreflexive_valuation`: concrete finite structures
  witnessing joint consistency of reflexivity, `CONST`, `KCONT`, and conjunctive agglomeration, as
  well as failure of reflexivity.

## References

- F. B. Fitch, *A logical analysis of some value concepts*, J. Symbolic Logic **28** (1963),
  no. 2, 135–142, `doi:10.2307/2271594`.
- P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical
  Computer Science 53, Cambridge University Press, 2001, `doi:10.1017/cbo9781107050884`.

## Tags

epistemic logic, modal logic, Fitch knowability paradox, Kripke semantics, reflexivity
-/

public section

namespace ModalLogic

universe u v w

/-! ### Multi-Agent Epistemic Modal Syntax -/

/-- Well-formed formulas of multi-agent Epistemic Modal Propositional Logic (EMPL) over an
agent index type `Agent : Type u` and propositional atom type `Atom : Type v`. -/
inductive EpistemicFormula (Agent : Type u) (Atom : Type v) : Type (max u v)
  /-- Atomic proposition `p`. -/
  | var (p : Atom) : EpistemicFormula Agent Atom
  /-- Logical truth `⊤`. -/
  | top : EpistemicFormula Agent Atom
  /-- Logical falsity `⊥`. -/
  | bot : EpistemicFormula Agent Atom
  /-- Classical negation `¬ φ`. -/
  | neg (φ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom
  /-- Material implication `φ → ψ`. -/
  | imp (φ ψ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom
  /-- Alethic necessity `□ φ`. -/
  | box (φ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom
  /-- Alethic possibility `◇ φ`. -/
  | dia (φ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom
  /-- Epistemic modality `K_i φ` ("agent `i` knows `φ`"). -/
  | knows (i : Agent) (φ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom

namespace EpistemicFormula

/-- Default epistemic modal formula `⊤`. -/
instance instInhabited (Agent : Type u) (Atom : Type v) :
    Inhabited (EpistemicFormula Agent Atom) := ⟨.top⟩

/-- The formula type is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (Agent : Type u) (Atom : Type v) :
    Nontrivial (EpistemicFormula Agent Atom) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {Agent : Type u} {Atom : Type v} {W : Type w}

/-- Derived material biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : EpistemicFormula Agent Atom) : EpistemicFormula Agent Atom :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `EpistemicFormula.iff`. -/
lemma iff_def (φ ψ : EpistemicFormula Agent Atom) :
    φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-! ### Relational Kripke-Style EMPL Semantics and Boolean Valuation -/

/-- Structural satisfaction `(R, V, K), w ⊨ φ` in multi-agent EMPL over an accessibility relation
`R : SetRel W W`, atomic valuation `V : Atom → Set W`, and epistemic valuation
`K : Agent → EpistemicFormula Agent Atom → Set W`. -/
@[expose] def EpistemicSatisfies (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) :
    EpistemicFormula Agent Atom → Prop
  | .var p => w ∈ V p
  | .top => True
  | .bot => False
  | .neg φ => ¬ EpistemicSatisfies R V K w φ
  | .and φ ψ => EpistemicSatisfies R V K w φ ∧ EpistemicSatisfies R V K w ψ
  | .or φ ψ => EpistemicSatisfies R V K w φ ∨ EpistemicSatisfies R V K w ψ
  | .imp φ ψ => EpistemicSatisfies R V K w φ → EpistemicSatisfies R V K w ψ
  | .box φ => ∀ u : W, (w, u) ∈ R → EpistemicSatisfies R V K u φ
  | .dia φ => ∃ u : W, (w, u) ∈ R ∧ EpistemicSatisfies R V K u φ
  | .knows i φ => w ∈ K i φ

/-- Definitional match expansion of `EpistemicFormula.EpistemicSatisfies`. -/
lemma epistemicSatisfies_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.EpistemicSatisfies R V K w = match φ with
      | .var p => w ∈ V p
      | .top => True
      | .bot => False
      | .neg ψ => ¬ ψ.EpistemicSatisfies R V K w
      | .and ψ χ => ψ.EpistemicSatisfies R V K w ∧ χ.EpistemicSatisfies R V K w
      | .or ψ χ => ψ.EpistemicSatisfies R V K w ∨ χ.EpistemicSatisfies R V K w
      | .imp ψ χ => ψ.EpistemicSatisfies R V K w → χ.EpistemicSatisfies R V K w
      | .box ψ => ∀ u : W, (w, u) ∈ R → ψ.EpistemicSatisfies R V K u
      | .dia ψ => ∃ u : W, (w, u) ∈ R ∧ ψ.EpistemicSatisfies R V K u
      | .knows i ψ => w ∈ K i ψ := by
  cases φ <;> rfl

/-- Satisfaction of an atomic proposition. -/
@[simp, grind =] theorem epistemicSatisfies_var (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) (p : Atom) :
    (var p : EpistemicFormula Agent Atom).EpistemicSatisfies R V K w ↔ w ∈ V p := Iff.rfl

/-- Satisfaction of `⊤`. -/
@[simp] theorem epistemicSatisfies_top (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) :
    (top : EpistemicFormula Agent Atom).EpistemicSatisfies R V K w := trivial

/-- Satisfaction of `⊥`. -/
@[simp] theorem epistemicSatisfies_bot (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) :
    ¬ (bot : EpistemicFormula Agent Atom).EpistemicSatisfies R V K w := id

/-- Satisfaction of negation `¬ φ`. -/
@[simp, grind =] theorem epistemicSatisfies_neg (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.neg.EpistemicSatisfies R V K w ↔ ¬ φ.EpistemicSatisfies R V K w := Iff.rfl

/-- Satisfaction of conjunction `φ ∧ ψ`. -/
@[simp, grind =] theorem epistemicSatisfies_and (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.and ψ).EpistemicSatisfies R V K w ↔
      φ.EpistemicSatisfies R V K w ∧ ψ.EpistemicSatisfies R V K w := Iff.rfl

/-- Satisfaction of disjunction `φ ∨ ψ`. -/
@[simp, grind =] theorem epistemicSatisfies_or (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.or ψ).EpistemicSatisfies R V K w ↔
      φ.EpistemicSatisfies R V K w ∨ ψ.EpistemicSatisfies R V K w := Iff.rfl

/-- Satisfaction of material implication `φ → ψ`. -/
@[simp, grind =] theorem epistemicSatisfies_imp (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.imp ψ).EpistemicSatisfies R V K w ↔
      (φ.EpistemicSatisfies R V K w → ψ.EpistemicSatisfies R V K w) := Iff.rfl

/-- Satisfaction of derived biconditional `φ ↔ ψ`. -/
@[simp, grind =] theorem epistemicSatisfies_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.iff ψ).EpistemicSatisfies R V K w ↔
      (φ.EpistemicSatisfies R V K w ↔ ψ.EpistemicSatisfies R V K w) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Satisfaction of alethic necessity `□ φ`. -/
@[simp, grind =] theorem epistemicSatisfies_box (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.box.EpistemicSatisfies R V K w ↔
      ∀ u : W, (w, u) ∈ R → φ.EpistemicSatisfies R V K u := Iff.rfl

/-- Satisfaction of alethic possibility `◇ φ`. -/
@[simp, grind =] theorem epistemicSatisfies_dia (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.dia.EpistemicSatisfies R V K w ↔
      ∃ u : W, (w, u) ∈ R ∧ φ.EpistemicSatisfies R V K u := Iff.rfl

/-- Satisfaction of epistemic modality `K_i φ`. -/
@[simp, grind =] theorem epistemicSatisfies_knows (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (i : Agent) (φ : EpistemicFormula Agent Atom) :
    (φ.knows i).EpistemicSatisfies R V K w ↔ w ∈ K i φ := Iff.rfl

/-- Transparent alias for `ModalLogic.EpistemicFormula.EpistemicSatisfies`.
Distinct from `ContingencyFormula.Satisfies` on propositional contingency logic; see
`ModalLogic.EpistemicFormula.epistemicSatisfies_ofContingencyFormula_iff` for the
truth-preserving embedding of `ContingencyFormula` into `EpistemicFormula`. -/
abbrev Satisfies (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) :
    EpistemicFormula Agent Atom → Prop :=
  EpistemicSatisfies R V K w

/-- Definitional match expansion of `EpistemicFormula.Satisfies`. -/
lemma satisfies_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.Satisfies R V K w = match φ with
      | .var p => w ∈ V p
      | .top => True
      | .bot => False
      | .neg ψ => ¬ ψ.Satisfies R V K w
      | .and ψ χ => ψ.Satisfies R V K w ∧ χ.Satisfies R V K w
      | .or ψ χ => ψ.Satisfies R V K w ∨ χ.Satisfies R V K w
      | .imp ψ χ => ψ.Satisfies R V K w → χ.Satisfies R V K w
      | .box ψ => ∀ u : W, (w, u) ∈ R → ψ.Satisfies R V K u
      | .dia ψ => ∃ u : W, (w, u) ∈ R ∧ ψ.Satisfies R V K u
      | .knows i ψ => w ∈ K i ψ :=
  epistemicSatisfies_def R V K w φ

/-- Satisfaction of an atomic proposition (compatibility alias). -/
theorem satisfies_var (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) (p : Atom) :
    (var p : EpistemicFormula Agent Atom).Satisfies R V K w ↔ w ∈ V p := Iff.rfl

/-- Satisfaction of `⊤` (compatibility alias). -/
theorem satisfies_top (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) :
    (top : EpistemicFormula Agent Atom).Satisfies R V K w := trivial

/-- Satisfaction of `⊥` (compatibility alias). -/
theorem satisfies_bot (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W) :
    ¬ (bot : EpistemicFormula Agent Atom).Satisfies R V K w := id

/-- Satisfaction of negation `¬ φ` (compatibility alias). -/
theorem satisfies_neg (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.neg.Satisfies R V K w ↔ ¬ φ.Satisfies R V K w := Iff.rfl

/-- Satisfaction of conjunction `φ ∧ ψ` (compatibility alias). -/
theorem satisfies_and (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.and ψ).Satisfies R V K w ↔ φ.Satisfies R V K w ∧ ψ.Satisfies R V K w := Iff.rfl

/-- Satisfaction of disjunction `φ ∨ ψ` (compatibility alias). -/
theorem satisfies_or (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.or ψ).Satisfies R V K w ↔ φ.Satisfies R V K w ∨ ψ.Satisfies R V K w := Iff.rfl

/-- Satisfaction of material implication `φ → ψ` (compatibility alias). -/
theorem satisfies_imp (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.imp ψ).Satisfies R V K w ↔ (φ.Satisfies R V K w → ψ.Satisfies R V K w) := Iff.rfl

/-- Satisfaction of derived biconditional `φ ↔ ψ` (compatibility alias). -/
theorem satisfies_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ ψ : EpistemicFormula Agent Atom) :
    (φ.iff ψ).Satisfies R V K w ↔ (φ.Satisfies R V K w ↔ ψ.Satisfies R V K w) :=
  epistemicSatisfies_iff R V K w φ ψ

/-- Satisfaction of alethic necessity `□ φ` (compatibility alias). -/
theorem satisfies_box (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.box.Satisfies R V K w ↔ ∀ u : W, (w, u) ∈ R → φ.Satisfies R V K u := Iff.rfl

/-- Satisfaction of alethic possibility `◇ φ` (compatibility alias). -/
theorem satisfies_dia (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : EpistemicFormula Agent Atom) :
    φ.dia.Satisfies R V K w ↔ ∃ u : W, (w, u) ∈ R ∧ φ.Satisfies R V K u := Iff.rfl

/-- Satisfaction of epistemic modality `K_i φ` (compatibility alias). -/
theorem satisfies_knows (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (i : Agent) (φ : EpistemicFormula Agent Atom) :
    (φ.knows i).Satisfies R V K w ↔ w ∈ K i φ := Iff.rfl

/-- Associated Boolean valuation returning `true` iff `φ` holds at `w` in `(R, V, K)`. -/
@[expose] noncomputable def eval (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) (w : W) : Bool := by
  classical exact decide (φ.EpistemicSatisfies R V K w)

/-- Definitional expansion of `EpistemicFormula.eval`. -/
lemma eval_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) (w : W) :
    φ.eval R V K w = @decide (φ.EpistemicSatisfies R V K w) (Classical.propDecidable _) := rfl

/-- Boolean valuation `φ.eval R V K w = true` characterizes `φ.EpistemicSatisfies R V K w`. -/
@[simp, grind =] theorem eval_eq_true_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) (w : W) :
    φ.eval R V K w = true ↔ φ.EpistemicSatisfies R V K w := by
  classical simp [eval]

/-- Boolean valuation `φ.eval R V K w = false` characterizes `¬ φ.EpistemicSatisfies R V K w`. -/
@[simp, grind =] theorem eval_eq_false_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) (w : W) :
    φ.eval R V K w = false ↔ ¬ φ.EpistemicSatisfies R V K w := by
  classical simp [eval]

/-- EMPL model validity `(R, V, K) ⊨ φ`: `φ` is satisfied at every world `w : W`. -/
@[expose] def Valid (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) : Prop :=
  ∀ w : W, φ.EpistemicSatisfies R V K w

/-- Definitional expansion of `EpistemicFormula.Valid`. -/
lemma valid_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) :
    φ.Valid R V K = ∀ w : W, φ.EpistemicSatisfies R V K w := rfl

/-- Characterization of `EpistemicFormula.Valid`. -/
theorem valid_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) :
    φ.Valid R V K ↔ ∀ w : W, φ.EpistemicSatisfies R V K w := Iff.rfl

/-- Equivalence between `φ.Valid R V K` and `φ.eval R V K w = true` for all `w : W`. -/
theorem valid_iff_forall_eval_eq_true (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) :
    φ.Valid R V K ↔ ∀ w : W, φ.eval R V K w = true := by
  simp only [valid_iff, eval_eq_true_iff]

/-! ### Bridge to Propositional Contingency Logic -/

/-- Truth-preserving embedding of propositional contingency logic `ContingencyFormula Atom` into
multi-agent epistemic modal logic `EpistemicFormula Agent Atom`, translating contingency
$\nabla \varphi$ as $\Diamond \varphi \land \Diamond \neg \varphi$. -/
@[expose] def ofContingencyFormula : ContingencyFormula Atom → EpistemicFormula Agent Atom
  | .var p => .var p
  | .neg φ => (ofContingencyFormula φ).neg
  | .and φ ψ => (ofContingencyFormula φ).and (ofContingencyFormula ψ)
  | .cont φ => (ofContingencyFormula φ).dia.and (ofContingencyFormula φ).neg.dia

/-- Definitional match expansion of `EpistemicFormula.ofContingencyFormula`. -/
lemma ofContingencyFormula_def (φ : ContingencyFormula Atom) :
    ofContingencyFormula (Agent := Agent) φ = match φ with
      | .var p => .var p
      | .neg ψ => (ofContingencyFormula ψ).neg
      | .and ψ χ => (ofContingencyFormula ψ).and (ofContingencyFormula χ)
      | .cont ψ => (ofContingencyFormula ψ).dia.and (ofContingencyFormula ψ).neg.dia := by
  cases φ <;> rfl

/-- Atomic clause for `EpistemicFormula.ofContingencyFormula`. -/
@[simp, grind =] theorem ofContingencyFormula_var (p : Atom) :
    ofContingencyFormula (Agent := Agent) (.var p) = .var p := rfl

/-- Negation clause for `EpistemicFormula.ofContingencyFormula`. -/
@[simp, grind =] theorem ofContingencyFormula_neg (φ : ContingencyFormula Atom) :
    ofContingencyFormula (Agent := Agent) φ.neg =
      (ofContingencyFormula (Agent := Agent) φ).neg := rfl

/-- Conjunction clause for `EpistemicFormula.ofContingencyFormula`. -/
@[simp, grind =] theorem ofContingencyFormula_and (φ ψ : ContingencyFormula Atom) :
    ofContingencyFormula (Agent := Agent) (φ.and ψ) =
      (ofContingencyFormula (Agent := Agent) φ).and
        (ofContingencyFormula (Agent := Agent) ψ) := rfl

/-- Contingency clause for `EpistemicFormula.ofContingencyFormula`. -/
@[simp, grind =] theorem ofContingencyFormula_cont (φ : ContingencyFormula Atom) :
    ofContingencyFormula (Agent := Agent) φ.cont =
      (ofContingencyFormula (Agent := Agent) φ).dia.and
        (ofContingencyFormula (Agent := Agent) φ).neg.dia := rfl

/-- Satisfaction bridge: embedding `ContingencyFormula` into `EpistemicFormula` preserves and
reflects satisfaction with respect to `ContingencyFormula.Satisfies`, independently of the
epistemic truth assignment `K`. -/
@[simp, grind =] theorem epistemicSatisfies_ofContingencyFormula_iff (R : SetRel W W)
    (V : Atom → Set W) (K : Agent → EpistemicFormula Agent Atom → Set W) (w : W)
    (φ : ContingencyFormula Atom) :
    (ofContingencyFormula (Agent := Agent) φ).EpistemicSatisfies R V K w ↔
      φ.Satisfies R V w := by
  induction φ generalizing w with
  | var p => rfl
  | neg ψ ih =>
    simp only [ofContingencyFormula_neg, epistemicSatisfies_neg,
      ContingencyFormula.satisfies_neg, ih]
  | and ψ χ ih1 ih2 =>
    simp only [ofContingencyFormula_and, epistemicSatisfies_and,
      ContingencyFormula.satisfies_and, ih1, ih2]
  | cont ψ ih =>
    simp only [ofContingencyFormula_cont, epistemicSatisfies_and, epistemicSatisfies_dia,
      epistemicSatisfies_neg, ContingencyFormula.satisfies_cont, ih]

/-- Model-validity bridge between `EpistemicFormula.Valid` and `ContingencyFormula.ValidInModel`
along `EpistemicFormula.ofContingencyFormula`. -/
theorem valid_ofContingencyFormula_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) (φ : ContingencyFormula Atom) :
    (ofContingencyFormula (Agent := Agent) φ).Valid R V K ↔ φ.ValidInModel R V := by
  simp only [valid_iff, ContingencyFormula.validInModel_iff,
    epistemicSatisfies_ofContingencyFormula_iff]

/-! ### Epistemic Axiom Schemas -/

/-- The constructivist knowability schema (`CONST`): every true formula is possibly known by every
agent, i.e., `φ → ◇ K_i φ` is valid in `(R, V, K)`. -/
@[expose] def SatisfiesConst (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) : Prop :=
  ∀ (i : Agent) (φ : EpistemicFormula Agent Atom), (φ.imp (φ.knows i).dia).Valid R V K

/-- Definitional expansion of `EpistemicFormula.SatisfiesConst`. -/
lemma satisfiesConst_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesConst R V K =
      ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
        (φ.imp (φ.knows i).dia).Valid R V K := rfl

/-- Characterization of `EpistemicFormula.SatisfiesConst`. -/
@[simp, grind =] theorem satisfiesConst_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesConst R V K ↔
      ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
        (φ.imp (φ.knows i).dia).Valid R V K := Iff.rfl

/-- Moorean epistemic continuity (`KCONT`, Fitch form): no agent can possibly know the Moorean
conjunction `φ ∧ ¬ K_i φ`, i.e., `¬ ◇ K_i (φ ∧ ¬ K_i φ)` is valid in `(R, V, K)`. -/
@[expose] def SatisfiesKContMoorean (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) : Prop :=
  ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
    ((φ.and (φ.knows i).neg).knows i).dia.neg.Valid R V K

/-- Definitional expansion of `EpistemicFormula.SatisfiesKContMoorean`. -/
lemma satisfiesKContMoorean_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesKContMoorean R V K =
      ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
        ((φ.and (φ.knows i).neg).knows i).dia.neg.Valid R V K := rfl

/-- Characterization of `EpistemicFormula.SatisfiesKContMoorean`. -/
@[simp, grind =] theorem satisfiesKContMoorean_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesKContMoorean R V K ↔
      ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
        ((φ.and (φ.knows i).neg).knows i).dia.neg.Valid R V K := Iff.rfl

/-- Conjunctive epistemic continuity: no agent can possibly know both `φ` and `¬ K_i φ`
separately, i.e., `¬ ◇ (K_i φ ∧ K_i (¬ K_i φ))` is valid in `(R, V, K)`. -/
@[expose] def SatisfiesKContConj (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) : Prop :=
  ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
    (((φ.knows i).and ((φ.knows i).neg.knows i)).dia.neg).Valid R V K

/-- Definitional expansion of `EpistemicFormula.SatisfiesKContConj`. -/
lemma satisfiesKContConj_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesKContConj R V K =
      ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
        (((φ.knows i).and ((φ.knows i).neg.knows i)).dia.neg).Valid R V K := rfl

/-- Characterization of `EpistemicFormula.SatisfiesKContConj`. -/
@[simp, grind =] theorem satisfiesKContConj_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesKContConj R V K ↔
      ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
        (((φ.knows i).and ((φ.knows i).neg.knows i)).dia.neg).Valid R V K := Iff.rfl

/-- Conjunctive distribution of knowledge (`DIST`): `K_i α ∧ K_i β → K_i (α ∧ β)` is valid in
`(R, V, K)`. -/
@[expose] def SatisfiesDist (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) : Prop :=
  ∀ (i : Agent) (α β : EpistemicFormula Agent Atom),
    (((α.knows i).and (β.knows i)).imp ((α.and β).knows i)).Valid R V K

/-- Definitional expansion of `EpistemicFormula.SatisfiesDist`. -/
lemma satisfiesDist_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesDist R V K =
      ∀ (i : Agent) (α β : EpistemicFormula Agent Atom),
        (((α.knows i).and (β.knows i)).imp ((α.and β).knows i)).Valid R V K := rfl

/-- Characterization of `EpistemicFormula.SatisfiesDist`. -/
@[simp, grind =] theorem satisfiesDist_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    SatisfiesDist R V K ↔
      ∀ (i : Agent) (α β : EpistemicFormula Agent Atom),
        (((α.knows i).and (β.knows i)).imp ((α.and β).knows i)).Valid R V K := Iff.rfl

/-- Closure of an agent's knowledge under model-valid implications: whenever `φ → ψ` is valid in
`(R, V, K)`, so is `K_i φ → K_i ψ`. -/
@[expose] def ClosedUnderValidImp (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) : Prop :=
  ∀ (i : Agent) (φ ψ : EpistemicFormula Agent Atom),
    (φ.imp ψ).Valid R V K → ((φ.knows i).imp (ψ.knows i)).Valid R V K

/-- Definitional expansion of `EpistemicFormula.ClosedUnderValidImp`. -/
lemma closedUnderValidImp_def (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    ClosedUnderValidImp R V K =
      ∀ (i : Agent) (φ ψ : EpistemicFormula Agent Atom),
        (φ.imp ψ).Valid R V K → ((φ.knows i).imp (ψ.knows i)).Valid R V K := rfl

/-- Characterization of `EpistemicFormula.ClosedUnderValidImp`. -/
@[simp, grind =] theorem closedUnderValidImp_iff (R : SetRel W W) (V : Atom → Set W)
    (K : Agent → EpistemicFormula Agent Atom → Set W) :
    ClosedUnderValidImp R V K ↔
      ∀ (i : Agent) (φ ψ : EpistemicFormula Agent Atom),
        (φ.imp ψ).Valid R V K → ((φ.knows i).imp (ψ.knows i)).Valid R V K := Iff.rfl

/-! ### Reflexivity Correspondence and Non-Reflexive Pathologies -/

/-- On any reflexive accessibility relation (`REFL`), `φ → ◇ φ` is valid for every formula `φ`. -/
theorem valid_imp_dia_of_refl (R : SetRel W W) (hrefl : ∀ w : W, (w, w) ∈ R)
    (V : Atom → Set W) (K : Agent → EpistemicFormula Agent Atom → Set W)
    (φ : EpistemicFormula Agent Atom) :
    (φ.imp φ.dia).Valid R V K :=
  fun w hφ ↦ ⟨w, hrefl w, hφ⟩

/-- Frame correspondence for reflexivity: when `Atom` is nonempty, an accessibility relation
`R : SetRel W W` is reflexive if and only if `φ → ◇ φ` is valid for every atomic valuation `V`,
epistemic valuation `K`, and formula `φ`. -/
theorem refl_iff_forall_valid_imp_dia [Nonempty Atom] (R : SetRel W W) :
    (∀ w : W, (w, w) ∈ R) ↔
      ∀ (V : Atom → Set W) (K : Agent → EpistemicFormula Agent Atom → Set W)
        (φ : EpistemicFormula Agent Atom),
        (φ.imp φ.dia).Valid R V K := by
  constructor
  · intro hrefl V K φ
    exact valid_imp_dia_of_refl R hrefl V K φ
  · intro hvalid w
    obtain ⟨p₀⟩ := ‹Nonempty Atom›
    let V : Atom → Set W := fun _ ↦ {w}
    let K : Agent → EpistemicFormula Agent Atom → Set W := fun _ _ ↦ ∅
    rcases hvalid V K (.var p₀) w (Set.mem_singleton w) with ⟨u, hwu, hu⟩
    rw [epistemicSatisfies_var, Set.mem_singleton_iff] at hu
    rwa [hu] at hwu

/-- Forced knowledge loss: if `(K_i φ) → ◇ (K_i φ)` fails at a world `w`, then agent `i` knows
`φ` at `w` yet fails to know `φ` in every accessible world (`K_i φ ∧ ¬ ◇ K_i φ`). -/
theorem forced_knowledge_loss_of_not_imp_dia {R : SetRel W W} {V : Atom → Set W}
    {K : Agent → EpistemicFormula Agent Atom → Set W} {w : W}
    {i : Agent} {φ : EpistemicFormula Agent Atom}
    (hfail : ¬ ((φ.knows i).imp (φ.knows i).dia).EpistemicSatisfies R V K w) :
    ((φ.knows i).and (φ.knows i).dia.neg).EpistemicSatisfies R V K w := by
  simp only [epistemicSatisfies_imp, not_imp] at hfail
  exact ⟨hfail.1, hfail.2⟩

/-- Forced knowledge acquisition: if `(¬ K_i φ) → ◇ (¬ K_i φ)` fails at a world `w`, then agent `i`
does not know `φ` at `w` yet necessarily knows `φ` in every accessible world
(`¬ K_i φ ∧ □ K_i φ`). -/
theorem forced_knowledge_gain_of_not_imp_dia {R : SetRel W W} {V : Atom → Set W}
    {K : Agent → EpistemicFormula Agent Atom → Set W} {w : W}
    {i : Agent} {φ : EpistemicFormula Agent Atom}
    (hfail : ¬ ((φ.knows i).neg.imp (φ.knows i).neg.dia).EpistemicSatisfies R V K w) :
    ((φ.knows i).neg.and (φ.knows i).box).EpistemicSatisfies R V K w := by
  simp only [epistemicSatisfies_imp, epistemicSatisfies_neg, epistemicSatisfies_dia, not_imp,
    not_exists, not_and, not_not] at hfail
  exact ⟨hfail.1, hfail.2⟩

/-! ### Fitch's Knowability Theorem and Unknowable Contradictions -/

/-- Under epistemic closure under model-valid implications, conjunctive epistemic continuity
(`¬ ◇ (K_i φ ∧ K_i (¬ K_i φ))`) implies Moorean epistemic continuity (`¬ ◇ K_i (φ ∧ ¬ K_i φ)`). -/
theorem satisfiesKContMoorean_of_satisfiesKContConj {R : SetRel W W} {V : Atom → Set W}
    {K : Agent → EpistemicFormula Agent Atom → Set W}
    (hclosed : ClosedUnderValidImp R V K) (hconj : SatisfiesKContConj R V K) :
    SatisfiesKContMoorean R V K := by
  have himp1 : ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
      ((φ.and (φ.knows i).neg).imp φ).Valid R V K := fun _ _ _ h ↦ h.1
  have himp2 : ∀ (i : Agent) (φ : EpistemicFormula Agent Atom),
      ((φ.and (φ.knows i).neg).imp (φ.knows i).neg).Valid R V K := fun _ _ _ h ↦ h.2
  intro i φ w ⟨u, hwu, hku⟩
  exact hconj i φ w ⟨u, hwu, hclosed i _ _ (himp1 i φ) u hku, hclosed i _ _ (himp2 i φ) u hku⟩

/-- Intuitionistic form of Fitch's knowability theorem (`FITCH`): if `(R, V, K)` satisfies `CONST`
(`ψ → ◇ K_i ψ`) and `KCONT` (`¬ ◇ K_i (ψ ∧ ¬ K_i ψ)`), then `φ → ¬¬ K_i φ` is valid. -/
theorem fitch_double_neg_knowability {R : SetRel W W} {V : Atom → Set W}
    {K : Agent → EpistemicFormula Agent Atom → Set W}
    (hconst : SatisfiesConst R V K) (hkcont : SatisfiesKContMoorean R V K)
    (i : Agent) (φ : EpistemicFormula Agent Atom) :
    (φ.imp (φ.knows i).neg.neg).Valid R V K := by
  intro w hφ hnki
  have hmoore : (φ.and (φ.knows i).neg).EpistemicSatisfies R V K w := ⟨hφ, hnki⟩
  have hdia : ((φ.and (φ.knows i).neg).knows i).dia.EpistemicSatisfies R V K w :=
    hconst i (φ.and (φ.knows i).neg) w hmoore
  exact hkcont i φ w hdia

/-- Classical form of Fitch's knowability theorem (`FITCH*`): if `(R, V, K)` satisfies `CONST` and
`KCONT`, then `φ → K_i φ` is valid. -/
theorem fitch_knowability {R : SetRel W W} {V : Atom → Set W}
    {K : Agent → EpistemicFormula Agent Atom → Set W}
    (hconst : SatisfiesConst R V K) (hkcont : SatisfiesKContMoorean R V K)
    (i : Agent) (φ : EpistemicFormula Agent Atom) :
    (φ.imp (φ.knows i)).Valid R V K := by
  intro w hφ
  by_contra hnki
  exact fitch_double_neg_knowability hconst hkcont i φ w hφ hnki

/-- Under `KCONT` and epistemic closure under valid implication, no contradiction `φ ∧ ¬ φ` can
possibly be known by any agent (`¬ ◇ K_i (φ ∧ ¬ φ)`). -/
theorem not_dia_knows_and_neg_of_kcont {R : SetRel W W} {V : Atom → Set W}
    {K : Agent → EpistemicFormula Agent Atom → Set W}
    (hkcont : SatisfiesKContMoorean R V K) (hclosed : ClosedUnderValidImp R V K)
    (i : Agent) (φ : EpistemicFormula Agent Atom) :
    ((φ.and φ.neg).knows i).dia.neg.Valid R V K := by
  have himp : ((φ.and φ.neg).imp (φ.and (φ.knows i).neg)).Valid R V K := by
    intro u hcontra
    exact ⟨hcontra.1, fun _ ↦ hcontra.2 hcontra.1⟩
  have hkimp : (((φ.and φ.neg).knows i).imp ((φ.and (φ.knows i).neg).knows i)).Valid R V K :=
    hclosed i _ _ himp
  intro w ⟨u, hwu, hku⟩
  exact hkcont i φ w ⟨u, hwu, hkimp u hku⟩

/-! ### Non-Vacuity and Separation Witnesses -/

private def omniscientTruthSet {Agent : Type u} {Atom : Type v} {W : Type w}
    (R : SetRel W W) (V : Atom → Set W) : EpistemicFormula Agent Atom → Set W
  | .var p => V p
  | .top => Set.univ
  | .bot => ∅
  | .neg φ => (omniscientTruthSet R V φ)ᶜ
  | .and φ ψ => omniscientTruthSet R V φ ∩ omniscientTruthSet R V ψ
  | .or φ ψ => omniscientTruthSet R V φ ∪ omniscientTruthSet R V ψ
  | .imp φ ψ => {w : W | w ∈ omniscientTruthSet R V φ → w ∈ omniscientTruthSet R V ψ}
  | .box φ => {w : W | ∀ u : W, (w, u) ∈ R → u ∈ omniscientTruthSet R V φ}
  | .dia φ => {w : W | ∃ u : W, (w, u) ∈ R ∧ u ∈ omniscientTruthSet R V φ}
  | .knows _ φ => omniscientTruthSet R V φ

private lemma satisfies_omniscient_iff {Agent : Type u} {Atom : Type v} {W : Type w}
    (R : SetRel W W) (V : Atom → Set W)
    (φ : EpistemicFormula Agent Atom) (w : W) :
    φ.EpistemicSatisfies R V (fun _ ↦ omniscientTruthSet R V) w ↔
      w ∈ omniscientTruthSet R V φ := by
  induction φ generalizing w with
  | var _ | top | bot => rfl
  | neg φ ih =>
    simp [EpistemicSatisfies, omniscientTruthSet, ih]
  | and φ ψ ih1 ih2 =>
    simp [EpistemicSatisfies, omniscientTruthSet, ih1, ih2]
  | or φ ψ ih1 ih2 =>
    simp [EpistemicSatisfies, omniscientTruthSet, ih1, ih2]
  | imp φ ψ ih1 ih2 =>
    simp [EpistemicSatisfies, omniscientTruthSet, ih1, ih2]
  | box φ ih =>
    simp only [EpistemicSatisfies, omniscientTruthSet, Set.mem_ofPred_eq]
    exact forall₂_congr fun u _ ↦ ih u
  | dia φ ih =>
    simp only [EpistemicSatisfies, omniscientTruthSet, Set.mem_ofPred_eq]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | knows _ φ _ => rfl

/-- Joint consistency witness on a nontrivial two-world carrier `Fin 2`: there exists an EMPL
structure `(R, V, K)` simultaneously satisfying reflexivity (`REFL`), `SatisfiesConst` (`CONST`),
`SatisfiesKContMoorean` (`KCONT`), `SatisfiesKContConj`, `SatisfiesDist` (`DIST`), and
`ClosedUnderValidImp`. -/
theorem exists_nontrivial_joint_valuation :
    ∃ (R : SetRel (Fin 2) (Fin 2)) (V : Atom → Set (Fin 2))
      (K : Agent → EpistemicFormula Agent Atom → Set (Fin 2)),
      (∀ w : Fin 2, (w, w) ∈ R) ∧
        SatisfiesConst R V K ∧ SatisfiesKContMoorean R V K ∧
        SatisfiesKContConj R V K ∧ SatisfiesDist R V K ∧ ClosedUnderValidImp R V K := by
  let R : SetRel (Fin 2) (Fin 2) := Set.univ
  let V : Atom → Set (Fin 2) := fun _ ↦ {0}
  let K : Agent → EpistemicFormula Agent Atom → Set (Fin 2) := fun _ ↦ omniscientTruthSet R V
  have hknows : ∀ (i : Agent) (φ : EpistemicFormula Agent Atom) (w : Fin 2),
      (φ.knows i).EpistemicSatisfies R V K w ↔ φ.EpistemicSatisfies R V K w := by
    intro i φ w
    rw [epistemicSatisfies_knows, satisfies_omniscient_iff]
  refine ⟨R, V, K, fun _ ↦ trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro i φ w hφ
    exact ⟨w, trivial, (hknows i φ w).mpr hφ⟩
  · intro i φ w ⟨u, _, hku⟩
    have hm := (hknows i (φ.and (φ.knows i).neg) u).mp hku
    exact hm.2 ((hknows i φ u).mpr hm.1)
  · intro i φ w ⟨u, _, hk1, hk2⟩
    have h2 := (hknows i (φ.knows i).neg u).mp hk2
    exact h2 hk1
  · intro i α β w ⟨hkα, hkβ⟩
    exact (hknows i (α.and β) w).mpr ⟨(hknows i α w).mp hkα, (hknows i β w).mp hkβ⟩
  · intro i φ ψ himp w hkφ
    exact (hknows i ψ w).mpr (himp w ((hknows i φ w).mp hkφ))

/-- Separation witness showing that reflexivity (`REFL`) is not automatic in EMPL structures:
on `Fin 2`, there exist an irreflexive structure `(R, V, K)`, a formula `φ`, and a world `w`
falsifying `φ → ◇ φ` at `w` (witnessed by `p₀ → ◇ p₀` at world `0`).
-/
theorem exists_nonreflexive_valuation [Nonempty Atom] :
    ∃ (R : SetRel (Fin 2) (Fin 2)) (V : Atom → Set (Fin 2))
      (K : Agent → EpistemicFormula Agent Atom → Set (Fin 2))
      (φ : EpistemicFormula Agent Atom) (w : Fin 2),
      ¬ (∀ u : Fin 2, (u, u) ∈ R) ∧ ¬ (φ.imp φ.dia).EpistemicSatisfies R V K w := by
  obtain ⟨p₀⟩ := ‹Nonempty Atom›
  let R : SetRel (Fin 2) (Fin 2) := {p : Fin 2 × Fin 2 | p.1 ≠ p.2}
  let V : Atom → Set (Fin 2) := fun _ ↦ {0}
  let K : Agent → EpistemicFormula Agent Atom → Set (Fin 2) := fun _ _ ↦ ∅
  refine ⟨R, V, K, .var p₀, 0, fun hrefl ↦ hrefl 0 rfl, ?_⟩
  intro himp
  obtain ⟨u, h0u, hu⟩ := himp (Set.mem_singleton 0)
  rw [epistemicSatisfies_var, Set.mem_singleton_iff] at hu
  exact h0u hu.symm

end EpistemicFormula

end ModalLogic
