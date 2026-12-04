module

public import Mathlib.Order.FixedPoints

/-!
# Constrained Horn Clauses and Least-Model Semantics

Defines predicate interpretations, ground atoms, definite constrained Horn clauses, constrained
goals (clauses with head `false`), the immediate-consequence operator `T_P`, and the Knaster--Tarski
least model `M(P) = lfp(T_P)` over an arbitrary predicate signature `(Pred, Arg)` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.CHC.Signature`: a signature pairing a type of predicate symbols with their argument
  types.
- `PaperLib.CHC.Interp`: predicate interpretations over a signature, carrying the pointwise
  `CompleteLattice` order from Mathlib.
- `PaperLib.CHC.Atom`, `PaperLib.CHC.Interp.SatisfiesAtom`: ground atoms and atomic satisfaction.
- `PaperLib.CHC.DefiniteClause`, `PaperLib.CHC.Goal`: definite constrained Horn clauses and
  constrained goals with `Set Env` constraint predicates.
- `PaperLib.CHC.DefiniteClause.Models`, `PaperLib.CHC.Goal.Models`, `PaperLib.CHC.Program`,
  `PaperLib.CHC.Program.Models`, `PaperLib.CHC.IsSatisfiable`: satisfaction of clauses, definite
  programs, and systems of definite clauses with constrained goals.
- `PaperLib.CHC.Program.immediateConsequenceFun`, `PaperLib.CHC.Program.immediateConsequence`,
  `PaperLib.CHC.Program.leastModel`: the monotone immediate-consequence operator `T_P` and the
  least model `M(P) = OrderHom.lfp (T_P)`.

## Main results

- `PaperLib.CHC.Program.models_iff_immediateConsequence_le`,
  `PaperLib.CHC.Program.models_top`, `PaperLib.CHC.Program.leastModel_models`,
  `PaperLib.CHC.Program.leastModel_le_of_models`, `PaperLib.CHC.Program.leastModel_mono`,
  `PaperLib.CHC.Goal.models_of_le`, `PaperLib.CHC.isSatisfiable_iff_leastModel_models_goals`,
  `PaperLib.CHC.Program.isSatisfiable_empty_goals`: fundamental least-model and satisfiability
  theorems.

## References

- E. De Angelis, F. Fioravanti, A. Pettorossi, and M. Proietti, *Verifying Catamorphism-Based
  Contracts using Constrained Horn Clauses*, Theory and Practice of Logic Programming (2022),
  `doi:10.1017/s1471068422000175`.
- A. Komuravelli, N. Bjørner, A. Gurfinkel, and K. L. McMillan, *Compositional verification of
  procedural programs using horn clauses over integers and arrays*, FMCAD (2015),
  `doi:10.1109/fmcad.2015.7542257`.
- H. Unno, S. Torii, and H. Sakamoto, *Automating Induction for Solving Horn Clauses*, CAV / LNCS
  (2017), `doi:10.1007/978-3-319-63390-9_30`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), `doi:10.1017/cbo9780511809088`.

## Tags

constrained horn clauses, least fixed point, immediate consequence, program verification
-/

public section

namespace PaperLib.CHC

universe u v w

/-- A constrained Horn clause predicate signature, specifying a type of predicate symbols `Pred`
and, for each predicate symbol `p : Pred`, the domain `Arg p` of its argument tuples. -/
structure Signature where
  /-- The type of predicate symbols. -/
  Pred : Type u
  /-- The argument tuple type for each predicate symbol. -/
  Arg : Pred → Type v

/-- A predicate interpretation over a signature `sig` assigns to each predicate symbol `p` a
relation on `sig.Arg p`. -/
abbrev Interp (sig : Signature.{u, v}) : Type (max u v) :=
  ∀ p : sig.Pred, sig.Arg p → Prop

/-- A ground atom over a signature `sig`, pairing a predicate symbol `p` with a tuple
`x : sig.Arg p`. -/
@[ext]
structure Atom (sig : Signature.{u, v}) where
  /-- The predicate symbol of the atom. -/
  pred : sig.Pred
  /-- The argument tuple of the atom. -/
  arg : sig.Arg pred

/-- Satisfaction of a ground atom `a` in a predicate interpretation `I`. -/
@[expose]
def Interp.SatisfiesAtom {sig : Signature.{u, v}} (I : Interp sig) (a : Atom sig) : Prop :=
  I a.pred a.arg

/-- Characterization of ground-atom satisfaction in a predicate interpretation `I`. -/
@[grind =]
theorem Interp.satisfiesAtom_iff {sig : Signature.{u, v}} (I : Interp sig) (a : Atom sig) :
    I.SatisfiesAtom a ↔ I a.pred a.arg :=
  Iff.rfl

/-- Satisfaction of a constructed atom `⟨p, x⟩` reduces to `I p x`. -/
@[grind =]
theorem Interp.satisfiesAtom_mk {sig : Signature.{u, v}} (I : Interp sig) (p : sig.Pred)
    (x : sig.Arg p) : I.SatisfiesAtom ⟨p, x⟩ ↔ I p x :=
  Iff.rfl

/-- Atomic satisfaction is monotone in the predicate interpretation. -/
theorem Interp.SatisfiesAtom.mono {sig : Signature.{u, v}} {I J : Interp sig} (hIJ : I ≤ J)
    {a : Atom sig} (h : I.SatisfiesAtom a) : J.SatisfiesAtom a :=
  hIJ a.pred a.arg h

/-- A definite constrained Horn clause over a signature `sig`, parameterized by a
variable-assignment type `Env`, a constraint set `constraint`, a finite list of body atoms
`body`, and a head atom `head`. -/
structure DefiniteClause (sig : Signature.{u, v}) where
  /-- The type of variable assignments (valuations) for the clause variables. -/
  Env : Type w
  /-- The set of variable assignments satisfying the background constraint. -/
  constraint : Set Env
  /-- The finite list of body atoms for each variable assignment. -/
  body : Env → List (Atom sig)
  /-- The head atom for each variable assignment. -/
  head : Env → Atom sig

/-- A predicate interpretation `I` models a definite clause `C` if, for every variable assignment
satisfying `C.constraint` and every atom in `C.body`, `I` satisfies `C.head`. -/
@[expose]
def DefiniteClause.Models {sig : Signature.{u, v}} (I : Interp sig)
    (C : DefiniteClause.{u, v, w} sig) : Prop :=
  ∀ σ : C.Env, σ ∈ C.constraint → (∀ a ∈ C.body σ, I.SatisfiesAtom a) → I.SatisfiesAtom (C.head σ)

/-- Characterization of when an interpretation `I` models a definite clause `C`. -/
@[grind =]
theorem DefiniteClause.models_iff {sig : Signature.{u, v}} (I : Interp sig)
    (C : DefiniteClause.{u, v, w} sig) :
    C.Models I ↔
      ∀ σ : C.Env, σ ∈ C.constraint → (∀ a ∈ C.body σ, I.SatisfiesAtom a) →
        I.SatisfiesAtom (C.head σ) :=
  Iff.rfl

/-- A constrained goal (clause with head `false`) over a signature `sig`, consisting of a
variable-assignment type `Env`, a background constraint set `constraint`, and a finite list of body
atoms `body`. -/
structure Goal (sig : Signature.{u, v}) where
  /-- The type of variable assignments for the goal variables. -/
  Env : Type w
  /-- The set of variable assignments satisfying the background constraint. -/
  constraint : Set Env
  /-- The finite list of body atoms for each variable assignment. -/
  body : Env → List (Atom sig)

/-- A predicate interpretation `I` models a constrained goal `G` if no variable assignment
satisfies both `G.constraint` and all atoms in `G.body`. -/
@[expose]
def Goal.Models {sig : Signature.{u, v}} (I : Interp sig) (G : Goal.{u, v, w} sig) : Prop :=
  ∀ σ : G.Env, σ ∈ G.constraint → (∀ a ∈ G.body σ, I.SatisfiesAtom a) → False

/-- Characterization of when an interpretation `I` models a constrained goal `G`. -/
@[grind =]
theorem Goal.models_iff {sig : Signature.{u, v}} (I : Interp sig) (G : Goal.{u, v, w} sig) :
    G.Models I ↔
      ∀ σ : G.Env, σ ∈ G.constraint → (∀ a ∈ G.body σ, I.SatisfiesAtom a) → False :=
  Iff.rfl

/-- Constrained goals are downward-closed with respect to the pointwise order on
interpretations. -/
theorem Goal.models_of_le {sig : Signature.{u, v}} {I J : Interp sig} (hIJ : I ≤ J)
    {G : Goal.{u, v, w} sig} (hJ : G.Models J) : G.Models I :=
  fun σ hφ hbody ↦ hJ σ hφ fun a ha ↦ (hbody a ha).mono hIJ

/-- A definite constrained Horn clause program is a set of definite clauses over `sig`. -/
abbrev Program (sig : Signature.{u, v}) : Type (max u v (w + 1)) :=
  Set (DefiniteClause.{u, v, w} sig)

/-- An interpretation `I` models a definite program `P` if `I` models every clause in `P`. -/
@[expose]
def Program.Models {sig : Signature.{u, v}} (I : Interp sig) (P : Program.{u, v, w} sig) : Prop :=
  ∀ C ∈ P, C.Models I

/-- Characterization of when an interpretation `I` models a definite program `P`. -/
@[grind =]
theorem Program.models_iff {sig : Signature.{u, v}} (I : Interp sig) (P : Program.{u, v, w} sig) :
    P.Models I ↔ ∀ C ∈ P, C.Models I :=
  Iff.rfl

/-- Models of a larger program are models of every subprogram. -/
theorem Program.Models.mono {sig : Signature.{u, v}} {I : Interp sig}
    {P₁ P₂ : Program.{u, v, w} sig} (hsub : P₁ ⊆ P₂) (h₂ : P₂.Models I) : P₁.Models I :=
  fun C hC ↦ h₂ C (hsub hC)

/-- A system consisting of a definite CHC program `P` and a set of constrained goals `G` is
satisfiable if there exists a predicate interpretation modeling `P` and every goal in `G`. -/
@[expose]
def IsSatisfiable {sig : Signature.{u, v}} (P : Program.{u, v, w} sig)
    (G : Set (Goal.{u, v, w} sig)) : Prop :=
  ∃ I : Interp sig, P.Models I ∧ ∀ g ∈ G, g.Models I

/-- Characterization of satisfiability of a CHC system `(P, G)`. -/
@[grind =]
theorem isSatisfiable_iff {sig : Signature.{u, v}} (P : Program.{u, v, w} sig)
    (G : Set (Goal.{u, v, w} sig)) :
    IsSatisfiable P G ↔ ∃ I : Interp sig, P.Models I ∧ ∀ g ∈ G, g.Models I :=
  Iff.rfl

/-- One-step immediate-consequence relation for a definite CHC program `P`. -/
@[expose]
def Program.immediateConsequenceFun {sig : Signature.{u, v}} (P : Program.{u, v, w} sig)
    (I : Interp sig) : Interp sig :=
  fun p x ↦ ∃ C ∈ P, ∃ σ : C.Env,
    σ ∈ C.constraint ∧ (∀ a ∈ C.body σ, I.SatisfiesAtom a) ∧ C.head σ = ⟨p, x⟩

/-- The immediate-consequence operator `T_P` as a bundled monotone map on the complete lattice of
predicate interpretations. -/
@[expose]
def Program.immediateConsequence {sig : Signature.{u, v}} (P : Program.{u, v, w} sig) :
    Interp sig →o Interp sig where
  toFun := P.immediateConsequenceFun
  monotone' _ _ hIJ _ _ := fun ⟨C, hC, σ, hφ, hbody, hhead⟩ ↦
    ⟨C, hC, σ, hφ, fun a ha ↦ (hbody a ha).mono hIJ, hhead⟩

/-- Evaluation characterization of the immediate-consequence operator `T_P`. -/
@[grind =]
theorem Program.immediateConsequence_apply {sig : Signature.{u, v}} (P : Program.{u, v, w} sig)
    (I : Interp sig) (p : sig.Pred) (x : sig.Arg p) :
    P.immediateConsequence I p x ↔
      ∃ C ∈ P, ∃ σ : C.Env,
        σ ∈ C.constraint ∧ (∀ a ∈ C.body σ, I.SatisfiesAtom a) ∧ C.head σ = ⟨p, x⟩ :=
  Iff.rfl

/-- An interpretation `I` models a definite program `P` if and only if `I` is a pre-fixed point
of the immediate-consequence operator `T_P`. -/
theorem Program.models_iff_immediateConsequence_le {sig : Signature.{u, v}}
    (P : Program.{u, v, w} sig) (I : Interp sig) :
    P.Models I ↔ P.immediateConsequence I ≤ I := by
  constructor
  · intro hI p x ⟨C, hC, σ, hφ, hbody, hhead⟩
    have hsat : I.SatisfiesAtom (C.head σ) := hI C hC σ hφ hbody
    rw [hhead] at hsat
    exact hsat
  · intro hle C hC σ hφ hbody
    exact hle (C.head σ).pred (C.head σ).arg ⟨C, hC, σ, hφ, hbody, rfl⟩

/-- The top interpretation `⊤` models every definite CHC program `P`. -/
theorem Program.models_top {sig : Signature.{u, v}} (P : Program.{u, v, w} sig) :
    P.Models (⊤ : Interp sig) :=
  fun _ _ _ _ _ ↦ trivial

/-- The least model `M(P)` of a definite CHC program `P`, defined as the Knaster--Tarski least
fixed point of the immediate-consequence operator `T_P`. -/
@[expose]
def Program.leastModel {sig : Signature.{u, v}} (P : Program.{u, v, w} sig) : Interp sig :=
  OrderHom.lfp P.immediateConsequence

/-- Unfolding lemma for `PaperLib.CHC.Program.leastModel`. -/
theorem Program.leastModel_def {sig : Signature.{u, v}} (P : Program.{u, v, w} sig) :
    P.leastModel = OrderHom.lfp P.immediateConsequence :=
  rfl

/-- The least model `M(P)` is a fixed point of the immediate-consequence operator `T_P`. -/
@[simp]
theorem Program.immediateConsequence_leastModel {sig : Signature.{u, v}}
    (P : Program.{u, v, w} sig) :
    P.immediateConsequence P.leastModel = P.leastModel :=
  OrderHom.map_lfp P.immediateConsequence

/-- The least model `M(P)` models `P`. -/
theorem Program.leastModel_models {sig : Signature.{u, v}} (P : Program.{u, v, w} sig) :
    P.Models P.leastModel :=
  (P.models_iff_immediateConsequence_le P.leastModel).2
    P.immediateConsequence_leastModel.le

/-- The least model `M(P)` is below every model `I` of `P`. -/
theorem Program.leastModel_le_of_models {sig : Signature.{u, v}} (P : Program.{u, v, w} sig)
    {I : Interp sig} (hI : P.Models I) : P.leastModel ≤ I :=
  OrderHom.lfp_le P.immediateConsequence
    ((P.models_iff_immediateConsequence_le I).1 hI)

/-- Least models are monotone with respect to program inclusion: if `P₁ ⊆ P₂` then
`M(P₁) ≤ M(P₂)`. -/
@[gcongr]
theorem Program.leastModel_mono {sig : Signature.{u, v}}
    {P₁ P₂ : Program.{u, v, w} sig} (hsub : P₁ ⊆ P₂) :
    P₁.leastModel ≤ P₂.leastModel :=
  P₁.leastModel_le_of_models (P₂.leastModel_models.mono hsub)

/-- A definite CHC system `P ∪ G` is satisfiable if and only if the least model `M(P)` models
every constrained goal in `G`. -/
theorem isSatisfiable_iff_leastModel_models_goals {sig : Signature.{u, v}}
    (P : Program.{u, v, w} sig) (G : Set (Goal.{u, v, w} sig)) :
    IsSatisfiable P G ↔ ∀ g ∈ G, g.Models P.leastModel := by
  constructor
  · rintro ⟨I, hP, hG⟩ g hg
    exact Goal.models_of_le (P.leastModel_le_of_models hP) (hG g hg)
  · intro hG
    exact ⟨P.leastModel, P.leastModel_models, hG⟩

/-- Every definite CHC program with no constrained goals is satisfiable. -/
theorem Program.isSatisfiable_empty_goals {sig : Signature.{u, v}}
    (P : Program.{u, v, w} sig) : IsSatisfiable P (∅ : Set (Goal.{u, v, w} sig)) :=
  ⟨P.leastModel, P.leastModel_models, fun _ h ↦ False.elim h⟩

end PaperLib.CHC
