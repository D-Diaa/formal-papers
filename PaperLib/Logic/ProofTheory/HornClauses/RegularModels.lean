module

public import PaperLib.Computability.Automata.TreeAutomata.DiffApprox
public import PaperLib.Logic.ProofTheory.HornClauses.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Regular Herbrand Models and State-Space Abstraction for Constrained Horn Clauses

This module connects multi-sorted Constrained Horn Clauses
(`PaperLib.Logic.ProofTheory.HornClauses.Basic`) with bottom-up deterministic relational tree
automata (`PaperLib.Computability.Automata.TreeAutomata.DiffApprox`), establishing:

- Regular Herbrand interpretations (`PaperLib.HornClauses.IsRegularHerbrandInterp`) and `N`-state
  regular Herbrand interpretations (`PaperLib.HornClauses.IsBoundedRegularHerbrandInterp`);
- Abstract state-space satisfaction of CHCs (`PaperLib.HornClauses.PredAtom.AbstractHoldsIn`,
  `PaperLib.HornClauses.BodyLit.AbstractHoldsIn`, `PaperLib.HornClauses.HornClause.AbstractHoldsIn`,
  `PaperLib.HornClauses.HornClause.ReachableAbstractHoldsIn`), where equality constraints are
  abstracted by state equality and disequality constraints are abstracted by
  `PaperLib.FirstOrder.MSLanguage.TreeAutomaton.DiffApprox`;
- Soundness of state-space abstraction
  (`PaperLib.HornClauses.herbrandInterp_models_of_reachableAbstract`,
  `PaperLib.HornClauses.herbrandInterp_models_of_abstract`) and over-approximation soundness for
  negative safety clauses (`PaperLib.HornClauses.models_negative_of_abstract`);
- Exactness on pure (equality-free and disequality-free) CHCs over reachable state assignments
  (`PaperLib.HornClauses.HornClause.holdsIn_herbrandInterp_iff_reachableAbstract`);
- Failure of naive state-disequality abstraction
  (`PaperLib.HornClauses.exists_naive_diseq_unsound`);
- Symmetry invariance under state relabelling
  (`PaperLib.HornClauses.HornClause.abstractHoldsIn_reindex_iff`);
- Semi-completeness of iterative state-bound search for pure CHCs
  (`PaperLib.HornClauses.exists_regular_model_iff_exists_bounded_abstract`).

## Main definitions

- `PaperLib.HornClauses.toHerbrandInterp`: Herbrand interpretation recognized by a relational
  tree automaton.
- `PaperLib.HornClauses.IsRegularHerbrandInterp`,
  `PaperLib.HornClauses.IsBoundedRegularHerbrandInterp`: regular and `N`-state regular Herbrand
  interpretations.
- `PaperLib.HornClauses.PredAtom.AbstractHoldsIn`, `PaperLib.HornClauses.BodyLit.IsPure`,
  `PaperLib.HornClauses.BodyLit.AbstractHoldsIn`, `PaperLib.HornClauses.DefiniteClause.IsPure`,
  `PaperLib.HornClauses.DefiniteClause.AbstractHoldsIn`,
  `PaperLib.HornClauses.DefiniteClause.ReachableAbstractHoldsIn`,
  `PaperLib.HornClauses.NegativeClause.IsPure`,
  `PaperLib.HornClauses.NegativeClause.AbstractHoldsIn`,
  `PaperLib.HornClauses.NegativeClause.ReachableAbstractHoldsIn`,
  `PaperLib.HornClauses.HornClause.IsPure`, `PaperLib.HornClauses.HornClause.AbstractHoldsIn`,
  `PaperLib.HornClauses.HornClause.ReachableAbstractHoldsIn`: purity and abstract state-space
  satisfaction over all state assignments or reachable state assignments.
- `PaperLib.HornClauses.natUnaryPredLang`: single-sorted unary natural-number signature with a
  unary predicate for the naive state-disequality counterexample.

## Main results

- `PaperLib.HornClauses.herbrandInterp_models_of_reachableAbstract`,
  `PaperLib.HornClauses.herbrandInterp_models_of_abstract`,
  `PaperLib.HornClauses.models_negative_of_abstract`: soundness of the state-space abstraction and
  over-approximation soundness for negative clauses in the least Herbrand model.
- `PaperLib.HornClauses.HornClause.holdsIn_herbrandInterp_iff_reachableAbstract`: exactness for
  pure CHCs over reachable state assignments.
- `PaperLib.HornClauses.exists_naive_diseq_unsound`: concrete witness showing that encoding term
  disequality by state disequality is unsound.
- `PaperLib.HornClauses.HornClause.abstractHoldsIn_reindex_iff`: invariance of abstract clause
  satisfaction under sort-indexed state relabelling.
- `PaperLib.HornClauses.exists_regular_model_iff_exists_bounded_abstract`: semi-completeness of
  iterative state-bound search for pure CHCs over finitely many sorts.

## Implementation notes

- Builds on `PaperLib.Logic.ProofTheory.HornClauses.Basic` and
  `PaperLib.Computability.Automata.TreeAutomata.DiffApprox` using only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- `toHerbrandInterp` and its soundness theorems live directly in `PaperLib.HornClauses` so that
  `PaperLib.FirstOrder.MSLanguage.RelTreeAutomaton` is not shadowed inside the namespace.

## References

- Ferenc Gécseg, *Tree automata*, arXiv:1509.06233 (1984).
- Michael O. Rabin, *Decidability of second-order theories and automata on infinite trees*,
  Transactions of the American Mathematical Society 141 (1969), 1–35,
  doi:10.1090/s0002-9947-1969-0246760-1.
- Anvesh Komuravelli, Nikolaj Bjørner, Arie Gurfinkel, and Kenneth L. McMillan,
  *Compositional verification of procedural programs using horn clauses over integers and arrays*,
  Formal Methods in Computer-Aided Design (FMCAD), 2015, doi:10.1109/fmcad.2015.7542257.
- Hiroshi Unno, Sho Torii, and Hiroki Sakamoto,
  *Automating Induction for Solving Horn Clauses*, Computer Aided Verification (CAV), 2017,
  doi:10.1007/978-3-319-63390-9_30.

## Tags

Constrained Horn Clauses, Herbrand interpretations, tree automata, state-space abstraction
-/

public section

namespace PaperLib.HornClauses

open _root_.FirstOrder
open _root_.FirstOrder.MSLanguage hiding Equiv
open PaperLib.FirstOrder.MSLanguage

universe u v w w₁ w₂ z

section RegularModels

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {Q : S → Type w₁} {Q' : S → Type w₂}

/-- Herbrand interpretation recognized by a relational tree automaton `A`. -/
@[expose] def toHerbrandInterp (A : RelTreeAutomaton L Q) : HerbrandInterp L where
  rel R := A.herbrandRel R

/-- Definitional unfolding of `toHerbrandInterp`. -/
lemma toHerbrandInterp_def (A : RelTreeAutomaton L Q) :
    toHerbrandInterp A = ⟨fun R ↦ A.herbrandRel R⟩ := rfl

/-- Relation interpretation of `toHerbrandInterp A` coincides with `A.herbrandRel`. -/
@[simp, grind =] lemma toHerbrandInterp_rel (A : RelTreeAutomaton L Q) {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) :
    (toHerbrandInterp A).rel R = A.herbrandRel R := rfl

/-- State relabelling preserves `toHerbrandInterp` identically. -/
@[simp, grind =] theorem toHerbrandInterp_reindex (A : RelTreeAutomaton L Q)
    (π : ∀ s, Q s ≃ Q' s) :
    toHerbrandInterp (A.reindex π) = toHerbrandInterp A := by
  ext n σ R ts
  simp only [toHerbrandInterp_rel, RelTreeAutomaton.herbrandRel_reindex]

/-- Restricting to reachable states preserves `toHerbrandInterp` identically. -/
@[simp, grind =] theorem toHerbrandInterp_restrictReachable (A : RelTreeAutomaton L Q) :
    toHerbrandInterp A.restrictReachable = toHerbrandInterp A := by
  ext n σ R ts
  simp only [toHerbrandInterp_rel, RelTreeAutomaton.herbrandRel_restrictReachable]

/-- A Herbrand interpretation `I` is regular if it is recognized by some finite-state relational
bottom-up deterministic tree automaton over `L` (with `Q s : Type 0` finite for every sort `s`). -/
@[expose] def IsRegularHerbrandInterp (I : HerbrandInterp L) : Prop :=
  ∃ (Q : S → Type) (_ : ∀ s, Finite (Q s)) (A : RelTreeAutomaton L Q),
    toHerbrandInterp A = I

/-- Characterization of `IsRegularHerbrandInterp`. -/
lemma isRegularHerbrandInterp_iff {I : HerbrandInterp L} :
    IsRegularHerbrandInterp I ↔
      ∃ (Q : S → Type) (_ : ∀ s, Finite (Q s)) (A : RelTreeAutomaton L Q),
        toHerbrandInterp A = I := Iff.rfl

/-- A Herbrand interpretation `I` is `N`-state regular (per sort) if it is recognized by a
relational tree automaton whose state carrier at every sort `s` embeds into `Fin N` (equivalently,
has cardinality `≤ N`). -/
@[expose] def IsBoundedRegularHerbrandInterp (N : ℕ) (I : HerbrandInterp L) : Prop :=
  ∃ (Q : S → Type) (_ : ∀ s, Fintype (Q s)) (_ : ∀ s, Fintype.card (Q s) ≤ N)
    (A : RelTreeAutomaton L Q), toHerbrandInterp A = I

/-- Every `N`-state regular Herbrand interpretation is regular. -/
theorem IsBoundedRegularHerbrandInterp.isRegular {N : ℕ} {I : HerbrandInterp L}
    (h : IsBoundedRegularHerbrandInterp N I) : IsRegularHerbrandInterp I := by
  rcases h with ⟨Q, hfin, _, A, rfl⟩
  exact ⟨Q, fun s ↦ @Finite.of_fintype _ (hfin s), A, rfl⟩

namespace PredAtom

/-- Abstract state-space satisfaction of a predicate atom under a relational tree automaton `A` and
state assignment `ρ : ∀ s, α s → Q s`. -/
@[expose] def AbstractHoldsIn {α : S → Type z} (a : PredAtom L α) (A : RelTreeAutomaton L Q)
    (ρ : ∀ s, α s → Q s) : Prop :=
  (fun i ↦ A.toAutomaton.evalTerm ρ (a.args i)) ∈ A.rel a.rel

/-- Characterization of `PredAtom.AbstractHoldsIn`. -/
@[simp, grind =] lemma abstractHoldsIn_iff {α : S → Type z} (a : PredAtom L α)
    (A : RelTreeAutomaton L Q) (ρ : ∀ s, α s → Q s) :
    a.AbstractHoldsIn A ρ ↔ (fun i ↦ A.toAutomaton.evalTerm ρ (a.args i)) ∈ A.rel a.rel := Iff.rfl

/-- Concrete satisfaction of a predicate atom in `toHerbrandInterp A` under ground valuation `θ`
is equivalent to abstract satisfaction under `A.toAutomaton.run ∘ θ`. -/
theorem holdsIn_toHerbrandInterp_iff {α : S → Type z} (a : PredAtom L α)
    (A : RelTreeAutomaton L Q) (θ : ∀ ⦃s⦄, α s → GroundTerm L s) :
    a.HoldsIn (toHerbrandInterp A) θ ↔
      a.AbstractHoldsIn A (fun _ x ↦ A.toAutomaton.run (θ x)) := by
  simp only [PredAtom.holdsIn_iff, toHerbrandInterp_rel,
    RelTreeAutomaton.mem_herbrandRel_iff, TreeAutomaton.run_subst, abstractHoldsIn_iff]

/-- Abstract predicate satisfaction is invariant under state relabelling. -/
theorem abstractHoldsIn_reindex_iff {α : S → Type z} (a : PredAtom L α)
    (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) (ρ : ∀ s, α s → Q s) :
    a.AbstractHoldsIn (A.reindex π) (fun s x ↦ π s (ρ s x)) ↔ a.AbstractHoldsIn A ρ := by
  simp only [abstractHoldsIn_iff, RelTreeAutomaton.reindex_toAutomaton,
    RelTreeAutomaton.mem_reindex_rel_iff, TreeAutomaton.evalTerm_reindex,
    Equiv.symm_apply_apply]

end PredAtom

namespace BodyLit

/-- A body literal is pure if it is a predicate atom (no equality or disequality constraint). -/
@[expose] def IsPure {α : S → Type z} : BodyLit L α → Prop
  | .pred _ => True
  | .eq _ _ => False
  | .neq _ _ => False

/-- Abstract state-space satisfaction of a body literal under `(A, ρ)`: predicate atoms evaluate
in `A.rel`, equalities become state equalities, and disequalities become `DiffApprox`. -/
@[expose] def AbstractHoldsIn {α : S → Type z} :
    BodyLit L α → RelTreeAutomaton L Q → (∀ s, α s → Q s) → Prop
  | .pred a, A, ρ => a.AbstractHoldsIn A ρ
  | .eq t₁ t₂, A, ρ => A.toAutomaton.evalTerm ρ t₁ = A.toAutomaton.evalTerm ρ t₂
  | .neq t₁ t₂, A, ρ => A.toAutomaton.DiffApprox
      (A.toAutomaton.evalTerm ρ t₁) (A.toAutomaton.evalTerm ρ t₂)

/-- Abstract satisfaction of a predicate body literal. -/
@[simp, grind =] lemma abstractHoldsIn_pred {α : S → Type z} (a : PredAtom L α)
    (A : RelTreeAutomaton L Q) (ρ : ∀ s, α s → Q s) :
    (BodyLit.pred a).AbstractHoldsIn A ρ ↔ a.AbstractHoldsIn A ρ := Iff.rfl

/-- Abstract satisfaction of an equality body literal. -/
@[simp, grind =] lemma abstractHoldsIn_eq {α : S → Type z} {s : S} (t₁ t₂ : L.MSTerm α s)
    (A : RelTreeAutomaton L Q) (ρ : ∀ s', α s' → Q s') :
    (BodyLit.eq t₁ t₂).AbstractHoldsIn A ρ ↔
      A.toAutomaton.evalTerm ρ t₁ = A.toAutomaton.evalTerm ρ t₂ := Iff.rfl

/-- Abstract satisfaction of a disequality body literal. -/
@[simp, grind =] lemma abstractHoldsIn_neq {α : S → Type z} {s : S} (t₁ t₂ : L.MSTerm α s)
    (A : RelTreeAutomaton L Q) (ρ : ∀ s', α s' → Q s') :
    (BodyLit.neq t₁ t₂).AbstractHoldsIn A ρ ↔
      A.toAutomaton.DiffApprox (A.toAutomaton.evalTerm ρ t₁) (A.toAutomaton.evalTerm ρ t₂) :=
  Iff.rfl

/-- Over-approximation soundness for body literals: concrete satisfaction in `toHerbrandInterp A`
under `θ` implies abstract satisfaction under `A.toAutomaton.run ∘ θ`. -/
theorem abstractHoldsIn_of_holdsIn {α : S → Type z} {lit : BodyLit L α}
    (A : RelTreeAutomaton L Q) (θ : ∀ ⦃s⦄, α s → GroundTerm L s)
    (h : lit.HoldsIn (toHerbrandInterp A) θ) :
    lit.AbstractHoldsIn A (fun _ x ↦ A.toAutomaton.run (θ x)) := by
  cases lit with
  | pred a =>
    rw [holdsIn_pred] at h
    exact (a.holdsIn_toHerbrandInterp_iff A θ).mp h
  | eq t₁ t₂ =>
    simp only [holdsIn_eq] at h
    simp only [abstractHoldsIn_eq, ← TreeAutomaton.run_subst, h]
  | neq t₁ t₂ =>
    simp only [holdsIn_neq] at h
    simp only [abstractHoldsIn_neq, ← TreeAutomaton.run_subst]
    exact A.toAutomaton.diffApprox_of_ne h

/-- For pure predicate literals, concrete and abstract satisfaction coincide. -/
theorem holdsIn_toHerbrandInterp_iff_of_isPure {α : S → Type z} {lit : BodyLit L α}
    (hpure : lit.IsPure) (A : RelTreeAutomaton L Q) (θ : ∀ ⦃s⦄, α s → GroundTerm L s) :
    lit.HoldsIn (toHerbrandInterp A) θ ↔
      lit.AbstractHoldsIn A (fun _ x ↦ A.toAutomaton.run (θ x)) := by
  cases lit with
  | pred a =>
    simp only [holdsIn_pred, abstractHoldsIn_pred]
    exact a.holdsIn_toHerbrandInterp_iff A θ
  | eq _ _ => exact False.elim hpure
  | neq _ _ => exact False.elim hpure

/-- Abstract body literal satisfaction is invariant under state relabelling. -/
@[simp] theorem abstractHoldsIn_reindex_iff {α : S → Type z} (lit : BodyLit L α)
    (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) (ρ : ∀ s, α s → Q s) :
    lit.AbstractHoldsIn (A.reindex π) (fun s x ↦ π s (ρ s x)) ↔ lit.AbstractHoldsIn A ρ := by
  cases lit with
  | pred a => exact a.abstractHoldsIn_reindex_iff A π ρ
  | eq t₁ t₂ =>
    simp only [abstractHoldsIn_eq, RelTreeAutomaton.reindex_toAutomaton,
      TreeAutomaton.evalTerm_reindex, EmbeddingLike.apply_eq_iff_eq]
  | neq t₁ t₂ =>
    simp only [abstractHoldsIn_neq, RelTreeAutomaton.reindex_toAutomaton,
      TreeAutomaton.evalTerm_reindex, TreeAutomaton.diffApprox_reindex_iff]

end BodyLit

namespace DefiniteClause

/-- A definite clause is pure if every literal in its body is a predicate atom. -/
@[expose] def IsPure {α : S → Type z} (c : DefiniteClause L α) : Prop :=
  ∀ lit ∈ c.body, lit.IsPure

/-- Abstract satisfaction of a definite clause over all state assignments. -/
@[expose] def AbstractHoldsIn {α : S → Type z} (c : DefiniteClause L α)
    (A : RelTreeAutomaton L Q) : Prop :=
  ∀ ρ : ∀ s, α s → Q s, (∀ lit ∈ c.body, lit.AbstractHoldsIn A ρ) → c.head.AbstractHoldsIn A ρ

/-- Abstract satisfaction of a definite clause over all reachable state assignments. -/
@[expose] def ReachableAbstractHoldsIn {α : S → Type z} (c : DefiniteClause L α)
    (A : RelTreeAutomaton L Q) : Prop :=
  ∀ ρ : ∀ s, α s → Q s, (∀ s x, A.toAutomaton.Reachable (ρ s x)) →
    (∀ lit ∈ c.body, lit.AbstractHoldsIn A ρ) → c.head.AbstractHoldsIn A ρ

/-- Global abstract satisfaction implies reachable abstract satisfaction. -/
lemma AbstractHoldsIn.reachable {α : S → Type z} {c : DefiniteClause L α}
    {A : RelTreeAutomaton L Q} (h : c.AbstractHoldsIn A) : c.ReachableAbstractHoldsIn A :=
  fun ρ _ hbody ↦ h ρ hbody

/-- Soundness: reachable abstract satisfaction of a definite clause implies Herbrand satisfaction
in `toHerbrandInterp A`. -/
theorem holdsIn_toHerbrandInterp_of_reachableAbstract {α : S → Type z}
    {c : DefiniteClause L α} {A : RelTreeAutomaton L Q}
    (h : c.ReachableAbstractHoldsIn A) : c.HoldsIn (toHerbrandInterp A) := by
  rw [holdsIn_iff]
  intro θ hbody
  rw [c.head.holdsIn_toHerbrandInterp_iff A θ]
  exact h (fun _ x ↦ A.toAutomaton.run (θ x)) (fun _ x ↦ A.toAutomaton.reachable_run (θ x))
    (fun lit hlit ↦ BodyLit.abstractHoldsIn_of_holdsIn A θ (hbody lit hlit))

/-- Exactness for pure definite clauses: Herbrand satisfaction in `toHerbrandInterp A` is
equivalent to reachable abstract satisfaction. -/
theorem holdsIn_toHerbrandInterp_iff_reachableAbstract {α : S → Type z}
    {c : DefiniteClause L α} (hpure : c.IsPure) (A : RelTreeAutomaton L Q) :
    c.HoldsIn (toHerbrandInterp A) ↔ c.ReachableAbstractHoldsIn A := by
  constructor
  · intro h ρ hreach hbody
    choose θ hθ using hreach
    have hbody_conc : ∀ lit ∈ c.body, lit.HoldsIn (toHerbrandInterp A) (fun _ x ↦ θ _ x) := by
      intro lit hlit
      rw [BodyLit.holdsIn_toHerbrandInterp_iff_of_isPure (hpure lit hlit) A (fun _ x ↦ θ _ x)]
      have hρeq : (fun s x ↦ A.toAutomaton.run (θ s x)) = ρ := funext fun s ↦ funext fun x ↦ hθ s x
      rw [hρeq]
      exact hbody lit hlit
    have hhead := (c.head.holdsIn_toHerbrandInterp_iff A (fun _ x ↦ θ _ x)).mp
      ((holdsIn_iff c (toHerbrandInterp A)).mp h (fun _ x ↦ θ _ x) hbody_conc)
    have hρeq : (fun s x ↦ A.toAutomaton.run (θ s x)) = ρ := funext fun s ↦ funext fun x ↦ hθ s x
    rwa [hρeq] at hhead
  · exact holdsIn_toHerbrandInterp_of_reachableAbstract

/-- Abstract satisfaction of a definite clause is invariant under state relabelling. -/
@[simp] theorem abstractHoldsIn_reindex_iff {α : S → Type z} (c : DefiniteClause L α)
    (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) :
    c.AbstractHoldsIn (A.reindex π) ↔ c.AbstractHoldsIn A := by
  constructor
  · intro h ρ hbody
    rw [← c.head.abstractHoldsIn_reindex_iff A π ρ]
    exact h (fun s x ↦ π s (ρ s x))
      (fun lit hlit ↦ (lit.abstractHoldsIn_reindex_iff A π ρ).mpr (hbody lit hlit))
  · intro h ρ' hbody
    let ρ : ∀ s, α s → Q s := fun s x ↦ (π s).symm (ρ' s x)
    have hρ' : (fun s x ↦ π s (ρ s x)) = ρ' :=
      funext fun s ↦ funext fun x ↦ Equiv.apply_symm_apply (π s) (ρ' s x)
    rw [← hρ', c.head.abstractHoldsIn_reindex_iff A π ρ]
    exact h ρ fun lit hlit ↦
      (lit.abstractHoldsIn_reindex_iff A π ρ).mp (hρ'.symm ▸ hbody lit hlit)

end DefiniteClause

namespace NegativeClause

/-- A negative clause is pure if every literal in its body is a predicate atom. -/
@[expose] def IsPure {α : S → Type z} (c : NegativeClause L α) : Prop :=
  ∀ lit ∈ c.body, lit.IsPure

/-- Abstract satisfaction of a negative clause over all state assignments. -/
@[expose] def AbstractHoldsIn {α : S → Type z} (c : NegativeClause L α)
    (A : RelTreeAutomaton L Q) : Prop :=
  ∀ ρ : ∀ s, α s → Q s, (∀ lit ∈ c.body, lit.AbstractHoldsIn A ρ) → False

/-- Abstract satisfaction of a negative clause over all reachable state assignments. -/
@[expose] def ReachableAbstractHoldsIn {α : S → Type z} (c : NegativeClause L α)
    (A : RelTreeAutomaton L Q) : Prop :=
  ∀ ρ : ∀ s, α s → Q s, (∀ s x, A.toAutomaton.Reachable (ρ s x)) →
    (∀ lit ∈ c.body, lit.AbstractHoldsIn A ρ) → False

/-- Global abstract satisfaction implies reachable abstract satisfaction. -/
lemma AbstractHoldsIn.reachable {α : S → Type z} {c : NegativeClause L α}
    {A : RelTreeAutomaton L Q} (h : c.AbstractHoldsIn A) : c.ReachableAbstractHoldsIn A :=
  fun ρ _ hbody ↦ h ρ hbody

/-- Soundness: reachable abstract satisfaction of a negative clause implies Herbrand satisfaction
in `toHerbrandInterp A`. -/
theorem holdsIn_toHerbrandInterp_of_reachableAbstract {α : S → Type z}
    {c : NegativeClause L α} {A : RelTreeAutomaton L Q}
    (h : c.ReachableAbstractHoldsIn A) : c.HoldsIn (toHerbrandInterp A) :=
  (holdsIn_iff c (toHerbrandInterp A)).mpr fun θ hbody ↦ h (fun _ x ↦ A.toAutomaton.run (θ x))
    (fun _ x ↦ A.toAutomaton.reachable_run (θ x))
    (fun lit hlit ↦ BodyLit.abstractHoldsIn_of_holdsIn A θ (hbody lit hlit))

/-- Exactness for pure negative clauses: Herbrand satisfaction in `toHerbrandInterp A` is
equivalent to reachable abstract satisfaction. -/
theorem holdsIn_toHerbrandInterp_iff_reachableAbstract {α : S → Type z}
    {c : NegativeClause L α} (hpure : c.IsPure) (A : RelTreeAutomaton L Q) :
    c.HoldsIn (toHerbrandInterp A) ↔ c.ReachableAbstractHoldsIn A := by
  constructor
  · intro h ρ hreach hbody
    choose θ hθ using hreach
    apply (holdsIn_iff c (toHerbrandInterp A)).mp h (fun _ x ↦ θ _ x)
    intro lit hlit
    rw [BodyLit.holdsIn_toHerbrandInterp_iff_of_isPure (hpure lit hlit) A (fun _ x ↦ θ _ x)]
    have hρeq : (fun s x ↦ A.toAutomaton.run (θ s x)) = ρ := funext fun s ↦ funext fun x ↦ hθ s x
    rw [hρeq]
    exact hbody lit hlit
  · exact holdsIn_toHerbrandInterp_of_reachableAbstract

/-- Abstract satisfaction of a negative clause is invariant under state relabelling. -/
@[simp] theorem abstractHoldsIn_reindex_iff {α : S → Type z} (c : NegativeClause L α)
    (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) :
    c.AbstractHoldsIn (A.reindex π) ↔ c.AbstractHoldsIn A := by
  constructor
  · intro h ρ hbody
    exact h (fun s x ↦ π s (ρ s x))
      (fun lit hlit ↦ (lit.abstractHoldsIn_reindex_iff A π ρ).mpr (hbody lit hlit))
  · intro h ρ' hbody
    let ρ : ∀ s, α s → Q s := fun s x ↦ (π s).symm (ρ' s x)
    have hρ' : (fun s x ↦ π s (ρ s x)) = ρ' :=
      funext fun s ↦ funext fun x ↦ Equiv.apply_symm_apply (π s) (ρ' s x)
    exact h ρ fun lit hlit ↦
      (lit.abstractHoldsIn_reindex_iff A π ρ).mp (hρ'.symm ▸ hbody lit hlit)

end NegativeClause

namespace HornClause

/-- A Constrained Horn Clause is pure if every body literal is a predicate atom. -/
@[expose] def IsPure {α : S → Type z} : HornClause L α → Prop
  | .definite c => c.IsPure
  | .negative c => c.IsPure

/-- Abstract satisfaction of a CHC over all state assignments. -/
@[expose] def AbstractHoldsIn {α : S → Type z} : HornClause L α → RelTreeAutomaton L Q → Prop
  | .definite c, A => c.AbstractHoldsIn A
  | .negative c, A => c.AbstractHoldsIn A

/-- Abstract satisfaction of a CHC over all reachable state assignments. -/
@[expose] def ReachableAbstractHoldsIn {α : S → Type z} :
    HornClause L α → RelTreeAutomaton L Q → Prop
  | .definite c, A => c.ReachableAbstractHoldsIn A
  | .negative c, A => c.ReachableAbstractHoldsIn A

/-- Global abstract satisfaction implies reachable abstract satisfaction. -/
lemma AbstractHoldsIn.reachable {α : S → Type z} {c : HornClause L α}
    {A : RelTreeAutomaton L Q} (h : c.AbstractHoldsIn A) : c.ReachableAbstractHoldsIn A := by
  cases c with
  | definite c => exact DefiniteClause.AbstractHoldsIn.reachable h
  | negative c => exact NegativeClause.AbstractHoldsIn.reachable h

/-- Exactness for pure CHCs: Herbrand satisfaction in `toHerbrandInterp A` is equivalent to
reachable abstract satisfaction. -/
theorem holdsIn_herbrandInterp_iff_reachableAbstract {α : S → Type z}
    {c : HornClause L α} (hpure : c.IsPure) (A : RelTreeAutomaton L Q) :
    c.HoldsIn (toHerbrandInterp A) ↔ c.ReachableAbstractHoldsIn A := by
  cases c with
  | definite c =>
    rw [holdsIn_definite]
    exact c.holdsIn_toHerbrandInterp_iff_reachableAbstract hpure A
  | negative c =>
    rw [holdsIn_negative]
    exact c.holdsIn_toHerbrandInterp_iff_reachableAbstract hpure A

/-- Abstract satisfaction of a CHC is invariant under state relabelling. -/
@[simp] theorem abstractHoldsIn_reindex_iff {α : S → Type z} (c : HornClause L α)
    (A : RelTreeAutomaton L Q) (π : ∀ s, Q s ≃ Q' s) :
    c.AbstractHoldsIn (A.reindex π) ↔ c.AbstractHoldsIn A := by
  cases c with
  | definite c => exact c.abstractHoldsIn_reindex_iff A π
  | negative c => exact c.abstractHoldsIn_reindex_iff A π

end HornClause

/-- Soundness of reachable abstract models for an arbitrary set of CHCs `P`. -/
theorem herbrandInterp_models_of_reachableAbstract {α : S → Type z}
    {P : Set (HornClause L α)} {A : RelTreeAutomaton L Q}
    (hA : ∀ c ∈ P, c.ReachableAbstractHoldsIn A) :
    ModelsClauses (toHerbrandInterp A) P := by
  intro c hc
  cases c with
  | definite d =>
    rw [HornClause.holdsIn_definite]
    exact d.holdsIn_toHerbrandInterp_of_reachableAbstract (hA _ hc)
  | negative d =>
    rw [HornClause.holdsIn_negative]
    exact d.holdsIn_toHerbrandInterp_of_reachableAbstract (hA _ hc)

/-- Soundness of global abstract models for an arbitrary set of CHCs `P`. -/
theorem herbrandInterp_models_of_abstract {α : S → Type z}
    {P : Set (HornClause L α)} {A : RelTreeAutomaton L Q}
    (hA : ∀ c ∈ P, c.AbstractHoldsIn A) :
    ModelsClauses (toHerbrandInterp A) P :=
  herbrandInterp_models_of_reachableAbstract (fun c hc ↦ (hA c hc).reachable)

/-- Over-approximation soundness: if a relational tree automaton `A` abstractly models definite
clauses `P` and negative clauses `Φ`, then the least Herbrand model `leastHerbrandModel P`
satisfies `Φ`. -/
theorem models_negative_of_abstract {α : S → Type z}
    {P : Set (DefiniteClause L α)} {Φ : Set (NegativeClause L α)} {A : RelTreeAutomaton L Q}
    (hP : ∀ c ∈ P, c.AbstractHoldsIn A) (hΦ : ∀ c ∈ Φ, c.AbstractHoldsIn A) :
    ModelsNegative (leastHerbrandModel P) Φ :=
  models_negative_of_overapprox
    (fun c hc ↦ c.holdsIn_toHerbrandInterp_of_reachableAbstract (hP c hc).reachable)
    (fun c hc ↦ c.holdsIn_toHerbrandInterp_of_reachableAbstract (hΦ c hc).reachable)

/-- Semi-completeness of iterative state-bound search for pure Constrained Horn Clauses over a
language with finitely many sorts `S`: `P` admits a regular Herbrand model if and only if there
exists a state bound `N : ℕ` and an abstract model on state carriers of cardinality `≤ N` (with
all states reachable). -/
theorem exists_regular_model_iff_exists_bounded_abstract [Finite S] {α : S → Type z}
    (P : Set (HornClause L α)) (hpure : ∀ c ∈ P, c.IsPure) :
    (∃ I : HerbrandInterp L, IsRegularHerbrandInterp I ∧ ModelsClauses I P) ↔
      ∃ (N : ℕ) (Q : S → Type) (_ : ∀ s, Fintype (Q s)) (_ : ∀ s, Fintype.card (Q s) ≤ N)
        (A : RelTreeAutomaton L Q),
        (∀ (s : S) (q : Q s), A.toAutomaton.Reachable q) ∧ (∀ c ∈ P, c.AbstractHoldsIn A) := by
  classical
  constructor
  · rintro ⟨I, ⟨Q, hfin, A, rfl⟩, hmod⟩
    let Qr : S → Type := fun s ↦ {q : Q s // A.toAutomaton.Reachable q}
    have hfinQr : ∀ s, Fintype (Qr s) := fun s ↦
      @Fintype.ofFinite _ (@Subtype.finite _ (hfin s) _)
    let _ : Fintype S := Fintype.ofFinite S
    let N : ℕ := Finset.univ.sup (fun s : S ↦ @Fintype.card (Qr s) (hfinQr s))
    refine ⟨N, Qr, hfinQr,
      fun s ↦ Finset.le_sup (f := fun s : S ↦ @Fintype.card (Qr s) (hfinQr s))
        (Finset.mem_univ s),
      A.restrictReachable,
      fun s q ↦ A.toAutomaton.reachable_restrictReachable q, ?_⟩
    intro c hc
    have hmod_r : c.HoldsIn (toHerbrandInterp A.restrictReachable) := by
      rw [toHerbrandInterp_restrictReachable]
      exact hmod c hc
    have hreach := (c.holdsIn_herbrandInterp_iff_reachableAbstract (hpure c hc)
      A.restrictReachable).mp hmod_r
    cases c with
    | definite d =>
      exact fun ρ hbody ↦ hreach ρ (fun s x ↦ A.toAutomaton.reachable_restrictReachable (ρ s x))
        hbody
    | negative d =>
      exact fun ρ hbody ↦ hreach ρ (fun s x ↦ A.toAutomaton.reachable_restrictReachable (ρ s x))
        hbody
  · rintro ⟨N, Q, hfin, _, A, _, hA⟩
    exact ⟨toHerbrandInterp A, ⟨Q, fun s ↦ @Finite.of_fintype _ (hfin s), A, rfl⟩,
      herbrandInterp_models_of_abstract hA⟩

end RegularModels

section NaiveDisequalityCounterexample

/-- Single-sorted language for natural numbers `z | s(nat)` with a unary predicate `p`. -/
@[expose] def natUnaryPredLang : MSLanguage.{0, 0, 0} Unit where
  Functions
    | 0, _, () => Unit
    | 1, _, () => Unit
    | _, _, _ => PEmpty
  Relations
    | 1, _ => Unit
    | _, _ => PEmpty

/-- Failure of naive state-disequality abstraction: over `natUnaryPredLang`, the one-state
automaton with empty predicate `p` satisfies the naive state-disequality encoding (`q₁ ≠ q₂`) of
`(x ≠ y) ⇒ p(x)`, yet its recognized Herbrand interpretation fails to model `(x ≠ y) ⇒ p(x)`. -/
theorem exists_naive_diseq_unsound :
    ∃ (A : RelTreeAutomaton natUnaryPredLang (fun _ ↦ Unit))
      (c : DefiniteClause natUnaryPredLang (fun _ ↦ Bool)),
      c.body = [BodyLit.neq (MSTerm.var (s := ()) true) (MSTerm.var (s := ()) false)] ∧
      c.head = ⟨1, fun _ ↦ (), (), fun _ ↦ MSTerm.var true⟩ ∧
      (∀ ρ : Unit → Bool → Unit,
        (ρ () true ≠ ρ () false) → c.head.AbstractHoldsIn A ρ) ∧
      ¬ c.HoldsIn (toHerbrandInterp A) := by
  let A : RelTreeAutomaton natUnaryPredLang (fun _ ↦ Unit) :=
    { toAutomaton := ⟨fun _ _ ↦ ()⟩
      rel := fun _ ↦ ∅ }
  let xTerm : natUnaryPredLang.MSTerm (fun _ ↦ Bool) () := MSTerm.var true
  let yTerm : natUnaryPredLang.MSTerm (fun _ ↦ Bool) () := MSTerm.var false
  let headAtom : PredAtom natUnaryPredLang (fun _ ↦ Bool) :=
    ⟨1, fun _ ↦ (), (), fun _ ↦ xTerm⟩
  let c : DefiniteClause natUnaryPredLang (fun _ ↦ Bool) :=
    ⟨[BodyLit.neq xTerm yTerm], headAtom⟩
  refine ⟨A, c, rfl, rfl, ?_, ?_⟩
  · intro ρ hne
    exact absurd rfl hne
  · intro hmod
    let zTerm : GroundTerm natUnaryPredLang () :=
      MSTerm.func (n := 0) (σ := Fin.elim0) () (fun i ↦ i.elim0)
    let szTerm : GroundTerm natUnaryPredLang () :=
      MSTerm.func (n := 1) (σ := fun _ ↦ ()) () (fun _ ↦ zTerm)
    let θ : ∀ ⦃s : Unit⦄, Bool → GroundTerm natUnaryPredLang s
      | (), true => zTerm
      | (), false => szTerm
    have hne : zTerm ≠ szTerm := by
      intro h
      injection h with hn
      exact Nat.zero_ne_one hn
    have hbody : ∀ lit ∈ c.body, lit.HoldsIn (toHerbrandInterp A) θ := by
      intro lit hlit
      simp only [c, List.mem_singleton] at hlit
      subst hlit
      rw [BodyLit.holdsIn_neq]
      exact hne
    have hhead := (DefiniteClause.holdsIn_iff c (toHerbrandInterp A)).mp hmod θ hbody
    rw [PredAtom.holdsIn_iff, toHerbrandInterp_rel, RelTreeAutomaton.mem_herbrandRel_iff] at hhead
    exact hhead

end NaiveDisequalityCounterexample

end PaperLib.HornClauses
