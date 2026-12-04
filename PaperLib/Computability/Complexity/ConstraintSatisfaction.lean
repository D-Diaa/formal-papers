module

public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.ModelTheory.UniversalAlgebra.PolymorphismClone
public import PaperLib.ModelTheory.Fraisse.GenericCombination
public import CslibFrontier.Logics.Propositional.CSP
public import CslibFrontier.Computability.PolyTime.CSP.Boolean
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Constraint Satisfaction Problems for First-Order Theories

This module defines constraint satisfaction problems `StructureCSP` and `TheoryCSP` over arbitrary
relational first-order languages (with `⊥`, `=`, and relation symbols packaged in `AtomSym L`)
using `Cslib.Logic.PL.CSP`, and establishes their fundamental model-theoretic properties:

1. **First-order semantics and generic combinations**: `instanceSentence` translates every
   `CSP (AtomSym L) ℕ` instance to an existential positive first-order sentence, identifying
   `StructureCSP L M = TheoryCSP L (L.completeTheory M)` and proving
   `StructureCSP (L₁.sum L₂) B = TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory M₁)
   (L₂.completeTheory M₂))` for every generic combination `B` of $\omega$-categorical structures.
2. **Disequality independence and cardinality compatibility**: defines `IsDiseqIndependent`,
   `HasEPDefOfNe`, and `AreCardinalityCompatible`, and proves that every structure with a binary
   injective polymorphism has disequality independent from its complete theory.
3. **Primitive-positive instantiation**: defines `instPPAtom` and `instPPFormula` translating
   `PPFormula L (Fin n)` into `CSP (AtomSym L) ℕ` constraints with semantic equivalence and
   polynomial-time computability.

## Main definitions

* `PaperLib.CSP.AtomSym`, `PaperLib.CSP.atomArity`: atomic constraint symbols (`⊥`, `=`, or a
  relation symbol of `L`) and their declared arities.
* `PaperLib.CSP.ConstraintHolds`, `PaperLib.CSP.InstanceSatisfied`, `PaperLib.CSP.StructureCSP`,
  `PaperLib.CSP.TheoryCSP`: CSP satisfaction over structures and first-order theories.
* `PaperLib.CSP.unionOfTheories`, `PaperLib.CSP.projectLeft`, `PaperLib.CSP.projectRight`:
  disjoint-signature theory union and CSP projections.
* `PaperLib.CSP.IsDiseqIndependent`, `PaperLib.CSP.HasEPDefOfNe`,
  `PaperLib.CSP.AreCardinalityCompatible`: disequality independence, existential positive
  definability of `≠`, and cardinality compatibility.
* `PaperLib.CSP.instPPAtom`, `PaperLib.CSP.instPPFormula`: compiling a `PPFormula L (Fin n)` to
  atomic constraints on variable indices.

## Main results

* `PaperLib.CSP.structureCSP_eq_theoryCSP_completeTheory`: `StructureCSP L M` equals
  `TheoryCSP L (L.completeTheory M)`.
* `PaperLib.CSP.structureCSP_genericCombination_eq_union`: for a generic combination `B` of
  $\omega$-categorical structures `M₁` and `M₂`, `StructureCSP (L₁.sum L₂) B` equals
  `TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory M₁) (L₂.completeTheory M₂))`.
* `PaperLib.CSP.isDiseqIndependent_of_hasBinaryInjectivePolymorphism`: a binary injective
  polymorphism makes `≠` independent from the complete theory.
* `PaperLib.CSP.instanceSatisfied_instPPFormula_iff`: semantic correctness of instantiating a
  primitive positive formula into atomic CSP constraints.

## References

* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
* G. Nelson and D. C. Oppen, "Simplification by cooperating decision procedures", *ACM Transactions
  on Programming Languages and Systems* 1(2):245–257, 1979.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra

universe u v u₁ v₁ u₂ v₂ w w₁ w₂

section CSPSemantics

/-- Atomic constraint symbols of a language `L`: falsity `⊥` (arity 0), equality `=` (arity 2),
or a `k`-ary relation symbol `r : L.Relations k`. -/
inductive AtomSym (L : Language.{u, v}) : Type v where
  | falsum : AtomSym L
  | eq : AtomSym L
  | rel (k : ℕ) (r : L.Relations k) : AtomSym L

/-- Declared arity of an atomic constraint symbol (`0` for `⊥`, `2` for `=`, `k` for a `k`-ary
relation). -/
@[expose] def atomArity {L : Language.{u, v}} : AtomSym L → ℕ
  | .falsum => 0
  | .eq => 2
  | .rel k _ => k

@[simp] theorem atomArity_falsum {L : Language.{u, v}} :
    atomArity (L := L) .falsum = 0 := rfl

@[simp] theorem atomArity_eq {L : Language.{u, v}} :
    atomArity (L := L) .eq = 2 := rfl

@[simp] theorem atomArity_rel {L : Language.{u, v}} (k : ℕ) (r : L.Relations k) :
    atomArity (.rel k r) = k := rfl

/-- A single atomic constraint holds in an `L`-structure `M` under variable assignment `σ : ℕ → M`.
-/
@[expose] def ConstraintHolds {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) (c : Constraint (AtomSym L) ℕ) : Prop :=
  match c.rel with
  | .falsum => False
  | .eq => ∃ (h : c.scope.length = 2),
      σ (c.scope[0]'(by omega)) = σ (c.scope[1]'(by omega))
  | .rel k r => ∃ (h : c.scope.length = k),
      Structure.RelMap r (fun i : Fin k => σ (c.scope[i.1]'(h ▸ i.2)))

@[simp] theorem constraintHolds_falsum {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) (sc : List ℕ) :
    ConstraintHolds σ (⟨.falsum, sc⟩ : Constraint (AtomSym L) ℕ) ↔ False := Iff.rfl

theorem constraintHolds_eq_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) (sc : List ℕ) :
    ConstraintHolds σ (⟨.eq, sc⟩ : Constraint (AtomSym L) ℕ) ↔
      ∃ (h : sc.length = 2), σ (sc[0]'(by omega)) = σ (sc[1]'(by omega)) := Iff.rfl

theorem constraintHolds_rel_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) {k : ℕ} (r : L.Relations k) (sc : List ℕ) :
    ConstraintHolds σ (⟨.rel k r, sc⟩ : Constraint (AtomSym L) ℕ) ↔
      ∃ (h : sc.length = k),
        Structure.RelMap r (fun i : Fin k => σ (sc[i.1]'(h ▸ i.2))) := Iff.rfl

theorem constraintHolds_of_rel_falsum {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : ℕ → M} {c : Constraint (AtomSym L) ℕ} (hr : c.rel = .falsum) :
    ConstraintHolds σ c ↔ False := by
  cases c; cases hr; rfl

theorem constraintHolds_of_rel_eq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : ℕ → M} {c : Constraint (AtomSym L) ℕ} (hr : c.rel = .eq) :
    ConstraintHolds σ c ↔
      ∃ (h : c.scope.length = 2), σ (c.scope[0]'(by omega)) = σ (c.scope[1]'(by omega)) := by
  cases c; cases hr; rfl

theorem constraintHolds_of_rel_rel {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : ℕ → M} {c : Constraint (AtomSym L) ℕ} {k : ℕ} {r : L.Relations k}
    (hr : c.rel = .rel k r) :
    ConstraintHolds σ c ↔
      ∃ (h : c.scope.length = k),
        Structure.RelMap r (fun i : Fin k => σ (c.scope[i.1]'(h ▸ i.2))) := by
  cases c; cases hr; rfl

/-- A CSP instance `F` is satisfied in `M` by `σ : ℕ → M` if every constraint in `F` holds. -/
@[expose] def InstanceSatisfied {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (σ : ℕ → M) (F : CSP (AtomSym L) ℕ) : Prop :=
  ∀ c ∈ F, ConstraintHolds σ c

theorem InstanceSatisfied.append_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ : ℕ → M} {F G : CSP (AtomSym L) ℕ} :
    InstanceSatisfied σ (F ++ G) ↔ InstanceSatisfied σ F ∧ InstanceSatisfied σ G := by
  simp [InstanceSatisfied, or_imp, forall_and]

theorem ConstraintHolds.congr {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ τ : ℕ → M} {c : Constraint (AtomSym L) ℕ} (h : ∀ v ∈ c.scope, σ v = τ v) :
    ConstraintHolds σ c ↔ ConstraintHolds τ c := by
  cases hr : c.rel with
  | falsum => simp [ConstraintHolds, hr]
  | eq =>
    simp only [ConstraintHolds, hr]
    constructor <;> rintro ⟨hlen, heq⟩ <;> refine ⟨hlen, ?_⟩
    · rw [← h _ (List.getElem_mem _), ← h _ (List.getElem_mem _)]; exact heq
    · rw [h _ (List.getElem_mem _), h _ (List.getElem_mem _)]; exact heq
  | rel k r =>
    simp only [ConstraintHolds, hr]
    constructor <;> rintro ⟨hlen, hrel⟩ <;> refine ⟨hlen, ?_⟩
    · convert hrel using 1; ext i; exact (h _ (List.getElem_mem _)).symm
    · convert hrel using 1; ext i; exact h _ (List.getElem_mem _)

theorem InstanceSatisfied.congr {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {σ τ : ℕ → M} {F : CSP (AtomSym L) ℕ} (h : ∀ v ∈ F.vars, σ v = τ v) :
    InstanceSatisfied σ F ↔ InstanceSatisfied τ F := by
  constructor <;> intro hsat c hc
  · exact (ConstraintHolds.congr fun v hv =>
      h v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)).mp (hsat c hc)
  · exact (ConstraintHolds.congr fun v hv =>
      h v (List.mem_flatMap.mpr ⟨c, hc, hv⟩)).mpr (hsat c hc)

theorem ConstraintHolds.relabel_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (f : ℕ → ℕ) (σ : ℕ → M) (c : Constraint (AtomSym L) ℕ) :
    ConstraintHolds σ (c.relabel f) ↔ ConstraintHolds (σ ∘ f) c := by
  cases hr : c.rel with
  | falsum => simp [ConstraintHolds, Constraint.relabel, hr]
  | eq =>
    simp only [ConstraintHolds, Constraint.relabel, hr, List.length_map, List.getElem_map,
      Function.comp_apply]
  | rel k r =>
    simp only [ConstraintHolds, Constraint.relabel, hr, List.length_map, List.getElem_map,
      Function.comp_apply]

theorem InstanceSatisfied.relabel_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (f : ℕ → ℕ) (σ : ℕ → M) (F : CSP (AtomSym L) ℕ) :
    InstanceSatisfied σ (F.relabel f) ↔ InstanceSatisfied (σ ∘ f) F := by
  simp only [InstanceSatisfied, CSP.relabel, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ConstraintHolds.relabel_iff]

/-- Maximum variable index occurring in a CSP instance (`0` if no variables occur). -/
@[expose] def maxVar {Rel : Type*} (F : CSP Rel ℕ) : ℕ :=
  F.vars.foldl max 0

theorem le_maxVar_of_mem_vars {Rel : Type*} {F : CSP Rel ℕ} {v : ℕ} (hv : v ∈ F.vars) :
    v ≤ maxVar F := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧
      ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc a)
      refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right acc x).trans h1
      · exact h2 x hx'
  exact (hfold F.vars 0).2 v hv

theorem lt_maxVar_add_one {Rel : Type*} {F : CSP Rel ℕ} {c : Constraint Rel ℕ}
    (hc : c ∈ F) {v : ℕ} (hv : v ∈ c.scope) : v < maxVar F + 1 :=
  Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_flatMap.mpr ⟨c, hc, hv⟩))

/-- Translate a single atomic constraint to a bounded formula in `N` bound variables. -/
noncomputable def constraintFormula {L : Language.{u, v}} (N : ℕ)
    (c : Constraint (AtomSym L) ℕ) : L.BoundedFormula Empty N :=
  match c.rel with
  | .falsum => ⊥
  | .eq =>
    if h : c.scope.length = 2 then
      if h0 : c.scope[0] < N then
        if h1 : c.scope[1] < N then
          (Term.var (Sum.inr (⟨c.scope[0], h0⟩ : Fin N))).bdEqual
            (Term.var (Sum.inr (⟨c.scope[1], h1⟩ : Fin N)))
        else ⊥
      else ⊥
    else ⊥
  | .rel k r =>
    if h : c.scope.length = k then
      if hall : ∀ i : Fin k, c.scope[i.1]'(h ▸ i.2) < N then
        Relations.boundedFormula r fun i =>
          Term.var (Sum.inr (⟨c.scope[i.1]'(h ▸ i.2), hall i⟩ : Fin N))
      else ⊥
    else ⊥

/-- Translate a CSP instance `F` into a conjunction of atomic formulas in `N` bound variables. -/
noncomputable def instanceFormula {L : Language.{u, v}} (N : ℕ)
    (F : CSP (AtomSym L) ℕ) : L.BoundedFormula Empty N :=
  F.foldr (fun c acc => constraintFormula N c ⊓ acc) ⊤

/-- Existential first-order sentence expressing satisfiability of a CSP instance `F`. -/
noncomputable def instanceSentence {L : Language.{u, v}} (F : CSP (AtomSym L) ℕ) : L.Sentence :=
  (instanceFormula (maxVar F + 1) F).exs

theorem realize_constraintFormula_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {N : ℕ} {c : Constraint (AtomSym L) ℕ} (hvars : ∀ v ∈ c.scope, v < N) (xs : Fin N → M)
    (σ : ℕ → M) (hσ : ∀ (v : ℕ) (hv : v < N), σ v = xs ⟨v, hv⟩) :
    (constraintFormula N c).Realize Empty.elim xs ↔ ConstraintHolds σ c := by
  cases hr : c.rel with
  | falsum => simp [constraintFormula, ConstraintHolds, hr]
  | eq =>
    unfold constraintFormula ConstraintHolds
    rw [hr]
    dsimp only
    by_cases hlen : c.scope.length = 2
    · have h0 : c.scope[0]'(by omega) < N := hvars _ (List.getElem_mem _)
      have h1 : c.scope[1]'(by omega) < N := hvars _ (List.getElem_mem _)
      simp only [hlen, h0, h1, ↓reduceDIte, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inr, exists_true_left]
      rw [hσ _ h0, hσ _ h1]
    · simp [hlen]
  | rel k r =>
    unfold constraintFormula ConstraintHolds
    rw [hr]
    dsimp only
    by_cases hlen : c.scope.length = k
    · have hall : ∀ i : Fin k, c.scope[i.1]'(hlen ▸ i.2) < N := fun i =>
        hvars _ (List.getElem_mem _)
      rw [dite_eq_left_of_eq_true (eq_true hlen), dite_eq_left_of_eq_true (eq_true hall)]
      simp only [Relations.boundedFormula, BoundedFormula.Realize, Term.realize_var,
        Sum.elim_inr, hlen, exists_true_left]
      have hfun : (fun i : Fin k => xs ⟨c.scope[i.1]'(hlen ▸ i.2), hall i⟩) =
          fun i : Fin k => σ (c.scope[i.1]'(hlen ▸ i.2)) := by
        ext i; exact (hσ _ (hall i)).symm
      rw [hfun]
    · simp [hlen]

theorem realize_instanceFormula_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {N : ℕ} (G : CSP (AtomSym L) ℕ) (hG : ∀ c ∈ G, ∀ v ∈ c.scope, v < N) (xs : Fin N → M)
    (σ : ℕ → M) (hσ : ∀ (v : ℕ) (hv : v < N), σ v = xs ⟨v, hv⟩) :
    (instanceFormula N G).Realize Empty.elim xs ↔ InstanceSatisfied σ G := by
  induction G with
  | nil => simp [instanceFormula, InstanceSatisfied]
  | cons c G ih =>
    change (constraintFormula N c ⊓ instanceFormula N G).Realize Empty.elim xs ↔ _
    rw [BoundedFormula.realize_inf,
      realize_constraintFormula_iff (hG c List.mem_cons_self) xs σ hσ,
      ih fun c' hc' => hG c' (List.mem_cons_of_mem c hc')]
    simp [InstanceSatisfied]

theorem realize_instanceSentence_iff {L : Language.{u, v}} {M : Type w} [Nonempty M]
    [L.Structure M] (F : CSP (AtomSym L) ℕ) :
    M ⊨ instanceSentence F ↔ ∃ σ : ℕ → M, InstanceSatisfied σ F := by
  rw [Sentence.Realize, instanceSentence, BoundedFormula.realize_exs]
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hemp]
  constructor
  · rintro ⟨xs, hxs⟩
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let σ : ℕ → M := fun v => if h : v < maxVar F + 1 then xs ⟨v, h⟩ else m₀
    exact ⟨σ, (realize_instanceFormula_iff F (fun c hc v hv => lt_maxVar_add_one hc hv)
      xs σ (fun v hv => by simp only [σ, hv, ↓reduceDIte])).mp hxs⟩
  · rintro ⟨σ, hσ⟩
    let xs : Fin (maxVar F + 1) → M := fun i => σ i.1
    exact ⟨xs, (realize_instanceFormula_iff F (fun c hc v hv => lt_maxVar_add_one hc hv)
      xs σ (fun _ _ => rfl)).mpr hσ⟩

/-- The constraint satisfaction problem `CSP(M)` of an `L`-structure `M`: well-formed instances
over `AtomSym L` satisfiable in `M`. -/
@[expose] def StructureCSP (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set (CSP (AtomSym L) ℕ) :=
  {F | F.WellFormed (atomArity (L := L)) ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F}

theorem mem_structureCSP_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {F : CSP (AtomSym L) ℕ} :
    F ∈ StructureCSP L M ↔
      F.WellFormed (atomArity (L := L)) ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F := Iff.rfl

/-- The constraint satisfaction problem `CSP(T)` of a first-order theory `T`: well-formed instances
over `AtomSym L` satisfiable in some nonempty model of `T`. -/
@[expose] def TheoryCSP (L : Language.{u, v}) (T : L.Theory) :
    Set (CSP (AtomSym L) ℕ) :=
  {F | F.WellFormed (atomArity (L := L)) ∧ (T ∪ {instanceSentence F}).IsSatisfiable}

theorem mem_theoryCSP_of_model {L : Language.{u, v}} {T : L.Theory} {M : Type w} [Nonempty M]
    [L.Structure M] [M ⊨ T] {F : CSP (AtomSym L) ℕ}
    (hF : F.WellFormed (atomArity (L := L))) (σ : ℕ → M) (hσ : InstanceSatisfied σ F) :
    F ∈ TheoryCSP L T := by
  refine ⟨hF, ?_⟩
  have hmod : M ⊨ (T ∪ {instanceSentence F}) := by
    rw [Theory.model_union_iff, Theory.model_singleton_iff]
    exact ⟨inferInstance, (realize_instanceSentence_iff F).mpr ⟨σ, hσ⟩⟩
  exact Theory.Model.isSatisfiable M

theorem exists_model_of_mem_theoryCSP {L : Language.{u, v}} {T : L.Theory}
    {F : CSP (AtomSym L) ℕ} (h : F ∈ TheoryCSP L T) :
    ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M),
      M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F := by
  obtain ⟨_, ⟨M⟩⟩ := h
  have hmod : M ⊨ (T ∪ {instanceSentence F}) := inferInstance
  rw [Theory.model_union_iff, Theory.model_singleton_iff] at hmod
  exact ⟨M, inferInstance, inferInstance, hmod.1,
    (realize_instanceSentence_iff F).mp hmod.2⟩

/-- For every nonempty `L`-structure `M`, `StructureCSP L M` equals
`TheoryCSP L (L.completeTheory M)`. -/
theorem structureCSP_eq_theoryCSP_completeTheory {L : Language.{u, v}} {M : Type w}
    [Nonempty M] [L.Structure M] :
    StructureCSP L M = TheoryCSP L (L.completeTheory M) := by
  ext F
  constructor
  · rintro ⟨hF, σ, hσ⟩
    exact mem_theoryCSP_of_model hF σ hσ
  · intro hF
    obtain ⟨N, _, _, hN, σ, hσ⟩ := exists_model_of_mem_theoryCSP hF
    have hsent : M ⊨ instanceSentence F :=
      (@realize_iff_of_model_completeTheory L M N _ _ hN (instanceSentence F)).mp
        ((realize_instanceSentence_iff F).mpr ⟨σ, hσ⟩)
    exact ⟨hF.1, (realize_instanceSentence_iff F).mp hsent⟩

/-- Disjoint-signature union `T₁ ∪ T₂` in the sum language `L₁.sum L₂`. -/
@[expose] def unionOfTheories {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : (L₁.sum L₂).Theory :=
  (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory T₁ ∪ (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory T₂

theorem model_unionOfTheories_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [(L₁.sum L₂).Structure M] {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    M ⊨ unionOfTheories T₁ T₂ ↔
      M ⊨ (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory T₁ ∧
        M ⊨ (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory T₂ :=
  Theory.model_union_iff

/-- Project a sum-language CSP instance to its `L₁`, `⊥`, and `=` constraints. -/
@[expose] def projectLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₁) ℕ :=
  F.filterMap fun c =>
    match c.rel with
    | .falsum => some ⟨.falsum, c.scope⟩
    | .eq => some ⟨.eq, c.scope⟩
    | .rel k (Sum.inl r) => some ⟨.rel k r, c.scope⟩
    | .rel _ (Sum.inr _) => none

@[simp] theorem projectLeft_nil {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    projectLeft (L₁ := L₁) (L₂ := L₂) [] = [] := rfl

theorem projectLeft_cons {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) (F : CSP (AtomSym (L₁.sum L₂)) ℕ) :
    projectLeft (c :: F) =
      (match c.rel with
      | .falsum => [⟨.falsum, c.scope⟩]
      | .eq => [⟨.eq, c.scope⟩]
      | .rel k (Sum.inl r) => [⟨.rel k r, c.scope⟩]
      | .rel _ (Sum.inr _) => []) ++ projectLeft F := by
  cases hr : c.rel with
  | falsum => simp [projectLeft, hr]
  | eq => simp [projectLeft, hr]
  | rel k r => rcases r with r | r <;> simp [projectLeft, hr]

/-- Project a sum-language CSP instance to its `L₂`, `⊥`, and `=` constraints. -/
@[expose] def projectRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym L₂) ℕ :=
  F.filterMap fun c =>
    match c.rel with
    | .falsum => some ⟨.falsum, c.scope⟩
    | .eq => some ⟨.eq, c.scope⟩
    | .rel _ (Sum.inl _) => none
    | .rel k (Sum.inr r) => some ⟨.rel k r, c.scope⟩

@[simp] theorem projectRight_nil {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    projectRight (L₁ := L₁) (L₂ := L₂) [] = [] := rfl

theorem projectRight_cons {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) (F : CSP (AtomSym (L₁.sum L₂)) ℕ) :
    projectRight (c :: F) =
      (match c.rel with
      | .falsum => [⟨.falsum, c.scope⟩]
      | .eq => [⟨.eq, c.scope⟩]
      | .rel _ (Sum.inl _) => []
      | .rel k (Sum.inr r) => [⟨.rel k r, c.scope⟩]) ++ projectRight F := by
  cases hr : c.rel with
  | falsum => simp [projectRight, hr]
  | eq => simp [projectRight, hr]
  | rel k r => rcases r with r | r <;> simp [projectRight, hr]

/-- Embed an `L₁`-instance into `L₁.sum L₂`. -/
@[expose] def embedLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (F : CSP (AtomSym L₁) ℕ) : CSP (AtomSym (L₁.sum L₂)) ℕ :=
  F.map fun c =>
    match c.rel with
    | .falsum => ⟨.falsum, c.scope⟩
    | .eq => ⟨.eq, c.scope⟩
    | .rel k r => ⟨.rel k (Sum.inl r), c.scope⟩

/-- Embed an `L₂`-instance into `L₁.sum L₂`. -/
@[expose] def embedRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (F : CSP (AtomSym L₂) ℕ) : CSP (AtomSym (L₁.sum L₂)) ℕ :=
  F.map fun c =>
    match c.rel with
    | .falsum => ⟨.falsum, c.scope⟩
    | .eq => ⟨.eq, c.scope⟩
    | .rel k r => ⟨.rel k (Sum.inr r), c.scope⟩

theorem wellFormed_projectLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} (hF : F.WellFormed (atomArity (L := L₁.sum L₂))) :
    (projectLeft F).WellFormed (atomArity (L := L₁)) := by
  intro c hc
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hlen := hF c' hc'
  cases hr : c'.rel with
  | falsum =>
    simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | eq =>
    simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | rel k r =>
    rcases r with r | r
    · simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
    · simp [hr] at heq

theorem wellFormed_projectRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} (hF : F.WellFormed (atomArity (L := L₁.sum L₂))) :
    (projectRight F).WellFormed (atomArity (L := L₂)) := by
  intro c hc
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hlen := hF c' hc'
  cases hr : c'.rel with
  | falsum =>
    simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | eq =>
    simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen
  | rel k r =>
    rcases r with r | r
    · simp [hr] at heq
    · simp only [hr, Option.some.injEq] at heq; subst heq; simpa [atomArity, hr] using hlen

theorem mem_vars_of_mem_projectLeft {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} {v : ℕ} (hv : v ∈ (projectLeft F).vars) : v ∈ F.vars := by
  obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hsc : c'.scope = c.scope := by
    cases hr : c'.rel with
    | falsum => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | eq => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | rel k r =>
      rcases r with r | r
      · simp only [hr, Option.some.injEq] at heq; rw [← heq]
      · simp [hr] at heq
  exact List.mem_flatMap.mpr ⟨c', hc', hsc ▸ hvc⟩

theorem mem_vars_of_mem_projectRight {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {F : CSP (AtomSym (L₁.sum L₂)) ℕ} {v : ℕ} (hv : v ∈ (projectRight F).vars) : v ∈ F.vars := by
  obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
  obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
  have hsc : c'.scope = c.scope := by
    cases hr : c'.rel with
    | falsum => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | eq => simp only [hr, Option.some.injEq] at heq; rw [← heq]
    | rel k r =>
      rcases r with r | r
      · simp [hr] at heq
      · simp only [hr, Option.some.injEq] at heq; rw [← heq]
  exact List.mem_flatMap.mpr ⟨c', hc', hsc ▸ hvc⟩

theorem instanceSatisfied_sum_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w} [st : (L₁.sum L₂).Structure M]
    (σ : ℕ → M) (F : CSP (AtomSym (L₁.sum L₂)) ℕ) :
    @InstanceSatisfied (L₁.sum L₂) M st σ F ↔
      @InstanceSatisfied L₁ M (leftReduct L₁ L₂ M) σ (projectLeft F) ∧
        @InstanceSatisfied L₂ M (rightReduct L₁ L₂ M) σ (projectRight F) := by
  constructor
  · intro hsat
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have h' := hsat c' hc'
      cases hr : c'.rel with
      | falsum => simp [ConstraintHolds, hr] at h'
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq
        simpa [ConstraintHolds, hr] using h'
      | rel k r =>
        rcases r with r | r
        · simp only [hr, Option.some.injEq] at heq; subst heq
          simp only [ConstraintHolds, hr] at h'
          exact h'
        · simp [hr] at heq
    · obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have h' := hsat c' hc'
      cases hr : c'.rel with
      | falsum => simp [ConstraintHolds, hr] at h'
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq
        simpa [ConstraintHolds, hr] using h'
      | rel k r =>
        rcases r with r | r
        · simp [hr] at heq
        · simp only [hr, Option.some.injEq] at heq; subst heq
          simp only [ConstraintHolds, hr] at h'
          exact h'
  · rintro ⟨h1, h2⟩ c hc
    cases hr : c.rel with
    | falsum =>
      have hmem : ⟨.falsum, c.scope⟩ ∈ projectLeft F :=
        List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩
      simpa [ConstraintHolds, hr] using h1 _ hmem
    | eq =>
      have hmem : ⟨.eq, c.scope⟩ ∈ projectLeft F :=
        List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩
      simpa [ConstraintHolds, hr] using h1 _ hmem
    | rel k r =>
      rcases r with r | r
      · have hmem : ⟨.rel k r, c.scope⟩ ∈ projectLeft F :=
          List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩
        have h' := h1 _ hmem
        simp only [ConstraintHolds, hr] at h' ⊢
        exact h'
      · have hmem : ⟨.rel k r, c.scope⟩ ∈ projectRight F :=
          List.mem_filterMap.mpr ⟨c, hc, by simp [hr]⟩
        have h' := h2 _ hmem
        simp only [ConstraintHolds, hr] at h' ⊢
        exact h'

theorem ConstraintHolds.map_equiv {L : Language.{u, v}} {M N : Type*} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {σ : ℕ → M} {c : Constraint (AtomSym L) ℕ} :
    ConstraintHolds (e ∘ σ) c ↔ ConstraintHolds σ c := by
  cases hr : c.rel with
  | falsum => simp [ConstraintHolds, hr]
  | eq => simp [ConstraintHolds, hr, e.injective.eq_iff]
  | rel k r =>
    simp only [ConstraintHolds, hr, Function.comp_apply]
    constructor <;> rintro ⟨hlen, hrel⟩ <;> refine ⟨hlen, ?_⟩
    · exact (e.map_rel r _).mp hrel
    · exact (e.map_rel r _).mpr hrel

theorem InstanceSatisfied.map_equiv {L : Language.{u, v}} {M N : Type*} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {σ : ℕ → M} {F : CSP (AtomSym L) ℕ} :
    InstanceSatisfied (e ∘ σ) F ↔ InstanceSatisfied σ F := by
  simp only [InstanceSatisfied, ConstraintHolds.map_equiv]

private noncomputable def neqAllFormula (L : Language.{u, v}) (k : ℕ) :
    L.BoundedFormula Empty k := by
  classical
  exact (Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).val.toList.foldr
    (fun p acc => ((Term.var (Sum.inr p.1)).bdEqual (Term.var (Sum.inr p.2))).not ⊓ acc)
    (⊤ : L.BoundedFormula Empty k)

private theorem realize_neqAllFormula_iff {L : Language.{u, v}} {k : ℕ}
    {A : Type*} [L.Structure A] (x : Fin k → A) :
    (neqAllFormula L k).Realize Empty.elim x ↔ Function.Injective x := by
  classical
  have hfold : ∀ l : List (Fin k × Fin k),
      (l.foldr (fun p acc =>
        ((Term.var (Sum.inr p.1)).bdEqual (Term.var (Sum.inr p.2))).not ⊓ acc)
          (⊤ : L.BoundedFormula Empty k)).Realize
          Empty.elim x ↔ ∀ p ∈ l, x p.1 ≠ x p.2 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.foldr_cons, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, List.mem_cons,
        forall_eq_or_imp, ih]
  rw [neqAllFormula, hfold]
  constructor
  · intro hall i j hij
    by_contra hne
    exact hall (i, j) (Multiset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hij
  · intro hinj p hp heq
    exact (Finset.mem_filter.mp (Multiset.mem_toList.mp hp)).2 (hinj heq)

/-- Helper: given a CSP instance `G` satisfied in `N ⊨ L.completeTheory M` by `σ` whose image on
`G.vars` lies in an injective `vals : Fin k → N`, there exists an injective `a : Fin k → M`
satisfying `G` via the same index assignment. -/
private theorem exists_injective_in_completeTheory_model {L : Language.{u, v}}
    {M : Type w} {N : Type*} [Nonempty M] [Nonempty N] [L.Structure M] [L.Structure N]
    (hN : N ⊨ L.completeTheory M) (G : CSP (AtomSym L) ℕ) {k : ℕ}
    (vals : Fin k → N) (hvals_inj : Function.Injective vals)
    (idx : ℕ → Fin k) (σ : ℕ → N) (hσ_eq : ∀ v ∈ G.vars, vals (idx v) = σ v)
    (hG_sat : InstanceSatisfied σ G) :
    ∃ a : Fin k → M, Function.Injective a ∧
      InstanceSatisfied (fun v => a (idx v)) G := by
  classical
  let G' : CSP (AtomSym L) ℕ := G.relabel fun v => (idx v).1
  let φ : L.Sentence := (neqAllFormula L k ⊓ instanceFormula k G').exs
  have hG'_vars : ∀ c ∈ G', ∀ v ∈ c.scope, v < k := by
    intro c hc v hv
    obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨v₀, _, rfl⟩ := List.mem_map.mp hv
    exact (idx v₀).2
  have hN_sat : N ⊨ φ := by
    rw [Sentence.Realize, BoundedFormula.realize_exs]
    have hemp : (default : Empty → N) = Empty.elim := Subsingleton.elim _ _
    rw [hemp]
    refine ⟨vals, ?_⟩
    rw [BoundedFormula.realize_inf]
    refine ⟨(realize_neqAllFormula_iff vals).mpr hvals_inj, ?_⟩
    let σ_idx : ℕ → N := fun n => if h : n < k then vals ⟨n, h⟩ else Classical.arbitrary N
    rw [realize_instanceFormula_iff G' hG'_vars vals σ_idx (fun v hv => by simp [σ_idx, hv]),
      InstanceSatisfied.relabel_iff]
    refine (InstanceSatisfied.congr ?_).mpr hG_sat
    intro v hv
    simp only [Function.comp_apply, σ_idx, Fin.is_lt, ↓reduceDIte, Fin.eta]
    exact hσ_eq v hv
  have hM_sat : M ⊨ φ := (@realize_iff_of_model_completeTheory L M N _ _ hN φ).mp hN_sat
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hM_sat
  have hempM : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hempM] at hM_sat
  obtain ⟨a, ha⟩ := hM_sat
  rw [BoundedFormula.realize_inf] at ha
  refine ⟨a, (realize_neqAllFormula_iff a).mp ha.1, ?_⟩
  let σa : ℕ → M := fun n => if h : n < k then a ⟨n, h⟩ else Classical.arbitrary M
  have hsat' : InstanceSatisfied σa G' :=
    (realize_instanceFormula_iff G' hG'_vars a σa (fun v hv => by simp [σa, hv])).mp ha.2
  rw [InstanceSatisfied.relabel_iff] at hsat'
  refine (InstanceSatisfied.congr ?_).mp hsat'
  intro v _
  simp [σa]

/-- **Generic combination preserves the CSP of the union theory.** If `B` is a generic combination
of $\omega$-categorical structures `M₁` and `M₂`, then `StructureCSP (L₁.sum L₂) B` equals
`TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory M₁) (L₂.completeTheory M₂))`. -/
theorem structureCSP_genericCombination_eq_union
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M₁ : Type w₁} {M₂ : Type w₂} {B : Type w}
    [L₁.Structure M₁] [L₂.Structure M₂] [(L₁.sum L₂).Structure B]
    [Nonempty M₁] [Nonempty M₂] [Nonempty B]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂)
    (hgc : IsGenericCombination L₁ L₂ M₁ M₂ B) :
    StructureCSP (L₁.sum L₂) B =
      TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory M₁) (L₂.completeTheory M₂)) := by
  classical
  ext F
  constructor
  · rintro ⟨hF, σ, hσ⟩
    have hmod : B ⊨ unionOfTheories (L₁.completeTheory M₁) (L₂.completeTheory M₂) :=
      hgc.models_unionTheory
    exact mem_theoryCSP_of_model hF σ hσ
  · intro hF
    refine ⟨hF.1, ?_⟩
    obtain ⟨N, _, _, hN, σ, hσ⟩ := exists_model_of_mem_theoryCSP hF
    let _ : L₁.Structure N := leftReduct L₁ L₂ N
    let _ : L₂.Structure N := rightReduct L₁ L₂ N
    have hN1 : @Theory.Model L₁ N (leftReduct L₁ L₂ N) (L₁.completeTheory M₁) := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl N (leftReduct L₁ L₂ N) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl N
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) N (leftReduct L₁ L₂ N) _ LHom.sumInl _
        (L₁.completeTheory M₁)).mp (Theory.model_union_iff.mp hN).1
    have hN2 : @Theory.Model L₂ N (rightReduct L₁ L₂ N) (L₂.completeTheory M₂) := by
      have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr N (rightReduct L₁ L₂ N) _ :=
        LHom.isExpansionOn_reduct LHom.sumInr N
      exact (@LHom.onTheory_model L₂ (L₁.sum L₂) N (rightReduct L₁ L₂ N) _ LHom.sumInr _
        (L₂.completeTheory M₂)).mp (Theory.model_union_iff.mp hN).2
    rcases (instanceSatisfied_sum_iff σ F).mp hσ with ⟨hF1, hF2⟩
    let V : Finset N := F.vars.toFinset.image σ
    by_cases hV : V.Nonempty
    · let k := V.card
      have hk : 0 < k := hV.card_pos
      let eV : Fin k ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
      let vals : Fin k → N := fun i => (eV i).1
      have hvals_inj : Function.Injective vals := fun i j hij => eV.injective (Subtype.ext hij)
      let idx : ℕ → Fin k := fun v =>
        if h : σ v ∈ V then eV.symm ⟨σ v, h⟩ else ⟨0, hk⟩
      have hidx_eq : ∀ v ∈ F.vars, vals (idx v) = σ v := fun v hv => by
        have hvV : σ v ∈ V := Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hv)
        simp [idx, vals, hvV]
      obtain ⟨a, ha_inj, ha_sat⟩ :=
        exists_injective_in_completeTheory_model hN1 (projectLeft F) vals hvals_inj idx σ
          (fun v hv => hidx_eq v (mem_vars_of_mem_projectLeft hv)) hF1
      obtain ⟨b, hb_inj, hb_sat⟩ :=
        exists_injective_in_completeTheory_model hN2 (projectRight F) vals hvals_inj idx σ
          (fun v hv => hidx_eq v (mem_vars_of_mem_projectRight hv)) hF2
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hgc.reduct_equivs hcat₁ hcat₂
      let _ : L₁.Structure B := leftReduct L₁ L₂ B
      let _ : L₂.Structure B := rightReduct L₁ L₂ B
      let t₁ : Fin k → B := fun i => e₁.symm (a i)
      let t₂ : Fin k → B := fun i => e₂.symm (b i)
      have hker : ∀ i j : Fin k, t₁ i = t₁ j ↔ t₂ i = t₂ j := fun i j => by
        simp [t₁, t₂, ha_inj.eq_iff, hb_inj.eq_iff]
      obtain ⟨g₁, g₂, _, _, hmatch⟩ :=
        hgc.exists_orbit_inter_over_params Fin.elim0 t₁ t₂
          (fun _ ⟨i, _⟩ => Fin.elim0 i) (fun _ ⟨i, _⟩ => Fin.elim0 i) hker
      let σB : ℕ → B := fun v => g₁ (t₁ (idx v))
      refine ⟨σB, (instanceSatisfied_sum_iff σB F).mpr ⟨?_, ?_⟩⟩
      · have ht1 : InstanceSatisfied (fun v => t₁ (idx v)) (projectLeft F) := by
          have h1 : e₁ ∘ (fun v => t₁ (idx v)) = fun v => a (idx v) := by
            ext v; simp [t₁]
          exact (InstanceSatisfied.map_equiv e₁).mp (h1 ▸ ha_sat)
        exact (InstanceSatisfied.map_equiv g₁).mpr ht1
      · have ht2 : InstanceSatisfied (fun v => t₂ (idx v)) (projectRight F) := by
          have h2 : e₂ ∘ (fun v => t₂ (idx v)) = fun v => b (idx v) := by
            ext v; simp [t₂]
          exact (InstanceSatisfied.map_equiv e₂).mp (h2 ▸ hb_sat)
        have hσB : σB = g₂ ∘ fun v => t₂ (idx v) := by
          ext v; exact congrFun hmatch (idx v)
        rw [hσB]
        exact (InstanceSatisfied.map_equiv g₂).mpr ht2
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      have hvars_nil : F.vars = [] := by
        cases hv : F.vars with
        | nil => rfl
        | cons x _ =>
          have hx : σ x ∈ V :=
            Finset.mem_image_of_mem σ (List.mem_toFinset.mpr (hv ▸ List.mem_cons_self))
          exact absurd (hV ▸ hx) (Finset.notMem_empty _)
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hgc.reduct_equivs hcat₁ hcat₂
      let _ : L₁.Structure B := leftReduct L₁ L₂ B
      let _ : L₂.Structure B := rightReduct L₁ L₂ B
      have hM1_sat : InstanceSatisfied (fun _ => Classical.arbitrary M₁) (projectLeft F) := by
        have hM1 : M₁ ⊨ instanceSentence (projectLeft F) :=
          (@realize_iff_of_model_completeTheory L₁ M₁ N _ _ hN1 _).mp
            ((realize_instanceSentence_iff (projectLeft F)).mpr ⟨σ, hF1⟩)
        obtain ⟨τ, hτ⟩ := (realize_instanceSentence_iff (projectLeft F)).mp hM1
        exact (InstanceSatisfied.congr fun v hv =>
          absurd (hvars_nil ▸ mem_vars_of_mem_projectLeft hv) List.not_mem_nil).mp hτ
      have hM2_sat : InstanceSatisfied (fun _ => Classical.arbitrary M₂) (projectRight F) := by
        have hM2 : M₂ ⊨ instanceSentence (projectRight F) :=
          (@realize_iff_of_model_completeTheory L₂ M₂ N _ _ hN2 _).mp
            ((realize_instanceSentence_iff (projectRight F)).mpr ⟨σ, hF2⟩)
        obtain ⟨τ, hτ⟩ := (realize_instanceSentence_iff (projectRight F)).mp hM2
        exact (InstanceSatisfied.congr fun v hv =>
          absurd (hvars_nil ▸ mem_vars_of_mem_projectRight hv) List.not_mem_nil).mp hτ
      let σB : ℕ → B := fun _ => Classical.arbitrary B
      refine ⟨σB, (instanceSatisfied_sum_iff σB F).mpr ⟨?_, ?_⟩⟩
      · exact (InstanceSatisfied.map_equiv e₁).mp
          ((InstanceSatisfied.congr fun v hv =>
            absurd (hvars_nil ▸ mem_vars_of_mem_projectLeft hv) List.not_mem_nil).mpr hM1_sat)
      · exact (InstanceSatisfied.map_equiv e₂).mp
          ((InstanceSatisfied.congr fun v hv =>
            absurd (hvars_nil ▸ mem_vars_of_mem_projectRight hv) List.not_mem_nil).mpr hM2_sat)

end CSPSemantics

section IndependenceAndCompatibility

/-- Disequality `≠` is **independent** from a first-order theory `T` if for every satisfiable
well-formed CSP instance `F ∈ TheoryCSP L T` and every finite set `P` of variable pairs, whenever
`F ∧ x ≠ y` is satisfiable in some model of `T` for each `(x, y) ∈ P`, the joint conjunction
`F ∧ ⋀_{(x, y) ∈ P} x ≠ y` is satisfiable in a single model of `T`. -/
@[expose] def IsDiseqIndependent (L : Language.{u, v}) (T : L.Theory) : Prop :=
  ∀ (F : CSP (AtomSym L) ℕ), F ∈ TheoryCSP L T → ∀ (P : Finset (ℕ × ℕ)),
    (∀ p ∈ P, ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M),
      M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F ∧ σ p.1 ≠ σ p.2) →
    ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M),
      M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ F ∧ ∀ p ∈ P, σ p.1 ≠ σ p.2

private noncomputable def instanceAndNeqSentence {L : Language.{u, v}}
    (F : CSP (AtomSym L) ℕ) (P : Finset (ℕ × ℕ)) : L.Sentence :=
  let Nmax : ℕ := max (maxVar F) (P.sup fun p => max p.1 p.2) + 1
  let neqForm : L.BoundedFormula Empty Nmax :=
    P.val.toList.foldr (fun p acc =>
      if h1 : p.1 < Nmax then
        if h2 : p.2 < Nmax then
          ((Term.var (Sum.inr (⟨p.1, h1⟩ : Fin Nmax))).bdEqual
            (Term.var (Sum.inr (⟨p.2, h2⟩ : Fin Nmax)))).not ⊓ acc
        else ⊥
      else ⊥) (⊤ : L.BoundedFormula Empty Nmax)
  (instanceFormula Nmax F ⊓ neqForm).exs

private theorem realize_instanceAndNeqSentence_iff {L : Language.{u, v}}
    {A : Type*} [Nonempty A] [L.Structure A]
    (F : CSP (AtomSym L) ℕ) (P : Finset (ℕ × ℕ)) :
    A ⊨ instanceAndNeqSentence F P ↔
      ∃ σ : ℕ → A, InstanceSatisfied σ F ∧ ∀ p ∈ P, σ p.1 ≠ σ p.2 := by
  classical
  let Nmax : ℕ := max (maxVar F) (P.sup fun p => max p.1 p.2) + 1
  have hF_vars : ∀ c ∈ F, ∀ v ∈ c.scope, v < Nmax := fun c hc v hv =>
    Nat.lt_succ_of_le ((le_maxVar_of_mem_vars (List.mem_flatMap.mpr ⟨c, hc, hv⟩)).trans
      (le_max_left _ _))
  have hP_vars : ∀ p ∈ P, p.1 < Nmax ∧ p.2 < Nmax := fun p hp => by
    have hle : max p.1 p.2 ≤ P.sup fun q => max q.1 q.2 :=
      Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp
    exact ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans (hle.trans (le_max_right _ _))),
      Nat.lt_succ_of_le ((le_max_right _ _).trans (hle.trans (le_max_right _ _)))⟩
  have hneq : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 < Nmax ∧ p.2 < Nmax) →
      ∀ (xs : Fin Nmax → A) (σ : ℕ → A),
        (∀ (v : ℕ) (hv : v < Nmax), σ v = xs ⟨v, hv⟩) →
        ((l.foldr (fun p acc =>
          if h1 : p.1 < Nmax then
            if h2 : p.2 < Nmax then
              ((Term.var (Sum.inr (⟨p.1, h1⟩ : Fin Nmax))).bdEqual
                (Term.var (Sum.inr (⟨p.2, h2⟩ : Fin Nmax)))).not ⊓ acc
            else ⊥
          else ⊥) (⊤ : L.BoundedFormula Empty Nmax)).Realize Empty.elim xs ↔
          ∀ p ∈ l, σ p.1 ≠ σ p.2) := by
    intro l hl xs σ hσ
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨h1, h2⟩ := hl p List.mem_cons_self
      simp only [List.foldr_cons, h1, h2, ↓reduceDIte, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inr, List.mem_cons, forall_eq_or_imp]
      rw [hσ p.1 h1, hσ p.2 h2, ih fun q hq => hl q (List.mem_cons_of_mem p hq)]
  rw [Sentence.Realize, instanceAndNeqSentence, BoundedFormula.realize_exs]
  have hemp : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
  rw [hemp]
  constructor
  · rintro ⟨xs, hxs⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    let σ : ℕ → A := fun v => if h : v < Nmax then xs ⟨v, h⟩ else a₀
    rw [BoundedFormula.realize_inf] at hxs
    refine ⟨σ, (realize_instanceFormula_iff F hF_vars xs σ
      (fun v hv => by simp [σ, hv])).mp hxs.1, fun p hp => ?_⟩
    exact ((hneq P.val.toList (fun q hq => hP_vars q (Multiset.mem_toList.mp hq)) xs σ
      (fun v hv => by simp [σ, hv])).mp hxs.2) p (Multiset.mem_toList.mpr hp)
  · rintro ⟨σ, hσF, hσP⟩
    let xs : Fin Nmax → A := fun i => σ i.1
    refine ⟨xs, ?_⟩
    rw [BoundedFormula.realize_inf]
    exact ⟨(realize_instanceFormula_iff F hF_vars xs σ fun _ _ => rfl).mpr hσF,
      (hneq P.val.toList (fun q hq => hP_vars q (Multiset.mem_toList.mp hq)) xs σ
        fun _ _ => rfl).mpr fun p hp => hσP p (Multiset.mem_toList.mp hp)⟩

/-- Every nonempty structure with a binary injective polymorphism has disequality independent from
its complete theory. -/
theorem isDiseqIndependent_of_hasBinaryInjectivePolymorphism {L : Language.{u, v}} {M : Type w}
    [Nonempty M] [L.Structure M] (hbin : HasBinaryInjectivePolymorphism L M) :
    IsDiseqIndependent L (L.completeTheory M) := by
  classical
  obtain ⟨f, hf_inj, hf_pol⟩ := hbin
  have htransfer : ∀ (F : CSP (AtomSym L) ℕ) (P : Finset (ℕ × ℕ)),
      (∃ σ : ℕ → M, InstanceSatisfied σ F ∧ ∀ p ∈ P, σ p.1 ≠ σ p.2) ↔
      (∃ (N : Type (max u v)) (_ : Nonempty N) (_ : L.Structure N),
        N ⊨ L.completeTheory M ∧ ∃ σ : ℕ → N, InstanceSatisfied σ F ∧
          ∀ p ∈ P, σ p.1 ≠ σ p.2) := by
    intro F P
    let φ : L.Sentence := instanceAndNeqSentence F P
    constructor
    · intro hM
      have hsat : (L.completeTheory M ∪ {φ}).IsSatisfiable := by
        have : M ⊨ (L.completeTheory M ∪ {φ}) := by
          rw [Theory.model_union_iff, Theory.model_singleton_iff]
          exact ⟨inferInstance, (realize_instanceAndNeqSentence_iff F P).mpr hM⟩
        exact Theory.Model.isSatisfiable M
      obtain ⟨N⟩ := hsat
      have hN : N ⊨ (L.completeTheory M ∪ {φ}) := inferInstance
      rw [Theory.model_union_iff, Theory.model_singleton_iff] at hN
      exact ⟨N, inferInstance, inferInstance, hN.1,
        (realize_instanceAndNeqSentence_iff F P).mp hN.2⟩
    · rintro ⟨N, _, _, hN, hNsat⟩
      exact (realize_instanceAndNeqSentence_iff F P).mp
        ((@realize_iff_of_model_completeTheory L M N _ _ hN φ).mp
          ((realize_instanceAndNeqSentence_iff F P).mpr hNsat))
  have hcomb : ∀ (F : CSP (AtomSym L) ℕ) (σ₁ σ₂ : ℕ → M),
      InstanceSatisfied σ₁ F → InstanceSatisfied σ₂ F →
      InstanceSatisfied (fun v => f ![σ₁ v, σ₂ v]) F := by
    intro F σ₁ σ₂ h1 h2 c hc
    cases hr : c.rel with
    | falsum => exact False.elim (by simpa [ConstraintHolds, hr] using h1 c hc)
    | eq =>
      obtain ⟨hlen, heq1⟩ := by simpa [ConstraintHolds, hr] using h1 c hc
      obtain ⟨_, heq2⟩ := by simpa [ConstraintHolds, hr] using h2 c hc
      simp only [ConstraintHolds, hr]
      exact ⟨hlen, by rw [heq1, heq2]⟩
    | rel k r =>
      obtain ⟨hlen, hrel1⟩ := by simpa [ConstraintHolds, hr] using h1 c hc
      obtain ⟨_, hrel2⟩ := by simpa [ConstraintHolds, hr] using h2 c hc
      simp only [ConstraintHolds, hr]
      refine ⟨hlen, ?_⟩
      let rows : Fin 2 → Fin k → M := ![fun i => σ₁ (c.scope[i.1]'(hlen ▸ i.2)),
        fun i => σ₂ (c.scope[i.1]'(hlen ▸ i.2))]
      have hrows : ∀ j : Fin 2, Structure.RelMap r (rows j) := fun j => by
        fin_cases j
        · exact hrel1
        · exact hrel2
      have hpol : Structure.RelMap r (fun i => f fun j => rows j i) := hf_pol.2 r rows hrows
      convert hpol using 1
      ext i; congr 1; ext j; fin_cases j <;> rfl
  intro F hFsat P hP
  rw [← htransfer F P]
  have hF_M : ∃ σ : ℕ → M, InstanceSatisfied σ F :=
    (structureCSP_eq_theoryCSP_completeTheory (L := L) (M := M) ▸ hFsat).2
  induction P using Finset.induction with
  | empty =>
    obtain ⟨σ, hσ⟩ := hF_M
    exact ⟨σ, hσ, fun _ h => nomatch h⟩
  | insert p P' _ ih =>
    obtain ⟨σ₁, hσ₁F, hσ₁P'⟩ := ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp_M : ∃ σ : ℕ → M, InstanceSatisfied σ F ∧ σ p.1 ≠ σ p.2 := by
      have h := (htransfer F {p}).mpr (by
        obtain ⟨N, hne, hst, hNT, σ, hσF, hσp⟩ := hP p (Finset.mem_insert_self p P')
        exact ⟨N, hne, hst, hNT, σ, hσF, fun q hq => by
          rw [Finset.mem_singleton.mp hq]; exact hσp⟩)
      obtain ⟨σ, hσF, hσp⟩ := h
      exact ⟨σ, hσF, hσp p (Finset.mem_singleton_self p)⟩
    obtain ⟨σ₂, hσ₂F, hσ₂p⟩ := hp_M
    refine ⟨fun v => f ![σ₁ v, σ₂ v], hcomb F σ₁ σ₂ hσ₁F hσ₂F, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · intro heq
      have hinj := hf_inj heq
      exact hσ₂p (congrFun hinj 1)
    · intro heq
      have hinj := hf_inj heq
      exact hσ₁P' q hq' (congrFun hinj 0)

/-- Disequality `≠` has an **existential positive definition** in a first-order theory `T` if
there is a finite disjunction of primitive positive formulas (`ds : List (PPFormula L (Fin 2))`)
that defines `≠` in every model of `T`. -/
@[expose] def HasEPDefOfNe (L : Language.{u, v}) (T : L.Theory) : Prop :=
  ∃ ds : List (PPFormula L (Fin 2)),
    ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M],
      M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b]

/-- Two theories `T₁` and `T₂` are **cardinality compatible** if whenever `F₁ ∈ TheoryCSP L₁ T₁`
and `F₂ ∈ TheoryCSP L₂ T₂`, there exist models `M₁ ⊨ T₁` and `M₂ ⊨ T₂` of equal cardinality
satisfying `F₁` and `F₂` respectively. -/
@[expose] def AreCardinalityCompatible
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∀ (F₁ : CSP (AtomSym L₁) ℕ) (F₂ : CSP (AtomSym L₂) ℕ),
    F₁ ∈ TheoryCSP L₁ T₁ → F₂ ∈ TheoryCSP L₂ T₂ →
    ∃ (M₁ : Type (max u₁ v₁)) (M₂ : Type (max u₂ v₂))
      (_ : Nonempty M₁) (_ : Nonempty M₂)
      (_ : L₁.Structure M₁) (_ : L₂.Structure M₂),
      Nonempty (M₁ ≃ M₂) ∧ M₁ ⊨ T₁ ∧ M₂ ⊨ T₂ ∧
      (∃ σ₁ : ℕ → M₁, InstanceSatisfied σ₁ F₁) ∧
      (∃ σ₂ : ℕ → M₂, InstanceSatisfied σ₂ F₂)

/-- Complete theories of any two nonempty equinumerous structures in `Type 0` are cardinality
compatible. -/
theorem areCardinalityCompatible_completeTheory_of_equiv
    {L₁ : Language.{0, 0}} {L₂ : Language.{0, 0}}
    {M₁ M₂ : Type} [Nonempty M₁] [Nonempty M₂]
    [L₁.Structure M₁] [L₂.Structure M₂] (e : M₁ ≃ M₂) :
    AreCardinalityCompatible (L₁.completeTheory M₁) (L₂.completeTheory M₂) := by
  intro F₁ F₂ hF₁ hF₂
  rw [← structureCSP_eq_theoryCSP_completeTheory] at hF₁ hF₂
  exact ⟨M₁, M₂, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨e⟩, inferInstance, inferInstance, hF₁.2, hF₂.2⟩

end IndependenceAndCompatibility

section PPInstantiation

/-- Variable index assigned to a free or existentially quantified variable in `Fin n ⊕ Fin m`. -/
@[expose] def ppVarIndex {n m : ℕ} (args : List ℕ) (base : ℕ) : Fin n ⊕ Fin m → ℕ
  | Sum.inl i => args.getD i.1 0
  | Sum.inr j => base + j.1

/-- Instantiate a single `PPAtom L (Fin n ⊕ Fin m)` under free-variable vector `args` and fresh
existential variable offset `base`. -/
@[expose] def instPPAtom {L : Language.{u, v}} {n m : ℕ}
    (args : List ℕ) (base : ℕ) : PPAtom L (Fin n ⊕ Fin m) → Constraint (AtomSym L) ℕ
  | .falsum => ⟨.falsum, []⟩
  | .varEq x y => ⟨.eq, [ppVarIndex args base x, ppVarIndex args base y]⟩
  | .rel (k := k) r tup => ⟨.rel k r, List.ofFn fun idx => ppVarIndex args base (tup idx)⟩

/-- Instantiate a `PPFormula L (Fin n)` on argument variable list `args` with fresh existential
variables `base, base + 1, ..., base + φ.numQuant - 1`. -/
@[expose] def instPPFormula {L : Language.{u, v}} {n : ℕ}
    (φ : PPFormula L (Fin n)) (args : List ℕ) (base : ℕ) : CSP (AtomSym L) ℕ :=
  φ.atoms.map (instPPAtom args base)

theorem wellFormed_instPPFormula {L : Language.{u, v}} {n : ℕ}
    (φ : PPFormula L (Fin n)) (args : List ℕ) (base : ℕ) :
    (instPPFormula φ args base).WellFormed (atomArity (L := L)) := by
  intro c hc
  obtain ⟨at_, _, rfl⟩ := List.mem_map.mp hc
  cases at_ with
  | falsum => rfl
  | varEq x y => rfl
  | rel r tup => simp [instPPAtom, atomArity]

theorem instanceSatisfied_instPPFormula_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} (φ : PPFormula L (Fin n)) (args : List ℕ) (hlen : args.length = n)
    (base : ℕ) (σ : ℕ → M) :
    InstanceSatisfied σ (instPPFormula φ args base) ↔
      ∀ at_ ∈ φ.atoms,
        at_.Realize M (Sum.elim (fun i : Fin n => σ (args[i.1]'(hlen ▸ i.2)))
          (fun j : Fin φ.numQuant => σ (base + j.1))) := by
  have hvar : ∀ (v : Fin n ⊕ Fin φ.numQuant),
      σ (ppVarIndex args base v) =
        Sum.elim (fun a : Fin n => σ (args[a.1]'(hlen ▸ a.2)))
          (fun j : Fin φ.numQuant => σ (base + j.1)) v := by
    rintro (i | j)
    · dsimp only [ppVarIndex, Sum.elim_inl]
      have hi : i.1 < args.length := hlen.symm ▸ i.2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · rfl
  simp only [InstanceSatisfied, instPPFormula, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun at_ _ => ?_
  cases at_ with
  | falsum => simp [instPPAtom, ConstraintHolds]
  | varEq x y =>
    simp only [instPPAtom, ConstraintHolds, PPAtom.realize_varEq, List.length_cons,
      List.length_nil, Nat.reduceAdd, exists_true_left, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [hvar x, hvar y]
  | rel r tup =>
    simp only [instPPAtom, ConstraintHolds, PPAtom.realize_rel, List.length_ofFn,
      exists_true_left, List.getElem_ofFn]
    have hfun : (fun idx => σ (ppVarIndex args base (tup idx))) =
        (Sum.elim (fun a : Fin n => σ (args[a.1]'(hlen ▸ a.2)))
          (fun j : Fin φ.numQuant => σ (base + j.1))) ∘ tup :=
      funext fun idx => hvar (tup idx)
    rw [hfun]

theorem mem_vars_instPPFormula_lt {L : Language.{u, v}} {n : ℕ}
    (φ : PPFormula L (Fin n)) (args : List ℕ) (base : ℕ) (v : ℕ)
    (hv : v ∈ (instPPFormula φ args base).vars) :
    (v ∈ args ∨ v = 0) ∨ (base ≤ v ∧ v < base + φ.numQuant) := by
  obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
  obtain ⟨at_, _, rfl⟩ := List.mem_map.mp hc
  have hvarOf : ∀ x : Fin n ⊕ Fin φ.numQuant,
      (ppVarIndex args base x ∈ args ∨ ppVarIndex args base x = 0) ∨
        (base ≤ ppVarIndex args base x ∧ ppVarIndex args base x < base + φ.numQuant) := by
    rintro (i | j)
    · left
      dsimp only [ppVarIndex]
      by_cases hlen : i.1 < args.length
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        exact List.getElem_mem hlen
      · right
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlen)]
        rfl
    · right; dsimp only [ppVarIndex]; omega
  cases at_ with
  | falsum => simp [instPPAtom] at hvc
  | varEq x y =>
    simp only [instPPAtom, List.mem_cons, List.not_mem_nil, or_false] at hvc
    rcases hvc with rfl | rfl
    · exact hvarOf x
    · exact hvarOf y
  | rel r tup =>
    simp only [instPPAtom, List.mem_ofFn] at hvc
    rcases hvc with ⟨idx, rfl⟩
    exact hvarOf (tup idx)

/-- Polynomial-time computability of `CSP.vars`. -/
theorem computableInPolyTime_cspVars {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (CSP.vars (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encList encNat) := by
  unfold CSP.vars
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
    (encConstraint_scope_polyTime (ComputableInPolyTime.snd (encCSP encRel encNat)
      (encConstraint encRel encNat)))

/-- Polynomial-time computability of `maxVar` via a prefix-bounded left fold. -/
theorem computableInPolyTime_maxVar {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (maxVar (Rel := Rel)) (encCSP encRel encNat) encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encNat encNat) encBool := by fun_prop
    have hite := hle.ite (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat)
    refine hite.of_enc_eq fun p => ?_
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, le_of_not_ge h]
  have hvars := computableInPolyTime_cspVars encRel
  have hbound : PolyBounded (fun F : CSP Rel ℕ => (encCSP encRel encNat F).length)
      (fun F : CSP Rel ℕ => (encList encNat F.vars).length) :=
    hvars.polyBounded_length
  have hfold_mem : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl max acc = acc ∨ l.foldl max acc ∈ l := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons a l ih =>
      intro acc
      rcases ih (max acc a) with h | h
      · rw [List.foldl_cons, h]
        rcases le_total acc a with hle | hle
        · right; rw [max_eq_right hle]; exact List.mem_cons_self
        · left; exact max_eq_left hle
      · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem a h
  unfold maxVar
  exact ComputableInPolyTime.foldl' hvars (ComputableInPolyTime.const 0) hstep hbound
    (fun F i _ => by
      rcases hfold_mem (F.vars.take i) 0 with h0 | hmem
      · rw [h0]; exact Nat.zero_le _
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
          F.vars _ (List.mem_of_mem_take hmem)))

/-- Polynomial-time computability of instantiating a fixed `PPFormula L (Fin n)` on computed
arguments and fresh variable offset. -/
theorem computableInPolyTime_instPPFormula {L : Language.{0, 0}} {γ : Type} {n : ℕ}
    {encIn : γ ↪ List Bool} (encL : AtomSym L ↪ List Bool) (φ : PPFormula L (Fin n))
    {args : γ → List ℕ} {base : γ → ℕ}
    (hargs : ComputableInPolyTime args encIn (encList encNat))
    (hbase : ComputableInPolyTime base encIn encNat) :
    ComputableInPolyTime (fun x => instPPFormula φ (args x) (base x))
      encIn (encCSP encL encNat) := by
  have hvar : ∀ v : Fin n ⊕ Fin φ.numQuant,
      ComputableInPolyTime (fun x => ppVarIndex (args x) (base x) v) encIn encNat := by
    rintro (i | j)
    · exact (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hargs.prod (ComputableInPolyTime.const i.1))
    · exact ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const j.1)
  unfold instPPFormula
  refine ComputableInPolyTime.mapConst φ.atoms fun at_ _ => ?_
  cases at_ with
  | falsum =>
    exact ComputableInPolyTime.const (⟨AtomSym.falsum, []⟩ : Constraint (AtomSym L) ℕ)
  | varEq x y =>
    unfold instPPAtom
    exact encConstraint_mk_polyTime (ComputableInPolyTime.const (AtomSym.eq : AtomSym L))
      ((ComputableInPolyTime.cons encNat).comp
        ((hvar x).prod ((ComputableInPolyTime.cons encNat).comp
          ((hvar y).prod (ComputableInPolyTime.const [])))))
  | @rel k r tup =>
    unfold instPPAtom
    have hscope : ComputableInPolyTime
        (fun x => (List.finRange k).map fun idx => ppVarIndex (args x) (base x) (tup idx))
        encIn (encList encNat) :=
      ComputableInPolyTime.mapConst (List.finRange k) fun idx _ => hvar (tup idx)
    refine encConstraint_mk_polyTime (ComputableInPolyTime.const (AtomSym.rel k r)) ?_
    refine hscope.of_enc_eq fun x => ?_
    congr 1
    exact List.ofFn_eq_map (f := fun idx : Fin k => ppVarIndex (args x) (base x) (tup idx))

end PPInstantiation

end PaperLib.CSP
