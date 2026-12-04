module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Definite Horn Theories, Term-Model Completeness, Feasibility, and Semantic Termination

This module develops the syntax, model theory, proof theory, feasibility semantics, and semantic
termination certificates of definite first-order Horn clauses over arbitrary first-order languages
`L : Language.{u, v}` and variable types `α : Type w` inside `namespace FirstOrder.Language`,
building on `Mathlib.ModelTheory` and `PaperLib.Logic.ProofTheory.Rewriting`.

All results are proved under standard Lean axioms.

## Main declarations

* `FirstOrder.Language.RelAtom`, `RelAtom.toFormula`, `RelAtom.Realize`, `RelAtom.subst`,
  `RelAtom.relabel`, `RelAtom.varFinset`, `RelAtom.toBoundedFormula`: atomic relational
  formulas and their operations.
* `FirstOrder.Language.HornClause`, `HornClause.varFinset`, `HornClause.Realize`,
  `HornClause.toSentence`, `HornClause.realize_toSentence_iff`, `HornTheory`,
  `model_hornTheory_iff`: definite Horn clauses, universal closure sentences, and Horn theories.
* `FirstOrder.Language.HornDerives`, `HornDerives.mono`, `HornDerives.subst`,
  `HornDerives.sound`, `hornDerives_iff_models_atom`, `hornDerives_iff_of_rel_closed`:
  bottom-up Horn derivability, least term-model completeness, and predicate-dependency
  conservativity.
* `FirstOrder.Language.IsFeasible`, `IsInfeasible`, `isFeasible_hornTheory_iff`,
  `isInfeasible_of_model`, `isTerminating_of_wellFounded_model`: feasibility, semantic
  infeasibility, and semantic termination certificates.
* `FirstOrder.Language.exists_hornDerives_and_models_atom`, `exists_hornTheory_isInfeasible`,
  `exists_hornTheory_isTerminating`: non-vacuity witnesses.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

section TermHelpers

variable {L : Language.{u, v}} {α : Type w}

private lemma term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [Term.subst, ih]

private lemma term_subst_subst {β γ : Type*} (t : L.Term α) (σ : α → L.Term β)
    (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [Term.subst, ih]

private lemma term_relabel_eq_subst {β : Type*} (t : L.Term α) (g : α → β) :
    t.relabel g = t.subst (Term.var ∘ g) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [Term.relabel, Term.subst, ih]

private lemma term_realize_eq_of_eq_on_varFinset {M : Type*} [L.Structure M] [DecidableEq α]
    (t : L.Term α) {v₁ v₂ : α → M} (h : ∀ x ∈ t.varFinset, v₁ x = v₂ x) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var x => exact h x (Finset.mem_singleton_self x)
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    exact ih i fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

private lemma term_subst_eq_of_eq_on_varFinset {β : Type*} [DecidableEq α]
    (t : L.Term α) {σ₁ σ₂ : α → L.Term β} (h : ∀ x ∈ t.varFinset, σ₁ x = σ₂ x) :
    t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var x => exact h x (Finset.mem_singleton_self x)
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

end TermHelpers

section RelAtomSection

/-- An atomic relational formula `R(t₁, …, tₙ)` in a first-order language `L` over variables
`α`. -/
structure RelAtom (L : Language.{u, v}) (α : Type w) : Type max u v w where
  /-- The arity of the relation symbol. -/
  arity : ℕ
  /-- The relation symbol of the atomic formula. -/
  rel : L.Relations arity
  /-- The tuple of argument terms. -/
  args : Fin arity → L.Term α

namespace RelAtom

variable {L : Language.{u, v}} {α : Type w}

/-- Converts an atomic relational formula to a first-order formula `L.Formula α`. -/
def toFormula (a : RelAtom L α) : L.Formula α :=
  a.rel.formula a.args

/-- Definitional expansion of `RelAtom.toFormula`. -/
theorem toFormula_def (a : RelAtom L α) : a.toFormula = a.rel.formula a.args := rfl

/-- Tarski realization of an atomic relational formula `a` under a variable assignment `v`. -/
def Realize {M : Type*} [L.Structure M] (a : RelAtom L α) (v : α → M) : Prop :=
  Structure.RelMap a.rel (fun i ↦ (a.args i).realize v)

/-- Definitional expansion of `RelAtom.Realize`. -/
theorem realize_def {M : Type*} [L.Structure M] (a : RelAtom L α) (v : α → M) :
    a.Realize v = Structure.RelMap a.rel (fun i ↦ (a.args i).realize v) := rfl

/-- Substitutes variables in an atomic formula according to `σ`. -/
def subst {β : Type*} (a : RelAtom L α) (σ : α → L.Term β) : RelAtom L β :=
  ⟨a.arity, a.rel, fun i ↦ (a.args i).subst σ⟩

/-- Definitional expansion of `RelAtom.subst`. -/
theorem subst_def {β : Type*} (a : RelAtom L α) (σ : α → L.Term β) :
    a.subst σ = ⟨a.arity, a.rel, fun i ↦ (a.args i).subst σ⟩ := rfl

@[simp]
theorem subst_arity {β : Type*} (a : RelAtom L α) (σ : α → L.Term β) :
    (a.subst σ).arity = a.arity := rfl

@[simp]
theorem subst_rel {β : Type*} (a : RelAtom L α) (σ : α → L.Term β) :
    (a.subst σ).rel = a.rel := rfl

@[simp]
theorem subst_args {β : Type*} (a : RelAtom L α) (σ : α → L.Term β) (i : Fin a.arity) :
    (a.subst σ).args i = (a.args i).subst σ := rfl

/-- Relabels the variables of an atomic formula along `g : α → β`. -/
def relabel {β : Type*} (a : RelAtom L α) (g : α → β) : RelAtom L β :=
  ⟨a.arity, a.rel, fun i ↦ (a.args i).relabel g⟩

/-- Definitional expansion of `RelAtom.relabel`. -/
theorem relabel_def {β : Type*} (a : RelAtom L α) (g : α → β) :
    a.relabel g = ⟨a.arity, a.rel, fun i ↦ (a.args i).relabel g⟩ := rfl

@[simp]
theorem relabel_arity {β : Type*} (a : RelAtom L α) (g : α → β) :
    (a.relabel g).arity = a.arity := rfl

@[simp]
theorem relabel_rel {β : Type*} (a : RelAtom L α) (g : α → β) :
    (a.relabel g).rel = a.rel := rfl

@[simp]
theorem relabel_args {β : Type*} (a : RelAtom L α) (g : α → β) (i : Fin a.arity) :
    (a.relabel g).args i = (a.args i).relabel g := rfl

/-- The finite set of variables occurring in the argument terms of an atomic formula. -/
def varFinset [DecidableEq α] (a : RelAtom L α) : Finset α :=
  Finset.univ.biUnion fun i ↦ (a.args i).varFinset

/-- Definitional expansion of `RelAtom.varFinset`. -/
theorem varFinset_def [DecidableEq α] (a : RelAtom L α) :
    a.varFinset = Finset.univ.biUnion fun i ↦ (a.args i).varFinset := rfl

/-- Realization of `a.toFormula` coincides with `a.Realize`. -/
@[simp]
theorem realize_toFormula_iff {M : Type*} [L.Structure M] (a : RelAtom L α) (v : α → M) :
    a.toFormula.Realize v ↔ a.Realize v := by
  simp [RelAtom.toFormula, RelAtom.Realize]

/-- Substitution commutes with realization of atomic formulas. -/
@[simp]
theorem realize_subst {M : Type*} [L.Structure M] {β : Type*} (a : RelAtom L α)
    (σ : α → L.Term β) (v : β → M) :
    (a.subst σ).Realize v ↔ a.Realize (fun x ↦ (σ x).realize v) := by
  simp [RelAtom.Realize, RelAtom.subst, Term.realize_subst]

/-- Variable relabeling commutes with realization of atomic formulas. -/
@[simp]
theorem realize_relabel {M : Type*} [L.Structure M] {β : Type*} (a : RelAtom L α)
    (g : α → β) (v : β → M) :
    (a.relabel g).Realize v ↔ a.Realize (v ∘ g) := by
  simp [RelAtom.Realize, RelAtom.relabel, Term.realize_relabel]

/-- Substituting the identity variable map leaves an atomic formula unchanged. -/
@[simp]
theorem subst_id (a : RelAtom L α) : a.subst Term.var = a := by
  cases a with
  | mk n r ts =>
    simp only [RelAtom.subst]
    congr 1
    funext i
    exact term_subst_var (ts i)

/-- Iterated substitution on an atomic formula composes the substitutions. -/
@[simp]
theorem subst_subst {β γ : Type*} (a : RelAtom L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (a.subst σ).subst τ = a.subst (fun x ↦ (σ x).subst τ) := by
  cases a with
  | mk n r ts =>
    simp only [RelAtom.subst]
    congr 1
    funext i
    exact term_subst_subst (ts i) σ τ

/-- Relabeling an atomic formula along `g` equals substituting `Term.var ∘ g`. -/
theorem relabel_eq_subst {β : Type*} (a : RelAtom L α) (g : α → β) :
    a.relabel g = a.subst (Term.var ∘ g) := by
  cases a with
  | mk n r ts =>
    simp only [RelAtom.relabel, RelAtom.subst]
    congr 1
    funext i
    exact term_relabel_eq_subst (ts i) g

/-- Realization of an atomic formula depends only on the assignment on `a.varFinset`. -/
theorem realize_eq_of_eq_on_varFinset {M : Type*} [L.Structure M] [DecidableEq α]
    (a : RelAtom L α) {v₁ v₂ : α → M} (h : ∀ x ∈ a.varFinset, v₁ x = v₂ x) :
    a.Realize v₁ ↔ a.Realize v₂ := by
  simp only [RelAtom.Realize]
  have hargs : (fun i ↦ (a.args i).realize v₁) = (fun i ↦ (a.args i).realize v₂) := by
    funext i
    exact term_realize_eq_of_eq_on_varFinset (a.args i) fun x hx ↦
      h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  rw [hargs]

/-- Substitution on an atomic formula depends only on the values on `a.varFinset`. -/
theorem subst_eq_of_eq_on_varFinset {β : Type*} [DecidableEq α] (a : RelAtom L α)
    {σ₁ σ₂ : α → L.Term β} (h : ∀ x ∈ a.varFinset, σ₁ x = σ₂ x) :
    a.subst σ₁ = a.subst σ₂ := by
  cases a with
  | mk n r ts =>
    simp only [RelAtom.subst]
    congr 1
    funext i
    exact term_subst_eq_of_eq_on_varFinset (ts i) fun x hx ↦
      h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Converts an atomic formula whose variables lie in a finite set `s` into a closed bounded
formula with `s.card` bound variables indexed by an equivalence `e : s ≃ Fin s.card`. -/
def toBoundedFormula [DecidableEq α] {s : Finset α} (e : s ≃ Fin s.card)
    (a : RelAtom L α) (ha : a.varFinset ⊆ s) : L.BoundedFormula Empty s.card :=
  BoundedFormula.rel a.rel fun i ↦
    (a.args i).restrictVar fun x ↦
      Sum.inr (e ⟨x.1, ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩)⟩)

/-- Definitional expansion of `RelAtom.toBoundedFormula`. -/
theorem toBoundedFormula_def [DecidableEq α] {s : Finset α} (e : s ≃ Fin s.card)
    (a : RelAtom L α) (ha : a.varFinset ⊆ s) :
    a.toBoundedFormula e ha =
      BoundedFormula.rel a.rel fun i ↦
        (a.args i).restrictVar fun x ↦
          Sum.inr (e ⟨x.1, ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩)⟩) := rfl

/-- Realization of `a.toBoundedFormula e ha` agrees with `a.Realize v` whenever the bound-variable
tuple `xs` agrees with `v` on `s` via `e`. -/
theorem realize_toBoundedFormula {M : Type*} [L.Structure M] [DecidableEq α]
    {s : Finset α} (e : s ≃ Fin s.card) (a : RelAtom L α) (ha : a.varFinset ⊆ s)
    {v₀ : Empty → M} {xs : Fin s.card → M} {v : α → M}
    (hv : ∀ x : s, xs (e x) = v x.1) :
    (a.toBoundedFormula e ha).Realize v₀ xs ↔ a.Realize v := by
  simp only [RelAtom.toBoundedFormula, BoundedFormula.Realize, RelAtom.Realize]
  have hargs :
      (fun i ↦ ((a.args i).restrictVar fun x ↦
        Sum.inr (e ⟨x.1, ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩)⟩)).realize
          (Sum.elim v₀ xs)) =
      (fun i ↦ (a.args i).realize v) := by
    funext i
    exact Term.realize_restrictVar v fun x ↦ hv ⟨x.1, _⟩
  rw [hargs]

end RelAtom

end RelAtomSection

section HornClause

/-- A definite Horn clause `B₁ ∧ … ∧ Bₖ → H` consisting of a head atom `head` and a finite list
of body atoms `body`. -/
structure HornClause (L : Language.{u, v}) (α : Type w) : Type max u v w where
  /-- The positive head atom of the clause. -/
  head : RelAtom L α
  /-- The list of negative body atoms (premises) of the clause. -/
  body : List (RelAtom L α)

namespace HornClause

variable {L : Language.{u, v}} {α : Type w}

/-- The finite set of all variables occurring in the head or body of a Horn clause. -/
def varFinset [DecidableEq α] (c : HornClause L α) : Finset α :=
  c.head.varFinset ∪ c.body.foldr (fun a s ↦ a.varFinset ∪ s) ∅

/-- Definitional expansion of `HornClause.varFinset`. -/
theorem varFinset_def [DecidableEq α] (c : HornClause L α) :
    c.varFinset = c.head.varFinset ∪ c.body.foldr (fun a s ↦ a.varFinset ∪ s) ∅ := rfl

private lemma mem_foldr_varFinset_subset [DecidableEq α] :
    ∀ {bs : List (RelAtom L α)} {a : RelAtom L α},
      a ∈ bs → a.varFinset ⊆ bs.foldr (fun b s ↦ b.varFinset ∪ s) ∅
  | [], _, ha => nomatch ha
  | b :: bs, a, ha => by
    simp only [List.mem_cons, List.foldr_cons] at ha ⊢
    rcases ha with rfl | hmem
    · exact Finset.subset_union_left
    · exact (mem_foldr_varFinset_subset hmem).trans Finset.subset_union_right

/-- Every variable in the head of a Horn clause belongs to `c.varFinset`. -/
theorem head_varFinset_subset [DecidableEq α] (c : HornClause L α) :
    c.head.varFinset ⊆ c.varFinset :=
  Finset.subset_union_left

/-- Every variable in a body atom of a Horn clause belongs to `c.varFinset`. -/
theorem mem_body_varFinset_subset [DecidableEq α] {c : HornClause L α} {a : RelAtom L α}
    (ha : a ∈ c.body) : a.varFinset ⊆ c.varFinset :=
  (mem_foldr_varFinset_subset ha).trans Finset.subset_union_right

/-- Semantic validity of a definite Horn clause in an `L`-structure `M`: for every variable
assignment `v : α → M`, if all body atoms hold then the head atom holds. -/
def Realize {M : Type*} [L.Structure M] (c : HornClause L α) : Prop :=
  ∀ v : α → M, (∀ a ∈ c.body, a.Realize v) → c.head.Realize v

/-- Definitional expansion of `HornClause.Realize`. -/
theorem realize_def {M : Type*} [L.Structure M] (c : HornClause L α) :
    c.Realize (M := M) = (∀ v : α → M, (∀ a ∈ c.body, a.Realize v) → c.head.Realize v) := rfl

/-- Characterization of `HornClause.Realize`. -/
@[simp]
theorem realize_iff {M : Type*} [L.Structure M] (c : HornClause L α) :
    c.Realize (M := M) ↔ ∀ v : α → M, (∀ a ∈ c.body, a.Realize v) → c.head.Realize v := Iff.rfl

/-- Universal closure of a definite Horn clause as a first-order sentence in `L.Sentence`,
universally quantifying over the finite set `c.varFinset`. -/
noncomputable def toSentence [DecidableEq α] (c : HornClause L α) : L.Sentence :=
  let e := c.varFinset.equivFin
  let bodyFormulas : List (L.BoundedFormula Empty c.varFinset.card) :=
    c.body.attach.map fun a ↦ a.1.toBoundedFormula e (c.mem_body_varFinset_subset a.2)
  let headFormula : L.BoundedFormula Empty c.varFinset.card :=
    c.head.toBoundedFormula e c.head_varFinset_subset
  (bodyFormulas.foldr BoundedFormula.imp headFormula).alls

/-- Definitional expansion of `HornClause.toSentence`. -/
theorem toSentence_def [DecidableEq α] (c : HornClause L α) :
    c.toSentence =
      ((c.body.attach.map fun a ↦
          a.1.toBoundedFormula c.varFinset.equivFin (c.mem_body_varFinset_subset a.2)).foldr
        BoundedFormula.imp
        (c.head.toBoundedFormula c.varFinset.equivFin c.head_varFinset_subset)).alls := rfl

/-- In any nonempty `L`-structure `M`, `M ⊨ c.toSentence` if and only if `c.Realize`. -/
@[simp]
theorem realize_toSentence_iff {M : Type*} [L.Structure M] [Nonempty M] [DecidableEq α]
    (c : HornClause L α) : M ⊨ c.toSentence ↔ c.Realize (M := M) := by
  classical
  let e := c.varFinset.equivFin
  simp only [Sentence.Realize, toSentence, BoundedFormula.realize_alls,
    BoundedFormula.realize_foldr_imp, realize_iff]
  constructor
  · intro h v hv
    let xs : Fin c.varFinset.card → M := fun i ↦ v (e.symm i).1
    have hxs : ∀ x : c.varFinset, xs (e x) = v x.1 := fun x ↦ by
      simp [xs]
    have hhead := h xs fun φ hφ ↦ by
      rcases List.mem_map.mp hφ with ⟨⟨a, ha⟩, _, rfl⟩
      exact (a.realize_toBoundedFormula e (c.mem_body_varFinset_subset ha) hxs).mpr (hv a ha)
    exact (c.head.realize_toBoundedFormula e c.head_varFinset_subset hxs).mp hhead
  · intro h xs hbody
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let v : α → M := fun x ↦ if hx : x ∈ c.varFinset then xs (e ⟨x, hx⟩) else m₀
    have hv : ∀ x : c.varFinset, xs (e x) = v x.1 := fun x ↦ by
      simp [v, x.2]
    have hhead : c.head.Realize v := h v fun a ha ↦ by
      have hφ : a.toBoundedFormula e (c.mem_body_varFinset_subset ha) ∈
          c.body.attach.map fun b ↦
            b.1.toBoundedFormula e (c.mem_body_varFinset_subset b.2) :=
        List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩
      exact (a.realize_toBoundedFormula e (c.mem_body_varFinset_subset ha) hv).mp (hbody _ hφ)
    exact (c.head.realize_toBoundedFormula e c.head_varFinset_subset hv).mpr hhead

end HornClause

/-- The first-order theory associated to a set `Γ` of definite Horn clauses, obtained by taking
the universal closure sentence of each clause in `Γ`. -/
noncomputable def HornTheory {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (Γ : Set (HornClause L α)) : L.Theory :=
  HornClause.toSentence '' Γ

/-- Definitional expansion of `HornTheory`. -/
theorem hornTheory_def {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (Γ : Set (HornClause L α)) :
    HornTheory Γ = HornClause.toSentence '' Γ := rfl

/-- A nonempty `L`-structure `M` models `HornTheory Γ` if and only if it realizes every clause
in `Γ`. -/
@[simp]
theorem model_hornTheory_iff {L : Language.{u, v}} {α : Type w} {M : Type*} [L.Structure M]
    [Nonempty M] [DecidableEq α] (Γ : Set (HornClause L α)) :
    M ⊨ HornTheory Γ ↔ ∀ c ∈ Γ, c.Realize (M := M) := by
  simp [HornTheory, Theory.model_iff]

end HornClause

section HornDerives

variable {L : Language.{u, v}} {α : Type w}

/-- Bottom-up derivability of an atomic formula from a set `Γ` of definite Horn clauses by
closing under substitution instances of clauses in `Γ`. -/
inductive HornDerives (Γ : Set (HornClause L α)) : RelAtom L α → Prop
  | step {c : HornClause L α} (hc : c ∈ Γ) (σ : α → L.Term α)
      (hbody : ∀ a ∈ c.body, HornDerives Γ (a.subst σ)) :
      HornDerives Γ (c.head.subst σ)

/-- Horn derivability is monotone in the set of Horn clauses. -/
theorem HornDerives.mono {Γ Γ' : Set (HornClause L α)} (hsub : Γ ⊆ Γ') {a : RelAtom L α}
    (h : HornDerives Γ a) : HornDerives Γ' a := by
  induction h with
  | step hc σ _ ih => exact .step (hsub hc) σ ih

/-- Horn derivability is closed under arbitrary substitutions `τ : α → L.Term α`. -/
theorem HornDerives.subst {Γ : Set (HornClause L α)} {a : RelAtom L α}
    (h : HornDerives Γ a) (τ : α → L.Term α) : HornDerives Γ (a.subst τ) := by
  induction h with
  | step hc σ _ ih =>
    rw [RelAtom.subst_subst]
    refine .step hc (fun x ↦ (σ x).subst τ) fun b hb ↦ ?_
    rw [← RelAtom.subst_subst]
    exact ih b hb

/-- Any atom derivable from `Γ` is realized under every valuation in every structure realizing
all clauses of `Γ`. -/
theorem HornDerives.realize_of_forall_realize {M : Type*} [L.Structure M]
    {Γ : Set (HornClause L α)} (hM : ∀ c ∈ Γ, c.Realize (M := M)) {a : RelAtom L α}
    (h : HornDerives Γ a) (v : α → M) : a.Realize v := by
  induction h with
  | step hc σ _ ih =>
    rw [RelAtom.realize_subst]
    exact hM _ hc (fun x ↦ (σ x).realize v) fun b hb ↦
      (RelAtom.realize_subst b σ v).mp (ih b hb)

/-- Soundness of bottom-up Horn derivability with respect to first-order semantic entailment. -/
theorem HornDerives.sound [DecidableEq α] {Γ : Set (HornClause L α)} {a : RelAtom L α}
    (h : HornDerives Γ a) : HornTheory Γ ⊨ᵇ a.toFormula := by
  rw [Theory.models_formula_iff]
  intro M v
  rw [RelAtom.realize_toFormula_iff]
  exact h.realize_of_forall_realize ((model_hornTheory_iff Γ).mp M.is_model) v

private lemma term_realize_leastModel {Γ : Set (HornClause L α)}
    (t : L.Term α) (v : α → ULift.{v} (L.Term α)) :
    let _ : L.Structure (ULift.{v} (L.Term α)) :=
      { funMap := fun f ts ↦ ULift.up (Term.func f fun i ↦ (ts i).down)
        RelMap := fun r ts ↦ HornDerives Γ ⟨_, r, fun i ↦ (ts i).down⟩ }
    (t.realize v).down = t.subst (fun x ↦ (v x).down) := by
  let _ : L.Structure (ULift.{v} (L.Term α)) :=
    { funMap := fun f ts ↦ ULift.up (Term.func f fun i ↦ (ts i).down)
      RelMap := fun r ts ↦ HornDerives Γ ⟨_, r, fun i ↦ (ts i).down⟩ }
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.realize_func, Term.subst]
    congr 1
    funext i
    exact ih i

/-- **Least Term-Model Completeness**: when `α` is nonempty, an atomic formula `a` is derivable
from a set `Γ` of definite Horn clauses if and only if `HornTheory Γ` semantically entails
`a.toFormula`. -/
theorem hornDerives_iff_models_atom [DecidableEq α] [Nonempty α]
    (Γ : Set (HornClause L α)) (a : RelAtom L α) :
    HornDerives Γ a ↔ HornTheory Γ ⊨ᵇ a.toFormula := by
  refine ⟨HornDerives.sound, fun hmod ↦ ?_⟩
  let _ : L.Structure (ULift.{v} (L.Term α)) :=
    { funMap := fun f ts ↦ ULift.up (Term.func f fun i ↦ (ts i).down)
      RelMap := fun r ts ↦ HornDerives Γ ⟨_, r, fun i ↦ (ts i).down⟩ }
  have hrealize_atom : ∀ (b : RelAtom L α) (v : α → ULift.{v} (L.Term α)),
      b.Realize v ↔ HornDerives Γ (b.subst (fun x ↦ (v x).down)) := by
    intro b v
    have hargs : (fun i ↦ ((b.args i).realize v).down) =
        (fun i ↦ (b.args i).subst (fun x ↦ (v x).down)) := by
      funext i
      exact term_realize_leastModel (b.args i) v
    change HornDerives Γ ⟨b.arity, b.rel, fun i ↦ ((b.args i).realize v).down⟩ ↔ _
    rw [hargs]
    rfl
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have _ : Nonempty (ULift.{v} (L.Term α)) := ⟨ULift.up (Term.var x₀)⟩
  have hmodel : ULift.{v} (L.Term α) ⊨ HornTheory Γ := by
    rw [model_hornTheory_iff]
    intro c hc v hv
    rw [hrealize_atom]
    exact .step hc (fun x ↦ (v x).down) fun b hb ↦ (hrealize_atom b v).mp (hv b hb)
  have hsat : a.toFormula.Realize (M := ULift.{v} (L.Term α)) (fun x ↦ ULift.up (Term.var x)) :=
    (Theory.models_formula_iff.mp hmod)
      (Theory.ModelType.of (HornTheory Γ) (ULift.{v} (L.Term α)))
      (fun x ↦ ULift.up (Term.var x))
  rw [RelAtom.realize_toFormula_iff] at hsat
  have hder : HornDerives Γ (a.subst Term.var) := (hrealize_atom a _).mp hsat
  rwa [RelAtom.subst_id] at hder

/-- **Predicate-Dependency Conservativity**: if `Γ ⊆ Γ'` and a predicate class `P` on relation
symbols is closed downward along all clauses of `Γ'` whose head belongs to `P` (so every such
clause already lies in `Γ` and has all body predicates in `P`), then `Γ'` is conservative over `Γ`
for all atoms whose relation symbol satisfies `P`. -/
theorem hornDerives_iff_of_rel_closed {Γ Γ' : Set (HornClause L α)}
    (P : ∀ {k : ℕ}, L.Relations k → Prop) (hsub : Γ ⊆ Γ')
    (hclosed : ∀ c ∈ Γ', P c.head.rel → c ∈ Γ ∧ ∀ b ∈ c.body, P b.rel)
    {a : RelAtom L α} (ha : P a.rel) :
    HornDerives Γ' a ↔ HornDerives Γ a := by
  refine ⟨fun h ↦ ?_, HornDerives.mono hsub⟩
  induction h with
  | step hc σ _ ih =>
    obtain ⟨hcΓ, hbodyP⟩ := hclosed _ hc ha
    exact .step hcΓ σ fun b hb ↦ ih b hb (hbodyP b hb)

end HornDerives

section FeasibilityAndTermination

variable {L : Language.{u, v}} {α : Type w}

/-- A finite list `cs` of atomic formulas is feasible over a theory `T` if some substitution
`σ : α → L.Term α` makes `T` semantically entail every instantiated atom in `cs`. -/
def IsFeasible (T : L.Theory) (cs : List (RelAtom L α)) : Prop :=
  ∃ σ : α → L.Term α, ∀ a ∈ cs, T ⊨ᵇ (a.subst σ).toFormula

/-- Definitional expansion of `IsFeasible`. -/
theorem isFeasible_def (T : L.Theory) (cs : List (RelAtom L α)) :
    IsFeasible T cs = (∃ σ : α → L.Term α, ∀ a ∈ cs, T ⊨ᵇ (a.subst σ).toFormula) := rfl

/-- Characterization of `IsFeasible`. -/
@[simp]
theorem isFeasible_iff (T : L.Theory) (cs : List (RelAtom L α)) :
    IsFeasible T cs ↔ ∃ σ : α → L.Term α, ∀ a ∈ cs, T ⊨ᵇ (a.subst σ).toFormula := Iff.rfl

/-- A finite list `cs` of atomic formulas is infeasible over a theory `T` if it is not feasible. -/
def IsInfeasible (T : L.Theory) (cs : List (RelAtom L α)) : Prop :=
  ¬ IsFeasible T cs

/-- Definitional expansion of `IsInfeasible`. -/
theorem isInfeasible_def (T : L.Theory) (cs : List (RelAtom L α)) :
    IsInfeasible T cs = ¬ IsFeasible T cs := rfl

/-- Characterization of `IsInfeasible`. -/
@[simp]
theorem isInfeasible_iff (T : L.Theory) (cs : List (RelAtom L α)) :
    IsInfeasible T cs ↔ ¬ IsFeasible T cs := Iff.rfl

/-- Feasibility over a definite Horn theory is equivalent to the existence of a substitution
making every atom in the list Horn-derivable. -/
theorem isFeasible_hornTheory_iff [DecidableEq α] [Nonempty α]
    (Γ : Set (HornClause L α)) (cs : List (RelAtom L α)) :
    IsFeasible (HornTheory Γ) cs ↔
      ∃ σ : α → L.Term α, ∀ a ∈ cs, HornDerives Γ (a.subst σ) := by
  simp only [isFeasible_iff, hornDerives_iff_models_atom]

/-- **Semantic Infeasibility Certificate**: if a nonempty model `M` of `T` admits no variable
assignment simultaneously realizing all atoms in `cs`, then `cs` is infeasible over `T`. -/
theorem isInfeasible_of_model {T : L.Theory} {cs : List (RelAtom L α)}
    (M : Type*) [L.Structure M] [Nonempty M] [M ⊨ T]
    (h : ∀ v : α → M, ¬ ∀ a ∈ cs, a.Realize v) :
    IsInfeasible T cs := by
  rintro ⟨σ, hσ⟩
  obtain ⟨m₀⟩ := ‹Nonempty M›
  refine h (fun x ↦ (σ x).realize (fun _ ↦ m₀)) fun a ha ↦ ?_
  have hreal : (a.subst σ).toFormula.Realize (M := M) (fun _ ↦ m₀) :=
    (hσ a ha).realize_formula M
  rwa [RelAtom.realize_toFormula_iff, RelAtom.realize_subst] at hreal

/-- **Semantic Termination Certificate**: if a nonempty model `M` of `T` interprets a binary
relation symbol `r` as a terminating relation, then the binary relation on `L.Term α` induced
by semantic entailment `T ⊨ᵇ r.formula ![s, t]` is terminating. -/
theorem isTerminating_of_wellFounded_model {T : L.Theory}
    (M : Type*) [L.Structure M] [Nonempty M] [M ⊨ T]
    (v : α → M) (r : L.Relations 2)
    (hwf : Relation.IsTerminating (fun x y : M ↦ Structure.RelMap r ![x, y])) :
    Relation.IsTerminating (fun s t : L.Term α ↦ T ⊨ᵇ r.formula ![s, t]) := by
  rw [Relation.isTerminating_def] at hwf ⊢
  refine Subrelation.wf (r := InvImage (fun y x : M ↦ Structure.RelMap r ![x, y]) (Term.realize v))
    ?_ (InvImage.wf (Term.realize v) hwf)
  intro t s hst
  have hreal : (r.formula ![s, t]).Realize (M := M) v := hst.realize_formula M
  exact (Formula.realize_rel₂ (R := r) (t₁ := s) (t₂ := t) (v := v)).mp hreal

end FeasibilityAndTermination

section Witnesses

private lemma exists_succOrder_witness :
    ∃ (L : Language.{u, v}) (Γ : Set (HornClause L ℕ)) (r : L.Relations 2)
      (a₁ a₂ : RelAtom L ℕ),
      HornDerives Γ a₁ ∧ HornTheory Γ ⊨ᵇ a₁.toFormula ∧
      IsInfeasible (HornTheory Γ) [a₂] ∧
      Relation.IsTerminating (fun s t : L.Term ℕ ↦ HornTheory Γ ⊨ᵇ r.formula ![s, t]) := by
  let L : Language.{u, v} :=
    { Functions := fun | 1 => PUnit.{u + 1} | _ => PEmpty.{u + 1}
      Relations := fun | 2 => PUnit.{v + 1} | _ => PEmpty.{v + 1} }
  let f : L.Functions 1 := PUnit.unit
  let r : L.Relations 2 := PUnit.unit
  let s : L.Term ℕ → L.Term ℕ := fun t ↦ Term.func (L := L) (l := 1) f ![t]
  let mkR : L.Term ℕ → L.Term ℕ → RelAtom L ℕ := fun t₁ t₂ ↦ ⟨2, r, ![t₁, t₂]⟩
  let cStep : HornClause L ℕ := ⟨mkR (s (Term.var 0)) (Term.var 0), []⟩
  let cTrans : HornClause L ℕ :=
    ⟨mkR (Term.var 0) (Term.var 2), [mkR (Term.var 0) (Term.var 1), mkR (Term.var 1) (Term.var 2)]⟩
  let Γ : Set (HornClause L ℕ) := {cStep, cTrans}
  have hmkR_subst : ∀ (t₁ t₂ : L.Term ℕ) (σ : ℕ → L.Term ℕ),
      (mkR t₁ t₂).subst σ = mkR (t₁.subst σ) (t₂.subst σ) := by
    intro t₁ t₂ σ
    simp only [mkR, RelAtom.subst]
    congr 1
    funext i
    exact Fin.cases rfl (Fin.cases rfl finZeroElim) i
  have hs_subst : ∀ (t : L.Term ℕ) (σ : ℕ → L.Term ℕ),
      (s t).subst σ = s (t.subst σ) := by
    intro t σ
    simp only [s, Term.subst]
    congr 1
    funext i
    exact Fin.cases rfl finZeroElim i
  have h1 : HornDerives Γ (mkR (s (s (Term.var 0))) (s (Term.var 0))) := by
    have hstep := HornDerives.step (Γ := Γ) (c := cStep) (Or.inl rfl)
      (fun _ ↦ s (Term.var 0)) (fun _ hb ↦ nomatch hb)
    simpa [cStep, hmkR_subst, hs_subst] using hstep
  have h2 : HornDerives Γ (mkR (s (Term.var 0)) (Term.var 0)) := by
    have hstep := HornDerives.step (Γ := Γ) (c := cStep) (Or.inl rfl)
      Term.var (fun _ hb ↦ nomatch hb)
    simpa [cStep, hmkR_subst, hs_subst] using hstep
  let a₁ : RelAtom L ℕ := mkR (s (s (Term.var 0))) (Term.var 0)
  have hder : HornDerives Γ a₁ := by
    let σ : ℕ → L.Term ℕ := fun
      | 0 => s (s (Term.var 0))
      | 1 => s (Term.var 0)
      | _ => Term.var 0
    have htr := HornDerives.step (Γ := Γ) (c := cTrans) (Or.inr rfl) σ fun b hb ↦ by
      simp only [cTrans, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simpa [hmkR_subst, σ] using h1
      · simpa [hmkR_subst, σ] using h2
    simpa [cTrans, a₁, hmkR_subst, σ] using htr
  let _ : L.Structure ℕ :=
    { funMap := fun {n} g xs ↦ match n, g with | 1, PUnit.unit => xs 0 + 1
      RelMap := fun {n} q xs ↦ match n, q with | 2, PUnit.unit => xs 1 < xs 0 }
  have hmodel : ℕ ⊨ HornTheory Γ := by
    rw [model_hornTheory_iff]
    intro c hc
    rcases hc with rfl | rfl
    · intro v _
      exact Nat.lt_succ_self (v 0)
    · intro v hv
      have h01 : v 1 < v 0 := hv (mkR (Term.var 0) (Term.var 1)) (by simp [cTrans])
      have h12 : v 2 < v 1 := hv (mkR (Term.var 1) (Term.var 2)) (by simp [cTrans])
      exact Nat.lt_trans h12 h01
  let a₂ : RelAtom L ℕ := mkR (Term.var 0) (Term.var 0)
  have hinf : IsInfeasible (HornTheory Γ) [a₂] := by
    refine isInfeasible_of_model ℕ fun v hv ↦ ?_
    have hlt : v 0 < v 0 := hv a₂ (List.mem_singleton_self _)
    exact Nat.lt_irrefl (v 0) hlt
  have hterm : Relation.IsTerminating (fun s t : L.Term ℕ ↦ HornTheory Γ ⊨ᵇ r.formula ![s, t]) :=
    isTerminating_of_wellFounded_model ℕ id r wellFounded_lt
  exact ⟨L, Γ, r, a₁, a₂, hder, hder.sound, hinf, hterm⟩

/-- Non-vacuity witness: over a signature with one unary successor symbol and one binary order
relation, the successor-and-transitivity Horn theory derives the two-step atom `R(s(s(x)), x)`
and semantically entails its formula. -/
theorem exists_hornDerives_and_models_atom :
    ∃ (L : Language.{u, v}) (Γ : Set (HornClause L ℕ)) (a : RelAtom L ℕ),
      HornDerives Γ a ∧ HornTheory Γ ⊨ᵇ a.toFormula := by
  obtain ⟨L, Γ, _, a₁, _, hder, hmod, _, _⟩ := exists_succOrder_witness.{u, v}
  exact ⟨L, Γ, a₁, hder, hmod⟩

/-- Non-vacuity witness: the reflexive query `[R(x, x)]` is semantically infeasible over the
successor-and-transitivity Horn theory, certified by its standard interpretation in `ℕ`. -/
theorem exists_hornTheory_isInfeasible :
    ∃ (L : Language.{u, v}) (Γ : Set (HornClause L ℕ)) (a : RelAtom L ℕ),
      IsInfeasible (HornTheory Γ) [a] := by
  obtain ⟨L, Γ, _, _, a₂, _, _, hinf, _⟩ := exists_succOrder_witness.{u, v}
  exact ⟨L, Γ, a₂, hinf⟩

/-- Non-vacuity witness: semantic entailment for the binary relation symbol of the
successor-and-transitivity Horn theory is terminating on `L.Term ℕ`, certified by `ℕ`. -/
theorem exists_hornTheory_isTerminating :
    ∃ (L : Language.{u, v}) (Γ : Set (HornClause L ℕ)) (r : L.Relations 2),
      Relation.IsTerminating (fun s t : L.Term ℕ ↦ HornTheory Γ ⊨ᵇ r.formula ![s, t]) := by
  obtain ⟨L, Γ, r, _, _, _, _, _, hterm⟩ := exists_succOrder_witness.{u, v}
  exact ⟨L, Γ, r, hterm⟩

end Witnesses

end FirstOrder.Language
