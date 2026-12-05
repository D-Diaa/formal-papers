module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformInterpretation

/-!
# Boolean Disjunction, Joining of Bounds, and Monotonicity

This module develops Boolean language extensions, defined disjunction in intuitionistic finite-type
sequent calculus, joining-of-bounds operators on witnessing star types, and the monotonicity lemma
for type-informative functional interpretations ($\mathcal{I}$-interpretations):

- `FunctionalInterpretation.BoolSortSpec`, `FunctionalInterpretation.BoolSortSpec.boolOr`,
  `FunctionalInterpretation.BoolSortSpec.BoolAxioms`, and
  `FunctionalInterpretation.BoolSortSpec.BoolAxiom`: specification of a Boolean ground sort
  $\mathbb{B}$ with truth/falsity constants $0, 1$ and typed conditional constants
  $\mathrm{Cond}_\sigma$, defined disjunction
  $A \vee B := \exists i^{\mathbb{B}} ((i =_{\mathbb{B}} 0 \to A) \wedge (i =_{\mathbb{B}} 1 \to
  B))$,
  and the Boolean distinctness, case-induction, and conditional axioms.
- `FunctionalInterpretation.BoolSortSpec.boolOr_intro₁`,
  `FunctionalInterpretation.BoolSortSpec.boolOr_intro₂`,
  `FunctionalInterpretation.BoolSortSpec.boolOr_elim`, and
  `FunctionalInterpretation.BoolSortSpec.boolean_either_or`: sequent calculus disjunction
  introduction, disjunction elimination, and excluded middle for Booleans
  $\vdash \forall i^{\mathbb{B}} (i =_{\mathbb{B}} 0 \vee i =_{\mathbb{B}} 1)$.
- `FunctionalInterpretation.JoiningOfBounds`, `FunctionalInterpretation.JoiningOfBounds.joinRelVal`,
  `FunctionalInterpretation.JoiningOfBounds.joinTermF`, and
  `FunctionalInterpretation.JoiningOfBounds.joinValF`: closed star-calculus joining operators
  $\boldsymbol{a} \vee_R \boldsymbol{b}$ on atomic relations and their recursive extension
  $\boldsymbol{a} \vee_A \boldsymbol{b}$ to all finite-type formulas.
- `FunctionalInterpretation.JoiningOfBounds.joinValF_comm`,
  `FunctionalInterpretation.JoiningOfBounds.monotonicity_iInterp`,
  `FunctionalInterpretation.JoiningOfBounds.monotonicity_iInterp_right`,
  `FunctionalInterpretation.JoiningOfBounds.soundness_boolInd_iInterp`, and
  `FunctionalInterpretation.nonemptyFinSet_forall_or_distrib`: commutativity and monotonicity of
  joining of bounds under the $\mathcal{I}$-interpretation, soundness of Boolean case induction
  under uniform Booleans, and finite-set disjunction distribution.

## Main declarations

- `FunctionalInterpretation.BoolSortSpec`, `FunctionalInterpretation.BoolSortSpec.boolOr`,
  `FunctionalInterpretation.BoolSortSpec.BoolAxioms`,
  `FunctionalInterpretation.BoolSortSpec.BoolAxiom`.
- `FunctionalInterpretation.BoolSortSpec.boolOr_intro₁`,
  `FunctionalInterpretation.BoolSortSpec.boolOr_intro₂`,
  `FunctionalInterpretation.BoolSortSpec.boolOr_elim`,
  `FunctionalInterpretation.BoolSortSpec.boolean_either_or`.
- `FunctionalInterpretation.JoiningOfBounds`, `FunctionalInterpretation.JoiningOfBounds.joinRelVal`,
  `FunctionalInterpretation.JoiningOfBounds.joinTermF`,
  `FunctionalInterpretation.JoiningOfBounds.joinValF`,
  `FunctionalInterpretation.JoiningOfBounds.joinValF_comm`,
  `FunctionalInterpretation.JoiningOfBounds.monotonicity_iInterp`,
  `FunctionalInterpretation.JoiningOfBounds.monotonicity_iInterp_right`,
  `FunctionalInterpretation.JoiningOfBounds.soundness_boolInd_iInterp`.
- `FunctionalInterpretation.nonemptyFinSet_forall_or_distrib`.
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w z a b c

/-! ### Boolean language extension and defined disjunction -/

/-- Specification of a Boolean ground sort $\mathbb{B}$, truth/falsity constants
$0, 1 : \mathbb{B}$, and typed conditional constants
$\mathrm{Cond}_\sigma : \mathbb{B} \to \sigma \to \sigma \to \sigma$
inside a multi-sorted finite-type language `L`. -/
structure BoolSortSpec (L : FiniteTypeLang.{u, v, w}) : Type (max u v) where
  /-- Distinguished Boolean ground sort $\mathbb{B}$. -/
  boolSort : L.Ground
  /-- Boolean constant $0 : \mathbb{B}$ (representing truth). -/
  boolZero : L.Const (.ground boolSort)
  /-- Boolean constant $1 : \mathbb{B}$ (representing falsity). -/
  boolOne : L.Const (.ground boolSort)
  /-- Conditional (if-then-else) constant $\mathrm{Cond}_\sigma$ at every finite type $\sigma$. -/
  condConst : ∀ σ : FiniteType L.Ground,
    L.Const (.arrow (.ground boolSort) (.arrow σ (.arrow σ σ)))

namespace BoolSortSpec

section Syntax

variable {L : FiniteTypeLang.{u, v, w}} {Γ Δ : List (FiniteType L.Ground)}
variable {σ : FiniteType L.Ground}

/-- Defined disjunction
$A \vee B := \exists i^{\mathbb{B}} ((i =_{\mathbb{B}} 0 \to A) \wedge (i =_{\mathbb{B}} 1 \to B))$
over the Boolean sort of `spec`. -/
def boolOr (spec : BoolSortSpec L) (A B : SrcFormula L Γ) : SrcFormula L Γ :=
  .ex (.ground spec.boolSort)
    (.and
      (.imp (.eq (.var .here) (.const spec.boolZero)) A.weaken)
      (.imp (.eq (.var .here) (.const spec.boolOne)) B.weaken))

/-- Unfolding lemma for `BoolSortSpec.boolOr`. -/
lemma boolOr_def (spec : BoolSortSpec L) (A B : SrcFormula L Γ) :
    spec.boolOr A B =
      .ex (.ground spec.boolSort)
        (.and
          (.imp (.eq (.var .here) (.const spec.boolZero)) A.weaken)
          (.imp (.eq (.var .here) (.const spec.boolOne)) B.weaken)) := rfl

private lemma term_rename_rename {Γ Δ Θ : List (FiniteType L.Ground)}
    {τ : FiniteType L.Ground} (ρ₁ : SrcRen Γ Δ) (ρ₂ : SrcRen Δ Θ) (t : SrcTerm L Γ τ) :
    (t.rename ρ₁).rename ρ₂ = t.rename (fun v ↦ ρ₂ (ρ₁ v)) := by
  induction t with
  | var _ | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp only [SrcTerm.rename_app, iht, ihu]

private lemma termTuple_rename_rename {Γ Δ Θ : List (FiniteType L.Ground)}
    {σs : List (FiniteType L.Ground)} (ρ₁ : SrcRen Γ Δ) (ρ₂ : SrcRen Δ Θ)
    (ts : SrcTermTuple L Γ σs) :
    (ts.rename ρ₁).rename ρ₂ = ts.rename (fun v ↦ ρ₂ (ρ₁ v)) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp only [SrcTermTuple.rename_cons, term_rename_rename, ih]

private lemma formula_rename_rename {Γ Δ Θ : List (FiniteType L.Ground)}
    (ρ₁ : SrcRen Γ Δ) (ρ₂ : SrcRen Δ Θ) (φ : SrcFormula L Γ) :
    (φ.rename ρ₁).rename ρ₂ = φ.rename (fun v ↦ ρ₂ (ρ₁ v)) := by
  induction φ generalizing Δ Θ with
  | bot => rfl
  | eq _ _ => simp only [SrcFormula.rename_eq, term_rename_rename]
  | rel _ args => simp only [SrcFormula.rename_rel, termTuple_rename_rename]
  | and _ _ ihφ ihψ => simp only [SrcFormula.rename_and, ihφ, ihψ]
  | imp _ _ ihφ ihψ => simp only [SrcFormula.rename_imp, ihφ, ihψ]
  | all σ _ ih =>
    simp only [SrcFormula.rename_all, ih]
    congr 2; funext _ v; cases v <;> rfl
  | ex σ _ ih =>
    simp only [SrcFormula.rename_ex, ih]
    congr 2; funext _ v; cases v <;> rfl

private lemma rename_weaken_lift (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    (φ.weaken (σ := σ)).rename (ρ.lift (σ := σ)) = (φ.rename ρ).weaken (σ := σ) := by
  simp only [SrcFormula.weaken_def, formula_rename_rename]
  rfl

private lemma term_subst_rename {Γ Δ Θ : List (FiniteType L.Ground)}
    {τ : FiniteType L.Ground} (ρ : SrcRen Γ Δ) (θ : SrcSubst L Δ Θ) (t : SrcTerm L Γ τ) :
    (t.rename ρ).subst θ = t.subst (fun v ↦ θ (ρ v)) := by
  induction t with
  | var _ | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp only [SrcTerm.rename_app, SrcTerm.subst_app, iht, ihu]

private lemma termTuple_subst_rename {Γ Δ Θ : List (FiniteType L.Ground)}
    {σs : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) (θ : SrcSubst L Δ Θ)
    (ts : SrcTermTuple L Γ σs) :
    (ts.rename ρ).subst θ = ts.subst (fun v ↦ θ (ρ v)) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp only [SrcTermTuple.rename_cons, SrcTermTuple.subst_cons,
      term_subst_rename, ih]

private lemma formula_subst_rename {Γ Δ Θ : List (FiniteType L.Ground)}
    (ρ : SrcRen Γ Δ) (θ : SrcSubst L Δ Θ) (φ : SrcFormula L Γ) :
    (φ.rename ρ).subst θ = φ.subst (fun v ↦ θ (ρ v)) := by
  induction φ generalizing Δ Θ with
  | bot => rfl
  | eq _ _ => simp only [SrcFormula.rename_eq, SrcFormula.subst_eq, term_subst_rename]
  | rel _ args => simp only [SrcFormula.rename_rel, SrcFormula.subst_rel, termTuple_subst_rename]
  | and _ _ ihφ ihψ => simp only [SrcFormula.rename_and, SrcFormula.subst_and, ihφ, ihψ]
  | imp _ _ ihφ ihψ => simp only [SrcFormula.rename_imp, SrcFormula.subst_imp, ihφ, ihψ]
  | all σ _ ih =>
    simp only [SrcFormula.rename_all, SrcFormula.subst_all, ih]
    congr 2; funext _ v; cases v <;> rfl
  | ex σ _ ih =>
    simp only [SrcFormula.rename_ex, SrcFormula.subst_ex, ih]
    congr 2; funext _ v; cases v <;> rfl

private lemma term_rename_subst {Γ Δ Θ : List (FiniteType L.Ground)}
    {τ : FiniteType L.Ground} (θ : SrcSubst L Γ Δ) (ρ : SrcRen Δ Θ) (t : SrcTerm L Γ τ) :
    (t.subst θ).rename ρ = t.subst (fun v ↦ (θ v).rename ρ) := by
  induction t with
  | var _ | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp only [SrcTerm.subst_app, SrcTerm.rename_app, iht, ihu]

private lemma termTuple_rename_subst {Γ Δ Θ : List (FiniteType L.Ground)}
    {σs : List (FiniteType L.Ground)} (θ : SrcSubst L Γ Δ) (ρ : SrcRen Δ Θ)
    (ts : SrcTermTuple L Γ σs) :
    (ts.subst θ).rename ρ = ts.subst (fun v ↦ (θ v).rename ρ) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp only [SrcTermTuple.subst_cons, SrcTermTuple.rename_cons,
      term_rename_subst, ih]

private lemma formula_rename_subst {Γ Δ Θ : List (FiniteType L.Ground)}
    (θ : SrcSubst L Γ Δ) (ρ : SrcRen Δ Θ) (φ : SrcFormula L Γ) :
    (φ.subst θ).rename ρ = φ.subst (fun v ↦ (θ v).rename ρ) := by
  induction φ generalizing Δ Θ with
  | bot => rfl
  | eq _ _ => simp only [SrcFormula.subst_eq, SrcFormula.rename_eq, term_rename_subst]
  | rel _ args => simp only [SrcFormula.subst_rel, SrcFormula.rename_rel, termTuple_rename_subst]
  | and _ _ ihφ ihψ => simp only [SrcFormula.subst_and, SrcFormula.rename_and, ihφ, ihψ]
  | imp _ _ ihφ ihψ => simp only [SrcFormula.subst_imp, SrcFormula.rename_imp, ihφ, ihψ]
  | all σ _ ih =>
    simp only [SrcFormula.subst_all, SrcFormula.rename_all, ih]
    congr 2; funext _ v
    cases v with
    | here => rfl
    | there w => simp only [SrcSubst.lift_there, SrcTerm.weaken_def,
        term_rename_rename]; rfl
  | ex σ _ ih =>
    simp only [SrcFormula.subst_ex, SrcFormula.rename_ex, ih]
    congr 2; funext _ v
    cases v with
    | here => rfl
    | there w => simp only [SrcSubst.lift_there, SrcTerm.weaken_def,
        term_rename_rename]; rfl

private lemma subst_weaken_lift (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    (φ.weaken (σ := σ)).subst (θ.lift (σ := σ)) = (φ.subst θ).weaken (σ := σ) := by
  simp only [SrcFormula.weaken_def, formula_subst_rename, formula_rename_subst]
  rfl

private lemma term_subst_var (t : SrcTerm L Γ σ) :
    t.subst (fun v ↦ .var v) = t := by
  induction t with
  | var _ | const _ | defaultGround _ | combK | combS => rfl
  | app _ _ iht ihu => simp only [SrcTerm.subst_app, iht, ihu]

private lemma termTuple_subst_var {σs : List (FiniteType L.Ground)} (ts : SrcTermTuple L Γ σs) :
    ts.subst (fun v ↦ .var v) = ts := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp only [SrcTermTuple.subst_cons, term_subst_var, ih]

private lemma subst_lift_var {Γ : List (FiniteType L.Ground)} {σ τ : FiniteType L.Ground}
    (v : SrcVar (σ :: Γ) τ) :
    SrcSubst.lift (L := L) (σ := σ) (fun {_} w ↦ .var w) v = .var v := by
  cases v <;> rfl

private lemma formula_subst_var (φ : SrcFormula L Γ) :
    φ.subst (fun v ↦ .var v) = φ := by
  induction φ with
  | bot => rfl
  | eq _ _ => simp only [SrcFormula.subst_eq, term_subst_var]
  | rel _ args => simp only [SrcFormula.subst_rel, termTuple_subst_var]
  | and _ _ ihφ ihψ => simp only [SrcFormula.subst_and, ihφ, ihψ]
  | imp _ _ ihφ ihψ => simp only [SrcFormula.subst_imp, ihφ, ihψ]
  | all σ _ ih =>
    simp only [SrcFormula.subst_all]
    congr 1
    exact (congrArg (fun θ ↦ SrcFormula.subst θ _)
      (by funext _ v; exact subst_lift_var v)).trans ih
  | ex σ _ ih =>
    simp only [SrcFormula.subst_ex]
    congr 1
    exact (congrArg (fun θ ↦ SrcFormula.subst θ _)
      (by funext _ v; exact subst_lift_var v)).trans ih

private lemma subst0_weaken (φ : SrcFormula L Γ) (t : SrcTerm L Γ σ) :
    (φ.weaken (σ := σ)).subst0 t = φ := by
  rw [SrcFormula.subst0_def, SrcFormula.weaken_def, formula_subst_rename]
  exact formula_subst_var φ

private lemma subst0_rename_lift (ρ : SrcRen Γ Δ) (φ : SrcFormula L (σ :: Γ))
    (t : SrcTerm L Γ σ) :
    (φ.rename (ρ.lift (σ := σ))).subst0 (t.rename ρ) = (φ.subst0 t).rename ρ := by
  rw [SrcFormula.subst0_def, SrcFormula.subst0_def, formula_subst_rename, formula_rename_subst]
  congr 1; funext _ v; cases v <;> rfl

/-- Defined disjunction commutes with variable renaming. -/
@[simp] theorem boolOr_rename (spec : BoolSortSpec L) (ρ : SrcRen Γ Δ)
    (A B : SrcFormula L Γ) :
    (spec.boolOr A B).rename ρ = spec.boolOr (A.rename ρ) (B.rename ρ) := by
  simp only [boolOr_def, SrcFormula.rename_ex, SrcFormula.rename_and,
    SrcFormula.rename_imp, SrcFormula.rename_eq, SrcTerm.rename_var,
    SrcRen.lift_here, SrcTerm.rename_const, rename_weaken_lift]

/-- Defined disjunction commutes with single-binder weakening. -/
@[simp] theorem boolOr_weaken (spec : BoolSortSpec L) (A B : SrcFormula L Γ) :
    (spec.boolOr A B).weaken (σ := σ) =
      spec.boolOr (A.weaken (σ := σ)) (B.weaken (σ := σ)) :=
  spec.boolOr_rename SrcRen.shift A B

/-- Defined disjunction commutes with simultaneous substitution. -/
@[simp] theorem boolOr_subst (spec : BoolSortSpec L) (θ : SrcSubst L Γ Δ)
    (A B : SrcFormula L Γ) :
    (spec.boolOr A B).subst θ = spec.boolOr (A.subst θ) (B.subst θ) := by
  simp only [boolOr_def, SrcFormula.subst_ex, SrcFormula.subst_and,
    SrcFormula.subst_imp, SrcFormula.subst_eq, SrcTerm.subst_var,
    SrcSubst.lift_here, SrcTerm.subst_const, subst_weaken_lift]

/-- Defined disjunction commutes with head-variable substitution. -/
@[simp] theorem boolOr_subst0 (spec : BoolSortSpec L) (A B : SrcFormula L (σ :: Γ))
    (t : SrcTerm L Γ σ) :
    (spec.boolOr A B).subst0 t = spec.boolOr (A.subst0 t) (B.subst0 t) :=
  spec.boolOr_subst (SrcSubst.single t) A B

/-- Non-logical axioms governing the Boolean sort $\mathbb{B}$ and conditional constants:
- `zero_ne_one` ($\mathrm{D}_{\mathbb{B}}$): $\neg (0 =_{\mathbb{B}} 1)$,
- `ind_bool` ($\mathrm{E}_{\mathbb{B}}$): $D(0) \land D(1) \to \forall i^{\mathbb{B}}\, D(i)$,
- `cond_zero`: $\mathrm{Cond}_\sigma\, 0\, x\, y =_\sigma x$,
- `cond_one`: $\mathrm{Cond}_\sigma\, 1\, x\, y =_\sigma y$. -/
structure BoolAxioms (spec : BoolSortSpec L)
    (Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop) : Prop where
  /-- Distinctness axiom $(\mathrm{D}_{\mathbb{B}}) : \neg (0 =_{\mathbb{B}} 1)$. -/
  zero_ne_one : ∀ {Δ : List (FiniteType L.Ground)},
    Ax (SrcFormula.neg (.eq (.const (Γ := Δ) spec.boolZero) (.const spec.boolOne)))
  /-- Boolean case-induction axiom $(\mathrm{E}_{\mathbb{B}}) :
  D(0) \land D(1) \to \forall i^{\mathbb{B}}\, D(i)$. -/
  ind_bool : ∀ {Δ : List (FiniteType L.Ground)}
    (D : SrcFormula L (.ground spec.boolSort :: Δ)),
    Ax (.imp
      (.and (D.subst0 (.const spec.boolZero)) (D.subst0 (.const spec.boolOne)))
      (.all (.ground spec.boolSort) D))
  /-- Conditional equation $\mathrm{Cond}_\sigma\, 0\, x\, y =_\sigma x$. -/
  cond_zero : ∀ {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (x y : SrcTerm L Δ σ),
    Ax (.eq
      (.app (.app (.app (.const (spec.condConst σ)) (.const spec.boolZero)) x) y)
      x)
  /-- Conditional equation $\mathrm{Cond}_\sigma\, 1\, x\, y =_\sigma y$. -/
  cond_one : ∀ {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (x y : SrcTerm L Δ σ),
    Ax (.eq
      (.app (.app (.app (.const (spec.condConst σ)) (.const spec.boolOne)) x) y)
      y)

/-- Minimal inductive non-logical axiom family generated by `BoolSortSpec`. -/
inductive BoolAxiom (spec : BoolSortSpec L) :
    ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop
  /-- Distinctness axiom $\neg (0 =_{\mathbb{B}} 1)$. -/
  | zero_ne_one {Δ : List (FiniteType L.Ground)} :
      BoolAxiom spec
        (SrcFormula.neg (.eq (.const (Γ := Δ) spec.boolZero) (.const spec.boolOne)))
  /-- Boolean case-induction axiom $D(0) \land D(1) \to \forall i^{\mathbb{B}}\, D(i)$. -/
  | ind_bool {Δ : List (FiniteType L.Ground)}
      (D : SrcFormula L (.ground spec.boolSort :: Δ)) :
      BoolAxiom spec (.imp
        (.and (D.subst0 (.const spec.boolZero)) (D.subst0 (.const spec.boolOne)))
        (.all (.ground spec.boolSort) D))
  /-- Conditional equation $\mathrm{Cond}_\sigma\, 0\, x\, y =_\sigma x$. -/
  | cond_zero {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
      (x y : SrcTerm L Δ σ) :
      BoolAxiom spec (.eq
        (.app (.app (.app (.const (spec.condConst σ)) (.const spec.boolZero)) x) y)
        x)
  /-- Conditional equation $\mathrm{Cond}_\sigma\, 1\, x\, y =_\sigma y$. -/
  | cond_one {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
      (x y : SrcTerm L Δ σ) :
      BoolAxiom spec (.eq
        (.app (.app (.app (.const (spec.condConst σ)) (.const spec.boolOne)) x) y)
        y)

/-- The minimal inductive axiom family satisfies `BoolAxioms`. -/
theorem BoolAxiom.boolAxioms (spec : BoolSortSpec L) : spec.BoolAxioms spec.BoolAxiom where
  zero_ne_one := .zero_ne_one
  ind_bool := .ind_bool
  cond_zero := .cond_zero
  cond_one := .cond_one

/-- The minimal inductive Boolean axiom family is closed under variable renaming. -/
theorem BoolAxiom.rename (spec : BoolSortSpec L) {Γ Δ : List (FiniteType L.Ground)}
    (ρ : SrcRen Γ Δ) {φ : SrcFormula L Γ} (h : spec.BoolAxiom φ) :
    spec.BoolAxiom (φ.rename ρ) := by
  cases h with
  | zero_ne_one => exact .zero_ne_one
  | ind_bool D =>
    simp only [SrcFormula.rename_imp, SrcFormula.rename_and, SrcFormula.rename_all]
    rw [← subst0_rename_lift ρ D (.const spec.boolZero),
      ← subst0_rename_lift ρ D (.const spec.boolOne)]
    exact .ind_bool (D.rename (ρ.lift (σ := .ground spec.boolSort)))
  | cond_zero x y => exact .cond_zero (x.rename ρ) (y.rename ρ)
  | cond_one x y => exact .cond_one (x.rename ρ) (y.rename ρ)

/-! ### Sequent calculus rules for defined disjunction -/

section Deriv

variable {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}

private theorem seqDeriv_moveRight :
    ∀ (Γ₁ Γ₂ : List (SrcFormula L Δ)) {X C : SrcFormula L Δ},
      SeqDeriv Ax (Γ₂ ++ X :: Γ₁) C → SeqDeriv Ax (Γ₂ ++ Γ₁ ++ [X]) C
  | [], _, _, _, h => by simpa only [List.append_nil] using h
  | A :: Γ₁, Γ₂, X, C, h => by
    have h1 : SeqDeriv Ax (Γ₂ ++ A :: X :: Γ₁) C := SeqDeriv.exchL h
    have h2 : SeqDeriv Ax ((Γ₂ ++ [A]) ++ X :: Γ₁) C := by
      simpa only [List.append_assoc, List.singleton_append] using h1
    have h3 := seqDeriv_moveRight Γ₁ (Γ₂ ++ [A]) h2
    simpa only [List.append_assoc, List.singleton_append] using h3

private theorem seqDeriv_weakR_cons {Γ : List (SrcFormula L Δ)} {X C : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ C) : SeqDeriv Ax (Γ ++ [X]) C :=
  seqDeriv_moveRight Γ [] (.weakL h)

private theorem seqDeriv_weakR_append {Γ₁ : List (SrcFormula L Δ)} {C : SrcFormula L Δ}
    (h : SeqDeriv Ax Γ₁ C) (Γ₂ : List (SrcFormula L Δ)) :
    SeqDeriv Ax (Γ₁ ++ Γ₂) C := by
  induction Γ₂ generalizing Γ₁ with
  | nil => simpa only [List.append_nil] using h
  | cons X Γ₂ ih =>
    have h1 : SeqDeriv Ax ((Γ₁ ++ [X]) ++ Γ₂) C := ih (seqDeriv_weakR_cons h)
    simpa only [List.append_assoc, List.singleton_append] using h1

private theorem seqDeriv_rename
    (hAxRen : ∀ {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) {φ : SrcFormula L Γ},
      Ax φ → Ax (φ.rename ρ))
    {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ)
    {Ψ : List (SrcFormula L Γ)} {C : SrcFormula L Γ}
    (h : SeqDeriv Ax Ψ C) :
    SeqDeriv Ax (Ψ.map (SrcFormula.rename ρ)) (C.rename ρ) := by
  induction h generalizing Δ with
  | ax hφ => exact .ax (hAxRen ρ hφ)
  | id φ => exact .id (φ.rename ρ)
  | weakL _ ih => exact .weakL (ih ρ)
  | contrL _ ih => exact .contrL (ih ρ)
  | @exchL _ A B C Γ₁ Γ₂ _ ih =>
    have hstep := ih ρ
    simp only [List.map_append, List.map_cons] at hstep ⊢
    exact .exchL hstep
  | @cut _ B C Γ₁ Γ₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁ ρ
    have h2 := ih₂ ρ
    rw [List.map_append]
    exact .cut h1 h2
  | botL => exact .botL
  | andL₁ _ ih => exact .andL₁ (ih ρ)
  | andL₂ _ ih => exact .andL₂ (ih ρ)
  | andR _ _ ih₁ ih₂ => exact .andR (ih₁ ρ) (ih₂ ρ)
  | @impL _ A B C Γ₁ Γ₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁ ρ
    have h2 := ih₂ ρ
    simp only [List.map_cons, List.map_append] at h2 ⊢
    exact .impL h1 h2
  | impR _ ih => exact .impR (ih ρ)
  | @allL _ σ A B Ψ' t _ ih =>
    have hstep := ih ρ
    simp only [List.map_cons] at hstep ⊢
    rw [← subst0_rename_lift ρ A t] at hstep
    exact .allL (t.rename ρ) hstep
  | @allR _ σ A Ψ' _ ih =>
    have hstep := ih (ρ.lift (σ := σ))
    have hmap :
        (Ψ'.map (SrcFormula.weaken (σ := σ))).map (SrcFormula.rename (ρ.lift (σ := σ))) =
          (Ψ'.map (SrcFormula.rename ρ)).map (SrcFormula.weaken (σ := σ)) := by
      simp only [List.map_map]
      congr 1; funext φ; exact rename_weaken_lift ρ φ
    rw [hmap] at hstep
    exact .allR hstep
  | @exL _ σ A B Ψ' _ ih =>
    have hstep := ih (ρ.lift (σ := σ))
    have hmap :
        (Ψ'.map (SrcFormula.weaken (σ := σ))).map (SrcFormula.rename (ρ.lift (σ := σ))) =
          (Ψ'.map (SrcFormula.rename ρ)).map (SrcFormula.weaken (σ := σ)) := by
      simp only [List.map_map]
      congr 1; funext φ; exact rename_weaken_lift ρ φ
    simp only [List.map_cons, rename_weaken_lift, hmap] at hstep ⊢
    exact .exL hstep
  | @exR _ σ A Ψ' t _ ih =>
    have hstep := ih ρ
    rw [← subst0_rename_lift ρ A t] at hstep
    exact .exR (t.rename ρ) hstep
  | eqRefl t => exact .eqRefl (t.rename ρ)
  | eqSubst φ hqf t u =>
    have hstep := SeqDeriv.eqSubst (Ax := Ax) (φ.rename (ρ.lift (σ := _)))
      ((SrcFormula.isQuantifierFree_rename _ φ).mpr hqf) (t.rename ρ) (u.rename ρ)
    simp only [List.map_cons, List.map_nil, subst0_rename_lift] at hstep ⊢
    exact hstep
  | combKAx t u => exact .combKAx (t.rename ρ) (u.rename ρ)
  | combSAx f g x => exact .combSAx (f.rename ρ) (g.rename ρ) (x.rename ρ)

private theorem zero_eq_one_bot {spec : BoolSortSpec L} (hAx : spec.BoolAxioms Ax)
    {Δ : List (FiniteType L.Ground)} :
    SeqDeriv Ax [.eq (.const (Γ := Δ) spec.boolZero) (.const spec.boolOne)] .bot := by
  have h1 := SeqDeriv.mp (SeqDeriv.ax (hAx.zero_ne_one (Δ := Δ)))
    (.id (.eq (.const spec.boolZero) (.const spec.boolOne)))
  simpa only [List.nil_append] using h1

private theorem one_eq_zero_bot {spec : BoolSortSpec L} (hAx : spec.BoolAxioms Ax)
    {Δ : List (FiniteType L.Ground)} :
    SeqDeriv Ax [.eq (.const (Γ := Δ) spec.boolOne) (.const spec.boolZero)] .bot := by
  let φ : SrcFormula L (.ground spec.boolSort :: Δ) :=
    .eq (.var .here) (.const spec.boolOne)
  have hsub : SeqDeriv Ax
      [.eq (.const (Γ := Δ) spec.boolOne) (.const spec.boolOne),
       .eq (.const (Γ := Δ) spec.boolOne) (.const spec.boolZero)]
      (.eq (.const (Γ := Δ) spec.boolZero) (.const spec.boolOne)) :=
    SeqDeriv.eqSubst φ trivial (.const (Γ := Δ) spec.boolOne) (.const (Γ := Δ) spec.boolZero)
  have h01 : SeqDeriv Ax [.eq (.const (Γ := Δ) spec.boolOne) (.const spec.boolZero)]
      (.eq (.const (Γ := Δ) spec.boolZero) (.const spec.boolOne)) := by
    have hc := SeqDeriv.cut (SeqDeriv.eqRefl (.const (Γ := Δ) spec.boolOne)) hsub
    simpa only [List.nil_append] using hc
  have hbot : SeqDeriv Ax [.eq (.const (Γ := Δ) spec.boolOne) (.const spec.boolZero)] .bot := by
    simpa only [List.append_nil] using SeqDeriv.cut h01 (zero_eq_one_bot hAx (Δ := Δ))
  exact hbot

/-- Left disjunction introduction: from `Γ ⊢ A`, derive `Γ ⊢ A ∨ B`. -/
theorem boolOr_intro₁ {spec : BoolSortSpec L} (hAx : spec.BoolAxioms Ax)
    {Γ : List (SrcFormula L Δ)} {A B : SrcFormula L Δ}
    (hA : SeqDeriv Ax Γ A) : SeqDeriv Ax Γ (spec.boolOr A B) := by
  apply SeqDeriv.exR (.const spec.boolZero)
  simp only [SrcFormula.subst_and, SrcFormula.subst_imp, SrcFormula.subst_eq,
    SrcFormula.subst0_def, SrcTerm.subst_var, SrcSubst.single_here, SrcTerm.subst_const]
  rw [← SrcFormula.subst0_def, ← SrcFormula.subst0_def, subst0_weaken, subst0_weaken]
  refine .andR (.impR (.weakL hA)) (.impR ?_)
  have h1 := SeqDeriv.cut (zero_eq_one_bot hAx (Δ := Δ)) (.botL (C := B))
  simpa only [List.singleton_append] using seqDeriv_weakR_append h1 Γ

/-- Right disjunction introduction: from `Γ ⊢ B`, derive `Γ ⊢ A ∨ B`. -/
theorem boolOr_intro₂ {spec : BoolSortSpec L} (hAx : spec.BoolAxioms Ax)
    {Γ : List (SrcFormula L Δ)} {A B : SrcFormula L Δ}
    (hB : SeqDeriv Ax Γ B) : SeqDeriv Ax Γ (spec.boolOr A B) := by
  apply SeqDeriv.exR (.const spec.boolOne)
  simp only [SrcFormula.subst_and, SrcFormula.subst_imp, SrcFormula.subst_eq,
    SrcFormula.subst0_def, SrcTerm.subst_var, SrcSubst.single_here, SrcTerm.subst_const]
  rw [← SrcFormula.subst0_def, ← SrcFormula.subst0_def, subst0_weaken, subst0_weaken]
  refine .andR (.impR ?_) (.impR (.weakL hB))
  have h1 := SeqDeriv.cut (one_eq_zero_bot hAx (Δ := Δ)) (.botL (C := A))
  simpa only [List.singleton_append] using seqDeriv_weakR_append h1 Γ

private lemma single_here_lift_shift {Γ : List (FiniteType L.Ground)}
    {σ τ : FiniteType L.Ground} (v : SrcVar (σ :: Γ) τ) :
    SrcSubst.single (SrcTerm.var (L := L) (Γ := σ :: Γ) .here)
      (SrcRen.shift.lift (σ := σ) v) = .var v := by
  cases v <;> rfl

private theorem seqDeriv_moveLeft {Γ₁ Γ₂ : List (SrcFormula L Δ)} {X C : SrcFormula L Δ}
    (h : SeqDeriv Ax (Γ₁ ++ X :: Γ₂) C) : SeqDeriv Ax (X :: Γ₁ ++ Γ₂) C := by
  induction Γ₁ using List.reverseRecOn generalizing Γ₂ with
  | nil => exact h
  | append_singleton Γ₁ A ih =>
    have h1 : SeqDeriv Ax (Γ₁ ++ A :: X :: Γ₂) C := by
      simpa only [List.append_assoc, List.singleton_append] using h
    have h2 : SeqDeriv Ax (Γ₁ ++ X :: A :: Γ₂) C := SeqDeriv.exchL h1
    have h3 : SeqDeriv Ax (X :: Γ₁ ++ A :: Γ₂) C := ih h2
    convert h3 using 1
    simp only [List.cons_append, List.append_assoc, List.nil_append]

/-- Disjunction elimination: from `A, Γ ⊢ C` and `B, Γ ⊢ C`, derive `A ∨ B, Γ ⊢ C`. -/
theorem boolOr_elim {spec : BoolSortSpec L} (hAx : spec.BoolAxioms Ax)
    (hAxRen : ∀ {Γ Δ : List (FiniteType L.Ground)} (ρ : SrcRen Γ Δ) {φ : SrcFormula L Γ},
      Ax φ → Ax (φ.rename ρ))
    {Γ : List (SrcFormula L Δ)} {A B C : SrcFormula L Δ}
    (hAC : SeqDeriv Ax (A :: Γ) C) (hBC : SeqDeriv Ax (B :: Γ) C) :
    SeqDeriv Ax (spec.boolOr A B :: Γ) C := by
  let body : SrcFormula L (.ground spec.boolSort :: Δ) :=
    .and
      (.imp (.eq (.var .here) (.const spec.boolZero)) A.weaken)
      (.imp (.eq (.var .here) (.const spec.boolOne)) B.weaken)
  let D : SrcFormula L (.ground spec.boolSort :: Δ) := .imp body C.weaken
  have hD0 : SeqDeriv Ax Γ (D.subst0 (.const spec.boolZero)) := by
    simp only [D, body, SrcFormula.subst0_def, SrcFormula.subst_imp, SrcFormula.subst_and,
      SrcFormula.subst_eq, SrcTerm.subst_var, SrcSubst.single_here, SrcTerm.subst_const]
    rw [← SrcFormula.subst0_def, ← SrcFormula.subst0_def, ← SrcFormula.subst0_def,
      subst0_weaken, subst0_weaken, subst0_weaken]
    refine .impR (.andL₁ ?_)
    simpa only [List.nil_append] using
      SeqDeriv.impL (SeqDeriv.eqRefl (.const spec.boolZero)) hAC
  have hD1 : SeqDeriv Ax Γ (D.subst0 (.const spec.boolOne)) := by
    simp only [D, body, SrcFormula.subst0_def, SrcFormula.subst_imp, SrcFormula.subst_and,
      SrcFormula.subst_eq, SrcTerm.subst_var, SrcSubst.single_here, SrcTerm.subst_const]
    rw [← SrcFormula.subst0_def, ← SrcFormula.subst0_def, ← SrcFormula.subst0_def,
      subst0_weaken, subst0_weaken, subst0_weaken]
    refine .impR (.andL₂ ?_)
    simpa only [List.nil_append] using
      SeqDeriv.impL (SeqDeriv.eqRefl (.const spec.boolOne)) hBC
  have hall : SeqDeriv Ax Γ (.all (.ground spec.boolSort) D) := by
    simpa only [List.nil_append] using
      SeqDeriv.mp (SeqDeriv.ax (hAx.ind_bool D)) (.andR hD0 hD1)
  have hallW :
      SeqDeriv Ax (Γ.map (SrcFormula.weaken (σ := .ground spec.boolSort)))
        (.all (.ground spec.boolSort)
          (D.rename (SrcRen.shift.lift (σ := .ground spec.boolSort)))) :=
    seqDeriv_rename hAxRen (SrcRen.shift (σ := .ground spec.boolSort)) hall
  have hsubHere :
      (D.rename (SrcRen.shift.lift (σ := .ground spec.boolSort))).subst0 (.var .here) = D := by
    rw [SrcFormula.subst0_def, formula_subst_rename]
    have hId :
        (fun {_} (v : SrcVar (.ground spec.boolSort :: Δ) _) ↦
          SrcSubst.single (SrcTerm.var .here)
            (SrcRen.shift.lift (σ := .ground spec.boolSort) v)) =
          (fun {_} v ↦ .var v : SrcSubst L (.ground spec.boolSort :: Δ) _) := by
      funext _ v; exact single_here_lift_shift v
    rw [hId]
    exact formula_subst_var D
  have hallInst :
      SeqDeriv Ax (Γ.map (SrcFormula.weaken (σ := .ground spec.boolSort))) D := by
    have hL : SeqDeriv Ax [.all (.ground spec.boolSort)
        (D.rename (SrcRen.shift.lift (σ := .ground spec.boolSort)))] D :=
      SeqDeriv.allL (A := D.rename (SrcRen.shift.lift (σ := .ground spec.boolSort)))
        (SrcTerm.var .here) (by rw [hsubHere]; exact .id D)
    simpa only [List.append_nil] using SeqDeriv.cut hallW hL
  have hImpStep :
      SeqDeriv Ax (Γ.map (SrcFormula.weaken (σ := .ground spec.boolSort)) ++ [body])
        C.weaken := by
    have h1 := SeqDeriv.impL (Ax := Ax) (.id body) (.id C.weaken)
    simp only [List.append_nil] at h1
    exact SeqDeriv.cut hallInst h1
  have hbody : SeqDeriv Ax (body :: Γ.map (SrcFormula.weaken (σ := .ground spec.boolSort)))
      C.weaken := by
    simpa only [List.append_nil] using seqDeriv_moveLeft (Γ₂ := []) hImpStep
  exact .exL hbody

/-- Proposition 4.1 (Excluded middle for Booleans):
$\vdash \forall i^{\mathbb{B}} (i =_{\mathbb{B}} 0 \vee i =_{\mathbb{B}} 1)$. -/
theorem boolean_either_or {Δ : List (FiniteType L.Ground)} {spec : BoolSortSpec L}
    (hAx : spec.BoolAxioms Ax) :
    SeqDeriv Ax (Δ := Δ) []
      (.all (.ground spec.boolSort)
        (spec.boolOr
          (.eq (.var .here) (.const spec.boolZero))
          (.eq (.var .here) (.const spec.boolOne)))) := by
  let D : SrcFormula L (.ground spec.boolSort :: Δ) :=
    spec.boolOr
      (.eq (.var .here) (.const spec.boolZero))
      (.eq (.var .here) (.const spec.boolOne))
  have h0 : SeqDeriv Ax [] (D.subst0 (.const spec.boolZero)) := by
    dsimp [D]
    rw [spec.boolOr_subst0]
    simp only [SrcFormula.subst0_def, SrcFormula.subst_eq, SrcTerm.subst_var,
      SrcSubst.single_here, SrcTerm.subst_const]
    exact boolOr_intro₁ hAx (SeqDeriv.eqRefl (.const spec.boolZero))
  have h1 : SeqDeriv Ax [] (D.subst0 (.const spec.boolOne)) := by
    dsimp [D]
    rw [spec.boolOr_subst0]
    simp only [SrcFormula.subst0_def, SrcFormula.subst_eq, SrcTerm.subst_var,
      SrcSubst.single_here, SrcTerm.subst_const]
    exact boolOr_intro₂ hAx (SeqDeriv.eqRefl (.const spec.boolOne))
  simpa only [List.nil_append] using
    SeqDeriv.mp (SeqDeriv.ax (hAx.ind_bool D)) (.andR h0 h1)

end Deriv

end Syntax

end BoolSortSpec

/-! ### Unfolding and substitution laws for the $\mathcal{I}$-interpretation -/

namespace BaseInterp

section IInterpLaws

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}
variable (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
variable {Γ Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}

@[simp] lemma iPosTypes_bot : B.iPosTypes (.bot : SrcFormula L Δ) = [] := rfl

@[simp] lemma iPosTypes_eq (t u : SrcTerm L Δ σ) : B.iPosTypes (.eq t u) = [] := rfl

lemma iPosTypes_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) :
    B.iPosTypes (.rel r args) = B.posTypes (.inl r) := rfl

@[simp] lemma iPosTypes_and (φ ψ : SrcFormula L Δ) :
    B.iPosTypes (φ.and ψ) = B.iPosTypes φ ++ B.iPosTypes ψ := rfl

@[simp] lemma iPosTypes_imp (φ ψ : SrcFormula L Δ) :
    B.iPosTypes (φ.imp ψ) =
      funTuple (B.iPosTypes φ) (B.iPosTypes ψ) ++
        funTuple (B.iPosTypes φ ++ B.iNegTypes ψ) (starTuple (B.iNegTypes φ)) := rfl

lemma iPosTypes_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iPosTypes (.all σ φ) =
      funTuple (B.typePosTypes σ) (B.iPosTypes φ) ++
        funTuple (B.typePosTypes σ ++ B.iNegTypes φ) (starTuple (B.typeNegTypes σ)) := rfl

lemma iPosTypes_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iPosTypes (.ex σ φ) = B.typePosTypes σ ++ B.iPosTypes φ := rfl

@[simp] lemma iNegTypes_bot : B.iNegTypes (.bot : SrcFormula L Δ) = [] := rfl

@[simp] lemma iNegTypes_eq (t u : SrcTerm L Δ σ) : B.iNegTypes (.eq t u) = [] := rfl

lemma iNegTypes_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) :
    B.iNegTypes (.rel r args) = B.negTypes (.inl r) := rfl

@[simp] lemma iNegTypes_and (φ ψ : SrcFormula L Δ) :
    B.iNegTypes (φ.and ψ) = B.iNegTypes φ ++ B.iNegTypes ψ := rfl

@[simp] lemma iNegTypes_imp (φ ψ : SrcFormula L Δ) :
    B.iNegTypes (φ.imp ψ) = B.iPosTypes φ ++ B.iNegTypes ψ := rfl

lemma iNegTypes_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iNegTypes (.all σ φ) = B.typePosTypes σ ++ B.iNegTypes φ := rfl

lemma iNegTypes_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) :
    B.iNegTypes (.ex σ φ) = starTuple (B.typeNegTypes σ ++ B.iNegTypes φ) := rfl

theorem iPosTypes_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.iPosTypes (φ.rename ρ) = B.iPosTypes φ := by
  simp only [iPosTypes_def, SrcFormula.relativize_rename, posTypesF_rename]

theorem iNegTypes_rename (ρ : SrcRen Γ Δ) (φ : SrcFormula L Γ) :
    B.iNegTypes (φ.rename ρ) = B.iNegTypes φ := by
  simp only [iNegTypes_def, SrcFormula.relativize_rename, negTypesF_rename]

theorem iPosTypes_weaken (φ : SrcFormula L Γ) :
    B.iPosTypes (φ.weaken (σ := σ)) = B.iPosTypes φ :=
  B.iPosTypes_rename SrcRen.shift φ

theorem iNegTypes_weaken (φ : SrcFormula L Γ) :
    B.iNegTypes (φ.weaken (σ := σ)) = B.iNegTypes φ :=
  B.iNegTypes_rename SrcRen.shift φ

theorem iPosTypes_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    B.iPosTypes (φ.subst θ) = B.iPosTypes φ := by
  simp only [iPosTypes_def, SrcFormula.relativize_subst, posTypesF_subst]

theorem iNegTypes_subst (θ : SrcSubst L Γ Δ) (φ : SrcFormula L Γ) :
    B.iNegTypes (φ.subst θ) = B.iNegTypes φ := by
  simp only [iNegTypes_def, SrcFormula.relativize_subst, negTypesF_subst]

theorem iPosTypes_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) :
    B.iPosTypes (φ.subst0 t) = B.iPosTypes φ :=
  B.iPosTypes_subst (SrcSubst.single t) φ

theorem iNegTypes_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) :
    B.iNegTypes (φ.subst0 t) = B.iNegTypes φ :=
  B.iNegTypes_subst (SrcSubst.single t) φ

@[simp] lemma iInterp_bot (env : SrcEnv M Δ) (p : TupleVal G []) (q : TupleVal G []) :
    B.iInterp .bot env p q = False := rfl

@[simp] lemma iInterp_eq (t u : SrcTerm L Δ σ) (env : SrcEnv M Δ)
    (p : TupleVal G []) (q : TupleVal G []) :
    B.iInterp (.eq t u) env p q = (t.eval M env = u.eval M env) := by
  change (t.toWithTypePreds.eval M.toWithTypePreds env =
    u.toWithTypePreds.eval M.toWithTypePreds env) = _
  simp only [SrcTerm.eval_toWithTypePreds]

@[simp] lemma iInterp_rel (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypes (.inl r))) (q : TupleVal G (B.negTypes (.inl r))) :
    B.iInterp (.rel r args) env p q = B.relInterp (.inl r) (args.eval M env) p q := by
  change B.relInterp (.inl r) (args.toWithTypePreds.eval M.toWithTypePreds env) p q = _
  simp only [SrcTermTuple.eval_toWithTypePreds]

@[simp] lemma iInterp_and (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.iPosTypes φ ++ B.iPosTypes ψ))
    (q : TupleVal G (B.iNegTypes φ ++ B.iNegTypes ψ)) :
    B.iInterp (φ.and ψ) env p q =
      (B.iInterp φ env (TupleVal.splitLeft p) (TupleVal.splitLeft q) ∧
        B.iInterp ψ env (TupleVal.splitRight p) (TupleVal.splitRight q)) := rfl

lemma iInterp_imp (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.iPosTypes (φ.imp ψ)))
    (ad : TupleVal G (B.iNegTypes (φ.imp ψ))) :
    B.iInterp (φ.imp ψ) env fg ad =
      ((∀ pb : TupleVal G (B.iNegTypes φ),
        TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight fg) ad) →
          B.iInterp φ env (TupleVal.splitLeft ad) pb) →
        B.iInterp ψ env (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ad))
          (TupleVal.splitRight ad)) := rfl

lemma iInterp_all (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.iPosTypes (.all σ φ)))
    (ud : TupleVal G (B.iNegTypes (.all σ φ))) :
    B.iInterp (.all σ φ) env fg ud =
      (∀ x : M.carrier σ,
        (∀ pv : TupleVal G (B.typeNegTypes σ),
          TupleVal.mem pv (TupleVal.applyTuple (TupleVal.splitRight fg) ud) →
            B.typeRel σ x (TupleVal.splitLeft ud) pv) →
        B.iInterp φ (x, env)
          (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ud))
          (TupleVal.splitRight ud)) := rfl

lemma iInterp_ex (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (ua : TupleVal G (B.iPosTypes (.ex σ φ)))
    (VB : TupleVal G (B.iNegTypes (.ex σ φ))) :
    B.iInterp (.ex σ φ) env ua VB =
      (∃ x : M.carrier σ,
        ∀ q : TupleVal G (B.typeNegTypes σ ++ B.iNegTypes φ),
          TupleVal.mem q VB →
          B.typeRel σ x (TupleVal.splitLeft ua) (TupleVal.splitLeft q) ∧
            B.iInterp φ (x, env) (TupleVal.splitRight ua) (TupleVal.splitRight q)) := rfl

private theorem uInterp_heq_congr_local
    {L' : FiniteTypeLang.{u, v, max u w}} {M' : TypeStructure.{u, v, max u w, z} L'}
    (B' : BaseInterp L' M' W G) {Δ₁ Δ₂ : List (FiniteType L'.Ground)}
    {φ₁ : SrcFormula L' Δ₁} {φ₂ : SrcFormula L' Δ₂}
    {env₁ : SrcEnv M' Δ₁} {env₂ : SrcEnv M' Δ₂}
    {p₁ : TupleVal G (B'.posTypesF φ₁)} {p₂ : TupleVal G (B'.posTypesF φ₂)}
    {q₁ : TupleVal G (B'.negTypesF φ₁)} {q₂ : TupleVal G (B'.negTypesF φ₂)}
    (hΔ : Δ₁ = Δ₂) (hφ : HEq φ₁ φ₂) (henv : HEq env₁ env₂)
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    B'.uInterp φ₁ env₁ p₁ q₁ ↔ B'.uInterp φ₂ env₂ p₂ q₂ := by
  subst hΔ; cases hφ; cases henv; cases hp; cases hq; rfl

private lemma cast_heq_left_local {α β : Sort _} (h : α = β) (x : α) : HEq (cast h x) x := by
  subst h; exact HEq.rfl

/-- The $\mathcal{I}$-interpretation commutes with head-variable term substitution. -/
theorem iInterp_subst0 (φ : SrcFormula L (σ :: Γ)) (t : SrcTerm L Γ σ) (env : SrcEnv M Γ)
    (p : TupleVal G (B.iPosTypes (φ.subst0 t))) (q : TupleVal G (B.iNegTypes (φ.subst0 t))) :
    B.iInterp (φ.subst0 t) env p q ↔
      B.iInterp φ (t.eval M env, env)
        (cast (congrArg (TupleVal G) (B.iPosTypes_subst0 φ t)) p)
        (cast (congrArg (TupleVal G) (B.iNegTypes_subst0 φ t)) q) := by
  have hpos : B.iPosTypes (φ.subst0 t) = B.posTypesF (φ.relativize.subst0 t.toWithTypePreds) := by
    rw [iPosTypes_def, SrcFormula.relativize_subst0]
  have hneg : B.iNegTypes (φ.subst0 t) = B.negTypesF (φ.relativize.subst0 t.toWithTypePreds) := by
    rw [iNegTypes_def, SrcFormula.relativize_subst0]
  have h := B.uInterp_subst0 φ.relativize t.toWithTypePreds env
    (cast (congrArg (TupleVal G) hpos) p)
    (cast (congrArg (TupleVal G) hneg) q)
  rw [SrcTerm.eval_toWithTypePreds] at h
  have hL :
      B.uInterp (φ.relativize.subst0 t.toWithTypePreds) env
        (cast (congrArg (TupleVal G) hpos) p)
        (cast (congrArg (TupleVal G) hneg) q) ↔
      B.iInterp (φ.subst0 t) env p q := by
    apply uInterp_heq_congr_local B rfl (heq_of_eq (SrcFormula.relativize_subst0 φ t).symm) HEq.rfl
    · exact cast_heq_left_local _ p
    · exact cast_heq_left_local _ q
  refine hL.symm.trans (h.trans ?_)
  apply uInterp_heq_congr_local B rfl HEq.rfl HEq.rfl
  · have h1 := cast_heq_left_local (congrArg (TupleVal G)
        (B.posTypesF_subst0 φ.relativize t.toWithTypePreds))
      (cast (congrArg (TupleVal G) hpos) p)
    have h2 := cast_heq_left_local (congrArg (TupleVal G) hpos) p
    have h3 := cast_heq_left_local (congrArg (TupleVal G) (B.iPosTypes_subst0 φ t)) p
    exact h1.trans (h2.trans h3.symm)
  · have h1 := cast_heq_left_local (congrArg (TupleVal G)
        (B.negTypesF_subst0 φ.relativize t.toWithTypePreds))
      (cast (congrArg (TupleVal G) hneg) q)
    have h2 := cast_heq_left_local (congrArg (TupleVal G) hneg) q
    have h3 := cast_heq_left_local (congrArg (TupleVal G) (B.iNegTypes_subst0 φ t)) q
    exact h1.trans (h2.trans h3.symm)

end IInterpLaws

end BaseInterp

/-! ### Joining of bounds and monotonicity lemma -/

section JoiningOfBoundsSection

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-- Closed star-calculus pair-joining combinator combining two joining operators component-wise
on concatenated witness tuples. -/
def joinPairTuple {C : StarType W → Type c} {αs βs : List (StarType W)}
    (op₁ : ClosedStarTermTuple C (funTuple (αs ++ αs) αs))
    (op₂ : ClosedStarTermTuple C (funTuple (βs ++ βs) βs)) :
    ClosedStarTermTuple C (funTuple ((αs ++ βs) ++ (αs ++ βs)) (αs ++ βs)) :=
  let ab := StarTermTuple.varsRevSplitLeft (C := C) (αs ++ βs) (αs ++ βs) []
  let ab' := StarTermTuple.varsRevSplitRight (C := C) (αs ++ βs) (αs ++ βs) []
  StarTermTuple.lamsTuple
    (StarTermTuple.append
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed op₁)
        (StarTermTuple.append ab.splitLeft ab'.splitLeft))
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed op₂)
        (StarTermTuple.append ab.splitRight ab'.splitRight)))

/-- Semantic action of `joinPairTuple` on concatenated witness tuples. -/
theorem eval_joinPairTuple {C : StarType W → Type c} (I : StarTargetInterp G C)
    {αs βs : List (StarType W)}
    (op₁ : ClosedStarTermTuple C (funTuple (αs ++ αs) αs))
    (op₂ : ClosedStarTermTuple C (funTuple (βs ++ βs) βs))
    (a a' : TupleVal G αs) (b b' : TupleVal G βs) :
    TupleVal.applyTuple ((joinPairTuple op₁ op₂).eval I)
        (TupleVal.append (TupleVal.append a b) (TupleVal.append a' b')) =
      TupleVal.append
        (TupleVal.applyTuple (op₁.eval I) (TupleVal.append a a'))
        (TupleVal.applyTuple (op₂.eval I) (TupleVal.append b b')) := by
  simp only [joinPairTuple, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_append,
    StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
    StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight,
    StarTermTuple.varsRevSplitLeft_def, StarTermTuple.varsRevSplitRight_def]
  rw [StarTermTuple.eval_varsRevPrefix (I := I) (σs := (αs ++ βs) ++ (αs ++ βs)) (Γ := [])
    (γ := PUnit.unit)]
  simp only [TupleVal.splitLeft_append, TupleVal.splitRight_append]

/-- Closed star-calculus implication/universal joining combinator lifting a codomain joining
operator `opβ` and taking component-wise finite-set unions on counter-witness maps. -/
def joinImpTuple {C : StarType W → Type c}
    (α₁ α₂ β₁ β₂ : List (StarType W))
    (opβ : ClosedStarTermTuple C (funTuple (β₁ ++ β₁) β₁)) :
    ClosedStarTermTuple C
      (funTuple
        ((funTuple α₁ β₁ ++ funTuple (α₁ ++ β₂) (starTuple α₂)) ++
          (funTuple α₁ β₁ ++ funTuple (α₁ ++ β₂) (starTuple α₂)))
        (funTuple α₁ β₁ ++ funTuple (α₁ ++ β₂) (starTuple α₂))) :=
  let F := funTuple α₁ β₁
  let G := funTuple (α₁ ++ β₂) (starTuple α₂)
  let Γ₀ := ((F ++ G) ++ (F ++ G)).reverseAux []
  let fg := StarTermTuple.varsRevSplitLeft (C := C) (F ++ G) (F ++ G) []
  let fg' := StarTermTuple.varsRevSplitRight (C := C) (F ++ G) (F ++ G) []
  let fTerm : StarTermTuple C Γ₀ F := fg.splitLeft
  let gTerm : StarTermTuple C Γ₀ G := fg.splitRight
  let f'Term : StarTermTuple C Γ₀ F := fg'.splitLeft
  let g'Term : StarTermTuple C Γ₀ G := fg'.splitRight
  let aVars := StarTermTuple.varsRevPrefix (C := C) α₁ Γ₀
  let fJoin : StarTermTuple C Γ₀ F :=
    StarTermTuple.lamsTuple (Γ := Γ₀) (σs := α₁)
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed opβ)
        (StarTermTuple.append
          (StarTermTuple.applyTermTuple (fTerm.weakenRev α₁) aVars)
          (StarTermTuple.applyTermTuple (f'Term.weakenRev α₁) aVars)))
  let adVars := StarTermTuple.varsRevPrefix (C := C) (α₁ ++ β₂) Γ₀
  let gJoin : StarTermTuple C Γ₀ G :=
    StarTermTuple.lamsTuple (Γ := Γ₀) (σs := α₁ ++ β₂)
      (StarTermTuple.unionTermTuple
        (StarTermTuple.applyTermTuple (gTerm.weakenRev (α₁ ++ β₂)) adVars)
        (StarTermTuple.applyTermTuple (g'Term.weakenRev (α₁ ++ β₂)) adVars))
  StarTermTuple.lamsTuple (StarTermTuple.append fJoin gJoin)

/-- Left projection semantic action of `joinImpTuple`. -/
theorem eval_joinImpTuple_left {C : StarType W → Type c} (I : StarTargetInterp G C)
    (α₁ α₂ β₁ β₂ : List (StarType W))
    (opβ : ClosedStarTermTuple C (funTuple (β₁ ++ β₁) β₁))
    (f f' : TupleVal G (funTuple α₁ β₁))
    (g g' : TupleVal G (funTuple (α₁ ++ β₂) (starTuple α₂)))
    (a : TupleVal G α₁) :
    TupleVal.applyTuple
        (TupleVal.splitLeft
          (TupleVal.applyTuple ((joinImpTuple α₁ α₂ β₁ β₂ opβ).eval I)
            (TupleVal.append (TupleVal.append f g) (TupleVal.append f' g'))))
        a =
      TupleVal.applyTuple (opβ.eval I)
        (TupleVal.append (TupleVal.applyTuple f a) (TupleVal.applyTuple f' a)) := by
  simp only [joinImpTuple, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_append,
    TupleVal.splitLeft_append, StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple,
    StarTermTuple.eval_ofClosed, StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix,
    StarTermTuple.eval_splitLeft]
  rw [StarTermTuple.eval_varsRevSplitLeft (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G [])),
    StarTermTuple.eval_varsRevSplitRight (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G []))]
  simp only [TupleVal.splitLeft_append]

/-- Right projection semantic action of `joinImpTuple`. -/
theorem eval_joinImpTuple_right {C : StarType W → Type c} (I : StarTargetInterp G C)
    (α₁ α₂ β₁ β₂ : List (StarType W))
    (opβ : ClosedStarTermTuple C (funTuple (β₁ ++ β₁) β₁))
    (f f' : TupleVal G (funTuple α₁ β₁))
    (g g' : TupleVal G (funTuple (α₁ ++ β₂) (starTuple α₂)))
    (ad : TupleVal G (α₁ ++ β₂)) :
    TupleVal.applyTuple
        (TupleVal.splitRight
          (TupleVal.applyTuple ((joinImpTuple α₁ α₂ β₁ β₂ opβ).eval I)
            (TupleVal.append (TupleVal.append f g) (TupleVal.append f' g'))))
        ad =
      TupleVal.unionTuple (TupleVal.applyTuple g ad) (TupleVal.applyTuple g' ad) := by
  simp only [joinImpTuple, ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_append,
    TupleVal.splitRight_append, StarTermTuple.eval_lamsTuple, StarTermTuple.eval_unionTermTuple,
    StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_weakenRev,
    StarTermTuple.eval_varsRevPrefix, StarTermTuple.eval_splitRight]
  rw [StarTermTuple.eval_varsRevSplitLeft (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G [])),
    StarTermTuple.eval_varsRevSplitRight (I := I) (Γ := []) (γ := (PUnit.unit : TupleVal G []))]
  simp only [TupleVal.splitRight_append]

private theorem curryArrowList_applyArrowList {σs : List (StarType W)} {τ : StarType W}
    (f : (arrowList σs τ).eval G) :
    TupleVal.curryArrowList (TupleVal.applyArrowList f) = f := by
  induction σs with
  | nil => rfl
  | cons σ σs ih =>
    funext x
    exact ih (f x)

private theorem applyArrowList_ext {σs : List (StarType W)} {τ : StarType W}
    {f g : (arrowList σs τ).eval G}
    (h : ∀ a : TupleVal G σs, TupleVal.applyArrowList f a = TupleVal.applyArrowList g a) :
    f = g := by
  rw [← curryArrowList_applyArrowList f, ← curryArrowList_applyArrowList g]
  congr 1; funext a; exact h a

private theorem applyTuple_ext {σs τs : List (StarType W)}
    {f g : TupleVal G (funTuple σs τs)}
    (h : ∀ a : TupleVal G σs, TupleVal.applyTuple f a = TupleVal.applyTuple g a) :
    f = g := by
  induction τs with
  | nil => cases f; cases g; rfl
  | cons τ τs ih =>
    rcases f with ⟨f₀, fs⟩
    rcases g with ⟨g₀, gs⟩
    exact Prod.ext
      (applyArrowList_ext fun a ↦ congrArg Prod.fst (h a))
      (ih fun a ↦ congrArg Prod.snd (h a))

private lemma applyTuple_funTuple_nil_heq (τs : List (StarType W))
    (y : TupleVal G (funTuple [] τs)) (u : TupleVal G []) :
    HEq (TupleVal.applyTuple y u) y := by
  induction τs with
  | nil => cases y; exact HEq.rfl
  | cons τ τs ih =>
    rcases y with ⟨f, y⟩
    have hcons :
        TupleVal.applyTuple (τs := τ :: τs) (f, y) u =
          (TupleVal.applyArrowList f u, TupleVal.applyTuple y u) :=
      TupleVal.applyTuple_cons f y u
    have hfst : TupleVal.applyArrowList f u = f := TupleVal.applyArrowList_nil f u
    have h2 : List.map (arrowList ([] : List (StarType W))) τs = τs := funTuple_nil_left τs
    have h1 : TupleVal.applyTuple y u = cast (congrArg (TupleVal G) h2) y :=
      eq_of_heq ((ih y).trans (BaseInterp.cast_heq_left_local _ y).symm)
    have hpair : HEq (f, TupleVal.applyTuple y u) (f, y) := by
      rw [h1]
      clear hcons hfst h1 ih u
      revert y
      generalize h2' : List.map (arrowList ([] : List (StarType W))) τs = m at h2 ⊢
      subst h2
      intro y
      exact HEq.rfl
    change TupleVal.applyTuple (τs := τ :: τs) (f, y) u ≍ (f, y)
    rw [hcons, hfst]
    exact hpair

/-- Definition 4.2 (Joining of bounds): a family of closed star-calculus term tuples
$\boldsymbol{\vee}_R : \boldsymbol{\tau}_R^+ \times \boldsymbol{\tau}_R^+ \to
\boldsymbol{\tau}_R^+$
indexed by the relation symbols `r : L.withTypePreds.Rel` (including both source relations and
type-informative predicates $I_\sigma$), satisfying commutativity and positive witness
monotonicity. -/
structure JoiningOfBounds (B : BaseInterp L.withTypePreds M.toWithTypePreds W G)
    {C : StarType W → Type c} (I : StarTargetInterp G C) (D : WitDomain I) :
    Type (max u w a b c) where
  /-- Closed witnessing term tuple $\boldsymbol{\vee}_R$ for each relation symbol `r`. -/
  joinOp : ∀ (r : L.withTypePreds.Rel),
    ClosedStarTermTuple C (funTuple (B.posTypes r ++ B.posTypes r) (B.posTypes r))
  /-- Commutativity $\boldsymbol{a} \vee_R \boldsymbol{b} =
  \boldsymbol{b} \vee_R \boldsymbol{a}$. -/
  joinRel_comm : ∀ (r : L.withTypePreds.Rel) (a b : TupleVal G (B.posTypes r)),
    TupleVal.applyTuple ((joinOp r).eval I) (TupleVal.append a b) =
      TupleVal.applyTuple ((joinOp r).eval I) (TupleVal.append b a)
  /-- Positive witness monotonicity:
  $\langle R(\boldsymbol{x}) \rangle^{\boldsymbol{a}}_{\boldsymbol{d}} \to
  \langle R(\boldsymbol{x}) \rangle^{\boldsymbol{a} \vee_R \boldsymbol{b}}_{\boldsymbol{d}}$. -/
  joinRel_mono : ∀ (r : L.withTypePreds.Rel)
    (xs : SrcTupleVal M.toWithTypePreds.carrier (L.withTypePreds.relArity r))
    (a b : TupleVal G (B.posTypes r)) (d : TupleVal G (B.negTypes r)),
    B.relInterp r xs a d →
      B.relInterp r xs (TupleVal.applyTuple ((joinOp r).eval I) (TupleVal.append a b)) d

namespace JoiningOfBounds

variable {B : BaseInterp L.withTypePreds M.toWithTypePreds W G}
variable {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}

/-- Semantic action $\boldsymbol{a} \vee_R \boldsymbol{b}$ of the atomic joining operator at
relation `r`. -/
def joinRelVal (jb : JoiningOfBounds B I D) (r : L.withTypePreds.Rel)
    (a b : TupleVal G (B.posTypes r)) : TupleVal G (B.posTypes r) :=
  TupleVal.applyTuple ((jb.joinOp r).eval I) (TupleVal.append a b)

/-- Unfolding lemma for `JoiningOfBounds.joinRelVal`. -/
lemma joinRelVal_def (jb : JoiningOfBounds B I D) (r : L.withTypePreds.Rel)
    (a b : TupleVal G (B.posTypes r)) :
    jb.joinRelVal r a b = TupleVal.applyTuple ((jb.joinOp r).eval I) (TupleVal.append a b) := rfl

/-- Commutativity of `joinRelVal`. -/
theorem joinRelVal_comm (jb : JoiningOfBounds B I D) (r : L.withTypePreds.Rel)
    (a b : TupleVal G (B.posTypes r)) :
    jb.joinRelVal r a b = jb.joinRelVal r b a :=
  jb.joinRel_comm r a b

/-- Positive witness monotonicity of `joinRelVal`. -/
theorem joinRelVal_mono (jb : JoiningOfBounds B I D) (r : L.withTypePreds.Rel)
    (xs : SrcTupleVal M.toWithTypePreds.carrier (L.withTypePreds.relArity r))
    (a b : TupleVal G (B.posTypes r)) (d : TupleVal G (B.negTypes r))
    (h : B.relInterp r xs a d) :
    B.relInterp r xs (jb.joinRelVal r a b) d :=
  jb.joinRel_mono r xs a b d h

/-- Recursive extension of joining of bounds to a closed star-calculus term tuple for any
formula `φ` of `L.withTypePreds`. -/
def joinTermU (jb : JoiningOfBounds B I D) :
    {Δ : List (FiniteType L.withTypePreds.Ground)} → (φ : SrcFormula L.withTypePreds Δ) →
    ClosedStarTermTuple C (funTuple (B.posTypesF φ ++ B.posTypesF φ) (B.posTypesF φ))
  | _, .bot => .nil
  | _, .eq _ _ => .nil
  | _, .rel r _ => jb.joinOp r
  | _, .and φ ψ => joinPairTuple (jb.joinTermU φ) (jb.joinTermU ψ)
  | _, .imp φ ψ =>
      joinImpTuple (B.posTypesF φ) (B.negTypesF φ) (B.posTypesF ψ) (B.negTypesF ψ)
        (jb.joinTermU ψ)
  | _, .all _ φ => jb.joinTermU φ
  | _, .ex _ φ => jb.joinTermU φ

/-- Semantic action of `joinTermU` on positive $\mathcal{U}$-witness tuples. -/
def joinValU (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.withTypePreds.Ground)}
    (φ : SrcFormula L.withTypePreds Δ) (a b : TupleVal G (B.posTypesF φ)) :
    TupleVal G (B.posTypesF φ) :=
  TupleVal.applyTuple ((jb.joinTermU φ).eval I) (TupleVal.append a b)

/-- Definition 4.3: recursive extension of joining of bounds to a closed star-calculus term
tuple $\boldsymbol{\vee}_A : \boldsymbol{\tau}_A^+ \times \boldsymbol{\tau}_A^+ \to
\boldsymbol{\tau}_A^+$ for every source formula `φ`. -/
def joinTermF (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) :
    ClosedStarTermTuple C (funTuple (B.iPosTypes φ ++ B.iPosTypes φ) (B.iPosTypes φ)) :=
  jb.joinTermU φ.relativize

/-- Semantic action $\boldsymbol{a} \vee_A \boldsymbol{b}$ of the formula-level joining
operator on positive $\mathcal{I}$-witness tuples. -/
def joinValF (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) (a b : TupleVal G (B.iPosTypes φ)) :
    TupleVal G (B.iPosTypes φ) :=
  TupleVal.applyTuple ((jb.joinTermF φ).eval I) (TupleVal.append a b)

/-- Unfolding lemma for `JoiningOfBounds.joinValF`. -/
lemma joinValF_def (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) (a b : TupleVal G (B.iPosTypes φ)) :
    jb.joinValF φ a b = TupleVal.applyTuple ((jb.joinTermF φ).eval I) (TupleVal.append a b) := rfl

@[simp] lemma joinValF_bot (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (a b : TupleVal G []) :
    jb.joinValF (.bot : SrcFormula L Δ) a b = PUnit.unit := rfl

@[simp] lemma joinValF_eq (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    {σ : FiniteType L.Ground} (t u : SrcTerm L Δ σ) (a b : TupleVal G []) :
    jb.joinValF (.eq t u) a b = PUnit.unit := rfl

@[simp] lemma joinValF_rel (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (r : L.Rel) (args : SrcTermTuple L Δ (L.relArity r))
    (a b : TupleVal G (B.posTypes (.inl r))) :
    jb.joinValF (.rel r args) a b = jb.joinRelVal (.inl r) a b := rfl

private theorem joinValU_and (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.withTypePreds.Ground)}
    (φ ψ : SrcFormula L.withTypePreds Δ) (a b : TupleVal G (B.posTypesF (φ.and ψ))) :
    jb.joinValU (φ.and ψ) a b =
      TupleVal.append
        (jb.joinValU φ (TupleVal.splitLeft a) (TupleVal.splitLeft b))
        (jb.joinValU ψ (TupleVal.splitRight a) (TupleVal.splitRight b)) := by
  have ha : a = TupleVal.append (TupleVal.splitLeft a) (TupleVal.splitRight a) :=
    (TupleVal.append_splitLeft_splitRight a).symm
  have hb : b = TupleVal.append (TupleVal.splitLeft b) (TupleVal.splitRight b) :=
    (TupleVal.append_splitLeft_splitRight b).symm
  rw [joinValU, joinTermU]
  conv_lhs => rw [ha, hb]
  exact eval_joinPairTuple I (jb.joinTermU φ) (jb.joinTermU ψ) _ _ _ _

private theorem joinValU_imp_left (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.withTypePreds.Ground)}
    (φ ψ : SrcFormula L.withTypePreds Δ) (fg fg' : TupleVal G (B.posTypesF (φ.imp ψ)))
    (a : TupleVal G (B.posTypesF φ)) :
    TupleVal.applyTuple (TupleVal.splitLeft (jb.joinValU (φ.imp ψ) fg fg')) a =
      jb.joinValU ψ
        (TupleVal.applyTuple (TupleVal.splitLeft fg) a)
        (TupleVal.applyTuple (TupleVal.splitLeft fg') a) := by
  have hfg : fg = TupleVal.append (TupleVal.splitLeft fg) (TupleVal.splitRight fg) :=
    (TupleVal.append_splitLeft_splitRight fg).symm
  have hfg' : fg' = TupleVal.append (TupleVal.splitLeft fg') (TupleVal.splitRight fg') :=
    (TupleVal.append_splitLeft_splitRight fg').symm
  rw [joinValU, joinTermU]
  conv_lhs => rw [hfg, hfg']
  exact eval_joinImpTuple_left I (B.posTypesF φ) (B.negTypesF φ) (B.posTypesF ψ)
    (B.negTypesF ψ) (jb.joinTermU ψ) _ _ _ _ a

private theorem joinValU_imp_right (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.withTypePreds.Ground)}
    (φ ψ : SrcFormula L.withTypePreds Δ) (fg fg' : TupleVal G (B.posTypesF (φ.imp ψ)))
    (ad : TupleVal G (B.negTypesF (φ.imp ψ))) :
    TupleVal.applyTuple (TupleVal.splitRight (jb.joinValU (φ.imp ψ) fg fg')) ad =
      TupleVal.unionTuple
        (TupleVal.applyTuple (TupleVal.splitRight fg) ad)
        (TupleVal.applyTuple (TupleVal.splitRight fg') ad) := by
  have hfg : fg = TupleVal.append (TupleVal.splitLeft fg) (TupleVal.splitRight fg) :=
    (TupleVal.append_splitLeft_splitRight fg).symm
  have hfg' : fg' = TupleVal.append (TupleVal.splitLeft fg') (TupleVal.splitRight fg') :=
    (TupleVal.append_splitLeft_splitRight fg').symm
  rw [joinValU, joinTermU]
  conv_lhs => rw [hfg, hfg']
  exact eval_joinImpTuple_right I (B.posTypesF φ) (B.negTypesF φ) (B.posTypesF ψ)
    (B.negTypesF ψ) (jb.joinTermU ψ) _ _ _ _ ad

theorem joinValF_and (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ ψ : SrcFormula L Δ) (a b : TupleVal G (B.iPosTypes (φ.and ψ))) :
    jb.joinValF (φ.and ψ) a b =
      TupleVal.append
        (jb.joinValF φ (TupleVal.splitLeft a) (TupleVal.splitLeft b))
        (jb.joinValF ψ (TupleVal.splitRight a) (TupleVal.splitRight b)) :=
  jb.joinValU_and φ.relativize ψ.relativize a b

theorem joinValF_imp_left (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ ψ : SrcFormula L Δ) (fg fg' : TupleVal G (B.iPosTypes (φ.imp ψ)))
    (a : TupleVal G (B.iPosTypes φ)) :
    TupleVal.applyTuple (TupleVal.splitLeft (jb.joinValF (φ.imp ψ) fg fg')) a =
      jb.joinValF ψ
        (TupleVal.applyTuple (TupleVal.splitLeft fg) a)
        (TupleVal.applyTuple (TupleVal.splitLeft fg') a) :=
  jb.joinValU_imp_left φ.relativize ψ.relativize fg fg' a

theorem joinValF_imp_right (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ ψ : SrcFormula L Δ) (fg fg' : TupleVal G (B.iPosTypes (φ.imp ψ)))
    (ad : TupleVal G (B.iNegTypes (φ.imp ψ))) :
    TupleVal.applyTuple (TupleVal.splitRight (jb.joinValF (φ.imp ψ) fg fg')) ad =
      TupleVal.unionTuple
        (TupleVal.applyTuple (TupleVal.splitRight fg) ad)
        (TupleVal.applyTuple (TupleVal.splitRight fg') ad) :=
  jb.joinValU_imp_right φ.relativize ψ.relativize fg fg' ad

theorem joinValF_all_left (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ))
    (fg fg' : TupleVal G (B.iPosTypes (.all σ φ)))
    (u : TupleVal G (B.typePosTypes σ)) :
    TupleVal.applyTuple (TupleVal.splitLeft (jb.joinValF (.all σ φ) fg fg')) u =
      jb.joinValF φ
        (TupleVal.applyTuple (TupleVal.splitLeft fg) u)
        (TupleVal.applyTuple (TupleVal.splitLeft fg') u) :=
  jb.joinValU_imp_left (SrcFormula.typePred σ (.var .here)) φ.relativize fg fg' u

theorem joinValF_all_right (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ))
    (fg fg' : TupleVal G (B.iPosTypes (.all σ φ)))
    (ub : TupleVal G (B.iNegTypes (.all σ φ))) :
    TupleVal.applyTuple (TupleVal.splitRight (jb.joinValF (.all σ φ) fg fg')) ub =
      TupleVal.unionTuple
        (TupleVal.applyTuple (TupleVal.splitRight fg) ub)
        (TupleVal.applyTuple (TupleVal.splitRight fg') ub) :=
  jb.joinValU_imp_right (SrcFormula.typePred σ (.var .here)) φ.relativize fg fg' ub

theorem joinValF_ex (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ))
    (ua ua' : TupleVal G (B.iPosTypes (.ex σ φ))) :
    jb.joinValF (.ex σ φ) ua ua' =
      TupleVal.append
        (jb.joinRelVal (.inr σ) (TupleVal.splitLeft ua) (TupleVal.splitLeft ua'))
        (jb.joinValF φ (TupleVal.splitRight ua) (TupleVal.splitRight ua')) :=
  jb.joinValU_and (SrcFormula.typePred σ (.var .here)) φ.relativize ua ua'

private theorem joinValU_comm (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.withTypePreds.Ground)}
    (φ : SrcFormula L.withTypePreds Δ) (a b : TupleVal G (B.posTypesF φ)) :
    jb.joinValU φ a b = jb.joinValU φ b a := by
  induction φ with
  | bot => rfl
  | eq _ _ => rfl
  | rel r _ => exact jb.joinRelVal_comm r a b
  | and φ ψ ihφ ihψ =>
    rw [jb.joinValU_and φ ψ a b, jb.joinValU_and φ ψ b a,
      ihφ (TupleVal.splitLeft a) (TupleVal.splitLeft b),
      ihψ (TupleVal.splitRight a) (TupleVal.splitRight b)]
  | imp φ ψ _ ihψ =>
    rw [← TupleVal.append_splitLeft_splitRight (jb.joinValU (φ.imp ψ) a b),
      ← TupleVal.append_splitLeft_splitRight (jb.joinValU (φ.imp ψ) b a)]
    congr 1
    · apply applyTuple_ext
      intro x
      rw [jb.joinValU_imp_left φ ψ a b x, jb.joinValU_imp_left φ ψ b a x, ihψ]
    · apply applyTuple_ext
      intro ad
      rw [jb.joinValU_imp_right φ ψ a b ad, jb.joinValU_imp_right φ ψ b a ad,
        TupleVal.unionTuple_comm]
  | all _ φ ih => exact ih a b
  | ex _ φ ih => exact ih a b

/-- Commutativity $\boldsymbol{a} \vee_A \boldsymbol{b} = \boldsymbol{b} \vee_A \boldsymbol{a}$
of formula-level joining of bounds up to function extensionality. -/
theorem joinValF_comm (jb : JoiningOfBounds B I D) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) (a b : TupleVal G (B.iPosTypes φ)) :
    jb.joinValF φ a b = jb.joinValF φ b a :=
  jb.joinValU_comm φ.relativize a b

private theorem monotonicity_uInterp (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.withTypePreds.Ground)}
    (φ : SrcFormula L.withTypePreds Δ)
    (env : SrcEnv M.toWithTypePreds Δ) (a b : TupleVal G (B.posTypesF φ))
    (d : TupleVal G (B.negTypesF φ)) :
    B.uInterp φ env a d → B.uInterp φ env (jb.joinValU φ a b) d := by
  induction φ with
  | bot => intro h; exact False.elim h
  | eq _ _ => exact fun h ↦ h
  | rel r args => exact jb.joinRelVal_mono r (args.eval M.toWithTypePreds env) a b d
  | and φ ψ ihφ ihψ =>
    intro h
    change B.uInterp φ env (TupleVal.splitLeft a) (TupleVal.splitLeft d) ∧
      B.uInterp ψ env (TupleVal.splitRight a) (TupleVal.splitRight d) at h
    change B.uInterp φ env (TupleVal.splitLeft (jb.joinValU (φ.and ψ) a b))
        (TupleVal.splitLeft d) ∧
      B.uInterp ψ env (TupleVal.splitRight (jb.joinValU (φ.and ψ) a b))
        (TupleVal.splitRight d)
    rw [jb.joinValU_and φ ψ a b, TupleVal.splitLeft_append, TupleVal.splitRight_append]
    exact ⟨ihφ env _ _ _ h.1, ihψ env _ _ _ h.2⟩
  | imp φ ψ _ ihψ =>
    intro h
    rw [BaseInterp.uInterp_imp] at h ⊢
    rw [jb.joinValU_imp_left φ ψ a b (TupleVal.splitLeft d),
      jb.joinValU_imp_right φ ψ a b d]
    intro hAnt
    apply ihψ env
    apply h
    intro pb hpb
    exact hAnt pb (TupleVal.mem_unionTuple_left hpb)
  | all σ φ ih =>
    intro h x
    exact ih (x, env) a b d (h x)
  | ex σ φ ih =>
    rintro ⟨x, hx⟩
    exact ⟨x, fun q hq ↦ ih (x, env) a b q (hx q hq)⟩

/-- Lemma 4.4 (Monotonicity): for any formula $A$ and positive witness tuples
$\boldsymbol{a}, \boldsymbol{b}$, $|A|^{\boldsymbol{a}}_{\boldsymbol{d}}$ implies
$|A|^{\boldsymbol{a} \vee_A \boldsymbol{b}}_{\boldsymbol{d}}$. -/
theorem monotonicity_iInterp (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ)
    (env : SrcEnv M Δ) (a b : TupleVal G (B.iPosTypes φ))
    (d : TupleVal G (B.iNegTypes φ)) :
    B.iInterp φ env a d → B.iInterp φ env (jb.joinValF φ a b) d :=
  jb.monotonicity_uInterp φ.relativize env a b d

/-- Right monotonicity: $|A|^{\boldsymbol{b}}_{\boldsymbol{d}}$ implies
$|A|^{\boldsymbol{a} \vee_A \boldsymbol{b}}_{\boldsymbol{d}}$. -/
theorem monotonicity_iInterp_right (jb : JoiningOfBounds B I D)
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ)
    (env : SrcEnv M Δ) (a b : TupleVal G (B.iPosTypes φ))
    (d : TupleVal G (B.iNegTypes φ)) :
    B.iInterp φ env b d → B.iInterp φ env (jb.joinValF φ a b) d := by
  rw [jb.joinValF_comm φ a b]
  exact jb.monotonicity_iInterp φ env b a d

private lemma iInterp_subst0_const_cast {Δ : List (FiniteType L.Ground)}
    {σ : FiniteType L.Ground}
    (F : SrcFormula L (σ :: Δ)) (c : L.Const σ) (env : SrcEnv M Δ)
    (a : TupleVal G (B.iPosTypes F)) (d : TupleVal G (B.iNegTypes F))
    (h : B.iInterp (F.subst0 (.const c)) env
      (cast (congrArg (TupleVal G) (B.iPosTypes_subst0 F (.const c)).symm) a)
      (cast (congrArg (TupleVal G) (B.iNegTypes_subst0 F (.const c)).symm) d)) :
    B.iInterp F (M.constVal c, env) a d := by
  have hsub := (B.iInterp_subst0 F (.const c) env _ _).mp h
  have hc : (SrcTerm.const (L := L) (Γ := Δ) c).eval M env = M.constVal c :=
    SrcTerm.eval_const M c env
  have ha :
      cast (congrArg (TupleVal G) (B.iPosTypes_subst0 F (.const c)))
        (cast (congrArg (TupleVal G) (B.iPosTypes_subst0 F (.const c)).symm) a) = a :=
    eq_of_heq ((BaseInterp.cast_heq_left_local _ _).trans (BaseInterp.cast_heq_left_local _ _))
  have hd :
      cast (congrArg (TupleVal G) (B.iNegTypes_subst0 F (.const c)))
        (cast (congrArg (TupleVal G) (B.iNegTypes_subst0 F (.const c)).symm) d) = d :=
    eq_of_heq ((BaseInterp.cast_heq_left_local _ _).trans (BaseInterp.cast_heq_left_local _ _))
  rw [hc, ha, hd] at hsub
  exact hsub

private lemma splitLeft_append_nil_heq :
    ∀ (αs : List (StarType W)) (w : TupleVal G (αs ++ [])),
      HEq (TupleVal.splitLeft w) w
  | [], w => by cases w; exact HEq.rfl
  | α :: αs, (x, xs) => by
    change HEq (x, TupleVal.splitLeft xs) (x, xs)
    have htail := splitLeft_append_nil_heq αs xs
    have hT : TupleVal G (αs ++ []) = TupleVal G αs := by rw [List.append_nil]
    have hEq : TupleVal.splitLeft xs = cast hT xs :=
      eq_of_heq (htail.trans (BaseInterp.cast_heq_left_local hT xs).symm)
    rw [hEq]
    have hpair : ∀ (T : Type b) (h : T = TupleVal G αs) (y : T), HEq (x, cast h y) (x, y) := by
      intro T h y; subst h; exact HEq.rfl
    exact hpair _ hT xs

private lemma splitLeft_cast_all_witFree_aux {ps ns : List (StarType W)}
    (hps : ps = []) (hns : ns = []) (posF negF : List (StarType W))
    (hpos_eq : funTuple ps posF ++ funTuple (ps ++ negF) (starTuple ns) = posF)
    (hneg_eq : ps ++ negF = negF)
    (jv : TupleVal G posF) (d : TupleVal G negF) :
    TupleVal.applyTuple
      (TupleVal.splitLeft (cast (congrArg (TupleVal G) hpos_eq.symm) jv))
      (TupleVal.splitLeft (cast (congrArg (TupleVal G) hneg_eq.symm) d)) = jv := by
  subst hps; subst hns
  apply eq_of_heq
  refine (applyTuple_funTuple_nil_heq posF _ _).trans ?_
  have hβ : funTuple (([] : List (StarType W)) ++ negF) (starTuple ([] : List (StarType W))) =
      [] := by
    simp only [starTuple_nil, funTuple_nil_right]
  have hsp_gen : ∀ (βs : List (StarType W)) (h : βs = [])
      (w : TupleVal G (funTuple ([] : List (StarType W)) posF ++ βs)),
      HEq (TupleVal.splitLeft w) w := by
    intro βs h w; subst h; exact splitLeft_append_nil_heq _ w
  have hsp := hsp_gen _ hβ (cast (congrArg (TupleVal G) hpos_eq.symm) jv)
  exact hsp.trans (BaseInterp.cast_heq_left_local _ jv)

private lemma splitRight_cast_all_witFree_aux {ps : List (StarType W)}
    (hps : ps = []) (negF : List (StarType W))
    (hneg_eq : ps ++ negF = negF)
    (d : TupleVal G negF) :
    TupleVal.splitRight (cast (congrArg (TupleVal G) hneg_eq.symm) d) = d := by
  subst hps
  exact eq_of_heq (BaseInterp.cast_heq_left_local _ d)

/-- Soundness of the Boolean case-induction axiom $(\mathrm{E}_{\mathbb{B}})$ under uniform
Booleans: if $\boldsymbol{a}_0$ witnesses $|F(0)|_{\boldsymbol{d}}$ and $\boldsymbol{a}_1$
witnesses $|F(1)|_{\boldsymbol{d}}$, then $\boldsymbol{a}_0 \vee_F \boldsymbol{a}_1$ witnesses
$|\forall i^{\mathbb{B}}\, F(i)|_{\boldsymbol{d}}$. -/
theorem soundness_boolInd_iInterp (jb : JoiningOfBounds B I D)
    (spec : BoolSortSpec L)
    (hBool : ∀ i : M.carrier (.ground spec.boolSort),
      i = M.constVal spec.boolZero ∨ i = M.constVal spec.boolOne)
    (hUni : B.TypeIsWitFree (.ground spec.boolSort))
    {Δ : List (FiniteType L.Ground)}
    (F : SrcFormula L (.ground spec.boolSort :: Δ))
    (env : SrcEnv M Δ)
    (a₀ a₁ : TupleVal G (B.iPosTypes F))
    (d : TupleVal G (B.iNegTypes F))
    (h₀ : B.iInterp (F.subst0 (.const spec.boolZero)) env
      (cast (congrArg (TupleVal G) (B.iPosTypes_subst0 F (.const spec.boolZero)).symm) a₀)
      (cast (congrArg (TupleVal G) (B.iNegTypes_subst0 F (.const spec.boolZero)).symm) d))
    (h₁ : B.iInterp (F.subst0 (.const spec.boolOne)) env
      (cast (congrArg (TupleVal G) (B.iPosTypes_subst0 F (.const spec.boolOne)).symm) a₁)
      (cast (congrArg (TupleVal G) (B.iNegTypes_subst0 F (.const spec.boolOne)).symm) d)) :
    B.iInterp (.all (.ground spec.boolSort) F) env
      (cast (congrArg (TupleVal G)
        (by
          have htp : B.typePosTypes (.ground spec.boolSort) = [] := hUni.1
          have htn : B.typeNegTypes (.ground spec.boolSort) = [] := hUni.2
          simp only [BaseInterp.iPosTypes_all, htp, htn, funTuple_nil_left,
            starTuple_nil, funTuple_nil_right, List.append_nil]))
        (jb.joinValF F a₀ a₁))
      (cast (congrArg (TupleVal G)
        (by
          have htp : B.typePosTypes (.ground spec.boolSort) = [] := hUni.1
          simp only [BaseInterp.iNegTypes_all, htp, List.nil_append]))
        d) := by
  have hm₀ : B.iInterp F (M.constVal spec.boolZero, env) (jb.joinValF F a₀ a₁) d :=
    jb.monotonicity_iInterp F (M.constVal spec.boolZero, env) a₀ a₁ d
      (iInterp_subst0_const_cast F spec.boolZero env a₀ d h₀)
  have hm₁ : B.iInterp F (M.constVal spec.boolOne, env) (jb.joinValF F a₀ a₁) d :=
    jb.monotonicity_iInterp_right F (M.constVal spec.boolOne, env) a₀ a₁ d
      (iInterp_subst0_const_cast F spec.boolOne env a₁ d h₁)
  have hall : ∀ i : M.carrier (.ground spec.boolSort),
      B.iInterp F (i, env) (jb.joinValF F a₀ a₁) d := by
    intro i
    rcases hBool i with rfl | rfl
    · exact hm₀
    · exact hm₁
  have htp : B.typePosTypes (.ground spec.boolSort) = [] := hUni.1
  have htn : B.typeNegTypes (.ground spec.boolSort) = [] := hUni.2
  have hpos_eq : B.iPosTypes (.all (.ground spec.boolSort) F) = B.iPosTypes F := by
    simp only [BaseInterp.iPosTypes_all, htp, htn, funTuple_nil_left,
      starTuple_nil, funTuple_nil_right, List.append_nil]
  have hneg_eq : B.iNegTypes (.all (.ground spec.boolSort) F) = B.iNegTypes F := by
    simp only [BaseInterp.iNegTypes_all, htp, List.nil_append]
  rw [BaseInterp.iInterp_all]
  intro i _
  convert hall i using 1
  · exact splitLeft_cast_all_witFree_aux htp htn (B.iPosTypes F) (B.iNegTypes F)
      hpos_eq hneg_eq (jb.joinValF F a₀ a₁) d
  · exact splitRight_cast_all_witFree_aux htp (B.iNegTypes F) hneg_eq d

end JoiningOfBounds

end JoiningOfBoundsSection

/-! ### Finite-set disjunction distribution -/

/-- Distribution of disjunction over universal quantification on non-empty finite sets:
if $\forall b \in R,\, \forall e \in S,\, (P(b) \vee Q(e))$, then
$(\forall b \in R,\, P(b)) \vee (\forall e \in S,\, Q(e))$. -/
theorem nonemptyFinSet_forall_or_distrib {α : Type u} {β : Type v}
    (R : NonemptyFinSet α) (S : NonemptyFinSet β)
    (P : α → Prop) (Q : β → Prop) :
    (∀ b ∈ R, ∀ e ∈ S, P b ∨ Q e) → (∀ b ∈ R, P b) ∨ (∀ e ∈ S, Q e) := by
  intro h
  by_cases hP : ∀ b ∈ R, P b
  · exact Or.inl hP
  · push Not at hP
    rcases hP with ⟨b, hbR, hbP⟩
    exact Or.inr fun e heS ↦ (h b hbR e heS).resolve_left hbP

end FunctionalInterpretation
