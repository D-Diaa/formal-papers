module

public import Mathlib.Data.Multiset.MapFold
public import Mathlib.ModelTheory.Syntax

import TauCeti.ModelTheory.Term.Substitution

/-!
# First-Order Intuitionistic Linear Logic: Syntax and Sequent Calculus

This module develops the syntax and Gentzen sequent calculus for first-order intuitionistic
linear logic ($\mathrm{ILL}$) over an arbitrary `FirstOrder.Language`, using locally nameless
binding via `Option α` for quantified formulas:

1. **Formulas and derived connectives (`LinearLogic.ILLFormula`)**:
   atomic formulas `atom R ts`, constants `zero`, `one`, `top`, multiplicatives `tensor`
   ($\otimes$) and `lolli` ($\multimap$), additives `awith` ($\mathbin{\&}$) and `oplus`
   ($\oplus$), exponential `bang` ($\oc$), and locally nameless quantifiers `all` and `ex`,
   together with linear negation `ILLFormula.neg` and linear equivalence `ILLFormula.lequiv`.
2. **Variable relabelling, substitution, and instantiation**:
   `ILLFormula.relabel`, `ILLFormula.liftSubst`, `ILLFormula.subst`, and `ILLFormula.inst`, with
   algebraic simplification lemmas (`relabel_id`, `relabel_comp`, `subst_var`, `subst_comp`,
   `relabel_subst`, `subst_relabel`, `relabel_inst`, `subst_inst`).
3. **Sequent calculus and structural/congruence theory (`LinearLogic.ILLDeriv`)**:
   multiset-context derivations `ILLDeriv L Ax Γ C` parameterized by a polymorphic single-premise
   axiom schema `Ax`, provability `ILLProves`, linear equivalence `ILLEquiv`, relabelling
   closure `IsRelabelClosed`, monotonicity and relabelling of derivations, equivalence and full
   congruence laws for `ILLEquiv`, and core pure-$\mathrm{ILL}$ derivations and equivalences.

## Main declarations

- `LinearLogic.ILLFormula`, `LinearLogic.ILLFormula.neg`, `LinearLogic.ILLFormula.lequiv`:
  first-order $\mathrm{ILL}$ formulas and derived linear negation and equivalence.
- `LinearLogic.ILLFormula.relabel`, `LinearLogic.ILLFormula.liftSubst`,
  `LinearLogic.ILLFormula.subst`, `LinearLogic.ILLFormula.inst`:
  capture-avoiding variable renaming, simultaneous term substitution, and single-variable
  instantiation.
- `LinearLogic.ILLDeriv`, `LinearLogic.ILLProves`, `LinearLogic.ILLEquiv`,
  `LinearLogic.IsRelabelClosed`:
  first-order $\mathrm{ILL}$ sequent calculus, theoremhood, linear equivalence, and relabelling
  closure of axiom schemas.
- `LinearLogic.ILLDeriv.mono`, `LinearLogic.ILLDeriv.relabel`, `LinearLogic.ILLDeriv.mp`,
  `LinearLogic.ILLDeriv.cut1`, `LinearLogic.ILLDeriv.of_lequiv`,
  `LinearLogic.ILLDeriv.lequiv_of_both`, `LinearLogic.ILLDeriv.weaken_zero`,
  `LinearLogic.ILLDeriv.weaken_neg`:
  structural and derived sequent rules.
- `LinearLogic.ILLEquiv.refl`, `LinearLogic.ILLEquiv.symm`, `LinearLogic.ILLEquiv.trans`,
  `LinearLogic.ILLEquiv.mp`, `LinearLogic.ILLEquiv.mpr`,
  `LinearLogic.ILLEquiv.replace_left`, `LinearLogic.ILLEquiv.replace_right`, and the congruence
  theorems (`tensor_congr`, `awith_congr`, `oplus_congr`, `lolli_congr`, `neg_congr`,
  `bang_congr`, `all_congr`, `ex_congr`).
- `LinearLogic.ILLDeriv.to_neg_neg`, `LinearLogic.ILLDeriv.neg_contrapose`,
  `LinearLogic.ILLDeriv.neg_neg_mono`, `LinearLogic.ILLDeriv.neg_neg_neg_lequiv_neg`,
  `LinearLogic.ILLDeriv.bang_mono`, `LinearLogic.ILLDeriv.bang_bang_lequiv_bang`,
  `LinearLogic.ILLDeriv.zero_lequiv_bang_zero`, `LinearLogic.ILLDeriv.one_lequiv_bang_one`,
  `LinearLogic.ILLDeriv.bang_lolli_bang_of_single`:
  core $\mathrm{ILL}$ derivations and equivalences.
-/

@[expose] public section

namespace LinearLogic

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Formulas of first-order intuitionistic linear logic -/

/-- Formulas of first-order intuitionistic linear logic over a first-order language `L`,
indexed by the type of free variables and using `Option` for locally nameless variable binding. -/
inductive ILLFormula (L : FirstOrder.Language.{u, v}) : Type w → Type (max u v (w + 1))
  /-- Atomic relation formula `R(t₁, ..., tₗ)`. -/
  | atom {α : Type w} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) : ILLFormula L α
  /-- Additive falsum constant `0`. -/
  | zero {α : Type w} : ILLFormula L α
  /-- Multiplicative unit constant `1`. -/
  | one {α : Type w} : ILLFormula L α
  /-- Additive truth constant `⊤`. -/
  | top {α : Type w} : ILLFormula L α
  /-- Multiplicative conjunction `φ ⊗ ψ`. -/
  | tensor {α : Type w} (φ ψ : ILLFormula L α) : ILLFormula L α
  /-- Additive conjunction `φ & ψ`. -/
  | awith {α : Type w} (φ ψ : ILLFormula L α) : ILLFormula L α
  /-- Additive disjunction `φ ⊕ ψ`. -/
  | oplus {α : Type w} (φ ψ : ILLFormula L α) : ILLFormula L α
  /-- Linear implication `φ ⊸ ψ`. -/
  | lolli {α : Type w} (φ ψ : ILLFormula L α) : ILLFormula L α
  /-- Exponential modality `!φ`. -/
  | bang {α : Type w} (φ : ILLFormula L α) : ILLFormula L α
  /-- Universal quantification `∀ x. φ`. -/
  | all {α : Type w} (φ : ILLFormula L (Option α)) : ILLFormula L α
  /-- Existential quantification `∃ x. φ`. -/
  | ex {α : Type w} (φ : ILLFormula L (Option α)) : ILLFormula L α

namespace ILLFormula

section DerivedConnectives

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- `ILLFormula L α` is inhabited by `ILLFormula.zero`. -/
instance instInhabited : Inhabited (ILLFormula L α) :=
  ⟨.zero⟩

/-- Linear negation `¬φ := φ ⊸ 0`. -/
def neg (φ : ILLFormula L α) : ILLFormula L α :=
  φ.lolli .zero

/-- Definitional expansion of `ILLFormula.neg`. -/
theorem neg_def (φ : ILLFormula L α) : φ.neg = φ.lolli .zero := rfl

/-- Injectivity of `ILLFormula.neg`. -/
@[simp, grind =]
theorem neg_inj {φ ψ : ILLFormula L α} : φ.neg = ψ.neg ↔ φ = ψ := by
  simp [neg_def]

/-- Linear equivalence `φ ⧟ ψ := (φ ⊸ ψ) & (ψ ⊸ φ)`. -/
def lequiv (φ ψ : ILLFormula L α) : ILLFormula L α :=
  (φ.lolli ψ).awith (ψ.lolli φ)

/-- Definitional expansion of `ILLFormula.lequiv`. -/
theorem lequiv_def (φ ψ : ILLFormula L α) :
    φ.lequiv ψ = (φ.lolli ψ).awith (ψ.lolli φ) := rfl

/-- Injectivity of `ILLFormula.lequiv` in both arguments. -/
@[simp, grind =]
theorem lequiv_inj {φ₁ ψ₁ φ₂ ψ₂ : ILLFormula L α} :
    φ₁.lequiv ψ₁ = φ₂.lequiv ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  constructor
  · intro h
    simp only [lequiv_def, awith.injEq, lolli.injEq] at h
    exact h.1
  · rintro ⟨rfl, rfl⟩
    rfl

end DerivedConnectives

/-! ### Variable relabelling, substitution, and instantiation -/

section Operations

variable {L : FirstOrder.Language.{u, v}}

/-- Renames free variables in an `ILLFormula` along `f : α → β`, lifting `Option.map f` under
quantifiers. -/
def relabel {α β : Type w} (f : α → β) : ILLFormula L α → ILLFormula L β
  | .atom R ts => .atom R fun i ↦ (ts i).relabel f
  | .zero => .zero
  | .one => .one
  | .top => .top
  | .tensor φ ψ => .tensor (φ.relabel f) (ψ.relabel f)
  | .awith φ ψ => .awith (φ.relabel f) (ψ.relabel f)
  | .oplus φ ψ => .oplus (φ.relabel f) (ψ.relabel f)
  | .lolli φ ψ => .lolli (φ.relabel f) (ψ.relabel f)
  | .bang φ => .bang (φ.relabel f)
  | .all φ => .all (φ.relabel (Option.map f))
  | .ex φ => .ex (φ.relabel (Option.map f))

@[simp, grind =]
theorem relabel_atom {α β : Type w} (f : α → β) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term α) :
    (atom R ts).relabel f = atom R fun i ↦ (ts i).relabel f := rfl

@[simp, grind =]
theorem relabel_zero {α β : Type w} (f : α → β) : (zero : ILLFormula L α).relabel f = zero := rfl

@[simp, grind =]
theorem relabel_one {α β : Type w} (f : α → β) : (one : ILLFormula L α).relabel f = one := rfl

@[simp, grind =]
theorem relabel_top {α β : Type w} (f : α → β) : (top : ILLFormula L α).relabel f = top := rfl

@[simp, grind =]
theorem relabel_tensor {α β : Type w} (f : α → β) (φ ψ : ILLFormula L α) :
    (φ.tensor ψ).relabel f = (φ.relabel f).tensor (ψ.relabel f) := rfl

@[simp, grind =]
theorem relabel_awith {α β : Type w} (f : α → β) (φ ψ : ILLFormula L α) :
    (φ.awith ψ).relabel f = (φ.relabel f).awith (ψ.relabel f) := rfl

@[simp, grind =]
theorem relabel_oplus {α β : Type w} (f : α → β) (φ ψ : ILLFormula L α) :
    (φ.oplus ψ).relabel f = (φ.relabel f).oplus (ψ.relabel f) := rfl

@[simp, grind =]
theorem relabel_lolli {α β : Type w} (f : α → β) (φ ψ : ILLFormula L α) :
    (φ.lolli ψ).relabel f = (φ.relabel f).lolli (ψ.relabel f) := rfl

@[simp, grind =]
theorem relabel_bang {α β : Type w} (f : α → β) (φ : ILLFormula L α) :
    φ.bang.relabel f = (φ.relabel f).bang := rfl

@[simp, grind =]
theorem relabel_all {α β : Type w} (f : α → β) (φ : ILLFormula L (Option α)) :
    φ.all.relabel f = (φ.relabel (Option.map f)).all := rfl

@[simp, grind =]
theorem relabel_ex {α β : Type w} (f : α → β) (φ : ILLFormula L (Option α)) :
    φ.ex.relabel f = (φ.relabel (Option.map f)).ex := rfl

/-- Relabelling by `id` leaves every formula unchanged. -/
@[simp, grind =]
theorem relabel_id {α : Type w} (φ : ILLFormula L α) : φ.relabel id = φ := by
  induction φ with
  | atom _ _ => simp
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [Option.map_id, ih]
  | ex _ ih => simp [Option.map_id, ih]

/-- Composition law for variable relabelling on formulas. -/
@[simp, grind =]
theorem relabel_comp {α β γ : Type w} (f : α → β) (g : β → γ) (φ : ILLFormula L α) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  induction φ generalizing β γ with
  | atom _ _ => simp
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [ih, Option.map_comp_map]
  | ex _ ih => simp [ih, Option.map_comp_map]

/-- Relabelling commutes with linear negation. -/
@[simp, grind =]
theorem relabel_neg {α β : Type w} (f : α → β) (φ : ILLFormula L α) :
    φ.neg.relabel f = (φ.relabel f).neg := rfl

/-- Relabelling commutes with linear equivalence. -/
@[simp, grind =]
theorem relabel_lequiv {α β : Type w} (f : α → β) (φ ψ : ILLFormula L α) :
    (φ.lequiv ψ).relabel f = (φ.relabel f).lequiv (ψ.relabel f) := rfl

/-- Lifts a variable substitution `σ : α → L.Term β` under a quantifier binder, preserving the
bound variable `none` and shifting free variables in `σ a` by `some`. -/
def liftSubst {α β : Type w} (σ : α → L.Term β) : Option α → L.Term (Option β) :=
  fun x ↦ Option.elim x (Term.var none) (Term.relabel some ∘ σ)

@[simp, grind =]
theorem liftSubst_none {α β : Type w} (σ : α → L.Term β) :
    liftSubst σ none = Term.var none := rfl

@[simp, grind =]
theorem liftSubst_some {α β : Type w} (σ : α → L.Term β) (a : α) :
    liftSubst σ (some a) = (σ a).relabel some := rfl

private lemma liftSubst_var {α : Type w} :
    liftSubst (L := L) (α := α) Term.var = Term.var := by
  funext x
  cases x <;> rfl

private lemma liftSubst_var_comp {α β : Type w} (f : α → β) :
    liftSubst (L := L) (Term.var ∘ f) = Term.var ∘ Option.map f := by
  funext x
  cases x <;> rfl

private lemma liftSubst_comp {α β γ : Type w} (σ : α → L.Term β) (τ : β → L.Term γ) :
    liftSubst (fun a ↦ (σ a).subst τ) = fun x ↦ (liftSubst σ x).subst (liftSubst τ) := by
  funext x
  cases x with
  | none => rfl
  | some a =>
    simp only [liftSubst_some, Term.relabel_subst, Term.subst_relabel]
    rfl

private lemma relabel_liftSubst {α β γ : Type w} (f : β → γ) (σ : α → L.Term β) :
    Term.relabel (Option.map f) ∘ liftSubst σ = liftSubst (Term.relabel f ∘ σ) := by
  funext x
  cases x with
  | none => rfl
  | some a =>
    simp only [Function.comp_apply, liftSubst_some, Term.relabel_relabel]
    rfl

private lemma liftSubst_comp_map {α β γ : Type w} (f : α → β) (σ : β → L.Term γ) :
    liftSubst σ ∘ Option.map f = liftSubst (σ ∘ f) := by
  funext x
  cases x <;> rfl

/-- Simultaneous capture-avoiding term substitution on an `ILLFormula`. -/
def subst {α β : Type w} (σ : α → L.Term β) : ILLFormula L α → ILLFormula L β
  | .atom R ts => .atom R fun i ↦ (ts i).subst σ
  | .zero => .zero
  | .one => .one
  | .top => .top
  | .tensor φ ψ => .tensor (φ.subst σ) (ψ.subst σ)
  | .awith φ ψ => .awith (φ.subst σ) (ψ.subst σ)
  | .oplus φ ψ => .oplus (φ.subst σ) (ψ.subst σ)
  | .lolli φ ψ => .lolli (φ.subst σ) (ψ.subst σ)
  | .bang φ => .bang (φ.subst σ)
  | .all φ => .all (φ.subst (liftSubst σ))
  | .ex φ => .ex (φ.subst (liftSubst σ))

@[simp, grind =]
theorem subst_atom {α β : Type w} (σ : α → L.Term β) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term α) :
    (atom R ts).subst σ = atom R fun i ↦ (ts i).subst σ := rfl

@[simp, grind =]
theorem subst_zero {α β : Type w} (σ : α → L.Term β) :
    (zero : ILLFormula L α).subst σ = zero := rfl

@[simp, grind =]
theorem subst_one {α β : Type w} (σ : α → L.Term β) :
    (one : ILLFormula L α).subst σ = one := rfl

@[simp, grind =]
theorem subst_top {α β : Type w} (σ : α → L.Term β) :
    (top : ILLFormula L α).subst σ = top := rfl

@[simp, grind =]
theorem subst_tensor {α β : Type w} (σ : α → L.Term β) (φ ψ : ILLFormula L α) :
    (φ.tensor ψ).subst σ = (φ.subst σ).tensor (ψ.subst σ) := rfl

@[simp, grind =]
theorem subst_awith {α β : Type w} (σ : α → L.Term β) (φ ψ : ILLFormula L α) :
    (φ.awith ψ).subst σ = (φ.subst σ).awith (ψ.subst σ) := rfl

@[simp, grind =]
theorem subst_oplus {α β : Type w} (σ : α → L.Term β) (φ ψ : ILLFormula L α) :
    (φ.oplus ψ).subst σ = (φ.subst σ).oplus (ψ.subst σ) := rfl

@[simp, grind =]
theorem subst_lolli {α β : Type w} (σ : α → L.Term β) (φ ψ : ILLFormula L α) :
    (φ.lolli ψ).subst σ = (φ.subst σ).lolli (ψ.subst σ) := rfl

@[simp, grind =]
theorem subst_bang {α β : Type w} (σ : α → L.Term β) (φ : ILLFormula L α) :
    φ.bang.subst σ = (φ.subst σ).bang := rfl

@[simp, grind =]
theorem subst_all {α β : Type w} (σ : α → L.Term β) (φ : ILLFormula L (Option α)) :
    φ.all.subst σ = (φ.subst (liftSubst σ)).all := rfl

@[simp, grind =]
theorem subst_ex {α β : Type w} (σ : α → L.Term β) (φ : ILLFormula L (Option α)) :
    φ.ex.subst σ = (φ.subst (liftSubst σ)).ex := rfl

/-- Substitution commutes with linear negation. -/
@[simp, grind =]
theorem subst_neg {α β : Type w} (σ : α → L.Term β) (φ : ILLFormula L α) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl

/-- Substitution commutes with linear equivalence. -/
@[simp, grind =]
theorem subst_lequiv {α β : Type w} (σ : α → L.Term β) (φ ψ : ILLFormula L α) :
    (φ.lequiv ψ).subst σ = (φ.subst σ).lequiv (ψ.subst σ) := rfl

/-- Identity substitution leaves every formula unchanged. -/
@[simp, grind =]
theorem subst_var {α : Type w} (φ : ILLFormula L α) : φ.subst Term.var = φ := by
  induction φ with
  | atom _ ts =>
    simp only [subst_atom]
    congr 1
    funext i
    exact Term.subst_var (ts i)
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [liftSubst_var, ih]
  | ex _ ih => simp [liftSubst_var, ih]

/-- Variable relabelling is a special case of term substitution along `Term.var ∘ f`. -/
theorem relabel_eq_subst {α β : Type w} (f : α → β) (φ : ILLFormula L α) :
    φ.relabel f = φ.subst (Term.var ∘ f) := by
  induction φ generalizing β with
  | atom _ ts =>
    simp only [relabel_atom, subst_atom]
    congr 1
    funext i
    exact Term.relabel_eq_subst (ts i) f
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [ih, liftSubst_var_comp]
  | ex _ ih => simp [ih, liftSubst_var_comp]

/-- Composition law for simultaneous substitution on formulas. -/
@[simp, grind =]
theorem subst_comp {α β γ : Type w} (σ : α → L.Term β) (τ : β → L.Term γ) (φ : ILLFormula L α) :
    (φ.subst σ).subst τ = φ.subst (fun a ↦ (σ a).subst τ) := by
  induction φ generalizing β γ with
  | atom _ ts =>
    simp only [subst_atom]
    congr 1
    funext i
    exact Term.subst_subst (ts i) σ τ
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [ih, liftSubst_comp]
  | ex _ ih => simp [ih, liftSubst_comp]

/-- Relabelling after substitution equals substituting the relabelled terms. -/
@[simp, grind =]
theorem relabel_subst {α β γ : Type w} (f : β → γ) (σ : α → L.Term β) (φ : ILLFormula L α) :
    (φ.subst σ).relabel f = φ.subst (Term.relabel f ∘ σ) := by
  induction φ generalizing β γ with
  | atom _ ts =>
    simp only [subst_atom, relabel_atom]
    congr 1
    funext i
    exact Term.relabel_subst (ts i) σ f
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [ih, relabel_liftSubst]
  | ex _ ih => simp [ih, relabel_liftSubst]

/-- Substituting after relabelling equals substituting along the precomposed map. -/
@[simp, grind =]
theorem subst_relabel {α β γ : Type w} (σ : β → L.Term γ) (f : α → β) (φ : ILLFormula L α) :
    (φ.relabel f).subst σ = φ.subst (σ ∘ f) := by
  induction φ generalizing β γ with
  | atom _ ts =>
    simp only [relabel_atom, subst_atom]
    congr 1
    funext i
    exact Term.subst_relabel (ts i) f σ
  | zero | one | top => rfl
  | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | awith _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | oplus _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | lolli _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | bang _ ih => simp [ih]
  | all _ ih => simp [ih, liftSubst_comp_map]
  | ex _ ih => simp [ih, liftSubst_comp_map]

/-- Single-variable instantiation of a bound formula `φ : ILLFormula L (Option α)` at `t`. -/
def inst {α : Type w} (φ : ILLFormula L (Option α)) (t : L.Term α) : ILLFormula L α :=
  φ.subst (fun x ↦ Option.elim x t Term.var)

/-- Definitional expansion of `ILLFormula.inst`. -/
theorem inst_def {α : Type w} (φ : ILLFormula L (Option α)) (t : L.Term α) :
    φ.inst t = φ.subst (fun x ↦ Option.elim x t Term.var) := rfl

/-- Relabelling commutes with single-variable instantiation. -/
@[simp, grind =]
theorem relabel_inst {α β : Type w} (f : α → β) (φ : ILLFormula L (Option α)) (t : L.Term α) :
    (φ.inst t).relabel f = (φ.relabel (Option.map f)).inst (t.relabel f) := by
  simp only [inst_def, relabel_subst, subst_relabel]
  congr 1
  funext x
  cases x <;> rfl

/-- Substitution commutes with single-variable instantiation. -/
@[simp, grind =]
theorem subst_inst {α β : Type w} (σ : α → L.Term β) (φ : ILLFormula L (Option α))
    (t : L.Term α) :
    (φ.inst t).subst σ = (φ.subst (liftSubst σ)).inst (t.subst σ) := by
  simp only [inst_def, subst_comp]
  congr 1
  funext x
  cases x with
  | none => rfl
  | some a =>
    simp only [Option.elim_some, Term.subst, liftSubst_some, Term.subst_relabel]
    change σ a = (σ a).subst Term.var
    exact (Term.subst_var (σ a)).symm

private lemma inst_relabel_map_some_var_none {α : Type w} (φ : ILLFormula L (Option α)) :
    (φ.relabel (Option.map some)).inst (Term.var none) = φ := by
  simp only [inst_def, subst_relabel]
  have h : (fun x : Option (Option α) ↦ Option.elim x (Term.var (L := L) none) Term.var) ∘
      Option.map (some : α → Option α) = Term.var := by
    funext x
    cases x <;> rfl
  rw [h, subst_var]

end Operations

end ILLFormula

/-! ### First-order ILL sequent calculus -/

/-- Sequent calculus derivability `ILLDeriv L Ax Γ C` (`Γ ⊢_Ax C`) for first-order
intuitionistic linear logic over language `L` and polymorphic single-premise axiom schema `Ax`. -/
inductive ILLDeriv (L : FirstOrder.Language.{u, v})
    (Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop) :
    ∀ {α : Type w}, Multiset (ILLFormula L α) → ILLFormula L α → Prop
  /-- Identity axiom `A ⊢ A`. -/
  | id {α : Type w} (A : ILLFormula L α) : ILLDeriv L Ax {A} A
  /-- Cut rule from `Γ ⊢ A` and `A, Δ ⊢ C` to `Γ, Δ ⊢ C`. -/
  | cut {α : Type w} {Γ Δ : Multiset (ILLFormula L α)} {A C : ILLFormula L α} :
      ILLDeriv L Ax Γ A → ILLDeriv L Ax (A ::ₘ Δ) C → ILLDeriv L Ax (Γ + Δ) C
  /-- Extra single-premise axiom `A ⊢ B` when `Ax A B`. -/
  | ax {α : Type w} {A B : ILLFormula L α} (h : Ax A B) : ILLDeriv L Ax {A} B
  /-- Left rule for multiplicative unit `1`: from `Γ ⊢ C` to `1, Γ ⊢ C`. -/
  | oneL {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α} :
      ILLDeriv L Ax Γ C → ILLDeriv L Ax (.one ::ₘ Γ) C
  /-- Right rule for multiplicative unit `1`: `∅ ⊢ 1`. -/
  | oneR {α : Type w} : ILLDeriv L Ax (0 : Multiset (ILLFormula L α)) .one
  /-- Right rule for additive truth `⊤`: `Γ ⊢ ⊤`. -/
  | topR {α : Type w} {Γ : Multiset (ILLFormula L α)} : ILLDeriv L Ax Γ .top
  /-- Left rule for additive falsum `0`: `0, Γ ⊢ C`. -/
  | zeroL {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α} :
      ILLDeriv L Ax (.zero ::ₘ Γ) C
  /-- Right rule for multiplicative conjunction `⊗`. -/
  | tensorR {α : Type w} {Γ Δ : Multiset (ILLFormula L α)} {A B : ILLFormula L α} :
      ILLDeriv L Ax Γ A → ILLDeriv L Ax Δ B → ILLDeriv L Ax (Γ + Δ) (A.tensor B)
  /-- Left rule for multiplicative conjunction `⊗`. -/
  | tensorL {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B C : ILLFormula L α} :
      ILLDeriv L Ax (A ::ₘ B ::ₘ Γ) C → ILLDeriv L Ax (A.tensor B ::ₘ Γ) C
  /-- Right rule for linear implication `⊸`. -/
  | lolliR {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B : ILLFormula L α} :
      ILLDeriv L Ax (A ::ₘ Γ) B → ILLDeriv L Ax Γ (A.lolli B)
  /-- Left rule for linear implication `⊸`. -/
  | lolliL {α : Type w} {Γ Δ : Multiset (ILLFormula L α)} {A B C : ILLFormula L α} :
      ILLDeriv L Ax Γ A → ILLDeriv L Ax (B ::ₘ Δ) C →
      ILLDeriv L Ax (A.lolli B ::ₘ (Γ + Δ)) C
  /-- Right rule for additive conjunction `&`. -/
  | awithR {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B : ILLFormula L α} :
      ILLDeriv L Ax Γ A → ILLDeriv L Ax Γ B → ILLDeriv L Ax Γ (A.awith B)
  /-- First left projection rule for additive conjunction `&`. -/
  | awithL₁ {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B C : ILLFormula L α} :
      ILLDeriv L Ax (A ::ₘ Γ) C → ILLDeriv L Ax (A.awith B ::ₘ Γ) C
  /-- Second left projection rule for additive conjunction `&`. -/
  | awithL₂ {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B C : ILLFormula L α} :
      ILLDeriv L Ax (B ::ₘ Γ) C → ILLDeriv L Ax (A.awith B ::ₘ Γ) C
  /-- First right injection rule for additive disjunction `⊕`. -/
  | oplusR₁ {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B : ILLFormula L α} :
      ILLDeriv L Ax Γ A → ILLDeriv L Ax Γ (A.oplus B)
  /-- Second right injection rule for additive disjunction `⊕`. -/
  | oplusR₂ {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B : ILLFormula L α} :
      ILLDeriv L Ax Γ B → ILLDeriv L Ax Γ (A.oplus B)
  /-- Left case-analysis rule for additive disjunction `⊕`. -/
  | oplusL {α : Type w} {Γ : Multiset (ILLFormula L α)} {A B C : ILLFormula L α} :
      ILLDeriv L Ax (A ::ₘ Γ) C → ILLDeriv L Ax (B ::ₘ Γ) C →
      ILLDeriv L Ax (A.oplus B ::ₘ Γ) C
  /-- Right rule for universal quantification `∀` using fresh variable `none`. -/
  | allR {α : Type w} {Γ : Multiset (ILLFormula L α)} {A : ILLFormula L (Option α)} :
      ILLDeriv L Ax (Γ.map (ILLFormula.relabel some)) A → ILLDeriv L Ax Γ A.all
  /-- Left rule for universal quantification `∀` instantiating at term `t`. -/
  | allL {α : Type w} {Γ : Multiset (ILLFormula L α)} {A : ILLFormula L (Option α)}
      {t : L.Term α} {C : ILLFormula L α} :
      ILLDeriv L Ax (A.inst t ::ₘ Γ) C → ILLDeriv L Ax (A.all ::ₘ Γ) C
  /-- Right rule for existential quantification `∃` witnessing with term `t`. -/
  | exR {α : Type w} {Γ : Multiset (ILLFormula L α)} {A : ILLFormula L (Option α)}
      {t : L.Term α} :
      ILLDeriv L Ax Γ (A.inst t) → ILLDeriv L Ax Γ A.ex
  /-- Left rule for existential quantification `∃` using fresh eigenvariable `none`. -/
  | exL {α : Type w} {Γ : Multiset (ILLFormula L α)} {A : ILLFormula L (Option α)}
      {C : ILLFormula L α} :
      ILLDeriv L Ax (A ::ₘ Γ.map (ILLFormula.relabel some)) (C.relabel some) →
      ILLDeriv L Ax (A.ex ::ₘ Γ) C
  /-- Contraction for `!`-formulas. -/
  | con {α : Type w} {Γ : Multiset (ILLFormula L α)} {A C : ILLFormula L α} :
      ILLDeriv L Ax (A.bang ::ₘ A.bang ::ₘ Γ) C → ILLDeriv L Ax (A.bang ::ₘ Γ) C
  /-- Weakening for `!`-formulas. -/
  | wkn {α : Type w} {Γ : Multiset (ILLFormula L α)} {A C : ILLFormula L α} :
      ILLDeriv L Ax Γ C → ILLDeriv L Ax (A.bang ::ₘ Γ) C
  /-- Promotion (`!R`) on a `!`-prefixed context `Γ.map bang`. -/
  | bangR {α : Type w} {Γ : Multiset (ILLFormula L α)} {A : ILLFormula L α} :
      ILLDeriv L Ax (Γ.map ILLFormula.bang) A →
      ILLDeriv L Ax (Γ.map ILLFormula.bang) A.bang
  /-- Dereliction (`!L`). -/
  | bangL {α : Type w} {Γ : Multiset (ILLFormula L α)} {A C : ILLFormula L α} :
      ILLDeriv L Ax (A ::ₘ Γ) C → ILLDeriv L Ax (A.bang ::ₘ Γ) C

/-- Provability of a formula `A` with empty antecedent context (`∅ ⊢_Ax A`). -/
def ILLProves (L : FirstOrder.Language.{u, v})
    (Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop)
    {α : Type w} (A : ILLFormula L α) : Prop :=
  ILLDeriv L Ax 0 A

/-- Definitional expansion of `ILLProves`. -/
theorem illProves_def {L : FirstOrder.Language.{u, v}}
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    {α : Type w} (A : ILLFormula L α) :
    ILLProves L Ax A = ILLDeriv L Ax 0 A := rfl

/-- Characterization of `ILLProves`. -/
theorem illProves_iff {L : FirstOrder.Language.{u, v}}
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    {α : Type w} {A : ILLFormula L α} :
    ILLProves L Ax A ↔ ILLDeriv L Ax 0 A := Iff.rfl

/-- Linear equivalence `A ≡_Ax B` defined as provability of `A ⧟ B`. -/
def ILLEquiv (L : FirstOrder.Language.{u, v})
    (Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop)
    {α : Type w} (A B : ILLFormula L α) : Prop :=
  ILLProves L Ax (A.lequiv B)

/-- Definitional expansion of `ILLEquiv`. -/
theorem illEquiv_def {L : FirstOrder.Language.{u, v}}
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    {α : Type w} (A B : ILLFormula L α) :
    ILLEquiv L Ax A B = ILLProves L Ax (A.lequiv B) := rfl

/-- Characterization of `ILLEquiv`. -/
theorem illEquiv_iff {L : FirstOrder.Language.{u, v}}
    {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}
    {α : Type w} {A B : ILLFormula L α} :
    ILLEquiv L Ax A B ↔ ILLDeriv L Ax 0 (A.lequiv B) := Iff.rfl

/-- An axiom schema `Ax` is relabelling-closed if `Ax A B` implies `Ax (A.relabel f) (B.relabel f)`
for every variable renaming `f : α → β`. -/
def IsRelabelClosed {L : FirstOrder.Language.{u, v}}
    (Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop) : Prop :=
  ∀ {α β : Type w} (f : α → β) {A B : ILLFormula L α},
    Ax A B → Ax (A.relabel f) (B.relabel f)

/-- Definitional expansion of `IsRelabelClosed`. -/
theorem isRelabelClosed_def {L : FirstOrder.Language.{u, v}}
    (Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop) :
    IsRelabelClosed Ax =
      ∀ {α β : Type w} (f : α → β) {A B : ILLFormula L α},
        Ax A B → Ax (A.relabel f) (B.relabel f) := rfl

/-! ### Monotonicity, relabelling, and derived sequent rules -/

section Structural

variable {L : FirstOrder.Language.{u, v}}
variable {Ax Ax₁ Ax₂ : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}

/-- Derivability is monotone in the axiom schema `Ax`. -/
theorem ILLDeriv.mono (h : ∀ {α : Type w} {A B : ILLFormula L α}, Ax₁ A B → Ax₂ A B)
    {α : Type w} {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α} :
    ILLDeriv L Ax₁ Γ C → ILLDeriv L Ax₂ Γ C := by
  intro d
  induction d with
  | id A => exact .id A
  | cut _ _ ih₁ ih₂ => exact .cut ih₁ ih₂
  | ax ha => exact .ax (h ha)
  | oneL _ ih => exact .oneL ih
  | oneR => exact .oneR
  | topR => exact .topR
  | zeroL => exact .zeroL
  | tensorR _ _ ih₁ ih₂ => exact .tensorR ih₁ ih₂
  | tensorL _ ih => exact .tensorL ih
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih₁ ih₂ => exact .lolliL ih₁ ih₂
  | awithR _ _ ih₁ ih₂ => exact .awithR ih₁ ih₂
  | awithL₁ _ ih => exact .awithL₁ ih
  | awithL₂ _ ih => exact .awithL₂ ih
  | oplusR₁ _ ih => exact .oplusR₁ ih
  | oplusR₂ _ ih => exact .oplusR₂ ih
  | oplusL _ _ ih₁ ih₂ => exact .oplusL ih₁ ih₂
  | allR _ ih => exact .allR ih
  | allL _ ih => exact .allL ih
  | exR _ ih => exact .exR ih
  | exL _ ih => exact .exL ih
  | con _ ih => exact .con ih
  | wkn _ ih => exact .wkn ih
  | bangR _ ih => exact .bangR ih
  | bangL _ ih => exact .bangL ih

/-- Provability is monotone in the axiom schema `Ax`. -/
theorem ILLProves.mono (h : ∀ {α : Type w} {A B : ILLFormula L α}, Ax₁ A B → Ax₂ A B)
    {α : Type w} {A : ILLFormula L α} :
    ILLProves L Ax₁ A → ILLProves L Ax₂ A :=
  ILLDeriv.mono h

/-- Linear equivalence is monotone in the axiom schema `Ax`. -/
theorem ILLEquiv.mono (h : ∀ {α : Type w} {A B : ILLFormula L α}, Ax₁ A B → Ax₂ A B)
    {α : Type w} {A B : ILLFormula L α} :
    ILLEquiv L Ax₁ A B → ILLEquiv L Ax₂ A B :=
  ILLDeriv.mono h

/-- Derivability is preserved by arbitrary variable relabelling whenever `Ax` is relabelling-closed.
-/
theorem ILLDeriv.relabel (hAx : IsRelabelClosed Ax) {α β : Type w} (f : α → β)
    {Γ : Multiset (ILLFormula L α)} {C : ILLFormula L α}
    (d : ILLDeriv L Ax Γ C) :
    ILLDeriv L Ax (Γ.map (ILLFormula.relabel f)) (C.relabel f) := by
  induction d generalizing β with
  | id A =>
    rw [Multiset.map_singleton]
    exact .id (A.relabel f)
  | cut _ _ ih₁ ih₂ =>
    rw [Multiset.map_add]
    exact .cut (ih₁ f) (by simpa only [Multiset.map_cons] using ih₂ f)
  | ax h =>
    rw [Multiset.map_singleton]
    exact .ax (hAx f h)
  | oneL _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_one]
    exact .oneL (ih f)
  | oneR =>
    rw [Multiset.map_zero, ILLFormula.relabel_one]
    exact .oneR
  | topR =>
    rw [ILLFormula.relabel_top]
    exact .topR
  | zeroL =>
    rw [Multiset.map_cons, ILLFormula.relabel_zero]
    exact .zeroL
  | tensorR _ _ ih₁ ih₂ =>
    rw [Multiset.map_add, ILLFormula.relabel_tensor]
    exact .tensorR (ih₁ f) (ih₂ f)
  | tensorL _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_tensor]
    exact .tensorL (by simpa only [Multiset.map_cons] using ih f)
  | lolliR _ ih =>
    rw [ILLFormula.relabel_lolli]
    exact .lolliR (by simpa only [Multiset.map_cons] using ih f)
  | lolliL _ _ ih₁ ih₂ =>
    rw [Multiset.map_cons, Multiset.map_add, ILLFormula.relabel_lolli]
    exact .lolliL (ih₁ f) (by simpa only [Multiset.map_cons] using ih₂ f)
  | awithR _ _ ih₁ ih₂ =>
    rw [ILLFormula.relabel_awith]
    exact .awithR (ih₁ f) (ih₂ f)
  | awithL₁ _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_awith]
    exact .awithL₁ (by simpa only [Multiset.map_cons] using ih f)
  | awithL₂ _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_awith]
    exact .awithL₂ (by simpa only [Multiset.map_cons] using ih f)
  | oplusR₁ _ ih =>
    rw [ILLFormula.relabel_oplus]
    exact .oplusR₁ (ih f)
  | oplusR₂ _ ih =>
    rw [ILLFormula.relabel_oplus]
    exact .oplusR₂ (ih f)
  | oplusL _ _ ih₁ ih₂ =>
    rw [Multiset.map_cons, ILLFormula.relabel_oplus]
    exact .oplusL (by simpa only [Multiset.map_cons] using ih₁ f)
      (by simpa only [Multiset.map_cons] using ih₂ f)
  | @allR _ Γ' A _ ih =>
    rw [ILLFormula.relabel_all]
    refine .allR ?_
    have hmap :
        (Γ'.map (ILLFormula.relabel f)).map (ILLFormula.relabel some) =
          (Γ'.map (ILLFormula.relabel some)).map (ILLFormula.relabel (Option.map f)) := by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun φ _ ↦ ?_
      simp [Function.comp]
    rw [hmap]
    exact ih (Option.map f)
  | @allL _ Γ' A t C _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_all]
    refine .allL (t := t.relabel f) ?_
    simpa only [Multiset.map_cons, ILLFormula.relabel_inst] using ih f
  | @exR _ Γ' A t _ ih =>
    rw [ILLFormula.relabel_ex]
    refine .exR (t := t.relabel f) ?_
    simpa only [ILLFormula.relabel_inst] using ih f
  | @exL _ Γ' A C _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_ex]
    refine .exL ?_
    have hmap :
        (Γ'.map (ILLFormula.relabel f)).map (ILLFormula.relabel some) =
          (Γ'.map (ILLFormula.relabel some)).map (ILLFormula.relabel (Option.map f)) := by
      simp only [Multiset.map_map]
      refine Multiset.map_congr rfl fun φ _ ↦ ?_
      simp [Function.comp]
    rw [hmap]
    have ih' := ih (Option.map f)
    simp only [Multiset.map_cons, ILLFormula.relabel_comp] at ih' ⊢
    exact ih'
  | con _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_bang]
    exact .con (by simpa only [Multiset.map_cons, ILLFormula.relabel_bang] using ih f)
  | wkn _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_bang]
    exact .wkn (ih f)
  | @bangR _ Γ' A _ ih =>
    have hmap :
        (Γ'.map ILLFormula.bang).map (ILLFormula.relabel f) =
          (Γ'.map (ILLFormula.relabel f)).map ILLFormula.bang := by
      simp only [Multiset.map_map]
      rfl
    rw [hmap, ILLFormula.relabel_bang]
    exact .bangR (by simpa only [← hmap] using ih f)
  | bangL _ ih =>
    rw [Multiset.map_cons, ILLFormula.relabel_bang]
    exact .bangL (by simpa only [Multiset.map_cons] using ih f)

/-- Provability is preserved by variable relabelling when `Ax` is relabelling-closed. -/
theorem ILLProves.relabel (hAx : IsRelabelClosed Ax) {α β : Type w} (f : α → β)
    {A : ILLFormula L α} (h : ILLProves L Ax A) :
    ILLProves L Ax (A.relabel f) := by
  simpa only [ILLProves, Multiset.map_zero] using ILLDeriv.relabel hAx f h

/-- Linear equivalence is preserved by variable relabelling when `Ax` is relabelling-closed. -/
theorem ILLEquiv.relabel (hAx : IsRelabelClosed Ax) {α β : Type w} (f : α → β)
    {A B : ILLFormula L α} (h : ILLEquiv L Ax A B) :
    ILLEquiv L Ax (A.relabel f) (B.relabel f) := by
  simpa only [ILLEquiv, ILLFormula.relabel_lequiv] using ILLProves.relabel hAx f h

/-- Modus ponens for linear implication: `Γ ⊢ A ⊸ B` and `Δ ⊢ A` yield `Γ, Δ ⊢ B`. -/
theorem ILLDeriv.mp {α : Type w} {Γ Δ : Multiset (ILLFormula L α)} {A B : ILLFormula L α}
    (d₁ : ILLDeriv L Ax Γ (A.lolli B)) (d₂ : ILLDeriv L Ax Δ A) :
    ILLDeriv L Ax (Γ + Δ) B := by
  refine .cut d₁ ?_
  simpa only [add_zero] using ILLDeriv.lolliL d₂ (.id B)

/-- Single-formula cut: `Γ ⊢ A` and `A ⊢ C` yield `Γ ⊢ C`. -/
theorem ILLDeriv.cut1 {α : Type w} {Γ : Multiset (ILLFormula L α)} {A C : ILLFormula L α}
    (d₁ : ILLDeriv L Ax Γ A) (d₂ : ILLDeriv L Ax {A} C) :
    ILLDeriv L Ax Γ C := by
  have h : ILLDeriv L Ax (A ::ₘ (0 : Multiset (ILLFormula L α))) C := by
    rwa [← Multiset.singleton_add, add_zero]
  simpa only [add_zero] using ILLDeriv.cut d₁ h

/-- Forward entailment `{A} ⊢ B` extracted from a linear equivalence `A ≡ B`. -/
theorem ILLDeriv.of_lequiv {α : Type w} {A B : ILLFormula L α}
    (h : ILLEquiv L Ax A B) : ILLDeriv L Ax {A} B := by
  have hImp : ILLDeriv L Ax 0 (A.lolli B) := by
    refine .cut1 h (.awithL₁ (.id (A.lolli B)))
  simpa only [zero_add] using ILLDeriv.mp hImp (.id A)

/-- Backward entailment `{B} ⊢ A` extracted from a linear equivalence `A ≡ B`. -/
theorem ILLDeriv.of_lequiv_symm {α : Type w} {A B : ILLFormula L α}
    (h : ILLEquiv L Ax A B) : ILLDeriv L Ax {B} A := by
  have hImp : ILLDeriv L Ax 0 (B.lolli A) := by
    refine .cut1 h (.awithL₂ (.id (B.lolli A)))
  simpa only [zero_add] using ILLDeriv.mp hImp (.id B)

/-- Two-way entailment `{A} ⊢ B` and `{B} ⊢ A` yields linear equivalence `A ≡ B`. -/
theorem ILLDeriv.lequiv_of_both {α : Type w} {A B : ILLFormula L α}
    (d₁ : ILLDeriv L Ax {A} B) (d₂ : ILLDeriv L Ax {B} A) :
    ILLEquiv L Ax A B := by
  refine .awithR (.lolliR ?_) (.lolliR ?_)
  · rwa [← Multiset.singleton_add, add_zero]
  · rwa [← Multiset.singleton_add, add_zero]

/-- Context weakening under a `0`-conclusion: `Γ ⊢ 0` implies `Γ, Δ ⊢ 0`. -/
theorem ILLDeriv.weaken_zero {α : Type w} {Γ Δ : Multiset (ILLFormula L α)}
    (d : ILLDeriv L Ax Γ .zero) : ILLDeriv L Ax (Γ + Δ) .zero :=
  .cut d .zeroL

/-- Context weakening under a negated conclusion: `Γ ⊢ ¬A` implies `Γ, Δ ⊢ ¬A`. -/
theorem ILLDeriv.weaken_neg {α : Type w} {Γ Δ : Multiset (ILLFormula L α)} {A : ILLFormula L α}
    (d : ILLDeriv L Ax Γ A.neg) : ILLDeriv L Ax (Γ + Δ) A.neg := by
  refine .lolliR ?_
  have h0 : ILLDeriv L Ax (Γ + {A}) .zero := ILLDeriv.mp d (.id A)
  have h1 : ILLDeriv L Ax ((Γ + {A}) + Δ) .zero := ILLDeriv.weaken_zero h0
  simpa only [← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h1

end Structural

/-! ### Equivalence, replacement, and congruence for linear equivalence -/

section EquivalenceAndCongruence

variable {L : FirstOrder.Language.{u, v}}
variable {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}

/-- Reflexivity of linear equivalence. -/
theorem ILLEquiv.refl {α : Type w} (A : ILLFormula L α) : ILLEquiv L Ax A A :=
  ILLDeriv.lequiv_of_both (.id A) (.id A)

/-- Symmetry of linear equivalence. -/
theorem ILLEquiv.symm {α : Type w} {A B : ILLFormula L α} (h : ILLEquiv L Ax A B) :
    ILLEquiv L Ax B A :=
  ILLDeriv.lequiv_of_both (ILLDeriv.of_lequiv_symm h) (ILLDeriv.of_lequiv h)

/-- Transitivity of linear equivalence. -/
theorem ILLEquiv.trans {α : Type w} {A B C : ILLFormula L α}
    (h₁ : ILLEquiv L Ax A B) (h₂ : ILLEquiv L Ax B C) : ILLEquiv L Ax A C :=
  ILLDeriv.lequiv_of_both
    (.cut1 (ILLDeriv.of_lequiv h₁) (ILLDeriv.of_lequiv h₂))
    (.cut1 (ILLDeriv.of_lequiv h₂.symm) (ILLDeriv.of_lequiv h₁.symm))

/-- Forward modus ponens on theoremhood for linear equivalence. -/
theorem ILLEquiv.mp {α : Type w} {A B : ILLFormula L α}
    (h : ILLEquiv L Ax A B) (hA : ILLProves L Ax A) : ILLProves L Ax B :=
  .cut1 hA (ILLDeriv.of_lequiv h)

/-- Backward modus ponens on theoremhood for linear equivalence. -/
theorem ILLEquiv.mpr {α : Type w} {A B : ILLFormula L α}
    (h : ILLEquiv L Ax A B) (hB : ILLProves L Ax B) : ILLProves L Ax A :=
  h.symm.mp hB

/-- Replaces an antecedent formula by a linearly equivalent formula. -/
theorem ILLEquiv.replace_left {α : Type w} {Γ : Multiset (ILLFormula L α)}
    {A₁ A₂ C : ILLFormula L α}
    (h : ILLEquiv L Ax A₁ A₂) (d : ILLDeriv L Ax (A₁ ::ₘ Γ) C) :
    ILLDeriv L Ax (A₂ ::ₘ Γ) C := by
  simpa only [Multiset.singleton_add] using ILLDeriv.cut (ILLDeriv.of_lequiv h.symm) d

/-- Replaces the succedent formula by a linearly equivalent formula. -/
theorem ILLEquiv.replace_right {α : Type w} {Γ : Multiset (ILLFormula L α)}
    {B₁ B₂ : ILLFormula L α}
    (h : ILLEquiv L Ax B₁ B₂) (d : ILLDeriv L Ax Γ B₁) :
    ILLDeriv L Ax Γ B₂ :=
  .cut1 d (ILLDeriv.of_lequiv h)

private lemma tensor_mono_equiv {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLDeriv L Ax {A₁.tensor B₁} (A₂.tensor B₂) := by
  refine .tensorL ?_
  have h := ILLDeriv.tensorR (ILLDeriv.of_lequiv hA) (ILLDeriv.of_lequiv hB)
  simpa only [Multiset.singleton_add, add_zero] using
    (by simpa only [← Multiset.singleton_add, add_zero] using h :
      ILLDeriv L Ax (A₁ ::ₘ B₁ ::ₘ 0) (A₂.tensor B₂))

/-- Congruence of `ILLEquiv` under `⊗`. -/
theorem ILLEquiv.tensor_congr {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLEquiv L Ax (A₁.tensor B₁) (A₂.tensor B₂) :=
  ILLDeriv.lequiv_of_both (tensor_mono_equiv hA hB) (tensor_mono_equiv hA.symm hB.symm)

private lemma awith_mono_equiv {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLDeriv L Ax {A₁.awith B₁} (A₂.awith B₂) :=
  .awithR (.awithL₁ (ILLDeriv.of_lequiv hA)) (.awithL₂ (ILLDeriv.of_lequiv hB))

/-- Congruence of `ILLEquiv` under `&`. -/
theorem ILLEquiv.awith_congr {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLEquiv L Ax (A₁.awith B₁) (A₂.awith B₂) :=
  ILLDeriv.lequiv_of_both (awith_mono_equiv hA hB) (awith_mono_equiv hA.symm hB.symm)

private lemma oplus_mono_equiv {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLDeriv L Ax {A₁.oplus B₁} (A₂.oplus B₂) :=
  .oplusL (.oplusR₁ (ILLDeriv.of_lequiv hA)) (.oplusR₂ (ILLDeriv.of_lequiv hB))

/-- Congruence of `ILLEquiv` under `⊕`. -/
theorem ILLEquiv.oplus_congr {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLEquiv L Ax (A₁.oplus B₁) (A₂.oplus B₂) :=
  ILLDeriv.lequiv_of_both (oplus_mono_equiv hA hB) (oplus_mono_equiv hA.symm hB.symm)

private lemma lolli_mono_equiv {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLDeriv L Ax {A₁.lolli B₁} (A₂.lolli B₂) := by
  refine .lolliR ?_
  have h := ILLDeriv.lolliL (ILLDeriv.of_lequiv hA.symm) (ILLDeriv.of_lequiv hB)
  simpa only [← Multiset.singleton_add, add_zero, zero_add, add_comm] using h

/-- Congruence of `ILLEquiv` under `⊸`. -/
theorem ILLEquiv.lolli_congr {α : Type w} {A₁ A₂ B₁ B₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) (hB : ILLEquiv L Ax B₁ B₂) :
    ILLEquiv L Ax (A₁.lolli B₁) (A₂.lolli B₂) :=
  ILLDeriv.lequiv_of_both (lolli_mono_equiv hA hB) (lolli_mono_equiv hA.symm hB.symm)

/-- Congruence of `ILLEquiv` under linear negation `¬`. -/
theorem ILLEquiv.neg_congr {α : Type w} {A₁ A₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) :
    ILLEquiv L Ax A₁.neg A₂.neg :=
  hA.lolli_congr (.refl .zero)

private lemma all_mono_equiv {α : Type w} {A₁ A₂ : ILLFormula L (Option α)}
    (hA : ILLEquiv L Ax A₁ A₂) :
    ILLDeriv L Ax {A₁.all} A₂.all := by
  refine .allR ?_
  rw [Multiset.map_singleton, ILLFormula.relabel_all]
  refine .allL (t := Term.var none) ?_
  rw [ILLFormula.inst_relabel_map_some_var_none]
  exact ILLDeriv.of_lequiv hA

/-- Congruence of `ILLEquiv` under universal quantification `∀`. -/
theorem ILLEquiv.all_congr {α : Type w} {A₁ A₂ : ILLFormula L (Option α)}
    (hA : ILLEquiv L Ax A₁ A₂) :
    ILLEquiv L Ax A₁.all A₂.all :=
  ILLDeriv.lequiv_of_both (all_mono_equiv hA) (all_mono_equiv hA.symm)

private lemma ex_mono_equiv {α : Type w} {A₁ A₂ : ILLFormula L (Option α)}
    (hA : ILLEquiv L Ax A₁ A₂) :
    ILLDeriv L Ax {A₁.ex} A₂.ex := by
  refine .exL ?_
  rw [Multiset.map_zero, ILLFormula.relabel_ex]
  refine .exR (t := Term.var none) ?_
  rw [ILLFormula.inst_relabel_map_some_var_none]
  exact ILLDeriv.of_lequiv hA

/-- Congruence of `ILLEquiv` under existential quantification `∃`. -/
theorem ILLEquiv.ex_congr {α : Type w} {A₁ A₂ : ILLFormula L (Option α)}
    (hA : ILLEquiv L Ax A₁ A₂) :
    ILLEquiv L Ax A₁.ex A₂.ex :=
  ILLDeriv.lequiv_of_both (ex_mono_equiv hA) (ex_mono_equiv hA.symm)

end EquivalenceAndCongruence

/-! ### Core ILL derivations and equivalences -/

section CoreTheorems

variable {L : FirstOrder.Language.{u, v}}
variable {Ax : ∀ {α : Type w}, ILLFormula L α → ILLFormula L α → Prop}

/-- Double-negation introduction: `A ⊢ ¬¬A`. -/
theorem ILLDeriv.to_neg_neg {α : Type w} (A : ILLFormula L α) :
    ILLDeriv L Ax {A} A.neg.neg := by
  refine .lolliR ?_
  have h := ILLDeriv.lolliL (Ax := Ax) (.id A) (.id .zero)
  change ILLDeriv L Ax (A.lolli .zero ::ₘ {A}) .zero
  simpa only [← Multiset.singleton_add, add_zero, zero_add, add_comm] using h

/-- Contraposition for linear negation: `A ⊢ B` implies `¬B ⊢ ¬A`. -/
theorem ILLDeriv.neg_contrapose {α : Type w} {A B : ILLFormula L α}
    (d : ILLDeriv L Ax {A} B) : ILLDeriv L Ax {B.neg} A.neg := by
  refine .lolliR ?_
  have h := ILLDeriv.lolliL d (.id .zero)
  change ILLDeriv L Ax (A ::ₘ {B.lolli .zero}) .zero
  simpa only [← Multiset.singleton_add, add_zero, zero_add, add_comm] using h

/-- Monotonicity of double negation: `A ⊢ B` implies `¬¬A ⊢ ¬¬B`. -/
theorem ILLDeriv.neg_neg_mono {α : Type w} {A B : ILLFormula L α}
    (d : ILLDeriv L Ax {A} B) : ILLDeriv L Ax {A.neg.neg} B.neg.neg :=
  ILLDeriv.neg_contrapose (ILLDeriv.neg_contrapose d)

/-- Triple linear negation collapses to single negation: `¬¬¬A ≡ ¬A`. -/
theorem ILLDeriv.neg_neg_neg_lequiv_neg {α : Type w} (A : ILLFormula L α) :
    ILLEquiv L Ax A.neg.neg.neg A.neg :=
  ILLDeriv.lequiv_of_both (ILLDeriv.neg_contrapose (ILLDeriv.to_neg_neg A))
    (ILLDeriv.to_neg_neg A.neg)

/-- Monotonicity of the exponential `!`: `A ⊢ B` implies `!A ⊢ !B`. -/
theorem ILLDeriv.bang_mono {α : Type w} {A B : ILLFormula L α}
    (d : ILLDeriv L Ax {A} B) : ILLDeriv L Ax {A.bang} B.bang := by
  rw [← Multiset.map_singleton ILLFormula.bang A]
  exact .bangR (by simpa only [Multiset.map_singleton] using .bangL d)

/-- Congruence of `ILLEquiv` under the exponential `!`. -/
theorem ILLEquiv.bang_congr {α : Type w} {A₁ A₂ : ILLFormula L α}
    (hA : ILLEquiv L Ax A₁ A₂) :
    ILLEquiv L Ax A₁.bang A₂.bang :=
  ILLDeriv.lequiv_of_both (ILLDeriv.bang_mono (ILLDeriv.of_lequiv hA))
    (ILLDeriv.bang_mono (ILLDeriv.of_lequiv hA.symm))

/-- Idempotence of the exponential: `!!A ≡ !A`. -/
theorem ILLDeriv.bang_bang_lequiv_bang {α : Type w} (A : ILLFormula L α) :
    ILLEquiv L Ax A.bang.bang A.bang := by
  refine ILLDeriv.lequiv_of_both (.bangL (.id A.bang)) ?_
  rw [← Multiset.map_singleton ILLFormula.bang A]
  exact .bangR (by simpa only [Multiset.map_singleton] using .id A.bang)

/-- Exponential absorption of additive falsum: `0 ≡ !0`. -/
theorem ILLDeriv.zero_lequiv_bang_zero {α : Type w} :
    ILLEquiv L Ax (.zero : ILLFormula L α) ((.zero : ILLFormula L α).bang) :=
  ILLDeriv.lequiv_of_both .zeroL (.bangL (.id .zero))

/-- Exponential invariance of multiplicative unit: `1 ≡ !1`. -/
theorem ILLDeriv.one_lequiv_bang_one {α : Type w} :
    ILLEquiv L Ax (.one : ILLFormula L α) ((.one : ILLFormula L α).bang) := by
  refine ILLDeriv.lequiv_of_both ?_ (.bangL (.oneL .oneR))
  refine .oneL ?_
  rw [← Multiset.map_zero ILLFormula.bang]
  exact .bangR .oneR

/-- Promotion from a single `!`-premise: `!A ⊢ B` implies `!A ⊢ !B`. -/
theorem ILLDeriv.bang_lolli_bang_of_single {α : Type w} {A B : ILLFormula L α}
    (d : ILLDeriv L Ax {A.bang} B) : ILLDeriv L Ax {A.bang} B.bang := by
  rw [← Multiset.map_singleton ILLFormula.bang A]
  exact .bangR (by simpa only [Multiset.map_singleton] using d)

end CoreTheorems

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity witness: a non-empty relabelling-closed axiom schema `Ax` and a closed quantified
theorem `∅ ⊢ ∀ x. P(x) ⊸ P(x)` over a concrete relational first-order language. -/
theorem exists_nontrivial_ill_derivation :
    ∃ (L : FirstOrder.Language.{0, 0})
      (Ax : ∀ {α : Type}, ILLFormula L α → ILLFormula L α → Prop)
      (R : L.Relations 1),
      IsRelabelClosed Ax ∧
        (∃ A B : ILLFormula L PUnit, Ax A B) ∧
        ILLProves L Ax (α := Empty) (.all (.lolli (.atom R fun _ ↦ .var none)
          (.atom R fun _ ↦ .var none))) := by
  let L : FirstOrder.Language.{0, 0} :=
    { Functions := fun _ ↦ Empty
      Relations := fun
        | 1 => PUnit
        | _ => Empty }
  let Ax : ∀ {α : Type}, ILLFormula L α → ILLFormula L α → Prop := fun A B ↦ A = B
  refine ⟨L, Ax, PUnit.unit, ?_, ⟨.one, .one, rfl⟩, ?_⟩
  · rintro α β f A B rfl
    rfl
  · refine .allR ?_
    rw [Multiset.map_zero]
    exact .lolliR (.id _)

end NonVacuity

end LinearLogic
