module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Multiset.ZeroCons
public import Mathlib.Logic.Relation

import Mathlib.Data.Multiset.AddSub

/-!
# Intuitionistic Multiplicative--Exponential Linear Logic ($\mathrm{IMELL}$)

This module formalizes the syntax and Gentzen-style sequent calculus for unit-free
Intuitionistic Multiplicative--Exponential Linear Logic ($\mathrm{IMELL}$):

- `LinearLogic.IMELLFormula`: inductive type of $\mathrm{IMELL}$ formulas over propositional
  atoms `α` with multiplicative conjunction (`tensor`), linear implication (`lolli`), and the
  exponential modality (`bang`).
- `LinearLogic.IMELLFormula.isBang`, `LinearLogic.IMELLFormula.degree`,
  `LinearLogic.IMELLFormula.ImmediateSubformula`, `LinearLogic.IMELLFormula.IsSubformula`,
  `LinearLogic.IMELLFormula.subformulas`, `LinearLogic.IMELLFormula.atomsFinset`, and
  `LinearLogic.IMELLFormula.map`: exponential predicate, syntactic degree, subformula relation and
  finset, atom support, and functorial variable renaming.
- `LinearLogic.IMELLFormula.evalProp`: forgetful classical propositional interpretation of
  $\mathrm{IMELL}$ formulas.
- `LinearLogic.IMELLDeriv` and `LinearLogic.IMELLProves`: sequent calculus derivation trees
  (identity, cut, tensor left/right, linear implication left/right, dereliction, promotion,
  exponential weakening, and exponential contraction) and the induced provability predicate.
- `LinearLogic.IMELLDeriv.castContext`, `LinearLogic.IMELLDeriv.map`,
  `LinearLogic.IMELLDeriv.weakMultiset`, canonical non-vacuity derivations (`tensorComm`,
  `digging`, `derelictionId`, `bangCojoin`, `unitSim`), and non-provability of atomic sequents
  from the empty context (`LinearLogic.not_imellProves_empty_atom`).

## Main declarations

- `LinearLogic.IMELLFormula`, `LinearLogic.IMELLFormula.isBang`,
  `LinearLogic.IMELLFormula.degree`, `LinearLogic.IMELLFormula.ImmediateSubformula`,
  `LinearLogic.IMELLFormula.IsSubformula`, `LinearLogic.IMELLFormula.subformulas`,
  `LinearLogic.IMELLFormula.atomsFinset`, `LinearLogic.IMELLFormula.map`,
  `LinearLogic.IMELLFormula.evalProp`.
- `LinearLogic.IMELLDeriv`, `LinearLogic.IMELLProves`, `LinearLogic.IMELLDeriv.castContext`,
  `LinearLogic.IMELLDeriv.castContext_def`, `LinearLogic.IMELLDeriv.castContext_refl`,
  `LinearLogic.IMELLDeriv.castSuccedent`, `LinearLogic.IMELLDeriv.castSuccedent_def`,
  `LinearLogic.IMELLDeriv.castSuccedent_refl`, `LinearLogic.IMELLDeriv.map`,
  `LinearLogic.IMELLDeriv.map_ax`, `LinearLogic.IMELLDeriv.map_cut`,
  `LinearLogic.IMELLDeriv.map_tensorR`, `LinearLogic.IMELLDeriv.map_tensorL`,
  `LinearLogic.IMELLDeriv.map_lolliL`, `LinearLogic.IMELLDeriv.map_bangL`,
  `LinearLogic.IMELLDeriv.map_bangR`, `LinearLogic.IMELLDeriv.map_weak`,
  `LinearLogic.IMELLDeriv.map_contr`, `LinearLogic.IMELLDeriv.weakMultiset`,
  `LinearLogic.IMELLDeriv.weakMultiset_def`, `LinearLogic.IMELLDeriv.weakMultiset_zero`,
  `LinearLogic.IMELLDeriv.weakMultiset_singleton`.
- `LinearLogic.IMELLDeriv.tensorComm`, `LinearLogic.IMELLDeriv.tensorComm_def`,
  `LinearLogic.IMELLDeriv.digging`, `LinearLogic.IMELLDeriv.digging_def`,
  `LinearLogic.IMELLDeriv.derelictionId`, `LinearLogic.IMELLDeriv.derelictionId_def`,
  `LinearLogic.IMELLDeriv.bangCojoin`, `LinearLogic.IMELLDeriv.bangCojoin_def`,
  `LinearLogic.IMELLDeriv.unitSim`, `LinearLogic.IMELLDeriv.unitSim_def`,
  `LinearLogic.IMELLDeriv.evalProp`, `LinearLogic.not_imellProves_empty_atom`.
-/

public section

namespace LinearLogic

universe u v

/-! ### Formulas, degree, subformulas, and renaming -/

/-- Formulas of unit-free propositional Intuitionistic Multiplicative--Exponential Linear Logic
($\mathrm{IMELL}$) over a type `α` of propositional atoms. -/
inductive IMELLFormula (α : Type u) : Type u
  /-- Propositional atom `a`. -/
  | atom (a : α)
  /-- Multiplicative conjunction `\phi \otimes \psi`. -/
  | tensor (φ ψ : IMELLFormula α)
  /-- Linear implication `\phi \multimap \psi`. -/
  | lolli (φ ψ : IMELLFormula α)
  /-- Exponential modality `!\phi`. -/
  | bang (φ : IMELLFormula α)
  deriving DecidableEq

namespace IMELLFormula

section

variable {α : Type u}

/-- Boolean predicate testing whether an `IMELLFormula` has `!` (`bang`) as its outermost
connective. -/
def isBang : IMELLFormula α → Bool
  | .bang _ => true
  | _ => false

/-- `isBang` is `false` on propositional atoms. -/
@[simp]
theorem isBang_atom (a : α) : (atom a).isBang = false := by rfl

/-- `isBang` is `false` on multiplicative conjunctions. -/
@[simp]
theorem isBang_tensor (φ ψ : IMELLFormula α) : (φ.tensor ψ).isBang = false := by rfl

/-- `isBang` is `false` on linear implications. -/
@[simp]
theorem isBang_lolli (φ ψ : IMELLFormula α) : (φ.lolli ψ).isBang = false := by rfl

/-- `isBang` is `true` on exponential formulas. -/
@[simp]
theorem isBang_bang (φ : IMELLFormula α) : φ.bang.isBang = true := by rfl

/-- Characterization of `isBang φ = true`. -/
theorem isBang_eq_true_iff {φ : IMELLFormula α} : φ.isBang = true ↔ ∃ ψ, φ = .bang ψ := by
  cases φ <;> simp

/-- Characterization of `isBang φ = false`. -/
theorem isBang_eq_false_iff {φ : IMELLFormula α} : φ.isBang = false ↔ ∀ ψ, φ ≠ .bang ψ := by
  cases φ <;> simp

/-- Syntactic degree (size) of an `IMELLFormula`, equal to `1` on atoms, `φ.degree + 1` on
`!\phi`, and `φ.degree + ψ.degree + 1` on binary connectives. -/
def degree : IMELLFormula α → ℕ
  | .atom _ => 1
  | .tensor φ ψ => φ.degree + ψ.degree + 1
  | .lolli φ ψ => φ.degree + ψ.degree + 1
  | .bang φ => φ.degree + 1

/-- Degree of a propositional atom is `1`. -/
@[simp]
theorem degree_atom (a : α) : (atom a).degree = 1 := by rfl

/-- Degree of `\phi \otimes \psi`. -/
@[simp]
theorem degree_tensor (φ ψ : IMELLFormula α) :
    (φ.tensor ψ).degree = φ.degree + ψ.degree + 1 := by rfl

/-- Degree of `\phi \multimap \psi`. -/
@[simp]
theorem degree_lolli (φ ψ : IMELLFormula α) :
    (φ.lolli ψ).degree = φ.degree + ψ.degree + 1 := by rfl

/-- Degree of `!\phi`. -/
@[simp]
theorem degree_bang (φ : IMELLFormula α) : φ.bang.degree = φ.degree + 1 := by rfl

/-- Every `IMELLFormula` has strictly positive degree. -/
theorem degree_pos (φ : IMELLFormula α) : 0 < φ.degree := by
  cases φ <;> simp

/-- Immediate subformula relation: `ImmediateSubformula φ ψ` holds when `φ` is a direct
constituent of the top-level connective of `ψ`. -/
inductive ImmediateSubformula : IMELLFormula α → IMELLFormula α → Prop
  /-- Left constituent of `\phi \otimes \psi`. -/
  | tensor_left (φ ψ : IMELLFormula α) : ImmediateSubformula φ (φ.tensor ψ)
  /-- Right constituent of `\phi \otimes \psi`. -/
  | tensor_right (φ ψ : IMELLFormula α) : ImmediateSubformula ψ (φ.tensor ψ)
  /-- Left constituent of `\phi \multimap \psi`. -/
  | lolli_left (φ ψ : IMELLFormula α) : ImmediateSubformula φ (φ.lolli ψ)
  /-- Right constituent of `\phi \multimap \psi`. -/
  | lolli_right (φ ψ : IMELLFormula α) : ImmediateSubformula ψ (φ.lolli ψ)
  /-- Immediate subformula of `!\phi`. -/
  | bang_inner (φ : IMELLFormula α) : ImmediateSubformula φ φ.bang

/-- Immediate subformulas have strictly smaller degree. -/
theorem ImmediateSubformula.degree_lt {φ ψ : IMELLFormula α} (h : ImmediateSubformula φ ψ) :
    φ.degree < ψ.degree := by
  cases h <;> simp <;> omega

/-- Reflexive-transitive subformula relation: `IsSubformula φ ψ` means `φ` is a subformula of
`ψ`. -/
def IsSubformula : IMELLFormula α → IMELLFormula α → Prop :=
  Relation.ReflTransGen ImmediateSubformula

/-- Definitional unfolding of `IMELLFormula.IsSubformula`. -/
theorem isSubformula_def :
    (IsSubformula : IMELLFormula α → IMELLFormula α → Prop) =
      Relation.ReflTransGen ImmediateSubformula := by
  rfl

/-- Applied characterization of `IMELLFormula.IsSubformula`. -/
theorem isSubformula_iff {φ ψ : IMELLFormula α} :
    IsSubformula φ ψ ↔ Relation.ReflTransGen ImmediateSubformula φ ψ := by
  exact Iff.rfl

/-- Reflexivity of `IsSubformula`. -/
@[refl]
theorem IsSubformula.refl (φ : IMELLFormula α) : IsSubformula φ φ :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsSubformula`. -/
theorem IsSubformula.trans {φ ψ χ : IMELLFormula α}
    (h₁ : IsSubformula φ ψ) (h₂ : IsSubformula ψ χ) : IsSubformula φ χ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Subformulas have degree at most that of the ambient formula. -/
theorem IsSubformula.degree_le {φ ψ : IMELLFormula α} (h : IsSubformula φ ψ) :
    φ.degree ≤ ψ.degree := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.degree_lt.le

/-- `\phi` is a subformula of `\phi \otimes \psi`. -/
theorem IsSubformula.tensor_left (φ ψ : IMELLFormula α) : IsSubformula φ (φ.tensor ψ) :=
  Relation.ReflTransGen.single (.tensor_left φ ψ)

/-- `\psi` is a subformula of `\phi \otimes \psi`. -/
theorem IsSubformula.tensor_right (φ ψ : IMELLFormula α) : IsSubformula ψ (φ.tensor ψ) :=
  Relation.ReflTransGen.single (.tensor_right φ ψ)

/-- `\phi` is a subformula of `\phi \multimap \psi`. -/
theorem IsSubformula.lolli_left (φ ψ : IMELLFormula α) : IsSubformula φ (φ.lolli ψ) :=
  Relation.ReflTransGen.single (.lolli_left φ ψ)

/-- `\psi` is a subformula of `\phi \multimap \psi`. -/
theorem IsSubformula.lolli_right (φ ψ : IMELLFormula α) : IsSubformula ψ (φ.lolli ψ) :=
  Relation.ReflTransGen.single (.lolli_right φ ψ)

/-- `\phi` is a subformula of `!\phi`. -/
theorem IsSubformula.bang_inner (φ : IMELLFormula α) : IsSubformula φ φ.bang :=
  Relation.ReflTransGen.single (.bang_inner φ)

/-- Finite set of all subformulas of an `IMELLFormula` (including itself). -/
def subformulas [DecidableEq α] : IMELLFormula α → Finset (IMELLFormula α)
  | .atom a => {atom a}
  | .tensor φ ψ => insert (φ.tensor ψ) (φ.subformulas ∪ ψ.subformulas)
  | .lolli φ ψ => insert (φ.lolli ψ) (φ.subformulas ∪ ψ.subformulas)
  | .bang φ => insert φ.bang φ.subformulas

/-- Subformulas of an atom. -/
@[simp]
theorem subformulas_atom [DecidableEq α] (a : α) : (atom a).subformulas = {atom a} := by rfl

/-- Subformulas of `\phi \otimes \psi`. -/
@[simp]
theorem subformulas_tensor [DecidableEq α] (φ ψ : IMELLFormula α) :
    (φ.tensor ψ).subformulas = insert (φ.tensor ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Subformulas of `\phi \multimap \psi`. -/
@[simp]
theorem subformulas_lolli [DecidableEq α] (φ ψ : IMELLFormula α) :
    (φ.lolli ψ).subformulas = insert (φ.lolli ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Subformulas of `!\phi`. -/
@[simp]
theorem subformulas_bang [DecidableEq α] (φ : IMELLFormula α) :
    φ.bang.subformulas = insert φ.bang φ.subformulas := by rfl

/-- Every formula belongs to its own `subformulas` finset. -/
@[simp]
theorem self_mem_subformulas [DecidableEq α] (φ : IMELLFormula α) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Membership in `subformulas` coincides with the reflexive-transitive subformula relation. -/
theorem mem_subformulas_iff_isSubformula [DecidableEq α] {φ ψ : IMELLFormula α} :
    φ ∈ ψ.subformulas ↔ IsSubformula φ ψ := by
  constructor
  · intro h
    induction ψ with
    | atom a =>
      simp only [subformulas_atom, Finset.mem_singleton] at h
      subst h
      exact IsSubformula.refl _
    | tensor ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [subformulas_tensor, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IsSubformula.refl _
      · exact (ih₁ h₁).trans (IsSubformula.tensor_left ψ₁ ψ₂)
      · exact (ih₂ h₂).trans (IsSubformula.tensor_right ψ₁ ψ₂)
    | lolli ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [subformulas_lolli, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IsSubformula.refl _
      · exact (ih₁ h₁).trans (IsSubformula.lolli_left ψ₁ ψ₂)
      · exact (ih₂ h₂).trans (IsSubformula.lolli_right ψ₁ ψ₂)
    | bang ψ₁ ih =>
      simp only [subformulas_bang, Finset.mem_insert] at h
      rcases h with rfl | h₁
      · exact IsSubformula.refl _
      · exact (ih h₁).trans (IsSubformula.bang_inner ψ₁)
  · intro h
    induction h with
    | refl => exact self_mem_subformulas φ
    | tail _ hstep ih =>
      cases hstep <;> simp [ih]

/-- Finite set of propositional atoms occurring in an `IMELLFormula`. -/
def atomsFinset [DecidableEq α] : IMELLFormula α → Finset α
  | .atom a => {a}
  | .tensor φ ψ => φ.atomsFinset ∪ ψ.atomsFinset
  | .lolli φ ψ => φ.atomsFinset ∪ ψ.atomsFinset
  | .bang φ => φ.atomsFinset

/-- Atoms of a propositional atom `a`. -/
@[simp]
theorem atomsFinset_atom [DecidableEq α] (a : α) : (atom a).atomsFinset = {a} := by rfl

/-- Atoms of `\phi \otimes \psi`. -/
@[simp]
theorem atomsFinset_tensor [DecidableEq α] (φ ψ : IMELLFormula α) :
    (φ.tensor ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := by rfl

/-- Atoms of `\phi \multimap \psi`. -/
@[simp]
theorem atomsFinset_lolli [DecidableEq α] (φ ψ : IMELLFormula α) :
    (φ.lolli ψ).atomsFinset = φ.atomsFinset ∪ ψ.atomsFinset := by rfl

/-- Atoms of `!\phi`. -/
@[simp]
theorem atomsFinset_bang [DecidableEq α] (φ : IMELLFormula α) :
    φ.bang.atomsFinset = φ.atomsFinset := by rfl

/-- Subformulas contain at most the atoms of the ambient formula. -/
theorem atomsFinset_subset_of_isSubformula [DecidableEq α] {φ ψ : IMELLFormula α}
    (h : IsSubformula φ ψ) : φ.atomsFinset ⊆ ψ.atomsFinset := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    cases hstep <;> simp

/-- Forgetful classical propositional evaluation of an `IMELLFormula` under an atom valuation
`v : α → Prop`, interpreting `\otimes` as conjunction, `\multimap` as implication, and `!` as the
identity. -/
def evalProp (v : α → Prop) : IMELLFormula α → Prop
  | .atom a => v a
  | .tensor φ ψ => φ.evalProp v ∧ ψ.evalProp v
  | .lolli φ ψ => φ.evalProp v → ψ.evalProp v
  | .bang φ => φ.evalProp v

/-- Evaluation of an atom under `evalProp`. -/
@[simp]
theorem evalProp_atom (v : α → Prop) (a : α) : (atom a).evalProp v = v a := by rfl

/-- Evaluation of `\phi \otimes \psi` under `evalProp`. -/
@[simp]
theorem evalProp_tensor (v : α → Prop) (φ ψ : IMELLFormula α) :
    (φ.tensor ψ).evalProp v = (φ.evalProp v ∧ ψ.evalProp v) := by rfl

/-- Evaluation of `\phi \multimap \psi` under `evalProp`. -/
@[simp]
theorem evalProp_lolli (v : α → Prop) (φ ψ : IMELLFormula α) :
    (φ.lolli ψ).evalProp v = (φ.evalProp v → ψ.evalProp v) := by rfl

/-- Evaluation of `!\phi` under `evalProp`. -/
@[simp]
theorem evalProp_bang (v : α → Prop) (φ : IMELLFormula α) :
    φ.bang.evalProp v = φ.evalProp v := by rfl

end

section

variable {α : Type u} {β : Type v}

/-- Functorial renaming of propositional atoms in an `IMELLFormula` along `f : α → β`. -/
def map (f : α → β) : IMELLFormula α → IMELLFormula β
  | .atom a => .atom (f a)
  | .tensor φ ψ => (φ.map f).tensor (ψ.map f)
  | .lolli φ ψ => (φ.map f).lolli (ψ.map f)
  | .bang φ => (φ.map f).bang

/-- Action of `IMELLFormula.map` on atoms. -/
@[simp]
theorem map_atom (f : α → β) (a : α) : (atom a).map f = atom (f a) := by rfl

/-- Action of `IMELLFormula.map` on `\phi \otimes \psi`. -/
@[simp]
theorem map_tensor (f : α → β) (φ ψ : IMELLFormula α) :
    (φ.tensor ψ).map f = (φ.map f).tensor (ψ.map f) := by rfl

/-- Action of `IMELLFormula.map` on `\phi \multimap \psi`. -/
@[simp]
theorem map_lolli (f : α → β) (φ ψ : IMELLFormula α) :
    (φ.lolli ψ).map f = (φ.map f).lolli (ψ.map f) := by rfl

/-- Action of `IMELLFormula.map` on `!\phi`. -/
@[simp]
theorem map_bang (f : α → β) (φ : IMELLFormula α) : φ.bang.map f = (φ.map f).bang := by rfl

/-- Renaming along `_root_.id` fixes every `IMELLFormula`. -/
@[simp]
theorem map_id (φ : IMELLFormula α) : φ.map _root_.id = φ := by
  induction φ <;> simp [*]

/-- Functoriality of `IMELLFormula.map` under function composition. -/
@[simp]
theorem map_comp {γ : Type*} (g : β → γ) (f : α → β) (φ : IMELLFormula α) :
    φ.map (g ∘ f) = (φ.map f).map g := by
  induction φ <;> simp [*]

/-- Syntactic degree is preserved by atom renaming. -/
@[simp]
theorem degree_map (f : α → β) (φ : IMELLFormula α) : (φ.map f).degree = φ.degree := by
  induction φ <;> simp [*]

/-- The `isBang` predicate is preserved by atom renaming. -/
@[simp]
theorem isBang_map (f : α → β) (φ : IMELLFormula α) : (φ.map f).isBang = φ.isBang := by
  cases φ <;> simp

/-- Image of `atomsFinset` under atom renaming. -/
@[simp]
theorem atomsFinset_map [DecidableEq α] [DecidableEq β] (f : α → β) (φ : IMELLFormula α) :
    (φ.map f).atomsFinset = φ.atomsFinset.image f := by
  induction φ <;> simp [Finset.image_union, *]

end

end IMELLFormula

/-! ### Sequent calculus for IMELL -/

/-- Gentzen sequent calculus derivation trees `IMELLDeriv Γ φ` for unit-free $\mathrm{IMELL}$,
where `Γ : Multiset (IMELLFormula α)` is the antecedent multiset and `φ : IMELLFormula α` is the
succedent formula. -/
inductive IMELLDeriv {α : Type u} : Multiset (IMELLFormula α) → IMELLFormula α → Type u
  /-- Identity / axiom rule: `\phi \vdash \phi`. -/
  | ax (φ : IMELLFormula α) : IMELLDeriv {φ} φ
  /-- Cut rule: from `\Gamma \vdash \phi` and `\Delta, \phi \vdash \psi` infer
  `\Gamma, \Delta \vdash \psi`. -/
  | cut {Γ Δ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α} :
      IMELLDeriv Γ φ → IMELLDeriv (Δ + {φ}) ψ → IMELLDeriv (Γ + Δ) ψ
  /-- Right tensor rule: from `\Gamma \vdash \phi` and `\Delta \vdash \psi` infer
  `\Gamma, \Delta \vdash \phi \otimes \psi`. -/
  | tensorR {Γ Δ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α} :
      IMELLDeriv Γ φ → IMELLDeriv Δ ψ → IMELLDeriv (Γ + Δ) (φ.tensor ψ)
  /-- Left tensor rule: from `\Gamma, \phi, \psi \vdash \chi` infer
  `\Gamma, \phi \otimes \psi \vdash \chi`. -/
  | tensorL {Γ : Multiset (IMELLFormula α)} {φ ψ χ : IMELLFormula α} :
      IMELLDeriv (Γ + {φ, ψ}) χ → IMELLDeriv (Γ + {φ.tensor ψ}) χ
  /-- Right linear implication rule: from `\Gamma, \phi \vdash \psi` infer
  `\Gamma \vdash \phi \multimap \psi`. -/
  | lolliR {Γ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α} :
      IMELLDeriv (Γ + {φ}) ψ → IMELLDeriv Γ (φ.lolli ψ)
  /-- Left linear implication rule: from `\Gamma \vdash \phi` and `\Delta, \psi \vdash \chi`
  infer `\Gamma, \Delta, \phi \multimap \psi \vdash \chi`. -/
  | lolliL {Γ Δ : Multiset (IMELLFormula α)} {φ ψ χ : IMELLFormula α} :
      IMELLDeriv Γ φ → IMELLDeriv (Δ + {ψ}) χ → IMELLDeriv (Γ + Δ + {φ.lolli ψ}) χ
  /-- Left exponential rule (dereliction): from `\Gamma, \phi \vdash \psi` infer
  `\Gamma, !\phi \vdash \psi`. -/
  | bangL {Γ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α} :
      IMELLDeriv (Γ + {φ}) ψ → IMELLDeriv (Γ + {φ.bang}) ψ
  /-- Right exponential rule (promotion): from `!\Gamma \vdash \phi` infer `!\Gamma \vdash !\phi`.
  -/
  | bangR {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α} :
      IMELLDeriv (Γ.map .bang) φ → IMELLDeriv (Γ.map .bang) φ.bang
  /-- Exponential weakening: from `\Gamma \vdash \psi` infer `\Gamma, !\phi \vdash \psi`. -/
  | weak {Γ : Multiset (IMELLFormula α)} (φ : IMELLFormula α) {ψ : IMELLFormula α} :
      IMELLDeriv Γ ψ → IMELLDeriv (Γ + {φ.bang}) ψ
  /-- Exponential contraction: from `\Gamma, !\phi, !\phi \vdash \psi` infer
  `\Gamma, !\phi \vdash \psi`. -/
  | contr {Γ : Multiset (IMELLFormula α)} (φ : IMELLFormula α) {ψ : IMELLFormula α} :
      IMELLDeriv (Γ + {φ.bang, φ.bang}) ψ → IMELLDeriv (Γ + {φ.bang}) ψ

/-- Provability of a sequent `\Gamma \vdash \phi` in $\mathrm{IMELL}$: existence of a derivation
`IMELLDeriv Γ φ`. -/
def IMELLProves {α : Type u} (Γ : Multiset (IMELLFormula α)) (φ : IMELLFormula α) : Prop :=
  Nonempty (IMELLDeriv Γ φ)

/-- Definitional unfolding of `IMELLProves`. -/
theorem imellProves_def {α : Type u} (Γ : Multiset (IMELLFormula α)) (φ : IMELLFormula α) :
    IMELLProves Γ φ ↔ Nonempty (IMELLDeriv Γ φ) := by
  exact Iff.rfl

/-- Characterization of `IMELLProves` as nonemptiness of `IMELLDeriv`. -/
theorem imellProves_iff {α : Type u} {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α} :
    IMELLProves Γ φ ↔ Nonempty (IMELLDeriv Γ φ) := by
  exact Iff.rfl

namespace IMELLProves

section

variable {α : Type u}

/-- Identity rule in `IMELLProves`. -/
theorem ax (φ : IMELLFormula α) : IMELLProves {φ} φ :=
  ⟨IMELLDeriv.ax φ⟩

/-- Cut rule in `IMELLProves`. -/
theorem cut {Γ Δ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α}
    (h₁ : IMELLProves Γ φ) (h₂ : IMELLProves (Δ + {φ}) ψ) : IMELLProves (Γ + Δ) ψ :=
  ⟨IMELLDeriv.cut h₁.some h₂.some⟩

/-- Right tensor rule in `IMELLProves`. -/
theorem tensorR {Γ Δ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α}
    (h₁ : IMELLProves Γ φ) (h₂ : IMELLProves Δ ψ) : IMELLProves (Γ + Δ) (φ.tensor ψ) :=
  ⟨IMELLDeriv.tensorR h₁.some h₂.some⟩

/-- Left tensor rule in `IMELLProves`. -/
theorem tensorL {Γ : Multiset (IMELLFormula α)} {φ ψ χ : IMELLFormula α}
    (h : IMELLProves (Γ + {φ, ψ}) χ) : IMELLProves (Γ + {φ.tensor ψ}) χ :=
  h.map IMELLDeriv.tensorL

/-- Right linear implication rule in `IMELLProves`. -/
theorem lolliR {Γ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α}
    (h : IMELLProves (Γ + {φ}) ψ) : IMELLProves Γ (φ.lolli ψ) :=
  h.map IMELLDeriv.lolliR

/-- Left linear implication rule in `IMELLProves`. -/
theorem lolliL {Γ Δ : Multiset (IMELLFormula α)} {φ ψ χ : IMELLFormula α}
    (h₁ : IMELLProves Γ φ) (h₂ : IMELLProves (Δ + {ψ}) χ) :
    IMELLProves (Γ + Δ + {φ.lolli ψ}) χ :=
  ⟨IMELLDeriv.lolliL h₁.some h₂.some⟩

/-- Left exponential rule (dereliction) in `IMELLProves`. -/
theorem bangL {Γ : Multiset (IMELLFormula α)} {φ ψ : IMELLFormula α}
    (h : IMELLProves (Γ + {φ}) ψ) : IMELLProves (Γ + {φ.bang}) ψ :=
  h.map IMELLDeriv.bangL

/-- Right exponential rule (promotion) in `IMELLProves`. -/
theorem bangR {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α}
    (h : IMELLProves (Γ.map .bang) φ) : IMELLProves (Γ.map .bang) φ.bang :=
  h.map IMELLDeriv.bangR

/-- Exponential weakening in `IMELLProves`. -/
theorem weak {Γ : Multiset (IMELLFormula α)} (φ : IMELLFormula α) {ψ : IMELLFormula α}
    (h : IMELLProves Γ ψ) : IMELLProves (Γ + {φ.bang}) ψ :=
  h.map (IMELLDeriv.weak φ)

/-- Exponential contraction in `IMELLProves`. -/
theorem contr {Γ : Multiset (IMELLFormula α)} (φ : IMELLFormula α) {ψ : IMELLFormula α}
    (h : IMELLProves (Γ + {φ.bang, φ.bang}) ψ) : IMELLProves (Γ + {φ.bang}) ψ :=
  h.map (IMELLDeriv.contr φ)

end

end IMELLProves

/-! ### Structural transport, renaming, canonical derivations, and soundness -/

namespace IMELLDeriv

section

variable {α : Type u}

/-- Transport an `IMELLDeriv` across an equality of antecedent multisets. -/
@[expose]
def castContext {Γ₁ Γ₂ : Multiset (IMELLFormula α)} {ψ : IMELLFormula α}
    (h : Γ₁ = Γ₂) (d : IMELLDeriv Γ₁ ψ) : IMELLDeriv Γ₂ ψ :=
  h ▸ d

/-- Definitional expansion of `IMELLDeriv.castContext`. -/
theorem castContext_def {Γ₁ Γ₂ : Multiset (IMELLFormula α)} {ψ : IMELLFormula α}
    (h : Γ₁ = Γ₂) (d : IMELLDeriv Γ₁ ψ) : castContext h d = h ▸ d := by
  rfl

/-- `castContext` along a self-equality is the identity. -/
@[simp]
theorem castContext_refl {Γ : Multiset (IMELLFormula α)} {ψ : IMELLFormula α}
    (h : Γ = Γ) (d : IMELLDeriv Γ ψ) : castContext h d = d := by
  rfl

/-- Transport an `IMELLDeriv` across an equality of succedent formulas. -/
@[expose]
def castSuccedent {Γ : Multiset (IMELLFormula α)} {φ₁ φ₂ : IMELLFormula α}
    (h : φ₁ = φ₂) (d : IMELLDeriv Γ φ₁) : IMELLDeriv Γ φ₂ :=
  h ▸ d

/-- Definitional expansion of `IMELLDeriv.castSuccedent`. -/
theorem castSuccedent_def {Γ : Multiset (IMELLFormula α)} {φ₁ φ₂ : IMELLFormula α}
    (h : φ₁ = φ₂) (d : IMELLDeriv Γ φ₁) : castSuccedent h d = h ▸ d := by
  rfl

/-- `castSuccedent` along a self-equality is the identity. -/
@[simp]
theorem castSuccedent_refl {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α}
    (h : φ = φ) (d : IMELLDeriv Γ φ) : castSuccedent h d = d := by
  rfl

/-- Functorial transport of an `IMELLDeriv` along an atom map `f : α → β`. -/
def map {β : Type v} (f : α → β) :
    {Γ : Multiset (IMELLFormula α)} → {φ : IMELLFormula α} →
      IMELLDeriv Γ φ → IMELLDeriv (Γ.map (IMELLFormula.map f)) (φ.map f)
  | _, _, .ax φ =>
    castContext (Multiset.map_singleton _ φ).symm (ax (φ.map f))
  | _, _, .cut (Γ := Γ) (Δ := Δ) (φ := φ) d₁ d₂ =>
    have h₁ : (Δ + {φ}).map (IMELLFormula.map f) =
        Δ.map (IMELLFormula.map f) + {φ.map f} := by
      rw [Multiset.map_add, Multiset.map_singleton]
    have h₂ : Γ.map (IMELLFormula.map f) + Δ.map (IMELLFormula.map f) =
        (Γ + Δ).map (IMELLFormula.map f) :=
      (Multiset.map_add _ _ _).symm
    castContext h₂ (cut (d₁.map f) (castContext h₁ (d₂.map f)))
  | _, _, .tensorR d₁ d₂ =>
    castContext (Multiset.map_add _ _ _).symm (tensorR (d₁.map f) (d₂.map f))
  | _, _, .tensorL (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    have h₁ : (Γ + {φ, ψ}).map (IMELLFormula.map f) =
        Γ.map (IMELLFormula.map f) + {φ.map f, ψ.map f} := by
      rw [Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.insert_eq_cons]
    have h₂ : Γ.map (IMELLFormula.map f) + {(φ.tensor ψ).map f} =
        (Γ + {φ.tensor ψ}).map (IMELLFormula.map f) := by
      rw [Multiset.map_add, Multiset.map_singleton]
    castContext h₂ (tensorL (castContext h₁ (d.map f)))
  | _, _, .lolliR (Γ := Γ) (φ := φ) d =>
    have h : (Γ + {φ}).map (IMELLFormula.map f) = Γ.map (IMELLFormula.map f) + {φ.map f} := by
      rw [Multiset.map_add, Multiset.map_singleton]
    lolliR (castContext h (d.map f))
  | _, _, .lolliL (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) d₁ d₂ =>
    have h₁ : (Δ + {ψ}).map (IMELLFormula.map f) =
        Δ.map (IMELLFormula.map f) + {ψ.map f} := by
      rw [Multiset.map_add, Multiset.map_singleton]
    have h₂ : Γ.map (IMELLFormula.map f) + Δ.map (IMELLFormula.map f) +
          {(φ.lolli ψ).map f} =
        (Γ + Δ + {φ.lolli ψ}).map (IMELLFormula.map f) := by
      rw [Multiset.map_add, Multiset.map_add, Multiset.map_singleton]
    castContext h₂ (lolliL (d₁.map f) (castContext h₁ (d₂.map f)))
  | _, _, .bangL (Γ := Γ) (φ := φ) d =>
    have h₁ : (Γ + {φ}).map (IMELLFormula.map f) =
        Γ.map (IMELLFormula.map f) + {φ.map f} := by
      rw [Multiset.map_add, Multiset.map_singleton]
    have h₂ : Γ.map (IMELLFormula.map f) + {φ.bang.map f} =
        (Γ + {φ.bang}).map (IMELLFormula.map f) := by
      rw [Multiset.map_add, Multiset.map_singleton]
    castContext h₂ (bangL (castContext h₁ (d.map f)))
  | _, _, .bangR (Γ := Γ) d =>
    have h : (Γ.map IMELLFormula.bang).map (IMELLFormula.map f) =
        (Γ.map (IMELLFormula.map f)).map IMELLFormula.bang := by
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun χ _ ↦ ?_
      exact IMELLFormula.map_bang f χ
    castContext h.symm (bangR (castContext h (d.map f)))
  | _, _, .weak (Γ := Γ) φ d =>
    have h : Γ.map (IMELLFormula.map f) + {φ.bang.map f} =
        (Γ + {φ.bang}).map (IMELLFormula.map f) := by
      rw [Multiset.map_add, Multiset.map_singleton]
    castContext h (weak (φ.map f) (d.map f))
  | _, _, .contr (Γ := Γ) φ d =>
    have h₁ : (Γ + {φ.bang, φ.bang}).map (IMELLFormula.map f) =
        Γ.map (IMELLFormula.map f) + {(φ.map f).bang, (φ.map f).bang} := by
      rw [Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.insert_eq_cons, IMELLFormula.map_bang]
    have h₂ : Γ.map (IMELLFormula.map f) + {(φ.map f).bang} =
        (Γ + {φ.bang}).map (IMELLFormula.map f) := by
      rw [Multiset.map_add, Multiset.map_singleton, IMELLFormula.map_bang]
    castContext h₂ (contr (φ.map f) (castContext h₁ (d.map f)))

/-- Action of `IMELLDeriv.map` on identity axioms. -/
@[simp]
theorem map_ax {β : Type v} (f : α → β) (φ : IMELLFormula α) :
    (ax φ).map f = castContext (Multiset.map_singleton _ φ).symm (ax (φ.map f)) := by
  rfl

/-- Action of `IMELLDeriv.map` on cut derivations. -/
@[simp]
theorem map_cut {β : Type v} (f : α → β) {Γ Δ : Multiset (IMELLFormula α)}
    {φ ψ : IMELLFormula α} (d₁ : IMELLDeriv Γ φ) (d₂ : IMELLDeriv (Δ + {φ}) ψ) :
    (cut d₁ d₂).map f =
      castContext (Multiset.map_add _ Γ Δ).symm
        (cut (d₁.map f)
          (castContext
            (by rw [Multiset.map_add, Multiset.map_singleton] :
              (Δ + {φ}).map (IMELLFormula.map f) =
                Δ.map (IMELLFormula.map f) + {φ.map f})
            (d₂.map f))) := by
  rfl

/-- Action of `IMELLDeriv.map` on right tensor derivations. -/
@[simp]
theorem map_tensorR {β : Type v} (f : α → β) {Γ Δ : Multiset (IMELLFormula α)}
    {φ ψ : IMELLFormula α} (d₁ : IMELLDeriv Γ φ) (d₂ : IMELLDeriv Δ ψ) :
    (tensorR d₁ d₂).map f =
      castSuccedent (IMELLFormula.map_tensor f φ ψ).symm
        (castContext (Multiset.map_add _ Γ Δ).symm (tensorR (d₁.map f) (d₂.map f))) := by
  rfl

/-- Action of `IMELLDeriv.map` on left tensor derivations. -/
@[simp]
theorem map_tensorL {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)}
    {φ ψ χ : IMELLFormula α} (d : IMELLDeriv (Γ + {φ, ψ}) χ) :
    (tensorL d).map f =
      castContext
        (by rw [Multiset.map_add, Multiset.map_singleton, IMELLFormula.map_tensor] :
          Γ.map (IMELLFormula.map f) + {(φ.map f).tensor (ψ.map f)} =
            (Γ + {φ.tensor ψ}).map (IMELLFormula.map f))
        (tensorL
          (castContext
            (by rw [Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons,
              Multiset.map_singleton, Multiset.insert_eq_cons] :
              (Γ + {φ, ψ}).map (IMELLFormula.map f) =
                Γ.map (IMELLFormula.map f) + {φ.map f, ψ.map f})
            (d.map f))) := by
  rfl

/-- Action of `IMELLDeriv.map` on right linear implication derivations. -/
@[simp]
theorem map_lolliR {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)}
    {φ ψ : IMELLFormula α} (d : IMELLDeriv (Γ + {φ}) ψ) :
    (lolliR d).map f =
      castSuccedent (IMELLFormula.map_lolli f φ ψ).symm
        (lolliR
          (castContext
            (by rw [Multiset.map_add, Multiset.map_singleton] :
              (Γ + {φ}).map (IMELLFormula.map f) = Γ.map (IMELLFormula.map f) + {φ.map f})
            (d.map f))) := by
  rfl

/-- Action of `IMELLDeriv.map` on left linear implication derivations. -/
@[simp]
theorem map_lolliL {β : Type v} (f : α → β) {Γ Δ : Multiset (IMELLFormula α)}
    {φ ψ χ : IMELLFormula α} (d₁ : IMELLDeriv Γ φ) (d₂ : IMELLDeriv (Δ + {ψ}) χ) :
    (lolliL d₁ d₂).map f =
      castContext
        (by
          rw [Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
            IMELLFormula.map_lolli] :
          Γ.map (IMELLFormula.map f) + Δ.map (IMELLFormula.map f) +
              {(φ.map f).lolli (ψ.map f)} =
            (Γ + Δ + {φ.lolli ψ}).map (IMELLFormula.map f))
        (lolliL (d₁.map f)
          (castContext
            (by rw [Multiset.map_add, Multiset.map_singleton] :
              (Δ + {ψ}).map (IMELLFormula.map f) =
                Δ.map (IMELLFormula.map f) + {ψ.map f})
            (d₂.map f))) := by
  rfl

/-- Action of `IMELLDeriv.map` on left exponential dereliction derivations. -/
@[simp]
theorem map_bangL {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)}
    {φ ψ : IMELLFormula α} (d : IMELLDeriv (Γ + {φ}) ψ) :
    (bangL d).map f =
      castContext
        (by rw [Multiset.map_add, Multiset.map_singleton, IMELLFormula.map_bang] :
          Γ.map (IMELLFormula.map f) + {(φ.map f).bang} =
            (Γ + {φ.bang}).map (IMELLFormula.map f))
        (bangL
          (castContext
            (by rw [Multiset.map_add, Multiset.map_singleton] :
              (Γ + {φ}).map (IMELLFormula.map f) =
                Γ.map (IMELLFormula.map f) + {φ.map f})
            (d.map f))) := by
  rfl

/-- Action of `IMELLDeriv.map` on right exponential promotion derivations. -/
@[simp]
theorem map_bangR {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)}
    {φ : IMELLFormula α} (d : IMELLDeriv (Γ.map .bang) φ) :
    (bangR d).map f =
      castSuccedent (IMELLFormula.map_bang f φ).symm
        (castContext
          (by
            rw [Multiset.map_map, Multiset.map_map]
            exact Multiset.map_congr rfl fun χ _ ↦ IMELLFormula.map_bang f χ :
            (Γ.map IMELLFormula.bang).map (IMELLFormula.map f) =
              (Γ.map (IMELLFormula.map f)).map IMELLFormula.bang).symm
          (bangR
            (castContext
              (by
                rw [Multiset.map_map, Multiset.map_map]
                exact Multiset.map_congr rfl fun χ _ ↦ IMELLFormula.map_bang f χ :
                (Γ.map IMELLFormula.bang).map (IMELLFormula.map f) =
                  (Γ.map (IMELLFormula.map f)).map IMELLFormula.bang)
              (d.map f)))) := by
  rfl

/-- Action of `IMELLDeriv.map` on exponential weakening derivations. -/
@[simp]
theorem map_weak {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)}
    (φ : IMELLFormula α) {ψ : IMELLFormula α} (d : IMELLDeriv Γ ψ) :
    (weak φ d).map f =
      castContext
        (by rw [Multiset.map_add, Multiset.map_singleton, IMELLFormula.map_bang] :
          Γ.map (IMELLFormula.map f) + {(φ.map f).bang} =
            (Γ + {φ.bang}).map (IMELLFormula.map f))
        (weak (φ.map f) (d.map f)) := by
  rfl

/-- Action of `IMELLDeriv.map` on exponential contraction derivations. -/
@[simp]
theorem map_contr {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)}
    (φ : IMELLFormula α) {ψ : IMELLFormula α} (d : IMELLDeriv (Γ + {φ.bang, φ.bang}) ψ) :
    (contr φ d).map f =
      castContext
        (by rw [Multiset.map_add, Multiset.map_singleton, IMELLFormula.map_bang] :
          Γ.map (IMELLFormula.map f) + {(φ.map f).bang} =
            (Γ + {φ.bang}).map (IMELLFormula.map f))
        (contr (φ.map f)
          (castContext
            (by
              rw [Multiset.map_add, Multiset.insert_eq_cons, Multiset.map_cons,
                Multiset.map_singleton, Multiset.insert_eq_cons, IMELLFormula.map_bang] :
              (Γ + {φ.bang, φ.bang}).map (IMELLFormula.map f) =
                Γ.map (IMELLFormula.map f) + {(φ.map f).bang, (φ.map f).bang})
            (d.map f))) := by
  rfl

/-- Iterated exponential weakening: from `\Gamma \vdash \psi` and any multiset `\Delta`, derive
`\Gamma, !\Delta \vdash \psi`. -/
@[expose]
noncomputable def weakMultiset {Γ : Multiset (IMELLFormula α)} (Δ : Multiset (IMELLFormula α))
    {ψ : IMELLFormula α} (d : IMELLDeriv Γ ψ) :
    IMELLDeriv (Γ + Δ.map .bang) ψ :=
  castContext (by rw [Multiset.coe_toList]) <|
    List.rec (motive := fun l ↦ IMELLDeriv (Γ + (l : Multiset (IMELLFormula α)).map .bang) ψ)
      (castContext (by simp) d)
      (fun φ l ih ↦
        have h : Γ + (l : Multiset (IMELLFormula α)).map .bang + {φ.bang} =
            Γ + ((φ :: l : List (IMELLFormula α)) : Multiset (IMELLFormula α)).map .bang := by
          rw [← Multiset.cons_coe, Multiset.map_cons, ← Multiset.singleton_add, add_assoc]
          exact congrArg (Γ + ·) (add_comm _ _)
        castContext h (weak φ ih))
      Δ.toList

/-- Definitional expansion of `IMELLDeriv.weakMultiset`. -/
theorem weakMultiset_def {Γ : Multiset (IMELLFormula α)} (Δ : Multiset (IMELLFormula α))
    {ψ : IMELLFormula α} (d : IMELLDeriv Γ ψ) :
    weakMultiset Δ d =
      castContext (by rw [Multiset.coe_toList])
        (List.rec
          (motive := fun l ↦ IMELLDeriv (Γ + (l : Multiset (IMELLFormula α)).map .bang) ψ)
          (castContext (by simp) d)
          (fun φ l ih ↦
            have h : Γ + (l : Multiset (IMELLFormula α)).map .bang + {φ.bang} =
                Γ + ((φ :: l : List (IMELLFormula α)) : Multiset (IMELLFormula α)).map
                  .bang := by
              rw [← Multiset.cons_coe, Multiset.map_cons, ← Multiset.singleton_add, add_assoc]
              exact congrArg (Γ + ·) (add_comm _ _)
            castContext h (weak φ ih))
          Δ.toList) := by
  rfl

/-- Iterated exponential weakening by the empty multiset reduces to `castContext`. -/
@[simp]
theorem weakMultiset_zero {Γ : Multiset (IMELLFormula α)} {ψ : IMELLFormula α}
    (d : IMELLDeriv Γ ψ) :
    weakMultiset (0 : Multiset (IMELLFormula α)) d = castContext (by simp) d := by
  have aux : ∀ (l : List (IMELLFormula α))
      (h : Γ + (l : Multiset (IMELLFormula α)).map .bang =
        Γ + (0 : Multiset (IMELLFormula α)).map .bang),
      l = [] →
        castContext h
          (List.rec
            (motive := fun l ↦ IMELLDeriv (Γ + (l : Multiset (IMELLFormula α)).map .bang) ψ)
            (castContext (by simp) d)
            (fun φ l ih ↦
              have hstep : Γ + (l : Multiset (IMELLFormula α)).map .bang + {φ.bang} =
                  Γ + ((φ :: l : List (IMELLFormula α)) : Multiset (IMELLFormula α)).map
                    .bang := by
                rw [← Multiset.cons_coe, Multiset.map_cons, ← Multiset.singleton_add, add_assoc]
                exact congrArg (Γ + ·) (add_comm _ _)
              castContext hstep (weak φ ih))
            l) = castContext (by simp) d := by
    rintro l h rfl
    rfl
  exact aux _ _ (by simp)

/-- Iterated exponential weakening by a singleton multiset reduces to `IMELLDeriv.weak`. -/
@[simp]
theorem weakMultiset_singleton {Γ : Multiset (IMELLFormula α)} (φ : IMELLFormula α)
    {ψ : IMELLFormula α} (d : IMELLDeriv Γ ψ) :
    weakMultiset ({φ} : Multiset (IMELLFormula α)) d =
      castContext (by simp) (weak φ d) := by
  have aux : ∀ (l : List (IMELLFormula α))
      (h : Γ + (l : Multiset (IMELLFormula α)).map .bang =
        Γ + ({φ} : Multiset (IMELLFormula α)).map .bang),
      l = [φ] →
        castContext h
          (List.rec
            (motive := fun l ↦ IMELLDeriv (Γ + (l : Multiset (IMELLFormula α)).map .bang) ψ)
            (castContext (by simp) d)
            (fun φ' l ih ↦
              have hstep : Γ + (l : Multiset (IMELLFormula α)).map .bang + {φ'.bang} =
                  Γ + ((φ' :: l : List (IMELLFormula α)) : Multiset (IMELLFormula α)).map
                    .bang := by
                rw [← Multiset.cons_coe, Multiset.map_cons, ← Multiset.singleton_add, add_assoc]
                exact congrArg (Γ + ·) (add_comm _ _)
              castContext hstep (weak φ' ih))
            l) = castContext (by simp) (weak φ d) := by
    rintro l h rfl
    have hnil : ∀ (Γ' : Multiset (IMELLFormula α)) (h0 : Γ = Γ')
        (h1 : Γ' + {φ.bang} = Γ + ({φ} : Multiset (IMELLFormula α)).map .bang),
        castContext h1 (weak φ (castContext h0 d)) = castContext (by simp) (weak φ d) := by
      rintro _ rfl h1
      rfl
    exact hnil _ _ _
  exact aux _ _ (by simp)

/-- Commutativity of multiplicative conjunction: `\phi \otimes \psi \vdash \psi \otimes \phi`. -/
@[expose]
def tensorComm (φ ψ : IMELLFormula α) : IMELLDeriv {φ.tensor ψ} (ψ.tensor φ) :=
  have h₁ : ({ψ} + {φ} : Multiset (IMELLFormula α)) = 0 + {φ, ψ} := by
    rw [zero_add, Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm]
  have h₂ : (0 + {φ.tensor ψ} : Multiset (IMELLFormula α)) = {φ.tensor ψ} := zero_add _
  castContext h₂ (tensorL (castContext h₁ (tensorR (ax ψ) (ax φ))))

/-- Definitional expansion of `IMELLDeriv.tensorComm`. -/
theorem tensorComm_def (φ ψ : IMELLFormula α) :
    tensorComm φ ψ =
      castContext (zero_add {φ.tensor ψ})
        (tensorL (castContext
          (by rw [zero_add, Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm] :
            ({ψ} + {φ} : Multiset (IMELLFormula α)) = 0 + {φ, ψ})
          (tensorR (ax ψ) (ax φ)))) := by
  rfl

/-- Exponential digging (comultiplication): `!\phi \vdash !!\phi`. -/
@[expose]
def digging (φ : IMELLFormula α) : IMELLDeriv {φ.bang} φ.bang.bang :=
  have h : ({φ} : Multiset (IMELLFormula α)).map IMELLFormula.bang = {φ.bang} :=
    Multiset.map_singleton IMELLFormula.bang φ
  castContext h (bangR (castContext h.symm (ax φ.bang)))

/-- Definitional expansion of `IMELLDeriv.digging`. -/
theorem digging_def (φ : IMELLFormula α) :
    digging φ =
      castContext (Multiset.map_singleton IMELLFormula.bang φ)
        (bangR (castContext (Multiset.map_singleton IMELLFormula.bang φ).symm
          (ax φ.bang))) := by
  rfl

/-- Exponential dereliction on the identity axiom: `!\phi \vdash \phi`. -/
@[expose]
def derelictionId (φ : IMELLFormula α) : IMELLDeriv {φ.bang} φ :=
  castContext (zero_add {φ.bang}) (bangL (castContext (zero_add {φ}).symm (ax φ)))

/-- Definitional expansion of `IMELLDeriv.derelictionId`. -/
theorem derelictionId_def (φ : IMELLFormula α) :
    derelictionId φ =
      castContext (zero_add {φ.bang}) (bangL (castContext (zero_add {φ}).symm (ax φ))) := by
  rfl

/-- Exponential applicative distribution (cojoin / K-combinator):
`!(\phi \multimap \psi), !\phi \vdash !\psi`. -/
@[expose]
def bangCojoin (φ ψ : IMELLFormula α) : IMELLDeriv {(φ.lolli ψ).bang, φ.bang} ψ.bang :=
  have d₁ : IMELLDeriv ({φ.bang} + 0 + {φ.lolli ψ}) ψ :=
    lolliL (derelictionId φ) (castContext (zero_add {ψ}).symm (ax ψ))
  have h₁ : ({φ.bang} + 0 + {φ.lolli ψ} : Multiset (IMELLFormula α)) =
      {φ.bang} + {φ.lolli ψ} := by
    rw [add_zero]
  have d₂ : IMELLDeriv ({φ.bang} + {(φ.lolli ψ).bang}) ψ :=
    bangL (castContext h₁ d₁)
  have h₂ : ({φ.bang} + {(φ.lolli ψ).bang} : Multiset (IMELLFormula α)) =
      ({φ.lolli ψ, φ} : Multiset (IMELLFormula α)).map .bang := by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      ← Multiset.singleton_add, add_comm]
  have h₃ : ({φ.lolli ψ, φ} : Multiset (IMELLFormula α)).map .bang =
      {(φ.lolli ψ).bang, φ.bang} := by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.insert_eq_cons]
  castContext h₃ (bangR (castContext h₂ d₂))

/-- Definitional expansion of `IMELLDeriv.bangCojoin`. -/
theorem bangCojoin_def (φ ψ : IMELLFormula α) :
    bangCojoin φ ψ =
      castContext
        (by
          rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.insert_eq_cons] :
          ({φ.lolli ψ, φ} : Multiset (IMELLFormula α)).map .bang =
            {(φ.lolli ψ).bang, φ.bang})
        (bangR (castContext
          (by
            rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
              ← Multiset.singleton_add, add_comm] :
            ({φ.bang} + {(φ.lolli ψ).bang} : Multiset (IMELLFormula α)) =
              ({φ.lolli ψ, φ} : Multiset (IMELLFormula α)).map .bang)
          (bangL (castContext (congrArg (· + {φ.lolli ψ}) (add_zero {φ.bang}))
            (lolliL (derelictionId φ) (castContext (zero_add {ψ}).symm (ax ψ))))))) := by
  rfl

/-- Unit simulation via the banged identity implication: `\vdash !(\phi \multimap \phi)`. -/
@[expose]
def unitSim (φ : IMELLFormula α) : IMELLDeriv 0 ((φ.lolli φ).bang) :=
  have d₁ : IMELLDeriv (0 : Multiset (IMELLFormula α)) (φ.lolli φ) :=
    lolliR (castContext (zero_add {φ}).symm (ax φ))
  have h : ((0 : Multiset (IMELLFormula α)).map IMELLFormula.bang) = 0 :=
    Multiset.map_zero IMELLFormula.bang
  castContext h (bangR (castContext h.symm d₁))

/-- Definitional expansion of `IMELLDeriv.unitSim`. -/
theorem unitSim_def (φ : IMELLFormula α) :
    unitSim φ =
      castContext (Multiset.map_zero IMELLFormula.bang)
        (bangR (castContext (Multiset.map_zero IMELLFormula.bang).symm
          (lolliR (castContext (zero_add {φ}).symm (ax φ))))) := by
  rfl

/-- Soundness of `IMELLDeriv` under the classical propositional valuation `IMELLFormula.evalProp`.
-/
theorem evalProp {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α}
    (d : IMELLDeriv Γ φ) (v : α → Prop) (hΓ : ∀ ψ ∈ Γ, ψ.evalProp v) :
    φ.evalProp v := by
  induction d with
  | ax φ =>
    exact hΓ φ (Multiset.mem_singleton_self φ)
  | cut _ _ ih₁ ih₂ =>
    have h₁ := ih₁ fun χ hχ ↦ hΓ χ (Multiset.mem_add.mpr (Or.inl hχ))
    refine ih₂ fun χ hχ ↦ ?_
    rcases Multiset.mem_add.mp hχ with hΔ | hφ
    · exact hΓ χ (Multiset.mem_add.mpr (Or.inr hΔ))
    · rw [Multiset.mem_singleton.mp hφ]
      exact h₁
  | tensorR _ _ ih₁ ih₂ =>
    exact ⟨ih₁ fun χ hχ ↦ hΓ χ (Multiset.mem_add.mpr (Or.inl hχ)),
      ih₂ fun χ hχ ↦ hΓ χ (Multiset.mem_add.mpr (Or.inr hχ))⟩
  | tensorL _ ih =>
    have hten := hΓ _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    rw [IMELLFormula.evalProp_tensor] at hten
    refine ih fun χ hχ ↦ ?_
    rcases Multiset.mem_add.mp hχ with hΓ' | hpair
    · exact hΓ χ (Multiset.mem_add.mpr (Or.inl hΓ'))
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons] at hpair
      rcases hpair with rfl | hψ
      · exact hten.1
      · rw [Multiset.mem_singleton.mp hψ]
        exact hten.2
  | lolliR _ ih =>
    intro hφ
    refine ih fun χ hχ ↦ ?_
    rcases Multiset.mem_add.mp hχ with hΓ' | hmem
    · exact hΓ χ hΓ'
    · rw [Multiset.mem_singleton.mp hmem]
      exact hφ
  | lolliL _ _ ih₁ ih₂ =>
    have h₁ := ih₁ fun χ hχ ↦
      hΓ χ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hχ))))
    have hlol := hΓ _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    rw [IMELLFormula.evalProp_lolli] at hlol
    refine ih₂ fun χ hχ ↦ ?_
    rcases Multiset.mem_add.mp hχ with hΔ | hψ
    · exact hΓ χ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hΔ))))
    · rw [Multiset.mem_singleton.mp hψ]
      exact hlol h₁
  | bangL _ ih =>
    have hbang := hΓ _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    rw [IMELLFormula.evalProp_bang] at hbang
    refine ih fun χ hχ ↦ ?_
    rcases Multiset.mem_add.mp hχ with hΓ' | hφ
    · exact hΓ χ (Multiset.mem_add.mpr (Or.inl hΓ'))
    · rw [Multiset.mem_singleton.mp hφ]
      exact hbang
  | bangR _ ih =>
    exact ih hΓ
  | weak _ _ ih =>
    exact ih fun χ hχ ↦ hΓ χ (Multiset.mem_add.mpr (Or.inl hχ))
  | contr _ _ ih =>
    have hbang := hΓ _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    refine ih fun χ hχ ↦ ?_
    rcases Multiset.mem_add.mp hχ with hΓ' | hpair
    · exact hΓ χ (Multiset.mem_add.mpr (Or.inl hΓ'))
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons] at hpair
      rcases hpair with rfl | hmem
      · exact hbang
      · rw [Multiset.mem_singleton.mp hmem]
        exact hbang

end

end IMELLDeriv

namespace IMELLProves

section

variable {α : Type u}

/-- Transport an `IMELLProves` judgment across an equality of antecedent multisets. -/
theorem castContext {Γ₁ Γ₂ : Multiset (IMELLFormula α)} {ψ : IMELLFormula α}
    (h : Γ₁ = Γ₂) (hp : IMELLProves Γ₁ ψ) : IMELLProves Γ₂ ψ :=
  Nonempty.map (IMELLDeriv.castContext h) hp

/-- Functorial transport of `IMELLProves` along an atom map `f : α → β`. -/
theorem map {β : Type v} (f : α → β) {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α}
    (hp : IMELLProves Γ φ) : IMELLProves (Γ.map (IMELLFormula.map f)) (φ.map f) :=
  Nonempty.map (IMELLDeriv.map f) hp

/-- Iterated exponential weakening in `IMELLProves`. -/
theorem weakMultiset {Γ : Multiset (IMELLFormula α)} (Δ : Multiset (IMELLFormula α))
    {ψ : IMELLFormula α} (hp : IMELLProves Γ ψ) : IMELLProves (Γ + Δ.map .bang) ψ :=
  Nonempty.map (IMELLDeriv.weakMultiset Δ) hp

/-- Commutativity of multiplicative conjunction in `IMELLProves`. -/
theorem tensorComm (φ ψ : IMELLFormula α) : IMELLProves {φ.tensor ψ} (ψ.tensor φ) :=
  ⟨IMELLDeriv.tensorComm φ ψ⟩

/-- Exponential digging in `IMELLProves`. -/
theorem digging (φ : IMELLFormula α) : IMELLProves {φ.bang} φ.bang.bang :=
  ⟨IMELLDeriv.digging φ⟩

/-- Exponential dereliction on the identity axiom in `IMELLProves`. -/
theorem derelictionId (φ : IMELLFormula α) : IMELLProves {φ.bang} φ :=
  ⟨IMELLDeriv.derelictionId φ⟩

/-- Exponential applicative distribution in `IMELLProves`. -/
theorem bangCojoin (φ ψ : IMELLFormula α) :
    IMELLProves {(φ.lolli ψ).bang, φ.bang} ψ.bang :=
  ⟨IMELLDeriv.bangCojoin φ ψ⟩

/-- Unit simulation in `IMELLProves`. -/
theorem unitSim (φ : IMELLFormula α) :
    IMELLProves (0 : Multiset (IMELLFormula α)) ((φ.lolli φ).bang) :=
  ⟨IMELLDeriv.unitSim φ⟩

/-- Soundness of `IMELLProves` under `IMELLFormula.evalProp`. -/
theorem evalProp {Γ : Multiset (IMELLFormula α)} {φ : IMELLFormula α}
    (hp : IMELLProves Γ φ) (v : α → Prop) (hΓ : ∀ ψ ∈ Γ, ψ.evalProp v) :
    φ.evalProp v :=
  hp.some.evalProp v hΓ

end

end IMELLProves

/-- Non-provability of atomic formulas from the empty context in $\mathrm{IMELL}$. -/
theorem not_imellProves_empty_atom {α : Type u} (a : α) :
    ¬ IMELLProves (0 : Multiset (IMELLFormula α)) (.atom a) := by
  intro hp
  exact hp.evalProp (fun _ ↦ False) fun _ h ↦ absurd h (Multiset.notMem_zero _)

end LinearLogic
