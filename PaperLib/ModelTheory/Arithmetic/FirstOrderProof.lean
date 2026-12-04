/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.ModelTheory.Syntax.BoundedOperations

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.ModelTheory.Quotients
import Mathlib.Order.Zorn

/-!
# Hilbert-Style First-Order Proof Calculus, Soundness, and Gödel's Completeness Theorem

This module defines a Hilbert-style proof calculus on `L.BoundedFormula Empty k` over any language
`L` under standard Lean axioms, proves equivalence with linear proof sequences, the Deduction
Theorem, derived rules, syntactic compactness, and soundness, and proves Gödel's Completeness
Theorem (`Theory.isSyntacticallyConsistent_iff_isSatisfiable`, `Theory.hilbertProves_iff_models`
in `PaperLib.FirstOrder.Language`) for arbitrary `L : Language.{u, v}` via Henkinization.

## Main declarations

- `PaperLib.FirstOrder.Language.BoundedFormula`: `substBound_id`, `substBound_substBound`,
  `weakenLast`, `substLast`, `impOfFin`, and realization laws.
- `PaperLib.FirstOrder.Language.IsLogicalAxiom`: propositional (`propK`, `propS`, `propDN`),
  quantifier (`allDist`, `allVac`, `allNonempty`, `allInst`), and equality (`eqRefl`, `eqSymm`,
  `eqTrans`, `eqFunc`, `eqRel`) schemas; `onLHom`, `realize`.
- `PaperLib.FirstOrder.Language.Theory`: `HilbertProves`, `HilbertProofStep`, `HilbertProofSeq`,
  `hilbertProves_iff_exists_proofSeq`, `IsSyntacticallyConsistent`, derived rules,
  `hilbertProves_iff_exists_finset_subset`, `HilbertProves.sound`, `HilbertProves.models`,
  `IsSatisfiable.isSyntacticallyConsistent`, `isSyntacticallyConsistent_iff_isSatisfiable`, and
  `hilbertProves_iff_models`.

## References

- K. Gödel, *Die Vollständigkeit der Axiome des logischen Funktionenkalküls* (1930),
  doi:10.1007/bf01696781.
- L. Henkin, *The completeness of the first-order functional calculus* (doi:10.2307/2267044).
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (doi:10.1016/c2009-0-22107-6).
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990 (ISBN 9780444880543).
- D. Hilbert and P. Bernays, *Grundlagen der Mathematik I* (doi:10.1007/978-3-642-86894-8).
-/

public section

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### 1. Bound-Variable Weakening, Last-Variable Substitution, and Iterated Implication -/

namespace BoundedFormula

open PaperLib.FirstOrder.BoundedFormula (substBound realize_substBound)

section SubstHelpers

variable {L : Language} {α : Type*}

private lemma substBound_equal {n m : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) : substBound (.equal t₁ t₂) σ =
    .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_rel {n m l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (σ : Fin n → L.Term (α ⊕ Fin m)) : substBound (.rel R ts) σ =
    .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := rfl

private lemma substBound_imp {n m : ℕ} (φ₁ φ₂ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (φ₁ ⟹ φ₂) σ = substBound φ₁ σ ⟹ substBound φ₂ σ := rfl

private lemma substBound_all {n m : ℕ} (φ : L.BoundedFormula α (n + 1))
    (σ : Fin n → L.Term (α ⊕ Fin m)) : substBound (∀' φ) σ = ∀' (substBound φ
    (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m)))) := rfl

private lemma term_subst_var {β : Type*} (t : L.Term β) : t.subst Term.var = t := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, ih]

private lemma term_subst_subst {β γ δ : Type*} (t : L.Term β) (σ : β → L.Term γ)
    (τ : γ → L.Term δ) : (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, ih]

private lemma term_relabel_eq_subst {β γ : Type*} (t : L.Term β) (g : β → γ) :
    t.relabel g = t.subst (Term.var ∘ g) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.relabel, Term.subst, ih]

private lemma term_relabel_subst {β γ δ : Type*} (t : L.Term β) (g : β → γ)
    (σ : γ → L.Term δ) : (t.relabel g).subst σ = t.subst (σ ∘ g) := by
  rw [term_relabel_eq_subst, term_subst_subst]; rfl

private lemma term_subst_relabel {β γ δ : Type*} (t : L.Term β) (σ : β → L.Term γ)
    (g : γ → δ) : (t.subst σ).relabel g = t.subst (fun x ↦ (σ x).relabel g) := by
  simp only [term_relabel_eq_subst, term_subst_subst]

/-- Substituting the identity bound-variable assignment leaves a bounded formula unchanged. -/
@[simp]
theorem substBound_id {n : ℕ} (φ : L.BoundedFormula α n) :
    substBound φ (fun i : Fin n ↦ Term.var (.inr i)) = φ := by
  have hv : ∀ k, Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦ Term.var (.inr i)) =
      (Term.var : α ⊕ Fin k → L.Term (α ⊕ Fin k)) := fun _ ↦ by ext (_ | _) <;> rfl
  induction φ with
  | falsum => rfl
  | @equal k _ _ => rw [substBound_equal, hv k, term_subst_var, term_subst_var]
  | @rel k _ _ _ => simp only [substBound_rel, hv k, term_subst_var]
  | imp _ _ ih₁ ih₂ => rw [substBound_imp, ih₁, ih₂]
  | @all k _ ih =>
    rw [substBound_all]
    have hsnoc : Fin.snoc (fun i : Fin k ↦ (Term.var (.inr i) : L.Term (α ⊕ Fin k)).relabel
        (Sum.map id Fin.castSucc)) (&(Fin.last k)) = (fun i : Fin (k + 1) ↦ Term.var (.inr i)) := by
      funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
    rw [hsnoc, ih]

/-- Composition law for simultaneous bound-variable substitution
`PaperLib.FirstOrder.BoundedFormula.substBound`. -/
theorem substBound_substBound {n m l : ℕ} (φ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin l)) :
    substBound (substBound φ σ) τ =
      substBound φ (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := by
  have hc : ∀ {k m l} (σ : Fin k → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin l)),
      (fun x : α ⊕ Fin k ↦
        (Sum.elim (Term.var ∘ Sum.inl) σ x).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) =
      Sum.elim (Term.var ∘ Sum.inl)
        (fun i ↦ (σ i).subst (Sum.elim (Term.var ∘ Sum.inl) τ)) := fun _ _ ↦ by ext (_ | _) <;> rfl
  induction φ generalizing m l with
  | falsum => rfl
  | equal _ _ => simp only [substBound_equal, term_subst_subst, hc]
  | rel _ _ => simp only [substBound_rel, term_subst_subst, hc]
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, ih₁, ih₂]
  | @all _ _ ih =>
    simp only [substBound_all, ih]; congr 2; funext i
    refine Fin.lastCases (by simp [Term.subst]) (fun _ ↦ ?_) i
    simp only [Fin.snoc_castSucc, term_relabel_subst, term_subst_relabel]
    congr 1; funext x; cases x with | inl _ => rfl | inr _ => simp [Sum.map]

/-- Weakens `φ : L.BoundedFormula α k` to arity `k + 1` by adjoining an unused last variable. -/
@[expose]
def weakenLast {k : ℕ} (φ : L.BoundedFormula α k) : L.BoundedFormula α (k + 1) :=
  substBound φ (fun i : Fin k ↦ &(Fin.castSucc i))

/-- Definitional equation unfolding `BoundedFormula.weakenLast`. -/
theorem weakenLast_def {k : ℕ} (φ : L.BoundedFormula α k) :
    weakenLast φ = substBound φ (fun i : Fin k ↦ &(Fin.castSucc i)) := rfl

/-- Realization of `BoundedFormula.weakenLast` drops the last bound variable. -/
@[simp, grind =]
theorem realize_weakenLast {M : Type*} [L.Structure M] {k : ℕ} (φ : L.BoundedFormula α k)
    (v : α → M) (xs : Fin (k + 1) → M) :
    (weakenLast φ).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castSucc) := by
  rw [weakenLast_def, realize_substBound]; rfl

@[simp, grind =] theorem weakenLast_falsum {k : ℕ} :
    weakenLast (⊥ : L.BoundedFormula α k) = (⊥ : L.BoundedFormula α (k + 1)) := rfl

@[simp, grind =] theorem weakenLast_imp {k : ℕ} (φ ψ : L.BoundedFormula α k) :
    weakenLast (φ ⟹ ψ) = weakenLast φ ⟹ weakenLast ψ := rfl

@[simp, grind =] theorem weakenLast_not {k : ℕ} (φ : L.BoundedFormula α k) :
    weakenLast (∼φ) = ∼(weakenLast φ) := rfl

/-- Substitutes `t` for the last bound variable (`Fin.last k`) of `φ`. -/
@[expose]
def substLast {k : ℕ} (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    L.BoundedFormula α k :=
  substBound φ (Fin.snoc (fun i : Fin k ↦ &i) t)

/-- Definitional equation unfolding `BoundedFormula.substLast`. -/
theorem substLast_def {k : ℕ} (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    substLast φ t = substBound φ (Fin.snoc (fun i : Fin k ↦ &i) t) := rfl

/-- Realization of `BoundedFormula.substLast` evaluates the last bound variable at `t`. -/
@[simp, grind =]
theorem realize_substLast {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (substLast φ t).Realize v xs ↔ φ.Realize v (Fin.snoc xs (t.realize (Sum.elim v xs))) := by
  rw [substLast_def, realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize v) ?_)
  funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem substLast_falsum {k : ℕ} (t : L.Term (α ⊕ Fin k)) :
    substLast (⊥ : L.BoundedFormula α (k + 1)) t = (⊥ : L.BoundedFormula α k) := rfl

@[simp, grind =] theorem substLast_imp {k : ℕ} (φ ψ : L.BoundedFormula α (k + 1))
    (t : L.Term (α ⊕ Fin k)) : substLast (φ ⟹ ψ) t = substLast φ t ⟹ substLast ψ t := rfl

@[simp, grind =] theorem substLast_not {k : ℕ} (φ : L.BoundedFormula α (k + 1))
    (t : L.Term (α ⊕ Fin k)) : substLast (∼φ) t = ∼(substLast φ t) := rfl

/-- Substituting any term for the fresh last bound variable of `weakenLast φ` recovers `φ`. -/
@[simp, grind =]
theorem substLast_weakenLast {k : ℕ} (φ : L.BoundedFormula α k) (t : L.Term (α ⊕ Fin k)) :
    substLast (weakenLast φ) t = φ := by
  rw [weakenLast_def, substLast_def, substBound_substBound]
  simp [Term.subst]

/-- Right-nested iterated implication `(φs 0 ⟹ φs 1 ⟹ ⋯ ⟹ ψ)` over a finite tuple of
formulas. -/
@[expose]
def impOfFin {k : ℕ} :
    ∀ {n : ℕ}, (Fin n → L.BoundedFormula α k) → L.BoundedFormula α k → L.BoundedFormula α k
  | 0, _, ψ => ψ
  | _ + 1, φs, ψ => φs 0 ⟹ impOfFin (fun i ↦ φs i.succ) ψ

@[simp, grind =] theorem impOfFin_zero {k : ℕ} (φs : Fin 0 → L.BoundedFormula α k)
    (ψ : L.BoundedFormula α k) : impOfFin φs ψ = ψ := rfl

@[simp, grind =] theorem impOfFin_succ {k n : ℕ} (φs : Fin (n + 1) → L.BoundedFormula α k)
    (ψ : L.BoundedFormula α k) :
    impOfFin φs ψ = (φs 0 ⟹ impOfFin (fun i ↦ φs i.succ) ψ) := rfl

/-- Realization of `BoundedFormula.impOfFin`. -/
@[simp, grind =]
theorem realize_impOfFin {M : Type*} [L.Structure M] {k n : ℕ}
    (φs : Fin n → L.BoundedFormula α k) (ψ : L.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (impOfFin φs ψ).Realize v xs ↔ (∀ i, (φs i).Realize v xs) → ψ.Realize v xs := by
  induction n with
  | zero => exact ⟨fun h _ ↦ h, fun h ↦ h finZeroElim⟩
  | succ _ ih =>
    simp only [impOfFin_succ, _root_.FirstOrder.Language.BoundedFormula.realize_imp, ih]
    exact ⟨fun h hall ↦ h (hall 0) (fun i ↦ hall i.succ), fun h h0 hs ↦ h (Fin.cases h0 hs)⟩

end SubstHelpers

end BoundedFormula

section LHomSubst

open PaperLib.FirstOrder.BoundedFormula (substBound)

variable {L L' : Language} (g : L →ᴸ L')

private lemma onTerm_relabel {α β : Type*} (t : L.Term α) (f : α → β) :
    g.onTerm (t.relabel f) = (g.onTerm t).relabel f := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.relabel, LHom.onTerm, ih]

private lemma onTerm_subst {α β : Type*} (t : L.Term α) (σ : α → L.Term β) :
    g.onTerm (t.subst σ) = (g.onTerm t).subst (fun x ↦ g.onTerm (σ x)) := by
  induction t with | var _ => rfl | func _ _ ih => simp only [Term.subst, LHom.onTerm, ih]

private lemma onTerm_comp {L'' : Language} {α : Type*} (h : L' →ᴸ L'') (t : L.Term α) :
    h.onTerm (g.onTerm t) = (h.comp g).onTerm t := (congrFun (LHom.comp_onTerm h g) t).symm

private lemma onBoundedFormula_comp {L'' : Language} {α : Type*} {k : ℕ} (h : L' →ᴸ L'')
    (φ : L.BoundedFormula α k) :
    h.onBoundedFormula (g.onBoundedFormula φ) = (h.comp g).onBoundedFormula φ :=
  (congrFun (LHom.comp_onBoundedFormula h g) φ).symm

private lemma onBoundedFormula_substBound {α : Type*} {n m : ℕ} (φ : L.BoundedFormula α n)
    (σ : Fin n → L.Term (α ⊕ Fin m)) :
    g.onBoundedFormula (substBound φ σ) =
      substBound (g.onBoundedFormula φ) (fun i ↦ g.onTerm (σ i)) := by
  have hc : ∀ {k m} (σ : Fin k → L.Term (α ⊕ Fin m)),
      (fun x : α ⊕ Fin k ↦ g.onTerm (Sum.elim (Term.var ∘ Sum.inl) σ x)) =
      Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ g.onTerm (σ i)) := fun _ ↦ by ext (_ | _) <;> rfl
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ =>
    simp only [BoundedFormula.substBound_equal, LHom.onBoundedFormula, Term.bdEqual, onTerm_subst,
      hc]
  | rel _ _ =>
    simp only [BoundedFormula.substBound_rel, LHom.onBoundedFormula, Relations.boundedFormula,
      Function.comp_def, onTerm_subst]
    congr 1; funext _; congr 1; funext x; cases x <;> rfl
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.substBound_imp, LHom.onBoundedFormula, ih₁, ih₂]
  | @all _ _ ih =>
    simp only [BoundedFormula.substBound_all, LHom.onBoundedFormula, ih]; congr 2; funext i
    exact Fin.lastCases (by simp [LHom.onTerm]) (fun _ ↦ by simp [onTerm_relabel]) i

private lemma onBoundedFormula_weakenLast {α : Type*} {k : ℕ} (φ : L.BoundedFormula α k) :
    g.onBoundedFormula (BoundedFormula.weakenLast φ) =
      BoundedFormula.weakenLast (g.onBoundedFormula φ) := by
  simpa [BoundedFormula.weakenLast_def, LHom.onTerm] using
    onBoundedFormula_substBound g φ (fun i : Fin k ↦ &(Fin.castSucc i))

private lemma onBoundedFormula_substLast {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    g.onBoundedFormula (BoundedFormula.substLast φ t) =
      BoundedFormula.substLast (g.onBoundedFormula φ) (g.onTerm t) := by
  rw [BoundedFormula.substLast_def, BoundedFormula.substLast_def, onBoundedFormula_substBound]
  congr 1; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [LHom.onTerm]) i

private lemma onBoundedFormula_impOfFin {α : Type*} {k n : ℕ}
    (φs : Fin n → L.BoundedFormula α k) (ψ : L.BoundedFormula α k) :
    g.onBoundedFormula (BoundedFormula.impOfFin φs ψ) =
      BoundedFormula.impOfFin (fun i ↦ g.onBoundedFormula (φs i)) (g.onBoundedFormula ψ) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [BoundedFormula.impOfFin_succ, LHom.onBoundedFormula, ih]

end LHomSubst

/-! ### 2. Hilbert-Style Logical Axioms, Inductive Provability, and Linear Proof Sequences -/

/-- Hilbert-style first-order logical axiom schemas on `L.BoundedFormula Empty k`: propositional
(`propK`, `propS`, `propDN`), quantifier (`allDist`, `allVac`, `allNonempty`, `allInst`), and
equality (`eqRefl`, `eqSymm`, `eqTrans`, `eqFunc`, `eqRel`). -/
inductive IsLogicalAxiom {L : Language} : ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | propK {k : ℕ} (φ ψ : L.BoundedFormula Empty k) : IsLogicalAxiom (φ ⟹ ψ ⟹ φ)
  | propS {k : ℕ} (φ ψ χ : L.BoundedFormula Empty k) :
      IsLogicalAxiom ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ)
  | propDN {k : ℕ} (φ : L.BoundedFormula Empty k) : IsLogicalAxiom (∼∼φ ⟹ φ)
  | allDist {k : ℕ} (φ ψ : L.BoundedFormula Empty (k + 1)) :
      IsLogicalAxiom ((∀' (φ ⟹ ψ)) ⟹ (∀' φ) ⟹ ∀' ψ)
  | allVac {k : ℕ} (φ : L.BoundedFormula Empty k) :
      IsLogicalAxiom (φ ⟹ ∀' BoundedFormula.weakenLast φ)
  | allNonempty {k : ℕ} (φ : L.BoundedFormula Empty k) :
      IsLogicalAxiom ((∀' BoundedFormula.weakenLast φ) ⟹ φ)
  | allInst {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (t : L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom ((∀' φ) ⟹ BoundedFormula.substLast φ t)
  | eqRefl {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) : IsLogicalAxiom (t =' t)
  | eqSymm {k : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin k)) : IsLogicalAxiom ((t₁ =' t₂) ⟹ t₂ =' t₁)
  | eqTrans {k : ℕ} (t₁ t₂ t₃ : L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom ((t₁ =' t₂) ⟹ (t₂ =' t₃) ⟹ t₁ =' t₃)
  | eqFunc {k n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom
        (BoundedFormula.impOfFin (fun i ↦ ts₁ i =' ts₂ i) (Term.func f ts₁ =' Term.func f ts₂))
  | eqRel {k n : ℕ} (R : L.Relations n) (ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)) :
      IsLogicalAxiom
        (BoundedFormula.impOfFin (fun i ↦ ts₁ i =' ts₂ i)
          (_root_.FirstOrder.Language.BoundedFormula.rel R ts₁ ⟹
            _root_.FirstOrder.Language.BoundedFormula.rel R ts₂))

/-- Language homomorphisms preserve `IsLogicalAxiom`. -/
theorem IsLogicalAxiom.onLHom {L L' : Language} (g : L →ᴸ L') {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : IsLogicalAxiom φ) :
    IsLogicalAxiom (g.onBoundedFormula φ) := by
  cases h with
  | propK _ _ => exact .propK _ _
  | propS _ _ _ => exact .propS _ _ _
  | propDN _ => exact .propDN _
  | allDist _ _ => exact .allDist _ _
  | allVac φ => simpa [LHom.onBoundedFormula, onBoundedFormula_weakenLast] using .allVac _
  | allNonempty φ => simpa [LHom.onBoundedFormula, onBoundedFormula_weakenLast] using .allNonempty _
  | allInst φ t => simpa [LHom.onBoundedFormula, onBoundedFormula_substLast] using .allInst _ _
  | eqRefl _ => exact .eqRefl _
  | eqSymm _ _ => exact .eqSymm _ _
  | eqTrans _ _ _ => exact .eqTrans _ _ _
  | eqFunc f ts₁ ts₂ =>
    simpa only [onBoundedFormula_impOfFin, Term.bdEqual, LHom.onBoundedFormula, LHom.onTerm] using
      IsLogicalAxiom.eqFunc (g.onFunction f) (fun i ↦ g.onTerm (ts₁ i)) (fun i ↦ g.onTerm (ts₂ i))
  | eqRel R ts₁ ts₂ =>
    simpa only [onBoundedFormula_impOfFin, Term.bdEqual, LHom.onBoundedFormula,
      Relations.boundedFormula, Function.comp_def] using
      IsLogicalAxiom.eqRel (g.onRelation R) (fun i ↦ g.onTerm (ts₁ i)) (fun i ↦ g.onTerm (ts₂ i))

namespace Theory

/-- Inductive Hilbert-style provability of `φ : L.BoundedFormula Empty k` from `T : L.Theory`. -/
inductive HilbertProves {L : Language} (T : L.Theory) : ∀ {k : ℕ}, L.BoundedFormula Empty k → Prop
  | ax {σ : L.Sentence} (h : σ ∈ T) : HilbertProves T σ
  | logicAx {k : ℕ} {φ : L.BoundedFormula Empty k} (h : IsLogicalAxiom φ) : HilbertProves T φ
  | mp {k : ℕ} {φ ψ : L.BoundedFormula Empty k} :
      HilbertProves T (φ ⟹ ψ) → HilbertProves T φ → HilbertProves T ψ
  | gen {k : ℕ} {φ : L.BoundedFormula Empty (k + 1)} :
      HilbertProves T φ → HilbertProves T (∀' φ)
  | weaken {k : ℕ} {φ : L.BoundedFormula Empty k} :
      HilbertProves T φ → HilbertProves T (BoundedFormula.weakenLast φ)

/-- Validity condition for step `i` in a linear Hilbert proof sequence over `T`. -/
@[expose]
def HilbertProofStep {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) (i : ℕ) (hi : i < seq.length) : Prop :=
  (∃ σ ∈ T, seq[i] = ⟨0, σ⟩) ∨
  IsLogicalAxiom seq[i].2 ∨
  (∃ (j₁ j₂ : Fin i) (k : ℕ) (φ ψ : L.BoundedFormula Empty k),
    seq[j₁.1]'(j₁.2.trans hi) = ⟨k, φ ⟹ ψ⟩ ∧
    seq[j₂.1]'(j₂.2.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k, ψ⟩) ∨
  (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
    seq[j.1]'(j.2.trans hi) = ⟨k + 1, φ⟩ ∧ seq[i] = ⟨k, ∀' φ⟩) ∨
  (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty k),
    seq[j.1]'(j.2.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k + 1, BoundedFormula.weakenLast φ⟩)

/-- Definitional equation unfolding `Theory.HilbertProofStep`. -/
theorem hilbertProofStep_def {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) (i : ℕ) (hi : i < seq.length) :
    HilbertProofStep T seq i hi =
      ((∃ σ ∈ T, seq[i] = ⟨0, σ⟩) ∨ IsLogicalAxiom seq[i].2 ∨
      (∃ (j₁ j₂ : Fin i) (k : ℕ) (φ ψ : L.BoundedFormula Empty k),
        seq[j₁.1]'(j₁.2.trans hi) = ⟨k, φ ⟹ ψ⟩ ∧
        seq[j₂.1]'(j₂.2.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k, ψ⟩) ∨
      (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)),
        seq[j.1]'(j.2.trans hi) = ⟨k + 1, φ⟩ ∧ seq[i] = ⟨k, ∀' φ⟩) ∨
      (∃ (j : Fin i) (k : ℕ) (φ : L.BoundedFormula Empty k),
        seq[j.1]'(j.2.trans hi) = ⟨k, φ⟩ ∧ seq[i] = ⟨k + 1, BoundedFormula.weakenLast φ⟩)) :=
  rfl

/-- A finite list `seq` is a valid linear Hilbert proof sequence from `T` if every entry
`seq[i]` satisfies `HilbertProofStep T seq i`. -/
@[expose]
def HilbertProofSeq {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) : Prop :=
  ∀ i (hi : i < seq.length), HilbertProofStep T seq i hi

/-- Definitional equation unfolding `Theory.HilbertProofSeq`. -/
theorem hilbertProofSeq_def {L : Language} (T : L.Theory)
    (seq : List ((k : ℕ) × L.BoundedFormula Empty k)) :
    HilbertProofSeq T seq = ∀ i (hi : i < seq.length), HilbertProofStep T seq i hi := rfl

/-- Characterization of `Theory.HilbertProofSeq`. -/
@[grind =]
theorem hilbertProofSeq_iff {L : Language} {T : L.Theory}
    {seq : List ((k : ℕ) × L.BoundedFormula Empty k)} :
    HilbertProofSeq T seq ↔ ∀ i (hi : i < seq.length), HilbertProofStep T seq i hi := Iff.rfl

private lemma hilbertProofStep_shift {L : Language} {T : L.Theory}
    {s₁ s₂ : List ((k : ℕ) × L.BoundedFormula Empty k)} {shift i : ℕ}
    (hi : i < s₁.length) (hi' : shift + i < s₂.length)
    (hget : ∀ j (hj : j ≤ i), s₂[shift + j]'(by omega) = s₁[j]'(by omega))
    (hstep : HilbertProofStep T s₁ i hi) :
    HilbertProofStep T s₂ (shift + i) hi' := by
  have heq : s₂[shift + i]'hi' = s₁[i]'hi := hget i le_rfl
  rcases hstep with ⟨σ, hσ, h⟩ | hlog |
    ⟨j₁, j₂, k, φ, ψ, h1, h2, h3⟩ | ⟨j, k, φ, h1, h2⟩ | ⟨j, k, φ, h1, h2⟩
  · exact Or.inl ⟨σ, hσ, heq.trans h⟩
  · exact Or.inr (Or.inl (by rw [heq]; exact hlog))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨shift + j₁.1, by omega⟩, ⟨shift + j₂.1, by omega⟩, k, φ, ψ,
      (hget j₁.1 j₁.2.le).trans h1, (hget j₂.1 j₂.2.le).trans h2, heq.trans h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨shift + j.1, by omega⟩, k, φ,
      (hget j.1 j.2.le).trans h1, heq.trans h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨shift + j.1, by omega⟩, k, φ,
      (hget j.1 j.2.le).trans h1, heq.trans h2⟩)))

private lemma hilbertProofSeq_append {L : Language} {T : L.Theory}
    {s₁ s₂ : List ((k : ℕ) × L.BoundedFormula Empty k)}
    (h₁ : HilbertProofSeq T s₁) (h₂ : HilbertProofSeq T s₂) :
    HilbertProofSeq T (s₁ ++ s₂) := by
  intro i hi
  by_cases hlt : i < s₁.length
  · simpa using hilbertProofStep_shift (s₂ := s₁ ++ s₂) (shift := 0) hlt (by simpa using hi)
      (fun j hj ↦ by simpa using List.getElem_append_left (lt_of_le_of_lt hj hlt)) (h₁ i hlt)
  · have hge : s₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - s₁.length < s₂.length := by simp only [List.length_append] at hi; omega
    simpa [Nat.add_sub_of_le hge] using hilbertProofStep_shift (s₂ := s₁ ++ s₂) (shift := s₁.length)
      hi₂ (by simp only [List.length_append]; omega)
      (fun j _ ↦ by simp [List.getElem_append_right (Nat.le_add_right s₁.length j)])
      (h₂ (i - s₁.length) hi₂)

private lemma hilbertProofSeq_concat {L : Language} {T : L.Theory}
    {s : List ((k : ℕ) × L.BoundedFormula Empty k)}
    {x : (k : ℕ) × L.BoundedFormula Empty k} (hs : HilbertProofSeq T s)
    (hx : HilbertProofStep T (s ++ [x]) s.length (by simp)) :
    HilbertProofSeq T (s ++ [x]) := by
  intro i hi
  by_cases hlt : i < s.length
  · simpa using hilbertProofStep_shift (s₂ := s ++ [x]) (shift := 0) hlt (by simpa using hi)
      (fun j hj ↦ by simpa using List.getElem_append_left (lt_of_le_of_lt hj hlt)) (hs i hlt)
  · obtain rfl : i = s.length := by
      simp only [List.length_append, List.length_singleton] at hi; omega
    exact hx

/-- Inductive Hilbert provability coincides with appearance in a valid linear Hilbert proof
sequence `Theory.HilbertProofSeq`. -/
theorem hilbertProves_iff_exists_proofSeq {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} :
    HilbertProves T φ ↔ ∃ seq, HilbertProofSeq T seq ∧ ⟨k, φ⟩ ∈ seq := by
  constructor
  · intro h
    induction h with
    | ax hσ =>
      refine ⟨[⟨0, _⟩], fun i hi ↦ Or.inl ⟨_, hσ, ?_⟩, List.mem_singleton_self _⟩
      obtain rfl : i = 0 := by simp at hi; omega
      rfl
    | logicAx hlog =>
      refine ⟨[⟨_, _⟩], fun i hi ↦ Or.inr (Or.inl ?_), List.mem_singleton_self _⟩
      obtain rfl : i = 0 := by simp at hi; omega
      exact hlog
    | @mp k φ ψ _ _ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, hm₁⟩ := ih₁; obtain ⟨s₂, hs₂, hm₂⟩ := ih₂
      obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hm₁
      obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hm₂
      refine ⟨(s₁ ++ s₂) ++ [⟨k, ψ⟩], hilbertProofSeq_concat (hilbertProofSeq_append hs₁ hs₂) ?_,
        by simp⟩
      refine Or.inr (Or.inr (Or.inl
        ⟨⟨i₁, by simp; omega⟩, ⟨s₁.length + i₂, by simp; omega⟩, k, φ, ψ, ?_, ?_, by simp⟩))
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi₁, hget₁]
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (Nat.le_add_right _ _)]
        simpa using hget₂
    | @gen k φ _ ih =>
      obtain ⟨s, hs, hm⟩ := ih; obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
      refine ⟨s ++ [⟨k, ∀' φ⟩], hilbertProofSeq_concat hs ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, k, φ,
        by rw [List.getElem_append_left hi, hget], by simp⟩)))
    | @weaken k φ _ ih =>
      obtain ⟨s, hs, hm⟩ := ih; obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
      refine ⟨s ++ [⟨k + 1, BoundedFormula.weakenLast φ⟩], hilbertProofSeq_concat hs ?_, by simp⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, k, φ,
        by rw [List.getElem_append_left hi, hget], by simp⟩)))
  · rintro ⟨seq, hseq, hmem⟩
    have hstep : ∀ i (hi : i < seq.length), HilbertProves T seq[i].2 := fun i ↦ by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        rcases hseq i hi with ⟨σ, hσ, heq⟩ | hlog |
          ⟨j₁, j₂, k, φ, ψ, h1, h2, h3⟩ | ⟨j, k, φ, h1, h2⟩ | ⟨j, k, φ, h1, h2⟩
        · rw [heq]; exact .ax hσ
        · exact .logicAx hlog
        · have hp₁ : HilbertProves T (φ ⟹ ψ) := by
            have := ih j₁.1 j₁.2 (j₁.2.trans hi); rwa [h1] at this
          have hp₂ : HilbertProves T φ := by
            have := ih j₂.1 j₂.2 (j₂.2.trans hi); rwa [h2] at this
          rw [h3]; exact .mp hp₁ hp₂
        · have hp : HilbertProves T φ := by have := ih j.1 j.2 (j.2.trans hi); rwa [h1] at this
          rw [h2]; exact .gen hp
        · have hp : HilbertProves T φ := by have := ih j.1 j.2 (j.2.trans hi); rwa [h1] at this
          rw [h2]; exact .weaken hp
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have h := hstep i hi; rwa [hget] at h

/-! ### 3. Syntactic Consistency, Derived Rules, Deduction Theorem, and Compactness -/

/-- A first-order theory `T` is *syntactically consistent* if it does not prove `⊥`. -/
@[expose]
def IsSyntacticallyConsistent {L : Language} (T : L.Theory) : Prop :=
  ¬ HilbertProves T (⊥ : L.Sentence)

/-- Definitional equation unfolding `Theory.IsSyntacticallyConsistent`. -/
theorem isSyntacticallyConsistent_def {L : Language} (T : L.Theory) :
    IsSyntacticallyConsistent T = ¬ HilbertProves T (⊥ : L.Sentence) := rfl

/-- Characterization of `Theory.IsSyntacticallyConsistent`. -/
@[grind =]
theorem isSyntacticallyConsistent_iff {L : Language} {T : L.Theory} :
    IsSyntacticallyConsistent T ↔ ¬ HilbertProves T (⊥ : L.Sentence) := Iff.rfl

namespace HilbertProves

section DerivedRules

variable {L : Language} {T T' : L.Theory} {k : ℕ}

/-- Monotonicity of Hilbert provability under theory inclusion. -/
theorem mono (hsub : T ⊆ T') {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ) :
    HilbertProves T' φ := by
  induction h with
  | ax hσ => exact .ax (hsub hσ)
  | logicAx hlog => exact .logicAx hlog
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => exact .weaken ih

/-- Language-homomorphism functoriality of `Theory.HilbertProves`. -/
theorem onLHom {L' : Language} (g : L →ᴸ L') {φ : L.BoundedFormula Empty k}
    (h : HilbertProves T φ) :
    HilbertProves (g.onTheory T) (g.onBoundedFormula φ) := by
  induction h with
  | ax hσ => exact .ax ⟨_, hσ, rfl⟩
  | logicAx hlog => exact .logicAx (hlog.onLHom g)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => rw [onBoundedFormula_weakenLast]; exact .weaken ih

/-- Identity tautology `φ ⟹ φ`. -/
theorem id (φ : L.BoundedFormula Empty k) : HilbertProves T (φ ⟹ φ) :=
  .mp (.mp (.logicAx (.propS φ (φ ⟹ φ) φ)) (.logicAx (.propK φ (φ ⟹ φ))))
    (.logicAx (.propK φ φ))

/-- Transitivity (hypothetical syllogism) for provable implications. -/
theorem imp_trans {φ ψ χ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ)) (h₂ : HilbertProves T (ψ ⟹ χ)) :
    HilbertProves T (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) (.mp (.logicAx (.propK (ψ ⟹ χ) φ)) h₂)) h₁

private theorem syllogism (φ ψ χ : L.BoundedFormula Empty k) :
    HilbertProves T ((ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ) :=
  imp_trans (.logicAx (.propK (ψ ⟹ χ) φ)) (.logicAx (.propS φ ψ χ))

private theorem imp_mp_right {φ ψ χ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ ⟹ χ)) (h₂ : HilbertProves T ψ) :
    HilbertProves T (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) h₁) (.mp (.logicAx (.propK ψ φ)) h₂)

private theorem imp_swap (φ ψ χ : L.BoundedFormula Empty k) :
    HilbertProves T ((φ ⟹ ψ ⟹ χ) ⟹ ψ ⟹ φ ⟹ χ) :=
  imp_mp_right (imp_trans (.logicAx (.propS φ ψ χ)) (syllogism ψ (φ ⟹ ψ) (φ ⟹ χ)))
    (.logicAx (.propK ψ φ))

/-- Ex falso quodlibet: `⊥ ⟹ φ`. -/
theorem efq (φ : L.BoundedFormula Empty k) : HilbertProves T (⊥ ⟹ φ) :=
  imp_trans (.logicAx (.propK ⊥ (∼φ))) (.logicAx (.propDN φ))

/-- Double-negation elimination: `T ⊢ ∼∼φ` implies `T ⊢ φ`. -/
theorem not_not_elim {φ : L.BoundedFormula Empty k} (h : HilbertProves T (∼∼φ)) :
    HilbertProves T φ := .mp (.logicAx (.propDN φ)) h

/-- Proof by contradiction: `T ⊢ ∼φ ⟹ ⊥` implies `T ⊢ φ`. -/
theorem by_contra {φ : L.BoundedFormula Empty k} (h : HilbertProves T (∼φ ⟹ ⊥)) :
    HilbertProves T φ := not_not_elim h

/-- Double-negation introduction: `T ⊢ φ` implies `T ⊢ ∼∼φ`. -/
theorem not_not_intro {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ) :
    HilbertProves T (∼∼φ) := .mp (.mp (imp_swap (∼φ) φ ⊥) (id (∼φ))) h

/-- Contraposition: `T ⊢ φ ⟹ ψ` implies `T ⊢ ∼ψ ⟹ ∼φ`. -/
theorem contrapose {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⟹ ψ)) :
    HilbertProves T (∼ψ ⟹ ∼φ) :=
  .mp (.mp (imp_swap (ψ ⟹ ⊥) (φ ⟹ ψ) (φ ⟹ ⊥)) (syllogism φ ψ ⊥)) h

/-- Conjunction introduction: `T ⊢ φ` and `T ⊢ ψ` imply `T ⊢ φ ⊓ ψ`. -/
theorem and_intro {φ ψ : L.BoundedFormula Empty k}
    (hφ : HilbertProves T φ) (hψ : HilbertProves T ψ) : HilbertProves T (φ ⊓ ψ) :=
  .mp (.mp (imp_swap (φ ⟹ ∼ψ) ψ ⊥)
    (.mp (.mp (imp_swap (φ ⟹ ∼ψ) φ (∼ψ)) (id (φ ⟹ ∼ψ))) hφ)) hψ

/-- Left conjunction elimination: `T ⊢ φ ⊓ ψ` implies `T ⊢ φ`. -/
theorem and_left {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⊓ ψ)) :
    HilbertProves T φ :=
  not_not_elim (imp_trans (.mp (syllogism φ ⊥ (∼ψ)) (efq (∼ψ))) h)

/-- Right conjunction elimination: `T ⊢ φ ⊓ ψ` implies `T ⊢ ψ`. -/
theorem and_right {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⊓ ψ)) :
    HilbertProves T ψ := not_not_elim (imp_trans (.logicAx (.propK (∼ψ) φ)) h)

/-- Left disjunction introduction: `T ⊢ φ` implies `T ⊢ φ ⊔ ψ`. -/
theorem or_inl {φ ψ : L.BoundedFormula Empty k} (hφ : HilbertProves T φ) :
    HilbertProves T (φ ⊔ ψ) :=
  .mp (.mp (imp_swap (∼φ) φ ψ) (.mp (syllogism φ ⊥ ψ) (efq ψ))) hφ

/-- Right disjunction introduction: `T ⊢ ψ` implies `T ⊢ φ ⊔ ψ`. -/
theorem or_inr {φ ψ : L.BoundedFormula Empty k} (hψ : HilbertProves T ψ) :
    HilbertProves T (φ ⊔ ψ) := .mp (.logicAx (.propK ψ (∼φ))) hψ

/-- Disjunction elimination: `T ⊢ φ ⊔ ψ`, `T ⊢ φ ⟹ χ`, and `T ⊢ ψ ⟹ χ` imply `T ⊢ χ`. -/
theorem or_elim {φ ψ χ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⊔ ψ))
    (hφ : HilbertProves T (φ ⟹ χ)) (hψ : HilbertProves T (ψ ⟹ χ)) : HilbertProves T χ :=
  not_not_elim (.mp (.mp (.logicAx (.propS (∼χ) χ ⊥)) (id (∼χ)))
    (imp_trans (contrapose hφ) (imp_trans h hψ)))

/-- Biconditional introduction: `T ⊢ φ ⟹ ψ` and `T ⊢ ψ ⟹ φ` imply `T ⊢ φ ⇔ ψ`. -/
theorem iff_intro {φ ψ : L.BoundedFormula Empty k}
    (h₁ : HilbertProves T (φ ⟹ ψ)) (h₂ : HilbertProves T (ψ ⟹ φ)) : HilbertProves T (φ ⇔ ψ) :=
  and_intro h₁ h₂

/-- Forward elimination for biconditionals. -/
theorem iff_mp {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⇔ ψ)) :
    HilbertProves T (φ ⟹ ψ) := and_left h

/-- Backward elimination for biconditionals. -/
theorem iff_mpr {φ ψ : L.BoundedFormula Empty k} (h : HilbertProves T (φ ⇔ ψ)) :
    HilbertProves T (ψ ⟹ φ) := and_right h

/-- Universal instantiation: `T ⊢ ∀' φ` implies `T ⊢ substLast φ t`. -/
theorem all_inst {φ : L.BoundedFormula Empty (k + 1)} (t : L.Term (Empty ⊕ Fin k))
    (h : HilbertProves T (∀' φ)) : HilbertProves T (BoundedFormula.substLast φ t) :=
  .mp (.logicAx (.allInst φ t)) h

/-- Existential introduction: `T ⊢ substLast φ t` implies `T ⊢ ∃' φ`. -/
theorem ex_intro {φ : L.BoundedFormula Empty (k + 1)} (t : L.Term (Empty ⊕ Fin k))
    (h : HilbertProves T (BoundedFormula.substLast φ t)) : HilbertProves T (∃' φ) :=
  .mp (.mp (imp_swap (∀' ∼φ) (BoundedFormula.substLast φ t) ⊥) (.logicAx (.allInst (∼φ) t))) h

/-- Existential elimination: `T ⊢ ∃' φ` and `T ⊢ φ ⟹ weakenLast ψ` imply `T ⊢ ψ`. -/
theorem ex_elim {φ : L.BoundedFormula Empty (k + 1)} {ψ : L.BoundedFormula Empty k}
    (hex : HilbertProves T (∃' φ)) (himp : HilbertProves T (φ ⟹ BoundedFormula.weakenLast ψ)) :
    HilbertProves T ψ :=
  not_not_elim (imp_trans (imp_trans (.logicAx (.allVac (∼ψ)))
    (.mp (.logicAx (.allDist _ _)) (.gen (contrapose himp)))) hex)

private lemma mp_impOfFin {n : ℕ} {φs : Fin n → L.BoundedFormula Empty k}
    {ψ : L.BoundedFormula Empty k} (h : HilbertProves T (BoundedFormula.impOfFin φs ψ))
    (hs : ∀ i, HilbertProves T (φs i)) : HilbertProves T ψ := by
  induction n with | zero => exact h | succ _ ih => exact ih (.mp h (hs 0)) (fun i ↦ hs i.succ)

private def weakenIter (σ : L.Sentence) : ∀ k : ℕ, L.BoundedFormula Empty k
  | 0 => σ
  | k + 1 => BoundedFormula.weakenLast (weakenIter σ k)

private lemma deduction_aux {σ : L.Sentence} {k : ℕ} {φ : L.BoundedFormula Empty k}
    (h : HilbertProves (insert σ T) φ) : HilbertProves T (weakenIter σ k ⟹ φ) := by
  induction h with
  | @ax τ hτ =>
    rcases Set.mem_insert_iff.mp hτ with rfl | hT
    · exact id τ
    · exact .mp (.logicAx (.propK τ σ)) (.ax hT)
  | logicAx hlog => exact .mp (.logicAx (.propK _ _)) (.logicAx hlog)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.logicAx (.propS _ _ _)) ih₁) ih₂
  | gen _ ih => exact imp_trans (.logicAx (.allVac _)) (.mp (.logicAx (.allDist _ _)) (.gen ih))
  | weaken _ ih => exact .weaken ih

/-- **Deduction Theorem**: if `insert σ T` proves `τ`, then `T` proves `σ ⟹ τ`. -/
theorem deduction {σ τ : L.Sentence} (h : HilbertProves (insert σ T) τ) :
    HilbertProves T (σ ⟹ τ) := deduction_aux h

/-- **Deduction Theorem (biconditional form)**: `(insert σ T)` proves `τ` iff `T` proves
`σ ⟹ τ`. -/
theorem deduction_iff {σ τ : L.Sentence} :
    HilbertProves (insert σ T) τ ↔ HilbertProves T (σ ⟹ τ) :=
  ⟨deduction, fun h ↦ .mp (h.mono (Set.subset_insert σ T)) (.ax (Set.mem_insert σ T))⟩

end DerivedRules

end HilbertProves

/-- **Syntactic Compactness**: a bounded formula is provable from `T` iff it is provable from a
finite subtheory `Δ ⊆ T`. -/
theorem hilbertProves_iff_exists_finset_subset {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} :
    HilbertProves T φ ↔
      ∃ Δ : Finset L.Sentence, (Δ : L.Theory) ⊆ T ∧ HilbertProves (Δ : L.Theory) φ := by
  classical
  constructor
  · intro h
    induction h with
    | @ax σ hσ => exact ⟨{σ}, by simpa using hσ, .ax (by simp)⟩
    | logicAx hlog => exact ⟨∅, by simp, .logicAx hlog⟩
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
      exact ⟨Δ₁ ∪ Δ₂, by simpa [Finset.coe_union] using Set.union_subset hΔ₁ hΔ₂,
        .mp (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
    | gen _ ih => obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, .gen hp⟩
    | weaken _ ih => obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, .weaken hp⟩
  · rintro ⟨Δ, hΔ, hp⟩; exact hp.mono hΔ

end Theory

/-! ### 4. Soundness -/

open _root_.FirstOrder.Language.BoundedFormula
  (realize_imp realize_not realize_all realize_bdEqual Realize) in
/-- Every logical axiom `IsLogicalAxiom φ` is realized at every tuple in every nonempty
`L`-structure `M`. -/
theorem IsLogicalAxiom.realize {L : Language} {M : Type*} [L.Structure M] [Nonempty M] {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : IsLogicalAxiom φ) (xs : Fin k → M) :
    φ.Realize Empty.elim xs := by
  cases h with
  | propK _ _ => simp only [realize_imp]; exact fun hφ _ ↦ hφ
  | propS _ _ _ => simp only [realize_imp]; exact fun h₁ h₂ hφ ↦ h₁ hφ (h₂ hφ)
  | propDN _ => simp only [realize_imp, realize_not, Classical.not_not]; exact id
  | allDist _ _ => simp only [realize_imp, realize_all]; exact fun h₁ h₂ a ↦ h₁ a (h₂ a)
  | allVac _ =>
    simp only [realize_imp, realize_all, BoundedFormula.realize_weakenLast]
    intro hφ a; rwa [show Fin.snoc xs a ∘ Fin.castSucc = xs by funext i; simp]
  | allNonempty _ =>
    simp only [realize_imp, realize_all, BoundedFormula.realize_weakenLast]
    intro hall; obtain ⟨a⟩ := ‹Nonempty M›
    simpa [show Fin.snoc xs a ∘ Fin.castSucc = xs by funext i; simp] using hall a
  | allInst _ _ =>
    simp only [realize_imp, realize_all, BoundedFormula.realize_substLast]; exact fun hall ↦ hall _
  | eqRefl _ => simp only [realize_bdEqual]
  | eqSymm _ _ => simp only [realize_imp, realize_bdEqual]; exact Eq.symm
  | eqTrans _ _ _ => simp only [realize_imp, realize_bdEqual]; exact Eq.trans
  | eqFunc f _ _ =>
    simp only [BoundedFormula.realize_impOfFin, realize_bdEqual, Term.realize_func]
    intro h; exact congrArg (Structure.funMap f) (funext h)
  | eqRel _ _ _ =>
    simp only [BoundedFormula.realize_impOfFin, realize_bdEqual, Realize]
    intro h hR; exact (funext h) ▸ hR

namespace Theory

open _root_.FirstOrder.Language.Theory (models_sentence_iff realize_sentence_of_mem) in
/-- **Soundness Theorem**: every bounded formula provable from `T` holds at every tuple in every
nonempty model `M ⊨ T`. -/
theorem HilbertProves.sound {L : Language} {T : L.Theory} {k : ℕ}
    {φ : L.BoundedFormula Empty k} (h : HilbertProves T φ)
    (M : Type*) [L.Structure M] [Nonempty M] [M ⊨ T] (xs : Fin k → M) :
    φ.Realize Empty.elim xs := by
  induction h with
  | @ax σ hσ =>
    have hM : M ⊨ σ := realize_sentence_of_mem T hσ
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) xs] using hM
  | logicAx hlog => exact hlog.realize xs
  | mp _ _ ih₁ ih₂ => exact ih₁ xs (ih₂ xs)
  | gen _ ih => exact fun a ↦ ih (Fin.snoc xs a)
  | weaken _ ih => rw [BoundedFormula.realize_weakenLast]; exact ih (xs ∘ Fin.castSucc)

open _root_.FirstOrder.Language.Theory (models_sentence_iff) in
/-- **Soundness for sentences**: every sentence provable from `T` is semantically entailed by
`T`. -/
theorem HilbertProves.models {L : Language} {T : L.Theory} {σ : L.Sentence}
    (h : HilbertProves T σ) : T ⊨ᵇ σ :=
  models_sentence_iff.mpr fun M ↦ by
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim] using h.sound M default

/-- Every satisfiable theory is syntactically consistent. -/
theorem IsSatisfiable.isSyntacticallyConsistent {L : Language} {T : L.Theory}
    (h : T.IsSatisfiable) : IsSyntacticallyConsistent T := fun hbot ↦ by
  obtain ⟨M⟩ := h; exact hbot.models.realize_sentence M

/-! ### 5. Gödel's Completeness Theorem via Henkinization, Zorn's Lemma, and Term Quotient -/

section Completeness

open PaperLib.FirstOrder.BoundedFormula (substBound)

universe u v

/-! #### 5.1 Unified Constant-to-Variable Replacement and Witness Conservativity -/

private def replaceConstTerm {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {k : ℕ} :
    L[[α]].Term (Empty ⊕ Fin k) → L[[β]].Term (Empty ⊕ Fin (k + 1))
  | .var (.inl e) => e.elim
  | .var (.inr i) => &(Fin.succ i)
  | .func (.inl fn) ts => Term.func (.inl fn) (fun j ↦ replaceConstTerm f (ts j))
  | @Term.func _ _ 0 (.inr c) _ => match f c with | none => &0 | some b => (L.con b).term
  | @Term.func _ _ (_ + 1) (.inr fn) _ => fn.elim

private def replaceConst {L : Language.{u, v}} {α β : Type (max u v)} (f : α → Option β) :
    ∀ {k : ℕ}, L[[α]].BoundedFormula Empty k → L[[β]].BoundedFormula Empty (k + 1)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (replaceConstTerm f t₁) (replaceConstTerm f t₂)
  | _, .rel (.inl R) ts => .rel (.inl R) (fun j ↦ replaceConstTerm f (ts j))
  | _, .rel (.inr R) _ => R.elim
  | _, .imp φ₁ φ₂ => replaceConst f φ₁ ⟹ replaceConst f φ₂
  | _, .all φ => ∀' replaceConst f φ

private lemma replaceConstTerm_subst {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {n m : ℕ} (t : L[[α]].Term (Empty ⊕ Fin n))
    (σ : Fin n → L[[α]].Term (Empty ⊕ Fin m)) :
    replaceConstTerm f (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
      (replaceConstTerm f t).subst
        (Sum.elim (Term.var ∘ Sum.inl) (Fin.cons (&0) (fun i ↦ replaceConstTerm f (σ i)))) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr _ => simp [replaceConstTerm, Term.subst]
  | @func l fn _ ih =>
    cases l with
    | zero =>
      cases fn with
      | inl _ => simp only [Term.subst, replaceConstTerm, ih]
      | inr c =>
        simp only [Term.subst, replaceConstTerm]
        cases f c with
        | none => rfl
        | some b =>
          simp only [Language.con, Constants.term, Term.subst]; congr 1; funext i; exact Fin.elim0 i
    | succ _ =>
      cases fn with
      | inl _ => simp only [Term.subst, replaceConstTerm, ih]
      | inr fn => exact fn.elim

private lemma replaceConstTerm_relabel_castSucc {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {k : ℕ} (t : L[[α]].Term (Empty ⊕ Fin k)) :
    replaceConstTerm f (t.relabel (Sum.map id Fin.castSucc)) =
      (replaceConstTerm f t).relabel (Sum.map id Fin.castSucc) := by
  have h1 : t.relabel (Sum.map id Fin.castSucc) =
      t.subst (Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦ &(Fin.castSucc i))) := by
    rw [BoundedFormula.term_relabel_eq_subst]; congr 1; funext x; cases x <;> rfl
  have h2 : (replaceConstTerm f t).relabel (Sum.map id Fin.castSucc) =
      (replaceConstTerm f t).subst (Sum.elim (Term.var ∘ Sum.inl)
        (Fin.cons (&0) (fun i : Fin k ↦ &(Fin.castSucc i).succ))) := by
    rw [BoundedFormula.term_relabel_eq_subst]; congr 1; funext x
    cases x with | inl _ => rfl | inr i => exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [h1, h2]; exact replaceConstTerm_subst f t (fun i : Fin k ↦ &(Fin.castSucc i))

private lemma replaceConst_substBound {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {n m : ℕ} (φ : L[[α]].BoundedFormula Empty n)
    (σ : Fin n → L[[α]].Term (Empty ⊕ Fin m)) :
    replaceConst f (substBound φ σ) =
      substBound (replaceConst f φ) (Fin.cons (&0) (fun i ↦ replaceConstTerm f (σ i))) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ => simp only [BoundedFormula.substBound_equal, replaceConst, replaceConstTerm_subst]
  | rel R _ =>
    rw [BoundedFormula.substBound_rel]
    cases R with
    | inl R => simp only [replaceConst, replaceConstTerm_subst]; rfl
    | inr R => exact R.elim
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.substBound_imp, replaceConst, ih₁, ih₂]
  | @all n _ ih =>
    simp only [BoundedFormula.substBound_all, replaceConst, ih]; congr 2; funext i
    refine Fin.cases
      (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]; rfl)
      (fun j ↦ ?_) i
    refine Fin.lastCases (by simp [replaceConstTerm]) (fun r ↦ ?_) j
    have hcs : (Fin.castSucc r).succ = Fin.castSucc r.succ := rfl
    rw [Fin.cons_succ, Fin.snoc_castSucc, hcs, Fin.snoc_castSucc, Fin.cons_succ,
      replaceConstTerm_relabel_castSucc]

private lemma replaceConst_weakenLast {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {k : ℕ} (φ : L[[α]].BoundedFormula Empty k) :
    replaceConst f (BoundedFormula.weakenLast φ) =
      BoundedFormula.weakenLast (replaceConst f φ) := by
  rw [BoundedFormula.weakenLast_def, BoundedFormula.weakenLast_def, replaceConst_substBound]
  congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma replaceConst_substLast {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {k : ℕ} (φ : L[[α]].BoundedFormula Empty (k + 1))
    (t : L[[α]].Term (Empty ⊕ Fin k)) :
    replaceConst f (BoundedFormula.substLast φ t) =
      BoundedFormula.substLast (replaceConst f φ) (replaceConstTerm f t) := by
  rw [BoundedFormula.substLast_def, BoundedFormula.substLast_def, replaceConst_substBound]
  congr 1; funext i
  refine Fin.cases
    (by rw [show (0 : Fin (k + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]; rfl)
    (fun j ↦ ?_) i
  refine Fin.lastCases (by simp) (fun r ↦ ?_) j
  have hcs : (Fin.castSucc r).succ = Fin.castSucc r.succ := rfl
  rw [Fin.cons_succ, Fin.snoc_castSucc, hcs, Fin.snoc_castSucc]; rfl

private lemma replaceConst_impOfFin {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {k n : ℕ} (φs : Fin n → L[[α]].BoundedFormula Empty k)
    (ψ : L[[α]].BoundedFormula Empty k) :
    replaceConst f (BoundedFormula.impOfFin φs ψ) =
      BoundedFormula.impOfFin (fun i ↦ replaceConst f (φs i)) (replaceConst f ψ) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [BoundedFormula.impOfFin_succ, replaceConst, ih]

private lemma hilbertProves_replaceConst {L : Language.{u, v}} {α β : Type (max u v)}
    (f : α → Option β) {T₁ : L[[α]].Theory} {T₂ : L[[β]].Theory}
    (hax : ∀ σ ∈ T₁, HilbertProves T₂ (replaceConst f σ)) {k : ℕ}
    {φ : L[[α]].BoundedFormula Empty k} (h : HilbertProves T₁ φ) :
    HilbertProves T₂ (replaceConst f φ) := by
  induction h with
  | ax hσ => exact hax _ hσ
  | logicAx hlog =>
    refine .logicAx ?_
    cases hlog with
    | propK _ _ => exact .propK _ _
    | propS _ _ _ => exact .propS _ _ _
    | propDN _ => exact .propDN _
    | allDist _ _ => exact .allDist _ _
    | allVac _ => rw [replaceConst, replaceConst, replaceConst_weakenLast]; exact .allVac _
    | allNonempty _ =>
      rw [replaceConst, replaceConst, replaceConst_weakenLast]; exact .allNonempty _
    | allInst _ _ => rw [replaceConst, replaceConst, replaceConst_substLast]; exact .allInst _ _
    | eqRefl _ => exact .eqRefl _
    | eqSymm _ _ => exact .eqSymm _ _
    | eqTrans _ _ _ => exact .eqTrans _ _ _
    | @eqFunc n fn ts₁ ts₂ =>
      cases fn with
      | inl fn =>
        simpa only [replaceConst_impOfFin, replaceConst, Term.bdEqual, replaceConstTerm] using
          IsLogicalAxiom.eqFunc (Sum.inl fn : L[[β]].Functions n)
            (fun i ↦ replaceConstTerm f (ts₁ i)) (fun i ↦ replaceConstTerm f (ts₂ i))
      | inr c =>
        cases n with
        | zero =>
          simpa only [replaceConst_impOfFin, BoundedFormula.impOfFin_zero, replaceConst,
            Term.bdEqual, replaceConstTerm] using
            IsLogicalAxiom.eqRefl (match f c with
              | none => (&0 : L[[β]].Term (Empty ⊕ Fin (_ + 1))) | some b => (L.con b).term)
        | succ _ => exact c.elim
    | @eqRel n R ts₁ ts₂ =>
      cases R with
      | inl R =>
        simpa only [replaceConst_impOfFin, replaceConst, Term.bdEqual] using
          IsLogicalAxiom.eqRel (Sum.inl R : L[[β]].Relations n)
            (fun i ↦ replaceConstTerm f (ts₁ i)) (fun i ↦ replaceConstTerm f (ts₂ i))
      | inr R => exact R.elim
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => rw [replaceConst_weakenLast]; exact .weaken ih

private lemma isSyntacticallyConsistent_withConstants {L : Language.{u, v}} {α : Type (max u v)}
    {T : L.Theory} (h : IsSyntacticallyConsistent T) :
    IsSyntacticallyConsistent ((L.lhomWithConstants α).onTheory T) := by
  let f : α → Option PEmpty.{max u v + 1} := fun _ ↦ none
  let drop : L[[PEmpty.{max u v + 1}]] →ᴸ L :=
    { onFunction := fun {n} fn ↦ match n, fn with
        | _, .inl fn => fn | 0, .inr c => c.elim | _ + 1, .inr fn => fn.elim
      onRelation := fun {_} R ↦ match R with | .inl R => R | .inr R => R.elim }
  have hterm : ∀ {k} (t : L.Term (Empty ⊕ Fin k)),
      replaceConstTerm f ((L.lhomWithConstants α).onTerm t) =
        ((L.lhomWithConstants PEmpty.{max u v + 1}).onTerm t).subst
          (Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦ &(Fin.succ i))) := fun t ↦ by
    induction t with
    | var x => cases x with | inl e => exact e.elim | inr _ => rfl
    | func _ _ ih =>
      simp only [LHom.onTerm, lhomWithConstants_onFunction, replaceConstTerm, Term.subst, ih]; rfl
  have hform : ∀ {k} (φ : L.BoundedFormula Empty k),
      replaceConst f ((L.lhomWithConstants α).onBoundedFormula φ) =
        substBound ((L.lhomWithConstants PEmpty.{max u v + 1}).onBoundedFormula φ)
          (fun i : Fin k ↦ &(Fin.succ i)) := fun φ ↦ by
    induction φ with
    | falsum => rfl
    | equal _ _ => simp only [LHom.onBoundedFormula, Term.bdEqual, replaceConst,
        BoundedFormula.substBound_equal, hterm]
    | rel _ _ => simp only [LHom.onBoundedFormula, lhomWithConstants_onRelation,
        Relations.boundedFormula, replaceConst, Function.comp_def, hterm]; rfl
    | imp _ _ ih₁ ih₂ => simp only [LHom.onBoundedFormula, replaceConst,
        BoundedFormula.substBound_imp, ih₁, ih₂]
    | @all _ _ ih =>
      simp only [LHom.onBoundedFormula, replaceConst, BoundedFormula.substBound_all, ih]
      congr 2; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
  intro hbot
  have hp1 : HilbertProves ((L.lhomWithConstants PEmpty.{max u v + 1}).onTheory T)
      (⊥ : L[[PEmpty.{max u v + 1}]].BoundedFormula Empty 1) :=
    hilbertProves_replaceConst f (fun σ hσ ↦ by
      rcases hσ with ⟨τ, hτ, rfl⟩
      have heq : replaceConst f ((L.lhomWithConstants α).onSentence τ) =
          BoundedFormula.weakenLast ((L.lhomWithConstants PEmpty.{max u v + 1}).onSentence τ) := by
        rw [LHom.onSentence, LHom.onFormula, hform, BoundedFormula.weakenLast_def]
        congr 1; funext i; exact Fin.elim0 i
      rw [heq]; exact .weaken (.ax ⟨τ, hτ, rfl⟩)) hbot
  have hsub : drop.onTheory ((L.lhomWithConstants PEmpty.{max u v + 1}).onTheory T) ⊆ T := by
    rintro σ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    have hcomp : drop.comp (L.lhomWithConstants PEmpty.{max u v + 1}) = LHom.id L := by
      apply LHom.funext <;> rfl
    change drop.onBoundedFormula ((L.lhomWithConstants PEmpty.{max u v + 1}).onBoundedFormula τ) ∈ T
    rw [onBoundedFormula_comp, hcomp, LHom.id_onBoundedFormula]; exact hτ
  exact h (.mp (.logicAx (.allNonempty ⊥)) (.gen ((hp1.onLHom drop).mono hsub)))

private def ConstNotInTerm {L : Language.{u, v}} {α : Type (max u v)} (c₀ : α) {k : ℕ} :
    L[[α]].Term (Empty ⊕ Fin k) → Prop
  | .var _ => True
  | .func (.inl _) ts => ∀ j, ConstNotInTerm c₀ (ts j)
  | @Term.func _ _ 0 (.inr c) _ => c ≠ c₀
  | @Term.func _ _ (_ + 1) (.inr fn) _ => fn.elim

private def ConstNotIn {L : Language.{u, v}} {α : Type (max u v)} (c₀ : α) :
    ∀ {k : ℕ}, L[[α]].BoundedFormula Empty k → Prop
  | _, .falsum => True
  | _, .equal t₁ t₂ => ConstNotInTerm c₀ t₁ ∧ ConstNotInTerm c₀ t₂
  | _, .rel _ ts => ∀ j, ConstNotInTerm c₀ (ts j)
  | _, .imp φ₁ φ₂ => ConstNotIn c₀ φ₁ ∧ ConstNotIn c₀ φ₂
  | _, .all φ => ConstNotIn c₀ φ

private lemma constNotInTerm_subst {L : Language.{u, v}} {α : Type (max u v)} {c₀ : α} {n m : ℕ}
    {t : L[[α]].Term (Empty ⊕ Fin n)} {σ : Fin n → L[[α]].Term (Empty ⊕ Fin m)}
    (ht : ConstNotInTerm c₀ t) (hσ : ∀ i, ConstNotInTerm c₀ (σ i)) :
    ConstNotInTerm c₀ (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr i => exact hσ i
  | @func l fn _ ih =>
    cases l with
    | zero => cases fn with | inl _ => exact fun r ↦ Fin.elim0 r | inr _ => exact ht
    | succ _ => cases fn with | inl _ => exact fun r ↦ ih r (ht r) | inr fn => exact fn.elim

private lemma constNotIn_substBound {L : Language.{u, v}} {α : Type (max u v)} {c₀ : α} {n m : ℕ}
    {φ : L[[α]].BoundedFormula Empty n} {σ : Fin n → L[[α]].Term (Empty ⊕ Fin m)}
    (hφ : ConstNotIn c₀ φ) (hσ : ∀ i, ConstNotInTerm c₀ (σ i)) :
    ConstNotIn c₀ (substBound φ σ) := by
  induction φ generalizing m with
  | falsum => trivial
  | equal _ _ => exact ⟨constNotInTerm_subst hφ.1 hσ, constNotInTerm_subst hφ.2 hσ⟩
  | rel _ _ => exact fun r ↦ constNotInTerm_subst (hφ r) hσ
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 hσ, ih₂ hφ.2 hσ⟩
  | @all _ _ ih =>
    refine ih hφ (fun i ↦ Fin.lastCases (by simp [ConstNotInTerm]) (fun j ↦ ?_) i)
    have hrel : (σ j).relabel (Sum.map id Fin.castSucc) =
        (σ j).subst (Sum.elim (Term.var ∘ Sum.inl) (fun r ↦ &(Fin.castSucc r))) := by
      rw [BoundedFormula.term_relabel_eq_subst]; congr 1; funext x; cases x <;> rfl
    simpa [Fin.snoc_castSucc, hrel] using
      constNotInTerm_subst (σ := fun r ↦ &(Fin.castSucc r)) (hσ j) (fun _ ↦ trivial)

private lemma isSyntacticallyConsistent_insert_henkin {L : Language.{u, v}} {α : Type (max u v)}
    {T : L[[α]].Theory} {c₀ : α} {φ : L[[α]].BoundedFormula Empty 1}
    (hcons : IsSyntacticallyConsistent T) (hT : ∀ σ ∈ T, ConstNotIn c₀ σ)
    (hφ : ConstNotIn c₀ φ) :
    IsSyntacticallyConsistent
      (insert ((∃' φ) ⟹ BoundedFormula.substLast φ (L.con c₀).term) T) := by
  classical
  let f : α → Option α := fun c ↦ if c = c₀ then none else some c
  have hterm : ∀ {k} {t : L[[α]].Term (Empty ⊕ Fin k)}, ConstNotInTerm c₀ t →
      replaceConstTerm f t =
        t.subst (Sum.elim (Term.var ∘ Sum.inl) (fun i : Fin k ↦ &(Fin.succ i))) := fun ht ↦ by
    induction ‹L[[α]].Term _› with
    | var x => cases x with | inl e => exact e.elim | inr _ => rfl
    | @func n fn _ ih =>
      cases n with
      | zero =>
        cases fn with
        | inl _ => simp only [replaceConstTerm, Term.subst]; congr 1; funext i; exact Fin.elim0 i
        | inr c =>
          have hfc : f c = some c := ite_eq_right_iff.mpr fun h ↦ (ht h).elim
          simp only [replaceConstTerm, hfc, Language.con, Constants.term, Term.subst]
          congr 1; funext i; exact Fin.elim0 i
      | succ _ =>
        cases fn with
        | inl _ => simp only [replaceConstTerm, Term.subst]; congr 1; funext i; exact ih i (ht i)
        | inr fn => exact fn.elim
  have hform : ∀ {k} {ψ : L[[α]].BoundedFormula Empty k}, ConstNotIn c₀ ψ →
      replaceConst f ψ = substBound ψ (fun i : Fin k ↦ &(Fin.succ i)) := fun hψ ↦ by
    induction ‹L[[α]].BoundedFormula Empty _› with
    | falsum => rfl
    | equal _ _ => simp only [replaceConst, BoundedFormula.substBound_equal, hterm hψ.1, hterm hψ.2]
    | rel R _ =>
      rw [BoundedFormula.substBound_rel]
      cases R with
      | inl R => simp only [replaceConst]; congr 1; funext j; exact hterm (hψ j)
      | inr R => exact R.elim
    | imp _ _ ih₁ ih₂ => simp only [replaceConst, BoundedFormula.substBound_imp, ih₁ hψ.1, ih₂ hψ.2]
    | @all _ _ ih =>
      simp only [replaceConst, BoundedFormula.substBound_all, ih hψ]; congr 2; funext i
      exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
  intro hbot
  have helim : HilbertProves T
      (replaceConst f (((∃' φ) ⟹ BoundedFormula.substLast φ (L.con c₀).term) ⟹ ⊥)) :=
    hilbertProves_replaceConst f (fun σ hσ ↦ by
      have h0 : replaceConst f σ = BoundedFormula.weakenLast σ := by
        rw [hform (hT σ hσ), BoundedFormula.weakenLast_def]; congr 1; funext i; exact Fin.elim0 i
      rw [h0]; exact .weaken (.ax hσ)) (HilbertProves.deduction hbot)
  have hsub : replaceConst f (BoundedFormula.substLast φ (L.con c₀).term) = φ := by
    rw [replaceConst_substLast, hform hφ, BoundedFormula.substLast_def,
      BoundedFormula.substBound_substBound]
    have hc0 : replaceConstTerm f ((L.con c₀).term : L[[α]].Term (Empty ⊕ Fin 0)) = &0 := by
      simp [Language.con, Constants.term, replaceConstTerm, f]
    rw [hc0]
    have hfun : (fun i : Fin 1 ↦ (&(Fin.succ i) : L[[α]].Term (Empty ⊕ Fin 2)).subst
        (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun j : Fin 1 ↦ &j) (&0)))) =
        (fun i : Fin 1 ↦ Term.var (.inr i)) := by
      funext i; obtain ⟨i, hi⟩ := i; have : i = 0 := Nat.lt_one_iff.mp hi; subst this; rfl
    rw [hfun, BoundedFormula.substBound_id]
  have hexNot : ConstNotIn c₀ (∃' φ) := ⟨⟨hφ, trivial⟩, trivial⟩
  have hex : replaceConst f (∃' φ) = BoundedFormula.weakenLast (∃' φ) := by
    rw [hform hexNot, BoundedFormula.weakenLast_def]; congr 1; funext i; exact Fin.elim0 i
  have hstep : HilbertProves T ((BoundedFormula.weakenLast (∃' φ) ⟹ φ) ⟹ ⊥) := by
    change HilbertProves T ((replaceConst f (∃' φ) ⟹
      replaceConst f (BoundedFormula.substLast φ (L.con c₀).term)) ⟹ ⊥) at helim
    rwa [hex, hsub] at helim
  have hnφ : HilbertProves T (∼φ) :=
    HilbertProves.imp_trans (.logicAx (.propK φ (BoundedFormula.weakenLast (∃' φ)))) hstep
  have hexw : HilbertProves T (BoundedFormula.weakenLast (∃' φ)) :=
    HilbertProves.not_not_elim
      (HilbertProves.imp_trans (.mp (HilbertProves.syllogism _ ⊥ φ) (HilbertProves.efq φ)) hstep)
  exact hcons (.mp (.logicAx (.allNonempty ⊥)) (.gen (.mp hexw (.weaken (.gen hnφ)))))

/-! #### 5.2 Iterated Henkin Constants and Witness Theory -/

private def StageConst (L : Language.{u, v}) : ℕ → Type (max u v)
  | 0 => PUnit.{max u v + 1}
  | n + 1 => StageConst L n ⊕ (L[[StageConst L n]]).BoundedFormula Empty 1

private abbrev AllHenkinConst (L : Language.{u, v}) : Type (max u v) :=
  PUnit.{max u v + 1} ⊕ Σ n : ℕ, (L[[StageConst L n]]).BoundedFormula Empty 1

private def toAllConst (L : Language.{u, v}) : ∀ n : ℕ, StageConst L n → AllHenkinConst L
  | 0, u => Sum.inl u
  | n + 1, Sum.inl c => toAllConst L n c
  | n + 1, Sum.inr φ => Sum.inr ⟨n, φ⟩

private def constRank {L : Language.{u, v}} : AllHenkinConst L → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨n, _⟩ => n + 1

private lemma constRank_toAllConst_le {L : Language.{u, v}} :
    ∀ (n : ℕ) (c : StageConst L n), constRank (toAllConst L n c) ≤ n
  | 0, _ => le_rfl
  | n + 1, Sum.inl c => (constRank_toAllConst_le n c).trans (Nat.le_succ n)
  | _ + 1, Sum.inr _ => le_rfl

private def stageCastAdd (L : Language.{u, v}) (m : ℕ) :
    ∀ d : ℕ, StageConst L m → StageConst L (m + d)
  | 0, c => c
  | d + 1, c => Sum.inl (stageCastAdd L m d c)

private lemma toAllConst_stageCastAdd (L : Language.{u, v}) (m : ℕ) :
    ∀ (d : ℕ) (c : StageConst L m), toAllConst L (m + d) (stageCastAdd L m d c) = toAllConst L m c
  | 0, _ => rfl
  | d + 1, c => toAllConst_stageCastAdd L m d c

private def stageCast (L : Language.{u, v}) {m n : ℕ} (h : m ≤ n) (c : StageConst L m) :
    StageConst L n := Nat.add_sub_of_le h ▸ stageCastAdd L m (n - m) c

private lemma toAllConst_stageCast (L : Language.{u, v}) {m n : ℕ} (h : m ≤ n)
    (c : StageConst L m) : toAllConst L n (stageCast L h c) = toAllConst L m c := by
  have haux : ∀ (d : ℕ) (heq : m + d = n),
      toAllConst L n (heq ▸ stageCastAdd L m d c) = toAllConst L m c := by
    intro d heq; subst heq; exact toAllConst_stageCastAdd L m d c
  exact haux (n - m) (Nat.add_sub_of_le h)

private def constantsMapHom (L : Language.{u, v}) {α β : Type (max u v)} (f : α → β) :
    L[[α]] →ᴸ L[[β]] := (LHom.id L).sumMap (LHom.constantsOnMap f)

private lemma constantsMapHom_comp (L : Language.{u, v}) {α β γ : Type (max u v)}
    (g : β → γ) (f : α → β) :
    (constantsMapHom L g).comp (constantsMapHom L f) = constantsMapHom L (g ∘ f) := by
  apply LHom.funext
  · funext n s; cases s with
    | inl _ => rfl | inr s => cases n with | zero => rfl | succ _ => exact s.elim
  · funext _ s; cases s with | inl _ => rfl | inr s => exact s.elim

private def toAllHom (L : Language.{u, v}) (n : ℕ) :
    L[[StageConst L n]] →ᴸ L[[AllHenkinConst L]] := constantsMapHom L (toAllConst L n)

private lemma toAllHom_comp_stageCast (L : Language.{u, v}) {m n : ℕ} (h : m ≤ n) :
    (toAllHom L n).comp (constantsMapHom L (stageCast L h)) = toAllHom L m := by
  rw [toAllHom, toAllHom, constantsMapHom_comp,
    show toAllConst L n ∘ stageCast L h = toAllConst L m from funext (toAllConst_stageCast L h)]

private lemma constNotIn_toAllHom {L : Language.{u, v}} {m : ℕ} {c₀ : AllHenkinConst L}
    (hc : m < constRank c₀) {k : ℕ} (φ : L[[StageConst L m]].BoundedFormula Empty k) :
    ConstNotIn c₀ ((toAllHom L m).onBoundedFormula φ) := by
  have hterm : ∀ {l} (t : L[[StageConst L m]].Term (Empty ⊕ Fin l)),
      ConstNotInTerm c₀ ((toAllHom L m).onTerm t) := fun t ↦ by
    induction t with
    | var _ => trivial
    | @func a fn _ ih =>
      cases a with
      | zero => cases fn with
        | inl _ => exact fun j ↦ Fin.elim0 j
        | inr c =>
          change toAllConst L m c ≠ c₀; intro heq
          have := constRank_toAllConst_le m c; rw [heq] at this; omega
      | succ _ => cases fn with | inl _ => exact fun j ↦ ih j | inr fn => exact fn.elim
  induction φ with
  | falsum => trivial | equal _ _ => exact ⟨hterm _, hterm _⟩ | rel _ _ => exact fun _ ↦ hterm _
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | all _ ih => exact ih

private lemma constNotIn_lhomWithConstants {L : Language.{u, v}} {α : Type (max u v)} (c₀ : α)
    {k : ℕ} (φ : L.BoundedFormula Empty k) :
    ConstNotIn c₀ ((L.lhomWithConstants α).onBoundedFormula φ) := by
  have hterm : ∀ {l} (t : L.Term (Empty ⊕ Fin l)),
      ConstNotInTerm c₀ ((L.lhomWithConstants α).onTerm t) := fun t ↦ by
    induction t with | var _ => trivial | func _ _ ih => exact fun j ↦ ih j
  induction φ with
  | falsum => trivial | equal _ _ => exact ⟨hterm _, hterm _⟩ | rel _ _ => exact fun _ ↦ hterm _
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | all _ ih => exact ih

private lemma exists_stage_term {L : Language.{u, v}} {k : ℕ}
    (t : L[[AllHenkinConst L]].Term (Empty ⊕ Fin k)) :
    ∃ (n : ℕ) (t₀ : L[[StageConst L n]].Term (Empty ⊕ Fin k)), (toAllHom L n).onTerm t₀ = t := by
  induction t with
  | var x => exact ⟨0, Term.var x, rfl⟩
  | @func l fn ts ih =>
    cases fn with
    | inl fn =>
      choose ns ts₀ hts using ih; let N := Finset.sup Finset.univ ns
      refine ⟨N, Term.func (Sum.inl fn) (fun i ↦
        (constantsMapHom L (stageCast L (Finset.le_sup (Finset.mem_univ i)))).onTerm (ts₀ i)), ?_⟩
      change Term.func (Sum.inl fn) (fun i ↦ (toAllHom L N).onTerm
        ((constantsMapHom L (stageCast L (Finset.le_sup (Finset.mem_univ i)))).onTerm (ts₀ i))) = _
      congr 1; funext i; rw [onTerm_comp, toAllHom_comp_stageCast]; exact hts i
    | inr c =>
      cases l with
      | zero =>
        rcases c with u | ⟨m, φ⟩
        · exact ⟨0, (L.con u).term, by
            simp only [Language.con, Constants.term, LHom.onTerm, toAllHom, constantsMapHom,
              LHom.constantsOnMap, toAllConst]; congr 1; funext i; exact Fin.elim0 i⟩
        · exact ⟨m + 1, (L.con (Sum.inr φ : StageConst L (m + 1))).term, by
            simp only [Language.con, Constants.term, LHom.onTerm, toAllHom, constantsMapHom,
              LHom.constantsOnMap]; congr 1; funext i; exact Fin.elim0 i⟩
      | succ _ => exact c.elim

private lemma exists_stage_boundedFormula {L : Language.{u, v}} {k : ℕ}
    (φ : L[[AllHenkinConst L]].BoundedFormula Empty k) :
    ∃ (n : ℕ) (φ₀ : L[[StageConst L n]].BoundedFormula Empty k),
      (toAllHom L n).onBoundedFormula φ₀ = φ := by
  induction φ with
  | falsum => exact ⟨0, .falsum, rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨n₁, s₁, hs₁⟩ := exists_stage_term t₁; obtain ⟨n₂, s₂, hs₂⟩ := exists_stage_term t₂
    refine ⟨max n₁ n₂, .equal ((constantsMapHom L (stageCast L (le_max_left n₁ n₂))).onTerm s₁)
      ((constantsMapHom L (stageCast L (le_max_right n₁ n₂))).onTerm s₂), ?_⟩
    simp only [LHom.onBoundedFormula, Term.bdEqual, onTerm_comp, toAllHom_comp_stageCast, hs₁, hs₂]
  | rel R ts =>
    rcases R with R | R
    · choose ns ts₀ hts using fun i ↦ exists_stage_term (ts i); let N := Finset.sup Finset.univ ns
      refine ⟨N, .rel (Sum.inl R) (fun i ↦
        (constantsMapHom L (stageCast L (Finset.le_sup (Finset.mem_univ i)))).onTerm (ts₀ i)), ?_⟩
      simp only [LHom.onBoundedFormula, Relations.boundedFormula, Function.comp_def, onTerm_comp,
        toAllHom_comp_stageCast, hts]; rfl
    · exact R.elim
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨n₁, ψ₁, hψ₁⟩ := ih₁; obtain ⟨n₂, ψ₂, hψ₂⟩ := ih₂
    refine ⟨max n₁ n₂,
      ((constantsMapHom L (stageCast L (le_max_left n₁ n₂))).onBoundedFormula ψ₁) ⟹
      ((constantsMapHom L (stageCast L (le_max_right n₁ n₂))).onBoundedFormula ψ₂), ?_⟩
    simp only [LHom.onBoundedFormula, onBoundedFormula_comp, toAllHom_comp_stageCast, hψ₁, hψ₂]
  | all _ ih => obtain ⟨n, ψ, hψ⟩ := ih; exact ⟨n, ∀' ψ, by simp only [LHom.onBoundedFormula, hψ]⟩

private def henkinAxiom {L : Language.{u, v}}
    (p : Σ n : ℕ, L[[StageConst L n]].BoundedFormula Empty 1) : L[[AllHenkinConst L]].Sentence :=
  (∃' ((toAllHom L p.1).onBoundedFormula p.2)) ⟹
    BoundedFormula.substLast ((toAllHom L p.1).onBoundedFormula p.2) (L.con (Sum.inr p)).term

private def henkinTheory {L : Language.{u, v}} (T : L.Theory) : L[[AllHenkinConst L]].Theory :=
  (L.lhomWithConstants (AllHenkinConst L)).onTheory T ∪ Set.range (henkinAxiom (L := L))

private lemma isSyntacticallyConsistent_henkinTheory {L : Language.{u, v}} {T : L.Theory}
    (h : IsSyntacticallyConsistent T) : IsSyntacticallyConsistent (henkinTheory T) := by
  classical
  let T₀ : L[[AllHenkinConst L]].Theory := (L.lhomWithConstants (AllHenkinConst L)).onTheory T
  have hfin : ∀ (S : Finset (Σ n : ℕ, L[[StageConst L n]].BoundedFormula Empty 1)),
      IsSyntacticallyConsistent (T₀ ∪ henkinAxiom '' (S : Set _)) := fun S ↦ by
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simpa only [Finset.coe_empty, Set.image_empty, Set.union_empty] using
          isSyntacticallyConsistent_withConstants (α := AllHenkinConst L) h
      · obtain ⟨p₀, hp₀S, hp₀max⟩ := Finset.exists_max_image S Sigma.fst hne
        let S' := S.erase p₀
        have hcons' := ih S'.card (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hp₀S) S' rfl
        have hEq : T₀ ∪ henkinAxiom '' (S : Set _) =
            insert (henkinAxiom p₀) (T₀ ∪ henkinAxiom '' (S' : Set _)) := by
          rw [← Finset.insert_erase hp₀S, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
        rw [hEq]
        refine isSyntacticallyConsistent_insert_henkin hcons' (fun σ hσ ↦ ?_)
          (constNotIn_toAllHom (by simp [constRank]) p₀.2)
        rcases hσ with ⟨τ, _, rfl⟩ | ⟨q, hqS', rfl⟩
        · exact constNotIn_lhomWithConstants _ τ
        · have hne_q : q ≠ p₀ := (Finset.mem_erase.mp hqS').1
          have hle_q : q.1 ≤ p₀.1 := hp₀max q (Finset.mem_erase.mp hqS').2
          have hφq := constNotIn_toAllHom (c₀ := Sum.inr p₀) (by simp [constRank]; omega) q.2
          refine ⟨⟨⟨hφq, trivial⟩, trivial⟩,
            constNotIn_substBound hφq (fun i ↦ Fin.lastCases ?_ (fun j ↦ Fin.elim0 j) i)⟩
          change (Sum.inr q : AllHenkinConst L) ≠ Sum.inr p₀
          exact fun heq ↦ hne_q (Sum.inr.inj heq)
  intro hbot
  obtain ⟨Δ, hΔsub, hΔbot⟩ := hilbertProves_iff_exists_finset_subset.mp hbot
  let S : Finset (Σ n : ℕ, L[[StageConst L n]].BoundedFormula Empty 1) :=
    Δ.biUnion fun σ ↦ if hmem : ∃ p, henkinAxiom p = σ then {hmem.choose} else ∅
  refine hfin S (hΔbot.mono fun σ hσΔ ↦ ?_)
  rcases hΔsub hσΔ with hT | ⟨p, rfl⟩
  · exact Or.inl hT
  · have hex : ∃ q, henkinAxiom q = henkinAxiom p := ⟨p, rfl⟩
    exact Or.inr ⟨hex.choose, Finset.mem_biUnion.mpr ⟨_, hσΔ, by simp [hex]⟩, hex.choose_spec⟩

/-! #### 5.3 Maximal Consistent Extension via Zorn's Lemma and Term Quotient Model -/

private lemma exists_maximal_consistent_extension {L₁ : Language.{u, v}} {T₁ : L₁.Theory}
    (h : IsSyntacticallyConsistent T₁) :
    ∃ M : L₁.Theory, T₁ ⊆ M ∧ IsSyntacticallyConsistent M ∧
      ∀ σ : L₁.Sentence, σ ∈ M ∨ ∼σ ∈ M := by
  let S : Set L₁.Theory := {U | T₁ ⊆ U ∧ IsSyntacticallyConsistent U}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ U ∈ c, U ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun U hU ↦ Set.subset_sUnion_of_mem hU⟩
    · obtain ⟨U₀, hU₀⟩ := hne; exact (hcS hU₀).1.trans (Set.subset_sUnion_of_mem hU₀)
    · intro hbot
      obtain ⟨Δ, hΔsub, hΔbot⟩ := hilbertProves_iff_exists_finset_subset.mp hbot
      have hexU : ∀ (F : Finset L₁.Sentence), (F : L₁.Theory) ⊆ ⋃₀ c →
          ∃ U ∈ c, (F : L₁.Theory) ⊆ U := by
        classical
        intro F; induction F using Finset.induction with
        | empty => intro _; obtain ⟨U₀, hU₀⟩ := hne; exact ⟨U₀, hU₀, by simp⟩
        | @insert σ s _ ih =>
          intro hsub
          obtain ⟨U₁, hU₁, hσU₁⟩ :=
            Set.mem_sUnion.mp (hsub (Finset.mem_coe.mpr (Finset.mem_insert_self σ s)))
          obtain ⟨U₂, hU₂, hsU₂⟩ :=
            ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert σ s)) hsub)
          rcases hch.total hU₁ hU₂ with h12 | h21
          · exact ⟨U₂, hU₂, by rw [Finset.coe_insert]; exact Set.insert_subset (h12 hσU₁) hsU₂⟩
          · exact ⟨U₁, hU₁, by
              rw [Finset.coe_insert]; exact Set.insert_subset hσU₁ (hsU₂.trans h21)⟩
      obtain ⟨U, hUc, hΔU⟩ := hexU Δ hΔsub
      exact (hcS hUc).2 (hΔbot.mono hΔU)
  obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty S hchain T₁ ⟨Set.Subset.rfl, h⟩
  refine ⟨M, hMmax.prop.1, hMmax.prop.2, fun σ ↦ ?_⟩
  by_cases hσ : IsSyntacticallyConsistent (insert σ M)
  · exact Or.inl ((hMmax.le_of_ge ⟨hMmax.prop.1.trans (Set.subset_insert σ M), hσ⟩
      (Set.subset_insert σ M)) (Set.mem_insert σ M))
  · have hcons_not : IsSyntacticallyConsistent (insert (∼σ) M) := fun hbot ↦
      hMmax.prop.2 (.mp (HilbertProves.deduction hbot)
        (HilbertProves.deduction (Classical.not_not.mp hσ)))
    exact Or.inr ((hMmax.le_of_ge ⟨hMmax.prop.1.trans (Set.subset_insert (∼σ) M), hcons_not⟩
      (Set.subset_insert (∼σ) M)) (Set.mem_insert (∼σ) M))

private lemma closedTerm_relabel_subst {L₁ : Language.{u, v}} (t s : L₁.Term (Empty ⊕ Fin 0)) :
    (t.relabel (Sum.map id (Fin.castSucc : Fin 0 → Fin 1))).subst
      (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun i : Fin 0 ↦ &i) s)) = t := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr i => exact Fin.elim0 i
  | func _ _ ih => simp only [Term.relabel, Term.subst, ih]

/-- **Gödel's Completeness Theorem (satisfiability form)**: a first-order theory `T` over an
arbitrary language `L` is syntactically consistent if and only if it is satisfiable. -/
theorem isSyntacticallyConsistent_iff_isSatisfiable {L : Language.{u, v}} {T : L.Theory} :
    IsSyntacticallyConsistent T ↔ T.IsSatisfiable := by
  refine ⟨fun hcons ↦ ?_, IsSatisfiable.isSyntacticallyConsistent⟩
  let L_H := L[[AllHenkinConst L]]
  obtain ⟨M, hHM, hMcons, hMcomp⟩ :=
    exists_maximal_consistent_extension (isSyntacticallyConsistent_henkinTheory hcons)
  have hMclosed : ∀ {σ : L_H.Sentence}, HilbertProves M σ → σ ∈ M := fun {σ} h ↦
    (hMcomp σ).resolve_right fun hnσ ↦ hMcons (.mp (.ax hnσ) h)
  have hMimp : ∀ {σ τ : L_H.Sentence}, (σ ⟹ τ) ∈ M ↔ (σ ∈ M → τ ∈ M) := fun {σ τ} ↦
    ⟨fun h hσ ↦ hMclosed (.mp (.ax h) (.ax hσ)), fun h ↦ by
      rcases hMcomp σ with hσ | hnσ
      · exact hMclosed (.mp (.logicAx (.propK τ σ)) (.ax (h hσ)))
      · exact hMclosed (HilbertProves.imp_trans (.ax hnσ) (HilbertProves.efq τ))⟩
  have hMall : ∀ {φ : L_H.BoundedFormula Empty 1},
      (∀' φ) ∈ M ↔ ∀ t : L_H.Term (Empty ⊕ Fin 0), BoundedFormula.substLast φ t ∈ M := fun {φ} ↦
    ⟨fun hall t ↦ hMclosed (HilbertProves.all_inst t (.ax hall)), fun hall ↦ by
      rcases hMcomp (∀' φ) with h1 | hnot
      · exact h1
      · have hex : (∃' ∼φ) ∈ M := hMclosed (.mp (HilbertProves.contrapose
          (.mp (.logicAx (.allDist (∼∼φ) φ)) (.gen (.logicAx (.propDN φ))))) (.ax hnot))
        obtain ⟨n, φ₀, hφ₀⟩ := exists_stage_boundedFormula (∼φ)
        have hwit : ((∃' ∼φ) ⟹
            BoundedFormula.substLast (∼φ) (L.con (Sum.inr ⟨n, φ₀⟩)).term) ∈ M :=
          hHM (Or.inr ⟨⟨n, φ₀⟩, by simp only [henkinAxiom, hφ₀]⟩)
        have hnc : (∼(BoundedFormula.substLast φ (L.con (Sum.inr ⟨n, φ₀⟩)).term)) ∈ M :=
          hMclosed (.mp (.ax hwit) (.ax hex))
        have hmem := hall (L.con (Sum.inr ⟨n, φ₀⟩)).term
        exact (hMcons (.mp (.ax hnc) (.ax hmem))).elim⟩
  let ClosedTerm := L_H.Term (Empty ⊕ Fin 0)
  let termSetoid : Setoid ClosedTerm :=
    { r := fun t₁ t₂ ↦ (t₁ =' t₂) ∈ M
      iseqv :=
        { refl := fun t ↦ hMclosed (.logicAx (.eqRefl t))
          symm := fun h ↦ hMclosed (.mp (.logicAx (.eqSymm _ _)) (.ax h))
          trans := fun h₁ h₂ ↦
            hMclosed (.mp (.mp (.logicAx (.eqTrans _ _ _)) (.ax h₁)) (.ax h₂)) } }
  let termPre : L_H.Prestructure termSetoid :=
    { toStructure :=
        { funMap := fun f ts ↦ Term.func f ts
          RelMap := fun R ts ↦ _root_.FirstOrder.Language.BoundedFormula.rel R ts ∈ M }
      fun_equiv := fun {n} {f} x y hxy ↦
        hMclosed (HilbertProves.mp_impOfFin (.logicAx (.eqFunc f x y)) (fun i ↦ .ax (hxy i)))
      rel_equiv := fun {n} {R} x y hxy ↦ propext
        ⟨fun hx ↦ hMclosed (.mp (HilbertProves.mp_impOfFin (.logicAx (.eqRel R x y))
            (fun i ↦ .ax (hxy i))) (.ax hx)),
         fun hy ↦ hMclosed (.mp (HilbertProves.mp_impOfFin (.logicAx (.eqRel R y x))
            (fun i ↦ .mp (.logicAx (.eqSymm _ _)) (.ax (hxy i)))) (.ax hy))⟩ }
  let TermModel := Quotient termSetoid
  let : L_H.Structure TermModel := @quotientStructure L_H ClosedTerm termSetoid termPre
  have : Nonempty TermModel := ⟨⟦(L.con (Sum.inl PUnit.unit : AllHenkinConst L)).term⟧⟩
  have htermEval : ∀ {k : ℕ} (t : L_H.Term (Empty ⊕ Fin k)) (ts : Fin k → ClosedTerm),
      t.realize (Sum.elim Empty.elim (fun i ↦ (⟦ts i⟧ : TermModel))) =
        ⟦t.subst (Sum.elim (Term.var ∘ Sum.inl) ts)⟧ := fun t ts ↦ by
    induction t with
    | var x => cases x with | inl e => exact e.elim | inr _ => rfl
    | func f _ ih => simp only [Term.realize_func, ih, Term.subst]; exact funMap_quotient_mk' _ f _
  have htruth : ∀ {k : ℕ} (φ : L_H.BoundedFormula Empty k) (ts : Fin k → ClosedTerm),
      φ.Realize Empty.elim (fun i ↦ (⟦ts i⟧ : TermModel)) ↔ substBound φ ts ∈ M := by
    open _root_.FirstOrder.Language.BoundedFormula (Realize) in
    intro k φ
    induction φ with
    | falsum => intro _; exact ⟨False.elim, fun hbot ↦ hMcons (.ax hbot)⟩
    | equal _ _ =>
      intro ts; simp only [Realize, BoundedFormula.substBound_equal, htermEval]
      exact Quotient.eq (r := termSetoid)
    | rel R _ =>
      intro ts; simp only [Realize, BoundedFormula.substBound_rel, htermEval]
      exact relMap_quotient_mk' termSetoid R _
    | imp _ _ ih₁ ih₂ =>
      intro ts; simp only [Realize, BoundedFormula.substBound_imp, ih₁, ih₂, hMimp]
    | @all k φ ih =>
      intro ts
      have hsub : ∀ s : ClosedTerm, BoundedFormula.substLast (substBound φ
          (Fin.snoc (fun i : Fin k ↦ (ts i).relabel (Sum.map id Fin.castSucc))
            (&(Fin.last 0)))) s = substBound φ (Fin.snoc ts s) := fun s ↦ by
        rw [BoundedFormula.substLast_def, BoundedFormula.substBound_substBound]; congr 1; funext i
        refine Fin.lastCases
          (by simp only [Fin.snoc_last, Term.subst, Function.comp_apply, Sum.elim_inr])
          (fun j ↦ ?_) i
        simpa only [Fin.snoc_castSucc] using closedTerm_relabel_subst (ts j) s
      have hsnoc : ∀ s : ClosedTerm,
          (fun i : Fin (k + 1) ↦ (⟦(Fin.snoc ts s : Fin (k + 1) → ClosedTerm) i⟧ : TermModel)) =
            Fin.snoc (fun i ↦ (⟦ts i⟧ : TermModel)) (⟦s⟧ : TermModel) := fun s ↦ by
        funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
      simp only [Realize, BoundedFormula.substBound_all, hMall]
      refine ⟨fun hall s ↦ ?_, fun hall x ↦ Quotient.inductionOn x fun s ↦ ?_⟩
      · rw [hsub s]; exact (ih (Fin.snoc ts s)).mp (by rw [hsnoc s]; exact hall ⟦s⟧)
      · rw [← hsnoc s]; exact (ih (Fin.snoc ts s)).mpr (by rw [← hsub s]; exact hall s)
  have hMod : TermModel ⊨ (L.lhomWithConstants (AllHenkinConst L)).onTheory T := by
    rw [_root_.FirstOrder.Language.Theory.model_iff]; intro σ hσ
    have h0 := (htruth σ (finZeroElim : Fin 0 → ClosedTerm)).mpr (by
      have hid : substBound σ (finZeroElim : Fin 0 → ClosedTerm) = σ := by
        simp [Subsingleton.elim (finZeroElim : Fin 0 → ClosedTerm) (fun i : Fin 0 ↦ &i)]
      rw [hid]; exact hHM (Or.inl hσ))
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → TermModel) Empty.elim,
      Subsingleton.elim (default : Fin 0 → TermModel)
        (fun i ↦ (⟦(finZeroElim : Fin 0 → ClosedTerm) i⟧ : TermModel))] using h0
  exact _root_.FirstOrder.Language.Theory.isSatisfiable_of_isSatisfiable_onTheory
    (L.lhomWithConstants (AllHenkinConst L))
    (_root_.FirstOrder.Language.Theory.Model.isSatisfiable TermModel)

/-- **Gödel's Completeness Theorem**: a sentence `σ` is provable from a first-order theory `T`
in the Hilbert calculus if and only if `T` semantically entails `σ`. -/
theorem hilbertProves_iff_models {L : Language.{u, v}} {T : L.Theory} {σ : L.Sentence} :
    HilbertProves T σ ↔ T ⊨ᵇ σ := by
  refine ⟨HilbertProves.models, fun hmod ↦ ?_⟩
  rw [_root_.FirstOrder.Language.Theory.models_iff_not_satisfiable, Set.union_singleton] at hmod
  have hincons : ¬ IsSyntacticallyConsistent (insert (∼σ) T) :=
    mt isSyntacticallyConsistent_iff_isSatisfiable.mp hmod
  exact HilbertProves.by_contra (HilbertProves.deduction (Classical.not_not.mp hincons))

end Completeness

end Theory

/-! ### 6. Non-Vacuity and Sharpness Witnesses over `Language.empty` -/

open _root_.FirstOrder.Language.Theory (isSatisfiable_empty) in
example : Theory.HilbertProves (∅ : Language.empty.Theory) (⊤ : Language.empty.Sentence) ∧
    ¬ Theory.HilbertProves (∅ : Language.empty.Theory) (⊥ : Language.empty.Sentence) :=
  ⟨Theory.HilbertProves.id ⊥,
    Theory.IsSatisfiable.isSyntacticallyConsistent (isSatisfiable_empty Language.empty)⟩

open _root_.FirstOrder.Language.Theory (isSatisfiable_empty) in
example : Theory.IsSyntacticallyConsistent (∅ : Language.empty.Theory) ∧
    ¬ Theory.IsSyntacticallyConsistent ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
  ⟨Theory.IsSatisfiable.isSyntacticallyConsistent (isSatisfiable_empty Language.empty),
    fun h ↦ h (.ax (Set.mem_singleton _))⟩

example : IsLogicalAxiom ((⊥ : Language.empty.Sentence) ⟹ ⊥ ⟹ ⊥) ∧
    IsLogicalAxiom ((∀' BoundedFormula.weakenLast (⊥ : Language.empty.Sentence)) ⟹ ⊥) ∧
    ¬ IsLogicalAxiom (⊥ : Language.empty.Sentence) := by
  refine ⟨.propK ⊥ ⊥, .allNonempty ⊥, fun h ↦ ?_⟩
  let : Language.empty.Structure Unit := ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩
  exact h.realize (M := Unit) finZeroElim

end PaperLib.FirstOrder.Language
