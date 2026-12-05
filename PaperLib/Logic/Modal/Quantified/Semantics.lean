/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Quantified.Syntax
public import Mathlib.Basic.Rel
public import Mathlib.ModelTheory.Semantics

/-!
# Expanding-Domain Kripke Semantics for Quantified Modal Logic

Expanding-domain relational Kripke semantics (`QK` and `QS4`) over an arbitrary first-order
language `L : FirstOrder.Language.{u, v}` and world type `W : Type w` under standard Lean axioms,
including Hughes–Cresswell subset-inclusion carriers, term realization, modal satisfaction,
coincidence, term naturality, structural/substitution/abstraction semantic laws, validity of
`K`, `CBF`, `T`, `4`, and `BF` (under constant domains), and finite countermodels separating `QK`,
`QT`, `QS4`, and `BF`.

## Main definitions

- `PaperLib.QuantifiedModal.ModalKripkeCarrier`, `IsQK`, `IsQS4`, `IsConstantDomain`,
  `SubsetKripkeCarrier`, `SubsetKripkeCarrier.toModalKripkeCarrier`
- `PaperLib.QuantifiedModal.ModalKripkeCarrier.realizeTerm`, `Satisfies`, `ValidIn`, `ValidInSet`,
  `ValidQK`, `ValidQS4`, `LocalEntailsQS4`
- `PaperLib.QuantifiedModal.bfCounterSubsetCarrier`, `bfCounterCarrier`, `tCounterCarrier`,
  `fourCounterCarrier`

## Main results

- `PaperLib.QuantifiedModal.ModalKripkeCarrier.trans_realizeTerm`,
  `satisfies_congr_set`, `satisfies_castLE`, `satisfies_liftAt`, `satisfies_relabel`,
  `satisfies_permBound`, `satisfies_subst`, `satisfies_substBound`, `satisfies_substLast`,
  `satisfies_openVar`, `satisfies_abstractVar`, `ValidIn.alls`
- `PaperLib.QuantifiedModal.ModalKripkeCarrier.ValidIn.axiomK`, `ValidIn.cbf`,
  `ValidIn.axiomT`, `ValidIn.axiom4`, `ValidIn.bf`
- `PaperLib.QuantifiedModal.not_validQS4_bf`, `not_validQK_axiomT`,
  `not_satisfies_axiom4_fourCounterCarrier`

## References

- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- M. Fitting and R. L. Mendelsohn, *First-Order Modal Logic*, Kluwer Academic Publishers, 1998.

## Tags

quantified modal logic, Kripke semantics, expanding domains, QS4, Converse Barcan Formula, Barcan
-/

public section

universe u u' v v' w z

namespace PaperLib

namespace QuantifiedModal

open FirstOrder FirstOrder.Language

/-! ### 1. Expanding-Domain Kripke Carriers, QS4 Conditions, and Subset Carriers -/

/-- Relational Kripke carrier for quantified modal logic over language `L` and world type `W`,
with world-indexed domains, classical `L`-structures, and accessibility transitions. -/
structure ModalKripkeCarrier (L : Language.{u, v}) (W : Type w) where
  /-- Binary accessibility relation `(w, u) ∈ rel` between worlds. -/
  rel : SetRel W W
  /-- Domain type `D_w` at world `w : W`. -/
  domain : W → Type z
  /-- First-order `L`-structure on `D_w`. -/
  struct : ∀ w : W, L.Structure (domain w)
  /-- Transition map `D_w → D_u` along `(w, u) ∈ rel`. -/
  trans : ∀ {w u : W}, (w, u) ∈ rel → domain w → domain u

/-- Validity conditions for an expanding-domain `QK` Kripke carrier: nonempty world domains and
function-preserving accessibility transitions. -/
class IsQK {L : Language.{u, v}} {W : Type w} (M : ModalKripkeCarrier L W) : Prop where
  /-- Every world has a nonempty domain. -/
  nonempty_domain (w : W) : Nonempty (M.domain w)
  /-- Transitions commute with function interpretations. -/
  trans_funMap {w u : W} (hwu : (w, u) ∈ M.rel) {l : ℕ} (f : L.Functions l)
      (xs : Fin l → M.domain w) :
    M.trans hwu (@Structure.funMap L (M.domain w) (M.struct w) l f xs) =
      @Structure.funMap L (M.domain u) (M.struct u) l f (M.trans hwu ∘ xs)

/-- Validity conditions for an expanding-domain `QS4` Kripke carrier: `IsQK` together with
reflexive, transitive accessibility and functorial transitions. -/
class IsQS4 {L : Language.{u, v}} {W : Type w}
    (M : ModalKripkeCarrier L W) : Prop extends IsQK M where
  /-- Accessibility is reflexive. -/
  rel_refl (w : W) : (w, w) ∈ M.rel
  /-- Accessibility is transitive. -/
  rel_trans {w u v : W} : (w, u) ∈ M.rel → (u, v) ∈ M.rel → (w, v) ∈ M.rel
  /-- Transition along a self-loop `(w, w) ∈ rel` is the identity map. -/
  trans_refl {w : W} (hww : (w, w) ∈ M.rel) (a : M.domain w) : M.trans hww a = a
  /-- Transitions compose functorially along `(w, u) ∈ rel` and `(u, v) ∈ rel`. -/
  trans_comp {w u v : W} (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) (hwv : (w, v) ∈ M.rel)
      (a : M.domain w) : M.trans huv (M.trans hwu a) = M.trans hwv a

/-- Constant-domain condition: every accessibility transition `M.trans hwu` is surjective. -/
class IsConstantDomain {L : Language.{u, v}} {W : Type w}
    (M : ModalKripkeCarrier L W) : Prop where
  /-- Every transition map is surjective. -/
  trans_surjective ⦃w u : W⦄ (hwu : (w, u) ∈ M.rel) : Function.Surjective (M.trans hwu)

/-- Hughes–Cresswell expanding-domain subset-inclusion carrier over ambient domain `D`. -/
structure SubsetKripkeCarrier (L : Language.{u, v}) (W : Type w) (D : Type z) where
  /-- Binary accessibility relation on `W`. -/
  rel : SetRel W W
  /-- Nonempty world domain subsets `D_w ⊆ D`. -/
  domainPred : W → Set D
  /-- Each world domain subset is nonempty. -/
  nonempty_domain : ∀ w : W, (domainPred w).Nonempty
  /-- Monotonicity of domains along accessibility. -/
  mono : ∀ {w u : W}, (w, u) ∈ rel → domainPred w ⊆ domainPred u
  /-- First-order `L`-structure on the subtype `{d : D // d ∈ domainPred w}`. -/
  struct : ∀ w : W, L.Structure {d : D // d ∈ domainPred w}
  /-- Function symbols agree under inclusion along accessibility. -/
  trans_funMap : ∀ {w u : W} (hwu : (w, u) ∈ rel) {l : ℕ} (f : L.Functions l)
      (ds : Fin l → {d : D // d ∈ domainPred w}),
    (@Structure.funMap L {d : D // d ∈ domainPred w} (struct w) l f ds).1 =
      (@Structure.funMap L {d : D // d ∈ domainPred u} (struct u) l f
        (fun i ↦ ⟨(ds i).1, mono hwu (ds i).2⟩)).1

/-- Canonical `ModalKripkeCarrier` induced by a subset-inclusion carrier, with injective inclusion
transitions. -/
@[expose] def SubsetKripkeCarrier.toModalKripkeCarrier {L : Language.{u, v}} {W : Type w}
    {D : Type z} (M : SubsetKripkeCarrier L W D) : ModalKripkeCarrier L W where
  rel := M.rel
  domain w := {d : D // d ∈ M.domainPred w}
  struct := M.struct
  trans hwu d := ⟨d.1, M.mono hwu d.2⟩

theorem SubsetKripkeCarrier.trans_injective {L : Language.{u, v}} {W : Type w} {D : Type z}
    (M : SubsetKripkeCarrier L W D) {w u : W} (hwu : (w, u) ∈ M.rel) :
    Function.Injective (M.toModalKripkeCarrier.trans hwu) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  simp only [SubsetKripkeCarrier.toModalKripkeCarrier, Subtype.mk.injEq] at hab
  subst hab; rfl

instance SubsetKripkeCarrier.isQK {L : Language.{u, v}} {W : Type w} {D : Type z}
    (M : SubsetKripkeCarrier L W D) : IsQK M.toModalKripkeCarrier where
  nonempty_domain w := ⟨⟨(M.nonempty_domain w).some, (M.nonempty_domain w).some_mem⟩⟩
  trans_funMap := fun {_ _} hwu {_} f xs ↦ Subtype.ext (M.trans_funMap hwu f xs)

theorem SubsetKripkeCarrier.isQS4 {L : Language.{u, v}} {W : Type w} {D : Type z}
    (M : SubsetKripkeCarrier L W D) (hrefl : ∀ w : W, (w, w) ∈ M.rel)
    (htrans : ∀ {w u v : W}, (w, u) ∈ M.rel → (u, v) ∈ M.rel → (w, v) ∈ M.rel) :
    IsQS4 M.toModalKripkeCarrier where
  rel_refl w := hrefl w
  rel_trans h₁ h₂ := htrans h₁ h₂
  trans_refl _ _ := rfl
  trans_comp _ _ _ _ := rfl

namespace ModalKripkeCarrier

/-! ### 2. Term Realization, Satisfaction, Derived Clauses, and Coincidence -/

section RealizeAndSat

variable {L : Language.{u, v}} {W : Type w}

/-- Evaluates a term `t : L.Term (α ⊕ Fin n)` in `M.struct w` under free assignment
`ν : α → M.domain w` and bound assignment `a : Fin n → M.domain w`. -/
@[expose] def realizeTerm (M : ModalKripkeCarrier L W) (w : W) {α : Type u'} {n : ℕ}
    (ν : α → M.domain w) (a : Fin n → M.domain w) (t : L.Term (α ⊕ Fin n)) : M.domain w :=
  @Term.realize L (M.domain w) (M.struct w) _ (Sum.elim ν a) t

@[grind =] lemma realizeTerm_def (M : ModalKripkeCarrier L W) (w : W) {α : Type u'} {n : ℕ}
    (ν : α → M.domain w) (a : Fin n → M.domain w) (t : L.Term (α ⊕ Fin n)) :
    M.realizeTerm w ν a t = @Term.realize L (M.domain w) (M.struct w) _ (Sum.elim ν a) t := rfl

section
variable (M : ModalKripkeCarrier L W) (w : W) {α : Type u'} {n : ℕ}
  (ν : α → M.domain w) (a : Fin n → M.domain w)
@[simp, grind =] theorem realizeTerm_var_inl (x : α) :
    M.realizeTerm w ν a (Term.var (.inl x)) = ν x := rfl
@[simp, grind =] theorem realizeTerm_var_inr (i : Fin n) :
    M.realizeTerm w ν a (Term.var (.inr i)) = a i := rfl
@[simp, grind =] theorem realizeTerm_func {l : ℕ} (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : M.realizeTerm w ν a (Term.func f ts) =
      @Structure.funMap L (M.domain w) (M.struct w) l f fun i ↦ M.realizeTerm w ν a (ts i) := rfl
end

/-- Expanding-domain Kripke satisfaction `M.Satisfies w ν a φ` (`w ⊨^{M}_{ν, a} φ`). -/
@[expose] def Satisfies (M : ModalKripkeCarrier L W) {α : Type u'} :
    ∀ {n : ℕ} (w : W), (α → M.domain w) → (Fin n → M.domain w) →
      BoundedFormula L α n → Prop
  | _, _, _, _, .falsum => False
  | _, w, ν, a, .rel R ts =>
      @Structure.RelMap L (M.domain w) (M.struct w) _ R fun i ↦ M.realizeTerm w ν a (ts i)
  | _, w, ν, a, .imp φ ψ => M.Satisfies w ν a φ → M.Satisfies w ν a ψ
  | _, w, ν, a, .all φ => ∀ d : M.domain w, M.Satisfies w ν (Fin.snoc a d) φ
  | _, w, ν, a, .box φ =>
      ∀ ⦃u : W⦄ (hwu : (w, u) ∈ M.rel), M.Satisfies u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ

section Clauses
variable (M : ModalKripkeCarrier L W) {α : Type u'} {n : ℕ}
  (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w)
@[simp, grind =] theorem satisfies_falsum :
    M.Satisfies w ν a (.falsum : BoundedFormula L α n) ↔ False := Iff.rfl
@[simp, grind =] theorem satisfies_bot :
    M.Satisfies w ν a (⊥ : BoundedFormula L α n) ↔ False := Iff.rfl
@[simp, grind =] theorem satisfies_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.Satisfies w ν a (.rel R ts) ↔
      @Structure.RelMap L (M.domain w) (M.struct w) _ R fun i ↦ M.realizeTerm w ν a (ts i) :=
  Iff.rfl
@[simp, grind =] theorem satisfies_imp (φ ψ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.imp ψ) ↔ (M.Satisfies w ν a φ → M.Satisfies w ν a ψ) := Iff.rfl
@[simp, grind =] theorem satisfies_all (φ : BoundedFormula L α (n + 1)) :
    M.Satisfies w ν a φ.all ↔ ∀ d : M.domain w, M.Satisfies w ν (Fin.snoc a d) φ := Iff.rfl
@[simp, grind =] theorem satisfies_box (φ : BoundedFormula L α n) :
    M.Satisfies w ν a φ.box ↔
      ∀ ⦃u : W⦄ (hwu : (w, u) ∈ M.rel), M.Satisfies u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ :=
  Iff.rfl
@[simp, grind =] theorem satisfies_top :
    M.Satisfies w ν a (BoundedFormula.top : BoundedFormula L α n) ↔ True := by
  rw [BoundedFormula.top_def, satisfies_imp]; exact iff_true_intro fun h ↦ h
@[simp, grind =] theorem satisfies_neg (φ : BoundedFormula L α n) :
    M.Satisfies w ν a φ.neg ↔ ¬ M.Satisfies w ν a φ := Iff.rfl
@[simp, grind =] theorem satisfies_or (φ ψ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.or ψ) ↔ M.Satisfies w ν a φ ∨ M.Satisfies w ν a ψ := by
  rw [BoundedFormula.or_def, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] theorem satisfies_and (φ ψ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.and ψ) ↔ M.Satisfies w ν a φ ∧ M.Satisfies w ν a ψ := by
  rw [BoundedFormula.and_def, satisfies_neg, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] theorem satisfies_biimp (φ ψ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.biimp ψ) ↔ (M.Satisfies w ν a φ ↔ M.Satisfies w ν a ψ) := by
  rw [BoundedFormula.biimp_def, satisfies_and, satisfies_imp, satisfies_imp]
  exact iff_iff_implies_and_implies.symm
@[simp, grind =] theorem satisfies_ex (θ : BoundedFormula L α (n + 1)) :
    M.Satisfies w ν a θ.ex ↔ ∃ d : M.domain w, M.Satisfies w ν (Fin.snoc a d) θ := by
  rw [BoundedFormula.ex_def, satisfies_neg, satisfies_all]
  simp only [satisfies_neg, not_forall, not_not]
@[simp, grind =] theorem satisfies_dia (φ : BoundedFormula L α n) :
    M.Satisfies w ν a φ.dia ↔
      ∃ u : W, ∃ hwu : (w, u) ∈ M.rel, M.Satisfies u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ := by
  rw [BoundedFormula.dia_def, satisfies_neg, satisfies_box]
  simp only [satisfies_neg, not_forall, not_not]
@[simp, grind =] theorem satisfies_bigAnd (fs : List (BoundedFormula L α n)) :
    M.Satisfies w ν a (BoundedFormula.bigAnd fs) ↔ ∀ ψ ∈ fs, M.Satisfies w ν a ψ := by
  induction fs with
  | nil => simp
  | cons ψ fs ih =>
    simp only [BoundedFormula.bigAnd_cons, satisfies_and, ih, List.mem_cons, forall_eq_or_imp]
@[simp, grind =] theorem satisfies_bigOr (fs : List (BoundedFormula L α n)) :
    M.Satisfies w ν a (BoundedFormula.bigOr fs) ↔ ∃ ψ ∈ fs, M.Satisfies w ν a ψ := by
  induction fs with
  | nil => simp
  | cons ψ fs ih =>
    simp only [BoundedFormula.bigOr_cons, satisfies_or, ih, List.mem_cons, exists_eq_or_imp]
end Clauses

theorem trans_realize {M : ModalKripkeCarrier L W} [IsQK M] {w u : W} (hwu : (w, u) ∈ M.rel)
    {γ : Type*} (η : γ → M.domain w) (t : L.Term γ) :
    M.trans hwu (@Term.realize L (M.domain w) (M.struct w) _ η t) =
      @Term.realize L (M.domain u) (M.struct u) _ (M.trans hwu ∘ η) t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [Term.realize_func, IsQK.trans_funMap]
    congr 1; funext i; exact ih i

theorem trans_realizeTerm {M : ModalKripkeCarrier L W} [IsQK M] {w u : W} (hwu : (w, u) ∈ M.rel)
    {α : Type u'} {n : ℕ} (ν : α → M.domain w) (a : Fin n → M.domain w)
    (t : L.Term (α ⊕ Fin n)) :
    M.trans hwu (M.realizeTerm w ν a t) =
      M.realizeTerm u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) t := by
  rw [realizeTerm_def, trans_realize, realizeTerm_def]; congr 1; funext z; cases z <;> rfl

private lemma realizeTerm_congr_left {M : ModalKripkeCarrier L W} {α : Type u'} {n : ℕ}
    (w : W) {ν₁ ν₂ : α → M.domain w} (a : Fin n → M.domain w) (t : L.Term (α ⊕ Fin n))
    (ht : ∀ x ∈ BoundedFormula.termVarSetLeft t, ν₁ x = ν₂ x) :
    M.realizeTerm w ν₁ a t = M.realizeTerm w ν₂ a t := by
  induction t with
  | var z => cases z with
    | inl x => exact ht x (by simp)
    | inr => rfl
  | func f ts ih =>
    simp only [realizeTerm_func]; congr 1; funext i
    exact ih i fun x hx ↦
      ht x (by simp only [BoundedFormula.termVarSetLeft_func, Set.mem_iUnion]; exact ⟨i, hx⟩)

theorem satisfies_congr_set {M : ModalKripkeCarrier L W} {α : Type u'} :
    ∀ {n : ℕ} {w : W} {ν₁ ν₂ : α → M.domain w} {a : Fin n → M.domain w}
      {φ : BoundedFormula L α n},
      (∀ x ∈ φ.freeVarSet, ν₁ x = ν₂ x) → (M.Satisfies w ν₁ a φ ↔ M.Satisfies w ν₂ a φ)
  | _, _, _, _, _, .falsum, _ => Iff.rfl
  | _, w, ν₁, ν₂, a, .rel R ts, h => by
    simp only [satisfies_rel]
    rw [show (fun i ↦ M.realizeTerm w ν₁ a (ts i)) = fun i ↦ M.realizeTerm w ν₂ a (ts i) from
      funext fun i ↦ realizeTerm_congr_left w a (ts i) fun x hx ↦
        h x (by simp only [BoundedFormula.freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, hx⟩)]
  | _, _, _, _, _, .imp φ₁ φ₂, h =>
    imp_congr (satisfies_congr_set fun x hx ↦ h x (Or.inl hx))
      (satisfies_congr_set fun x hx ↦ h x (Or.inr hx))
  | _, _, _, _, _, .all φ, h =>
    forall_congr' fun _ ↦ satisfies_congr_set h
  | _, _, _, _, _, .box φ, h =>
    forall₂_congr fun _ hwu ↦
      satisfies_congr_set fun x hx ↦ congrArg (M.trans hwu) (h x hx)

theorem satisfies_congr {M : ModalKripkeCarrier L W} {α : Type u'} [DecidableEq α] {n : ℕ}
    {w : W} {ν₁ ν₂ : α → M.domain w} {a : Fin n → M.domain w} {φ : BoundedFormula L α n}
    (h : ∀ x ∈ φ.freeVarFinset, ν₁ x = ν₂ x) : M.Satisfies w ν₁ a φ ↔ M.Satisfies w ν₂ a φ :=
  satisfies_congr_set fun x hx ↦ h x ((BoundedFormula.mem_freeVarFinset_iff φ x).mpr hx)

end RealizeAndSat

/-! ### 3. Naturality under Lifting, Relabeling, Permutation, Substitution, and Abstraction -/

section Naturality

variable {L : Language.{u, v}} {W : Type w}

@[simp] private lemma trans_comp_snoc {M : ModalKripkeCarrier L W} {w u : W} (hwu : (w, u) ∈ M.rel)
    {n : ℕ} (a : Fin n → M.domain w) (d : M.domain w) :
    M.trans hwu ∘ Fin.snoc a d = Fin.snoc (M.trans hwu ∘ a) (M.trans hwu d) := by
  funext i; exact Fin.lastCases (by simp only [Function.comp_apply, Fin.snoc_last])
    (fun _ ↦ by simp only [Function.comp_apply, Fin.snoc_castSucc]) i

section TermNaturality

variable (M : ModalKripkeCarrier L W) (w : W) {α : Type u'} {β : Type v'}

@[simp, grind =] theorem realizeTerm_relabel {m n : ℕ} (ν : β → M.domain w)
    (a : Fin n → M.domain w) (g : α → β) (h : Fin m → Fin n) (t : L.Term (α ⊕ Fin m)) :
    M.realizeTerm w ν a (t.relabel (Sum.map g h)) = M.realizeTerm w (ν ∘ g) (a ∘ h) t := by
  rw [realizeTerm_def, @Term.realize_relabel _ _ (M.struct w), Sum.elim_comp_map, realizeTerm_def]

@[simp, grind =] theorem realizeTerm_relabel_inl {n : ℕ} (ν : α → M.domain w)
    (a : Fin n → M.domain w) (t : L.Term α) :
    M.realizeTerm w ν a (t.relabel Sum.inl) = @Term.realize L (M.domain w) (M.struct w) _ ν t := by
  rw [realizeTerm_def, @Term.realize_relabel _ _ (M.struct w), Sum.elim_comp_inl]

@[simp, grind =] theorem realizeTerm_liftAt {n n' m : ℕ} (ν : α → M.domain w)
    (a : Fin (n + n') → M.domain w) (t : L.Term (α ⊕ Fin n)) :
    M.realizeTerm w ν a (t.liftAt n' m) = M.realizeTerm w ν
      (a ∘ fun i : Fin n ↦ if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n') t := by
  rw [Term.liftAt, realizeTerm_relabel]; rfl

@[simp, grind =] theorem realizeTerm_subst {m n : ℕ} (ν : α → M.domain w)
    (a : Fin n → M.domain w) (t : L.Term (β ⊕ Fin m)) (tf : β ⊕ Fin m → L.Term (α ⊕ Fin n)) :
    M.realizeTerm w ν a (t.subst tf) =
      M.realizeTerm w (fun b ↦ M.realizeTerm w ν a (tf (.inl b)))
        (fun i ↦ M.realizeTerm w ν a (tf (.inr i))) t := by
  rw [realizeTerm_def, @Term.realize_subst _ _ (M.struct w), realizeTerm_def]
  congr 1; funext z; cases z <;> rfl

@[simp, grind =] theorem realizeTerm_substBound {m n : ℕ} (ν : α → M.domain w)
    (a : Fin m → M.domain w) (ρ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    M.realizeTerm w ν a (BoundedFormula.termSubstBound ρ t) =
      M.realizeTerm w ν (fun i ↦ M.realizeTerm w ν a (ρ i)) t := by
  induction t with
  | var z => cases z <;> simp
  | func f ts ih => simp only [BoundedFormula.termSubstBound_func, realizeTerm_func, ih]

end TermNaturality

@[simp, grind =] theorem satisfies_castLE (M : ModalKripkeCarrier L W) {α : Type u'}
    {m n : ℕ} (h : m = n) {h' : m ≤ n} (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w)
    (φ : BoundedFormula L α m) :
    M.Satisfies w ν a (φ.castLE h') ↔ M.Satisfies w ν (a ∘ Fin.cast h) φ := by
  subst h; simp only [BoundedFormula.castLE_rfl]; rfl

private lemma liftAt_snoc_fn {γ : Type*} {k n' m : ℕ} (hmk : m ≤ k)
    (hEq : k + 1 + n' = k + n' + 1) (σ : Fin (k + n') → γ) (d : γ) :
    ((Fin.snoc σ d ∘ Fin.cast hEq) ∘
        fun i : Fin (k + 1) ↦ if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n') =
      Fin.snoc (σ ∘ fun i : Fin k ↦ if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n')
        d := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hm : ¬ (k < m) := Nat.not_lt.mpr hmk
    simp only [Function.comp_apply, Fin.snoc_last, Fin.val_last, hm, ↓reduceIte]
    have hfin : Fin.cast hEq (Fin.addNat (Fin.last k) n') = Fin.last (k + n') := by
      ext; simp [Fin.addNat]
    rw [hfin, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.val_castSucc]
    split_ifs with hjm
    · have hc : Fin.cast hEq (Fin.castAdd n' j.castSucc) = (Fin.castAdd n' j).castSucc := by
        ext; rfl
      rw [hc, Fin.snoc_castSucc]
    · have ha : Fin.cast hEq (Fin.addNat j.castSucc n') = (Fin.addNat j n').castSucc := by
        ext; rfl
      rw [ha, Fin.snoc_castSucc]

theorem satisfies_liftAt (M : ModalKripkeCarrier L W) {α : Type u'} :
    ∀ {n n' m : ℕ}, m ≤ n → ∀ (w : W) (ν : α → M.domain w) (a : Fin (n + n') → M.domain w)
      (φ : BoundedFormula L α n),
      M.Satisfies w ν a (φ.liftAt n' m) ↔ M.Satisfies w ν
        (a ∘ fun i : Fin n ↦ if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n') φ
  | _, _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, _, _, w, ν, a, .rel R ts => by
    simp only [BoundedFormula.liftAt_rel, satisfies_rel, realizeTerm_liftAt]
  | _, _, _, hmn, w, ν, a, .imp φ₁ φ₂ =>
    imp_congr (satisfies_liftAt M hmn w ν a φ₁) (satisfies_liftAt M hmn w ν a φ₂)
  | k, n', m, hmk, w, ν, a, .all φ => by
    have hEq : k + 1 + n' = k + n' + 1 := by omega
    simp only [BoundedFormula.liftAt_all, satisfies_all, satisfies_castLE M hEq]
    refine forall_congr' fun d ↦ ?_
    rw [satisfies_liftAt M (hmk.trans (Nat.le_succ k)), liftAt_snoc_fn hmk hEq]
  | _, _, _, hmn, w, ν, a, .box φ => by
    simp only [BoundedFormula.liftAt_box, satisfies_box]
    exact forall₂_congr fun u hwu ↦ satisfies_liftAt M hmn u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ

@[simp, grind =] theorem satisfies_liftAt_one_self (M : ModalKripkeCarrier L W) {α : Type u'}
    {n : ℕ} (w : W) (ν : α → M.domain w) (a : Fin (n + 1) → M.domain w)
    (φ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.liftAt 1 n) ↔ M.Satisfies w ν (a ∘ Fin.castSucc) φ := by
  rw [satisfies_liftAt M le_rfl]
  have hf : (fun i : Fin n ↦ if (i : ℕ) < n then Fin.castAdd 1 i else Fin.addNat i 1) =
      Fin.castSucc := by
    funext i; simp [i.isLt]; rfl
  rw [hf]

@[simp, grind =] theorem satisfies_relabel (M : ModalKripkeCarrier L W) {α : Type u'}
    {β : Type v'} {n : ℕ} (w : W) (g : α → β) (ν : β → M.domain w) (a : Fin n → M.domain w)
    (φ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.relabel g) ↔ M.Satisfies w (ν ∘ g) a φ := by
  induction φ generalizing w with
  | falsum => exact Iff.rfl
  | rel R ts => simp only [BoundedFormula.relabel_rel, satisfies_rel, realizeTerm_relabel]; rfl
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [BoundedFormula.relabel_imp, satisfies_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [BoundedFormula.relabel_all, satisfies_all]
    exact forall_congr' fun d ↦ ih w _ _
  | box φ ih =>
    simp only [BoundedFormula.relabel_box, satisfies_box]
    exact forall₂_congr fun u hwu ↦ ih u (M.trans hwu ∘ ν) (M.trans hwu ∘ a)

private lemma snoc_comp_extendPerm {γ : Type*} {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : Fin n → γ) (d : γ) :
    Fin.snoc a d ∘ BoundedFormula.extendPerm π = Fin.snoc (a ∘ π) d := by
  funext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i

@[simp, grind =] theorem satisfies_permBound (M : ModalKripkeCarrier L W) {α : Type u'} :
    ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w)
      (φ : BoundedFormula L α n),
      M.Satisfies w ν a (φ.permBound π) ↔ M.Satisfies w ν (a ∘ π) φ
  | _, _, _, _, _, .falsum => Iff.rfl
  | _, π, w, ν, a, .rel R ts => by
    simp only [BoundedFormula.permBound_rel, satisfies_rel, realizeTerm_relabel]; rfl
  | _, π, w, ν, a, .imp φ₁ φ₂ =>
    imp_congr (satisfies_permBound M π w ν a φ₁) (satisfies_permBound M π w ν a φ₂)
  | _, π, w, ν, a, .all φ => by
    simp only [BoundedFormula.permBound_all, satisfies_all]
    refine forall_congr' fun d ↦ (satisfies_permBound M (BoundedFormula.extendPerm π) w ν
      (Fin.snoc a d) φ).trans ?_
    rw [snoc_comp_extendPerm]
  | _, π, w, ν, a, .box φ => by
    simp only [BoundedFormula.permBound_box, satisfies_box]
    exact forall₂_congr fun u hwu ↦
      satisfies_permBound M π u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ

@[simp, grind =] theorem satisfies_subst {M : ModalKripkeCarrier L W} [IsQK M]
    {α : Type u'} {β : Type v'} {n : ℕ} (w : W) (ν : β → M.domain w) (a : Fin n → M.domain w)
    (φ : BoundedFormula L α n) (f : α → L.Term β) :
    M.Satisfies w ν a (φ.subst f) ↔
      M.Satisfies w (fun x ↦ @Term.realize L (M.domain w) (M.struct w) _ ν (f x)) a φ := by
  induction φ generalizing w with
  | falsum => exact Iff.rfl
  | rel R ts =>
    simp only [BoundedFormula.subst_rel, satisfies_rel, realizeTerm_subst, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, realizeTerm_relabel_inl, realizeTerm_var_inr]
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [BoundedFormula.subst_imp, satisfies_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [BoundedFormula.subst_all, satisfies_all]
    exact forall_congr' fun d ↦ ih w _ _
  | box φ ih =>
    simp only [BoundedFormula.subst_box, satisfies_box]
    refine forall₂_congr fun u hwu ↦ (ih u _ _).trans ?_
    rw [show (fun x ↦ @Term.realize L (M.domain u) (M.struct u) _ (M.trans hwu ∘ ν) (f x)) =
        M.trans hwu ∘ (fun x ↦ @Term.realize L (M.domain w) (M.struct w) _ ν (f x)) from
      funext fun x ↦ (trans_realize hwu ν (f x)).symm]

theorem satisfies_substFree {M : ModalKripkeCarrier L W} [IsQK M] {α : Type u'}
    [DecidableEq α] {n : ℕ} (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w)
    (x : α) (t : L.Term α) (φ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.substFree x t) ↔ M.Satisfies w
      (Function.update ν x (@Term.realize L (M.domain w) (M.struct w) _ ν t)) a φ := by
  rw [BoundedFormula.substFree_def, satisfies_subst]
  have hfn : (fun y ↦ @Term.realize L (M.domain w) (M.struct w) _ ν
        (if y = x then t else Term.var y)) =
      Function.update ν x (@Term.realize L (M.domain w) (M.struct w) _ ν t) :=
    funext fun y ↦ by by_cases hy : y = x <;> simp [hy]
  rw [hfn]

theorem satisfies_substBound {M : ModalKripkeCarrier L W} [IsQK M] {α : Type u'} :
    ∀ {n m : ℕ} (w : W) (ν : α → M.domain w) (a : Fin m → M.domain w)
      (ρ : Fin n → L.Term (α ⊕ Fin m)) (φ : BoundedFormula L α n),
      M.Satisfies w ν a (φ.substBound ρ) ↔
        M.Satisfies w ν (fun i ↦ M.realizeTerm w ν a (ρ i)) φ
  | _, _, _, _, _, _, .falsum => Iff.rfl
  | _, _, w, ν, a, ρ, .rel R ts => by
    simp only [BoundedFormula.substBound_rel, satisfies_rel, realizeTerm_substBound]
  | _, _, w, ν, a, ρ, .imp φ₁ φ₂ =>
    imp_congr (satisfies_substBound w ν a ρ φ₁) (satisfies_substBound w ν a ρ φ₂)
  | n, m, w, ν, a, ρ, .all φ => by
    simp only [BoundedFormula.substBound_all, satisfies_all]
    refine forall_congr' fun d ↦ (satisfies_substBound w ν (Fin.snoc a d) _ φ).trans ?_
    let ρ' : Fin (n + 1) → L.Term (α ⊕ Fin (m + 1)) :=
      Fin.snoc (fun j : Fin n ↦ (ρ j).relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last m)))
    have hsnoc : (fun i : Fin (n + 1) ↦ M.realizeTerm w ν (Fin.snoc a d) (ρ' i)) =
        Fin.snoc (fun j ↦ M.realizeTerm w ν a (ρ j)) d := by
      funext i; refine Fin.lastCases (by simp [ρ']) (fun j ↦ ?_) i
      simp only [ρ', Fin.snoc_castSucc, realizeTerm_relabel, Function.comp_id]
      have hsc : Fin.snoc a d ∘ Fin.castSucc = a := funext fun k ↦ Fin.snoc_castSucc _ _ k
      rw [hsc]
    rw [hsnoc]
  | _, _, w, ν, a, ρ, .box φ => by
    simp only [BoundedFormula.substBound_box, satisfies_box]
    refine forall₂_congr fun u hwu ↦ (satisfies_substBound u (M.trans hwu ∘ ν)
      (M.trans hwu ∘ a) ρ φ).trans ?_
    rw [show (fun i ↦ M.realizeTerm u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) (ρ i)) =
        M.trans hwu ∘ (fun i ↦ M.realizeTerm w ν a (ρ i)) from
      funext fun i ↦ (trans_realizeTerm hwu ν a (ρ i)).symm]

@[simp, grind =] theorem satisfies_substLast {M : ModalKripkeCarrier L W} [IsQK M]
    {α : Type u'} {k : ℕ} (w : W) (ν : α → M.domain w) (a : Fin k → M.domain w)
    (φ : BoundedFormula L α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    M.Satisfies w ν a (φ.substLast u) ↔
      M.Satisfies w ν (Fin.snoc a (M.realizeTerm w ν a u)) φ := by
  rw [BoundedFormula.substLast_eq_substBound, satisfies_substBound]
  let ρ : Fin (k + 1) → L.Term (α ⊕ Fin k) :=
    Fin.snoc (fun j : Fin k ↦ Term.var (.inr j)) u
  have hfn : (fun i : Fin (k + 1) ↦ M.realizeTerm w ν a (ρ i)) =
      Fin.snoc a (M.realizeTerm w ν a u) :=
    funext fun i ↦ Fin.lastCases (by simp [ρ]) (fun _ ↦ by simp [ρ]) i
  rw [hfn]

@[simp, grind =] theorem satisfies_openVar {M : ModalKripkeCarrier L W} [IsQK M]
    {α : Type u'} {n : ℕ} (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w) (x : α)
    (φ : BoundedFormula L α (n + 1)) :
    M.Satisfies w ν a (φ.openVar x) ↔ M.Satisfies w ν (Fin.snoc a (ν x)) φ := by
  rw [BoundedFormula.openVar_def, satisfies_substLast, realizeTerm_var_inl]

private lemma abstractIdx_falsum {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α) :
    (BoundedFormula.falsum : BoundedFormula L α n).abstractIdx hk x = .falsum := rfl
private lemma abstractIdx_rel {α : Type u'} [DecidableEq α] {k n l : ℕ} (hk : k ≤ n) (x : α)
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel R ts).abstractIdx hk x =
      .rel R fun i ↦ (ts i).relabel (BoundedFormula.abstractIdxVar hk x) := rfl
private lemma abstractIdx_imp {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ₁ φ₂ : BoundedFormula L α n) :
    (φ₁.imp φ₂).abstractIdx hk x = (φ₁.abstractIdx hk x).imp (φ₂.abstractIdx hk x) := rfl
private lemma abstractIdx_all {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ : BoundedFormula L α (n + 1)) :
    φ.all.abstractIdx hk x = (φ.abstractIdx (hk.trans (Nat.le_succ n)) x).all := rfl
private lemma abstractIdx_box {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ : BoundedFormula L α n) :
    φ.box.abstractIdx hk x = (φ.abstractIdx hk x).box := rfl
private lemma abstractIdxVar_inl {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x b : α) :
    BoundedFormula.abstractIdxVar hk x (.inl b) =
      if b = x then .inr ⟨k, Nat.lt_succ_of_le hk⟩ else .inl b := rfl

private lemma abstractIdxVar_inr {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (i : Fin n) : BoundedFormula.abstractIdxVar hk x (.inr i) =
      .inr (Fin.succAbove ⟨k, Nat.lt_succ_of_le hk⟩ i) := by
  change (if hlt : i.val < k then Sum.inr ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)⟩
      else Sum.inr i.succ) = Sum.inr (Fin.succAbove ⟨k, Nat.lt_succ_of_le hk⟩ i)
  split_ifs with hlt
  · have hlt' : i.castSucc < (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) := Fin.lt_def.mpr hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
  · have hle' : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≤ i.castSucc :=
      Fin.le_def.mpr (Nat.le_of_not_lt hlt)
    rw [Fin.succAbove_of_le_castSucc _ _ hle']

private lemma snoc_comp_succAbove {γ : Type*} {k n : ℕ} (hk : k ≤ n)
    (σ : Fin (n + 1) → γ) (d : γ) :
    Fin.snoc σ d ∘ (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)).succAbove =
      Fin.snoc (σ ∘ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).succAbove) d := by
  let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hle : (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)) ≤
        (Fin.last n).castSucc := Fin.le_def.mpr hk
    rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last,
      Fin.snoc_last, Fin.snoc_last]
  · simp only [Function.comp_apply]; rw [Fin.snoc_castSucc]
    change (Fin.snoc σ d : Fin (n + 2) → γ) (idx.castSucc.succAbove j.castSucc) =
      σ (idx.succAbove j)
    by_cases hlt : j.val < k
    · have h₁ : j.castSucc < idx := Fin.lt_def.mpr hlt
      have h₂ : j.castSucc.castSucc < idx.castSucc := Fin.lt_def.mpr hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ h₁, Fin.succAbove_of_castSucc_lt _ _ h₂,
        Fin.snoc_castSucc]
    · have h₁ : idx ≤ j.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hlt)
      have h₂ : idx.castSucc ≤ j.castSucc.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hlt)
      rw [Fin.succAbove_of_le_castSucc _ _ h₁, Fin.succAbove_of_le_castSucc _ _ h₂,
        Fin.succ_castSucc, Fin.snoc_castSucc]

private lemma satisfies_abstractIdx (M : ModalKripkeCarrier L W) {α : Type u'} [DecidableEq α]
    {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (x : α) (w : W) (ν : α → M.domain w)
      (a : Fin (n + 1) → M.domain w) (φ : BoundedFormula L α n),
      M.Satisfies w ν a (φ.abstractIdx hk x) ↔
        M.Satisfies w (Function.update ν x (a ⟨k, Nat.lt_succ_of_le hk⟩))
          (a ∘ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).succAbove) φ
  | _, hk, x, w, ν, a, .falsum => by simp [abstractIdx_falsum]
  | _, hk, x, w, ν, a, .rel R ts => by
    simp only [abstractIdx_rel, satisfies_rel, realizeTerm_def, Term.realize_relabel]
    have hcomp : Sum.elim ν a ∘ BoundedFormula.abstractIdxVar hk x =
        Sum.elim (Function.update ν x (a ⟨k, Nat.lt_succ_of_le hk⟩))
          (a ∘ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (_ + 1)).succAbove) := by
      ext z; rcases z with b | i
      · rw [Function.comp_apply, abstractIdxVar_inl]; by_cases hbx : b = x <;> simp [hbx]
      · rw [Function.comp_apply, abstractIdxVar_inr]; rfl
    rw [hcomp]
  | _, hk, x, w, ν, a, .imp φ₁ φ₂ => by
    simp only [abstractIdx_imp, satisfies_imp, satisfies_abstractIdx M hk x w ν a φ₁,
      satisfies_abstractIdx M hk x w ν a φ₂]
  | n, hk, x, w, ν, a, .all φ => by
    simp only [abstractIdx_all, satisfies_all]
    refine forall_congr' fun d ↦ ?_
    rw [satisfies_abstractIdx M (hk.trans (Nat.le_succ n)) x w ν (Fin.snoc a d) φ]
    have hval : (Fin.snoc a d : Fin (n + 2) → M.domain w)
        ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ = a ⟨k, Nat.lt_succ_of_le hk⟩ := by
      change (Fin.snoc a d : Fin (n + 2) → M.domain w)
        (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc = _
      rw [Fin.snoc_castSucc]
    rw [hval, snoc_comp_succAbove hk]
  | _, hk, x, w, ν, a, .box φ => by
    simp only [abstractIdx_box, satisfies_box]
    refine forall₂_congr fun u hwu ↦ ?_
    have hupd : Function.update (M.trans hwu ∘ ν) x
          ((M.trans hwu ∘ a) ⟨k, Nat.lt_succ_of_le hk⟩) =
        M.trans hwu ∘ Function.update ν x (a ⟨k, Nat.lt_succ_of_le hk⟩) := by
      funext b; by_cases hbx : b = x <;> simp [hbx]
    rw [satisfies_abstractIdx M hk x u (M.trans hwu ∘ ν) (M.trans hwu ∘ a) φ, hupd]
    rfl

@[simp, grind =] theorem satisfies_abstractVar (M : ModalKripkeCarrier L W) {α : Type u'}
    [DecidableEq α] {n : ℕ} (x : α) (w : W) (ν : α → M.domain w)
    (a : Fin (n + 1) → M.domain w) (φ : BoundedFormula L α n) :
    M.Satisfies w ν a (φ.abstractVar x) ↔
      M.Satisfies w (Function.update ν x (a (Fin.last n))) (a ∘ Fin.castSucc) φ := by
  rw [BoundedFormula.abstractVar_def]
  have h := satisfies_abstractIdx M (le_rfl : n ≤ n) x w ν a φ
  have hidx : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
  rw [hidx, Fin.succAbove_last] at h
  exact h

end Naturality

/-! ### 4. Global Validity, Entailment, and Modal Axiom Schemas -/

section Validity

variable {L : Language.{u, v}} {W : Type w}

/-- Global validity of `φ : BoundedFormula L α n` in `M`: satisfied at all worlds and
assignments. -/
@[expose] def ValidIn (M : ModalKripkeCarrier L W) {α : Type u'} {n : ℕ}
    (φ : BoundedFormula L α n) : Prop :=
  ∀ (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w), M.Satisfies w ν a φ

/-- Global validity of a set of formulas `A` in `M`. -/
@[expose] def ValidInSet (M : ModalKripkeCarrier L W) {α : Type u'}
    (A : Set (Formula L α)) : Prop :=
  ∀ σ ∈ A, M.ValidIn σ

@[grind =] lemma validIn_def (M : ModalKripkeCarrier L W) {α : Type u'} {n : ℕ}
    (φ : BoundedFormula L α n) : M.ValidIn φ =
      ∀ (w : W) (ν : α → M.domain w) (a : Fin n → M.domain w), M.Satisfies w ν a φ := rfl

theorem ValidIn.alls {M : ModalKripkeCarrier L W} {α : Type u'} :
    ∀ {n : ℕ} {φ : BoundedFormula L α n}, M.ValidIn φ → M.ValidIn φ.alls
  | 0, _, h => h
  | _ + 1, φ, h => ValidIn.alls (φ := φ.all) fun w ν a d ↦ h w ν (Fin.snoc a d)

section Axioms

variable {M : ModalKripkeCarrier L W} {α : Type u'} {n : ℕ}

theorem ValidIn.axiomK (φ ψ : BoundedFormula L α n) :
    M.ValidIn ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) := by
  intro w ν a h₁ h₂ u hwu; exact h₁ hwu (h₂ hwu)

theorem ValidIn.cbf (φ : BoundedFormula L α (n + 1)) :
    M.ValidIn (φ.all.box.imp φ.box.all) := by
  intro w ν a h d u hwu; simpa only [trans_comp_snoc] using h hwu (M.trans hwu d)

theorem ValidIn.axiomT [IsQS4 M] (φ : BoundedFormula L α n) :
    M.ValidIn (φ.box.imp φ) := by
  intro w ν a h
  have hs := h (IsQS4.rel_refl (M := M) w)
  rwa [show M.trans (IsQS4.rel_refl (M := M) w) ∘ ν = ν from
      funext fun x ↦ IsQS4.trans_refl _ _,
    show M.trans (IsQS4.rel_refl (M := M) w) ∘ a = a from
      funext fun i ↦ IsQS4.trans_refl _ _] at hs

theorem ValidIn.axiom4 [IsQS4 M] (φ : BoundedFormula L α n) :
    M.ValidIn (φ.box.imp φ.box.box) := by
  intro w ν a h u hwu v huv
  have hwv := IsQS4.rel_trans (M := M) hwu huv
  have hs := h hwv
  simpa only [show M.trans huv ∘ (M.trans hwu ∘ ν) = M.trans hwv ∘ ν from
      funext fun x ↦ IsQS4.trans_comp hwu huv hwv (ν x),
    show M.trans huv ∘ (M.trans hwu ∘ a) = M.trans hwv ∘ a from
      funext fun i ↦ IsQS4.trans_comp hwu huv hwv (a i)] using hs

theorem ValidIn.bf [IsConstantDomain M] (φ : BoundedFormula L α (n + 1)) :
    M.ValidIn (φ.box.all.imp φ.all.box) := by
  intro w ν a h u hwu d
  obtain ⟨b, rfl⟩ := IsConstantDomain.trans_surjective (M := M) hwu d
  simpa only [trans_comp_snoc] using h b hwu

end Axioms

end Validity

end ModalKripkeCarrier

/-- Validity across all valid expanding-domain `QK` Kripke carriers in universes `(w, z)`. -/
@[expose] def ValidQK {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : BoundedFormula L α n) : Prop :=
  ∀ {W : Type w} (M : ModalKripkeCarrier.{u, v, w, z} L W) [IsQK M], M.ValidIn φ

/-- Validity across all valid expanding-domain `QS4` Kripke carriers in universes `(w, z)`. -/
@[expose] def ValidQS4 {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : BoundedFormula L α n) : Prop :=
  ∀ {W : Type w} (M : ModalKripkeCarrier.{u, v, w, z} L W) [IsQS4 M], M.ValidIn φ

/-- Local semantic consequence in `QS4` across all valid expanding-domain `QS4` Kripke carriers in
universes `(w, z)`. -/
@[expose] def LocalEntailsQS4 {L : Language.{u, v}} {α : Type u'}
    (Γ : Set (Formula L α)) (φ : Formula L α) : Prop :=
  ∀ {W : Type w} (M : ModalKripkeCarrier.{u, v, w, z} L W) [IsQS4 M] (w : W)
    (ν : α → M.domain w), (∀ ψ ∈ Γ, M.Satisfies w ν Fin.elim0 ψ) → M.Satisfies w ν Fin.elim0 φ

/-! ### 5. Finite Countermodels: Failure of BF in QS4 and K / T / 4 Separations -/

section Countermodels

/-- Signature with a single unary relation symbol `P` (`()` at arity `1`). -/
@[expose] def bfCounterLang : Language.{0, 0} :=
  Language.mk (fun _ ↦ Empty) (fun l ↦ if l = 1 then Unit else Empty)

/-- The Barcan Formula instance `∀(□ P(v₀)) → □(∀ P(v₀))` over `bfCounterLang`. -/
@[expose] def bfCounterFormula : Sentence bfCounterLang :=
  let patom : BoundedFormula bfCounterLang Empty 1 :=
    BoundedFormula.rel (by change (if (1 : ℕ) = 1 then Unit else Empty); exact ())
      ![bvar 0]
  patom.box.all.imp patom.all.box

/-- Two-world subset-inclusion `QS4` carrier over `Bool` (`false ≤ true`) with domains
`D_false = {0} ⊆ {0, 1} = D_true`. -/
@[expose] def bfCounterSubsetCarrier : SubsetKripkeCarrier bfCounterLang Bool (Fin 2) where
  rel := {p : Bool × Bool | p.1 ≤ p.2}
  domainPred w := if w then {0, 1} else {0}
  nonempty_domain w := by cases w <;> exact ⟨0, by simp⟩
  mono {w u} hwu d hd := by
    cases w <;> cases u
    · exact hd
    · change d ∈ ({0} : Set (Fin 2)) at hd
      change d ∈ ({0, 1} : Set (Fin 2))
      rw [Set.mem_singleton_iff.mp hd]; exact Set.mem_insert _ _
    · exact absurd hwu (by decide)
    · exact hd
  struct w :=
    { funMap := fun f _ ↦ nomatch f
      RelMap := fun {l} R xs ↦ match l, R with
        | 1, _ => (xs 0).1 = 0
        | _ + 2, R => nomatch R
        | 0, R => nomatch R }
  trans_funMap _ f _ := nomatch f

/-- Carrier induced by `bfCounterSubsetCarrier`. -/
@[expose] def bfCounterCarrier : ModalKripkeCarrier bfCounterLang Bool :=
  bfCounterSubsetCarrier.toModalKripkeCarrier

instance instIsQS4BfCounterCarrier : IsQS4 bfCounterCarrier :=
  bfCounterSubsetCarrier.isQS4 (fun w ↦ le_refl w)
    (fun {w u v} (h₁ : w ≤ u) (h₂ : u ≤ v) ↦ show w ≤ v from le_trans h₁ h₂)

theorem not_validIn_bf_bfCounterCarrier : ¬ bfCounterCarrier.ValidIn bfCounterFormula := by
  intro hv
  have h0 := hv false Empty.elim Fin.elim0
  have hpre : bfCounterCarrier.Satisfies false Empty.elim Fin.elim0
      (BoundedFormula.rel (by change (if (1 : ℕ) = 1 then Unit else Empty); exact ())
        ![bvar 0]).box.all := by
    intro d u hwu
    have hdv : d.1 ∈ ({0} : Set (Fin 2)) := d.2
    exact Set.mem_singleton_iff.mp hdv
  have hcon := h0 hpre (u := true) (by change (false : Bool) ≤ true; decide) ⟨1, by
    change (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2))
    simp⟩
  have hneq : (1 : Fin 2) = 0 := hcon
  exact absurd hneq (by decide)

theorem not_validQS4_bf : ¬ ValidQS4.{0, 0, 0, 0, 0} bfCounterFormula :=
  fun hv ↦ not_validIn_bf_bfCounterCarrier (hv bfCounterCarrier)

/-- Signature with a single `0`-ary proposition symbol `p` (`()` at arity `0`). -/
@[expose] def propZeroLang : Language.{0, 0} :=
  Language.mk (fun _ ↦ Empty) (fun l ↦ if l = 0 then Unit else Empty)

/-- Propositional `0`-ary atom `p` in `propZeroLang`. -/
@[expose] def propZeroAtom : Sentence propZeroLang :=
  BoundedFormula.rel (by change (if (0 : ℕ) = 0 then Unit else Empty); exact ()) Fin.elim0

/-- Non-reflexive two-world `QK` countermodel refuting `□p → p`. -/
@[expose] def tCounterCarrier : ModalKripkeCarrier propZeroLang Bool where
  rel := {p : Bool × Bool | p.1 = false ∧ p.2 = true}
  domain _ := Unit
  struct w :=
    { funMap := fun f _ ↦ nomatch f
      RelMap := fun {l} R _ ↦ match l, R with
        | 0, _ => w = true
        | _ + 1, R => nomatch R }
  trans _ _ := ()

instance instIsQKTCounterCarrier : IsQK tCounterCarrier where
  nonempty_domain _ := ⟨()⟩
  trans_funMap _ f _ := nomatch f

theorem not_validIn_axiomT_tCounterCarrier :
    ¬ tCounterCarrier.ValidIn (propZeroAtom.box.imp propZeroAtom) := by
  intro hv
  have h0 := hv false Empty.elim Fin.elim0
  have hbox : tCounterCarrier.Satisfies false Empty.elim Fin.elim0 propZeroAtom.box := by
    intro u hwu; exact hwu.2
  have hp : (false : Bool) = true := h0 hbox
  exact Bool.false_ne_true hp

theorem not_validQK_axiomT : ¬ ValidQK.{0, 0, 0, 0, 0} (propZeroAtom.box.imp propZeroAtom) :=
  fun hv ↦ not_validIn_axiomT_tCounterCarrier (hv tCounterCarrier)

/-- Reflexive non-transitive three-world `QK` countermodel refuting `□p → □□p`. -/
@[expose] def fourCounterCarrier : ModalKripkeCarrier propZeroLang (Fin 3) where
  rel := {p : Fin 3 × Fin 3 | p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2)}
  domain _ := Unit
  struct w :=
    { funMap := fun f _ ↦ nomatch f
      RelMap := fun {l} R _ ↦ match l, R with
        | 0, _ => w ≠ 2
        | _ + 1, R => nomatch R }
  trans _ _ := ()

instance instIsQKFourCounterCarrier : IsQK fourCounterCarrier where
  nonempty_domain _ := ⟨()⟩
  trans_funMap _ f _ := nomatch f

theorem fourCounterCarrier_rel_refl (w : Fin 3) : (w, w) ∈ fourCounterCarrier.rel := Or.inl rfl

theorem not_satisfies_axiom4_fourCounterCarrier :
    ¬ fourCounterCarrier.ValidIn (propZeroAtom.box.imp propZeroAtom.box.box) := by
  intro hv
  have h0 := hv 0 Empty.elim Fin.elim0
  have hbox : fourCounterCarrier.Satisfies 0 Empty.elim Fin.elim0 propZeroAtom.box := by
    intro u hwu
    rcases hwu with h0u | ⟨_, h1u⟩ | ⟨h01, _⟩
    · have hu : u = 0 := h0u.symm
      subst hu
      exact show (0 : Fin 3) ≠ 2 by decide
    · have hu : u = 1 := h1u
      subst hu
      exact show (1 : Fin 3) ≠ 2 by decide
    · exact absurd h01 (by simp)
  have h1 := h0 hbox (u := (1 : Fin 3)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hboxbox : (2 : Fin 3) ≠ 2 := h1 (u := (2 : Fin 3)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  exact hboxbox rfl

end Countermodels

end QuantifiedModal

end PaperLib
