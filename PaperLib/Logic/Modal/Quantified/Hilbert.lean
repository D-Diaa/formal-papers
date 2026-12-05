/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Quantified.Semantics
public import PaperLib.Logic.ProofTheory.HilbertCompleteness

/-!
# Quantified Modal Hilbert Calculi, Combinators, and Kripke Soundness

Hilbert-style deductive calculi `Provable S A φ` for quantified modal logics parameterized by a
modal axiom specification `S : ModalSystemSpec` (`QK`, `QT`, `QK4`, `QS4`) over an arbitrary
first-order language `L : FirstOrder.Language.{u, v}` and free-variable type `α : Type u'` at
arbitrary bound depth `n : ℕ`. Establishes cut admissibility, monotonicity, syntactic compactness,
classical propositional tautology lifting, modal and existential combinators, Prior's theorem
(`CBF`), universal-closure equivalences, the closed-formula `□`-deduction theorem in `QS4`,
soundness over expanding-domain `QK` and `QS4` Kripke carriers, and syntactic separations
(`⊬_QS4 BF`, `⊬_QK □p → p`, `⊬_QT □p → □□p`).

## Main definitions

- `PaperLib.QuantifiedModal.ModalSystemSpec`, `modalK`, `modalT`, `modalK4`, `modalS4`
- `PaperLib.QuantifiedModal.BoundedFormula.liftSentence`
- `PaperLib.QuantifiedModal.BoundedFormula.Provable`, `ProvableS4`, `PropForm.toModalFormula`

## Main results

- `PaperLib.QuantifiedModal.BoundedFormula.Provable.of_forall_provable`, `Provable.mono`,
  `Provable.mono_spec`, `Provable.exists_finset_subset`
- `PaperLib.QuantifiedModal.BoundedFormula.Provable.of_propForm_semanticEntails`, `box_mono`,
  `box_and_of_and_box`, `box_or_of_or_box`, `exIntro`, `exElim`, `cbf`, `ex_box_imp_box_ex`
- `PaperLib.QuantifiedModal.BoundedFormula.provable_alls_iff`, `provable_univCloseList_iff`,
  `provable_qs4_box_imp_iff`, `provable_imp_liftSentence_of_persistent`
- `PaperLib.QuantifiedModal.BoundedFormula.Provable.validIn`, `sound_qk`, `sound_qs4`,
  `not_provable_qs4_bf`, `not_provable_qk_axiomT`, `not_provable_qt_axiom4`

## References

- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- M. Fitting and R. L. Mendelsohn, *First-Order Modal Logic*, Kluwer Academic Publishers, 1998.

## Tags

quantified modal logic, Hilbert calculus, QS4, Converse Barcan Formula, Barcan Formula, soundness
-/

public section

universe u u' v v' w z

namespace PaperLib

namespace QuantifiedModal

open FirstOrder FirstOrder.Language

/-! ### 1. Modal System Specifications and Sentence Lifting -/

/-- Specification `(bT, b4)` selecting whether the reflexivity schema `(T)` and transitivity schema
`(4)` are active in a quantified modal Hilbert calculus. -/
@[ext] structure ModalSystemSpec where
  /-- Activates modal reflexivity `(T) : □φ → φ`. -/
  bT : Bool
  /-- Activates modal transitivity `(4) : □φ → □□φ`. -/
  b4 : Bool
  deriving DecidableEq

/-- Quantified modal system `QK` (`bT = false`, `b4 = false`). -/
@[expose] def modalK : ModalSystemSpec := ⟨false, false⟩

/-- Quantified modal system `QT` (`bT = true`, `b4 = false`). -/
@[expose] def modalT : ModalSystemSpec := ⟨true, false⟩

/-- Quantified modal system `QK4` (`bT = false`, `b4 = true`). -/
@[expose] def modalK4 : ModalSystemSpec := ⟨false, true⟩

/-- Quantified modal system `QS4` (`bT = true`, `b4 = true`). -/
@[expose] def modalS4 : ModalSystemSpec := ⟨true, true⟩

instance : LE ModalSystemSpec where
  le S S' := (S.bT = true → S'.bT = true) ∧ (S.b4 = true → S'.b4 = true)

theorem ModalSystemSpec.le_refl (S : ModalSystemSpec) : S ≤ S :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem ModalSystemSpec.le_trans {S₁ S₂ S₃ : ModalSystemSpec} (h₁ : S₁ ≤ S₂) (h₂ : S₂ ≤ S₃) :
    S₁ ≤ S₃ :=
  ⟨fun h ↦ h₂.1 (h₁.1 h), fun h ↦ h₂.2 (h₁.2 h)⟩

namespace BoundedFormula

section LiftSentence

variable {L : Language.{u, v}} {α : Type u'}

/-- Lifts a `0`-bound formula `σ : Formula L α` to bound level `n` by iterated `liftAt 1`. -/
@[expose] def liftSentence : ∀ (n : ℕ), Formula L α → BoundedFormula L α n
  | 0, σ => σ
  | n + 1, σ => (liftSentence n σ).liftAt 1 n

@[simp, grind =] lemma liftSentence_zero (σ : Formula L α) : liftSentence 0 σ = σ := rfl
@[simp, grind =] lemma liftSentence_succ (n : ℕ) (σ : Formula L α) :
    liftSentence (n + 1) σ = (liftSentence n σ).liftAt 1 n := rfl
lemma liftSentence_one (σ : Formula L α) : liftSentence 1 σ = σ.liftAt 1 0 := rfl

@[simp, grind =] theorem freeVarSet_liftSentence (n : ℕ) (σ : Formula L α) :
    (liftSentence n σ).freeVarSet = σ.freeVarSet := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem freeVarFinset_liftSentence [DecidableEq α] (n : ℕ) (σ : Formula L α) :
    (liftSentence n σ).freeVarFinset = σ.freeVarFinset := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem liftSentence_falsum (n : ℕ) :
    liftSentence n (falsum : Formula L α) = falsum := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem liftSentence_imp (n : ℕ) (φ ψ : Formula L α) :
    liftSentence n (φ.imp ψ) = (liftSentence n φ).imp (liftSentence n ψ) := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem liftSentence_box (n : ℕ) (φ : Formula L α) :
    liftSentence n φ.box = (liftSentence n φ).box := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

@[simp, grind =] theorem liftSentence_top (n : ℕ) :
    liftSentence n (top : Formula L α) = top := by simp [top_def]

@[simp, grind =] theorem liftSentence_neg (n : ℕ) (φ : Formula L α) :
    liftSentence n φ.neg = (liftSentence n φ).neg := by simp [neg_def]

@[simp, grind =] theorem liftSentence_and (n : ℕ) (φ ψ : Formula L α) :
    liftSentence n (φ.and ψ) = (liftSentence n φ).and (liftSentence n ψ) := by
      simp [and_def, neg_def]

@[simp, grind =] theorem liftSentence_or (n : ℕ) (φ ψ : Formula L α) :
    liftSentence n (φ.or ψ) = (liftSentence n φ).or (liftSentence n ψ) := by simp [or_def, neg_def]

@[simp, grind =] theorem liftSentence_bigAnd (n : ℕ) (fs : List (Formula L α)) :
    liftSentence n (bigAnd fs) = bigAnd (fs.map (liftSentence n)) := by
  induction fs with | nil => simp | cons _ _ ih => simp [ih]

end LiftSentence

/-! ### 2. Quantified Modal Hilbert Calculi -/

/-- Quantified modal Hilbert provability `Provable S A φ` in modal specification `S` from
`0`-bound axiom set `A : Set (Formula L α)` at arbitrary bound depth `n`. -/
inductive Provable {L : Language.{u, v}} {α : Type u'} (S : ModalSystemSpec)
    (A : Set (Formula L α)) : ∀ {n : ℕ}, BoundedFormula L α n → Prop
  /-- Axiom / hypothesis lookup at bound depth `0`. -/
  | hyp {φ : Formula L α} (h : φ ∈ A) : Provable S A φ
  /-- Modus ponens at arbitrary bound depth `n`. -/
  | mp {n : ℕ} {φ ψ : BoundedFormula L α n} :
      Provable S A (φ.imp ψ) → Provable S A φ → Provable S A ψ
  /-- Modal necessitation at arbitrary bound depth `n`. -/
  | nec {n : ℕ} {φ : BoundedFormula L α n} : Provable S A φ → Provable S A φ.box
  /-- Bound universal generalization over the outermost bound variable. -/
  | gen {n : ℕ} {φ : BoundedFormula L α (n + 1)} : Provable S A φ → Provable S A φ.all
  /-- Free-variable universal generalization at bound depth `0`. -/
  | genFree [DecidableEq α] (x : α) {φ : Formula L α} :
      Provable S A φ → Provable S A (φ.abstractVar x).all
  /-- Weakening by introducing a vacuous bound variable at index `n`. -/
  | weaken {n : ℕ} {φ : BoundedFormula L α n} :
      Provable S A φ → Provable S A (φ.liftAt 1 n)
  /-- Propositional implication axiom `(I1)`: `φ → (ψ → φ)`. -/
  | propI1 {n : ℕ} (φ ψ : BoundedFormula L α n) : Provable S A (φ.imp (ψ.imp φ))
  /-- Propositional implication distribution `(I2)`:
  `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | propI2 {n : ℕ} (φ ψ χ : BoundedFormula L α n) :
      Provable S A ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Classical double-negation elimination `(DNE)`: `¬¬φ → φ`. -/
  | propDNE {n : ℕ} (φ : BoundedFormula L α n) : Provable S A (φ.neg.neg.imp φ)
  /-- Modal distribution schema `(K)`: `□(φ → ψ) → (□φ → □ψ)`. -/
  | axiomK {n : ℕ} (φ ψ : BoundedFormula L α n) :
      Provable S A ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Modal reflexivity schema `(T)`: `□φ → φ`, active when `S.bT = true`. -/
  | axiomT {n : ℕ} (hT : S.bT = true) (φ : BoundedFormula L α n) : Provable S A (φ.box.imp φ)
  /-- Modal transitivity schema `(4)`: `□φ → □□φ`, active when `S.b4 = true`. -/
  | axiom4 {n : ℕ} (h4 : S.b4 = true) (φ : BoundedFormula L α n) :
      Provable S A (φ.box.imp φ.box.box)
  /-- Universal instantiation: `(∀ x, φ) → φ[t]`. -/
  | allInst {n : ℕ} (φ : BoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
      Provable S A (φ.all.imp (φ.substLast t))
  /-- Universal distribution across implication: `∀(φ → ψ) → (∀φ → ∀ψ)`. -/
  | allDist {n : ℕ} (φ ψ : BoundedFormula L α (n + 1)) :
      Provable S A ((φ.imp ψ).all.imp (φ.all.imp ψ.all))
  /-- Vacuous universal introduction: `φ → ∀(↑^1_n φ)`. -/
  | allVac {n : ℕ} (φ : BoundedFormula L α n) : Provable S A (φ.imp (φ.liftAt 1 n).all)
  /-- Nonempty-domain schema: `∀(↑^1_n φ) → φ`. -/
  | allNonempty {n : ℕ} (φ : BoundedFormula L α n) : Provable S A ((φ.liftAt 1 n).all.imp φ)

/-- Provability in quantified `QS4` from `A`. -/
@[expose] def ProvableS4 {L : Language.{u, v}} {α : Type u'} (A : Set (Formula L α))
    {n : ℕ} (φ : BoundedFormula L α n) : Prop :=
  Provable modalS4 A φ

lemma provableS4_def {L : Language.{u, v}} {α : Type u'} (A : Set (Formula L α))
    {n : ℕ} (φ : BoundedFormula L α n) : ProvableS4 A φ = Provable modalS4 A φ := rfl

namespace Provable

section Structural

variable {L : Language.{u, v}} {α : Type u'}

/-- Cut admissibility and system-extension lifting for `Provable`. -/
theorem of_forall_provable {S S' : ModalSystemSpec} (hSS' : S ≤ S')
    {A A' : Set (Formula L α)} {n : ℕ} {φ : BoundedFormula L α n} (h : Provable S A φ)
    (hA : ∀ σ ∈ A, Provable S' A' σ) : Provable S' A' φ := by
  induction h with
  | hyp hm => exact hA _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih | gen _ ih => exact .gen ih
  | genFree x _ ih => exact .genFree x ih | weaken _ ih => exact .weaken ih
  | propI1 φ ψ => exact .propI1 φ ψ | propI2 φ ψ χ => exact .propI2 φ ψ χ
  | propDNE φ => exact .propDNE φ | axiomK φ ψ => exact .axiomK φ ψ
  | axiomT hT φ => exact .axiomT (hSS'.1 hT) φ | axiom4 h4 φ => exact .axiom4 (hSS'.2 h4) φ
  | allInst φ t => exact .allInst φ t | allDist φ ψ => exact .allDist φ ψ
  | allVac φ => exact .allVac φ | allNonempty φ => exact .allNonempty φ

/-- Monotonicity of `Provable` under hypothesis inclusion `A ⊆ A'`. -/
theorem mono {S : ModalSystemSpec} {A A' : Set (Formula L α)} (hsub : A ⊆ A') {n : ℕ}
    {φ : BoundedFormula L α n} (h : Provable S A φ) : Provable S A' φ :=
  h.of_forall_provable (ModalSystemSpec.le_refl S) fun _ hm ↦ .hyp (hsub hm)

/-- Monotonicity of `Provable` under modal system inclusion `S ≤ S'`. -/
theorem mono_spec {S S' : ModalSystemSpec} (hSS' : S ≤ S') {A : Set (Formula L α)} {n : ℕ}
    {φ : BoundedFormula L α n} (h : Provable S A φ) : Provable S' A φ :=
  h.of_forall_provable hSS' fun _ hm ↦ .hyp hm

/-- Syntactic compactness: every derivation uses only finitely many formulas of `A`. -/
theorem exists_finset_subset {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    {φ : BoundedFormula L α n} (h : Provable S A φ) :
    ∃ F : Finset (Formula L α), (↑F : Set (Formula L α)) ⊆ A ∧ Provable S (↑F) φ := by
  classical
  induction h with
  | @hyp σ hσ => exact ⟨{σ}, by simpa using hσ,
    .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self σ))⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hsub₁, h₁⟩; rcases ih₂ with ⟨F₂, hsub₂, h₂⟩
    exact ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hsub₁ hsub₂,
      .mp (h₁.mono (by simp)) (h₂.mono (by simp))⟩
  | nec _ ih => rcases ih with ⟨F, hsub, h'⟩; exact ⟨F, hsub, .nec h'⟩
  | gen _ ih => rcases ih with ⟨F, hsub, h'⟩; exact ⟨F, hsub, .gen h'⟩
  | genFree x _ ih => rcases ih with ⟨F, hsub, h'⟩; exact ⟨F, hsub, .genFree x h'⟩
  | weaken _ ih => rcases ih with ⟨F, hsub, h'⟩; exact ⟨F, hsub, .weaken h'⟩
  | propI1 φ ψ => exact ⟨∅, by simp, .propI1 φ ψ⟩
  | propI2 φ ψ χ => exact ⟨∅, by simp, .propI2 φ ψ χ⟩
  | propDNE φ => exact ⟨∅, by simp, .propDNE φ⟩ | axiomK φ ψ => exact ⟨∅, by simp, .axiomK φ ψ⟩
  | axiomT hT φ => exact ⟨∅, by simp, .axiomT hT φ⟩
  | axiom4 h4 φ => exact ⟨∅, by simp, .axiom4 h4 φ⟩
  | allInst φ t => exact ⟨∅, by simp, .allInst φ t⟩
  | allDist φ ψ => exact ⟨∅, by simp, .allDist φ ψ⟩
  | allVac φ => exact ⟨∅, by simp, .allVac φ⟩ | allNonempty φ => exact ⟨∅, by simp, .allNonempty φ⟩

/-- Compactness equivalence for `Provable S A φ`. -/
theorem iff_exists_finset_subset {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    {φ : BoundedFormula L α n} :
    Provable S A φ ↔
      ∃ F : Finset (Formula L α), (↑F : Set (Formula L α)) ⊆ A ∧ Provable S (↑F) φ :=
  ⟨exists_finset_subset, fun ⟨_, hsub, hF⟩ ↦ hF.mono hsub⟩

/-- Iterated bound weakening lifts any `0`-bound theorem `σ` to `liftSentence n σ`. -/
theorem liftSentence_of_provable {S : ModalSystemSpec} {A : Set (Formula L α)} {σ : Formula L α}
    (h : Provable S A σ) : ∀ n : ℕ, Provable S A (liftSentence n σ)
  | 0 => h
  | n + 1 => .weaken (liftSentence_of_provable h n)

end Structural

end Provable

/-! ### 3. Classical Propositional Lifting, Modal Combinators, and Prior's Theorem -/

section PropLifting

open BoundedFormula

/-- Instantiates a classical propositional formula `θ : PropForm P` at depth `n` along
`v : P → BoundedFormula L α n`. -/
@[expose] def PropForm.toModalFormula {P : Type w} {L : Language.{u, v}} {α : Type u'}
    {n : ℕ} (v : P → BoundedFormula L α n) : _root_.PropForm P → BoundedFormula L α n
  | .var a => v a
  | .bot => .falsum
  | .imp φ ψ => (PropForm.toModalFormula v φ).imp (PropForm.toModalFormula v ψ)

@[simp, grind =] lemma toModalFormula_var {P : Type w} {L : Language.{u, v}} {α : Type u'}
    {n : ℕ} (v : P → BoundedFormula L α n) (a : P) : PropForm.toModalFormula v (.var a) = v a := rfl
@[simp, grind =] lemma toModalFormula_bot {P : Type w} {L : Language.{u, v}} {α : Type u'}
    {n : ℕ} (v : P → BoundedFormula L α n) :
    PropForm.toModalFormula v (.bot : _root_.PropForm P) = .falsum := rfl
@[simp, grind =] lemma toModalFormula_imp {P : Type w} {L : Language.{u, v}} {α : Type u'}
    {n : ℕ} (v : P → BoundedFormula L α n) (φ ψ : _root_.PropForm P) :
    PropForm.toModalFormula v (φ.imp ψ) =
      (PropForm.toModalFormula v φ).imp (PropForm.toModalFormula v ψ) := rfl

private lemma provable_toModalFormula_of_hilbertDeriv {P : Type w} {L : Language.{u, v}}
    {α : Type u'} {n : ℕ} {S : ModalSystemSpec} {A : Set (Formula L α)}
    (v : P → BoundedFormula L α n) {Γ : Set (_root_.PropForm P)} {θ : _root_.PropForm P}
    (d : HilbertDeriv Γ θ) (hΓ : ∀ ψ ∈ Γ, Provable S A (PropForm.toModalFormula v ψ)) :
    Provable S A (PropForm.toModalFormula v θ) := by
  induction d with
  | ax h => exact hΓ _ h | k _ _ => exact .propI1 _ _ | s _ _ _ => exact .propI2 _ _ _
  | dne _ => exact .propDNE _ | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Lifts classical propositional Hilbert provability `PropForm.HilbertProves Γ θ` into
`Provable S A` at arbitrary bound depth `n`. -/
theorem Provable.of_propForm_hilbertProves {P : Type w} {L : Language.{u, v}} {α : Type u'}
    {n : ℕ} {S : ModalSystemSpec} {A : Set (Formula L α)} (v : P → BoundedFormula L α n)
    {Γ : Set (_root_.PropForm P)} {θ : _root_.PropForm P} (h : _root_.PropForm.HilbertProves Γ θ)
    (hΓ : ∀ ψ ∈ Γ, Provable S A (PropForm.toModalFormula v ψ)) :
    Provable S A (PropForm.toModalFormula v θ) :=
  let ⟨d⟩ := h; provable_toModalFormula_of_hilbertDeriv v d hΓ

/-- Lifts any classical propositional tautology (or Boolean semantic entailment) into
`Provable S A` at arbitrary bound depth `n`. -/
theorem Provable.of_propForm_semanticEntails {P : Type w} {L : Language.{u, v}} {α : Type u'}
    {n : ℕ} {S : ModalSystemSpec} {A : Set (Formula L α)} (v : P → BoundedFormula L α n)
    {Γ : Set (_root_.PropForm P)} {θ : _root_.PropForm P}
    (h : _root_.PropForm.SemanticEntails Γ θ)
    (hΓ : ∀ ψ ∈ Γ, Provable S A (PropForm.toModalFormula v ψ)) :
    Provable S A (PropForm.toModalFormula v θ) :=
  Provable.of_propForm_hilbertProves v
    ((_root_.PropForm.hilbertProves_iff_semanticEntails Γ θ).mpr h) hΓ

private abbrev pv {k : ℕ} (i : Fin k) : _root_.PropForm (Fin k) := _root_.PropForm.var i

private lemma provable_taut {k : ℕ} {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {S : ModalSystemSpec} {A : Set (Formula L α)} (v : Fin k → BoundedFormula L α n)
    (θ : _root_.PropForm (Fin k)) (h : ∀ w : Fin k → Bool, θ.eval w = true) :
    Provable S A (PropForm.toModalFormula v θ) :=
  Provable.of_propForm_semanticEntails v (fun w _ ↦ h w)
    (fun _ hm ↦ False.elim (Set.notMem_empty _ hm))

end PropLifting

namespace Provable

section Combinators

variable {L : Language.{u, v}} {α : Type u'} {S : ModalSystemSpec} {A : Set (Formula L α)}
  {n : ℕ}

/-- Implication reflexivity `φ → φ` at arbitrary bound depth `n`. -/
theorem imp_refl (φ : BoundedFormula L α n) : Provable S A (φ.imp φ) :=
  .mp (.mp (.propI2 φ (φ.imp φ) φ) (.propI1 φ (φ.imp φ))) (.propI1 φ φ)

/-- Implication transitivity `(φ → ψ) → (ψ → χ) → (φ → χ)` at depth `n`. -/
theorem imp_trans {φ ψ χ : BoundedFormula L α n}
    (h₁ : Provable S A (φ.imp ψ)) (h₂ : Provable S A (ψ.imp χ)) : Provable S A (φ.imp χ) :=
  .mp (.mp (.propI2 φ ψ χ) (.mp (.propI1 (ψ.imp χ) φ) h₂)) h₁

/-- Verum `⊤` is provable at arbitrary bound depth `n`. -/
theorem top : Provable S A (BoundedFormula.top : BoundedFormula L α n) := by
  rw [top_def]; exact imp_refl falsum

/-- Ex falso quodlibet `⊥ → φ` at arbitrary bound depth `n`. -/
theorem efq (φ : BoundedFormula L α n) : Provable S A (falsum.imp φ) :=
  imp_trans (.propI1 falsum φ.neg) (.propDNE φ)

/-- Classical contraposition `(φ → ψ) → (¬ψ → ¬φ)` at depth `n`. -/
theorem contrapose {φ ψ : BoundedFormula L α n} (h : Provable S A (φ.imp ψ)) :
    Provable S A (ψ.neg.imp φ.neg) :=
  .mp (provable_taut ![φ, ψ] ((pv 0 |>.imp (pv 1)).imp (((pv 1).imp .bot).imp ((pv 0).imp .bot)))
    (by decide)) h

/-- Reverse classical contraposition `(¬ψ → ¬φ) → (φ → ψ)` at depth `n`. -/
theorem of_contrapose {φ ψ : BoundedFormula L α n} (h : Provable S A (ψ.neg.imp φ.neg)) :
    Provable S A (φ.imp ψ) :=
  .mp (provable_taut ![φ, ψ] ((((pv 1).imp .bot).imp ((pv 0).imp .bot)).imp ((pv 0).imp (pv 1)))
    (by decide)) h

/-- Conjunction introduction at depth `n`. -/
theorem and_intro {φ ψ : BoundedFormula L α n}
    (h₁ : Provable S A φ) (h₂ : Provable S A ψ) : Provable S A (φ.and ψ) :=
  .mp (.mp (provable_taut ![φ, ψ]
    ((pv 0).imp ((pv 1).imp ((((pv 0).imp ((pv 1).imp .bot))).imp .bot))) (by decide)) h₁) h₂

/-- Conjunction left elimination at depth `n`. -/
theorem and_elim_left {φ ψ : BoundedFormula L α n} (h : Provable S A (φ.and ψ)) : Provable S A φ :=
  .mp (provable_taut ![φ, ψ] (((((pv 0).imp ((pv 1).imp .bot))).imp .bot).imp (pv 0))
    (by decide)) h

/-- Conjunction right elimination at depth `n`. -/
theorem and_elim_right {φ ψ : BoundedFormula L α n} (h : Provable S A (φ.and ψ)) : Provable S A ψ :=
  .mp (provable_taut ![φ, ψ] (((((pv 0).imp ((pv 1).imp .bot))).imp .bot).imp (pv 1))
    (by decide)) h

/-- Disjunction left introduction at depth `n`. -/
theorem or_inl (φ ψ : BoundedFormula L α n) : Provable S A (φ.imp (φ.or ψ)) :=
  provable_taut ![φ, ψ] ((pv 0).imp (((pv 0).imp .bot).imp (pv 1))) (by decide)

/-- Disjunction right introduction at depth `n`. -/
theorem or_inr (φ ψ : BoundedFormula L α n) : Provable S A (ψ.imp (φ.or ψ)) := .propI1 ψ φ.neg

/-- Disjunction elimination at depth `n`. -/
theorem or_elim {φ ψ χ : BoundedFormula L α n} (h₁ : Provable S A (φ.imp χ))
    (h₂ : Provable S A (ψ.imp χ)) (h₃ : Provable S A (φ.or ψ)) : Provable S A χ :=
  .mp (.mp (.mp (provable_taut ![φ, ψ, χ] (((pv 0).imp (pv 2)).imp
    (((pv 1).imp (pv 2)).imp ((((pv 0).imp .bot).imp (pv 1)).imp (pv 2)))) (by decide)) h₁) h₂) h₃

/-- Biconditional introduction at depth `n`. -/
theorem biimp_intro {φ ψ : BoundedFormula L α n} (h₁ : Provable S A (φ.imp ψ))
    (h₂ : Provable S A (ψ.imp φ)) : Provable S A (φ.biimp ψ) := and_intro h₁ h₂

/-- Biconditional left elimination at depth `n`. -/
theorem biimp_elim_left {φ ψ : BoundedFormula L α n} (h : Provable S A (φ.biimp ψ)) :
    Provable S A (φ.imp ψ) := and_elim_left h

/-- Biconditional right elimination at depth `n`. -/
theorem biimp_elim_right {φ ψ : BoundedFormula L α n} (h : Provable S A (φ.biimp ψ)) :
    Provable S A (ψ.imp φ) := and_elim_right h

/-- Uncurrying combinator `((χ → (φ → ψ)) → ((χ ∧ φ) → ψ))` at depth `n`. -/
theorem imp_imp_to_and_imp (χ φ ψ : BoundedFormula L α n) :
    Provable S A ((χ.imp (φ.imp ψ)).imp ((χ.and φ).imp ψ)) :=
  provable_taut ![χ, φ, ψ] (((pv 0).imp ((pv 1).imp (pv 2))).imp
    ((((((pv 0).imp ((pv 1).imp .bot))).imp .bot)).imp (pv 2))) (by decide)

/-- Currying combinator `(((χ ∧ φ) → ψ) → (χ → (φ → ψ)))` at depth `n`. -/
theorem and_imp_to_imp_imp (χ φ ψ : BoundedFormula L α n) :
    Provable S A (((χ.and φ).imp ψ).imp (χ.imp (φ.imp ψ))) :=
  provable_taut ![χ, φ, ψ] (((((((pv 0).imp ((pv 1).imp .bot))).imp .bot)).imp (pv 2)).imp
    ((pv 0).imp ((pv 1).imp (pv 2)))) (by decide)

/-- Classical absorption `(¬φ → φ) → φ` at depth `n`. -/
theorem neg_imp_self_imp (φ : BoundedFormula L α n) : Provable S A ((φ.neg.imp φ).imp φ) :=
  provable_taut ![φ] ((((pv 0).imp .bot).imp (pv 0)).imp (pv 0)) (by decide)

/-- Finite conjunction `bigAnd fs` is provable iff every conjunct in `fs` is provable. -/
theorem bigAnd_iff {fs : List (BoundedFormula L α n)} :
    Provable S A (bigAnd fs) ↔ ∀ φ ∈ fs, Provable S A φ := by
  induction fs with
  | nil => simp [top]
  | cons φ fs ih =>
    simp only [bigAnd_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h ↦ ⟨and_elim_left h, ih.mp (and_elim_right h)⟩, fun ⟨h₁,
      h₂⟩ ↦ and_intro h₁ (ih.mpr h₂)⟩

/-- Modal distribution under implication: `A ⊢_S φ → ψ` implies `A ⊢_S □φ → □ψ`. -/
theorem box_mono {φ ψ : BoundedFormula L α n} (h : Provable S A (φ.imp ψ)) :
    Provable S A (φ.box.imp ψ.box) := .mp (.axiomK φ ψ) (.nec h)

/-- Modal box distributes over conjunction introduction `(□φ ∧ □ψ) → □(φ ∧ ψ)`. -/
theorem box_and_of_and_box (φ ψ : BoundedFormula L α n) :
    Provable S A ((φ.box.and ψ.box).imp (φ.and ψ).box) :=
  .mp (imp_imp_to_and_imp φ.box ψ.box (φ.and ψ).box) (imp_trans
    (box_mono (provable_taut ![φ, ψ] ((pv 0).imp ((pv 1).imp ((((pv 0).imp
      ((pv 1).imp .bot))).imp .bot))) (by decide))) (.axiomK ψ (φ.and ψ)))

/-- Modal box lifts disjunction introduction `(□φ ∨ □ψ) → □(φ ∨ ψ)`. -/
theorem box_or_of_or_box (φ ψ : BoundedFormula L α n) :
    Provable S A ((φ.box.or ψ.box).imp (φ.or ψ).box) :=
  .mp (.mp (provable_taut ![φ.box, ψ.box, (φ.or ψ).box] (((pv 0).imp (pv 2)).imp
    (((pv 1).imp (pv 2)).imp ((((pv 0).imp .bot).imp (pv 1)).imp (pv 2)))) (by decide))
    (box_mono (or_inl φ ψ))) (box_mono (or_inr φ ψ))

/-- Universal monotonicity: `A ⊢_S φ → ψ` at depth `n + 1` lifts to `A ⊢_S ∀φ → ∀ψ`. -/
theorem all_imp_all {φ ψ : BoundedFormula L α (n + 1)} (h : Provable S A (φ.imp ψ)) :
    Provable S A (φ.all.imp ψ.all) := .mp (.allDist φ ψ) (.gen h)

/-- Existential introduction `(∃-Intro)`: `A ⊢_S φ[t] → ∃φ`. -/
theorem exIntro (φ : BoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    Provable S A ((φ.substLast t).imp φ.ex) := by
  have hinst : Provable S A (φ.neg.all.imp (φ.neg.substLast t)) := .allInst φ.neg t
  rw [substLast_neg] at hinst; rw [ex_def]
  exact .mp (provable_taut ![φ.substLast t, φ.neg.all]
    (((pv 1).imp ((pv 0).imp .bot)).imp ((pv 0).imp ((pv 1).imp .bot))) (by decide)) hinst

/-- Existential elimination `(∃-Elim)`: `A ⊢_S ∀(φ → ↑^1_n θ) → (∃φ → θ)`. -/
theorem exElim (φ : BoundedFormula L α (n + 1)) (θ : BoundedFormula L α n) :
    Provable S A ((φ.imp (θ.liftAt 1 n)).all.imp (φ.ex.imp θ)) := by
  have hcon : Provable S A ((φ.imp (θ.liftAt 1 n)).imp ((θ.neg.liftAt 1 n).imp φ.neg)) := by
    rw [liftAt_neg]
    exact provable_taut ![φ, θ.liftAt 1 n]
      (((pv 0).imp (pv 1)).imp (((pv 1).imp .bot).imp ((pv 0).imp .bot))) (by decide)
  have hdist := imp_trans (all_imp_all hcon) (.allDist (θ.neg.liftAt 1 n) φ.neg)
  have hstep : Provable S A ((θ.neg.imp (θ.neg.liftAt 1 n).all).imp
      (((θ.neg.liftAt 1 n).all.imp φ.neg.all).imp (φ.ex.imp θ))) := by
    rw [ex_def]
    exact provable_taut ![θ, (θ.neg.liftAt 1 n).all, φ.neg.all]
      ((((pv 0).imp .bot).imp (pv 1)).imp (((pv 1).imp (pv 2)).imp
        (((pv 2).imp .bot).imp (pv 0)))) (by decide)
  exact imp_trans hdist (.mp hstep (.allVac θ.neg))

/-- Prior's Theorem (`CBF`): `A ⊢_S □∀φ → ∀□φ` in every modal system `S` (including `QK`). -/
theorem cbf (φ : BoundedFormula L α (n + 1)) : Provable S A (φ.all.box.imp φ.box.all) := by
  have hinst : Provable S A (((φ.liftAt 1 n).all).imp
      ((φ.liftAt 1 n).substLast (Term.var (.inr (Fin.last n))))) :=
    .allInst (φ.liftAt 1 n) (Term.var (.inr (Fin.last n)))
  rw [substLast_liftAt_one_top, ← liftAt_one_all] at hinst
  have hbox : Provable S A ((φ.all.box.liftAt 1 n).imp φ.box) := by
    rw [liftAt_box]; exact box_mono hinst
  exact imp_trans (.allVac φ.all.box) (all_imp_all hbox)

/-- Existential box persistence: `A ⊢_S ∃□φ → □∃φ` in every modal system `S`. -/
theorem ex_box_imp_box_ex (φ : BoundedFormula L α (n + 1)) :
    Provable S A (φ.box.ex.imp φ.ex.box) := by
  have hex : Provable S A
      (((φ.liftAt 1 n).substLast (Term.var (.inr (Fin.last n)))).imp (φ.liftAt 1 n).ex) :=
    exIntro (φ.liftAt 1 n) (Term.var (.inr (Fin.last n)))
  rw [substLast_liftAt_one_top, ← liftAt_one_ex] at hex
  have hbox : Provable S A (φ.box.imp (φ.ex.box.liftAt 1 n)) := by
    rw [liftAt_box]; exact box_mono hex
  exact .mp (exElim φ.box φ.ex.box) (.gen hbox)

end Combinators

end Provable

/-! ### 4. Universal Closures and Closed-Formula Box Deduction -/

section ClosureAndDeduction

variable {L : Language.{u, v}} {α : Type u'}

/-- Bound universal closure `θ.alls` is provable from `A` iff `θ` is provable from `A`. -/
theorem provable_alls_iff {S : ModalSystemSpec} {A : Set (Formula L α)} :
    ∀ {n : ℕ} (θ : BoundedFormula L α n), Provable S A θ.alls ↔ Provable S A θ
  | 0, _ => Iff.rfl
  | n + 1, θ => by
    rw [alls_succ, provable_alls_iff θ.all]
    refine ⟨fun h ↦ ?_, .gen⟩
    have hw : Provable S A (θ.liftAt 1 n).all := by
      have hw0 : Provable S A (θ.all.liftAt 1 n) := .weaken h
      rwa [liftAt_one_all] at hw0
    have hinst := Provable.mp (.allInst (θ.liftAt 1 n) (Term.var (.inr (Fin.last n)))) hw
    rwa [substLast_liftAt_one_top] at hinst

/-- Universal instantiation onto a free variable `x`: `A ⊢_S (∀ψ) → ψ^x`. -/
theorem provable_all_imp_openVar {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    (ψ : BoundedFormula L α (n + 1)) (x : α) :
    Provable S A (ψ.all.imp (ψ.openVar x)) := by
  rw [openVar_def]; exact .allInst ψ (Term.var (.inl x))

/-- Existential introduction from a free variable `x`: `A ⊢_S ψ^x → ∃ψ`. -/
theorem provable_openVar_imp_ex {S : ModalSystemSpec} {A : Set (Formula L α)} {n : ℕ}
    (ψ : BoundedFormula L α (n + 1)) (x : α) :
    Provable S A ((ψ.openVar x).imp ψ.ex) := by
  rw [openVar_def]; exact Provable.exIntro ψ (Term.var (.inl x))

/-- Universal generalization from a free-variable opening `ψ^x` when `x ∉ ψ.freeVarSet`. -/
theorem provable_all_openVar_imp {S : ModalSystemSpec} {A : Set (Formula L α)}
    (x : α) {ψ : BoundedFormula L α 1} (hx : x ∉ ψ.freeVarSet)
    (h : Provable S A (ψ.openVar x)) : Provable S A ψ.all := by
  classical
  have hgen : Provable S A ((ψ.openVar x).abstractVar x).all := .genFree x h
  rwa [abstractVar_openVar_of_notMem_freeVarSet x ψ hx] at hgen

/-- Free universal closure over any variable list `xs` preserves and reflects provability. -/
theorem provable_univCloseList_iff [DecidableEq α] {S : ModalSystemSpec}
    (A : Set (Formula L α)) (φ : Formula L α) (xs : List α) :
    Provable S A (φ.univCloseList xs) ↔ Provable S A φ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [univCloseList_cons]
    refine ⟨fun h ↦ ih.mp ?_, fun h ↦ .genFree x (ih.mpr h)⟩
    have hinst := Provable.mp (provable_all_imp_openVar ((φ.univCloseList xs).abstractVar x) x) h
    rwa [openVar_abstractVar] at hinst

/-- Persistent closed-formula deduction theorem: if `A ⊢_S σ → □σ` and `σ.freeVarSet = ∅`, then
`insert σ A ⊢_S φ` implies `A ⊢_S (liftSentence n σ).imp φ` at every bound depth `n`. -/
theorem provable_imp_liftSentence_of_persistent {S : ModalSystemSpec}
    {A : Set (Formula L α)} {σ : Formula L α} (hσ : σ.freeVarSet = ∅)
    (hpers : Provable S A (σ.imp σ.box)) :
    ∀ {n : ℕ} {φ : BoundedFormula L α n},
      Provable S (insert σ A) φ → Provable S A ((liftSentence n σ).imp φ)
  | _, _, .hyp (φ := τ) hτ => by
    rcases Set.mem_insert_iff.mp hτ with rfl | hA
    · exact Provable.imp_refl τ
    · exact .mp (.propI1 τ σ) (.hyp hA)
  | n, _, .mp (φ := φ₁) (ψ := φ₂) h₁ h₂ =>
    .mp (.mp (.propI2 (liftSentence n σ) φ₁ φ₂)
      (provable_imp_liftSentence_of_persistent hσ hpers h₁))
      (provable_imp_liftSentence_of_persistent hσ hpers h₂)
  | n, _, .nec (φ := φ) h => by
    have ih := provable_imp_liftSentence_of_persistent hσ hpers h
    have hp : Provable S A ((liftSentence n σ).imp (liftSentence n σ).box) := by
      simpa only [liftSentence_imp, liftSentence_box] using
        Provable.liftSentence_of_provable hpers n
    exact Provable.imp_trans hp (Provable.box_mono ih)
  | n, _, .gen (φ := φ) h => by
    have ih := provable_imp_liftSentence_of_persistent hσ hpers h
    exact Provable.imp_trans (.allVac (liftSentence n σ)) (Provable.all_imp_all ih)
  | _, _, @Provable.genFree _ _ _ _ _ x ξ h => by
    classical
    have ih := provable_imp_liftSentence_of_persistent hσ hpers h
    have hgen : Provable S A (((σ.imp ξ).abstractVar x).all) := .genFree x ih
    have hx : x ∉ σ.freeVarSet := by rw [hσ]; exact Set.notMem_empty x
    rw [abstractVar_imp, abstractVar_liftAt_one_zero_of_notMem x σ hx] at hgen
    exact Provable.imp_trans (.allVac σ) (.mp (.allDist (σ.liftAt 1 0) (ξ.abstractVar x)) hgen)
  | _, _, .weaken (n := n) (φ := φ) h => by
    have hw : Provable S A (((liftSentence n σ).imp φ).liftAt 1 n) :=
      .weaken (provable_imp_liftSentence_of_persistent hσ hpers h)
    rwa [liftAt_imp] at hw
  | n, _, .propI1 φ ψ => .mp (.propI1 _ (liftSentence n σ)) (.propI1 φ ψ)
  | n, _, .propI2 φ ψ χ => .mp (.propI1 _ (liftSentence n σ)) (.propI2 φ ψ χ)
  | n, _, .propDNE φ => .mp (.propI1 _ _) (.propDNE φ)
  | n, _, .axiomK φ ψ => .mp (.propI1 _ _) (.axiomK φ ψ)
  | n, _, .axiomT hT φ => .mp (.propI1 _ _) (.axiomT hT φ)
  | n, _, .axiom4 h4 φ => .mp (.propI1 _ _) (.axiom4 h4 φ)
  | n, _, .allInst φ t => .mp (.propI1 _ _) (.allInst φ t)
  | n, _, .allDist φ ψ => .mp (.propI1 _ _) (.allDist φ ψ)
  | n, _, .allVac φ => .mp (.propI1 _ _) (.allVac φ)
  | n, _, .allNonempty φ => .mp (.propI1 _ _) (.allNonempty φ)

/-- Closed-formula `□`-deduction theorem in `QS4`: if `σ.freeVarSet = ∅`, then
`insert σ A ⊢_QS4 φ ↔ A ⊢_QS4 (□ σ^↑n) → φ` at every bound depth `n`. -/
theorem provable_qs4_box_imp_iff {A : Set (Formula L α)}
    {σ : Formula L α} (hσ : σ.freeVarSet = ∅) {n : ℕ} (φ : BoundedFormula L α n) :
    Provable modalS4 (insert σ A) φ ↔
      Provable modalS4 A ((liftSentence n σ).box.imp φ) := by
  constructor
  · intro h
    have hbox : Provable modalS4 (insert σ.box A) φ :=
      h.of_forall_provable (ModalSystemSpec.le_refl modalS4) fun τ hτ ↦ by
        rcases Set.mem_insert_iff.mp hτ with hEq | hA
        · rw [hEq]; exact .mp (.axiomT rfl σ) (.hyp (Set.mem_insert _ _))
        · exact .hyp (Set.mem_insert_of_mem _ hA)
    have hσbox : σ.box.freeVarSet = ∅ := by simpa only [freeVarSet_box] using hσ
    have himp := provable_imp_liftSentence_of_persistent hσbox (.axiom4 rfl σ) hbox
    rwa [liftSentence_box] at himp
  · intro h
    have hσbox : Provable modalS4 (insert σ A) (liftSentence n σ).box := by
      simpa only [liftSentence_box] using
        Provable.liftSentence_of_provable (.nec (.hyp (Set.mem_insert σ A))) n
    exact .mp (h.mono (Set.subset_insert σ A)) hσbox

/-- Persistent closed-formula deduction equivalence: if `A ⊢_S σ → □σ` and `σ.freeVarSet = ∅`,
then `insert σ A ⊢_S φ ↔ A ⊢_S σ^↑n → φ`. -/
theorem provable_imp_liftSentence_iff {S : ModalSystemSpec}
    {A : Set (Formula L α)} {σ : Formula L α} (hσ : σ.freeVarSet = ∅)
    (hpers : Provable S A (σ.imp σ.box)) {n : ℕ} (φ : BoundedFormula L α n) :
    Provable S (insert σ A) φ ↔ Provable S A ((liftSentence n σ).imp φ) :=
  ⟨provable_imp_liftSentence_of_persistent hσ hpers, fun h ↦
    .mp (h.mono (Set.subset_insert σ A))
      (Provable.liftSentence_of_provable (.hyp (Set.mem_insert σ A)) n)⟩

end ClosureAndDeduction

/-! ### 5. Kripke Soundness and Separation Witnesses -/

section Soundness

variable {L : Language.{u, v}} {α : Type u'} {W : Type w}

/-- General expanding-domain Kripke soundness: if `M` is a valid `QK`-model satisfying `A`, plus
reflexive identity transitions whenever `S.bT = true` and transitive functorial transitions whenever
`S.b4 = true`, then every `S`-derivable formula from `A` is globally valid in `M`. -/
theorem Provable.validIn {S : ModalSystemSpec} {A : Set (Formula L α)}
    (M : ModalKripkeCarrier.{u, v, w, z} L W) [IsQK M]
    (hT : S.bT = true →
      (∀ w : W, (w, w) ∈ M.rel) ∧
        ∀ (w : W) (hww : (w, w) ∈ M.rel) (a : M.domain w), M.trans hww a = a)
    (h4 : S.b4 = true →
      (∀ {w u v : W}, (w, u) ∈ M.rel → (u, v) ∈ M.rel → (w, v) ∈ M.rel) ∧
        ∀ {w u v : W} (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) (hwv : (w, v) ∈ M.rel)
          (a : M.domain w), M.trans huv (M.trans hwu a) = M.trans hwv a)
    (hA : M.ValidInSet A) :
    ∀ {n : ℕ} {φ : BoundedFormula L α n}, Provable S A φ → M.ValidIn φ
  | _, _, .hyp hm, w, ν, a => by rw [Subsingleton.elim a Fin.elim0]; exact hA _ hm w ν Fin.elim0
  | _, _, .mp h₁ h₂, w, ν, a =>
    (Provable.validIn M hT h4 hA h₁) w ν a ((Provable.validIn M hT h4 hA h₂) w ν a)
  | _, _, .nec h, w, ν, a => fun u hwu ↦ (Provable.validIn M hT h4 hA h) u (M.trans hwu ∘ ν) _
  | _, _, .gen h, w, ν, a => fun d ↦ (Provable.validIn M hT h4 hA h) w ν (Fin.snoc a d)
  | _, _, @Provable.genFree _ _ _ _ inst x _ h, w, ν, a => fun d ↦ by
    let _ := inst
    rw [ModalKripkeCarrier.satisfies_abstractVar,
      Subsingleton.elim (Fin.snoc a d ∘ Fin.castSucc) Fin.elim0, Fin.snoc_last]
    exact (Provable.validIn M hT h4 hA h) w (Function.update ν x d) Fin.elim0
  | _, _, .weaken (n := n) (φ := φ) h, w, ν, a => by
    rw [ModalKripkeCarrier.satisfies_liftAt_one_self]
    exact (Provable.validIn M hT h4 hA h) w ν (a ∘ Fin.castSucc)
  | _, _, .propI1 _ _, _, _, _ => fun h₁ _ ↦ h₁
  | _, _, .propI2 _ _ _, _, _, _ => fun h₁ h₂ h₃ ↦ h₁ h₃ (h₂ h₃)
  | _, _, .propDNE _, _, _, _ => fun h ↦ by_contra fun hn ↦ h hn
  | _, _, .axiomK φ ψ, w, ν, a => ModalKripkeCarrier.ValidIn.axiomK φ ψ w ν a
  | _, _, .axiomT hbt φ, w, ν, a => fun h ↦ by
    obtain ⟨hrefl, htr⟩ := hT hbt; have hu := h (hrefl w)
    rwa [show M.trans (hrefl w) ∘ ν = ν from funext fun x ↦ htr w (hrefl w) (ν x),
      show M.trans (hrefl w) ∘ a = a from funext fun i ↦ htr w (hrefl w) (a i)] at hu
  | _, _, .axiom4 hb4 φ, w, ν, a => fun h u hwu v huv ↦ by
    obtain ⟨htr, hcmp⟩ := h4 hb4; have hv := h (htr hwu huv)
    rwa [show M.trans huv ∘ (M.trans hwu ∘ ν) = M.trans (htr hwu huv) ∘ ν from
        funext fun x ↦ hcmp hwu huv (htr hwu huv) (ν x),
      show M.trans huv ∘ (M.trans hwu ∘ a) = M.trans (htr hwu huv) ∘ a from
        funext fun i ↦ hcmp hwu huv (htr hwu huv) (a i)]
  | _, _, .allInst φ t, w, ν, a => fun hall ↦ by
    rw [ModalKripkeCarrier.satisfies_substLast]; exact hall (M.realizeTerm w ν a t)
  | _, _, .allDist _ _, _, _, _ => fun hall hφ d ↦ hall d (hφ d)
  | _, _, .allVac (n := n) φ, w, ν, a => fun h d ↦ by
    rw [ModalKripkeCarrier.satisfies_liftAt_one_self]
    rwa [show Fin.snoc a d ∘ Fin.castSucc = a from funext fun i ↦ by simp]
  | _, _, .allNonempty (n := n) φ, w, ν, a => fun h ↦ by
    obtain ⟨d⟩ := IsQK.nonempty_domain (M := M) w; have hd := h d
    rw [ModalKripkeCarrier.satisfies_liftAt_one_self] at hd
    rwa [show Fin.snoc a d ∘ Fin.castSucc = a from funext fun i ↦ by simp] at hd

/-- Soundness of `QK` over all valid expanding-domain `QK` Kripke models. -/
theorem sound_qk {n : ℕ} {φ : BoundedFormula L α n}
    (h : Provable modalK (∅ : Set (Formula L α)) φ) : ValidQK.{u, u', v, w, z} φ :=
  fun M _ ↦ Provable.validIn M (fun ht ↦ by simp [modalK] at ht)
    (fun h4 ↦ by simp [modalK] at h4) (fun _ hm ↦ False.elim hm) h

/-- Soundness of `QS4` over all valid expanding-domain `QS4` Kripke models. -/
theorem sound_qs4 {n : ℕ} {φ : BoundedFormula L α n}
    (h : ProvableS4 (∅ : Set (Formula L α)) φ) : ValidQS4.{u, u', v, w, z} φ :=
  fun M _ ↦ Provable.validIn M (fun _ ↦ ⟨IsQS4.rel_refl, fun _ ↦ IsQS4.trans_refl⟩)
    (fun _ ↦ ⟨fun hwu huv ↦ IsQS4.rel_trans hwu huv, IsQS4.trans_comp⟩)
    (fun _ hm ↦ False.elim hm) h

/-- The Barcan Formula `∀(□P(v₀)) → □(∀P(v₀))` is unprovable in `QS4`. -/
theorem not_provable_qs4_bf :
    ¬ ProvableS4 (∅ : Set (Sentence bfCounterLang)) bfCounterFormula :=
  fun h ↦ not_validQS4_bf (sound_qs4 h)

/-- Modal reflexivity `□p → p` is unprovable in `QK`. -/
theorem not_provable_qk_axiomT :
    ¬ Provable modalK (∅ : Set (Sentence propZeroLang)) (propZeroAtom.box.imp propZeroAtom) :=
  fun h ↦ not_validQK_axiomT (sound_qk h)

/-- Modal transitivity `□p → □□p` is unprovable in `QT`. -/
theorem not_provable_qt_axiom4 :
    ¬ Provable modalT (∅ : Set (Sentence propZeroLang))
      (propZeroAtom.box.imp propZeroAtom.box.box) := fun h ↦
  not_satisfies_axiom4_fourCounterCarrier (Provable.validIn fourCounterCarrier
    (fun _ ↦ ⟨fourCounterCarrier_rel_refl, fun _ _ a ↦ rfl⟩)
    (fun h4 ↦ by simp [modalT] at h4) (fun _ hm ↦ False.elim hm) h)

end Soundness

end BoundedFormula

end QuantifiedModal

end PaperLib
