module

public import PaperLib.ModelTheory.MultiSorted.CompleteType
public import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Substructure
public import Mathlib.ModelTheory.Topology.Types

/-!
# Single-Sorted Equivalence: Constant Expansions and Stone Spaces of Complete Types

This module establishes the canonical equivalence over `Unit` between constant expansions
`(MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]]` and `MSLanguage.ofSingleSorted (L₀[[α]])`,
naturality of single-sorted syntax equivalences along language homomorphisms, satisfiability
transfer for nonempty parameter sets `α` (together with an empty-`α` sharpness obstruction),
realized-type preservation, and the Stone-space homeomorphism between multi-sorted complete types
and Mathlib's `FirstOrder.Language.Theory.CompleteType`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.FirstOrder.MSLanguage.withConstantsLEquivSingleSorted`: canonical language equivalence
  `(MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]] ≃ᴸ MSLanguage.ofSingleSorted (L₀[[α]])`.
* `PaperLib.FirstOrder.MSLanguage.withConstantsSentenceEquivSingleSorted`: sentence equivalence
  between `(MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]]` and `L₀[[α]]`.
* `PaperLib.FirstOrder.MSLanguage.MSTheory.CompleteType.homeomorphSingleSorted`: Stone-space
  homeomorphism
  `T.CompleteType (fun _ : Unit ↦ α) ≃ₜ (MSTheory.equivSingleSorted T).CompleteType α` for
  `[Nonempty α]`.

## Main results

* `PaperLib.FirstOrder.MSLanguage.MSSentence.equivSingleSorted_onSentence_equivSingleSorted`:
  naturality of `MSSentence.equivSingleSorted` along arbitrary single-sorted language morphisms
  `ψ : L₀ →ᴸ L₁`.
* `PaperLib.FirstOrder.MSLanguage.withConstantsLEquivSingleSorted_comp_lhomWithConstants`,
  `PaperLib.FirstOrder.MSLanguage.withConstantsLEquivSingleSorted_symm_comp_lhomWithConstants`,
  `PaperLib.FirstOrder.MSLanguage.withConstantsSentenceEquivSingleSorted_lhomWithConstants`,
  `PaperLib.FirstOrder.MSLanguage.withConstantsSentenceEquivSingleSorted_symm_lhomWithConstants`:
  compatibility of the constant-expansion equivalences with canonical constant inclusions.
* `PaperLib.FirstOrder.MSLanguage.withConstants_isSatisfiable_iff`,
  `PaperLib.FirstOrder.MSLanguage.exists_isSatisfiable_not_singleSorted_of_isEmpty`: satisfiability
  transfer for nonempty `α` and sharpness failure when `α` is empty.
* `PaperLib.FirstOrder.MSLanguage.MSTheory.CompleteType.mem_homeomorphSingleSorted_iff`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.CompleteType.mem_homeomorphSingleSorted_symm_iff`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.CompleteType.homeomorphSingleSorted_typeOf`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.CompleteType.nonempty_iff_singleSorted`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.CompleteType.exists_nonempty_and_isEmpty_singleSorted`:
  membership, realized-type, and Stone-space correspondence for `homeomorphSingleSorted`, together
  with nonemptiness sharpness when `α` is empty.

## References

* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press,
  ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, doi:10.1017/CBO9781139015417.
* [J. Han and F. van Doorn, *A formal proof of the independence of the continuum
  hypothesis*][flypitch_cpp] (2020), Proc. 9th ACM SIGPLAN Int. Conf. Certified Programs and
  Proofs (CPP 2020), doi:10.1145/3372885.3373826.

## Tags

model theory, multi-sorted logic, single-sorted equivalence, constant expansion, complete types,
Stone space
-/

public section

open FirstOrder
open FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

namespace PaperLib.FirstOrder.MSLanguage

section ConstantExpansionLanguageEquiv

universe u v u' v' z₁ z₂

/-- Canonical `LEquiv` between `(MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]]` and
`MSLanguage.ofSingleSorted (L₀[[α]])`. -/
@[expose] def withConstantsLEquivSingleSorted (L₀ : Language.{u, v}) (α : Type z₁) :
    LEquiv ((MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]])
      (MSLanguage.ofSingleSorted (L₀[[α]])) where
  toLHom :=
    { onFunction := fun {n σ s} f ↦
        match n, σ, s, f with
        | _, _, _, Sum.inl f₀ => Sum.inl f₀
        | 0, _, _, Sum.inr a => Sum.inr a
        | _ + 1, _, _, Sum.inr e => PEmpty.elim e
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl r₀ => Sum.inl r₀
        | Sum.inr e => PEmpty.elim e }
  invLHom :=
    { onFunction := fun {n σ s} f ↦
        match n, σ, s, f with
        | _, _, _, Sum.inl f₀ => Sum.inl f₀
        | 0, _, _, Sum.inr a => Sum.inr a
        | _ + 1, _, _, Sum.inr e => PEmpty.elim e
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl r₀ => Sum.inl r₀
        | Sum.inr e => Empty.elim e }
  left_inv := by
    refine LHom.ext ?_ ?_
    · funext n σ s f
      cases n with
      | zero => cases f <;> rfl
      | succ n => cases f with | inl _ => rfl | inr e => exact e.elim
    · funext n σ r
      cases r with | inl _ => rfl | inr e => exact e.elim
  right_inv := by
    refine LHom.ext ?_ ?_
    · funext n σ s f
      cases n with
      | zero => cases f <;> rfl
      | succ n => cases f with | inl _ => rfl | inr e => exact e.elim
    · funext n σ r
      cases r with | inl _ => rfl | inr e => cases e

/-- Forward action of `withConstantsLEquivSingleSorted` on original function symbols
`Sum.inl f₀`. -/
@[simp] lemma withConstantsLEquivSingleSorted_toLHom_onFunction_inl
    (L₀ : Language.{u, v}) (α : Type z₁) {n : ℕ} {σ : Fin n → Unit} {s : Unit}
    (f₀ : L₀.Functions n) :
    (withConstantsLEquivSingleSorted L₀ α).toLHom.onFunction (n := n) (σ := σ) (s := s)
        (Sum.inl f₀) = Sum.inl f₀ := by
  cases n <;> rfl

/-- Forward action of `withConstantsLEquivSingleSorted` on adjoined constant symbols
`Sum.inr a`. -/
@[simp] lemma withConstantsLEquivSingleSorted_toLHom_onFunction_inr
    (L₀ : Language.{u, v}) (α : Type z₁) {σ : Fin 0 → Unit} {s : Unit} (a : α) :
    (withConstantsLEquivSingleSorted L₀ α).toLHom.onFunction (n := 0) (σ := σ) (s := s)
        (Sum.inr a) = Sum.inr a := rfl

/-- Forward action of `withConstantsLEquivSingleSorted` on original relation symbols
`Sum.inl r₀`. -/
@[simp] lemma withConstantsLEquivSingleSorted_toLHom_onRelation_inl
    (L₀ : Language.{u, v}) (α : Type z₁) {n : ℕ} {σ : Fin n → Unit}
    (r₀ : L₀.Relations n) :
    (withConstantsLEquivSingleSorted L₀ α).toLHom.onRelation (n := n) (σ := σ)
        (Sum.inl r₀) = Sum.inl r₀ := rfl

/-- Inverse action of `withConstantsLEquivSingleSorted` on original function symbols
`Sum.inl f₀`. -/
@[simp] lemma withConstantsLEquivSingleSorted_invLHom_onFunction_inl
    (L₀ : Language.{u, v}) (α : Type z₁) {n : ℕ} {σ : Fin n → Unit} {s : Unit}
    (f₀ : L₀.Functions n) :
    (withConstantsLEquivSingleSorted L₀ α).invLHom.onFunction (n := n) (σ := σ) (s := s)
        (Sum.inl f₀) = Sum.inl f₀ := by
  cases n <;> rfl

/-- Inverse action of `withConstantsLEquivSingleSorted` on adjoined constant symbols
`Sum.inr a`. -/
@[simp] lemma withConstantsLEquivSingleSorted_invLHom_onFunction_inr
    (L₀ : Language.{u, v}) (α : Type z₁) {σ : Fin 0 → Unit} {s : Unit} (a : α) :
    (withConstantsLEquivSingleSorted L₀ α).invLHom.onFunction (n := 0) (σ := σ) (s := s)
        (Sum.inr a) = Sum.inr a := rfl

/-- Inverse action of `withConstantsLEquivSingleSorted` on original relation symbols
`Sum.inl r₀`. -/
@[simp] lemma withConstantsLEquivSingleSorted_invLHom_onRelation_inl
    (L₀ : Language.{u, v}) (α : Type z₁) {n : ℕ} {σ : Fin n → Unit}
    (r₀ : L₀.Relations n) :
    (withConstantsLEquivSingleSorted L₀ α).invLHom.onRelation (n := n) (σ := σ)
        (Sum.inl r₀) = Sum.inl r₀ := rfl

/-- `withConstantsLEquivSingleSorted` intertwines the multi-sorted and single-sorted constant
language inclusions. -/
@[simp] lemma withConstantsLEquivSingleSorted_comp_lhomWithConstants
    (L₀ : Language.{u, v}) (α : Type z₁) :
    (withConstantsLEquivSingleSorted L₀ α).toLHom.comp
        ((MSLanguage.ofSingleSorted L₀).lhomWithConstants (fun _ : Unit ↦ α)) =
      LHom.equivSingleSorted.symm (L₀.lhomWithConstants α) := by
  refine LHom.ext ?_ (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  funext n σ s f; cases n <;> rfl

/-- The inverse of `withConstantsLEquivSingleSorted` intertwines the single-sorted and
multi-sorted constant language inclusions. -/
@[simp] lemma withConstantsLEquivSingleSorted_symm_comp_lhomWithConstants
    (L₀ : Language.{u, v}) (α : Type z₁) :
    (withConstantsLEquivSingleSorted L₀ α).invLHom.comp
        (LHom.equivSingleSorted.symm (L₀.lhomWithConstants α)) =
      (MSLanguage.ofSingleSorted L₀).lhomWithConstants (fun _ : Unit ↦ α) := by
  refine LHom.ext ?_ (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  funext n σ s f; cases n <;> rfl

/-- `withConstantsLEquivSingleSorted` commutes with functorial extension of a language morphism
`ψ : L₀ →ᴸ L₁` across constant expansions. -/
lemma withConstantsLEquivSingleSorted_comp_addConstants
    {L₀ : Language.{u, v}} {L₁ : Language.{u', v'}} (ψ : L₀ →ᴸ L₁) (α : Type z₁) :
    (withConstantsLEquivSingleSorted L₁ α).toLHom.comp
        ((LHom.equivSingleSorted.symm ψ).addConstants (fun _ : Unit ↦ α)) =
      (LHom.equivSingleSorted.symm (ψ.addConstants α)).comp
        (withConstantsLEquivSingleSorted L₀ α).toLHom := by
  refine LHom.ext ?_ ?_
  · funext n σ s f
    cases f with
    | inl _ => cases n <;> rfl
    | inr c => cases n with | zero => rfl | succ _ => exact c.elim
  · funext n σ r
    cases r with
    | inl _ => rfl
    | inr e => exact e.elim

/-- `withConstantsLEquivSingleSorted` commutes with reindexing constants along `g : α → β`. -/
lemma withConstantsLEquivSingleSorted_comp_mapConstants
    (L₀ : Language.{u, v}) {α : Type z₁} {β : Type z₂} (g : α → β) :
    (withConstantsLEquivSingleSorted L₀ β).toLHom.comp
        (LHom.mapConstants (MSLanguage.ofSingleSorted L₀) (fun _ : Unit ↦ g)) =
      (LHom.equivSingleSorted.symm (L₀.lhomWithConstantsMap g)).comp
        (withConstantsLEquivSingleSorted L₀ α).toLHom := by
  refine LHom.ext ?_ ?_
  · funext n σ s f
    cases f with
    | inl _ => cases n <;> rfl
    | inr c => cases n with | zero => rfl | succ _ => exact c.elim
  · funext n σ r
    cases r with
    | inl _ => rfl
    | inr e => exact e.elim

/-- `MSTerm.toSingleSortedVar` is natural with respect to single-sorted language morphisms
`ψ : L₀ →ᴸ L₁`. -/
lemma MSTerm.toSingleSortedVar_onTerm_equivSingleSorted
    {L₀ : Language.{u, v}} {L₁ : Language.{u', v'}} (ψ : L₀ →ᴸ L₁)
    {β : Unit → Type z₁} {γ : Type z₂} (e : ∀ s : Unit, β s ≃ γ) {s : Unit}
    (t : (MSLanguage.ofSingleSorted L₀).MSTerm β s) :
    MSTerm.toSingleSortedVar e ((LHom.equivSingleSorted.symm ψ).onTerm t) =
      ψ.onTerm (MSTerm.toSingleSortedVar e t) := by
  induction t with
  | var => rfl
  | @func n σ s₁ f ts ih =>
    cases Subsingleton.elim σ (fun _ ↦ ())
    cases s₁
    exact congrArg (Language.Term.func _) (funext ih)

/-- `MSBoundedFormula.toSingleSorted` is natural with respect to single-sorted language morphisms
`ψ : L₀ →ᴸ L₁`. -/
theorem MSBoundedFormula.toSingleSorted_onBoundedFormula_equivSingleSorted
    {L₀ : Language.{u, v}} {L₁ : Language.{u', v'}} (ψ : L₀ →ᴸ L₁)
    {α : Type z₁} {n : ℕ}
    (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α)
      (List.replicate n ())) :
    MSBoundedFormula.toSingleSorted ((LHom.equivSingleSorted.symm ψ).onBoundedFormula φ) =
      ψ.onBoundedFormula (MSBoundedFormula.toSingleSorted φ) := by
  have hrec : ∀ {Γ : List Unit}
      (χ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ : Unit ↦ α) Γ)
      (m : ℕ) (hΓ : Γ = List.replicate m ()),
      MSBoundedFormula.toSingleSorted (L₀ := L₁)
        (hΓ ▸ (LHom.equivSingleSorted.symm ψ).onBoundedFormula χ) =
        ψ.onBoundedFormula (MSBoundedFormula.toSingleSorted (L₀ := L₀) (hΓ ▸ χ)) := by
    intro Γ χ
    induction χ with
    | falsum =>
      intro m hΓ; subst hΓ; dsimp only
      change MSBoundedFormula.toSingleSorted (L₀ := L₁) .falsum = _
      simp only [MSBoundedFormula.toSingleSorted_falsum, Language.LHom.onBoundedFormula]
    | @equal _ s₀ t₁ t₂ =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only
      change MSBoundedFormula.toSingleSorted (L₀ := L₁) (.equal _ _) = _
      simp only [MSBoundedFormula.toSingleSorted_equal, Language.LHom.onBoundedFormula,
        MSTerm.equivSingleSortedVar_apply]
      exact congrArg₂ Language.Term.bdEqual
        (MSTerm.toSingleSortedVar_onTerm_equivSingleSorted ψ _ t₁)
        (MSTerm.toSingleSortedVar_onTerm_equivSingleSorted ψ _ t₂)
    | @rel _ ar σ R ts =>
      intro m hΓ; subst hΓ; cases Subsingleton.elim σ (fun _ ↦ ()); dsimp only
      change MSBoundedFormula.toSingleSorted (L₀ := L₁) (.rel _ _) = _
      simp only [MSBoundedFormula.toSingleSorted_rel, Language.LHom.onBoundedFormula,
        MSTerm.equivSingleSortedVar_apply]
      exact congrArg (Language.Relations.boundedFormula _)
        (funext fun i ↦ MSTerm.toSingleSortedVar_onTerm_equivSingleSorted ψ _ (ts i))
    | imp _ _ ih₁ ih₂ =>
      intro m hΓ; subst hΓ; dsimp only
      change MSBoundedFormula.toSingleSorted (L₀ := L₁) (.imp _ _) = _
      simp only [MSBoundedFormula.toSingleSorted_imp, Language.LHom.onBoundedFormula]
      exact congrArg₂ Language.BoundedFormula.imp (ih₁ m rfl) (ih₂ m rfl)
    | all s₀ _ ih =>
      intro m hΓ; subst hΓ; cases s₀; dsimp only
      change MSBoundedFormula.toSingleSorted (L₀ := L₁) (.all () _) = _
      simp only [MSBoundedFormula.toSingleSorted_all, Language.LHom.onBoundedFormula]
      exact congrArg Language.BoundedFormula.all (ih (m + 1) rfl)
  exact hrec φ n rfl

/-- `MSSentence.equivSingleSorted` is natural with respect to single-sorted language morphisms
`ψ : L₀ →ᴸ L₁`. -/
theorem MSSentence.equivSingleSorted_onSentence_equivSingleSorted
    {L₀ : Language.{u, v}} {L₁ : Language.{u', v'}} (ψ : L₀ →ᴸ L₁)
    (φ : (MSLanguage.ofSingleSorted L₀).MSSentence) :
    MSSentence.equivSingleSorted ((LHom.equivSingleSorted.symm ψ).onSentence φ) =
      ψ.onSentence (MSSentence.equivSingleSorted φ) :=
  MSBoundedFormula.toSingleSorted_onBoundedFormula_equivSingleSorted ψ (n := 0) (α := Empty) φ

/-- Inverse naturality of `MSSentence.equivSingleSorted` with respect to single-sorted language
morphisms `ψ : L₀ →ᴸ L₁`. -/
theorem MSSentence.equivSingleSorted_symm_onSentence
    {L₀ : Language.{u, v}} {L₁ : Language.{u', v'}} (ψ : L₀ →ᴸ L₁) (φ₀ : L₀.Sentence) :
    (LHom.equivSingleSorted.symm ψ).onSentence (MSSentence.equivSingleSorted.symm φ₀) =
      MSSentence.equivSingleSorted.symm (ψ.onSentence φ₀) := by
  apply MSSentence.equivSingleSorted.injective
  rw [MSSentence.equivSingleSorted_onSentence_equivSingleSorted,
    _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply]

/-- Sentence equivalence between `(MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]]` and
`L₀[[α]]`. -/
@[expose] def withConstantsSentenceEquivSingleSorted
    (L₀ : Language.{u, v}) (α : Type z₁) :
    (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence ≃ L₀[[α]].Sentence :=
  (withConstantsLEquivSingleSorted L₀ α).onSentence.trans MSSentence.equivSingleSorted

/-- Forward evaluation formula for `withConstantsSentenceEquivSingleSorted`. -/
lemma withConstantsSentenceEquivSingleSorted_apply
    (L₀ : Language.{u, v}) (α : Type z₁)
    (φ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    withConstantsSentenceEquivSingleSorted L₀ α φ =
      MSSentence.equivSingleSorted ((withConstantsLEquivSingleSorted L₀ α).toLHom.onSentence φ) :=
  rfl

/-- Inverse evaluation formula for `withConstantsSentenceEquivSingleSorted`. -/
lemma withConstantsSentenceEquivSingleSorted_symm_apply
    (L₀ : Language.{u, v}) (α : Type z₁) (ψ : L₀[[α]].Sentence) :
    (withConstantsSentenceEquivSingleSorted L₀ α).symm ψ =
      (withConstantsLEquivSingleSorted L₀ α).invLHom.onSentence
        (MSSentence.equivSingleSorted.symm ψ) :=
  rfl

/-- `withConstantsSentenceEquivSingleSorted` commutes with adding constants to a sentence. -/
lemma withConstantsSentenceEquivSingleSorted_lhomWithConstants
    {L₀ : Language.{u, v}} {α : Type z₁}
    (φ : (MSLanguage.ofSingleSorted L₀).MSSentence) :
    withConstantsSentenceEquivSingleSorted L₀ α
        (((MSLanguage.ofSingleSorted L₀).lhomWithConstants (fun _ : Unit ↦ α)).onSentence φ) =
      (L₀.lhomWithConstants α).onSentence (MSSentence.equivSingleSorted φ) := by
  rw [withConstantsSentenceEquivSingleSorted_apply]
  change MSSentence.equivSingleSorted
      ((withConstantsLEquivSingleSorted L₀ α).toLHom.onBoundedFormula
        (((MSLanguage.ofSingleSorted L₀).lhomWithConstants
          (fun _ : Unit ↦ α)).onBoundedFormula φ)) = _
  rw [← LHom.comp_onBoundedFormula (withConstantsLEquivSingleSorted L₀ α).toLHom
    ((MSLanguage.ofSingleSorted L₀).lhomWithConstants (fun _ : Unit ↦ α)) φ,
    withConstantsLEquivSingleSorted_comp_lhomWithConstants]
  exact MSSentence.equivSingleSorted_onSentence_equivSingleSorted (L₀.lhomWithConstants α) φ

/-- Inverse intertwining of `withConstantsSentenceEquivSingleSorted` with adding constants to a
single-sorted sentence. -/
lemma withConstantsSentenceEquivSingleSorted_symm_lhomWithConstants
    {L₀ : Language.{u, v}} {α : Type z₁} (φ₀ : L₀.Sentence) :
    (withConstantsSentenceEquivSingleSorted L₀ α).symm ((L₀.lhomWithConstants α).onSentence φ₀) =
      ((MSLanguage.ofSingleSorted L₀).lhomWithConstants (fun _ : Unit ↦ α)).onSentence
        (MSSentence.equivSingleSorted.symm φ₀) := by
  apply (withConstantsSentenceEquivSingleSorted L₀ α).injective
  rw [_root_.Equiv.apply_symm_apply, withConstantsSentenceEquivSingleSorted_lhomWithConstants,
    _root_.Equiv.apply_symm_apply]

/-- `withConstantsSentenceEquivSingleSorted` preserves `⊥`. -/
@[simp] lemma withConstantsSentenceEquivSingleSorted_bot (L₀ : Language.{u, v})
    (α : Type z₁) :
    withConstantsSentenceEquivSingleSorted L₀ α (⊥ : _ ) = ⊥ := by
  rw [withConstantsSentenceEquivSingleSorted_apply]
  change MSBoundedFormula.toSingleSorted (n := 0) .falsum = .falsum
  exact MSBoundedFormula.toSingleSorted_falsum

/-- `withConstantsSentenceEquivSingleSorted` preserves sentence implication. -/
@[simp] lemma withConstantsSentenceEquivSingleSorted_imp (L₀ : Language.{u, v})
    (α : Type z₁) (φ ψ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    withConstantsSentenceEquivSingleSorted L₀ α (φ.imp ψ) =
      (withConstantsSentenceEquivSingleSorted L₀ α φ).imp
        (withConstantsSentenceEquivSingleSorted L₀ α ψ) := by
  rw [withConstantsSentenceEquivSingleSorted_apply, withConstantsSentenceEquivSingleSorted_apply,
    withConstantsSentenceEquivSingleSorted_apply]
  change MSBoundedFormula.toSingleSorted (n := 0)
      (((withConstantsLEquivSingleSorted L₀ α).toLHom.onBoundedFormula φ).imp
        ((withConstantsLEquivSingleSorted L₀ α).toLHom.onBoundedFormula ψ)) = _
  exact MSBoundedFormula.toSingleSorted_imp _ _

/-- `withConstantsSentenceEquivSingleSorted` preserves sentence negation. -/
@[simp] lemma withConstantsSentenceEquivSingleSorted_not (L₀ : Language.{u, v})
    (α : Type z₁) (φ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    withConstantsSentenceEquivSingleSorted L₀ α (∼φ) =
      ∼(withConstantsSentenceEquivSingleSorted L₀ α φ) := by
  rw [withConstantsSentenceEquivSingleSorted_apply, withConstantsSentenceEquivSingleSorted_apply]
  change MSBoundedFormula.toSingleSorted (n := 0)
      (((withConstantsLEquivSingleSorted L₀ α).toLHom.onBoundedFormula φ).imp .falsum) =
    ∼(MSBoundedFormula.toSingleSorted (n := 0)
      ((withConstantsLEquivSingleSorted L₀ α).toLHom.onBoundedFormula φ))
  exact MSBoundedFormula.toSingleSorted_not (n := 0) _

/-- `withConstantsSentenceEquivSingleSorted` preserves `⊤`. -/
@[simp] lemma withConstantsSentenceEquivSingleSorted_top (L₀ : Language.{u, v})
    (α : Type z₁) :
    withConstantsSentenceEquivSingleSorted L₀ α (⊤ : _ ) = ⊤ := by
  change withConstantsSentenceEquivSingleSorted L₀ α (∼(⊥ : _)) = ∼(⊥ : L₀[[α]].Sentence)
  rw [withConstantsSentenceEquivSingleSorted_not, withConstantsSentenceEquivSingleSorted_bot]

/-- `withConstantsSentenceEquivSingleSorted` preserves conjunction `⊓`. -/
@[simp] lemma withConstantsSentenceEquivSingleSorted_inf (L₀ : Language.{u, v})
    (α : Type z₁) (φ ψ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    withConstantsSentenceEquivSingleSorted L₀ α (φ ⊓ ψ) =
      withConstantsSentenceEquivSingleSorted L₀ α φ ⊓
        withConstantsSentenceEquivSingleSorted L₀ α ψ := by
  change withConstantsSentenceEquivSingleSorted L₀ α (∼(φ.imp (∼ψ))) =
    ∼((withConstantsSentenceEquivSingleSorted L₀ α φ).imp
      (∼(withConstantsSentenceEquivSingleSorted L₀ α ψ)))
  rw [withConstantsSentenceEquivSingleSorted_not, withConstantsSentenceEquivSingleSorted_imp,
    withConstantsSentenceEquivSingleSorted_not]

/-- `withConstantsSentenceEquivSingleSorted` preserves disjunction `⊔`. -/
@[simp] lemma withConstantsSentenceEquivSingleSorted_sup (L₀ : Language.{u, v})
    (α : Type z₁) (φ ψ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    withConstantsSentenceEquivSingleSorted L₀ α (φ ⊔ ψ) =
      withConstantsSentenceEquivSingleSorted L₀ α φ ⊔
        withConstantsSentenceEquivSingleSorted L₀ α ψ := by
  change withConstantsSentenceEquivSingleSorted L₀ α ((∼φ).imp ψ) =
    (∼(withConstantsSentenceEquivSingleSorted L₀ α φ)).imp
      (withConstantsSentenceEquivSingleSorted L₀ α ψ)
  rw [withConstantsSentenceEquivSingleSorted_imp, withConstantsSentenceEquivSingleSorted_not]

end ConstantExpansionLanguageEquiv

section SatisfiabilityAndStoneSpace

universe u v w₁ z₁

/-- `(withConstantsLEquivSingleSorted L₀ α).toLHom` is an expansion on `fun _ : Unit ↦ M`
when `M` interprets `α` via `v : α → M` on both the multi-sorted and single-sorted sides. -/
lemma isExpansionOn_withConstantsLEquivSingleSorted {L₀ : Language.{u, v}} {α : Type z₁}
    {M : Type w₁} [instL : L₀.Structure M] (v : α → M) :
    @LHom.IsExpansionOn Unit ((MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]])
      (MSLanguage.ofSingleSorted (L₀[[α]]))
      (withConstantsLEquivSingleSorted L₀ α).toLHom (fun _ : Unit ↦ M)
      (MSStructure.withConstants (L := MSLanguage.ofSingleSorted L₀) (fun _ ↦ v))
      (@MSStructure.ofSingleSorted (L₀[[α]]) M
        (@Language.withConstantsStructure L₀ M instL α (Language.constantsOn.structure v))) := by
  refine @LHom.IsExpansionOn.mk Unit ((MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]])
    (MSLanguage.ofSingleSorted (L₀[[α]])) (withConstantsLEquivSingleSorted L₀ α).toLHom
    (fun _ : Unit ↦ M)
    (MSStructure.withConstants (L := MSLanguage.ofSingleSorted L₀) (fun _ ↦ v))
    (@MSStructure.ofSingleSorted (L₀[[α]]) M
      (@Language.withConstantsStructure L₀ M instL α (Language.constantsOn.structure v)))
    (fun {n σ s} sym x ↦ ?_) (fun {n σ} r ↦ ?_)
  · cases sym with
    | inl f₀ => cases n <;> rfl
    | inr a =>
      cases n with
      | zero =>
        cases s
        cases (funext fun i : Fin 0 ↦ i.elim0 : σ = Fin.elim0)
        cases (funext fun i : Fin 0 ↦ i.elim0 : x = fun i ↦ i.elim0)
        rfl
      | succ _ => exact a.elim
  · cases r with
    | inl r₀ => rfl
    | inr e => exact e.elim

/-- Sentence satisfaction in an `L₀[[α]]`-structure `M` agrees with multi-sorted satisfaction
in its `withConstantsLEquivSingleSorted`-reduct. -/
theorem realize_withConstantsSentenceEquivSingleSorted_reduct {L₀ : Language.{u, v}}
    {α : Type z₁} {M : Type w₁} [L₀[[α]].Structure M]
    (φ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    M ⊨ withConstantsSentenceEquivSingleSorted L₀ α φ ↔
      @MSSentence.Realize Unit ((MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]])
        (fun _ : Unit ↦ M)
        ((withConstantsLEquivSingleSorted L₀ α).toLHom.reduct (fun _ : Unit ↦ M)) φ := by
  let _ : (MSLanguage.ofSingleSorted (L₀[[α]])).MSStructure (fun _ : Unit ↦ M) :=
    MSStructure.ofSingleSorted inferInstance
  let inst1 : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSStructure
      (fun _ : Unit ↦ M) :=
    (withConstantsLEquivSingleSorted L₀ α).toLHom.reduct (fun _ : Unit ↦ M)
  have _ : (withConstantsLEquivSingleSorted L₀ α).toLHom.IsExpansionOn (fun _ : Unit ↦ M) :=
    LHom.isExpansionOn_reduct _ _
  rw [withConstantsSentenceEquivSingleSorted_apply, MSSentence.realize_equivSingleSorted]
  exact (withConstantsLEquivSingleSorted L₀ α).toLHom.realize_onSentence φ

/-- Sentence satisfaction in `(M, v)` as an `L₀[[α]]`-structure agrees with multi-sorted
satisfaction in `(M, fun _ ↦ v)`. -/
theorem realize_withConstantsSentenceEquivSingleSorted_withConstants {L₀ : Language.{u, v}}
    {α : Type z₁} {M : Type w₁} [instL : L₀.Structure M] (v : α → M)
    (φ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    @Language.Sentence.Realize (L₀[[α]]) M
        (@Language.withConstantsStructure L₀ M instL α (Language.constantsOn.structure v))
        (withConstantsSentenceEquivSingleSorted L₀ α φ) ↔
      @MSSentence.Realize Unit ((MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]])
        (fun _ : Unit ↦ M)
        (MSStructure.withConstants (L := MSLanguage.ofSingleSorted L₀) (fun _ ↦ v)) φ := by
  let instS : (MSLanguage.ofSingleSorted (L₀[[α]])).MSStructure (fun _ : Unit ↦ M) :=
    @MSStructure.ofSingleSorted (L₀[[α]]) M
      (@Language.withConstantsStructure L₀ M instL α (Language.constantsOn.structure v))
  let instMS : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSStructure
      (fun _ : Unit ↦ M) :=
    MSStructure.withConstants (L := MSLanguage.ofSingleSorted L₀) (fun _ ↦ v)
  have hexp :
      @LHom.IsExpansionOn Unit ((MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]])
        (MSLanguage.ofSingleSorted (L₀[[α]]))
        (withConstantsLEquivSingleSorted L₀ α).toLHom (fun _ : Unit ↦ M) instMS instS :=
    isExpansionOn_withConstantsLEquivSingleSorted v
  rw [withConstantsSentenceEquivSingleSorted_apply]
  have h1 := @MSSentence.realize_equivSingleSorted (L₀[[α]]) M
    (@Language.withConstantsStructure L₀ M instL α (Language.constantsOn.structure v))
    ((withConstantsLEquivSingleSorted L₀ α).toLHom.onSentence φ)
  have h2 := @LHom.realize_onSentence Unit _ _ (fun _ : Unit ↦ M) instMS instS
    (withConstantsLEquivSingleSorted L₀ α).toLHom hexp φ
  exact h1.trans h2

/-- For nonempty `α`, satisfiability of a theory in `(MSLanguage.ofSingleSorted L₀)[[fun _ ↦ α]]`
agrees with single-sorted satisfiability in `L₀[[α]]`, since any `a : α` supplies a constant
inhabiting the unique sort carrier. -/
theorem withConstants_isSatisfiable_iff {L₀ : Language.{u, v}} {α : Type z₁}
    [Nonempty α] (T : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSTheory) :
    Language.Theory.IsSatisfiable
        (withConstantsSentenceEquivSingleSorted L₀ α '' T) ↔ T.IsSatisfiable := by
  let le := withConstantsLEquivSingleSorted L₀ α
  constructor
  · rintro ⟨M⟩
    let M₀ : Type (max u v z₁) := M
    let _ : (MSLanguage.ofSingleSorted (L₀[[α]])).MSStructure (fun _ : Unit ↦ M₀) :=
      MSStructure.ofSingleSorted inferInstance
    let inst1 : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSStructure
        (fun _ : Unit ↦ M₀) := le.toLHom.reduct (fun _ : Unit ↦ M₀)
    refine ⟨fun _ ↦ M₀, inst1, fun φ hφ ↦ ?_⟩
    exact (realize_withConstantsSentenceEquivSingleSorted_reduct φ).mp
      (M.is_model.realize_of_mem _ ⟨φ, hφ, rfl⟩)
  · rintro ⟨M, instM, hM⟩
    have hne : Nonempty (M ()) :=
      ⟨@constantMap Unit _ M instM () (con (Classical.arbitrary α))⟩
    let _ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSStructure M := instM
    let inst2 : (MSLanguage.ofSingleSorted (L₀[[α]])).MSStructure M := le.invLHom.reduct M
    have _ : le.invLHom.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
    let _ : (MSLanguage.ofSingleSorted (L₀[[α]])).MSStructure (fun _ : Unit ↦ M ()) := inst2
    let _ : L₀[[α]].Structure (M ()) := MSStructure.toSingleSorted inst2
    have hM' : M () ⊨ (withConstantsSentenceEquivSingleSorted L₀ α '' T) := by
      rw [Language.Theory.model_iff]
      rintro _ ⟨φ, hφ, rfl⟩
      rw [withConstantsSentenceEquivSingleSorted_apply, MSSentence.realize_equivSingleSorted]
      have hφ' := hM φ hφ
      rw [show φ = le.invLHom.onSentence (le.toLHom.onSentence φ) from
        (le.onSentence.symm_apply_apply φ).symm] at hφ'
      exact (le.invLHom.realize_onSentence _).mp hφ'
    exact Language.Theory.Model.isSatisfiable (M ())

/-- Sharpness of `[Nonempty α]` in `withConstants_isSatisfiable_iff`: when `L₀` has no `0`-ary
function symbols and `α` is empty, the theory `{ ∀ _, ⊥ }` is satisfiable in multi-sorted logic
(via the empty sort carrier) whereas its single-sorted image is unsatisfiable. -/
theorem exists_isSatisfiable_not_singleSorted_of_isEmpty
    (L₀ : Language.{u, v}) [IsEmpty (L₀.Functions 0)] (α : Type z₁) [IsEmpty α] :
    ∃ T : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSTheory,
      T.IsSatisfiable ∧
        ¬ Language.Theory.IsSatisfiable (withConstantsSentenceEquivSingleSorted L₀ α '' T) := by
  let ψ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence :=
    MSBoundedFormula.all () .falsum
  refine ⟨{ψ}, ?_, ?_⟩
  · let M : Unit → Type (max u v z₁) := fun _ ↦ PEmpty
    let instM : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSStructure M :=
      { funMap := fun {n σ _} f x ↦
          match n, σ, f with
          | 0, _, Sum.inl f₀ => False.elim (‹IsEmpty (L₀.Functions 0)›.false f₀)
          | 0, _, Sum.inr a => False.elim (‹IsEmpty α›.false a)
          | _ + 1, _, _ => PEmpty.elim (x 0)
        relMap := fun _ ↦ ∅ }
    refine ⟨M, instM, fun φ hφ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    intro a
    exact PEmpty.elim a
  · rintro ⟨N⟩
    have hN : N ⊨ withConstantsSentenceEquivSingleSorted L₀ α ψ :=
      N.is_model.realize_of_mem _ ⟨ψ, Set.mem_singleton ψ, rfl⟩
    have hMS := (realize_withConstantsSentenceEquivSingleSorted_reduct ψ).mp hN
    exact hMS (Classical.arbitrary N)

/-- Canonical Stone-space homeomorphism between multi-sorted complete `α`-types over `Unit` and
Mathlib's `FirstOrder.Language.Theory.CompleteType` for `[Nonempty α]` (where nonemptiness of `α`
supplies a constant inhabiting the unique sort carrier). -/
def MSTheory.CompleteType.homeomorphSingleSorted {L₀ : Language.{u, v}}
    {T : (MSLanguage.ofSingleSorted L₀).MSTheory} {α : Type z₁} [Nonempty α] :
    T.CompleteType (fun _ : Unit ↦ α) ≃ₜ
      (MSTheory.equivSingleSorted T).CompleteType α where
  toFun p :=
    { toTheory := withConstantsSentenceEquivSingleSorted L₀ α '' p.toTheory
      subset' := by
        rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        exact ⟨((MSLanguage.ofSingleSorted L₀).lhomWithConstants
          (fun _ : Unit ↦ α)).onSentence φ, p.subset' ⟨φ, hφ, rfl⟩,
          withConstantsSentenceEquivSingleSorted_lhomWithConstants φ⟩
      isMaximal' := by
        refine ⟨(withConstants_isSatisfiable_iff p.toTheory).mpr p.isSatisfiable, fun ψ ↦ ?_⟩
        let φ := (withConstantsSentenceEquivSingleSorted L₀ α).symm ψ
        rcases p.mem_or_not_mem φ with h | h
        · exact Or.inl ⟨φ, h, _root_.Equiv.apply_symm_apply _ ψ⟩
        · exact Or.inr ⟨∼φ, h, by
            rw [withConstantsSentenceEquivSingleSorted_not, _root_.Equiv.apply_symm_apply]⟩ }
  invFun p₀ :=
    { toTheory := withConstantsSentenceEquivSingleSorted L₀ α ⁻¹' p₀.toTheory
      subset' := by
        rintro _ ⟨φ, hφ, rfl⟩
        change withConstantsSentenceEquivSingleSorted L₀ α _ ∈ p₀.toTheory
        rw [withConstantsSentenceEquivSingleSorted_lhomWithConstants]
        exact p₀.subset' ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      isMaximal' := by
        refine ⟨(withConstants_isSatisfiable_iff _).mp ?_, fun φ ↦ ?_⟩
        · rw [Set.image_preimage_eq _ (withConstantsSentenceEquivSingleSorted L₀ α).surjective]
          exact p₀.isMaximal'.1
        · change withConstantsSentenceEquivSingleSorted L₀ α φ ∈ p₀.toTheory ∨
              withConstantsSentenceEquivSingleSorted L₀ α (∼φ) ∈ p₀.toTheory
          rw [withConstantsSentenceEquivSingleSorted_not]
          exact p₀.mem_or_not_mem _ }
  left_inv p := SetLike.ext fun φ ↦ by
    change φ ∈ withConstantsSentenceEquivSingleSorted L₀ α ⁻¹'
      (withConstantsSentenceEquivSingleSorted L₀ α '' p.toTheory) ↔ φ ∈ p
    rw [Set.preimage_image_eq _ (withConstantsSentenceEquivSingleSorted L₀ α).injective]
    rfl
  right_inv p₀ := SetLike.ext fun ψ ↦ by
    change ψ ∈ withConstantsSentenceEquivSingleSorted L₀ α ''
      (withConstantsSentenceEquivSingleSorted L₀ α ⁻¹' p₀.toTheory) ↔ ψ ∈ p₀
    rw [Set.image_preimage_eq _ (withConstantsSentenceEquivSingleSorted L₀ α).surjective]
    rfl
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨ψ, rfl⟩
    convert MSTheory.CompleteType.isOpen_setOf_mem
      (T := T) ((withConstantsSentenceEquivSingleSorted L₀ α).symm ψ) using 1
    ext p
    change ψ ∈ withConstantsSentenceEquivSingleSorted L₀ α '' p.toTheory ↔
      (withConstantsSentenceEquivSingleSorted L₀ α).symm ψ ∈ p
    exact Set.mem_image_equiv
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨φ, rfl⟩
    exact _root_.CompleteType.isOpen_typesWith (withConstantsSentenceEquivSingleSorted L₀ α φ)

/-- The underlying `L₀[[α]]`-theory of `MSTheory.CompleteType.homeomorphSingleSorted p` is the
image of `p.toTheory` under `withConstantsSentenceEquivSingleSorted`. -/
lemma MSTheory.CompleteType.homeomorphSingleSorted_toTheory {L₀ : Language.{u, v}}
    {T : (MSLanguage.ofSingleSorted L₀).MSTheory} {α : Type z₁} [Nonempty α]
    (p : T.CompleteType (fun _ : Unit ↦ α)) :
    (MSTheory.CompleteType.homeomorphSingleSorted p).toTheory =
      withConstantsSentenceEquivSingleSorted L₀ α '' p.toTheory := by
  unfold MSTheory.CompleteType.homeomorphSingleSorted
  rfl

/-- The underlying theory of `MSTheory.CompleteType.homeomorphSingleSorted.symm p₀` is the
preimage of `p₀.toTheory` under `withConstantsSentenceEquivSingleSorted`. -/
lemma MSTheory.CompleteType.homeomorphSingleSorted_symm_toTheory {L₀ : Language.{u, v}}
    {T : (MSLanguage.ofSingleSorted L₀).MSTheory} {α : Type z₁} [Nonempty α]
    (p₀ : (MSTheory.equivSingleSorted T).CompleteType α) :
    (MSTheory.CompleteType.homeomorphSingleSorted.symm p₀).toTheory =
      withConstantsSentenceEquivSingleSorted L₀ α ⁻¹' p₀.toTheory := by
  unfold MSTheory.CompleteType.homeomorphSingleSorted
  rfl

/-- Membership in `MSTheory.CompleteType.homeomorphSingleSorted p` transfers via the inverse of
`withConstantsSentenceEquivSingleSorted`. -/
@[simp] lemma MSTheory.CompleteType.mem_homeomorphSingleSorted_iff
    {L₀ : Language.{u, v}} {T : (MSLanguage.ofSingleSorted L₀).MSTheory}
    {α : Type z₁} [Nonempty α] (p : T.CompleteType (fun _ : Unit ↦ α)) (ψ : L₀[[α]].Sentence) :
    ψ ∈ MSTheory.CompleteType.homeomorphSingleSorted p ↔
      (withConstantsSentenceEquivSingleSorted L₀ α).symm ψ ∈ p := by
  rw [← SetLike.mem_coe]
  change ψ ∈ (MSTheory.CompleteType.homeomorphSingleSorted p).toTheory ↔ _
  rw [MSTheory.CompleteType.homeomorphSingleSorted_toTheory]
  exact Set.mem_image_equiv

/-- Membership in `MSTheory.CompleteType.homeomorphSingleSorted.symm p₀` transfers via
`withConstantsSentenceEquivSingleSorted`. -/
@[simp] lemma MSTheory.CompleteType.mem_homeomorphSingleSorted_symm_iff
    {L₀ : Language.{u, v}} {T : (MSLanguage.ofSingleSorted L₀).MSTheory}
    {α : Type z₁} [Nonempty α] (p₀ : (MSTheory.equivSingleSorted T).CompleteType α)
    (φ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    φ ∈ MSTheory.CompleteType.homeomorphSingleSorted.symm p₀ ↔
      withConstantsSentenceEquivSingleSorted L₀ α φ ∈ p₀ := by
  rw [← SetLike.mem_coe]
  change φ ∈ (MSTheory.CompleteType.homeomorphSingleSorted.symm p₀).toTheory ↔ _
  rw [MSTheory.CompleteType.homeomorphSingleSorted_symm_toTheory]
  rfl

/-- Preimage of a basic single-sorted Stone cylinder `typesWith ψ` under
`homeomorphSingleSorted` is the basic multi-sorted Stone cylinder for
`(withConstantsSentenceEquivSingleSorted L₀ α).symm ψ`. -/
lemma MSTheory.CompleteType.preimage_typesWith_homeomorphSingleSorted
    {L₀ : Language.{u, v}} {T : (MSLanguage.ofSingleSorted L₀).MSTheory}
    {α : Type z₁} [Nonempty α] (ψ : L₀[[α]].Sentence) :
    MSTheory.CompleteType.homeomorphSingleSorted (T := T) (α := α) ⁻¹'
        (MSTheory.equivSingleSorted T).typesWith ψ =
      {p : T.CompleteType (fun _ : Unit ↦ α) |
        (withConstantsSentenceEquivSingleSorted L₀ α).symm ψ ∈ p} := by
  ext p
  exact MSTheory.CompleteType.mem_homeomorphSingleSorted_iff p ψ

/-- Preimage of a basic multi-sorted Stone cylinder `{p | φ ∈ p}` under
`homeomorphSingleSorted.symm` is the basic single-sorted Stone cylinder
`typesWith (withConstantsSentenceEquivSingleSorted L₀ α φ)`. -/
lemma MSTheory.CompleteType.preimage_setOf_mem_homeomorphSingleSorted_symm
    {L₀ : Language.{u, v}} {T : (MSLanguage.ofSingleSorted L₀).MSTheory}
    {α : Type z₁} [Nonempty α]
    (φ : (MSLanguage.ofSingleSorted L₀)[[fun _ : Unit ↦ α]].MSSentence) :
    (MSTheory.CompleteType.homeomorphSingleSorted (T := T) (α := α)).symm ⁻¹'
        {p : T.CompleteType (fun _ : Unit ↦ α) | φ ∈ p} =
      (MSTheory.equivSingleSorted T).typesWith
        (withConstantsSentenceEquivSingleSorted L₀ α φ) := by
  ext p₀
  exact MSTheory.CompleteType.mem_homeomorphSingleSorted_symm_iff p₀ φ

/-- `MSTheory.CompleteType.homeomorphSingleSorted` sends the realized multi-sorted type
`T.typeOf (fun _ ↦ v)` to Mathlib's realized single-sorted type
`(MSTheory.equivSingleSorted T).typeOf v`. -/
theorem MSTheory.CompleteType.homeomorphSingleSorted_typeOf
    {L₀ : Language.{u, v}} {T : (MSLanguage.ofSingleSorted L₀).MSTheory}
    {α : Type z₁} [Nonempty α] {M : Type w₁} [L₀.Structure M] [Nonempty M]
    [Small.{max u v z₁} M] (hT : M ⊨ MSTheory.equivSingleSorted T) (v : α → M) :
    MSTheory.CompleteType.homeomorphSingleSorted
        (T.typeOf ((MSTheory.models_equivSingleSorted T).mp hT) (fun _ : Unit ↦ v)) =
      (MSTheory.equivSingleSorted T).typeOf v := by
  apply (MSTheory.CompleteType.homeomorphSingleSorted (T := T) (α := α)).symm.injective
  rw [Homeomorph.symm_apply_apply]
  refine SetLike.ext fun φ ↦ ?_
  rw [MSTheory.CompleteType.mem_homeomorphSingleSorted_symm_iff,
    MSTheory.mem_typeOf_iff, ← realize_withConstantsSentenceEquivSingleSorted_withConstants v φ]
  let _ : (Language.constantsOn α).Structure M := Language.constantsOn.structure v
  let _ : (MSTheory.equivSingleSorted T).Model M := hT
  rw [Language.Theory.CompleteType.mem_typeOf,
    Language.Formula.realize_equivSentence_symm]

/-- For nonempty `α`, existence of a multi-sorted complete `α`-type over `T` is equivalent to
existence of a single-sorted complete `α`-type over `MSTheory.equivSingleSorted T`. -/
theorem MSTheory.CompleteType.nonempty_iff_singleSorted {L₀ : Language.{u, v}}
    (T : (MSLanguage.ofSingleSorted L₀).MSTheory) (α : Type z₁) [Nonempty α] :
    Nonempty (T.CompleteType (fun _ : Unit ↦ α)) ↔
      Nonempty ((MSTheory.equivSingleSorted T).CompleteType α) :=
  (MSTheory.CompleteType.homeomorphSingleSorted (T := T) (α := α)).toEquiv.nonempty_congr

/-- Sharpness of `[Nonempty α]` for Stone type spaces: when `L₀` has no `0`-ary function symbols
and `α` is empty, there exists a multi-sorted theory `T` whose multi-sorted `α`-type space is
nonempty while the corresponding single-sorted `α`-type space is empty. -/
theorem MSTheory.CompleteType.exists_nonempty_and_isEmpty_singleSorted
    (L₀ : Language.{u, v}) [IsEmpty (L₀.Functions 0)] (α : Type z₁) [IsEmpty α] :
    ∃ T : (MSLanguage.ofSingleSorted L₀).MSTheory,
      Nonempty (T.CompleteType (fun _ : Unit ↦ α)) ∧
        IsEmpty ((MSTheory.equivSingleSorted T).CompleteType α) := by
  let ψ : (MSLanguage.ofSingleSorted L₀).MSSentence := MSBoundedFormula.all () .falsum
  let T : (MSLanguage.ofSingleSorted L₀).MSTheory := {ψ}
  let M : Unit → Type (max u v z₁) := fun _ ↦ PEmpty
  let instM : (MSLanguage.ofSingleSorted L₀).MSStructure M :=
    { funMap := fun {n σ _} f x ↦
        match n, σ, f with
        | 0, _, f₀ => False.elim (‹IsEmpty (L₀.Functions 0)›.false f₀)
        | _ + 1, _, _ => PEmpty.elim (x 0)
      relMap := fun _ ↦ ∅ }
  have hMT : @MSTheory.Models Unit (MSLanguage.ofSingleSorted L₀) M instM T := by
    intro φ hφ
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    intro a
    exact PEmpty.elim a
  refine ⟨T, ⟨@MSTheory.typeOf Unit (MSLanguage.ofSingleSorted L₀) T M instM hMT
    (fun _ : Unit ↦ α) (fun _ ↦ small_self _) (fun _ a ↦ isEmptyElim a)⟩, ⟨fun p₀ ↦ ?_⟩⟩
  have hsat : (MSTheory.equivSingleSorted T).IsSatisfiable :=
    Language.Theory.CompleteType.nonempty_iff.mp ⟨p₀⟩
  obtain ⟨N⟩ := hsat
  have hN : N ⊨ MSSentence.equivSingleSorted ψ :=
    N.is_model.realize_of_mem _ ⟨ψ, Set.mem_singleton ψ, rfl⟩
  rw [MSSentence.realize_equivSingleSorted] at hN
  exact hN (Classical.arbitrary N)

end SatisfiabilityAndStoneSpace

section Witnesses

-- Non-vacuity witness on an infinite parameter type `ℕ` over the empty language:
-- `homeomorphSingleSorted` is inhabited and preserves a concrete realized type on `ℕ`.
example :
    Nonempty ((∅ : (MSLanguage.ofSingleSorted Language.empty).MSTheory).CompleteType
        (fun _ : Unit ↦ ℕ) ≃ₜ
      (MSTheory.equivSingleSorted
        (∅ : (MSLanguage.ofSingleSorted Language.empty).MSTheory)).CompleteType ℕ) :=
  ⟨MSTheory.CompleteType.homeomorphSingleSorted⟩

example :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    let T : (MSLanguage.ofSingleSorted Language.empty).MSTheory := ∅
    have hT : Language.Theory.Model ℕ (MSTheory.equivSingleSorted T) := by
      rw [Language.Theory.model_iff]
      intro _ hφ
      simp [T] at hφ
    MSTheory.CompleteType.homeomorphSingleSorted
        (T.typeOf ((MSTheory.models_equivSingleSorted T).mp hT) (fun _ ↦ id)) =
      (MSTheory.equivSingleSorted T).typeOf id := by
  intro _ T hT
  exact MSTheory.CompleteType.homeomorphSingleSorted_typeOf hT id

-- Empty-parameter sharpness witness over `Language.empty`.
example :
    ∃ T : (MSLanguage.ofSingleSorted Language.empty)[[fun _ : Unit ↦ Empty]].MSTheory,
      T.IsSatisfiable ∧
        ¬ Language.Theory.IsSatisfiable
          (withConstantsSentenceEquivSingleSorted Language.empty Empty '' T) :=
  exists_isSatisfiable_not_singleSorted_of_isEmpty Language.empty Empty

end Witnesses

end PaperLib.FirstOrder.MSLanguage

end
