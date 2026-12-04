/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Definability.Svenonius

import PaperLib.ModelTheory.MultiSorted.RobinsonConsistency
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Types

/-!
# Padoa's Method, Craig–Robinson–Beth, and Svenonius Definability for Theories

This module develops the classical first-order definability theorems for an expanded predicate
`addRelSymb L n` in `addRelLang L n` over an arbitrary single-sorted language
`L : Language.{u, v}` inside `PaperLib.ModelTheory.Definability`, strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). It complements
`PaperLib.ModelTheory.Definability.ChangMakkaiPadoaSvenonius.ChangMakkaiOrbit` (Chang–Makkai
finite-multiplicity definability and special-model homogeneity) and
`PaperLib.ModelTheory.Definability.ChangMakkaiPadoaSvenonius.SaturatedOrbitDichotomy` (the
saturated bounded-orbit dichotomy and separating witness).

## Main definitions

* `PaperLib.ModelTheory.Definability.Theory.ImplicitlyDefinesAddRel`: implicit definability of
  `addRelSymb L n` over a theory `T : (addRelLang L n).Theory`.
* `PaperLib.ModelTheory.Definability.Theory.ExplicitlyDefinesAddRel`: explicit definability of
  `addRelSymb L n` over a theory `T` by a parameter-free `L`-formula.

## Main results

* `PaperLib.ModelTheory.Definability.Theory.ExplicitlyDefinesAddRel.exists_formula_all_universes`,
  `PaperLib.ModelTheory.Definability.Theory.ImplicitlyDefinesAddRel.all_universes`:
  universe transfer of explicit and implicit definability.
* `PaperLib.ModelTheory.Definability.padoaMethod_nonDefinability_automorphismWitness`: Padoa's
  method via a non-preserving `L`-automorphism.
* `PaperLib.ModelTheory.Definability.explicitlyDefinesAddRel_of_implicitlyDefinesAddRel`,
  `PaperLib.ModelTheory.Definability.bethExplicitDefinability_iff_implicit`: first-order
  Craig–Robinson–Beth theorem over arbitrary `L : Language.{u, v}`.
* `PaperLib.ModelTheory.Definability.svenoniusTheorem_autInvariant_iff_disjExplicit`: Svenonius's
  definability theorem for first-order theories.
* `PaperLib.ModelTheory.Definability.exists_nontrivial_explicitlyDefinesAddRel`,
  `PaperLib.ModelTheory.Definability.exists_nontrivial_padoaMethod_not_implicitlyDefinesAddRel`,
  `PaperLib.ModelTheory.Definability.exists_nontrivial_svenonius_disj_ge_two_not_single`:
  concrete definability, non-definability, and finite-disjunction separation examples.

## References

* E. W. Beth, *On Padoa's method in the theory of definition*, Indag. Math. **15** (1953),
  330–339.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §§2.2, 5.3.
* W. Craig, *Three uses of the Herbrand–Gentzen theorem in relating model theory and proof
  theory*, J. Symbolic Logic **22** (1957), 269–285.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, §§6.6, 10.4–10.5,
  ISBN 978-0-521-30442-9, doi:10.1017/cbo9780511551574.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press,
  §§5.5, 8.6–8.7, ISBN 0521587131.
* A. Padoa, *Essai d'une théorie algébrique des nombres entiers, précédé d'une introduction
  logique à une théorie déductive quelconque*, Bibliothèque du Congrès International de
  Philosophie **3** (1901), 309–365.
* A. Robinson, *A result on consistency and its application to the theory of definition*,
  Indag. Math. **18** (1956), 47–58.
* L. Svenonius, *A theorem on permutations in models*, Theoria **25** (1959), 173–178.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, Ch. 2 & Ch. 4, doi:10.1017/cbo9781139015417.

## Tags

model theory, definability, Padoa's method, Beth definability, Svenonius theorem
-/

public section

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib.ModelTheory.Definability

universe u v w

section PadoaAndBeth

variable {L : Language.{u, v}} {n : ℕ}

/-- A theory `T : (addRelLang L n).Theory` *implicitly defines* `addRelSymb L n` when any two
expansions `R₁, R₂ : Set (Fin n → M)` on the same nonempty `L`-structure `M : Type (max u v)`
modelling `T` must coincide. -/
@[expose]
def Theory.ImplicitlyDefinesAddRel (T : (addRelLang L n).Theory) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] (R₁ R₂ : Set (Fin n → M)),
    @Theory.Model _ M (addRelStructure L M R₁) T →
    @Theory.Model _ M (addRelStructure L M R₂) T → R₁ = R₂

/-- Definitional equality for `Theory.ImplicitlyDefinesAddRel`. -/
theorem Theory.implicitlyDefinesAddRel_def (T : (addRelLang L n).Theory) :
    Theory.ImplicitlyDefinesAddRel T =
      (∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] (R₁ R₂ : Set (Fin n → M)),
        @Theory.Model _ M (addRelStructure L M R₁) T →
        @Theory.Model _ M (addRelStructure L M R₂) T → R₁ = R₂) :=
  rfl

/-- Unfolding characterization for `Theory.ImplicitlyDefinesAddRel`. -/
theorem Theory.implicitlyDefinesAddRel_iff (T : (addRelLang L n).Theory) :
    Theory.ImplicitlyDefinesAddRel T ↔
      ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] (R₁ R₂ : Set (Fin n → M)),
        @Theory.Model _ M (addRelStructure L M R₁) T →
        @Theory.Model _ M (addRelStructure L M R₂) T → R₁ = R₂ :=
  Iff.rfl

/-- A theory `T : (addRelLang L n).Theory` *explicitly defines* `addRelSymb L n` when there is a
parameter-free formula `φ : L.Formula (Fin n)` agreeing with `addRelPred L M` in every nonempty
model `M : Type (max u v)` of `T`. -/
@[expose]
def Theory.ExplicitlyDefinesAddRel (T : (addRelLang L n).Theory) : Prop :=
  ∃ φ : L.Formula (Fin n),
    ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
      M ⊨ T → ∀ x : Fin n → M,
        let _ := (addRelLHom L n).reduct M
        x ∈ addRelPred L M ↔ φ.Realize x

/-- Definitional equality for `Theory.ExplicitlyDefinesAddRel`. -/
theorem Theory.explicitlyDefinesAddRel_def (T : (addRelLang L n).Theory) :
    Theory.ExplicitlyDefinesAddRel T =
      (∃ φ : L.Formula (Fin n),
        ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
          M ⊨ T → ∀ x : Fin n → M,
            let _ := (addRelLHom L n).reduct M
            x ∈ addRelPred L M ↔ φ.Realize x) :=
  rfl

/-- Unfolding characterization for `Theory.ExplicitlyDefinesAddRel`. -/
theorem Theory.explicitlyDefinesAddRel_iff (T : (addRelLang L n).Theory) :
    Theory.ExplicitlyDefinesAddRel T ↔
      ∃ φ : L.Formula (Fin n),
        ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
          M ⊨ T → ∀ x : Fin n → M,
            let _ := (addRelLHom L n).reduct M
            x ∈ addRelPred L M ↔ φ.Realize x :=
  Iff.rfl

private noncomputable def explicitDefSentence (L : Language.{u, v}) (n : ℕ)
    (φ : L.Formula (Fin n)) : (addRelLang L n).Sentence :=
  Formula.iAlls (Fin n)
    ((((addRelSymb L n).formula Term.var).iff ((addRelLHom L n).onFormula φ)).relabel Sum.inr)

private lemma realize_explicitDefSentence_iff {L : Language.{u, v}} {n : ℕ}
    (φ : L.Formula (Fin n)) (M : Type w) [instM : (addRelLang L n).Structure M] :
    M ⊨ explicitDefSentence L n φ ↔
      ∀ x : Fin n → M,
        let _ := (addRelLHom L n).reduct M
        x ∈ addRelPred L M ↔ φ.Realize x := by
  let _ := (addRelLHom L n).reduct M
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  change (Formula.iAlls (Fin n) _).Realize default ↔ _
  rw [Formula.realize_iAlls]
  refine forall_congr' fun x ↦ ?_
  rw [Formula.realize_relabel]
  have hcomp : Sum.elim (default : Empty → M) x ∘ Sum.inr = x := rfl
  change ((((addRelSymb L n).formula Term.var).iff
    ((addRelLHom L n).onFormula φ)).Realize (Sum.elim default x ∘ Sum.inr)) ↔ _
  rw [hcomp, Formula.realize_iff, Formula.realize_rel,
    LHom.realize_onFormula (addRelLHom L n) φ]
  rfl

/-- Explicit definability transfers across all universes via `Theory.ModelsBoundedFormula`. -/
theorem Theory.ExplicitlyDefinesAddRel.exists_formula_all_universes
    {T : (addRelLang L n).Theory} (h : Theory.ExplicitlyDefinesAddRel T) :
    ∃ φ : L.Formula (Fin n),
      ∀ (M : Type w) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → ∀ x : Fin n → M,
          let _ := (addRelLHom L n).reduct M
          x ∈ addRelPred L M ↔ φ.Realize x := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun M _ _ hM ↦ (realize_explicitDefSentence_iff φ M).mp ?_⟩
  have hent : T ⊨ᵇ explicitDefSentence L n φ := by
    rw [Theory.models_sentence_iff]
    exact fun N ↦ (realize_explicitDefSentence_iff φ N.Carrier).mpr (hφ N.Carrier N.is_model)
  exact hent.realize_sentence M

private def equivAddRelOfReduct {L : Language.{u, v}} {n : ℕ} {M : Type*}
    (strL : L.Structure M) (R : Set (Fin n → M)) (σ : @Language.Equiv L M M strL strL) :
    @Language.Equiv (addRelLang L n) M M
      (@addRelStructure L M strL n ((fun y : Fin n → M ↦ σ ∘ y) ⁻¹' R))
      (@addRelStructure L M strL n R) :=
  @Language.Equiv.mk (addRelLang L n) M M
    (@addRelStructure L M strL n ((fun y : Fin n → M ↦ σ ∘ y) ⁻¹' R))
    (@addRelStructure L M strL n R) σ.toEquiv
    (fun {m} f y ↦ @Equiv.map_fun L M M strL strL σ m f y)
    (fun {m} r y ↦ by
      rcases r with r₀ | ⟨⟨_, hmn⟩⟩
      · exact @Equiv.map_rel L M M strL strL σ m r₀ y
      · revert y; cases hmn; exact fun _ ↦ Iff.rfl)

/-- **Padoa's Method**: if a nonempty model `M : Type (max u v)` of `T : (addRelLang L n).Theory`
admits an `L`-automorphism `σ` of its `L`-reduct that fails to preserve `addRelPred L M`, then `T`
neither implicitly nor explicitly defines `addRelSymb L n`. -/
theorem padoaMethod_nonDefinability_automorphismWitness {T : (addRelLang L n).Theory}
    (M : Type (max u v)) [Nonempty M] [instM : (addRelLang L n).Structure M] [hM : M ⊨ T]
    (σ : let _ := (addRelLHom L n).reduct M; M ≃[L] M)
    (x : Fin n → M) (hne : ¬ ((σ ∘ x) ∈ addRelPred L M ↔ x ∈ addRelPred L M)) :
    ¬ Theory.ImplicitlyDefinesAddRel T ∧ ¬ Theory.ExplicitlyDefinesAddRel T := by
  let strL : L.Structure M := (addRelLHom L n).reduct M
  let R₁ : Set (Fin n → M) := addRelPred L M
  let R₂ : Set (Fin n → M) := (fun y : Fin n → M ↦ σ ∘ y) ⁻¹' addRelPred L M
  let s₁ := @addRelStructure L M strL n R₁
  let s₂ := @addRelStructure L M strL n R₂
  have hM₁ : @Theory.Model (addRelLang L n) M s₁ T :=
    (@Theory.model_iff (addRelLang L n) M s₁ T).mpr fun θ hθ ↦ by
      have hs₁ : s₁ = instM := @addRelStructure_reduct L n M instM
      exact hs₁.symm ▸ hM.realize_of_mem θ hθ
  have hM₂ : @Theory.Model (addRelLang L n) M s₂ T :=
    (@Theory.model_iff (addRelLang L n) M s₂ T).mpr fun θ hθ ↦
      (@StrongHomClass.realize_sentence (addRelLang L n) M M s₂ s₁ _ _ _
        (equivAddRelOfReduct strL R₁ σ) θ).mpr (hM₁.realize_of_mem θ hθ)
  have hR_ne : R₁ ≠ R₂ := fun heq ↦ hne (Set.ext_iff.mp heq x).symm
  refine ⟨fun himp ↦ hR_ne (himp M R₁ R₂ hM₁ hM₂), fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hreal := @hφ M _ instM hM
  let _ := strL
  exact hne ((hreal (σ ∘ x)).trans
    ((StrongHomClass.realize_formula σ φ).trans (hreal x).symm))

section BethInterpolationBridge

private abbrev LTwo (L : Language.{u, v}) (n : ℕ) : Language.{u, v} :=
  (addRelLang (addRelLang L n) n)[[Fin n]]

private abbrev LC (L : Language.{u, v}) (n : ℕ) : Language.{u, v} := L[[Fin n]]

private abbrev LExtC (L : Language.{u, v}) (n : ℕ) : Language.{u, v} := (addRelLang L n)[[Fin n]]

private def jExtCToTwo (L : Language.{u, v}) (n : ℕ) (b : Bool) : LExtC L n →ᴸ LTwo L n where
  onFunction := fun {_} f ↦ match f with | Sum.inl g => Sum.inl g | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦ match r with
    | Sum.inl (Sum.inl r₀) => Sum.inl (Sum.inl (Sum.inl r₀))
    | Sum.inl (Sum.inr p) => if b then Sum.inl (Sum.inl (Sum.inr p)) else Sum.inl (Sum.inr p)
    | Sum.inr e => Empty.elim e

private def kExtToTwo (L : Language.{u, v}) (n : ℕ) (b : Bool) : addRelLang L n →ᴸ LTwo L n :=
  (jExtCToTwo L n b).comp ((addRelLang L n).lhomWithConstants (Fin n))

private def relAtConst (L : Language.{u, v}) (n : ℕ) : (LExtC L n).Sentence :=
  Relations.boundedFormula (Sum.inl (addRelSymb L n) : (LExtC L n).Relations n)
    (fun i : Fin n ↦ Constants.term (Sum.inr i : (LExtC L n).Functions 0))

private lemma realize_relAtConst {L : Language.{u, v}} {n : ℕ} {M : Type w}
    (str : (LExtC L n).Structure M) :
    @Sentence.Realize (LExtC L n) M str (relAtConst L n) ↔
      str.RelMap (Sum.inl (addRelSymb L n) : (LExtC L n).Relations n)
        (fun i : Fin n ↦ str.funMap (Sum.inr i : (LExtC L n).Functions 0) Fin.elim0) := by
  let _ := str
  dsimp only [relAtConst, Sentence.Realize, Formula.Realize, Relations.boundedFormula,
    Constants.term, BoundedFormula.Realize, Term.realize]
  refine iff_of_eq (congrArg (str.RelMap _) ?_)
  ext i; congr 1; funext j; exact j.elim0

private abbrev LMS (L : Language.{u, v}) (n : ℕ) : MSLanguage.{u, v, 0} Unit :=
  MSLanguage.ofSingleSorted (LTwo L n)

private def subL (L : Language.{u, v}) (n : ℕ) (b : Bool) : (LMS L n).Sublanguage where
  functions _ _ _ := Set.univ
  relations m _ := { r | (∃ r₀ : L.Relations m, r = Sum.inl (Sum.inl (Sum.inl r₀))) ∨
    (∃ p : ULift.{v} { _u : Unit // m = n },
      r = if b then Sum.inl (Sum.inl (Sum.inr p)) else Sum.inl (Sum.inr p)) }

private lemma subL_sup_eq_top (L : Language.{u, v}) (n : ℕ) :
    subL L n true ⊔ subL L n false = (⊤ : (LMS L n).Sublanguage) := by
  apply MSLanguage.Sublanguage.ext
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by ext f; simp [subL])
  funext m σ; ext r
  simp only [MSLanguage.Sublanguage.sup_relations, MSLanguage.Sublanguage.top_relations,
    Set.mem_union, Set.mem_univ, iff_true, subL]
  rcases r with ((r₀ | p₁) | p₂) | e
  · exact Or.inl (Or.inl ⟨r₀, rfl⟩)
  · exact Or.inl (Or.inr ⟨p₁, rfl⟩)
  · exact Or.inr (Or.inr ⟨p₂, rfl⟩)
  · exact Empty.elim e

private lemma subL_inf_relations (L : Language.{u, v}) (n : ℕ) (m : ℕ) (σ : Fin m → Unit)
    {r : (LMS L n).Relations m σ} (hr : r ∈ (subL L n true ⊓ subL L n false).relations m σ) :
    ∃ r₀ : L.Relations m, r = Sum.inl (Sum.inl (Sum.inl r₀)) := by
  rcases hr with ⟨⟨r₀, rfl⟩ | ⟨_, h₁⟩, ⟨_, h'⟩ | ⟨_, h₂⟩⟩
  · exact ⟨r₀, rfl⟩
  · exact ⟨r₀, rfl⟩
  · rw [ite_eq_left rfl] at h₁; rw [h₁] at h'; cases Sum.inl_injective h'
  · rw [ite_eq_left rfl] at h₁; rw [ite_eq_right Bool.false_ne_true] at h₂; rw [h₁] at h₂; cases h₂

private def toSubL (L : Language.{u, v}) (n : ℕ) (b : Bool) :
    MSLanguage.LHom (MSLanguage.ofSingleSorted (LExtC L n)) (subL L n b).toLanguage where
  onFunction := fun {_ _ _} f ↦ ⟨(jExtCToTwo L n b).onFunction f, trivial⟩
  onRelation := fun {_ _} r ↦ match r with
    | Sum.inl (Sum.inl r₀) => ⟨Sum.inl (Sum.inl (Sum.inl r₀)), Or.inl ⟨r₀, rfl⟩⟩
    | Sum.inl (Sum.inr p) => match b with
      | true => ⟨Sum.inl (Sum.inl (Sum.inr p)), Or.inr ⟨p, rfl⟩⟩
      | false => ⟨Sum.inl (Sum.inr p), Or.inr ⟨p, rfl⟩⟩
    | Sum.inr e => Empty.elim e

private def fromSubL (L : Language.{u, v}) (n : ℕ) (b : Bool) :
    MSLanguage.LHom (subL L n b).toLanguage (MSLanguage.ofSingleSorted (LExtC L n)) where
  onFunction := fun {_ _ _} f ↦ match f.1 with | Sum.inl g => Sum.inl g | Sum.inr c => Sum.inr c
  onRelation := fun {_ _} r ↦ match r.1, r.2 with
    | Sum.inl (Sum.inl (Sum.inl r₀)), _ => Sum.inl (Sum.inl r₀)
    | Sum.inl (Sum.inl (Sum.inr p)), _ => Sum.inl (Sum.inr p)
    | Sum.inl (Sum.inr p), _ => Sum.inl (Sum.inr p)
    | Sum.inr e, _ => Empty.elim e

private lemma fromSubL_comp_toSubL (L : Language.{u, v}) (n : ℕ) (b : Bool) :
    (fromSubL L n b).comp (toSubL L n b) =
      MSLanguage.LHom.id (MSLanguage.ofSingleSorted (LExtC L n)) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext m σ s f; rcases f with g | c <;> cases b <;> rfl
  · funext m σ r; rcases r with (r₀ | p) | e <;> cases b <;> first | rfl | exact Empty.elim e

private noncomputable def fromSubLInf (L : Language.{u, v}) (n : ℕ) :
    MSLanguage.LHom (subL L n true ⊓ subL L n false).toLanguage
      (MSLanguage.ofSingleSorted (LC L n)) where
  onFunction := fun {_ _ _} f ↦ match f.1 with | Sum.inl g => Sum.inl g | Sum.inr c => Sum.inr c
  onRelation := fun {m σ} r ↦ Sum.inl (Classical.choose (subL_inf_relations L n m σ r.2))

private lemma realize_lhom_reduct {L₀ L₁ : Language.{u, v}} {M : Type w}
    (ϕ : L₀ →ᴸ L₁) (s₁ : L₁.Structure M) (σ : L₀.Sentence) :
    @Sentence.Realize L₀ M (@LHom.reduct _ _ ϕ M s₁) σ ↔
      @Sentence.Realize L₁ M s₁ (ϕ.onSentence σ) :=
  (@LHom.realize_onSentence L₀ L₁ M (@LHom.reduct _ _ ϕ M s₁) s₁ ϕ
    (@LHom.isExpansionOn_reduct _ _ ϕ M s₁) σ).symm

private lemma realize_msLHom_reduct {S : Type*} {L₀ L₁ : MSLanguage S} {M : S → Type*}
    (ϕ : MSLanguage.LHom L₀ L₁) (s₁ : L₁.MSStructure M) (σ : L₀.MSSentence) :
    @MSLanguage.MSSentence.Realize S L₀ M (@MSLanguage.LHom.reduct S L₀ L₁ ϕ M s₁) σ ↔
      @MSLanguage.MSSentence.Realize S L₁ M s₁ (ϕ.onSentence σ) :=
  (@MSLanguage.LHom.realize_onSentence S L₀ L₁ M (@MSLanguage.LHom.reduct S L₀ L₁ ϕ M s₁) s₁ ϕ
    (@MSLanguage.LHom.isExpansionOn_reduct S L₀ L₁ ϕ M s₁) σ).symm

private lemma msLHom_realize_equivSingleSorted {L₀ L₁ : Language.{u, v}} (ϕ : L₀ →ᴸ L₁)
    {M : Type w} (str₁ : L₁.Structure M) (σ : L₀.Sentence) :
    @MSLanguage.MSSentence.Realize Unit (MSLanguage.ofSingleSorted L₁) (fun _ ↦ M)
        (MSLanguage.MSStructure.ofSingleSorted str₁)
        ((MSLanguage.LHom.equivSingleSorted.symm ϕ).onSentence
          (MSLanguage.MSSentence.equivSingleSorted.symm σ)) ↔
      @Sentence.Realize L₁ M str₁ (ϕ.onSentence σ) := by
  rw [PaperLib.FirstOrder.MSLanguage.MSSentence.equivSingleSorted_symm_onSentence]
  let _ := str₁
  have h := MSLanguage.MSSentence.realize_equivSingleSorted (L₀ := L₁) (M := M)
    (MSLanguage.MSSentence.equivSingleSorted.symm (ϕ.onSentence σ))
  rw [_root_.Equiv.apply_symm_apply] at h
  exact h.symm

private lemma fromSubL_onSentence_toSubL (L : Language.{u, v}) (n : ℕ) (b : Bool)
    (σ : (LExtC L n).Sentence) :
    (fromSubL L n b).onSentence ((toSubL L n b).onSentence
        (MSLanguage.MSSentence.equivSingleSorted.symm σ)) =
      MSLanguage.MSSentence.equivSingleSorted.symm σ := by
  change (fromSubL L n b).onBoundedFormula ((toSubL L n b).onBoundedFormula _) = _
  rw [← MSLanguage.LHom.comp_onBoundedFormula, fromSubL_comp_toSubL,
    MSLanguage.LHom.id_onBoundedFormula]

private lemma toSubL_comp_eq (L : Language.{u, v}) (n : ℕ) (b : Bool) :
    (subL L n b).toLHom.comp (toSubL L n b) =
      MSLanguage.LHom.equivSingleSorted.symm (jExtCToTwo L n b) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext m σ s f; cases s; rcases f with g | c <;> cases b <;> rfl
  · funext m σ r
    have hσ : σ = fun _ ↦ () := Subsingleton.elim _ _; subst hσ
    rcases r with (r₀ | p) | e <;> cases b <;> first | rfl | exact Empty.elim e

private lemma realize_cardGe_one {L₀ : Language.{u, v}} {M : Type w} [L₀.Structure M] :
    M ⊨ Sentence.cardGe L₀ 1 ↔ Nonempty M := by
  rw [Sentence.realize_cardGe, Nat.cast_one, Cardinal.one_le_iff_ne_zero, Cardinal.mk_ne_zero_iff]

end BethInterpolationBridge

/-- **First-Order Craig–Robinson–Beth Explicit Definability (Forward Direction)**: if a theory
`T : (addRelLang L n).Theory` over an arbitrary language `L : Language.{u, v}` implicitly defines
`addRelSymb L n`, then `T` explicitly defines `addRelSymb L n` by a parameter-free `L`-formula. -/
theorem explicitlyDefinesAddRel_of_implicitlyDefinesAddRel {T : (addRelLang L n).Theory}
    (himp : Theory.ImplicitlyDefinesAddRel T) : Theory.ExplicitlyDefinesAddRel T := by
  classical
  -- Step 1: Establish joint entailment in the doubled language `LTwo L n`.
  let L' := addRelLang L n
  let T_joint : (LTwo L n).Theory :=
    (kExtToTwo L n true).onTheory T ∪ (kExtToTwo L n false).onTheory T
  have hent_two : T_joint ⊨ᵇ ((jExtCToTwo L n true).onSentence (relAtConst L n) ⟹
      (jExtCToTwo L n false).onSentence (relAtConst L n)) := by
    rw [Theory.models_sentence_iff]; intro M
    let strM : (LTwo L n).Structure M := inferInstance
    let S₁ := @LHom.reduct _ _ (kExtToTwo L n true) M strM
    let S₂ := @LHom.reduct _ _ (kExtToTwo L n false) M strM
    have hM_T₁ : @Theory.Model _ M S₁ T := (@Theory.model_iff _ M S₁ T).mpr fun σ hσ ↦
      (realize_lhom_reduct (kExtToTwo L n true) strM σ).mpr
        (M.is_model.realize_of_mem _ (Or.inl ⟨σ, hσ, rfl⟩))
    have hM_T₂ : @Theory.Model _ M S₂ T := (@Theory.model_iff _ M S₂ T).mpr fun σ hσ ↦
      (realize_lhom_reduct (kExtToTwo L n false) strM σ).mpr
        (M.is_model.realize_of_mem _ (Or.inr ⟨σ, hσ, rfl⟩))
    have hred_eq : @LHom.reduct L L' (addRelLHom L n) M S₁ =
        @LHom.reduct L L' (addRelLHom L n) M S₂ := by ext m f xs <;> rfl
    have hR_eq : @addRelPred L n M S₁ = @addRelPred L n M S₂ :=
      @himp M _ (@LHom.reduct L L' (addRelLHom L n) M S₁) _ _
        ((@addRelStructure_reduct L n M S₁).symm ▸ hM_T₁)
        ((hred_eq ▸ @addRelStructure_reduct L n M S₂).symm ▸ hM_T₂)
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
    intro hc₁
    have hc₁' : (fun i : Fin n ↦
          strM.funMap (Sum.inr i : (LTwo L n).Functions 0) Fin.elim0) ∈
        @addRelPred L n M S₁ :=
      (realize_relAtConst (@LHom.reduct _ _ (jExtCToTwo L n true) M strM)).mp
        ((realize_lhom_reduct (jExtCToTwo L n true) strM (relAtConst L n)).mpr hc₁)
    have hc₂' : (fun i : Fin n ↦
          strM.funMap (Sum.inr i : (LTwo L n).Functions 0) Fin.elim0) ∈
        @addRelPred L n M S₂ := hR_eq ▸ hc₁'
    exact (realize_lhom_reduct (jExtCToTwo L n false) strM (relAtConst L n)).mp
      ((realize_relAtConst (@LHom.reduct _ _ (jExtCToTwo L n false) M strM)).mpr hc₂')
  -- Step 2: Compactness yields a finite conjunction `σ₀` entailed by `T`.
  obtain ⟨S_fin, hS_sub, hS_ent⟩ := Theory.models_iff_finset_models.mp hent_two
  have hex_src : ∀ χ ∈ S_fin, ∃ σ ∈ T,
      χ = (kExtToTwo L n true).onSentence σ ∨ χ = (kExtToTwo L n false).onSentence σ :=
    fun χ hχ ↦ by rcases hS_sub hχ with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩ <;> exact ⟨σ, hσ, by tauto⟩
  choose f_src hf_mem hf_eq using hex_src
  let T₀ : Finset L'.Sentence := S_fin.attach.image fun x ↦ f_src x.1 x.2
  let σ₀ : L'.Sentence := Formula.iInf (fun σ : T₀ ↦ σ.1) ⊓ Sentence.cardGe L' 1
  have hT_ent_σ₀ : ∀ (M₀ : Type (max u v)) [Nonempty M₀] [L'.Structure M₀] [M₀ ⊨ T],
      M₀ ⊨ σ₀ := fun M₀ _ _ hMT ↦ (Sentence.realize_inf M₀).mpr
    ⟨Formula.realize_iInf.mpr fun ⟨σ, hσ⟩ ↦ by
        obtain ⟨⟨χ, hχ⟩, _, rfl⟩ := Finset.mem_image.mp hσ
        exact hMT.realize_of_mem _ (hf_mem χ hχ),
      realize_cardGe_one.mpr inferInstance⟩
  let σc : (LExtC L n).Sentence := (L'.lhomWithConstants (Fin n)).onSentence σ₀
  have hent_single_two : ∀ (M : Type (max u v)) [(LTwo L n).Structure M],
      M ⊨ (jExtCToTwo L n true).onSentence (σc ⊓ relAtConst L n) →
      M ⊨ (jExtCToTwo L n false).onSentence (σc ⟹ relAtConst L n) := fun M strM h₁ ↦ by
    let S₁ := @LHom.reduct _ _ (kExtToTwo L n true) M strM
    let S₂ := @LHom.reduct _ _ (kExtToTwo L n false) M strM
    have h₁_split := (@Sentence.realize_inf (LExtC L n) M
        (@LHom.reduct _ _ (jExtCToTwo L n true) M strM) σc (relAtConst L n)).mp
      ((realize_lhom_reduct (jExtCToTwo L n true) strM _).mpr h₁)
    have hk_eq : ∀ b, (kExtToTwo L n b).onSentence σ₀ = (jExtCToTwo L n b).onSentence σc := fun b ↦
      congrFun (LHom.comp_onBoundedFormula (jExtCToTwo L n b) (L'.lhomWithConstants (Fin n))) σ₀
    have hM_σ₀₁ := (@Sentence.realize_inf L' M S₁ _ _).mp
      ((realize_lhom_reduct (kExtToTwo L n true) strM σ₀).mpr
        (hk_eq true ▸ (realize_lhom_reduct (jExtCToTwo L n true) strM σc).mp h₁_split.1))
    have hM_ne : Nonempty M := (@realize_cardGe_one L' M S₁).mp hM_σ₀₁.2
    refine (realize_lhom_reduct (jExtCToTwo L n false) strM _).mp ?_
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]; intro h₂_σc
    have hM_σ₀₂ := (@Sentence.realize_inf L' M S₂ _ _).mp
      ((realize_lhom_reduct (kExtToTwo L n false) strM σ₀).mpr
        (hk_eq false ▸ (realize_lhom_reduct (jExtCToTwo L n false) strM σc).mp h₂_σc))
    have hM_Sfin : M ⊨ (S_fin : (LTwo L n).Theory) := (Theory.model_iff _).mpr fun χ hχ ↦ by
      have hmem : f_src χ hχ ∈ T₀ :=
        Finset.mem_image.mpr ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩
      rcases hf_eq χ hχ with h_inl | h_inr
      · rw [h_inl, ← realize_lhom_reduct (kExtToTwo L n true) strM]
        exact (@Formula.realize_iInf L' M S₁ Empty T₀ _ (fun σ : T₀ ↦ σ.1) default).mp
          hM_σ₀₁.1 ⟨f_src χ hχ, hmem⟩
      · rw [h_inr, ← realize_lhom_reduct (kExtToTwo L n false) strM]
        exact (@Formula.realize_iInf L' M S₂ Empty T₀ _ (fun σ : T₀ ↦ σ.1) default).mp
          hM_σ₀₂.1 ⟨f_src χ hχ, hmem⟩
    have himp_sent := hS_ent.realize_sentence M
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at himp_sent
    exact (realize_lhom_reduct (jExtCToTwo L n false) strM (relAtConst L n)).mpr
      (himp_sent ((realize_lhom_reduct (jExtCToTwo L n true) strM (relAtConst L n)).mp h₁_split.2))
  -- Step 3: Lift to `MSLanguage.Sublanguage` and apply multi-sorted Craig interpolation.
  let φ₁_MS := (toSubL L n true).onSentence
    (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ relAtConst L n))
  let φ₂_MS := (toSubL L n false).onSentence
    (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ relAtConst L n))
  let inc₁ := MSLanguage.Sublanguage.inclusion
    (L₁ := subL L n true) (L₂ := subL L n true ⊔ subL L n false) le_sup_left
  let inc₂ := MSLanguage.Sublanguage.inclusion
    (L₁ := subL L n false) (L₂ := subL L n true ⊔ subL L n false) le_sup_right
  have hent_MS : MSLanguage.MSTheory.ModelsBoundedFormula
      ({inc₁.onSentence φ₁_MS} : (subL L n true ⊔ subL L n false).toLanguage.MSTheory)
      (inc₂.onSentence φ₂_MS) := by
    rw [MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff]; intro M₀ instM₀ hM₀
    have htop₁ := MSLanguage.Sublanguage.toLHom_comp_inclusion
      (L₁ := subL L n true) (L₂ := subL L n true ⊔ subL L n false) le_sup_left
    have htop₂ := MSLanguage.Sublanguage.toLHom_comp_inclusion
      (L₁ := subL L n false) (L₂ := subL L n true ⊔ subL L n false) le_sup_right
    let strLMS : (LMS L n).MSStructure M₀ :=
      { funMap := fun f x ↦ instM₀.funMap ⟨f, by rw [subL_sup_eq_top]; trivial⟩ x
        relMap := fun r ↦ instM₀.relMap ⟨r, by rw [subL_sup_eq_top]; trivial⟩ }
    have hexp_sup : @MSLanguage.LHom.IsExpansionOn Unit _ _
        (subL L n true ⊔ subL L n false).toLHom M₀ instM₀ strLMS := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    have hM₀_eq : (fun _ : Unit ↦ M₀ ()) = M₀ := funext fun u ↦ by cases u; rfl
    let strUnit : (LMS L n).MSStructure (fun _ : Unit ↦ M₀ ()) := hM₀_eq ▸ strLMS
    let strTwo : (LTwo L n).Structure (M₀ ()) := MSLanguage.MSStructure.toSingleSorted strUnit
    have hstrUnit_eq : MSLanguage.MSStructure.ofSingleSorted strTwo = strUnit :=
      MSLanguage.MSStructure.equivSingleSorted.symm_apply_apply strUnit
    have h₁_LMS := (@MSLanguage.LHom.realize_onSentence Unit _ _ M₀ instM₀ strLMS
      (subL L n true ⊔ subL L n false).toLHom hexp_sup (inc₁.onSentence φ₁_MS)).mpr
      (hM₀ _ (Set.mem_singleton _))
    dsimp only [φ₁_MS] at h₁_LMS
    change MSLanguage.MSSentence.Realize M₀
      ((subL L n true ⊔ subL L n false).toLHom.onBoundedFormula
        (inc₁.onBoundedFormula ((toSubL L n true).onBoundedFormula _))) at h₁_LMS
    rw [← MSLanguage.LHom.comp_onBoundedFormula, htop₁, ← MSLanguage.LHom.comp_onBoundedFormula,
      toSubL_comp_eq] at h₁_LMS
    have h₁_two : @Sentence.Realize (LTwo L n) (M₀ ()) strTwo
        ((jExtCToTwo L n true).onSentence (σc ⊓ relAtConst L n)) := by
      cases hM₀_eq
      exact (msLHom_realize_equivSingleSorted (jExtCToTwo L n true) strTwo
        (σc ⊓ relAtConst L n)).mp (hstrUnit_eq.symm ▸ h₁_LMS)
    have h₂_LMS : MSLanguage.MSSentence.Realize M₀
        ((MSLanguage.LHom.equivSingleSorted.symm (jExtCToTwo L n false)).onSentence
          (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ relAtConst L n))) := by
      have h₂ := @hent_single_two (M₀ ()) strTwo h₁_two
      have htr := (msLHom_realize_equivSingleSorted (jExtCToTwo L n false) strTwo
        (σc ⟹ relAtConst L n)).mpr h₂
      cases hM₀_eq; rwa [hstrUnit_eq] at htr
    change MSLanguage.MSSentence.Realize M₀
      ((MSLanguage.LHom.equivSingleSorted.symm (jExtCToTwo L n false)).onBoundedFormula _) at h₂_LMS
    rw [← toSubL_comp_eq L n false, MSLanguage.LHom.comp_onBoundedFormula] at h₂_LMS
    change MSLanguage.MSSentence.Realize M₀
      ((subL L n false).toLHom.onBoundedFormula φ₂_MS) at h₂_LMS
    rw [← htop₂, MSLanguage.LHom.comp_onBoundedFormula] at h₂_LMS
    exact (@MSLanguage.LHom.realize_onSentence Unit _ _ M₀ instM₀ strLMS
      (subL L n true ⊔ subL L n false).toLHom hexp_sup (inc₂.onSentence φ₂_MS)).mp h₂_LMS
  -- Step 4: Translate the interpolant back to a parameter-free `L`-formula defining `addRelPred`.
  obtain ⟨θ_MS, hθ₁, hθ₂⟩ := MSLanguage.Sublanguage.craig_interpolation hent_MS
  let θ_LC : (LC L n).Sentence :=
    MSLanguage.MSSentence.equivSingleSorted ((fromSubLInf L n).onSentence θ_MS)
  refine ⟨Formula.equivSentence.symm θ_LC, fun M₀ _ instM₀ hM₀ x ↦ ?_⟩
  let strL₀ : L.Structure M₀ := (addRelLHom L n).reduct M₀
  let strCon := constantsOn.structure x
  let strExtC := @Language.withConstantsStructure L' M₀ instM₀ (Fin n) strCon
  let strLC := @Language.withConstantsStructure L M₀ strL₀ (Fin n) strCon
  have hσc_true : @Sentence.Realize (LExtC L n) M₀ strExtC σc :=
    (@LHom.realize_onSentence _ _ M₀ instM₀ strExtC (L'.lhomWithConstants (Fin n))
      (@LHom.sumInl_isExpansionOn _ _ M₀ instM₀ strCon) σ₀).mpr (hT_ent_σ₀ M₀)
  have hrelAtConst_iff : @Sentence.Realize (LExtC L n) M₀ strExtC (relAtConst L n) ↔
      x ∈ addRelPred L M₀ := by rw [realize_relAtConst strExtC]; rfl
  dsimp only; rw [@Formula.realize_equivSentence_symm L M₀ strL₀ (Fin n) θ_LC x, ← hrelAtConst_iff]
  let strMS_ExtC := MSLanguage.MSStructure.ofSingleSorted strExtC
  let strInf := @MSLanguage.LHom.reduct Unit (subL L n true ⊓ subL L n false).toLanguage
    (MSLanguage.ofSingleSorted (LC L n)) (fromSubLInf L n) (fun _ ↦ M₀)
    (MSLanguage.MSStructure.ofSingleSorted strLC)
  have hθ_LC_iff_MS : @Sentence.Realize (LC L n) M₀ strLC θ_LC ↔
      @MSLanguage.MSSentence.Realize Unit _ (fun _ ↦ M₀) strInf θ_MS := by
    let _ := strLC
    have h1 := MSLanguage.MSSentence.realize_equivSingleSorted
      (L₀ := LC L n) (M := M₀) ((fromSubLInf L n).onSentence θ_MS)
    exact h1.trans (realize_msLHom_reduct (fromSubLInf L n)
      (MSLanguage.MSStructure.ofSingleSorted strLC) θ_MS).symm
  have hInf_eq : ∀ b : Bool,
      @MSLanguage.LHom.reduct Unit _ _ (MSLanguage.Sublanguage.inclusion
        (by cases b <;> [exact inf_le_right; exact inf_le_left])) (fun _ ↦ M₀)
        (@MSLanguage.LHom.reduct Unit (subL L n b).toLanguage _ (fromSubL L n b)
          (fun _ ↦ M₀) strMS_ExtC) = strInf := fun b ↦ by
    refine MSLanguage.MSStructure.ext ?_ ?_
    · funext m σ s ⟨f, _⟩ xs
      rcases f with g | c <;> cases b <;> rfl
    · funext m σ ⟨r, hr⟩
      ext xs
      have hspec := Classical.choose_spec (subL_inf_relations L n m σ hr)
      have h_onRel : ∀ (b' : Bool) (hmem : r ∈ (subL L n b').relations m σ),
          (fromSubL L n b').onRelation (σ := σ) ⟨r, hmem⟩ =
            Sum.inl (Sum.inl (Classical.choose (subL_inf_relations L n m σ hr))) := by
        intro b' hmem
        have hgen : ∀ (z : (LMS L n).Relations m σ) (hz : z ∈ (subL L n b').relations m σ)
            (r₀ : L.Relations m), z = Sum.inl (Sum.inl (Sum.inl r₀)) →
            (fromSubL L n b').onRelation (σ := σ) ⟨z, hz⟩ = Sum.inl (Sum.inl r₀) := by
          rintro _ _ r₀ rfl; rfl
        exact hgen r hmem _ hspec
      cases b
      · exact (congrArg (fun rel ↦ strExtC.RelMap rel xs) (h_onRel false _)).to_iff
      · exact (congrArg (fun rel ↦ strExtC.RelMap rel xs) (h_onRel true _)).to_iff
  rw [hθ_LC_iff_MS]; constructor
  · intro h_rel
    let strSub₁ := @MSLanguage.LHom.reduct Unit (subL L n true).toLanguage _ (fromSubL L n true)
      (fun _ ↦ M₀) strMS_ExtC
    let _ := strSub₁
    have h₁_sub : @MSLanguage.MSSentence.Realize Unit _ (fun _ ↦ M₀) strSub₁ φ₁_MS := by
      rw [realize_msLHom_reduct, fromSubL_onSentence_toSubL]
      let _ := strExtC
      exact (MSLanguage.MSSentence.realize_equivSingleSorted (L₀ := LExtC L n) (M := M₀)
        (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ relAtConst L n))).mp
        (by
          rw [_root_.Equiv.apply_symm_apply]
          exact (@Sentence.realize_inf (LExtC L n) M₀ strExtC σc (relAtConst L n)).mpr
            ⟨hσc_true, h_rel⟩)
    have hθ_sub₁ := (MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff.mp hθ₁) (fun _ ↦ M₀)
      fun χ hχ ↦ by rcases Set.mem_singleton_iff.mp hχ with rfl; exact h₁_sub
    have hr := realize_msLHom_reduct (MSLanguage.Sublanguage.inclusion (L₁ := subL L n true ⊓
      subL L n false) (L₂ := subL L n true) inf_le_left) strSub₁ θ_MS
    rw [hInf_eq true] at hr; exact hr.mpr hθ_sub₁
  · intro hθ_inf
    let strSub₂ := @MSLanguage.LHom.reduct Unit (subL L n false).toLanguage _ (fromSubL L n false)
      (fun _ ↦ M₀) strMS_ExtC
    let _ := strSub₂
    have hr := realize_msLHom_reduct (MSLanguage.Sublanguage.inclusion (L₁ := subL L n true ⊓
      subL L n false) (L₂ := subL L n false) inf_le_right) strSub₂ θ_MS
    rw [hInf_eq false] at hr
    have h₂_sub := (MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff.mp hθ₂) (fun _ ↦ M₀)
      fun χ hχ ↦ by rcases Set.mem_singleton_iff.mp hχ with rfl; exact hr.mp hθ_inf
    rw [realize_msLHom_reduct, fromSubL_onSentence_toSubL] at h₂_sub
    have h₂_single : @Sentence.Realize (LExtC L n) M₀ strExtC (σc ⟹ relAtConst L n) := by
      let _ := strExtC
      have h := (MSLanguage.MSSentence.realize_equivSingleSorted (L₀ := LExtC L n) (M := M₀)
        (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ relAtConst L n))).mpr h₂_sub
      rwa [_root_.Equiv.apply_symm_apply] at h
    exact ((@Sentence.realize_imp (LExtC L n) M₀ strExtC σc (relAtConst L n)).mp h₂_single)
      hσc_true

/-- **First-Order Craig–Robinson–Beth Explicit Definability Theorem**: for every language
`L : Language.{u, v}`, arity `n : ℕ`, and theory `T : (addRelLang L n).Theory`, `T` implicitly
defines `addRelSymb L n` if and only if `T` explicitly defines `addRelSymb L n`. -/
theorem bethExplicitDefinability_iff_implicit (T : (addRelLang L n).Theory) :
    Theory.ImplicitlyDefinesAddRel T ↔ Theory.ExplicitlyDefinesAddRel T := by
  refine ⟨explicitlyDefinesAddRel_of_implicitlyDefinesAddRel, fun ⟨φ, hφ⟩ M _ sM R₁ R₂ h₁ h₂ ↦ ?_⟩
  ext x
  have h1 := @hφ M _ (addRelStructure L M R₁) h₁ x
  have h2 := @hφ M _ (addRelStructure L M R₂) h₂ x
  have hr₁ : @LHom.reduct L (addRelLang L n) (addRelLHom L n) M (addRelStructure L M R₁) = sM := by
    ext m f xs <;> rfl
  have hr₂ : @LHom.reduct L (addRelLang L n) (addRelLHom L n) M (addRelStructure L M R₂) = sM := by
    ext m f xs <;> rfl
  rw [addRelPred_addRelStructure, hr₁] at h1
  rw [addRelPred_addRelStructure, hr₂] at h2
  exact h1.trans h2.symm

/-- Existence of a nontrivial positive Beth definability example over `Language.empty`: there
exist an arity `n : ℕ`, a theory `T : (addRelLang Language.empty n).Theory`, and a nontrivial
model `M : Type` of `T` such that `T` both explicitly and implicitly defines
`addRelSymb Language.empty n`. -/
theorem exists_nontrivial_explicitlyDefinesAddRel :
    ∃ (n : ℕ) (T : (addRelLang Language.empty n).Theory)
      (M : Type) (_ : Nontrivial M) (_ : (addRelLang Language.empty n).Structure M),
      M ⊨ T ∧ Theory.ExplicitlyDefinesAddRel T ∧ Theory.ImplicitlyDefinesAddRel T := by
  let L := Language.empty; let φ : L.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)
  let T : (addRelLang L 2).Theory := {explicitDefSentence L 2 φ}
  let _ : L.Structure ℤ := Language.emptyStructure
  let _ : (addRelLang L 2).Structure ℤ := addRelStructure L ℤ { x | x 0 = x 1 }
  have hM : ℤ ⊨ T := (Theory.model_iff _).mpr fun σ hσ ↦ by
    rcases Set.mem_singleton_iff.mp hσ with rfl
    exact (realize_explicitDefSentence_iff φ ℤ).mpr fun x ↦ by simp [φ, Formula.realize_equal]
  have hexp : Theory.ExplicitlyDefinesAddRel T := ⟨φ, fun M _ _ hMT x ↦
    (realize_explicitDefSentence_iff φ M).mp (hMT.realize_of_mem _ (Set.mem_singleton _)) x⟩
  exact ⟨2, T, ℤ, inferInstance, inferInstance, hM, hexp,
    (bethExplicitDefinability_iff_implicit T).mpr hexp⟩

/-- Existence of a nontrivial Padoa non-definability example over `Language.empty`: there exist
an arity `n : ℕ`, a theory `T : (addRelLang Language.empty n).Theory`, and a nontrivial model
`M : Type` of `T` such that `T` neither implicitly nor explicitly defines
`addRelSymb Language.empty n`. -/
theorem exists_nontrivial_padoaMethod_not_implicitlyDefinesAddRel :
    ∃ (n : ℕ) (T : (addRelLang Language.empty n).Theory)
      (M : Type) (_ : Nontrivial M) (_ : (addRelLang Language.empty n).Structure M),
      M ⊨ T ∧ ¬ Theory.ImplicitlyDefinesAddRel T ∧ ¬ Theory.ExplicitlyDefinesAddRel T := by
  let L := Language.empty; let T : (addRelLang L 1).Theory := ∅
  let _ : L.Structure ℤ := Language.emptyStructure
  let instZ : (addRelLang L 1).Structure ℤ := addRelStructure L ℤ { x | x 0 = 0 }
  let _ : (addRelLang L 1).Structure ℤ := instZ
  let σ : let _ := (addRelLHom L 1).reduct ℤ; ℤ ≃[L] ℤ :=
    { toEquiv := Equiv.addLeft (1 : ℤ), map_fun' := fun f _ ↦ Empty.elim f,
      map_rel' := fun r _ ↦ Empty.elim r }
  have hne : ¬ ((σ ∘ (![0] : Fin 1 → ℤ)) ∈ addRelPred L ℤ ↔
      (![0] : Fin 1 → ℤ) ∈ addRelPred L ℤ) := by
    change ¬ ((1 : ℤ) + 0 = 0 ↔ (0 : ℤ) = 0); decide
  obtain ⟨hnimp, hnexp⟩ := padoaMethod_nonDefinability_automorphismWitness (T := T) ℤ σ ![0] hne
  exact ⟨1, T, ℤ, inferInstance, instZ, (Theory.model_iff _).mpr fun _ h ↦ False.elim h,
    hnimp, hnexp⟩

end PadoaAndBeth

section SvenoniusForTheories

variable {L : Language.{u, v}} {n : ℕ}

/-- **Svenonius's Definability Theorem for Theories**: for any language `L : Language.{u, v}`,
arity `n : ℕ`, and theory `T : (addRelLang L n).Theory`, `addRelPred L M` is preserved by every
`L`-automorphism of every nonempty model `M : Type (max u v)` of `T` if and only if there exists
a nonempty finite list `Φ : List (L.Formula (Fin n))` such that every nonempty model
`M : Type (max u v)` of `T` defines `addRelPred L M` via some `φ ∈ Φ`. -/
theorem svenoniusTheorem_autInvariant_iff_disjExplicit (T : (addRelLang L n).Theory) :
    (∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
      M ⊨ T →
      ∀ (σ : let _ := (addRelLHom L n).reduct M; M ≃[L] M) (x : Fin n → M),
        (σ ∘ x) ∈ addRelPred L M ↔ x ∈ addRelPred L M) ↔
      ∃ Φ : List (L.Formula (Fin n)), Φ ≠ [] ∧
        ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
          M ⊨ T → ∃ φ ∈ Φ, ∀ x : Fin n → M,
            let _ := (addRelLHom L n).reduct M
            x ∈ addRelPred L M ↔ φ.Realize x := by
  classical
  constructor
  · -- Step 1: Compactness and single-structure Svenonius extract a finite defining list `Φ`.
    intro hinv
    let T' : (addRelLang L n).Theory :=
      T ∪ Set.range fun φ : L.Formula (Fin n) ↦ ∼(explicitDefSentence L n φ)
    have hunsat : ¬ T'.IsSatisfiable := by
      rintro ⟨M₀⟩
      let M : Type (max u v) := M₀.Carrier
      let _ := (addRelLHom L n).reduct M
      have hdef : (∅ : Set M).Definable L (addRelPred (n := n) L M) :=
        (@svenonius_iff L M _ n (addRelPred L M)).mpr fun D instD heq β x ↦ by
          let _ := instD
          have heq' : M ≅[addRelLang L n] D := by rwa [addRelStructure_reduct M] at heq
          have _ : Nonempty D := heq'.nonempty
          have hMT : M ⊨ T := (Theory.model_iff T).mpr fun σ hσ ↦
            M₀.is_model.realize_of_mem σ (Set.mem_union_left _ hσ)
          exact hinv D heq'.theory_model β x
      obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp hdef
      have hMφ : M ⊨ explicitDefSentence L n φ := (realize_explicitDefSentence_iff φ M).mpr
        fun x ↦ by simpa [Set.mem_ofPred_eq] using Set.ext_iff.mp hφ x
      exact (Sentence.realize_not M).mp
        (M₀.is_model.realize_of_mem _ (Set.mem_union_right _ ⟨φ, rfl⟩)) hMφ
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hunsat
    push Not at hunsat
    obtain ⟨Δ, hΔ_sub, hΔ_unsat⟩ := hunsat
    let Δneg := Δ.filter fun σ ↦ σ ∈ Set.range fun φ : L.Formula (Fin n) ↦
      ∼(explicitDefSentence L n φ)
    let Φ₀ : List (L.Formula (Fin n)) := Δneg.toList.map fun σ ↦
      if h : ∃ φ : L.Formula (Fin n), ∼(explicitDefSentence L n φ) = σ then
        Classical.choose h else ⊤
    let Φ : List (L.Formula (Fin n)) := if Φ₀.isEmpty then [⊤] else Φ₀
    have hΦ_ne : Φ ≠ [] := by
      dsimp only [Φ]; split_ifs with h
      · exact List.cons_ne_nil _ _
      · intro hnil; simp [hnil] at h
    refine ⟨Φ, hΦ_ne, fun M _ _ hMT ↦ ?_⟩
    by_contra! hnone
    have hMΔ : M ⊨ (Δ : (addRelLang L n).Theory) := (Theory.model_iff _).mpr fun σ hσ ↦ by
      rcases hΔ_sub hσ with hσT | ⟨φ, rfl⟩
      · exact hMT.realize_of_mem σ hσT
      · have hex_ψ : ∃ ψ : L.Formula (Fin n),
            ∼(explicitDefSentence L n ψ) = ∼(explicitDefSentence L n φ) := ⟨φ, rfl⟩
        let ψ := Classical.choose hex_ψ
        have hψ_in_Φ₀ : ψ ∈ Φ₀ := List.mem_map.mpr ⟨∼(explicitDefSentence L n φ),
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hσ, ⟨φ, rfl⟩⟩), by simp [hex_ψ, ψ]⟩
        have hΦ₀_ne : Φ₀.isEmpty = false := by
          cases h₀ : Φ₀ with | nil => simp [h₀] at hψ_in_Φ₀ | cons _ _ => rfl
        have hnψ : ¬ M ⊨ explicitDefSentence L n ψ := by
          rw [realize_explicitDefSentence_iff]; push Not
          exact hnone ψ (by simpa [Φ, hΦ₀_ne] using hψ_in_Φ₀)
        have heq_sent : ∼(explicitDefSentence L n φ) = ∼(explicitDefSentence L n ψ) :=
          (Classical.choose_spec hex_ψ).symm
        dsimp only; rw [heq_sent]
        exact (Sentence.realize_not M).mpr hnψ
    exact hΔ_unsat (Theory.Model.isSatisfiable M)
  · -- Step 2: Any defining formula in `Φ` is preserved by every `L`-automorphism.
    rintro ⟨Φ, _, hΦ⟩ M _ _ hMT σ x
    obtain ⟨φ, -, hφ⟩ := hΦ M hMT
    let _ := (addRelLHom L n).reduct M
    exact (hφ (σ ∘ x)).trans ((StrongHomClass.realize_formula σ φ).trans (hφ x).symm)

/-- Separating example requiring `≥ 2` Svenonius disjuncts: over `Language.empty`, there
exist an arity `n : ℕ` and a satisfiable theory `T : (addRelLang Language.empty n).Theory`
that fails both explicit and implicit definability yet is defined over every nonempty model
`M : Type` by a nonempty finite list `Φ : List (Language.empty.Formula (Fin n))`, with every
such defining list having length at least `2`. -/
theorem exists_nontrivial_svenonius_disj_ge_two_not_single :
    ∃ (n : ℕ) (T : (addRelLang Language.empty n).Theory),
      T.IsSatisfiable ∧
      ¬ Theory.ExplicitlyDefinesAddRel T ∧
      ¬ Theory.ImplicitlyDefinesAddRel T ∧
      (∀ Φ : List (Language.empty.Formula (Fin n)),
        (∀ (M : Type) [Nonempty M] [(addRelLang Language.empty n).Structure M],
          M ⊨ T → ∃ φ ∈ Φ, ∀ x : Fin n → M,
            let _ := (addRelLHom Language.empty n).reduct M
            x ∈ addRelPred Language.empty M ↔ φ.Realize x) → 2 ≤ Φ.length) ∧
      (∃ Φ : List (Language.empty.Formula (Fin n)), Φ ≠ [] ∧
        ∀ (M : Type) [Nonempty M] [(addRelLang Language.empty n).Structure M],
          M ⊨ T → ∃ φ ∈ Φ, ∀ x : Fin n → M,
            let _ := (addRelLHom Language.empty n).reduct M
            x ∈ addRelPred Language.empty M ↔ φ.Realize x) := by
  let L := Language.empty; let L' := addRelLang L 1
  let T : L'.Theory := {explicitDefSentence L 1 ⊤ ⊔ explicitDefSentence L 1 ⊥}
  let _ : L.Structure Bool := Language.emptyStructure
  let sUniv : L'.Structure Bool := @addRelStructure L Bool _ 1 Set.univ
  let sEmpty : L'.Structure Bool := @addRelStructure L Bool _ 1 ∅
  have hUniv : @Theory.Model L' Bool sUniv T := by
    let _ := sUniv
    refine (Theory.model_iff _).mpr fun σ hσ ↦ ?_; rcases Set.mem_singleton_iff.mp hσ with rfl
    exact (Sentence.realize_sup Bool).mpr (Or.inl ((realize_explicitDefSentence_iff ⊤ Bool).mpr
      fun _ ↦ by simp [addRelPred_addRelStructure]))
  have hEmpty : @Theory.Model L' Bool sEmpty T := by
    let _ := sEmpty
    refine (Theory.model_iff _).mpr fun σ hσ ↦ ?_; rcases Set.mem_singleton_iff.mp hσ with rfl
    exact (Sentence.realize_sup Bool).mpr (Or.inr ((realize_explicitDefSentence_iff ⊥ Bool).mpr
      fun _ ↦ by simp [addRelPred_addRelStructure]))
  have hnimp : ¬ Theory.ImplicitlyDefinesAddRel T := fun himp ↦
    Set.empty_ne_univ (himp Bool Set.univ ∅ hUniv hEmpty).symm
  refine ⟨1, T, @Theory.Model.isSatisfiable L' T Bool _ sUniv hUniv,
    by rwa [← bethExplicitDefinability_iff_implicit], hnimp, ?_, ?_⟩
  · intro Φ hΦ; by_contra! hlt
    have hle : Φ.length ≤ 1 := Nat.lt_succ_iff.mp hlt
    rcases Φ with _ | ⟨φ, _ | ⟨ψ, t⟩⟩
    · obtain ⟨_, hmem, _⟩ := @hΦ Bool _ sUniv hUniv; simp at hmem
    · obtain ⟨ψ₁, h₁, hψ₁⟩ := @hΦ Bool _ sUniv hUniv
      obtain ⟨ψ₂, h₂, hψ₂⟩ := @hΦ Bool _ sEmpty hEmpty
      simp only [List.mem_singleton] at h₁ h₂; subst h₁; subst h₂
      have hf := (hψ₂ ![true]).mpr ((hψ₁ ![true]).mp (by simp [sUniv, addRelPred_addRelStructure]))
      simp [sEmpty, addRelPred_addRelStructure] at hf
    · simp at hle
  · refine ⟨[⊤, ⊥], List.cons_ne_nil _ _, fun M _ _ hMT ↦ ?_⟩
    rcases (Sentence.realize_sup M).mp (hMT.realize_of_mem _ (Set.mem_singleton _)) with h1 | h2
    · exact ⟨⊤, List.mem_cons_self, (realize_explicitDefSentence_iff ⊤ M).mp h1⟩
    · exact ⟨⊥, List.mem_cons_of_mem _ List.mem_cons_self,
        (realize_explicitDefSentence_iff ⊥ M).mp h2⟩

end SvenoniusForTheories

end PaperLib.ModelTheory.Definability
