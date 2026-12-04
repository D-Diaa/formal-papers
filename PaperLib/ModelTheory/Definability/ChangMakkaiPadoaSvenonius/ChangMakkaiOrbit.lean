/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Definability.Svenonius
public import PaperLib.ModelTheory.Saturation.SpecialModel
public import Mathlib.Data.Set.Card

import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import PaperLib.ModelTheory.Saturation.SpecialMorphism
import TauCeti.ModelTheory.LanguageMap

/-!
# Chang–Makkai Finite-Multiplicity Definability and Special-Model Homogeneity

This module develops the Chang–Makkai / Kueker–Reyes finite-multiplicity definability theorem for
an expanded predicate `addRelSymb L n` in `addRelLang L n` over an arbitrary single-sorted language
`L : Language.{u, v}` inside `PaperLib.ModelTheory.Definability`, strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). It complements
`PaperLib.ModelTheory.Definability.ChangMakkaiPadoaSvenonius.SvenoniusChangMakkai` (Padoa's
method, Beth definability, and Svenonius's theorem) and
`PaperLib.ModelTheory.Definability.ChangMakkaiPadoaSvenonius.SaturatedOrbitDichotomy` (the
saturated bounded-orbit dichotomy and separating witness).

## Main definitions

* `PaperLib.ModelTheory.Definability.addRelAutOrbit`: the `Aut_L(M)`-orbit of `addRelPred L M`.
* `PaperLib.ModelTheory.Definability.Theory.ExplicitlyDefinesFiniteMultAddRel`: finite-multiplicity
  explicit definability of `addRelSymb L n` over a theory `T : (addRelLang L n).Theory`.

## Main results

* `PaperLib.ModelTheory.Definability.addRelAutOrbit_eq_singleton_iff`,
  `PaperLib.ModelTheory.Definability.encard_addRelAutOrbit_congr`,
  `PaperLib.ModelTheory.Definability.finite_addRelAutOrbit_iff_of_equiv`: singleton
  characterization and isomorphism invariance of `addRelAutOrbit` cardinality and finiteness.
* `PaperLib.ModelTheory.Definability.Theory.ExplicitlyDefinesFiniteMultAddRel.exists_all_universes`:
  first-order compactness transfer of finite-multiplicity definability across all universes.
* `PaperLib.ModelTheory.Definability.isLambdaSaturated_reduct_of_lHom`,
  `PaperLib.ModelTheory.Definability.isSpecial_isStronglyElementarilyHomogeneous_aleph0`,
  `PaperLib.ModelTheory.Definability.isSpecial_exists_realize_fin_type`,
  `PaperLib.ModelTheory.Definability.exists_svenonius_pair_type_finitelySatisfiable`: reduct
  saturation, strong elementary `ℵ₀`-homogeneity and finite-tuple type realization in special
  structures, and finite satisfiability of the Svenonius pair type.
* `PaperLib.ModelTheory.Definability.changMakkai_boundedOrbit_finiteDisjAlgebraic`,
  `PaperLib.ModelTheory.Definability.changMakkai_finiteMult_iff_uniformBoundedOrbit`,
  `PaperLib.ModelTheory.Definability.changMakkai_finiteMult_iff_forall_finiteOrbit`: the
  Chang–Makkai / Kueker–Reyes four-way equivalence and uniform/finite-orbit characterizations.

## References

* C. C. Chang, *Some new results in definability*, Bull. Amer. Math. Soc. **70** (1964),
  808–813.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §5.3.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, §§10.4–10.5,
  ISBN 978-0-521-30442-9, doi:10.1017/cbo9780511551574.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, §§8.6–8.7,
  ISBN 0521587131.
* D. W. Kueker, *Generalized interpolation and definability*, Ann. Math. Logic **1** (1970),
  423–468.
* M. Makkai, *On a generalization of a theorem of E. W. Beth*, Acta Math. Acad. Sci. Hungar.
  **15** (1964), 227–235.
* G. E. Reyes, *Local definability theory*, Ann. Math. Logic **1** (1970), 95–137.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, Ch. 4 & Ch. 6, doi:10.1017/cbo9781139015417.

## Tags

model theory, definability, Chang-Makkai theorem, special models, automorphism orbits
-/

public section

namespace PaperLib.ModelTheory.Definability

open Cardinal FirstOrder FirstOrder.Language

universe u v w z

section CoreDefinitions

variable {L : Language.{u, v}} {n : ℕ}

private lemma mem_addRelPred_iff {M : Type w} [(addRelLang L n).Structure M] {x : Fin n → M} :
    x ∈ addRelPred (n := n) L M ↔ Structure.RelMap (addRelSymb L n) x :=
  Iff.rfl

private def equivReduct {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂)
    {M : Type w} {N : Type z} [L₂.Structure M] [L₂.Structure N] (e : M ≃[L₂] N) :
    @Language.Equiv L₁ M N (φ.reduct M) (φ.reduct N) :=
  @Language.Equiv.mk L₁ M N (φ.reduct M) (φ.reduct N) e.toEquiv
    (fun {_} f x ↦ e.map_fun (φ.onFunction f) x)
    (fun {_} r x ↦ e.map_rel (φ.onRelation r) x)

/-- The `Aut_L(M)`-orbit of `addRelPred L M`, consisting of all pullbacks
`{ x | (σ ∘ x) ∈ addRelPred L M }` as `σ` ranges over `L`-automorphisms of the `L`-reduct of
`M`. -/
@[expose]
def addRelAutOrbit (L : Language.{u, v}) {n : ℕ} (M : Type w) [(addRelLang L n).Structure M] :
    Set (Set (Fin n → M)) :=
  let _ := (addRelLHom L n).reduct M
  { R : Set (Fin n → M) | ∃ σ : M ≃[L] M, R = { x : Fin n → M | (σ ∘ x) ∈ addRelPred L M } }

/-- Definitional unfolding of `addRelAutOrbit`. -/
theorem addRelAutOrbit_def (L : Language.{u, v}) {n : ℕ} (M : Type w)
    [(addRelLang L n).Structure M] :
    addRelAutOrbit (n := n) L M =
      let _ := (addRelLHom L n).reduct M
      { R : Set (Fin n → M) | ∃ σ : M ≃[L] M, R = { x : Fin n → M | (σ ∘ x) ∈ addRelPred L M } } :=
  rfl

/-- Membership characterization for `addRelAutOrbit`. -/
@[grind =]
theorem mem_addRelAutOrbit_iff (L : Language.{u, v}) {n : ℕ} {M : Type w}
    [(addRelLang L n).Structure M] {R : Set (Fin n → M)} :
    R ∈ addRelAutOrbit (n := n) L M ↔
      let _ := (addRelLHom L n).reduct M
      ∃ σ : M ≃[L] M, R = { x : Fin n → M | (σ ∘ x) ∈ addRelPred L M } :=
  Iff.rfl

/-- `addRelPred L M` always belongs to its own `Aut_L(M)`-orbit. -/
theorem addRelPred_mem_addRelAutOrbit (L : Language.{u, v}) {n : ℕ} (M : Type w)
    [(addRelLang L n).Structure M] : addRelPred (n := n) L M ∈ addRelAutOrbit (n := n) L M := by
  let _ := (addRelLHom L n).reduct M; exact ⟨Language.Equiv.refl L M, by ext x; rfl⟩

/-- The `Aut_L(M)`-orbit of `addRelPred L M` is always nonempty. -/
theorem addRelAutOrbit_nonempty (L : Language.{u, v}) {n : ℕ} (M : Type w)
    [(addRelLang L n).Structure M] : (addRelAutOrbit (n := n) L M).Nonempty :=
  ⟨addRelPred L M, addRelPred_mem_addRelAutOrbit L M⟩

/-- The `Aut_L(M)`-orbit of `addRelPred L M` is a singleton if and only if every `L`-automorphism
of `M` preserves `addRelPred L M`. -/
theorem addRelAutOrbit_eq_singleton_iff (L : Language.{u, v}) {n : ℕ} (M : Type w)
    [(addRelLang L n).Structure M] :
    addRelAutOrbit (n := n) L M = {addRelPred (n := n) L M} ↔
      let _ := (addRelLHom L n).reduct M
      ∀ (σ : M ≃[L] M) (x : Fin n → M), (σ ∘ x) ∈ addRelPred L M ↔ x ∈ addRelPred L M := by
  let _ := (addRelLHom L n).reduct M; constructor
  · intro heq; dsimp only; intro σ x
    have hmem : { y : Fin n → M | (σ ∘ y) ∈ addRelPred L M } ∈ addRelAutOrbit (n := n) L M :=
      ⟨σ, rfl⟩
    rw [heq, Set.mem_singleton_iff] at hmem; exact Set.ext_iff.mp hmem x
  · intro hpres; ext R; simp only [mem_addRelAutOrbit_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨σ, h⟩ ↦ h ▸ by ext x; exact hpres σ x,
      fun hR ↦ hR ▸ ⟨Language.Equiv.refl L M, by ext x; rfl⟩⟩

/-- An `(addRelLang L n)`-isomorphism induces a bijection between `Aut_L`-orbits, preserving
`Set.encard`. -/
theorem encard_addRelAutOrbit_congr {M : Type w} {N : Type z}
    [(addRelLang L n).Structure M] [(addRelLang L n).Structure N]
    (e : M ≃[addRelLang L n] N) :
    (addRelAutOrbit (n := n) L M).encard = (addRelAutOrbit (n := n) L N).encard := by
  let _ := (addRelLHom L n).reduct M; let _ := (addRelLHom L n).reduct N
  let eL : M ≃[L] N := equivReduct (addRelLHom L n) e
  have heL : ∀ x, eL x = e x := fun _ ↦ rfl
  have heL_s : ∀ y, eL.symm y = e.symm y := fun _ ↦ rfl
  let pull : Set (Fin n → M) → Set (Fin n → N) := fun R ↦ { y | (e.symm ∘ y) ∈ R }
  have hbij : Set.BijOn pull (addRelAutOrbit (n := n) L M) (addRelAutOrbit (n := n) L N) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro R ⟨σ, rfl⟩; refine ⟨(eL.comp σ).comp eL.symm, ?_⟩; ext y
      simpa [pull, mem_addRelPred_iff, heL, heL_s, Function.comp_def] using
        (e.map_rel (addRelSymb L n) (σ ∘ (e.symm ∘ y))).symm
    · intro R₁ _ R₂ _ heq; ext x
      have hcomp : e.symm ∘ (e ∘ x) = x := by ext i; exact e.symm_apply_apply (x i)
      simpa [pull, hcomp] using Set.ext_iff.mp heq (e ∘ x)
    · rintro S ⟨τ, rfl⟩
      refine ⟨{ x | ((eL.symm.comp τ).comp eL ∘ x) ∈ addRelPred L M },
        ⟨(eL.symm.comp τ).comp eL, rfl⟩, ?_⟩
      ext y; have hmap := e.map_rel (addRelSymb L n) (e.symm ∘ (τ ∘ y))
      have hcomp : e ∘ (e.symm ∘ (τ ∘ y)) = τ ∘ y := by ext i; exact e.apply_symm_apply (τ (y i))
      have hcomp2 : (eL.symm.comp τ).comp eL ∘ (e.symm ∘ y) = e.symm ∘ (τ ∘ y) := by
        ext i; simp [heL, heL_s]
      rw [hcomp] at hmap
      change ((eL.symm.comp τ).comp eL ∘ (e.symm ∘ y)) ∈ addRelPred L M ↔
        (τ ∘ y) ∈ addRelPred L N
      rw [mem_addRelPred_iff, mem_addRelPred_iff, hcomp2]; exact hmap.symm
  exact (hbij.image_eq ▸ hbij.injOn.encard_image).symm

/-- Finiteness of `addRelAutOrbit` is invariant under `(addRelLang L n)`-isomorphism. -/
theorem finite_addRelAutOrbit_iff_of_equiv {M : Type w} {N : Type z}
    [(addRelLang L n).Structure M] [(addRelLang L n).Structure N]
    (e : M ≃[addRelLang L n] N) :
    (addRelAutOrbit (n := n) L M).Finite ↔ (addRelAutOrbit (n := n) L N).Finite := by
  rw [← Set.encard_lt_top_iff, ← Set.encard_lt_top_iff, encard_addRelAutOrbit_congr e]

/-- A theory `T : (addRelLang L n).Theory` *explicitly defines `addRelSymb L n` with finite
multiplicity* when there exists a nonempty finite list of quadruples `(k, φ, ψ, B)` such that in
every nonempty model `M : Type (max u v)` of `T`, some `⟨k, φ, ψ, B⟩` in the list defines
`addRelPred L M` as `φ(·, a)` for some parameter tuple `a : Fin k → M` satisfying `ψ`, while the
family of all `φ`-fibers over tuples satisfying `ψ` has cardinality at most `B`. -/
@[expose]
def Theory.ExplicitlyDefinesFiniteMultAddRel (T : (addRelLang L n).Theory) : Prop :=
  ∃ Φ : List (Σ k : ℕ, L.Formula (Fin n ⊕ Fin k) × L.Formula (Fin k) × ℕ), Φ ≠ [] ∧
    ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
      M ⊨ T → ∃ e ∈ Φ,
        let _ := (addRelLHom L n).reduct M
        (∃ a : Fin e.1 → M, e.2.2.1.Realize a ∧
          ∀ x : Fin n → M, x ∈ addRelPred L M ↔ e.2.1.Realize (Sum.elim x a)) ∧
        Set.encard { R : Set (Fin n → M) | ∃ b : Fin e.1 → M, e.2.2.1.Realize b ∧
          R = { x : Fin n → M | e.2.1.Realize (Sum.elim x b) } } ≤ (e.2.2.2 : ℕ∞)

/-- Definitional unfolding of `Theory.ExplicitlyDefinesFiniteMultAddRel`. -/
theorem Theory.explicitlyDefinesFiniteMultAddRel_def (T : (addRelLang L n).Theory) :
    Theory.ExplicitlyDefinesFiniteMultAddRel T =
      (∃ Φ : List (Σ k : ℕ, L.Formula (Fin n ⊕ Fin k) × L.Formula (Fin k) × ℕ), Φ ≠ [] ∧
        ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
          M ⊨ T → ∃ e ∈ Φ,
            let _ := (addRelLHom L n).reduct M
            (∃ a : Fin e.1 → M, e.2.2.1.Realize a ∧
              ∀ x : Fin n → M, x ∈ addRelPred L M ↔ e.2.1.Realize (Sum.elim x a)) ∧
            Set.encard { R : Set (Fin n → M) | ∃ b : Fin e.1 → M, e.2.2.1.Realize b ∧
              R = { x : Fin n → M | e.2.1.Realize (Sum.elim x b) } } ≤ (e.2.2.2 : ℕ∞)) :=
  rfl

/-- Unfolding characterization for `Theory.ExplicitlyDefinesFiniteMultAddRel`. -/
@[grind =]
theorem Theory.explicitlyDefinesFiniteMultAddRel_iff (T : (addRelLang L n).Theory) :
    Theory.ExplicitlyDefinesFiniteMultAddRel T ↔
      ∃ Φ : List (Σ k : ℕ, L.Formula (Fin n ⊕ Fin k) × L.Formula (Fin k) × ℕ), Φ ≠ [] ∧
        ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
          M ⊨ T → ∃ e ∈ Φ,
            let _ := (addRelLHom L n).reduct M
            (∃ a : Fin e.1 → M, e.2.2.1.Realize a ∧
              ∀ x : Fin n → M, x ∈ addRelPred L M ↔ e.2.1.Realize (Sum.elim x a)) ∧
            Set.encard { R : Set (Fin n → M) | ∃ b : Fin e.1 → M, e.2.2.1.Realize b ∧
              R = { x : Fin n → M | e.2.1.Realize (Sum.elim x b) } } ≤ (e.2.2.2 : ℕ∞) :=
  Iff.rfl

/-- Finite-multiplicity explicit definability is monotone in the theory. -/
theorem Theory.ExplicitlyDefinesFiniteMultAddRel.mono {T₁ T₂ : (addRelLang L n).Theory}
    (hsub : T₁ ⊆ T₂) (h : Theory.ExplicitlyDefinesFiniteMultAddRel T₁) :
    Theory.ExplicitlyDefinesFiniteMultAddRel T₂ := by
  obtain ⟨Φ, hne, hΦ⟩ := h; exact ⟨Φ, hne, fun M _ _ hM₂ ↦ hΦ M (hM₂.mono hsub)⟩

end CoreDefinitions

section FirstOrderSentences

variable {L : Language.{u, v}} {n : ℕ}

private noncomputable def defWithParamFormula (L : Language.{u, v}) (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) : (addRelLang L n).Formula (Fin k) :=
  Formula.iAlls (Fin n) (((addRelSymb L n).formula (fun i ↦ Term.var (Sum.inr i))).iff
    (((addRelLHom L n).onFormula φ).relabel Sum.swap))

private lemma realize_defWithParamFormula_iff {k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k))
    (M : Type w) [(addRelLang L n).Structure M] (a : Fin k → M) :
    (defWithParamFormula L n k φ).Realize a ↔
      let _ := (addRelLHom L n).reduct M
      ∀ x : Fin n → M, x ∈ addRelPred L M ↔ φ.Realize (Sum.elim x a) := by
  let _ := (addRelLHom L n).reduct M
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  rw [defWithParamFormula, Formula.realize_iAlls]; refine forall_congr' fun x ↦ ?_
  rw [Formula.realize_iff, Formula.realize_rel, Formula.realize_relabel,
    LHom.realize_onFormula (addRelLHom L n) φ]
  have hswap : Sum.elim a x ∘ Sum.swap = Sum.elim x a := by ext (i | j) <;> rfl
  rw [hswap]; rfl

private noncomputable def defWithParamSentence (L : Language.{u, v}) (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) : (addRelLang L n).Sentence :=
  Formula.iExs (Fin k)
    ((((addRelLHom L n).onFormula ψ) ⊓ defWithParamFormula L n k φ).relabel Sum.inr)

private lemma realize_defWithParamSentence_iff {k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k))
    (ψ : L.Formula (Fin k)) (M : Type w) [(addRelLang L n).Structure M] :
    M ⊨ defWithParamSentence L n k φ ψ ↔
      let _ := (addRelLHom L n).reduct M
      ∃ a : Fin k → M, ψ.Realize a ∧
        ∀ x : Fin n → M, x ∈ addRelPred L M ↔ φ.Realize (Sum.elim x a) := by
  let _ := (addRelLHom L n).reduct M
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  change (Formula.iExs (Fin k) _).Realize default ↔ _
  rw [Formula.realize_iExs]; refine exists_congr fun a ↦ ?_
  rw [Formula.realize_relabel]
  have hcomp : Sum.elim (default : Empty → M) a ∘ Sum.inr = a := rfl
  rw [hcomp, Formula.realize_inf, LHom.realize_onFormula (addRelLHom L n) ψ,
    realize_defWithParamFormula_iff]

private noncomputable def fiberDiffFormula {α : Type*} (L : Language.{u, v}) (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) (g₁ g₂ : Fin k → α) : L.Formula α :=
  Formula.iExs (Fin n)
    (∼((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ g₁))).iff
      (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ g₂)))))

private lemma realize_fiberDiffFormula_iff {α : Type*} {k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k))
    (g₁ g₂ : Fin k → α) (M : Type w) [L.Structure M] (v : α → M) :
    (fiberDiffFormula L n k φ g₁ g₂).Realize v ↔
      ∃ x : Fin n → M,
        ¬ (φ.Realize (Sum.elim x (v ∘ g₁)) ↔ φ.Realize (Sum.elim x (v ∘ g₂))) := by
  rw [fiberDiffFormula, Formula.realize_iExs]; refine exists_congr fun x ↦ ?_
  rw [Formula.realize_not, Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel]
  have h1 : Sum.elim v x ∘ Sum.elim Sum.inr (Sum.inl ∘ g₁) = Sum.elim x (v ∘ g₁) := by
    ext (i | j) <;> rfl
  have h2 : Sum.elim v x ∘ Sum.elim Sum.inr (Sum.inl ∘ g₂) = Sum.elim x (v ∘ g₂) := by
    ext (i | j) <;> rfl
  rw [h1, h2]

private noncomputable def fiberCardLeSentence (L : Language.{u, v}) (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (B : ℕ) : L.Sentence :=
  let condPsi : L.Formula (Fin (B + 1) × Fin k) :=
    Formula.iInf fun j : Fin (B + 1) ↦ ψ.relabel (fun i : Fin k ↦ (j, i))
  let condDiff : L.Formula (Fin (B + 1) × Fin k) :=
    Formula.iInf fun p : {p : Fin (B + 1) × Fin (B + 1) // p.1 ≠ p.2} ↦
      fiberDiffFormula L n k φ (fun i ↦ (p.1.1, i)) (fun i ↦ (p.1.2, i))
  ∼(Formula.iExs (Fin (B + 1) × Fin k) ((condPsi ⊓ condDiff).relabel Sum.inr))

private lemma encard_le_nat_iff_not_exists_inj {α : Type*} (S : Set α) (B : ℕ) :
    S.encard ≤ (B : ℕ∞) ↔ ¬ ∃ f : Fin (B + 1) → α, (∀ j, f j ∈ S) ∧ Function.Injective f := by
  classical
  constructor
  · rintro hle ⟨f, hmem, hinj⟩
    have hsub : Set.range f ⊆ S := by rintro _ ⟨j, rfl⟩; exact hmem j
    have hcard : (Set.range f).encard = ((B + 1 : ℕ) : ℕ∞) := by
      rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Nat.not_succ_le_self B (Nat.cast_le.mp (hcard ▸ (Set.encard_le_encard hsub).trans hle))
  · intro hno; by_contra hlt; push Not at hlt
    obtain ⟨t, ht_sub, ht_encard⟩ := Set.exists_subset_encard_eq
      (show ((B + 1 : ℕ) : ℕ∞) ≤ S.encard by
        simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt)
    have ht_fin : t.Finite := Set.encard_lt_top_iff.mp (ht_encard.trans_lt (ENat.natCast_lt_top _))
    have ht_card : ht_fin.toFinset.card = B + 1 :=
      Nat.cast_injective (ht_fin.encard_eq_coe_toFinset_card.symm.trans ht_encard)
    let _ : Fintype t := ht_fin.fintype
    let e : Fin (B + 1) ≃ t :=
      (Fintype.equivFinOfCardEq (by simpa [Set.Finite.card_toFinset] using ht_card)).symm
    exact hno ⟨fun j ↦ (e j).1, fun j ↦ ht_sub (e j).2, Subtype.val_injective.comp e.injective⟩

private lemma realize_fiberCardLeSentence_iff {k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k))
    (ψ : L.Formula (Fin k)) (B : ℕ) (M : Type w) [L.Structure M] :
    M ⊨ fiberCardLeSentence L n k φ ψ B ↔
      Set.encard { R : Set (Fin n → M) | ∃ b : Fin k → M, ψ.Realize b ∧
        R = { x : Fin n → M | φ.Realize (Sum.elim x b) } } ≤ (B : ℕ∞) := by
  rw [encard_le_nat_iff_not_exists_inj]
  change ¬ (Formula.iExs (Fin (B + 1) × Fin k) _).Realize default ↔ _
  rw [Formula.realize_iExs]; refine not_congr ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩; rw [Formula.realize_relabel] at hv
    have hcomp : Sum.elim (default : Empty → M) v ∘ Sum.inr = v := rfl
    rw [hcomp, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf] at hv
    refine ⟨fun j ↦ { x : Fin n → M | φ.Realize (Sum.elim x (fun i ↦ v (j, i))) }, ?_, ?_⟩
    · intro j; exact ⟨fun i ↦ v (j, i), Formula.realize_relabel.mp (hv.1 j), rfl⟩
    · intro j₁ j₂ heq; by_contra hne
      obtain ⟨x, hx⟩ := (realize_fiberDiffFormula_iff φ _ _ M v).mp (hv.2 ⟨(j₁, j₂), hne⟩)
      exact hx (Set.ext_iff.mp heq x)
  · rintro ⟨f, hmem, hinj⟩; choose b hb_real hb_eq using hmem
    refine ⟨fun p ↦ b p.1 p.2, ?_⟩; rw [Formula.realize_relabel]
    have hcomp : Sum.elim (default : Empty → M) (fun p : Fin (B + 1) × Fin k ↦ b p.1 p.2) ∘
        Sum.inr = fun p ↦ b p.1 p.2 := rfl
    rw [hcomp, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf]
    refine ⟨fun j ↦ Formula.realize_relabel.mpr (hb_real j), fun ⟨⟨j₁, j₂⟩, hne⟩ ↦ ?_⟩
    rw [realize_fiberDiffFormula_iff]; by_contra hall; push Not at hall
    exact hne (hinj (by rw [hb_eq j₁, hb_eq j₂]; ext x; exact hall x))

private noncomputable def finiteMultDefSentence (L : Language.{u, v}) (n k : ℕ)
    (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (B : ℕ) : (addRelLang L n).Sentence :=
  defWithParamSentence L n k φ ψ ⊓ (addRelLHom L n).onSentence (fiberCardLeSentence L n k φ ψ B)

private lemma realize_finiteMultDefSentence_iff {k : ℕ} (φ : L.Formula (Fin n ⊕ Fin k))
    (ψ : L.Formula (Fin k)) (B : ℕ) (M : Type w) [(addRelLang L n).Structure M] :
    M ⊨ finiteMultDefSentence L n k φ ψ B ↔
      let _ := (addRelLHom L n).reduct M
      (∃ a : Fin k → M, ψ.Realize a ∧
        ∀ x : Fin n → M, x ∈ addRelPred L M ↔ φ.Realize (Sum.elim x a)) ∧
      Set.encard { R : Set (Fin n → M) | ∃ b : Fin k → M, ψ.Realize b ∧
        R = { x : Fin n → M | φ.Realize (Sum.elim x b) } } ≤ (B : ℕ∞) := by
  let _ := (addRelLHom L n).reduct M
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  rw [finiteMultDefSentence, Sentence.realize_inf, realize_defWithParamSentence_iff,
    (addRelLHom L n).realize_onSentence M, realize_fiberCardLeSentence_iff]

/-- Finite-multiplicity explicit definability transfers across all universes via
`Theory.ModelsBoundedFormula`. -/
theorem Theory.ExplicitlyDefinesFiniteMultAddRel.exists_all_universes
    {T : (addRelLang L n).Theory} (h : Theory.ExplicitlyDefinesFiniteMultAddRel T) :
    ∃ Φ : List (Σ k : ℕ, L.Formula (Fin n ⊕ Fin k) × L.Formula (Fin k) × ℕ), Φ ≠ [] ∧
      ∀ (M : Type w) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → ∃ e ∈ Φ,
          let _ := (addRelLHom L n).reduct M
          (∃ a : Fin e.1 → M, e.2.2.1.Realize a ∧
            ∀ x : Fin n → M, x ∈ addRelPred L M ↔ e.2.1.Realize (Sum.elim x a)) ∧
          Set.encard { R : Set (Fin n → M) | ∃ b : Fin e.1 → M, e.2.2.1.Realize b ∧
            R = { x : Fin n → M | e.2.1.Realize (Sum.elim x b) } } ≤ (e.2.2.2 : ℕ∞) := by
  obtain ⟨Φ, hne, hΦ⟩ := h; refine ⟨Φ, hne, fun M _ _ hM ↦ ?_⟩
  let σ : (addRelLang L n).Sentence := Formula.iSup fun i : Fin Φ.length ↦
    finiteMultDefSentence L n Φ[i].1 Φ[i].2.1 Φ[i].2.2.1 Φ[i].2.2.2
  have hent : T ⊨ᵇ σ := (Theory.models_sentence_iff).mpr fun N ↦ by
    obtain ⟨e, he, hN⟩ := hΦ N.Carrier N.is_model
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact (Formula.realize_iSup).mpr ⟨⟨i, hi⟩,
      (realize_finiteMultDefSentence_iff _ _ _ N.Carrier).mpr hN⟩
  obtain ⟨i, hMτ⟩ := (Formula.realize_iSup).mp (hent.realize_sentence M)
  exact ⟨Φ[i.1], List.getElem_mem i.2, (realize_finiteMultDefSentence_iff _ _ _ M).mp hMτ⟩

end FirstOrderSentences

section SpecialHomogeneityAndTypes

variable {L : Language.{u, v}}

private lemma toStructure_ofLHom_eq_reduct {L₁ : Language.{u, v}} {L₂ : Language.{u, v}}
    (φ : L₁ →ᴸ L₂) (M : Type w) [L₂.Structure M] :
    (FirstOrderReduct.ofLHom φ).toStructure M (FirstOrderReduct.isFunctional_ofLHom φ M) =
      φ.reduct M := by
  ext m f xs
  · exact (FirstOrderReduct.toStructure_funMap_eq_iff _ _ f xs _).mpr (by
      rw [FirstOrderReduct.ofLHom_funFormula]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func,
        Term.realize_var, Sum.elim_inl, Fin.snoc_castSucc, Fin.snoc_last]
      rfl)
  · rw [FirstOrderReduct.toStructure_relMap, FirstOrderReduct.ofLHom_relFormula]
    simp only [Formula.Realize, Relations.boundedFormula]
    rfl

private lemma isSpecial_reduct_of_lHom {L₁ : Language.{u, v}} {L₂ : Language.{u, v}}
    (φ : L₁ →ᴸ L₂) {M : Type w} [L₂.Structure M] (hspec : L₂.IsSpecial M) :
    @IsSpecial L₁ M (φ.reduct M) := by
  have h := hspec.reduct (FirstOrderReduct.ofLHom φ) (FirstOrderReduct.isFunctional_ofLHom φ M)
  rwa [toStructure_ofLHom_eq_reduct] at h

/-- Any `L₁`-reduct along a language homomorphism `φ : L₁ →ᴸ L₂` of a `κ`-saturated
`L₂`-structure is `κ`-saturated. -/
theorem isLambdaSaturated_reduct_of_lHom {L₁ : Language.{u, v}} {L₂ : Language.{u, v}}
    (φ : L₁ →ᴸ L₂) {M : Type w} [L₂.Structure M] {κ : Cardinal.{w}}
    (hsat : L₂.IsLambdaSaturated M κ) :
    @IsLambdaSaturated L₁ M (φ.reduct M) κ := by
  have h := hsat.reduct (FirstOrderReduct.ofLHom φ) (FirstOrderReduct.isFunctional_ofLHom φ M)
  rwa [toStructure_ofLHom_eq_reduct] at h

private lemma equiv_withConstants_of_isSpecial {M : Type w} [L.Structure M] {k : ℕ}
    (hspec : L.IsSpecial M) (a' b' : Fin k → M)
    (himp : ∀ σ : L[[Fin k]].Sentence,
      @Sentence.Realize L[[Fin k]] M
        (@withConstantsStructure L M _ (Fin k) (constantsOn.structure a')) σ →
      @Sentence.Realize L[[Fin k]] M
        (@withConstantsStructure L M _ (Fin k) (constantsOn.structure b')) σ) :
    Nonempty (@Language.Equiv L[[Fin k]] M M
      (@withConstantsStructure L M _ (Fin k) (constantsOn.structure a'))
      (@withConstantsStructure L M _ (Fin k) (constantsOn.structure b'))) :=
  @IsSpecial.nonempty_equiv_of_sentence_imp L[[Fin k]] M M
    (@withConstantsStructure L M _ (Fin k) (constantsOn.structure a'))
    (@withConstantsStructure L M _ (Fin k) (constantsOn.structure b'))
    (hspec.withConstants a') (hspec.withConstants b') rfl himp

/-- Every special `L`-structure `M` is strongly elementarily `ℵ₀`-homogeneous: any two finite
tuples in `M` with the same `L`-type are conjugate by an `L`-automorphism of `M`. -/
theorem isSpecial_isStronglyElementarilyHomogeneous_aleph0 {M : Type w} [L.Structure M]
    (hspec : L.IsSpecial M) : L.IsStronglyElementarilyHomogeneous M ℵ₀ := by
  rw [isStronglyElementarilyHomogeneous_iff]; intro I hI a b hab
  have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let a' : Fin k → M := a ∘ e.symm; let b' : Fin k → M := b ∘ e.symm
  have himp : ∀ σ : L[[Fin k]].Sentence,
      @Sentence.Realize L[[Fin k]] M
        (@withConstantsStructure L M _ (Fin k) (constantsOn.structure a')) σ →
      @Sentence.Realize L[[Fin k]] M
        (@withConstantsStructure L M _ (Fin k) (constantsOn.structure b')) σ := fun σ hσ ↦ by
    rw [← @Formula.realize_equivSentence_symm L M _ (Fin k) σ a'] at hσ
    rw [← @Formula.realize_equivSentence_symm L M _ (Fin k) σ b']
    have hre := hab ((Formula.equivSentence.symm σ).relabel e.symm)
    rw [Formula.realize_relabel, Formula.realize_relabel] at hre; exact hre.mp hσ
  obtain ⟨τ⟩ := equiv_withConstants_of_isSpecial hspec a' b' himp
  let strA := @withConstantsStructure L M _ (Fin k) (constantsOn.structure a')
  let strB := @withConstantsStructure L M _ (Fin k) (constantsOn.structure b')
  refine ⟨@equivReduct L L[[Fin k]] (L.lhomWithConstants (Fin k)) M M strA strB τ, ?_⟩
  funext i; change τ (a i) = b i
  have hcon := @Language.Equiv.map_fun L[[Fin k]] M M strA strB τ 0 (Sum.inr (e i)) Fin.elim0
  rw [Subsingleton.elim (τ ∘ Fin.elim0) Fin.elim0] at hcon
  change τ (a' (e i)) = b' (e i) at hcon
  simpa [a', b'] using hcon

/-- In any uncountable special `L`-structure `M` (`ℵ₀ < #M`), every finitely satisfiable partial
`m`-type over a finite parameter tuple `c : Fin r → M` is realized in `M`. -/
theorem isSpecial_exists_realize_fin_type {M : Type w} [L.Structure M]
    (hspec : L.IsSpecial M) (hcard : ℵ₀ < #M) {r m : ℕ} (c : Fin r → M)
    (p : Set (L.Formula (Fin r ⊕ Fin m))) (hp : L.IsFinitelySatisfiableOver c p) :
    ∃ x : Fin m → M, ∀ φ ∈ p, φ.Realize (Sum.elim c x) := by
  classical
  -- Step 1: Capture the finite tuple `c` inside a `lam₀⁺`-saturated stage `S` of the chain.
  obtain ⟨_, B, hmono, hunion, hsat⟩ := hspec
  let lamI : Fin r → { lam : Cardinal.{w} // lam < #M } := fun i ↦ Classical.choose (hunion (c i))
  let lam₀ : Cardinal.{w} := max ℵ₀ (Finset.univ.sup fun i : Fin r ↦ (lamI i).1)
  have hlam₀_lt : lam₀ < #M := max_lt hcard
    ((Finset.sup_lt_iff (Cardinal.aleph0_pos.trans hcard)).mpr fun i _ ↦ (lamI i).2)
  let lamS : { lam : Cardinal.{w} // lam < #M } := ⟨lam₀, hlam₀_lt⟩
  let S : L.ElementarySubstructure M := B lamS
  have hc_mem : ∀ i : Fin r, c i ∈ S := fun i ↦
    hmono (lamI i) lamS (le_trans (Finset.le_sup (f := fun j : Fin r ↦ (lamI j).1)
      (Finset.mem_univ i)) (le_max_right _ _)) (Classical.choose_spec (hunion (c i)))
  -- Step 2: Pull `p` back to a finitely satisfiable type over `cS : ULift.{w} (Fin r) → S`.
  let cS : ULift.{w} (Fin r) → S := fun i ↦ ⟨c i.down, hc_mem i.down⟩
  have hI_lt : #(ULift.{w} (Fin r)) < Order.succ lam₀ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
    exact (Cardinal.natCast_lt_aleph0.trans_le (le_max_left _ _)).trans (Order.lt_succ lam₀)
  let relab : L.Formula (Fin r ⊕ Fin m) → L.Formula (ULift.{w} (Fin r) ⊕ Fin m) :=
    Formula.relabel (Sum.map _root_.Equiv.ulift.symm id)
  have hp' : L.IsFinitelySatisfiableOver cS (relab '' p) := by
    rw [isFinitelySatisfiableOver_iff]; intro s hs
    have hpre : ∀ ψ : s, ∃ φ ∈ p, relab φ = ψ.1 := fun ψ ↦ hs ψ.2
    let s₀ : Finset (L.Formula (Fin r ⊕ Fin m)) := s.attach.image fun ψ ↦ Classical.choose (hpre ψ)
    obtain ⟨xM, hxM⟩ := hp s₀ fun φ hφ ↦ by
      rcases Finset.mem_image.mp hφ with ⟨ψ, -, rfl⟩; exact (Classical.choose_spec (hpre ψ)).1
    let χ : L.Formula (Fin r) := Formula.iExs (Fin m) (formulaListInf s₀.toList)
    have hχM : χ.Realize (S.subtype ∘ fun i : Fin r ↦ ⟨c i, hc_mem i⟩) :=
      Formula.realize_iExs.mpr ⟨xM, (realize_formulaListInf s₀.toList _).mpr
        fun φ hφ ↦ hxM φ (Finset.mem_toList.mp hφ)⟩
    obtain ⟨xS, hxS⟩ := Formula.realize_iExs.mp ((S.subtype.map_formula χ _).mp hχM)
    rw [realize_formulaListInf] at hxS; refine ⟨xS, fun ψ hψ ↦ ?_⟩
    have hreal := hxS _ (Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩))
    have heq : relab (Classical.choose (hpre ⟨ψ, hψ⟩)) = ψ :=
      (Classical.choose_spec (hpre ⟨ψ, hψ⟩)).2
    rw [← heq, Formula.realize_relabel]
    have hcomp : Sum.elim cS xS ∘ Sum.map _root_.Equiv.ulift.symm id =
        Sum.elim (fun i : Fin r ↦ ⟨c i, hc_mem i⟩) xS := by ext (i | j) <;> rfl
    rwa [hcomp]
  -- Step 3: Realize `relab '' p` in `S` by `lam₀⁺`-saturation and push forward along `S ≼ M`.
  obtain ⟨xS, hxS⟩ := (hsat lamS).exists_realize_fin_type
    ((le_max_left _ _).trans (Order.le_succ lam₀)) hI_lt cS (relab '' p) hp'
  refine ⟨S.subtype ∘ xS, fun φ hφ ↦ ?_⟩
  have hreal := hxS (relab φ) ⟨φ, hφ, rfl⟩; rw [Formula.realize_relabel] at hreal
  have hcomp : S.subtype ∘ (Sum.elim cS xS ∘ Sum.map _root_.Equiv.ulift.symm id) =
      Sum.elim c (S.subtype ∘ xS) := by ext (i | j) <;> rfl
  exact (hcomp ▸ S.subtype.map_formula φ _).mpr hreal

end SpecialHomogeneityAndTypes

section ChangMakkaiTheorem

variable {L : Language.{u, v}} {n : ℕ}

private def toAddRelWC (L : Language.{u, v}) (n : ℕ) (I : Type z) :
    (addRelLang L n)[[I]] →ᴸ addRelLang (L[[I]]) n where
  onFunction := fun {_} f ↦ f
  onRelation := fun {_} r ↦ match r with
    | Sum.inl (Sum.inl r₀) => Sum.inl (Sum.inl r₀)
    | Sum.inl (Sum.inr p) => Sum.inr p
    | Sum.inr e => Empty.elim e

private lemma toAddRelWC_isExpansionOn {M : Type w} [instM : (addRelLang L n).Structure M]
    {I : Type z} (c : I → M) :
    @LHom.IsExpansionOn ((addRelLang L n)[[I]]) (addRelLang (L[[I]]) n) (toAddRelWC L n I) M
      (@withConstantsStructure (addRelLang L n) M instM I (constantsOn.structure c))
      (@addRelStructure (L[[I]]) M
        (@withConstantsStructure L M ((addRelLHom L n).reduct M) I (constantsOn.structure c))
        n (addRelPred L M)) :=
  @LHom.IsExpansionOn.mk ((addRelLang L n)[[I]]) (addRelLang (L[[I]]) n) (toAddRelWC L n I) M
    (@withConstantsStructure (addRelLang L n) M instM I (constantsOn.structure c))
    (@addRelStructure (L[[I]]) M
      (@withConstantsStructure L M ((addRelLHom L n).reduct M) I (constantsOn.structure c))
      n (addRelPred L M))
    (fun {_} f _ ↦ by rcases f with g | a <;> rfl)
    (fun {_} r x ↦ by
      rcases r with (r₀ | ⟨⟨_, hmn⟩⟩) | e
      · rfl
      · revert x; cases hmn; exact fun _ ↦ rfl
      · exact Empty.elim e)

private lemma elementaryEmbedding_reduct_realize_formula {M : Type w} {N : Type z}
    [(addRelLang L n).Structure M] [(addRelLang L n).Structure N]
    (emb : M ↪ₑ[addRelLang L n] N) {α : Type*} (θ : L.Formula α) (u : α → M) :
    let _ := (addRelLHom L n).reduct M
    let _ := (addRelLHom L n).reduct N
    θ.Realize (emb ∘ u) ↔ θ.Realize u := by
  dsimp only
  let _ := (addRelLHom L n).reduct M
  let _ := (addRelLHom L n).reduct N
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  have _ : (addRelLHom L n).IsExpansionOn N := addRelLHom_reduct_isExpansionOn N
  rw [← LHom.realize_onFormula (addRelLHom L n) θ (M := N),
    ← LHom.realize_onFormula (addRelLHom L n) θ (M := M)]
  exact emb.map_formula _ u

private lemma finite_model_realizes_finiteMultDefSentence {M : Type w} [Finite M]
    [(addRelLang L n).Structure M] :
    ∃ (k : ℕ) (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (B : ℕ),
      M ⊨ finiteMultDefSentence L n k φ ψ B := by
  classical
  let _ : Fintype M := Fintype.ofFinite M; let _ := (addRelLHom L n).reduct M
  let r : ℕ := Fintype.card M; let e : Fin r ≃ M := (Fintype.equivFin M).symm
  let S : Finset (Fin n → Fin r) :=
    Finset.univ.filter fun f : Fin n → Fin r ↦ (e ∘ f) ∈ addRelPred L M
  let φ : L.Formula (Fin n ⊕ Fin r) :=
    Formula.iSup fun f : S ↦
      Formula.iInf fun j : Fin n ↦ (Term.var (Sum.inl j)).equal (Term.var (Sum.inr (f.1 j)))
  refine ⟨r, φ, ⊤, Fintype.card (Set (Fin n → M)),
    (realize_finiteMultDefSentence_iff φ ⊤ _ M).mpr ⟨⟨e, by simp, fun x ↦ ?_⟩, ?_⟩⟩
  · simp only [φ, Formula.realize_iSup, Formula.realize_iInf, Formula.realize_equal,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro hx
      refine ⟨⟨e.symm ∘ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, fun j ↦ ?_⟩
      · have hcomp : e ∘ (e.symm ∘ x) = x := by ext j; exact e.apply_symm_apply (x j)
        rwa [hcomp]
      · exact (e.apply_symm_apply (x j)).symm
    · rintro ⟨⟨f, hf⟩, hfx⟩
      have heq : x = e ∘ f := funext hfx
      rw [heq]; exact (Finset.mem_filter.mp hf).2
  · exact (Set.encard_le_encard (Set.subset_univ _)).trans
      (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card])

private noncomputable def embedLFormula (L : Language.{u, v}) (n : ℕ) {I : Type*}
    {α : Type*} (f : α → I) (θ : L.Formula α) : (addRelLang L n)[[I]].Sentence :=
  Formula.equivSentence (((addRelLHom L n).onFormula θ).relabel f)

private lemma realize_embedLFormula {I : Type*} {M : Type w}
    [instM : (addRelLang L n).Structure M] (val : I → M) {α : Type*} (f : α → I)
    (θ : L.Formula α) :
    @Sentence.Realize ((addRelLang L n)[[I]]) M
      (@withConstantsStructure (addRelLang L n) M instM I (constantsOn.structure val))
      (embedLFormula L n f θ) ↔
        @Formula.Realize L M ((addRelLHom L n).reduct M) α θ (val ∘ f) := by
  let L' := addRelLang L n; let _ := instM; let _ := (addRelLHom L n).reduct M
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_reduct_isExpansionOn M
  have hExpI : @LHom.IsExpansionOn L' (L'[[I]]) (L'.lhomWithConstants I) M instM
      (@withConstantsStructure L' M instM I (constantsOn.structure val)) :=
    @LHom.sumInl_isExpansionOn L' (constantsOn I) M instM (constantsOn.structure val)
  rw [embedLFormula, @Formula.realize_equivSentence L' M instM I
      (@withConstantsStructure L' M instM I (constantsOn.structure val)) hExpI,
    Formula.realize_relabel, LHom.realize_onFormula (addRelLHom L n) θ]
  rfl

private lemma changMakkai_definable_compactness_satisfiable
    {M₀ : Type (max u v)} [Nonempty M₀] [(addRelLang L n).Structure M₀]
    (hM₀_neg : ∀ (k : ℕ) (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (B : ℕ),
      ¬ M₀ ⊨ finiteMultDefSentence L n k φ ψ B)
    {k : ℕ} (a : Fin k → M₀) (φ : L.Formula (Fin n ⊕ Fin k))
    (hdef : let _ := (addRelLHom L n).reduct M₀
      ∀ x : Fin n → M₀, x ∈ addRelPred L M₀ ↔ φ.Realize (Sum.elim x a)) :
    let L' := addRelLang L n
    let strL₀ : L.Structure M₀ := (addRelLHom L n).reduct M₀
    let I : Type := Fin k ⊕ (ℕ × Fin k)
    let tp_a : Set (L.Formula (Fin k)) := { ψ | @Formula.Realize L M₀ strL₀ (Fin k) ψ a }
    let sentDef : (L'[[I]]).Sentence :=
      Formula.equivSentence ((defWithParamFormula L n k φ).relabel Sum.inl)
    let sentTpInl (ψ : L.Formula (Fin k)) : (L'[[I]]).Sentence :=
      embedLFormula L n Sum.inl ψ
    let sentTpInr (m : ℕ) (ψ : L.Formula (Fin k)) : (L'[[I]]).Sentence :=
      embedLFormula L n (fun i ↦ Sum.inr (m, i)) ψ
    let ψDiffRaw : L.Formula (Fin k ⊕ Fin k) := fiberDiffFormula L n k φ Sum.inl Sum.inr
    let sentDiff (m₁ m₂ : ℕ) : (L'[[I]]).Sentence :=
      embedLFormula L n (Sum.elim (fun i ↦ Sum.inr (m₁, i)) (fun i ↦ Sum.inr (m₂, i))) ψDiffRaw
    ( (L'.lhomWithConstants I).onTheory (L'.completeTheory M₀) ∪ {sentDef} ∪ (sentTpInl '' tp_a) ∪
      { σ | ∃ (m : ℕ) (ψ : L.Formula (Fin k)), ψ ∈ tp_a ∧ σ = sentTpInr m ψ } ∪
      { σ | ∃ (m₁ m₂ : ℕ), m₁ ≠ m₂ ∧ σ = sentDiff m₁ m₂ } ).IsSatisfiable := by
  classical
  let L' := addRelLang L n; let strL₀ : L.Structure M₀ := (addRelLHom L n).reduct M₀
  let I : Type := Fin k ⊕ (ℕ × Fin k); let LC := L'[[I]]
  let tp_a : Set (L.Formula (Fin k)) := { ψ | @Formula.Realize L M₀ strL₀ (Fin k) ψ a }
  let sentDef : LC.Sentence := Formula.equivSentence ((defWithParamFormula L n k φ).relabel Sum.inl)
  let sentTpInl (ψ : L.Formula (Fin k)) : LC.Sentence := embedLFormula L n Sum.inl ψ
  let sentTpInr (m : ℕ) (ψ : L.Formula (Fin k)) : LC.Sentence :=
    embedLFormula L n (fun i ↦ Sum.inr (m, i)) ψ
  let ψDiffRaw : L.Formula (Fin k ⊕ Fin k) := fiberDiffFormula L n k φ Sum.inl Sum.inr
  let sentDiff (m₁ m₂ : ℕ) : LC.Sentence :=
    embedLFormula L n (Sum.elim (fun i ↦ Sum.inr (m₁, i)) (fun i ↦ Sum.inr (m₂, i))) ψDiffRaw
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Δ hΔ
  let Ptp (σ : LC.Sentence) : Prop :=
    ∃ (m : ℕ) (ψ : L.Formula (Fin k)), ψ ∈ tp_a ∧ σ = sentTpInr m ψ
  let Pdiff (σ : LC.Sentence) : Prop := ∃ (m₁ m₂ : ℕ), m₁ ≠ m₂ ∧ σ = sentDiff m₁ m₂
  let Δtp := Δ.filter Ptp; let Δdiff := Δ.filter Pdiff
  let ψList : List (L.Formula (Fin k)) := Δtp.toList.map fun σ ↦
    if h : Ptp σ then Classical.choose (Classical.choose_spec h) else ⊤
  let ψConj : L.Formula (Fin k) := formulaListInf ψList
  have hψConj : @Formula.Realize L M₀ strL₀ (Fin k) ψConj a := by
    let _ := strL₀; rw [realize_formulaListInf]; intro ψ hψ
    obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hψ
    split_ifs with h
    · exact (Classical.choose_spec (Classical.choose_spec h)).1
    · simp
  let B : ℕ := max
    (Δtp.sup fun σ ↦ if h : Ptp σ then Classical.choose h else 0)
    (Δdiff.sup fun σ ↦ if h : Pdiff σ then
      max (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0)
  have h_not_card : ¬ Set.encard { R : Set (Fin n → M₀) |
      ∃ b : Fin k → M₀, @Formula.Realize L M₀ strL₀ (Fin k) ψConj b ∧
        R = { x : Fin n → M₀ | @Formula.Realize L M₀ strL₀ _ φ (Sum.elim x b) } } ≤ (B : ℕ∞) :=
    fun hle ↦ hM₀_neg k φ ψConj B
      ((realize_finiteMultDefSentence_iff φ ψConj B M₀).mpr ⟨⟨a, hψConj, hdef⟩, hle⟩)
  rw [encard_le_nat_iff_not_exists_inj, not_not] at h_not_card
  obtain ⟨f, hf_mem, hf_inj⟩ := h_not_card; choose bs hbs_real hbs_eq using hf_mem
  let valI : I → M₀
    | Sum.inl i => a i
    | Sum.inr (m, i) => if h : m < B + 1 then bs ⟨m, h⟩ i else a i
  let strC : LC.Structure M₀ := @withConstantsStructure L' M₀ _ I (constantsOn.structure valI)
  have hExpI : @LHom.IsExpansionOn L' LC (L'.lhomWithConstants I) M₀ _ strC :=
    @LHom.sumInl_isExpansionOn L' (constantsOn I) M₀ _ (constantsOn.structure valI)
  refine @Theory.Model.isSatisfiable LC (Δ : LC.Theory) M₀ _ strC
    ((Theory.model_iff _).mpr fun σ hσ ↦ ?_)
  rcases hΔ hσ with (((⟨τ, hτ, rfl⟩ | h2) | ⟨ψ, hψ, rfl⟩) | ⟨m, ψ, hψ, rfl⟩) |
      ⟨m₁, m₂, hne, rfl⟩
  · exact (@LHom.realize_onSentence L' LC M₀ _ strC (L'.lhomWithConstants I) hExpI τ).mpr hτ
  · rcases Set.mem_singleton_iff.mp h2 with rfl
    rw [@Formula.realize_equivSentence L' M₀ _ I strC hExpI, Formula.realize_relabel]
    exact (realize_defWithParamFormula_iff φ M₀ a).mpr hdef
  · exact (realize_embedLFormula valI Sum.inl ψ).mpr hψ
  · have hex : Ptp (sentTpInr m ψ) := ⟨m, ψ, hψ, rfl⟩
    let m' := Classical.choose hex; let ψ' := Classical.choose (Classical.choose_spec hex)
    have hm' : m' < B + 1 := Nat.lt_succ_of_le (le_trans (by
      have hle := Finset.le_sup (f := fun σ ↦ if h : Ptp σ then Classical.choose h else 0)
        (Finset.mem_filter.mpr ⟨hσ, hex⟩)
      change (if h : Ptp (sentTpInr m ψ) then Classical.choose h else 0) ≤ _ at hle
      rw [dite_eq_left hex] at hle; exact hle) (le_max_left _ _))
    have hψ'_mem : ψ' ∈ ψList := List.mem_map.mpr ⟨sentTpInr m ψ,
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hσ, hex⟩), by simp [ψ', hex]⟩
    change M₀ ⊨ sentTpInr m ψ
    rw [(Classical.choose_spec (Classical.choose_spec hex)).2, realize_embedLFormula valI]
    have hcomp : valI ∘ (fun i ↦ Sum.inr (m', i)) = bs ⟨m', hm'⟩ := by
      ext i; exact dite_eq_left hm'
    rw [hcomp]; let _ := strL₀
    exact (realize_formulaListInf ψList _).mp (hbs_real ⟨m', hm'⟩) ψ' hψ'_mem
  · have hex : Pdiff (sentDiff m₁ m₂) := ⟨m₁, m₂, hne, rfl⟩
    let u₁ := Classical.choose hex; let u₂ := Classical.choose (Classical.choose_spec hex)
    have hmax : max u₁ u₂ ≤ B := le_trans (by
      have hle := Finset.le_sup (f := fun σ ↦ if h : Pdiff σ then
        max (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0)
        (Finset.mem_filter.mpr ⟨hσ, hex⟩)
      change (if h : Pdiff (sentDiff m₁ m₂) then
        max (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0) ≤ _ at hle
      rw [dite_eq_left hex] at hle; exact hle) (le_max_right _ _)
    have hu₁ : u₁ < B + 1 := Nat.lt_succ_of_le ((le_max_left _ _).trans hmax)
    have hu₂ : u₂ < B + 1 := Nat.lt_succ_of_le ((le_max_right _ _).trans hmax)
    change M₀ ⊨ sentDiff m₁ m₂
    rw [(Classical.choose_spec (Classical.choose_spec hex)).2, realize_embedLFormula valI]
    have hcomp : valI ∘ Sum.elim (fun i ↦ Sum.inr (u₁, i)) (fun i ↦ Sum.inr (u₂, i)) =
        Sum.elim (bs ⟨u₁, hu₁⟩) (bs ⟨u₂, hu₂⟩) := by
      ext (i | i)
      · exact dite_eq_left hu₁
      · exact dite_eq_left hu₂
    have hdiff := (@realize_fiberDiffFormula_iff L n (Fin k ⊕ Fin k) k φ Sum.inl Sum.inr M₀ strL₀
      (Sum.elim (bs ⟨u₁, hu₁⟩) (bs ⟨u₂, hu₂⟩)))
    have hSumL : Sum.elim (bs ⟨u₁, hu₁⟩) (bs ⟨u₂, hu₂⟩) ∘ Sum.inl = bs ⟨u₁, hu₁⟩ := rfl
    have hSumR : Sum.elim (bs ⟨u₁, hu₁⟩) (bs ⟨u₂, hu₂⟩) ∘ Sum.inr = bs ⟨u₂, hu₂⟩ := rfl
    rw [hcomp, hdiff, hSumL, hSumR]
    have hf_ne : f ⟨u₁, hu₁⟩ ≠ f ⟨u₂, hu₂⟩ := fun heq ↦
      (Classical.choose_spec (Classical.choose_spec hex)).1 (congrArg Fin.val (hf_inj heq))
    rw [hbs_eq ⟨u₁, hu₁⟩, hbs_eq ⟨u₂, hu₂⟩] at hf_ne
    by_contra hall; push Not at hall; exact hf_ne (Set.ext hall)

private lemma changMakkai_case_definable {T : (addRelLang L n).Theory}
    (hspec_fin : ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
      M ⊨ T → (addRelLang L n).IsSpecial M → (addRelAutOrbit (n := n) L M).Finite)
    {M₀ : Type (max u v)} [Nonempty M₀] [Infinite M₀] [(addRelLang L n).Structure M₀]
    (hM₀_T : M₀ ⊨ T)
    (hM₀_neg : ∀ (k : ℕ) (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (B : ℕ),
      ¬ M₀ ⊨ finiteMultDefSentence L n k φ ψ B)
    {k : ℕ} (a : Fin k → M₀) (φ : L.Formula (Fin n ⊕ Fin k))
    (hdef : let _ := (addRelLHom L n).reduct M₀
      ∀ x : Fin n → M₀, x ∈ addRelPred L M₀ ↔ φ.Realize (Sum.elim x a)) :
    False := by
  classical
  -- Step 1: Compactness gives an elementary extension `M₁` with infinitely many distinct
  -- `φ`-fibers over tuples `b₁ m` sharing the `L`-type of `a₁`.
  let L' := addRelLang L n; let strL₀ : L.Structure M₀ := (addRelLHom L n).reduct M₀
  let I : Type := Fin k ⊕ (ℕ × Fin k); let LC := L'[[I]]
  let tp_a : Set (L.Formula (Fin k)) := { ψ | @Formula.Realize L M₀ strL₀ (Fin k) ψ a }
  let sentDef : LC.Sentence := Formula.equivSentence ((defWithParamFormula L n k φ).relabel Sum.inl)
  let sentTpInl (ψ : L.Formula (Fin k)) : LC.Sentence := embedLFormula L n Sum.inl ψ
  let sentTpInr (m : ℕ) (ψ : L.Formula (Fin k)) : LC.Sentence :=
    embedLFormula L n (fun i ↦ Sum.inr (m, i)) ψ
  let ψDiffRaw : L.Formula (Fin k ⊕ Fin k) := fiberDiffFormula L n k φ Sum.inl Sum.inr
  let sentDiff (m₁ m₂ : ℕ) : LC.Sentence :=
    embedLFormula L n (Sum.elim (fun i ↦ Sum.inr (m₁, i)) (fun i ↦ Sum.inr (m₂, i))) ψDiffRaw
  let TC : LC.Theory :=
    (L'.lhomWithConstants I).onTheory (L'.completeTheory M₀) ∪ {sentDef} ∪ (sentTpInl '' tp_a) ∪
    { σ | ∃ (m : ℕ) (ψ : L.Formula (Fin k)), ψ ∈ tp_a ∧ σ = sentTpInr m ψ } ∪
    { σ | ∃ (m₁ m₂ : ℕ), m₁ ≠ m₂ ∧ σ = sentDiff m₁ m₂ }
  obtain ⟨M₁_mod⟩ := changMakkai_definable_compactness_satisfiable hM₀_neg a φ hdef
  let M₁ : Type (max u v) := M₁_mod.Carrier; let strM₁C : LC.Structure M₁ := M₁_mod.struc
  let strM₁ : L'.Structure M₁ := (L'.lhomWithConstants I).reduct M₁
  let strM₁L : L.Structure M₁ := (addRelLHom L n).reduct M₁
  let val₁ : I → M₁ := fun i ↦ (L'.con i : M₁)
  have hstrM₁C_eq :
      strM₁C = @withConstantsStructure L' M₁ strM₁ I (constantsOn.structure val₁) :=
    (@withConstantsStructure_reduct_eq L' I M₁ strM₁C).symm
  have hM₁_expL' : @LHom.IsExpansionOn L' LC (L'.lhomWithConstants I) M₁ strM₁ strM₁C :=
    @LHom.isExpansionOn_reduct L' LC (L'.lhomWithConstants I) M₁ strM₁C
  -- Step 2: Verify `M₁ ≡ M₀`, `M₁ ⊨ T`, `Infinite M₁`, and type/fiber properties of `a₁, b₁`.
  have hM₁_equiv : @ElementarilyEquivalent L' M₀ M₁ _ strM₁ := by
    let _ := strM₁; rw [ElementarilyEquivalent]; ext σ
    refine ⟨fun hσ ↦ (@LHom.realize_onSentence L' LC M₁ strM₁ strM₁C (L'.lhomWithConstants I)
        hM₁_expL' σ).mp (M₁_mod.is_model.realize_of_mem _
          (Or.inl (Or.inl (Or.inl (Or.inl ⟨σ, hσ, rfl⟩))))),
      fun hσ ↦ by
        by_contra hns
        exact (Sentence.realize_not M₁).mp
          ((@LHom.realize_onSentence L' LC M₁ strM₁ strM₁C (L'.lhomWithConstants I)
            hM₁_expL' (∼σ)).mp (M₁_mod.is_model.realize_of_mem _
              (Or.inl (Or.inl (Or.inl (Or.inl ⟨∼σ, (Sentence.realize_not M₀).mpr hns, rfl⟩)))))) hσ⟩
  have hM₁_T : @Theory.Model L' M₁ strM₁ T := (@Theory.model_iff L' M₁ strM₁ T).mpr fun σ hσ ↦
    (hM₁_equiv.realize_sentence σ).mp (hM₀_T.realize_of_mem σ hσ)
  have hM₁_inf : Infinite M₁ := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.aleph0_le]; intro r
    exact (@Sentence.realize_cardGe L' M₁ strM₁ r).mp ((hM₁_equiv.realize_sentence _).mp
      ((@Sentence.realize_cardGe L' M₀ _ r).mpr
        (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk M₀))))
  let a₁ : Fin k → M₁ := fun i ↦ val₁ (Sum.inl i)
  let b₁ : ℕ → Fin k → M₁ := fun m i ↦ val₁ (Sum.inr (m, i))
  have hM₁_mem : ∀ σ ∈ TC,
      @Sentence.Realize LC M₁ (@withConstantsStructure L' M₁ strM₁ I (constantsOn.structure val₁))
        σ := fun σ hσ ↦ by
    have h : @Sentence.Realize LC M₁ strM₁C σ := M₁_mod.is_model.realize_of_mem σ hσ
    rwa [hstrM₁C_eq] at h
  have ha₁_def : @Formula.Realize L' M₁ strM₁ (Fin k) (defWithParamFormula L n k φ) a₁ := by
    have h := hM₁_mem sentDef (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    have hExpI :=
      @LHom.sumInl_isExpansionOn L' (constantsOn I) M₁ strM₁ (constantsOn.structure val₁)
    rw [@Formula.realize_equivSentence L' M₁ strM₁ I
        (@withConstantsStructure L' M₁ strM₁ I (constantsOn.structure val₁)) hExpI,
      Formula.realize_relabel] at h; exact h
  have htp_eq :
      ∀ m : ℕ, @ElementarilyEquivalentOnTuples L M₁ M₁ strM₁L strM₁L (Fin k) a₁ (b₁ m) := by
    intro m ψ
    have hreal_inl : ∀ χ ∈ tp_a, @Formula.Realize L M₁ strM₁L (Fin k) χ a₁ := fun χ hχ ↦
      (@realize_embedLFormula L n I M₁ strM₁ val₁ (Fin k) Sum.inl χ).mp
        (hM₁_mem (sentTpInl χ) (Or.inl (Or.inl (Or.inr ⟨χ, hχ, rfl⟩))))
    have hreal_inr : ∀ χ ∈ tp_a, @Formula.Realize L M₁ strM₁L (Fin k) χ (b₁ m) := fun χ hχ ↦
      (@realize_embedLFormula L n I M₁ strM₁ val₁ (Fin k) (fun i ↦ Sum.inr (m, i)) χ).mp
        (hM₁_mem (sentTpInr m χ) (Or.inl (Or.inr ⟨m, χ, hχ, rfl⟩)))
    by_cases hψ : ψ ∈ tp_a
    · exact ⟨fun _ ↦ hreal_inr ψ hψ, fun _ ↦ hreal_inl ψ hψ⟩
    · have hnot : ∼ψ ∈ tp_a := (@Formula.realize_not L M₀ strL₀ (Fin k) ψ a).mpr hψ
      exact ⟨fun h ↦ False.elim (((@Formula.realize_not L M₁ strM₁L (Fin k) ψ a₁).mp
          (hreal_inl (∼ψ) hnot)) h),
        fun h ↦ False.elim (((@Formula.realize_not L M₁ strM₁L (Fin k) ψ (b₁ m)).mp
          (hreal_inr (∼ψ) hnot)) h)⟩
  have hdiff_M₁ : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ →
      @Formula.Realize L M₁ strM₁L _ ψDiffRaw (Sum.elim (b₁ m₁) (b₁ m₂)) := fun m₁ m₂ hne ↦ by
    have h' := (@realize_embedLFormula L n I M₁ strM₁ val₁ (Fin k ⊕ Fin k)
      (Sum.elim (fun i ↦ Sum.inr (m₁, i)) (fun i ↦ Sum.inr (m₂, i))) ψDiffRaw).mp
        (hM₁_mem (sentDiff m₁ m₂) (Or.inr ⟨m₁, m₂, hne, rfl⟩))
    have hcomp : val₁ ∘ Sum.elim (fun i ↦ Sum.inr (m₁, i)) (fun i ↦ Sum.inr (m₂, i)) =
        Sum.elim (b₁ m₁) (b₁ m₂) := by ext (i | i) <;> rfl
    rwa [hcomp] at h'
  -- Step 3: Embed `M₁` elementarily into a special model `N` of `T`.
  let κ₀ : Cardinal.{max u v} := max ℵ₀ L'.card
  obtain ⟨N, strN, emb, hN_spec, -⟩ := @exists_elementaryEmbedding_isSpecial_of_card_le L' M₁ strM₁
    hM₁_inf κ₀ (Cardinal.lift_le.mpr (le_max_right _ _))
  let _ := strN; let strNL : L.Structure N := (addRelLHom L n).reduct N
  have _ : Nonempty N := hN_spec.infinite.nonempty
  have hN_orb_fin : (addRelAutOrbit (n := n) L N).Finite :=
    hspec_fin N ((Theory.model_iff T).mpr fun σ hσ ↦
      (emb.map_sentence σ).mp (hM₁_T.realize_of_mem σ hσ)) hN_spec
  have hNL_hom : @IsStronglyElementarilyHomogeneous L N strNL ℵ₀ :=
    isSpecial_isStronglyElementarilyHomogeneous_aleph0
      (isSpecial_reduct_of_lHom (addRelLHom L n) hN_spec)
  -- Step 4: Strong `ℵ₀`-homogeneity of `N` places every `φ`-fiber `Rseq m` in `addRelAutOrbit L N`,
  -- contradicting finiteness of the orbit.
  let aN : Fin k → N := emb ∘ a₁; let bN : ℕ → Fin k → N := fun m ↦ emb ∘ (b₁ m)
  have haN_def : ∀ x : Fin n → N,
      x ∈ addRelPred L N ↔ @Formula.Realize L N strNL _ φ (Sum.elim x aN) :=
    (realize_defWithParamFormula_iff φ N aN).mp ((emb.map_formula _ a₁).mpr ha₁_def)
  let Rseq : ℕ → Set (Fin n → N) := fun m ↦
    { x : Fin n → N | @Formula.Realize L N strNL _ φ (Sum.elim x (bN m)) }
  have hRseq_mem : ∀ m : ℕ, Rseq m ∈ addRelAutOrbit (n := n) L N := fun m ↦ by
    let Iu := ULift.{max u v} (Fin k)
    have hIu : #Iu < ℵ₀ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
      exact Cardinal.natCast_lt_aleph0
    have heq_u : @ElementarilyEquivalentOnTuples L N N strNL strNL Iu
        (fun i ↦ bN m i.down) (fun i ↦ aN i.down) := fun ψ ↦ by
      let ψ' : L.Formula (Fin k) := ψ.relabel _root_.Equiv.ulift
      have h1 : @Formula.Realize L N strNL Iu ψ (fun i ↦ bN m i.down) ↔
          @Formula.Realize L M₁ strM₁L (Fin k) ψ' (b₁ m) := by
        have h := @elementaryEmbedding_reduct_realize_formula L n M₁ N strM₁ strN emb _ ψ' (b₁ m)
        dsimp only [ψ'] at h; rw [Formula.realize_relabel] at h; exact h
      have h2 : @Formula.Realize L N strNL Iu ψ (fun i ↦ aN i.down) ↔
          @Formula.Realize L M₁ strM₁L (Fin k) ψ' a₁ := by
        have h := @elementaryEmbedding_reduct_realize_formula L n M₁ N strM₁ strN emb _ ψ' a₁
        dsimp only [ψ'] at h; rw [Formula.realize_relabel] at h; exact h
      exact h1.trans ((htp_eq m ψ').symm.trans h2.symm)
    obtain ⟨σ, hσ⟩ := (isStronglyElementarilyHomogeneous_iff.mp hNL_hom) hIu _ _ heq_u
    refine ⟨σ, ?_⟩; ext x; let _ := strNL
    change x ∈ Rseq m ↔ (σ ∘ x) ∈ addRelPred L N; rw [haN_def (σ ∘ x)]
    have hcomp : Sum.elim (σ ∘ x) aN = σ ∘ Sum.elim x (bN m) := by
      ext (j | i)
      · rfl
      · exact (congrFun hσ (ULift.up i)).symm
    rw [hcomp]; exact (StrongHomClass.realize_formula σ φ).symm
  have hRseq_inj : Function.Injective Rseq := fun m₁ m₂ heq ↦ by
    by_contra hne
    have hcomp : emb ∘ Sum.elim (b₁ m₁) (b₁ m₂) = Sum.elim (bN m₁) (bN m₂) := by ext (i | i) <;> rfl
    have h2 := (@elementaryEmbedding_reduct_realize_formula L n M₁ N strM₁ strN emb _ ψDiffRaw
      (Sum.elim (b₁ m₁) (b₁ m₂))).mpr (hdiff_M₁ m₁ m₂ hne)
    have hdiff := @realize_fiberDiffFormula_iff L n (Fin k ⊕ Fin k) k φ Sum.inl Sum.inr N strNL
      (Sum.elim (bN m₁) (bN m₂))
    have hSumL : Sum.elim (bN m₁) (bN m₂) ∘ Sum.inl = bN m₁ := rfl
    have hSumR : Sum.elim (bN m₁) (bN m₂) ∘ Sum.inr = bN m₂ := rfl
    rw [hcomp, hdiff, hSumL, hSumR] at h2
    obtain ⟨xN, hxN⟩ := h2; exact hxN (Set.ext_iff.mp heq xN)
  exact Set.infinite_range_of_injective hRseq_inj
    (hN_orb_fin.subset (by rintro _ ⟨m, rfl⟩; exact hRseq_mem m))

/-- When `addRelPred L N` is not `∅`-definable in `L[[I]]` over constants `c : I → N`, the
Svenonius pair type asserting two `n`-tuples have the same `L`-type over `c` while differing on
`addRelSymb L n` is finitely satisfiable over `c` in `N`. -/
theorem exists_svenonius_pair_type_finitelySatisfiable {N : Type w}
    [instN : (addRelLang L n).Structure N] {I : Type z} (c : I → N)
    (hndef : ¬ @Set.Definable N (∅ : Set N) (L[[I]])
      (@withConstantsStructure L N ((addRelLHom L n).reduct N) I (constantsOn.structure c))
      (Fin n) (addRelPred L N)) :
    let L' := addRelLang L n
    let _ := (addRelLHom L n).reduct N
    let p : Set (L'.Formula (I ⊕ Fin (n + n))) :=
      (Set.range fun φ : L.Formula (I ⊕ Fin n) ↦
        ((addRelLHom L n).onFormula (φ.relabel (Sum.map id (Fin.castAdd n)))).iff
          ((addRelLHom L n).onFormula (φ.relabel (Sum.map id (Fin.natAdd n))))) ∪
      {(addRelSymb L n).formula (fun j ↦ Term.var (Sum.inr (Fin.castAdd n j))),
        ∼((addRelSymb L n).formula (fun j ↦ Term.var (Sum.inr (Fin.natAdd n j))))}
    L'.IsFinitelySatisfiableOver c p := by
  classical
  -- Step 1: Apply single-structure Svenonius to `(N, c)` in `L[[I]]` to get `(D, β, xD)`.
  let L' := addRelLang L n; let strNL : L.Structure N := (addRelLHom L n).reduct N
  let strNC : L[[I]].Structure N := @withConstantsStructure L N strNL I (constantsOn.structure c)
  obtain ⟨D, strD, β, xD, hEquivD, hxD_mem, hβxD_nmem⟩ :=
    @svenonius_exists_equiv_not_preserve (L[[I]]) N strNC n (addRelPred L N) hndef
  let strDWC : (L'[[I]]).Structure D :=
    @LHom.reduct (L'[[I]]) (addRelLang (L[[I]]) n) (toAddRelWC L n I) D strD
  let strDL' : L'.Structure D := @LHom.reduct L' (L'[[I]]) (L'.lhomWithConstants I) D strDWC
  let strDL : L.Structure D := @LHom.reduct L L' (addRelLHom L n) D strDL'
  let cD : I → D := fun i ↦ strDWC.funMap (n := 0) (Sum.inr i) Fin.elim0
  let strNWC : (L'[[I]]).Structure N :=
    @withConstantsStructure L' N instN I (constantsOn.structure c)
  -- Step 2: Transfer elementary equivalence along `toAddRelWC : L'[[I]] →ᴸ (L[[I]]) ∪ {P}`.
  have hEquivWC : @ElementarilyEquivalent (L'[[I]]) N D strNWC strDWC := by
    rw [ElementarilyEquivalent]; ext σ
    let strNA := @addRelStructure (L[[I]]) N strNC n (addRelPred L N)
    have h1 := (@LHom.realize_onSentence (L'[[I]]) (addRelLang (L[[I]]) n) N strNWC strNA
      (toAddRelWC L n I) (toAddRelWC_isExpansionOn c) σ).symm
    have h2 := (@LHom.realize_onSentence (L'[[I]]) (addRelLang (L[[I]]) n) D strDWC strD
      (toAddRelWC L n I) (@LHom.isExpansionOn_reduct _ _ (toAddRelWC L n I) D strD) σ).symm
    exact h1.trans ((@ElementarilyEquivalent.realize_sentence (addRelLang (L[[I]]) n) N D strNA
      strD hEquivD _).trans h2.symm)
  -- Step 3: Realize every finite subset `s ⊆ p` by `(xD, β ∘ xD)` in `D`, then pull back to `N`.
  let _ := strNL; rw [isFinitelySatisfiableOver_iff]; intro s hs
  let χEx : L'.Formula I := Formula.iExs (Fin (n + n)) (formulaListInf s.toList)
  let σ : (L'[[I]]).Sentence := Formula.equivSentence χEx
  have hExpD : @LHom.IsExpansionOn L' (L'[[I]]) (L'.lhomWithConstants I) D strDL' strDWC :=
    @LHom.isExpansionOn_reduct L' (L'[[I]]) (L'.lhomWithConstants I) D strDWC
  have hσD : @Sentence.Realize (L'[[I]]) D strDWC σ := by
    let _ := strDWC; rw [@Formula.realize_equivSentence L' D strDL' I strDWC hExpD χEx]
    have hcD : (fun a : I ↦ (L'.con a : D)) = cD := by ext i; rfl
    rw [hcD]; let _ := strDL'; rw [Formula.realize_iExs]
    refine ⟨Fin.append xD (β ∘ xD), (realize_formulaListInf s.toList _).mpr fun ψ hψ ↦ ?_⟩
    rcases hs (Finset.mem_toList.mp hψ) with ⟨φ, rfl⟩ | h2
    · let _ := strDL; have _ : (addRelLHom L n).IsExpansionOn D := addRelLHom_reduct_isExpansionOn D
      rw [Formula.realize_iff, LHom.realize_onFormula (addRelLHom L n),
        LHom.realize_onFormula (addRelLHom L n),
        Formula.realize_relabel (g := Sum.map id (Fin.castAdd n)),
        Formula.realize_relabel (g := Sum.map id (Fin.natAdd n))]
      have hleft : Sum.elim cD (Fin.append xD (β ∘ xD)) ∘ Sum.map id (Fin.castAdd n) =
          Sum.elim cD xD := by ext (i | j) <;> simp [Fin.append_left]
      have hright : Sum.elim cD (Fin.append xD (β ∘ xD)) ∘ Sum.map id (Fin.natAdd n) =
          Sum.elim cD (β ∘ xD) := by ext (i | j) <;> [rfl; exact Fin.append_right xD (β ∘ xD) j]
      rw [hleft, hright]
      let strDL_I : L[[I]].Structure D := @LHom.reduct (L[[I]]) (addRelLang (L[[I]]) n)
        (addRelLHom (L[[I]]) n) D strD
      have hβ_c : β ∘ cD = cD := by
        ext i
        have hmap := @Language.Equiv.map_fun (L[[I]]) D D strDL_I strDL_I β 0 (Sum.inr i) Fin.elim0
        rw [Subsingleton.elim (β ∘ Fin.elim0) Fin.elim0] at hmap
        exact hmap
      let βL : @Language.Equiv L D D strDL strDL :=
        @equivReduct L (L[[I]]) (L.lhomWithConstants I) D D strDL_I strDL_I β
      have hβ_comp : Sum.elim cD (β ∘ xD) = βL ∘ Sum.elim cD xD := by
        ext (i | j)
        · exact (congrFun hβ_c i).symm
        · rfl
      rw [hβ_comp]; exact (StrongHomClass.realize_formula βL φ).symm
    · rcases h2 with rfl | rfl
      · rw [Formula.realize_rel]
        have hc : (fun j : Fin n ↦
            (Term.var (Sum.inr (Fin.castAdd n j)) : L'.Term (I ⊕ Fin (n + n))).realize
              (Sum.elim cD (Fin.append xD (β ∘ xD)))) = xD := by ext j; simp [Fin.append_left]
        rw [hc]; exact hxD_mem
      · rw [Formula.realize_not, Formula.realize_rel]
        have hc : (fun j : Fin n ↦
            (Term.var (Sum.inr (Fin.natAdd n j)) : L'.Term (I ⊕ Fin (n + n))).realize
              (Sum.elim cD (Fin.append xD (β ∘ xD)))) = β ∘ xD := by
          ext j; exact Fin.append_right xD (β ∘ xD) j
        rw [hc]; exact hβxD_nmem
  have hExpN : @LHom.IsExpansionOn L' (L'[[I]]) (L'.lhomWithConstants I) N instN strNWC :=
    @LHom.sumInl_isExpansionOn L' (constantsOn I) N instN (constantsOn.structure c)
  obtain ⟨z, hz⟩ := Formula.realize_iExs.mp
    ((@Formula.realize_equivSentence L' N instN I strNWC hExpN χEx).mp
      ((@ElementarilyEquivalent.realize_sentence (L'[[I]]) N D strNWC strDWC hEquivWC σ).mpr hσD))
  exact ⟨z, fun ψ hψ ↦ (realize_formulaListInf s.toList _).mp hz ψ (Finset.mem_toList.mpr hψ)⟩

private lemma changMakkai_case_not_definable {T : (addRelLang L n).Theory}
    (hspec_fin : ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
      M ⊨ T → (addRelLang L n).IsSpecial M → (addRelAutOrbit (n := n) L M).Finite)
    {M₀ : Type (max u v)} [Infinite M₀] [(addRelLang L n).Structure M₀]
    (hM₀_T : M₀ ⊨ T)
    (hndef₀ : ¬ ∃ (k : ℕ) (a : Fin k → M₀) (φ : L.Formula (Fin n ⊕ Fin k)),
      let _ := (addRelLHom L n).reduct M₀
      ∀ x : Fin n → M₀, x ∈ addRelPred L M₀ ↔ φ.Realize (Sum.elim x a)) :
    False := by
  classical
  -- Step 1: Embed `M₀` elementarily into an uncountable special model `N` of `T`.
  let L' := addRelLang L n; let κ₀ : Cardinal.{max u v} := max ℵ₀ L'.card
  obtain ⟨N, strN, emb, hN_spec, hN_card⟩ := @exists_elementaryEmbedding_isSpecial_of_card_le L' M₀
    _ inferInstance κ₀ (Cardinal.lift_le.mpr (le_max_right _ _))
  let _ := strN; let strNL : L.Structure N := (addRelLHom L n).reduct N
  have _ : Nonempty N := hN_spec.infinite.nonempty
  have hN_orb_fin : (addRelAutOrbit (n := n) L N).Finite :=
    hspec_fin N ((Theory.model_iff T).mpr fun σ hσ ↦
      (emb.map_sentence σ).mp (hM₀_T.realize_of_mem σ hσ)) hN_spec
  -- Step 2: Pick a finite parameter tuple `c` separating `addRelPred L N` from every other
  -- element of its finite `Aut_L(N)`-orbit.
  let Sdiff : Set (Set (Fin n → N)) := addRelAutOrbit (n := n) L N \ {addRelPred L N}
  have hSdiff_fin : Sdiff.Finite := hN_orb_fin.subset Set.sdiff_subset
  let Fdiff : Finset (Set (Fin n → N)) := hSdiff_fin.toFinset
  have hex_wit : ∀ R : Fdiff, ∃ x : Fin n → N, ¬ (x ∈ R.1 ↔ x ∈ addRelPred L N) := fun R ↦ by
    have hne : R.1 ≠ addRelPred L N := (Set.mem_sdiff _).mp (hSdiff_fin.mem_toFinset.mp R.2) |>.2
    by_contra hall; push Not at hall; exact hne (Set.ext hall)
  let eF : Fin Fdiff.card ≃ Fdiff := (Fintype.equivFinOfCardEq (by simp)).symm
  let r : ℕ := Fdiff.card * n
  let c : Fin r → N := fun j ↦
    let p := finProdFinEquiv.symm j; Classical.choose (hex_wit (eF p.1)) p.2
  have hfix_pres : ∀ (σ : @Language.Equiv L N N strNL strNL),
      σ ∘ c = c → ∀ x : Fin n → N, (σ ∘ x) ∈ addRelPred L N ↔ x ∈ addRelPred L N := by
    intro σ hfix
    let R : Set (Fin n → N) := { x : Fin n → N | (σ ∘ x) ∈ addRelPred L N }
    by_cases hR : R = addRelPred L N
    · exact fun x ↦ Set.ext_iff.mp hR x
    · exfalso; have hmem : R ∈ Fdiff := hSdiff_fin.mem_toFinset.mpr ⟨⟨σ, rfl⟩, hR⟩
      let idx : Fin Fdiff.card := eF.symm ⟨R, hmem⟩
      have heF_eq : (eF idx).1 = R := congrArg Subtype.val (eF.apply_symm_apply ⟨R, hmem⟩)
      have hσw : σ ∘ Classical.choose (hex_wit (eF idx)) = Classical.choose (hex_wit (eF idx)) := by
        ext t; have hct := congrFun hfix (finProdFinEquiv (idx, t))
        have hsymm := finProdFinEquiv.symm_apply_apply (idx, t)
        dsimp only [Function.comp_def, c] at hct; rw [hsymm] at hct; exact hct
      have hw_mem : Classical.choose (hex_wit (eF idx)) ∈ R ↔
          Classical.choose (hex_wit (eF idx)) ∈ addRelPred L N := by
        dsimp only [R]; rw [Set.mem_ofPred_eq, hσw]
      exact Classical.choose_spec (hex_wit (eF idx))
        (Eq.mp (congrArg (fun S ↦ Classical.choose (hex_wit (eF idx)) ∈ S ↔
          Classical.choose (hex_wit (eF idx)) ∈ addRelPred L N) heF_eq.symm) hw_mem)
  -- Step 3: Show `addRelPred L N` is not `∅`-definable over `c` (else elementarity transfers back
  -- to `M₀`), then realize the Svenonius pair type in `N`.
  let strNC : L[[Fin r]].Structure N :=
    @withConstantsStructure L N strNL (Fin r) (constantsOn.structure c)
  have hndefN : ¬ @Set.Definable N (∅ : Set N) (L[[Fin r]]) strNC (Fin n) (addRelPred L N) := by
    intro hdefN
    obtain ⟨θ, hθ⟩ := (@Set.empty_definable_iff N (L[[Fin r]]) strNC (Fin n) _).mp hdefN
    let φ : L.Formula (Fin n ⊕ Fin r) :=
      Formula.relabel Sum.swap (BoundedFormula.constantsVarsEquiv θ)
    have hN_def : N ⊨ defWithParamSentence L n r φ ⊤ := by
      refine (realize_defWithParamSentence_iff φ ⊤ N).mpr ⟨c, by simp, fun x ↦ ?_⟩
      let _ := strNL; let _ := strNC
      have hExpC : @LHom.IsExpansionOn L (L[[Fin r]]) (L.lhomWithConstants (Fin r)) N strNL strNC :=
        @LHom.sumInl_isExpansionOn L (constantsOn (Fin r)) N strNL (constantsOn.structure c)
      rw [Set.ext_iff.mp hθ x]; change θ.Realize x ↔ φ.Realize (Sum.elim x c)
      simp only [φ, Formula.realize_relabel]
      have hcomp : Sum.elim x c ∘ Sum.swap = Sum.elim (fun i : Fin r ↦ (L.con i : N)) x := by
        ext (i | j) <;> rfl
      rw [hcomp]
      exact (@BoundedFormula.realize_constantsVarsEquiv L N strNL (Fin r) (Fin n) strNC hExpC 0 θ x
        default).symm
    obtain ⟨a₀, -, ha₀⟩ := (realize_defWithParamSentence_iff φ ⊤ M₀).mp
      ((emb.map_sentence (defWithParamSentence L n r φ ⊤)).mpr hN_def)
    exact hndef₀ ⟨r, a₀, φ, ha₀⟩
  obtain ⟨z, hz⟩ := isSpecial_exists_realize_fin_type hN_spec ((le_max_left _ _).trans_lt hN_card)
    c _ (exists_svenonius_pair_type_finitelySatisfiable c hndefN)
  -- Step 4: Strong `ℵ₀`-homogeneity moves `a'` to `b'` fixing `c`, contradicting `hfix_pres`.
  let a' : Fin n → N := fun j ↦ z (Fin.castAdd n j)
  let b' : Fin n → N := fun j ↦ z (Fin.natAdd n j)
  have ha'_mem : a' ∈ addRelPred L N := by
    rw [mem_addRelPred_iff]
    simpa [a', Formula.realize_rel] using hz _ (Or.inr (Or.inl rfl))
  have hb'_nmem : b' ∉ addRelPred L N := by
    rw [mem_addRelPred_iff]
    simpa [b', Formula.realize_not, Formula.realize_rel] using
      hz _ (Or.inr (Or.inr rfl))
  have hNL_hom : @IsStronglyElementarilyHomogeneous L N strNL ℵ₀ :=
    isSpecial_isStronglyElementarilyHomogeneous_aleph0
      (isSpecial_reduct_of_lHom (addRelLHom L n) hN_spec)
  let J := ULift.{max u v} (Fin r ⊕ Fin n)
  have hJ : #J < ℵ₀ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0
  have heq_J : @ElementarilyEquivalentOnTuples L N N strNL strNL J
      (fun j ↦ Sum.elim c a' j.down) (fun j ↦ Sum.elim c b' j.down) := fun ψ ↦ by
    let _ := strNL; have _ : (addRelLHom L n).IsExpansionOn N := addRelLHom_reduct_isExpansionOn N
    let φ : L.Formula (Fin r ⊕ Fin n) := ψ.relabel _root_.Equiv.ulift
    have h := hz _ (Or.inl ⟨φ, rfl⟩)
    rw [Formula.realize_iff, LHom.realize_onFormula (addRelLHom L n),
      LHom.realize_onFormula (addRelLHom L n),
      Formula.realize_relabel (g := Sum.map id (Fin.castAdd n)),
      Formula.realize_relabel (g := Sum.map id (Fin.natAdd n))] at h
    have h1 : Sum.elim c z ∘ Sum.map id (Fin.castAdd n) = Sum.elim c a' := by ext (i | j) <;> rfl
    have h2 : Sum.elim c z ∘ Sum.map id (Fin.natAdd n) = Sum.elim c b' := by ext (i | j) <;> rfl
    rw [h1, h2] at h; rw [Formula.realize_relabel, Formula.realize_relabel] at h; exact h
  obtain ⟨σ, hσ⟩ := (isStronglyElementarilyHomogeneous_iff.mp hNL_hom) hJ _ _ heq_J
  have hσ_c : σ ∘ c = c := by ext i; exact congrFun hσ (ULift.up (Sum.inl i))
  have hσ_a : σ ∘ a' = b' := by ext j; exact congrFun hσ (ULift.up (Sum.inr j))
  exact hb'_nmem (hσ_a ▸ (hfix_pres σ hσ_c a').mpr ha'_mem)

/-- **Chang–Makkai / Kueker–Reyes Finite-Multiplicity Definability Theorem**: for any language
`L : Language.{u, v}`, arity `n : ℕ`, and theory `T : (addRelLang L n).Theory`, the following four
conditions are equivalent:
1. `T` explicitly defines `addRelSymb L n` with finite multiplicity;
2. there is a uniform finite bound `N : ℕ` on `(addRelAutOrbit L M).encard` across all nonempty
   models `M : Type (max u v)` of `T`;
3. `addRelAutOrbit L M` is finite in every nonempty model `M : Type (max u v)` of `T`;
4. `addRelAutOrbit L M` is finite in every special model `M : Type (max u v)` of `T`. -/
theorem changMakkai_boundedOrbit_finiteDisjAlgebraic (T : (addRelLang L n).Theory) :
    List.TFAE [
      Theory.ExplicitlyDefinesFiniteMultAddRel T,
      ∃ N : ℕ, ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → (addRelAutOrbit (n := n) L M).encard ≤ (N : ℕ∞),
      ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → (addRelAutOrbit (n := n) L M).Finite,
      ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → (addRelLang L n).IsSpecial M → (addRelAutOrbit (n := n) L M).Finite
    ] := by
  classical
  -- Step 1 (`1 → 2`): bound orbit size by the maximum fiber bound `B` in the witnessing list `Φ`.
  tfae_have 1 → 2 := by
    rintro ⟨Φ, -, hΦ⟩
    let N : ℕ := Φ.foldr (fun e acc ↦ max e.2.2.2 acc) 0
    have hle_N : ∀ e ∈ Φ, e.2.2.2 ≤ N := by
      clear hΦ; intro e he; induction Φ with
      | nil => cases he
      | cons hd tl ih =>
        rcases List.mem_cons.mp he with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    refine ⟨N, fun M _ _ hM ↦ ?_⟩
    obtain ⟨e, he, ⟨a, ha_real, ha_def⟩, hcard⟩ := hΦ M hM
    let _ := (addRelLHom L n).reduct M
    have hsub : addRelAutOrbit (n := n) L M ⊆ { R : Set (Fin n → M) | ∃ b : Fin e.1 → M,
        e.2.2.1.Realize b ∧ R = { x : Fin n → M | e.2.1.Realize (Sum.elim x b) } } := by
      rintro R ⟨σ, rfl⟩
      refine ⟨σ.symm ∘ a, (StrongHomClass.realize_formula σ.symm e.2.2.1).mpr ha_real, ?_⟩
      ext x; change (σ ∘ x) ∈ addRelPred L M ↔ e.2.1.Realize (Sum.elim x (σ.symm ∘ a))
      rw [ha_def (σ ∘ x)]
      have hcomp : Sum.elim (σ ∘ x) a = σ ∘ Sum.elim x (σ.symm ∘ a) := by ext (j | i) <;> simp
      rw [hcomp]; exact StrongHomClass.realize_formula σ e.2.1
    exact (Set.encard_le_encard hsub).trans (hcard.trans (Nat.cast_le.mpr (hle_N e he)))
  -- Step 2 (`2 → 3 → 4`): finite extended cardinality implies finite set, and special models form
  -- a subclass of nonempty models.
  tfae_have 2 → 3 := fun ⟨N, hN⟩ M _ _ hM ↦
    Set.encard_lt_top_iff.mp ((hN M hM).trans_lt (ENat.natCast_lt_top N))
  tfae_have 3 → 4 := fun h M _ _ hM _ ↦ h M hM
  -- Step 3 (`4 → 1`): compactness extracts an infinite model `M₀` refuting every finite-mult
  -- sentence, then splits on parameter definability of `addRelPred L M₀`.
  tfae_have 4 → 1 := by
    intro hspec_fin; by_contra hndef
    let L' := addRelLang L n
    let Idx := Σ k : ℕ, L.Formula (Fin n ⊕ Fin k) × L.Formula (Fin k) × ℕ
    let Tstar : L'.Theory :=
      T ∪ Set.range fun e : Idx ↦ ∼(finiteMultDefSentence L n e.1 e.2.1 e.2.2.1 e.2.2.2)
    have hsat : Tstar.IsSatisfiable := by
      by_contra hunsat
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hunsat
      push Not at hunsat; obtain ⟨Δ, hΔ_sub, hΔ_unsat⟩ := hunsat
      let Δneg := Δ.filter fun σ ↦ σ ∈ Set.range fun e : Idx ↦
        ∼(finiteMultDefSentence L n e.1 e.2.1 e.2.2.1 e.2.2.2)
      let Φ₀ : List Idx := Δneg.toList.map fun σ ↦
        if h : ∃ e : Idx, ∼(finiteMultDefSentence L n e.1 e.2.1 e.2.2.1 e.2.2.2) = σ then
          Classical.choose h else ⟨0, ⊤, ⊤, 1⟩
      let Φ : List Idx := if Φ₀.isEmpty then [⟨0, ⊤, ⊤, 1⟩] else Φ₀
      have hΦ_ne : Φ ≠ [] := by
        dsimp only [Φ]; split_ifs with h
        · exact List.cons_ne_nil _ _
        · intro hnil; simp [hnil] at h
      refine hndef ⟨Φ, hΦ_ne, fun M _ _ hMT ↦ ?_⟩; by_contra! hnone
      have hMΔ : M ⊨ (Δ : L'.Theory) := (Theory.model_iff _).mpr fun σ hσ ↦ by
        rcases hΔ_sub hσ with hσT | ⟨e, rfl⟩
        · exact hMT.realize_of_mem σ hσT
        · have hex : ∃ e' : Idx,
              ∼(finiteMultDefSentence L n e'.1 e'.2.1 e'.2.2.1 e'.2.2.2) =
                ∼(finiteMultDefSentence L n e.1 e.2.1 e.2.2.1 e.2.2.2) := ⟨e, rfl⟩
          let e' := Classical.choose hex
          have he'_mem : e' ∈ Φ₀ := List.mem_map.mpr
            ⟨∼(finiteMultDefSentence L n e.1 e.2.1 e.2.2.1 e.2.2.2),
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hσ, ⟨e, rfl⟩⟩), by simp [hex, e']⟩
          have hΦ₀_ne : Φ₀.isEmpty = false := by
            cases h₀ : Φ₀ with | nil => simp [h₀] at he'_mem | cons _ _ => rfl
          have hne' : ¬ M ⊨ finiteMultDefSentence L n e'.1 e'.2.1 e'.2.2.1 e'.2.2.2 := by
            rw [realize_finiteMultDefSentence_iff]
            exact hnone e' (by simpa [Φ, hΦ₀_ne] using he'_mem)
          dsimp only; rw [(Classical.choose_spec hex).symm]; exact (Sentence.realize_not M).mpr hne'
      exact hΔ_unsat (Theory.Model.isSatisfiable M)
    obtain ⟨M₀_mod⟩ := hsat; let M₀ : Type (max u v) := M₀_mod.Carrier
    have hM₀_T : M₀ ⊨ T := (Theory.model_iff T).mpr fun σ hσ ↦
      M₀_mod.is_model.realize_of_mem σ (Set.mem_union_left _ hσ)
    have hM₀_neg : ∀ (k : ℕ) (φ : L.Formula (Fin n ⊕ Fin k)) (ψ : L.Formula (Fin k)) (B : ℕ),
        ¬ M₀ ⊨ finiteMultDefSentence L n k φ ψ B := fun k φ ψ B ↦
      (Sentence.realize_not M₀).mp
        (M₀_mod.is_model.realize_of_mem _ (Set.mem_union_right _ ⟨⟨k, φ, ψ, B⟩, rfl⟩))
    have hM₀_inf : Infinite M₀ := by
      by_contra hfin; rw [not_infinite_iff_finite] at hfin
      obtain ⟨k, φ, ψ, B, hs⟩ :=
        finite_model_realizes_finiteMultDefSentence (L := L) (n := n) (M := M₀)
      exact hM₀_neg k φ ψ B hs
    by_cases hdef : ∃ (k : ℕ) (a : Fin k → M₀) (φ : L.Formula (Fin n ⊕ Fin k)),
        let _ := (addRelLHom L n).reduct M₀
        ∀ x : Fin n → M₀, x ∈ addRelPred L M₀ ↔ φ.Realize (Sum.elim x a)
    · obtain ⟨k, a, φ, hdef⟩ := hdef
      exact changMakkai_case_definable hspec_fin hM₀_T hM₀_neg a φ hdef
    · exact changMakkai_case_not_definable hspec_fin hM₀_T hdef
  tfae_finish

/-- Chang–Makkai equivalence between finite-multiplicity explicit definability and a uniform
finite upper bound on `(addRelAutOrbit L M).encard`. -/
theorem changMakkai_finiteMult_iff_uniformBoundedOrbit (T : (addRelLang L n).Theory) :
    Theory.ExplicitlyDefinesFiniteMultAddRel T ↔
      ∃ N : ℕ, ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → (addRelAutOrbit (n := n) L M).encard ≤ (N : ℕ∞) :=
  (changMakkai_boundedOrbit_finiteDisjAlgebraic T).out 1 2

/-- Chang–Makkai equivalence between finite-multiplicity explicit definability and finiteness of
`addRelAutOrbit L M` in every nonempty model `M : Type (max u v)` of `T`. -/
theorem changMakkai_finiteMult_iff_forall_finiteOrbit (T : (addRelLang L n).Theory) :
    Theory.ExplicitlyDefinesFiniteMultAddRel T ↔
      ∀ (M : Type (max u v)) [Nonempty M] [(addRelLang L n).Structure M],
        M ⊨ T → (addRelAutOrbit (n := n) L M).Finite :=
  (changMakkai_boundedOrbit_finiteDisjAlgebraic T).out 1 3

end ChangMakkaiTheorem

end PaperLib.ModelTheory.Definability
