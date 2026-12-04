/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.StandardTranslation

import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Logic.Relation

/-!
# The Goldblatt–Thomason Theorem for Multimodal Kripke Frames

This module formalizes the Goldblatt–Thomason definability theorem for multimodal propositional
logic over an arbitrary modality index type $I$ and an arbitrary infinite variable type $P$, working
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MultiModal.kripkeFrameTheoryClass`: class of bundled $I$-indexed Kripke frames modeling
  a first-order theory in `PaperLib.FirstOrder.Language.multiFrameLanguage I`.
* `PaperLib.MultiModal.IsElementaryKripkeClass`: elementary (first-order definable) classes of
  $I$-indexed Kripke frames.
* `PaperLib.MultiModal.IsModallyDefinableKripkeClass`: modally definable classes of $I$-indexed
  Kripke frames over variable type $P$.
* `PaperLib.MultiModal.IsClosedUnderGeneratedSubframes`,
  `PaperLib.MultiModal.IsClosedUnderSurjectiveBoundedMorphisms`,
  `PaperLib.MultiModal.IsClosedUnderDisjointUnions`,
  `PaperLib.MultiModal.ReflectsUltrafilterExtensions`: structural closure and reflection predicates
  on classes of bundled Kripke frames.

## Main results

* `PaperLib.MultiModal.isClosedUnderGeneratedSubframes_kripkeFrameClass`,
  `PaperLib.MultiModal.isClosedUnderSurjectiveBoundedMorphisms_kripkeFrameClass`,
  `PaperLib.MultiModal.isClosedUnderDisjointUnions_kripkeFrameClass`,
  `PaperLib.MultiModal.reflectsUltrafilterExtensions_kripkeFrameClass`: necessity of the four
  structural conditions for every modally definable Kripke frame class.
* `PaperLib.MultiModal.goldblatt_thomason`: **Multimodal Goldblatt–Thomason Theorem**: an
  elementary class of $I$-indexed Kripke frames is modally definable over an infinite variable type
  $P$ if and only if it is closed under generated subframes, surjective bounded morphisms, and
  disjoint unions, and reflects ultrafilter extensions.
* `PaperLib.MultiModal.exists_nontrivial_goldblatt_thomason`: non-vacuity and sharpness witnesses
  on reflexive frames $(\mathbb{Z}, \le)$ and irreflexive frames $(\mathbb{Z}, \mathrm{succ})$.

## References

* R. I. Goldblatt and S. K. Thomason, *Axiomatic classes in propositional modal logic*, in
  *Algebra and Logic*, Lecture Notes in Math. 450, Springer, 1975, pp. 163–173,
  doi:10.1007/bfb0062855.
* J. van Benthem, *Modal Frame Classes Revisited*, Fundamenta Informaticae 18 (1993), 303–317,
  doi:10.3233/fi-1993-182-416.
* P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical Computer
  Science 53, Cambridge University Press, 2001, doi:10.1017/cbo9781107050884.
* A. Chagrov and M. Zakharyaschev, *Modal Logic*, Oxford Logic Guides 35, Clarendon Press, Oxford,
  1997, doi:10.1093/oso/9780198537793.001.0001.
* W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0-521-58713-1.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge University
  Press, 2012, doi:10.1017/cbo9781139015417.

## Tags

modal logic, Kripke frame, Goldblatt-Thomason theorem, elementary class, modal definability,
ultrafilter extension, bounded morphism, generated subframe, disjoint union
-/

public section

universe u v w

open FirstOrder Cardinal MultiModal
open FirstOrder.Language hiding Formula

namespace PaperLib.MultiModal

open PaperLib.FirstOrder.Language
  (multiFrameLanguage multiFrameAccRel multiKripkeLanguage frameToKripkeLHom
    IsLambdaSaturated.of_lhom)

section FrameClassesAndForwardPreservation

variable {I : Type u} {P : Type v}

/-- The class of bundled `I`-indexed Kripke frames in universe `w` modeling `T`. -/
@[expose] def kripkeFrameTheoryClass (T : (multiFrameLanguage I).Theory) :
    Set (KripkeFrame.{u, w} I) :=
  {F : KripkeFrame.{u, w} I |
    @FirstOrder.Language.Theory.Model _ F.World (KripkeFrame.toStructure F) T}

/-- Definitional expansion of `PaperLib.MultiModal.kripkeFrameTheoryClass`. -/
lemma kripkeFrameTheoryClass_def (T : (multiFrameLanguage I).Theory) :
    (kripkeFrameTheoryClass.{u, w} T) =
      {F : KripkeFrame.{u, w} I |
        @FirstOrder.Language.Theory.Model _ F.World (KripkeFrame.toStructure F) T} := by
  rfl

/-- Membership characterization for `PaperLib.MultiModal.kripkeFrameTheoryClass`. -/
@[simp, grind =] theorem mem_kripkeFrameTheoryClass_iff
    {T : (multiFrameLanguage I).Theory} {F : KripkeFrame.{u, w} I} :
    F ∈ kripkeFrameTheoryClass T ↔
      @FirstOrder.Language.Theory.Model _ F.World (KripkeFrame.toStructure F) T := by
  exact Iff.rfl

/-- A class `C` of Kripke frames is *elementary* if `C = kripkeFrameTheoryClass T` for some `T`.
-/
@[expose] def IsElementaryKripkeClass (C : Set (KripkeFrame.{u, w} I)) : Prop :=
  ∃ T : (multiFrameLanguage I).Theory, C = kripkeFrameTheoryClass T

/-- Definitional expansion of `PaperLib.MultiModal.IsElementaryKripkeClass`. -/
lemma isElementaryKripkeClass_def (C : Set (KripkeFrame.{u, w} I)) :
    IsElementaryKripkeClass C =
      (∃ T : (multiFrameLanguage I).Theory, C = kripkeFrameTheoryClass T) := by
  rfl

/-- Characterization of `PaperLib.MultiModal.IsElementaryKripkeClass`. -/
@[grind =] theorem isElementaryKripkeClass_iff {C : Set (KripkeFrame.{u, w} I)} :
    IsElementaryKripkeClass C ↔
      ∃ T : (multiFrameLanguage I).Theory, C = kripkeFrameTheoryClass T := by
  exact Iff.rfl

/-- A class `C` of Kripke frames is *modally definable* over `P` if `C = kripkeFrameClass Δ`. -/
@[expose] def IsModallyDefinableKripkeClass (P : Type v) (C : Set (KripkeFrame.{u, w} I)) :
    Prop :=
  ∃ Δ : Set (MultiModal.Formula I P), C = kripkeFrameClass Δ

/-- Definitional expansion of `PaperLib.MultiModal.IsModallyDefinableKripkeClass`. -/
lemma isModallyDefinableKripkeClass_def (P : Type v) (C : Set (KripkeFrame.{u, w} I)) :
    IsModallyDefinableKripkeClass P C =
      (∃ Δ : Set (MultiModal.Formula I P), C = kripkeFrameClass Δ) := by
  rfl

/-- Characterization of `PaperLib.MultiModal.IsModallyDefinableKripkeClass`. -/
@[grind =] theorem isModallyDefinableKripkeClass_iff (P : Type v)
    {C : Set (KripkeFrame.{u, w} I)} :
    IsModallyDefinableKripkeClass P C ↔
      ∃ Δ : Set (MultiModal.Formula I P), C = kripkeFrameClass Δ := by
  exact Iff.rfl

/-- A class `C` is *closed under generated subframes* if upward-closed subframes remain in `C`. -/
@[expose] def IsClosedUnderGeneratedSubframes (C : Set (KripkeFrame.{u, w} I)) : Prop :=
  ∀ F ∈ C, ∀ U : Set F.World, [Nonempty U] → IsKripkeUpwardClosed F.rel U → F.induce U ∈ C

/-- Definitional expansion of `PaperLib.MultiModal.IsClosedUnderGeneratedSubframes`. -/
lemma isClosedUnderGeneratedSubframes_def (C : Set (KripkeFrame.{u, w} I)) :
    IsClosedUnderGeneratedSubframes C =
      (∀ F ∈ C, ∀ U : Set F.World, [Nonempty U] → IsKripkeUpwardClosed F.rel U →
        F.induce U ∈ C) := by
  rfl

/-- Characterization of `PaperLib.MultiModal.IsClosedUnderGeneratedSubframes`. -/
@[grind =] theorem isClosedUnderGeneratedSubframes_iff {C : Set (KripkeFrame.{u, w} I)} :
    IsClosedUnderGeneratedSubframes C ↔
      ∀ F ∈ C, ∀ U : Set F.World, [Nonempty U] → IsKripkeUpwardClosed F.rel U →
        F.induce U ∈ C := by
  exact Iff.rfl

/-- A class `C` is *closed under surjective bounded morphisms*. -/
@[expose] def IsClosedUnderSurjectiveBoundedMorphisms
    (C : Set (KripkeFrame.{u, w} I)) : Prop :=
  ∀ F₁ ∈ C, ∀ F₂ : KripkeFrame.{u, w} I, ∀ f : F₁.World → F₂.World,
    IsKripkeBoundedMorphism F₁.rel F₂.rel f → Function.Surjective f → F₂ ∈ C

/-- Definitional expansion of `PaperLib.MultiModal.IsClosedUnderSurjectiveBoundedMorphisms`. -/
lemma isClosedUnderSurjectiveBoundedMorphisms_def (C : Set (KripkeFrame.{u, w} I)) :
    IsClosedUnderSurjectiveBoundedMorphisms C =
      (∀ F₁ ∈ C, ∀ F₂ : KripkeFrame.{u, w} I, ∀ f : F₁.World → F₂.World,
        IsKripkeBoundedMorphism F₁.rel F₂.rel f → Function.Surjective f → F₂ ∈ C) := by
  rfl

/-- Characterization of `PaperLib.MultiModal.IsClosedUnderSurjectiveBoundedMorphisms`. -/
@[grind =] theorem isClosedUnderSurjectiveBoundedMorphisms_iff
    {C : Set (KripkeFrame.{u, w} I)} :
    IsClosedUnderSurjectiveBoundedMorphisms C ↔
      ∀ F₁ ∈ C, ∀ F₂ : KripkeFrame.{u, w} I, ∀ f : F₁.World → F₂.World,
        IsKripkeBoundedMorphism F₁.rel F₂.rel f → Function.Surjective f → F₂ ∈ C := by
  exact Iff.rfl

/-- A class `C` is *closed under disjoint unions* if `KripkeFrame.sigma F ∈ C` for nonempty `J`. -/
@[expose] def IsClosedUnderDisjointUnions (C : Set (KripkeFrame.{u, w} I)) : Prop :=
  ∀ {J : Type w} [Nonempty J] (F : J → KripkeFrame.{u, w} I),
    (∀ j, F j ∈ C) → KripkeFrame.sigma F ∈ C

/-- Definitional expansion of `PaperLib.MultiModal.IsClosedUnderDisjointUnions`. -/
lemma isClosedUnderDisjointUnions_def (C : Set (KripkeFrame.{u, w} I)) :
    IsClosedUnderDisjointUnions C =
      (∀ {J : Type w} [Nonempty J] (F : J → KripkeFrame.{u, w} I),
        (∀ j, F j ∈ C) → KripkeFrame.sigma F ∈ C) := by
  rfl

/-- Characterization of `PaperLib.MultiModal.IsClosedUnderDisjointUnions`. -/
@[grind =] theorem isClosedUnderDisjointUnions_iff {C : Set (KripkeFrame.{u, w} I)} :
    IsClosedUnderDisjointUnions C ↔
      ∀ {J : Type w} [Nonempty J] (F : J → KripkeFrame.{u, w} I),
        (∀ j, F j ∈ C) → KripkeFrame.sigma F ∈ C := by
  exact Iff.rfl

/-- A class `C` *reflects ultrafilter extensions* if `F ∈ C` whenever `F.ultrafilterExtension ∈ C`.
-/
@[expose] def ReflectsUltrafilterExtensions (C : Set (KripkeFrame.{u, w} I)) : Prop :=
  ∀ F : KripkeFrame.{u, w} I, F.ultrafilterExtension ∈ C → F ∈ C

/-- Definitional expansion of `PaperLib.MultiModal.ReflectsUltrafilterExtensions`. -/
lemma reflectsUltrafilterExtensions_def (C : Set (KripkeFrame.{u, w} I)) :
    ReflectsUltrafilterExtensions C =
      (∀ F : KripkeFrame.{u, w} I, F.ultrafilterExtension ∈ C → F ∈ C) := by
  rfl

/-- Characterization of `PaperLib.MultiModal.ReflectsUltrafilterExtensions`. -/
@[grind =] theorem reflectsUltrafilterExtensions_iff {C : Set (KripkeFrame.{u, w} I)} :
    ReflectsUltrafilterExtensions C ↔
      ∀ F : KripkeFrame.{u, w} I, F.ultrafilterExtension ∈ C → F ∈ C := by
  exact Iff.rfl

/-- Every modally definable Kripke frame class is closed under generated subframes. -/
theorem isClosedUnderGeneratedSubframes_kripkeFrameClass (Δ : Set (MultiModal.Formula I P)) :
    IsClosedUnderGeneratedSubframes (kripkeFrameClass.{u, v, w} Δ) :=
  fun F hF _ _ hU ↦ hF.trans (F.logic_subset_logic_induce hU)

/-- Every modally definable Kripke frame class is closed under surjective bounded morphisms. -/
theorem isClosedUnderSurjectiveBoundedMorphisms_kripkeFrameClass
    (Δ : Set (MultiModal.Formula I P)) :
    IsClosedUnderSurjectiveBoundedMorphisms (kripkeFrameClass.{u, v, w} Δ) :=
  fun _ hF₁ _ _ hbm hsurj ↦ hF₁.trans (hbm.logic_subset_of_surjective hsurj)

/-- Every modally definable Kripke frame class is closed under disjoint unions. -/
theorem isClosedUnderDisjointUnions_kripkeFrameClass (Δ : Set (MultiModal.Formula I P)) :
    IsClosedUnderDisjointUnions (kripkeFrameClass.{u, v, w} Δ) := by
  intro J _ F hF
  rw [mem_kripkeFrameClass_iff, KripkeFrame.logic_sigma_eq_iInter]
  exact Set.subset_iInter fun j ↦ hF j

/-- Every modally definable Kripke frame class reflects ultrafilter extensions. -/
theorem reflectsUltrafilterExtensions_kripkeFrameClass (Δ : Set (MultiModal.Formula I P)) :
    ReflectsUltrafilterExtensions (kripkeFrameClass.{u, v, w} Δ) :=
  fun F hF ↦ hF.trans F.logic_ultrafilterExtension_subset

end FrameClassesAndForwardPreservation

section GoldblattThomason

private def varsOf {I : Type u} {P : Type v} [DecidableEq P] :
    MultiModal.Formula I P → Finset P
  | .bot => ∅
  | .var p => {p}
  | .neg φ => varsOf φ
  | .and φ ψ => varsOf φ ∪ varsOf ψ
  | .box _ φ => varsOf φ

private lemma kripkeTruthSet_congr_of_varsOf {I : Type u} {P : Type v} {W : Type w}
    [DecidableEq P] {R : I → SetRel W W} {V₁ V₂ : P → Set W} {φ : MultiModal.Formula I P}
    (h : ∀ p ∈ varsOf φ, V₁ p = V₂ p) :
    φ.kripkeTruthSet R V₁ = φ.kripkeTruthSet R V₂ := by
  induction φ with
  | bot => rfl
  | var p => exact h p (Finset.mem_singleton_self p)
  | neg ψ ih =>
    rw [Formula.kripkeTruthSet_def, Formula.kripkeTruthSet_def]
    dsimp only; rw [ih h]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [Formula.kripkeTruthSet_def, Formula.kripkeTruthSet_def]
    dsimp only
    rw [ih₁ fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]
  | box i ψ ih =>
    rw [Formula.kripkeTruthSet_def, Formula.kripkeTruthSet_def]
    dsimp only; rw [ih h]

private lemma kripkeSatisfies_congr_of_varsOf {I : Type u} {P : Type v} {W : Type w}
    [DecidableEq P] {R : I → SetRel W W} {V₁ V₂ : P → Set W} {w : W}
    {φ : MultiModal.Formula I P} (h : ∀ p ∈ varsOf φ, V₁ p = V₂ p) :
    φ.KripkeSatisfies R V₁ w ↔ φ.KripkeSatisfies R V₂ w := by
  simp only [Formula.kripkeSatisfies_def, kripkeTruthSet_congr_of_varsOf h]

private lemma conjList_kripkeTruthSet_mem_ultrafilter {I : Type u} {P : Type v} {W : Type w}
    {R : I → SetRel W W} {V : P → Set W} (f : Ultrafilter W) :
    ∀ l : List (MultiModal.Formula I P), (∀ φ ∈ l, φ.kripkeTruthSet R V ∈ f) →
      (Formula.conjList l).kripkeTruthSet R V ∈ f
  | [], _ => by simp only [Formula.conjList, Formula.kripkeTruthSet_top]; exact Filter.univ_mem
  | φ :: tl, h => by
    rw [Formula.conjList_cons, Formula.kripkeTruthSet_def]
    dsimp only
    exact Filter.inter_mem (h φ List.mem_cons_self)
      (conjList_kripkeTruthSet_mem_ultrafilter f tl fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))

private def boxSeq {I : Type u} {P : Type v} :
    List I → MultiModal.Formula I P → MultiModal.Formula I P
  | [], φ => φ
  | i :: l, φ => Formula.box i (boxSeq l φ)

private lemma boxSeq_kripkeTruthSet_eq_univ {I : Type u} {P : Type v} {W : Type w}
    {R : I → SetRel W W} {V : P → Set W} {θ : MultiModal.Formula I P}
    (hθ : θ.kripkeTruthSet R V = Set.univ) :
    ∀ l : List I, (boxSeq l θ).kripkeTruthSet R V = Set.univ
  | [] => hθ
  | i :: l => by
    have ih := boxSeq_kripkeTruthSet_eq_univ hθ l
    ext w; simp [boxSeq, ih]

private lemma boxSeq_kripkeSatisfies_of_reflTransGen {I : Type u} {P : Type v} {W : Type w}
    {R : I → SetRel W W} {V : P → Set W} {θ : MultiModal.Formula I P} {a b : W}
    (h : Relation.ReflTransGen (fun u v : W ↦ ∃ i : I, (u, v) ∈ R i) a b)
    (ha : ∀ l : List I, (boxSeq l θ).KripkeSatisfies R V a) :
    ∀ l : List I, (boxSeq l θ).KripkeSatisfies R V b := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih =>
    intro l; obtain ⟨i, hbc⟩ := hstep
    exact Formula.kripkeSatisfies_box.mp (ih (i :: l)) _ hbc

private lemma exists_mem_conjList_truthSet_of_var_list {I : Type u} {W : Type w}
    (g : Ultrafilter W) :
    ∀ l : List (MultiModal.Formula I (Set W)),
      (∀ φ ∈ l, ∃ A : Set W, A ∈ g ∧ φ = Formula.var A) →
      ∃ B : Set W, B ∈ g ∧
        ∀ {W' : Type*} (R' : I → SetRel W' W') (V' : Set W → Set W') (w : W'),
          (∀ A B : Set W, A ⊆ B → w ∈ V' A → w ∈ V' B) →
          w ∈ V' B → (Formula.conjList l).KripkeSatisfies R' V' w
  | [], _ =>
    ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ _ ↦ Formula.kripkeSatisfies_top.mpr trivial⟩
  | φ :: tl, h => by
    obtain ⟨A, hAg, rfl⟩ := h φ List.mem_cons_self
    obtain ⟨B, hBg, hB⟩ :=
      exists_mem_conjList_truthSet_of_var_list g tl fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ)
    refine ⟨A ∩ B, Filter.inter_mem hAg hBg, fun R' V' w hsub hw ↦ ?_⟩
    rw [Formula.conjList_cons, Formula.kripkeSatisfies_and]
    exact ⟨hsub (A ∩ B) A Set.inter_subset_left hw,
      hB R' V' w hsub (hsub (A ∩ B) B Set.inter_subset_right hw)⟩

/-- **Goldblatt–Thomason Theorem**: For any elementary class `C` of `I`-indexed Kripke frames in
universe `max u w` and any infinite propositional-variable type `P`, `C` is modally definable over
`P` iff `C` is closed under generated subframes, surjective bounded morphisms, arbitrary disjoint
unions, and reflection of ultrafilter extensions. -/
theorem goldblatt_thomason {I : Type u} {P : Type v} [Infinite P]
    {C : Set (KripkeFrame.{u, max u w} I)} (hC : IsElementaryKripkeClass C) :
    IsModallyDefinableKripkeClass P C ↔
      IsClosedUnderGeneratedSubframes C ∧
      IsClosedUnderSurjectiveBoundedMorphisms C ∧
      IsClosedUnderDisjointUnions C ∧
      ReflectsUltrafilterExtensions C := by
  classical
  refine ⟨fun ⟨Δ, hΔ⟩ ↦ ?_, fun ⟨hgen, hbm, hsig, hue⟩ ↦ ?_⟩
  · subst hΔ
    exact ⟨isClosedUnderGeneratedSubframes_kripkeFrameClass Δ,
      isClosedUnderSurjectiveBoundedMorphisms_kripkeFrameClass Δ,
      isClosedUnderDisjointUnions_kripkeFrameClass Δ,
      reflectsUltrafilterExtensions_kripkeFrameClass Δ⟩
  · obtain ⟨T, rfl⟩ := hC
    refine ⟨(kripkeClassLogic.{u, v, max u w} (kripkeFrameTheoryClass T) :
        Set (MultiModal.Formula I P)), ?_⟩
    refine Set.Subset.antisymm (fun F hF φ hφ ↦ hφ F hF) fun F hF ↦ ?_
    let K : Type (max u w) := Set F.World
    let V₀ : K → Set F.World := id
    let L_K := multiKripkeLanguage I K
    let L_f := L_K[[Unit]]
    let T_base : L_f.Theory :=
      (L_K.lhomWithConstants Unit).onTheory ((frameToKripkeLHom I K).onTheory T)
    have hsat_f : ∀ f : Ultrafilter F.World,
        ∃ (M_f : Type (max u w)) (sM_f : L_f.Structure M_f) (_ : Nonempty M_f),
          @Theory.Model L_f M_f sM_f
            (T_base ∪ (fun φ : MultiModal.Formula I K ↦
              FirstOrder.Language.Formula.equivSentence (Formula.standardTranslation () φ)) ''
                {φ : MultiModal.Formula I K | φ.kripkeTruthSet F.rel V₀ ∈ f}) ∧
          @IsLambdaSaturated L_f M_f sM_f ℵ₁ := by
      intro f
      let Γ_f : Set (MultiModal.Formula I K) :=
        {φ : MultiModal.Formula I K | φ.kripkeTruthSet F.rel V₀ ∈ f}
      let S_f : L_f.Theory :=
        (fun φ : MultiModal.Formula I K ↦
          FirstOrder.Language.Formula.equivSentence (Formula.standardTranslation () φ)) '' Γ_f
      let T_f : L_f.Theory := T_base ∪ S_f
      have hfin_f : T_f.IsFinitelySatisfiable := by
        intro T₀ hT₀
        let s₀ : Finset L_f.Sentence := T₀.filter (fun σ ↦ σ ∈ S_f)
        have hex_pick : ∀ σ : {σ : L_f.Sentence // σ ∈ s₀},
            ∃ φ : MultiModal.Formula I K, φ ∈ Γ_f ∧
              FirstOrder.Language.Formula.equivSentence
                (Formula.standardTranslation () φ) = σ.1 := by
          rintro ⟨σ, hσ⟩; exact (Finset.mem_filter.mp hσ).2
        choose pick hpick_mem hpick_eq using hex_pick
        let fs : List (MultiModal.Formula I K) := s₀.attach.toList.map pick
        let ψ : MultiModal.Formula I K := Formula.conjList fs
        have hψ_f : ψ.kripkeTruthSet F.rel V₀ ∈ f := by
          refine conjList_kripkeTruthSet_mem_ultrafilter f fs fun φ hφ ↦ ?_
          rcases List.mem_map.mp hφ with ⟨σ, _, rfl⟩; exact hpick_mem σ
        obtain ⟨w₀, hw₀⟩ := Ultrafilter.nonempty_of_mem hψ_f
        let eVars : ↥(varsOf ψ) ≃ Fin (Fintype.card ↥(varsOf ψ)) := Fintype.equivFin _
        let ι : ↥(varsOf ψ) → P := fun k ↦ Infinite.natEmbedding P (eVars k).val
        have hι_inj : Function.Injective ι :=
          (Infinite.natEmbedding P).injective.comp (Fin.val_injective.comp eVars.injective)
        let p₀ : P := Infinite.natEmbedding P 0
        let σ_sub : K → MultiModal.Formula I P := fun k ↦
          if hk : k ∈ varsOf ψ then .var (ι ⟨k, hk⟩) else .var p₀
        let V_F : P → Set F.World := fun p ↦
          if h : ∃ k : ↥(varsOf ψ), ι k = p then V₀ h.choose.1 else ∅
        have hV_F : ∀ k ∈ varsOf ψ, (σ_sub k).kripkeTruthSet F.rel V_F = V₀ k := by
          intro k hk
          simp only [σ_sub, hk, ↓reduceDIte]
          rw [Formula.kripkeTruthSet_def]
          dsimp only [V_F]
          split_ifs with hex
          · exact congrArg (fun z : ↥(varsOf ψ) ↦ V₀ z.1) (hι_inj hex.choose_spec)
          · exfalso; exact hex ⟨⟨k, hk⟩, rfl⟩
        have hsat_subF : (ψ.subst σ_sub).KripkeSatisfies F.rel V_F w₀ := by
          rw [Formula.kripkeSatisfies_subst]
          exact (kripkeSatisfies_congr_of_varsOf hV_F).mpr hw₀
        have hnot_mem : (ψ.subst σ_sub).neg ∉
            (kripkeClassLogic (kripkeFrameTheoryClass T) :
              Set (MultiModal.Formula I P)) := fun hmem ↦
          (Formula.kripkeSatisfies_neg.mp ((hF hmem) V_F w₀)) hsat_subF
        simp only [mem_kripkeClassLogic_iff, not_forall] at hnot_mem
        obtain ⟨G, hGT, hnot_val⟩ := hnot_mem
        simp only [Formula.kripkeValidOnFrame_iff, Formula.kripkeSatisfies_neg, not_forall,
          Classical.not_not] at hnot_val
        obtain ⟨V_G, x₀, hx₀⟩ := hnot_val
        let V'_G : K → Set G.World := fun k ↦ (σ_sub k).kripkeTruthSet G.rel V_G
        have hψ_G : ψ.KripkeSatisfies G.rel V'_G x₀ := Formula.kripkeSatisfies_subst.mp hx₀
        let _ : L_K.Structure G.World := toKripkeStructure G.rel V'_G
        let _ : (constantsOn Unit).Structure G.World := constantsOn.structure (fun _ ↦ x₀)
        have hG_exp : @LHom.IsExpansionOn _ _ (frameToKripkeLHom I K) G.World
            (KripkeFrame.toStructure G) (toKripkeStructure G.rel V'_G) :=
          frameToKripkeLHom_isExpansionOn G.rel V'_G
        have hG_base : G.World ⊨ T_base := by
          have hT_G : @Theory.Model _ G.World (KripkeFrame.toStructure G) T :=
            mem_kripkeFrameTheoryClass_iff.mp hGT
          rw [LHom.onTheory_model]
          exact (@LHom.onTheory_model (multiFrameLanguage I) L_K G.World
            (KripkeFrame.toStructure G) (toKripkeStructure G.rel V'_G)
            (frameToKripkeLHom I K) hG_exp T).mpr hT_G
        have hG_T₀ : G.World ⊨ (T₀ : L_f.Theory) := by
          rw [Theory.model_iff]
          intro σ hσ
          rcases hT₀ hσ with hbase | hsf
          · exact Theory.realize_sentence_of_mem T_base hbase
          · have hσ_s₀ : σ ∈ s₀ := Finset.mem_filter.mpr ⟨hσ, hsf⟩
            have hpick_fs : pick ⟨σ, hσ_s₀⟩ ∈ fs :=
              List.mem_map.mpr
                ⟨⟨σ, hσ_s₀⟩, Finset.mem_toList.mpr (Finset.mem_attach s₀ _), rfl⟩
            have hφ_sat : (pick ⟨σ, hσ_s₀⟩).KripkeSatisfies G.rel V'_G x₀ :=
              Formula.kripkeSatisfies_conjList.mp hψ_G _ hpick_fs
            have hσ_eq : FirstOrder.Language.Formula.equivSentence
                (Formula.standardTranslation () (pick ⟨σ, hσ_s₀⟩)) = σ :=
              hpick_eq ⟨σ, hσ_s₀⟩
            rw [← hσ_eq, FirstOrder.Language.Formula.realize_equivSentence]
            exact (Formula.kripkeSatisfies_iff_realize_standardTranslation_unit
              G.rel V'_G x₀ _).mp hφ_sat
        exact @Theory.Model.isSatisfiable L_f (T₀ : L_f.Theory) G.World G.nonempty _ hG_T₀
      obtain ⟨M_f, sM_f, hne_f, hmod_f, _, hsat_f⟩ :=
        (Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
          hfin_f).exists_model_isLambdaSaturated_succ_card
      exact ⟨M_f, sM_f, hne_f, hmod_f, hsat_f⟩
    choose M_f sM_f hne_f hmod_f hsat_f using hsat_f
    let sK_f : ∀ f : Ultrafilter F.World, L_K.Structure (M_f f) :=
      fun f ↦ @LHom.reduct L_K L_f (L_K.lhomWithConstants Unit) (M_f f) (sM_f f)
    let R_f : ∀ f : Ultrafilter F.World, I → SetRel (M_f f) (M_f f) :=
      fun f ↦ (ofKripkeStructure (sK_f f)).1
    let V_f : ∀ f : Ultrafilter F.World, K → Set (M_f f) :=
      fun f ↦ (ofKripkeStructure (sK_f f)).2
    let x_f : ∀ f : Ultrafilter F.World, M_f f :=
      fun f ↦ @FirstOrder.Language.constantMap L_f (M_f f) (sM_f f) (L_K.con ())
    let G : Ultrafilter F.World → KripkeFrame.{u, max u w} I :=
      fun f ↦ { World := M_f f, nonempty := hne_f f, rel := R_f f }
    have hG_mem : ∀ f : Ultrafilter F.World, G f ∈ kripkeFrameTheoryClass T := by
      intro f
      rw [mem_kripkeFrameTheoryClass_iff]
      let _ : L_f.Structure (M_f f) := sM_f f
      let _ : L_K.Structure (M_f f) := sK_f f
      have h_mod_base : M_f f ⊨ T_base := (hmod_f f).mono Set.subset_union_left
      have h_mod_T_sK :
          @Theory.Model L_K (M_f f) (sK_f f) ((frameToKripkeLHom I K).onTheory T) :=
        (@LHom.onTheory_model L_K L_f (M_f f) (sK_f f) (sM_f f) (L_K.lhomWithConstants Unit)
          ((L_K.lhomWithConstants Unit).isExpansionOn_reduct _)
          ((frameToKripkeLHom I K).onTheory T)).mp h_mod_base
      have hsK_eq : toKripkeStructure (R_f f) (V_f f) = sK_f f :=
        toKripkeStructure_ofKripkeStructure (sK_f f)
      rw [← hsK_eq] at h_mod_T_sK
      exact (@LHom.onTheory_model (multiFrameLanguage I) L_K (M_f f)
        (KripkeFrame.toStructure (G f)) (toKripkeStructure (R_f f) (V_f f))
        (frameToKripkeLHom I K) (frameToKripkeLHom_isExpansionOn (R_f f) (V_f f)) T).mp
        h_mod_T_sK
    have hsat_RV : ∀ f : Ultrafilter F.World, IsKripkeModallySaturated (R_f f) (V_f f) := by
      intro f
      let _ : L_f.Structure (M_f f) := sM_f f
      let _ : L_K.Structure (M_f f) := sK_f f
      have h_exp := (L_K.lhomWithConstants Unit).isExpansionOn_reduct (M_f f)
      have hsat_sK : L_K.IsLambdaSaturated (M_f f) ℵ₀ :=
        (@IsLambdaSaturated.of_lhom L_K L_f (M_f f) (sK_f f) (sM_f f)
          (L_K.lhomWithConstants Unit) h_exp ℵ₁ (hsat_f f)).mono
          Cardinal.aleph0_lt_aleph_one.le
      have hsK_eq : toKripkeStructure (R_f f) (V_f f) = sK_f f :=
        toKripkeStructure_ofKripkeStructure (sK_f f)
      exact IsKripkeModallySaturated.of_isLambdaSaturated_aleph0 (hsK_eq ▸ hsat_sK)
    have hxf_sat : ∀ (f : Ultrafilter F.World) (φ : MultiModal.Formula I K),
        φ.kripkeTruthSet F.rel V₀ ∈ f → φ.KripkeSatisfies (R_f f) (V_f f) (x_f f) := by
      intro f φ hφ
      let _ : L_f.Structure (M_f f) := sM_f f
      let _ : L_K.Structure (M_f f) := sK_f f
      let S_f : L_f.Theory :=
        (fun ψ : MultiModal.Formula I K ↦ FirstOrder.Language.Formula.equivSentence
          (Formula.standardTranslation () ψ)) ''
            {ψ : MultiModal.Formula I K | ψ.kripkeTruthSet F.rel V₀ ∈ f}
      have h_mod_S : M_f f ⊨ S_f := (hmod_f f).mono Set.subset_union_right
      have h_real : M_f f ⊨
          FirstOrder.Language.Formula.equivSentence (Formula.standardTranslation () φ) :=
        Theory.realize_sentence_of_mem S_f ⟨φ, hφ, rfl⟩
      rw [FirstOrder.Language.Formula.realize_equivSentence] at h_real
      have hsK_eq : toKripkeStructure (R_f f) (V_f f) = sK_f f :=
        toKripkeStructure_ofKripkeStructure (sK_f f)
      change @FirstOrder.Language.Formula.Realize L_K (M_f f) (sK_f f) Unit
        (Formula.standardTranslation () φ) (fun _ ↦ x_f f) at h_real
      rw [← hsK_eq] at h_real
      exact (Formula.kripkeSatisfies_iff_realize_standardTranslation_unit
        (R_f f) (V_f f) (x_f f) φ).mpr h_real
    have hne_Uf : Nonempty (Ultrafilter F.World) := F.nonempty.map pure
    let M : KripkeFrame.{u, max u w} I := KripkeFrame.sigma G
    have hM_mem : M ∈ kripkeFrameTheoryClass T := hsig G hG_mem
    let V_M : K → Set M.World := sigmaVal V_f
    have hM_sat : IsKripkeModallySaturated M.rel V_M := IsKripkeModallySaturated.sigma hsat_RV
    let step : M.World → M.World → Prop := fun u v ↦ ∃ i : I, (u, v) ∈ M.rel i
    let U : Set M.World :=
      {u : M.World | ∃ f : Ultrafilter F.World, Relation.ReflTransGen step ⟨f, x_f f⟩ u}
    have hU_ne : Nonempty U := by
      let f₀ : Ultrafilter F.World := Classical.arbitrary (Ultrafilter F.World)
      exact ⟨⟨⟨f₀, x_f f₀⟩, f₀, Relation.ReflTransGen.refl⟩⟩
    have hU_closed : IsKripkeUpwardClosed M.rel U := by
      rw [isKripkeUpwardClosed_iff]
      rintro i u v ⟨f, hfu⟩ huv
      exact ⟨f, Relation.ReflTransGen.tail hfu ⟨i, huv⟩⟩
    let M' : KripkeFrame.{u, max u w} I := M.induce U
    have hM'_mem : M' ∈ kripkeFrameTheoryClass T := hgen M hM_mem U hU_closed
    let V_M' : K → Set M'.World := restrictVal U V_M
    have hM'_sat : IsKripkeModallySaturated M'.rel V_M' :=
      IsKripkeModallySaturated.induce hU_closed hM_sat
    have h_univ : ∀ (θ : MultiModal.Formula I K), θ.kripkeTruthSet F.rel V₀ = Set.univ →
        ∀ u : M'.World, θ.KripkeSatisfies M'.rel V_M' u := by
      intro θ hθ ⟨u, f, hfu⟩
      have hfa : ∀ l : List I, (boxSeq l θ).KripkeSatisfies M.rel V_M ⟨f, x_f f⟩ := fun l ↦
        (Formula.kripkeSatisfies_sigmaRel_iff R_f V_f f (x_f f) (boxSeq l θ)).mpr
          (hxf_sat f (boxSeq l θ)
            (by rw [boxSeq_kripkeTruthSet_eq_univ hθ l]; exact Filter.univ_mem))
      exact (hU_closed.satisfies_induceRel_iff V_M ⟨u, f, hfu⟩ θ).mpr
        (boxSeq_kripkeSatisfies_of_reflTransGen hfu hfa [])
    let filterOf : M'.World → Filter F.World := fun u ↦
      { sets := {A : Set F.World | u ∈ V_M' A}
        univ_sets := by
          rw [Set.mem_ofPred_eq]
          exact Formula.kripkeSatisfies_var.mp
            (h_univ (Formula.var Set.univ) (by simp [V₀]) u)
        sets_of_superset := fun {A B} hA hAB ↦ by
          have h := h_univ ((Formula.var A).imp (.var B)) (by
            rw [← Formula.kripkeValidInModel_iff_truthSet_eq_univ,
              Formula.kripkeValidInModel_iff]
            intro w
            rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var,
              Formula.kripkeSatisfies_var]
            exact fun hw ↦ hAB hw) u
          rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var,
            Formula.kripkeSatisfies_var] at h
          exact h hA
        inter_sets := fun {A B} hA hB ↦ by
          have h := h_univ (((Formula.var A).and (.var B)).imp (.var (A ∩ B))) (by
            ext w; by_cases hwA : w ∈ A <;> by_cases hwB : w ∈ B <;> simp [V₀, hwA, hwB]) u
          rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and,
            Formula.kripkeSatisfies_var, Formula.kripkeSatisfies_var,
            Formula.kripkeSatisfies_var] at h
          exact h ⟨hA, hB⟩ }
    let π : M'.World → Ultrafilter F.World := fun u ↦
      Ultrafilter.ofComplNotMemIff (filterOf u) fun A ↦ by
        have h := h_univ ((Formula.var Aᶜ).iff (Formula.var A).neg)
          (by ext w; simp [V₀]) u
        rw [Formula.kripkeSatisfies_iff, Formula.kripkeSatisfies_neg,
          Formula.kripkeSatisfies_var, Formula.kripkeSatisfies_var] at h
        change u ∉ V_M' Aᶜ ↔ u ∈ V_M' A
        exact (iff_not_comm.mp h).symm
    have hπ_mem : ∀ (u : M'.World) (A : Set F.World), A ∈ π u ↔ u ∈ V_M' A :=
      fun _ _ ↦ Iff.rfl
    have hπ_surj : Function.Surjective π := by
      intro f
      let u₀ : M'.World := ⟨⟨f, x_f f⟩, f, Relation.ReflTransGen.refl⟩
      refine ⟨u₀, Ultrafilter.eq_of_le fun A hA ↦ ?_⟩
      rw [Ultrafilter.mem_coe, hπ_mem]
      have hsat := hxf_sat f (.var A) (by simpa [V₀] using hA)
      have hsat' :=
        (Formula.kripkeSatisfies_sigmaRel_iff R_f V_f f (x_f f) (.var A)).mpr hsat
      exact (hU_closed.satisfies_induceRel_iff V_M u₀ (.var A)).mpr hsat'
    have hπ_bm : IsKripkeBoundedMorphism M'.rel F.ultrafilterExtension.rel π := by
      change IsKripkeBoundedMorphism M'.rel (ultrafilterRel F.rel) π
      refine ⟨fun i u v huv ↦ ?_, fun i u g hug ↦ ?_⟩
      · rw [mem_ultrafilterRel_iff]
        intro A hAv
        rw [hπ_mem] at hAv ⊢
        have hdia : (Formula.dia i (.var A)).KripkeSatisfies M'.rel V_M' u :=
          Formula.kripkeSatisfies_dia.mpr ⟨v, huv, hAv⟩
        have heq :=
          h_univ ((Formula.dia i (.var A)).imp (.var ((F.rel i).preimage A))) (by
            rw [← Formula.kripkeValidInModel_iff_truthSet_eq_univ,
              Formula.kripkeValidInModel_iff]
            intro w
            simp only [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_dia,
              Formula.kripkeSatisfies_var, SetRel.mem_preimage, V₀, id_eq]
            rintro ⟨x, h1, h2⟩; exact ⟨x, h2, h1⟩) u
        rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var] at heq
        exact heq hdia
      · rw [mem_ultrafilterRel_iff] at hug
        let Δ_g : Set (MultiModal.Formula I K) := {φ | ∃ A ∈ g, φ = Formula.var A}
        have hfin_g :
            Formula.KripkeFinitelySatisfiableIn M'.rel V_M' {v | (u, v) ∈ M'.rel i} Δ_g := by
          rw [Formula.kripkeFinitelySatisfiableIn_iff]
          intro s hs
          obtain ⟨B, hBg, hB⟩ := exists_mem_conjList_truthSet_of_var_list g s.toList
            fun φ hφ ↦ hs (Finset.mem_toList.mp hφ)
          have hpre : (F.rel i).preimage B ∈ π u := hug B hBg
          rw [hπ_mem] at hpre
          have heq := h_univ
            ((Formula.var ((F.rel i).preimage B)).imp (Formula.dia i (.var B))) (by
              rw [← Formula.kripkeValidInModel_iff_truthSet_eq_univ,
                Formula.kripkeValidInModel_iff]
              intro w
              simp only [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var,
                Formula.kripkeSatisfies_dia, SetRel.mem_preimage, V₀, id_eq]
              rintro ⟨x, h1, h2⟩; exact ⟨x, h2, h1⟩) u
          rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var] at heq
          obtain ⟨v, huv, hvB⟩ := Formula.kripkeSatisfies_dia.mp (heq hpre)
          have hsub_v : ∀ A₁ A₂ : Set F.World, A₁ ⊆ A₂ → v ∈ V_M' A₁ → v ∈ V_M' A₂ :=
            fun A₁ A₂ hsub hA₁ ↦ (π v).sets_of_superset hA₁ hsub
          rw [Formula.kripkeSatisfiableIn_iff]
          exact ⟨v, huv, fun φ hφ ↦
            Formula.kripkeSatisfies_conjList.mp (hB M'.rel V_M' v hsub_v hvB)
              φ (Finset.mem_toList.mpr hφ)⟩
        obtain ⟨v, hv_succ, hv_sat⟩ :=
          Formula.kripkeSatisfiableIn_iff.mp
            ((isKripkeModallySaturated_iff.mp hM'_sat) i u Δ_g hfin_g)
        refine ⟨v, hv_succ, Ultrafilter.eq_of_le fun A hA ↦ ?_⟩
        rw [Ultrafilter.mem_coe, hπ_mem]
        exact hv_sat (.var A) ⟨A, hA, rfl⟩
    exact hue F (hbm M' hM'_mem F.ultrafilterExtension π hπ_bm hπ_surj)

/-- Non-vacuity and sharpness witness for `PaperLib.MultiModal.goldblatt_thomason`:
1. Reflexive unimodal frames form an elementary class defined modally by
   `{Formula.axiomT () (.var 0)}` and containing the nontrivial frame $(\mathbb{Z}, \le)$.
2. Irreflexive unimodal frames form an elementary class containing $(\mathbb{Z}, \mathrm{succ})$,
   yet fail closure under surjective bounded morphisms and hence are not modally definable. -/
theorem exists_nontrivial_goldblatt_thomason :
    let C₁ : Set (KripkeFrame.{0, 0} Unit) := {F | ∀ x : F.World, (x, x) ∈ F.rel ()}
    let C₂ : Set (KripkeFrame.{0, 0} Unit) := {F | ∀ x : F.World, (x, x) ∉ F.rel ()}
    IsElementaryKripkeClass C₁ ∧
    C₁ = kripkeFrameClass ({Formula.axiomT () (.var 0)} : Set (MultiModal.Formula Unit ℕ)) ∧
    IsModallyDefinableKripkeClass ℕ C₁ ∧
    (∃ F ∈ C₁, Nontrivial F.World) ∧
    IsElementaryKripkeClass C₂ ∧
    (∃ F ∈ C₂, Nontrivial F.World) ∧
    ¬ IsClosedUnderSurjectiveBoundedMorphisms C₂ ∧
    ¬ IsModallyDefinableKripkeClass ℕ C₂ := by
  let C₁ : Set (KripkeFrame.{0, 0} Unit) := {F | ∀ x : F.World, (x, x) ∈ F.rel ()}
  let C₂ : Set (KripkeFrame.{0, 0} Unit) := {F | ∀ x : F.World, (x, x) ∉ F.rel ()}
  have hElem₁ : IsElementaryKripkeClass C₁ := by
    refine ⟨{(multiFrameAccRel ()).reflexive}, Set.ext fun F ↦ ?_⟩
    rw [mem_kripkeFrameTheoryClass_iff]
    let _ := KripkeFrame.toStructure F
    rw [Theory.model_singleton_iff, Relations.realize_reflexive]
    exact ⟨fun h ↦ ⟨h⟩, fun h x ↦ h.refl x⟩
  have hMod₁ :
      C₁ = kripkeFrameClass ({Formula.axiomT () (.var 0)} : Set (MultiModal.Formula Unit ℕ)) := by
    ext F
    simp only [C₁, Set.mem_ofPred_eq, mem_kripkeFrameClass_iff, Set.singleton_subset_iff,
      KripkeFrame.mem_logic_iff, Formula.kripkeValidOnFrame_axiomT_iff]
  have hElem₂ : IsElementaryKripkeClass C₂ := by
    refine ⟨{(multiFrameAccRel ()).irreflexive}, Set.ext fun F ↦ ?_⟩
    rw [mem_kripkeFrameTheoryClass_iff]
    let _ := KripkeFrame.toStructure F
    rw [Theory.model_singleton_iff, Relations.realize_irreflexive]
    exact ⟨fun h ↦ ⟨h⟩, fun h x ↦ h.irrefl x⟩
  let F_le : KripkeFrame.{0, 0} Unit :=
    { World := ℤ, nonempty := ⟨0⟩, rel := fun _ ↦ {p : ℤ × ℤ | p.1 ≤ p.2} }
  let F_succ : KripkeFrame.{0, 0} Unit :=
    { World := ℤ, nonempty := ⟨0⟩, rel := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1} }
  let F_unit : KripkeFrame.{0, 0} Unit :=
    { World := Unit, nonempty := ⟨()⟩, rel := fun _ ↦ Set.univ }
  have hbm_succ : IsKripkeBoundedMorphism F_succ.rel F_unit.rel (fun _ : ℤ ↦ ()) :=
    ⟨fun _ _ _ _ ↦ trivial, fun _ z _ _ ↦ ⟨z + 1, rfl, rfl⟩⟩
  have hnot_bm : ¬ IsClosedUnderSurjectiveBoundedMorphisms C₂ := fun hcl ↦ by
    have hF_succ : F_succ ∈ C₂ := fun z hz ↦ by simp [F_succ] at hz
    exact hcl F_succ hF_succ F_unit (fun _ ↦ ()) hbm_succ (fun () ↦ ⟨0, rfl⟩) () trivial
  have hnot_mod : ¬ IsModallyDefinableKripkeClass ℕ C₂ := fun hmod ↦
    hnot_bm ((goldblatt_thomason hElem₂).mp hmod).2.1
  exact ⟨hElem₁, hMod₁, ⟨_, hMod₁⟩, ⟨F_le, fun z ↦ le_refl z, inferInstance⟩,
    hElem₂, ⟨F_succ, fun z hz ↦ by simp [F_succ] at hz, inferInstance⟩, hnot_bm, hnot_mod⟩

end GoldblattThomason

end PaperLib.MultiModal
