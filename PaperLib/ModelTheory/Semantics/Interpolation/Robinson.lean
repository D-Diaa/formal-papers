/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Infinitary.Infinite
public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Interpolation.PCClass
public import TauCeti.ModelTheory.Scott.Sentence

import TauCeti.ModelTheory.Interpolation.Craig
import TauCeti.ModelTheory.Interpolation.Malitz
import TauCeti.ModelTheory.Order
import TauCeti.ModelTheory.Scott.Isomorphism

/-!
# Robinson's Joint Consistency Theorem and Malitz's Interpolation Duals for `L_{ω₁ω}`

This module develops completeness of `L_{ω₁ω}` theories, Robinson's joint consistency and
amalgamation theorems for countable `L_{ω₁ω}` theories over arbitrary base theories,
countable-theory and existential dual forms of Malitz's interpolation theorem with universal
projective-class separation, embedding preservation up to `L_{ω₁ω}` logical equivalence, and
concrete examples on `ℕ`, `ℤ`, and `Fin 2`.

## Main definitions

- `PaperLib.FirstOrder.Language.Theoryω.IsComplete`: completeness of an `L_{ω₁ω}` theory
  (satisfiable and entailing every `L_{ω₁ω}` sentence or its negation).

## Main results

- `PaperLib.FirstOrder.Language.Theoryω.isComplete_iff_models_equiv`,
  `PaperLib.FirstOrder.Language.Theoryω.isComplete_congr`,
  `PaperLib.FirstOrder.Language.Theoryω.IsComplete.of_onTheoryω`,
  `PaperLib.FirstOrder.Language.LEquiv.isComplete_onTheoryω_iff`,
  `PaperLib.FirstOrder.Language.LEquiv.isComplete_onTheoryω_iff_of_countable`: completeness API and
  invariance under semantic equivalence, injective language maps, and language equivalences.
- `PaperLib.FirstOrder.Language.Theoryω.isComplete_of_countable_categorical`,
  `PaperLib.FirstOrder.Language.Theoryω.isComplete_singleton_scottSentence`,
  `PaperLib.FirstOrder.Language.Theoryω.exists_scott_sentence_isComplete`: countable-categoricity
  completeness criterion and `L_{ω₁ω}`-completeness of Scott sentences of countable nonempty
  structures.
- `PaperLib.FirstOrder.Language.Theoryω.robinson_amalgamation_tfae`,
  `PaperLib.FirstOrder.Language.Theoryω.isSatisfiable_union_sumMap_iff`,
  `PaperLib.FirstOrder.Language.Theoryω.isSatisfiable_union_sumMap_iff_of_decides`,
  `PaperLib.FirstOrder.Language.Theoryω.robinson_joint_consistency`,
  `PaperLib.FirstOrder.Language.Theoryω.exists_countable_joint_model_of_isComplete`,
  `PaperLib.FirstOrder.Language.Theoryω.isSatisfiable_union_iff_no_separator`,
  `PaperLib.FirstOrder.Language.Theoryω.robinson_joint_consistency_sublang`: amalgamated and
  shared-symbol joint consistency equivalences and Robinson's joint consistency theorem for
  countable `L_{ω₁ω}` extensions of an `L_{ω₁ω}`-complete theory of arbitrary cardinality.
- `PaperLib.FirstOrder.Language.Theoryω.malitz_interpolation`,
  `PaperLib.FirstOrder.Language.malitz_interpolation_existential`,
  `PaperLib.FirstOrder.Language.Theoryω.malitz_interpolation_existential`,
  `PaperLib.FirstOrder.Language.malitz_interpolation_existential_theory`,
  `PaperLib.FirstOrder.Language.malitz_pcSeparation_entails`,
  `PaperLib.FirstOrder.Language.malitz_pcSeparation`,
  `PaperLib.FirstOrder.Language.Sentenceω.realize_of_embedding_of_equiv_universal`,
  `PaperLib.FirstOrder.Language.Sentenceω.realize_of_embedding_of_equiv_existential`:
  countable-theory and existential Malitz interpolation, universal `PC_{ω₁ω}` separation against
  existential classes, and descent/ascent along embeddings up to logical equivalence on nonempty
  structures.
- `PaperLib.FirstOrder.Language.Theoryω.isComplete_singleton_infiniteSentence_empty`,
  `PaperLib.FirstOrder.Language.Theoryω.not_isComplete_empty_language`,
  `PaperLib.FirstOrder.Language.Theoryω.exists_countable_infinite_joint_model`,
  `PaperLib.FirstOrder.Language.Theoryω.exists_nontrivial_isComplete_empty_language`,
  `PaperLib.FirstOrder.Language.Theoryω.exists_nontrivial_not_isComplete_empty_language`,
  `PaperLib.FirstOrder.Language.Theoryω.exists_nontrivial_joint_model_infiniteSentence_order`, and
  `PaperLib.FirstOrder.Language.Theoryω.exists_countable_infinite_joint_model_over_infiniteSentence`
  for completeness of `{Language.empty.infiniteSentence}`, countably infinite joint models for
  countable theories admitting infinite models, and concrete examples on `ℕ`, `ℤ`, and `Fin 2`.

## References

- A. Robinson, *A Result on Consistency and its Application to the Theory of Definition* (1956),
  Indagationes Mathematicae 18, 47–58, `doi:10.1016/s1385-7258(56)50008-x`.
- C. R. Karp, *Languages with Expressions of Infinite Length* (1964), Studies in Logic and the
  Foundations of Mathematics, North-Holland, Amsterdam, `doi:10.1016/s0049-237x(08)x7021-1`.
- E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas* (1965),
  Fundamenta Mathematicae 57(3), 253–272, `doi:10.4064/fm-57-3-253-272`.
- D. Scott, *Logic with denumerably long formulas and finite strings of quantifiers* (1965), in
  *The Theory of Models*, North-Holland, Amsterdam, 329–341,
  `doi:10.1016/b978-0-7204-2233-7.50036-8`.
- H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the Foundations
  of Mathematics 62, North-Holland, Amsterdam, ISBN `0-7204-2258-2`,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- J. Malitz, *Infinitary analogs of theorems from first order model theory* (1971), Journal of
  Symbolic Logic, `doi:10.2307/2270256`.
- W. Hodges, *Model Theory* (1993), Cambridge University Press, ISBN `978-0-521-30442-9`,
  `doi:10.1017/cbo9780511551574`.
- D. Marker, *Lectures on Infinitary Model Theory* (2016), Cambridge University Press,
  `doi:10.1017/cbo9781316855560`.

## Tags

model theory, infinitary logic, Robinson joint consistency, Malitz interpolation, Scott sentence,
completeness
-/

public section

universe u v u' v' u₁ v₁ u₂ v₂ w₀ w w' w₁ w₂

open FirstOrder FirstOrder.Language
open FirstOrder.Language.BoundedFormulaInf

namespace PaperLib.FirstOrder.Language

/-! ### Complete `L_{ω₁ω}` theories and Scott sentences -/

namespace Theoryω

open _root_.FirstOrder.Language.Theoryω

section Complete

variable {L : Language.{u, v}}

/-- An `L_{ω₁ω}` theory `T` is **complete** when it is satisfiable and entails every `L_{ω₁ω}`
sentence or its negation. -/
@[expose]
def IsComplete (T : L.Theoryω) : Prop :=
  T.IsSatisfiable ∧ ∀ φ : L.Sentenceω, T.Entails φ ∨ T.Entails φ.not

/-- Defining equation for `Theoryω.IsComplete`. -/
theorem isComplete_def (T : L.Theoryω) :
    IsComplete T = (T.IsSatisfiable ∧ ∀ φ : L.Sentenceω, T.Entails φ ∨ T.Entails φ.not) :=
  rfl

/-- Unfolding equivalence for `Theoryω.IsComplete`. -/
theorem isComplete_iff {T : L.Theoryω} :
    IsComplete T ↔ T.IsSatisfiable ∧ ∀ φ : L.Sentenceω, T.Entails φ ∨ T.Entails φ.not :=
  Iff.rfl

namespace IsComplete

variable {T T' : L.Theoryω}

/-- Every `L_{ω₁ω}`-complete theory is satisfiable. -/
theorem isSatisfiable (h : IsComplete T) : T.IsSatisfiable := h.1

/-- An `L_{ω₁ω}`-complete theory entails every `L_{ω₁ω}` sentence or its negation. -/
theorem entails_or_entails_not (h : IsComplete T) (φ : L.Sentenceω) :
    T.Entails φ ∨ T.Entails φ.not := h.2 φ

/-- Over an `L_{ω₁ω}`-complete theory, entailing `φ.not` is equivalent to not entailing `φ`. -/
theorem entails_not_iff (h : IsComplete T) (φ : L.Sentenceω) :
    T.Entails φ.not ↔ ¬ T.Entails φ := by
  refine ⟨fun hφn hφ ↦ ?_, fun hnφ ↦ (h.entails_or_entails_not φ).resolve_left hnφ⟩
  obtain ⟨M, _, _, hM⟩ := isSatisfiable_iff.1 h.isSatisfiable
  exact SentenceInf.realize_not.1 (entails_iff.1 hφn M hM) (entails_iff.1 hφ M hM)

/-- Over an `L_{ω₁ω}`-complete theory, not entailing `φ.not` is equivalent to entailing `φ`. -/
theorem not_entails_not_iff (h : IsComplete T) (φ : L.Sentenceω) :
    ¬ T.Entails φ.not ↔ T.Entails φ := not_iff_comm.1 (h.entails_not_iff φ).symm

/-- In any nonempty model of an `L_{ω₁ω}`-complete theory that is small in `Type (max u v)`,
satisfaction of `φ` coincides with entailment by `T`. -/
theorem realize_iff_entails (h : IsComplete T) (φ : L.Sentenceω) (M : Type w) [L.Structure M]
    [Nonempty M] [Small.{max u v} M] (hM : T.Model M) :
    SentenceInf.Realize φ M ↔ T.Entails φ := by
  rcases h.entails_or_entails_not φ with hφ | hφn
  · exact iff_of_true (hφ.realize_of_small M hM) hφ
  · exact iff_of_false (SentenceInf.realize_not.1 (hφn.realize_of_small M hM))
      ((h.entails_not_iff φ).1 hφn)

/-- For a countable `L_{ω₁ω}`-complete theory `T`, satisfaction of `φ` in any nonempty model `M`
(of arbitrary cardinality and in any universe `w`) coincides with entailment by `T`. -/
theorem realize_iff_entails_of_countable (hT : T.Countable) (h : IsComplete T) (φ : L.Sentenceω)
    (M : Type w) [L.Structure M] [Nonempty M] (hM : T.Model M) :
    SentenceInf.Realize φ M ↔ T.Entails φ := by
  rcases h.entails_or_entails_not φ with hφ | hφn
  · exact iff_of_true (hφ.realize hT M hM) hφ
  · exact iff_of_false (SentenceInf.realize_not.1 (hφn.realize hT M hM))
      ((h.entails_not_iff φ).1 hφn)

/-- Any satisfiable theory `T'` that entails every sentence of an `L_{ω₁ω}`-complete theory `T` is
itself `L_{ω₁ω}`-complete. -/
theorem of_entails (h : IsComplete T) (hsat : T'.IsSatisfiable)
    (hent : ∀ ψ ∈ T, T'.Entails ψ) : IsComplete T' :=
  ⟨hsat, fun φ ↦ (h.entails_or_entails_not φ).imp (fun hφ ↦ hφ.trans hent)
    (fun hφn ↦ hφn.trans hent)⟩

/-- Any satisfiable extension of an `L_{ω₁ω}`-complete theory is `L_{ω₁ω}`-complete. -/
theorem mono (h : IsComplete T) (hsat : T'.IsSatisfiable) (hsub : T ⊆ T') : IsComplete T' :=
  h.of_entails hsat fun _ hψ ↦ entails_of_mem (hsub hψ)

/-- Injective language maps reflect `L_{ω₁ω}`-completeness of countable theories across arbitrary
universes. -/
theorem of_onTheoryω {L' : Language.{u', v'}} {g : L →ᴸ L'} (hg : g.Injective)
    (hT : T.Countable) (h : IsComplete (g.onTheoryω T)) : IsComplete T := by
  obtain ⟨M, _, _, hMne, hM⟩ :=
    exists_countable_model.{u', v', max u v} (hT.onTheoryω g) h.isSatisfiable
  let : L.Structure M := g.reduct M
  have hMT : T.Model M := (g.onTheoryω_model T).1 hM
  refine ⟨isSatisfiable_iff.2 ⟨M, inferInstance, hMne, hMT⟩, fun φ ↦ ?_⟩
  rcases h.entails_or_entails_not (g.onBoundedFormulaInf φ) with hφ | hφn
  · exact .inl ((entails_onTheoryω_iff hg hT).1 hφ)
  · exact .inr ((entails_onTheoryω_iff hg hT).1 ((g.onBoundedFormulaInf_not φ).symm ▸ hφn))

end IsComplete

/-- An `L_{ω₁ω}` theory `T` is complete if and only if it is satisfiable and all nonempty models of
`T` in `Type (max u v)` satisfy the same `L_{ω₁ω}` sentences. -/
theorem isComplete_iff_models_equiv {T : L.Theoryω} :
    IsComplete T ↔
      T.IsSatisfiable ∧
        ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
          T.Model M → T.Model N → ∀ φ : L.Sentenceω,
            SentenceInf.Realize φ M ↔ SentenceInf.Realize φ N := by
  refine ⟨fun h ↦ ⟨h.isSatisfiable, fun M N _ _ _ _ hM hN φ ↦ ?_⟩, fun ⟨hsat, heq⟩ ↦ ⟨hsat, ?_⟩⟩
  · rw [h.realize_iff_entails φ M hM, h.realize_iff_entails φ N hN]
  · intro φ
    obtain ⟨M, _, _, hM⟩ := isSatisfiable_iff.1 hsat
    by_cases hφ : SentenceInf.Realize φ M
    · exact .inl (entails_iff.2 fun N _ _ hN ↦ (heq M N hM hN φ).1 hφ)
    · exact .inr (entails_iff.2 fun N _ _ hN ↦
        SentenceInf.realize_not.2 fun hφN ↦ hφ ((heq M N hM hN φ).2 hφN))

/-- Mutually entailing `L_{ω₁ω}` theories have identical completeness. -/
theorem isComplete_congr {T T' : L.Theoryω} (h₁ : ∀ ψ ∈ T, T'.Entails ψ)
    (h₂ : ∀ ψ ∈ T', T.Entails ψ) : IsComplete T ↔ IsComplete T' := by
  refine ⟨fun h ↦ h.of_entails ?_ h₁, fun h ↦ h.of_entails ?_ h₂⟩
  · obtain ⟨M, _, hMne, hM⟩ := isSatisfiable_iff.1 h.isSatisfiable
    exact isSatisfiable_iff.2 ⟨M, inferInstance, hMne, hM.of_entails h₂⟩
  · obtain ⟨M, _, hMne, hM⟩ := isSatisfiable_iff.1 h.isSatisfiable
    exact isSatisfiable_iff.2 ⟨M, inferInstance, hMne, hM.of_entails h₁⟩

/-- If a satisfiable countable `L'`-theory `T` decides the `g`-image of every `L`-sentence, then
its pullback `{θ : L.Sentenceω | T.Entails (g.onBoundedFormulaInf θ)}` is `L_{ω₁ω}`-complete. -/
theorem isComplete_setOf_entails_onBoundedFormulaInf {L' : Language.{u', v'}} (g : L →ᴸ L')
    {T : L'.Theoryω} (hT : T.Countable) (hsat : T.IsSatisfiable)
    (hdec : ∀ θ : L.Sentenceω,
      T.Entails (g.onBoundedFormulaInf θ) ∨ T.Entails (g.onBoundedFormulaInf θ).not) :
    IsComplete {θ : L.Sentenceω | T.Entails (g.onBoundedFormulaInf θ)} := by
  obtain ⟨M, _, _, hMne, hM⟩ := exists_countable_model.{u', v', max u v} hT hsat
  let : L.Structure M := g.reduct M
  have hM₀ : Model {θ : L.Sentenceω | T.Entails (g.onBoundedFormulaInf θ)} M :=
    model_iff.2 fun θ hθ ↦
      (g.realize_sentenceInf_onBoundedFormulaInf θ).1 (hθ.realize hT M hM)
  refine ⟨isSatisfiable_iff.2 ⟨M, inferInstance, hMne, hM₀⟩, fun θ ↦ ?_⟩
  rcases hdec θ with hθ | hθn
  · exact .inl (entails_of_mem hθ)
  · rw [← g.onBoundedFormulaInf_not] at hθn
    exact .inr (entails_of_mem hθn)

/-- **Countable-categoricity criterion for `L_{ω₁ω}`-completeness.** If a countable theory `T` has
a nonempty model `M` in `Type w` and every countable nonempty model of `T` in `Type w₀` is
`L`-isomorphic to `M`, then `T` is `L_{ω₁ω}`-complete. -/
theorem isComplete_of_countable_categorical {T : L.Theoryω} (hT : T.Countable) {M : Type w}
    [L.Structure M] [Nonempty M] (hM : T.Model M)
    (hcat : ∀ (N : Type w₀) [L.Structure N] [Countable N] [Nonempty N],
      T.Model N → Nonempty (M ≃[L] N)) :
    IsComplete T := by
  obtain ⟨M₀, _, _, hM₀ne, hM₀⟩ := hM.exists_countable_model.{u, v, w, max u v} hT
  refine ⟨isSatisfiable_iff.2 ⟨M₀, inferInstance, hM₀ne, hM₀⟩, fun φ ↦ ?_⟩
  by_cases hφ : SentenceInf.Realize φ M
  · exact .inl ((entails_iff_countable.{u, v, w₀} hT).2 fun N _ _ _ hN ↦
      (StrongHomClass.realize_sentenceInf (hcat N hN).some φ).1 hφ)
  · exact .inr ((entails_iff_countable.{u, v, w₀} hT).2 fun N _ _ _ hN ↦
      (StrongHomClass.realize_sentenceInf (hcat N hN).some φ.not).1
        (SentenceInf.realize_not.2 hφ))

/-- Over a countable relational language, the singleton theory of the canonical Scott sentence of
any countable nonempty structure `M` is `L_{ω₁ω}`-complete. -/
theorem isComplete_singleton_scottSentence [L.IsRelational] [Countable (Σ k, L.Relations k)]
    (M : Type w) [L.Structure M] [Countable M] [Nonempty M] :
    IsComplete ({TauCeti.scottSentence (L := L) M} : L.Theoryω) :=
  isComplete_of_countable_categorical.{u, v, w, w} (Set.countable_singleton _)
    ((model_singleton_iff (L := L)).2 (TauCeti.realize_scottSentence_self M)) fun N _ _ _ hN ↦
      (TauCeti.realize_scottSentence_iff M N).1 ((model_singleton_iff (L := L)).1 hN)

/-- Over any countable language (allowing function symbols), every countable nonempty structure `M`
admits a Scott sentence `σ : L.Sentenceω` whose singleton theory `{σ}` is `L_{ω₁ω}`-complete and
characterizes `M` up to isomorphism among countable structures in `Type w'`. -/
theorem exists_scott_sentence_isComplete [Countable (Σ k, L.Functions k)]
    [Countable (Σ k, L.Relations k)] (M : Type w) [L.Structure M] [Countable M] [Nonempty M] :
    ∃ σ : L.Sentenceω, SentenceInf.Realize σ M ∧ IsComplete ({σ} : L.Theoryω) ∧
      ∀ (N : Type w') [L.Structure N] [Countable N],
        SentenceInf.Realize σ N ↔ Nonempty (M ≃[L] N) := by
  obtain ⟨σ, hσM, hσ⟩ := TauCeti.scott_isomorphism.{u, v, w, w'} (L := L) M
  refine ⟨σ, hσM, isComplete_of_countable_categorical.{u, v, w', w} (Set.countable_singleton σ)
    ((model_singleton_iff (L := L)).2 hσM) fun N _ _ _ hN ↦
      (hσ N).1 ((model_singleton_iff (L := L)).1 hN), hσ⟩

end Complete

end Theoryω

namespace LEquiv

open _root_.FirstOrder.Language

/-- Language equivalences within the same symbol universes preserve and reflect
`L_{ω₁ω}`-completeness of arbitrary theories. -/
theorem isComplete_onTheoryω_iff {L L' : Language.{u, v}} (e : L ≃ᴸ L') {T : L.Theoryω} :
    Theoryω.IsComplete (e.toLHom.onTheoryω T) ↔ Theoryω.IsComplete T := by
  have hinj : ∀ {A B : Language.{u, v}} (f : A ≃ᴸ B) {T₀ : A.Theoryω} {φ : A.Sentenceω},
      (f.toLHom.onTheoryω T₀).Entails (f.toLHom.onBoundedFormulaInf φ) ↔ T₀.Entails φ := by
    intro A B f T₀ φ
    refine ⟨fun h ↦ _root_.FirstOrder.Language.Theoryω.entails_iff.2 fun M _ _ hM ↦ ?_,
      fun h ↦ _root_.FirstOrder.Language.Theoryω.entails_iff.2 fun M _ _ hM ↦ ?_⟩
    · let : B.Structure M := f.invLHom.reduct M
      have hMB : (f.toLHom.onTheoryω T₀).Model M := by
        refine _root_.FirstOrder.Language.Theoryω.model_iff.2 fun ψ hψ ↦ ?_
        obtain ⟨ψ₀, hψ₀, rfl⟩ := LHom.mem_onTheoryω.1 hψ
        rw [SentenceInf.realize_def, FormulaInf.realize_def]
        exact (f.realize_onBoundedFormulaInf ψ₀ Empty.elim default).2
          (by simpa only [SentenceInf.realize_def, FormulaInf.realize_def] using
            hM.realize_of_mem hψ₀)
      have hφB := _root_.FirstOrder.Language.Theoryω.entails_iff.1 h M hMB
      rw [SentenceInf.realize_def, FormulaInf.realize_def] at hφB ⊢
      exact (f.realize_onBoundedFormulaInf φ Empty.elim default).1 hφB
    · let : A.Structure M := f.toLHom.reduct M
      exact (f.toLHom.realize_sentenceInf_onBoundedFormulaInf φ).2
        (_root_.FirstOrder.Language.Theoryω.entails_iff.1 h M
          ((f.toLHom.onTheoryω_model T₀).1 hM))
  have hsat : (e.toLHom.onTheoryω T).IsSatisfiable ↔ T.IsSatisfiable := by
    rw [_root_.FirstOrder.Language.Theoryω.isSatisfiable_iff_not_entails_bot,
      _root_.FirstOrder.Language.Theoryω.isSatisfiable_iff_not_entails_bot,
      ← e.toLHom.onBoundedFormulaInf_bot, hinj e]
  refine ⟨fun ⟨hs, hdec⟩ ↦ ⟨hsat.1 hs, fun φ ↦ ?_⟩, fun ⟨hs, hdec⟩ ↦ ⟨hsat.2 hs, fun ψ ↦ ?_⟩⟩
  · rcases hdec (e.toLHom.onBoundedFormulaInf φ) with hφ | hφn
    · exact .inl ((hinj e).1 hφ)
    · exact .inr ((hinj e).1 ((e.toLHom.onBoundedFormulaInf_not φ).symm ▸ hφn))
  · have hψ : e.toLHom.onBoundedFormulaInf (e.invLHom.onBoundedFormulaInf ψ) = ψ := by
      rw [← LHom.comp_onBoundedFormulaInf, e.right_inv, LHom.id_onBoundedFormulaInf]
    rcases hdec (e.invLHom.onBoundedFormulaInf ψ) with hφ | hφn
    · exact .inl (hψ ▸ (hinj e).2 hφ)
    · exact .inr (hψ ▸ e.toLHom.onBoundedFormulaInf_not _ ▸ (hinj e).2 hφn)

/-- Language equivalences across arbitrary universes preserve and reflect `L_{ω₁ω}`-completeness of
countable theories. -/
theorem isComplete_onTheoryω_iff_of_countable {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') {T : L.Theoryω} (hT : T.Countable) :
    Theoryω.IsComplete (e.toLHom.onTheoryω T) ↔ Theoryω.IsComplete T := by
  refine ⟨Theoryω.IsComplete.of_onTheoryω (_root_.FirstOrder.Language.LEquiv.toLHom_injective e) hT,
    fun h ↦ ?_⟩
  have hsymm : e.symm.toLHom.onTheoryω (e.toLHom.onTheoryω T) = T := by
    ext φ
    simp only [LHom.mem_onTheoryω, exists_exists_and_eq_and]
    change (∃ a ∈ T, e.invLHom.onBoundedFormulaInf (e.toLHom.onBoundedFormulaInf a) = φ) ↔ φ ∈ T
    simp only [← LHom.comp_onBoundedFormulaInf, e.left_inv, LHom.id_onBoundedFormulaInf,
      exists_eq_right]
  exact Theoryω.IsComplete.of_onTheoryω
    (_root_.FirstOrder.Language.LEquiv.toLHom_injective e.symm)
    (hT.onTheoryω e.toLHom) (hsymm.symm ▸ h)

end LEquiv

/-! ### Robinson's joint consistency and amalgamation theorems -/

namespace Theoryω

open _root_.FirstOrder.Language.Theoryω

section Robinson

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- **Amalgamated joint consistency equivalence (`List.TFAE`).** For countable theories
`T₁ : (L.sum L₁).Theoryω` and `T₂ : (L.sum L₂).Theoryω` over arbitrary languages `L`, `L₁`, `L₂`
(with function symbols and in independent universes), the following are equivalent for every target
universe `w₀`:
1. The amalgamated union of `T₁` and `T₂` in `L.sum (L₁.sum L₂)` is satisfiable;
2. There exists a countable nonempty `L`-structure in `Type w₀` belonging to the `PC_{ω₁ω}` classes
   of both `T₁.conjunction` and `T₂.conjunction` along `LHom.sumInl`;
3. No `L_{ω₁ω}` sentence `θ` over `L` has `sumInl θ` entailed by `T₁` and `(sumInl θ).not` entailed
   by `T₂`. -/
theorem robinson_amalgamation_tfae {T₁ : (L.sum L₁).Theoryω} {T₂ : (L.sum L₂).Theoryω}
    (hT₁ : T₁.Countable) (hT₂ : T₂.Countable) :
    List.TFAE
      [(((LHom.id L).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheoryω T₁ ∪
          ((LHom.id L).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheoryω T₂).IsSatisfiable,
        ∃ (M : Type w₀) (iM : L.Structure M), Countable M ∧ Nonempty M ∧
          @LHom.PCMem L (L.sum L₁) LHom.sumInl (T₁.conjunction hT₁) M iM ∧
          @LHom.PCMem L (L.sum L₂) LHom.sumInl (T₂.conjunction hT₂) M iM,
        ¬ ∃ θ : L.Sentenceω,
          T₁.Entails (LHom.sumInl.onBoundedFormulaInf θ) ∧
          T₂.Entails (LHom.sumInl.onBoundedFormulaInf θ).not] := by
  let g₁ : L.sum L₁ →ᴸ L.sum (L₁.sum L₂) := (LHom.id L).sumMap LHom.sumInl
  let g₂ : L.sum L₂ →ᴸ L.sum (L₁.sum L₂) := (LHom.id L).sumMap LHom.sumInr
  tfae_have 1 → 2 := by
    intro hsat
    obtain ⟨M, S, hMc, hMne, hM⟩ :=
      exists_countable_model.{_, _, w₀} ((hT₁.onTheoryω g₁).union (hT₂.onTheoryω g₂)) hsat
    obtain ⟨hM₁, hM₂⟩ := model_union_iff.1 hM
    let iL : L.Structure M := (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂)).reduct M
    have h₁ : @SentenceInf.Realize _ ℕ (g₁.onBoundedFormulaInf (T₁.conjunction hT₁)) M S := by
      let : (L.sum L₁).Structure M := g₁.reduct M
      exact (g₁.realize_sentenceInf_onBoundedFormulaInf _).2
        ((realize_conjunction_iff hT₁).2 ((g₁.onTheoryω_model T₁).1 hM₁))
    have h₂ : @SentenceInf.Realize _ ℕ (g₂.onBoundedFormulaInf (T₂.conjunction hT₂)) M S := by
      let : (L.sum L₂).Structure M := g₂.reduct M
      exact (g₂.realize_sentenceInf_onBoundedFormulaInf _).2
        ((realize_conjunction_iff hT₂).2 ((g₂.onTheoryω_model T₂).1 hM₂))
    have hpc : @LHom.PCMem L _ LHom.sumInl
        (g₁.onBoundedFormulaInf (T₁.conjunction hT₁) ⊓
          g₂.onBoundedFormulaInf (T₂.conjunction hT₂)) M iL :=
      (@LHom.pcMem_iff L _ LHom.sumInl _ M iL).2
        ⟨S, inferInstance, (@SentenceInf.realize_inf _ _ M S _ _).2 ⟨h₁, h₂⟩⟩
    obtain ⟨hpc₁, hpc₂⟩ := (@LHom.pcMem_sumInl_inf_iff L M iL L₁ L₂
      (T₁.conjunction hT₁) (T₂.conjunction hT₂)).1 hpc
    exact ⟨M, iL, hMc, hMne, hpc₁, hpc₂⟩
  tfae_have 2 → 3 := by
    rintro ⟨M, _, _, _, hpc₁, hpc₂⟩ ⟨θ, hent₁, hent₂⟩
    refine SentenceInf.realize_not.1 (hpc₂.realize_of_entails (φ := θ.not) ?_)
      (hpc₁.realize_of_entails ((entails_iff_conjunction_entails hT₁).1 hent₁))
    rw [LHom.onBoundedFormulaInf_not]
    exact (entails_iff_conjunction_entails hT₂).1 hent₂
  tfae_have 3 → 1 := by
    intro hno
    by_contra hunsat
    have hdisj : ∀ (M : Type w₀) [L.Structure M] [Nonempty M] [Countable M],
        (LHom.sumInl : L →ᴸ L.sum L₁).PCMem (T₁.conjunction hT₁) M →
        ¬ (LHom.sumInl : L →ᴸ L.sum L₂).PCMem (T₂.conjunction hT₂) M := by
      intro M _ _ _ hpc₁ hpc₂
      obtain ⟨S, _, hS⟩ := LHom.pcMem_iff.1 (LHom.pcMem_sumInl_inf_iff.2 ⟨hpc₁, hpc₂⟩)
      let : (L.sum (L₁.sum L₂)).Structure M := S
      obtain ⟨h₁, h₂⟩ := SentenceInf.realize_inf.1 hS
      have hM₁ : (g₁.onTheoryω T₁).Model M := by
        let : (L.sum L₁).Structure M := g₁.reduct M
        exact (g₁.onTheoryω_model T₁).2
          ((realize_conjunction_iff hT₁).1 ((g₁.realize_sentenceInf_onBoundedFormulaInf _).1 h₁))
      have hM₂ : (g₂.onTheoryω T₂).Model M := by
        let : (L.sum L₂).Structure M := g₂.reduct M
        exact (g₂.onTheoryω_model T₂).2
          ((realize_conjunction_iff hT₂).1 ((g₂.realize_sentenceInf_onBoundedFormulaInf _).1 h₂))
      obtain ⟨N, _, _, hNne, hN⟩ :=
        (model_union_iff.2 ⟨hM₁, hM₂⟩).exists_countable_model
          ((hT₁.onTheoryω g₁).union (hT₂.onTheoryω g₂))
      exact hunsat (isSatisfiable_iff.2 ⟨N, inferInstance, hNne, hN⟩)
    obtain ⟨θ, h₁, h₂⟩ := pcSeparation_entails.{u, v, u₁, v₁, u₂, v₂, w₀}
      (T₁.conjunction hT₁) (T₂.conjunction hT₂) hdisj
    exact hno ⟨θ, (entails_iff_conjunction_entails hT₁).2 h₁,
      (entails_iff_conjunction_entails hT₂).2 h₂⟩
  tfae_finish

/-- **Amalgamated joint consistency iff no `L`-separator.** For countable theories
`T₁ : (L.sum L₁).Theoryω` and `T₂ : (L.sum L₂).Theoryω`, their disjoint-vocabulary amalgamation in
`L.sum (L₁.sum L₂)` is satisfiable if and only if no `L`-sentence `θ` has `sumInl θ` entailed by
`T₁` and refuted by `T₂`. -/
theorem isSatisfiable_union_sumMap_iff {T₁ : (L.sum L₁).Theoryω} {T₂ : (L.sum L₂).Theoryω}
    (hT₁ : T₁.Countable) (hT₂ : T₂.Countable) :
    (((LHom.id L).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheoryω T₁ ∪
        ((LHom.id L).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheoryω T₂).IsSatisfiable ↔
      ¬ ∃ θ : L.Sentenceω,
        T₁.Entails (LHom.sumInl.onBoundedFormulaInf θ) ∧
        T₂.Entails (LHom.sumInl.onBoundedFormulaInf θ).not :=
  (robinson_amalgamation_tfae.{u, v, u₁, v₁, u₂, v₂, 0} hT₁ hT₂).out 1 3

/-- **Decision-consistency characterization of amalgamated joint consistency.** If `T₁` is a
satisfiable countable `(L.sum L₁)`-theory deciding every `L`-sentence and `T₂` is a countable
`(L.sum L₂)`-theory, then their amalgamation in `L.sum (L₁.sum L₂)` is satisfiable if and only if
every `L`-sentence entailed by `T₂` is also entailed by `T₁`. -/
theorem isSatisfiable_union_sumMap_iff_of_decides {T₁ : (L.sum L₁).Theoryω}
    {T₂ : (L.sum L₂).Theoryω} (hT₁ : T₁.Countable) (hT₂ : T₂.Countable)
    (hsat₁ : T₁.IsSatisfiable)
    (hdec₁ : ∀ θ : L.Sentenceω,
      T₁.Entails (LHom.sumInl.onBoundedFormulaInf θ) ∨
      T₁.Entails (LHom.sumInl.onBoundedFormulaInf θ).not) :
    (((LHom.id L).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheoryω T₁ ∪
        ((LHom.id L).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheoryω T₂).IsSatisfiable ↔
      ∀ θ : L.Sentenceω,
        T₂.Entails (LHom.sumInl.onBoundedFormulaInf θ) →
        T₁.Entails (LHom.sumInl.onBoundedFormulaInf θ) := by
  rw [isSatisfiable_union_sumMap_iff hT₁ hT₂]
  refine ⟨fun hno θ h₂ ↦ (hdec₁ θ).resolve_right fun h₁n ↦ ?_, fun himp ⟨θ, h₁, h₂n⟩ ↦ ?_⟩
  · refine hno ⟨θ.not, (LHom.onBoundedFormulaInf_not _ θ).symm ▸ h₁n, ?_⟩
    rw [LHom.onBoundedFormulaInf_not]
    exact entails_iff.2 fun M _ _ hM ↦
      SentenceInf.realize_not.2 fun hθn ↦ SentenceInf.realize_not.1 hθn (entails_iff.1 h₂ M hM)
  · have h₁n := LHom.onBoundedFormulaInf_not (LHom.sumInl : L →ᴸ L.sum L₁) θ ▸
      himp θ.not ((LHom.onBoundedFormulaInf_not _ θ).symm ▸ h₂n)
    obtain ⟨M, _, _, hM⟩ := isSatisfiable_iff.1 hsat₁
    exact SentenceInf.realize_not.1 (entails_iff.1 h₁n M hM) (entails_iff.1 h₁ M hM)

/-- **Robinson's joint consistency theorem for `L_{ω₁ω}`.** Let `T₀ : L.Theoryω` be any
`L_{ω₁ω}`-complete theory (of arbitrary cardinality), and let `T₁ : (L.sum L₁).Theoryω` and
`T₂ : (L.sum L₂).Theoryω` be satisfiable countable theories entailing the `sumInl`-image of every
sentence in `T₀`. Then the amalgamated union of `T₁` and `T₂` in `L.sum (L₁.sum L₂)` is
satisfiable. -/
theorem robinson_joint_consistency {T₀ : L.Theoryω} (hT₀ : IsComplete T₀)
    {T₁ : (L.sum L₁).Theoryω} {T₂ : (L.sum L₂).Theoryω} (hT₁ : T₁.Countable) (hT₂ : T₂.Countable)
    (hsat₁ : T₁.IsSatisfiable) (hsat₂ : T₂.IsSatisfiable)
    (hent₁ : ∀ φ ∈ T₀, T₁.Entails (LHom.sumInl.onBoundedFormulaInf φ))
    (hent₂ : ∀ φ ∈ T₀, T₂.Entails (LHom.sumInl.onBoundedFormulaInf φ)) :
    (((LHom.id L).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheoryω T₁ ∪
      ((LHom.id L).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheoryω T₂).IsSatisfiable := by
  rw [isSatisfiable_union_sumMap_iff hT₁ hT₂]
  rintro ⟨θ, h₁, h₂⟩
  rcases hT₀.entails_or_entails_not θ with h₀ | h₀n
  · obtain ⟨M₂, _, _, _, hM₂⟩ := exists_countable_model.{_, _, max u v} hT₂ hsat₂
    let : L.Structure M₂ := (LHom.sumInl : L →ᴸ L.sum L₂).reduct M₂
    have hM₂₀ : T₀.Model M₂ := model_iff.2 fun φ hφ ↦
      (LHom.realize_sentenceInf_onBoundedFormulaInf LHom.sumInl φ).1
        ((hent₂ φ hφ).realize hT₂ M₂ hM₂)
    have hθ : SentenceInf.Realize θ M₂ := entails_iff.1 h₀ M₂ hM₂₀
    exact SentenceInf.realize_not.1 (h₂.realize hT₂ M₂ hM₂)
      ((LHom.realize_sentenceInf_onBoundedFormulaInf LHom.sumInl θ).2 hθ)
  · obtain ⟨M₁, _, _, _, hM₁⟩ := exists_countable_model.{_, _, max u v} hT₁ hsat₁
    let : L.Structure M₁ := (LHom.sumInl : L →ᴸ L.sum L₁).reduct M₁
    have hM₁₀ : T₀.Model M₁ := model_iff.2 fun φ hφ ↦
      (LHom.realize_sentenceInf_onBoundedFormulaInf LHom.sumInl φ).1
        ((hent₁ φ hφ).realize hT₁ M₁ hM₁)
    have hnθ : SentenceInf.Realize θ.not M₁ := entails_iff.1 h₀n M₁ hM₁₀
    exact SentenceInf.realize_not.1 hnθ
      ((LHom.realize_sentenceInf_onBoundedFormulaInf LHom.sumInl θ).1 (h₁.realize hT₁ M₁ hM₁))

/-- **Countable joint model existence for Robinson's theorem.** Under the hypotheses of
`Theoryω.robinson_joint_consistency`, the amalgamated union of `T₁` and `T₂` admits a countable
nonempty model in every universe `Type w`. -/
theorem exists_countable_joint_model_of_isComplete {T₀ : L.Theoryω} (hT₀ : IsComplete T₀)
    {T₁ : (L.sum L₁).Theoryω} {T₂ : (L.sum L₂).Theoryω} (hT₁ : T₁.Countable) (hT₂ : T₂.Countable)
    (hsat₁ : T₁.IsSatisfiable) (hsat₂ : T₂.IsSatisfiable)
    (hent₁ : ∀ φ ∈ T₀, T₁.Entails (LHom.sumInl.onBoundedFormulaInf φ))
    (hent₂ : ∀ φ ∈ T₀, T₂.Entails (LHom.sumInl.onBoundedFormulaInf φ)) :
    ∃ (M : Type w) (S : (L.sum (L₁.sum L₂)).Structure M), Countable M ∧ Nonempty M ∧
      @Model (L.sum (L₁.sum L₂))
        (((LHom.id L).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheoryω T₁ ∪
          ((LHom.id L).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheoryω T₂)
        M S :=
  exists_countable_model ((hT₁.onTheoryω _).union (hT₂.onTheoryω _))
    (robinson_joint_consistency hT₀ hT₁ hT₂ hsat₁ hsat₂ hent₁ hent₂)

/-- **Shared-symbol joint consistency equivalence.** Two countable theories `T₁, T₂ : L.Theoryω`
over a common language `L` have a satisfiable union if and only if no `L_{ω₁ω}` sentence `θ` whose
function and relation symbols occur in both `T₁` and `T₂` is entailed by `T₁` and refuted by
`T₂`. -/
theorem isSatisfiable_union_iff_no_separator {T₁ T₂ : L.Theoryω} (hT₁ : T₁.Countable)
    (hT₂ : T₂.Countable) :
    (T₁ ∪ T₂).IsSatisfiable ↔
      ¬ ∃ θ : L.Sentenceω,
        θ.functionsIn ⊆ (⋃ φ ∈ T₁, φ.functionsIn) ∩ (⋃ ψ ∈ T₂, ψ.functionsIn) ∧
        θ.relationsIn ⊆ (⋃ φ ∈ T₁, φ.relationsIn) ∩ (⋃ ψ ∈ T₂, ψ.relationsIn) ∧
        T₁.Entails θ ∧ T₂.Entails θ.not := by
  refine ⟨fun hsat ⟨θ, _, _, h₁, h₂⟩ ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨M, _, _, hM⟩ := isSatisfiable_iff.1 hsat
    obtain ⟨hM₁, hM₂⟩ := model_union_iff.1 hM
    exact SentenceInf.realize_not.1 (entails_iff.1 h₂ M hM₂) (entails_iff.1 h₁ M hM₁)
  · by_contra hunsat
    have hent : T₁.Entails (T₂.conjunction hT₂).not :=
      entails_iff.2 fun M _ _ hM₁ ↦ SentenceInf.realize_not.2 fun hM₂ ↦
        hunsat (isSatisfiable_iff.2 ⟨M, inferInstance, ‹_›,
          model_union_iff.2 ⟨hM₁, (realize_conjunction_iff hT₂).1 hM₂⟩⟩)
    obtain ⟨θ, hfun, hrel, h₁, h₂⟩ := craig_interpolation hT₁ (T₂.conjunction hT₂).not hent
    refine hno ⟨θ, hfun.trans (Set.inter_subset_inter_right _ ?_),
      hrel.trans (Set.inter_subset_inter_right _ ?_), h₁, ?_⟩
    · rw [functionsIn_not, conjunction_def, functionsIn_iInfAlong]
      exact Set.iUnion_subset fun ψ ↦ Set.subset_biUnion_of_mem ψ.2
    · rw [relationsIn_not, conjunction_def, relationsIn_iInfAlong]
      exact Set.iUnion_subset fun ψ ↦ Set.subset_biUnion_of_mem ψ.2
    · refine (entails_iff_conjunction_entails hT₂).2 (Sentenceω.entails_iff.2 fun M _ _ hM₂ ↦ ?_)
      exact SentenceInf.realize_not.2 fun hθ ↦
        SentenceInf.realize_not.1 (Sentenceω.entails_iff.1 h₂ M hθ) hM₂

/-- **Single-language Robinson joint consistency over a shared symbol sublanguage.** If countable
satisfiable theories `T₁, T₂ : L.Theoryω` share symbols inside `(F, R)` and both entail the image
of an `L_{ω₁ω}`-complete theory `T₀ : (symbSublang F R).Theoryω` (of arbitrary cardinality), then
`T₁ ∪ T₂` is satisfiable. -/
theorem robinson_joint_consistency_sublang {T₁ T₂ : L.Theoryω} (hT₁ : T₁.Countable)
    (hT₂ : T₂.Countable) (hsat₁ : T₁.IsSatisfiable) (hsat₂ : T₂.IsSatisfiable)
    {F : Set (Σ n, L.Functions n)} {R : Set (Σ n, L.Relations n)}
    (hF : (⋃ φ ∈ T₁, φ.functionsIn) ∩ (⋃ ψ ∈ T₂, ψ.functionsIn) ⊆ F)
    (hR : (⋃ φ ∈ T₁, φ.relationsIn) ∩ (⋃ ψ ∈ T₂, ψ.relationsIn) ⊆ R)
    {T₀ : (symbSublang F R).Theoryω} (hT₀ : IsComplete T₀)
    (hent₁ : ∀ φ ∈ T₀, T₁.Entails ((symbSublangIncl F R).onBoundedFormulaInf φ))
    (hent₂ : ∀ φ ∈ T₀, T₂.Entails ((symbSublangIncl F R).onBoundedFormulaInf φ)) :
    (T₁ ∪ T₂).IsSatisfiable := by
  rw [isSatisfiable_union_iff_no_separator hT₁ hT₂]
  rintro ⟨θ, hfun, hrel, h₁, h₂⟩
  let θ₀ : (symbSublang F R).Sentenceω := θ.restrictSymbols (hfun.trans hF) (hrel.trans hR)
  have hθ₀ : (symbSublangIncl F R).onBoundedFormulaInf θ₀ = θ :=
    onBoundedFormulaInf_restrictSymbols θ (hfun.trans hF) (hrel.trans hR)
  rcases hT₀.entails_or_entails_not θ₀ with h₀ | h₀n
  · obtain ⟨M₂, _, _, hM₂⟩ := isSatisfiable_iff.1 hsat₂
    let : (symbSublang F R).Structure M₂ := (symbSublangIncl F R).reduct M₂
    have hM₂₀ : T₀.Model M₂ := model_iff.2 fun φ hφ ↦
      ((symbSublangIncl F R).realize_sentenceInf_onBoundedFormulaInf φ).1
        (entails_iff.1 (hent₂ φ hφ) M₂ hM₂)
    have hθ : SentenceInf.Realize θ M₂ :=
      hθ₀ ▸ ((symbSublangIncl F R).realize_sentenceInf_onBoundedFormulaInf θ₀).2
        (entails_iff.1 h₀ M₂ hM₂₀)
    exact SentenceInf.realize_not.1 (entails_iff.1 h₂ M₂ hM₂) hθ
  · obtain ⟨M₁, _, _, hM₁⟩ := isSatisfiable_iff.1 hsat₁
    let : (symbSublang F R).Structure M₁ := (symbSublangIncl F R).reduct M₁
    have hM₁₀ : T₀.Model M₁ := model_iff.2 fun φ hφ ↦
      ((symbSublangIncl F R).realize_sentenceInf_onBoundedFormulaInf φ).1
        (entails_iff.1 (hent₁ φ hφ) M₁ hM₁)
    have h := ((symbSublangIncl F R).realize_sentenceInf_onBoundedFormulaInf θ₀.not).2
      (entails_iff.1 h₀n M₁ hM₁₀)
    rw [LHom.onBoundedFormulaInf_not, hθ₀] at h
    exact SentenceInf.realize_not.1 h (entails_iff.1 h₁ M₁ hM₁)

end Robinson

end Theoryω

/-! ### Countable-theory Malitz interpolation, existential dual, and `PC_{ω₁ω}` separation -/

section MalitzDuals

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- **Countable-theory Malitz interpolation.** Over a relational language `L`, if a countable
theory `T : L.Theoryω` entails a universal sentence `ψ`, there exists a universal interpolant
`θ : L.Sentenceω` whose occurring relation symbols lie in
`(⋃ φ ∈ T, φ.relationsIn) ∩ ψ.relationsIn` such that `T` entails `θ` and `θ` entails `ψ`. -/
theorem Theoryω.malitz_interpolation [L.IsRelational] {T : L.Theoryω} (hT : T.Countable)
    (ψ : L.Sentenceω) (hψ : ψ.IsUniversal) (h : T.Entails ψ) :
    ∃ θ : L.Sentenceω, θ.IsUniversal ∧
      θ.relationsIn ⊆ (⋃ φ ∈ T, φ.relationsIn) ∩ ψ.relationsIn ∧
      T.Entails θ ∧ Sentenceω.Entails θ ψ := by
  obtain ⟨θ, hu, hrel, hTθ, hθψ⟩ := _root_.FirstOrder.Language.malitz_interpolation
    (T.conjunction hT) ψ hψ ((_root_.FirstOrder.Language.Theoryω.entails_iff_conjunction_entails
      hT).1 h)
  refine ⟨θ, hu, hrel.trans (Set.inter_subset_inter_left _ ?_),
    (_root_.FirstOrder.Language.Theoryω.entails_iff_conjunction_entails hT).2 hTθ, hθψ⟩
  rw [_root_.FirstOrder.Language.Theoryω.conjunction_def, relationsIn_iInfAlong]
  exact Set.iUnion_subset fun φ ↦ Set.subset_biUnion_of_mem φ.2

/-- **Existential Malitz interpolation.** Over a relational language `L`, if an existential
`L_{ω₁ω}` sentence `φ` entails `ψ`, there exists an existential sentence `θ : L.Sentenceω` whose
relation symbols lie in `φ.relationsIn ∩ ψ.relationsIn` such that `φ` entails `θ` and `θ` entails
`ψ`. -/
theorem malitz_interpolation_existential [L.IsRelational] (φ ψ : L.Sentenceω)
    (hφ : φ.IsExistential) (h : φ.Entails ψ) :
    ∃ θ : L.Sentenceω, θ.IsExistential ∧ θ.relationsIn ⊆ φ.relationsIn ∩ ψ.relationsIn ∧
      φ.Entails θ ∧ θ.Entails ψ := by
  have hnot : Sentenceω.Entails ψ.not φ.not :=
    Sentenceω.entails_iff.2 fun M _ _ hψn ↦ SentenceInf.realize_not.2 fun hφM ↦
      SentenceInf.realize_not.1 hψn (Sentenceω.entails_iff.1 h M hφM)
  obtain ⟨θ₀, hu₀, hrel₀, h₁, h₂⟩ :=
    _root_.FirstOrder.Language.malitz_interpolation ψ.not φ.not
      ((universalSigned_not true φ).2 hφ) hnot
  rw [relationsIn_not, relationsIn_not, Set.inter_comm] at hrel₀
  refine ⟨θ₀.not, (universalSigned_not false θ₀).2 hu₀, (relationsIn_not θ₀).symm ▸ hrel₀,
    Sentenceω.entails_iff.2 fun M _ _ hφM ↦ SentenceInf.realize_not.2 fun hθ₀ ↦
      SentenceInf.realize_not.1 (Sentenceω.entails_iff.1 h₂ M hθ₀) hφM,
    Sentenceω.entails_iff.2 fun M _ _ hθn ↦ ?_⟩
  by_contra hψM
  exact SentenceInf.realize_not.1 hθn
    (Sentenceω.entails_iff.1 h₁ M (SentenceInf.realize_not.2 hψM))

/-- **Left-countable-theory existential Malitz interpolation.** Over a relational language `L`, if
every sentence of a countable theory `T : L.Theoryω` is existential and `T` entails `ψ`, there
exists an existential interpolant `θ` in `(⋃ φ ∈ T, φ.relationsIn) ∩ ψ.relationsIn` entailed by `T`
and entailing `ψ`. -/
theorem Theoryω.malitz_interpolation_existential [L.IsRelational] {T : L.Theoryω}
    (hT : T.Countable) (hTex : ∀ φ ∈ T, φ.IsExistential) (ψ : L.Sentenceω) (h : T.Entails ψ) :
    ∃ θ : L.Sentenceω, θ.IsExistential ∧
      θ.relationsIn ⊆ (⋃ φ ∈ T, φ.relationsIn) ∩ ψ.relationsIn ∧
      T.Entails θ ∧ Sentenceω.Entails θ ψ := by
  have hconj : (T.conjunction hT).IsExistential :=
    _root_.FirstOrder.Language.Theoryω.conjunction_def T hT ▸
      (universalSigned_iInfAlong false _ _).2 fun φ ↦ hTex φ.1 φ.2
  obtain ⟨θ, hex, hrel, hTθ, hθψ⟩ := PaperLib.FirstOrder.Language.malitz_interpolation_existential
    (T.conjunction hT) ψ hconj
    ((_root_.FirstOrder.Language.Theoryω.entails_iff_conjunction_entails hT).1 h)
  refine ⟨θ, hex, hrel.trans (Set.inter_subset_inter_left _ ?_),
    (_root_.FirstOrder.Language.Theoryω.entails_iff_conjunction_entails hT).2 hTθ, hθψ⟩
  rw [_root_.FirstOrder.Language.Theoryω.conjunction_def, relationsIn_iInfAlong]
  exact Set.iUnion_subset fun φ ↦ Set.subset_biUnion_of_mem φ.2

/-- **Right-countable-theory existential Malitz interpolation.** Over a relational language `L`, if
an existential sentence `φ : L.Sentenceω` entails every sentence of a countable theory
`T : L.Theoryω`, there exists an existential interpolant `θ` in
`φ.relationsIn ∩ (⋃ ψ ∈ T, ψ.relationsIn)` entailed by `φ` and entailing every sentence of `T`. -/
theorem malitz_interpolation_existential_theory [L.IsRelational] (φ : L.Sentenceω)
    (hφ : φ.IsExistential) {T : L.Theoryω} (hT : T.Countable) (h : ∀ ψ ∈ T, φ.Entails ψ) :
    ∃ θ : L.Sentenceω, θ.IsExistential ∧
      θ.relationsIn ⊆ φ.relationsIn ∩ (⋃ ψ ∈ T, ψ.relationsIn) ∧
      φ.Entails θ ∧ ∀ ψ ∈ T, θ.Entails ψ := by
  have hent : φ.Entails (T.conjunction hT) :=
    Sentenceω.entails_def.2
      ((_root_.FirstOrder.Language.Theoryω.entails_conjunction_iff hT).2 fun ψ hψ ↦
        Sentenceω.entails_def.1 (h ψ hψ))
  obtain ⟨θ, hex, hrel, hφθ, hθT⟩ :=
    malitz_interpolation_existential φ (T.conjunction hT) hφ hent
  refine ⟨θ, hex, hrel.trans (Set.inter_subset_inter_right _ ?_), hφθ, fun ψ hψ ↦
    Sentenceω.entails_def.2
      (((_root_.FirstOrder.Language.Theoryω.entails_conjunction_iff hT).1
        (Sentenceω.entails_def.1 hθT)) ψ hψ)⟩
  rw [_root_.FirstOrder.Language.Theoryω.conjunction_def, relationsIn_iInfAlong]
  exact Set.iUnion_subset fun ψ ↦ Set.subset_biUnion_of_mem ψ.2

/-- **Entailment form of Malitz `PC_{ω₁ω}` separation.** Over relational languages `L`, `L₁`, `L₂`
(of arbitrary cardinality and in arbitrary universes), if `Θ₁ : (L.sum L₁).Sentenceω` and an
existential sentence `Θ₂ : (L.sum L₂).Sentenceω` have disjoint `LHom.sumInl.PCMem` on countable
nonempty `L`-structures in `Type w₀`, there exists a **universal** sentence `θ : L.Sentenceω` whose
image in `L.sum L₁` is entailed by `Θ₁` and whose negated image in `L.sum L₂` is entailed by
`Θ₂`. -/
theorem malitz_pcSeparation_entails [L.IsRelational] [L₁.IsRelational] [L₂.IsRelational]
    (Θ₁ : (L.sum L₁).Sentenceω) (Θ₂ : (L.sum L₂).Sentenceω) (hΘ₂ : Θ₂.IsExistential)
    (h : ∀ (M : Type w₀) [L.Structure M] [Nonempty M] [Countable M],
      LHom.sumInl.PCMem Θ₁ M → ¬ LHom.sumInl.PCMem Θ₂ M) :
    ∃ θ : L.Sentenceω, θ.IsUniversal ∧
      Sentenceω.Entails Θ₁ (LHom.sumInl.onBoundedFormulaInf θ) ∧
      Sentenceω.Entails Θ₂ (LHom.sumInl.onBoundedFormulaInf θ).not := by
  let g₁ : L.sum L₁ →ᴸ L.sum (L₁.sum L₂) := (LHom.id L).sumMap LHom.sumInl
  let g₂ : L.sum L₂ →ᴸ L.sum (L₁.sum L₂) := (LHom.id L).sumMap LHom.sumInr
  have hg₁ : g₁.Injective :=
    ⟨fun hf ↦ (Function.injective_id.sumMap LHom.sumInl_injective.onFunction) hf,
     fun hr ↦ (Function.injective_id.sumMap LHom.sumInl_injective.onRelation) hr⟩
  have hg₂ : g₂.Injective :=
    ⟨fun hf ↦ (Function.injective_id.sumMap LHom.sumInr_injective.onFunction) hf,
     fun hr ↦ (Function.injective_id.sumMap LHom.sumInr_injective.onRelation) hr⟩
  let Θ₁' := g₁.onBoundedFormulaInf Θ₁
  let Θ₂' := g₂.onBoundedFormulaInf Θ₂
  have hent : Sentenceω.Entails Θ₁' Θ₂'.not := by
    rw [Sentenceω.entails_iff_countable.{_, _, w₀}]
    intro M _ _ _ hM₁
    refine SentenceInf.realize_not.2 fun hM₂ ↦ ?_
    let : L.Structure M := (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂)).reduct M
    obtain ⟨h₁, h₂⟩ := LHom.pcMem_sumInl_inf_iff.1
      (LHom.pcMem_of_isExpansionOn (SentenceInf.realize_inf.2 ⟨hM₁, hM₂⟩))
    exact h M h₁ h₂
  have hΘ₂'u : Θ₂'.not.IsUniversal :=
    (universalSigned_not true Θ₂').2 ((g₂.universalSigned_onBoundedFormulaInf false Θ₂).2 hΘ₂)
  obtain ⟨θ', hθ'u, hrel, h₁, h₂⟩ :=
    _root_.FirstOrder.Language.malitz_interpolation Θ₁' Θ₂'.not hΘ₂'u hent
  rw [relationsIn_not, LHom.relationsIn_onBoundedFormulaInf,
    LHom.relationsIn_onBoundedFormulaInf] at hrel
  obtain ⟨θ, hθ⟩ := LHom.exists_eq_onBoundedFormulaInf_of_subset_range
    (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂)) θ' (fun s _ ↦ isEmptyElim s.2) fun _ hs ↦
      LHom.mem_range_sumInl_onRelation_of_mem_range_sumMap
        (Set.mem_range_of_mem_image _ _ (hrel hs).1)
        (Set.mem_range_of_mem_image _ _ (hrel hs).2)
  have hθu : θ.IsUniversal :=
    ((LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂)).universalSigned_onBoundedFormulaInf true θ).1
      (hθ ▸ hθ'u)
  have hcomp₁ : g₁.onBoundedFormulaInf (LHom.sumInl.onBoundedFormulaInf θ) = θ' := by
    rw [← LHom.comp_onBoundedFormulaInf, LHom.sumMap_comp_inl, LHom.comp_id, hθ]
  have hcomp₂ : g₂.onBoundedFormulaInf (LHom.sumInl.onBoundedFormulaInf θ) = θ' := by
    rw [← LHom.comp_onBoundedFormulaInf, LHom.sumMap_comp_inl, LHom.comp_id, hθ]
  refine ⟨θ, hθu, (Sentenceω.entails_onBoundedFormulaInf_iff hg₁).1 (hcomp₁ ▸ h₁),
    (Sentenceω.entails_onBoundedFormulaInf_iff hg₂).1 ?_⟩
  rw [LHom.onBoundedFormulaInf_not, hcomp₂]
  exact Sentenceω.entails_iff.2 fun M _ _ hM₂ ↦
    SentenceInf.realize_not.2 fun hθ'M ↦ SentenceInf.realize_not.1 (h₂.realize M hθ'M) hM₂

/-- **Malitz projective-class separation.** Over relational languages `L`, `L₁`, `L₂` (of arbitrary
cardinality and in arbitrary universes), if `LHom.sumInl.PCMem Θ₁` and `LHom.sumInl.PCMem Θ₂` with
`Θ₂` existential have no common countable nonempty member in `Type w₀`, there exists a single
**universal** sentence `θ : L.Sentenceω` holding in every nonempty member of the first class and
failing in every nonempty member of the second class across every universe `Type w`. -/
theorem malitz_pcSeparation [L.IsRelational] [L₁.IsRelational] [L₂.IsRelational]
    (Θ₁ : (L.sum L₁).Sentenceω) (Θ₂ : (L.sum L₂).Sentenceω) (hΘ₂ : Θ₂.IsExistential)
    (h : ∀ (M : Type w₀) [L.Structure M] [Nonempty M] [Countable M],
      LHom.sumInl.PCMem Θ₁ M → ¬ LHom.sumInl.PCMem Θ₂ M) :
    ∃ θ : L.Sentenceω, θ.IsUniversal ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M], LHom.sumInl.PCMem Θ₁ M →
        SentenceInf.Realize θ M) ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M], LHom.sumInl.PCMem Θ₂ M →
        ¬ SentenceInf.Realize θ M) := by
  obtain ⟨θ, hu, h₁, h₂⟩ := malitz_pcSeparation_entails Θ₁ Θ₂ hΘ₂ h
  refine ⟨θ, hu, fun M _ _ hM ↦ hM.realize_of_entails h₁, fun M _ _ hM ↦ ?_⟩
  simpa only [SentenceInf.realize_not] using
    hM.realize_of_entails (φ := θ.not) (by simpa only [LHom.onBoundedFormulaInf_not] using h₂)

/-- Over an arbitrary language `L` (allowing function symbols), any `L_{ω₁ω}` sentence `φ`
logically equivalent on nonempty structures to a universal sentence `θ` descends along structure
embeddings `f : M ↪[L] N` whenever `M` is nonempty, across arbitrary universes `w` and `w'`. -/
theorem Sentenceω.realize_of_embedding_of_equiv_universal {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M]
    {F : Type*} [FunLike F M N] [EmbeddingLike F M N] [StrongHomClass L F M N]
    {φ θ : L.Sentenceω} (hθ : θ.IsUniversal) (hφθ : φ.Entails θ) (hθφ : θ.Entails φ) (f : F)
    (hN : SentenceInf.Realize φ N) : SentenceInf.Realize φ M := by
  have : Nonempty N := ‹Nonempty M›.map f
  exact hθφ.realize M (hθ.realize_sentence_of_embedding f (hφθ.realize N hN))

/-- Over an arbitrary language `L` (allowing function symbols), any `L_{ω₁ω}` sentence `φ`
logically equivalent on nonempty structures to an existential sentence `θ` ascends along structure
embeddings `f : M ↪[L] N` whenever `M` is nonempty, across arbitrary universes `w` and `w'`. -/
theorem Sentenceω.realize_of_embedding_of_equiv_existential {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M]
    {F : Type*} [FunLike F M N] [EmbeddingLike F M N] [StrongHomClass L F M N]
    {φ θ : L.Sentenceω} (hθ : θ.IsExistential) (hφθ : φ.Entails θ) (hθφ : θ.Entails φ) (f : F)
    (hM : SentenceInf.Realize φ M) : SentenceInf.Realize φ N := by
  have : Nonempty N := ‹Nonempty M›.map f
  exact hθφ.realize N (hθ.realize_sentence_embedding f (hφθ.realize M hM))

end MalitzDuals

/-! ### Concrete completeness and joint-consistency examples -/

namespace Theoryω

open _root_.FirstOrder.Language.Theoryω

section Witnesses

/-- Over the empty language, the singleton theory `{Language.empty.infiniteSentence}` is
`L_{ω₁ω}`-complete: every countable model is countably infinite and therefore bijects with `ℕ`. -/
theorem isComplete_singleton_infiniteSentence_empty :
    IsComplete ({Language.empty.infiniteSentence} : Language.empty.Theoryω) := by
  let : Language.empty.Structure ℕ := Language.emptyStructure
  have hM : ({Language.empty.infiniteSentence} : Language.empty.Theoryω).Model ℕ :=
    (model_singleton_iff (L := Language.empty)).2
      ((realize_infiniteSentence_iff Language.empty).2 inferInstance)
  refine isComplete_of_countable_categorical.{0, 0, 0, 0} (Set.countable_singleton _) hM
    fun N _ _ _ hN ↦ ?_
  have : Infinite N := (realize_infiniteSentence_iff Language.empty).1
    ((model_singleton_iff (L := Language.empty)).1 hN)
  rw [Language.empty.nonempty_equiv_iff]
  simp only [Cardinal.lift_eq_id, Cardinal.mk_eq_aleph0, id_eq]

/-- Over the empty language, the empty `L_{ω₁ω}` theory `∅` is not complete: `Fin 2` refutes
`infiniteSentence` whereas `ℕ` satisfies `infiniteSentence`. -/
theorem not_isComplete_empty_language : ¬ IsComplete (∅ : Language.empty.Theoryω) := by
  intro h
  rcases h.entails_or_entails_not Language.empty.infiniteSentence with hinf | hninf
  · let : Language.empty.Structure (Fin 2) := Language.emptyStructure
    have : Infinite (Fin 2) :=
      (realize_infiniteSentence_iff Language.empty).1 (entails_iff.1 hinf (Fin 2) model_empty)
    exact @Finite.false (Fin 2) this inferInstance
  · let : Language.empty.Structure ℕ := Language.emptyStructure
    have hnat := entails_iff.1 hninf ℕ model_empty
    exact SentenceInf.realize_not.1 hnat
      ((realize_infiniteSentence_iff Language.empty).2 inferInstance)

/-- For arbitrary languages `L₁` and `L₂` (allowing function symbols and in independent universes)
and satisfiable countable theories `T₁ : (Language.empty.sum L₁).Theoryω` and
`T₂ : (Language.empty.sum L₂).Theoryω` entailing the `sumInl`-image of
`Language.empty.infiniteSentence`, their amalgamated union in `Language.empty.sum (L₁.sum L₂)`
admits a countably infinite joint model in every universe `Type w`. -/
theorem exists_countable_infinite_joint_model_over_infiniteSentence
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : (Language.empty.sum L₁).Theoryω} {T₂ : (Language.empty.sum L₂).Theoryω}
    (hT₁ : T₁.Countable) (hT₂ : T₂.Countable)
    (hsat₁ : T₁.IsSatisfiable) (hsat₂ : T₂.IsSatisfiable)
    (hent₁ : T₁.Entails (LHom.sumInl.onBoundedFormulaInf Language.empty.infiniteSentence))
    (hent₂ : T₂.Entails (LHom.sumInl.onBoundedFormulaInf Language.empty.infiniteSentence)) :
    ∃ (M : Type w) (S : (Language.empty.sum (L₁.sum L₂)).Structure M),
      Countable M ∧ Infinite M ∧
      @Model (Language.empty.sum (L₁.sum L₂))
        (((LHom.id Language.empty).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheoryω T₁ ∪
          ((LHom.id Language.empty).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheoryω T₂)
        M S := by
  obtain ⟨M, S, hMc, hMne, hM⟩ :=
    exists_countable_joint_model_of_isComplete.{0, 0, u₁, v₁, u₂, v₂, w}
      isComplete_singleton_infiniteSentence_empty hT₁ hT₂ hsat₁ hsat₂
      (fun φ hφ ↦ Set.mem_singleton_iff.1 hφ ▸ hent₁)
      (fun φ hφ ↦ Set.mem_singleton_iff.1 hφ ▸ hent₂)
  let : (Language.empty.sum (L₁.sum L₂)).Structure M := S
  let g₁ : Language.empty.sum L₁ →ᴸ Language.empty.sum (L₁.sum L₂) :=
    (LHom.id Language.empty).sumMap LHom.sumInl
  let : (Language.empty.sum L₁).Structure M := g₁.reduct M
  have hMT₁ : T₁.Model M := (g₁.onTheoryω_model T₁).1 (model_union_iff.1 hM).1
  have hreal := hent₁.realize hT₁ M hMT₁
  let : Language.empty.Structure M :=
    (LHom.sumInl : Language.empty →ᴸ Language.empty.sum L₁).reduct M
  rw [LHom.realize_sentenceInf_onBoundedFormulaInf, realize_infiniteSentence_iff] at hreal
  exact ⟨M, S, hMc, hreal, hM⟩

private theorem isSatisfiable_insert_infiniteSentence {L : Language.{u, v}} {T : L.Theoryω}
    (hT : T.Countable) {M : Type w} [L.Structure M] [Infinite M] (hM : T.Model M) :
    (insert (LHom.sumInl.onBoundedFormulaInf Language.empty.infiniteSentence)
      ((LHom.sumInr : L →ᴸ Language.empty.sum L).onTheoryω T)).IsSatisfiable := by
  let : Language.empty.Structure M := Language.emptyStructure
  let : (Language.empty.sum L).Structure M := Language.sumStructure Language.empty L M
  have hM' : (insert (LHom.sumInl.onBoundedFormulaInf Language.empty.infiniteSentence)
      ((LHom.sumInr : L →ᴸ Language.empty.sum L).onTheoryω T)).Model M := by
    rw [model_insert_iff, LHom.onTheoryω_model, LHom.realize_sentenceInf_onBoundedFormulaInf,
      realize_infiniteSentence_iff]
    exact ⟨inferInstance, hM⟩
  obtain ⟨M₀, _, _, hM₀ne, hM₀⟩ :=
    hM'.exists_countable_model.{u, v, w, max u v} ((hT.onTheoryω _).insert _)
  exact isSatisfiable_iff.2 ⟨M₀, inferInstance, hM₀ne, hM₀⟩

/-- For arbitrary languages `L₁` and `L₂` (allowing function symbols and in independent universes)
and countable theories `T₁ : L₁.Theoryω` and `T₂ : L₂.Theoryω` admitting infinite models `M₁` and
`M₂` (in arbitrary universes `w₁` and `w₂`), the disjoint-vocabulary union of `T₁` and `T₂` in
`L₁.sum L₂` admits a countably infinite joint model in every universe `Type w`. -/
theorem exists_countable_infinite_joint_model
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theoryω} {T₂ : L₂.Theoryω} (hT₁ : T₁.Countable) (hT₂ : T₂.Countable)
    {M₁ : Type w₁} [L₁.Structure M₁] [Infinite M₁] (hM₁ : T₁.Model M₁)
    {M₂ : Type w₂} [L₂.Structure M₂] [Infinite M₂] (hM₂ : T₂.Model M₂) :
    ∃ (M : Type w) (S : (L₁.sum L₂).Structure M),
      Countable M ∧ Infinite M ∧
      @Model (L₁.sum L₂)
        ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheoryω T₁ ∪
          (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheoryω T₂)
        M S := by
  obtain ⟨M, S, hMc, hMinf, hM⟩ :=
    exists_countable_infinite_joint_model_over_infiniteSentence.{u₁, v₁, u₂, v₂, w}
      ((hT₁.onTheoryω _).insert _) ((hT₂.onTheoryω _).insert _)
      (isSatisfiable_insert_infiniteSentence hT₁ hM₁)
      (isSatisfiable_insert_infiniteSentence hT₂ hM₂)
      (entails_of_mem (.inl rfl)) (entails_of_mem (.inl rfl))
  let : (Language.empty.sum (L₁.sum L₂)).Structure M := S
  let ι : L₁.sum L₂ →ᴸ Language.empty.sum (L₁.sum L₂) := LHom.sumInr
  let : (L₁.sum L₂).Structure M := ι.reduct M
  refine ⟨M, inferInstance, hMc, hMinf, (ι.onTheoryω_model _).1 (hM.mono fun _ hψ ↦ ?_)⟩
  obtain ⟨χ, hχ | hχ, rfl⟩ := LHom.mem_onTheoryω.1 hψ
  · obtain ⟨φ, hφ, rfl⟩ := LHom.mem_onTheoryω.1 hχ
    refine .inl (LHom.mem_onTheoryω.2
      ⟨(LHom.sumInr : L₁ →ᴸ Language.empty.sum L₁).onBoundedFormulaInf φ,
        .inr (LHom.mem_onTheoryω.2 ⟨φ, hφ, rfl⟩), ?_⟩)
    simp only [ι, ← LHom.comp_onBoundedFormulaInf, LHom.sumMap_comp_inr]
  · obtain ⟨φ, hφ, rfl⟩ := LHom.mem_onTheoryω.1 hχ
    refine .inr (LHom.mem_onTheoryω.2
      ⟨(LHom.sumInr : L₂ →ᴸ Language.empty.sum L₂).onBoundedFormulaInf φ,
        .inr (LHom.mem_onTheoryω.2 ⟨φ, hφ, rfl⟩), ?_⟩)
    simp only [ι, ← LHom.comp_onBoundedFormulaInf, LHom.sumMap_comp_inr]

/-- Concrete positive example for `Theoryω.IsComplete` on `ℕ`. -/
theorem exists_nontrivial_isComplete_empty_language :
    ∃ (T : Language.empty.Theoryω) (M : Type) (S : Language.empty.Structure M),
      Nontrivial M ∧ @Model Language.empty T M S ∧ IsComplete T := by
  let : Language.empty.Structure ℕ := Language.emptyStructure
  refine ⟨{Language.empty.infiniteSentence}, ℕ, inferInstance, inferInstance, ?_,
    isComplete_singleton_infiniteSentence_empty⟩
  exact (model_singleton_iff (L := Language.empty)).2
    ((realize_infiniteSentence_iff Language.empty).2 inferInstance)

/-- Concrete negative example for `Theoryω.IsComplete` on `Fin 2`: `∅` is satisfiable on a
nontrivial carrier yet fails to be `L_{ω₁ω}`-complete. -/
theorem exists_nontrivial_not_isComplete_empty_language :
    ∃ (T : Language.empty.Theoryω) (M : Type) (S : Language.empty.Structure M),
      Nontrivial M ∧ @Model Language.empty T M S ∧ T.IsSatisfiable ∧ ¬ IsComplete T :=
  ⟨∅, Fin 2, Language.emptyStructure, inferInstance,
    @model_empty _ (Fin 2) Language.emptyStructure, isSatisfiable_empty,
    not_isComplete_empty_language⟩

/-- Active joint-consistency witness over `{Language.empty.infiniteSentence}`: two countable
relational theories over `Language.empty.sum Language.order`—one requiring a linear order without a
bottom element (witnessed on `ℤ`), the other requiring a linear order with a bottom element
(witnessed on `ℕ`)—are mutually inconsistent in `Language.empty.sum Language.order`, yet their
amalgamated union in `Language.empty.sum (Language.order.sum Language.order)` admits a countable
infinite (`Nontrivial`) joint model via
`Theoryω.exists_countable_infinite_joint_model_over_infiniteSentence`. -/
theorem exists_nontrivial_joint_model_infiniteSentence_order :
    ∃ (T₁ T₂ : (Language.empty.sum Language.order).Theoryω),
      T₁.Countable ∧ T₂.Countable ∧ ¬ (T₁ ∪ T₂).IsSatisfiable ∧
      ∃ (M : Type) (S : (Language.empty.sum (Language.order.sum Language.order)).Structure M),
        Countable M ∧ Nontrivial M ∧ Infinite M ∧
        @Model (Language.empty.sum (Language.order.sum Language.order))
          (((LHom.id Language.empty).sumMap
              (LHom.sumInl : Language.order →ᴸ Language.order.sum Language.order)).onTheoryω T₁ ∪
            ((LHom.id Language.empty).sumMap
              (LHom.sumInr : Language.order →ᴸ Language.order.sum Language.order)).onTheoryω T₂)
          M S := by
  let L_ord := Language.empty.sum Language.order
  let φ_inf : L_ord.Sentenceω := LHom.sumInl.onBoundedFormulaInf Language.empty.infiniteSentence
  let T₁ : L_ord.Theoryω :=
    insert φ_inf
      (BoundedFormula.toOmega '' insert L_ord.noBotOrderSentence L_ord.linearOrderTheory)
  let T₂ : L_ord.Theoryω :=
    insert φ_inf
      (BoundedFormula.toOmega '' insert L_ord.noBotOrderSentence.not L_ord.linearOrderTheory)
  have hlin_fin : L_ord.linearOrderTheory.Finite :=
    ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _)
  have hT₁c : T₁.Countable := ((hlin_fin.insert _).image _).countable.insert _
  have hT₂c : T₂.Countable := ((hlin_fin.insert _).image _).countable.insert _
  have hunsat : ¬ (T₁ ∪ T₂).IsSatisfiable := by
    rw [isSatisfiable_iff]
    rintro ⟨M, _, _, hM⟩
    obtain ⟨hM₁, hM₂⟩ := model_union_iff.1 hM
    have h₁ : SentenceInf.Realize L_ord.noBotOrderSentence.toOmega M :=
      hM₁.realize_of_mem (.inr ⟨L_ord.noBotOrderSentence, .inl rfl, rfl⟩)
    have h₂ : SentenceInf.Realize L_ord.noBotOrderSentence.not.toOmega M :=
      hM₂.realize_of_mem (.inr ⟨L_ord.noBotOrderSentence.not, .inl rfl, rfl⟩)
    rw [Sentence.realize_toInf] at h₁ h₂
    exact (Sentence.realize_not _).1 h₂ h₁
  have hsat₁ : T₁.IsSatisfiable := by
    let : Language.empty.Structure ℤ := Language.emptyStructure
    let : Language.order.Structure ℤ := Language.orderStructure ℤ
    let : L_ord.Structure ℤ := Language.sumStructure Language.empty Language.order ℤ
    refine Model.isSatisfiable (M := ℤ) ?_
    rw [model_insert_iff, model_image_toOmega_iff, Theory.model_insert_iff,
      LHom.realize_sentenceInf_onBoundedFormulaInf, realize_infiniteSentence_iff]
    exact ⟨inferInstance, realize_noBotOrder L_ord ℤ, inferInstance⟩
  have hsat₂ : T₂.IsSatisfiable := by
    let : Language.empty.Structure ℕ := Language.emptyStructure
    let : Language.order.Structure ℕ := Language.orderStructure ℕ
    let : L_ord.Structure ℕ := Language.sumStructure Language.empty Language.order ℕ
    refine Model.isSatisfiable (M := ℕ) ?_
    rw [model_insert_iff, model_image_toOmega_iff, Theory.model_insert_iff,
      LHom.realize_sentenceInf_onBoundedFormulaInf, realize_infiniteSentence_iff]
    exact ⟨inferInstance, (Sentence.realize_not _).2 (mt realize_noBotOrder_iff.1
      fun ⟨h⟩ ↦ let ⟨y, hy⟩ := h 0; hy (Nat.zero_le y)), inferInstance⟩
  obtain ⟨M, S, hMc, hMinf, hM⟩ :=
    exists_countable_infinite_joint_model_over_infiniteSentence.{0, 0, 0, 0, 0}
      hT₁c hT₂c hsat₁ hsat₂ (entails_of_mem (.inl rfl)) (entails_of_mem (.inl rfl))
  exact ⟨T₁, T₂, hT₁c, hT₂c, hunsat, M, S, hMc, inferInstance, hMinf, hM⟩

end Witnesses

end Theoryω

end PaperLib.FirstOrder.Language
