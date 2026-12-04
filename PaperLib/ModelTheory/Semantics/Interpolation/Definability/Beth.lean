/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Semantics.Interpolation.Definability.Basic

import TauCeti.ModelTheory.Infinitary.ConstantAbstraction
import TauCeti.ModelTheory.Interpolation.Craig

/-!
# Beth Definability in $L_{\omega_1\omega}$ and Definability Witnesses

This module proves the relational and functional $L_{\omega_1\omega}$ Beth definability theorems
for countable theories (including four-way `List.TFAE` characterizations across universes and
single-sentence specializations) via projective-class separation
(`FirstOrder.Language.pcSeparation_entails`), and exhibits explicit positive and negative
definability witnesses on the nontrivial two-element carrier `Bool`, all unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.Theoryω.unaryRelLang`,
  `PaperLib.FirstOrder.Language.Theoryω.unaryRelStructure`,
  `PaperLib.FirstOrder.Language.Theoryω.bethPosSentence`,
  `PaperLib.FirstOrder.Language.Theoryω.padoaNegSentence`: minimal unary relational language and
  explicit positive and negative $L_{\omega_1\omega}$ definability witness sentences.

## Main results

- `PaperLib.FirstOrder.Language.Theoryω.explicitlyDefinesRel_of_countable`,
  `PaperLib.FirstOrder.Language.Theoryω.explicitlyDefinesRel_iff_implicitlyDefinesRel`,
  `PaperLib.FirstOrder.Language.Theoryω.beth_definability_rel_tfae`,
  `PaperLib.FirstOrder.Language.Theoryω.explicitlyDefinesFun_of_countable`,
  `PaperLib.FirstOrder.Language.Theoryω.explicitlyDefinesFun_iff_implicitlyDefinesFun`,
  `PaperLib.FirstOrder.Language.Theoryω.beth_definability_fun_tfae`,
  `PaperLib.FirstOrder.Language.Sentenceω.explicitlyDefinesRel_iff_implicitlyDefinesRel`,
  `PaperLib.FirstOrder.Language.Sentenceω.explicitlyDefinesFun_iff_implicitlyDefinesFun`:
  relational and functional $L_{\omega_1\omega}$ Beth definability equivalences and four-way
  `List.TFAE` characterizations for countable theories and single sentences.
- `PaperLib.FirstOrder.Language.Theoryω.realize_bethPosSentence_bool`,
  `PaperLib.FirstOrder.Language.Theoryω.explicitlyDefinesRel_singleton_bethPosSentence`,
  `PaperLib.FirstOrder.Language.Theoryω.implicitlyDefinesRel_singleton_bethPosSentence`,
  `PaperLib.FirstOrder.Language.Theoryω.realize_padoaNegSentence_bool`,
  `PaperLib.FirstOrder.Language.Theoryω.not_implicitlyDefinesRel_singleton_padoaNegSentence`,
  `PaperLib.FirstOrder.Language.Theoryω.not_explicitlyDefinesRel_singleton_padoaNegSentence`:
  explicit satisfiable positive and Padoa-negative definability witnesses on `Bool`.

## References

* E. W. Beth, *On Padoa's Method in the Theory of Definition*, Indagationes Mathematicae 15
  (1953), 330–339, `doi:10.1016/s1385-7258(53)50042-3`.
* E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas*, Fundamenta
  Mathematicae 57 (1965), no. 3, 253–272, `doi:10.4064/fm-57-3-253-272`.
* H. J. Keisler, *Model Theory for Infinitary Logic*, Studies in Logic and the Foundations of
  Mathematics 62, North-Holland, Amsterdam (1971), `doi:10.1016/s0049-237x(08)x7034-x`,
  ISBN 0-7204-2258-2.
* W. Hodges, *Model Theory*, Cambridge University Press (1993),
  `doi:10.1017/cbo9780511551574`, ISBN 978-0-521-30442-9.
* W. Hodges, *A Shorter Model Theory*, Cambridge University Press (1997), ISBN 0-521-58713-1.
* D. Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316855560`.
* A. Padoa, *Essai d'une théorie algébrique des nombres entiers, précédé d'une Introduction
  logique à une théorie déductive quelconque*, Bibliothèque du Congrès International de
  Philosophie 3 (1901), 309–365, `doi:10.5840/wcp11901312`.
-/

public section

universe u v u₁ v₁ w w₁ w₂ w₀

section Beth

open FirstOrder FirstOrder.Language FirstOrder.Language.Theoryω

namespace PaperLib.FirstOrder.Language.Theoryω

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
variable {T : (L.sum L₁).Theoryω} {n : ℕ}

private lemma isExpansionOn_inducedStructure {M : Type w} {N : Type w₁}
    {iML : L.Structure M} {S : (L.sum L₁).Structure M}
    (hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iML S) (e : M ≃ N) :
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl N
      (@Equiv.inducedStructure L M N iML e)
      (@Equiv.inducedStructure (L.sum L₁) M N S e) := by
  refine @LHom.IsExpansionOn.mk L (L.sum L₁) LHom.sumInl N
    (@Equiv.inducedStructure L M N iML e) (@Equiv.inducedStructure (L.sum L₁) M N S e)
    (fun {k} g ys ↦ ?_) (fun {k} P ys ↦ ?_)
  · rw [@Equiv.inducedStructure_funMap (L.sum L₁) M N S e,
      @Equiv.inducedStructure_funMap L M N iML e]
    exact congrArg e (@LHom.map_onFunction L (L.sum L₁) LHom.sumInl M iML S hExp k g (e.symm ∘ ys))
  · rw [@Equiv.inducedStructure_RelMap (L.sum L₁) M N S e,
      @Equiv.inducedStructure_RelMap L M N iML e]
    exact @LHom.map_onRelation L (L.sum L₁) LHom.sumInl M iML S hExp k P (e.symm ∘ ys)

/-- Convert an $L[[Fin m]]$-sentence `θ` into an $m$-variable $L_{\omega_1\omega}$ bounded formula
over `L` with no free variables by abstracting the added constants and relabelling them into the
bound variable slots `Fin m`. -/
private def sentenceWithConstantsToBounded {m : ℕ} (θ : L[[Fin m]].Sentenceω) :
    L.BoundedFormulaω Empty m :=
  (TauCeti.BoundedFormulaInf.relabel (Sum.elim Sum.inr Empty.elim)
    (BoundedFormulaInf.constantsVarsEquiv θ)).mapBound (Fin.cast (Nat.add_zero m))

private lemma realize_sentenceWithConstantsToBounded {m : ℕ} (θ : L[[Fin m]].Sentenceω)
    {M : Type w} [iM : (L.sum L₁).Structure M] (xs : Fin m → M) :
    let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
    let iC : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
    let iML' : L[[Fin m]].Structure M := @withConstantsStructure L M iML (Fin m) iC
    (@LHom.onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl m
        (sentenceWithConstantsToBounded θ)).Realize (M := M) Empty.elim xs ↔
      @SentenceInf.Realize _ ℕ θ M iML' := by
  let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
  let iC : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
  let iML' : L[[Fin m]].Structure M := @withConstantsStructure L M iML (Fin m) iC
  rw [@LHom.realize_onBoundedFormulaInf L (L.sum L₁) ℕ Empty LHom.sumInl M iML iM
    (@LHom.isExpansionOn_reduct L (L.sum L₁) LHom.sumInl M iM) m
    (sentenceWithConstantsToBounded θ) Empty.elim xs]
  dsimp only [sentenceWithConstantsToBounded]
  rw [@BoundedFormulaInf.realize_mapBound L ℕ Empty M iML (m + 0) m (Fin.cast (Nat.add_zero m)),
    @TauCeti.BoundedFormulaInf.realize_relabel L ℕ (Fin m ⊕ Empty) Empty m 0 M iML
      (Sum.elim Sum.inr Empty.elim) (BoundedFormulaInf.constantsVarsEquiv θ) Empty.elim
      (xs ∘ Fin.cast (Nat.add_zero m))]
  have hval : (Sum.elim Empty.elim ((xs ∘ Fin.cast (Nat.add_zero m)) ∘ Fin.castAdd 0) ∘
      Sum.elim Sum.inr Empty.elim) =
      Sum.elim (fun c ↦ @Structure.funMap L[[Fin m]] M iML' 0 (L.con c) default) Empty.elim := by
    funext x
    rcases x with i | e
    · rfl
    · exact e.elim
  have hnat : ((xs ∘ Fin.cast (Nat.add_zero m)) ∘ Fin.natAdd m) = default :=
    Unique.eq_default _
  rw [hval, hnat, SentenceInf.realize_def, FormulaInf.realize_def]
  have hExpC : @LHom.IsExpansionOn L L[[Fin m]] (L.lhomWithConstants (Fin m)) M iML iML' :=
    @withConstants_expansion L M iML (Fin m) iC
  exact @BoundedFormulaInf.realize_constantsVarsEquiv L ℕ Empty (Fin m) 0 M iML iML' hExpC
    θ Empty.elim default

private lemma descend_withConstants_model (hT : T.Countable) {m : ℕ}
    {M : Type w} [iM' : L[[Fin m]].Structure M]
    (S : ((L[[Fin m]]).sum L₁).Structure M)
    (hS : @LHom.IsExpansionOn L[[Fin m]] ((L[[Fin m]]).sum L₁) LHom.sumInl M iM' S)
    (hΘ : @SentenceInf.Realize _ ℕ
      (((L.lhomWithConstants (Fin m)).sumMap (LHom.id L₁)).onBoundedFormulaInf
        (T.conjunction hT)) M S) :
    let iM : L.Structure M := (L.lhomWithConstants (Fin m)).reduct M
    let iL₁ : L₁.Structure M := @LHom.reduct L₁ ((L[[Fin m]]).sum L₁) LHom.sumInr M S
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM (@sumStructure L L₁ M iM iL₁) ∧
      @Theoryω.Model _ T M (@sumStructure L L₁ M iM iL₁) := by
  let iM : L.Structure M := (L.lhomWithConstants (Fin m)).reduct M
  let iL₁ : L₁.Structure M := @LHom.reduct L₁ ((L[[Fin m]]).sum L₁) LHom.sumInr M S
  let T₀ : (L.sum L₁).Structure M := @sumStructure L L₁ M iM iL₁
  let ν : L.sum L₁ →ᴸ (L[[Fin m]]).sum L₁ :=
    (L.lhomWithConstants (Fin m)).sumMap (LHom.id L₁)
  have hExpν : @LHom.IsExpansionOn (L.sum L₁) ((L[[Fin m]]).sum L₁) ν M T₀ S := by
    refine @LHom.IsExpansionOn.mk (L.sum L₁) ((L[[Fin m]]).sum L₁) ν M T₀ S
      (fun {k} g ys ↦ ?_) (fun {k} P ys ↦ ?_)
    · rcases g with g | g
      · exact (@LHom.map_onFunction L[[Fin m]] ((L[[Fin m]]).sum L₁) LHom.sumInl M iM' S hS k
          ((L.lhomWithConstants (Fin m)).onFunction g) ys).trans
          (@LHom.map_onFunction L L[[Fin m]] (L.lhomWithConstants (Fin m)) M iM iM'
            (LHom.isExpansionOn_reduct _ M) k g ys)
      · rfl
    · rcases P with P | P
      · exact (@LHom.map_onRelation L[[Fin m]] ((L[[Fin m]]).sum L₁) LHom.sumInl M iM' S hS k
          ((L.lhomWithConstants (Fin m)).onRelation P) ys).trans
          (@LHom.map_onRelation L L[[Fin m]] (L.lhomWithConstants (Fin m)) M iM iM'
            (LHom.isExpansionOn_reduct _ M) k P ys)
      · rfl
  have hMod : @Theoryω.Model _ T M T₀ := by
    have := (@LHom.realize_sentenceInf_onBoundedFormulaInf _ _ ℕ ν M T₀ S hExpν
      (T.conjunction hT)).1 hΘ
    exact (@Theoryω.realize_conjunction_iff _ T M T₀ hT).1 this
  exact ⟨@LHom.sumInl_isExpansionOn L L₁ M iM iL₁, hMod⟩

private lemma realize_withConstants_sentence_iff (hT : T.Countable) {m : ℕ}
    {M : Type w} [iM : (L.sum L₁).Structure M] [Nonempty M] (hM : T.Model M) (xs : Fin m → M)
    (α : ((L[[Fin m]]).sum L₁).Sentenceω) (θ : L[[Fin m]].Sentenceω)
    (hθ₁ : Sentenceω.Entails
      ((((L.lhomWithConstants (Fin m)).sumMap (LHom.id L₁)).onBoundedFormulaInf
        (T.conjunction hT)) ⊓ α)
      (LHom.sumInl.onBoundedFormulaInf θ))
    (hθ₂ : Sentenceω.Entails
      ((((L.lhomWithConstants (Fin m)).sumMap (LHom.id L₁)).onBoundedFormulaInf
        (T.conjunction hT)) ⊓ α.not)
      (LHom.sumInl.onBoundedFormulaInf θ).not) :
    let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
    let iL₁ : L₁.Structure M := @LHom.reduct L₁ (L.sum L₁) LHom.sumInr M iM
    let iC : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
    let iML' : L[[Fin m]].Structure M := @withConstantsStructure L M iML (Fin m) iC
    let iM' : ((L[[Fin m]]).sum L₁).Structure M := @sumStructure L[[Fin m]] L₁ M iML' iL₁
    @SentenceInf.Realize _ ℕ α M iM' ↔ @SentenceInf.Realize _ ℕ θ M iML' := by
  let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
  let iL₁ : L₁.Structure M := @LHom.reduct L₁ (L.sum L₁) LHom.sumInr M iM
  let iC : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
  let iML' : L[[Fin m]].Structure M := @withConstantsStructure L M iML (Fin m) iC
  let iM' : ((L[[Fin m]]).sum L₁).Structure M := @sumStructure L[[Fin m]] L₁ M iML' iL₁
  let ν : L.sum L₁ →ᴸ (L[[Fin m]]).sum L₁ :=
    (L.lhomWithConstants (Fin m)).sumMap (LHom.id L₁)
  let ι' : L[[Fin m]] →ᴸ (L[[Fin m]]).sum L₁ := LHom.sumInl
  have hExpι' : @LHom.IsExpansionOn L[[Fin m]] ((L[[Fin m]]).sum L₁) ι' M iML' iM' :=
    @LHom.sumInl_isExpansionOn L[[Fin m]] L₁ M iML' iL₁
  have hExpν : @LHom.IsExpansionOn (L.sum L₁) ((L[[Fin m]]).sum L₁) ν M iM iM' := by
    refine @LHom.IsExpansionOn.mk (L.sum L₁) ((L[[Fin m]]).sum L₁) ν M iM iM'
      (fun {k} g ys ↦ ?_) (fun {k} P ys ↦ ?_)
    · rcases g with g | g <;> rfl
    · rcases P with P | P <;> rfl
  have hΘM' : @SentenceInf.Realize _ ℕ (ν.onBoundedFormulaInf (T.conjunction hT)) M iM' :=
    (@LHom.realize_sentenceInf_onBoundedFormulaInf _ _ ℕ ν M iM iM' hExpν _).2
      ((Theoryω.realize_conjunction_iff hT).2 hM)
  constructor
  · intro hα
    have hM'₁ : @SentenceInf.Realize _ ℕ (ν.onBoundedFormulaInf (T.conjunction hT) ⊓ α) M iM' :=
      (@SentenceInf.realize_inf _ ℕ M iM' _ _).2 ⟨hΘM', hα⟩
    exact (@LHom.realize_sentenceInf_onBoundedFormulaInf _ _ ℕ ι' M iML' iM' hExpι' θ).1
      (@Sentenceω.Entails.realize _ _ _ hθ₁ M iM' ‹Nonempty M› hM'₁)
  · intro hθxs
    by_contra hα
    have hM'₂ : @SentenceInf.Realize _ ℕ
        (ν.onBoundedFormulaInf (T.conjunction hT) ⊓ α.not) M iM' :=
      (@SentenceInf.realize_inf _ ℕ M iM' _ _).2
        ⟨hΘM', (@SentenceInf.realize_not _ ℕ M iM' α).2 hα⟩
    have hnot := @Sentenceω.Entails.realize _ _ _ hθ₂ M iM' ‹Nonempty M› hM'₂
    have hθ' := (@LHom.realize_sentenceInf_onBoundedFormulaInf _ _ ℕ ι' M iML' iM' hExpι' θ).2 hθxs
    exact (@SentenceInf.realize_not _ ℕ M iM' _).1 hnot hθ'

private lemma realize_sumInl_con_term {m : ℕ} {M : Type w} [iM' : L[[Fin m]].Structure M]
    (S : ((L[[Fin m]]).sum L₁).Structure M)
    (hS : @LHom.IsExpansionOn L[[Fin m]] ((L[[Fin m]]).sum L₁) LHom.sumInl M iM' S)
    (i : Fin m) :
    @Term.realize _ M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        ((LHom.sumInl : L[[Fin m]] →ᴸ (L[[Fin m]]).sum L₁).onTerm (L.con i).term) =
      (L.con i : M) := by
  rw [@LHom.realize_onTerm _ _ M iM' (Empty ⊕ Fin 0) S LHom.sumInl hS (L.con i).term
    (Sum.elim Empty.elim default), @Term.realize_constants _ M iM']

/-- **Countable-model relational Beth definability.** If a countable $L_{\omega_1\omega}$ theory
`T` implicitly determines an $n$-ary relation symbol `R` on all countable nonempty `L`-structures
in `Type w₀`, then `T` explicitly defines `R`. -/
theorem explicitlyDefinesRel_of_countable {R : L₁.Relations n} (hT : T.Countable)
    (h : ∀ (M : Type w₀) [iM : L.Structure M] [Nonempty M] [Countable M]
      (S₁ S₂ : (L.sum L₁).Structure M),
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
      @Theoryω.Model _ T M S₁ → @Theoryω.Model _ T M S₂ →
      ∀ xs : Fin n → M,
        @Structure.RelMap _ M S₁ n (Sum.inr R) xs ↔
          @Structure.RelMap _ M S₂ n (Sum.inr R) xs) :
    ExplicitlyDefinesRel T R := by
  -- Step 1: reduce implicit definability to disjointness of projective classes over `L[[Fin n]]`.
  let Θ : (L.sum L₁).Sentenceω := T.conjunction hT
  let ν : L.sum L₁ →ᴸ (L[[Fin n]]).sum L₁ :=
    (L.lhomWithConstants (Fin n)).sumMap (LHom.id L₁)
  let ι' : L[[Fin n]] →ᴸ (L[[Fin n]]).sum L₁ := LHom.sumInl
  let α : ((L[[Fin n]]).sum L₁).Sentenceω :=
    BoundedFormulaInf.rel (Sum.inr R) fun i ↦ ι'.onTerm (L.con i).term
  have hdisj : ∀ (M : Type w₀) [iM' : L[[Fin n]].Structure M] [Nonempty M] [Countable M],
      ι'.PCMem (ν.onBoundedFormulaInf Θ ⊓ α) M →
        ¬ ι'.PCMem (ν.onBoundedFormulaInf Θ ⊓ α.not) M := by
    intro M iM' hne hcnt hPC₁ hPC₂
    obtain ⟨S₁, hS₁, hΘ₁⟩ := LHom.pcMem_iff.1 hPC₁
    obtain ⟨S₂, hS₂, hΘ₂⟩ := LHom.pcMem_iff.1 hPC₂
    have hΘ₁' := (@SentenceInf.realize_inf _ ℕ M S₁ _ _).1 hΘ₁
    have hΘ₂' := (@SentenceInf.realize_inf _ ℕ M S₂ _ _).1 hΘ₂
    let iM : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
    obtain ⟨hExp₁, hMod₁⟩ := descend_withConstants_model hT S₁ hS₁ hΘ₁'.1
    obtain ⟨hExp₂, hMod₂⟩ := descend_withConstants_model hT S₂ hS₂ hΘ₂'.1
    let xs : Fin n → M := fun i ↦ (L.con i : M)
    have hαEval (S : ((L[[Fin n]]).sum L₁).Structure M)
        (hS : @LHom.IsExpansionOn L[[Fin n]] ((L[[Fin n]]).sum L₁) ι' M iM' S) :
        @SentenceInf.Realize _ ℕ α M S ↔ @Structure.RelMap _ M S n (Sum.inr R) xs := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
      change @Structure.RelMap _ M S n (Sum.inr R)
        (fun i ↦ @Term.realize _ M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
          (ι'.onTerm (L.con i).term)) ↔ _
      have hterms : (fun i ↦ @Term.realize _ M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
          (ι'.onTerm (L.con i).term)) = xs :=
        funext fun i ↦ realize_sumInl_con_term S hS i
      rw [hterms]
    have hα₁ : @Structure.RelMap _ M S₁ n (Sum.inr R) xs := (hαEval S₁ hS₁).1 hΘ₁'.2
    have hα₂ : ¬ @Structure.RelMap _ M S₂ n (Sum.inr R) xs :=
      mt (hαEval S₂ hS₂).2 ((@SentenceInf.realize_not _ ℕ M S₂ α).1 hΘ₂'.2)
    exact hα₂ ((@h M iM hne hcnt _ _ hExp₁ hExp₂ hMod₁ hMod₂ xs).1 hα₁)
  -- Step 2: obtain a separator `θ` over `L[[Fin n]]` and abstract its constants into bound vars.
  obtain ⟨θ, hθ₁, hθ₂⟩ := pcSeparation_entails (ν.onBoundedFormulaInf Θ ⊓ α)
    (ν.onBoundedFormulaInf Θ ⊓ α.not) hdisj
  refine explicitlyDefinesRel_iff.2
    ⟨sentenceWithConstantsToBounded θ, Theoryω.entails_iff.2 fun M iM _ hM ↦ ?_⟩
  let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
  let iL₁ : L₁.Structure M := @LHom.reduct L₁ (L.sum L₁) LHom.sumInr M iM
  simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls,
    BoundedFormulaInf.realize_iff]
  intro xs
  let iC : (constantsOn (Fin n)).Structure M := constantsOn.structure xs
  let iML' : L[[Fin n]].Structure M := @withConstantsStructure L M iML (Fin n) iC
  let iM' : ((L[[Fin n]]).sum L₁).Structure M := @sumStructure L[[Fin n]] L₁ M iML' iL₁
  have hExpι' : @LHom.IsExpansionOn L[[Fin n]] ((L[[Fin n]]).sum L₁) ι' M iML' iM' :=
    @LHom.sumInl_isExpansionOn L[[Fin n]] L₁ M iML' iL₁
  have hαM' : @SentenceInf.Realize _ ℕ α M iM' ↔
      @Structure.RelMap _ M iM n (Sum.inr R) xs := by
    rw [SentenceInf.realize_def, FormulaInf.realize_def]
    change @Structure.RelMap _ M iM' n (Sum.inr R)
      (fun i ↦ @Term.realize _ M iM' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (ι'.onTerm (L.con i).term)) ↔ _
    have hterms : (fun i ↦ @Term.realize _ M iM' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (ι'.onTerm (L.con i).term)) = xs :=
      funext fun i ↦ realize_sumInl_con_term iM' hExpι' i
    rw [hterms]
    rfl
  have hRelLhs : ((BoundedFormulaInf.rel (LHom.sumInr.onRelation R) fun i ↦
      Term.var (Sum.inr i) : (L.sum L₁).BoundedFormulaω Empty n)).Realize Empty.elim xs ↔
      @Structure.RelMap _ M iM n (Sum.inr R) xs := by
    change @Structure.RelMap _ M iM n (Sum.inr R)
      (fun i ↦ @Term.realize _ M iM _ (Sum.elim Empty.elim xs) (Term.var (Sum.inr i))) ↔ _
    rfl
  exact hRelLhs.trans (hαM'.symm.trans
    ((realize_withConstants_sentence_iff hT hM xs α θ hθ₁ hθ₂).trans
      (realize_sentenceWithConstantsToBounded θ xs).symm))

/-- **Relational $L_{\omega_1\omega}$ Beth definability theorem.**
For a countable $L_{\omega_1\omega}$ theory `T : (L.sum L₁).Theoryω`, `T` explicitly defines an
$n$-ary relation symbol `R` of `L₁` over `L` if and only if `T` implicitly defines `R`. -/
theorem explicitlyDefinesRel_iff_implicitlyDefinesRel {R : L₁.Relations n} (hT : T.Countable) :
    ExplicitlyDefinesRel T R ↔ ImplicitlyDefinesRel T R :=
  ⟨ExplicitlyDefinesRel.implicitlyDefinesRel, fun hImp ↦
    explicitlyDefinesRel_of_countable.{u, v, u₁, v₁, max u v u₁ v₁} hT
      fun M _ _ _ S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ ↦
        implicitlyDefinesRel_iff.1 hImp M S₁ S₂ hExp₁ hExp₂ hM₁ hM₂⟩

private lemma exists_uliftShrink_iso {M : Type w₀} [iM : L.Structure M] [Nonempty M]
    [Countable M] {S₁ S₂ : (L.sum L₁).Structure M}
    (hExp₁ : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁)
    (hExp₂ : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂)
    (hMod₁ : @Theoryω.Model _ T M S₁) (hMod₂ : @Theoryω.Model _ T M S₂) :
    ∃ (M₁ : Type w₁) (M₂ : Type w₂) (iM₁L : L.Structure M₁) (iM₁ : (L.sum L₁).Structure M₁)
      (iM₂L : L.Structure M₂) (iM₂ : (L.sum L₁).Structure M₂)
      (e₁ : M ≃ M₁) (e₂ : M ≃ M₂) (iso : @Language.Equiv L M₁ M₂ iM₁L iM₂L),
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M₁ iM₁L iM₁ ∧ Nonempty M₁ ∧
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M₂ iM₂L iM₂ ∧ Nonempty M₂ ∧
      @Theoryω.Model _ T M₁ iM₁ ∧ @Theoryω.Model _ T M₂ iM₂ ∧
      (∀ (k : ℕ) (R : L₁.Relations k) (xs : Fin k → M),
        (@Structure.RelMap _ M₁ iM₁ k (Sum.inr R) (e₁ ∘ xs) ↔
          @Structure.RelMap _ M S₁ k (Sum.inr R) xs) ∧
        (@Structure.RelMap _ M₂ iM₂ k (Sum.inr R) (iso ∘ e₁ ∘ xs) ↔
          @Structure.RelMap _ M S₂ k (Sum.inr R) xs)) ∧
      (∀ (k : ℕ) (f : L₁.Functions k) (xs : Fin k → M),
        iso (@Structure.funMap _ M₁ iM₁ k (Sum.inr f) (e₁ ∘ xs)) =
          e₂ (@Structure.funMap _ M S₁ k (Sum.inr f) xs) ∧
        @Structure.funMap _ M₂ iM₂ k (Sum.inr f) (iso ∘ e₁ ∘ xs) =
          e₂ (@Structure.funMap _ M S₂ k (Sum.inr f) xs)) := by
  let e₁ : M ≃ ULift.{w₁} (Shrink.{0} M) :=
    (equivShrink.{0} M).trans _root_.Equiv.ulift.symm
  let e₂ : M ≃ ULift.{w₂} (Shrink.{0} M) :=
    (equivShrink.{0} M).trans _root_.Equiv.ulift.symm
  let iM₁L : L.Structure (ULift.{w₁} (Shrink.{0} M)) := e₁.inducedStructure
  let iM₂L : L.Structure (ULift.{w₂} (Shrink.{0} M)) := e₂.inducedStructure
  let iM₁ : (L.sum L₁).Structure (ULift.{w₁} (Shrink.{0} M)) :=
    @Equiv.inducedStructure (L.sum L₁) M _ S₁ e₁
  let iM₂ : (L.sum L₁).Structure (ULift.{w₂} (Shrink.{0} M)) :=
    @Equiv.inducedStructure (L.sum L₁) M _ S₂ e₂
  have hModM₁ : @Theoryω.Model _ T _ iM₁ :=
    (@StrongHomClass.theoryω_model_iff _ M _ S₁ iM₁ _ _ _
      (@Equiv.inducedStructureEquiv (L.sum L₁) M _ S₁ e₁) T).1 hMod₁
  have hModM₂ : @Theoryω.Model _ T _ iM₂ :=
    (@StrongHomClass.theoryω_model_iff _ M _ S₂ iM₂ _ _ _
      (@Equiv.inducedStructureEquiv (L.sum L₁) M _ S₂ e₂) T).1 hMod₂
  let iso : @Language.Equiv L (ULift.{w₁} (Shrink.{0} M)) (ULift.{w₂} (Shrink.{0} M))
      iM₁L iM₂L :=
    (@Equiv.inducedStructureEquiv L M _ iM e₂).comp
      (@Equiv.inducedStructureEquiv L M _ iM e₁).symm
  have hc₁ {k} (xs : Fin k → M) : (e₁.symm ∘ e₁ ∘ xs) = xs :=
    funext fun i ↦ e₁.symm_apply_apply (xs i)
  have hc₂ {k} (xs : Fin k → M) : (e₂.symm ∘ iso ∘ e₁ ∘ xs) = xs := funext fun i ↦ by
    change e₂.symm (e₂ (e₁.symm (e₁ (xs i)))) = xs i
    rw [e₁.symm_apply_apply, e₂.symm_apply_apply]
  refine ⟨_, _, iM₁L, iM₁, iM₂L, iM₂, e₁, e₂, iso,
    isExpansionOn_inducedStructure hExp₁ e₁, e₁.symm.nonempty,
    isExpansionOn_inducedStructure hExp₂ e₂, e₂.symm.nonempty,
    hModM₁, hModM₂, fun k R xs ↦ ?_, fun k f xs ↦ ⟨?_, ?_⟩⟩
  · exact ⟨by change @Structure.RelMap _ M S₁ k (Sum.inr R) (e₁.symm ∘ e₁ ∘ xs) ↔ _; rw [hc₁],
      by change @Structure.RelMap _ M S₂ k (Sum.inr R) (e₂.symm ∘ iso ∘ e₁ ∘ xs) ↔ _; rw [hc₂]⟩
  · change e₂ (e₁.symm (e₁ (@Structure.funMap _ M S₁ k (Sum.inr f) (e₁.symm ∘ e₁ ∘ xs)))) = _
    rw [e₁.symm_apply_apply, hc₁]
  · change e₂ (@Structure.funMap _ M S₂ k (Sum.inr f) (e₂.symm ∘ iso ∘ e₁ ∘ xs)) = _
    rw [hc₂]

/-- **Four-way relational $L_{\omega_1\omega}$ Beth definability (`List.TFAE`).**
For a countable $L_{\omega_1\omega}$ theory `T : (L.sum L₁).Theoryω` and an $n$-ary relation symbol
`R : L₁.Relations n`, the following are equivalent across arbitrary universes `w₀`, `w₁`, `w₂`:
1. `Theoryω.ExplicitlyDefinesRel T R`;
2. `Theoryω.ImplicitlyDefinesRel T R`;
3. implicit definability of `R` on countable nonempty `L`-structures in `Type w₀`;
4. preservation of `R` along every `L`-isomorphism between the `L`-structures expanded along
   `LHom.sumInl` by two nonempty models of `T` in `Type w₁` and `Type w₂`. -/
theorem beth_definability_rel_tfae {R : L₁.Relations n} (hT : T.Countable) :
    [ExplicitlyDefinesRel T R,
      ImplicitlyDefinesRel T R,
      ∀ (M : Type w₀) [iM : L.Structure M] [Nonempty M] [Countable M]
        (S₁ S₂ : (L.sum L₁).Structure M),
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
        @Theoryω.Model _ T M S₁ → @Theoryω.Model _ T M S₂ →
        ∀ xs : Fin n → M,
          @Structure.RelMap _ M S₁ n (Sum.inr R) xs ↔
            @Structure.RelMap _ M S₂ n (Sum.inr R) xs,
      ∀ (M₁ : Type w₁) (M₂ : Type w₂) [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
        [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁] [Nonempty M₁]
        [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
        [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂] [Nonempty M₂],
        T.Model M₁ → T.Model M₂ → ∀ (e : M₁ ≃[L] M₂) (xs : Fin n → M₁),
          @Structure.RelMap (L.sum L₁) M₁ iM₁ n (Sum.inr R) xs ↔
            @Structure.RelMap (L.sum L₁) M₂ iM₂ n (Sum.inr R) (e ∘ xs)].TFAE := by
  tfae_have 1 → 2 := ExplicitlyDefinesRel.implicitlyDefinesRel
  tfae_have 2 → 1 := (explicitlyDefinesRel_iff_implicitlyDefinesRel hT).2
  tfae_have 1 → 4 := fun h M₁ M₂ _ _ _ _ _ _ _ _ hM₁ hM₂ e xs ↦
    h.equiv_relMap_iff hT hM₁ hM₂ e xs
  tfae_have 4 → 3 := by
    intro h M iM _ _ S₁ S₂ hExp₁ hExp₂ hMod₁ hMod₂ xs
    obtain ⟨M₁, M₂, iM₁L, iM₁, iM₂L, iM₂, e₁, _, iso, hE₁, hne₁, hE₂, hne₂, hM₁, hM₂, hR, _⟩ :=
      exists_uliftShrink_iso.{u, v, u₁, v₁, w₁, w₂, w₀} hExp₁ hExp₂ hMod₁ hMod₂
    obtain ⟨hR₁, hR₂⟩ := hR n R xs
    exact hR₁.symm.trans ((@h M₁ M₂ iM₁L iM₁ hE₁ hne₁ iM₂L iM₂ hE₂ hne₂ hM₁ hM₂ iso
      (e₁ ∘ xs)).trans hR₂)
  tfae_have 3 → 1 := explicitlyDefinesRel_of_countable hT
  tfae_finish

/-- **Countable-model functional Beth definability.** If a countable $L_{\omega_1\omega}$ theory
`T` implicitly determines an $n$-ary function symbol `f` on all countable nonempty `L`-structures
in `Type w₀`, then `T` explicitly defines `f`. -/
theorem explicitlyDefinesFun_of_countable {f : L₁.Functions n} (hT : T.Countable)
    (h : ∀ (M : Type w₀) [iM : L.Structure M] [Nonempty M] [Countable M]
      (S₁ S₂ : (L.sum L₁).Structure M),
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
      @Theoryω.Model _ T M S₁ → @Theoryω.Model _ T M S₂ →
      ∀ xs : Fin n → M,
        @Structure.funMap _ M S₁ n (Sum.inr f) xs =
          @Structure.funMap _ M S₂ n (Sum.inr f) xs) :
    ExplicitlyDefinesFun T f := by
  -- Step 1: reduce implicit definability to disjointness of projective classes over
  -- `L[[Fin (n + 1)]]`.
  let Θ : (L.sum L₁).Sentenceω := T.conjunction hT
  let ν : L.sum L₁ →ᴸ (L[[Fin (n + 1)]]).sum L₁ :=
    (L.lhomWithConstants (Fin (n + 1))).sumMap (LHom.id L₁)
  let ι' : L[[Fin (n + 1)]] →ᴸ (L[[Fin (n + 1)]]).sum L₁ := LHom.sumInl
  let α : ((L[[Fin (n + 1)]]).sum L₁).Sentenceω :=
    BoundedFormulaInf.equal
      (Term.func (Sum.inr f) fun i ↦ ι'.onTerm (L.con i.castSucc).term)
      (ι'.onTerm (L.con (Fin.last n)).term)
  have hdisj : ∀ (M : Type w₀) [iM' : L[[Fin (n + 1)]].Structure M] [Nonempty M] [Countable M],
      ι'.PCMem (ν.onBoundedFormulaInf Θ ⊓ α) M →
        ¬ ι'.PCMem (ν.onBoundedFormulaInf Θ ⊓ α.not) M := by
    intro M iM' hne hcnt hPC₁ hPC₂
    obtain ⟨S₁, hS₁, hΘ₁⟩ := LHom.pcMem_iff.1 hPC₁
    obtain ⟨S₂, hS₂, hΘ₂⟩ := LHom.pcMem_iff.1 hPC₂
    have hΘ₁' := (@SentenceInf.realize_inf _ ℕ M S₁ _ _).1 hΘ₁
    have hΘ₂' := (@SentenceInf.realize_inf _ ℕ M S₂ _ _).1 hΘ₂
    let iM : L.Structure M := (L.lhomWithConstants (Fin (n + 1))).reduct M
    obtain ⟨hExp₁, hMod₁⟩ := descend_withConstants_model hT S₁ hS₁ hΘ₁'.1
    obtain ⟨hExp₂, hMod₂⟩ := descend_withConstants_model hT S₂ hS₂ hΘ₂'.1
    let xs : Fin n → M := fun i ↦ (L.con i.castSucc : M)
    let y : M := (L.con (Fin.last n) : M)
    have hαEval (S : ((L[[Fin (n + 1)]]).sum L₁).Structure M)
        (hS : @LHom.IsExpansionOn L[[Fin (n + 1)]] ((L[[Fin (n + 1)]]).sum L₁) ι' M iM' S) :
        @SentenceInf.Realize _ ℕ α M S ↔ @Structure.funMap _ M S n (Sum.inr f) xs = y := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
      change @Term.realize _ M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
          (Term.func (LHom.sumInr.onFunction f) fun i ↦ ι'.onTerm (L.con i.castSucc).term) =
        @Term.realize _ M S (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
          (ι'.onTerm (L.con (Fin.last n)).term) ↔ _
      rw [Term.realize_func, realize_sumInl_con_term S hS (Fin.last n)]
      have hterms : (fun i : Fin n ↦ @Term.realize _ M S (Empty ⊕ Fin 0)
          (Sum.elim Empty.elim default) (ι'.onTerm (L.con i.castSucc).term)) = xs :=
        funext fun i ↦ realize_sumInl_con_term S hS i.castSucc
      rw [hterms]
      rfl
    have hα₁ : @Structure.funMap _ M S₁ n (Sum.inr f) xs = y := (hαEval S₁ hS₁).1 hΘ₁'.2
    have hα₂ : @Structure.funMap _ M S₂ n (Sum.inr f) xs ≠ y :=
      mt (hαEval S₂ hS₂).2 ((@SentenceInf.realize_not _ ℕ M S₂ α).1 hΘ₂'.2)
    exact hα₂ ((@h M iM hne hcnt _ _ hExp₁ hExp₂ hMod₁ hMod₂ xs).symm.trans hα₁)
  -- Step 2: obtain a separator `θ` over `L[[Fin (n + 1)]]` and abstract its constants.
  obtain ⟨θ, hθ₁, hθ₂⟩ := pcSeparation_entails (ν.onBoundedFormulaInf Θ ⊓ α)
    (ν.onBoundedFormulaInf Θ ⊓ α.not) hdisj
  refine explicitlyDefinesFun_iff.2
    ⟨sentenceWithConstantsToBounded θ, Theoryω.entails_iff.2 fun M iM _ hM ↦ ?_⟩
  let iML : L.Structure M := @LHom.reduct L (L.sum L₁) LHom.sumInl M iM
  let iL₁ : L₁.Structure M := @LHom.reduct L₁ (L.sum L₁) LHom.sumInr M iM
  simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls,
    BoundedFormulaInf.realize_iff]
  intro xs
  let iC : (constantsOn (Fin (n + 1))).Structure M := constantsOn.structure xs
  let iML' : L[[Fin (n + 1)]].Structure M := @withConstantsStructure L M iML (Fin (n + 1)) iC
  let iM' : ((L[[Fin (n + 1)]]).sum L₁).Structure M := @sumStructure L[[Fin (n + 1)]] L₁ M iML' iL₁
  have hExpι' : @LHom.IsExpansionOn L[[Fin (n + 1)]] ((L[[Fin (n + 1)]]).sum L₁) ι' M iML' iM' :=
    @LHom.sumInl_isExpansionOn L[[Fin (n + 1)]] L₁ M iML' iL₁
  have hαM' : @SentenceInf.Realize _ ℕ α M iM' ↔
      @Structure.funMap _ M iM n (Sum.inr f) (fun i ↦ xs i.castSucc) = xs (Fin.last n) := by
    rw [SentenceInf.realize_def, FormulaInf.realize_def]
    change @Term.realize _ M iM' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (Term.func (LHom.sumInr.onFunction f) fun i ↦ ι'.onTerm (L.con i.castSucc).term) =
      @Term.realize _ M iM' (Empty ⊕ Fin 0) (Sum.elim Empty.elim default)
        (ι'.onTerm (L.con (Fin.last n)).term) ↔ _
    rw [Term.realize_func, realize_sumInl_con_term iM' hExpι' (Fin.last n)]
    have hterms : (fun i : Fin n ↦ @Term.realize _ M iM' (Empty ⊕ Fin 0)
        (Sum.elim Empty.elim default) (ι'.onTerm (L.con i.castSucc).term)) =
        fun i ↦ xs i.castSucc :=
      funext fun i ↦ realize_sumInl_con_term iM' hExpι' i.castSucc
    rw [hterms]
    rfl
  have hEqLhs : ((BoundedFormulaInf.equal
      (Term.func (LHom.sumInr.onFunction f) fun i ↦ Term.var (Sum.inr i.castSucc))
      (Term.var (Sum.inr (Fin.last n))) :
        (L.sum L₁).BoundedFormulaω Empty (n + 1))).Realize Empty.elim xs ↔
      @Structure.funMap _ M iM n (Sum.inr f) (fun i ↦ xs i.castSucc) = xs (Fin.last n) := by
    change @Term.realize _ M iM _ (Sum.elim Empty.elim xs)
        (Term.func (LHom.sumInr.onFunction f) fun i ↦ Term.var (Sum.inr i.castSucc)) =
      @Term.realize _ M iM _ (Sum.elim Empty.elim xs) (Term.var (Sum.inr (Fin.last n))) ↔ _
    rw [Term.realize_func]
    rfl
  exact hEqLhs.trans (hαM'.symm.trans
    ((realize_withConstants_sentence_iff hT hM xs α θ hθ₁ hθ₂).trans
      (realize_sentenceWithConstantsToBounded θ xs).symm))

/-- **Functional $L_{\omega_1\omega}$ Beth definability theorem.**
For a countable $L_{\omega_1\omega}$ theory `T : (L.sum L₁).Theoryω`, `T` explicitly defines an
$n$-ary function symbol `f` of `L₁` over `L` if and only if `T` implicitly defines `f`. -/
theorem explicitlyDefinesFun_iff_implicitlyDefinesFun {f : L₁.Functions n} (hT : T.Countable) :
    ExplicitlyDefinesFun T f ↔ ImplicitlyDefinesFun T f :=
  ⟨ExplicitlyDefinesFun.implicitlyDefinesFun, fun hImp ↦
    explicitlyDefinesFun_of_countable.{u, v, u₁, v₁, max u v u₁ v₁} hT
      fun M _ _ _ S₁ S₂ hExp₁ hExp₂ hM₁ hM₂ ↦
        implicitlyDefinesFun_iff.1 hImp M S₁ S₂ hExp₁ hExp₂ hM₁ hM₂⟩

/-- **Four-way functional $L_{\omega_1\omega}$ Beth definability (`List.TFAE`).**
For a countable $L_{\omega_1\omega}$ theory `T : (L.sum L₁).Theoryω` and an $n$-ary function symbol
`f : L₁.Functions n`, the following are equivalent across arbitrary universes `w₀`, `w₁`, `w₂`:
1. `Theoryω.ExplicitlyDefinesFun T f`;
2. `Theoryω.ImplicitlyDefinesFun T f`;
3. implicit definability of `f` on countable nonempty `L`-structures in `Type w₀`;
4. equivariance of `f` along every `L`-isomorphism between the `L`-structures expanded along
   `LHom.sumInl` by two nonempty models of `T` in `Type w₁` and `Type w₂`. -/
theorem beth_definability_fun_tfae {f : L₁.Functions n} (hT : T.Countable) :
    [ExplicitlyDefinesFun T f,
      ImplicitlyDefinesFun T f,
      ∀ (M : Type w₀) [iM : L.Structure M] [Nonempty M] [Countable M]
        (S₁ S₂ : (L.sum L₁).Structure M),
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
        @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
        @Theoryω.Model _ T M S₁ → @Theoryω.Model _ T M S₂ →
        ∀ xs : Fin n → M,
          @Structure.funMap _ M S₁ n (Sum.inr f) xs =
            @Structure.funMap _ M S₂ n (Sum.inr f) xs,
      ∀ (M₁ : Type w₁) (M₂ : Type w₂) [L.Structure M₁] [iM₁ : (L.sum L₁).Structure M₁]
        [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₁] [Nonempty M₁]
        [L.Structure M₂] [iM₂ : (L.sum L₁).Structure M₂]
        [(LHom.sumInl : L →ᴸ L.sum L₁).IsExpansionOn M₂] [Nonempty M₂],
        T.Model M₁ → T.Model M₂ → ∀ (e : M₁ ≃[L] M₂) (xs : Fin n → M₁),
          e (@Structure.funMap (L.sum L₁) M₁ iM₁ n (Sum.inr f) xs) =
            @Structure.funMap (L.sum L₁) M₂ iM₂ n (Sum.inr f) (e ∘ xs)].TFAE := by
  tfae_have 1 → 2 := ExplicitlyDefinesFun.implicitlyDefinesFun
  tfae_have 2 → 1 := (explicitlyDefinesFun_iff_implicitlyDefinesFun hT).2
  tfae_have 1 → 4 := fun h M₁ M₂ _ _ _ _ _ _ _ _ hM₁ hM₂ e xs ↦
    h.equiv_funMap_eq hT hM₁ hM₂ e xs
  tfae_have 4 → 3 := by
    intro h M iM _ _ S₁ S₂ hExp₁ hExp₂ hMod₁ hMod₂ xs
    obtain ⟨M₁, M₂, iM₁L, iM₁, iM₂L, iM₂, e₁, e₂, iso, hE₁, hne₁, hE₂, hne₂, hM₁, hM₂, _, hF⟩ :=
      exists_uliftShrink_iso.{u, v, u₁, v₁, w₁, w₂, w₀} hExp₁ hExp₂ hMod₁ hMod₂
    obtain ⟨hF₁, hF₂⟩ := hF n f xs
    have hiso := @h M₁ M₂ iM₁L iM₁ hE₁ hne₁ iM₂L iM₂ hE₂ hne₂ hM₁ hM₂ iso (e₁ ∘ xs)
    rw [hF₁, hF₂] at hiso
    exact e₂.injective hiso
  tfae_have 3 → 1 := explicitlyDefinesFun_of_countable hT
  tfae_finish

end PaperLib.FirstOrder.Language.Theoryω

end Beth

/-! ### Single-sentence Beth definability -/

section SentenceBeth

open FirstOrder FirstOrder.Language FirstOrder.Language.Sentenceω

namespace PaperLib.FirstOrder.Language.Sentenceω

variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
variable {φ : (L.sum L₁).Sentenceω} {n : ℕ}

/-- Single-sentence relational Beth definability in $L_{\omega_1\omega}$. -/
theorem explicitlyDefinesRel_iff_implicitlyDefinesRel {R : L₁.Relations n} :
    ExplicitlyDefinesRel φ R ↔ ImplicitlyDefinesRel φ R :=
  explicitlyDefinesRel_iff.trans
    ((Theoryω.explicitlyDefinesRel_iff_implicitlyDefinesRel (Set.countable_singleton φ)).trans
      implicitlyDefinesRel_iff.symm)

/-- Single-sentence functional Beth definability in $L_{\omega_1\omega}$. -/
theorem explicitlyDefinesFun_iff_implicitlyDefinesFun {f : L₁.Functions n} :
    ExplicitlyDefinesFun φ f ↔ ImplicitlyDefinesFun φ f :=
  explicitlyDefinesFun_iff.trans
    ((Theoryω.explicitlyDefinesFun_iff_implicitlyDefinesFun (Set.countable_singleton φ)).trans
      implicitlyDefinesFun_iff.symm)

end PaperLib.FirstOrder.Language.Sentenceω

end SentenceBeth

/-! ### Nontrivial positive and negative witnesses on `Bool` -/

section Witnesses

open FirstOrder FirstOrder.Language FirstOrder.Language.Theoryω

namespace PaperLib.FirstOrder.Language.Theoryω

/-- Minimal relational language with a single unary relation symbol `() : unaryRelLang.Relations 1`
and no function symbols or relations of other arities. -/
@[expose]
def unaryRelLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- Unfolding lemma for `Theoryω.unaryRelLang`. -/
theorem unaryRelLang_def :
    unaryRelLang = ⟨fun _ ↦ Empty, fun | 1 => Unit | _ => Empty⟩ :=
  rfl

/-- Equip any carrier `M` with a `unaryRelLang`-structure interpreting the unique unary relation
symbol by `p : M → Prop`. -/
@[expose, instance_reducible]
def unaryRelStructure (M : Type*) (p : M → Prop) : unaryRelLang.Structure M where
  funMap f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, () => p (xs 0)
    | 0, r => Empty.elim r
    | _ + 2, r => Empty.elim r

/-- Unfolding lemma for `Theoryω.unaryRelStructure`. -/
theorem unaryRelStructure_def (M : Type*) (p : M → Prop) :
    unaryRelStructure M p = ⟨fun f ↦ Empty.elim f, fun {n} r xs ↦
      match n, r with | 1, () => p (xs 0) | 0, r => Empty.elim r | _ + 2, r => Empty.elim r⟩ :=
  rfl

/-- Function interpretation of `Theoryω.unaryRelStructure` (vacuous since `unaryRelLang` is
relational). -/
@[simp]
lemma unaryRelStructure_funMap (M : Type*) (p : M → Prop) {n : ℕ}
    (f : unaryRelLang.Functions n) (xs : Fin n → M) :
    (unaryRelStructure M p).funMap f xs = Empty.elim f := by
  cases f

/-- Unary relation interpretation of `Theoryω.unaryRelStructure`: the unique unary symbol holds at
`xs` if and only if `p (xs 0)`. -/
@[simp]
lemma unaryRelStructure_relMap_one (M : Type*) (p : M → Prop) (xs : Fin 1 → M) :
    @Structure.RelMap unaryRelLang M (unaryRelStructure M p) 1 () xs ↔ p (xs 0) :=
  Iff.rfl

/-- Positive witness sentence `∀ x, Q(x) ↔ ¬ P(x)` over `unaryRelLang.sum unaryRelLang`. -/
@[expose]
def bethPosSentence : (unaryRelLang.sum unaryRelLang).Sentenceω :=
  ((BoundedFormulaInf.rel (R := (Sum.inr () : (unaryRelLang.sum unaryRelLang).Relations 1))
      fun _ ↦ Term.var (Sum.inr 0)).iff
    (BoundedFormulaInf.rel (R := (Sum.inl () : (unaryRelLang.sum unaryRelLang).Relations 1))
      fun _ ↦ Term.var (Sum.inr 0)).not).all

/-- Unfolding lemma for `Theoryω.bethPosSentence`. -/
theorem bethPosSentence_def :
    bethPosSentence =
      ((BoundedFormulaInf.rel (R := (Sum.inr () : (unaryRelLang.sum unaryRelLang).Relations 1))
          fun _ ↦ Term.var (Sum.inr 0)).iff
        (BoundedFormulaInf.rel (R := (Sum.inl () : (unaryRelLang.sum unaryRelLang).Relations 1))
          fun _ ↦ Term.var (Sum.inr 0)).not).all :=
  rfl

/-- Satisfaction of `bethPosSentence` on the `[Nontrivial]` carrier `Bool` with `P = (· = true)`
and `Q = (· = false)`. -/
theorem realize_bethPosSentence_bool :
    @SentenceInf.Realize _ ℕ bethPosSentence Bool
      (@sumStructure _ _ Bool (unaryRelStructure Bool (· = true))
        (unaryRelStructure Bool (· = false))) := by
  let _ : (unaryRelLang.sum unaryRelLang).Structure Bool :=
    @sumStructure _ _ Bool (unaryRelStructure Bool (· = true))
      (unaryRelStructure Bool (· = false))
  rw [bethPosSentence_def, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_all]
  intro b
  rw [BoundedFormulaInf.realize_iff, BoundedFormulaInf.realize_not]
  change (b = false) ↔ ¬ (b = true)
  cases b <;> decide

/-- Positive witness: `{bethPosSentence}` explicitly defines the right unary relation symbol `Q`
over the left copy of `unaryRelLang`. -/
theorem explicitlyDefinesRel_singleton_bethPosSentence :
    ExplicitlyDefinesRel (n := 1)
      ({bethPosSentence} : (unaryRelLang.sum unaryRelLang).Theoryω) () := by
  let δ : unaryRelLang.BoundedFormulaω Empty 1 :=
    (BoundedFormulaInf.rel (L := unaryRelLang) (l := 1) () fun _ ↦ Term.var (Sum.inr 0)).not
  refine explicitlyDefinesRel_iff.2 ⟨δ, entails_of_mem (Set.mem_singleton_iff.2 ?_)⟩
  have hL : (BoundedFormulaInf.rel (R := (Sum.inr () :
      (unaryRelLang.sum unaryRelLang).Relations 1)) fun i : Fin 1 ↦ Term.var (Sum.inr i) :
      (unaryRelLang.sum unaryRelLang).BoundedFormulaω Empty 1) =
      BoundedFormulaInf.rel (R := (Sum.inr () : (unaryRelLang.sum unaryRelLang).Relations 1))
        fun _ ↦ Term.var (Sum.inr 0) :=
    congrArg _ (funext fun i ↦ congrArg (Term.var ∘ Sum.inr) (Subsingleton.elim i 0))
  have hR : (LHom.sumInl : unaryRelLang →ᴸ unaryRelLang.sum unaryRelLang).onBoundedFormulaInf δ =
      (BoundedFormulaInf.rel (R := (Sum.inl () : (unaryRelLang.sum unaryRelLang).Relations 1))
        fun _ ↦ Term.var (Sum.inr 0)).not :=
    (LHom.onBoundedFormulaInf_not _ _).trans
      (congrArg BoundedFormulaInf.not (LHom.onBoundedFormulaInf_rel _ _ _))
  exact (BoundedFormulaInf.alls_succ _).trans ((BoundedFormulaInf.alls_zero _).trans
    ((congrArg BoundedFormulaInf.all (congrArg₂ BoundedFormulaInf.iff hL hR)).trans
      bethPosSentence_def.symm))

/-- Positive witness: `{bethPosSentence}` implicitly defines the right unary relation symbol `Q`
over the left copy of `unaryRelLang`. -/
theorem implicitlyDefinesRel_singleton_bethPosSentence :
    ImplicitlyDefinesRel (n := 1)
      ({bethPosSentence} : (unaryRelLang.sum unaryRelLang).Theoryω) () :=
  ExplicitlyDefinesRel.implicitlyDefinesRel explicitlyDefinesRel_singleton_bethPosSentence

/-- Negative Padoa witness sentence `(∃ x, Q(x)) ⊓ (∃ x, ¬ Q(x))` over
`Language.empty.sum unaryRelLang`. -/
@[expose]
def padoaNegSentence : (Language.empty.sum unaryRelLang).Sentenceω :=
  (BoundedFormulaInf.rel (R := (Sum.inr () : (Language.empty.sum unaryRelLang).Relations 1))
      fun _ ↦ Term.var (Sum.inr 0)).ex ⊓
    (BoundedFormulaInf.rel (R := (Sum.inr () : (Language.empty.sum unaryRelLang).Relations 1))
      fun _ ↦ Term.var (Sum.inr 0)).not.ex

/-- Unfolding lemma for `Theoryω.padoaNegSentence`. -/
theorem padoaNegSentence_def :
    padoaNegSentence =
      (BoundedFormulaInf.rel (R := (Sum.inr () : (Language.empty.sum unaryRelLang).Relations 1))
          fun _ ↦ Term.var (Sum.inr 0)).ex ⊓
        (BoundedFormulaInf.rel (R := (Sum.inr () : (Language.empty.sum unaryRelLang).Relations 1))
          fun _ ↦ Term.var (Sum.inr 0)).not.ex :=
  rfl

/-- Satisfaction of `padoaNegSentence` on the `[Nontrivial]` carrier `Bool` with
`Q = (· = true)`. -/
theorem realize_padoaNegSentence_bool :
    @SentenceInf.Realize _ ℕ padoaNegSentence Bool
      (@sumStructure _ _ Bool Language.emptyStructure
        (unaryRelStructure Bool (· = true))) := by
  let _ : (Language.empty.sum unaryRelLang).Structure Bool :=
    @sumStructure _ _ Bool Language.emptyStructure
      (unaryRelStructure Bool (· = true))
  rw [padoaNegSentence_def, SentenceInf.realize_inf]
  constructor
  · rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_ex]
    exact ⟨true, rfl⟩
  · rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_ex]
    refine ⟨false, ?_⟩
    rw [BoundedFormulaInf.realize_not]
    change ¬ (false = true)
    decide

/-- Negative witness via Padoa's automorphism obstruction on `Bool`: `{padoaNegSentence}` does not
implicitly define `Q` over `Language.empty`, witnessed by `Equiv.swap true false`. -/
theorem not_implicitlyDefinesRel_singleton_padoaNegSentence :
    ¬ ImplicitlyDefinesRel (n := 1)
      ({padoaNegSentence} : (Language.empty.sum unaryRelLang).Theoryω) () := by
  let _ : Language.empty.Structure Bool := Language.emptyStructure
  let _ : (Language.empty.sum unaryRelLang).Structure Bool :=
    @sumStructure _ _ Bool Language.emptyStructure
      (unaryRelStructure Bool (· = true))
  have _ : (LHom.sumInl : Language.empty →ᴸ Language.empty.sum unaryRelLang).IsExpansionOn Bool :=
    @LHom.sumInl_isExpansionOn Language.empty unaryRelLang Bool Language.emptyStructure
      (unaryRelStructure Bool (· = true))
  let σ : Bool ≃[Language.empty] Bool :=
    { toEquiv := _root_.Equiv.swap true false
      map_fun' := fun f _ ↦ Empty.elim f
      map_rel' := fun r _ ↦ Empty.elim r }
  refine not_implicitlyDefinesRel_of_automorphism (M := Bool)
    (model_singleton_iff.2 realize_padoaNegSentence_bool) σ ⟨fun _ ↦ true, ?_⟩
  change ¬ ((true = true) ↔ ((_root_.Equiv.swap true false) true = true))
  decide

/-- Negative witness via Padoa's automorphism obstruction on `Bool`: `{padoaNegSentence}` does not
explicitly define `Q` over `Language.empty`. -/
theorem not_explicitlyDefinesRel_singleton_padoaNegSentence :
    ¬ ExplicitlyDefinesRel (n := 1)
      ({padoaNegSentence} : (Language.empty.sum unaryRelLang).Theoryω) () :=
  fun hExp ↦ not_implicitlyDefinesRel_singleton_padoaNegSentence hExp.implicitlyDefinesRel

end PaperLib.FirstOrder.Language.Theoryω

end Witnesses
