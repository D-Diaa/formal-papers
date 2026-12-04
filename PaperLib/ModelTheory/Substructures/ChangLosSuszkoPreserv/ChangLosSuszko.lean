/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import PaperLib.ModelTheory.Saturation.Frayne
public import Mathlib.ModelTheory.DirectLimit

import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.LinearOrder.StrictOrder
import PaperLib.ModelTheory.Saturation.ElementaryChain
import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import PaperLib.ModelTheory.Semantics.Diagram.Examples
import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import PaperLib.ModelTheory.Syntax.QuantifierRankHintikka.PrenexHintikka
import Mathlib.ModelTheory.Graph
import TauCeti.ModelTheory.Semantics

/-!
# Łoś–Tarski Preservation, Robinson's Test, and Chang–Łoś–Suszko Preservation

This module develops classical first-order preservation and model-completeness theorems inside
`PaperLib.ModelTheory.Substructures` directly on canonical `Mathlib` and `PaperLib` carriers
(`Embedding.IsExistentiallyClosed`, `Theory.IsModelComplete`, `BoundedFormula.IsPi`, and
`Language.DirectLimit`), formalized under standard Lean axioms.

## Main definitions

* `PaperLib.ModelTheory.Substructures.IsUniversalAxiomatizable`,
  `PaperLib.ModelTheory.Substructures.IsSubstructureClosedTheory`: universal axiomatizability and
  substructure closure for first-order theories.
* `PaperLib.ModelTheory.Substructures.HasElementarySandwich`: elementary-sandwich extension property
  for embeddings between nonempty models of a theory.
* `PaperLib.ModelTheory.Substructures.forallExistsConsequences`,
  `PaperLib.ModelTheory.Substructures.IsForallExistsAxiomatizable`,
  `PaperLib.ModelTheory.Substructures.IsChainUnionClosedTheory`,
  `PaperLib.ModelTheory.Substructures.IsSubstructureChainClosedTheory`: $\Pi_2$ (`∀∃`)
  consequences, `∀∃`-axiomatizability, chain-union closure, and substructure-chain closure.
* `PaperLib.ModelTheory.Substructures.intertwinedChainEquiv`: isomorphism between direct limits of
  two intertwined `ℕ`-chains of `L`-embeddings.

## Main results

* `PaperLib.ModelTheory.Substructures.losTarski_substructureClosed_iff_universal`,
  `PaperLib.ModelTheory.Substructures.losTarski_sentence_substructureClosed_iff_universal`,
  `PaperLib.ModelTheory.Substructures.models_of_substructureClosed_any_universe`,
  `PaperLib.ModelTheory.Substructures.models_of_universalAxiomatizable_any_universe`:
  Łoś–Tarski substructure preservation theorem and arbitrary-universe transfer.
* `PaperLib.ModelTheory.Substructures.embedding_isExistentiallyClosed_realize_formula`,
  `PaperLib.ModelTheory.Substructures.embedding_isExistentiallyClosed_exists_elementarySandwich`,
  `PaperLib.ModelTheory.Substructures.embedding_isExistentiallyClosed_of_elementarySandwich`,
  `PaperLib.ModelTheory.Substructures.robinsonTest_modelCompleteness_tfae`,
  `PaperLib.ModelTheory.Substructures.Theory.IsModelComplete.elementarySandwich_any_universe`,
  `PaperLib.ModelTheory.Substructures.HasElementarySandwich.elementarySandwich_any_universe`:
  Robinson's five-way model-completeness test and elementary-sandwich lifting across universes.
* `PaperLib.ModelTheory.Substructures.isPi_two_exists_inf`,
  `PaperLib.ModelTheory.Substructures.isPi_two_exists_sup`,
  `PaperLib.ModelTheory.Substructures.exists_isPi_two_iff_finset`,
  `PaperLib.ModelTheory.Substructures.directLimit_realize_of_isPi_two`: $\Pi_2$ closure under
  finite Boolean combinations and upward preservation along directed colimits.
* `PaperLib.ModelTheory.Substructures.exists_model_reflecting_existential`,
  `PaperLib.ModelTheory.Substructures.changLosSuszko_tfae`,
  `PaperLib.ModelTheory.Substructures.changLosSuszko_chainUnionClosed_iff_forallExists`,
  `PaperLib.ModelTheory.Substructures.changLosSuszko_sentence_iff_forallExists`,
  `PaperLib.ModelTheory.Substructures.models_of_chainUnionClosed_any_universe`,
  `PaperLib.ModelTheory.Substructures.models_of_substructureChainClosed_any_universe`,
  `PaperLib.ModelTheory.Substructures.models_of_forallExistsAxiomatizable_any_universe`:
  the Chang–Łoś–Suszko chain preservation theorem for theories and sentences across arbitrary
  universes.

## References

* C. C. Chang, *On unions of chains of models*, Proc. Amer. Math. Soc. **10** (1959), 120–127.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §§3.1–3.2.
* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §§6.5, 8.3,
  ISBN 978-0-521-30442-9, doi:10.1017/CBO9780511551574.
* [W. Hodges, *A Shorter Model Theory*][Hodges97], Cambridge University Press, 1997, §§5.4, 7.2,
  ISBN 0521587131.
* J. Łoś, *On the extending of models (I)*, Fund. Math. **42** (1955), 38–54.
* J. Łoś and R. Suszko, *On the extending of models (IV): Infinite sums of models*, Fund. Math.
  **44** (1957), 52–60.
* A. Robinson, *Complete Theories*, North-Holland, 1956.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler], Cambridge University Press,
  2012, §§3.1–3.2, doi:10.1017/CBO9781139015417.

## Tags

model theory, Los-Tarski theorem, Robinson test, model completeness, Chang-Los-Suszko theorem,
direct limit, inductive theory
-/

public section

namespace PaperLib.ModelTheory.Substructures

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.BoundedFormula
open PaperLib.ModelTheory.HintikkaEFPreservation

universe u v w w' w₁ w₂ u'

/-! ### 1. Robinson Positive, Quantifier-Free, and Elementary Diagram Separation -/

section RobinsonDiagrams

-- Concrete sanity check: `positiveDiagram ⊂ diagram ⊂ elementaryDiagram` over `Language.ring`.
example :
    ∃ (L : Language.{0, 0}) (M₁ M₂ M₃ : Type)
      (_ : L.Structure M₁) (_ : L.Structure M₂) (_ : L.Structure M₃)
      (_ : Nontrivial M₁) (_ : Nontrivial M₂) (_ : Nontrivial M₃),
      L.positiveDiagram M₁ ⊂ L.diagram M₁ ∧ L.diagram M₁ ⊂ L.elementaryDiagram M₁ ∧
      (∃ c₁₂ : M₁ → M₂, @Theory.Model L[[M₁]] M₂
          (@withConstantsStructure L M₂ _ M₁ (constantsOn.structure c₁₂)) (L.positiveDiagram M₁) ∧
        ¬ @Theory.Model L[[M₁]] M₂
          (@withConstantsStructure L M₂ _ M₁ (constantsOn.structure c₁₂)) (L.diagram M₁)) ∧
      (∃ c₁₃ : M₁ → M₃, @Theory.Model L[[M₁]] M₃
          (@withConstantsStructure L M₃ _ M₁ (constantsOn.structure c₁₃)) (L.diagram M₁) ∧
        ¬ @Theory.Model L[[M₁]] M₃
          (@withConstantsStructure L M₃ _ M₁ (constantsOn.structure c₁₃))
          (L.elementaryDiagram M₁)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℤ; let _ := FirstOrder.Ring.compatibleRingOfRing ℚ
  let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
  exact ⟨Language.ring, ℤ, ZMod 2, ℚ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    positiveDiagram_ssubset_diagram_int, diagram_ssubset_elementaryDiagram_int,
    ⟨Int.castRingHom (ZMod 2), zmodTwo_models_positiveDiagram_int, zmodTwo_not_models_diagram_int⟩,
    ⟨Int.castRingHom ℚ, rat_models_diagram_int, rat_not_models_elementaryDiagram_int⟩⟩

end RobinsonDiagrams

/-! ### 2. Łoś–Tarski Substructure Preservation Theorem -/

section LosTarskiPreservation

variable {L : Language.{u, v}}

/-- A theory `T` is universally axiomatizable if some universal theory `T₀` has the exact same
nonempty models as `T` in `Type (max u v)`. -/
@[expose] def IsUniversalAxiomatizable (T : L.Theory) : Prop :=
  ∃ T₀ : L.Theory, (∀ φ ∈ T₀, φ.IsUniversal) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀

/-- Definitional expansion of `IsUniversalAxiomatizable`. -/
theorem isUniversalAxiomatizable_def (T : L.Theory) : IsUniversalAxiomatizable T =
    (∃ T₀ : L.Theory, (∀ φ ∈ T₀, φ.IsUniversal) ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀) := rfl

/-- Characterization of `IsUniversalAxiomatizable`. -/
theorem isUniversalAxiomatizable_iff (T : L.Theory) : IsUniversalAxiomatizable T ↔
    ∃ T₀ : L.Theory, (∀ φ ∈ T₀, φ.IsUniversal) ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀ := Iff.rfl

/-- Every universal theory is universally axiomatizable. -/
theorem IsUniversalAxiomatizable.of_isUniversal {T : L.Theory} [hT : T.IsUniversal] :
    IsUniversalAxiomatizable T := ⟨T, fun _ hφ ↦ hT.isUniversal_of_mem hφ, fun _ _ _ ↦ Iff.rfl⟩

/-- `T` is substructure-closed if nonempty substructures of models in `Type (max u v)` model `T`. -/
@[expose] def IsSubstructureClosedTheory (T : L.Theory) : Prop :=
  ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N] [N ⊨ T]
    (S : L.Substructure N), Nonempty S → S ⊨ T

/-- Definitional expansion of `IsSubstructureClosedTheory`. -/
theorem isSubstructureClosedTheory_def (T : L.Theory) : IsSubstructureClosedTheory T =
    ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N] [N ⊨ T]
      (S : L.Substructure N), Nonempty S → S ⊨ T := rfl

/-- Characterization of `IsSubstructureClosedTheory`. -/
theorem isSubstructureClosedTheory_iff (T : L.Theory) : IsSubstructureClosedTheory T ↔
    ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N] [N ⊨ T]
      (S : L.Substructure N), Nonempty S → S ⊨ T := Iff.rfl

private lemma isUniversalAxiomatizable_iff_theory_isUniversal (T : L.Theory) :
    IsUniversalAxiomatizable T ↔ ∃ T' : L.Theory, T'.IsUniversal ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T' :=
  ⟨fun ⟨T₀, hU, hiff⟩ ↦ ⟨T₀, ⟨fun _ h ↦ hU _ h⟩, hiff⟩,
    fun ⟨T', hT', hiff⟩ ↦ ⟨T', fun _ h ↦ hT'.isUniversal_of_mem h, hiff⟩⟩

/-- **Łoś–Tarski Substructure Preservation Theorem**: `T` is substructure-closed iff universal. -/
theorem losTarski_substructureClosed_iff_universal (T : L.Theory) :
    IsSubstructureClosedTheory T ↔ IsUniversalAxiomatizable T :=
  ((Theory.los_tarski_tfae.{u, v, 0} T).out 2 4).trans
    (isUniversalAxiomatizable_iff_theory_isUniversal T).symm

/-- **Łoś–Tarski Theorem for Sentences (Substructure Form)**. -/
theorem losTarski_sentence_substructureClosed_iff_universal {T : L.Theory} {φ : L.Sentence} :
    (∀ (N : Type (max u v)) [L.Structure N] [Nonempty N] [N ⊨ T]
      (S : L.Substructure N) [Nonempty S], S ⊨ T → N ⊨ φ → S ⊨ φ) ↔
      ∃ θ : L.Sentence, θ.IsUniversal ∧ (φ ⇔[T] θ) := by
  rw [← Theory.los_tarski_sentence_iff (T := T) (φ := φ)]
  refine ⟨fun hsub M N _ _ ⟨m₀⟩ _ _ _ f hNφ ↦ ?_,
    fun hemb N _ _ _ S _ _ hNφ ↦ hemb S N S.subtype hNφ⟩
  have : Nonempty f.toHom.range := ⟨⟨f m₀, f.toHom.mem_range_self m₀⟩⟩
  exact (StrongHomClass.realize_sentence f.equivRange φ).mpr
    (hsub N f.toHom.range (StrongHomClass.theory_model f.equivRange) hNφ)

/-- Universe-unrestricted transfer for `IsSubstructureClosedTheory`. -/
theorem models_of_substructureClosed_any_universe {T : L.Theory}
    (hsub : IsSubstructureClosedTheory T) {N : Type w} [L.Structure N] [Nonempty N] [N ⊨ T]
    (S : L.Substructure N) [Nonempty S] : S ⊨ T :=
  Theory.models_of_embedding_any_universe (((Theory.los_tarski_tfae.{u, v, 0} T).out 2 1).mp hsub)
    S.subtype

/-- Universe-unrestricted equivalence for universal axiomatizations. -/
theorem models_of_universalAxiomatizable_any_universe {T T₀ : L.Theory}
    (hU : ∀ φ ∈ T₀, φ.IsUniversal)
    (hiff : ∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀], M₀ ⊨ T ↔ M₀ ⊨ T₀)
    (M : Type w) [L.Structure M] [Nonempty M] : M ⊨ T ↔ M ⊨ T₀ := by
  have hAx : IsUniversalAxiomatizable T := ⟨T₀, hU, hiff⟩
  have hUniv := ((Theory.los_tarski_tfae.{u, v, 0} T).out 4 3).mp
    ((isUniversalAxiomatizable_iff_theory_isUniversal T).mp hAx)
  refine ⟨fun _ ↦ ⟨fun φ hφ ↦ ?_⟩, fun _ ↦ ?_⟩
  · refine (Theory.models_sentence_iff (T := T) (φ := φ).mpr fun M₀ ↦ ?_).realize_sentence M
    have : (M₀ : Type (max u v)) ⊨ T₀ := (hiff M₀).mp M₀.is_model
    exact Theory.realize_sentence_of_mem T₀ hφ
  · rw [Theory.models_of_universalConsequences_any_universe hUniv M]
    refine ⟨fun θ ⟨_, hTθ⟩ ↦
      (Theory.models_sentence_iff (T := T₀) (φ := θ).mpr fun M₀ ↦ ?_).realize_sentence M⟩
    have : (M₀ : Type (max u v)) ⊨ T := (hiff M₀).mpr M₀.is_model
    exact hTθ.realize_sentence M₀

end LosTarskiPreservation

/-! ### 3. Existential-Closure Sandwich Characterization of Model Completeness (Robinson's Test) -/

section RobinsonTest

variable {L : Language.{u, v}}

private lemma isExistential_restrictFreeVar_aux {α β : Type*} [DecidableEq α] :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n},
      φ.IsExistential → ∀ f : φ.freeVarFinset → β, (φ.restrictFreeVar f).IsExistential
  | _, _, .of_isQF hq, f => (hq.restrictFreeVar f).isExistential
  | _, _, .ex hφ, f => (isExistential_restrictFreeVar_aux hφ (f ∘ Set.inclusion
      (Set.Subset.trans Finset.subset_union_left Finset.subset_union_left))).ex

/-- An existentially closed embedding reflects existential formulas over any variable type. -/
theorem embedding_isExistentiallyClosed_realize_formula {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M ↪[L] N} (hf : f.IsExistentiallyClosed) {β : Type w}
    {ψ : L.Formula β} (hψ : ψ.IsExistential) (v : β → M) (hN : ψ.Realize (f ∘ v)) :
    ψ.Realize v := by
  classical
  let e : ↥ψ.freeVarFinset ≃ Fin ψ.freeVarFinset.card := ψ.freeVarFinset.equivFin
  let a : Fin ψ.freeVarFinset.card → M := fun k ↦ v (e.symm k).1
  have hN₀ := (BoundedFormula.realize_restrictFreeVar (v := f ∘ a) (f := e) (f ∘ v)
    (fun x ↦ by simp [a])).mpr hN
  exact (BoundedFormula.realize_restrictFreeVar (v := a) (f := e) v (fun x ↦ by simp [a])).mp
    (hf (ψ.restrictFreeVar e) (isExistential_restrictFreeVar_aux hψ e) a hN₀)

/-- Every existentially closed `f : M ↪[L] N` (`Nonempty M`) fits into an elementary sandwich. -/
theorem embedding_isExistentiallyClosed_exists_elementarySandwich {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] [Nonempty M] {f : M ↪[L] N}
    (hf : f.IsExistentiallyClosed) :
    ∃ (M' : Type (max u v w₁ w₂)) (_ : L.Structure M') (_ : Nonempty M')
      (j : M ↪ₑ[L] M') (g : N ↪[L] M'), g.comp f = j.toEmbedding := by
  obtain ⟨M', hStr, hne, j, g, hcomm⟩ :=
    exists_embedding_into_elementary_extension_of_existential_imp (L := L)
      (f : M → N) (id : M → M)
      fun ψ hψ hN ↦ embedding_isExistentiallyClosed_realize_formula hf hψ id hN
  exact ⟨M', hStr, hne, j, g, Embedding.ext hcomm⟩

/-- Any embedding fitting into an elementary sandwich is existentially closed. -/
theorem embedding_isExistentiallyClosed_of_elementarySandwich {M : Type w₁} {N : Type w₂}
    {M' : Type w} [L.Structure M] [L.Structure N] [L.Structure M'] {f : M ↪[L] N}
    (j : M ↪ₑ[L] M') (g : N ↪[L] M') (hcomm : g.comp f = j.toEmbedding) :
    f.IsExistentiallyClosed :=
  Embedding.IsExistentiallyClosed.of_comp (g := g)
    (by rw [hcomm]; exact j.isExistentiallyClosed)

/-- `T` has the elementary-sandwich property if embeddings between models in `Type (max u v)`
extend to commuting elementary sandwiches. -/
@[expose] def HasElementarySandwich (T : L.Theory) : Prop :=
  ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (f : M ↪[L] N),
    ∃ (M' : Type (max u v)) (_ : L.Structure M') (_ : Nonempty M') (_ : M' ⊨ T)
      (j : M ↪ₑ[L] M') (g : N ↪[L] M'), g.comp f = j.toEmbedding

/-- Definitional expansion of `HasElementarySandwich`. -/
theorem hasElementarySandwich_def (T : L.Theory) : HasElementarySandwich T =
    ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (f : M ↪[L] N),
      ∃ (M' : Type (max u v)) (_ : L.Structure M') (_ : Nonempty M') (_ : M' ⊨ T)
        (j : M ↪ₑ[L] M') (g : N ↪[L] M'), g.comp f = j.toEmbedding := rfl

/-- Characterization of `HasElementarySandwich`. -/
theorem hasElementarySandwich_iff (T : L.Theory) : HasElementarySandwich T ↔
    ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T] (f : M ↪[L] N),
      ∃ (M' : Type (max u v)) (_ : L.Structure M') (_ : Nonempty M') (_ : M' ⊨ T)
        (j : M ↪ₑ[L] M') (g : N ↪[L] M'), g.comp f = j.toEmbedding := Iff.rfl

/-- **Robinson's Model-Completeness Test (`List.TFAE`)**. -/
theorem robinsonTest_modelCompleteness_tfae (T : L.Theory) :
    List.TFAE
      [T.IsModelComplete,
       ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
         [M ⊨ T] [N ⊨ T] (f : M ↪[L] N), f.IsExistentiallyClosed,
       HasElementarySandwich T,
       ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
         ∃ ψ : L.BoundedFormula α n, ψ.IsExistential ∧ (φ ⇔[T] ψ),
       ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
         ∃ ψ : L.BoundedFormula α n, ψ.IsUniversal ∧ (φ ⇔[T] ψ)] := by
  have hMC := Theory.isModelComplete_tfae T; have h12 := hMC.out 1 2
  tfae_have 1 ↔ 2 := h12.trans
    ⟨fun h M N _ _ _ _ _ _ f ↦ (f.isExistentiallyClosed_def).mpr
      fun {k} ψ hψ a ha ↦ h (Theory.ModelType.of T M) (Theory.ModelType.of T N) f k ψ hψ a ha,
     fun h M N f k ψ hψ a ha ↦ (f.isExistentiallyClosed_def.mp
      (@h M N M.struc N.struc M.nonempty' N.nonempty' M.is_model N.is_model f)) ψ hψ a ha⟩
  tfae_have 2 → 3 := fun h M N _ _ _ _ _ _ f ↦ by
    obtain ⟨M', hStr, hne, j, g, hcomm⟩ :=
      embedding_isExistentiallyClosed_exists_elementarySandwich (h M N f)
    exact ⟨M', hStr, hne, (j.theory_model_iff T).mp ‹M ⊨ T›, j, g, hcomm⟩
  tfae_have 3 → 2 := fun h M N _ _ _ _ _ _ f ↦ by
    obtain ⟨_, _, _, _, j, g, hcomm⟩ := h M N f
    exact embedding_isExistentiallyClosed_of_elementarySandwich j g hcomm
  tfae_have 1 ↔ 4 := hMC.out 1 3; tfae_have 1 ↔ 5 := hMC.out 1 4
  tfae_finish

/-- Universe-unrestricted elementary-sandwich lifting under model completeness. -/
theorem Theory.IsModelComplete.elementarySandwich_any_universe {T : L.Theory}
    (hMC : T.IsModelComplete) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) :
    ∃ (M' : Type w₂) (_ : L.Structure M') (_ : Nonempty M') (_ : M' ⊨ T)
      (j : M ↪ₑ[L] M') (g : N ↪[L] M'), g.comp f = j.toEmbedding :=
  ⟨N, inferInstance, inferInstance, inferInstance,
    FirstOrder.Language.Theory.IsModelComplete.elementaryEmbeddingOfEmbedding hMC f,
    Embedding.refl L N, by ext x; rfl⟩

/-- Universe-unrestricted elementary-sandwich lifting from `HasElementarySandwich`. -/
theorem HasElementarySandwich.elementarySandwich_any_universe {T : L.Theory}
    (hS : HasElementarySandwich T) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) :
    ∃ (M' : Type w₂) (_ : L.Structure M') (_ : Nonempty M') (_ : M' ⊨ T)
      (j : M ↪ₑ[L] M') (g : N ↪[L] M'), g.comp f = j.toEmbedding :=
  Theory.IsModelComplete.elementarySandwich_any_universe
    (((robinsonTest_modelCompleteness_tfae T).out 3 1).mp hS) f

-- Non-vacuity and separation check for Robinson's test: there exists a nontrivial model-complete
-- theory satisfying `HasElementarySandwich`, whereas `Fin.castSucc : Fin 1 ↪ Fin 2` in
-- `Language.empty` fails `Embedding.IsExistentiallyClosed` (so `∅` fails `HasElementarySandwich`).
example :
    (∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ HasElementarySandwich T) ∧
    (∃ (L : Language.{0, 0}) (M N : Type) (_ : L.Structure M) (_ : L.Structure N)
      (_ : Nonempty M) (_ : Nonempty N) (f : M ↪[L] N),
      ¬ f.IsExistentiallyClosed ∧ ¬ HasElementarySandwich (∅ : L.Theory)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L', T, M, _, _, hMT, hSC⟩ := exists_nontrivial_isSubstructureComplete
    exact ⟨L', T, M, inferInstance, inferInstance, hMT,
      ((robinsonTest_modelCompleteness_tfae T).out 1 3).mp hSC.isModelComplete⟩
  · let _ : Language.empty.Structure (Fin 1) := Language.emptyStructure
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let f : Fin 1 ↪[Language.empty] Fin 2 :=
      ⟨⟨Fin.castSucc, Fin.castSucc_injective 1⟩, isEmptyElim, isEmptyElim⟩
    have hnEC : ¬ f.IsExistentiallyClosed := fun hEC ↦ by
      let θ : Language.empty.BoundedFormula (Fin 0) 2 :=
        ∼((&0 : Language.empty.Term (Fin 0 ⊕ Fin 2)).bdEqual &1)
      let ψ : Language.empty.Formula (Fin 0) := θ.ex.ex
      have h2 : ψ.Realize (f ∘ Fin.elim0) := by
        simp only [ψ, θ, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual]
        exact ⟨0, 1, by simp [Fin.snoc]⟩
      have h1 := (f.isExistentiallyClosed_def.mp hEC) ψ
        (BoundedFormula.IsAtomic.equal _ _).isQF.not.isExistential.ex.ex Fin.elim0 h2
      simp only [ψ, θ, BoundedFormula.realize_ex, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual] at h1
      rcases h1 with ⟨x, y, hxy⟩; exact hxy (by simp [Fin.eq_zero])
    have : Fin 1 ⊨ (∅ : Language.empty.Theory) := ⟨fun _ h ↦ False.elim h⟩
    have : Fin 2 ⊨ (∅ : Language.empty.Theory) := ⟨fun _ h ↦ False.elim h⟩
    refine ⟨Language.empty, Fin 1, Fin 2, inferInstance, inferInstance, inferInstance,
      inferInstance, f, hnEC, fun hS ↦ ?_⟩
    obtain ⟨_, _, _, _, j, g, hcomm⟩ := hS (Fin 1) (Fin 2) f
    exact hnEC (embedding_isExistentiallyClosed_of_elementarySandwich j g hcomm)

end RobinsonTest

/-! ### 4. Chang–Łoś–Suszko Chain Preservation Theorem -/

section ChangLosSuszko

variable {L : Language.{u, v}}

/-- Every existential formula is a $\Pi_2$ (`∀∃`) formula. -/
theorem isPi_two_of_isExistential {α : Type u'} {φ : L.Formula α}
    (h : φ.IsExistential) : BoundedFormula.IsPi 2 φ :=
  (isSigma_one_iff_isExistential.mpr h).isPi_succ

/-- Every universal formula is a $\Pi_2$ (`∀∃`) formula. -/
theorem isPi_two_of_isUniversal {α : Type u'} {φ : L.Formula α} (h : φ.IsUniversal) :
    BoundedFormula.IsPi 2 φ :=
  (isPi_one_iff_isUniversal.mpr h).mono (by decide)

private lemma realize_liftAt_left_add {α : Type u'} {M : Type w} [L.Structure M]
    {m₁ m₂ : ℕ} (ψ : L.BoundedFormula α m₁) (v : α → M) (xs : Fin (m₁ + m₂) → M) :
    (ψ.liftAt m₂ m₁).Realize v xs ↔ ψ.Realize v (xs ∘ Fin.castAdd m₂) := by
  rw [BoundedFormula.realize_liftAt (le_refl m₁)]
  exact iff_eq_eq.mpr (congrArg (ψ.Realize v) (funext fun i ↦ by simp))

private lemma realize_liftAt_zero_cast {α : Type u'} {M : Type w} [L.Structure M]
    {m₁ m₂ : ℕ} (ψ : L.BoundedFormula α m₂) (v : α → M) (xs : Fin (m₁ + m₂) → M) :
    ((ψ.liftAt m₁ 0).castLE (Nat.add_comm m₂ m₁).le).Realize v xs ↔
      ψ.Realize v (xs ∘ Fin.natAdd m₁) := by
  rw [BoundedFormula.realize_castLE_of_eq (Nat.add_comm m₂ m₁),
    BoundedFormula.realize_liftAt (Nat.zero_le m₂)]
  refine iff_eq_eq.mpr (congrArg (ψ.Realize v) (funext fun i ↦ ?_))
  simp only [Function.comp_apply, Nat.not_lt_zero, ↓reduceIte, Fin.cast]
  congr 1; exact Fin.ext (Nat.add_comm i.1 m₁)

/-- The binary conjunction `φ₁ ⊓ φ₂` of $\Pi_2$ formulas is `∅`-equivalent to a $\Pi_2$ formula. -/
theorem isPi_two_exists_inf {α : Type u'} {φ₁ φ₂ : L.Formula α}
    (h₁ : BoundedFormula.IsPi 2 φ₁) (h₂ : BoundedFormula.IsPi 2 φ₂) :
    ∃ χ : L.Formula α, BoundedFormula.IsPi 2 χ ∧ ((φ₁ ⊓ φ₂) ⇔[∅] χ) := by
  rcases isPi_two_iff_exists_isExistential_alls.mp h₁ with ⟨m₁, ψ₁, hψ₁, rfl⟩
  rcases isPi_two_iff_exists_isExistential_alls.mp h₂ with ⟨m₂, ψ₂, hψ₂, rfl⟩
  obtain ⟨η, hηE, hηEq⟩ := hψ₁.liftAt.exists_inf (θ₁ := ψ₁.liftAt m₂ m₁)
    (θ₂ := (ψ₂.liftAt m₁ 0).castLE (Nat.add_comm m₂ m₁).le) hψ₂.liftAt.castLE
  refine ⟨η.alls, isPi_two_iff_exists_isExistential_alls.mpr ⟨m₁ + m₂, η, hηE, rfl⟩,
    fun M v xs ↦ ?_⟩
  rw [Subsingleton.elim xs default, BoundedFormula.realize_iff, BoundedFormula.realize_inf]
  change ψ₁.alls.Realize v ∧ ψ₂.alls.Realize v ↔ η.alls.Realize v
  simp only [BoundedFormula.realize_alls]
  have hstep : ∀ zs : Fin (m₁ + m₂) → M,
      (ψ₁.Realize v (zs ∘ Fin.castAdd m₂) ∧ ψ₂.Realize v (zs ∘ Fin.natAdd m₁)) ↔
        η.Realize v zs := fun zs ↦ by
    have hEq := hηEq.realize_bd_iff (M := M) (v := v) (xs := zs)
    rwa [BoundedFormula.realize_inf, realize_liftAt_left_add, realize_liftAt_zero_cast] at hEq
  refine ⟨fun ⟨hM₁, hM₂⟩ zs ↦ (hstep zs).mp ⟨hM₁ _, hM₂ _⟩, fun hM ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩⟩
  · simpa only [Function.comp_def, Fin.append_left] using
      ((hstep (Fin.append x (fun _ ↦ Classical.arbitrary M))).mpr (hM _)).1
  · simpa only [Function.comp_def, Fin.append_right] using
      ((hstep (Fin.append (fun _ ↦ Classical.arbitrary M) y)).mpr (hM _)).2

/-- The binary disjunction `φ₁ ⊔ φ₂` of $\Pi_2$ formulas is `∅`-equivalent to a $\Pi_2$ formula. -/
theorem isPi_two_exists_sup {α : Type u'} {φ₁ φ₂ : L.Formula α}
    (h₁ : BoundedFormula.IsPi 2 φ₁) (h₂ : BoundedFormula.IsPi 2 φ₂) :
    ∃ χ : L.Formula α, BoundedFormula.IsPi 2 χ ∧ ((φ₁ ⊔ φ₂) ⇔[∅] χ) := by
  rcases isPi_two_iff_exists_isExistential_alls.mp h₁ with ⟨m₁, ψ₁, hψ₁, rfl⟩
  rcases isPi_two_iff_exists_isExistential_alls.mp h₂ with ⟨m₂, ψ₂, hψ₂, rfl⟩
  obtain ⟨η, hηE, hηEq⟩ := hψ₁.liftAt.exists_sup (θ₁ := ψ₁.liftAt m₂ m₁)
    (θ₂ := (ψ₂.liftAt m₁ 0).castLE (Nat.add_comm m₂ m₁).le) hψ₂.liftAt.castLE
  refine ⟨η.alls, isPi_two_iff_exists_isExistential_alls.mpr ⟨m₁ + m₂, η, hηE, rfl⟩,
    fun M v xs ↦ ?_⟩
  rw [Subsingleton.elim xs default, BoundedFormula.realize_iff, BoundedFormula.realize_sup]
  change ψ₁.alls.Realize v ∨ ψ₂.alls.Realize v ↔ η.alls.Realize v
  simp only [BoundedFormula.realize_alls]
  have hstep : ∀ zs : Fin (m₁ + m₂) → M,
      (ψ₁.Realize v (zs ∘ Fin.castAdd m₂) ∨ ψ₂.Realize v (zs ∘ Fin.natAdd m₁)) ↔
        η.Realize v zs := fun zs ↦ by
    have hEq := hηEq.realize_bd_iff (M := M) (v := v) (xs := zs)
    rwa [BoundedFormula.realize_sup, realize_liftAt_left_add, realize_liftAt_zero_cast] at hEq
  refine ⟨fun h zs ↦ (hstep zs).mp (h.elim (fun h₁ ↦ Or.inl (h₁ _)) (fun h₂ ↦ Or.inr (h₂ _))),
    fun hM ↦ ?_⟩
  by_cases hM₁ : ∀ x : Fin m₁ → M, ψ₁.Realize v x
  · exact Or.inl hM₁
  · right; push Not at hM₁; obtain ⟨x₀, hx₀⟩ := hM₁; intro y
    have h := (hstep (Fin.append x₀ y)).mpr (hM _); simp only [Function.comp_def,
      Fin.append_left, Fin.append_right] at h; exact h.resolve_left hx₀

/-- Finite sets of $\Pi_2$ sentences reduce on nonempty structures to a single $\Pi_2$ sentence. -/
theorem exists_isPi_two_iff_finset {s : Finset L.Sentence}
    (hs : ∀ θ ∈ s, BoundedFormula.IsPi 2 θ) :
    ∃ θ : L.Sentence, BoundedFormula.IsPi 2 θ ∧
      (∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ θ ↔ M ⊨ (s : L.Theory)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, BoundedFormula.IsQF.top.isPi 2, fun M _ _ ↦ by simp⟩
  | @insert φ s' _ ih =>
    obtain ⟨η, hη, hηM⟩ := ih fun ψ hψ ↦ hs ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨θ, hθ, hθEq⟩ := isPi_two_exists_inf (hs φ (Finset.mem_insert_self φ s')) hη
    refine ⟨θ, hθ, fun M _ _ ↦ ?_⟩
    rw [← hθEq.models_sentence_iff (M := M), Sentence.realize_inf, hηM M,
      Finset.coe_insert, Theory.model_insert_iff]

/-- The $\Pi_2$ (`∀∃`) consequences `T_{∀∃}` of a theory `T`. -/
@[expose] def forallExistsConsequences (T : L.Theory) : L.Theory :=
  {θ | BoundedFormula.IsPi 2 θ ∧ T ⊨ᵇ θ}

/-- Definitional expansion of `forallExistsConsequences`. -/
theorem forallExistsConsequences_def (T : L.Theory) :
    forallExistsConsequences T = {θ | BoundedFormula.IsPi 2 θ ∧ T ⊨ᵇ θ} := rfl

/-- Membership characterization for `forallExistsConsequences`. -/
@[simp] theorem mem_forallExistsConsequences {T : L.Theory} {θ : L.Sentence} :
    θ ∈ forallExistsConsequences T ↔ BoundedFormula.IsPi 2 θ ∧ T ⊨ᵇ θ := Iff.rfl

/-- Every nonempty model of `T` models `forallExistsConsequences T`. -/
theorem model_forallExistsConsequences_of_model {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] : M ⊨ forallExistsConsequences T :=
  ⟨fun _ ⟨_, hθ⟩ ↦ hθ.realize_sentence M⟩

/-- `forallExistsConsequences` is monotone under theory inclusion. -/
theorem forallExistsConsequences_mono {T₁ T₂ : L.Theory} (h : T₁ ⊆ T₂) :
    forallExistsConsequences T₁ ⊆ forallExistsConsequences T₂ :=
  fun _ ⟨hAE, hθ⟩ ↦
    ⟨hAE, Theory.models_of_models_theory (fun _ hφ ↦ Theory.models_sentence_of_mem (h hφ)) hθ⟩

/-- `forallExistsConsequences` is idempotent. -/
@[simp] theorem forallExistsConsequences_idem (T : L.Theory) :
    forallExistsConsequences (forallExistsConsequences T) = forallExistsConsequences T := by
  refine Set.Subset.antisymm (fun θ ⟨hAE, hθ⟩ ↦ ⟨hAE, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩)
    fun _ ⟨hAE, hθ⟩ ↦ ⟨hAE, Theory.models_sentence_of_mem ⟨hAE, hθ⟩⟩
  have : (M : Type (max u v)) ⊨ forallExistsConsequences T :=
    model_forallExistsConsequences_of_model
  exact hθ.realize_sentence M

/-- A theory `T` is `∀∃`-axiomatizable if some $\Pi_2$-theory `T₀` has the exact same nonempty
models as `T` in `Type (max u v)`. -/
@[expose] def IsForallExistsAxiomatizable (T : L.Theory) : Prop :=
  ∃ T₀ : L.Theory, (∀ φ ∈ T₀, BoundedFormula.IsPi 2 φ) ∧
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀

/-- Definitional expansion of `IsForallExistsAxiomatizable`. -/
theorem isForallExistsAxiomatizable_def (T : L.Theory) : IsForallExistsAxiomatizable T =
    (∃ T₀ : L.Theory, (∀ φ ∈ T₀, BoundedFormula.IsPi 2 φ) ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀) := rfl

/-- Characterization of `IsForallExistsAxiomatizable`. -/
theorem isForallExistsAxiomatizable_iff (T : L.Theory) : IsForallExistsAxiomatizable T ↔
    ∃ T₀ : L.Theory, (∀ φ ∈ T₀, BoundedFormula.IsPi 2 φ) ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T₀ := Iff.rfl

/-- Any theory consisting solely of $\Pi_2$ sentences is `∀∃`-axiomatizable. -/
theorem IsForallExistsAxiomatizable.of_mem {T : L.Theory}
    (hT : ∀ φ ∈ T, BoundedFormula.IsPi 2 φ) : IsForallExistsAxiomatizable T :=
  ⟨T, hT, fun _ _ _ ↦ Iff.rfl⟩

/-- Every universally axiomatizable theory is `∀∃`-axiomatizable. -/
theorem IsUniversalAxiomatizable.isForallExistsAxiomatizable {T : L.Theory}
    (hU : IsUniversalAxiomatizable T) : IsForallExistsAxiomatizable T :=
  let ⟨T₀, hT₀, hiff⟩ := hU; ⟨T₀, fun φ hφ ↦ isPi_two_of_isUniversal (hT₀ φ hφ), hiff⟩

/-- A theory `T` is closed under unions of linear chains in `Type (max u v)`. -/
@[expose] def IsChainUnionClosedTheory (T : L.Theory) : Prop :=
  ∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (G : ι → Type (max u v))
    [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
    (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T

/-- Definitional expansion of `IsChainUnionClosedTheory`. -/
theorem isChainUnionClosedTheory_def (T : L.Theory) : IsChainUnionClosedTheory T =
    ∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (G : ι → Type (max u v))
      [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
      (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
      (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T := rfl

/-- Characterization of `IsChainUnionClosedTheory`. -/
theorem isChainUnionClosedTheory_iff (T : L.Theory) : IsChainUnionClosedTheory T ↔
    ∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (G : ι → Type (max u v))
      [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
      (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
      (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T := Iff.rfl

/-- A theory `T` is closed under increasing chains of nonempty substructures in `Type (max u v)`. -/
@[expose] def IsSubstructureChainClosedTheory (T : L.Theory) : Prop :=
  ∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (M : Type (max u v))
    [L.Structure M] (S : ι → L.Substructure M) (_ : Monotone S)
    [∀ i, Nonempty (S i)], (∀ i, S i ⊨ T) → (⨆ i, S i : L.Substructure M) ⊨ T

/-- Definitional expansion of `IsSubstructureChainClosedTheory`. -/
theorem isSubstructureChainClosedTheory_def (T : L.Theory) : IsSubstructureChainClosedTheory T =
    ∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (M : Type (max u v))
      [L.Structure M] (S : ι → L.Substructure M) (_ : Monotone S)
      [∀ i, Nonempty (S i)], (∀ i, S i ⊨ T) → (⨆ i, S i : L.Substructure M) ⊨ T := rfl

/-- Characterization of `IsSubstructureChainClosedTheory`. -/
theorem isSubstructureChainClosedTheory_iff (T : L.Theory) :
    IsSubstructureChainClosedTheory T ↔
      ∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (M : Type (max u v))
        [L.Structure M] (S : ι → L.Substructure M) (_ : Monotone S)
        [∀ i, Nonempty (S i)], (∀ i, S i ⊨ T) → (⨆ i, S i : L.Substructure M) ⊨ T := Iff.rfl

/-- **Upward Preservation of $\Pi_2$ (`∀∃`) Sentences along Directed Colimits**. -/
theorem directLimit_realize_of_isPi_two {ι : Type w₁} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (G : ι → Type w₂) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    {φ : L.Sentence} (hφ : BoundedFormula.IsPi 2 φ) (hG : ∀ i, G i ⊨ φ) :
    Language.DirectLimit G f ⊨ φ := by
  rcases isPi_two_iff_exists_isExistential_alls.mp hφ with ⟨m, ψ, hψ, rfl⟩
  rw [Sentence.realize_alls]; intro xs
  obtain ⟨i, ys, rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f xs
  have hlim := hψ.realize_embedding (Language.DirectLimit.of L ι G f i)
    ((Sentence.realize_alls ψ).mp (hG i) ys)
  rwa [Subsingleton.elim (Language.DirectLimit.of L ι G f i ∘ Empty.elim) Empty.elim] at hlim

private lemma natLERec_succ_apply (G : ℕ → Type w) [∀ n, L.Structure (G n)]
    (step : ∀ n, G n ↪[L] G (n + 1)) (n : ℕ) (x : G n) :
    DirectedSystem.natLERec step n (n + 1) n.le_succ x = step n x := by
  rw [DirectedSystem.coe_natLERec]; dsimp only; rw [Nat.leRecOn_succ le_rfl, Nat.leRecOn_self]

private lemma natLERec_intertwined_comm (A : ℕ → Type w₁) (B : ℕ → Type w₂)
    [∀ n, L.Structure (A n)] [∀ n, L.Structure (B n)]
    (stepA : ∀ n, A n ↪[L] A (n + 1)) (stepB : ∀ n, B n ↪[L] B (n + 1))
    (toB : ∀ n, A n ↪[L] B n) (liftB : ∀ n, B n ↪[L] A (n + 1))
    (hcomm₁ : ∀ n, (liftB n).comp (toB n) = stepA n)
    (hcomm₂ : ∀ n, (toB (n + 1)).comp (liftB n) = stepB n) :
    ∀ {i j : ℕ} (h : i ≤ j) (x : A i),
      toB j (DirectedSystem.natLERec stepA i j h x) =
        DirectedSystem.natLERec stepB i j h (toB i x) := by
  intro i j h; induction h with
  | refl =>
    intro x; simp [DirectedSystem.map_self
      (f := fun a b hab ↦ DirectedSystem.natLERec stepA a b hab),
      DirectedSystem.map_self (f := fun a b hab ↦ DirectedSystem.natLERec stepB a b hab)]
  | @step j' h' ih =>
    intro x
    rw [← DirectedSystem.map_map (f := fun a b hab ↦ DirectedSystem.natLERec stepA a b hab)
      h' j'.le_succ x, ← DirectedSystem.map_map (f := fun a b hab ↦
      DirectedSystem.natLERec stepB a b hab) h' j'.le_succ (toB i x),
      natLERec_succ_apply, natLERec_succ_apply, ← ih x]
    exact (congrArg (fun f : A j' ↪[L] A (j' + 1) ↦
        toB (j' + 1) (f (DirectedSystem.natLERec stepA i j' h' x))) (hcomm₁ j').symm).trans
      (congrArg (fun f : B j' ↪[L] B (j' + 1) ↦
        f (toB j' (DirectedSystem.natLERec stepA i j' h' x))) (hcomm₂ j'))

/-- Isomorphism between direct limits of two intertwined `ℕ`-chains. -/
noncomputable def intertwinedChainEquiv (A : ℕ → Type w₁) (B : ℕ → Type w₂)
    [∀ n, L.Structure (A n)] [∀ n, L.Structure (B n)]
    (stepA : ∀ n, A n ↪[L] A (n + 1)) (stepB : ∀ n, B n ↪[L] B (n + 1))
    (toB : ∀ n, A n ↪[L] B n) (liftB : ∀ n, B n ↪[L] A (n + 1))
    (hcomm₁ : ∀ n, (liftB n).comp (toB n) = stepA n)
    (hcomm₂ : ∀ n, (toB (n + 1)).comp (liftB n) = stepB n) :
    Language.DirectLimit A (DirectedSystem.natLERec stepA) ≃[L]
      Language.DirectLimit B (DirectedSystem.natLERec stepB) := by
  let fA := DirectedSystem.natLERec stepA; let fB := DirectedSystem.natLERec stepB
  let g : ∀ n, A n ↪[L] Language.DirectLimit B fB :=
    fun n ↦ (Language.DirectLimit.of L ℕ B fB n).comp (toB n)
  let Φ := Language.DirectLimit.lift L ℕ A fA g fun i j hij x ↦ by
    simp only [g, Embedding.comp_apply]
    rw [natLERec_intertwined_comm A B stepA stepB toB liftB hcomm₁ hcomm₂ hij x,
      Language.DirectLimit.of_f (hij := hij)]
  have hsurj : Function.Surjective Φ := fun y ↦ by
    obtain ⟨n, b, rfl⟩ := Language.DirectLimit.exists_of y
    refine ⟨Language.DirectLimit.of L ℕ A fA (n + 1) (liftB n b), ?_⟩
    simp only [Φ, Language.DirectLimit.lift_of, g, Embedding.comp_apply]
    rw [show toB (n + 1) (liftB n b) = fB n (n + 1) n.le_succ b from
      (congrArg (fun f : B n ↪[L] B (n + 1) ↦ f b) (hcomm₂ n)).trans
        (natLERec_succ_apply B stepB n b).symm, Language.DirectLimit.of_f (hij := n.le_succ)]
  exact ⟨Equiv.ofBijective Φ ⟨Φ.injective, hsurj⟩, Φ.map_fun', Φ.map_rel'⟩

private lemma isExistential_mapTermRel_aux {L₁ : Language.{u, v}} {L₂ : Language.{w₁, w₂}}
    {β₁ : Type w} {β₂ : Type w'}
    {ft : ∀ k, L₁.Term (β₁ ⊕ Fin k) → L₂.Term (β₂ ⊕ Fin k)}
    {fr : ∀ k, L₁.Relations k → L₂.Relations k} :
    ∀ {n : ℕ} {φ : L₁.BoundedFormula β₁ n},
      φ.IsExistential → (φ.mapTermRel ft fr fun _ ↦ id).IsExistential
  | _, _, .of_isQF hq => hq.mapTermRel.isExistential
  | _, _, .ex hφ => (isExistential_mapTermRel_aux hφ).ex

private lemma exists_isExistential_finset_sup {s : Finset L.Sentence}
    (hs : ∀ ε ∈ s, ε.IsExistential) :
    ∃ η : L.Sentence, η.IsExistential ∧
      (∀ (M : Type w₁) [L.Structure M] [Nonempty M], M ⊨ η ↔ ∃ ε ∈ s, M ⊨ ε) ∧
      (∀ (M : Type w₂) [L.Structure M] [Nonempty M], M ⊨ η ↔ ∃ ε ∈ s, M ⊨ ε) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, BoundedFormula.isQF_bot.isExistential, by simp, by simp⟩
  | @insert ε s' _ ih =>
    obtain ⟨η', hη', hη'₁, hη'₂⟩ := ih fun δ hδ ↦ hs δ (Finset.mem_insert_of_mem hδ)
    obtain ⟨η, hηE, hηEq⟩ := (hs ε (Finset.mem_insert_self ε s')).exists_sup hη'
    refine ⟨η, hηE, fun M _ _ ↦ ?_, fun M _ _ ↦ ?_⟩ <;>
      simp [← hηEq.models_sentence_iff (M := M), Sentence.realize_sup, hη'₁, hη'₂]

private lemma realize_alls_relabel_inr {k : ℕ} (ψ : L.Formula (Fin k))
    (M : Type w) [L.Structure M] :
    M ⊨ (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) ψ).alls ↔
      ∀ a : Fin k → M, ψ.Realize a := by
  simp only [Sentence.realize_alls, BoundedFormula.realize_relabel, Sum.elim_comp_inr]
  exact forall_congr' fun a ↦ by rw [Subsingleton.elim (a ∘ Fin.natAdd k) default]; exact Iff.rfl

/-- **Step 1 of the Chang–Łoś–Suszko Sandwich**: any nonempty model `A₀ : Type w` of
`forallExistsConsequences T` embeds into a nonempty model `B₀ : Type (max u v w)` of `T`
reflecting all existential `L.Formula A₀` formulas. -/
theorem exists_model_reflecting_existential (T : L.Theory) (A₀ : Type w) [L.Structure A₀]
    [Nonempty A₀] (hA₀ : A₀ ⊨ forallExistsConsequences T) :
    ∃ (B₀ : Type (max u v w)) (_ : L.Structure B₀) (_ : Nonempty B₀) (_ : B₀ ⊨ T)
      (f : A₀ ↪[L] B₀),
      ∀ (ψ : L.Formula A₀), ψ.IsExistential → ψ.Realize (f : A₀ → B₀) → ψ.Realize id := by
  classical
  -- Step 1: Show `T_{A₀} ∪ {¬ ε | ε existential, A₀ ⊭ ε}` is finitely satisfiable via `T_{∀∃}`.
  let N_set : Set L[[A₀]].Sentence :=
    {ξ | ∃ ε : L[[A₀]].Sentence, (ε.IsExistential ∧ ¬ A₀ ⊨ ε) ∧ ξ = ε.not}
  let Γ : L[[A₀]].Theory := (L.lhomWithConstants A₀).onTheory T ∪ N_set
  have hsat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
    let F_N : Finset L[[A₀]].Sentence := F.filter (· ∈ N_set)
    choose εf hεf_mem hεf_eq using fun ξ : ↥F_N ↦ (Finset.mem_filter.mp ξ.2).2
    obtain ⟨η, hηE, hηM₁, hηM₂⟩ := exists_isExistential_finset_sup (L := L[[A₀]])
      (s := F_N.attach.image εf)
      fun ε hε ↦ by rcases Finset.mem_image.mp hε with ⟨ξ, _, rfl⟩; exact (hεf_mem ξ).1
    by_contra hunsat
    have hTη : (L.lhomWithConstants A₀).onTheory T ⊨ᵇ η := by
      rw [Theory.models_sentence_iff]; intro M; by_contra hnη
      have : (M : Type (max u v w)) ⊨ (F : L[[A₀]].Theory) := ⟨fun ξ hξ ↦ by
        rcases hF hξ with hξT | hξN
        · exact Theory.realize_sentence_of_mem _ hξT
        · have heq := hεf_eq ⟨ξ, Finset.mem_filter.mpr ⟨hξ, hξN⟩⟩
          dsimp only at heq; rw [heq, Sentence.realize_not]
          exact fun hε ↦ hnη ((hηM₁ M).mpr
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hε⟩)⟩
      exact hunsat (Theory.Model.isSatisfiable (M : Type (max u v w)))
    let ψ : L.Formula A₀ := Formula.equivSentence.symm η
    have hψE : ψ.IsExistential := isExistential_mapTermRel_aux (isExistential_mapTermRel_aux hηE)
    let e : ↥ψ.freeVarFinset ≃ Fin ψ.freeVarFinset.card := ψ.freeVarFinset.equivFin
    let ψ₀ : L.Formula (Fin ψ.freeVarFinset.card) := ψ.restrictFreeVar e
    have hTχ : T ⊨ᵇ
        (BoundedFormula.relabel (Sum.inr : Fin ψ.freeVarFinset.card → Empty ⊕ _) ψ₀).alls := by
      rw [Theory.models_sentence_iff]; intro M; rw [realize_alls_relabel_inr]; intro a
      let v : A₀ → M := fun x ↦
        if hx : x ∈ ψ.freeVarFinset then a (e ⟨x, hx⟩) else Classical.arbitrary M
      let _ : (constantsOn A₀).Structure M := constantsOn.structure v
      have : M ⊨ (L.lhomWithConstants A₀).onTheory T :=
        (LHom.onTheory_model (L.lhomWithConstants A₀) T).mpr M.is_model
      exact (BoundedFormula.realize_restrictFreeVar (v := a) v
        (fun x ↦ (dite_eq_left_iff.mpr fun h ↦ absurd x.2 h).symm)).mpr
        ((Formula.realize_equivSentence_symm M η v).mpr (hTη.realize_sentence M))
    have hA₀χ : A₀ ⊨
        (BoundedFormula.relabel (Sum.inr : Fin ψ.freeVarFinset.card → Empty ⊕ _) ψ₀).alls :=
      Theory.realize_sentence_of_mem (forallExistsConsequences T)
        ⟨isPi_two_iff_exists_isExistential_alls.mpr
          ⟨_, _, (isExistential_restrictFreeVar_aux hψE e).relabel Sum.inr, rfl⟩, hTχ⟩
    have hA₀ψ : ψ.Realize (id : A₀ → A₀) :=
      (BoundedFormula.realize_restrictFreeVar (id : A₀ → A₀) (fun x ↦ by simp)).mp
        ((realize_alls_relabel_inr ψ₀ A₀).mp hA₀χ fun k ↦ (e.symm k).1)
    obtain ⟨ε, hεs, hA₀ε⟩ := (hηM₂ A₀).mp ((Formula.realize_equivSentence_symm_con A₀ η).mp hA₀ψ)
    rcases Finset.mem_image.mp hεs with ⟨ξ, _, rfl⟩; exact (hεf_mem ξ).2 hA₀ε
  -- Step 2: Extract `B₀ ⊨ T` and the diagram embedding `f : A₀ ↪[L] B₀` reflecting existentials.
  obtain ⟨B₀⟩ := hsat
  let _ : L.Structure B₀ := (L.lhomWithConstants A₀).reduct B₀
  have : (L.lhomWithConstants A₀).IsExpansionOn B₀ :=
    (L.lhomWithConstants A₀).isExpansionOn_reduct B₀
  have hB₀N : ∀ (ε : L[[A₀]].Sentence), ε.IsExistential → ¬ A₀ ⊨ ε → ¬ B₀ ⊨ ε :=
    fun ε hε hA₀ε hB₀ε ↦ (Sentence.realize_not B₀).mp
      (Theory.realize_sentence_of_mem Γ (Set.mem_union_right _ ⟨ε, ⟨hε, hA₀ε⟩, rfl⟩)) hB₀ε
  have : (B₀ : Type (max u v w)) ⊨ L.diagram A₀ := ⟨fun δ hδ ↦ by
    rw [mem_diagram] at hδ; by_contra hnB₀
    exact hB₀N δ.not hδ.1.not.isExistential
      (by rw [Sentence.realize_not, Classical.not_not]; exact hδ.2)
      ((Sentence.realize_not B₀).mpr hnB₀)⟩
  let f : A₀ ↪[L] B₀ := Embedding.ofModelsDiagram L A₀ B₀
  refine ⟨B₀, inferInstance, inferInstance,
    (LHom.onTheory_model (L.lhomWithConstants A₀) T (M := (B₀ : Type (max u v w)))).mp
      (B₀.is_model.mono Set.subset_union_left), f, fun ψ hψ hB₀ψ ↦ ?_⟩
  let ε : L[[A₀]].Sentence := Formula.equivSentence ψ
  have hB₀ε : B₀ ⊨ ε := by
    let _ : (constantsOn A₀).Structure B₀ := constantsOn.structure (f : A₀ → B₀)
    have hB₀' := (Formula.realize_equivSentence_symm B₀ ε f).mp (by simpa [ε] using hB₀ψ)
    have hreduct : @withConstantsStructure L B₀ ((L.lhomWithConstants A₀).reduct B₀) A₀
        (constantsOn.structure fun c ↦ (L.con c : B₀)) =
          (inferInstance : L[[A₀]].Structure B₀) := by
      refine Structure.ext (funext fun k ↦ funext fun s ↦ funext fun xs ↦ ?_)
        (funext fun _ ↦ funext fun | .inl _ => funext fun _ ↦ rfl | .inr R => R.elim)
      rcases s with s | c
      · rfl
      · cases k with | zero => rw [Unique.eq_default xs]; rfl | succ _ => exact c.elim
    rwa [show (f : A₀ → B₀) = fun m ↦ (L.con m : B₀) from
      funext fun m ↦ Embedding.ofModelsDiagram_apply L A₀ B₀ m, hreduct] at hB₀'
  by_contra hnA₀
  exact hB₀N ε (isExistential_mapTermRel_aux (isExistential_mapTermRel_aux hψ))
    (fun hA₀ε ↦ hnA₀ <| by
      have h := (Formula.realize_equivSentence_symm_con A₀ ε).mpr hA₀ε
      rw [show (fun a : A₀ ↦ (L.con a : A₀)) = id from rfl] at h; simpa [ε] using h) hB₀ε

private structure SandwichState (L : Language.{u, v}) (T₀ : L.Theory) where
  A : Type (max u v)
  B : Type (max u v)
  strA : L.Structure A
  strB : L.Structure B
  neA : Nonempty A
  neB : Nonempty B
  modA : A ⊨ forallExistsConsequences T₀
  modB : B ⊨ T₀
  toB : @Embedding L A B strA strB
  refl : ∀ ψ : L.Formula A, ψ.IsExistential →
    @Formula.Realize L B strB A ψ (toB : A → B) → @Formula.Realize L A strA A ψ id

private structure SandwichStep {T₀ : L.Theory} (s : SandwichState L T₀) where
  next : SandwichState L T₀
  stepA : @ElementaryEmbedding L s.A next.A s.strA next.strA
  stepB : @Embedding L s.B next.B s.strB next.strB
  liftB : @Embedding L s.B next.A s.strB next.strA
  comm₁ : @Embedding.comp L s.A s.B s.strA s.strB next.A next.strA liftB s.toB =
    @ElementaryEmbedding.toEmbedding L s.A next.A s.strA next.strA stepA
  comm₂ : @Embedding.comp L s.B next.A s.strB next.strA next.B next.strB next.toB liftB = stepB

private lemma exists_nextSandwichStep {T₀ : L.Theory} (s : SandwichState L T₀) :
    Nonempty (SandwichStep s) := by
  let _ := s.strA; let _ := s.strB; let _ := s.neA; let _ := s.neB
  have := s.modA; have := s.modB
  obtain ⟨A', _, _, j, g, hgcomm⟩ :=
    exists_embedding_into_elementary_extension_of_existential_imp
      (L := L) (M₁ := s.B) (M₂ := s.A) (s.toB : s.A → s.B) (id : s.A → s.A) s.refl
  have hA'mod := (j.theory_model_iff (forallExistsConsequences T₀)).mp s.modA
  obtain ⟨B', _, _, hB'T, f', hf'refl⟩ := exists_model_reflecting_existential T₀ A' hA'mod
  exact ⟨⟨⟨A', B', inferInstance, inferInstance, inferInstance, inferInstance,
    hA'mod, hB'T, f', hf'refl⟩, j, f'.comp g, g, Embedding.ext hgcomm, rfl⟩⟩

private noncomputable def nextSandwichStep {T₀ : L.Theory} (s : SandwichState L T₀) :
    SandwichStep s := Classical.choice (exists_nextSandwichStep s)

private noncomputable def sandwichChain {T₀ : L.Theory} (s₀ : SandwichState L T₀) :
    ℕ → SandwichState L T₀
  | 0 => s₀
  | n + 1 => (nextSandwichStep (sandwichChain s₀ n)).next

private lemma exists_sandwich_chain_of_forallExistsConsequences (T₀ : L.Theory)
    (A₀ : Type (max u v)) [L.Structure A₀] [Nonempty A₀]
    (hA₀ : A₀ ⊨ forallExistsConsequences T₀) :
    ∃ (B : ULift.{max u v} ℕ → Type (max u v))
      (_ : ∀ i, L.Structure (B i)) (_ : ∀ i, Nonempty (B i))
      (fB : ∀ i j, i ≤ j → B i ↪[L] B j) (_ : DirectedSystem B fun i j h ↦ fB i j h)
      (_ : A₀ ↪ₑ[L] Language.DirectLimit B fB), ∀ i, B i ⊨ T₀ := by
  -- Step 1: Build the intertwined `ℕ`-chain `A₀ ↪ₑ A₁ ↪ₑ ...` and `B₀ ↪ B₁ ↪ ...`.
  let _ : LinearOrder (ULift.{max u v} ℕ) := LinearOrder.lift' ULift.down ULift.down_injective
  obtain ⟨B₀, _, _, hB₀T, f₀, h₀refl⟩ := exists_model_reflecting_existential T₀ A₀ hA₀
  let chain := sandwichChain
    ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance, hA₀, hB₀T, f₀, h₀refl⟩
  let _ : ∀ n, L.Structure (chain n).A := fun n ↦ (chain n).strA
  let _ : ∀ n, L.Structure (chain n).B := fun n ↦ (chain n).strB
  let stepAE : ∀ n, (chain n).A ↪ₑ[L] (chain (n + 1)).A := fun n ↦
    (nextSandwichStep (chain n)).stepA
  let stepB : ∀ n, (chain n).B ↪[L] (chain (n + 1)).B := fun n ↦
    (nextSandwichStep (chain n)).stepB
  -- Step 2: Embed `A₀` elementarily into `DirectLimit A` via `DirectLimit.ofElementary` and
  -- transfer along the `natLERec` isomorphism and `intertwinedChainEquiv`.
  let fNat := DirectedSystem.natLERec fun r ↦ (stepAE r).toEmbedding
  let fNatElem := Language.natElementaryChain stepAE
  have hnatEq : ∀ {i j : ℕ} (h : i ≤ j) (x : (chain i).A),
      (fNatElem i j h) x = fNat i j h x := by
    intro i j h; induction h with
    | refl =>
      intro x
      simp [fNatElem, fNat, DirectedSystem.map_self
        (f := fun a b hab ↦ DirectedSystem.natLERec (fun r ↦ (stepAE r).toEmbedding) a b hab)]
    | @step j' h' ih =>
      intro x
      dsimp only [fNatElem, fNat]
      rw [Language.natElementaryChain_succ stepAE h', ElementaryEmbedding.comp_apply]
      have h'x : (fNatElem i j' h') x = fNat i j' h' x := ih x
      dsimp only [fNatElem, fNat] at h'x
      rw [h'x, ← DirectedSystem.map_map
        (f := fun a b hab ↦ DirectedSystem.natLERec (fun r ↦ (stepAE r).toEmbedding) a b hab)
        h' j'.le_succ x,
        natLERec_succ_apply]
      rfl
  let gA : ∀ n, (chain n).A ↪[L] Language.DirectLimit (fun k ↦ (chain k).A) fNat :=
    fun n ↦ Language.DirectLimit.of L ℕ (fun k ↦ (chain k).A) fNat n
  let ΦA := Language.DirectLimit.lift L ℕ (fun n ↦ (chain n).A)
    (fun i j h ↦ (fNatElem i j h).toEmbedding) gA fun i j hij x ↦ by
      simp only [gA, ElementaryEmbedding.coe_toEmbedding]
      rw [hnatEq hij x]; exact Language.DirectLimit.of_f (hij := hij)
  have hsurjA : Function.Surjective ΦA := fun z ↦ by
    obtain ⟨n, a, rfl⟩ := Language.DirectLimit.exists_of z
    exact ⟨_, Language.DirectLimit.lift_of gA _ a⟩
  let isoNat : Language.DirectLimit (fun n ↦ (chain n).A)
      (fun i j h ↦ (fNatElem i j h).toEmbedding) ≃[L]
      Language.DirectLimit (fun n ↦ (chain n).A) fNat :=
    ⟨Equiv.ofBijective ΦA ⟨ΦA.injective, hsurjA⟩, ΦA.map_fun', ΦA.map_rel'⟩
  let eA : A₀ ↪ₑ[L] Language.DirectLimit (fun n ↦ (chain n).A) fNat :=
    isoNat.toElementaryEmbedding.comp
      (Language.DirectLimit.ofElementary L ℕ (fun n ↦ (chain n).A) fNatElem 0)
  let isoAB := intertwinedChainEquiv (fun n ↦ (chain n).A) (fun n ↦ (chain n).B)
    (fun n ↦ (stepAE n).toEmbedding) stepB (fun n ↦ (chain n).toB)
    (fun n ↦ (nextSandwichStep (chain n)).liftB)
    (fun n ↦ (nextSandwichStep (chain n)).comm₁) (fun n ↦ (nextSandwichStep (chain n)).comm₂)
  -- Step 3: Reindex the `B`-chain over `ULift ℕ` in `Type (max u v)`.
  let B' : ULift.{max u v} ℕ → Type (max u v) := fun i ↦ (chain i.down).B
  let fB : ∀ i j, i ≤ j → B' i ↪[L] B' j := fun i j h ↦
    DirectedSystem.natLERec stepB i.down j.down h
  have : DirectedSystem B' fun i j h ↦ fB i j h :=
    { map_self := fun _ x ↦ DirectedSystem.map_self
        (f := fun a b hab ↦ DirectedSystem.natLERec stepB a b hab) x
      map_map := fun _ _ _ hij hjk x ↦ DirectedSystem.map_map
        (f := fun a b hab ↦ DirectedSystem.natLERec stepB a b hab) hij hjk x }
  let gB : ∀ n, (chain n).B ↪[L] Language.DirectLimit B' fB := fun n ↦
    Language.DirectLimit.of L (ULift.{max u v} ℕ) B' fB ⟨n⟩
  let ΦB := Language.DirectLimit.lift L ℕ (fun n ↦ (chain n).B) (DirectedSystem.natLERec stepB)
    gB fun i j hij x ↦ Language.DirectLimit.of_f (L := L) (ι := ULift.{max u v} ℕ) (G := B')
      (f := fB) (i := ⟨i⟩) (j := ⟨j⟩) (hij := hij) (x := x)
  have hsurjB : Function.Surjective ΦB := fun z ↦ by
    obtain ⟨⟨n⟩, b, rfl⟩ := Language.DirectLimit.exists_of z
    exact ⟨_, Language.DirectLimit.lift_of gB _ b⟩
  refine ⟨B', fun i ↦ (chain i.down).strB, fun i ↦ (chain i.down).neB, fB, inferInstance,
    (Equiv.toElementaryEmbedding ⟨Equiv.ofBijective ΦB ⟨ΦB.injective, hsurjB⟩, ΦB.map_fun',
      ΦB.map_rel'⟩).comp (isoAB.toElementaryEmbedding.comp eA),
    fun i ↦ (chain i.down).modB⟩

/-- **Backward Implication of Chang–Łoś–Suszko (Consequences Form)**. -/
theorem IsChainUnionClosedTheory.models_of_forallExistsConsequences {T : L.Theory}
    (hC : IsChainUnionClosedTheory T) (A₀ : Type (max u v)) [L.Structure A₀] [Nonempty A₀]
    (hA₀ : A₀ ⊨ forallExistsConsequences T) : A₀ ⊨ T := by
  let _ : LinearOrder (ULift.{max u v} ℕ) := LinearOrder.lift' ULift.down ULift.down_injective
  obtain ⟨B, _, _, fB, _, e, hBT⟩ := exists_sandwich_chain_of_forallExistsConsequences T A₀ hA₀
  exact (e.theory_model_iff T).mpr (hC (ULift.{max u v} ℕ) B fB hBT)

/-- **Backward Implication of Chang–Łoś–Suszko**: every chain-union-closed theory is
`∀∃`-axiomatizable. -/
theorem IsChainUnionClosedTheory.isForallExistsAxiomatizable {T : L.Theory}
    (hC : IsChainUnionClosedTheory T) : IsForallExistsAxiomatizable T :=
  ⟨forallExistsConsequences T, fun _ h ↦ h.1, fun M _ _ ↦
    ⟨fun _ ↦ model_forallExistsConsequences_of_model, hC.models_of_forallExistsConsequences M⟩⟩

/-- **Chang–Łoś–Suszko Chain Preservation Theorem (`List.TFAE`)**. -/
theorem changLosSuszko_tfae (T : L.Theory) :
    List.TFAE
      [IsForallExistsAxiomatizable T, IsChainUnionClosedTheory T,
       IsSubstructureChainClosedTheory T] := by
  tfae_have 1 → 2 := by
    rintro ⟨T₀, hT₀, hiff⟩ ι _ _ G _ _ f _ hG
    have : Nonempty (Language.DirectLimit G f) :=
      ⟨Language.DirectLimit.of L ι G f (Classical.arbitrary ι) (Classical.arbitrary _)⟩
    exact (hiff (Language.DirectLimit G f)).mpr ⟨fun φ hφ ↦
      directLimit_realize_of_isPi_two G f (hT₀ φ hφ) fun i ↦ by
        have := (hiff (G i)).mp (hG i); exact Theory.realize_sentence_of_mem T₀ hφ⟩
  tfae_have 2 → 3 := by
    intro hC ι _ _ M _ S hmono _ hS
    let S' : ι →o L.Substructure M := ⟨S, hmono⟩
    have := hC ι (fun i ↦ S' i) (fun _ _ h ↦ Substructure.inclusion (S'.monotone h)) hS
    exact StrongHomClass.theory_model (Language.DirectLimit.Equiv_iSup S')
  tfae_have 3 → 2 := by
    intro hsub ι _ _ G _ _ f _ hG
    let M := Language.DirectLimit G f
    let S : ι → L.Substructure M := fun i ↦ (Language.DirectLimit.of L ι G f i).toHom.range
    have : ∀ i, Nonempty (S i) := fun i ↦
      ⟨⟨Language.DirectLimit.of L ι G f i (Classical.arbitrary (G i)), Hom.mem_range_self _ _⟩⟩
    have hsupT : (⨆ i, S i : L.Substructure M) ⊨ T := hsub ι M S (fun i j hij x ⟨a, ha⟩ ↦
      ⟨f i j hij a, by rw [← ha]; exact Language.DirectLimit.of_f (hij := hij)⟩)
      (fun i ↦ StrongHomClass.theory_model (Language.DirectLimit.of L ι G f i).equivRange)
    have : (⊤ : L.Substructure M) ⊨ T := by
      rwa [Language.DirectLimit.iSup_range_of_eq_top] at hsupT
    exact StrongHomClass.theory_model (Substructure.topEquiv (L := L) (M := M))
  tfae_have 2 → 1 := IsChainUnionClosedTheory.isForallExistsAxiomatizable; tfae_finish

/-- **Chang–Łoś–Suszko Chain Preservation Theorem**. -/
theorem changLosSuszko_chainUnionClosed_iff_forallExists (T : L.Theory) :
    IsChainUnionClosedTheory T ↔ IsForallExistsAxiomatizable T := (changLosSuszko_tfae T).out 2 1

/-- **Chang–Łoś–Suszko Theorem for Sentences**. -/
theorem changLosSuszko_sentence_iff_forallExists {T : L.Theory} {φ : L.Sentence} :
    (∀ (ι : Type (max u v)) [LinearOrder ι] [Nonempty ι] (G : ι → Type (max u v))
      [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
      (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h],
      (∀ i, G i ⊨ T) → Language.DirectLimit G f ⊨ T →
        (∀ i, G i ⊨ φ) → Language.DirectLimit G f ⊨ φ) ↔
      ∃ θ : L.Sentence, BoundedFormula.IsPi 2 θ ∧ (φ ⇔[T] θ) := by
  refine ⟨fun hpres ↦ ?_, fun ⟨θ, hθAE, hiff⟩ ι _ _ G _ _ f _ hGT hlimT hGφ ↦ ?_⟩
  · -- Step 1: Apply the sandwich chain to `T ∪ {φ}` to show `T ∪ (T ∪ {φ})_{∀∃} ⊨ᵇ φ`.
    let U : L.Theory := forallExistsConsequences (T ∪ {φ})
    have hTU : (T ∪ U) ⊨ᵇ φ := by
      rw [Theory.models_iff_not_satisfiable]; rintro ⟨A₀⟩
      let _ : LinearOrder (ULift.{max u v} ℕ) := LinearOrder.lift' ULift.down ULift.down_injective
      obtain ⟨B, _, _, fB, _, e, hBTφ⟩ := exists_sandwich_chain_of_forallExistsConsequences
        (T ∪ {φ}) A₀ (A₀.is_model.mono (Set.subset_union_right.trans Set.subset_union_left))
      exact ((Sentence.realize_not A₀).mp (Theory.realize_sentence_of_mem ((T ∪ U) ∪ {φ.not})
        (Set.mem_union_right _ rfl))) ((e.map_sentence φ).mpr (hpres (ULift.{max u v} ℕ) B fB
        (fun i ↦ (hBTφ i).mono Set.subset_union_left) ((e.theory_model_iff T).mp
          (A₀.is_model.mono (Set.subset_union_left.trans Set.subset_union_left)))
        (fun i ↦ Theory.model_singleton_iff.mp ((hBTφ i).mono Set.subset_union_right))))
    -- Step 2: Compactness yields a finite `U₀ ⊆ U` whose `Π₂` conjunction is `T`-equiv to `φ`.
    obtain ⟨F, hFsub, hFφ⟩ := Theory.models_iff_finset_models.mp hTU
    classical
    let U₀ : Finset L.Sentence := F.filter (· ∈ U)
    obtain ⟨θ, hθAE, hθM⟩ := exists_isPi_two_iff_finset (s := U₀) fun η hη ↦
      (mem_forallExistsConsequences.mp (Finset.mem_filter.mp hη).2).1
    refine ⟨θ, hθAE, Theory.Iff.trans (Theory.Iff.refl φ) ?_⟩
    rw [Theory.Iff, Theory.models_sentence_iff]; intro M; rw [Sentence.realize_iff]
    refine ⟨fun hMφ ↦ ?_, fun hMθ ↦ ?_⟩
    · have : (M : Type (max u v)) ⊨ T ∪ {φ} := M.is_model.union
        (Theory.model_singleton_iff.mpr hMφ)
      exact (hθM M).mpr ⟨fun η hη ↦ ((mem_forallExistsConsequences.mp
        (Finset.mem_filter.mp hη).2).2).realize_sentence M⟩
    · have : (M : Type (max u v)) ⊨ T ∪ (U₀ : L.Theory) := M.is_model.union ((hθM M).mp hMθ)
      exact (Theory.models_of_models_theory (T := T ∪ (U₀ : L.Theory))
        (fun _ hψ ↦ Theory.models_sentence_of_mem ((hFsub hψ).elim Or.inl fun hU ↦
          Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hψ, hU⟩)))) hFφ).realize_sentence M
  · have : Nonempty (Language.DirectLimit G f) :=
      ⟨Language.DirectLimit.of L ι G f (Classical.arbitrary ι) (Classical.arbitrary _)⟩
    exact (hiff.models_sentence_iff (M := Language.DirectLimit G f)).mpr
      (directLimit_realize_of_isPi_two G f hθAE fun i ↦ by
        have := hGT i; exact (hiff.models_sentence_iff (M := G i)).mp (hGφ i))

/-- Universe-unrestricted equivalence with `forallExistsConsequences T`. -/
theorem models_of_forallExistsConsequences_any_universe {T : L.Theory}
    (hAE : ∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀],
      M₀ ⊨ forallExistsConsequences T → M₀ ⊨ T)
    (M : Type w) [L.Structure M] [Nonempty M] :
    M ⊨ T ↔ M ⊨ forallExistsConsequences T := by
  refine ⟨fun _ ↦ model_forallExistsConsequences_of_model, fun hMAE ↦ ⟨fun φ hφT ↦ ?_⟩⟩
  by_contra hnotφ
  have : M ⊨ forallExistsConsequences T ∪ {φ.not} :=
    hMAE.union (Theory.model_singleton_iff.mpr ((Sentence.realize_not M).mpr hnotφ))
  obtain ⟨M₀⟩ := Theory.Model.isSatisfiable (T := forallExistsConsequences T ∪ {φ.not}) M
  have : (M₀ : Type (max u v)) ⊨ T := hAE M₀ (M₀.is_model.mono Set.subset_union_left)
  exact ((Sentence.realize_not M₀).mp (Theory.realize_sentence_of_mem
    (forallExistsConsequences T ∪ {φ.not}) (Set.mem_union_right _ rfl)))
    (Theory.realize_sentence_of_mem T hφT)

/-- Universe-unrestricted directed-colimit preservation for chain-union-closed theories. -/
theorem models_of_chainUnionClosed_any_universe {T : L.Theory} (hC : IsChainUnionClosedTheory T)
    {ι : Type w₁} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (G : ι → Type w₂)
    [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h ↦ f i j h]
    (hG : ∀ i, G i ⊨ T) : Language.DirectLimit G f ⊨ T := by
  have : Nonempty (Language.DirectLimit G f) :=
    ⟨Language.DirectLimit.of L ι G f (Classical.arbitrary ι) (Classical.arbitrary _)⟩
  rw [models_of_forallExistsConsequences_any_universe hC.models_of_forallExistsConsequences
    (Language.DirectLimit G f)]
  exact ⟨fun φ hφ ↦ directLimit_realize_of_isPi_two G f hφ.1 fun i ↦ by
    have := hG i; have := model_forallExistsConsequences_of_model (T := T) (M := G i)
    exact Theory.realize_sentence_of_mem (forallExistsConsequences T) hφ⟩

/-- Universe-unrestricted substructure-chain preservation for chain-union-closed theories. -/
theorem models_of_substructureChainClosed_any_universe {T : L.Theory}
    (hC : IsChainUnionClosedTheory T) {ι : Type w₁} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {M : Type w₂} [L.Structure M] (S : ι →o L.Substructure M)
    [∀ i, Nonempty (S i)] (hS : ∀ i, S i ⊨ T) : (⨆ i, S i : L.Substructure M) ⊨ T := by
  have := models_of_chainUnionClosed_any_universe hC (fun i ↦ S i)
    (fun _ _ h ↦ Substructure.inclusion (S.monotone h)) hS
  exact StrongHomClass.theory_model (Language.DirectLimit.Equiv_iSup S)

/-- Universe-unrestricted equivalence for `∀∃`-axiomatizations. -/
theorem models_of_forallExistsAxiomatizable_any_universe {T T₀ : L.Theory}
    (hAE : ∀ φ ∈ T₀, BoundedFormula.IsPi 2 φ)
    (hiff : ∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀], M₀ ⊨ T ↔ M₀ ⊨ T₀)
    (M : Type w) [L.Structure M] [Nonempty M] : M ⊨ T ↔ M ⊨ T₀ := by
  have hAx : IsForallExistsAxiomatizable T := ⟨T₀, hAE, hiff⟩
  have hC : IsChainUnionClosedTheory T := ((changLosSuszko_tfae T).out 1 2).mp hAx
  refine ⟨fun _ ↦ ⟨fun φ hφ ↦ ?_⟩, fun _ ↦ ?_⟩
  · refine (Theory.models_sentence_iff (T := T) (φ := φ).mpr fun M₀ ↦ ?_).realize_sentence M
    have : (M₀ : Type (max u v)) ⊨ T₀ := (hiff M₀).mp M₀.is_model
    exact Theory.realize_sentence_of_mem T₀ hφ
  · rw [models_of_forallExistsConsequences_any_universe hC.models_of_forallExistsConsequences M]
    refine ⟨fun θ ⟨_, hTθ⟩ ↦
      (Theory.models_sentence_iff (T := T₀) (φ := θ).mpr fun M₀ ↦ ?_).realize_sentence M⟩
    have : (M₀ : Type (max u v)) ⊨ T := (hiff M₀).mpr M₀.is_model
    exact hTθ.realize_sentence M₀

-- Concrete separation checks distinguishing universal (`Theory.simpleGraph`),
-- `∀∃` non-universal (`strictLinearOrderTheory ∪ {axiomO5}`), and non-`∀∃`
-- (`strictLinearOrderTheory ∪ {∃ x ∀ y, ¬ (x < y)}` along `Fin (n + 1)`) theories.
example :
    (∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ T.IsUniversal ∧ IsSubstructureClosedTheory T) ∧
    (∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ IsForallExistsAxiomatizable T ∧ IsChainUnionClosedTheory T ∧
        ¬ IsSubstructureClosedTheory T ∧ ¬ IsUniversalAxiomatizable T) ∧
    (∃ (L : Language.{0, 0}) (T : L.Theory),
      T.IsSatisfiable ∧ ¬ IsChainUnionClosedTheory T ∧ ¬ IsForallExistsAxiomatizable T ∧
        ∃ (G : ℕ → Type) (_ : ∀ i, L.Structure (G i)) (_ : ∀ i, Nonempty (G i))
          (f : ∀ i j, i ≤ j → G i ↪[L] G j) (_ : DirectedSystem G fun i j h ↦ f i j h),
          (∀ i, G i ⊨ T) ∧ ¬ Language.DirectLimit G f ⊨ T) := by
  refine ⟨?_, ?_, ?_⟩
  · let _ : Language.graph.Structure (Fin 2) := (⊥ : SimpleGraph (Fin 2)).structure
    have hU : Theory.simpleGraph.IsUniversal := ⟨fun φ hφ ↦ by
      simp only [Theory.simpleGraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with rfl | rfl <;>
        [exact adj.isUniversal_irreflexive; exact adj.isUniversal_symmetric]⟩
    exact ⟨Language.graph, Theory.simpleGraph, Fin 2, inferInstance, inferInstance,
      simpleGraph_model _, hU, (losTarski_substructureClosed_iff_universal
        Theory.simpleGraph).mpr IsUniversalAxiomatizable.of_isUniversal⟩
  · let L := Language.strictOrder; let T : L.Theory := strictLinearOrderTheory L ∪ {axiomO5 L}
    let _ : L.Structure ℕ := strictOrderStructure ℕ
    have hNatT : ℕ ⊨ T := Theory.Model.union inferInstance
      (Theory.model_singleton_iff.mpr ((realize_axiomO5_iff (L := L)).mpr inferInstance))
    have hAE := IsForallExistsAxiomatizable.of_mem (T := T) fun φ hφ ↦ by
      rcases hφ with hφO | hφ5
      · refine isPi_two_of_isUniversal ?_
        rw [strictLinearOrderTheory_def] at hφO
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφO
        rcases hφO with rfl | rfl | rfl
        · rw [axiomO1_def]
          exact ((Term.isQF_bdLt _ _).imp (Term.isQF_bdLt _ _).not).isUniversal.all.all
        · rw [axiomO2_def]; exact (((Term.isQF_bdLt _ _).inf (Term.isQF_bdLt _ _)).imp
            (Term.isQF_bdLt _ _)).isUniversal.all.all.all
        · rw [axiomO3_def]; exact (((Term.isQF_bdLt _ _).sup
            (BoundedFormula.IsAtomic.equal _ _).isQF).sup (Term.isQF_bdLt _ _)).isUniversal.all.all
      · rw [Set.mem_singleton_iff.mp hφ5, axiomO5_def]
        exact isPi_two_iff_exists_isExistential_alls.mpr
          ⟨1, ∃' ((&0).bdLt &1), (Term.isQF_bdLt _ _).isExistential.ex, rfl⟩
    have hnSub : ¬ IsSubstructureClosedTheory T := fun hsub ↦ by
      let S : L.Substructure ℕ := Substructure.closure L ({0} : Set ℕ)
      have : Nonempty S := ⟨⟨0, Substructure.subset_closure (Set.mem_singleton 0)⟩⟩
      have : S ⊨ T := hsub ℕ S inferInstance
      obtain ⟨y, hy⟩ := ((realize_axiomO5_iff (L := L) (M := S)).mp
        (Theory.realize_sentence_of_mem T (Set.mem_union_right _ (Set.mem_singleton _)))).exists_gt
        ⟨0, Substructure.subset_closure (Set.mem_singleton 0)⟩
      have hy0 : (y : ℕ) = 0 := Set.mem_singleton_iff.mp
        (by have h := y.2; rwa [Substructure.mem_closure_iff_of_isRelational] at h)
      have : (0 : ℕ) < (y : ℕ) := hy; omega
    exact ⟨L, T, ℕ, inferInstance, inferInstance, hNatT, hAE,
      ((changLosSuszko_tfae T).out 1 2).mp hAE, hnSub,
      fun hU ↦ hnSub ((losTarski_substructureClosed_iff_universal T).mpr hU)⟩
  · let L := Language.strictOrder; let hasMax : L.Sentence := ∃' ∀' ∼((&0).bdLt &1)
    let T : L.Theory := strictLinearOrderTheory L ∪ {hasMax}
    let G : ℕ → Type := fun n ↦ Fin (n + 1)
    let _ : ∀ n, L.Structure (G n) := fun n ↦ strictOrderStructure (Fin (n + 1))
    let _ : ∀ n, Nonempty (G n) := fun n ↦ ⟨0⟩
    let stepEmb : ∀ n, G n ↪[L] G (n + 1) := fun n ↦ strictOrder.embeddingOfOrderEmbedding
      (OrderEmbedding.ofStrictMono Fin.castSucc fun _ _ h ↦ h)
    let f : ∀ i j, i ≤ j → G i ↪[L] G j := DirectedSystem.natLERec stepEmb
    have hGT : ∀ n, G n ⊨ T := fun n ↦ Theory.Model.union inferInstance
      (Theory.model_singleton_iff.mpr <| by
        simp only [hasMax, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
          BoundedFormula.realize_all, BoundedFormula.realize_not, Term.realize_bdLt]
        exact ⟨Fin.last n, fun y ↦ not_lt_of_ge (Fin.le_last y)⟩)
    have hnotlim : ¬ Language.DirectLimit G f ⊨ T := fun hlimT ↦ by
      have hlimMax : Language.DirectLimit G f ⊨ hasMax :=
        Theory.realize_sentence_of_mem T (Set.mem_union_right _ (Set.mem_singleton _))
      simp only [hasMax, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_all, BoundedFormula.realize_not] at hlimMax
      obtain ⟨z, hz⟩ := hlimMax; obtain ⟨n, k, rfl⟩ := Language.DirectLimit.exists_of z
      let w := Language.DirectLimit.of L ℕ G f (n + 1) (Fin.last (n + 1)); apply hz w
      have hcomp : Language.DirectLimit.of L ℕ G f (n + 1) ∘ ![stepEmb n k, Fin.last (n + 1)] =
          ![Language.DirectLimit.of L ℕ G f n k, w] := by
        ext i; fin_cases i
        · change Language.DirectLimit.of L ℕ G f (n + 1) (stepEmb n k) = _
          rw [← natLERec_succ_apply G stepEmb n k, Language.DirectLimit.of_f (hij := n.le_succ)]
          rfl
        · rfl
      have hrelLim := ((Language.DirectLimit.of L ℕ G f (n + 1)).map_rel (ltSymb : L.Relations 2)
        ![stepEmb n k, Fin.last (n + 1)]).mpr (Fin.castSucc_lt_last k)
      rw [hcomp] at hrelLim; rw [Term.bdLt_def]
      simp only [Relations.boundedFormula₂, BoundedFormula.realize_rel, Function.comp_def]
      exact Eq.mp (congrArg _ (by ext i; fin_cases i <;> rfl)) hrelLim
    have hnC : ¬ IsChainUnionClosedTheory T := fun hC ↦ hnotlim (hC ℕ G f hGT)
    exact ⟨L, T, Theory.Model.isSatisfiable (G 0), hnC,
      fun hAE ↦ hnC (((changLosSuszko_tfae T).out 1 2).mp hAE),
      G, inferInstance, inferInstance, f, inferInstance, hGT, hnotlim⟩

end ChangLosSuszko

end PaperLib.ModelTheory.Substructures

end
