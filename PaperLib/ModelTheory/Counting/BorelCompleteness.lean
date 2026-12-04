module

public import PaperLib.ModelTheory.Counting.GraphTranslation
public import TauCeti.ModelTheory.Counting.EquivalenceRelation
public import TauCeti.SetTheory.Descriptive.BorelReducibility

import PaperLib.ModelTheory.Counting.Borel
import PaperLib.ModelTheory.Encoding.RelationalConfiguration.Scott
import TauCeti.ModelTheory.Counting.LanguageEquiv
import TauCeti.ModelTheory.Counting.PureSet

/-!
# Friedman–Stanley Borel Reducibility and Borel Completeness

This module develops Friedman–Stanley (1989) Borel reducibility and Borel completeness for
$\mathcal{L}_{\omega_1\omega}$ sentences over relational signatures and for first-order theories
over arbitrary countable signatures, working on the canonical Polish/standard Borel spaces
`TauCeti.RelationalConfiguration.modelsOf (V := ℕ) φ` equipped with restricted isomorphism
`TauCeti.RelationalConfiguration.isoSetoidOn ℕ φ`.

## Main declarations

- `FirstOrder.Language.SentenceBorelReducible`, `FirstOrder.Language.SentenceBorelBireducible`:
  Borel reducibility and bireducibility of $\mathcal{L}_{\omega_1\omega}$ sentences on their
  $\mathbb{N}$-model spaces, together with preorder/equivalence laws, quotient cardinality
  monotonicity, pullback of Borel isomorphism graphs, language-equivalence invariance
  (`FirstOrder.Language.LEquiv.sentenceBorelReducible_onBoundedFormulaInf`,
  `FirstOrder.Language.LEquiv.sentenceBorelBireducible_onBoundedFormulaInf`), and semantic
  equivalence invariance on $\mathbb{N}$-models.
- `FirstOrder.Language.Theory.graphTranslationSentence`,
  `FirstOrder.Language.Theory.realize_graphTranslationSentence_iff`,
  `FirstOrder.Language.Theory.carrierModelEquivGraphTranslation`,
  `FirstOrder.Language.Theory.carrierModelClassesEquivGraphTranslation`,
  `FirstOrder.Language.Theory.isomorphismSpectrum_aleph0_eq_mk_quotient_graphTranslation`:
  graph-translated $\mathcal{L}_{\omega_1\omega}$ sentence of a first-order theory over
  `[Countable L.Symbols]` and canonical bridges to `T.CarrierModelClasses ℕ` and
  `T.isomorphismSpectrum ℵ₀`.
- `FirstOrder.Language.Theory.BorelReducible`, `FirstOrder.Language.Theory.BorelBireducible`,
  `FirstOrder.Language.Theory.HasBorelIsomorphism`,
  `FirstOrder.Language.LEquiv.borelBireducible_onTheory`: Borel reducibility, bireducibility, and
  Borelness of isomorphism on $\mathbb{N}$-models for arbitrary countable-signature first-order
  theories, including preorder/equivalence laws, spectral monotonicity and invariance, language
  equivalence invariance, agreement with relational conjunctions when `[L.IsRelational]`, and
  pullback/preservation of `HasBorelIsomorphism`.
- `FirstOrder.Language.IsBorelCompleteSentence`,
  `FirstOrder.Language.isBorelCompleteSentence_iff_polymorphic`,
  `FirstOrder.Language.Theory.IsBorelComplete`,
  `FirstOrder.Language.LEquiv.isBorelComplete_onTheory_iff`: Friedman–Stanley Borel completeness
  for sentences and first-order theories, polymorphic equivalence across all universe levels,
  upward closure under Borel reducibility, language-equivalence invariance, continuum-many
  $\mathbb{N}$-models (`mk_quotient_eq_continuum` and `isomorphismSpectrum_aleph0_eq_continuum`),
  and non-smoothness (`not_isSmooth`).
- `FirstOrder.Language.not_isBorelCompleteSentence_empty_top`,
  `FirstOrder.Language.sentenceBorelReducible_empty_top_equivalenceRelationSentence`,
  `FirstOrder.Language.not_sentenceBorelReducible_equivalenceRelationSentence_empty_top`,
  `FirstOrder.Language.Theory.not_isBorelComplete_of_language_empty`,
  `FirstOrder.Language.Theory.not_isBorelComplete_empty_completeTheory_nat`,
  `FirstOrder.Language.Theory.borelReducible_empty_theory_simpleGraph`,
  `FirstOrder.Language.Theory.not_borelReducible_simpleGraph_empty_theory`: concrete positive and
  negative witnesses.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language MeasureTheory Set TauCeti
open TauCeti.RelationalConfiguration

namespace FirstOrder.Language

/-! ### Section 1: Borel reducibility on `L_{ω₁ω}` sentences -/

section SentenceReducibility

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {L₁ : Language.{u₁, v₁}} [L₁.IsRelational]
variable {L₂ : Language.{u₂, v₂}} [L₂.IsRelational]
variable {L₃ : Language.{u₃, v₃}} [L₃.IsRelational]

/-- **Friedman–Stanley Borel reducibility of `L_{ω₁ω}` sentences.** A sentence `φ₁ : L₁.Sentenceω`
is Borel reducible to `φ₂ : L₂.Sentenceω` when restricted isomorphism `isoSetoidOn ℕ φ₁` on
`modelsOf (V := ℕ) φ₁` is Borel reducible to `isoSetoidOn ℕ φ₂` on `modelsOf (V := ℕ) φ₂`. -/
def SentenceBorelReducible (φ₁ : L₁.Sentenceω) (φ₂ : L₂.Sentenceω) : Prop :=
  (isoSetoidOn ℕ φ₁).BorelReducible (isoSetoidOn ℕ φ₂)

/-- Explicit unfolding identity for `SentenceBorelReducible`. -/
theorem sentenceBorelReducible_def (φ₁ : L₁.Sentenceω) (φ₂ : L₂.Sentenceω) :
    SentenceBorelReducible φ₁ φ₂ = (isoSetoidOn ℕ φ₁).BorelReducible (isoSetoidOn ℕ φ₂) := rfl

/-- Propositional unfolding equivalence for `SentenceBorelReducible`. -/
@[grind =] theorem sentenceBorelReducible_iff {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω} :
    SentenceBorelReducible φ₁ φ₂ ↔ (isoSetoidOn ℕ φ₁).BorelReducible (isoSetoidOn ℕ φ₂) := Iff.rfl

/-- **Friedman–Stanley Borel bireducibility of `L_{ω₁ω}` sentences.** Two sentences are Borel
bireducible when their restricted isomorphism relations on `ℕ`-models are Borel bireducible. -/
def SentenceBorelBireducible (φ₁ : L₁.Sentenceω) (φ₂ : L₂.Sentenceω) : Prop :=
  (isoSetoidOn ℕ φ₁).BorelBireducible (isoSetoidOn ℕ φ₂)

/-- Explicit unfolding identity for `SentenceBorelBireducible`. -/
theorem sentenceBorelBireducible_def (φ₁ : L₁.Sentenceω) (φ₂ : L₂.Sentenceω) :
    SentenceBorelBireducible φ₁ φ₂ = (isoSetoidOn ℕ φ₁).BorelBireducible (isoSetoidOn ℕ φ₂) := rfl

/-- Propositional unfolding equivalence for `SentenceBorelBireducible`. -/
@[grind =] theorem sentenceBorelBireducible_iff {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω} :
    SentenceBorelBireducible φ₁ φ₂ ↔
      SentenceBorelReducible φ₁ φ₂ ∧ SentenceBorelReducible φ₂ φ₁ :=
  Setoid.borelBireducible_iff

/-- Reflexivity of `SentenceBorelReducible`. -/
@[refl] theorem SentenceBorelReducible.refl (φ : L₁.Sentenceω) : SentenceBorelReducible φ φ :=
  Setoid.BorelReducible.refl _

/-- Reflexivity of `SentenceBorelReducible` with implicit sentence argument. -/
theorem SentenceBorelReducible.rfl {φ : L₁.Sentenceω} : SentenceBorelReducible φ φ := .refl φ

/-- Transitivity of `SentenceBorelReducible`. -/
@[trans]
theorem SentenceBorelReducible.trans {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω} {φ₃ : L₃.Sentenceω}
    (h₁₂ : SentenceBorelReducible φ₁ φ₂) (h₂₃ : SentenceBorelReducible φ₂ φ₃) :
    SentenceBorelReducible φ₁ φ₃ :=
  Setoid.BorelReducible.trans h₁₂ h₂₃

/-- Reflexivity of `SentenceBorelBireducible`. -/
@[refl] theorem SentenceBorelBireducible.refl (φ : L₁.Sentenceω) : SentenceBorelBireducible φ φ :=
  Setoid.BorelBireducible.refl _

/-- Reflexivity of `SentenceBorelBireducible` with implicit sentence argument. -/
theorem SentenceBorelBireducible.rfl {φ : L₁.Sentenceω} : SentenceBorelBireducible φ φ := .refl φ

/-- Symmetry of `SentenceBorelBireducible`. -/
@[symm] theorem SentenceBorelBireducible.symm {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelBireducible φ₁ φ₂) : SentenceBorelBireducible φ₂ φ₁ :=
  Setoid.BorelBireducible.symm h

/-- Transitivity of `SentenceBorelBireducible`. -/
@[trans]
theorem SentenceBorelBireducible.trans {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω} {φ₃ : L₃.Sentenceω}
    (h₁₂ : SentenceBorelBireducible φ₁ φ₂) (h₂₃ : SentenceBorelBireducible φ₂ φ₃) :
    SentenceBorelBireducible φ₁ φ₃ :=
  Setoid.BorelBireducible.trans h₁₂ h₂₃

/-- Commutativity of `SentenceBorelBireducible`. -/
theorem sentenceBorelBireducible_comm {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω} :
    SentenceBorelBireducible φ₁ φ₂ ↔ SentenceBorelBireducible φ₂ φ₁ := ⟨.symm, .symm⟩

/-- Forward reduction from a sentence Borel bireducibility. -/
theorem SentenceBorelBireducible.toReducible {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelBireducible φ₁ φ₂) : SentenceBorelReducible φ₁ φ₂ :=
  (sentenceBorelBireducible_iff.mp h).1

/-- Backward reduction from a sentence Borel bireducibility. -/
theorem SentenceBorelBireducible.toReducible_symm {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelBireducible φ₁ φ₂) : SentenceBorelReducible φ₂ φ₁ :=
  (sentenceBorelBireducible_iff.mp h).2

/-- If `φ₁ ≤_B φ₂`, then `φ₂` has at least as many isomorphism classes of `ℕ`-models as `φ₁`
(after lifting cardinals to a common universe). -/
theorem SentenceBorelReducible.lift_mk_quotient_le {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelReducible φ₁ φ₂) :
    Cardinal.lift.{v₂} #(Quotient (isoSetoidOn ℕ φ₁)) ≤
      Cardinal.lift.{v₁} #(Quotient (isoSetoidOn ℕ φ₂)) :=
  Setoid.BorelReducible.lift_mk_quotient_le h

/-- Borel bireducible sentences have equally many isomorphism classes of `ℕ`-models (up to
universe lift). -/
theorem SentenceBorelBireducible.lift_mk_quotient_eq {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelBireducible φ₁ φ₂) :
    Cardinal.lift.{v₂} #(Quotient (isoSetoidOn ℕ φ₁)) =
      Cardinal.lift.{v₁} #(Quotient (isoSetoidOn ℕ φ₂)) :=
  Setoid.BorelBireducible.lift_mk_quotient_eq h

/-- A Borel reduction pulls back Borelness of the restricted isomorphism graph on `ℕ`-models. -/
theorem measurableSet_isoSetoidOn_of_borelReducible {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelReducible φ₁ φ₂)
    (h₂ : MeasurableSet {p : modelsOf (V := ℕ) φ₂ × modelsOf (V := ℕ) φ₂ |
      isoSetoidOn ℕ φ₂ p.1 p.2}) :
    MeasurableSet {p : modelsOf (V := ℕ) φ₁ × modelsOf (V := ℕ) φ₁ |
      isoSetoidOn ℕ φ₁ p.1 p.2} :=
  Setoid.BorelReducible.measurableSet_setOf h h₂

/-- Borel bireducibility preserves and reflects Borelness of restricted isomorphism on
`ℕ`-models. -/
theorem measurableSet_isoSetoidOn_iff_of_borelBireducible {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h : SentenceBorelBireducible φ₁ φ₂) :
    MeasurableSet {p : modelsOf (V := ℕ) φ₁ × modelsOf (V := ℕ) φ₁ |
        isoSetoidOn ℕ φ₁ p.1 p.2} ↔
      MeasurableSet {p : modelsOf (V := ℕ) φ₂ × modelsOf (V := ℕ) φ₂ |
        isoSetoidOn ℕ φ₂ p.1 p.2} :=
  ⟨measurableSet_isoSetoidOn_of_borelReducible h.toReducible_symm,
    measurableSet_isoSetoidOn_of_borelReducible h.toReducible⟩

/-- If every `ℕ`-model of `φ₁` is a model of `φ₂`, then the inclusion map witnesses
`SentenceBorelReducible φ₁ φ₂`. -/
theorem sentenceBorelReducible_of_modelsOf_subset {φ₁ φ₂ : L₁.Sentenceω}
    (h : modelsOf (V := ℕ) φ₁ ⊆ modelsOf (V := ℕ) φ₂) :
    SentenceBorelReducible φ₁ φ₂ := by
  refine Setoid.borelReducible_iff.mpr
    ⟨Set.inclusion h, measurable_subtype_coe.subtype_mk (h := fun c ↦ h c.2), fun _ _ ↦ ?_⟩
  rw [isoSetoidOn_apply, isoSetoidOn_apply]

/-- Semantic equivalence on `ℕ`-models yields Borel bireducibility of sentences. -/
theorem sentenceBorelBireducible_of_modelsOf_eq {φ₁ φ₂ : L₁.Sentenceω}
    (h : modelsOf (V := ℕ) φ₁ = modelsOf (V := ℕ) φ₂) :
    SentenceBorelBireducible φ₁ φ₂ :=
  sentenceBorelBireducible_iff.mpr
    ⟨sentenceBorelReducible_of_modelsOf_subset h.le,
      sentenceBorelReducible_of_modelsOf_subset h.ge⟩

end SentenceReducibility

end FirstOrder.Language

namespace FirstOrder.Language.LEquiv

universe u₁ v₁ u₂ v₂

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} [L₁.IsRelational] [L₂.IsRelational]

/-- Forward Borel reduction along a relational language equivalence `e : L₁ ≃ᴸ L₂`. -/
theorem sentenceBorelReducible_onBoundedFormulaInf (e : L₁ ≃ᴸ L₂) (φ : L₁.Sentenceω) :
    SentenceBorelReducible φ (e.toLHom.onBoundedFormulaInf φ) := by
  have hmem (c : modelsOf (V := ℕ) φ) :
      e.onConfiguration c.1 ∈ modelsOf (V := ℕ) (e.toLHom.onBoundedFormulaInf φ) :=
    (e.image_onConfiguration_modelsOf φ) ▸ ⟨c.1, c.2, rfl⟩
  refine Setoid.borelReducible_iff.mpr ⟨fun c ↦ ⟨e.onConfiguration c.1, hmem c⟩,
    (e.measurable_onConfiguration.comp measurable_subtype_coe).subtype_mk (h := hmem),
    fun c d ↦ ?_⟩
  rw [isoSetoidOn_apply, isoSetoidOn_apply]
  exact e.isoSetoid_onConfiguration_iff.symm

/-- **Language-equivalence invariance of sentence Borel reducibility.** Transport along
`e.onConfiguration` witnesses Borel bireducibility between `φ` and its translation
`e.toLHom.onBoundedFormulaInf φ`. -/
theorem sentenceBorelBireducible_onBoundedFormulaInf (e : L₁ ≃ᴸ L₂) (φ : L₁.Sentenceω) :
    SentenceBorelBireducible φ (e.toLHom.onBoundedFormulaInf φ) := by
  rw [sentenceBorelBireducible_iff]
  refine ⟨e.sentenceBorelReducible_onBoundedFormulaInf φ, ?_⟩
  have hback := e.symm.sentenceBorelReducible_onBoundedFormulaInf (e.toLHom.onBoundedFormulaInf φ)
  rwa [LEquiv.symm_toLHom, ← LHom.comp_onBoundedFormulaInf, e.left_inv,
    LHom.id_onBoundedFormulaInf] at hback

end FirstOrder.Language.LEquiv

/-! ### Section 2: Borel reducibility for arbitrary-signature first-order theories -/

namespace FirstOrder.Language.Theory

section GraphTranslationBridge

open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses isomorphismSpectrum
    card_carrierModelClasses_eq_isomorphismSpectrum)

universe u v

variable {L : Language.{u, v}}

/-- The **graph-translated `L_{ω₁ω}` sentence** of a first-order theory `T : L.Theory` over a
countable signature `[Countable L.Symbols]`, formed by taking the coded countable conjunction of
`BoundedFormula.toOmega '' T` and applying `FirstOrder.Language.graphTranslationSentence`. -/
noncomputable def graphTranslationSentence [Countable L.Symbols] (T : L.Theory) :
    L.graphLanguage.Sentenceω :=
  FirstOrder.Language.graphTranslationSentence
    (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega)

/-- Explicit unfolding identity for `Theory.graphTranslationSentence`. -/
theorem graphTranslationSentence_def [Countable L.Symbols] (T : L.Theory) :
    T.graphTranslationSentence =
      FirstOrder.Language.graphTranslationSentence
        (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega) :=
  rfl

/-- Semantic characterization of `T.graphTranslationSentence` on any nonempty carrier `M`:
each function-graph relation is functional and total, and the reconstructed `L`-structure on `M`
models `T`. -/
theorem realize_graphTranslationSentence_iff.{w} [Countable L.Symbols] (T : L.Theory)
    (M : Type w) [G : L.graphLanguage.Structure M] [hM : Nonempty M] :
    SentenceInf.Realize T.graphTranslationSentence M ↔
      (∀ {k} (f : L.Functions k) (xs : Fin k → M), ∃! y : M,
        Structure.RelMap (L := L.graphLanguage) (GraphRelation.graph f) (Fin.snoc xs y)) ∧
      @Theory.Model L M (@reconstructStructure L M G hM) T := by
  let S : L.Structure M := @reconstructStructure L M G hM
  rw [graphTranslationSentence_def, FirstOrder.Language.realize_graphTranslationSentence]
  refine and_congr_right fun huniq ↦ ?_
  have hrel := @BoundedFormulaInf.realize_relationalize_reconstructStructure_of_existsUnique L
    Empty M G hM 0 Set.univ (fun f _ xs ↦ huniq f xs)
    (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega)
    (Set.subset_univ _) Empty.elim default
  rw [SentenceInf.realize_def, FormulaInf.realize_def, hrel, ← FormulaInf.realize_def,
    ← SentenceInf.realize_def, @Theoryω.realize_conjunction_iff L (BoundedFormula.toOmega '' T) M
      S T.countable_image_toOmega, @Theoryω.model_image_toOmega_iff L M S T]

/-- Canonical bijection `CarrierModel T ℕ ≃ modelsOf (V := ℕ) T.graphTranslationSentence`. -/
noncomputable def carrierModelEquivGraphTranslation [Countable L.Symbols] (T : L.Theory) :
    CarrierModel T ℕ ≃ modelsOf (V := ℕ) T.graphTranslationSentence :=
  (T.carrierModelEquivStructureModel ℕ T.countable_image_toOmega).trans
    (structureModelEquivGraphTranslation ℕ
      (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega))

/-- Canonical bijection between `CarrierModelClasses T ℕ` and
`Quotient (isoSetoidOn ℕ T.graphTranslationSentence)`. -/
noncomputable def carrierModelClassesEquivGraphTranslation [Countable L.Symbols] (T : L.Theory) :
    CarrierModelClasses T ℕ ≃ Quotient (isoSetoidOn ℕ T.graphTranslationSentence) :=
  (T.carrierModelClassesEquivStructureModelClasses ℕ T.countable_image_toOmega).trans
    (structureModelClassesEquivGraphTranslation ℕ
      (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega))

/-- Action of `T.carrierModelClassesEquivGraphTranslation` on `CarrierModelClasses.mk S`. -/
@[simp, grind =]
theorem carrierModelClassesEquivGraphTranslation_mk [Countable L.Symbols] (T : L.Theory)
    (S : CarrierModel T ℕ) :
    T.carrierModelClassesEquivGraphTranslation (.mk S) =
      ⟦T.carrierModelEquivGraphTranslation S⟧ := rfl

/-- Countable isomorphism spectrum identity via graph translation:
`isomorphismSpectrum T ℵ₀ = #(Quotient (isoSetoidOn ℕ T.graphTranslationSentence))`. -/
theorem isomorphismSpectrum_aleph0_eq_mk_quotient_graphTranslation [Countable L.Symbols]
    (T : L.Theory) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) =
      #(Quotient (isoSetoidOn ℕ T.graphTranslationSentence)) :=
  (card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat).symm.trans
    (Cardinal.mk_congr T.carrierModelClassesEquivGraphTranslation)

end GraphTranslationBridge

section TheoryReducibility

open PaperLib.FirstOrder.Language.Theory (isomorphismSpectrum)

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {L₁ : Language.{u₁, v₁}} [Countable L₁.Symbols]
variable {L₂ : Language.{u₂, v₂}} [Countable L₂.Symbols]
variable {L₃ : Language.{u₃, v₃}} [Countable L₃.Symbols]

/-- **Friedman–Stanley Borel reducibility of first-order theories.** Over countable signatures,
`T₁ : L₁.Theory` is Borel reducible to `T₂ : L₂.Theory` when their graph-translated `L_{ω₁ω}`
sentences are Borel reducible on `ℕ`-models. -/
def BorelReducible (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  SentenceBorelReducible T₁.graphTranslationSentence T₂.graphTranslationSentence

/-- Explicit unfolding identity for `Theory.BorelReducible`. -/
theorem borelReducible_def (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    T₁.BorelReducible T₂ =
      SentenceBorelReducible T₁.graphTranslationSentence T₂.graphTranslationSentence := rfl

/-- Propositional unfolding equivalence for `Theory.BorelReducible`. -/
@[grind =] theorem borelReducible_iff {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    T₁.BorelReducible T₂ ↔
      SentenceBorelReducible T₁.graphTranslationSentence T₂.graphTranslationSentence :=
  Iff.rfl

/-- **Friedman–Stanley Borel bireducibility of first-order theories.** Two countable-signature
first-order theories are Borel bireducible when their graph-translated `L_{ω₁ω}` sentences are
Borel bireducible on `ℕ`-models. -/
def BorelBireducible (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  SentenceBorelBireducible T₁.graphTranslationSentence T₂.graphTranslationSentence

/-- Explicit unfolding identity for `Theory.BorelBireducible`. -/
theorem borelBireducible_def (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    T₁.BorelBireducible T₂ =
      SentenceBorelBireducible T₁.graphTranslationSentence T₂.graphTranslationSentence :=
  rfl

/-- Propositional unfolding equivalence for `Theory.BorelBireducible`. -/
@[grind =] theorem borelBireducible_iff {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    T₁.BorelBireducible T₂ ↔ T₁.BorelReducible T₂ ∧ T₂.BorelReducible T₁ :=
  sentenceBorelBireducible_iff

/-- Reflexivity of `Theory.BorelReducible`. -/
@[refl] protected theorem BorelReducible.refl (T : L₁.Theory) : T.BorelReducible T :=
  SentenceBorelReducible.refl _

/-- Reflexivity of `Theory.BorelReducible` with implicit theory argument. -/
protected theorem BorelReducible.rfl {T : L₁.Theory} : T.BorelReducible T := .refl T

/-- Transitivity of `Theory.BorelReducible`. -/
@[trans] protected theorem BorelReducible.trans {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    (h₁₂ : T₁.BorelReducible T₂) (h₂₃ : T₂.BorelReducible T₃) : T₁.BorelReducible T₃ :=
  SentenceBorelReducible.trans h₁₂ h₂₃

/-- Reflexivity of `Theory.BorelBireducible`. -/
@[refl] protected theorem BorelBireducible.refl (T : L₁.Theory) : T.BorelBireducible T :=
  SentenceBorelBireducible.refl _

/-- Reflexivity of `Theory.BorelBireducible` with implicit theory argument. -/
protected theorem BorelBireducible.rfl {T : L₁.Theory} : T.BorelBireducible T := .refl T

/-- Symmetry of `Theory.BorelBireducible`. -/
@[symm] protected theorem BorelBireducible.symm {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelBireducible T₂) : T₂.BorelBireducible T₁ :=
  SentenceBorelBireducible.symm h

/-- Transitivity of `Theory.BorelBireducible`. -/
@[trans]
protected theorem BorelBireducible.trans {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    (h₁₂ : T₁.BorelBireducible T₂) (h₂₃ : T₂.BorelBireducible T₃) : T₁.BorelBireducible T₃ :=
  SentenceBorelBireducible.trans h₁₂ h₂₃

/-- Commutativity of `Theory.BorelBireducible`. -/
theorem borelBireducible_comm {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    T₁.BorelBireducible T₂ ↔ T₂.BorelBireducible T₁ := ⟨.symm, .symm⟩

/-- Forward reduction from a theory Borel bireducibility. -/
theorem BorelBireducible.toReducible {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelBireducible T₂) : T₁.BorelReducible T₂ := (borelBireducible_iff.mp h).1

/-- Backward reduction from a theory Borel bireducibility. -/
theorem BorelBireducible.toReducible_symm {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelBireducible T₂) : T₂.BorelReducible T₁ := (borelBireducible_iff.mp h).2

/-- **Spectral monotonicity under Borel reducibility.** If `T₁ ≤_B T₂`, then
`I(ℵ₀, T₁) ≤ I(ℵ₀, T₂)` after lifting cardinals to a common universe. -/
theorem BorelReducible.lift_isomorphismSpectrum_aleph0_le {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelReducible T₂) :
    Cardinal.lift.{max u₂ v₂} (isomorphismSpectrum T₁ (ℵ₀ : Cardinal.{0})) ≤
      Cardinal.lift.{max u₁ v₁} (isomorphismSpectrum T₂ (ℵ₀ : Cardinal.{0})) := by
  rw [T₁.isomorphismSpectrum_aleph0_eq_mk_quotient_graphTranslation,
    T₂.isomorphismSpectrum_aleph0_eq_mk_quotient_graphTranslation]
  exact SentenceBorelReducible.lift_mk_quotient_le h

/-- **Spectral invariance under Borel bireducibility (universe-polymorphic).** Borel bireducible
theories have equal lifted countable isomorphism spectra. -/
theorem BorelBireducible.lift_isomorphismSpectrum_aleph0_eq {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelBireducible T₂) :
    Cardinal.lift.{max u₂ v₂} (isomorphismSpectrum T₁ (ℵ₀ : Cardinal.{0})) =
      Cardinal.lift.{max u₁ v₁} (isomorphismSpectrum T₂ (ℵ₀ : Cardinal.{0})) :=
  le_antisymm h.toReducible.lift_isomorphismSpectrum_aleph0_le
    h.toReducible_symm.lift_isomorphismSpectrum_aleph0_le

/-- **Same-universe spectral invariance under Borel bireducibility.** For theories over countable
languages in the same universe pair `(u₁, v₁)`, `T₁.BorelBireducible T₂` implies
`isomorphismSpectrum T₁ ℵ₀ = isomorphismSpectrum T₂ ℵ₀`. -/
theorem BorelBireducible.isomorphismSpectrum_aleph0_eq {L₂' : Language.{u₁, v₁}}
    [Countable L₂'.Symbols] {T₁ : L₁.Theory} {T₂ : L₂'.Theory} (h : T₁.BorelBireducible T₂) :
    isomorphismSpectrum T₁ (ℵ₀ : Cardinal.{0}) = isomorphismSpectrum T₂ (ℵ₀ : Cardinal.{0}) := by
  simpa only [Cardinal.lift_id] using h.lift_isomorphismSpectrum_aleph0_eq

/-- A first-order theory `T` over `[Countable L.Symbols]` **has Borel isomorphism** when restricted
isomorphism on `modelsOf (V := ℕ) T.graphTranslationSentence` is a Borel subset of the square. -/
def HasBorelIsomorphism (T : L₁.Theory) : Prop :=
  MeasurableSet {p : modelsOf (V := ℕ) T.graphTranslationSentence ×
      modelsOf (V := ℕ) T.graphTranslationSentence |
    isoSetoidOn ℕ T.graphTranslationSentence p.1 p.2}

/-- Explicit unfolding identity for `Theory.HasBorelIsomorphism`. -/
theorem hasBorelIsomorphism_def (T : L₁.Theory) :
    T.HasBorelIsomorphism =
      MeasurableSet {p : modelsOf (V := ℕ) T.graphTranslationSentence ×
          modelsOf (V := ℕ) T.graphTranslationSentence |
        isoSetoidOn ℕ T.graphTranslationSentence p.1 p.2} :=
  rfl

/-- Propositional unfolding equivalence for `Theory.HasBorelIsomorphism`. -/
@[grind =]
theorem hasBorelIsomorphism_iff {T : L₁.Theory} :
    T.HasBorelIsomorphism ↔
      MeasurableSet {p : modelsOf (V := ℕ) T.graphTranslationSentence ×
          modelsOf (V := ℕ) T.graphTranslationSentence |
        isoSetoidOn ℕ T.graphTranslationSentence p.1 p.2} :=
  Iff.rfl

/-- Borel reducibility pulls back `HasBorelIsomorphism`. -/
theorem BorelReducible.hasBorelIsomorphism {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelReducible T₂) (h₂ : T₂.HasBorelIsomorphism) : T₁.HasBorelIsomorphism :=
  measurableSet_isoSetoidOn_of_borelReducible h h₂

/-- Borel bireducibility preserves and reflects `HasBorelIsomorphism`. -/
theorem BorelBireducible.hasBorelIsomorphism_iff {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : T₁.BorelBireducible T₂) : T₁.HasBorelIsomorphism ↔ T₂.HasBorelIsomorphism :=
  ⟨h.toReducible_symm.hasBorelIsomorphism, h.toReducible.hasBorelIsomorphism⟩

end TheoryReducibility

end FirstOrder.Language.Theory

namespace FirstOrder.Language

section GraphLanguageEquiv

universe u₁ v₁ u₂ v₂

/-- Induced language homomorphism `L₁.graphLanguage →ᴸ L₂.graphLanguage` of `g : L₁ →ᴸ L₂`. -/
def LHom.graphLanguageHom {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (g : L₁ →ᴸ L₂) :
    L₁.graphLanguage →ᴸ L₂.graphLanguage where
  onFunction {_} f := PEmpty.elim f
  onRelation {_}
    | .base R => .base (g.onRelation R)
    | .graph f => .graph (g.onFunction f)

/-- Induced relational language equivalence `L₁.graphLanguage ≃ᴸ L₂.graphLanguage` of `e`. -/
def LEquiv.graphLanguageEquiv {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (e : L₁ ≃ᴸ L₂) :
    L₁.graphLanguage ≃ᴸ L₂.graphLanguage where
  toLHom := e.toLHom.graphLanguageHom
  invLHom := e.invLHom.graphLanguageHom
  left_inv := LHom.funext (funext fun _ ↦ funext fun f ↦ PEmpty.elim f)
    (funext fun n ↦ funext fun S ↦ by
      cases S with
      | base R =>
        have h := congrFun (congrFun (congrArg LHom.onRelation e.left_inv) n) R
        simpa [LHom.graphLanguageHom] using congrArg GraphRelation.base h
      | @graph k f =>
        have h := congrFun (congrFun (congrArg LHom.onFunction e.left_inv) k) f
        simpa [LHom.graphLanguageHom] using congrArg GraphRelation.graph h)
  right_inv := LHom.funext (funext fun _ ↦ funext fun f ↦ PEmpty.elim f)
    (funext fun n ↦ funext fun S ↦ by
      cases S with
      | base R =>
        have h := congrFun (congrFun (congrArg LHom.onRelation e.right_inv) n) R
        simpa [LHom.graphLanguageHom] using congrArg GraphRelation.base h
      | @graph k f =>
        have h := congrFun (congrFun (congrArg LHom.onFunction e.right_inv) k) f
        simpa [LHom.graphLanguageHom] using congrArg GraphRelation.graph h)

/-- **Language-equivalence invariance of `Theory.BorelBireducible`.** Along any language
equivalence `e : L₁ ≃ᴸ L₂` between countable signatures, `T` and `e.toLHom.onTheory T` are Borel
bireducible. -/
theorem LEquiv.borelBireducible_onTheory {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Countable L₁.Symbols] [Countable L₂.Symbols] (e : L₁ ≃ᴸ L₂) (T : L₁.Theory) :
    T.BorelBireducible (e.toLHom.onTheory T) := by
  refine (e.graphLanguageEquiv.sentenceBorelBireducible_onBoundedFormulaInf
    T.graphTranslationSentence).trans (sentenceBorelBireducible_of_modelsOf_eq ?_)
  ext c; rw [mem_modelsOf, mem_modelsOf]
  let G₂ : L₂.graphLanguage.Structure ℕ := c.toStructure
  let G₁ : L₁.graphLanguage.Structure ℕ :=
    @LHom.reduct L₁.graphLanguage L₂.graphLanguage e.graphLanguageEquiv.toLHom ℕ G₂
  have hexpG := @LHom.isExpansionOn_reduct L₁.graphLanguage L₂.graphLanguage
    e.graphLanguageEquiv.toLHom ℕ G₂
  have h₁ := @LHom.realize_sentenceInf_onBoundedFormulaInf L₁.graphLanguage L₂.graphLanguage ℕ
    e.graphLanguageEquiv.toLHom ℕ G₁ G₂ hexpG T.graphTranslationSentence
  refine h₁.trans ((@Theory.realize_graphTranslationSentence_iff L₁ _ T ℕ G₁ inferInstance).trans
    (Iff.trans ?_ (@Theory.realize_graphTranslationSentence_iff L₂ _ (e.toLHom.onTheory T) ℕ G₂
      inferInstance).symm))
  have hrelG {k} (f₁ : L₁.Functions k) (ys : Fin (k + 1) → ℕ) :
      @Structure.RelMap L₁.graphLanguage ℕ G₁ (k + 1) (GraphRelation.graph f₁) ys =
        @Structure.RelMap L₂.graphLanguage ℕ G₂ (k + 1)
          (GraphRelation.graph (e.toLHom.onFunction f₁)) ys :=
    (@LHom.map_onRelation L₁.graphLanguage L₂.graphLanguage e.graphLanguageEquiv.toLHom ℕ G₁ G₂
      hexpG (k + 1) (GraphRelation.graph f₁) ys).symm
  have huniq_iff :
      (∀ {k} (f₁ : L₁.Functions k) (xs : Fin k → ℕ), ∃! y : ℕ,
        @Structure.RelMap L₁.graphLanguage ℕ G₁ (k + 1) (GraphRelation.graph f₁) (Fin.snoc xs y)) ↔
      (∀ {k} (f₂ : L₂.Functions k) (xs : Fin k → ℕ), ∃! y : ℕ,
        @Structure.RelMap L₂.graphLanguage ℕ G₂ (k + 1) (GraphRelation.graph f₂)
          (Fin.snoc xs y)) := by
    refine ⟨fun h₁' {k} f₂ xs ↦ ?_, fun h₂' {k} f₁ xs ↦ ?_⟩
    · have hf₂ : e.toLHom.onFunction (e.invLHom.onFunction f₂) = f₂ :=
        congrFun (congrFun (congrArg LHom.onFunction e.right_inv) k) f₂
      simpa only [hrelG (e.invLHom.onFunction f₂), hf₂] using h₁' (e.invLHom.onFunction f₂) xs
    · simpa only [hrelG f₁] using h₂' (e.toLHom.onFunction f₁) xs
  rw [huniq_iff]; refine and_congr_right fun huniq₂ ↦ ?_
  have huniq₁ {k} (f₁ : L₁.Functions k) (xs : Fin k → ℕ) : ∃! y : ℕ,
      @Structure.RelMap L₁.graphLanguage ℕ G₁ (k + 1) (GraphRelation.graph f₁) (Fin.snoc xs y) :=
    huniq_iff.mpr huniq₂ f₁ xs
  let S₂ : L₂.Structure ℕ := @reconstructStructure L₂ ℕ G₂ inferInstance
  let R₁ : L₁.Structure ℕ := @LHom.reduct L₁ L₂ e.toLHom ℕ S₂
  have hexpS := @LHom.isExpansionOn_reduct L₁ L₂ e.toLHom ℕ S₂
  have hreduct : @reconstructStructure L₁ ℕ G₁ inferInstance = R₁ := by
    apply Structure.ext
    · funext k f₁ xs
      have hf := (@reconstructStructure_funMap_eq_iff L₂ ℕ G₂ inferInstance k
        (e.toLHom.onFunction f₁) (huniq₂ (e.toLHom.onFunction f₁)) xs _).mp rfl
      rw [← hrelG f₁] at hf
      exact ((@reconstructStructure_funMap_eq_iff L₁ ℕ G₁ inferInstance k f₁ (huniq₁ f₁) xs _).mpr
        hf).trans (@LHom.map_onFunction L₁ L₂ e.toLHom ℕ R₁ S₂ hexpS k f₁ xs)
    · funext n r₁ xs
      have hr₁ := (@relMap_reconstructStructure L₁ ℕ G₁ inferInstance n r₁ xs).trans
        (iff_of_eq (@LHom.map_onRelation L₁.graphLanguage L₂.graphLanguage
          e.graphLanguageEquiv.toLHom ℕ G₁ G₂ hexpG n (GraphRelation.base r₁) xs).symm)
      have hr₂ := (@relMap_reconstructStructure L₂ ℕ G₂ inferInstance n
        (e.toLHom.onRelation r₁) xs).symm.trans
        (iff_of_eq (@LHom.map_onRelation L₁ L₂ e.toLHom ℕ R₁ S₂ hexpS n r₁ xs))
      exact propext (hr₁.trans hr₂)
  rw [hreduct]
  exact (@LHom.onTheory_model L₁ L₂ ℕ R₁ S₂ e.toLHom hexpS T).symm

/-- Forward Borel reduction of a countable-signature first-order theory along `e : L₁ ≃ᴸ L₂`. -/
theorem LEquiv.borelReducible_onTheory {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Countable L₁.Symbols] [Countable L₂.Symbols] (e : L₁ ≃ᴸ L₂) (T : L₁.Theory) :
    T.BorelReducible (e.toLHom.onTheory T) :=
  (e.borelBireducible_onTheory T).toReducible

end GraphLanguageEquiv

section RelationalAgreement

universe u v

private lemma modelsOf_graphTranslationSentence_eq_baseGraphLEquiv {L : Language.{u, v}}
    [L.IsRelational] (φ : L.Sentenceω) :
    modelsOf (V := ℕ) (FirstOrder.Language.graphTranslationSentence φ) =
      modelsOf (V := ℕ) ((baseGraphLEquiv L).toLHom.onBoundedFormulaInf φ) := by
  ext c
  rw [mem_modelsOf, mem_modelsOf]
  let G : L.graphLanguage.Structure ℕ := c.toStructure
  let S : L.Structure ℕ := @LHom.reduct L L.graphLanguage (baseGraphLEquiv L).toLHom ℕ G
  have hGS : @graphExpansion L ℕ S = G := by
    apply Structure.ext
    · funext _ f; exact PEmpty.elim f
    · funext n R xs
      cases R with
      | base R => exact propext (@graphExpansion_relMap_base L ℕ S n R xs)
      | graph f => exact isEmptyElim f
  have h₁ : @SentenceInf.Realize L.graphLanguage ℕ
      ((baseGraphLEquiv L).toLHom.onBoundedFormulaInf φ) ℕ G ↔
      @SentenceInf.Realize L ℕ φ ℕ S :=
    @LHom.realize_sentenceInf_onBoundedFormulaInf L L.graphLanguage ℕ
      (baseGraphLEquiv L).toLHom ℕ S G
      (@LHom.isExpansionOn_reduct L L.graphLanguage (baseGraphLEquiv L).toLHom ℕ G) φ
  suffices h₂ : @SentenceInf.Realize L.graphLanguage ℕ
      (FirstOrder.Language.graphTranslationSentence φ) ℕ G ↔
      @SentenceInf.Realize L ℕ φ ℕ S from h₂.trans h₁.symm
  rw [← hGS]
  refine ⟨fun hgr ↦ ?_, fun hφ ↦ graphExpansion_realize_graphTranslationSentence S hφ⟩
  let _ : L.Structure ℕ := S
  let _ : L.graphLanguage.Structure ℕ := @graphExpansion L ℕ S
  rw [FirstOrder.Language.graphTranslationSentence_def] at hgr
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_relationalize] using (SentenceInf.realize_inf.mp hgr).2

/-- **Relational agreement for `graphTranslationSentence`.** When `L` is already relational,
`φ` and `FirstOrder.Language.graphTranslationSentence φ` are Borel bireducible on `ℕ`-models. -/
theorem sentenceBorelBireducible_graphTranslationSentence {L : Language.{u, v}}
    [L.IsRelational] (φ : L.Sentenceω) :
    SentenceBorelBireducible φ (FirstOrder.Language.graphTranslationSentence φ) :=
  ((baseGraphLEquiv L).sentenceBorelBireducible_onBoundedFormulaInf φ).trans
    (sentenceBorelBireducible_of_modelsOf_eq
      (modelsOf_graphTranslationSentence_eq_baseGraphLEquiv φ).symm)

/-- **Relational agreement for first-order theories.** Over a relational language with countable
symbols, `T.graphTranslationSentence` is Borel bireducible with the direct relational conjunction
`Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega`. -/
theorem Theory.sentenceBorelBireducible_graphTranslationSentence_conjunction {L : Language.{u, v}}
    [L.IsRelational] [Countable L.Symbols] (T : L.Theory) :
    SentenceBorelBireducible T.graphTranslationSentence
      (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega) :=
  (sentenceBorelBireducible_graphTranslationSentence
    (Theoryω.conjunction (BoundedFormula.toOmega '' T) T.countable_image_toOmega)).symm

end RelationalAgreement

end FirstOrder.Language

/-! ### Section 3: Friedman–Stanley Borel completeness -/

namespace FirstOrder.Language

section BorelCompleteness

/-- **Friedman–Stanley Borel completeness of an `L_{ω₁ω}` sentence.** A sentence `φ : L.Sentenceω`
over a relational language `L` is Borel complete when every `L₀.Sentenceω` over every countable
relational language `L₀ : Language.{0, 0}` is Borel reducible to `φ` on `ℕ`-models. -/
def IsBorelCompleteSentence.{u, v} {L : Language.{u, v}} [L.IsRelational] (φ : L.Sentenceω) :
    Prop :=
  ∀ (L₀ : Language.{0, 0}) [L₀.IsRelational] [Countable (Σ n, L₀.Relations n)]
    (ψ : L₀.Sentenceω), SentenceBorelReducible ψ φ

/-- Explicit unfolding identity for `IsBorelCompleteSentence`. -/
theorem isBorelCompleteSentence_def.{u, v} {L : Language.{u, v}} [L.IsRelational]
    (φ : L.Sentenceω) :
    IsBorelCompleteSentence φ =
      (∀ (L₀ : Language.{0, 0}) [L₀.IsRelational] [Countable (Σ n, L₀.Relations n)]
        (ψ : L₀.Sentenceω), SentenceBorelReducible ψ φ) := rfl

/-- Propositional unfolding equivalence for `IsBorelCompleteSentence`. -/
@[grind =] theorem isBorelCompleteSentence_iff.{u, v} {L : Language.{u, v}} [L.IsRelational]
    {φ : L.Sentenceω} :
    IsBorelCompleteSentence φ ↔
      ∀ (L₀ : Language.{0, 0}) [L₀.IsRelational] [Countable (Σ n, L₀.Relations n)]
        (ψ : L₀.Sentenceω), SentenceBorelReducible ψ φ := Iff.rfl

private def uliftLanguage.{u', v'} (L₀ : Language.{0, 0}) : Language.{u', v'} :=
  ⟨fun n ↦ ULift.{u'} (L₀.Functions n), fun n ↦ ULift.{v'} (L₀.Relations n)⟩

private def uliftLanguageEquiv.{u', v'} (L₀ : Language.{0, 0}) :
    L₀ ≃ᴸ uliftLanguage.{u', v'} L₀ where
  toLHom := ⟨fun {_} f ↦ .up f, fun {_} R ↦ .up R⟩
  invLHom := ⟨fun {_} f ↦ f.down, fun {_} R ↦ R.down⟩
  left_inv := LHom.funext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)
  right_inv := LHom.funext (funext fun _ ↦ funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)

private instance instIsRelationalUliftLanguage.{u', v'} (L₀ : Language.{0, 0}) [L₀.IsRelational] :
    (uliftLanguage.{u', v'} L₀).IsRelational := fun _ ↦ _root_.Equiv.ulift.isEmpty

private instance instCountableSigmaRelationsUliftLanguage.{u', v'} (L₀ : Language.{0, 0})
    [Countable (Σ n, L₀.Relations n)] :
    Countable (Σ n, (uliftLanguage.{u', v'} L₀).Relations n) :=
  Countable.of_equiv _ (_root_.Equiv.sigmaCongrRight fun _ ↦ _root_.Equiv.ulift.symm)

/-- **Universe-polymorphic characterization of Borel completeness.** Universe-`0` quantification
in `IsBorelCompleteSentence φ` is equivalent to quantifying over all countable relational
languages `L' : Language.{u', v'}` in arbitrary universes `u', v'`. -/
theorem isBorelCompleteSentence_iff_polymorphic.{u, v, u', v'} {L : Language.{u, v}}
    [L.IsRelational] {φ : L.Sentenceω} :
    IsBorelCompleteSentence φ ↔
      ∀ (L' : Language.{u', v'}) [L'.IsRelational] [Countable (Σ n, L'.Relations n)]
        (ψ : L'.Sentenceω), SentenceBorelReducible ψ φ := by
  refine ⟨fun h L' _ _ ψ ↦ ?_, fun hpoly L₀ _ _ ψ ↦ ?_⟩
  · exact (L'.smallPresentationEquiv.sentenceBorelBireducible_onBoundedFormulaInf
      ψ).toReducible.trans (h L'.smallPresentation
        (L'.smallPresentationEquiv.toLHom.onBoundedFormulaInf ψ))
  · let e := uliftLanguageEquiv.{u', v'} L₀
    exact (e.sentenceBorelBireducible_onBoundedFormulaInf ψ).toReducible.trans
      (hpoly (uliftLanguage.{u', v'} L₀) (e.toLHom.onBoundedFormulaInf ψ))

/-- **Upward closure of `IsBorelCompleteSentence` under Borel reducibility.** -/
theorem IsBorelCompleteSentence.of_sentenceBorelReducible.{u, v, u', v'} {L₁ : Language.{u, v}}
    {L₂ : Language.{u', v'}} [L₁.IsRelational] [L₂.IsRelational]
    {φ₁ : L₁.Sentenceω} {φ₂ : L₂.Sentenceω}
    (h₁ : IsBorelCompleteSentence φ₁) (hred : SentenceBorelReducible φ₁ φ₂) :
    IsBorelCompleteSentence φ₂ :=
  fun L₀ _ _ ψ ↦ (h₁ L₀ ψ).trans hred

/-- **Language-equivalence invariance of `IsBorelCompleteSentence`.** -/
@[simp, grind =]
theorem LEquiv.isBorelCompleteSentence_onBoundedFormulaInf_iff.{u, v, u', v'}
    {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}} [L₁.IsRelational] [L₂.IsRelational]
    (e : L₁ ≃ᴸ L₂) (φ : L₁.Sentenceω) :
    IsBorelCompleteSentence (e.toLHom.onBoundedFormulaInf φ) ↔ IsBorelCompleteSentence φ := by
  have hb := e.sentenceBorelBireducible_onBoundedFormulaInf φ
  exact ⟨fun h ↦ h.of_sentenceBorelReducible hb.toReducible_symm,
    fun h ↦ h.of_sentenceBorelReducible hb.toReducible⟩

/-- **Continuum many `ℕ`-models for Borel complete sentences.** Over a relational language with
countably many relation symbols of each arity, every Borel complete sentence `φ` has exactly `𝔠`
isomorphism classes of `ℕ`-models (by reducing `TauCeti.equivalenceRelationSentence`). -/
theorem IsBorelCompleteSentence.mk_quotient_eq_continuum.{u, v} {L : Language.{u, v}}
    [L.IsRelational] [∀ n, Countable (L.Relations n)] {φ : L.Sentenceω}
    (h : IsBorelCompleteSentence φ) : #(Quotient (isoSetoidOn ℕ φ)) = 𝔠 := by
  refine (mk_quotient_isoSetoidOn_le_continuum ℕ φ).antisymm ?_
  have hle := (h Language.graph TauCeti.equivalenceRelationSentence).lift_mk_quotient_le
  have hcont : (𝔠 : Cardinal.{0}) ≤
      #(Quotient (isoSetoidOn ℕ TauCeti.equivalenceRelationSentence)) :=
    TauCeti.hasCantorAntichainOn_modelsOf_equivalenceRelationSentence.continuum_le_mk_quotient_comap
  have hcont_lift : (𝔠 : Cardinal.{v}) ≤
      Cardinal.lift.{v} #(Quotient (isoSetoidOn ℕ TauCeti.equivalenceRelationSentence)) := by
    simpa only [Cardinal.lift_continuum] using Cardinal.lift_le.{v}.mpr hcont
  simpa only [Cardinal.lift_id'] using hcont_lift.trans hle

/-- **Borel complete sentences are never smooth.** Every Borel complete sentence reduces
`⊤ : Language.graph.Sentenceω` and hence `TauCeti.eZero` (`E₀`), so `isoSetoidOn ℕ φ` is not
smooth. -/
theorem IsBorelCompleteSentence.not_isSmooth.{u, v} {L : Language.{u, v}} [L.IsRelational]
    {φ : L.Sentenceω} (h : IsBorelCompleteSentence φ) : ¬ (isoSetoidOn ℕ φ).IsSmooth := by
  have hmem (c : RelationalConfiguration Language.graph ℕ) :
      c ∈ modelsOf (V := ℕ) (⊤ : Language.graph.Sentenceω) := by simp
  have hgraph : (isoSetoid Language.graph ℕ).BorelReducible
      (isoSetoidOn ℕ (⊤ : Language.graph.Sentenceω)) := by
    refine Setoid.borelReducible_iff.mpr ⟨fun c ↦ ⟨c, hmem c⟩,
      measurable_id.subtype_mk (h := hmem), fun _ _ ↦ ?_⟩
    rw [isoSetoidOn_apply]
  exact TauCeti.not_isSmooth_of_borelReducible_eZero
    ((PaperLib.RelationalConfiguration.borelReducible_eZero_isoSetoid_graph_nat.trans hgraph).trans
      (h Language.graph (⊤ : Language.graph.Sentenceω)))

end BorelCompleteness

section TheoryBorelCompleteness

universe u v u' v'

namespace Theory

/-- **Friedman–Stanley Borel completeness of a first-order theory.** A first-order theory `T` over
a countable signature `[Countable L.Symbols]` is Borel complete when `T.graphTranslationSentence`
is a Borel complete `L_{ω₁ω}` sentence. -/
def IsBorelComplete {L : Language.{u, v}} [Countable L.Symbols] (T : L.Theory) : Prop :=
  IsBorelCompleteSentence T.graphTranslationSentence

/-- Explicit unfolding identity for `Theory.IsBorelComplete`. -/
theorem isBorelComplete_def {L : Language.{u, v}} [Countable L.Symbols] (T : L.Theory) :
    T.IsBorelComplete = IsBorelCompleteSentence T.graphTranslationSentence := rfl

/-- Propositional unfolding equivalence for `Theory.IsBorelComplete`. -/
@[grind =] theorem isBorelComplete_iff {L : Language.{u, v}} [Countable L.Symbols] {T : L.Theory} :
    T.IsBorelComplete ↔ IsBorelCompleteSentence T.graphTranslationSentence := Iff.rfl

/-- **Upward closure of `Theory.IsBorelComplete` under `Theory.BorelReducible`.** -/
theorem IsBorelComplete.of_borelReducible {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    [Countable L₁.Symbols] [Countable L₂.Symbols] {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h₁ : T₁.IsBorelComplete) (hred : T₁.BorelReducible T₂) : T₂.IsBorelComplete :=
  IsBorelCompleteSentence.of_sentenceBorelReducible h₁ hred

end Theory

/-- **Language-equivalence invariance of `Theory.IsBorelComplete`.** Along any language
equivalence `e : L₁ ≃ᴸ L₂` between countable signatures, `(e.toLHom.onTheory T).IsBorelComplete`
holds if and only if `T.IsBorelComplete` holds. -/
@[simp, grind =]
theorem LEquiv.isBorelComplete_onTheory_iff
    {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    [Countable L₁.Symbols] [Countable L₂.Symbols] (e : L₁ ≃ᴸ L₂) (T : L₁.Theory) :
    (e.toLHom.onTheory T).IsBorelComplete ↔ T.IsBorelComplete := by
  have hb := e.borelBireducible_onTheory T
  exact ⟨fun h ↦ h.of_borelReducible hb.toReducible_symm,
    fun h ↦ h.of_borelReducible hb.toReducible⟩

namespace Theory

open PaperLib.FirstOrder.Language.Theory
  (isomorphismSpectrum isomorphismSpectrum_anti isomorphismSpectrum_empty_language_of_ne_zero)

/-- **Continuum many countable models for Borel complete first-order theories.** Every Borel
complete theory `T` over `[Countable L.Symbols]` satisfies `isomorphismSpectrum T ℵ₀ = 𝔠`. -/
theorem IsBorelComplete.isomorphismSpectrum_aleph0_eq_continuum {L : Language.{u, v}}
    [Countable L.Symbols] {T : L.Theory} (h : T.IsBorelComplete) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 := by
  rw [T.isomorphismSpectrum_aleph0_eq_mk_quotient_graphTranslation]
  exact IsBorelCompleteSentence.mk_quotient_eq_continuum h

/-- Every Borel complete first-order theory has non-smooth isomorphism on `ℕ`-models. -/
theorem IsBorelComplete.not_isSmooth {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} (h : T.IsBorelComplete) :
    ¬ (isoSetoidOn ℕ T.graphTranslationSentence).IsSmooth :=
  IsBorelCompleteSentence.not_isSmooth h

end Theory

end TheoryBorelCompleteness

end FirstOrder.Language

/-! ### Section 4: Concrete positive and negative witnesses -/

namespace FirstOrder.Language

/-- **Negative witness for sentence Borel completeness.** Over `Language.empty`, the true sentence
`⊤ : Language.empty.Sentenceω` is not Borel complete (its `ℕ`-models form a single isomorphism
class, whereas a Borel complete sentence has `𝔠` isomorphism classes). -/
theorem not_isBorelCompleteSentence_empty_top :
    ¬ IsBorelCompleteSentence (⊤ : Language.empty.Sentenceω) := by
  intro h; have heq := h.mk_quotient_eq_continuum
  rw [TauCeti.mk_quotient_isoSetoidOn_empty_top] at heq
  exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).ne heq

/-- **Positive witness for sentence Borel reducibility.** The constant Borel map sending every
pure set on `ℕ` to the discrete equivalence relation `⊥` on `ℕ` witnesses
`SentenceBorelReducible (⊤ : Language.empty.Sentenceω) TauCeti.equivalenceRelationSentence`. -/
theorem sentenceBorelReducible_empty_top_equivalenceRelationSentence :
    SentenceBorelReducible (⊤ : Language.empty.Sentenceω)
      TauCeti.equivalenceRelationSentence := by
  let c₀ : modelsOf (V := ℕ) TauCeti.equivalenceRelationSentence :=
    ⟨(SimpleGraph.fromRel (⊥ : Setoid ℕ)).toRelationalConfiguration,
      TauCeti.mem_modelsOf_equivalenceRelationSentence_iff.mpr ⟨⊥, rfl⟩⟩
  refine Setoid.borelReducible_iff.mpr ⟨fun _ ↦ c₀, measurable_const, fun x y ↦ ?_⟩
  refine ⟨fun _ ↦ (isoSetoidOn ℕ TauCeti.equivalenceRelationSentence).refl c₀, fun _ ↦ ?_⟩
  exact isoSetoidOn_apply.mpr (isoSetoid_apply.mpr
    ((@Language.empty.nonempty_equiv_iff ℕ ℕ x.1.toStructure y.1.toStructure).mpr rfl))

/-- **Strictness witness for sentence Borel reducibility.** The equivalence-relation sentence
`TauCeti.equivalenceRelationSentence` is not Borel reducible to `⊤ : Language.empty.Sentenceω`. -/
theorem not_sentenceBorelReducible_equivalenceRelationSentence_empty_top :
    ¬ SentenceBorelReducible TauCeti.equivalenceRelationSentence
        (⊤ : Language.empty.Sentenceω) := by
  intro h; have hle := h.lift_mk_quotient_le
  simp only [Cardinal.lift_id, TauCeti.mk_quotient_isoSetoidOn_empty_top] at hle
  have hcont : (𝔠 : Cardinal.{0}) ≤
      #(Quotient (isoSetoidOn ℕ TauCeti.equivalenceRelationSentence)) :=
    TauCeti.hasCantorAntichainOn_modelsOf_equivalenceRelationSentence.continuum_le_mk_quotient_comap
  exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).not_ge (hcont.trans hle)

end FirstOrder.Language

namespace FirstOrder.Language.Theory

open PaperLib.FirstOrder.Language.Theory
  (isomorphismSpectrum isomorphismSpectrum_anti isomorphismSpectrum_empty_language_of_ne_zero)

/-- No first-order theory over `Language.empty` is Borel complete, since `Language.empty` admits at
most `1` countable model up to isomorphism whereas every Borel complete theory has `𝔠`. -/
theorem not_isBorelComplete_of_language_empty (T : Language.empty.Theory) :
    ¬ T.IsBorelComplete := by
  intro h
  have hspec : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 :=
    h.isomorphismSpectrum_aleph0_eq_continuum
  have hle : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≤
      isomorphismSpectrum (∅ : Language.empty.Theory) (ℵ₀ : Cardinal.{0}) :=
    isomorphismSpectrum_anti (Set.empty_subset _) _
  rw [hspec, isomorphismSpectrum_empty_language_of_ne_zero Cardinal.aleph0_ne_zero] at hle
  exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).not_ge hle

/-- **Negative witness for first-order theory Borel completeness.** Over `Language.empty`, the
complete theory of the countably infinite pure set `ℕ` (equipped with `Language.emptyStructure`) is
not Borel complete. -/
theorem not_isBorelComplete_empty_completeTheory_nat :
    ¬ (@Language.completeTheory Language.empty ℕ Language.emptyStructure).IsBorelComplete :=
  not_isBorelComplete_of_language_empty _

private lemma sentenceBorelBireducible_empty_theory_graphTranslationSentence :
    SentenceBorelBireducible (∅ : Language.empty.Theory).graphTranslationSentence
      (⊤ : Language.empty.Sentenceω) := by
  refine (sentenceBorelBireducible_graphTranslationSentence_conjunction _).trans
    (sentenceBorelBireducible_of_modelsOf_eq ?_)
  ext c; simp [mem_modelsOf, Theoryω.realize_conjunction_iff]

/-- **Positive witness for `HasBorelIsomorphism`.** Over `Language.empty`, the empty theory has
Borel isomorphism on `ℕ`-models. -/
theorem hasBorelIsomorphism_empty_language_empty :
    (∅ : Language.empty.Theory).HasBorelIsomorphism :=
  (measurableSet_isoSetoidOn_iff_of_borelBireducible
    sentenceBorelBireducible_empty_theory_graphTranslationSentence).mpr
    measurableSet_setOf_isoSetoidOn_empty_top

private lemma modelsOf_equivalenceRelationSentence_subset_simpleGraph :
    modelsOf (V := ℕ) TauCeti.equivalenceRelationSentence ⊆
      modelsOf (V := ℕ)
        (Theoryω.conjunction (BoundedFormula.toOmega '' Theory.simpleGraph)
          Theory.simpleGraph.countable_image_toOmega) := by
  intro c hc; rw [mem_modelsOf] at hc ⊢
  obtain ⟨r, hr⟩ := (@TauCeti.realize_equivalenceRelationSentence_iff ℕ c.toStructure).mp hc
  rw [@Theoryω.realize_conjunction_iff Language.graph _ ℕ c.toStructure
    Theory.simpleGraph.countable_image_toOmega,
    @Theoryω.model_image_toOmega_iff Language.graph ℕ c.toStructure Theory.simpleGraph, hr]
  exact FirstOrder.Language.simpleGraph_model (SimpleGraph.fromRel r)

/-- **Positive witness for first-order theory Borel reducibility.** The empty theory over
`Language.empty` is Borel reducible to `Theory.simpleGraph` over `Language.graph`. -/
theorem borelReducible_empty_theory_simpleGraph :
    (∅ : Language.empty.Theory).BorelReducible Theory.simpleGraph := by
  rw [borelReducible_iff]
  exact sentenceBorelBireducible_empty_theory_graphTranslationSentence.toReducible.trans
    ((sentenceBorelReducible_empty_top_equivalenceRelationSentence.trans
      (sentenceBorelReducible_of_modelsOf_subset
        modelsOf_equivalenceRelationSentence_subset_simpleGraph)).trans
      (sentenceBorelBireducible_graphTranslationSentence_conjunction
        Theory.simpleGraph).toReducible_symm)

/-- **Strictness witness for first-order theory Borel reducibility.** `Theory.simpleGraph` is not
Borel reducible to the empty theory over `Language.empty`. -/
theorem not_borelReducible_simpleGraph_empty_theory :
    ¬ Theory.simpleGraph.BorelReducible (∅ : Language.empty.Theory) := by
  intro h; rw [borelReducible_iff] at h
  have hrev : SentenceBorelReducible TauCeti.equivalenceRelationSentence
      (⊤ : Language.empty.Sentenceω) :=
    ((sentenceBorelReducible_of_modelsOf_subset
      modelsOf_equivalenceRelationSentence_subset_simpleGraph).trans
      (sentenceBorelBireducible_graphTranslationSentence_conjunction
        Theory.simpleGraph).toReducible_symm).trans
      (h.trans sentenceBorelBireducible_empty_theory_graphTranslationSentence.toReducible)
  exact not_sentenceBorelReducible_equivalenceRelationSentence_empty_top hrev

end FirstOrder.Language.Theory
