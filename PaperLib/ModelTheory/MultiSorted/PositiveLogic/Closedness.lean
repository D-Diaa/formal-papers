module

public import PaperLib.ModelTheory.MultiSorted.PositiveLogic.HomDirectLimit
public import PaperLib.ModelTheory.MultiSorted.PositiveLogic.Syntax

import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation

/-!
# Positively Closed Continuations, Primitive Positive Denials, and Irreducibility

This module formalizes: negative and universal
multi-sorted theories, preservation and positive closedness under homomorphism directed colimits,
existence of positively closed continuations with smallness bounds, existence of prenex primitive
positive denials, and the equivalence of positive irreducibility, the joint continuation property
(JCP), and minimal negative theory realization, together with nontrivial multi-sorted witnesses.

## Main declarations

- `PaperLib.FirstOrder.MSLanguage.MSTheory.IsNegativeFragment`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.IsNegativeTheory`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.IsUniversalFragment`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.IsUniversalTheory`,
  `PaperLib.FirstOrder.MSLanguage.positiveCounterpartNeg`: negative and universal theory fragments
  and the negative-sentence positive counterpart `T_+`.
- `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.models_of_isUniversalFragment`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.models_of_isUniversalTheory`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.models_of_isNegativeFragment`: preservation of
  universal and negative theories along homomorphism directed colimits.
- `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.isPositiveEmbedding_of_forall_comp`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.isPositivelyClosedMod`,
  `PaperLib.FirstOrder.MSLanguage.exists_hom_isPositivelyClosedMod`,
  `PaperLib.FirstOrder.MSLanguage.exists_hom_isPositivelyClosedMod_small`: colimits of positively
  closed models and existence of positively closed continuations with smallness bounds.
- `PaperLib.FirstOrder.MSLanguage.exists_exs_isQFPrimitivePositive_denial`,
  `PaperLib.FirstOrder.MSLanguage.exists_isPrimitivePositive_denial`,
  `PaperLib.FirstOrder.MSLanguage.IsPositivelyClosedMod.not_realize_and_denial`: existence of
  prenex primitive positive denials in positively closed models (unconditional over empty sort
  carriers).
- `PaperLib.FirstOrder.MSLanguage.MSTheory.IsPositivelyIrreducible`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.HasJointContinuation`,
  `PaperLib.FirstOrder.MSLanguage.MSTheory.isPositivelyIrreducible_tfae`: equivalence of
  irreducibility, JCP, and `Th_-(M) = T_+` for satisfiable negative theories.

## References

- I. Ben-Yaacov, *Positive Model Theory and Compact Abstract Theories*, Journal of Mathematical
  Logic 3 (2003), no. 1, 85–118, doi:10.1142/S0219061303000212.
- I. Ben-Yaacov and B. Poizat, *Fondements de la logique positive*, Journal of Symbolic Logic 72
  (2007), no. 4, 1141–1162, doi:10.2178/jsl/1203350777.
-/

public section

section NegativeAndUniversalFragments

universe u v w z₀ w₁ w₂

namespace PaperLib.FirstOrder.MSLanguage

open Set _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- A multi-sorted theory `T : L.MSTheory` lies in the *negative fragment* (`IsNegativeFragment`)
when every sentence in `T` is negative (`σ = ∼ψ` with `ψ.IsPositiveExistential`). -/
def MSTheory.IsNegativeFragment (T : L.MSTheory) : Prop :=
  ∀ σ ∈ T, MSBoundedFormula.IsNegative σ

/-- Definitional unfolding of `MSTheory.IsNegativeFragment`. -/
lemma MSTheory.isNegativeFragment_def (T : L.MSTheory) :
    MSTheory.IsNegativeFragment T = ∀ σ ∈ T, MSBoundedFormula.IsNegative σ :=
  propext Iff.rfl

/-- Characterization of `MSTheory.IsNegativeFragment`. -/
@[grind =] lemma MSTheory.isNegativeFragment_iff {T : L.MSTheory} :
    MSTheory.IsNegativeFragment T ↔ ∀ σ ∈ T, MSBoundedFormula.IsNegative σ := Iff.rfl

/-- Alias for `MSTheory.IsNegativeFragment`: `T` consists of negative sentences. -/
abbrev MSTheory.IsNegativeTheory (T : L.MSTheory) : Prop := MSTheory.IsNegativeFragment T

/-- A multi-sorted theory `T : L.MSTheory` lies in the *negated-existential universal fragment*
(`IsUniversalFragment`) when every sentence in `T` has the form `∼ψ` for an existential sentence
`ψ`. -/
def MSTheory.IsUniversalFragment (T : L.MSTheory) : Prop :=
  ∀ σ ∈ T, ∃ ψ : L.MSSentence, ψ.IsExistential ∧ σ = ∼ψ

/-- Definitional unfolding of `MSTheory.IsUniversalFragment`. -/
lemma MSTheory.isUniversalFragment_def (T : L.MSTheory) :
    MSTheory.IsUniversalFragment T = ∀ σ ∈ T, ∃ ψ : L.MSSentence, ψ.IsExistential ∧ σ = ∼ψ :=
  propext Iff.rfl

/-- Characterization of `MSTheory.IsUniversalFragment`. -/
@[grind =] lemma MSTheory.isUniversalFragment_iff {T : L.MSTheory} :
    MSTheory.IsUniversalFragment T ↔ ∀ σ ∈ T, ∃ ψ : L.MSSentence, ψ.IsExistential ∧ σ = ∼ψ :=
  Iff.rfl

/-- A multi-sorted theory `T : L.MSTheory` is *universal* (`IsUniversalTheory`) when every sentence
in `T` satisfies `MSBoundedFormula.IsUniversal`. -/
def MSTheory.IsUniversalTheory (T : L.MSTheory) : Prop := ∀ σ ∈ T, σ.IsUniversal

/-- Definitional unfolding of `MSTheory.IsUniversalTheory`. -/
lemma MSTheory.isUniversalTheory_def (T : L.MSTheory) :
    MSTheory.IsUniversalTheory T = ∀ σ ∈ T, σ.IsUniversal := propext Iff.rfl

/-- Characterization of `MSTheory.IsUniversalTheory`. -/
@[grind =] lemma MSTheory.isUniversalTheory_iff {T : L.MSTheory} :
    MSTheory.IsUniversalTheory T ↔ ∀ σ ∈ T, σ.IsUniversal := Iff.rfl

/-- Every negative theory lies in `MSTheory.IsUniversalFragment` because every positive existential
sentence is existential. -/
theorem MSTheory.IsNegativeFragment.isUniversalFragment {T : L.MSTheory}
    (hT : MSTheory.IsNegativeFragment T) : MSTheory.IsUniversalFragment T :=
  fun σ hσ ↦
    let ⟨ψ, hψ, hEq⟩ := MSBoundedFormula.isNegative_iff.mp (hT σ hσ)
    ⟨ψ, hψ.isExistential, hEq⟩

/-- The empty theory lies in `MSTheory.IsNegativeFragment`. -/
@[simp] lemma MSTheory.isNegativeFragment_empty :
    MSTheory.IsNegativeFragment (∅ : L.MSTheory) := fun _ h ↦ False.elim h

/-- The negative theory `negativeTheory L M` of any structure `M` lies in `IsNegativeFragment`. -/
lemma isNegativeFragment_negativeTheory (M : S → Type w₁) [L.MSStructure M] :
    MSTheory.IsNegativeFragment (negativeTheory L M) :=
  fun _ h ↦ (mem_negativeTheory_iff.mp h).1

/-- The negative-sentence *positive counterpart* `T_+` of a multi-sorted theory `T : L.MSTheory`:
the set of all negative `L`-sentences semantically entailed by `T`
(`\label{def:pos-embedding-and-pc}(4)`). -/
def positiveCounterpartNeg (T : L.MSTheory) : L.MSTheory :=
  { σ : L.MSSentence | MSBoundedFormula.IsNegative σ ∧ (T ⊨ᵇ σ) }

/-- Definitional unfolding of `positiveCounterpartNeg`. -/
lemma positiveCounterpartNeg_def (T : L.MSTheory) :
    positiveCounterpartNeg T =
      { σ : L.MSSentence | MSBoundedFormula.IsNegative σ ∧ (T ⊨ᵇ σ) } :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `positiveCounterpartNeg`. -/
@[simp, grind =] lemma mem_positiveCounterpartNeg_iff {T : L.MSTheory} {σ : L.MSSentence} :
    σ ∈ positiveCounterpartNeg T ↔ MSBoundedFormula.IsNegative σ ∧ (T ⊨ᵇ σ) := Iff.rfl

/-- `positiveCounterpartNeg T` always lies in `MSTheory.IsNegativeFragment`. -/
lemma isNegativeFragment_positiveCounterpartNeg (T : L.MSTheory) :
    MSTheory.IsNegativeFragment (positiveCounterpartNeg T) :=
  fun _ h ↦ (mem_positiveCounterpartNeg_iff.mp h).1

/-- Every model of `T` in any universe satisfies `positiveCounterpartNeg T`, so
`positiveCounterpartNeg T ⊆ negativeTheory L M`. -/
theorem positiveCounterpartNeg_subset_negativeTheory {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hM : M ⊨ T) :
    positiveCounterpartNeg T ⊆ negativeTheory L M :=
  fun _ ⟨hneg, hmod⟩ ↦ mem_negativeTheory_iff.mpr
    ⟨hneg, MSTheory.ModelsBoundedFormula.realize hmod M hM (fun _ ↦ Empty.elim) BVar.elimNil⟩

/-- If `T` lies in `IsNegativeFragment`, then `T ⊆ positiveCounterpartNeg T`. -/
lemma subset_positiveCounterpartNeg_of_isNegativeFragment {T : L.MSTheory}
    (hT : MSTheory.IsNegativeFragment T) : T ⊆ positiveCounterpartNeg T :=
  fun σ hσ ↦ mem_positiveCounterpartNeg_iff.mpr ⟨hT σ hσ, fun M₀ _ hM₀ v xs ↦ by
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun a ↦ a.elim
    rw [hv, BVar.eq_elimNil xs]; exact hM₀ σ hσ⟩

/-- **Preservation of `IsUniversalFragment` Theories along Homomorphism Directed Colimits**: if `T`
consists of negated existential sentences and every stage `G i` models `T`, then
`MSHomDirectLimit G f hf ⊨ T`. -/
theorem MSHomDirectLimit.models_of_isUniversalFragment {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {T : L.MSTheory} (hT : MSTheory.IsUniversalFragment T) (hG : ∀ i, G i ⊨ T) :
    MSHomDirectLimit G f hf ⊨ T := by
  intro σ hσ; obtain ⟨ψ, hψ, rfl⟩ := hT σ hσ
  exact MSHomDirectLimit.realize_sentence_of_not_isExistential hf hψ fun i ↦ hG i (∼ψ) hσ

/-- **Preservation of Universal Theories along Homomorphism Directed Colimits**: if `T` consists of
universal sentences and every stage `G i` models `T`, then `MSHomDirectLimit G f hf ⊨ T`. -/
theorem MSHomDirectLimit.models_of_isUniversalTheory {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {T : L.MSTheory} (hT : MSTheory.IsUniversalTheory T) (hG : ∀ i, G i ⊨ T) :
    MSHomDirectLimit G f hf ⊨ T :=
  fun σ hσ ↦ MSHomDirectLimit.realize_sentence_of_isUniversal hf (hT σ hσ) fun i ↦ hG i σ hσ

/-- **Preservation of Negative Theories along Homomorphism Directed Colimits**: if `T` consists of
negative sentences and every stage `G i` models `T`, then `MSHomDirectLimit G f hf ⊨ T`. -/
theorem MSHomDirectLimit.models_of_isNegativeFragment {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {T : L.MSTheory} (hT : MSTheory.IsNegativeFragment T) (hG : ∀ i, G i ⊨ T) :
    MSHomDirectLimit G f hf ⊨ T :=
  MSHomDirectLimit.models_of_isUniversalFragment hf hT.isUniversalFragment hG

/-- **Positive Embedding Descent from Colimit Stages**: an `L`-homomorphism
`h : MSHomDirectLimit G f hf →[L] A` is a positive embedding whenever its composition with every
canonical stage coprojection `MSHomDirectLimit.of hf i` is a positive embedding. -/
theorem MSHomDirectLimit.isPositiveEmbedding_of_forall_comp {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {A : S → Type w₂} [L.MSStructure A] {h : MSHomDirectLimit G f hf →[L] A}
    (hh : ∀ i : ι, IsPositiveEmbedding (h.comp (MSHomDirectLimit.of hf i))) :
    IsPositiveEmbedding h := by
  rw [isPositiveEmbedding_iff]
  intro Δ φ hφ v hA
  obtain ⟨i, v₀, hv₀⟩ := MSHomDirectLimit.exists_common_stage_bvar hf v
  have hA' : φ.Realize (M := A) (fun s u ↦ (h.comp (MSHomDirectLimit.of hf i)) s (v₀ s u)) :=
    Eq.mp (congrArg φ.Realize (funext fun s ↦ funext fun u ↦ congrArg (h s) (hv₀ s u).symm)) hA
  have hlim := (MSHomDirectLimit.of hf i).realize_of_isPositiveExistential hφ v₀ BVar.elimNil
    ((isPositiveEmbedding_iff.mp (hh i)) φ hφ v₀ hA')
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ MSHomDirectLimit.of hf i s (BVar.elimNil u))] at hlim
  rw [MSFormula.realize_iff]
  exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) (funext fun s ↦ funext (hv₀ s)) rfl) hlim

/-- **Directed Colimits of Positively Closed Models (Ben-Yaacov Proposition 1.15)** for
`IsUniversalTheory`: if `T` is universal and every stage `G i` is positively closed for `T`, then
every transition map `f i j hij` and stage coprojection `of hf i` is a positive embedding, and
`MSHomDirectLimit G f hf` is positively closed for `T`. -/
theorem MSHomDirectLimit.isPositivelyClosedMod_of_isUniversalTheory {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {T : L.MSTheory} (hT : MSTheory.IsUniversalTheory T)
    (hPC : ∀ i : ι, IsPositivelyClosedMod T (G i)) :
    (∀ (i j : ι) (hij : i ≤ j), IsPositiveEmbedding (f i j hij)) ∧
    (∀ i : ι, IsPositiveEmbedding (MSHomDirectLimit.of hf i)) ∧
    IsPositivelyClosedMod T (MSHomDirectLimit G f hf) := by
  have hlimT := MSHomDirectLimit.models_of_isUniversalTheory hf hT fun i ↦ (hPC i).models
  exact ⟨fun i j hij ↦ (hPC i).isPositiveEmbedding_any (hPC j).models (f i j hij),
    fun i ↦ (hPC i).isPositiveEmbedding_any hlimT (MSHomDirectLimit.of hf i),
    isPositivelyClosedMod_iff.mpr ⟨hlimT, fun _ _ hNT g ↦
      MSHomDirectLimit.isPositiveEmbedding_of_forall_comp hf
        fun i ↦ (hPC i).isPositiveEmbedding_any hNT (g.comp (MSHomDirectLimit.of hf i))⟩⟩

/-- **Directed Colimits of Positively Closed Models (Ben-Yaacov Proposition 1.15)** for
`IsUniversalFragment`: if `T` consists of negated existential sentences and every stage `G i` is
positively closed for `T`, then every transition map and stage coprojection is a positive embedding,
and `MSHomDirectLimit G f hf` is positively closed for `T`. -/
theorem MSHomDirectLimit.isPositivelyClosedMod {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {T : L.MSTheory} (hT : MSTheory.IsUniversalFragment T)
    (hPC : ∀ i : ι, IsPositivelyClosedMod T (G i)) :
    (∀ (i j : ι) (hij : i ≤ j), IsPositiveEmbedding (f i j hij)) ∧
    (∀ i : ι, IsPositiveEmbedding (MSHomDirectLimit.of hf i)) ∧
    IsPositivelyClosedMod T (MSHomDirectLimit G f hf) := by
  have hlimT := MSHomDirectLimit.models_of_isUniversalFragment hf hT fun i ↦ (hPC i).models
  exact ⟨fun i j hij ↦ (hPC i).isPositiveEmbedding_any (hPC j).models (f i j hij),
    fun i ↦ (hPC i).isPositiveEmbedding_any hlimT (MSHomDirectLimit.of hf i),
    isPositivelyClosedMod_iff.mpr ⟨hlimT, fun _ _ hNT g ↦
      MSHomDirectLimit.isPositiveEmbedding_of_forall_comp hf
        fun i ↦ (hPC i).isPositiveEmbedding_any hNT (g.comp (MSHomDirectLimit.of hf i))⟩⟩

/-- Specialization of `MSHomDirectLimit.isPositivelyClosedMod` to `MSTheory.IsNegativeFragment`. -/
theorem MSHomDirectLimit.isPositivelyClosedMod_of_isNegativeFragment {ι : Type z₀} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)
    {T : L.MSTheory} (hT : MSTheory.IsNegativeFragment T)
    (hPC : ∀ i : ι, IsPositivelyClosedMod T (G i)) :
    (∀ (i j : ι) (hij : i ≤ j), IsPositiveEmbedding (f i j hij)) ∧
    (∀ i : ι, IsPositiveEmbedding (MSHomDirectLimit.of hf i)) ∧
    IsPositivelyClosedMod T (MSHomDirectLimit G f hf) :=
  MSHomDirectLimit.isPositivelyClosedMod hf hT.isUniversalFragment hPC

end PaperLib.FirstOrder.MSLanguage

end NegativeAndUniversalFragments

section ClosednessDenialsAndJCP

universe u v w w₁ w₂

namespace PaperLib.FirstOrder.MSLanguage

open Order Set _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-! ### Unary-Predicate Diagram Compactness Apparatus -/

private lemma isQFPrimitivePositive_bvarEqKernel {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) :
    MSBoundedFormula.IsQFPrimitivePositive (MSBoundedFormula.bvarEqKernel (L := L) k) := by
  classical
  rw [MSBoundedFormula.bvarEqKernel_def]
  refine MSBoundedFormula.IsQFPrimitivePositive.listInf fun φ hφ ↦ ?_
  rw [List.mem_filterMap] at hφ; rcases hφ with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, hopt⟩; dsimp only at hopt
  split_ifs at hopt with hr _; cases hr; cases Option.some.inj hopt; exact .equal _ _

private def unaryPredsOn (α : S → Type w₁) : MSLanguage.{0, max w w₁, w} S where
  Functions _ _ _ := PEmpty
  Relations n σ := { p : Σ s : S, α s // ∃ hn : n = 1, σ (hn ▸ 0) = p.1 }

private abbrev withUnaryPreds (L : MSLanguage.{u, v, w} S) (α : S → Type w₁) :
    MSLanguage.{u, max v w w₁, w} S := L.sum (unaryPredsOn α)

private def unaryPredSym {α : S → Type w₁} {s : S} (a : α s) :
    (unaryPredsOn α).Relations 1 (fun _ ↦ s) := ⟨⟨s, a⟩, rfl, rfl⟩

private def unaryPredAtom {α : S → Type w₁} {β : S → Type*} {Γ : List S} {s : S} (a : α s)
    (t : (withUnaryPreds L α).MSTerm (fun r ↦ β r ⊕ BVar Γ r) s) :
    (withUnaryPreds L α).MSBoundedFormula β Γ :=
  .rel (n := 1) (σ := fun _ ↦ s) (Sum.inr (unaryPredSym a)) (fun _ ↦ t)

private def unaryPredExSentence {α : S → Type w₁} {Θ : List S}
    (ys : ∀ r, BVar Θ r → α r) (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ [])) :
    (withUnaryPreds L α).MSSentence :=
  ((LHom.sumInl.onBoundedFormula θ) ⊓
    MSBoundedFormula.listInf ((BVar.sigmaList Θ).map fun p ↦
      unaryPredAtom (L := L) (ys p.1 p.2) (.var (Sum.inr (BVar.inlAppend p.2))))).exs Θ

private def unaryPredUniqAx {α : S → Type w₁} : Set (withUnaryPreds L α).MSSentence :=
  { σ | ∃ (s : S) (a : α s),
      σ = ((unaryPredAtom (L := L) (β := fun _ ↦ Empty) (Γ := [s, s]) a (.var (Sum.inr .zero)) ⟹
        (unaryPredAtom (L := L) a (.var (Sum.inr (.succ .zero))) ⟹
          .equal (.var (Sum.inr .zero)) (.var (Sum.inr (.succ .zero))))).all s).all s }

@[instance_reducible] private def unaryPredsStructure {α : S → Type w₁} {N : S → Type w₂}
    (P : ∀ s, α s → Set (N s)) : (unaryPredsOn α).MSStructure N where
  funMap fn _ := fn.elim
  relMap {_ _} r :=
    { xs | cast (congrArg N r.2.choose_spec) (xs (r.2.choose ▸ 0)) ∈ P r.1.1 r.1.2 }

@[instance_reducible] private def withUnaryPredsStructure {α : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure N] (P : ∀ s, α s → Set (N s)) : (withUnaryPreds L α).MSStructure N :=
  @instMSStructureSum S L (unaryPredsOn α) N _ (unaryPredsStructure P)

private lemma realize_unaryPredAtom_iff {α : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure N] (P : ∀ s, α s → Set (N s)) {β : S → Type*} {Γ : List S} {s : S}
    (a : α s) (t : (withUnaryPreds L α).MSTerm (fun r ↦ β r ⊕ BVar Γ r) s)
    (v : ∀ r, β r → N r) (xs : ∀ ⦃r⦄, BVar Γ r → N r) :
    @MSBoundedFormula.Realize S (withUnaryPreds L α) N (withUnaryPredsStructure P) β Γ
        (unaryPredAtom (L := L) a t) v xs ↔
      @MSTerm.realize S (withUnaryPreds L α) N (withUnaryPredsStructure P) _
        (fun r ↦ Sum.elim (v r) (@xs r)) s t ∈ P s a := Iff.rfl

private lemma realize_unaryPredExSentence_iff {α : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure N] (P : ∀ s, α s → Set (N s)) {Θ : List S}
    (ys : ∀ r, BVar Θ r → α r) (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ [])) :
    @MSSentence.Realize S (withUnaryPreds L α) N (withUnaryPredsStructure P)
        (unaryPredExSentence (L := L) ys θ) ↔
      ∃ zs : ∀ r, BVar Θ r → N r,
        θ.Realize (M := N) (fun _ ↦ Empty.elim) (BVar.appendVals zs BVar.elimNil) ∧
        ∀ r (u : BVar Θ r), zs r u ∈ P r (ys r u) := by
  let _ : (withUnaryPreds L α).MSStructure N := withUnaryPredsStructure P
  have _ : (LHom.sumInl : L →ᴸ withUnaryPreds L α).IsExpansionOn N :=
    @instIsExpansionOnSumInl S L (unaryPredsOn α) N _ (unaryPredsStructure P)
  rw [MSSentence.realize_iff]; dsimp only [unaryPredExSentence]; rw [MSBoundedFormula.realize_exs]
  refine exists_congr fun zs ↦ ?_
  rw [MSBoundedFormula.realize_inf, LHom.realize_onBoundedFormula,
    MSBoundedFormula.realize_listInf]
  refine and_congr_right fun _ ↦ ⟨fun hall r u ↦ ?_, fun hzs ξ hξ ↦ ?_⟩
  · have h := hall _ (List.mem_map.mpr ⟨⟨r, u⟩, BVar.mem_sigmaList _, rfl⟩)
    rw [realize_unaryPredAtom_iff] at h; simpa using h
  · rcases List.mem_map.mp hξ with ⟨⟨r, u⟩, _, rfl⟩
    rw [realize_unaryPredAtom_iff]; simpa using hzs r u

private def extractUnaryPredSet {α : S → Type w₁} {N : S → Type w₂}
    (inst : (withUnaryPreds L α).MSStructure N) (s : S) (a : α s) : Set (N s) :=
  { y : N s | (fun _ : Fin 1 ↦ y) ∈
      @MSStructure.relMap S (withUnaryPreds L α) N inst 1 (fun _ ↦ s) (Sum.inr (unaryPredSym a)) }

private lemma withUnaryPredsStructure_extractUnaryPredSet {α : S → Type w₁} {N : S → Type w₂}
    (inst : (withUnaryPreds L α).MSStructure N) :
    @withUnaryPredsStructure S L α N ((LHom.sumInl : L →ᴸ withUnaryPreds L α).reduct N)
      (extractUnaryPredSet (L := L) inst) = inst := by
  refine MSStructure.ext ?_ ?_
  · funext _ _ _ fn _; cases fn with | inl _ => rfl | inr e => exact e.elim
  · funext k τ R
    cases R with
    | inl _ => rfl
    | inr r =>
      rcases r with ⟨⟨s, a⟩, hn, hτ0⟩; subst hn
      have hτ : τ = fun _ : Fin 1 ↦ s :=
        funext fun ⟨i, hi⟩ ↦ match i with | 0 => hτ0 | _ + 1 => by omega
      subst hτ; ext xs
      have hxs : (fun _ : Fin 1 ↦ xs 0) = xs :=
        funext fun ⟨i, hi⟩ ↦ match i with | 0 => rfl | _ + 1 => by omega
      change xs 0 ∈ extractUnaryPredSet (L := L) inst s a ↔ _
      dsimp only [extractUnaryPredSet]; rw [Set.mem_ofPred, hxs]; rfl

private abbrev AtomData (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M] :=
  { d : Σ (Θ : List S) (_ : ∀ r, BVar Θ r → M r),
      L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ []) //
    MSBoundedFormula.IsQFPrimitivePositive d.2.2 ∧
      d.2.2.Realize (M := M) (fun _ ↦ Empty.elim) (BVar.appendVals d.2.1 BVar.elimNil) }

private def atomDataToSent {M : S → Type w₁} [L.MSStructure M] {α : S → Type*}
    (inj : ∀ s, M s → α s) (d : AtomData L M) : (withUnaryPreds L α).MSSentence :=
  unaryPredExSentence (L := L) (fun r u ↦ inj r (d.1.2.1 r u)) d.1.2.2

private def unaryPredBaseTh {α : S → Type w₁} (T : L.MSTheory) : (withUnaryPreds L α).MSTheory :=
  (LHom.sumInl : L →ᴸ withUnaryPreds L α).onTheory T ∪ unaryPredUniqAx (L := L)

private lemma extract_reduct_and_uniq {α : S → Type w₁} {T : L.MSTheory}
    {N : S → Type w₂} (inst : (withUnaryPreds L α).MSStructure N)
    (hmod : @MSTheory.Models S (withUnaryPreds L α) N inst (unaryPredBaseTh T)) :
    let strL : L.MSStructure N := (LHom.sumInl : L →ᴸ withUnaryPreds L α).reduct N
    let P := extractUnaryPredSet (L := L) inst
    @MSTheory.Models S L N strL T ∧
    (∀ s (a : α s) (y₁ y₂ : N s), y₁ ∈ P s a → y₂ ∈ P s a → y₁ = y₂) ∧
    (@withUnaryPredsStructure S L α N strL P = inst) := by
  let inlL : L →ᴸ withUnaryPreds L α := LHom.sumInl
  let strL : L.MSStructure N := inlL.reduct N
  have _ : @LHom.IsExpansionOn S L _ inlL N strL inst :=
    @LHom.isExpansionOn_reduct S L _ inlL N inst
  let P := extractUnaryPredSet (L := L) inst
  have hinst_eq := withUnaryPredsStructure_extractUnaryPredSet (L := L) inst
  have hTN : @MSTheory.Models S L N strL T := by
    let _ := strL; let _ := inst
    exact fun ξ hξ ↦ (inlL.realize_onSentence ξ).mp (hmod _ (Or.inl ⟨ξ, hξ, rfl⟩))
  refine ⟨hTN, fun s a y₁ y₂ hy₁ hy₂ ↦ ?_, hinst_eq⟩
  have hax := hmod _ (Or.inr ⟨s, a, rfl⟩); rw [← hinst_eq] at hax
  let _ : (withUnaryPreds L α).MSStructure N := @withUnaryPredsStructure S L α N strL P
  exact hax y₂ y₁ hy₁ hy₂

private noncomputable def homOfUnaryPredDiagram {M : S → Type w₁} [L.MSStructure M] {α : S → Type*}
    (inj : ∀ s, M s → α s) {N : S → Type w₂} [strN : L.MSStructure N]
    (P : ∀ s, α s → Set (N s))
    (huniq : ∀ s (m : M s) (y₁ y₂ : N s), y₁ ∈ P s (inj s m) → y₂ ∈ P s (inj s m) → y₁ = y₂)
    (hsat : ∀ d : AtomData L M, @MSSentence.Realize S (withUnaryPreds L α) N
      (withUnaryPredsStructure P) (atomDataToSent inj d)) :
    { f : M →[L] N // ∀ s (m : M s), f s m ∈ P s (inj s m) } := by
  classical
  have hex : ∀ s (m : M s), ∃ y : N s, y ∈ P s (inj s m) := fun s m ↦ by
    let d_m : AtomData L M := ⟨⟨[s], fun _ u ↦ match u with | .zero => m, ⊤⟩, .top, by simp⟩
    obtain ⟨zs, _, hzs⟩ := (realize_unaryPredExSentence_iff P _ _).mp (hsat d_m)
    exact ⟨zs s .zero, hzs s .zero⟩
  choose fFun hfFun using hex
  refine ⟨⟨fFun, fun {k τ s} fn ms ↦ ?_, fun {k τ} R ms hms ↦ ?_⟩, hfFun⟩
  · let b : M s := MSStructure.funMap fn ms
    let l_ms : List (Σ r, M r) := ⟨s, b⟩ :: ((List.finRange k).map fun i ↦ ⟨τ i, ms i⟩)
    let Θ_f := l_ms.map Sigma.fst
    let ys_f : ∀ r, BVar Θ_f r → M r := fun _ u ↦ BVar.listToVal l_ms u
    have hu_i_ex : ∀ i : Fin k, ∃ u : BVar Θ_f (τ i), ys_f (τ i) u = ms i := fun i ↦
      BVar.mem_exists_listToVal l_ms ⟨τ i, ms i⟩
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i)))
    choose u_i hu_i using hu_i_ex
    let u_b : BVar Θ_f s := .zero
    have hu_b : ys_f s u_b = b := rfl
    let θ_f : L.MSBoundedFormula (fun _ ↦ Empty) (Θ_f ++ []) :=
      .equal (.func fn fun i ↦ .var (Sum.inr (BVar.inlAppend (u_i i))))
        (.var (Sum.inr (BVar.inlAppend u_b)))
    have hθ_M : θ_f.Realize (M := M) (fun _ ↦ Empty.elim) (BVar.appendVals ys_f BVar.elimNil) := by
      rw [MSBoundedFormula.realize_equal]
      simp only [MSTerm.realize_func, MSTerm.realize_var, Sum.elim_inr,
        BVar.appendVals_inlAppend, hu_b]
      exact congrArg (MSStructure.funMap fn) (funext hu_i)
    let d_f : AtomData L M := ⟨⟨Θ_f, ys_f, θ_f⟩, .equal _ _, hθ_M⟩
    obtain ⟨zs, hθ_zs, hzs_P⟩ := (realize_unaryPredExSentence_iff P _ _).mp (hsat d_f)
    dsimp only [d_f] at hθ_zs hzs_P
    rw [MSBoundedFormula.realize_equal] at hθ_zs
    simp only [MSTerm.realize_func, MSTerm.realize_var, Sum.elim_inr,
      BVar.appendVals_inlAppend] at hθ_zs
    have hzb : zs s u_b = fFun s b :=
      huniq s b _ _ (by have h1 := hzs_P s u_b; rwa [hu_b] at h1) (hfFun s b)
    have hzi : ∀ i, zs (τ i) (u_i i) = fFun (τ i) (ms i) := fun i ↦
      huniq (τ i) (ms i) _ _ (by have h1 := hzs_P (τ i) (u_i i); rwa [hu_i i] at h1)
        (hfFun (τ i) (ms i))
    rw [← hzb, ← hθ_zs]; exact congrArg (strN.funMap fn) (funext hzi)
  · let l_ms : List (Σ r, M r) := (List.finRange k).map fun i ↦ ⟨τ i, ms i⟩
    let Θ_r := l_ms.map Sigma.fst
    let ys_r : ∀ r, BVar Θ_r r → M r := fun _ u ↦ BVar.listToVal l_ms u
    have hu_i_ex : ∀ i : Fin k, ∃ u : BVar Θ_r (τ i), ys_r (τ i) u = ms i := fun i ↦
      BVar.mem_exists_listToVal l_ms ⟨τ i, ms i⟩ (List.mem_map_of_mem (List.mem_finRange i))
    choose u_i hu_i using hu_i_ex
    let θ_r : L.MSBoundedFormula (fun _ ↦ Empty) (Θ_r ++ []) :=
      .rel R fun i ↦ .var (Sum.inr (BVar.inlAppend (u_i i)))
    have hθ_M : θ_r.Realize (M := M) (fun _ ↦ Empty.elim) (BVar.appendVals ys_r BVar.elimNil) := by
      rw [MSBoundedFormula.realize_rel]; convert hms using 1; funext i; simpa using hu_i i
    let d_r : AtomData L M := ⟨⟨Θ_r, ys_r, θ_r⟩, .rel R _, hθ_M⟩
    obtain ⟨zs, hθ_zs, hzs_P⟩ := (realize_unaryPredExSentence_iff P _ _).mp (hsat d_r)
    dsimp only [d_r] at hθ_zs hzs_P; rw [MSBoundedFormula.realize_rel] at hθ_zs
    simp only [MSTerm.realize_var, Sum.elim_inr, BVar.appendVals_inlAppend] at hθ_zs
    convert hθ_zs using 1; funext i
    exact huniq (τ i) (ms i) _ _ (hfFun (τ i) (ms i))
      (by have h1 := hzs_P (τ i) (u_i i); rwa [hu_i i] at h1)

private lemma bundle_atomData_list {M : S → Type w₁} [L.MSStructure M]
    (l : List (AtomData L M)) :
    ∃ (Θ : List S) (ys : ∀ r, BVar Θ r → M r)
      (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ []))
      (idx : ∀ d ∈ l, ∀ ⦃r⦄, BVar d.1.1 r → BVar Θ r),
      MSBoundedFormula.IsQFPrimitivePositive θ ∧
      θ.Realize (M := M) (fun _ ↦ Empty.elim) (BVar.appendVals ys BVar.elimNil) ∧
      (∀ d (hd : d ∈ l) r (u : BVar d.1.1 r), ys r (idx d hd u) = d.1.2.1 r u) ∧
      (∀ {N : S → Type w₂} [L.MSStructure N] (zs : ∀ r, BVar Θ r → N r),
        θ.Realize (M := N) (fun _ ↦ Empty.elim) (BVar.appendVals zs BVar.elimNil) →
        (∀ {r : S} (u₁ u₂ : BVar Θ r), ys r u₁ = ys r u₂ → zs r u₁ = zs r u₂) ∧
        ∀ d (hd : d ∈ l), d.1.2.2.Realize (M := N) (fun _ ↦ Empty.elim)
          (BVar.appendVals (fun r u ↦ zs r (idx d hd u)) BVar.elimNil)) := by
  classical
  let cList : List (Σ r, M r) :=
    l.flatMap fun d ↦ (BVar.sigmaList d.1.1).map fun p ↦ ⟨p.1, d.1.2.1 p.1 p.2⟩
  let Θ : List S := cList.map Sigma.fst
  let ys : ∀ r, BVar Θ r → M r := fun _ u ↦ BVar.listToVal cList u
  have hidx_ex : ∀ d ∈ l, ∀ (r : S) (u : BVar d.1.1 r), ∃ u₀ : BVar Θ r, ys r u₀ = d.1.2.1 r u :=
    fun d hd r u ↦ BVar.mem_exists_listToVal cList ⟨r, d.1.2.1 r u⟩
      (List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨⟨r, u⟩, BVar.mem_sigmaList _, rfl⟩⟩)
  let idx : ∀ d ∈ l, ∀ ⦃r⦄, BVar d.1.1 r → BVar Θ r := fun d hd {_} u ↦ (hidx_ex d hd _ u).choose
  have hidx_eq : ∀ d (hd : d ∈ l) r (u : BVar d.1.1 r), ys r (idx d hd u) = d.1.2.1 r u :=
    fun d hd r u ↦ (hidx_ex d hd r u).choose_spec
  let mapD : ∀ d ∈ l, L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ []) := fun d hd ↦
    d.1.2.2.mapVars fun ⦃_⦄ x ↦ x.elim Empty.elim fun w ↦
      match BVar.splitAppend (Δ₁ := d.1.1) (Δ₂ := []) w with
      | Sum.inl u => Sum.inr (BVar.inlAppend (idx d hd u))
      | Sum.inr z => nomatch z
  let ker : L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ []) :=
    (MSBoundedFormula.bvarEqKernel (L := L) ys).mapVars fun ⦃_⦄ x ↦
      x.elim Empty.elim fun u ↦ Sum.inr (BVar.inlAppend u)
  let θ : L.MSBoundedFormula (fun _ ↦ Empty) (Θ ++ []) :=
    MSBoundedFormula.listInf (l.attach.map fun ⟨d, hd⟩ ↦ mapD d hd) ⊓ ker
  have hθ_qfpp : MSBoundedFormula.IsQFPrimitivePositive θ := .inf
    (MSBoundedFormula.IsQFPrimitivePositive.listInf fun ξ hξ ↦ by
      rcases List.mem_map.mp hξ with ⟨⟨d, _⟩, _, rfl⟩; exact d.2.1.mapVars _)
    ((isQFPrimitivePositive_bvarEqKernel ys).mapVars _)
  have hθ_M : θ.Realize (M := M) (fun _ ↦ Empty.elim) (BVar.appendVals ys BVar.elimNil) := by
    refine MSBoundedFormula.realize_inf.mpr ⟨?_, ?_⟩
    · rw [MSBoundedFormula.realize_listInf]; intro ξ hξ
      rcases List.mem_map.mp hξ with ⟨⟨d, hd⟩, _, rfl⟩
      dsimp only [mapD]; rw [MSBoundedFormula.realize_mapVars]
      refine Eq.mp (congrArg₂ d.1.2.2.Realize (funext fun _ ↦ funext fun e ↦ e.elim) ?_) d.2.2
      funext r w
      rcases BVar.splitAppend_cases (Δ₁ := d.1.1) (Δ₂ := []) w with ⟨u, rfl, hw⟩ | ⟨z, _, _⟩
      · simp [hw, hidx_eq d hd r u]
      · cases z
    · dsimp only [ker]; rw [MSBoundedFormula.realize_mapVars,
        MSBoundedFormula.realize_bvarEqKernel]; intro _ _ _ h; simp [h]
  refine ⟨Θ, ys, θ, idx, hθ_qfpp, hθ_M, hidx_eq, fun zs hzs ↦ ?_⟩
  rcases MSBoundedFormula.realize_inf.mp hzs with ⟨hzs_list, hzs_ker⟩
  dsimp only [ker] at hzs_ker
  rw [MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_bvarEqKernel] at hzs_ker
  refine ⟨fun u₁ u₂ h ↦ by simpa using hzs_ker u₁ u₂ h, fun d hd ↦ ?_⟩
  rw [MSBoundedFormula.realize_listInf] at hzs_list
  have hm := hzs_list (mapD d hd) (List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩)
  dsimp only [mapD] at hm; rw [MSBoundedFormula.realize_mapVars] at hm
  refine Eq.mp (congrArg₂ d.1.2.2.Realize (funext fun _ ↦ funext fun e ↦ e.elim) ?_) hm
  funext r w
  rcases BVar.splitAppend_cases (Δ₁ := d.1.1) (Δ₂ := []) w with ⟨u, rfl, hw⟩ | ⟨z, _, _⟩
  · simp [hw]
  · cases z

/-! ### Existence of Positively Closed Continuations (Ben-Yaacov Lemma 1.20) -/

private noncomputable def constSentToUnaryPred {α : S → Type w₁}
    (σ : L[[α]].MSSentence) : (withUnaryPreds L α).MSSentence :=
  let φ_A : L.MSFormula α := MSSentence.constantsVarsEquiv σ
  let hspec := Classical.choose_spec (MSBoundedFormula.exists_bvar_relabelFree φ_A)
  let g := Classical.choose hspec
  let ψ₀ := Classical.choose (Classical.choose_spec hspec)
  unaryPredExSentence (L := L) (fun r u ↦ @g r u)
    (ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ Sum.inr (BVar.inlAppend u)) fun u ↦ nomatch u)

private lemma realize_constSentToUnaryPred_iff {α : S → Type w₁}
    {K : S → Type w₂} [L.MSStructure K] (P : ∀ s, α s → Set (K s))
    (fFun : ∀ s, α s → K s) (hf_in : ∀ s a, fFun s a ∈ P s a)
    (huniq : ∀ s a y₁ y₂, y₁ ∈ P s a → y₂ ∈ P s a → y₁ = y₂) (σ : L[[α]].MSSentence) :
    @MSSentence.Realize S (withUnaryPreds L α) K (withUnaryPredsStructure P)
        (constSentToUnaryPred σ) ↔
      @MSSentence.Realize S L[[α]] K (MSStructure.withConstants (L := L) fFun) σ := by
  let φ_A : L.MSFormula α := MSSentence.constantsVarsEquiv σ
  let hspec := Classical.choose_spec (MSBoundedFormula.exists_bvar_relabelFree φ_A)
  let g := Classical.choose hspec
  let ψ₀ := Classical.choose (Classical.choose_spec hspec)
  have hψ₀_eq : MSSentence.constantsVarsEquiv σ = ψ₀.relabelFree g :=
    Classical.choose_spec (Classical.choose_spec hspec)
  have hrhs : @MSSentence.Realize S L[[α]] K (MSStructure.withConstants (L := L) fFun) σ ↔
      ψ₀.Realize (M := K) (fun r u ↦ fFun r (@g r u)) BVar.elimNil := by
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) fFun σ, MSFormula.realize_iff]
    exact (Eq.to_iff (congrArg (fun ξ ↦ MSBoundedFormula.Realize ξ fFun BVar.elimNil) hψ₀_eq)).trans
      MSBoundedFormula.realize_relabelFree
  rw [hrhs]; dsimp only [constSentToUnaryPred]; rw [realize_unaryPredExSentence_iff]
  refine ⟨fun ⟨zs, hzs, hzs_P⟩ ↦ ?_, fun hr ↦ ⟨fun r u ↦ fFun r (@g r u), ?_, fun r _ ↦ hf_in r _⟩⟩
  · rw [MSBoundedFormula.realize_mapVars] at hzs
    refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ by cases u)) hzs
    funext r u; simpa using huniq r (@g r u) _ _ (hzs_P r u) (hf_in r (@g r u))
  · rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ by cases u)) hr
    funext r u; simp

private theorem exists_pc_pass {T : L.MSTheory}
    (A : S → Type (max u v w w₁)) [instA : L.MSStructure A] (hA : A ⊨ T) :
    ∃ (B : S → Type (max u v w w₁)) (instB : L.MSStructure B)
      (f : @Hom S L A B instA instB),
      @MSTheory.Models S L B instB T ∧
      ∀ (σ : L[[A]].MSSentence), σ.IsPositiveExistential →
        (∃ (K : S → Type (max u v w w₁)) (instK : L.MSStructure K),
          @MSTheory.Models S L K instK T ∧
          ∃ h : @Hom S L B K instB instK,
            @MSSentence.Realize S L[[A]] K
              (@MSStructure.withConstants S L K instK A
                (@Hom.comp S L A B K instA instB instK h f)) σ) →
        @MSSentence.Realize S L[[A]] B (@MSStructure.withConstants S L B instB A f) σ := by
  classical
  let L_P := withUnaryPreds L A
  let inlL : L →ᴸ L_P := LHom.sumInl
  let toSent : AtomData L A → L_P.MSSentence := atomDataToSent fun _ a ↦ a
  let baseTh : L_P.MSTheory := unaryPredBaseTh T ∪ Set.range toSent
  let PosSet : Set (Set L[[A]].MSSentence) :=
    { Γ | (∀ σ ∈ Γ, σ.IsPositiveExistential) ∧
        (baseTh ∪ (constSentToUnaryPred '' Γ)).IsSatisfiable }
  have hmodel_hom : ∀ {K : S → Type (max u v w w₁)} [instK : L.MSStructure K], K ⊨ T →
      ∀ (g : A →[L] K) {Γ : Set L[[A]].MSSentence},
      (∀ τ ∈ Γ, @MSSentence.Realize S L[[A]] K (MSStructure.withConstants (L := L) g) τ) →
      (baseTh ∪ (constSentToUnaryPred '' Γ)).IsSatisfiable := by
    intro K instK hKT g Γ hΓK
    let P_K : ∀ s, A s → Set (K s) := fun s a ↦ {g s a}
    let instK_P : L_P.MSStructure K := withUnaryPredsStructure (L := L) P_K
    refine MSTheory.isSatisfiable_of_models (L := L_P) (M := K) fun χ hχ ↦ ?_
    rcases hχ with ((⟨ξ, hξ, rfl⟩ | ⟨s, a, rfl⟩) | ⟨d, rfl⟩) | ⟨τ, hτ, rfl⟩
    · let _ := instK_P
      have _ : inlL.IsExpansionOn K :=
        @instIsExpansionOnSumInl S L (unaryPredsOn A) K instK (unaryPredsStructure P_K)
      exact (inlL.realize_onSentence ξ).mpr (hKT ξ hξ)
    · intro y₂ y₁ hy₁ hy₂
      exact (Set.mem_singleton_iff.mp hy₁).trans (Set.mem_singleton_iff.mp hy₂).symm
    · refine (realize_unaryPredExSentence_iff P_K _ _).mpr
        ⟨fun r u ↦ g r (d.1.2.1 r u), ?_, fun _ _ ↦ rfl⟩
      have hp := g.realize_of_isPositiveExistential d.2.1.isPrimitivePositive.isPositiveExistential
        (fun _ ↦ Empty.elim) (BVar.appendVals d.1.2.1 BVar.elimNil) d.2.2
      have hv : (fun s (e : Empty) ↦ g s (Empty.elim e)) = fun _ ↦ Empty.elim :=
        funext fun _ ↦ funext fun e ↦ e.elim
      have hxs : (fun ⦃s⦄ u ↦ g s (BVar.appendVals d.1.2.1 BVar.elimNil s u)) =
          BVar.appendVals (fun r u ↦ g r (d.1.2.1 r u)) BVar.elimNil := by
        funext s u
        rcases BVar.splitAppend_cases (Δ₁ := d.1.1) (Δ₂ := []) u with ⟨_, rfl, _⟩ | ⟨z, _, _⟩
        · simp
        · cases z
      rwa [hv, hxs] at hp
    · exact (realize_constSentToUnaryPred_iff P_K g (fun _ _ ↦ rfl)
        (fun _ _ _ _ h1 h2 ↦ (Set.mem_singleton_iff.mp h1).trans
          (Set.mem_singleton_iff.mp h2).symm) τ).mpr (hΓK τ hτ)
  have hempty_mem : (∅ : Set L[[A]].MSSentence) ∈ PosSet :=
    ⟨fun _ h ↦ False.elim h, hmodel_hom hA (Hom.id L A) fun _ h ↦ False.elim h⟩
  have hchain : ∀ c ⊆ PosSet, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ PosSet, ∀ Γ ∈ c, Γ ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨fun σ hσ ↦ ?_, ?_⟩, fun Γ hΓ ↦ Set.subset_sUnion_of_mem hΓ⟩
    · rcases Set.mem_sUnion.mp hσ with ⟨Γ, hΓ, hσΓ⟩; exact (hcS hΓ).1 σ hσΓ
    · rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
      let F_Γ : Finset L_P.MSSentence := F.filter (· ∈ constSentToUnaryPred '' ⋃₀ c)
      have hpre : ∀ χ : ↥F_Γ, ∃ Γ ∈ c, ∃ σ ∈ Γ, constSentToUnaryPred σ = χ.1 := fun χ ↦ by
        rcases (Finset.mem_filter.mp χ.2).2 with ⟨σ, hσ, hEq⟩
        rcases Set.mem_sUnion.mp hσ with ⟨Γ, hΓ, hσΓ⟩; exact ⟨Γ, hΓ, σ, hσΓ, hEq⟩
      choose Γ_of hΓ_of σ_of hσ_of hEq_of using hpre
      have hdir_fin : ∀ l : List ↥F_Γ, ∃ Γ₀ ∈ c, ∀ x ∈ l, Γ_of x ⊆ Γ₀ := fun l ↦ by
        induction l with
        | nil => obtain ⟨Γ₀, hΓ₀⟩ := hne; exact ⟨Γ₀, hΓ₀, fun _ hx ↦ nomatch hx⟩
        | cons x tl ih =>
          obtain ⟨Γ₁, hΓ₁, htl⟩ := ih
          rcases hc.total hΓ₁ (hΓ_of x) with h12 | h21
          · exact ⟨Γ_of x, hΓ_of x, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ Subset.rfl)
              fun hytl ↦ (htl y hytl).trans h12⟩
          · exact ⟨Γ₁, hΓ₁, fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ h21) (htl y)⟩
      obtain ⟨Γ₀, hΓ₀, hall₀⟩ := hdir_fin F_Γ.attach.toList
      obtain ⟨M_c, inst_c, hM_c⟩ := (hcS hΓ₀).2
      refine ⟨M_c, inst_c, fun χ hχF ↦ hM_c χ ?_⟩
      rcases hF hχF with hbase | himg
      · exact Or.inl hbase
      · have hχ_in : χ ∈ F_Γ := Finset.mem_filter.mpr ⟨hχF, himg⟩
        have hsub₀ := hall₀ ⟨χ, hχ_in⟩ (Finset.mem_toList.mpr (Finset.mem_attach _ _))
        exact Or.inr ⟨σ_of ⟨χ, hχ_in⟩, hsub₀ (hσ_of ⟨χ, hχ_in⟩), hEq_of ⟨χ, hχ_in⟩⟩
  obtain ⟨Γ_max, _, hΓ_max⟩ := zorn_subset_nonempty PosSet hchain ∅ hempty_mem
  obtain ⟨B, instB_P, hB⟩ := hΓ_max.prop.2
  let strB : L.MSStructure B := inlL.reduct B
  let P_B := extractUnaryPredSet (L := L) instB_P
  obtain ⟨hTB, huniq, hinst_eq⟩ :=
    extract_reduct_and_uniq instB_P fun ξ hξ ↦ hB ξ (Or.inl (Or.inl hξ))
  let _ := strB
  obtain ⟨fHom, hfHom⟩ := homOfUnaryPredDiagram (fun _ a ↦ a) P_B huniq fun d ↦ by
    have hd := hB (toSent d) (Or.inl (Or.inr ⟨d, rfl⟩)); rwa [← hinst_eq] at hd
  have hB_Γ : ∀ σ ∈ Γ_max,
      @MSSentence.Realize S L[[A]] B (MSStructure.withConstants (L := L) fHom) σ := fun σ hσ ↦ by
    have hr := hB (constSentToUnaryPred σ) (Or.inr ⟨σ, hσ, rfl⟩); rw [← hinst_eq] at hr
    exact (realize_constSentToUnaryPred_iff P_B fHom hfHom huniq σ).mp hr
  refine ⟨B, strB, fHom, hTB, fun σ hσ_PE ⟨K, instK, hKT, hBK, hK_σ⟩ ↦ ?_⟩
  let _ := instK
  have hins_mem : insert σ Γ_max ∈ PosSet :=
    ⟨fun τ hτ ↦ (Set.mem_insert_iff.mp hτ).elim (· ▸ hσ_PE) (hΓ_max.prop.1 τ),
      hmodel_hom hKT (hBK.comp fHom) fun τ hτ ↦ by
        rcases Set.mem_insert_iff.mp hτ with rfl | hτΓ
        · exact hK_σ
        · have hτB := hB_Γ τ hτΓ
          rw [← MSSentence.realize_constantsVarsEquiv (L := L) fHom τ] at hτB
          rw [← MSSentence.realize_constantsVarsEquiv (L := L) (hBK.comp fHom) τ]
          have hPE_cv :=
            (MSBoundedFormula.isPositiveExistential_constantsVarsEquiv_sentence_iff τ).mpr
              (hΓ_max.prop.1 τ hτΓ)
          have hp := hBK.realize_of_isPositiveExistential hPE_cv fHom BVar.elimNil hτB
          rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ hBK s (BVar.elimNil u))] at hp⟩
  have heq := hΓ_max.eq_of_subset hins_mem (Set.subset_insert σ Γ_max)
  exact hB_Γ σ (heq ▸ Set.mem_insert σ Γ_max)

/-- **Existence of Positively Closed Continuations (Ben-Yaacov Lemma 1.20)** for
`IsUniversalFragment`: every model `M₀ : S → Type w₁` of a theory `T` consisting of negated
existential sentences admits an `L`-homomorphism `M₀ →[L] M` into a positively closed model `M` of
`T` in `Type (max u v w w₁)`. -/
theorem exists_hom_isPositivelyClosedMod_of_isUniversalFragment {T : L.MSTheory}
    (hT : MSTheory.IsUniversalFragment T) (M₀ : S → Type w₁) [instM₀ : L.MSStructure M₀]
    (hM₀ : M₀ ⊨ T) :
    ∃ (M : S → Type (max u v w w₁)) (instM : L.MSStructure M),
      Nonempty (@Hom S L M₀ M instM₀ instM) ∧ @IsPositivelyClosedMod S L T M instM := by
  classical
  let M_up : S → Type (max u v w w₁) := fun s ↦ ULift.{max u v w} (M₀ s)
  let e_up : ∀ s, M₀ s ≃ M_up s := fun _ ↦ _root_.Equiv.ulift.symm
  let instM_up : L.MSStructure M_up := Equiv.inducedStructure (L := L) e_up
  let iso_up : @Equiv S L M₀ M_up instM₀ instM_up := Equiv.ofEquiv e_up
  have hM_up : @MSTheory.Models S L M_up instM_up T :=
    fun φ hφ ↦ (iso_up.realize_sentence φ).mp (hM₀ φ hφ)
  choose nextB nextInst nextF nextMod nextRefl using
    fun p : (Σ (A : S → Type (max u v w w₁)) (instA : L.MSStructure A),
        PLift (@MSTheory.Models S L A instA T)) ↦
      @exists_pc_pass S L T p.1 p.2.1 p.2.2.down
  let seq : ℕ → Σ (A : S → Type (max u v w w₁)) (instA : L.MSStructure A),
      PLift (@MSTheory.Models S L A instA T) :=
    Nat.rec ⟨M_up, instM_up, ⟨hM_up⟩⟩ fun _ p ↦ ⟨nextB p, nextInst p, ⟨nextMod p⟩⟩
  let G : ℕ → S → Type (max u v w w₁) := fun n ↦ (seq n).1
  let instG : ∀ n, L.MSStructure (G n) := fun n ↦ (seq n).2.1
  let step : ∀ n : ℕ, @Hom S L (G n) (G (n + 1)) (instG n) (instG (n + 1)) :=
    fun n ↦ nextF (seq n)
  let _ : ∀ n, L.MSStructure (G n) := instG
  have hf := isMSHomDirectedSystem_natChainHom step
  let M := MSHomDirectLimit G (natChainHom step) hf
  have hMT := MSHomDirectLimit.models_of_isUniversalFragment hf hT fun n ↦ (seq n).2.2.down
  refine ⟨M, inferInstance, ⟨(MSHomDirectLimit.of hf 0).comp iso_up.toHom⟩,
    isPositivelyClosedMod_iff.mpr ⟨hMT, fun K _ hKT g ↦ isPositiveEmbedding_iff.mpr
      fun {Δ} ψ hψ v hK_ψ ↦ ?_⟩⟩
  obtain ⟨n₀, v₀, hv₀_eq⟩ := MSHomDirectLimit.exists_common_stage_bvar hf v
  let σ : L[[G n₀]].MSSentence :=
    MSSentence.constantsVarsEquiv.symm (ψ.relabelFree fun ⦃s⦄ u ↦ v₀ s u)
  have hσ_PE : σ.IsPositiveExistential := by
    rw [← MSBoundedFormula.isPositiveExistential_constantsVarsEquiv_sentence_iff,
      _root_.Equiv.apply_symm_apply]
    exact MSBoundedFormula.IsPositiveExistential.relabelFree _ hψ
  let of_next : G (n₀ + 1) →[L] M := MSHomDirectLimit.of hf (n₀ + 1)
  let h_into_K : G (n₀ + 1) →[L] K := g.comp of_next
  have hcomp_step : ∀ s (x : G n₀ s),
      (h_into_K.comp (step n₀)) s x = g s (MSHomDirectLimit.of hf n₀ s x) := fun s x ↦
    congrArg (g s) (MSHomDirectLimit.ofStage_natChainHom_step step n₀ s x)
  have hσ_K : @MSSentence.Realize S L[[G n₀]] K
      (@MSStructure.withConstants S L K _ (G n₀) (h_into_K.comp (step n₀))) σ := by
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) (h_into_K.comp (step n₀)) σ,
      _root_.Equiv.apply_symm_apply, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ) ?_ rfl) hK_ψ
    funext s u; rw [← hv₀_eq s u]; exact (hcomp_step s (v₀ s u)).symm
  have hσ_next : @MSSentence.Realize S L[[G n₀]] (G (n₀ + 1))
      (@MSStructure.withConstants S L (G (n₀ + 1)) (instG (n₀ + 1)) (G n₀) (step n₀)) σ :=
    nextRefl (seq n₀) σ hσ_PE ⟨K, inferInstance, hKT, h_into_K, hσ_K⟩
  rw [← @MSSentence.realize_constantsVarsEquiv S L (G n₀) (G (n₀ + 1)) (instG (n₀ + 1))
      (step n₀) σ, _root_.Equiv.apply_symm_apply, MSFormula.realize_iff,
      MSBoundedFormula.realize_relabelFree] at hσ_next
  have hM_ψ := of_next.realize_of_isPositiveExistential hψ
    (fun s u ↦ step n₀ s (v₀ s u)) BVar.elimNil hσ_next
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ of_next s (BVar.elimNil u))] at hM_ψ
  refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ) ?_ rfl) hM_ψ
  funext s u
  exact (MSHomDirectLimit.ofStage_natChainHom_step step n₀ s (v₀ s u)).trans (hv₀_eq s u)

/-- **Existence of Positively Closed Continuations (Ben-Yaacov Lemma 1.20)**: every model
`M₀ : S → Type w₁` of a negative theory `T` admits an `L`-homomorphism `M₀ →[L] M` into a
positively closed model `M` of `T` in `Type (max u v w w₁)`. -/
theorem exists_hom_isPositivelyClosedMod {T : L.MSTheory}
    (hT : MSTheory.IsNegativeFragment T) (M₀ : S → Type w₁) [instM₀ : L.MSStructure M₀]
    (hM₀ : M₀ ⊨ T) :
    ∃ (M : S → Type (max u v w w₁)) (instM : L.MSStructure M),
      Nonempty (@Hom S L M₀ M instM₀ instM) ∧ @IsPositivelyClosedMod S L T M instM :=
  exists_hom_isPositivelyClosedMod_of_isUniversalFragment hT.isUniversalFragment M₀ hM₀

private lemma Equiv.isPositivelyClosedMod_imp {T : L.MSTheory}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (e : M ≃[L] N) (hPC : IsPositivelyClosedMod T M) : IsPositivelyClosedMod T N := by
  refine isPositivelyClosedMod_iff.mpr
    ⟨fun σ hσ ↦ (e.realize_sentence σ).mp (hPC.models σ hσ),
    fun K _ hKT g ↦ isPositiveEmbedding_iff.mpr fun {_} φ hφ v hK_φ ↦ ?_⟩
  have hpe : IsPositiveEmbedding (g.comp e.toHom) :=
    hPC.isPositiveEmbedding_any hKT (g.comp e.toHom)
  have hK' : φ.Realize (M := K) (fun s u ↦ (g.comp e.toHom) s (e.symm s (v s u))) := by
    refine Eq.mp (congrArg φ.Realize ?_) hK_φ; funext s u; simp
  have he := e.realize_boundedFormula φ (fun s u ↦ e.symm s (v s u)) BVar.elimNil
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ e s (BVar.elimNil u))] at he
  rw [MSFormula.realize_iff]
  refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) ?_ rfl)
    (he.mpr ((isPositiveEmbedding_iff.mp hpe) φ hφ (fun s u ↦ e.symm s (v s u)) hK'))
  funext s u; simp

/-- Isomorphism invariance of `IsPositivelyClosedMod`. -/
theorem Equiv.isPositivelyClosedMod_iff {T : L.MSTheory}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N) :
    IsPositivelyClosedMod T M ↔ IsPositivelyClosedMod T N :=
  ⟨Equiv.isPositivelyClosedMod_imp e, Equiv.isPositivelyClosedMod_imp e.symm⟩

/-- **Smallness-Bounded Positively Closed Continuations** for `IsUniversalFragment`: if every sort
carrier `M₀ s` is `(max u v w z₃)`-small, then `M₀` admits an `L`-homomorphism into a positively
closed model `M` of `T` in `Type (max u v w z₃)`. -/
theorem exists_hom_isPositivelyClosedMod_small_of_isUniversalFragment.{z₃} {T : L.MSTheory}
    (hT : MSTheory.IsUniversalFragment T) (M₀ : S → Type w₁) [instM₀ : L.MSStructure M₀]
    (hM₀ : M₀ ⊨ T) [hSm : ∀ s, Small.{max u v w z₃} (M₀ s)] :
    ∃ (M : S → Type (max u v w z₃)) (instM : L.MSStructure M),
      Nonempty (@Hom S L M₀ M instM₀ instM) ∧ @IsPositivelyClosedMod S L T M instM := by
  let e : ∀ s, M₀ s ≃ Shrink.{max u v w z₃} (M₀ s) :=
    fun s ↦ @equivShrink.{max u v w z₃} (M₀ s) (hSm s)
  let M_sh : S → Type (max u v w z₃) := fun s ↦ Shrink.{max u v w z₃} (M₀ s)
  let inst_sh : L.MSStructure M_sh := Equiv.inducedStructure (L := L) e
  let iso : @Equiv S L M₀ M_sh instM₀ inst_sh := Equiv.ofEquiv e
  obtain ⟨M, instM, ⟨f⟩, hPC⟩ := @exists_hom_isPositivelyClosedMod_of_isUniversalFragment S L T hT
    M_sh inst_sh fun σ hσ ↦ (iso.realize_sentence σ).mp (hM₀ σ hσ)
  exact ⟨M, instM, ⟨@Hom.comp S L M₀ M_sh M instM₀ inst_sh instM f iso.toHom⟩, hPC⟩

/-- **Smallness-Bounded Positively Closed Continuations** (`\label{thm:pos-pc-existence}(2)`,
Ben-Yaacov Lemma 1.20): if `T` is a negative theory and every sort carrier `M₀ s` is
`(max u v w z₃)`-small, then `M₀` admits an `L`-homomorphism into a positively closed model `M` of
`T` in `Type (max u v w z₃)`. -/
theorem exists_hom_isPositivelyClosedMod_small.{z₃} {T : L.MSTheory}
    (hT : MSTheory.IsNegativeFragment T) (M₀ : S → Type w₁) [instM₀ : L.MSStructure M₀]
    (hM₀ : M₀ ⊨ T) [∀ s, Small.{max u v w z₃} (M₀ s)] :
    ∃ (M : S → Type (max u v w z₃)) (instM : L.MSStructure M),
      Nonempty (@Hom S L M₀ M instM₀ instM) ∧ @IsPositivelyClosedMod S L T M instM :=
  exists_hom_isPositivelyClosedMod_small_of_isUniversalFragment.{u, v, w, w₁, z₃}
    hT.isUniversalFragment M₀ hM₀

/-! ### Existence of Primitive Positive Denials (Ben-Yaacov Lemma 1.26) -/

/-- **Existence of Prenex Primitive Positive Denials (`\label{thm:pos-denials}`, Ben-Yaacov
Lemma 1.26)**: let `T : L.MSTheory` be any multi-sorted theory (in particular, any negative theory,
allowing empty sort carriers unconditionally) and let `M` be a positively closed model of `T`. For
every finite sort context `Δ`, every positive existential formula `φ : L.MSFormula (BVar Δ)`, and
every valuation `v : ∀ s, BVar Δ s → M s` with `¬ φ.Realize v`, there exists a prenex primitive
positive formula `θ.exs Θ` (`θ` quantifier-free primitive positive) realized by `v` in `M` such that
`T ⊨ᵇ ∼(φ ⊓ θ.exs Θ)`. -/
theorem exists_exs_isQFPrimitivePositive_denial {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hPC : IsPositivelyClosedMod T M)
    {Δ : List S} {φ : L.MSFormula (BVar Δ)} (hφ : φ.IsPositiveExistential)
    {v : ∀ s, BVar Δ s → M s} (hnv : ¬ φ.Realize (M := M) v) :
    ∃ (Θ : List S) (θ : L.MSBoundedFormula (BVar Δ) (Θ ++ [])),
      MSBoundedFormula.IsQFPrimitivePositive θ ∧
      (θ.exs Θ).Realize (M := M) v BVar.elimNil ∧
      (T ⊨ᵇ ∼(φ ⊓ θ.exs Θ)) := by
  classical
  let L_P := withUnaryPreds L M
  let toSent : AtomData L M → L_P.MSSentence := atomDataToSent fun _ m ↦ m
  let φ_sent : L_P.MSSentence :=
    unaryPredExSentence (L := L) v (φ.mapVars fun ⦃_⦄ x ↦ x.elim
      (fun u_Δ ↦ Sum.inr (BVar.inlAppend u_Δ)) fun u ↦ nomatch u)
  let Sigma_th : L_P.MSTheory := unaryPredBaseTh T ∪ Set.range toSent ∪ {φ_sent}
  have hunsat : ¬ Sigma_th.IsSatisfiable := by
    rintro ⟨N₀, inst₀, hN₀⟩
    let strL : L.MSStructure N₀ := (LHom.sumInl : L →ᴸ L_P).reduct N₀
    let P₀ := extractUnaryPredSet (L := L) inst₀
    obtain ⟨hT_N₀, huniq, hinst_eq⟩ :=
      extract_reduct_and_uniq inst₀ fun ξ hξ ↦ hN₀ ξ (Or.inl (Or.inl hξ))
    let _ := strL
    obtain ⟨fHom, hfHom⟩ := homOfUnaryPredDiagram (fun _ m ↦ m) P₀ huniq fun d ↦ by
      have hd := hN₀ (toSent d) (Or.inl (Or.inr ⟨d, rfl⟩)); rwa [← hinst_eq] at hd
    have hpe : IsPositiveEmbedding fHom := hPC.isPositiveEmbedding_any hT_N₀ fHom
    have hφ_N₀ := hN₀ φ_sent (Or.inr rfl); rw [← hinst_eq] at hφ_N₀
    obtain ⟨zs_v, hφ_zv, hzv_P⟩ := (realize_unaryPredExSentence_iff P₀ _ _).mp hφ_N₀
    rw [MSBoundedFormula.realize_mapVars] at hφ_zv
    refine hnv ((isPositiveEmbedding_iff.mp hpe) φ hφ v ?_); rw [MSFormula.realize_iff]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) ?_
      (funext fun _ ↦ funext fun u ↦ by cases u)) hφ_zv
    funext s u; simpa using huniq s (v s u) _ _ (hzv_P s u) (hfHom s (v s u))
  have hnotfin := mt MSTheory.isSatisfiable_iff_isFinitelySatisfiable.mpr hunsat
  simp only [MSTheory.isFinitelySatisfiable_iff, not_forall] at hnotfin
  obtain ⟨F, hFsub, hFunsat⟩ := hnotfin
  let F_W : Finset L_P.MSSentence := F.filter (· ∈ Set.range toSent)
  choose wd hwd_eq using fun χ : ↥F_W ↦ (Finset.mem_filter.mp χ.2).2
  let d_v : AtomData L M := ⟨⟨Δ, v, ⊤⟩, .top, by simp⟩
  obtain ⟨Θ₀, ys₀, θ₀, idx₀, hθ₀_qf, hθ₀_M, hidx₀_eq, hdec₀⟩ :=
    bundle_atomData_list.{u, v, w, w₁, max u v w} (d_v :: F_W.attach.toList.map wd)
  let idx_v : ∀ ⦃r⦄, BVar Δ r → BVar Θ₀ r := idx₀ d_v (.head _)
  have hidx_v_eq : ∀ r (u : BVar Δ r), ys₀ r (idx_v u) = v r u := hidx₀_eq d_v (.head _)
  let θ_bd : L.MSBoundedFormula (BVar Δ) (Θ₀ ++ []) :=
    (θ₀.mapVars fun ⦃_⦄ x ↦ x.elim Empty.elim Sum.inr) ⊓
    MSBoundedFormula.listInf ((BVar.sigmaList Δ).map fun p ↦
      MSBoundedFormula.equal (.var (Sum.inl p.2))
        (.var (Sum.inr (BVar.inlAppend (idx_v p.2)))))
  have hθ_qfpp : MSBoundedFormula.IsQFPrimitivePositive θ_bd :=
    .inf (hθ₀_qf.mapVars _) (MSBoundedFormula.IsQFPrimitivePositive.listInf fun ξ hξ ↦ by
      rcases List.mem_map.mp hξ with ⟨_, _, rfl⟩; exact .equal _ _)
  have hθ_M : (θ_bd.exs Θ₀).Realize (M := M) v BVar.elimNil := by
    rw [MSBoundedFormula.realize_exs]
    refine ⟨ys₀, MSBoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · rw [MSBoundedFormula.realize_mapVars]
      exact Eq.mp (congrArg₂ θ₀.Realize (funext fun _ ↦ funext fun e ↦ e.elim) rfl) hθ₀_M
    · rw [MSBoundedFormula.realize_listInf]; intro ξ hξ
      rcases List.mem_map.mp hξ with ⟨⟨r, u⟩, _, rfl⟩
      rw [MSBoundedFormula.realize_equal]; simpa using (hidx_v_eq r u).symm
  refine ⟨Θ₀, θ_bd, hθ_qfpp, hθ_M, fun N strN hNT w xs hboth ↦ ?_⟩
  let _ := strN
  rw [BVar.eq_elimNil xs, MSBoundedFormula.realize_inf, MSBoundedFormula.realize_exs] at hboth
  rcases hboth with ⟨hw_φ, ⟨zs₀, hzs_bd⟩⟩
  rcases MSBoundedFormula.realize_inf.mp hzs_bd with ⟨hzs_θ₀, hzs_eqv⟩
  rw [MSBoundedFormula.realize_mapVars] at hzs_θ₀
  obtain ⟨hker₀, hmem₀⟩ := hdec₀ zs₀
    (Eq.mp (congrArg₂ θ₀.Realize (funext fun _ ↦ funext fun e ↦ e.elim) rfl) hzs_θ₀)
  let P_N : ∀ s, M s → Set (N s) := fun s m ↦
    { y : N s | ∃ u₀ : BVar Θ₀ s, ys₀ s u₀ = m ∧ zs₀ s u₀ = y }
  have hP_v : ∀ s (u : BVar Δ s), w s u ∈ P_N s (v s u) := fun s u ↦ by
    rw [MSBoundedFormula.realize_listInf] at hzs_eqv
    have heq := hzs_eqv _ (List.mem_map.mpr ⟨⟨s, u⟩, BVar.mem_sigmaList _, rfl⟩)
    rw [MSBoundedFormula.realize_equal] at heq
    exact ⟨idx_v u, hidx_v_eq s u, (by simpa using heq : w s u = zs₀ s (idx_v u)).symm⟩
  let instN_P : L_P.MSStructure N := withUnaryPredsStructure (L := L) P_N
  refine hFunsat (MSTheory.isSatisfiable_of_models (L := L_P) (M := N) fun χ hχF ↦ ?_)
  rcases hFsub hχF with ((⟨ξ, hξ, rfl⟩ | ⟨s, m, rfl⟩) | hW) | rfl
  · let _ := instN_P
    have _ : (LHom.sumInl : L →ᴸ L_P).IsExpansionOn N :=
      @instIsExpansionOnSumInl S L (unaryPredsOn M) N strN (unaryPredsStructure P_N)
    exact ((LHom.sumInl : L →ᴸ L_P).realize_onSentence ξ).mpr (hNT ξ hξ)
  · rintro y₂ y₁ ⟨u₁, hk₁, rfl⟩ ⟨u₂, hk₂, rfl⟩; exact hker₀ u₁ u₂ (hk₁.trans hk₂.symm)
  · have hχW : χ ∈ F_W := Finset.mem_filter.mpr ⟨hχF, hW⟩
    have hd_in : wd ⟨χ, hχW⟩ ∈ d_v :: F_W.attach.toList.map wd :=
      .tail _ (List.mem_map.mpr ⟨⟨χ, hχW⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    have hχ_eq : toSent (wd ⟨χ, hχW⟩) = χ := hwd_eq ⟨χ, hχW⟩
    rw [← hχ_eq]; dsimp only [toSent, atomDataToSent]
    exact (realize_unaryPredExSentence_iff P_N _ _).mpr
      ⟨fun r u ↦ zs₀ r (idx₀ _ hd_in u), hmem₀ _ hd_in, fun r u ↦
        ⟨idx₀ _ hd_in u, hidx₀_eq _ hd_in r u, rfl⟩⟩
  · rw [realize_unaryPredExSentence_iff]; refine ⟨w, ?_, hP_v⟩
    rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) ?_
      (funext fun _ ↦ funext fun u ↦ by cases u)) hw_φ
    funext r u; simp

/-- **Existence of Primitive Positive Denials (`\label{thm:pos-denials}`, Ben-Yaacov Lemma 1.26)**:
for any theory `T` (in particular, any negative theory `T.IsNegativeFragment`, allowing empty sort
carriers unconditionally), any positively closed model `M` of `T`, any finite sort context `Δ`, any
positive existential formula `φ : L.MSFormula (BVar Δ)`, and any valuation
`v : ∀ s, BVar Δ s → M s` with `¬ φ.Realize v`, there exists a primitive positive formula
`ψ : L.MSFormula (BVar Δ)` such that `ψ.Realize v` in `M` and `T ⊨ᵇ ∼(φ ⊓ ψ)`. -/
theorem exists_isPrimitivePositive_denial {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hPC : IsPositivelyClosedMod T M)
    {Δ : List S} {φ : L.MSFormula (BVar Δ)} (hφ : φ.IsPositiveExistential)
    {v : ∀ s, BVar Δ s → M s} (hnv : ¬ φ.Realize (M := M) v) :
    ∃ ψ : L.MSFormula (BVar Δ),
      MSBoundedFormula.IsPrimitivePositive ψ ∧ ψ.Realize (M := M) v ∧ (T ⊨ᵇ ∼(φ ⊓ ψ)) := by
  obtain ⟨Θ, θ, hθ_qfpp, hθ_M, hmod⟩ := exists_exs_isQFPrimitivePositive_denial hPC hφ hnv
  exact ⟨θ.exs Θ, MSBoundedFormula.IsPrimitivePositive.exs Θ hθ_qfpp.isPrimitivePositive,
    hθ_M, hmod⟩

/-- Universe-polymorphic mutual exclusion form of `exists_isPrimitivePositive_denial` across models
`N : S → Type w₂` of `T` in every universe `w₂`. -/
theorem IsPositivelyClosedMod.not_realize_and_denial {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hPC : IsPositivelyClosedMod T M)
    {Δ : List S} {φ : L.MSFormula (BVar Δ)} (hφ : φ.IsPositiveExistential)
    {v : ∀ s, BVar Δ s → M s} (hnv : ¬ φ.Realize (M := M) v) :
    ∃ ψ : L.MSFormula (BVar Δ),
      MSBoundedFormula.IsPrimitivePositive ψ ∧ ψ.Realize (M := M) v ∧ (T ⊨ᵇ ∼(φ ⊓ ψ)) ∧
      ∀ (N : S → Type w₂) [L.MSStructure N], N ⊨ T →
        ∀ (w : ∀ s, BVar Δ s → N s), ¬ (φ.Realize (M := N) w ∧ ψ.Realize (M := N) w) := by
  obtain ⟨ψ, hψ_pp, hψ_M, hmod⟩ := exists_isPrimitivePositive_denial hPC hφ hnv
  exact ⟨ψ, hψ_pp, hψ_M, hmod, fun N _ hNT w ⟨hw_φ, hw_ψ⟩ ↦
    MSTheory.ModelsBoundedFormula.realize hmod N hNT w BVar.elimNil
      (MSBoundedFormula.realize_inf.mpr ⟨hw_φ, hw_ψ⟩)⟩

/-! ### Irreducibility and the Joint Continuation Property (Ben-Yaacov Proposition 1.44) -/

/-- A multi-sorted theory `T : L.MSTheory` is *positively irreducible*
(`MSTheory.IsPositivelyIrreducible`, `\label{def:pos-irreducibility-jcp}(1)`) if whenever two
positive existential `L`-sentences `φ₁, φ₂` are each satisfiable with `T`, their conjunction
`φ₁ ⊓ φ₂` is satisfiable with `T`. -/
def MSTheory.IsPositivelyIrreducible (T : L.MSTheory) : Prop :=
  ∀ φ₁ φ₂ : L.MSSentence, φ₁.IsPositiveExistential → φ₂.IsPositiveExistential →
    (T ∪ {φ₁}).IsSatisfiable → (T ∪ {φ₂}).IsSatisfiable → (T ∪ {φ₁ ⊓ φ₂}).IsSatisfiable

/-- Definitional unfolding of `MSTheory.IsPositivelyIrreducible`. -/
lemma MSTheory.isPositivelyIrreducible_def (T : L.MSTheory) :
    MSTheory.IsPositivelyIrreducible T =
      (∀ φ₁ φ₂ : L.MSSentence, φ₁.IsPositiveExistential → φ₂.IsPositiveExistential →
        (T ∪ {φ₁}).IsSatisfiable → (T ∪ {φ₂}).IsSatisfiable →
        (T ∪ {φ₁ ⊓ φ₂}).IsSatisfiable) := propext Iff.rfl

/-- Characterization of `MSTheory.IsPositivelyIrreducible`. -/
@[grind =] lemma MSTheory.isPositivelyIrreducible_iff {T : L.MSTheory} :
    MSTheory.IsPositivelyIrreducible T ↔
      ∀ φ₁ φ₂ : L.MSSentence, φ₁.IsPositiveExistential → φ₂.IsPositiveExistential →
        (T ∪ {φ₁}).IsSatisfiable → (T ∪ {φ₂}).IsSatisfiable →
        (T ∪ {φ₁ ⊓ φ₂}).IsSatisfiable := Iff.rfl

private lemma not_modelsBoundedFormula_not_iff_isSatisfiable_union {T : L.MSTheory}
    (φ : L.MSSentence) : ¬ (T ⊨ᵇ ∼φ) ↔ (T ∪ {φ}).IsSatisfiable := by
  refine ⟨fun hnot ↦ ?_, fun ⟨M₀, inst₀, hM₀⟩ hmod ↦ ?_⟩
  · by_contra hunsat; apply hnot; intro M₀ inst₀ hM₀ v xs
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
    rw [hv, BVar.eq_elimNil xs]; intro hφ_M₀
    exact hunsat ⟨M₀, inst₀, fun ξ hξ ↦ hξ.elim (hM₀ ξ) fun h ↦ h ▸ hφ_M₀⟩
  · let _ := inst₀
    exact hmod M₀ (fun ξ hξ ↦ hM₀ ξ (Or.inl hξ)) (fun _ ↦ Empty.elim) BVar.elimNil
      (hM₀ φ (Or.inr rfl))

/-- Equivalence between positive-existential consistency irreducibility and prime-entailment
irreducibility over negative sentences (`\label{def:pos-irreducibility-jcp}(1)`). -/
theorem MSTheory.isPositivelyIrreducible_iff_or_modelsBoundedFormula {T : L.MSTheory} :
    MSTheory.IsPositivelyIrreducible T ↔
      ∀ σ₁ σ₂ : L.MSSentence,
        MSBoundedFormula.IsNegative σ₁ → MSBoundedFormula.IsNegative σ₂ →
        (T ⊨ᵇ (σ₁ ⊔ σ₂)) → (T ⊨ᵇ σ₁) ∨ (T ⊨ᵇ σ₂) := by
  refine ⟨fun hirr σ₁ σ₂ hσ₁ hσ₂ hsup ↦ ?_, fun hor φ₁ φ₂ hφ₁ hφ₂ hsat₁ hsat₂ ↦ ?_⟩
  · rw [MSBoundedFormula.isNegative_iff] at hσ₁ hσ₂
    rcases hσ₁ with ⟨φ₁, hφ₁, rfl⟩; rcases hσ₂ with ⟨φ₂, hφ₂, rfl⟩
    by_contra hnor; rw [not_or] at hnor
    obtain ⟨M₀, inst₀, hM₀⟩ := hirr φ₁ φ₂ hφ₁ hφ₂
      ((not_modelsBoundedFormula_not_iff_isSatisfiable_union φ₁).mp hnor.1)
      ((not_modelsBoundedFormula_not_iff_isSatisfiable_union φ₂).mp hnor.2)
    let _ := inst₀
    have h12 : M₀ ⊨ (φ₁ ⊓ φ₂) := hM₀ (φ₁ ⊓ φ₂) (Or.inr rfl)
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_inf] at h12
    have hdisj := hsup M₀ (fun ξ hξ ↦ hM₀ ξ (Or.inl hξ)) (fun _ ↦ Empty.elim) BVar.elimNil
    rw [MSBoundedFormula.realize_sup] at hdisj
    exact hdisj.elim (fun h1 ↦ h1 h12.1) (fun h2 ↦ h2 h12.2)
  · rw [← not_modelsBoundedFormula_not_iff_isSatisfiable_union]; intro hmod12
    have hsup : T ⊨ᵇ ((∼φ₁) ⊔ (∼φ₂)) := fun M₀ _ hT v xs ↦ by
      have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
      rw [hv, BVar.eq_elimNil xs, MSBoundedFormula.realize_sup]
      by_cases h1 : M₀ ⊨ φ₁
      · exact Or.inr fun h2 ↦ hmod12 M₀ hT (fun _ ↦ Empty.elim) BVar.elimNil
          (MSBoundedFormula.realize_inf.mpr ⟨h1, h2⟩)
      · exact Or.inl h1
    rcases hor (∼φ₁) (∼φ₂) (MSBoundedFormula.IsNegative.not_of_isPositiveExistential hφ₁)
        (MSBoundedFormula.IsNegative.not_of_isPositiveExistential hφ₂) hsup with h1 | h2
    · exact (not_modelsBoundedFormula_not_iff_isSatisfiable_union φ₁).mpr hsat₁ h1
    · exact (not_modelsBoundedFormula_not_iff_isSatisfiable_union φ₂).mpr hsat₂ h2

/-- A multi-sorted theory `T : L.MSTheory` has the *joint continuation property* (`JCP`,
`MSTheory.HasJointContinuation`, `\label{def:pos-irreducibility-jcp}(2)`) if every pair of models
`M₁, M₂` of `T` in `Type (max u v w)` admits `L`-homomorphisms `M₁ →[L] N` and `M₂ →[L] N` into a
common model `N` of `T` in `Type (max u v w)`. -/
def MSTheory.HasJointContinuation (T : L.MSTheory) : Prop :=
  ∀ (M₁ M₂ : S → Type (max u v w)) [L.MSStructure M₁] [L.MSStructure M₂],
    M₁ ⊨ T → M₂ ⊨ T →
    ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
      @MSTheory.Models S L N instN T ∧
      Nonempty (@Hom S L M₁ N _ instN) ∧
      Nonempty (@Hom S L M₂ N _ instN)

/-- Definitional unfolding of `MSTheory.HasJointContinuation`. -/
lemma MSTheory.hasJointContinuation_def (T : L.MSTheory) :
    MSTheory.HasJointContinuation T =
      (∀ (M₁ M₂ : S → Type (max u v w)) [L.MSStructure M₁] [L.MSStructure M₂],
        M₁ ⊨ T → M₂ ⊨ T →
        ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
          @MSTheory.Models S L N instN T ∧
          Nonempty (@Hom S L M₁ N _ instN) ∧
          Nonempty (@Hom S L M₂ N _ instN)) := propext Iff.rfl

/-- Characterization of `MSTheory.HasJointContinuation`. -/
@[grind =] lemma MSTheory.hasJointContinuation_iff {T : L.MSTheory} :
    MSTheory.HasJointContinuation T ↔
      ∀ (M₁ M₂ : S → Type (max u v w)) [L.MSStructure M₁] [L.MSStructure M₂],
        M₁ ⊨ T → M₂ ⊨ T →
        ∃ (N : S → Type (max u v w)) (instN : L.MSStructure N),
          @MSTheory.Models S L N instN T ∧
          Nonempty (@Hom S L M₁ N _ instN) ∧
          Nonempty (@Hom S L M₂ N _ instN) := Iff.rfl

/-- Every theory with the joint continuation property is positively irreducible
(`(2) ⇒ (1)` of `\label{thm:pos-irreducibility-jcp}`). -/
theorem MSTheory.HasJointContinuation.isPositivelyIrreducible {T : L.MSTheory}
    (hjcp : MSTheory.HasJointContinuation T) : MSTheory.IsPositivelyIrreducible T := by
  intro φ₁ φ₂ hφ₁ hφ₂ ⟨M₁, inst₁, hM₁⟩ ⟨M₂, inst₂, hM₂⟩
  let _ := inst₁; let _ := inst₂
  obtain ⟨N, instN, hNT, ⟨f₁⟩, ⟨f₂⟩⟩ :=
    hjcp M₁ M₂ (fun ξ hξ ↦ hM₁ ξ (Or.inl hξ)) (fun ξ hξ ↦ hM₂ ξ (Or.inl hξ))
  let _ := instN
  refine ⟨N, instN, fun ξ hξ ↦ hξ.elim (hNT ξ) fun h ↦ h ▸ ?_⟩
  rw [MSSentence.realize_iff, MSBoundedFormula.realize_inf]
  have push : ∀ {A : S → Type (max u v w)} [L.MSStructure A], (A →[L] N) → ∀ (φ : L.MSSentence),
      φ.IsPositiveExistential → A ⊨ φ → N ⊨ φ := fun f _ hφ hA ↦ by
    have hr := f.realize_of_isPositiveExistential hφ (fun _ ↦ Empty.elim) BVar.elimNil hA
    have hv : (fun s (a : Empty) ↦ f s (Empty.elim a)) = fun _ ↦ Empty.elim :=
      funext fun _ ↦ funext fun a ↦ a.elim
    rwa [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at hr
  exact ⟨push f₁ φ₁ hφ₁ (hM₁ φ₁ (Or.inr rfl)), push f₂ φ₂ hφ₂ (hM₂ φ₂ (Or.inr rfl))⟩

/-- **Universe-Polymorphic Joint Continuation from Positive Irreducibility**: for ANY positively
irreducible theory `T` and ANY models `M₁ : S → Type w₁` and `M₂ : S → Type w₂` of `T` in arbitrary
universes, there exist a model `K : S → Type (max u v w w₁ w₂)` of `T` and `L`-homomorphisms
`M₁ →[L] K` and `M₂ →[L] K`. -/
theorem MSTheory.IsPositivelyIrreducible.exists_joint_continuation {T : L.MSTheory}
    (hirr : MSTheory.IsPositivelyIrreducible T)
    (M₁ : S → Type w₁) (M₂ : S → Type w₂) [L.MSStructure M₁] [L.MSStructure M₂]
    (hM₁ : M₁ ⊨ T) (hM₂ : M₂ ⊨ T) :
    ∃ (K : S → Type (max u v w w₁ w₂)) (instK : L.MSStructure K),
      @MSTheory.Models S L K instK T ∧
      Nonempty (@Hom S L M₁ K _ instK) ∧
      Nonempty (@Hom S L M₂ K _ instK) := by
  classical
  let A : S → Type (max w₁ w₂) := fun s ↦ M₁ s ⊕ M₂ s
  let L_P := withUnaryPreds L A
  let toSent₁ : AtomData L M₁ → L_P.MSSentence := atomDataToSent fun _ m ↦ Sum.inl m
  let toSent₂ : AtomData L M₂ → L_P.MSSentence := atomDataToSent fun _ m ↦ Sum.inr m
  let Sigma_th : L_P.MSTheory := unaryPredBaseTh T ∪ Set.range toSent₁ ∪ Set.range toSent₂
  have hsat : Sigma_th.IsSatisfiable := by
    rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hFsub
    let F₁ : Finset L_P.MSSentence := F.filter (· ∈ Set.range toSent₁)
    let F₂ : Finset L_P.MSSentence := F.filter (· ∈ Set.range toSent₂)
    choose d₁ hd₁_eq using fun χ : ↥F₁ ↦ (Finset.mem_filter.mp χ.2).2
    choose d₂ hd₂_eq using fun χ : ↥F₂ ↦ (Finset.mem_filter.mp χ.2).2
    obtain ⟨Θ₁, ys₁, θ₁, idx₁, hθ₁_qf, hθ₁_M₁, hidx₁_eq, hdec₁⟩ :=
      bundle_atomData_list (F₁.attach.toList.map d₁)
    obtain ⟨Θ₂, ys₂, θ₂, idx₂, hθ₂_qf, hθ₂_M₂, hidx₂_eq, hdec₂⟩ :=
      bundle_atomData_list (F₂.attach.toList.map d₂)
    have hsat₁ : (T ∪ {θ₁.exs Θ₁}).IsSatisfiable :=
      MSTheory.isSatisfiable_of_models (M := M₁) fun ξ hξ ↦ hξ.elim (hM₁ ξ) fun h ↦
        h ▸ (MSBoundedFormula.realize_exs Θ₁ θ₁ _ BVar.elimNil).mpr ⟨ys₁, hθ₁_M₁⟩
    have hsat₂ : (T ∪ {θ₂.exs Θ₂}).IsSatisfiable :=
      MSTheory.isSatisfiable_of_models (M := M₂) fun ξ hξ ↦ hξ.elim (hM₂ ξ) fun h ↦
        h ▸ (MSBoundedFormula.realize_exs Θ₂ θ₂ _ BVar.elimNil).mpr ⟨ys₂, hθ₂_M₂⟩
    have hPE₁ :=
      MSBoundedFormula.IsPositiveExistential.exs Θ₁ hθ₁_qf.isPrimitivePositive.isPositiveExistential
    have hPE₂ :=
      MSBoundedFormula.IsPositiveExistential.exs Θ₂ hθ₂_qf.isPrimitivePositive.isPositiveExistential
    obtain ⟨N, instN, hN_mod⟩ := hirr (θ₁.exs Θ₁) (θ₂.exs Θ₂) hPE₁ hPE₂ hsat₁ hsat₂
    let _ := instN
    have hN_12 : N ⊨ ((θ₁.exs Θ₁) ⊓ (θ₂.exs Θ₂)) := hN_mod _ (Or.inr rfl)
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_inf,
      MSBoundedFormula.realize_exs, MSBoundedFormula.realize_exs] at hN_12
    obtain ⟨⟨zs₁, hzs₁⟩, ⟨zs₂, hzs₂⟩⟩ := hN_12
    obtain ⟨hker₁, hmem₁⟩ := hdec₁ zs₁ hzs₁; obtain ⟨hker₂, hmem₂⟩ := hdec₂ zs₂ hzs₂
    let P_N : ∀ s, A s → Set (N s) := fun s a ↦ match a with
      | Sum.inl m₁ => { y : N s | ∃ u₁ : BVar Θ₁ s, ys₁ s u₁ = m₁ ∧ zs₁ s u₁ = y }
      | Sum.inr m₂ => { y : N s | ∃ u₂ : BVar Θ₂ s, ys₂ s u₂ = m₂ ∧ zs₂ s u₂ = y }
    let instN_P : L_P.MSStructure N := withUnaryPredsStructure (L := L) P_N
    refine MSTheory.isSatisfiable_of_models (L := L_P) (M := N) fun χ hχF ↦ ?_
    rcases hFsub hχF with ((⟨ξ, hξ, rfl⟩ | ⟨s, a, rfl⟩) | hW₁) | hW₂
    · let _ := instN_P
      have _ : (LHom.sumInl : L →ᴸ L_P).IsExpansionOn N :=
        @instIsExpansionOnSumInl S L (unaryPredsOn A) N instN (unaryPredsStructure P_N)
      exact ((LHom.sumInl : L →ᴸ L_P).realize_onSentence ξ).mpr (hN_mod ξ (Or.inl hξ))
    · intro y₂ y₁ hy₁ hy₂
      cases a with
      | inl _ => rcases hy₁ with ⟨u₁, hk₁, rfl⟩; rcases hy₂ with ⟨v₁, hk₂, rfl⟩
                 exact hker₁ u₁ v₁ (hk₁.trans hk₂.symm)
      | inr _ => rcases hy₁ with ⟨u₂, hk₁, rfl⟩; rcases hy₂ with ⟨v₂, hk₂, rfl⟩
                 exact hker₂ u₂ v₂ (hk₁.trans hk₂.symm)
    · have hχ₁ : χ ∈ F₁ := Finset.mem_filter.mpr ⟨hχF, hW₁⟩
      have hd_in : d₁ ⟨χ, hχ₁⟩ ∈ F₁.attach.toList.map d₁ :=
        List.mem_map.mpr ⟨⟨χ, hχ₁⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hχ_eq : toSent₁ (d₁ ⟨χ, hχ₁⟩) = χ := hd₁_eq ⟨χ, hχ₁⟩
      rw [← hχ_eq]; dsimp only [toSent₁, atomDataToSent]
      exact (realize_unaryPredExSentence_iff P_N _ _).mpr
        ⟨fun r u ↦ zs₁ r (idx₁ _ hd_in u), hmem₁ _ hd_in, fun r u ↦
          ⟨idx₁ _ hd_in u, hidx₁_eq _ hd_in r u, rfl⟩⟩
    · have hχ₂ : χ ∈ F₂ := Finset.mem_filter.mpr ⟨hχF, hW₂⟩
      have hd_in : d₂ ⟨χ, hχ₂⟩ ∈ F₂.attach.toList.map d₂ :=
        List.mem_map.mpr ⟨⟨χ, hχ₂⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hχ_eq : toSent₂ (d₂ ⟨χ, hχ₂⟩) = χ := hd₂_eq ⟨χ, hχ₂⟩
      rw [← hχ_eq]; dsimp only [toSent₂, atomDataToSent]
      exact (realize_unaryPredExSentence_iff P_N _ _).mpr
        ⟨fun r u ↦ zs₂ r (idx₂ _ hd_in u), hmem₂ _ hd_in, fun r u ↦
          ⟨idx₂ _ hd_in u, hidx₂_eq _ hd_in r u, rfl⟩⟩
  obtain ⟨K, instK_P, hK⟩ := hsat
  let strK : L.MSStructure K := (LHom.sumInl : L →ᴸ L_P).reduct K
  let P_K := extractUnaryPredSet (L := L) instK_P
  obtain ⟨hTK, huniq, hinst_eq⟩ :=
    extract_reduct_and_uniq instK_P fun ξ hξ ↦ hK ξ (Or.inl (Or.inl hξ))
  let _ := strK
  obtain ⟨f₁, _⟩ := homOfUnaryPredDiagram (fun _ m ↦ (Sum.inl m : A _)) P_K
    (fun s m ↦ huniq s (Sum.inl m)) fun d ↦ by
      have hd := hK (toSent₁ d) (Or.inl (Or.inr ⟨d, rfl⟩)); rwa [← hinst_eq] at hd
  obtain ⟨f₂, _⟩ := homOfUnaryPredDiagram (fun _ m ↦ (Sum.inr m : A _)) P_K
    (fun s m ↦ huniq s (Sum.inr m)) fun d ↦ by
      have hd := hK (toSent₂ d) (Or.inr ⟨d, rfl⟩); rwa [← hinst_eq] at hd
  exact ⟨K, strK, hTK, ⟨f₁⟩, ⟨f₂⟩⟩

/-- **Equivalence of Positive Irreducibility and the Joint Continuation Property**: a multi-sorted
theory `T` (allowing empty sort carriers unconditionally) is positively irreducible if and only if
it has the joint continuation property. -/
theorem MSTheory.isPositivelyIrreducible_iff_hasJointContinuation {T : L.MSTheory} :
    MSTheory.IsPositivelyIrreducible T ↔ MSTheory.HasJointContinuation T :=
  ⟨fun hirr M₁ M₂ _ _ hM₁ hM₂ ↦ hirr.exists_joint_continuation M₁ M₂ hM₁ hM₂,
   MSTheory.HasJointContinuation.isPositivelyIrreducible⟩

/-- **Universe-Polymorphic Joint Continuation Elimination**: if `T.HasJointContinuation`, then any
models `M₁ : S → Type w₁` and `M₂ : S → Type w₂` of `T` in arbitrary universes map via
`L`-homomorphisms into a common model `N : S → Type (max u v w w₁ w₂)` of `T`. -/
theorem MSTheory.HasJointContinuation.elim_any {T : L.MSTheory}
    (hjcp : MSTheory.HasJointContinuation T)
    (M₁ : S → Type w₁) (M₂ : S → Type w₂) [L.MSStructure M₁] [L.MSStructure M₂]
    (hM₁ : M₁ ⊨ T) (hM₂ : M₂ ⊨ T) :
    ∃ (N : S → Type (max u v w w₁ w₂)) (instN : L.MSStructure N),
      @MSTheory.Models S L N instN T ∧
      Nonempty (@Hom S L M₁ N _ instN) ∧
      Nonempty (@Hom S L M₂ N _ instN) :=
  hjcp.isPositivelyIrreducible.exists_joint_continuation M₁ M₂ hM₁ hM₂

/-- **Positively Closed Models Realize `T_+` under Irreducibility**
(`\label{thm:pos-irreducibility-jcp}`, `(1) ⇒ (3)`): if `T` is positively irreducible, then every
positively closed model `M` of `T` (in any universe `w₁`) satisfies
`negativeTheory L M = positiveCounterpartNeg T`. -/
theorem MSTheory.IsPositivelyIrreducible.negativeTheory_eq_of_isPositivelyClosedMod
    {T : L.MSTheory} (hirr : MSTheory.IsPositivelyIrreducible T)
    {M : S → Type w₁} [L.MSStructure M] (hPC : IsPositivelyClosedMod T M) :
    negativeTheory L M = positiveCounterpartNeg T := by
  refine Subset.antisymm ?_ (positiveCounterpartNeg_subset_negativeTheory hPC.models)
  intro σ hσ
  obtain ⟨hneg, hM_neg⟩ := mem_negativeTheory_iff.mp hσ
  obtain ⟨φ, hφ_PE, rfl⟩ := MSBoundedFormula.isNegative_iff.mp hneg
  refine mem_positiveCounterpartNeg_iff.mpr
    ⟨MSBoundedFormula.IsNegative.not_of_isPositiveExistential hφ_PE, ?_⟩
  let φ_b : L.MSFormula (BVar []) := φ.relabelFree fun ⦃_⦄ e ↦ e.elim
  have hnv : ¬ φ_b.Realize (M := M) (fun _ u ↦ nomatch u) := fun hr ↦ by
    rw [MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree] at hr
    exact hM_neg (Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ)
      (funext fun _ ↦ funext fun e ↦ e.elim) rfl) hr)
  obtain ⟨ψ_b, hψ_pp, hψ_M, hden⟩ := exists_isPrimitivePositive_denial hPC
    (MSBoundedFormula.IsPositiveExistential.relabelFree _ hφ_PE) hnv
  let ψ : L.MSSentence := ψ_b.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ nomatch u) Sum.inr
  have hψ_PE : ψ.IsPositiveExistential :=
    MSBoundedFormula.IsPositiveExistential.mapVars _ hψ_pp.isPositiveExistential
  have hM_ψ : M ⊨ ψ := by
    rw [MSSentence.realize_iff]; dsimp only [ψ]; rw [MSBoundedFormula.realize_mapVars]
    exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ_b) (funext fun _ ↦ funext fun u ↦ nomatch u)
      (funext fun _ ↦ funext fun u ↦ by cases u)) hψ_M
  have hsup : T ⊨ᵇ ((∼φ) ⊔ (∼ψ)) := fun N _ hNT v xs ↦ by
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
    rw [hv, BVar.eq_elimNil xs, MSBoundedFormula.realize_sup]
    by_cases hN_φ : N ⊨ φ
    · refine Or.inr fun hN_ψ ↦ ?_
      have hN_φb : φ_b.Realize (M := N) (fun _ u ↦ nomatch u) := by
        rw [MSFormula.realize_iff]; dsimp only [φ_b]; rw [MSBoundedFormula.realize_relabelFree]
        exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ)
          (funext fun _ ↦ funext fun e ↦ e.elim) rfl) hN_φ
      have hN_ψb : ψ_b.Realize (M := N) (fun _ u ↦ nomatch u) := by
        dsimp only [ψ] at hN_ψ; rw [MSBoundedFormula.realize_mapVars] at hN_ψ
        exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ_b)
          (funext fun _ ↦ funext fun u ↦ nomatch u)
          (funext fun _ ↦ funext fun u ↦ by cases u)) hN_ψ
      exact MSTheory.ModelsBoundedFormula.realize hden N hNT (fun _ u ↦ nomatch u) BVar.elimNil
        (MSBoundedFormula.realize_inf.mpr ⟨hN_φb, hN_ψb⟩)
    · exact Or.inl hN_φ
  rcases (MSTheory.isPositivelyIrreducible_iff_or_modelsBoundedFormula.mp hirr)
      (∼φ) (∼ψ) (MSBoundedFormula.IsNegative.not_of_isPositiveExistential hφ_PE)
      (MSBoundedFormula.IsNegative.not_of_isPositiveExistential hψ_PE) hsup with hmod_φ | hmod_ψ
  · exact hmod_φ
  · exact False.elim
      (MSTheory.ModelsBoundedFormula.realize hmod_ψ M hPC.models (fun _ ↦ Empty.elim)
        BVar.elimNil hM_ψ)

/-- If a model `M` satisfies `negativeTheory L M = positiveCounterpartNeg T`, then `T` is
positively irreducible (hence has JCP). -/
theorem MSTheory.isPositivelyIrreducible_of_negativeTheory_eq {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] (hEq : negativeTheory L M = positiveCounterpartNeg T) :
    MSTheory.IsPositivelyIrreducible T := by
  rw [MSTheory.isPositivelyIrreducible_iff_or_modelsBoundedFormula]
  intro σ₁ σ₂ hσ₁ hσ₂ hsup
  by_contra hnor; rw [not_or] at hnor
  have hn₁ : σ₁ ∉ negativeTheory L M :=
    fun h ↦ hnor.1 (mem_positiveCounterpartNeg_iff.mp (hEq ▸ h)).2
  have hn₂ : σ₂ ∉ negativeTheory L M :=
    fun h ↦ hnor.2 (mem_positiveCounterpartNeg_iff.mp (hEq ▸ h)).2
  rw [MSBoundedFormula.isNegative_iff] at hσ₁ hσ₂
  rcases hσ₁ with ⟨φ₁, hφ₁, rfl⟩; rcases hσ₂ with ⟨φ₂, hφ₂, rfl⟩
  have hM₁ : M ⊨ φ₁ := by_contra fun h ↦ hn₁ (mem_negativeTheory_iff.mpr
    ⟨MSBoundedFormula.IsNegative.not_of_isPositiveExistential hφ₁, h⟩)
  have hM₂ : M ⊨ φ₂ := by_contra fun h ↦ hn₂ (mem_negativeTheory_iff.mpr
    ⟨MSBoundedFormula.IsNegative.not_of_isPositiveExistential hφ₂, h⟩)
  have hneg12 : (∼(φ₁ ⊓ φ₂)) ∈ positiveCounterpartNeg T :=
    mem_positiveCounterpartNeg_iff.mpr
      ⟨MSBoundedFormula.IsNegative.not_of_isPositiveExistential (.inf hφ₁ hφ₂),
        fun N _ hNT v xs ↦ by
          have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
          rw [hv, BVar.eq_elimNil xs]; intro h12; rw [MSBoundedFormula.realize_inf] at h12
          have hd := hsup N hNT (fun _ ↦ Empty.elim) BVar.elimNil
          rw [MSBoundedFormula.realize_sup] at hd
          exact hd.elim (fun h1 ↦ h1 h12.1) (fun h2 ↦ h2 h12.2)⟩
  have hM12 : M ⊨ ∼(φ₁ ⊓ φ₂) := (mem_negativeTheory_iff.mp (hEq.symm ▸ hneg12)).2
  rw [MSSentence.realize_not, MSSentence.realize_iff] at hM12
  exact hM12 (MSBoundedFormula.realize_inf.mpr ⟨hM₁, hM₂⟩)

/-- **Characterization of Irreducibility via Minimal Negative Theory** for a satisfiable theory in
`IsUniversalFragment` (in particular, any satisfiable negative theory): `T` is positively
irreducible if and only if there exists a model `M : S → Type (max u v w)` of `T` with
`negativeTheory L M = positiveCounterpartNeg T`. -/
theorem MSTheory.isPositivelyIrreducible_iff_exists_negativeTheory_eq {T : L.MSTheory}
    (hT : MSTheory.IsUniversalFragment T) (hsat : T.IsSatisfiable) :
    MSTheory.IsPositivelyIrreducible T ↔
      ∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
        @MSTheory.Models S L M instM T ∧
        @negativeTheory S L M instM = positiveCounterpartNeg T := by
  refine ⟨fun hirr ↦ ?_, fun ⟨M, instM, _, hEq⟩ ↦
    @MSTheory.isPositivelyIrreducible_of_negativeTheory_eq S L T M instM hEq⟩
  obtain ⟨M₀, inst₀, hM₀⟩ := hsat; let _ := inst₀
  obtain ⟨M, instM, _, hPC⟩ := exists_hom_isPositivelyClosedMod_of_isUniversalFragment hT M₀ hM₀
  let _ := instM
  exact ⟨M, instM, hPC.models, hirr.negativeTheory_eq_of_isPositivelyClosedMod hPC⟩

/-- **Three-Way Equivalence of Irreducibility, JCP, and Minimal Negative Theory**
(`\label{thm:pos-irreducibility-jcp}`, Ben-Yaacov Proposition 1.44): for any satisfiable negative
multi-sorted theory `T : L.MSTheory` (allowing empty sort carriers unconditionally), the following
are equivalent:
1. `T.IsPositivelyIrreducible`,
2. `T.HasJointContinuation`,
3. `∃ M : S → Type (max u v w)` modeling `T` with
   `negativeTheory L M = positiveCounterpartNeg T`. -/
theorem MSTheory.isPositivelyIrreducible_tfae {T : L.MSTheory}
    (hT : MSTheory.IsNegativeFragment T) (hsat : T.IsSatisfiable) :
    List.TFAE
      [MSTheory.IsPositivelyIrreducible T,
       MSTheory.HasJointContinuation T,
       ∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
         @MSTheory.Models S L M instM T ∧
         @negativeTheory S L M instM = positiveCounterpartNeg T] := by
  tfae_have 1 ↔ 2 := MSTheory.isPositivelyIrreducible_iff_hasJointContinuation
  tfae_have 1 ↔ 3 :=
    MSTheory.isPositivelyIrreducible_iff_exists_negativeTheory_eq hT.isUniversalFragment hsat
  tfae_finish

end PaperLib.FirstOrder.MSLanguage

end ClosednessDenialsAndJCP

section ClosednessWitnesses

universe u v w

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

@[instance_reducible] private def instBinRelUnivClosed (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{max u v w} ℕ) :=
  ⟨fun fn _ ↦ fn.elim, fun _ ↦ Set.univ⟩

/-- Positive witness for `MSTheory.HasJointContinuation` (and `MSTheory.IsPositivelyIrreducible`):
the empty theory over `binaryRelLang (ULift ℕ)` is a satisfiable negative theory with the joint
continuation property (via the terminal full-relation model). -/
theorem exists_hasJointContinuation :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      MSTheory.IsNegativeFragment T ∧ T.IsSatisfiable ∧ MSTheory.HasJointContinuation T ∧
      MSTheory.IsPositivelyIrreducible T := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let N₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  let instN : L₀.MSStructure N₀ := instBinRelUnivClosed S₀
  have hsat : (∅ : L₀.MSTheory).IsSatisfiable := ⟨N₀, instN, fun _ h ↦ False.elim h⟩
  have hjcp : MSTheory.HasJointContinuation (∅ : L₀.MSTheory) := fun _ _ _ _ _ _ ↦
    ⟨N₀, instN, fun _ h ↦ False.elim h,
      ⟨⟨fun _ _ ↦ ULift.up 0, fun fn _ ↦ fn.elim, fun _ _ _ ↦ trivial⟩⟩,
      ⟨⟨fun _ _ ↦ ULift.up 0, fun fn _ ↦ fn.elim, fun _ _ _ ↦ trivial⟩⟩⟩
  exact ⟨S₀, nontrivial_ulift_nat, L₀, ∅, MSTheory.isNegativeFragment_empty, hsat, hjcp,
    hjcp.isPositivelyIrreducible⟩

/-- Negative witness for `MSTheory.IsPositivelyIrreducible` and `MSTheory.HasJointContinuation`:
over `binaryRelLang (ULift ℕ)`, the satisfiable negative theory asserting that the self-loop cannot
simultaneously hold on sort `0` and on sort `1` fails both positive irreducibility and the joint
continuation property. -/
theorem exists_not_isPositivelyIrreducible :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      MSTheory.IsNegativeFragment T ∧ T.IsSatisfiable ∧ ¬ MSTheory.IsPositivelyIrreducible T ∧
      ¬ MSTheory.HasJointContinuation T := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let s₀ : S₀ := ULift.up 0; let s₁ : S₀ := ULift.up 1
  let R₀ : L₀.Relations 2 (fun _ ↦ s₀) := ULift.up (PLift.up rfl)
  let R₁ : L₀.Relations 2 (fun _ ↦ s₁) := ULift.up (PLift.up rfl)
  let φ₀ : L₀.MSSentence := (MSBoundedFormula.rel R₀ fun _ ↦ .var (Sum.inr .zero)).ex s₀
  let φ₁ : L₀.MSSentence := (MSBoundedFormula.rel R₁ fun _ ↦ .var (Sum.inr .zero)).ex s₁
  let T₀ : L₀.MSTheory := {∼(φ₀ ⊓ φ₁)}
  have hφ₀_PE : φ₀.IsPositiveExistential := .ex s₀ (.rel R₀ _)
  have hφ₁_PE : φ₁.IsPositiveExistential := .ex s₁ (.rel R₁ _)
  have hneg : MSTheory.IsNegativeFragment T₀ := fun _ h ↦ by
    rw [Set.mem_singleton_iff] at h; subst h
    exact MSBoundedFormula.IsNegative.not_of_isPositiveExistential (.inf hφ₀_PE hφ₁_PE)
  let M_only : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  let instOf : S₀ → L₀.MSStructure M_only :=
    fun s ↦ ⟨fun fn _ ↦ fn.elim, fun {n σ} _ ↦ { _xs | n = 2 ∧ ∀ i, σ i = s }⟩
  have h0_T : @MSTheory.Models S₀ L₀ M_only (instOf s₀) T₀ := by
    intro ξ hξ; rw [Set.mem_singleton_iff] at hξ; subst hξ; let _ := instOf s₀
    rintro hboth; rcases MSBoundedFormula.realize_ex.mp (MSBoundedFormula.realize_inf.mp hboth).2
      with ⟨_, ha⟩
    rw [MSBoundedFormula.realize_rel] at ha; exact Nat.one_ne_zero (ULift.up.inj (ha.2 0))
  have h1_T : @MSTheory.Models S₀ L₀ M_only (instOf s₁) T₀ := by
    intro ξ hξ; rw [Set.mem_singleton_iff] at hξ; subst hξ; let _ := instOf s₁
    rintro hboth; rcases MSBoundedFormula.realize_ex.mp (MSBoundedFormula.realize_inf.mp hboth).1
      with ⟨_, ha⟩
    rw [MSBoundedFormula.realize_rel] at ha; exact Nat.zero_ne_one (ULift.up.inj (ha.2 0))
  have hsat0 : (T₀ ∪ {φ₀}).IsSatisfiable :=
    ⟨M_only, instOf s₀, fun ξ hξ ↦ hξ.elim (h0_T ξ) fun h ↦ by
      subst h; let _ := instOf s₀
      refine MSBoundedFormula.realize_ex.mpr ⟨ULift.up 0, ?_⟩
      rw [MSBoundedFormula.realize_rel]; exact ⟨rfl, fun _ ↦ rfl⟩⟩
  have hsat1 : (T₀ ∪ {φ₁}).IsSatisfiable :=
    ⟨M_only, instOf s₁, fun ξ hξ ↦ hξ.elim (h1_T ξ) fun h ↦ by
      subst h; let _ := instOf s₁
      refine MSBoundedFormula.realize_ex.mpr ⟨ULift.up 0, ?_⟩
      rw [MSBoundedFormula.realize_rel]; exact ⟨rfl, fun _ ↦ rfl⟩⟩
  have hnirr : ¬ MSTheory.IsPositivelyIrreducible T₀ := fun hirr ↦ by
    obtain ⟨N, instN, hN⟩ := hirr φ₀ φ₁ hφ₀_PE hφ₁_PE hsat0 hsat1; let _ := instN
    exact hN (∼(φ₀ ⊓ φ₁)) (Or.inl rfl) (hN (φ₀ ⊓ φ₁) (Or.inr rfl))
  exact ⟨S₀, nontrivial_ulift_nat, L₀, T₀, hneg, ⟨M_only, instOf s₀, h0_T⟩, hnirr,
    fun hjcp ↦ hnirr hjcp.isPositivelyIrreducible⟩

end PaperLib.FirstOrder.MSLanguage

end ClosednessWitnesses
