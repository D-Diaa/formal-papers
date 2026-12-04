module

public import PaperLib.ModelTheory.MultiSorted.Diagram
public import PaperLib.ModelTheory.MultiSorted.Preservation

import PaperLib.ModelTheory.MultiSorted.Closure
import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation

/-!
# Multi-Sorted Positive Logic Syntax, Diagrams, Positive Embeddings, and Positive Closedness

This module establishes the syntactic and foundational semantic apparatus of multi-sorted positive
model theory over an arbitrary sort type `S : Type w` (allowing empty sort carriers wherever not
explicitly excluded):

1. **Syntactic fragments and normal forms**: quantifier-free primitive positive
   (`MSBoundedFormula.IsQFPrimitivePositive`), quantifier-free positive
   (`MSBoundedFormula.IsQFPositive`), primitive positive (`MSBoundedFormula.IsPrimitivePositive`),
   negative (`MSBoundedFormula.IsNegative`), and primitive negative
   (`MSBoundedFormula.IsPrimitiveNegative`) bounded formulas, extending
   `FirstOrder.MSLanguage.MSBoundedFormula.IsPositiveExistential` from
   `PaperLib.ModelTheory.MultiSorted.Basic`, together with closure under variable maps, language
   morphisms, constant-variable bijections, and semantic normal-form reductions.
2. **Atomic (positive) diagram**: `atomicDiagram L A` and the canonical bijection
   `homEquivModelsAtomicDiagram` between `L`-homomorphisms `A →[L] N` and constant expansions of
   `N` modeling `atomicDiagram L A`.
3. **Positive embeddings, positive substructures, negative theories, and positively closed models**:
   `IsPositiveEmbedding`, `IsPositiveSubstructure`, `negativeTheory`, `positiveCounterpart`, and
   `IsPositivelyClosedMod`, with universe-polymorphic reflection via Downward Löwenheim-Skolem and
   nontrivial multi-sorted witnesses.

## Main declarations

- `PaperLib.FirstOrder.MSLanguage.MSBoundedFormula.IsQFPrimitivePositive`,
  `PaperLib.FirstOrder.MSLanguage.MSBoundedFormula.IsQFPositive`,
  `PaperLib.FirstOrder.MSLanguage.MSBoundedFormula.IsPrimitivePositive`,
  `PaperLib.FirstOrder.MSLanguage.MSBoundedFormula.IsNegative`,
  `PaperLib.FirstOrder.MSLanguage.MSBoundedFormula.IsPrimitiveNegative`: positive and negative
  formula fragments with functoriality and invariance APIs.
- Normal forms in `PaperLib.FirstOrder.MSLanguage.MSBoundedFormula`:
  `IsPrimitivePositive.exists_equiv_exs_qf`,
  `IsPositiveExistential.exists_equiv_listSup_isPrimitivePositive`,
  `IsPositiveExistential.exists_equiv_exs_isQFPositive`, and
  `IsNegative.exists_equiv_listInf_isPrimitiveNegative`.
- `PaperLib.FirstOrder.MSLanguage.atomicDiagram`,
  `PaperLib.FirstOrder.MSLanguage.Hom.models_atomicDiagram`,
  `PaperLib.FirstOrder.MSLanguage.homOfModelsAtomicDiagram`,
  `PaperLib.FirstOrder.MSLanguage.homEquivModelsAtomicDiagram`: atomic diagram and homomorphism
  correspondence.
- `PaperLib.FirstOrder.MSLanguage.IsPositiveEmbedding`,
  `PaperLib.FirstOrder.MSLanguage.IsPositiveSubstructure`,
  `PaperLib.FirstOrder.MSLanguage.negativeTheory`,
  `PaperLib.FirstOrder.MSLanguage.positiveCounterpart`,
  `PaperLib.FirstOrder.MSLanguage.IsPositivelyClosedMod`: positive embeddings, positive
  substructures, negative theories, positive counterparts, and positively closed models.

## References

- I. Ben-Yaacov, *Positive Model Theory and Compact Abstract Theories*, Journal of Mathematical
  Logic 3 (2003), no. 1, 85–118, doi:10.1142/S0219061303000212.
- I. Ben-Yaacov and B. Poizat, *Fondements de la logique positive*, Journal of Symbolic Logic 72
  (2007), no. 4, 1141–1162, doi:10.2178/jsl/1203350777.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42, Cambridge
  University Press, 1993, doi:10.1017/CBO9780511551574.
-/

public section

section PositiveSyntacticFragments

universe u v u' v' w w₁ z₁ z₂

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
  {α : S → Type z₁} {β : S → Type z₂}

namespace MSBoundedFormula

open _root_.FirstOrder.MSLanguage.MSBoundedFormula

/-- Quantifier-free primitive positive bounded formulas, built from `⊥`, `⊤`, atoms, and `⊓`. -/
inductive IsQFPrimitivePositive : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | bot {Γ : List S} : IsQFPrimitivePositive (⊥ : L.MSBoundedFormula α Γ)
  | top {Γ : List S} : IsQFPrimitivePositive (⊤ : L.MSBoundedFormula α Γ)
  | equal {Γ : List S} {s : S} (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
      IsQFPrimitivePositive (equal t₁ t₂)
  | rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) : IsQFPrimitivePositive (rel R ts)
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : IsQFPrimitivePositive φ₁) (h₂ : IsQFPrimitivePositive φ₂) :
      IsQFPrimitivePositive (φ₁ ⊓ φ₂)

/-- Quantifier-free positive bounded formulas, built from `⊥`, `⊤`, atoms, `⊓`, and `⊔`. -/
inductive IsQFPositive : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | bot {Γ : List S} : IsQFPositive (⊥ : L.MSBoundedFormula α Γ)
  | top {Γ : List S} : IsQFPositive (⊤ : L.MSBoundedFormula α Γ)
  | equal {Γ : List S} {s : S} (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
      IsQFPositive (equal t₁ t₂)
  | rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) : IsQFPositive (rel R ts)
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : IsQFPositive φ₁) (h₂ : IsQFPositive φ₂) : IsQFPositive (φ₁ ⊓ φ₂)
  | sup {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : IsQFPositive φ₁) (h₂ : IsQFPositive φ₂) : IsQFPositive (φ₁ ⊔ φ₂)

/-- Primitive positive bounded formulas, built from `⊥`, `⊤`, atoms, `⊓`, and sorted `∃`. -/
inductive IsPrimitivePositive : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  | bot {Γ : List S} : IsPrimitivePositive (⊥ : L.MSBoundedFormula α Γ)
  | top {Γ : List S} : IsPrimitivePositive (⊤ : L.MSBoundedFormula α Γ)
  | equal {Γ : List S} {s : S} (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
      IsPrimitivePositive (equal t₁ t₂)
  | rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) : IsPrimitivePositive (rel R ts)
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : IsPrimitivePositive φ₁) (h₂ : IsPrimitivePositive φ₂) :
      IsPrimitivePositive (φ₁ ⊓ φ₂)
  | ex {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : IsPrimitivePositive φ) : IsPrimitivePositive (φ.ex s)

/-- Negative bounded formulas: syntactic negations `∼ψ` of positive existential formulas. -/
def IsNegative {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsPositiveExistential ∧ φ = ∼ψ

lemma isNegative_def {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    IsNegative φ = (∃ ψ : L.MSBoundedFormula α Γ, ψ.IsPositiveExistential ∧ φ = ∼ψ) :=
  propext Iff.rfl

@[grind =] lemma isNegative_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    IsNegative φ ↔ ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsPositiveExistential ∧ φ = ∼ψ := Iff.rfl

/-- Primitive negative bounded formulas: syntactic negations `∼ψ` of primitive positive formulas. -/
def IsPrimitiveNegative {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  ∃ ψ : L.MSBoundedFormula α Γ, IsPrimitivePositive ψ ∧ φ = ∼ψ

lemma isPrimitiveNegative_def {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    IsPrimitiveNegative φ = (∃ ψ : L.MSBoundedFormula α Γ, IsPrimitivePositive ψ ∧ φ = ∼ψ) :=
  propext Iff.rfl

@[grind =] lemma isPrimitiveNegative_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    IsPrimitiveNegative φ ↔ ∃ ψ : L.MSBoundedFormula α Γ, IsPrimitivePositive ψ ∧ φ = ∼ψ := Iff.rfl

/-- Every quantifier-free primitive positive bounded formula is quantifier-free. -/
theorem IsQFPrimitivePositive.isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsQFPrimitivePositive φ) : φ.IsQF := by
  induction h with
  | bot | top | equal _ _ | rel _ _ => rfl
  | inf _ _ ih₁ ih₂ => simp only [isQF_iff, isQFBool_inf, Bool.and_eq_true]; exact ⟨ih₁, ih₂⟩

/-- Every quantifier-free primitive positive bounded formula is quantifier-free positive. -/
theorem IsQFPrimitivePositive.isQFPositive {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsQFPrimitivePositive φ) : IsQFPositive φ := by
  induction h with
  | bot => exact .bot | top => exact .top
  | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- Every quantifier-free primitive positive bounded formula is primitive positive. -/
theorem IsQFPrimitivePositive.isPrimitivePositive {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsQFPrimitivePositive φ) : IsPrimitivePositive φ := by
  induction h with
  | bot => exact .bot | top => exact .top
  | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- Every quantifier-free primitive positive bounded formula is primitive positive. -/
theorem IsPrimitivePositive.of_isQFPrimitivePositive {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsQFPrimitivePositive φ) : IsPrimitivePositive φ := h.isPrimitivePositive

/-- Every quantifier-free positive bounded formula is quantifier-free. -/
theorem IsQFPositive.isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : IsQFPositive φ) :
    φ.IsQF := by
  induction h with
  | bot | top | equal _ _ | rel _ _ => rfl
  | inf _ _ ih₁ ih₂ => simp only [isQF_iff, isQFBool_inf, Bool.and_eq_true]; exact ⟨ih₁, ih₂⟩
  | sup _ _ ih₁ ih₂ => simp only [isQF_iff, isQFBool_sup, Bool.and_eq_true]; exact ⟨ih₁, ih₂⟩

/-- Every quantifier-free positive bounded formula is positive existential. -/
theorem IsQFPositive.isPositiveExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsQFPositive φ) : φ.IsPositiveExistential := by
  induction h with
  | bot => exact .bot | top => exact .top
  | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

/-- Every primitive positive bounded formula is positive existential. -/
theorem IsPrimitivePositive.isPositiveExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsPrimitivePositive φ) : φ.IsPositiveExistential := by
  induction h with
  | bot => exact .bot | top => exact .top
  | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | ex s _ ih => exact .ex s ih

/-- Every primitive negative bounded formula is negative. -/
theorem IsPrimitiveNegative.isNegative {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : IsPrimitiveNegative φ) : IsNegative φ :=
  let ⟨ψ, hψ, hφ⟩ := h; ⟨ψ, hψ.isPositiveExistential, hφ⟩

/-- Negating a positive existential formula yields a negative formula. -/
lemma IsNegative.not_of_isPositiveExistential {Γ : List S} {ψ : L.MSBoundedFormula α Γ}
    (hψ : ψ.IsPositiveExistential) : IsNegative (∼ψ) := ⟨ψ, hψ, rfl⟩

/-- Negating a primitive positive formula yields a primitive negative formula. -/
lemma IsPrimitiveNegative.not_of_isPrimitivePositive {Γ : List S} {ψ : L.MSBoundedFormula α Γ}
    (hψ : IsPrimitivePositive ψ) : IsPrimitiveNegative (∼ψ) := ⟨ψ, hψ, rfl⟩

/-- Finite list conjunctions of quantifier-free primitive positive formulas remain so. -/
theorem IsQFPrimitivePositive.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, IsQFPrimitivePositive ψ) : IsQFPrimitivePositive (listInf l) := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite list conjunctions of quantifier-free positive formulas are quantifier-free positive. -/
theorem IsQFPositive.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, IsQFPositive ψ) : IsQFPositive (listInf l) := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite list disjunctions of quantifier-free positive formulas are quantifier-free positive. -/
theorem IsQFPositive.listSup {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, IsQFPositive ψ) : IsQFPositive (listSup l) := by
  induction l with
  | nil => exact .bot
  | cons ψ l ih => exact .sup (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite list conjunctions of primitive positive formulas are primitive positive. -/
theorem IsPrimitivePositive.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, IsPrimitivePositive ψ) : IsPrimitivePositive (listInf l) := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Iterated existential quantification `exs Δ` preserves `IsPrimitivePositive`. -/
theorem IsPrimitivePositive.exs :
    ∀ (Δ : List S) {Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)},
      IsPrimitivePositive φ → IsPrimitivePositive (φ.exs Δ)
  | [], _, _, hφ => hφ
  | s :: Δ, _, _, hφ => exs Δ (.ex s hφ)

/-- Finite list conjunctions of positive existential formulas are positive existential. -/
theorem IsPositiveExistential.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsPositiveExistential) : (listInf l).IsPositiveExistential := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite list disjunctions of positive existential formulas are positive existential. -/
theorem IsPositiveExistential.listSup {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsPositiveExistential) : (listSup l).IsPositiveExistential := by
  induction l with
  | nil => exact .bot
  | cons ψ l ih => exact .sup (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Iterated existential quantification `exs Δ` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.exs :
    ∀ (Δ : List S) {Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)},
      φ.IsPositiveExistential → (φ.exs Δ).IsPositiveExistential
  | [], _, _, hφ => hφ
  | s :: Δ, _, _, hφ => exs Δ (.ex s hφ)

/-- Variable reindexing `mapVars` preserves `IsQFPrimitivePositive`. -/
lemma IsQFPrimitivePositive.mapVars {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L.MSBoundedFormula α Γ} (hφ : IsQFPrimitivePositive φ) :
    IsQFPrimitivePositive (φ.mapVars g) := by
  induction hφ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel R _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- Variable reindexing `mapVars` preserves `IsQFPositive`. -/
lemma IsQFPositive.mapVars {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L.MSBoundedFormula α Γ} (hφ : IsQFPositive φ) :
    IsQFPositive (φ.mapVars g) := by
  induction hφ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel R _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

/-- Variable reindexing `mapVars` preserves `IsPrimitivePositive`. -/
lemma IsPrimitivePositive.mapVars {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L.MSBoundedFormula α Γ} (hφ : IsPrimitivePositive φ) :
    IsPrimitivePositive (φ.mapVars g) := by
  induction hφ generalizing Δ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel R _
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ g) (ih₂ g)
  | ex s _ ih => exact .ex s (ih (BVar.liftVarMap g))

/-- Free-variable relabeling `relabelFree` preserves `IsPrimitivePositive`. -/
lemma IsPrimitivePositive.relabelFree {Γ : List S} (g : ∀ ⦃s⦄, α s → β s)
    {φ : L.MSBoundedFormula α Γ} (hφ : IsPrimitivePositive φ) :
    IsPrimitivePositive (φ.relabelFree g) := hφ.mapVars _

/-- Variable reindexing `mapVars` preserves `IsPositiveExistential`. -/
lemma IsPositiveExistential.mapVars {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    (φ.mapVars g).IsPositiveExistential := by
  induction hφ generalizing Δ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel R _
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ g) (ih₂ g)
  | sup _ _ ih₁ ih₂ => exact .sup (ih₁ g) (ih₂ g)
  | ex s _ ih => exact .ex s (ih (BVar.liftVarMap g))

/-- Free-variable relabeling `relabelFree` preserves `IsPositiveExistential`. -/
lemma IsPositiveExistential.relabelFree {Γ : List S} (g : ∀ ⦃s⦄, α s → β s)
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    (φ.relabelFree g).IsPositiveExistential := IsPositiveExistential.mapVars _ hφ

/-- Every positive existential formula factors through `BVar Δ` via `relabelFree`. -/
lemma IsPositiveExistential.exists_bvar_relabelFree {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    ∃ (Δ : List S) (g : ∀ ⦃r⦄, BVar Δ r → α r) (ψ : L.MSBoundedFormula (BVar Δ) Γ),
      ψ.IsPositiveExistential ∧ φ = ψ.relabelFree g := by
  induction hφ with
  | bot => exact ⟨[], fun ⦃_⦄ u ↦ BVar.elimNil u, ⊥, .bot, rfl⟩
  | top => exact ⟨[], fun ⦃_⦄ u ↦ BVar.elimNil u, ⊤, .top, rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨Δ₁, g₁, t₁₀, rfl⟩ := MSTerm.exists_bvar_relabel t₁
    obtain ⟨Δ₂, g₂, t₂₀, rfl⟩ := MSTerm.exists_bvar_relabel t₂
    refine ⟨Δ₁ ++ Δ₂, fun ⦃r⦄ u ↦ BVar.appendVals g₁ g₂ r u,
      equal (t₁₀.relabel (fun ⦃_⦄ ↦ Sum.map BVar.inlAppend id))
        (t₂₀.relabel (fun ⦃_⦄ ↦ Sum.map (BVar.inrAppend Δ₁) id)), .equal _ _, ?_⟩
    simp only [relabelFree_equal, MSTerm.relabel_relabel]
    exact congrArg₂ equal
      (by congr 1; funext r x; cases x <;> simp) (by congr 1; funext r x; cases x <;> simp)
  | @rel _ n σ R ts =>
    obtain ⟨Δ, g, ts₀, hts₀⟩ :=
      MSTerm.exists_bvar_relabel_tuple n σ ts fun i ↦ MSTerm.exists_bvar_relabel (ts i)
    refine ⟨Δ, fun ⦃r⦄ u ↦ g r u, rel R ts₀, .rel R ts₀, ?_⟩
    simp only [relabelFree_rel]; exact congrArg (rel R) (funext hts₀)
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, ψ₁, hψ₁, rfl⟩ := ih₁; obtain ⟨Δ₂, g₂, ψ₂, hψ₂, rfl⟩ := ih₂
    let gCat : ∀ ⦃r⦄, BVar (Δ₁ ++ Δ₂) r → α r :=
      fun ⦃r⦄ u ↦ BVar.appendVals (fun s w ↦ @g₁ s w) (fun s w ↦ @g₂ s w) r u
    refine ⟨Δ₁ ++ Δ₂, gCat, (ψ₁.relabelFree fun ⦃_⦄ u ↦ BVar.inlAppend u) ⊓
      (ψ₂.relabelFree fun ⦃_⦄ u ↦ BVar.inrAppend Δ₁ u),
      .inf (IsPositiveExistential.relabelFree _ hψ₁)
        (IsPositiveExistential.relabelFree _ hψ₂), ?_⟩
    rw [relabelFree_inf]
    congr 1 <;> (rw [relabelFree_relabelFree]; congr 1; funext r u; simp [gCat])
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, ψ₁, hψ₁, rfl⟩ := ih₁; obtain ⟨Δ₂, g₂, ψ₂, hψ₂, rfl⟩ := ih₂
    let gCat : ∀ ⦃r⦄, BVar (Δ₁ ++ Δ₂) r → α r :=
      fun ⦃r⦄ u ↦ BVar.appendVals (fun s w ↦ @g₁ s w) (fun s w ↦ @g₂ s w) r u
    refine ⟨Δ₁ ++ Δ₂, gCat, (ψ₁.relabelFree fun ⦃_⦄ u ↦ BVar.inlAppend u) ⊔
      (ψ₂.relabelFree fun ⦃_⦄ u ↦ BVar.inrAppend Δ₁ u),
      .sup (IsPositiveExistential.relabelFree _ hψ₁)
        (IsPositiveExistential.relabelFree _ hψ₂), ?_⟩
    rw [relabelFree_sup]
    congr 1 <;> (rw [relabelFree_relabelFree]; congr 1; funext r u; simp [gCat])
  | ex s _ ih =>
    obtain ⟨Δ, g, ψ, hψ, rfl⟩ := ih
    exact ⟨Δ, g, ψ.ex s, .ex s hψ, (relabelFree_ex g s ψ).symm⟩

/-- Language morphisms preserve `IsQFPrimitivePositive`. -/
lemma IsQFPrimitivePositive.onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : IsQFPrimitivePositive φ) :
    IsQFPrimitivePositive (ϕ.onBoundedFormula φ) := by
  induction hφ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel (ϕ.onRelation R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- Language morphisms preserve `IsQFPositive`. -/
lemma IsQFPositive.onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : IsQFPositive φ) :
    IsQFPositive (ϕ.onBoundedFormula φ) := by
  induction hφ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel (ϕ.onRelation R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

/-- Language morphisms preserve `IsPrimitivePositive`. -/
lemma IsPrimitivePositive.onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : IsPrimitivePositive φ) :
    IsPrimitivePositive (ϕ.onBoundedFormula φ) := by
  induction hφ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel (ϕ.onRelation R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | ex s _ ih => exact .ex s ih

/-- Language morphisms preserve `IsPositiveExistential`. -/
lemma IsPositiveExistential.onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    (ϕ.onBoundedFormula φ).IsPositiveExistential := by
  induction hφ with
  | bot => exact .bot | top => exact .top
  | equal _ _ => exact .equal _ _ | rel R _ => exact .rel (ϕ.onRelation R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

/-- Language morphisms preserve `IsNegative`. -/
lemma IsNegative.onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : IsNegative φ) : IsNegative (ϕ.onBoundedFormula φ) := by
  rcases hφ with ⟨ψ, hψ, rfl⟩
  exact ⟨ϕ.onBoundedFormula ψ, IsPositiveExistential.onBoundedFormula ϕ hψ, rfl⟩

/-- Language morphisms preserve `IsPrimitiveNegative`. -/
lemma IsPrimitiveNegative.onBoundedFormula (ϕ : L →ᴸ L') {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : IsPrimitiveNegative φ) :
    IsPrimitiveNegative (ϕ.onBoundedFormula φ) := by
  rcases hφ with ⟨ψ, hψ, rfl⟩; exact ⟨ϕ.onBoundedFormula ψ, hψ.onBoundedFormula ϕ, rfl⟩

private lemma IsQFPrimitivePositive.constantsToVars {Γ : List S}
    {φ : L[[α]].MSBoundedFormula β Γ} (hφ : IsQFPrimitivePositive φ) :
    IsQFPrimitivePositive φ.constantsToVars := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => cases R with | inl R₀ => exact .rel R₀ _ | inr e => exact e.elim
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

private lemma IsQFPrimitivePositive.varsToConstants {Γ : List S}
    {φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ} (hφ : IsQFPrimitivePositive φ) :
    IsQFPrimitivePositive (varsToConstants (L := L) φ) := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => exact .rel (L := L[[α]]) (Sum.inl R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

@[simp, grind =] lemma IsQFPrimitivePositive.constantsToVars_iff {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    IsQFPrimitivePositive φ.constantsToVars ↔ IsQFPrimitivePositive φ :=
  ⟨fun h ↦ by simpa using h.varsToConstants, IsQFPrimitivePositive.constantsToVars⟩

@[simp, grind =] lemma IsQFPrimitivePositive.varsToConstants_iff {Γ : List S}
    (φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    IsQFPrimitivePositive (varsToConstants (L := L) φ) ↔ IsQFPrimitivePositive φ :=
  ⟨fun h ↦ by simpa using h.constantsToVars, IsQFPrimitivePositive.varsToConstants⟩

private lemma IsQFPositive.constantsToVars {Γ : List S}
    {φ : L[[α]].MSBoundedFormula β Γ} (hφ : IsQFPositive φ) :
    IsQFPositive φ.constantsToVars := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => cases R with | inl R₀ => exact .rel R₀ _ | inr e => exact e.elim
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

private lemma IsQFPositive.varsToConstants {Γ : List S}
    {φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ} (hφ : IsQFPositive φ) :
    IsQFPositive (varsToConstants (L := L) φ) := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => exact .rel (L := L[[α]]) (Sum.inl R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

@[simp, grind =] lemma IsQFPositive.constantsToVars_iff {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    IsQFPositive φ.constantsToVars ↔ IsQFPositive φ :=
  ⟨fun h ↦ by simpa using h.varsToConstants, IsQFPositive.constantsToVars⟩

@[simp, grind =] lemma IsQFPositive.varsToConstants_iff {Γ : List S}
    (φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    IsQFPositive (varsToConstants (L := L) φ) ↔ IsQFPositive φ :=
  ⟨fun h ↦ by simpa using h.constantsToVars, IsQFPositive.varsToConstants⟩

private lemma IsPrimitivePositive.constantsToVars {Γ : List S}
    {φ : L[[α]].MSBoundedFormula β Γ} (hφ : IsPrimitivePositive φ) :
    IsPrimitivePositive φ.constantsToVars := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => cases R with | inl R₀ => exact .rel R₀ _ | inr e => exact e.elim
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | ex s _ ih => exact .ex s ih

private lemma IsPrimitivePositive.varsToConstants {Γ : List S}
    {φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ} (hφ : IsPrimitivePositive φ) :
    IsPrimitivePositive (varsToConstants (L := L) φ) := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => exact .rel (L := L[[α]]) (Sum.inl R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | ex s _ ih => exact .ex s ih

@[simp, grind =] lemma IsPrimitivePositive.constantsToVars_iff {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    IsPrimitivePositive φ.constantsToVars ↔ IsPrimitivePositive φ :=
  ⟨fun h ↦ by simpa using h.varsToConstants, IsPrimitivePositive.constantsToVars⟩

@[simp, grind =] lemma IsPrimitivePositive.varsToConstants_iff {Γ : List S}
    (φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    IsPrimitivePositive (varsToConstants (L := L) φ) ↔ IsPrimitivePositive φ :=
  ⟨fun h ↦ by simpa using h.constantsToVars, IsPrimitivePositive.varsToConstants⟩

private lemma IsPositiveExistential.constantsToVars {Γ : List S}
    {φ : L[[α]].MSBoundedFormula β Γ} (hφ : φ.IsPositiveExistential) :
    φ.constantsToVars.IsPositiveExistential := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => cases R with | inl R₀ => exact .rel R₀ _ | inr e => exact e.elim
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

private lemma IsPositiveExistential.varsToConstants {Γ : List S}
    {φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ} (hφ : φ.IsPositiveExistential) :
    (varsToConstants (L := L) φ).IsPositiveExistential := by
  induction hφ with
  | bot => exact .bot | top => exact .top | equal _ _ => exact .equal _ _
  | rel R _ => exact .rel (L := L[[α]]) (Sum.inl R) _
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

@[simp, grind =] lemma IsPositiveExistential.constantsToVars_iff {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    φ.constantsToVars.IsPositiveExistential ↔ φ.IsPositiveExistential :=
  ⟨fun h ↦ by simpa using IsPositiveExistential.varsToConstants h,
    IsPositiveExistential.constantsToVars⟩

@[simp, grind =] lemma IsPositiveExistential.varsToConstants_iff {Γ : List S}
    (φ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    (varsToConstants (L := L) φ).IsPositiveExistential ↔ φ.IsPositiveExistential :=
  ⟨fun h ↦ by simpa using IsPositiveExistential.constantsToVars h,
    IsPositiveExistential.varsToConstants⟩

@[simp, grind =] lemma IsNegative.constantsToVars_iff {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) : IsNegative φ.constantsToVars ↔ IsNegative φ := by
  refine ⟨fun ⟨ψ, hψ, hEq⟩ ↦ ?_, fun ⟨ψ, hψ, hEq⟩ ↦
    ⟨ψ.constantsToVars, (IsPositiveExistential.constantsToVars_iff ψ).mpr hψ, by rw [hEq]; rfl⟩⟩
  refine ⟨varsToConstants (L := L) ψ, (IsPositiveExistential.varsToConstants_iff ψ).mpr hψ, ?_⟩
  have h := congrArg (varsToConstants (L := L)) hEq
  rw [varsToConstants_constantsToVars] at h; exact h

@[simp, grind =] lemma IsPrimitiveNegative.constantsToVars_iff {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    IsPrimitiveNegative φ.constantsToVars ↔ IsPrimitiveNegative φ := by
  refine ⟨fun ⟨ψ, hψ, hEq⟩ ↦ ?_, fun ⟨ψ, hψ, hEq⟩ ↦
    ⟨ψ.constantsToVars, (IsPrimitivePositive.constantsToVars_iff ψ).mpr hψ, by rw [hEq]; rfl⟩⟩
  refine ⟨varsToConstants (L := L) ψ, (IsPrimitivePositive.varsToConstants_iff ψ).mpr hψ, ?_⟩
  have h := congrArg (varsToConstants (L := L)) hEq
  rw [varsToConstants_constantsToVars] at h; exact h

lemma isAtomic_constantsVarsEquiv_sentence_iff (σ : L[[α]].MSSentence) :
    (MSSentence.constantsVarsEquiv σ).IsAtomic ↔ σ.IsAtomic := by
  have hrelabel : ∀ (g : ∀ ⦃s⦄, α s ⊕ Empty → α s)
      (φ : L.MSFormula (fun r ↦ α r ⊕ Empty)), (φ.relabelFree g).IsAtomic ↔ φ.IsAtomic := by
    intro g φ
    cases φ with
    | equal _ _ => exact ⟨fun _ ↦ isAtomic_equal _ _, fun _ ↦ isAtomic_equal _ _⟩
    | rel _ _ => exact ⟨fun _ ↦ isAtomic_rel _ _, fun _ ↦ isAtomic_rel _ _⟩
    | falsum | imp _ _ | all _ _ =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h)
  have hconv : ∀ (φ : L[[α]].MSSentence), φ.constantsToVars.IsAtomic ↔ φ.IsAtomic := by
    intro φ
    cases φ with
    | equal _ _ => exact ⟨fun _ ↦ isAtomic_equal _ _, fun _ ↦ isAtomic_equal _ _⟩
    | rel R _ => cases R with
      | inl _ => exact ⟨fun _ ↦ isAtomic_rel _ _, fun _ ↦ isAtomic_rel _ _⟩
      | inr e => exact e.elim
    | falsum | imp _ _ | all _ _ =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h)
  rw [MSSentence.constantsVarsEquiv_apply]
  exact (hrelabel (fun ⦃_⦄ x ↦ x.elim id Empty.elim) σ.constantsToVars).trans (hconv σ)

lemma isPositiveExistential_constantsVarsEquiv_sentence_iff (σ : L[[α]].MSSentence) :
    (MSSentence.constantsVarsEquiv σ).IsPositiveExistential ↔ σ.IsPositiveExistential := by
  rw [MSSentence.constantsVarsEquiv_apply]
  refine ⟨fun h ↦ ?_, fun h ↦
    IsPositiveExistential.relabelFree _ ((IsPositiveExistential.constantsToVars_iff σ).mpr h)⟩
  have h2 := IsPositiveExistential.relabelFree (fun ⦃_⦄ a ↦ (Sum.inl a : α _ ⊕ Empty)) h
  rw [relabelFree_relabelFree] at h2
  have hid : (fun ⦃r : S⦄ (x : α r ⊕ Empty) ↦ Sum.inl (x.elim id Empty.elim) :
      ∀ ⦃r⦄, α r ⊕ Empty → α r ⊕ Empty) = fun ⦃_⦄ x ↦ x := by
    funext _ x; cases x with | inl _ => rfl | inr e => exact e.elim
  rw [hid, relabelFree_id] at h2
  exact (IsPositiveExistential.constantsToVars_iff σ).mp h2

private def liftExsMap {Γ : List S} (s₀ : S) (Δ : List S) :
    ∀ ⦃r⦄, α r ⊕ BVar (Δ ++ (s₀ :: Γ)) r → α r ⊕ BVar ((Δ ++ [s₀]) ++ Γ) r :=
  fun ⦃_⦄ x ↦ x.elim Sum.inl fun u ↦
    match BVar.splitAppend (Δ₁ := Δ) (Δ₂ := s₀ :: Γ) u with
    | Sum.inl u₁ => Sum.inr (BVar.inlAppend (BVar.inlAppend u₁))
    | Sum.inr w =>
      match w with
      | .zero => Sum.inr (BVar.inlAppend (BVar.inrAppend Δ .zero))
      | .succ z => Sum.inr (BVar.inrAppend (Δ ++ [s₀]) z)

private lemma realize_exs_liftExsMap {M : S → Type w₁} [L.MSStructure M]
    {Γ : List S} (s₀ : S) (Δ : List S) (θ : L.MSBoundedFormula α (Δ ++ (s₀ :: Γ)))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ((θ.mapVars (liftExsMap s₀ Δ)).exs (Δ ++ [s₀])).Realize v xs ↔
      ∃ a : M s₀, (θ.exs Δ).Realize v (BVar.cons a xs) := by
  rw [realize_exs]
  refine ⟨fun ⟨ys', hθ⟩ ↦ ?_, fun ⟨a, hex⟩ ↦ ?_⟩
  · rw [realize_mapVars] at hθ
    let ys : ∀ s, BVar Δ s → M s := fun s u ↦ ys' s (BVar.inlAppend u)
    let a : M s₀ := ys' s₀ (BVar.inrAppend Δ .zero)
    refine ⟨a, (realize_exs Δ θ v (BVar.cons a xs)).mpr
      ⟨ys, Eq.mp (congrArg₂ θ.Realize rfl ?_) hθ⟩⟩
    funext r u
    rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨u₂, rfl, hu⟩
    · simp [liftExsMap, hu, ys]
    · cases u₂ with
      | zero => simp [liftExsMap, hu, a]
      | succ z => simp [liftExsMap, hu]
  · rw [realize_exs] at hex
    obtain ⟨ys, hθ⟩ := hex
    let aVal : ∀ s, BVar [s₀] s → M s := fun _ u ↦ match u with | .zero => a
    refine ⟨BVar.appendVals ys aVal, ?_⟩
    rw [realize_mapVars]
    refine Eq.mp (congrArg₂ θ.Realize rfl ?_) hθ
    funext r u
    rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨u₂, rfl, hu⟩
    · simp [liftExsMap, hu]
    · cases u₂ with
      | zero => simp [liftExsMap, hu, aVal]
      | succ z => simp [liftExsMap, hu]

private def pairLeftMap {Γ : List S} (Δ₁ Δ₂ : List S) :
    ∀ ⦃r⦄, α r ⊕ BVar (Δ₁ ++ Γ) r → α r ⊕ BVar ((Δ₁ ++ Δ₂) ++ Γ) r :=
  fun ⦃_⦄ x ↦ x.elim Sum.inl fun u ↦ (BVar.splitAppend u).elim
    (fun u₁ ↦ Sum.inr (BVar.inlAppend (BVar.inlAppend u₁)))
    (fun w ↦ Sum.inr (BVar.inrAppend (Δ₁ ++ Δ₂) w))

private def pairRightMap {Γ : List S} (Δ₁ Δ₂ : List S) :
    ∀ ⦃r⦄, α r ⊕ BVar (Δ₂ ++ Γ) r → α r ⊕ BVar ((Δ₁ ++ Δ₂) ++ Γ) r :=
  fun ⦃_⦄ x ↦ x.elim Sum.inl fun u ↦ (BVar.splitAppend u).elim
    (fun u₂ ↦ Sum.inr (BVar.inlAppend (BVar.inrAppend Δ₁ u₂)))
    (fun w ↦ Sum.inr (BVar.inrAppend (Δ₁ ++ Δ₂) w))

private lemma realize_exs_pairInf {M : S → Type w₁} [L.MSStructure M]
    {Γ : List S} (Δ₁ Δ₂ : List S)
    (θ₁ : L.MSBoundedFormula α (Δ₁ ++ Γ)) (θ₂ : L.MSBoundedFormula α (Δ₂ ++ Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (((θ₁.mapVars (pairLeftMap Δ₁ Δ₂)) ⊓ (θ₂.mapVars (pairRightMap Δ₁ Δ₂))).exs (Δ₁ ++ Δ₂)).Realize
        v xs ↔
      (θ₁.exs Δ₁).Realize v xs ∧ (θ₂.exs Δ₂).Realize v xs := by
  rw [realize_exs, realize_exs, realize_exs]
  refine ⟨fun ⟨ys, hr⟩ ↦ ?_, fun ⟨⟨ys₁, hr₁⟩, ⟨ys₂, hr₂⟩⟩ ↦ ?_⟩
  · rw [realize_inf, realize_mapVars, realize_mapVars] at hr
    let ys₁ : ∀ s, BVar Δ₁ s → M s := fun s u ↦ ys s (BVar.inlAppend u)
    let ys₂ : ∀ s, BVar Δ₂ s → M s := fun s u ↦ ys s (BVar.inrAppend Δ₁ u)
    refine ⟨⟨ys₁, Eq.mp (congrArg₂ θ₁.Realize rfl ?_) hr.1⟩,
      ⟨ys₂, Eq.mp (congrArg₂ θ₂.Realize rfl ?_) hr.2⟩⟩
    · funext r u; rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairLeftMap, hu, ys₁]
    · funext r u; rcases BVar.splitAppend_cases u with ⟨u₂, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairRightMap, hu, ys₂]
  · refine ⟨BVar.appendVals ys₁ ys₂, ?_⟩
    rw [realize_inf, realize_mapVars, realize_mapVars]
    refine ⟨Eq.mp (congrArg₂ θ₁.Realize rfl ?_) hr₁, Eq.mp (congrArg₂ θ₂.Realize rfl ?_) hr₂⟩
    · funext r u; rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairLeftMap, hu]
    · funext r u; rcases BVar.splitAppend_cases u with ⟨u₂, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairRightMap, hu]

private lemma realize_exs_pairSup {M : S → Type w₁} [L.MSStructure M] [∀ s, Nonempty (M s)]
    {Γ : List S} (Δ₁ Δ₂ : List S)
    (θ₁ : L.MSBoundedFormula α (Δ₁ ++ Γ)) (θ₂ : L.MSBoundedFormula α (Δ₂ ++ Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (((θ₁.mapVars (pairLeftMap Δ₁ Δ₂)) ⊔ (θ₂.mapVars (pairRightMap Δ₁ Δ₂))).exs (Δ₁ ++ Δ₂)).Realize
        v xs ↔
      (θ₁.exs Δ₁).Realize v xs ∨ (θ₂.exs Δ₂).Realize v xs := by
  rw [realize_exs, realize_exs, realize_exs]
  refine ⟨fun ⟨ys, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [realize_sup, realize_mapVars, realize_mapVars] at hr
    rcases hr with hr₁ | hr₂
    · left; let ys₁ : ∀ s, BVar Δ₁ s → M s := fun s u ↦ ys s (BVar.inlAppend u)
      refine ⟨ys₁, Eq.mp (congrArg₂ θ₁.Realize rfl ?_) hr₁⟩
      funext r u; rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairLeftMap, hu, ys₁]
    · right; let ys₂ : ∀ s, BVar Δ₂ s → M s := fun s u ↦ ys s (BVar.inrAppend Δ₁ u)
      refine ⟨ys₂, Eq.mp (congrArg₂ θ₂.Realize rfl ?_) hr₂⟩
      funext r u; rcases BVar.splitAppend_cases u with ⟨u₂, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairRightMap, hu, ys₂]
  · rcases h with ⟨ys₁, hr₁⟩ | ⟨ys₂, hr₂⟩
    · let ys₂ : ∀ s, BVar Δ₂ s → M s := fun s _ ↦ Classical.arbitrary (M s)
      refine ⟨BVar.appendVals ys₁ ys₂, ?_⟩
      rw [realize_sup, realize_mapVars]; left
      refine Eq.mp (congrArg₂ θ₁.Realize rfl ?_) hr₁
      funext r u; rcases BVar.splitAppend_cases u with ⟨u₁, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairLeftMap, hu]
    · let ys₁ : ∀ s, BVar Δ₁ s → M s := fun s _ ↦ Classical.arbitrary (M s)
      refine ⟨BVar.appendVals ys₁ ys₂, ?_⟩
      rw [realize_sup, realize_mapVars, realize_mapVars]; right
      refine Eq.mp (congrArg₂ θ₂.Realize rfl ?_) hr₂
      funext r u; rcases BVar.splitAppend_cases u with ⟨u₂, rfl, hu⟩ | ⟨w, rfl, hu⟩ <;>
        simp [pairRightMap, hu]

/-- **Primitive-Positive Prenex Normal Form**: every primitive positive bounded formula `φ` is
semantically equivalent over all `L`-structures (allowing empty sorts) to `exs Δ θ` for some
`Δ : List S` and quantifier-free primitive positive `θ`. -/
theorem IsPrimitivePositive.exists_equiv_exs_qf {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : IsPrimitivePositive φ) :
    ∃ (Δ : List S) (θ : L.MSBoundedFormula α (Δ ++ Γ)),
      IsQFPrimitivePositive θ ∧
        ∀ (M : S → Type w₁) [L.MSStructure M] (v : ∀ s, α s → M s)
          (xs : ∀ ⦃s⦄, BVar Γ s → M s),
          φ.Realize v xs ↔ (θ.exs Δ).Realize v xs := by
  induction hφ with
  | bot => exact ⟨[], ⊥, .bot, fun _ _ _ _ ↦ Iff.rfl⟩
  | top => exact ⟨[], ⊤, .top, fun _ _ _ _ ↦ Iff.rfl⟩
  | equal t₁ t₂ => exact ⟨[], MSBoundedFormula.equal t₁ t₂, .equal t₁ t₂, fun _ _ _ _ ↦ Iff.rfl⟩
  | rel R ts => exact ⟨[], MSBoundedFormula.rel R ts, .rel R ts, fun _ _ _ _ ↦ Iff.rfl⟩
  | @inf Γ' _ _ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, θ₁, hθ₁, heq₁⟩ := ih₁; obtain ⟨Δ₂, θ₂, hθ₂, heq₂⟩ := ih₂
    refine ⟨Δ₁ ++ Δ₂, (θ₁.mapVars (pairLeftMap Δ₁ Δ₂)) ⊓ (θ₂.mapVars (pairRightMap Δ₁ Δ₂)),
      .inf (hθ₁.mapVars _) (hθ₂.mapVars _), fun M _ v xs ↦ ?_⟩
    rw [realize_inf, heq₁ M v xs, heq₂ M v xs, realize_exs_pairInf]
  | @ex Γ' s₀ _ _ ih =>
    obtain ⟨Δ, θ, hθ, heq⟩ := ih
    refine ⟨Δ ++ [s₀], θ.mapVars (liftExsMap s₀ Δ), hθ.mapVars _, fun M _ v xs ↦ ?_⟩
    rw [realize_ex, realize_exs_liftExsMap]
    exact exists_congr fun a ↦ heq M v (BVar.cons a xs)

/-- **Disjunctive Normal Form for Positive Existential Formulas**: every positive existential
bounded formula `φ` is semantically equivalent over all `L`-structures (allowing empty sorts) to
a finite disjunction `listSup l` of primitive positive bounded formulas. -/
theorem IsPositiveExistential.exists_equiv_listSup_isPrimitivePositive {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    ∃ l : List (L.MSBoundedFormula α Γ),
      (∀ ψ ∈ l, IsPrimitivePositive ψ) ∧
        ∀ (M : S → Type w₁) [L.MSStructure M] (v : ∀ s, α s → M s)
          (xs : ∀ ⦃s⦄, BVar Γ s → M s),
          φ.Realize v xs ↔ (MSBoundedFormula.listSup l).Realize v xs := by
  induction hφ with
  | bot =>
    refine ⟨[], ?_, ?_⟩
    · intro _ h; cases h
    · intro M _ v xs; rfl
  | top =>
    refine ⟨[⊤], fun _ h ↦ by simp only [List.mem_singleton] at h; exact h ▸ .top,
      fun _ _ _ _ ↦ by simp⟩
  | equal t₁ t₂ =>
    refine ⟨[MSBoundedFormula.equal t₁ t₂],
      fun _ h ↦ by simp only [List.mem_singleton] at h; exact h ▸ .equal t₁ t₂,
      fun _ _ _ _ ↦ by simp⟩
  | rel R ts =>
    refine ⟨[MSBoundedFormula.rel R ts],
      fun _ h ↦ by simp only [List.mem_singleton] at h; exact h ▸ .rel R ts,
      fun _ _ _ _ ↦ by simp⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨l₁, hl₁, heq₁⟩ := ih₁; obtain ⟨l₂, hl₂, heq₂⟩ := ih₂
    refine ⟨(l₁.product l₂).map fun p ↦ p.1 ⊓ p.2, fun ψ hψ ↦ ?_, fun M _ v xs ↦ ?_⟩
    · rcases List.mem_map.mp hψ with ⟨⟨ψ₁, ψ₂⟩, hp, rfl⟩
      rcases List.mem_product.mp hp with ⟨h₁, h₂⟩
      exact .inf (hl₁ ψ₁ h₁) (hl₂ ψ₂ h₂)
    · rw [realize_inf, heq₁ M v xs, heq₂ M v xs, realize_listSup, realize_listSup, realize_listSup]
      refine ⟨fun ⟨⟨ψ₁, h₁, hr₁⟩, ⟨ψ₂, h₂, hr₂⟩⟩ ↦
          ⟨ψ₁ ⊓ ψ₂, List.mem_map.mpr ⟨(ψ₁, ψ₂), List.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩,
            realize_inf.mpr ⟨hr₁, hr₂⟩⟩,
        fun ⟨_, hmem, hr⟩ ↦ ?_⟩
      rcases List.mem_map.mp hmem with ⟨⟨ψ₁, ψ₂⟩, hp, rfl⟩
      rcases List.mem_product.mp hp with ⟨h₁, h₂⟩
      rw [realize_inf] at hr
      exact ⟨⟨ψ₁, h₁, hr.1⟩, ⟨ψ₂, h₂, hr.2⟩⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨l₁, hl₁, heq₁⟩ := ih₁; obtain ⟨l₂, hl₂, heq₂⟩ := ih₂
    refine ⟨l₁ ++ l₂, fun ψ hψ ↦ (List.mem_append.mp hψ).elim (hl₁ ψ) (hl₂ ψ), fun M _ v xs ↦ ?_⟩
    rw [realize_sup, heq₁ M v xs, heq₂ M v xs, realize_listSup, realize_listSup, realize_listSup]
    simp only [List.mem_append]
    exact ⟨fun h ↦ h.elim (fun ⟨ψ, h₁, hr⟩ ↦ ⟨ψ, Or.inl h₁, hr⟩)
        (fun ⟨ψ, h₂, hr⟩ ↦ ⟨ψ, Or.inr h₂, hr⟩),
      fun ⟨ψ, hmem, hr⟩ ↦ hmem.elim (fun h₁ ↦ Or.inl ⟨ψ, h₁, hr⟩) (fun h₂ ↦ Or.inr ⟨ψ, h₂, hr⟩)⟩
  | ex s _ ih =>
    obtain ⟨l, hl, heq⟩ := ih
    refine ⟨l.map (MSBoundedFormula.ex s), fun ψ hψ ↦ ?_, fun M _ v xs ↦ ?_⟩
    · rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; exact .ex s (hl χ hχ)
    · rw [realize_ex, realize_listSup]
      simp only [List.mem_map, exists_exists_and_eq_and, realize_ex]
      refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨χ, hχ, a, ha⟩ ↦ ?_⟩
      · have ha' := (heq M v (BVar.cons a xs)).mp ha
        rw [realize_listSup] at ha'; obtain ⟨χ, hχ, hχa⟩ := ha'; exact ⟨χ, hχ, a, hχa⟩
      · refine ⟨a, (heq M v (BVar.cons a xs)).mpr ?_⟩
        rw [realize_listSup]; exact ⟨χ, hχ, ha⟩

/-- **Prenex Normal Form for Positive Existential Formulas (Nonempty Sorts)**: over structures with
nonempty sort carriers `[∀ s, Nonempty (M s)]`, every positive existential bounded formula `φ` is
semantically equivalent to `exs Δ θ` for some `Δ : List S` and quantifier-free positive `θ`. -/
theorem IsPositiveExistential.exists_equiv_exs_isQFPositive {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    ∃ (Δ : List S) (θ : L.MSBoundedFormula α (Δ ++ Γ)),
      IsQFPositive θ ∧
        ∀ (M : S → Type w₁) [L.MSStructure M] [∀ s, Nonempty (M s)]
          (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
          φ.Realize v xs ↔ (θ.exs Δ).Realize v xs := by
  induction hφ with
  | bot => exact ⟨[], ⊥, .bot, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | top => exact ⟨[], ⊤, .top, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | equal t₁ t₂ => exact ⟨[], MSBoundedFormula.equal t₁ t₂, .equal t₁ t₂, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | rel R ts => exact ⟨[], MSBoundedFormula.rel R ts, .rel R ts, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | @inf Γ' _ _ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, θ₁, hθ₁, heq₁⟩ := ih₁; obtain ⟨Δ₂, θ₂, hθ₂, heq₂⟩ := ih₂
    refine ⟨Δ₁ ++ Δ₂, (θ₁.mapVars (pairLeftMap Δ₁ Δ₂)) ⊓ (θ₂.mapVars (pairRightMap Δ₁ Δ₂)),
      .inf (hθ₁.mapVars _) (hθ₂.mapVars _), fun M _ _ v xs ↦ ?_⟩
    rw [realize_inf, heq₁ M v xs, heq₂ M v xs, realize_exs_pairInf]
  | @sup Γ' _ _ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, θ₁, hθ₁, heq₁⟩ := ih₁; obtain ⟨Δ₂, θ₂, hθ₂, heq₂⟩ := ih₂
    refine ⟨Δ₁ ++ Δ₂, (θ₁.mapVars (pairLeftMap Δ₁ Δ₂)) ⊔ (θ₂.mapVars (pairRightMap Δ₁ Δ₂)),
      .sup (hθ₁.mapVars _) (hθ₂.mapVars _), fun M _ _ v xs ↦ ?_⟩
    rw [realize_sup, heq₁ M v xs, heq₂ M v xs, realize_exs_pairSup]
  | @ex Γ' s₀ _ _ ih =>
    obtain ⟨Δ, θ, hθ, heq⟩ := ih
    refine ⟨Δ ++ [s₀], θ.mapVars (liftExsMap s₀ Δ), hθ.mapVars _, fun M _ _ v xs ↦ ?_⟩
    rw [realize_ex, realize_exs_liftExsMap]
    exact exists_congr fun a ↦ heq M v (BVar.cons a xs)

/-- **Conjunctive Normal Form for Negative Sentences**: every negative sentence `σ` is semantically
equivalent over all `L`-structures (allowing empty sorts) to a finite conjunction `listInf l` of
primitive negative sentences. -/
theorem IsNegative.exists_equiv_listInf_isPrimitiveNegative
    {σ : L.MSSentence} (hσ : IsNegative σ) :
    ∃ l : List L.MSSentence,
      (∀ τ ∈ l, IsPrimitiveNegative τ) ∧
        ∀ (M : S → Type w₁) [L.MSStructure M],
          (M ⊨ σ) ↔ (M ⊨ MSBoundedFormula.listInf l) := by
  rcases hσ with ⟨ψ, hψ, rfl⟩
  obtain ⟨l, hl, heq⟩ :=
    IsPositiveExistential.exists_equiv_listSup_isPrimitivePositive.{u, v, w, w₁, 0} hψ
  refine ⟨l.map (∼·), fun τ hτ ↦ ?_, fun M _ ↦ ?_⟩
  · rcases List.mem_map.mp hτ with ⟨χ, hχ, rfl⟩; exact ⟨χ, hl χ hχ, rfl⟩
  · rw [MSSentence.realize_not, MSSentence.realize_iff, MSSentence.realize_iff,
      heq M (fun _ ↦ Empty.elim) BVar.elimNil, realize_listSup, realize_listInf]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      realize_not, not_exists]
    exact ⟨fun h x hx hr ↦ h x ⟨hx, hr⟩, fun h x ⟨hx, hr⟩ ↦ h x hx hr⟩

end MSBoundedFormula

end PaperLib.FirstOrder.MSLanguage

end PositiveSyntacticFragments

section AtomicDiagram

universe u v w w₁ w₂

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

variable (L) in
/-- The *atomic (positive) diagram* of a multi-sorted `L`-structure `A`: the set of all atomic
`L[[A]]`-sentences satisfied by `A` in `selfExpansion L A`. -/
def atomicDiagram (A : S → Type w₁) [L.MSStructure A] : L[[A]].MSTheory :=
  { σ : L[[A]].MSSentence | σ.IsAtomic ∧ @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ }

variable (L) in
lemma atomicDiagram_def (A : S → Type w₁) [L.MSStructure A] :
    atomicDiagram L A =
      { σ : L[[A]].MSSentence |
          σ.IsAtomic ∧ @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ } :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_atomicDiagram_iff {A : S → Type w₁} [L.MSStructure A]
    {σ : L[[A]].MSSentence} :
    σ ∈ atomicDiagram L A ↔
      σ.IsAtomic ∧ @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ := Iff.rfl

/-- Every `L`-homomorphism `f : A →[L] N` induces satisfaction of `atomicDiagram L A` in `N`
expanded by `f`. -/
theorem Hom.models_atomicDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : A →[L] N) :
    @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (atomicDiagram L A) := by
  intro σ ⟨hAt, hA⟩
  rw [← MSSentence.realize_constantsVarsEquiv (L := L) f σ]
  rw [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) σ] at hA
  have hAt' : (MSSentence.constantsVarsEquiv σ).IsAtomic :=
    (MSBoundedFormula.isAtomic_constantsVarsEquiv_sentence_iff σ).mpr hAt
  have hPE : (MSSentence.constantsVarsEquiv σ).IsPositiveExistential := by
    rcases hAt' with ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> rw [hEq]
    · exact .equal _ _
    · exact .rel _ _
  have hN := f.realize_of_isPositiveExistential hPE (fun _ x ↦ x) BVar.elimNil hA
  rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at hN

/-- Satisfaction of `atomicDiagram L A` in `(N, f)` transfers atomic formulas from `A` to `N`. -/
lemma realize_of_models_atomicDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] {f : ∀ s, A s → N s}
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (atomicDiagram L A))
    {φ : L.MSFormula A} (hAt : φ.IsAtomic) (hA : φ.Realize (M := A) (fun _ z ↦ z)) :
    φ.Realize (M := N) f := by
  let σ : L[[A]].MSSentence := MSSentence.constantsVarsEquiv.symm φ
  have hσ_At : σ.IsAtomic := by
    rw [← MSBoundedFormula.isAtomic_constantsVarsEquiv_sentence_iff]
    rwa [_root_.Equiv.apply_symm_apply]
  have hσ_A : @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ := by
    rwa [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ z ↦ z) σ,
      _root_.Equiv.apply_symm_apply]
  have hN := hmod σ ⟨hσ_At, hσ_A⟩
  rwa [← MSSentence.realize_constantsVarsEquiv (L := L) f σ,
    _root_.Equiv.apply_symm_apply] at hN

/-- Satisfaction of `atomicDiagram L A` in `N` expanded by `f : ∀ s, A s → N s` constructs an
`L`-homomorphism `A →[L] N` with underlying map `f`. -/
@[expose] def homOfModelsAtomicDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (atomicDiagram L A)) : A →[L] N where
  toFun := f
  map_fun' fn xs :=
    (realize_of_models_atomicDiagram hmod
      (φ := .equal (.func fn (fun i ↦ .var (Sum.inl (xs i))))
        (.var (Sum.inl (MSStructure.funMap fn xs))))
      (_root_.FirstOrder.MSLanguage.MSBoundedFormula.isAtomic_equal _ _) rfl).symm
  map_rel' R xs hA :=
    realize_of_models_atomicDiagram hmod
      (φ := .rel R (fun i ↦ .var (Sum.inl (xs i))))
      (_root_.FirstOrder.MSLanguage.MSBoundedFormula.isAtomic_rel R _) hA

lemma homOfModelsAtomicDiagram_def {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (atomicDiagram L A)) :
    (homOfModelsAtomicDiagram f hmod : ∀ s, A s → N s) = f := rfl

@[simp, grind =] lemma homOfModelsAtomicDiagram_apply {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (atomicDiagram L A)) (s : S) (x : A s) :
    homOfModelsAtomicDiagram f hmod s x = f s x := rfl

/-- Canonical bijection between `L`-homomorphisms `A →[L] N` and maps `f : ∀ s, A s → N s` whose
constant expansion models `atomicDiagram L A`. -/
@[expose, simps] def homEquivModelsAtomicDiagram (A : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure A] [L.MSStructure N] :
    (A →[L] N) ≃ { f : ∀ s, A s → N s //
      @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (atomicDiagram L A) } where
  toFun f := ⟨f, Hom.models_atomicDiagram f⟩
  invFun f := homOfModelsAtomicDiagram f.1 f.2
  left_inv f := by ext s x; rfl
  right_inv f := Subtype.ext rfl

end PaperLib.FirstOrder.MSLanguage

end AtomicDiagram

section PositiveEmbeddingsAndClosedness

universe u v w w₁ w₂ w₃ z₁

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- An `L`-homomorphism `f : M →[L] N` is a *positive embedding* (immersion) when it reflects
all positive existential `L`-formulas with parameters from `M`. -/
def IsPositiveEmbedding {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (f : M →[L] N) : Prop :=
  ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)), φ.IsPositiveExistential →
    ∀ (v : ∀ s, BVar Δ s → M s),
      φ.Realize (M := N) (fun s u ↦ f s (v s u)) → φ.Realize (M := M) v

lemma isPositiveEmbedding_def {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M →[L] N) :
    IsPositiveEmbedding f =
      (∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)), φ.IsPositiveExistential →
        ∀ (v : ∀ s, BVar Δ s → M s),
          φ.Realize (M := N) (fun s u ↦ f s (v s u)) → φ.Realize (M := M) v) :=
  propext Iff.rfl

@[grind =] lemma isPositiveEmbedding_iff {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} :
    IsPositiveEmbedding f ↔
      ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)), φ.IsPositiveExistential →
        ∀ (v : ∀ s, BVar Δ s → M s),
          φ.Realize (M := N) (fun s u ↦ f s (v s u)) → φ.Realize (M := M) v := Iff.rfl

/-- Positive embeddings preserve and reflect all positive existential bounded formulas. -/
theorem IsPositiveEmbedding.realize_iff {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} (hf : IsPositiveEmbedding f)
    {α : S → Type z₁} {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (hφ : φ.IsPositiveExistential)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize (M := N) (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) ↔
      φ.Realize (M := M) v xs := by
  refine ⟨fun hN ↦ ?_, fun hM ↦ f.realize_of_isPositiveExistential hφ v xs hM⟩
  let ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s) := φ.mapVars (fun ⦃_⦄ x ↦ Sum.inl x)
  have hψ : ψ.IsPositiveExistential := MSBoundedFormula.IsPositiveExistential.mapVars _ hφ
  obtain ⟨Δ, g, ψ₀, hψ₀, hEq⟩ :=
    MSBoundedFormula.IsPositiveExistential.exists_bvar_relabelFree hψ
  have hN' : ψ.Realize (M := N) (fun s ↦ Sum.elim (fun a ↦ f s (v s a)) (fun u ↦ f s (xs u))) := by
    dsimp only [ψ]; rw [MSFormula.realize_iff, MSBoundedFormula.realize_mapVars]; exact hN
  rw [hEq, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree] at hN'
  let w : ∀ s, BVar Δ s → M s := fun s u ↦ Sum.elim (v s) (@xs s) (@g s u)
  have hfun : (fun s u ↦ Sum.elim (fun a ↦ f s (v s a)) (fun u ↦ f s (xs u)) (@g s u)) =
      fun s u ↦ f s (w s u) := by
    funext s u; dsimp only [w]; cases @g s u <;> rfl
  have hN₀ : MSFormula.Realize (M := N) ψ₀ (fun s u ↦ f s (w s u)) := by
    rw [MSFormula.realize_iff, ← hfun]
    exact hN'
  have hM₀ : MSFormula.Realize (M := M) ψ₀ w := hf ψ₀ hψ₀ w hN₀
  have hM' : MSFormula.Realize (M := M) ψ (fun s ↦ Sum.elim (v s) (@xs s)) := by
    rw [hEq, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]; exact hM₀
  dsimp only [ψ] at hM'
  rwa [MSFormula.realize_iff, MSBoundedFormula.realize_mapVars] at hM'

/-- Positive embeddings preserve and reflect all positive existential sentences. -/
theorem IsPositiveEmbedding.realize_sentence_iff {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} (hf : IsPositiveEmbedding f)
    {σ : L.MSSentence} (hσ : σ.IsPositiveExistential) :
    (M ⊨ σ) ↔ (N ⊨ σ) := by
  have h := hf.realize_iff hσ (fun _ ↦ Empty.elim) BVar.elimNil
  have hv : (fun s (a : Empty) ↦ f s (Empty.elim a)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  rw [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at h
  exact h.symm

/-- Every positive embedding is injective on every sort `s : S`. -/
theorem IsPositiveEmbedding.injective {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} (hf : IsPositiveEmbedding f) (s : S) :
    Function.Injective (f s) := by
  intro x y hxy
  let φ : L.MSFormula (BVar [s, s]) :=
    .equal (.var (Sum.inl .zero)) (.var (Sum.inl (.succ .zero)))
  let v : ∀ r, BVar [s, s] r → M r := fun _ u ↦
    match u with | .zero => x | .succ .zero => y
  have h := hf φ (.equal _ _) v
  simp only [φ, v, MSFormula.realize_iff, MSBoundedFormula.realize_equal, MSTerm.realize_var,
    Sum.elim_inl] at h
  exact h hxy

/-- Every positive embedding underlies a strong `L`-embedding `M ↪[L] N`. -/
@[expose] def IsPositiveEmbedding.toEmbedding {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} (hf : IsPositiveEmbedding f) : M ↪[L] N where
  toEmbedding s := ⟨f s, hf.injective s⟩
  map_fun' sym x := f.map_fun sym x
  map_rel' {n σ} R x :=
    ⟨fun hN ↦ by
      let φ : L.MSFormula (IndexedVar σ) := .rel R (fun i ↦ .var (Sum.inl (.mk i)))
      let v : ∀ s, IndexedVar σ s → M s := fun _ w ↦ w.casesOn x
      have hφ : φ.IsPositiveExistential := .rel R _
      have h := (hf.realize_iff hφ v BVar.elimNil).mp
      simpa [φ, v] using h hN,
     fun hM ↦ f.map_rel R x hM⟩

@[simp] lemma IsPositiveEmbedding.toEmbedding_apply {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} (hf : IsPositiveEmbedding f)
    (s : S) (x : M s) : hf.toEmbedding s x = f s x := rfl

/-- The identity homomorphism is a positive embedding. -/
theorem IsPositiveEmbedding.id (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M] :
    IsPositiveEmbedding (Hom.id L M) := fun _ _ _ h ↦ h

/-- Composition of positive embeddings is a positive embedding. -/
theorem IsPositiveEmbedding.comp {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]
    {f : M →[L] N} {g : N →[L] P} (hg : IsPositiveEmbedding g) (hf : IsPositiveEmbedding f) :
    IsPositiveEmbedding (g.comp f) :=
  fun φ hφ v hP ↦ hf φ hφ v (hg φ hφ (fun s u ↦ f s (v s u)) hP)

/-- Left cancellation: if `g.comp f` is a positive embedding, then so is `f`. -/
theorem IsPositiveEmbedding.of_comp {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]
    {f : M →[L] N} {g : N →[L] P} (hgf : IsPositiveEmbedding (g.comp f)) :
    IsPositiveEmbedding f := by
  intro Δ φ hφ v hN
  refine hgf φ hφ v ?_
  have hP := g.realize_of_isPositiveExistential hφ (fun s u ↦ f s (v s u)) BVar.elimNil hN
  rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ g s (BVar.elimNil u))] at hP

/-- Every `L`-isomorphism is a positive embedding. -/
theorem Equiv.isPositiveEmbedding {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (e : M ≃[L] N) : IsPositiveEmbedding e.toHom := by
  intro Δ φ _ v hN
  have h := e.realize_boundedFormula φ v BVar.elimNil
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ e s (BVar.elimNil u))] at h
  exact h.mp hN

/-- A substructure `A : L.Substructure M` is a *positive substructure* when its inclusion
homomorphism `A.subtype.toHom : A.Carrier →[L] M` is a positive embedding. -/
def IsPositiveSubstructure {M : S → Type w₁} [L.MSStructure M] (A : L.Substructure M) : Prop :=
  IsPositiveEmbedding A.subtype.toHom

lemma isPositiveSubstructure_def {M : S → Type w₁} [L.MSStructure M] (A : L.Substructure M) :
    IsPositiveSubstructure A = IsPositiveEmbedding A.subtype.toHom := propext Iff.rfl

@[grind =] lemma isPositiveSubstructure_iff {M : S → Type w₁} [L.MSStructure M]
    {A : L.Substructure M} :
    IsPositiveSubstructure A ↔ IsPositiveEmbedding A.subtype.toHom := Iff.rfl

variable (L) in
/-- The *negative theory* of a multi-sorted `L`-structure `M`: the set of all negative
`L`-sentences satisfied by `M`. -/
def negativeTheory (M : S → Type w₁) [L.MSStructure M] : L.MSTheory :=
  { σ : L.MSSentence | MSBoundedFormula.IsNegative σ ∧ M ⊨ σ }

variable (L) in
lemma negativeTheory_def (M : S → Type w₁) [L.MSStructure M] :
    negativeTheory L M = { σ : L.MSSentence | MSBoundedFormula.IsNegative σ ∧ M ⊨ σ } :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_negativeTheory_iff {M : S → Type w₁} [L.MSStructure M]
    {σ : L.MSSentence} :
    σ ∈ negativeTheory L M ↔ MSBoundedFormula.IsNegative σ ∧ M ⊨ σ := Iff.rfl

/-- Contravariant monotonicity of `negativeTheory` along `L`-homomorphisms. -/
theorem negativeTheory_subset_of_hom {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M →[L] N) :
    negativeTheory L N ⊆ negativeTheory L M := by
  rintro σ ⟨⟨ψ, hψ, rfl⟩, hN⟩
  refine ⟨⟨ψ, hψ, rfl⟩, fun hM ↦ hN ?_⟩
  have h := f.realize_of_isPositiveExistential hψ (fun _ ↦ Empty.elim) BVar.elimNil hM
  have hv : (fun s (a : Empty) ↦ f s (Empty.elim a)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  rwa [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at h

/-- Positive embeddings preserve the negative theory identically. -/
theorem negativeTheory_eq_of_isPositiveEmbedding {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {f : M →[L] N} (hf : IsPositiveEmbedding f) :
    negativeTheory L N = negativeTheory L M := by
  refine Set.Subset.antisymm (negativeTheory_subset_of_hom f) ?_
  rintro σ ⟨⟨ψ, hψ, rfl⟩, hM⟩
  exact ⟨⟨ψ, hψ, rfl⟩, fun hN ↦ hM ((hf.realize_sentence_iff hψ).mpr hN)⟩

/-- For any map `f : ∀ s, M s → N s`, the `L[[M]]`-negative theory of `(N, withConstants f)` equals
that of `(M, selfExpansion L M)` iff `f` underlies a positive embedding `M →[L] N`. -/
theorem isPositiveEmbedding_iff_negativeTheory_selfExpansion_eq
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (f : ∀ s, M s → N s) :
    (@negativeTheory S L[[M]] N (MSStructure.withConstants (L := L) f) =
        @negativeTheory S L[[M]] M (selfExpansion L M)) ↔
      ∃ g : M →[L] N, (∀ s x, g s x = f s x) ∧ IsPositiveEmbedding g := by
  let _ : L[[M]].MSStructure M := selfExpansion L M
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hpos : ∀ (σ : L[[M]].MSSentence), σ.IsPositiveExistential →
        (@MSSentence.Realize S L[[M]] M (selfExpansion L M) σ ↔
          @MSSentence.Realize S L[[M]] N (MSStructure.withConstants (L := L) f) σ) := by
      intro σ hσ
      have hneg : MSBoundedFormula.IsNegative (∼σ) := ⟨σ, hσ, rfl⟩
      have hmem := Set.ext_iff.mp hEq (∼σ)
      let _ : L[[M]].MSStructure N := MSStructure.withConstants (L := L) f
      simp only [mem_negativeTheory_iff, hneg, true_and, MSSentence.realize_not] at hmem
      exact not_iff_not.mp hmem.symm
    have hat : @MSTheory.Models S L[[M]] N (MSStructure.withConstants (L := L) f)
        (atomicDiagram L M) := by
      intro σ ⟨hAt, hM⟩
      have hσ : σ.IsPositiveExistential := by
        rcases hAt with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> [exact .equal _ _; exact .rel _ _]
      exact (hpos σ hσ).mp hM
    refine ⟨homOfModelsAtomicDiagram f hat, fun _ _ ↦ rfl, fun {Δ} φ hφ v hN ↦ ?_⟩
    let σ : L[[M]].MSSentence :=
      MSSentence.constantsVarsEquiv.symm (φ.relabelFree fun ⦃s⦄ u ↦ v s u)
    have hσ_PE : σ.IsPositiveExistential := by
      rw [← MSBoundedFormula.isPositiveExistential_constantsVarsEquiv_sentence_iff,
        _root_.Equiv.apply_symm_apply]
      exact MSBoundedFormula.IsPositiveExistential.relabelFree _ hφ
    have hσ_N : @MSSentence.Realize S L[[M]] N (MSStructure.withConstants (L := L) f) σ := by
      rw [← MSSentence.realize_constantsVarsEquiv (L := L) f σ, _root_.Equiv.apply_symm_apply,
        MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]; exact hN
    have hσ_M : @MSSentence.Realize S L[[M]] M (selfExpansion L M) σ := (hpos σ hσ_PE).mpr hσ_N
    rwa [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) σ,
      _root_.Equiv.apply_symm_apply, MSFormula.realize_iff,
      MSBoundedFormula.realize_relabelFree] at hσ_M
  · rintro ⟨g, hgf, hg⟩
    have hfun : (g : ∀ s, M s → N s) = f := funext fun s ↦ funext fun x ↦ hgf s x
    let _ : L[[M]].MSStructure N := MSStructure.withConstants (L := L) f
    ext σ; simp only [mem_negativeTheory_iff]
    refine and_congr_right fun hneg ↦ ?_; rcases hneg with ⟨ψ, hψ, rfl⟩
    rw [MSSentence.realize_not, MSSentence.realize_not, not_iff_not]
    have hψ' : (MSSentence.constantsVarsEquiv ψ).IsPositiveExistential :=
      (MSBoundedFormula.isPositiveExistential_constantsVarsEquiv_sentence_iff ψ).mpr hψ
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) f ψ, selfExpansion_def,
      ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) ψ, ← hfun]
    have h := hg.realize_iff hψ' (fun _ x ↦ x) BVar.elimNil
    rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ g s (BVar.elimNil u))] at h

/-- The *positive counterpart* of a theory `T : L.MSTheory`: the set of all positive existential
sentences whose negation does not lie in `T`. -/
def positiveCounterpart (T : L.MSTheory) : L.MSTheory :=
  { φ : L.MSSentence | φ.IsPositiveExistential ∧ ∼φ ∉ T }

lemma positiveCounterpart_def (T : L.MSTheory) :
    positiveCounterpart T = { φ : L.MSSentence | φ.IsPositiveExistential ∧ ∼φ ∉ T } :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =] lemma mem_positiveCounterpart_iff {T : L.MSTheory} {φ : L.MSSentence} :
    φ ∈ positiveCounterpart T ↔ φ.IsPositiveExistential ∧ ∼φ ∉ T := Iff.rfl

/-- A multi-sorted `L`-structure `M : S → Type w₁` is *positively closed* in `Mod(T)` when
`M ⊨ T` and every homomorphism `M →[L] N` into a model `N : S → Type (max u v w w₁)` of `T` is a
positive embedding. -/
def IsPositivelyClosedMod (T : L.MSTheory) (M : S → Type w₁) [L.MSStructure M] : Prop :=
  M ⊨ T ∧
    ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
      N ⊨ T → ∀ (f : M →[L] N), IsPositiveEmbedding f

lemma isPositivelyClosedMod_def (T : L.MSTheory) (M : S → Type w₁) [L.MSStructure M] :
    IsPositivelyClosedMod T M =
      (M ⊨ T ∧
        ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
          N ⊨ T → ∀ (f : M →[L] N), IsPositiveEmbedding f) := propext Iff.rfl

@[grind =] lemma isPositivelyClosedMod_iff {T : L.MSTheory} {M : S → Type w₁} [L.MSStructure M] :
    IsPositivelyClosedMod T M ↔
      M ⊨ T ∧
        ∀ (N : S → Type (max u v w w₁)) [L.MSStructure N],
          N ⊨ T → ∀ (f : M →[L] N), IsPositiveEmbedding f := Iff.rfl

/-- Every positively closed model of `T` satisfies `T`. -/
theorem IsPositivelyClosedMod.models {T : L.MSTheory} {M : S → Type w₁} [L.MSStructure M]
    (hPC : IsPositivelyClosedMod T M) : M ⊨ T := hPC.1

/-- **Universe-Polymorphic Positive Embedding Property**: if `M` is positively closed for `T`,
then every `L`-homomorphism `f : M →[L] N` into a model `N` of `T` in any universe `w₂` is a
positive embedding. -/
theorem IsPositivelyClosedMod.isPositiveEmbedding_any {T : L.MSTheory}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (hPC : IsPositivelyClosedMod T M) (hN : N ⊨ T) (f : M →[L] N) :
    IsPositiveEmbedding f := by
  let YN : ∀ s, Set (N s) := fun s ↦ Set.range (f s)
  have : ∀ s, Small.{max u v w w₁} (M s) :=
    fun _ ↦ Small.mk' _root_.Equiv.ulift.{max u v w}.symm
  have : ∀ s, Small.{max u v w w₁} ↥(YN s) := fun s ↦ by dsimp [YN]; infer_instance
  obtain ⟨EN, hYEN, hSmN⟩ :=
    exists_elementarySubstructure_le_small.{u, v, w, w₂, w₁} (L := L) N YN
  let eN : ∀ s, EN.Carrier s ≃ Shrink.{max u v w w₁} (EN.Carrier s) :=
    fun s ↦ @equivShrink.{max u v w w₁} (EN.Carrier s) (hSmN s)
  let N₀ : S → Type (max u v w w₁) := fun s ↦ Shrink.{max u v w w₁} (EN.Carrier s)
  let instN₀ : L.MSStructure N₀ := Equiv.inducedStructure (L := L) eN
  let _ := instN₀
  let gN : N₀ ↪ₑ[L] N := EN.subtype.comp (Equiv.ofEquiv eN).symm.toElementaryEmbedding
  have hN₀ : N₀ ⊨ T := fun ξ hξ ↦ (gN.map_sentence ξ).mpr (hN ξ hξ)
  let fSub : M →[L] EN.Carrier :=
    ⟨fun s x ↦ ⟨f s x, hYEN s ⟨x, rfl⟩⟩,
     fun fn ys ↦ Subtype.ext (f.map_fun fn ys),
     fun R ys hR ↦ f.map_rel R ys hR⟩
  let f₀ : M →[L] N₀ := (Equiv.ofEquiv eN).toHom.comp fSub
  have hf₀ : IsPositiveEmbedding f₀ := hPC.2 N₀ hN₀ f₀
  intro Δ φ hφ v hN_φ
  have hfg : (fun s u ↦ gN s (f₀ s (v s u))) = fun s u ↦ f s (v s u) :=
    funext fun s ↦ funext fun u ↦
      congrArg Subtype.val ((eN s).symm_apply_apply ⟨f s (v s u), hYEN s ⟨v s u, rfl⟩⟩)
  rw [← hfg, gN.map_formula φ (fun s u ↦ f₀ s (v s u))] at hN_φ
  exact hf₀ φ hφ v hN_φ

/-- Upward stability of positive closedness: if `M` is positively closed for `T`, `M ⊨ T'`, and
`T ⊆ T'`, then `M` is positively closed for `T'`. -/
theorem IsPositivelyClosedMod.of_subset {T T' : L.MSTheory} {M : S → Type w₁} [L.MSStructure M]
    (hPC : IsPositivelyClosedMod T M) (hM' : M ⊨ T') (hsub : T ⊆ T') :
    IsPositivelyClosedMod T' M :=
  ⟨hM', fun N _ hN f ↦ hPC.2 N (fun σ hσ ↦ hN σ (hsub hσ)) f⟩

end PaperLib.FirstOrder.MSLanguage

end PositiveEmbeddingsAndClosedness

section PositiveLogicWitnesses

universe u v w w₁ z₁

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

private def ppWitness :
    (MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)).MSFormula (fun _ ↦ ULift.{z₁} ℕ) :=
  MSBoundedFormula.ex (ULift.up 0)
    (MSBoundedFormula.equal (s := ULift.up 0) (.var (Sum.inl (ULift.up 0)))
      (.var (Sum.inr .zero)))

/-- Positive witness for `MSBoundedFormula.IsPrimitivePositive`. -/
theorem exists_isPrimitivePositive :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), MSBoundedFormula.IsPrimitivePositive φ :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, ppWitness, .ex _ (.equal _ _)⟩

/-- Negative witness for `MSBoundedFormula.IsPrimitivePositive`. -/
theorem exists_not_isPrimitivePositive :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ MSBoundedFormula.IsPrimitivePositive φ :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat,
    ∼(.equal (s := ULift.up 0) (.var (Sum.inl (ULift.up 0))) (.var (Sum.inl (ULift.up 1)))),
    fun h ↦ MSBoundedFormula.not_isPositiveExistential_not_equal _ _ h.isPositiveExistential⟩

@[instance_reducible] private def instBinRelEmpty (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} ℕ) :=
  ⟨fun f _ ↦ f.elim, fun _ ↦ ∅⟩

@[instance_reducible] private def instBinRelUniv (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} ℕ) :=
  ⟨fun f _ ↦ f.elim, fun _ ↦ Set.univ⟩

/-- Positive witness for `IsPositiveEmbedding` on nontrivial multi-sorted structures. -/
theorem exists_isPositiveEmbedding :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (f : @Hom S L M M inst inst),
      @IsPositiveEmbedding S L M M inst inst f :=
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat, instBinRelUniv S₀,
    @Hom.id S₀ L₀ M₀ (instBinRelUniv S₀), @IsPositiveEmbedding.id S₀ L₀ M₀ (instBinRelUniv S₀)⟩

/-- Negative witness for `IsPositiveEmbedding` on nontrivial multi-sorted structures. -/
theorem exists_not_isPositiveEmbedding :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M N : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : ∀ s, Nontrivial (N s))
      (inst₁ : L.MSStructure M) (inst₂ : L.MSStructure N) (f : @Hom S L M N inst₁ inst₂),
      ¬ @IsPositiveEmbedding S L M N inst₁ inst₂ f := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let N₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₁ : L₀.MSStructure M₀ := instBinRelEmpty S₀
  let inst₂ : L₀.MSStructure N₀ := ⟨fun sym _ ↦ sym.elim, fun _ ↦ Set.univ⟩
  let _ : L₀.MSStructure M₀ := inst₁
  let _ : L₀.MSStructure N₀ := inst₂
  let f : M₀ →[L₀] N₀ :=
    ⟨fun _ _ ↦ ULift.up true, fun sym _ ↦ sym.elim, fun _ _ _ ↦ trivial⟩
  refine ⟨S₀, nontrivial_ulift_nat, L₀, M₀, N₀, fun _ ↦ nontrivial_ulift_nat,
    fun _ ↦ nontrivial_ulift_bool, inst₁, inst₂, f, fun hf ↦ ?_⟩
  let s₀ : S₀ := ULift.up 0
  let R : L₀.Relations 2 (fun _ ↦ s₀) := ULift.up (PLift.up rfl)
  let φ : L₀.MSFormula (BVar [s₀, s₀]) :=
    MSBoundedFormula.rel R (fun i ↦ if i = 0 then .var (Sum.inl .zero) else
      .var (Sum.inl (.succ .zero)))
  let v : ∀ s, BVar [s₀, s₀] s → M₀ s := fun _ _ ↦ ULift.up 0
  exact hf φ (.rel R _) v (Set.mem_univ _)

@[instance_reducible] private def instBinRelNe (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} Bool) where
  funMap f _ := f.elim
  relMap {n σ} _ :=
    { xs | if hn : n = 2 then
        ∃ h : σ (hn ▸ 0) = σ (hn ▸ 1),
          (cast (congrArg (fun _ ↦ ULift.{w₁} Bool) h) (xs (hn ▸ 0))) ≠ xs (hn ▸ 1)
      else False }

/-- Positive witness for `IsPositivelyClosedMod` on nontrivial multi-sorted carriers. -/
theorem exists_isPositivelyClosedMod :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M), @IsPositivelyClosedMod S L T M inst := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₀ : L₀.MSStructure M₀ := instBinRelNe S₀
  let _ : L₀.MSStructure M₀ := inst₀
  let rSym : ∀ (σ : Fin 2 → S₀), L₀.Relations 2 σ := fun _ ↦ ULift.up (PLift.up rfl)
  let irreflAx : S₀ → L₀.MSSentence := fun s ↦
    (∼(MSBoundedFormula.rel (rSym (fun _ ↦ s)) (fun _ ↦ .var (Sum.inr .zero)))).all s
  let leTwoAx : S₀ → L₀.MSSentence := fun s ↦
    (((MSBoundedFormula.equal (Γ := [s, s, s])
        (.var (Sum.inr .zero)) (.var (Sum.inr (.succ .zero))) ⊔
      MSBoundedFormula.equal (Γ := [s, s, s])
        (.var (Sum.inr .zero)) (.var (Sum.inr (.succ (.succ .zero))))) ⊔
      MSBoundedFormula.equal (Γ := [s, s, s])
        (.var (Sum.inr (.succ .zero))) (.var (Sum.inr (.succ (.succ .zero))))).all s).alls [s, s]
  let diffSortAx : S₀ → S₀ → L₀.MSSentence := fun s₁ s₂ ↦
    ((∼(MSBoundedFormula.rel (rSym ![s₁, s₂])
      (Fin.cases (.var (Sum.inr .zero)) fun j ↦
        Fin.cases (.var (Sum.inr (.succ .zero))) (fun k ↦ k.elim0) j))).all s₁).all s₂
  let T₀ : L₀.MSTheory :=
    { σ | (∃ s : S₀, σ = irreflAx s) ∨ (∃ s : S₀, σ = leTwoAx s) ∨
      (∃ s₁ s₂ : S₀, s₁ ≠ s₂ ∧ σ = diffSortAx s₁ s₂) }
  have hM₀ : M₀ ⊨ T₀ := by
    rintro σ (⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s₁, s₂, hne, rfl⟩)
    · intro a ha; change ∃ h : s = s, _ at ha; exact ha.2 rfl
    · rw [MSSentence.realize_iff, MSBoundedFormula.realize_alls]; intro ys a
      simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_equal,
        MSTerm.realize_var, Sum.elim_inr, BVar.appendVals_zero, BVar.appendVals_succ,
        BVar.cons_zero, BVar.cons_succ]
      rcases a with ⟨_ | _⟩ <;> rcases ys s .zero with ⟨_ | _⟩ <;>
        rcases ys s (.succ .zero) with ⟨_ | _⟩ <;> simp
    · intro b a hab; change ∃ h : s₁ = s₂, _ at hab; exact hne hab.1
  refine ⟨S₀, nontrivial_ulift_nat, L₀, T₀, M₀, fun _ ↦ nontrivial_ulift_bool, inst₀, hM₀, ?_⟩
  intro N instN hN f
  have hfinj : ∀ s : S₀, Function.Injective (f s) := by
    intro s x y hxy; by_contra hne
    let tup : Fin 2 → M₀ s := fun i ↦ if i = 0 then x else y
    have hrelM : tup ∈ MSStructure.relMap (rSym (fun _ ↦ s)) := by
      change ∃ h : s = s, _; exact ⟨rfl, hne⟩
    have hrelN := f.map_rel (rSym (fun _ ↦ s)) tup hrelM
    apply hN (irreflAx s) (Or.inl ⟨s, rfl⟩) (f s x)
    have hEq : (fun i : Fin 2 ↦ f s (tup i)) = fun _ ↦ f s x := by
      funext i; rcases i with ⟨i, hi⟩
      match i with | 0 => rfl | 1 => exact hxy.symm | _ + 2 => omega
    change (fun _ : Fin 2 ↦ f s x) ∈ MSStructure.relMap (rSym (fun _ ↦ s)); rwa [← hEq]
  have hfsurj : ∀ s : S₀, Function.Surjective (f s) := by
    intro s y
    have hle := hN (leTwoAx s) (Or.inr (Or.inl ⟨s, rfl⟩))
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_alls] at hle
    let ys : ∀ r, BVar [s, s] r → N r := fun _ u ↦
      match u with | .zero => f s (ULift.up true) | .succ .zero => f s (ULift.up false)
    have hcases := hle ys y
    have hne : f s (ULift.up false) ≠ f s (ULift.up true) :=
      fun h ↦ Bool.false_ne_true (ULift.up.inj (hfinj s h))
    simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_equal,
      MSTerm.realize_var, Sum.elim_inr, BVar.appendVals_zero, BVar.appendVals_succ,
      BVar.cons_zero, BVar.cons_succ] at hcases
    rcases hcases with (h1 | h2) | h3
    · exact ⟨ULift.up true, h1.symm⟩
    · exact ⟨ULift.up false, h2.symm⟩
    · exact False.elim (hne h3.symm)
  have hrel_iff : ∀ {n} {σ : Fin n → S₀} (R : L₀.Relations n σ) (xs : ∀ i, M₀ (σ i)),
      (fun i ↦ f (σ i) (xs i)) ∈ instN.relMap R ↔ xs ∈ inst₀.relMap R := by
    intro n σ R xs; refine ⟨fun hN_rel ↦ ?_, fun hM_rel ↦ f.map_rel R xs hM_rel⟩
    rcases R with ⟨⟨hn⟩⟩; subst hn
    have htrans : ∀ (τ₁ τ₂ : Fin 2 → S₀), τ₁ = τ₂ →
        ∀ (y₁ : ∀ i, N (τ₁ i)) (y₂ : ∀ i, N (τ₂ i)), (∀ i, y₁ i ≍ y₂ i) →
        y₂ ∈ instN.relMap (rSym τ₂) → y₁ ∈ instN.relMap (rSym τ₁) := by
      intro τ₁ τ₂ hτ y₁ y₂ hy hmem; subst hτ; exact (funext fun i ↦ eq_of_heq (hy i)) ▸ hmem
    have hσeq : σ 0 = σ 1 := by
      by_contra hne
      apply hN (diffSortAx (σ 0) (σ 1)) (Or.inr (Or.inr ⟨σ 0, σ 1, hne, rfl⟩))
        (f (σ 1) (xs 1)) (f (σ 0) (xs 0))
      have hσ : ![σ 0, σ 1] = σ := by
        funext i; rcases i with ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
      exact htrans ![σ 0, σ 1] σ hσ _ (fun i ↦ f (σ i) (xs i)) (fun i ↦ by
        rcases i with ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | _ + 2 => omega) hN_rel
    refine ⟨hσeq, fun hEq ↦ ?_⟩
    apply hN (irreflAx (σ 1)) (Or.inl ⟨σ 1, rfl⟩) (f (σ 1) (xs 1))
    have hfx : f (σ 0) (xs 0) ≍ f (σ 1) (xs 1) := by
      have hc : ∀ (a b : S₀) (h : a = b) (x : M₀ a) (y : M₀ b),
          (cast (congrArg (fun _ ↦ ULift.{w₁} Bool) h) x = y) → f a x ≍ f b y := by
        intro a b h x y heq; subst h; exact heq_of_eq (congrArg (f a) heq)
      exact hc (σ 0) (σ 1) hσeq (xs 0) (xs 1) hEq
    have hσ : (fun _ : Fin 2 ↦ σ 1) = σ := by
      funext i; rcases i with ⟨i, hi⟩
      match i with | 0 => exact hσeq.symm | 1 => rfl | _ + 2 => omega
    exact htrans (fun _ ↦ σ 1) σ hσ _ _ (fun i ↦ by
      rcases i with ⟨i, hi⟩; match i with | 0 => exact hfx.symm | 1 => rfl | _ + 2 => omega)
      hN_rel
  let e : M₀ ≃[L₀] N :=
    { toEquiv := fun s ↦ _root_.Equiv.ofBijective (f s) ⟨hfinj s, hfsurj s⟩
      map_fun' := fun sym _ ↦ sym.elim, map_rel' := fun R xs ↦ hrel_iff R xs }
  have he_eq : e.toHom = f := by ext s x; rfl
  rw [← he_eq]; exact @Equiv.isPositiveEmbedding S₀ L₀ M₀ N inst₀ instN e

/-- Negative witness for `IsPositivelyClosedMod` on nontrivial multi-sorted carriers. -/
theorem exists_not_isPositivelyClosedMod :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M), ¬ @IsPositivelyClosedMod S L T M inst := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  refine ⟨S₀, nontrivial_ulift_nat, L₀, ∅, M₀, fun _ ↦ nontrivial_ulift_nat,
    instBinRelEmpty S₀, fun hPC ↦ ?_⟩
  let _ : L₀.MSStructure M₀ := instBinRelEmpty S₀
  let N₀ : S₀ → Type (max u v w w₁) := fun _ ↦ ULift.{max u v w w₁} ℕ
  let instN : L₀.MSStructure N₀ := ⟨fun f _ ↦ f.elim, fun _ ↦ Set.univ⟩
  let _ : L₀.MSStructure N₀ := instN
  let f : M₀ →[L₀] N₀ :=
    ⟨fun _ x ↦ ULift.up x.down, fun sym _ ↦ sym.elim, fun _ _ _ ↦ trivial⟩
  have hf : IsPositiveEmbedding f := hPC.2 N₀ (fun _ h ↦ False.elim h) f
  let s₀ : S₀ := ULift.up 0
  let R : L₀.Relations 2 (fun _ ↦ s₀) := ULift.up (PLift.up rfl)
  let φ : L₀.MSFormula (BVar [s₀, s₀]) :=
    MSBoundedFormula.rel R (fun i ↦ if i = 0 then .var (Sum.inl .zero) else
      .var (Sum.inl (.succ .zero)))
  let v : ∀ s, BVar [s₀, s₀] s → M₀ s := fun _ _ ↦ ULift.up 0
  exact hf φ (.rel R _) v trivial

end PaperLib.FirstOrder.MSLanguage

end PositiveLogicWitnesses
