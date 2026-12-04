module

public import PaperLib.Order.Closure.FormalConceptDuquenne.DuquenneGuiguesBase
public import PaperLib.Order.CompleteLattice.FormalConcept
public import Mathlib.Data.Finset.Max
import PaperLib.Order.CompleteLattice.CompleteIrreducible
import PaperLib.Order.CompleteLattice.ContextClosure
import PaperLib.Order.Closure.ImplicationalBase.ClosureSystem
import PaperLib.Order.Closure.ImplicationalBase.Defs
import PaperLib.Order.Closure.ImplicationalBase.Optimality
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Quot
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Concept
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.RelClasses
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Formal Concept Lattices, Ganter–Wille Theorem, Guigues–Duquenne Basis, and Next-Closure

This module develops Ganter–Wille Formal Concept Analysis for binary incidence contexts
`(G, M, I)` and attribute-implication closure theories under standard Lean axioms, reusing
canonical carriers from `Mathlib.Order.Concept`, `CompleteIrreducible`, `ContextClosure`,
`FormalConcept`, `ImplicationalBase`, and `DuquenneGuiguesBase`.

## Main Results

- **Galois Connections & Canonical Concept API**: `FormalConcept G M I` (`abbrev` for
  `Concept G M I`), `conceptGaloisConnection`, `objectConcept`, `attributeConcept`,
  `objectConcept_le_attributeConcept_iff`, and Galois order isomorphisms onto
  `(extentClosure I).Closeds` and `((intentClosure I).Closeds)ᵒᵈ`.
- **Clarification & Context Morphisms**: `clarifiedContext` quotienting duplicate objects
  and attributes with `clarifiedConceptOrderIso`, plus Galois-compatible `ContextMorphism`
  pairs `(f : G₁ → G₂, g : M₂ → M₁)` inducing an adjunction `GaloisConnection φ.map φ.comap`
  preserving arbitrary joins and meets.
- **Ganter–Wille Fundamental Theorem**: `ganterWille_fundamentalTheorem_conceptLattice` and
  standard-context representation `finiteCompleteLatticeStandardContextOrderIso` on
  `CompleteSupIrred` × `CompleteInfIrred`.
- **Guigues–Duquenne Minimum Basis**: `intentClosureSystem`, `IsPseudoIntent`,
  `duquenneGuiguesCanonicalBase`, `isPseudoIntent_recursive_iff`, and
  `duquenneGuigues_pseudoIntent_minimumBasis` establishing soundness, Armstrong completeness,
  exact cardinality, and global minimum cardinality.
- **Lectic Order & Ganter's Next-Closure Algorithm**: `lecticLT` proved to satisfy
  `IsStrictTotalOrder`, `lecticPlus`, `nextClosureStep`, and `ganter_nextClosure_thm`
  showing `nextClosureStep` computes the unique lectically least closed set strictly above `A`.
- **Non-Vacuity & Sharpness Witnesses**: Concrete witnesses on `Fin 4` and `Fin 3`
  demonstrating clarification reduction, context morphisms, strict minimality over a reduced
  non-minimum base, and lectic enumeration via `nextClosureStep`.
-/

public section

namespace PaperLib.Order.AntichainConceptContinuous

open _root_.Order

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

section ConceptAPI

variable {G : Type u} {M : Type v}

/-- The formal concept lattice `𝔅(G, M, I)` of a formal context `I : G → M → Prop`,
reusing Mathlib's `Concept G M I` along with its `CompleteLattice` structure. -/
abbrev FormalConcept (G : Type u) (M : Type v) (I : G → M → Prop) : Type (max u v) :=
  Concept G M I

/-- The antitone Galois connection `(·' , ·')` between subsets of objects and subsets
of attributes induced by a formal context `I : G → M → Prop`. -/
theorem conceptGaloisConnection (I : G → M → Prop) :
    GaloisConnection (OrderDual.toDual ∘ upperPolar I) (lowerPolar I ∘ OrderDual.ofDual) :=
  gc_upperPolar_lowerPolar I

/-- The dual antitone Galois connection between subsets of attributes and subsets of
objects induced by a formal context `I : G → M → Prop`. -/
theorem conceptDualGaloisConnection (I : G → M → Prop) :
    GaloisConnection (OrderDual.toDual ∘ lowerPolar I) (upperPolar I ∘ OrderDual.ofDual) :=
  gc_lowerPolar_upperPolar I

/-- The object concept `γ(g)` associated to an object `g : G`. -/
def objectConcept (I : G → M → Prop) (g : G) : FormalConcept G M I := Concept.ofObject I g

/-- The attribute concept `μ(m)` associated to an attribute `m : M`. -/
def attributeConcept (I : G → M → Prop) (m : M) : FormalConcept G M I := Concept.ofAttribute I m

theorem objectConcept_def (I : G → M → Prop) (g : G) :
    objectConcept I g = Concept.ofObject I g := by rfl

theorem attributeConcept_def (I : G → M → Prop) (m : M) :
    attributeConcept I m = Concept.ofAttribute I m := by rfl

@[simp] theorem objectConcept_extent (I : G → M → Prop) (g : G) :
    (objectConcept I g).extent = lowerPolar I (upperPolar I {g}) := by rfl

@[simp] theorem objectConcept_intent (I : G → M → Prop) (g : G) :
    (objectConcept I g).intent = upperPolar I {g} := by
  simp [objectConcept, Concept.ofObject, Concept.ofObjects]

@[simp] theorem attributeConcept_extent (I : G → M → Prop) (m : M) :
    (attributeConcept I m).extent = lowerPolar I {m} := by
  simp [attributeConcept, Concept.ofAttribute, Concept.ofAttributes]

@[simp] theorem attributeConcept_intent (I : G → M → Prop) (m : M) :
    (attributeConcept I m).intent = upperPolar I (lowerPolar I {m}) := by rfl

theorem mem_objectConcept_intent_iff (I : G → M → Prop) (g : G) (m : M) :
    m ∈ (objectConcept I g).intent ↔ I g m := by simp [mem_upperPolar_singleton]

theorem mem_attributeConcept_extent_iff (I : G → M → Prop) (g : G) (m : M) :
    g ∈ (attributeConcept I m).extent ↔ I g m := by simp [mem_lowerPolar_singleton]

theorem objectConcept_le_iff (I : G → M → Prop) (g : G) (c : FormalConcept G M I) :
    objectConcept I g ≤ c ↔ g ∈ c.extent := by
  rw [objectConcept_def, Concept.ofObject, Concept.ofObjects_le_iff, Set.singleton_subset_iff]

theorem le_attributeConcept_iff (I : G → M → Prop) (c : FormalConcept G M I) (m : M) :
    c ≤ attributeConcept I m ↔ m ∈ c.intent := by
  rw [attributeConcept_def, Concept.ofAttribute, Concept.le_ofAttributes_iff,
    Set.singleton_subset_iff]

@[simp] theorem objectConcept_le_attributeConcept_iff (I : G → M → Prop) (g : G) (m : M) :
    objectConcept I g ≤ attributeConcept I m ↔ I g m := Concept.ofObject_le_ofAttribute_iff

theorem formalConcept_le_iff_extent (I : G → M → Prop) (c d : FormalConcept G M I) :
    c ≤ d ↔ c.extent ⊆ d.extent := Concept.extent_subset_extent_iff.symm

theorem formalConcept_le_iff_intent (I : G → M → Prop) (c d : FormalConcept G M I) :
    c ≤ d ↔ d.intent ⊆ c.intent := Concept.intent_subset_intent_iff.symm

/-- `A` is an extent of `I` iff it is the extent of some formal concept. -/
theorem isExtent_iff_exists_formalConcept (I : G → M → Prop) (A : Set G) :
    IsExtent I A ↔ ∃ c : FormalConcept G M I, c.extent = A := Concept.isExtent_iff_exists_concept

/-- `B` is an intent of `I` iff it is the intent of some formal concept. -/
theorem isIntent_iff_exists_formalConcept (I : G → M → Prop) (B : Set M) :
    IsIntent I B ↔ ∃ c : FormalConcept G M I, c.intent = B := Concept.isIntent_iff_exists_concept

/-- Order isomorphism between `FormalConcept G M I` and the closed sets of `extentClosure I`. -/
def formalConceptOrderIsoExtentCloseds (I : G → M → Prop) :
    FormalConcept G M I ≃o (extentClosure I).Closeds := Concept.conceptOrderIsoExtentCloseds I

theorem formalConceptOrderIsoExtentCloseds_def (I : G → M → Prop) :
    formalConceptOrderIsoExtentCloseds I = Concept.conceptOrderIsoExtentCloseds I := by rfl

@[simp] theorem formalConceptOrderIsoExtentCloseds_apply (I : G → M → Prop)
    (c : FormalConcept G M I) :
    (formalConceptOrderIsoExtentCloseds I c : Set G) = c.extent :=
  Concept.conceptOrderIsoExtentCloseds_apply I c

@[simp] theorem formalConceptOrderIsoExtentCloseds_symm_apply (I : G → M → Prop)
    (s : (extentClosure I).Closeds) :
    (formalConceptOrderIsoExtentCloseds I).symm s =
      Concept.ofIsExtent I s.1 (Order.isExtent_iff.2 s.2) :=
  Concept.conceptOrderIsoExtentCloseds_symm_apply I s

/-- Order isomorphism between `FormalConcept G M I` and the dual of `(intentClosure I).Closeds`. -/
def formalConceptOrderIsoIntentClosedsDual (I : G → M → Prop) :
    FormalConcept G M I ≃o ((intentClosure I).Closeds)ᵒᵈ :=
  Concept.conceptOrderIsoIntentClosedsDual I

theorem formalConceptOrderIsoIntentClosedsDual_def (I : G → M → Prop) :
    formalConceptOrderIsoIntentClosedsDual I = Concept.conceptOrderIsoIntentClosedsDual I := by rfl

@[simp] theorem formalConceptOrderIsoIntentClosedsDual_apply (I : G → M → Prop)
    (c : FormalConcept G M I) :
    ((OrderDual.ofDual (formalConceptOrderIsoIntentClosedsDual I c) :
      (intentClosure I).Closeds) : Set M) = c.intent :=
  Concept.conceptOrderIsoIntentClosedsDual_apply I c

@[simp] theorem formalConceptOrderIsoIntentClosedsDual_symm_apply (I : G → M → Prop)
    (t : ((intentClosure I).Closeds)ᵒᵈ) :
    (formalConceptOrderIsoIntentClosedsDual I).symm t =
      Concept.ofIsIntent I (OrderDual.ofDual t).1 (Order.isIntent_iff.2 (OrderDual.ofDual t).2) :=
  Concept.conceptOrderIsoIntentClosedsDual_symm_apply I t

/-- Canonical duality order isomorphism between closed extents and closed intents. -/
def extentClosedsOrderIsoIntentClosedsDual (I : G → M → Prop) :
    (extentClosure I).Closeds ≃o ((intentClosure I).Closeds)ᵒᵈ :=
  Order.extentClosedsOrderIsoIntentClosedsDual I

theorem extentClosedsOrderIsoIntentClosedsDual_def (I : G → M → Prop) :
    extentClosedsOrderIsoIntentClosedsDual I =
      Order.extentClosedsOrderIsoIntentClosedsDual I := by rfl

theorem formalConceptOrderIsoExtentCloseds_trans (I : G → M → Prop) :
    (formalConceptOrderIsoExtentCloseds I).trans (extentClosedsOrderIsoIntentClosedsDual I) =
      formalConceptOrderIsoIntentClosedsDual I :=
  Concept.conceptOrderIsoExtentCloseds_trans I

end ConceptAPI

section ClarificationAndMorphisms

variable {G : Type u} {M : Type v}

/-- Object clarification equivalence relation: two objects are equivalent iff they share
the same attribute intent. -/
def objectSetoid (I : G → M → Prop) : Setoid G where
  r g₁ g₂ := upperPolar I {g₁} = upperPolar I {g₂}
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Attribute clarification equivalence relation: two attributes are equivalent iff they
share the same object extent. -/
def attributeSetoid (I : G → M → Prop) : Setoid M where
  r m₁ m₂ := lowerPolar I {m₁} = lowerPolar I {m₂}
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem objectSetoid_rel_iff (I : G → M → Prop) {g₁ g₂ : G} :
    (objectSetoid I).r g₁ g₂ ↔ upperPolar I {g₁} = upperPolar I {g₂} := Iff.rfl

theorem attributeSetoid_rel_iff (I : G → M → Prop) {m₁ m₂ : M} :
    (attributeSetoid I).r m₁ m₂ ↔ lowerPolar I {m₁} = lowerPolar I {m₂} := Iff.rfl

/-- Pointwise characterization of object clarification equivalence. -/
theorem objectSetoid_rel_iff_forall (I : G → M → Prop) {g₁ g₂ : G} :
    (objectSetoid I).r g₁ g₂ ↔ ∀ m : M, I g₁ m ↔ I g₂ m := by
  simp [objectSetoid_rel_iff, Set.ext_iff, mem_upperPolar_singleton]

/-- Pointwise characterization of attribute clarification equivalence. -/
theorem attributeSetoid_rel_iff_forall (I : G → M → Prop) {m₁ m₂ : M} :
    (attributeSetoid I).r m₁ m₂ ↔ ∀ g : G, I g m₁ ↔ I g m₂ := by
  simp [attributeSetoid_rel_iff, Set.ext_iff, mem_lowerPolar_singleton]

private theorem clarifiedContext_wellDefined (I : G → M → Prop) {g₁ g₂ : G} {m₁ m₂ : M}
    (hg : (objectSetoid I).r g₁ g₂) (hm : (attributeSetoid I).r m₁ m₂) :
    I g₁ m₁ = I g₂ m₂ :=
  propext (((objectSetoid_rel_iff_forall I).1 hg m₁).trans
    ((attributeSetoid_rel_iff_forall I).1 hm g₂))

/-- The clarified formal context obtained by quotienting `G` by `objectSetoid I` and `M`
by `attributeSetoid I`. -/
def clarifiedContext (I : G → M → Prop) :
    Quotient (objectSetoid I) → Quotient (attributeSetoid I) → Prop :=
  Quotient.lift₂ I (fun _ _ _ _ hg hm ↦ clarifiedContext_wellDefined I hg hm)

@[simp] theorem clarifiedContext_mk (I : G → M → Prop) (g : G) (m : M) :
    clarifiedContext I (Quotient.mk (objectSetoid I) g) (Quotient.mk (attributeSetoid I) m) ↔
      I g m := Iff.rfl

/-- Distinct object classes in `clarifiedContext I` have distinct attribute intents. -/
theorem clarifiedContext_objectClarified (I : G → M → Prop)
    (q₁ q₂ : Quotient (objectSetoid I))
    (h : upperPolar (clarifiedContext I) {q₁} = upperPolar (clarifiedContext I) {q₂}) :
    q₁ = q₂ := by
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | h g₁ g₂ =>
    refine Quotient.sound ((objectSetoid_rel_iff_forall I).2 fun m ↦ ?_)
    simpa [mem_upperPolar_singleton] using congrArg (Quotient.mk (attributeSetoid I) m ∈ ·) h

/-- Distinct attribute classes in `clarifiedContext I` have distinct object extents. -/
theorem clarifiedContext_attributeClarified (I : G → M → Prop)
    (q₁ q₂ : Quotient (attributeSetoid I))
    (h : lowerPolar (clarifiedContext I) {q₁} = lowerPolar (clarifiedContext I) {q₂}) :
    q₁ = q₂ := by
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | h m₁ m₂ =>
    refine Quotient.sound ((attributeSetoid_rel_iff_forall I).2 fun g ↦ ?_)
    simpa [mem_lowerPolar_singleton] using congrArg (Quotient.mk (objectSetoid I) g ∈ ·) h

private theorem extent_saturated (I : G → M → Prop) (c : FormalConcept G M I) {g₁ g₂ : G}
    (hg : (objectSetoid I).r g₁ g₂) (hg₁ : g₁ ∈ c.extent) : g₂ ∈ c.extent := by
  rw [← c.lowerPolar_intent, mem_lowerPolar_iff]
  exact fun m hm ↦ ((objectSetoid_rel_iff_forall I).1 hg m).1 (c.rel_extent_intent hg₁ hm)

private theorem intent_saturated (I : G → M → Prop) (c : FormalConcept G M I) {m₁ m₂ : M}
    (hm : (attributeSetoid I).r m₁ m₂) (hm₁ : m₁ ∈ c.intent) : m₂ ∈ c.intent := by
  rw [← c.upperPolar_extent, mem_upperPolar_iff]
  exact fun g hg ↦ ((attributeSetoid_rel_iff_forall I).1 hm g).1 (c.rel_extent_intent hg hm₁)

private theorem upperPolar_clarified_image (I : G → M → Prop) (c : FormalConcept G M I) :
    upperPolar (clarifiedContext I) (Quotient.mk (objectSetoid I) '' c.extent) =
      Quotient.mk (attributeSetoid I) '' c.intent := by
  ext q; induction q using Quotient.inductionOn with
  | h m =>
    rw [mem_upperPolar_iff]
    exact ⟨fun hq ↦ ⟨m, by
        rw [← c.upperPolar_extent, mem_upperPolar_iff]
        exact fun g hg ↦ (clarifiedContext_mk I g m).1 (hq ⟨g, hg, rfl⟩), rfl⟩,
      fun ⟨_, hm', hmEq⟩ _ ⟨g, hg, hgEq⟩ ↦ hgEq ▸ (clarifiedContext_mk I g m).2
        (c.rel_extent_intent hg (intent_saturated I c (Quotient.exact hmEq) hm'))⟩

private theorem lowerPolar_clarified_image (I : G → M → Prop) (c : FormalConcept G M I) :
    lowerPolar (clarifiedContext I) (Quotient.mk (attributeSetoid I) '' c.intent) =
      Quotient.mk (objectSetoid I) '' c.extent := by
  ext q; induction q using Quotient.inductionOn with
  | h g =>
    rw [mem_lowerPolar_iff]
    exact ⟨fun hq ↦ ⟨g, by
        rw [← c.lowerPolar_intent, mem_lowerPolar_iff]
        exact fun m hm ↦ (clarifiedContext_mk I g m).1 (hq ⟨m, hm, rfl⟩), rfl⟩,
      fun ⟨_, hg', hgEq⟩ _ ⟨m, hm, hmEq⟩ ↦ hmEq ▸ (clarifiedContext_mk I g m).2
        (c.rel_extent_intent (extent_saturated I c (Quotient.exact hgEq) hg') hm)⟩

private theorem upperPolar_clarified_preimage (I : G → M → Prop)
    (d : FormalConcept (Quotient (objectSetoid I)) (Quotient (attributeSetoid I))
      (clarifiedContext I)) :
    upperPolar I (Quotient.mk (objectSetoid I) ⁻¹' d.extent) =
      Quotient.mk (attributeSetoid I) ⁻¹' d.intent := by
  ext m; rw [mem_upperPolar_iff, Set.mem_preimage, ← d.upperPolar_extent, mem_upperPolar_iff]
  refine ⟨fun h q hq ↦ ?_, fun h g hg ↦ (clarifiedContext_mk I g m).1 (h hg)⟩
  induction q using Quotient.inductionOn with
  | h g => exact (clarifiedContext_mk I g m).2 (h hq)

private theorem lowerPolar_clarified_preimage (I : G → M → Prop)
    (d : FormalConcept (Quotient (objectSetoid I)) (Quotient (attributeSetoid I))
      (clarifiedContext I)) :
    lowerPolar I (Quotient.mk (attributeSetoid I) ⁻¹' d.intent) =
      Quotient.mk (objectSetoid I) ⁻¹' d.extent := by
  ext g; rw [mem_lowerPolar_iff, Set.mem_preimage, ← d.lowerPolar_intent, mem_lowerPolar_iff]
  refine ⟨fun h q hq ↦ ?_, fun h m hm ↦ (clarifiedContext_mk I g m).1 (h hm)⟩
  induction q using Quotient.inductionOn with
  | h m => exact (clarifiedContext_mk I g m).2 (h hq)

/-- Order isomorphism between `FormalConcept G M I` and the concept lattice of the
clarified context `(G / ~, M / ~, clarifiedContext I)`. -/
def clarifiedConceptOrderIso (I : G → M → Prop) :
    FormalConcept G M I ≃o
      FormalConcept (Quotient (objectSetoid I)) (Quotient (attributeSetoid I))
        (clarifiedContext I) where
  toFun c :=
    ⟨Quotient.mk (objectSetoid I) '' c.extent, Quotient.mk (attributeSetoid I) '' c.intent,
      upperPolar_clarified_image I c, lowerPolar_clarified_image I c⟩
  invFun d :=
    ⟨Quotient.mk (objectSetoid I) ⁻¹' d.extent, Quotient.mk (attributeSetoid I) ⁻¹' d.intent,
      upperPolar_clarified_preimage I d, lowerPolar_clarified_preimage I d⟩
  left_inv c := by
    apply Concept.ext; ext g; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨_, hg', h⟩ ↦ extent_saturated I c (Quotient.exact h) hg', fun hg ↦ ⟨g, hg, rfl⟩⟩
  right_inv d := by
    apply Concept.ext; ext q; induction q using Quotient.inductionOn with
    | h g =>
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨_, hg', h⟩ ↦ h ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩
  map_rel_iff' {c₁ c₂} := by
    change Quotient.mk (objectSetoid I) '' c₁.extent ⊆
      Quotient.mk (objectSetoid I) '' c₂.extent ↔ c₁ ≤ c₂
    rw [formalConcept_le_iff_extent]
    exact ⟨fun h g hg ↦ let ⟨_, hg', hEq⟩ := h ⟨g, hg, rfl⟩
      extent_saturated I c₂ (Quotient.exact hEq) hg', Set.image_mono⟩

@[simp] theorem clarifiedConceptOrderIso_apply_extent (I : G → M → Prop)
    (c : FormalConcept G M I) :
    (clarifiedConceptOrderIso I c).extent = Quotient.mk (objectSetoid I) '' c.extent := by rfl

@[simp] theorem clarifiedConceptOrderIso_apply_intent (I : G → M → Prop)
    (c : FormalConcept G M I) :
    (clarifiedConceptOrderIso I c).intent = Quotient.mk (attributeSetoid I) '' c.intent := by rfl

@[simp] theorem clarifiedConceptOrderIso_symm_apply_extent (I : G → M → Prop)
    (d : FormalConcept (Quotient (objectSetoid I)) (Quotient (attributeSetoid I))
      (clarifiedContext I)) :
    ((clarifiedConceptOrderIso I).symm d).extent =
      Quotient.mk (objectSetoid I) ⁻¹' d.extent := by rfl

@[simp] theorem clarifiedConceptOrderIso_symm_apply_intent (I : G → M → Prop)
    (d : FormalConcept (Quotient (objectSetoid I)) (Quotient (attributeSetoid I))
      (clarifiedContext I)) :
    ((clarifiedConceptOrderIso I).symm d).intent =
      Quotient.mk (attributeSetoid I) ⁻¹' d.intent := by rfl

/-- Clarification maps each object concept `γ(g)` to the object concept of `[g]`. -/
theorem clarifiedConceptOrderIso_apply_objectConcept (I : G → M → Prop) (g : G) :
    clarifiedConceptOrderIso I (objectConcept I g) =
      objectConcept (clarifiedContext I) (Quotient.mk (objectSetoid I) g) := by
  apply Concept.ext'; ext q; induction q using Quotient.inductionOn with
  | h m =>
    simp only [clarifiedConceptOrderIso_apply_intent, objectConcept_intent, Set.mem_image,
      mem_upperPolar_singleton, clarifiedContext_mk]
    exact ⟨fun ⟨_, hm', h⟩ ↦ ((attributeSetoid_rel_iff_forall I).1 (Quotient.exact h) g).1 hm',
      fun hm ↦ ⟨m, hm, rfl⟩⟩

/-- Clarification maps each attribute concept `μ(m)` to the attribute concept of `[m]`. -/
theorem clarifiedConceptOrderIso_apply_attributeConcept (I : G → M → Prop) (m : M) :
    clarifiedConceptOrderIso I (attributeConcept I m) =
      attributeConcept (clarifiedContext I) (Quotient.mk (attributeSetoid I) m) := by
  apply Concept.ext; ext q; induction q using Quotient.inductionOn with
  | h g =>
    simp only [clarifiedConceptOrderIso_apply_extent, attributeConcept_extent, Set.mem_image,
      mem_lowerPolar_singleton, clarifiedContext_mk]
    exact ⟨fun ⟨_, hg', h⟩ ↦ ((objectSetoid_rel_iff_forall I).1 (Quotient.exact h) m).1 hg',
      fun hg ↦ ⟨g, hg, rfl⟩⟩

section ContextMorphisms

variable {G₁ : Type u₁} {M₁ : Type v₁} {G₂ : Type u₂} {M₂ : Type v₂} {G₃ : Type u₃} {M₃ : Type v₃}
variable {I₁ : G₁ → M₁ → Prop} {I₂ : G₂ → M₂ → Prop} {I₃ : G₃ → M₃ → Prop}

/-- A Galois-compatible context morphism (Chu morphism) between formal contexts `I₁`
and `I₂`: a covariant object map `toObj : G₁ → G₂` and contravariant attribute map
`toAttr : M₂ → M₁` satisfying `I₂ (toObj x) y ↔ I₁ x (toAttr y)`. -/
structure ContextMorphism (I₁ : G₁ → M₁ → Prop) (I₂ : G₂ → M₂ → Prop) where
  /-- Forward map on objects. -/
  toObj : G₁ → G₂
  /-- Backward map on attributes. -/
  toAttr : M₂ → M₁
  /-- Chu / Galois compatibility condition. -/
  compat : ∀ x y, I₂ (toObj x) y ↔ I₁ x (toAttr y)

/-- Extensionality for context morphisms. -/
@[ext] theorem ContextMorphism.ext {φ ψ : ContextMorphism I₁ I₂}
    (hObj : φ.toObj = ψ.toObj) (hAttr : φ.toAttr = ψ.toAttr) : φ = ψ := by
  cases φ; cases ψ; simp only [ContextMorphism.mk.injEq]; exact ⟨hObj, hAttr⟩

/-- Identity context morphism. -/
def ContextMorphism.id (I : G₁ → M₁ → Prop) : ContextMorphism I I :=
  ⟨_root_.id, _root_.id, fun _ _ ↦ Iff.rfl⟩

/-- Composition of context morphisms. -/
def ContextMorphism.comp (ψ : ContextMorphism I₂ I₃) (φ : ContextMorphism I₁ I₂) :
    ContextMorphism I₁ I₃ :=
  ⟨ψ.toObj ∘ φ.toObj, φ.toAttr ∘ ψ.toAttr,
    fun x z ↦ (ψ.compat (φ.toObj x) z).trans (φ.compat x (ψ.toAttr z))⟩

@[simp] theorem ContextMorphism.id_toObj (I : G₁ → M₁ → Prop) :
    (ContextMorphism.id I).toObj = _root_.id := by rfl

@[simp] theorem ContextMorphism.id_toAttr (I : G₁ → M₁ → Prop) :
    (ContextMorphism.id I).toAttr = _root_.id := by rfl

@[simp] theorem ContextMorphism.comp_toObj (ψ : ContextMorphism I₂ I₃) (φ : ContextMorphism I₁ I₂) :
    (ψ.comp φ).toObj = ψ.toObj ∘ φ.toObj := by rfl

@[simp] theorem ContextMorphism.comp_toAttr (ψ : ContextMorphism I₂ I₃)
    (φ : ContextMorphism I₁ I₂) : (ψ.comp φ).toAttr = φ.toAttr ∘ ψ.toAttr := by rfl

/-- The left-adjoint map `FormalConcept G₁ M₁ I₁ → FormalConcept G₂ M₂ I₂` induced by a
context morphism `φ`, sending `c` to the concept generated by `φ.toObj '' c.extent`
(equivalently, whose intent is `φ.toAttr ⁻¹' c.intent`). -/
def ContextMorphism.map (φ : ContextMorphism I₁ I₂) (c : FormalConcept G₁ M₁ I₁) :
    FormalConcept G₂ M₂ I₂ :=
  Concept.ofObjects I₂ (φ.toObj '' c.extent)

/-- The right-adjoint map `FormalConcept G₂ M₂ I₂ → FormalConcept G₁ M₁ I₁` induced by a
context morphism `φ`, sending `d` to the concept generated by `φ.toAttr '' d.intent`
(equivalently, whose extent is `φ.toObj ⁻¹' d.extent`). -/
def ContextMorphism.comap (φ : ContextMorphism I₁ I₂) (d : FormalConcept G₂ M₂ I₂) :
    FormalConcept G₁ M₁ I₁ :=
  Concept.ofAttributes I₁ (φ.toAttr '' d.intent)

@[simp] theorem ContextMorphism.map_intent (φ : ContextMorphism I₁ I₂)
    (c : FormalConcept G₁ M₁ I₁) : (φ.map c).intent = φ.toAttr ⁻¹' c.intent := by
  ext y; change y ∈ upperPolar I₂ (φ.toObj '' c.extent) ↔ φ.toAttr y ∈ c.intent
  rw [mem_upperPolar_iff, ← c.upperPolar_extent, mem_upperPolar_iff]
  exact ⟨fun h x hx ↦ (φ.compat x y).1 (h ⟨x, hx, rfl⟩),
    fun h _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (φ.compat x y).2 (h hx)⟩

@[simp] theorem ContextMorphism.map_extent (φ : ContextMorphism I₁ I₂)
    (c : FormalConcept G₁ M₁ I₁) : (φ.map c).extent = lowerPolar I₂ (φ.toAttr ⁻¹' c.intent) := by
  rw [← (φ.map c).lowerPolar_intent, φ.map_intent]

@[simp] theorem ContextMorphism.comap_extent (φ : ContextMorphism I₁ I₂)
    (d : FormalConcept G₂ M₂ I₂) : (φ.comap d).extent = φ.toObj ⁻¹' d.extent := by
  ext x; change x ∈ lowerPolar I₁ (φ.toAttr '' d.intent) ↔ φ.toObj x ∈ d.extent
  rw [mem_lowerPolar_iff, ← d.lowerPolar_intent, mem_lowerPolar_iff]
  exact ⟨fun h y hy ↦ (φ.compat x y).2 (h ⟨y, hy, rfl⟩),
    fun h _ ⟨y, hy, hEq⟩ ↦ hEq ▸ (φ.compat x y).1 (h hy)⟩

@[simp] theorem ContextMorphism.comap_intent (φ : ContextMorphism I₁ I₂)
    (d : FormalConcept G₂ M₂ I₂) : (φ.comap d).intent = upperPolar I₁ (φ.toObj ⁻¹' d.extent) := by
  rw [← (φ.comap d).upperPolar_extent, φ.comap_extent]

/-- Every Galois-compatible context morphism `φ : ContextMorphism I₁ I₂` induces an explicit
Galois connection `φ.map ⊣ φ.comap` between the concept lattices. -/
theorem ContextMorphism.galoisConnection (φ : ContextMorphism I₁ I₂) :
    GaloisConnection φ.map φ.comap := by
  intro c d
  change Concept.ofObjects I₂ (φ.toObj '' c.extent) ≤ d ↔ c ≤ φ.comap d
  rw [Concept.ofObjects_le_iff, formalConcept_le_iff_extent, φ.comap_extent]
  exact Set.image_subset_iff

/-- The left adjoint `φ.map` preserves arbitrary suprema. -/
theorem ContextMorphism.map_sSup (φ : ContextMorphism I₁ I₂) (S : Set (FormalConcept G₁ M₁ I₁)) :
    φ.map (sSup S) = ⨆ c ∈ S, φ.map c := φ.galoisConnection.l_sSup

/-- The right adjoint `φ.comap` preserves arbitrary infima. -/
theorem ContextMorphism.comap_sInf (φ : ContextMorphism I₁ I₂) (S : Set (FormalConcept G₂ M₂ I₂)) :
    φ.comap (sInf S) = ⨅ d ∈ S, φ.comap d := φ.galoisConnection.u_sInf

@[simp] theorem ContextMorphism.map_bot (φ : ContextMorphism I₁ I₂) : φ.map ⊥ = ⊥ :=
  φ.galoisConnection.l_bot

@[simp] theorem ContextMorphism.comap_top (φ : ContextMorphism I₁ I₂) : φ.comap ⊤ = ⊤ :=
  φ.galoisConnection.u_top

/-- `φ.map` sends each object concept `γ(x)` to `γ(φ.toObj x)`. -/
theorem ContextMorphism.map_objectConcept (φ : ContextMorphism I₁ I₂) (x : G₁) :
    φ.map (objectConcept I₁ x) = objectConcept I₂ (φ.toObj x) := by
  apply Concept.ext'; ext y; simp [φ.compat]

/-- `φ.comap` sends each attribute concept `μ(y)` to `μ(φ.toAttr y)`. -/
theorem ContextMorphism.comap_attributeConcept (φ : ContextMorphism I₁ I₂) (y : M₂) :
    φ.comap (attributeConcept I₂ y) = attributeConcept I₁ (φ.toAttr y) := by
  apply Concept.ext; ext x; simp [φ.compat]

@[simp] theorem ContextMorphism.id_map (I : G₁ → M₁ → Prop) (c : FormalConcept G₁ M₁ I) :
    (ContextMorphism.id I).map c = c := by apply Concept.ext'; simp

@[simp] theorem ContextMorphism.id_comap (I : G₁ → M₁ → Prop) (c : FormalConcept G₁ M₁ I) :
    (ContextMorphism.id I).comap c = c := by apply Concept.ext; simp

/-- Covariant functoriality of `ContextMorphism.map` under composition. -/
theorem ContextMorphism.comp_map (ψ : ContextMorphism I₂ I₃) (φ : ContextMorphism I₁ I₂)
    (c : FormalConcept G₁ M₁ I₁) : (ψ.comp φ).map c = ψ.map (φ.map c) := by
  apply Concept.ext'; simp [Set.preimage_preimage]; rfl

/-- Contravariant functoriality of `ContextMorphism.comap` under composition. -/
theorem ContextMorphism.comp_comap (ψ : ContextMorphism I₂ I₃) (φ : ContextMorphism I₁ I₂)
    (e : FormalConcept G₃ M₃ I₃) : (ψ.comp φ).comap e = φ.comap (ψ.comap e) := by
  apply Concept.ext; simp [Set.preimage_preimage]; rfl

end ContextMorphisms

end ClarificationAndMorphisms

section FundamentalTheorem

variable {G : Type u} {M : Type v}

/-- The extent of an arbitrary infimum of formal concepts is the intersection of their extents. -/
theorem formalConcept_sInf_extent (I : G → M → Prop) (S : Set (FormalConcept G M I)) :
    (sInf S).extent = ⋂ c ∈ S, c.extent :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.conceptLattice_sInf_extent (K := I) S

/-- The intent of an arbitrary infimum of formal concepts is the closure of the union of intents. -/
theorem formalConcept_sInf_intent (I : G → M → Prop) (S : Set (FormalConcept G M I)) :
    (sInf S).intent = intentClosure I (⋃ c ∈ S, c.intent) :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.conceptLattice_sInf_intent (K := I) S

/-- The intent of an arbitrary supremum of formal concepts is the intersection of their intents. -/
theorem formalConcept_sSup_intent (I : G → M → Prop) (S : Set (FormalConcept G M I)) :
    (sSup S).intent = ⋂ c ∈ S, c.intent :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.conceptLattice_sSup_intent (K := I) S

/-- The extent of a supremum of formal concepts is the closure of the union of their extents. -/
theorem formalConcept_sSup_extent (I : G → M → Prop) (S : Set (FormalConcept G M I)) :
    (sSup S).extent = extentClosure I (⋃ c ∈ S, c.extent) :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.conceptLattice_sSup_extent (K := I) S

/-- The range of object concepts is `⊔`-dense in the concept lattice. -/
theorem isSupDense_range_ofObject (I : G → M → Prop) :
    IsSupDense (Set.range (Concept.ofObject I)) := Concept.isSupDense_range_ofObject I

/-- The range of attribute concepts is `⊓`-dense in the concept lattice. -/
theorem isInfDense_range_ofAttribute (I : G → M → Prop) :
    IsInfDense (Set.range (Concept.ofAttribute I)) := Concept.isInfDense_range_ofAttribute I

/-- Order isomorphism `L ≃o FormalConcept G M (fun g m ↦ γ g ≤ μ m)` induced by a
`⊔`-dense map `γ : G → L` and a `⊓`-dense map `μ : M → L`. -/
def denseMapsOrderIsoConcept {L : Type w} [CompleteLattice L] (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ)) :
    L ≃o FormalConcept G M (fun g m ↦ γ g ≤ μ m) := Concept.orderIsoOfDenseMaps γ μ hγ hμ

theorem denseMapsOrderIsoConcept_def {L : Type w} [CompleteLattice L] (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ)) :
    denseMapsOrderIsoConcept γ μ hγ hμ = Concept.orderIsoOfDenseMaps γ μ hγ hμ := by rfl

/-- **Ganter–Wille Fundamental Theorem of Concept Lattices**:
(1) explicit `sInf` and `sSup` formulas in `FormalConcept G M I`;
(2) `Set.range (Concept.ofObject I)` is `⊔`-dense and `Set.range (Concept.ofAttribute I)`
    is `⊓`-dense;
(3) `Concept.ofObject I g ≤ Concept.ofAttribute I m ↔ I g m`;
(4) any complete lattice `L` is order-isomorphic to `FormalConcept G M I` iff there exist
    `⊔`-dense `γ : G → L` and `⊓`-dense `μ : M → L` satisfying `I g m ↔ γ g ≤ μ m`. -/
theorem ganterWille_fundamentalTheorem_conceptLattice
    {G : Type u} {M : Type v} (I : G → M → Prop) (L : Type w) [CompleteLattice L] :
    (∀ S : Set (FormalConcept G M I),
      (sInf S).extent = ⋂ c ∈ S, c.extent ∧
      (sInf S).intent = intentClosure I (⋃ c ∈ S, c.intent) ∧
      (sSup S).intent = ⋂ c ∈ S, c.intent ∧
      (sSup S).extent = extentClosure I (⋃ c ∈ S, c.extent)) ∧
    IsSupDense (Set.range (Concept.ofObject I)) ∧
    IsInfDense (Set.range (Concept.ofAttribute I)) ∧
    (∀ g m, Concept.ofObject I g ≤ Concept.ofAttribute I m ↔ I g m) ∧
    (Nonempty (L ≃o FormalConcept G M I) ↔
      ∃ (γ : G → L) (μ : M → L),
        IsSupDense (Set.range γ) ∧ IsInfDense (Set.range μ) ∧ ∀ g m, I g m ↔ γ g ≤ μ m) := by
  have hGW :=
    PaperLib.Order.GanterMeasureArguesian.ganterWille_fundamentalConceptLattice_thm (K := I) L
  exact ⟨fun S ↦ ⟨(hGW.1 S).1, (hGW.1 S).2.1, (hGW.1 S).2.2.2, (hGW.1 S).2.2.1⟩,
    isSupDense_range_ofObject I, isInfDense_range_ofAttribute I,
    fun _ _ ↦ Concept.ofObject_le_ofAttribute_iff, hGW.2.2⟩

/-- In any well-founded-below complete lattice, the set of completely join-irreducible
elements is `⊔`-dense. -/
theorem isSupDense_completeSupIrred_of_wellFoundedLT (L : Type w) [CompleteLattice L]
    [WellFoundedLT L] : IsSupDense {x : L | CompleteSupIrred x} := by
  rw [isSupDense_iff_eq_sSup]; intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    by_cases hz : CompleteSupIrred z
    · exact le_antisymm (le_sSup ⟨hz, le_rfl⟩) (sSup_le fun _ hx ↦ hx.2)
    · have hnot : ¬ sSup {y : L | y < z} < z := by simpa [completeSupIrred_iff_sSup_lt] using hz
      have heq : z = sSup {y : L | y < z} :=
        (eq_of_le_of_not_lt (sSup_le fun _ hy ↦ le_of_lt hy) hnot).symm
      exact le_antisymm
        (heq.le.trans (sSup_le fun y hy ↦
          (ih y hy).le.trans (sSup_le_sSup fun _ hx ↦ ⟨hx.1, hx.2.trans (le_of_lt hy)⟩)))
        (sSup_le fun _ hx ↦ hx.2)

/-- In any finite complete lattice, the set of completely join-irreducible elements is
`⊔`-dense. -/
theorem isSupDense_completeSupIrred_of_finite (L : Type w) [CompleteLattice L] [Finite L] :
    IsSupDense {x : L | CompleteSupIrred x} := isSupDense_completeSupIrred_of_wellFoundedLT L

/-- In any well-founded-above complete lattice, the set of completely meet-irreducible
elements is `⊓`-dense. -/
theorem isInfDense_completeInfIrred_of_wellFoundedGT (L : Type w) [CompleteLattice L]
    [WellFoundedGT L] : IsInfDense {y : L | CompleteInfIrred y} := by
  rw [isInfDense_iff_eq_sInf]; intro z
  induction z using WellFoundedGT.induction with
  | ind z ih =>
    by_cases hz : CompleteInfIrred z
    · exact le_antisymm (le_sInf fun _ hy ↦ hy.2) (sInf_le ⟨hz, le_rfl⟩)
    · have hnot : ¬ z < sInf {y : L | z < y} := by simpa [completeInfIrred_iff_lt_sInf] using hz
      have heq : z = sInf {y : L | z < y} :=
        eq_of_le_of_not_lt (le_sInf fun _ hy ↦ le_of_lt hy) hnot
      refine le_antisymm (le_sInf fun _ hy ↦ hy.2) (le_trans (le_sInf fun y hy ↦ ?_) heq.ge)
      have hsub : {x : L | CompleteInfIrred x ∧ y ≤ x} ⊆ {x : L | CompleteInfIrred x ∧ z ≤ x} :=
        fun _ hx ↦ ⟨hx.1, (le_of_lt hy).trans hx.2⟩
      exact (sInf_le_sInf hsub).trans (ih y hy).ge

/-- In any finite complete lattice, the set of completely meet-irreducible elements is
`⊓`-dense. -/
theorem isInfDense_completeInfIrred_of_finite (L : Type w) [CompleteLattice L] [Finite L] :
    IsInfDense {y : L | CompleteInfIrred y} := isInfDense_completeInfIrred_of_wellFoundedGT L

/-- Canonical representation of any finite complete lattice `L` as the concept lattice of its
reduced standard context `(J(L), M(L), ≤)` on completely join-irreducible and completely
meet-irreducible elements. -/
noncomputable def finiteCompleteLatticeStandardContextOrderIso (L : Type w) [CompleteLattice L]
    [Finite L] :
    L ≃o FormalConcept {x : L // CompleteSupIrred x} {y : L // CompleteInfIrred y}
      (fun x y ↦ (x : L) ≤ (y : L)) :=
  Concept.orderIsoOfCompleteIrred
    (isSupDense_completeSupIrred_of_finite L) (isInfDense_completeInfIrred_of_finite L)

/-- The standard context `(J(L), M(L), ≤)` of a finite complete lattice `L` is reduced. -/
theorem finiteCompleteLattice_standardContext_isReduced (L : Type w) [CompleteLattice L]
    [Finite L] :
    Concept.IsReduced (fun (x : {x : L // CompleteSupIrred x})
      (y : {y : L // CompleteInfIrred y}) ↦ (x : L) ≤ (y : L)) :=
  Concept.isReduced_completeIrred
    (isSupDense_completeSupIrred_of_finite L) (isInfDense_completeInfIrred_of_finite L)

/-- Every finite complete lattice is order-isomorphic to the concept lattice of its standard
context. -/
theorem finiteCompleteLattice_nonempty_standardContext (L : Type w) [CompleteLattice L]
    [Finite L] :
    Nonempty (L ≃o FormalConcept {x : L // CompleteSupIrred x} {y : L // CompleteInfIrred y}
      (fun x y ↦ (x : L) ≤ (y : L))) := ⟨finiteCompleteLatticeStandardContextOrderIso L⟩

end FundamentalTheorem

section ImplicationBasis

variable {G : Type u} {M : Type v}

/-- The closure system of all attribute intents of a formal context `I : G → M → Prop`. -/
def intentClosureSystem (I : G → M → Prop) : Set (Set M) :=
    {B : Set M | (intentClosure I).IsClosed B}

theorem intentClosureSystem_def (I : G → M → Prop) :
    intentClosureSystem I = {B : Set M | (intentClosure I).IsClosed B} := by rfl

@[simp] theorem mem_intentClosureSystem_iff (I : G → M → Prop) {B : Set M} :
    B ∈ intentClosureSystem I ↔ (intentClosure I).IsClosed B := Iff.rfl

/-- Membership in `intentClosureSystem I` is equivalent to being an intent of `I`. -/
theorem mem_intentClosureSystem_iff_isIntent (I : G → M → Prop) {B : Set M} :
    B ∈ intentClosureSystem I ↔ IsIntent I B := Order.isClosed_intentClosure_iff_isIntent I B

/-- Membership in `intentClosureSystem I` is equivalent to `B'' = B`. -/
theorem mem_intentClosureSystem_iff_polar (I : G → M → Prop) {B : Set M} :
    B ∈ intentClosureSystem I ↔ upperPolar I (lowerPolar I B) = B :=
  Order.mem_closeds_intentClosure_iff I B

/-- The intents of `I` form a closure system on `M`. -/
theorem isClosureSystem_intentClosureSystem (I : G → M → Prop) :
    PaperLib.Set.IsClosureSystem (intentClosureSystem I) :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.isClosureSystem_intentClosureSystem (K := I)

@[simp] theorem convexityHull_intentClosureSystem (I : G → M → Prop) (B : Set M) :
    Set.convexityHull (intentClosureSystem I) B = intentClosure I B :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.convexityHull_intentClosureSystem_eq
    (K := I) B

/-- An implication is valid in `intentClosureSystem I` iff its conclusion lies in the intent
closure of its premise. -/
theorem validIn_intentClosureSystem_iff (I : G → M → Prop) (r : PaperLib.Set.Implication M) :
    r.ValidIn (intentClosureSystem I) ↔ r.conclusion ⊆ intentClosure I r.premise :=
  open PaperLib.Order.GanterMeasureArguesian in
  FormalContext.validIn_intentClosureSystem_iff_subset_intentClosureOp (K := I) r

/-- An implication is valid in `intentClosureSystem I` iff the premise extent is contained in the
conclusion extent. -/
theorem validIn_intentClosureSystem_iff_lowerPolar (I : G → M → Prop)
    (r : PaperLib.Set.Implication M) :
    r.ValidIn (intentClosureSystem I) ↔ lowerPolar I r.premise ⊆ lowerPolar I r.conclusion :=
  open PaperLib.Order.GanterMeasureArguesian in
  FormalContext.validIn_intentClosureSystem_iff_extentPolar_subset (K := I) r

/-- Pseudo-intents of a formal context `I`: pseudo-closed sets of `intentClosureSystem I`. -/
def IsPseudoIntent (I : G → M → Prop) (P : Set M) : Prop :=
  PaperLib.Set.IsPseudoClosed (intentClosureSystem I) P

theorem isPseudoIntent_def (I : G → M → Prop) (P : Set M) :
    IsPseudoIntent I P = PaperLib.Set.IsPseudoClosed (intentClosureSystem I) P := by rfl

theorem isPseudoIntent_iff (I : G → M → Prop) {P : Set M} :
    IsPseudoIntent I P ↔ PaperLib.Set.IsPseudoClosed (intentClosureSystem I) P := Iff.rfl

/-- Ganter–Wille recursive characterization of pseudo-intents on finite attribute sets:
`P` is a pseudo-intent iff `P` is not an intent and `intentClosure I Q ⊆ P` for every
strictly smaller pseudo-intent `Q ⊂ P`. -/
theorem isPseudoIntent_recursive_iff [Finite M] (I : G → M → Prop) {P : Set M} :
    IsPseudoIntent I P ↔
      P ∉ intentClosureSystem I ∧ ∀ ⦃Q : Set M⦄, Q ⊂ P → IsPseudoIntent I Q →
        intentClosure I Q ⊆ P :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.isPseudoIntent_iff_ganterWille (K := I)

/-- Recursive characterization of pseudo-intents written via `intentClosure I P ≠ P`. -/
theorem isPseudoIntent_recursive_iff_intentClosure [Finite M] (I : G → M → Prop) {P : Set M} :
    IsPseudoIntent I P ↔
      intentClosure I P ≠ P ∧
        ∀ ⦃Q : Set M⦄, Q ⊂ P → IsPseudoIntent I Q → intentClosure I Q ⊆ P :=
  PaperLib.Order.GanterMeasureArguesian.FormalContext.isPseudoIntent_iff_closureOp_ganterWille
    (K := I)

/-- The Guigues–Duquenne canonical implicational basis `{P → P'' \ P | IsPseudoIntent I P}`
of the intent closure system `intentClosureSystem I`. -/
def duquenneGuiguesCanonicalBase (I : G → M → Prop) : Set (PaperLib.Set.Implication M) :=
  PaperLib.Set.canonicalBase (intentClosureSystem I)

theorem duquenneGuiguesCanonicalBase_def (I : G → M → Prop) :
    duquenneGuiguesCanonicalBase I = PaperLib.Set.canonicalBase (intentClosureSystem I) := by rfl

theorem mem_duquenneGuiguesCanonicalBase_iff (I : G → M → Prop)
    {r : PaperLib.Set.Implication M} :
    r ∈ duquenneGuiguesCanonicalBase I ↔
      ∃ P : Set M, IsPseudoIntent I P ∧ r = ⟨P, intentClosure I P \ P⟩ := by
  simp [duquenneGuiguesCanonicalBase, PaperLib.Set.mem_canonicalBase_iff, IsPseudoIntent]

/-- Every implication in `duquenneGuiguesCanonicalBase I` is valid in `intentClosureSystem I`. -/
theorem validSubbase_duquenneGuiguesCanonicalBase (I : G → M → Prop) :
    PaperLib.Set.ValidSubbase (intentClosureSystem I) (duquenneGuiguesCanonicalBase I) :=
  PaperLib.Set.validSubbase_canonicalBase (intentClosureSystem I)

/-- **Guigues–Duquenne Minimum Canonical Implication Basis Theorem**:
On a finite attribute set `M`:
1. `duquenneGuiguesCanonicalBase I` is an implicational base of `intentClosureSystem I`;
2. its cardinality equals the number of pseudo-intents `{P | IsPseudoIntent I P}.ncard`;
3. it has minimum cardinality among all implicational bases (`PaperLib.Set.IsMinimumBase`);
4. it is Armstrong-sound and complete (`r.ValidIn (intentClosureSystem I) ↔
   ArmstrongDerives (duquenneGuiguesCanonicalBase I) r`);
5. every implicational base `Γ` of `intentClosureSystem I` contains, for every
   pseudo-intent `P`, a rule `r ∈ Γ` with `r.premise ⊆ P` and
   `intentClosure I r.premise = intentClosure I P`. -/
theorem duquenneGuigues_pseudoIntent_minimumBasis
    {G : Type u} {M : Type v} [Finite M] (I : G → M → Prop) :
    PaperLib.Set.IsImplicationalBase (intentClosureSystem I) (duquenneGuiguesCanonicalBase I) ∧
    (duquenneGuiguesCanonicalBase I).ncard = {P : Set M | IsPseudoIntent I P}.ncard ∧
    PaperLib.Set.IsMinimumBase (intentClosureSystem I) (duquenneGuiguesCanonicalBase I) ∧
    (∀ r : PaperLib.Set.Implication M, r.ValidIn (intentClosureSystem I) ↔
      PaperLib.Order.GanterMeasureArguesian.ArmstrongDerives (duquenneGuiguesCanonicalBase I) r) ∧
    (∀ Γ : Set (PaperLib.Set.Implication M),
      PaperLib.Set.IsImplicationalBase (intentClosureSystem I) Γ →
      ∀ P : Set M, IsPseudoIntent I P →
        ∃ r ∈ Γ, r.premise ⊆ P ∧ intentClosure I r.premise = intentClosure I P) := by
  have hBase :=
    PaperLib.Set.isImplicationalBase_canonicalBase (isClosureSystem_intentClosureSystem I)
  refine ⟨hBase, PaperLib.Set.ncard_canonicalBase,
    PaperLib.Set.isMinimumBase_canonicalBase (isClosureSystem_intentClosureSystem I), ?_, ?_⟩
  · intro r
    open PaperLib.Order.GanterMeasureArguesian in
    exact FormalContext.validIn_intentClosureSystem_iff_armstrongDerives (K := I) hBase r
  · intro Γ hΓ P hP
    simpa [convexityHull_intentClosureSystem] using
      PaperLib.Set.IsImplicationalBase.exists_premise_subset_of_isPseudoClosed
        (isClosureSystem_intentClosureSystem I) hΓ hP

end ImplicationBasis

section LecticNextClosure

variable {n : ℕ}

/-- Witness predicate `A <ᵢ B` for Ganter's lectic order on `Finset (Fin n)`:
`i ∈ B`, `i ∉ A`, and `A` and `B` agree on all indices strictly below `i`. -/
def lecticAt (A B : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ B ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B)

theorem lecticAt_def (A B : Finset (Fin n)) (i : Fin n) :
    lecticAt A B i = (i ∈ B ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B)) := by rfl

theorem lecticAt_iff {A B : Finset (Fin n)} {i : Fin n} :
    lecticAt A B i ↔ i ∈ B ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B) := Iff.rfl

/-- Ganter's lectic strict order `A < B` on `Finset (Fin n)`: there exists `i : Fin n`
such that `lecticAt A B i`. -/
def lecticLT (A B : Finset (Fin n)) : Prop := ∃ i : Fin n, lecticAt A B i

theorem lecticLT_def (A B : Finset (Fin n)) :
    lecticLT A B = ∃ i : Fin n, i ∈ B ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B) := by rfl

theorem lecticLT_iff {A B : Finset (Fin n)} :
    lecticLT A B ↔ ∃ i : Fin n, i ∈ B ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B) := Iff.rfl

/-- The witnessing index `i` in `lecticAt A B i` is unique. -/
theorem lecticAt_unique {A B : Finset (Fin n)} {i₁ i₂ : Fin n}
    (h₁ : lecticAt A B i₁) (h₂ : lecticAt A B i₂) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · exact absurd ((h₂.2.2 i₁ hlt).2 h₁.1) h₁.2.1
  · exact heq
  · exact absurd ((h₁.2.2 i₂ hgt).2 h₂.1) h₂.2.1

/-- `lecticLT` is irreflexive. -/
theorem lecticLT_irrefl (A : Finset (Fin n)) : ¬ lecticLT A A := fun ⟨_, hiB, hiA, _⟩ ↦ hiA hiB

/-- `lecticLT` is asymmetric. -/
theorem lecticLT_asymm {A B : Finset (Fin n)} (h : lecticLT A B) : ¬ lecticLT B A := by
  rintro ⟨i₂, hi₂A, hi₂B, h₂⟩; rcases h with ⟨i₁, hi₁B, hi₁A, h₁⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact hi₁A ((h₂ i₁ hlt).1 hi₁B)
  · exact hi₁A hi₂A
  · exact hi₂B ((h₁ i₂ hgt).1 hi₂A)

/-- `lecticLT` is transitive. -/
theorem lecticLT_trans {A B C : Finset (Fin n)}
    (h₁ : lecticLT A B) (h₂ : lecticLT B C) : lecticLT A C := by
  rcases h₁ with ⟨i₁, hi₁B, hi₁A, hagree₁⟩; rcases h₂ with ⟨i₂, hi₂C, hi₂B, hagree₂⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact ⟨i₁, (hagree₂ i₁ hlt).1 hi₁B, hi₁A,
      fun j hj ↦ (hagree₁ j hj).trans (hagree₂ j (hj.trans hlt))⟩
  · exact (hi₂B hi₁B).elim
  · exact ⟨i₂, hi₂C, fun hi₂A ↦ hi₂B ((hagree₁ i₂ hgt).1 hi₂A),
      fun j hj ↦ (hagree₁ j (hj.trans hgt)).trans (hagree₂ j hj)⟩

/-- Key lectic inversion property: if `A <_{i₁} B` and `A <_{i₂} C` with `i₂ < i₁`, then
`B <_{i₂} C` (so larger difference indices yield lectically smaller sets). -/
theorem lecticAt_lt_of_lecticAt {A B C : Finset (Fin n)} {i₁ i₂ : Fin n}
    (h₁ : lecticAt A B i₁) (h₂ : lecticAt A C i₂) (hlt : i₂ < i₁) : lecticAt B C i₂ :=
  ⟨h₂.1, fun hi₂B ↦ h₂.2.1 ((h₁.2.2 i₂ hlt).2 hi₂B),
    fun j hj ↦ (h₁.2.2 j (hj.trans hlt)).symm.trans (h₂.2.2 j hj)⟩

/-- `lecticLT` is trichotomous on `Finset (Fin n)`. -/
theorem lecticLT_trichotomous (A B : Finset (Fin n)) :
    lecticLT A B ∨ A = B ∨ lecticLT B A := by
  by_cases hEq : A = B
  · exact Or.inr (Or.inl hEq)
  · let D := Finset.univ.filter (fun i : Fin n ↦ (i ∈ A ↔ i ∉ B))
    have hNe : D.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hEmp
      apply hEq; ext i; have hi := hEmp (Finset.mem_univ i)
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all
    let i := D.min' hNe
    have hDiff : i ∈ A ↔ i ∉ B := (Finset.mem_filter.1 (Finset.min'_mem D hNe)).2
    have hMin : ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B) := fun j hj ↦ by
      by_contra hnot
      exact absurd (Finset.min'_le D j (Finset.mem_filter.2 ⟨Finset.mem_univ j, by
        by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all⟩)) (not_le_of_gt hj)
    by_cases hiB : i ∈ B
    · exact Or.inl ⟨i, hiB, fun hiA ↦ hDiff.1 hiA hiB, hMin⟩
    · exact Or.inr (Or.inr ⟨i, hDiff.2 hiB, hiB, fun j hj ↦ (hMin j hj).symm⟩)

/-- `lecticLT` is a strict total order on `Finset (Fin n)`. -/
theorem isStrictTotalOrder_lecticLT (n : ℕ) : IsStrictTotalOrder (Finset (Fin n)) lecticLT where
  irrefl := lecticLT_irrefl
  trans _ _ _ := lecticLT_trans
  trichotomous A B h1 h2 := by
    rcases lecticLT_trichotomous A B with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

/-- Ganter's lectic order extends strict inclusion `⊂`. -/
theorem lecticLT_of_ssubset {A B : Finset (Fin n)} (h : A ⊂ B) : lecticLT A B := by
  have hNe : (B \ A).Nonempty := Finset.sdiff_nonempty.2 h.2
  let i := (B \ A).min' hNe
  have hiMem := Finset.mem_sdiff.1 (Finset.min'_mem _ hNe)
  refine ⟨i, hiMem.1, hiMem.2, fun j hj ↦ ⟨fun hjA ↦ h.1 hjA, fun hjB ↦ ?_⟩⟩
  by_contra hjA
  exact absurd (Finset.min'_le _ j (Finset.mem_sdiff.2 ⟨hjB, hjA⟩)) (not_le_of_gt hj)

/-- Ganter's `A ⊕ i` operation: `(A ∩ {j | j < i}) ∪ {i}`. -/
def lecticPlus (A : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := A.filter (· < i) ∪ {i}

theorem lecticPlus_def (A : Finset (Fin n)) (i : Fin n) :
    lecticPlus A i = A.filter (· < i) ∪ {i} := by rfl

@[simp] theorem mem_lecticPlus_iff {A : Finset (Fin n)} {i j : Fin n} :
    j ∈ lecticPlus A i ↔ (j ∈ A ∧ j < i) ∨ j = i := by simp [lecticPlus, or_comm]

/-- If `i ∉ A`, then `A <ᵢ (A ⊕ i)` in Ganter's lectic order. -/
theorem lecticAt_lecticPlus {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    lecticAt A (lecticPlus A i) i := ⟨by simp, hi, fun j hj ↦ by simp [hj, ne_of_lt hj]⟩

private def nextClosureCandidate (cl : Finset (Fin n) → Finset (Fin n))
    (A : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ cl (lecticPlus A i) ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ cl (lecticPlus A i))

private instance instDecidableNextClosureCandidate (cl : Finset (Fin n) → Finset (Fin n))
    (A : Finset (Fin n)) (i : Fin n) : Decidable (nextClosureCandidate cl A i) :=
  inferInstanceAs (Decidable
    (i ∈ cl (lecticPlus A i) ∧ i ∉ A ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ cl (lecticPlus A i))))

/-- One step of Ganter's Next-Closure algorithm: finds the largest `i ∉ A` with
`A <ᵢ cl (A ⊕ i)` and returns `some (cl (A ⊕ i))`, or `none` if no such `i` exists. -/
def nextClosureStep (cl : Finset (Fin n) → Finset (Fin n))
    (A : Finset (Fin n)) : Option (Finset (Fin n)) :=
  let cands := Finset.univ.filter (fun i : Fin n ↦ nextClosureCandidate cl A i)
  if h : cands.Nonempty then some (cl (lecticPlus A (cands.max' h))) else none

theorem nextClosureStep_def (cl : Finset (Fin n) → Finset (Fin n)) (A : Finset (Fin n)) :
    nextClosureStep cl A =
      let cands := Finset.univ.filter (fun i : Fin n ↦
        i ∈ cl (lecticPlus A i) ∧ i ∉ A ∧
          ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ cl (lecticPlus A i)))
      if h : cands.Nonempty then some (cl (lecticPlus A (cands.max' h))) else none := by rfl

private theorem lecticAt_closure_lecticPlus_of_closed
    {cl : Finset (Fin n) → Finset (Fin n)} (hcl_ext : ∀ X, X ⊆ cl X) (hcl_mono : Monotone cl)
    {A B : Finset (Fin n)} {i : Fin n} (hB : cl B = B) (hAB : lecticAt A B i) :
    lecticAt A (cl (lecticPlus A i)) i ∧
      (cl (lecticPlus A i) = B ∨ lecticLT (cl (lecticPlus A i)) B) := by
  have hSub : lecticPlus A i ⊆ B := fun j hj ↦ by
    rcases mem_lecticPlus_iff.1 hj with ⟨hjA, hji⟩ | rfl
    · exact (hAB.2.2 j hji).1 hjA
    · exact hAB.1
  have hClSub : cl (lecticPlus A i) ⊆ B := by simpa [hB] using hcl_mono hSub
  refine ⟨⟨hcl_ext _ (by simp), hAB.2.1, fun j hj ↦
      ⟨fun hjA ↦ hcl_ext _ (mem_lecticPlus_iff.2 (Or.inl ⟨hjA, hj⟩)),
        fun hjCl ↦ (hAB.2.2 j hj).2 (hClSub hjCl)⟩⟩, ?_⟩
  by_cases hEq : cl (lecticPlus A i) = B
  · exact Or.inl hEq
  · exact Or.inr (lecticLT_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hClSub, hEq⟩))

/-- **Ganter's Next-Closure Theorem**: for any closure operator `cl` on `Finset (Fin n)`
(extensive, monotone, idempotent):
1. `nextClosureStep cl A` returns `some B` iff `B` is closed, `A < B` in lectic order, and `B` is
   the unique lectically least closed set strictly above `A`;
2. `(nextClosureStep cl A).isSome` holds iff there exists a closed set strictly above `A`. -/
theorem ganter_nextClosure_thm {cl : Finset (Fin n) → Finset (Fin n)}
    (hcl_ext : ∀ X, X ⊆ cl X) (hcl_mono : Monotone cl) (hcl_idem : ∀ X, cl (cl X) = cl X)
    (A : Finset (Fin n)) :
    (∀ B : Finset (Fin n), nextClosureStep cl A = some B ↔
      cl B = B ∧ lecticLT A B ∧
        ∀ C : Finset (Fin n), cl C = C → lecticLT A C → B = C ∨ lecticLT B C) ∧
    ((nextClosureStep cl A).isSome ↔
      ∃ B : Finset (Fin n), cl B = B ∧ lecticLT A B) := by
  let cands := Finset.univ.filter (fun i : Fin n ↦ nextClosureCandidate cl A i)
  have hStep :
      ∀ B : Finset (Fin n), nextClosureStep cl A = some B ↔
        cl B = B ∧ lecticLT A B ∧
          ∀ C : Finset (Fin n), cl C = C → lecticLT A C → B = C ∨ lecticLT B C := by
    intro B; constructor
    · intro hSome
      unfold nextClosureStep at hSome; dsimp only at hSome; split_ifs at hSome with hNe
      injection hSome with hB; subst hB
      set i := cands.max' hNe
      have hiAt : lecticAt A (cl (lecticPlus A i)) i :=
        (Finset.mem_filter.1 (Finset.max'_mem cands hNe)).2
      refine ⟨hcl_idem _, ⟨i, hiAt⟩, fun C hC ⟨j, hjAt⟩ ↦ ?_⟩
      obtain ⟨hjCl, hjRel⟩ := lecticAt_closure_lecticPlus_of_closed hcl_ext hcl_mono hC hjAt
      rcases lt_or_eq_of_le (Finset.le_max' cands j
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjCl⟩)) with hjlt | hjeq
      · exact Or.inr ⟨j, lecticAt_lt_of_lecticAt hiAt hjAt hjlt⟩
      · rw [show i = j from hjeq.symm]; exact hjRel
    · rintro ⟨hB, ⟨i, hiAt⟩, hLeast⟩
      obtain ⟨hiCl, _⟩ := lecticAt_closure_lecticPlus_of_closed hcl_ext hcl_mono hB hiAt
      have hiMem : i ∈ cands := Finset.mem_filter.2 ⟨Finset.mem_univ i, hiCl⟩
      have hNe : cands.Nonempty := ⟨i, hiMem⟩
      unfold nextClosureStep; dsimp only; split_ifs with hNe'
      · congr 1
        set m := cands.max' hNe'
        have hmAt : lecticAt A (cl (lecticPlus A m)) m :=
          (Finset.mem_filter.1 (Finset.max'_mem cands hNe')).2
        rcases hLeast (cl (lecticPlus A m)) (hcl_idem _) ⟨m, hmAt⟩ with hBM | hBM
        · exact hBM.symm
        · exfalso
          rcases lt_or_eq_of_le (Finset.le_max' cands i hiMem) with hilt | hieq
          · exact lecticLT_asymm ⟨i, lecticAt_lt_of_lecticAt hmAt hiAt hilt⟩ hBM
          · rw [hieq] at hiAt
            obtain ⟨_, hMB⟩ := lecticAt_closure_lecticPlus_of_closed hcl_ext hcl_mono hB hiAt
            rcases hMB with rfl | hMB
            · exact lecticLT_irrefl _ hBM
            · exact lecticLT_asymm hMB hBM
      · exact absurd hNe hNe'
  refine ⟨hStep, ⟨fun hSome ↦ ?_, ?_⟩⟩
  · rcases Option.isSome_iff_exists.1 hSome with ⟨B, hB⟩
    rcases (hStep B).1 hB with ⟨hBCl, hAB, _⟩; exact ⟨B, hBCl, hAB⟩
  · rintro ⟨C, hC, i, hiAt⟩
    obtain ⟨hiCl, _⟩ := lecticAt_closure_lecticPlus_of_closed hcl_ext hcl_mono hC hiAt
    have hNe : cands.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hiCl⟩⟩
    unfold nextClosureStep; dsimp only; split_ifs with hNe'
    · rfl
    · exact absurd hNe hNe'

theorem nextClosureStep_eq_none_iff {cl : Finset (Fin n) → Finset (Fin n)}
    (hcl_ext : ∀ X, X ⊆ cl X) (hcl_mono : Monotone cl) (hcl_idem : ∀ X, cl (cl X) = cl X)
    (A : Finset (Fin n)) :
    nextClosureStep cl A = none ↔ ¬ ∃ B : Finset (Fin n), cl B = B ∧ lecticLT A B := by
  rw [← Option.not_isSome_iff_eq_none]
  exact not_congr (ganter_nextClosure_thm hcl_ext hcl_mono hcl_idem A).2

section FinsetIntentClosure

variable {G : Type u} [Fintype G] (I : G → Fin n → Prop) [DecidableRel I]

/-- Computable `Finset` intent closure operator for a finite context `I : G → Fin n → Prop`. -/
def finsetIntentClosure (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun m ↦ ∀ g : G, (∀ y ∈ B, I g y) → I g m)

theorem finsetIntentClosure_def (B : Finset (Fin n)) :
    finsetIntentClosure I B = Finset.univ.filter (fun m ↦ ∀ g : G, (∀ y ∈ B, I g y) → I g m) := by
  rfl

theorem mem_finsetIntentClosure_iff (B : Finset (Fin n)) (m : Fin n) :
    m ∈ finsetIntentClosure I B ↔ ∀ g : G, (∀ y ∈ B, I g y) → I g m := by
  simp [finsetIntentClosure]

/-- Coercing `finsetIntentClosure I B` to `Set (Fin n)` agrees with `intentClosure I`. -/
theorem coe_finsetIntentClosure_eq (B : Finset (Fin n)) :
    (finsetIntentClosure I B : Set (Fin n)) = intentClosure I (B : Set (Fin n)) := by
  ext m; simp [mem_finsetIntentClosure_iff, mem_upperPolar_iff, mem_lowerPolar_iff]

/-- `finsetIntentClosure I` is extensive. -/
theorem finsetIntentClosure_extensive (B : Finset (Fin n)) : B ⊆ finsetIntentClosure I B :=
  fun m hm ↦ (mem_finsetIntentClosure_iff I B m).2 fun _ hg ↦ hg m hm

/-- `finsetIntentClosure I` is monotone. -/
theorem finsetIntentClosure_monotone : Monotone (finsetIntentClosure I) :=
  fun _ _ hB m hm ↦ (mem_finsetIntentClosure_iff I _ m).2 fun g hg ↦
    (mem_finsetIntentClosure_iff I _ m).1 hm g fun y hy ↦ hg y (hB hy)

/-- `finsetIntentClosure I` is idempotent. -/
theorem finsetIntentClosure_idempotent (B : Finset (Fin n)) :
    finsetIntentClosure I (finsetIntentClosure I B) = finsetIntentClosure I B :=
  Finset.Subset.antisymm
    (fun m hm ↦ (mem_finsetIntentClosure_iff I B m).2 fun g hg ↦
      (mem_finsetIntentClosure_iff I _ m).1 hm g fun y hy ↦
        (mem_finsetIntentClosure_iff I B y).1 hy g hg)
    (finsetIntentClosure_extensive I _)

/-- A `Finset` is fixed by `finsetIntentClosure I` iff it belongs to `intentClosureSystem I`. -/
theorem finsetIntentClosure_eq_self_iff (B : Finset (Fin n)) :
    finsetIntentClosure I B = B ↔ (B : Set (Fin n)) ∈ intentClosureSystem I := by
  rw [mem_intentClosureSystem_iff_polar]
  exact ⟨fun h ↦ by simpa [h] using (coe_finsetIntentClosure_eq I B).symm,
    fun h ↦ Finset.coe_injective (by rw [coe_finsetIntentClosure_eq]; exact h)⟩

end FinsetIntentClosure

end LecticNextClosure

section Witnesses

/-- Concrete `Fin 4` formal context with duplicate object `3 ~ 0` and duplicate attribute `3 ~ 2`:
object intents are `{0}`, `{1}`, `∅`, `{0}`. -/
def witnessContext4 (g m : Fin 4) : Prop :=
  (g = 0 ∧ m = 0) ∨ (g = 1 ∧ m = 1) ∨ (g = 3 ∧ m = 0)

/-- Concrete `Fin 3` formal context with closed intents `∅, {0}, {1}, Set.univ`:
object intents are `{0}`, `{1}`, `∅`. -/
def witnessContext3 (g m : Fin 3) : Prop :=
  (g = 0 ∧ m = 0) ∨ (g = 1 ∧ m = 1)

/-- Decidability of the incidence relation `witnessContext3`. -/
instance instDecidableRelWitnessContext3 : DecidableRel witnessContext3 :=
  fun g m ↦ inferInstanceAs (Decidable ((g = 0 ∧ m = 0) ∨ (g = 1 ∧ m = 1)))

/-- Concrete reduced-yet-non-minimum implicational base of cardinality `3` for `witnessContext3`. -/
def witnessReducedBase3 : Set (PaperLib.Set.Implication (Fin 3)) :=
  {⟨{2}, {0}⟩, ⟨{2}, {1}⟩, ⟨{0, 1}, {2}⟩}

/-- Witness showing clarification on `witnessContext4` is non-injective yet preserves the concept
lattice up to order isomorphism. -/
theorem witnessClarification_nonInjective_and_orderIso :
    ¬ Function.Injective (Quotient.mk (objectSetoid witnessContext4)) ∧
    ¬ Function.Injective (Quotient.mk (attributeSetoid witnessContext4)) ∧
    Nonempty (FormalConcept (Fin 4) (Fin 4) witnessContext4 ≃o
      FormalConcept (Quotient (objectSetoid witnessContext4))
        (Quotient (attributeSetoid witnessContext4))
        (clarifiedContext witnessContext4)) := by
  refine ⟨?_, ?_, ⟨clarifiedConceptOrderIso witnessContext4⟩⟩
  · intro hinj
    have hEq : Quotient.mk (objectSetoid witnessContext4) 0 =
        Quotient.mk (objectSetoid witnessContext4) 3 :=
      Quotient.sound ((objectSetoid_rel_iff_forall witnessContext4).2 fun m ↦ by
        fin_cases m <;> simp [witnessContext4])
    exact absurd (hinj hEq) (by decide)
  · intro hinj
    have hEq : Quotient.mk (attributeSetoid witnessContext4) 2 =
        Quotient.mk (attributeSetoid witnessContext4) 3 :=
      Quotient.sound ((attributeSetoid_rel_iff_forall witnessContext4).2 fun g ↦ by
        fin_cases g <;> simp [witnessContext4])
    exact absurd (hinj hEq) (by decide)

/-- Explicit Chu / context morphism projecting `witnessContext4` onto `witnessContext3`
by collapsing object `3 ↦ 0` and including attributes `Fin 3 ↪ Fin 4`. -/
def witnessContextMorphism43 : ContextMorphism witnessContext4 witnessContext3 where
  toObj g := if h : g.1 = 3 then 0 else ⟨g.1, by omega⟩
  toAttr m := ⟨m.1, by omega⟩
  compat g m := by fin_cases g <;> fin_cases m <;> simp [witnessContext4, witnessContext3]

/-- Witness verifying the Galois connection and object/attribute action of
`witnessContextMorphism43`. -/
theorem witnessContextMorphism43_galois_and_maps :
    GaloisConnection witnessContextMorphism43.map witnessContextMorphism43.comap ∧
    witnessContextMorphism43.map (objectConcept witnessContext4 3) =
      objectConcept witnessContext3 0 ∧
    witnessContextMorphism43.comap (attributeConcept witnessContext3 1) =
      attributeConcept witnessContext4 1 :=
  ⟨witnessContextMorphism43.galoisConnection,
    by simpa [witnessContextMorphism43] using
      witnessContextMorphism43.map_objectConcept (3 : Fin 4),
    by simpa [witnessContextMorphism43] using
      witnessContextMorphism43.comap_attributeConcept (1 : Fin 3)⟩

/-- Witness verifying density of object/attribute concepts on `witnessContext3` and standard-context
representation of `Set Bool`. -/
theorem witnessContext3_ganterWille_and_bool_standardContext :
    IsSupDense (Set.range (Concept.ofObject witnessContext3)) ∧
    IsInfDense (Set.range (Concept.ofAttribute witnessContext3)) ∧
    Nonempty (Set Bool ≃o FormalConcept {x : Set Bool // CompleteSupIrred x}
      {y : Set Bool // CompleteInfIrred y} (fun x y ↦ (x : Set Bool) ≤ (y : Set Bool))) :=
  ⟨isSupDense_range_ofObject witnessContext3, isInfDense_range_ofAttribute witnessContext3,
    finiteCompleteLattice_nonempty_standardContext (Set Bool)⟩

private theorem ssubset_singleton_eq_empty {α : Type*} {A : Set α} {x : α} (h : A ⊂ {x}) :
    A = ∅ := by
  ext y; simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hy ↦ h.2 (Set.singleton_subset_iff.2 ((h.1 hy : y = x) ▸ hy))

private theorem mem_intentClosure_witnessContext3 {B : Set (Fin 3)} {x : Fin 3} :
    x ∈ intentClosure witnessContext3 B ↔
      ((∀ y ∈ B, y = 0) → x = 0) ∧ ((∀ y ∈ B, y = 1) → x = 1) ∧ B.Nonempty := by
  rw [Concept.mem_intentClosure_iff]
  constructor
  · intro h
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, ?_⟩
    · have := h 0 fun y hy ↦ Or.inl ⟨rfl, h0 y hy⟩; simpa [witnessContext3] using this
    · have := h 1 fun y hy ↦ Or.inr ⟨rfl, h1 y hy⟩; simpa [witnessContext3] using this
    · by_contra hne
      have := h 2 fun y hy ↦ (hne ⟨y, hy⟩).elim; simp [witnessContext3] at this
  · rintro ⟨h0, h1, y, hy⟩ g hg
    fin_cases g
    · exact Or.inl ⟨rfl, h0 fun z hz ↦ by simpa [witnessContext3] using hg hz⟩
    · exact Or.inr ⟨rfl, h1 fun z hz ↦ by simpa [witnessContext3] using hg hz⟩
    · simpa [witnessContext3] using hg hy

private theorem intentClosure_witnessContext3_empty :
    intentClosure witnessContext3 (∅ : Set (Fin 3)) = ∅ := by
  ext x; rw [mem_intentClosure_witnessContext3]; simp

private theorem intentClosure_witnessContext3_two :
    intentClosure witnessContext3 ({2} : Set (Fin 3)) = Set.univ := by
  ext x; rw [mem_intentClosure_witnessContext3]; simp

private theorem mem_intentClosureSystem_witnessContext3_iff {B : Set (Fin 3)} :
    B ∈ intentClosureSystem witnessContext3 ↔ B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = Set.univ := by
  rw [mem_intentClosureSystem_iff_polar]
  constructor
  · intro h
    by_cases hE : B = ∅
    · exact Or.inl hE
    · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.2 hE
      by_cases h0 : ∀ y ∈ B, y = 0
      · exact Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ h0 x hx,
          fun hx ↦ (show x = y₀ from hx.trans (h0 y₀ hy₀).symm) ▸ hy₀⟩))
      · by_cases h1 : ∀ y ∈ B, y = 1
        · exact Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ h1 x hx,
            fun hx ↦ (show x = y₀ from hx.trans (h1 y₀ hy₀).symm) ▸ hy₀⟩)))
        · exact Or.inr (Or.inr (Or.inr (Set.ext fun x ↦ by
            have hx : x ∈ intentClosure witnessContext3 B := by
              rw [mem_intentClosure_witnessContext3]
              simp [h0, h1, Set.nonempty_iff_ne_empty.2 hE]
            simpa [h] using hx)))
  · rintro (rfl | rfl | rfl | rfl) <;>
      (ext x; change x ∈ intentClosure witnessContext3 _ ↔ _;
        rw [mem_intentClosure_witnessContext3]; simp [Fin.forall_fin_succ])

private theorem ssubset_pair01_mem_closed {Q : Set (Fin 3)} (hQ : Q ⊂ {0, 1}) :
    Q ∈ intentClosureSystem witnessContext3 := by
  rw [mem_intentClosureSystem_witnessContext3_iff]
  by_cases h0 : (0 : Fin 3) ∈ Q <;> by_cases h1 : (1 : Fin 3) ∈ Q
  · exact (hQ.2 fun y hy ↦ by rcases hy with rfl | rfl <;> assumption).elim
  · exact Or.inr (Or.inl (Set.ext fun y ↦
      ⟨fun hy ↦ (hQ.1 hy).elim id fun h ↦ (h1 (h ▸ hy)).elim, fun h ↦ h ▸ h0⟩))
  · exact Or.inr (Or.inr (Or.inl (Set.ext fun y ↦
      ⟨fun hy ↦ (hQ.1 hy).elim (fun h ↦ (h0 (h ▸ hy)).elim) id, fun h ↦ h ▸ h1⟩)))
  · exact Or.inl (Set.ext fun y ↦ ⟨fun hy ↦
      (hQ.1 hy).elim (fun h ↦ h0 (h ▸ hy)) (fun h ↦ h1 (h ▸ hy)), False.elim⟩)

private theorem isPseudoIntent_witnessContext3_iff {P : Set (Fin 3)} :
    IsPseudoIntent witnessContext3 P ↔ P = {2} ∨ P = {0, 1} := by
  have hTwo : IsPseudoIntent witnessContext3 ({2} : Set (Fin 3)) := by
    rw [isPseudoIntent_recursive_iff]
    refine ⟨?_, fun Q hQ _ ↦ by
      rw [ssubset_singleton_eq_empty hQ, intentClosure_witnessContext3_empty]
      exact Set.empty_subset _⟩
    rw [mem_intentClosureSystem_witnessContext3_iff]
    simp only [Set.ext_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_univ]; decide
  have h01 : IsPseudoIntent witnessContext3 ({0, 1} : Set (Fin 3)) := by
    rw [isPseudoIntent_recursive_iff]
    refine ⟨?_, fun Q hQ _ ↦ by
      rw [← convexityHull_intentClosureSystem,
        Set.convexityHull_eq_self (ssubset_pair01_mem_closed hQ)]; exact hQ.1⟩
    rw [mem_intentClosureSystem_witnessContext3_iff]
    simp only [Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      Set.mem_univ]; decide
  refine ⟨fun hP ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hTwo) (fun h ↦ h ▸ h01)⟩
  rcases (isPseudoIntent_recursive_iff witnessContext3).1 hP with ⟨hNot, hRec⟩
  rw [mem_intentClosureSystem_witnessContext3_iff] at hNot
  by_cases h2 : (2 : Fin 3) ∈ P
  · left; by_contra hNe
    have hss : ({2} : Set (Fin 3)) ⊂ P := ⟨Set.singleton_subset_iff.2 h2,
      fun hsub ↦ hNe (Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 h2))⟩
    have hUniv : Set.univ ⊆ P := by rw [← intentClosure_witnessContext3_two]; exact hRec hss hTwo
    exact hNot (Or.inr (Or.inr (Or.inr (Set.eq_univ_of_univ_subset hUniv))))
  · right
    by_cases h0 : (0 : Fin 3) ∈ P <;> by_cases h1 : (1 : Fin 3) ∈ P
    · ext x; fin_cases x <;> simp [h0, h1, h2]
    · exact (hNot (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])))).elim
    · exact (hNot (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))))).elim
    · exact (hNot (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))).elim

/-- Witness separating the minimum canonical basis (size 2) from a reduced basis (size 3). -/
theorem witnessContext3_duquenneGuigues_strict_minimality :
    (duquenneGuiguesCanonicalBase witnessContext3).ncard = 2 ∧
    PaperLib.Set.IsMinimumBase (intentClosureSystem witnessContext3)
      (duquenneGuiguesCanonicalBase witnessContext3) ∧
    PaperLib.Set.IsReducedBase (intentClosureSystem witnessContext3) witnessReducedBase3 ∧
    witnessReducedBase3.ncard = 3 := by
  have hDG := duquenneGuigues_pseudoIntent_minimumBasis witnessContext3
  have hCard2 : (duquenneGuiguesCanonicalBase witnessContext3).ncard = 2 := by
    have hSet : {P : Set (Fin 3) | IsPseudoIntent witnessContext3 P} =
        {({2} : Set (Fin 3)), {0, 1}} := by ext P; simp [isPseudoIntent_witnessContext3_iff]
    rw [hDG.2.1, hSet, Set.ncard_pair]
    exact fun hEq ↦ absurd (congrArg ((2 : Fin 3) ∈ ·) hEq) (by simp)
  have hSatRed : ∀ S : Set (Fin 3),
      PaperLib.Set.SatisfiesBase witnessReducedBase3 S ↔
        S ∈ intentClosureSystem witnessContext3 := by
    intro S; rw [mem_intentClosureSystem_witnessContext3_iff, PaperLib.Set.satisfiesBase_iff]
    constructor
    · intro h
      have h20 : (2 : Fin 3) ∈ S → (0 : Fin 3) ∈ S := fun h2 ↦
        (h (r := ⟨{2}, {0}⟩) (Or.inl rfl) (Set.singleton_subset_iff.2 h2)) rfl
      have h21 : (2 : Fin 3) ∈ S → (1 : Fin 3) ∈ S := fun h2 ↦
        (h (r := ⟨{2}, {1}⟩) (Or.inr (Or.inl rfl)) (Set.singleton_subset_iff.2 h2)) rfl
      have h012 : (0 : Fin 3) ∈ S → (1 : Fin 3) ∈ S → (2 : Fin 3) ∈ S := fun h0 h1 ↦
        (h (r := ⟨{0, 1}, {2}⟩) (Or.inr (Or.inr rfl))
          (fun _ hx ↦ hx.elim (fun e ↦ e ▸ h0) (fun e ↦ e ▸ h1))) rfl
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S
      · exact Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1, h2])))
      · exact (h2 (h012 h0 h1)).elim
      · exact (h1 (h21 h2)).elim
      · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))
      · exact (h0 (h20 h2)).elim
      · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])))
      · exact (h0 (h20 h2)).elim
      · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])
    · rintro (rfl | rfl | rfl | rfl) r hr hsub
      · rcases hr with rfl | rfl | rfl <;>
          [exact (hsub rfl).elim; exact (hsub rfl).elim; exact (hsub (Or.inl rfl)).elim]
      · rcases hr with rfl | rfl | rfl <;>
          [exact absurd (hsub rfl) (by decide); exact absurd (hsub rfl) (by decide);
            exact absurd (hsub (Or.inr rfl)) (by decide)]
      · rcases hr with rfl | rfl | rfl <;>
          [exact absurd (hsub rfl) (by decide); exact absurd (hsub rfl) (by decide);
            exact absurd (hsub (Or.inl rfl)) (by decide)]
      · exact Set.subset_univ _
  have hBaseRed : PaperLib.Set.IsImplicationalBase (intentClosureSystem witnessContext3)
      witnessReducedBase3 := by
    rw [PaperLib.Set.isImplicationalBase_iff]
    ext S; rw [PaperLib.Set.mem_baseClosedSets_iff, hSatRed]
  have hLeftRed : PaperLib.Set.IsLeftReducedBase (intentClosureSystem witnessContext3)
      witnessReducedBase3 := by
    refine ⟨hBaseRed, fun r hr A' hA' hBase' ↦ ?_⟩
    have hValid := (validIn_intentClosureSystem_iff witnessContext3 ⟨A', r.conclusion⟩).1
      (hBase'.validSubbase (r := ⟨A', r.conclusion⟩) (Or.inr rfl))
    rcases hr with rfl | rfl | rfl
    · rw [ssubset_singleton_eq_empty hA', intentClosure_witnessContext3_empty] at hValid
      exact Set.notMem_empty (0 : Fin 3) (hValid rfl)
    · rw [ssubset_singleton_eq_empty hA', intentClosure_witnessContext3_empty] at hValid
      exact Set.notMem_empty (1 : Fin 3) (hValid rfl)
    · rw [← convexityHull_intentClosureSystem,
        Set.convexityHull_eq_self (ssubset_pair01_mem_closed hA')] at hValid
      exact absurd (hA'.1 (hValid rfl)) (by simp)
  have hRightRed : PaperLib.Set.IsRightReducedBase (intentClosureSystem witnessContext3)
      witnessReducedBase3 := by
    have hNotCl : ∀ S : Set (Fin 3), S = {1, 2} ∨ S = {0, 2} ∨ S = {0, 1} →
        S ∉ intentClosureSystem witnessContext3 := by
      rintro S (rfl | rfl | rfl) hMem <;>
        (rw [mem_intentClosureSystem_witnessContext3_iff] at hMem
         simp only [Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
           Set.mem_empty_iff_false, Set.mem_univ] at hMem
         exact absurd hMem (by decide))
    refine ⟨hBaseRed, fun r hr B' hB' hBase' ↦ ?_⟩
    rcases hr with rfl | rfl | rfl
    · rw [ssubset_singleton_eq_empty hB'] at hBase'
      exact hNotCl {1, 2} (Or.inl rfl) (hBase'.mem_iff_satisfiesBase.2
        (PaperLib.Set.satisfiesBase_iff.2 fun s hs ↦ by
          rcases hs with ⟨rfl | rfl | rfl, hsNe⟩ | rfl <;>
            [exact (hsNe rfl).elim; exact fun _ ↦ Set.singleton_subset_iff.2 (Or.inl rfl);
              exact fun hsub ↦ absurd (hsub (Or.inl rfl)) (by decide);
              exact fun _ ↦ Set.empty_subset _]))
    · rw [ssubset_singleton_eq_empty hB'] at hBase'
      exact hNotCl {0, 2} (Or.inr (Or.inl rfl)) (hBase'.mem_iff_satisfiesBase.2
        (PaperLib.Set.satisfiesBase_iff.2 fun s hs ↦ by
          rcases hs with ⟨rfl | rfl | rfl, hsNe⟩ | rfl <;>
            [exact fun _ ↦ Set.singleton_subset_iff.2 (Or.inl rfl); exact (hsNe rfl).elim;
              exact fun hsub ↦ absurd (hsub (Or.inr rfl)) (by decide);
              exact fun _ ↦ Set.empty_subset _]))
    · rw [ssubset_singleton_eq_empty hB'] at hBase'
      exact hNotCl {0, 1} (Or.inr (Or.inr rfl)) (hBase'.mem_iff_satisfiesBase.2
        (PaperLib.Set.satisfiesBase_iff.2 fun s hs ↦ by
          rcases hs with ⟨rfl | rfl | rfl, hsNe⟩ | rfl <;>
            [exact fun hsub ↦ absurd (hsub rfl) (by decide);
              exact fun hsub ↦ absurd (hsub rfl) (by decide);
              exact (hsNe rfl).elim; exact fun _ ↦ Set.empty_subset _]))
  have hRedCard : witnessReducedBase3.ncard = 3 := by
    have h12 : (⟨{2}, {0}⟩ : PaperLib.Set.Implication (Fin 3)) ∉
        ({⟨{2}, {1}⟩, ⟨{0, 1}, {2}⟩} : Set (PaperLib.Set.Implication (Fin 3))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, PaperLib.Set.Implication.mk.injEq]
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
        [exact absurd (congrArg ((0 : Fin 3) ∈ ·) h) (by simp);
          exact absurd (congrArg ((2 : Fin 3) ∈ ·) h) (by simp)]
    have h23 : (⟨{2}, {1}⟩ : PaperLib.Set.Implication (Fin 3)) ≠ ⟨{0, 1}, {2}⟩ :=
      fun h ↦ absurd (congrArg (fun r ↦ (2 : Fin 3) ∈ r.premise) h) (by simp)
    rw [witnessReducedBase3, Set.ncard_insert_of_notMem h12, Set.ncard_pair h23]
  exact ⟨hCard2, hDG.2.2.1, ⟨hLeftRed, hRightRed⟩, hRedCard⟩

private theorem finsetIntentClosure_witnessContext3_closed_iff {B : Finset (Fin 3)} :
    finsetIntentClosure witnessContext3 B = B ↔ B = ∅ ∨ B = {1} ∨ B = {0} ∨ B = {0, 1, 2} := by
  rw [finsetIntentClosure_eq_self_iff, mem_intentClosureSystem_witnessContext3_iff]
  have hU : (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) = Set.univ := by
    ext x; fin_cases x <;> simp
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Finset.coe_injective (by simpa using h))) fun h ↦
      h.elim (fun h ↦ Or.inr (Or.inr (Or.inl (Finset.coe_injective (by simpa using h))))) fun h ↦
        h.elim (fun h ↦ Or.inr (Or.inl (Finset.coe_injective (by simpa using h))))
          (fun h ↦ Or.inr (Or.inr (Or.inr (Finset.coe_injective (h.trans hU.symm))))),
    fun h ↦ h.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦
      h.elim (fun h ↦ Or.inr (Or.inr (Or.inl (by simp [h])))) fun h ↦
        h.elim (fun h ↦ Or.inr (Or.inl (by simp [h]))) (fun h ↦ Or.inr (Or.inr (Or.inr (h ▸ hU))))⟩

/-- Witness executing Ganter's Next-Closure algorithm across all intents of `witnessContext3`. -/
theorem witnessContext3_nextClosure_enumeration :
    let cl := finsetIntentClosure witnessContext3
    nextClosureStep cl ∅ = some {1} ∧ nextClosureStep cl {1} = some {0} ∧
    nextClosureStep cl {0} = some {0, 1, 2} ∧ nextClosureStep cl {0, 1, 2} = none ∧
    lecticLT (∅ : Finset (Fin 3)) {1} ∧ lecticLT ({1} : Finset (Fin 3)) {0} ∧
    lecticLT ({0} : Finset (Fin 3)) {0, 1, 2} := by
  intro cl
  have hext := finsetIntentClosure_extensive witnessContext3
  have hmono := finsetIntentClosure_monotone witnessContext3
  have hidem := finsetIntentClosure_idempotent witnessContext3
  have hCl := @finsetIntentClosure_witnessContext3_closed_iff
  have h12 : lecticLT (∅ : Finset (Fin 3)) {1} :=
    ⟨1, by decide, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have h23 : lecticLT ({1} : Finset (Fin 3)) {0} :=
    ⟨0, by decide, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have h34 : lecticLT ({0} : Finset (Fin 3)) {0, 1, 2} :=
    ⟨1, by decide, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩
  have h13 := lecticLT_trans h12 h23
  have h24 := lecticLT_trans h23 h34
  have h14 := lecticLT_trans h13 h34
  refine ⟨?_, ?_, ?_, ?_, h12, h23, h34⟩
  · exact ((ganter_nextClosure_thm hext hmono hidem ∅).1 _).2
      ⟨hCl.2 (Or.inr (Or.inl rfl)), h12, fun C hC hAC ↦ by
        rcases hCl.1 hC with rfl | rfl | rfl | rfl <;>
          [exact (lecticLT_irrefl _ hAC).elim; exact Or.inl rfl; exact Or.inr h23;
            exact Or.inr h24]⟩
  · exact ((ganter_nextClosure_thm hext hmono hidem {1}).1 _).2
      ⟨hCl.2 (Or.inr (Or.inr (Or.inl rfl))), h23, fun C hC hAC ↦ by
        rcases hCl.1 hC with rfl | rfl | rfl | rfl <;>
          [exact (lecticLT_asymm h12 hAC).elim; exact (lecticLT_irrefl _ hAC).elim;
            exact Or.inl rfl; exact Or.inr h34]⟩
  · exact ((ganter_nextClosure_thm hext hmono hidem {0}).1 _).2
      ⟨hCl.2 (Or.inr (Or.inr (Or.inr rfl))), h34, fun C hC hAC ↦ by
        rcases hCl.1 hC with rfl | rfl | rfl | rfl <;>
          [exact (lecticLT_asymm h13 hAC).elim; exact (lecticLT_asymm h23 hAC).elim;
            exact (lecticLT_irrefl _ hAC).elim; exact Or.inl rfl]⟩
  · rw [nextClosureStep_eq_none_iff hext hmono hidem]
    rintro ⟨B, hB, hAB⟩
    rcases hCl.1 hB with rfl | rfl | rfl | rfl <;>
      [exact lecticLT_asymm h14 hAB; exact lecticLT_asymm h24 hAB;
        exact lecticLT_asymm h34 hAB; exact lecticLT_irrefl _ hAB]

end Witnesses

end PaperLib.Order.AntichainConceptContinuous

end
