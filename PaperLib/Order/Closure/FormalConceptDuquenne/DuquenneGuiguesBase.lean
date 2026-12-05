module

public import PaperLib.Order.CompleteLattice.ContextClosure
public import PaperLib.Order.Closure.ImplicationalBase.Optimality

import PaperLib.Order.CompleteLattice.FormalConcept
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.FinCases

/-!
# Formal Concept Analysis, Armstrong's Calculus, and the Duquenne–Guigues Base

This module develops the foundational theory of Formal Concept Analysis (Ganter–Wille, 1999),
Armstrong's implication calculus (Armstrong, 1974), and the Duquenne–Guigues canonical stem base
(Guigues–Duquenne, 1986) over canonical `Concept` and `PaperLib.Set.Implication` carriers.

## Main declarations

- `PaperLib.Order.GanterMeasureArguesian.FormalContext`: canonical carrier alias `G → M → Prop`
  with `ConceptLattice` (`Concept G M K`), polar maps `extentPolar` and `intentPolar`, closure
  operators `extentClosureOp` and `intentClosureOp`, object/attribute embeddings `gamma` and
  `mu`, and closure systems `intentClosureSystem` and `extentClosureSystem`.
- `PaperLib.Order.GanterMeasureArguesian.ganterWille_fundamentalConceptLattice_thm`: Ganter–Wille's
  Basic Theorem on Concept Lattices (Parts I and II), establishing complete-lattice inf/sup
  formulas, join-density of `Set.range K.gamma`, meet-density of `Set.range K.mu`, and the exact
  order reconstruction equivalence `Nonempty (L ≃o K.ConceptLattice)`.
- `PaperLib.Order.GanterMeasureArguesian.ArmstrongDerives`, `armstrongDerives_sound`,
  `armstrongDerives_complete`, `armstrongDerives_iff_validIn`: Armstrong's inference system
  (`ax`, `refl`, `aug`, `trans`), derived rules, soundness, and finite completeness.
- `PaperLib.Order.GanterMeasureArguesian.FormalContext.IsPseudoIntent`,
  `FormalContext.isPseudoIntent_iff_ganterWille`, `FormalContext.duquenneGuiguesBase`, and
  `PaperLib.Order.GanterMeasureArguesian.duquenneGuigues_pseudoIntent_minImplBase`: Ganter–Wille's
  recursive characterization of pseudo-intents, the Duquenne–Guigues canonical base, exact
  minimum cardinality, Armstrong completeness, and premise-minimality.
- Non-vacuity and sharpness witnesses on a non-modular 5-element pentagon (`N₅`) context over
  `Fin 3 → Fin 3 → Prop`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Order.GanterMeasureArguesian

universe u v w

/-! ### 1. Formal Contexts, Polar Galois Connections, and Closure Systems -/

/-- A formal context `(G, M, I)` represented directly as a binary incidence relation
`G → M → Prop` between objects `G` and attributes `M`. -/
abbrev FormalContext (G : Type u) (M : Type v) : Type (max u v) :=
  G → M → Prop

namespace FormalContext

section PolarAPI

variable {G : Type u} {M : Type v} (K : FormalContext G M)

/-- The incidence predicate `K g m` packaged for dot-notation compatibility. -/
@[expose]
def rel (g : G) (m : M) : Prop :=
  K g m

theorem rel_def : K.rel = K := rfl

theorem rel_apply (g : G) (m : M) : K.rel g m ↔ K g m := Iff.rfl

/-- The concept lattice `𝔅(G, M, I)` of the formal context `K`, inheriting Mathlib's
`CompleteLattice` structure on `Concept G M K`. -/
abbrev ConceptLattice : Type (max u v) :=
  Concept G M K

/-- The extent polar (derivation operator `B ↦ B'`) sending an attribute set `B : Set M` to the
objects incident to all attributes in `B`. -/
@[expose]
def extentPolar (B : Set M) : Set G :=
  lowerPolar K B

/-- The intent polar (derivation operator `A ↦ A'`) sending an object set `A : Set G` to the
attributes shared by all objects in `A`. -/
@[expose]
def intentPolar (A : Set G) : Set M :=
  upperPolar K A

/-- The extent closure operator `A ↦ A''` on `Set G`. -/
@[expose]
def extentClosureOp : ClosureOperator (Set G) :=
  extentClosure K

/-- The intent closure operator `B ↦ B''` on `Set M`. -/
@[expose]
def intentClosureOp : ClosureOperator (Set M) :=
  intentClosure K

/-- The canonical object-concept embedding `γ : G → K.ConceptLattice`. -/
@[expose]
def gamma (g : G) : K.ConceptLattice :=
  Concept.ofObject K g

/-- The canonical attribute-concept embedding `μ : M → K.ConceptLattice`. -/
@[expose]
def mu (m : M) : K.ConceptLattice :=
  Concept.ofAttribute K m

/-- The closure system of all intents of the formal context `K`. -/
@[expose]
def intentClosureSystem : Set (Set M) :=
  {B : Set M | K.intentClosureOp.IsClosed B}

/-- The closure system of all extents of the formal context `K`. -/
@[expose]
def extentClosureSystem : Set (Set G) :=
  {A : Set G | K.extentClosureOp.IsClosed A}

theorem extentPolar_def : K.extentPolar = lowerPolar K := rfl

theorem extentPolar_apply (B : Set M) : K.extentPolar B = lowerPolar K B := rfl

theorem intentPolar_def : K.intentPolar = upperPolar K := rfl

theorem intentPolar_apply (A : Set G) : K.intentPolar A = upperPolar K A := rfl

theorem extentClosureOp_def : K.extentClosureOp = extentClosure K := rfl

theorem extentClosureOp_apply (A : Set G) :
    K.extentClosureOp A = K.extentPolar (K.intentPolar A) := rfl

theorem intentClosureOp_def : K.intentClosureOp = intentClosure K := rfl

theorem intentClosureOp_apply (B : Set M) :
    K.intentClosureOp B = K.intentPolar (K.extentPolar B) := rfl

theorem gamma_def : K.gamma = Concept.ofObject K := rfl

theorem gamma_apply (g : G) : K.gamma g = Concept.ofObject K g := rfl

theorem mu_def : K.mu = Concept.ofAttribute K := rfl

theorem mu_apply (m : M) : K.mu m = Concept.ofAttribute K m := rfl

theorem intentClosureSystem_def :
    K.intentClosureSystem = {B : Set M | K.intentClosureOp.IsClosed B} := rfl

theorem extentClosureSystem_def :
    K.extentClosureSystem = {A : Set G | K.extentClosureOp.IsClosed A} := rfl

@[grind =] theorem mem_extentPolar_iff {B : Set M} {g : G} :
    g ∈ K.extentPolar B ↔ ∀ ⦃m : M⦄, m ∈ B → K g m := Iff.rfl

@[grind =] theorem mem_intentPolar_iff {A : Set G} {m : M} :
    m ∈ K.intentPolar A ↔ ∀ ⦃g : G⦄, g ∈ A → K g m := Iff.rfl

@[simp, grind =] theorem extentPolar_empty : K.extentPolar ∅ = Set.univ := lowerPolar_empty K

@[simp, grind =] theorem intentPolar_empty : K.intentPolar ∅ = Set.univ := upperPolar_empty K

@[grind =] theorem mem_extentPolar_singleton {m : M} {g : G} :
    g ∈ K.extentPolar {m} ↔ K g m := mem_lowerPolar_singleton K

@[grind =] theorem mem_intentPolar_singleton {g : G} {m : M} :
    m ∈ K.intentPolar {g} ↔ K g m := mem_upperPolar_singleton K

@[simp, grind =] theorem extentPolar_union (B₁ B₂ : Set M) :
    K.extentPolar (B₁ ∪ B₂) = K.extentPolar B₁ ∩ K.extentPolar B₂ := lowerPolar_union K B₁ B₂

@[simp, grind =] theorem intentPolar_union (A₁ A₂ : Set G) :
    K.intentPolar (A₁ ∪ A₂) = K.intentPolar A₁ ∩ K.intentPolar A₂ := upperPolar_union K A₁ A₂

@[simp, grind =] theorem extentPolar_iUnion {ι : Sort*} (f : ι → Set M) :
    K.extentPolar (⋃ i, f i) = ⋂ i, K.extentPolar (f i) := lowerPolar_iUnion K f

@[simp, grind =] theorem intentPolar_iUnion {ι : Sort*} (f : ι → Set G) :
    K.intentPolar (⋃ i, f i) = ⋂ i, K.intentPolar (f i) := upperPolar_iUnion K f

theorem subset_intentPolar_iff_subset_extentPolar {A : Set G} {B : Set M} :
    B ⊆ K.intentPolar A ↔ A ⊆ K.extentPolar B := subset_upperPolar_iff_subset_lowerPolar

theorem gc_intentPolar_extentPolar :
    GaloisConnection (OrderDual.toDual ∘ K.intentPolar) (K.extentPolar ∘ OrderDual.ofDual) :=
  gc_upperPolar_lowerPolar K

theorem gc_extentPolar_intentPolar :
    GaloisConnection (OrderDual.toDual ∘ K.extentPolar) (K.intentPolar ∘ OrderDual.ofDual) :=
  gc_lowerPolar_upperPolar K

theorem extentPolar_anti : Antitone K.extentPolar := lowerPolar_anti K

theorem intentPolar_anti : Antitone K.intentPolar := upperPolar_anti K

theorem subset_extentClosureOp (A : Set G) : A ⊆ K.extentClosureOp A :=
  subset_lowerPolar_upperPolar K A

theorem subset_intentClosureOp (B : Set M) : B ⊆ K.intentClosureOp B :=
  subset_upperPolar_lowerPolar K B

@[simp, grind =] theorem intentPolar_extentPolar_intentPolar (A : Set G) :
    K.intentPolar (K.extentPolar (K.intentPolar A)) = K.intentPolar A :=
  upperPolar_lowerPolar_upperPolar K A

@[simp, grind =] theorem extentPolar_intentPolar_extentPolar (B : Set M) :
    K.extentPolar (K.intentPolar (K.extentPolar B)) = K.extentPolar B :=
  lowerPolar_upperPolar_lowerPolar K B

@[grind =] theorem mem_extentClosureOp_iff (A : Set G) (g : G) :
    g ∈ K.extentClosureOp A ↔ ∀ m : M, (∀ ⦃x : G⦄, x ∈ A → K x m) → K g m := Iff.rfl

@[grind =] theorem mem_intentClosureOp_iff (B : Set M) (m : M) :
    m ∈ K.intentClosureOp B ↔ ∀ g : G, (∀ ⦃y : M⦄, y ∈ B → K g y) → K g m := Iff.rfl

@[simp, grind =] theorem isClosed_extentClosureOp_iff {A : Set G} :
    K.extentClosureOp.IsClosed A ↔ K.extentPolar (K.intentPolar A) = A := Iff.rfl

@[simp, grind =] theorem isClosed_intentClosureOp_iff {B : Set M} :
    K.intentClosureOp.IsClosed B ↔ K.intentPolar (K.extentPolar B) = B := Iff.rfl

@[simp, grind =] theorem extentClosureOp_univ : K.extentClosureOp Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (K.subset_extentClosureOp Set.univ)

@[simp, grind =] theorem intentClosureOp_univ : K.intentClosureOp Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (K.subset_intentClosureOp Set.univ)

@[grind =] theorem extentClosureOp_idem (A : Set G) :
    K.extentClosureOp (K.extentClosureOp A) = K.extentClosureOp A := K.extentClosureOp.idempotent A

@[grind =] theorem intentClosureOp_idem (B : Set M) :
    K.intentClosureOp (K.intentClosureOp B) = K.intentClosureOp B := K.intentClosureOp.idempotent B

@[gcongr] theorem extentClosureOp_mono {A₁ A₂ : Set G} (h : A₁ ⊆ A₂) :
    K.extentClosureOp A₁ ⊆ K.extentClosureOp A₂ := K.extentClosureOp.monotone h

@[gcongr] theorem intentClosureOp_mono {B₁ B₂ : Set M} (h : B₁ ⊆ B₂) :
    K.intentClosureOp B₁ ⊆ K.intentClosureOp B₂ := K.intentClosureOp.monotone h

@[simp, grind =] theorem gamma_extent (g : G) : (K.gamma g).extent = K.extentClosureOp {g} := rfl

@[simp, grind =] theorem gamma_intent (g : G) : (K.gamma g).intent = K.intentPolar {g} := rfl

@[simp, grind =] theorem mu_extent (m : M) : (K.mu m).extent = K.extentPolar {m} := rfl

@[simp, grind =] theorem mu_intent (m : M) : (K.mu m).intent = K.intentClosureOp {m} := rfl

@[simp, grind =] theorem gamma_le_iff {g : G} {c : K.ConceptLattice} :
    K.gamma g ≤ c ↔ g ∈ c.extent := by
  rw [gamma_apply, Concept.ofObjects_le_iff, Set.singleton_subset_iff]

@[simp, grind =] theorem le_mu_iff {c : K.ConceptLattice} {m : M} :
    c ≤ K.mu m ↔ m ∈ c.intent := by
  rw [mu_apply, Concept.le_ofAttributes_iff, Set.singleton_subset_iff]

theorem gamma_le_mu_iff {g : G} {m : M} : K.gamma g ≤ K.mu m ↔ K g m := by
  simp [mem_intentPolar_singleton]

theorem rel_extent_intent {c : K.ConceptLattice} {g : G} {m : M}
    (hg : g ∈ c.extent) (hm : m ∈ c.intent) : K g m := c.rel_extent_intent hg hm

@[simp, grind =] theorem mem_intentClosureSystem_iff {B : Set M} :
    B ∈ K.intentClosureSystem ↔ K.intentPolar (K.extentPolar B) = B := Iff.rfl

theorem mem_intentClosureSystem_iff_isIntent {B : Set M} :
    B ∈ K.intentClosureSystem ↔ Order.IsIntent K B :=
  Order.isClosed_intentClosure_iff_isIntent K B

@[simp, grind =] theorem mem_extentClosureSystem_iff {A : Set G} :
    A ∈ K.extentClosureSystem ↔ K.extentPolar (K.intentPolar A) = A := Iff.rfl

theorem mem_extentClosureSystem_iff_isExtent {A : Set G} :
    A ∈ K.extentClosureSystem ↔ Order.IsExtent K A :=
  Order.isClosed_extentClosure_iff_isExtent K A

theorem intentPolar_mem_intentClosureSystem (A : Set G) :
    K.intentPolar A ∈ K.intentClosureSystem := by simp [mem_intentClosureSystem_iff]

theorem extentPolar_mem_extentClosureSystem (B : Set M) :
    K.extentPolar B ∈ K.extentClosureSystem := by simp [mem_extentClosureSystem_iff]

theorem intentClosureOp_mem_intentClosureSystem (B : Set M) :
    K.intentClosureOp B ∈ K.intentClosureSystem :=
  K.intentPolar_mem_intentClosureSystem (K.extentPolar B)

theorem extentClosureOp_mem_extentClosureSystem (A : Set G) :
    K.extentClosureOp A ∈ K.extentClosureSystem :=
  K.extentPolar_mem_extentClosureSystem (K.intentPolar A)

theorem isClosureSystem_intentClosureSystem :
    PaperLib.Set.IsClosureSystem K.intentClosureSystem := by
  refine ⟨K.intentClosureOp_univ, fun D hDC ↦ ?_⟩
  rw [mem_intentClosureSystem_iff_isIntent]
  have hS : ∀ B : D, Order.IsIntent K (B : Set M) := fun B ↦
    (K.mem_intentClosureSystem_iff_isIntent).mp (hDC B.2)
  have hEq : ⋂₀ D = ⋂ B : D, (B : Set M) := by ext m; simp
  rw [hEq]; exact Order.IsIntent.iInter _ hS

theorem isClosureSystem_extentClosureSystem :
    PaperLib.Set.IsClosureSystem K.extentClosureSystem := by
  refine ⟨K.extentClosureOp_univ, fun D hDC ↦ ?_⟩
  rw [mem_extentClosureSystem_iff_isExtent]
  have hS : ∀ A : D, Order.IsExtent K (A : Set G) := fun A ↦
    (K.mem_extentClosureSystem_iff_isExtent).mp (hDC A.2)
  have hEq : ⋂₀ D = ⋂ A : D, (A : Set G) := by ext g; simp
  rw [hEq]; exact Order.IsExtent.iInter _ hS

@[simp, grind =] theorem convexityHull_intentClosureSystem_eq (B : Set M) :
    Set.convexityHull K.intentClosureSystem B = K.intentClosureOp B := by
  refine subset_antisymm
    (Set.convexityHull_min (K.subset_intentClosureOp B)
      (K.intentClosureOp_mem_intentClosureSystem B))
    (Set.subset_sInter fun T hT ↦ ?_)
  calc K.intentClosureOp B ⊆ K.intentClosureOp T := K.intentClosureOp_mono hT.2
    _ = T := (K.mem_intentClosureSystem_iff).mp hT.1

@[simp, grind =] theorem convexityHull_extentClosureSystem_eq (A : Set G) :
    Set.convexityHull K.extentClosureSystem A = K.extentClosureOp A := by
  refine subset_antisymm
    (Set.convexityHull_min (K.subset_extentClosureOp A)
      (K.extentClosureOp_mem_extentClosureSystem A))
    (Set.subset_sInter fun T hT ↦ ?_)
  calc K.extentClosureOp A ⊆ K.extentClosureOp T := K.extentClosureOp_mono hT.2
    _ = T := (K.mem_extentClosureSystem_iff).mp hT.1

theorem intent_mem_intentClosureSystem (c : K.ConceptLattice) :
    c.intent ∈ K.intentClosureSystem := by
  rw [mem_intentClosureSystem_iff_isIntent]; exact c.isIntent_intent

theorem extent_mem_extentClosureSystem (c : K.ConceptLattice) :
    c.extent ∈ K.extentClosureSystem := by
  rw [mem_extentClosureSystem_iff_isExtent]; exact c.isExtent_extent

end PolarAPI

/-! ### 2. Fundamental Theorem on Concept Lattices and Closed-Set Isomorphisms -/

section FundamentalTheorem

variable {G : Type u} {M : Type v} (K : FormalContext G M)

/-- Canonical order isomorphism `K.ConceptLattice ≃o K.extentClosureOp.Closeds`. -/
@[expose] def orderIsoExtentCloseds : K.ConceptLattice ≃o K.extentClosureOp.Closeds :=
  Concept.conceptOrderIsoExtentCloseds K

/-- Canonical order isomorphism `K.ConceptLattice ≃o (K.intentClosureOp.Closeds)ᵒᵈ`. -/
@[expose] def orderIsoIntentClosedsDual : K.ConceptLattice ≃o (K.intentClosureOp.Closeds)ᵒᵈ :=
  Concept.conceptOrderIsoIntentClosedsDual K

/-- Canonical order isomorphism `K.extentClosureOp.Closeds ≃o (K.intentClosureOp.Closeds)ᵒᵈ`. -/
@[expose] def extentClosedsOrderIsoIntentClosedsDual :
    K.extentClosureOp.Closeds ≃o (K.intentClosureOp.Closeds)ᵒᵈ :=
  Order.extentClosedsOrderIsoIntentClosedsDual K

theorem orderIsoExtentCloseds_def :
    K.orderIsoExtentCloseds = Concept.conceptOrderIsoExtentCloseds K := rfl

@[simp, grind =] theorem orderIsoExtentCloseds_apply (c : K.ConceptLattice) :
    (K.orderIsoExtentCloseds c : Set G) = c.extent := rfl

@[simp, grind =] theorem orderIsoExtentCloseds_symm_apply (s : K.extentClosureOp.Closeds) :
    (K.orderIsoExtentCloseds).symm s =
      Concept.ofIsExtent K s.1 (Order.isExtent_iff.2 s.2) := rfl

theorem orderIsoIntentClosedsDual_def :
    K.orderIsoIntentClosedsDual = Concept.conceptOrderIsoIntentClosedsDual K := rfl

@[simp, grind =] theorem orderIsoIntentClosedsDual_apply (c : K.ConceptLattice) :
    ((OrderDual.ofDual (K.orderIsoIntentClosedsDual c) :
      K.intentClosureOp.Closeds) : Set M) = c.intent := rfl

@[simp, grind =] theorem orderIsoIntentClosedsDual_symm_apply (t : (K.intentClosureOp.Closeds)ᵒᵈ) :
    (K.orderIsoIntentClosedsDual).symm t =
      Concept.ofIsIntent K (OrderDual.ofDual t).1
        (Order.isIntent_iff.2 (OrderDual.ofDual t).2) := rfl

theorem orderIsoExtentCloseds_trans_intentClosedsDual :
    K.orderIsoExtentCloseds.trans K.extentClosedsOrderIsoIntentClosedsDual =
      K.orderIsoIntentClosedsDual := Concept.conceptOrderIsoExtentCloseds_trans K

/-- Canonical order isomorphism `L ≃o K.ConceptLattice` induced by join-dense and meet-dense
maps `γ : G → L`, `μ : M → L` satisfying `K g m ↔ γ g ≤ μ m`. -/
@[expose]
def orderIsoOfDenseMaps {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) :
    L ≃o K.ConceptLattice where
  toFun z :=
    { extent := {g : G | γ g ≤ z}
      intent := {m : M | z ≤ μ m}
      upperPolar_extent := by
        ext m; simp only [mem_upperPolar_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun h g hg ↦ (hrel g m).2 (hg.trans h)⟩
        rw [hγ.eq_sSup z]; refine sSup_le ?_; rintro x ⟨⟨g, rfl⟩, hgz⟩
        exact (hrel g m).1 (h hgz)
      lowerPolar_intent := by
        ext g; simp only [mem_lowerPolar_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun h m hm ↦ (hrel g m).2 (h.trans hm)⟩
        rw [hμ.eq_sInf z]; refine le_sInf ?_; rintro y ⟨⟨m, rfl⟩, hzm⟩
        exact (hrel g m).1 (h hzm) }
  invFun c := (Concept.orderIsoOfDenseMaps γ μ hγ hμ).symm
    { extent := c.extent
      intent := c.intent
      upperPolar_extent := by
        ext m; rw [mem_upperPolar_iff, ← c.upperPolar_extent, mem_upperPolar_iff]
        exact forall₂_congr fun g _ ↦ (hrel g m).symm
      lowerPolar_intent := by
        ext g; rw [mem_lowerPolar_iff, ← c.lowerPolar_intent, mem_lowerPolar_iff]
        exact forall₂_congr fun m _ ↦ (hrel g m).symm }
  left_inv z := (Concept.orderIsoOfDenseMaps γ μ hγ hμ).left_inv z
  right_inv c := by
    apply Concept.ext
    have hR := (Concept.orderIsoOfDenseMaps γ μ hγ hμ).apply_symm_apply
      { extent := c.extent
        intent := c.intent
        upperPolar_extent := by
          ext m; rw [mem_upperPolar_iff, ← c.upperPolar_extent, mem_upperPolar_iff]
          exact forall₂_congr fun g _ ↦ (hrel g m).symm
        lowerPolar_intent := by
          ext g; rw [mem_lowerPolar_iff, ← c.lowerPolar_intent, mem_lowerPolar_iff]
          exact forall₂_congr fun m _ ↦ (hrel g m).symm }
    simpa only [Concept.orderIsoOfDenseMaps_apply_extent] using congrArg Concept.extent hR
  map_rel_iff' {z₁ z₂} := by
    change {g : G | γ g ≤ z₁} ⊆ {g : G | γ g ≤ z₂} ↔ z₁ ≤ z₂
    refine ⟨fun h ↦ hγ.le_iff.2 ?_, fun hz g hg ↦ hg.trans hz⟩
    rintro x ⟨g, rfl⟩ hgz; exact h hgz

@[simp, grind =]
theorem orderIsoOfDenseMaps_apply_extent {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) (z : L) :
    (K.orderIsoOfDenseMaps γ μ hγ hμ hrel z).extent = {g : G | γ g ≤ z} :=
  rfl

@[simp, grind =]
theorem orderIsoOfDenseMaps_apply_intent {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) (z : L) :
    (K.orderIsoOfDenseMaps γ μ hγ hμ hrel z).intent = {m : M | z ≤ μ m} :=
  rfl

theorem orderIsoOfDenseMaps_apply_gamma {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) (g : G) :
    K.orderIsoOfDenseMaps γ μ hγ hμ hrel (γ g) = K.gamma g := by
  apply Concept.ext'
  ext m
  simp [mem_intentPolar_singleton, hrel]

theorem orderIsoOfDenseMaps_apply_mu {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) (m : M) :
    K.orderIsoOfDenseMaps γ μ hγ hμ hrel (μ m) = K.mu m := by
  apply Concept.ext
  ext g
  simp [mem_extentPolar_singleton, hrel]

theorem orderIsoOfDenseMaps_symm_apply_eq_iSup {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) (c : K.ConceptLattice) :
    (K.orderIsoOfDenseMaps γ μ hγ hμ hrel).symm c = ⨆ g ∈ c.extent, γ g :=
  rfl

theorem orderIsoOfDenseMaps_symm_apply_eq_iInf {L : Type w} [CompleteLattice L]
    (γ : G → L) (μ : M → L)
    (hγ : IsSupDense (Set.range γ)) (hμ : IsInfDense (Set.range μ))
    (hrel : ∀ g m, K g m ↔ γ g ≤ μ m) (c : K.ConceptLattice) :
    (K.orderIsoOfDenseMaps γ μ hγ hμ hrel).symm c = ⨅ m ∈ c.intent, μ m :=
  Concept.orderIsoOfDenseMaps_symm_apply_eq_sInf γ μ hγ hμ _

/-- Context isomorphism congruence: any bijection pair `(eG, eM)` preserving incidence induces
an order isomorphism `K₁.ConceptLattice ≃o K₂.ConceptLattice`. -/
theorem nonempty_orderIso_of_contextEquiv {G₁ : Type u} {M₁ : Type v} {G₂ : Type*} {M₂ : Type*}
    {K₁ : FormalContext G₁ M₁} {K₂ : FormalContext G₂ M₂}
    (eG : G₁ ≃ G₂) (eM : M₁ ≃ M₂)
    (hr : ∀ g m, K₁ g m ↔ K₂ (eG g) (eM m)) :
    Nonempty (K₁.ConceptLattice ≃o K₂.ConceptLattice) :=
  ⟨Concept.orderIsoCongr eG eM hr⟩

/-- A formal context `K` is *reduced* if no object's intent equals the intent of a set of
objects not containing it, and no attribute's extent equals the extent of a set of attributes
not containing it. -/
@[expose]
def IsReduced : Prop :=
  (∀ g : G, ¬ ∃ S : Set G, g ∉ S ∧ K.intentPolar {g} = K.intentPolar S) ∧
    (∀ m : M, ¬ ∃ T : Set M, m ∉ T ∧ K.extentPolar {m} = K.extentPolar T)

/-- Existence of the canonical reduced irreducible-context representation for complete lattices
whose complete join-irreducibles are join-dense and complete meet-irreducibles are meet-dense. -/
theorem exists_orderIso_completeIrred_reduced {L : Type w} [CompleteLattice L]
    (hJ : IsSupDense {x : L | CompleteSupIrred x})
    (hM : IsInfDense {y : L | CompleteInfIrred y}) :
    let KIrred : FormalContext {x : L | CompleteSupIrred x} {y : L | CompleteInfIrred y} :=
      fun x y ↦ (x : L) ≤ (y : L)
    Nonempty (L ≃o KIrred.ConceptLattice) ∧ KIrred.IsReduced :=
  ⟨⟨Concept.orderIsoOfCompleteIrred hJ hM⟩, Concept.isReduced_completeIrred hJ hM⟩

theorem conceptLattice_sInf_extent (S : Set K.ConceptLattice) :
    (sInf S).extent = ⋂ c ∈ S, c.extent := by
  simp [Concept.extent_sInf]

theorem conceptLattice_sInf_intent_eq_polar (S : Set K.ConceptLattice) :
    (sInf S).intent = K.intentPolar (⋂ c ∈ S, c.extent) := by
  simp [Concept.intent_sInf, K.intentPolar_apply]

theorem conceptLattice_sInf_intent (S : Set K.ConceptLattice) :
    (sInf S).intent = K.intentClosureOp (⋃ c ∈ S, c.intent) := by
  have hExt : (⋂ c ∈ S, c.extent) = K.extentPolar (⋃ c ∈ S, c.intent) := by
    ext g
    rw [Set.mem_iInter₂, K.mem_extentPolar_iff]
    refine ⟨fun h m hm ↦ ?_, fun h c hcS ↦ ?_⟩
    · obtain ⟨c, hcS, hmc⟩ := Set.mem_iUnion₂.mp hm
      exact K.rel_extent_intent (h c hcS) hmc
    · rw [← c.lowerPolar_intent]
      exact fun m hm ↦ h (Set.mem_iUnion₂.mpr ⟨c, hcS, hm⟩)
  rw [K.conceptLattice_sInf_intent_eq_polar S, hExt, K.intentClosureOp_apply]

theorem conceptLattice_sSup_intent (S : Set K.ConceptLattice) :
    (sSup S).intent = ⋂ c ∈ S, c.intent := by
  simp [Concept.intent_sSup]

theorem conceptLattice_sSup_extent_eq_polar (S : Set K.ConceptLattice) :
    (sSup S).extent = K.extentPolar (⋂ c ∈ S, c.intent) := by
  simp [Concept.extent_sSup, K.extentPolar_apply]

theorem conceptLattice_sSup_extent (S : Set K.ConceptLattice) :
    (sSup S).extent = K.extentClosureOp (⋃ c ∈ S, c.extent) := by
  have hInt : (⋂ c ∈ S, c.intent) = K.intentPolar (⋃ c ∈ S, c.extent) := by
    ext m
    rw [Set.mem_iInter₂, K.mem_intentPolar_iff]
    refine ⟨fun h g hg ↦ ?_, fun h c hcS ↦ ?_⟩
    · obtain ⟨c, hcS, hgc⟩ := Set.mem_iUnion₂.mp hg
      exact K.rel_extent_intent hgc (h c hcS)
    · rw [← c.upperPolar_extent]
      exact fun g hg ↦ h (Set.mem_iUnion₂.mpr ⟨c, hcS, hg⟩)
  rw [K.conceptLattice_sSup_extent_eq_polar S, hInt, K.extentClosureOp_apply]

theorem eq_biSup_gamma (c : K.ConceptLattice) : c = ⨆ g ∈ c.extent, K.gamma g :=
  Concept.eq_biSup_ofObject c

theorem eq_biInf_mu (c : K.ConceptLattice) : c = ⨅ m ∈ c.intent, K.mu m :=
  Concept.eq_biInf_ofAttribute c

theorem isSupDense_range_gamma : IsSupDense (Set.range K.gamma) :=
  Concept.isSupDense_range_ofObject K

theorem isInfDense_range_mu : IsInfDense (Set.range K.mu) :=
  Concept.isInfDense_range_ofAttribute K

end FundamentalTheorem

private lemma isSupDense_image_orderIso {α : Type*} {β : Type*}
    [CompleteLattice α] [CompleteLattice β] (e : α ≃o β) {J : Set α} (hJ : IsSupDense J) :
    IsSupDense (e '' J) := by
  intro y
  obtain ⟨S, hSJ, hSup⟩ := hJ (e.symm y)
  refine ⟨e '' S, Set.image_mono hSJ, ?_⟩
  rw [sSup_image, ← e.map_sSup, ← hSup, e.apply_symm_apply]

private lemma isInfDense_image_orderIso {α : Type*} {β : Type*}
    [CompleteLattice α] [CompleteLattice β] (e : α ≃o β) {M : Set α} (hM : IsInfDense M) :
    IsInfDense (e '' M) := by
  intro y
  obtain ⟨S, hSM, hInf⟩ := hM (e.symm y)
  refine ⟨e '' S, Set.image_mono hSM, ?_⟩
  rw [sInf_image, ← e.map_sInf, ← hInf, e.apply_symm_apply]

/-- **Ganter–Wille Basic Theorem on Concept Lattices (Part II)**: `L ≃o K.ConceptLattice` exists
if and only if there are join-dense `γ : G → L` and meet-dense `μ : M → L` with
`K g m ↔ γ g ≤ μ m`. -/
theorem nonempty_orderIso_conceptLattice_iff {G : Type u} {M : Type v}
    (K : FormalContext G M) (L : Type w) [CompleteLattice L] :
    Nonempty (L ≃o K.ConceptLattice) ↔
      ∃ (γ : G → L) (μ : M → L),
        IsSupDense (Set.range γ) ∧ IsInfDense (Set.range μ) ∧
        ∀ g m, K g m ↔ γ g ≤ μ m := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨γ, μ, hγ, hμ, hrel⟩ ↦
    ⟨(Concept.orderIsoOfDenseMaps γ μ hγ hμ).trans
      (Concept.orderIsoCongr (Equiv.refl G) (Equiv.refl M) fun g m ↦ (hrel g m).symm)⟩⟩
  refine ⟨fun g ↦ e.symm (K.gamma g), fun m ↦ e.symm (K.mu m), ?_, ?_, fun g m ↦ ?_⟩
  · have hEq : Set.range (fun g ↦ e.symm (K.gamma g)) = e.symm '' Set.range K.gamma := by
      ext x; simp
    rw [hEq]
    exact isSupDense_image_orderIso e.symm K.isSupDense_range_gamma
  · have hEq : Set.range (fun m ↦ e.symm (K.mu m)) = e.symm '' Set.range K.mu := by
      ext x; simp
    rw [hEq]
    exact isInfDense_image_orderIso e.symm K.isInfDense_range_mu
  · rw [e.symm.le_iff_le, K.gamma_le_mu_iff]

end FormalContext

/-- **Ganter–Wille Basic Theorem on Concept Lattices (Parts I and II)**. -/
theorem ganterWille_fundamentalConceptLattice_thm
    {G : Type u} {M : Type v} (K : FormalContext G M)
    (L : Type w) [CompleteLattice L] :
    (∀ S : Set K.ConceptLattice,
      (sInf S).extent = ⋂ c ∈ S, c.extent ∧
      (sInf S).intent = K.intentClosureOp (⋃ c ∈ S, c.intent) ∧
      (sSup S).extent = K.extentClosureOp (⋃ c ∈ S, c.extent) ∧
      (sSup S).intent = ⋂ c ∈ S, c.intent) ∧
    (IsSupDense (Set.range K.gamma) ∧ IsInfDense (Set.range K.mu) ∧
      ∀ g m, K.gamma g ≤ K.mu m ↔ K g m) ∧
    (Nonempty (L ≃o K.ConceptLattice) ↔
      ∃ (γ : G → L) (μ : M → L),
        IsSupDense (Set.range γ) ∧ IsInfDense (Set.range μ) ∧
        ∀ g m, K g m ↔ γ g ≤ μ m) :=
  ⟨fun S ↦ ⟨K.conceptLattice_sInf_extent S, K.conceptLattice_sInf_intent S,
      K.conceptLattice_sSup_extent S, K.conceptLattice_sSup_intent S⟩,
    ⟨K.isSupDense_range_gamma, K.isInfDense_range_mu, fun _ _ ↦ K.gamma_le_mu_iff⟩,
    K.nonempty_orderIso_conceptLattice_iff L⟩

/-! ### 3. Armstrong's Implication Calculus: Soundness, Derived Rules, and Completeness -/

section ArmstrongCalculus

/-- **Armstrong's implication calculus** over an attribute type `α`: derivability of
`r : PaperLib.Set.Implication α` from `Γ` via `ax`, `refl`, `aug`, and `trans`. -/
inductive ArmstrongDerives {α : Type u} (Γ : Set (PaperLib.Set.Implication α)) :
    PaperLib.Set.Implication α → Prop
  | ax {r : PaperLib.Set.Implication α} (hr : r ∈ Γ) : ArmstrongDerives Γ r
  | refl {A B : Set α} (hBA : B ⊆ A) : ArmstrongDerives Γ ⟨A, B⟩
  | aug {A B : Set α} (C : Set α) (h : ArmstrongDerives Γ ⟨A, B⟩) :
      ArmstrongDerives Γ ⟨A ∪ C, B ∪ C⟩
  | trans {A B D : Set α} (h₁ : ArmstrongDerives Γ ⟨A, B⟩)
      (h₂ : ArmstrongDerives Γ ⟨B, D⟩) : ArmstrongDerives Γ ⟨A, D⟩

namespace ArmstrongDerives

variable {α : Type u} {Γ : Set (PaperLib.Set.Implication α)}

/-- Identity reflexivity rule: `A → A` is always Armstrong-derivable. -/
theorem refl_self (A : Set α) : ArmstrongDerives Γ ⟨A, A⟩ :=
  .refl Set.Subset.rfl

/-- Decomposition rule: if `A → B` is derivable and `C ⊆ B`, then `A → C` is derivable. -/
theorem decomp {A B C : Set α} (h : ArmstrongDerives Γ ⟨A, B⟩) (hCB : C ⊆ B) :
    ArmstrongDerives Γ ⟨A, C⟩ :=
  .trans h (.refl hCB)

/-- Premise weakening rule: if `A ⊆ A'` and `A → B` is derivable, then `A' → B` is derivable. -/
theorem weaken_premise {A A' B : Set α} (hAA' : A ⊆ A') (h : ArmstrongDerives Γ ⟨A, B⟩) :
    ArmstrongDerives Γ ⟨A', B⟩ :=
  .trans (.refl hAA') h

/-- Union (additivity) rule: if `A → B` and `A → C` are derivable, then `A → B ∪ C`. -/
theorem union {A B C : Set α} (h₁ : ArmstrongDerives Γ ⟨A, B⟩)
    (h₂ : ArmstrongDerives Γ ⟨A, C⟩) : ArmstrongDerives Γ ⟨A, B ∪ C⟩ := by
  have hAB : ArmstrongDerives Γ ⟨A, A ∪ B⟩ := by
    have h : ArmstrongDerives Γ ⟨A ∪ A, B ∪ A⟩ := ArmstrongDerives.aug A h₁
    rwa [Set.union_self, Set.union_comm B A] at h
  have hBC : ArmstrongDerives Γ ⟨A ∪ B, B ∪ C⟩ := by
    have h : ArmstrongDerives Γ ⟨A ∪ B, C ∪ B⟩ := ArmstrongDerives.aug B h₂
    rwa [Set.union_comm C B] at h
  exact .trans hAB hBC

/-- Pseudotransitivity rule: if `A → B` and `B ∪ C → D`, then `A ∪ C → D`. -/
theorem pseudotrans {A B C D : Set α} (h₁ : ArmstrongDerives Γ ⟨A, B⟩)
    (h₂ : ArmstrongDerives Γ ⟨B ∪ C, D⟩) : ArmstrongDerives Γ ⟨A ∪ C, D⟩ :=
  .trans (.aug C h₁) h₂

/-- Monotonicity of Armstrong derivability in `Γ`. -/
theorem mono {Γ₁ Γ₂ : Set (PaperLib.Set.Implication α)} (hsub : Γ₁ ⊆ Γ₂)
    {r : PaperLib.Set.Implication α} (h : ArmstrongDerives Γ₁ r) : ArmstrongDerives Γ₂ r := by
  induction h with
  | ax hr => exact .ax (hsub hr)
  | refl hBA => exact .refl hBA
  | aug C _ ih => exact .aug C ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Finite union rule: if `S` is finite and `A → s.conclusion` for all `s ∈ S`, then
`A → A ∪ ⋃ s ∈ S, s.conclusion`. -/
theorem biUnion_of_finite {A : Set α} {S : Set (PaperLib.Set.Implication α)} (hS : S.Finite)
    (hder : ∀ s ∈ S, ArmstrongDerives Γ ⟨A, s.conclusion⟩) :
    ArmstrongDerives Γ ⟨A, A ∪ ⋃ s ∈ S, s.conclusion⟩ := by
  refine Set.Finite.induction_on_subset
    (motive := fun T _ ↦ ArmstrongDerives Γ ⟨A, A ∪ ⋃ s ∈ T, s.conclusion⟩)
    S hS ?_ ?_
  · simp only [Set.biUnion_empty, Set.union_empty]
    exact refl_self A
  · intro s T hsS _ _ ih
    rw [Set.biUnion_insert, ← Set.union_assoc, Set.union_right_comm A s.conclusion]
    exact union ih (hder s hsS)

end ArmstrongDerives

/-- **Soundness of Armstrong's calculus**: every derivable implication is valid in
`PaperLib.Set.baseClosedSets Γ`. -/
theorem armstrongDerives_sound {α : Type u} {Γ : Set (PaperLib.Set.Implication α)}
    {r : PaperLib.Set.Implication α} (h : ArmstrongDerives Γ r) :
    r.ValidIn (PaperLib.Set.baseClosedSets Γ) := by
  induction h with
  | ax hr => exact fun _ hK ↦ hK hr
  | refl hBA => exact fun _ _ hAK ↦ hBA.trans hAK
  | aug C _ ih =>
    exact fun _ hK hACK ↦ Set.union_subset (ih hK (Set.subset_union_left.trans hACK))
      (Set.subset_union_right.trans hACK)
  | trans _ _ ih₁ ih₂ => exact fun _ hK hAK ↦ ih₂ hK (ih₁ hK hAK)

private lemma armstrongDerives_forwardChainStep {α : Type u} [Finite α]
    (Γ : Set (PaperLib.Set.Implication α)) (Y : Set α) :
    ArmstrongDerives Γ ⟨Y, PaperLib.Set.forwardChainStep Γ Y⟩ := by
  let S : Set (PaperLib.Set.Implication α) := {s ∈ Γ | s.premise ⊆ Y}
  have hS : S.Finite := Set.toFinite S
  have hStep : PaperLib.Set.forwardChainStep Γ Y = Y ∪ ⋃ s ∈ S, s.conclusion := by
    ext x
    simp only [PaperLib.Set.mem_forwardChainStep_iff, Set.mem_union, Set.mem_iUnion, exists_prop,
      Set.mem_sep_iff, S, and_assoc]
  rw [hStep]
  exact ArmstrongDerives.biUnion_of_finite hS fun s ⟨hsΓ, hsPrem⟩ ↦
    ArmstrongDerives.weaken_premise hsPrem (.ax hsΓ)

private lemma armstrongDerives_iterate_forwardChainStep {α : Type u} [Finite α]
    (Γ : Set (PaperLib.Set.Implication α)) (A : Set α) (k : ℕ) :
    ArmstrongDerives Γ ⟨A, (PaperLib.Set.forwardChainStep Γ)^[k] A⟩ := by
  induction k with
  | zero => exact ArmstrongDerives.refl_self A
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact .trans ih (armstrongDerives_forwardChainStep Γ _)

/-- **Completeness of Armstrong's calculus** on finite attribute types. -/
theorem armstrongDerives_complete {α : Type u} [Finite α] {Γ : Set (PaperLib.Set.Implication α)}
    {r : PaperLib.Set.Implication α} (h : r.ValidIn (PaperLib.Set.baseClosedSets Γ)) :
    ArmstrongDerives Γ r := by
  have hSub : r.conclusion ⊆ PaperLib.Set.forwardChain Γ r.premise := by
    rw [PaperLib.Set.forwardChain_eq_convexityHull_baseClosedSets]
    exact PaperLib.Set.Implication.validIn_iff_subset_convexityHull.mp h
  obtain ⟨k, hk⟩ := PaperLib.Set.exists_iterate_forwardChainStep_eq_forwardChain Γ r.premise
  have hChain : ArmstrongDerives Γ ⟨r.premise, PaperLib.Set.forwardChain Γ r.premise⟩ := by
    rw [← hk]
    exact armstrongDerives_iterate_forwardChainStep Γ r.premise k
  exact ArmstrongDerives.decomp hChain hSub

/-- **Soundness and completeness of Armstrong's calculus** on finite attribute types. -/
theorem armstrongDerives_iff_validIn {α : Type u} [Finite α]
    {Γ : Set (PaperLib.Set.Implication α)} {r : PaperLib.Set.Implication α} :
    ArmstrongDerives Γ r ↔ r.ValidIn (PaperLib.Set.baseClosedSets Γ) :=
  ⟨armstrongDerives_sound, armstrongDerives_complete⟩

/-- On finite attribute types,
`ArmstrongDerives Γ r ↔ r.conclusion ⊆ PaperLib.Set.forwardChain Γ r.premise`. -/
theorem armstrongDerives_iff_subset_forwardChain {α : Type u} [Finite α]
    {Γ : Set (PaperLib.Set.Implication α)} {r : PaperLib.Set.Implication α} :
    ArmstrongDerives Γ r ↔ r.conclusion ⊆ PaperLib.Set.forwardChain Γ r.premise := by
  rw [armstrongDerives_iff_validIn, PaperLib.Set.Implication.validIn_iff_subset_convexityHull,
    PaperLib.Set.forwardChain_eq_convexityHull_baseClosedSets]

namespace FormalContext

section ImplicationValidity

variable {G : Type u} {M : Type v} (K : FormalContext G M)

theorem validIn_intentClosureSystem_iff_subset_intentClosureOp (r : PaperLib.Set.Implication M) :
    r.ValidIn K.intentClosureSystem ↔ r.conclusion ⊆ K.intentClosureOp r.premise := by
  rw [PaperLib.Set.Implication.validIn_iff_subset_convexityHull,
    K.convexityHull_intentClosureSystem_eq]

theorem validIn_intentClosureSystem_iff_extentPolar_subset (r : PaperLib.Set.Implication M) :
    r.ValidIn K.intentClosureSystem ↔
      K.extentPolar r.premise ⊆ K.extentPolar r.conclusion := by
  rw [K.validIn_intentClosureSystem_iff_subset_intentClosureOp, K.intentClosureOp_apply,
    K.subset_intentPolar_iff_subset_extentPolar]

theorem validIn_intentClosureSystem_iff_armstrongDerives [Finite M]
    {Γ : Set (PaperLib.Set.Implication M)}
    (hΓ : PaperLib.Set.IsImplicationalBase K.intentClosureSystem Γ)
    (r : PaperLib.Set.Implication M) :
    r.ValidIn K.intentClosureSystem ↔ ArmstrongDerives Γ r := by
  rw [armstrongDerives_iff_validIn, PaperLib.Set.isImplicationalBase_iff.mp hΓ]

theorem isImplicationalBase_iff_armstrong [Finite M] {Γ : Set (PaperLib.Set.Implication M)} :
    PaperLib.Set.IsImplicationalBase K.intentClosureSystem Γ ↔
      ∀ r : PaperLib.Set.Implication M, r.ValidIn K.intentClosureSystem ↔ ArmstrongDerives Γ r := by
  refine ⟨fun hΓ r ↦ K.validIn_intentClosureSystem_iff_armstrongDerives hΓ r, fun hAll ↦ ?_⟩
  rw [PaperLib.Set.isImplicationalBase_iff]
  ext B
  refine ⟨fun hB ↦ ?_, fun hBK r hr ↦ ?_⟩
  · have hVal : (⟨B, K.intentClosureOp B⟩ : PaperLib.Set.Implication M).ValidIn
        K.intentClosureSystem := by
      rw [K.validIn_intentClosureSystem_iff_subset_intentClosureOp]
    have hSub : K.intentClosureOp B ⊆ B :=
      (armstrongDerives_sound ((hAll _).mp hVal)) hB Set.Subset.rfl
    exact (K.mem_intentClosureSystem_iff).mpr (subset_antisymm hSub (K.subset_intentClosureOp B))
  · exact ((hAll r).mpr (.ax hr)) hBK

end ImplicationValidity

end FormalContext

end ArmstrongCalculus

/-! ### 4. Pseudo-Intents and the Duquenne–Guigues Canonical Stem Base -/

section DuquenneGuiguesBase

/-- **Ganter–Wille recursive characterization of pseudo-closed sets** on `[Finite α]`. -/
theorem isPseudoClosed_iff_ganterWille {α : Type u} [Finite α] {C : Set (Set α)}
    (hC : PaperLib.Set.IsClosureSystem C) {P : Set α} :
    PaperLib.Set.IsPseudoClosed C P ↔
      P ∉ C ∧ ∀ ⦃Q : Set α⦄, Q ⊂ P → PaperLib.Set.IsPseudoClosed C Q →
        Set.convexityHull C Q ⊆ P := by
  refine ⟨fun hP ↦ ⟨hP.isQuasiClosed.notMem, fun Q hQP hQ ↦ ?_⟩, fun ⟨hnot, hGW⟩ ↦ ?_⟩
  · have hHullLe : Set.convexityHull C Q ⊆ Set.convexityHull C P :=
      Set.convexityHull_mono hQP.subset
    have hHullNe : Set.convexityHull C Q ≠ Set.convexityHull C P := fun hEq ↦
      hQP.not_subset (hP.2 hQ.isQuasiClosed hEq hQP.subset)
    exact hP.isQuasiClosed.2 hQP.subset (ssubset_iff_subset_ne.mpr ⟨hHullLe, hHullNe⟩)
  · have hQuasi : PaperLib.Set.IsQuasiClosed C P := by
      refine ⟨hnot, fun A hAP hss ↦ ?_⟩
      have hHullEq :
          Set.convexityHull C A = PaperLib.Set.forwardChain (PaperLib.Set.canonicalBase C) A :=
        (PaperLib.Set.isImplicationalBase_canonicalBase hC).convexityHull_eq_forwardChain A
      rw [hHullEq]
      refine Set.iUnion_subset fun k ↦ ?_
      induction k with
      | zero => exact hAP
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro x hx
        rcases PaperLib.Set.mem_forwardChainStep_iff.mp hx with hxY | ⟨r, hr, hprem, hxConc⟩
        · exact ih hxY
        · obtain ⟨Q, hQ, rfl⟩ := PaperLib.Set.mem_canonicalBase_iff.mp hr
          have hQne : Q ≠ P := by
            rintro rfl
            have hPQsub : Q ⊆ Set.convexityHull C A := by
              rw [hHullEq]
              exact hprem.trans (Set.subset_iUnion
                (fun n : ℕ ↦
                  (PaperLib.Set.forwardChainStep (PaperLib.Set.canonicalBase C))^[n] A) k)
            exact hss.not_superset
              ((Set.convexityHull_mono hPQsub).trans_eq (hC.convexityHull_idem A))
          exact (hGW (ssubset_iff_subset_ne.mpr ⟨hprem.trans ih, hQne⟩) hQ) hxConc.1
    refine ⟨hQuasi, fun Q hQ hHull hQP ↦ ?_⟩
    by_contra hNotPQ
    obtain ⟨P', hP', hP'Q, hP'Hull⟩ :=
      PaperLib.Set.exists_isPseudoClosed_subset_of_isQuasiClosed hQ
    have hP'ss : P' ⊂ P := hP'Q.trans_ssubset (ssubset_iff_subset_not_subset.mpr ⟨hQP, hNotPQ⟩)
    have hHullPSub : Set.convexityHull C P ⊆ P :=
      (hHull.symm.trans hP'Hull.symm).subset.trans (hGW hP'ss hP')
    exact hnot (hC.convexityHull_eq_self_iff.mp
      (subset_antisymm hHullPSub (Set.subset_convexityHull C P)))

namespace FormalContext

section PseudoIntentAndBase

variable {G : Type u} {M : Type v} (K : FormalContext G M)

/-- A subset `P : Set M` is a *pseudo-intent* of `K` iff it is pseudo-closed in
`K.intentClosureSystem`. -/
@[expose]
def IsPseudoIntent (P : Set M) : Prop :=
  PaperLib.Set.IsPseudoClosed K.intentClosureSystem P

theorem isPseudoIntent_def (P : Set M) :
    K.IsPseudoIntent P = PaperLib.Set.IsPseudoClosed K.intentClosureSystem P := rfl

theorem isPseudoIntent_iff_isPseudoClosed {P : Set M} :
    K.IsPseudoIntent P ↔ PaperLib.Set.IsPseudoClosed K.intentClosureSystem P := Iff.rfl

theorem isPseudoIntent_iff {P : Set M} :
    K.IsPseudoIntent P ↔
      PaperLib.Set.IsQuasiClosed K.intentClosureSystem P ∧
        ∀ ⦃Q : Set M⦄, PaperLib.Set.IsQuasiClosed K.intentClosureSystem Q →
          K.intentClosureOp Q = K.intentClosureOp P → Q ⊆ P → P ⊆ Q := by
  simp only [IsPseudoIntent, PaperLib.Set.isPseudoClosed_iff,
    K.convexityHull_intentClosureSystem_eq]

theorem IsPseudoIntent.notMem {K : FormalContext G M} {P : Set M} (hP : K.IsPseudoIntent P) :
    P ∉ K.intentClosureSystem :=
  hP.isQuasiClosed.notMem

theorem IsPseudoIntent.intentClosureOp_ne {K : FormalContext G M} {P : Set M}
    (hP : K.IsPseudoIntent P) : K.intentClosureOp P ≠ P := fun hEq ↦
  hP.notMem (K.mem_intentClosureSystem_iff.mpr hEq)

theorem IsPseudoIntent.ssubset_intentClosureOp {K : FormalContext G M} {P : Set M}
    (hP : K.IsPseudoIntent P) : P ⊂ K.intentClosureOp P :=
  ssubset_iff_subset_ne.mpr ⟨K.subset_intentClosureOp P, hP.intentClosureOp_ne.symm⟩

theorem IsPseudoIntent.intentClosureOp_sdiff_nonempty {K : FormalContext G M} {P : Set M}
    (hP : K.IsPseudoIntent P) : (K.intentClosureOp P \ P).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hEmp ↦
    hP.intentClosureOp_ne
      (subset_antisymm (Set.sdiff_eq_empty.mp hEmp) (K.subset_intentClosureOp P))

/-- **Ganter–Wille recursive characterization of pseudo-intents** on `[Finite M]`. -/
theorem isPseudoIntent_iff_ganterWille [Finite M] {P : Set M} :
    K.IsPseudoIntent P ↔
      P ∉ K.intentClosureSystem ∧
        ∀ ⦃Q : Set M⦄, Q ⊂ P → K.IsPseudoIntent Q → K.intentClosureOp Q ⊆ P := by
  simpa only [IsPseudoIntent, K.convexityHull_intentClosureSystem_eq] using
    isPseudoClosed_iff_ganterWille K.isClosureSystem_intentClosureSystem

/-- Closure-operator form of Ganter–Wille's recursive pseudo-intent characterization. -/
theorem isPseudoIntent_iff_closureOp_ganterWille [Finite M] {P : Set M} :
    K.IsPseudoIntent P ↔
      K.intentClosureOp P ≠ P ∧
        ∀ ⦃Q : Set M⦄, Q ⊂ P → K.IsPseudoIntent Q → K.intentClosureOp Q ⊆ P := by
  rw [K.isPseudoIntent_iff_ganterWille, K.mem_intentClosureSystem_iff]
  rfl

/-- The **Duquenne–Guigues canonical stem base** of `K`. -/
@[expose]
def duquenneGuiguesBase : Set (PaperLib.Set.Implication M) :=
  PaperLib.Set.canonicalBase K.intentClosureSystem

theorem duquenneGuiguesBase_def :
    K.duquenneGuiguesBase = PaperLib.Set.canonicalBase K.intentClosureSystem := rfl

@[grind =]
theorem mem_duquenneGuiguesBase_iff {r : PaperLib.Set.Implication M} :
    r ∈ K.duquenneGuiguesBase ↔
      ∃ P : Set M, K.IsPseudoIntent P ∧ r = ⟨P, K.intentClosureOp P \ P⟩ := by
  simp only [duquenneGuiguesBase, PaperLib.Set.mem_canonicalBase_iff, IsPseudoIntent,
    K.convexityHull_intentClosureSystem_eq]

theorem validSubbase_duquenneGuiguesBase :
    PaperLib.Set.ValidSubbase K.intentClosureSystem K.duquenneGuiguesBase :=
  PaperLib.Set.validSubbase_canonicalBase K.intentClosureSystem

theorem isImplicationalBase_duquenneGuiguesBase [Finite M] :
    PaperLib.Set.IsImplicationalBase K.intentClosureSystem K.duquenneGuiguesBase :=
  PaperLib.Set.isImplicationalBase_canonicalBase K.isClosureSystem_intentClosureSystem

theorem ncard_duquenneGuiguesBase :
    K.duquenneGuiguesBase.ncard = {P : Set M | K.IsPseudoIntent P}.ncard :=
  PaperLib.Set.ncard_canonicalBase

theorem duquenneGuiguesBase_ncard_le_pow_card [Fintype M] :
    K.duquenneGuiguesBase.ncard ≤ 2 ^ Fintype.card M := by
  rw [K.ncard_duquenneGuiguesBase]
  have hLe : {P : Set M | K.IsPseudoIntent P}.ncard ≤ (Set.univ : Set (Set M)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set] using hLe

theorem isMinimumBase_duquenneGuiguesBase [Finite M] :
    PaperLib.Set.IsMinimumBase K.intentClosureSystem K.duquenneGuiguesBase :=
  PaperLib.Set.isMinimumBase_canonicalBase K.isClosureSystem_intentClosureSystem

/-- Left-optimum premise minimality specialized to formal contexts. -/
theorem isLeftOptimumBase_exists_min_premise_of_isPseudoIntent [Finite M]
    {Γ : Set (PaperLib.Set.Implication M)}
    (hL : PaperLib.Set.IsLeftOptimumBase K.intentClosureSystem Γ)
    {P : Set M} (hP : K.IsPseudoIntent P) :
    ∃ r ∈ Γ, r.premise ⊆ P ∧ K.intentClosureOp r.premise = K.intentClosureOp P ∧
      ∀ ⦃Y : Set M⦄, Y ⊆ P → K.intentClosureOp Y = K.intentClosureOp P →
        r.premise.ncard ≤ Y.ncard := by
  simpa only [K.convexityHull_intentClosureSystem_eq] using
    hL.exists_min_premise_of_isPseudoClosed K.isClosureSystem_intentClosureSystem hP

end PseudoIntentAndBase

end FormalContext

/-- **Guigues–Duquenne Stem-Base Theorem**: on `[Finite M]`, `K.duquenneGuiguesBase` is a
minimum-cardinality implicational base of `K.intentClosureSystem`, has cardinality equal to the
number of pseudo-intents, is Armstrong-complete, and is premise-contained in every base. -/
theorem duquenneGuigues_pseudoIntent_minImplBase
    {G : Type u} {M : Type v} [Finite M] (K : FormalContext G M) :
    PaperLib.Set.IsImplicationalBase K.intentClosureSystem K.duquenneGuiguesBase ∧
    K.duquenneGuiguesBase.ncard = {P : Set M | K.IsPseudoIntent P}.ncard ∧
    PaperLib.Set.IsMinimumBase K.intentClosureSystem K.duquenneGuiguesBase ∧
    (∀ r : PaperLib.Set.Implication M,
      r.ValidIn K.intentClosureSystem ↔ ArmstrongDerives K.duquenneGuiguesBase r) ∧
    (∀ ⦃Γ : Set (PaperLib.Set.Implication M)⦄,
      PaperLib.Set.IsImplicationalBase K.intentClosureSystem Γ →
      ∀ ⦃P : Set M⦄, K.IsPseudoIntent P →
        ∃ r ∈ Γ, r.premise ⊆ P ∧ K.intentClosureOp r.premise = K.intentClosureOp P) := by
  refine ⟨K.isImplicationalBase_duquenneGuiguesBase, K.ncard_duquenneGuiguesBase,
    K.isMinimumBase_duquenneGuiguesBase,
    K.validIn_intentClosureSystem_iff_armstrongDerives K.isImplicationalBase_duquenneGuiguesBase,
    fun Γ hΓ P hP ↦ ?_⟩
  simpa only [K.convexityHull_intentClosureSystem_eq] using
    hΓ.exists_premise_subset_of_isPseudoClosed K.isClosureSystem_intentClosureSystem hP

end DuquenneGuiguesBase

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses (`Fin 3 × Fin 3`) -/

section Witnesses

/-- Concrete `Fin 3 × Fin 3` formal context whose concept lattice is the 5-element non-modular
pentagon `N₅`: object `0` has `{0}`, object `1` has `{1}`, and object `2` has `{0, 2}`. -/
@[expose]
def witnessContext : FormalContext (Fin 3) (Fin 3) :=
  fun g m ↦
    ((g == 0 && m == 0) || (g == 1 && m == 1) || (g == 2 && (m == 0 || m == 2))) = true

private lemma witnessContext_rel_iff (g m : Fin 3) :
    witnessContext g m ↔
      ((g == 0 && m == 0) || (g == 1 && m == 1) || (g == 2 && (m == 0 || m == 2))) = true :=
  Iff.rfl

private lemma witnessContext_rel_00 : witnessContext 0 0 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_rel_11 : witnessContext 1 1 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_rel_20 : witnessContext 2 0 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_rel_22 : witnessContext 2 2 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_not_rel_01 : ¬ witnessContext 0 1 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_not_rel_02 : ¬ witnessContext 0 2 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_not_rel_10 : ¬ witnessContext 1 0 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_not_rel_12 : ¬ witnessContext 1 2 := by
  rw [witnessContext_rel_iff]; decide

private lemma witnessContext_not_rel_21 : ¬ witnessContext 2 1 := by
  rw [witnessContext_rel_iff]; decide

private lemma mem_witnessContext_intentClosureSystem_iff {B : Set (Fin 3)} :
    B ∈ witnessContext.intentClosureSystem ↔
      B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 2} ∨ B = Set.univ := by
  rw [witnessContext.mem_intentClosureSystem_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h0 : (0 : Fin 3) ∈ B <;> by_cases h1 : (1 : Fin 3) ∈ B <;>
      by_cases h2 : (2 : Fin 3) ∈ B
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun m ↦ by
        fin_cases m <;> assumption))))
    · exfalso; apply h2; rw [← h]; intro g hg
      have hg0 := hg h0; have hg1 := hg h1
      fin_cases g
      · exact False.elim (witnessContext_not_rel_01 hg1)
      · exact False.elim (witnessContext_not_rel_10 hg0)
      · exact False.elim (witnessContext_not_rel_21 hg1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun m ↦ by
        fin_cases m <;> simp [h0, h1, h2]))))
    · exact Or.inr (Or.inl (Set.ext fun m ↦ by fin_cases m <;> simp [h0, h1, h2]))
    · exfalso; apply h0; rw [← h]; intro g hg
      have hg1 := hg h1; have hg2 := hg h2
      fin_cases g
      · exact False.elim (witnessContext_not_rel_01 hg1)
      · exact False.elim (witnessContext_not_rel_12 hg2)
      · exact False.elim (witnessContext_not_rel_21 hg1)
    · exact Or.inr (Or.inr (Or.inl (Set.ext fun m ↦ by fin_cases m <;> simp [h0, h1, h2])))
    · exfalso; apply h0; rw [← h]; intro g hg
      have hg2 := hg h2
      fin_cases g
      · exact False.elim (witnessContext_not_rel_02 hg2)
      · exact False.elim (witnessContext_not_rel_12 hg2)
      · exact witnessContext_rel_20
    · exact Or.inl (Set.ext fun m ↦ by fin_cases m <;> simp [h0, h1, h2])
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · ext m; fin_cases m
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_10 (h fun _ hm ↦ False.elim hm)),
          False.elim⟩
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_01 (h fun _ hm ↦ False.elim hm)),
          False.elim⟩
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_02 (h fun _ hm ↦ False.elim hm)),
          False.elim⟩
    · ext m; fin_cases m
      · exact ⟨fun _ ↦ rfl, fun _ g hg ↦ hg rfl⟩
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_01 (h fun _ hm ↦
          (Set.mem_singleton_iff.mp hm).symm ▸ witnessContext_rel_00)), by simp⟩
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_02 (h fun _ hm ↦
          (Set.mem_singleton_iff.mp hm).symm ▸ witnessContext_rel_00)), by simp⟩
    · ext m; fin_cases m
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_10 (h fun _ hm ↦
          (Set.mem_singleton_iff.mp hm).symm ▸ witnessContext_rel_11)), by simp⟩
      · exact ⟨fun _ ↦ rfl, fun _ g hg ↦ hg rfl⟩
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_12 (h fun _ hm ↦
          (Set.mem_singleton_iff.mp hm).symm ▸ witnessContext_rel_11)), by simp⟩
    · ext m; fin_cases m
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ hg (Or.inl rfl)⟩
      · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_21 (h fun _ hm ↦ by
          rcases hm with rfl | rfl
          · exact witnessContext_rel_20
          · exact witnessContext_rel_22)), by simp⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ g hg ↦ hg (Or.inr rfl)⟩
    · exact witnessContext.intentClosureOp_univ

private lemma witnessContext_intentClosureOp_two :
    witnessContext.intentClosureOp {2} = {0, 2} := by
  ext m; fin_cases m
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ g hg ↦ ?_⟩
    have hg2 : witnessContext g 2 := hg rfl
    fin_cases g
    · exact False.elim (witnessContext_not_rel_02 hg2)
    · exact False.elim (witnessContext_not_rel_12 hg2)
    · exact witnessContext_rel_20
  · exact ⟨fun h ↦ False.elim (witnessContext_not_rel_21 (h fun _ hm ↦
      (Set.mem_singleton_iff.mp hm).symm ▸ witnessContext_rel_22)), by simp⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ g hg ↦ hg rfl⟩

private lemma witnessContext_intentClosureOp_zero_one :
    witnessContext.intentClosureOp {0, 1} = Set.univ := by
  refine Set.eq_univ_of_forall fun m g hg ↦ ?_
  have hg0 := hg (Or.inl rfl); have hg1 := hg (Or.inr rfl)
  fin_cases g
  · exact False.elim (witnessContext_not_rel_01 hg1)
  · exact False.elim (witnessContext_not_rel_10 hg0)
  · exact False.elim (witnessContext_not_rel_21 hg1)

private lemma witnessContext_intentClosureOp_one_two :
    witnessContext.intentClosureOp {1, 2} = Set.univ := by
  refine Set.eq_univ_of_forall fun m g hg ↦ ?_
  have hg1 := hg (Or.inl rfl); have hg2 := hg (Or.inr rfl)
  fin_cases g
  · exact False.elim (witnessContext_not_rel_01 hg1)
  · exact False.elim (witnessContext_not_rel_12 hg2)
  · exact False.elim (witnessContext_not_rel_21 hg1)

private lemma witnessContext_isPseudoIntent_two :
    witnessContext.IsPseudoIntent {2} := by
  rw [witnessContext.isPseudoIntent_iff_ganterWille]
  refine ⟨fun hmem ↦ ?_, fun Q hQss _ ↦ ?_⟩
  · rw [mem_witnessContext_intentClosureSystem_iff] at hmem
    rcases hmem with h | h | h | h | h
    · have : (2 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ rfl; simp at this
    · have : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ rfl; simp at this
    · have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ rfl; simp at this
    · have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h.symm ▸ Or.inl rfl; simp at this
    · have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 0; simp at this
  · have hQemp : Q = ∅ := Set.eq_empty_of_forall_notMem fun m hm ↦
      hQss.not_subset fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ (hQss.subset hm : m = 2) ▸ hm
    subst hQemp
    rw [witnessContext.intentClosureOp_apply, (witnessContext.mem_intentClosureSystem_iff).mp
      (mem_witnessContext_intentClosureSystem_iff.mpr (Or.inl rfl))]
    exact Set.empty_subset _

private lemma witnessContext_isPseudoIntent_zero_one :
    witnessContext.IsPseudoIntent {0, 1} := by
  rw [witnessContext.isPseudoIntent_iff_ganterWille]
  refine ⟨fun hmem ↦ ?_, fun Q hQss hQ ↦ ?_⟩
  · rw [mem_witnessContext_intentClosureSystem_iff] at hmem
    rcases hmem with h | h | h | h | h
    · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Or.inr rfl; simp at this
    · have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    · have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ Or.inr rfl; simp at this
    · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 2; simp at this
  · exfalso; apply hQ.notMem; rw [mem_witnessContext_intentClosureSystem_iff]
    by_cases h0 : (0 : Fin 3) ∈ Q
    · have h1 : (1 : Fin 3) ∉ Q := fun h1 ↦ hQss.not_subset (by rintro x (rfl | rfl) <;> assumption)
      exact Or.inr (Or.inl (Set.ext fun m ↦ ⟨fun hm ↦
        (hQss.subset hm).elim id fun hm1 ↦ absurd (hm1 ▸ hm) h1,
        fun hm ↦ (Set.mem_singleton_iff.mp hm) ▸ h0⟩))
    · by_cases h1 : (1 : Fin 3) ∈ Q
      · exact Or.inr (Or.inr (Or.inl (Set.ext fun m ↦ ⟨fun hm ↦
          (hQss.subset hm).elim (fun hm0 ↦ absurd (hm0 ▸ hm) h0) id,
          fun hm ↦ (Set.mem_singleton_iff.mp hm) ▸ h1⟩)))
      · exact Or.inl (Set.eq_empty_of_forall_notMem fun m hm ↦
          (hQss.subset hm).elim (fun hm0 ↦ h0 (hm0 ▸ hm)) (fun hm1 ↦ h1 (hm1 ▸ hm)))

private lemma witnessContext_isPseudoIntent_iff {P : Set (Fin 3)} :
    witnessContext.IsPseudoIntent P ↔ P = {2} ∨ P = {0, 1} := by
  refine ⟨fun hP ↦ ?_, by rintro (rfl | rfl); exacts
    [witnessContext_isPseudoIntent_two, witnessContext_isPseudoIntent_zero_one]⟩
  have hnot := hP.notMem; rw [mem_witnessContext_intentClosureSystem_iff] at hnot
  by_cases hp0 : (0 : Fin 3) ∈ P <;> by_cases hp1 : (1 : Fin 3) ∈ P <;>
    by_cases hp2 : (2 : Fin 3) ∈ P
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun m ↦ by
      fin_cases m <;> assumption))))) hnot
  · exact Or.inr (Set.ext fun m ↦ by fin_cases m <;> simp [hp0, hp1, hp2])
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun m ↦ by
      fin_cases m <;> simp [hp0, hp1, hp2]))))) hnot
  · exact absurd (Or.inr (Or.inl (Set.ext fun m ↦ by fin_cases m <;> simp [hp0, hp1, hp2]))) hnot
  · exfalso
    have hPeq : P = {1, 2} := Set.ext fun m ↦ by fin_cases m <;> simp [hp0, hp1, hp2]
    have hSub : ({2} : Set (Fin 3)) ⊂ P := by
      rw [hPeq]
      refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ Or.inr (Set.mem_singleton_iff.mp hx), fun h ↦ ?_⟩
      have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    have hIncl := ((witnessContext.isPseudoIntent_iff_ganterWille).mp hP).2 hSub
      witnessContext_isPseudoIntent_two
    rw [witnessContext_intentClosureOp_two, hPeq] at hIncl
    have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hIncl (Or.inl rfl); simp at this
  · exact absurd (Or.inr (Or.inr (Or.inl (Set.ext fun m ↦ by
      fin_cases m <;> simp [hp0, hp1, hp2])))) hnot
  · exact Or.inl (Set.ext fun m ↦ by fin_cases m <;> simp [hp0, hp1, hp2])
  · exact absurd (Or.inl (Set.ext fun m ↦ by fin_cases m <;> simp [hp0, hp1, hp2])) hnot

/-- Non-trivial lattice structure witness for `witnessContext`: its concept lattice contains a
4-element chain `⊥ < γ 2 < γ 0 < ⊤` together with `γ 1` incomparable to `γ 0`. -/
theorem witnessContext_nontrivial_concepts :
    (⊥ : witnessContext.ConceptLattice) < witnessContext.gamma 2 ∧
    witnessContext.gamma 2 < witnessContext.gamma 0 ∧
    witnessContext.gamma 0 < (⊤ : witnessContext.ConceptLattice) ∧
    ¬ (witnessContext.gamma 1 ≤ witnessContext.gamma 0) ∧
    ¬ (witnessContext.gamma 0 ≤ witnessContext.gamma 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h2 : (2 : Fin 3) ∈ (⊥ : witnessContext.ConceptLattice).extent := by
      rw [hEq, FormalContext.gamma_extent]; exact witnessContext.subset_extentClosureOp {2} rfl
    exact witnessContext_not_rel_21 ((witnessContext.mem_extentPolar_iff.mp h2) (Set.mem_univ 1))
  · refine lt_of_le_of_ne ?_ fun hEq ↦ ?_
    · rw [FormalContext.gamma_le_iff, FormalContext.gamma_extent]
      intro m hm
      have h0m : witnessContext 0 m := witnessContext.mem_intentPolar_singleton.mp hm
      fin_cases m
      · exact witnessContext_rel_20
      · exact False.elim (witnessContext_not_rel_01 h0m)
      · exact False.elim (witnessContext_not_rel_02 h0m)
    · have h0in : (0 : Fin 3) ∈ (witnessContext.gamma 2).extent := by
        have h' : (witnessContext.gamma 2).extent = (witnessContext.gamma 0).extent :=
          congrArg Concept.extent hEq
        rw [h', FormalContext.gamma_extent]; exact witnessContext.subset_extentClosureOp {0} rfl
      exact witnessContext_not_rel_02 (witnessContext.rel_extent_intent h0in
        (by rw [FormalContext.gamma_intent, witnessContext.mem_intentPolar_singleton]
            exact witnessContext_rel_22))
  · refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have h1in : (1 : Fin 3) ∈ (witnessContext.gamma 0).extent := by
      have h' : (witnessContext.gamma 0).extent = (⊤ : witnessContext.ConceptLattice).extent :=
        congrArg Concept.extent hEq
      rw [h']; exact Set.mem_univ 1
    exact witnessContext_not_rel_10 (witnessContext.rel_extent_intent h1in
      (by rw [FormalContext.gamma_intent, witnessContext.mem_intentPolar_singleton]
          exact witnessContext_rel_00))
  · intro hle; rw [FormalContext.gamma_le_iff] at hle
    exact witnessContext_not_rel_10 (witnessContext.rel_extent_intent hle
      (by rw [FormalContext.gamma_intent, witnessContext.mem_intentPolar_singleton]
          exact witnessContext_rel_00))
  · intro hle; rw [FormalContext.gamma_le_iff] at hle
    exact witnessContext_not_rel_01 (witnessContext.rel_extent_intent hle
      (by rw [FormalContext.gamma_intent, witnessContext.mem_intentPolar_singleton]
          exact witnessContext_rel_11))

/-- Explicit pseudo-intent separation witness on `witnessContext`. -/
theorem witnessContext_pseudoIntent_separation :
    witnessContext.IsPseudoIntent {2} ∧
    witnessContext.IsPseudoIntent {0, 1} ∧
    ({0} ∈ witnessContext.intentClosureSystem ∧ ¬ witnessContext.IsPseudoIntent {0}) ∧
    ({1, 2} ∉ witnessContext.intentClosureSystem ∧ ¬ witnessContext.IsPseudoIntent {1, 2}) := by
  refine ⟨witnessContext_isPseudoIntent_two, witnessContext_isPseudoIntent_zero_one, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · exact mem_witnessContext_intentClosureSystem_iff.mpr (Or.inr (Or.inl rfl))
  · intro hP; rw [witnessContext_isPseudoIntent_iff] at hP; rcases hP with h | h
    · have : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ rfl; simp at this
    · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Or.inr rfl; simp at this
  · intro hmem; rw [mem_witnessContext_intentClosureSystem_iff] at hmem
    rcases hmem with h | h | h | h | h
    · have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    · have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h ▸ Or.inr rfl; simp at this
    · have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    · have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 0; simp at this
  · intro hP; rw [witnessContext_isPseudoIntent_iff] at hP; rcases hP with h | h
    · have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ Or.inl rfl; simp at this
    · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Or.inr rfl; simp at this

private lemma witnessContext_duquenneGuiguesBase_eq :
    witnessContext.duquenneGuiguesBase = {⟨{2}, {0}⟩, ⟨{0, 1}, {2}⟩} := by
  ext r; rw [witnessContext.mem_duquenneGuiguesBase_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP, rfl⟩; rw [witnessContext_isPseudoIntent_iff] at hP
    rcases hP with rfl | rfl
    · refine Or.inl (PaperLib.Set.Implication.ext rfl ?_)
      rw [witnessContext_intentClosureOp_two]; ext m; fin_cases m <;> simp
    · refine Or.inr (PaperLib.Set.Implication.ext rfl ?_)
      rw [witnessContext_intentClosureOp_zero_one]; ext m; fin_cases m <;> simp
  · rintro (rfl | rfl)
    · refine ⟨{2}, witnessContext_isPseudoIntent_two, PaperLib.Set.Implication.ext rfl ?_⟩
      rw [witnessContext_intentClosureOp_two]; ext m; fin_cases m <;> simp
    · refine ⟨{0, 1}, witnessContext_isPseudoIntent_zero_one, PaperLib.Set.Implication.ext rfl ?_⟩
      rw [witnessContext_intentClosureOp_zero_one]; ext m; fin_cases m <;> simp

/-- Explicit multi-step Armstrong derivation on `witnessContext`. -/
theorem witnessContext_armstrong_derivation :
    ArmstrongDerives witnessContext.duquenneGuiguesBase ⟨{1, 2}, Set.univ⟩ ∧
    (⟨{1, 2}, Set.univ⟩ : PaperLib.Set.Implication (Fin 3)) ∉
      witnessContext.duquenneGuiguesBase := by
  have h1 :
      (⟨{2}, {0}⟩ : PaperLib.Set.Implication (Fin 3)) ∈ witnessContext.duquenneGuiguesBase := by
    rw [witnessContext_duquenneGuiguesBase_eq]; exact Or.inl rfl
  have h2 :
      (⟨{0, 1}, {2}⟩ : PaperLib.Set.Implication (Fin 3)) ∈ witnessContext.duquenneGuiguesBase := by
    rw [witnessContext_duquenneGuiguesBase_eq]; exact Or.inr rfl
  have hStep1 : ArmstrongDerives witnessContext.duquenneGuiguesBase ⟨{1, 2}, {0, 1}⟩ := by
    have hAug := ArmstrongDerives.aug ({1} : Set (Fin 3)) (.ax h1)
    rwa [Set.union_comm ({2} : Set (Fin 3)) {1}] at hAug
  have hStep2 : ArmstrongDerives witnessContext.duquenneGuiguesBase ⟨{0, 1}, Set.univ⟩ := by
    have hAug := ArmstrongDerives.aug ({0, 1} : Set (Fin 3)) (.ax h2)
    have hC : ({2} ∪ {0, 1} : Set (Fin 3)) = Set.univ := by ext m; fin_cases m <;> simp
    rwa [Set.union_self, hC] at hAug
  refine ⟨.trans hStep1 hStep2, fun hmem ↦ ?_⟩
  rw [witnessContext_duquenneGuiguesBase_eq] at hmem
  rcases hmem with h | h
  · have hp : ({1, 2} : Set (Fin 3)) = {2} := congrArg PaperLib.Set.Implication.premise h
    have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hp ▸ Or.inl rfl; simp at this
  · have hp : ({1, 2} : Set (Fin 3)) = {0, 1} := congrArg PaperLib.Set.Implication.premise h
    have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hp ▸ Or.inr rfl; simp at this

/-- Strict minimum cardinality witness on `witnessContext`: Duquenne–Guigues base has
cardinality `2` while a redundant complete base has cardinality `3`. -/
theorem witnessContext_duquenneGuigues_strict_minimum :
    witnessContext.duquenneGuiguesBase.ncard = 2 ∧
    PaperLib.Set.IsMinimumBase
      witnessContext.intentClosureSystem witnessContext.duquenneGuiguesBase ∧
    ∃ ΓRed : Set (PaperLib.Set.Implication (Fin 3)),
      PaperLib.Set.IsImplicationalBase witnessContext.intentClosureSystem ΓRed ∧
      ΓRed.ncard = 3 ∧
      witnessContext.duquenneGuiguesBase.ncard < ΓRed.ncard ∧
      ¬ PaperLib.Set.IsMinimumBase witnessContext.intentClosureSystem ΓRed := by
  have hNe12 : (⟨{2}, {0}⟩ : PaperLib.Set.Implication (Fin 3)) ≠ ⟨{0, 1}, {2}⟩ := fun h ↦ by
    have hp : ({2} : Set (Fin 3)) = {0, 1} := congrArg PaperLib.Set.Implication.premise h
    have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hp ▸ rfl; simp at this
  have hCardDG : witnessContext.duquenneGuiguesBase.ncard = 2 := by
    rw [witnessContext_duquenneGuiguesBase_eq, Set.ncard_pair hNe12]
  let r3 : PaperLib.Set.Implication (Fin 3) := ⟨{1, 2}, Set.univ⟩
  let ΓRed : Set (PaperLib.Set.Implication (Fin 3)) := insert r3 witnessContext.duquenneGuiguesBase
  have hr3Not : r3 ∉ witnessContext.duquenneGuiguesBase :=
    witnessContext_armstrong_derivation.2
  have hCardRed : ΓRed.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hr3Not witnessContext.duquenneGuiguesBase.toFinite, hCardDG]
  have hBaseRed : PaperLib.Set.IsImplicationalBase witnessContext.intentClosureSystem ΓRed := by
    rw [PaperLib.Set.isImplicationalBase_iff]; ext S
    simp only [PaperLib.Set.mem_baseClosedSets_iff, ΓRed, PaperLib.Set.satisfiesBase_insert_iff]
    refine ⟨fun ⟨_, hDG⟩ ↦ ?_, fun hS ↦ ⟨?_, ?_⟩⟩
    · exact (witnessContext.isImplicationalBase_duquenneGuiguesBase.mem_iff_satisfiesBase).mpr hDG
    · exact (witnessContext.validIn_intentClosureSystem_iff_subset_intentClosureOp r3).mpr
        (by rw [witnessContext_intentClosureOp_one_two]) hS
    · exact (witnessContext.isImplicationalBase_duquenneGuiguesBase.mem_iff_satisfiesBase).mp hS
  have hNotMin :
      ¬ PaperLib.Set.IsMinimumBase witnessContext.intentClosureSystem ΓRed := fun hMin ↦ by
    have hLe := hMin.2 witnessContext.isImplicationalBase_duquenneGuiguesBase; omega
  exact ⟨hCardDG, witnessContext.isMinimumBase_duquenneGuiguesBase,
    ⟨ΓRed, hBaseRed, hCardRed, by omega, hNotMin⟩⟩

end Witnesses

end PaperLib.Order.GanterMeasureArguesian
