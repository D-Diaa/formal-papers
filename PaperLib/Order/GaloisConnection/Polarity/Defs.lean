module

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Order.Concept

/-!
# Ordered Polarities and Presented Concept Lattices

This module defines ordered polarities (`PaperLib.Order.Polarity`) between two preorders
$\mathcal{O}$ and $\mathcal{K}$—relations $R : \mathcal{K} \to \mathcal{O} \to \mathrm{Prop}$ that
are antitone on the left and monotone on the right—together with their dual polarities
(`PaperLib.Order.Polarity.dual`), canonical preorder polarities
(`PaperLib.Order.Polarity.ofPreorder`), and the complete lattice presented by a polarity via
Mathlib's `Concept`.

## Main declarations

- `PaperLib.Order.Polarity`: an antitone-monotone binary relation `rel : K → O → Prop` between
  preorders `O` and `K`, with `PaperLib.Order.Polarity.rel_of_le`, `PaperLib.Order.Polarity.dual`,
  `PaperLib.Order.Polarity.dual_rel`, `PaperLib.Order.Polarity.dual_dual`, and
  `PaperLib.Order.Polarity.ofPreorder`.
- `PaperLib.Order.Polarity.conceptOpen`, `PaperLib.Order.Polarity.conceptClosed`: canonical
  monotone maps `O →o Concept K O P.rel` and `K →o Concept K O P.rel`, with join-density
  (`PaperLib.Order.Polarity.isSupDense_range_conceptClosed`), meet-density
  (`PaperLib.Order.Polarity.isInfDense_range_conceptOpen`), and order equivalence
  `PaperLib.Order.Polarity.conceptClosed_le_conceptOpen_iff`.
- `PaperLib.Order.Polarity.orderIsoConcept`: uniqueness of the complete lattice presented by a
  join-dense map `p : K →o L` and meet-dense map `q : O →o L` satisfying
  `p A ≤ q U ↔ P.rel A U`.
- `PaperLib.Order.Polarity.dualConceptOrderIso`: canonical order isomorphism
  `Concept Oᵒᵈ Kᵒᵈ P.dual.rel ≃o (Concept K O P.rel)ᵒᵈ` intertwining `conceptOpen` and
  `conceptClosed`.
-/

public section

universe u v

namespace PaperLib.Order

open OrderDual Set

/-- An ordered polarity from a preorder `O` to a preorder `K` is a binary relation
`rel : K → O → Prop` (stored as a subset `relSet : Set (K × O)`) that is antitone in its first
(`K`) argument and monotone in its second (`O`) argument. -/
@[ext]
structure Polarity (O : Type u) (K : Type v) [Preorder O] [Preorder K] where
  /-- The underlying incidence relation as a subset of `K × O`. -/
  relSet : Set (K × O)
  /-- Antitonicity of `relSet` in its first argument. -/
  rel_anti_left : ∀ ⦃A₁ A₂ : K⦄ ⦃U : O⦄, A₁ ≤ A₂ → (A₂, U) ∈ relSet → (A₁, U) ∈ relSet
  /-- Monotonicity of `relSet` in its second argument. -/
  rel_mono_right : ∀ ⦃A : K⦄ ⦃U₁ U₂ : O⦄, U₁ ≤ U₂ → (A, U₁) ∈ relSet → (A, U₂) ∈ relSet

namespace Polarity

section Basic

variable {O : Type u} {K : Type v} [Preorder O] [Preorder K]

/-- The underlying incidence relation `K → O → Prop` of an ordered polarity. -/
@[expose]
def rel (P : Polarity O K) (A : K) (U : O) : Prop :=
  (A, U) ∈ P.relSet

/-- Membership in `P.relSet` is equivalent to `P.rel`. -/
@[simp, grind =]
theorem mem_relSet_iff (P : Polarity O K) (A : K) (U : O) :
    (A, U) ∈ P.relSet ↔ P.rel A U := Iff.rfl

/-- Combined variance of an ordered polarity: if `A' ≤ A`, `P.rel A U`, and `U ≤ U'`, then
`P.rel A' U'`. -/
theorem rel_of_le (P : Polarity O K) {A' A : K} {U U' : O}
    (hA : A' ≤ A) (hR : P.rel A U) (hU : U ≤ U') : P.rel A' U' :=
  P.rel_mono_right hU (P.rel_anti_left hA hR)

/-- The dual polarity `P.dual` from `Kᵒᵈ` to `Oᵒᵈ`, defined by reversing the arguments of
`P.rel`. -/
@[expose]
def dual (P : Polarity O K) : Polarity Kᵒᵈ Oᵒᵈ where
  relSet := {p : Oᵒᵈ × Kᵒᵈ | (ofDual p.2, ofDual p.1) ∈ P.relSet}
  rel_anti_left _ _ _ hU hR := P.rel_mono_right (ofDual_le_ofDual.mpr hU) hR
  rel_mono_right _ _ _ hA hR := P.rel_anti_left (ofDual_le_ofDual.mpr hA) hR

/-- Definitional unfolding of `PaperLib.Order.Polarity.dual`. -/
theorem dual_def (P : Polarity O K) :
    P.dual.rel = fun U A ↦ P.rel (ofDual A) (ofDual U) := rfl

/-- Evaluation of the relation of a dual polarity. -/
@[simp, grind =]
theorem dual_rel (P : Polarity O K) (U : Oᵒᵈ) (A : Kᵒᵈ) :
    P.dual.rel U A ↔ P.rel (ofDual A) (ofDual U) := Iff.rfl

/-- Double dualization of an ordered polarity recovers the original polarity. -/
@[simp]
theorem dual_dual (P : Polarity O K) : P.dual.dual = P :=
  Polarity.ext (by ext ⟨A, U⟩; rfl)

/-- The canonical ordered polarity induced by the preorder `≤` on `α`. -/
@[expose]
def ofPreorder (α : Type*) [Preorder α] : Polarity α α where
  relSet := {p : α × α | p.1 ≤ p.2}
  rel_anti_left _ _ _ := le_trans
  rel_mono_right _ _ _ hU hR := hR.trans hU

/-- Definitional unfolding of `PaperLib.Order.Polarity.ofPreorder`. -/
theorem ofPreorder_def (α : Type*) [Preorder α] :
    (ofPreorder α).rel = (· ≤ ·) := rfl

/-- The incidence relation of `PaperLib.Order.Polarity.ofPreorder α` is `≤`. -/
@[simp, grind =]
theorem ofPreorder_rel (α : Type*) [Preorder α] (A U : α) :
    (ofPreorder α).rel A U ↔ A ≤ U := Iff.rfl

/-- Dualizing the preorder polarity of `α` yields the preorder polarity of `αᵒᵈ`. -/
@[simp]
theorem dual_ofPreorder (α : Type*) [Preorder α] :
    (ofPreorder α).dual = ofPreorder αᵒᵈ :=
  Polarity.ext (by ext ⟨A, U⟩; rfl)

end Basic

/-! ### Presented concept lattice -/

section ConceptPresentation

variable {O : Type u} {K : Type v} [Preorder O] [Preorder K]

/-- Canonical monotone map from `O` into the presented concept lattice `Concept K O P.rel`,
sending `U : O` to its attribute concept. -/
@[expose]
def conceptOpen (P : Polarity O K) : O →o Concept K O P.rel where
  toFun := Concept.ofAttribute P.rel
  monotone' _ _ hU _ hA := by
    simp only [Concept.extent_ofAttributes, mem_lowerPolar_singleton] at hA ⊢
    exact P.rel_mono_right hU hA

/-- Canonical monotone map from `K` into the presented concept lattice `Concept K O P.rel`,
sending `A : K` to its object concept. -/
@[expose]
def conceptClosed (P : Polarity O K) : K →o Concept K O P.rel where
  toFun := Concept.ofObject P.rel
  monotone' _ _ hA :=
    Concept.intent_subset_intent_iff.mp fun _ hU ↦ by
      simp only [Concept.intent_ofObjects, mem_upperPolar_singleton] at hU ⊢
      exact P.rel_anti_left hA hU

/-- Definitional unfolding of `PaperLib.Order.Polarity.conceptOpen`. -/
theorem conceptOpen_def (P : Polarity O K) :
    (P.conceptOpen : O → Concept K O P.rel) = Concept.ofAttribute P.rel := rfl

/-- Definitional unfolding of `PaperLib.Order.Polarity.conceptClosed`. -/
theorem conceptClosed_def (P : Polarity O K) :
    (P.conceptClosed : K → Concept K O P.rel) = Concept.ofObject P.rel := rfl

/-- Pointwise evaluation of `PaperLib.Order.Polarity.conceptOpen`. -/
@[grind =]
theorem conceptOpen_apply (P : Polarity O K) (U : O) :
    P.conceptOpen U = Concept.ofAttribute P.rel U := rfl

/-- Pointwise evaluation of `PaperLib.Order.Polarity.conceptClosed`. -/
@[grind =]
theorem conceptClosed_apply (P : Polarity O K) (A : K) :
    P.conceptClosed A = Concept.ofObject P.rel A := rfl

/-- Fundamental incidence equivalence in the presented concept lattice:
`P.conceptClosed A ≤ P.conceptOpen U ↔ P.rel A U`. -/
@[simp, grind =]
theorem conceptClosed_le_conceptOpen_iff (P : Polarity O K) (A : K) (U : O) :
    P.conceptClosed A ≤ P.conceptOpen U ↔ P.rel A U := by
  rw [conceptClosed_apply, conceptOpen_apply, Concept.ofObject_le_ofAttribute_iff]

/-- The image of `P.conceptClosed` is join-dense in `Concept K O P.rel`. -/
theorem isSupDense_range_conceptClosed (P : Polarity O K) :
    IsSupDense (Set.range P.conceptClosed) := by
  intro c
  refine ⟨P.conceptClosed '' c.extent, Set.image_subset_range _ _, Concept.ext' ?_⟩
  ext U
  simp only [Concept.intent_sSup, mem_iInter, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rw [← c.upperPolar_extent, mem_upperPolar_iff]
  refine forall₂_congr fun A _ ↦ ?_
  rw [conceptClosed_apply, Concept.intent_ofObjects, mem_upperPolar_singleton]

/-- The image of `P.conceptOpen` is meet-dense in `Concept K O P.rel`. -/
theorem isInfDense_range_conceptOpen (P : Polarity O K) :
    IsInfDense (Set.range P.conceptOpen) := by
  intro c
  refine ⟨P.conceptOpen '' c.intent, Set.image_subset_range _ _, Concept.ext ?_⟩
  ext A
  simp only [Concept.extent_sInf, mem_iInter, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rw [← c.lowerPolar_intent, mem_lowerPolar_iff]
  refine forall₂_congr fun U _ ↦ ?_
  rw [conceptOpen_apply, Concept.extent_ofAttributes, mem_lowerPolar_singleton]

/-- Upper polar of `{A : K | p A ≤ x}` equals `{U : O | x ≤ q U}` when `p` has join-dense
range. -/
theorem upperPolar_of_supDense {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (x : L) :
    upperPolar P.rel {A : K | p A ≤ x} = {U : O | x ≤ q U} := by
  ext U
  simp only [mem_upperPolar_iff, mem_ofPred_eq]
  rw [hp.le_iff (a := x) (b := q U)]
  refine ⟨fun h z ⟨A, hA⟩ hzx ↦ ?_, fun h A hAx ↦ (hpq A U).1 (h (p A) ⟨A, rfl⟩ hAx)⟩
  rw [← hA] at hzx ⊢
  exact (hpq A U).2 (h hzx)

/-- Lower polar of `{U : O | x ≤ q U}` equals `{A : K | p A ≤ x}` when `q` has meet-dense
range. -/
theorem lowerPolar_of_infDense {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hq : IsInfDense (Set.range q))
    (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (x : L) :
    lowerPolar P.rel {U : O | x ≤ q U} = {A : K | p A ≤ x} := by
  ext A
  simp only [mem_lowerPolar_iff, mem_ofPred_eq]
  rw [hq.le_iff (a := p A) (b := x)]
  refine ⟨fun h z ⟨U, hU⟩ hxz ↦ ?_, fun h U hxU ↦ (hpq A U).1 (h (q U) ⟨U, rfl⟩ hxU)⟩
  rw [← hU] at hxz ⊢
  exact (hpq A U).2 (h hxz)

private lemma sSup_image_extent_eq_sInf_image_intent {L : Type*} [CompleteLattice L]
    (P : Polarity O K) (p : K →o L) (q : O →o L) (hq : IsInfDense (Set.range q))
    (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (c : Concept K O P.rel) :
    sSup (p '' c.extent) = sInf (q '' c.intent) := by
  refine le_antisymm (sSup_le ?_) (hq.le_iff.mpr ?_)
  · rintro _ ⟨A, hA, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨U, hU, rfl⟩
    exact (hpq A U).2 (c.rel_extent_intent hA hU)
  · rintro _ ⟨U, rfl⟩ hbound
    have hU : U ∈ c.intent := by
      rw [← c.upperPolar_extent]
      intro A hA
      exact (hpq A U).1 ((le_sSup (mem_image_of_mem p hA)).trans hbound)
    exact sInf_le (mem_image_of_mem q hU)

/-- **Uniqueness of the complete lattice presented by an ordered polarity**: any complete lattice
`L` equipped with join-dense `p : K →o L` and meet-dense `q : O →o L` satisfying
`p A ≤ q U ↔ P.rel A U` is canonically order-isomorphic to `Concept K O P.rel`. -/
@[expose]
noncomputable def orderIsoConcept {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) :
    L ≃o Concept K O P.rel where
  toFun x :=
    { extent := {A : K | p A ≤ x}
      intent := {U : O | x ≤ q U}
      upperPolar_extent := upperPolar_of_supDense P p q hp hpq x
      lowerPolar_intent := lowerPolar_of_infDense P p q hq hpq x }
  invFun c := sSup (p '' c.extent)
  left_inv x := by
    have himg : p '' {A : K | p A ≤ x} = {z ∈ Set.range p | z ≤ x} := by
      ext z
      simp only [mem_image, mem_ofPred_eq, mem_range]
      exact ⟨fun ⟨A, hAx, hAz⟩ ↦ ⟨⟨A, hAz⟩, hAz ▸ hAx⟩,
        fun ⟨⟨A, hAz⟩, hzx⟩ ↦ ⟨A, hAz ▸ hzx, hAz⟩⟩
    change sSup (p '' {A : K | p A ≤ x}) = x
    rw [himg, ← hp.eq_sSup x]
  right_inv c := by
    apply Concept.ext
    ext A
    change p A ≤ sSup (p '' c.extent) ↔ A ∈ c.extent
    refine ⟨fun h ↦ ?_, fun hA ↦ le_sSup (mem_image_of_mem p hA)⟩
    rw [sSup_image_extent_eq_sInf_image_intent P p q hq hpq c] at h
    rw [← c.lowerPolar_intent]
    intro U hU
    exact (hpq A U).1 (h.trans (sInf_le (mem_image_of_mem q hU)))
  map_rel_iff' {x y} := by
    change {A : K | p A ≤ x} ⊆ {A : K | p A ≤ y} ↔ x ≤ y
    rw [hp.le_iff]
    refine ⟨fun h z ⟨A, hAz⟩ hzx ↦ ?_, fun h A hAx ↦ h (p A) ⟨A, rfl⟩ hAx⟩
    rw [← hAz] at hzx ⊢
    exact h hzx

/-- Definitional evaluation formula for `PaperLib.Order.Polarity.orderIsoConcept`. -/
theorem orderIsoConcept_apply {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (x : L) :
    P.orderIsoConcept p q hp hq hpq x =
      ⟨{A : K | p A ≤ x}, {U : O | x ≤ q U},
        upperPolar_of_supDense P p q hp hpq x, lowerPolar_of_infDense P p q hq hpq x⟩ :=
  rfl

/-- The extent of `(P.orderIsoConcept p q hp hq hpq) x` is `{A : K | p A ≤ x}`. -/
@[simp, grind =]
theorem orderIsoConcept_apply_extent {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (x : L) :
    (P.orderIsoConcept p q hp hq hpq x).extent = {A : K | p A ≤ x} := rfl

/-- The intent of `(P.orderIsoConcept p q hp hq hpq) x` is `{U : O | x ≤ q U}`. -/
@[simp, grind =]
theorem orderIsoConcept_apply_intent {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (x : L) :
    (P.orderIsoConcept p q hp hq hpq x).intent = {U : O | x ≤ q U} := rfl

/-- Evaluation formula for `(P.orderIsoConcept p q hp hq hpq).symm`. -/
@[simp, grind =]
theorem orderIsoConcept_symm_apply {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U)
    (c : Concept K O P.rel) :
    (P.orderIsoConcept p q hp hq hpq).symm c = sSup (p '' c.extent) := rfl

/-- Alternative evaluation of `(P.orderIsoConcept p q hp hq hpq).symm` as an infimum of `q`. -/
theorem orderIsoConcept_symm_apply_eq_sInf {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U)
    (c : Concept K O P.rel) :
    (P.orderIsoConcept p q hp hq hpq).symm c = sInf (q '' c.intent) :=
  sSup_image_extent_eq_sInf_image_intent P p q hq hpq c

/-- `orderIsoConcept` intertwines `p : K →o L` with `P.conceptClosed`. -/
@[simp, grind =]
theorem orderIsoConcept_closed {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (A : K) :
    P.orderIsoConcept p q hp hq hpq (p A) = P.conceptClosed A := by
  apply Concept.ext'
  ext U
  simp only [orderIsoConcept_apply_intent, mem_ofPred_eq, hpq]
  rw [conceptClosed_apply, Concept.intent_ofObjects, mem_upperPolar_singleton]

/-- `orderIsoConcept` intertwines `q : O →o L` with `P.conceptOpen`. -/
@[simp, grind =]
theorem orderIsoConcept_open {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (U : O) :
    P.orderIsoConcept p q hp hq hpq (q U) = P.conceptOpen U := by
  apply Concept.ext
  ext A
  simp only [orderIsoConcept_apply_extent, mem_ofPred_eq, hpq]
  rw [conceptOpen_apply, Concept.extent_ofAttributes, mem_lowerPolar_singleton]

/-- Inverse intertwining on `P.conceptClosed`. -/
theorem orderIsoConcept_symm_conceptClosed {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (A : K) :
    (P.orderIsoConcept p q hp hq hpq).symm (P.conceptClosed A) = p A := by
  rw [← orderIsoConcept_closed P p q hp hq hpq A, OrderIso.symm_apply_apply]

/-- Inverse intertwining on `P.conceptOpen`. -/
theorem orderIsoConcept_symm_conceptOpen {L : Type*} [CompleteLattice L] (P : Polarity O K)
    (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U) (U : O) :
    (P.orderIsoConcept p q hp hq hpq).symm (P.conceptOpen U) = q U := by
  rw [← orderIsoConcept_open P p q hp hq hpq U, OrderIso.symm_apply_apply]

/-- Upper polar compatibility for `PaperLib.Order.Polarity.dualConceptOrderIso`. -/
theorem upperPolar_dual_preimage (P : Polarity O K) (c : Concept Oᵒᵈ Kᵒᵈ P.dual.rel) :
    upperPolar P.rel (toDual ⁻¹' c.intent) = toDual ⁻¹' c.extent := by
  ext U
  simp only [mem_upperPolar_iff, mem_preimage]
  have h : toDual U ∈ lowerPolar P.dual.rel c.intent ↔ U ∈ toDual ⁻¹' c.extent := by
    rw [c.lowerPolar_intent]; rfl
  exact h

/-- Lower polar compatibility for `PaperLib.Order.Polarity.dualConceptOrderIso`. -/
theorem lowerPolar_dual_preimage (P : Polarity O K) (c : Concept Oᵒᵈ Kᵒᵈ P.dual.rel) :
    lowerPolar P.rel (toDual ⁻¹' c.extent) = toDual ⁻¹' c.intent := by
  ext A
  simp only [mem_lowerPolar_iff, mem_preimage]
  have h : toDual A ∈ upperPolar P.dual.rel c.extent ↔ A ∈ toDual ⁻¹' c.intent := by
    rw [c.upperPolar_extent]; rfl
  exact h

/-- Upper polar inverse compatibility for `PaperLib.Order.Polarity.dualConceptOrderIso`. -/
theorem upperPolar_ofDual_preimage (P : Polarity O K) (d : Concept K O P.rel) :
    upperPolar P.dual.rel (ofDual ⁻¹' d.intent) = ofDual ⁻¹' d.extent := by
  ext A
  simp only [mem_upperPolar_iff, mem_preimage, dual_rel]
  have h : ofDual A ∈ lowerPolar P.rel d.intent ↔ A ∈ ofDual ⁻¹' d.extent := by
    rw [d.lowerPolar_intent]; rfl
  exact h

/-- Lower polar inverse compatibility for `PaperLib.Order.Polarity.dualConceptOrderIso`. -/
theorem lowerPolar_ofDual_preimage (P : Polarity O K) (d : Concept K O P.rel) :
    lowerPolar P.dual.rel (ofDual ⁻¹' d.extent) = ofDual ⁻¹' d.intent := by
  ext U
  simp only [mem_lowerPolar_iff, mem_preimage, dual_rel]
  have h : ofDual U ∈ upperPolar P.rel d.extent ↔ U ∈ ofDual ⁻¹' d.intent := by
    rw [d.upperPolar_extent]; rfl
  exact h

/-- Canonical order isomorphism between the concept lattice of the dual polarity `P.dual` and
the order dual of the concept lattice of `P`. -/
@[expose]
def dualConceptOrderIso (P : Polarity O K) :
    Concept Oᵒᵈ Kᵒᵈ P.dual.rel ≃o (Concept K O P.rel)ᵒᵈ where
  toFun c := toDual
    { extent := toDual ⁻¹' c.intent
      intent := toDual ⁻¹' c.extent
      upperPolar_extent := upperPolar_dual_preimage P c
      lowerPolar_intent := lowerPolar_dual_preimage P c }
  invFun x :=
    { extent := ofDual ⁻¹' (ofDual x).intent
      intent := ofDual ⁻¹' (ofDual x).extent
      upperPolar_extent := upperPolar_ofDual_preimage P (ofDual x)
      lowerPolar_intent := lowerPolar_ofDual_preimage P (ofDual x) }
  left_inv c := Concept.ext rfl
  right_inv x := toDual.injective (Concept.ext rfl)
  map_rel_iff' {c₁ c₂} := by
    change toDual ⁻¹' c₂.intent ⊆ toDual ⁻¹' c₁.intent ↔ c₁ ≤ c₂
    rw [← Concept.intent_subset_intent_iff]
    rfl

/-- Definitional formula for `PaperLib.Order.Polarity.dualConceptOrderIso`. -/
theorem dualConceptOrderIso_def (P : Polarity O K) (c : Concept Oᵒᵈ Kᵒᵈ P.dual.rel) :
    P.dualConceptOrderIso c = toDual
      ⟨toDual ⁻¹' c.intent, toDual ⁻¹' c.extent,
        upperPolar_dual_preimage P c, lowerPolar_dual_preimage P c⟩ := rfl

/-- Extent of `ofDual (P.dualConceptOrderIso c)`. -/
@[simp, grind =]
theorem ofDual_dualConceptOrderIso_extent (P : Polarity O K) (c : Concept Oᵒᵈ Kᵒᵈ P.dual.rel) :
    (ofDual (P.dualConceptOrderIso c)).extent = toDual ⁻¹' c.intent := rfl

/-- Intent of `ofDual (P.dualConceptOrderIso c)`. -/
@[simp, grind =]
theorem ofDual_dualConceptOrderIso_intent (P : Polarity O K) (c : Concept Oᵒᵈ Kᵒᵈ P.dual.rel) :
    (ofDual (P.dualConceptOrderIso c)).intent = toDual ⁻¹' c.extent := rfl

/-- Extent of `(P.dualConceptOrderIso).symm x`. -/
@[simp, grind =]
theorem dualConceptOrderIso_symm_extent (P : Polarity O K) (x : (Concept K O P.rel)ᵒᵈ) :
    (P.dualConceptOrderIso.symm x).extent = ofDual ⁻¹' (ofDual x).intent := rfl

/-- Intent of `(P.dualConceptOrderIso).symm x`. -/
@[simp, grind =]
theorem dualConceptOrderIso_symm_intent (P : Polarity O K) (x : (Concept K O P.rel)ᵒᵈ) :
    (P.dualConceptOrderIso.symm x).intent = ofDual ⁻¹' (ofDual x).extent := rfl

/-- `dualConceptOrderIso` sends `P.dual.conceptOpen A` to `toDual (P.conceptClosed (ofDual A))`. -/
@[simp, grind =]
theorem dualConceptOrderIso_conceptOpen (P : Polarity O K) (A : Kᵒᵈ) :
    P.dualConceptOrderIso (P.dual.conceptOpen A) = toDual (P.conceptClosed (ofDual A)) := by
  refine ofDual.injective (Concept.ext' ?_)
  ext U
  rw [ofDual_dualConceptOrderIso_intent, mem_preimage, ofDual_toDual]
  rw [conceptOpen_apply, Concept.extent_ofAttributes, mem_lowerPolar_singleton, dual_rel]
  rw [conceptClosed_apply, Concept.intent_ofObjects, mem_upperPolar_singleton, ofDual_toDual]

/-- `dualConceptOrderIso` sends `P.dual.conceptClosed U` to
`toDual (P.conceptOpen (ofDual U))`. -/
@[simp, grind =]
theorem dualConceptOrderIso_conceptClosed (P : Polarity O K) (U : Oᵒᵈ) :
    P.dualConceptOrderIso (P.dual.conceptClosed U) = toDual (P.conceptOpen (ofDual U)) := by
  refine ofDual.injective (Concept.ext ?_)
  ext A
  rw [ofDual_dualConceptOrderIso_extent, mem_preimage, ofDual_toDual]
  rw [conceptClosed_apply, Concept.intent_ofObjects, mem_upperPolar_singleton, dual_rel]
  rw [conceptOpen_apply, Concept.extent_ofAttributes, mem_lowerPolar_singleton, ofDual_toDual]

/-- Inverse of `dualConceptOrderIso` sends `toDual (P.conceptClosed A)` to
`P.dual.conceptOpen (toDual A)`. -/
@[simp, grind =]
theorem dualConceptOrderIso_symm_conceptClosed (P : Polarity O K) (A : K) :
    P.dualConceptOrderIso.symm (toDual (P.conceptClosed A)) =
      P.dual.conceptOpen (toDual A) := by
  rw [OrderIso.symm_apply_eq, dualConceptOrderIso_conceptOpen, ofDual_toDual]

/-- Inverse of `dualConceptOrderIso` sends `toDual (P.conceptOpen U)` to
`P.dual.conceptClosed (toDual U)`. -/
@[simp, grind =]
theorem dualConceptOrderIso_symm_conceptOpen (P : Polarity O K) (U : O) :
    P.dualConceptOrderIso.symm (toDual (P.conceptOpen U)) =
      P.dual.conceptClosed (toDual U) := by
  rw [OrderIso.symm_apply_eq, dualConceptOrderIso_conceptClosed, ofDual_toDual]

end ConceptPresentation

end Polarity

end PaperLib.Order
