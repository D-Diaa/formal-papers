module

public import PaperLib.Order.GaloisConnection.Polarity.Defs
public import Mathlib.Order.Concept

import Mathlib.Order.Bounds.OrderIso

/-!
# Intermediate Structures and Separating Ordered Polarities

This module develops the intermediate preorder structure `PaperLib.Order.Polarity.Intermediate` of
an ordered polarity `P : PaperLib.Order.Polarity O K`, explicit characterizations of all four order
cases on `P.Intermediate`, duality symmetry (`PaperLib.Order.Polarity.dualIntermediateOrderIso`),
separating polarities (`PaperLib.Order.Polarity.IsSeparating`), order embeddings into
`Concept K O P.rel` and `P.Intermediate`, and preservation of existing greatest lower bounds and
least upper bounds under separating polarities.

## Main declarations

- `PaperLib.Order.Polarity.Intermediate`, `PaperLib.Order.Polarity.equivSum`,
  `PaperLib.Order.Polarity.iotaOpen`, `PaperLib.Order.Polarity.iotaClosed`: the intermediate
  structure wrapping `O ⊕ K` with the preorder pulled back from `Concept K O P.rel` via
  `Preorder.lift`, together with the monotone map
  `PaperLib.Order.Polarity.toConcept : P.Intermediate →o Concept K O P.rel`.
- `PaperLib.Order.Polarity.iotaClosed_le_iotaOpen_iff`,
  `PaperLib.Order.Polarity.iotaOpen_le_iotaOpen_iff`,
  `PaperLib.Order.Polarity.iotaClosed_le_iotaClosed_iff`,
  `PaperLib.Order.Polarity.iotaOpen_le_iotaClosed_iff`: explicit relation characterizations of the
  four polarity-order cases, plus `PaperLib.Order.Polarity.monotone_iotaOpen`,
  `PaperLib.Order.Polarity.monotone_iotaClosed`, and
  `PaperLib.Order.Polarity.dualIntermediateOrderIso`.
- `PaperLib.Order.Polarity.IsSeparating`: separating ordered polarities, with
  `PaperLib.Order.Polarity.isSeparating_def`, `PaperLib.Order.Polarity.isSeparating_iff`,
  `PaperLib.Order.Polarity.isSeparating_iff_rel`, `PaperLib.Order.Polarity.IsSeparating.dual`,
  `PaperLib.Order.Polarity.isSeparating_dual_iff`, and order embeddings
  `PaperLib.Order.Polarity.IsSeparating.conceptOpenOrderEmbedding`,
  `PaperLib.Order.Polarity.IsSeparating.conceptClosedOrderEmbedding`,
  `PaperLib.Order.Polarity.IsSeparating.iotaOpenOrderEmbedding`, and
  `PaperLib.Order.Polarity.IsSeparating.iotaClosedOrderEmbedding`.
- `PaperLib.Order.Polarity.IsSeparating.isGLB_image`,
  `PaperLib.Order.Polarity.IsSeparating.isLUB_image` (and their specializations to
  `P.conceptClosed`, `P.conceptOpen`, `P.iotaClosed`, and `P.iotaOpen`): preservation of existing
  infima and suprema under separating polarities.
- `PaperLib.Order.Polarity.isSeparating_ofPreorder`,
  `PaperLib.Order.Polarity.isSeparating_ofPreorder_bool`,
  `PaperLib.Order.Polarity.exists_not_isSeparating_bool_punit`, and
  `PaperLib.Order.Polarity.exists_not_isSeparating_bool`: positive and negative separating polarity
  witnesses.
-/

public section

universe u v

namespace PaperLib.Order

namespace Polarity

open OrderDual Set

/-! ### Intermediate structure and polarity preorder -/

section Intermediate

variable {O : Type u} {K : Type v} [Preorder O] [Preorder K]

/-- The intermediate structure of an ordered polarity `P : Polarity O K`, wrapping the disjoint
sum `O ⊕ K` with the polarity preorder pulled back from `Concept K O P.rel`. -/
@[ext]
structure Intermediate (P : Polarity O K) : Type (max u v) where
  /-- Underlying element of the disjoint sum `O ⊕ K`. -/
  toSum : O ⊕ K

/-- Canonical bijection between `P.Intermediate` and `O ⊕ K`. -/
@[expose]
def equivSum (P : Polarity O K) : P.Intermediate ≃ O ⊕ K where
  toFun := Intermediate.toSum
  invFun := Intermediate.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `PaperLib.Order.Polarity.equivSum`. -/
@[simp, grind =]
theorem equivSum_apply (P : Polarity O K) (x : P.Intermediate) :
    P.equivSum x = x.toSum := rfl

/-- Evaluation of `(PaperLib.Order.Polarity.equivSum).symm`. -/
@[simp, grind =]
theorem equivSum_symm_apply (P : Polarity O K) (s : O ⊕ K) :
    P.equivSum.symm s = ⟨s⟩ := rfl

/-- Projecting `Intermediate.mk` returns the wrapped sum element. -/
@[simp]
theorem toSum_mk (P : Polarity O K) (s : O ⊕ K) :
    (⟨s⟩ : P.Intermediate).toSum = s := rfl

/-- Canonical inclusion of `O` into the intermediate structure `P.Intermediate`. -/
@[expose]
def iotaOpen (P : Polarity O K) (U : O) : P.Intermediate :=
  ⟨Sum.inl U⟩

/-- Canonical inclusion of `K` into the intermediate structure `P.Intermediate`. -/
@[expose]
def iotaClosed (P : Polarity O K) (A : K) : P.Intermediate :=
  ⟨Sum.inr A⟩

/-- Definitional unfolding of `PaperLib.Order.Polarity.iotaOpen`. -/
theorem iotaOpen_def (P : Polarity O K) :
    P.iotaOpen = fun U ↦ ⟨Sum.inl U⟩ := rfl

/-- Definitional unfolding of `PaperLib.Order.Polarity.iotaClosed`. -/
theorem iotaClosed_def (P : Polarity O K) :
    P.iotaClosed = fun A ↦ ⟨Sum.inr A⟩ := rfl

/-- Underlying sum projection of `P.iotaOpen U`. -/
@[simp, grind =]
theorem toSum_iotaOpen (P : Polarity O K) (U : O) :
    (P.iotaOpen U).toSum = Sum.inl U := rfl

/-- Underlying sum projection of `P.iotaClosed A`. -/
@[simp, grind =]
theorem toSum_iotaClosed (P : Polarity O K) (A : K) :
    (P.iotaClosed A).toSum = Sum.inr A := rfl

/-- `P.equivSum.symm` sends `Sum.inl U` to `P.iotaOpen U`. -/
theorem equivSum_symm_inl (P : Polarity O K) (U : O) :
    P.equivSum.symm (Sum.inl U) = P.iotaOpen U := rfl

/-- `P.equivSum.symm` sends `Sum.inr A` to `P.iotaClosed A`. -/
theorem equivSum_symm_inr (P : Polarity O K) (A : K) :
    P.equivSum.symm (Sum.inr A) = P.iotaClosed A := rfl

/-- Injectivity of `P.iotaOpen`. -/
theorem iotaOpen_injective (P : Polarity O K) : Function.Injective P.iotaOpen :=
  fun _ _ h ↦ Sum.inl.inj (congrArg Intermediate.toSum h)

/-- Injectivity of `P.iotaClosed`. -/
theorem iotaClosed_injective (P : Polarity O K) : Function.Injective P.iotaClosed :=
  fun _ _ h ↦ Sum.inr.inj (congrArg Intermediate.toSum h)

/-- Equality characterization for `P.iotaOpen`. -/
@[simp]
theorem iotaOpen_inj (P : Polarity O K) {U V : O} :
    P.iotaOpen U = P.iotaOpen V ↔ U = V :=
  P.iotaOpen_injective.eq_iff

/-- Equality characterization for `P.iotaClosed`. -/
@[simp]
theorem iotaClosed_inj (P : Polarity O K) {A B : K} :
    P.iotaClosed A = P.iotaClosed B ↔ A = B :=
  P.iotaClosed_injective.eq_iff

/-- Elements from the `O` and `K` summands are never equal in `P.Intermediate`. -/
@[simp]
theorem iotaOpen_ne_iotaClosed (P : Polarity O K) (U : O) (A : K) :
    P.iotaOpen U ≠ P.iotaClosed A := by
  intro h
  have hs := congrArg Intermediate.toSum h
  simp at hs

/-- Elements from the `K` and `O` summands are never equal in `P.Intermediate`. -/
@[simp]
theorem iotaClosed_ne_iotaOpen (P : Polarity O K) (A : K) (U : O) :
    P.iotaClosed A ≠ P.iotaOpen U :=
  (P.iotaOpen_ne_iotaClosed U A).symm

/-- The polarity preorder on `P.Intermediate`, pulled back from `Concept K O P.rel` along
`Sum.elim P.conceptOpen P.conceptClosed ∘ Intermediate.toSum`. -/
instance (P : Polarity O K) : Preorder P.Intermediate :=
  Preorder.lift (Sum.elim P.conceptOpen P.conceptClosed ∘ Intermediate.toSum)

/-- Canonical monotone map from `P.Intermediate` into the presented concept lattice
`Concept K O P.rel`, sending `P.iotaOpen U` to `P.conceptOpen U` and `P.iotaClosed A` to
`P.conceptClosed A`. -/
@[expose]
def toConcept (P : Polarity O K) : P.Intermediate →o Concept K O P.rel where
  toFun x := Sum.elim P.conceptOpen P.conceptClosed x.toSum
  monotone' _ _ h := h

/-- Definitional unfolding of `PaperLib.Order.Polarity.toConcept`. -/
theorem toConcept_def (P : Polarity O K) :
    (P.toConcept : P.Intermediate → Concept K O P.rel) =
      Sum.elim P.conceptOpen P.conceptClosed ∘ Intermediate.toSum := rfl

/-- Pointwise evaluation of `PaperLib.Order.Polarity.toConcept`. -/
theorem toConcept_apply (P : Polarity O K) (x : P.Intermediate) :
    P.toConcept x = Sum.elim P.conceptOpen P.conceptClosed x.toSum := rfl

/-- `P.toConcept` sends `P.iotaOpen U` to `P.conceptOpen U`. -/
@[simp, grind =]
theorem toConcept_iotaOpen (P : Polarity O K) (U : O) :
    P.toConcept (P.iotaOpen U) = P.conceptOpen U := rfl

/-- `P.toConcept` sends `P.iotaClosed A` to `P.conceptClosed A`. -/
@[simp, grind =]
theorem toConcept_iotaClosed (P : Polarity O K) (A : K) :
    P.toConcept (P.iotaClosed A) = P.conceptClosed A := rfl

/-- `P.toConcept` preserves and reflects `≤`. -/
@[simp, grind =]
theorem toConcept_le_toConcept_iff (P : Polarity O K) (x y : P.Intermediate) :
    P.toConcept x ≤ P.toConcept y ↔ x ≤ y := Iff.rfl

/-- `P.toConcept` preserves and reflects `<`. -/
@[simp, grind =]
theorem toConcept_lt_toConcept_iff (P : Polarity O K) (x y : P.Intermediate) :
    P.toConcept x < P.toConcept y ↔ x < y := Iff.rfl

/-- Mixed closed-to-open inequality in `P.Intermediate`:
`P.iotaClosed A ≤ P.iotaOpen U ↔ P.rel A U`. -/
@[simp, grind =]
theorem iotaClosed_le_iotaOpen_iff (P : Polarity O K) (A : K) (U : O) :
    P.iotaClosed A ≤ P.iotaOpen U ↔ P.rel A U :=
  P.conceptClosed_le_conceptOpen_iff A U

/-- Open-to-open inequality in `P.Intermediate`:
`P.iotaOpen U ≤ P.iotaOpen V ↔ ∀ A : K, P.rel A U → P.rel A V`. -/
@[grind =]
theorem iotaOpen_le_iotaOpen_iff (P : Polarity O K) (U V : O) :
    P.iotaOpen U ≤ P.iotaOpen V ↔ ∀ A : K, P.rel A U → P.rel A V := by
  change P.conceptOpen U ≤ P.conceptOpen V ↔ _
  rw [← Concept.extent_subset_extent_iff]
  simp only [conceptOpen_apply, Concept.extent_ofAttributes, subset_def, mem_lowerPolar_singleton]

/-- Closed-to-closed inequality in `P.Intermediate`:
`P.iotaClosed A ≤ P.iotaClosed B ↔ ∀ U : O, P.rel B U → P.rel A U`. -/
@[grind =]
theorem iotaClosed_le_iotaClosed_iff (P : Polarity O K) (A B : K) :
    P.iotaClosed A ≤ P.iotaClosed B ↔ ∀ U : O, P.rel B U → P.rel A U := by
  change P.conceptClosed A ≤ P.conceptClosed B ↔ _
  rw [← Concept.intent_subset_intent_iff]
  simp only [conceptClosed_apply, Concept.intent_ofObjects, subset_def, mem_upperPolar_singleton]

/-- Mixed open-to-closed inequality in `P.Intermediate`:
`P.iotaOpen U ≤ P.iotaClosed A ↔ ∀ (B : K) (V : O), P.rel B U → P.rel A V → P.rel B V`. -/
@[grind =]
theorem iotaOpen_le_iotaClosed_iff (P : Polarity O K) (U : O) (A : K) :
    P.iotaOpen U ≤ P.iotaClosed A ↔
      ∀ (B : K) (V : O), P.rel B U → P.rel A V → P.rel B V := by
  change P.conceptOpen U ≤ P.conceptClosed A ↔ _
  rw [← Concept.extent_subset_extent_iff]
  simp only [conceptOpen_apply, conceptClosed_apply, Concept.extent_ofAttributes,
    Concept.extent_ofObjects, subset_def, mem_lowerPolar_iff, mem_singleton_iff, forall_eq,
    mem_upperPolar_singleton]
  exact ⟨fun h B V hBU hAV ↦ h B hBU hAV, fun h B hBU V hAV ↦ h B V hBU hAV⟩

/-- Relation characterization of `P.conceptOpen U ≤ P.conceptOpen V`. -/
theorem conceptOpen_le_conceptOpen_iff (P : Polarity O K) (U V : O) :
    P.conceptOpen U ≤ P.conceptOpen V ↔ ∀ A : K, P.rel A U → P.rel A V :=
  P.iotaOpen_le_iotaOpen_iff U V

/-- Relation characterization of `P.conceptClosed A ≤ P.conceptClosed B`. -/
theorem conceptClosed_le_conceptClosed_iff (P : Polarity O K) (A B : K) :
    P.conceptClosed A ≤ P.conceptClosed B ↔ ∀ U : O, P.rel B U → P.rel A U :=
  P.iotaClosed_le_iotaClosed_iff A B

/-- Relation characterization of `P.conceptOpen U ≤ P.conceptClosed A`. -/
theorem conceptOpen_le_conceptClosed_iff (P : Polarity O K) (U : O) (A : K) :
    P.conceptOpen U ≤ P.conceptClosed A ↔
      ∀ (B : K) (V : O), P.rel B U → P.rel A V → P.rel B V :=
  P.iotaOpen_le_iotaClosed_iff U A

/-- `P.iotaOpen : O → P.Intermediate` is monotone. -/
theorem monotone_iotaOpen (P : Polarity O K) : Monotone P.iotaOpen :=
  fun _ _ h ↦ P.conceptOpen.monotone h

/-- `P.iotaClosed : K → P.Intermediate` is monotone. -/
theorem monotone_iotaClosed (P : Polarity O K) : Monotone P.iotaClosed :=
  fun _ _ h ↦ P.conceptClosed.monotone h

/-- Bundled monotone inclusion of `O` into `P.Intermediate`. -/
@[expose]
def iotaOpenHom (P : Polarity O K) : O →o P.Intermediate where
  toFun := P.iotaOpen
  monotone' := P.monotone_iotaOpen

/-- Bundled monotone inclusion of `K` into `P.Intermediate`. -/
@[expose]
def iotaClosedHom (P : Polarity O K) : K →o P.Intermediate where
  toFun := P.iotaClosed
  monotone' := P.monotone_iotaClosed

/-- Evaluation of `PaperLib.Order.Polarity.iotaOpenHom`. -/
@[simp, grind =]
theorem iotaOpenHom_apply (P : Polarity O K) (U : O) :
    P.iotaOpenHom U = P.iotaOpen U := rfl

/-- Evaluation of `PaperLib.Order.Polarity.iotaClosedHom`. -/
@[simp, grind =]
theorem iotaClosedHom_apply (P : Polarity O K) (A : K) :
    P.iotaClosedHom A = P.iotaClosed A := rfl

/-- Composing `P.iotaOpenHom` with `P.toConcept` recovers `P.conceptOpen`. -/
@[simp]
theorem toConcept_comp_iotaOpenHom (P : Polarity O K) :
    P.toConcept.comp P.iotaOpenHom = P.conceptOpen := rfl

/-- Composing `P.iotaClosedHom` with `P.toConcept` recovers `P.conceptClosed`. -/
@[simp]
theorem toConcept_comp_iotaClosedHom (P : Polarity O K) :
    P.toConcept.comp P.iotaClosedHom = P.conceptClosed := rfl

private lemma dualConceptOrderIso_toConcept_swap (P : Polarity O K) (x : P.dual.Intermediate) :
    P.dualConceptOrderIso (P.dual.toConcept x) =
      toDual (P.toConcept (Intermediate.mk (Sum.map ofDual ofDual x.toSum.swap))) := by
  rcases x with ⟨A | U⟩
  · change P.dualConceptOrderIso (P.dual.conceptOpen A) =
      toDual (P.conceptClosed (ofDual A))
    exact P.dualConceptOrderIso_conceptOpen A
  · change P.dualConceptOrderIso (P.dual.conceptClosed U) =
      toDual (P.conceptOpen (ofDual U))
    exact P.dualConceptOrderIso_conceptClosed U

/-- Canonical order isomorphism between the intermediate structure of the dual polarity `P.dual`
and the order dual of `P.Intermediate`, swapping the two summands. -/
@[expose]
def dualIntermediateOrderIso (P : Polarity O K) :
    P.dual.Intermediate ≃o (P.Intermediate)ᵒᵈ where
  toFun x := toDual (Intermediate.mk (Sum.map ofDual ofDual x.toSum.swap))
  invFun y := Intermediate.mk (Sum.map toDual toDual (ofDual y).toSum.swap)
  left_inv x := by
    rcases x with ⟨A | U⟩ <;> rfl
  right_inv y := by
    apply ofDual.injective
    apply Intermediate.ext
    cases h : (ofDual y).toSum <;> simp [h]
  map_rel_iff' {x y} := by
    change toDual (Intermediate.mk (Sum.map ofDual ofDual x.toSum.swap)) ≤
      toDual (Intermediate.mk (Sum.map ofDual ofDual y.toSum.swap)) ↔ x ≤ y
    rw [OrderDual.toDual_le_toDual, ← P.toConcept_le_toConcept_iff,
      ← OrderDual.toDual_le_toDual, ← P.dualConceptOrderIso_toConcept_swap x,
      ← P.dualConceptOrderIso_toConcept_swap y, P.dualConceptOrderIso.le_iff_le,
      P.dual.toConcept_le_toConcept_iff]

/-- Definitional formula for `PaperLib.Order.Polarity.dualIntermediateOrderIso`. -/
theorem dualIntermediateOrderIso_def (P : Polarity O K) (x : P.dual.Intermediate) :
    P.dualIntermediateOrderIso x =
      toDual (Intermediate.mk (Sum.map ofDual ofDual x.toSum.swap)) := rfl

/-- Definitional formula for `(PaperLib.Order.Polarity.dualIntermediateOrderIso).symm`. -/
theorem dualIntermediateOrderIso_symm_def (P : Polarity O K) (y : (P.Intermediate)ᵒᵈ) :
    P.dualIntermediateOrderIso.symm y =
      Intermediate.mk (Sum.map toDual toDual (ofDual y).toSum.swap) := rfl

/-- `dualIntermediateOrderIso` sends `P.dual.iotaOpen A` to `toDual (P.iotaClosed (ofDual A))`. -/
@[simp, grind =]
theorem dualIntermediateOrderIso_iotaOpen (P : Polarity O K) (A : Kᵒᵈ) :
    P.dualIntermediateOrderIso (P.dual.iotaOpen A) = toDual (P.iotaClosed (ofDual A)) := rfl

/-- `dualIntermediateOrderIso` sends `P.dual.iotaClosed U` to `toDual (P.iotaOpen (ofDual U))`. -/
@[simp, grind =]
theorem dualIntermediateOrderIso_iotaClosed (P : Polarity O K) (U : Oᵒᵈ) :
    P.dualIntermediateOrderIso (P.dual.iotaClosed U) = toDual (P.iotaOpen (ofDual U)) := rfl

/-- Inverse of `dualIntermediateOrderIso` sends `toDual (P.iotaClosed A)` to
`P.dual.iotaOpen (toDual A)`. -/
@[simp, grind =]
theorem dualIntermediateOrderIso_symm_iotaClosed (P : Polarity O K) (A : K) :
    P.dualIntermediateOrderIso.symm (toDual (P.iotaClosed A)) = P.dual.iotaOpen (toDual A) := rfl

/-- Inverse of `dualIntermediateOrderIso` sends `toDual (P.iotaOpen U)` to
`P.dual.iotaClosed (toDual U)`. -/
@[simp, grind =]
theorem dualIntermediateOrderIso_symm_iotaOpen (P : Polarity O K) (U : O) :
    P.dualIntermediateOrderIso.symm (toDual (P.iotaOpen U)) = P.dual.iotaClosed (toDual U) := rfl

/-- Compatibility of `dualIntermediateOrderIso` with `toConcept` and `dualConceptOrderIso`. -/
@[simp, grind =]
theorem dualConceptOrderIso_toConcept (P : Polarity O K) (x : P.dual.Intermediate) :
    P.dualConceptOrderIso (P.dual.toConcept x) =
      toDual (P.toConcept (ofDual (P.dualIntermediateOrderIso x))) :=
  P.dualConceptOrderIso_toConcept_swap x

end Intermediate

/-! ### Separating ordered polarities and preservation of extrema -/

section Separating

variable {O : Type u} {K : Type v} [Preorder O] [Preorder K]

/-- An ordered polarity `P : Polarity O K` is separating if both canonical inclusions
`P.iotaOpen : O → P.Intermediate` and `P.iotaClosed : K → P.Intermediate` reflect order. -/
@[expose]
def IsSeparating (P : Polarity O K) : Prop :=
  (∀ U V : O, P.iotaOpen U ≤ P.iotaOpen V → U ≤ V) ∧
    ∀ A B : K, P.iotaClosed A ≤ P.iotaClosed B → A ≤ B

/-- Definitional unfolding of `PaperLib.Order.Polarity.IsSeparating`. -/
theorem isSeparating_def (P : Polarity O K) :
    P.IsSeparating =
      ((∀ U V : O, P.iotaOpen U ≤ P.iotaOpen V → U ≤ V) ∧
        ∀ A B : K, P.iotaClosed A ≤ P.iotaClosed B → A ≤ B) := rfl

/-- Definitional equivalence for `PaperLib.Order.Polarity.IsSeparating`. -/
@[grind =]
theorem isSeparating_iff {P : Polarity O K} :
    P.IsSeparating ↔
      (∀ U V : O, P.iotaOpen U ≤ P.iotaOpen V → U ≤ V) ∧
        ∀ A B : K, P.iotaClosed A ≤ P.iotaClosed B → A ≤ B := Iff.rfl

/-- Purely relational characterization of `PaperLib.Order.Polarity.IsSeparating`. -/
theorem isSeparating_iff_rel {P : Polarity O K} :
    P.IsSeparating ↔
      (∀ U V : O, (∀ A : K, P.rel A U → P.rel A V) → U ≤ V) ∧
        ∀ A B : K, (∀ U : O, P.rel B U → P.rel A U) → A ≤ B := by
  rw [isSeparating_iff]
  simp only [iotaOpen_le_iotaOpen_iff, iotaClosed_le_iotaClosed_iff]

/-- In a separating polarity, `P.iotaOpen` reflects order. -/
theorem IsSeparating.le_of_iotaOpen_le {P : Polarity O K} (hP : P.IsSeparating) {U V : O}
    (h : P.iotaOpen U ≤ P.iotaOpen V) : U ≤ V :=
  hP.1 U V h

/-- In a separating polarity, `P.iotaClosed` reflects order. -/
theorem IsSeparating.le_of_iotaClosed_le {P : Polarity O K} (hP : P.IsSeparating) {A B : K}
    (h : P.iotaClosed A ≤ P.iotaClosed B) : A ≤ B :=
  hP.2 A B h

/-- In a separating polarity, `P.iotaOpen U ≤ P.iotaOpen V ↔ U ≤ V`. -/
theorem IsSeparating.iotaOpen_le_iff {P : Polarity O K} (hP : P.IsSeparating) {U V : O} :
    P.iotaOpen U ≤ P.iotaOpen V ↔ U ≤ V :=
  ⟨hP.le_of_iotaOpen_le, fun h ↦ P.monotone_iotaOpen h⟩

/-- In a separating polarity, `P.iotaClosed A ≤ P.iotaClosed B ↔ A ≤ B`. -/
theorem IsSeparating.iotaClosed_le_iff {P : Polarity O K} (hP : P.IsSeparating) {A B : K} :
    P.iotaClosed A ≤ P.iotaClosed B ↔ A ≤ B :=
  ⟨hP.le_of_iotaClosed_le, fun h ↦ P.monotone_iotaClosed h⟩

/-- In a separating polarity, `P.conceptOpen U ≤ P.conceptOpen V ↔ U ≤ V`. -/
theorem IsSeparating.conceptOpen_le_iff {P : Polarity O K} (hP : P.IsSeparating) {U V : O} :
    P.conceptOpen U ≤ P.conceptOpen V ↔ U ≤ V :=
  hP.iotaOpen_le_iff

/-- In a separating polarity, `P.conceptClosed A ≤ P.conceptClosed B ↔ A ≤ B`. -/
theorem IsSeparating.conceptClosed_le_iff {P : Polarity O K} (hP : P.IsSeparating) {A B : K} :
    P.conceptClosed A ≤ P.conceptClosed B ↔ A ≤ B :=
  hP.iotaClosed_le_iff

/-- An ordered polarity `P` is separating if and only if its dual polarity `P.dual` is
separating. -/
@[grind =]
theorem isSeparating_dual_iff (P : Polarity O K) :
    P.dual.IsSeparating ↔ P.IsSeparating := by
  rw [isSeparating_iff_rel, isSeparating_iff_rel, and_comm]
  simp only [dual_rel, OrderDual.forall, OrderDual.toDual_le_toDual, ofDual_toDual]
  refine and_congr ?_ ?_
  · refine ⟨fun h U V hUV ↦ h V U fun A hAV ↦ hUV A hAV,
      fun h U V hUV ↦ h V U fun A hAV ↦ hUV A hAV⟩
  · refine ⟨fun h A B hAB ↦ h B A fun U hBU ↦ hAB U hBU,
      fun h A B hAB ↦ h B A fun U hBU ↦ hAB U hBU⟩

/-- If `P` is separating, then its dual polarity `P.dual` is separating. -/
theorem IsSeparating.dual {P : Polarity O K} (hP : P.IsSeparating) :
    P.dual.IsSeparating :=
  (isSeparating_dual_iff P).mpr hP

/-- Specialization of `IsSeparating.isGLB_image` to `P.conceptClosed : K →o Concept K O P.rel`. -/
theorem IsSeparating.isGLB_image_conceptClosed {P : Polarity O K} (hP : P.IsSeparating)
    {S : Set K} {A₀ : K} (hS : IsGLB S A₀) :
    IsGLB (P.conceptClosed '' S) (P.conceptClosed A₀) := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact P.conceptClosed.monotone (hS.1 hA)
  · rw [P.isSupDense_range_conceptClosed.le_iff]
    rintro _ ⟨B, rfl⟩ hBc
    refine P.conceptClosed.monotone (hS.2 fun A hA ↦ hP.le_of_iotaClosed_le ?_)
    exact hBc.trans (hc (mem_image_of_mem P.conceptClosed hA))

/-- If `P` is separating and `(p, q)` presents `P` in a complete lattice `L` (with `Set.range p`
join-dense, `Set.range q` meet-dense, and `p A ≤ q U ↔ P.rel A U`), then `p : K →o L` preserves
all greatest lower bounds that exist in `K`. -/
theorem IsSeparating.isGLB_image {L : Type*} [CompleteLattice L] {P : Polarity O K}
    (hP : P.IsSeparating) (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U)
    {S : Set K} {A₀ : K} (hS : IsGLB S A₀) :
    IsGLB (p '' S) (p A₀) := by
  let e := P.orderIsoConcept p q hp hq hpq
  have himg : p '' S = e.symm '' (P.conceptClosed '' S) := by
    rw [image_image]
    exact image_congr fun A _ ↦ (P.orderIsoConcept_symm_conceptClosed p q hp hq hpq A).symm
  rw [himg, ← P.orderIsoConcept_symm_conceptClosed p q hp hq hpq A₀, e.symm.isGLB_image']
  exact hP.isGLB_image_conceptClosed hS

/-- Under a separating polarity `P`, `P.iotaClosed : K → P.Intermediate` preserves all existing
greatest lower bounds from `K`. -/
theorem IsSeparating.isGLB_image_iotaClosed {P : Polarity O K} (hP : P.IsSeparating)
    {S : Set K} {A₀ : K} (hS : IsGLB S A₀) :
    IsGLB (P.iotaClosed '' S) (P.iotaClosed A₀) := by
  have hconc := hP.isGLB_image_conceptClosed hS
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact P.monotone_iotaClosed (hS.1 hA)
  · rw [← P.toConcept_le_toConcept_iff, P.toConcept_iotaClosed]
    refine hconc.2 ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hx (mem_image_of_mem P.iotaClosed hA)

/-- Specialization of `IsSeparating.isLUB_image` to `P.conceptOpen : O →o Concept K O P.rel`. -/
theorem IsSeparating.isLUB_image_conceptOpen {P : Polarity O K} (hP : P.IsSeparating)
    {T : Set O} {U₀ : O} (hT : IsLUB T U₀) :
    IsLUB (P.conceptOpen '' T) (P.conceptOpen U₀) := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact P.conceptOpen.monotone (hT.1 hU)
  · rw [P.isInfDense_range_conceptOpen.le_iff]
    rintro _ ⟨V, rfl⟩ hcV
    refine P.conceptOpen.monotone (hT.2 fun U hU ↦ hP.le_of_iotaOpen_le ?_)
    exact (hc (mem_image_of_mem P.conceptOpen hU)).trans hcV

/-- If `P` is separating and `(p, q)` presents `P` in a complete lattice `L` (with `Set.range p`
join-dense, `Set.range q` meet-dense, and `p A ≤ q U ↔ P.rel A U`), then `q : O →o L` preserves
all least upper bounds that exist in `O`. -/
theorem IsSeparating.isLUB_image {L : Type*} [CompleteLattice L] {P : Polarity O K}
    (hP : P.IsSeparating) (p : K →o L) (q : O →o L) (hp : IsSupDense (Set.range p))
    (hq : IsInfDense (Set.range q)) (hpq : ∀ A U, p A ≤ q U ↔ P.rel A U)
    {T : Set O} {U₀ : O} (hT : IsLUB T U₀) :
    IsLUB (q '' T) (q U₀) := by
  let e := P.orderIsoConcept p q hp hq hpq
  have himg : q '' T = e.symm '' (P.conceptOpen '' T) := by
    rw [image_image]
    exact image_congr fun U _ ↦ (P.orderIsoConcept_symm_conceptOpen p q hp hq hpq U).symm
  rw [himg, ← P.orderIsoConcept_symm_conceptOpen p q hp hq hpq U₀, e.symm.isLUB_image']
  exact hP.isLUB_image_conceptOpen hT

/-- Under a separating polarity `P`, `P.iotaOpen : O → P.Intermediate` preserves all existing
least upper bounds from `O`. -/
theorem IsSeparating.isLUB_image_iotaOpen {P : Polarity O K} (hP : P.IsSeparating)
    {T : Set O} {U₀ : O} (hT : IsLUB T U₀) :
    IsLUB (P.iotaOpen '' T) (P.iotaOpen U₀) := by
  have hconc := hP.isLUB_image_conceptOpen hT
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact P.monotone_iotaOpen (hT.1 hU)
  · rw [← P.toConcept_le_toConcept_iff, P.toConcept_iotaOpen]
    refine hconc.2 ?_
    rintro _ ⟨U, hU, rfl⟩
    exact hx (mem_image_of_mem P.iotaOpen hU)

end Separating

section OpenEmbeddings

variable {O : Type u} {K : Type v} [PartialOrder O] [Preorder K]

/-- When `O` is a partial order and `P` is separating, `P.conceptOpen` defines an order embedding
`O ↪o Concept K O P.rel`. -/
@[expose]
def IsSeparating.conceptOpenOrderEmbedding {P : Polarity O K} (hP : P.IsSeparating) :
    O ↪o Concept K O P.rel :=
  OrderEmbedding.ofMapLEIff P.conceptOpen fun _ _ ↦ hP.conceptOpen_le_iff

/-- When `O` is a partial order and `P` is separating, `P.iotaOpen` defines an order embedding
`O ↪o P.Intermediate`. -/
@[expose]
def IsSeparating.iotaOpenOrderEmbedding {P : Polarity O K} (hP : P.IsSeparating) :
    O ↪o P.Intermediate :=
  OrderEmbedding.ofMapLEIff P.iotaOpen fun _ _ ↦ hP.iotaOpen_le_iff

/-- Pointwise evaluation of `IsSeparating.conceptOpenOrderEmbedding`. -/
@[simp, grind =]
theorem IsSeparating.conceptOpenOrderEmbedding_apply {P : Polarity O K} (hP : P.IsSeparating)
    (U : O) :
    hP.conceptOpenOrderEmbedding U = P.conceptOpen U := rfl

/-- Pointwise evaluation of `IsSeparating.iotaOpenOrderEmbedding`. -/
@[simp, grind =]
theorem IsSeparating.iotaOpenOrderEmbedding_apply {P : Polarity O K} (hP : P.IsSeparating)
    (U : O) :
    hP.iotaOpenOrderEmbedding U = P.iotaOpen U := rfl

end OpenEmbeddings

section ClosedEmbeddings

variable {O : Type u} {K : Type v} [Preorder O] [PartialOrder K]

/-- When `K` is a partial order and `P` is separating, `P.conceptClosed` defines an order embedding
`K ↪o Concept K O P.rel`. -/
@[expose]
def IsSeparating.conceptClosedOrderEmbedding {P : Polarity O K} (hP : P.IsSeparating) :
    K ↪o Concept K O P.rel :=
  OrderEmbedding.ofMapLEIff P.conceptClosed fun _ _ ↦ hP.conceptClosed_le_iff

/-- When `K` is a partial order and `P` is separating, `P.iotaClosed` defines an order embedding
`K ↪o P.Intermediate`. -/
@[expose]
def IsSeparating.iotaClosedOrderEmbedding {P : Polarity O K} (hP : P.IsSeparating) :
    K ↪o P.Intermediate :=
  OrderEmbedding.ofMapLEIff P.iotaClosed fun _ _ ↦ hP.iotaClosed_le_iff

/-- Pointwise evaluation of `IsSeparating.conceptClosedOrderEmbedding`. -/
@[simp, grind =]
theorem IsSeparating.conceptClosedOrderEmbedding_apply {P : Polarity O K} (hP : P.IsSeparating)
    (A : K) :
    hP.conceptClosedOrderEmbedding A = P.conceptClosed A := rfl

/-- Pointwise evaluation of `IsSeparating.iotaClosedOrderEmbedding`. -/
@[simp, grind =]
theorem IsSeparating.iotaClosedOrderEmbedding_apply {P : Polarity O K} (hP : P.IsSeparating)
    (A : K) :
    hP.iotaClosedOrderEmbedding A = P.iotaClosed A := rfl

end ClosedEmbeddings

/-! ### Concrete separating and non-separating witnesses -/

section Witnesses

/-- Every canonical preorder polarity `PaperLib.Order.Polarity.ofPreorder α` is separating. -/
theorem isSeparating_ofPreorder (α : Type*) [Preorder α] :
    (ofPreorder α).IsSeparating := by
  rw [isSeparating_iff_rel]
  exact ⟨fun U _ h ↦ h U le_rfl, fun _ B h ↦ h B le_rfl⟩

/-- Concrete nontrivial witness of a separating ordered polarity on `Bool`. -/
theorem isSeparating_ofPreorder_bool :
    Nontrivial Bool ∧ (ofPreorder Bool).IsSeparating :=
  ⟨inferInstance, isSeparating_ofPreorder Bool⟩

/-- Negative witness on `Bool` vs `PUnit`: the everywhere-true polarity from `Bool` to `PUnit`
is not separating (`iotaOpen true ≤ iotaOpen false`, while `¬ (true ≤ false)`). -/
theorem exists_not_isSeparating_bool_punit :
    Nontrivial Bool ∧ ∃ P : Polarity Bool PUnit, ¬ P.IsSeparating := by
  let P : Polarity Bool PUnit :=
    { relSet := Set.univ
      rel_anti_left := fun _ _ _ _ h ↦ h
      rel_mono_right := fun _ _ _ _ h ↦ h }
  refine ⟨inferInstance, P, fun hsep ↦ ?_⟩
  have hle : (true : Bool) ≤ false :=
    (isSeparating_iff_rel.mp hsep).1 true false (fun _ _ ↦ trivial)
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)

/-- Negative witness on two nontrivial partial orders with a non-constant polarity relation:
`rel A _ := (A = false)` on `Bool` is an ordered polarity that fails to be separating. -/
theorem exists_not_isSeparating_bool :
    Nontrivial Bool ∧
      ∃ P : Polarity Bool Bool,
        (∃ A U, P.rel A U) ∧ (∃ A U, ¬ P.rel A U) ∧ ¬ P.IsSeparating := by
  let P : Polarity Bool Bool :=
    { relSet := {p : Bool × Bool | p.1 = false}
      rel_anti_left := fun _ _ _ hA h ↦ le_antisymm (h ▸ hA) (Bool.false_le _)
      rel_mono_right := fun _ _ _ _ h ↦ h }
  refine ⟨inferInstance, P, ⟨false, false, rfl⟩, ⟨true, false, Bool.noConfusion⟩, fun hsep ↦ ?_⟩
  have hle : (true : Bool) ≤ false :=
    (isSeparating_iff_rel.mp hsep).1 true false (fun _ h ↦ h)
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)

end Witnesses

end Polarity

end PaperLib.Order
