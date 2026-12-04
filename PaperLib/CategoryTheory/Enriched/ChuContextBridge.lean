module

public import PaperLib.CategoryTheory.Enriched.Chu.Basic
public import PaperLib.Order.CompleteLattice.Adjoint
public import PaperLib.Order.CompleteLattice.ClarifiedContext

import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.FinCases

/-!
# Interoperability Between Barr's Chu Spaces, Clarified Formal Contexts, and Lattice Adjoints

This module bridges Barr's category of Chu spaces (`PaperLib.CategoryTheory.Chu`) from
`PaperLib.CategoryTheory.Enriched.Chu.Basic` with Ganter–Wille formal concept analysis
(`Concept`, `Concept.IsObjectClarified`, `Concept.IsAttributeClarified`, `Concept.IsClarified`)
from `PaperLib.Order.CompleteLattice.ClarifiedContext` and the poset-valued adjoint functor
reconstruction (`Order.rightAdjointOfIsLUB`, `Order.leftAdjointOfIsGLB`) from
`PaperLib.Order.CompleteLattice.Adjoint`.

## Main results

All declarations live in `PaperLib.CategoryTheory.ChuConceptAdjointInterop`:

- `PropChu`, `chuRel`, `chuOfContext`: universe-polymorphic `Prop`-valued Chu spaces
  `Chu (Type u) (ULift.{u} Prop)` together with the strict isomorphism between `Chu Type Prop`
  and `PropChu.{0}`.
- `propChu_polarities_rightAdjointOfIsLUB`: both polarity maps of a `Prop`-valued Chu space
  satisfy the arbitrary-supremum `IsLUB` preservation criterion and recover one another via
  `Order.rightAdjointOfIsLUB` and `Order.galoisConnection_rightAdjointOfIsLUB`.
- `chuMorphism_induces_conceptLattice_galoisConn`: every Chu morphism `φ : A ⟶ B` induces a
  Galois connection `(chuConceptLeft φ, chuConceptRight φ)` between
  `Concept A.left A.right (chuRel A)` and `Concept B.left B.right (chuRel B)`, functorially in
  `φ`, matching `Order.rightAdjointOfIsLUB` and `Order.leftAdjointOfIsGLB`.
- `clarifiedContext_iff_extensionalSeparated_chu`: a `Prop`-valued Chu space is biextensional
  (`IsSeparable ∧ IsExtensional`) if and only if its associated formal context is clarified
  (`Concept.IsClarified`); more generally, every extensional Chu space in `Chu (Type u) X` is
  isomorphic to a normal Chu space `Chu.ofNormal`.
- `chuClarificationQuotient_conceptLattice_orderIso`: the clarification quotient
  `chuClarificationQuotient A` of a `Prop`-valued Chu space is biextensional and has a concept
  lattice order-isomorphic (`≃o`) to that of `A`.
- Non-degenerate positive and negative witnesses on `Fin 2` and `Fin 3`.
-/

public section

namespace PaperLib.CategoryTheory.ChuConceptAdjointInterop

open _root_.CategoryTheory Concept Order

universe u v

/-! ### `Prop`-valued Chu spaces and formal contexts -/

section PropChuContexts

/-- Universe-polymorphic `Prop`-valued Chu spaces in `Type u`, realized via `ULift.{u} Prop`. -/
abbrev PropChu : Type (u + 1) :=
  Chu (Type u) (ULift.{u} Prop)

/-- The formal context relation `A.left → A.right → Prop` associated to a `Prop`-valued Chu space
`A : PropChu.{u}`. -/
@[expose] def chuRel (A : PropChu.{u}) : A.left → A.right → Prop :=
  fun a b ↦ (A.eval (a, b)).down

/-- Evaluation lemma for `chuRel`. -/
@[simp, grind =]
theorem chuRel_apply (A : PropChu.{u}) (a : A.left) (b : A.right) :
    chuRel A a b = (A.eval (a, b)).down := rfl

/-- Construct a `Prop`-valued Chu space `PropChu.{u}` from a formal context `I : G → M → Prop`. -/
@[expose] def chuOfContext {G M : Type u} (I : G → M → Prop) : PropChu.{u} where
  left := G
  right := M
  eval := TypeCat.ofHom fun p ↦ ULift.up (I p.1 p.2)

/-- The object type of `chuOfContext I` is `G`. -/
@[simp, grind =]
theorem chuOfContext_left {G M : Type u} (I : G → M → Prop) :
    (chuOfContext I).left = G := rfl

/-- The attribute type of `chuOfContext I` is `M`. -/
@[simp, grind =]
theorem chuOfContext_right {G M : Type u} (I : G → M → Prop) :
    (chuOfContext I).right = M := rfl

/-- Pointwise evaluation of `chuOfContext I`. -/
@[grind =]
theorem chuOfContext_eval {G M : Type u} (I : G → M → Prop) (g : G) (m : M) :
    (chuOfContext I).eval (g, m) = ULift.up (I g m) := rfl

/-- The context relation induced by `chuOfContext I` coincides with `I`. -/
@[simp, grind =]
theorem chuRel_chuOfContext {G M : Type u} (I : G → M → Prop) :
    chuRel (chuOfContext I) = I := rfl

/-- Context relation extracted from an arbitrary Chu space `A : Chu (Type u) X` equipped with an
equivalence `e : X ≃ Prop`. -/
@[expose] def chuRelOfEquiv {X : Type u} (e : X ≃ Prop) (A : Chu (Type u) X) :
    A.left → A.right → Prop :=
  fun a b ↦ e (A.eval (a, b))

/-- Evaluation lemma for `chuRelOfEquiv`. -/
@[simp, grind =]
theorem chuRelOfEquiv_apply {X : Type u} (e : X ≃ Prop) (A : Chu (Type u) X)
    (a : A.left) (b : A.right) :
    chuRelOfEquiv e A a b = e (A.eval (a, b)) := rfl

/-- The formal context relation associated to a universe-0 Chu space `A : Chu Type Prop`. -/
@[expose] def chuTypePropRel (A : Chu Type Prop) : A.left → A.right → Prop :=
  fun a b ↦ A.eval (a, b)

/-- Evaluation lemma for `chuTypePropRel`. -/
@[simp, grind =]
theorem chuTypePropRel_apply (A : Chu Type Prop) (a : A.left) (b : A.right) :
    chuTypePropRel A a b = A.eval (a, b) := rfl

/-- Embedding `Chu Type Prop ⥤ PropChu.{0}` lifting truth values via `ULift.up`. -/
@[expose] def typePropToPropChu : Chu Type Prop ⥤ PropChu.{0} where
  obj A :=
    { left := A.left
      right := A.right
      eval := TypeCat.ofHom fun p ↦ ULift.up (A.eval p) }
  map φ :=
    { plus := φ.plus
      minus := φ.minus
      comm := by
        ext ⟨a, b⟩
        exact iff_of_eq (Chu.hom_comm_apply φ a b) }
  map_id _ := by apply Chu.hom_ext <;> rfl
  map_comp _ _ := by apply Chu.hom_ext <;> rfl

/-- Inverse functor `PropChu.{0} ⥤ Chu Type Prop` projecting truth values via `ULift.down`. -/
@[expose] def propChuToTypeProp : PropChu.{0} ⥤ Chu Type Prop where
  obj A :=
    { left := A.left
      right := A.right
      eval := TypeCat.ofHom fun p ↦ (A.eval p).down }
  map φ :=
    { plus := φ.plus
      minus := φ.minus
      comm := by
        ext ⟨a, b⟩
        exact eq_iff_iff.mp (congrArg ULift.down (Chu.hom_comm_apply φ a b)) }
  map_id _ := by apply Chu.hom_ext <;> rfl
  map_comp _ _ := by apply Chu.hom_ext <;> rfl

/-- Definitional formula for `typePropToPropChu` on objects. -/
theorem typePropToPropChu_obj (A : Chu Type Prop) :
    typePropToPropChu.obj A =
      ⟨A.left, A.right, TypeCat.ofHom fun p ↦ ULift.up (A.eval p)⟩ := rfl

/-- Definitional formula for `propChuToTypeProp` on objects. -/
theorem propChuToTypeProp_obj (A : PropChu.{0}) :
    propChuToTypeProp.obj A =
      ⟨A.left, A.right, TypeCat.ofHom fun p ↦ (A.eval p).down⟩ := rfl

/-- `typePropToPropChu` preserves the underlying formal context relation strictly. -/
@[simp, grind =]
theorem chuRel_typePropToPropChu (A : Chu Type Prop) :
    chuRel (typePropToPropChu.obj A) = chuTypePropRel A := rfl

/-- `propChuToTypeProp` preserves the underlying formal context relation strictly. -/
@[simp, grind =]
theorem chuTypePropRel_propChuToTypeProp (A : PropChu.{0}) :
    chuTypePropRel (propChuToTypeProp.obj A) = chuRel A := rfl

/-- `typePropToPropChu ⋙ propChuToTypeProp` is strictly equal to the identity functor. -/
theorem typePropToPropChu_comp_propChuToTypeProp :
    typePropToPropChu ⋙ propChuToTypeProp = 𝟭 (Chu Type Prop) := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A
  rfl

/-- `propChuToTypeProp ⋙ typePropToPropChu` is strictly equal to the identity functor. -/
theorem propChuToTypeProp_comp_typePropToPropChu :
    propChuToTypeProp ⋙ typePropToPropChu = 𝟭 PropChu.{0} := by
  refine Chu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  cases A
  rfl

/-- `typePropToPropChu` is a full embedding (`Functor.IsRepresentation`). -/
theorem isRepresentation_typePropToPropChu :
    PaperLib.CategoryTheory.Functor.IsRepresentation typePropToPropChu where
  obj_injective := by
    intro A B h
    have h' := congrArg propChuToTypeProp.obj h
    change (typePropToPropChu ⋙ propChuToTypeProp).obj A =
        (typePropToPropChu ⋙ propChuToTypeProp).obj B at h'
    simpa [typePropToPropChu_comp_propChuToTypeProp] using h'
  faithful :=
    { map_injective := fun {A B} {φ ψ} h ↦ by
        apply Chu.hom_ext
        · exact congrArg
            (fun k : typePropToPropChu.obj A ⟶ typePropToPropChu.obj B ↦ k.plus) h
        · exact congrArg
            (fun k : typePropToPropChu.obj A ⟶ typePropToPropChu.obj B ↦ k.minus) h }
  full :=
    { map_surjective := fun {A B} ψ ↦ by
        refine ⟨⟨ψ.plus, ψ.minus, ?_⟩, by apply Chu.hom_ext <;> rfl⟩
        ext ⟨a, b⟩
        exact eq_iff_iff.mp (congrArg ULift.down (Chu.hom_comm_apply ψ a b)) }

/-- Pointwise Chu morphism commutativity restated as a bidirectional relation equivalence for
`PropChu.{u}`. -/
theorem propChu_hom_comm_iff {A B : PropChu.{u}} (φ : A ⟶ B) (a : A.left) (b : B.right) :
    chuRel A a (φ.minus b) ↔ chuRel B (φ.plus a) b := by
  have h := congrArg ULift.down (Chu.hom_comm_apply φ a b)
  exact eq_iff_iff.mp h

/-- Construct a Chu morphism in `PropChu.{u}` from functions `f` and `g` satisfying the
infomorphism condition `chuRel A a (g b) ↔ chuRel B (f a) b`. -/
@[expose] def mkPropChuHom {A B : PropChu.{u}} (f : A.left → B.left) (g : B.right → A.right)
    (h : ∀ a b, chuRel A a (g b) ↔ chuRel B (f a) b) : A ⟶ B :=
  Chu.mkSetHom f g fun a b ↦ ULift.ext (propext (h a b))

@[simp, grind =]
theorem mkPropChuHom_plus {A B : PropChu.{u}} (f : A.left → B.left) (g : B.right → A.right)
    (h : ∀ a b, chuRel A a (g b) ↔ chuRel B (f a) b) (a : A.left) :
    (mkPropChuHom f g h).plus a = f a := rfl

@[simp, grind =]
theorem mkPropChuHom_minus {A B : PropChu.{u}} (f : A.left → B.left) (g : B.right → A.right)
    (h : ∀ a b, chuRel A a (g b) ↔ chuRel B (f a) b) (b : B.right) :
    (mkPropChuHom f g h).minus b = g b := rfl

end PropChuContexts

/-! ### Polarity operators and poset-valued adjoint reconstruction -/

section PolarityAdjoints

variable {G M : Type*} (I : G → M → Prop)

/-- The dualized upper polarity `OrderDual.toDual ∘ upperPolar I` sends every set-supremum `sSup S`
to a least upper bound of its image in `(Set M)ᵒᵈ`. -/
theorem upperPolar_isLUB_sSup (S : Set (Set G)) :
    IsLUB ((OrderDual.toDual ∘ upperPolar I) '' S)
      ((OrderDual.toDual ∘ upperPolar I) (sSup S)) :=
  (gc_upperPolar_lowerPolar I).isLUB_l_image (isLUB_sSup S)

/-- The dualized lower polarity `OrderDual.toDual ∘ lowerPolar I` sends every set-supremum `sSup T`
to a least upper bound of its image in `(Set G)ᵒᵈ`. -/
theorem lowerPolar_isLUB_sSup (T : Set (Set M)) :
    IsLUB ((OrderDual.toDual ∘ lowerPolar I) '' T)
      ((OrderDual.toDual ∘ lowerPolar I) (sSup T)) :=
  (gc_lowerPolar_upperPolar I).isLUB_l_image (isLUB_sSup T)

/-- Reconstructing the right adjoint of `OrderDual.toDual ∘ upperPolar I` via
`Order.rightAdjointOfIsLUB` recovers `lowerPolar I ∘ OrderDual.ofDual`. -/
theorem rightAdjointOfIsLUB_upperPolar :
    Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ upperPolar I) =
      lowerPolar I ∘ OrderDual.ofDual := by
  funext t
  exact (gc_upperPolar_lowerPolar I).u_unique
    (Order.galoisConnection_rightAdjointOfIsLUB (upperPolar_isLUB_sSup I))
    (fun _ ↦ rfl) |>.symm

/-- Reconstructing the right adjoint of `OrderDual.toDual ∘ lowerPolar I` via
`Order.rightAdjointOfIsLUB` recovers `upperPolar I ∘ OrderDual.ofDual`. -/
theorem rightAdjointOfIsLUB_lowerPolar :
    Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ lowerPolar I) =
      upperPolar I ∘ OrderDual.ofDual := by
  funext s
  exact (gc_lowerPolar_upperPolar I).u_unique
    (Order.galoisConnection_rightAdjointOfIsLUB (lowerPolar_isLUB_sSup I))
    (fun _ ↦ rfl) |>.symm

/-- Dual left-adjoint reconstruction: `Order.leftAdjointOfIsGLB` applied to
`lowerPolar I ∘ OrderDual.ofDual` recovers `OrderDual.toDual ∘ upperPolar I`. -/
theorem leftAdjointOfIsGLB_lowerPolar :
    Order.leftAdjointOfIsGLB (lowerPolar I ∘ OrderDual.ofDual) =
      OrderDual.toDual ∘ upperPolar I := by
  funext s
  exact (gc_upperPolar_lowerPolar I).l_unique
    (Order.galoisConnection_leftAdjointOfIsGLB fun T ↦
      (gc_upperPolar_lowerPolar I).isGLB_u_image (isGLB_sInf T))
    (fun _ ↦ rfl) |>.symm

/-- For any `Prop`-valued Chu space `A : PropChu.{u}`, both polarity maps preserve arbitrary
suprema in the sense of `IsLUB`, their `Order.rightAdjointOfIsLUB` reconstructions coincide
identically with the opposite polarities, and `Order.galoisConnection_rightAdjointOfIsLUB`
yields the two polarity Galois connections. -/
theorem propChu_polarities_rightAdjointOfIsLUB (A : PropChu.{u}) :
    Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ upperPolar (chuRel A)) =
        lowerPolar (chuRel A) ∘ OrderDual.ofDual ∧
      Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ lowerPolar (chuRel A)) =
        upperPolar (chuRel A) ∘ OrderDual.ofDual ∧
      GaloisConnection (OrderDual.toDual ∘ upperPolar (chuRel A))
        (Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ upperPolar (chuRel A))) ∧
      GaloisConnection (OrderDual.toDual ∘ lowerPolar (chuRel A))
        (Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ lowerPolar (chuRel A))) :=
  ⟨rightAdjointOfIsLUB_upperPolar (chuRel A),
    rightAdjointOfIsLUB_lowerPolar (chuRel A),
    Order.galoisConnection_rightAdjointOfIsLUB (upperPolar_isLUB_sSup (chuRel A)),
    Order.galoisConnection_rightAdjointOfIsLUB (lowerPolar_isLUB_sSup (chuRel A))⟩

/-- Universe-0 specialization of `propChu_polarities_rightAdjointOfIsLUB` for `Chu Type Prop`. -/
theorem chuTypeProp_polarities_rightAdjointOfIsLUB (A : Chu Type Prop) :
    Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ upperPolar (chuTypePropRel A)) =
        lowerPolar (chuTypePropRel A) ∘ OrderDual.ofDual ∧
      GaloisConnection (OrderDual.toDual ∘ upperPolar (chuTypePropRel A))
        (Order.rightAdjointOfIsLUB (OrderDual.toDual ∘ upperPolar (chuTypePropRel A))) :=
  ⟨rightAdjointOfIsLUB_upperPolar (chuTypePropRel A),
    Order.galoisConnection_rightAdjointOfIsLUB (upperPolar_isLUB_sSup (chuTypePropRel A))⟩

end PolarityAdjoints

/-! ### Concept-lattice Galois connections induced by Chu morphisms -/

section ChuMorphismGalois

private lemma upperPolar_image_plus_eq {A B : PropChu.{u}} (φ : A ⟶ B)
    (c : Concept A.left A.right (chuRel A)) :
    upperPolar (chuRel B) (φ.plus '' c.extent) = φ.minus ⁻¹' c.intent := by
  ext b
  simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_preimage]
  rw [← c.upperPolar_extent]
  simp only [mem_upperPolar_iff]
  constructor
  · intro h a ha
    exact (propChu_hom_comm_iff φ a b).2 (h a ha)
  · intro h a ha
    exact (propChu_hom_comm_iff φ a b).1 (h ha)

private lemma lowerPolar_image_minus_eq {A B : PropChu.{u}} (φ : A ⟶ B)
    (d : Concept B.left B.right (chuRel B)) :
    lowerPolar (chuRel A) (φ.minus '' d.intent) = φ.plus ⁻¹' d.extent := by
  ext a
  simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_preimage]
  rw [← d.lowerPolar_intent]
  simp only [mem_lowerPolar_iff]
  constructor
  · intro h b hb
    exact (propChu_hom_comm_iff φ a b).1 (h b hb)
  · intro h b hb
    exact (propChu_hom_comm_iff φ a b).2 (h hb)

/-- For any Chu morphism `φ : A ⟶ B` in `PropChu.{u}` and any concept `d` of `B`, the preimage
`φ.plus ⁻¹' d.extent` is an extent of `A`. -/
theorem isExtent_preimage_plus {A B : PropChu.{u}} (φ : A ⟶ B)
    (d : Concept B.left B.right (chuRel B)) :
    Order.IsExtent (chuRel A) (φ.plus ⁻¹' d.extent) := by
  refine ⟨φ.minus '' d.intent, ?_⟩
  exact lowerPolar_image_minus_eq φ d

/-- For any Chu morphism `φ : A ⟶ B` in `PropChu.{u}` and any concept `c` of `A`, the preimage
`φ.minus ⁻¹' c.intent` is an intent of `B`. -/
theorem isIntent_preimage_minus {A B : PropChu.{u}} (φ : A ⟶ B)
    (c : Concept A.left A.right (chuRel A)) :
    Order.IsIntent (chuRel B) (φ.minus ⁻¹' c.intent) := by
  refine ⟨φ.plus '' c.extent, ?_⟩
  exact upperPolar_image_plus_eq φ c

/-- Left-adjoint concept-lattice map induced by a Chu morphism `φ : A ⟶ B` in `PropChu.{u}`,
sending `c` to the `B`-concept with intent `φ.minus ⁻¹' c.intent` and extent
`lowerPolar (chuRel B) (φ.minus ⁻¹' c.intent)`. -/
@[expose] def chuConceptLeft {A B : PropChu.{u}} (φ : A ⟶ B) :
    Concept A.left A.right (chuRel A) → Concept B.left B.right (chuRel B) :=
  fun c ↦ Concept.ofObjects (chuRel B) (φ.plus '' c.extent)

/-- Right-adjoint concept-lattice map induced by a Chu morphism `φ : A ⟶ B` in `PropChu.{u}`,
sending `d` to the `A`-concept with extent `φ.plus ⁻¹' d.extent` and intent
`upperPolar (chuRel A) (φ.plus ⁻¹' d.extent)`. -/
@[expose] def chuConceptRight {A B : PropChu.{u}} (φ : A ⟶ B) :
    Concept B.left B.right (chuRel B) → Concept A.left A.right (chuRel A) :=
  fun d ↦ Concept.ofAttributes (chuRel A) (φ.minus '' d.intent)

/-- Definitional formula for `chuConceptLeft`. -/
theorem chuConceptLeft_def {A B : PropChu.{u}} (φ : A ⟶ B)
    (c : Concept A.left A.right (chuRel A)) :
    chuConceptLeft φ c = Concept.ofObjects (chuRel B) (φ.plus '' c.extent) := rfl

/-- Definitional formula for `chuConceptRight`. -/
theorem chuConceptRight_def {A B : PropChu.{u}} (φ : A ⟶ B)
    (d : Concept B.left B.right (chuRel B)) :
    chuConceptRight φ d = Concept.ofAttributes (chuRel A) (φ.minus '' d.intent) := rfl

/-- The intent of `chuConceptLeft φ c` is `φ.minus ⁻¹' c.intent`. -/
@[simp, grind =]
theorem chuConceptLeft_intent {A B : PropChu.{u}} (φ : A ⟶ B)
    (c : Concept A.left A.right (chuRel A)) :
    (chuConceptLeft φ c).intent = φ.minus ⁻¹' c.intent := by
  exact upperPolar_image_plus_eq φ c

/-- The extent of `chuConceptLeft φ c` is `lowerPolar (chuRel B) (φ.minus ⁻¹' c.intent)`. -/
@[simp, grind =]
theorem chuConceptLeft_extent {A B : PropChu.{u}} (φ : A ⟶ B)
    (c : Concept A.left A.right (chuRel A)) :
    (chuConceptLeft φ c).extent = lowerPolar (chuRel B) (φ.minus ⁻¹' c.intent) := by
  rw [← (chuConceptLeft φ c).lowerPolar_intent, chuConceptLeft_intent]

/-- The extent of `chuConceptRight φ d` is `φ.plus ⁻¹' d.extent`. -/
@[simp, grind =]
theorem chuConceptRight_extent {A B : PropChu.{u}} (φ : A ⟶ B)
    (d : Concept B.left B.right (chuRel B)) :
    (chuConceptRight φ d).extent = φ.plus ⁻¹' d.extent := by
  exact lowerPolar_image_minus_eq φ d

/-- The intent of `chuConceptRight φ d` is `upperPolar (chuRel A) (φ.plus ⁻¹' d.extent)`. -/
@[simp, grind =]
theorem chuConceptRight_intent {A B : PropChu.{u}} (φ : A ⟶ B)
    (d : Concept B.left B.right (chuRel B)) :
    (chuConceptRight φ d).intent = upperPolar (chuRel A) (φ.plus ⁻¹' d.extent) := by
  rw [← (chuConceptRight φ d).upperPolar_extent, chuConceptRight_extent]

/-- Every Chu morphism `φ : A ⟶ B` induces a Galois connection
`GaloisConnection (chuConceptLeft φ) (chuConceptRight φ)` between the formal concept lattices of
`A` and `B`. -/
theorem chuMorphism_induces_conceptLattice_galoisConn {A B : PropChu.{u}} (φ : A ⟶ B) :
    GaloisConnection (chuConceptLeft φ) (chuConceptRight φ) := by
  intro c d
  change Concept.ofObjects (chuRel B) (φ.plus '' c.extent) ≤ d ↔ c ≤ chuConceptRight φ d
  rw [Concept.ofObjects_le_iff, Set.image_subset_iff, ← Concept.extent_subset_extent_iff,
    chuConceptRight_extent]

/-- `chuConceptLeft φ` is monotone. -/
theorem chuConceptLeft_monotone {A B : PropChu.{u}} (φ : A ⟶ B) :
    Monotone (chuConceptLeft φ) :=
  (chuMorphism_induces_conceptLattice_galoisConn φ).monotone_l

/-- `chuConceptRight φ` is monotone. -/
theorem chuConceptRight_monotone {A B : PropChu.{u}} (φ : A ⟶ B) :
    Monotone (chuConceptRight φ) :=
  (chuMorphism_induces_conceptLattice_galoisConn φ).monotone_u

/-- `chuConceptLeft φ` preserves all arbitrary joins (`IsLUB` and `sSup`). -/
theorem chuConceptLeft_isLUB_sSup {A B : PropChu.{u}} (φ : A ⟶ B)
    (S : Set (Concept A.left A.right (chuRel A))) :
    IsLUB (chuConceptLeft φ '' S) (chuConceptLeft φ (sSup S)) :=
  (chuMorphism_induces_conceptLattice_galoisConn φ).isLUB_l_image (isLUB_sSup S)

/-- `chuConceptLeft φ` commutes with `sSup`. -/
@[simp, grind =]
theorem chuConceptLeft_sSup {A B : PropChu.{u}} (φ : A ⟶ B)
    (S : Set (Concept A.left A.right (chuRel A))) :
    chuConceptLeft φ (sSup S) = sSup (chuConceptLeft φ '' S) := by
  rw [(chuMorphism_induces_conceptLattice_galoisConn φ).l_sSup, sSup_image]

/-- `chuConceptRight φ` preserves all arbitrary meets (`IsGLB` and `sInf`). -/
theorem chuConceptRight_isGLB_sInf {A B : PropChu.{u}} (φ : A ⟶ B)
    (S : Set (Concept B.left B.right (chuRel B))) :
    IsGLB (chuConceptRight φ '' S) (chuConceptRight φ (sInf S)) :=
  (chuMorphism_induces_conceptLattice_galoisConn φ).isGLB_u_image (isGLB_sInf S)

/-- `chuConceptRight φ` commutes with `sInf`. -/
@[simp, grind =]
theorem chuConceptRight_sInf {A B : PropChu.{u}} (φ : A ⟶ B)
    (S : Set (Concept B.left B.right (chuRel B))) :
    chuConceptRight φ (sInf S) = sInf (chuConceptRight φ '' S) := by
  rw [(chuMorphism_induces_conceptLattice_galoisConn φ).u_sInf, sInf_image]

/-- Reconstructing the right adjoint of `chuConceptLeft φ` via `Order.rightAdjointOfIsLUB`
recovers `chuConceptRight φ`. -/
theorem rightAdjointOfIsLUB_chuConceptLeft {A B : PropChu.{u}} (φ : A ⟶ B) :
    Order.rightAdjointOfIsLUB (chuConceptLeft φ) = chuConceptRight φ := by
  funext d
  exact (chuMorphism_induces_conceptLattice_galoisConn φ).u_unique
    (Order.galoisConnection_rightAdjointOfIsLUB (chuConceptLeft_isLUB_sSup φ))
    (fun _ ↦ rfl) |>.symm

/-- Reconstructing the left adjoint of `chuConceptRight φ` via `Order.leftAdjointOfIsGLB`
recovers `chuConceptLeft φ`. -/
theorem leftAdjointOfIsGLB_chuConceptRight {A B : PropChu.{u}} (φ : A ⟶ B) :
    Order.leftAdjointOfIsGLB (chuConceptRight φ) = chuConceptLeft φ := by
  funext c
  exact (chuMorphism_induces_conceptLattice_galoisConn φ).l_unique
    (Order.galoisConnection_leftAdjointOfIsGLB (chuConceptRight_isGLB_sInf φ))
    (fun _ ↦ rfl) |>.symm

/-- Functoriality at identities: `chuConceptLeft (𝟙 A)` is the identity map. -/
@[simp, grind =]
theorem chuConceptLeft_id (A : PropChu.{u}) (c : Concept A.left A.right (chuRel A)) :
    chuConceptLeft (𝟙 A) c = c := by
  apply Concept.ext'
  rw [chuConceptLeft_intent]
  rfl

/-- Functoriality at identities: `chuConceptRight (𝟙 A)` is the identity map. -/
@[simp, grind =]
theorem chuConceptRight_id (A : PropChu.{u}) (c : Concept A.left A.right (chuRel A)) :
    chuConceptRight (𝟙 A) c = c := by
  apply Concept.ext
  rw [chuConceptRight_extent]
  rfl

/-- Contravariant functoriality of `chuConceptRight` under composition of Chu morphisms. -/
theorem chuConceptRight_comp {A B D : PropChu.{u}} (φ : A ⟶ B) (ψ : B ⟶ D)
    (e : Concept D.left D.right (chuRel D)) :
    chuConceptRight (φ ≫ ψ) e = chuConceptRight φ (chuConceptRight ψ e) := by
  apply Concept.ext
  simp only [chuConceptRight_extent, Chu.comp_plus]
  rfl

/-- Covariant functoriality of `chuConceptLeft` under composition of Chu morphisms. -/
theorem chuConceptLeft_comp {A B D : PropChu.{u}} (φ : A ⟶ B) (ψ : B ⟶ D)
    (c : Concept A.left A.right (chuRel A)) :
    chuConceptLeft (φ ≫ ψ) c = chuConceptLeft ψ (chuConceptLeft φ c) := by
  have hgc : GaloisConnection (fun x ↦ chuConceptLeft ψ (chuConceptLeft φ x))
      (fun e ↦ chuConceptRight φ (chuConceptRight ψ e)) :=
    (chuMorphism_induces_conceptLattice_galoisConn φ).compose
      (chuMorphism_induces_conceptLattice_galoisConn ψ)
  have hgc' : GaloisConnection (chuConceptLeft (φ ≫ ψ))
      (fun e ↦ chuConceptRight φ (chuConceptRight ψ e)) := by
    intro x e
    rw [chuMorphism_induces_conceptLattice_galoisConn (φ ≫ ψ), chuConceptRight_comp]
  exact hgc'.l_unique hgc (fun _ ↦ rfl)

/-- Every isomorphism `e : A ≅ B` in `PropChu.{u}` induces an order isomorphism between the
concept lattices of `A` and `B`. -/
@[expose] def chuConceptOrderIsoOfIso {A B : PropChu.{u}} (e : A ≅ B) :
    Concept A.left A.right (chuRel A) ≃o Concept B.left B.right (chuRel B) where
  toFun := chuConceptLeft e.hom
  invFun := chuConceptLeft e.inv
  left_inv c := by
    rw [← chuConceptLeft_comp, e.hom_inv_id, chuConceptLeft_id]
  right_inv d := by
    rw [← chuConceptLeft_comp, e.inv_hom_id, chuConceptLeft_id]
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ chuConceptLeft_monotone e.hom h⟩
    have h' : chuConceptLeft e.inv (chuConceptLeft e.hom c₁) ≤
        chuConceptLeft e.inv (chuConceptLeft e.hom c₂) :=
      chuConceptLeft_monotone e.inv h
    rwa [← chuConceptLeft_comp, ← chuConceptLeft_comp, e.hom_inv_id,
      chuConceptLeft_id, chuConceptLeft_id] at h'

@[simp, grind =]
theorem chuConceptOrderIsoOfIso_apply {A B : PropChu.{u}} (e : A ≅ B)
    (c : Concept A.left A.right (chuRel A)) :
    chuConceptOrderIsoOfIso e c = chuConceptLeft e.hom c := rfl

@[simp, grind =]
theorem chuConceptOrderIsoOfIso_symm_apply {A B : PropChu.{u}} (e : A ≅ B)
    (d : Concept B.left B.right (chuRel B)) :
    (chuConceptOrderIsoOfIso e).symm d = chuConceptLeft e.inv d := rfl

end ChuMorphismGalois

/-! ### Clarification coincides with biextensionality and normality -/

section ClarifiedBiextensional

/-- Equivalence between `IsSeparable` and `Concept.IsObjectClarified` for any `Chu (Type u) X`
equipped with `e : X ≃ Prop`. -/
theorem isObjectClarified_chuRelOfEquiv_iff {X : Type u} (e : X ≃ Prop) (A : Chu (Type u) X) :
    Concept.IsObjectClarified (chuRelOfEquiv e A) ↔ A.IsSeparable := by
  rw [Concept.isObjectClarified_iff_forall_mem, Chu.isSeparable_iff]
  refine ⟨fun h a₁ a₂ ha ↦ h a₁ a₂ fun b ↦ ?_, fun h a₁ a₂ ha ↦ h a₁ a₂ fun b ↦ ?_⟩
  · simp only [chuRelOfEquiv_apply, ha b]
  · exact e.injective (propext (ha b))

/-- Equivalence between `IsExtensional` and `Concept.IsAttributeClarified` for any `Chu (Type u) X`
equipped with `e : X ≃ Prop`. -/
theorem isAttributeClarified_chuRelOfEquiv_iff {X : Type u} (e : X ≃ Prop) (A : Chu (Type u) X) :
    Concept.IsAttributeClarified (chuRelOfEquiv e A) ↔ A.IsExtensional := by
  rw [Concept.isAttributeClarified_iff_forall_mem, Chu.isExtensional_iff]
  refine ⟨fun h b₁ b₂ hb ↦ h b₁ b₂ fun a ↦ ?_, fun h b₁ b₂ hb ↦ h b₁ b₂ fun a ↦ ?_⟩
  · simp only [chuRelOfEquiv_apply, hb a]
  · exact e.injective (propext (hb a))

/-- Equivalence between `Concept.IsClarified` and `Chu.IsBiextensional` for any `Chu (Type u) X`
equipped with `e : X ≃ Prop`. -/
theorem isClarified_chuRelOfEquiv_iff {X : Type u} (e : X ≃ Prop) (A : Chu (Type u) X) :
    Concept.IsClarified (chuRelOfEquiv e A) ↔ A.IsBiextensional := by
  rw [Concept.isClarified_iff, Chu.isBiextensional_iff,
    isObjectClarified_chuRelOfEquiv_iff e A, isAttributeClarified_chuRelOfEquiv_iff e A]

/-- Object clarification of `chuRel A` coincides with separability of `A : PropChu.{u}`. -/
theorem isObjectClarified_chuRel_iff (A : PropChu.{u}) :
    Concept.IsObjectClarified (chuRel A) ↔ A.IsSeparable :=
  isObjectClarified_chuRelOfEquiv_iff Equiv.ulift A

/-- Attribute clarification of `chuRel A` coincides with extensionality of `A : PropChu.{u}`. -/
theorem isAttributeClarified_chuRel_iff (A : PropChu.{u}) :
    Concept.IsAttributeClarified (chuRel A) ↔ A.IsExtensional :=
  isAttributeClarified_chuRelOfEquiv_iff Equiv.ulift A

/-- **Biextensional Chu spaces coincide with clarified formal contexts**: for any `A : PropChu.{u}`,
its underlying formal context `chuRel A` is clarified (`Concept.IsClarified`) if and only if `A`
is biextensional (`Chu.IsBiextensional`, i.e. both separable and extensional). -/
theorem clarifiedContext_iff_extensionalSeparated_chu (A : PropChu.{u}) :
    Concept.IsClarified (chuRel A) ↔ A.IsBiextensional :=
  isClarified_chuRelOfEquiv_iff Equiv.ulift A

/-- Context-level formulation: a formal context `I : G → M → Prop` is clarified iff its
corresponding Chu space `chuOfContext I : PropChu.{u}` is biextensional. -/
theorem isClarified_iff_isBiextensional_chuOfContext {G M : Type u} (I : G → M → Prop) :
    Concept.IsClarified I ↔ (chuOfContext I).IsBiextensional :=
  clarifiedContext_iff_extensionalSeparated_chu (chuOfContext I)

/-- Universe-0 `Chu Type Prop` specialization of `clarifiedContext_iff_extensionalSeparated_chu`. -/
theorem clarifiedTypeProp_iff_isBiextensional (A : Chu Type Prop) :
    Concept.IsClarified (chuTypePropRel A) ↔ A.IsBiextensional :=
  isClarified_chuRelOfEquiv_iff (Equiv.refl Prop) A

/-- Every extensional Chu space `A : Chu (Type u) X` is isomorphic in `Chu (Type u) X` to the
normal Chu space `Chu.ofNormal A.left (Set.range A.curryRight)`. -/
noncomputable def isoOfNormalOfIsExtensional {X : Type u} (A : Chu (Type u) X)
    (hExt : A.IsExtensional) :
    A ≅ Chu.ofNormal A.left (Set.range A.curryRight) :=
  let e : A.right ≃ Set.range A.curryRight := Equiv.ofBijective
    (fun b ↦ ⟨A.curryRight b, ⟨b, rfl⟩⟩)
    ⟨fun b₁ b₂ h ↦
      (Chu.isExtensional_iff A).mp hExt b₁ b₂ (congr_fun (congrArg Subtype.val h)),
     fun ⟨f, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩
  { hom := Chu.mkSetHom id (fun g ↦ e.symm g) fun a g ↦ by
      have hsub : (e (e.symm g)).1 = g.1 := congrArg Subtype.val (e.apply_symm_apply g)
      have happ := congr_fun hsub a
      exact happ
    inv := Chu.mkSetHom id (fun b ↦ e b) fun _ _ ↦ rfl
    hom_inv_id := by
      apply Chu.hom_ext
      · rfl
      · ext b
        exact e.symm_apply_apply b
    inv_hom_id := by
      apply Chu.hom_ext
      · rfl
      · ext g
        exact e.apply_symm_apply g }

/-- A Chu space `A : Chu (Type u) X` is extensional if and only if it is isomorphic in
`Chu (Type u) X` to some normal Chu space `Chu.ofNormal A.left B`. -/
theorem isExtensional_iff_nonempty_iso_ofNormal {X : Type u} (A : Chu (Type u) X) :
    A.IsExtensional ↔ ∃ B : Set (A.left → X), Nonempty (A ≅ Chu.ofNormal A.left B) := by
  constructor
  · intro hExt
    exact ⟨Set.range A.curryRight, ⟨isoOfNormalOfIsExtensional A hExt⟩⟩
  · rintro ⟨B, ⟨e⟩⟩
    rw [Chu.isExtensional_iff]
    intro b₁ b₂ hb
    have hnorm : (Chu.ofNormal A.left B).curryRight (e.inv.minus b₁) =
        (Chu.ofNormal A.left B).curryRight (e.inv.minus b₂) := by
      funext a
      rw [Chu.curryRight_apply, Chu.curryRight_apply,
        Chu.hom_comm_apply e.inv a b₁, Chu.hom_comm_apply e.inv a b₂]
      exact hb (e.inv.plus a)
    have hmin : e.inv.minus b₁ = e.inv.minus b₂ :=
      (Chu.isExtensional_iff _).mp (Chu.isExtensional_ofNormal A.left B) _ _
        (congr_fun hnorm)
    have hmin' := congrArg e.hom.minus hmin
    have hb1 : e.hom.minus (e.inv.minus b₁) = b₁ :=
      congr_fun (congrArg (fun k : A ⟶ A ↦ (k.minus : A.right → A.right)) e.hom_inv_id) b₁
    have hb2 : e.hom.minus (e.inv.minus b₂) = b₂ :=
      congr_fun (congrArg (fun k : A ⟶ A ↦ (k.minus : A.right → A.right)) e.hom_inv_id) b₂
    rw [hb1, hb2] at hmin'
    exact hmin'

end ClarifiedBiextensional

/-! ### Clarification quotient and concept-lattice `OrderIso` -/

section ClarificationQuotient

section ContextQuotient

variable {G M : Type*} (I : G → M → Prop)

/-- Object clarification equivalence relation on `G`: two objects are equivalent iff they have the
same attribute row in `I`. -/
@[expose] def objClarifySetoid : Setoid G where
  r g₁ g₂ := ∀ m : M, I g₁ m ↔ I g₂ m
  iseqv :=
    { refl := fun _ _ ↦ Iff.rfl
      symm := fun h m ↦ (h m).symm
      trans := fun h₁₂ h₂₃ m ↦ (h₁₂ m).trans (h₂₃ m) }

/-- Attribute clarification equivalence relation on `M`: two attributes are equivalent iff they
have the same object column in `I`. -/
@[expose] def attrClarifySetoid : Setoid M where
  r m₁ m₂ := ∀ g : G, I g m₁ ↔ I g m₂
  iseqv :=
    { refl := fun _ _ ↦ Iff.rfl
      symm := fun h g ↦ (h g).symm
      trans := fun h₁₂ h₂₃ g ↦ (h₁₂ g).trans (h₂₃ g) }

/-- Characterization of `objClarifySetoid I`. -/
theorem objClarifySetoid_iff (g₁ g₂ : G) :
    (objClarifySetoid I).r g₁ g₂ ↔ ∀ m : M, I g₁ m ↔ I g₂ m := Iff.rfl

/-- Characterization of `attrClarifySetoid I`. -/
theorem attrClarifySetoid_iff (m₁ m₂ : M) :
    (attrClarifySetoid I).r m₁ m₂ ↔ ∀ g : G, I g m₁ ↔ I g m₂ := Iff.rfl

/-- Equivalence in `objClarifySetoid I` in terms of singleton upper polars. -/
theorem objClarifySetoid_iff_upperPolar (g₁ g₂ : G) :
    (objClarifySetoid I).r g₁ g₂ ↔ upperPolar I {g₁} = upperPolar I {g₂} := by
  constructor
  · intro h
    ext m
    simpa only [mem_upperPolar_singleton] using h m
  · intro h m
    simpa only [mem_upperPolar_singleton] using eq_iff_iff.mp (congrArg (fun s ↦ m ∈ s) h)

/-- Equivalence in `attrClarifySetoid I` in terms of singleton lower polars. -/
theorem attrClarifySetoid_iff_lowerPolar (m₁ m₂ : M) :
    (attrClarifySetoid I).r m₁ m₂ ↔ lowerPolar I {m₁} = lowerPolar I {m₂} := by
  constructor
  · intro h
    ext g
    simpa only [mem_lowerPolar_singleton] using h g
  · intro h g
    simpa only [mem_lowerPolar_singleton] using eq_iff_iff.mp (congrArg (fun s ↦ g ∈ s) h)

/-- The clarified incidence relation on
`Quotient (objClarifySetoid I) → Quotient (attrClarifySetoid I) → Prop`. -/
@[expose] def clarifiedRel :
    Quotient (objClarifySetoid I) → Quotient (attrClarifySetoid I) → Prop :=
  Quotient.lift₂ I fun _ m₁ g₂ _ hg hm ↦ propext ((hg m₁).trans (hm g₂))

/-- Reduction of `clarifiedRel I` on quotient representatives. -/
@[simp, grind =]
theorem clarifiedRel_mk (g : G) (m : M) :
    clarifiedRel I (Quotient.mk (objClarifySetoid I) g) (Quotient.mk (attrClarifySetoid I) m) ↔
      I g m :=
  Iff.rfl

/-- The quotient context `clarifiedRel I` is always clarified (`Concept.IsClarified`). -/
theorem isClarified_clarifiedRel : Concept.IsClarified (clarifiedRel I) := by
  refine ⟨?_, ?_⟩
  · rw [Concept.isObjectClarified_iff_forall_mem]
    refine Quotient.ind₂ fun g₁ g₂ h ↦ Quotient.sound fun m ↦ ?_
    simpa only [clarifiedRel_mk] using h (Quotient.mk (attrClarifySetoid I) m)
  · rw [Concept.isAttributeClarified_iff_forall_mem]
    refine Quotient.ind₂ fun m₁ m₂ h ↦ Quotient.sound fun g ↦ ?_
    simpa only [clarifiedRel_mk] using h (Quotient.mk (objClarifySetoid I) g)

private lemma intent_saturated {c : Concept G M I} {m₁ m₂ : M}
    (hm : (attrClarifySetoid I).r m₁ m₂) (hm₁ : m₁ ∈ c.intent) : m₂ ∈ c.intent := by
  rw [← c.upperPolar_extent] at hm₁ ⊢
  intro g hg
  exact (hm g).1 (hm₁ hg)

/-- Clarification of any formal context `I : G → M → Prop` preserves the concept lattice up to a
canonical `OrderIso`. -/
@[expose] def clarificationContextOrderIso :
    Concept G M I ≃o
      Concept (Quotient (objClarifySetoid I)) (Quotient (attrClarifySetoid I))
        (clarifiedRel I) where
  toFun c :=
    { extent := Quotient.mk (objClarifySetoid I) '' c.extent
      intent := Quotient.mk (attrClarifySetoid I) '' c.intent
      upperPolar_extent := by
        ext q
        induction q using Quotient.ind with
        | _ m =>
          simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, clarifiedRel_mk]
          constructor
          · intro h
            refine ⟨m, ?_, rfl⟩
            rw [← c.upperPolar_extent]
            exact fun g hg ↦ h g hg
          · rintro ⟨m₁, hm₁, hq⟩ g hg
            exact (Quotient.exact hq g).1 (c.rel_extent_intent hg hm₁)
      lowerPolar_intent := by
        ext q
        induction q using Quotient.ind with
        | _ g =>
          simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, clarifiedRel_mk]
          constructor
          · intro h
            refine ⟨g, ?_, rfl⟩
            rw [← c.lowerPolar_intent]
            exact fun m hm ↦ h m hm
          · rintro ⟨g₁, hg₁, hq⟩ m hm
            exact (Quotient.exact hq m).1 (c.rel_extent_intent hg₁ hm) }
  invFun d :=
    { extent := Quotient.mk (objClarifySetoid I) ⁻¹' d.extent
      intent := Quotient.mk (attrClarifySetoid I) ⁻¹' d.intent
      upperPolar_extent := by
        ext m
        simp only [mem_upperPolar_iff, Set.mem_preimage]
        rw [← d.upperPolar_extent]
        simp only [mem_upperPolar_iff]
        constructor
        · intro h q hq
          induction q using Quotient.ind with
          | _ g => exact (clarifiedRel_mk I g m).2 (h hq)
        · intro h g hg
          exact (clarifiedRel_mk I g m).1 (h hg)
      lowerPolar_intent := by
        ext g
        simp only [mem_lowerPolar_iff, Set.mem_preimage]
        rw [← d.lowerPolar_intent]
        simp only [mem_lowerPolar_iff]
        constructor
        · intro h q hq
          induction q using Quotient.ind with
          | _ m => exact (clarifiedRel_mk I g m).2 (h hq)
        · intro h m hm
          exact (clarifiedRel_mk I g m).1 (h hm) }
  left_inv c := by
    apply Concept.ext
    ext g
    refine ⟨fun ⟨g₁, hg₁, hq⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    rw [← c.lowerPolar_intent] at hg₁ ⊢
    intro m hm
    exact (Quotient.exact hq m).1 (hg₁ hm)
  right_inv d := by
    apply Concept.ext
    exact Set.image_preimage_eq _ Quotient.mk_surjective
  map_rel_iff' {c₁ c₂} := by
    change Quotient.mk (objClarifySetoid I) '' c₁.extent ⊆
        Quotient.mk (objClarifySetoid I) '' c₂.extent ↔
      c₁.extent ⊆ c₂.extent
    constructor
    · intro h g hg
      have hmem : Quotient.mk (objClarifySetoid I) g ∈
          Quotient.mk (objClarifySetoid I) '' c₂.extent := h ⟨g, hg, rfl⟩
      rcases hmem with ⟨g₂, hg₂, hq⟩
      rw [← c₂.lowerPolar_intent] at hg₂ ⊢
      intro m hm
      exact (Quotient.exact hq m).1 (hg₂ hm)
    · intro h
      exact Set.image_mono h

/-- Extent of `clarificationContextOrderIso I c`. -/
@[simp, grind =]
theorem clarificationContextOrderIso_apply_extent (c : Concept G M I) :
    (clarificationContextOrderIso I c).extent =
      Quotient.mk (objClarifySetoid I) '' c.extent := rfl

/-- Intent of `clarificationContextOrderIso I c`. -/
@[simp, grind =]
theorem clarificationContextOrderIso_apply_intent (c : Concept G M I) :
    (clarificationContextOrderIso I c).intent =
      Quotient.mk (attrClarifySetoid I) '' c.intent := rfl

/-- Extent of `(clarificationContextOrderIso I).symm d`. -/
@[simp, grind =]
theorem clarificationContextOrderIso_symm_apply_extent
    (d : Concept (Quotient (objClarifySetoid I)) (Quotient (attrClarifySetoid I))
      (clarifiedRel I)) :
    ((clarificationContextOrderIso I).symm d).extent =
      Quotient.mk (objClarifySetoid I) ⁻¹' d.extent := rfl

/-- Intent of `(clarificationContextOrderIso I).symm d`. -/
@[simp, grind =]
theorem clarificationContextOrderIso_symm_apply_intent
    (d : Concept (Quotient (objClarifySetoid I)) (Quotient (attrClarifySetoid I))
      (clarifiedRel I)) :
    ((clarificationContextOrderIso I).symm d).intent =
      Quotient.mk (attrClarifySetoid I) ⁻¹' d.intent := rfl

end ContextQuotient

/-- The clarification quotient of a `Prop`-valued Chu space `A : PropChu.{u}`, formed by
identifying objects with equal attribute rows and attributes with equal object columns. -/
@[expose] def chuClarificationQuotient (A : PropChu.{u}) : PropChu.{u} :=
  chuOfContext (clarifiedRel (chuRel A))

/-- Definitional unfolding of `chuClarificationQuotient`. -/
theorem chuClarificationQuotient_def (A : PropChu.{u}) :
    chuClarificationQuotient A = chuOfContext (clarifiedRel (chuRel A)) := rfl

/-- The left type of `chuClarificationQuotient A` is `Quotient (objClarifySetoid (chuRel A))`. -/
@[simp, grind =]
theorem chuClarificationQuotient_left (A : PropChu.{u}) :
    (chuClarificationQuotient A).left = Quotient (objClarifySetoid (chuRel A)) := rfl

/-- The right type of `chuClarificationQuotient A` is `Quotient (attrClarifySetoid (chuRel A))`. -/
@[simp, grind =]
theorem chuClarificationQuotient_right (A : PropChu.{u}) :
    (chuClarificationQuotient A).right = Quotient (attrClarifySetoid (chuRel A)) := rfl

/-- The formal context relation of `chuClarificationQuotient A` is `clarifiedRel (chuRel A)`. -/
@[simp, grind =]
theorem chuRel_chuClarificationQuotient (A : PropChu.{u}) :
    chuRel (chuClarificationQuotient A) = clarifiedRel (chuRel A) := rfl

/-- The clarification quotient `chuClarificationQuotient A` is always clarified and
biextensional. -/
theorem isBiextensional_chuClarificationQuotient (A : PropChu.{u}) :
    (chuClarificationQuotient A).IsBiextensional := by
  rw [← clarifiedContext_iff_extensionalSeparated_chu, chuRel_chuClarificationQuotient]
  exact isClarified_clarifiedRel (chuRel A)

/-- Canonical `OrderIso` from the formal concept lattice of `A : PropChu.{u}` to the formal
concept lattice of its clarification quotient `chuClarificationQuotient A`. -/
@[expose] def chuClarificationQuotientOrderIso (A : PropChu.{u}) :
    Concept A.left A.right (chuRel A) ≃o
      Concept (chuClarificationQuotient A).left (chuClarificationQuotient A).right
        (chuRel (chuClarificationQuotient A)) :=
  clarificationContextOrderIso (chuRel A)

/-- Definitional unfolding of `chuClarificationQuotientOrderIso`. -/
theorem chuClarificationQuotientOrderIso_def (A : PropChu.{u}) :
    chuClarificationQuotientOrderIso A =
      clarificationContextOrderIso (chuRel A) := rfl

/-- Canonical quotient projection Chu morphism `A ⟶ chuClarificationQuotient A` using
`Quotient.mk` on objects and `Quotient.out` on attribute equivalence classes. -/
@[expose] noncomputable def chuClarificationQuotientProj (A : PropChu.{u}) :
    A ⟶ chuClarificationQuotient A :=
  mkPropChuHom
    (Quotient.mk (objClarifySetoid (chuRel A)))
    Quotient.out
    fun a q ↦ by
      rw [chuRel_chuClarificationQuotient]
      conv_rhs => rw [← Quotient.out_eq q]
      exact (clarifiedRel_mk (chuRel A) a (Quotient.out q)).symm

/-- Canonical section Chu morphism `chuClarificationQuotient A ⟶ A` using `Quotient.out` on
object equivalence classes and `Quotient.mk` on attributes. -/
@[expose] noncomputable def chuClarificationQuotientSect (A : PropChu.{u}) :
    chuClarificationQuotient A ⟶ A :=
  mkPropChuHom
    Quotient.out
    (Quotient.mk (attrClarifySetoid (chuRel A)))
    fun q b ↦ by
      rw [chuRel_chuClarificationQuotient]
      conv_lhs => rw [← Quotient.out_eq q]
      exact clarifiedRel_mk (chuRel A) (Quotient.out q) b

/-- The Galois left adjoint induced by `chuClarificationQuotientProj A` coincides identically
with `chuClarificationQuotientOrderIso A`. -/
theorem chuConceptLeft_chuClarificationQuotientProj_eq (A : PropChu.{u})
    (c : Concept A.left A.right (chuRel A)) :
    chuConceptLeft (chuClarificationQuotientProj A) c =
      chuClarificationQuotientOrderIso A c := by
  apply Concept.ext'
  change (chuConceptLeft (chuClarificationQuotientProj A) c).intent =
    (clarificationContextOrderIso (chuRel A) c).intent
  rw [chuConceptLeft_intent, clarificationContextOrderIso_apply_intent]
  ext q
  induction q using Quotient.ind with
  | _ m =>
    have hrep : (attrClarifySetoid (chuRel A)).r
        (Quotient.mk (attrClarifySetoid (chuRel A)) m).out m :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (attrClarifySetoid (chuRel A)) m))
    constructor
    · intro h
      change Quotient.out (Quotient.mk (attrClarifySetoid (chuRel A)) m) ∈ c.intent at h
      exact ⟨m, intent_saturated (chuRel A) hrep h, rfl⟩
    · rintro ⟨m₁, hm₁, hq⟩
      change Quotient.out (Quotient.mk (attrClarifySetoid (chuRel A)) m) ∈ c.intent
      exact intent_saturated (chuRel A)
        (fun g ↦ (Quotient.exact hq g).trans (hrep g).symm) hm₁

/-- **Clarification preserves concept lattices**: for any `A : PropChu.{u}`, there is a canonical
order isomorphism `e : Concept A.left A.right (chuRel A) ≃o Concept ...` onto the concept lattice
of its biextensional clarification quotient `chuClarificationQuotient A`, mapping extents and
intents by quotient images and agreeing with `chuConceptLeft (chuClarificationQuotientProj A)`. -/
theorem chuClarificationQuotient_conceptLattice_orderIso (A : PropChu.{u}) :
    ∃ e : Concept A.left A.right (chuRel A) ≃o
        Concept (chuClarificationQuotient A).left (chuClarificationQuotient A).right
          (chuRel (chuClarificationQuotient A)),
      (∀ c, e c = chuConceptLeft (chuClarificationQuotientProj A) c) ∧
        (∀ c, (e c).extent = Quotient.mk (objClarifySetoid (chuRel A)) '' c.extent) ∧
        (∀ c, (e c).intent = Quotient.mk (attrClarifySetoid (chuRel A)) '' c.intent) :=
  ⟨chuClarificationQuotientOrderIso A,
    fun c ↦ (chuConceptLeft_chuClarificationQuotientProj_eq A c).symm,
    fun c ↦ by
      change (clarificationContextOrderIso (chuRel A) c).extent = _
      exact clarificationContextOrderIso_apply_extent (chuRel A) c,
    fun c ↦ by
      change (clarificationContextOrderIso (chuRel A) c).intent = _
      exact clarificationContextOrderIso_apply_intent (chuRel A) c⟩

end ClarificationQuotient

/-! ### Non-degenerate positive and negative witnesses -/

section Witnesses

/-- Positive witness: the equality context `(· = · : Fin 2 → Fin 2 → Prop)` yields a clarified,
biextensional Chu space in `PropChu.{0}`. -/
theorem propChu_fin2_eq_biextensional_clarified :
    (chuOfContext (fun a b : Fin 2 ↦ a = b)).IsBiextensional ∧
      Concept.IsClarified (chuRel (chuOfContext (fun a b : Fin 2 ↦ a = b))) := by
  have hcl : Concept.IsClarified (chuRel (chuOfContext (fun a b : Fin 2 ↦ a = b))) :=
    Concept.isClarified_fin2_eq
  exact ⟨(clarifiedContext_iff_extensionalSeparated_chu _).mp hcl, hcl⟩

/-- Negative witness: the constant full context `fun (_ _ : Fin 2) ↦ True` yields a `PropChu`
space that fails biextensionality and clarification, yet its clarification quotient is
biextensional with a subsingleton concept lattice. -/
theorem propChu_fin2_const_not_biextensional :
    ¬ (chuOfContext (fun _ _ : Fin 2 ↦ True)).IsBiextensional ∧
      (chuClarificationQuotient (chuOfContext (fun _ _ : Fin 2 ↦ True))).IsBiextensional ∧
      Subsingleton (Concept
        (chuClarificationQuotient (chuOfContext (fun _ _ : Fin 2 ↦ True))).left
        (chuClarificationQuotient (chuOfContext (fun _ _ : Fin 2 ↦ True))).right
        (chuRel (chuClarificationQuotient (chuOfContext (fun _ _ : Fin 2 ↦ True))))) := by
  let A : PropChu.{0} := chuOfContext (fun _ _ : Fin 2 ↦ True)
  have hnot : ¬ A.IsBiextensional := by
    rw [← clarifiedContext_iff_extensionalSeparated_chu]
    exact Concept.not_isClarified_fin2_const
  have hbi : (chuClarificationQuotient A).IsBiextensional :=
    isBiextensional_chuClarificationQuotient A
  have hsub : Subsingleton (Concept (chuClarificationQuotient A).left
      (chuClarificationQuotient A).right (chuRel (chuClarificationQuotient A))) := by
    have h0 : Subsingleton (Concept A.left A.right (chuRel A)) :=
      Concept.subsingleton_of_forall_rel fun _ _ ↦ trivial
    let e := chuClarificationQuotientOrderIso A
    exact ⟨fun c₁ c₂ ↦ by
      rw [← e.apply_symm_apply c₁, ← e.apply_symm_apply c₂]
      congr 1
      exact Subsingleton.elim _ _⟩
  exact ⟨hnot, hbi, hsub⟩

/-- Non-trivial Galois connection witness: the order-preserving surjection `f : Fin 3 → Fin 2`
sending `0, 1 ↦ 0` and `2 ↦ 1`, paired with its right adjoint `g : Fin 2 → Fin 3` sending `0 ↦ 1`
and `1 ↦ 2`, forms a Chu morphism `φ : (Fin 3, Fin 3, ≤) ⟶ (Fin 2, Fin 2, ≤)` whose induced
concept-lattice Galois left adjoint `chuConceptLeft φ` is neither constant nor injective (mapping
`ofObject 0` and `ofObject 1` to the same concept while strictly separating them from
`ofObject 2`). -/
private theorem propChu_fin3_to_fin2_morphism_galois_witness :
    ∃ φ : chuOfContext (fun a b : Fin 3 ↦ a ≤ b) ⟶
        chuOfContext (fun a b : Fin 2 ↦ a ≤ b),
      GaloisConnection (chuConceptLeft φ) (chuConceptRight φ) ∧
        chuConceptLeft φ (ofObject (fun a b : Fin 3 ↦ a ≤ b) 0) =
          chuConceptLeft φ (ofObject (fun a b : Fin 3 ↦ a ≤ b) 1) ∧
        chuConceptLeft φ (ofObject (fun a b : Fin 3 ↦ a ≤ b) 1) <
          chuConceptLeft φ (ofObject (fun a b : Fin 3 ↦ a ≤ b) 2) ∧
        ofObject (fun a b : Fin 3 ↦ a ≤ b) 0 ≠
          ofObject (fun a b : Fin 3 ↦ a ≤ b) 1 := by
  let f : Fin 3 → Fin 2 := fun x ↦ if x ≤ 1 then 0 else 1
  let g : Fin 2 → Fin 3 := fun y ↦ if y = 0 then 1 else 2
  let φ : chuOfContext (fun a b : Fin 3 ↦ a ≤ b) ⟶
      chuOfContext (fun a b : Fin 2 ↦ a ≤ b) :=
    mkPropChuHom f g fun (a : Fin 3) (b : Fin 2) ↦ by
      change a ≤ g b ↔ f a ≤ b
      fin_cases a <;> fin_cases b <;> decide
  let c0 : Concept (chuOfContext (fun a b : Fin 3 ↦ a ≤ b)).left
      (chuOfContext (fun a b : Fin 3 ↦ a ≤ b)).right
      (chuRel (chuOfContext (fun a b : Fin 3 ↦ a ≤ b))) :=
    ofObject (fun a b : Fin 3 ↦ a ≤ b) 0
  let c1 : Concept (chuOfContext (fun a b : Fin 3 ↦ a ≤ b)).left
      (chuOfContext (fun a b : Fin 3 ↦ a ≤ b)).right
      (chuRel (chuOfContext (fun a b : Fin 3 ↦ a ≤ b))) :=
    ofObject (fun a b : Fin 3 ↦ a ≤ b) 1
  let c2 : Concept (chuOfContext (fun a b : Fin 3 ↦ a ≤ b)).left
      (chuOfContext (fun a b : Fin 3 ↦ a ≤ b)).right
      (chuRel (chuOfContext (fun a b : Fin 3 ↦ a ≤ b))) :=
    ofObject (fun a b : Fin 3 ↦ a ≤ b) 2
  refine ⟨φ, chuMorphism_induces_conceptLattice_galoisConn φ, ?_, ?_, ?_⟩
  · apply Concept.ext'
    change (chuConceptLeft φ c0).intent = (chuConceptLeft φ c1).intent
    rw [chuConceptLeft_intent, chuConceptLeft_intent]
    ext m
    dsimp only [chuOfContext] at m
    change (∀ ⦃a : Fin 3⦄, a ∈ ({0} : Set (Fin 3)) → a ≤ g m) ↔
      (∀ ⦃a : Fin 3⦄, a ∈ ({1} : Set (Fin 3)) → a ≤ g m)
    simp only [Set.mem_singleton_iff, forall_eq]
    have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    rcases hm with rfl | rfl <;> decide
  · change chuConceptLeft φ c1 < chuConceptLeft φ c2
    rw [← Concept.extent_ssubset_extent_iff]
    refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · have h12 : c1 ≤ c2 := by
        have h12' : ofObject (fun a b : Fin 3 ↦ a ≤ b) 1 ≤
            ofObject (fun a b : Fin 3 ↦ a ≤ b) 2 := by
          rw [Concept.ofObjects_le_iff, Set.singleton_subset_iff, Concept.extent_ofObjects,
            mem_lowerPolar_iff]
          intro b hb
          change ∀ ⦃a : Fin 3⦄, a ∈ ({2} : Set (Fin 3)) → a ≤ b at hb
          simp only [Set.mem_singleton_iff, forall_eq] at hb
          exact le_trans (by decide : (1 : Fin 3) ≤ 2) hb
        exact h12'
      exact (chuConceptLeft_monotone φ h12) hx
    · let one2 : (chuOfContext (fun a b : Fin 2 ↦ a ≤ b)).left := (1 : Fin 2)
      let zero2 : (chuOfContext (fun a b : Fin 2 ↦ a ≤ b)).right := (0 : Fin 2)
      have h1in : one2 ∈ (chuConceptLeft φ c2).extent := by
        rw [chuConceptLeft_extent, mem_lowerPolar_iff]
        intro m hm
        dsimp only [chuOfContext] at m
        change ∀ ⦃a : Fin 3⦄, a ∈ ({2} : Set (Fin 3)) → a ≤ g m at hm
        simp only [Set.mem_singleton_iff, forall_eq] at hm
        change (1 : Fin 2) ≤ m
        have hm' : m = 0 ∨ m = 1 := by fin_cases m <;> simp
        rcases hm' with rfl | rfl
        · exact absurd hm (by decide)
        · exact le_rfl
      have h1in' := hsub h1in
      rw [chuConceptLeft_extent, mem_lowerPolar_iff] at h1in'
      have hm0 : zero2 ∈ φ.minus ⁻¹' c1.intent := by
        change ∀ ⦃a : Fin 3⦄, a ∈ ({1} : Set (Fin 3)) → a ≤ g 0
        simp only [Set.mem_singleton_iff, forall_eq]
        decide
      have hbad : (1 : Fin 2) ≤ (0 : Fin 2) := h1in' hm0
      exact absurd hbad (by decide)
  · intro heq
    have h0in : (0 : Fin 3) ∈ (ofObject (fun a b : Fin 3 ↦ a ≤ b) 0).intent := by
      simp only [Concept.intent_ofObjects, mem_upperPolar_singleton]
      decide
    rw [heq] at h0in
    simp only [Concept.intent_ofObjects, mem_upperPolar_singleton] at h0in
    exact (by decide : ¬ (1 : Fin 3) ≤ 0) h0in

end Witnesses

end PaperLib.CategoryTheory.ChuConceptAdjointInterop
