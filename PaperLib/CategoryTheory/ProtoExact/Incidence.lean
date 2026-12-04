module

public import PaperLib.CategoryTheory.ProtoExact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.UpperLower.Basic

/-!
# Incidence Categories of Poset Families

This module develops the theory of incidence categories associated with families of partially
ordered sets closed under admissible poset isomorphisms, finite disjoint unions, and convex
subposets.

## Main declarations

* `CategoryTheory.IncidencePosetFamily`: a family of posets equipped with an empty poset, binary
  disjoint unions, convex subposets, and a distinguished groupoid of poset isomorphisms closed
  under disjoint unions, restrictions to convex subposets, and canonical structural isomorphisms.
* `CategoryTheory.IncidencePosetFamily.ofFull`,
  `CategoryTheory.IncidencePosetFamily.finitePosets`: constructor for full poset families (where
  all order isomorphisms are admissible) and the canonical family of finite posets.
* `CategoryTheory.IncidenceCategory`: the incidence category of a poset family, whose morphisms
  `P ⟶ Q` consist of a down-set `domIdeal ⊆ P`, a down-set `imgIdeal ⊆ Q`, and an admissible
  order isomorphism `(domIdealᶜ : Set P) ≃o imgIdeal`, equipped with its `Category`,
  `HasZeroMorphisms`, and `HasZeroObject` instances and order-isomorphism lifting `isoOfOrderIso`.

## References

* Matt Szczęsny, *Incidence categories*, J. Pure Appl. Algebra **215** (2011), no. 4, 503–509.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject

universe u v

/-! ### Order and subposet helper constructions -/

section OrderHelpers

/-- Canonical order isomorphism `(α ⊕ β) ≃o β` when `α` is empty. -/
@[simps! apply]
def emptySumOrderIso (α β : Type*) [LE α] [LE β] [IsEmpty α] : (α ⊕ β) ≃o β where
  toEquiv := Equiv.emptySum α β
  map_rel_iff' := by
    rintro (a | b₁) (a' | b₂)
    · exact isEmptyElim a
    · exact isEmptyElim a
    · exact isEmptyElim a'
    · simp

/-- Canonical order isomorphism `(α ⊕ β) ≃o α` when `β` is empty. -/
@[simps! apply]
def sumEmptyOrderIso (α β : Type*) [LE α] [LE β] [IsEmpty β] : (α ⊕ β) ≃o α where
  toEquiv := Equiv.sumEmpty α β
  map_rel_iff' := by
    rintro (a₁ | b) (a₂ | b')
    · simp
    · exact isEmptyElim b'
    · exact isEmptyElim b
    · exact isEmptyElim b

/-- Canonical order isomorphism `S ≃o (f '' S)` induced by an order isomorphism `f : α ≃o β`. -/
def imageOrderIso {α β : Type*} [LE α] [LE β] (f : α ≃o β) (S : Set α) : S ≃o (f '' S) where
  toFun x := ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  invFun y := ⟨f.symm y.1, by obtain ⟨x, hx, hfx⟩ := y.2; rw [← hfx, f.symm_apply_apply]; exact hx⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_rel_iff' := f.map_rel_iff

@[simp]
theorem coe_imageOrderIso_apply {α β : Type*} [LE α] [LE β] (f : α ≃o β) (S : Set α)
    (x : S) : ((imageOrderIso f S x : f '' S) : β) = f x.1 := rfl

/-- Image of an order-connected set under an order isomorphism is order-connected. -/
theorem ordConnected_image_orderIso {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β)
    {S : Set α} (hS : S.OrdConnected) : (f '' S).OrdConnected := by
  rw [f.image_eq_preimage_symm]
  exact hS.preimage_mono f.symm.monotone

/-- Preimage of an order-connected set under the composition of an order isomorphism and subtype
inclusion is order-connected. -/
theorem ordConnected_preimage_sub {α β : Type*} [Preorder α] [Preorder β] {T : Set α}
    (e : β ≃o T) {S : Set α} (hS : S.OrdConnected) :
    ((fun u : β => (e u : α)) ⁻¹' S : Set β).OrdConnected :=
  hS.preimage_mono (fun _ _ hab => e.monotone hab)

/-- Canonical order isomorphism between the preimage of `S ⊆ T` under `e : β ≃o T` and `S`. -/
def subPreimageOrderIso {α β : Type*} [Preorder α] [Preorder β] {S T : Set α} (hST : S ⊆ T)
    (e : β ≃o T) : ((fun u : β => (e u : α)) ⁻¹' S : Set β) ≃o S where
  toFun x := ⟨(e x.1 : α), x.2⟩
  invFun y := ⟨e.symm ⟨y.1, hST y.2⟩, by simp [Set.mem_preimage]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_rel_iff' {x₁ x₂} := by
    change (e x₁.1 : α) ≤ (e x₂.1 : α) ↔ x₁.1 ≤ x₂.1
    exact e.map_rel_iff

@[simp]
theorem coe_subPreimageOrderIso_apply {α β : Type*} [Preorder α] [Preorder β]
    {S T : Set α} (hST : S ⊆ T) (e : β ≃o T)
    (x : ((fun u : β => (e u : α)) ⁻¹' S : Set β)) :
    ((subPreimageOrderIso hST e x : S) : α) = (e x.1 : α) := rfl

@[simp]
theorem coe_subPreimageOrderIso_symm_apply {α β : Type*} [Preorder α] [Preorder β]
    {S T : Set α} (hST : S ⊆ T) (e : β ≃o T) (y : S) :
    ((subPreimageOrderIso hST e).symm y : β) = e.symm ⟨y.1, hST y.2⟩ := rfl

/-- Disjoint union of two order-connected subsets in a sum poset is order-connected. -/
theorem ordConnected_sum_image {α₁ α₂ : Type*} [Preorder α₁] [Preorder α₂]
    {S₁ : Set α₁} {S₂ : Set α₂} (h₁ : S₁.OrdConnected) (h₂ : S₂.OrdConnected) :
    (Sum.inl '' S₁ ∪ Sum.inr '' S₂ : Set (α₁ ⊕ α₂)).OrdConnected := by
  refine ⟨?_⟩
  rintro (x₁ | x₂) hx (y₁ | y₂) hy (z₁ | z₂) hz
  · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false] at hx hy
    exact Or.inl ⟨z₁, h₁.out hx hy ⟨by simpa using hz.1, by simpa using hz.2⟩, rfl⟩
  · simp at hz
  · simp at hz
  · simp at hz
  · simp at hz
  · simp at hz
  · simp at hz
  · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, false_or] at hx hy
    exact Or.inr ⟨z₂, h₂.out hx hy ⟨by simpa using hz.1, by simpa using hz.2⟩, rfl⟩

/-- Helper inverse map for `sumSubOrderIso`. -/
def sumSubInvAux {α₁ α₂ : Type*} (S₁ : Set α₁) (S₂ : Set α₂) :
    ∀ s : α₁ ⊕ α₂, s ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂ → S₁ ⊕ S₂
  | .inl a, h => .inl ⟨a, by simpa using h⟩
  | .inr b, h => .inr ⟨b, by simpa using h⟩

theorem sumSubInvAux_eq_inl {α₁ α₂ : Type*} (S₁ : Set α₁) (S₂ : Set α₂)
    {s : α₁ ⊕ α₂} (hs : s ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂) (a : α₁) (ha : s = .inl a) :
    sumSubInvAux S₁ S₂ s hs = .inl ⟨a, by subst ha; simpa using hs⟩ := by subst ha; rfl

theorem sumSubInvAux_eq_inr {α₁ α₂ : Type*} (S₁ : Set α₁) (S₂ : Set α₂)
    {s : α₁ ⊕ α₂} (hs : s ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂) (b : α₂) (hb : s = .inr b) :
    sumSubInvAux S₁ S₂ s hs = .inr ⟨b, by subst hb; simpa using hs⟩ := by subst hb; rfl

/-- Order isomorphism between two equal sets. -/
def setOrderIsoOfEq {α : Type*} [Preorder α] (S₁ S₂ : Set α) (h : S₁ = S₂) : S₁ ≃o S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_setOrderIsoOfEq_apply {α : Type*} [Preorder α] (S₁ S₂ : Set α) (h : S₁ = S₂) (x : S₁) :
    ((setOrderIsoOfEq S₁ S₂ h x : S₂) : α) = x.1 := rfl

@[simp]
theorem coe_setOrderIsoOfEq_symm_apply {α : Type*} [Preorder α] (S₁ S₂ : Set α) (h : S₁ = S₂)
    (y : S₂) : (((setOrderIsoOfEq S₁ S₂ h).symm y : S₁) : α) = y.1 := rfl

/-- Order isomorphism `(Set.univ : Set α) ≃o α` over `Preorder`. -/
def univSetOrderIso (α : Type*) [Preorder α] : (Set.univ : Set α) ≃o α where
  toFun x := x.1
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem coe_univSetOrderIso_apply {α : Type*} [Preorder α] (x : (Set.univ : Set α)) :
    (univSetOrderIso α x : α) = x.1 := rfl

@[simp]
theorem coe_univSetOrderIso_symm_apply {α : Type*} [Preorder α] (x : α) :
    ((univSetOrderIso α).symm x : (Set.univ : Set α)) = ⟨x, trivial⟩ := rfl

theorem sumSubInvAux_spec {α₁ α₂ : Type*} (S₁ : Set α₁) (S₂ : Set α₂) :
    ∀ (s : α₁ ⊕ α₂) (hs : s ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂),
    (match sumSubInvAux S₁ S₂ s hs with
     | .inl x => .inl x.1
     | .inr y => .inr y.1) = s
  | .inl _, _ => rfl
  | .inr _, _ => rfl

/-- Forward map from `S₁ ⊕ S₂` to the preimage `e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂)`. -/
def sumSubToFun {α₁ α₂ γ : Type*} [LE α₁] [LE α₂] [LE γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) :
    S₁ ⊕ S₂ → (e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂) : Set γ)
  | .inl x => ⟨e.symm (.inl x.1), by simp⟩
  | .inr y => ⟨e.symm (.inr y.1), by simp⟩

theorem sumSubInvAux_symm {α₁ α₂ γ : Type*} [LE α₁] [LE α₂] [LE γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) (z : γ)
    (hz : e z ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂) :
    (sumSubToFun e S₁ S₂ (sumSubInvAux S₁ S₂ (e z) hz)).1 = z := by
  have h : (sumSubToFun e S₁ S₂ (sumSubInvAux S₁ S₂ (e z) hz)).1 =
      e.symm (match sumSubInvAux S₁ S₂ (e z) hz with
      | .inl x => .inl x.1
      | .inr y => .inr y.1) := by cases sumSubInvAux S₁ S₂ (e z) hz <;> rfl
  rw [h, sumSubInvAux_spec S₁ S₂ (e z) hz, e.symm_apply_apply]

/-- Canonical order isomorphism `(S₁ ⊕ S₂) ≃o e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂)`. -/
def sumSubOrderIso {α₁ α₂ γ : Type*} [Preorder α₁] [Preorder α₂] [Preorder γ]
    (e : γ ≃o α₁ ⊕ α₂) (S₁ : Set α₁) (S₂ : Set α₂) :
    (S₁ ⊕ S₂) ≃o (e ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂) : Set γ) where
  toFun := sumSubToFun e S₁ S₂
  invFun z := sumSubInvAux S₁ S₂ (e z.1) z.2
  left_inv
    | .inl x => by
      dsimp only [sumSubToFun]
      rw [sumSubInvAux_eq_inl S₁ S₂ _ x.1 (e.apply_symm_apply (.inl x.1))]
    | .inr y => by
      dsimp only [sumSubToFun]
      rw [sumSubInvAux_eq_inr S₁ S₂ _ y.1 (e.apply_symm_apply (.inr y.1))]
  right_inv z := Subtype.ext (sumSubInvAux_symm e S₁ S₂ z.1 z.2)
  map_rel_iff' := by
    rintro (x₁ | y₁) (x₂ | y₂)
    · change e.symm (.inl x₁.1) ≤ e.symm (.inl x₂.1) ↔ Sum.inl x₁ ≤ Sum.inl x₂
      rw [e.symm.map_rel_iff]; simp
    · change e.symm (.inl x₁.1) ≤ e.symm (.inr y₂.1) ↔ Sum.inl x₁ ≤ Sum.inr y₂
      rw [e.symm.map_rel_iff]; simp
    · change e.symm (.inr y₁.1) ≤ e.symm (.inl x₂.1) ↔ Sum.inr y₁ ≤ Sum.inl x₂
      rw [e.symm.map_rel_iff]; simp
    · change e.symm (.inr y₁.1) ≤ e.symm (.inr y₂.1) ↔ Sum.inr y₁ ≤ Sum.inr y₂
      rw [e.symm.map_rel_iff]; simp

end OrderHelpers

/-! ### Poset families -/

/-- A family of partially ordered sets equipped with an empty poset, binary disjoint unions,
convex (order-connected) subposets, and a groupoid of admissible poset isomorphisms closed under
disjoint unions, restrictions to convex subposets, and canonical structural isomorphisms. -/
structure IncidencePosetFamily : Type (max (u + 1) (v + 1)) where
  /-- The indexing type of posets in the family. -/
  Obj : Type u
  /-- The underlying carrier type of each poset in the family. -/
  Carrier : Obj → Type v
  /-- The partial order on each carrier. -/
  instPartialOrder : ∀ P : Obj, PartialOrder (Carrier P)
  /-- The set of admissible poset isomorphisms between two objects. -/
  isoSet : ∀ P Q : Obj, Set (Carrier P ≃o Carrier Q)
  /-- Identity order isomorphisms are admissible. -/
  refl_mem : ∀ P : Obj, OrderIso.refl (Carrier P) ∈ isoSet P P
  /-- Admissible order isomorphisms are closed under inversion. -/
  symm_mem : ∀ {P Q : Obj} {f : Carrier P ≃o Carrier Q}, f ∈ isoSet P Q → f.symm ∈ isoSet Q P
  /-- Admissible order isomorphisms are closed under composition. -/
  trans_mem : ∀ {P Q R : Obj} {f : Carrier P ≃o Carrier Q} {g : Carrier Q ≃o Carrier R},
    f ∈ isoSet P Q → g ∈ isoSet Q R → f.trans g ∈ isoSet P R
  /-- A distinguished empty poset in the family. -/
  empty : Obj
  /-- The carrier of `empty` is empty. -/
  isEmpty_empty : IsEmpty (Carrier empty)
  /-- Binary disjoint union of posets in the family. -/
  sum : Obj → Obj → Obj
  /-- Identification of `Carrier (sum P Q)` with the disjoint union `Carrier P ⊕ Carrier Q`. -/
  sumEquiv : ∀ P Q : Obj, Carrier (sum P Q) ≃o (Carrier P ⊕ Carrier Q)
  /-- Admissible isomorphisms are closed under binary disjoint unions. -/
  sum_mem : ∀ {P₁ Q₁ P₂ Q₂ : Obj} {f : Carrier P₁ ≃o Carrier Q₁} {g : Carrier P₂ ≃o Carrier Q₂},
    f ∈ isoSet P₁ Q₁ → g ∈ isoSet P₂ Q₂ →
    ((sumEquiv P₁ P₂).trans ((OrderIso.sumCongr f g).trans (sumEquiv Q₁ Q₂).symm)) ∈
      isoSet (sum P₁ P₂) (sum Q₁ Q₂)
  /-- Convex (order-connected) subposet associated to an order-connected subset. -/
  convexSub : ∀ (P : Obj) (S : Set (Carrier P)), S.OrdConnected → Obj
  /-- Identification of `Carrier (convexSub P S hS)` with the subtype `S`. -/
  convexSubEquiv : ∀ (P : Obj) (S : Set (Carrier P)) (hS : S.OrdConnected),
    Carrier (convexSub P S hS) ≃o S
  /-- Admissible isomorphisms restrict to admissible isomorphisms on convex subposets. -/
  convexSub_mem : ∀ {P Q : Obj} (f : Carrier P ≃o Carrier Q) (S : Set (Carrier P))
    (hS : S.OrdConnected), f ∈ isoSet P Q →
    ((convexSubEquiv P S hS).trans ((imageOrderIso f S).trans
      (convexSubEquiv Q (f '' S) (ordConnected_image_orderIso f hS)).symm)) ∈
      isoSet (convexSub P S hS) (convexSub Q (f '' S) (ordConnected_image_orderIso f hS))
  /-- The empty subposet of any poset is admissibly isomorphic to `empty`. -/
  empty_iso_convexSub_empty : ∀ (P : Obj) (h : (∅ : Set (Carrier P)).OrdConnected),
    (OrderIso.ofIsEmpty (Carrier empty) (∅ : Set (Carrier P))).trans
      (convexSubEquiv P ∅ h).symm ∈ isoSet empty (convexSub P ∅ h)
  /-- The full convex subposet on `Set.univ` is admissibly isomorphic to `P`. -/
  convexSub_univ_mem : ∀ (P : Obj),
    (convexSubEquiv P Set.univ Set.ordConnected_univ).trans (univSetOrderIso _) ∈
      isoSet (convexSub P Set.univ Set.ordConnected_univ) P
  /-- Iterated convex subposets are admissibly isomorphic to the direct convex subposet. -/
  convexSub_trans_mem : ∀ (P : Obj) {S T : Set (Carrier P)} (hST : S ⊆ T)
    (hS : S.OrdConnected) (hT : T.OrdConnected),
    ((convexSubEquiv (convexSub P T hT)
      ((fun u => ((convexSubEquiv P T hT u : T) : Carrier P)) ⁻¹' S)
      (ordConnected_preimage_sub (convexSubEquiv P T hT) hS)).trans
      ((subPreimageOrderIso hST (convexSubEquiv P T hT)).trans (convexSubEquiv P S hS).symm)) ∈
      isoSet (convexSub (convexSub P T hT)
        ((fun u => ((convexSubEquiv P T hT u : T) : Carrier P)) ⁻¹' S)
        (ordConnected_preimage_sub (convexSubEquiv P T hT) hS)) (convexSub P S hS)
  /-- Disjoint unions of convex subposets are admissibly isomorphic to convex subposets of the
  disjoint union. -/
  convexSub_sum_mem : ∀ (P₁ P₂ : Obj) (S₁ : Set (Carrier P₁)) (S₂ : Set (Carrier P₂))
    (hS₁ : S₁.OrdConnected) (hS₂ : S₂.OrdConnected),
    ((sumEquiv (convexSub P₁ S₁ hS₁) (convexSub P₂ S₂ hS₂)).trans
      ((OrderIso.sumCongr (convexSubEquiv P₁ S₁ hS₁) (convexSubEquiv P₂ S₂ hS₂)).trans
      ((sumSubOrderIso (sumEquiv P₁ P₂) S₁ S₂).trans
      (convexSubEquiv (sum P₁ P₂) ((sumEquiv P₁ P₂) ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂))
        ((ordConnected_sum_image hS₁ hS₂).preimage_mono (sumEquiv P₁ P₂).monotone)).symm))) ∈
      isoSet (sum (convexSub P₁ S₁ hS₁) (convexSub P₂ S₂ hS₂))
        (convexSub (sum P₁ P₂) ((sumEquiv P₁ P₂) ⁻¹' (Sum.inl '' S₁ ∪ Sum.inr '' S₂))
          ((ordConnected_sum_image hS₁ hS₂).preimage_mono (sumEquiv P₁ P₂).monotone))
  /-- Left unitor isomorphism `sum empty P ≃o P` is admissible. -/
  empty_sum_mem : ∀ (P : Obj),
    (sumEquiv empty P).trans (emptySumOrderIso (Carrier empty) (Carrier P)) ∈
      isoSet (sum empty P) P
  /-- Right unitor isomorphism `sum P empty ≃o P` is admissible. -/
  sum_empty_mem : ∀ (P : Obj),
    (sumEquiv P empty).trans (sumEmptyOrderIso (Carrier P) (Carrier empty)) ∈
      isoSet (sum P empty) P
  /-- Associator isomorphism `sum (sum P Q) R ≃o sum P (sum Q R)` is admissible. -/
  sum_assoc_mem : ∀ (P Q R : Obj),
    ((sumEquiv (sum P Q) R).trans
      ((OrderIso.sumCongr (sumEquiv P Q) (OrderIso.refl (Carrier R))).trans
      ((OrderIso.sumAssoc (Carrier P) (Carrier Q) (Carrier R)).trans
      ((OrderIso.sumCongr (OrderIso.refl (Carrier P)) (sumEquiv Q R).symm).trans
      (sumEquiv P (sum Q R)).symm)))) ∈ isoSet (sum (sum P Q) R) (sum P (sum Q R))
  /-- Symmetry isomorphism `sum P Q ≃o sum Q P` is admissible. -/
  sum_comm_mem : ∀ (P Q : Obj),
    ((sumEquiv P Q).trans ((OrderIso.sumComm (Carrier P) (Carrier Q)).trans (sumEquiv Q P).symm)) ∈
      isoSet (sum P Q) (sum Q P)

attribute [instance] IncidencePosetFamily.instPartialOrder IncidencePosetFamily.isEmpty_empty

namespace IncidencePosetFamily

section Helpers

variable (F : IncidencePosetFamily.{u, v})

/-- Transport an order isomorphism `S ≃o T` between convex subsets to
`F.Carrier (F.convexSub P S _) ≃o F.Carrier (F.convexSub Q T _)`. -/
def inducedIso {P Q : F.Obj} {S : Set (F.Carrier P)} {T : Set (F.Carrier Q)}
    (hS : S.OrdConnected) (hT : T.OrdConnected) (e : S ≃o T) :
    F.Carrier (F.convexSub P S hS) ≃o F.Carrier (F.convexSub Q T hT) :=
  (F.convexSubEquiv P S hS).trans (e.trans (F.convexSubEquiv Q T hT).symm)

@[simp]
theorem inducedIso_apply {P Q : F.Obj} {S : Set (F.Carrier P)} {T : Set (F.Carrier Q)}
    (hS : S.OrdConnected) (hT : T.OrdConnected) (e : S ≃o T)
    (x : F.Carrier (F.convexSub P S hS)) :
    F.inducedIso hS hT e x = (F.convexSubEquiv Q T hT).symm (e (F.convexSubEquiv P S hS x)) := rfl

@[simp]
theorem inducedIso_symm {P Q : F.Obj} {S : Set (F.Carrier P)} {T : Set (F.Carrier Q)}
    (hS : S.OrdConnected) (hT : T.OrdConnected) (e : S ≃o T) :
    (F.inducedIso hS hT e).symm = F.inducedIso hT hS e.symm := rfl

@[simp]
theorem inducedIso_trans {P Q R : F.Obj} {S : Set (F.Carrier P)} {T : Set (F.Carrier Q)}
    {U : Set (F.Carrier R)} (hS : S.OrdConnected) (hT : T.OrdConnected) (hU : U.OrdConnected)
    (e₁ : S ≃o T) (e₂ : T ≃o U) :
    (F.inducedIso hS hT e₁).trans (F.inducedIso hT hU e₂) =
      F.inducedIso hS hU (e₁.trans e₂) := by
  ext x; simp

theorem inducedIso_mem_of_eq {P : F.Obj} {S₁ S₂ : Set (F.Carrier P)} (h : S₁ = S₂)
    (h₁ : S₁.OrdConnected) (h₂ : S₂.OrdConnected) :
    F.inducedIso h₁ h₂ (setOrderIsoOfEq S₁ S₂ h) ∈
      F.isoSet (F.convexSub P S₁ h₁) (F.convexSub P S₂ h₂) := by
  subst h
  obtain rfl : h₁ = h₂ := rfl
  convert F.refl_mem (F.convexSub P S₁ h₁)
  ext x
  exact (F.convexSubEquiv P S₁ h₁).symm_apply_apply x

theorem mem_isoSet_of_eq_left {P Q : F.Obj} {S₁ S₂ : Set (F.Carrier P)} (hS : S₁ = S₂)
    (hS₁ : S₁.OrdConnected) (hS₂ : S₂.OrdConnected)
    {e₁ : F.Carrier (F.convexSub P S₁ hS₁) ≃o F.Carrier Q}
    {e₂ : F.Carrier (F.convexSub P S₂ hS₂) ≃o F.Carrier Q}
    (he : ∀ x (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂),
      e₁ ((F.convexSubEquiv P S₁ hS₁).symm ⟨x, hx₁⟩) =
        e₂ ((F.convexSubEquiv P S₂ hS₂).symm ⟨x, hx₂⟩))
    (hmem : e₁ ∈ F.isoSet (F.convexSub P S₁ hS₁) Q) :
    e₂ ∈ F.isoSet (F.convexSub P S₂ hS₂) Q := by
  subst hS
  obtain rfl : hS₁ = hS₂ := rfl
  have h12 : e₁ = e₂ := OrderIso.ext (funext fun u => by
    simpa using he (F.convexSubEquiv P S₁ hS₁ u).1 (F.convexSubEquiv P S₁ hS₁ u).2
      (F.convexSubEquiv P S₁ hS₁ u).2)
  rwa [← h12]

theorem mem_isoSet_of_eq_right {P Q : F.Obj} {T₁ T₂ : Set (F.Carrier Q)} (hT : T₁ = T₂)
    (hT₁ : T₁.OrdConnected) (hT₂ : T₂.OrdConnected)
    {e₁ : F.Carrier P ≃o F.Carrier (F.convexSub Q T₁ hT₁)}
    {e₂ : F.Carrier P ≃o F.Carrier (F.convexSub Q T₂ hT₂)}
    (he : ∀ x, ((F.convexSubEquiv Q T₁ hT₁ (e₁ x) : T₁) : F.Carrier Q) =
      (F.convexSubEquiv Q T₂ hT₂ (e₂ x) : T₂))
    (hmem : e₁ ∈ F.isoSet P (F.convexSub Q T₁ hT₁)) :
    e₂ ∈ F.isoSet P (F.convexSub Q T₂ hT₂) := by
  subst hT
  obtain rfl : hT₁ = hT₂ := rfl
  have h12 : e₁ = e₂ := OrderIso.ext (funext fun x =>
    (F.convexSubEquiv Q T₁ hT₁).injective (Subtype.ext (he x)))
  rwa [← h12]

/-- Canonical admissible order isomorphism `F.Carrier (F.convexSub P Set.univ _) ≃o F.Carrier P`. -/
def univIso (P : F.Obj) :
    F.Carrier (F.convexSub P Set.univ Set.ordConnected_univ) ≃o F.Carrier P :=
  (F.convexSubEquiv P Set.univ Set.ordConnected_univ).trans (univSetOrderIso _)

@[simp]
theorem univIso_apply (P : F.Obj)
    (x : F.Carrier (F.convexSub P Set.univ Set.ordConnected_univ)) :
    F.univIso P x = (F.convexSubEquiv P Set.univ Set.ordConnected_univ x).1 := rfl

@[simp]
theorem univIso_symm_apply (P : F.Obj) (x : F.Carrier P) :
    (F.univIso P).symm x = (F.convexSubEquiv P Set.univ Set.ordConnected_univ).symm ⟨x, trivial⟩ :=
  rfl

theorem univIso_mem (P : F.Obj) :
    F.univIso P ∈ F.isoSet (F.convexSub P Set.univ Set.ordConnected_univ) P :=
  F.convexSub_univ_mem P

/-- Canonical admissible order isomorphism `F.Carrier (F.sum F.empty P) ≃o F.Carrier P`. -/
def emptySumIso (P : F.Obj) : F.Carrier (F.sum F.empty P) ≃o F.Carrier P :=
  (F.sumEquiv F.empty P).trans (emptySumOrderIso (F.Carrier F.empty) (F.Carrier P))

@[simp]
theorem emptySumIso_apply (P : F.Obj) (x : F.Carrier (F.sum F.empty P)) :
    F.emptySumIso P x =
      emptySumOrderIso (F.Carrier F.empty) (F.Carrier P) (F.sumEquiv F.empty P x) := rfl

@[simp]
theorem emptySumIso_symm_apply (P : F.Obj) (x : F.Carrier P) :
    (F.emptySumIso P).symm x = (F.sumEquiv F.empty P).symm (Sum.inr x) := rfl

theorem emptySumIso_mem (P : F.Obj) : F.emptySumIso P ∈ F.isoSet (F.sum F.empty P) P :=
  F.empty_sum_mem P

/-- Canonical admissible order isomorphism `F.Carrier (F.sum P F.empty) ≃o F.Carrier P`. -/
def sumEmptyIso (P : F.Obj) : F.Carrier (F.sum P F.empty) ≃o F.Carrier P :=
  (F.sumEquiv P F.empty).trans (sumEmptyOrderIso (F.Carrier P) (F.Carrier F.empty))

@[simp]
theorem sumEmptyIso_apply (P : F.Obj) (x : F.Carrier (F.sum P F.empty)) :
    F.sumEmptyIso P x =
      sumEmptyOrderIso (F.Carrier P) (F.Carrier F.empty) (F.sumEquiv P F.empty x) := rfl

@[simp]
theorem sumEmptyIso_symm_apply (P : F.Obj) (x : F.Carrier P) :
    (F.sumEmptyIso P).symm x = (F.sumEquiv P F.empty).symm (Sum.inl x) := rfl

theorem sumEmptyIso_mem (P : F.Obj) : F.sumEmptyIso P ∈ F.isoSet (F.sum P F.empty) P :=
  F.sum_empty_mem P

/-- Canonical admissible associator
`F.Carrier (F.sum (F.sum P Q) R) ≃o F.Carrier (F.sum P (F.sum Q R))`. -/
def sumAssocIso (P Q R : F.Obj) :
    F.Carrier (F.sum (F.sum P Q) R) ≃o F.Carrier (F.sum P (F.sum Q R)) :=
  (F.sumEquiv (F.sum P Q) R).trans
    ((OrderIso.sumCongr (F.sumEquiv P Q) (OrderIso.refl (F.Carrier R))).trans
    ((OrderIso.sumAssoc (F.Carrier P) (F.Carrier Q) (F.Carrier R)).trans
    ((OrderIso.sumCongr (OrderIso.refl (F.Carrier P)) (F.sumEquiv Q R).symm).trans
    (F.sumEquiv P (F.sum Q R)).symm)))

@[simp]
theorem sumAssocIso_apply (P Q R : F.Obj) (x : F.Carrier (F.sum (F.sum P Q) R)) :
    F.sumAssocIso P Q R x =
      (F.sumEquiv P (F.sum Q R)).symm
        (OrderIso.sumCongr (OrderIso.refl (F.Carrier P)) (F.sumEquiv Q R).symm
          (OrderIso.sumAssoc (F.Carrier P) (F.Carrier Q) (F.Carrier R)
            (OrderIso.sumCongr (F.sumEquiv P Q) (OrderIso.refl (F.Carrier R))
              (F.sumEquiv (F.sum P Q) R x)))) := rfl

theorem sumAssocIso_mem (P Q R : F.Obj) :
    F.sumAssocIso P Q R ∈ F.isoSet (F.sum (F.sum P Q) R) (F.sum P (F.sum Q R)) :=
  F.sum_assoc_mem P Q R

/-- Canonical admissible symmetry isomorphism `F.Carrier (F.sum P Q) ≃o F.Carrier (F.sum Q P)`. -/
def sumCommIso (P Q : F.Obj) : F.Carrier (F.sum P Q) ≃o F.Carrier (F.sum Q P) :=
  (F.sumEquiv P Q).trans
    ((OrderIso.sumComm (F.Carrier P) (F.Carrier Q)).trans (F.sumEquiv Q P).symm)

@[simp]
theorem sumCommIso_apply (P Q : F.Obj) (x : F.Carrier (F.sum P Q)) :
    F.sumCommIso P Q x =
      (F.sumEquiv Q P).symm (OrderIso.sumComm (F.Carrier P) (F.Carrier Q) (F.sumEquiv P Q x)) :=
  rfl

theorem sumCommIso_mem (P Q : F.Obj) :
    F.sumCommIso P Q ∈ F.isoSet (F.sum P Q) (F.sum Q P) :=
  F.sum_comm_mem P Q

/-- Canonical admissible isomorphism for iterated convex subposets `S ⊆ T ⊆ P`. -/
def convexSubTransIso (P : F.Obj) {S T : Set (F.Carrier P)} (hST : S ⊆ T)
    (hS : S.OrdConnected) (hT : T.OrdConnected) :
    F.Carrier (F.convexSub (F.convexSub P T hT)
      ((fun u => ((F.convexSubEquiv P T hT u : T) : F.Carrier P)) ⁻¹' S)
      (ordConnected_preimage_sub (F.convexSubEquiv P T hT) hS)) ≃o
      F.Carrier (F.convexSub P S hS) :=
  (F.convexSubEquiv (F.convexSub P T hT)
    ((fun u => ((F.convexSubEquiv P T hT u : T) : F.Carrier P)) ⁻¹' S)
    (ordConnected_preimage_sub (F.convexSubEquiv P T hT) hS)).trans
    ((subPreimageOrderIso hST (F.convexSubEquiv P T hT)).trans (F.convexSubEquiv P S hS).symm)

@[simp]
theorem convexSubTransIso_apply (P : F.Obj) {S T : Set (F.Carrier P)} (hST : S ⊆ T)
    (hS : S.OrdConnected) (hT : T.OrdConnected)
    (x : F.Carrier (F.convexSub (F.convexSub P T hT)
      ((fun u => ((F.convexSubEquiv P T hT u : T) : F.Carrier P)) ⁻¹' S)
      (ordConnected_preimage_sub (F.convexSubEquiv P T hT) hS))) :
    F.convexSubTransIso P hST hS hT x =
      (F.convexSubEquiv P S hS).symm
        (subPreimageOrderIso hST (F.convexSubEquiv P T hT)
          (F.convexSubEquiv (F.convexSub P T hT)
            ((fun u => ((F.convexSubEquiv P T hT u : T) : F.Carrier P)) ⁻¹' S)
            (ordConnected_preimage_sub (F.convexSubEquiv P T hT) hS) x)) := rfl

@[simp]
theorem convexSubTransIso_symm_apply (P : F.Obj) {S T : Set (F.Carrier P)} (hST : S ⊆ T)
    (hS : S.OrdConnected) (hT : T.OrdConnected) (y : F.Carrier (F.convexSub P S hS)) :
    (F.convexSubTransIso P hST hS hT).symm y =
      (F.convexSubEquiv (F.convexSub P T hT)
        ((fun u => ((F.convexSubEquiv P T hT u : T) : F.Carrier P)) ⁻¹' S)
        (ordConnected_preimage_sub (F.convexSubEquiv P T hT) hS)).symm
        ((subPreimageOrderIso hST (F.convexSubEquiv P T hT)).symm
          (F.convexSubEquiv P S hS y)) := rfl

theorem convexSubTransIso_mem (P : F.Obj) {S T : Set (F.Carrier P)} (hST : S ⊆ T)
    (hS : S.OrdConnected) (hT : T.OrdConnected) :
    F.convexSubTransIso P hST hS hT ∈
      F.isoSet (F.convexSub (F.convexSub P T hT)
        ((fun u => ((F.convexSubEquiv P T hT u : T) : F.Carrier P)) ⁻¹' S)
        (ordConnected_preimage_sub (F.convexSubEquiv P T hT) hS))
        (F.convexSub P S hS) :=
  F.convexSub_trans_mem P hST hS hT

end Helpers

/-- Construct an `IncidencePosetFamily` from any family of posets closed under empty poset, binary
disjoint unions, and convex subposets by taking all order isomorphisms as admissible. -/
def ofFull (Obj : Type u) (Carrier : Obj → Type v) [∀ P : Obj, PartialOrder (Carrier P)]
    (empty : Obj) [IsEmpty (Carrier empty)] (sum : Obj → Obj → Obj)
    (sumEquiv : ∀ P Q : Obj, Carrier (sum P Q) ≃o (Carrier P ⊕ Carrier Q))
    (convexSub : ∀ (P : Obj) (S : Set (Carrier P)), S.OrdConnected → Obj)
    (convexSubEquiv : ∀ (P : Obj) (S : Set (Carrier P)) (hS : S.OrdConnected),
      Carrier (convexSub P S hS) ≃o S) : IncidencePosetFamily.{u, v} where
  Obj := Obj
  Carrier := Carrier
  instPartialOrder := inferInstance
  isoSet _ _ := Set.univ
  refl_mem _ := Set.mem_univ _
  symm_mem _ := Set.mem_univ _
  trans_mem _ _ := Set.mem_univ _
  empty := empty
  isEmpty_empty := inferInstance
  sum := sum
  sumEquiv := sumEquiv
  sum_mem _ _ := Set.mem_univ _
  convexSub := convexSub
  convexSubEquiv := convexSubEquiv
  convexSub_mem _ _ _ _ := Set.mem_univ _
  empty_iso_convexSub_empty _ _ := Set.mem_univ _
  convexSub_univ_mem _ := Set.mem_univ _
  convexSub_trans_mem _ {_ _} _ _ _ := Set.mem_univ _
  convexSub_sum_mem _ _ _ _ _ _ := Set.mem_univ _
  empty_sum_mem _ := Set.mem_univ _
  sum_empty_mem _ := Set.mem_univ _
  sum_assoc_mem _ _ _ := Set.mem_univ _
  sum_comm_mem _ _ := Set.mem_univ _

/-- A finite partially ordered set in `Type`. -/
structure FinitePoset : Type 1 where
  /-- The underlying finite type. -/
  carrier : Type
  /-- The partial order structure. -/
  [partialOrder : PartialOrder carrier]
  /-- Finiteness of the carrier. -/
  [fintype : Fintype carrier]

attribute [instance] FinitePoset.partialOrder FinitePoset.fintype

/-- The canonical `IncidencePosetFamily` of all finite posets in `Type`. -/
noncomputable def finitePosets : IncidencePosetFamily.{1, 0} :=
  ofFull FinitePoset FinitePoset.carrier { carrier := Empty }
    (fun P Q => { carrier := P.carrier ⊕ Q.carrier }) (fun _ _ => OrderIso.refl _)
    (fun _ S _ => { carrier := S, partialOrder := inferInstance, fintype := Fintype.ofFinite S })
    (fun _ _ _ => OrderIso.refl _)

end IncidencePosetFamily

/-! ### The incidence category of a poset family -/

/-- The incidence category `IncidenceCategory F` associated with an `IncidencePosetFamily F`. -/
@[ext]
structure IncidenceCategory (F : IncidencePosetFamily.{u, v}) : Type u where
  /-- The underlying poset object in `F`. -/
  toObj : F.Obj

namespace IncidenceCategory

section CategoryStructure

variable {F : IncidencePosetFamily.{u, v}}

/-- A morphism `P ⟶ Q` in `IncidenceCategory F` consists of a down-set `domIdeal ⊆ P` (the
kernel/undefined locus), a down-set `imgIdeal ⊆ Q` (the image), and an admissible order
isomorphism `(domIdealᶜ : Set P) ≃o imgIdeal`. -/
structure Hom (P Q : IncidenceCategory F) : Type v where
  /-- The kernel order ideal in the domain `P`. -/
  domIdeal : Set (F.Carrier P.toObj)
  /-- The image order ideal in the codomain `Q`. -/
  imgIdeal : Set (F.Carrier Q.toObj)
  /-- `domIdeal` is a down-set in `P`. -/
  isLowerSet_dom : IsLowerSet domIdeal
  /-- `imgIdeal` is a down-set in `Q`. -/
  isLowerSet_img : IsLowerSet imgIdeal
  /-- Admissible order isomorphism from `domIdealᶜ` onto `imgIdeal`. -/
  toOrderIso : (domIdealᶜ : Set (F.Carrier P.toObj)) ≃o imgIdeal
  /-- The induced isomorphism between the corresponding convex subposets lies in `F.isoSet`. -/
  mem_isoSet :
    F.inducedIso isLowerSet_dom.compl.ordConnected isLowerSet_img.ordConnected toOrderIso ∈
      F.isoSet
        (F.convexSub P.toObj domIdealᶜ isLowerSet_dom.compl.ordConnected)
        (F.convexSub Q.toObj imgIdeal isLowerSet_img.ordConnected)

@[ext]
theorem Hom.ext {P Q : IncidenceCategory F} {f g : Hom P Q}
    (hd : f.domIdeal = g.domIdeal) (hi : f.imgIdeal = g.imgIdeal)
    (ht : ∀ x (hxf : x ∈ f.domIdealᶜ) (hxg : x ∈ g.domIdealᶜ),
      (f.toOrderIso ⟨x, hxf⟩ : F.Carrier Q.toObj) = g.toOrderIso ⟨x, hxg⟩) : f = g := by
  cases f with
  | mk df if_ ldf lif tf mf =>
    cases g with
    | mk dg ig ldg lig tg mg =>
      simp only at hd hi ht
      subst hd hi
      congr 1
      ext ⟨x, hx⟩
      exact ht x hx hx

/-- The identity morphism on `P` in `IncidenceCategory F`. -/
def id (P : IncidenceCategory F) : Hom P P where
  domIdeal := ∅
  imgIdeal := Set.univ
  isLowerSet_dom := isLowerSet_empty
  isLowerSet_img := isLowerSet_univ
  toOrderIso := setOrderIsoOfEq (∅ : Set (F.Carrier P.toObj))ᶜ Set.univ Set.compl_empty
  mem_isoSet := F.inducedIso_mem_of_eq Set.compl_empty _ _

/-- Domain order ideal of a composite morphism `g ∘ f`. -/
def compDomIdeal {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R) :
    Set (F.Carrier P.toObj) :=
  { x | x ∈ f.domIdeal ∨ ∃ hx : x ∈ f.domIdealᶜ, (f.toOrderIso ⟨x, hx⟩ : F.Carrier Q.toObj) ∈
    g.domIdeal }

theorem isLowerSet_compDomIdeal {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R) :
    IsLowerSet (compDomIdeal f g) := by
  rintro x₁ x₂ hx (h₁ | ⟨hx₁, hy₁⟩)
  · exact Or.inl (f.isLowerSet_dom hx h₁)
  · by_cases hx₂ : x₂ ∈ f.domIdeal
    · exact Or.inl hx₂
    · exact Or.inr ⟨hx₂, g.isLowerSet_dom (f.toOrderIso.map_rel_iff.mpr hx) hy₁⟩

theorem compDomIdeal_compl {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R) :
    (compDomIdeal f g)ᶜ = { x : F.Carrier P.toObj |
      ∃ hx : x ∈ f.domIdealᶜ, (f.toOrderIso ⟨x, hx⟩ : F.Carrier Q.toObj) ∈ g.domIdealᶜ } := by
  ext x
  simp only [compDomIdeal, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists]
  exact ⟨fun ⟨hx₁, hx₂⟩ => ⟨hx₁, hx₂ hx₁⟩, fun ⟨hx₁, hx₂⟩ => ⟨hx₁, fun _ => hx₂⟩⟩

/-- Image order ideal of a composite morphism `g ∘ f`. -/
def compImgIdeal {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R) :
    Set (F.Carrier R.toObj) :=
  { z | ∃ hz : z ∈ g.imgIdeal, (g.toOrderIso.symm ⟨z, hz⟩ : F.Carrier Q.toObj) ∈ f.imgIdeal }

theorem isLowerSet_compImgIdeal {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R) :
    IsLowerSet (compImgIdeal f g) := by
  rintro z₁ z₂ hz ⟨hz₁, hy₁⟩
  exact ⟨g.isLowerSet_img hz hz₁, f.isLowerSet_img (g.toOrderIso.symm.map_rel_iff.mpr hz) hy₁⟩

theorem mem_isoSet_comp {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R)
    (φ : ((compDomIdeal f g)ᶜ : Set (F.Carrier P.toObj)) ≃o compImgIdeal f g)
    (hφ : ∀ x (hx : x ∈ (compDomIdeal f g)ᶜ) (hx₁ : x ∈ f.domIdealᶜ)
      (hx₂ : (f.toOrderIso ⟨x, hx₁⟩ : F.Carrier Q.toObj) ∈ g.domIdealᶜ),
      (φ ⟨x, hx⟩ : F.Carrier R.toObj) =
        g.toOrderIso ⟨(f.toOrderIso ⟨x, hx₁⟩ : F.Carrier Q.toObj), hx₂⟩) :
    F.inducedIso (isLowerSet_compDomIdeal f g).compl.ordConnected
      (isLowerSet_compImgIdeal f g).ordConnected φ ∈
      F.isoSet (F.convexSub P.toObj (compDomIdeal f g)ᶜ
          (isLowerSet_compDomIdeal f g).compl.ordConnected)
        (F.convexSub R.toObj (compImgIdeal f g) (isLowerSet_compImgIdeal f g).ordConnected) := by
  let M : Set (F.Carrier Q.toObj) := f.imgIdeal ∩ g.domIdealᶜ
  have hM : M.OrdConnected :=
    f.isLowerSet_img.ordConnected.inter g.isLowerSet_dom.compl.ordConnected
  have hSubP : (compDomIdeal f g)ᶜ ⊆ f.domIdealᶜ := fun x hx => by
    rw [compDomIdeal_compl] at hx; exact hx.1
  have hSubQM : M ⊆ f.imgIdeal := Set.inter_subset_left
  have hSubQG : M ⊆ g.domIdealᶜ := Set.inter_subset_right
  have hSubR : compImgIdeal f g ⊆ g.imgIdeal := fun z hz => hz.1
  have hdom_f : (f.domIdealᶜ : Set (F.Carrier P.toObj)).OrdConnected :=
    f.isLowerSet_dom.compl.ordConnected
  have himg_f : f.imgIdeal.OrdConnected := f.isLowerSet_img.ordConnected
  let Φf := F.inducedIso hdom_f himg_f f.toOrderIso
  let SP : Set (F.Carrier (F.convexSub P.toObj f.domIdealᶜ hdom_f)) :=
    (fun u => ((F.convexSubEquiv P.toObj f.domIdealᶜ hdom_f u :
      (f.domIdealᶜ : Set (F.Carrier P.toObj))) : F.Carrier P.toObj)) ⁻¹' (compDomIdeal f g)ᶜ
  have hSP : SP.OrdConnected :=
    ordConnected_preimage_sub _ (isLowerSet_compDomIdeal f g).compl.ordConnected
  let MQ : Set (F.Carrier (F.convexSub Q.toObj f.imgIdeal himg_f)) :=
    (fun u => ((F.convexSubEquiv Q.toObj f.imgIdeal himg_f u : f.imgIdeal) :
      F.Carrier Q.toObj)) ⁻¹' M
  have hMQ : MQ.OrdConnected := ordConnected_preimage_sub _ hM
  have himgSP : Φf '' SP = MQ := by
    ext v
    simp only [SP, MQ, Set.mem_image, Set.mem_preimage, Φf, IncidencePosetFamily.inducedIso_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [compDomIdeal_compl] at hu; obtain ⟨hx₁, hx₂⟩ := hu
      simp only [OrderIso.apply_symm_apply]
      refine ⟨(f.toOrderIso _).2, ?_⟩; convert hx₂ using 2
    · rintro ⟨hv₁, hv₂⟩
      refine ⟨(F.convexSubEquiv P.toObj f.domIdealᶜ hdom_f).symm
        (f.toOrderIso.symm ⟨((F.convexSubEquiv Q.toObj f.imgIdeal himg_f v : f.imgIdeal) :
          F.Carrier Q.toObj), hv₁⟩), ?_, ?_⟩
      · rw [compDomIdeal_compl]
        simp only [OrderIso.apply_symm_apply, Set.mem_ofPred_eq, Subtype.coe_eta]
        exact ⟨(f.toOrderIso.symm _).2, by simpa using hv₂⟩
      · simp
  have hf_sub := F.convexSub_mem Φf SP hSP f.mem_isoSet
  have ht1 := F.symm_mem (F.convexSubTransIso_mem P.toObj hSubP
    (isLowerSet_compDomIdeal f g).compl.ordConnected hdom_f)
  have h1 := F.trans_mem ht1 hf_sub
  have h2 := F.trans_mem h1 (F.inducedIso_mem_of_eq himgSP (ordConnected_image_orderIso Φf hSP) hMQ)
  have hPM := F.trans_mem h2 (F.convexSubTransIso_mem Q.toObj hSubQM hM himg_f)
  have hdom_g : (g.domIdealᶜ : Set (F.Carrier Q.toObj)).OrdConnected :=
    g.isLowerSet_dom.compl.ordConnected
  have himg_g : g.imgIdeal.OrdConnected := g.isLowerSet_img.ordConnected
  let Φg := F.inducedIso hdom_g himg_g g.toOrderIso
  let SQ : Set (F.Carrier (F.convexSub Q.toObj g.domIdealᶜ hdom_g)) :=
    (fun u => ((F.convexSubEquiv Q.toObj g.domIdealᶜ hdom_g u :
      (g.domIdealᶜ : Set (F.Carrier Q.toObj))) : F.Carrier Q.toObj)) ⁻¹' M
  have hSQ : SQ.OrdConnected := ordConnected_preimage_sub _ hM
  let KR : Set (F.Carrier (F.convexSub R.toObj g.imgIdeal himg_g)) :=
    (fun u => ((F.convexSubEquiv R.toObj g.imgIdeal himg_g u :
      g.imgIdeal) : F.Carrier R.toObj)) ⁻¹' compImgIdeal f g
  have hKR : KR.OrdConnected :=
    ordConnected_preimage_sub _ (isLowerSet_compImgIdeal f g).ordConnected
  have himgSQ : Φg '' SQ = KR := by
    ext w
    simp only [SQ, KR, Set.mem_image, Set.mem_preimage, Φg, IncidencePosetFamily.inducedIso_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [OrderIso.apply_symm_apply]
      exact ⟨(g.toOrderIso _).2, by simpa using hu.1⟩
    · rintro hw
      refine ⟨(F.convexSubEquiv Q.toObj g.domIdealᶜ hdom_g).symm
        (g.toOrderIso.symm ⟨((F.convexSubEquiv R.toObj g.imgIdeal himg_g w : g.imgIdeal) :
          F.Carrier R.toObj), hw.1⟩), ?_, ?_⟩
      · simp only [OrderIso.apply_symm_apply, Subtype.coe_eta]
        exact ⟨hw.2, (g.toOrderIso.symm _).2⟩
      · simp
  have hg_sub := F.convexSub_mem Φg SQ hSQ g.mem_isoSet
  have ht3 := F.symm_mem (F.convexSubTransIso_mem Q.toObj hSubQG hM hdom_g)
  have h3 := F.trans_mem ht3 hg_sub
  have h4 := F.trans_mem h3 (F.inducedIso_mem_of_eq himgSQ (ordConnected_image_orderIso Φg hSQ) hKR)
  have hMR := F.trans_mem h4
    (F.convexSubTransIso_mem R.toObj hSubR (isLowerSet_compImgIdeal f g).ordConnected himg_g)
  have hPR := F.trans_mem hPM hMR
  convert hPR using 1
  ext x
  let u := F.convexSubEquiv P.toObj (compDomIdeal f g)ᶜ
    (isLowerSet_compDomIdeal f g).compl.ordConnected x
  obtain ⟨hx₁, hx₂⟩ := (Set.ext_iff.mp (compDomIdeal_compl f g) u.1).mp u.2
  apply (F.convexSubEquiv R.toObj (compImgIdeal f g)
    (isLowerSet_compImgIdeal f g).ordConnected).injective
  apply Subtype.ext
  dsimp only [SP, MQ, SQ, KR, Φf, Φg]
  simp only [OrderIso.trans_apply, OrderIso.symm_trans, OrderIso.symm_symm,
    IncidencePosetFamily.inducedIso_apply, IncidencePosetFamily.convexSubTransIso,
    coe_subPreimageOrderIso_apply, coe_subPreimageOrderIso_symm_apply, coe_setOrderIsoOfEq_apply,
    coe_imageOrderIso_apply, OrderIso.apply_symm_apply]
  exact hφ u.1 u.2 hx₁ hx₂

/-- Composition of morphisms in `IncidenceCategory F`. -/
def comp {P Q R : IncidenceCategory F} (f : Hom P Q) (g : Hom Q R) : Hom P R :=
  let φ : ((compDomIdeal f g)ᶜ : Set (F.Carrier P.toObj)) ≃o compImgIdeal f g :=
    { toFun := fun x =>
        let hx := (Set.ext_iff.mp (compDomIdeal_compl f g) x.1).mp x.2
        ⟨(g.toOrderIso ⟨(f.toOrderIso ⟨x.1, hx.1⟩ : F.Carrier Q.toObj), hx.2⟩ :
          F.Carrier R.toObj), ⟨(g.toOrderIso _).2, by simp⟩⟩
      invFun := fun z =>
        ⟨(f.toOrderIso.symm ⟨(g.toOrderIso.symm ⟨z.1, z.2.1⟩ : F.Carrier Q.toObj), z.2.2⟩ :
          F.Carrier P.toObj), by
          simp only [compDomIdeal_compl f g, Set.mem_ofPred_eq]
          exact ⟨(f.toOrderIso.symm _).2, by simp⟩⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      map_rel_iff' := fun {x₁ x₂} => by
        dsimp only; rw [Subtype.mk_le_mk]
        exact g.toOrderIso.map_rel_iff.trans
          (Subtype.mk_le_mk.trans (f.toOrderIso.map_rel_iff.trans Subtype.mk_le_mk)) }
  { domIdeal := compDomIdeal f g, imgIdeal := compImgIdeal f g
    isLowerSet_dom := isLowerSet_compDomIdeal f g, isLowerSet_img := isLowerSet_compImgIdeal f g
    toOrderIso := φ, mem_isoSet := mem_isoSet_comp f g φ (fun _ _ _ _ => rfl) }

instance instCategory : Category.{v} (IncidenceCategory F) where
  Hom := Hom
  id := id
  comp := comp
  id_comp {P Q} f := by
    apply Hom.ext
    · ext x; simp [IncidenceCategory.id, IncidenceCategory.comp, compDomIdeal]
    · ext z; simp [IncidenceCategory.id, IncidenceCategory.comp, compImgIdeal]
    · intro x _ _
      exact congrArg (fun u => (f.toOrderIso u : F.Carrier Q.toObj)) (Subtype.ext rfl)
  comp_id {P Q} f := by
    apply Hom.ext
    · ext x; simp [IncidenceCategory.id, IncidenceCategory.comp, compDomIdeal]
    · ext z; simp [IncidenceCategory.id, IncidenceCategory.comp, compImgIdeal]
    · intro x _ _
      exact congrArg (fun u => (f.toOrderIso u : F.Carrier Q.toObj)) (Subtype.ext rfl)
  assoc {P Q R S} f g h := by
    apply Hom.ext
    · ext x
      simp only [IncidenceCategory.comp, compDomIdeal, Set.mem_ofPred_eq]
      constructor
      · rintro ((hx | ⟨hx, hy⟩) | ⟨hx, hz⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨hx, Or.inl hy⟩
        · obtain ⟨hx₁, hy₁⟩ := (Set.ext_iff.mp (compDomIdeal_compl f g) x).mp hx
          exact Or.inr ⟨hx₁, Or.inr ⟨hy₁, hz⟩⟩
      · rintro (hx | ⟨hx, hy | ⟨hy, hz⟩⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨hx, hy⟩)
        · exact Or.inr ⟨(Set.ext_iff.mp (compDomIdeal_compl f g) x).mpr ⟨hx, hy⟩, hz⟩
    · ext s
      simp only [IncidenceCategory.comp, compImgIdeal, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hs, ⟨hr, hq⟩⟩ => ⟨⟨hs, hr⟩, hq⟩, fun ⟨⟨hs, hr⟩, hq⟩ => ⟨hs, ⟨hr, hq⟩⟩⟩
    · intro x _ _; rfl

theorem hom_ext {P Q : IncidenceCategory F} {f g : P ⟶ Q}
    (hd : Hom.domIdeal f = Hom.domIdeal g) (hi : Hom.imgIdeal f = Hom.imgIdeal g)
    (ht : ∀ x (hxf : x ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ)
      (hxg : x ∈ (Hom.domIdeal g : Set (F.Carrier P.toObj))ᶜ),
      ((Hom.toOrderIso f) ⟨x, hxf⟩ : F.Carrier Q.toObj) = (Hom.toOrderIso g) ⟨x, hxg⟩) :
    f = g := Hom.ext hd hi ht

theorem hom_toOrderIso_eq_of_eq {P Q : IncidenceCategory F} {f g : P ⟶ Q} (h : f = g)
    (x : F.Carrier P.toObj) (hxf : x ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ)
    (hxg : x ∈ (Hom.domIdeal g : Set (F.Carrier P.toObj))ᶜ) :
    ((Hom.toOrderIso f) ⟨x, hxf⟩ : F.Carrier Q.toObj) = (Hom.toOrderIso g) ⟨x, hxg⟩ := by
  subst h; rfl

@[simp]
theorem id_domIdeal (P : IncidenceCategory F) : Hom.domIdeal (𝟙 P : P ⟶ P) = ∅ := rfl

@[simp]
theorem id_imgIdeal (P : IncidenceCategory F) : Hom.imgIdeal (𝟙 P : P ⟶ P) = Set.univ := rfl

theorem id_toOrderIso_apply (P : IncidenceCategory F) (x : F.Carrier P.toObj)
    (hx : x ∈ (Hom.domIdeal (𝟙 P : P ⟶ P) : Set (F.Carrier P.toObj))ᶜ) :
    ((Hom.toOrderIso (𝟙 P : P ⟶ P)) ⟨x, hx⟩ : F.Carrier P.toObj) = x := rfl

@[simp]
theorem comp_domIdeal {P Q R : IncidenceCategory F} (f : P ⟶ Q) (g : Q ⟶ R) :
    Hom.domIdeal (f ≫ g) = { x | x ∈ Hom.domIdeal f ∨
      ∃ hx : x ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ,
        ((Hom.toOrderIso f) ⟨x, hx⟩ : F.Carrier Q.toObj) ∈ Hom.domIdeal g } := rfl

@[simp]
theorem comp_imgIdeal {P Q R : IncidenceCategory F} (f : P ⟶ Q) (g : Q ⟶ R) :
    Hom.imgIdeal (f ≫ g) = { z |
      ∃ hz : z ∈ Hom.imgIdeal g,
        ((Hom.toOrderIso g).symm ⟨z, hz⟩ : F.Carrier Q.toObj) ∈ Hom.imgIdeal f } := rfl

theorem comp_toOrderIso_apply {P Q R : IncidenceCategory F} (f : P ⟶ Q) (g : Q ⟶ R)
    (x : F.Carrier P.toObj) (hx : x ∈ (Hom.domIdeal (f ≫ g) : Set (F.Carrier P.toObj))ᶜ)
    (hx₁ : x ∈ (Hom.domIdeal f : Set (F.Carrier P.toObj))ᶜ)
    (hx₂ : ((Hom.toOrderIso f) ⟨x, hx₁⟩ : F.Carrier Q.toObj) ∈
      (Hom.domIdeal g : Set (F.Carrier Q.toObj))ᶜ) :
    ((Hom.toOrderIso (f ≫ g)) ⟨x, hx⟩ : F.Carrier R.toObj) =
      (Hom.toOrderIso g) ⟨((Hom.toOrderIso f) ⟨x, hx₁⟩ : F.Carrier Q.toObj), hx₂⟩ := rfl

/-! ### Zero morphisms, zero object, and isomorphisms -/

/-- The zero morphism `P ⟶ Q` in `IncidenceCategory F`. -/
def zeroHom (P Q : IncidenceCategory F) : P ⟶ Q where
  domIdeal := Set.univ
  imgIdeal := ∅
  isLowerSet_dom := isLowerSet_univ
  isLowerSet_img := isLowerSet_empty
  toOrderIso :=
    @OrderIso.ofIsEmpty ((Set.univ : Set (F.Carrier P.toObj))ᶜ : Set (F.Carrier P.toObj))
      (∅ : Set (F.Carrier Q.toObj)) _ _ ⟨fun x => x.2 trivial⟩ ⟨fun y => y.2⟩
  mem_isoSet := by
    let UCompl : Set (F.Carrier P.toObj) := (Set.univ : Set (F.Carrier P.toObj))ᶜ
    have hP : IsEmpty (F.Carrier (F.convexSub P.toObj UCompl
        isLowerSet_univ.compl.ordConnected)) :=
      ⟨fun u => (F.convexSubEquiv P.toObj UCompl isLowerSet_univ.compl.ordConnected u).2 trivial⟩
    have hQ : IsEmpty (F.Carrier (F.convexSub Q.toObj ∅ isLowerSet_empty.ordConnected)) :=
      ⟨fun v => (F.convexSubEquiv Q.toObj ∅ isLowerSet_empty.ordConnected v).2⟩
    have eP := F.inducedIso_mem_of_eq (P := P.toObj) (Set.compl_univ : UCompl = ∅)
      isLowerSet_univ.compl.ordConnected isLowerSet_empty.ordConnected
    have h1 := F.trans_mem (F.empty_iso_convexSub_empty P.toObj isLowerSet_empty.ordConnected)
      (F.symm_mem eP)
    convert F.trans_mem (F.symm_mem h1)
      (F.empty_iso_convexSub_empty Q.toObj isLowerSet_empty.ordConnected)
    exact OrderIso.ext (funext fun u => isEmptyElim u)

instance instHasZeroMorphisms : HasZeroMorphisms (IncidenceCategory F) where
  zero P Q := ⟨zeroHom P Q⟩
  zero_comp {X Y Z} f := by
    refine hom_ext ?_ ?_ ?_
    · change (IncidenceCategory.comp (zeroHom X Y) f).domIdeal = (zeroHom X Z).domIdeal
      ext x; simp [IncidenceCategory.comp, compDomIdeal, zeroHom]
    · change (IncidenceCategory.comp (zeroHom X Y) f).imgIdeal = (zeroHom X Z).imgIdeal
      ext z; simp [IncidenceCategory.comp, compImgIdeal, zeroHom]
    · intro x hx₁ _
      change x ∈ (IncidenceCategory.comp (zeroHom X Y) f).domIdealᶜ at hx₁
      simp only [IncidenceCategory.comp, compDomIdeal, zeroHom, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Set.mem_univ, not_or] at hx₁
      exact False.elim (hx₁.1 trivial)
  comp_zero {X Y} f Z := by
    refine hom_ext ?_ ?_ ?_
    · change (IncidenceCategory.comp f (zeroHom Y Z)).domIdeal = (zeroHom X Z).domIdeal
      ext a
      simp only [IncidenceCategory.comp, compDomIdeal, zeroHom, Set.mem_univ,
        Set.mem_ofPred_eq, iff_true]
      exact by_cases (fun ha : a ∈ f.domIdeal => Or.inl ha) (fun ha => Or.inr ⟨ha, trivial⟩)
    · change (IncidenceCategory.comp f (zeroHom Y Z)).imgIdeal = (zeroHom X Z).imgIdeal
      ext w; simp [IncidenceCategory.comp, compImgIdeal, zeroHom]
    · intro x hx₁ _
      change x ∈ (IncidenceCategory.comp f (zeroHom Y Z)).domIdealᶜ at hx₁
      simp only [IncidenceCategory.comp, compDomIdeal, zeroHom, Set.mem_univ,
        Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists] at hx₁
      exact False.elim (hx₁.2 hx₁.1 trivial)

@[simp]
theorem zero_domIdeal (P Q : IncidenceCategory F) : Hom.domIdeal (0 : P ⟶ Q) = Set.univ := rfl

@[simp]
theorem zero_imgIdeal (P Q : IncidenceCategory F) : Hom.imgIdeal (0 : P ⟶ Q) = ∅ := rfl

/-- Characterization of zero morphisms by `domIdeal = Set.univ`. -/
theorem eq_zero_iff_domIdeal {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    f = 0 ↔ Hom.domIdeal f = Set.univ := by
  refine ⟨fun h => by rw [h, zero_domIdeal], fun h => ?_⟩
  refine hom_ext h ?_ ?_
  · ext z
    simp only [zero_imgIdeal, Set.mem_empty_iff_false, iff_false]
    intro hz
    have hmem : ((Hom.toOrderIso f).symm ⟨z, hz⟩ : F.Carrier P.toObj) ∈
        (Set.univ : Set (F.Carrier P.toObj)) := trivial
    rw [← h] at hmem
    exact ((Hom.toOrderIso f).symm ⟨z, hz⟩).2 hmem
  · intro x hx₁; rw [h] at hx₁; exact False.elim (hx₁ trivial)

/-- Characterization of zero morphisms by `imgIdeal = ∅`. -/
theorem eq_zero_iff_imgIdeal {P Q : IncidenceCategory F} (f : P ⟶ Q) :
    f = 0 ↔ Hom.imgIdeal f = ∅ := by
  refine ⟨fun h => by rw [h, zero_imgIdeal], fun h => ?_⟩
  rw [eq_zero_iff_domIdeal]
  ext x; simp only [Set.mem_univ, iff_true]; by_contra hx
  have hmem : ((Hom.toOrderIso f) ⟨x, hx⟩ : F.Carrier Q.toObj) ∈ (∅ : Set (F.Carrier Q.toObj)) := by
    rw [← h]; exact ((Hom.toOrderIso f) ⟨x, hx⟩).2
  exact hmem

/-- Construct an isomorphism `P ≅ Q` in `IncidenceCategory F` from an admissible order isomorphism
`e : F.Carrier P.toObj ≃o F.Carrier Q.toObj`. -/
def isoOfOrderIso {P Q : IncidenceCategory F} (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj)
    (he : e ∈ F.isoSet P.toObj Q.toObj) : P ≅ Q where
  hom :=
    { domIdeal := ∅, imgIdeal := Set.univ
      isLowerSet_dom := isLowerSet_empty, isLowerSet_img := isLowerSet_univ
      toOrderIso := (setOrderIsoOfEq (∅ : Set (F.Carrier P.toObj))ᶜ Set.univ Set.compl_empty).trans
        ((univSetOrderIso _).trans (e.trans (univSetOrderIso _).symm))
      mem_isoSet := by
        have h1 := F.inducedIso_mem_of_eq (P := P.toObj) Set.compl_empty
          isLowerSet_empty.compl.ordConnected Set.ordConnected_univ
        have h4 := F.trans_mem (F.trans_mem (F.trans_mem h1 (F.univIso_mem P.toObj)) he)
          (F.symm_mem (F.univIso_mem Q.toObj))
        convert h4 using 1
        ext x; simp [IncidencePosetFamily.univIso] }
  inv :=
    { domIdeal := ∅, imgIdeal := Set.univ
      isLowerSet_dom := isLowerSet_empty, isLowerSet_img := isLowerSet_univ
      toOrderIso := (setOrderIsoOfEq (∅ : Set (F.Carrier Q.toObj))ᶜ Set.univ Set.compl_empty).trans
        ((univSetOrderIso _).trans (e.symm.trans (univSetOrderIso _).symm))
      mem_isoSet := by
        have h1 := F.inducedIso_mem_of_eq (P := Q.toObj) Set.compl_empty
          isLowerSet_empty.compl.ordConnected Set.ordConnected_univ
        have h4 := F.trans_mem
          (F.trans_mem (F.trans_mem h1 (F.univIso_mem Q.toObj)) (F.symm_mem he))
          (F.symm_mem (F.univIso_mem P.toObj))
        convert h4 using 1
        ext x; simp [IncidencePosetFamily.univIso] }
  hom_inv_id := by
    refine hom_ext (by simp) (by simp) (fun x hx₁ _ => ?_)
    rw [comp_toOrderIso_apply _ _ x hx₁ (by simp) (by simp)]
    change e.symm (e x) = x; exact e.symm_apply_apply x
  inv_hom_id := by
    refine hom_ext (by simp) (by simp) (fun x hx₁ _ => ?_)
    rw [comp_toOrderIso_apply _ _ x hx₁ (by simp) (by simp)]
    change e (e.symm x) = x; exact e.apply_symm_apply x

@[simp]
theorem isoOfOrderIso_hom_domIdeal {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj) :
    Hom.domIdeal (isoOfOrderIso e he).hom = ∅ := rfl

@[simp]
theorem isoOfOrderIso_hom_imgIdeal {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj) :
    Hom.imgIdeal (isoOfOrderIso e he).hom = Set.univ := rfl

theorem isoOfOrderIso_hom_apply {P Q : IncidenceCategory F}
    (e : F.Carrier P.toObj ≃o F.Carrier Q.toObj) (he : e ∈ F.isoSet P.toObj Q.toObj)
    (x : F.Carrier P.toObj)
    (hx : x ∈ (Hom.domIdeal (isoOfOrderIso e he).hom : Set (F.Carrier P.toObj))ᶜ) :
    ((Hom.toOrderIso (isoOfOrderIso e he).hom) ⟨x, hx⟩ : F.Carrier Q.toObj) = e x := rfl

/-- The empty poset `⟨F.empty⟩` is a zero object in `IncidenceCategory F`. -/
theorem isZero_empty (F : IncidencePosetFamily.{u, v}) :
    IsZero (⟨F.empty⟩ : IncidenceCategory F) where
  unique_to P :=
    ⟨{ default := 0,
       uniq := fun f => by rw [eq_zero_iff_domIdeal]; ext x; exact isEmptyElim x }⟩
  unique_from P :=
    ⟨{ default := 0,
       uniq := fun f => by rw [eq_zero_iff_imgIdeal]; ext z; exact isEmptyElim z }⟩

instance instHasZeroObject : HasZeroObject (IncidenceCategory F) where
  zero := ⟨⟨F.empty⟩, isZero_empty F⟩

/-- An object `P` in `IncidenceCategory F` is a zero object iff its carrier is empty. -/
theorem isZero_iff_isEmpty (P : IncidenceCategory F) :
    IsZero P ↔ IsEmpty (F.Carrier P.toObj) := by
  constructor
  · intro hP
    have hdom : Hom.domIdeal (0 : P ⟶ P) = Hom.domIdeal (𝟙 P : P ⟶ P) :=
      congrArg Hom.domIdeal (hP.eq_of_src 0 (𝟙 P))
    simp only [zero_domIdeal, id_domIdeal] at hdom
    exact ⟨fun x => by
      have hx : x ∈ (Set.univ : Set (F.Carrier P.toObj)) := trivial
      rw [hdom] at hx; exact hx⟩
  · intro hEmpty
    let e : F.Carrier F.empty ≃o F.Carrier P.toObj :=
      OrderIso.ofIsEmpty (F.Carrier F.empty) (F.Carrier P.toObj)
    have he : e ∈ F.isoSet F.empty P.toObj := by
      have h1 := F.empty_iso_convexSub_empty P.toObj isLowerSet_empty.ordConnected
      have h2 := F.inducedIso_mem_of_eq (P := P.toObj)
        (Set.univ_eq_empty_iff.mpr hEmpty).symm isLowerSet_empty.ordConnected Set.ordConnected_univ
      convert F.trans_mem (F.trans_mem h1 h2) (F.univIso_mem P.toObj)
      exact OrderIso.ext (funext fun x => isEmptyElim x)
    exact (isZero_empty F).of_iso (isoOfOrderIso e he).symm

end CategoryStructure

end IncidenceCategory

end CategoryTheory
