module

public import PaperLib.Algebra.NonAssociative.Truss.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Tactic.Abel

/-!
# Affine Spaces via Abelian Heaps and Affine Maps

This module develops the theory of affine spaces over a ring `k` via abelian heaps
(`AbelianHeap.HeapAffineSpace`), their tangent modules `PaperLib.AbelianHeap.Retract e`,
basepoint-change linear isomorphisms `AbelianHeap.HeapAffineSpace.tangentTransEquiv`,
correspondence with Mathlib's `AddTorsor`, bundled affine maps `AbelianHeap.HeapAffineMap`, their
linear parts, and affine isomorphisms `AbelianHeap.HeapAffineEquiv`, under standard Lean axioms.

## Main declarations

- `AbelianHeap.HeapAffineSpace`, `AbelianHeap.HeapAffineSpace.affAct`,
  `AbelianHeap.HeapAffineSpace.instModuleRetract`,
  `AbelianHeap.HeapAffineSpace.retractAddTorsor`,
  `AbelianHeap.HeapAffineSpace.tangentTransEquiv`,
  `AbelianHeap.HeapAffineSpace.instProd`, `AddTorsor.toHeapAffineSpace`: abelian-heap affine
  spaces, tangent modules via `PaperLib.AbelianHeap.Retract`, translation isomorphisms, products,
  and the `AddTorsor` bridge.
- `AbelianHeap.HeapAffineMap`, `AbelianHeap.HeapAffineMap.linearAt`,
  `AbelianHeap.HeapAffineMap.linearPart`, `AbelianHeap.HeapAffineMap.toAffineMap`,
  `AffineMap.toHeapAffineMap`, `AbelianHeap.HeapAffineEquiv`: bundled affine maps and
  isomorphisms, linear parts, naturality under basepoint translation, and correspondence with
  Mathlib's `AffineMap`.
-/

@[expose] public section

open PaperLib.AbelianHeap

namespace AbelianHeap

/-- An **affine space** over a ring `k` presented by a nonempty abelian heap
(`PaperLib.AbelianHeap α`) and a ternary affine action `affAct : k → α → α → α` satisfying the
Ostermann--Schmidt / Andruszkiewicz--Brzeziński--Radziszewski axioms. -/
class HeapAffineSpace (k : Type*) (α : Type*) [Ring k] extends PaperLib.AbelianHeap α where
  /-- The underlying set of an affine space is nonempty. -/
  nonempty : Nonempty α
  /-- Ternary affine action $(\beta, x, y)$ with base $x$. -/
  affAct : k → α → α → α
  /-- For fixed `c : k` and `x : α`, `affAct c x` is a heap homomorphism. -/
  affAct_heapOp_right : ∀ c : k, ∀ x y z w : α,
    affAct c x (heapOp y z w) = heapOp (affAct c x y) (affAct c x z) (affAct c x w)
  /-- For fixed `x y : α`, `fun c ↦ affAct c x y` is a heap homomorphism from `k`. -/
  affAct_heapOp_left : ∀ a b c : k, ∀ x y : α,
    affAct (a - b + c) x y = heapOp (affAct a x y) (affAct b x y) (affAct c x y)
  /-- Multiplicative identity law: `(1, x, y) = y`. -/
  one_affAct : ∀ x y : α, affAct 1 x y = y
  /-- Multiplicative associativity law: `(a, x, (b, x, y)) = (a * b, x, y)`. -/
  mul_affAct : ∀ a b : k, ∀ x y : α, affAct a x (affAct b x y) = affAct (a * b) x y
  /-- Zero scalar law: `(0, x, y) = x`. -/
  zero_affAct : ∀ x y : α, affAct 0 x y = x
  /-- Base-change law: `(a, x, y) = ⟨(a, z, y), (a, z, x), x⟩`. -/
  affAct_base_change : ∀ a : k, ∀ x y z : α,
    affAct a x y = heapOp (affAct a z y) (affAct a z x) x

namespace HeapAffineSpace

section Basic
variable {k α : Type*} [Ring k] [HeapAffineSpace k α]

/-- Fixing both point arguments equal in `affAct` leaves the basepoint unchanged. -/
@[simp, grind =]
theorem affAct_self (a : k) (x : α) : affAct a x x = x := by
  calc affAct a x x
      = affAct a x (affAct (0 : k) x x) := by rw [zero_affAct]
    _ = affAct (a * 0) x x := mul_affAct a 0 x x
    _ = affAct (0 : k) x x := by rw [mul_zero]
    _ = x := zero_affAct x x

/-- The `k`-module structure on the tangent space `PaperLib.AbelianHeap.Retract e` at `e : α`. -/
instance instModuleRetract (e : α) : Module k (Retract e) where
  smul c x := toRetract e (affAct c e (ofRetract e x))
  one_smul x := Retract.ext (by
    change affAct (1 : k) e (ofRetract e x) = ofRetract e x
    exact one_affAct e (ofRetract e x))
  mul_smul a b x := Retract.ext (by
    change affAct (a * b) e (ofRetract e x) = affAct a e (affAct b e (ofRetract e x))
    exact (mul_affAct a b e (ofRetract e x)).symm)
  smul_zero a := Retract.ext (by
    change affAct a e e = e
    exact affAct_self a e)
  smul_add a x y := Retract.ext (by
    change affAct a e (heapOp (ofRetract e x) e (ofRetract e y)) =
      heapOp (affAct a e (ofRetract e x)) e (affAct a e (ofRetract e y))
    rw [affAct_heapOp_right, affAct_self])
  add_smul a b x := Retract.ext (by
    change affAct (a + b) e (ofRetract e x) =
      heapOp (affAct a e (ofRetract e x)) e (affAct b e (ofRetract e x))
    have h := affAct_heapOp_left a (0 : k) b e (ofRetract e x)
    simpa [sub_zero, zero_affAct] using h)
  zero_smul x := Retract.ext (by
    change affAct (0 : k) e (ofRetract e x) = e
    exact zero_affAct e (ofRetract e x))

/-- Explicit scalar multiplication formula on `Retract e`. -/
@[simp, grind =]
theorem ofRetract_smul (e : α) (c : k) (x : Retract e) :
    ofRetract e (c • x) = affAct c e (ofRetract e x) := rfl

/-- Explicit scalar multiplication formula via `toRetract e`. -/
theorem toRetract_affAct (e : α) (c : k) (x : α) :
    toRetract e (affAct c e x) = c • toRetract e x := rfl

/-- Reconstruction of `affAct c x y` inside `Retract e` as `(1 - c) • x + c • y`. -/
theorem toRetract_affAct_general (e : α) (c : k) (x y : α) :
    toRetract e (affAct c x y) = (1 - c) • toRetract e x + c • toRetract e y := by
  have h1 : affAct c x y = heapOp (affAct c e y) (affAct c e x) x := affAct_base_change c x y e
  have h2 : toRetract e (affAct c x y) =
      c • toRetract e y - c • toRetract e x + toRetract e x := by
    rw [h1, toRetract_heapOp, toRetract_affAct, toRetract_affAct]
  rw [h2, sub_smul, one_smul]
  abel

/-- Explicit reconstruction of `affAct` at an arbitrary basepoint `e`. -/
theorem affAct_eq_ofRetract (e : α) (c : k) (x y : α) :
    affAct c x y = ofRetract e ((1 - c) • toRetract e x + c • toRetract e y) := by
  rw [← toRetract_affAct_general e c x y, ofRetract_toRetract]

/-- The `AddTorsor (Retract e) α` structure induced at any basepoint `e : α`. -/
@[instance_reducible]
def retractAddTorsor (e : α) : AddTorsor (Retract e) α where
  vadd v x := heapOp x e (ofRetract e v)
  zero_vadd x := by
    change heapOp x e e = x
    exact heapOp_self_right x e
  add_vadd u v x := by
    change heapOp x e (heapOp (ofRetract e u) e (ofRetract e v)) =
      heapOp (heapOp x e (ofRetract e v)) e (ofRetract e u)
    apply (toRetract e).injective
    simp only [toRetract_heapOp, toRetract_ofRetract]
    abel
  vsub y x := toRetract e (heapOp y x e)
  vsub_vadd' y x := by
    change heapOp x e (heapOp y x e) = y
    apply (toRetract e).injective
    simp only [toRetract_heapOp, toRetract_self]
    abel
  vadd_vsub' v x := by
    apply Retract.ext
    change heapOp (heapOp x e (ofRetract e v)) x e = ofRetract e v
    apply (toRetract e).injective
    simp only [toRetract_heapOp, toRetract_ofRetract, toRetract_self]
    abel
  nonempty := nonempty k (α := α)

/-- Basepoint-change linear isomorphism $\tau_e^u : T_e \mathfrak{a} \simeq_k T_u \mathfrak{a}$
given by $\tau_e^u(x) = \langle x, e, u \rangle$. -/
def tangentTransEquiv (e u : α) : Retract e ≃ₗ[k] Retract u where
  __ := retractAddEquiv e u
  map_smul' c x := Retract.ext (by
    change heapOp (affAct c e (ofRetract e x)) e u =
      affAct c u (heapOp (ofRetract e x) e u)
    apply (toRetract e).injective
    rw [toRetract_heapOp, toRetract_affAct, toRetract_affAct_general,
      toRetract_heapOp, toRetract_self]
    simp only [toRetract_ofRetract, smul_add, smul_sub, sub_smul, one_smul, smul_zero]
    abel)

@[simp, grind =]
theorem ofRetract_tangentTransEquiv_apply (e u : α) (x : Retract e) :
    ofRetract u (tangentTransEquiv (k := k) e u x) = heapOp (ofRetract e x) e u := rfl

@[simp, grind =]
theorem tangentTransEquiv_symm (e u : α) :
    (tangentTransEquiv (k := k) e u).symm = tangentTransEquiv u e := rfl

@[simp, grind =]
theorem tangentTransEquiv_self (e : α) :
    tangentTransEquiv (k := k) e e = LinearEquiv.refl k (Retract e) := by
  ext x
  apply Retract.ext
  change heapOp (ofRetract e x) e e = ofRetract e x
  exact heapOp_self_right _ _

/-- Basepoint translation is functorial: $\tau_u^v \circ \tau_e^u = \tau_e^v$. -/
theorem tangentTransEquiv_trans (e u v : α) (x : Retract e) :
    tangentTransEquiv (k := k) u v (tangentTransEquiv (k := k) e u x) =
      tangentTransEquiv (k := k) e v x := by
  apply Retract.ext
  change heapOp (heapOp (ofRetract e x) e u) u v = heapOp (ofRetract e x) e v
  exact heapOp_cancel_mid_left _ _ _ _

end Basic

section HeapProduct
variable {T U : Type*} [PaperLib.AbelianHeap T] [PaperLib.AbelianHeap U]

/-- Componentwise `PaperLib.AbelianHeap` structure on the product of two abelian heaps. -/
instance instAbelianHeapProd : PaperLib.AbelianHeap (T × U) where
  heapOp x y z := (heapOp x.1 y.1 z.1, heapOp x.2 y.2 z.2)
  heapOp_assoc _ _ _ _ _ := Prod.ext (heapOp_assoc _ _ _ _ _) (heapOp_assoc _ _ _ _ _)
  heapOp_self_left _ _ := Prod.ext (heapOp_self_left _ _) (heapOp_self_left _ _)
  heapOp_self_right _ _ := Prod.ext (heapOp_self_right _ _) (heapOp_self_right _ _)
  heapOp_comm _ _ _ := Prod.ext (heapOp_comm _ _ _) (heapOp_comm _ _ _)

@[simp, grind =]
theorem prod_heapOp (x y z : T × U) :
    heapOp x y z = (heapOp x.1 y.1 z.1, heapOp x.2 y.2 z.2) := rfl

end HeapProduct

section Product
variable {k α β : Type*} [Ring k] [HeapAffineSpace k α] [HeapAffineSpace k β]

/-- Componentwise `HeapAffineSpace` structure on `α × β`. -/
instance instProd : HeapAffineSpace k (α × β) where
  nonempty := ⟨((HeapAffineSpace.nonempty k (α := α)).some,
    (HeapAffineSpace.nonempty k (α := β)).some)⟩
  affAct c x y := (affAct c x.1 y.1, affAct c x.2 y.2)
  affAct_heapOp_right _ _ _ _ _ := Prod.ext (affAct_heapOp_right _ _ _ _ _)
    (affAct_heapOp_right _ _ _ _ _)
  affAct_heapOp_left _ _ _ _ _ := Prod.ext (affAct_heapOp_left _ _ _ _ _)
    (affAct_heapOp_left _ _ _ _ _)
  one_affAct _ _ := Prod.ext (one_affAct _ _) (one_affAct _ _)
  mul_affAct _ _ _ _ := Prod.ext (mul_affAct _ _ _ _) (mul_affAct _ _ _ _)
  zero_affAct _ _ := Prod.ext (zero_affAct _ _) (zero_affAct _ _)
  affAct_base_change _ _ _ _ := Prod.ext (affAct_base_change _ _ _ _)
    (affAct_base_change _ _ _ _)

@[simp, grind =]
theorem prod_affAct (c : k) (x y : α × β) :
    affAct (k := k) c x y = (affAct c x.1 y.1, affAct c x.2 y.2) := rfl

end Product

end HeapAffineSpace

end AbelianHeap

namespace AddTorsor

/-- Every `AddTorsor V P` over a `k`-module `V` induces an `AbelianHeap.HeapAffineSpace k P` with
`⟨x, y, z⟩ = (x -ᵥ y) +ᵥ z` and `(c, x, y) = c • (y -ᵥ x) +ᵥ x`. -/
@[instance_reducible]
def toHeapAffineSpace (k V P : Type*) [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] : AbelianHeap.HeapAffineSpace k P where
  heapOp x y z := (x -ᵥ y) +ᵥ z
  heapOp_assoc x y z u v := by
    simp only [vadd_vsub_assoc, vadd_vadd]
  heapOp_self_left x y := by simp
  heapOp_self_right x y := by simp
  heapOp_comm x y z := by
    rw [eq_vadd_iff_vsub_eq, vadd_vsub_assoc, add_comm, vsub_add_vsub_cancel]
  nonempty := AddTorsor.nonempty
  affAct c x y := c • (y -ᵥ x) +ᵥ x
  affAct_heapOp_right c x y z w := by
    simp only [vadd_vsub_assoc, vadd_vadd, vsub_vadd_eq_vsub_sub, vsub_self]
    congr 1
    rw [← vsub_sub_vsub_cancel_right y z x, smul_add, smul_sub]
    abel
  affAct_heapOp_left a b c x y := by
    simp only [vadd_vsub_assoc, vadd_vadd, vsub_vadd_eq_vsub_sub, vsub_self]
    congr 1
    rw [add_smul, sub_smul]
    abel
  one_affAct x y := by simp
  mul_affAct a b x y := by simp [smul_smul]
  zero_affAct x y := by simp
  affAct_base_change a x y z := by
    simp only [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, vsub_self]
    congr 1
    rw [← vsub_sub_vsub_cancel_right y x z, smul_sub]
    abel

@[simp]
theorem toHeapAffineSpace_heapOp {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] (x y z : P) :
    @PaperLib.AbelianHeap.heapOp P (@AbelianHeap.HeapAffineSpace.toAbelianHeap k P _
      (AddTorsor.toHeapAffineSpace k V P)) x y z = (x -ᵥ y) +ᵥ z := by rfl

@[simp]
theorem toHeapAffineSpace_affAct {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] (c : k) (x y : P) :
    @AbelianHeap.HeapAffineSpace.affAct k P _ (AddTorsor.toHeapAffineSpace k V P) c x y =
      c • (y -ᵥ x) +ᵥ x := by rfl

end AddTorsor

namespace AbelianHeap

/-- An **affine map** between `HeapAffineSpace`s preserves both the abelian heap operation and the
ternary affine action. -/
@[ext]
structure HeapAffineMap (k α β : Type*) [Ring k] [HeapAffineSpace k α]
    [HeapAffineSpace k β] where
  /-- Underlying function of an affine map. -/
  toFun : α → β
  /-- Preservation of the ternary heap operation. -/
  map_heapOp' : ∀ x y z : α, toFun (heapOp x y z) = heapOp (toFun x) (toFun y) (toFun z)
  /-- Preservation of the ternary affine action. -/
  map_affAct' : ∀ c : k, ∀ x y : α,
    toFun (HeapAffineSpace.affAct c x y) = HeapAffineSpace.affAct c (toFun x) (toFun y)

namespace HeapAffineMap

variable {k α β γ : Type*} [Ring k] [HeapAffineSpace k α] [HeapAffineSpace k β]
  [HeapAffineSpace k γ]

/-- Coercion of a `HeapAffineMap` to a function. -/
instance instFunLike : FunLike (HeapAffineMap k α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem toFun_eq_coe (f : HeapAffineMap k α β) : f.toFun = f := rfl

@[simp, grind =]
theorem coe_mk (f : α → β) (h₁ h₂) :
    ((⟨f, h₁, h₂⟩ : HeapAffineMap k α β) : α → β) = f := rfl

@[simp, grind =]
theorem map_heapOp (f : HeapAffineMap k α β) (x y z : α) :
    f (heapOp x y z) = heapOp (f x) (f y) (f z) := f.map_heapOp' x y z

@[simp, grind =]
theorem map_affAct (f : HeapAffineMap k α β) (c : k) (x y : α) :
    f (HeapAffineSpace.affAct c x y) = HeapAffineSpace.affAct c (f x) (f y) := f.map_affAct' c x y

variable (k α) in
/-- Identity affine map on `α`. -/
def id : HeapAffineMap k α α :=
  ⟨fun x ↦ x, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

variable (k α) in
/-- Definitional equality for `HeapAffineMap.id`. -/
theorem id_def : HeapAffineMap.id k α = ⟨fun x ↦ x, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem id_apply (x : α) : HeapAffineMap.id k α x = x := rfl

/-- Composition of affine maps. -/
def comp (g : HeapAffineMap k β γ) (f : HeapAffineMap k α β) : HeapAffineMap k α γ where
  toFun x := g (f x)
  map_heapOp' x y z := by rw [map_heapOp, map_heapOp]
  map_affAct' c x y := by rw [map_affAct, map_affAct]

@[simp, grind =]
theorem comp_apply (g : HeapAffineMap k β γ) (f : HeapAffineMap k α β) (x : α) :
    g.comp f x = g (f x) := rfl

@[simp, grind =]
theorem comp_id (f : HeapAffineMap k α β) : f.comp (HeapAffineMap.id k α) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =]
theorem id_comp (f : HeapAffineMap k α β) : (HeapAffineMap.id k β).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Composition of affine maps is associative. -/
theorem comp_assoc {δ : Type*} [HeapAffineSpace k δ] (h : HeapAffineMap k γ δ)
    (g : HeapAffineMap k β γ) (f : HeapAffineMap k α β) :
    h.comp (g.comp f) = (h.comp g).comp f := DFunLike.ext _ _ fun _ ↦ rfl

variable (k α) in
/-- Constant affine map sending every point of `α` to `b : β`. -/
def const (b : β) : HeapAffineMap k α β where
  toFun _ := b
  map_heapOp' _ _ _ := (heapOp_idem b).symm
  map_affAct' c _ _ := (HeapAffineSpace.affAct_self c b).symm

@[simp, grind =]
theorem const_apply (b : β) (x : α) : HeapAffineMap.const k α b x = b := rfl

/-- Linear part of `f : HeapAffineMap k α β` at `e : α`, as a `k`-linear map
`Retract e →ₗ[k] Retract (f e)`. -/
def linearAt (f : HeapAffineMap k α β) (e : α) : Retract e →ₗ[k] Retract (f e) where
  toFun x := toRetract (f e) (f (ofRetract e x))
  map_add' x y := Retract.ext (by
    change f (heapOp (ofRetract e x) e (ofRetract e y)) =
      heapOp (f (ofRetract e x)) (f e) (f (ofRetract e y))
    exact f.map_heapOp _ _ _)
  map_smul' c x := Retract.ext (by
    change f (HeapAffineSpace.affAct c e (ofRetract e x)) =
      HeapAffineSpace.affAct c (f e) (f (ofRetract e x))
    exact f.map_affAct c _ _)

@[simp, grind =]
theorem ofRetract_linearAt_apply (f : HeapAffineMap k α β) (e : α) (x : Retract e) :
    ofRetract (f e) (f.linearAt e x) = f (ofRetract e x) := rfl

/-- The linear part `R_o(x) = ⟨o, f o, f x⟩` of an endomap `f : HeapAffineMap k α α` as a
`k`-linear endomorphism of `Retract o`. -/
def linearPart (o : α) (f : HeapAffineMap k α α) : Module.End k (Retract o) :=
  (HeapAffineSpace.tangentTransEquiv (k := k) (f o) o).toLinearMap.comp (f.linearAt o)

@[simp, grind =]
theorem ofRetract_linearPart_apply (o : α) (f : HeapAffineMap k α α) (x : Retract o) :
    ofRetract o (f.linearPart o x) = heapOp o (f o) (f (ofRetract o x)) := by
  change heapOp (f (ofRetract o x)) (f o) o = heapOp o (f o) (f (ofRetract o x))
  exact heapOp_comm _ _ _

/-- Naturality of the linear part under basepoint translation: `R_q ∘ τ_o^q = τ_o^q ∘ R_o`. -/
theorem linearPart_tangentTransEquiv (o q : α) (f : HeapAffineMap k α α) (x : Retract o) :
    f.linearPart q (HeapAffineSpace.tangentTransEquiv (k := k) o q x) =
      HeapAffineSpace.tangentTransEquiv (k := k) o q (f.linearPart o x) := by
  apply Retract.ext
  simp only [ofRetract_linearPart_apply, HeapAffineSpace.ofRetract_tangentTransEquiv_apply]
  apply (toRetract o).injective
  simp only [toRetract_heapOp, f.map_heapOp, toRetract_self]
  abel

/-- Reinterpret `f : HeapAffineMap k α β` as a Mathlib `AffineMap k α β` with respect to
`retractAddTorsor e` and `retractAddTorsor (f e)`. -/
def toAffineMap (f : HeapAffineMap k α β) (e : α) :
    let _ := HeapAffineSpace.retractAddTorsor (k := k) e
    let _ := HeapAffineSpace.retractAddTorsor (k := k) (f e)
    α →ᵃ[k] β :=
  let _ := HeapAffineSpace.retractAddTorsor (k := k) e
  let _ := HeapAffineSpace.retractAddTorsor (k := k) (f e)
  { toFun := f
    linear := f.linearAt e
    map_vadd' := fun p v ↦ by
      change f (heapOp p e (ofRetract e v)) = heapOp (f p) (f e) (f (ofRetract e v))
      exact f.map_heapOp p e (ofRetract e v) }

@[simp, grind =]
theorem coe_toAffineMap (f : HeapAffineMap k α β) (e : α) :
    ⇑(f.toAffineMap e) = f := rfl

end HeapAffineMap

/-- A bundled **affine isomorphism** between `HeapAffineSpace`s. -/
@[ext]
structure HeapAffineEquiv (k α β : Type*) [Ring k] [HeapAffineSpace k α]
    [HeapAffineSpace k β] extends α ≃ β where
  /-- Preservation of the ternary heap operation. -/
  map_heapOp' : ∀ x y z : α, toEquiv (heapOp x y z) = heapOp (toEquiv x) (toEquiv y) (toEquiv z)
  /-- Preservation of the ternary affine action. -/
  map_affAct' : ∀ c : k, ∀ x y : α,
    toEquiv (HeapAffineSpace.affAct c x y) =
      HeapAffineSpace.affAct c (toEquiv x) (toEquiv y)

namespace HeapAffineEquiv

variable {k α β : Type*} [Ring k] [HeapAffineSpace k α] [HeapAffineSpace k β]

/-- Coercion to `HeapAffineMap`. -/
def toHeapAffineMap (e : HeapAffineEquiv k α β) : HeapAffineMap k α β :=
  ⟨e.toEquiv, e.map_heapOp', e.map_affAct'⟩

/-- Equivalence-like coercion for `HeapAffineEquiv`. -/
instance instEquivLike : EquivLike (HeapAffineEquiv k α β) α β where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; simp only [mk.injEq]; exact Equiv.coe_fn_injective h

@[simp, grind =]
theorem coe_toHeapAffineMap (e : HeapAffineEquiv k α β) : ⇑e.toHeapAffineMap = e := rfl

@[simp, grind =]
theorem map_heapOp (e : HeapAffineEquiv k α β) (x y z : α) :
    e (heapOp x y z) = heapOp (e x) (e y) (e z) := e.map_heapOp' x y z

@[simp, grind =]
theorem map_affAct (e : HeapAffineEquiv k α β) (c : k) (x y : α) :
    e (HeapAffineSpace.affAct c x y) = HeapAffineSpace.affAct c (e x) (e y) := e.map_affAct' c x y

variable (k α) in
/-- Identity affine equivalence. -/
def refl : HeapAffineEquiv k α α :=
  ⟨Equiv.refl α, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem refl_apply (x : α) : refl k α x = x := rfl

/-- Inverse affine equivalence. -/
def symm (e : HeapAffineEquiv k α β) : HeapAffineEquiv k β α where
  toEquiv := e.toEquiv.symm
  map_heapOp' x y z := e.toEquiv.injective (by
    rw [e.map_heapOp', Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_affAct' c x y := e.toEquiv.injective (by
    rw [e.map_affAct', Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])

@[simp, grind =]
theorem apply_symm_apply (e : HeapAffineEquiv k α β) (y : β) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : HeapAffineEquiv k α β) (x : α) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Composition of affine equivalences. -/
def trans {γ : Type*} [HeapAffineSpace k γ] (e₁ : HeapAffineEquiv k α β)
    (e₂ : HeapAffineEquiv k β γ) : HeapAffineEquiv k α γ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_heapOp' x y z := by
    change e₂ (e₁ (heapOp x y z)) = heapOp (e₂ (e₁ x)) (e₂ (e₁ y)) (e₂ (e₁ z))
    rw [e₁.map_heapOp, e₂.map_heapOp]
  map_affAct' c x y := by
    change e₂ (e₁ (HeapAffineSpace.affAct c x y)) =
      HeapAffineSpace.affAct c (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_affAct, e₂.map_affAct]

@[simp, grind =]
theorem trans_apply {γ : Type*} [HeapAffineSpace k γ] (e₁ : HeapAffineEquiv k α β)
    (e₂ : HeapAffineEquiv k β γ) (x : α) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end HeapAffineEquiv

end AbelianHeap

namespace AffineMap

/-- Reinterpret a Mathlib `AffineMap k P₁ P₂` as an `AbelianHeap.HeapAffineMap k P₁ P₂` via
`AddTorsor.toHeapAffineSpace`. -/
def toHeapAffineMap {k V₁ P₁ V₂ P₂ : Type*} [Ring k] [AddCommGroup V₁] [Module k V₁]
    [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂] (f : P₁ →ᵃ[k] P₂) :
    @AbelianHeap.HeapAffineMap k P₁ P₂ _ (AddTorsor.toHeapAffineSpace k V₁ P₁)
      (AddTorsor.toHeapAffineSpace k V₂ P₂) :=
  @AbelianHeap.HeapAffineMap.mk k P₁ P₂ _ (AddTorsor.toHeapAffineSpace k V₁ P₁)
    (AddTorsor.toHeapAffineSpace k V₂ P₂) f
    (fun x y z ↦ by
      rw [AddTorsor.toHeapAffineSpace_heapOp, AddTorsor.toHeapAffineSpace_heapOp,
        f.map_vadd, f.linear_apply_vsub])
    (fun c x y ↦ by
      rw [AddTorsor.toHeapAffineSpace_affAct, AddTorsor.toHeapAffineSpace_affAct,
        f.map_vadd, LinearMap.map_smul, f.linear_apply_vsub])

@[simp, grind =]
theorem coe_toHeapAffineMap {k V₁ P₁ V₂ P₂ : Type*} [Ring k] [AddCommGroup V₁]
    [Module k V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (f : P₁ →ᵃ[k] P₂) :
    ⇑f.toHeapAffineMap = f := rfl

end AffineMap
