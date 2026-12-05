module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs

import TauCeti.Algebra.Ring.Associator

/-!
# Akivis Algebras, Commutator–Associator Functor, and Lie-Admissibility

An Akivis ring `(A, +, ⁅·, ·⁆, akivisAssoc)` pairs a skew-symmetric bi-additive bracket with a
tri-additive ternary associator governed by the Teichmüller–Akivis identity. Every nonassociative
ring yields an Akivis ring via the commutator `⁅x, y⁆ = x * y - y * x` and associator
`(x * y) * z - x * (y * z)`, every Lie ring embeds as an Akivis ring with vanishing ternary
associator, and Lie-admissibility is equivalent to vanishing of the six-term associator alternation
and of the commutator Jacobian.

## Main declarations

- `AkivisRing`, `AkivisAlgebra`, `akivisAssoc`, `AkivisHom`, `AkivisEquiv`: Akivis rings and
  `R`-algebras governed by the Teichmüller–Akivis identity, with bundled `R`-linear morphisms and
  equivalences.
- `CommutatorAkivis`, `CommutatorAkivis.mapNonUnitalAlgHom`,
  `CommutatorAkivis.mapNonUnitalRingHom`, `LieAkivis`: commutator–associator Akivis functor and
  zero-associator Lie–Akivis embedding.
- `commutator_jacobian_eq_associator_sum`, `associator_sum_eq_iff_commutator_jacobian_eq_zero`,
  `commutator_jacobian_eq_zero_iff_leibniz`, `nonempty_lieAdmissibleRing_iff`,
  `lieAdmissibleRingOfJacobian`: Teichmüller–Akivis commutator identity and three-way
  characterization of Lie-admissibility.
-/

@[expose] public section

universe u v w w₁

/-! ### 1. Akivis rings, Akivis algebras, and bundled morphisms -/

/-- An *Akivis ring* is an additive commutative group `A` equipped with a bi-additive binary
bracket `⁅·, ·⁆` satisfying `⁅x, x⁆ = 0` and a tri-additive ternary operation `akivisAssoc`
satisfying the Teichmüller–Akivis identity. -/
class AkivisRing (A : Type u) extends AddCommGroup A, Bracket A A where
  /-- Ternary associator operation `[-, -, -] : A → A → A → A` of an Akivis ring. -/
  akivisAssoc : A → A → A → A
  /-- Left additivity of the Akivis bracket. -/
  protected add_lie : ∀ x y z : A, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  /-- Right additivity of the Akivis bracket. -/
  protected lie_add : ∀ x y z : A, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  /-- Vanishing of the Akivis bracket on equal arguments. -/
  protected lie_self : ∀ x : A, ⁅x, x⁆ = 0
  /-- Additivity of `akivisAssoc` in its first argument. -/
  protected add_akivisAssoc : ∀ x₁ x₂ y z : A,
    akivisAssoc (x₁ + x₂) y z = akivisAssoc x₁ y z + akivisAssoc x₂ y z
  /-- Additivity of `akivisAssoc` in its second argument. -/
  protected akivisAssoc_add_middle : ∀ x y₁ y₂ z : A,
    akivisAssoc x (y₁ + y₂) z = akivisAssoc x y₁ z + akivisAssoc x y₂ z
  /-- Additivity of `akivisAssoc` in its third argument. -/
  protected akivisAssoc_add : ∀ x y z₁ z₂ : A,
    akivisAssoc x y (z₁ + z₂) = akivisAssoc x y z₁ + akivisAssoc x y z₂
  /-- Teichmüller–Akivis identity relating the cyclic Jacobian to `akivisAssoc`. -/
  protected teichmuller_akivis : ∀ x y z : A,
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ =
      akivisAssoc x y z + akivisAssoc y z x + akivisAssoc z x y -
        akivisAssoc y x z - akivisAssoc x z y - akivisAssoc z y x

/-- An *Akivis algebra* over a commutative ring `R` is an Akivis ring `A` carrying an `R`-module
structure for which `⁅·, ·⁆` is `R`-bilinear and `akivisAssoc` is `R`-trilinear. -/
@[ext]
class AkivisAlgebra (R : Type u) (A : Type v) [CommRing R] [AkivisRing A] extends Module R A where
  /-- Left `R`-linearity of the Akivis bracket. -/
  protected smul_lie : ∀ (r : R) (x y : A), ⁅r • x, y⁆ = r • ⁅x, y⁆
  /-- Right `R`-linearity of the Akivis bracket. -/
  protected lie_smul : ∀ (r : R) (x y : A), ⁅x, r • y⁆ = r • ⁅x, y⁆
  /-- `R`-linearity of `akivisAssoc` in its first argument. -/
  protected smul_akivisAssoc : ∀ (r : R) (x y z : A),
    AkivisRing.akivisAssoc (r • x) y z = r • AkivisRing.akivisAssoc x y z
  /-- `R`-linearity of `akivisAssoc` in its second argument. -/
  protected akivisAssoc_smul_middle : ∀ (r : R) (x y z : A),
    AkivisRing.akivisAssoc x (r • y) z = r • AkivisRing.akivisAssoc x y z
  /-- `R`-linearity of `akivisAssoc` in its third argument. -/
  protected akivisAssoc_smul : ∀ (r : R) (x y z : A),
    AkivisRing.akivisAssoc x y (r • z) = r • AkivisRing.akivisAssoc x y z

/-- Ternary associator operation `akivisAssoc x y z` of an Akivis ring. -/
abbrev akivisAssoc {A : Type*} [AkivisRing A] : A → A → A → A := AkivisRing.akivisAssoc

namespace AkivisRing

variable {A : Type*} [AkivisRing A]

/-- Left additivity of the bracket in an Akivis ring. -/
@[simp, grind =] theorem add_lie_eq (x y z : A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  AkivisRing.add_lie x y z

/-- Right additivity of the bracket in an Akivis ring. -/
@[simp, grind =] theorem lie_add_eq (x y z : A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  AkivisRing.lie_add x y z

/-- Vanishing of the bracket on equal arguments in an Akivis ring. -/
@[simp, grind =] theorem lie_self_eq (x : A) : ⁅x, x⁆ = 0 := AkivisRing.lie_self x

/-- Vanishing of the Akivis bracket with `0` on the left. -/
@[simp, grind =] theorem zero_lie (x : A) : ⁅(0 : A), x⁆ = 0 :=
  add_left_cancel (by rw [← add_lie_eq, zero_add, add_zero])

/-- Vanishing of the Akivis bracket with `0` on the right. -/
@[simp, grind =] theorem lie_zero (x : A) : ⁅x, (0 : A)⁆ = 0 :=
  add_left_cancel (by rw [← lie_add_eq, zero_add, add_zero])

/-- Compatibility of the Akivis bracket with negation in its first argument. -/
@[simp, grind =] theorem neg_lie (x y : A) : ⁅-x, y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_lie_eq, neg_add_cancel, zero_lie]

/-- Compatibility of the Akivis bracket with negation in its second argument. -/
@[simp, grind =] theorem lie_neg (x y : A) : ⁅x, -y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← lie_add_eq, neg_add_cancel, lie_zero]

/-- Compatibility of the Akivis bracket with subtraction in its first argument. -/
@[simp, grind =] theorem sub_lie (x y z : A) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [sub_eq_add_neg, add_lie_eq, neg_lie, ← sub_eq_add_neg]

/-- Compatibility of the Akivis bracket with subtraction in its second argument. -/
@[simp, grind =] theorem lie_sub (x y z : A) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  rw [sub_eq_add_neg, lie_add_eq, lie_neg, ← sub_eq_add_neg]

/-- Skew-symmetry `⁅x, y⁆ = -⁅y, x⁆` of the bracket in an Akivis ring. -/
theorem lie_skew (x y : A) : -⁅y, x⁆ = ⁅x, y⁆ := by
  symm; refine eq_neg_of_add_eq_zero_left ?_
  have h := lie_self_eq (x + y)
  rwa [add_lie_eq, lie_add_eq, lie_add_eq, lie_self_eq, lie_self_eq, zero_add, add_zero] at h

/-- Adding swapped brackets vanishes in an Akivis ring: `⁅x, y⁆ + ⁅y, x⁆ = 0`. -/
@[simp, grind =] theorem lie_add_swap (x y : A) : ⁅x, y⁆ + ⁅y, x⁆ = 0 := by
  rw [← lie_skew y x, add_neg_cancel]

/-- Additivity of `akivisAssoc` in its first argument. -/
@[simp, grind =] theorem add_akivisAssoc_eq (x₁ x₂ y z : A) :
    akivisAssoc (x₁ + x₂) y z = akivisAssoc x₁ y z + akivisAssoc x₂ y z :=
  AkivisRing.add_akivisAssoc x₁ x₂ y z

/-- Additivity of `akivisAssoc` in its second argument. -/
@[simp, grind =] theorem akivisAssoc_add_middle_eq (x y₁ y₂ z : A) :
    akivisAssoc x (y₁ + y₂) z = akivisAssoc x y₁ z + akivisAssoc x y₂ z :=
  AkivisRing.akivisAssoc_add_middle x y₁ y₂ z

/-- Additivity of `akivisAssoc` in its third argument. -/
@[simp, grind =] theorem akivisAssoc_add_eq (x y z₁ z₂ : A) :
    akivisAssoc x y (z₁ + z₂) = akivisAssoc x y z₁ + akivisAssoc x y z₂ :=
  AkivisRing.akivisAssoc_add x y z₁ z₂

/-- Vanishing of `akivisAssoc` when its first argument is `0`. -/
@[simp, grind =] theorem zero_akivisAssoc (y z : A) : akivisAssoc (0 : A) y z = 0 :=
  add_left_cancel (by rw [← add_akivisAssoc_eq, zero_add, add_zero])

/-- Vanishing of `akivisAssoc` when its second argument is `0`. -/
@[simp, grind =] theorem akivisAssoc_zero_middle (x z : A) : akivisAssoc x (0 : A) z = 0 :=
  add_left_cancel (by rw [← akivisAssoc_add_middle_eq, zero_add, add_zero])

/-- Vanishing of `akivisAssoc` when its third argument is `0`. -/
@[simp, grind =] theorem akivisAssoc_zero (x y : A) : akivisAssoc x y (0 : A) = 0 :=
  add_left_cancel (by rw [← akivisAssoc_add_eq, zero_add, add_zero])

/-- Compatibility of `akivisAssoc` with negation in its first argument. -/
@[simp, grind =] theorem neg_akivisAssoc (x y z : A) :
    akivisAssoc (-x) y z = -akivisAssoc x y z :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_akivisAssoc_eq, neg_add_cancel, zero_akivisAssoc]

/-- Compatibility of `akivisAssoc` with negation in its second argument. -/
@[simp, grind =] theorem akivisAssoc_neg_middle (x y z : A) :
    akivisAssoc x (-y) z = -akivisAssoc x y z :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← akivisAssoc_add_middle_eq, neg_add_cancel, akivisAssoc_zero_middle]

/-- Compatibility of `akivisAssoc` with negation in its third argument. -/
@[simp, grind =] theorem akivisAssoc_neg (x y z : A) :
    akivisAssoc x y (-z) = -akivisAssoc x y z :=
  eq_neg_of_add_eq_zero_left <| by rw [← akivisAssoc_add_eq, neg_add_cancel, akivisAssoc_zero]

/-- Compatibility of `akivisAssoc` with subtraction in its first argument. -/
@[simp, grind =] theorem sub_akivisAssoc (x₁ x₂ y z : A) :
    akivisAssoc (x₁ - x₂) y z = akivisAssoc x₁ y z - akivisAssoc x₂ y z := by
  rw [sub_eq_add_neg, add_akivisAssoc_eq, neg_akivisAssoc, ← sub_eq_add_neg]

/-- Compatibility of `akivisAssoc` with subtraction in its second argument. -/
@[simp, grind =] theorem akivisAssoc_sub_middle (x y₁ y₂ z : A) :
    akivisAssoc x (y₁ - y₂) z = akivisAssoc x y₁ z - akivisAssoc x y₂ z := by
  rw [sub_eq_add_neg, akivisAssoc_add_middle_eq, akivisAssoc_neg_middle, ← sub_eq_add_neg]

/-- Compatibility of `akivisAssoc` with subtraction in its third argument. -/
@[simp, grind =] theorem akivisAssoc_sub (x y z₁ z₂ : A) :
    akivisAssoc x y (z₁ - z₂) = akivisAssoc x y z₁ - akivisAssoc x y z₂ := by
  rw [sub_eq_add_neg, akivisAssoc_add_eq, akivisAssoc_neg, ← sub_eq_add_neg]

/-- Teichmüller–Akivis identity in an Akivis ring. -/
theorem teichmuller_akivis_eq (x y z : A) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ =
      akivisAssoc x y z + akivisAssoc y z x + akivisAssoc z x y -
        akivisAssoc y x z - akivisAssoc x z y - akivisAssoc z y x :=
  AkivisRing.teichmuller_akivis x y z

/-- Every Akivis ring is canonically an Akivis algebra over `ℤ`. -/
instance instAkivisAlgebraInt : AkivisAlgebra ℤ A where
  smul_lie n x y :=
    AddMonoidHom.map_zsmul ⟨⟨fun a ↦ ⁅a, y⁆, zero_lie y⟩, fun a b ↦ add_lie_eq a b y⟩ n x
  lie_smul n x y :=
    AddMonoidHom.map_zsmul ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun a b ↦ lie_add_eq x a b⟩ n y
  smul_akivisAssoc n x y z := AddMonoidHom.map_zsmul
    ⟨⟨fun a ↦ akivisAssoc a y z, zero_akivisAssoc y z⟩, fun a b ↦ add_akivisAssoc_eq a b y z⟩ n x
  akivisAssoc_smul_middle n x y z := AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ akivisAssoc x b z, akivisAssoc_zero_middle x z⟩,
      fun a b ↦ akivisAssoc_add_middle_eq x a b z⟩ n y
  akivisAssoc_smul n x y z := AddMonoidHom.map_zsmul
    ⟨⟨fun c ↦ akivisAssoc x y c, akivisAssoc_zero x y⟩, fun a b ↦ akivisAssoc_add_eq x y a b⟩ n z

end AkivisRing

namespace AkivisAlgebra

variable {R A : Type*} [CommRing R] [AkivisRing A] [AkivisAlgebra R A]

/-- Left `R`-linearity of the bracket in an Akivis `R`-algebra. -/
@[simp, grind =] theorem smul_lie_eq (r : R) (x y : A) : ⁅r • x, y⁆ = r • ⁅x, y⁆ :=
  AkivisAlgebra.smul_lie r x y

/-- Right `R`-linearity of the bracket in an Akivis `R`-algebra. -/
@[simp, grind =] theorem lie_smul_eq (r : R) (x y : A) : ⁅x, r • y⁆ = r • ⁅x, y⁆ :=
  AkivisAlgebra.lie_smul r x y

/-- `R`-linearity of `akivisAssoc` in its first argument. -/
@[simp, grind =] theorem smul_akivisAssoc_eq (r : R) (x y z : A) :
    akivisAssoc (r • x) y z = r • akivisAssoc x y z := AkivisAlgebra.smul_akivisAssoc r x y z

/-- `R`-linearity of `akivisAssoc` in its second argument. -/
@[simp, grind =] theorem akivisAssoc_smul_middle_eq (r : R) (x y z : A) :
    akivisAssoc x (r • y) z = r • akivisAssoc x y z := AkivisAlgebra.akivisAssoc_smul_middle r x y z

/-- `R`-linearity of `akivisAssoc` in its third argument. -/
@[simp, grind =] theorem akivisAssoc_smul_eq (r : R) (x y z : A) :
    akivisAssoc x y (r • z) = r • akivisAssoc x y z := AkivisAlgebra.akivisAssoc_smul r x y z

end AkivisAlgebra

/-- An `R`-linear homomorphism of Akivis `R`-algebras preserving both `⁅·, ·⁆` and `akivisAssoc`. -/
structure AkivisHom (R : Type u) (A : Type v) (B : Type w) [CommRing R]
    [AkivisRing A] [AkivisAlgebra R A] [AkivisRing B] [AkivisAlgebra R B] extends A →ₗ[R] B where
  /-- Compatibility of an Akivis homomorphism with the binary bracket. -/
  map_lie' : ∀ x y : A, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆
  /-- Compatibility of an Akivis homomorphism with `akivisAssoc`. -/
  map_akivisAssoc' : ∀ x y z : A,
    toFun (akivisAssoc x y z) = akivisAssoc (toFun x) (toFun y) (toFun z)

namespace AkivisHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
  [AkivisRing A] [AkivisAlgebra R A] [AkivisRing B] [AkivisAlgebra R B]
  [AkivisRing C] [AkivisAlgebra R C]

attribute [coe] AkivisHom.toLinearMap

/-- Coercion from an Akivis algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (AkivisHom R A B) (A →ₗ[R] B) := ⟨AkivisHom.toLinearMap⟩

/-- `FunLike` instance on `AkivisHom`. -/
instance instFunLike : FunLike (AkivisHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `AkivisHom`. -/
instance instLinearMapClass : LinearMapClass (AkivisHom R A B) R A B where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Coercing an `AkivisHom` to a linear map preserves its underlying function. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : AkivisHom R A B) : ⇑(f : A →ₗ[R] B) = f := rfl

/-- An Akivis homomorphism preserves the binary bracket. -/
@[simp, grind =] theorem map_lie (f : AkivisHom R A B) (x y : A) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y

/-- An Akivis homomorphism preserves the ternary associator `akivisAssoc`. -/
@[simp, grind =] theorem map_akivisAssoc (f : AkivisHom R A B) (x y z : A) :
    f (akivisAssoc x y z) = akivisAssoc (f x) (f y) (f z) := f.map_akivisAssoc' x y z

/-- Extensionality for `AkivisHom`: two homomorphisms agreeing pointwise are equal. -/
@[ext] theorem ext {f g : AkivisHom R A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity homomorphism on an Akivis `R`-algebra. -/
def id : AkivisHom R A A := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Application of `AkivisHom.id` to an element. -/
@[simp, grind =] theorem id_apply (x : A) : (id : AkivisHom R A A) x = x := rfl

/-- Zero homomorphism between Akivis `R`-algebras. -/
instance instZero : Zero (AkivisHom R A B) :=
  ⟨{ toLinearMap := 0, map_lie' := fun _ _ ↦ by simp, map_akivisAssoc' := fun _ _ _ ↦ by simp }⟩

/-- Application of the zero `AkivisHom` to an element. -/
@[simp, grind =] theorem zero_apply (x : A) : (0 : AkivisHom R A B) x = 0 := rfl

/-- Default inhabited witness `0` on `AkivisHom R A B`. -/
instance instInhabited : Inhabited (AkivisHom R A B) := ⟨0⟩

/-- Composition of Akivis `R`-algebra homomorphisms. -/
def comp (f : AkivisHom R B C) (g : AkivisHom R A B) : AkivisHom R A C :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Pointwise evaluation of a composition of Akivis homomorphisms. -/
@[simp, grind =] theorem comp_apply (f : AkivisHom R B C) (g : AkivisHom R A B) (x : A) :
    f.comp g x = f (g x) := rfl

/-- Right identity law for composition of Akivis homomorphisms. -/
@[simp] theorem comp_id (f : AkivisHom R A B) : f.comp id = f := ext fun _ ↦ rfl

/-- Left identity law for composition of Akivis homomorphisms. -/
@[simp] theorem id_comp (f : AkivisHom R A B) : id.comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition of Akivis `R`-algebra homomorphisms. -/
theorem comp_assoc {D : Type*} [AkivisRing D] [AkivisAlgebra R D]
    (f : AkivisHom R C D) (g : AkivisHom R B C) (h : AkivisHom R A B) :
    (f.comp g).comp h = f.comp (g.comp h) := ext fun _ ↦ rfl

end AkivisHom

/-- An `R`-linear isomorphism of Akivis `R`-algebras preserving both `⁅·, ·⁆` and `akivisAssoc`. -/
structure AkivisEquiv (R : Type u) (A : Type v) (B : Type w) [CommRing R]
    [AkivisRing A] [AkivisAlgebra R A] [AkivisRing B] [AkivisAlgebra R B] extends A ≃ₗ[R] B where
  /-- Compatibility of an Akivis equivalence with the binary bracket. -/
  map_lie' : ∀ x y : A, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆
  /-- Compatibility of an Akivis equivalence with `akivisAssoc`. -/
  map_akivisAssoc' : ∀ x y z : A,
    toFun (akivisAssoc x y z) = akivisAssoc (toFun x) (toFun y) (toFun z)

namespace AkivisEquiv

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
  [AkivisRing A] [AkivisAlgebra R A] [AkivisRing B] [AkivisAlgebra R B]
  [AkivisRing C] [AkivisAlgebra R C]

/-- Underlying `AkivisHom` of an `AkivisEquiv`. -/
def toAkivisHom (e : AkivisEquiv R A B) : AkivisHom R A B :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_lie', e.map_akivisAssoc'⟩

attribute [coe] AkivisEquiv.toLinearEquiv

/-- Coercion from an Akivis equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (AkivisEquiv R A B) (A ≃ₗ[R] B) :=
  ⟨AkivisEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `AkivisEquiv`. -/
instance instEquivLike : EquivLike (AkivisEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `AkivisEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (AkivisEquiv R A B) R A B where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Coercing an `AkivisEquiv` to a linear equivalence preserves its underlying function. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : AkivisEquiv R A B) : ⇑(e : A ≃ₗ[R] B) = e := rfl

/-- Evaluating the underlying `AkivisHom` of an `AkivisEquiv` agrees with evaluating the
equivalence. -/
@[simp, grind =] theorem toAkivisHom_apply (e : AkivisEquiv R A B) (x : A) :
    e.toAkivisHom x = e x := rfl

/-- An Akivis equivalence preserves the binary bracket. -/
@[simp, grind =] theorem map_lie (e : AkivisEquiv R A B) (x y : A) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie' x y

/-- An Akivis equivalence preserves the ternary associator `akivisAssoc`. -/
@[simp, grind =] theorem map_akivisAssoc (e : AkivisEquiv R A B) (x y z : A) :
    e (akivisAssoc x y z) = akivisAssoc (e x) (e y) (e z) := e.map_akivisAssoc' x y z

/-- Extensionality for `AkivisEquiv`: two equivalences agreeing pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : AkivisEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity equivalence on an Akivis `R`-algebra. -/
def refl : AkivisEquiv R A A := ⟨LinearEquiv.refl R A, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Application of `AkivisEquiv.refl` to an element. -/
@[simp, grind =] theorem refl_apply (x : A) : (refl : AkivisEquiv R A A) x = x := rfl

/-- Default inhabited witness `refl` on `AkivisEquiv R A A`. -/
instance instInhabited : Inhabited (AkivisEquiv R A A) := ⟨refl⟩

/-- Inverse of an Akivis `R`-algebra equivalence. -/
@[symm]
def symm (e : AkivisEquiv R A B) : AkivisEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lie' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm ⁅x, y⁆) = ⁅x, y⁆ := e.toLinearEquiv.apply_symm_apply ⁅x, y⁆
    change e (e.toLinearEquiv.symm ⁅x, y⁆) = e ⁅e.toLinearEquiv.symm x, e.toLinearEquiv.symm y⁆
    rw [hxy, map_lie, hx, hy]
  map_akivisAssoc' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    have hxyz : e (e.toLinearEquiv.symm (akivisAssoc x y z)) = akivisAssoc x y z :=
      e.toLinearEquiv.apply_symm_apply (akivisAssoc x y z)
    change e (e.toLinearEquiv.symm (akivisAssoc x y z)) =
      e (akivisAssoc (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    rw [hxyz, map_akivisAssoc, hx, hy, hz]

/-- Left inverse cancellation for `AkivisEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : AkivisEquiv R A B) (x : A) :
    AkivisEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation for `AkivisEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : AkivisEquiv R A B) (x : B) :
    e (AkivisEquiv.symm e x) = x := e.toLinearEquiv.apply_symm_apply x

/-- Double inversion of an `AkivisEquiv` recovers the original equivalence. -/
@[simp] theorem symm_symm (e : AkivisEquiv R A B) :
    AkivisEquiv.symm (AkivisEquiv.symm e) = e := ext fun _ ↦ rfl

/-- Composition of Akivis `R`-algebra equivalences. -/
@[trans]
def trans (e₁ : AkivisEquiv R A B) (e₂ : AkivisEquiv R B C) : AkivisEquiv R A C :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Pointwise evaluation of a composition of Akivis equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : AkivisEquiv R A B) (e₂ : AkivisEquiv R B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Left identity law for composition of Akivis equivalences. -/
@[simp] theorem refl_trans (e : AkivisEquiv R A B) : refl.trans e = e := ext fun _ ↦ rfl

/-- Right identity law for composition of Akivis equivalences. -/
@[simp] theorem trans_refl (e : AkivisEquiv R A B) : e.trans refl = e := ext fun _ ↦ rfl

/-- Composing an Akivis equivalence with its inverse yields `AkivisEquiv.refl`. -/
@[simp] theorem self_trans_symm (e : AkivisEquiv R A B) :
    e.trans (AkivisEquiv.symm e) = refl := ext e.symm_apply_apply

/-- Composing the inverse of an Akivis equivalence with itself yields `AkivisEquiv.refl`. -/
@[simp] theorem symm_trans_self (e : AkivisEquiv R A B) :
    (AkivisEquiv.symm e).trans e = refl := ext e.apply_symm_apply

end AkivisEquiv

/-! ### 2. Commutator–associator Akivis functor and Lie-admissibility criterion -/

/-- Type wrapper equipping any nonassociative ring `A` with the commutator bracket
`⁅x, y⁆ = x * y - y * x` and ternary operation `akivisAssoc = associator`. -/
def CommutatorAkivis (A : Type u) : Type u := A

namespace CommutatorAkivis

variable {R A B C : Type*}

/-- Canonical bijection from `A` to `CommutatorAkivis A`. -/
def toCommAkivis : A ≃ CommutatorAkivis A := Equiv.refl A

/-- Canonical bijection from `CommutatorAkivis A` to `A`. -/
def ofCommAkivis : CommutatorAkivis A ≃ A := Equiv.refl _

/-- Unwrapping after wrapping in `CommutatorAkivis A` is the identity. -/
@[simp, grind =] theorem ofCommAkivis_toCommAkivis (a : A) : ofCommAkivis (toCommAkivis a) = a :=
  rfl

/-- Wrapping after unwrapping in `CommutatorAkivis A` is the identity. -/
@[simp, grind =] theorem toCommAkivis_ofCommAkivis (a : CommutatorAkivis A) :
    toCommAkivis (ofCommAkivis a) = a := rfl

/-- Extensionality for `CommutatorAkivis A` via `ofCommAkivis`. -/
@[ext] theorem ext {a b : CommutatorAkivis A} (h : ofCommAkivis a = ofCommAkivis b) : a = b := h

/-- `Nontrivial` transfers to `CommutatorAkivis A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (CommutatorAkivis A) := ‹Nontrivial A›

/-- Default inhabited witness on `CommutatorAkivis A`. -/
instance instInhabited [Inhabited A] : Inhabited (CommutatorAkivis A) := ‹Inhabited A›

/-- Additive commutative group structure on `CommutatorAkivis A` inherited from `A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (CommutatorAkivis A) := ‹AddCommGroup A›

/-- Scalar action on `CommutatorAkivis A` inherited from `A`. -/
instance instSMul [SMul R A] : SMul R (CommutatorAkivis A) := ‹SMul R A›

/-- `Module` structure on `CommutatorAkivis A` inherited from `A`. -/
instance instModule [Semiring R] [AddCommGroup A] [Module R A] : Module R (CommutatorAkivis A) :=
  ‹Module R A›

/-- Commutator bracket `⁅x, y⁆ = x * y - y * x` on `CommutatorAkivis A`. -/
instance instBracket [Sub A] [Mul A] : Bracket (CommutatorAkivis A) (CommutatorAkivis A) :=
  ⟨fun a b ↦ toCommAkivis (ofCommAkivis a * ofCommAkivis b - ofCommAkivis b * ofCommAkivis a)⟩

/-- Unwrapping `0` in `CommutatorAkivis A`. -/
@[simp, grind =] theorem ofCommAkivis_zero [AddCommGroup A] :
    ofCommAkivis (0 : CommutatorAkivis A) = 0 := rfl

/-- Unwrapping addition in `CommutatorAkivis A`. -/
@[simp, grind =] theorem ofCommAkivis_add [AddCommGroup A] (a b : CommutatorAkivis A) :
    ofCommAkivis (a + b) = ofCommAkivis a + ofCommAkivis b := rfl

/-- Unwrapping subtraction in `CommutatorAkivis A`. -/
@[simp, grind =] theorem ofCommAkivis_sub [AddCommGroup A] (a b : CommutatorAkivis A) :
    ofCommAkivis (a - b) = ofCommAkivis a - ofCommAkivis b := rfl

/-- Unwrapping scalar multiplication in `CommutatorAkivis A`. -/
@[simp, grind =] theorem ofCommAkivis_smul [SMul R A] (r : R) (a : CommutatorAkivis A) :
    ofCommAkivis (r • a) = r • ofCommAkivis a := rfl

/-- Unwrapping the commutator bracket in `CommutatorAkivis A`. -/
@[simp, grind =] theorem ofCommAkivis_lie [Sub A] [Mul A] (a b : CommutatorAkivis A) :
    ofCommAkivis ⁅a, b⁆ = ofCommAkivis a * ofCommAkivis b - ofCommAkivis b * ofCommAkivis a := rfl

/-- In any nonassociative ring `A`, the commutator Jacobian equals the six-term alternation of the
associator (Teichmüller–Akivis identity for commutators and associators). -/
theorem _root_.commutator_jacobian_eq_associator_sum [NonUnitalNonAssocRing A] (x y z : A) :
    (x * y - y * x) * z - z * (x * y - y * x) +
      ((y * z - z * y) * x - x * (y * z - z * y)) +
      ((z * x - x * z) * y - y * (z * x - x * z)) =
      associator x y z + associator y z x + associator z x y -
        associator y x z - associator x z y - associator z y x := by
  simp only [associator_apply, sub_mul, mul_sub]; abel

/-- Every nonassociative ring `A` forms an `AkivisRing` under `[x, y] = x * y - y * x` and
`[x, y, z] = (x * y) * z - x * (y * z)`. -/
instance instAkivisRing [NonUnitalNonAssocRing A] : AkivisRing (CommutatorAkivis A) where
  __ := (inferInstance : AddCommGroup (CommutatorAkivis A))
  akivisAssoc x y z := toCommAkivis (associator (ofCommAkivis x) (ofCommAkivis y) (ofCommAkivis z))
  add_lie x y z := ext <| by simp only [ofCommAkivis_lie, ofCommAkivis_add, add_mul, mul_add]; abel
  lie_add x y z := ext <| by simp only [ofCommAkivis_lie, ofCommAkivis_add, add_mul, mul_add]; abel
  lie_self x := ext <| by simp
  add_akivisAssoc x₁ x₂ y z := by exact ext (TauCeti.associator_add_left _ _ _ _)
  akivisAssoc_add_middle x y₁ y₂ z := by exact ext (TauCeti.associator_add_middle _ _ _ _)
  akivisAssoc_add x y z₁ z₂ := by exact ext (TauCeti.associator_add_right _ _ _ _)
  teichmuller_akivis x y z := by
    exact ext (commutator_jacobian_eq_associator_sum
      (ofCommAkivis x) (ofCommAkivis y) (ofCommAkivis z))

/-- Unwrapping `akivisAssoc` in `CommutatorAkivis A` yields the ring associator in `A`. -/
@[simp, grind =] theorem ofCommAkivis_akivisAssoc [NonUnitalNonAssocRing A]
    (x y z : CommutatorAkivis A) :
    ofCommAkivis (akivisAssoc x y z) =
      associator (ofCommAkivis x) (ofCommAkivis y) (ofCommAkivis z) := rfl

/-- Every nonassociative `R`-algebra `A` forms an `AkivisAlgebra R` on `CommutatorAkivis A`. -/
instance instAkivisAlgebra [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : AkivisAlgebra R (CommutatorAkivis A) where
  __ := (inferInstance : Module R (CommutatorAkivis A))
  smul_lie r x y := ext <| by simp [smul_mul_assoc, mul_smul_comm, smul_sub]
  lie_smul r x y := ext <| by simp [smul_mul_assoc, mul_smul_comm, smul_sub]
  smul_akivisAssoc r x y z := by exact ext (TauCeti.associator_smul_left r _ _ _)
  akivisAssoc_smul_middle r x y z := by exact ext (TauCeti.associator_smul_middle r _ _ _)
  akivisAssoc_smul r x y z := by exact ext (TauCeti.associator_smul_right r _ _ _)

/-- Functorial action of a non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] B` on the associated
commutator–associator Akivis `R`-algebras. -/
def mapNonUnitalAlgHom [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (f : A →ₙₐ[R] B) : AkivisHom R (CommutatorAkivis A) (CommutatorAkivis B) where
  toFun x := toCommAkivis (f (ofCommAkivis x))
  map_add' x y := ext <| map_add f (ofCommAkivis x) (ofCommAkivis y)
  map_smul' r x := ext <| map_smul f r (ofCommAkivis x)
  map_lie' x y := ext <| by simp [map_sub, map_mul]
  map_akivisAssoc' x y z := ext <| by simp [associator_apply, map_sub, map_mul]

/-- Evaluation of `CommutatorAkivis.mapNonUnitalAlgHom f` after unwrapping via `ofCommAkivis`. -/
@[simp, grind =] theorem mapNonUnitalAlgHom_apply [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (f : A →ₙₐ[R] B) (x : CommutatorAkivis A) :
    ofCommAkivis (mapNonUnitalAlgHom f x) = f (ofCommAkivis x) := rfl

/-- `CommutatorAkivis.mapNonUnitalAlgHom` preserves the identity homomorphism. -/
@[simp] theorem mapNonUnitalAlgHom_id [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    mapNonUnitalAlgHom (NonUnitalAlgHom.id R A) = AkivisHom.id := AkivisHom.ext fun _ ↦ rfl

/-- `CommutatorAkivis.mapNonUnitalAlgHom` preserves composition of homomorphisms. -/
@[simp] theorem mapNonUnitalAlgHom_comp [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    [NonUnitalNonAssocRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
    (g : B →ₙₐ[R] C) (f : A →ₙₐ[R] B) :
    mapNonUnitalAlgHom (g.comp f) = (mapNonUnitalAlgHom g).comp (mapNonUnitalAlgHom f) :=
  AkivisHom.ext fun _ ↦ rfl

/-- Ring-level specialization: any non-unital ring homomorphism `f : A →ₙ+* B` induces a `ℤ`-linear
Akivis homomorphism `CommutatorAkivis A → CommutatorAkivis B`. -/
def mapNonUnitalRingHom [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] (f : A →ₙ+* B) :
    AkivisHom ℤ (CommutatorAkivis A) (CommutatorAkivis B) where
  toFun x := toCommAkivis (f (ofCommAkivis x))
  map_add' x y := ext <| map_add f (ofCommAkivis x) (ofCommAkivis y)
  map_smul' n x := ext <| map_zsmul f n (ofCommAkivis x)
  map_lie' x y := ext <| by simp [map_sub, map_mul]
  map_akivisAssoc' x y z := ext <| by simp [associator_apply, map_sub, map_mul]

/-- Evaluation of `CommutatorAkivis.mapNonUnitalRingHom f` after unwrapping via `ofCommAkivis`. -/
@[simp, grind =] theorem mapNonUnitalRingHom_apply [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] (f : A →ₙ+* B) (x : CommutatorAkivis A) :
    ofCommAkivis (mapNonUnitalRingHom f x) = f (ofCommAkivis x) := rfl

end CommutatorAkivis

/-- Type wrapper equipping any Lie ring `L` with identically zero ternary operation
`akivisAssoc = 0`, viewing Lie algebras as Akivis algebras with vanishing ternary associator. -/
def LieAkivis (L : Type u) : Type u := L

namespace LieAkivis

variable {R L : Type*}

/-- Canonical bijection from `L` to `LieAkivis L`. -/
def toLieAkivis : L ≃ LieAkivis L := Equiv.refl L

/-- Canonical bijection from `LieAkivis L` to `L`. -/
def ofLieAkivis : LieAkivis L ≃ L := Equiv.refl _

/-- Unwrapping after wrapping in `LieAkivis L` is the identity. -/
@[simp, grind =] theorem ofLieAkivis_toLieAkivis (x : L) : ofLieAkivis (toLieAkivis x) = x := rfl

/-- Wrapping after unwrapping in `LieAkivis L` is the identity. -/
@[simp, grind =] theorem toLieAkivis_ofLieAkivis (x : LieAkivis L) :
    toLieAkivis (ofLieAkivis x) = x := rfl

/-- Extensionality for `LieAkivis L` via `ofLieAkivis`. -/
@[ext] theorem ext {x y : LieAkivis L} (h : ofLieAkivis x = ofLieAkivis y) : x = y := h

/-- Default inhabited witness on `LieAkivis L`. -/
instance instInhabited [Inhabited L] : Inhabited (LieAkivis L) := ‹Inhabited L›

/-- Additive commutative group structure on `LieAkivis L` inherited from `L`. -/
instance instAddCommGroup [AddCommGroup L] : AddCommGroup (LieAkivis L) := ‹AddCommGroup L›

/-- Scalar action on `LieAkivis L` inherited from `L`. -/
instance instSMul [SMul R L] : SMul R (LieAkivis L) := ‹SMul R L›

/-- `Module` structure on `LieAkivis L` inherited from `L`. -/
instance instModule [Semiring R] [AddCommGroup L] [Module R L] : Module R (LieAkivis L) :=
  ‹Module R L›

/-- Bracket on `LieAkivis L` inherited from `L`. -/
instance instBracket [Bracket L L] : Bracket (LieAkivis L) (LieAkivis L) := ‹Bracket L L›

/-- Unwrapping `0` in `LieAkivis L`. -/
@[simp, grind =] theorem ofLieAkivis_zero [AddCommGroup L] : ofLieAkivis (0 : LieAkivis L) = 0 :=
  rfl

/-- Unwrapping addition in `LieAkivis L`. -/
@[simp, grind =] theorem ofLieAkivis_add [AddCommGroup L] (x y : LieAkivis L) :
    ofLieAkivis (x + y) = ofLieAkivis x + ofLieAkivis y := rfl

/-- Unwrapping scalar multiplication in `LieAkivis L`. -/
@[simp, grind =] theorem ofLieAkivis_smul [SMul R L] (r : R) (x : LieAkivis L) :
    ofLieAkivis (r • x) = r • ofLieAkivis x := rfl

/-- Unwrapping the bracket in `LieAkivis L`. -/
@[simp, grind =] theorem ofLieAkivis_lie [Bracket L L] (x y : LieAkivis L) :
    ofLieAkivis ⁅x, y⁆ = ⁅ofLieAkivis x, ofLieAkivis y⁆ := rfl

/-- Every `LieRing L` forms an `AkivisRing` on `LieAkivis L` with `akivisAssoc = 0`. -/
instance instAkivisRing [LieRing L] : AkivisRing (LieAkivis L) where
  __ := (inferInstance : AddCommGroup (LieAkivis L))
  akivisAssoc _ _ _ := 0
  add_lie x y z := add_lie (ofLieAkivis x) (ofLieAkivis y) (ofLieAkivis z)
  lie_add x y z := lie_add (ofLieAkivis x) (ofLieAkivis y) (ofLieAkivis z)
  lie_self x := lie_self (ofLieAkivis x)
  add_akivisAssoc _ _ _ _ := by simp
  akivisAssoc_add_middle _ _ _ _ := by simp
  akivisAssoc_add _ _ _ _ := by simp
  teichmuller_akivis x y z := ext <| by
    simp only [ofLieAkivis_add, ofLieAkivis_lie, ofLieAkivis_zero, sub_zero, add_zero]
    rw [← lie_skew ⁅ofLieAkivis x, ofLieAkivis y⁆ (ofLieAkivis z),
      ← lie_skew ⁅ofLieAkivis y, ofLieAkivis z⁆ (ofLieAkivis x),
      ← lie_skew ⁅ofLieAkivis z, ofLieAkivis x⁆ (ofLieAkivis y)]
    have hj := congrArg Neg.neg (lie_jacobi (ofLieAkivis x) (ofLieAkivis y) (ofLieAkivis z))
    rw [neg_zero] at hj; rw [← hj]; abel

/-- The ternary associator `akivisAssoc` vanishes identically on `LieAkivis L`. -/
@[simp, grind =] theorem akivisAssoc_eq_zero [LieRing L] (x y z : LieAkivis L) :
    akivisAssoc x y z = 0 := rfl

/-- Every `LieAlgebra R L` forms an `AkivisAlgebra R` on `LieAkivis L` with `akivisAssoc = 0`. -/
instance instAkivisAlgebra [CommRing R] [LieRing L] [LieAlgebra R L] :
    AkivisAlgebra R (LieAkivis L) where
  __ := (inferInstance : Module R (LieAkivis L))
  smul_lie r x y := smul_lie r (ofLieAkivis x) (ofLieAkivis y)
  lie_smul r x y := lie_smul r (ofLieAkivis x) (ofLieAkivis y)
  smul_akivisAssoc _ _ _ _ := by simp
  akivisAssoc_smul_middle _ _ _ _ := by simp
  akivisAssoc_smul _ _ _ _ := by simp

end LieAkivis

section LieAdmissibleCriterion

/-- The six-term associator alternation vanishes on `A` if and only if the commutator Jacobian
`J(x, y, z) = [[x, y], z] + [[y, z], x] + [[z, x], y]` vanishes identically. -/
theorem associator_sum_eq_iff_commutator_jacobian_eq_zero {A : Type*} [NonUnitalNonAssocRing A] :
    (∀ x y z : A,
      associator x y z + associator y z x + associator z x y =
        associator y x z + associator x z y + associator z y x) ↔
      ∀ x y z : A,
        (x * y - y * x) * z - z * (x * y - y * x) +
          ((y * z - z * y) * x - x * (y * z - z * y)) +
          ((z * x - x * z) * y - y * (z * x - x * z)) = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [commutator_jacobian_eq_associator_sum, sub_sub, sub_sub, ← add_assoc, h x y z, sub_self]
  · have hjac := commutator_jacobian_eq_associator_sum x y z
    rw [h x y z, sub_sub, sub_sub, ← add_assoc] at hjac
    exact sub_eq_zero.mp hjac.symm

/-- The commutator Jacobian vanishes identically on `A` if and only if the commutator bracket
satisfies the left Leibniz (Jacobi) identity `[x, [y, z]] = [[x, y], z] + [y, [x, z]]`. -/
theorem commutator_jacobian_eq_zero_iff_leibniz {A : Type*} [NonUnitalNonAssocRing A] :
    (∀ x y z : A,
      (x * y - y * x) * z - z * (x * y - y * x) +
        ((y * z - z * y) * x - x * (y * z - z * y)) +
        ((z * x - x * z) * y - y * (z * x - x * z)) = 0) ↔
      ∀ x y z : A,
        x * (y * z - z * y) - (y * z - z * y) * x =
          ((x * y - y * x) * z - z * (x * y - y * x)) +
            (y * (x * z - z * x) - (x * z - z * x) * y) := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [← sub_eq_zero]
    calc
      x * (y * z - z * y) - (y * z - z * y) * x -
          (((x * y - y * x) * z - z * (x * y - y * x)) +
            (y * (x * z - z * x) - (x * z - z * x) * y)) =
        -((x * y - y * x) * z - z * (x * y - y * x) +
          ((y * z - z * y) * x - x * (y * z - z * y)) +
          ((z * x - x * z) * y - y * (z * x - x * z))) := by simp only [sub_mul, mul_sub]; abel
      _ = 0 := by rw [h x y z, neg_zero]
  · calc
      (x * y - y * x) * z - z * (x * y - y * x) +
          ((y * z - z * y) * x - x * (y * z - z * y)) +
          ((z * x - x * z) * y - y * (z * x - x * z)) =
        -((x * (y * z - z * y) - (y * z - z * y) * x) -
          (((x * y - y * x) * z - z * (x * y - y * x)) +
            (y * (x * z - z * x) - (x * z - z * x) * y))) := by simp only [sub_mul, mul_sub]; abel
      _ = 0 := by rw [h x y z, sub_self, neg_zero]

/-- Three-way characterization of Lie-admissibility on a nonassociative ring `A`: existence of a
`LieAdmissibleRing` structure extending `A`'s ring operations is equivalent to the six-term
associator identity (and hence, via `associator_sum_eq_iff_commutator_jacobian_eq_zero`, to
vanishing of the commutator Jacobian). -/
theorem nonempty_lieAdmissibleRing_iff (A : Type*) [instA : NonUnitalNonAssocRing A] :
    (∃ inst : LieAdmissibleRing A, inst.toNonUnitalNonAssocRing = instA) ↔
      (∀ x y z : A,
        associator x y z + associator y z x + associator z x y =
          associator y x z + associator x z y + associator z y x) := by
  refine ⟨fun ⟨inst, hinst⟩ x y z ↦ ?_, fun h ↦ ?_⟩
  · have had := @LieAdmissibleRing.assoc_def A inst x y z
    cases inst; cases hinst; simpa only [add_right_comm] using had
  · refine ⟨{ instA with assoc_def := fun x y z ↦ ?_ }, rfl⟩
    simpa only [add_right_comm] using h x y z

/-- Constructing a `LieAdmissibleRing` from vanishing of the commutator Jacobian. -/
@[instance_reducible]
def lieAdmissibleRingOfJacobian {A : Type*} [NonUnitalNonAssocRing A]
    (h : ∀ x y z : A,
      (x * y - y * x) * z - z * (x * y - y * x) +
        ((y * z - z * y) * x - x * (y * z - z * y)) +
        ((z * x - x * z) * y - y * (z * x - x * z)) = 0) :
    LieAdmissibleRing A where
  __ := ‹NonUnitalNonAssocRing A›
  assoc_def x y z := by
    simpa only [add_right_comm] using associator_sum_eq_iff_commutator_jacobian_eq_zero.mpr h x y z

end LieAdmissibleCriterion

end
