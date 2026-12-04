/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.RingTheory.Congruence.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Range

/-!
# Strong Bimonoids, Morphisms, Congruence Quotients, and Weak Local Finiteness

This module introduces **strong bimonoids**—additive commutative monoids `(B, +, 0)` equipped with a
compatible `MonoidWithZero` structure `(B, *, 1, 0)` where `0` is a two-sided multiplicative
annihilator (`0 * b = 0 = b * 0`), without assuming left or right distributivity—and develops their
canonical algebraic API under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Algebra.StrongBimonoid` and `Algebra.IsAddIdempotent`**: typeclasses extending
   `AddCommMonoid B` + `MonoidWithZero B`, additive idempotence (`b + b = b`), finite-sum
   absorption, and canonical instances on semirings (`Semiring.toStrongBimonoid`), binary and
   indexed direct products (`Prod.instStrongBimonoid`, `Pi.instStrongBimonoid`), and congruence
   quotients (`RingCon.instStrongBimonoid`, plus right-distributivity transfer
   `RingCon.rightDistribClass_quotient`).
2. **Bundled morphisms, equivalences, and subobjects**: `Algebra.StrongBimonoidHom` (`→ₛb`) with
   `Algebra.StrongBimonoidHomClass`, `Algebra.StrongBimonoidEquiv` (`≃ₛb`), and
   `Algebra.SubStrongBimonoid` with closure and `RingCon` quotient lifts.
3. **Local finiteness hierarchy**: `Algebra.StrongBimonoid.weakClosure`,
   `Algebra.StrongBimonoid.AddLocallyFinite`, `Algebra.StrongBimonoid.MulLocallyFinite`,
   `Algebra.StrongBimonoid.BiLocallyFinite`, `Algebra.StrongBimonoid.WeaklyLocallyFinite`, and
   `Algebra.StrongBimonoid.LocallyFinite`, together with the implications
   `LocallyFinite → WeaklyLocallyFinite → BiLocallyFinite`, additive local finiteness from
   `Algebra.IsAddIdempotent`, and the characterization under `[RightDistribClass B]`,
   `Algebra.StrongBimonoid.weaklyLocallyFinite_iff_biLocallyFinite`.

## Main definitions

- `Algebra.StrongBimonoid`, `Algebra.IsAddIdempotent`
- `Algebra.StrongBimonoidHomClass`, `Algebra.StrongBimonoidHom`,
  `Algebra.StrongBimonoidEquiv`, `Algebra.SubStrongBimonoid`, `Algebra.SubStrongBimonoid.closure`
- `RingCon.strongBimonoidQuotientMk`, `RingCon.strongBimonoidLift`
- `Algebra.StrongBimonoid.WeakClosureMem`, `Algebra.StrongBimonoid.weakClosure`
- `Algebra.StrongBimonoid.AddLocallyFinite`, `Algebra.StrongBimonoid.MulLocallyFinite`,
  `Algebra.StrongBimonoid.BiLocallyFinite`, `Algebra.StrongBimonoid.WeaklyLocallyFinite`,
  `Algebra.StrongBimonoid.LocallyFinite`

## Main results

- `Algebra.IsAddIdempotent.nsmul_eq_self`, `Algebra.IsAddIdempotent.sum_const_eq_self`
- `Semiring.toStrongBimonoid`, `Prod.instStrongBimonoid`, `Pi.instStrongBimonoid`,
  `RingCon.instStrongBimonoid`, `RingCon.rightDistribClass_quotient`,
  `RingCon.strongBimonoidLift_comp_quotientMk`, `RingCon.strongBimonoidLift_unique`
- `Algebra.StrongBimonoid.LocallyFinite.weaklyLocallyFinite`,
  `Algebra.StrongBimonoid.WeaklyLocallyFinite.biLocallyFinite`,
  `Algebra.IsAddIdempotent.addLocallyFinite`,
  `Algebra.StrongBimonoid.weaklyLocallyFinite_of_biLocallyFinite`,
  `Algebra.StrongBimonoid.weaklyLocallyFinite_iff_biLocallyFinite`

## Notation

- `A →ₛb B` for `Algebra.StrongBimonoidHom A B`
- `A ≃ₛb B` for `Algebra.StrongBimonoidEquiv A B`

## References

- Jonathan S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, 1999,
  DOI `10.1007/978-94-015-9333-5`, ISBN `978-0-7923-5786-5`.
- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198511946.001.0001`, ISBN `0-19-851194-9`.

## Tags

strong bimonoid, idempotent semiring, congruence quotient, local finiteness
-/

public section

namespace Algebra

/-! ### 1. Strong bimonoids and additive idempotence -/

/-- A **strong bimonoid** is a carrier `B` equipped with an additive commutative monoid structure
`(B, +, 0)` and a `MonoidWithZero` structure `(B, *, 1, 0)` sharing the element `0`, so `0` is
both the additive identity and a two-sided multiplicative annihilator (`0 * b = 0 = b * 0`), without
assuming left or right distributivity. -/
class StrongBimonoid (B : Type*) extends AddCommMonoid B, MonoidWithZero B

/-- An additive magma `(B, +)` is **additively idempotent** if `b + b = b` for every `b : B`. -/
class IsAddIdempotent (B : Type*) [Add B] : Prop where
  /-- Every element satisfies `b + b = b`. -/
  add_self (b : B) : b + b = b

namespace IsAddIdempotent

section Add
variable {B : Type*} [Add B] [IsAddIdempotent B]

/-- Additive idempotence `b + b = b`. -/
@[simp, grind =]
theorem add_eq_self (b : B) : b + b = b :=
  IsAddIdempotent.add_self b

end Add

section AddCommMonoid
variable {B : Type*} [AddCommMonoid B] [IsAddIdempotent B]

/-- Right absorption `(a + b) + b = a + b` in an additively idempotent commutative monoid. -/
@[simp, grind =]
theorem add_add_self_right (a b : B) : a + b + b = a + b := by
  rw [add_assoc, add_eq_self]

/-- Left absorption `a + (a + b) = a + b` in an additively idempotent commutative monoid. -/
@[simp, grind =]
theorem add_add_self_left (a b : B) : a + (a + b) = a + b := by
  rw [← add_assoc, add_eq_self]

/-- Every positive natural multiple `n • b` equals `b` when addition is idempotent. -/
theorem nsmul_eq_self {n : ℕ} (hn : 0 < n) (b : B) : n • b = b := by
  cases n with
  | zero => omega
  | succ k =>
      induction k with
      | zero => exact one_nsmul b
      | succ k ih => rw [succ_nsmul, ih (Nat.succ_pos k), add_eq_self]

/-- Any non-empty sum of identical copies over `Finset` collapses to `b`. -/
theorem sum_const_eq_self {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (b : B) :
    ∑ _ ∈ s, b = b := by
  rw [Finset.sum_const, nsmul_eq_self hs.card_pos]

end AddCommMonoid

end IsAddIdempotent

end Algebra

/-! ### 2. Canonical strong bimonoid instances -/

namespace Semiring

/-- Every semiring is canonically a strong bimonoid by forgetting left and right distributivity. -/
instance toStrongBimonoid {R : Type*} [Semiring R] : Algebra.StrongBimonoid R where
  zero_mul := zero_mul
  mul_zero := mul_zero

end Semiring

namespace Prod

/-- The binary direct product `M × N` of two strong bimonoids is canonically a strong bimonoid. -/
instance instStrongBimonoid {M N : Type*} [Algebra.StrongBimonoid M]
    [Algebra.StrongBimonoid N] : Algebra.StrongBimonoid (M × N) where
  zero_mul x := Prod.ext (zero_mul x.1) (zero_mul x.2)
  mul_zero x := Prod.ext (mul_zero x.1) (mul_zero x.2)

/-- Additive idempotence is preserved by binary products. -/
instance instIsAddIdempotent {M N : Type*} [Add M] [Add N] [Algebra.IsAddIdempotent M]
    [Algebra.IsAddIdempotent N] : Algebra.IsAddIdempotent (M × N) where
  add_self x := Prod.ext (Algebra.IsAddIdempotent.add_eq_self x.1)
    (Algebra.IsAddIdempotent.add_eq_self x.2)

end Prod

namespace Pi

/-- The indexed direct product `∀ i, B i` of strong bimonoids is canonically a strong bimonoid. -/
instance instStrongBimonoid {ι : Type*} {B : ι → Type*}
    [∀ i, Algebra.StrongBimonoid (B i)] : Algebra.StrongBimonoid (∀ i, B i) where
  zero_mul x := funext fun i ↦ zero_mul (x i)
  mul_zero x := funext fun i ↦ mul_zero (x i)

/-- Additive idempotence is preserved by indexed products. -/
instance instIsAddIdempotent {ι : Type*} {B : ι → Type*} [∀ i, Add (B i)]
    [∀ i, Algebra.IsAddIdempotent (B i)] : Algebra.IsAddIdempotent (∀ i, B i) where
  add_self x := funext fun i ↦ Algebra.IsAddIdempotent.add_eq_self (x i)

end Pi

namespace RingCon

/-- The quotient `c.Quotient` of a strong bimonoid `B` by a congruence `c : RingCon B` is
canonically a strong bimonoid. -/
instance instStrongBimonoid {B : Type*} [Algebra.StrongBimonoid B] (c : RingCon B) :
    Algebra.StrongBimonoid c.Quotient where
  toAddCommMonoid := inferInstance
  toMonoid := inferInstance
  zero_mul x := Quotient.inductionOn' x fun a ↦ congrArg c.toQuotient (zero_mul a)
  mul_zero x := Quotient.inductionOn' x fun a ↦ congrArg c.toQuotient (mul_zero a)

/-- Additive idempotence descends along any congruence quotient `RingCon B`. -/
instance instIsAddIdempotent {B : Type*} [Add B] [Mul B] [Algebra.IsAddIdempotent B]
    (c : RingCon B) : Algebra.IsAddIdempotent c.Quotient where
  add_self x := Quotient.inductionOn' x fun a ↦
    congrArg c.toQuotient (Algebra.IsAddIdempotent.add_eq_self a)

/-- Right distributivity descends along any congruence quotient `RingCon B`. -/
theorem rightDistribClass_quotient {B : Type*} [Add B] [Mul B] [RightDistribClass B]
    (c : RingCon B) : RightDistribClass c.Quotient :=
  Function.Surjective.rightDistribClass c.toQuotient Quotient.mk''_surjective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end RingCon

namespace Algebra

/-! ### 3. Morphisms, equivalences, subobjects, and congruence quotients -/

/-- Typeclass for bundled homomorphisms preserving the strong bimonoid structure
(`0`, `+`, `1`, `*`). -/
class StrongBimonoidHomClass (F : Type*) (A B : outParam Type*) [StrongBimonoid A]
    [StrongBimonoid B] [FunLike F A B] : Prop
    extends AddMonoidHomClass F A B, MonoidWithZeroHomClass F A B

/-- Bundled homomorphisms `A →ₛb B` between strong bimonoids preserving `0`, `+`, `1`, and `*`. -/
structure StrongBimonoidHom (A B : Type*) [StrongBimonoid A] [StrongBimonoid B]
    extends A →+ B, A →*₀ B

/-- Notation `A →ₛb B` for bundled strong bimonoid homomorphisms. -/
scoped infixr:25 " →ₛb " => StrongBimonoidHom

/-- Reinterpret a `StrongBimonoidHom` as an `AddMonoidHom`. -/
add_decl_doc StrongBimonoidHom.toAddMonoidHom

/-- Reinterpret a `StrongBimonoidHom` as a `MonoidWithZeroHom`. -/
add_decl_doc StrongBimonoidHom.toMonoidWithZeroHom

namespace StrongBimonoidHomClass

/-- Reinterpret any morphism `f : F` satisfying `StrongBimonoidHomClass F A B` as a bundled
`A →ₛb B`. -/
@[expose, coe]
def toStrongBimonoidHom {F A B : Type*} [StrongBimonoid A] [StrongBimonoid B] [FunLike F A B]
    [StrongBimonoidHomClass F A B] (f : F) : A →ₛb B where
  toFun := f
  map_zero' := map_zero f
  map_add' := map_add f
  map_one' := map_one f
  map_mul' := map_mul f

end StrongBimonoidHomClass

namespace StrongBimonoidHom

variable {A B C : Type*} [StrongBimonoid A] [StrongBimonoid B] [StrongBimonoid C]

instance instFunLike : FunLike (A →ₛb B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instStrongBimonoidHomClass : StrongBimonoidHomClass (A →ₛb B) A B where
  map_zero f := f.map_zero'
  map_add f := f.map_add'
  map_one f := f.map_one'
  map_mul f := f.map_mul'

initialize_simps_projections StrongBimonoidHom (toFun → apply)

/-- Two strong bimonoid homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : A →ₛb B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Congruence on `A →ₛb B`. -/
protected theorem congr_fun {f g : A →ₛb B} (h : f = g) (x : A) : f x = g x :=
  DFunLike.congr_fun h x

/-- Coercion of `f : A →ₛb B` agrees with `f.toFun`. -/
@[simp]
theorem coe_mk (f : A →+ B) (h1 hmul) :
    ((⟨f, h1, hmul⟩ : A →ₛb B) : A → B) = f := rfl

/-- Converting to `AddMonoidHom` preserves the underlying function. -/
@[simp]
theorem toAddMonoidHom_apply (f : A →ₛb B) (x : A) : f.toAddMonoidHom x = f x := rfl

/-- Converting to `MonoidWithZeroHom` preserves the underlying function. -/
@[simp]
theorem toMonoidWithZeroHom_apply (f : A →ₛb B) (x : A) : f.toMonoidWithZeroHom x = f x := rfl

variable (A) in
/-- Identity strong bimonoid homomorphism on `A`. -/
@[expose] def id : A →ₛb A := { AddMonoidHom.id A, MonoidWithZeroHom.id A with }

/-- Definitional formula for `StrongBimonoidHom.id`. -/
theorem id_def : (id A : A → A) = _root_.id := rfl

/-- Evaluating `StrongBimonoidHom.id A` returns the argument unchanged. -/
@[simp, grind =]
theorem id_apply (x : A) : id A x = x := rfl

instance instInhabited : Inhabited (A →ₛb A) := ⟨id A⟩

/-- Composition of strong bimonoid homomorphisms `g ∘ f`. -/
@[expose] def comp (g : B →ₛb C) (f : A →ₛb B) : A →ₛb C :=
  { g.toAddMonoidHom.comp f.toAddMonoidHom, g.toMonoidWithZeroHom.comp f.toMonoidWithZeroHom with }

/-- Definitional formula for `StrongBimonoidHom.comp`. -/
theorem comp_def (g : B →ₛb C) (f : A →ₛb B) : (g.comp f : A → C) = g ∘ f := rfl

/-- Evaluating `(g.comp f) x` yields `g (f x)`. -/
@[simp, grind =]
theorem comp_apply (g : B →ₛb C) (f : A →ₛb B) (x : A) : g.comp f x = g (f x) := rfl

/-- Pre-composing with `id A` is the identity. -/
@[simp]
theorem comp_id (f : A →ₛb B) : f.comp (id A) = f := ext fun _ ↦ rfl

/-- Post-composing with `id B` is the identity. -/
@[simp]
theorem id_comp (f : A →ₛb B) : (id B).comp f = f := ext fun _ ↦ rfl

/-- Composition of strong bimonoid homomorphisms is associative. -/
theorem comp_assoc {D : Type*} [StrongBimonoid D] (h : C →ₛb D) (g : B →ₛb C) (f : A →ₛb B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Kernel congruence `{(x, y) | f x = f y}` of a strong bimonoid homomorphism `f : A →ₛb B`. -/
@[expose] def ker (f : A →ₛb B) : RingCon A where
  r x y := f x = f y
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  add' h₁ h₂ := by rw [map_add, map_add, h₁, h₂]
  mul' h₁ h₂ := by rw [map_mul, map_mul, h₁, h₂]

/-- Definitional formula for `StrongBimonoidHom.ker`. -/
theorem ker_def (f : A →ₛb B) : (f.ker : A → A → Prop) = fun x y ↦ f x = f y := rfl

/-- Membership in `f.ker` characterizes equality under `f`. -/
@[simp, grind =]
theorem mem_ker_iff (f : A →ₛb B) {x y : A} : f.ker x y ↔ f x = f y := Iff.rfl

end StrongBimonoidHom

/-- Bundled isomorphisms `A ≃ₛb B` between strong bimonoids. -/
structure StrongBimonoidEquiv (A B : Type*) [StrongBimonoid A] [StrongBimonoid B]
    extends A ≃+ B, A ≃* B

/-- Notation `A ≃ₛb B` for bundled strong bimonoid isomorphisms. -/
scoped infixr:25 " ≃ₛb " => StrongBimonoidEquiv

/-- Reinterpret a `StrongBimonoidEquiv` as an `AddEquiv`. -/
add_decl_doc StrongBimonoidEquiv.toAddEquiv

/-- Reinterpret a `StrongBimonoidEquiv` as a `MulEquiv`. -/
add_decl_doc StrongBimonoidEquiv.toMulEquiv

namespace StrongBimonoidEquiv

variable {A B C : Type*} [StrongBimonoid A] [StrongBimonoid B] [StrongBimonoid C]

instance instEquivLike : EquivLike (A ≃ₛb B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁
    cases e₂
    congr
    exact AddEquiv.ext (congrFun h₁)

instance instStrongBimonoidHomClass : StrongBimonoidHomClass (A ≃ₛb B) A B where
  map_zero e := map_zero e.toAddEquiv
  map_add e := e.map_add'
  map_one e := map_one e.toMulEquiv
  map_mul e := e.map_mul'

/-- Two strong bimonoid isomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : A ≃ₛb B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

variable (A) in
/-- Identity strong bimonoid isomorphism `A ≃ₛb A`. -/
@[expose, refl]
def refl : A ≃ₛb A := { AddEquiv.refl A, MulEquiv.refl A with }

/-- Definitional formula for `StrongBimonoidEquiv.refl`. -/
theorem refl_def : (refl A : A → A) = _root_.id := rfl

/-- Evaluating `StrongBimonoidEquiv.refl A` returns its argument. -/
@[simp, grind =]
theorem refl_apply (x : A) : refl A x = x := rfl

instance instInhabited : Inhabited (A ≃ₛb A) := ⟨refl A⟩

/-- Inverse of a strong bimonoid isomorphism. -/
@[expose, symm]
def symm (e : A ≃ₛb B) : B ≃ₛb A := { e.toAddEquiv.symm, e.toMulEquiv.symm with }

/-- Definitional formula for `StrongBimonoidEquiv.symm`. -/
theorem symm_def (e : A ≃ₛb B) : (e.symm : B → A) = e.toEquiv.symm := rfl

/-- Double inverse is the original isomorphism. -/
@[simp, grind =]
theorem symm_symm (e : A ≃ₛb B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Forward-inverse cancellation for `StrongBimonoidEquiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : A ≃ₛb B) (y : B) : e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Inverse-forward cancellation for `StrongBimonoidEquiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : A ≃ₛb B) (x : A) : e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Composition of strong bimonoid isomorphisms. -/
@[expose, trans]
def trans (e₁ : A ≃ₛb B) (e₂ : B ≃ₛb C) : A ≃ₛb C :=
  { e₁.toAddEquiv.trans e₂.toAddEquiv, e₁.toMulEquiv.trans e₂.toMulEquiv with }

/-- Definitional formula for `StrongBimonoidEquiv.trans`. -/
theorem trans_def (e₁ : A ≃ₛb B) (e₂ : B ≃ₛb C) : (e₁.trans e₂ : A → C) = e₂ ∘ e₁ := rfl

/-- Evaluating `e₁.trans e₂` returns `e₂ (e₁ x)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : A ≃ₛb B) (e₂ : B ≃ₛb C) (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Reinterpret `e : A ≃ₛb B` as a `StrongBimonoidHom`. -/
@[expose] def toStrongBimonoidHom (e : A ≃ₛb B) : A →ₛb B where
  toFun := e
  map_zero' := map_zero e
  map_add' := e.map_add'
  map_one' := map_one e
  map_mul' := e.map_mul'

/-- Definitional formula for `StrongBimonoidEquiv.toStrongBimonoidHom`. -/
theorem toStrongBimonoidHom_def (e : A ≃ₛb B) : (e.toStrongBimonoidHom : A → B) = e := rfl

/-- Applying `e.toStrongBimonoidHom` agrees with applying `e`. -/
@[simp, grind =]
theorem toStrongBimonoidHom_apply (e : A ≃ₛb B) (x : A) : e.toStrongBimonoidHom x = e x := rfl

/-- Promote a bijective strong bimonoid homomorphism `f : A →ₛb B` to `A ≃ₛb B`. -/
@[expose] noncomputable def ofBijective (f : A →ₛb B) (hf : Function.Bijective f) : A ≃ₛb B :=
  { Equiv.ofBijective f hf with map_add' := map_add f, map_mul' := map_mul f }

/-- Definitional formula for `StrongBimonoidEquiv.ofBijective`. -/
theorem ofBijective_def (f : A →ₛb B) (hf : Function.Bijective f) :
    (ofBijective f hf : A → B) = f := rfl

/-- Evaluating `ofBijective f hf` at `x` returns `f x`. -/
@[simp, grind =]
theorem ofBijective_apply (f : A →ₛb B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

end StrongBimonoidEquiv

/-- A **sub-strong-bimonoid** of a strong bimonoid `B` is a subset containing `0` and `1` and
closed under addition and multiplication. -/
structure SubStrongBimonoid (B : Type*) [StrongBimonoid B] extends AddSubmonoid B, Submonoid B

/-- Reinterpret a `SubStrongBimonoid` as an `AddSubmonoid`. -/
add_decl_doc SubStrongBimonoid.toAddSubmonoid

/-- Reinterpret a `SubStrongBimonoid` as a `Submonoid`. -/
add_decl_doc SubStrongBimonoid.toSubmonoid

namespace SubStrongBimonoid

variable {B : Type*} [StrongBimonoid B]

instance instSetLike : SetLike (SubStrongBimonoid B) B where
  coe s := s.carrier
  coe_injective s t h := by cases s; cases t; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (SubStrongBimonoid B) :=
  PartialOrder.ofSetLike (SubStrongBimonoid B)

instance instAddSubmonoidClass : AddSubmonoidClass (SubStrongBimonoid B) B where
  add_mem {s} := s.add_mem'
  zero_mem s := s.zero_mem'

instance instSubmonoidClass : SubmonoidClass (SubStrongBimonoid B) B where
  mul_mem {s} := s.mul_mem'
  one_mem s := s.one_mem'

/-- Two sub-strong-bimonoids with the same elements are equal. -/
@[ext]
theorem ext {S T : SubStrongBimonoid B} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- A sub-strong-bimonoid inherits a canonical `StrongBimonoid` structure. -/
instance instStrongBimonoid (S : SubStrongBimonoid B) : StrongBimonoid S where
  toAddCommMonoid := S.toAddSubmonoid.toAddCommMonoid
  toMonoid := S.toSubmonoid.toMonoid
  zero_mul x := Subtype.ext (zero_mul (x : B))
  mul_zero x := Subtype.ext (mul_zero (x : B))

/-- Coercion to `B` is a strong bimonoid homomorphism `S →ₛb B`. -/
@[expose] def subtype (S : SubStrongBimonoid B) : S →ₛb B where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `S.subtype` returns the underlying element of `B`. -/
@[simp, grind =]
theorem subtype_apply (S : SubStrongBimonoid B) (x : S) : S.subtype x = x := rfl

/-- Complete lattice `InfSet` instance on `SubStrongBimonoid B`. -/
instance instInfSet : InfSet (SubStrongBimonoid B) where
  sInf T :=
    { carrier := ⋂ S ∈ T, (S : Set B)
      zero_mem' := Set.mem_iInter₂.2 fun S _ ↦ S.zero_mem
      add_mem' hx hy := Set.mem_iInter₂.2 fun S hS ↦
        S.add_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS)
      one_mem' := Set.mem_iInter₂.2 fun S _ ↦ S.one_mem
      mul_mem' hx hy := Set.mem_iInter₂.2 fun S hS ↦
        S.mul_mem (Set.mem_iInter₂.1 hx S hS) (Set.mem_iInter₂.1 hy S hS) }

/-- Membership in `sInf T` holds iff `x` lies in every `S ∈ T`. -/
@[simp]
theorem mem_sInf {T : Set (SubStrongBimonoid B)} {x : B} :
    x ∈ sInf T ↔ ∀ S ∈ T, x ∈ S := Set.mem_iInter₂

/-- Inductively generated sub-strong-bimonoid `closure s` of a subset `s : Set B`. -/
inductive ClosureMem (s : Set B) : B → Prop
  | mem {x : B} (hx : x ∈ s) : ClosureMem s x
  | zero : ClosureMem s 0
  | one : ClosureMem s 1
  | add {x y : B} : ClosureMem s x → ClosureMem s y → ClosureMem s (x + y)
  | mul {x y : B} : ClosureMem s x → ClosureMem s y → ClosureMem s (x * y)

/-- The smallest sub-strong-bimonoid of `B` containing a subset `s : Set B`. -/
@[expose] def closure (s : Set B) : SubStrongBimonoid B where
  carrier := {x | ClosureMem s x}
  zero_mem' := ClosureMem.zero
  add_mem' hx hy := ClosureMem.add hx hy
  one_mem' := ClosureMem.one
  mul_mem' hx hy := ClosureMem.mul hx hy

/-- Definitional formula for membership in `SubStrongBimonoid.closure s`. -/
theorem mem_closure_iff {s : Set B} {x : B} : x ∈ closure s ↔ ClosureMem s x := Iff.rfl

/-- Every element of `s` lies in `closure s`. -/
theorem subset_closure {s : Set B} : s ⊆ (closure s : Set B) := fun _ hx ↦ ClosureMem.mem hx

/-- `closure s` is contained in any sub-strong-bimonoid `S` containing `s`. -/
theorem closure_le {s : Set B} {S : SubStrongBimonoid B} : closure s ≤ S ↔ s ⊆ (S : Set B) := by
  refine ⟨fun h x hx ↦ h (ClosureMem.mem hx), fun h x hx ↦ ?_⟩
  change ClosureMem s x at hx
  induction hx with
  | mem hxs => exact h hxs
  | zero => exact S.zero_mem
  | one => exact S.one_mem
  | add _ _ ihx ihy => exact S.add_mem ihx ihy
  | mul _ _ ihx ihy => exact S.mul_mem ihx ihy

/-- Any strong bimonoid homomorphism `f : A →ₛb B` preserves `closure` images. -/
theorem mem_closure_map {A : Type*} [StrongBimonoid A] (f : A →ₛb B) (s : Set A)
    {x : A} (hx : x ∈ closure s) : f x ∈ closure (f '' s) := by
  change ClosureMem s x at hx
  induction hx with
  | mem hy => exact ClosureMem.mem ⟨_, hy, rfl⟩
  | zero => rw [map_zero]; exact (closure _).zero_mem
  | one => rw [map_one]; exact (closure _).one_mem
  | add _ _ ihx ihy => rw [map_add]; exact (closure _).add_mem ihx ihy
  | mul _ _ ihx ihy => rw [map_mul]; exact (closure _).mul_mem ihx ihy

/-- The sub-strong-bimonoid `closure (SetLike.coe S)` equals `S`. -/
@[simp]
theorem closure_eq (S : SubStrongBimonoid B) : closure (S : Set B) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) subset_closure

end SubStrongBimonoid

end Algebra

namespace RingCon

open Algebra

variable {A B : Type*} [StrongBimonoid A] [StrongBimonoid B]

/-- Canonical surjective quotient homomorphism `A →ₛb c.Quotient`. -/
@[expose] def strongBimonoidQuotientMk (c : RingCon A) : A →ₛb c.Quotient where
  toFun := c.toQuotient
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `c.strongBimonoidQuotientMk x` yields `(x : c.Quotient)`. -/
@[simp, grind =]
theorem strongBimonoidQuotientMk_apply (c : RingCon A) (x : A) :
    c.strongBimonoidQuotientMk x = (x : c.Quotient) := rfl

/-- Universal quotient lift `c.Quotient →ₛb B` of `f : A →ₛb B` constant on `c`-classes. -/
@[expose] def strongBimonoidLift (c : RingCon A) (f : A →ₛb B) (hf : ∀ x y, c x y → f x = f y) :
    c.Quotient →ₛb B where
  toFun := Quotient.lift (s := c.toSetoid) f hf
  map_zero' := by change f 0 = 0; exact map_zero f
  map_add' x y := Quotient.inductionOn₂' x y fun a b ↦ map_add f a b
  map_one' := by change f 1 = 1; exact map_one f
  map_mul' x y := Quotient.inductionOn₂' x y fun a b ↦ map_mul f a b

/-- Evaluating `c.strongBimonoidLift f hf` on `(x : c.Quotient)` recovers `f x`. -/
@[simp, grind =]
theorem strongBimonoidLift_coe (c : RingCon A) (f : A →ₛb B) (hf : ∀ x y, c x y → f x = f y)
    (x : A) : c.strongBimonoidLift f hf x = f x := rfl

/-- Composing `c.strongBimonoidLift f hf` with `c.strongBimonoidQuotientMk` recovers `f`. -/
@[simp, grind =]
theorem strongBimonoidLift_comp_quotientMk (c : RingCon A) (f : A →ₛb B)
    (hf : ∀ x y, c x y → f x = f y) :
    (c.strongBimonoidLift f hf).comp c.strongBimonoidQuotientMk = f :=
  Algebra.StrongBimonoidHom.ext fun _ ↦ rfl

/-- Uniqueness of the quotient lift `c.strongBimonoidLift f hf`: any strong bimonoid homomorphism
`g : c.Quotient →ₛb B` satisfying `g ∘ c.strongBimonoidQuotientMk = f` equals
`c.strongBimonoidLift f hf`. -/
theorem strongBimonoidLift_unique (c : RingCon A) (f : A →ₛb B)
    (hf : ∀ x y, c x y → f x = f y) {g : c.Quotient →ₛb B}
    (hg : g.comp c.strongBimonoidQuotientMk = f) : g = c.strongBimonoidLift f hf :=
  Algebra.StrongBimonoidHom.ext fun q ↦ Quotient.inductionOn' q fun x ↦ by
    change g (x : c.Quotient) = c.strongBimonoidLift f hf x
    rw [strongBimonoidLift_coe, ← strongBimonoidQuotientMk_apply]
    exact Algebra.StrongBimonoidHom.congr_fun hg x

end RingCon

section

open Algebra

namespace PaperLib.RingCon

variable {A B : Type*} [StrongBimonoid A] [StrongBimonoid B]

/-- Backwards-compatible alias for `RingCon.strongBimonoidLift_comp_quotientMk`. -/
theorem strongBimonoidLift_comp_quotientMk (c : _root_.RingCon A) (f : A →ₛb B)
    (hf : ∀ x y, c x y → f x = f y) :
    (c.strongBimonoidLift f hf).comp c.strongBimonoidQuotientMk = f :=
  _root_.RingCon.strongBimonoidLift_comp_quotientMk c f hf

/-- Backwards-compatible alias for `RingCon.strongBimonoidLift_unique`. -/
theorem strongBimonoidLift_unique (c : _root_.RingCon A) (f : A →ₛb B)
    (hf : ∀ x y, c x y → f x = f y) {g : c.Quotient →ₛb B}
    (hg : g.comp c.strongBimonoidQuotientMk = f) : g = c.strongBimonoidLift f hf :=
  _root_.RingCon.strongBimonoidLift_unique c f hf hg

end PaperLib.RingCon

end

namespace Algebra

/-! ### 4. Local finiteness, weak local finiteness, and bi-local finiteness -/

namespace StrongBimonoid

section LocalFinitenessDefs

/-- The **weak closure** `weakClosure s` of a subset `s : Set B` in a strong bimonoid `B` is the
smallest subset of `B` containing `s ∪ {0, 1}` and closed under addition `b + b'` (`b, b' ∈ C`)
and right-multiplication by generators `b * a` (`b ∈ C, a ∈ s`). -/
inductive WeakClosureMem {B : Type*} [StrongBimonoid B] (s : Set B) : B → Prop
  | mem {a : B} (ha : a ∈ s) : WeakClosureMem s a
  | zero : WeakClosureMem s 0
  | one : WeakClosureMem s 1
  | add {b₁ b₂ : B} : WeakClosureMem s b₁ → WeakClosureMem s b₂ → WeakClosureMem s (b₁ + b₂)
  | mul_right {b a : B} : WeakClosureMem s b → a ∈ s → WeakClosureMem s (b * a)

/-- The weak closure `weakClosure s : Set B` of a subset `s : Set B`. -/
@[expose] def weakClosure {B : Type*} [StrongBimonoid B] (s : Set B) : Set B :=
  {b | WeakClosureMem s b}

/-- Definitional formula for `StrongBimonoid.weakClosure`. -/
theorem weakClosure_def {B : Type*} [StrongBimonoid B] (s : Set B) :
    weakClosure s = {b | WeakClosureMem s b} := rfl

/-- Membership in `weakClosure s` holds iff `WeakClosureMem s b` holds. -/
@[simp, grind =]
theorem mem_weakClosure_iff {B : Type*} [StrongBimonoid B] {s : Set B} {b : B} :
    b ∈ weakClosure s ↔ WeakClosureMem s b := Iff.rfl

/-- `weakClosure s` is contained in any set containing `s ∪ {0, 1}` closed under addition and
right-multiplication by `s`. -/
theorem weakClosure_subset_of_closed {B : Type*} [StrongBimonoid B] {s C : Set B}
    (hs : s ⊆ C) (h0 : (0 : B) ∈ C) (h1 : (1 : B) ∈ C)
    (hadd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x + y ∈ C)
    (hmul : ∀ ⦃b a⦄, b ∈ C → a ∈ s → b * a ∈ C) :
    weakClosure s ⊆ C := by
  intro b hb
  change WeakClosureMem s b at hb
  induction hb with
  | mem ha => exact hs ha
  | zero => exact h0
  | one => exact h1
  | add _ _ ih₁ ih₂ => exact hadd ih₁ ih₂
  | mul_right _ ha ih => exact hmul ih ha

/-- `weakClosure s` is contained in the generated sub-strong-bimonoid
`SubStrongBimonoid.closure s`. -/
theorem weakClosure_subset_closure {B : Type*} [StrongBimonoid B] (s : Set B) :
    weakClosure s ⊆ (SubStrongBimonoid.closure s : Set B) :=
  weakClosure_subset_of_closed SubStrongBimonoid.subset_closure
    (SubStrongBimonoid.closure s).zero_mem (SubStrongBimonoid.closure s).one_mem
    (fun _ _ hx hy ↦ (SubStrongBimonoid.closure s).add_mem hx hy)
    (fun _ _ hb ha ↦ (SubStrongBimonoid.closure s).mul_mem hb (SubStrongBimonoid.subset_closure ha))

/-- A strong bimonoid `B` is **additively locally finite** if every finite subset generates a
finite additive submonoid `(AddSubmonoid.closure s)`. -/
@[expose] def AddLocallyFinite (B : Type*) [AddMonoid B] : Prop :=
  ∀ s : Set B, s.Finite → (AddSubmonoid.closure s : Set B).Finite

/-- Definitional formula for `StrongBimonoid.AddLocallyFinite`. -/
theorem addLocallyFinite_def (B : Type*) [AddMonoid B] :
    AddLocallyFinite B = ∀ s : Set B, s.Finite → (AddSubmonoid.closure s : Set B).Finite := rfl

/-- A strong bimonoid `B` is **multiplicatively locally finite** if every finite subset generates a
finite multiplicative submonoid `(Submonoid.closure s)`. -/
@[expose] def MulLocallyFinite (B : Type*) [Monoid B] : Prop :=
  ∀ s : Set B, s.Finite → (Submonoid.closure s : Set B).Finite

/-- Definitional formula for `StrongBimonoid.MulLocallyFinite`. -/
theorem mulLocallyFinite_def (B : Type*) [Monoid B] :
    MulLocallyFinite B = ∀ s : Set B, s.Finite → (Submonoid.closure s : Set B).Finite := rfl

/-- A strong bimonoid `B` is **bi-locally finite** if it is both additively and multiplicatively
locally finite. -/
@[expose] def BiLocallyFinite (B : Type*) [StrongBimonoid B] : Prop :=
  AddLocallyFinite B ∧ MulLocallyFinite B

/-- Definitional formula for `StrongBimonoid.BiLocallyFinite`. -/
theorem biLocallyFinite_def (B : Type*) [StrongBimonoid B] :
    BiLocallyFinite B = (AddLocallyFinite B ∧ MulLocallyFinite B) := rfl

/-- Characterization of `StrongBimonoid.BiLocallyFinite`. -/
@[grind =]
theorem biLocallyFinite_iff {B : Type*} [StrongBimonoid B] :
    BiLocallyFinite B ↔ AddLocallyFinite B ∧ MulLocallyFinite B := Iff.rfl

/-- A strong bimonoid `B` is **weakly locally finite** if every finite subset has finite weak
closure `weakClosure s`. -/
@[expose] def WeaklyLocallyFinite (B : Type*) [StrongBimonoid B] : Prop :=
  ∀ s : Set B, s.Finite → (weakClosure s).Finite

/-- Definitional formula for `StrongBimonoid.WeaklyLocallyFinite`. -/
theorem weaklyLocallyFinite_def (B : Type*) [StrongBimonoid B] :
    WeaklyLocallyFinite B = ∀ s : Set B, s.Finite → (weakClosure s).Finite := rfl

/-- A strong bimonoid `B` is **locally finite** if every finite subset generates a finite
sub-strong-bimonoid `SubStrongBimonoid.closure s`. -/
@[expose] def LocallyFinite (B : Type*) [StrongBimonoid B] : Prop :=
  ∀ s : Set B, s.Finite → (SubStrongBimonoid.closure s : Set B).Finite

/-- Definitional formula for `StrongBimonoid.LocallyFinite`. -/
theorem locallyFinite_def (B : Type*) [StrongBimonoid B] :
    LocallyFinite B = ∀ s : Set B, s.Finite → (SubStrongBimonoid.closure s : Set B).Finite := rfl

end LocalFinitenessDefs

section LocalFinitenessTheorems

variable {B : Type*} [StrongBimonoid B]

/-- Every locally finite strong bimonoid is weakly locally finite. -/
theorem LocallyFinite.weaklyLocallyFinite (hB : LocallyFinite B) : WeaklyLocallyFinite B :=
  fun s hs ↦ (hB s hs).subset (weakClosure_subset_closure s)

/-- Every weakly locally finite strong bimonoid is bi-locally finite. -/
theorem WeaklyLocallyFinite.biLocallyFinite (hB : WeaklyLocallyFinite B) : BiLocallyFinite B := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine (hB s hs).subset fun x hx ↦ ?_
    induction hx using AddSubmonoid.closure_induction with
    | mem _ hy => exact WeakClosureMem.mem hy
    | zero => exact WeakClosureMem.zero
    | add _ _ _ _ ih₁ ih₂ => exact WeakClosureMem.add ih₁ ih₂
  · have hmul : ∀ y ∈ Submonoid.closure s, ∀ b ∈ weakClosure s, b * y ∈ weakClosure s := by
      intro y hy
      induction hy using Submonoid.closure_induction with
      | mem _ ha => exact fun _ hb ↦ WeakClosureMem.mul_right hb ha
      | one => intro b hb; simpa using hb
      | mul y₁ _ _ _ ih₁ ih₂ =>
          intro b hb
          simpa [mul_assoc] using ih₂ (b * y₁) (ih₁ b hb)
    exact (hB s hs).subset fun x hx ↦ by simpa using hmul x hx 1 WeakClosureMem.one

/-- Under right distributivity, bi-local finiteness implies weak local finiteness
(Droste–Stüber–Vogler, 2010). -/
theorem weaklyLocallyFinite_of_biLocallyFinite [RightDistribClass B] (hB : BiLocallyFinite B) :
    WeaklyLocallyFinite B := by
  intro s hs
  let s' : Set B := s ∪ {0, 1}
  have hs' : s'.Finite := hs.union ((Set.finite_singleton _).insert _)
  let M : Set B := (Submonoid.closure s' : Set B)
  have hM : M.Finite := hB.2 s' hs'
  let C : AddSubmonoid B := AddSubmonoid.closure M
  have hC : (C : Set B).Finite := hB.1 M hM
  refine hC.subset (weakClosure_subset_of_closed ?_ C.zero_mem ?_
    (fun _ _ hx hy ↦ C.add_mem hx hy) ?_)
  · exact fun a ha ↦ AddSubmonoid.subset_closure (Submonoid.subset_closure (Or.inl ha))
  · exact AddSubmonoid.subset_closure (Submonoid.one_mem _)
  · intro b a hb ha
    induction hb using AddSubmonoid.closure_induction with
    | mem _ hm =>
        exact AddSubmonoid.subset_closure
          (Submonoid.mul_mem _ hm (Submonoid.subset_closure (Or.inl ha)))
    | zero => rw [zero_mul]; exact C.zero_mem
    | add _ _ _ _ ihx ihy => rw [right_distrib]; exact C.add_mem ihx ihy

/-- **Coincidence of weak local finiteness and bi-local finiteness**: in any right-distributive
strong bimonoid `B`, `WeaklyLocallyFinite B` holds if and only if `BiLocallyFinite B` holds. -/
theorem weaklyLocallyFinite_iff_biLocallyFinite [RightDistribClass B] :
    WeaklyLocallyFinite B ↔ BiLocallyFinite B :=
  ⟨WeaklyLocallyFinite.biLocallyFinite, weaklyLocallyFinite_of_biLocallyFinite⟩

end LocalFinitenessTheorems

end StrongBimonoid

private lemma sum_add_sum_eq_sum_union {B : Type*} [AddCommMonoid B] [IsAddIdempotent B]
    [DecidableEq B] (u v : Finset B) : (∑ x ∈ u, x) + (∑ x ∈ v, x) = ∑ x ∈ u ∪ v, x := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert z u hz ih =>
      rw [Finset.sum_insert hz, add_assoc, ih]
      by_cases hzv : z ∈ u ∪ v
      · have hs' : insert z (u ∪ v) = u ∪ v := Finset.insert_eq_of_mem hzv
        rw [Finset.insert_union, hs', ← Finset.add_sum_erase (u ∪ v) _ hzv,
          ← add_assoc, IsAddIdempotent.add_eq_self z]
      · rw [Finset.insert_union, Finset.sum_insert hzv]

/-- Every additively idempotent commutative monoid `(B, +, 0)` is additively locally finite, since
every finite subset sum reduces to the sum of a subset of `s`. -/
theorem IsAddIdempotent.addLocallyFinite (B : Type*) [AddCommMonoid B] [IsAddIdempotent B] :
    StrongBimonoid.AddLocallyFinite B := by
  classical
  intro s hs
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  have hsub : (AddSubmonoid.closure (t : Set B) : Set B) ⊆
      Set.range (fun u : t.powerset ↦ ∑ x ∈ u.1, x) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem a ha =>
        exact ⟨⟨{a}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha)⟩, by simp⟩
    | zero => exact ⟨⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset t)⟩, by simp⟩
    | add _ _ _ _ iha ihb =>
        rcases iha with ⟨⟨u, hu⟩, rfl⟩
        rcases ihb with ⟨⟨v, hv⟩, rfl⟩
        refine ⟨⟨u ∪ v, Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv))⟩, ?_⟩
        exact (sum_add_sum_eq_sum_union u v).symm
  exact (Set.finite_range _).subset hsub

end Algebra
