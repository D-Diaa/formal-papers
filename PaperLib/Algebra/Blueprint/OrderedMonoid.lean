/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.GroupAction.Hom

import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Multiplicative Preorders, Pointed $M$-Sets, and Tensor Products of $M$-Sets

This module develops the monoid and $M$-set constructions underlying ordered blueprints:

1. **Multiplicative preorders and ordered quotients** (`MonoidPreorder`):
   two-sided multiplicative preorders on a magma or monoid `M`, their complete lattice and
   inductive closure `monoidPreorderGen`, the induced congruence `equivCon`, the ordered quotient
   monoid `MonoidPreorder.Quotient`, and the universal property for `OrderMonoidHom`.
2. **Coproducts of pointed sets and pointed $M$-sets** (`PointedWedge`):
   the wedge sum $\bigvee_{i \in I} X_i$ identifying all basepoints `0`, with canonical
   `MulActionWithZero` and universal property `PointedWedge.lift` / `PointedWedge.liftActionEquiv`.
3. **Tensor products of $M$-sets** (`MonoidTensor`, `MonoidBilHom`):
   quotients of `X₁ × X₂` by `(m • x₁, x₂) ~ (x₁, m • x₂)`, inherited `MulActionWithZero` over
   pointed commutative monoids, and the bijection `MonoidTensor.liftEquiv` between $M$-bilinear
   maps and $M$-equivariant maps.

## Main declarations

- `Blueprint.MonoidPreorder`, `Blueprint.monoidPreorderGen`, `Blueprint.MonoidPreorder.equivCon`,
  `Blueprint.MonoidPreorder.Quotient`, `Blueprint.MonoidPreorder.quotMk`,
  `Blueprint.MonoidPreorder.lift`, `Blueprint.MonoidPreorder.liftEquiv`
- `Blueprint.PointedWedge`, `Blueprint.PointedWedge.mk`, `Blueprint.PointedWedge.lift`,
  `Blueprint.PointedWedge.liftAction`, `Blueprint.PointedWedge.liftActionEquiv`
- `Blueprint.MonoidBilHom`, `Blueprint.MonoidTensor`, `Blueprint.MonoidTensor.tmul`,
  `Blueprint.MonoidTensor.lift`, `Blueprint.MonoidTensor.liftEquiv`
-/

@[expose] public section

open Function

namespace Blueprint

/-! ### 1. Multiplicative Preorders and Ordered Quotients -/

/-- A multiplicative preorder on a type `M` with multiplication: a reflexive, transitive relation
closed under both left and right multiplication. -/
structure MonoidPreorder (M : Type*) [Mul M] where
  /-- The underlying binary relation of the multiplicative preorder. -/
  le : M → M → Prop
  /-- Reflexivity of the preorder. -/
  refl' : ∀ a : M, le a a
  /-- Transitivity of the preorder. -/
  trans' : ∀ {a b c : M}, le a b → le b c → le a c
  /-- Compatibility with left multiplication. -/
  mul_left' : ∀ (c : M) {a b : M}, le a b → le (c * a) (c * b)
  /-- Compatibility with right multiplication. -/
  mul_right' : ∀ {a b : M} (c : M), le a b → le (a * c) (b * c)

namespace MonoidPreorder

section Basic

variable {M N : Type*} [Mul M] [Mul N]

/-- Function-like coercion from `MonoidPreorder M` to binary relations `M → M → Prop`. -/
@[macro_inline]
instance instFunLike : FunLike (MonoidPreorder M) M (M → Prop) where
  coe r := r.le
  coe_injective r s h := by
    cases r
    cases s
    simp only [mk.injEq]
    exact h

/-- The relation field `r.le` agrees with coercion `⇑r`. -/
theorem rel_eq_coe (r : MonoidPreorder M) : r.le = r := rfl

/-- Extensionality for multiplicative preorders by pointwise equivalence. -/
@[ext]
theorem ext {r s : MonoidPreorder M} (h : ∀ a b : M, r a b ↔ s a b) : r = s :=
  DFunLike.coe_injective <| by ext a b; exact h a b

/-- Reflexivity of a `MonoidPreorder`. -/
@[refl, simp]
theorem refl (r : MonoidPreorder M) (a : M) : r a a := r.refl' a

/-- Transitivity of a `MonoidPreorder`. -/
@[trans]
theorem trans {r : MonoidPreorder M} {a b c : M} (h₁ : r a b) (h₂ : r b c) : r a c :=
  r.trans' h₁ h₂

/-- Left multiplication preserves a `MonoidPreorder`. -/
theorem mul_left (r : MonoidPreorder M) (c : M) {a b : M} (h : r a b) : r (c * a) (c * b) :=
  r.mul_left' c h

/-- Right multiplication preserves a `MonoidPreorder`. -/
theorem mul_right (r : MonoidPreorder M) {a b : M} (c : M) (h : r a b) : r (a * c) (b * c) :=
  r.mul_right' c h

/-- Simultaneous left and right monotonicity in a `MonoidPreorder`. -/
theorem mul (r : MonoidPreorder M) {w x y z : M} (h₁ : r w x) (h₂ : r y z) :
    r (w * y) (x * z) :=
  r.trans (r.mul_right y h₁) (r.mul_left x h₂)

/-- Inclusion order on `MonoidPreorder M`. -/
instance instLE : LE (MonoidPreorder M) where
  le r s := ∀ ⦃a b : M⦄, r a b → s a b

/-- Unfolding `r ≤ s` on `MonoidPreorder M`. -/
theorem le_def {r s : MonoidPreorder M} : r ≤ s ↔ ∀ ⦃a b : M⦄, r a b → s a b := Iff.rfl

/-- Partial order on `MonoidPreorder M`. -/
instance instPartialOrder : PartialOrder (MonoidPreorder M) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- The bottom multiplicative preorder is equality. -/
instance instBot : Bot (MonoidPreorder M) where
  bot :=
    { le := (· = ·)
      refl' := fun _ ↦ rfl
      trans' := Eq.trans
      mul_left' := fun c _ _ h ↦ congrArg (c * ·) h
      mul_right' := fun c h ↦ congrArg (· * c) h }

/-- The top multiplicative preorder relates all pairs. -/
instance instTop : Top (MonoidPreorder M) where
  top :=
    { le := fun _ _ ↦ True
      refl' := fun _ ↦ trivial
      trans' := fun _ _ ↦ trivial
      mul_left' := fun _ _ _ _ ↦ trivial
      mul_right' := fun _ _ ↦ trivial }

/-- Infimum of two multiplicative preorders. -/
instance instMin : Min (MonoidPreorder M) where
  min r s :=
    { le := fun a b ↦ r a b ∧ s a b
      refl' := fun a ↦ ⟨r.refl a, s.refl a⟩
      trans' := fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, s.trans h₁.2 h₂.2⟩
      mul_left' := fun c _ _ h ↦ ⟨r.mul_left c h.1, s.mul_left c h.2⟩
      mul_right' := fun c h ↦ ⟨r.mul_right c h.1, s.mul_right c h.2⟩ }

/-- Arbitrary infimum of multiplicative preorders. -/
instance instInfSet : InfSet (MonoidPreorder M) where
  sInf S :=
    { le := fun a b ↦ ∀ r ∈ S, r a b
      refl' := fun a r _ ↦ r.refl a
      trans' := fun h₁ h₂ r hr ↦ r.trans (h₁ r hr) (h₂ r hr)
      mul_left' := fun c _ _ h r hr ↦ r.mul_left c (h r hr)
      mul_right' := fun c h r hr ↦ r.mul_right c (h r hr) }

/-- Complete lattice structure on `MonoidPreorder M`. -/
instance instCompleteLattice : CompleteLattice (MonoidPreorder M) where
  __ := completeLatticeOfInf (MonoidPreorder M) fun _ ↦
    ⟨fun _ hr _ _ h ↦ h _ hr, fun _ hr _ _ h _ hr' ↦ hr hr' h⟩
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := Top.top
  le_top _ _ _ _ := trivial
  bot := Bot.bot
  bot_le r _ _ h := h ▸ r.refl _

/-- Default inhabitant of `MonoidPreorder M`. -/
instance instInhabited : Inhabited (MonoidPreorder M) := ⟨⊥⟩

/-- Characterization of `⊥ : MonoidPreorder M`. -/
@[simp, grind =]
theorem bot_apply (a b : M) : (⊥ : MonoidPreorder M) a b ↔ a = b := Iff.rfl

/-- Characterization of `⊤ : MonoidPreorder M`. -/
@[simp, grind =]
theorem top_apply (a b : M) : (⊤ : MonoidPreorder M) a b ↔ True := Iff.rfl

/-- Characterization of `(r ⊓ s) a b`. -/
@[simp, grind =]
theorem inf_apply (r s : MonoidPreorder M) (a b : M) : (r ⊓ s) a b ↔ r a b ∧ s a b := Iff.rfl

/-- Characterization of `(sInf S) a b`. -/
@[simp, grind =]
theorem sInf_apply (S : Set (MonoidPreorder M)) (a b : M) :
    sInf S a b ↔ ∀ r ∈ S, r a b := Iff.rfl

/-- Inductive closure of a binary relation into a multiplicative preorder. -/
inductive Inductive (H : M → M → Prop) : M → M → Prop
  /-- Generating pair in `H`. -/
  | of {a b : M} : H a b → Inductive H a b
  /-- Reflexivity. -/
  | refl (a : M) : Inductive H a a
  /-- Transitivity. -/
  | trans {a b c : M} : Inductive H a b → Inductive H b c → Inductive H a c
  /-- Compatibility with left multiplication. -/
  | mul_left (c : M) {a b : M} : Inductive H a b → Inductive H (c * a) (c * b)
  /-- Compatibility with right multiplication. -/
  | mul_right {a b : M} (c : M) : Inductive H a b → Inductive H (a * c) (b * c)

end Basic

end MonoidPreorder

section Gen

variable {M : Type*} [Mul M]

/-- The smallest multiplicative preorder on `M` containing a binary relation `H`. -/
def monoidPreorderGen (H : M → M → Prop) : MonoidPreorder M where
  le := MonoidPreorder.Inductive H
  refl' := MonoidPreorder.Inductive.refl
  trans' := MonoidPreorder.Inductive.trans
  mul_left' := MonoidPreorder.Inductive.mul_left
  mul_right' := MonoidPreorder.Inductive.mul_right

/-- Definitional unfolding of `monoidPreorderGen`. -/
theorem monoidPreorderGen_def (H : M → M → Prop) :
    monoidPreorderGen H =
      { le := MonoidPreorder.Inductive H
        refl' := MonoidPreorder.Inductive.refl
        trans' := MonoidPreorder.Inductive.trans
        mul_left' := MonoidPreorder.Inductive.mul_left
        mul_right' := MonoidPreorder.Inductive.mul_right } := rfl

/-- Any generating pair `H a b` holds in `monoidPreorderGen H`. -/
theorem rel_monoidPreorderGen {H : M → M → Prop} {a b : M} (h : H a b) :
    monoidPreorderGen H a b :=
  MonoidPreorder.Inductive.of h

/-- Induction principle for `monoidPreorderGen H`. -/
theorem monoidPreorderGen_induction {H : M → M → Prop}
    {motive : ∀ a b : M, monoidPreorderGen H a b → Prop}
    (of : ∀ ⦃a b : M⦄ (h : H a b), motive a b (rel_monoidPreorderGen h))
    (refl : ∀ a : M, motive a a ((monoidPreorderGen H).refl a))
    (trans : ∀ ⦃a b c : M⦄ (h₁ : monoidPreorderGen H a b) (h₂ : monoidPreorderGen H b c),
      motive a b h₁ → motive b c h₂ → motive a c (h₁.trans h₂))
    (mul_left : ∀ (c : M) ⦃a b : M⦄ (h : monoidPreorderGen H a b),
      motive a b h → motive (c * a) (c * b) ((monoidPreorderGen H).mul_left c h))
    (mul_right : ∀ ⦃a b : M⦄ (c : M) (h : monoidPreorderGen H a b),
      motive a b h → motive (a * c) (b * c) ((monoidPreorderGen H).mul_right c h))
    {a b : M} (h : monoidPreorderGen H a b) : motive a b h := by
  induction h with
  | of h₀ => exact of h₀
  | refl a => exact refl a
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂
  | mul_left c h₀ ih => exact mul_left c h₀ ih
  | mul_right c h₀ ih => exact mul_right c h₀ ih

/-- Universal property of `monoidPreorderGen`: `monoidPreorderGen H ≤ r` iff `H ⊆ r`. -/
@[simp, grind =]
theorem monoidPreorderGen_le {H : M → M → Prop} {r : MonoidPreorder M} :
    monoidPreorderGen H ≤ r ↔ ∀ a b : M, H a b → r a b := by
  refine ⟨fun h a b hab ↦ h (rel_monoidPreorderGen hab), fun h a b hab ↦ ?_⟩
  induction hab using monoidPreorderGen_induction with
  | of h₀ => exact h _ _ h₀
  | refl x => exact r.refl x
  | trans _ _ ih₁ ih₂ => exact r.trans ih₁ ih₂
  | mul_left c _ ih => exact r.mul_left c ih
  | mul_right c _ ih => exact r.mul_right c ih

/-- Monotonicity of `monoidPreorderGen` in the generating relation. -/
theorem monoidPreorderGen_mono {H₁ H₂ : M → M → Prop} (h : ∀ a b : M, H₁ a b → H₂ a b) :
    monoidPreorderGen H₁ ≤ monoidPreorderGen H₂ :=
  monoidPreorderGen_le.mpr fun _ _ hab ↦ rel_monoidPreorderGen (h _ _ hab)

/-- Galois insertion between binary relations and multiplicative preorders. -/
def monoidPreorderGenGI :
    GaloisInsertion (monoidPreorderGen (M := M)) DFunLike.coe where
  choice H _ := monoidPreorderGen H
  gc _ _ := monoidPreorderGen_le
  le_l_u _ _ _ h := rel_monoidPreorderGen h
  choice_eq _ _ := rfl

end Gen

namespace MonoidPreorder

section Quotient

variable {M N : Type*}

/-- The multiplicative congruence `a ~ b ↔ r a b ∧ r b a` induced by a multiplicative preorder
`r`. -/
def equivCon [Mul M] (r : MonoidPreorder M) : Con M where
  r a b := r a b ∧ r b a
  iseqv :=
    { refl := fun a ↦ ⟨r.refl a, r.refl a⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, r.trans h₂.2 h₁.2⟩ }
  mul' h₁ h₂ := ⟨r.mul h₁.1 h₂.1, r.mul h₁.2 h₂.2⟩

/-- Definitional unfolding of `MonoidPreorder.equivCon`. -/
theorem equivCon_def [Mul M] (r : MonoidPreorder M) :
    r.equivCon =
      { r := fun a b ↦ r a b ∧ r b a
        iseqv := ⟨fun a ↦ ⟨r.refl a, r.refl a⟩, fun h ↦ ⟨h.2, h.1⟩,
          fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, r.trans h₂.2 h₁.2⟩⟩
        mul' := fun h₁ h₂ ↦ ⟨r.mul h₁.1 h₂.1, r.mul h₁.2 h₂.2⟩ } := rfl

/-- Pointwise evaluation of `MonoidPreorder.equivCon`. -/
@[simp, grind =]
theorem equivCon_apply [Mul M] (r : MonoidPreorder M) (a b : M) :
    r.equivCon a b ↔ r a b ∧ r b a := Iff.rfl

/-- Pullback of a `MonoidPreorder N` along a multiplicative homomorphism `f : M →ₙ* N`. -/
def comap [Mul M] [Mul N] (r : MonoidPreorder N) (f : M →ₙ* N) : MonoidPreorder M where
  le a b := r (f a) (f b)
  refl' a := r.refl (f a)
  trans' h₁ h₂ := r.trans h₁ h₂
  mul_left' c _ _ h := by simpa only [map_mul] using r.mul_left (f c) h
  mul_right' c h := by simpa only [map_mul] using r.mul_right (f c) h

/-- Pointwise characterization of `MonoidPreorder.comap`. -/
@[simp, grind =]
theorem comap_apply [Mul M] [Mul N] (r : MonoidPreorder N) (f : M →ₙ* N) (a b : M) :
    r.comap f a b ↔ r (f a) (f b) := Iff.rfl

/-- The quotient of `M` by the congruence `r.equivCon` induced by a multiplicative preorder
`r`. -/
def Quotient [Mul M] (r : MonoidPreorder M) : Type _ :=
  r.equivCon.Quotient

/-- Canonical projection from `M` to `r.Quotient` when `M` only carries `Mul`. -/
def toQuot [Mul M] (r : MonoidPreorder M) (a : M) : r.Quotient :=
  Quotient.mk r.equivCon.toSetoid a

/-- Definitional unfolding of `MonoidPreorder.toQuot`. -/
theorem toQuot_def [Mul M] (r : MonoidPreorder M) (a : M) :
    r.toQuot a = Quotient.mk r.equivCon.toSetoid a := rfl

/-- Induction principle for `MonoidPreorder.Quotient`. -/
theorem quotient_ind [Mul M] {r : MonoidPreorder M} {motive : r.Quotient → Prop}
    (h : ∀ a : M, motive (r.toQuot a)) (x : r.Quotient) : motive x :=
  Quot.ind h x

/-- Binary induction principle for `MonoidPreorder.Quotient`. -/
theorem quotient_ind₂ [Mul M] {r : MonoidPreorder M} {motive : r.Quotient → r.Quotient → Prop}
    (h : ∀ a b : M, motive (r.toQuot a) (r.toQuot b)) (x y : r.Quotient) : motive x y :=
  quotient_ind (motive := fun x ↦ motive x y)
    (fun a ↦ quotient_ind (motive := fun y ↦ motive (r.toQuot a) y) (fun b ↦ h a b) y) x

/-- Ternary induction principle for `MonoidPreorder.Quotient`. -/
theorem quotient_ind₃ [Mul M] {r : MonoidPreorder M}
    {motive : r.Quotient → r.Quotient → r.Quotient → Prop}
    (h : ∀ a b c : M, motive (r.toQuot a) (r.toQuot b) (r.toQuot c))
    (x y z : r.Quotient) : motive x y z :=
  quotient_ind (motive := fun x ↦ motive x y z)
    (fun a ↦ quotient_ind (motive := fun y ↦ motive (r.toQuot a) y z)
      (fun b ↦ quotient_ind (motive := fun z ↦ motive (r.toQuot a) (r.toQuot b) z)
        (fun c ↦ h a b c) z) y) x

/-- Multiplication on `r.Quotient`. -/
instance instMulQuotient [Mul M] (r : MonoidPreorder M) : Mul r.Quotient :=
  inferInstanceAs (Mul r.equivCon.Quotient)

/-- `One` on `r.Quotient` when `M` has `1`. -/
instance instOneQuotient [MulOneClass M] (r : MonoidPreorder M) : One r.Quotient :=
  inferInstanceAs (One r.equivCon.Quotient)

/-- `MulOneClass` structure on `r.Quotient`. -/
instance instMulOneClassQuotient [MulOneClass M] (r : MonoidPreorder M) :
    MulOneClass r.Quotient :=
  inferInstanceAs (MulOneClass r.equivCon.Quotient)

/-- `Zero` on `r.Quotient` when `M` has `0` and `Mul`. -/
instance instZeroQuotient [Mul M] [Zero M] (r : MonoidPreorder M) : Zero r.Quotient :=
  ⟨r.toQuot 0⟩

/-- `Monoid` structure on `r.Quotient`. -/
instance instMonoidQuotient [Monoid M] (r : MonoidPreorder M) : Monoid r.Quotient :=
  inferInstanceAs (Monoid r.equivCon.Quotient)

/-- `CommMonoid` structure on `r.Quotient`. -/
instance instCommMonoidQuotient [CommMonoid M] (r : MonoidPreorder M) : CommMonoid r.Quotient :=
  inferInstanceAs (CommMonoid r.equivCon.Quotient)

/-- `toQuot` respects multiplication on `r.Quotient`. -/
@[simp]
theorem toQuot_mul [Mul M] (r : MonoidPreorder M) (a b : M) :
    r.toQuot a * r.toQuot b = r.toQuot (a * b) := rfl

/-- `MonoidWithZero` structure on `r.Quotient`. -/
instance instMonoidWithZeroQuotient [MonoidWithZero M] (r : MonoidPreorder M) :
    MonoidWithZero r.Quotient where
  __ := instMonoidQuotient r
  zero := 0
  zero_mul := quotient_ind (motive := fun x ↦ 0 * x = 0) fun a ↦ by
    change r.toQuot 0 * r.toQuot a = r.toQuot 0
    rw [toQuot_mul, zero_mul]
  mul_zero := quotient_ind (motive := fun x ↦ x * 0 = 0) fun a ↦ by
    change r.toQuot a * r.toQuot 0 = r.toQuot 0
    rw [toQuot_mul, mul_zero]

/-- `CommMonoidWithZero` structure on `r.Quotient`. -/
instance instCommMonoidWithZeroQuotient [CommMonoidWithZero M] (r : MonoidPreorder M) :
    CommMonoidWithZero r.Quotient where
  __ := instCommMonoidQuotient r
  zero_mul := (instMonoidWithZeroQuotient r).zero_mul
  mul_zero := (instMonoidWithZeroQuotient r).mul_zero

/-- Order relation on `r.Quotient` induced by `r`. -/
instance instLEQuotient [Mul M] (r : MonoidPreorder M) : LE r.Quotient where
  le x y := @Quotient.liftOn₂ _ _ _ r.equivCon.toSetoid r.equivCon.toSetoid x y
    (fun a b ↦ r a b) fun _ _ _ _ h₁ h₂ ↦
      propext ⟨fun h ↦ r.trans h₁.2 (r.trans h h₂.1), fun h ↦ r.trans h₁.1 (r.trans h h₂.2)⟩

/-- Partial order on `r.Quotient` induced by `r`. -/
instance instPartialOrderQuotient [Mul M] (r : MonoidPreorder M) : PartialOrder r.Quotient where
  toLE := r.instLEQuotient
  le_refl x := quotient_ind (motive := fun x ↦ x ≤ x) (fun a ↦ r.refl a) x
  le_trans x y z := quotient_ind₃ (motive := fun x y z ↦ x ≤ y → y ≤ z → x ≤ z)
    (fun _ _ _ h₁ h₂ ↦ r.trans h₁ h₂) x y z
  le_antisymm x y := quotient_ind₂ (motive := fun x y ↦ x ≤ y → y ≤ x → x = y)
    (fun a b h₁ h₂ ↦ @Quotient.sound M r.equivCon.toSetoid a b ⟨h₁, h₂⟩) x y

/-- Left multiplication is monotone on `r.Quotient`. -/
instance instMulLeftMonoQuotient [Mul M] (r : MonoidPreorder M) : MulLeftMono r.Quotient where
  elim c a b := quotient_ind₃ (motive := fun c' a' b' ↦ a' ≤ b' → c' * a' ≤ c' * b')
    (fun c' _ _ h ↦ r.mul_left c' h) c a b

/-- Right multiplication is monotone on `r.Quotient`. -/
instance instMulRightMonoQuotient [Mul M] (r : MonoidPreorder M) : MulRightMono r.Quotient where
  elim c a b := quotient_ind₃ (motive := fun c' a' b' ↦ a' ≤ b' → a' * c' ≤ b' * c')
    (fun c' _ _ h ↦ r.mul_right c' h) c a b

/-- Canonical quotient homomorphism `M →* r.Quotient` induced by `r`. -/
def quotMk [MulOneClass M] (r : MonoidPreorder M) : M →* r.Quotient where
  toFun a := r.toQuot a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `MonoidPreorder.quotMk`. -/
theorem quotMk_def [MulOneClass M] (r : MonoidPreorder M) (a : M) :
    r.quotMk a = r.toQuot a := rfl

/-- `r.quotMk` preserves `0` when `M` is a `MulZeroOneClass`. -/
@[simp]
theorem quotMk_zero [MulZeroOneClass M] (r : MonoidPreorder M) : r.quotMk 0 = 0 := rfl

/-- Surjectivity of `r.quotMk`. -/
theorem quotMk_surjective [MulOneClass M] (r : MonoidPreorder M) : Function.Surjective r.quotMk :=
  Quotient.mk_surjective

/-- Characterization of `≤` on `r.Quotient`. -/
@[simp, grind =]
theorem quotMk_le_quotMk_iff [MulOneClass M] (r : MonoidPreorder M) (a b : M) :
    r.quotMk a ≤ r.quotMk b ↔ r a b := Iff.rfl

/-- Characterization of equality on `r.Quotient`. -/
@[simp, grind =]
theorem quotMk_eq_quotMk_iff [MulOneClass M] (r : MonoidPreorder M) (a b : M) :
    r.quotMk a = r.quotMk b ↔ r a b ∧ r b a :=
  ⟨fun h ↦ @Quotient.exact _ r.equivCon.toSetoid _ _ h,
   fun h ↦ @Quotient.sound M r.equivCon.toSetoid a b h⟩

/-- Universal property lift of a monoid morphism `f : M →* N` respecting `r` to an
order-preserving morphism `r.Quotient →*o N`. -/
def lift [MulOneClass M] [MulOneClass N] [PartialOrder N]
    (r : MonoidPreorder M) (f : M →* N) (hf : ∀ a b : M, r a b → f a ≤ f b) :
    r.Quotient →*o N where
  toFun x := @Quotient.liftOn _ _ r.equivCon.toSetoid x f fun a b hab ↦
    le_antisymm (hf a b hab.1) (hf b a hab.2)
  map_one' := f.map_one
  map_mul' := quotient_ind₂ fun a b ↦ f.map_mul a b
  monotone' := quotient_ind₂ (motive := fun x y ↦ x ≤ y → _ ≤ _) fun a b hab ↦ hf a b hab

/-- Evaluating `r.lift f hf` on `r.quotMk a`. -/
@[simp, grind =]
theorem lift_quotMk [MulOneClass M] [MulOneClass N] [PartialOrder N]
    (r : MonoidPreorder M) (f : M →* N) (hf : ∀ a b : M, r a b → f a ≤ f b) (a : M) :
    r.lift f hf (r.quotMk a) = f a := rfl

/-- Uniqueness of morphisms out of `r.Quotient` agreeing on `r.quotMk`. -/
@[ext]
theorem hom_ext [MulOneClass M] [MulOneClass N] [Preorder N]
    {r : MonoidPreorder M} {g₁ g₂ : r.Quotient →*o N}
    (h : g₁.toMonoidHom.comp r.quotMk = g₂.toMonoidHom.comp r.quotMk) : g₁ = g₂ :=
  OrderMonoidHom.ext <|
    quotient_ind (motive := fun x ↦ g₁ x = g₂ x) fun a ↦ DFunLike.congr_fun h a

/-- Universal bijection between monoid morphisms `M →* N` respecting `r` and order-preserving
monoid morphisms `r.Quotient →*o N`. -/
def liftEquiv [MulOneClass M] [MulOneClass N] [PartialOrder N]
    (r : MonoidPreorder M) :
    {f : M →* N // ∀ a b : M, r a b → f a ≤ f b} ≃ (r.Quotient →*o N) where
  toFun f := r.lift f.1 f.2
  invFun g := ⟨g.toMonoidHom.comp r.quotMk, fun a b hab ↦
    OrderHomClass.monotone g ((r.quotMk_le_quotMk_iff a b).mpr hab)⟩
  left_inv _ := Subtype.ext <| MonoidHom.ext fun _ ↦ rfl
  right_inv _ := hom_ext <| MonoidHom.ext fun _ ↦ rfl

/-- Evaluating `r.liftEquiv` at `f`. -/
@[simp, grind =]
theorem liftEquiv_apply [MulOneClass M] [MulOneClass N] [PartialOrder N]
    (r : MonoidPreorder M) (f : {f : M →* N // ∀ a b : M, r a b → f a ≤ f b}) :
    r.liftEquiv f = r.lift f.1 f.2 := rfl

/-- Evaluating `r.liftEquiv.symm` at `g`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply [MulOneClass M] [MulOneClass N] [PartialOrder N]
    (r : MonoidPreorder M) (g : r.Quotient →*o N) :
    (r.liftEquiv.symm g).1 = g.toMonoidHom.comp r.quotMk := rfl

end Quotient

end MonoidPreorder

/-! ### 2. Coproduct of Pointed Sets and Pointed $M$-Sets (`PointedWedge`) -/

section PointedWedge

/-- Equivalence relation on `Option (Σ i, X i)` collapsing `none` and every `some ⟨i, 0⟩` to a
single basepoint. -/
def pointedWedgeSetoid {ι : Type*} (X : ι → Type*) [∀ i, Zero (X i)] :
    Setoid (Option (Σ i, X i)) where
  r u v := u = v ∨
    (match u with | none => True | some ⟨_, x⟩ => x = 0) ∧
    (match v with | none => True | some ⟨_, y⟩ => y = 0)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm) fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩
      trans := fun h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨hu, hv⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hw⟩
          · exact Or.inr ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hw⟩ }

/-- The coproduct (wedge sum) $\bigvee_{i \in I} X_i$ of a family of pointed sets `X i` with
distinguished basepoint `0`, identifying all `0 : X i`. Works uniformly even when `ι` is empty. -/
def PointedWedge {ι : Type*} (X : ι → Type*) [∀ i, Zero (X i)] : Type _ :=
  Quotient (pointedWedgeSetoid X)

namespace PointedWedge

variable {ι : Type*} {X : ι → Type*} [∀ i, Zero (X i)]

/-- Distinguished basepoint `0` of `PointedWedge X`. -/
instance instZero : Zero (PointedWedge X) :=
  ⟨Quotient.mk (pointedWedgeSetoid X) none⟩

/-- `PointedWedge X` is inhabited by `0`. -/
instance instInhabited : Inhabited (PointedWedge X) := ⟨0⟩

/-- Canonical inclusion of `X i` into `PointedWedge X`. -/
def mk (i : ι) (x : X i) : PointedWedge X :=
  Quotient.mk (pointedWedgeSetoid X) (some ⟨i, x⟩)

/-- Definitional unfolding of `PointedWedge.mk`. -/
theorem mk_def (i : ι) (x : X i) :
    mk i x = Quotient.mk (pointedWedgeSetoid X) (some ⟨i, x⟩) := rfl

/-- The basepoint of each summand maps to `0` in `PointedWedge X`. -/
@[simp, grind =]
theorem mk_zero (i : ι) : mk (X := X) i 0 = 0 :=
  @Quotient.sound (Option (Σ i, X i)) (pointedWedgeSetoid X) (some ⟨i, 0⟩) none
    (Or.inr ⟨rfl, trivial⟩)

/-- Characterization of when `mk i x = 0` in `PointedWedge X`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {i : ι} {x : X i} : mk i x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases @Quotient.exact _ (pointedWedgeSetoid X) _ _ h with h' | ⟨hx, _⟩
    · cases h'
    · exact hx
  · rintro rfl
    exact mk_zero i

/-- Equality test for two summand images in `PointedWedge X`. -/
theorem mk_eq_mk_iff {i j : ι} {x : X i} {y : X j} :
    mk i x = mk j y ↔ (i = j ∧ HEq x y) ∨ (x = 0 ∧ y = 0) := by
  constructor
  · intro h
    rcases @Quotient.exact _ (pointedWedgeSetoid X) _ _ h with h' | ⟨hx, hy⟩
    · cases h'
      exact Or.inl ⟨rfl, HEq.rfl⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨rfl, hxy⟩ | ⟨rfl, rfl⟩)
    · cases hxy
      rfl
    · rw [mk_zero, mk_zero]

/-- Injectivity of each canonical inclusion `mk i : X i → PointedWedge X`. -/
theorem mk_injective (i : ι) : Function.Injective (mk (X := X) i) := by
  intro x y h
  rcases mk_eq_mk_iff.mp h with ⟨_, hxy⟩ | ⟨rfl, rfl⟩
  · exact eq_of_heq hxy
  · rfl

/-- Induction principle for `PointedWedge X`: every element is either `0` or `mk i x`. -/
theorem induction {motive : PointedWedge X → Prop}
    (zero : motive 0) (mk_pt : ∀ i (x : X i), motive (mk i x))
    (z : PointedWedge X) : motive z :=
  @Quotient.inductionOn _ (pointedWedgeSetoid X) motive z fun u ↦ match u with
    | none => zero
    | some ⟨i, x⟩ => mk_pt i x

/-- Over an empty index type `ι`, `PointedWedge X` is a subsingleton (`{0}`). -/
theorem subsingleton_of_isEmpty [IsEmpty ι] : Subsingleton (PointedWedge X) where
  allEq a b := by
    have hzero : ∀ z : PointedWedge X, z = 0 := by
      intro z
      induction z using induction with
      | zero => rfl
      | mk_pt i _ => exact (IsEmpty.false i).elim
    exact (hzero a).trans (hzero b).symm

section Action

variable {M : Type*}

/-- Scalar action of `M` on `PointedWedge X` when each `X i` has `[SMulZeroClass M (X i)]`. -/
instance instSMulZeroClass [∀ i, SMulZeroClass M (X i)] : SMulZeroClass M (PointedWedge X) where
  smul m z := @Quotient.liftOn _ _ (pointedWedgeSetoid X) z
    (fun u ↦ match u with
      | none => (0 : PointedWedge X)
      | some ⟨i, x⟩ => mk i (m • x))
    (fun u v huv ↦ by
      rcases huv with rfl | ⟨hu, hv⟩
      · rfl
      · cases u with
        | none =>
          cases v with
          | none => rfl
          | some q =>
            rcases q with ⟨j, y⟩
            dsimp at hv ⊢
            rw [hv, smul_zero, mk_zero]
        | some p =>
          rcases p with ⟨i, x⟩
          dsimp at hu
          cases v with
          | none => dsimp; rw [hu, smul_zero, mk_zero]
          | some q =>
            rcases q with ⟨j, y⟩
            dsimp at hv ⊢
            rw [hu, hv, smul_zero, smul_zero, mk_zero, mk_zero])
  smul_zero _ := rfl

/-- Distributing scalar multiplication over `PointedWedge.mk`. -/
@[simp, grind =]
theorem smul_mk [∀ i, SMulZeroClass M (X i)] (m : M) (i : ι) (x : X i) :
    m • mk i x = mk i (m • x) := rfl

/-- Pointed `MulActionWithZero` on `PointedWedge X`. -/
instance instMulActionWithZero [MonoidWithZero M] [∀ i, MulActionWithZero M (X i)] :
    MulActionWithZero M (PointedWedge X) where
  one_smul z := by
    induction z using induction with
    | zero => exact smul_zero 1
    | mk_pt i x => rw [smul_mk, one_smul]
  mul_smul m n z := by
    induction z using induction with
    | zero => simp only [smul_zero]
    | mk_pt i x => simp only [smul_mk, mul_smul]
  smul_zero := smul_zero
  zero_smul z := by
    induction z using induction with
    | zero => exact smul_zero 0
    | mk_pt i x => rw [smul_mk, zero_smul, mk_zero]

end Action

/-- Universal property of `PointedWedge X` for zero-preserving families of maps. -/
def lift {Y : Type*} [Zero Y] (f : ∀ i, ZeroHom (X i) Y) : ZeroHom (PointedWedge X) Y where
  toFun z := @Quotient.liftOn _ _ (pointedWedgeSetoid X) z
    (fun u ↦ match u with
      | none => (0 : Y)
      | some ⟨i, x⟩ => f i x)
    (fun u v huv ↦ by
      rcases huv with rfl | ⟨hu, hv⟩
      · rfl
      · cases u with
        | none =>
          cases v with
          | none => rfl
          | some q =>
            rcases q with ⟨j, y⟩
            dsimp at hv ⊢
            rw [hv, map_zero]
        | some p =>
          rcases p with ⟨i, x⟩
          dsimp at hu
          cases v with
          | none => dsimp; rw [hu, map_zero]
          | some q =>
            rcases q with ⟨j, y⟩
            dsimp at hv ⊢
            rw [hu, hv, map_zero, map_zero])
  map_zero' := rfl

/-- Evaluating `PointedWedge.lift` on `PointedWedge.mk i x`. -/
@[simp, grind =]
theorem lift_mk {Y : Type*} [Zero Y] (f : ∀ i, ZeroHom (X i) Y) (i : ι) (x : X i) :
    lift f (mk i x) = f i x := rfl

/-- Extensionality for `ZeroHom (PointedWedge X) Y`. -/
@[ext]
theorem zeroHom_ext {Y : Type*} [Zero Y] {g₁ g₂ : ZeroHom (PointedWedge X) Y}
    (h : ∀ i (x : X i), g₁ (mk i x) = g₂ (mk i x)) : g₁ = g₂ := by
  ext z
  induction z using induction with
  | zero => rw [map_zero, map_zero]
  | mk_pt i x => exact h i x

section ActionLift

variable {M Y : Type*} [MonoidWithZero M] [∀ i, MulActionWithZero M (X i)]
  [Zero Y] [MulActionWithZero M Y]

/-- Equivariant universal lift out of `PointedWedge X` for pointed `M`-sets. -/
def liftAction (f : ∀ i, X i →[M] Y) : PointedWedge X →[M] Y where
  toFun := lift fun i ↦
    { toFun := f i
      map_zero' := by
        calc f i (0 : X i)
            = f i ((0 : M) • 0) := by rw [zero_smul]
          _ = id (0 : M) • f i 0 := map_smul (f i) 0 0
          _ = (0 : Y) := zero_smul M (f i 0) }
  map_smul' m z := by
    induction z using induction with
    | zero =>
      change lift _ (m • (0 : PointedWedge X)) = id m • lift _ (0 : PointedWedge X)
      rw [smul_zero, map_zero, id_eq, smul_zero]
    | mk_pt i x =>
      change f i (m • x) = id m • f i x
      exact map_smul (f i) m x

/-- Evaluating `PointedWedge.liftAction` on `PointedWedge.mk i x`. -/
@[simp, grind =]
theorem liftAction_mk (f : ∀ i, X i →[M] Y) (i : ι) (x : X i) :
    liftAction f (mk i x) = f i x := rfl

/-- `PointedWedge.liftAction` sends `0` to `0`. -/
@[simp, grind =]
theorem liftAction_zero (f : ∀ i, X i →[M] Y) :
    liftAction f 0 = 0 := rfl

/-- Universal equivalence between families of equivariant maps `X i →[M] Y` and equivariant
maps `PointedWedge X →[M] Y` for pointed `M`-sets. -/
def liftActionEquiv :
    (∀ i, X i →[M] Y) ≃ (PointedWedge X →[M] Y) where
  toFun := liftAction
  invFun g i :=
    { toFun := fun x ↦ g (mk i x)
      map_smul' := fun m x ↦ by
        rw [← smul_mk]
        exact map_smul g m (mk i x) }
  left_inv f := funext fun i ↦ MulActionHom.ext fun x ↦ rfl
  right_inv g := MulActionHom.ext fun z ↦ by
    induction z using induction with
    | zero =>
      have h0 : g 0 = 0 := by
        calc g (0 : PointedWedge X)
            = g ((0 : M) • 0) := by rw [zero_smul]
          _ = id (0 : M) • g 0 := map_smul g 0 0
          _ = (0 : Y) := zero_smul M (g 0)
      rw [liftAction_zero, h0]
    | mk_pt i x => exact liftAction_mk _ i x

/-- Evaluating `liftActionEquiv` at `f`. -/
@[simp, grind =]
theorem liftActionEquiv_apply (f : ∀ i, X i →[M] Y) :
    liftActionEquiv f = liftAction f := rfl

/-- Evaluating `liftActionEquiv.symm` at `g` and `i`. -/
@[simp, grind =]
theorem liftActionEquiv_symm_apply (g : PointedWedge X →[M] Y) (i : ι) (x : X i) :
    liftActionEquiv.symm g i x = g (mk i x) := rfl

end ActionLift

end PointedWedge

end PointedWedge

/-! ### 3. Tensor Product of $M$-Sets (`MonoidTensor`, `MonoidBilHom`) -/

section MonoidTensor

/-- An $M$-bilinear map `X₁ × X₂ → W` between `M`-sets: `M`-equivariant in each variable
separately. -/
structure MonoidBilHom (M X₁ X₂ W : Type*) [SMul M X₁] [SMul M X₂] [SMul M W] where
  /-- Underlying binary function. -/
  toFun : X₁ → X₂ → W
  /-- Equivariance in the first argument. -/
  map_smul_left' : ∀ (m : M) (x₁ : X₁) (x₂ : X₂), toFun (m • x₁) x₂ = m • toFun x₁ x₂
  /-- Equivariance in the second argument. -/
  map_smul_right' : ∀ (m : M) (x₁ : X₁) (x₂ : X₂), toFun x₁ (m • x₂) = m • toFun x₁ x₂

namespace MonoidBilHom

variable {M X₁ X₂ W : Type*} [SMul M X₁] [SMul M X₂] [SMul M W]

/-- Function-like coercion for `MonoidBilHom`. -/
instance instFunLike : FunLike (MonoidBilHom M X₁ X₂ W) X₁ (X₂ → W) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; simp only [mk.injEq]; exact h

/-- Extensionality for `MonoidBilHom`. -/
@[ext]
theorem ext {f g : MonoidBilHom M X₁ X₂ W} (h : ∀ x₁ x₂, f x₁ x₂ = g x₁ x₂) : f = g := by
  cases f
  cases g
  simp only [mk.injEq]
  funext x₁ x₂
  exact h x₁ x₂

/-- Equivariance in the first argument. -/
@[simp, grind =]
theorem map_smul_left (f : MonoidBilHom M X₁ X₂ W) (m : M) (x₁ : X₁) (x₂ : X₂) :
    f (m • x₁) x₂ = m • f x₁ x₂ := f.map_smul_left' m x₁ x₂

/-- Equivariance in the second argument. -/
@[simp, grind =]
theorem map_smul_right (f : MonoidBilHom M X₁ X₂ W) (m : M) (x₁ : X₁) (x₂ : X₂) :
    f x₁ (m • x₂) = m • f x₁ x₂ := f.map_smul_right' m x₁ x₂

end MonoidBilHom

/-- Generating relation `(m • x₁, x₂) ~ (x₁, m • x₂)` for the $M$-set tensor product. -/
inductive MonoidTensorRel (M X₁ X₂ : Type*) [SMul M X₁] [SMul M X₂] :
    X₁ × X₂ → X₁ × X₂ → Prop
  | smul (m : M) (x₁ : X₁) (x₂ : X₂) : MonoidTensorRel M X₁ X₂ (m • x₁, x₂) (x₁, m • x₂)

/-- Equivalence relation generating `MonoidTensor M X₁ X₂`. -/
def monoidTensorSetoid (M X₁ X₂ : Type*) [SMul M X₁] [SMul M X₂] : Setoid (X₁ × X₂) :=
  Relation.EqvGen.setoid (MonoidTensorRel M X₁ X₂)

/-- The tensor product $X_1 \otimes_M X_2$ of two $M$-sets over a commutative monoid `M`. -/
def MonoidTensor (M X₁ X₂ : Type*) [SMul M X₁] [SMul M X₂] : Type _ :=
  Quotient (monoidTensorSetoid M X₁ X₂)

namespace MonoidTensor

section Basic

variable {M X₁ X₂ W : Type*} [CommMonoid M] [MulAction M X₁] [MulAction M X₂]

/-- Pure tensor `x₁ ⊗ₘ x₂` in `MonoidTensor M X₁ X₂`. -/
def tmul (x₁ : X₁) (x₂ : X₂) : MonoidTensor M X₁ X₂ :=
  Quotient.mk (monoidTensorSetoid M X₁ X₂) (x₁, x₂)

/-- Definitional unfolding of `MonoidTensor.tmul`. -/
theorem tmul_def (x₁ : X₁) (x₂ : X₂) :
    (tmul x₁ x₂ : MonoidTensor M X₁ X₂) = Quotient.mk (monoidTensorSetoid M X₁ X₂) (x₁, x₂) :=
  rfl

/-- Balancing law `(m • x₁) ⊗ₘ x₂ = x₁ ⊗ₘ (m • x₂)` in `MonoidTensor M X₁ X₂`. -/
theorem smul_tmul (m : M) (x₁ : X₁) (x₂ : X₂) :
    (tmul (m • x₁) x₂ : MonoidTensor M X₁ X₂) = tmul x₁ (m • x₂) :=
  @Quotient.sound (X₁ × X₂) (monoidTensorSetoid M X₁ X₂) (m • x₁, x₂) (x₁, m • x₂)
    (Relation.EqvGen.rel _ _ (MonoidTensorRel.smul m x₁ x₂))

/-- Induction principle on `MonoidTensor M X₁ X₂`. -/
theorem inductionOn {motive : MonoidTensor M X₁ X₂ → Prop}
    (tmul_case : ∀ x₁ x₂, motive (tmul x₁ x₂)) (z : MonoidTensor M X₁ X₂) : motive z :=
  @Quotient.inductionOn _ (monoidTensorSetoid M X₁ X₂) motive z fun p ↦ tmul_case p.1 p.2

/-- Scalar multiplication by `M` on `MonoidTensor M X₁ X₂`, acting via `(m • x₁) ⊗ₘ x₂`. -/
instance instMulAction : MulAction M (MonoidTensor M X₁ X₂) where
  smul m z := @Quotient.liftOn _ _ (monoidTensorSetoid M X₁ X₂) z
    (fun p ↦ tmul (m • p.1) p.2) fun a b hab ↦ by
      induction hab with
      | rel _ _ hr =>
        cases hr with
        | smul n x₁ x₂ =>
          dsimp
          rw [← mul_smul, mul_comm m n, mul_smul, smul_tmul, smul_tmul]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  one_smul z := by
    induction z using inductionOn with
    | tmul_case x₁ x₂ => change tmul ((1 : M) • x₁) x₂ = tmul x₁ x₂; rw [one_smul]
  mul_smul m n z := by
    induction z using inductionOn with
    | tmul_case x₁ x₂ =>
      change tmul ((m * n) • x₁) x₂ = tmul (m • (n • x₁)) x₂
      rw [mul_smul]

/-- Left scalar action on a pure tensor in `MonoidTensor M X₁ X₂`. -/
@[simp, grind =]
theorem smul_tmul' (m : M) (x₁ : X₁) (x₂ : X₂) :
    m • (tmul x₁ x₂ : MonoidTensor M X₁ X₂) = tmul (m • x₁) x₂ := rfl

/-- Right scalar action on a pure tensor in `MonoidTensor M X₁ X₂`. -/
theorem tmul_smul (m : M) (x₁ : X₁) (x₂ : X₂) :
    (tmul x₁ (m • x₂) : MonoidTensor M X₁ X₂) = m • tmul x₁ x₂ :=
  (smul_tmul m x₁ x₂).symm

/-- Universal lift of an `M`-bilinear map `f` to `MonoidTensor M X₁ X₂ →[M] W`. -/
def lift [MulAction M W] (f : MonoidBilHom M X₁ X₂ W) : MonoidTensor M X₁ X₂ →[M] W where
  toFun z := @Quotient.liftOn _ _ (monoidTensorSetoid M X₁ X₂) z (fun p ↦ f p.1 p.2)
    fun a b hab ↦ by
      induction hab with
      | rel _ _ hr =>
        cases hr with
        | smul m x₁ x₂ => simp only [f.map_smul_left, f.map_smul_right]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  map_smul' m z := by
    induction z using inductionOn with
    | tmul_case x₁ x₂ =>
      change f (m • x₁) x₂ = id m • f x₁ x₂
      rw [f.map_smul_left, id_eq]

/-- Evaluating `MonoidTensor.lift f` on `tmul x₁ x₂`. -/
@[simp, grind =]
theorem lift_tmul [MulAction M W] (f : MonoidBilHom M X₁ X₂ W) (x₁ : X₁) (x₂ : X₂) :
    lift f (tmul x₁ x₂) = f x₁ x₂ := rfl

/-- Canonical bijection between $M$-bilinear maps `X₁ × X₂ → W` and $M$-equivariant maps
`MonoidTensor M X₁ X₂ →[M] W`. -/
def liftEquiv [MulAction M W] :
    MonoidBilHom M X₁ X₂ W ≃ (MonoidTensor M X₁ X₂ →[M] W) where
  toFun := lift
  invFun g :=
    { toFun := fun x₁ x₂ ↦ g (tmul x₁ x₂)
      map_smul_left' := fun m x₁ x₂ ↦ by rw [← smul_tmul', map_smul]
      map_smul_right' := fun m x₁ x₂ ↦ by rw [tmul_smul, map_smul] }
  left_inv f := MonoidBilHom.ext fun _ _ ↦ rfl
  right_inv g := MulActionHom.ext fun z ↦ by
    induction z using inductionOn with
    | tmul_case x₁ x₂ => exact lift_tmul _ x₁ x₂

/-- Evaluating `MonoidTensor.liftEquiv` at `f`. -/
@[simp, grind =]
theorem liftEquiv_apply [MulAction M W] (f : MonoidBilHom M X₁ X₂ W) :
    liftEquiv f = lift f := rfl

/-- Evaluating `MonoidTensor.liftEquiv.symm` at `g`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply [MulAction M W] (g : MonoidTensor M X₁ X₂ →[M] W)
    (x₁ : X₁) (x₂ : X₂) :
    liftEquiv.symm g x₁ x₂ = g (tmul x₁ x₂) := rfl

end Basic

section Pointed

variable {M X₁ X₂ : Type*} [CommMonoidWithZero M] [Zero X₁] [Zero X₂]
  [MulActionWithZero M X₁] [MulActionWithZero M X₂]

/-- Distinguished zero element `0 ⊗ₘ 0` of `MonoidTensor M X₁ X₂` for pointed `M`-sets. -/
instance instZero : Zero (MonoidTensor M X₁ X₂) := ⟨tmul 0 0⟩

/-- `0` on the left factor collapses a pure tensor to `0`. -/
@[simp, grind =]
theorem zero_tmul (x₂ : X₂) : (tmul (0 : X₁) x₂ : MonoidTensor M X₁ X₂) = 0 := by
  calc (tmul (0 : X₁) x₂ : MonoidTensor M X₁ X₂)
      = tmul ((0 : M) • 0) x₂ := by rw [zero_smul]
    _ = tmul (0 : X₁) ((0 : M) • x₂) := smul_tmul (0 : M) 0 x₂
    _ = tmul (0 : X₁) (0 : X₂) := by rw [zero_smul]
    _ = 0 := rfl

/-- `0` on the right factor collapses a pure tensor to `0`. -/
@[simp, grind =]
theorem tmul_zero (x₁ : X₁) : (tmul x₁ (0 : X₂) : MonoidTensor M X₁ X₂) = 0 := by
  calc (tmul x₁ (0 : X₂) : MonoidTensor M X₁ X₂)
      = tmul x₁ ((0 : M) • 0) := by rw [zero_smul]
    _ = tmul ((0 : M) • x₁) (0 : X₂) := (smul_tmul (0 : M) x₁ 0).symm
    _ = tmul (0 : X₁) (0 : X₂) := by rw [zero_smul]
    _ = 0 := rfl

/-- `MulActionWithZero` instance on `MonoidTensor M X₁ X₂` for pointed `M`-sets. -/
instance instMulActionWithZero : MulActionWithZero M (MonoidTensor M X₁ X₂) where
  __ := instMulAction
  smul_zero m := by
    change m • tmul (0 : X₁) (0 : X₂) = tmul (0 : X₁) (0 : X₂)
    rw [smul_tmul', smul_zero]
  zero_smul z := by
    induction z using inductionOn with
    | tmul_case x₁ x₂ => rw [smul_tmul', zero_smul, zero_tmul]

end Pointed

end MonoidTensor

end MonoidTensor

end Blueprint
