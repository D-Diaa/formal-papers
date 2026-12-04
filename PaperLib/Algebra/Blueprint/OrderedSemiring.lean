/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Congruence.Basic

import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.RingTheory.Congruence.Hom

/-!
# Additive and Multiplicative Preorders on Semirings

This module develops two-sided additive and multiplicative preorders on semirings
(`SemiringPreorder`), used to define ordered semiring quotients of ordered blueprints and algebras
over them:

1. **Semiring preorders and complete lattice (`SemiringPreorder`, `semiringPreorderGen`)**:
   reflexive, transitive relations compatible with addition and left/right multiplication on a
   (not necessarily commutative) semiring `S`, their complete lattice, inductive closure
   `semiringPreorderGen`, pullback `SemiringPreorder.comap`, and two-sided step-chain
   characterization `semiringPreorderGen_iff_reflTransGen`.
2. **Ordered quotient semirings (`SemiringPreorder.Quotient`)**:
   the ring congruence `equivCon` (`r a b ∧ r b a`), the ordered semiring quotient `r.Quotient`
   (equipped with `Semiring`, `CommSemiring`, `Ring`, `CommRing`, `PartialOrder`,
   `IsOrderedAddMonoid`, `MulLeftMono`, `MulRightMono`, and `Algebra` instances), canonical
   quotient map `quotMk : S →+* r.Quotient`, and universal bijection `liftEquiv` into
   `OrderRingHom` (`→+*o`).

## Main declarations

- `Blueprint.SemiringPreorder`, `Blueprint.semiringPreorderGen`,
  `Blueprint.semiringPreorderGen_iff_reflTransGen`
- `Blueprint.SemiringPreorder.equivCon`, `Blueprint.SemiringPreorder.Quotient`,
  `Blueprint.SemiringPreorder.quotMk`, `Blueprint.SemiringPreorder.lift`,
  `Blueprint.SemiringPreorder.liftEquiv`
-/

@[expose] public section

open Function

namespace Blueprint

/-! ### 1. Semiring Preorders and Closure -/

/-- A two-sided additive and multiplicative preorder on a semiring (or magma with `+` and `*`).
Supports non-commutative semirings such as tensor and exterior algebras. -/
structure SemiringPreorder (S : Type*) [Add S] [Mul S] where
  /-- The underlying binary relation. -/
  le : S → S → Prop
  /-- Reflexivity of the preorder. -/
  refl' : ∀ a : S, le a a
  /-- Transitivity of the preorder. -/
  trans' : ∀ {a b c : S}, le a b → le b c → le a c
  /-- Compatibility with left addition. -/
  add_left' : ∀ (c : S) {a b : S}, le a b → le (c + a) (c + b)
  /-- Compatibility with right addition. -/
  add_right' : ∀ {a b : S} (c : S), le a b → le (a + c) (b + c)
  /-- Compatibility with left multiplication. -/
  mul_left' : ∀ (c : S) {a b : S}, le a b → le (c * a) (c * b)
  /-- Compatibility with right multiplication. -/
  mul_right' : ∀ {a b : S} (c : S), le a b → le (a * c) (b * c)

namespace SemiringPreorder

section Basic

variable {S : Type*} [Add S] [Mul S]

/-- Function-like coercion from `SemiringPreorder S` to `S → S → Prop`. -/
@[macro_inline]
instance instFunLike : FunLike (SemiringPreorder S) S (S → Prop) where
  coe r := r.le
  coe_injective r s h := by
    cases r
    cases s
    simp only [mk.injEq]
    exact h

/-- The relation field `r.le` agrees with coercion `⇑r`. -/
theorem rel_eq_coe (r : SemiringPreorder S) : r.le = r := rfl

/-- Extensionality for semiring preorders by pointwise equivalence. -/
@[ext]
theorem ext {r s : SemiringPreorder S} (h : ∀ a b : S, r a b ↔ s a b) : r = s :=
  DFunLike.coe_injective <| by ext a b; exact h a b

/-- Reflexivity of a `SemiringPreorder`. -/
@[refl, simp]
theorem refl (r : SemiringPreorder S) (a : S) : r a a := r.refl' a

/-- Transitivity of a `SemiringPreorder`. -/
@[trans]
theorem trans {r : SemiringPreorder S} {a b c : S} (h₁ : r a b) (h₂ : r b c) : r a c :=
  r.trans' h₁ h₂

/-- Left addition preserves a `SemiringPreorder`. -/
theorem add_left (r : SemiringPreorder S) (c : S) {a b : S} (h : r a b) : r (c + a) (c + b) :=
  r.add_left' c h

/-- Right addition preserves a `SemiringPreorder`. -/
theorem add_right (r : SemiringPreorder S) {a b : S} (c : S) (h : r a b) : r (a + c) (b + c) :=
  r.add_right' c h

/-- Simultaneous addition monotonicity in a `SemiringPreorder`. -/
theorem add (r : SemiringPreorder S) {w x y z : S} (h₁ : r w x) (h₂ : r y z) :
    r (w + y) (x + z) :=
  r.trans (r.add_right y h₁) (r.add_left x h₂)

/-- Left multiplication preserves a `SemiringPreorder`. -/
theorem mul_left (r : SemiringPreorder S) (c : S) {a b : S} (h : r a b) : r (c * a) (c * b) :=
  r.mul_left' c h

/-- Right multiplication preserves a `SemiringPreorder`. -/
theorem mul_right (r : SemiringPreorder S) {a b : S} (c : S) (h : r a b) : r (a * c) (b * c) :=
  r.mul_right' c h

/-- Simultaneous multiplication monotonicity in a `SemiringPreorder`. -/
theorem mul (r : SemiringPreorder S) {w x y z : S} (h₁ : r w x) (h₂ : r y z) :
    r (w * y) (x * z) :=
  r.trans (r.mul_right y h₁) (r.mul_left x h₂)

/-- Inclusion order on `SemiringPreorder S`. -/
instance instLE : LE (SemiringPreorder S) where
  le r s := ∀ ⦃a b : S⦄, r a b → s a b

/-- Unfolding `r ≤ s` on `SemiringPreorder S`. -/
theorem le_def {r s : SemiringPreorder S} : r ≤ s ↔ ∀ ⦃a b : S⦄, r a b → s a b := Iff.rfl

/-- Partial order on `SemiringPreorder S`. -/
instance instPartialOrder : PartialOrder (SemiringPreorder S) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- The bottom semiring preorder is equality. -/
instance instBot : Bot (SemiringPreorder S) where
  bot :=
    { le := (· = ·)
      refl' := fun _ ↦ rfl
      trans' := Eq.trans
      add_left' := fun c _ _ h ↦ congrArg (c + ·) h
      add_right' := fun c h ↦ congrArg (· + c) h
      mul_left' := fun c _ _ h ↦ congrArg (c * ·) h
      mul_right' := fun c h ↦ congrArg (· * c) h }

/-- The top semiring preorder relates all pairs. -/
instance instTop : Top (SemiringPreorder S) where
  top :=
    { le := fun _ _ ↦ True
      refl' := fun _ ↦ trivial
      trans' := fun _ _ ↦ trivial
      add_left' := fun _ _ _ _ ↦ trivial
      add_right' := fun _ _ ↦ trivial
      mul_left' := fun _ _ _ _ ↦ trivial
      mul_right' := fun _ _ ↦ trivial }

/-- Infimum of two semiring preorders. -/
instance instMin : Min (SemiringPreorder S) where
  min r s :=
    { le := fun a b ↦ r a b ∧ s a b
      refl' := fun a ↦ ⟨r.refl a, s.refl a⟩
      trans' := fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, s.trans h₁.2 h₂.2⟩
      add_left' := fun c _ _ h ↦ ⟨r.add_left c h.1, s.add_left c h.2⟩
      add_right' := fun c h ↦ ⟨r.add_right c h.1, s.add_right c h.2⟩
      mul_left' := fun c _ _ h ↦ ⟨r.mul_left c h.1, s.mul_left c h.2⟩
      mul_right' := fun c h ↦ ⟨r.mul_right c h.1, s.mul_right c h.2⟩ }

/-- Arbitrary infimum of semiring preorders. -/
instance instInfSet : InfSet (SemiringPreorder S) where
  sInf T :=
    { le := fun a b ↦ ∀ r ∈ T, r a b
      refl' := fun a r _ ↦ r.refl a
      trans' := fun h₁ h₂ r hr ↦ r.trans (h₁ r hr) (h₂ r hr)
      add_left' := fun c _ _ h r hr ↦ r.add_left c (h r hr)
      add_right' := fun c h r hr ↦ r.add_right c (h r hr)
      mul_left' := fun c _ _ h r hr ↦ r.mul_left c (h r hr)
      mul_right' := fun c h r hr ↦ r.mul_right c (h r hr) }

/-- Complete lattice structure on `SemiringPreorder S`. -/
instance instCompleteLattice : CompleteLattice (SemiringPreorder S) where
  __ := completeLatticeOfInf (SemiringPreorder S) fun _ ↦
    ⟨fun _ hr _ _ h ↦ h _ hr, fun _ hr _ _ h _ hr' ↦ hr hr' h⟩
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := Top.top
  le_top _ _ _ _ := trivial
  bot := Bot.bot
  bot_le r _ _ h := h ▸ r.refl _

/-- Default inhabitant of `SemiringPreorder S`. -/
instance instInhabited : Inhabited (SemiringPreorder S) := ⟨⊥⟩

/-- Characterization of `⊥ : SemiringPreorder S`. -/
@[simp, grind =]
theorem bot_apply (a b : S) : (⊥ : SemiringPreorder S) a b ↔ a = b := Iff.rfl

/-- Characterization of `⊤ : SemiringPreorder S`. -/
@[simp, grind =]
theorem top_apply (a b : S) : (⊤ : SemiringPreorder S) a b ↔ True := Iff.rfl

/-- Characterization of `(r ⊓ s) a b`. -/
@[simp, grind =]
theorem inf_apply (r s : SemiringPreorder S) (a b : S) : (r ⊓ s) a b ↔ r a b ∧ s a b := Iff.rfl

/-- Characterization of `(sInf T) a b`. -/
@[simp, grind =]
theorem sInf_apply (T : Set (SemiringPreorder S)) (a b : S) :
    sInf T a b ↔ ∀ r ∈ T, r a b := Iff.rfl

/-- Inductive closure of a binary relation into a semiring preorder. -/
inductive Inductive (H : S → S → Prop) : S → S → Prop
  /-- Generating pair in `H`. -/
  | of {a b : S} : H a b → Inductive H a b
  /-- Reflexivity. -/
  | refl (a : S) : Inductive H a a
  /-- Transitivity. -/
  | trans {a b c : S} : Inductive H a b → Inductive H b c → Inductive H a c
  /-- Compatibility with left addition. -/
  | add_left (c : S) {a b : S} : Inductive H a b → Inductive H (c + a) (c + b)
  /-- Compatibility with right addition. -/
  | add_right {a b : S} (c : S) : Inductive H a b → Inductive H (a + c) (b + c)
  /-- Compatibility with left multiplication. -/
  | mul_left (c : S) {a b : S} : Inductive H a b → Inductive H (c * a) (c * b)
  /-- Compatibility with right multiplication. -/
  | mul_right {a b : S} (c : S) : Inductive H a b → Inductive H (a * c) (b * c)

end Basic

end SemiringPreorder

section Gen

variable {S : Type*} [Add S] [Mul S]

/-- The smallest semiring preorder on `S` containing a binary relation `H`. -/
def semiringPreorderGen (H : S → S → Prop) : SemiringPreorder S where
  le := SemiringPreorder.Inductive H
  refl' := SemiringPreorder.Inductive.refl
  trans' := SemiringPreorder.Inductive.trans
  add_left' := SemiringPreorder.Inductive.add_left
  add_right' := SemiringPreorder.Inductive.add_right
  mul_left' := SemiringPreorder.Inductive.mul_left
  mul_right' := SemiringPreorder.Inductive.mul_right

/-- Definitional unfolding of `semiringPreorderGen`. -/
theorem semiringPreorderGen_def (H : S → S → Prop) :
    semiringPreorderGen H =
      { le := SemiringPreorder.Inductive H
        refl' := SemiringPreorder.Inductive.refl
        trans' := SemiringPreorder.Inductive.trans
        add_left' := SemiringPreorder.Inductive.add_left
        add_right' := SemiringPreorder.Inductive.add_right
        mul_left' := SemiringPreorder.Inductive.mul_left
        mul_right' := SemiringPreorder.Inductive.mul_right } := rfl

/-- Any generating pair `H a b` holds in `semiringPreorderGen H`. -/
theorem rel_semiringPreorderGen {H : S → S → Prop} {a b : S} (h : H a b) :
    semiringPreorderGen H a b :=
  SemiringPreorder.Inductive.of h

/-- Induction principle for `semiringPreorderGen H`. -/
theorem semiringPreorderGen_induction {H : S → S → Prop}
    {motive : ∀ a b : S, semiringPreorderGen H a b → Prop}
    (of : ∀ ⦃a b : S⦄ (h : H a b), motive a b (rel_semiringPreorderGen h))
    (refl : ∀ a : S, motive a a ((semiringPreorderGen H).refl a))
    (trans : ∀ ⦃a b c : S⦄ (h₁ : semiringPreorderGen H a b) (h₂ : semiringPreorderGen H b c),
      motive a b h₁ → motive b c h₂ → motive a c (h₁.trans h₂))
    (add_left : ∀ (c : S) ⦃a b : S⦄ (h : semiringPreorderGen H a b),
      motive a b h → motive (c + a) (c + b) ((semiringPreorderGen H).add_left c h))
    (add_right : ∀ ⦃a b : S⦄ (c : S) (h : semiringPreorderGen H a b),
      motive a b h → motive (a + c) (b + c) ((semiringPreorderGen H).add_right c h))
    (mul_left : ∀ (c : S) ⦃a b : S⦄ (h : semiringPreorderGen H a b),
      motive a b h → motive (c * a) (c * b) ((semiringPreorderGen H).mul_left c h))
    (mul_right : ∀ ⦃a b : S⦄ (c : S) (h : semiringPreorderGen H a b),
      motive a b h → motive (a * c) (b * c) ((semiringPreorderGen H).mul_right c h))
    {a b : S} (h : semiringPreorderGen H a b) : motive a b h := by
  induction h with
  | of h₀ => exact of h₀
  | refl a => exact refl a
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂
  | add_left c h₀ ih => exact add_left c h₀ ih
  | add_right c h₀ ih => exact add_right c h₀ ih
  | mul_left c h₀ ih => exact mul_left c h₀ ih
  | mul_right c h₀ ih => exact mul_right c h₀ ih

/-- Universal property of `semiringPreorderGen`: `semiringPreorderGen H ≤ r` iff `H ⊆ r`. -/
@[simp, grind =]
theorem semiringPreorderGen_le {H : S → S → Prop} {r : SemiringPreorder S} :
    semiringPreorderGen H ≤ r ↔ ∀ a b : S, H a b → r a b := by
  refine ⟨fun h a b hab ↦ h (rel_semiringPreorderGen hab), fun h a b hab ↦ ?_⟩
  induction hab using semiringPreorderGen_induction with
  | of h₀ => exact h _ _ h₀
  | refl x => exact r.refl x
  | trans _ _ ih₁ ih₂ => exact r.trans ih₁ ih₂
  | add_left c _ ih => exact r.add_left c ih
  | add_right c _ ih => exact r.add_right c ih
  | mul_left c _ ih => exact r.mul_left c ih
  | mul_right c _ ih => exact r.mul_right c ih

/-- Monotonicity of `semiringPreorderGen` in the generating relation. -/
theorem semiringPreorderGen_mono {H₁ H₂ : S → S → Prop} (h : ∀ a b : S, H₁ a b → H₂ a b) :
    semiringPreorderGen H₁ ≤ semiringPreorderGen H₂ :=
  semiringPreorderGen_le.mpr fun _ _ hab ↦ rel_semiringPreorderGen (h _ _ hab)

/-- Galois insertion between binary relations and semiring preorders. -/
def semiringPreorderGenGI :
    GaloisInsertion (semiringPreorderGen (S := S)) DFunLike.coe where
  choice H _ := semiringPreorderGen H
  gc _ _ := semiringPreorderGen_le
  le_l_u _ _ _ h := rel_semiringPreorderGen h
  choice_eq _ _ := rfl

end Gen

section StepChain

variable {S : Type*} [Semiring S]

/-- A single context-shifted and two-sided-scaled rewrite step `z + l * a * r ↦ z + l * b * r`
from a generating pair `H a b`. -/
def SemiringPreorder.AddStep (H : S → S → Prop) (u v : S) : Prop :=
  ∃ z l r a b : S, H a b ∧ u = z + l * a * r ∧ v = z + l * b * r

private lemma addStep_reflTransGen_add_left {H : S → S → Prop} (c : S) {x y : S}
    (h : Relation.ReflTransGen (SemiringPreorder.AddStep H) x y) :
    Relation.ReflTransGen (SemiringPreorder.AddStep H) (c + x) (c + y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨z, l, r, a, b, hab, rfl, rfl⟩
    exact Relation.ReflTransGen.tail ih
      ⟨c + z, l, r, a, b, hab, by rw [add_assoc], by rw [add_assoc]⟩

private lemma addStep_reflTransGen_add_right {H : S → S → Prop} (c : S) {x y : S}
    (h : Relation.ReflTransGen (SemiringPreorder.AddStep H) x y) :
    Relation.ReflTransGen (SemiringPreorder.AddStep H) (x + c) (y + c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨z, l, r, a, b, hab, rfl, rfl⟩
    refine Relation.ReflTransGen.tail ih ⟨z + c, l, r, a, b, hab, ?_, ?_⟩ <;>
      simp only [add_assoc, add_comm c (l * _ * r)]

private lemma addStep_reflTransGen_mul_left {H : S → S → Prop} (c : S) {x y : S}
    (h : Relation.ReflTransGen (SemiringPreorder.AddStep H) x y) :
    Relation.ReflTransGen (SemiringPreorder.AddStep H) (c * x) (c * y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨z, l, r, a, b, hab, rfl, rfl⟩
    refine Relation.ReflTransGen.tail ih ⟨c * z, c * l, r, a, b, hab, ?_, ?_⟩ <;>
      simp only [mul_add, mul_assoc]

private lemma addStep_reflTransGen_mul_right {H : S → S → Prop} (c : S) {x y : S}
    (h : Relation.ReflTransGen (SemiringPreorder.AddStep H) x y) :
    Relation.ReflTransGen (SemiringPreorder.AddStep H) (x * c) (y * c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨z, l, r, a, b, hab, rfl, rfl⟩
    refine Relation.ReflTransGen.tail ih ⟨z * c, l, r * c, a, b, hab, ?_, ?_⟩ <;>
      simp only [add_mul, mul_assoc]

/-- Characterization of `semiringPreorderGen H` on an arbitrary (possibly non-commutative)
semiring as finite chains of elementary context-shifted two-sided steps. -/
theorem semiringPreorderGen_iff_reflTransGen (H : S → S → Prop) (x y : S) :
    semiringPreorderGen H x y ↔ Relation.ReflTransGen (SemiringPreorder.AddStep H) x y := by
  constructor
  · intro h
    induction h using semiringPreorderGen_induction with
    | of hab =>
      exact Relation.ReflTransGen.single
        ⟨0, 1, 1, _, _, hab, by simp, by simp⟩
    | refl a => exact Relation.ReflTransGen.refl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_left c _ ih => exact addStep_reflTransGen_add_left c ih
    | add_right c _ ih => exact addStep_reflTransGen_add_right c ih
    | mul_left c _ ih => exact addStep_reflTransGen_mul_left c ih
    | mul_right c _ ih => exact addStep_reflTransGen_mul_right c ih
  · intro h
    induction h with
    | refl => exact (semiringPreorderGen H).refl x
    | tail _ hstep ih =>
      rcases hstep with ⟨z, l, r, a, b, hab, rfl, rfl⟩
      exact ih.trans <| (semiringPreorderGen H).add_left z
        ((semiringPreorderGen H).mul_right r
          ((semiringPreorderGen H).mul_left l (rel_semiringPreorderGen hab)))

end StepChain

namespace SemiringPreorder

section Quotient

variable {S T : Type*}

/-- The ring congruence `a ~ b ↔ r a b ∧ r b a` induced by a semiring preorder `r`. -/
def equivCon [NonAssocSemiring S] (r : SemiringPreorder S) : RingCon S where
  r a b := r a b ∧ r b a
  iseqv :=
    { refl := fun a ↦ ⟨r.refl a, r.refl a⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, r.trans h₂.2 h₁.2⟩ }
  add' h₁ h₂ := ⟨r.add h₁.1 h₂.1, r.add h₁.2 h₂.2⟩
  mul' h₁ h₂ := ⟨r.mul h₁.1 h₂.1, r.mul h₁.2 h₂.2⟩

/-- Definitional unfolding of `SemiringPreorder.equivCon`. -/
theorem equivCon_def [NonAssocSemiring S] (r : SemiringPreorder S) :
    r.equivCon =
      { r := fun a b ↦ r a b ∧ r b a
        iseqv := ⟨fun a ↦ ⟨r.refl a, r.refl a⟩, fun h ↦ ⟨h.2, h.1⟩,
          fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, r.trans h₂.2 h₁.2⟩⟩
        add' := fun h₁ h₂ ↦ ⟨r.add h₁.1 h₂.1, r.add h₁.2 h₂.2⟩
        mul' := fun h₁ h₂ ↦ ⟨r.mul h₁.1 h₂.1, r.mul h₁.2 h₂.2⟩ } := rfl

/-- Pointwise evaluation of `SemiringPreorder.equivCon`. -/
@[simp, grind =]
theorem equivCon_apply [NonAssocSemiring S] (r : SemiringPreorder S) (a b : S) :
    r.equivCon a b ↔ r a b ∧ r b a := Iff.rfl

/-- Pullback of a `SemiringPreorder T` along a semiring homomorphism `f : S →+* T`. -/
def comap [NonAssocSemiring S] [NonAssocSemiring T] (r : SemiringPreorder T) (f : S →+* T) :
    SemiringPreorder S where
  le a b := r (f a) (f b)
  refl' a := r.refl (f a)
  trans' h₁ h₂ := r.trans h₁ h₂
  add_left' c _ _ h := by simpa only [map_add] using r.add_left (f c) h
  add_right' c h := by simpa only [map_add] using r.add_right (f c) h
  mul_left' c _ _ h := by simpa only [map_mul] using r.mul_left (f c) h
  mul_right' c h := by simpa only [map_mul] using r.mul_right (f c) h

/-- Pointwise characterization of `SemiringPreorder.comap`. -/
@[simp, grind =]
theorem comap_apply [NonAssocSemiring S] [NonAssocSemiring T]
    (r : SemiringPreorder T) (f : S →+* T) (a b : S) :
    r.comap f a b ↔ r (f a) (f b) := Iff.rfl

/-- The ordered quotient semiring of `S` by the congruence `r.equivCon`. -/
def Quotient [NonAssocSemiring S] (r : SemiringPreorder S) : Type _ :=
  r.equivCon.Quotient

/-- Non-assoc semiring structure on `r.Quotient`. -/
instance instNonAssocSemiringQuotient [NonAssocSemiring S] (r : SemiringPreorder S) :
    NonAssocSemiring r.Quotient :=
  inferInstanceAs (NonAssocSemiring r.equivCon.Quotient)

/-- Semiring structure on `r.Quotient`. -/
instance instSemiringQuotient [Semiring S] (r : SemiringPreorder S) : Semiring r.Quotient :=
  inferInstanceAs (Semiring r.equivCon.Quotient)

/-- Commutative semiring structure on `r.Quotient`. -/
instance instCommSemiringQuotient [CommSemiring S] (r : SemiringPreorder S) :
    CommSemiring r.Quotient :=
  inferInstanceAs (CommSemiring r.equivCon.Quotient)

/-- Ring structure on `r.Quotient`. -/
instance instRingQuotient [Ring S] (r : SemiringPreorder S) : Ring r.Quotient :=
  inferInstanceAs (Ring r.equivCon.Quotient)

/-- Commutative ring structure on `r.Quotient`. -/
instance instCommRingQuotient [CommRing S] (r : SemiringPreorder S) : CommRing r.Quotient :=
  inferInstanceAs (CommRing r.equivCon.Quotient)

/-- Canonical quotient semiring homomorphism `S →+* r.Quotient`. -/
def quotMk [NonAssocSemiring S] (r : SemiringPreorder S) : S →+* r.Quotient where
  toFun a := Quotient.mk r.equivCon.toSetoid a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Default inhabitant of `r.Quotient`. -/
instance instInhabitedQuotient [NonAssocSemiring S] (r : SemiringPreorder S) :
    Inhabited r.Quotient :=
  ⟨r.quotMk 0⟩

/-- Definitional unfolding of `SemiringPreorder.quotMk`. -/
theorem quotMk_def [NonAssocSemiring S] (r : SemiringPreorder S) (a : S) :
    r.quotMk a = Quotient.mk r.equivCon.toSetoid a := rfl

/-- Induction principle for `SemiringPreorder.Quotient`. -/
theorem quotient_ind [NonAssocSemiring S] {r : SemiringPreorder S} {motive : r.Quotient → Prop}
    (h : ∀ a : S, motive (r.quotMk a)) (x : r.Quotient) : motive x :=
  Quot.ind h x

/-- Binary induction principle for `SemiringPreorder.Quotient`. -/
theorem quotient_ind₂ [NonAssocSemiring S] {r : SemiringPreorder S}
    {motive : r.Quotient → r.Quotient → Prop}
    (h : ∀ a b : S, motive (r.quotMk a) (r.quotMk b)) (x y : r.Quotient) : motive x y :=
  quotient_ind (motive := fun x ↦ motive x y)
    (fun a ↦ quotient_ind (motive := fun y ↦ motive (r.quotMk a) y) (fun b ↦ h a b) y) x

/-- Ternary induction principle for `SemiringPreorder.Quotient`. -/
theorem quotient_ind₃ [NonAssocSemiring S] {r : SemiringPreorder S}
    {motive : r.Quotient → r.Quotient → r.Quotient → Prop}
    (h : ∀ a b c : S, motive (r.quotMk a) (r.quotMk b) (r.quotMk c))
    (x y z : r.Quotient) : motive x y z :=
  quotient_ind (motive := fun x ↦ motive x y z)
    (fun a ↦ quotient_ind (motive := fun y ↦ motive (r.quotMk a) y z)
      (fun b ↦ quotient_ind (motive := fun z ↦ motive (r.quotMk a) (r.quotMk b) z)
        (fun c ↦ h a b c) z) y) x

/-- Surjectivity of `r.quotMk`. -/
theorem quotMk_surjective [NonAssocSemiring S] (r : SemiringPreorder S) :
    Function.Surjective r.quotMk :=
  Quotient.mk_surjective

/-- Order relation on `r.Quotient` induced by `r`. -/
instance instLEQuotient [NonAssocSemiring S] (r : SemiringPreorder S) : LE r.Quotient where
  le x y := @Quotient.liftOn₂ _ _ _ r.equivCon.toSetoid r.equivCon.toSetoid x y
    (fun a b ↦ r a b) fun _ _ _ _ h₁ h₂ ↦
      propext ⟨fun h ↦ r.trans h₁.2 (r.trans h h₂.1), fun h ↦ r.trans h₁.1 (r.trans h h₂.2)⟩

/-- Partial order on `r.Quotient` induced by `r`. -/
instance instPartialOrderQuotient [NonAssocSemiring S] (r : SemiringPreorder S) :
    PartialOrder r.Quotient where
  toLE := r.instLEQuotient
  le_refl x := quotient_ind (motive := fun x ↦ x ≤ x) (fun a ↦ r.refl a) x
  le_trans x y z := quotient_ind₃ (motive := fun x y z ↦ x ≤ y → y ≤ z → x ≤ z)
    (fun _ _ _ h₁ h₂ ↦ r.trans h₁ h₂) x y z
  le_antisymm x y := quotient_ind₂ (motive := fun x y ↦ x ≤ y → y ≤ x → x = y)
    (fun a b h₁ h₂ ↦ @Quotient.sound S r.equivCon.toSetoid a b ⟨h₁, h₂⟩) x y

/-- Addition is monotone on `r.Quotient`. -/
instance instIsOrderedAddMonoidQuotient [NonAssocSemiring S] (r : SemiringPreorder S) :
    IsOrderedAddMonoid r.Quotient where
  add_le_add_left a b h c :=
    quotient_ind₃ (motive := fun a' b' c' ↦ a' ≤ b' → a' + c' ≤ b' + c')
      (fun _ _ c' h' ↦ r.add_right c' h') a b c h

/-- Left multiplication is monotone on `r.Quotient`. -/
instance instMulLeftMonoQuotient [NonAssocSemiring S] (r : SemiringPreorder S) :
    MulLeftMono r.Quotient where
  elim c a b :=
    quotient_ind₃ (motive := fun c' a' b' ↦ a' ≤ b' → c' * a' ≤ c' * b')
      (fun c' _ _ h ↦ r.mul_left c' h) c a b

/-- Right multiplication is monotone on `r.Quotient`. -/
instance instMulRightMonoQuotient [NonAssocSemiring S] (r : SemiringPreorder S) :
    MulRightMono r.Quotient where
  elim c a b :=
    quotient_ind₃ (motive := fun c' a' b' ↦ a' ≤ b' → a' * c' ≤ b' * c')
      (fun c' _ _ h ↦ r.mul_right c' h) c a b

/-- Characterization of `≤` on `r.Quotient`. -/
@[simp, grind =]
theorem quotMk_le_quotMk_iff [NonAssocSemiring S] (r : SemiringPreorder S) (a b : S) :
    r.quotMk a ≤ r.quotMk b ↔ r a b := Iff.rfl

/-- Characterization of equality on `r.Quotient`. -/
@[simp, grind =]
theorem quotMk_eq_quotMk_iff [NonAssocSemiring S] (r : SemiringPreorder S) (a b : S) :
    r.quotMk a = r.quotMk b ↔ r a b ∧ r b a :=
  ⟨fun h ↦ @Quotient.exact _ r.equivCon.toSetoid _ _ h,
   fun h ↦ @Quotient.sound S r.equivCon.toSetoid a b h⟩

/-- `quotMk` as an order-preserving semiring homomorphism `S →+*o r.Quotient` when `S` carries a
preorder bounded above by `r`. -/
def quotMkOrder [NonAssocSemiring S] [Preorder S] (r : SemiringPreorder S)
    (h : ∀ a b : S, a ≤ b → r a b) : S →+*o r.Quotient where
  toRingHom := r.quotMk
  monotone' _ _ hab := (r.quotMk_le_quotMk_iff _ _).mpr (h _ _ hab)

/-- Evaluating `quotMkOrder` agrees with `quotMk`. -/
@[simp, grind =]
theorem quotMkOrder_apply [NonAssocSemiring S] [Preorder S] (r : SemiringPreorder S)
    (h : ∀ a b : S, a ≤ b → r a b) (a : S) :
    r.quotMkOrder h a = r.quotMk a := rfl

/-- Universal lift of a semiring homomorphism `f : S →+* T` respecting `r` to an order-preserving
semiring homomorphism `r.Quotient →+*o T`. -/
def lift [NonAssocSemiring S] [NonAssocSemiring T] [PartialOrder T]
    (r : SemiringPreorder S) (f : S →+* T) (hf : ∀ a b : S, r a b → f a ≤ f b) :
    r.Quotient →+*o T where
  toFun x := @Quotient.liftOn _ _ r.equivCon.toSetoid x f fun a b hab ↦
    le_antisymm (hf a b hab.1) (hf b a hab.2)
  map_zero' := f.map_zero
  map_one' := f.map_one
  map_add' := quotient_ind₂ fun a b ↦ f.map_add a b
  map_mul' := quotient_ind₂ fun a b ↦ f.map_mul a b
  monotone' := quotient_ind₂ (motive := fun x y ↦ x ≤ y → _ ≤ _) fun a b hab ↦ hf a b hab

/-- Evaluating `r.lift f hf` on `r.quotMk a`. -/
@[simp, grind =]
theorem lift_quotMk [NonAssocSemiring S] [NonAssocSemiring T] [PartialOrder T]
    (r : SemiringPreorder S) (f : S →+* T) (hf : ∀ a b : S, r a b → f a ≤ f b) (a : S) :
    r.lift f hf (r.quotMk a) = f a := rfl

/-- Uniqueness of morphisms out of `r.Quotient` agreeing on `r.quotMk`. -/
@[ext]
theorem hom_ext [NonAssocSemiring S] [NonAssocSemiring T] [Preorder T]
    {r : SemiringPreorder S} {g₁ g₂ : r.Quotient →+*o T}
    (h : g₁.toRingHom.comp r.quotMk = g₂.toRingHom.comp r.quotMk) : g₁ = g₂ :=
  OrderRingHom.ext <|
    quotient_ind (motive := fun x ↦ g₁ x = g₂ x) fun a ↦ DFunLike.congr_fun h a

/-- Universal bijection between semiring homomorphisms `S →+* T` respecting `r` and
order-preserving semiring homomorphisms `r.Quotient →+*o T`. -/
def liftEquiv [NonAssocSemiring S] [NonAssocSemiring T] [PartialOrder T]
    (r : SemiringPreorder S) :
    {f : S →+* T // ∀ a b : S, r a b → f a ≤ f b} ≃ (r.Quotient →+*o T) where
  toFun f := r.lift f.1 f.2
  invFun g := ⟨g.toRingHom.comp r.quotMk, fun a b hab ↦
    OrderHomClass.monotone g ((r.quotMk_le_quotMk_iff a b).mpr hab)⟩
  left_inv _ := Subtype.ext <| RingHom.ext fun _ ↦ rfl
  right_inv _ := hom_ext <| RingHom.ext fun _ ↦ rfl

/-- Evaluating `r.liftEquiv` at `f`. -/
@[simp, grind =]
theorem liftEquiv_apply [NonAssocSemiring S] [NonAssocSemiring T] [PartialOrder T]
    (r : SemiringPreorder S) (f : {f : S →+* T // ∀ a b : S, r a b → f a ≤ f b}) :
    r.liftEquiv f = r.lift f.1 f.2 := rfl

/-- Evaluating `r.liftEquiv.symm` at `g`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply [NonAssocSemiring S] [NonAssocSemiring T] [PartialOrder T]
    (r : SemiringPreorder S) (g : r.Quotient →+*o T) :
    (r.liftEquiv.symm g).1 = g.toRingHom.comp r.quotMk := rfl

end Quotient

end SemiringPreorder

end Blueprint
