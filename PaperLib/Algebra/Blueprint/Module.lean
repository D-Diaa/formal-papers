/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Blueprint.Defs
public import PaperLib.Algebra.Blueprint.OrderedMonoid
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.DFinsupp.Order
public import Mathlib.GroupTheory.Congruence.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Ordered Blue Modules, Coproducts, Products, and Quotients

This module develops Lorscheid's theory of ordered blue modules over an ordered blueprint `B`:

1. **Ordered blue modules (`BlueprintModule`)**:
   triples $(M^\bullet, M^+, \le)$ consisting of an ordered $B^+$-module `M.Plus` (with
   monotonicity `(b₁, m₁) ≤ (b₂, m₂) → b₁ • m₁ ≤ b₂ • m₂`) and a pointed $B^\bullet$-subset
   `M.bullet` additively generating `M.Plus`.
2. **Morphisms and equivalences (`BlueprintModule.Hom`, `BlueprintModule.Equiv`)**:
   order-preserving $B^+$-linear maps carrying `M.bullet` into `N.bullet`, together with
   bundled isomorphisms.
3. **Module preorders, quotients, and algebraic hull (`ModulePreorder`, `modulePreorderGen`,
   `modulePreorderGen_iff_reflTransGen`, `BlueprintModule.quot`, `BlueprintModule.quotGen`,
   `BlueprintModule.hull`)**:
   additive $B$-preorders compatible with monotone scalar multiplication, their two-sided
   step-chain characterization, quotient modules $M /\!/\!/ \mathfrak{r}$, generated quotients
   $M /\!/\!/ \langle L \rangle$, and the discrete algebraic hull $M^{\mathrm{hull}}$ with
   universal lift `BlueprintModule.hullLiftLinearMap`.
4. **Canonical constructions (`OrderedBlueprint.toModule`, `BlueprintAlgebra.toModule`,
   `BlueprintModule.pi`, `BlueprintModule.sigma`)**:
   free modules $B^n$, finite products $\prod_{i \in I} M_i$, and direct-sum coproducts
   $\bigoplus_{i \in I} M_i$ together with the `PointedWedge` isomorphism
   `BlueprintModule.sigmaBulletEquiv` identifying $(\bigoplus_i M_i)^\bullet$ with
   $\bigvee_i M_i^\bullet$.

## Main declarations

- `Blueprint.BlueprintModule`, `Blueprint.BlueprintModule.Hom`, `Blueprint.BlueprintModule.Equiv`
- `Blueprint.ModulePreorder`, `Blueprint.modulePreorderGen`,
  `Blueprint.modulePreorderGen_iff_reflTransGen`
- `Blueprint.BlueprintModule.quot`, `Blueprint.BlueprintModule.quotGen`,
  `Blueprint.BlueprintModule.hull`, `Blueprint.BlueprintModule.hullLiftLinearMap`
- `Blueprint.OrderedBlueprint.toModule`, `Blueprint.BlueprintAlgebra.toModule`,
  `Blueprint.BlueprintModule.pi`, `Blueprint.BlueprintModule.sigma`,
  `Blueprint.BlueprintModule.sigmaBulletEquiv`
-/

@[expose] public noncomputable section

open Function
open scoped DirectSum

namespace Blueprint

/-! ### 1. Ordered Blue Modules -/

universe u v w z

/-- An ordered blue $B$-module $M = (M^\bullet, M^+, \le)$ over an ordered blueprint `B`: an
ordered $B^+$-module `M.Plus` generated additively by a pointed $B^\bullet$-subset `M.bullet`. -/
structure BlueprintModule (B : OrderedBlueprint.{u}) : Type (max u (v + 1)) where
  /-- Ambient $B^+$-module $M^+$. -/
  Plus : Type v
  /-- Additive commutative monoid structure on $M^+$. -/
  [addCommMonoidPlus : AddCommMonoid Plus]
  /-- $B^+$-module structure on $M^+$. -/
  [modulePlus : Module B.Plus Plus]
  /-- Partial order on $M^+$. -/
  [partialOrderPlus : PartialOrder Plus]
  /-- Compatibility of addition with `≤` on $M^+$. -/
  [isOrderedAddMonoidPlus : IsOrderedAddMonoid Plus]
  /-- Scalar multiplication `B.Plus × Plus → Plus` is monotone in both arguments. -/
  smul_mono' : ∀ {b₁ b₂ : B.Plus} {m₁ m₂ : Plus}, b₁ ≤ b₂ → m₁ ≤ m₂ → b₁ • m₁ ≤ b₂ • m₂
  /-- Underlying pointed $B^\bullet$-subset $M^\bullet \subseteq M^+$. -/
  bullet : Set Plus
  /-- Basepoint `0` belongs to $M^\bullet$. -/
  zero_mem_bullet' : (0 : Plus) ∈ bullet
  /-- $M^\bullet$ is stable under scalar multiplication by $B^\bullet$. -/
  smul_mem_bullet' : ∀ {b : B.Plus} {m : Plus}, b ∈ B.bullet → m ∈ bullet → b • m ∈ bullet
  /-- $M^\bullet$ generates $M^+$ additively. -/
  span_eq_top' : AddSubmonoid.closure bullet = ⊤

namespace BlueprintModule

attribute [instance] addCommMonoidPlus modulePlus partialOrderPlus isOrderedAddMonoidPlus

section Basic

variable {B : OrderedBlueprint.{u}} (M : BlueprintModule.{u, v} B)

/-- `0` belongs to `M.bullet`. -/
@[simp]
theorem zero_mem_bullet : (0 : M.Plus) ∈ M.bullet := M.zero_mem_bullet'

/-- Scalar multiplication by `B.bullet` preserves `M.bullet`. -/
theorem smul_mem_bullet {b : B.Plus} {m : M.Plus} (hb : b ∈ B.bullet) (hm : m ∈ M.bullet) :
    b • m ∈ M.bullet :=
  M.smul_mem_bullet' hb hm

/-- Joint monotonicity of scalar multiplication `B.Plus × M.Plus → M.Plus`. -/
theorem smul_mono {b₁ b₂ : B.Plus} {m₁ m₂ : M.Plus} (hb : b₁ ≤ b₂) (hm : m₁ ≤ m₂) :
    b₁ • m₁ ≤ b₂ • m₂ :=
  M.smul_mono' hb hm

/-- Left monotonicity of scalar multiplication `b ↦ b • m` on `M.Plus`. -/
theorem smul_mono_left {b₁ b₂ : B.Plus} (hb : b₁ ≤ b₂) (m : M.Plus) : b₁ • m ≤ b₂ • m :=
  M.smul_mono hb le_rfl

/-- Right monotonicity of scalar multiplication `m ↦ b • m` on `M.Plus`. -/
theorem smul_mono_right (b : B.Plus) {m₁ m₂ : M.Plus} (hm : m₁ ≤ m₂) : b • m₁ ≤ b • m₂ :=
  M.smul_mono le_rfl hm

/-- Additive induction on `M.Plus` from `0` and `M.bullet`. -/
theorem plus_induction {motive : M.Plus → Prop}
    (zero : motive 0)
    (mem : ∀ m ∈ M.bullet, motive m)
    (add : ∀ x y : M.Plus, motive x → motive y → motive (x + y))
    (x : M.Plus) : motive x := by
  have hx : x ∈ AddSubmonoid.closure M.bullet := by
    rw [M.span_eq_top']
    trivial
  exact AddSubmonoid.closure_induction mem zero (fun _ _ _ _ ↦ add _ _) hx

/-- Basepoint `0` on `M.bullet`. -/
instance instZeroBullet : Zero M.bullet := ⟨⟨0, M.zero_mem_bullet⟩⟩

/-- Definitional characterization of `0 : M.bullet`. -/
@[simp]
theorem coe_zero_bullet : ((0 : M.bullet) : M.Plus) = 0 := rfl

/-- Scalar action of `B.bullet` on `M.bullet`. -/
instance instSMulBullet : SMul B.bullet M.bullet where
  smul b m := ⟨b.1 • m.1, M.smul_mem_bullet b.2 m.2⟩

/-- Distributing scalar action with `Subtype.val`. -/
@[simp, grind =]
theorem coe_smul_bullet (b : B.bullet) (m : M.bullet) :
    ((b • m : M.bullet) : M.Plus) = b.1 • m.1 := rfl

/-- Pointed `MulActionWithZero B.bullet M.bullet` on `M.bullet`. -/
instance instMulActionWithZeroBullet : MulActionWithZero B.bullet M.bullet where
  one_smul m := Subtype.ext (one_smul B.Plus m.1)
  mul_smul b₁ b₂ m := Subtype.ext (mul_smul b₁.1 b₂.1 m.1)
  smul_zero b := Subtype.ext (smul_zero b.1)
  zero_smul m := Subtype.ext (zero_smul B.Plus m.1)

end Basic

/-! ### 2. Morphisms and Equivalences of Ordered Blue Modules -/

/-- A morphism of ordered blue $B$-modules `M → N`: an order-preserving $B^+$-linear map
sending `M.bullet` into `N.bullet`. -/
structure Hom {B : OrderedBlueprint.{u}} (M : BlueprintModule.{u, v} B)
    (N : BlueprintModule.{u, w} B) where
  /-- Underlying $B^+$-linear map `M.Plus →ₗ[B.Plus] N.Plus`. -/
  toLinearMap : M.Plus →ₗ[B.Plus] N.Plus
  /-- Order preservation. -/
  monotone' : Monotone toLinearMap
  /-- Image of `M.bullet` lies in `N.bullet`. -/
  map_mem_bullet' : ∀ ⦃m : M.Plus⦄, m ∈ M.bullet → toLinearMap m ∈ N.bullet

namespace Hom

section

variable {B : OrderedBlueprint.{u}} {M : BlueprintModule.{u, v} B}
  {N : BlueprintModule.{u, w} B} {P : BlueprintModule.{u, z} B}

/-- Function-like coercion from `BlueprintModule.Hom M N` to `M.Plus → N.Plus`. -/
instance instFunLike : FunLike (Hom M N) M.Plus N.Plus where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

/-- Extensionality for morphisms of ordered blue modules. -/
@[ext]
theorem ext {f g : Hom M N} (h : ∀ m : M.Plus, f m = g m) : f = g :=
  DFunLike.coe_injective (funext h)

/-- Coercion of `f.toLinearMap` agrees with `f`. -/
@[simp, grind =]
theorem coe_toLinearMap (f : Hom M N) (m : M.Plus) : f.toLinearMap m = f m := rfl

/-- `Hom` preserves `0`. -/
@[simp]
theorem map_zero (f : Hom M N) : f 0 = 0 := f.toLinearMap.map_zero

/-- `Hom` preserves `+`. -/
@[simp]
theorem map_add (f : Hom M N) (x y : M.Plus) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

/-- `Hom` preserves `B.Plus`-scalar multiplication. -/
@[simp]
theorem map_smul (f : Hom M N) (b : B.Plus) (m : M.Plus) : f (b • m) = b • f m :=
  f.toLinearMap.map_smul b m

/-- `Hom` preserves `≤`. -/
theorem mono (f : Hom M N) {x y : M.Plus} (h : x ≤ y) : f x ≤ f y :=
  f.monotone' h

/-- `Hom` carries `M.bullet` into `N.bullet`. -/
theorem map_mem_bullet (f : Hom M N) {m : M.Plus} (hm : m ∈ M.bullet) : f m ∈ N.bullet :=
  f.map_mem_bullet' hm

/-- Induced $B^\bullet$-equivariant map `M.bullet →[B.bullet] N.bullet`. -/
def bulletMap (f : Hom M N) : M.bullet →[B.bullet] N.bullet where
  toFun m := ⟨f m.1, f.map_mem_bullet m.2⟩
  map_smul' b m := Subtype.ext (f.map_smul b.1 m.1)

/-- Evaluating `f.bulletMap` agrees with `f`. -/
@[simp, grind =]
theorem coe_bulletMap_apply (f : Hom M N) (m : M.bullet) :
    (f.bulletMap m : N.Plus) = f m.1 := rfl

/-- Identity morphism of ordered blue modules. -/
def id (M : BlueprintModule.{u, v} B) : Hom M M where
  toLinearMap := LinearMap.id
  monotone' _ _ h := h
  map_mem_bullet' _ hm := hm

/-- Evaluating `Hom.id` at `m`. -/
@[simp, grind =]
theorem id_apply (m : M.Plus) : Hom.id M m = m := rfl

/-- Composition of morphisms of ordered blue modules. -/
def comp (g : Hom N P) (f : Hom M N) : Hom M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  monotone' _ _ h := g.mono (f.mono h)
  map_mem_bullet' _ hm := g.map_mem_bullet (f.map_mem_bullet hm)

/-- Evaluating `g.comp f` at `m`. -/
@[simp, grind =]
theorem comp_apply (g : Hom N P) (f : Hom M N) (m : M.Plus) :
    (g.comp f) m = g (f m) := rfl

/-- Right identity law for `Hom.comp`. -/
@[simp]
theorem comp_id (f : Hom M N) : f.comp (Hom.id M) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for `Hom.comp`. -/
@[simp]
theorem id_comp (f : Hom M N) : (Hom.id N).comp f = f :=
  ext fun _ ↦ rfl

end

end Hom

/-- Isomorphism of ordered blue $B$-modules `M ≃ N`: a $B^+$-linear isomorphism
`M.Plus ≃ₗ[B.Plus] N.Plus` preserving and reflecting both `≤` and `bullet` membership. -/
structure Equiv {B : OrderedBlueprint.{u}} (M : BlueprintModule.{u, v} B)
    (N : BlueprintModule.{u, w} B) where
  /-- Underlying $B^+$-linear equivalence. -/
  toLinearEquiv : M.Plus ≃ₗ[B.Plus] N.Plus
  /-- Order preservation and reflection. -/
  map_le_iff' : ∀ {x y : M.Plus}, toLinearEquiv x ≤ toLinearEquiv y ↔ x ≤ y
  /-- `bullet` preservation and reflection. -/
  mem_bullet_iff' : ∀ {x : M.Plus}, toLinearEquiv x ∈ N.bullet ↔ x ∈ M.bullet

namespace Equiv

variable {B : OrderedBlueprint.{u}} {M : BlueprintModule.{u, v} B}
  {N : BlueprintModule.{u, w} B} {P : BlueprintModule.{u, z} B}

/-- Forward morphism `Hom M N` extracted from `Equiv M N`. -/
def toHom (e : Equiv M N) : Hom M N where
  toLinearMap := e.toLinearEquiv.toLinearMap
  monotone' _ _ h := e.map_le_iff'.mpr h
  map_mem_bullet' _ hx := e.mem_bullet_iff'.mpr hx

/-- Inverse isomorphism `Equiv N M`. -/
def symm (e : Equiv M N) : Equiv N M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_le_iff' {x y} := by
    rw [← e.map_le_iff']
    simp
  mem_bullet_iff' {x} := by
    rw [← e.mem_bullet_iff']
    simp

/-- Backward morphism `Hom N M` extracted from `Equiv M N`. -/
def invHom (e : Equiv M N) : Hom N M := e.symm.toHom

/-- Evaluating `e.toHom` agrees with `e.toLinearEquiv`. -/
@[simp, grind =]
theorem toHom_apply (e : Equiv M N) (m : M.Plus) : e.toHom m = e.toLinearEquiv m := rfl

/-- Evaluating `e.invHom` agrees with `e.toLinearEquiv.symm`. -/
@[simp, grind =]
theorem invHom_apply (e : Equiv M N) (n : N.Plus) :
    e.invHom n = e.toLinearEquiv.symm n := rfl

/-- Evaluating `e.invHom (e.toHom m)`. -/
theorem invHom_toHom_apply (e : Equiv M N) (m : M.Plus) : e.invHom (e.toHom m) = m :=
  e.toLinearEquiv.symm_apply_apply m

/-- Evaluating `e.toHom (e.invHom n)`. -/
theorem toHom_invHom_apply (e : Equiv M N) (n : N.Plus) : e.toHom (e.invHom n) = n :=
  e.toLinearEquiv.apply_symm_apply n

/-- Reflexivity isomorphism `Equiv M M`. -/
def refl (M : BlueprintModule.{u, v} B) : Equiv M M where
  toLinearEquiv := LinearEquiv.refl B.Plus M.Plus
  map_le_iff' := Iff.rfl
  mem_bullet_iff' := Iff.rfl

/-- Composition of module isomorphisms `Equiv M N` and `Equiv N P`. -/
def trans (e₁ : Equiv M N) (e₂ : Equiv N P) : Equiv M P where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_le_iff' := (e₂.map_le_iff').trans e₁.map_le_iff'
  mem_bullet_iff' := (e₂.mem_bullet_iff').trans e₁.mem_bullet_iff'

end Equiv

end BlueprintModule

/-! ### 3. Module Preorders, Step Chains, Quotients, and Algebraic Hull -/

/-- An additive $B$-preorder on a $B^+$-module `MPlus`: a reflexive, transitive relation compatible
with addition and monotone scalar multiplication `(b₁ ≤ b₂ ∧ r m₁ m₂ → r (b₁ • m₁) (b₂ • m₂))`. -/
structure ModulePreorder (B : OrderedBlueprint.{u}) (MPlus : Type v)
    [AddCommMonoid MPlus] [Module B.Plus MPlus] where
  /-- Underlying binary relation. -/
  le : MPlus → MPlus → Prop
  /-- Reflexivity. -/
  refl' : ∀ m : MPlus, le m m
  /-- Transitivity. -/
  trans' : ∀ {m₁ m₂ m₃ : MPlus}, le m₁ m₂ → le m₂ m₃ → le m₁ m₃
  /-- Compatibility with left addition. -/
  add_left' : ∀ (c : MPlus) {m₁ m₂ : MPlus}, le m₁ m₂ → le (c + m₁) (c + m₂)
  /-- Compatibility with right addition. -/
  add_right' : ∀ {m₁ m₂ : MPlus} (c : MPlus), le m₁ m₂ → le (m₁ + c) (m₂ + c)
  /-- Compatibility with monotone scalar multiplication. -/
  smul_mono' : ∀ {b₁ b₂ : B.Plus} {m₁ m₂ : MPlus}, b₁ ≤ b₂ → le m₁ m₂ → le (b₁ • m₁) (b₂ • m₂)

namespace ModulePreorder

section Basic

variable {B : OrderedBlueprint.{u}} {MPlus : Type v} [AddCommMonoid MPlus] [Module B.Plus MPlus]

/-- Function-like coercion from `ModulePreorder B MPlus` to binary relations. -/
@[macro_inline]
instance instFunLike : FunLike (ModulePreorder B MPlus) MPlus (MPlus → Prop) where
  coe r := r.le
  coe_injective r s h := by
    cases r
    cases s
    simp only [mk.injEq]
    exact h

/-- Extensionality for `ModulePreorder`. -/
@[ext]
theorem ext {r s : ModulePreorder B MPlus} (h : ∀ x y : MPlus, r x y ↔ s x y) : r = s :=
  DFunLike.coe_injective <| by ext x y; exact h x y

/-- Reflexivity of a `ModulePreorder`. -/
@[refl, simp]
theorem refl (r : ModulePreorder B MPlus) (m : MPlus) : r m m := r.refl' m

/-- Transitivity of a `ModulePreorder`. -/
@[trans]
theorem trans {r : ModulePreorder B MPlus} {m₁ m₂ m₃ : MPlus} (h₁ : r m₁ m₂) (h₂ : r m₂ m₃) :
    r m₁ m₃ :=
  r.trans' h₁ h₂

/-- Left addition compatibility. -/
theorem add_left (r : ModulePreorder B MPlus) (c : MPlus) {m₁ m₂ : MPlus} (h : r m₁ m₂) :
    r (c + m₁) (c + m₂) :=
  r.add_left' c h

/-- Right addition compatibility. -/
theorem add_right (r : ModulePreorder B MPlus) {m₁ m₂ : MPlus} (c : MPlus) (h : r m₁ m₂) :
    r (m₁ + c) (m₂ + c) :=
  r.add_right' c h

/-- Simultaneous addition compatibility. -/
theorem add (r : ModulePreorder B MPlus) {w x y z : MPlus} (h₁ : r w x) (h₂ : r y z) :
    r (w + y) (x + z) :=
  r.trans (r.add_right y h₁) (r.add_left x h₂)

/-- Joint scalar monotonicity. -/
theorem smul_mono (r : ModulePreorder B MPlus) {b₁ b₂ : B.Plus} {m₁ m₂ : MPlus}
    (hb : b₁ ≤ b₂) (hm : r m₁ m₂) :
    r (b₁ • m₁) (b₂ • m₂) :=
  r.smul_mono' hb hm

/-- Fixed-scalar monotonicity. -/
theorem smul_right (r : ModulePreorder B MPlus) (b : B.Plus) {m₁ m₂ : MPlus} (hm : r m₁ m₂) :
    r (b • m₁) (b • m₂) :=
  r.smul_mono le_rfl hm

/-- Fixed-vector scalar monotonicity. -/
theorem smul_left (r : ModulePreorder B MPlus) {b₁ b₂ : B.Plus} (hb : b₁ ≤ b₂) (m : MPlus) :
    r (b₁ • m) (b₂ • m) :=
  r.smul_mono hb (r.refl m)

/-- Inclusion order on `ModulePreorder B MPlus`. -/
instance instLE : LE (ModulePreorder B MPlus) where
  le r s := ∀ ⦃x y : MPlus⦄, r x y → s x y

/-- Partial order on `ModulePreorder B MPlus`. -/
instance instPartialOrder : PartialOrder (ModulePreorder B MPlus) where
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

end Basic

/-- Inductive closure of a binary relation into a `ModulePreorder`. -/
inductive Inductive (B : OrderedBlueprint.{u}) (MPlus : Type v)
    [AddCommMonoid MPlus] [Module B.Plus MPlus] (H : MPlus → MPlus → Prop) :
    MPlus → MPlus → Prop
  /-- Generating relation in `H`. -/
  | of {m₁ m₂ : MPlus} : H m₁ m₂ → Inductive B MPlus H m₁ m₂
  /-- Reflexivity. -/
  | refl (m : MPlus) : Inductive B MPlus H m m
  /-- Transitivity. -/
  | trans {m₁ m₂ m₃ : MPlus} :
      Inductive B MPlus H m₁ m₂ → Inductive B MPlus H m₂ m₃ → Inductive B MPlus H m₁ m₃
  /-- Left addition. -/
  | add_left (c : MPlus) {m₁ m₂ : MPlus} :
      Inductive B MPlus H m₁ m₂ → Inductive B MPlus H (c + m₁) (c + m₂)
  /-- Right addition. -/
  | add_right {m₁ m₂ : MPlus} (c : MPlus) :
      Inductive B MPlus H m₁ m₂ → Inductive B MPlus H (m₁ + c) (m₂ + c)
  /-- Monotone scalar action. -/
  | smul_mono {b₁ b₂ : B.Plus} {m₁ m₂ : MPlus} :
      b₁ ≤ b₂ → Inductive B MPlus H m₁ m₂ → Inductive B MPlus H (b₁ • m₁) (b₂ • m₂)

end ModulePreorder

section Gen

variable (B : OrderedBlueprint.{u}) {MPlus : Type v} [AddCommMonoid MPlus] [Module B.Plus MPlus]

/-- Smallest `ModulePreorder` on `MPlus` containing a relation `H`. -/
def modulePreorderGen (H : MPlus → MPlus → Prop) : ModulePreorder B MPlus where
  le := ModulePreorder.Inductive B MPlus H
  refl' := ModulePreorder.Inductive.refl
  trans' := ModulePreorder.Inductive.trans
  add_left' := ModulePreorder.Inductive.add_left
  add_right' := ModulePreorder.Inductive.add_right
  smul_mono' := ModulePreorder.Inductive.smul_mono

/-- Generating pairs belong to `modulePreorderGen B H`. -/
theorem rel_modulePreorderGen {H : MPlus → MPlus → Prop} {x y : MPlus} (h : H x y) :
    modulePreorderGen B H x y :=
  ModulePreorder.Inductive.of h

/-- Induction principle for `modulePreorderGen B H`. -/
theorem modulePreorderGen_induction {H : MPlus → MPlus → Prop}
    {motive : ∀ x y : MPlus, modulePreorderGen B H x y → Prop}
    (of : ∀ ⦃x y : MPlus⦄ (h : H x y), motive x y (rel_modulePreorderGen B h))
    (refl : ∀ x : MPlus, motive x x ((modulePreorderGen B H).refl x))
    (trans : ∀ ⦃x y z : MPlus⦄ (h₁ : modulePreorderGen B H x y) (h₂ : modulePreorderGen B H y z),
      motive x y h₁ → motive y z h₂ → motive x z (h₁.trans h₂))
    (add_left : ∀ (c : MPlus) ⦃x y : MPlus⦄ (h : modulePreorderGen B H x y),
      motive x y h → motive (c + x) (c + y) ((modulePreorderGen B H).add_left c h))
    (add_right : ∀ ⦃x y : MPlus⦄ (c : MPlus) (h : modulePreorderGen B H x y),
      motive x y h → motive (x + c) (y + c) ((modulePreorderGen B H).add_right c h))
    (smul_mono : ∀ ⦃b₁ b₂ : B.Plus⦄ ⦃x y : MPlus⦄ (hb : b₁ ≤ b₂) (h : modulePreorderGen B H x y),
      motive x y h → motive (b₁ • x) (b₂ • y) ((modulePreorderGen B H).smul_mono hb h))
    {x y : MPlus} (h : modulePreorderGen B H x y) : motive x y h := by
  induction h with
  | of h₀ => exact of h₀
  | refl m => exact refl m
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂
  | add_left c h₀ ih => exact add_left c h₀ ih
  | add_right c h₀ ih => exact add_right c h₀ ih
  | smul_mono hb h₀ ih => exact smul_mono hb h₀ ih

/-- Universal property of `modulePreorderGen`: `modulePreorderGen B H ≤ r` iff `H ⊆ r`. -/
@[simp, grind =]
theorem modulePreorderGen_le {H : MPlus → MPlus → Prop} {r : ModulePreorder B MPlus} :
    modulePreorderGen B H ≤ r ↔ ∀ x y : MPlus, H x y → r x y := by
  refine ⟨fun h x y hxy ↦ h (rel_modulePreorderGen B hxy), fun h x y hxy ↦ ?_⟩
  induction hxy using modulePreorderGen_induction B with
  | of h₀ => exact h _ _ h₀
  | refl m => exact r.refl m
  | trans _ _ ih₁ ih₂ => exact r.trans ih₁ ih₂
  | add_left c _ ih => exact r.add_left c ih
  | add_right c _ ih => exact r.add_right c ih
  | smul_mono hb _ ih => exact r.smul_mono hb ih

/-- Single elementary step in the step-chain characterization of `modulePreorderGen`. -/
inductive ModulePreorder.AddStep (H : MPlus → MPlus → Prop) : MPlus → MPlus → Prop
  /-- Context-shifted and scalar-scaled step from `H`. -/
  | rel (z : MPlus) (b : B.Plus) {a a' : MPlus} :
      H a a' → AddStep H (z + b • a) (z + b • a')
  /-- Context-shifted scalar inequality step from `≤` on `B.Plus`. -/
  | smul (z : MPlus) {b₁ b₂ : B.Plus} (m : MPlus) :
      b₁ ≤ b₂ → AddStep H (z + b₁ • m) (z + b₂ • m)

private lemma addStep_add_left {H : MPlus → MPlus → Prop} (c : MPlus) {x y : MPlus}
    (h : Relation.ReflTransGen (ModulePreorder.AddStep B H) x y) :
    Relation.ReflTransGen (ModulePreorder.AddStep B H) (c + x) (c + y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | rel z b haa' =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [← add_assoc, ← add_assoc]
      exact ModulePreorder.AddStep.rel (c + z) b haa'
    | smul z m hb =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [← add_assoc, ← add_assoc]
      exact ModulePreorder.AddStep.smul (c + z) m hb

private lemma addStep_add_right {H : MPlus → MPlus → Prop} (c : MPlus) {x y : MPlus}
    (h : Relation.ReflTransGen (ModulePreorder.AddStep B H) x y) :
    Relation.ReflTransGen (ModulePreorder.AddStep B H) (x + c) (y + c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | rel z b haa' =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [add_right_comm z (b • _) c, add_right_comm z (b • _) c]
      exact ModulePreorder.AddStep.rel (z + c) b haa'
    | smul z m hb =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [add_right_comm z (_ • m) c, add_right_comm z (_ • m) c]
      exact ModulePreorder.AddStep.smul (z + c) m hb

private lemma addStep_smul_right {H : MPlus → MPlus → Prop} (c : B.Plus) {x y : MPlus}
    (h : Relation.ReflTransGen (ModulePreorder.AddStep B H) x y) :
    Relation.ReflTransGen (ModulePreorder.AddStep B H) (c • x) (c • y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | rel z b haa' =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [smul_add, smul_add, ← mul_smul, ← mul_smul]
      exact ModulePreorder.AddStep.rel (c • z) (c * b) haa'
    | smul z m hb =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [smul_add, smul_add, ← mul_smul, ← mul_smul]
      exact ModulePreorder.AddStep.smul (c • z) m (mul_le_mul_right hb c)

/-- Step-chain characterization of `modulePreorderGen B H`. -/
theorem modulePreorderGen_iff_reflTransGen (H : MPlus → MPlus → Prop) (x y : MPlus) :
    modulePreorderGen B H x y ↔
      Relation.ReflTransGen (ModulePreorder.AddStep B H) x y := by
  constructor
  · intro h
    induction h using modulePreorderGen_induction B with
    | of hab =>
      simpa using Relation.ReflTransGen.single (ModulePreorder.AddStep.rel (B := B) 0 1 hab)
    | refl _ => exact Relation.ReflTransGen.refl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_left c _ ih => exact addStep_add_left B c ih
    | add_right c _ ih => exact addStep_add_right B c ih
    | @smul_mono _ b₂ x _ hb _ ih =>
      refine Relation.ReflTransGen.trans ?_ (addStep_smul_right B b₂ ih)
      simpa only [zero_add] using
        Relation.ReflTransGen.single
          (ModulePreorder.AddStep.smul (B := B) (H := H) (0 : MPlus) x hb)
  · intro h
    induction h with
    | refl => exact (modulePreorderGen B H).refl x
    | tail _ hstep ih =>
      cases hstep with
      | rel z b haa' =>
        exact ih.trans ((modulePreorderGen B H).add_left z
          ((modulePreorderGen B H).smul_right b (rel_modulePreorderGen B haa')))
      | smul z m hb =>
        exact ih.trans ((modulePreorderGen B H).add_left z
          ((modulePreorderGen B H).smul_left hb m))

end Gen

namespace ModulePreorder

section Quotient

variable {B : OrderedBlueprint.{u}} {MPlus : Type v} {NPlus : Type w}
  [AddCommMonoid MPlus] [Module B.Plus MPlus]

/-- The additive congruence `x ~ y ↔ r x y ∧ r y x` induced by a `ModulePreorder`. -/
def equivCon (r : ModulePreorder B MPlus) : AddCon MPlus where
  r x y := r x y ∧ r y x
  iseqv :=
    { refl := fun m ↦ ⟨r.refl m, r.refl m⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨r.trans h₁.1 h₂.1, r.trans h₂.2 h₁.2⟩ }
  add' h₁ h₂ := ⟨r.add h₁.1 h₂.1, r.add h₁.2 h₂.2⟩

/-- Pointwise characterization of `ModulePreorder.equivCon`. -/
@[simp, grind =]
theorem equivCon_apply (r : ModulePreorder B MPlus) (x y : MPlus) :
    r.equivCon x y ↔ r x y ∧ r y x := Iff.rfl

/-- Pullback of a `ModulePreorder` along a `B.Plus`-linear map. -/
def comap [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (r : ModulePreorder B NPlus) (f : MPlus →ₗ[B.Plus] NPlus) :
    ModulePreorder B MPlus where
  le x y := r (f x) (f y)
  refl' x := r.refl (f x)
  trans' h₁ h₂ := r.trans h₁ h₂
  add_left' c _ _ h := by simpa only [map_add] using r.add_left (f c) h
  add_right' c h := by simpa only [map_add] using r.add_right (f c) h
  smul_mono' hb h := by simpa only [map_smul] using r.smul_mono hb h

/-- Pointwise characterization of `ModulePreorder.comap`. -/
@[simp, grind =]
theorem comap_apply [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (r : ModulePreorder B NPlus) (f : MPlus →ₗ[B.Plus] NPlus) (x y : MPlus) :
    r.comap f x y ↔ r (f x) (f y) := Iff.rfl

/-- Ordered quotient module `MPlus / r.equivCon`. -/
def Quotient (r : ModulePreorder B MPlus) : Type v :=
  r.equivCon.Quotient

/-- Additive commutative monoid structure on `r.Quotient`. -/
instance instAddCommMonoidQuotient (r : ModulePreorder B MPlus) : AddCommMonoid r.Quotient :=
  inferInstanceAs (AddCommMonoid r.equivCon.Quotient)

/-- Default inhabitant of `r.Quotient`. -/
instance instInhabitedQuotient (r : ModulePreorder B MPlus) : Inhabited r.Quotient := ⟨0⟩

/-- $B^+$-module structure on `r.Quotient`. -/
instance instModuleQuotient (r : ModulePreorder B MPlus) : Module B.Plus r.Quotient where
  smul b x := @Quotient.liftOn _ _ r.equivCon.toSetoid x
    (fun m ↦ Quotient.mk r.equivCon.toSetoid (b • m))
    fun _ _ hab ↦ @Quotient.sound _ r.equivCon.toSetoid _ _
      ⟨r.smul_right b hab.1, r.smul_right b hab.2⟩
  one_smul x := by
    induction x using Quotient.ind with | _ m =>
    exact congrArg (Quotient.mk r.equivCon.toSetoid) (one_smul B.Plus m)
  mul_smul b₁ b₂ x := by
    induction x using Quotient.ind with | _ m =>
    exact congrArg (Quotient.mk r.equivCon.toSetoid) (mul_smul b₁ b₂ m)
  smul_zero b := congrArg (Quotient.mk r.equivCon.toSetoid) (smul_zero b)
  smul_add b x y := by
    induction x using Quotient.ind with | _ m₁ =>
    induction y using Quotient.ind with | _ m₂ =>
    exact congrArg (Quotient.mk r.equivCon.toSetoid) (smul_add b m₁ m₂)
  add_smul b₁ b₂ x := by
    induction x using Quotient.ind with | _ m =>
    exact congrArg (Quotient.mk r.equivCon.toSetoid) (add_smul b₁ b₂ m)
  zero_smul x := by
    induction x using Quotient.ind with | _ m =>
    exact congrArg (Quotient.mk r.equivCon.toSetoid) (zero_smul B.Plus m)

/-- Canonical quotient $B^+$-linear map `MPlus →ₗ[B.Plus] r.Quotient`. -/
def quotMk (r : ModulePreorder B MPlus) : MPlus →ₗ[B.Plus] r.Quotient where
  toFun m := Quotient.mk r.equivCon.toSetoid m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Induction principle for `ModulePreorder.Quotient`. -/
theorem quotient_ind {r : ModulePreorder B MPlus} {motive : r.Quotient → Prop}
    (h : ∀ m : MPlus, motive (r.quotMk m)) (x : r.Quotient) : motive x :=
  Quot.ind h x

/-- Binary induction principle for `ModulePreorder.Quotient`. -/
theorem quotient_ind₂ {r : ModulePreorder B MPlus} {motive : r.Quotient → r.Quotient → Prop}
    (h : ∀ m₁ m₂ : MPlus, motive (r.quotMk m₁) (r.quotMk m₂)) (x y : r.Quotient) :
    motive x y :=
  quotient_ind (motive := fun x ↦ motive x y)
    (fun a ↦ quotient_ind (motive := fun y ↦ motive (r.quotMk a) y) (fun b ↦ h a b) y) x

/-- Ternary induction principle for `ModulePreorder.Quotient`. -/
theorem quotient_ind₃ {r : ModulePreorder B MPlus}
    {motive : r.Quotient → r.Quotient → r.Quotient → Prop}
    (h : ∀ m₁ m₂ m₃ : MPlus, motive (r.quotMk m₁) (r.quotMk m₂) (r.quotMk m₃))
    (x y z : r.Quotient) : motive x y z :=
  quotient_ind (motive := fun x ↦ motive x y z)
    (fun a ↦ quotient_ind (motive := fun y ↦ motive (r.quotMk a) y z)
      (fun b ↦ quotient_ind (motive := fun z ↦ motive (r.quotMk a) (r.quotMk b) z)
        (fun c ↦ h a b c) z) y) x

/-- Surjectivity of `r.quotMk`. -/
theorem quotMk_surjective (r : ModulePreorder B MPlus) : Function.Surjective r.quotMk :=
  Quotient.mk_surjective

/-- Induced order relation on `r.Quotient`. -/
instance instLEQuotient (r : ModulePreorder B MPlus) : LE r.Quotient where
  le x y := @Quotient.liftOn₂ _ _ _ r.equivCon.toSetoid r.equivCon.toSetoid x y
    (fun a b ↦ r a b) fun _ _ _ _ h₁ h₂ ↦
      propext ⟨fun h ↦ r.trans h₁.2 (r.trans h h₂.1), fun h ↦ r.trans h₁.1 (r.trans h h₂.2)⟩

/-- Partial order on `r.Quotient` induced by `r`. -/
instance instPartialOrderQuotient (r : ModulePreorder B MPlus) : PartialOrder r.Quotient where
  toLE := r.instLEQuotient
  le_refl x := quotient_ind (motive := fun x ↦ x ≤ x) (fun m ↦ r.refl m) x
  le_trans x y z := quotient_ind₃ (motive := fun x y z ↦ x ≤ y → y ≤ z → x ≤ z)
    (fun _ _ _ h₁ h₂ ↦ r.trans h₁ h₂) x y z
  le_antisymm x y := quotient_ind₂ (motive := fun x y ↦ x ≤ y → y ≤ x → x = y)
    (fun a b h₁ h₂ ↦ @Quotient.sound MPlus r.equivCon.toSetoid a b ⟨h₁, h₂⟩) x y

/-- Addition is monotone on `r.Quotient`. -/
instance instIsOrderedAddMonoidQuotient (r : ModulePreorder B MPlus) :
    IsOrderedAddMonoid r.Quotient where
  add_le_add_left a b h c :=
    quotient_ind₃ (motive := fun a' b' c' ↦ a' ≤ b' → a' + c' ≤ b' + c')
      (fun _ _ c' h' ↦ r.add_right c' h') a b c h

/-- Scalar multiplication on `r.Quotient` is monotone in both variables. -/
theorem smul_mono_quotient (r : ModulePreorder B MPlus) {b₁ b₂ : B.Plus} {x y : r.Quotient}
    (hb : b₁ ≤ b₂) (hxy : x ≤ y) : b₁ • x ≤ b₂ • y :=
  quotient_ind₂ (motive := fun x' y' ↦ x' ≤ y' → b₁ • x' ≤ b₂ • y')
    (fun _ _ h' ↦ r.smul_mono hb h') x y hxy

/-- Characterization of `≤` on `r.Quotient`. -/
@[simp, grind =]
theorem quotMk_le_quotMk_iff (r : ModulePreorder B MPlus) (a b : MPlus) :
    r.quotMk a ≤ r.quotMk b ↔ r a b := Iff.rfl

/-- Characterization of equality on `r.Quotient`. -/
@[simp, grind =]
theorem quotMk_eq_quotMk_iff (r : ModulePreorder B MPlus) (a b : MPlus) :
    r.quotMk a = r.quotMk b ↔ r a b ∧ r b a :=
  ⟨fun h ↦ @Quotient.exact _ r.equivCon.toSetoid _ _ h,
   fun h ↦ @Quotient.sound MPlus r.equivCon.toSetoid a b h⟩

/-- Universal lift of a `B.Plus`-linear map respecting `r` to `r.Quotient →ₗ[B.Plus] NPlus`. -/
def liftLinearMap [AddCommMonoid NPlus] [Module B.Plus NPlus] [PartialOrder NPlus]
    (r : ModulePreorder B MPlus) (f : MPlus →ₗ[B.Plus] NPlus)
    (hf : ∀ x y : MPlus, r x y → f x ≤ f y) :
    r.Quotient →ₗ[B.Plus] NPlus where
  toFun x := @Quotient.liftOn _ _ r.equivCon.toSetoid x f fun a b hab ↦
    le_antisymm (hf a b hab.1) (hf b a hab.2)
  map_add' := quotient_ind₂ fun a b ↦ f.map_add a b
  map_smul' b := Quot.ind fun a ↦ f.map_smul b a

/-- Evaluating `r.liftLinearMap` on `r.quotMk m`. -/
@[simp, grind =]
theorem liftLinearMap_quotMk [AddCommMonoid NPlus] [Module B.Plus NPlus] [PartialOrder NPlus]
    (r : ModulePreorder B MPlus) (f : MPlus →ₗ[B.Plus] NPlus)
    (hf : ∀ x y : MPlus, r x y → f x ≤ f y) (m : MPlus) :
    r.liftLinearMap f hf (r.quotMk m) = f m := rfl

/-- Universal lift of a `B.Plus`-linear map collapsing `r` to equality onto
`r.Quotient →ₗ[B.Plus] NPlus`, without requiring an order on `NPlus`. -/
def liftLinearMapEq [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (r : ModulePreorder B MPlus) (f : MPlus →ₗ[B.Plus] NPlus)
    (hf : ∀ x y : MPlus, r x y → f x = f y) :
    r.Quotient →ₗ[B.Plus] NPlus where
  toFun x := @Quotient.liftOn _ _ r.equivCon.toSetoid x f fun a b hab ↦ hf a b hab.1
  map_add' := quotient_ind₂ fun a b ↦ f.map_add a b
  map_smul' b := Quot.ind fun a ↦ f.map_smul b a

/-- Evaluating `r.liftLinearMapEq` on `r.quotMk m`. -/
@[simp, grind =]
theorem liftLinearMapEq_quotMk [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (r : ModulePreorder B MPlus) (f : MPlus →ₗ[B.Plus] NPlus)
    (hf : ∀ x y : MPlus, r x y → f x = f y) (m : MPlus) :
    r.liftLinearMapEq f hf (r.quotMk m) = f m := rfl

end Quotient

end ModulePreorder

namespace BlueprintModule

section Quotient

variable {B : OrderedBlueprint.{u}} (M : BlueprintModule.{u, v} B)

private def orderedModulePreorder : ModulePreorder B M.Plus where
  le := (· ≤ ·)
  refl' := le_refl
  trans' := le_trans
  add_left' := fun c {_ _} h ↦ add_le_add_right h c
  add_right' := fun {_ _} c h ↦ add_le_add_left h c
  smul_mono' := M.smul_mono

/-- Quotient ordered blue $B$-module $M /\!/\!/ \mathfrak{r}$. -/
def quot (r : ModulePreorder B M.Plus) (_hr : ∀ x y : M.Plus, x ≤ y → r x y) :
    BlueprintModule.{u, v} B where
  Plus := r.Quotient
  smul_mono' hb hxy := r.smul_mono_quotient hb hxy
  bullet := r.quotMk '' M.bullet
  zero_mem_bullet' := ⟨0, M.zero_mem_bullet, r.quotMk.map_zero⟩
  smul_mem_bullet' := by
    rintro b _ hb ⟨m, hm, rfl⟩
    exact ⟨b • m, M.smul_mem_bullet hb hm, rfl⟩
  span_eq_top' := by
    rw [AddSubmonoid.eq_top_iff']
    intro x
    obtain ⟨a, rfl⟩ := r.quotMk_surjective x
    induction a using M.plus_induction with
    | zero => exact zero_mem _
    | mem m hm => exact AddSubmonoid.subset_closure ⟨m, hm, rfl⟩
    | add x y ihx ihy =>
      rw [map_add]
      exact add_mem ihx ihy

/-- Canonical quotient morphism $M \to M /\!/\!/ \mathfrak{r}$. -/
def quotMk (r : ModulePreorder B M.Plus) (hr : ∀ x y : M.Plus, x ≤ y → r x y) :
    Hom M (M.quot r hr) where
  toLinearMap := r.quotMk
  monotone' _ _ h := (r.quotMk_le_quotMk_iff _ _).mpr (hr _ _ h)
  map_mem_bullet' _ hm := ⟨_, hm, rfl⟩

/-- `M.quotMk` preserves `≤` iff `r` holds. -/
@[simp, grind =]
theorem quotMk_le_iff (r : ModulePreorder B M.Plus) (hr : ∀ x y : M.Plus, x ≤ y → r x y)
    (a b : M.Plus) :
    M.quotMk r hr a ≤ M.quotMk r hr b ↔ r a b :=
  r.quotMk_le_quotMk_iff a b

/-- Characterization of equality in `(M.quot r hr).Plus`. -/
@[simp, grind =]
theorem quotMk_eq_iff (r : ModulePreorder B M.Plus) (hr : ∀ x y : M.Plus, x ≤ y → r x y)
    (a b : M.Plus) :
    M.quotMk r hr a = M.quotMk r hr b ↔ r a b ∧ r b a :=
  r.quotMk_eq_quotMk_iff a b

/-- Surjectivity of `M.quotMk r hr`. -/
theorem quotMk_surjective (r : ModulePreorder B M.Plus) (hr : ∀ x y : M.Plus, x ≤ y → r x y) :
    Function.Surjective (M.quotMk r hr) :=
  r.quotMk_surjective

/-- Membership in `(M.quot r hr).bullet`. -/
@[simp, grind =]
theorem mem_quot_bullet_iff (r : ModulePreorder B M.Plus) (hr : ∀ x y : M.Plus, x ≤ y → r x y)
    (x : (M.quot r hr).Plus) :
    x ∈ (M.quot r hr).bullet ↔ ∃ m ∈ M.bullet, M.quotMk r hr m = x :=
  Iff.rfl

/-- Universal lift out of `M.quot r hr`. -/
def lift {N : BlueprintModule.{u, w} B} (r : ModulePreorder B M.Plus)
    (hr : ∀ x y : M.Plus, x ≤ y → r x y)
    (f : Hom M N) (hf : ∀ x y : M.Plus, r x y → f x ≤ f y) :
    Hom (M.quot r hr) N where
  toLinearMap := r.liftLinearMap f.toLinearMap hf
  monotone' x y := by
    obtain ⟨a, rfl⟩ := r.quotMk_surjective x
    obtain ⟨b, rfl⟩ := r.quotMk_surjective y
    intro hab
    exact hf a b ((r.quotMk_le_quotMk_iff a b).mp hab)
  map_mem_bullet' := by
    rintro _ ⟨m, hm, rfl⟩
    exact f.map_mem_bullet hm

/-- Evaluating `M.lift` on `M.quotMk`. -/
@[simp, grind =]
theorem lift_quotMk {N : BlueprintModule.{u, w} B} (r : ModulePreorder B M.Plus)
    (hr : ∀ x y : M.Plus, x ≤ y → r x y)
    (f : Hom M N) (hf : ∀ x y : M.Plus, r x y → f x ≤ f y) (m : M.Plus) :
    M.lift r hr f hf (M.quotMk r hr m) = f m := rfl

/-- Uniqueness of morphisms out of `M.quot r hr`. -/
@[ext]
theorem quot_hom_ext {N : BlueprintModule.{u, w} B} {r : ModulePreorder B M.Plus}
    {hr : ∀ x y : M.Plus, x ≤ y → r x y} {g₁ g₂ : Hom (M.quot r hr) N}
    (h : g₁.comp (M.quotMk r hr) = g₂.comp (M.quotMk r hr)) : g₁ = g₂ :=
  Hom.ext fun x ↦ by
    obtain ⟨m, rfl⟩ := M.quotMk_surjective r hr x
    exact DFunLike.congr_fun h m

/-- `ModulePreorder` generated by `L` together with `≤` on `M.Plus`. -/
def preorderGen (L : M.Plus → M.Plus → Prop) : ModulePreorder B M.Plus :=
  modulePreorderGen B (fun x y : M.Plus ↦ x ≤ y ∨ L x y)

/-- `≤` on `M.Plus` is contained in `M.preorderGen L`. -/
theorem le_preorderGen (L : M.Plus → M.Plus → Prop) (x y : M.Plus) (h : x ≤ y) :
    M.preorderGen L x y :=
  rel_modulePreorderGen B (Or.inl h)

/-- Generating pairs `L x y` belong to `M.preorderGen L`. -/
theorem rel_preorderGen {L : M.Plus → M.Plus → Prop} {x y : M.Plus} (h : L x y) :
    M.preorderGen L x y :=
  rel_modulePreorderGen B (Or.inr h)

/-- Quotient ordered blue $B$-module $M /\!/\!/ \langle L \rangle$. -/
def quotGen (L : M.Plus → M.Plus → Prop) : BlueprintModule.{u, v} B :=
  M.quot (M.preorderGen L) (M.le_preorderGen L)

/-- Canonical morphism $M \to M /\!/\!/ \langle L \rangle$. -/
def quotGenMk (L : M.Plus → M.Plus → Prop) : Hom M (M.quotGen L) :=
  M.quotMk (M.preorderGen L) (M.le_preorderGen L)

/-- Any generating relation `L x y` yields `M.quotGenMk L x ≤ M.quotGenMk L y`. -/
theorem quotGenMk_le_of_rel {L : M.Plus → M.Plus → Prop} {x y : M.Plus} (h : L x y) :
    M.quotGenMk L x ≤ M.quotGenMk L y :=
  (M.quotMk_le_iff (M.preorderGen L) (M.le_preorderGen L) x y).mpr (M.rel_preorderGen h)

/-- Surjectivity of `M.quotGenMk L`. -/
theorem quotGenMk_surjective (L : M.Plus → M.Plus → Prop) :
    Function.Surjective (M.quotGenMk L) :=
  M.quotMk_surjective (M.preorderGen L) (M.le_preorderGen L)

/-- Membership in `(M.quotGen L).bullet`. -/
@[simp, grind =]
theorem mem_quotGen_bullet_iff (L : M.Plus → M.Plus → Prop) (x : (M.quotGen L).Plus) :
    x ∈ (M.quotGen L).bullet ↔ ∃ m ∈ M.bullet, M.quotGenMk L m = x :=
  M.mem_quot_bullet_iff (M.preorderGen L) (M.le_preorderGen L) x

/-- Universal lift out of `M.quotGen L`. -/
def quotGenLift {N : BlueprintModule.{u, w} B} (L : M.Plus → M.Plus → Prop)
    (f : Hom M N) (hf : ∀ x y : M.Plus, L x y → f x ≤ f y) :
    Hom (M.quotGen L) N :=
  M.lift (M.preorderGen L) (M.le_preorderGen L) f fun _ _ hxy ↦ by
    have hle : M.preorderGen L ≤ (orderedModulePreorder N).comap f.toLinearMap := by
      refine (modulePreorderGen_le B).mpr ?_
      rintro u v (huv | hrel)
      · exact f.mono huv
      · exact hf u v hrel
    exact hle hxy

/-- Evaluating `M.quotGenLift` on `M.quotGenMk`. -/
@[simp, grind =]
theorem quotGenLift_quotGenMk {N : BlueprintModule.{u, w} B} (L : M.Plus → M.Plus → Prop)
    (f : Hom M N) (hf : ∀ x y : M.Plus, L x y → f x ≤ f y) (m : M.Plus) :
    M.quotGenLift L f hf (M.quotGenMk L m) = f m := rfl

/-- Uniqueness of morphisms out of `M.quotGen L`. -/
@[ext]
theorem quotGen_hom_ext {N : BlueprintModule.{u, w} B} {L : M.Plus → M.Plus → Prop}
    {g₁ g₂ : Hom (M.quotGen L) N}
    (h : g₁.comp (M.quotGenMk L) = g₂.comp (M.quotGenMk L)) : g₁ = g₂ :=
  M.quot_hom_ext h

/-- Algebraic hull preorder $\mathfrak{g} = \langle x \equiv y \mid x \le y \rangle$ on `M.Plus`. -/
def hullPreorder : ModulePreorder B M.Plus :=
  modulePreorderGen B (fun x y : M.Plus ↦ x ≤ y ∨ y ≤ x)

/-- `≤` on `M.Plus` is contained in `M.hullPreorder`. -/
theorem le_hullPreorder (x y : M.Plus) (h : x ≤ y) : M.hullPreorder x y :=
  rel_modulePreorderGen B (Or.inl h)

/-- `M.hullPreorder` is symmetric. -/
theorem hullPreorder_symm {x y : M.Plus} (h : M.hullPreorder x y) : M.hullPreorder y x := by
  change modulePreorderGen B (fun u v : M.Plus ↦ u ≤ v ∨ v ≤ u) x y at h
  induction h using modulePreorderGen_induction B with
  | of h₀ => exact rel_modulePreorderGen B h₀.symm
  | refl m => exact M.hullPreorder.refl m
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | add_left c _ ih => exact M.hullPreorder.add_left c ih
  | add_right c _ ih => exact M.hullPreorder.add_right c ih
  | @smul_mono b₁ _ _ y hb _ ih =>
    exact M.hullPreorder.trans
      (rel_modulePreorderGen B (Or.inr (M.smul_mono_left hb y)))
      (M.hullPreorder.smul_right b₁ ih)

/-- Algebraic hull $M^{\mathrm{hull}} = M /\!/\!/ \mathfrak{g}$ of a $B$-module `M`. -/
def hull : BlueprintModule.{u, v} B :=
  M.quot M.hullPreorder M.le_hullPreorder

/-- Canonical morphism $M \to M^{\mathrm{hull}}$. -/
def hullMk : Hom M M.hull :=
  M.quotMk M.hullPreorder M.le_hullPreorder

/-- Surjectivity of `M.hullMk`. -/
theorem hullMk_surjective : Function.Surjective M.hullMk :=
  M.quotMk_surjective M.hullPreorder M.le_hullPreorder

/-- Order inequalities in `M.hull` collapse to equality. -/
@[simp, grind =]
theorem hull_le_iff_eq (x y : M.hull.Plus) : x ≤ y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  obtain ⟨a, rfl⟩ := M.hullMk_surjective x
  obtain ⟨b, rfl⟩ := M.hullMk_surjective y
  have hab : M.hullPreorder a b :=
    (M.quotMk_le_iff M.hullPreorder M.le_hullPreorder a b).mp h
  exact (M.quotMk_eq_iff M.hullPreorder M.le_hullPreorder a b).mpr
    ⟨hab, M.hullPreorder_symm hab⟩

/-- Any $B^+$-linear map `f : M.Plus →ₗ[B.Plus] NPlus` collapsing `≤` on `M.Plus` collapses
`M.hullPreorder`. -/
theorem hullPreorder_map_eq {NPlus : Type w} [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (f : M.Plus →ₗ[B.Plus] NPlus) (hf : ∀ x y : M.Plus, x ≤ y → f x = f y)
    {x y : M.Plus} (h : M.hullPreorder x y) : f x = f y := by
  change modulePreorderGen B (fun u v : M.Plus ↦ u ≤ v ∨ v ≤ u) x y at h
  induction h using modulePreorderGen_induction B with
  | of h₀ =>
    rcases h₀ with huv | hvu
    · exact hf _ _ huv
    · exact (hf _ _ hvu).symm
  | refl _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_left c _ ih => simp only [map_add, ih]
  | add_right c _ ih => simp only [map_add, ih]
  | smul_mono hb _ ih =>
    rw [map_smul, ih, ← map_smul]
    exact hf _ _ (M.smul_mono_left hb _)

/-- Universal lift of a `B.Plus`-linear map collapsing `≤` onto `M.hull.Plus →ₗ[B.Plus] NPlus`. -/
def hullLiftLinearMap {NPlus : Type w} [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (f : M.Plus →ₗ[B.Plus] NPlus) (hf : ∀ x y : M.Plus, x ≤ y → f x = f y) :
    M.hull.Plus →ₗ[B.Plus] NPlus :=
  M.hullPreorder.liftLinearMapEq f fun _ _ h ↦ M.hullPreorder_map_eq f hf h

/-- Evaluating `M.hullLiftLinearMap` on `M.hullMk m`. -/
@[simp, grind =]
theorem hullLiftLinearMap_hullMk {NPlus : Type w} [AddCommMonoid NPlus] [Module B.Plus NPlus]
    (f : M.Plus →ₗ[B.Plus] NPlus) (hf : ∀ x y : M.Plus, x ≤ y → f x = f y) (m : M.Plus) :
    M.hullLiftLinearMap f hf (M.hullMk m) = f m := rfl

end Quotient

end BlueprintModule

/-! ### 4. Standard Ordered Blue Modules (`toModule`, `pi`, `sigma`) -/

/-- Any ordered blueprint `B` viewed as a rank-1 free ordered blue $B$-module over itself. -/
def OrderedBlueprint.toModule (B : OrderedBlueprint.{u}) :
    BlueprintModule.{u, u} B where
  Plus := B.Plus
  smul_mono' := fun {_ _ _ _} hb hm ↦ mul_le_mul' hb hm
  bullet := B.bullet
  zero_mem_bullet' := B.zero_mem_bullet
  smul_mem_bullet' := fun hb hm ↦ B.mul_mem_bullet hb hm
  span_eq_top' := B.span_eq_top'

/-- Membership in `B.toModule.bullet`. -/
@[simp, grind =]
theorem OrderedBlueprint.mem_toModule_bullet_iff (B : OrderedBlueprint.{u}) (x : B.Plus) :
    x ∈ B.toModule.bullet ↔ x ∈ B.bullet :=
  Iff.rfl

/-- Any $B$-algebra `A` viewed as an ordered blue $B$-module via scalar restriction. -/
def BlueprintAlgebra.toModule (B : OrderedBlueprint.{u})
    (A : OrderedBlueprint.{v}) [B.IsComm] [BlueprintAlgebra B A] :
    BlueprintModule.{u, v} B where
  Plus := A.Plus
  smul_mono' := fun {_ _ _ _} hb hm ↦ BlueprintAlgebra.smul_mono B A hb hm
  bullet := A.bullet
  zero_mem_bullet' := A.zero_mem_bullet
  smul_mem_bullet' := fun hb hm ↦ BlueprintAlgebra.smul_mem_bullet B A hb hm
  span_eq_top' := A.span_eq_top'

/-- Membership in `(BlueprintAlgebra.toModule B A).bullet`. -/
@[simp, grind =]
theorem BlueprintAlgebra.mem_toModule_bullet_iff (B : OrderedBlueprint.{u})
    (A : OrderedBlueprint.{v}) [B.IsComm] [BlueprintAlgebra B A] (x : A.Plus) :
    x ∈ (BlueprintAlgebra.toModule B A).bullet ↔ x ∈ A.bullet :=
  Iff.rfl

namespace BlueprintModule

section Pi

variable {B : OrderedBlueprint.{u}} {ι : Type w} [Fintype ι] (M : ι → BlueprintModule.{u, v} B)

/-- Finite product $\prod_{i \in I} M_i$ of ordered blue $B$-modules with coordinatewise order and
product bullet set $\prod_{i \in I} M_i^\bullet$. -/
def pi : BlueprintModule.{u, max w v} B where
  Plus := Π i, (M i).Plus
  smul_mono' := fun {_ _ _ _} hb hm i ↦ (M i).smul_mono hb (Pi.le_def.mp hm i)
  bullet := {x : Π i, (M i).Plus | ∀ i, x i ∈ (M i).bullet}
  zero_mem_bullet' _ := (M _).zero_mem_bullet
  smul_mem_bullet' hb hm i := (M i).smul_mem_bullet hb (hm i)
  span_eq_top' := by
    classical
    rw [AddSubmonoid.eq_top_iff']
    intro x
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun i _ ↦ ?_
    have hsingle : ∀ m : (M i).Plus,
        m ∈ AddSubmonoid.closure (M i).bullet →
          Pi.single i m ∈ AddSubmonoid.closure {y : Π j, (M j).Plus | ∀ j, y j ∈ (M j).bullet} := by
      intro m hm
      induction hm using AddSubmonoid.closure_induction with
      | mem u hu =>
        refine AddSubmonoid.subset_closure fun j ↦ ?_
        by_cases hj : j = i
        · subst hj; simpa using hu
        · simp [hj]
      | zero => simp
      | add u v _ _ ihu ihv =>
        rw [Pi.single_add]
        exact add_mem ihu ihv
    exact hsingle (x i) (by rw [(M i).span_eq_top']; trivial)

/-- Membership in `(pi M).bullet`. -/
@[simp, grind =]
theorem mem_pi_bullet_iff (x : (pi M).Plus) :
    x ∈ (pi M).bullet ↔ ∀ i, x i ∈ (M i).bullet :=
  Iff.rfl

/-- Canonical projection `pi M → M i`. -/
def piProj (i : ι) : Hom (pi M) (M i) where
  toLinearMap := LinearMap.proj i
  monotone' _ _ h := h i
  map_mem_bullet' _ hm := hm i

/-- Evaluating `piProj M i`. -/
@[simp, grind =]
theorem piProj_apply (i : ι) (x : (pi M).Plus) : piProj M i x = x i := rfl

/-- Universal lift into `pi M` from a family of morphisms `N → M i`. -/
def piLift {N : BlueprintModule.{u, z} B} (f : ∀ i, Hom N (M i)) : Hom N (pi M) where
  toLinearMap := LinearMap.pi fun i ↦ (f i).toLinearMap
  monotone' _ _ h i := (f i).mono h
  map_mem_bullet' _ hn i := (f i).map_mem_bullet hn

/-- Evaluating `piLift M f`. -/
@[simp, grind =]
theorem piLift_apply {N : BlueprintModule.{u, z} B} (f : ∀ i, Hom N (M i))
    (n : N.Plus) (i : ι) :
    piLift M f n i = f i n := rfl

/-- Universal equivalence between families `∀ i, Hom N (M i)` and `Hom N (pi M)`. -/
def piLiftEquiv {N : BlueprintModule.{u, z} B} :
    (∀ i, Hom N (M i)) ≃ Hom N (pi M) where
  toFun := piLift M
  invFun g i := (piProj M i).comp g
  left_inv _ := funext fun _ ↦ Hom.ext fun _ ↦ rfl
  right_inv _ := Hom.ext fun _ ↦ funext fun _ ↦ rfl

/-- Canonical basis vector `e_i` of the free module `pi (fun _ : Fin n ↦ B.toModule)`. -/
def stdBasis (B : OrderedBlueprint.{u}) (n : ℕ) (i : Fin n) :
    (pi (fun _ : Fin n ↦ B.toModule)).Plus :=
  show Fin n → B.Plus from Pi.single i (1 : B.Plus)

/-- Each canonical basis vector `e_i` lies in `(B^n).bullet`. -/
theorem stdBasis_mem_bullet (B : OrderedBlueprint.{u}) (n : ℕ) (i : Fin n) :
    stdBasis B n i ∈ (pi (fun _ : Fin n ↦ B.toModule)).bullet := by
  intro j
  dsimp [stdBasis]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same]
    exact B.one_mem_bullet
  · rw [Pi.single_eq_of_ne hj]
    exact B.zero_mem_bullet

/-- Expanding any vector `v : Fin n → B.Plus` in the canonical basis `stdBasis B n`. -/
theorem eq_sum_smul_stdBasis (B : OrderedBlueprint.{u}) (n : ℕ) (v : Fin n → B.Plus) :
    v = ∑ i : Fin n, v i • (show Fin n → B.Plus from stdBasis B n i) := by
  change v = ∑ i : Fin n, v i • Pi.single i (1 : B.Plus)
  funext j
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

end Pi

section Sigma

variable {B : OrderedBlueprint.{u}} {ι : Type w} [DecidableEq ι]
  (M : ι → BlueprintModule.{u, v} B)

/-- Canonical `B.bullet`-equivariant map from `PointedWedge (fun i ↦ (M i).bullet)` into
`⨁ i, (M i).Plus`. -/
def wedgeSumMap : PointedWedge (fun i ↦ (M i).bullet) →[B.bullet] ⨁ i, (M i).Plus where
  toFun := PointedWedge.lift fun i ↦
    { toFun := fun m ↦ DirectSum.of (fun j ↦ (M j).Plus) i m.1
      map_zero' := (DirectSum.of (fun j ↦ (M j).Plus) i).map_zero }
  map_smul' b z := by
    induction z using PointedWedge.induction with
    | zero =>
      change _ = b.1 • (0 : ⨁ i, (M i).Plus)
      simp
    | mk_pt i m =>
      change DirectSum.of (fun j ↦ (M j).Plus) i (b.1 • m.1) =
        b.1 • DirectSum.of (fun j ↦ (M j).Plus) i m.1
      rw [← DirectSum.lof_eq_of B.Plus, ← DirectSum.lof_eq_of B.Plus, map_smul]

/-- Evaluating `wedgeSumMap` on `PointedWedge.mk i m`. -/
@[simp, grind =]
theorem wedgeSumMap_mk (i : ι) (m : (M i).bullet) :
    wedgeSumMap M (PointedWedge.mk i m) = DirectSum.of (fun j ↦ (M j).Plus) i m.1 := rfl

/-- `wedgeSumMap` preserves `0`. -/
@[simp]
theorem wedgeSumMap_zero : wedgeSumMap M 0 = 0 := rfl

/-- Injectivity of `wedgeSumMap`. -/
theorem wedgeSumMap_injective : Function.Injective (wedgeSumMap M) := by
  intro x y hxy
  induction x using PointedWedge.induction with
  | zero =>
    rw [wedgeSumMap_zero] at hxy
    induction y using PointedWedge.induction with
    | zero => rfl
    | mk_pt j n =>
      rw [wedgeSumMap_mk] at hxy
      have hn : n.1 = 0 := by
        simpa using congrArg (fun f : ⨁ k, (M k).Plus ↦ f j) hxy.symm
      rw [eq_comm, PointedWedge.mk_eq_zero_iff]
      exact Subtype.ext hn
  | mk_pt i m =>
    rw [wedgeSumMap_mk] at hxy
    induction y using PointedWedge.induction with
    | zero =>
      rw [wedgeSumMap_zero] at hxy
      have hm : m.1 = 0 := by
        simpa using congrArg (fun f : ⨁ k, (M k).Plus ↦ f i) hxy
      rw [PointedWedge.mk_eq_zero_iff]
      exact Subtype.ext hm
    | mk_pt j n =>
      rw [wedgeSumMap_mk] at hxy
      by_cases hm0 : m.1 = 0
      · have hn0 : n.1 = 0 := by
          have h0 : DirectSum.of (fun k ↦ (M k).Plus) i 0 =
              DirectSum.of (fun k ↦ (M k).Plus) j n.1 := by simpa [hm0] using hxy
          rw [map_zero] at h0
          simpa using congrArg (fun f : ⨁ k, (M k).Plus ↦ f j) h0.symm
        have hm' : m = 0 := Subtype.ext hm0
        have hn' : n = 0 := Subtype.ext hn0
        rw [hm', hn', PointedWedge.mk_zero, PointedWedge.mk_zero]
      · have hij : i = j := by
          by_contra hne
          have h0 := congrArg (fun f : ⨁ k, (M k).Plus ↦ f i) hxy
          rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne (h := hne)] at h0
          exact hm0 h0
        subst hij
        have hmn : m = n := Subtype.ext (DirectSum.of_injective i hxy)
        rw [hmn]

/-- Direct-sum coproduct $\bigoplus_{i \in I} M_i$ of ordered blue $B$-modules. -/
def sigma : BlueprintModule.{u, max w v} B where
  Plus := ⨁ i, (M i).Plus
  partialOrderPlus := inferInstanceAs (PartialOrder (Π₀ i, (M i).Plus))
  isOrderedAddMonoidPlus := inferInstanceAs (IsOrderedAddMonoid (Π₀ i, (M i).Plus))
  smul_mono' := fun {b₁ b₂ x y} hb hxy i ↦ by
    change b₁ • x i ≤ b₂ • y i
    exact (M i).smul_mono hb (DFinsupp.le_def.mp hxy i)
  bullet := Set.range (wedgeSumMap M)
  zero_mem_bullet' := ⟨0, rfl⟩
  smul_mem_bullet' := by
    rintro b _ hb ⟨w, rfl⟩
    exact ⟨(⟨b, hb⟩ : B.bullet) • w, map_smul (wedgeSumMap M) (⟨b, hb⟩ : B.bullet) w⟩
  span_eq_top' := by
    rw [AddSubmonoid.eq_top_iff']
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i m =>
      induction m using (M i).plus_induction with
      | zero => simp
      | mem u hu =>
        refine AddSubmonoid.subset_closure ⟨PointedWedge.mk i ⟨u, hu⟩, ?_⟩
        rfl
      | add u v ihu ihv =>
        rw [map_add]
        exact add_mem ihu ihv
    | add _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂

/-- Characterization of `(sigma M).bullet`: zero or pure summand generators `DirectSum.of _ i m`. -/
@[simp, grind =]
theorem mem_sigma_bullet_iff (x : (sigma M).Plus) :
    x ∈ (sigma M).bullet ↔
      x = 0 ∨ ∃ i : ι, ∃ m : (M i).Plus, m ∈ (M i).bullet ∧
        DirectSum.of (fun j ↦ (M j).Plus) i m = x := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using PointedWedge.induction with
    | zero => exact Or.inl rfl
    | mk_pt i m => exact Or.inr ⟨i, m.1, m.2, rfl⟩
  · rintro (rfl | ⟨i, m, hm, rfl⟩)
    · exact (sigma M).zero_mem_bullet
    · exact ⟨PointedWedge.mk i ⟨m, hm⟩, rfl⟩

/-- Coordinatewise characterization of `≤` on `sigma M`. -/
theorem sigma_le_iff (x y : (sigma M).Plus) :
    x ≤ y ↔ ∀ i, (show Π₀ j, (M j).Plus from x) i ≤ (show Π₀ j, (M j).Plus from y) i :=
  DFinsupp.le_def

/-- Canonical bijection `PointedWedge (fun i ↦ (M i).bullet) ≃ (sigma M).bullet`. -/
def sigmaBulletEquiv : PointedWedge (fun i ↦ (M i).bullet) ≃ (sigma M).bullet :=
  Equiv.ofBijective (fun w ↦ ⟨wedgeSumMap M w, ⟨w, rfl⟩⟩)
    ⟨fun _ _ h ↦ wedgeSumMap_injective M (congrArg Subtype.val h),
     fun ⟨_, w, rfl⟩ ↦ ⟨w, rfl⟩⟩

/-- `sigmaBulletEquiv` preserves `0`. -/
@[simp]
theorem sigmaBulletEquiv_zero : sigmaBulletEquiv M 0 = 0 := rfl

/-- `sigmaBulletEquiv` preserves scalar multiplication by `B.bullet`. -/
@[simp]
theorem sigmaBulletEquiv_smul (b : B.bullet) (w : PointedWedge (fun i ↦ (M i).bullet)) :
    sigmaBulletEquiv M (b • w) = b • sigmaBulletEquiv M w :=
  Subtype.ext (map_smul (wedgeSumMap M) b w)

/-- Canonical summand inclusion `M i → sigma M`. -/
def sigmaInl (i : ι) : Hom (M i) (sigma M) where
  toLinearMap := DirectSum.lof B.Plus ι (fun j ↦ (M j).Plus) i
  monotone' _ _ h j := by
    by_cases hj : j = i
    · subst hj
      change (DirectSum.lof B.Plus ι (fun k ↦ (M k).Plus) j _) j ≤
        (DirectSum.lof B.Plus ι (fun k ↦ (M k).Plus) j _) j
      simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      exact h
    · change (DirectSum.lof B.Plus ι (fun k ↦ (M k).Plus) i _) j ≤
        (DirectSum.lof B.Plus ι (fun k ↦ (M k).Plus) i _) j
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne (h := hj), DirectSum.of_eq_of_ne (h := hj)]
  map_mem_bullet' m hm := (mem_sigma_bullet_iff M _).mpr (Or.inr ⟨i, m, hm, rfl⟩)

/-- Evaluating `sigmaInl M i` at `m`. -/
@[simp, grind =]
theorem sigmaInl_apply (i : ι) (m : (M i).Plus) :
    sigmaInl M i m = DirectSum.of (fun j ↦ (M j).Plus) i m := rfl

/-- Universal lift out of `sigma M` from a family of morphisms `M i → N`. -/
def sigmaLift {N : BlueprintModule.{u, z} B} (f : ∀ i, Hom (M i) N) : Hom (sigma M) N where
  toLinearMap := DirectSum.toModule B.Plus ι N.Plus fun i ↦ (f i).toLinearMap
  monotone' x y hxy := by
    classical
    let x' : Π₀ i, (M i).Plus := x
    let y' : Π₀ i, (M i).Plus := y
    let s : Finset ι := x'.support ∪ y'.support
    have hx : x' = ∑ i ∈ s, DirectSum.of (fun j ↦ (M j).Plus) i (x' i) := by
      refine DFinsupp.ext fun j ↦ ?_
      rw [DirectSum.sum_apply]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ DirectSum.of_eq_of_ne _ _ _ hkj.symm)
          (fun hmem ↦ absurd hj hmem), DirectSum.of_eq_same]
      · have hxj : x' j = 0 := by
          by_contra hxne
          exact hj (Finset.mem_union_left _ (DFinsupp.mem_support_iff.mpr hxne))
        rw [Finset.sum_eq_zero (fun k hk ↦ by
          have hkj : k ≠ j := fun heq ↦ hj (heq ▸ hk)
          exact DirectSum.of_eq_of_ne _ _ _ hkj.symm), hxj]
    have hy : y' = ∑ i ∈ s, DirectSum.of (fun j ↦ (M j).Plus) i (y' i) := by
      refine DFinsupp.ext fun j ↦ ?_
      rw [DirectSum.sum_apply]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ DirectSum.of_eq_of_ne _ _ _ hkj.symm)
          (fun hmem ↦ absurd hj hmem), DirectSum.of_eq_same]
      · have hyj : y' j = 0 := by
          by_contra hyne
          exact hj (Finset.mem_union_right _ (DFinsupp.mem_support_iff.mpr hyne))
        rw [Finset.sum_eq_zero (fun k hk ↦ by
          have hkj : k ≠ j := fun heq ↦ hj (heq ▸ hk)
          exact DirectSum.of_eq_of_ne _ _ _ hkj.symm), hyj]
    change DirectSum.toModule B.Plus ι N.Plus (fun i ↦ (f i).toLinearMap) x' ≤
      DirectSum.toModule B.Plus ι N.Plus (fun i ↦ (f i).toLinearMap) y'
    rw [hx, hy, map_sum, map_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← DirectSum.lof_eq_of B.Plus, ← DirectSum.lof_eq_of B.Plus,
      DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact (f i).mono ((sigma_le_iff M x y).mp hxy i)
  map_mem_bullet' x hx := by
    rcases (mem_sigma_bullet_iff M x).mp hx with rfl | ⟨i, m, hm, rfl⟩
    · change DirectSum.toModule B.Plus ι N.Plus (fun j ↦ (f j).toLinearMap) 0 ∈ N.bullet
      rw [map_zero]
      exact N.zero_mem_bullet
    · change DirectSum.toModule B.Plus ι N.Plus (fun j ↦ (f j).toLinearMap)
        (DirectSum.of (fun j ↦ (M j).Plus) i m) ∈ N.bullet
      rw [← DirectSum.lof_eq_of B.Plus, DirectSum.toModule_lof]
      exact (f i).map_mem_bullet hm

/-- Evaluating `sigmaLift M f` on `DirectSum.of _ i m`. -/
@[simp, grind =]
theorem sigmaLift_of {N : BlueprintModule.{u, z} B} (f : ∀ i, Hom (M i) N)
    (i : ι) (m : (M i).Plus) :
    sigmaLift M f (DirectSum.of (fun j ↦ (M j).Plus) i m) = f i m := by
  change DirectSum.toModule B.Plus ι N.Plus (fun j ↦ (f j).toLinearMap)
    (DirectSum.lof B.Plus ι (fun j ↦ (M j).Plus) i m) = f i m
  rw [DirectSum.toModule_lof]
  rfl

/-- Evaluating `sigmaLift M f` on `sigmaInl M i m`. -/
theorem sigmaLift_sigmaInl {N : BlueprintModule.{u, z} B} (f : ∀ i, Hom (M i) N)
    (i : ι) (m : (M i).Plus) :
    sigmaLift M f (sigmaInl M i m) = f i m :=
  sigmaLift_of M f i m

/-- Uniqueness of morphisms out of `sigma M`. -/
@[ext]
theorem sigma_hom_ext {N : BlueprintModule.{u, z} B} {g₁ g₂ : Hom (sigma M) N}
    (h : ∀ i, g₁.comp (sigmaInl M i) = g₂.comp (sigmaInl M i)) : g₁ = g₂ :=
  Hom.ext fun x ↦ by
    suffices ∀ y : ⨁ i, (M i).Plus, g₁ y = g₂ y from this x
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact g₁.map_zero.trans g₂.map_zero.symm
    | of i m => exact DFunLike.congr_fun (h i) m
    | add a b ih₁ ih₂ =>
      exact (g₁.map_add a b).trans ((congrArg₂ (· + ·) ih₁ ih₂).trans (g₂.map_add a b).symm)

/-- Universal equivalence between families `∀ i, Hom (M i) N` and `Hom (sigma M) N`. -/
def sigmaLiftEquiv {N : BlueprintModule.{u, z} B} :
    (∀ i, Hom (M i) N) ≃ Hom (sigma M) N where
  toFun := sigmaLift M
  invFun g i := g.comp (sigmaInl M i)
  left_inv _ := funext fun i ↦ Hom.ext fun m ↦ by
    dsimp [Hom.comp_apply]
    exact sigmaLift_sigmaInl M _ i m
  right_inv _ := sigma_hom_ext M fun i ↦ Hom.ext fun m ↦ by
    dsimp [Hom.comp_apply]
    exact sigmaLift_sigmaInl M _ i m

end Sigma

end BlueprintModule

end Blueprint
