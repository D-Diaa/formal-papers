module

public import PaperLib.Algebra.Lie.Affgebra.AffineSpace
public import Mathlib.Algebra.Lie.Basic

import Mathlib.Tactic.Abel

/-!
# Lie Affgebras, Morphisms, and Tangent Lie Algebras

This module defines Lie affgebras (`LieAlgebra.LieAffgebra`), idempotent points
(`LieAlgebra.LieAffgebra.IsIdempotentPoint`), bundled homomorphisms and isomorphisms
(`LieAlgebra.LieAffgebraHom`, `LieAlgebra.LieAffgebraEquiv`), product Lie affgebras
(`LieAlgebra.LieAffgebra.instProd`), the tangent Lie algebra at an arbitrary basepoint
(`LieAlgebra.LieAffgebra.TangentLieAlgebra`), and basepoint-change Lie algebra isomorphisms
(`LieAlgebra.LieAffgebra.tangentTransLieEquiv`), under standard Lean axioms.

## Main declarations

- `LieAlgebra.LieAffgebra`, `LieAlgebra.LieAffgebra.affBracket`,
  `LieAlgebra.LieAffgebra.IsIdempotentPoint`, `LieAlgebra.LieAffgebra.leftBracketMap`,
  `LieAlgebra.LieAffgebra.rightBracketMap`, `LieAlgebra.LieAffgebra.diagBracketMap`,
  `LieAlgebra.LieAffgebra.instProd`: Lie affgebras, idempotent points, affineness of
  left/right/diagonal brackets, and componentwise product Lie affgebras.
- `LieAlgebra.LieAffgebraHom`, `LieAlgebra.LieAffgebraEquiv`: bundled Lie affgebra homomorphisms
  and isomorphisms.
- `LieAlgebra.LieAffgebra.TangentLieAlgebra`, `LieAlgebra.LieAffgebra.toTangent`,
  `LieAlgebra.LieAffgebra.ofTangent`, `LieAlgebra.LieAffgebra.ofTangent_lie`,
  `LieAlgebra.LieAffgebra.tangentTransLieEquiv`, `LieAlgebra.LieAffgebra.toRetract_affBracket_eq`,
  `LieAlgebra.LieAffgebra.tangent_struct_end_eq`: tangent Lie algebra $T_o \mathfrak{a}$,
  basepoint-change Lie algebra isomorphism, and coordinate bracket expansion in
  $T_o \mathfrak{a}$.
-/

@[expose] public section

open AbelianHeap PaperLib.AbelianHeap

namespace LieAlgebra

section LieAffgebras

/-- A **Lie affgebra** over a ring `k` is an `AbelianHeap.HeapAffineSpace k α` equipped with a
biaffine bracket `affBracket : α → α → α` satisfying affine antisymmetry and the homogeneous
affine Jacobi identity. -/
class LieAffgebra (k : Type*) (α : Type*) [Ring k] extends HeapAffineSpace k α where
  /-- The affine Lie bracket $\{x, y\}$. -/
  affBracket : α → α → α
  /-- Left additivity (heap preservation) of `affBracket`. -/
  affBracket_heapOp_left : ∀ x₁ x₂ x₃ y : α,
    affBracket (heapOp x₁ x₂ x₃) y =
      heapOp (affBracket x₁ y) (affBracket x₂ y) (affBracket x₃ y)
  /-- Right additivity (heap preservation) of `affBracket`. -/
  affBracket_heapOp_right : ∀ x y₁ y₂ y₃ : α,
    affBracket x (heapOp y₁ y₂ y₃) =
      heapOp (affBracket x y₁) (affBracket x y₂) (affBracket x y₃)
  /-- Left affine-action preservation of `affBracket`. -/
  affBracket_affAct_left : ∀ c : k, ∀ x₁ x₂ y : α,
    affBracket (HeapAffineSpace.affAct c x₁ x₂) y =
      HeapAffineSpace.affAct c (affBracket x₁ y) (affBracket x₂ y)
  /-- Right affine-action preservation of `affBracket`. -/
  affBracket_affAct_right : ∀ c : k, ∀ x y₁ y₂ : α,
    affBracket x (HeapAffineSpace.affAct c y₁ y₂) =
      HeapAffineSpace.affAct c (affBracket x y₁) (affBracket x y₂)
  /-- Affine antisymmetry: $\langle \{x, y\}, \{x, x\}, \{y, x\} \rangle = \{y, y\}$. -/
  affBracket_antisymm : ∀ x y : α,
    heapOp (affBracket x y) (affBracket x x) (affBracket y x) = affBracket y y
  /-- Homogeneous affine Jacobi identity:
  $\langle \{x,\{y,z\}\}, \{x,\{x,x\}\}, \{y,\{z,x\}\}, \{y,\{y,y\}\}, \{z,\{x,y\}\} \rangle =
  \{z,\{z,z\}\}$. -/
  affBracket_jacobi : ∀ x y z : α,
    heapOp
      (heapOp (affBracket x (affBracket y z)) (affBracket x (affBracket x x))
        (affBracket y (affBracket z x)))
      (affBracket y (affBracket y y))
      (affBracket z (affBracket x y)) =
    affBracket z (affBracket z z)

namespace LieAffgebra

section Basic
variable {k α : Type*} [Ring k] [LieAffgebra k α]

/-- An element $e \in \mathfrak{a}$ is an **idempotent point** if $\{e, e\} = e$. -/
def IsIdempotentPoint (e : α) : Prop := affBracket (k := k) e e = e

/-- Definitional unfolding for `LieAlgebra.LieAffgebra.IsIdempotentPoint`. -/
theorem isIdempotentPoint_def (e : α) :
    IsIdempotentPoint (k := k) e = (affBracket (k := k) e e = e) := rfl

@[simp, grind =]
theorem isIdempotentPoint_iff {e : α} :
    IsIdempotentPoint (k := k) e ↔ affBracket (k := k) e e = e := Iff.rfl

/-- Left curried bracket `y ↦ {x, y}` as a `HeapAffineMap`. -/
def leftBracketMap (x : α) : HeapAffineMap k α α where
  toFun := affBracket (k := k) x
  map_heapOp' := affBracket_heapOp_right x
  map_affAct' := fun c ↦ affBracket_affAct_right (k := k) c x

@[simp, grind =]
theorem leftBracketMap_apply (x y : α) :
    leftBracketMap (k := k) x y = affBracket (k := k) x y := rfl

/-- Right curried bracket `x ↦ {x, y}` as a `HeapAffineMap`. -/
def rightBracketMap (y : α) : HeapAffineMap k α α where
  toFun x := affBracket (k := k) x y
  map_heapOp' _ _ _ := affBracket_heapOp_left _ _ _ y
  map_affAct' c _ _ := affBracket_affAct_left (k := k) c _ _ y

@[simp, grind =]
theorem rightBracketMap_apply (x y : α) :
    rightBracketMap (k := k) y x = affBracket (k := k) x y := rfl

private theorem retract_affBracket_antisymm (o u v : α) :
    toRetract o (affBracket (k := k) u v) + toRetract o (affBracket (k := k) v u) =
      toRetract o (affBracket (k := k) u u) + toRetract o (affBracket (k := k) v v) := by
  have h := congrArg (toRetract o) (affBracket_antisymm (k := k) u v)
  rw [toRetract_heapOp] at h
  calc toRetract o (affBracket (k := k) u v) + toRetract o (affBracket (k := k) v u)
      = (toRetract o (affBracket (k := k) u v) - toRetract o (affBracket (k := k) u u) +
          toRetract o (affBracket (k := k) v u)) + toRetract o (affBracket (k := k) u u) := by abel
    _ = toRetract o (affBracket (k := k) v v) + toRetract o (affBracket (k := k) u u) := by rw [h]
    _ = toRetract o (affBracket (k := k) u u) + toRetract o (affBracket (k := k) v v) :=
        add_comm _ _

/-- Diagonal map $x \mapsto \{x, x\}$ on a Lie affgebra is a `HeapAffineMap`. -/
def diagBracketMap : HeapAffineMap k α α where
  toFun x := affBracket (k := k) x x
  map_heapOp' x y z := by
    apply (toRetract x).injective
    rw [affBracket_heapOp_left, affBracket_heapOp_right, affBracket_heapOp_right,
      affBracket_heapOp_right]
    simp only [toRetract_heapOp]
    have hxy := retract_affBracket_antisymm (k := k) x x y
    have hyz := retract_affBracket_antisymm (k := k) x y z
    have hxz := retract_affBracket_antisymm (k := k) x x z
    let xx := toRetract x (affBracket (k := k) x x)
    let xy := toRetract x (affBracket (k := k) x y)
    let xz := toRetract x (affBracket (k := k) x z)
    let yx := toRetract x (affBracket (k := k) y x)
    let yy := toRetract x (affBracket (k := k) y y)
    let yz := toRetract x (affBracket (k := k) y z)
    let zx := toRetract x (affBracket (k := k) z x)
    let zy := toRetract x (affBracket (k := k) z y)
    let zz := toRetract x (affBracket (k := k) z z)
    change (xx - xy + xz) - (yx - yy + yz) + (zx - zy + zz) = xx - yy + zz
    have h1 : xy + yx = xx + yy := hxy
    have h2 : yz + zy = yy + zz := hyz
    have h3 : xz + zx = xx + zz := hxz
    calc (xx - xy + xz) - (yx - yy + yz) + (zx - zy + zz)
        = xx + yy + zz - (xy + yx) + (xz + zx) - (yz + zy) := by abel
      _ = xx + yy + zz - (xx + yy) + (xx + zz) - (yy + zz) := by rw [h1, h3, h2]
      _ = xx - yy + zz := by abel
  map_affAct' c x y := by
    apply (toRetract x).injective
    rw [affBracket_affAct_left, affBracket_affAct_right, affBracket_affAct_right]
    simp only [HeapAffineSpace.toRetract_affAct_general]
    have hxy := retract_affBracket_antisymm (k := k) x x y
    let xx := toRetract x (affBracket (k := k) x x)
    let xy := toRetract x (affBracket (k := k) x y)
    let yx := toRetract x (affBracket (k := k) y x)
    let yy := toRetract x (affBracket (k := k) y y)
    change (1 - c) • ((1 - c) • xx + c • xy) + c • ((1 - c) • yx + c • yy) =
      (1 - c) • xx + c • yy
    have h1 : (1 - c) * (1 - c) = 1 - c - c + c * c := by
      rw [sub_mul, one_mul, mul_sub, mul_one, sub_sub]
      abel
    have h2 : (1 - c) * c = c - c * c := by rw [sub_mul, one_mul]
    have h3 : c * (1 - c) = c - c * c := by rw [mul_sub, mul_one]
    calc (1 - c) • ((1 - c) • xx + c • xy) + c • ((1 - c) • yx + c • yy)
        = ((1 - c) * (1 - c)) • xx + ((1 - c) * c) • xy +
            ((c * (1 - c)) • yx + (c * c) • yy) := by
          simp only [smul_add, smul_smul]
      _ = (xx - c • xx - c • xx + (c * c) • xx) + (c • xy - (c * c) • xy) +
            ((c • yx - (c * c) • yx) + (c * c) • yy) := by
          rw [h1, h2, h3]
          simp only [add_smul, sub_smul, one_smul]
      _ = xx - c • xx - c • xx + (c * c) • xx + (c * c) • yy +
            (c • (xy + yx) - (c * c) • (xy + yx)) := by
          simp only [smul_add]
          abel
      _ = xx - c • xx - c • xx + (c * c) • xx + (c * c) • yy +
            (c • (xx + yy) - (c * c) • (xx + yy)) := by rw [hxy]
      _ = (1 - c) • xx + c • yy := by
          simp only [smul_add, sub_smul, one_smul]
          abel

@[simp, grind =]
theorem diagBracketMap_apply (x : α) :
    diagBracketMap (k := k) x = affBracket (k := k) x x := rfl

/-- Product `LieAffgebra` structure on `α × β` with componentwise bracket. -/
instance instProd {β : Type*} [LieAffgebra k β] : LieAffgebra k (α × β) where
  affBracket x y := (affBracket (k := k) x.1 y.1, affBracket (k := k) x.2 y.2)
  affBracket_heapOp_left _ _ _ _ :=
    Prod.ext (affBracket_heapOp_left _ _ _ _) (affBracket_heapOp_left _ _ _ _)
  affBracket_heapOp_right _ _ _ _ :=
    Prod.ext (affBracket_heapOp_right _ _ _ _) (affBracket_heapOp_right _ _ _ _)
  affBracket_affAct_left _ _ _ _ :=
    Prod.ext (affBracket_affAct_left _ _ _ _) (affBracket_affAct_left _ _ _ _)
  affBracket_affAct_right _ _ _ _ :=
    Prod.ext (affBracket_affAct_right _ _ _ _) (affBracket_affAct_right _ _ _ _)
  affBracket_antisymm _ _ := Prod.ext (affBracket_antisymm _ _) (affBracket_antisymm _ _)
  affBracket_jacobi _ _ _ := Prod.ext (affBracket_jacobi _ _ _) (affBracket_jacobi _ _ _)

@[simp, grind =]
theorem prod_affBracket {β : Type*} [LieAffgebra k β] (x y : α × β) :
    affBracket (k := k) x y = (affBracket (k := k) x.1 y.1, affBracket (k := k) x.2 y.2) := rfl

end Basic

end LieAffgebra

/-- A bundled **homomorphism of Lie affgebras** is a `HeapAffineMap` preserving `affBracket`. -/
@[ext]
structure LieAffgebraHom (k α β : Type*) [Ring k] [LieAffgebra k α]
    [LieAffgebra k β] extends HeapAffineMap k α β where
  /-- Preservation of the affine Lie bracket. -/
  map_affBracket' : ∀ x y : α,
    toHeapAffineMap (LieAffgebra.affBracket (k := k) x y) =
      LieAffgebra.affBracket (k := k) (toHeapAffineMap x) (toHeapAffineMap y)

namespace LieAffgebraHom

variable {k α β γ : Type*} [Ring k] [LieAffgebra k α] [LieAffgebra k β] [LieAffgebra k γ]

/-- Coercion of a `LieAffgebraHom` to a function. -/
instance instFunLike : FunLike (LieAffgebraHom k α β) α β where
  coe f := f.toHeapAffineMap
  coe_injective f g h := by
    cases f; cases g; simp only [mk.injEq]; exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_toHeapAffineMap (f : LieAffgebraHom k α β) : ⇑f.toHeapAffineMap = f := rfl

@[simp, grind =]
theorem map_heapOp (f : LieAffgebraHom k α β) (x y z : α) :
    f (heapOp x y z) = heapOp (f x) (f y) (f z) := f.toHeapAffineMap.map_heapOp x y z

@[simp, grind =]
theorem map_affAct (f : LieAffgebraHom k α β) (c : k) (x y : α) :
    f (HeapAffineSpace.affAct c x y) = HeapAffineSpace.affAct c (f x) (f y) :=
  f.toHeapAffineMap.map_affAct c x y

@[simp, grind =]
theorem map_affBracket (f : LieAffgebraHom k α β) (x y : α) :
    f (LieAffgebra.affBracket (k := k) x y) = LieAffgebra.affBracket (k := k) (f x) (f y) :=
  f.map_affBracket' x y

variable (k α) in
/-- Identity homomorphism of a Lie affgebra. -/
def id : LieAffgebraHom k α α := ⟨HeapAffineMap.id k α, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem id_apply (x : α) : LieAffgebraHom.id k α x = x := rfl

/-- Composition of Lie affgebra homomorphisms. -/
def comp (g : LieAffgebraHom k β γ) (f : LieAffgebraHom k α β) : LieAffgebraHom k α γ where
  toHeapAffineMap := g.toHeapAffineMap.comp f.toHeapAffineMap
  map_affBracket' x y := by
    change g (f (LieAffgebra.affBracket (k := k) x y)) =
      LieAffgebra.affBracket (k := k) (g (f x)) (g (f y))
    rw [f.map_affBracket, g.map_affBracket]

@[simp, grind =]
theorem comp_apply (g : LieAffgebraHom k β γ) (f : LieAffgebraHom k α β) (x : α) :
    g.comp f x = g (f x) := rfl

@[simp, grind =]
theorem comp_id (f : LieAffgebraHom k α β) : f.comp (LieAffgebraHom.id k α) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =]
theorem id_comp (f : LieAffgebraHom k α β) : (LieAffgebraHom.id k β).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

end LieAffgebraHom

/-- A bundled **isomorphism of Lie affgebras**. -/
@[ext]
structure LieAffgebraEquiv (k α β : Type*) [Ring k] [LieAffgebra k α]
    [LieAffgebra k β] extends HeapAffineEquiv k α β where
  /-- Preservation of the affine Lie bracket. -/
  map_affBracket' : ∀ x y : α,
    toHeapAffineEquiv (LieAffgebra.affBracket (k := k) x y) =
      LieAffgebra.affBracket (k := k) (toHeapAffineEquiv x) (toHeapAffineEquiv y)

namespace LieAffgebraEquiv

variable {k α β : Type*} [Ring k] [LieAffgebra k α] [LieAffgebra k β]

/-- Coercion to `LieAffgebraHom`. -/
def toLieAffgebraHom (e : LieAffgebraEquiv k α β) : LieAffgebraHom k α β :=
  ⟨e.toHeapAffineEquiv.toHeapAffineMap, e.map_affBracket'⟩

/-- Equivalence-like coercion for `LieAffgebraEquiv`. -/
instance instEquivLike : EquivLike (LieAffgebraEquiv k α β) α β where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; simp only [mk.injEq]; exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_toHeapAffineEquiv (e : LieAffgebraEquiv k α β) : ⇑e.toHeapAffineEquiv = e := rfl

@[simp, grind =]
theorem coe_toLieAffgebraHom (e : LieAffgebraEquiv k α β) : ⇑e.toLieAffgebraHom = e := rfl

@[simp, grind =]
theorem map_heapOp (e : LieAffgebraEquiv k α β) (x y z : α) :
    e (heapOp x y z) = heapOp (e x) (e y) (e z) := e.toHeapAffineEquiv.map_heapOp x y z

@[simp, grind =]
theorem map_affAct (e : LieAffgebraEquiv k α β) (c : k) (x y : α) :
    e (HeapAffineSpace.affAct c x y) = HeapAffineSpace.affAct c (e x) (e y) :=
  e.toHeapAffineEquiv.map_affAct c x y

@[simp, grind =]
theorem map_affBracket (e : LieAffgebraEquiv k α β) (x y : α) :
    e (LieAffgebra.affBracket (k := k) x y) = LieAffgebra.affBracket (k := k) (e x) (e y) :=
  e.map_affBracket' x y

variable (k α) in
/-- Identity Lie affgebra automorphism. -/
def refl : LieAffgebraEquiv k α α :=
  ⟨HeapAffineEquiv.refl k α, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem refl_apply (x : α) : refl k α x = x := rfl

/-- Inverse Lie affgebra isomorphism. -/
def symm (e : LieAffgebraEquiv k α β) : LieAffgebraEquiv k β α where
  toHeapAffineEquiv := e.toHeapAffineEquiv.symm
  map_affBracket' x y := e.toHeapAffineEquiv.toEquiv.injective (by
    change e.toHeapAffineEquiv (e.toHeapAffineEquiv.symm (LieAffgebra.affBracket (k := k) x y)) =
      e.toHeapAffineEquiv (LieAffgebra.affBracket (k := k)
        (e.toHeapAffineEquiv.symm x) (e.toHeapAffineEquiv.symm y))
    rw [e.map_affBracket', e.toHeapAffineEquiv.apply_symm_apply,
      e.toHeapAffineEquiv.apply_symm_apply, e.toHeapAffineEquiv.apply_symm_apply])

@[simp, grind =]
theorem apply_symm_apply (e : LieAffgebraEquiv k α β) (y : β) : e (e.symm y) = y :=
  e.toHeapAffineEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : LieAffgebraEquiv k α β) (x : α) : e.symm (e x) = x :=
  e.toHeapAffineEquiv.symm_apply_apply x

/-- Composition of Lie affgebra isomorphisms. -/
def trans {γ : Type*} [LieAffgebra k γ] (e₁ : LieAffgebraEquiv k α β)
    (e₂ : LieAffgebraEquiv k β γ) : LieAffgebraEquiv k α γ where
  toHeapAffineEquiv := e₁.toHeapAffineEquiv.trans e₂.toHeapAffineEquiv
  map_affBracket' x y := by
    change e₂ (e₁ (LieAffgebra.affBracket (k := k) x y)) =
      LieAffgebra.affBracket (k := k) (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_affBracket, e₂.map_affBracket]

@[simp, grind =]
theorem trans_apply {γ : Type*} [LieAffgebra k γ] (e₁ : LieAffgebraEquiv k α β)
    (e₂ : LieAffgebraEquiv k β γ) (x : α) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end LieAffgebraEquiv

end LieAffgebras

section TangentLieAlgebras

namespace LieAffgebra

/-- Type synonym for the **tangent Lie algebra** $T_o \mathfrak{a}$ of a Lie affgebra
`α` at a basepoint `o : α`. -/
def TangentLieAlgebra (_k : Type*) {α : Type*} (o : α) : Type _ := Retract o

section TangentBase
variable (k : Type*) {α : Type*}

/-- Equivalence between `Retract o` and `TangentLieAlgebra k o`. -/
@[implicit_reducible]
def toTangent (o : α) : Retract o ≃ TangentLieAlgebra k o := Equiv.refl _

/-- Equivalence between `TangentLieAlgebra k o` and `Retract o`. -/
@[implicit_reducible]
def ofTangent (o : α) : TangentLieAlgebra k o ≃ Retract o := Equiv.refl _

@[simp, grind =]
theorem ofTangent_toTangent (o : α) (x : Retract o) :
    ofTangent k o (toTangent k o x) = x := rfl

@[simp, grind =]
theorem toTangent_ofTangent (o : α) (x : TangentLieAlgebra k o) :
    toTangent k o (ofTangent k o x) = x := rfl

end TangentBase

@[ext]
theorem TangentLieAlgebra.ext {k α : Type*} {o : α} {x y : TangentLieAlgebra k o}
    (h : ofTangent k o x = ofTangent k o y) : x = y := h

section Tangent
variable (k : Type*) {α : Type*} [CommRing k] [LieAffgebra k α]

/-- Additive abelian group structure on `TangentLieAlgebra k o` inherited from `Retract o`. -/
instance TangentLieAlgebra.instAddCommGroup (o : α) : AddCommGroup (TangentLieAlgebra k o) :=
  inferInstanceAs (AddCommGroup (Retract o))

/-- `k`-module structure on `TangentLieAlgebra k o` inherited from `Retract o`. -/
instance TangentLieAlgebra.instModule (o : α) : Module k (TangentLieAlgebra k o) :=
  inferInstanceAs (Module k (Retract o))

@[simp, grind =]
theorem ofTangent_zero (o : α) : ofTangent k o 0 = 0 := rfl

@[simp, grind =]
theorem ofTangent_add (o : α) (x y : TangentLieAlgebra k o) :
    ofTangent k o (x + y) = ofTangent k o x + ofTangent k o y := rfl

@[simp, grind =]
theorem ofTangent_sub (o : α) (x y : TangentLieAlgebra k o) :
    ofTangent k o (x - y) = ofTangent k o x - ofTangent k o y := rfl

@[simp, grind =]
theorem ofTangent_neg (o : α) (x : TangentLieAlgebra k o) :
    ofTangent k o (-x) = -ofTangent k o x := rfl

@[simp, grind =]
theorem ofTangent_smul (o : α) (c : k) (x : TangentLieAlgebra k o) :
    ofTangent k o (c • x) = c • ofTangent k o x := rfl

/-- Raw tangent bracket on `Retract o`: `[x, y]_o = {x, y} - {x, o} + {o, o} - {o, y}`. -/
private def rawBracket (o : α) (x y : Retract o) : Retract o :=
  toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o y)) -
    toRetract o (affBracket (k := k) (ofRetract o x) o) +
    toRetract o (affBracket (k := k) o o) -
    toRetract o (affBracket (k := k) o (ofRetract o y))

private theorem rawBracket_add_left (o : α) (x₁ x₂ y : Retract o) :
    rawBracket k o (x₁ + x₂) y = rawBracket k o x₁ y + rawBracket k o x₂ y := by
  simp only [rawBracket, ofRetract_add, affBracket_heapOp_left, toRetract_heapOp]
  abel

private theorem rawBracket_add_right (o : α) (x y₁ y₂ : Retract o) :
    rawBracket k o x (y₁ + y₂) = rawBracket k o x y₁ + rawBracket k o x y₂ := by
  simp only [rawBracket, ofRetract_add, affBracket_heapOp_right, toRetract_heapOp]
  abel

private theorem rawBracket_smul_right (o : α) (c : k) (x y : Retract o) :
    rawBracket k o x (c • y) = c • rawBracket k o x y := by
  simp only [rawBracket, HeapAffineSpace.ofRetract_smul, affBracket_affAct_right,
    HeapAffineSpace.toRetract_affAct_general, smul_add, smul_sub, sub_smul, one_smul]
  abel

private theorem rawBracket_zero_left (o : α) (y : Retract o) :
    rawBracket k o 0 y = 0 := by
  simp only [rawBracket, ofRetract_zero]
  abel

private theorem rawBracket_zero_right (o : α) (x : Retract o) :
    rawBracket k o x 0 = 0 := by
  simp only [rawBracket, ofRetract_zero]
  abel

private theorem rawBracket_self (o : α) (x : Retract o) :
    rawBracket k o x x = 0 := by
  simp only [rawBracket]
  have h := retract_affBracket_antisymm (k := k) o (ofRetract o x) o
  calc toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x)) -
        toRetract o (affBracket (k := k) (ofRetract o x) o) +
        toRetract o (affBracket (k := k) o o) -
        toRetract o (affBracket (k := k) o (ofRetract o x))
      = (toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x)) +
          toRetract o (affBracket (k := k) o o)) -
        (toRetract o (affBracket (k := k) (ofRetract o x) o) +
          toRetract o (affBracket (k := k) o (ofRetract o x))) := by abel
    _ = 0 := by rw [h, sub_self]

/-- Coordinate endomorphism `κ_o(x) = {x, x} - {o, o}` on `Retract o`. -/
private def rawKappa (o : α) : Retract o →ₗ[k] Retract o where
  toFun x := toRetract o (diagBracketMap (k := k) (ofRetract o x)) -
    toRetract o (affBracket (k := k) o o)
  map_add' x y := by
    simp only [ofRetract_add, diagBracketMap.map_heapOp, toRetract_heapOp,
      diagBracketMap_apply]
    abel
  map_smul' c x := by
    simp only [HeapAffineSpace.ofRetract_smul, diagBracketMap.map_affAct,
      HeapAffineSpace.toRetract_affAct_general, diagBracketMap_apply, smul_sub, sub_smul,
      one_smul, RingHom.id_apply]
    abel

/-- Coordinate endomorphism `λ_o(x) = {o, x} - {o, o}` on `Retract o`. -/
private def rawLambda (o : α) : Retract o →ₗ[k] Retract o where
  toFun x := toRetract o (affBracket (k := k) o (ofRetract o x)) -
    toRetract o (affBracket (k := k) o o)
  map_add' x y := by
    simp only [ofRetract_add, affBracket_heapOp_right, toRetract_heapOp]
    abel
  map_smul' c x := by
    simp only [HeapAffineSpace.ofRetract_smul, affBracket_affAct_right,
      HeapAffineSpace.toRetract_affAct_general, smul_sub, sub_smul, one_smul, RingHom.id_apply]
    abel

private theorem rawKappa_apply (o : α) (x : Retract o) :
    rawKappa k o x = toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x)) -
      toRetract o (affBracket (k := k) o o) := rfl

private theorem rawLambda_apply (o : α) (x : Retract o) :
    rawLambda k o x = toRetract o (affBracket (k := k) o (ofRetract o x)) -
      toRetract o (affBracket (k := k) o o) := rfl

private theorem affBracket_eq_raw (o : α) (x y : Retract o) :
    toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o y)) =
      rawBracket k o x y + rawKappa k o x + rawLambda k o (y - x) +
        toRetract o (affBracket (k := k) o o) := by
  have h := retract_affBracket_antisymm (k := k) o (ofRetract o x) o
  have h' : toRetract o (affBracket (k := k) (ofRetract o x) o) -
      toRetract o (affBracket (k := k) o o) =
      rawKappa k o x - rawLambda k o x := by
    rw [rawKappa_apply, rawLambda_apply]
    calc toRetract o (affBracket (k := k) (ofRetract o x) o) -
          toRetract o (affBracket (k := k) o o)
        = (toRetract o (affBracket (k := k) (ofRetract o x) o) +
            toRetract o (affBracket (k := k) o (ofRetract o x))) -
          toRetract o (affBracket (k := k) o o) -
          toRetract o (affBracket (k := k) o (ofRetract o x)) := by abel
      _ = (toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x)) +
            toRetract o (affBracket (k := k) o o)) -
          toRetract o (affBracket (k := k) o o) -
          toRetract o (affBracket (k := k) o (ofRetract o x)) := by rw [h]
      _ = (toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x)) -
            toRetract o (affBracket (k := k) o o)) -
          (toRetract o (affBracket (k := k) o (ofRetract o x)) -
            toRetract o (affBracket (k := k) o o)) := by abel
  rw [map_sub]
  calc toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o y))
      = rawBracket k o x y +
          (toRetract o (affBracket (k := k) (ofRetract o x) o) -
            toRetract o (affBracket (k := k) o o)) +
          (toRetract o (affBracket (k := k) o (ofRetract o y)) -
            toRetract o (affBracket (k := k) o o)) +
          toRetract o (affBracket (k := k) o o) := by
        simp only [rawBracket]; abel
    _ = rawBracket k o x y + (rawKappa k o x - rawLambda k o x) +
          (toRetract o (affBracket (k := k) o (ofRetract o y)) -
            toRetract o (affBracket (k := k) o o)) +
          toRetract o (affBracket (k := k) o o) := by rw [h']
    _ = rawBracket k o x y + rawKappa k o x +
          (rawLambda k o y - rawLambda k o x) +
          toRetract o (affBracket (k := k) o o) := by
        rw [rawLambda_apply, rawLambda_apply]; abel

private theorem affBracket_diff_diag (o : α) (x y z : Retract o) :
    toRetract o (affBracket (k := k) (ofRetract o x)
      (affBracket (k := k) (ofRetract o y) (ofRetract o z))) -
    toRetract o (affBracket (k := k) (ofRetract o x)
      (affBracket (k := k) (ofRetract o x) (ofRetract o x))) =
      rawBracket k o x (rawBracket k o y z + rawKappa k o (y - x) + rawLambda k o (z - y)) +
        rawLambda k o (rawBracket k o y z + rawKappa k o (y - x) + rawLambda k o (z - y)) := by
  let u := toRetract o (affBracket (k := k) (ofRetract o y) (ofRetract o z))
  let v := toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x))
  have hu : ofRetract o u = affBracket (k := k) (ofRetract o y) (ofRetract o z) :=
    ofRetract_toRetract o _
  have hv : ofRetract o v = affBracket (k := k) (ofRetract o x) (ofRetract o x) :=
    ofRetract_toRetract o _
  have hdiff : u - v = rawBracket k o y z + rawKappa k o (y - x) + rawLambda k o (z - y) := by
    dsimp [u, v]
    rw [affBracket_eq_raw k o y z, affBracket_eq_raw k o x x, rawBracket_self, sub_self,
      map_zero, add_zero, zero_add, map_sub, map_sub]
    abel
  rw [← hdiff, ← hu, ← hv, affBracket_eq_raw k o x u, affBracket_eq_raw k o x v]
  have hr : u - x - (v - x) = u - v := by abel
  have hr' : rawBracket k o x u - rawBracket k o x v = rawBracket k o x (u - v) := by
    calc rawBracket k o x u - rawBracket k o x v
        = rawBracket k o x ((u - v) + v) - rawBracket k o x v := by rw [sub_add_cancel]
      _ = rawBracket k o x (u - v) := by rw [rawBracket_add_right, add_sub_cancel_right]
  have hlam : rawLambda k o (u - x) - rawLambda k o (v - x) = rawLambda k o (u - v) := by
    rw [← map_sub, hr]
  calc rawBracket k o x u + rawKappa k o x + rawLambda k o (u - x) +
        toRetract o (affBracket (k := k) o o) -
      (rawBracket k o x v + rawKappa k o x + rawLambda k o (v - x) +
        toRetract o (affBracket (k := k) o o))
      = (rawBracket k o x u - rawBracket k o x v) +
          (rawLambda k o (u - x) - rawLambda k o (v - x)) := by abel
    _ = rawBracket k o x (u - v) + rawLambda k o (u - v) := by rw [hr', hlam]

private theorem rawBracket_sub_right (o : α) (x y z : Retract o) :
    rawBracket k o x (y - z) = rawBracket k o x y - rawBracket k o x z := by
  rw [sub_eq_add_neg, rawBracket_add_right, ← neg_one_smul k, rawBracket_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

private theorem raw_jacobi_sum (o : α) (x y z : Retract o) :
    (rawBracket k o x (rawBracket k o y z) +
      rawBracket k o y (rawBracket k o z x) +
      rawBracket k o z (rawBracket k o x y)) +
    (rawBracket k o x (rawKappa k o (y - x) + rawLambda k o (z - y)) +
      rawBracket k o y (rawKappa k o (z - y) + rawLambda k o (x - z)) +
      rawBracket k o z (rawKappa k o (x - z) + rawLambda k o (y - x)) +
      rawLambda k o (rawBracket k o y z + rawBracket k o z x + rawBracket k o x y)) = 0 := by
  have hj := congrArg (toRetract o) (affBracket_jacobi (k := k) (ofRetract o x) (ofRetract o y)
    (ofRetract o z))
  simp only [toRetract_heapOp] at hj
  have hsum : (toRetract o (affBracket (k := k) (ofRetract o x)
      (affBracket (k := k) (ofRetract o y) (ofRetract o z))) -
    toRetract o (affBracket (k := k) (ofRetract o x)
      (affBracket (k := k) (ofRetract o x) (ofRetract o x)))) +
    (toRetract o (affBracket (k := k) (ofRetract o y)
      (affBracket (k := k) (ofRetract o z) (ofRetract o x))) -
    toRetract o (affBracket (k := k) (ofRetract o y)
      (affBracket (k := k) (ofRetract o y) (ofRetract o y)))) +
    (toRetract o (affBracket (k := k) (ofRetract o z)
      (affBracket (k := k) (ofRetract o x) (ofRetract o y))) -
    toRetract o (affBracket (k := k) (ofRetract o z)
      (affBracket (k := k) (ofRetract o z) (ofRetract o z)))) = 0 := by
    calc _ = (toRetract o (affBracket (k := k) (ofRetract o x)
              (affBracket (k := k) (ofRetract o y) (ofRetract o z))) -
            toRetract o (affBracket (k := k) (ofRetract o x)
              (affBracket (k := k) (ofRetract o x) (ofRetract o x))) +
            toRetract o (affBracket (k := k) (ofRetract o y)
              (affBracket (k := k) (ofRetract o z) (ofRetract o x))) -
            toRetract o (affBracket (k := k) (ofRetract o y)
              (affBracket (k := k) (ofRetract o y) (ofRetract o y))) +
            toRetract o (affBracket (k := k) (ofRetract o z)
              (affBracket (k := k) (ofRetract o x) (ofRetract o y)))) -
            toRetract o (affBracket (k := k) (ofRetract o z)
              (affBracket (k := k) (ofRetract o z) (ofRetract o z))) := by abel
      _ = 0 := by rw [hj, sub_self]
  rw [affBracket_diff_diag k o x y z, affBracket_diff_diag k o y z x,
    affBracket_diff_diag k o z x y] at hsum
  simp only [rawBracket_add_right, map_add] at hsum ⊢
  have hlk1 : rawLambda k o (rawKappa k o (y - x)) + rawLambda k o (rawKappa k o (z - y)) +
      rawLambda k o (rawKappa k o (x - z)) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add]
    have h0 : y - x + (z - y) + (x - z) = 0 := by abel
    rw [h0, map_zero, map_zero]
  have hll1 : rawLambda k o (rawLambda k o (z - y)) + rawLambda k o (rawLambda k o (x - z)) +
      rawLambda k o (rawLambda k o (y - x)) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add]
    have h0 : z - y + (x - z) + (y - x) = 0 := by abel
    rw [h0, map_zero, map_zero]
  calc _ = ((rawBracket k o x (rawBracket k o y z) + rawBracket k o x (rawKappa k o (y - x)) +
            rawBracket k o x (rawLambda k o (z - y)) +
          (rawLambda k o (rawBracket k o y z) + rawLambda k o (rawKappa k o (y - x)) +
            rawLambda k o (rawLambda k o (z - y)))) +
          (rawBracket k o y (rawBracket k o z x) + rawBracket k o y (rawKappa k o (z - y)) +
            rawBracket k o y (rawLambda k o (x - z)) +
          (rawLambda k o (rawBracket k o z x) + rawLambda k o (rawKappa k o (z - y)) +
            rawLambda k o (rawLambda k o (x - z)))) +
          (rawBracket k o z (rawBracket k o x y) + rawBracket k o z (rawKappa k o (x - z)) +
            rawBracket k o z (rawLambda k o (y - x)) +
          (rawLambda k o (rawBracket k o x y) + rawLambda k o (rawKappa k o (x - z)) +
            rawLambda k o (rawLambda k o (y - x))))) -
        (rawLambda k o (rawKappa k o (y - x)) + rawLambda k o (rawKappa k o (z - y)) +
          rawLambda k o (rawKappa k o (x - z))) -
        (rawLambda k o (rawLambda k o (z - y)) + rawLambda k o (rawLambda k o (x - z)) +
          rawLambda k o (rawLambda k o (y - x))) := by abel
    _ = 0 := by rw [hsum, hlk1, hll1, sub_zero, sub_zero]

private theorem rawBracket_leibniz (o : α) (x y z : Retract o) :
    rawBracket k o x (rawBracket k o y z) =
      rawBracket k o (rawBracket k o x y) z + rawBracket k o y (rawBracket k o x z) := by
  let j2 (a b c : Retract o) : Retract o :=
    rawBracket k o a (rawKappa k o (b - a) + rawLambda k o (c - b)) +
    rawBracket k o b (rawKappa k o (c - b) + rawLambda k o (a - c)) +
    rawBracket k o c (rawKappa k o (a - c) + rawLambda k o (b - a)) +
    rawLambda k o (rawBracket k o b c + rawBracket k o c a + rawBracket k o a b)
  have hj2 : ∀ a b c : Retract o,
      rawBracket k o a (rawBracket k o b c) +
      rawBracket k o b (rawBracket k o c a) +
      rawBracket k o c (rawBracket k o a b) = -j2 a b c := fun a b c ↦
    eq_neg_of_add_eq_zero_left (raw_jacobi_sum k o a b c)
  have hneg : ∀ a b : Retract o, rawBracket k o a (-b) = -rawBracket k o a b := fun a b ↦ by
    rw [← neg_one_smul k, rawBracket_smul_right, neg_one_smul]
  have hj2_vanish : j2 x y z - j2 0 y z - j2 x 0 z - j2 x y 0 +
      j2 x 0 0 + j2 0 y 0 + j2 0 0 z - j2 0 0 0 = 0 := by
    dsimp [j2]
    simp only [rawBracket_zero_left, rawBracket_zero_right, zero_add, add_zero, sub_zero,
      zero_sub, map_neg, map_add, map_sub, map_zero, rawBracket_add_right, rawBracket_sub_right,
      hneg]
    abel
  have hjac : rawBracket k o x (rawBracket k o y z) +
      rawBracket k o y (rawBracket k o z x) +
      rawBracket k o z (rawBracket k o x y) = 0 := by
    calc rawBracket k o x (rawBracket k o y z) +
          rawBracket k o y (rawBracket k o z x) +
          rawBracket k o z (rawBracket k o x y)
        = -j2 x y z := hj2 x y z
      _ = -(j2 x y z - j2 0 y z - j2 x 0 z - j2 x y 0 +
            j2 x 0 0 + j2 0 y 0 + j2 0 0 z - j2 0 0 0) -
          (j2 0 y z + j2 x 0 z + j2 x y 0 - j2 x 0 0 - j2 0 y 0 - j2 0 0 z + j2 0 0 0) := by
          abel
      _ = -(j2 0 y z + j2 x 0 z + j2 x y 0 - j2 x 0 0 - j2 0 y 0 - j2 0 0 z + j2 0 0 0) := by
          rw [hj2_vanish, neg_zero, zero_sub]
      _ = (-j2 0 y z) + (-j2 x 0 z) + (-j2 x y 0) -
          (-j2 x 0 0) - (-j2 0 y 0) - (-j2 0 0 z) + (-j2 0 0 0) := by abel
      _ = 0 := by
          rw [← hj2 0 y z, ← hj2 x 0 z, ← hj2 x y 0, ← hj2 x 0 0, ← hj2 0 y 0, ← hj2 0 0 z,
            ← hj2 0 0 0]
          simp only [rawBracket_zero_left, rawBracket_zero_right, add_zero, sub_zero]
  have hskew : ∀ a b : Retract o, rawBracket k o a b = -rawBracket k o b a := fun a b ↦ by
    have h := rawBracket_self k o (a + b)
    rw [rawBracket_add_left, rawBracket_add_right, rawBracket_add_right,
      rawBracket_self, rawBracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hz : rawBracket k o z (rawBracket k o x y) = -rawBracket k o (rawBracket k o x y) z :=
    hskew z (rawBracket k o x y)
  have hzx : rawBracket k o z x = -rawBracket k o x z := hskew z x
  have hyzx : rawBracket k o y (rawBracket k o z x) = -rawBracket k o y (rawBracket k o x z) := by
    rw [hzx, ← neg_one_smul k, rawBracket_smul_right, neg_one_smul]
  rw [hz, hyzx] at hjac
  calc rawBracket k o x (rawBracket k o y z)
      = (rawBracket k o x (rawBracket k o y z) - rawBracket k o y (rawBracket k o x z) -
          rawBracket k o (rawBracket k o x y) z) +
          (rawBracket k o (rawBracket k o x y) z + rawBracket k o y (rawBracket k o x z)) := by
        abel
    _ = 0 + (rawBracket k o (rawBracket k o x y) z + rawBracket k o y (rawBracket k o x z)) := by
        rw [← hjac]; abel
    _ = rawBracket k o (rawBracket k o x y) z + rawBracket k o y (rawBracket k o x z) := zero_add _

/-- The Lie bracket on `TangentLieAlgebra k o`: $[x, y]_o = \{x, y\} - \{x, o\} + \{o, o\} -
\{o, y\}$ evaluated in $T_o \mathfrak{a}$. -/
instance TangentLieAlgebra.instBracket (o : α) :
    Bracket (TangentLieAlgebra k o) (TangentLieAlgebra k o) where
  bracket x y :=
    toTangent k o
      (toRetract o (affBracket (k := k) (ofRetract o (ofTangent k o x))
          (ofRetract o (ofTangent k o y))) -
        toRetract o (affBracket (k := k) (ofRetract o (ofTangent k o x)) o) +
        toRetract o (affBracket (k := k) o o) -
        toRetract o (affBracket (k := k) o (ofRetract o (ofTangent k o y))))

@[simp, grind =]
theorem ofTangent_lie (o : α) (x y : TangentLieAlgebra k o) :
    ofTangent k o ⁅x, y⁆ =
      toRetract o (affBracket (k := k) (ofRetract o (ofTangent k o x))
        (ofRetract o (ofTangent k o y))) -
      toRetract o (affBracket (k := k) (ofRetract o (ofTangent k o x)) o) +
      toRetract o (affBracket (k := k) o o) -
      toRetract o (affBracket (k := k) o (ofRetract o (ofTangent k o y))) := rfl

private theorem ofTangent_lie_eq_raw (o : α) (x y : TangentLieAlgebra k o) :
    ofTangent k o ⁅x, y⁆ = rawBracket k o (ofTangent k o x) (ofTangent k o y) := rfl

private theorem tangent_add_lie (o : α) (x y z : TangentLieAlgebra k o) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  TangentLieAlgebra.ext (rawBracket_add_left k o _ _ _)

private theorem tangent_lie_add (o : α) (x y z : TangentLieAlgebra k o) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  TangentLieAlgebra.ext (rawBracket_add_right k o _ _ _)

private theorem tangent_lie_self (o : α) (x : TangentLieAlgebra k o) :
    ⁅x, x⁆ = 0 :=
  TangentLieAlgebra.ext (rawBracket_self k o _)

private theorem tangent_leibniz_lie (o : α) (x y z : TangentLieAlgebra k o) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
  TangentLieAlgebra.ext (rawBracket_leibniz k o _ _ _)

private theorem tangent_lie_smul (o : α) (c : k) (x y : TangentLieAlgebra k o) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ :=
  TangentLieAlgebra.ext (rawBracket_smul_right k o c _ _)

/-- Lie ring structure on `TangentLieAlgebra k o` at basepoint `o : α`. -/
instance TangentLieAlgebra.instLieRing (o : α) : LieRing (TangentLieAlgebra k o) where
  add_lie := by exact tangent_add_lie k o
  lie_add := by exact tangent_lie_add k o
  lie_self := by exact tangent_lie_self k o
  leibniz_lie := by exact tangent_leibniz_lie k o

/-- Lie `k`-algebra structure on `TangentLieAlgebra k o` at basepoint `o : α`. -/
instance TangentLieAlgebra.instLieAlgebra (o : α) : LieAlgebra k (TangentLieAlgebra k o) where
  lie_smul := by exact tangent_lie_smul k o

/-- Basepoint-change Lie algebra isomorphism
$\tau_o^u : T_o \mathfrak{a} \simeq_{\mathrm{Lie}} T_u \mathfrak{a}$ sending $x$ to
$\langle x, o, u \rangle$. -/
def tangentTransLieEquiv (o u : α) : TangentLieAlgebra k o ≃ₗ⁅k⁆ TangentLieAlgebra k u where
  __ := ((toTangent k o).symm.trans
    (HeapAffineSpace.tangentTransEquiv (k := k) o u).toEquiv).trans (toTangent k u)
  map_add' a b := TangentLieAlgebra.ext (by
    change HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o (a + b)) =
      HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o a) +
        HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o b)
    rw [ofTangent_add, map_add])
  map_smul' c a := TangentLieAlgebra.ext (by
    change HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o (c • a)) =
      c • HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o a)
    rw [ofTangent_smul, map_smul])
  map_lie' {x y} := by
    apply TangentLieAlgebra.ext
    apply (toRetract o).injective
    let x' := ofRetract o (ofTangent k o x)
    let y' := ofRetract o (ofTangent k o y)
    have hxy : heapOp (heapOp (affBracket (k := k) x' y') (affBracket (k := k) x' o)
        (affBracket (k := k) o o)) (affBracket (k := k) o y') u =
        heapOp (heapOp (affBracket (k := k) (heapOp x' o u) (heapOp y' o u))
          (affBracket (k := k) (heapOp x' o u) u) (affBracket (k := k) u u))
          (affBracket (k := k) u (heapOp y' o u)) u := by
      apply (toRetract o).injective
      simp only [affBracket_heapOp_left, affBracket_heapOp_right, toRetract_heapOp]
      abel
    have hlhs : ofRetract u (HeapAffineSpace.tangentTransEquiv (k := k) o u
          (ofTangent k o ⁅x, y⁆)) =
        heapOp (heapOp (affBracket (k := k) x' y') (affBracket (k := k) x' o)
          (affBracket (k := k) o o)) (affBracket (k := k) o y') u := by
      rw [HeapAffineSpace.ofRetract_tangentTransEquiv_apply, ofTangent_lie]
      dsimp [x', y']
      apply (toRetract o).injective
      simp only [toRetract_heapOp]
      abel
    have hrhs : ofRetract u (ofTangent k u ⁅toTangent k u
        (HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o x)),
        toTangent k u (HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o y))⁆) =
        heapOp (heapOp (affBracket (k := k) (heapOp x' o u) (heapOp y' o u))
          (affBracket (k := k) (heapOp x' o u) u) (affBracket (k := k) u u))
          (affBracket (k := k) u (heapOp y' o u)) u := by
      rw [ofTangent_lie, ofTangent_toTangent, ofTangent_toTangent]
      simp only [HeapAffineSpace.ofRetract_tangentTransEquiv_apply]
      dsimp [x', y']
      apply (toRetract o).injective
      simp only [toRetract_heapOp]
      abel
    exact congrArg (toRetract o) (hlhs.trans (hxy.trans hrhs.symm))

@[simp, grind =]
theorem ofTangent_tangentTransLieEquiv_apply (o u : α) (x : TangentLieAlgebra k o) :
    ofTangent k u (tangentTransLieEquiv k o u x) =
      HeapAffineSpace.tangentTransEquiv (k := k) o u (ofTangent k o x) := rfl

@[simp, grind =]
theorem tangentTransLieEquiv_symm (o u : α) :
    (tangentTransLieEquiv (k := k) o u).symm = tangentTransLieEquiv k u o := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [LieEquiv.symm_apply_eq]
  apply TangentLieAlgebra.ext
  apply Retract.ext
  change ofRetract u (ofTangent k u x) =
    heapOp (heapOp (ofRetract u (ofTangent k u x)) u o) o u
  exact (heapOp_self_right (ofRetract u (ofTangent k u x)) u).symm.trans
    (heapOp_cancel_mid_left (ofRetract u (ofTangent k u x)) u o u).symm

/-- Coordinate decomposition of `{x, y}` inside `Retract o`. -/
theorem toRetract_affBracket_eq (o : α) (x y : Retract o) :
    toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o y)) =
      ofTangent k o ⁅toTangent k o x, toTangent k o y⁆ +
      (toRetract o (affBracket (k := k) (ofRetract o x) (ofRetract o x)) -
        toRetract o (affBracket (k := k) o o)) +
      (toRetract o (affBracket (k := k) o (ofRetract o (y - x))) -
        toRetract o (affBracket (k := k) o o)) +
      toRetract o (affBracket (k := k) o o) := by
  have hbr : rawBracket k o x y = ofTangent k o ⁅toTangent k o x, toTangent k o y⁆ := by
    rw [ofTangent_lie_eq_raw, ofTangent_toTangent, ofTangent_toTangent]
  rw [affBracket_eq_raw k o x y, hbr, rawKappa_apply, rawLambda_apply]

/-- Structural generalized derivation identity satisfied in `Retract o`. -/
theorem tangent_struct_end_eq (o : α) (x y : Retract o) :
    (toRetract o (affBracket (k := k) o
        (ofRetract o (ofTangent k o ⁅toTangent k o x, toTangent k o y⁆))) -
      toRetract o (affBracket (k := k) o o)) =
      ofTangent k o ⁅toTangent k o (toRetract o (affBracket (k := k) o (ofRetract o x)) -
        toRetract o (affBracket (k := k) o o)), toTangent k o y⁆ -
      ofTangent k o ⁅toTangent k o x, toTangent k o
        (toRetract o (affBracket (k := k) (ofRetract o y) (ofRetract o y)) -
          toRetract o (affBracket (k := k) o o))⁆ +
      ofTangent k o ⁅toTangent k o x, toTangent k o
        (toRetract o (affBracket (k := k) o (ofRetract o y)) -
          toRetract o (affBracket (k := k) o o))⁆ := by
  have hj2 : ∀ a b c : Retract o,
      rawBracket k o a (rawKappa k o (b - a) + rawLambda k o (c - b)) +
      rawBracket k o b (rawKappa k o (c - b) + rawLambda k o (a - c)) +
      rawBracket k o c (rawKappa k o (a - c) + rawLambda k o (b - a)) +
      rawLambda k o (rawBracket k o b c + rawBracket k o c a + rawBracket k o a b) = 0 := by
    intro a b c
    have h := raw_jacobi_sum k o a b c
    have h3 : rawBracket k o a (rawBracket k o b c) +
        rawBracket k o b (rawBracket k o c a) +
        rawBracket k o c (rawBracket k o a b) = 0 := by
      have hl := rawBracket_leibniz k o a b c
      have hsk1 : rawBracket k o c (rawBracket k o a b) =
          -rawBracket k o (rawBracket k o a b) c := by
        have hs := rawBracket_self k o (rawBracket k o a b + c)
        rw [rawBracket_add_left, rawBracket_add_right, rawBracket_add_right,
          rawBracket_self, rawBracket_self, zero_add, add_zero, add_comm] at hs
        exact eq_neg_of_add_eq_zero_left hs
      have hsk2 : rawBracket k o c a = -rawBracket k o a c := by
        have hs := rawBracket_self k o (c + a)
        rw [rawBracket_add_left, rawBracket_add_right, rawBracket_add_right,
          rawBracket_self, rawBracket_self, zero_add, add_zero] at hs
        exact eq_neg_of_add_eq_zero_left hs
      rw [hsk1, hsk2, ← neg_one_smul k, rawBracket_smul_right, neg_one_smul, hl]
      abel
    rw [h3, zero_add] at h
    exact h
  have hdiag : ∀ a : Retract o, rawBracket k o a (rawKappa k o a) = 0 := fun a ↦ by
    have h := hj2 a 0 0
    simp only [rawBracket_zero_left, rawBracket_zero_right, zero_add, add_zero, sub_zero,
      zero_sub, map_neg, map_zero] at h
    have hneg : rawBracket k o a (-(rawKappa k o a)) = -rawBracket k o a (rawKappa k o a) := by
      rw [← neg_one_smul k, rawBracket_smul_right, neg_one_smul]
    rw [hneg, neg_eq_zero] at h
    exact h
  have hmain := hj2 x y 0
  have hnx : ∀ u v : Retract o, rawBracket k o u (-v) = -rawBracket k o u v := fun u v ↦ by
    rw [← neg_one_smul k, rawBracket_smul_right, neg_one_smul]
  have hskew : ∀ u v : Retract o, rawBracket k o u v = -rawBracket k o v u := fun u v ↦ by
    have hs := rawBracket_self k o (u + v)
    rw [rawBracket_add_left, rawBracket_add_right, rawBracket_add_right,
      rawBracket_self, rawBracket_self, zero_add, add_zero] at hs
    exact eq_neg_of_add_eq_zero_left hs
  simp only [rawBracket_zero_left, rawBracket_zero_right, zero_add, add_zero, sub_zero,
    zero_sub, map_neg, map_sub, rawBracket_add_right, rawBracket_sub_right, hnx, hdiag y,
    neg_zero] at hmain
  have h1 : rawBracket k o x (rawKappa k o y) - rawBracket k o x (rawKappa k o x) -
      rawBracket k o x (rawLambda k o y) + rawBracket k o y (rawLambda k o x) +
      rawLambda k o (rawBracket k o x y) = 0 := by
    rw [← hmain]
    abel
  rw [hdiag x, sub_zero, hskew y (rawLambda k o x)] at h1
  simp only [ofTangent_lie_eq_raw, ofTangent_toTangent, ← rawKappa_apply, ← rawLambda_apply]
  change rawLambda k o (rawBracket k o x y) =
    rawBracket k o (rawLambda k o x) y - rawBracket k o x (rawKappa k o y) +
      rawBracket k o x (rawLambda k o y)
  calc rawLambda k o (rawBracket k o x y)
      = (rawBracket k o x (rawKappa k o y) - rawBracket k o x (rawLambda k o y) +
          -rawBracket k o (rawLambda k o x) y + rawLambda k o (rawBracket k o x y)) +
        (rawBracket k o (rawLambda k o x) y - rawBracket k o x (rawKappa k o y) +
          rawBracket k o x (rawLambda k o y)) := by abel
    _ = rawBracket k o (rawLambda k o x) y - rawBracket k o x (rawKappa k o y) +
          rawBracket k o x (rawLambda k o y) := by rw [h1, zero_add]

end Tangent

end LieAffgebra

end TangentLieAlgebras

end LieAlgebra
