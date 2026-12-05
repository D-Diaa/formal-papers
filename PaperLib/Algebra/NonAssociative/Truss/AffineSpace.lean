module

public import PaperLib.Algebra.NonAssociative.Truss.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Absolute Affine Spaces, Tangent Modules, and Affine Morphisms

Vector-free $F$-affine spaces (`PaperLib.AbelianHeap.AffineHeap F a`) extending `AbelianHeap` over
an arbitrary unital ring `F`, following Ostermann--Schmidt and
Breaz--Brzeziński--Rybołowicz--Saracco. Fixing any basepoint `o : a` equips the Prüfer--Baer
retract `PaperLib.AbelianHeap.Retract o` with a canonical left `F`-module structure (`T_o a`),
basepoint-change translation `τ_o^e` lifts to an `F`-linear equivalence
`PaperLib.AbelianHeap.retractLinearEquiv`, and `a` carries a canonical
`AddTorsor (PaperLib.AbelianHeap.Retract o) a` structure (`PaperLib.AbelianHeap.toAddTorsor`).

We construct canonical affine-space structures on `F`-algebras (`PaperLib.Algebra.instAffineHeap`)
and `F`-modules (`PaperLib.Module.toAffineHeap`, `scoped[PaperLib.VectorAffine]`), bundled affine
morphisms and isomorphisms (`PaperLib.AbelianHeap.AffineHom`, `PaperLib.AbelianHeap.AffineEquiv`),
unary linearizations and reconstructions (`PaperLib.AbelianHeap.linearizeMap`,
`PaperLib.AbelianHeap.linearize`, `PaperLib.AbelianHeap.ofLinearMap`), bridges to Mathlib's
`AffineMap`, and concrete witnesses over `ℚ`.

## Main declarations

- `PaperLib.AbelianHeap.AffineHeap`, `PaperLib.AbelianHeap.AffineHeap.triScale`,
  `PaperLib.AbelianHeap.AffineHeap.triScale_self`,
  `PaperLib.AbelianHeap.AffineHeap.nonempty_carrier`.
- `PaperLib.AbelianHeap.Retract.instSMul`, `PaperLib.AbelianHeap.Retract.instModule`,
  `PaperLib.AbelianHeap.triScale_eq_ofRetract`, `PaperLib.AbelianHeap.retractLinearEquiv`,
  `PaperLib.AbelianHeap.toAddTorsor`.
- `PaperLib.Algebra.instAffineHeap`, `PaperLib.Algebra.triScale_apply`,
  `PaperLib.Algebra.retractZeroLinearEquiv`, `PaperLib.Module.toAffineHeap`,
  `PaperLib.Module.toAffineHeap_heapOp`, `PaperLib.Module.toAffineHeap_triScale_apply`,
  `PaperLib.Module.retractZeroLinearEquiv`.
- `PaperLib.AbelianHeap.IsAffineMap`, `PaperLib.AbelianHeap.AffineHom`,
  `PaperLib.AbelianHeap.AffineEquiv`, `PaperLib.AbelianHeap.linearizeMap`,
  `PaperLib.AbelianHeap.linearize`, `PaperLib.AbelianHeap.ofLinearMap`,
  `PaperLib.AbelianHeap.retractLinearEquiv_linearize`.
- `PaperLib.AbelianHeap.isAffineMap_iff_exists_linearMap_add`,
  `PaperLib.AbelianHeap.isAffineMap_iff_exists_affineMap`, `PaperLib.AffineMap.toAffineHom`.
- `PaperLib.AbelianHeap.isAffineMap_rat_linear_add`,
  `PaperLib.AbelianHeap.not_isAffineMap_rat_sq`.
-/

public section

namespace PaperLib

namespace AbelianHeap

/-- A vector-free **$F$-affine space** over a unital ring `F` is a nonempty abelian heap
`(a, ⟨-, -, -⟩)` equipped with a ternary scaling map `(α, x, y) ↦ α ▷_x y`
(`AbelianHeap.AffineHeap.triScale`) compatible with the heap operation in both the scalar and
point arguments, the multiplicative monoid action of `F`, zero scaling `0 ▷_x y = x`, and
base-point change. -/
class AffineHeap (F : Type*) (a : Type*) [Ring F] [AbelianHeap a] where
  /-- Nonemptiness of the underlying affine space. -/
  nonempty : Nonempty a
  /-- Ternary affine scaling `α ▷_x y` interpolating from `x` to `y` by `α : F`. -/
  triScale : F → a → a → a
  /-- `α ▷_x -` preserves the ternary heap operation. -/
  triScale_heapOp : ∀ (α : F) (x u v w : a),
    triScale α x (heapOp u v w) = heapOp (triScale α x u) (triScale α x v) (triScale α x w)
  /-- `- ▷_x y` sends `α - β + γ` to `⟨α ▷_x y, β ▷_x y, γ ▷_x y⟩`. -/
  heapOp_triScale : ∀ (α β γ : F) (x y : a),
    triScale (α - β + γ) x y = heapOp (triScale α x y) (triScale β x y) (triScale γ x y)
  /-- Unit scaling identity `1 ▷_x y = y`. -/
  one_triScale : ∀ x y : a, triScale 1 x y = y
  /-- Multiplicative compatibility `α ▷_x (β ▷_x y) = (α * β) ▷_x y`. -/
  mul_triScale : ∀ (α β : F) (x y : a), triScale α x (triScale β x y) = triScale (α * β) x y
  /-- Zero scaling identity `0 ▷_x y = x`. -/
  zero_triScale : ∀ x y : a, triScale 0 x y = x
  /-- Base-change law `α ▷_x y = ⟨α ▷_z y, α ▷_z x, x⟩`. -/
  triScale_base_change : ∀ (α : F) (x y z : a),
    triScale α x y = heapOp (triScale α z y) (triScale α z x) x

namespace AffineHeap

attribute [simp, grind =] one_triScale zero_triScale

/-- Nonemptiness of the carrier of an `F`-affine space. -/
theorem nonempty_carrier (F : Type*) {a : Type*} [Ring F] [AbelianHeap a] [AffineHeap F a] :
    Nonempty a := AffineHeap.nonempty (F := F)

/-- Scaling a point towards itself fixes the point: `α ▷_x x = x`. -/
@[simp, grind =] theorem triScale_self {F a : Type*} [Ring F] [AbelianHeap a] [AffineHeap F a]
    (α : F) (x : a) : triScale α x x = x := by
  rw [triScale_base_change α x x x, heapOp_self_left]

end AffineHeap

section TangentModule

open AffineHeap

variable {F a : Type*} [Ring F] [AbelianHeap a] [AffineHeap F a]

namespace Retract

/-- Scalar multiplication `α • x = α ▷_o x` on the tangent space `AbelianHeap.Retract o`. -/
instance instSMul (o : a) : SMul F (Retract o) where
  smul α x := toRetract o (triScale α o (ofRetract o x))

/-- Unwrapping scalar multiplication on `AbelianHeap.Retract o`. -/
@[simp, grind =] theorem ofRetract_smul (o : a) (α : F) (x : Retract o) :
    ofRetract o (α • x) = triScale α o (ofRetract o x) := rfl

/-- Converting `triScale α o x` to `Retract o` gives `α • toRetract o x`. -/
@[simp, grind =] theorem toRetract_triScale_left (o : a) (α : F) (x : a) :
    toRetract o (triScale α o x) = α • toRetract o x := rfl

private lemma triScale_sub_smul_eq (o : a) (α : F) (x : a) :
    ((1 - α) • toRetract o x) = toRetract o (heapOp x (triScale α o x) o) := by
  apply Retract.ext (e := o)
  rw [ofRetract_smul, ofRetract_toRetract, ofRetract_toRetract]
  have h0 := heapOp_triScale (F := F) (1 : F) α (0 : F) o x
  rw [add_zero (1 - α), one_triScale, zero_triScale] at h0
  exact h0

/-- Left `F`-module structure on the Prüfer--Baer retract `AbelianHeap.Retract o` of an
`F`-affine space. -/
instance instModule (o : a) : Module F (Retract o) where
  one_smul x := Retract.ext (e := o) (one_triScale o (ofRetract o x))
  mul_smul α β x := Retract.ext (e := o) ((mul_triScale α β o (ofRetract o x)).symm)
  smul_zero α := Retract.ext (e := o) (by rw [ofRetract_smul, ofRetract_zero, triScale_self])
  smul_add α x y := Retract.ext (e := o) (by
    rw [ofRetract_smul, ofRetract_add, triScale_heapOp, triScale_self,
      ofRetract_add, ofRetract_smul, ofRetract_smul])
  add_smul α β x := Retract.ext (e := o) (by
    rw [ofRetract_add, ofRetract_smul, ofRetract_smul, ofRetract_smul]
    have h := heapOp_triScale α (0 : F) β o (ofRetract o x)
    rw [sub_zero, zero_triScale] at h; exact h)
  zero_smul x := Retract.ext (e := o) (zero_triScale o (ofRetract o x))

end Retract

/-- Reconstruction of ternary affine scaling from the tangent `F`-module `AbelianHeap.Retract o`:
`α ▷_x y = (1 - α) • x +_o α • y`. -/
theorem triScale_eq_ofRetract (o : a) (α : F) (x y : a) :
    triScale α x y = ofRetract o ((1 - α) • toRetract o x + α • toRetract o y) := by
  rw [ofRetract_add, Retract.triScale_sub_smul_eq (F := F) o α x, ofRetract_toRetract,
    Retract.ofRetract_smul, ofRetract_toRetract]
  apply (toRetract o).injective
  rw [triScale_base_change α x y o]; simp only [toRetract_heapOp]; abel

/-- Basepoint-change isomorphism `τ_o^e(x) = ⟨x, o, e⟩` upgraded to an `F`-linear equivalence
`AbelianHeap.Retract o ≃ₗ[F] AbelianHeap.Retract e`. -/
@[expose]
def retractLinearEquiv (o e : a) : Retract o ≃ₗ[F] Retract e where
  toAddEquiv := retractAddEquiv o e
  map_smul' α x := by
    apply Retract.ext (e := e)
    change ofRetract e (retractAddEquiv o e (α • x)) = ofRetract e (α • retractAddEquiv o e x)
    rw [ofRetract_retractAddEquiv_apply, Retract.ofRetract_smul, Retract.ofRetract_smul,
      ofRetract_retractAddEquiv_apply, triScale_base_change α o (ofRetract o x) e,
      triScale_heapOp, triScale_self]
    apply (toRetract o).injective
    simp only [toRetract_heapOp]; abel

@[simp, grind =] theorem retractLinearEquiv_apply (o e : a) (x : Retract o) :
    retractLinearEquiv (F := F) o e x = retractAddEquiv o e x := rfl

@[simp, grind =] theorem retractLinearEquiv_symm (o e : a) :
    (retractLinearEquiv (F := F) o e).symm = retractLinearEquiv (F := F) e o := rfl

@[simp, grind =] theorem retractLinearEquiv_symm_apply (o e : a) (y : Retract e) :
    (retractLinearEquiv (F := F) o e).symm y = retractAddEquiv e o y := rfl

@[simp, grind =] theorem retractLinearEquiv_self (o : a) :
    retractLinearEquiv (F := F) o o = LinearEquiv.refl F (Retract o) := by
  ext x
  rw [retractLinearEquiv_apply, ofRetract_retractAddEquiv_apply, heapOp_self_right,
    LinearEquiv.refl_apply]

@[simp, grind =] theorem retractLinearEquiv_trans (o e₁ e₂ : a) :
    (retractLinearEquiv (F := F) o e₁).trans (retractLinearEquiv (F := F) e₁ e₂) =
      retractLinearEquiv (F := F) o e₂ := by
  ext x
  rw [LinearEquiv.trans_apply, retractLinearEquiv_apply, retractLinearEquiv_apply,
    retractLinearEquiv_apply, ofRetract_retractAddEquiv_apply,
    ofRetract_retractAddEquiv_apply, ofRetract_retractAddEquiv_apply, heapOp_cancel_mid_left]

/-- The additive equivalence underlying `AbelianHeap.retractLinearEquiv o e` is
`AbelianHeap.retractAddEquiv o e`. -/
theorem retractLinearEquiv_toAddEquiv (o e : a) :
    (retractLinearEquiv (F := F) o e).toAddEquiv = retractAddEquiv o e := rfl

/-- Equip an abelian heap `a` with an `AddTorsor (AbelianHeap.Retract o) a` structure via
`v +ᵥ x = ⟨x, o, v⟩` and `x -ᵥ y = ⟨o, y, x⟩`. Kept as a reducible definition rather than a
global instance to avoid diamonds across distinct basepoints `o` and `AddTorsor V V`. -/
@[expose, implicit_reducible]
def toAddTorsor (o : a) : AddTorsor (Retract o) a where
  nonempty := ⟨o⟩
  vadd v x := heapOp x o (ofRetract o v)
  zero_vadd x := by change heapOp x o (ofRetract o 0) = x; rw [ofRetract_zero, heapOp_self_right]
  add_vadd v₁ v₂ x := by
    change heapOp x o (ofRetract o (v₁ + v₂)) =
      heapOp (heapOp x o (ofRetract o v₂)) o (ofRetract o v₁)
    rw [ofRetract_add]; apply (toRetract o).injective; simp only [toRetract_heapOp]; abel
  vsub x y := toRetract o (heapOp o y x)
  vsub_vadd' x y := by
    change heapOp y o (ofRetract o (toRetract o (heapOp o y x))) = x
    apply (toRetract o).injective; simp only [toRetract_heapOp, toRetract_ofRetract]; abel
  vadd_vsub' v x := by
    change toRetract o (heapOp o x (heapOp x o (ofRetract o v))) = v
    apply Retract.ext (e := o); rw [ofRetract_toRetract]
    apply (toRetract o).injective; simp only [toRetract_heapOp]; abel

/-- Evaluation of `+ᵥ` in `AbelianHeap.toAddTorsor o`. -/
@[simp] theorem vadd_toAddTorsor (o : a) (v : Retract o) (x : a) :
    @VAdd.vadd (Retract o) a (toAddTorsor o).toVAdd v x = heapOp x o (ofRetract o v) := rfl

/-- Evaluation of `-ᵥ` in `AbelianHeap.toAddTorsor o`. -/
@[simp] theorem vsub_toAddTorsor (o : a) (x y : a) :
    @VSub.vsub (Retract o) a (toAddTorsor o).toVSub x y = toRetract o (heapOp o y x) := rfl

end TangentModule

end AbelianHeap

namespace Algebra

open AbelianHeap AbelianHeap.AffineHeap

/-- Any unital `F`-algebra `R` over a commutative ring `F` carries a canonical `F`-affine space
structure extending `Ring.instTruss.toAbelianHeap` via `α ▷_x y = (1 - α) • x + α • y`. -/
instance instAffineHeap (F R : Type*) [CommRing F] [Ring R] [_root_.Algebra F R] :
    AffineHeap F R where
  nonempty := ⟨0⟩
  triScale α x y := (1 - α) • x + α • y
  triScale_heapOp _ _ _ _ _ := by simp only [Ring.heapOp_apply, smul_add, smul_sub]; abel
  heapOp_triScale _ _ _ _ _ := by
    simp only [Ring.heapOp_apply, sub_add_eq_add_sub, sub_sub, add_smul, sub_smul]; abel
  one_triScale _ _ := by simp
  mul_triScale _ _ _ _ := by
    simp only [sub_smul, one_smul, smul_add, smul_sub, ← mul_smul]; abel
  zero_triScale _ _ := by simp
  triScale_base_change _ _ _ _ := by simp only [Ring.heapOp_apply, sub_smul, one_smul]; abel

/-- Evaluation of `AbelianHeap.AffineHeap.triScale` for `Algebra.instAffineHeap`. -/
@[simp, grind =] theorem triScale_apply {F R : Type*} [CommRing F] [Ring R] [_root_.Algebra F R]
    (α : F) (x y : R) : triScale α x y = (1 - α) • x + α • y := rfl

/-- Canonical `F`-linear equivalence `AbelianHeap.Retract (0 : R) ≃ₗ[F] R` for an `F`-algebra
`R`. -/
@[expose]
def retractZeroLinearEquiv (F R : Type*) [CommRing F] [Ring R] [_root_.Algebra F R] :
    Retract (0 : R) ≃ₗ[F] R where
  toFun := ofRetract 0
  invFun := toRetract 0
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =] theorem retractZeroLinearEquiv_apply {F R : Type*} [CommRing F] [Ring R]
    [_root_.Algebra F R] (x : Retract (0 : R)) :
    retractZeroLinearEquiv F R x = ofRetract 0 x := rfl

@[simp, grind =] theorem retractZeroLinearEquiv_symm_apply {F R : Type*} [CommRing F] [Ring R]
    [_root_.Algebra F R] (x : R) : (retractZeroLinearEquiv F R).symm x = toRetract 0 x := rfl

end Algebra

namespace Module

open AbelianHeap AbelianHeap.AffineHeap

/-- Any left `F`-module `V` over a unital ring `F` forms an `F`-affine space with
`⟨x, y, z⟩ = x - y + z` and `α ▷_x y = (1 - α) • x + α • y`. -/
@[expose, implicit_reducible]
def toAffineHeap (F V : Type*) [Ring F] [AddCommGroup V] [_root_.Module F V] :
    @AffineHeap F V _ (AddCommGroup.toAbelianHeap V) :=
  let _ := AddCommGroup.toAbelianHeap V
  { nonempty := ⟨0⟩
    triScale := fun α x y ↦ (1 - α) • x + α • y
    triScale_heapOp := fun _ _ _ _ _ ↦ by
      simp only [AddCommGroup.toAbelianHeap_heapOp, smul_add, smul_sub]; abel
    heapOp_triScale := fun _ _ _ _ _ ↦ by
      simp only [AddCommGroup.toAbelianHeap_heapOp, sub_smul, add_smul]; abel
    one_triScale := fun _ _ ↦ by simp
    mul_triScale := fun _ _ _ _ ↦ by
      simp only [sub_smul, one_smul, smul_add, smul_sub, ← mul_smul]; abel
    zero_triScale := fun _ _ ↦ by simp
    triScale_base_change := fun _ _ _ _ ↦ by
      simp only [AddCommGroup.toAbelianHeap_heapOp, sub_smul, one_smul]; abel }

/-- Evaluation of `AbelianHeap.heapOp` under `Module.toAffineHeap`. -/
theorem toAffineHeap_heapOp {V : Type*} [AddCommGroup V] (x y z : V) :
    @AbelianHeap.heapOp V (AddCommGroup.toAbelianHeap V) x y z = x - y + z := rfl

/-- Evaluation of `AbelianHeap.AffineHeap.triScale` under `Module.toAffineHeap`. -/
theorem toAffineHeap_triScale_apply {F V : Type*} [Ring F] [AddCommGroup V] [_root_.Module F V]
    (α : F) (x y : V) :
    @triScale F V _ (AddCommGroup.toAbelianHeap V) (toAffineHeap F V) α x y =
      (1 - α) • x + α • y := rfl

end Module

scoped[PaperLib.VectorAffine] attribute [instance] PaperLib.AddCommGroup.toAbelianHeap
scoped[PaperLib.VectorAffine] attribute [instance] PaperLib.Module.toAffineHeap

namespace Module

open AbelianHeap
open scoped PaperLib.VectorAffine

/-- Canonical `F`-linear equivalence `AbelianHeap.Retract (0 : V) ≃ₗ[F] V` under
`Module.toAffineHeap`. -/
@[expose]
def retractZeroLinearEquiv (F V : Type*) [Ring F] [AddCommGroup V] [_root_.Module F V] :
    Retract (0 : V) ≃ₗ[F] V where
  toFun := ofRetract 0
  invFun := toRetract 0
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by simp [AddCommGroup.toAbelianHeap_heapOp]
  map_smul' _ _ := by simp [Retract.ofRetract_smul, toAffineHeap_triScale_apply]

@[simp, grind =] theorem retractZeroLinearEquiv_apply {F V : Type*} [Ring F] [AddCommGroup V]
    [_root_.Module F V] (x : Retract (0 : V)) :
    retractZeroLinearEquiv F V x = ofRetract 0 x := rfl

@[simp, grind =] theorem retractZeroLinearEquiv_symm_apply {F V : Type*} [Ring F] [AddCommGroup V]
    [_root_.Module F V] (x : V) : (retractZeroLinearEquiv F V).symm x = toRetract 0 x := rfl

end Module

namespace AbelianHeap

open AffineHeap

section Maps

variable (F : Type*) {a b c : Type*} [Ring F]
  [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]
  [AbelianHeap c] [AffineHeap F c]

/-- A map `f : a → b` between `F`-affine spaces is an **affine morphism**
(`AbelianHeap.IsAffineMap`) if it preserves both the ternary heap operation and ternary affine
scaling. -/
@[expose]
def IsAffineMap (f : a → b) : Prop :=
  (∀ x y z : a, f (heapOp x y z) = heapOp (f x) (f y) (f z)) ∧
    ∀ (α : F) (x y : a), f (triScale α x y) = triScale α (f x) (f y)

/-- Definitional unfolding of `AbelianHeap.IsAffineMap`. -/
theorem isAffineMap_def (f : a → b) :
    IsAffineMap F f =
      ((∀ x y z : a, f (heapOp x y z) = heapOp (f x) (f y) (f z)) ∧
        ∀ (α : F) (x y : a), f (triScale α x y) = triScale α (f x) (f y)) := rfl

/-- Characterization of `AbelianHeap.IsAffineMap`. -/
@[grind =] theorem isAffineMap_iff {f : a → b} :
    IsAffineMap F f ↔
      (∀ x y z : a, f (heapOp x y z) = heapOp (f x) (f y) (f z)) ∧
        ∀ (α : F) (x y : a), f (triScale α x y) = triScale α (f x) (f y) := Iff.rfl

/-- The identity map is an affine morphism. -/
theorem isAffineMap_id : IsAffineMap F (fun x : a ↦ x) := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Constant maps between `F`-affine spaces are affine morphisms. -/
theorem isAffineMap_const (y₀ : b) : IsAffineMap F (fun _ : a ↦ y₀) :=
  ⟨fun _ _ _ ↦ (heapOp_idem y₀).symm, fun α _ _ ↦ (triScale_self α y₀).symm⟩

variable {F}

/-- Preserve heap operation under `AbelianHeap.IsAffineMap`. -/
theorem IsAffineMap.map_heapOp {f : a → b} (hf : IsAffineMap F f) (x y z : a) :
    f (heapOp x y z) = heapOp (f x) (f y) (f z) := hf.1 x y z

/-- Preserve ternary affine scaling under `AbelianHeap.IsAffineMap`. -/
theorem IsAffineMap.map_triScale {f : a → b} (hf : IsAffineMap F f) (α : F) (x y : a) :
    f (triScale α x y) = triScale α (f x) (f y) := hf.2 α x y

/-- Composition of affine morphisms is an affine morphism. -/
theorem IsAffineMap.comp {g : b → c} {f : a → b}
    (hg : IsAffineMap F g) (hf : IsAffineMap F f) : IsAffineMap F (g ∘ f) :=
  ⟨fun _ _ _ ↦ by simp only [Function.comp_apply, hf.1, hg.1],
   fun _ _ _ ↦ by simp only [Function.comp_apply, hf.2, hg.2]⟩

/-- Pointwise ternary heap combination of three affine morphisms is an affine morphism. -/
theorem IsAffineMap.heapOp {f₁ f₂ f₃ : a → b}
    (h₁ : IsAffineMap F f₁) (h₂ : IsAffineMap F f₂) (h₃ : IsAffineMap F f₃) :
    IsAffineMap F (fun x ↦ AbelianHeap.heapOp (f₁ x) (f₂ x) (f₃ x)) := by
  obtain ⟨u⟩ := AffineHeap.nonempty (F := F) (a := b)
  refine ⟨fun x y z ↦ ?_, fun α x y ↦ ?_⟩
  · dsimp only; apply (toRetract u).injective
    simp only [h₁.map_heapOp, h₂.map_heapOp, h₃.map_heapOp, toRetract_heapOp]; abel
  · dsimp only; rw [h₁.map_triScale, h₂.map_triScale, h₃.map_triScale]
    simp only [triScale_eq_ofRetract u α]; apply (toRetract u).injective
    simp only [toRetract_heapOp, toRetract_ofRetract, smul_add, smul_sub]; abel

end Maps

/-- A bundled **affine morphism** `AbelianHeap.AffineHom F a b` between `F`-affine spaces `a`
and `b`. -/
@[ext]
structure AffineHom (F a b : Type*) [Ring F]
    [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b] where
  /-- Underlying function `a → b`. -/
  toFun : a → b
  /-- Preservation of the ternary heap operation. -/
  map_heapOp' : ∀ x y z : a, toFun (heapOp x y z) = heapOp (toFun x) (toFun y) (toFun z)
  /-- Preservation of ternary affine scaling. -/
  map_triScale' : ∀ (α : F) (x y : a), toFun (triScale α x y) = triScale α (toFun x) (toFun y)

namespace AffineHom

variable {F a b c d : Type*} [Ring F]
  [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]
  [AbelianHeap c] [AffineHeap F c] [AbelianHeap d] [AffineHeap F d]

/-- `FunLike` instance for bundled affine morphisms. -/
instance instFunLike : FunLike (AffineHom F a b) a b where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : AffineHom F a b) : f.toFun = f := rfl

@[simp, grind =] theorem coe_mk (f : a → b) (h₁ h₂) :
    ((⟨f, h₁, h₂⟩ : AffineHom F a b) : a → b) = f := rfl

/-- Every `AbelianHeap.AffineHom` preserves the ternary heap operation. -/
@[simp, grind =] theorem map_heapOp (f : AffineHom F a b) (x y z : a) :
    f (heapOp x y z) = heapOp (f x) (f y) (f z) := f.map_heapOp' x y z

/-- Every `AbelianHeap.AffineHom` preserves ternary affine scaling. -/
@[simp, grind =] theorem map_triScale (f : AffineHom F a b) (α : F) (x y : a) :
    f (triScale α x y) = triScale α (f x) (f y) := f.map_triScale' α x y

/-- A bundled `AbelianHeap.AffineHom` satisfies `AbelianHeap.IsAffineMap`. -/
theorem isAffineMap (f : AffineHom F a b) : IsAffineMap F f := ⟨f.map_heapOp, f.map_triScale⟩

variable (F a) in
/-- Identity affine morphism on `a`. -/
@[expose]
def id : AffineHom F a a := ⟨fun x ↦ x, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : a) : AffineHom.id F a x = x := rfl

variable (F a) in
/-- Constant affine morphism `a → b` with value `y₀`. -/
@[expose]
def const (y₀ : b) : AffineHom F a b :=
  ⟨fun _ ↦ y₀, (isAffineMap_const F y₀).1, (isAffineMap_const F y₀).2⟩

@[simp, grind =] theorem const_apply (y₀ : b) (x : a) : AffineHom.const F a y₀ x = y₀ := rfl

/-- Composition of affine morphisms. -/
@[expose]
def comp (g : AffineHom F b c) (f : AffineHom F a b) : AffineHom F a c where
  toFun x := g (f x)
  map_heapOp' _ _ _ := by rw [map_heapOp, map_heapOp]
  map_triScale' _ _ _ := by rw [map_triScale, map_triScale]

@[simp, grind =] theorem comp_apply (g : AffineHom F b c) (f : AffineHom F a b) (x : a) :
    (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : AffineHom F a b) :
    f.comp (AffineHom.id F a) = f := DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : AffineHom F a b) :
    (AffineHom.id F b).comp f = f := DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of affine morphism composition. -/
theorem comp_assoc (h : AffineHom F c d) (g : AffineHom F b c) (f : AffineHom F a b) :
    h.comp (g.comp f) = (h.comp g).comp f := DFunLike.ext _ _ fun _ ↦ rfl

end AffineHom

/-- A bundled **affine isomorphism** `AbelianHeap.AffineEquiv F a b` between `F`-affine spaces
`a` and `b`. -/
structure AffineEquiv (F a b : Type*) [Ring F]
    [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b] extends a ≃ b where
  /-- Preservation of the ternary heap operation. -/
  map_heapOp' : ∀ x y z : a, toFun (heapOp x y z) = heapOp (toFun x) (toFun y) (toFun z)
  /-- Preservation of ternary affine scaling. -/
  map_triScale' : ∀ (α : F) (x y : a), toFun (triScale α x y) = triScale α (toFun x) (toFun y)

namespace AffineEquiv

variable {F a b c : Type*} [Ring F]
  [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]
  [AbelianHeap c] [AffineHeap F c]

/-- `EquivLike` instance for bundled affine isomorphisms. -/
instance instEquivLike : EquivLike (AffineEquiv F a b) a b where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congr_fun h₁)

/-- Extensionality for bundled affine isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : AffineEquiv F a b} (h : ∀ x : a, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toEquiv_apply (e : AffineEquiv F a b) (x : a) : e.toEquiv x = e x := rfl

/-- Preservation of the heap operation by `AbelianHeap.AffineEquiv`. -/
@[simp, grind =] theorem map_heapOp (e : AffineEquiv F a b) (x y z : a) :
    e (heapOp x y z) = heapOp (e x) (e y) (e z) := e.map_heapOp' x y z

/-- Preservation of ternary scaling by `AbelianHeap.AffineEquiv`. -/
@[simp, grind =] theorem map_triScale (e : AffineEquiv F a b) (α : F) (x y : a) :
    e (triScale α x y) = triScale α (e x) (e y) := e.map_triScale' α x y

/-- Underlying `AbelianHeap.AffineHom` of an `AbelianHeap.AffineEquiv`. -/
@[expose]
def toAffineHom (e : AffineEquiv F a b) : AffineHom F a b := ⟨e, e.map_heapOp, e.map_triScale⟩

@[simp, grind =] theorem coe_toAffineHom (e : AffineEquiv F a b) :
    (e.toAffineHom : a → b) = e := rfl

@[simp, grind =] theorem toAffineHom_apply (e : AffineEquiv F a b) (x : a) :
    e.toAffineHom x = e x := rfl

/-- Every `AbelianHeap.AffineEquiv` satisfies `AbelianHeap.IsAffineMap`. -/
theorem isAffineMap (e : AffineEquiv F a b) : IsAffineMap F e := ⟨e.map_heapOp, e.map_triScale⟩

variable (F a) in
/-- Identity affine isomorphism on `a`. -/
@[expose]
def refl : AffineEquiv F a a := ⟨Equiv.refl a, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (x : a) : AffineEquiv.refl F a x = x := rfl

/-- Inverse of an affine isomorphism. -/
@[expose]
def symm (e : AffineEquiv F a b) : AffineEquiv F b a where
  toEquiv := e.toEquiv.symm
  map_heapOp' x y z := e.toEquiv.injective (by
    change e (e.toEquiv.symm (heapOp x y z)) =
      e (heapOp (e.toEquiv.symm x) (e.toEquiv.symm y) (e.toEquiv.symm z))
    rw [e.map_heapOp]; simp only [← toEquiv_apply, Equiv.apply_symm_apply])
  map_triScale' α x y := e.toEquiv.injective (by
    change e (e.toEquiv.symm (triScale α x y)) =
      e (triScale α (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_triScale]; simp only [← toEquiv_apply, Equiv.apply_symm_apply])

@[simp, grind =] theorem symm_apply_apply (e : AffineEquiv F a b) (x : a) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : AffineEquiv F a b) (y : b) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

@[simp, grind =] theorem symm_symm (e : AffineEquiv F a b) : e.symm.symm = e := rfl

@[simp, grind =] theorem toEquiv_symm (e : AffineEquiv F a b) :
    e.symm.toEquiv = e.toEquiv.symm := rfl

/-- Composition of affine isomorphisms. -/
@[expose]
def trans (e₁ : AffineEquiv F a b) (e₂ : AffineEquiv F b c) : AffineEquiv F a c where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_heapOp' _ _ _ := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, toEquiv_apply, map_heapOp]
  map_triScale' _ _ _ := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, toEquiv_apply, map_triScale]

@[simp, grind =] theorem trans_apply (e₁ : AffineEquiv F a b) (e₂ : AffineEquiv F b c) (x : a) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct an `AbelianHeap.AffineEquiv` from a bijective `AbelianHeap.AffineHom`. -/
@[expose]
noncomputable def ofBijective (f : AffineHom F a b) (hf : Function.Bijective f) :
    AffineEquiv F a b := ⟨Equiv.ofBijective f hf, f.map_heapOp, f.map_triScale⟩

@[simp, grind =] theorem ofBijective_apply (f : AffineHom F a b) (hf : Function.Bijective f)
    (x : a) : ofBijective f hf x = f x := rfl

end AffineEquiv

section LinearizeUnary

variable (F : Type*) {a b : Type*} [Ring F]
  [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]

/-- Linearization `x ↦ ⟨f(x), f(o), u⟩` of an affine map `f : a → b` between tangent
`F`-modules `Retract o →ₗ[F] Retract u`. -/
@[expose]
def linearizeMap (o : a) (u : b) (f : a → b) (hf : IsAffineMap F f) :
    Retract o →ₗ[F] Retract u where
  toFun x := toRetract u (heapOp (f (ofRetract o x)) (f o) u)
  map_add' x y := by
    apply Retract.ext (e := u)
    rw [ofRetract_toRetract, ofRetract_add u, ofRetract_toRetract, ofRetract_toRetract,
      ofRetract_add o, hf.map_heapOp]
    apply (toRetract u).injective; simp only [toRetract_heapOp]; abel
  map_smul' α x := by
    apply Retract.ext (e := u); simp only [RingHom.id_apply]
    rw [ofRetract_toRetract, Retract.ofRetract_smul u, ofRetract_toRetract,
      Retract.ofRetract_smul o, hf.map_triScale, triScale_heapOp, triScale_self,
      triScale_base_change α (f o) (f (ofRetract o x)) u]
    apply (toRetract u).injective; simp only [toRetract_heapOp]; abel

@[simp, grind =] theorem ofRetract_linearizeMap_apply (o : a) (u : b) {f : a → b}
    (hf : IsAffineMap F f) (x : Retract o) :
    ofRetract u (linearizeMap F o u f hf x) = heapOp (f (ofRetract o x)) (f o) u := rfl

/-- Reconstruction of `f` from its linearization `AbelianHeap.linearizeMap F o u f hf`:
`f x = ⟨linearizeMap F o u f hf (toRetract o x), u, f o⟩`. -/
theorem apply_eq_ofRetract_linearizeMap (o : a) (u : b) {f : a → b} (hf : IsAffineMap F f)
    (x : a) :
    f x = heapOp (ofRetract u (linearizeMap F o u f hf (toRetract o x))) u (f o) := by
  rw [ofRetract_linearizeMap_apply, ofRetract_toRetract, heapOp_cancel_mid_left,
    heapOp_self_right]

/-- Linearization of a bundled `AbelianHeap.AffineHom F a b` at basepoints `(o, u)`. -/
@[expose]
def linearize (o : a) (u : b) (f : AffineHom F a b) : Retract o →ₗ[F] Retract u :=
  linearizeMap F o u f f.isAffineMap

/-- Definitional relation between `AbelianHeap.linearize` and `AbelianHeap.linearizeMap`. -/
theorem linearize_def (o : a) (u : b) (f : AffineHom F a b) :
    linearize F o u f = linearizeMap F o u f f.isAffineMap := rfl

@[simp, grind =] theorem ofRetract_linearize_apply (o : a) (u : b) (f : AffineHom F a b)
    (x : Retract o) :
    ofRetract u (linearize F o u f x) = heapOp (f (ofRetract o x)) (f o) u := rfl

/-- Construct an `AbelianHeap.AffineHom F a b` from an `F`-linear map
`g : Retract o →ₗ[F] Retract u` and a prescribed image `b₀ : b` of `o`, via
`x ↦ ⟨g (toRetract o x), u, b₀⟩`. -/
@[expose]
def ofLinearMap (o : a) (u : b) (g : Retract o →ₗ[F] Retract u) (b₀ : b) :
    AffineHom F a b where
  toFun x := heapOp (ofRetract u (g (toRetract o x))) u b₀
  map_heapOp' _ _ _ := by
    apply (toRetract u).injective
    simp only [toRetract_heapOp, map_add, map_sub, ofRetract_add, ofRetract_sub,
      toRetract_ofRetract]
    abel
  map_triScale' α x y := by
    rw [triScale_eq_ofRetract o α x y, triScale_eq_ofRetract u α]
    apply (toRetract u).injective
    simp only [toRetract_ofRetract, map_add, map_sub, map_smul, toRetract_heapOp,
      sub_smul, one_smul, smul_add, smul_sub]
    abel

@[simp, grind =] theorem ofLinearMap_apply (o : a) (u : b) (g : Retract o →ₗ[F] Retract u)
    (b₀ : b) (x : a) :
    ofLinearMap F o u g b₀ x = heapOp (ofRetract u (g (toRetract o x))) u b₀ := rfl

/-- Evaluating `AbelianHeap.ofLinearMap F o u g b₀` at the source basepoint `o` yields `b₀`. -/
theorem ofLinearMap_self (o : a) (u : b) (g : Retract o →ₗ[F] Retract u)
    (b₀ : b) : ofLinearMap F o u g b₀ o = b₀ := by simp [toRetract_self]

/-- The linearization of `AbelianHeap.ofLinearMap F o u g b₀` at `(o, u)` recovers `g`. -/
@[simp, grind =] theorem linearize_ofLinearMap (o : a) (u : b) (g : Retract o →ₗ[F] Retract u)
    (b₀ : b) : linearize F o u (ofLinearMap F o u g b₀) = g := by
  ext x
  rw [ofRetract_linearize_apply, ofLinearMap_apply, ofLinearMap_self, toRetract_ofRetract,
    heapOp_assoc, heapOp_self_left, heapOp_self_right]

/-- Every `AbelianHeap.AffineHom F a b` equals
`AbelianHeap.ofLinearMap F o u (linearize F o u f) (f o)`. -/
@[simp, grind =] theorem ofLinearMap_linearize (o : a) (u : b) (f : AffineHom F a b) :
    ofLinearMap F o u (linearize F o u f) (f o) = f := by
  ext x; exact (apply_eq_ofRetract_linearizeMap F o u f.isAffineMap x).symm

/-- Basepoint-change compatibility of unary linearization:
`τ_u^v ∘ linearize o u f = linearize e v f ∘ τ_o^e`. -/
theorem retractLinearEquiv_linearize (o e : a) (u v : b) (f : AffineHom F a b) :
    (retractLinearEquiv (F := F) u v : Retract u →ₗ[F] Retract v).comp (linearize F o u f) =
      (linearize F e v f).comp
        (retractLinearEquiv (F := F) o e : Retract o →ₗ[F] Retract e) := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    retractLinearEquiv_apply, retractLinearEquiv_apply, ofRetract_retractAddEquiv_apply,
    ofRetract_linearize_apply, ofRetract_linearize_apply, ofRetract_retractAddEquiv_apply,
    f.map_heapOp]
  apply (toRetract v).injective; simp only [toRetract_heapOp]; abel

end LinearizeUnary

section VectorAffineBridge

variable {F V₁ V₂ : Type*} [Ring F] [AddCommGroup V₁] [_root_.Module F V₁]
  [AddCommGroup V₂] [_root_.Module F V₂]
  [AbelianHeap V₁] [AffineHeap F V₁] [AbelianHeap V₂] [AffineHeap F V₂]

/-- Characterization of `AbelianHeap.IsAffineMap` between `F`-modules whose heap and scaling
operations agree with `x - y + z` and `(1 - α) • x + α • y`: a map is affine in the heap sense
iff it is `x ↦ g x + c` for an `F`-linear map `g : V₁ →ₗ[F] V₂` and a translation `c : V₂`. -/
theorem isAffineMap_iff_exists_linearMap_add
    (h1 : ∀ x y z : V₁, heapOp x y z = x - y + z)
    (h2 : ∀ x y z : V₂, heapOp x y z = x - y + z)
    (s1 : ∀ (α : F) (x y : V₁), triScale α x y = (1 - α) • x + α • y)
    (s2 : ∀ (α : F) (x y : V₂), triScale α x y = (1 - α) • x + α • y)
    (f : V₁ → V₂) :
    IsAffineMap F f ↔ ∃ (g : V₁ →ₗ[F] V₂) (c : V₂), ∀ x : V₁, f x = g x + c := by
  constructor
  · intro hf
    refine ⟨{
      toFun := fun x ↦ f x - f 0
      map_add' := fun x y ↦ by
        have hm := hf.map_heapOp x 0 y; rw [h1, h2, sub_zero] at hm; rw [hm]; abel
      map_smul' := fun α x ↦ by
        have hs := hf.map_triScale α 0 x
        rw [s1, s2, smul_zero, zero_add, sub_smul, one_smul] at hs
        rw [RingHom.id_apply, hs]; simp only [smul_sub]; abel },
      f 0, fun x ↦ (sub_add_cancel (f x) (f 0)).symm⟩
  · rintro ⟨g, c, hfg⟩
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
    · simp only [h1, h2, hfg, map_add, map_sub]; abel
    · simp only [s1, s2, hfg, map_add, map_sub, map_smul, smul_add, sub_smul, one_smul]; abel

/-- Equivalence between `AbelianHeap.IsAffineMap` and Mathlib's `V₁ →ᵃ[F] V₂` for vector-space
affine structures. -/
theorem isAffineMap_iff_exists_affineMap
    (h1 : ∀ x y z : V₁, heapOp x y z = x - y + z)
    (h2 : ∀ x y z : V₂, heapOp x y z = x - y + z)
    (s1 : ∀ (α : F) (x y : V₁), triScale α x y = (1 - α) • x + α • y)
    (s2 : ∀ (α : F) (x y : V₂), triScale α x y = (1 - α) • x + α • y)
    (f : V₁ → V₂) :
    IsAffineMap F f ↔ ∃ φ : V₁ →ᵃ[F] V₂, ∀ x : V₁, f x = φ x := by
  rw [isAffineMap_iff_exists_linearMap_add h1 h2 s1 s2 f]
  constructor
  · rintro ⟨g, c, hfg⟩
    refine ⟨{
      toFun := fun x ↦ g x + c
      linear := g
      map_vadd' := fun _ _ ↦ by simp only [vadd_eq_add, map_add]; abel }, hfg⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.linear, φ 0, fun x ↦ ?_⟩
    have hv := φ.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at hv
    exact (hφ x).trans hv

end VectorAffineBridge

/-- Positive affine-morphism witness: `x ↦ 2 * x + 1` on `ℚ` is an affine morphism for
`Algebra.instAffineHeap ℚ ℚ`. -/
theorem isAffineMap_rat_linear_add : IsAffineMap ℚ (fun x : ℚ ↦ 2 * x + 1) := by
  rw [isAffineMap_iff_exists_linearMap_add (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact ⟨2 • LinearMap.id, 1, fun x ↦ by simp⟩

/-- Negative witness: `x ↦ x * x` on `ℚ` fails to be an affine morphism. -/
theorem not_isAffineMap_rat_sq : ¬ IsAffineMap ℚ (fun x : ℚ ↦ x * x) := fun h ↦ by
  have hm := h.map_heapOp 1 0 1
  simp only [Ring.heapOp_apply] at hm; norm_num at hm

end AbelianHeap

namespace AffineMap

open AbelianHeap AbelianHeap.AffineHeap

variable {F V₁ V₂ : Type*} [Ring F] [AddCommGroup V₁] [_root_.Module F V₁]
  [AddCommGroup V₂] [_root_.Module F V₂]
  [AbelianHeap V₁] [AffineHeap F V₁] [AbelianHeap V₂] [AffineHeap F V₂]

/-- Reinterpret a Mathlib `AffineMap F V₁ V₂` as a bundled `AbelianHeap.AffineHom F V₁ V₂`
whenever the affine heap structures on `V₁` and `V₂` match `x - y + z` and
`(1 - α) • x + α • y`. -/
@[expose]
def toAffineHom
    (h1 : ∀ x y z : V₁, heapOp x y z = x - y + z)
    (h2 : ∀ x y z : V₂, heapOp x y z = x - y + z)
    (s1 : ∀ (α : F) (x y : V₁), triScale α x y = (1 - α) • x + α • y)
    (s2 : ∀ (α : F) (x y : V₂), triScale α x y = (1 - α) • x + α • y)
    (φ : V₁ →ᵃ[F] V₂) : AffineHom F V₁ V₂ :=
  let h : IsAffineMap F φ :=
    (isAffineMap_iff_exists_affineMap h1 h2 s1 s2 φ).mpr ⟨φ, fun _ ↦ rfl⟩
  ⟨φ, h.1, h.2⟩

@[simp, grind =] theorem toAffineHom_apply
    (h1 : ∀ x y z : V₁, heapOp x y z = x - y + z)
    (h2 : ∀ x y z : V₂, heapOp x y z = x - y + z)
    (s1 : ∀ (α : F) (x y : V₁), triScale α x y = (1 - α) • x + α • y)
    (s2 : ∀ (α : F) (x y : V₂), triScale α x y = (1 - α) • x + α • y)
    (φ : V₁ →ᵃ[F] V₂) (x : V₁) : toAffineHom h1 h2 s1 s2 φ x = φ x := rfl

end AffineMap

end PaperLib
