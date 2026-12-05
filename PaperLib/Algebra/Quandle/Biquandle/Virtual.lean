module

public import PaperLib.Algebra.Quandle.Biquandle.RMatrix

import Mathlib.Data.ZMod.Basic

/-!
# Virtual Biquandles, Morphisms, Diagram-Order Automorphisms, and Twisted Operators

This module develops virtual biquandles $(X, f)$ in the sense of Kauffman--Manturov, where $X$ is
a biquandle equipped with a distinguished biquandle automorphism $f : X \xrightarrow{\sim} X$,
together with virtual biquandle homomorphisms and isomorphisms (as bundled subtypes), the
diagram-order automorphism group $\mathrm{Aut}_{\mathrm{VBQ}}(X)$, the Elhamdadi--Singh twisted
biquandle functor $X^{\mathrm{tw}}$ with Yang--Baxter operator
$VR(x, y) = (R_1(x, f(y)), R_2(f^{-1}(x), y))$, virtual structures on Wada and linear
matrix/scalar biquandles, and nontrivial positive and negative witnesses.

## Main declarations

- `PaperLib.Biquandle.VirtualBiquandle`, `PaperLib.Biquandle.unaryAct`,
  `PaperLib.Biquandle.unaryInv`, `PaperLib.Biquandle.IsVirtualBiquandle`,
  `PaperLib.Biquandle.VirtualBiquandle.ofRaw`,
  `PaperLib.Biquandle.VirtualBiquandle.ofBiquandleEquiv`,
  `PaperLib.Biquandle.VirtualBiquandle.trivial`: virtual biquandle typeclass, unary automorphism
  and inverse, and raw constructors.
- `PaperLib.Biquandle.VirtualBiquandleHom`, `PaperLib.Biquandle.VirtualBiquandleEquiv`,
  `PaperLib.Biquandle.VirtualBiquandleEquiv.instGroup`: bundled subtype homomorphisms and
  equivalences, and the diagram-order automorphism group `(e₁ * e₂) x = e₂ (e₁ x)`.
- `PaperLib.Biquandle.Twisted`, `PaperLib.Biquandle.Twisted.instBiquandle`,
  `PaperLib.Biquandle.Twisted.ybeOp_eq`, `PaperLib.Biquandle.Twisted.ybeOpInv_eq`,
  `PaperLib.Biquandle.Twisted.instVirtualBiquandle`, `PaperLib.Biquandle.Twisted.mapHom`,
  `PaperLib.Biquandle.Twisted.mapVHom`, `PaperLib.Biquandle.Twisted.mapEquiv`: functorial twisted
  biquandle $(X, VR)$ and $(X, f, VR)$.
- `PaperLib.Biquandle.Wada.virtualBiquandle`, `PaperLib.Biquandle.LinearMatrix.virtualBiquandle`,
  `PaperLib.Biquandle.LinearScalar.virtualBiquandle`,
  `PaperLib.Biquandle.LinearScalar.isBiquandleHom_ringEquiv_iff`: Wada and linear virtual biquandles
  with fixed-parameter guards.
- `PaperLib.Biquandle.exists_nontrivial_virtualBiquandle`,
  `PaperLib.Biquandle.exists_nontrivial_not_virtualBiquandle_linearScalar`: positive and negative
  `[Nontrivial]` witnesses.
-/

public section

namespace PaperLib.Biquandle

/-! ### Virtual Biquandle Typeclass and Raw Operations -/

/-- A **virtual biquandle** is a biquandle `X` equipped with a distinguished biquandle
automorphism `unaryEquiv : BiquandleEquiv X X` governing virtual crossings. -/
class VirtualBiquandle (X : Type*) extends Biquandle X where
  /-- Distinguished biquandle automorphism `f : X ≃ X` of the virtual biquandle. -/
  unaryEquiv : BiquandleEquiv X X

section VirtualAPI

variable {X : Type*} [VirtualBiquandle X]

/-- The forward unary virtual biquandle automorphism $f : X \to X$. -/
@[expose] def unaryAct (x : X) : X :=
  VirtualBiquandle.unaryEquiv x

/-- Definitional unfolding of `PaperLib.Biquandle.unaryAct`. -/
theorem unaryAct_def (x : X) : unaryAct x = VirtualBiquandle.unaryEquiv x := rfl

/-- The inverse unary virtual biquandle automorphism $f^{-1} : X \to X$. -/
@[expose] def unaryInv (x : X) : X :=
  VirtualBiquandle.unaryEquiv.symm x

/-- Definitional unfolding of `PaperLib.Biquandle.unaryInv`. -/
theorem unaryInv_def (x : X) : unaryInv x = VirtualBiquandle.unaryEquiv.symm x := rfl

/-- Evaluation of `VirtualBiquandle.unaryEquiv` equals `PaperLib.Biquandle.unaryAct`. -/
@[simp, grind =] theorem unaryEquiv_apply (x : X) :
    VirtualBiquandle.unaryEquiv x = unaryAct x := rfl

/-- Evaluation of `VirtualBiquandle.unaryEquiv.symm` equals `PaperLib.Biquandle.unaryInv`. -/
@[simp, grind =] theorem unaryEquiv_symm_apply (x : X) :
    VirtualBiquandle.unaryEquiv.symm x = unaryInv x := rfl

/-- Right inverse cancellation $f(f^{-1}(x)) = x$. -/
@[simp, grind =] theorem unaryAct_unaryInv (x : X) : unaryAct (unaryInv x) = x :=
  VirtualBiquandle.unaryEquiv.apply_symm_apply x

/-- Left inverse cancellation $f^{-1}(f(x)) = x$. -/
@[simp, grind =] theorem unaryInv_unaryAct (x : X) : unaryInv (unaryAct x) = x :=
  VirtualBiquandle.unaryEquiv.symm_apply_apply x

/-- Bijectivity of `PaperLib.Biquandle.unaryAct`. -/
theorem bijective_unaryAct : Function.Bijective (unaryAct (X := X)) :=
  VirtualBiquandle.unaryEquiv.bijective

/-- Bijectivity of `PaperLib.Biquandle.unaryInv`. -/
theorem bijective_unaryInv : Function.Bijective (unaryInv (X := X)) :=
  VirtualBiquandle.unaryEquiv.symm.bijective

/-- `PaperLib.Biquandle.unaryAct` preserves `overAct`. -/
@[simp, grind =] theorem unaryAct_overAct (x y : X) :
    unaryAct (overAct x y) = overAct (unaryAct x) (unaryAct y) :=
  VirtualBiquandle.unaryEquiv.map_overAct x y

/-- `PaperLib.Biquandle.unaryAct` preserves `underAct`. -/
@[simp, grind =] theorem unaryAct_underAct (y x : X) :
    unaryAct (underAct y x) = underAct (unaryAct y) (unaryAct x) :=
  VirtualBiquandle.unaryEquiv.map_underAct y x

/-- `PaperLib.Biquandle.unaryInv` preserves `overAct`. -/
@[simp, grind =] theorem unaryInv_overAct (x y : X) :
    unaryInv (overAct x y) = overAct (unaryInv x) (unaryInv y) :=
  VirtualBiquandle.unaryEquiv.symm.map_overAct x y

/-- `PaperLib.Biquandle.unaryInv` preserves `underAct`. -/
@[simp, grind =] theorem unaryInv_underAct (y x : X) :
    unaryInv (underAct y x) = underAct (unaryInv y) (unaryInv x) :=
  VirtualBiquandle.unaryEquiv.symm.map_underAct y x

/-- `PaperLib.Biquandle.unaryAct` commutes with `PaperLib.Biquandle.ybeOp₁`. -/
@[simp, grind =] theorem unaryAct_ybeOp₁ (x y : X) :
    unaryAct (ybeOp₁ x y) = ybeOp₁ (unaryAct x) (unaryAct y) :=
  VirtualBiquandle.unaryEquiv.map_ybeOp₁ x y

/-- `PaperLib.Biquandle.unaryAct` commutes with `PaperLib.Biquandle.ybeOp₂`. -/
@[simp, grind =] theorem unaryAct_ybeOp₂ (x y : X) :
    unaryAct (ybeOp₂ x y) = ybeOp₂ (unaryAct x) (unaryAct y) :=
  VirtualBiquandle.unaryEquiv.map_ybeOp₂ x y

/-- `PaperLib.Biquandle.unaryInv` commutes with `PaperLib.Biquandle.ybeOp₁`. -/
@[simp, grind =] theorem unaryInv_ybeOp₁ (x y : X) :
    unaryInv (ybeOp₁ x y) = ybeOp₁ (unaryInv x) (unaryInv y) :=
  VirtualBiquandle.unaryEquiv.symm.map_ybeOp₁ x y

/-- `PaperLib.Biquandle.unaryInv` commutes with `PaperLib.Biquandle.ybeOp₂`. -/
@[simp, grind =] theorem unaryInv_ybeOp₂ (x y : X) :
    unaryInv (ybeOp₂ x y) = ybeOp₂ (unaryInv x) (unaryInv y) :=
  VirtualBiquandle.unaryEquiv.symm.map_ybeOp₂ x y

/-- `PaperLib.Biquandle.unaryAct` commutes with `PaperLib.Biquandle.ybeOpInv₁`. -/
@[simp, grind =] theorem unaryAct_ybeOpInv₁ (x y : X) :
    unaryAct (ybeOpInv₁ x y) = ybeOpInv₁ (unaryAct x) (unaryAct y) :=
  VirtualBiquandle.unaryEquiv.map_ybeOpInv₁ x y

/-- `PaperLib.Biquandle.unaryAct` commutes with `PaperLib.Biquandle.ybeOpInv₂`. -/
@[simp, grind =] theorem unaryAct_ybeOpInv₂ (x y : X) :
    unaryAct (ybeOpInv₂ x y) = ybeOpInv₂ (unaryAct x) (unaryAct y) :=
  VirtualBiquandle.unaryEquiv.map_ybeOpInv₂ x y

/-- `PaperLib.Biquandle.unaryInv` commutes with `PaperLib.Biquandle.ybeOpInv₁`. -/
@[simp, grind =] theorem unaryInv_ybeOpInv₁ (x y : X) :
    unaryInv (ybeOpInv₁ x y) = ybeOpInv₁ (unaryInv x) (unaryInv y) :=
  VirtualBiquandle.unaryEquiv.symm.map_ybeOpInv₁ x y

/-- `PaperLib.Biquandle.unaryInv` commutes with `PaperLib.Biquandle.ybeOpInv₂`. -/
@[simp, grind =] theorem unaryInv_ybeOpInv₂ (x y : X) :
    unaryInv (ybeOpInv₂ x y) = ybeOpInv₂ (unaryInv x) (unaryInv y) :=
  VirtualBiquandle.unaryEquiv.symm.map_ybeOpInv₂ x y

/-- `PaperLib.Biquandle.unaryAct` commutes with `PaperLib.Biquandle.ybeOp`. -/
theorem unaryAct_ybeOp (p : X × X) :
    (unaryAct (ybeOp p).1, unaryAct (ybeOp p).2) = ybeOp (unaryAct p.1, unaryAct p.2) :=
  VirtualBiquandle.unaryEquiv.map_ybeOp p

/-- `PaperLib.Biquandle.unaryInv` commutes with `PaperLib.Biquandle.ybeOp`. -/
theorem unaryInv_ybeOp (p : X × X) :
    (unaryInv (ybeOp p).1, unaryInv (ybeOp p).2) = ybeOp (unaryInv p.1, unaryInv p.2) :=
  VirtualBiquandle.unaryEquiv.symm.map_ybeOp p

/-- `PaperLib.Biquandle.unaryAct` commutes with `PaperLib.Biquandle.ybeOpInv`. -/
theorem unaryAct_ybeOpInv (p : X × X) :
    (unaryAct (ybeOpInv p).1, unaryAct (ybeOpInv p).2) =
      ybeOpInv (unaryAct p.1, unaryAct p.2) :=
  VirtualBiquandle.unaryEquiv.map_ybeOpInv p

/-- `PaperLib.Biquandle.unaryInv` commutes with `PaperLib.Biquandle.ybeOpInv`. -/
theorem unaryInv_ybeOpInv (p : X × X) :
    (unaryInv (ybeOpInv p).1, unaryInv (ybeOpInv p).2) =
      ybeOpInv (unaryInv p.1, unaryInv p.2) :=
  VirtualBiquandle.unaryEquiv.symm.map_ybeOpInv p

end VirtualAPI

section RawVirtual

/-- Raw predicate asserting that `(overAct, underAct, f)` defines a virtual biquandle on `X`:
`(overAct, underAct)` satisfies `PaperLib.Biquandle.IsBiquandle`, and `f` is a bijective biquandle
endomorphism. -/
@[expose]
def IsVirtualBiquandle {X : Type*} (overAct underAct : X → X → X) (f : X → X) : Prop :=
  IsBiquandle overAct underAct ∧
    Function.Bijective f ∧
    IsBiquandleHom overAct underAct overAct underAct f

/-- Definitional unfolding of `PaperLib.Biquandle.IsVirtualBiquandle`. -/
theorem isVirtualBiquandle_def {X : Type*} (overAct underAct : X → X → X) (f : X → X) :
    IsVirtualBiquandle overAct underAct f =
      (IsBiquandle overAct underAct ∧
        Function.Bijective f ∧
        IsBiquandleHom overAct underAct overAct underAct f) := rfl

/-- Characterization of `PaperLib.Biquandle.IsVirtualBiquandle`. -/
@[grind =] theorem isVirtualBiquandle_iff {X : Type*} (overAct underAct : X → X → X)
    (f : X → X) :
    IsVirtualBiquandle overAct underAct f ↔
      IsBiquandle overAct underAct ∧
        Function.Bijective f ∧
        IsBiquandleHom overAct underAct overAct underAct f := Iff.rfl

/-- Every `[VirtualBiquandle X]` satisfies `PaperLib.Biquandle.IsVirtualBiquandle` for its
operations. -/
theorem isVirtualBiquandle (X : Type*) [VirtualBiquandle X] :
    IsVirtualBiquandle (overAct (X := X)) underAct unaryAct :=
  ⟨isBiquandle, bijective_unaryAct,
    ⟨VirtualBiquandle.unaryEquiv.map_overAct, VirtualBiquandle.unaryEquiv.map_underAct⟩⟩

namespace VirtualBiquandle

/-- Upgrades a raw triple `(overAct, underAct, f)` satisfying `IsVirtualBiquandle` into a
`VirtualBiquandle X` instance. -/
@[expose, instance_reducible]
noncomputable def ofRaw {X : Type*} (overAct underAct : X → X → X) (f : X → X)
    (hf : IsVirtualBiquandle overAct underAct f) : VirtualBiquandle X :=
  let instB : Biquandle X := ⟨overAct, underAct, hf.1⟩
  { toBiquandle := instB
    unaryEquiv := @BiquandleEquiv.ofBijective X X instB instB
      (@BiquandleHom.mk X X instB instB f hf.2.2.1 hf.2.2.2) hf.2.1 }

/-- Over-action of `VirtualBiquandle.ofRaw`. -/
@[simp] theorem ofRaw_overAct {X : Type*} (o u : X → X → X) (f : X → X)
    (hf : IsVirtualBiquandle o u f) (x y : X) :
    @overAct X (ofRaw o u f hf).toBiquandle x y = o x y := rfl

/-- Under-action of `VirtualBiquandle.ofRaw`. -/
@[simp] theorem ofRaw_underAct {X : Type*} (o u : X → X → X) (f : X → X)
    (hf : IsVirtualBiquandle o u f) (y x : X) :
    @underAct X (ofRaw o u f hf).toBiquandle y x = u y x := rfl

/-- Unary action of `VirtualBiquandle.ofRaw`. -/
@[simp] theorem ofRaw_unaryAct {X : Type*} (o u : X → X → X) (f : X → X)
    (hf : IsVirtualBiquandle o u f) (x : X) :
    @unaryAct X (ofRaw o u f hf) x = f x := rfl

/-- Equips an existing biquandle `X` with a chosen biquandle automorphism
`e : BiquandleEquiv X X` to form a `VirtualBiquandle X`. -/
@[expose, instance_reducible]
def ofBiquandleEquiv {X : Type*} [instB : Biquandle X] (e : BiquandleEquiv X X) :
    VirtualBiquandle X where
  toBiquandle := instB
  unaryEquiv := e

/-- Trivial virtual biquandle structure on any biquandle `X` using the identity automorphism
`BiquandleEquiv.refl X`. -/
@[expose, instance_reducible]
def trivial (X : Type*) [Biquandle X] : VirtualBiquandle X :=
  ofBiquandleEquiv (BiquandleEquiv.refl X)

/-- Unary action of `VirtualBiquandle.trivial X` is the identity. -/
@[simp] theorem trivial_unaryAct {X : Type*} [Biquandle X] (x : X) :
    @unaryAct X (trivial X) x = x := rfl

/-- Inverse unary action of `VirtualBiquandle.trivial X` is the identity. -/
@[simp] theorem trivial_unaryInv {X : Type*} [Biquandle X] (x : X) :
    @unaryInv X (trivial X) x = x := rfl

end VirtualBiquandle

end RawVirtual

/-! ### Virtual Biquandle Homomorphisms and Equivalences -/

/-- A **virtual biquandle homomorphism** between virtual biquandles `X` and `Y`, represented as
a subtype of `BiquandleHom X Y` commuting with `PaperLib.Biquandle.unaryAct`. -/
@[expose]
def VirtualBiquandleHom (X Y : Type*) [VirtualBiquandle X] [VirtualBiquandle Y] : Type _ :=
  { φ : BiquandleHom X Y // ∀ x : X, φ (unaryAct x) = unaryAct (φ x) }

namespace VirtualBiquandleHom

section

variable {X Y Z W : Type*} [VirtualBiquandle X] [VirtualBiquandle Y] [VirtualBiquandle Z]
  [VirtualBiquandle W]

/-- `FunLike` instance viewing a `VirtualBiquandleHom X Y` as a function `X → Y`. -/
instance instFunLike : FunLike (VirtualBiquandleHom X Y) X Y where
  coe f := f.1
  coe_injective := fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)

/-- Underlying `BiquandleHom X Y` of a `VirtualBiquandleHom X Y`. -/
@[expose] def toBiquandleHom (f : VirtualBiquandleHom X Y) : BiquandleHom X Y := f.1

/-- Constructs a `VirtualBiquandleHom X Y` from a `BiquandleHom X Y` commuting with `unaryAct`. -/
@[expose]
def mk (φ : BiquandleHom X Y) (h : ∀ x : X, φ (unaryAct x) = unaryAct (φ x)) :
    VirtualBiquandleHom X Y := ⟨φ, h⟩

/-- Function coercion of `VirtualBiquandleHom.mk φ h` agrees with `φ`. -/
@[simp] theorem coe_mk (φ : BiquandleHom X Y) (h : ∀ x : X, φ (unaryAct x) = unaryAct (φ x)) :
    ⇑(mk φ h) = φ := rfl

/-- Underlying `BiquandleHom` of `VirtualBiquandleHom.mk φ h` is `φ`. -/
@[simp] theorem toBiquandleHom_mk (φ : BiquandleHom X Y)
    (h : ∀ x : X, φ (unaryAct x) = unaryAct (φ x)) :
    (mk φ h).toBiquandleHom = φ := rfl

/-- Evaluation of `f.toBiquandleHom` agrees with `f`. -/
@[simp, grind =] theorem toBiquandleHom_apply (f : VirtualBiquandleHom X Y) (x : X) :
    f.toBiquandleHom x = f x := rfl

/-- Coercion of `f.toBiquandleHom` to a function agrees with `f`. -/
theorem coe_toBiquandleHom (f : VirtualBiquandleHom X Y) : ⇑f.toBiquandleHom = f := rfl

/-- Two virtual biquandle homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : VirtualBiquandleHom X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every virtual biquandle homomorphism preserves `overAct`. -/
@[simp, grind =] theorem map_overAct (f : VirtualBiquandleHom X Y) (x y : X) :
    f (overAct x y) = overAct (f x) (f y) := f.1.map_overAct x y

/-- Every virtual biquandle homomorphism preserves `underAct`. -/
@[simp, grind =] theorem map_underAct (f : VirtualBiquandleHom X Y) (y x : X) :
    f (underAct y x) = underAct (f y) (f x) := f.1.map_underAct y x

/-- Every virtual biquandle homomorphism preserves `unaryAct`. -/
@[simp, grind =] theorem map_unaryAct (f : VirtualBiquandleHom X Y) (x : X) :
    f (unaryAct x) = unaryAct (f x) := f.2 x

/-- Every virtual biquandle homomorphism preserves `unaryInv`. -/
@[simp, grind =] theorem map_unaryInv (f : VirtualBiquandleHom X Y) (x : X) :
    f (unaryInv x) = unaryInv (f x) := by
  apply VirtualBiquandle.unaryEquiv.injective
  rw [unaryEquiv_apply, unaryEquiv_apply, unaryAct_unaryInv, ← f.map_unaryAct, unaryAct_unaryInv]

/-- Every virtual biquandle homomorphism preserves `(overEquiv y).symm`. -/
@[simp, grind =] theorem map_overEquiv_symm (f : VirtualBiquandleHom X Y) (x y : X) :
    f ((overEquiv y).symm x) = (overEquiv (f y)).symm (f x) := f.1.map_overEquiv_symm x y

/-- Every virtual biquandle homomorphism preserves `(underEquiv x).symm`. -/
@[simp, grind =] theorem map_underEquiv_symm (f : VirtualBiquandleHom X Y) (y x : X) :
    f ((underEquiv x).symm y) = (underEquiv (f x)).symm (f y) := f.1.map_underEquiv_symm y x

/-- Every virtual biquandle homomorphism preserves `(switchEquiv _).symm`. -/
@[simp, grind =] theorem map_switchEquiv_symm (f : VirtualBiquandleHom X Y) (p : X × X) :
    (f ((switchEquiv X).symm p).1, f ((switchEquiv X).symm p).2) =
      (switchEquiv Y).symm (f p.1, f p.2) := f.1.map_switchEquiv_symm p

/-- Every virtual biquandle homomorphism preserves `(diagEquiv _).symm`. -/
@[simp, grind =] theorem map_diagEquiv_symm (f : VirtualBiquandleHom X Y) (x : X) :
    f ((diagEquiv X).symm x) = (diagEquiv Y).symm (f x) := f.1.map_diagEquiv_symm x

/-- Every virtual biquandle homomorphism preserves `PaperLib.Biquandle.ybeOp₁`. -/
@[simp, grind =] theorem map_ybeOp₁ (f : VirtualBiquandleHom X Y) (x y : X) :
    f (ybeOp₁ x y) = ybeOp₁ (f x) (f y) := f.1.map_ybeOp₁ x y

/-- Every virtual biquandle homomorphism preserves `PaperLib.Biquandle.ybeOp₂`. -/
@[simp, grind =] theorem map_ybeOp₂ (f : VirtualBiquandleHom X Y) (x y : X) :
    f (ybeOp₂ x y) = ybeOp₂ (f x) (f y) := f.1.map_ybeOp₂ x y

/-- Every virtual biquandle homomorphism preserves `PaperLib.Biquandle.ybeOp`. -/
theorem map_ybeOp (f : VirtualBiquandleHom X Y) (p : X × X) :
    (f (ybeOp p).1, f (ybeOp p).2) = ybeOp (f p.1, f p.2) := f.1.map_ybeOp p

/-- Every virtual biquandle homomorphism preserves `PaperLib.Biquandle.ybeOpInv₁`. -/
@[simp, grind =] theorem map_ybeOpInv₁ (f : VirtualBiquandleHom X Y) (x y : X) :
    f (ybeOpInv₁ x y) = ybeOpInv₁ (f x) (f y) := f.1.map_ybeOpInv₁ x y

/-- Every virtual biquandle homomorphism preserves `PaperLib.Biquandle.ybeOpInv₂`. -/
@[simp, grind =] theorem map_ybeOpInv₂ (f : VirtualBiquandleHom X Y) (x y : X) :
    f (ybeOpInv₂ x y) = ybeOpInv₂ (f x) (f y) := f.1.map_ybeOpInv₂ x y

/-- Every virtual biquandle homomorphism preserves `PaperLib.Biquandle.ybeOpInv`. -/
theorem map_ybeOpInv (f : VirtualBiquandleHom X Y) (p : X × X) :
    (f (ybeOpInv p).1, f (ybeOpInv p).2) = ybeOpInv (f p.1, f p.2) := f.1.map_ybeOpInv p

variable (X) in
/-- Identity virtual biquandle homomorphism on `X`. -/
@[expose] def id : VirtualBiquandleHom X X := ⟨BiquandleHom.id X, fun _ ↦ rfl⟩

/-- `VirtualBiquandleHom X X` is inhabited by `VirtualBiquandleHom.id X`. -/
instance instInhabited : Inhabited (VirtualBiquandleHom X X) := ⟨id X⟩

/-- Evaluation of `VirtualBiquandleHom.id X`. -/
@[simp, grind =] theorem id_apply (x : X) : id X x = x := rfl

/-- Function coercion of `VirtualBiquandleHom.id X` is `_root_.id`. -/
@[simp] theorem coe_id : ⇑(id X) = _root_.id := rfl

/-- Underlying `BiquandleHom` of `VirtualBiquandleHom.id X` is `BiquandleHom.id X`. -/
@[simp] theorem toBiquandleHom_id : (id X).toBiquandleHom = BiquandleHom.id X := rfl

/-- Composition of virtual biquandle homomorphisms `(g.comp f) x = g (f x)`. -/
@[expose] def comp (g : VirtualBiquandleHom Y Z) (f : VirtualBiquandleHom X Y) :
    VirtualBiquandleHom X Z :=
  ⟨g.1.comp f.1, fun x ↦ by
    change g (f (unaryAct x)) = unaryAct (g (f x))
    rw [f.map_unaryAct, g.map_unaryAct]⟩

/-- Evaluation of `g.comp f`. -/
@[simp, grind =] theorem comp_apply (g : VirtualBiquandleHom Y Z) (f : VirtualBiquandleHom X Y)
    (x : X) : g.comp f x = g (f x) := rfl

/-- Function coercion of `g.comp f` is `g ∘ f`. -/
@[simp] theorem coe_comp (g : VirtualBiquandleHom Y Z) (f : VirtualBiquandleHom X Y) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Underlying `BiquandleHom` of `g.comp f` is `g.toBiquandleHom.comp f.toBiquandleHom`. -/
@[simp] theorem toBiquandleHom_comp (g : VirtualBiquandleHom Y Z) (f : VirtualBiquandleHom X Y) :
    (g.comp f).toBiquandleHom = g.toBiquandleHom.comp f.toBiquandleHom := rfl

/-- Right identity law for `VirtualBiquandleHom.comp`. -/
@[simp] theorem comp_id (f : VirtualBiquandleHom X Y) : f.comp (id X) = f := by ext x; rfl

/-- Left identity law for `VirtualBiquandleHom.comp`. -/
@[simp] theorem id_comp (f : VirtualBiquandleHom X Y) : (id Y).comp f = f := by ext x; rfl

/-- Associativity of `VirtualBiquandleHom.comp`. -/
theorem comp_assoc (h : VirtualBiquandleHom Z W) (g : VirtualBiquandleHom Y Z)
    (f : VirtualBiquandleHom X Y) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end

end VirtualBiquandleHom

/-- A **virtual biquandle equivalence** (isomorphism) between virtual biquandles `X` and `Y`,
represented as a subtype of `BiquandleEquiv X Y` commuting with `PaperLib.Biquandle.unaryAct`. -/
@[expose]
def VirtualBiquandleEquiv (X Y : Type*) [VirtualBiquandle X] [VirtualBiquandle Y] : Type _ :=
  { e : BiquandleEquiv X Y // ∀ x : X, e (unaryAct x) = unaryAct (e x) }

namespace VirtualBiquandleEquiv

section

variable {X Y Z W : Type*} [VirtualBiquandle X] [VirtualBiquandle Y] [VirtualBiquandle Z]
  [VirtualBiquandle W]

/-- `EquivLike` instance for `VirtualBiquandleEquiv X Y`. -/
instance instEquivLike : EquivLike (VirtualBiquandleEquiv X Y) X Y where
  coe e := e.1
  inv e := e.1.symm
  left_inv e := e.1.left_inv
  right_inv e := e.1.right_inv
  coe_injective' _ _ h _ := Subtype.ext (DFunLike.coe_injective h)

/-- Underlying `BiquandleEquiv X Y` of a `VirtualBiquandleEquiv X Y`. -/
@[expose] def toBiquandleEquiv (e : VirtualBiquandleEquiv X Y) : BiquandleEquiv X Y := e.1

/-- Underlying `VirtualBiquandleHom X Y` of a `VirtualBiquandleEquiv X Y`. -/
@[expose] def toVirtualBiquandleHom (e : VirtualBiquandleEquiv X Y) : VirtualBiquandleHom X Y :=
  ⟨e.1.toBiquandleHom, e.2⟩

/-- Constructs a `VirtualBiquandleEquiv X Y` from a `BiquandleEquiv X Y` commuting with
`unaryAct`. -/
@[expose]
def mk (e : BiquandleEquiv X Y) (h : ∀ x : X, e (unaryAct x) = unaryAct (e x)) :
    VirtualBiquandleEquiv X Y := ⟨e, h⟩

/-- Function coercion of `VirtualBiquandleEquiv.mk e h` agrees with `e`. -/
@[simp] theorem coe_mk (e : BiquandleEquiv X Y) (h : ∀ x : X, e (unaryAct x) = unaryAct (e x)) :
    ⇑(mk e h) = e := rfl

/-- Underlying `BiquandleEquiv` of `VirtualBiquandleEquiv.mk e h` is `e`. -/
@[simp] theorem toBiquandleEquiv_mk (e : BiquandleEquiv X Y)
    (h : ∀ x : X, e (unaryAct x) = unaryAct (e x)) :
    (mk e h).toBiquandleEquiv = e := rfl

/-- Evaluation of `e.toBiquandleEquiv` agrees with `e`. -/
@[simp, grind =] theorem toBiquandleEquiv_apply (e : VirtualBiquandleEquiv X Y) (x : X) :
    e.toBiquandleEquiv x = e x := rfl

/-- Evaluation of `e.toVirtualBiquandleHom` agrees with `e`. -/
@[simp, grind =] theorem toVirtualBiquandleHom_apply (e : VirtualBiquandleEquiv X Y) (x : X) :
    e.toVirtualBiquandleHom x = e x := rfl

/-- Two virtual biquandle equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : VirtualBiquandleEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Bijectivity of a virtual biquandle equivalence. -/
protected theorem bijective (e : VirtualBiquandleEquiv X Y) : Function.Bijective e :=
  EquivLike.bijective e

/-- Injectivity of a virtual biquandle equivalence. -/
protected theorem injective (e : VirtualBiquandleEquiv X Y) : Function.Injective e :=
  EquivLike.injective e

/-- Surjectivity of a virtual biquandle equivalence. -/
protected theorem surjective (e : VirtualBiquandleEquiv X Y) : Function.Surjective e :=
  EquivLike.surjective e

/-- Every virtual biquandle equivalence preserves `overAct`. -/
@[simp, grind =] theorem map_overAct (e : VirtualBiquandleEquiv X Y) (x y : X) :
    e (overAct x y) = overAct (e x) (e y) := e.toVirtualBiquandleHom.map_overAct x y

/-- Every virtual biquandle equivalence preserves `underAct`. -/
@[simp, grind =] theorem map_underAct (e : VirtualBiquandleEquiv X Y) (y x : X) :
    e (underAct y x) = underAct (e y) (e x) := e.toVirtualBiquandleHom.map_underAct y x

/-- Every virtual biquandle equivalence preserves `unaryAct`. -/
@[simp, grind =] theorem map_unaryAct (e : VirtualBiquandleEquiv X Y) (x : X) :
    e (unaryAct x) = unaryAct (e x) := e.2 x

/-- Every virtual biquandle equivalence preserves `unaryInv`. -/
@[simp, grind =] theorem map_unaryInv (e : VirtualBiquandleEquiv X Y) (x : X) :
    e (unaryInv x) = unaryInv (e x) := e.toVirtualBiquandleHom.map_unaryInv x

/-- Every virtual biquandle equivalence preserves `(overEquiv y).symm`. -/
@[simp, grind =] theorem map_overEquiv_symm (e : VirtualBiquandleEquiv X Y) (x y : X) :
    e ((overEquiv y).symm x) = (overEquiv (e y)).symm (e x) :=
  e.toVirtualBiquandleHom.map_overEquiv_symm x y

/-- Every virtual biquandle equivalence preserves `(underEquiv x).symm`. -/
@[simp, grind =] theorem map_underEquiv_symm (e : VirtualBiquandleEquiv X Y) (y x : X) :
    e ((underEquiv x).symm y) = (underEquiv (e x)).symm (e y) :=
  e.toVirtualBiquandleHom.map_underEquiv_symm y x

/-- Every virtual biquandle equivalence preserves `(switchEquiv _).symm`. -/
@[simp, grind =] theorem map_switchEquiv_symm (e : VirtualBiquandleEquiv X Y) (p : X × X) :
    (e ((switchEquiv X).symm p).1, e ((switchEquiv X).symm p).2) =
      (switchEquiv Y).symm (e p.1, e p.2) :=
  e.toVirtualBiquandleHom.map_switchEquiv_symm p

/-- Every virtual biquandle equivalence preserves `(diagEquiv _).symm`. -/
@[simp, grind =] theorem map_diagEquiv_symm (e : VirtualBiquandleEquiv X Y) (x : X) :
    e ((diagEquiv X).symm x) = (diagEquiv Y).symm (e x) :=
  e.toVirtualBiquandleHom.map_diagEquiv_symm x

/-- Every virtual biquandle equivalence preserves `PaperLib.Biquandle.ybeOp₁`. -/
@[simp, grind =] theorem map_ybeOp₁ (e : VirtualBiquandleEquiv X Y) (x y : X) :
    e (ybeOp₁ x y) = ybeOp₁ (e x) (e y) := e.toVirtualBiquandleHom.map_ybeOp₁ x y

/-- Every virtual biquandle equivalence preserves `PaperLib.Biquandle.ybeOp₂`. -/
@[simp, grind =] theorem map_ybeOp₂ (e : VirtualBiquandleEquiv X Y) (x y : X) :
    e (ybeOp₂ x y) = ybeOp₂ (e x) (e y) := e.toVirtualBiquandleHom.map_ybeOp₂ x y

/-- Every virtual biquandle equivalence commutes with `PaperLib.Biquandle.ybeOp`. -/
theorem map_ybeOp (e : VirtualBiquandleEquiv X Y) (p : X × X) :
    (e (ybeOp p).1, e (ybeOp p).2) = ybeOp (e p.1, e p.2) := e.toVirtualBiquandleHom.map_ybeOp p

/-- Every virtual biquandle equivalence preserves `PaperLib.Biquandle.ybeOpInv₁`. -/
@[simp, grind =] theorem map_ybeOpInv₁ (e : VirtualBiquandleEquiv X Y) (x y : X) :
    e (ybeOpInv₁ x y) = ybeOpInv₁ (e x) (e y) := e.toVirtualBiquandleHom.map_ybeOpInv₁ x y

/-- Every virtual biquandle equivalence preserves `PaperLib.Biquandle.ybeOpInv₂`. -/
@[simp, grind =] theorem map_ybeOpInv₂ (e : VirtualBiquandleEquiv X Y) (x y : X) :
    e (ybeOpInv₂ x y) = ybeOpInv₂ (e x) (e y) := e.toVirtualBiquandleHom.map_ybeOpInv₂ x y

/-- Every virtual biquandle equivalence commutes with `PaperLib.Biquandle.ybeOpInv`. -/
theorem map_ybeOpInv (e : VirtualBiquandleEquiv X Y) (p : X × X) :
    (e (ybeOpInv p).1, e (ybeOpInv p).2) = ybeOpInv (e p.1, e p.2) :=
  e.toVirtualBiquandleHom.map_ybeOpInv p

variable (X) in
/-- Identity virtual biquandle equivalence on `X`. -/
@[expose, refl] def refl : VirtualBiquandleEquiv X X := ⟨BiquandleEquiv.refl X, fun _ ↦ rfl⟩

/-- `VirtualBiquandleEquiv X X` is inhabited by `VirtualBiquandleEquiv.refl X`. -/
instance instInhabited : Inhabited (VirtualBiquandleEquiv X X) := ⟨refl X⟩

/-- Evaluation of `VirtualBiquandleEquiv.refl X`. -/
@[simp, grind =] theorem refl_apply (x : X) : refl X x = x := rfl

/-- Function coercion of `VirtualBiquandleEquiv.refl X` is `id`. -/
@[simp] theorem coe_refl : ⇑(refl X) = _root_.id := rfl

/-- Underlying `VirtualBiquandleHom` of `VirtualBiquandleEquiv.refl X` is
`VirtualBiquandleHom.id X`. -/
@[simp] theorem toVirtualBiquandleHom_refl :
    (refl X).toVirtualBiquandleHom = VirtualBiquandleHom.id X := rfl

/-- Inverse virtual biquandle equivalence. -/
@[expose, symm] def symm (e : VirtualBiquandleEquiv X Y) : VirtualBiquandleEquiv Y X :=
  ⟨e.toBiquandleEquiv.symm, fun y ↦ e.toBiquandleEquiv.injective <| by
    change e.toBiquandleEquiv (e.toBiquandleEquiv.symm (unaryAct y)) =
      e.toBiquandleEquiv (unaryAct (e.toBiquandleEquiv.symm y))
    rw [BiquandleEquiv.apply_symm_apply]
    exact ((e.map_unaryAct (e.toBiquandleEquiv.symm y)).trans
      (congrArg unaryAct (e.toBiquandleEquiv.apply_symm_apply y))).symm⟩

/-- Evaluation of `e.symm` agrees with `e.toBiquandleEquiv.symm`. -/
theorem symm_apply_eq_toBiquandleEquiv_symm (e : VirtualBiquandleEquiv X Y) (y : Y) :
    e.symm y = e.toBiquandleEquiv.symm y := rfl

/-- Taking `VirtualBiquandleEquiv.symm` twice recovers `e`. -/
@[simp, grind =] theorem symm_symm (e : VirtualBiquandleEquiv X Y) : e.symm.symm = e := rfl

/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : VirtualBiquandleEquiv X Y) (x : X) :
    e.symm (e x) = x := e.1.symm_apply_apply x

/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : VirtualBiquandleEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.1.apply_symm_apply y

/-- Inverse of `VirtualBiquandleEquiv.refl X` is itself. -/
@[simp] theorem refl_symm : (refl X).symm = refl X := rfl

/-- Characterization of `e.symm y = x` as `y = e x`. -/
theorem symm_apply_eq (e : VirtualBiquandleEquiv X Y) {y : Y} {x : X} :
    e.symm y = x ↔ y = e x := e.1.symm_apply_eq

/-- Characterization of `x = e.symm y` as `e x = y`. -/
theorem eq_symm_apply (e : VirtualBiquandleEquiv X Y) {y : Y} {x : X} :
    x = e.symm y ↔ e x = y := e.1.eq_symm_apply

/-- Composition of virtual biquandle equivalences in diagram order
(`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose, trans]
def trans (e₁ : VirtualBiquandleEquiv X Y) (e₂ : VirtualBiquandleEquiv Y Z) :
    VirtualBiquandleEquiv X Z :=
  ⟨e₁.1.trans e₂.1, fun x ↦ by
    change e₂ (e₁ (unaryAct x)) = unaryAct (e₂ (e₁ x))
    rw [e₁.map_unaryAct, e₂.map_unaryAct]⟩

/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : VirtualBiquandleEquiv X Y)
    (e₂ : VirtualBiquandleEquiv Y Z) (x : X) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Function coercion of `e₁.trans e₂` is `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : VirtualBiquandleEquiv X Y) (e₂ : VirtualBiquandleEquiv Y Z) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Underlying `VirtualBiquandleHom` of `e₁.trans e₂`. -/
@[simp] theorem toVirtualBiquandleHom_trans (e₁ : VirtualBiquandleEquiv X Y)
    (e₂ : VirtualBiquandleEquiv Y Z) :
    (e₁.trans e₂).toVirtualBiquandleHom =
      e₂.toVirtualBiquandleHom.comp e₁.toVirtualBiquandleHom := rfl

/-- Evaluation of `(e₁.trans e₂).symm`. -/
@[simp] theorem symm_trans_apply (e₁ : VirtualBiquandleEquiv X Y)
    (e₂ : VirtualBiquandleEquiv Y Z) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Right identity law for `VirtualBiquandleEquiv.trans`. -/
@[simp, grind =] theorem trans_refl (e : VirtualBiquandleEquiv X Y) : e.trans (refl Y) = e := by
  ext x; rfl

/-- Left identity law for `VirtualBiquandleEquiv.trans`. -/
@[simp, grind =] theorem refl_trans (e : VirtualBiquandleEquiv X Y) : (refl X).trans e = e := by
  ext x; rfl

/-- Associativity of `VirtualBiquandleEquiv.trans`. -/
theorem trans_assoc (e₁ : VirtualBiquandleEquiv X Y) (e₂ : VirtualBiquandleEquiv Y Z)
    (e₃ : VirtualBiquandleEquiv Z W) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

/-- Composing `e.symm` followed by `e` yields `VirtualBiquandleEquiv.refl Y`. -/
@[simp, grind =] theorem symm_trans_self (e : VirtualBiquandleEquiv X Y) :
    e.symm.trans e = refl Y := by ext y; simp

/-- Composing `e` followed by `e.symm` yields `VirtualBiquandleEquiv.refl X`. -/
@[simp, grind =] theorem self_trans_symm (e : VirtualBiquandleEquiv X Y) :
    e.trans e.symm = refl X := by ext x; simp

/-- Upgrades a bijective `VirtualBiquandleHom` to a `VirtualBiquandleEquiv`. -/
@[expose]
noncomputable def ofBijective (f : VirtualBiquandleHom X Y) (hf : Function.Bijective f) :
    VirtualBiquandleEquiv X Y :=
  ⟨BiquandleEquiv.ofBijective f.1 hf, f.2⟩

/-- Evaluation of `VirtualBiquandleEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : VirtualBiquandleHom X Y)
    (hf : Function.Bijective f) (x : X) : ofBijective f hf x = f x := rfl

/-- Underlying `VirtualBiquandleHom` of `VirtualBiquandleEquiv.ofBijective` is `f`. -/
@[simp] theorem toVirtualBiquandleHom_ofBijective (f : VirtualBiquandleHom X Y)
    (hf : Function.Bijective f) : (ofBijective f hf).toVirtualBiquandleHom = f := by ext x; rfl

end

section AutGroup

variable {X : Type*} [VirtualBiquandle X]

/-- Automorphism group `VirtualBiquandleEquiv X X` with **diagram-order** multiplication matching
`BiquandleEquiv.trans`: `(e₁ * e₂) x = e₂ (e₁ x)` (`e₁.trans e₂`), `1 = refl X`, and
`e⁻¹ = e.symm`. -/
instance instGroup : Group (VirtualBiquandleEquiv X X) where
  mul e₁ e₂ := e₁.trans e₂
  one := refl X
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := symm_trans_self

/-- Diagram-order multiplication formula `(e₁ * e₂) x = e₂ (e₁ x)`. -/
@[simp, grind =] theorem mul_apply (e₁ e₂ : VirtualBiquandleEquiv X X) (x : X) :
    (e₁ * e₂) x = e₂ (e₁ x) := rfl

/-- Evaluation of the identity automorphism `1 : VirtualBiquandleEquiv X X`. -/
@[simp, grind =] theorem one_apply (x : X) :
    (1 : VirtualBiquandleEquiv X X) x = x := rfl

/-- Evaluation of the inverse automorphism `e⁻¹ : VirtualBiquandleEquiv X X`. -/
@[simp, grind =] theorem inv_apply (e : VirtualBiquandleEquiv X X) (x : X) :
    e⁻¹ x = e.symm x := rfl

/-- Definitional identity `e₁ * e₂ = e₁.trans e₂` in `VirtualBiquandleEquiv X X`. -/
@[grind =] theorem mul_eq_trans (e₁ e₂ : VirtualBiquandleEquiv X X) :
    e₁ * e₂ = e₁.trans e₂ := rfl

/-- Definitional identity `1 = VirtualBiquandleEquiv.refl X`. -/
theorem one_eq_refl : (1 : VirtualBiquandleEquiv X X) = refl X := rfl

/-- Definitional identity `e⁻¹ = e.symm` in `VirtualBiquandleEquiv X X`. -/
theorem inv_eq_symm (e : VirtualBiquandleEquiv X X) : e⁻¹ = e.symm := rfl

end AutGroup

end VirtualBiquandleEquiv

/-! ### Twisted Biquandles `Twisted X` ($VR(x, y) = (R_1(x, f y), R_2(f^{-1} x, y))$) -/

/-- Type wrapper equipping a virtual biquandle `X` with the Elhamdadi--Singh **twisted biquandle**
structure (`overAct x y = f⁻¹ (x^y)`, `underAct y x = f⁻¹ (y_x)`), whose Yang--Baxter operator is
$VR(x, y) = (R_1(x, f(y)),\; R_2(f^{-1}(x), y))$. -/
@[ext]
structure Twisted (X : Type*) [VirtualBiquandle X] where
  /-- Wraps an element of `X` into `PaperLib.Biquandle.Twisted X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Twisted

section Carrier

variable {X : Type*} [VirtualBiquandle X]

/-- Extracting `val` after `ofVal` returns the original element of `X`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal x : Twisted X).val = x := rfl

/-- Wrapping `val` in `ofVal` recovers the element of `Twisted X`. -/
@[simp] theorem ofVal_val (x : Twisted X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `PaperLib.Biquandle.Twisted X` and `X`. -/
@[expose] def equiv : Twisted X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Twisted.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : Twisted X) : equiv X x = x.val := rfl

/-- Evaluation of `(Twisted.equiv).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

/-- `Twisted X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (Twisted X) := h.map ofVal

/-- `Twisted X` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (Twisted X) := ⟨ofVal default⟩

/-- `Twisted X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (Twisted X) :=
  (equiv X).symm.injective.nontrivial

/-- `Twisted X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (Twisted X) := Finite.of_equiv X (equiv X).symm

/-- `Fintype` instance on `Twisted X` inherited from `X`. -/
instance instFintype [Fintype X] : Fintype (Twisted X) := Fintype.ofEquiv X (equiv X).symm

/-- `DecidableEq` instance on `Twisted X` inherited from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (Twisted X) := (equiv X).decidableEq

end Carrier

section BiquandleAndVirtual

variable {X : Type*} [VirtualBiquandle X]

/-- Twisted biquandle structure on `PaperLib.Biquandle.Twisted X` with
`overAct x y = ofVal (unaryInv (overAct x.val y.val))` and
`underAct y x = ofVal (unaryInv (underAct y.val x.val))`. -/
instance instBiquandle : Biquandle (Twisted X) where
  overAct x y := ofVal (unaryInv (overAct x.val y.val))
  underAct y x := ofVal (unaryInv (underAct y.val x.val))
  isBiquandle := by
    refine ⟨fun x ↦ Twisted.ext (congrArg unaryInv (diag_eq x.val)),
      ⟨fun y ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun x ↦ ofVal ((overEquiv y.val).symm (unaryAct x.val)),
            fun x ↦ Twisted.ext (by
              dsimp only; rw [unaryAct_unaryInv, overEquiv_symm_overAct]),
            fun x ↦ Twisted.ext (by
              dsimp only; rw [overAct_overEquiv_symm, unaryInv_unaryAct])⟩,
        fun x ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun y ↦ ofVal ((underEquiv x.val).symm (unaryAct y.val)),
            fun y ↦ Twisted.ext (by
              dsimp only; rw [unaryAct_unaryInv, underEquiv_symm_underAct]),
            fun y ↦ Twisted.ext (by
              dsimp only; rw [underAct_underEquiv_symm, unaryInv_unaryAct])⟩,
        Function.bijective_iff_has_inverse.mpr
          ⟨fun p ↦ (ofVal ((switchEquiv X).symm (unaryAct p.1.val, unaryAct p.2.val)).1,
              ofVal ((switchEquiv X).symm (unaryAct p.1.val, unaryAct p.2.val)).2),
            fun ⟨x, y⟩ ↦ Prod.ext
              (Twisted.ext (by
                dsimp only; rw [unaryAct_unaryInv, unaryAct_unaryInv, switchEquiv_symm_pair]))
              (Twisted.ext (by
                dsimp only; rw [unaryAct_unaryInv, unaryAct_unaryInv, switchEquiv_symm_pair])),
            fun ⟨u, v⟩ ↦ Prod.ext
              (Twisted.ext (by
                dsimp only; rw [underAct_switchEquiv_symm, unaryInv_unaryAct]))
              (Twisted.ext (by
                dsimp only; rw [overAct_switchEquiv_symm, unaryInv_unaryAct]))⟩⟩,
      ⟨fun x y z ↦ Twisted.ext (by
          dsimp only
          rw [← unaryInv_overAct, ← unaryInv_overAct, exchange_over_over,
            unaryInv_overAct, unaryInv_underAct]),
        fun x y z ↦ Twisted.ext (by
          dsimp only
          rw [← unaryInv_underAct, ← unaryInv_overAct, exchange_over_under,
            unaryInv_overAct, unaryInv_underAct]),
        fun x y z ↦ Twisted.ext (by
          dsimp only
          rw [← unaryInv_underAct, ← unaryInv_underAct, exchange_under_under,
            unaryInv_underAct, unaryInv_overAct])⟩⟩

/-- Formula for `overAct` on `PaperLib.Biquandle.Twisted X`. -/
@[simp, grind =] theorem overAct_eq (x y : Twisted X) :
    overAct x y = ofVal (unaryInv (overAct x.val y.val)) := rfl

/-- Formula for `underAct` on `PaperLib.Biquandle.Twisted X`. -/
@[simp, grind =] theorem underAct_eq (y x : Twisted X) :
    underAct y x = ofVal (unaryInv (underAct y.val x.val)) := rfl

/-- First component of the twisted Yang--Baxter operator:
$VR_1(x, y) = R_1(x, f(y))$. -/
@[simp, grind =] theorem ybeOp₁_eq (x y : Twisted X) :
    ybeOp₁ x y = ofVal (ybeOp₁ x.val (unaryAct y.val)) := by
  apply (underEquiv x).injective
  rw [underEquiv_apply, underAct_ybeOp₁, underEquiv_apply]
  apply Twisted.ext
  rw [underAct_eq, val_ofVal, underAct_ybeOp₁, unaryInv_unaryAct]

/-- Second component of the twisted Yang--Baxter operator:
$VR_2(x, y) = R_2(f^{-1}(x), y)$. -/
@[simp, grind =] theorem ybeOp₂_eq (x y : Twisted X) :
    ybeOp₂ x y = ofVal (ybeOp₂ (unaryInv x.val) y.val) := by
  rw [ybeOp₂_eq_overAct, ybeOp₁_eq]
  apply Twisted.ext
  simp only [overAct_eq, val_ofVal]
  rw [← ybeOp₂_eq_overAct, unaryInv_ybeOp₂, unaryInv_unaryAct]

/-- Twisted Yang--Baxter $R$-matrix:
$VR(x, y) = (R_1(x, f(y)),\; R_2(f^{-1}(x), y))$. -/
@[simp, grind =] theorem ybeOp_eq (x y : Twisted X) :
    ybeOp (x, y) =
      (ofVal (ybeOp₁ x.val (unaryAct y.val)), ofVal (ybeOp₂ (unaryInv x.val) y.val)) :=
  Prod.ext (ybeOp₁_eq x y) (ybeOp₂_eq x y)

/-- First component of the inverse twisted Yang--Baxter operator:
$\overline{VR}_1(x, y) = \overline{R}_1(x, f(y))$. -/
@[simp, grind =] theorem ybeOpInv₁_eq (x y : Twisted X) :
    ybeOpInv₁ x y = ofVal (ybeOpInv₁ x.val (unaryAct y.val)) := by
  apply (overEquiv x).injective
  rw [overEquiv_apply, overAct_ybeOpInv₁, overEquiv_apply]
  apply Twisted.ext
  rw [overAct_eq, val_ofVal, overAct_ybeOpInv₁, unaryInv_unaryAct]

/-- Second component of the inverse twisted Yang--Baxter operator:
$\overline{VR}_2(x, y) = \overline{R}_2(f^{-1}(x), y)$. -/
@[simp, grind =] theorem ybeOpInv₂_eq (x y : Twisted X) :
    ybeOpInv₂ x y = ofVal (ybeOpInv₂ (unaryInv x.val) y.val) := by
  rw [ybeOpInv₂_eq_underAct, ybeOpInv₁_eq]
  apply Twisted.ext
  simp only [underAct_eq, val_ofVal]
  rw [← ybeOpInv₂_eq_underAct, unaryInv_ybeOpInv₂, unaryInv_unaryAct]

/-- Inverse twisted Yang--Baxter $R$-matrix:
$\overline{VR}(x, y) = (\overline{R}_1(x, f(y)),\; \overline{R}_2(f^{-1}(x), y))$. -/
@[simp, grind =] theorem ybeOpInv_eq (x y : Twisted X) :
    ybeOpInv (x, y) =
      (ofVal (ybeOpInv₁ x.val (unaryAct y.val)), ofVal (ybeOpInv₂ (unaryInv x.val) y.val)) :=
  Prod.ext (ybeOpInv₁_eq x y) (ybeOpInv₂_eq x y)

/-- Virtual biquandle structure on `PaperLib.Biquandle.Twisted X` using the same unary
automorphism $f$. -/
instance instVirtualBiquandle : VirtualBiquandle (Twisted X) where
  unaryEquiv :=
    { toFun := fun x ↦ ofVal (unaryAct x.val)
      invFun := fun x ↦ ofVal (unaryInv x.val)
      left_inv := fun x ↦ Twisted.ext (unaryInv_unaryAct x.val)
      right_inv := fun x ↦ Twisted.ext (unaryAct_unaryInv x.val)
      map_overAct' := fun {x y} ↦ Twisted.ext (by
        simp only [overAct_eq, val_ofVal]
        rw [unaryAct_unaryInv, ← unaryAct_overAct, unaryInv_unaryAct])
      map_underAct' := fun {y x} ↦ Twisted.ext (by
        simp only [underAct_eq, val_ofVal]
        rw [unaryAct_unaryInv, ← unaryAct_underAct, unaryInv_unaryAct]) }

/-- Formula for `unaryAct` on `PaperLib.Biquandle.Twisted X`. -/
@[simp, grind =] theorem unaryAct_eq (x : Twisted X) :
    unaryAct x = ofVal (unaryAct x.val) := rfl

/-- Formula for `unaryInv` on `PaperLib.Biquandle.Twisted X`. -/
@[simp, grind =] theorem unaryInv_eq (x : Twisted X) :
    unaryInv x = ofVal (unaryInv x.val) := rfl

end BiquandleAndVirtual

section Functoriality

variable {X Y Z : Type*} [VirtualBiquandle X] [VirtualBiquandle Y] [VirtualBiquandle Z]

/-- Functorial action of `PaperLib.Biquandle.Twisted` on `VirtualBiquandleHom` returning a
`BiquandleHom`. -/
@[expose]
def mapHom (φ : VirtualBiquandleHom X Y) : BiquandleHom (Twisted X) (Twisted Y) where
  toFun x := ofVal (φ x.val)
  map_overAct' := fun {x y} ↦ Twisted.ext (by
    simp only [overAct_eq, val_ofVal, φ.map_unaryInv, φ.map_overAct])
  map_underAct' := fun {y x} ↦ Twisted.ext (by
    simp only [underAct_eq, val_ofVal, φ.map_unaryInv, φ.map_underAct])

/-- Evaluation of `PaperLib.Biquandle.Twisted.mapHom`. -/
@[simp, grind =] theorem mapHom_apply (φ : VirtualBiquandleHom X Y) (x : Twisted X) :
    mapHom φ x = ofVal (φ x.val) := rfl

/-- `PaperLib.Biquandle.Twisted.mapHom` preserves the identity homomorphism. -/
@[simp] theorem mapHom_id :
    mapHom (VirtualBiquandleHom.id X) = BiquandleHom.id (Twisted X) := by
  ext x; rfl

/-- Composition law for `PaperLib.Biquandle.Twisted.mapHom`. -/
theorem mapHom_comp (ψ : VirtualBiquandleHom Y Z) (φ : VirtualBiquandleHom X Y) :
    mapHom (ψ.comp φ) = (mapHom ψ).comp (mapHom φ) := by
  ext x; rfl

/-- Functorial action of `PaperLib.Biquandle.Twisted` on `VirtualBiquandleHom` returning a
`VirtualBiquandleHom`. -/
@[expose]
def mapVHom (φ : VirtualBiquandleHom X Y) : VirtualBiquandleHom (Twisted X) (Twisted Y) :=
  ⟨mapHom φ, fun x ↦ Twisted.ext (by
    simp only [unaryAct_eq, mapHom_apply, val_ofVal, φ.map_unaryAct])⟩

/-- Evaluation of `PaperLib.Biquandle.Twisted.mapVHom`. -/
@[simp, grind =] theorem mapVHom_apply (φ : VirtualBiquandleHom X Y) (x : Twisted X) :
    mapVHom φ x = ofVal (φ x.val) := rfl

/-- `PaperLib.Biquandle.Twisted.mapVHom` preserves the identity homomorphism. -/
@[simp] theorem mapVHom_id :
    mapVHom (VirtualBiquandleHom.id X) = VirtualBiquandleHom.id (Twisted X) := by
  ext x; rfl

/-- Composition law for `PaperLib.Biquandle.Twisted.mapVHom`. -/
theorem mapVHom_comp (ψ : VirtualBiquandleHom Y Z) (φ : VirtualBiquandleHom X Y) :
    mapVHom (ψ.comp φ) = (mapVHom ψ).comp (mapVHom φ) := by
  ext x; rfl

/-- Functorial action of `PaperLib.Biquandle.Twisted` on `VirtualBiquandleEquiv`. -/
@[expose] def mapEquiv (e : VirtualBiquandleEquiv X Y) :
    VirtualBiquandleEquiv (Twisted X) (Twisted Y) :=
  ⟨{ toFun := fun x ↦ ofVal (e x.val)
     invFun := fun y ↦ ofVal (e.symm y.val)
     left_inv := fun x ↦ Twisted.ext (e.symm_apply_apply x.val)
     right_inv := fun y ↦ Twisted.ext (e.apply_symm_apply y.val)
     map_overAct' := fun {x y} ↦ Twisted.ext (by
       simp only [overAct_eq, val_ofVal, e.map_unaryInv, e.map_overAct])
     map_underAct' := fun {y x} ↦ Twisted.ext (by
       simp only [underAct_eq, val_ofVal, e.map_unaryInv, e.map_underAct]) },
   fun x ↦ Twisted.ext (by
     change e (unaryAct x.val) = unaryAct (e x.val)
     exact e.map_unaryAct x.val)⟩

/-- Evaluation of `PaperLib.Biquandle.Twisted.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_apply (e : VirtualBiquandleEquiv X Y) (x : Twisted X) :
    mapEquiv e x = ofVal (e x.val) := rfl

/-- Evaluation of `(PaperLib.Biquandle.Twisted.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : VirtualBiquandleEquiv X Y) (y : Twisted Y) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl

/-- `PaperLib.Biquandle.Twisted.mapEquiv` preserves `VirtualBiquandleEquiv.refl`. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (VirtualBiquandleEquiv.refl X) = VirtualBiquandleEquiv.refl (Twisted X) :=
  VirtualBiquandleEquiv.ext fun _ ↦ Twisted.ext rfl

/-- Composition law for `PaperLib.Biquandle.Twisted.mapEquiv`. -/
theorem mapEquiv_trans (e₁ : VirtualBiquandleEquiv X Y) (e₂ : VirtualBiquandleEquiv Y Z) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  VirtualBiquandleEquiv.ext fun _ ↦ Twisted.ext rfl

end Functoriality

end Twisted

/-! ### Virtual Structures on Wada and Linear Matrix/Scalar Biquandles -/

namespace Wada

/-- Any group automorphism `f : G ≃* G` equips `PaperLib.Biquandle.Wada G` with a `VirtualBiquandle`
structure. -/
@[expose, instance_reducible]
def virtualBiquandle {G : Type*} [Group G] (f : G ≃* G) : VirtualBiquandle (Wada G) :=
  VirtualBiquandle.ofBiquandleEquiv
    { toFun := fun x ↦ ofVal (f x.val)
      invFun := fun x ↦ ofVal (f.symm x.val)
      left_inv := fun x ↦ Wada.ext (f.symm_apply_apply x.val)
      right_inv := fun x ↦ Wada.ext (f.apply_symm_apply x.val)
      map_overAct' := fun {x y} ↦ Wada.ext (by simp)
      map_underAct' := fun {y x} ↦ Wada.ext (by simp) }

/-- Formula for `unaryAct` on `Wada.virtualBiquandle`. -/
@[simp] theorem virtualBiquandle_unaryAct {G : Type*} [Group G] (f : G ≃* G) (x : Wada G) :
    @unaryAct (Wada G) (virtualBiquandle f) x = ofVal (f x.val) := rfl

/-- Formula for `unaryInv` on `Wada.virtualBiquandle`. -/
@[simp] theorem virtualBiquandle_unaryInv {G : Type*} [Group G] (f : G ≃* G) (x : Wada G) :
    @unaryInv (Wada G) (virtualBiquandle f) x = ofVal (f.symm x.val) := rfl

end Wada

namespace LinearMatrix

section Virtual

variable {k : Type*} [CommRing k] {m : Type*} [Fintype m] [DecidableEq m]
  {A B : Matrix m m k} {hA : IsUnit A} {hB : IsUnit B} {hcomm : A * B = B * A}
  {hrel : (1 - A) * (1 - B) = 0}

omit [Fintype m] in
private lemma matrix_map_one (f : k ≃+* k) : (1 : Matrix m m k).map f = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite f]

omit [DecidableEq m] in
private lemma matrix_map_mul (f : k ≃+* k) (M N : Matrix m m k) :
    (M * N).map f = M.map f * N.map f := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

omit [Fintype m] [DecidableEq m] in
private lemma matrix_map_sub (f : k ≃+* k) (M N : Matrix m m k) :
    (M - N).map f = M.map f - N.map f := by
  ext i j
  simp [map_sub]

omit [DecidableEq m] in
private lemma matrix_map_mulVec (f : k ≃+* k) (M : Matrix m m k) (v : m → k) (i : m) :
    f (M.mulVec v i) = (M.map f).mulVec (fun j ↦ f (v j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

private lemma matrix_map_invA (f : k ≃+* k) (hfA : A.map f = A) :
    (↑hA.unit⁻¹ : Matrix m m k).map f = ↑hA.unit⁻¹ := by
  have h1 : (↑hA.unit⁻¹ : Matrix m m k) * A = 1 :=
    calc (↑hA.unit⁻¹ : Matrix m m k) * A
        = (↑hA.unit⁻¹ : Matrix m m k) * (hA.unit : Matrix m m k) := by rw [hA.unit_spec]
      _ = 1 := Units.inv_mul hA.unit
  have h2 := congrArg (fun M : Matrix m m k ↦ M.map f) h1
  rw [matrix_map_mul, matrix_map_one, hfA] at h2
  calc (↑hA.unit⁻¹ : Matrix m m k).map f
      = ((↑hA.unit⁻¹ : Matrix m m k).map f) * (A * ↑hA.unit⁻¹) := by
          have hA1 : A * (↑hA.unit⁻¹ : Matrix m m k) = 1 :=
            calc A * (↑hA.unit⁻¹ : Matrix m m k)
                = (hA.unit : Matrix m m k) * ↑hA.unit⁻¹ := by rw [hA.unit_spec]
              _ = 1 := Units.mul_inv hA.unit
          rw [hA1, Matrix.mul_one]
    _ = (((↑hA.unit⁻¹ : Matrix m m k).map f) * A) * (↑hA.unit⁻¹ : Matrix m m k) := by
          rw [Matrix.mul_assoc]
    _ = ↑hA.unit⁻¹ := by rw [h2, Matrix.one_mul]

/-- Any ring automorphism `f : k ≃+* k` fixing `A` and `B` entrywise (`A.map f = A`,
`B.map f = B`) equips `PaperLib.Biquandle.LinearMatrix` with a `VirtualBiquandle` structure. -/
@[expose, instance_reducible]
noncomputable def virtualBiquandle (f : k ≃+* k) (hfA : A.map f = A) (hfB : B.map f = B) :
    VirtualBiquandle (LinearMatrix k m A B hA hB hcomm hrel) :=
  VirtualBiquandle.ofBiquandleEquiv
    { toFun := fun x ↦ ofVal (fun i ↦ f (x.val i))
      invFun := fun x ↦ ofVal (fun i ↦ f.symm (x.val i))
      left_inv := fun x ↦ LinearMatrix.ext (funext fun i ↦ f.symm_apply_apply (x.val i))
      right_inv := fun x ↦ LinearMatrix.ext (funext fun i ↦ f.apply_symm_apply (x.val i))
      map_overAct' := fun {x y} ↦ LinearMatrix.ext <| funext fun i ↦ by
        simp only [overAct_eq, val_ofVal, Pi.add_apply, map_add, matrix_map_mulVec,
          matrix_map_sub, matrix_map_one, hfB]
      map_underAct' := fun {y x} ↦ LinearMatrix.ext <| funext fun i ↦ by
        simp only [underAct_eq, val_ofVal, Pi.add_apply, map_add, matrix_map_mulVec,
          matrix_map_sub, matrix_map_one, matrix_map_invA f hfA] }

/-- Formula for `unaryAct` on `LinearMatrix.virtualBiquandle`. -/
@[simp] theorem virtualBiquandle_unaryAct (f : k ≃+* k) (hfA : A.map f = A) (hfB : B.map f = B)
    (x : LinearMatrix k m A B hA hB hcomm hrel) :
    @unaryAct _ (virtualBiquandle f hfA hfB) x = ofVal (fun i ↦ f (x.val i)) := rfl

/-- Formula for `unaryInv` on `LinearMatrix.virtualBiquandle`. -/
@[simp] theorem virtualBiquandle_unaryInv (f : k ≃+* k) (hfA : A.map f = A) (hfB : B.map f = B)
    (x : LinearMatrix k m A B hA hB hcomm hrel) :
    @unaryInv _ (virtualBiquandle f hfA hfB) x = ofVal (fun i ↦ f.symm (x.val i)) := rfl

end Virtual

end LinearMatrix

namespace LinearScalar

section Virtual

variable {k : Type*} [CommRing k] {α β : k} {hα : IsUnit α} {hβ : IsUnit β}
  {hαβ : (1 - α) * (1 - β) = 0}

/-- Exact characterization of when a ring automorphism `f : k ≃+* k` is a biquandle automorphism
of `PaperLib.Biquandle.LinearScalar k α β hα hβ hαβ`: it holds if and only if `f α = α` and
`f β = β`. -/
theorem isBiquandleHom_ringEquiv_iff (f : k ≃+* k) :
    IsBiquandleHom
        (overAct (X := LinearScalar k α β hα hβ hαβ)) underAct overAct underAct
        (fun x : LinearScalar k α β hα hβ hαβ ↦
          (ofVal (f x.val) : LinearScalar k α β hα hβ hαβ)) ↔
      f α = α ∧ f β = β := by
  constructor
  · rintro ⟨ho, hu⟩
    have hβ0 : f β = β := by
      have h := congrArg val (ho (ofVal 1) (ofVal 0))
      simpa [overAct_eq] using h
    have hinvα : f (↑hα.unit⁻¹ : k) = ↑hα.unit⁻¹ := by
      have h := congrArg val (hu (ofVal 1) (ofVal 0))
      simpa [underAct_eq] using h
    have hα0 : f α = α := by
      have h1 : (↑hα.unit⁻¹ : k) * α = 1 :=
        calc (↑hα.unit⁻¹ : k) * α = (↑hα.unit⁻¹ : k) * (hα.unit : k) := by rw [hα.unit_spec]
          _ = 1 := Units.inv_mul hα.unit
      have h2 := congrArg f h1
      rw [map_mul, map_one, hinvα] at h2
      calc f α = (α * (↑hα.unit⁻¹ : k)) * f α := by
            rw [mul_comm α, h1, one_mul]
        _ = α * ((↑hα.unit⁻¹ : k) * f α) := mul_assoc _ _ _
        _ = α := by rw [h2, mul_one]
    exact ⟨hα0, hβ0⟩
  · rintro ⟨hfα, hfβ⟩
    have hinvα : f (↑hα.unit⁻¹ : k) = ↑hα.unit⁻¹ := by
      have h1 : (↑hα.unit⁻¹ : k) * α = 1 :=
        calc (↑hα.unit⁻¹ : k) * α = (↑hα.unit⁻¹ : k) * (hα.unit : k) := by rw [hα.unit_spec]
          _ = 1 := Units.inv_mul hα.unit
      have h2 := congrArg f h1
      rw [map_mul, map_one, hfα] at h2
      calc f (↑hα.unit⁻¹ : k)
          = f (↑hα.unit⁻¹ : k) * (α * (↑hα.unit⁻¹ : k)) := by
              rw [mul_comm α, h1, mul_one]
        _ = (f (↑hα.unit⁻¹ : k) * α) * (↑hα.unit⁻¹ : k) := (mul_assoc _ _ _).symm
        _ = ↑hα.unit⁻¹ := by rw [h2, one_mul]
    refine ⟨fun x y ↦ LinearScalar.ext ?_, fun y x ↦ LinearScalar.ext ?_⟩
    · simp [overAct_eq, hfβ]
    · simp [underAct_eq, hinvα]

/-- Any ring automorphism `f : k ≃+* k` fixing `α` and `β` (`hfα : f α = α`, `hfβ : f β = β`)
equips `PaperLib.Biquandle.LinearScalar` with a `VirtualBiquandle` structure. -/
@[expose, instance_reducible]
noncomputable def virtualBiquandle (f : k ≃+* k) (hfα : f α = α) (hfβ : f β = β) :
    VirtualBiquandle (LinearScalar k α β hα hβ hαβ) :=
  let hhom := (isBiquandleHom_ringEquiv_iff f).mpr ⟨hfα, hfβ⟩
  VirtualBiquandle.ofBiquandleEquiv
    { toFun := fun x ↦ ofVal (f x.val)
      invFun := fun x ↦ ofVal (f.symm x.val)
      left_inv := fun x ↦ LinearScalar.ext (f.symm_apply_apply x.val)
      right_inv := fun x ↦ LinearScalar.ext (f.apply_symm_apply x.val)
      map_overAct' := fun {x y} ↦ hhom.1 x y
      map_underAct' := fun {y x} ↦ hhom.2 y x }

/-- Formula for `unaryAct` on `LinearScalar.virtualBiquandle`. -/
@[simp] theorem virtualBiquandle_unaryAct (f : k ≃+* k) (hfα : f α = α) (hfβ : f β = β)
    (x : LinearScalar k α β hα hβ hαβ) :
    @unaryAct _ (virtualBiquandle f hfα hfβ) x = ofVal (f x.val) := rfl

/-- Formula for `unaryInv` on `LinearScalar.virtualBiquandle`. -/
@[simp] theorem virtualBiquandle_unaryInv (f : k ≃+* k) (hfα : f α = α) (hfβ : f β = β)
    (x : LinearScalar k α β hα hβ hαβ) :
    @unaryInv _ (virtualBiquandle f hfα hfβ) x = ofVal (f.symm x.val) := rfl

end Virtual

end LinearScalar

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

/-- Positive witness of a nontrivial virtual biquandle with nontrivial unary automorphism
(`Wada (Equiv.Perm (Fin 3))` with conjugation by `Equiv.swap 0 1`), where `Twisted.ybeOp`
strictly differs from the untwisted `ybeOp` under the canonical `Twisted.equiv`, together with a
fixed-parameter `LinearScalar` virtual biquandle on `ZMod 3 × ZMod 3`. -/
theorem exists_nontrivial_virtualBiquandle :
    (∃ (X : Type) (_ : VirtualBiquandle X) (_ : Nontrivial X),
      (∃ x : X, unaryAct x ≠ x) ∧
        (∃ x y : X, Prod.map (Twisted.equiv X) (Twisted.equiv X)
            (ybeOp (Twisted.ofVal x, Twisted.ofVal y)) ≠ ybeOp (x, y))) ∧
    (∃ (k : Type) (_ : CommRing k) (_ : Nontrivial k) (α β : k)
      (hα : IsUnit α) (hβ : IsUnit β) (hαβ : (1 - α) * (1 - β) = 0)
      (f : k ≃+* k) (hfα : f α = α) (hfβ : f β = β),
      IsVirtualBiquandle
        (overAct (X := LinearScalar k α β hα hβ hαβ))
        underAct
        (@unaryAct _ (LinearScalar.virtualBiquandle f hfα hfβ)) ∧
        ∃ a : k, f a ≠ a) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) := MulAut.conj σ
  let instV : VirtualBiquandle (Wada (Equiv.Perm (Fin 3))) := Wada.virtualBiquandle f
  refine ⟨⟨Wada (Equiv.Perm (Fin 3)), instV, inferInstance, ?_, ?_⟩, ?_⟩
  · refine ⟨Wada.ofVal τ, fun h ↦ ?_⟩
    exact absurd (congrArg Wada.val h) (by decide)
  · refine ⟨Wada.ofVal 1, Wada.ofVal τ, fun h ↦ ?_⟩
    have h1 := congrArg (fun p ↦ (Prod.fst p).val) h
    simp only [Prod.map_apply, Twisted.ybeOp_eq, Twisted.equiv_apply,
      Wada.ybeOp_eq, Wada.ybeOp₁_eq, Wada.virtualBiquandle_unaryAct] at h1
    change (1 : Equiv.Perm (Fin 3))⁻¹ * (f τ)⁻¹ * 1 =
      (1 : Equiv.Perm (Fin 3))⁻¹ * τ⁻¹ * 1 at h1
    simp only [inv_one, one_mul, mul_one, inv_inj] at h1
    revert h1; decide
  · let swapRing : ZMod 3 × ZMod 3 ≃+* ZMod 3 × ZMod 3 :=
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := Prod.swap_swap
        right_inv := Prod.swap_swap
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have h1 : IsUnit ((1, 1) : ZMod 3 × ZMod 3) := ⟨1, rfl⟩
    have h2 : IsUnit ((2, 2) : ZMod 3 × ZMod 3) :=
      ⟨⟨(2, 2), (2, 2), by decide, by decide⟩, rfl⟩
    have hrel : (1 - ((1, 1) : ZMod 3 × ZMod 3)) * (1 - (2, 2)) = 0 := by decide
    have hnt : Nontrivial (ZMod 3 × ZMod 3) := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
    exact ⟨ZMod 3 × ZMod 3, inferInstance, hnt, (1, 1), (2, 2), h1, h2, hrel,
      swapRing, rfl, rfl,
      @isVirtualBiquandle _
        (LinearScalar.virtualBiquandle (hα := h1) (hβ := h2) (hαβ := hrel) swapRing rfl rfl),
      (0, 1), by decide⟩

/-- Negative witness refuting the unguarded linear scalar virtual biquandle claim: on
`ZMod 3 × ZMod 3` with $\alpha = (1, 1)$ and $\beta = (1, 2)$, the coordinate-swap ring
automorphism $f(x, y) = (y, x)$ fails $f(\beta) = \beta$, and hence fails to preserve
`overAct` (so it does not define a virtual biquandle). -/
theorem exists_nontrivial_not_virtualBiquandle_linearScalar :
    ∃ (k : Type) (_ : CommRing k) (_ : Nontrivial k) (α β : k)
      (hα : IsUnit α) (hβ : IsUnit β) (hαβ : (1 - α) * (1 - β) = 0)
      (f : k ≃+* k),
      ¬ IsVirtualBiquandle
        (overAct (X := LinearScalar k α β hα hβ hαβ))
        underAct
        (fun x : LinearScalar k α β hα hβ hαβ ↦ LinearScalar.ofVal (f x.val)) := by
  let swapRing : ZMod 3 × ZMod 3 ≃+* ZMod 3 × ZMod 3 :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hα : IsUnit ((1, 1) : ZMod 3 × ZMod 3) := ⟨1, rfl⟩
  have hβ : IsUnit ((1, 2) : ZMod 3 × ZMod 3) :=
    ⟨⟨(1, 2), (1, 2), by decide, by decide⟩, rfl⟩
  have hαβ : (1 - ((1, 1) : ZMod 3 × ZMod 3)) * (1 - (1, 2)) = 0 := by decide
  have hnt : Nontrivial (ZMod 3 × ZMod 3) := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
  refine ⟨ZMod 3 × ZMod 3, inferInstance, hnt, (1, 1), (1, 2), hα, hβ, hαβ, swapRing, ?_⟩
  rw [isVirtualBiquandle_iff]
  rintro ⟨_, _, hhom⟩
  have h := (LinearScalar.isBiquandleHom_ringEquiv_iff (hα := hα) (hβ := hβ)
    (hαβ := hαβ) swapRing).mp hhom
  exact absurd h.2 (by decide)

end PaperLib.Biquandle
