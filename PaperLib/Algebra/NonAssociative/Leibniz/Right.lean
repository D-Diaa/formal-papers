module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Right Leibniz Algebras, Derivations, Local Maps, and Lower Central Series

Right Leibniz rings and algebras over arbitrary commutative rings, Lie bridges, bundled
homomorphisms, equivalences, and derivations, local derivations and local automorphisms,
lower central series and nilpotency class, right annihilator and two-sided center, central maps,
rank-one derivations and shear automorphisms, and 2-dimensional non-Lie nilpotent witnesses.

## Main declarations

- `RightLeibnizRing`, `RightLeibnizAlgebra`, `RightLeibnizRing.toLieRingOfLieSelf`,
  `LieRing.toRightLeibnizRing`, `LieAlgebra.toRightLeibnizAlgebra`.
- `RightLeibnizHom`, `RightLeibnizEquiv`, `RightLeibnizDerivation`,
  `RightLeibnizAlgebra.rightMul`, `RightLeibnizAlgebra.rightMulDeriv`.
- `RightLeibnizAlgebra.IsLocalDerivation`, `RightLeibnizAlgebra.IsProperLocalDerivation`,
  `RightLeibnizAlgebra.IsLocalAutomorphism`, `RightLeibnizAlgebra.IsProperLocalAutomorphism`.
- `RightLeibnizAlgebra.bracketSubmodule`, `RightLeibnizAlgebra.lowerCentralSeries`,
  `RightLeibnizAlgebra.IsNilpotent`, `RightLeibnizAlgebra.IsAbelian`,
  `RightLeibnizAlgebra.nilpotencyClass`, `RightLeibnizAlgebra.rightAnnihilator`,
  `RightLeibnizAlgebra.center`.
- `RightLeibnizAlgebra.exists_derivation_eq_of_range_le_center_iff`,
  `RightLeibnizAlgebra.rankOneDeriv`, `RightLeibnizAlgebra.rankOneShear`, `RightLeibnizWitness`.
-/

@[expose] public section

universe u v w w₁

/-! ### Right Leibniz rings, algebras, and Lie bridges -/

/-- A right Leibniz ring is an additive commutative group equipped with a bi-additive bracket
satisfying `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆`. -/
class RightLeibnizRing (A : Type*) extends AddCommGroup A, Bracket A A where
  /-- Additivity of the right Leibniz bracket in its first argument. -/
  protected add_lie : ∀ x y z : A, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  /-- Additivity of the right Leibniz bracket in its second argument. -/
  protected lie_add : ∀ x y z : A, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  /-- The right Leibniz identity: right multiplication by any element is a derivation. -/
  protected lie_leibniz : ∀ x y z : A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆

/-- A right Leibniz algebra over a commutative ring `R` is a right Leibniz ring carrying an
`R`-module structure for which the bracket is `R`-bilinear. -/
@[ext]
class RightLeibnizAlgebra (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A]
    extends Module R A where
  /-- Compatibility of the right Leibniz bracket with scalar multiplication on the left. -/
  protected smul_lie : ∀ (r : R) (x y : A), ⁅r • x, y⁆ = r • ⁅x, y⁆
  /-- Compatibility of the right Leibniz bracket with scalar multiplication on the right. -/
  protected lie_smul : ∀ (r : R) (x y : A), ⁅x, r • y⁆ = r • ⁅x, y⁆

attribute [simp] RightLeibnizRing.add_lie RightLeibnizRing.lie_add
attribute [simp] RightLeibnizAlgebra.smul_lie RightLeibnizAlgebra.lie_smul

namespace RightLeibnizRing

variable {A : Type*} [RightLeibnizRing A]

@[simp] theorem zero_lie (x : A) : ⁅(0 : A), x⁆ = 0 :=
  add_left_cancel (by rw [← RightLeibnizRing.add_lie, zero_add, add_zero])

@[simp] theorem lie_zero (x : A) : ⁅x, (0 : A)⁆ = 0 :=
  add_left_cancel (by rw [← RightLeibnizRing.lie_add, zero_add, add_zero])

@[simp] theorem neg_lie (x y : A) : ⁅-x, y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← RightLeibnizRing.add_lie, neg_add_cancel, zero_lie]

@[simp] theorem lie_neg (x y : A) : ⁅x, -y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← RightLeibnizRing.lie_add, neg_add_cancel, lie_zero]

@[simp] theorem sub_lie (x y z : A) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [sub_eq_add_neg, RightLeibnizRing.add_lie, neg_lie, ← sub_eq_add_neg]

@[simp] theorem lie_sub (x y z : A) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  rw [sub_eq_add_neg, RightLeibnizRing.lie_add, lie_neg, ← sub_eq_add_neg]

@[simp] theorem nsmul_lie (n : ℕ) (x y : A) : ⁅n • x, y⁆ = n • ⁅x, y⁆ :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun a ↦ ⁅a, y⁆, zero_lie y⟩, fun a b ↦ RightLeibnizRing.add_lie a b y⟩ n x

@[simp] theorem lie_nsmul (n : ℕ) (x y : A) : ⁅x, n • y⁆ = n • ⁅x, y⁆ :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun a b ↦ RightLeibnizRing.lie_add x a b⟩ n y

/-- Integer scalar multiplication pulls out of the left argument of a bracket. -/
theorem zsmul_lie (a : ℤ) (x y : A) : ⁅a • x, y⁆ = a • ⁅x, y⁆ :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ ⁅b, y⁆, zero_lie y⟩, fun b c ↦ RightLeibnizRing.add_lie b c y⟩ a x

/-- Integer scalar multiplication pulls out of the right argument of a bracket. -/
theorem lie_zsmul (a : ℤ) (x y : A) : ⁅x, a • y⁆ = a • ⁅x, y⁆ :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun b c ↦ RightLeibnizRing.lie_add x b c⟩ a y

/-- Every right Leibniz ring is canonically a right Leibniz algebra over `ℤ`. -/
instance instRightLeibnizAlgebraInt : RightLeibnizAlgebra ℤ A where
  smul_lie := zsmul_lie
  lie_smul := lie_zsmul

/-- Right multiplication by any element is a derivation of the bracket. -/
theorem lie_right_leibniz (x y z : A) : ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ :=
  eq_add_of_sub_eq' (RightLeibnizRing.lie_leibniz x y z).symm

@[simp] theorem lie_lie_self (x y : A) : ⁅x, ⁅y, y⁆⁆ = 0 := by
  rw [RightLeibnizRing.lie_leibniz, sub_self]

/-- Symmetric brackets annihilate every element from the right in a right Leibniz ring. -/
theorem lie_lie_add_swap (x y z : A) : ⁅x, ⁅y, z⁆ + ⁅z, y⁆⁆ = 0 := by
  rw [RightLeibnizRing.lie_add, RightLeibnizRing.lie_leibniz, RightLeibnizRing.lie_leibniz]; abel

/-- A right Leibniz ring in which all diagonal brackets vanish is a Lie ring. -/
@[instance_reducible]
def toLieRingOfLieSelf (h : ∀ x : A, ⁅x, x⁆ = 0) : LieRing A where
  add_lie := RightLeibnizRing.add_lie
  lie_add := RightLeibnizRing.lie_add
  lie_self := h
  leibniz_lie x y z := by
    have hskew : ∀ a b : A, ⁅a, b⁆ = -⁅b, a⁆ := fun a b ↦ by
      have h0 := h (a + b)
      rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
        h a, h b, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [RightLeibnizRing.lie_leibniz, hskew ⁅x, z⁆ y, sub_neg_eq_add]

end RightLeibnizRing

/-- Every Lie ring is a right Leibniz ring with definitionally identical group and bracket. -/
instance (priority := 100) LieRing.toRightLeibnizRing {A : Type*} [LieRing A] :
    RightLeibnizRing A where
  toAddCommGroup := LieRing.toAddCommGroup
  toBracket := LieRing.toBracket
  add_lie := LieRing.add_lie
  lie_add := LieRing.lie_add
  lie_leibniz x y z := by rw [leibniz_lie, ← lie_skew ⁅x, z⁆ y, sub_neg_eq_add]

/-- Every Lie algebra over `R` is a right Leibniz algebra over `R` with identical `R`-module. -/
instance (priority := 100) LieAlgebra.toRightLeibnizAlgebra {R A : Type*} [CommRing R] [LieRing A]
    [LieAlgebra R A] : RightLeibnizAlgebra R A where
  toModule := LieAlgebra.toModule
  smul_lie := _root_.smul_lie
  lie_smul := LieAlgebra.lie_smul

/-! ### Bundled homomorphisms, equivalences, and derivations -/

/-- An `R`-linear homomorphism of right Leibniz algebras preserving the bracket operation. -/
structure RightLeibnizHom (R : Type u) (A₁ : Type v) (A₂ : Type w) [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂] extends A₁ →ₗ[R] A₂ where
  /-- Compatibility of the underlying map with right Leibniz brackets. -/
  map_lie' : ∀ x y : A₁, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆

namespace RightLeibnizHom
variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁} [CommRing R]
  [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁] [RightLeibnizRing A₂]
  [RightLeibnizAlgebra R A₂] [RightLeibnizRing A₃] [RightLeibnizAlgebra R A₃]
attribute [coe] RightLeibnizHom.toLinearMap

/-- Coercion from a right Leibniz algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (RightLeibnizHom R A₁ A₂) (A₁ →ₗ[R] A₂) :=
  ⟨RightLeibnizHom.toLinearMap⟩

/-- `FunLike` instance on `RightLeibnizHom`. -/
instance instFunLike : FunLike (RightLeibnizHom R A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `RightLeibnizHom`. -/
instance instLinearMapClass : LinearMapClass (RightLeibnizHom R A₁ A₂) R A₁ A₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : RightLeibnizHom R A₁ A₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : RightLeibnizHom R A₁ A₂) :
    ⇑(f : A₁ →ₗ[R] A₂) = f := rfl

@[simp] theorem mk_apply (f : A₁ →ₗ[R] A₂) (h) (x : A₁) :
    (⟨f, h⟩ : RightLeibnizHom R A₁ A₂) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : A₁ →ₗ[R] A₂) (h) :
    ((⟨f, h⟩ : RightLeibnizHom R A₁ A₂) : A₁ →ₗ[R] A₂) = f := rfl

@[simp] theorem map_lie (f : RightLeibnizHom R A₁ A₂) (x y : A₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y

@[ext] theorem ext {f g : RightLeibnizHom R A₁ A₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity right Leibniz algebra homomorphism on `A₁`. -/
def id : RightLeibnizHom R A₁ A₁ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩

/-- The zero homomorphism between right Leibniz algebras. -/
instance instZero : Zero (RightLeibnizHom R A₁ A₂) := ⟨⟨0, fun _ _ ↦ by simp⟩⟩

/-- `RightLeibnizHom R A₁ A₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (RightLeibnizHom R A₁ A₂) := ⟨0⟩

/-- Composition of right Leibniz algebra homomorphisms. -/
def comp (f : RightLeibnizHom R A₂ A₃) (g : RightLeibnizHom R A₁ A₂) : RightLeibnizHom R A₁ A₃ :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp⟩

@[simp, norm_cast] theorem coe_id : ⇑(id : RightLeibnizHom R A₁ A₁) = _root_.id := rfl

theorem id_apply (x : A₁) : (id : RightLeibnizHom R A₁ A₁) x = x := rfl

@[simp] theorem zero_apply (x : A₁) : (0 : RightLeibnizHom R A₁ A₂) x = 0 := rfl

@[simp, norm_cast] theorem coe_comp (f : RightLeibnizHom R A₂ A₃) (g : RightLeibnizHom R A₁ A₂) :
    ⇑(f.comp g) = f ∘ g := rfl

theorem comp_apply (f : RightLeibnizHom R A₂ A₃) (g : RightLeibnizHom R A₁ A₂) (x : A₁) :
    f.comp g x = f (g x) := rfl

@[simp] theorem comp_id (f : RightLeibnizHom R A₁ A₂) : f.comp id = f := rfl

@[simp] theorem id_comp (f : RightLeibnizHom R A₁ A₂) : id.comp f = f := rfl
end RightLeibnizHom

/-- An `R`-linear equivalence of right Leibniz algebras preserving the bracket operation. -/
structure RightLeibnizEquiv (R : Type u) (A₁ : Type v) (A₂ : Type w) [CommRing R]
    [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁]
    [RightLeibnizRing A₂] [RightLeibnizAlgebra R A₂] extends A₁ ≃ₗ[R] A₂ where
  /-- Compatibility of the underlying equivalence with right Leibniz brackets. -/
  map_lie' : ∀ x y : A₁, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆

namespace RightLeibnizEquiv
variable {R : Type u} {A₁ : Type v} {A₂ : Type w} {A₃ : Type w₁} [CommRing R]
  [RightLeibnizRing A₁] [RightLeibnizAlgebra R A₁] [RightLeibnizRing A₂]
  [RightLeibnizAlgebra R A₂] [RightLeibnizRing A₃] [RightLeibnizAlgebra R A₃]
attribute [coe] RightLeibnizEquiv.toLinearEquiv

/-- Reinterprets a `RightLeibnizEquiv` as a `RightLeibnizHom`. -/
def toRightLeibnizHom (e : RightLeibnizEquiv R A₁ A₂) : RightLeibnizHom R A₁ A₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_lie'⟩

/-- Coercion from a right Leibniz algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (RightLeibnizEquiv R A₁ A₂) (A₁ ≃ₗ[R] A₂) :=
  ⟨RightLeibnizEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `RightLeibnizEquiv`. -/
instance instEquivLike : EquivLike (RightLeibnizEquiv R A₁ A₂) A₁ A₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `RightLeibnizEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (RightLeibnizEquiv R A₁ A₂) R A₁ A₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : RightLeibnizEquiv R A₁ A₂) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : RightLeibnizEquiv R A₁ A₂) :
    ⇑(e : A₁ ≃ₗ[R] A₂) = e := rfl

@[simp] theorem coe_toRightLeibnizHom (e : RightLeibnizEquiv R A₁ A₂) :
    ⇑e.toRightLeibnizHom = e := rfl

@[simp] theorem mk_apply (e : A₁ ≃ₗ[R] A₂) (h) (x : A₁) :
    (⟨e, h⟩ : RightLeibnizEquiv R A₁ A₂) x = e x := rfl

@[simp] theorem map_lie (e : RightLeibnizEquiv R A₁ A₂) (x y : A₁) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie' x y

@[ext] theorem ext {e₁ e₂ : RightLeibnizEquiv R A₁ A₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity right Leibniz algebra equivalence on `A₁`. -/
def refl : RightLeibnizEquiv R A₁ A₁ := ⟨LinearEquiv.refl R A₁, fun _ _ ↦ rfl⟩

/-- `RightLeibnizEquiv R A₁ A₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (RightLeibnizEquiv R A₁ A₁) := ⟨refl⟩

/-- Inverse of a right Leibniz algebra equivalence. -/
@[symm] def symm (e : RightLeibnizEquiv R A₁ A₂) : RightLeibnizEquiv R A₂ A₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lie' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm ⁅x, y⁆) = ⁅x, y⁆ := e.toLinearEquiv.apply_symm_apply ⁅x, y⁆
    change e (e.toLinearEquiv.symm ⁅x, y⁆) = e ⁅e.toLinearEquiv.symm x, e.toLinearEquiv.symm y⁆
    rw [hxy, map_lie, hx, hy]

/-- Composition of right Leibniz algebra equivalences. -/
@[trans] def trans (e₁ : RightLeibnizEquiv R A₁ A₂) (e₂ : RightLeibnizEquiv R A₂ A₃) :
    RightLeibnizEquiv R A₁ A₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp⟩

/-- Promotes a bijective right Leibniz algebra homomorphism to a `RightLeibnizEquiv`. -/
noncomputable def ofBijective (f : RightLeibnizHom R A₁ A₂) (hf : Function.Bijective f) :
    RightLeibnizEquiv R A₁ A₂ :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_lie'⟩

@[simp] theorem refl_apply (x : A₁) : (refl : RightLeibnizEquiv R A₁ A₁) x = x := rfl

@[simp] theorem symm_apply_apply (e : RightLeibnizEquiv R A₁ A₂) (x : A₁) :
    RightLeibnizEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : RightLeibnizEquiv R A₁ A₂) (x : A₂) :
    e (RightLeibnizEquiv.symm e x) = x := e.toLinearEquiv.apply_symm_apply x

@[simp] theorem symm_symm (e : RightLeibnizEquiv R A₁ A₂) :
    RightLeibnizEquiv.symm (RightLeibnizEquiv.symm e) = e := rfl

@[simp] theorem trans_apply (e₁ : RightLeibnizEquiv R A₁ A₂) (e₂ : RightLeibnizEquiv R A₂ A₃)
    (x : A₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem self_trans_symm (e : RightLeibnizEquiv R A₁ A₂) :
    e.trans (RightLeibnizEquiv.symm e) = refl := ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : RightLeibnizEquiv R A₁ A₂) :
    (RightLeibnizEquiv.symm e).trans e = refl := ext e.apply_symm_apply

@[simp] theorem ofBijective_apply (f : RightLeibnizHom R A₁ A₂) (hf : Function.Bijective f)
    (x : A₁) : ofBijective f hf x = f x := rfl
end RightLeibnizEquiv

/-- An `R`-linear derivation of a right Leibniz `R`-algebra `A`. -/
structure RightLeibnizDerivation (R : Type u) (A : Type v) [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] extends A →ₗ[R] A where
  /-- The Leibniz derivation identity for the bracket. -/
  leibniz' : ∀ a b : A, toLinearMap ⁅a, b⁆ = ⁅toLinearMap a, b⁆ + ⁅a, toLinearMap b⁆

namespace RightLeibnizDerivation
variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]
attribute [coe] RightLeibnizDerivation.toLinearMap

/-- Coercion from a right Leibniz derivation to its underlying `R`-linear endomorphism. -/
instance instCoeToLinearMap : CoeOut (RightLeibnizDerivation R A) (A →ₗ[R] A) :=
  ⟨RightLeibnizDerivation.toLinearMap⟩

/-- `FunLike` instance on `RightLeibnizDerivation`. -/
instance instFunLike : FunLike (RightLeibnizDerivation R A) A A where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `RightLeibnizDerivation`. -/
instance instLinearMapClass : LinearMapClass (RightLeibnizDerivation R A) R A A where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (D : RightLeibnizDerivation R A) : D.toFun = ⇑D := rfl

@[simp, norm_cast] theorem coe_toLinearMap (D : RightLeibnizDerivation R A) :
    ⇑(D : A →ₗ[R] A) = D := rfl

@[simp] theorem mk_apply (f : A →ₗ[R] A) (h) (x : A) :
    (⟨f, h⟩ : RightLeibnizDerivation R A) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : A →ₗ[R] A) (h) :
    ((⟨f, h⟩ : RightLeibnizDerivation R A) : A →ₗ[R] A) = f := rfl

@[simp] theorem map_lie (D : RightLeibnizDerivation R A) (a b : A) :
    D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ := D.leibniz' a b

@[ext] theorem ext {D₁ D₂ : RightLeibnizDerivation R A} (h : ∀ x, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- The zero derivation of a right Leibniz algebra. -/
instance instZero : Zero (RightLeibnizDerivation R A) := ⟨⟨0, fun _ _ ↦ by simp⟩⟩

/-- Pointwise sum of two right Leibniz derivations. -/
instance instAdd : Add (RightLeibnizDerivation R A) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap + D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.add_apply, coe_toLinearMap, map_lie, RightLeibnizRing.add_lie,
      RightLeibnizRing.lie_add]; abel⟩⟩

/-- Pointwise negation of a right Leibniz derivation. -/
instance instNeg : Neg (RightLeibnizDerivation R A) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.neg_apply, coe_toLinearMap, map_lie, RightLeibnizRing.neg_lie,
      RightLeibnizRing.lie_neg, neg_add]⟩⟩

/-- Pointwise difference of two right Leibniz derivations. -/
instance instSub : Sub (RightLeibnizDerivation R A) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap - D₂.toLinearMap, fun a b ↦ by
    simp only [LinearMap.sub_apply, coe_toLinearMap, map_lie, RightLeibnizRing.sub_lie,
      RightLeibnizRing.lie_sub]; abel⟩⟩

/-- `R`-scalar multiplication on right Leibniz derivations. -/
instance instSMul : SMul R (RightLeibnizDerivation R A) :=
  ⟨fun r D ↦ ⟨r • D.toLinearMap, fun a b ↦ by
    simp only [LinearMap.smul_apply, coe_toLinearMap, map_lie, smul_add,
      RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul]⟩⟩

/-- `AddCommGroup` structure on `RightLeibnizDerivation R A`. -/
instance instAddCommGroup : AddCommGroup (RightLeibnizDerivation R A) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module R` structure on `RightLeibnizDerivation R A`. -/
instance instModule : Module R (RightLeibnizDerivation R A) where
  one_smul _ := ext fun _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul R _

@[simp] theorem zero_apply (x : A) : (0 : RightLeibnizDerivation R A) x = 0 := rfl

@[simp] theorem add_apply (D₁ D₂ : RightLeibnizDerivation R A) (x : A) :
    (D₁ + D₂) x = D₁ x + D₂ x := rfl

@[simp] theorem neg_apply (D : RightLeibnizDerivation R A) (x : A) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D₁ D₂ : RightLeibnizDerivation R A) (x : A) :
    (D₁ - D₂) x = D₁ x - D₂ x := rfl

@[simp] theorem smul_apply (r : R) (D : RightLeibnizDerivation R A) (x : A) :
    (r • D) x = r • D x := rfl

@[simp] theorem toLinearMap_zero : ((0 : RightLeibnizDerivation R A) : A →ₗ[R] A) = 0 := rfl

@[simp] theorem toLinearMap_add (D₁ D₂ : RightLeibnizDerivation R A) :
    ((D₁ + D₂ : _) : A →ₗ[R] A) = (D₁ : A →ₗ[R] A) + D₂ := rfl

@[simp] theorem toLinearMap_neg (D : RightLeibnizDerivation R A) :
    ((-D : _) : A →ₗ[R] A) = -(D : A →ₗ[R] A) := rfl

@[simp] theorem toLinearMap_sub (D₁ D₂ : RightLeibnizDerivation R A) :
    ((D₁ - D₂ : _) : A →ₗ[R] A) = (D₁ : A →ₗ[R] A) - D₂ := rfl

@[simp] theorem toLinearMap_smul (r : R) (D : RightLeibnizDerivation R A) :
    ((r • D : _) : A →ₗ[R] A) = r • (D : A →ₗ[R] A) := rfl
end RightLeibnizDerivation

/-! ### Right multiplication, local derivations, and local automorphisms -/

namespace RightLeibnizAlgebra

section RightMulAndLocalMaps

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Right multiplication `x ↦ ⁅x, z⁆` as an `R`-linear endomorphism of `A`. -/
def rightMul (z : A) : A →ₗ[R] A :=
  ⟨⟨fun x ↦ ⁅x, z⁆, fun x y ↦ RightLeibnizRing.add_lie x y z⟩,
    fun r x ↦ RightLeibnizAlgebra.smul_lie r x z⟩

/-- Right multiplication `x ↦ ⁅x, z⁆` bundled as a `RightLeibnizDerivation R A`. -/
def rightMulDeriv (z : A) : RightLeibnizDerivation R A :=
  ⟨rightMul R A z, fun a b ↦ RightLeibnizRing.lie_right_leibniz a b z⟩

/-- An `R`-linear endomorphism `Δ` is a local derivation if it agrees pointwise with a
derivation. -/
def IsLocalDerivation (Δ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ D : RightLeibnizDerivation R A, Δ x = D x

/-- A proper local derivation is a local derivation that is not a global derivation. -/
def IsProperLocalDerivation (Δ : A →ₗ[R] A) : Prop :=
  IsLocalDerivation R A Δ ∧ ¬ ∃ D : RightLeibnizDerivation R A, (D : A →ₗ[R] A) = Δ

/-- An `R`-linear endomorphism `Φ` is a local automorphism if it agrees pointwise with an
automorphism. -/
def IsLocalAutomorphism (Φ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ φ : RightLeibnizEquiv R A A, Φ x = φ x

/-- A proper local automorphism is a local automorphism that is not a global automorphism. -/
def IsProperLocalAutomorphism (Φ : A →ₗ[R] A) : Prop :=
  IsLocalAutomorphism R A Φ ∧ ¬ ∃ φ : RightLeibnizEquiv R A A, φ.toLinearEquiv.toLinearMap = Φ

variable {R A}

@[simp] theorem rightMul_apply (z x : A) : rightMul R A z x = ⁅x, z⁆ := rfl

@[simp] theorem rightMulDeriv_apply (z x : A) : rightMulDeriv R A z x = ⁅x, z⁆ := rfl

@[simp] theorem toLinearMap_rightMulDeriv (z : A) :
    (rightMulDeriv R A z : A →ₗ[R] A) = rightMul R A z := rfl

theorem isLocalDerivation_iff {Δ : A →ₗ[R] A} :
    IsLocalDerivation R A Δ ↔ ∀ x : A, ∃ D : RightLeibnizDerivation R A, Δ x = D x := Iff.rfl

theorem isProperLocalDerivation_iff {Δ : A →ₗ[R] A} :
    IsProperLocalDerivation R A Δ ↔
      IsLocalDerivation R A Δ ∧ ¬ ∃ D : RightLeibnizDerivation R A, (D : A →ₗ[R] A) = Δ := Iff.rfl

theorem isLocalAutomorphism_iff {Φ : A →ₗ[R] A} :
    IsLocalAutomorphism R A Φ ↔ ∀ x : A, ∃ φ : RightLeibnizEquiv R A A, Φ x = φ x := Iff.rfl

theorem isProperLocalAutomorphism_iff {Φ : A →ₗ[R] A} :
    IsProperLocalAutomorphism R A Φ ↔
      IsLocalAutomorphism R A Φ ∧
        ¬ ∃ φ : RightLeibnizEquiv R A A, φ.toLinearEquiv.toLinearMap = Φ := Iff.rfl

/-- Every global derivation of `A` is a local derivation. -/
theorem isLocalDerivation_of_derivation (D : RightLeibnizDerivation R A) :
    IsLocalDerivation R A (D : A →ₗ[R] A) := fun _ ↦ ⟨D, rfl⟩

/-- The zero endomorphism is a local derivation. -/
theorem isLocalDerivation_zero : IsLocalDerivation R A (0 : A →ₗ[R] A) :=
  isLocalDerivation_of_derivation (0 : RightLeibnizDerivation R A)

/-- The sum of two local derivations is a local derivation. -/
theorem IsLocalDerivation.add {Δ₁ Δ₂ : A →ₗ[R] A} (h₁ : IsLocalDerivation R A Δ₁)
    (h₂ : IsLocalDerivation R A Δ₂) : IsLocalDerivation R A (Δ₁ + Δ₂) := fun x ↦ by
  obtain ⟨D₁, hD₁⟩ := h₁ x; obtain ⟨D₂, hD₂⟩ := h₂ x; exact ⟨D₁ + D₂, by simp [hD₁, hD₂]⟩

/-- The negation of a local derivation is a local derivation. -/
theorem IsLocalDerivation.neg {Δ : A →ₗ[R] A} (h : IsLocalDerivation R A Δ) :
    IsLocalDerivation R A (-Δ) := fun x ↦ by
  obtain ⟨D, hD⟩ := h x; exact ⟨-D, by simp [hD]⟩

/-- The difference of two local derivations is a local derivation. -/
theorem IsLocalDerivation.sub {Δ₁ Δ₂ : A →ₗ[R] A} (h₁ : IsLocalDerivation R A Δ₁)
    (h₂ : IsLocalDerivation R A Δ₂) : IsLocalDerivation R A (Δ₁ - Δ₂) := fun x ↦ by
  obtain ⟨D₁, hD₁⟩ := h₁ x; obtain ⟨D₂, hD₂⟩ := h₂ x; exact ⟨D₁ - D₂, by simp [hD₁, hD₂]⟩

/-- A scalar multiple of a local derivation is a local derivation. -/
theorem IsLocalDerivation.smul {Δ : A →ₗ[R] A} (r : R) (h : IsLocalDerivation R A Δ) :
    IsLocalDerivation R A (r • Δ) := fun x ↦ by
  obtain ⟨D, hD⟩ := h x; exact ⟨r • D, by simp [hD]⟩

/-- Subtracting a global derivation from a local derivation yields a local derivation. -/
theorem IsLocalDerivation.sub_derivation {Δ : A →ₗ[R] A} (h : IsLocalDerivation R A Δ)
    (D : RightLeibnizDerivation R A) : IsLocalDerivation R A (Δ - (D : A →ₗ[R] A)) :=
  h.sub (isLocalDerivation_of_derivation D)

/-- Subtracting a global derivation preserves properness of a local derivation. -/
theorem isProperLocalDerivation_sub_derivation_iff {Δ : A →ₗ[R] A}
    (D : RightLeibnizDerivation R A) :
    IsProperLocalDerivation R A (Δ - (D : A →ₗ[R] A)) ↔ IsProperLocalDerivation R A Δ := by
  refine ⟨fun ⟨hloc, hnot⟩ ↦ ⟨by simpa using hloc.add (isLocalDerivation_of_derivation D), ?_⟩,
    fun ⟨hloc, hnot⟩ ↦ ⟨hloc.sub_derivation D, ?_⟩⟩
  · rintro ⟨D', hD'⟩; exact hnot ⟨D' - D, by simp [hD']⟩
  · rintro ⟨D', hD'⟩; exact hnot ⟨D' + D, by simp [hD']⟩

/-- Every global automorphism of `A` is a local automorphism. -/
theorem isLocalAutomorphism_of_equiv (φ : RightLeibnizEquiv R A A) :
    IsLocalAutomorphism R A φ.toLinearEquiv.toLinearMap := fun _ ↦ ⟨φ, rfl⟩

/-- Left-composing a local automorphism with a global automorphism yields a local automorphism. -/
theorem IsLocalAutomorphism.comp_equiv_left {Φ : A →ₗ[R] A} (h : IsLocalAutomorphism R A Φ)
    (ψ : RightLeibnizEquiv R A A) :
    IsLocalAutomorphism R A (ψ.toLinearEquiv.toLinearMap.comp Φ) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := h x; exact ⟨φ.trans ψ, by simp [hφ]⟩

/-- Right-composing a local automorphism with a global automorphism yields a local automorphism. -/
theorem IsLocalAutomorphism.comp_equiv_right {Φ : A →ₗ[R] A} (h : IsLocalAutomorphism R A Φ)
    (ψ : RightLeibnizEquiv R A A) :
    IsLocalAutomorphism R A (Φ.comp ψ.toLinearEquiv.toLinearMap) := fun x ↦ by
  obtain ⟨φ, hφ⟩ := h (ψ x); exact ⟨ψ.trans φ, by simp [hφ]⟩

/-- Every local automorphism is injective. -/
theorem IsLocalAutomorphism.injective {Φ : A →ₗ[R] A} (h : IsLocalAutomorphism R A Φ) :
    Function.Injective Φ := fun x y hxy ↦ by
  have hsub : Φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨φ, hφ⟩ := h (x - y)
  exact sub_eq_zero.mp (φ.injective (show φ (x - y) = φ 0 by rw [← hφ, hsub, map_zero]))

/-- Over a field, every local automorphism of a finite-dimensional right Leibniz algebra is
bijective. -/
theorem IsLocalAutomorphism.bijective {K : Type u} {B : Type v} [Field K] [RightLeibnizRing B]
    [RightLeibnizAlgebra K B] [FiniteDimensional K B] {Φ : B →ₗ[K] B}
    (h : IsLocalAutomorphism K B Φ) : Function.Bijective Φ :=
  ⟨h.injective, LinearMap.injective_iff_surjective.mp h.injective⟩

end RightMulAndLocalMaps

/-! ### Submodule bracket, lower central series, nilpotency, and center -/

section LowerCentralSeries

variable (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- The `R`-submodule spanned by all brackets `⁅u, v⁆` with `u ∈ U` and `v ∈ V`. -/
def bracketSubmodule (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {w : A | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = w}

/-- The lower central series of a right Leibniz `R`-algebra `A`, with `0 ↦ ⊤` and
`n + 1 ↦ [Aⁿ⁺¹, ⊤]`. -/
def lowerCentralSeries : ℕ → Submodule R A
  | 0 => ⊤
  | n + 1 => bracketSubmodule R A (lowerCentralSeries n) ⊤

/-- A right Leibniz `R`-algebra is nilpotent if its lower central series reaches `⊥`. -/
def IsNilpotent : Prop := ∃ n : ℕ, lowerCentralSeries R A n = ⊥

/-- A right Leibniz `R`-algebra is abelian if `lowerCentralSeries R A 1 = ⊥`. -/
def IsAbelian : Prop := lowerCentralSeries R A 1 = ⊥

/-- The nilpotency class of `A`, defined as the least `n` with `lowerCentralSeries R A n = ⊥`
(defaulting to `0` when `A` is not nilpotent). -/
noncomputable def nilpotencyClass : ℕ := sInf {n : ℕ | lowerCentralSeries R A n = ⊥}

/-- The right annihilator `Ann_r(A) = {z ∈ A | ∀ x, ⁅x, z⁆ = 0}` of a right Leibniz algebra. -/
def rightAnnihilator : Submodule R A where
  carrier := {z : A | ∀ x : A, ⁅x, z⁆ = 0}
  zero_mem' x := RightLeibnizRing.lie_zero x
  add_mem' ha hb x := by rw [RightLeibnizRing.lie_add, ha x, hb x, add_zero]
  smul_mem' r z hz x := by rw [RightLeibnizAlgebra.lie_smul, hz x, smul_zero]

/-- The two-sided center `Z(A) = {z ∈ A | (∀ x, ⁅z, x⁆ = 0) ∧ (∀ x, ⁅x, z⁆ = 0)}`. -/
def center : Submodule R A where
  carrier := {z : A | (∀ x : A, ⁅z, x⁆ = 0) ∧ (∀ x : A, ⁅x, z⁆ = 0)}
  zero_mem' := ⟨fun x ↦ RightLeibnizRing.zero_lie x, fun x ↦ RightLeibnizRing.lie_zero x⟩
  add_mem' ha hb :=
    ⟨fun x ↦ by rw [RightLeibnizRing.add_lie, ha.1 x, hb.1 x, add_zero],
     fun x ↦ by rw [RightLeibnizRing.lie_add, ha.2 x, hb.2 x, add_zero]⟩
  smul_mem' r z hz :=
    ⟨fun x ↦ by rw [RightLeibnizAlgebra.smul_lie, hz.1 x, smul_zero],
     fun x ↦ by rw [RightLeibnizAlgebra.lie_smul, hz.2 x, smul_zero]⟩

variable {R A}

theorem bracketSubmodule_def (U V : Submodule R A) :
    bracketSubmodule R A U V = Submodule.span R {w : A | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = w} := rfl

/-- If `u ∈ U` and `v ∈ V`, then `⁅u, v⁆ ∈ bracketSubmodule R A U V`. -/
theorem lie_mem_bracketSubmodule {U V : Submodule R A} {u v : A} (hu : u ∈ U) (hv : v ∈ V) :
    ⁅u, v⁆ ∈ bracketSubmodule R A U V := Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- `bracketSubmodule R A U V ≤ W` iff `⁅u, v⁆ ∈ W` for all `u ∈ U, v ∈ V`. -/
theorem bracketSubmodule_le_iff {U V W : Submodule R A} :
    bracketSubmodule R A U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ W := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h u hu v hv ↦ h ⟨u, hu, v, hv, rfl⟩, fun h _ ⟨u, hu, v, hv, hw⟩ ↦ hw ▸ h u hu v hv⟩

/-- Monotonicity of `bracketSubmodule` in both arguments. -/
theorem bracketSubmodule_mono {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    bracketSubmodule R A U₁ V₁ ≤ bracketSubmodule R A U₂ V₂ :=
  bracketSubmodule_le_iff.mpr fun _ hu _ hv ↦ lie_mem_bracketSubmodule (hU hu) (hV hv)

@[simp] theorem bracketSubmodule_bot_left (V : Submodule R A) : bracketSubmodule R A ⊥ V = ⊥ :=
  eq_bot_iff.mpr <| bracketSubmodule_le_iff.mpr fun _ hu _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hu, RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _

@[simp] theorem bracketSubmodule_bot_right (U : Submodule R A) : bracketSubmodule R A U ⊥ = ⊥ :=
  eq_bot_iff.mpr <| bracketSubmodule_le_iff.mpr fun _ _ _ hv ↦ by
    rw [(Submodule.mem_bot R).mp hv, RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _

/-- `bracketSubmodule` distributes over `⊔` in the first argument. -/
theorem bracketSubmodule_sup_left (U₁ U₂ V : Submodule R A) :
    bracketSubmodule R A (U₁ ⊔ U₂) V = bracketSubmodule R A U₁ V ⊔ bracketSubmodule R A U₂ V := by
  refine le_antisymm (bracketSubmodule_le_iff.mpr fun u hu v hv ↦ ?_)
    (sup_le (bracketSubmodule_mono le_sup_left le_rfl) (bracketSubmodule_mono le_sup_right le_rfl))
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [RightLeibnizRing.add_lie]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (lie_mem_bracketSubmodule hu₁ hv))
    (Submodule.mem_sup_right (lie_mem_bracketSubmodule hu₂ hv))

/-- `bracketSubmodule` distributes over `⊔` in the second argument. -/
theorem bracketSubmodule_sup_right (U V₁ V₂ : Submodule R A) :
    bracketSubmodule R A U (V₁ ⊔ V₂) = bracketSubmodule R A U V₁ ⊔ bracketSubmodule R A U V₂ := by
  refine le_antisymm (bracketSubmodule_le_iff.mpr fun u hu v hv ↦ ?_)
    (sup_le (bracketSubmodule_mono le_rfl le_sup_left) (bracketSubmodule_mono le_rfl le_sup_right))
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
  rw [RightLeibnizRing.lie_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (lie_mem_bracketSubmodule hu hv₁))
    (Submodule.mem_sup_right (lie_mem_bracketSubmodule hu hv₂))

@[simp] theorem lowerCentralSeries_zero : lowerCentralSeries R A 0 = ⊤ := rfl

@[simp] theorem lowerCentralSeries_succ (n : ℕ) :
    lowerCentralSeries R A (n + 1) = bracketSubmodule R A (lowerCentralSeries R A n) ⊤ := rfl

/-- Each term of the lower central series is contained in the previous term. -/
theorem lowerCentralSeries_succ_le (n : ℕ) :
    lowerCentralSeries R A (n + 1) ≤ lowerCentralSeries R A n := by
  induction n with | zero => exact le_top | succ _ ih => exact bracketSubmodule_mono ih le_rfl

/-- The lower central series is antitone. -/
theorem lowerCentralSeries_antitone : Antitone (lowerCentralSeries R A) :=
  antitone_nat_of_succ_le lowerCentralSeries_succ_le

/-- Filtration inclusion `[Aⁱ⁺¹, Aʲ⁺¹] ≤ Aⁱ⁺ʲ⁺²` for the lower central series. -/
theorem bracketSubmodule_lowerCentralSeries_le (i j : ℕ) :
    bracketSubmodule R A (lowerCentralSeries R A i) (lowerCentralSeries R A j) ≤
      lowerCentralSeries R A (i + j + 1) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [bracketSubmodule_le_iff]
    intro x hx w hw
    change w ∈ Submodule.span R _ at hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨y, hy, z, hz, rfl⟩ := h
      rw [RightLeibnizRing.lie_leibniz]
      refine Submodule.sub_mem _
        (lie_mem_bracketSubmodule (ih i (lie_mem_bracketSubmodule hx hy)) hz) ?_
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using
        ih (i + 1) (lie_mem_bracketSubmodule (lie_mem_bracketSubmodule hx hz) hy)
    | zero => rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha

theorem isAbelian_iff_lowerCentralSeries_one_eq_bot :
    IsAbelian R A ↔ lowerCentralSeries R A 1 = ⊥ := Iff.rfl

/-- A right Leibniz algebra is abelian if and only if every bracket vanishes. -/
theorem isAbelian_iff : IsAbelian R A ↔ ∀ x y : A, ⁅x, y⁆ = 0 := by
  rw [isAbelian_iff_lowerCentralSeries_one_eq_bot, lowerCentralSeries_succ,
    lowerCentralSeries_zero, eq_bot_iff, bracketSubmodule_le_iff]; simp

/-- Every abelian right Leibniz algebra is nilpotent. -/
theorem IsAbelian.isNilpotent (h : IsAbelian R A) : IsNilpotent R A := ⟨1, h⟩

theorem nilpotencyClass_def :
    nilpotencyClass R A = sInf {n : ℕ | lowerCentralSeries R A n = ⊥} := rfl

/-- For a nilpotent right Leibniz algebra, `nilpotencyClass R A = 0` iff `Subsingleton A`. -/
theorem nilpotencyClass_eq_zero_iff (h : IsNilpotent R A) :
    nilpotencyClass R A = 0 ↔ Subsingleton A := by
  let s : Set ℕ := {n : ℕ | lowerCentralSeries R A n = ⊥}
  have hs : s.Nonempty := h
  have htop : (⊤ : Submodule R A) = ⊥ ↔ Subsingleton A := by
    rw [eq_bot_iff]
    refine ⟨fun hle ↦ ⟨fun x y ↦ ?_⟩, fun _ x _ ↦ (Submodule.mem_bot R).mpr (Subsingleton.elim x 0)⟩
    exact ((Submodule.mem_bot R).mp (hle Submodule.mem_top)).trans
      ((Submodule.mem_bot R).mp (hle Submodule.mem_top)).symm
  rw [nilpotencyClass_def, Nat.sInf_eq_zero]
  change (lowerCentralSeries R A 0 = ⊥ ∨ s = ∅) ↔ Subsingleton A
  rw [or_iff_left hs.ne_empty, lowerCentralSeries_zero, htop]

/-- `nilpotencyClass R A = k + 1` iff `lowerCentralSeries R A (k + 1) = ⊥` and
`lowerCentralSeries R A k ≠ ⊥`. -/
theorem nilpotencyClass_eq_succ_iff (k : ℕ) :
    nilpotencyClass R A = k + 1 ↔
      lowerCentralSeries R A (k + 1) = ⊥ ∧ lowerCentralSeries R A k ≠ ⊥ :=
  Nat.sInf_upward_closed_eq_succ_iff
    (fun _ _ h₁₂ h₁ ↦ eq_bot_iff.mpr (h₁ ▸ lowerCentralSeries_antitone h₁₂)) k

/-- For a nontrivial right Leibniz algebra, `nilpotencyClass R A = 1` iff `IsAbelian R A`. -/
theorem nilpotencyClass_eq_one_iff [Nontrivial A] :
    nilpotencyClass R A = 1 ↔ IsAbelian R A := by
  rw [nilpotencyClass_eq_succ_iff 0, isAbelian_iff_lowerCentralSeries_one_eq_bot,
    lowerCentralSeries_zero]
  refine and_iff_left fun h ↦ ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact hxy (((Submodule.mem_bot R).mp (h ▸ Submodule.mem_top)).trans
    ((Submodule.mem_bot R).mp (h ▸ Submodule.mem_top)).symm)

/-- For any nilpotent right Leibniz algebra, `lowerCentralSeries R A (nilpotencyClass R A) = ⊥`. -/
theorem lowerCentralSeries_nilpotencyClass_eq_bot (h : IsNilpotent R A) :
    lowerCentralSeries R A (nilpotencyClass R A) = ⊥ := by
  obtain ⟨n, hn⟩ := h; exact Nat.sInf_mem (s := {m : ℕ | lowerCentralSeries R A m = ⊥}) ⟨n, hn⟩

/-- Whenever `1 ≤ nilpotencyClass R A`, `lowerCentralSeries R A (nilpotencyClass R A - 1) ≠ ⊥`. -/
theorem lowerCentralSeries_pred_nilpotencyClass_ne_bot (hc : 1 ≤ nilpotencyClass R A) :
    lowerCentralSeries R A (nilpotencyClass R A - 1) ≠ ⊥ :=
  ((nilpotencyClass_eq_succ_iff (nilpotencyClass R A - 1)).mp (Nat.sub_add_cancel hc).symm).2

/-- A nilpotent right Leibniz algebra has class at least `2` iff it is not abelian. -/
theorem two_le_nilpotencyClass_iff (h : IsNilpotent R A) :
    2 ≤ nilpotencyClass R A ↔ ¬ IsAbelian R A := by
  refine ⟨fun h2 hab ↦ Nat.not_lt.mpr (Nat.sInf_le hab) (Nat.lt_of_lt_of_le Nat.one_lt_two h2),
    fun hnab ↦ ?_⟩
  have h1 : lowerCentralSeries R A 1 ≠ ⊥ := hnab
  have h0 : lowerCentralSeries R A 0 ≠ ⊥ := fun h0 ↦
    h1 (eq_bot_iff.mpr (h0 ▸ lowerCentralSeries_antitone (Nat.zero_le 1)))
  have hbot := lowerCentralSeries_nilpotencyClass_eq_bot h
  exact Nat.le_of_not_lt fun hlt ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h' | h'
    · exact h0 (h' ▸ hbot)
    · exact h1 (h' ▸ hbot)

/-- In a nilpotent right Leibniz algebra, equal consecutive lower central series terms vanish. -/
theorem lowerCentralSeries_eq_bot_of_eq_succ (h : IsNilpotent R A) {n : ℕ}
    (heq : lowerCentralSeries R A (n + 1) = lowerCentralSeries R A n) :
    lowerCentralSeries R A n = ⊥ := by
  have hconst : ∀ k : ℕ, lowerCentralSeries R A (n + k) = lowerCentralSeries R A n := fun k ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [← Nat.add_assoc, lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, heq]
  obtain ⟨m, hm⟩ := h
  exact eq_bot_iff.mpr <| by
    rw [← hconst m, ← hm]; exact lowerCentralSeries_antitone (Nat.le_add_left m n)

/-- Every derivation of `A` maps each term of the lower central series into itself. -/
theorem derivation_map_lowerCentralSeries_le (D : RightLeibnizDerivation R A) (n : ℕ) :
    (lowerCentralSeries R A n).map (D : A →ₗ[R] A) ≤ lowerCentralSeries R A n := by
  induction n with | zero => exact le_top | succ n ih =>
    rw [Submodule.map_le_iff_le_comap, lowerCentralSeries_succ, bracketSubmodule_le_iff]
    intro u hu v _
    change D ⁅u, v⁆ ∈ bracketSubmodule R A (lowerCentralSeries R A n) ⊤
    rw [RightLeibnizDerivation.map_lie]
    exact Submodule.add_mem _
      (lie_mem_bracketSubmodule (ih (Submodule.mem_map_of_mem hu)) Submodule.mem_top)
      (lie_mem_bracketSubmodule hu Submodule.mem_top)

@[simp] theorem mem_rightAnnihilator_iff {z : A} :
    z ∈ rightAnnihilator R A ↔ ∀ x : A, ⁅x, z⁆ = 0 := Iff.rfl

/-- Every diagonal bracket `⁅y, y⁆` lies in the right annihilator. -/
theorem lie_self_mem_rightAnnihilator (y : A) : ⁅y, y⁆ ∈ rightAnnihilator R A :=
  fun x ↦ RightLeibnizRing.lie_lie_self x y

/-- Every symmetrized bracket `⁅y, z⁆ + ⁅z, y⁆` lies in the right annihilator. -/
theorem lie_add_swap_mem_rightAnnihilator (y z : A) :
    ⁅y, z⁆ + ⁅z, y⁆ ∈ rightAnnihilator R A := fun x ↦ RightLeibnizRing.lie_lie_add_swap x y z

/-- The right annihilator is stable under right multiplication by arbitrary elements of `A`. -/
theorem lie_mem_rightAnnihilator_of_mem {z : A} (hz : z ∈ rightAnnihilator R A) (y : A) :
    ⁅z, y⁆ ∈ rightAnnihilator R A := fun x ↦ by
  rw [RightLeibnizRing.lie_leibniz, hz x, hz ⁅x, y⁆, RightLeibnizRing.zero_lie, sub_zero]

@[simp] theorem mem_center_iff {z : A} :
    z ∈ center R A ↔ (∀ x : A, ⁅z, x⁆ = 0) ∧ (∀ x : A, ⁅x, z⁆ = 0) := Iff.rfl

/-- The two-sided center is contained in the right annihilator. -/
theorem center_le_rightAnnihilator : center R A ≤ rightAnnihilator R A := fun _ hz ↦ hz.2

/-- In a nilpotent right Leibniz algebra of class `s ≥ 1`, `lowerCentralSeries R A (s - 1)` is
contained in the two-sided center. -/
theorem lowerCentralSeries_pred_le_center (h : IsNilpotent R A) (hc : 1 ≤ nilpotencyClass R A) :
    lowerCentralSeries R A (nilpotencyClass R A - 1) ≤ center R A := by
  intro z hz
  have hbot := lowerCentralSeries_nilpotencyClass_eq_bot h
  have hsucc : (nilpotencyClass R A - 1) + 1 = nilpotencyClass R A := Nat.sub_add_cancel hc
  refine ⟨fun x ↦ (Submodule.mem_bot R).mp (hbot ▸ ?_),
    fun x ↦ (Submodule.mem_bot R).mp (hbot ▸ ?_)⟩
  · rw [← hsucc, lowerCentralSeries_succ]; exact lie_mem_bracketSubmodule hz Submodule.mem_top
  · have hle := bracketSubmodule_lowerCentralSeries_le (R := R) (A := A) 0 (nilpotencyClass R A - 1)
    rw [Nat.zero_add, hsucc] at hle; exact hle (lie_mem_bracketSubmodule Submodule.mem_top hz)
end LowerCentralSeries

/-! ### Central maps, rank-one derivations, and shear automorphisms -/

section CentralMaps
variable {R : Type u} {A : Type v} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- A linear map vanishes on `lowerCentralSeries R A 1` iff it annihilates all brackets `⁅a, b⁆`. -/
theorem lowerCentralSeries_one_le_ker_iff {M : Type*} [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] M) : lowerCentralSeries R A 1 ≤ LinearMap.ker f ↔ ∀ a b : A, f ⁅a, b⁆ = 0 := by
  rw [lowerCentralSeries_succ, lowerCentralSeries_zero, bracketSubmodule_le_iff]; simp

/-- A linear endomorphism `T` with range in `center R A` is a right Leibniz derivation if and only
if `lowerCentralSeries R A 1 ≤ LinearMap.ker T`. -/
theorem exists_derivation_eq_of_range_le_center_iff {T : A →ₗ[R] A}
    (hT : LinearMap.range T ≤ center R A) :
    (∃ D : RightLeibnizDerivation R A, (D : A →ₗ[R] A) = T) ↔
      lowerCentralSeries R A 1 ≤ LinearMap.ker T := by
  rw [lowerCentralSeries_one_le_ker_iff]
  refine ⟨fun ⟨D, hD⟩ a b ↦ ?_, fun hker ↦ ⟨⟨T, fun a b ↦ ?_⟩, rfl⟩⟩
  · subst hD; have hDa : D a ∈ center R A := hT ⟨a, rfl⟩; have hDb : D b ∈ center R A := hT ⟨b, rfl⟩
    change D ⁅a, b⁆ = 0; rw [RightLeibnizDerivation.map_lie, hDa.1 b, hDb.2 a, add_zero]
  · rw [hker a b, (hT ⟨a, rfl⟩).1 b, (hT ⟨b, rfl⟩).2 a, add_zero]

/-- Rank-one derivation `x ↦ f x • z` for `z ∈ center R A` and `f : Module.Dual R A` vanishing on
`lowerCentralSeries R A 1`. -/
def rankOneDeriv (f : Module.Dual R A) (z : A) (hz : z ∈ center R A)
    (hf : lowerCentralSeries R A 1 ≤ LinearMap.ker f) : RightLeibnizDerivation R A :=
  ⟨f.smulRight z, fun a b ↦ by
    have hab : f ⁅a, b⁆ = 0 := (lowerCentralSeries_one_le_ker_iff f).mp hf a b
    simp [hab, hz.1 b, hz.2 a]⟩

@[simp] theorem rankOneDeriv_apply (f : Module.Dual R A) (z : A) (hz : z ∈ center R A)
    (hf : lowerCentralSeries R A 1 ≤ LinearMap.ker f) (x : A) :
    rankOneDeriv f z hz hf x = f x • z := rfl

@[simp] theorem toLinearMap_rankOneDeriv (f : Module.Dual R A) (z : A) (hz : z ∈ center R A)
    (hf : lowerCentralSeries R A 1 ≤ LinearMap.ker f) :
    (rankOneDeriv f z hz hf : A →ₗ[R] A) = f.smulRight z := rfl

/-- Rank-one shear automorphism `x ↦ x + f x • z` (inverse `x ↦ x - f x • z`) for
`z ∈ center R A` and `f : Module.Dual R A` vanishing on `lowerCentralSeries R A 1` and `z`. -/
def rankOneShear (f : Module.Dual R A) (z : A) (hz : z ∈ center R A)
    (hf : lowerCentralSeries R A 1 ≤ LinearMap.ker f) (hfz : f z = 0) :
    RightLeibnizEquiv R A A where
  toFun x := x + f x • z
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' r x := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  invFun x := x - f x • z
  left_inv x := by simp [map_add, map_smul, hfz]
  right_inv x := by simp [map_sub, map_smul, hfz]
  map_lie' x y := by
    have hab : f ⁅x, y⁆ = 0 := (lowerCentralSeries_one_le_ker_iff f).mp hf x y
    simp [hab, hz.1, hz.2]

@[simp] theorem rankOneShear_apply (f : Module.Dual R A) (z : A) (hz : z ∈ center R A)
    (hf : lowerCentralSeries R A 1 ≤ LinearMap.ker f) (hfz : f z = 0) (x : A) :
    rankOneShear f z hz hf hfz x = x + f x • z := rfl

@[simp] theorem rankOneShear_symm_apply (f : Module.Dual R A) (z : A) (hz : z ∈ center R A)
    (hf : lowerCentralSeries R A 1 ≤ LinearMap.ker f) (hfz : f z = 0) (x : A) :
    (rankOneShear f z hz hf hfz).symm x = x - f x • z := rfl
end CentralMaps
end RightLeibnizAlgebra

/-! ### Domain-authentic 2-dimensional non-Lie nilpotent witnesses -/

/-- The 2-dimensional right Leibniz `R`-algebra on `R × R` with bracket
`⁅(a₁, a₂), (b₁, b₂)⁆ = (0, a₁ * b₁)`. Over any nontrivial commutative ring `R`, this algebra is
non-Lie, non-abelian, and nilpotent of class `2`. -/
@[ext]
structure RightLeibnizWitness (R : Type u) where
  /-- First coordinate (generator outside the right annihilator). -/
  fst : R
  /-- Second coordinate (central square coordinate). -/
  snd : R

namespace RightLeibnizWitness

section CommRingWitness
variable {R : Type u} [CommRing R]

/-- Zero element of `RightLeibnizWitness R`. -/
instance instZero : Zero (RightLeibnizWitness R) := ⟨⟨0, 0⟩⟩

/-- Addition on `RightLeibnizWitness R`. -/
instance instAdd : Add (RightLeibnizWitness R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Negation on `RightLeibnizWitness R`. -/
instance instNeg : Neg (RightLeibnizWitness R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Subtraction on `RightLeibnizWitness R`. -/
instance instSub : Sub (RightLeibnizWitness R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- `R`-scalar multiplication on `RightLeibnizWitness R`. -/
instance instSMul : SMul R (RightLeibnizWitness R) := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩

/-- Right Leibniz bracket `⁅(a₁, a₂), (b₁, b₂)⁆ = (0, a₁ * b₁)` on `RightLeibnizWitness R`. -/
instance instBracket : Bracket (RightLeibnizWitness R) (RightLeibnizWitness R) :=
  ⟨fun x y ↦ ⟨0, x.fst * y.fst⟩⟩

@[simp] theorem zero_fst : (0 : RightLeibnizWitness R).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : RightLeibnizWitness R).snd = 0 := rfl

@[simp] theorem add_fst (x y : RightLeibnizWitness R) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_snd (x y : RightLeibnizWitness R) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem sub_fst (x y : RightLeibnizWitness R) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem sub_snd (x y : RightLeibnizWitness R) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem smul_fst (r : R) (x : RightLeibnizWitness R) : (r • x).fst = r * x.fst := rfl

@[simp] theorem smul_snd (r : R) (x : RightLeibnizWitness R) : (r • x).snd = r * x.snd := rfl

@[simp] theorem bracket_fst (x y : RightLeibnizWitness R) : ⁅x, y⁆.fst = 0 := rfl

@[simp] theorem bracket_snd (x y : RightLeibnizWitness R) : ⁅x, y⁆.snd = x.fst * y.fst := rfl

/-- `AddCommGroup` structure on `RightLeibnizWitness R`. -/
instance instAddCommGroup : AddCommGroup (RightLeibnizWitness R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `RightLeibnizRing` structure on `RightLeibnizWitness R`. -/
instance instRightLeibnizRing : RightLeibnizRing (RightLeibnizWitness R) where
  add_lie _ _ _ := by ext <;> simp [add_mul]
  lie_add _ _ _ := by ext <;> simp [mul_add]
  lie_leibniz _ _ _ := by ext <;> simp

/-- `RightLeibnizAlgebra R` structure on `RightLeibnizWitness R`. -/
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (RightLeibnizWitness R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp [mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [mul_left_comm]

/-- Over a nontrivial commutative ring `R`, `RightLeibnizWitness R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (RightLeibnizWitness R) :=
  ⟨⟨⟨1, 0⟩, ⟨0, 0⟩, fun h ↦ one_ne_zero (congrArg fst h)⟩⟩

private def fstDual : Module.Dual R (RightLeibnizWitness R) :=
  ⟨⟨fun x ↦ x.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def diagLinear (a b : R) : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R :=
  ⟨⟨fun x ↦ ⟨a * x.fst, b * x.snd⟩, fun _ _ ↦ by ext <;> simp [mul_add]⟩,
    fun _ _ ↦ by ext <;> simp [mul_left_comm]⟩

private theorem e2_eq_bracket :
    (⟨0, 1⟩ : RightLeibnizWitness R) = ⁅(⟨1, 0⟩ : RightLeibnizWitness R), ⟨1, 0⟩⁆ := by
  ext <;> simp

private theorem e2_mem_center :
    (⟨0, 1⟩ : RightLeibnizWitness R) ∈ RightLeibnizAlgebra.center R (RightLeibnizWitness R) :=
  ⟨fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩

private theorem lcs_one_le_ker_fstDual :
    RightLeibnizAlgebra.lowerCentralSeries R (RightLeibnizWitness R) 1 ≤
      LinearMap.ker (fstDual (R := R)) :=
  (RightLeibnizAlgebra.lowerCentralSeries_one_le_ker_iff _).mpr fun _ _ ↦ rfl

/-- `RightLeibnizWitness R` has vanishing second lower central series term. -/
theorem lowerCentralSeries_two_eq_bot :
    RightLeibnizAlgebra.lowerCentralSeries R (RightLeibnizWitness R) 2 = ⊥ := by
  rw [RightLeibnizAlgebra.lowerCentralSeries_succ, eq_bot_iff,
    RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u hu v _
  have hfst : u.fst = 0 := by
    change u ∈ Submodule.span R _ at hu
    induction hu using Submodule.span_induction with
    | mem _ h => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  rw [Submodule.mem_bot]; ext <;> simp [hfst]

/-- `RightLeibnizWitness R` is nilpotent over any commutative ring `R`. -/
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent R (RightLeibnizWitness R) :=
  ⟨2, lowerCentralSeries_two_eq_bot⟩

/-- Over any nontrivial commutative ring `R`, `RightLeibnizWitness R` is not a Lie algebra. -/
theorem exists_lie_self_ne_zero [Nontrivial R] : ∃ x : RightLeibnizWitness R, ⁅x, x⁆ ≠ 0 :=
  ⟨⟨1, 0⟩, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg snd h)⟩

/-- Over any nontrivial commutative ring `R`, `RightLeibnizWitness R` is non-abelian. -/
theorem not_isAbelian [Nontrivial R] :
    ¬ RightLeibnizAlgebra.IsAbelian R (RightLeibnizWitness R) := by
  rw [RightLeibnizAlgebra.isAbelian_iff]; push Not
  exact ⟨⟨1, 0⟩, ⟨1, 0⟩, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg snd h)⟩

/-- Over any nontrivial commutative ring `R`, `RightLeibnizWitness R` has nilpotency class `2`. -/
theorem nilpotencyClass_eq_two [Nontrivial R] :
    RightLeibnizAlgebra.nilpotencyClass R (RightLeibnizWitness R) = 2 :=
  (RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff 1).mpr
    ⟨lowerCentralSeries_two_eq_bot, not_isAbelian⟩

/-- Coordinate-swap linear map `(a, b) ↦ (b, a)` on `RightLeibnizWitness R`. -/
def swapLinear : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R :=
  ⟨⟨fun x ↦ ⟨x.snd, x.fst⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] theorem swapLinear_apply (x : RightLeibnizWitness R) :
    swapLinear x = ⟨x.snd, x.fst⟩ := rfl

/-- Positive witness for `IsLocalDerivation` on `RightLeibnizWitness R`. -/
theorem isLocalDerivation_rightMul_witness :
    RightLeibnizAlgebra.IsLocalDerivation R (RightLeibnizWitness R)
      (RightLeibnizAlgebra.rightMul R (RightLeibnizWitness R) ⟨1, 0⟩) :=
  RightLeibnizAlgebra.isLocalDerivation_of_derivation
    (RightLeibnizAlgebra.rightMulDeriv R (RightLeibnizWitness R) ⟨1, 0⟩)

/-- Negative witness for `IsLocalDerivation` on `RightLeibnizWitness R`. -/
theorem not_isLocalDerivation_swapLinear [Nontrivial R] :
    ¬ RightLeibnizAlgebra.IsLocalDerivation R (RightLeibnizWitness R) (swapLinear (R := R)) := by
  intro hloc; obtain ⟨D, hD⟩ := hloc ⟨0, 1⟩
  have hfst : (D ⟨0, 1⟩).fst = 0 := by rw [e2_eq_bracket, RightLeibnizDerivation.map_lie]; simp
  have hswap : (swapLinear (⟨0, 1⟩ : RightLeibnizWitness R)).fst = 1 := rfl
  rw [hD, hfst] at hswap; exact zero_ne_one hswap

/-- Positive witness for `IsLocalAutomorphism` on `RightLeibnizWitness R`. -/
theorem isLocalAutomorphism_id_witness :
    RightLeibnizAlgebra.IsLocalAutomorphism R (RightLeibnizWitness R)
      (LinearMap.id : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R) :=
  RightLeibnizAlgebra.isLocalAutomorphism_of_equiv
    (RightLeibnizEquiv.refl : RightLeibnizEquiv R (RightLeibnizWitness R) (RightLeibnizWitness R))

/-- Negative witness for `IsLocalAutomorphism` on `RightLeibnizWitness R`. -/
theorem not_isLocalAutomorphism_swapLinear [Nontrivial R] :
    ¬ RightLeibnizAlgebra.IsLocalAutomorphism R (RightLeibnizWitness R)
        (swapLinear (R := R)) := by
  intro hloc; obtain ⟨φ, hφ⟩ := hloc ⟨0, 1⟩
  have hfst : (φ ⟨0, 1⟩).fst = 0 := by rw [e2_eq_bracket, RightLeibnizEquiv.map_lie]; rfl
  have hswap : (swapLinear (⟨0, 1⟩ : RightLeibnizWitness R)).fst = 1 := rfl
  rw [hφ, hfst] at hswap; exact zero_ne_one hswap

/-- Negative witness for `IsProperLocalDerivation` on `RightLeibnizWitness R`. -/
theorem not_isProperLocalDerivation_rightMul :
    ¬ RightLeibnizAlgebra.IsProperLocalDerivation R (RightLeibnizWitness R)
        (RightLeibnizAlgebra.rightMul R (RightLeibnizWitness R) ⟨1, 0⟩) :=
  fun h ↦ h.2 ⟨RightLeibnizAlgebra.rightMulDeriv R (RightLeibnizWitness R) ⟨1, 0⟩, rfl⟩

/-- Negative witness for `IsProperLocalAutomorphism` on `RightLeibnizWitness R`. -/
theorem not_isProperLocalAutomorphism_id :
    ¬ RightLeibnizAlgebra.IsProperLocalAutomorphism R (RightLeibnizWitness R)
        (LinearMap.id : RightLeibnizWitness R →ₗ[R] RightLeibnizWitness R) :=
  fun h ↦ h.2 ⟨RightLeibnizEquiv.refl, rfl⟩
end CommRingWitness

section FieldWitness
variable {K : Type u} [Field K]

/-- Positive witness for `IsProperLocalDerivation` on `RightLeibnizWitness K` when `(2 : K) ≠ 0`. -/
theorem exists_isProperLocalDerivation (h2 : (2 : K) ≠ 0) :
    ∃ Δ : RightLeibnizWitness K →ₗ[K] RightLeibnizWitness K,
      RightLeibnizAlgebra.IsProperLocalDerivation K (RightLeibnizWitness K) Δ := by
  let D₀ : RightLeibnizDerivation K (RightLeibnizWitness K) :=
    ⟨diagLinear 1 2, fun _ _ ↦ by ext <;> simp [diagLinear, two_mul]⟩
  refine ⟨diagLinear 0 2, fun x ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
  · by_cases hx : x.fst = 0
    · exact ⟨D₀, by ext <;> simp [D₀, diagLinear, hx]⟩
    · refine ⟨((2 : K) * x.snd * x.fst⁻¹) •
        RightLeibnizAlgebra.rankOneDeriv fstDual ⟨0, 1⟩ e2_mem_center lcs_one_le_ker_fstDual, ?_⟩
      ext <;> simp [diagLinear, fstDual, mul_assoc, inv_mul_cancel₀ hx]
  · have hD1 : D ⟨1, 0⟩ = 0 := by
      have h0 := DFunLike.congr_fun hD ⟨1, 0⟩
      ext <;> [simpa [diagLinear] using congrArg fst h0; simpa [diagLinear] using congrArg snd h0]
    have hD2 : D ⟨0, 1⟩ = 0 := by rw [e2_eq_bracket, RightLeibnizDerivation.map_lie, hD1]; simp
    have hval := congrArg snd (DFunLike.congr_fun hD ⟨0, 1⟩)
    simp only [RightLeibnizDerivation.coe_toLinearMap, hD2, zero_snd, diagLinear,
      LinearMap.coe_mk, AddHom.coe_mk, mul_one] at hval; exact h2 hval.symm

/-- Positive witness for `IsProperLocalAutomorphism` on `RightLeibnizWitness K` when
`(2 : K) ≠ 0` and `(4 : K) ≠ 1`. -/
theorem exists_isProperLocalAutomorphism (h2 : (2 : K) ≠ 0) (h4 : (4 : K) ≠ 1) :
    ∃ Φ : RightLeibnizWitness K →ₗ[K] RightLeibnizWitness K,
      RightLeibnizAlgebra.IsProperLocalAutomorphism K (RightLeibnizWitness K) Φ := by
  have h22 : (2 : K) * 2 = 4 := by norm_num
  have h40 : (4 : K) ≠ 0 := h22 ▸ mul_ne_zero h2 h2
  let φ₀ : RightLeibnizEquiv K (RightLeibnizWitness K) (RightLeibnizWitness K) :=
    ⟨LinearEquiv.ofLinearMap (diagLinear 2 4) (diagLinear (2 : K)⁻¹ (4 : K)⁻¹)
      (LinearMap.ext fun _ ↦ by ext <;> simp [diagLinear, h2, h40])
      (LinearMap.ext fun _ ↦ by ext <;> simp [diagLinear, h2, h40]), fun x y ↦ by
        ext <;> [simp [diagLinear];
          (change (4 : K) * (x.fst * y.fst) = (2 : K) * x.fst * ((2 : K) * y.fst);
           rw [← h22]; ac_rfl)]⟩
  refine ⟨diagLinear 1 4, fun x ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · by_cases hx : x.fst = 0
    · exact ⟨φ₀, by ext <;> simp [φ₀, diagLinear, hx]⟩
    · let f : Module.Dual K (RightLeibnizWitness K) := ((3 : K) * x.snd * x.fst⁻¹) • fstDual
      have hf : RightLeibnizAlgebra.lowerCentralSeries K (RightLeibnizWitness K) 1 ≤
          LinearMap.ker f := (RightLeibnizAlgebra.lowerCentralSeries_one_le_ker_iff _).mpr
        fun _ _ ↦ by simp [f, fstDual]
      refine ⟨RightLeibnizAlgebra.rankOneShear f ⟨0, 1⟩ e2_mem_center hf (by simp [f, fstDual]), ?_⟩
      ext
      · simp [diagLinear]
      · have h31 : (3 : K) + 1 = 4 := by norm_num
        simp only [diagLinear, LinearMap.coe_mk, AddHom.coe_mk,
          RightLeibnizAlgebra.rankOneShear_apply, add_snd, smul_snd, mul_one, f,
          LinearMap.smul_apply, fstDual, smul_eq_mul]
        rw [mul_assoc, inv_mul_cancel₀ hx, mul_one, add_comm, ← add_one_mul (3 : K) x.snd, h31]
  · have hφ1 : φ ⟨1, 0⟩ = ⟨1, 0⟩ := by simpa [diagLinear] using DFunLike.congr_fun hφ ⟨1, 0⟩
    have hφ2 : φ ⟨0, 1⟩ = ⟨0, 1⟩ := by
      rw [e2_eq_bracket, RightLeibnizEquiv.map_lie, hφ1, ← e2_eq_bracket]
    have hval := congrArg snd (DFunLike.congr_fun hφ ⟨0, 1⟩)
    simp only [LinearEquiv.coe_toLinearMap, RightLeibnizEquiv.coe_toLinearEquiv, hφ2, diagLinear,
      LinearMap.coe_mk, AddHom.coe_mk, mul_one] at hval; exact h4 hval.symm
end FieldWitness
end RightLeibnizWitness
