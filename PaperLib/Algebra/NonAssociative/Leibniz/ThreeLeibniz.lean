module

public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Right 3-Leibniz Algebras and the Casas–Loday–Pirashvili Fundamental-Object Bridge

This module develops right `3`-Leibniz rings and algebras over arbitrary commutative rings, their
bundled `R`-linear homomorphisms, equivalences, and ternary derivations (with Lie algebra structure
and inner right-adjoint derivations), two-sided central elements, the Casas–Loday–Pirashvili
bridges between right Leibniz algebras and right `3`-Leibniz algebras (both the iterated-bracket
functor `OfRightLeibniz` and the fundamental-object tensor-square functor `TensorSquare` on
`L ⊗[R] L`), and a rank-`2` free non-Filippov cyclic right `3`-Leibniz algebra over every
commutative ring.

## Main declarations

- `RightThreeLeibnizRing`, `RightThreeLeibnizAlgebra`, `RightThreeLeibnizAlgebra.bracket₃Linear`:
  right `3`-Leibniz rings and `R`-algebras with tri-additive / `R`-trilinear ternary bracket
  `bracket₃` satisfying the right `3`-Leibniz identity.
- `RightThreeLeibnizHom`, `RightThreeLeibnizEquiv`, `RightThreeLeibnizDerivation`,
  `RightThreeLeibnizAlgebra.rightAd`, `RightThreeLeibnizAlgebra.rightAdDeriv`:
  bundled morphisms, equivalences, ternary derivations (forming a Lie `R`-algebra under commutator),
  and right-adjoint derivations `x ↦ bracket₃ x y₁ y₂`.
- `RightThreeLeibnizAlgebra.center`, `RightThreeLeibnizAlgebra.IsCentral`:
  the `R`-submodule and predicate of elements vanishing in all three slots of `bracket₃`.
- `RightThreeLeibnizAlgebra.OfRightLeibniz`:
  Casas–Loday–Pirashvili wrapper equipping a right Leibniz ring or `R`-algebra `E` with
  `bracket₃ x y z = ⁅x.val, ⁅y.val, z.val⁆⁆`, together with functoriality maps `mapHom` and
  `mapEquiv`.
- `RightThreeLeibnizAlgebra.TensorSquare`:
  Casas–Loday–Pirashvili fundamental-object right Leibniz `R`-algebra on `L ⊗[R] L` with pure-tensor
  bracket `⁅ofTensor (a₁ ⊗ₜ a₂), ofTensor (b₁ ⊗ₜ b₂)⁆ =
  ofTensor (bracket₃ a₁ b₁ b₂ ⊗ₜ a₂ + a₁ ⊗ₜ bracket₃ a₂ b₁ b₂)`, functoriality maps `mapHom` and
  `mapEquiv`, central pure-tensor preservation `isCentral_ofTensor_tmul_of_isCentral` and
  `mem_center_ofTensor_tmul_of_isCentral`, negative right-adjoint derivation homomorphism
  `negRightAdHom`, and counit homomorphism `OfRightLeibniz.bracketHom`.
- `RightThreeLeibnizAlgebra.CyclicPlane`:
  rank-`2` free right `3`-Leibniz `R`-algebra on `R × R` with `bracket₃ x y z = (0, x₁ y₁ z₁)`,
  non-abelian and non-Filippov over every nontrivial commutative ring, with non-Lie fundamental
  object `TensorSquare R (CyclicPlane R)`.
-/

public section

open scoped TensorProduct

universe u v w w₁

/-! ### Right `3`-Leibniz rings and algebras -/

/-- A right `3`-Leibniz ring is an additive commutative group `L` equipped with a tri-additive
ternary bracket `bracket₃ : L → L → L → L` for which every right-adjoint operator
`x ↦ bracket₃ x y₁ y₂` is a derivation of `bracket₃`. -/
class RightThreeLeibnizRing (L : Type*) extends AddCommGroup L where
  /-- The ternary bracket operation `[x, y, z]` on `L`. -/
  bracket₃ : L → L → L → L
  /-- Additivity of `bracket₃` in its first argument. -/
  add_bracket₃ : ∀ x₁ x₂ y z : L, bracket₃ (x₁ + x₂) y z = bracket₃ x₁ y z + bracket₃ x₂ y z
  /-- Additivity of `bracket₃` in its second argument. -/
  bracket₃_add_mid : ∀ x y₁ y₂ z : L, bracket₃ x (y₁ + y₂) z = bracket₃ x y₁ z + bracket₃ x y₂ z
  /-- Additivity of `bracket₃` in its third argument. -/
  bracket₃_add_right : ∀ x y z₁ z₂ : L, bracket₃ x y (z₁ + z₂) = bracket₃ x y z₁ + bracket₃ x y z₂
  /-- The right `3`-Leibniz fundamental identity: `x ↦ bracket₃ x y₁ y₂` is a derivation. -/
  bracket₃_right_leibniz : ∀ x₁ x₂ x₃ y₁ y₂ : L,
    bracket₃ (bracket₃ x₁ x₂ x₃) y₁ y₂ =
      bracket₃ (bracket₃ x₁ y₁ y₂) x₂ x₃ +
        bracket₃ x₁ (bracket₃ x₂ y₁ y₂) x₃ +
        bracket₃ x₁ x₂ (bracket₃ x₃ y₁ y₂)

/-- A right `3`-Leibniz algebra over a commutative ring `R` is a right `3`-Leibniz ring `L`
carrying an `R`-module structure for which `bracket₃` is `R`-trilinear. -/
@[ext]
class RightThreeLeibnizAlgebra (R : Type u) (L : Type v) [CommRing R] [RightThreeLeibnizRing L]
    extends Module R L where
  /-- Compatibility of `bracket₃` with scalar multiplication in the first argument. -/
  smul_bracket₃ : ∀ (r : R) (x y z : L),
    RightThreeLeibnizRing.bracket₃ (r • x) y z = r • RightThreeLeibnizRing.bracket₃ x y z
  /-- Compatibility of `bracket₃` with scalar multiplication in the second argument. -/
  bracket₃_smul_mid : ∀ (r : R) (x y z : L),
    RightThreeLeibnizRing.bracket₃ x (r • y) z = r • RightThreeLeibnizRing.bracket₃ x y z
  /-- Compatibility of `bracket₃` with scalar multiplication in the third argument. -/
  bracket₃_smul_right : ∀ (r : R) (x y z : L),
    RightThreeLeibnizRing.bracket₃ x y (r • z) = r • RightThreeLeibnizRing.bracket₃ x y z

attribute [simp] RightThreeLeibnizRing.add_bracket₃ RightThreeLeibnizRing.bracket₃_add_mid
  RightThreeLeibnizRing.bracket₃_add_right
attribute [simp] RightThreeLeibnizAlgebra.smul_bracket₃ RightThreeLeibnizAlgebra.bracket₃_smul_mid
  RightThreeLeibnizAlgebra.bracket₃_smul_right

namespace RightThreeLeibnizRing

variable {L : Type*} [RightThreeLeibnizRing L]

@[simp] theorem zero_bracket₃ (y z : L) : bracket₃ (0 : L) y z = 0 :=
  add_left_cancel (by rw [← add_bracket₃, zero_add, add_zero])

@[simp] theorem bracket₃_zero_mid (x z : L) : bracket₃ x (0 : L) z = 0 :=
  add_left_cancel (by rw [← bracket₃_add_mid, zero_add, add_zero])

@[simp] theorem bracket₃_zero_right (x y : L) : bracket₃ x y (0 : L) = 0 :=
  add_left_cancel (by rw [← bracket₃_add_right, zero_add, add_zero])

@[simp] theorem neg_bracket₃ (x y z : L) : bracket₃ (-x) y z = -bracket₃ x y z :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_bracket₃, neg_add_cancel, zero_bracket₃]

@[simp] theorem bracket₃_neg_mid (x y z : L) : bracket₃ x (-y) z = -bracket₃ x y z :=
  eq_neg_of_add_eq_zero_left <| by rw [← bracket₃_add_mid, neg_add_cancel, bracket₃_zero_mid]

@[simp] theorem bracket₃_neg_right (x y z : L) : bracket₃ x y (-z) = -bracket₃ x y z :=
  eq_neg_of_add_eq_zero_left <| by rw [← bracket₃_add_right, neg_add_cancel, bracket₃_zero_right]

@[simp] theorem sub_bracket₃ (x₁ x₂ y z : L) :
    bracket₃ (x₁ - x₂) y z = bracket₃ x₁ y z - bracket₃ x₂ y z := by
  rw [sub_eq_add_neg, add_bracket₃, neg_bracket₃, ← sub_eq_add_neg]

@[simp] theorem bracket₃_sub_mid (x y₁ y₂ z : L) :
    bracket₃ x (y₁ - y₂) z = bracket₃ x y₁ z - bracket₃ x y₂ z := by
  rw [sub_eq_add_neg, bracket₃_add_mid, bracket₃_neg_mid, ← sub_eq_add_neg]

@[simp] theorem bracket₃_sub_right (x y z₁ z₂ : L) :
    bracket₃ x y (z₁ - z₂) = bracket₃ x y z₁ - bracket₃ x y z₂ := by
  rw [sub_eq_add_neg, bracket₃_add_right, bracket₃_neg_right, ← sub_eq_add_neg]

@[simp] theorem nsmul_bracket₃ (n : ℕ) (x y z : L) : bracket₃ (n • x) y z = n • bracket₃ x y z :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun a ↦ bracket₃ a y z, zero_bracket₃ y z⟩, fun a b ↦ add_bracket₃ a b y z⟩ n x

@[simp] theorem bracket₃_nsmul_mid (n : ℕ) (x y z : L) :
    bracket₃ x (n • y) z = n • bracket₃ x y z :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun b ↦ bracket₃ x b z, bracket₃_zero_mid x z⟩, fun a b ↦ bracket₃_add_mid x a b z⟩ n y

@[simp] theorem bracket₃_nsmul_right (n : ℕ) (x y z : L) :
    bracket₃ x y (n • z) = n • bracket₃ x y z :=
  AddMonoidHom.map_nsmul
    ⟨⟨fun c ↦ bracket₃ x y c, bracket₃_zero_right x y⟩, fun a b ↦ bracket₃_add_right x y a b⟩ n z

/-- Integer scalar multiplication pulls out of the first argument of `bracket₃`. -/
theorem zsmul_bracket₃ (a : ℤ) (x y z : L) : bracket₃ (a • x) y z = a • bracket₃ x y z :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ bracket₃ b y z, zero_bracket₃ y z⟩, fun b c ↦ add_bracket₃ b c y z⟩ a x

/-- Integer scalar multiplication pulls out of the second argument of `bracket₃`. -/
theorem bracket₃_zsmul_mid (a : ℤ) (x y z : L) : bracket₃ x (a • y) z = a • bracket₃ x y z :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ bracket₃ x b z, bracket₃_zero_mid x z⟩, fun b c ↦ bracket₃_add_mid x b c z⟩ a y

/-- Integer scalar multiplication pulls out of the third argument of `bracket₃`. -/
theorem bracket₃_zsmul_right (a : ℤ) (x y z : L) : bracket₃ x y (a • z) = a • bracket₃ x y z :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun c ↦ bracket₃ x y c, bracket₃_zero_right x y⟩, fun b c ↦ bracket₃_add_right x y b c⟩ a z

/-- Every right `3`-Leibniz ring is canonically a right `3`-Leibniz algebra over `ℤ`. -/
instance instRightThreeLeibnizAlgebraInt : RightThreeLeibnizAlgebra ℤ L where
  smul_bracket₃ := zsmul_bracket₃
  bracket₃_smul_mid := bracket₃_zsmul_mid
  bracket₃_smul_right := bracket₃_zsmul_right

end RightThreeLeibnizRing

open RightThreeLeibnizRing RightThreeLeibnizAlgebra

/-! ### Bundled homomorphisms, equivalences, and ternary derivations -/

/-- An `R`-linear homomorphism of right `3`-Leibniz algebras preserving `bracket₃`. -/
structure RightThreeLeibnizHom (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [RightThreeLeibnizRing L₁] [RightThreeLeibnizAlgebra R L₁]
    [RightThreeLeibnizRing L₂] [RightThreeLeibnizAlgebra R L₂] extends L₁ →ₗ[R] L₂ where
  /-- Compatibility of the underlying `R`-linear map with the ternary bracket. -/
  map_bracket₃' : ∀ x y z : L₁,
    toFun (bracket₃ x y z) = bracket₃ (toFun x) (toFun y) (toFun z)

namespace RightThreeLeibnizHom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
  [RightThreeLeibnizRing L₁] [RightThreeLeibnizAlgebra R L₁]
  [RightThreeLeibnizRing L₂] [RightThreeLeibnizAlgebra R L₂]
  [RightThreeLeibnizRing L₃] [RightThreeLeibnizAlgebra R L₃]

attribute [coe] RightThreeLeibnizHom.toLinearMap

/-- Coercion from a right `3`-Leibniz algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (RightThreeLeibnizHom R L₁ L₂) (L₁ →ₗ[R] L₂) :=
  ⟨RightThreeLeibnizHom.toLinearMap⟩

/-- `FunLike` instance on `RightThreeLeibnizHom`. -/
instance instFunLike : FunLike (RightThreeLeibnizHom R L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `RightThreeLeibnizHom`. -/
instance instLinearMapClass : LinearMapClass (RightThreeLeibnizHom R L₁ L₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : RightThreeLeibnizHom R L₁ L₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : RightThreeLeibnizHom R L₁ L₂) :
    ⇑(f : L₁ →ₗ[R] L₂) = f := rfl

@[simp] theorem mk_apply (f : L₁ →ₗ[R] L₂) (h) (x : L₁) :
    (⟨f, h⟩ : RightThreeLeibnizHom R L₁ L₂) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : L₁ →ₗ[R] L₂) (h) :
    ((⟨f, h⟩ : RightThreeLeibnizHom R L₁ L₂) : L₁ →ₗ[R] L₂) = f := rfl

@[simp] theorem map_bracket₃ (f : RightThreeLeibnizHom R L₁ L₂) (x y z : L₁) :
    f (bracket₃ x y z) = bracket₃ (f x) (f y) (f z) := f.map_bracket₃' x y z

@[ext] theorem ext {f g : RightThreeLeibnizHom R L₁ L₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity homomorphism of a right `3`-Leibniz algebra. -/
def id : RightThreeLeibnizHom R L₁ L₁ := ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩

/-- The zero homomorphism between right `3`-Leibniz algebras. -/
instance instZero : Zero (RightThreeLeibnizHom R L₁ L₂) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- `RightThreeLeibnizHom R L₁ L₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (RightThreeLeibnizHom R L₁ L₂) := ⟨0⟩

/-- Composition of right `3`-Leibniz algebra homomorphisms. -/
def comp (f : RightThreeLeibnizHom R L₂ L₃) (g : RightThreeLeibnizHom R L₁ L₂) :
    RightThreeLeibnizHom R L₁ L₃ :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ _ ↦ by simp⟩

@[simp, norm_cast] theorem coe_id : ⇑(id : RightThreeLeibnizHom R L₁ L₁) = _root_.id := by rfl

/-- Evaluation of `RightThreeLeibnizHom.id`. -/
theorem id_apply (x : L₁) : (id : RightThreeLeibnizHom R L₁ L₁) x = x := by rfl

@[simp] theorem toLinearMap_id :
    ((id : RightThreeLeibnizHom R L₁ L₁) : L₁ →ₗ[R] L₁) = LinearMap.id := by rfl

@[simp] theorem zero_apply (x : L₁) : (0 : RightThreeLeibnizHom R L₁ L₂) x = 0 := rfl

@[simp, norm_cast] theorem coe_comp (f : RightThreeLeibnizHom R L₂ L₃)
    (g : RightThreeLeibnizHom R L₁ L₂) : ⇑(f.comp g) = f ∘ g := by rfl

/-- Pointwise evaluation of composed right `3`-Leibniz algebra homomorphisms. -/
theorem comp_apply (f : RightThreeLeibnizHom R L₂ L₃) (g : RightThreeLeibnizHom R L₁ L₂)
    (x : L₁) : f.comp g x = f (g x) := by rfl

@[simp] theorem toLinearMap_comp (f : RightThreeLeibnizHom R L₂ L₃)
    (g : RightThreeLeibnizHom R L₁ L₂) :
    (f.comp g : L₁ →ₗ[R] L₃) = (f : L₂ →ₗ[R] L₃).comp (g : L₁ →ₗ[R] L₂) := by rfl

@[simp] theorem comp_id (f : RightThreeLeibnizHom R L₁ L₂) : f.comp id = f := by rfl

@[simp] theorem id_comp (f : RightThreeLeibnizHom R L₁ L₂) : id.comp f = f := by rfl

/-- Associativity of composition of right `3`-Leibniz algebra homomorphisms. -/
theorem comp_assoc {L₄ : Type*} [RightThreeLeibnizRing L₄] [RightThreeLeibnizAlgebra R L₄]
    (f : RightThreeLeibnizHom R L₃ L₄) (g : RightThreeLeibnizHom R L₂ L₃)
    (h : RightThreeLeibnizHom R L₁ L₂) : (f.comp g).comp h = f.comp (g.comp h) := by rfl

end RightThreeLeibnizHom

/-- An `R`-linear equivalence of right `3`-Leibniz algebras preserving `bracket₃`. -/
structure RightThreeLeibnizEquiv (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [RightThreeLeibnizRing L₁] [RightThreeLeibnizAlgebra R L₁]
    [RightThreeLeibnizRing L₂] [RightThreeLeibnizAlgebra R L₂]
    extends L₁ ≃ₗ[R] L₂, RightThreeLeibnizHom R L₁ L₂

/-- Reinterprets a `RightThreeLeibnizEquiv` as a `RightThreeLeibnizHom`. -/
add_decl_doc RightThreeLeibnizEquiv.toRightThreeLeibnizHom

namespace RightThreeLeibnizEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
  [RightThreeLeibnizRing L₁] [RightThreeLeibnizAlgebra R L₁]
  [RightThreeLeibnizRing L₂] [RightThreeLeibnizAlgebra R L₂]
  [RightThreeLeibnizRing L₃] [RightThreeLeibnizAlgebra R L₃]

attribute [coe] RightThreeLeibnizEquiv.toLinearEquiv

/-- Coercion from a right `3`-Leibniz algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (RightThreeLeibnizEquiv R L₁ L₂) (L₁ ≃ₗ[R] L₂) :=
  ⟨RightThreeLeibnizEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `RightThreeLeibnizEquiv`. -/
instance instEquivLike : EquivLike (RightThreeLeibnizEquiv R L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `RightThreeLeibnizEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (RightThreeLeibnizEquiv R L₁ L₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : RightThreeLeibnizEquiv R L₁ L₂) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : RightThreeLeibnizEquiv R L₁ L₂) :
    ⇑(e : L₁ ≃ₗ[R] L₂) = e := rfl

@[simp] theorem coe_toRightThreeLeibnizHom (e : RightThreeLeibnizEquiv R L₁ L₂) :
    ⇑e.toRightThreeLeibnizHom = e := rfl

@[simp] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (h) (x : L₁) :
    (⟨e, h⟩ : RightThreeLeibnizEquiv R L₁ L₂) x = e x := rfl

@[simp] theorem map_bracket₃ (e : RightThreeLeibnizEquiv R L₁ L₂) (x y z : L₁) :
    e (bracket₃ x y z) = bracket₃ (e x) (e y) (e z) := e.map_bracket₃' x y z

@[ext] theorem ext {e₁ e₂ : RightThreeLeibnizEquiv R L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity right `3`-Leibniz algebra equivalence on `L₁`. -/
def refl : RightThreeLeibnizEquiv R L₁ L₁ := ⟨LinearEquiv.refl R L₁, fun _ _ _ ↦ rfl⟩

/-- `RightThreeLeibnizEquiv R L₁ L₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (RightThreeLeibnizEquiv R L₁ L₁) := ⟨refl⟩

/-- Inverse of a right `3`-Leibniz algebra equivalence. -/
@[symm] def symm (e : RightThreeLeibnizEquiv R L₁ L₂) : RightThreeLeibnizEquiv R L₂ L₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket₃' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    have hxyz : e (e.toLinearEquiv.symm (bracket₃ x y z)) = bracket₃ x y z :=
      e.toLinearEquiv.apply_symm_apply (bracket₃ x y z)
    change e (e.toLinearEquiv.symm (bracket₃ x y z)) =
      e (bracket₃ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    rw [hxyz, map_bracket₃, hx, hy, hz]

/-- Composition of right `3`-Leibniz algebra equivalences. -/
@[trans] def trans (e₁ : RightThreeLeibnizEquiv R L₁ L₂) (e₂ : RightThreeLeibnizEquiv R L₂ L₃) :
    RightThreeLeibnizEquiv R L₁ L₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ _ ↦ by simp⟩

/-- Promotes a bijective right `3`-Leibniz algebra homomorphism to a `RightThreeLeibnizEquiv`. -/
noncomputable def ofBijective (f : RightThreeLeibnizHom R L₁ L₂) (hf : Function.Bijective f) :
    RightThreeLeibnizEquiv R L₁ L₂ :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_bracket₃'⟩

@[simp] theorem refl_apply (x : L₁) : (refl : RightThreeLeibnizEquiv R L₁ L₁) x = x := by rfl

@[simp] theorem symm_apply_apply (e : RightThreeLeibnizEquiv R L₁ L₂) (x : L₁) :
    RightThreeLeibnizEquiv.symm e (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : RightThreeLeibnizEquiv R L₁ L₂) (x : L₂) :
    e (RightThreeLeibnizEquiv.symm e x) = x := e.toLinearEquiv.apply_symm_apply x

@[simp] theorem symm_symm (e : RightThreeLeibnizEquiv R L₁ L₂) :
    RightThreeLeibnizEquiv.symm (RightThreeLeibnizEquiv.symm e) = e := by rfl

@[simp] theorem trans_apply (e₁ : RightThreeLeibnizEquiv R L₁ L₂)
    (e₂ : RightThreeLeibnizEquiv R L₂ L₃) (x : L₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

@[simp] theorem refl_trans (e : RightThreeLeibnizEquiv R L₁ L₂) : refl.trans e = e := by rfl

@[simp] theorem trans_refl (e : RightThreeLeibnizEquiv R L₁ L₂) : e.trans refl = e := by rfl

@[simp] theorem self_trans_symm (e : RightThreeLeibnizEquiv R L₁ L₂) :
    e.trans (RightThreeLeibnizEquiv.symm e) = refl := ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : RightThreeLeibnizEquiv R L₁ L₂) :
    (RightThreeLeibnizEquiv.symm e).trans e = refl := ext e.apply_symm_apply

@[simp] theorem ofBijective_apply (f : RightThreeLeibnizHom R L₁ L₂) (hf : Function.Bijective f)
    (x : L₁) : ofBijective f hf x = f x := by rfl

end RightThreeLeibnizEquiv

/-- An `R`-linear derivation of a right `3`-Leibniz `R`-algebra `L`. -/
structure RightThreeLeibnizDerivation (R : Type u) (L : Type v) [CommRing R]
    [RightThreeLeibnizRing L] [RightThreeLeibnizAlgebra R L] extends L →ₗ[R] L where
  /-- The ternary Leibniz derivation law across all three arguments of `bracket₃`. -/
  leibniz₃' : ∀ x₁ x₂ x₃ : L,
    toLinearMap (bracket₃ x₁ x₂ x₃) =
      bracket₃ (toLinearMap x₁) x₂ x₃ +
        bracket₃ x₁ (toLinearMap x₂) x₃ +
        bracket₃ x₁ x₂ (toLinearMap x₃)

namespace RightThreeLeibnizDerivation

variable {R : Type u} {L : Type v} [CommRing R] [RightThreeLeibnizRing L]
  [RightThreeLeibnizAlgebra R L]

attribute [coe] RightThreeLeibnizDerivation.toLinearMap

/-- Coercion from a right `3`-Leibniz derivation to its underlying `R`-linear endomorphism. -/
instance instCoeToLinearMap : CoeOut (RightThreeLeibnizDerivation R L) (L →ₗ[R] L) :=
  ⟨RightThreeLeibnizDerivation.toLinearMap⟩

/-- `FunLike` instance on `RightThreeLeibnizDerivation`. -/
instance instFunLike : FunLike (RightThreeLeibnizDerivation R L) L L where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `RightThreeLeibnizDerivation`. -/
instance instLinearMapClass : LinearMapClass (RightThreeLeibnizDerivation R L) R L L where
  map_add D x y := D.toLinearMap.map_add x y
  map_smulₛₗ D r x := D.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (D : RightThreeLeibnizDerivation R L) : D.toFun = ⇑D := rfl

@[simp, norm_cast] theorem coe_toLinearMap (D : RightThreeLeibnizDerivation R L) :
    ⇑(D : L →ₗ[R] L) = D := rfl

@[simp] theorem mk_apply (f : L →ₗ[R] L) (h) (x : L) :
    (⟨f, h⟩ : RightThreeLeibnizDerivation R L) x = f x := rfl

@[simp] theorem toLinearMap_mk (f : L →ₗ[R] L) (h) :
    ((⟨f, h⟩ : RightThreeLeibnizDerivation R L) : L →ₗ[R] L) = f := rfl

@[simp] theorem map_bracket₃ (D : RightThreeLeibnizDerivation R L) (x₁ x₂ x₃ : L) :
    D (bracket₃ x₁ x₂ x₃) =
      bracket₃ (D x₁) x₂ x₃ + bracket₃ x₁ (D x₂) x₃ + bracket₃ x₁ x₂ (D x₃) :=
  D.leibniz₃' x₁ x₂ x₃

@[ext] theorem ext {D₁ D₂ : RightThreeLeibnizDerivation R L} (h : ∀ x, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- The zero derivation of a right `3`-Leibniz algebra. -/
instance instZero : Zero (RightThreeLeibnizDerivation R L) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- `RightThreeLeibnizDerivation R L` is inhabited by the zero derivation. -/
instance instInhabited : Inhabited (RightThreeLeibnizDerivation R L) := ⟨0⟩

/-- Pointwise sum of two right `3`-Leibniz derivations. -/
instance instAdd : Add (RightThreeLeibnizDerivation R L) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap + D₂.toLinearMap, fun x₁ x₂ x₃ ↦ by
    simp only [LinearMap.add_apply, coe_toLinearMap, map_bracket₃, add_bracket₃,
      bracket₃_add_mid, bracket₃_add_right]
    abel⟩⟩

/-- Pointwise negation of a right `3`-Leibniz derivation. -/
instance instNeg : Neg (RightThreeLeibnizDerivation R L) :=
  ⟨fun D ↦ ⟨-D.toLinearMap, fun x₁ x₂ x₃ ↦ by
    simp only [LinearMap.neg_apply, coe_toLinearMap, map_bracket₃, neg_bracket₃,
      bracket₃_neg_mid, bracket₃_neg_right]
    abel⟩⟩

/-- Pointwise difference of two right `3`-Leibniz derivations. -/
instance instSub : Sub (RightThreeLeibnizDerivation R L) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap - D₂.toLinearMap, fun x₁ x₂ x₃ ↦ by
    simp only [LinearMap.sub_apply, coe_toLinearMap, map_bracket₃, sub_bracket₃,
      bracket₃_sub_mid, bracket₃_sub_right]
    abel⟩⟩

/-- `R`-scalar multiplication on right `3`-Leibniz derivations. -/
instance instSMul : SMul R (RightThreeLeibnizDerivation R L) :=
  ⟨fun r D ↦ ⟨r • D.toLinearMap, fun x₁ x₂ x₃ ↦ by
    simp only [LinearMap.smul_apply, coe_toLinearMap, map_bracket₃, smul_add,
      smul_bracket₃, bracket₃_smul_mid, bracket₃_smul_right]⟩⟩

/-- `AddCommGroup` structure on `RightThreeLeibnizDerivation R L`. -/
instance instAddCommGroup : AddCommGroup (RightThreeLeibnizDerivation R L) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Module R` structure on `RightThreeLeibnizDerivation R L`. -/
instance instModule : Module R (RightThreeLeibnizDerivation R L) where
  one_smul _ := ext fun _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul R _

@[simp] theorem zero_apply (x : L) : (0 : RightThreeLeibnizDerivation R L) x = 0 := rfl

@[simp] theorem add_apply (D₁ D₂ : RightThreeLeibnizDerivation R L) (x : L) :
    (D₁ + D₂) x = D₁ x + D₂ x := rfl

@[simp] theorem neg_apply (D : RightThreeLeibnizDerivation R L) (x : L) : (-D) x = -D x := rfl

@[simp] theorem sub_apply (D₁ D₂ : RightThreeLeibnizDerivation R L) (x : L) :
    (D₁ - D₂) x = D₁ x - D₂ x := rfl

@[simp] theorem smul_apply (r : R) (D : RightThreeLeibnizDerivation R L) (x : L) :
    (r • D) x = r • D x := rfl

@[simp] theorem toLinearMap_zero : ((0 : RightThreeLeibnizDerivation R L) : L →ₗ[R] L) = 0 := rfl

@[simp] theorem toLinearMap_add (D₁ D₂ : RightThreeLeibnizDerivation R L) :
    ((D₁ + D₂ : _) : L →ₗ[R] L) = (D₁ : L →ₗ[R] L) + D₂ := rfl

@[simp] theorem toLinearMap_neg (D : RightThreeLeibnizDerivation R L) :
    ((-D : _) : L →ₗ[R] L) = -(D : L →ₗ[R] L) := rfl

@[simp] theorem toLinearMap_sub (D₁ D₂ : RightThreeLeibnizDerivation R L) :
    ((D₁ - D₂ : _) : L →ₗ[R] L) = (D₁ : L →ₗ[R] L) - D₂ := rfl

@[simp] theorem toLinearMap_smul (r : R) (D : RightThreeLeibnizDerivation R L) :
    ((r • D : _) : L →ₗ[R] L) = r • (D : L →ₗ[R] L) := rfl

/-- Commutator bracket `⁅D₁, D₂⁆ = D₁ ∘ D₂ - D₂ ∘ D₁` on `RightThreeLeibnizDerivation R L`. -/
instance instBracket :
    Bracket (RightThreeLeibnizDerivation R L) (RightThreeLeibnizDerivation R L) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap,
    fun x₁ x₂ x₃ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, coe_toLinearMap, map_add,
        map_bracket₃, sub_bracket₃, bracket₃_sub_mid, bracket₃_sub_right]
      abel⟩⟩

@[simp] theorem lie_apply (D₁ D₂ : RightThreeLeibnizDerivation R L) (x : L) :
    ⁅D₁, D₂⁆ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

/-- `RightThreeLeibnizDerivation R L` is a Lie ring under the endomorphism commutator. -/
instance instLieRing : LieRing (RightThreeLeibnizDerivation R L) where
  add_lie _ _ _ := ext fun _ ↦ by simp only [lie_apply, add_apply, map_add]; abel
  lie_add _ _ _ := ext fun _ ↦ by simp only [lie_apply, add_apply, map_add]; abel
  lie_self _ := ext fun _ ↦ sub_self _
  leibniz_lie _ _ _ := ext fun _ ↦ by simp only [lie_apply, add_apply, map_sub]; abel

/-- `RightThreeLeibnizDerivation R L` is a Lie `R`-algebra under the endomorphism commutator. -/
instance instLieAlgebra : LieAlgebra R (RightThreeLeibnizDerivation R L) where
  lie_smul _ _ _ := ext fun _ ↦ by simp only [lie_apply, smul_apply, map_smul, smul_sub]

end RightThreeLeibnizDerivation

/-! ### Trilinear bracket map, right-adjoint derivations, and central elements -/

namespace RightThreeLeibnizAlgebra

section TrilinearAndCenter

variable (R : Type u) (L : Type v) [CommRing R] [RightThreeLeibnizRing L]
  [RightThreeLeibnizAlgebra R L]

/-- The ternary bracket `bracket₃` bundled as a curried `R`-trilinear map
`L →ₗ[R] L →ₗ[R] L →ₗ[R] L`. -/
def bracket₃Linear : L →ₗ[R] L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ bracket₃ x y z
          map_add' := bracket₃_add_right x y
          map_smul' := fun r z ↦ by simp }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ bracket₃_add_mid x y₁ y₂ z
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by simp }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ add_bracket₃ x₁ x₂ y z
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp

/-- The right-adjoint `R`-linear endomorphism `x ↦ bracket₃ x y₁ y₂` associated to `y₁, y₂ : L`. -/
def rightAd (y₁ y₂ : L) : L →ₗ[R] L where
  toFun x := bracket₃ x y₁ y₂
  map_add' x₁ x₂ := add_bracket₃ x₁ x₂ y₁ y₂
  map_smul' r x := by simp

/-- The right-adjoint operator `x ↦ bracket₃ x y₁ y₂` bundled as a `RightThreeLeibnizDerivation`. -/
def rightAdDeriv (y₁ y₂ : L) : RightThreeLeibnizDerivation R L :=
  ⟨rightAd R L y₁ y₂, fun x₁ x₂ x₃ ↦ bracket₃_right_leibniz x₁ x₂ x₃ y₁ y₂⟩

/-- The two-sided (three-slot) center of a right `3`-Leibniz `R`-algebra `L`, consisting of all
elements `c : L` such that `bracket₃ c x y = 0`, `bracket₃ x c y = 0`, and `bracket₃ x y c = 0`
for all `x, y : L`. -/
def center : Submodule R L where
  carrier := {c : L | ∀ x y : L, bracket₃ c x y = 0 ∧ bracket₃ x c y = 0 ∧ bracket₃ x y c = 0}
  zero_mem' x y := ⟨zero_bracket₃ x y, bracket₃_zero_mid x y, bracket₃_zero_right x y⟩
  add_mem' ha hb x y :=
    ⟨by rw [add_bracket₃, (ha x y).1, (hb x y).1, add_zero],
     by rw [bracket₃_add_mid, (ha x y).2.1, (hb x y).2.1, add_zero],
     by rw [bracket₃_add_right, (ha x y).2.2, (hb x y).2.2, add_zero]⟩
  smul_mem' r c hc x y :=
    ⟨by rw [smul_bracket₃, (hc x y).1, smul_zero],
     by rw [bracket₃_smul_mid, (hc x y).2.1, smul_zero],
     by rw [bracket₃_smul_right, (hc x y).2.2, smul_zero]⟩

/-- An element `c : L` is central in a right `3`-Leibniz `R`-algebra `L` if all ternary brackets
involving `c` in any of the three slots vanish. -/
def IsCentral (c : L) : Prop := c ∈ center R L

variable {R L}

@[simp] theorem bracket₃Linear_apply (x y z : L) :
    bracket₃Linear R L x y z = bracket₃ x y z := by rfl

@[simp] theorem rightAd_apply (y₁ y₂ x : L) : rightAd R L y₁ y₂ x = bracket₃ x y₁ y₂ := by rfl

@[simp] theorem rightAd_zero_left (y₂ : L) : rightAd R L 0 y₂ = 0 :=
  LinearMap.ext fun x ↦ bracket₃_zero_mid x y₂

@[simp] theorem rightAd_zero_right (y₁ : L) : rightAd R L y₁ 0 = 0 :=
  LinearMap.ext fun x ↦ bracket₃_zero_right x y₁

/-- Additivity of `rightAd` in its first parameter. -/
theorem rightAd_add_left (y₁ y₁' y₂ : L) :
    rightAd R L (y₁ + y₁') y₂ = rightAd R L y₁ y₂ + rightAd R L y₁' y₂ :=
  LinearMap.ext fun x ↦ bracket₃_add_mid x y₁ y₁' y₂

/-- Additivity of `rightAd` in its second parameter. -/
theorem rightAd_add_right (y₁ y₂ y₂' : L) :
    rightAd R L y₁ (y₂ + y₂') = rightAd R L y₁ y₂ + rightAd R L y₁ y₂' :=
  LinearMap.ext fun x ↦ bracket₃_add_right x y₁ y₂ y₂'

/-- Scalar compatibility of `rightAd` in its first parameter. -/
theorem rightAd_smul_left (r : R) (y₁ y₂ : L) :
    rightAd R L (r • y₁) y₂ = r • rightAd R L y₁ y₂ :=
  LinearMap.ext fun x ↦ bracket₃_smul_mid r x y₁ y₂

/-- Scalar compatibility of `rightAd` in its second parameter. -/
theorem rightAd_smul_right (r : R) (y₁ y₂ : L) :
    rightAd R L y₁ (r • y₂) = r • rightAd R L y₁ y₂ :=
  LinearMap.ext fun x ↦ bracket₃_smul_right r x y₁ y₂

@[simp] theorem rightAdDeriv_apply (y₁ y₂ x : L) :
    rightAdDeriv R L y₁ y₂ x = bracket₃ x y₁ y₂ := by rfl

@[simp] theorem toLinearMap_rightAdDeriv (y₁ y₂ : L) :
    (rightAdDeriv R L y₁ y₂ : L →ₗ[R] L) = rightAd R L y₁ y₂ := by rfl

/-- The commutator of any ternary derivation `D` with an inner right-adjoint derivation
`rightAdDeriv R L y₁ y₂` is `rightAdDeriv R L (D y₁) y₂ + rightAdDeriv R L y₁ (D y₂)`, showing
that inner right-adjoint derivations span a Lie ideal of `RightThreeLeibnizDerivation R L`. -/
theorem lie_rightAdDeriv (D : RightThreeLeibnizDerivation R L) (y₁ y₂ : L) :
    ⁅D, rightAdDeriv R L y₁ y₂⁆ =
      rightAdDeriv R L (D y₁) y₂ + rightAdDeriv R L y₁ (D y₂) := by
  ext x
  simp only [RightThreeLeibnizDerivation.lie_apply, rightAdDeriv_apply,
    RightThreeLeibnizDerivation.map_bracket₃, RightThreeLeibnizDerivation.add_apply]
  abel

@[simp] theorem mem_center_iff {c : L} :
    c ∈ center R L ↔
      ∀ x y : L, bracket₃ c x y = 0 ∧ bracket₃ x c y = 0 ∧ bracket₃ x y c = 0 := by rfl

/-- Unapplied characterization of `IsCentral R L c`. -/
theorem isCentral_def (c : L) :
    IsCentral R L c =
      (∀ x y : L, bracket₃ c x y = 0 ∧ bracket₃ x c y = 0 ∧ bracket₃ x y c = 0) := by rfl

@[simp] theorem isCentral_iff {c : L} :
    IsCentral R L c ↔
      ∀ x y : L, bracket₃ c x y = 0 ∧ bracket₃ x c y = 0 ∧ bracket₃ x y c = 0 := by rfl

/-- Membership in `center R L` is equivalent to `IsCentral R L`. -/
theorem mem_center_iff_isCentral {c : L} : c ∈ center R L ↔ IsCentral R L c := by rfl

/-- Zero is central in every right `3`-Leibniz algebra. -/
theorem isCentral_zero : IsCentral R L 0 := (center R L).zero_mem

/-- Central elements are closed under addition. -/
theorem IsCentral.add {c₁ c₂ : L} (h₁ : IsCentral R L c₁) (h₂ : IsCentral R L c₂) :
    IsCentral R L (c₁ + c₂) := (center R L).add_mem h₁ h₂

/-- Central elements are closed under negation. -/
theorem IsCentral.neg {c : L} (h : IsCentral R L c) : IsCentral R L (-c) := (center R L).neg_mem h

/-- Central elements are closed under subtraction. -/
theorem IsCentral.sub {c₁ c₂ : L} (h₁ : IsCentral R L c₁) (h₂ : IsCentral R L c₂) :
    IsCentral R L (c₁ - c₂) := (center R L).sub_mem h₁ h₂

/-- Central elements are closed under scalar multiplication. -/
theorem IsCentral.smul {c : L} (r : R) (h : IsCentral R L c) : IsCentral R L (r • c) :=
  (center R L).smul_mem r h

/-- A central element vanishes in the first slot of `bracket₃`. -/
theorem IsCentral.bracket₃_left {c : L} (hc : IsCentral R L c) (x y : L) : bracket₃ c x y = 0 :=
  (hc x y).1

/-- A central element vanishes in the second slot of `bracket₃`. -/
theorem IsCentral.bracket₃_mid {c : L} (hc : IsCentral R L c) (x y : L) : bracket₃ x c y = 0 :=
  (hc x y).2.1

/-- A central element vanishes in the third slot of `bracket₃`. -/
theorem IsCentral.bracket₃_right {c : L} (hc : IsCentral R L c) (x y : L) : bracket₃ x y c = 0 :=
  (hc x y).2.2

/-- Right `3`-Leibniz equivalences preserve central elements. -/
theorem IsCentral.map_equiv {L' : Type w} [RightThreeLeibnizRing L']
    [RightThreeLeibnizAlgebra R L'] (e : RightThreeLeibnizEquiv R L L') {c : L}
    (hc : IsCentral R L c) : IsCentral R L' (e c) := fun x' y' ↦ by
  have hx : e (e.symm x') = x' := e.apply_symm_apply x'
  have hy : e (e.symm y') = y' := e.apply_symm_apply y'
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx, ← hy, ← e.map_bracket₃, hc.bracket₃_left, map_zero]
  · rw [← hx, ← hy, ← e.map_bracket₃, hc.bracket₃_mid, map_zero]
  · rw [← hx, ← hy, ← e.map_bracket₃, hc.bracket₃_right, map_zero]

end TrilinearAndCenter

/-! ### Casas–Loday–Pirashvili bridge from `RightLeibnizAlgebra` to `RightThreeLeibnizAlgebra` -/

/-- Type wrapper equipping a right Leibniz ring or `R`-algebra `E` with the Casas–Loday–Pirashvili
iterated right `3`-Leibniz bracket `bracket₃ x y z = ⁅x.val, ⁅y.val, z.val⁆⁆`. -/
@[ext]
structure OfRightLeibniz (E : Type v) where
  /-- Wraps an element of `E` inside `OfRightLeibniz E`. -/
  ofVal ::
  /-- Underlying element of `E`. -/
  val : E

namespace OfRightLeibniz

section RingStructure

variable {E : Type v}

@[simp] theorem val_ofVal (x : E) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : OfRightLeibniz E) : ofVal x.val = x := rfl

/-- `OfRightLeibniz.ofVal` is injective. -/
theorem ofVal_inj {x y : E} : (ofVal x : OfRightLeibniz E) = ofVal y ↔ x = y :=
  ⟨congrArg val, congrArg ofVal⟩

/-- `Nontrivial` transfers to `OfRightLeibniz E`. -/
instance instNontrivial [Nontrivial E] : Nontrivial (OfRightLeibniz E) :=
  ⟨let ⟨x, y, h⟩ := exists_pair_ne E; ⟨ofVal x, ofVal y, fun heq ↦ h (congrArg val heq)⟩⟩

variable [RightLeibnizRing E]

/-- Zero element of `OfRightLeibniz E`. -/
instance instZero : Zero (OfRightLeibniz E) := ⟨ofVal 0⟩

/-- Addition on `OfRightLeibniz E`. -/
instance instAdd : Add (OfRightLeibniz E) := ⟨fun x y ↦ ofVal (x.val + y.val)⟩

/-- Negation on `OfRightLeibniz E`. -/
instance instNeg : Neg (OfRightLeibniz E) := ⟨fun x ↦ ofVal (-x.val)⟩

/-- Subtraction on `OfRightLeibniz E`. -/
instance instSub : Sub (OfRightLeibniz E) := ⟨fun x y ↦ ofVal (x.val - y.val)⟩

/-- `Inhabited` instance on `OfRightLeibniz E`. -/
instance instInhabited : Inhabited (OfRightLeibniz E) := ⟨0⟩

@[simp] theorem val_zero : (0 : OfRightLeibniz E).val = 0 := rfl

@[simp] theorem val_add (x y : OfRightLeibniz E) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : OfRightLeibniz E) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : OfRightLeibniz E) : (x - y).val = x.val - y.val := rfl

@[simp] theorem ofVal_zero : ofVal (0 : E) = 0 := rfl

/-- `ofVal` commutes with addition. -/
theorem ofVal_add (x y : E) : ofVal (x + y) = ofVal x + ofVal y := rfl

/-- `ofVal` commutes with negation. -/
theorem ofVal_neg (x : E) : ofVal (-x) = -ofVal x := rfl

/-- `ofVal` commutes with subtraction. -/
theorem ofVal_sub (x y : E) : ofVal (x - y) = ofVal x - ofVal y := rfl

/-- `AddCommGroup` structure on `OfRightLeibniz E`. -/
instance instAddCommGroup : AddCommGroup (OfRightLeibniz E) where
  add_assoc _ _ _ := OfRightLeibniz.ext (add_assoc _ _ _)
  zero_add _ := OfRightLeibniz.ext (zero_add _)
  add_zero _ := OfRightLeibniz.ext (add_zero _)
  add_comm _ _ := OfRightLeibniz.ext (add_comm _ _)
  neg_add_cancel _ := OfRightLeibniz.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := OfRightLeibniz.ext (sub_eq_add_neg _ _)
  nsmul n x := ofVal (n • x.val)
  nsmul_zero _ := OfRightLeibniz.ext (zero_nsmul _)
  nsmul_succ n x := OfRightLeibniz.ext (succ_nsmul x.val n)
  zsmul a x := ofVal (a • x.val)
  zsmul_zero' _ := OfRightLeibniz.ext (zero_zsmul _)
  zsmul_succ' n x := OfRightLeibniz.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := OfRightLeibniz.ext (SubNegMonoid.zsmul_neg' n x.val)

/-- Every right Leibniz ring `E` becomes a right `3`-Leibniz ring on `OfRightLeibniz E` via
`bracket₃ x y z = ofVal ⁅x.val, ⁅y.val, z.val⁆⁆`, because right multiplication by `⁅y.val, z.val⁆`
is a derivation of the binary right Leibniz bracket on `E`. -/
instance instRightThreeLeibnizRing : RightThreeLeibnizRing (OfRightLeibniz E) where
  bracket₃ x y z := ofVal ⁅x.val, ⁅y.val, z.val⁆⁆
  add_bracket₃ _ _ _ _ := OfRightLeibniz.ext <| by simp
  bracket₃_add_mid _ _ _ _ := OfRightLeibniz.ext <| by simp
  bracket₃_add_right _ _ _ _ := OfRightLeibniz.ext <| by simp
  bracket₃_right_leibniz x₁ x₂ x₃ y₁ y₂ := OfRightLeibniz.ext <| by
    change ⁅⁅x₁.val, ⁅x₂.val, x₃.val⁆⁆, ⁅y₁.val, y₂.val⁆⁆ =
      ⁅⁅x₁.val, ⁅y₁.val, y₂.val⁆⁆, ⁅x₂.val, x₃.val⁆⁆ +
        ⁅x₁.val, ⁅⁅x₂.val, ⁅y₁.val, y₂.val⁆⁆, x₃.val⁆⁆ +
        ⁅x₁.val, ⁅x₂.val, ⁅x₃.val, ⁅y₁.val, y₂.val⁆⁆⁆⁆
    rw [RightLeibnizRing.lie_right_leibniz x₁.val ⁅x₂.val, x₃.val⁆ ⁅y₁.val, y₂.val⁆,
      RightLeibnizRing.lie_right_leibniz x₂.val x₃.val ⁅y₁.val, y₂.val⁆,
      RightLeibnizRing.lie_add, add_assoc]

/-- Explicit formula for `bracket₃` on `OfRightLeibniz E`. -/
theorem bracket₃_def (x y z : OfRightLeibniz E) :
    bracket₃ x y z = ofVal ⁅x.val, ⁅y.val, z.val⁆⁆ := rfl

@[simp] theorem val_bracket₃ (x y z : OfRightLeibniz E) :
    (bracket₃ x y z).val = ⁅x.val, ⁅y.val, z.val⁆⁆ := rfl

@[simp] theorem ofVal_bracket₃ (x y z : E) :
    bracket₃ (ofVal x) (ofVal y) (ofVal z) = ofVal ⁅x, ⁅y, z⁆⁆ := rfl

end RingStructure

section AlgebraStructure

variable {R : Type u} {E : Type v} [CommRing R] [RightLeibnizRing E] [RightLeibnizAlgebra R E]

/-- `R`-scalar multiplication on `OfRightLeibniz E`. -/
instance instSMul : SMul R (OfRightLeibniz E) := ⟨fun r x ↦ ofVal (r • x.val)⟩

@[simp] theorem val_smul (r : R) (x : OfRightLeibniz E) : (r • x).val = r • x.val := rfl

/-- `ofVal` commutes with `R`-scalar multiplication. -/
theorem ofVal_smul (r : R) (x : E) : ofVal (r • x) = r • ofVal x := rfl

/-- `Module R` structure on `OfRightLeibniz E`. -/
instance instModule : Module R (OfRightLeibniz E) where
  one_smul _ := OfRightLeibniz.ext (one_smul R _)
  mul_smul _ _ _ := OfRightLeibniz.ext (mul_smul _ _ _)
  smul_zero _ := OfRightLeibniz.ext (smul_zero _)
  smul_add _ _ _ := OfRightLeibniz.ext (smul_add _ _ _)
  add_smul _ _ _ := OfRightLeibniz.ext (add_smul _ _ _)
  zero_smul _ := OfRightLeibniz.ext (zero_smul R _)

/-- Casas–Loday–Pirashvili `RightThreeLeibnizAlgebra R` instance on `OfRightLeibniz E`. -/
instance instRightThreeLeibnizAlgebra : RightThreeLeibnizAlgebra R (OfRightLeibniz E) where
  smul_bracket₃ _ _ _ _ := OfRightLeibniz.ext <| by simp
  bracket₃_smul_mid _ _ _ _ := OfRightLeibniz.ext <| by simp
  bracket₃_smul_right _ _ _ _ := OfRightLeibniz.ext <| by simp

variable (R E) in
/-- The canonical `R`-linear equivalence `E ≃ₗ[R] OfRightLeibniz E`. -/
def linearEquiv : E ≃ₗ[R] OfRightLeibniz E where
  toFun := ofVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem linearEquiv_apply (x : E) : linearEquiv R E x = ofVal x := by rfl

@[simp] theorem linearEquiv_symm_apply (x : OfRightLeibniz E) :
    (linearEquiv R E).symm x = x.val := by rfl

/-- Every element in `RightLeibnizAlgebra.center R E` becomes central in the induced right
`3`-Leibniz algebra `OfRightLeibniz E`. -/
theorem isCentral_ofVal_of_mem_center {c : E} (hc : c ∈ RightLeibnizAlgebra.center R E) :
    IsCentral R (OfRightLeibniz E) (ofVal c) := fun x y ↦ by
  refine ⟨OfRightLeibniz.ext ?_, OfRightLeibniz.ext ?_, OfRightLeibniz.ext ?_⟩
  · simp [hc.1 ⁅x.val, y.val⁆]
  · simp [hc.1 y.val]
  · simp [hc.2 y.val]

/-- Functoriality of `OfRightLeibniz` on `RightLeibnizHom`. -/
def mapHom {E₂ : Type w} [RightLeibnizRing E₂] [RightLeibnizAlgebra R E₂]
    (f : RightLeibnizHom R E E₂) :
    RightThreeLeibnizHom R (OfRightLeibniz E) (OfRightLeibniz E₂) where
  toFun x := ofVal (f x.val)
  map_add' x y := OfRightLeibniz.ext (map_add f x.val y.val)
  map_smul' r x := OfRightLeibniz.ext (map_smul f r x.val)
  map_bracket₃' _ _ _ := OfRightLeibniz.ext <| by simp

@[simp] theorem mapHom_apply {E₂ : Type w} [RightLeibnizRing E₂] [RightLeibnizAlgebra R E₂]
    (f : RightLeibnizHom R E E₂) (x : OfRightLeibniz E) : mapHom f x = ofVal (f x.val) := by rfl

/-- Functoriality of `OfRightLeibniz` on `RightLeibnizEquiv`. -/
def mapEquiv {E₂ : Type w} [RightLeibnizRing E₂] [RightLeibnizAlgebra R E₂]
    (e : RightLeibnizEquiv R E E₂) :
    RightThreeLeibnizEquiv R (OfRightLeibniz E) (OfRightLeibniz E₂) where
  toFun x := ofVal (e x.val)
  map_add' x y := OfRightLeibniz.ext (map_add e x.val y.val)
  map_smul' r x := OfRightLeibniz.ext (map_smul e r x.val)
  invFun y := ofVal (e.symm y.val)
  left_inv x := OfRightLeibniz.ext (e.symm_apply_apply x.val)
  right_inv y := OfRightLeibniz.ext (e.apply_symm_apply y.val)
  map_bracket₃' _ _ _ := OfRightLeibniz.ext <| by simp

@[simp] theorem mapEquiv_apply {E₂ : Type w} [RightLeibnizRing E₂] [RightLeibnizAlgebra R E₂]
    (e : RightLeibnizEquiv R E E₂) (x : OfRightLeibniz E) :
    mapEquiv e x = ofVal (e x.val) := by rfl

@[simp] theorem mapEquiv_symm_apply {E₂ : Type w} [RightLeibnizRing E₂] [RightLeibnizAlgebra R E₂]
    (e : RightLeibnizEquiv R E E₂) (y : OfRightLeibniz E₂) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := by rfl

end AlgebraStructure

end OfRightLeibniz

/-! ### Casas–Loday–Pirashvili fundamental-object right Leibniz algebra on `L ⊗[R] L` -/

/-- Type wrapper around `L ⊗[R] L` carrying the Casas–Loday–Pirashvili fundamental-object right
Leibniz `R`-algebra structure associated to a right `3`-Leibniz `R`-algebra `L`. -/
@[ext]
structure TensorSquare (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L] where
  /-- Wraps a tensor in `L ⊗[R] L` as an element of `TensorSquare R L`. -/
  ofTensor ::
  /-- Underlying tensor in `L ⊗[R] L`. -/
  val : L ⊗[R] L

namespace TensorSquare

section ModuleStructure

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

@[simp] theorem val_ofTensor (t : L ⊗[R] L) : (ofTensor t).val = t := rfl

@[simp] theorem ofTensor_val (x : TensorSquare R L) : ofTensor x.val = x := rfl

/-- `TensorSquare.ofTensor` is injective. -/
theorem ofTensor_inj {u v : L ⊗[R] L} :
    (ofTensor u : TensorSquare R L) = ofTensor v ↔ u = v :=
  ⟨congrArg val, congrArg ofTensor⟩

/-- Zero element of `TensorSquare R L`. -/
instance instZero : Zero (TensorSquare R L) := ⟨ofTensor 0⟩

/-- Addition on `TensorSquare R L`. -/
instance instAdd : Add (TensorSquare R L) := ⟨fun x y ↦ ofTensor (x.val + y.val)⟩

/-- Negation on `TensorSquare R L`. -/
instance instNeg : Neg (TensorSquare R L) := ⟨fun x ↦ ofTensor (-x.val)⟩

/-- Subtraction on `TensorSquare R L`. -/
instance instSub : Sub (TensorSquare R L) := ⟨fun x y ↦ ofTensor (x.val - y.val)⟩

/-- `R`-scalar multiplication on `TensorSquare R L`. -/
instance instSMul : SMul R (TensorSquare R L) := ⟨fun r x ↦ ofTensor (r • x.val)⟩

/-- `Inhabited` instance on `TensorSquare R L`. -/
instance instInhabited : Inhabited (TensorSquare R L) := ⟨0⟩

@[simp] theorem val_zero : (0 : TensorSquare R L).val = 0 := rfl

@[simp] theorem val_add (x y : TensorSquare R L) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : TensorSquare R L) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : TensorSquare R L) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (r : R) (x : TensorSquare R L) : (r • x).val = r • x.val := rfl

@[simp] theorem ofTensor_zero : ofTensor (0 : L ⊗[R] L) = 0 := rfl

/-- `ofTensor` commutes with addition. -/
theorem ofTensor_add (u v : L ⊗[R] L) :
    (ofTensor (u + v) : TensorSquare R L) = ofTensor u + ofTensor v := rfl

/-- `ofTensor` commutes with negation. -/
theorem ofTensor_neg (u : L ⊗[R] L) :
    (ofTensor (-u) : TensorSquare R L) = -ofTensor u := rfl

/-- `ofTensor` commutes with subtraction. -/
theorem ofTensor_sub (u v : L ⊗[R] L) :
    (ofTensor (u - v) : TensorSquare R L) = ofTensor u - ofTensor v := rfl

/-- `ofTensor` commutes with `R`-scalar multiplication. -/
theorem ofTensor_smul (r : R) (u : L ⊗[R] L) :
    (ofTensor (r • u) : TensorSquare R L) = r • ofTensor u := rfl

/-- `AddCommGroup` structure on `TensorSquare R L`. -/
instance instAddCommGroup : AddCommGroup (TensorSquare R L) where
  add_assoc _ _ _ := TensorSquare.ext (add_assoc _ _ _)
  zero_add _ := TensorSquare.ext (zero_add _)
  add_zero _ := TensorSquare.ext (add_zero _)
  add_comm _ _ := TensorSquare.ext (add_comm _ _)
  neg_add_cancel _ := TensorSquare.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TensorSquare.ext (sub_eq_add_neg _ _)
  nsmul n x := ofTensor (n • x.val)
  nsmul_zero _ := TensorSquare.ext (zero_nsmul _)
  nsmul_succ n x := TensorSquare.ext (succ_nsmul x.val n)
  zsmul a x := ofTensor (a • x.val)
  zsmul_zero' _ := TensorSquare.ext (zero_zsmul _)
  zsmul_succ' n x := TensorSquare.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := TensorSquare.ext (SubNegMonoid.zsmul_neg' n x.val)

/-- `Module R` structure on `TensorSquare R L`. -/
instance instModule : Module R (TensorSquare R L) where
  one_smul _ := TensorSquare.ext (one_smul R _)
  mul_smul _ _ _ := TensorSquare.ext (mul_smul _ _ _)
  smul_zero _ := TensorSquare.ext (smul_zero _)
  smul_add _ _ _ := TensorSquare.ext (smul_add _ _ _)
  add_smul _ _ _ := TensorSquare.ext (add_smul _ _ _)
  zero_smul _ := TensorSquare.ext (zero_smul R _)

variable (R L) in
/-- Canonical `R`-linear equivalence `(L ⊗[R] L) ≃ₗ[R] TensorSquare R L`. -/
def linearEquiv : (L ⊗[R] L) ≃ₗ[R] TensorSquare R L where
  toFun := ofTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem linearEquiv_apply (t : L ⊗[R] L) : linearEquiv R L t = ofTensor t := by rfl

@[simp] theorem linearEquiv_symm_apply (x : TensorSquare R L) :
    (linearEquiv R L).symm x = x.val := by rfl

end ModuleStructure

section LeibnizStructure

variable (R : Type u) (L : Type v) [CommRing R] [RightThreeLeibnizRing L]
  [RightThreeLeibnizAlgebra R L]

/-- Tensor-square derivation lift `(y₁, y₂) ↦ rightAd R L y₁ y₂ ⊗ id + id ⊗ rightAd R L y₁ y₂`,
bundled `R`-bilinearly in `(y₁, y₂)`. -/
private def rightAdTensorBil : L →ₗ[R] L →ₗ[R] (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) where
  toFun y₁ :=
    { toFun := fun y₂ ↦
        TensorProduct.map (rightAd R L y₁ y₂) LinearMap.id +
          TensorProduct.map LinearMap.id (rightAd R L y₁ y₂)
      map_add' := fun y₂ y₂' ↦ TensorProduct.ext' fun a₁ a₂ ↦ by
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          rightAd_apply, bracket₃_add_right, TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      map_smul' := fun r y₂ ↦ TensorProduct.ext' fun a₁ a₂ ↦ by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, RingHom.id_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, rightAd_apply, bracket₃_smul_right,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add] }
  map_add' y₁ y₁' := LinearMap.ext fun y₂ ↦ TensorProduct.ext' fun a₁ a₂ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, rightAd_apply, bracket₃_add_mid, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  map_smul' r y₁ := LinearMap.ext fun y₂ ↦ TensorProduct.ext' fun a₁ a₂ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      RingHom.id_apply, TensorProduct.map_tmul, LinearMap.id_apply, rightAd_apply,
      bracket₃_smul_mid, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

/-- The Casas–Loday–Pirashvili `R`-bilinear bracket on `L ⊗[R] L`, sending
`(a₁ ⊗ₜ a₂, b₁ ⊗ₜ b₂)` to `bracket₃ a₁ b₁ b₂ ⊗ₜ a₂ + a₁ ⊗ₜ bracket₃ a₂ b₁ b₂`. -/
def tensorBracketBil : (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) →ₗ[R] (L ⊗[R] L) :=
  (TensorProduct.lift (rightAdTensorBil R L)).flip

variable {R L}

@[simp] theorem tensorBracketBil_tmul (a₁ a₂ b₁ b₂ : L) :
    tensorBracketBil R L (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) =
      bracket₃ a₁ b₁ b₂ ⊗ₜ[R] a₂ + a₁ ⊗ₜ[R] bracket₃ a₂ b₁ b₂ := by rfl

private theorem tensorBracketBil_lie_leibniz (u v w : L ⊗[R] L) :
    tensorBracketBil R L u (tensorBracketBil R L v w) =
      tensorBracketBil R L (tensorBracketBil R L u v) w -
        tensorBracketBil R L (tensorBracketBil R L u w) v := by
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      induction w using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        simp only [tensorBracketBil_tmul, map_add, LinearMap.add_apply]
        rw [bracket₃_right_leibniz a₁ b₁ b₂ c₁ c₂, bracket₃_right_leibniz a₂ b₁ b₂ c₁ c₂]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [map_add, LinearMap.add_apply, hw₁, hw₂]; abel
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, LinearMap.add_apply, hv₁, hv₂]; abel
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, hu₁, hu₂]; abel

/-- Binary bracket on `TensorSquare R L` induced by `tensorBracketBil R L`. -/
instance instBracket : Bracket (TensorSquare R L) (TensorSquare R L) :=
  ⟨fun u v ↦ ofTensor (tensorBracketBil R L u.val v.val)⟩

@[simp] theorem val_bracket (u v : TensorSquare R L) :
    ⁅u, v⁆.val = tensorBracketBil R L u.val v.val := rfl

/-- Evaluation of the fundamental-object bracket on pure tensors in `TensorSquare R L`. -/
@[simp] theorem ofTensor_bracket_ofTensor (a₁ a₂ b₁ b₂ : L) :
    ⁅(ofTensor (a₁ ⊗ₜ[R] a₂) : TensorSquare R L), ofTensor (b₁ ⊗ₜ[R] b₂)⁆ =
      ofTensor (bracket₃ a₁ b₁ b₂ ⊗ₜ[R] a₂ + a₁ ⊗ₜ[R] bracket₃ a₂ b₁ b₂) := by rfl

/-- Casas–Loday–Pirashvili `RightLeibnizRing` instance on `TensorSquare R L`. -/
instance instRightLeibnizRing : RightLeibnizRing (TensorSquare R L) where
  add_lie _ _ _ := TensorSquare.ext <| by simp
  lie_add _ _ _ := TensorSquare.ext <| by simp
  lie_leibniz u v w := by exact TensorSquare.ext (tensorBracketBil_lie_leibniz u.val v.val w.val)

/-- Casas–Loday–Pirashvili `RightLeibnizAlgebra R` instance on `TensorSquare R L`. -/
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (TensorSquare R L) where
  smul_lie _ _ _ := TensorSquare.ext <| by simp
  lie_smul _ _ _ := TensorSquare.ext <| by simp

/-- If `c` is central in `L`, then `ofTensor (c ⊗ₜ[R] x)` lies in the right annihilator of
`TensorSquare R L` for every `x : L`. -/
theorem mem_rightAnnihilator_ofTensor_tmul_left {c : L} (hc : IsCentral R L c) (x : L) :
    ofTensor (c ⊗ₜ[R] x) ∈ RightLeibnizAlgebra.rightAnnihilator R (TensorSquare R L) := by
  rintro ⟨u⟩
  apply TensorSquare.ext
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ => simp [(hc a₁ x).2.1, (hc a₂ x).2.1]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [val_bracket, map_add, LinearMap.add_apply, val_zero] at hu₁ hu₂ ⊢
    rw [hu₁, hu₂, add_zero]

/-- If `c` is central in `L`, then `ofTensor (x ⊗ₜ[R] c)` lies in the right annihilator of
`TensorSquare R L` for every `x : L`. -/
theorem mem_rightAnnihilator_ofTensor_tmul_right {c : L} (hc : IsCentral R L c) (x : L) :
    ofTensor (x ⊗ₜ[R] c) ∈ RightLeibnizAlgebra.rightAnnihilator R (TensorSquare R L) := by
  rintro ⟨u⟩
  apply TensorSquare.ext
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ => simp [(hc a₁ x).2.2, (hc a₂ x).2.2]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [val_bracket, map_add, LinearMap.add_apply, val_zero] at hu₁ hu₂ ⊢
    rw [hu₁, hu₂, add_zero]

/-- If both `c₁` and `c₂` are central in `L`, then `ofTensor (c₁ ⊗ₜ[R] c₂)` lies in the two-sided
center `RightLeibnizAlgebra.center R (TensorSquare R L)`. -/
theorem mem_center_ofTensor_tmul_of_isCentral {c₁ c₂ : L}
    (hc₁ : IsCentral R L c₁) (hc₂ : IsCentral R L c₂) :
    ofTensor (c₁ ⊗ₜ[R] c₂) ∈ RightLeibnizAlgebra.center R (TensorSquare R L) := by
  refine ⟨?_, mem_rightAnnihilator_ofTensor_tmul_left hc₁ c₂⟩
  rintro ⟨u⟩
  apply TensorSquare.ext
  induction u using TensorProduct.inductionOn with
  | tmul b₁ b₂ => simp [(hc₁ b₁ b₂).1, (hc₂ b₁ b₂).1]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [val_bracket, map_add, val_zero] at hu₁ hu₂ ⊢
    rw [hu₁, hu₂, add_zero]

/-- If `c` is central in `L`, then the diagonal pure tensor `ofTensor (c ⊗ₜ[R] c)` lies in the
two-sided center `RightLeibnizAlgebra.center R (TensorSquare R L)`. -/
theorem isCentral_ofTensor_tmul_of_isCentral {c : L} (hc : IsCentral R L c) :
    ofTensor (c ⊗ₜ[R] c) ∈ RightLeibnizAlgebra.center R (TensorSquare R L) :=
  mem_center_ofTensor_tmul_of_isCentral hc hc

variable (R L) in
private def negRightAdBil : L →ₗ[R] L →ₗ[R] RightThreeLeibnizDerivation R L where
  toFun y₁ :=
    { toFun := fun y₂ ↦ -rightAdDeriv R L y₁ y₂
      map_add' := fun y₂ y₂' ↦ by
        ext x
        simp only [RightThreeLeibnizDerivation.neg_apply, rightAdDeriv_apply,
          RightThreeLeibnizDerivation.add_apply, bracket₃_add_right, neg_add]
      map_smul' := fun r y₂ ↦ by ext x; simp [smul_neg] }
  map_add' y₁ y₁' := LinearMap.ext fun y₂ ↦ by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RightThreeLeibnizDerivation.neg_apply,
      rightAdDeriv_apply, LinearMap.add_apply, RightThreeLeibnizDerivation.add_apply,
      bracket₃_add_mid, neg_add]
  map_smul' r y₁ := LinearMap.ext fun y₂ ↦ by ext x; simp [smul_neg]

variable (R L) in
/-- The negative right-adjoint derivation map `ofTensor (y₁ ⊗ₜ y₂) ↦ -rightAdDeriv R L y₁ y₂`,
bundled as a homomorphism of right Leibniz `R`-algebras from `TensorSquare R L` into the Lie
(hence right Leibniz) algebra `RightThreeLeibnizDerivation R L`. -/
def negRightAdHom :
    RightLeibnizHom R (TensorSquare R L) (RightThreeLeibnizDerivation R L) where
  toLinearMap := (TensorProduct.lift (negRightAdBil R L)).comp (linearEquiv R L).symm.toLinearMap
  map_lie' := by
    rintro ⟨u⟩ ⟨v⟩
    change (TensorProduct.lift (negRightAdBil R L)) (tensorBracketBil R L u v) =
      ⁅TensorProduct.lift (negRightAdBil R L) u, TensorProduct.lift (negRightAdBil R L) v⁆
    induction u using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      induction v using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        ext x
        simp only [tensorBracketBil_tmul, map_add, TensorProduct.lift.tmul, negRightAdBil,
          LinearMap.coe_mk, AddHom.coe_mk, RightThreeLeibnizDerivation.add_apply,
          RightThreeLeibnizDerivation.neg_apply, rightAdDeriv_apply,
          RightThreeLeibnizDerivation.lie_apply, neg_bracket₃]
        rw [bracket₃_right_leibniz x b₁ b₂ c₁ c₂]
        abel
      | add v₁ v₂ hv₁ hv₂ =>
        rw [map_add, map_add, map_add, RightLeibnizRing.lie_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, RightLeibnizRing.add_lie, hu₁, hu₂]

@[simp] theorem negRightAdHom_ofTensor_tmul (y₁ y₂ : L) :
    negRightAdHom R L (ofTensor (y₁ ⊗ₜ[R] y₂)) = -rightAdDeriv R L y₁ y₂ := by rfl

/-- Functoriality of `TensorSquare` on `RightThreeLeibnizHom`. -/
def mapHom {L₂ : Type w} [RightThreeLeibnizRing L₂] [RightThreeLeibnizAlgebra R L₂]
    (f : RightThreeLeibnizHom R L L₂) :
    RightLeibnizHom R (TensorSquare R L) (TensorSquare R L₂) where
  toLinearMap :=
    (linearEquiv R L₂).toLinearMap.comp
      ((TensorProduct.map f.toLinearMap f.toLinearMap).comp
        (linearEquiv R L).symm.toLinearMap)
  map_lie' := by
    rintro ⟨u⟩ ⟨v⟩
    apply TensorSquare.ext
    change TensorProduct.map f.toLinearMap f.toLinearMap (tensorBracketBil R L u v) =
      tensorBracketBil R L₂ (TensorProduct.map f.toLinearMap f.toLinearMap u)
        (TensorProduct.map f.toLinearMap f.toLinearMap v)
    induction u using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction v using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]

@[simp] theorem mapHom_ofTensor_tmul {L₂ : Type w} [RightThreeLeibnizRing L₂]
    [RightThreeLeibnizAlgebra R L₂] (f : RightThreeLeibnizHom R L L₂) (a₁ a₂ : L) :
    mapHom f (ofTensor (a₁ ⊗ₜ[R] a₂)) = ofTensor (f a₁ ⊗ₜ[R] f a₂) := by rfl

/-- Functoriality of `TensorSquare` on `RightThreeLeibnizEquiv`. -/
def mapEquiv {L₂ : Type w} [RightThreeLeibnizRing L₂] [RightThreeLeibnizAlgebra R L₂]
    (e : RightThreeLeibnizEquiv R L L₂) :
    RightLeibnizEquiv R (TensorSquare R L) (TensorSquare R L₂) where
  toLinearEquiv :=
    (linearEquiv R L).symm.trans
      ((TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).trans (linearEquiv R L₂))
  map_lie' u v := (mapHom e.toRightThreeLeibnizHom).map_lie' u v

@[simp] theorem mapEquiv_ofTensor_tmul {L₂ : Type w} [RightThreeLeibnizRing L₂]
    [RightThreeLeibnizAlgebra R L₂] (e : RightThreeLeibnizEquiv R L L₂) (a₁ a₂ : L) :
    mapEquiv e (ofTensor (a₁ ⊗ₜ[R] a₂)) = ofTensor (e a₁ ⊗ₜ[R] e a₂) := by rfl

@[simp] theorem mapEquiv_symm_ofTensor_tmul {L₂ : Type w} [RightThreeLeibnizRing L₂]
    [RightThreeLeibnizAlgebra R L₂] (e : RightThreeLeibnizEquiv R L L₂) (b₁ b₂ : L₂) :
    (mapEquiv e).symm (ofTensor (b₁ ⊗ₜ[R] b₂)) = ofTensor (e.symm b₁ ⊗ₜ[R] e.symm b₂) := by rfl

end LeibnizStructure

end TensorSquare

private def ofRightLeibnizBracketBil (R : Type u) (E : Type v) [CommRing R] [RightLeibnizRing E]
    [RightLeibnizAlgebra R E] : OfRightLeibniz E →ₗ[R] OfRightLeibniz E →ₗ[R] E where
  toFun a :=
    { toFun := fun b ↦ ⁅a.val, b.val⁆
      map_add' := fun b₁ b₂ ↦ RightLeibnizRing.lie_add a.val b₁.val b₂.val
      map_smul' := fun _ _ ↦ by simp }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ RightLeibnizRing.add_lie a₁.val a₂.val b.val
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Casas–Loday–Pirashvili counit homomorphism `TensorSquare R (OfRightLeibniz E) → E` sending
`ofTensor (ofVal a ⊗ₜ[R] ofVal b)` to `⁅a, b⁆`. -/
def OfRightLeibniz.bracketHom (R : Type u) (E : Type v) [CommRing R] [RightLeibnizRing E]
    [RightLeibnizAlgebra R E] :
    RightLeibnizHom R (TensorSquare R (OfRightLeibniz E)) E where
  toLinearMap :=
    (TensorProduct.lift (ofRightLeibnizBracketBil R E)).comp
      (TensorSquare.linearEquiv R (OfRightLeibniz E)).symm.toLinearMap
  map_lie' := by
    rintro ⟨u⟩ ⟨v⟩
    change TensorProduct.lift (ofRightLeibnizBracketBil R E)
        (TensorSquare.tensorBracketBil R (OfRightLeibniz E) u v) =
      ⁅TensorProduct.lift (ofRightLeibnizBracketBil R E) u,
        TensorProduct.lift (ofRightLeibnizBracketBil R E) v⁆
    induction u using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction v using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        simp only [TensorSquare.tensorBracketBil_tmul, map_add, TensorProduct.lift.tmul,
          ofRightLeibnizBracketBil, LinearMap.coe_mk, AddHom.coe_mk, OfRightLeibniz.val_bracket₃]
        exact (RightLeibnizRing.lie_right_leibniz a₁.val a₂.val ⁅b₁.val, b₂.val⁆).symm
      | add v₁ v₂ hv₁ hv₂ =>
        rw [map_add, map_add, map_add, RightLeibnizRing.lie_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, RightLeibnizRing.add_lie, hu₁, hu₂]

@[simp] theorem OfRightLeibniz.bracketHom_ofTensor_tmul {R : Type u} {E : Type v} [CommRing R]
    [RightLeibnizRing E] [RightLeibnizAlgebra R E] (a b : E) :
    OfRightLeibniz.bracketHom R E
      (TensorSquare.ofTensor (OfRightLeibniz.ofVal a ⊗ₜ[R] OfRightLeibniz.ofVal b)) = ⁅a, b⁆ := by
  rfl

/-! ### Rank-`2` non-Filippov cyclic right `3`-Leibniz algebra over a commutative ring -/

/-- The `2`-dimensional cyclic (null-filiform) right `3`-Leibniz `R`-algebra on `R × R` with
ternary bracket `bracket₃ x y z = (0, x.fst * y.fst * z.fst)`. Over any nontrivial commutative
ring `R`, this free rank-`2` module is non-abelian, non-Filippov (`bracket₃ e₁ e₁ e₁ = e₂ ≠ 0`),
has nontrivial center spanned by `e₂ = (0, 1)`, and induces a non-Lie fundamental object
`TensorSquare R (CyclicPlane R)`. -/
@[ext]
structure CyclicPlane (R : Type u) where
  /-- First coordinate (generator coordinate). -/
  fst : R
  /-- Second coordinate (central derived coordinate). -/
  snd : R

namespace CyclicPlane

variable {R : Type u} [CommRing R]

/-- Zero element of `CyclicPlane R`. -/
instance instZero : Zero (CyclicPlane R) := ⟨⟨0, 0⟩⟩

/-- Addition on `CyclicPlane R`. -/
instance instAdd : Add (CyclicPlane R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Negation on `CyclicPlane R`. -/
instance instNeg : Neg (CyclicPlane R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Subtraction on `CyclicPlane R`. -/
instance instSub : Sub (CyclicPlane R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- `R`-scalar multiplication on `CyclicPlane R`. -/
instance instSMul : SMul R (CyclicPlane R) := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩

/-- `Inhabited` instance on `CyclicPlane R`. -/
instance instInhabited : Inhabited (CyclicPlane R) := ⟨0⟩

@[simp] theorem zero_fst : (0 : CyclicPlane R).fst = 0 := rfl

@[simp] theorem zero_snd : (0 : CyclicPlane R).snd = 0 := rfl

@[simp] theorem add_fst (x y : CyclicPlane R) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem add_snd (x y : CyclicPlane R) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem neg_fst (x : CyclicPlane R) : (-x).fst = -x.fst := rfl

@[simp] theorem neg_snd (x : CyclicPlane R) : (-x).snd = -x.snd := rfl

@[simp] theorem sub_fst (x y : CyclicPlane R) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem sub_snd (x y : CyclicPlane R) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem smul_fst (r : R) (x : CyclicPlane R) : (r • x).fst = r * x.fst := rfl

@[simp] theorem smul_snd (r : R) (x : CyclicPlane R) : (r • x).snd = r * x.snd := rfl

/-- `AddCommGroup` structure on `CyclicPlane R`. -/
instance instAddCommGroup : AddCommGroup (CyclicPlane R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `RightThreeLeibnizRing` structure on `CyclicPlane R` with
`bracket₃ x y z = ⟨0, x.fst * y.fst * z.fst⟩`. -/
instance instRightThreeLeibnizRing : RightThreeLeibnizRing (CyclicPlane R) where
  bracket₃ x y z := ⟨0, x.fst * y.fst * z.fst⟩
  add_bracket₃ _ _ _ _ := by ext <;> simp [add_mul]
  bracket₃_add_mid _ _ _ _ := by ext <;> simp [mul_add, add_mul]
  bracket₃_add_right _ _ _ _ := by ext <;> simp [mul_add]
  bracket₃_right_leibniz _ _ _ _ _ := by
    ext
    · simp
    · change (0 : R) * _ * _ = 0 * _ * _ + _ * 0 * _ + _ * _ * 0
      simp

@[simp] theorem bracket₃_fst (x y z : CyclicPlane R) : (bracket₃ x y z).fst = 0 := rfl

@[simp] theorem bracket₃_snd (x y z : CyclicPlane R) :
    (bracket₃ x y z).snd = x.fst * y.fst * z.fst := rfl

/-- `RightThreeLeibnizAlgebra R` structure on `CyclicPlane R`. -/
instance instRightThreeLeibnizAlgebra : RightThreeLeibnizAlgebra R (CyclicPlane R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_bracket₃ _ _ _ _ := by ext <;> simp [mul_assoc]
  bracket₃_smul_mid _ _ _ _ := by
    ext
    · simp
    · simp only [bracket₃_snd, smul_fst, smul_snd]; ring
  bracket₃_smul_right _ _ _ _ := by
    ext
    · simp
    · simp only [bracket₃_snd, smul_fst, smul_snd]; ring

/-- First standard basis vector `e₁ = (1, 0)` of `CyclicPlane R`. -/
def e₁ : CyclicPlane R := ⟨1, 0⟩

/-- Second standard basis vector `e₂ = (0, 1)` of `CyclicPlane R`. -/
def e₂ : CyclicPlane R := ⟨0, 1⟩

@[simp] theorem e₁_fst : (e₁ : CyclicPlane R).fst = 1 := by rfl

@[simp] theorem e₁_snd : (e₁ : CyclicPlane R).snd = 0 := by rfl

@[simp] theorem e₂_fst : (e₂ : CyclicPlane R).fst = 0 := by rfl

@[simp] theorem e₂_snd : (e₂ : CyclicPlane R).snd = 1 := by rfl

@[simp] theorem bracket₃_e₁_self : bracket₃ (e₁ : CyclicPlane R) e₁ e₁ = e₂ := by ext <;> simp

variable (R) in
/-- Explicit `R`-linear equivalence `CyclicPlane R ≃ₗ[R] (Fin 2 → R)` exhibiting `CyclicPlane R`
as a free `R`-module of rank `2`. -/
def linearEquivFinTwo : CyclicPlane R ≃ₗ[R] (Fin 2 → R) where
  toFun x i := if i = 0 then x.fst else x.snd
  map_add' x y := funext fun i ↦ by by_cases h : i = 0 <;> simp [h]
  map_smul' r x := funext fun i ↦ by by_cases h : i = 0 <;> simp [h]
  invFun f := ⟨f 0, f 1⟩
  left_inv x := by ext <;> rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl

@[simp] theorem linearEquivFinTwo_apply_zero (x : CyclicPlane R) :
    linearEquivFinTwo R x 0 = x.fst := by rfl

@[simp] theorem linearEquivFinTwo_apply_one (x : CyclicPlane R) :
    linearEquivFinTwo R x 1 = x.snd := by rfl

@[simp] theorem linearEquivFinTwo_symm_apply (f : Fin 2 → R) :
    (linearEquivFinTwo R).symm f = ⟨f 0, f 1⟩ := by rfl

/-- The basis element `e₂ = (0, 1)` is central in `CyclicPlane R` over every commutative ring. -/
theorem isCentral_e₂ : IsCentral R (CyclicPlane R) e₂ := fun _ _ ↦ by
  refine ⟨?_, ?_, ?_⟩ <;> (ext <;> simp)

/-- Over any nontrivial commutative ring `R`, `CyclicPlane R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (CyclicPlane R) :=
  ⟨⟨e₁, 0, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg fst h)⟩⟩

/-- Over any nontrivial commutative ring `R`, `e₂ = (0, 1)` is nonzero. -/
theorem e₂_ne_zero [Nontrivial R] : (e₂ : CyclicPlane R) ≠ 0 :=
  fun h ↦ one_ne_zero (α := R) (by simpa using congrArg snd h)

/-- Over any nontrivial commutative ring `R`, `CyclicPlane R` is non-abelian and non-Filippov
(`∃ x, bracket₃ x x x ≠ 0`). -/
theorem exists_bracket₃_self_ne_zero [Nontrivial R] :
    ∃ x : CyclicPlane R, bracket₃ x x x ≠ 0 :=
  ⟨e₁, by rw [bracket₃_e₁_self]; exact e₂_ne_zero⟩

/-- Over any nontrivial commutative ring `R`, `e₁ = (1, 0)` is not central in `CyclicPlane R`. -/
theorem not_isCentral_e₁ [Nontrivial R] : ¬ IsCentral R (CyclicPlane R) e₁ := fun hc ↦ by
  have h0 : bracket₃ (e₁ : CyclicPlane R) e₁ e₁ = 0 := hc.bracket₃_left e₁ e₁
  rw [bracket₃_e₁_self] at h0
  exact e₂_ne_zero h0

private def sndFstBil : CyclicPlane R →ₗ[R] CyclicPlane R →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ u.snd * v.fst
      map_add' := fun v₁ v₂ ↦ mul_add u.snd v₁.fst v₂.fst
      map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ add_mul u₁.snd u₂.snd v.fst
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_assoc]

private def sndSndBil : CyclicPlane R →ₗ[R] CyclicPlane R →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ u.snd * v.snd
      map_add' := fun v₁ v₂ ↦ mul_add u.snd v₁.snd v₂.snd
      map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ add_mul u₁.snd u₂.snd v.snd
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_assoc]

/-- Over any nontrivial commutative ring `R`, the fundamental-object right Leibniz algebra
`TensorSquare R (CyclicPlane R)` is non-Lie (hence non-abelian), witnessed by
`u = ofTensor (e₁ ⊗ₜ[R] e₁)` having `⁅u, u⁆ ≠ 0`. -/
theorem exists_tensorSquare_lie_self_ne_zero [Nontrivial R] :
    ∃ u : TensorSquare R (CyclicPlane R), ⁅u, u⁆ ≠ 0 := by
  refine ⟨TensorSquare.ofTensor (e₁ ⊗ₜ[R] e₁), fun h ↦ ?_⟩
  have hval : (e₂ ⊗ₜ[R] e₁ + e₁ ⊗ₜ[R] e₂ : CyclicPlane R ⊗[R] CyclicPlane R) = 0 := by
    simpa [TensorSquare.ofTensor_bracket_ofTensor] using congrArg TensorSquare.val h
  have h1 : TensorProduct.lift (sndFstBil (R := R)) (e₂ ⊗ₜ[R] e₁ + e₁ ⊗ₜ[R] e₂) = 0 := by
    rw [hval, map_zero]
  simp only [map_add, TensorProduct.lift.tmul, sndFstBil, LinearMap.coe_mk, AddHom.coe_mk,
    e₂_snd, e₁_fst, mul_one, e₁_snd, e₂_fst, mul_zero, add_zero] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, the central pure tensor
`ofTensor (e₂ ⊗ₜ[R] e₂) ∈ RightLeibnizAlgebra.center R (TensorSquare R (CyclicPlane R))` is
nonzero. -/
theorem ofTensor_e₂_tmul_e₂_ne_zero [Nontrivial R] :
    (TensorSquare.ofTensor (e₂ ⊗ₜ[R] e₂) : TensorSquare R (CyclicPlane R)) ≠ 0 ∧
      TensorSquare.ofTensor (e₂ ⊗ₜ[R] e₂) ∈
        RightLeibnizAlgebra.center R (TensorSquare R (CyclicPlane R)) := by
  refine ⟨fun h ↦ ?_, TensorSquare.isCentral_ofTensor_tmul_of_isCentral isCentral_e₂⟩
  have hval : (e₂ ⊗ₜ[R] e₂ : CyclicPlane R ⊗[R] CyclicPlane R) = 0 :=
    congrArg TensorSquare.val h
  have h1 : TensorProduct.lift (sndSndBil (R := R)) (e₂ ⊗ₜ[R] e₂) = 0 := by
    rw [hval, map_zero]
  simp only [TensorProduct.lift.tmul, sndSndBil, LinearMap.coe_mk, AddHom.coe_mk,
    e₂_snd, mul_one] at h1
  exact one_ne_zero h1

end CyclicPlane

end RightThreeLeibnizAlgebra
