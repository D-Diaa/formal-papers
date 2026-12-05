module

public import PaperLib.RingTheory.NoncommutativeGeometry.RelativeOneForms
public import PaperLib.RingTheory.NoncommutativeGeometry.RepresentationFunctor

import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Double Derivations and Induced Vector Fields on Representation Schemes

For an associative unital `R`-algebra `A`, the module of `A`-valued derivations `Der_R(A, A)`
carries only a `Z(A)`-module structure and collapses free noncommutative directions. Following
Crawley-Boevey–Etingof–Ginzburg and Van den Bergh, replacing the coefficient bimodule `A` by the
free rank-one bimodule `A ⊗[R] A` yields the `R`-central `A`-bimodule of double derivations
`DoubleDerivation R A`, which represents the enveloping-algebra dual of `RelativeOneForms R A` and
induces algebraic vector fields uniformly on the representation coordinate algebras
`Algebra.RepCoordRing R n A` for every finite matrix index type `n`.

## Main declarations

* `TauCeti.outerLeftMul`, `TauCeti.outerRightMul`, `TauCeti.innerLeftMul`, and
  `TauCeti.innerRightMul`: the four commuting outer and inner `R`-linear `A`-actions on `A ⊗[R] A`.
* `TauCeti.DoubleDerivation`: double derivations `A → A ⊗[R] A` satisfying `Θ 1 = 0` and the outer
  Leibniz rule `Θ (a * b) = outerLeftMul R A a (Θ b) + outerRightMul R A b (Θ a)`, equipped with
  their inner `R`-central `A`-bimodule structure (`DoubleDerivation.instModuleLeft`,
  `DoubleDerivation.instModuleRight`).
* `TauCeti.DoubleDerivation.equivBimoduleDerivationEnveloping` and
  `TauCeti.DoubleDerivation.equivRelativeOneFormsDual`: `R`-linear identifications of
  `DoubleDerivation R A` with `BimoduleDerivation R A (EnvelopingBimodule R A (A ⊗[R] Aᵐᵒᵖ))` and
  `RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ)`.
* `TauCeti.DoubleDerivation.canonical` and `TauCeti.DoubleDerivation.inner`: the canonical double
  derivation `a ↦ 1 ⊗ₜ a - a ⊗ₜ 1` and inner double derivations `z ↦ (a ↦ a •_out z - z •_out a)`.
* `TauCeti.DoubleDerivation.freeAlgebraEquiv` and `TauCeti.DoubleDerivation.partialDeriv`: generator
  evaluation on `FreeAlgebra R X` and the partial double derivations (free difference quotients).
* `TauCeti.DoubleDerivation.repMatrixMul` and `TauCeti.DoubleDerivation.toRepDerivation`: the
  `R`-linear tangent map sending double derivations to vector fields on
  `Algebra.RepCoordRing R n A`.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

universe u v

/-! ### Outer and inner bimodule actions on `A ⊗[R] A` -/

section TensorActions
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Outer left `A`-multiplication `x ⊗ₜ y ↦ (a * x) ⊗ₜ y` on `A ⊗[R] A`. -/
def outerLeftMul (a : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) := (LinearMap.mulLeft R a).rTensor A

/-- Outer right `A`-multiplication `x ⊗ₜ y ↦ x ⊗ₜ (y * b)` on `A ⊗[R] A`. -/
def outerRightMul (b : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) := (LinearMap.mulRight R b).lTensor A

/-- Inner left `A`-multiplication `x ⊗ₜ y ↦ x ⊗ₜ (c * y)` on `A ⊗[R] A`. -/
def innerLeftMul (c : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) := (LinearMap.mulLeft R c).lTensor A

/-- Inner right `A`-multiplication `x ⊗ₜ y ↦ (x * d) ⊗ₜ y` on `A ⊗[R] A`. -/
def innerRightMul (d : A) : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) := (LinearMap.mulRight R d).rTensor A

/-- Explicit `rTensor` formula for `TauCeti.outerLeftMul`. -/
theorem outerLeftMul_def (a : A) : outerLeftMul R A a = (LinearMap.mulLeft R a).rTensor A := (rfl)

/-- Explicit `lTensor` formula for `TauCeti.outerRightMul`. -/
theorem outerRightMul_def (b : A) :
    outerRightMul R A b = (LinearMap.mulRight R b).lTensor A := (rfl)

/-- Explicit `lTensor` formula for `TauCeti.innerLeftMul`. -/
theorem innerLeftMul_def (c : A) : innerLeftMul R A c = (LinearMap.mulLeft R c).lTensor A := (rfl)

/-- Explicit `rTensor` formula for `TauCeti.innerRightMul`. -/
theorem innerRightMul_def (d : A) :
    innerRightMul R A d = (LinearMap.mulRight R d).rTensor A := (rfl)

/-- Action of `outerLeftMul R A a` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem outerLeftMul_tmul (a x y : A) :
    outerLeftMul R A a (x ⊗ₜ[R] y) = (a * x) ⊗ₜ[R] y := (rfl)

/-- Action of `outerRightMul R A b` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem outerRightMul_tmul (b x y : A) :
    outerRightMul R A b (x ⊗ₜ[R] y) = x ⊗ₜ[R] (y * b) := (rfl)

/-- Action of `innerLeftMul R A c` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem innerLeftMul_tmul (c x y : A) :
    innerLeftMul R A c (x ⊗ₜ[R] y) = x ⊗ₜ[R] (c * y) := (rfl)

/-- Action of `innerRightMul R A d` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem innerRightMul_tmul (d x y : A) :
    innerRightMul R A d (x ⊗ₜ[R] y) = (x * d) ⊗ₜ[R] y := (rfl)

/-- Outer left multiplication by `0` vanishes on `A ⊗[R] A`. -/
@[simp, grind =] theorem outerLeftMul_zero (z : A ⊗[R] A) : outerLeftMul R A 0 z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Outer right multiplication by `0` vanishes on `A ⊗[R] A`. -/
@[simp, grind =] theorem outerRightMul_zero (z : A ⊗[R] A) : outerRightMul R A 0 z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Inner left multiplication by `0` vanishes on `A ⊗[R] A`. -/
@[simp, grind =] theorem innerLeftMul_zero (z : A ⊗[R] A) : innerLeftMul R A 0 z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Inner right multiplication by `0` vanishes on `A ⊗[R] A`. -/
@[simp, grind =] theorem innerRightMul_zero (z : A ⊗[R] A) : innerRightMul R A 0 z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Outer left multiplication by `1` acts as the identity on `A ⊗[R] A`. -/
@[simp, grind =] theorem outerLeftMul_one (z : A ⊗[R] A) : outerLeftMul R A 1 z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Outer right multiplication by `1` acts as the identity on `A ⊗[R] A`. -/
@[simp, grind =] theorem outerRightMul_one (z : A ⊗[R] A) : outerRightMul R A 1 z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Inner left multiplication by `1` acts as the identity on `A ⊗[R] A`. -/
@[simp, grind =] theorem innerLeftMul_one (z : A ⊗[R] A) : innerLeftMul R A 1 z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Inner right multiplication by `1` acts as the identity on `A ⊗[R] A`. -/
@[simp, grind =] theorem innerRightMul_one (z : A ⊗[R] A) : innerRightMul R A 1 z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v hu hv => simp [hu, hv]

/-- Additivity of `outerLeftMul R A` in its multiplier argument. -/
theorem outerLeftMul_add (a₁ a₂ : A) (z : A ⊗[R] A) :
    outerLeftMul R A (a₁ + a₂) z = outerLeftMul R A a₁ z + outerLeftMul R A a₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [add_mul, TensorProduct.add_tmul]
  | add u v hu hv => simp [hu, hv, add_add_add_comm]

/-- Additivity of `outerRightMul R A` in its multiplier argument. -/
theorem outerRightMul_add (b₁ b₂ : A) (z : A ⊗[R] A) :
    outerRightMul R A (b₁ + b₂) z = outerRightMul R A b₁ z + outerRightMul R A b₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_add, TensorProduct.tmul_add]
  | add u v hu hv => simp [hu, hv, add_add_add_comm]

/-- Additivity of `innerLeftMul R A` in its multiplier argument. -/
theorem innerLeftMul_add (c₁ c₂ : A) (z : A ⊗[R] A) :
    innerLeftMul R A (c₁ + c₂) z = innerLeftMul R A c₁ z + innerLeftMul R A c₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [add_mul, TensorProduct.tmul_add]
  | add u v hu hv => simp [hu, hv, add_add_add_comm]

/-- Additivity of `innerRightMul R A` in its multiplier argument. -/
theorem innerRightMul_add (d₁ d₂ : A) (z : A ⊗[R] A) :
    innerRightMul R A (d₁ + d₂) z = innerRightMul R A d₁ z + innerRightMul R A d₂ z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_add, TensorProduct.add_tmul]
  | add u v hu hv => simp [hu, hv, add_add_add_comm]

/-- Scalar linearity of `outerLeftMul R A` in its multiplier argument over `R`. -/
theorem outerLeftMul_smul (r : R) (a : A) (z : A ⊗[R] A) :
    outerLeftMul R A (r • a) z = r • outerLeftMul R A a z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.smul_tmul']
  | add u v hu hv => simp [hu, hv]

/-- Scalar linearity of `outerRightMul R A` in its multiplier argument over `R`. -/
theorem outerRightMul_smul (r : R) (b : A) (z : A ⊗[R] A) :
    outerRightMul R A (r • b) z = r • outerRightMul R A b z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.tmul_smul]
  | add u v hu hv => simp [hu, hv]

/-- Scalar linearity of `innerLeftMul R A` in its multiplier argument over `R`. -/
theorem innerLeftMul_smul (r : R) (c : A) (z : A ⊗[R] A) :
    innerLeftMul R A (r • c) z = r • innerLeftMul R A c z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.tmul_smul]
  | add u v hu hv => simp [hu, hv]

/-- Scalar linearity of `innerRightMul R A` in its multiplier argument over `R`. -/
theorem innerRightMul_smul (r : R) (d : A) (z : A ⊗[R] A) :
    innerRightMul R A (r • d) z = r • innerRightMul R A d z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.smul_tmul']
  | add u v hu hv => simp [hu, hv]

/-- Left-action multiplicativity of `outerLeftMul R A` in its multiplier argument. -/
theorem outerLeftMul_mul (a₁ a₂ : A) (z : A ⊗[R] A) :
    outerLeftMul R A (a₁ * a₂) z = outerLeftMul R A a₁ (outerLeftMul R A a₂ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add u v hu hv => simp [hu, hv]

/-- Right-action anti-multiplicativity of `outerRightMul R A` in its multiplier argument. -/
theorem outerRightMul_mul (b₁ b₂ : A) (z : A ⊗[R] A) :
    outerRightMul R A (b₁ * b₂) z = outerRightMul R A b₂ (outerRightMul R A b₁ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add u v hu hv => simp [hu, hv]

/-- Left-action multiplicativity of `innerLeftMul R A` in its multiplier argument. -/
theorem innerLeftMul_mul (c₁ c₂ : A) (z : A ⊗[R] A) :
    innerLeftMul R A (c₁ * c₂) z = innerLeftMul R A c₁ (innerLeftMul R A c₂ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add u v hu hv => simp [hu, hv]

/-- Right-action anti-multiplicativity of `innerRightMul R A` in its multiplier argument. -/
theorem innerRightMul_mul (d₁ d₂ : A) (z : A ⊗[R] A) :
    innerRightMul R A (d₁ * d₂) z = innerRightMul R A d₂ (innerRightMul R A d₁ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add u v hu hv => simp [hu, hv]

/-- Outer left multiplication commutes with outer right multiplication on `A ⊗[R] A`. -/
theorem outerLeftMul_outerRightMul (a b : A) (z : A ⊗[R] A) :
    outerLeftMul R A a (outerRightMul R A b z) = outerRightMul R A b (outerLeftMul R A a z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [hu, hv]

/-- Inner left multiplication commutes with inner right multiplication on `A ⊗[R] A`. -/
theorem innerLeftMul_innerRightMul (c d : A) (z : A ⊗[R] A) :
    innerLeftMul R A c (innerRightMul R A d z) = innerRightMul R A d (innerLeftMul R A c z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [hu, hv]

/-- Inner left multiplication commutes with outer left multiplication on `A ⊗[R] A`. -/
theorem innerLeftMul_outerLeftMul (c a : A) (z : A ⊗[R] A) :
    innerLeftMul R A c (outerLeftMul R A a z) = outerLeftMul R A a (innerLeftMul R A c z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [hu, hv]

/-- Inner left multiplication commutes with outer right multiplication on `A ⊗[R] A`. -/
theorem innerLeftMul_outerRightMul (c b : A) (z : A ⊗[R] A) :
    innerLeftMul R A c (outerRightMul R A b z) = outerRightMul R A b (innerLeftMul R A c z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add u v hu hv => simp [hu, hv]

/-- Inner right multiplication commutes with outer left multiplication on `A ⊗[R] A`. -/
theorem innerRightMul_outerLeftMul (d a : A) (z : A ⊗[R] A) :
    innerRightMul R A d (outerLeftMul R A a z) = outerLeftMul R A a (innerRightMul R A d z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add u v hu hv => simp [hu, hv]

/-- Inner right multiplication commutes with outer right multiplication on `A ⊗[R] A`. -/
theorem innerRightMul_outerRightMul (d b : A) (z : A ⊗[R] A) :
    innerRightMul R A d (outerRightMul R A b z) = outerRightMul R A b (innerRightMul R A d z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [hu, hv]

/-- `tensorEquivEnveloping R A` intertwines `outerLeftMul R A a` with left multiplication by
`a ⊗ₜ 1` in `A ⊗[R] Aᵐᵒᵖ`. -/
theorem tensorEquivEnveloping_outerLeftMul (a : A) (z : A ⊗[R] A) :
    tensorEquivEnveloping R A (outerLeftMul R A a z) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * tensorEquivEnveloping R A z :=
  tensorEquivEnveloping_rTensor_mulLeft R A a z

/-- `tensorEquivEnveloping R A` intertwines `outerRightMul R A b` with left multiplication by
`1 ⊗ₜ op b` in `A ⊗[R] Aᵐᵒᵖ`. -/
theorem tensorEquivEnveloping_outerRightMul (b : A) (z : A ⊗[R] A) :
    tensorEquivEnveloping R A (outerRightMul R A b z) =
      ((1 : A) ⊗ₜ[R] op b) * tensorEquivEnveloping R A z :=
  tensorEquivEnveloping_lTensor_mulRight R A b z

end TensorActions

/-! ### Double derivations and inner `R`-central `A`-bimodule structure -/

/-- A double derivation of an associative unital `R`-algebra `A` is an `R`-linear map
`Θ : A →ₗ[R] A ⊗[R] A` satisfying `Θ 1 = 0` and the outer Leibniz rule
`Θ (a * b) = outerLeftMul R A a (Θ b) + outerRightMul R A b (Θ a)`. -/
structure DoubleDerivation (R : Type u) (A : Type v)
    [CommSemiring R] [Semiring A] [Algebra R A] extends A →ₗ[R] (A ⊗[R] A) where
  /-- A double derivation vanishes on the multiplicative identity `1 : A`. -/
  protected map_one_eq_zero' : toLinearMap 1 = 0
  /-- The outer `A`-bimodule Leibniz rule for `toLinearMap` on products `a * b`. -/
  protected leibniz' (a b : A) :
    toLinearMap (a * b) = outerLeftMul R A a (toLinearMap b) + outerRightMul R A b (toLinearMap a)

namespace DoubleDerivation

section Semiring
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Function-like coercion on `DoubleDerivation R A`. -/
instance instFunLike : FunLike (DoubleDerivation R A) A (A ⊗[R] A) where
  coe Θ := Θ.toLinearMap
  coe_injective Θ₁ Θ₂ h := by
    cases Θ₁; cases Θ₂; congr; exact LinearMap.ext (congrFun h)

/-- Additive monoid homomorphism class on `DoubleDerivation R A`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (DoubleDerivation R A) A (A ⊗[R] A) where
  map_add Θ := Θ.toLinearMap.map_add
  map_zero Θ := Θ.toLinearMap.map_zero

/-- Coercion from `DoubleDerivation R A` to `A →ₗ[R] A ⊗[R] A`. -/
instance instCoeLinearMap : Coe (DoubleDerivation R A) (A →ₗ[R] A ⊗[R] A) :=
  ⟨DoubleDerivation.toLinearMap⟩

/-- Function coercion of `(Θ : A →ₗ[R] A ⊗[R] A)` agrees with `⇑Θ`. -/
@[simp, grind =] theorem coe_toLinearMap (Θ : DoubleDerivation R A) :
    ⇑(Θ : A →ₗ[R] A ⊗[R] A) = Θ := (rfl)

/-- Evaluating `Θ.toLinearMap` at `a` equals `Θ a`. -/
@[simp, grind =] theorem toLinearMap_apply (Θ : DoubleDerivation R A) (a : A) :
    Θ.toLinearMap a = Θ a := (rfl)

/-- Evaluating a `DoubleDerivation` constructed from a linear map `f` yields `f a`. -/
@[simp, grind =] theorem mk_apply (f : A →ₗ[R] A ⊗[R] A) (h1 h2) (a : A) :
    ({ toLinearMap := f, map_one_eq_zero' := h1, leibniz' := h2 } : DoubleDerivation R A) a =
      f a := (rfl)

/-- Two double derivations are equal when they agree on every element of `A`. -/
@[ext] theorem ext {Θ₁ Θ₂ : DoubleDerivation R A} (h : ∀ a : A, Θ₁ a = Θ₂ a) : Θ₁ = Θ₂ :=
  DFunLike.ext Θ₁ Θ₂ h

/-- Every double derivation vanishes on `1 : A`. -/
@[simp, grind =] theorem map_one_eq_zero (Θ : DoubleDerivation R A) : Θ 1 = 0 :=
  Θ.map_one_eq_zero'

/-- Outer `A`-bimodule Leibniz rule for a double derivation `Θ` on a product `a * b`. -/
@[simp, grind =] theorem leibniz (Θ : DoubleDerivation R A) (a b : A) :
    Θ (a * b) = outerLeftMul R A a (Θ b) + outerRightMul R A b (Θ a) :=
  Θ.leibniz' a b

/-- `R`-linearity of a double derivation `Θ` with respect to scalar multiplication. -/
@[simp, grind =] theorem map_smul (Θ : DoubleDerivation R A) (r : R) (a : A) :
    Θ (r • a) = r • Θ a :=
  Θ.toLinearMap.map_smul r a

/-- Every double derivation vanishes on scalars `algebraMap R A r`. -/
@[simp, grind =] theorem map_algebraMap (Θ : DoubleDerivation R A) (r : R) :
    Θ (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_eq_zero, smul_zero]

/-- The zero double derivation sending every algebra element to `0`. -/
instance instZero : Zero (DoubleDerivation R A) :=
  ⟨{ toLinearMap := 0, map_one_eq_zero' := rfl, leibniz' := fun _ _ ↦ by simp }⟩

/-- Evaluating the zero double derivation yields `0`. -/
instance instIsZeroApply : IsZeroApply (DoubleDerivation R A) where

/-- Coercing the zero double derivation to an `R`-linear map yields `0`. -/
@[simp, grind =] theorem coe_zero_linearMap :
    ((0 : DoubleDerivation R A) : A →ₗ[R] A ⊗[R] A) = 0 := (rfl)

/-- Pointwise addition of double derivations. -/
instance instAdd : Add (DoubleDerivation R A) :=
  ⟨fun Θ₁ Θ₂ ↦
    { toLinearMap := Θ₁.toLinearMap + Θ₂.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.add_apply, toLinearMap_apply, leibniz, map_add, add_add_add_comm] }⟩

/-- Pointwise evaluation of a sum of double derivations. -/
instance instIsAddApply : IsAddApply (DoubleDerivation R A) where

/-- Coercing a sum of double derivations to `A →ₗ[R] A ⊗[R] A` preserves addition. -/
@[simp, grind =] theorem coe_add_linearMap (Θ₁ Θ₂ : DoubleDerivation R A) :
    ((Θ₁ + Θ₂ : DoubleDerivation R A) : A →ₗ[R] A ⊗[R] A) =
      (Θ₁ : A →ₗ[R] A ⊗[R] A) + (Θ₂ : A →ₗ[R] A ⊗[R] A) := (rfl)

/-- Pointwise `R`-scalar multiplication on `DoubleDerivation R A`. -/
instance instSMulGround : SMul R (DoubleDerivation R A) :=
  ⟨fun r Θ ↦
    { toLinearMap := r • Θ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, leibniz, LinearMap.map_smul,
          smul_add] }⟩

/-- Pointwise evaluation of `R`-scalar multiples of double derivations. -/
instance instIsSMulApplyGround : IsSMulApply R (DoubleDerivation R A) where

/-- Pointwise `ℕ`-scalar multiplication on `DoubleDerivation R A`. -/
instance instSMulNat : SMul ℕ (DoubleDerivation R A) :=
  ⟨fun n Θ ↦
    { toLinearMap := n • Θ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, leibniz, map_nsmul, smul_add] }⟩

/-- Pointwise evaluation of `ℕ`-scalar multiples of double derivations. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (DoubleDerivation R A) where

/-- Double derivations form an additive commutative monoid under pointwise addition. -/
instance instAddCommMonoid : AddCommMonoid (DoubleDerivation R A) :=
  fast_instance% FunLike.addCommMonoid

/-- Double derivations carry `0` as default element. -/
instance instInhabited : Inhabited (DoubleDerivation R A) := ⟨0⟩

/-- Ground-semiring `R`-module structure on `DoubleDerivation R A`. -/
instance instModuleGround : Module R (DoubleDerivation R A) :=
  fast_instance% FunLike.module

/-- Inner left `A`-scalar multiplication `(c • Θ) a = innerLeftMul R A c (Θ a)` on
`DoubleDerivation R A`. -/
instance instSMulLeft : SMul A (DoubleDerivation R A) :=
  ⟨fun c Θ ↦
    { toLinearMap := (innerLeftMul R A c).comp Θ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.comp_apply, toLinearMap_apply, leibniz, map_add,
          innerLeftMul_outerLeftMul, innerLeftMul_outerRightMul] }⟩

/-- Evaluation of the inner left `A`-action `(c • Θ) a`. -/
@[simp, grind =] theorem smul_left_apply (c : A) (Θ : DoubleDerivation R A) (a : A) :
    (c • Θ) a = innerLeftMul R A c (Θ a) := (rfl)

/-- Inner right `A`-scalar multiplication `(op d • Θ) a = innerRightMul R A d (Θ a)` on
`DoubleDerivation R A`. -/
instance instSMulRight : SMul Aᵐᵒᵖ (DoubleDerivation R A) :=
  ⟨fun d Θ ↦
    { toLinearMap := (innerRightMul R A d.unop).comp Θ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.comp_apply, toLinearMap_apply, leibniz, map_add,
          innerRightMul_outerLeftMul, innerRightMul_outerRightMul] }⟩

/-- Evaluation of the inner right `Aᵐᵒᵖ`-action `(d • Θ) a`. -/
@[simp, grind =] theorem smul_right_apply (d : Aᵐᵒᵖ) (Θ : DoubleDerivation R A) (a : A) :
    (d • Θ) a = innerRightMul R A d.unop (Θ a) := (rfl)

/-- Inner left `A`-module structure on `DoubleDerivation R A`. -/
instance instModuleLeft : Module A (DoubleDerivation R A) where
  one_smul Θ := by ext a; simp
  mul_smul c₁ c₂ Θ := by ext a; simp [innerLeftMul_mul]
  smul_zero c := by ext a; simp
  smul_add c Θ₁ Θ₂ := by ext a; simp
  add_smul c₁ c₂ Θ := by ext a; simp [innerLeftMul_add]
  zero_smul Θ := by ext a; simp

/-- Inner right `A`-module structure (`Module Aᵐᵒᵖ`) on `DoubleDerivation R A`. -/
instance instModuleRight : Module Aᵐᵒᵖ (DoubleDerivation R A) where
  one_smul Θ := by ext a; simp
  mul_smul d₁ d₂ Θ := by ext a; simp [innerRightMul_mul]
  smul_zero d := by ext a; simp
  smul_add d Θ₁ Θ₂ := by ext a; simp
  add_smul d₁ d₂ Θ := by ext a; simp [innerRightMul_add]
  zero_smul Θ := by ext a; simp

/-- Compatibility of the inner left `A`-action on `DoubleDerivation R A` with `R`. -/
instance instIsScalarTowerLeft : IsScalarTower R A (DoubleDerivation R A) where
  smul_assoc r c Θ := by ext a; simp [innerLeftMul_smul]

/-- Compatibility of the inner right `Aᵐᵒᵖ`-action on `DoubleDerivation R A` with `R`. -/
instance instIsScalarTowerRight : IsScalarTower R Aᵐᵒᵖ (DoubleDerivation R A) where
  smul_assoc r d Θ := by ext a; simp [innerRightMul_smul]

/-- Commutativity of the inner left `A`-action and inner right `Aᵐᵒᵖ`-action on
`DoubleDerivation R A`. -/
instance instSMulCommClass : SMulCommClass A Aᵐᵒᵖ (DoubleDerivation R A) where
  smul_comm c d Θ := by ext a; simp [innerLeftMul_innerRightMul]

end Semiring

section Ring
variable {R : Type u} {A : Type v} [CommSemiring R] [Ring A] [Algebra R A]

/-- A double derivation on a ring preserves negation. -/
@[simp, grind =] theorem map_neg (Θ : DoubleDerivation R A) (a : A) : Θ (-a) = -Θ a :=
  Θ.toLinearMap.map_neg a

/-- A double derivation on a ring preserves subtraction. -/
@[simp, grind =] theorem map_sub (Θ : DoubleDerivation R A) (a b : A) : Θ (a - b) = Θ a - Θ b :=
  Θ.toLinearMap.map_sub a b

/-- Pointwise negation of double derivations when `A` is a ring. -/
instance instNeg : Neg (DoubleDerivation R A) :=
  ⟨fun Θ ↦
    { toLinearMap := -Θ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.neg_apply, toLinearMap_apply, leibniz, LinearMap.map_neg,
          neg_add_rev, add_comm] }⟩

/-- Pointwise evaluation of a negated double derivation. -/
instance instIsNegApply : IsNegApply (DoubleDerivation R A) where

/-- Pointwise subtraction of double derivations when `A` is a ring. -/
instance instSub : Sub (DoubleDerivation R A) :=
  ⟨fun Θ₁ Θ₂ ↦
    { toLinearMap := Θ₁.toLinearMap - Θ₂.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.sub_apply, toLinearMap_apply, leibniz, LinearMap.map_sub,
          add_sub_add_comm] }⟩

/-- Pointwise evaluation of a difference of double derivations. -/
instance instIsSubApply : IsSubApply (DoubleDerivation R A) where

/-- Pointwise `ℤ`-scalar multiplication on `DoubleDerivation R A` when `A` is a ring. -/
instance instSMulInt : SMul ℤ (DoubleDerivation R A) :=
  ⟨fun z Θ ↦
    { toLinearMap := z • Θ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.smul_apply, toLinearMap_apply, leibniz, map_zsmul, smul_add] }⟩

/-- Pointwise evaluation of `ℤ`-scalar multiples of double derivations. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (DoubleDerivation R A) where

/-- Double derivations of a ring form an additive commutative group. -/
instance instAddCommGroup : AddCommGroup (DoubleDerivation R A) :=
  fast_instance% FunLike.addCommGroup

end Ring

/-! ### Bimodule-dual representation via `RelativeOneForms` -/

section BimoduleDual
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- Postcomposition with `tensorEquivEnveloping R A` identifies `DoubleDerivation R A` `R`-linearly
with `BimoduleDerivation R A (EnvelopingBimodule R A (A ⊗[R] Aᵐᵒᵖ))`. -/
noncomputable def equivBimoduleDerivationEnveloping :
    DoubleDerivation R A ≃ₗ[R]
      BimoduleDerivation R A (EnvelopingBimodule R A (A ⊗[R] Aᵐᵒᵖ)) where
  toFun Θ :=
    { toLinearMap := (EnvelopingBimodule.of R A (A ⊗[R] Aᵐᵒᵖ)).toLinearMap.comp
        ((tensorEquivEnveloping R A).toLinearMap.comp Θ.toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toLinearMap_apply,
          Θ.leibniz, map_add, tensorEquivEnveloping_outerLeftMul,
          tensorEquivEnveloping_outerRightMul, EnvelopingBimodule.smul_left_of,
          EnvelopingBimodule.smul_right_of, smul_eq_mul] }
  invFun D :=
    { toLinearMap := (tensorEquivEnveloping R A).symm.toLinearMap.comp
        ((EnvelopingBimodule.of R A (A ⊗[R] Aᵐᵒᵖ)).symm.toLinearMap.comp D.toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        apply (tensorEquivEnveloping R A).injective
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          BimoduleDerivation.coe_toLinearMap, D.leibniz, map_add, LinearEquiv.apply_symm_apply,
          EnvelopingBimodule.symm_smul_left, EnvelopingBimodule.symm_smul_right,
          tensorEquivEnveloping_outerLeftMul, tensorEquivEnveloping_outerRightMul, smul_eq_mul] }
  left_inv Θ := by ext a; simp
  right_inv D := by ext a; simp
  map_add' Θ₁ Θ₂ := by ext a; simp
  map_smul' r Θ := by ext a; simp

/-- Evaluation of `equivBimoduleDerivationEnveloping R A Θ` on `a : A`. -/
@[simp, grind =] theorem equivBimoduleDerivationEnveloping_apply
    (Θ : DoubleDerivation R A) (a : A) :
    equivBimoduleDerivationEnveloping R A Θ a =
      EnvelopingBimodule.of R A (A ⊗[R] Aᵐᵒᵖ) (tensorEquivEnveloping R A (Θ a)) := (rfl)

/-- Evaluation of `(equivBimoduleDerivationEnveloping R A).symm D` on `a : A`. -/
@[simp, grind =] theorem equivBimoduleDerivationEnveloping_symm_apply
    (D : BimoduleDerivation R A (EnvelopingBimodule R A (A ⊗[R] Aᵐᵒᵖ))) (a : A) :
    (equivBimoduleDerivationEnveloping R A).symm D a =
      (tensorEquivEnveloping R A).symm ((EnvelopingBimodule.of R A (A ⊗[R] Aᵐᵒᵖ)).symm (D a)) :=
  (rfl)

/-- Canonical `R`-linear isomorphism identifying `DoubleDerivation R A` with the enveloping-algebra
dual `RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ)`. -/
noncomputable def equivRelativeOneFormsDual :
    DoubleDerivation R A ≃ₗ[R] (RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ)) :=
  (equivBimoduleDerivationEnveloping R A).trans
    (RelativeOneForms.liftEquiv R A (A ⊗[R] Aᵐᵒᵖ)).symm

/-- `equivRelativeOneFormsDual R A Θ` evaluated on `RelativeOneForms.derivation R A a`. -/
@[simp, grind =] theorem equivRelativeOneFormsDual_derivation
    (Θ : DoubleDerivation R A) (a : A) :
    equivRelativeOneFormsDual R A Θ (RelativeOneForms.derivation R A a) =
      tensorEquivEnveloping R A (Θ a) := by
  simp [equivRelativeOneFormsDual]

/-- Evaluation of `(equivRelativeOneFormsDual R A).symm f` on `a : A`. -/
@[simp, grind =] theorem equivRelativeOneFormsDual_symm_apply
    (f : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ)) (a : A) :
    (equivRelativeOneFormsDual R A).symm f a =
      (tensorEquivEnveloping R A).symm (f (RelativeOneForms.derivation R A a)) := by
  apply (tensorEquivEnveloping R A).injective
  rw [LinearEquiv.apply_symm_apply, ← equivRelativeOneFormsDual_derivation,
    LinearEquiv.apply_symm_apply]

variable {R A} in
/-- Uniqueness of the `(A ⊗[R] Aᵐᵒᵖ)`-linear map `RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ`
associated to a double derivation `Θ`. -/
theorem eq_equivRelativeOneFormsDual_iff {Θ : DoubleDerivation R A}
    {f : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] (A ⊗[R] Aᵐᵒᵖ)} :
    f = equivRelativeOneFormsDual R A Θ ↔
      ∀ a : A, f (RelativeOneForms.derivation R A a) = tensorEquivEnveloping R A (Θ a) :=
  ⟨fun h a ↦ h ▸ equivRelativeOneFormsDual_derivation R A Θ a,
    fun h ↦ RelativeOneForms.hom_ext fun a ↦
      (h a).trans (equivRelativeOneFormsDual_derivation R A Θ a).symm⟩

/-! ### Canonical and inner double derivations -/

/-- The canonical double derivation `Δ_{A/R} : A → A ⊗[R] A` sending `a` to `1 ⊗ₜ a - a ⊗ₜ 1`. -/
def canonical : DoubleDerivation R A where
  toLinearMap :=
    { toFun a := (1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A)
      map_add' a b := by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]; abel
      map_smul' r a := by
        simp only [RingHom.id_apply, smul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
  map_one_eq_zero' := sub_self _
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_sub, outerLeftMul_tmul,
      outerRightMul_tmul, mul_one, one_mul]
    abel

/-- Explicit evaluation of `canonical R A` at `a : A`. -/
@[simp, grind =] theorem canonical_apply (a : A) :
    canonical R A a = (1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A) := (rfl)

/-- Under `equivRelativeOneFormsDual R A`, `canonical R A` corresponds to the submodule inclusion
`(RelativeOneForms R A).subtype : RelativeOneForms R A →ₗ[A ⊗[R] Aᵐᵒᵖ] A ⊗[R] Aᵐᵒᵖ`. -/
@[simp, grind =] theorem equivRelativeOneFormsDual_canonical :
    equivRelativeOneFormsDual R A (canonical R A) = (RelativeOneForms R A).subtype := by
  symm; rw [eq_equivRelativeOneFormsDual_iff]; intro a; simp

/-- Inner left multiplication of `canonical R A` by `c : A` sends `a` to `1 ⊗ₜ (c * a) - a ⊗ₜ c`. -/
@[grind =] theorem smul_canonical_apply (c a : A) :
    (c • canonical R A) a = (1 : A) ⊗ₜ[R] (c * a) - a ⊗ₜ[R] c := by simp [canonical_apply]

/-- The `R`-linear inner double-derivation map `ad^dbl : (A ⊗[R] A) →ₗ[R] DoubleDerivation R A`
sending `z` to `a ↦ outerLeftMul R A a z - outerRightMul R A a z`. -/
def inner : (A ⊗[R] A) →ₗ[R] DoubleDerivation R A where
  toFun z :=
    { toLinearMap :=
        { toFun a := outerLeftMul R A a z - outerRightMul R A a z
          map_add' a b := by rw [outerLeftMul_add, outerRightMul_add]; abel
          map_smul' r a := by
            rw [RingHom.id_apply, outerLeftMul_smul, outerRightMul_smul, smul_sub] }
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_sub, outerLeftMul_mul,
          outerRightMul_mul, outerLeftMul_outerRightMul]
        abel }
  map_add' z₁ z₂ := by ext a; simp [DoubleDerivation.mk_apply, add_sub_add_comm]
  map_smul' r z := by ext a; simp [DoubleDerivation.mk_apply, smul_sub]

/-- Explicit evaluation of `inner R A z` at `a : A`. -/
@[simp, grind =] theorem inner_apply (z : A ⊗[R] A) (a : A) :
    inner R A z a = outerLeftMul R A a z - outerRightMul R A a z := (rfl)

/-- Evaluating `inner R A (1 ⊗ₜ 1)` yields `-canonical R A`. -/
@[simp, grind =] theorem inner_one_tmul_one :
    inner R A ((1 : A) ⊗ₜ[R] (1 : A)) = -canonical R A := by ext a; simp [sub_eq_add_neg, add_comm]

/-- The canonical double derivation satisfies `canonical R A = -inner R A (1 ⊗ₜ 1)`. -/
theorem canonical_eq_neg_inner_one :
    canonical R A = -inner R A ((1 : A) ⊗ₜ[R] (1 : A)) := by rw [inner_one_tmul_one, neg_neg]

end BimoduleDual

/-! ### Free associative algebras and free difference quotients -/

section FreeAlgebra
variable (R : Type u) (X : Type v) [CommRing R]

/-- Evaluation on free generators `FreeAlgebra.ι R x` defines an `R`-linear isomorphism
`DoubleDerivation R (FreeAlgebra R X) ≃ₗ[R] (X → FreeAlgebra R X ⊗[R] FreeAlgebra R X)`. -/
noncomputable def freeAlgebraEquiv :
    DoubleDerivation R (FreeAlgebra R X) ≃ₗ[R] (X → FreeAlgebra R X ⊗[R] FreeAlgebra R X) :=
  let F := FreeAlgebra R X
  ((equivBimoduleDerivationEnveloping R F).trans
    (BimoduleDerivation.freeAlgebraEquiv R X (EnvelopingBimodule R F (F ⊗[R] Fᵐᵒᵖ)))).trans
    (LinearEquiv.piCongrRight fun _ ↦
      (EnvelopingBimodule.of R F (F ⊗[R] Fᵐᵒᵖ)).symm.trans (tensorEquivEnveloping R F).symm)

/-- Evaluating `freeAlgebraEquiv R X Θ` at `x : X` returns `Θ (FreeAlgebra.ι R x)`. -/
@[simp, grind =] theorem freeAlgebraEquiv_apply
    (Θ : DoubleDerivation R (FreeAlgebra R X)) (x : X) :
    freeAlgebraEquiv R X Θ x = Θ (FreeAlgebra.ι R x) := by
  simp [freeAlgebraEquiv]

/-- `(freeAlgebraEquiv R X).symm f` evaluates to `f x` on the free generator `FreeAlgebra.ι R x`. -/
@[simp, grind =] theorem freeAlgebraEquiv_symm_ι
    (f : X → FreeAlgebra R X ⊗[R] FreeAlgebra R X) (x : X) :
    (freeAlgebraEquiv R X).symm f (FreeAlgebra.ι R x) = f x := by
  have h := congrFun ((freeAlgebraEquiv R X).apply_symm_apply f) x
  simpa only [freeAlgebraEquiv_apply] using h

/-- Two double derivations on `FreeAlgebra R X` are equal if they agree on every free generator
`FreeAlgebra.ι R x`. -/
theorem freeAlgebra_ext {Θ₁ Θ₂ : DoubleDerivation R (FreeAlgebra R X)}
    (h : ∀ x : X, Θ₁ (FreeAlgebra.ι R x) = Θ₂ (FreeAlgebra.ι R x)) : Θ₁ = Θ₂ :=
  (freeAlgebraEquiv R X).injective <| funext fun x ↦ by simp [h x]

/-- The `x`-th partial double derivation (free difference quotient) `∂_x` on `FreeAlgebra R X`,
sending `FreeAlgebra.ι R x` to `1 ⊗ₜ 1` and `FreeAlgebra.ι R y` to `0` for `y ≠ x`. -/
noncomputable def partialDeriv (x : X) : DoubleDerivation R (FreeAlgebra R X) := by
  classical
  exact (freeAlgebraEquiv R X).symm fun y ↦
    if y = x then (1 : FreeAlgebra R X) ⊗ₜ[R] (1 : FreeAlgebra R X) else 0

/-- Evaluation of `partialDeriv R X x` on a free generator `FreeAlgebra.ι R y`. -/
theorem partialDeriv_ι (x y : X) [Decidable (y = x)] :
    partialDeriv R X x (FreeAlgebra.ι R y) =
      if y = x then (1 : FreeAlgebra R X) ⊗ₜ[R] (1 : FreeAlgebra R X) else 0 := by
  classical
  change (freeAlgebraEquiv R X).symm _ (FreeAlgebra.ι R y) = _
  rw [freeAlgebraEquiv_symm_ι]
  congr

/-- `partialDeriv R X x` sends its own generator `FreeAlgebra.ι R x` to `1 ⊗ₜ 1`. -/
@[simp, grind =] theorem partialDeriv_ι_self (x : X) :
    partialDeriv R X x (FreeAlgebra.ι R x) =
      (1 : FreeAlgebra R X) ⊗ₜ[R] (1 : FreeAlgebra R X) := by
  classical
  rw [partialDeriv_ι, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- `partialDeriv R X x` vanishes on every distinct free generator `FreeAlgebra.ι R y` (`y ≠ x`). -/
theorem partialDeriv_ι_of_ne {x y : X} (hy : y ≠ x) :
    partialDeriv R X x (FreeAlgebra.ι R y) = 0 := by
  classical
  rw [partialDeriv_ι, ite_eq_right_iff.mpr fun h ↦ (hy h).elim]

variable {R X} in
/-- Uniqueness characterization of `partialDeriv R X x` by its values on free generators. -/
theorem eq_partialDeriv_iff {Θ : DoubleDerivation R (FreeAlgebra R X)} {x : X} :
    Θ = partialDeriv R X x ↔
      Θ (FreeAlgebra.ι R x) = (1 : FreeAlgebra R X) ⊗ₜ[R] (1 : FreeAlgebra R X) ∧
        ∀ y : X, y ≠ x → Θ (FreeAlgebra.ι R y) = 0 := by
  refine ⟨fun h ↦ ⟨h ▸ partialDeriv_ι_self R X x, fun y hy ↦ h ▸ partialDeriv_ι_of_ne R X hy⟩, ?_⟩
  rintro ⟨hx, hne⟩
  apply freeAlgebra_ext R X
  intro y
  by_cases hy : y = x
  · subst hy; exact hx.trans (partialDeriv_ι_self R X y).symm
  · exact (hne y hy).trans (partialDeriv_ι_of_ne R X hy).symm

end FreeAlgebra

/-! ### Tangent map to vector fields on `Algebra.RepCoordRing` -/

section RepTangent
variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n]

section GeneralAlgebra
variable (A : Type*) [Ring A] [Algebra R A]

/-- The `R`-linear matrix multiplication evaluation
`(A ⊗[R] A) →ₗ[R] Matrix n n (Algebra.RepCoordRing R n A)` sending pure tensors `u ⊗ₜ v` to
`universalRep R n A u * universalRep R n A v`. -/
noncomputable def repMatrixMul :
    (A ⊗[R] A) →ₗ[R] Matrix n n (Algebra.RepCoordRing R n A) :=
  TensorProduct.lift
    ((LinearMap.mul R (Matrix n n (Algebra.RepCoordRing R n A))).compl₁₂
      (Algebra.RepCoordRing.universalRep R n A).toLinearMap
      (Algebra.RepCoordRing.universalRep R n A).toLinearMap)

/-- Explicit `TensorProduct.lift` formula for `TauCeti.DoubleDerivation.repMatrixMul`. -/
theorem repMatrixMul_def :
    repMatrixMul R n A = TensorProduct.lift
      ((LinearMap.mul R (Matrix n n (Algebra.RepCoordRing R n A))).compl₁₂
        (Algebra.RepCoordRing.universalRep R n A).toLinearMap
        (Algebra.RepCoordRing.universalRep R n A).toLinearMap) := (rfl)

/-- Evaluation of `repMatrixMul R n A` on a pure tensor `u ⊗ₜ v`. -/
@[simp, grind =] theorem repMatrixMul_tmul (u v : A) :
    repMatrixMul R n A (u ⊗ₜ[R] v) =
      Algebra.RepCoordRing.universalRep R n A u * Algebra.RepCoordRing.universalRep R n A v :=
  (rfl)

/-- `repMatrixMul R n A` intertwines `outerLeftMul R A a` with left multiplication by
`universalRep R n A a`. -/
@[simp, grind =] theorem repMatrixMul_outerLeftMul (a : A) (z : A ⊗[R] A) :
    repMatrixMul R n A (outerLeftMul R A a z) =
      Algebra.RepCoordRing.universalRep R n A a * repMatrixMul R n A z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add x y hx hy => simp [mul_add, hx, hy]

/-- `repMatrixMul R n A` intertwines `outerRightMul R A b` with right multiplication by
`universalRep R n A b`. -/
@[simp, grind =] theorem repMatrixMul_outerRightMul (b : A) (z : A ⊗[R] A) :
    repMatrixMul R n A (outerRightMul R A b z) =
      repMatrixMul R n A z * Algebra.RepCoordRing.universalRep R n A b := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add x y hx hy => simp [add_mul, hx, hy]

private noncomputable def repDualLift (Θ : DoubleDerivation R A) :
    A →ₐ[R] Matrix n n
      (TrivSqZeroExt (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A)) where
  toFun a := Matrix.of fun i j ↦
    TrivSqZeroExt.inl (Algebra.RepCoordRing.coord R n a i j) +
      TrivSqZeroExt.inr (repMatrixMul R n A (Θ a) i j)
  map_one' := by
    ext i j <;>
    · simp only [Matrix.of_apply, Algebra.RepCoordRing.coord_one, map_one_eq_zero, map_zero,
        Matrix.zero_apply, TrivSqZeroExt.inr_zero, add_zero, Matrix.one_apply]
      split_ifs <;> simp
  map_mul' a b := by
    ext i j
    · simp [Algebra.RepCoordRing.coord_mul, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
    · simp only [Matrix.of_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, Θ.leibniz, map_add, repMatrixMul_outerLeftMul,
        repMatrixMul_outerRightMul, Matrix.add_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, Algebra.RepCoordRing.universalRep_apply, smul_eq_mul,
        op_smul_eq_mul, Finset.sum_add_distrib]
  map_zero' := by ext i j <;> simp
  map_add' a b := by ext i j <;> simp [add_add_add_comm]
  commutes' r := by
    ext i j
    · simp [Algebra.RepCoordRing.coord_algebraMap, Matrix.algebraMap_matrix_apply,
        TrivSqZeroExt.algebraMap_eq_inl']
      split_ifs <;> rfl
    · simp [Matrix.algebraMap_matrix_apply, TrivSqZeroExt.algebraMap_eq_inl']
      split_ifs <;> simp

private noncomputable def toRepDerivationFun (Θ : DoubleDerivation R A) :
    Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) :=
  let S := Algebra.RepCoordRing R n A
  let ψ : S →ₐ[R] TrivSqZeroExt S S :=
    (Algebra.RepCoordRing.homEquiv R n A (TrivSqZeroExt S S)).symm (repDualLift R n A Θ)
  have hfst : (TrivSqZeroExt.fstHom R S S).comp ψ = IsScalarTower.toAlgHom R S S := by
    ext a i j
    simp [ψ, repDualLift, S]
  (derivationToTrivSqZeroExtEquivLift R S S).symm ⟨ψ, hfst⟩

private theorem toRepDerivationFun_coord (Θ : DoubleDerivation R A) (a : A) (i j : n) :
    toRepDerivationFun R n A Θ (Algebra.RepCoordRing.coord R n a i j) =
      repMatrixMul R n A (Θ a) i j := by
  simp [toRepDerivationFun, repDualLift]

/-- The `R`-linear tangent map sending a double derivation `Θ : DoubleDerivation R A` to its
induced commutative `R`-derivation (vector field) on `Algebra.RepCoordRing R n A`. -/
noncomputable def toRepDerivation :
    DoubleDerivation R A →ₗ[R]
      Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) where
  toFun := toRepDerivationFun R n A
  map_add' Θ₁ Θ₂ := by ext a i j; simp [toRepDerivationFun_coord]
  map_smul' r Θ := by ext a i j; simp [toRepDerivationFun_coord]

/-- `toRepDerivation R n A Θ` sends `coord R n a i j` to `repMatrixMul R n A (Θ a) i j`. -/
@[simp, grind =] theorem toRepDerivation_coord (Θ : DoubleDerivation R A) (a : A) (i j : n) :
    toRepDerivation R n A Θ (Algebra.RepCoordRing.coord R n a i j) =
      repMatrixMul R n A (Θ a) i j :=
  toRepDerivationFun_coord R n A Θ a i j

variable {R n A} in
/-- Uniqueness characterization of `toRepDerivation R n A Θ` by its values on coordinate
generators `Algebra.RepCoordRing.coord R n a i j`. -/
theorem eq_toRepDerivation_iff
    {D : Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A)}
    {Θ : DoubleDerivation R A} :
    D = toRepDerivation R n A Θ ↔
      ∀ (a : A) (i j : n),
        D (Algebra.RepCoordRing.coord R n a i j) = repMatrixMul R n A (Θ a) i j :=
  ⟨fun h a i j ↦ h ▸ toRepDerivation_coord R n A Θ a i j,
    fun h ↦ Algebra.RepCoordRing.derivation_ext fun a i j ↦
      (h a i j).trans (toRepDerivation_coord R n A Θ a i j).symm⟩

/-- The canonical double derivation `canonical R A` induces the zero vector field on
`Algebra.RepCoordRing R n A`. -/
@[simp, grind =] theorem toRepDerivation_canonical :
    toRepDerivation R n A (canonical R A) = 0 := by ext a i j; simp

/-- For every `c : A`, `c • canonical R A` induces the infinitesimal matrix conjugation vector field
`[universalRep c, universalRep a]_{ij}` on `Algebra.RepCoordRing R n A`. -/
@[grind =] theorem toRepDerivation_smul_canonical_coord (c a : A) (i j : n) :
    toRepDerivation R n A (c • canonical R A) (Algebra.RepCoordRing.coord R n a i j) =
      (Algebra.RepCoordRing.universalRep R n A c * Algebra.RepCoordRing.universalRep R n A a -
        Algebra.RepCoordRing.universalRep R n A a * Algebra.RepCoordRing.universalRep R n A c)
        i j := by simp

/-- Every infinitesimal conjugation vector field `toRepDerivation R n A (c • canonical R A)`
annihilates all universal character traces `Algebra.RepCoordRing.universalTrace R n A b`. -/
@[grind =] theorem toRepDerivation_smul_canonical_universalTrace (c b : A) :
    toRepDerivation R n A (c • canonical R A)
        (Algebra.RepCoordRing.universalTrace R n A b) = 0 := by
  rw [Algebra.RepCoordRing.universalTrace_apply, map_sum]
  simp only [toRepDerivation_smul_canonical_coord, Matrix.sub_apply, Finset.sum_sub_distrib]
  change (Algebra.RepCoordRing.universalRep R n A c *
      Algebra.RepCoordRing.universalRep R n A b).trace -
    (Algebra.RepCoordRing.universalRep R n A b *
      Algebra.RepCoordRing.universalRep R n A c).trace = 0
  rw [Matrix.trace_mul_comm, sub_self]

end GeneralAlgebra

section FreeAlgebraTangent
variable (X : Type*)

/-- On `FreeAlgebra R X`, the vector field of `partialDeriv R X x` sends the `(i, j)`-coordinate of
`FreeAlgebra.ι R x` to `δ_{ij}`. -/
@[grind =] theorem toRepDerivation_partialDeriv_coord_self (x : X) (i j : n) :
    toRepDerivation R n (FreeAlgebra R X) (partialDeriv R X x)
        (Algebra.RepCoordRing.coord R n (FreeAlgebra.ι R x) i j) =
      if i = j then 1 else 0 := by
  simp [Matrix.one_apply]

/-- On `FreeAlgebra R X`, the vector field of `partialDeriv R X x` vanishes on coordinates of any
distinct generator `y ≠ x`. -/
theorem toRepDerivation_partialDeriv_coord_of_ne {x y : X} (hy : y ≠ x) (i j : n) :
    toRepDerivation R n (FreeAlgebra R X) (partialDeriv R X x)
        (Algebra.RepCoordRing.coord R n (FreeAlgebra.ι R y) i j) = 0 := by
  simp [partialDeriv_ι_of_ne R X hy]

/-- On `FreeAlgebra R X`, the vector field of `partialDeriv R X x` sends the universal trace of
`FreeAlgebra.ι R x` to `(Fintype.card n : RepCoordRing R n (FreeAlgebra R X))`. -/
@[grind =] theorem toRepDerivation_partialDeriv_universalTrace_self (x : X) :
    toRepDerivation R n (FreeAlgebra R X) (partialDeriv R X x)
        (Algebra.RepCoordRing.universalTrace R n (FreeAlgebra R X) (FreeAlgebra.ι R x)) =
      (Fintype.card n : Algebra.RepCoordRing R n (FreeAlgebra R X)) := by
  rw [Algebra.RepCoordRing.universalTrace_apply, map_sum]
  simp

end FreeAlgebraTangent

end RepTangent

/-! ### Non-vacuity and boundary witnesses -/

/-- When `algebraMap R A` is surjective, `DoubleDerivation R A` is a subsingleton. -/
theorem subsingleton_of_surjective {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (hsurj : Function.Surjective (algebraMap R A)) :
    Subsingleton (DoubleDerivation R A) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun Θ ↦ ?_
  ext a
  obtain ⟨r, rfl⟩ := hsurj a
  exact Θ.map_algebraMap r

/-- Double derivations of any commutative semiring over itself vanish. -/
instance instSubsingletonSelf (R : Type*) [CommSemiring R] :
    Subsingleton (DoubleDerivation R R) :=
  subsingleton_of_surjective Function.surjective_id

/-- Concrete boundary witness: `DoubleDerivation ℤ ℤ` is a subsingleton. -/
theorem subsingleton_int : Subsingleton (DoubleDerivation ℤ ℤ) := inferInstance

/-- Double derivations of a free associative algebra on a nonempty generator set over a nontrivial
commutative ring are nontrivial. -/
instance instNontrivialFreeAlgebra (R X : Type*) [CommRing R] [Nontrivial R] [Nonempty X] :
    Nontrivial (DoubleDerivation R (FreeAlgebra R X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let F := FreeAlgebra R X
  let ε : F →ₐ[R] R := FreeAlgebra.lift R (0 : X → R)
  let m : (F ⊗[R] F) →ₗ[R] R :=
    TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ε.toLinearMap ε.toLinearMap)
  refine ⟨⟨partialDeriv R X x₀, 0, fun h ↦ ?_⟩⟩
  have hm : m (partialDeriv R X x₀ (FreeAlgebra.ι R x₀)) =
      m ((0 : DoubleDerivation R F) (FreeAlgebra.ι R x₀)) :=
    congrArg (fun Θ : DoubleDerivation R F ↦ m (Θ (FreeAlgebra.ι R x₀))) h
  simp [m, F] at hm

/-- Concrete nontrivial witness: `DoubleDerivation ℤ (FreeAlgebra ℤ (Fin 2))` is nontrivial. -/
theorem nontrivial_int_freeAlgebra_fin_two :
    Nontrivial (DoubleDerivation ℤ (FreeAlgebra ℤ (Fin 2))) := inferInstance

/-- Concrete tangent witness over `ℤ`: on `FreeAlgebra ℤ (Fin 2)` and `2 × 2` matrices, the first
free difference quotient induces a nonzero vector field while `ι(0) • canonical` induces a nonzero
infinitesimal conjugation vector field annihilating every universal trace. -/
theorem toRepDerivation_partialDeriv_and_smul_canonical_int_ne_zero :
    let F := FreeAlgebra ℤ (Fin 2)
    toRepDerivation ℤ (Fin 2) F (partialDeriv ℤ (Fin 2) (0 : Fin 2)) ≠ 0 ∧
      toRepDerivation ℤ (Fin 2) F (FreeAlgebra.ι ℤ (0 : Fin 2) • canonical ℤ F) ≠ 0 ∧
      ∀ b : F, toRepDerivation ℤ (Fin 2) F (FreeAlgebra.ι ℤ (0 : Fin 2) • canonical ℤ F)
        (Algebra.RepCoordRing.universalTrace ℤ (Fin 2) F b) = 0 := by
  refine ⟨?_, ?_,
    toRepDerivation_smul_canonical_universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))
      (FreeAlgebra.ι ℤ (0 : Fin 2))⟩
  · intro h0
    have hval :=
      congr($h0 (Algebra.RepCoordRing.coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 0))
    simp at hval
  · intro h0
    let F := FreeAlgebra ℤ (Fin 2)
    let ρ₁ : F →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
      FreeAlgebra.lift ℤ fun k : Fin 2 ↦
        if k = 0 then Matrix.single 0 1 1 else Matrix.single 1 0 1
    let φ₁ : Algebra.RepCoordRing ℤ (Fin 2) F →ₐ[ℤ] ℤ :=
      (Algebra.RepCoordRing.homEquiv ℤ (Fin 2) F ℤ).symm ρ₁
    have hcoord := congr(φ₁
      ($h0 (Algebra.RepCoordRing.coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (1 : Fin 2)) 0 0)))
    have hlhs : φ₁ (toRepDerivation ℤ (Fin 2) F (FreeAlgebra.ι ℤ (0 : Fin 2) • canonical ℤ F)
        (Algebra.RepCoordRing.coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (1 : Fin 2)) 0 0)) = 1 := by
      rw [toRepDerivation_smul_canonical_coord]
      simp [Matrix.mul_apply, Fin.sum_univ_two, φ₁, ρ₁, F]
    rw [hlhs, zero_apply, map_zero] at hcoord
    exact one_ne_zero hcoord

end DoubleDerivation

end TauCeti
