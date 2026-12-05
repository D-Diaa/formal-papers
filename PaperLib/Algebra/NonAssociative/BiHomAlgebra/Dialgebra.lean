module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic

/-!
# BiHom-Associative Dialgebras, Substructures, Quotients, and Matrix Constructions

Foundational theory of BiHom-associative dialgebras over a commutative ring `R`, extending
`PaperLib.BiHomModule` with two `R`-bilinear operations `dashv` (`⊣`) and `vdash` (`⊢`) satisfying
the five twisted Loday identities.

## Main declarations

- `PaperLib.BiHomDialgebra`, `PaperLib.BiHomDialgebra.IsMultiplicative`,
  `PaperLib.BiHomDialgebra.IsRegular`: BiHom-associative dialgebras and properties.
- `PaperLib.BiHomDialgebraHom`, `PaperLib.BiHomDialgebraEquiv`: morphisms and equivalences of
  BiHom-dialgebras.
- `PaperLib.BiHomDialgebra.ofBiHomAlgebra`, `PaperLib.BiHomDialgebra.matrix`,
  `PaperLib.BiHomDialgebra.yauTwist`, `PaperLib.BiHomDialgebra.untwistOfRegular`,
  `PaperLib.BiHomDialgebra.prod`: algebra embedding, matrix dialgebras, Yau twisting, regular
  untwisting, and direct products.
- `PaperLib.BiHomDialgebra.Subalgebra`, `PaperLib.BiHomDialgebra.Ideal`,
  `PaperLib.BiHomDialgebra.quotient`, `PaperLib.BiHomDialgebra.quotientMk`,
  `PaperLib.BiHomDialgebraHom.range`, `PaperLib.BiHomDialgebraHom.ker`,
  `PaperLib.BiHomDialgebraHom.quotKerEquivRange`: substructures, ideals, quotients, and first
  isomorphism theorem.
- `PaperLib.BiHomDialgebra.Examples`: concrete nontrivial regular witness on `ℤ × ℤ` via Yau
  twisting.
-/

public section

namespace PaperLib

universe u v w

/-! ### 1. BiHom-Associative Dialgebras, Multiplicativity, and Regularity -/

section BiHomDialgebra
/-- A *BiHom-associative dialgebra* over a commutative ring `R` is a `BiHomModule` `(D, α, β)`
equipped with two `R`-bilinear operations `dashv` (`⊣`) and `vdash` (`⊢`) satisfying the five
Loday-type BiHom identities. -/
@[ext]
structure BiHomDialgebra (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends BiHomModule R D where
  /-- The left dialgebra product `dashv` (`x ⊣ y`). -/
  dashv : D →ₗ[R] D →ₗ[R] D
  /-- The right dialgebra product `vdash` (`x ⊢ y`). -/
  vdash : D →ₗ[R] D →ₗ[R] D
  /-- Left-left BiHom-dialgebra axiom: `α(x) ⊣ (y ⊣ z) = (x ⊣ y) ⊣ β(z)`. -/
  dashv_dashv' : ∀ x y z : D, dashv (leftTwist x) (dashv y z) = dashv (dashv x y) (rightTwist z)
  /-- Left-right BiHom-dialgebra axiom: `α(x) ⊣ (y ⊢ z) = (x ⊣ y) ⊣ β(z)`. -/
  dashv_vdash' : ∀ x y z : D, dashv (leftTwist x) (vdash y z) = dashv (dashv x y) (rightTwist z)
  /-- Inner BiHom-dialgebra axiom: `(x ⊢ y) ⊣ β(z) = α(x) ⊢ (y ⊣ z)`. -/
  vdash_dashv' : ∀ x y z : D, dashv (vdash x y) (rightTwist z) = vdash (leftTwist x) (dashv y z)
  /-- Right-left BiHom-dialgebra axiom: `α(x) ⊢ (y ⊢ z) = (x ⊣ y) ⊢ β(z)`. -/
  dashv_vdash_eq' : ∀ x y z : D, vdash (leftTwist x) (vdash y z) = vdash (dashv x y) (rightTwist z)
  /-- Right-right BiHom-dialgebra axiom: `α(x) ⊢ (y ⊢ z) = (x ⊢ y) ⊢ β(z)`. -/
  vdash_vdash' : ∀ x y z : D, vdash (leftTwist x) (vdash y z) = vdash (vdash x y) (rightTwist z)
namespace BiHomDialgebra
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- Left-left BiHom-dialgebra axiom: `α(x) ⊣ (y ⊣ z) = (x ⊣ y) ⊣ β(z)`. -/
theorem dashv_dashv (H : BiHomDialgebra R D) (x y z : D) : H.dashv (H.leftTwist x) (H.dashv y z) =
    H.dashv (H.dashv x y) (H.rightTwist z) := H.dashv_dashv' x y z

/-- Left-right BiHom-dialgebra axiom: `α(x) ⊣ (y ⊢ z) = (x ⊣ y) ⊣ β(z)`. -/
theorem dashv_vdash (H : BiHomDialgebra R D) (x y z : D) : H.dashv (H.leftTwist x) (H.vdash y z) =
    H.dashv (H.dashv x y) (H.rightTwist z) := H.dashv_vdash' x y z

/-- Inner BiHom-dialgebra axiom: `(x ⊢ y) ⊣ β(z) = α(x) ⊢ (y ⊣ z)`. -/
theorem vdash_dashv (H : BiHomDialgebra R D) (x y z : D) : H.dashv (H.vdash x y) (H.rightTwist z) =
    H.vdash (H.leftTwist x) (H.dashv y z) := H.vdash_dashv' x y z

/-- Right-left BiHom-dialgebra axiom: `α(x) ⊢ (y ⊢ z) = (x ⊣ y) ⊢ β(z)`. -/
theorem dashv_vdash_eq (H : BiHomDialgebra R D) (x y z : D) :
    H.vdash (H.leftTwist x) (H.vdash y z) = H.vdash (H.dashv x y) (H.rightTwist z) :=
  H.dashv_vdash_eq' x y z

/-- Right-right BiHom-dialgebra axiom: `α(x) ⊢ (y ⊢ z) = (x ⊢ y) ⊢ β(z)`. -/
theorem vdash_vdash (H : BiHomDialgebra R D) (x y z : D) : H.vdash (H.leftTwist x) (H.vdash y z) =
    H.vdash (H.vdash x y) (H.rightTwist z) := H.vdash_vdash' x y z

/-- Inhabited instance on `BiHomDialgebra R D` given by identity twists and zero products. -/
instance instInhabited : Inhabited (BiHomDialgebra R D) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl
     dashv := 0, vdash := 0, dashv_dashv' := fun _ _ _ ↦ by simp
     dashv_vdash' := fun _ _ _ ↦ by simp, vdash_dashv' := fun _ _ _ ↦ by simp
     dashv_vdash_eq' := fun _ _ _ ↦ by simp, vdash_vdash' := fun _ _ _ ↦ by simp }⟩

/-- A BiHom-associative dialgebra `H` is *multiplicative* if both twisting maps preserve both
`dashv` and `vdash`. -/
class IsMultiplicative (H : BiHomDialgebra R D) : Prop where
  /-- Multiplicativity of `α` on `dashv`: `α(x ⊣ y) = α(x) ⊣ α(y)`. -/
  map_dashv_left : ∀ x y : D, H.leftTwist (H.dashv x y) = H.dashv (H.leftTwist x) (H.leftTwist y)
  /-- Multiplicativity of `β` on `dashv`: `β(x ⊣ y) = β(x) ⊣ β(y)`. -/
  map_dashv_right :
    ∀ x y : D, H.rightTwist (H.dashv x y) = H.dashv (H.rightTwist x) (H.rightTwist y)
  /-- Multiplicativity of `α` on `vdash`: `α(x ⊢ y) = α(x) ⊢ α(y)`. -/
  map_vdash_left : ∀ x y : D, H.leftTwist (H.vdash x y) = H.vdash (H.leftTwist x) (H.leftTwist y)
  /-- Multiplicativity of `β` on `vdash`: `β(x ⊢ y) = β(x) ⊢ β(y)`. -/
  map_vdash_right :
    ∀ x y : D, H.rightTwist (H.vdash x y) = H.vdash (H.rightTwist x) (H.rightTwist y)

/-- Characterization of `BiHomDialgebra.IsMultiplicative`. -/
@[grind =] theorem isMultiplicative_iff (H : BiHomDialgebra R D) : H.IsMultiplicative ↔
    (∀ x y : D, H.leftTwist (H.dashv x y) = H.dashv (H.leftTwist x) (H.leftTwist y)) ∧
    (∀ x y : D, H.rightTwist (H.dashv x y) = H.dashv (H.rightTwist x) (H.rightTwist y)) ∧
    (∀ x y : D, H.leftTwist (H.vdash x y) = H.vdash (H.leftTwist x) (H.leftTwist y)) ∧
    (∀ x y : D, H.rightTwist (H.vdash x y) = H.vdash (H.rightTwist x) (H.rightTwist y)) :=
  ⟨fun h ↦ ⟨h.map_dashv_left, h.map_dashv_right, h.map_vdash_left, h.map_vdash_right⟩,
   fun ⟨hdl, hdr, hvl, hvr⟩ ↦ ⟨hdl, hdr, hvl, hvr⟩⟩

/-- Multiplicativity of `leftTwist` on `dashv` in a multiplicative BiHom-dialgebra. -/
@[simp, grind =] theorem IsMultiplicative.leftTwist_dashv {H : BiHomDialgebra R D}
    [H.IsMultiplicative] (x y : D) : H.leftTwist (H.dashv x y) =
    H.dashv (H.leftTwist x) (H.leftTwist y) := IsMultiplicative.map_dashv_left x y

/-- Multiplicativity of `rightTwist` on `dashv` in a multiplicative BiHom-dialgebra. -/
@[simp, grind =] theorem IsMultiplicative.rightTwist_dashv {H : BiHomDialgebra R D}
    [H.IsMultiplicative] (x y : D) : H.rightTwist (H.dashv x y) =
    H.dashv (H.rightTwist x) (H.rightTwist y) := IsMultiplicative.map_dashv_right x y

/-- Multiplicativity of `leftTwist` on `vdash` in a multiplicative BiHom-dialgebra. -/
@[simp, grind =] theorem IsMultiplicative.leftTwist_vdash {H : BiHomDialgebra R D}
    [H.IsMultiplicative] (x y : D) : H.leftTwist (H.vdash x y) =
    H.vdash (H.leftTwist x) (H.leftTwist y) := IsMultiplicative.map_vdash_left x y

/-- Multiplicativity of `rightTwist` on `vdash` in a multiplicative BiHom-dialgebra. -/
@[simp, grind =] theorem IsMultiplicative.rightTwist_vdash {H : BiHomDialgebra R D}
    [H.IsMultiplicative] (x y : D) : H.rightTwist (H.vdash x y) =
    H.vdash (H.rightTwist x) (H.rightTwist y) := IsMultiplicative.map_vdash_right x y

/-- A BiHom-associative dialgebra `H` is *regular* if it is multiplicative and both twisting maps
are bijective. -/
class IsRegular (H : BiHomDialgebra R D) : Prop extends
    H.IsMultiplicative, H.toBiHomModule.IsRegular

/-- Characterization of `BiHomDialgebra.IsRegular`. -/
theorem isRegular_iff (H : BiHomDialgebra R D) :
    H.IsRegular ↔ H.IsMultiplicative ∧ H.toBiHomModule.IsRegular :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.toIsRegular⟩, fun ⟨hm, hr⟩ ↦ { hm, hr with }⟩

private theorem inv_op (tw inv : D →ₗ[R] D) (op : D →ₗ[R] D →ₗ[R] D)
    (hinj : Function.Injective tw) (htw : ∀ x : D, tw (inv x) = x)
    (hmul : ∀ x y : D, tw (op x y) = op (tw x) (tw y)) (x y : D) :
    inv (op x y) = op (inv x) (inv y) := hinj (by rw [htw, hmul, htw, htw])

/-- The left inverse `α⁻¹` of a regular BiHom-dialgebra preserves `dashv`. -/
theorem IsRegular.leftInv_dashv {H : BiHomDialgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.leftInv (H.dashv x y) = H.dashv (H.toBiHomModule.leftInv x)
      (H.toBiHomModule.leftInv y) :=
  inv_op H.leftTwist _ _ h.bijective_leftTwist.injective
    H.toBiHomModule.leftTwist_leftInv IsMultiplicative.leftTwist_dashv x y

/-- The right inverse `β⁻¹` of a regular BiHom-dialgebra preserves `dashv`. -/
theorem IsRegular.rightInv_dashv {H : BiHomDialgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.rightInv (H.dashv x y) = H.dashv (H.toBiHomModule.rightInv x)
      (H.toBiHomModule.rightInv y) :=
  inv_op H.rightTwist _ _ h.bijective_rightTwist.injective
    H.toBiHomModule.rightTwist_rightInv IsMultiplicative.rightTwist_dashv x y

/-- The left inverse `α⁻¹` of a regular BiHom-dialgebra preserves `vdash`. -/
theorem IsRegular.leftInv_vdash {H : BiHomDialgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.leftInv (H.vdash x y) = H.vdash (H.toBiHomModule.leftInv x)
      (H.toBiHomModule.leftInv y) :=
  inv_op H.leftTwist _ _ h.bijective_leftTwist.injective
    H.toBiHomModule.leftTwist_leftInv IsMultiplicative.leftTwist_vdash x y

/-- The right inverse `β⁻¹` of a regular BiHom-dialgebra preserves `vdash`. -/
theorem IsRegular.rightInv_vdash {H : BiHomDialgebra R D} [h : H.IsRegular] (x y : D) :
    H.toBiHomModule.rightInv (H.vdash x y) = H.vdash (H.toBiHomModule.rightInv x)
      (H.toBiHomModule.rightInv y) :=
  inv_op H.rightTwist _ _ h.bijective_rightTwist.injective
    H.toBiHomModule.rightTwist_rightInv IsMultiplicative.rightTwist_vdash x y
end BiHomDialgebra

/-! ### 2. Morphisms and Equivalences of BiHom-Associative Dialgebras -/

/-- A morphism of BiHom-associative dialgebras `f : H₁ → H₂` is a BiHom-module morphism
preserving both `dashv` and `vdash`. -/
@[ext]
structure BiHomDialgebraHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D') extends
    BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of `dashv`: `f (x ⊣ y) = f x ⊣ f y`. -/
  map_dashv' : ∀ x y : D, toLinearMap (H₁.dashv x y) = H₂.dashv (toLinearMap x) (toLinearMap y)
  /-- Preservation of `vdash`: `f (x ⊢ y) = f x ⊢ f y`. -/
  map_vdash' : ∀ x y : D, toLinearMap (H₁.vdash x y) = H₂.vdash (toLinearMap x) (toLinearMap y)

namespace BiHomDialgebraHom
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {D'' : Type*} [AddCommGroup D''] [Module R D'']
variable {H₁ : BiHomDialgebra R D} {H₂ : BiHomDialgebra R D'} {H₃ : BiHomDialgebra R D''}

/-- Coercion of a BiHom-dialgebra morphism to a function `D → D'`. -/
instance : FunLike (BiHomDialgebraHom H₁ H₂) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)
section Lemmas
variable (f : BiHomDialgebraHom H₁ H₂)
/-- A BiHom-dialgebra morphism preserves addition. -/
@[simp] theorem map_add (x y : D) : f (x + y) = f x + f y := f.toLinearMap.map_add x y

/-- A BiHom-dialgebra morphism preserves scalar multiplication. -/
@[simp] theorem map_smul (r : R) (x : D) : f (r • x) = r • f x := f.toLinearMap.map_smul r x

/-- A BiHom-dialgebra morphism commutes with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : D) :
    f (H₁.leftTwist x) = H₂.leftTwist (f x) := f.map_leftTwist' x

/-- A BiHom-dialgebra morphism commutes with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : D) :
    f (H₁.rightTwist x) = H₂.rightTwist (f x) := f.map_rightTwist' x

/-- A BiHom-dialgebra morphism preserves `dashv`. -/
@[simp, grind =] theorem map_dashv (x y : D) :
    f (H₁.dashv x y) = H₂.dashv (f x) (f y) := f.map_dashv' x y

/-- A BiHom-dialgebra morphism preserves `vdash`. -/
@[simp, grind =] theorem map_vdash (x y : D) :
    f (H₁.vdash x y) = H₂.vdash (f x) (f y) := f.map_vdash' x y
end Lemmas
/-- Identity morphism on a BiHom-associative dialgebra. -/
@[expose] def id (H : BiHomDialgebra R D) : BiHomDialgebraHom H H where
  toBiHomModuleHom := BiHomModuleHom.id H.toBiHomModule
  map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

/-- Evaluation of the identity BiHom-dialgebra morphism. -/
@[simp, grind =] theorem id_apply (H : BiHomDialgebra R D) (x : D) :
    BiHomDialgebraHom.id H x = x := rfl

/-- Composition of BiHom-dialgebra morphisms. -/
@[expose] def comp (g : BiHomDialgebraHom H₂ H₃) (f : BiHomDialgebraHom H₁ H₂) :
    BiHomDialgebraHom H₁ H₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_dashv' x y := by change g (f (H₁.dashv x y)) = H₃.dashv (g (f x)) (g (f y)); simp
  map_vdash' x y := by change g (f (H₁.vdash x y)) = H₃.vdash (g (f x)) (g (f y)); simp

/-- Evaluation of a composition of BiHom-dialgebra morphisms. -/
@[simp, grind =] theorem comp_apply (g : BiHomDialgebraHom H₂ H₃) (f : BiHomDialgebraHom H₁ H₂)
    (x : D) : (g.comp f) x = g (f x) := rfl
end BiHomDialgebraHom

/-- An equivalence (isomorphism) of BiHom-associative dialgebras. -/
@[ext]
structure BiHomDialgebraEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D') extends
    BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of `dashv`: `e (x ⊣ y) = e x ⊣ e y`. -/
  map_dashv' :
    ∀ x y : D, toLinearEquiv (H₁.dashv x y) = H₂.dashv (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `vdash`: `e (x ⊢ y) = e x ⊢ e y`. -/
  map_vdash' :
    ∀ x y : D, toLinearEquiv (H₁.vdash x y) = H₂.vdash (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomDialgebraEquiv
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {D'' : Type*} [AddCommGroup D''] [Module R D'']
variable {H₁ : BiHomDialgebra R D} {H₂ : BiHomDialgebra R D'} {H₃ : BiHomDialgebra R D''}

/-- Coercion of a BiHom-dialgebra equivalence to a function `D → D'`. -/
instance : FunLike (BiHomDialgebraEquiv H₁ H₂) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Reflexive equivalence on a BiHom-associative dialgebra. -/
@[expose] def refl (H : BiHomDialgebra R D) : BiHomDialgebraEquiv H H where
  toLinearEquiv := LinearEquiv.refl R D
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

/-- Evaluation of the reflexive BiHom-dialgebra equivalence. -/
@[simp, grind =] theorem refl_apply (H : BiHomDialgebra R D) (x : D) : refl H x = x := rfl

/-- Inverse of a BiHom-dialgebra equivalence. -/
@[expose] def symm (e : BiHomDialgebraEquiv H₁ H₂) : BiHomDialgebraEquiv H₂ H₁ where
  toBiHomModuleEquiv := e.toBiHomModuleEquiv.symm
  map_dashv' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.dashv x y)) =
      e.toLinearEquiv (H₁.dashv (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_dashv'])
  map_vdash' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.vdash x y)) =
      e.toLinearEquiv (H₁.vdash (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_vdash'])
section Lemmas
variable (e : BiHomDialgebraEquiv H₁ H₂)
/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =] theorem symm_apply_apply (x : D) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =] theorem apply_symm_apply (y : D') : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Commutation with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : D) :
    e (H₁.leftTwist x) = H₂.leftTwist (e x) := e.map_leftTwist' x

/-- Commutation with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : D) :
    e (H₁.rightTwist x) = H₂.rightTwist (e x) := e.map_rightTwist' x

/-- Preservation of `dashv`. -/
@[simp, grind =] theorem map_dashv (x y : D) :
    e (H₁.dashv x y) = H₂.dashv (e x) (e y) := e.map_dashv' x y

/-- Preservation of `vdash`. -/
@[simp, grind =] theorem map_vdash (x y : D) :
    e (H₁.vdash x y) = H₂.vdash (e x) (e y) := e.map_vdash' x y

/-- Underlying BiHom-dialgebra morphism of a BiHom-dialgebra equivalence. -/
@[expose] def toBiHomDialgebraHom : BiHomDialgebraHom H₁ H₂ where
  toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom
  map_dashv' := e.map_dashv'; map_vdash' := e.map_vdash'

/-- Evaluation of `e.toBiHomDialgebraHom`. -/
@[simp, grind =] theorem toBiHomDialgebraHom_apply (x : D) : e.toBiHomDialgebraHom x = e x := rfl
end Lemmas
/-- Composition of BiHom-dialgebra equivalences. -/
@[expose] def trans (e₁ : BiHomDialgebraEquiv H₁ H₂) (e₂ : BiHomDialgebraEquiv H₂ H₃) :
    BiHomDialgebraEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftTwist' x := by change e₂ (e₁ (H₁.leftTwist x)) = H₃.leftTwist (e₂ (e₁ x)); simp
  map_rightTwist' x := by change e₂ (e₁ (H₁.rightTwist x)) = H₃.rightTwist (e₂ (e₁ x)); simp
  map_dashv' x y := by change e₂ (e₁ (H₁.dashv x y)) = H₃.dashv (e₂ (e₁ x)) (e₂ (e₁ y)); simp
  map_vdash' x y := by change e₂ (e₁ (H₁.vdash x y)) = H₃.vdash (e₂ (e₁ x)) (e₂ (e₁ y)); simp

/-- Evaluation of a composition of BiHom-dialgebra equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : BiHomDialgebraEquiv H₁ H₂)
    (e₂ : BiHomDialgebraEquiv H₂ H₃) (x : D) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- A bijective BiHom-dialgebra morphism induces a BiHom-dialgebra equivalence. -/
@[expose] noncomputable def ofBijective (f : BiHomDialgebraHom H₁ H₂) (hf : Function.Bijective f) :
    BiHomDialgebraEquiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_leftTwist' := f.map_leftTwist'; map_rightTwist' := f.map_rightTwist'
  map_dashv' := f.map_dashv'; map_vdash' := f.map_vdash'

/-- Evaluation of `BiHomDialgebraEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : BiHomDialgebraHom H₁ H₂)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := rfl
end BiHomDialgebraEquiv
end BiHomDialgebra

/-! ### 3. BiHom-Associative Dialgebra of a BiHom-Associative Algebra -/

namespace BiHomDialgebra
section OfBiHomAlgebra
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Every BiHom-associative algebra `(A, μ, α, β)` becomes a BiHom-associative dialgebra by
setting both `dashv` and `vdash` equal to `μ`. -/
@[expose] def ofBiHomAlgebra (H : BiHomAlgebra R A) [H.IsBiHomAssociative] :
    BiHomDialgebra R A where
  toBiHomModule := H.toBiHomModule; dashv := H.mul; vdash := H.mul
  dashv_dashv' x y z := (BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist x y z).symm
  dashv_vdash' x y z := (BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist x y z).symm
  vdash_dashv' x y z := BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist x y z
  dashv_vdash_eq' x y z := (BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist x y z).symm
  vdash_vdash' x y z := (BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist x y z).symm

/-- Left twist of `ofBiHomAlgebra H` is `H.leftTwist`. -/
@[simp, grind =] theorem ofBiHomAlgebra_leftTwist (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    (x : A) : (ofBiHomAlgebra H).leftTwist x = H.leftTwist x := rfl

/-- Right twist of `ofBiHomAlgebra H` is `H.rightTwist`. -/
@[simp, grind =] theorem ofBiHomAlgebra_rightTwist (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    (x : A) : (ofBiHomAlgebra H).rightTwist x = H.rightTwist x := rfl

/-- Left product `dashv` of `ofBiHomAlgebra H` is `H.mul`. -/
@[simp, grind =] theorem ofBiHomAlgebra_dashv (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    (x y : A) : (ofBiHomAlgebra H).dashv x y = H.mul x y := rfl

/-- Right product `vdash` of `ofBiHomAlgebra H` is `H.mul`. -/
@[simp, grind =] theorem ofBiHomAlgebra_vdash (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    (x y : A) : (ofBiHomAlgebra H).vdash x y = H.mul x y := rfl

/-- `ofBiHomAlgebra H` is multiplicative whenever `H` is multiplicative. -/
instance instIsMultiplicativeOfBiHomAlgebra (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    [H.IsMultiplicative] : (ofBiHomAlgebra H).IsMultiplicative where
  map_dashv_left := BiHomAlgebra.IsMultiplicative.leftTwist_mul
  map_dashv_right := BiHomAlgebra.IsMultiplicative.rightTwist_mul
  map_vdash_left := BiHomAlgebra.IsMultiplicative.leftTwist_mul
  map_vdash_right := BiHomAlgebra.IsMultiplicative.rightTwist_mul

/-- `ofBiHomAlgebra H` is regular whenever `H` is regular. -/
instance instIsRegularOfBiHomAlgebra (H : BiHomAlgebra R A) [H.IsBiHomAssociative]
    [hr : H.IsRegular] : (ofBiHomAlgebra H).IsRegular where
  toIsMultiplicative := instIsMultiplicativeOfBiHomAlgebra H
  bijective_leftTwist := hr.bijective_leftTwist; bijective_rightTwist := hr.bijective_rightTwist
end OfBiHomAlgebra

/-! ### 4. Matrix Dialgebras, Yau Twisting, Untwisting, and Direct Products -/

section Matrix
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

private theorem mat_ax (H : BiHomDialgebra R D) (n : ℕ) (f₁ f₂ f₃ f₄ : D →ₗ[R] D →ₗ[R] D)
    (h : ∀ x y z : D, f₁ (H.leftTwist x) (f₂ y z) = f₃ (f₄ x y) (H.rightTwist z))
    (A B C : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    ∑ k : Fin n, f₁ (H.leftTwist (A i k)) (∑ l : Fin n, f₂ (B k l) (C l j)) =
      ∑ k : Fin n, f₃ (∑ l : Fin n, f₄ (A i l) (B l k)) (H.rightTwist (C k j)) := by
  simp only [map_sum, LinearMap.sum_apply, h]; exact Finset.sum_comm

/-- The `n × n` matrix BiHom-associative dialgebra over `H`, with entrywise twisting maps
`α_M`, `β_M` and matrix products `(A ⊣_M B)_{ij} = ∑ k, A_{ik} ⊣ B_{kj}`,
`(A ⊢_M B)_{ij} = ∑ k, A_{ik} ⊢ B_{kj}`. -/
@[expose] def matrix (H : BiHomDialgebra R D) (n : ℕ) :
    BiHomDialgebra R (Matrix (Fin n) (Fin n) D) :=
  let mkMul (op : D →ₗ[R] D →ₗ[R] D) : Matrix (Fin n) (Fin n) D →ₗ[R]
      Matrix (Fin n) (Fin n) D →ₗ[R] Matrix (Fin n) (Fin n) D :=
    { toFun := fun A ↦
        { toFun := fun B ↦ Matrix.of fun i j ↦ ∑ k : Fin n, op (A i k) (B k j)
          map_add' := fun _ _ ↦ by ext i j; simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by ext i j; simp [Finset.smul_sum] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i j; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i j; simp [Finset.smul_sum] }
  { leftTwist :=
      { toFun := fun A ↦ Matrix.of fun i j ↦ H.leftTwist (A i j)
        map_add' := fun _ _ ↦ by ext i j; simp, map_smul' := fun _ _ ↦ by ext i j; simp }
    rightTwist :=
      { toFun := fun A ↦ Matrix.of fun i j ↦ H.rightTwist (A i j)
        map_add' := fun _ _ ↦ by ext i j; simp, map_smul' := fun _ _ ↦ by ext i j; simp }
    comm_twist' := fun A ↦ by ext i j; exact H.comm_twist (A i j)
    dashv := mkMul H.dashv, vdash := mkMul H.vdash
    dashv_dashv' := fun A B C ↦ by ext i j; exact mat_ax H n _ _ _ _ H.dashv_dashv A B C i j
    dashv_vdash' := fun A B C ↦ by ext i j; exact mat_ax H n _ _ _ _ H.dashv_vdash A B C i j
    vdash_dashv' := fun A B C ↦ by
      ext i j; exact (mat_ax H n _ _ _ _ (fun x y z ↦ (H.vdash_dashv x y z).symm) A B C i j).symm
    dashv_vdash_eq' := fun A B C ↦ by ext i j; exact mat_ax H n _ _ _ _ H.dashv_vdash_eq A B C i j
    vdash_vdash' := fun A B C ↦ by ext i j; exact mat_ax H n _ _ _ _ H.vdash_vdash A B C i j }

/-- Entrywise evaluation of `leftTwist` on `H.matrix n`. -/
@[simp, grind =] theorem matrix_leftTwist_apply (H : BiHomDialgebra R D) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    (H.matrix n).leftTwist A i j = H.leftTwist (A i j) := rfl

/-- Entrywise evaluation of `rightTwist` on `H.matrix n`. -/
@[simp, grind =] theorem matrix_rightTwist_apply (H : BiHomDialgebra R D) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    (H.matrix n).rightTwist A i j = H.rightTwist (A i j) := rfl

/-- Entrywise evaluation of `dashv` on `H.matrix n`. -/
@[simp, grind =] theorem matrix_dashv_apply (H : BiHomDialgebra R D) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    (H.matrix n).dashv A B i j = ∑ k : Fin n, H.dashv (A i k) (B k j) := rfl

/-- Entrywise evaluation of `vdash` on `H.matrix n`. -/
@[simp, grind =] theorem matrix_vdash_apply (H : BiHomDialgebra R D) (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    (H.matrix n).vdash A B i j = ∑ k : Fin n, H.vdash (A i k) (B k j) := rfl

/-- `H.matrix n` is multiplicative whenever `H` is multiplicative. -/
instance instIsMultiplicativeMatrix (H : BiHomDialgebra R D) (n : ℕ) [H.IsMultiplicative] :
    (H.matrix n).IsMultiplicative where
  map_dashv_left _ _ := by ext i j; simp [map_sum]
  map_dashv_right _ _ := by ext i j; simp [map_sum]
  map_vdash_left _ _ := by ext i j; simp [map_sum]
  map_vdash_right _ _ := by ext i j; simp [map_sum]

private theorem mat_bij (n : ℕ) (tw inv : D →ₗ[R] D) (hinj : Function.Injective tw)
    (htw : ∀ x : D, tw (inv x) = x) :
    Function.Bijective (fun A : Matrix (Fin n) (Fin n) D ↦ Matrix.of fun i j ↦ tw (A i j)) :=
  ⟨fun _ _ h ↦ by ext i j; exact hinj (congrFun (congrFun h i) j),
   fun B ↦ ⟨Matrix.of fun i j ↦ inv (B i j), by ext i j; exact htw (B i j)⟩⟩

/-- `H.matrix n` is regular whenever `H` is regular. -/
instance instIsRegularMatrix (H : BiHomDialgebra R D) (n : ℕ) [h : H.IsRegular] :
    (H.matrix n).IsRegular where
  toIsMultiplicative := instIsMultiplicativeMatrix H n
  bijective_leftTwist := mat_bij n H.leftTwist H.toBiHomModule.leftInv
    h.bijective_leftTwist.injective H.toBiHomModule.leftTwist_leftInv
  bijective_rightTwist := mat_bij n H.rightTwist H.toBiHomModule.rightInv
    h.bijective_rightTwist.injective H.toBiHomModule.rightTwist_rightInv
end Matrix

section YauTwist
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
variable (H : BiHomDialgebra R D) (α' β' : BiHomDialgebraHom H H)

private theorem yau {f₁ f₂ f₃ f₄ : D →ₗ[R] D →ₗ[R] D}
    (hcomm : ∀ x : D, α' (β' x) = β' (α' x)) (hβ₂ : ∀ x y : D, β' (f₂ x y) = f₂ (β' x) (β' y))
    (hα₄ : ∀ x y : D, α' (f₄ x y) = f₄ (α' x) (α' y))
    (hax : ∀ x y z : D, f₁ (H.leftTwist x) (f₂ y z) = f₃ (f₄ x y) (H.rightTwist z)) (x y z : D) :
    f₁ (α' (H.leftTwist (α' x))) (β' (f₂ (α' y) (β' z))) =
      f₃ (α' (f₄ (α' x) (β' y))) (β' (H.rightTwist (β' z))) := by
  rw [α'.map_leftTwist, hβ₂, ← hcomm y, hax, ← hα₄, ← β'.map_rightTwist]

/-- **Yau twisting** of a BiHom-associative dialgebra `H = (D, ⊣, ⊢, α, β)` along two
commuting BiHom-dialgebra endomorphisms `α', β' : BiHomDialgebraHom H H`: replaces `dashv` and
`vdash` by `(x, y) ↦ α' x ⊣ β' y` and `(x, y) ↦ α' x ⊢ β' y`, `leftTwist` by `α ∘ α'`, and
`rightTwist` by `β ∘ β'`. -/
@[expose] def yauTwist (hcomm : ∀ x : D, α' (β' x) = β' (α' x)) : BiHomDialgebra R D :=
  let mkOp (op : D →ₗ[R] D →ₗ[R] D) : D →ₗ[R] D →ₗ[R] D :=
    { toFun := fun x ↦ (op (α' x)).comp β'.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  { leftTwist := H.leftTwist.comp α'.toLinearMap, rightTwist := H.rightTwist.comp β'.toLinearMap
    comm_twist' := fun x ↦ by
      change H.leftTwist (α' (H.rightTwist (β' x))) = H.rightTwist (β' (H.leftTwist (α' x)))
      rw [α'.map_rightTwist, H.comm_twist, hcomm, ← β'.map_leftTwist]
    dashv := mkOp H.dashv, vdash := mkOp H.vdash
    dashv_dashv' x y z := by exact yau H α' β' hcomm β'.map_dashv α'.map_dashv H.dashv_dashv x y z
    dashv_vdash' x y z := by exact yau H α' β' hcomm β'.map_vdash α'.map_dashv H.dashv_vdash x y z
    vdash_dashv' x y z := by
      exact (yau H α' β' hcomm β'.map_dashv α'.map_vdash
        (fun u v w ↦ (H.vdash_dashv u v w).symm) x y z).symm
    dashv_vdash_eq' x y z := by
      exact yau H α' β' hcomm β'.map_vdash α'.map_dashv H.dashv_vdash_eq x y z
    vdash_vdash' x y z := by exact yau H α' β' hcomm β'.map_vdash α'.map_vdash H.vdash_vdash x y z }

variable (hcomm : ∀ x : D, α' (β' x) = β' (α' x))
/-- Evaluation of `leftTwist` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_leftTwist_apply (x : D) :
    (H.yauTwist α' β' hcomm).leftTwist x = H.leftTwist (α' x) := rfl

/-- Evaluation of `rightTwist` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_rightTwist_apply (x : D) :
    (H.yauTwist α' β' hcomm).rightTwist x = H.rightTwist (β' x) := rfl

/-- Evaluation of `dashv` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_dashv_apply (x y : D) :
    (H.yauTwist α' β' hcomm).dashv x y = H.dashv (α' x) (β' y) := rfl

/-- Evaluation of `vdash` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_vdash_apply (x y : D) :
    (H.yauTwist α' β' hcomm).vdash x y = H.vdash (α' x) (β' y) := rfl

/-- Yau twisting preserves multiplicativity. -/
instance isMultiplicative_yauTwist [H.IsMultiplicative] :
    (H.yauTwist α' β' hcomm).IsMultiplicative where
  map_dashv_left x y := by
    simp only [yauTwist_leftTwist_apply, yauTwist_dashv_apply, α'.map_dashv,
      IsMultiplicative.leftTwist_dashv, α'.map_leftTwist]; rw [hcomm y, ← β'.map_leftTwist]
  map_dashv_right x y := by
    simp only [yauTwist_rightTwist_apply, yauTwist_dashv_apply, β'.map_dashv,
      IsMultiplicative.rightTwist_dashv, β'.map_rightTwist]; rw [← hcomm x, ← α'.map_rightTwist]
  map_vdash_left x y := by
    simp only [yauTwist_leftTwist_apply, yauTwist_vdash_apply, α'.map_vdash,
      IsMultiplicative.leftTwist_vdash, α'.map_leftTwist]; rw [hcomm y, ← β'.map_leftTwist]
  map_vdash_right x y := by
    simp only [yauTwist_rightTwist_apply, yauTwist_vdash_apply, β'.map_vdash,
      IsMultiplicative.rightTwist_vdash, β'.map_rightTwist]; rw [← hcomm x, ← α'.map_rightTwist]

/-- Yau twisting preserves regularity whenever both twisting endomorphisms `α', β'` are
bijective. -/
theorem yauTwist_isRegular [hr : H.IsRegular] (hα' : Function.Bijective α')
    (hβ' : Function.Bijective β') : (H.yauTwist α' β' hcomm).IsRegular where
  toIsMultiplicative := isMultiplicative_yauTwist H α' β' hcomm
  bijective_leftTwist := hr.bijective_leftTwist.comp hα'
  bijective_rightTwist := hr.bijective_rightTwist.comp hβ'
end YauTwist
section Untwist
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
/-- Left inverse `α⁻¹` of a regular BiHom-dialgebra `H`, bundled as a `BiHomDialgebraHom`. -/
@[expose] noncomputable def leftInvHom (H : BiHomDialgebra R D) [H.IsRegular] :
    BiHomDialgebraHom H H where
  toLinearMap := H.toBiHomModule.leftInv
  map_leftTwist' x := by rw [H.toBiHomModule.leftInv_leftTwist, H.toBiHomModule.leftTwist_leftInv]
  map_rightTwist' x := H.toBiHomModule.comm_leftInv_rightTwist x
  map_dashv' := IsRegular.leftInv_dashv; map_vdash' := IsRegular.leftInv_vdash

/-- Right inverse `β⁻¹` of a regular BiHom-dialgebra `H`, bundled as a `BiHomDialgebraHom`. -/
@[expose] noncomputable def rightInvHom (H : BiHomDialgebra R D) [H.IsRegular] :
    BiHomDialgebraHom H H where
  toLinearMap := H.toBiHomModule.rightInv
  map_leftTwist' x := H.toBiHomModule.comm_rightInv_leftTwist x
  map_rightTwist' x := by
    rw [H.toBiHomModule.rightInv_rightTwist, H.toBiHomModule.rightTwist_rightInv]
  map_dashv' := IsRegular.rightInv_dashv; map_vdash' := IsRegular.rightInv_vdash

/-- **Untwisting** of a regular BiHom-associative dialgebra `H`: Yau-twisting `H` along
`(α⁻¹, β⁻¹)` yields an ordinary (untwisted) associative dialgebra with `leftTwist = LinearMap.id`,
`rightTwist = LinearMap.id`, `x ⊣₀ y = α⁻¹(x) ⊣ β⁻¹(y)`, and `x ⊢₀ y = α⁻¹(x) ⊢ β⁻¹(y)`. -/
@[expose] noncomputable def untwistOfRegular (H : BiHomDialgebra R D) [H.IsRegular] :
    BiHomDialgebra R D :=
  let T := H.yauTwist (leftInvHom H) (rightInvHom H) (BiHomModule.comm_leftInv_rightInv _)
  let hl (u : D) : T.leftTwist u = u := H.toBiHomModule.leftTwist_leftInv u
  let hr (u : D) : T.rightTwist u = u := H.toBiHomModule.rightTwist_rightInv u
  { leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl
    dashv := T.dashv, vdash := T.vdash
    dashv_dashv' x y z := by simpa only [hl, hr, LinearMap.id_apply] using T.dashv_dashv x y z
    dashv_vdash' x y z := by simpa only [hl, hr, LinearMap.id_apply] using T.dashv_vdash x y z
    vdash_dashv' x y z := by simpa only [hl, hr, LinearMap.id_apply] using T.vdash_dashv x y z
    dashv_vdash_eq' x y z := by simpa only [hl, hr, LinearMap.id_apply] using T.dashv_vdash_eq x y z
    vdash_vdash' x y z := by simpa only [hl, hr, LinearMap.id_apply] using T.vdash_vdash x y z }

/-- The left twist of `H.untwistOfRegular` is `LinearMap.id`. -/
@[simp, grind =] theorem untwistOfRegular_leftTwist (H : BiHomDialgebra R D) [H.IsRegular] :
    H.untwistOfRegular.leftTwist = LinearMap.id := rfl

/-- The right twist of `H.untwistOfRegular` is `LinearMap.id`. -/
@[simp, grind =] theorem untwistOfRegular_rightTwist (H : BiHomDialgebra R D) [H.IsRegular] :
    H.untwistOfRegular.rightTwist = LinearMap.id := rfl

/-- Evaluation of `dashv` on `H.untwistOfRegular`. -/
@[simp, grind =] theorem untwistOfRegular_dashv_apply (H : BiHomDialgebra R D) [H.IsRegular]
    (x y : D) : H.untwistOfRegular.dashv x y =
      H.dashv (H.toBiHomModule.leftInv x) (H.toBiHomModule.rightInv y) := rfl

/-- Evaluation of `vdash` on `H.untwistOfRegular`. -/
@[simp, grind =] theorem untwistOfRegular_vdash_apply (H : BiHomDialgebra R D) [H.IsRegular]
    (x y : D) : H.untwistOfRegular.vdash x y =
      H.vdash (H.toBiHomModule.leftInv x) (H.toBiHomModule.rightInv y) := rfl

/-- `H.untwistOfRegular` agrees with `H.yauTwist (leftInvHom H) (rightInvHom H) _`. -/
theorem untwistOfRegular_eq_yauTwist (H : BiHomDialgebra R D) [H.IsRegular] :
    H.untwistOfRegular =
      H.yauTwist (leftInvHom H) (rightInvHom H) (BiHomModule.comm_leftInv_rightInv _) := by
  ext x <;> first | exact (H.toBiHomModule.leftTwist_leftInv x).symm |
    exact (H.toBiHomModule.rightTwist_rightInv x).symm | rfl

/-- `H.untwistOfRegular` is regular (multiplicative with identity twists). -/
instance instIsRegularUntwistOfRegular (H : BiHomDialgebra R D) [H.IsRegular] :
    H.untwistOfRegular.IsRegular where
  map_dashv_left _ _ := rfl; map_dashv_right _ _ := rfl
  map_vdash_left _ _ := rfl; map_vdash_right _ _ := rfl
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id
end Untwist
section Prod
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
/-- Direct product `H₁ × H₂` of two BiHom-associative dialgebras with componentwise operations
and twisting maps. -/
@[expose] def prod (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D') :
    BiHomDialgebra R (D × D') :=
  let mkProd (op₁ : D →ₗ[R] D →ₗ[R] D) (op₂ : D' →ₗ[R] D' →ₗ[R] D') :
      (D × D') →ₗ[R] (D × D') →ₗ[R] (D × D') :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (op₁ x.1 y.1, op₂ x.2 y.2)
          map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp }
  { toBiHomModule := H₁.toBiHomModule.prod H₂.toBiHomModule
    dashv := mkProd H₁.dashv H₂.dashv, vdash := mkProd H₁.vdash H₂.vdash
    dashv_dashv' := fun _ _ _ ↦ by ext <;> exact BiHomDialgebra.dashv_dashv _ _ _ _
    dashv_vdash' := fun _ _ _ ↦ by ext <;> exact BiHomDialgebra.dashv_vdash _ _ _ _
    vdash_dashv' := fun _ _ _ ↦ by ext <;> exact BiHomDialgebra.vdash_dashv _ _ _ _
    dashv_vdash_eq' := fun _ _ _ ↦ by ext <;> exact BiHomDialgebra.dashv_vdash_eq _ _ _ _
    vdash_vdash' := fun _ _ _ ↦ by ext <;> exact BiHomDialgebra.vdash_vdash _ _ _ _ }

/-- Evaluation of `leftTwist` on `H₁.prod H₂`. -/
@[simp, grind =] theorem prod_leftTwist_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x : D × D') : (H₁.prod H₂).leftTwist x = (H₁.leftTwist x.1, H₂.leftTwist x.2) := rfl

/-- Evaluation of `rightTwist` on `H₁.prod H₂`. -/
@[simp, grind =] theorem prod_rightTwist_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x : D × D') : (H₁.prod H₂).rightTwist x = (H₁.rightTwist x.1, H₂.rightTwist x.2) := rfl

/-- Evaluation of `dashv` on `H₁.prod H₂`. -/
@[simp, grind =] theorem prod_dashv_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x y : D × D') : (H₁.prod H₂).dashv x y = (H₁.dashv x.1 y.1, H₂.dashv x.2 y.2) := rfl

/-- Evaluation of `vdash` on `H₁.prod H₂`. -/
@[simp, grind =] theorem prod_vdash_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x y : D × D') : (H₁.prod H₂).vdash x y = (H₁.vdash x.1 y.1, H₂.vdash x.2 y.2) := rfl

/-- First canonical projection `H₁ × H₂ → H₁` as a BiHom-dialgebra morphism. -/
@[expose] def fst (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D') :
    BiHomDialgebraHom (H₁.prod H₂) H₁ where
  toLinearMap := LinearMap.fst R D D'
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

/-- Evaluation of `BiHomDialgebra.fst`. -/
@[simp, grind =] theorem fst_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x : D × D') : fst H₁ H₂ x = x.1 := rfl

/-- Second canonical projection `H₁ × H₂ → H₂` as a BiHom-dialgebra morphism. -/
@[expose] def snd (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D') :
    BiHomDialgebraHom (H₁.prod H₂) H₂ where
  toLinearMap := LinearMap.snd R D D'
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

/-- Evaluation of `BiHomDialgebra.snd`. -/
@[simp, grind =] theorem snd_apply (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    (x : D × D') : snd H₁ H₂ x = x.2 := rfl

/-- Direct product of two multiplicative BiHom-dialgebras is multiplicative. -/
instance instIsMultiplicativeProd (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] : (H₁.prod H₂).IsMultiplicative where
  map_dashv_left _ _ := by ext <;> simp
  map_dashv_right _ _ := by ext <;> simp
  map_vdash_left _ _ := by ext <;> simp
  map_vdash_right _ _ := by ext <;> simp

/-- Direct product of two regular BiHom-dialgebras is regular. -/
instance instIsRegularProd (H₁ : BiHomDialgebra R D) (H₂ : BiHomDialgebra R D')
    [H₁.IsRegular] [H₂.IsRegular] : (H₁.prod H₂).IsRegular where
  toIsMultiplicative := instIsMultiplicativeProd H₁ H₂
  bijective_leftTwist := (BiHomModule.instIsRegularProd _ _).bijective_leftTwist
  bijective_rightTwist := (BiHomModule.instIsRegularProd _ _).bijective_rightTwist
end Prod

/-! ### 5. BiHom-Subalgebras, Two-Sided BiHom-Ideals, Quotients, and First Isomorphism -/

section Subalgebra
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
/-- A *BiHom-subalgebra* of a BiHom-associative dialgebra `H` is an `R`-submodule of `D` closed
under `leftTwist`, `rightTwist`, `dashv`, and `vdash`. -/
@[ext]
structure Subalgebra (H : BiHomDialgebra R D) where
  /-- The underlying `R`-submodule of `D`. -/
  toSubmodule : Submodule R D
  /-- Closure under `leftTwist`. -/
  leftTwist_mem' : ∀ ⦃x : D⦄, x ∈ toSubmodule → H.leftTwist x ∈ toSubmodule
  /-- Closure under `rightTwist`. -/
  rightTwist_mem' : ∀ ⦃x : D⦄, x ∈ toSubmodule → H.rightTwist x ∈ toSubmodule
  /-- Closure under `dashv`. -/
  dashv_mem' : ∀ ⦃x y : D⦄, x ∈ toSubmodule → y ∈ toSubmodule → H.dashv x y ∈ toSubmodule
  /-- Closure under `vdash`. -/
  vdash_mem' : ∀ ⦃x y : D⦄, x ∈ toSubmodule → y ∈ toSubmodule → H.vdash x y ∈ toSubmodule
namespace Subalgebra
variable {H : BiHomDialgebra R D}
/-- `SetLike` instance for BiHom-dialgebra subalgebras. -/
instance : SetLike (Subalgebra H) D where
  coe S := S.toSubmodule
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂; congr; exact Submodule.ext fun x ↦ Set.ext_iff.mp h x

/-- `AddSubgroupClass` instance on `Subalgebra H` enabling subtype `AddCommGroup` synthesis. -/
instance : AddSubgroupClass (Subalgebra H) D where
  add_mem {S} := S.toSubmodule.add_mem; zero_mem S := S.toSubmodule.zero_mem
  neg_mem {S} := S.toSubmodule.neg_mem

/-- `SMulMemClass` instance on `Subalgebra H` enabling subtype `Module R` synthesis. -/
instance : SMulMemClass (Subalgebra H) R D where
  smul_mem {S} r _ hx := S.toSubmodule.smul_mem r hx

/-- Membership in `S.toSubmodule` is membership in `S`. -/
@[simp] theorem mem_toSubmodule (S : Subalgebra H) {x : D} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Closure of a BiHom-subalgebra under `leftTwist`. -/
theorem leftTwist_mem (S : Subalgebra H) {x : D} (hx : x ∈ S) :
    H.leftTwist x ∈ S := S.leftTwist_mem' hx

/-- Closure of a BiHom-subalgebra under `rightTwist`. -/
theorem rightTwist_mem (S : Subalgebra H) {x : D} (hx : x ∈ S) :
    H.rightTwist x ∈ S := S.rightTwist_mem' hx

/-- Closure of a BiHom-subalgebra under `dashv`. -/
theorem dashv_mem (S : Subalgebra H) {x y : D} (hx : x ∈ S) (hy : y ∈ S) :
    H.dashv x y ∈ S := S.dashv_mem' hx hy

/-- Closure of a BiHom-subalgebra under `vdash`. -/
theorem vdash_mem (S : Subalgebra H) {x y : D} (hx : x ∈ S) (hy : y ∈ S) :
    H.vdash x y ∈ S := S.vdash_mem' hx hy

/-- The induced BiHom-associative dialgebra structure on a BiHom-subalgebra `S` of `H`. -/
@[expose] def toBiHomDialgebra (S : Subalgebra H) : BiHomDialgebra R S :=
  let mkOp (op : D →ₗ[R] D →ₗ[R] D) (hop : ∀ ⦃x y : D⦄, x ∈ S → y ∈ S → op x y ∈ S) :
      S →ₗ[R] S →ₗ[R] S :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨op x.1 y.1, hop x.2 y.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }
  { leftTwist :=
      { toFun := fun x ↦ ⟨H.leftTwist x.1, S.leftTwist_mem x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    rightTwist :=
      { toFun := fun x ↦ ⟨H.rightTwist x.1, S.rightTwist_mem x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    comm_twist' := fun x ↦ Subtype.ext (H.comm_twist x.1)
    dashv := mkOp H.dashv (fun _ _ hx hy ↦ S.dashv_mem hx hy)
    vdash := mkOp H.vdash (fun _ _ hx hy ↦ S.vdash_mem hx hy)
    dashv_dashv' := fun x y z ↦ Subtype.ext (H.dashv_dashv x.1 y.1 z.1)
    dashv_vdash' := fun x y z ↦ Subtype.ext (H.dashv_vdash x.1 y.1 z.1)
    vdash_dashv' := fun x y z ↦ Subtype.ext (H.vdash_dashv x.1 y.1 z.1)
    dashv_vdash_eq' := fun x y z ↦ Subtype.ext (H.dashv_vdash_eq x.1 y.1 z.1)
    vdash_vdash' := fun x y z ↦ Subtype.ext (H.vdash_vdash x.1 y.1 z.1) }

/-- Coercion of `S.toBiHomDialgebra.leftTwist x` to `D`. -/
@[simp, grind =] theorem coe_toBiHomDialgebra_leftTwist (S : Subalgebra H) (x : S) :
    ((S.toBiHomDialgebra.leftTwist x : S) : D) = H.leftTwist x := rfl

/-- Coercion of `S.toBiHomDialgebra.rightTwist x` to `D`. -/
@[simp, grind =] theorem coe_toBiHomDialgebra_rightTwist (S : Subalgebra H) (x : S) :
    ((S.toBiHomDialgebra.rightTwist x : S) : D) = H.rightTwist x := rfl

/-- Coercion of `S.toBiHomDialgebra.dashv x y` to `D`. -/
@[simp, grind =] theorem coe_toBiHomDialgebra_dashv (S : Subalgebra H) (x y : S) :
    ((S.toBiHomDialgebra.dashv x y : S) : D) = H.dashv x y := rfl

/-- Coercion of `S.toBiHomDialgebra.vdash x y` to `D`. -/
@[simp, grind =] theorem coe_toBiHomDialgebra_vdash (S : Subalgebra H) (x y : S) :
    ((S.toBiHomDialgebra.vdash x y : S) : D) = H.vdash x y := rfl

/-- The canonical inclusion `S ↪ H` as a morphism of BiHom-associative dialgebras. -/
@[expose] def subtype (S : Subalgebra H) : BiHomDialgebraHom S.toBiHomDialgebra H where
  toLinearMap := { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

/-- Evaluation of the inclusion morphism `S.subtype`. -/
@[simp, grind =] theorem subtype_apply (S : Subalgebra H) (x : S) : S.subtype x = x.1 := rfl

/-- Every BiHom-subalgebra of a multiplicative BiHom-dialgebra is multiplicative. -/
instance instIsMultiplicativeToBiHomDialgebra (S : Subalgebra H) [H.IsMultiplicative] :
    S.toBiHomDialgebra.IsMultiplicative where
  map_dashv_left x y := Subtype.ext (IsMultiplicative.leftTwist_dashv x.1 y.1)
  map_dashv_right x y := Subtype.ext (IsMultiplicative.rightTwist_dashv x.1 y.1)
  map_vdash_left x y := Subtype.ext (IsMultiplicative.leftTwist_vdash x.1 y.1)
  map_vdash_right x y := Subtype.ext (IsMultiplicative.rightTwist_vdash x.1 y.1)
end Subalgebra
end Subalgebra
section IdealAndQuotient
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
/-- A *(two-sided) BiHom-ideal* of a BiHom-associative dialgebra `H` is an `R`-submodule `I` of
`D` closed under `leftTwist`, `rightTwist`, and left/right multiplication by arbitrary elements of
`D` under both `dashv` and `vdash`. -/
@[ext]
structure Ideal (H : BiHomDialgebra R D) where
  /-- The underlying `R`-submodule of `D`. -/
  toSubmodule : Submodule R D
  /-- Closure under `leftTwist`. -/
  leftTwist_mem' : ∀ ⦃a : D⦄, a ∈ toSubmodule → H.leftTwist a ∈ toSubmodule
  /-- Closure under `rightTwist`. -/
  rightTwist_mem' : ∀ ⦃a : D⦄, a ∈ toSubmodule → H.rightTwist a ∈ toSubmodule
  /-- Left absorption under `dashv`: `a ∈ I → a ⊣ x ∈ I`. -/
  dashv_mem_left' : ∀ ⦃a : D⦄ (x : D), a ∈ toSubmodule → H.dashv a x ∈ toSubmodule
  /-- Right absorption under `dashv`: `a ∈ I → x ⊣ a ∈ I`. -/
  dashv_mem_right' : ∀ (x : D) ⦃a : D⦄, a ∈ toSubmodule → H.dashv x a ∈ toSubmodule
  /-- Left absorption under `vdash`: `a ∈ I → a ⊢ x ∈ I`. -/
  vdash_mem_left' : ∀ ⦃a : D⦄ (x : D), a ∈ toSubmodule → H.vdash a x ∈ toSubmodule
  /-- Right absorption under `vdash`: `a ∈ I → x ⊢ a ∈ I`. -/
  vdash_mem_right' : ∀ (x : D) ⦃a : D⦄, a ∈ toSubmodule → H.vdash x a ∈ toSubmodule
namespace Ideal
variable {H : BiHomDialgebra R D}

/-- `SetLike` instance for two-sided BiHom-ideals. -/
instance : SetLike (Ideal H) D where
  coe I := I.toSubmodule
  coe_injective I₁ I₂ h := by
    cases I₁; cases I₂; congr; exact Submodule.ext fun x ↦ Set.ext_iff.mp h x

/-- `AddSubgroupClass` instance for two-sided BiHom-ideals. -/
instance : AddSubgroupClass (Ideal H) D where
  add_mem {I} := I.toSubmodule.add_mem; zero_mem I := I.toSubmodule.zero_mem
  neg_mem {I} := I.toSubmodule.neg_mem

/-- `SMulMemClass` instance for two-sided BiHom-ideals. -/
instance : SMulMemClass (Ideal H) R D where
  smul_mem {I} r _ hx := I.toSubmodule.smul_mem r hx

/-- Membership in `I.toSubmodule` is membership in `I`. -/
@[simp] theorem mem_toSubmodule (I : Ideal H) {x : D} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

/-- Closure of a BiHom-ideal under `leftTwist`. -/
theorem leftTwist_mem (I : Ideal H) {a : D} (ha : a ∈ I) :
    H.leftTwist a ∈ I := I.leftTwist_mem' ha

/-- Closure of a BiHom-ideal under `rightTwist`. -/
theorem rightTwist_mem (I : Ideal H) {a : D} (ha : a ∈ I) :
    H.rightTwist a ∈ I := I.rightTwist_mem' ha

/-- Left absorption under `dashv`. -/
theorem dashv_mem_left (I : Ideal H) {a : D} (x : D) (ha : a ∈ I) :
    H.dashv a x ∈ I := I.dashv_mem_left' x ha

/-- Right absorption under `dashv`. -/
theorem dashv_mem_right (I : Ideal H) (x : D) {a : D} (ha : a ∈ I) :
    H.dashv x a ∈ I := I.dashv_mem_right' x ha

/-- Left absorption under `vdash`. -/
theorem vdash_mem_left (I : Ideal H) {a : D} (x : D) (ha : a ∈ I) :
    H.vdash a x ∈ I := I.vdash_mem_left' x ha

/-- Right absorption under `vdash`. -/
theorem vdash_mem_right (I : Ideal H) (x : D) {a : D} (ha : a ∈ I) :
    H.vdash x a ∈ I := I.vdash_mem_right' x ha

/-- Every two-sided BiHom-ideal is a BiHom-subalgebra. -/
@[expose] def toSubalgebra (I : Ideal H) : Subalgebra H where
  toSubmodule := I.toSubmodule
  leftTwist_mem' := I.leftTwist_mem'; rightTwist_mem' := I.rightTwist_mem'
  dashv_mem' _ _ hx _ := I.dashv_mem_left _ hx; vdash_mem' _ _ hx _ := I.vdash_mem_left _ hx

/-- Membership in `I.toSubalgebra` coincides with membership in `I`. -/
@[simp] theorem mem_toSubalgebra (I : Ideal H) {x : D} : x ∈ I.toSubalgebra ↔ x ∈ I := Iff.rfl
end Ideal

/-- The *quotient BiHom-associative dialgebra* `D ⧸ I` modulo a two-sided BiHom-ideal `I`. -/
@[expose] def quotient (H : BiHomDialgebra R D) (I : H.Ideal) :
    BiHomDialgebra R (D ⧸ I.toSubmodule) :=
  let liftOp (op : D →ₗ[R] D →ₗ[R] D)
      (hL : ∀ ⦃a : D⦄ (x : D), a ∈ I.toSubmodule → op a x ∈ I.toSubmodule)
      (hR : ∀ (x : D) ⦃a : D⦄, a ∈ I.toSubmodule → op x a ∈ I.toSubmodule) :
      (D ⧸ I.toSubmodule) →ₗ[R] (D ⧸ I.toSubmodule) →ₗ[R] (D ⧸ I.toSubmodule) :=
    let inner : D →ₗ[R] ((D ⧸ I.toSubmodule) →ₗ[R] (D ⧸ I.toSubmodule)) :=
      { toFun := fun x ↦ I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (op x))
          fun _ ha ↦ by simpa using hR x ha
        map_add' := fun _ _ ↦ LinearMap.ext fun q ↦
          Submodule.Quotient.induction_on _ q fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦
          Submodule.Quotient.induction_on _ q fun _ ↦ by simp }
    I.toSubmodule.liftQ inner fun _ ha ↦ LinearMap.ext fun q ↦
      Submodule.Quotient.induction_on _ q fun y ↦ by simpa [inner] using hL y ha
  { leftTwist := I.toSubmodule.mapQ I.toSubmodule H.leftTwist fun _ ha ↦ I.leftTwist_mem' ha
    rightTwist := I.toSubmodule.mapQ I.toSubmodule H.rightTwist fun _ ha ↦ I.rightTwist_mem' ha
    comm_twist' := fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by simp [H.comm_twist]
    dashv := liftOp H.dashv I.dashv_mem_left' I.dashv_mem_right'
    vdash := liftOp H.vdash I.vdash_mem_left' I.vdash_mem_right'
    dashv_dashv' q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      congrArg Submodule.Quotient.mk (H.dashv_dashv x y z)
    dashv_vdash' q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      congrArg Submodule.Quotient.mk (H.dashv_vdash x y z)
    vdash_dashv' q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      congrArg Submodule.Quotient.mk (H.vdash_dashv x y z)
    dashv_vdash_eq' q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      congrArg Submodule.Quotient.mk (H.dashv_vdash_eq x y z)
    vdash_vdash' q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
      congrArg Submodule.Quotient.mk (H.vdash_vdash x y z) }

/-- Evaluation of `leftTwist` on cosets in `H.quotient I`. -/
@[simp, grind =] theorem quotient_leftTwist_mk (H : BiHomDialgebra R D) (I : H.Ideal) (x : D) :
    (H.quotient I).leftTwist (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H.leftTwist x) :=
  rfl

/-- Evaluation of `rightTwist` on cosets in `H.quotient I`. -/
@[simp, grind =] theorem quotient_rightTwist_mk (H : BiHomDialgebra R D) (I : H.Ideal) (x : D) :
    (H.quotient I).rightTwist (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H.rightTwist x) := rfl

/-- Evaluation of `dashv` on cosets in `H.quotient I`. -/
@[simp, grind =] theorem quotient_dashv_mk (H : BiHomDialgebra R D) (I : H.Ideal) (x y : D) :
    (H.quotient I).dashv (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.dashv x y) := rfl

/-- Evaluation of `vdash` on cosets in `H.quotient I`. -/
@[simp, grind =] theorem quotient_vdash_mk (H : BiHomDialgebra R D) (I : H.Ideal) (x y : D) :
    (H.quotient I).vdash (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.vdash x y) := rfl

/-- The canonical quotient morphism `H → H.quotient I`. -/
@[expose] def quotientMk (H : BiHomDialgebra R D) (I : H.Ideal) :
    BiHomDialgebraHom H (H.quotient I) where
  toLinearMap := I.toSubmodule.mkQ
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

/-- Evaluation of `H.quotientMk I`. -/
@[simp, grind =] theorem quotientMk_apply (H : BiHomDialgebra R D) (I : H.Ideal) (x : D) :
    H.quotientMk I x = Submodule.Quotient.mk x := rfl

/-- The quotient morphism `H.quotientMk I` is surjective. -/
theorem quotientMk_surjective (H : BiHomDialgebra R D) (I : H.Ideal) :
    Function.Surjective (H.quotientMk I) := Submodule.Quotient.mk_surjective _

/-- The quotient of a multiplicative BiHom-dialgebra by a two-sided BiHom-ideal is
multiplicative. -/
instance instIsMultiplicativeQuotient (H : BiHomDialgebra R D) (I : H.Ideal) [H.IsMultiplicative] :
    (H.quotient I).IsMultiplicative where
  map_dashv_left q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    congrArg Submodule.Quotient.mk (IsMultiplicative.leftTwist_dashv x y)
  map_dashv_right q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    congrArg Submodule.Quotient.mk (IsMultiplicative.rightTwist_dashv x y)
  map_vdash_left q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    congrArg Submodule.Quotient.mk (IsMultiplicative.leftTwist_vdash x y)
  map_vdash_right q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    congrArg Submodule.Quotient.mk (IsMultiplicative.rightTwist_vdash x y)

/-- Uniqueness of the BiHom-dialgebra structure on `D ⧸ I.toSubmodule` making `I.toSubmodule.mkQ`
a morphism of BiHom-associative dialgebras. -/
theorem quotient_unique (H : BiHomDialgebra R D) (I : H.Ideal)
    (Q : BiHomDialgebra R (D ⧸ I.toSubmodule))
    (hl : ∀ x : D, Q.leftTwist (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H.leftTwist x))
    (hr : ∀ x : D, Q.rightTwist (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H.rightTwist x))
    (hd : ∀ x y : D, Q.dashv (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.dashv x y))
    (hv : ∀ x y : D, Q.vdash (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.vdash x y)) :
    Q = H.quotient I := by ext x y; exacts [hl x, hr x, hd x y, hv x y]
end IdealAndQuotient
end BiHomDialgebra
namespace BiHomDialgebraHom
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {H₁ : BiHomDialgebra R D} {H₂ : BiHomDialgebra R D'}
/-- The image of a BiHom-dialgebra morphism `f : H₁ → H₂` as a BiHom-subalgebra of `H₂`. -/
@[expose] def range (f : BiHomDialgebraHom H₁ H₂) : H₂.Subalgebra where
  toSubmodule := LinearMap.range f.toLinearMap
  leftTwist_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, by change f _ = _; exact f.map_leftTwist x⟩
  rightTwist_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, by change f _ = _; exact f.map_rightTwist x⟩
  dashv_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, by change f _ = _; exact f.map_dashv x y⟩
  vdash_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, by change f _ = _; exact f.map_vdash x y⟩

/-- Characterization of membership in `f.range`. -/
@[simp] theorem mem_range (f : BiHomDialgebraHom H₁ H₂) {y : D'} :
    y ∈ f.range ↔ ∃ x : D, f x = y := Iff.rfl

/-- The kernel of a BiHom-dialgebra morphism `f : H₁ → H₂` as a two-sided BiHom-ideal of
`H₁`. -/
@[expose] def ker (f : BiHomDialgebraHom H₁ H₂) : H₁.Ideal where
  toSubmodule := LinearMap.ker f.toLinearMap
  leftTwist_mem' _ ha := by change f (H₁.leftTwist _) = 0; have hx : f _ = 0 := ha; simp [hx]
  rightTwist_mem' _ ha := by change f (H₁.rightTwist _) = 0; have hx : f _ = 0 := ha; simp [hx]
  dashv_mem_left' _ _ ha := by change f (H₁.dashv _ _) = 0; have hx : f _ = 0 := ha; simp [hx]
  dashv_mem_right' _ _ ha := by change f (H₁.dashv _ _) = 0; have hx : f _ = 0 := ha; simp [hx]
  vdash_mem_left' _ _ ha := by change f (H₁.vdash _ _) = 0; have hx : f _ = 0 := ha; simp [hx]
  vdash_mem_right' _ _ ha := by change f (H₁.vdash _ _) = 0; have hx : f _ = 0 := ha; simp [hx]

/-- Characterization of membership in `f.ker`. -/
@[simp] theorem mem_ker (f : BiHomDialgebraHom H₁ H₂) {x : D} :
    x ∈ f.ker ↔ f x = 0 := LinearMap.mem_ker

/-- **First isomorphism theorem for BiHom-associative dialgebras**: any morphism `f : H₁ → H₂`
induces an isomorphism `H₁ / ker f ≃ f.range`. -/
@[expose] noncomputable def quotKerEquivRange (f : BiHomDialgebraHom H₁ H₂) :
    BiHomDialgebraEquiv (H₁.quotient f.ker) f.range.toBiHomDialgebra where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange.trans
    { toFun := fun y ↦ ⟨y.1, y.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_leftTwist' q := Submodule.Quotient.induction_on _ q fun x ↦ Subtype.ext (f.map_leftTwist x)
  map_rightTwist' q := Submodule.Quotient.induction_on _ q fun x ↦ Subtype.ext (f.map_rightTwist x)
  map_dashv' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Subtype.ext (f.map_dashv x y)
  map_vdash' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Subtype.ext (f.map_vdash x y)

/-- Evaluation of `f.quotKerEquivRange` on cosets in `H₁.quotient f.ker`. -/
@[simp, grind =] theorem quotKerEquivRange_apply_mk (f : BiHomDialgebraHom H₁ H₂) (x : D) :
    (f.quotKerEquivRange (Submodule.Quotient.mk x) : D') = f x := rfl
end BiHomDialgebraHom
namespace BiHomDialgebra
/-- The kernel of the canonical quotient morphism `H.quotientMk I` is `I`. -/
@[simp] theorem ker_quotientMk {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D]
    [Module R D] (H : BiHomDialgebra R D) (I : H.Ideal) : (H.quotientMk I).ker = I := by ext x; simp

/-! ### 6. Concrete Nontrivial Witness on `ℤ × ℤ` -/

namespace Examples
/-- Ordinary associative dialgebra on `ℤ × ℤ` with `(x₁, x₂) ⊣₀ (y₁, y₂) = (x₁ y₁, x₂ y₁)` and
`(x₁, x₂) ⊢₀ (y₁, y₂) = (x₁ y₁, x₁ y₂)`. -/
@[expose] def baseProd : BiHomDialgebra ℤ (ℤ × ℤ) where
  leftTwist := LinearMap.id; rightTwist := LinearMap.id; comm_twist' _ := rfl
  dashv :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x.1 * y.1, x.2 * y.1)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc] }
  vdash :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x.1 * y.1, x.1 * y.2)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc] }
  dashv_dashv' _ _ _ := by ext <;> simp [mul_assoc]
  dashv_vdash' _ _ _ := by ext <;> simp [mul_assoc]
  vdash_dashv' _ _ _ := by ext <;> simp [mul_assoc]
  dashv_vdash_eq' _ _ _ := by ext <;> simp [mul_assoc]
  vdash_vdash' _ _ _ := by ext <;> simp [mul_assoc]

/-- Evaluation of `dashv` on `baseProd`. -/
@[simp] theorem baseProd_dashv (x y : ℤ × ℤ) : baseProd.dashv x y = (x.1 * y.1, x.2 * y.1) := rfl

/-- Evaluation of `vdash` on `baseProd`. -/
@[simp] theorem baseProd_vdash (x y : ℤ × ℤ) : baseProd.vdash x y = (x.1 * y.1, x.1 * y.2) := rfl

/-- `baseProd` is regular (multiplicative with identity twists). -/
instance instIsRegularBaseProd : baseProd.IsRegular where
  map_dashv_left _ _ := rfl; map_dashv_right _ _ := rfl
  map_vdash_left _ _ := rfl; map_vdash_right _ _ := rfl
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id

/-- The involutive automorphism `(x₁, x₂) ↦ (x₁, -x₂)` as a BiHom-dialgebra endomorphism of
`baseProd`. -/
@[expose] def signNegHom : BiHomDialgebraHom baseProd baseProd where
  toLinearMap :=
    { toFun := fun x ↦ (x.1, -x.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm], map_smul' := fun _ _ ↦ by ext <;> simp }
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl
  map_dashv' _ _ := by ext <;> simp
  map_vdash' _ _ := by ext <;> simp

/-- Evaluation of `signNegHom`. -/
@[simp] theorem signNegHom_apply (x : ℤ × ℤ) : signNegHom x = (x.1, -x.2) := rfl

/-- Nontrivial regular BiHom-associative dialgebra on `ℤ × ℤ` obtained by Yau twisting `baseProd`
along `α(x₁, x₂) = (x₁, -x₂)` and `β = id`. -/
@[expose] def signIdTwist : BiHomDialgebra ℤ (ℤ × ℤ) :=
  baseProd.yauTwist signNegHom (BiHomDialgebraHom.id baseProd) (fun _ ↦ by simp)

/-- `signIdTwist` is regular (multiplicative with bijective twists). -/
instance instIsRegularSignIdTwist : signIdTwist.IsRegular :=
  yauTwist_isRegular baseProd signNegHom (BiHomDialgebraHom.id baseProd) (fun _ ↦ by simp)
    ⟨fun _ _ h ↦ by
      simp only [signNegHom_apply, Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2,
     fun y ↦ ⟨(y.1, -y.2), by ext <;> simp⟩⟩ Function.bijective_id

/-- The two twists of `signIdTwist` are distinct (`α ≠ β`). -/
theorem signIdTwist_leftTwist_ne_rightTwist :
    signIdTwist.leftTwist ≠ signIdTwist.rightTwist := by
  intro h; have h1 : (-1 : ℤ) = 1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1)); omega

/-- The two dialgebra products of `signIdTwist` are distinct (`dashv ≠ vdash`). -/
theorem signIdTwist_dashv_ne_vdash : signIdTwist.dashv ≠ signIdTwist.vdash := by
  intro h
  have h1 := congrArg Prod.snd (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (0, 1))
  simp [signIdTwist] at h1

/-- `signIdTwist` is genuinely twisted (`dashv` fails ordinary untwisted associativity). -/
theorem signIdTwist_not_untwisted :
    ∃ x y z : ℤ × ℤ, signIdTwist.dashv x (signIdTwist.dashv y z) ≠
      signIdTwist.dashv (signIdTwist.dashv x y) z := by
  refine ⟨(0, 1), (1, 0), (1, 0), fun h ↦ ?_⟩
  have h1 := congrArg Prod.snd h; simp [signIdTwist] at h1
end Examples
end BiHomDialgebra

end PaperLib
