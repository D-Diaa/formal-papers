module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dialgebras, Morphisms, Derivations, Ideals, Annihilators, and Nilpotency

Reusable Layer 3 theory of dialgebras over commutative rings `R`: `DialgebraRing`,
`DialgebraModule`, `NullDialgebra`, `DialgebraHom`, `DialgebraEquiv`, `DialgebraAut`,
`DialgebraDerivation`, subalgebras/ideals/quotients, `annihilator`, `power`, `IsNilpotent`,
`nilpotencyIndex`, `IsSplit`, and separation witnesses over `ℚ`.

## Main declarations
- `DialgebraRing`, `DialgebraModule`, `DialgebraModule.{dashvMap,vdashMap}`, `NullDialgebra`,
  `DialgebraHom`, `DialgebraEquiv`, `DialgebraAut`, `DialgebraDerivation`,
  `DialgebraDerivation.toLinearMapHom`, `LeftUnitVdash`
- `Submodule.{IsDialgebraSubalgebra,IsDialgebraIdeal,dialgebraMkQ}`,
  `Submodule.Quotient.{instDialgebraRing,instDialgebraModule}`
- `DialgebraModule.{annihilator,submoduleMulDashv,submoduleMulVdash,power,IsNilpotent,
  nilpotencyIndex,IsSplit}` -/

@[expose] public section

universe u v w w₁

/-! ### 1. Dialgebra rings, dialgebra modules, products, and null dialgebras -/

/-- A *dialgebra ring* is an additive commutative group with biadditive `dashv` and `vdash`. -/
@[ext] class DialgebraRing (A : Type*) extends AddCommGroup A where
  /-- The left product `x ⊣ y` on `A`. -/
  dashv : A → A → A
  /-- The right product `x ⊢ y` on `A`. -/
  vdash : A → A → A
  /-- Left additivity of `dashv`. -/
  add_dashv : ∀ x y z : A, dashv (x + y) z = dashv x z + dashv y z
  /-- Right additivity of `dashv`. -/
  dashv_add : ∀ x y z : A, dashv x (y + z) = dashv x y + dashv x z
  /-- Left additivity of `vdash`. -/
  add_vdash : ∀ x y z : A, vdash (x + y) z = vdash x z + vdash y z
  /-- Right additivity of `vdash`. -/
  vdash_add : ∀ x y z : A, vdash x (y + z) = vdash x y + vdash x z

namespace DialgebraRing
variable {A : Type*} [DialgebraRing A]
@[simp, grind =] theorem zero_dashv (x : A) : dashv (0 : A) x = 0 :=
  add_left_cancel (by rw [← add_dashv 0 0 x, zero_add, add_zero])

@[simp, grind =] theorem dashv_zero (x : A) : dashv x (0 : A) = 0 :=
  add_left_cancel (by rw [← dashv_add x 0 0, zero_add, add_zero])

@[simp, grind =] theorem zero_vdash (x : A) : vdash (0 : A) x = 0 :=
  add_left_cancel (by rw [← add_vdash 0 0 x, zero_add, add_zero])

@[simp, grind =] theorem vdash_zero (x : A) : vdash x (0 : A) = 0 :=
  add_left_cancel (by rw [← vdash_add x 0 0, zero_add, add_zero])

@[simp, grind =] theorem neg_dashv (x y : A) : dashv (-x) y = -dashv x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_dashv (-x) x y, neg_add_cancel, zero_dashv]

@[simp, grind =] theorem dashv_neg (x y : A) : dashv x (-y) = -dashv x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← dashv_add x (-y) y, neg_add_cancel, dashv_zero]

@[simp, grind =] theorem neg_vdash (x y : A) : vdash (-x) y = -vdash x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_vdash (-x) x y, neg_add_cancel, zero_vdash]

@[simp, grind =] theorem vdash_neg (x y : A) : vdash x (-y) = -vdash x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← vdash_add x (-y) y, neg_add_cancel, vdash_zero]

@[simp, grind =] theorem zsmul_dashv (a : ℤ) (x y : A) : dashv (a • x) y = a • dashv x y :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ dashv b y, zero_dashv y⟩, fun b c ↦ add_dashv b c y⟩ a x

@[simp, grind =] theorem dashv_zsmul (a : ℤ) (x y : A) : dashv x (a • y) = a • dashv x y :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ dashv x b, dashv_zero x⟩, fun b c ↦ dashv_add x b c⟩ a y

@[simp, grind =] theorem zsmul_vdash (a : ℤ) (x y : A) : vdash (a • x) y = a • vdash x y :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ vdash b y, zero_vdash y⟩, fun b c ↦ add_vdash b c y⟩ a x

@[simp, grind =] theorem vdash_zsmul (a : ℤ) (x y : A) : vdash x (a • y) = a • vdash x y :=
  AddMonoidHom.map_zsmul
    ⟨⟨fun b ↦ vdash x b, vdash_zero x⟩, fun b c ↦ vdash_add x b c⟩ a y
end DialgebraRing

/-- Componentwise dialgebra ring structure on `A × B`. -/
instance Prod.instDialgebraRing {A B : Type*} [DialgebraRing A] [DialgebraRing B] :
    DialgebraRing (A × B) where
  dashv x y := (DialgebraRing.dashv x.1 y.1, DialgebraRing.dashv x.2 y.2)
  vdash x y := (DialgebraRing.vdash x.1 y.1, DialgebraRing.vdash x.2 y.2)
  add_dashv _ _ _ := Prod.ext (DialgebraRing.add_dashv _ _ _) (DialgebraRing.add_dashv _ _ _)
  dashv_add _ _ _ := Prod.ext (DialgebraRing.dashv_add _ _ _) (DialgebraRing.dashv_add _ _ _)
  add_vdash _ _ _ := Prod.ext (DialgebraRing.add_vdash _ _ _) (DialgebraRing.add_vdash _ _ _)
  vdash_add _ _ _ := Prod.ext (DialgebraRing.vdash_add _ _ _) (DialgebraRing.vdash_add _ _ _)

/-- A *dialgebra module* over a commutative ring `R` is a `DialgebraRing A` equipped with an
`R`-module structure making both `dashv` and `vdash` `R`-bilinear. -/
@[ext] class DialgebraModule (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    extends Module R A where
  /-- Left `R`-linearity of `dashv`. -/
  smul_dashv : ∀ (r : R) (x y : A),
    DialgebraRing.dashv (r • x) y = r • DialgebraRing.dashv x y
  /-- Right `R`-linearity of `dashv`. -/
  dashv_smul : ∀ (r : R) (x y : A),
    DialgebraRing.dashv x (r • y) = r • DialgebraRing.dashv x y
  /-- Left `R`-linearity of `vdash`. -/
  smul_vdash : ∀ (r : R) (x y : A),
    DialgebraRing.vdash (r • x) y = r • DialgebraRing.vdash x y
  /-- Right `R`-linearity of `vdash`. -/
  vdash_smul : ∀ (r : R) (x y : A),
    DialgebraRing.vdash x (r • y) = r • DialgebraRing.vdash x y
attribute [simp] DialgebraModule.smul_dashv DialgebraModule.dashv_smul
  DialgebraModule.smul_vdash DialgebraModule.vdash_smul

namespace DialgebraModule
variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]
/-- The left product `dashv` packaged as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def dashvMap : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R DialgebraRing.dashv DialgebraRing.add_dashv DialgebraModule.smul_dashv
    DialgebraRing.dashv_add DialgebraModule.dashv_smul

@[simp, grind =] theorem dashvMap_apply (x y : A) :
    dashvMap R A x y = DialgebraRing.dashv x y := rfl

/-- The right product `vdash` packaged as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def vdashMap : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R DialgebraRing.vdash DialgebraRing.add_vdash DialgebraModule.smul_vdash
    DialgebraRing.vdash_add DialgebraModule.vdash_smul

@[simp, grind =] theorem vdashMap_apply (x y : A) :
    vdashMap R A x y = DialgebraRing.vdash x y := rfl
end DialgebraModule

open DialgebraModule in
/-- Componentwise `R`-dialgebra module structure on `A × B`. -/
instance Prod.instDialgebraModule {R A B : Type*} [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] : DialgebraModule R (A × B) where
  smul_dashv _ _ _ := Prod.ext (smul_dashv _ _ _) (smul_dashv _ _ _)
  dashv_smul _ _ _ := Prod.ext (dashv_smul _ _ _) (dashv_smul _ _ _)
  smul_vdash _ _ _ := Prod.ext (smul_vdash _ _ _) (smul_vdash _ _ _)
  vdash_smul _ _ _ := Prod.ext (vdash_smul _ _ _) (vdash_smul _ _ _)

/-- Type synonym equipping `A` with the trivial zero dialgebra products `x ⊣ y = x ⊢ y = 0`. -/
def NullDialgebra (A : Type v) : Type v := A
namespace NullDialgebra
/-- Wraps an element of `A` into `NullDialgebra A`. -/
def of {A : Type v} (x : A) : NullDialgebra A := x

/-- Extracts the underlying element of `A` from `NullDialgebra A`. -/
def toInner {A : Type v} (x : NullDialgebra A) : A := x

@[simp] theorem toInner_of {A : Type v} (x : A) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {A : Type v} (x : NullDialgebra A) : of (toInner x) = x := rfl

/-- `Nontrivial` instance on `NullDialgebra A`. -/
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (NullDialgebra A) :=
  ‹Nontrivial A›

/-- The null dialgebra ring structure on `NullDialgebra A`. -/
instance instDialgebraRing {A : Type v} [AddCommGroup A] : DialgebraRing (NullDialgebra A) :=
  { toAddCommGroup := inferInstanceAs (AddCommGroup A), dashv := fun _ _ ↦ (0 : A),
    vdash := fun _ _ ↦ (0 : A), add_dashv := fun _ _ _ ↦ (add_zero (0 : A)).symm,
    dashv_add := fun _ _ _ ↦ (add_zero (0 : A)).symm,
    add_vdash := fun _ _ _ ↦ (add_zero (0 : A)).symm,
    vdash_add := fun _ _ _ ↦ (add_zero (0 : A)).symm }

@[simp, grind =] theorem dashv_eq_zero {A : Type v} [AddCommGroup A] (x y : NullDialgebra A) :
    DialgebraRing.dashv x y = 0 := rfl

@[simp, grind =] theorem vdash_eq_zero {A : Type v} [AddCommGroup A] (x y : NullDialgebra A) :
    DialgebraRing.vdash x y = 0 := rfl

/-- The `R`-dialgebra module structure on `NullDialgebra A`. -/
instance instDialgebraModule {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A]
    [Module R A] : DialgebraModule R (NullDialgebra A) :=
  { toModule := inferInstanceAs (Module R A),
    smul_dashv := fun r _ _ ↦ (smul_zero r : r • (0 : A) = 0).symm,
    dashv_smul := fun r _ _ ↦ (smul_zero r : r • (0 : A) = 0).symm,
    smul_vdash := fun r _ _ ↦ (smul_zero r : r • (0 : A) = 0).symm,
    vdash_smul := fun r _ _ ↦ (smul_zero r : r • (0 : A) = 0).symm }
end NullDialgebra

/-! ### 2. Dialgebra homomorphisms, equivalences, automorphism group, and derivations -/

/-- An `R`-linear homomorphism of dialgebras preserving both `dashv` and `vdash`. -/
structure DialgebraHom (R : Type u) (A : Type v) (B : Type w) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] extends A →ₗ[R] B where
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ x y : A,
    toFun (DialgebraRing.dashv x y) = DialgebraRing.dashv (toFun x) (toFun y)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ x y : A,
    toFun (DialgebraRing.vdash x y) = DialgebraRing.vdash (toFun x) (toFun y)

namespace DialgebraHom
variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
variable [DialgebraRing C] [DialgebraModule R C]
attribute [coe] DialgebraHom.toLinearMap
/-- Coercion from `DialgebraHom` to `A →ₗ[R] B`. -/
instance instCoeToLinearMap : CoeOut (DialgebraHom R A B) (A →ₗ[R] B) := ⟨toLinearMap⟩

/-- `FunLike` instance on `DialgebraHom`. -/
instance instFunLike : FunLike (DialgebraHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `DialgebraHom`. -/
instance instLinearMapClass : LinearMapClass (DialgebraHom R A B) R A B where
  map_add f x y := f.toLinearMap.map_add x y; map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp, norm_cast] theorem coe_toLinearMap (f : DialgebraHom R A B) :
    ⇑(f : A →ₗ[R] B) = f := rfl

@[simp, grind =] theorem map_dashv (f : DialgebraHom R A B) (x y : A) :
    f (DialgebraRing.dashv x y) = DialgebraRing.dashv (f x) (f y) := f.map_dashv' x y

@[simp, grind =] theorem map_vdash (f : DialgebraHom R A B) (x y : A) :
    f (DialgebraRing.vdash x y) = DialgebraRing.vdash (f x) (f y) := f.map_vdash' x y

@[ext] theorem ext {f g : DialgebraHom R A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The identity dialgebra homomorphism on `A`. -/
def id : DialgebraHom R A A := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem id_apply (x : A) : (id : DialgebraHom R A A) x = x := rfl

/-- Composition of dialgebra homomorphisms. -/
def comp (f : DialgebraHom R B C) (g : DialgebraHom R A B) : DialgebraHom R A C :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp] theorem comp_apply (f : DialgebraHom R B C) (g : DialgebraHom R A B) (x : A) :
    f.comp g x = f (g x) := rfl

@[simp] theorem comp_id (f : DialgebraHom R A B) : f.comp id = f := rfl

@[simp] theorem id_comp (f : DialgebraHom R A B) : id.comp f = f := rfl
end DialgebraHom

/-- An `R`-linear equivalence of dialgebras preserving both `dashv` and `vdash`. -/
structure DialgebraEquiv (R : Type u) (A : Type v) (B : Type w) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B] extends A ≃ₗ[R] B where
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ x y : A,
    toFun (DialgebraRing.dashv x y) = DialgebraRing.dashv (toFun x) (toFun y)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ x y : A,
    toFun (DialgebraRing.vdash x y) = DialgebraRing.vdash (toFun x) (toFun y)

namespace DialgebraEquiv
variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
variable [DialgebraRing C] [DialgebraModule R C]
/-- Reinterprets a `DialgebraEquiv` as a `DialgebraHom`. -/
def toDialgebraHom (e : DialgebraEquiv R A B) : DialgebraHom R A B :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_dashv', e.map_vdash'⟩
attribute [coe] DialgebraEquiv.toLinearEquiv
/-- Coercion from `DialgebraEquiv` to `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (DialgebraEquiv R A B) (A ≃ₗ[R] B) := ⟨toLinearEquiv⟩

/-- `EquivLike` instance on `DialgebraEquiv`. -/
instance instEquivLike : EquivLike (DialgebraEquiv R A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `DialgebraEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (DialgebraEquiv R A B) R A B where
  map_add e x y := e.toLinearEquiv.map_add x y; map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp, norm_cast] theorem coe_toLinearEquiv (e : DialgebraEquiv R A B) :
    ⇑(e : A ≃ₗ[R] B) = e := rfl

@[simp] theorem coe_toDialgebraHom (e : DialgebraEquiv R A B) : ⇑e.toDialgebraHom = e := rfl

@[simp, grind =] theorem map_dashv (e : DialgebraEquiv R A B) (x y : A) :
    e (DialgebraRing.dashv x y) = DialgebraRing.dashv (e x) (e y) := e.map_dashv' x y

@[simp, grind =] theorem map_vdash (e : DialgebraEquiv R A B) (x y : A) :
    e (DialgebraRing.vdash x y) = DialgebraRing.vdash (e x) (e y) := e.map_vdash' x y

@[ext] theorem ext {e₁ e₂ : DialgebraEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity dialgebra equivalence on `A`. -/
def refl : DialgebraEquiv R A A := ⟨LinearEquiv.refl R A, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem refl_apply (x : A) : (refl : DialgebraEquiv R A A) x = x := rfl

/-- Inverse of a dialgebra equivalence. -/
@[symm] def symm (e : DialgebraEquiv R A B) : DialgebraEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_dashv' x y := e.toLinearEquiv.injective <| by
    have ha (z : B) : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    change e (e.toLinearEquiv.symm (DialgebraRing.dashv x y)) =
      e (DialgebraRing.dashv (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [ha, map_dashv, ha, ha]
  map_vdash' x y := e.toLinearEquiv.injective <| by
    have ha (z : B) : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    change e (e.toLinearEquiv.symm (DialgebraRing.vdash x y)) =
      e (DialgebraRing.vdash (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [ha, map_vdash, ha, ha]

@[simp] theorem symm_apply_apply (e : DialgebraEquiv R A B) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : DialgebraEquiv R A B) (x : B) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x

/-- Composition of dialgebra equivalences. -/
@[trans] def trans (e₁ : DialgebraEquiv R A B) (e₂ : DialgebraEquiv R B C) :
    DialgebraEquiv R A C :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : DialgebraEquiv R A B) (e₂ : DialgebraEquiv R B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl
end DialgebraEquiv

/-- The automorphism type of an `R`-dialgebra `A`. -/
abbrev DialgebraAut (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] := DialgebraEquiv R A A
namespace DialgebraAut
variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]
/-- The automorphism group of a dialgebra under composition `φ * ψ = ψ.trans φ`. -/
instance instGroup : Group (DialgebraAut R A) where
  mul φ ψ := ψ.trans φ; mul_assoc _ _ _ := rfl; one := DialgebraEquiv.refl
  one_mul _ := DialgebraEquiv.ext fun _ ↦ rfl; mul_one _ := DialgebraEquiv.ext fun _ ↦ rfl
  inv := DialgebraEquiv.symm; inv_mul_cancel φ := DialgebraEquiv.ext φ.symm_apply_apply

@[simp, grind =] theorem one_apply (x : A) : (1 : DialgebraEquiv R A A) x = x := rfl

@[simp, grind =] theorem mul_apply (φ ψ : DialgebraEquiv R A A) (x : A) :
    (φ * ψ) x = φ (ψ x) := rfl

@[simp, grind =] theorem inv_apply (φ : DialgebraEquiv R A A) (x : A) :
    (φ⁻¹) x = φ.symm x := rfl
end DialgebraAut

/-- An `R`-linear derivation on a dialgebra `A`, satisfying the Leibniz rule for `dashv` and
`vdash`. -/
structure DialgebraDerivation (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] extends A →ₗ[R] A where
  /-- Leibniz rule for `dashv`. -/
  map_dashv' : ∀ x y : A,
    toFun (DialgebraRing.dashv x y) =
      DialgebraRing.dashv (toFun x) y + DialgebraRing.dashv x (toFun y)
  /-- Leibniz rule for `vdash`. -/
  map_vdash' : ∀ x y : A,
    toFun (DialgebraRing.vdash x y) =
      DialgebraRing.vdash (toFun x) y + DialgebraRing.vdash x (toFun y)

namespace DialgebraDerivation
variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]
attribute [coe] DialgebraDerivation.toLinearMap
/-- Coercion from `DialgebraDerivation` to `A →ₗ[R] A`. -/
instance instCoeToLinearMap : CoeOut (DialgebraDerivation R A) (A →ₗ[R] A) := ⟨toLinearMap⟩

/-- `FunLike` instance on `DialgebraDerivation`. -/
instance instFunLike : FunLike (DialgebraDerivation R A) A A where
  coe d := d.toFun
  coe_injective d₁ d₂ h := by cases d₁; cases d₂; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `DialgebraDerivation`. -/
instance instLinearMapClass : LinearMapClass (DialgebraDerivation R A) R A A where
  map_add d x y := d.toLinearMap.map_add x y; map_smulₛₗ d r x := d.toLinearMap.map_smul r x

@[simp, norm_cast] theorem coe_toLinearMap (d : DialgebraDerivation R A) :
    ⇑(d : A →ₗ[R] A) = d := rfl

@[simp, grind =] theorem map_dashv (d : DialgebraDerivation R A) (x y : A) :
    d (DialgebraRing.dashv x y) = DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y) :=
  d.map_dashv' x y

@[simp, grind =] theorem map_vdash (d : DialgebraDerivation R A) (x y : A) :
    d (DialgebraRing.vdash x y) = DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y) :=
  d.map_vdash' x y

@[ext] theorem ext {d₁ d₂ : DialgebraDerivation R A} (h : ∀ x, d₁ x = d₂ x) :
    d₁ = d₂ := DFunLike.ext d₁ d₂ h

/-- Injectivity of `DialgebraDerivation.toLinearMap`. -/
theorem toLinearMap_injective : Function.Injective (toLinearMap : DialgebraDerivation R A → _) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Zero derivation. -/
instance instZero : Zero (DialgebraDerivation R A) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

/-- Sum of two dialgebra derivations. -/
instance instAdd : Add (DialgebraDerivation R A) :=
  ⟨fun d₁ d₂ ↦ ⟨d₁.toLinearMap + d₂.toLinearMap,
    fun x y ↦ by simp only [LinearMap.toFun_eq_coe, LinearMap.add_apply, coe_toLinearMap,
      d₁.map_dashv, d₂.map_dashv, DialgebraRing.add_dashv, DialgebraRing.dashv_add]; abel,
    fun x y ↦ by simp only [LinearMap.toFun_eq_coe, LinearMap.add_apply, coe_toLinearMap,
      d₁.map_vdash, d₂.map_vdash, DialgebraRing.add_vdash, DialgebraRing.vdash_add]; abel⟩⟩

/-- Negation of a dialgebra derivation. -/
instance instNeg : Neg (DialgebraDerivation R A) := ⟨fun d ↦ ⟨-d.toLinearMap,
  fun x y ↦ by change -d _ = _; rw [d.map_dashv]; simp; abel,
  fun x y ↦ by change -d _ = _; rw [d.map_vdash]; simp; abel⟩⟩

/-- Difference of two dialgebra derivations. -/
instance instSub : Sub (DialgebraDerivation R A) := ⟨fun d₁ d₂ ↦ d₁ + -d₂⟩

/-- Natural scalar multiple of a dialgebra derivation. -/
instance instSMulNat : SMul ℕ (DialgebraDerivation R A) := ⟨fun n d ↦ ⟨n • d.toLinearMap,
  fun x y ↦ by
    dsimp only [LinearMap.toFun_eq_coe, LinearMap.smul_apply, coe_toLinearMap]
    induction n with | zero => simp | succ _ ih =>
      rw [succ_nsmul, ih, d.map_dashv, succ_nsmul, succ_nsmul,
        DialgebraRing.add_dashv, DialgebraRing.dashv_add]; abel,
  fun x y ↦ by
    dsimp only [LinearMap.toFun_eq_coe, LinearMap.smul_apply, coe_toLinearMap]
    induction n with | zero => simp | succ _ ih =>
      rw [succ_nsmul, ih, d.map_vdash, succ_nsmul, succ_nsmul,
        DialgebraRing.add_vdash, DialgebraRing.vdash_add]; abel⟩⟩

/-- Integer scalar multiple of a dialgebra derivation. -/
instance instSMulInt : SMul ℤ (DialgebraDerivation R A) := ⟨fun z d ↦ ⟨z • d.toLinearMap,
  fun x y ↦ by change z • d _ = _; rw [d.map_dashv]; simp [smul_add],
  fun x y ↦ by change z • d _ = _; rw [d.map_vdash]; simp [smul_add]⟩⟩

/-- `AddCommGroup` structure on `DialgebraDerivation R A`. -/
instance instAddCommGroup : AddCommGroup (DialgebraDerivation R A) :=
  toLinearMap_injective.addCommGroup toLinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ (sub_eq_add_neg _ _).symm) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-scalar action on `DialgebraDerivation R A`. -/
instance instSMul : SMul R (DialgebraDerivation R A) := ⟨fun r d ↦ ⟨r • d.toLinearMap,
  fun x y ↦ by change r • d _ = _; rw [d.map_dashv]; simp [smul_add],
  fun x y ↦ by change r • d _ = _; rw [d.map_vdash]; simp [smul_add]⟩⟩

/-- `Module R` structure on `DialgebraDerivation R A`. -/
instance instModule : Module R (DialgebraDerivation R A) := toLinearMap_injective.module R
  ({ toFun := toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    DialgebraDerivation R A →+ (A →ₗ[R] A)) (fun _ _ ↦ rfl)

@[simp] theorem zero_apply (x : A) : (0 : DialgebraDerivation R A) x = 0 := rfl

@[simp] theorem add_apply (d₁ d₂ : DialgebraDerivation R A) (x : A) :
    (d₁ + d₂) x = d₁ x + d₂ x := rfl

@[simp] theorem smul_apply (r : R) (d : DialgebraDerivation R A) (x : A) :
    (r • d) x = r • d x := rfl

/-- The injective `R`-linear embedding `DialgebraDerivation R A →ₗ[R] Module.End R A`. -/
def toLinearMapHom : DialgebraDerivation R A →ₗ[R] Module.End R A where
  toFun := toLinearMap; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toLinearMapHom_apply (d : DialgebraDerivation R A) :
    toLinearMapHom d = (d : A →ₗ[R] A) := rfl

/-- `DialgebraDerivation.toLinearMapHom` is injective. -/
theorem toLinearMapHom_injective : Function.Injective (toLinearMapHom (R := R) (A := A)) :=
  toLinearMap_injective
end DialgebraDerivation

/-! ### 3. Dialgebra subalgebras, ideals, and quotient dialgebras -/

namespace Submodule
variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [DialgebraRing A]
  [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
/-- Predicate asserting that an `R`-submodule `S` is a dialgebra subalgebra of `A`. -/
class IsDialgebraSubalgebra (S : Submodule R A) : Prop where
  /-- Closure under `dashv`. -/
  dashv_mem' : ∀ {x y : A}, x ∈ S → y ∈ S → DialgebraRing.dashv x y ∈ S
  /-- Closure under `vdash`. -/
  vdash_mem' : ∀ {x y : A}, x ∈ S → y ∈ S → DialgebraRing.vdash x y ∈ S

/-- Closure of a dialgebra subalgebra under `dashv`. -/
theorem IsDialgebraSubalgebra.dashv_mem {S : Submodule R A} [S.IsDialgebraSubalgebra]
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : DialgebraRing.dashv x y ∈ S := dashv_mem' hx hy

/-- Closure of a dialgebra subalgebra under `vdash`. -/
theorem IsDialgebraSubalgebra.vdash_mem {S : Submodule R A} [S.IsDialgebraSubalgebra]
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) : DialgebraRing.vdash x y ∈ S := vdash_mem' hx hy

/-- Predicate asserting that an `R`-submodule `I` is a two-sided dialgebra ideal of `A`. -/
class IsDialgebraIdeal (I : Submodule R A) : Prop where
  /-- Left absorption under `dashv`. -/
  dashv_mem_left' : ∀ {x y : A}, x ∈ I → DialgebraRing.dashv x y ∈ I
  /-- Right absorption under `dashv`. -/
  dashv_mem_right' : ∀ {x y : A}, y ∈ I → DialgebraRing.dashv x y ∈ I
  /-- Left absorption under `vdash`. -/
  vdash_mem_left' : ∀ {x y : A}, x ∈ I → DialgebraRing.vdash x y ∈ I
  /-- Right absorption under `vdash`. -/
  vdash_mem_right' : ∀ {x y : A}, y ∈ I → DialgebraRing.vdash x y ∈ I

/-- Left absorption under `dashv`. -/
theorem IsDialgebraIdeal.dashv_mem_left {I : Submodule R A} [I.IsDialgebraIdeal]
    {x : A} (y : A) (hx : x ∈ I) : DialgebraRing.dashv x y ∈ I := dashv_mem_left' hx

/-- Right absorption under `dashv`. -/
theorem IsDialgebraIdeal.dashv_mem_right {I : Submodule R A} [I.IsDialgebraIdeal]
    (x : A) {y : A} (hy : y ∈ I) : DialgebraRing.dashv x y ∈ I := dashv_mem_right' hy

/-- Left absorption under `vdash`. -/
theorem IsDialgebraIdeal.vdash_mem_left {I : Submodule R A} [I.IsDialgebraIdeal]
    {x : A} (y : A) (hx : x ∈ I) : DialgebraRing.vdash x y ∈ I := vdash_mem_left' hx

/-- Right absorption under `vdash`. -/
theorem IsDialgebraIdeal.vdash_mem_right {I : Submodule R A} [I.IsDialgebraIdeal]
    (x : A) {y : A} (hy : y ∈ I) : DialgebraRing.vdash x y ∈ I := vdash_mem_right' hy

/-- Every dialgebra ideal is a dialgebra subalgebra. -/
instance (priority := 100) IsDialgebraIdeal.toIsDialgebraSubalgebra (I : Submodule R A)
    [I.IsDialgebraIdeal] : I.IsDialgebraSubalgebra where
  dashv_mem' hx _ := IsDialgebraIdeal.dashv_mem_left _ hx
  vdash_mem' hx _ := IsDialgebraIdeal.vdash_mem_left _ hx

/-- `⊤` is a dialgebra ideal. -/
instance top_isDialgebraIdeal : (⊤ : Submodule R A).IsDialgebraIdeal where
  dashv_mem_left' _ := mem_top; dashv_mem_right' _ := mem_top
  vdash_mem_left' _ := mem_top; vdash_mem_right' _ := mem_top

/-- Transport of a dialgebra ideal along a `DialgebraEquiv`. -/
theorem IsDialgebraIdeal.map_equiv {I : Submodule R A} [I.IsDialgebraIdeal]
    (e : DialgebraEquiv R A B) : (I.map (e : A →ₗ[R] B)).IsDialgebraIdeal where
  dashv_mem_left' {_ y} := by
    rintro ⟨a, ha, rfl⟩
    obtain ⟨b, rfl⟩ := e.surjective y; exact ⟨_, dashv_mem_left b ha, e.map_dashv a b⟩
  dashv_mem_right' {x _} := by
    rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective x; exact ⟨_, dashv_mem_right a hb, e.map_dashv a b⟩
  vdash_mem_left' {_ y} := by
    rintro ⟨a, ha, rfl⟩
    obtain ⟨b, rfl⟩ := e.surjective y; exact ⟨_, vdash_mem_left b ha, e.map_vdash a b⟩
  vdash_mem_right' {x _} := by
    rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective x; exact ⟨_, vdash_mem_right a hb, e.map_vdash a b⟩
variable (I : Submodule R A)
/-- Auxiliary descent of an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A` to `A ⧸ I`. -/
def Quotient.liftBilin (f : A →ₗ[R] A →ₗ[R] A) (hfL : ∀ x y, x ∈ I → f x y ∈ I)
    (hfR : ∀ x y, y ∈ I → f x y ∈ I) : (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  I.liftQ
    { toFun := fun x ↦ I.liftQ (I.mkQ.comp (f x)) fun y hy ↦ by
        simp [Submodule.Quotient.mk_eq_zero, hfR x y hy]
      map_add' _ _ := LinearMap.ext fun q ↦ by obtain ⟨_, rfl⟩ := I.mkQ_surjective q; simp
      map_smul' _ _ := LinearMap.ext fun q ↦ by obtain ⟨_, rfl⟩ := I.mkQ_surjective q; simp }
    fun x hx ↦ LinearMap.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := I.mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero I).mpr (hfL x y hx)
variable [I.IsDialgebraIdeal]
/-- Quotient dialgebra ring structure on `A ⧸ I` for a two-sided dialgebra ideal `I`. -/
instance Quotient.instDialgebraRing : DialgebraRing (A ⧸ I) where
  dashv x y := Quotient.liftBilin I (DialgebraModule.dashvMap R A)
    (fun _ y hx ↦ IsDialgebraIdeal.dashv_mem_left y hx)
    (fun x _ hy ↦ IsDialgebraIdeal.dashv_mem_right x hy) x y
  vdash x y := Quotient.liftBilin I (DialgebraModule.vdashMap R A)
    (fun _ y hx ↦ IsDialgebraIdeal.vdash_mem_left y hx)
    (fun x _ hy ↦ IsDialgebraIdeal.vdash_mem_right x hy) x y
  add_dashv _ _ _ := by simp only [map_add, LinearMap.add_apply]
  dashv_add _ _ _ := by simp only [map_add]
  add_vdash _ _ _ := by simp only [map_add, LinearMap.add_apply]
  vdash_add _ _ _ := by simp only [map_add]

/-- Quotient dialgebra module structure on `A ⧸ I` for a two-sided dialgebra ideal `I`. -/
instance Quotient.instDialgebraModule : DialgebraModule R (A ⧸ I) where
  smul_dashv _ _ _ := by simp only [DialgebraRing.dashv, map_smul, LinearMap.smul_apply]
  dashv_smul _ _ _ := by simp only [DialgebraRing.dashv, map_smul]
  smul_vdash _ _ _ := by simp only [DialgebraRing.vdash, map_smul, LinearMap.smul_apply]
  vdash_smul _ _ _ := by simp only [DialgebraRing.vdash, map_smul]

@[grind =] theorem Quotient.mk_dashv (x y : A) :
    DialgebraRing.dashv (I.mkQ x) (I.mkQ y) = I.mkQ (DialgebraRing.dashv x y) := rfl

@[grind =] theorem Quotient.mk_vdash (x y : A) :
    DialgebraRing.vdash (I.mkQ x) (I.mkQ y) = I.mkQ (DialgebraRing.vdash x y) := rfl

/-- The canonical quotient projection `A → A ⧸ I` bundled as a `DialgebraHom`. -/
def dialgebraMkQ : DialgebraHom R A (A ⧸ I) where
  toLinearMap := I.mkQ; map_dashv' _ _ := rfl; map_vdash' _ _ := rfl

@[simp, grind =] theorem dialgebraMkQ_apply (x : A) : dialgebraMkQ I x = I.mkQ x := rfl
end Submodule

/-! ### 4. Annihilator, lower power series, nilpotency, and splitting -/

namespace DialgebraModule
section Annihilator
variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]
/-- Two-sided annihilator of a dialgebra: elements annihilating all left/right products. -/
def annihilator : Submodule R A where
  carrier := {x : A | ∀ y : A, DialgebraRing.dashv x y = 0 ∧ DialgebraRing.dashv y x = 0 ∧
    DialgebraRing.vdash x y = 0 ∧ DialgebraRing.vdash y x = 0}
  add_mem' {a b} ha hb y := ⟨by rw [DialgebraRing.add_dashv, (ha y).1, (hb y).1, add_zero],
    by rw [DialgebraRing.dashv_add, (ha y).2.1, (hb y).2.1, add_zero],
    by rw [DialgebraRing.add_vdash, (ha y).2.2.1, (hb y).2.2.1, add_zero],
    by rw [DialgebraRing.vdash_add, (ha y).2.2.2, (hb y).2.2.2, add_zero]⟩
  zero_mem' y := ⟨DialgebraRing.zero_dashv y, DialgebraRing.dashv_zero y,
    DialgebraRing.zero_vdash y, DialgebraRing.vdash_zero y⟩
  smul_mem' r {x} hx y := ⟨by rw [smul_dashv, (hx y).1, smul_zero],
    by rw [dashv_smul, (hx y).2.1, smul_zero], by rw [smul_vdash, (hx y).2.2.1, smul_zero],
    by rw [vdash_smul, (hx y).2.2.2, smul_zero]⟩

theorem annihilator_def : (annihilator R A : Set A) = {x : A | ∀ y : A,
    DialgebraRing.dashv x y = 0 ∧ DialgebraRing.dashv y x = 0 ∧
      DialgebraRing.vdash x y = 0 ∧ DialgebraRing.vdash y x = 0} := rfl
variable {R A}
@[simp, grind =] theorem mem_annihilator_iff {x : A} : x ∈ annihilator R A ↔ ∀ y : A,
    DialgebraRing.dashv x y = 0 ∧ DialgebraRing.dashv y x = 0 ∧
      DialgebraRing.vdash x y = 0 ∧ DialgebraRing.vdash y x = 0 := Iff.rfl

/-- The two-sided annihilator is a dialgebra ideal. -/
instance annihilator_isDialgebraIdeal : (annihilator R A).IsDialgebraIdeal where
  dashv_mem_left' {x y} hx := by rw [(mem_annihilator_iff.mp hx y).1]; exact zero_mem _
  dashv_mem_right' {x y} hy := by rw [(mem_annihilator_iff.mp hy x).2.1]; exact zero_mem _
  vdash_mem_left' {x y} hx := by rw [(mem_annihilator_iff.mp hx y).2.2.1]; exact zero_mem _
  vdash_mem_right' {x y} hy := by rw [(mem_annihilator_iff.mp hy x).2.2.2]; exact zero_mem _

/-- A dialgebra equivalence preserves membership in `annihilator`. -/
theorem mem_annihilator_equiv_iff {B : Type w} [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) (x : A) : e x ∈ annihilator R B ↔ x ∈ annihilator R A := by
  simp only [mem_annihilator_iff]; refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h (e y)
    refine ⟨e.injective ?_, e.injective ?_, e.injective ?_, e.injective ?_⟩ <;> simp [hy]
  · obtain ⟨y, rfl⟩ := e.surjective y
    have hy := h y; simp [← e.map_dashv, ← e.map_vdash, hy]

/-- Transport of `annihilator` along a `DialgebraEquiv`. -/
theorem annihilator_equiv_map {B : Type w} [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) : (annihilator R A).map (e : A →ₗ[R] B) = annihilator R B := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp only [Submodule.mem_map,
    DialgebraEquiv.coe_toLinearEquiv]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (mem_annihilator_equiv_iff e a).mpr ha,
    fun h ↦ ⟨x, (mem_annihilator_equiv_iff e x).mp h, rfl⟩⟩
end Annihilator

section SubmoduleMul
variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [DialgebraRing A]
  [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
/-- The `R`-submodule spanned by `{u ⊣ v | u ∈ U, v ∈ V}`. -/
def submoduleMulDashv (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = DialgebraRing.dashv u v}

/-- The `R`-submodule spanned by `{u ⊢ v | u ∈ U, v ∈ V}`. -/
def submoduleMulVdash (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = DialgebraRing.vdash u v}

theorem submoduleMulDashv_def (U V : Submodule R A) : submoduleMulDashv U V =
    Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = DialgebraRing.dashv u v} := rfl

theorem submoduleMulVdash_def (U V : Submodule R A) : submoduleMulVdash U V =
    Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = DialgebraRing.vdash u v} := rfl

theorem dashv_mem_submoduleMulDashv {U V : Submodule R A} {u v : A} (hu : u ∈ U)
    (hv : v ∈ V) : DialgebraRing.dashv u v ∈ submoduleMulDashv U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem vdash_mem_submoduleMulVdash {U V : Submodule R A} {u v : A} (hu : u ∈ U)
    (hv : v ∈ V) : DialgebraRing.vdash u v ∈ submoduleMulVdash U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem submoduleMulDashv_le_iff {U V W : Submodule R A} :
    submoduleMulDashv U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, DialgebraRing.dashv u v ∈ W := by
  rw [submoduleMulDashv_def, Submodule.span_le]
  exact ⟨fun h u hu v hv ↦ h ⟨u, hu, v, hv, rfl⟩,
    fun h _ ⟨u, hu, v, hv, hw⟩ ↦ hw ▸ h u hu v hv⟩

theorem submoduleMulVdash_le_iff {U V W : Submodule R A} :
    submoduleMulVdash U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, DialgebraRing.vdash u v ∈ W := by
  rw [submoduleMulVdash_def, Submodule.span_le]
  exact ⟨fun h u hu v hv ↦ h ⟨u, hu, v, hv, rfl⟩,
    fun h _ ⟨u, hu, v, hv, hw⟩ ↦ hw ▸ h u hu v hv⟩

@[gcongr, mono] theorem submoduleMulDashv_mono {U₁ U₂ V₁ V₂ : Submodule R A}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    submoduleMulDashv U₁ V₁ ≤ submoduleMulDashv U₂ V₂ :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hz⟩ ↦ ⟨u, hU hu, v, hV hv, hz⟩

@[gcongr, mono] theorem submoduleMulVdash_mono {U₁ U₂ V₁ V₂ : Submodule R A}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    submoduleMulVdash U₁ V₁ ≤ submoduleMulVdash U₂ V₂ :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hz⟩ ↦ ⟨u, hU hu, v, hV hv, hz⟩

private lemma map_span_binop (f : A →ₗ[R] B) (opA : A → A → A) (opB : B → B → B)
    (hop : ∀ x y, f (opA x y) = opB (f x) (f y)) (U V : Submodule R A) :
    (Submodule.span R {z : A | ∃ u ∈ U, ∃ v ∈ V, z = opA u v}).map f =
      Submodule.span R {z : B | ∃ u ∈ U.map f, ∃ v ∈ V.map f, z = opB u v} := by
  rw [Submodule.map_span]; congr 1; ext w; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hu, _, Submodule.mem_map_of_mem hv, hop u v⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, v, hv, rfl⟩, hop u v⟩

/-- A `DialgebraHom` intertwines `submoduleMulDashv` under `Submodule.map`. -/
theorem submoduleMulDashv_hom_map (f : DialgebraHom R A B) (U V : Submodule R A) :
    (submoduleMulDashv U V).map (f : A →ₗ[R] B) =
      submoduleMulDashv (U.map (f : A →ₗ[R] B)) (V.map (f : A →ₗ[R] B)) :=
  map_span_binop (f : A →ₗ[R] B) DialgebraRing.dashv DialgebraRing.dashv f.map_dashv U V

/-- A `DialgebraHom` intertwines `submoduleMulVdash` under `Submodule.map`. -/
theorem submoduleMulVdash_hom_map (f : DialgebraHom R A B) (U V : Submodule R A) :
    (submoduleMulVdash U V).map (f : A →ₗ[R] B) =
      submoduleMulVdash (U.map (f : A →ₗ[R] B)) (V.map (f : A →ₗ[R] B)) :=
  map_span_binop (f : A →ₗ[R] B) DialgebraRing.vdash DialgebraRing.vdash f.map_vdash U V

/-- A `DialgebraEquiv` intertwines `submoduleMulDashv`. -/
theorem submoduleMulDashv_equiv_map (e : DialgebraEquiv R A B) (U V : Submodule R A) :
    (submoduleMulDashv U V).map (e : A →ₗ[R] B) =
      submoduleMulDashv (U.map (e : A →ₗ[R] B)) (V.map (e : A →ₗ[R] B)) :=
  submoduleMulDashv_hom_map e.toDialgebraHom U V

/-- A `DialgebraEquiv` intertwines `submoduleMulVdash`. -/
theorem submoduleMulVdash_equiv_map (e : DialgebraEquiv R A B) (U V : Submodule R A) :
    (submoduleMulVdash U V).map (e : A →ₗ[R] B) =
      submoduleMulVdash (U.map (e : A →ₗ[R] B)) (V.map (e : A →ₗ[R] B)) :=
  submoduleMulVdash_hom_map e.toDialgebraHom U V
end SubmoduleMul

section LowerPower
variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]
/-- The lower power series of a dialgebra `A`: `A^0 = A^1 = ⊤`, and for `n ≥ 2`,
`A^n = ⨆ i ∈ Finset.Icc 1 (n - 1), (A^i ⊣ A^{n - i}) ⊔ (A^i ⊢ A^{n - i})`. -/
def power : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => ⨆ i ∈ Finset.Icc 1 (k + 1),
      submoduleMulDashv (power i) (power (k + 2 - i)) ⊔
        submoduleMulVdash (power i) (power (k + 2 - i))
termination_by n => n
decreasing_by all_goals (simp only [Finset.mem_Icc] at *; omega)

@[simp, grind =] theorem power_zero : power R A 0 = ⊤ := by rw [power]

@[simp, grind =] theorem power_one : power R A 1 = ⊤ := by rw [power]

theorem power_add_two (k : ℕ) : power R A (k + 2) = ⨆ i ∈ Finset.Icc 1 (k + 1),
    submoduleMulDashv (power R A i) (power R A (k + 2 - i)) ⊔
      submoduleMulVdash (power R A i) (power R A (k + 2 - i)) := by rw [power]

@[simp, grind =] theorem power_two :
    power R A 2 = submoduleMulDashv (⊤ : Submodule R A) ⊤ ⊔ submoduleMulVdash ⊤ ⊤ := by
  rw [power_add_two R A 0]; simp

theorem power_eq_iSup {n : ℕ} (hn : 2 ≤ n) : power R A n = ⨆ i ∈ Finset.Icc 1 (n - 1),
    submoduleMulDashv (power R A i) (power R A (n - i)) ⊔
      submoduleMulVdash (power R A i) (power R A (n - i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact power_add_two R A k

variable {R A} in
theorem dashv_mem_power {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : A} (hx : x ∈ power R A i)
    (hy : y ∈ power R A j) : DialgebraRing.dashv x y ∈ power R A (i + j) := by
  rw [power_eq_iSup R A (by omega)]
  refine Submodule.mem_iSup_of_mem i
    (Submodule.mem_iSup_of_mem (by simp only [Finset.mem_Icc]; omega) ?_)
  rw [Nat.add_sub_cancel_left]; exact Submodule.mem_sup_left (dashv_mem_submoduleMulDashv hx hy)

variable {R A} in
theorem vdash_mem_power {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : A} (hx : x ∈ power R A i)
    (hy : y ∈ power R A j) : DialgebraRing.vdash x y ∈ power R A (i + j) := by
  rw [power_eq_iSup R A (by omega)]
  refine Submodule.mem_iSup_of_mem i
    (Submodule.mem_iSup_of_mem (by simp only [Finset.mem_Icc]; omega) ?_)
  rw [Nat.add_sub_cancel_left]; exact Submodule.mem_sup_right (vdash_mem_submoduleMulVdash hx hy)

/-- One-step inclusion `A^{k + 1} ≤ A^k` for all `k ≥ 1`. -/
theorem power_succ_le (k : ℕ) (hk : 1 ≤ k) : power R A (k + 1) ≤ power R A k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · simp [power_one]
    · rw [power_eq_iSup R A (by omega), power_eq_iSup R A (by omega)]
      refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi1
      · have hs := ih (k + 1) (by omega) (by omega); rw [show k + 2 + 1 - 1 = k + 2 by omega]
        exact le_trans (sup_le (le_sup_of_le_left (submoduleMulDashv_mono le_rfl hs))
          (le_sup_of_le_right (submoduleMulVdash_mono le_rfl hs)))
          (le_iSup_of_le 1 (le_iSup_of_le (by simp) le_rfl))
      · have hs : power R A i ≤ power R A (i - 1) := by
          have h := ih (i - 1) (by omega) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h
        rw [show k + 2 + 1 - i = k + 2 - (i - 1) by omega]
        exact le_trans (sup_le (le_sup_of_le_left (submoduleMulDashv_mono hs le_rfl))
          (le_sup_of_le_right (submoduleMulVdash_mono hs le_rfl)))
          (le_iSup_of_le (i - 1) (le_iSup_of_le (by simp only [Finset.mem_Icc]; omega) le_rfl))

/-- Antitonicity of the lower power series: `m ≤ n` (with `1 ≤ m`) implies `A^n ≤ A^m`. -/
theorem power_antitone {m n : ℕ} (h1 : 1 ≤ m) (hm : m ≤ n) : power R A n ≤ power R A m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (power_succ_le R A (m + d) (by omega)) (ih (by omega))

/-- Every lower power `power R A n` is a two-sided dialgebra ideal. -/
instance power_isDialgebraIdeal (n : ℕ) : (power R A n).IsDialgebraIdeal := by
  rcases n with _ | n
  · rw [power_zero]; exact Submodule.top_isDialgebraIdeal
  · refine ⟨fun hx ↦ power_antitone R A (by omega) (by omega)
        (dashv_mem_power (i := n + 1) (j := 1) (by omega) (by omega) hx (by simp)),
      fun hy ↦ power_antitone R A (by omega) (by omega)
        (dashv_mem_power (i := 1) (j := n + 1) (by omega) (by omega) (by simp) hy),
      fun hx ↦ power_antitone R A (by omega) (by omega)
        (vdash_mem_power (i := n + 1) (j := 1) (by omega) (by omega) hx (by simp)),
      fun hy ↦ power_antitone R A (by omega) (by omega)
        (vdash_mem_power (i := 1) (j := n + 1) (by omega) (by omega) (by simp) hy)⟩
end LowerPower

section LowerPowerMap
variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
  [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]
/-- A surjective `DialgebraHom` maps `power R A n` onto `power R B n`. -/
theorem power_hom_map_of_surjective (f : DialgebraHom R A B) (hf : Function.Surjective f)
    (n : ℕ) : (power R A n).map (f : A →ₗ[R] B) = power R B n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | n <;> try simp [LinearMap.range_eq_top.mpr hf]
    rw [power_add_two R A n, power_add_two R B n, Submodule.map_iSup]
    refine iSup_congr fun i ↦ by
      rw [Submodule.map_iSup]; refine iSup_congr fun hi ↦ ?_; simp only [Finset.mem_Icc] at hi
      rw [Submodule.map_sup, submoduleMulDashv_hom_map, submoduleMulVdash_hom_map,
        ih i (by omega), ih (n + 2 - i) (by omega)]

/-- Transport of `power` along a `DialgebraEquiv`. -/
theorem power_equiv_map (e : DialgebraEquiv R A B) (n : ℕ) :
    (power R A n).map (e : A →ₗ[R] B) = power R B n :=
  power_hom_map_of_surjective e.toDialgebraHom e.surjective n
end LowerPowerMap

section NilpotencyAndSplit
variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]
/-- A dialgebra `A` is *nilpotent* if `power R A t = ⊥` for some `t ≥ 1`. -/
def IsNilpotent : Prop := ∃ t : ℕ, 1 ≤ t ∧ power R A t = ⊥

theorem isNilpotent_def : IsNilpotent R A = (∃ t : ℕ, 1 ≤ t ∧ power R A t = ⊥) := rfl

@[simp, grind =] theorem isNilpotent_iff :
    IsNilpotent R A ↔ ∃ t : ℕ, 1 ≤ t ∧ power R A t = ⊥ := Iff.rfl

/-- Nilpotency index of `A`: least `t ≥ 1` with `A^t = ⊥` (or `0` if not nilpotent). -/
noncomputable def nilpotencyIndex : ℕ := by
  classical exact if h : IsNilpotent R A then Nat.find h else 0

theorem nilpotencyIndex_pos (h : IsNilpotent R A) : 1 ≤ nilpotencyIndex R A := by
  classical rw [nilpotencyIndex]; split_ifs; exact (Nat.find_spec h).1

theorem power_nilpotencyIndex (h : IsNilpotent R A) : power R A (nilpotencyIndex R A) = ⊥ := by
  classical rw [nilpotencyIndex]; split_ifs; exact (Nat.find_spec h).2

/-- For a nontrivial nilpotent dialgebra, `2 ≤ nilpotencyIndex R A`. -/
theorem two_le_nilpotencyIndex_of_nontrivial [Nontrivial A] (h : IsNilpotent R A) :
    2 ≤ nilpotencyIndex R A := by
  have h1 := nilpotencyIndex_pos R A h; by_contra hlt; have hbot := power_nilpotencyIndex R A h
  rw [show nilpotencyIndex R A = 1 by omega, power_one] at hbot; exact top_ne_bot hbot

/-- For a nontrivial nilpotent dialgebra, `A^{t - 1} ≠ ⊥`. -/
theorem power_pred_ne_bot [Nontrivial A] (h : IsNilpotent R A) :
    power R A (nilpotencyIndex R A - 1) ≠ ⊥ := by
  classical have h2 := two_le_nilpotencyIndex_of_nontrivial R A h
  rw [nilpotencyIndex] at h2 ⊢; split_ifs at h2 ⊢
  exact fun hbot ↦ Nat.find_min h (m := Nat.find h - 1) (by omega) ⟨by omega, hbot⟩

/-- In any nilpotent dialgebra, `A^{t - 1}` is contained in the two-sided annihilator. -/
theorem power_pred_le_annihilator (h : IsNilpotent R A) :
    power R A (nilpotencyIndex R A - 1) ≤ annihilator R A := by
  by_cases hnt : Nontrivial A
  · have h2 := two_le_nilpotencyIndex_of_nontrivial R A h; have hbot := power_nilpotencyIndex R A h
    intro x hx y; have hy : y ∈ power R A 1 := by rw [power_one]; exact Submodule.mem_top
    have ha : nilpotencyIndex R A - 1 + 1 = nilpotencyIndex R A := by omega
    have hb : 1 + (nilpotencyIndex R A - 1) = nilpotencyIndex R A := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Submodule.mem_bot R, ← hbot]
    · exact ha ▸ dashv_mem_power (by omega) le_rfl hx hy
    · exact hb ▸ dashv_mem_power le_rfl (by omega) hy hx
    · exact ha ▸ vdash_mem_power (by omega) le_rfl hx hy
    · exact hb ▸ vdash_mem_power le_rfl (by omega) hy hx
  · rw [not_nontrivial_iff_subsingleton] at hnt; intro _ _ _
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Every nontrivial nilpotent dialgebra has a nonzero two-sided annihilator. -/
theorem annihilator_ne_bot_of_isNilpotent [Nontrivial A] (h : IsNilpotent R A) :
    annihilator R A ≠ ⊥ := fun hbot ↦
  power_pred_ne_bot R A h (le_bot_iff.mp (hbot ▸ power_pred_le_annihilator R A h))

/-- Every quotient of a nilpotent dialgebra by a dialgebra ideal is nilpotent. -/
theorem isNilpotent_quotient (I : Submodule R A) [I.IsDialgebraIdeal] (h : IsNilpotent R A) :
    IsNilpotent R (A ⧸ I) :=
  let ⟨t, ht, hb⟩ := h
  ⟨t, ht, (power_hom_map_of_surjective (Submodule.dialgebraMkQ I)
    I.mkQ_surjective t).symm.trans (by simp [hb])⟩

/-- Nilpotency transfers across dialgebra equivalences. -/
theorem isNilpotent_iff_of_equiv {B : Type w} [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) : IsNilpotent R A ↔ IsNilpotent R B := by
  simp only [isNilpotent_iff]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (power_equiv_map e t).symm.trans (by simp [h])⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (power_equiv_map e.symm t).symm.trans (by simp [h])⟩⟩

/-- A dialgebra `A` is *split* if there exist a dialgebra ideal `S'` and a nonzero element
`e ∈ annihilator R A` with `IsCompl S' (Submodule.span R {e})`. -/
def IsSplit : Prop := ∃ (S' : Submodule R A) (e : A),
  e ≠ 0 ∧ e ∈ annihilator R A ∧ S'.IsDialgebraIdeal ∧ IsCompl S' (Submodule.span R {e})

theorem isSplit_def : IsSplit R A = (∃ (S' : Submodule R A) (e : A),
    e ≠ 0 ∧ e ∈ annihilator R A ∧ S'.IsDialgebraIdeal ∧
      IsCompl S' (Submodule.span R {e})) := rfl

@[simp, grind =] theorem isSplit_iff : IsSplit R A ↔ ∃ (S' : Submodule R A) (e : A),
    e ≠ 0 ∧ e ∈ annihilator R A ∧ S'.IsDialgebraIdeal ∧
      IsCompl S' (Submodule.span R {e}) := Iff.rfl

private lemma isSplit_of_equiv {B : Type w} [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) (h : IsSplit R A) : IsSplit R B := by
  rcases h with ⟨S', x, hx0, hxann, _, hcomp⟩
  refine ⟨S'.map (e : A →ₗ[R] B), e x, fun h0 ↦ hx0 (e.injective (by simpa using h0)),
    (mem_annihilator_equiv_iff e x).mpr hxann, Submodule.IsDialgebraIdeal.map_equiv e, ?_⟩
  have hspan : (Submodule.span R {x}).map (e : A →ₗ[R] B) = Submodule.span R {e x} := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  rw [← hspan, isCompl_iff, disjoint_iff, codisjoint_iff]
  exact ⟨by rw [← Submodule.map_inf (e : A →ₗ[R] B) e.injective, hcomp.disjoint.eq_bot,
      Submodule.map_bot],
    by rw [← Submodule.map_sup, hcomp.codisjoint.eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]⟩

/-- Splitting is invariant under dialgebra equivalences. -/
theorem isSplit_iff_of_equiv {B : Type w} [DialgebraRing B] [DialgebraModule R B]
    (e : DialgebraEquiv R A B) : IsSplit R A ↔ IsSplit R B :=
  ⟨isSplit_of_equiv R A e, isSplit_of_equiv R B (DialgebraEquiv.symm e)⟩
end NilpotencyAndSplit
end DialgebraModule

/-! ### 5. Canonical separation witnesses -/

/-- A 2-dimensional dialgebra over `K` on `Fin 2 → K` with `x ⊣ y = 0` and
`(x ⊢ y) i = x 0 * y i`. -/
def LeftUnitVdash (K : Type u) : Type u := Fin 2 → K
namespace LeftUnitVdash
/-- Wraps `Fin 2 → K` into `LeftUnitVdash K`. -/
def of {K : Type u} (x : Fin 2 → K) : LeftUnitVdash K := x

/-- Extracts `Fin 2 → K` from `LeftUnitVdash K`. -/
def toInner {K : Type u} (x : LeftUnitVdash K) : Fin 2 → K := x

@[simp] theorem toInner_of {K : Type u} (x : Fin 2 → K) : toInner (of x) = x := rfl

@[simp] theorem of_toInner {K : Type u} (x : LeftUnitVdash K) : of (toInner x) = x := rfl

/-- `Nontrivial` instance on `LeftUnitVdash K`. -/
instance instNontrivial {K : Type u} [Nontrivial K] : Nontrivial (LeftUnitVdash K) :=
  inferInstanceAs (Nontrivial (Fin 2 → K))

/-- Dialgebra ring structure on `LeftUnitVdash K`. -/
instance instDialgebraRing {K : Type u} [CommRing K] : DialgebraRing (LeftUnitVdash K) :=
  { toAddCommGroup := inferInstanceAs (AddCommGroup (Fin 2 → K)),
    dashv := fun _ _ ↦ (0 : Fin 2 → K), vdash := fun x y i ↦ toInner x 0 * toInner y i,
    add_dashv := fun _ _ _ ↦ (add_zero (0 : Fin 2 → K)).symm,
    dashv_add := fun _ _ _ ↦ (add_zero (0 : Fin 2 → K)).symm,
    add_vdash := fun x y z ↦ funext fun i ↦ add_mul (toInner x 0) (toInner y 0) (toInner z i),
    vdash_add := fun x y z ↦ funext fun i ↦ mul_add (toInner x 0) (toInner y i) (toInner z i) }

@[simp, grind =] theorem dashv_eq_zero {K : Type u} [CommRing K] (x y : LeftUnitVdash K) :
    DialgebraRing.dashv x y = 0 := rfl

@[simp, grind =] theorem vdash_apply {K : Type u} [CommRing K] (x y : LeftUnitVdash K)
    (i : Fin 2) : toInner (DialgebraRing.vdash x y) i = toInner x 0 * toInner y i := rfl

@[simp] theorem toInner_zero {K : Type u} [CommRing K] : toInner (0 : LeftUnitVdash K) = 0 := rfl

/-- `K`-dialgebra module structure on `LeftUnitVdash K`. -/
instance instDialgebraModule {K : Type u} [CommRing K] : DialgebraModule K (LeftUnitVdash K) :=
  { toModule := inferInstanceAs (Module K (Fin 2 → K)),
    smul_dashv := fun r _ _ ↦ (smul_zero r : r • (0 : Fin 2 → K) = 0).symm,
    dashv_smul := fun r _ _ ↦ (smul_zero r : r • (0 : Fin 2 → K) = 0).symm,
    smul_vdash := fun r x y ↦ funext fun i ↦ mul_assoc r (toInner x 0) (toInner y i),
    vdash_smul := fun r x y ↦ funext fun i ↦ mul_left_comm (toInner x 0) r (toInner y i) }
end LeftUnitVdash

namespace DialgebraModule
private lemma power_two_nullDialgebra : power ℚ (NullDialgebra (Fin 2 → ℚ)) 2 = ⊥ :=
  le_bot_iff.mp <| by
    rw [power_two]; exact sup_le (submoduleMulDashv_le_iff.mpr fun _ _ _ _ ↦ by simp)
      (submoduleMulVdash_le_iff.mpr fun _ _ _ _ ↦ by simp)

/-- `NullDialgebra (Fin 2 → ℚ)` is nilpotent (`A² = ⊥`). -/
theorem isNilpotent_nullDialgebra_fin2_rat : IsNilpotent ℚ (NullDialgebra (Fin 2 → ℚ)) :=
  ⟨2, by omega, power_two_nullDialgebra⟩

/-- `NullDialgebra (Fin 2 → ℚ)` has nilpotency index `2`. -/
theorem nilpotencyIndex_nullDialgebra_fin2_rat :
    nilpotencyIndex ℚ (NullDialgebra (Fin 2 → ℚ)) = 2 := by
  classical have h := isNilpotent_nullDialgebra_fin2_rat
  have h2 := two_le_nilpotencyIndex_of_nontrivial ℚ (NullDialgebra (Fin 2 → ℚ)) h
  have hle : nilpotencyIndex ℚ (NullDialgebra (Fin 2 → ℚ)) ≤ 2 := by
    rw [nilpotencyIndex]; split_ifs; exact Nat.find_min' h ⟨by omega, power_two_nullDialgebra⟩
  omega

/-- `NullDialgebra (Fin 2 → ℚ)` is split. -/
theorem isSplit_nullDialgebra_fin2_rat : IsSplit ℚ (NullDialgebra (Fin 2 → ℚ)) := by
  let e : NullDialgebra (Fin 2 → ℚ) := NullDialgebra.of ![1, 0]
  let c0 : NullDialgebra (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    ⟨⟨fun x ↦ NullDialgebra.toInner x 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hce : c0 e = 1 := rfl
  refine ⟨LinearMap.ker c0, e, fun h0 ↦ by have := congrArg c0 h0; simp [hce] at this,
    fun _ ↦ by simp,
    ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩⟩
  · rintro z ⟨hzS, hz⟩; rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    simp [show c = 0 by simpa [LinearMap.mem_ker, hce] using hzS]
  · intro x; rw [← sub_add_cancel x (c0 x • e)]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (by simp [LinearMap.mem_ker, hce]))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c0 x, rfl⟩))

/-- `LeftUnitVdash ℚ` is not nilpotent. -/
theorem not_isNilpotent_leftUnitVdash_rat : ¬ IsNilpotent ℚ (LeftUnitVdash ℚ) := by
  rintro ⟨t, ht, hbot⟩; let e₀ : LeftUnitVdash ℚ := LeftUnitVdash.of ![1, 0]
  have hsq : DialgebraRing.vdash e₀ e₀ = e₀ := by
    apply congrArg LeftUnitVdash.of; funext i
    change LeftUnitVdash.toInner (DialgebraRing.vdash e₀ e₀) i = LeftUnitVdash.toInner e₀ i
    fin_cases i <;> simp [e₀]
  have hmem : ∀ n, 1 ≤ n → e₀ ∈ power ℚ (LeftUnitVdash ℚ) n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with | zero => rw [power_one]; exact Submodule.mem_top | succ m ih =>
      rw [← hsq, show m + 1 + 1 = 1 + (m + 1) by omega]
      exact vdash_mem_power le_rfl (by omega) (by rw [power_one]; exact Submodule.mem_top)
        (ih (by omega))
  have h0 := congrArg (fun x : LeftUnitVdash ℚ ↦ LeftUnitVdash.toInner x 0)
    ((Submodule.mem_bot ℚ).mp (hbot ▸ hmem t ht))
  simp [e₀] at h0

/-- The annihilator of `LeftUnitVdash ℚ` is `⊥`. -/
theorem annihilator_leftUnitVdash_rat : annihilator ℚ (LeftUnitVdash ℚ) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; let e₀ : LeftUnitVdash ℚ := LeftUnitVdash.of ![1, 0]
  have hv := congrArg LeftUnitVdash.toInner (mem_annihilator_iff.mp hx e₀).2.2.2
  rw [Submodule.mem_bot]; apply congrArg LeftUnitVdash.of; funext i
  change LeftUnitVdash.toInner x i = LeftUnitVdash.toInner (0 : LeftUnitVdash ℚ) i
  simpa [e₀] using congrFun hv i

/-- `LeftUnitVdash ℚ` is not split. -/
theorem not_isSplit_leftUnitVdash_rat : ¬ IsSplit ℚ (LeftUnitVdash ℚ) :=
  fun ⟨_, _, h0, ha, _⟩ ↦
    h0 ((Submodule.mem_bot ℚ).mp (annihilator_leftUnitVdash_rat ▸ ha))
end DialgebraModule

end
