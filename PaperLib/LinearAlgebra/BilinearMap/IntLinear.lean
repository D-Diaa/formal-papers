module

public import Mathlib.Algebra.Module.Hom
public import TauCeti.LinearAlgebra.BilinearMap.IntLinear

/-!
# Biadditive pairings as natural-number and integer bilinear maps

Every additive commutative monoid carries a canonical `ℕ`-module structure and every additive
commutative group carries a canonical `ℤ`-module structure. Building on
`TauCeti.LinearAlgebra.BilinearMap.IntLinear`, this file develops the full two-variable
correspondence between curried biadditive maps `M →+ N →+ P` and bilinear maps over `ℕ` or `ℤ`,
packaged as `R`-linear equivalences when `P` carries an `R`-module structure, together with the
forgetful map from general `(σ₁, σ₂)`-sesquilinear maps to biadditive pairings.

## Main declarations

- `LinearMap.toAddMonoidHom₂` (`LinearMap.toAddMonoidHom₂_def`): forgets scalar actions in both
  variables of a sesquilinear map `B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P` to produce `M →+ N →+ P`.
- `AddMonoidHom.toNatLinearMap₂` (`AddMonoidHom.toNatLinearMap₂_def`): reinterprets a biadditive
  map `M →+ N →+ P` of additive commutative monoids as an `ℕ`-bilinear map `M →ₗ[ℕ] N →ₗ[ℕ] P`.
- `addMonoidHomLequivNat₂` (`addMonoidHomLequivNat₂_def`): the `R`-linear equivalence
  `(M →+ N →+ P) ≃ₗ[R] (M →ₗ[ℕ] N →ₗ[ℕ] P)`.
- `addMonoidHomLequivInt₂` (`addMonoidHomLequivInt₂_def`): the `R`-linear equivalence
  `(M →+ N →+ P) ≃ₗ[R] (M →ₗ[ℤ] N →ₗ[ℤ] P)`.
- `exists_addMonoidHomLequivNat₂_ne_zero`: non-vacuity witness on `ℕ`.
- `exists_addMonoidHomLequivInt₂_ne_zero`: non-vacuity witness on `ℤ`.
-/

public section

namespace LinearMap

section Semiring

variable {R₁ R₂ S₁ S₂ M N P : Type*}
  [Semiring R₁] [Semiring R₂] [Semiring S₁] [Semiring S₂]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R₁ M] [Module R₂ N] [Module S₁ P] [Module S₂ P] [SMulCommClass S₂ S₁ P]
  {σ₁ : R₁ →+* S₁} {σ₂ : R₂ →+* S₂}

/-- Forget scalar multiplication in both arguments of a sesquilinear map
`B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P` to obtain its underlying biadditive homomorphism `M →+ N →+ P`. -/
def toAddMonoidHom₂ (B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) : M →+ N →+ P where
  toFun m := (B m).toAddMonoidHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Explicit curried formula for `LinearMap.toAddMonoidHom₂`. -/
theorem toAddMonoidHom₂_def (B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) :
    ⇑B.toAddMonoidHom₂ = fun m ↦ (B m).toAddMonoidHom := by
  rfl

/-- Applying `B.toAddMonoidHom₂` to `(m, n)` evaluates `B m n`. -/
@[simp, grind =]
theorem toAddMonoidHom₂_apply (B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) (m : M) (n : N) :
    B.toAddMonoidHom₂ m n = B m n := by
  rfl

/-- Forgetting scalar multiplication on sesquilinear maps is injective. -/
theorem toAddMonoidHom₂_injective :
    Function.Injective (toAddMonoidHom₂ : (M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) → (M →+ N →+ P)) :=
  fun _ _ h ↦ ext₂ fun m n ↦ by
    simpa only [toAddMonoidHom₂_apply] using AddMonoidHom.ext_iff₂.mp h m n

/-- Two sesquilinear maps have equal underlying biadditive maps iff they are equal. -/
@[simp]
theorem toAddMonoidHom₂_inj {B B' : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P} :
    B.toAddMonoidHom₂ = B'.toAddMonoidHom₂ ↔ B = B' :=
  toAddMonoidHom₂_injective.eq_iff

/-- The underlying biadditive map of the zero sesquilinear map is `0`. -/
@[simp]
theorem toAddMonoidHom₂_zero : (0 : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P).toAddMonoidHom₂ = 0 := by
  rfl

/-- Taking underlying biadditive maps preserves addition of sesquilinear maps. -/
@[simp]
theorem toAddMonoidHom₂_add (B B' : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) :
    (B + B').toAddMonoidHom₂ = B.toAddMonoidHom₂ + B'.toAddMonoidHom₂ := by
  rfl

section SMul

variable {R : Type*} [Monoid R] [DistribMulAction R P]
  [SMulCommClass S₁ R P] [SMulCommClass S₂ R P]

/-- Taking underlying biadditive maps preserves scalar multiplication on the target. -/
@[simp]
theorem toAddMonoidHom₂_smul (r : R) (B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) :
    (r • B).toAddMonoidHom₂ = r • B.toAddMonoidHom₂ := by
  rfl

end SMul

section Flip

attribute [local instance] SMulCommClass.symm

/-- Taking the underlying biadditive pairing of a sesquilinear map commutes with flipping the two
arguments. -/
theorem toAddMonoidHom₂_flip (B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) :
    B.flip.toAddMonoidHom₂ = B.toAddMonoidHom₂.flip := by
  rfl

end Flip

end Semiring

section AddCommGroup

variable {R₁ R₂ S₁ S₂ M N P : Type*}
  [Semiring R₁] [Semiring R₂] [Semiring S₁] [Semiring S₂]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommGroup P]
  [Module R₁ M] [Module R₂ N] [Module S₁ P] [Module S₂ P] [SMulCommClass S₂ S₁ P]
  {σ₁ : R₁ →+* S₁} {σ₂ : R₂ →+* S₂}

/-- Taking underlying biadditive maps preserves negation of sesquilinear maps. -/
@[simp]
theorem toAddMonoidHom₂_neg (B : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) :
    (-B).toAddMonoidHom₂ = -B.toAddMonoidHom₂ :=
  AddMonoidHom.ext_iff₂.mpr fun _ _ ↦ by simp

/-- Taking underlying biadditive maps preserves subtraction of sesquilinear maps. -/
@[simp]
theorem toAddMonoidHom₂_sub (B B' : M →ₛₗ[σ₁] N →ₛₗ[σ₂] P) :
    (B - B').toAddMonoidHom₂ = B.toAddMonoidHom₂ - B'.toAddMonoidHom₂ :=
  AddMonoidHom.ext_iff₂.mpr fun _ _ ↦ by simp

end AddCommGroup

end LinearMap

namespace AddMonoidHom

section Nat

variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- Reinterpret a biadditive homomorphism `μ : M →+ N →+ P` between additive commutative monoids
as an `ℕ`-bilinear map `M →ₗ[ℕ] N →ₗ[ℕ] P`. -/
def toNatLinearMap₂ (μ : M →+ N →+ P) : M →ₗ[ℕ] N →ₗ[ℕ] P where
  toFun m := (μ m).toNatLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Explicit curried formula for `AddMonoidHom.toNatLinearMap₂`. -/
theorem toNatLinearMap₂_def (μ : M →+ N →+ P) :
    ⇑μ.toNatLinearMap₂ = fun m ↦ (μ m).toNatLinearMap := by
  rfl

/-- Applying `μ.toNatLinearMap₂` to `(m, n)` evaluates `μ m n`. -/
@[simp, grind =]
theorem toNatLinearMap₂_apply (μ : M →+ N →+ P) (m : M) (n : N) :
    μ.toNatLinearMap₂ m n = μ m n := by
  rfl

/-- Promoting a biadditive pairing of additive commutative monoids to an `ℕ`-bilinear map is
injective. -/
theorem toNatLinearMap₂_injective :
    Function.Injective (toNatLinearMap₂ : (M →+ N →+ P) → (M →ₗ[ℕ] N →ₗ[ℕ] P)) :=
  fun _ _ h ↦ ext_iff₂.mpr fun m n ↦ by
    simpa only [toNatLinearMap₂_apply] using LinearMap.congr_fun₂ h m n

/-- Two biadditive pairings yield equal `ℕ`-bilinear maps iff they are equal. -/
@[simp]
theorem toNatLinearMap₂_inj {μ ν : M →+ N →+ P} :
    μ.toNatLinearMap₂ = ν.toNatLinearMap₂ ↔ μ = ν :=
  toNatLinearMap₂_injective.eq_iff

/-- Promoting the zero biadditive pairing gives the zero `ℕ`-bilinear map. -/
@[simp]
theorem toNatLinearMap₂_zero : (0 : M →+ N →+ P).toNatLinearMap₂ = 0 :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Promoting biadditive pairings to `ℕ`-bilinear maps preserves addition. -/
@[simp]
theorem toNatLinearMap₂_add (μ ν : M →+ N →+ P) :
    (μ + ν).toNatLinearMap₂ = μ.toNatLinearMap₂ + ν.toNatLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

section SMul

variable {R : Type*} [Monoid R] [DistribMulAction R P]

/-- Promoting biadditive pairings to `ℕ`-bilinear maps preserves scalar multiplication. -/
@[simp]
theorem toNatLinearMap₂_smul (r : R) (μ : M →+ N →+ P) :
    (r • μ).toNatLinearMap₂ = r • μ.toNatLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

end SMul

/-- Forgetting scalars after `AddMonoidHom.toNatLinearMap₂` recovers the original pairing. -/
@[simp]
theorem toAddMonoidHom₂_toNatLinearMap₂ (μ : M →+ N →+ P) :
    μ.toNatLinearMap₂.toAddMonoidHom₂ = μ :=
  ext_iff₂.mpr fun _ _ ↦ by simp

/-- Promoting the underlying biadditive map of an `ℕ`-bilinear map back to `ℕ`-bilinearity is the
identity. -/
@[simp]
theorem toNatLinearMap₂_toAddMonoidHom₂ (B : M →ₗ[ℕ] N →ₗ[ℕ] P) :
    B.toAddMonoidHom₂.toNatLinearMap₂ = B :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Reinterpreting a biadditive pairing as an `ℕ`-bilinear map commutes with flipping the two
arguments. -/
theorem toNatLinearMap₂_flip (μ : M →+ N →+ P) :
    μ.flip.toNatLinearMap₂ = μ.toNatLinearMap₂.flip :=
  LinearMap.ext₂ fun _ _ ↦ by simp

end Nat

section Int

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Promoting a biadditive pairing of additive commutative groups to a `ℤ`-bilinear map is
injective. -/
theorem toIntLinearMap₂_injective :
    Function.Injective (toIntLinearMap₂ : (M →+ N →+ P) → (M →ₗ[ℤ] N →ₗ[ℤ] P)) :=
  fun _ _ h ↦ ext_iff₂.mpr fun m n ↦ by
    simpa only [toIntLinearMap₂_apply] using LinearMap.congr_fun₂ h m n

/-- Two biadditive pairings yield equal `ℤ`-bilinear maps iff they are equal. -/
@[simp]
theorem toIntLinearMap₂_inj {μ ν : M →+ N →+ P} :
    μ.toIntLinearMap₂ = ν.toIntLinearMap₂ ↔ μ = ν :=
  toIntLinearMap₂_injective.eq_iff

/-- Promoting the zero biadditive pairing gives the zero `ℤ`-bilinear map. -/
@[simp]
theorem toIntLinearMap₂_zero : (0 : M →+ N →+ P).toIntLinearMap₂ = 0 :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Promoting biadditive pairings to `ℤ`-bilinear maps preserves addition. -/
@[simp]
theorem toIntLinearMap₂_add (μ ν : M →+ N →+ P) :
    (μ + ν).toIntLinearMap₂ = μ.toIntLinearMap₂ + ν.toIntLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Promoting biadditive pairings to `ℤ`-bilinear maps preserves negation. -/
@[simp]
theorem toIntLinearMap₂_neg (μ : M →+ N →+ P) :
    (-μ).toIntLinearMap₂ = -μ.toIntLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Promoting biadditive pairings to `ℤ`-bilinear maps preserves subtraction. -/
@[simp]
theorem toIntLinearMap₂_sub (μ ν : M →+ N →+ P) :
    (μ - ν).toIntLinearMap₂ = μ.toIntLinearMap₂ - ν.toIntLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

section SMul

variable {R : Type*} [Monoid R] [DistribMulAction R P]

/-- Promoting biadditive pairings to `ℤ`-bilinear maps preserves scalar multiplication. -/
@[simp]
theorem toIntLinearMap₂_smul (r : R) (μ : M →+ N →+ P) :
    (r • μ).toIntLinearMap₂ = r • μ.toIntLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

end SMul

/-- Forgetting scalars after `AddMonoidHom.toIntLinearMap₂` recovers the original pairing. -/
@[simp]
theorem toAddMonoidHom₂_toIntLinearMap₂ (μ : M →+ N →+ P) :
    μ.toIntLinearMap₂.toAddMonoidHom₂ = μ :=
  ext_iff₂.mpr fun _ _ ↦ by simp

/-- Promoting the underlying biadditive map of a `ℤ`-bilinear map back to `ℤ`-bilinearity is the
identity. -/
@[simp]
theorem toIntLinearMap₂_toAddMonoidHom₂ (B : M →ₗ[ℤ] N →ₗ[ℤ] P) :
    B.toAddMonoidHom₂.toIntLinearMap₂ = B :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Reinterpreting a biadditive pairing as a `ℤ`-bilinear map commutes with flipping the two
arguments. -/
theorem toIntLinearMap₂_flip (μ : M →+ N →+ P) :
    μ.flip.toIntLinearMap₂ = μ.toIntLinearMap₂.flip :=
  LinearMap.ext₂ fun _ _ ↦ by simp

/-- Restricting scalars from `ℤ` to `ℕ` in both arguments of `μ.toIntLinearMap₂` recovers
`μ.toNatLinearMap₂`. -/
theorem restrictScalars₁₂_toIntLinearMap₂ (μ : M →+ N →+ P) :
    μ.toIntLinearMap₂.restrictScalars₁₂ ℕ ℕ = μ.toNatLinearMap₂ :=
  LinearMap.ext₂ fun _ _ ↦ by simp

end Int

end AddMonoidHom

section EquivNat

variable {M N P : Type*} (R : Type*) [Semiring R]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R P]

/-- The `R`-linear equivalence between biadditive pairings `M →+ N →+ P` of additive commutative
monoids and `ℕ`-bilinear maps `M →ₗ[ℕ] N →ₗ[ℕ] P`. -/
def addMonoidHomLequivNat₂ : (M →+ N →+ P) ≃ₗ[R] (M →ₗ[ℕ] N →ₗ[ℕ] P) where
  toFun := AddMonoidHom.toNatLinearMap₂
  invFun := LinearMap.toAddMonoidHom₂
  left_inv := AddMonoidHom.toAddMonoidHom₂_toNatLinearMap₂
  right_inv := AddMonoidHom.toNatLinearMap₂_toAddMonoidHom₂
  map_add' := AddMonoidHom.toNatLinearMap₂_add
  map_smul' := AddMonoidHom.toNatLinearMap₂_smul

/-- The underlying function of `addMonoidHomLequivNat₂` is `AddMonoidHom.toNatLinearMap₂`. -/
theorem addMonoidHomLequivNat₂_def :
    ⇑(addMonoidHomLequivNat₂ R : (M →+ N →+ P) ≃ₗ[R] (M →ₗ[ℕ] N →ₗ[ℕ] P)) =
      AddMonoidHom.toNatLinearMap₂ := by
  rfl

/-- Applying `addMonoidHomLequivNat₂ R` returns `AddMonoidHom.toNatLinearMap₂`. -/
@[simp, grind =]
theorem addMonoidHomLequivNat₂_apply (μ : M →+ N →+ P) :
    addMonoidHomLequivNat₂ R μ = μ.toNatLinearMap₂ := by
  rfl

/-- Applying the inverse of `addMonoidHomLequivNat₂ R` returns `LinearMap.toAddMonoidHom₂`. -/
@[simp, grind =]
theorem addMonoidHomLequivNat₂_symm_apply (B : M →ₗ[ℕ] N →ₗ[ℕ] P) :
    (addMonoidHomLequivNat₂ R).symm B = B.toAddMonoidHom₂ := by
  rfl

end EquivNat

section EquivInt

variable {M N P : Type*} (R : Type*) [Semiring R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R P]

/-- The `R`-linear equivalence between biadditive pairings `M →+ N →+ P` of additive commutative
groups and `ℤ`-bilinear maps `M →ₗ[ℤ] N →ₗ[ℤ] P`. -/
def addMonoidHomLequivInt₂ : (M →+ N →+ P) ≃ₗ[R] (M →ₗ[ℤ] N →ₗ[ℤ] P) where
  toFun := AddMonoidHom.toIntLinearMap₂
  invFun := LinearMap.toAddMonoidHom₂
  left_inv := AddMonoidHom.toAddMonoidHom₂_toIntLinearMap₂
  right_inv := AddMonoidHom.toIntLinearMap₂_toAddMonoidHom₂
  map_add' := AddMonoidHom.toIntLinearMap₂_add
  map_smul' := AddMonoidHom.toIntLinearMap₂_smul

/-- The underlying function of `addMonoidHomLequivInt₂` is `AddMonoidHom.toIntLinearMap₂`. -/
theorem addMonoidHomLequivInt₂_def :
    ⇑(addMonoidHomLequivInt₂ R : (M →+ N →+ P) ≃ₗ[R] (M →ₗ[ℤ] N →ₗ[ℤ] P)) =
      AddMonoidHom.toIntLinearMap₂ := by
  rfl

/-- Applying `addMonoidHomLequivInt₂ R` returns `AddMonoidHom.toIntLinearMap₂`. -/
@[simp, grind =]
theorem addMonoidHomLequivInt₂_apply (μ : M →+ N →+ P) :
    addMonoidHomLequivInt₂ R μ = μ.toIntLinearMap₂ := by
  rfl

/-- Applying the inverse of `addMonoidHomLequivInt₂ R` returns `LinearMap.toAddMonoidHom₂`. -/
@[simp, grind =]
theorem addMonoidHomLequivInt₂_symm_apply (B : M →ₗ[ℤ] N →ₗ[ℤ] P) :
    (addMonoidHomLequivInt₂ R).symm B = B.toAddMonoidHom₂ := by
  rfl

end EquivInt

/-- Natural-number multiplication provides a nonzero `ℕ`-bilinear map under
`addMonoidHomLequivNat₂ ℕ`. -/
theorem exists_addMonoidHomLequivNat₂_ne_zero :
    ∃ μ : ℕ →+ ℕ →+ ℕ, addMonoidHomLequivNat₂ ℕ μ ≠ 0 := by
  refine ⟨AddMonoidHom.mul, fun h ↦ one_ne_zero (α := ℕ) ?_⟩
  simpa [AddMonoidHom.mul_apply] using LinearMap.congr_fun₂ h 1 1

/-- Integer multiplication provides a nonzero `ℤ`-bilinear map under
`addMonoidHomLequivInt₂ ℤ`. -/
theorem exists_addMonoidHomLequivInt₂_ne_zero :
    ∃ μ : ℤ →+ ℤ →+ ℤ, addMonoidHomLequivInt₂ ℤ μ ≠ 0 := by
  refine ⟨AddMonoidHom.mul, fun h ↦ one_ne_zero (α := ℤ) ?_⟩
  simpa [AddMonoidHom.mul_apply] using LinearMap.congr_fun₂ h 1 1
