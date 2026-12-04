module

public import TauCeti.LinearAlgebra.BilinearMap.BaseChange

/-!
# Asymmetric scalar extension and universal base-change equivalence for bilinear maps

Given a commutative semiring `R`, a commutative `R`-algebra `A`, and `R`-modules `M₁`, `M₂`, `P`,
we construct the scalar extension `LinearMap.baseChange₂ A B` of an asymmetric `R`-bilinear map
`B : M₁ →ₗ[R] M₂ →ₗ[R] P` to an `A`-bilinear map
`(A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] (A ⊗[R] P)`. When `M₁ = M₂`, this recovers
`LinearMap.BilinMap.baseChange`. It commutes with flipping, `R`-linear pre- and post-composition,
scalar algebra homomorphisms `A →ₐ[R] A'`, and specialization at `1 ⊗ₜ m`.

When the codomain `N` is an `A`-module equipped with a compatible `R`-module structure, we also
construct the lifted `A`-bilinear extension `LinearMap.liftBaseChange₂ A B` and upgrade it to the
universal `A`-linear equivalence `LinearMap.liftBaseChange₂Equiv A` (with homogeneous counterpart
`LinearMap.BilinMap.liftBaseChangeEquiv A`), and prove that base change preserves symmetry and
alternativity.

## Main declarations

* `LinearMap.baseChange₂`, `LinearMap.baseChange₂_def`, `LinearMap.baseChange₂_tmul`,
  `LinearMap.eq_baseChange₂_iff`: asymmetric scalar extension of bilinear maps and its pure-tensor
  characterization.
* `LinearMap.baseChange₂_zero`, `LinearMap.baseChange₂_add`, `LinearMap.baseChange₂_smul`,
  `LinearMap.baseChange₂_neg`, `LinearMap.baseChange₂_sub`: linearity of `LinearMap.baseChange₂`.
* `LinearMap.BilinMap.baseChange_eq_baseChange₂`, `LinearMap.baseChange₂_flip`,
  `LinearMap.BilinMap.baseChange_flip`, `LinearMap.baseChange₂_compl₁₂`,
  `LinearMap.baseChange₂_compr₂`, `LinearMap.rTensor_baseChange₂_apply`,
  `LinearMap.baseChange₂_one_tmul`, `LinearMap.baseChange₂_tmul_one`: naturality, flip, and
  specialization identities for asymmetric and homogeneous base change.
* `LinearMap.liftBaseChange₂`, `LinearMap.liftBaseChange₂_def`, `LinearMap.liftBaseChange₂_tmul`,
  `LinearMap.eq_liftBaseChange₂_iff`, `LinearMap.liftBaseChange₂_zero`,
  `LinearMap.liftBaseChange₂_add`, `LinearMap.liftBaseChange₂_smul`,
  `LinearMap.liftBaseChange₂_neg`, `LinearMap.liftBaseChange₂_sub`: lifted asymmetric scalar
  extension into an `A`-module and its linearity rules.
* `LinearMap.liftBaseChange₂Equiv`, `LinearMap.liftBaseChange₂Equiv_apply`,
  `LinearMap.liftBaseChange₂Equiv_symm_apply`,
  `LinearMap.BilinMap.liftBaseChange_eq_liftBaseChange₂`, `LinearMap.BilinMap.liftBaseChangeEquiv`,
  `LinearMap.BilinMap.liftBaseChangeEquiv_apply`,
  `LinearMap.BilinMap.liftBaseChangeEquiv_symm_apply`: universal `A`-linear equivalences for
  asymmetric and homogeneous lifted scalar extensions.
* `LinearMap.liftBaseChange₂_flip`, `LinearMap.BilinMap.liftBaseChange_flip`,
  `LinearMap.liftBaseChange₂_compl₁₂`, `LinearMap.BilinMap.liftBaseChange_compl₁₂`,
  `LinearMap.compr₂_liftBaseChange₂`, `LinearMap.BilinMap.compr₂_liftBaseChange`,
  `LinearMap.liftBaseChange₂_eq_compr₂_baseChange₂`: compatibility of lifted scalar extension with
  flipping, precomposition, `A`-linear postcomposition, and `LinearMap.baseChange₂`.
* `LinearMap.BilinMap.liftBaseChange_isSymm`, `LinearMap.IsAlt.liftBaseChange`,
  `LinearMap.IsAlt.baseChange`: preservation of symmetry and alternativity under base change.
* `LinearMap.exists_liftBaseChange₂_ne_zero`, `LinearMap.exists_isAlt_baseChange_ne_zero`:
  non-vacuity witnesses over `ℤ` and `ℚ`.
-/

public section

open TensorProduct
open LinearMap (BilinMap)

namespace LinearMap

section BaseChange₂

variable {R : Type*} [CommSemiring R]
variable {A : Type*} [CommSemiring A] [Algebra R A]
variable {M₁ M₂ P : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid P] [Module R P]

variable (A) in
/-- The base change (scalar extension) of an asymmetric `R`-bilinear map
`B : M₁ →ₗ[R] M₂ →ₗ[R] P` along a commutative `R`-algebra `A`, producing an `A`-bilinear map
`(A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] (A ⊗[R] P)`. -/
noncomputable def baseChange₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] (A ⊗[R] P) :=
  ((LinearMap.baseChangeHom R A M₂ P) ∘ₗ B).liftBaseChange A

/-- Explicit formula for `LinearMap.baseChange₂` in terms of `LinearMap.baseChangeHom` and
`LinearMap.liftBaseChange`. -/
theorem baseChange₂_def (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    B.baseChange₂ A = ((LinearMap.baseChangeHom R A M₂ P) ∘ₗ B).liftBaseChange A := by
  rfl

/-- On pure tensors `a ⊗ₜ m₁` and `b ⊗ₜ m₂`, `B.baseChange₂ A` evaluates to
`(a * b) ⊗ₜ B m₁ m₂`. -/
@[simp, grind =]
theorem baseChange₂_tmul (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (a b : A) (m₁ : M₁) (m₂ : M₂) :
    B.baseChange₂ A (a ⊗ₜ[R] m₁) (b ⊗ₜ[R] m₂) = (a * b) ⊗ₜ[R] B m₁ m₂ := by
  simp [baseChange₂, smul_tmul']

/-- An `A`-bilinear map `B'` on `(A ⊗[R] M₁) × (A ⊗[R] M₂)` equals `B.baseChange₂ A` if and only
if `B' (1 ⊗ₜ m₁) (1 ⊗ₜ m₂) = 1 ⊗ₜ B m₁ m₂` for all `m₁` and `m₂`. -/
theorem eq_baseChange₂_iff {B' : (A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] (A ⊗[R] P)}
    {B : M₁ →ₗ[R] M₂ →ₗ[R] P} :
    B' = B.baseChange₂ A ↔ ∀ m₁ m₂, B' (1 ⊗ₜ[R] m₁) (1 ⊗ₜ[R] m₂) = 1 ⊗ₜ[R] B m₁ m₂ := by
  refine ⟨fun h m₁ m₂ ↦ by simp [h], fun h ↦ ?_⟩
  ext m₁ m₂
  simp [h]

/-- Asymmetric base change sends the zero bilinear map to `0`. -/
@[simp]
theorem baseChange₂_zero : (0 : M₁ →ₗ[R] M₂ →ₗ[R] P).baseChange₂ A = 0 :=
  (eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp).symm

/-- Asymmetric base change preserves addition of `R`-bilinear maps. -/
@[simp]
theorem baseChange₂_add (B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (B₁ + B₂).baseChange₂ A = B₁.baseChange₂ A + B₂.baseChange₂ A :=
  (eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp [tmul_add]).symm

/-- Asymmetric base change preserves scalar multiplication by `r : R`. -/
@[simp]
theorem baseChange₂_smul (r : R) (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (r • B).baseChange₂ A = r • B.baseChange₂ A :=
  (eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp [tmul_smul]).symm

/-- When `M₁ = M₂`, homogeneous base change `LinearMap.BilinMap.baseChange` coincides with
asymmetric base change `LinearMap.baseChange₂`. -/
theorem BilinMap.baseChange_eq_baseChange₂ (C : BilinMap R M₁ P) :
    BilinMap.baseChange A C = C.baseChange₂ A :=
  eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp

/-- Asymmetric base change commutes with flipping the two module arguments. -/
theorem baseChange₂_flip (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    B.flip.baseChange₂ A = (B.baseChange₂ A).flip :=
  (eq_baseChange₂_iff.mpr fun m₂ m₁ ↦ by simp).symm

/-- Homogeneous base change commutes with flipping the two arguments. -/
theorem BilinMap.baseChange_flip (C : BilinMap R M₁ P) :
    BilinMap.baseChange A C.flip = (BilinMap.baseChange A C).flip := by
  rw [BilinMap.baseChange_eq_baseChange₂, BilinMap.baseChange_eq_baseChange₂, baseChange₂_flip]

/-- Asymmetric base change commutes with `R`-linear precomposition in both arguments. -/
theorem baseChange₂_compl₁₂ {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁']
    [AddCommMonoid M₂'] [Module R M₂'] (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (f₁ : M₁' →ₗ[R] M₁)
    (f₂ : M₂' →ₗ[R] M₂) :
    (B.compl₁₂ f₁ f₂).baseChange₂ A =
      (B.baseChange₂ A).compl₁₂ (f₁.baseChange A) (f₂.baseChange A) :=
  (eq_baseChange₂_iff.mpr fun m₁' m₂' ↦ by simp).symm

/-- Asymmetric base change commutes with `R`-linear postcomposition on the codomain. -/
theorem baseChange₂_compr₂ {P' : Type*} [AddCommMonoid P'] [Module R P']
    (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (h : P →ₗ[R] P') :
    (B.compr₂ h).baseChange₂ A = (B.baseChange₂ A).compr₂ (h.baseChange A) :=
  (eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp).symm

/-- Asymmetric base change commutes with an `R`-algebra homomorphism `φ : A →ₐ[R] A'` between
scalar algebras. -/
theorem rTensor_baseChange₂_apply (B : M₁ →ₗ[R] M₂ →ₗ[R] P) {A' : Type*} [CommSemiring A']
    [Algebra R A'] (φ : A →ₐ[R] A') (x : A ⊗[R] M₁) (y : A ⊗[R] M₂) :
    φ.toLinearMap.rTensor P (B.baseChange₂ A x y) =
      B.baseChange₂ A' (φ.toLinearMap.rTensor M₁ x) (φ.toLinearMap.rTensor M₂ y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul a m₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | tmul b m₂ => simp

/-- With first argument `1 ⊗ₜ m₁`, the asymmetric base change of `B` agrees with the linear map
base change of `B m₁`. -/
theorem baseChange₂_one_tmul (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (m₁ : M₁) (z₂ : A ⊗[R] M₂) :
    B.baseChange₂ A (1 ⊗ₜ[R] m₁) z₂ = (B m₁).baseChange A z₂ := by
  simp [baseChange₂]

/-- With second argument `1 ⊗ₜ m₂`, the asymmetric base change of `B` agrees with the linear map
base change of `B.flip m₂`. -/
theorem baseChange₂_tmul_one (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (z₁ : A ⊗[R] M₁) (m₂ : M₂) :
    B.baseChange₂ A z₁ (1 ⊗ₜ[R] m₂) = (B.flip m₂).baseChange A z₁ := by
  rw [← flip_apply, ← baseChange₂_flip, baseChange₂_one_tmul]

end BaseChange₂

section BaseChange₂Ring

variable {R : Type*} [CommRing R]
variable {A : Type*} [CommRing A] [Algebra R A]
variable {M₁ M₂ P : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommGroup P] [Module R P]

/-- Local shortcut to `TensorProduct.addCommGroup` so negation and subtraction on
`B.baseChange₂ A` synthesize at `maxSynthPendingDepth = 1` as well as `3`. -/
local instance instAddCommGroupBaseChange₂ : AddCommGroup (A ⊗[R] P) :=
  TensorProduct.addCommGroup

/-- Asymmetric base change preserves negation of `R`-bilinear maps. -/
@[simp]
theorem baseChange₂_neg (B : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (-B).baseChange₂ A = -B.baseChange₂ A := by
  symm
  exact eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp [tmul_neg]

/-- Asymmetric base change preserves subtraction of `R`-bilinear maps. -/
@[simp]
theorem baseChange₂_sub (B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] P) :
    (B₁ - B₂).baseChange₂ A = B₁.baseChange₂ A - B₂.baseChange₂ A := by
  symm
  exact eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ by simp [tmul_sub]

end BaseChange₂Ring

section LiftBaseChange₂

variable {R : Type*} [CommSemiring R]
variable {A : Type*} [CommSemiring A] [Algebra R A]
variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

section MonoidCodomain

variable {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (A) in
/-- The lifted `A`-bilinear extension `(A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] N` of an asymmetric
`R`-bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] N` with values in an `A`-module `N`. -/
noncomputable def liftBaseChange₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    (A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] N :=
  (((LinearMap.liftBaseChangeEquiv A).restrictScalars R).toLinearMap ∘ₗ B).liftBaseChange A

/-- Explicit formula for `LinearMap.liftBaseChange₂` via iterated `LinearMap.liftBaseChangeEquiv`
and `LinearMap.liftBaseChange`. -/
theorem liftBaseChange₂_def (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    B.liftBaseChange₂ A =
      (((LinearMap.liftBaseChangeEquiv A).restrictScalars R).toLinearMap ∘ₗ B).liftBaseChange
        A := by
  rfl

/-- On pure tensors `a ⊗ₜ m₁` and `b ⊗ₜ m₂`, `B.liftBaseChange₂ A` evaluates to
`(a * b) • B m₁ m₂`. -/
@[simp, grind =]
theorem liftBaseChange₂_tmul (B : M₁ →ₗ[R] M₂ →ₗ[R] N) (a b : A) (m₁ : M₁) (m₂ : M₂) :
    B.liftBaseChange₂ A (a ⊗ₜ[R] m₁) (b ⊗ₜ[R] m₂) = (a * b) • B m₁ m₂ := by
  simp [liftBaseChange₂, mul_smul]

/-- An `A`-bilinear map `B'` on `(A ⊗[R] M₁) × (A ⊗[R] M₂)` equals `B.liftBaseChange₂ A` if and
only if `B' (1 ⊗ₜ m₁) (1 ⊗ₜ m₂) = B m₁ m₂` for all `m₁` and `m₂`. -/
theorem eq_liftBaseChange₂_iff {B' : (A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] N}
    {B : M₁ →ₗ[R] M₂ →ₗ[R] N} :
    B' = B.liftBaseChange₂ A ↔ ∀ m₁ m₂, B' (1 ⊗ₜ[R] m₁) (1 ⊗ₜ[R] m₂) = B m₁ m₂ := by
  refine ⟨fun h m₁ m₂ ↦ by simp [h], fun h ↦ ?_⟩
  ext m₁ m₂
  simp [h]

variable (A) in
/-- The universal `A`-linear equivalence between asymmetric `R`-bilinear maps
`M₁ →ₗ[R] M₂ →ₗ[R] N` into an `A`-module `N` and `A`-bilinear maps
`(A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] N`. -/
noncomputable def liftBaseChange₂Equiv :
    (M₁ →ₗ[R] M₂ →ₗ[R] N) ≃ₗ[A] ((A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] N) where
  toFun := liftBaseChange₂ A
  invFun B' :=
    ((LinearMap.liftBaseChangeEquiv A).symm.restrictScalars R).toLinearMap ∘ₗ
      (LinearMap.liftBaseChangeEquiv A).symm B'
  map_add' B₁ B₂ := by
    ext m₁ m₂
    simp
  map_smul' a B := by
    ext m₁ m₂
    simp
  left_inv B := by
    ext m₁ m₂
    simp
  right_inv B' := by
    ext m₁ m₂
    simp

/-- Applying `LinearMap.liftBaseChange₂Equiv A` to `B` returns `B.liftBaseChange₂ A`. -/
@[simp]
theorem liftBaseChange₂Equiv_apply (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    liftBaseChange₂Equiv A B = B.liftBaseChange₂ A := by
  rfl

/-- The inverse of `LinearMap.liftBaseChange₂Equiv A` evaluates an `A`-bilinear map on pure
tensors `1 ⊗ₜ m₁` and `1 ⊗ₜ m₂`. -/
@[simp]
theorem liftBaseChange₂Equiv_symm_apply
    (B' : (A ⊗[R] M₁) →ₗ[A] (A ⊗[R] M₂) →ₗ[A] N) (m₁ : M₁) (m₂ : M₂) :
    (liftBaseChange₂Equiv A).symm B' m₁ m₂ = B' (1 ⊗ₜ[R] m₁) (1 ⊗ₜ[R] m₂) := by
  rfl

/-- Asymmetric lifted base change sends the zero bilinear map to `0`. -/
@[simp]
theorem liftBaseChange₂_zero : (0 : M₁ →ₗ[R] M₂ →ₗ[R] N).liftBaseChange₂ A = 0 :=
  map_zero (liftBaseChange₂Equiv A)

/-- Asymmetric lifted base change preserves addition of `R`-bilinear maps. -/
@[simp]
theorem liftBaseChange₂_add (B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    (B₁ + B₂).liftBaseChange₂ A = B₁.liftBaseChange₂ A + B₂.liftBaseChange₂ A :=
  map_add (liftBaseChange₂Equiv A) B₁ B₂

/-- Asymmetric lifted base change preserves scalar multiplication by `a : A`. -/
@[simp]
theorem liftBaseChange₂_smul (a : A) (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    (a • B).liftBaseChange₂ A = a • B.liftBaseChange₂ A :=
  map_smul (liftBaseChange₂Equiv A) a B

/-- When `M₁ = M₂`, homogeneous lifted base change `LinearMap.BilinMap.liftBaseChange` coincides
with asymmetric lifted base change `LinearMap.liftBaseChange₂`. -/
theorem BilinMap.liftBaseChange_eq_liftBaseChange₂ (C : BilinMap R M₁ N) :
    BilinMap.liftBaseChange A C = C.liftBaseChange₂ A :=
  (BilinMap.eq_liftBaseChange_iff.mpr fun m₁ m₂ ↦ by simp).symm

variable (A) in
/-- The universal `A`-linear equivalence between homogeneous `R`-bilinear maps `BilinMap R M₁ N`
into an `A`-module `N` and `A`-bilinear maps `BilinMap A (A ⊗[R] M₁) N`. -/
noncomputable def BilinMap.liftBaseChangeEquiv :
    BilinMap R M₁ N ≃ₗ[A] BilinMap A (A ⊗[R] M₁) N where
  toFun := BilinMap.liftBaseChange A
  invFun := (liftBaseChange₂Equiv A).symm
  map_add' C₁ C₂ := by
    simp_rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, liftBaseChange₂_add]
  map_smul' a C := by
    simp_rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, liftBaseChange₂_smul, RingHom.id_apply]
  left_inv C := by
    rw [BilinMap.liftBaseChange_eq_liftBaseChange₂]
    exact (liftBaseChange₂Equiv A).left_inv C
  right_inv B' := by
    rw [BilinMap.liftBaseChange_eq_liftBaseChange₂]
    exact (liftBaseChange₂Equiv A).right_inv B'

/-- Applying `LinearMap.BilinMap.liftBaseChangeEquiv A` to `C` returns
`LinearMap.BilinMap.liftBaseChange A C`. -/
@[simp]
theorem BilinMap.liftBaseChangeEquiv_apply (C : BilinMap R M₁ N) :
    BilinMap.liftBaseChangeEquiv A C = BilinMap.liftBaseChange A C := by
  rfl

/-- The inverse of `LinearMap.BilinMap.liftBaseChangeEquiv A` evaluates an `A`-bilinear map on
pure tensors `1 ⊗ₜ m₁` and `1 ⊗ₜ m₂`. -/
@[simp]
theorem BilinMap.liftBaseChangeEquiv_symm_apply
    (B' : BilinMap A (A ⊗[R] M₁) N) (m₁ m₂ : M₁) :
    (BilinMap.liftBaseChangeEquiv A).symm B' m₁ m₂ = B' (1 ⊗ₜ[R] m₁) (1 ⊗ₜ[R] m₂) := by
  rfl

/-- Asymmetric lifted base change commutes with flipping the two module arguments. -/
theorem liftBaseChange₂_flip (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    B.flip.liftBaseChange₂ A = (B.liftBaseChange₂ A).flip :=
  (eq_liftBaseChange₂_iff.mpr fun m₂ m₁ ↦ by simp).symm

/-- Homogeneous lifted base change commutes with flipping the two arguments. -/
theorem BilinMap.liftBaseChange_flip (C : BilinMap R M₁ N) :
    BilinMap.liftBaseChange A C.flip = (BilinMap.liftBaseChange A C).flip := by
  rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, BilinMap.liftBaseChange_eq_liftBaseChange₂,
    liftBaseChange₂_flip]

/-- Asymmetric lifted base change commutes with `R`-linear precomposition in both arguments. -/
theorem liftBaseChange₂_compl₁₂ {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁']
    [AddCommMonoid M₂'] [Module R M₂'] (B : M₁ →ₗ[R] M₂ →ₗ[R] N) (f₁ : M₁' →ₗ[R] M₁)
    (f₂ : M₂' →ₗ[R] M₂) :
    (B.compl₁₂ f₁ f₂).liftBaseChange₂ A =
      (B.liftBaseChange₂ A).compl₁₂ (f₁.baseChange A) (f₂.baseChange A) :=
  (eq_liftBaseChange₂_iff.mpr fun m₁' m₂' ↦ by simp).symm

/-- Homogeneous lifted base change commutes with `R`-linear precomposition in both arguments. -/
theorem BilinMap.liftBaseChange_compl₁₂ {M₁' : Type*} [AddCommMonoid M₁'] [Module R M₁']
    (C : BilinMap R M₁ N) (f₁ f₂ : M₁' →ₗ[R] M₁) :
    BilinMap.liftBaseChange A (C.compl₁₂ f₁ f₂) =
      (BilinMap.liftBaseChange A C).compl₁₂ (f₁.baseChange A) (f₂.baseChange A) := by
  rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, BilinMap.liftBaseChange_eq_liftBaseChange₂,
    liftBaseChange₂_compl₁₂]

/-- Postcomposing an asymmetric lifted base change with an `A`-linear map `g : N →ₗ[A] N'` agrees
with lifting `B.compr₂ (g.restrictScalars R)`. -/
theorem compr₂_liftBaseChange₂ {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] (B : M₁ →ₗ[R] M₂ →ₗ[R] N) (g : N →ₗ[A] N') :
    (B.liftBaseChange₂ A).compr₂ g = (B.compr₂ (g.restrictScalars R)).liftBaseChange₂ A :=
  eq_liftBaseChange₂_iff.mpr fun m₁ m₂ ↦ by simp

/-- Postcomposing a homogeneous lifted base change with an `A`-linear map `g : N →ₗ[A] N'` agrees
with lifting `C.compr₂ (g.restrictScalars R)`. -/
theorem BilinMap.compr₂_liftBaseChange {N' : Type*} [AddCommMonoid N'] [Module R N']
    [Module A N'] [IsScalarTower R A N'] (C : BilinMap R M₁ N) (g : N →ₗ[A] N') :
    (BilinMap.liftBaseChange A C).compr₂ g =
      BilinMap.liftBaseChange A (C.compr₂ (g.restrictScalars R)) := by
  rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, BilinMap.liftBaseChange_eq_liftBaseChange₂,
    compr₂_liftBaseChange₂]

/-- Asymmetric lifted base change factors as asymmetric base change followed by the scalar action
map `LinearMap.liftBaseChange A LinearMap.id : A ⊗[R] N →ₗ[A] N`. -/
theorem liftBaseChange₂_eq_compr₂_baseChange₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    B.liftBaseChange₂ A = (B.baseChange₂ A).compr₂ (LinearMap.liftBaseChange A LinearMap.id) :=
  (eq_liftBaseChange₂_iff.mpr fun m₁ m₂ ↦ by simp).symm

/-- Homogeneous lifted base change preserves symmetry of a bilinear map. -/
theorem BilinMap.liftBaseChange_isSymm {C : BilinMap R M₁ N} (hC : ∀ x y, C x y = C y x)
    (x y : A ⊗[R] M₁) :
    BilinMap.liftBaseChange A C x y = BilinMap.liftBaseChange A C y x := by
  have hflip : C.flip = C := LinearMap.ext fun m₁ ↦ LinearMap.ext fun m₂ ↦ hC m₂ m₁
  calc
    BilinMap.liftBaseChange A C x y
        = BilinMap.liftBaseChange A C.flip x y := by rw [hflip]
    _ = (BilinMap.liftBaseChange A C).flip x y := by rw [BilinMap.liftBaseChange_flip]
    _ = BilinMap.liftBaseChange A C y x := rfl

end MonoidCodomain

section GroupCodomain

variable {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Asymmetric lifted base change preserves negation of `R`-bilinear maps. -/
@[simp]
theorem liftBaseChange₂_neg (B : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    (-B).liftBaseChange₂ A = -B.liftBaseChange₂ A :=
  map_neg (liftBaseChange₂Equiv A) B

/-- Asymmetric lifted base change preserves subtraction of `R`-bilinear maps. -/
@[simp]
theorem liftBaseChange₂_sub (B₁ B₂ : M₁ →ₗ[R] M₂ →ₗ[R] N) :
    (B₁ - B₂).liftBaseChange₂ A = B₁.liftBaseChange₂ A - B₂.liftBaseChange₂ A :=
  map_sub (liftBaseChange₂Equiv A) B₁ B₂

end GroupCodomain

end LiftBaseChange₂

section Alternating

variable {R : Type*} [CommSemiring R]
variable {A : Type*} [CommSemiring A] [Algebra R A]
variable {M₁ : Type*} [AddCommMonoid M₁] [Module R M₁]

private lemma isAlt_of_tmul_self_eq_zero_of_add_flip_eq_zero {Q : Type*} [AddCommMonoid Q]
    [Module A Q] {F : BilinMap A (A ⊗[R] M₁) Q}
    (htmul : ∀ (a : A) (m : M₁), F (a ⊗ₜ[R] m) (a ⊗ₜ[R] m) = 0)
    (hskew : ∀ x y : A ⊗[R] M₁, F x y + F y x = 0) :
    F.IsAlt := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a m => exact htmul a m
  | add x y hx hy =>
    calc
      F (x + y) (x + y) = (F x x + F y x) + (F x y + F y y) := by
        simp only [map_add, LinearMap.add_apply]
      _ = F y x + F x y := by rw [hx, hy, zero_add, add_zero]
      _ = 0 := hskew y x

variable (A) in
/-- Homogeneous lifted base change into an additive commutative group `A`-module `N` preserves
alternativity. -/
theorem IsAlt.liftBaseChange {N : Type*} [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] {C : BilinMap R M₁ N} (hC : C.IsAlt) :
    (BilinMap.liftBaseChange A C).IsAlt := by
  have hflip : (BilinMap.liftBaseChange A C).flip = -BilinMap.liftBaseChange A C := by
    rw [← neg_inj, neg_neg]
    refine BilinMap.eq_liftBaseChange_iff.mpr fun m₁ m₂ ↦ ?_
    simp only [LinearMap.neg_apply, flip_apply, BilinMap.liftBaseChange_tmul, mul_one, one_smul,
      ← hC.neg m₁ m₂, neg_neg]
  refine isAlt_of_tmul_self_eq_zero_of_add_flip_eq_zero
    (fun a m ↦ by simp [hC.self_eq_zero m]) fun x y ↦ ?_
  have hxy : BilinMap.liftBaseChange A C y x = -BilinMap.liftBaseChange A C x y :=
    congr($hflip x y)
  rw [hxy, add_neg_cancel]

variable (A) in
/-- Homogeneous base change of an alternating bilinear map into an additive commutative group `P`
is alternating. -/
theorem IsAlt.baseChange {P : Type*} [AddCommGroup P] [Module R P] {D : BilinMap R M₁ P}
    (hD : D.IsAlt) :
    (BilinMap.baseChange A D).IsAlt := by
  have hsum : BilinMap.baseChange A D + (BilinMap.baseChange A D).flip = 0 := by
    rw [← baseChange₂_zero (R := R) (A := A) (M₁ := M₁) (M₂ := M₁) (P := P)]
    refine eq_baseChange₂_iff.mpr fun m₁ m₂ ↦ ?_
    simp [← tmul_add, ← hD.neg m₁ m₂]
  refine isAlt_of_tmul_self_eq_zero_of_add_flip_eq_zero
    (fun a m ↦ by simp [hD.self_eq_zero m]) fun x y ↦ ?_
  exact congr($hsum x y)

end Alternating

section Witnesses

/-- Non-vacuity witness: there exists a `ℤ`-bilinear map `ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℚ` whose lifted
`ℚ`-bilinear extension to `(ℚ ⊗[ℤ] ℤ) × (ℚ ⊗[ℤ] ℤ)` is nonzero. -/
theorem exists_liftBaseChange₂_ne_zero :
    ∃ B : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℚ, B.liftBaseChange₂ ℚ ≠ 0 := by
  refine ⟨(LinearMap.mul ℤ ℤ).compr₂ (Algebra.linearMap ℤ ℚ), fun h ↦ ?_⟩
  have hval := congr($h (1 ⊗ₜ[ℤ] (1 : ℤ)) (1 ⊗ₜ[ℤ] (1 : ℤ)))
  simp at hval

/-- Active non-vacuity witness for `LinearMap.IsAlt.baseChange`: the standard determinant pairing on
`ℤ × ℤ` is alternating and extends to a nonzero alternating `ℚ`-bilinear map on `ℚ ⊗[ℤ] (ℤ × ℤ)`. -/
theorem exists_isAlt_baseChange_ne_zero :
    ∃ D : BilinMap ℤ (ℤ × ℤ) ℤ,
      D.IsAlt ∧ (BilinMap.baseChange ℚ D).IsAlt ∧ BilinMap.baseChange ℚ D ≠ 0 := by
  let D : BilinMap ℤ (ℤ × ℤ) ℤ :=
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
      (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)
  have hD : D.IsAlt := fun x ↦ by simp [D, mul_comm]
  refine ⟨D, hD, hD.baseChange ℚ, fun hzero ↦ ?_⟩
  have hval := congr(LinearMap.liftBaseChange ℚ (Algebra.linearMap ℤ ℚ)
    ($hzero (1 ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ))) (1 ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ)))))
  simp [D] at hval

end Witnesses

end LinearMap
