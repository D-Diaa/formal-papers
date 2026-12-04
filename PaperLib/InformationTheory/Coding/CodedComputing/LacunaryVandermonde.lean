/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Roots

/-!
# Lacunary Vandermonde Matrices and Sparse Polynomial Interpolation

This module develops **lacunary Vandermonde matrices** `PaperLib.Matrix.lacunaryVandermonde α e`
with `(i, j)`-entry `α i ^ e j`, **shifted Vandermonde matrices**
`PaperLib.Matrix.shiftedVandermonde d β` with `(i, j)`-entry `β i ^ (d + j)`, module-valued linear
equivalences for standard, shifted, and nonsingular lacunary Vandermonde systems
(`PaperLib.Matrix.vandermondeModuleEquiv`, `PaperLib.Matrix.shiftedVandermondeModuleEquiv`,
`PaperLib.Matrix.lacunaryModuleEquiv`), explicit linear decoding (`PaperLib.Matrix.lacunaryDecode`,
`PaperLib.Matrix.lacunaryDecode_eq`), and constructive existence of pairwise distinct nonzero
evaluation nodes making lacunary Vandermonde matrices nonsingular over both finite fields above the
inductive size-plus-degree threshold and infinite fields.

## Main declarations

* `PaperLib.Matrix.lacunaryVandermonde`, `PaperLib.Matrix.lacunaryVandermonde_def`,
  `PaperLib.Matrix.lacunaryVandermonde_apply`, `PaperLib.Matrix.lacunaryVandermonde_mulVec`,
  `PaperLib.Matrix.vandermonde_eq_lacunaryVandermonde`: rectangular and square lacunary Vandermonde
  matrices and their matrix-vector action.
* `PaperLib.Matrix.shiftedVandermonde`, `PaperLib.Matrix.shiftedVandermonde_def`,
  `PaperLib.Matrix.shiftedVandermonde_apply`, `PaperLib.Matrix.det_shiftedVandermonde`,
  `PaperLib.Matrix.det_shiftedVandermonde_ne_zero`: shifted Vandermonde matrices, determinant
  factorization `(∏ i, β i ^ d) * (vandermonde β).det`, and nonsingularity at pairwise distinct
  nonzero nodes over integral domains.
* `PaperLib.Matrix.moduleEquivOfDetNeZero`, `PaperLib.Matrix.moduleEquivOfDetNeZero_apply`,
  `PaperLib.Matrix.moduleEquivOfDetNeZero_symm_apply`, `PaperLib.Matrix.moduleEquivOfDetNeZero_eq`,
  `PaperLib.Matrix.lacunaryModuleEquiv`, `PaperLib.Matrix.lacunaryModuleEquiv_apply`,
  `PaperLib.Matrix.lacunaryModuleEquiv_symm_apply`, `PaperLib.Matrix.lacunaryModuleEquiv_eq`,
  `PaperLib.Matrix.vandermondeModuleEquiv`,
  `PaperLib.Matrix.vandermondeModuleEquiv_apply`,
  `PaperLib.Matrix.vandermondeModuleEquiv_symm_apply`,
  `PaperLib.Matrix.vandermondeModuleEquiv_eq`, `PaperLib.Matrix.shiftedVandermondeModuleEquiv`,
  `PaperLib.Matrix.shiftedVandermondeModuleEquiv_apply`,
  `PaperLib.Matrix.shiftedVandermondeModuleEquiv_symm_apply`,
  `PaperLib.Matrix.shiftedVandermondeModuleEquiv_eq`: module-valued evaluation linear equivalences
  over arbitrary fields.
* `PaperLib.Matrix.lacunaryDecodeOn`, `PaperLib.Matrix.lacunaryDecodeOn_def`,
  `PaperLib.Matrix.lacunaryDecodeOn_apply`, `PaperLib.Matrix.lacunaryDecodeOn_eq`,
  `PaperLib.Matrix.lacunaryDecode`, `PaperLib.Matrix.lacunaryDecode_def`,
  `PaperLib.Matrix.lacunaryDecode_apply`, `PaperLib.Matrix.lacunaryDecode_eq`: explicit linear
  interpolation maps recovering module-valued coefficient tuples from `N ≥ K` evaluations whenever
  a `K × K` lacunary Vandermonde submatrix is nonsingular.
* `PaperLib.Matrix.exists_units_lacunaryVandermonde_det_ne_zero`,
  `PaperLib.Matrix.exists_units_lacunaryVandermonde_det_ne_zero_of_infinite`,
  `PaperLib.Matrix.exists_units_extend_of_lt_card`,
  `PaperLib.Matrix.exists_units_extend_of_infinite`,
  `PaperLib.Matrix.exists_units_lacunaryVandermonde_det_ne_zero_of_le`,
  `PaperLib.Matrix.exists_units_lacunaryVandermonde_det_ne_zero_of_le_of_infinite`,
  `PaperLib.Matrix.exists_units_lacunaryVandermonde_det_ne_zero_of_le_enatCard`,
  `PaperLib.Matrix.exists_units_lacunaryVandermonde_det_ne_zero_enatCard`: inductive polynomial
  root-avoidance construction of pairwise distinct nonzero evaluation nodes for strictly
  increasing exponent sequences over finite and infinite fields.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Lacunary and shifted Vandermonde matrices -/

section Matrices

/-- The `N × K` **lacunary Vandermonde matrix** associated to evaluation nodes `α : Fin N → R` and
monomial exponents `e : Fin K → ℕ`, with `(i, j)`-entry `α i ^ e j`. -/
def lacunaryVandermonde {R : Type*} [CommSemiring R] {N K : ℕ}
    (α : Fin N → R) (e : Fin K → ℕ) : Matrix (Fin N) (Fin K) R :=
  Matrix.of fun i j ↦ α i ^ e j

/-- Definitional unfolding of `PaperLib.Matrix.lacunaryVandermonde`. -/
theorem lacunaryVandermonde_def {R : Type*} [CommSemiring R] {N K : ℕ}
    (α : Fin N → R) (e : Fin K → ℕ) :
    lacunaryVandermonde α e = Matrix.of fun i j ↦ α i ^ e j := (rfl)

/-- Entry formula for `PaperLib.Matrix.lacunaryVandermonde`. -/
@[simp, grind =]
theorem lacunaryVandermonde_apply {R : Type*} [CommSemiring R] {N K : ℕ}
    (α : Fin N → R) (e : Fin K → ℕ) (i : Fin N) (j : Fin K) :
    lacunaryVandermonde α e i j = α i ^ e j := (rfl)

/-- Action of `PaperLib.Matrix.lacunaryVandermonde α e` on a coefficient vector `c : Fin K → R` by
matrix-vector multiplication: coordinate `i` evaluates `∑ j, α i ^ e j * c j`. -/
theorem lacunaryVandermonde_mulVec {R : Type*} [CommSemiring R] {N K : ℕ}
    (α : Fin N → R) (e : Fin K → ℕ) (c : Fin K → R) :
    lacunaryVandermonde α e *ᵥ c = fun i ↦ ∑ j : Fin K, α i ^ e j * c j := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Mathlib's `Matrix.vandermonde β` equals
`PaperLib.Matrix.lacunaryVandermonde β (fun j ↦ (j : ℕ))`. -/
theorem vandermonde_eq_lacunaryVandermonde {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) :
    vandermonde β = lacunaryVandermonde β (fun j ↦ (j : ℕ)) := (rfl)

/-- The `n × n` **shifted Vandermonde matrix** with shift `d : ℕ` and nodes `β : Fin n → R`,
whose `(i, j)`-entry is `β i ^ (d + j)`. -/
def shiftedVandermonde {R : Type*} [CommSemiring R] {n : ℕ} (d : ℕ) (β : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  lacunaryVandermonde β (fun j ↦ d + (j : ℕ))

/-- Definitional unfolding of `PaperLib.Matrix.shiftedVandermonde`. -/
theorem shiftedVandermonde_def {R : Type*} [CommSemiring R] {n : ℕ} (d : ℕ) (β : Fin n → R) :
    shiftedVandermonde d β = lacunaryVandermonde β (fun j ↦ d + (j : ℕ)) := (rfl)

/-- Entry formula for `PaperLib.Matrix.shiftedVandermonde`. -/
@[simp, grind =]
theorem shiftedVandermonde_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (d : ℕ) (β : Fin n → R) (i j : Fin n) :
    shiftedVandermonde d β i j = β i ^ (d + (j : ℕ)) := (rfl)

/-- Determinant of a shifted Vandermonde matrix: factoring `β i ^ d` out of row `i` reduces
`(shiftedVandermonde d β).det` to `(∏ i : Fin n, β i ^ d) * (vandermonde β).det`. -/
theorem det_shiftedVandermonde {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) (β : Fin n → R) :
    (shiftedVandermonde d β).det = (∏ i : Fin n, β i ^ d) * (vandermonde β).det := by
  have hmat : shiftedVandermonde d β = Matrix.of fun i j ↦ β i ^ d * vandermonde β i j := by
    ext i j
    simp [pow_add]
  rw [hmat, Matrix.det_mul_column]

/-- Over an integral domain, a shifted Vandermonde matrix at pairwise distinct nonzero nodes
has nonzero determinant. -/
theorem det_shiftedVandermonde_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (d : ℕ)
    {β : Fin n → R} (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) :
    (shiftedVandermonde d β).det ≠ 0 := by
  rw [det_shiftedVandermonde, mul_ne_zero_iff]
  exact ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero d (hβ_ne i),
    det_vandermonde_ne_zero_iff.mpr hβ_inj⟩

end Matrices

/-! ### 2. Module-valued linear equivalences and lacunary decoding -/

section ModuleEquivs

/-- Linear equivalence `(Fin n → M) ≃ₗ[F] (Fin n → M)` induced by any nonsingular square matrix
`A : Matrix (Fin n) (Fin n) F` (`A.det ≠ 0`), mapping `c ↦ fun i ↦ ∑ j : Fin n, A i j • c j`. -/
noncomputable def moduleEquivOfDetNeZero {F M : Type*} [Field F] [AddCommMonoid M]
    [Module F M] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) :
    (Fin n → M) ≃ₗ[F] (Fin n → M) :=
  let cancel : ∀ (X Y : Matrix (Fin n) (Fin n) F), X * Y = 1 → ∀ w : Fin n → M,
      (fun i ↦ ∑ j : Fin n, X i j • ∑ k : Fin n, Y j k • w k) = w := by
    intro X Y hXY w
    ext i
    simp_rw [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin n, ∑ j : Fin n, (X i j * Y j k) • w k
        = ∑ k : Fin n, (∑ j : Fin n, X i j * Y j k) • w k :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_smul.symm
      _ = ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) F) i k • w k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Matrix.mul_apply, hXY]
      _ = w i := by
          rw [Finset.sum_eq_single i]
          · rw [Matrix.one_apply_eq, one_smul]
          · intro k _ hki
            rw [Matrix.one_apply_ne hki.symm, zero_smul]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
  { toFun := fun c i ↦ ∑ j : Fin n, A i j • c j
    invFun := fun y i ↦ ∑ j : Fin n, A⁻¹ i j • y j
    left_inv := cancel A⁻¹ A (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))
    right_inv := cancel A A⁻¹ (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA))
    map_add' := fun c₁ c₂ ↦ by
      ext i
      simp [smul_add, Finset.sum_add_distrib]
    map_smul' := fun a c ↦ by
      ext i
      simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_smul, mul_comm, mul_smul] }

/-- Entrywise evaluation of `PaperLib.Matrix.moduleEquivOfDetNeZero`. -/
@[simp, grind =]
theorem moduleEquivOfDetNeZero_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) (c : Fin n → M) (i : Fin n) :
    moduleEquivOfDetNeZero A hA c i = ∑ j : Fin n, A i j • c j := (rfl)

/-- Entrywise evaluation of the inverse of `PaperLib.Matrix.moduleEquivOfDetNeZero`. -/
@[simp, grind =]
theorem moduleEquivOfDetNeZero_symm_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) (y : Fin n → M) (i : Fin n) :
    (moduleEquivOfDetNeZero A hA).symm y i = ∑ j : Fin n, A⁻¹ i j • y j := (rfl)

/-- Function-level evaluation of `PaperLib.Matrix.moduleEquivOfDetNeZero`. -/
theorem moduleEquivOfDetNeZero_eq {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hA : A.det ≠ 0) (c : Fin n → M) :
    moduleEquivOfDetNeZero A hA c = fun i ↦ ∑ j : Fin n, A i j • c j := (rfl)

/-- Linear equivalence `(Fin K → M) ≃ₗ[F] (Fin K → M)` induced by a nonsingular `K × K`
lacunary Vandermonde matrix `lacunaryVandermonde α e`, mapping a module-valued coefficient
tuple `c` to `fun i ↦ ∑ j : Fin K, (α i ^ e j) • c j`. -/
noncomputable def lacunaryModuleEquiv {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {K : ℕ} {α : Fin K → F} {e : Fin K → ℕ}
    (hdet : (lacunaryVandermonde α e).det ≠ 0) :
    (Fin K → M) ≃ₗ[F] (Fin K → M) :=
  moduleEquivOfDetNeZero (lacunaryVandermonde α e) hdet

/-- Entrywise evaluation of `PaperLib.Matrix.lacunaryModuleEquiv`. -/
@[simp, grind =]
theorem lacunaryModuleEquiv_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {K : ℕ} {α : Fin K → F} {e : Fin K → ℕ}
    (hdet : (lacunaryVandermonde α e).det ≠ 0) (c : Fin K → M) (i : Fin K) :
    lacunaryModuleEquiv hdet c i = ∑ j : Fin K, (α i ^ e j) • c j := (rfl)

/-- Entrywise evaluation of the inverse of `PaperLib.Matrix.lacunaryModuleEquiv`. -/
@[simp, grind =]
theorem lacunaryModuleEquiv_symm_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {K : ℕ} {α : Fin K → F} {e : Fin K → ℕ}
    (hdet : (lacunaryVandermonde α e).det ≠ 0) (y : Fin K → M) (i : Fin K) :
    (lacunaryModuleEquiv hdet).symm y i =
      ∑ j : Fin K, (lacunaryVandermonde α e)⁻¹ i j • y j := (rfl)

/-- Function-level evaluation of `PaperLib.Matrix.lacunaryModuleEquiv`. -/
theorem lacunaryModuleEquiv_eq {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {K : ℕ} {α : Fin K → F} {e : Fin K → ℕ}
    (hdet : (lacunaryVandermonde α e).det ≠ 0) (c : Fin K → M) :
    lacunaryModuleEquiv hdet c = fun i ↦ ∑ j : Fin K, (α i ^ e j) • c j := (rfl)

/-- Linear equivalence `(Fin n → M) ≃ₗ[F] (Fin n → M)` induced by `Matrix.vandermonde β` at
pairwise distinct nodes `β : Fin n → F` (including possibly `β i = 0`), mapping a module-valued
coefficient tuple `c` to `fun i ↦ ∑ j : Fin n, (β i ^ (j : ℕ)) • c j`. -/
noncomputable def vandermondeModuleEquiv {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} {β : Fin n → F} (hβ : Function.Injective β) :
    (Fin n → M) ≃ₗ[F] (Fin n → M) :=
  moduleEquivOfDetNeZero (vandermonde β) (det_vandermonde_ne_zero_iff.mpr hβ)

/-- Entrywise evaluation of `PaperLib.Matrix.vandermondeModuleEquiv`. -/
@[simp, grind =]
theorem vandermondeModuleEquiv_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} {β : Fin n → F} (hβ : Function.Injective β) (c : Fin n → M) (i : Fin n) :
    vandermondeModuleEquiv hβ c i = ∑ j : Fin n, (β i ^ (j : ℕ)) • c j := (rfl)

/-- Entrywise evaluation of the inverse of `PaperLib.Matrix.vandermondeModuleEquiv` via
`(vandermonde β)⁻¹`. -/
@[simp, grind =]
theorem vandermondeModuleEquiv_symm_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} {β : Fin n → F} (hβ : Function.Injective β) (y : Fin n → M) (i : Fin n) :
    (vandermondeModuleEquiv hβ).symm y i = ∑ j : Fin n, (vandermonde β)⁻¹ i j • y j := (rfl)

/-- Function-level evaluation of `PaperLib.Matrix.vandermondeModuleEquiv`. -/
theorem vandermondeModuleEquiv_eq {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {n : ℕ} {β : Fin n → F} (hβ : Function.Injective β) (c : Fin n → M) :
    vandermondeModuleEquiv hβ c = fun i ↦ ∑ j : Fin n, (β i ^ (j : ℕ)) • c j := (rfl)

/-- Linear equivalence `(Fin n → M) ≃ₗ[F] (Fin n → M)` induced by
`PaperLib.Matrix.shiftedVandermonde d β` at pairwise distinct nonzero nodes `β : Fin n → F`,
mapping a module-valued coefficient tuple `c` to
`fun i ↦ ∑ j : Fin n, (β i ^ (d + (j : ℕ))) • c j`. -/
noncomputable def shiftedVandermondeModuleEquiv {F M : Type*} [Field F] [AddCommMonoid M]
    [Module F M] {n : ℕ} (d : ℕ) {β : Fin n → F}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) :
    (Fin n → M) ≃ₗ[F] (Fin n → M) :=
  moduleEquivOfDetNeZero (shiftedVandermonde d β)
    (det_shiftedVandermonde_ne_zero d hβ_inj hβ_ne)

/-- Entrywise evaluation of `PaperLib.Matrix.shiftedVandermondeModuleEquiv`. -/
@[simp, grind =]
theorem shiftedVandermondeModuleEquiv_apply {F M : Type*} [Field F] [AddCommMonoid M]
    [Module F M] {n : ℕ} (d : ℕ) {β : Fin n → F}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) (c : Fin n → M) (i : Fin n) :
    shiftedVandermondeModuleEquiv d hβ_inj hβ_ne c i =
      ∑ j : Fin n, (β i ^ (d + (j : ℕ))) • c j := (rfl)

/-- Entrywise evaluation of the inverse of `PaperLib.Matrix.shiftedVandermondeModuleEquiv` via
`(shiftedVandermonde d β)⁻¹`. -/
@[simp, grind =]
theorem shiftedVandermondeModuleEquiv_symm_apply {F M : Type*} [Field F] [AddCommMonoid M]
    [Module F M] {n : ℕ} (d : ℕ) {β : Fin n → F}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) (y : Fin n → M) (i : Fin n) :
    (shiftedVandermondeModuleEquiv d hβ_inj hβ_ne).symm y i =
      ∑ j : Fin n, (shiftedVandermonde d β)⁻¹ i j • y j := (rfl)

/-- Function-level evaluation of `PaperLib.Matrix.shiftedVandermondeModuleEquiv`. -/
theorem shiftedVandermondeModuleEquiv_eq {F M : Type*} [Field F] [AddCommMonoid M]
    [Module F M] {n : ℕ} (d : ℕ) {β : Fin n → F}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ i, β i ≠ 0) (c : Fin n → M) :
    shiftedVandermondeModuleEquiv d hβ_inj hβ_ne c =
      fun i ↦ ∑ j : Fin n, (β i ^ (d + (j : ℕ))) • c j := (rfl)

/-- Explicit linear decoder `(Fin N → M) →ₗ[F] (Fin K → M)` recovering a `K`-tuple of
module-valued coefficients from `N` evaluations along any `K`-element index selection
`s : Fin K → Fin N` whose `K × K` lacunary Vandermonde submatrix `lacunaryVandermonde (α ∘ s) e`
has nonzero determinant. -/
noncomputable def lacunaryDecodeOn {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (s : Fin K → Fin N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet : (lacunaryVandermonde (α ∘ s) e).det ≠ 0) :
    (Fin N → M) →ₗ[F] (Fin K → M) :=
  LinearMap.comp (lacunaryModuleEquiv (M := M) hdet).symm.toLinearMap
    ({ toFun := fun y i ↦ y (s i)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin N → M) →ₗ[F] (Fin K → M))

/-- Definitional unfolding of `PaperLib.Matrix.lacunaryDecodeOn`. -/
theorem lacunaryDecodeOn_def {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (s : Fin K → Fin N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet : (lacunaryVandermonde (α ∘ s) e).det ≠ 0) :
    (lacunaryDecodeOn s α e hdet : (Fin N → M) →ₗ[F] (Fin K → M)) =
      LinearMap.comp (lacunaryModuleEquiv (M := M) hdet).symm.toLinearMap
        ({ toFun := fun y i ↦ y (s i)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : (Fin N → M) →ₗ[F] (Fin K → M)) := (rfl)

/-- Entrywise evaluation of `PaperLib.Matrix.lacunaryDecodeOn`. -/
@[simp, grind =]
theorem lacunaryDecodeOn_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (s : Fin K → Fin N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet : (lacunaryVandermonde (α ∘ s) e).det ≠ 0) (y : Fin N → M) (i : Fin K) :
    lacunaryDecodeOn s α e hdet y i =
      ∑ j : Fin K, (lacunaryVandermonde (α ∘ s) e)⁻¹ i j • y (s j) := (rfl)

/-- Exact recovery of module-valued coefficients via `PaperLib.Matrix.lacunaryDecodeOn`: for any
`c : Fin K → M`, decoding the `N`-tuple `fun i ↦ ∑ j : Fin K, (α i ^ e j) • c j` yields `c`. -/
theorem lacunaryDecodeOn_eq {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (s : Fin K → Fin N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet : (lacunaryVandermonde (α ∘ s) e).det ≠ 0) (c : Fin K → M) :
    lacunaryDecodeOn s α e hdet (fun i ↦ ∑ j : Fin K, (α i ^ e j) • c j) = c :=
  (lacunaryModuleEquiv (M := M) hdet).symm_apply_apply c

/-- Explicit linear decoder `(Fin N → M) →ₗ[F] (Fin K → M)` recovering a `K`-tuple of
module-valued coefficients from `N ≥ K` lacunary evaluations whenever the top `K × K` block
`lacunaryVandermonde (fun i : Fin K ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩) e` has nonzero
determinant. -/
noncomputable def lacunaryDecode {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (hKN : K ≤ N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet :
      (lacunaryVandermonde
        (fun i : Fin K ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩) e).det ≠ 0) :
    (Fin N → M) →ₗ[F] (Fin K → M) :=
  lacunaryDecodeOn (fun i : Fin K ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩) α e hdet

/-- Definitional unfolding of `PaperLib.Matrix.lacunaryDecode`. -/
theorem lacunaryDecode_def {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (hKN : K ≤ N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet :
      (lacunaryVandermonde
        (fun i : Fin K ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩) e).det ≠ 0) :
    (lacunaryDecode hKN α e hdet : (Fin N → M) →ₗ[F] (Fin K → M)) =
      LinearMap.comp (lacunaryModuleEquiv (M := M) hdet).symm.toLinearMap
        ({ toFun := fun y i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : (Fin N → M) →ₗ[F] (Fin K → M)) := (rfl)

/-- Entrywise evaluation of `PaperLib.Matrix.lacunaryDecode`. -/
@[simp, grind =]
theorem lacunaryDecode_apply {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (hKN : K ≤ N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet :
      (lacunaryVandermonde
        (fun i : Fin K ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩) e).det ≠ 0)
    (y : Fin N → M) (i : Fin K) :
    lacunaryDecode hKN α e hdet y i =
      ∑ j : Fin K,
        (lacunaryVandermonde (fun i' : Fin K ↦ α ⟨i'.1, Nat.lt_of_lt_of_le i'.2 hKN⟩) e)⁻¹
          i j •
          y ⟨j.1, Nat.lt_of_lt_of_le j.2 hKN⟩ := (rfl)

/-- Exact recovery of module-valued coefficients via `PaperLib.Matrix.lacunaryDecode`: for any
`c : Fin K → M`, decoding the `N`-tuple of evaluations `fun i ↦ ∑ j : Fin K, (α i ^ e j) • c j`
yields `c`. -/
theorem lacunaryDecode_eq {F M : Type*} [Field F] [AddCommMonoid M] [Module F M]
    {N K : ℕ} (hKN : K ≤ N) (α : Fin N → F) (e : Fin K → ℕ)
    (hdet :
      (lacunaryVandermonde
        (fun i : Fin K ↦ α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩) e).det ≠ 0)
    (c : Fin K → M) :
    lacunaryDecode hKN α e hdet (fun i ↦ ∑ j : Fin K, (α i ^ e j) • c j) = c :=
  (lacunaryModuleEquiv (M := M) hdet).symm_apply_apply c

end ModuleEquivs

/-! ### 3. Existence of distinct nonzero nodes for lacunary Vandermonde matrices -/

section Existence

open Polynomial

private theorem injective_snoc {α : Type*} {n : ℕ} {f : Fin n → α} (hf : Function.Injective f)
    {a : α} (ha : ∀ i : Fin n, f i ≠ a) :
    Function.Injective (Fin.snoc (α := fun _ ↦ α) f a) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact False.elim (ha j hij.symm)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact False.elim (ha i hij)
    | cast j =>
      simp only [Fin.snoc_castSucc] at hij
      rw [hf hij]

private theorem exists_units_lacunaryVandermonde_det_ne_zero_aux {F : Type*} [Field F]
    {K : ℕ} (e : Fin K → ℕ) (he : StrictMono e)
    (havoid : ∀ (m : ℕ) (hm : m < K) (S : Finset F),
      S.card ≤ m + 1 + e ⟨m, hm⟩ → ∃ x : F, x ∉ S) :
    ∃ α : Fin K → Fˣ,
      Function.Injective α ∧ (lacunaryVandermonde (fun i ↦ (α i : F)) e).det ≠ 0 := by
  induction K with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp
  | succ K ih =>
    classical
    let e' : Fin K → ℕ := fun i ↦ e i.castSucc
    have he' : StrictMono e' := fun i j hij ↦ he (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have havoid' : ∀ (m : ℕ) (hm : m < K) (S : Finset F),
        S.card ≤ m + 1 + e' ⟨m, hm⟩ → ∃ x : F, x ∉ S :=
      fun m hm S hS ↦ havoid m (Nat.lt_succ_of_lt hm) S hS
    obtain ⟨α', hα'_inj, hdet'⟩ := ih e' he' havoid'
    let P : F[X] :=
      ∑ j : Fin (K + 1),
        Polynomial.C
          ((-1 : F) ^ (K + (j : ℕ)) *
            (lacunaryVandermonde (fun i ↦ (α' i : F)) (e ∘ j.succAbove)).det) *
          Polynomial.X ^ e j
    have hP_eval : ∀ x : F,
        P.eval x = (lacunaryVandermonde (Fin.snoc (fun i ↦ (α' i : F)) x) e).det := by
      intro x
      let M : Matrix (Fin (K + 1)) (Fin (K + 1)) F :=
        lacunaryVandermonde (Fin.snoc (fun i ↦ (α' i : F)) x) e
      rw [Matrix.det_succ_row M (Fin.last K)]
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsub : M.submatrix (Fin.last K).succAbove j.succAbove =
          lacunaryVandermonde (fun i ↦ (α' i : F)) (e ∘ j.succAbove) := by
        ext i k
        simp [M]
      have hlast : M (Fin.last K) j = x ^ e j := by
        simp [M]
      rw [hsub, hlast, Fin.val_last, mul_right_comm]
    have hP_coeff :
        P.coeff (e (Fin.last K)) =
          (lacunaryVandermonde (fun i ↦ (α' i : F)) e').det := by
      dsimp only [P]
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (Fin.last K)]
      · have hsign : (-1 : F) ^ (K + (Fin.last K : ℕ)) = 1 := by
          rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hcomp : e ∘ (Fin.last K).succAbove = e' := by
          ext i
          simp [e']
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_left rfl, mul_one, hsign, one_mul, hcomp]
      · intro j _ hj
        have hne : e (Fin.last K) ≠ e j := fun h ↦ hj (he.injective h.symm)
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (fun h ↦ False.elim (hne h)), mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ (Fin.last K)))
    have hP_ne : P ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.coeff_zero] at hP_coeff
      exact hdet' hP_coeff.symm
    have hP_deg : P.natDegree ≤ e (Fin.last K) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (he.monotone (Fin.le_last j))
    have hroots_card : P.roots.toFinset.card ≤ e (Fin.last K) :=
      le_trans (Multiset.toFinset_card_le P.roots) ((Polynomial.card_roots' P).trans hP_deg)
    let bad : Finset F :=
      insert (0 : F) ((Finset.univ : Finset (Fin K)).image fun i ↦ (α' i : F)) ∪
        P.roots.toFinset
    have hbad_card : bad.card ≤ K + 1 + e ⟨K, Nat.lt_succ_self K⟩ := by
      have h1 : bad.card ≤
          (insert (0 : F) ((Finset.univ : Finset (Fin K)).image fun i ↦ (α' i : F))).card +
            P.roots.toFinset.card :=
        Finset.card_union_le _ _
      have h2 :
          (insert (0 : F) ((Finset.univ : Finset (Fin K)).image fun i ↦ (α' i : F))).card ≤
            1 + K := by
        refine (Finset.card_insert_le _ _).trans ?_
        rw [add_comm]
        exact Nat.add_le_add_left
          ((Finset.card_image_le).trans_eq (Finset.card_fin K)) 1
      change bad.card ≤ K + 1 + e (Fin.last K)
      omega
    obtain ⟨x, hx⟩ := havoid K (Nat.lt_succ_self K) bad hbad_card
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (Finset.mem_union_left _ (Finset.mem_insert_self 0 _))
    have hx_img : ∀ i : Fin K, (α' i : F) ≠ x := fun i h ↦
      hx (Finset.mem_union_left _
        (Finset.mem_insert_of_mem
          (h ▸ Finset.mem_image_of_mem (fun j : Fin K ↦ (α' j : F)) (Finset.mem_univ i))))
    have hx_eval : P.eval x ≠ 0 := fun h ↦
      hx (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h)))
    let u : Fˣ := Units.mk0 x hx0
    refine ⟨Fin.snoc (α := fun _ ↦ Fˣ) α' u,
      injective_snoc hα'_inj fun i h ↦ hx_img i (congrArg Units.val h), ?_⟩
    have hsnoc :
        (fun i : Fin (K + 1) ↦ ((Fin.snoc (α := fun _ ↦ Fˣ) α' u) i : F)) =
          Fin.snoc (α := fun _ ↦ F) (fun i : Fin K ↦ (α' i : F)) x := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [u]
      | cast i => simp
    rwa [hsnoc, ← hP_eval]

/-- Over a finite field `F` with
`K + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) < Fintype.card F`,
for any strictly increasing exponent sequence `e : Fin K → ℕ`, there exist pairwise distinct
nonzero evaluation nodes `α : Fin K → Fˣ` such that `lacunaryVandermonde (fun i ↦ (α i : F)) e`
has nonzero determinant. -/
theorem exists_units_lacunaryVandermonde_det_ne_zero {F : Type*} [Field F] [Fintype F]
    {K : ℕ} (e : Fin K → ℕ) (he : StrictMono e)
    (hcard :
      K + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) < Fintype.card F) :
    ∃ α : Fin K → Fˣ,
      Function.Injective α ∧ (lacunaryVandermonde (fun i ↦ (α i : F)) e).det ≠ 0 := by
  classical
  refine exists_units_lacunaryVandermonde_det_ne_zero_aux e he fun m hm S hS ↦ ?_
  have hKpos : 0 < K := Nat.zero_lt_of_lt hm
  rw [dite_eq_left hKpos] at hcard
  have hle : e ⟨m, hm⟩ ≤ e ⟨K - 1, Nat.sub_lt hKpos Nat.zero_lt_one⟩ :=
    he.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hm))
  have hScard : S.card < Fintype.card F := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega)
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

/-- Over an infinite field `F`, for any strictly increasing exponent sequence `e : Fin K → ℕ`,
there exist pairwise distinct nonzero evaluation nodes `α : Fin K → Fˣ` such that
`lacunaryVandermonde (fun i ↦ (α i : F)) e` has nonzero determinant. -/
theorem exists_units_lacunaryVandermonde_det_ne_zero_of_infinite {F : Type*} [Field F]
    [Infinite F] {K : ℕ} (e : Fin K → ℕ) (he : StrictMono e) :
    ∃ α : Fin K → Fˣ,
      Function.Injective α ∧ (lacunaryVandermonde (fun i ↦ (α i : F)) e).det ≠ 0 :=
  exists_units_lacunaryVandermonde_det_ne_zero_aux e he
    fun _ _ (S : Finset F) _ ↦ Infinite.exists_notMem_finset S

private theorem exists_units_extend_aux {F : Type*} [Field F]
    {K N : ℕ} (hKN : K ≤ N) (α₀ : Fin K → Fˣ) (hα₀ : Function.Injective α₀)
    (havoid : ∀ (m : ℕ), K ≤ m → m < N → ∀ (S : Finset F), S.card ≤ m + 1 → ∃ x : F, x ∉ S) :
    ∃ α : Fin N → Fˣ, Function.Injective α ∧
      ∀ i : Fin K, α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ = α₀ i := by
  induction N, hKN using Nat.le_induction with
  | base =>
    exact ⟨α₀, hα₀, fun i ↦ rfl⟩
  | succ m hKm ih =>
    classical
    obtain ⟨α', hα', hagree⟩ := ih (fun k hk1 hk2 S hS ↦
      havoid k hk1 (Nat.lt_succ_of_lt hk2) S hS)
    let img : Finset F := (Finset.univ : Finset (Fin m)).image fun i ↦ (α' i : F)
    let bad : Finset F := insert 0 img
    have hbad : bad.card ≤ m + 1 := by
      have h_ins := Finset.card_insert_le (0 : F) img
      have h_img : img.card ≤ m :=
        (Finset.card_image_le (f := fun i : Fin m ↦ (α' i : F))).trans_eq
          (Finset.card_fin m)
      change (insert (0 : F) img).card ≤ m + 1
      omega
    obtain ⟨x, hx⟩ := havoid m hKm (Nat.lt_succ_self m) bad hbad
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (Finset.mem_insert_self 0 _)
    have hx_img : ∀ i : Fin m, (α' i : F) ≠ x := fun i h ↦
      hx (Finset.mem_insert_of_mem (b := (0 : F))
        (h ▸ Finset.mem_image_of_mem (fun j : Fin m ↦ (α' j : F)) (Finset.mem_univ i)))
    let u : Fˣ := Units.mk0 x hx0
    refine ⟨Fin.snoc (α := fun _ ↦ Fˣ) α' u,
      injective_snoc hα' fun i h ↦ hx_img i (congrArg Units.val h), fun i ↦ ?_⟩
    have hidx : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le hKm)⟩ : Fin (m + 1)) =
        (⟨i.1, Nat.lt_of_lt_of_le i.2 hKm⟩ : Fin m).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc, hagree i]

/-- Over a finite field `F` with `N < Fintype.card F`, any injective `K`-tuple of units
`α₀ : Fin K → Fˣ` (`K ≤ N`) extends to an injective `N`-tuple of units `α : Fin N → Fˣ`
agreeing with `α₀` on the first `K` coordinates. -/
theorem exists_units_extend_of_lt_card {F : Type*} [Field F] [Fintype F]
    {K N : ℕ} (hKN : K ≤ N) (α₀ : Fin K → Fˣ) (hα₀ : Function.Injective α₀)
    (hcard : N < Fintype.card F) :
    ∃ α : Fin N → Fˣ, Function.Injective α ∧
      ∀ i : Fin K, α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ = α₀ i := by
  classical
  refine exists_units_extend_aux hKN α₀ hα₀ fun m _ hm S hS ↦ ?_
  have hScard : S.card < Fintype.card F := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega)
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

/-- Over an infinite field `F`, any injective `K`-tuple of units `α₀ : Fin K → Fˣ` (`K ≤ N`)
extends to an injective `N`-tuple of units `α : Fin N → Fˣ` agreeing with `α₀` on the first `K`
coordinates. -/
theorem exists_units_extend_of_infinite {F : Type*} [Field F] [Infinite F]
    {K N : ℕ} (hKN : K ≤ N) (α₀ : Fin K → Fˣ) (hα₀ : Function.Injective α₀) :
    ∃ α : Fin N → Fˣ, Function.Injective α ∧
      ∀ i : Fin K, α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ = α₀ i :=
  exists_units_extend_aux (F := F) hKN α₀ hα₀
    fun _ _ _ (S : Finset F) _ ↦ Infinite.exists_notMem_finset S

/-- Given `K ≤ N` and a strictly increasing exponent sequence `e : Fin K → ℕ` over a finite field
`F` with
`N + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) < Fintype.card F`,
there exist `N` pairwise distinct nonzero nodes `α : Fin N → Fˣ` whose top `K × K` lacunary
Vandermonde block has nonzero determinant. -/
theorem exists_units_lacunaryVandermonde_det_ne_zero_of_le {F : Type*} [Field F] [Fintype F]
    {K N : ℕ} (hKN : K ≤ N) (e : Fin K → ℕ) (he : StrictMono e)
    (hcard :
      N + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) < Fintype.card F) :
    ∃ α : Fin N → Fˣ, Function.Injective α ∧
      (lacunaryVandermonde
        (fun i : Fin K ↦ (α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ : F)) e).det ≠ 0 := by
  obtain ⟨α₀, hα₀, hdet₀⟩ :=
    exists_units_lacunaryVandermonde_det_ne_zero (F := F) e he (by omega)
  obtain ⟨α, hα, hagree⟩ := exists_units_extend_of_lt_card hKN α₀ hα₀ (by omega)
  refine ⟨α, hα, ?_⟩
  have hfun : (fun i : Fin K ↦ (α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ : F)) =
      fun i : Fin K ↦ (α₀ i : F) := by
    ext i
    rw [hagree i]
  rwa [hfun]

/-- Given `K ≤ N` and a strictly increasing exponent sequence `e : Fin K → ℕ` over an infinite
field `F`, there exist `N` pairwise distinct nonzero nodes `α : Fin N → Fˣ` whose top `K × K`
lacunary Vandermonde block has nonzero determinant. -/
theorem exists_units_lacunaryVandermonde_det_ne_zero_of_le_of_infinite {F : Type*} [Field F]
    [Infinite F] {K N : ℕ} (hKN : K ≤ N) (e : Fin K → ℕ) (he : StrictMono e) :
    ∃ α : Fin N → Fˣ, Function.Injective α ∧
      (lacunaryVandermonde
        (fun i : Fin K ↦ (α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ : F)) e).det ≠ 0 := by
  obtain ⟨α₀, hα₀, hdet₀⟩ :=
    exists_units_lacunaryVandermonde_det_ne_zero_of_infinite (F := F) e he
  obtain ⟨α, hα, hagree⟩ := exists_units_extend_of_infinite hKN α₀ hα₀
  refine ⟨α, hα, ?_⟩
  have hfun : (fun i : Fin K ↦ (α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ : F)) =
      fun i : Fin K ↦ (α₀ i : F) := by
    ext i
    rw [hagree i]
  rwa [hfun]

/-- Unified existence of `N ≥ K` pairwise distinct nonzero evaluation nodes `α : Fin N → Fˣ`
with nonsingular top `K × K` lacunary Vandermonde block over any field `F` (finite or infinite)
satisfying
`((N + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) : ℕ) : ENat) <`
`ENat.card F`. -/
theorem exists_units_lacunaryVandermonde_det_ne_zero_of_le_enatCard {F : Type*} [Field F]
    {K N : ℕ} (hKN : K ≤ N) (e : Fin K → ℕ) (he : StrictMono e)
    (hcard :
      ((N + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) : ℕ) : ENat) <
        ENat.card F) :
    ∃ α : Fin N → Fˣ, Function.Injective α ∧
      (lacunaryVandermonde
        (fun i : Fin K ↦ (α ⟨i.1, Nat.lt_of_lt_of_le i.2 hKN⟩ : F)) e).det ≠ 0 := by
  cases finite_or_infinite F with
  | inl _ =>
    let _ := Fintype.ofFinite F
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hcard
    exact exists_units_lacunaryVandermonde_det_ne_zero_of_le hKN e he hcard
  | inr _ =>
    exact exists_units_lacunaryVandermonde_det_ne_zero_of_le_of_infinite hKN e he

/-- Unified existence of `K` pairwise distinct nonzero evaluation nodes `α : Fin K → Fˣ`
making `lacunaryVandermonde (fun i ↦ (α i : F)) e` nonsingular over any field `F` (finite or
infinite) satisfying
`((K + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) : ℕ) : ENat) <`
`ENat.card F`. -/
theorem exists_units_lacunaryVandermonde_det_ne_zero_enatCard {F : Type*} [Field F]
    {K : ℕ} (e : Fin K → ℕ) (he : StrictMono e)
    (hcard :
      ((K + (if h : 0 < K then e ⟨K - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0) : ℕ) : ENat) <
        ENat.card F) :
    ∃ α : Fin K → Fˣ,
      Function.Injective α ∧ (lacunaryVandermonde (fun i ↦ (α i : F)) e).det ≠ 0 :=
  exists_units_lacunaryVandermonde_det_ne_zero_of_le_enatCard le_rfl e he hcard

end Existence

end PaperLib.Matrix
