/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Basic
public import TauCeti.KnotTheory.Burau.Basic

/-!
# Elementary Two-by-Two Unreduced Burau Block, Rank-One Defect, and Two-Strand Braid Representation

This module develops the elementary `2 × 2` unreduced Burau block
`KnotTheory.burauTwoBlock`, its rank-one Temperley–Lieb defect
`KnotTheory.burauTwoDefect`, its formal inverse block
`KnotTheory.burauTwoBlockInv`, and the resulting `2`-strand Temperley–Lieb and Artin braid
representations:

1. **Elementary `2 × 2` unreduced Burau block, defect, and formal inverse**: explicit `2 × 2`
   matrices `burauTwoBlock t` (`[[1 - t, t], [1, 0]]`), `burauTwoDefect t = 1 - burauTwoBlock t`
   (`[[t, -t], [-1, 1]]`), and `burauTwoBlockInv tInv` (`[[0, 1], [tInv, 1 - tInv]]`) over any ring,
   with complete `@[simp, grind =]` entry evaluation APIs, identification with
   `TauCeti.KnotTheory.burauMatrix` and outer product `Matrix.vecMulVec` on `n = 2` strands, and
   entrywise ring-homomorphism naturality.
2. **Invariant vectors, trace, determinant, and Hecke / Temperley–Lieb quadratic relations**:
   non-identity over nontrivial rings (`burauTwoBlock_ne_one`), invariant column vector `(1, 1)`
   and constant column vectors, invariant geometric row covector `(1, t)`, trace formulas
   `trace (burauTwoBlock t) = 1 - t` and `trace (burauTwoDefect t) = 1 + t`, determinant formulas
   `det (burauTwoBlock t) = -t` and `det (burauTwoDefect t) = 0`, quadratic Hecke / Cayley–Hamilton
   identities `burauTwoBlock t ^ 2 = (1 - t) • burauTwoBlock t + t • 1` and
   `(burauTwoBlock t - 1) * (burauTwoBlock t + t • 1) = 0`, single-generator Temperley–Lieb scaling
   `burauTwoDefect t ^ 2 = (1 + t) • burauTwoDefect t`, and the induced `2`-strand `R`-algebra
   homomorphism
   `burauDefectTwoStrandRep t : TemperleyLieb R (1 + t) 2 →ₐ[R] Matrix (Fin 2) (Fin 2) R`.
3. **Explicit two-sided inverse, invertibility, and `2`-strand Burau representation**:
   two-sided inverse laws `burauTwoBlock t * burauTwoBlockInv tInv = 1` and
   `burauTwoBlockInv tInv * burauTwoBlock t = 1` whenever `t * tInv = 1`, sharp unit equivalence
   `IsUnit (burauTwoBlock t) ↔ IsUnit t`, general linear group lift `burauTwoBlockGL t`, nonsingular
   matrix inverse `(burauTwoBlock (t : R))⁻¹ = burauTwoBlockInv ((t⁻¹ : Rˣ) : R)`, unique `2`-strand
   braid representation `burauTwoRep t : BraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R`
   agreeing with `burau 2 t`, and concrete positive and negative unit witnesses over `ℤ`.

## Main declarations

* `KnotTheory.burauTwoBlock`: elementary `2 × 2` unreduced Burau matrix
  `[[1 - t, t], [1, 0]]`.
* `KnotTheory.burauTwoDefect`: rank-one Temperley–Lieb defect `1 - burauTwoBlock t`.
* `KnotTheory.burauTwoBlockInv`: formal inverse `2 × 2` matrix `[[0, 1], [tInv, 1 - tInv]]`.
* `KnotTheory.burauMatrix_two_zero`, `KnotTheory.burauMatrix_two`,
  `KnotTheory.burauTwoDefect_eq_vecMulVec`: identification with `burauMatrix` and rank-one
  outer product on `2` strands.
* `KnotTheory.burauTwoBlock_mul_self`, `KnotTheory.burauTwoBlock_sq`,
  `KnotTheory.burauTwoBlock_hecke`: quadratic Hecke / Cayley–Hamilton identities.
* `KnotTheory.burauTwoDefect_mul_self`, `KnotTheory.burauTwoDefect_sq`,
  `KnotTheory.burauDefectTwoStrandRep`: Temperley–Lieb quadratic scaling of
  `burauTwoDefect t` and induced `2`-strand Temperley–Lieb representation at loop parameter
  `1 + t`.
* `KnotTheory.burauTwoBlock_mul_burauTwoBlockInv`,
  `KnotTheory.burauTwoBlockInv_mul_burauTwoBlock`,
  `KnotTheory.isUnit_burauTwoBlock_iff`, `KnotTheory.inv_burauTwoBlock`: explicit
  two-sided inverse, unit characterization, and nonsingular inverse formula.
* `KnotTheory.burauTwoBlockGL`, `KnotTheory.burauTwoRep`,
  `KnotTheory.burauTwoRep_unique`, `KnotTheory.burauTwoRep_eq_burau`: general linear
  group lift and unique `2`-strand braid representation matching `burau 2 t`.
* `KnotTheory.isUnit_burauTwoBlock_one_int`,
  `KnotTheory.not_isUnit_burauTwoBlock_two_int`: non-vacuity unit witnesses over `ℤ`.
-/

@[expose] public section

open Matrix

namespace KnotTheory

open TauCeti TauCeti.TemperleyLieb TauCeti.KnotTheory

/-! ### 1. Elementary `2 × 2` Burau block, rank-one defect, and formal inverse -/

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- The elementary unreduced `2 × 2` Burau block `[[1 - t, t], [1, 0]]` at parameter `t : R`. -/
def burauTwoBlock (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 - t
    | ⟨0, _⟩, ⟨1, _⟩ => t
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Defining formula for `KnotTheory.burauTwoBlock`. -/
theorem burauTwoBlock_def (t : R) :
    burauTwoBlock t = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 - t
      | ⟨0, _⟩, ⟨1, _⟩ => t
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 0 := rfl

/-- The `(0, 0)`-entry of `burauTwoBlock t` is `1 - t`. -/
@[simp, grind =]
theorem burauTwoBlock_apply_zero_zero (t : R) : burauTwoBlock t 0 0 = 1 - t := rfl

/-- The `(0, 1)`-entry of `burauTwoBlock t` is `t`. -/
@[simp, grind =]
theorem burauTwoBlock_apply_zero_one (t : R) : burauTwoBlock t 0 1 = t := rfl

/-- The `(1, 0)`-entry of `burauTwoBlock t` is `1`. -/
@[simp, grind =]
theorem burauTwoBlock_apply_one_zero (t : R) : burauTwoBlock t 1 0 = 1 := rfl

/-- The `(1, 1)`-entry of `burauTwoBlock t` is `0`. -/
@[simp, grind =]
theorem burauTwoBlock_apply_one_one (t : R) : burauTwoBlock t 1 1 = 0 := rfl

/-- The rank-one Temperley–Lieb defect `1 - burauTwoBlock t = [[t, -t], [-1, 1]]` of the elementary
`2 × 2` Burau block. -/
def burauTwoDefect (t : R) : Matrix (Fin 2) (Fin 2) R := 1 - burauTwoBlock t

/-- Defining identity `burauTwoDefect t = 1 - burauTwoBlock t`. -/
theorem burauTwoDefect_def (t : R) : burauTwoDefect t = 1 - burauTwoBlock t := rfl

/-- Subtracting the defect `burauTwoDefect t` from the `2 × 2` identity recovers
`burauTwoBlock t`. -/
@[simp, grind =]
theorem one_sub_burauTwoDefect (t : R) : 1 - burauTwoDefect t = burauTwoBlock t := by
  rw [burauTwoDefect_def, sub_sub_cancel]

/-- The `(0, 0)`-entry of `burauTwoDefect t` is `t`. -/
@[simp, grind =]
theorem burauTwoDefect_apply_zero_zero (t : R) : burauTwoDefect t 0 0 = t := by
  rw [burauTwoDefect_def, Matrix.sub_apply, Matrix.one_apply_eq, burauTwoBlock_apply_zero_zero,
    sub_sub_cancel]

/-- The `(0, 1)`-entry of `burauTwoDefect t` is `-t`. -/
@[simp, grind =]
theorem burauTwoDefect_apply_zero_one (t : R) : burauTwoDefect t 0 1 = -t := by
  rw [burauTwoDefect_def, Matrix.sub_apply, Matrix.one_apply_ne (by decide),
    burauTwoBlock_apply_zero_one, zero_sub]

/-- The `(1, 0)`-entry of `burauTwoDefect t` is `-1`. -/
@[simp, grind =]
theorem burauTwoDefect_apply_one_zero (t : R) : burauTwoDefect t 1 0 = -1 := by
  rw [burauTwoDefect_def, Matrix.sub_apply, Matrix.one_apply_ne (by decide),
    burauTwoBlock_apply_one_zero, zero_sub]

/-- The `(1, 1)`-entry of `burauTwoDefect t` is `1`. -/
@[simp, grind =]
theorem burauTwoDefect_apply_one_one (t : R) : burauTwoDefect t 1 1 = 1 := by
  rw [burauTwoDefect_def, Matrix.sub_apply, Matrix.one_apply_eq, burauTwoBlock_apply_one_one,
    sub_zero]

/-- The formal `2 × 2` inverse block `[[0, 1], [tInv, 1 - tInv]]` of `burauTwoBlock t` evaluated at
an inverse parameter `tInv : R`. -/
def burauTwoBlockInv (tInv : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => tInv
    | ⟨1, _⟩, ⟨1, _⟩ => 1 - tInv

/-- Defining formula for `KnotTheory.burauTwoBlockInv`. -/
theorem burauTwoBlockInv_def (tInv : R) :
    burauTwoBlockInv tInv = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => tInv
      | ⟨1, _⟩, ⟨1, _⟩ => 1 - tInv := rfl

/-- The `(0, 0)`-entry of `burauTwoBlockInv tInv` is `0`. -/
@[simp, grind =]
theorem burauTwoBlockInv_apply_zero_zero (tInv : R) : burauTwoBlockInv tInv 0 0 = 0 := rfl

/-- The `(0, 1)`-entry of `burauTwoBlockInv tInv` is `1`. -/
@[simp, grind =]
theorem burauTwoBlockInv_apply_zero_one (tInv : R) : burauTwoBlockInv tInv 0 1 = 1 := rfl

/-- The `(1, 0)`-entry of `burauTwoBlockInv tInv` is `tInv`. -/
@[simp, grind =]
theorem burauTwoBlockInv_apply_one_zero (tInv : R) : burauTwoBlockInv tInv 1 0 = tInv := rfl

/-- The `(1, 1)`-entry of `burauTwoBlockInv tInv` is `1 - tInv`. -/
@[simp, grind =]
theorem burauTwoBlockInv_apply_one_one (tInv : R) : burauTwoBlockInv tInv 1 1 = 1 - tInv := rfl

/-! ### 2. Identification on two strands, naturality, invariant vectors, and traces -/

/-- On `n = 2` strands, the elementary unreduced Burau generator matrix at index `0` equals
`burauTwoBlock t`. -/
@[simp, grind =]
theorem burauMatrix_two_zero (t : R) : burauMatrix (n := 2) t 0 = burauTwoBlock t := by
  have hs0 : BraidGroup.strand (n := 2) 0 = 0 := Fin.ext (by simp)
  have hs1 : BraidGroup.strandSucc (n := 2) 0 = 1 := Fin.ext (by simp)
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [hs0] using burauMatrix_apply_strand_strand (n := 2) t 0
  · simpa [hs0, hs1] using burauMatrix_apply_strand_strandSucc (n := 2) t 0
  · simpa [hs0, hs1] using burauMatrix_apply_strandSucc_strand (n := 2) t 0
  · simpa [hs1] using burauMatrix_apply_strandSucc_strandSucc (n := 2) t 0

/-- Every `n = 2` elementary unreduced Burau generator matrix equals `burauTwoBlock t`. -/
theorem burauMatrix_two (t : R) (i : Fin (2 - 1)) :
    burauMatrix (n := 2) t i = burauTwoBlock t := by
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi, burauMatrix_two_zero]

/-- The rank-one defect `burauTwoDefect t` is the outer product of the `n = 2` Burau column
`(t, -1)^T` and Burau row `(1, -1)`. -/
theorem burauTwoDefect_eq_vecMulVec (t : R) :
    burauTwoDefect t = Matrix.vecMulVec (burauCol (n := 2) t 0) (burauRow R (n := 2) 0) := by
  rw [burauTwoDefect_def, ← burauMatrix_two_zero, burauMatrix_def, sub_sub_cancel]

/-- Entrywise application of a ring homomorphism `f : R →+* S` maps `burauTwoBlock t` to
`burauTwoBlock (f t)`. -/
@[simp, grind =]
theorem map_burauTwoBlock (f : R →+* S) (t : R) :
    (burauTwoBlock t).map f = burauTwoBlock (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise application of a ring homomorphism `f : R →+* S` maps `burauTwoDefect t` to
`burauTwoDefect (f t)`. -/
@[simp, grind =]
theorem map_burauTwoDefect (f : R →+* S) (t : R) :
    (burauTwoDefect t).map f = burauTwoDefect (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise application of a ring homomorphism `f : R →+* S` maps `burauTwoBlockInv tInv` to
`burauTwoBlockInv (f tInv)`. -/
@[simp, grind =]
theorem map_burauTwoBlockInv (f : R →+* S) (tInv : R) :
    (burauTwoBlockInv tInv).map f = burauTwoBlockInv (f tInv) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Over a nontrivial ring, `burauTwoBlock t` is never the identity matrix. -/
theorem burauTwoBlock_ne_one [Nontrivial R] (t : R) : burauTwoBlock t ≠ 1 := by
  rw [← burauMatrix_two_zero]
  exact burauMatrix_ne_one t 0

/-- The all-ones column vector `(1 : Fin 2 → R)` is fixed by `burauTwoBlock t`. -/
@[simp, grind =]
theorem burauTwoBlock_mulVec_one (t : R) : burauTwoBlock t *ᵥ (1 : Fin 2 → R) = 1 := by
  rw [← burauMatrix_two_zero, burauMatrix_mulVec_one]

/-- Every constant column vector `(fun _ : Fin 2 ↦ c)` is fixed by `burauTwoBlock t`. -/
@[simp]
theorem burauTwoBlock_mulVec_const (t c : R) :
    burauTwoBlock t *ᵥ (fun _ : Fin 2 ↦ c) = fun _ ↦ c := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_mul]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The explicit column vector `![1, 1]` is fixed by `burauTwoBlock t`. -/
@[simp, grind =]
theorem burauTwoBlock_mulVec_vecCons_one (t : R) :
    burauTwoBlock t *ᵥ ![1, 1] = ![(1 : R), 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The geometric row covector `![1, t]` is fixed under right multiplication by
`burauTwoBlock t`. -/
@[simp, grind =]
theorem vecMul_burauTwoBlock_geom (t : R) :
    ![1, t] ᵥ* burauTwoBlock t = ![1, t] := by
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The geometric power covector `fun k : Fin 2 ↦ t ^ (k : ℕ)` is fixed under right multiplication
by `burauTwoBlock t`. -/
@[simp, grind =]
theorem vecMul_burauTwoBlock_pow (t : R) :
    (fun k : Fin 2 ↦ t ^ (k : ℕ)) ᵥ* burauTwoBlock t = fun k : Fin 2 ↦ t ^ (k : ℕ) := by
  rw [← burauMatrix_two_zero, vecMul_burauMatrix_geom]

/-- The trace of `burauTwoBlock t` is `1 - t`. -/
@[simp, grind =]
theorem trace_burauTwoBlock (t : R) : (burauTwoBlock t).trace = 1 - t := by
  rw [Matrix.trace_fin_two, burauTwoBlock_apply_zero_zero, burauTwoBlock_apply_one_one, add_zero]

/-- The trace of the rank-one defect `burauTwoDefect t` is `1 + t`. -/
@[simp, grind =]
theorem trace_burauTwoDefect (t : R) : (burauTwoDefect t).trace = 1 + t := by
  rw [Matrix.trace_fin_two, burauTwoDefect_apply_zero_zero, burauTwoDefect_apply_one_one,
    add_comm]

end Ring

/-! ### 3. Spectral identities, Temperley–Lieb defect representation, inverse, and `B₂` action -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The determinant of `burauTwoBlock t` is `-t`. -/
@[simp, grind =]
theorem det_burauTwoBlock (t : R) : (burauTwoBlock t).det = -t := by
  rw [← burauMatrix_two_zero, det_burauMatrix]

/-- Product form of the quadratic Cayley–Hamilton / Hecke identity for `burauTwoBlock t`:
`burauTwoBlock t * burauTwoBlock t = (1 - t) • burauTwoBlock t + t • 1`. -/
theorem burauTwoBlock_mul_self (t : R) :
    burauTwoBlock t * burauTwoBlock t = (1 - t) • burauTwoBlock t + t • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub, sub_mul]

/-- Square form of the quadratic Cayley–Hamilton / Hecke identity for `burauTwoBlock t`:
`burauTwoBlock t ^ 2 = (1 - t) • burauTwoBlock t + t • 1`. -/
theorem burauTwoBlock_sq (t : R) :
    burauTwoBlock t ^ 2 = (1 - t) • burauTwoBlock t + t • 1 := by
  rw [sq, burauTwoBlock_mul_self]

/-- Factored Iwahori–Hecke quadratic relation
`(burauTwoBlock t - 1) * (burauTwoBlock t + t • 1) = 0` with eigenvalues `1` and `-t`. -/
theorem burauTwoBlock_hecke (t : R) :
    (burauTwoBlock t - 1) * (burauTwoBlock t + t • 1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sub_mul]

/-- Product form of the single-generator Temperley–Lieb quadratic scaling for `burauTwoDefect t` at
loop parameter `1 + t`. -/
theorem burauTwoDefect_mul_self (t : R) :
    burauTwoDefect t * burauTwoDefect t = (1 + t) • burauTwoDefect t := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Square form of the single-generator Temperley–Lieb quadratic scaling for `burauTwoDefect t` at
loop parameter `1 + t`. -/
theorem burauTwoDefect_sq (t : R) :
    burauTwoDefect t ^ 2 = (1 + t) • burauTwoDefect t := by
  rw [sq, burauTwoDefect_mul_self]

/-- The rank-one defect `burauTwoDefect t` has determinant `0`. -/
@[simp, grind =]
theorem det_burauTwoDefect (t : R) : (burauTwoDefect t).det = 0 := by
  simp [Matrix.det_fin_two]

/-- The `2`-strand Temperley–Lieb `R`-algebra representation of loop parameter `1 + t` sending the
unique generator `e (1 + t) 0` to `burauTwoDefect t`. -/
def burauDefectTwoStrandRep (t : R) :
    TemperleyLieb R (1 + t) 2 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  TemperleyLieb.lift (fun _ ↦ burauTwoDefect t)
    (fun _ ↦ burauTwoDefect_mul_self t)
    (fun h ↦ by omega)
    (fun h ↦ by omega)

/-- Defining formula for `KnotTheory.burauDefectTwoStrandRep`. -/
theorem burauDefectTwoStrandRep_def (t : R) :
    burauDefectTwoStrandRep t =
      TemperleyLieb.lift (fun _ ↦ burauTwoDefect t)
        (fun _ ↦ burauTwoDefect_mul_self t)
        (fun h ↦ by omega)
        (fun h ↦ by omega) := rfl

/-- `burauDefectTwoStrandRep t` maps every `2`-strand Temperley–Lieb generator `e (1 + t) i` to
`burauTwoDefect t`. -/
@[simp, grind =]
theorem burauDefectTwoStrandRep_e (t : R) (i : Fin (2 - 1)) :
    burauDefectTwoStrandRep t (TemperleyLieb.e (1 + t) i) = burauTwoDefect t :=
  TemperleyLieb.lift_e _ _ _ _ i

/-- Right-inverse identity `burauTwoBlock t * burauTwoBlockInv tInv = 1` whenever
`t * tInv = 1`. -/
theorem burauTwoBlock_mul_burauTwoBlockInv {t tInv : R} (ht : t * tInv = 1) :
    burauTwoBlock t * burauTwoBlockInv tInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub, ht]

/-- Left-inverse identity `burauTwoBlockInv tInv * burauTwoBlock t = 1` whenever `t * tInv = 1`. -/
theorem burauTwoBlockInv_mul_burauTwoBlock {t tInv : R} (ht : t * tInv = 1) :
    burauTwoBlockInv tInv * burauTwoBlock t = 1 := by
  have ht' : tInv * t = 1 := by rwa [mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub, ht']

/-- `burauTwoBlock t` is a unit in `Matrix (Fin 2) (Fin 2) R` if and only if `t` is a unit in
`R`. -/
@[simp, grind =]
theorem isUnit_burauTwoBlock_iff (t : R) : IsUnit (burauTwoBlock t) ↔ IsUnit t := by
  rw [Matrix.isUnit_iff_isUnit_det, det_burauTwoBlock, IsUnit.neg_iff]

/-- The elementary `2 × 2` Burau block at a unit `t : Rˣ` packaged as an element of
`Matrix.GeneralLinearGroup (Fin 2) R` with explicit inverse `burauTwoBlockInv ↑t⁻¹`. -/
def burauTwoBlockGL (t : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := burauTwoBlock (t : R)
  inv := burauTwoBlockInv ((t⁻¹ : Rˣ) : R)
  val_inv := burauTwoBlock_mul_burauTwoBlockInv (Units.mul_inv t)
  inv_val := burauTwoBlockInv_mul_burauTwoBlock (Units.mul_inv t)

/-- Underlying `2 × 2` matrix of `burauTwoBlockGL t` is `burauTwoBlock (t : R)`. -/
@[simp, grind =]
theorem coe_burauTwoBlockGL (t : Rˣ) :
    (burauTwoBlockGL t : Matrix (Fin 2) (Fin 2) R) = burauTwoBlock (t : R) := rfl

/-- Underlying `2 × 2` matrix of `(burauTwoBlockGL t)⁻¹` is
`burauTwoBlockInv ((t⁻¹ : Rˣ) : R)`. -/
@[simp, grind =]
theorem coe_burauTwoBlockGL_inv (t : Rˣ) :
    (↑(burauTwoBlockGL t)⁻¹ : Matrix (Fin 2) (Fin 2) R) = burauTwoBlockInv ((t⁻¹ : Rˣ) : R) := rfl

/-- `burauTwoBlockGL t` coincides with the `n = 2` general linear Burau generator `burauGL t 0`. -/
theorem burauTwoBlockGL_eq_burauGL (t : Rˣ) :
    burauTwoBlockGL t = burauGL (n := 2) t 0 := by
  apply Units.ext
  rw [coe_burauTwoBlockGL, coe_burauGL, burauMatrix_two_zero]

/-- The nonsingular matrix inverse of `burauTwoBlock (t : R)` for `t : Rˣ` is
`burauTwoBlockInv ((t⁻¹ : Rˣ) : R)`. -/
@[simp, grind =]
theorem inv_burauTwoBlock (t : Rˣ) :
    (burauTwoBlock (t : R))⁻¹ = burauTwoBlockInv ((t⁻¹ : Rˣ) : R) :=
  Matrix.inv_eq_right_inv (burauTwoBlock_mul_burauTwoBlockInv (Units.mul_inv t))

/-- The `2`-strand unreduced Burau representation
`BraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R` induced directly by sending
`BraidGroup.sigma 0` to `burauTwoBlockGL t`. -/
def burauTwoRep (t : Rˣ) : BraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  BraidGroup.lift (fun _ ↦ burauTwoBlockGL t) (fun h ↦ by omega) (fun h ↦ by omega)

/-- Defining formula for `KnotTheory.burauTwoRep`. -/
theorem burauTwoRep_def (t : Rˣ) :
    burauTwoRep t =
      BraidGroup.lift (fun _ ↦ burauTwoBlockGL t) (fun h ↦ by omega) (fun h ↦ by omega) := rfl

/-- `burauTwoRep t` sends the unique elementary generator `BraidGroup.sigma 0` to
`burauTwoBlockGL t`. -/
@[simp, grind =]
theorem burauTwoRep_sigma_zero (t : Rˣ) :
    burauTwoRep t (BraidGroup.sigma 0) = burauTwoBlockGL t :=
  BraidGroup.lift_sigma _ _ _ 0

/-- Under `burauTwoRep t`, the inverse generator `(BraidGroup.sigma 0)⁻¹` acts by
`burauTwoBlockInv ((t⁻¹ : Rˣ) : R)`. -/
@[grind =]
theorem coe_burauTwoRep_sigma_zero_inv (t : Rˣ) :
    (↑(burauTwoRep t (BraidGroup.sigma 0)⁻¹) : Matrix (Fin 2) (Fin 2) R) =
      burauTwoBlockInv ((t⁻¹ : Rˣ) : R) := by
  rw [map_inv, burauTwoRep_sigma_zero, coe_burauTwoBlockGL_inv]

/-- Any group homomorphism `BraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R` sending
`BraidGroup.sigma 0` to `burauTwoBlockGL t` equals `burauTwoRep t`. -/
theorem burauTwoRep_unique (t : Rˣ)
    {ρ : BraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R}
    (hρ : ρ (BraidGroup.sigma 0) = burauTwoBlockGL t) :
    ρ = burauTwoRep t := by
  refine BraidGroup.hom_ext fun i ↦ ?_
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi, hρ, burauTwoRep_sigma_zero]

/-- `burauTwoRep t` coincides with the `n = 2` unreduced Burau representation `burau 2 t`. -/
theorem burauTwoRep_eq_burau (t : Rˣ) : burauTwoRep t = burau 2 t := by
  symm
  apply burauTwoRep_unique
  rw [burau_sigma, burauTwoBlockGL_eq_burauGL]

/-! ### 4. Concrete integer non-vacuity witnesses -/

/-- Positive unit witness over `ℤ`: `burauTwoBlock (1 : ℤ)` is a unit in
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem isUnit_burauTwoBlock_one_int : IsUnit (burauTwoBlock (1 : ℤ)) := by
  rw [isUnit_burauTwoBlock_iff]
  exact isUnit_one

/-- Negative unit witness over `ℤ`: `burauTwoBlock (2 : ℤ)` is not a unit in
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem not_isUnit_burauTwoBlock_two_int : ¬ IsUnit (burauTwoBlock (2 : ℤ)) := by
  rw [isUnit_burauTwoBlock_iff, Int.isUnit_iff]
  omega

end CommRing

end KnotTheory
