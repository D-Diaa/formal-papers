/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# General Linear Groups over Singleton Index Types and Rank One

This module constructs the canonical multiplicative group isomorphism `GL ι R ≃* Rˣ` for any
singleton index type `[Unique ι] [DecidableEq ι]` over any `[Semiring R]`, sending an invertible
matrix to its unique entry with inverse `Matrix.GeneralLinearGroup.scalar ι`, together with its
rank-one specialization `GL (Fin 1) R ≃* Rˣ`. Over commutative rings, the isomorphism agrees with
`Matrix.GeneralLinearGroup.det` and is natural with respect to ring homomorphisms
`Matrix.GeneralLinearGroup.map`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.GeneralLinearGroup.uniqueEquivUnits`: canonical multiplicative isomorphism
  `GL ι R ≃* Rˣ` for `[Unique ι] [DecidableEq ι]` and `[Semiring R]`.
- `PaperLib.Matrix.GeneralLinearGroup.finOneEquivUnits`: rank-one specialization
  `GL (Fin 1) R ≃* Rˣ`.

## Main results

- `PaperLib.Matrix.GeneralLinearGroup.coe_uniqueEquivUnits_apply`,
  `PaperLib.Matrix.GeneralLinearGroup.uniqueEquivUnits_symm_apply`,
  `PaperLib.Matrix.GeneralLinearGroup.uniqueEquivUnits_scalar`,
  `PaperLib.Matrix.GeneralLinearGroup.scalar_uniqueEquivUnits`: evaluation and scalar-inverse
  identities for `uniqueEquivUnits`.
- `PaperLib.Matrix.GeneralLinearGroup.uniqueEquivUnits_apply_eq_det`,
  `PaperLib.Matrix.GeneralLinearGroup.det_eq_uniqueEquivUnits`,
  `PaperLib.Matrix.GeneralLinearGroup.uniqueEquivUnits_map`: identification with `det` and
  naturality under `Matrix.GeneralLinearGroup.map` over commutative rings.
- `PaperLib.Matrix.GeneralLinearGroup.coe_finOneEquivUnits_apply`,
  `PaperLib.Matrix.GeneralLinearGroup.finOneEquivUnits_symm_apply`,
  `PaperLib.Matrix.GeneralLinearGroup.finOneEquivUnits_scalar`,
  `PaperLib.Matrix.GeneralLinearGroup.scalar_finOneEquivUnits`,
  `PaperLib.Matrix.GeneralLinearGroup.finOneEquivUnits_apply`,
  `PaperLib.Matrix.GeneralLinearGroup.det_eq_finOneEquivUnits`,
  `PaperLib.Matrix.GeneralLinearGroup.finOneEquivUnits_map`: corresponding rank-one identities.

## References

- S. Lang, *Algebra*, 3rd ed., Springer, New York, 2002, Chapter XIII.
  DOI: `10.1007/978-1-4613-0041-0`, ISBN: `978-0-387-95385-4`.

## Tags

general linear group, units, rank one, unique index type, determinant, matrix group
-/

public section

namespace PaperLib.Matrix.GeneralLinearGroup

/-- The canonical multiplicative group isomorphism `GL ι R ≃* Rˣ` for a singleton index type `ι`
over any semiring `R`, extracting the unique matrix entry `(g : Matrix ι ι R) default default`
with inverse `Matrix.GeneralLinearGroup.scalar ι`. -/
def uniqueEquivUnits (ι : Type*) [Unique ι] [DecidableEq ι] (R : Type*) [Semiring R] :
    GL ι R ≃* Rˣ where
  toFun g :=
    { val := (g : Matrix ι ι R) default default
      inv := (↑g⁻¹ : Matrix ι ι R) default default
      val_inv := by
        have h : ((g : Matrix ι ι R) * (↑g⁻¹ : Matrix ι ι R)) default default = 1 := by
          rw [Units.mul_inv]
          simp
        simpa [Matrix.mul_apply, Fintype.sum_unique] using h
      inv_val := by
        have h : ((↑g⁻¹ : Matrix ι ι R) * (g : Matrix ι ι R)) default default = 1 := by
          rw [Units.inv_mul]
          simp
        simpa [Matrix.mul_apply, Fintype.sum_unique] using h }
  invFun := Matrix.GeneralLinearGroup.scalar ι
  left_inv g := by
    ext i j
    simp [Subsingleton.elim i default, Subsingleton.elim j default]
  right_inv u := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [Matrix.mul_apply]

section UniqueSemiring

variable {ι : Type*} [Unique ι] [DecidableEq ι] {R : Type*} [Semiring R]

/-- The underlying ring element of `uniqueEquivUnits ι R g` is the unique matrix entry
`g default default`. -/
@[simp, grind =]
theorem coe_uniqueEquivUnits_apply (g : GL ι R) :
    (uniqueEquivUnits ι R g : R) = g default default := by
  simp only [uniqueEquivUnits, MulEquiv.coe_mk, Equiv.coe_fn_mk]

/-- The inverse of `uniqueEquivUnits ι R` is `Matrix.GeneralLinearGroup.scalar ι`. -/
@[simp, grind =]
theorem uniqueEquivUnits_symm_apply (u : Rˣ) :
    (uniqueEquivUnits ι R).symm u = Matrix.GeneralLinearGroup.scalar ι u := by
  simp only [uniqueEquivUnits, MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_symm_mk]

/-- Evaluating `uniqueEquivUnits ι R` on a scalar matrix recovers the underlying unit. -/
@[simp, grind =]
theorem uniqueEquivUnits_scalar (u : Rˣ) :
    uniqueEquivUnits ι R (Matrix.GeneralLinearGroup.scalar ι u) = u :=
  (uniqueEquivUnits ι R).apply_symm_apply u

/-- Embedding `uniqueEquivUnits ι R g` as a scalar matrix recovers `g`. -/
@[simp, grind =]
theorem scalar_uniqueEquivUnits (g : GL ι R) :
    Matrix.GeneralLinearGroup.scalar ι (uniqueEquivUnits ι R g) = g :=
  (uniqueEquivUnits ι R).symm_apply_apply g

end UniqueSemiring

section UniqueCommRing

variable {ι : Type*} [Unique ι] [DecidableEq ι] {R S : Type*} [CommRing R] [CommRing S]

/-- Over a commutative ring, `uniqueEquivUnits ι R` agrees with the determinant `g.det`. -/
theorem uniqueEquivUnits_apply_eq_det (g : GL ι R) :
    uniqueEquivUnits ι R g = g.det := by
  ext
  simp [Matrix.det_unique]

/-- Over a commutative ring, the determinant `g.det` on `GL ι R` equals
`uniqueEquivUnits ι R g`. -/
theorem det_eq_uniqueEquivUnits (g : GL ι R) :
    g.det = uniqueEquivUnits ι R g :=
  (uniqueEquivUnits_apply_eq_det g).symm

/-- `uniqueEquivUnits` is natural with respect to ring homomorphisms `f : R →+* S`. -/
theorem uniqueEquivUnits_map (f : R →+* S) (g : GL ι R) :
    uniqueEquivUnits ι S (Matrix.GeneralLinearGroup.map f g) =
      Units.map f.toMonoidHom (uniqueEquivUnits ι R g) := by
  ext
  simp

end UniqueCommRing

/-- The canonical multiplicative group isomorphism `GL (Fin 1) R ≃* Rˣ` over any semiring `R`,
specializing `uniqueEquivUnits` to `ι = Fin 1`. -/
def finOneEquivUnits (R : Type*) [Semiring R] : GL (Fin 1) R ≃* Rˣ :=
  uniqueEquivUnits (Fin 1) R

section FinOneSemiring

variable {R : Type*} [Semiring R]

/-- The underlying ring element of `finOneEquivUnits R g` is the `(0, 0)`-entry `g 0 0`. -/
@[simp, grind =]
theorem coe_finOneEquivUnits_apply (g : GL (Fin 1) R) :
    (finOneEquivUnits R g : R) = g 0 0 := by
  rw [finOneEquivUnits]
  exact coe_uniqueEquivUnits_apply g

/-- The inverse of `finOneEquivUnits R` is `Matrix.GeneralLinearGroup.scalar (Fin 1)`. -/
@[simp, grind =]
theorem finOneEquivUnits_symm_apply (u : Rˣ) :
    (finOneEquivUnits R).symm u = Matrix.GeneralLinearGroup.scalar (Fin 1) u := by
  rw [finOneEquivUnits]
  exact uniqueEquivUnits_symm_apply u

/-- Evaluating `finOneEquivUnits R` on a `1 × 1` scalar matrix recovers the underlying unit. -/
@[simp, grind =]
theorem finOneEquivUnits_scalar (u : Rˣ) :
    finOneEquivUnits R (Matrix.GeneralLinearGroup.scalar (Fin 1) u) = u := by
  rw [finOneEquivUnits]
  exact uniqueEquivUnits_scalar u

/-- Embedding `finOneEquivUnits R g` as a `1 × 1` scalar matrix recovers `g`. -/
@[simp, grind =]
theorem scalar_finOneEquivUnits (g : GL (Fin 1) R) :
    Matrix.GeneralLinearGroup.scalar (Fin 1) (finOneEquivUnits R g) = g := by
  rw [finOneEquivUnits]
  exact scalar_uniqueEquivUnits g

end FinOneSemiring

section FinOneCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Over a commutative ring, `finOneEquivUnits R g` equals the determinant `g.det`. -/
theorem finOneEquivUnits_apply (g : GL (Fin 1) R) :
    finOneEquivUnits R g = g.det :=
  uniqueEquivUnits_apply_eq_det g

/-- Over a commutative ring, the determinant `g.det` on `GL (Fin 1) R` equals
`finOneEquivUnits R g`. -/
theorem det_eq_finOneEquivUnits (g : GL (Fin 1) R) :
    g.det = finOneEquivUnits R g :=
  det_eq_uniqueEquivUnits g

/-- `finOneEquivUnits` is natural with respect to ring homomorphisms `f : R →+* S`. -/
theorem finOneEquivUnits_map (f : R →+* S) (g : GL (Fin 1) R) :
    finOneEquivUnits S (Matrix.GeneralLinearGroup.map f g) =
      Units.map f.toMonoidHom (finOneEquivUnits R g) :=
  uniqueEquivUnits_map f g

end FinOneCommRing

end PaperLib.Matrix.GeneralLinearGroup
