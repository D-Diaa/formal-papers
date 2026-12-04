/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pseudo-Symmetric Matrices, Pseudo-Orthogonal Matrices, and Real-Symmetric Similarity

Algebraic and spectral theory for `η`-pseudo-symmetric and `ζ`-pseudo-orthogonal square matrices:

1. **Pseudo-symmetric matrices (`Matrix.IsPseudoSymmetric`)**: invertible metrics `η` satisfying
   `η * A = Aᵀ * η`, algebraic closure (`0`, `1`, `+`, `-`, `•`, powers, `Polynomial.aeval`),
   transposition and inverse-metric duality, similarity covariance under metric congruence, and
   `η`-orthogonality of eigenvectors with distinct eigenvalues.
2. **Pseudo-orthogonal matrices (`Matrix.IsPseudoOrthogonal`)**: metric-preserving transformations
   `Aᵀ * ζ * A = ζ`, reduction to `Matrix.orthogonalGroup` at `ζ = 1`, monoid/group closure under
   invertible metrics (`IsUnit`, `A⁻¹`, `A.det ^ 2 = 1`), and dual-metric transposition.
3. **Congruence-similarity constructions**: pseudo-orthogonality of `G⁻¹ * B * G` and
   `G * B * G⁻¹` for `B ∈ orthogonalGroup ι R` with explicit inverse-metric identity
   `G⁻¹ᵀ * G⁻¹ = (G * Gᵀ)⁻¹`, and pseudo-symmetry of matrices diagonalized or symmetrized by a
   unit `P` with respect to `P⁻¹ᵀ * P⁻¹`.
4. **Real spectrum via similarity to a real symmetric matrix**: lifting `Matrix.IsSimilar` from
   `ℝ` to `ℂ`, exact real factorization of the characteristic polynomial, complex splitting, real
   eigenvalues and spectrum, and explicit orthogonal diagonalizers `P * D` (`D ∈ orthogonalGroup`).
5. **Non-vacuity and sharpness witnesses (`Fin 2`)**: non-symmetric diagonalizable
   pseudo-symmetric matrix, non-orthogonal pseudo-orthogonal matrix, degenerate non-unit metrics,
   and an indefinite pseudo-symmetric matrix with non-real spectrum.

## Main declarations

* `Matrix.IsPseudoSymmetric`, `Matrix.isPseudoSymmetric_def`, `Matrix.isPseudoSymmetric_iff`,
  `Matrix.isPseudoSymmetric_units_iff`, `Matrix.isPseudoSymmetric_iff_mul_inv`,
  `Matrix.isPseudoSymmetric_one_iff`, `Matrix.IsSymm.isPseudoSymmetric_one`,
  `Matrix.isPseudoSymmetric_iff_mul_nonsing_inv`, `Matrix.IsPseudoSymmetric.pow`,
  `Matrix.IsPseudoSymmetric.aeval`, `Matrix.IsPseudoSymmetric.inv_transpose`,
  `Matrix.IsPseudoSymmetric.inv_transpose_of_isSymm`, `Matrix.IsPseudoSymmetric.conj`,
  `Matrix.IsPseudoSymmetric.dotProduct_mulVec_eq_zero_of_ne`.
* `Matrix.IsPseudoOrthogonal`, `Matrix.isPseudoOrthogonal_def`, `Matrix.isPseudoOrthogonal_iff`,
  `Matrix.isPseudoOrthogonal_one_iff`, `Matrix.IsPseudoOrthogonal.one`,
  `Matrix.IsPseudoOrthogonal.mul`, `Matrix.IsPseudoOrthogonal.isUnit`,
  `Matrix.IsPseudoOrthogonal.inv`.
* `Matrix.inv_transpose_mul_inv_eq_inv_mul_transpose`,
  `Matrix.isPseudoOrthogonal_conj_of_orthogonal`,
  `Matrix.isPseudoOrthogonal_conj_inv_of_orthogonal`,
  `Matrix.isPseudoSymmetric_of_conj_isSymm`, `Matrix.isPseudoSymmetric_of_conj_diagonal`,
  `Matrix.inv_mul_transpose_mul_self_eq_transpose_of_conj_diagonal`.
* `Matrix.IsSimilar.map_complex`, `Matrix.IsSymm.isHermitian_ofReal`,
  `Matrix.IsSimilar.charpoly_eq_real_prod_of_isSymm`,
  `Matrix.IsSimilar.splits_charpoly_map_ofReal_of_isSymm`,
  `Matrix.IsSimilar.spectrum_complex_im_eq_zero_of_isSymm`,
  `Matrix.IsSimilar.eigenvalue_im_eq_zero_of_isSymm`,
  `Matrix.IsSimilar.exists_diagonalizer_of_isSymm`.
* `Matrix.exists_isPseudoSymmetric_not_isSymm_fin_two`,
  `Matrix.exists_isPseudoOrthogonal_not_orthogonal_fin_two`,
  `Matrix.not_isPseudoSymmetric_zero`,
  `Matrix.exists_nonzero_not_isUnit_mul_eq_transpose_mul_fin_two`,
  `Matrix.exists_isPseudoSymmetric_indefinite_nonreal_spectrum_fin_two`.
-/

public section

open scoped Polynomial

namespace Matrix

/-! ### 1. Pseudo-symmetric matrices (`Matrix.IsPseudoSymmetric`) -/

section IsPseudoSymmetric

section Semiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- A square matrix `A : Matrix ι ι R` is **`η`-pseudo-symmetric** if `η` is a unit and
`η * A = Aᵀ * η`. -/
def IsPseudoSymmetric (η A : Matrix ι ι R) : Prop :=
  IsUnit η ∧ η * A = Aᵀ * η

/-- Definitional expansion of `Matrix.IsPseudoSymmetric`. -/
theorem isPseudoSymmetric_def (η A : Matrix ι ι R) :
    IsPseudoSymmetric η A ↔ IsUnit η ∧ η * A = Aᵀ * η :=
  Iff.rfl

/-- Characterization of `Matrix.IsPseudoSymmetric`. -/
@[simp, grind =]
theorem isPseudoSymmetric_iff {η A : Matrix ι ι R} :
    IsPseudoSymmetric η A ↔ IsUnit η ∧ η * A = Aᵀ * η :=
  Iff.rfl

/-- Extracting invertibility of the metric `η` from `Matrix.IsPseudoSymmetric η A`. -/
theorem IsPseudoSymmetric.isUnit {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) : IsUnit η :=
  (isPseudoSymmetric_iff.mp h).1

/-- Extracting the intertwining relation `η * A = Aᵀ * η` from `Matrix.IsPseudoSymmetric η A`. -/
theorem IsPseudoSymmetric.mul_eq {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    η * A = Aᵀ * η :=
  (isPseudoSymmetric_iff.mp h).2

/-- Characterization of `Matrix.IsPseudoSymmetric` when the metric is given as a unit
`η : (Matrix ι ι R)ˣ`. -/
theorem isPseudoSymmetric_units_iff (η : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    IsPseudoSymmetric η.val A ↔ η.val * A * η.inv = Aᵀ := by
  rw [isPseudoSymmetric_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨η.isUnit, ?_⟩⟩
  · calc
      η.val * A * η.inv = (Aᵀ * η.val) * η.inv := by rw [h]
      _ = Aᵀ * (η.val * η.inv) := by rw [mul_assoc]
      _ = Aᵀ := by rw [η.val_inv, mul_one]
  · calc
      η.val * A = (η.val * A) * (η.inv * η.val) := by rw [η.inv_val, mul_one]
      _ = (η.val * A * η.inv) * η.val := by simp only [mul_assoc]
      _ = Aᵀ * η.val := by rw [h]

/-- Characterization of `Matrix.IsPseudoSymmetric` for an invertible metric `η` in terms of the
unit inverse `hη.unit.inv`. -/
theorem isPseudoSymmetric_iff_mul_inv {η A : Matrix ι ι R} (hη : IsUnit η) :
    IsPseudoSymmetric η A ↔ η * A * hη.unit.inv = Aᵀ := by
  have hspec : hη.unit.val = η := hη.unit_spec
  simpa [hspec] using isPseudoSymmetric_units_iff hη.unit A

/-- A matrix is `1`-pseudo-symmetric if and only if it is symmetric. -/
theorem isPseudoSymmetric_one_iff (A : Matrix ι ι R) :
    IsPseudoSymmetric (1 : Matrix ι ι R) A ↔ A.IsSymm := by
  rw [isPseudoSymmetric_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨isUnit_one, ?_⟩⟩
  · simpa [IsSymm] using h.symm
  · simpa [IsSymm] using h.symm

/-- Every symmetric matrix is `1`-pseudo-symmetric. -/
theorem IsSymm.isPseudoSymmetric_one {A : Matrix ι ι R} (hA : A.IsSymm) :
    IsPseudoSymmetric (1 : Matrix ι ι R) A :=
  (isPseudoSymmetric_one_iff A).mpr hA

/-- The zero matrix is `η`-pseudo-symmetric for every unit `η`. -/
theorem isPseudoSymmetric_zero {η : Matrix ι ι R} (hη : IsUnit η) :
    IsPseudoSymmetric η (0 : Matrix ι ι R) :=
  isPseudoSymmetric_iff.mpr ⟨hη, by simp⟩

/-- The identity matrix is `η`-pseudo-symmetric for every unit `η`. -/
theorem isPseudoSymmetric_one {η : Matrix ι ι R} (hη : IsUnit η) :
    IsPseudoSymmetric η (1 : Matrix ι ι R) :=
  isPseudoSymmetric_iff.mpr ⟨hη, by simp⟩

/-- Sums of `η`-pseudo-symmetric matrices are `η`-pseudo-symmetric. -/
theorem IsPseudoSymmetric.add {η A B : Matrix ι ι R} (hA : IsPseudoSymmetric η A)
    (hB : IsPseudoSymmetric η B) : IsPseudoSymmetric η (A + B) :=
  isPseudoSymmetric_iff.mpr
    ⟨hA.isUnit, by rw [mul_add, transpose_add, add_mul, hA.mul_eq, hB.mul_eq]⟩

/-- If `A` is `η`-pseudo-symmetric over a semiring, then `Aᵀ` is pseudo-symmetric with respect to
the unit inverse `h.isUnit.unit.inv`. -/
theorem IsPseudoSymmetric.unit_inv_transpose {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    IsPseudoSymmetric h.isUnit.unit.inv Aᵀ := by
  let u := h.isUnit.unit
  have hmul : u.val * A = Aᵀ * u.val := by
    simpa [u, h.isUnit.unit_spec] using h.mul_eq
  refine isPseudoSymmetric_iff.mpr ⟨u⁻¹.isUnit, ?_⟩
  rw [transpose_transpose]
  calc
    u.inv * Aᵀ = u.inv * (Aᵀ * (u.val * u.inv)) := by rw [u.val_inv, mul_one]
    _ = u.inv * ((Aᵀ * u.val) * u.inv) := by simp only [mul_assoc]
    _ = u.inv * ((u.val * A) * u.inv) := by rw [hmul]
    _ = (u.inv * u.val) * A * u.inv := by simp only [mul_assoc]
    _ = A * u.inv := by rw [u.inv_val, one_mul]

end Semiring

section Ring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- Negating an `η`-pseudo-symmetric matrix preserves `η`-pseudo-symmetry. -/
theorem IsPseudoSymmetric.neg {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    IsPseudoSymmetric η (-A) :=
  isPseudoSymmetric_iff.mpr ⟨h.isUnit, by rw [mul_neg, transpose_neg, neg_mul, h.mul_eq]⟩

/-- Differences of `η`-pseudo-symmetric matrices are `η`-pseudo-symmetric. -/
theorem IsPseudoSymmetric.sub {η A B : Matrix ι ι R} (hA : IsPseudoSymmetric η A)
    (hB : IsPseudoSymmetric η B) : IsPseudoSymmetric η (A - B) :=
  isPseudoSymmetric_iff.mpr
    ⟨hA.isUnit, by rw [mul_sub, transpose_sub, sub_mul, hA.mul_eq, hB.mul_eq]⟩

/-- Negating the metric preserves pseudo-symmetry. -/
theorem IsPseudoSymmetric.neg_metric {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    IsPseudoSymmetric (-η) A :=
  isPseudoSymmetric_iff.mpr ⟨h.isUnit.neg, by rw [neg_mul, mul_neg, h.mul_eq]⟩

end Ring

section CommSemiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

private theorem isUnit_transpose_of_commSemiring {M : Matrix ι ι R} (hM : IsUnit M) :
    IsUnit Mᵀ := by
  let u := hM.unit
  have h1 : u.valᵀ * u.invᵀ = 1 := by rw [← transpose_mul, u.inv_val, transpose_one]
  have h2 : u.invᵀ * u.valᵀ = 1 := by rw [← transpose_mul, u.val_inv, transpose_one]
  have hu : u.val = M := hM.unit_spec
  rw [← hu]
  exact ⟨⟨u.valᵀ, u.invᵀ, h1, h2⟩, rfl⟩

/-- Scalar multiples of an `η`-pseudo-symmetric matrix are `η`-pseudo-symmetric. -/
theorem IsPseudoSymmetric.smul {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) (c : R) :
    IsPseudoSymmetric η (c • A) :=
  isPseudoSymmetric_iff.mpr
    ⟨h.isUnit, by rw [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, h.mul_eq]⟩

/-- Scaling the metric by an invertible scalar preserves pseudo-symmetry. -/
theorem IsPseudoSymmetric.smul_metric {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A)
    {c : R} (hc : IsUnit c) : IsPseudoSymmetric (c • η) A := by
  refine isPseudoSymmetric_iff.mpr
    ⟨?_, by rw [Matrix.smul_mul, Matrix.mul_smul, h.mul_eq]⟩
  rw [Algebra.smul_def]
  exact (RingHom.isUnit_map (algebraMap R (Matrix ι ι R)) hc).mul h.isUnit

/-- Natural powers of an `η`-pseudo-symmetric matrix over a commutative semiring are
`η`-pseudo-symmetric. -/
theorem IsPseudoSymmetric.pow {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) (k : ℕ) :
    IsPseudoSymmetric η (A ^ k) := by
  refine isPseudoSymmetric_iff.mpr ⟨h.isUnit, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      η * A ^ (k + 1) = (η * A ^ k) * A := by rw [pow_succ, mul_assoc]
      _ = ((A ^ k)ᵀ * η) * A := by rw [ih]
      _ = (A ^ k)ᵀ * (η * A) := by rw [mul_assoc]
      _ = (A ^ k)ᵀ * (Aᵀ * η) := by rw [h.mul_eq]
      _ = ((A ^ k)ᵀ * Aᵀ) * η := by rw [← mul_assoc]
      _ = (A * A ^ k)ᵀ * η := by rw [← transpose_mul]
      _ = (A ^ (k + 1))ᵀ * η := by rw [← pow_succ']

/-- Transposing the metric preserves pseudo-symmetry over a commutative semiring. -/
theorem IsPseudoSymmetric.transpose_metric {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    IsPseudoSymmetric ηᵀ A := by
  refine isPseudoSymmetric_iff.mpr ⟨isUnit_transpose_of_commSemiring h.isUnit, ?_⟩
  have ht := congrArg Matrix.transpose h.mul_eq
  rw [transpose_mul, transpose_mul, transpose_transpose] at ht
  exact ht.symm

/-- An `η`-pseudo-symmetric matrix is self-adjoint with respect to the `dotProduct` bilinear form
`(x, y) ↦ x ⬝ᵥ η *ᵥ y`. -/
theorem IsPseudoSymmetric.dotProduct_mulVec_eq {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A)
    (x y : ι → R) : x ⬝ᵥ η *ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ η *ᵥ y := by
  rw [mulVec_mulVec, h.mul_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end CommSemiring

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over a commutative ring, `Matrix.IsPseudoSymmetric η A` is equivalent to `IsUnit η` and
`η * A * η⁻¹ = Aᵀ` using the matrix inverse `Matrix.inv`. -/
theorem isPseudoSymmetric_iff_mul_nonsing_inv {η A : Matrix ι ι R} :
    IsPseudoSymmetric η A ↔ IsUnit η ∧ η * A * η⁻¹ = Aᵀ := by
  refine ⟨fun h ↦ ⟨h.isUnit, ?_⟩, fun ⟨hη, h⟩ ↦ ?_⟩
  · have hdet : IsUnit η.det := (Matrix.isUnit_iff_isUnit_det η).mp h.isUnit
    calc
      η * A * η⁻¹ = (Aᵀ * η) * η⁻¹ := by rw [h.mul_eq]
      _ = Aᵀ * (η * η⁻¹) := by rw [mul_assoc]
      _ = Aᵀ := by rw [Matrix.mul_nonsing_inv η hdet, mul_one]
  · have hdet : IsUnit η.det := (Matrix.isUnit_iff_isUnit_det η).mp hη
    refine isPseudoSymmetric_iff.mpr ⟨hη, ?_⟩
    calc
      η * A = η * A * (η⁻¹ * η) := by rw [Matrix.nonsing_inv_mul η hdet, mul_one]
      _ = (η * A * η⁻¹) * η := by simp only [mul_assoc]
      _ = Aᵀ * η := by rw [h]

/-- Every `η`-pseudo-symmetric matrix over a commutative ring is similar to its transpose `Aᵀ`. -/
theorem IsPseudoSymmetric.isSimilar_transpose {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    IsSimilar A Aᵀ := by
  refine isSimilar_iff.mpr ⟨h.isUnit.unit, ?_⟩
  exact (isPseudoSymmetric_units_iff h.isUnit.unit A).mp (by simpa [h.isUnit.unit_spec] using h)

/-- Polynomial evaluation `Polynomial.aeval` preserves `η`-pseudo-symmetry. -/
theorem IsPseudoSymmetric.aeval {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) (p : R[X]) :
    IsPseudoSymmetric η (Polynomial.aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow k).smul a

/-- If `A` is `η`-pseudo-symmetric over a commutative ring, then `Aᵀ` is `η⁻¹`-pseudo-symmetric. -/
theorem IsPseudoSymmetric.inv_transpose {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A) :
    IsPseudoSymmetric η⁻¹ Aᵀ := by
  have hu : h.isUnit.unit.inv = η⁻¹ :=
    (Matrix.inv_eq_left_inv (by simpa [h.isUnit.unit_spec] using h.isUnit.unit.inv_val)).symm
  simpa [hu] using h.unit_inv_transpose

/-- If `A` is `η`-pseudo-symmetric and `η` is symmetric, then `Aᵀ` is `η⁻¹`-pseudo-symmetric and
`η⁻¹` is symmetric. -/
theorem IsPseudoSymmetric.inv_transpose_of_isSymm {η A : Matrix ι ι R}
    (h : IsPseudoSymmetric η A) (hη : η.IsSymm) :
    IsPseudoSymmetric η⁻¹ Aᵀ ∧ η⁻¹.IsSymm :=
  ⟨h.inv_transpose, hη.inv⟩

/-- Congruence-similarity covariance of pseudo-symmetry: if `A` is `η`-pseudo-symmetric and
`P : (Matrix ι ι R)ˣ`, then `P⁻¹ * A * P` is `(Pᵀ * η * P)`-pseudo-symmetric. -/
theorem IsPseudoSymmetric.conj {η A : Matrix ι ι R} (h : IsPseudoSymmetric η A)
    (P : (Matrix ι ι R)ˣ) : IsPseudoSymmetric (P.valᵀ * η * P.val) (P.inv * A * P.val) := by
  have hPt : IsUnit P.valᵀ := isUnit_transpose_of_commSemiring P.isUnit
  refine isPseudoSymmetric_iff.mpr ⟨(hPt.mul h.isUnit).mul P.isUnit, ?_⟩
  calc
    (P.valᵀ * η * P.val) * (P.inv * A * P.val)
        = P.valᵀ * η * (P.val * P.inv) * A * P.val := by simp only [mul_assoc]
    _ = P.valᵀ * (η * A) * P.val := by rw [P.val_inv, mul_one]; simp only [mul_assoc]
    _ = P.valᵀ * (Aᵀ * η) * P.val := by rw [h.mul_eq]
    _ = (P.valᵀ * Aᵀ * (P.val * P.inv)ᵀ) * η * P.val := by
      rw [P.val_inv, transpose_one, mul_one]; simp only [mul_assoc]
    _ = (P.valᵀ * Aᵀ * P.invᵀ) * (P.valᵀ * η * P.val) := by
      rw [transpose_mul]; simp only [mul_assoc]
    _ = (P.inv * A * P.val)ᵀ * (P.valᵀ * η * P.val) := by
      rw [transpose_mul, transpose_mul]; simp only [mul_assoc]

/-- Over an integral domain, eigenvectors of an `η`-pseudo-symmetric matrix with distinct
eigenvalues are `η`-orthogonal (`v ⬝ᵥ η *ᵥ w = 0`). -/
theorem IsPseudoSymmetric.dotProduct_mulVec_eq_zero_of_ne [IsDomain R] {η A : Matrix ι ι R}
    (h : IsPseudoSymmetric η A) {v w : ι → R} {μ ν : R} (hv : A *ᵥ v = μ • v)
    (hw : A *ᵥ w = ν • w) (hμν : μ ≠ ν) : v ⬝ᵥ η *ᵥ w = 0 := by
  have hmul : (μ - ν) * (v ⬝ᵥ η *ᵥ w) = 0 := by
    have h1 : (A *ᵥ v) ⬝ᵥ η *ᵥ w = μ * (v ⬝ᵥ η *ᵥ w) := by
      rw [hv, smul_dotProduct, smul_eq_mul]
    have h2 : v ⬝ᵥ η *ᵥ (A *ᵥ w) = ν * (v ⬝ᵥ η *ᵥ w) := by
      rw [hw, mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [sub_mul, ← h1, ← h2, h.dotProduct_mulVec_eq v w, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hμν)

end CommRing

end IsPseudoSymmetric

/-! ### 2. Pseudo-orthogonal matrices (`Matrix.IsPseudoOrthogonal`) -/

section IsPseudoOrthogonal

section Semiring

variable {ι R : Type*} [Fintype ι] [Semiring R]

/-- A square matrix `A : Matrix ι ι R` is **`ζ`-pseudo-orthogonal** if `Aᵀ * ζ * A = ζ`. -/
def IsPseudoOrthogonal (ζ A : Matrix ι ι R) : Prop :=
  Aᵀ * ζ * A = ζ

/-- Definitional expansion of `Matrix.IsPseudoOrthogonal`. -/
theorem isPseudoOrthogonal_def (ζ A : Matrix ι ι R) :
    IsPseudoOrthogonal ζ A ↔ Aᵀ * ζ * A = ζ :=
  Iff.rfl

/-- Characterization of `Matrix.IsPseudoOrthogonal`. -/
@[simp, grind =]
theorem isPseudoOrthogonal_iff {ζ A : Matrix ι ι R} :
    IsPseudoOrthogonal ζ A ↔ Aᵀ * ζ * A = ζ :=
  Iff.rfl

/-- The identity matrix is `ζ`-pseudo-orthogonal for every matrix `ζ`. -/
theorem IsPseudoOrthogonal.one [DecidableEq ι] (ζ : Matrix ι ι R) :
    IsPseudoOrthogonal ζ (1 : Matrix ι ι R) :=
  isPseudoOrthogonal_iff.mpr (by simp)

end Semiring

section CommSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Products of `ζ`-pseudo-orthogonal matrices are `ζ`-pseudo-orthogonal. -/
theorem IsPseudoOrthogonal.mul {ζ A B : Matrix ι ι R} (hA : IsPseudoOrthogonal ζ A)
    (hB : IsPseudoOrthogonal ζ B) : IsPseudoOrthogonal ζ (A * B) := by
  rw [isPseudoOrthogonal_iff] at hA hB ⊢
  calc
    (A * B)ᵀ * ζ * (A * B) = Bᵀ * (Aᵀ * ζ * A) * B := by
      rw [transpose_mul]; simp only [mul_assoc]
    _ = Bᵀ * ζ * B := by rw [hA]
    _ = ζ := hB

/-- Natural powers of a `ζ`-pseudo-orthogonal matrix are `ζ`-pseudo-orthogonal. -/
theorem IsPseudoOrthogonal.pow [DecidableEq ι] {ζ A : Matrix ι ι R}
    (hA : IsPseudoOrthogonal ζ A) (k : ℕ) : IsPseudoOrthogonal ζ (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using IsPseudoOrthogonal.one ζ
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

/-- Scaling the metric preserves pseudo-orthogonality. -/
theorem IsPseudoOrthogonal.smul_metric {ζ A : Matrix ι ι R} (hA : IsPseudoOrthogonal ζ A)
    (c : R) : IsPseudoOrthogonal (c • ζ) A := by
  rw [isPseudoOrthogonal_iff] at hA ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, hA]

end CommSemiring

section Ring

variable {ι R : Type*} [Fintype ι] [Ring R]

/-- Negating the metric preserves pseudo-orthogonality. -/
theorem IsPseudoOrthogonal.neg_metric {ζ A : Matrix ι ι R} (hA : IsPseudoOrthogonal ζ A) :
    IsPseudoOrthogonal (-ζ) A := by
  rw [isPseudoOrthogonal_iff] at hA ⊢
  rw [mul_neg, neg_mul, hA]

end Ring

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A matrix is `1`-pseudo-orthogonal if and only if it belongs to `Matrix.orthogonalGroup ι R`. -/
theorem isPseudoOrthogonal_one_iff (A : Matrix ι ι R) :
    IsPseudoOrthogonal (1 : Matrix ι ι R) A ↔ A ∈ orthogonalGroup ι R := by
  rw [isPseudoOrthogonal_iff, mul_one, mem_orthogonalGroup_iff' ι R]

/-- Every `ζ`-pseudo-orthogonal matrix with invertible metric `ζ` is a unit. -/
theorem IsPseudoOrthogonal.isUnit {ζ A : Matrix ι ι R} (hζ : IsUnit ζ)
    (hA : IsPseudoOrthogonal ζ A) : IsUnit A := by
  let u := hζ.unit
  have hleft : (u.inv * Aᵀ * u.val) * A = 1 := by
    calc
      (u.inv * Aᵀ * u.val) * A = u.inv * (Aᵀ * ζ * A) := by
        rw [hζ.unit_spec]; simp only [mul_assoc]
      _ = u.inv * ζ := by rw [isPseudoOrthogonal_iff.mp hA]
      _ = 1 := by rw [← hζ.unit_spec, u.inv_val]
  have hright : A * (u.inv * Aᵀ * u.val) = 1 := mul_eq_one_comm.mp hleft
  exact ⟨⟨A, u.inv * Aᵀ * u.val, hright, hleft⟩, rfl⟩

/-- Every `ζ`-pseudo-orthogonal matrix with invertible metric `ζ` satisfies `A.det ^ 2 = 1`. -/
theorem IsPseudoOrthogonal.det_sq_eq_one {ζ A : Matrix ι ι R} (hζ : IsUnit ζ)
    (hA : IsPseudoOrthogonal ζ A) : A.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det (isPseudoOrthogonal_iff.mp hA)
  rw [det_mul, det_mul, det_transpose, mul_comm A.det ζ.det, mul_assoc, ← sq,
    mul_comm ζ.det (A.det ^ 2)] at hdet
  have hζd : IsUnit ζ.det := (Matrix.isUnit_iff_isUnit_det ζ).mp hζ
  have hmul := congrArg (· * (hζd.unit.inv : R)) hdet
  simpa [mul_assoc, hζd.unit_spec] using hmul

/-- Explicit inverse formula `A⁻¹ = ζ⁻¹ * Aᵀ * ζ` for a `ζ`-pseudo-orthogonal matrix with
invertible metric `ζ`. -/
theorem IsPseudoOrthogonal.inv_eq {ζ A : Matrix ι ι R} (hζ : IsUnit ζ)
    (hA : IsPseudoOrthogonal ζ A) : A⁻¹ = ζ⁻¹ * Aᵀ * ζ := by
  refine Matrix.inv_eq_left_inv ?_
  have hdet : IsUnit ζ.det := (Matrix.isUnit_iff_isUnit_det ζ).mp hζ
  calc
    (ζ⁻¹ * Aᵀ * ζ) * A = ζ⁻¹ * (Aᵀ * ζ * A) := by simp only [mul_assoc]
    _ = ζ⁻¹ * ζ := by rw [isPseudoOrthogonal_iff.mp hA]
    _ = 1 := Matrix.nonsing_inv_mul ζ hdet

/-- The inverse of a `ζ`-pseudo-orthogonal matrix with invertible metric `ζ` is
`ζ`-pseudo-orthogonal. -/
theorem IsPseudoOrthogonal.inv {ζ A : Matrix ι ι R} (hζ : IsUnit ζ)
    (hA : IsPseudoOrthogonal ζ A) : IsPseudoOrthogonal ζ A⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (hA.isUnit hζ)
  rw [isPseudoOrthogonal_iff]
  calc
    A⁻¹ᵀ * ζ * A⁻¹ = A⁻¹ᵀ * (Aᵀ * ζ * A) * A⁻¹ := by rw [isPseudoOrthogonal_iff.mp hA]
    _ = (A⁻¹ᵀ * Aᵀ) * ζ * (A * A⁻¹) := by simp only [mul_assoc]
    _ = (A * A⁻¹)ᵀ * ζ * (A * A⁻¹) := by rw [← transpose_mul]
    _ = ζ := by rw [Matrix.mul_nonsing_inv A hAdet, transpose_one, one_mul, mul_one]

/-- If `A` is `ζ`-pseudo-orthogonal with invertible metric `ζ`, then `Aᵀ` is
`ζ⁻¹`-pseudo-orthogonal. -/
theorem IsPseudoOrthogonal.inv_metric_transpose {ζ A : Matrix ι ι R} (hζ : IsUnit ζ)
    (hA : IsPseudoOrthogonal ζ A) : IsPseudoOrthogonal ζ⁻¹ Aᵀ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (hA.isUnit hζ)
  have hζdet : IsUnit ζ.det := (Matrix.isUnit_iff_isUnit_det ζ).mp hζ
  have hright : A * (ζ⁻¹ * Aᵀ * ζ) = 1 := by
    rw [← hA.inv_eq hζ]
    exact Matrix.mul_nonsing_inv A hAdet
  have hmul := congrArg (· * ζ⁻¹) hright
  rw [isPseudoOrthogonal_iff, transpose_transpose]
  calc
    A * ζ⁻¹ * Aᵀ = (A * (ζ⁻¹ * Aᵀ * ζ)) * ζ⁻¹ := by
      simp only [mul_assoc, Matrix.mul_nonsing_inv ζ hζdet, mul_one]
    _ = 1 * ζ⁻¹ := hmul
    _ = ζ⁻¹ := one_mul ζ⁻¹

end CommRing

end IsPseudoOrthogonal

/-! ### 3. Congruence-similarity pseudo-orthogonality and diagonalizability pseudo-symmetry -/

section CongruenceSimilarity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- For any unit matrix `G : (Matrix ι ι R)ˣ`, `G.valᵀ * G.val` is a unit. -/
theorem isUnit_transpose_mul (G : (Matrix ι ι R)ˣ) : IsUnit (G.valᵀ * G.val) :=
  (isUnit_transpose_of_commSemiring G.isUnit).mul G.isUnit

/-- For any unit matrix `G : (Matrix ι ι R)ˣ`, `G.val * G.valᵀ` is a unit. -/
theorem isUnit_mul_transpose (G : (Matrix ι ι R)ˣ) : IsUnit (G.val * G.valᵀ) :=
  G.isUnit.mul (isUnit_transpose_of_commSemiring G.isUnit)

/-- For any unit matrix `G : (Matrix ι ι R)ˣ`, `G.invᵀ * G.inv` equals `(G.val * G.valᵀ)⁻¹`. -/
theorem inv_transpose_mul_inv_eq_inv_mul_transpose (G : (Matrix ι ι R)ˣ) :
    G.invᵀ * G.inv = (G.val * G.valᵀ)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc
    (G.invᵀ * G.inv) * (G.val * G.valᵀ) = G.invᵀ * (G.inv * G.val) * G.valᵀ := by
      simp only [mul_assoc]
    _ = G.invᵀ * G.valᵀ := by rw [G.inv_val, mul_one]
    _ = (G.val * G.inv)ᵀ := by rw [← transpose_mul]
    _ = 1 := by rw [G.val_inv, transpose_one]

/-- Conjugating an orthogonal matrix `B ∈ orthogonalGroup ι R` as `G.inv * B.val * G.val`
produces a `(G.valᵀ * G.val)`-pseudo-orthogonal matrix. -/
theorem isPseudoOrthogonal_conj_of_orthogonal (B : orthogonalGroup ι R)
    (G : (Matrix ι ι R)ˣ) :
    IsPseudoOrthogonal (G.valᵀ * G.val) (G.inv * B.val * G.val) := by
  have hB : B.valᵀ * B.val = 1 := (mem_orthogonalGroup_iff' ι R).mp B.2
  rw [isPseudoOrthogonal_iff]
  calc
    (G.inv * B.val * G.val)ᵀ * (G.valᵀ * G.val) * (G.inv * B.val * G.val)
        = G.valᵀ * B.valᵀ * (G.invᵀ * G.valᵀ) * (G.val * G.inv) * B.val * G.val := by
      rw [transpose_mul, transpose_mul]; simp only [mul_assoc]
    _ = G.valᵀ * B.valᵀ * (G.val * G.inv)ᵀ * B.val * G.val := by
      rw [← transpose_mul G.val G.inv, G.val_inv, mul_one]
    _ = G.valᵀ * (B.valᵀ * B.val) * G.val := by
      rw [G.val_inv, transpose_one, mul_one]; simp only [mul_assoc]
    _ = G.valᵀ * G.val := by rw [hB, mul_one]

/-- Conjugating an orthogonal matrix `B ∈ orthogonalGroup ι R` as `G.val * B.val * G.inv`
produces a `(G.invᵀ * G.inv)`-pseudo-orthogonal matrix (with metric `(G.val * G.valᵀ)⁻¹`). -/
theorem isPseudoOrthogonal_conj_inv_of_orthogonal (B : orthogonalGroup ι R)
    (G : (Matrix ι ι R)ˣ) :
    IsPseudoOrthogonal (G.invᵀ * G.inv) (G.val * B.val * G.inv) :=
  isPseudoOrthogonal_conj_of_orthogonal B G⁻¹

/-- Any matrix `H` conjugate via `P.inv * H * P.val = S` to a symmetric matrix `S` is
`(P.invᵀ * P.inv)`-pseudo-symmetric. -/
theorem isPseudoSymmetric_of_conj_isSymm {P : (Matrix ι ι R)ˣ} {H S : Matrix ι ι R}
    (hS : S.IsSymm) (hP : P.inv * H * P.val = S) :
    IsPseudoSymmetric (P.invᵀ * P.inv) H := by
  have hH : H = P.val * S * P.inv := by
    calc
      H = (P.val * P.inv) * H * (P.val * P.inv) := by rw [P.val_inv, one_mul, mul_one]
      _ = P.val * (P.inv * H * P.val) * P.inv := by simp only [mul_assoc]
      _ = P.val * S * P.inv := by rw [hP]
  have hsym : IsPseudoSymmetric (1 : Matrix ι ι R) S := hS.isPseudoSymmetric_one
  have hconj := hsym.conj P⁻¹
  simpa [Units.val_inv_eq_inv_val, inv_inv, hH] using hconj

/-- Any matrix `H` diagonalized via `P.inv * H * P.val = diagonal d` is
`(P.invᵀ * P.inv)`-pseudo-symmetric. -/
theorem isPseudoSymmetric_of_conj_diagonal {P : (Matrix ι ι R)ˣ} {H : Matrix ι ι R}
    {d : ι → R} (hP : P.inv * H * P.val = diagonal d) :
    IsPseudoSymmetric (P.invᵀ * P.inv) H :=
  isPseudoSymmetric_of_conj_isSymm (isSymm_diagonal d) hP

/-- Equivalent similarity-to-transpose formulation of `Matrix.isPseudoSymmetric_of_conj_diagonal`:
if `P.inv * H * P.val = diagonal d`, then `(P.val * P.valᵀ)⁻¹ * H * (P.val * P.valᵀ) = Hᵀ`. -/
theorem inv_mul_transpose_mul_self_eq_transpose_of_conj_diagonal {P : (Matrix ι ι R)ˣ}
    {H : Matrix ι ι R} {d : ι → R} (hP : P.inv * H * P.val = diagonal d) :
    (P.val * P.valᵀ)⁻¹ * H * (P.val * P.valᵀ) = Hᵀ := by
  have hps := isPseudoSymmetric_of_conj_diagonal hP
  have hdet : IsUnit (P.val * P.valᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose P)
  calc
    (P.val * P.valᵀ)⁻¹ * H * (P.val * P.valᵀ)
        = (P.invᵀ * P.inv * H) * (P.val * P.valᵀ) := by
          rw [inv_transpose_mul_inv_eq_inv_mul_transpose]
    _ = Hᵀ * (P.invᵀ * P.inv) * (P.val * P.valᵀ) := by rw [hps.mul_eq]
    _ = Hᵀ * ((P.val * P.valᵀ)⁻¹ * (P.val * P.valᵀ)) := by
      rw [inv_transpose_mul_inv_eq_inv_mul_transpose, mul_assoc]
    _ = Hᵀ := by rw [Matrix.nonsing_inv_mul _ hdet, mul_one]

end CongruenceSimilarity

/-! ### 4. Real spectrum via similarity to a real symmetric matrix -/

section SimilarSymmetricSpectrum

section RingHomMap

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [Semiring S]

private lemma isSimilar_map (f : R →+* S) {A B : Matrix ι ι R} (h : IsSimilar A B) :
    IsSimilar (A.map f) (B.map f) := by
  obtain ⟨P, hP⟩ := isSimilar_iff.mp h
  have h1 : P.val.map f * P.inv.map f = 1 := by
    rw [← Matrix.map_mul, P.val_inv, Matrix.map_one f (map_zero f) (map_one f)]
  have h2 : P.inv.map f * P.val.map f = 1 := by
    rw [← Matrix.map_mul, P.inv_val, Matrix.map_one f (map_zero f) (map_one f)]
  refine isSimilar_iff.mpr ⟨⟨P.val.map f, P.inv.map f, h1, h2⟩, ?_⟩
  rw [← Matrix.map_mul, ← Matrix.map_mul, hP]

end RingHomMap

section RealComplexNoFintype

variable {ι : Type*}

/-- The complex embedding `S.map Complex.ofReal` of a real symmetric matrix `S` is Hermitian. -/
theorem IsSymm.isHermitian_ofReal {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    (S.map Complex.ofReal).IsHermitian :=
  (isHermitian_iff_isSymm.mpr hS).map Complex.ofReal fun x ↦ (Complex.conj_ofReal x).symm

/-- A real matrix `S` is symmetric if and only if `S.map Complex.ofReal` is Hermitian. -/
theorem isHermitian_ofReal_iff (S : Matrix ι ι ℝ) :
    (S.map Complex.ofReal).IsHermitian ↔ S.IsSymm := by
  rw [← isHermitian_iff_isSymm (A := S)]
  exact isHermitian_map_iff (fun x ↦ (Complex.conj_ofReal x).symm) Complex.ofReal_injective

end RealComplexNoFintype

section RealComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Similarity of real matrices lifts to similarity of their complex embeddings
`A.map Complex.ofReal`. -/
theorem IsSimilar.map_complex {A B : Matrix ι ι ℝ} (h : IsSimilar A B) :
    IsSimilar (A.map Complex.ofReal) (B.map Complex.ofReal) :=
  isSimilar_map (Complex.ofRealHom : ℝ →+* ℂ) h

/-- For a real symmetric matrix `S`, `eigenvectorUnitary` belongs to `orthogonalGroup ι ℝ`. -/
theorem IsSymm.eigenvectorUnitary_mem_orthogonalGroup {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    ((isHermitian_iff_isSymm.mpr hS).eigenvectorUnitary : Matrix ι ι ℝ) ∈
      orthogonalGroup ι ℝ := by
  let hSH := isHermitian_iff_isSymm.mpr hS
  rw [mem_orthogonalGroup_iff ι ℝ]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSH.eigenvectorUnitary.2.2

/-- If `A` is similar over `ℝ` to a symmetric matrix `S`, then `A.charpoly` factors over `ℝ` as
the product of `X - C (hSH.eigenvalues i)`. -/
theorem IsSimilar.charpoly_eq_real_prod_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) :
    A.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((isHermitian_iff_isSymm.mpr hS).eigenvalues i)) := by
  rw [h.charpoly_eq]
  exact (isHermitian_iff_isSymm.mpr hS).charpoly_eq

/-- If `A` is similar over `ℝ` to a symmetric matrix `S`, then `A.charpoly` splits over `ℝ`. -/
theorem IsSimilar.splits_charpoly_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) : A.charpoly.Splits := by
  rw [h.charpoly_eq]
  exact (isHermitian_iff_isSymm.mpr hS).splits_charpoly

/-- If `A` is similar over `ℝ` to a symmetric matrix `S`, then `(A.map Complex.ofReal).charpoly`
factors over `ℂ` into linear factors at the real eigenvalues of `S`. -/
theorem IsSimilar.charpoly_map_ofReal_eq_prod_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) :
    (A.map Complex.ofReal).charpoly =
      ∏ i,
        (Polynomial.X -
          Polynomial.C (((isHermitian_iff_isSymm.mpr hS).eigenvalues i : ℝ) : ℂ)) := by
  change (A.map (Complex.ofRealHom : ℝ →+* ℂ)).charpoly = _
  rw [Matrix.charpoly_map, h.charpoly_eq_real_prod_of_isSymm hS]
  simp [Polynomial.map_prod, Polynomial.map_sub]

/-- If `A` is similar over `ℝ` to a symmetric matrix `S`, then `(A.map Complex.ofReal).charpoly`
splits over `ℂ`. -/
theorem IsSimilar.splits_charpoly_map_ofReal_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) : (A.map Complex.ofReal).charpoly.Splits := by
  rw [(h.map_complex).charpoly_eq]
  exact hS.isHermitian_ofReal.splits_charpoly

/-- If `A` is similar over `ℝ` to a symmetric matrix `S`, then the complex spectrum of
`A.map Complex.ofReal` equals the image under `Complex.ofReal` of the real eigenvalues of `S`. -/
theorem IsSimilar.spectrum_complex_eq_ofReal_range_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) :
    spectrum ℂ (A.map Complex.ofReal) =
      Complex.ofReal '' Set.range (isHermitian_iff_isSymm.mpr hS).eigenvalues := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    h.charpoly_map_ofReal_eq_prod_of_isSymm hS, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_image,
    Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(isHermitian_iff_isSymm.mpr hS).eigenvalues i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- Every element `z ∈ spectrum ℂ (A.map Complex.ofReal)` has zero imaginary part when `A` is
similar over `ℝ` to a symmetric matrix. -/
theorem IsSimilar.spectrum_complex_im_eq_zero_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) {z : ℂ} (hz : z ∈ spectrum ℂ (A.map Complex.ofReal)) : z.im = 0 := by
  rw [h.spectrum_complex_eq_ofReal_range_of_isSymm hS] at hz
  obtain ⟨r, _, rfl⟩ := hz
  exact Complex.ofReal_im r

/-- Every complex eigenvalue `μ : ℂ` of `(A.map Complex.ofReal).mulVecLin` has zero imaginary part
when `A` is similar over `ℝ` to a symmetric matrix. -/
theorem IsSimilar.eigenvalue_im_eq_zero_of_isSymm {A S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsSimilar A S) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin μ) : μ.im = 0 := by
  have hspec : μ ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [← Matrix.spectrum_toLin' (A.map Complex.ofReal)]
    exact (Module.End.hasEigenvalue_iff_mem_spectrum).mp hμ
  exact h.spectrum_complex_im_eq_zero_of_isSymm hS hspec

/-- If `P.val * S * P.inv = A` with `S.IsSymm` over `ℝ`, then `D = eigenvectorUnitary ∈
orthogonalGroup ι ℝ` and `d = eigenvalues` satisfy both `(P.val * D.val)⁻¹ * A * (P.val * D.val) =
diagonal d` and `(P.val * D.val * P.inv)⁻¹ * A * (P.val * D.val * P.inv) = P.val * diagonal d *
P.inv`. -/
theorem IsSimilar.exists_diagonalizer_of_isSymm {P : (Matrix ι ι ℝ)ˣ} {A S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (hP : P.val * S * P.inv = A) :
    ∃ (D : orthogonalGroup ι ℝ) (d : ι → ℝ),
      (P.val * D.val)⁻¹ * A * (P.val * D.val) = diagonal d ∧
      (P.val * D.val * P.inv)⁻¹ * A * (P.val * D.val * P.inv) =
        P.val * diagonal d * P.inv := by
  let hSH := isHermitian_iff_isSymm.mpr hS
  let Dmat : Matrix ι ι ℝ := (hSH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hDmem : Dmat ∈ orthogonalGroup ι ℝ := hS.eigenvectorUnitary_mem_orthogonalGroup
  let D : orthogonalGroup ι ℝ := ⟨Dmat, hDmem⟩
  have hDtD : D.valᵀ * D.val = 1 := (mem_orthogonalGroup_iff' ι ℝ).mp D.2
  have hdiag : D.valᵀ * S * D.val = diagonal hSH.eigenvalues := by
    have hconj := hSH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, D, Dmat, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_id] using hconj
  have hinv1 : (P.val * D.val)⁻¹ = D.valᵀ * P.inv := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (D.valᵀ * P.inv) * (P.val * D.val) = D.valᵀ * (P.inv * P.val) * D.val := by
        simp only [mul_assoc]
      _ = D.valᵀ * D.val := by rw [P.inv_val, mul_one]
      _ = 1 := hDtD
  have hinv2 : (P.val * D.val * P.inv)⁻¹ = P.val * D.valᵀ * P.inv := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (P.val * D.valᵀ * P.inv) * (P.val * D.val * P.inv)
          = P.val * D.valᵀ * (P.inv * P.val) * D.val * P.inv := by simp only [mul_assoc]
      _ = P.val * (D.valᵀ * D.val) * P.inv := by
        rw [P.inv_val, mul_one]; simp only [mul_assoc]
      _ = P.val * P.inv := by rw [hDtD, mul_one]
      _ = 1 := P.val_inv
  refine ⟨D, hSH.eigenvalues, ?_, ?_⟩
  · rw [hinv1, ← hP]
    calc
      (D.valᵀ * P.inv) * (P.val * S * P.inv) * (P.val * D.val)
          = D.valᵀ * (P.inv * P.val) * S * (P.inv * P.val) * D.val := by simp only [mul_assoc]
      _ = D.valᵀ * S * D.val := by rw [P.inv_val, mul_one, mul_one]
      _ = diagonal hSH.eigenvalues := hdiag
  · rw [hinv2, ← hP]
    calc
      (P.val * D.valᵀ * P.inv) * (P.val * S * P.inv) * (P.val * D.val * P.inv)
          = P.val * D.valᵀ * (P.inv * P.val) * S * (P.inv * P.val) * D.val * P.inv := by
            simp only [mul_assoc]
      _ = P.val * (D.valᵀ * S * D.val) * P.inv := by
        rw [P.inv_val, mul_one, mul_one]; simp only [mul_assoc]
      _ = P.val * diagonal hSH.eigenvalues * P.inv := by rw [hdiag]

/-- Any real matrix `A` written as `P.val * S * P.inv = A` with `S.IsSymm` is
`(P.invᵀ * P.inv)`-pseudo-symmetric. -/
theorem IsSimilar.isPseudoSymmetric_of_isSymm {P : (Matrix ι ι ℝ)ˣ} {A S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (hP : P.val * S * P.inv = A) :
    IsPseudoSymmetric (P.invᵀ * P.inv) A := by
  refine isPseudoSymmetric_of_conj_isSymm hS ?_
  calc
    P.inv * A * P.val = P.inv * (P.val * S * P.inv) * P.val := by rw [hP]
    _ = (P.inv * P.val) * S * (P.inv * P.val) := by simp only [mul_assoc]
    _ = S := by rw [P.inv_val, one_mul, mul_one]

end RealComplex

end SimilarSymmetricSpectrum

/-! ### 5. Non-vacuity and sharpness witnesses (`Fin 2`) -/

section Witnesses

private def matTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private def diagTwo {R : Type*} [Zero R] [DecidableEq (Fin 2)] (a b : R) :
    Matrix (Fin 2) (Fin 2) R :=
  diagonal fun i ↦ if i = 0 then a else b

/-- Non-vacuity witness: a non-symmetric `2 × 2` real matrix that is `η`-pseudo-symmetric with
respect to a nontrivial positive diagonal metric `η ≠ 1` and diagonalizable over `ℝ`. -/
theorem exists_isPseudoSymmetric_not_isSymm_fin_two :
    ∃ (η A : Matrix (Fin 2) (Fin 2) ℝ),
      η ≠ 1 ∧ ¬ A.IsSymm ∧ IsPseudoSymmetric η A ∧
        ∃ (Q : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (d : Fin 2 → ℝ),
          Q.inv * A * Q.val = diagonal d := by
  let η : Matrix (Fin 2) (Fin 2) ℝ := diagTwo (1 : ℝ) 4
  let A : Matrix (Fin 2) (Fin 2) ℝ := matTwo (1 : ℝ) 4 1 1
  let Qval : Matrix (Fin 2) (Fin 2) ℝ := matTwo (2 : ℝ) 2 1 (-1)
  let Qinv : Matrix (Fin 2) (Fin 2) ℝ := matTwo ((1 : ℝ) / 4) ((1 : ℝ) / 2) ((1 : ℝ) / 4) (-(1 / 2))
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else -1
  have hQ1 : Qval * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qval, Qinv, matTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQ2 : Qinv * Qval = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qval, Qinv, matTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let Q : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨Qval, Qinv, hQ1, hQ2⟩
  have hη_unit : IsUnit η := by
    refine Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ ?_)
    fin_cases i <;> simp
  have hη_ne : η ≠ 1 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    norm_num [η, diagTwo] at h11
  have hA_not_symm : ¬ A.IsSymm := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [A, matTwo] at h01
  have hps : IsPseudoSymmetric η A := by
    refine isPseudoSymmetric_iff.mpr ⟨hη_unit, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [η, A, diagTwo, matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : Q.inv * A * Q.val = diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qval, Qinv, A, d, matTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨η, A, hη_ne, hA_not_symm, hps, Q, d, hdiag⟩

/-- Non-vacuity witness over any nontrivial commutative ring: a `2 × 2` matrix that is
`ζ`-pseudo-orthogonal with respect to an invertible metric `ζ` yet does not belong to
`Matrix.orthogonalGroup (Fin 2) R`. -/
theorem exists_isPseudoOrthogonal_not_orthogonal_fin_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (ζ A : Matrix (Fin 2) (Fin 2) R),
      IsUnit ζ ∧ IsPseudoOrthogonal ζ A ∧ A ∉ orthogonalGroup (Fin 2) R := by
  let Gval : Matrix (Fin 2) (Fin 2) R := matTwo 1 1 0 1
  let Ginv : Matrix (Fin 2) (Fin 2) R := matTwo 1 (-1) 0 1
  have hG1 : Gval * Ginv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Gval, Ginv, matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hG2 : Ginv * Gval = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Gval, Ginv, matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  let G : (Matrix (Fin 2) (Fin 2) R)ˣ := ⟨Gval, Ginv, hG1, hG2⟩
  let Bmat : Matrix (Fin 2) (Fin 2) R := matTwo 0 (-1) 1 0
  have hBmem : Bmat ∈ orthogonalGroup (Fin 2) R := by
    rw [mem_orthogonalGroup_iff (Fin 2) R]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bmat, matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  let B : orthogonalGroup (Fin 2) R := ⟨Bmat, hBmem⟩
  refine ⟨G.valᵀ * G.val, G.inv * B.val * G.val, isUnit_transpose_mul G,
    isPseudoOrthogonal_conj_of_orthogonal B G, ?_⟩
  intro hmem
  rw [mem_orthogonalGroup_iff' (Fin 2) R] at hmem
  have h00 := congrFun (congrFun hmem 0) 0
  simp [G, Gval, Ginv, B, Bmat, matTwo, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h00

/-- Dropping invertibility of the metric allows `0 * A = Aᵀ * 0` for every square matrix `A`. -/
theorem zero_mul_eq_transpose_mul_zero {ι R : Type*} [Fintype ι] [NonAssocSemiring R]
    (A : Matrix ι ι R) : (0 : Matrix ι ι R) * A = Aᵀ * (0 : Matrix ι ι R) := by
  simp

/-- Sharpness witness: on a nonempty index type over a nontrivial semiring, the zero metric
satisfies `0 * A = Aᵀ * 0` yet `¬ IsPseudoSymmetric 0 A` for every `A`. -/
theorem not_isPseudoSymmetric_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Semiring R] [Nontrivial R] (A : Matrix ι ι R) :
    ¬ IsPseudoSymmetric (0 : Matrix ι ι R) A := by
  intro h
  have h0 : IsUnit (0 : Matrix ι ι R) := h.isUnit
  rw [isUnit_zero_iff] at h0
  exact zero_ne_one h0

/-- Sharpness witness with a nonzero singular diagonal metric `diag(1, 0)`: `η ≠ 0` and
`η * A = Aᵀ * η` hold for the lower-triangular nilpotent `2 × 2` matrix with `(1, 0)` entry `1`,
yet `¬ IsUnit η` and `¬ IsPseudoSymmetric η A`. -/
theorem exists_nonzero_not_isUnit_mul_eq_transpose_mul_fin_two :
    ∃ (η A : Matrix (Fin 2) (Fin 2) ℝ),
      η ≠ 0 ∧ η * A = Aᵀ * η ∧ ¬ IsUnit η ∧ ¬ IsPseudoSymmetric η A := by
  let η : Matrix (Fin 2) (Fin 2) ℝ := diagTwo (1 : ℝ) 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := matTwo (0 : ℝ) 0 1 0
  have hη0 : η ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [η, diagTwo] at h00
  have heq : η * A = Aᵀ * η := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [η, A, diagTwo, matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  have hnot : ¬ IsUnit η := by
    intro h
    have h1 := (Matrix.isUnit_diagonal.mp h).apply 1
    simp at h1
  exact ⟨η, A, hη0, heq, hnot, fun hps ↦ hnot hps.isUnit⟩

/-- Sharpness witness for real spectrum: under the indefinite invertible diagonal metric
`diag(1, -1)`, the `90`-degree skew-symmetric rotation matrix is `η`-pseudo-symmetric yet has
complex eigenvalue `I` (`Complex.I ∈ spectrum ℂ (A.map Complex.ofReal)`), and therefore is not
similar over `ℝ` to any symmetric matrix. -/
theorem exists_isPseudoSymmetric_indefinite_nonreal_spectrum_fin_two :
    ∃ (η A : Matrix (Fin 2) (Fin 2) ℝ),
      IsPseudoSymmetric η A ∧
      Complex.I ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin Complex.I ∧
      ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.IsSymm ∧ IsSimilar A S := by
  let η : Matrix (Fin 2) (Fin 2) ℝ := diagTwo (1 : ℝ) (-1)
  let A : Matrix (Fin 2) (Fin 2) ℝ := matTwo (0 : ℝ) 1 (-1) 0
  have hη_unit : IsUnit η := by
    refine Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ ?_)
    fin_cases i <;> simp
  have hps : IsPseudoSymmetric η A := by
    refine isPseudoSymmetric_iff.mpr ⟨hη_unit, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [η, A, diagTwo, matTwo, Matrix.mul_apply, Fin.sum_univ_two]
  let v : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else Complex.I
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hv_eigvec : (A.map Complex.ofReal) *ᵥ v = Complex.I • v := by
    ext i
    fin_cases i <;>
      simp [A, matTwo, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig : Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin Complex.I := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hv_eigvec
  have hspec : Complex.I ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [← Matrix.spectrum_toLin' (A.map Complex.ofReal)]
    exact (Module.End.hasEigenvalue_iff_mem_spectrum).mp heig
  have hnot_sim : ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.IsSymm ∧ IsSimilar A S := by
    rintro ⟨S, hS, hsim⟩
    have him := hsim.spectrum_complex_im_eq_zero_of_isSymm hS hspec
    simp at him
  exact ⟨η, A, hps, hspec, heig, hnot_sim⟩

end Witnesses

end Matrix
