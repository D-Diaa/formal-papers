/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Positive Semidefinite and Positive Definite Matrices over Ordered and Real Closed Fields

Star-free positive semidefiniteness (`Matrix.IsRealPosSemidef`) and positive definiteness
(`Matrix.IsRealPosDef`) over ordered rings, ordered fields, and real closed fields, avoiding
`[StarRing R]` instance diamonds on `ℝ` while shipping `@[simp, grind =]` bridges to Mathlib's
`Matrix.PosSemidef`, `Matrix.PosDef`, and `LinearMap.BilinForm.IsPosSemidef`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Definitions and bridges**: `IsRealPosSemidef`, `IsRealPosDef`, and bridges to `PosSemidef`,
   `PosDef`, and `(toBilin' A).IsPosSemidef`.
2. **Closure, congruence, submatrices, and small dimensions**: cone closure, principal submatrices,
   rectangular/invertible congruence, diagonal/`Fin 1` criteria, rank-one outer products, and
   division-free `2 × 2` determinant nonnegativity.
3. **Cauchy–Schwarz, determinants, and minor criteria**: Cauchy–Schwarz, kernel characterization,
   determinant signs, and algebraic proofs of Sylvester's criterion and the all-principal-minors
   PSD criterion over any ordered field.
4. **Decompositions, Schur product, Gram factorization, and pushforward**: weighted rank-one sums
   and Schur's Hadamard product theorem over any ordered field; unweighted rank-one sums, Gram
   factorizations, and ring-homomorphism pushforward/reflection over any real closed field.
5. **Witnesses**: `2 × 2` real separating examples and a `1 × 1` rational sharpness check.

## Main definitions

* `Matrix.IsRealPosSemidef`: star-free positive semidefiniteness (`A.IsSymm` and
  `0 ≤ x ⬝ᵥ A *ᵥ x` for all `x`).
* `Matrix.IsRealPosDef`: star-free positive definiteness (`A.IsSymm` and `0 < x ⬝ᵥ A *ᵥ x` for
  all `x ≠ 0`).

## Main results

* `Matrix.isRealPosSemidef_iff_posSemidef`, `Matrix.isRealPosDef_iff_posDef`,
  `Matrix.isRealPosSemidef_iff_toBilin'`: bridges to Mathlib's `Matrix.PosSemidef`,
  `Matrix.PosDef`, and `LinearMap.BilinForm.IsPosSemidef`.
* `Matrix.IsRealPosSemidef.transpose_congruence_iff`,
  `Matrix.IsRealPosDef.transpose_congruence_iff`, `Matrix.IsRealPosSemidef.submatrix`,
  `Matrix.IsRealPosDef.submatrix`, `Matrix.IsRealPosSemidef.two_by_two_det_nonneg`: congruence
  invariance, principal submatrix closure, and division-free `2 × 2` determinant nonnegativity.
* `Matrix.IsRealPosSemidef.dotProduct_mulVec_sq_le`,
  `Matrix.IsRealPosSemidef.dotProduct_mulVec_zero_iff`, `Matrix.IsRealPosDef.det_pos`,
  `Matrix.IsRealPosSemidef.det_nonneg`: Cauchy–Schwarz inequality, kernel characterization, and
  determinant positivity/nonnegativity.
* `Matrix.IsSymm.isRealPosDef_iff_leadingPrincipalMinor_pos`,
  `Matrix.IsSymm.isRealPosSemidef_iff_principalMinor_nonneg`: Sylvester's leading-minor criterion
  and the all-principal-minors PSD criterion over any ordered field.
* `Matrix.isRealPosSemidef_iff_exists_sum_smul_vecMulVec`, `Matrix.IsRealPosSemidef.hadamard`,
  `Matrix.IsRealPosDef.hadamard_of_isRealPosSemidef_of_diag_pos`, `Matrix.IsRealPosDef.hadamard`:
  weighted rank-one decomposition and Schur's Hadamard product theorem over any ordered field.
* `Matrix.isRealPosSemidef_iff_exists_transpose_mul_self`,
  `Matrix.isRealPosDef_iff_exists_isUnit_transpose_mul_self`,
  `Matrix.isRealPosSemidef_iff_exists_sum_vecMulVec`, `Matrix.IsRealPosSemidef.map`,
  `Matrix.IsRealPosDef.map`: Gram factorization, unweighted rank-one sum decomposition, and ring
  homomorphism pushforward/reflection over real closed fields.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  ISBN 978-0-521-30586-0, `doi:10.1017/cbo9780511810817`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **36**, Springer-Verlag, Berlin, 1998,
  ISBN 978-3-540-64663-1, `doi:10.1007/978-3-662-03718-8`.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
  Algorithms and Computation in Mathematics **10**, Springer-Verlag, Berlin, 2006,
  ISBN 978-3-540-33098-1, `doi:10.1007/3-540-33099-2`.

## Tags

positive semidefinite matrix, positive definite matrix, Sylvester's criterion, Schur product
theorem, Gram factorization, real closed field
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Star-free definitions and bridges -/

section DefinitionsAndBridges

/-- A square matrix `A` over a partially ordered commutative ring `R` is (real) **positive
semidefinite** if it is symmetric (`Aᵀ = A`) and `0 ≤ x ⬝ᵥ A *ᵥ x` for every `x : n → R`. -/
@[expose]
def IsRealPosSemidef {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix n n R) : Prop :=
  A.IsSymm ∧ ∀ x : n → R, 0 ≤ x ⬝ᵥ A *ᵥ x

/-- Definitional characterization of `Matrix.IsRealPosSemidef`. -/
theorem isRealPosSemidef_def {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix n n R) :
    A.IsRealPosSemidef ↔ A.IsSymm ∧ ∀ x : n → R, 0 ≤ x ⬝ᵥ A *ᵥ x := Iff.rfl

/-- A square matrix `A` over a partially ordered commutative ring `R` is (real) **positive
definite** if it is symmetric (`Aᵀ = A`) and `0 < x ⬝ᵥ A *ᵥ x` for every nonzero `x : n → R`. -/
@[expose]
def IsRealPosDef {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix n n R) : Prop :=
  A.IsSymm ∧ ∀ x : n → R, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x

/-- Definitional characterization of `Matrix.IsRealPosDef`. -/
theorem isRealPosDef_def {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix n n R) :
    A.IsRealPosDef ↔ A.IsSymm ∧ ∀ x : n → R, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x := Iff.rfl

variable {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]

/-- A real positive-semidefinite matrix is symmetric. -/
theorem IsRealPosSemidef.isSymm {A : Matrix n n R} (hA : A.IsRealPosSemidef) : A.IsSymm := hA.1

/-- The quadratic form `x ⬝ᵥ A *ᵥ x` of a real positive-semidefinite matrix is nonnegative. -/
theorem IsRealPosSemidef.dotProduct_mulVec_nonneg {A : Matrix n n R} (hA : A.IsRealPosSemidef)
    (x : n → R) : 0 ≤ x ⬝ᵥ A *ᵥ x := hA.2 x

/-- A real positive-definite matrix is symmetric. -/
theorem IsRealPosDef.isSymm {A : Matrix n n R} (hA : A.IsRealPosDef) : A.IsSymm := hA.1

/-- The quadratic form `x ⬝ᵥ A *ᵥ x` of a real positive-definite matrix is positive at `x ≠ 0`. -/
theorem IsRealPosDef.dotProduct_mulVec_pos {A : Matrix n n R} (hA : A.IsRealPosDef)
    {x : n → R} (hx : x ≠ 0) : 0 < x ⬝ᵥ A *ᵥ x := hA.2 x hx

/-- Every real positive-definite matrix is real positive semidefinite. -/
theorem IsRealPosDef.isRealPosSemidef {A : Matrix n n R} (hA : A.IsRealPosDef) :
    A.IsRealPosSemidef :=
  ⟨hA.isSymm, fun x ↦ by rcases eq_or_ne x 0 with rfl | hx; exacts [by simp, (hA.2 x hx).le]⟩

/-- Bridge between `Matrix.IsRealPosSemidef` and Mathlib's `Matrix.PosSemidef`. -/
@[simp, grind =]
theorem isRealPosSemidef_iff_posSemidef [StarRing R] [TrivialStar R] {A : Matrix n n R} :
    A.IsRealPosSemidef ↔ A.PosSemidef := by
  rw [isRealPosSemidef_def, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp only [star_trivial]

/-- Bridge between `Matrix.IsRealPosDef` and Mathlib's `Matrix.PosDef`. -/
@[simp, grind =]
theorem isRealPosDef_iff_posDef [StarRing R] [TrivialStar R] {A : Matrix n n R} :
    A.IsRealPosDef ↔ A.PosDef := by
  rw [isRealPosDef_def, posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp only [star_trivial]

/-- Bridge between `LinearMap.BilinForm.IsPosSemidef` and `Matrix.IsRealPosSemidef`. -/
@[simp, grind =]
theorem isRealPosSemidef_iff_toBilin' [DecidableEq n] {A : Matrix n n R} :
    (Matrix.toBilin' A).IsPosSemidef ↔ A.IsRealPosSemidef := by
  rw [LinearMap.BilinForm.isPosSemidef_def, LinearMap.BilinForm.isNonneg_def,
    isSymm_toBilin'_iff_isSymm, isRealPosSemidef_def]
  simp only [toBilin'_apply']

end DefinitionsAndBridges

/-! ### 2. Closure, congruence, submatrices, and small-dimension criteria -/

section PrivateAlgebraHelpers

private lemma isSymm_transpose_mul_mul {n m R : Type*} [Fintype n] [CommRing R]
    {A : Matrix n n R} (hA : A.IsSymm) (B : Matrix n m R) : (Bᵀ * A * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec {n m R : Type*} [Fintype n] [Fintype m]
    [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (x : m → R) :
    x ⬝ᵥ (Bᵀ * A * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ A *ᵥ (B *ᵥ x) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma inv_transpose_mul_transpose_mul_mul_inv {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (U : (Matrix n n R)ˣ) :
    ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ * ((U : Matrix n n R)ᵀ * A * U) *
      ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = A := by
  have h1 : ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ * (U : Matrix n n R)ᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ, h1, Matrix.one_mul,
    Units.mul_inv, Matrix.mul_one]

private lemma submatrix_eq_transpose_mul_mul {n m R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (f : m → n) :
    A.submatrix f f = (Matrix.of fun i j ↦ if f j = i then (1 : R) else 0)ᵀ * A *
      Matrix.of fun i j ↦ if f j = i then (1 : R) else 0 := by
  ext j l; simp only [submatrix_apply, Matrix.mul_apply, transpose_apply, of_apply]
  trans ∑ k : n, A (f j) k * if f l = k then 1 else 0
  · rw [Finset.sum_eq_single (f l) (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
    rw [Finset.sum_eq_single (f j) (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp

private lemma transpose_mul_diagonal_mul_eq_sum {n m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (d : m → R) (Q : Matrix m n R) :
    Qᵀ * diagonal d * Q = ∑ i : m, d i • Matrix.vecMulVec (Q.row i) (Q.row i) := by
  ext j k; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, row_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transpose_mul_self_eq_sum_vecMulVec {n m R : Type*} [Fintype m] [CommRing R]
    (B : Matrix m n R) : Bᵀ * B = ∑ i : m, Matrix.vecMulVec (B.row i) (B.row i) := by
  ext j k; simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply, vecMulVec_apply,
    row_apply]

private lemma sum_smul_vecMulVec_hadamard {n m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [CommRing R] (d : m₁ → R) (u : m₁ → n → R) (e : m₂ → R) (v : m₂ → n → R) :
    (∑ i : m₁, d i • Matrix.vecMulVec (u i) (u i)) ⊙
        (∑ j : m₂, e j • Matrix.vecMulVec (v j) (v j)) =
      ∑ i : m₁, ∑ j : m₂, (d i * e j) • Matrix.vecMulVec (u i * v j) (u i * v j) := by
  ext a b
  simp only [hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.mul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_diagonal_mulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (d x : n → R) : x ⬝ᵥ diagonal d *ᵥ x = ∑ i : n, d i * (x i * x i) := by
  simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eq_diagonal_fin_one {R : Type*} [Zero R] (A : Matrix (Fin 1) (Fin 1) R) :
    A = diagonal (fun _ : Fin 1 ↦ A 0 0) := by ext i j; fin_cases i; fin_cases j; simp

end PrivateAlgebraHelpers

section PartialOrderBasic

variable {n m R : Type*} [Fintype n] [CommRing R] [PartialOrder R]

/-- The zero matrix is real positive semidefinite. -/
@[simp]
theorem isRealPosSemidef_zero : (0 : Matrix n n R).IsRealPosSemidef :=
  ⟨isSymm_zero, fun x ↦ by simp⟩

/-- Every matrix indexed by an empty type is real positive semidefinite. -/
@[simp]
theorem isRealPosSemidef_of_isEmpty [IsEmpty n] (A : Matrix n n R) : A.IsRealPosSemidef :=
  ⟨IsSymm.ext fun i _ ↦ isEmptyElim i, fun x ↦ by simp [Subsingleton.elim x 0]⟩

/-- Every matrix indexed by an empty type is real positive definite. -/
@[simp]
theorem isRealPosDef_of_isEmpty [IsEmpty n] (A : Matrix n n R) : A.IsRealPosDef :=
  ⟨IsSymm.ext fun i _ ↦ isEmptyElim i, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩

/-- The transpose of a real positive-semidefinite matrix is real positive semidefinite. -/
theorem IsRealPosSemidef.transpose {A : Matrix n n R} (hA : A.IsRealPosSemidef) :
    Aᵀ.IsRealPosSemidef := hA.isSymm.eq.symm ▸ hA

/-- Transposition preserves and reflects real positive semidefiniteness. -/
@[simp, grind =]
theorem isRealPosSemidef_transpose_iff {A : Matrix n n R} :
    Aᵀ.IsRealPosSemidef ↔ A.IsRealPosSemidef :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, IsRealPosSemidef.transpose⟩

/-- The transpose of a real positive-definite matrix is real positive definite. -/
theorem IsRealPosDef.transpose {A : Matrix n n R} (hA : A.IsRealPosDef) : Aᵀ.IsRealPosDef :=
  hA.isSymm.eq.symm ▸ hA

/-- Transposition preserves and reflects real positive definiteness. -/
@[simp, grind =]
theorem isRealPosDef_transpose_iff {A : Matrix n n R} : Aᵀ.IsRealPosDef ↔ A.IsRealPosDef :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, IsRealPosDef.transpose⟩

/-- Diagonal entries of a real positive-semidefinite matrix are nonnegative. -/
theorem IsRealPosSemidef.diag_nonneg {A : Matrix n n R} (hA : A.IsRealPosSemidef) (i : n) :
    0 ≤ A i i := by
  classical
  simpa [mulVec_single, dotProduct_single] using hA.dotProduct_mulVec_nonneg (Pi.single i 1)

/-- Diagonal entries of a real positive-definite matrix over a nontrivial ring are strictly
positive. -/
theorem IsRealPosDef.diag_pos [Nontrivial R] {A : Matrix n n R} (hA : A.IsRealPosDef) (i : n) :
    0 < A i i := by
  classical
  have hne : (Pi.single i (1 : R) : n → R) ≠ 0 := fun h ↦ by
    have h0 := congrFun h i; simp at h0
  simpa [mulVec_single, dotProduct_single] using hA.dotProduct_mulVec_pos hne

/-- A real positive-definite matrix defines an injective linear map `A.mulVec`. -/
theorem IsRealPosDef.mulVec_injective {A : Matrix n n R} (hA : A.IsRealPosDef) :
    Function.Injective A.mulVec := by
  intro x y hxy; by_contra hne
  have hpos := hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Congruence `Bᵀ * A * B` preserves real positive semidefiniteness for any rectangular `B`. -/
theorem IsRealPosSemidef.transpose_mul_mul_same [Fintype m] {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) (B : Matrix n m R) : (Bᵀ * A * B).IsRealPosSemidef :=
  ⟨isSymm_transpose_mul_mul hA.isSymm B, fun x ↦ by
    rw [dotProduct_transpose_mul_mul_mulVec]; exact hA.dotProduct_mulVec_nonneg (B *ᵥ x)⟩

/-- Congruence `B * A * Bᵀ` preserves real positive semidefiniteness for any rectangular `B`. -/
theorem IsRealPosSemidef.mul_mul_transpose_same [Fintype m] {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) (B : Matrix m n R) : (B * A * Bᵀ).IsRealPosSemidef := by
  simpa only [transpose_transpose] using hA.transpose_mul_mul_same Bᵀ

/-- Congruence `Bᵀ * A * B` preserves real positive definiteness when `B.mulVec` is injective. -/
theorem IsRealPosDef.transpose_mul_mul_same [Fintype m] {A : Matrix n n R}
    (hA : A.IsRealPosDef) {B : Matrix n m R} (hB : Function.Injective B.mulVec) :
    (Bᵀ * A * B).IsRealPosDef :=
  ⟨isSymm_transpose_mul_mul hA.isSymm B, fun x hx ↦ by
    rw [dotProduct_transpose_mul_mul_mulVec]
    exact hA.dotProduct_mulVec_pos fun h0 ↦ hx (hB (h0.trans (mulVec_zero B).symm))⟩

/-- Congruence `B * A * Bᵀ` preserves real positive definiteness when `B.vecMul` is injective. -/
theorem IsRealPosDef.mul_mul_transpose_same [Fintype m] {A : Matrix n n R}
    (hA : A.IsRealPosDef) {B : Matrix m n R} (hB : Function.Injective B.vecMul) :
    (B * A * Bᵀ).IsRealPosDef := by
  have hBT : Function.Injective Bᵀ.mulVec := fun _ _ h ↦
    hB (by simpa only [mulVec_transpose] using h)
  simpa only [transpose_transpose] using hA.transpose_mul_mul_same hBT

/-- Invertible congruence `Bᵀ * A * B` preserves and reflects real positive semidefiniteness. -/
theorem IsRealPosSemidef.transpose_congruence_iff [DecidableEq n] {A B : Matrix n n R}
    (hB : IsUnit B) : (Bᵀ * A * B).IsRealPosSemidef ↔ A.IsRealPosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transpose_mul_mul_same B⟩
  obtain ⟨U, rfl⟩ := hB
  have h' := h.transpose_mul_mul_same ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)
  rwa [inv_transpose_mul_transpose_mul_mul_inv A U] at h'

/-- Invertible congruence `B * A * Bᵀ` preserves and reflects real positive semidefiniteness. -/
theorem IsRealPosSemidef.congruence_iff [DecidableEq n] {A B : Matrix n n R} (hB : IsUnit B) :
    (B * A * Bᵀ).IsRealPosSemidef ↔ A.IsRealPosSemidef := by
  simpa only [transpose_transpose] using
    IsRealPosSemidef.transpose_congruence_iff (A := A) ((isUnit_transpose B).mpr hB)

/-- Invertible congruence `Bᵀ * A * B` preserves and reflects real positive definiteness. -/
theorem IsRealPosDef.transpose_congruence_iff [DecidableEq n] {A B : Matrix n n R}
    (hB : IsUnit B) : (Bᵀ * A * B).IsRealPosDef ↔ A.IsRealPosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transpose_mul_mul_same (mulVec_injective_of_isUnit hB)⟩
  obtain ⟨U, rfl⟩ := hB
  have h' := h.transpose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  rwa [inv_transpose_mul_transpose_mul_mul_inv A U] at h'

/-- Invertible congruence `B * A * Bᵀ` preserves and reflects real positive definiteness. -/
theorem IsRealPosDef.congruence_iff [DecidableEq n] {A B : Matrix n n R} (hB : IsUnit B) :
    (B * A * Bᵀ).IsRealPosDef ↔ A.IsRealPosDef := by
  simpa only [transpose_transpose] using
    IsRealPosDef.transpose_congruence_iff (A := A) ((isUnit_transpose B).mpr hB)

/-- Every principal submatrix `A.submatrix f f` of a real positive-semidefinite matrix is real
positive semidefinite. -/
theorem IsRealPosSemidef.submatrix [Fintype m] {A : Matrix n n R} (hA : A.IsRealPosSemidef)
    (f : m → n) : (A.submatrix f f).IsRealPosSemidef := by
  classical
  rw [submatrix_eq_transpose_mul_mul A f]; exact hA.transpose_mul_mul_same _

/-- Symmetric reindexing by an equivalence `e : m ≃ n` preserves and reflects real positive
semidefiniteness. -/
@[simp, grind =]
theorem isRealPosSemidef_submatrix_equiv [Fintype m] {A : Matrix n n R} (e : m ≃ n) :
    (A.submatrix e e).IsRealPosSemidef ↔ A.IsRealPosSemidef :=
  ⟨fun h ↦ by simpa [submatrix_submatrix] using h.submatrix e.symm, fun h ↦ h.submatrix e⟩

/-- Every principal submatrix `A.submatrix f f` along an injective `f` of a real
positive-definite matrix is real positive definite. -/
theorem IsRealPosDef.submatrix [Fintype m] {A : Matrix n n R} (hA : A.IsRealPosDef)
    {f : m → n} (hf : Function.Injective f) : (A.submatrix f f).IsRealPosDef := by
  classical
  rw [submatrix_eq_transpose_mul_mul A f]
  refine hA.transpose_mul_mul_same fun x y hxy ↦ funext fun j ↦ ?_
  have h := congrFun hxy (f j)
  simp only [mulVec, dotProduct, of_apply] at h
  have hsingle (z : m → R) : (∑ k : m, (if f k = f j then (1 : R) else 0) * z k) = z j := by
    rw [Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hf.ne hk])
      (fun h0 ↦ (h0 (Finset.mem_univ _)).elim)]; simp
  rwa [hsingle x, hsingle y] at h

/-- Symmetric reindexing by an equivalence `e : m ≃ n` preserves and reflects real positive
definiteness. -/
@[simp, grind =]
theorem isRealPosDef_submatrix_equiv [Fintype m] {A : Matrix n n R} (e : m ≃ n) :
    (A.submatrix e e).IsRealPosDef ↔ A.IsRealPosDef :=
  ⟨fun h ↦ by simpa [submatrix_submatrix] using h.submatrix e.symm.injective,
    fun h ↦ h.submatrix e.injective⟩

end PartialOrderBasic

section OrderedAddClosure

variable {n m R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- The sum of two real positive-semidefinite matrices is real positive semidefinite. -/
theorem IsRealPosSemidef.add {A B : Matrix n n R} (hA : A.IsRealPosSemidef)
    (hB : B.IsRealPosSemidef) : (A + B).IsRealPosSemidef :=
  ⟨hA.isSymm.add hB.isSymm, fun x ↦ by
    rw [add_mulVec, dotProduct_add]; exact add_nonneg (hA.2 x) (hB.2 x)⟩

/-- A finite sum of real positive-semidefinite matrices is real positive semidefinite. -/
theorem isRealPosSemidef_sum {ι : Type*} {A : ι → Matrix n n R} (s : Finset ι)
    (hA : ∀ i ∈ s, (A i).IsRealPosSemidef) : (∑ i ∈ s, A i).IsRealPosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- The sum of a real positive-definite and a real positive-semidefinite matrix is real positive
definite. -/
theorem IsRealPosDef.add_posSemidef {A B : Matrix n n R} (hA : A.IsRealPosDef)
    (hB : B.IsRealPosSemidef) : (A + B).IsRealPosDef :=
  ⟨hA.isSymm.add hB.isSymm, fun x hx ↦ by
    rw [add_mulVec, dotProduct_add]; exact add_pos_of_pos_of_nonneg (hA.2 x hx) (hB.2 x)⟩

/-- The sum of a real positive-semidefinite and a real positive-definite matrix is real positive
definite. -/
theorem IsRealPosDef.posSemidef_add {A B : Matrix n n R} (hA : A.IsRealPosSemidef)
    (hB : B.IsRealPosDef) : (A + B).IsRealPosDef := add_comm A B ▸ hB.add_posSemidef hA

/-- The sum of two real positive-definite matrices is real positive definite. -/
theorem IsRealPosDef.add {A B : Matrix n n R} (hA : A.IsRealPosDef) (hB : B.IsRealPosDef) :
    (A + B).IsRealPosDef := hA.add_posSemidef hB.isRealPosSemidef

/-- A block-diagonal matrix with real positive-definite diagonal blocks is real positive
definite. -/
theorem IsRealPosDef.fromBlocks_zero [Fintype m] {A : Matrix n n R} {D : Matrix m m R}
    (hA : A.IsRealPosDef) (hD : D.IsRealPosDef) : (Matrix.fromBlocks A 0 0 D).IsRealPosDef := by
  refine ⟨IsSymm.fromBlocks hA.isSymm transpose_zero hD.isSymm, fun x hx ↦ ?_⟩
  have hsplit : x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
      (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr x]
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type]; rfl
  rw [hsplit]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (funext fun i ↦ by
      cases i with | inl j => exact congrFun h1 j | inr j => exact congrFun h2 j)
    exact add_pos_of_nonneg_of_pos (hA.isRealPosSemidef.2 _) (hD.2 _ h2)
  · exact add_pos_of_pos_of_nonneg (hA.2 _ h1) (hD.isRealPosSemidef.2 _)

end OrderedAddClosure

section ScalarClosure

variable {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]

/-- Nonnegative scalar multiples preserve real positive semidefiniteness. -/
theorem IsRealPosSemidef.smul [IsOrderedRing R] {A : Matrix n n R} (hA : A.IsRealPosSemidef)
    {c : R} (hc : 0 ≤ c) : (c • A).IsRealPosSemidef :=
  ⟨hA.isSymm.smul c, fun x ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg hc (hA.2 x)⟩

/-- Strictly positive scalar multiples preserve real positive definiteness. -/
theorem IsRealPosDef.smul [IsStrictOrderedRing R] {A : Matrix n n R} (hA : A.IsRealPosDef)
    {c : R} (hc : 0 < c) : (c • A).IsRealPosDef :=
  ⟨hA.isSymm.smul c, fun x hx ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hc (hA.2 x hx)⟩

end ScalarClosure

section LinearOrderBasic

variable {n m R : Type*} [Fintype n] [CommRing R] [LinearOrder R]

/-- A diagonal matrix `diagonal d` is real positive semidefinite iff every entry `d i ≥ 0`. -/
theorem isRealPosSemidef_diagonal_iff [DecidableEq n] [IsOrderedRing R] {d : n → R} :
    (diagonal d).IsRealPosSemidef ↔ ∀ i, 0 ≤ d i :=
  ⟨fun h i ↦ by simpa using h.diag_nonneg i, fun hd ↦ ⟨isSymm_diagonal d, fun x ↦ by
    rw [dotProduct_diagonal_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (mul_self_nonneg (x i))⟩⟩

/-- A diagonal matrix `diagonal d` is real positive definite iff every entry `d i > 0`. -/
theorem isRealPosDef_diagonal_iff [DecidableEq n] [IsStrictOrderedRing R] {d : n → R} :
    (diagonal d).IsRealPosDef ↔ ∀ i, 0 < d i :=
  ⟨fun h i ↦ by simpa using h.diag_pos i, fun hd ↦ ⟨isSymm_diagonal d, fun x hx ↦ by
    rw [dotProduct_diagonal_mulVec]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd j).le (mul_self_nonneg (x j)))
      ⟨i, Finset.mem_univ i, mul_pos (hd i) (mul_self_pos.mpr hi)⟩⟩⟩

/-- The identity matrix is real positive semidefinite over any linearly ordered ring. -/
@[simp]
theorem isRealPosSemidef_one [DecidableEq n] [IsOrderedRing R] :
    (1 : Matrix n n R).IsRealPosSemidef := by
  rw [← diagonal_one, isRealPosSemidef_diagonal_iff]; exact fun _ ↦ zero_le_one

/-- The identity matrix is real positive definite over any strictly ordered ring. -/
@[simp]
theorem isRealPosDef_one [DecidableEq n] [IsStrictOrderedRing R] :
    (1 : Matrix n n R).IsRealPosDef := by
  rw [← diagonal_one, isRealPosDef_diagonal_iff]; exact fun _ ↦ zero_lt_one

/-- Every rank-one outer product `vecMulVec v v` is real positive semidefinite. -/
theorem isRealPosSemidef_vecMulVec_self [IsOrderedRing R] (v : n → R) :
    (Matrix.vecMulVec v v).IsRealPosSemidef :=
  ⟨transpose_vecMulVec v v, fun x ↦ by
    have hq : x ⬝ᵥ Matrix.vecMulVec v v *ᵥ x = (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
      simp only [vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, dotProduct_comm x v]
    rw [hq]; exact mul_self_nonneg (v ⬝ᵥ x)⟩

/-- Any Gram matrix `Bᵀ * B` is real positive semidefinite. -/
theorem isRealPosSemidef_transpose_mul_self [Fintype m] [IsOrderedRing R] (B : Matrix m n R) :
    (Bᵀ * B).IsRealPosSemidef := by
  classical
  simpa only [Matrix.mul_one] using
    (isRealPosSemidef_one (n := m) (R := R)).transpose_mul_mul_same B

/-- Any Gram matrix `B * Bᵀ` is real positive semidefinite. -/
theorem isRealPosSemidef_mul_transpose_self [Fintype m] [IsOrderedRing R] (B : Matrix n m R) :
    (B * Bᵀ).IsRealPosSemidef := by
  simpa only [transpose_transpose] using isRealPosSemidef_transpose_mul_self Bᵀ

/-- A `1 × 1` matrix is real positive semidefinite iff its sole entry is nonnegative. -/
@[simp, grind =]
theorem isRealPosSemidef_fin_one_iff [IsOrderedRing R] {A : Matrix (Fin 1) (Fin 1) R} :
    A.IsRealPosSemidef ↔ 0 ≤ A 0 0 := by
  conv_lhs => rw [eq_diagonal_fin_one A]
  rw [isRealPosSemidef_diagonal_iff]; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- A `1 × 1` matrix is real positive definite iff its sole entry is strictly positive. -/
@[simp, grind =]
theorem isRealPosDef_fin_one_iff [IsStrictOrderedRing R] {A : Matrix (Fin 1) (Fin 1) R} :
    A.IsRealPosDef ↔ 0 < A 0 0 := by
  conv_lhs => rw [eq_diagonal_fin_one A]
  rw [isRealPosDef_diagonal_iff]; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- Division-free `2 × 2` determinant nonnegativity over any strictly ordered commutative ring. -/
theorem IsRealPosSemidef.two_by_two_det_nonneg [IsStrictOrderedRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsRealPosSemidef) :
    0 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  have hsymm : A 1 0 = A 0 1 := hA.isSymm.apply 0 1
  have ha : 0 ≤ A 0 0 := hA.diag_nonneg 0
  have hc : 0 ≤ A 1 1 := hA.diag_nonneg 1
  rw [hsymm]
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hq := hA.dotProduct_mulVec_nonneg ![-(A 1 1 + 1), A 0 1]
    have hcalc : ![-(A 1 1 + 1), A 0 1] ⬝ᵥ A *ᵥ ![-(A 1 1 + 1), A 0 1] =
        -(A 1 1 + 2) * (A 0 1 * A 0 1) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hsymm, ← ha0]; ring
    rw [hcalc] at hq
    have hsq0 : A 0 1 * A 0 1 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (by linarith : (0 : R) < A 1 1 + 2))
        (mul_self_nonneg (A 0 1))
    rw [← ha0, zero_mul, hsq0, sub_self]
  · have hq := hA.dotProduct_mulVec_nonneg ![-A 0 1, A 0 0]
    have hcalc : ![-A 0 1, A 0 0] ⬝ᵥ A *ᵥ ![-A 0 1, A 0 0] =
        A 0 0 * (A 0 0 * A 1 1 - A 0 1 * A 0 1) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hsymm]; ring
    rw [hcalc] at hq; exact nonneg_of_mul_nonneg_right hq ha_pos

end LinearOrderBasic

/-! ### 3. Cauchy–Schwarz, determinants, Sylvester's criterion, and principal-minor criterion -/

section DeterminantAndMinorCriteria

variable {n R : Type*} [Fintype n] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Cauchy–Schwarz inequality** for a real positive-semidefinite matrix over any strictly ordered
commutative ring. -/
theorem IsRealPosSemidef.dotProduct_mulVec_sq_le {A : Matrix n n R} (hA : A.IsRealPosSemidef)
    (x y : n → R) : (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  let B : Matrix n (Fin 2) R := Matrix.of fun i j ↦ Fin.cases (x i) (fun _ ↦ y i) j
  have hG : (Bᵀ * A * B).IsRealPosSemidef := hA.transpose_mul_mul_same B
  have hentry (a b : Fin 2) : (Bᵀ * A * B) a b = B.col a ⬝ᵥ A *ᵥ B.col b := by
    rw [Matrix.mul_apply, dotProduct]
    simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, col_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hdet := hG.two_by_two_det_nonneg
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hG.isSymm.apply 0 1, hentry 0 1,
    show B.col 0 = x from rfl, show B.col 1 = y from rfl, ← sq] at hdet
  exact sub_nonneg.mp hdet

/-- Kernel characterization: `x ⬝ᵥ A *ᵥ x = 0` if and only if `A *ᵥ x = 0`. -/
theorem IsRealPosSemidef.dotProduct_mulVec_zero_iff {A : Matrix n n R} (hA : A.IsRealPosSemidef)
    {x : n → R} : x ⬝ᵥ A *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, dotProduct_zero]⟩
  classical
  ext i
  have hcs := hA.dotProduct_mulVec_sq_le x (Pi.single i 1)
  rw [hx, zero_mul] at hcs
  have h0 : x ⬝ᵥ A *ᵥ Pi.single i 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  rwa [hA.isSymm.dotProduct_mulVec_comm, single_dotProduct, one_mul] at h0

/-- A real positive-semidefinite matrix is positive definite if and only if `A.mulVec` is
injective. -/
theorem IsRealPosSemidef.isRealPosDef_iff_mulVec_injective {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) : A.IsRealPosDef ↔ Function.Injective A.mulVec :=
  ⟨IsRealPosDef.mulVec_injective, fun hinj ↦ ⟨hA.isSymm, fun x hx ↦
    lt_of_le_of_ne (hA.2 x) fun h0 ↦
      hx (hinj ((hA.dotProduct_mulVec_zero_iff.mp h0.symm).trans (mulVec_zero A).symm))⟩⟩

/-- The determinant of a real positive-definite matrix over a strictly ordered commutative ring is
strictly positive. -/
theorem IsRealPosDef.det_pos [DecidableEq n] {A : Matrix n n R} (hA : A.IsRealPosDef) :
    0 < A.det := by
  suffices ∀ k (N : Matrix (Fin k) (Fin k) R), N.IsRealPosDef → 0 < N.det by
    rw [← det_submatrix_equiv_self (Fintype.equivFin n).symm A]
    exact this _ _ (hA.submatrix (Fintype.equivFin n).symm.injective)
  intro k
  induction k with
  | zero => intro N _; simp
  | succ k ih =>
    intro N hN
    set M := N.submatrix Fin.succ Fin.succ with hM_def
    set v : Fin (k + 1) → R := N.adjugate.col 0 with hv_def
    have hvM : v 0 = M.det := by simp [hM_def, hv_def, adjugate_fin_succ_eq_det_submatrix]
    have hM_pos : 0 < M.det := ih M (hN.submatrix (Fin.succ_injective k))
    have hNv : N *ᵥ v = fun i ↦ if i = 0 then N.det else 0 := by
      ext i; simp [hv_def, ← col_mul_eq_mulVec_col, mul_adjugate, Matrix.one_apply]
    have hv0 : v ≠ 0 := fun h0 ↦ hM_pos.ne' (by simp [← hvM, h0])
    have hprod : 0 < M.det * N.det := by simpa [hNv, dotProduct, hvM] using hN.2 v hv0
    exact pos_of_mul_pos_right hprod hM_pos.le

/-- A real positive-semidefinite matrix is positive definite iff its determinant is nonzero. -/
theorem IsRealPosSemidef.isRealPosDef_iff_det_ne_zero [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) : A.IsRealPosDef ↔ A.det ≠ 0 :=
  ⟨fun h ↦ h.det_pos.ne', fun hdet ↦
    hA.isRealPosDef_iff_mulVec_injective.mpr (mulVec_injective_of_det_ne_zero hdet)⟩

/-- The determinant of a real positive-semidefinite matrix is nonnegative. -/
theorem IsRealPosSemidef.det_nonneg [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) : 0 ≤ A.det :=
  if hdet : A.det = 0 then hdet.symm.le else (hA.isRealPosDef_iff_det_ne_zero.mpr hdet).det_pos.le

/-- Every principal minor of a real positive-semidefinite matrix is nonnegative. -/
theorem IsRealPosSemidef.principalMinor_nonneg [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) (s : Finset n) : 0 ≤ A.principalMinor s := by
  rw [principalMinor_def]; exact (hA.submatrix Subtype.val).det_nonneg

/-- Every principal minor of a real positive-definite matrix is strictly positive. -/
theorem IsRealPosDef.principalMinor_pos [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsRealPosDef) (s : Finset n) : 0 < A.principalMinor s := by
  rw [principalMinor_def]; exact (hA.submatrix Subtype.val_injective).det_pos

/-- Every leading principal minor of a real positive-semidefinite matrix is nonnegative. -/
theorem IsRealPosSemidef.leadingPrincipalMinor_nonneg {k p : ℕ} {A : Matrix (Fin k) (Fin k) R}
    (hA : A.IsRealPosSemidef) (hp : p ≤ k) : 0 ≤ A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def]
  exact (hA.submatrix (Fin.castLE hp)).det_nonneg

/-- Every leading principal minor of a real positive-definite matrix is strictly positive. -/
theorem IsRealPosDef.leadingPrincipalMinor_pos {k p : ℕ} {A : Matrix (Fin k) (Fin k) R}
    (hA : A.IsRealPosDef) (hp : p ≤ k) : 0 < A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def]
  exact (hA.submatrix (Fin.castLE_injective hp)).det_pos

end DeterminantAndMinorCriteria

section OrderedFieldCriteria

variable {n R : Type*} [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every real positive-definite matrix over an ordered field is a unit. -/
theorem IsRealPosDef.isUnit [DecidableEq n] {A : Matrix n n R} (hA : A.IsRealPosDef) : IsUnit A :=
  (isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA.det_pos.ne')

/-- A real PSD matrix over an ordered field is positive definite if and only if it is invertible. -/
theorem IsRealPosSemidef.isRealPosDef_iff_isUnit [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsRealPosSemidef) : A.IsRealPosDef ↔ IsUnit A := by
  rw [hA.isRealPosDef_iff_det_ne_zero, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The inverse of a real positive-definite matrix over an ordered field is positive definite. -/
theorem IsRealPosDef.inv [DecidableEq n] {A : Matrix n n R} (hA : A.IsRealPosDef) :
    A⁻¹.IsRealPosDef := by
  have heq : (A⁻¹)ᵀ * A * A⁻¹ = A⁻¹ := by
    rw [transpose_nonsing_inv, hA.isSymm.eq, Matrix.mul_assoc,
      mul_nonsing_inv A (Ne.isUnit hA.det_pos.ne'), Matrix.mul_one]
  rw [← heq]
  exact (IsRealPosDef.transpose_congruence_iff (isUnit_nonsing_inv_iff.mpr hA.isUnit)).mpr hA

/-- The inverse `A⁻¹` is real positive definite if and only if `A` is real positive definite. -/
@[simp, grind =]
theorem isRealPosDef_inv_iff [DecidableEq n] {A : Matrix n n R} :
    A⁻¹.IsRealPosDef ↔ A.IsRealPosDef := by
  refine ⟨fun h ↦ ?_, IsRealPosDef.inv⟩
  let _ : Invertible A := (isUnit_nonsing_inv_iff.mp h.isUnit).invertible
  simpa only [inv_inv_of_invertible] using h.inv

/-- The nonsingular inverse of a real PSD matrix over an ordered field is PSD (`0` if singular). -/
theorem IsRealPosSemidef.inv [DecidableEq n] {A : Matrix n n R} (hA : A.IsRealPosSemidef) :
    A⁻¹.IsRealPosSemidef := by
  by_cases h : IsUnit A.det
  · exact ((hA.isRealPosDef_iff_det_ne_zero.mpr h.ne_zero).inv).isRealPosSemidef
  · rw [nonsing_inv_apply_not_isUnit A h]; exact isRealPosSemidef_zero

/-- **Sylvester's criterion** over an arbitrary ordered field: a symmetric `k × k` matrix is real
positive definite if and only if all of its leading principal minors are strictly positive. -/
theorem IsSymm.isRealPosDef_iff_leadingPrincipalMinor_pos {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} (hA : A.IsSymm) :
    A.IsRealPosDef ↔ ∀ (p : ℕ) (hp : p ≤ k), 0 < A.leadingPrincipalMinor hp := by
  refine ⟨fun h _ hp ↦ h.leadingPrincipalMinor_pos hp, fun hmin ↦ ?_⟩
  induction k with
  | zero => exact isRealPosDef_of_isEmpty A
  | succ m ih =>
    -- Step 1: Apply the induction hypothesis to the leading `m × m` principal block `A₁₁`.
    let A₁₁ := A.leadingPrincipalSubmatrix (Nat.le_succ m)
    have hA₁₁ : A₁₁.IsRealPosDef := ih
      (by dsimp only [A₁₁]; rw [leadingPrincipalSubmatrix_def]; exact hA.submatrix _) fun p hp ↦ by
        have heq : A₁₁.leadingPrincipalMinor hp =
            A.leadingPrincipalMinor (hp.trans (Nat.le_succ m)) := by
          simp only [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def, A₁₁,
            submatrix_submatrix]; congr 2
        exact heq ▸ hmin p (hp.trans (Nat.le_succ m))
    -- Step 2: Partition `A` into `[A₁₁, B; Bᵀ, D]` and deduce positivity of the Schur complement.
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let B := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let D := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    have hM_eq : A.submatrix e e = Matrix.fromBlocks A₁₁ B Bᵀ D := by
      ext (i | i) (j | j) <;> first | rfl | exact hA.apply (e (Sum.inl j)) (e (Sum.inr i))
    let _ : Invertible A₁₁ := hA₁₁.isUnit.invertible
    have hdetA_pos : 0 < A.det := by
      simpa [leadingPrincipalMinor_self] using hmin (m + 1) le_rfl
    have hdetM : A.det = A₁₁.det * (D - Bᵀ * ⅟A₁₁ * B).det := by
      rw [← det_submatrix_equiv_self e A, hM_eq, det_fromBlocks₁₁]
    have hS_pos : 0 < (D - Bᵀ * ⅟A₁₁ * B).det :=
      pos_of_mul_pos_right (hdetM ▸ hdetA_pos) hA₁₁.det_pos.le
    have hS_pd : (D - Bᵀ * ⅟A₁₁ * B).IsRealPosDef := by
      rw [isRealPosDef_fin_one_iff]; rwa [det_fin_one] at hS_pos
    -- Step 3: Factor `A.submatrix e e` via unit upper-triangular congruence `Lᵀ * diag * L`.
    have hinv_symm : (⅟A₁₁)ᵀ = ⅟A₁₁ := by
      rw [invOf_eq_nonsing_inv, transpose_nonsing_inv, hA₁₁.isSymm.eq]
    let L : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) R := Matrix.fromBlocks 1 (⅟A₁₁ * B) 0 1
    have hL_trans : Lᵀ = Matrix.fromBlocks 1 0 (Bᵀ * ⅟A₁₁) 1 := by
      simp only [L, fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul, hinv_symm]
    have hfactor : A.submatrix e e = Lᵀ * Matrix.fromBlocks A₁₁ 0 0 (D - Bᵀ * ⅟A₁₁ * B) * L := by
      rw [hM_eq, hL_trans]; exact fromBlocks_eq_of_invertible₁₁ A₁₁ B Bᵀ D
    exact (isRealPosDef_submatrix_equiv e).mp <| hfactor ▸
      (IsRealPosDef.transpose_congruence_iff (isUnit_fromBlocks_zero₂₁.mpr
        ⟨isUnit_one, isUnit_one⟩)).mpr (hA₁₁.fromBlocks_zero hS_pd)

/-- **Principal-minor criterion** over an arbitrary ordered field: a symmetric `k × k` matrix is
real positive semidefinite if and only if all of its principal minors are nonnegative. -/
theorem IsSymm.isRealPosSemidef_iff_principalMinor_nonneg {k : ℕ}
    {A : Matrix (Fin k) (Fin k) R} (hA : A.IsSymm) :
    A.IsRealPosSemidef ↔ ∀ s : Finset (Fin k), 0 ≤ A.principalMinor s := by
  refine ⟨fun h s ↦ h.principalMinor_nonneg s, fun hmin ↦ ⟨hA, fun x ↦ ?_⟩⟩
  -- Step 1: Every diagonal perturbation `A + ε • 1` (`ε > 0`) is positive definite by Sylvester.
  have hpert (ε : R) (hε : 0 < ε) : (A + ε • (1 : Matrix (Fin k) (Fin k) R)).IsRealPosDef := by
    rw [(hA.add (isSymm_one.smul ε)).isRealPosDef_iff_leadingPrincipalMinor_pos]
    intro p hp
    let e : Fin p ↪ Fin k := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
    have hsub : (A + ε • (1 : Matrix (Fin k) (Fin k) R)).leadingPrincipalSubmatrix hp =
        A.leadingPrincipalSubmatrix hp + diagonal (fun _ : Fin p ↦ ε) := by
      ext i j; simp only [leadingPrincipalSubmatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, (Fin.castLE_injective hp).eq_iff]
      split_ifs <;> ring
    rw [leadingPrincipalMinor_def, hsub, det_add_diagonal_eq_sum_principalMinor]
    have h0 : 0 < (∏ _ ∈ (∅ : Finset (Fin p))ᶜ, ε) *
        (A.leadingPrincipalSubmatrix hp).principalMinor ∅ := by
      rw [principalMinor_empty, mul_one, Finset.compl_empty]; exact Finset.prod_pos fun _ _ ↦ hε
    refine lt_of_lt_of_le h0 (Finset.single_le_sum (fun s _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hε.le) ?_) (Finset.mem_univ ∅))
    rw [leadingPrincipalSubmatrix_def]; change 0 ≤ (A.submatrix e e).principalMinor s
    rw [principalMinor_submatrix A e s]; exact hmin (s.map e)
  -- Step 2: If `x ⬝ᵥ A *ᵥ x < 0`, choosing `ε = -(x ⬝ᵥ A *ᵥ x) / (2 * (x ⬝ᵥ x))` contradicts PD.
  by_contra hlt; push Not at hlt
  have hx0 : x ≠ 0 := by rintro rfl; simp at hlt
  have hxx : 0 < x ⬝ᵥ x := by
    simpa only [one_mulVec] using (isRealPosDef_one (n := Fin k) (R := R)).dotProduct_mulVec_pos hx0
  let ε : R := -(x ⬝ᵥ A *ᵥ x) / (2 * (x ⬝ᵥ x))
  have hpos := (hpert ε (div_pos (neg_pos.mpr hlt) (mul_pos zero_lt_two hxx))).2 x hx0
  have heval : x ⬝ᵥ (A + ε • (1 : Matrix (Fin k) (Fin k) R)) *ᵥ x = (x ⬝ᵥ A *ᵥ x) / 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hxx_ne : x ⬝ᵥ x ≠ 0 := hxx.ne'; dsimp only [ε]; field_simp; ring
  rw [heval] at hpos; linarith

end OrderedFieldCriteria

/-! ### 4. Diagonalization, Schur product theorem, Gram factorization, and pushforward -/

section OrderedFieldDiagonalizationAndSchur

variable {n R : Type*} [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma exists_isUnit_transpose_mul_diagonal_mul [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsSymm) :
    ∃ (Q : Matrix n n R) (d : n → R), IsUnit Q ∧ A = Qᵀ * diagonal d * Q := by
  let _ : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  obtain ⟨P, d, hP, hdiag⟩ := hA.exists_isUnit_transpose_mul_mul_eq_diagonal
  obtain ⟨U, rfl⟩ := hP
  exact ⟨(U⁻¹ : (Matrix n n R)ˣ), d, (U⁻¹).isUnit,
    by rw [← hdiag, inv_transpose_mul_transpose_mul_mul_inv A U]⟩

/-- Weighted rank-one sum decomposition over an arbitrary ordered field: `A` is real positive
semidefinite if and only if `A = ∑ i, d i • vecMulVec (v i) (v i)` with `∀ i, 0 ≤ d i`. -/
theorem isRealPosSemidef_iff_exists_sum_smul_vecMulVec {A : Matrix n n R} :
    A.IsRealPosSemidef ↔
      ∃ (d : n → R) (v : n → (n → R)),
        (∀ i, 0 ≤ d i) ∧ A = ∑ i : n, d i • Matrix.vecMulVec (v i) (v i) := by
  refine ⟨fun hA ↦ ?_, fun ⟨d, v, hd, h⟩ ↦ h ▸ isRealPosSemidef_sum Finset.univ fun i _ ↦
    (isRealPosSemidef_vecMulVec_self (v i)).smul (hd i)⟩
  classical
  obtain ⟨Q, d, hQ, rfl⟩ := exists_isUnit_transpose_mul_diagonal_mul hA.isSymm
  exact ⟨d, fun i ↦ Q.row i,
    isRealPosSemidef_diagonal_iff.mp ((IsRealPosSemidef.transpose_congruence_iff hQ).mp hA),
    transpose_mul_diagonal_mul_eq_sum d Q⟩

/-- **Schur product theorem (PSD form)** over an arbitrary ordered field: the Hadamard product of
two real positive-semidefinite matrices is real positive semidefinite. -/
theorem IsRealPosSemidef.hadamard {A B : Matrix n n R} (hA : A.IsRealPosSemidef)
    (hB : B.IsRealPosSemidef) : (A ⊙ B).IsRealPosSemidef := by
  obtain ⟨d, u, hd, rfl⟩ := isRealPosSemidef_iff_exists_sum_smul_vecMulVec.mp hA
  obtain ⟨e, v, he, rfl⟩ := isRealPosSemidef_iff_exists_sum_smul_vecMulVec.mp hB
  rw [sum_smul_vecMulVec_hadamard]
  exact isRealPosSemidef_sum Finset.univ fun i _ ↦
    isRealPosSemidef_sum Finset.univ fun j _ ↦
      (isRealPosSemidef_vecMulVec_self (u i * v j)).smul (mul_nonneg (hd i) (he j))

/-- **Schur product theorem (mixed strict form)** over an arbitrary ordered field: if `A` is real
positive definite and `B` is real positive semidefinite with strictly positive diagonal entries,
then `A ⊙ B` is real positive definite. -/
theorem IsRealPosDef.hadamard_of_isRealPosSemidef_of_diag_pos {A B : Matrix n n R}
    (hA : A.IsRealPosDef) (hB : B.IsRealPosSemidef) (hdiag : ∀ k, 0 < B k k) :
    (A ⊙ B).IsRealPosDef := by
  classical
  have hAB : (A ⊙ B).IsRealPosSemidef := hA.isRealPosSemidef.hadamard hB
  refine ⟨hAB.isSymm, fun x hx ↦ lt_of_le_of_ne (hAB.2 x) fun hzero ↦ ?_⟩
  -- Step 1: Diagonalize `A = Qᵀ D Q` (`d > 0`) and `B = Pᵀ E P` (`e ≥ 0`).
  obtain ⟨Q, d, hQ, hA_eq⟩ := exists_isUnit_transpose_mul_diagonal_mul hA.isSymm
  obtain ⟨P, e, hP, hB_eq⟩ := exists_isUnit_transpose_mul_diagonal_mul hB.isSymm
  have hd : ∀ i, 0 < d i :=
    isRealPosDef_diagonal_iff.mp ((IsRealPosDef.transpose_congruence_iff hQ).mp (hA_eq ▸ hA))
  have he : ∀ j, 0 ≤ e j := isRealPosSemidef_diagonal_iff.mp
    ((IsRealPosSemidef.transpose_congruence_iff hP).mp (hB_eq ▸ hB))
  -- Step 2: Expand `x ⬝ᵥ (A ⊙ B) *ᵥ x = 0` into nonnegative rank-one terms.
  have hsum_zero : ∑ i : n, ∑ j : n, d i * e j * ((Q.row i * P.row j) ⬝ᵥ x) ^ 2 = 0 := by
    rw [hA_eq, hB_eq, transpose_mul_diagonal_mul_eq_sum, transpose_mul_diagonal_mul_eq_sum,
      sum_smul_vecMulVec_hadamard] at hzero
    simpa only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      dotProduct_comm x (Q.row _ * P.row _), sq] using hzero.symm
  have hterm_zero : ∀ i j : n, d i * e j * ((Q.row i * P.row j) ⬝ᵥ x) ^ 2 = 0 := by
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hd i).le (he j)) (sq_nonneg _)).mp hsum_zero
    exact fun i j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hd i).le (he j)) (sq_nonneg _)).mp (houter i (by simp)) j (by simp)
  -- Step 3: Pick `k` with `x k ≠ 0`, `j` with `e j * (P j k)^2 ≠ 0`, and use invertibility of `Q`.
  obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
  have hBk_pos : 0 < ∑ j : n, e j * (P j k) ^ 2 := by
    simpa only [hB_eq, transpose_mul_diagonal_mul_eq_sum, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, row_apply, smul_eq_mul, sq] using hdiag k
  obtain ⟨j, hj⟩ : ∃ j : n, e j * (P j k) ^ 2 ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero fun j _ ↦ hall j] at hBk_pos; exact lt_irrefl 0 hBk_pos
  have hQmul : Q *ᵥ (fun l ↦ P j l * x l) = 0 := by
    ext i
    have hdot0 : (Q.row i * P.row j) ⬝ᵥ x = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hterm_zero i j)).resolve_left
        (mul_ne_zero (hd i).ne' (left_ne_zero_of_mul hj)))
    simpa [mulVec, dotProduct, row_apply, mul_assoc] using hdot0
  exact mul_ne_zero ((pow_ne_zero_iff two_ne_zero).mp (right_ne_zero_of_mul hj)) hxk
    (congrFun (mulVec_injective_of_isUnit hQ (hQmul.trans (mulVec_zero Q).symm)) k)

/-- **Schur product theorem (PD form)** over an arbitrary ordered field: the Hadamard product of
two real positive-definite matrices is real positive definite. -/
theorem IsRealPosDef.hadamard {A B : Matrix n n R} (hA : A.IsRealPosDef) (hB : B.IsRealPosDef) :
    (A ⊙ B).IsRealPosDef :=
  hA.hadamard_of_isRealPosSemidef_of_diag_pos hB.isRealPosSemidef fun k ↦ hB.diag_pos k

end OrderedFieldDiagonalizationAndSchur

section RealClosedFactorization

variable {n R : Type*} [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R]

/-- **Gram factorization (PSD form)** over a real closed field: `A` is real positive semidefinite
if and only if `A = Bᵀ * B` for some square matrix `B`. -/
theorem isRealPosSemidef_iff_exists_transpose_mul_self {A : Matrix n n R} :
    A.IsRealPosSemidef ↔ ∃ B : Matrix n n R, A = Bᵀ * B := by
  refine ⟨fun hA ↦ ?_, fun ⟨B, h⟩ ↦ h ▸ isRealPosSemidef_transpose_mul_self B⟩
  classical
  obtain ⟨Q, d, hQ, rfl⟩ := exists_isUnit_transpose_mul_diagonal_mul hA.isSymm
  have hd : ∀ i, 0 ≤ d i :=
    isRealPosSemidef_diagonal_iff.mp ((IsRealPosSemidef.transpose_congruence_iff hQ).mp hA)
  choose r hr using fun i ↦ IsRealClosed.nonneg_iff_isSquare.mp (hd i)
  refine ⟨diagonal r * Q, ?_⟩
  have hdiag : diagonal d = diagonal r * diagonal r := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [hr]
    · simp [hij]
  calc
    Qᵀ * diagonal d * Q = Qᵀ * (diagonal r * diagonal r) * Q := by rw [hdiag]
    _ = (diagonal r * Q)ᵀ * (diagonal r * Q) := by
          rw [transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]

/-- **Gram factorization (PD form)** over a real closed field: `A` is real positive definite if and
only if `A = Bᵀ * B` for some invertible square matrix `B`. -/
theorem isRealPosDef_iff_exists_isUnit_transpose_mul_self [DecidableEq n] {A : Matrix n n R} :
    A.IsRealPosDef ↔ ∃ B : Matrix n n R, IsUnit B ∧ A = Bᵀ * B := by
  refine ⟨fun hA ↦ ?_, fun ⟨B, hB, h⟩ ↦ h ▸ by
    simpa only [Matrix.mul_one] using
      (IsRealPosDef.transpose_congruence_iff hB).mpr (isRealPosDef_one (n := n) (R := R))⟩
  obtain ⟨B, hB⟩ := isRealPosSemidef_iff_exists_transpose_mul_self.mp hA.isRealPosSemidef
  have hdet : B.det ≠ 0 := fun h0 ↦
    hA.det_pos.ne' (by rw [hB, det_mul, det_transpose, h0, mul_zero])
  exact ⟨B, (isUnit_iff_isUnit_det B).mpr (Ne.isUnit hdet), hB⟩

/-- **Rank-one sum decomposition** over a real closed field: `A` is real positive semidefinite if
and only if `A = ∑ i : n, Matrix.vecMulVec (v i) (v i)` for some `v : n → (n → R)`. -/
theorem isRealPosSemidef_iff_exists_sum_vecMulVec {A : Matrix n n R} :
    A.IsRealPosSemidef ↔ ∃ v : n → (n → R), A = ∑ i : n, Matrix.vecMulVec (v i) (v i) :=
  ⟨fun hA ↦ let ⟨B, hB⟩ := isRealPosSemidef_iff_exists_transpose_mul_self.mp hA
    ⟨fun i ↦ B.row i, hB.trans (transpose_mul_self_eq_sum_vecMulVec B)⟩,
   fun ⟨v, h⟩ ↦ h ▸ isRealPosSemidef_sum Finset.univ fun i _ ↦
     isRealPosSemidef_vecMulVec_self (v i)⟩

/-- `Fin (Fintype.card n)`-indexed rank-one sum decomposition over a real closed field. -/
theorem isRealPosSemidef_iff_exists_sum_fin_vecMulVec {A : Matrix n n R} :
    A.IsRealPosSemidef ↔
      ∃ v : Fin (Fintype.card n) → (n → R),
        A = ∑ i : Fin (Fintype.card n), Matrix.vecMulVec (v i) (v i) := by
  refine ⟨fun hA ↦ ?_, fun ⟨v, h⟩ ↦ h ▸ isRealPosSemidef_sum Finset.univ fun i _ ↦
    isRealPosSemidef_vecMulVec_self (v i)⟩
  obtain ⟨v, rfl⟩ := isRealPosSemidef_iff_exists_sum_vecMulVec.mp hA
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  exact ⟨v ∘ e.symm, Fintype.sum_equiv e (fun i ↦ Matrix.vecMulVec (v i) (v i))
    (fun j ↦ Matrix.vecMulVec ((v ∘ e.symm) j) ((v ∘ e.symm) j)) fun i ↦ by simp⟩

end RealClosedFactorization

private lemma map_transpose_mul_self {n R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    {B : Matrix n n R} (f : R →+* S) :
    (Bᵀ * B).map f = (B.map f)ᵀ * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_dotProduct_mulVec {n R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    (A : Matrix n n R) (x : n → R) (f : R →+* S) :
    f (x ⬝ᵥ A *ᵥ x) = (f ∘ x) ⬝ᵥ (A.map f) *ᵥ (f ∘ x) := by
  simp only [dotProduct, mulVec, map_sum, map_mul, map_apply, Function.comp_apply]

section RealClosedPushforward

variable {n R S : Type*} [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [CommRing S] [LinearOrder S]

/-- **Ring homomorphism pushforward (PSD form)**: any ring homomorphism `f : R →+* S` out of a
real closed field into a linearly ordered commutative ring preserves real positive
semidefiniteness. -/
theorem IsRealPosSemidef.map [IsOrderedRing S] {A : Matrix n n R} (hA : A.IsRealPosSemidef)
    (f : R →+* S) : (A.map f).IsRealPosSemidef := by
  obtain ⟨B, rfl⟩ := isRealPosSemidef_iff_exists_transpose_mul_self.mp hA
  rw [map_transpose_mul_self]; exact isRealPosSemidef_transpose_mul_self (B.map f)

private lemma strictMono_of_isRealClosed [IsStrictOrderedRing S] (f : R →+* S) : StrictMono f := by
  intro a b hab
  have hsub : 0 < b - a := sub_pos.mpr hab
  obtain ⟨r, hr⟩ := IsRealClosed.nonneg_iff_isSquare.mp hsub.le
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hsub.ne' hr
  have hfr0 : f r ≠ 0 := fun h ↦ hr0 (f.injective (h.trans (map_zero f).symm))
  exact sub_pos.mp (by rw [← map_sub, hr, map_mul]; exact mul_self_pos.mpr hfr0)

/-- A ring homomorphism from an ordered real closed field into a strictly ordered commutative ring
preserves and reflects real positive semidefiniteness. -/
@[simp, grind =]
theorem isRealPosSemidef_map_iff [IsStrictOrderedRing S] {A : Matrix n n R} (f : R →+* S) :
    (A.map f).IsRealPosSemidef ↔ A.IsRealPosSemidef := by
  refine ⟨fun h ↦ ⟨(isSymm_map_iff f.injective).mp h.isSymm, fun x ↦ ?_⟩, fun h ↦ h.map f⟩
  rw [← (strictMono_of_isRealClosed f).le_iff_le, map_zero, map_dotProduct_mulVec]
  exact h.2 (f ∘ x)

/-- **Ring homomorphism pushforward (PD form)**: any ring homomorphism `f : R →+* S` out of a
real closed field into a strictly ordered commutative ring preserves real positive definiteness. -/
theorem IsRealPosDef.map [IsStrictOrderedRing S] {A : Matrix n n R} (hA : A.IsRealPosDef)
    (f : R →+* S) : (A.map f).IsRealPosDef := by
  classical
  obtain ⟨B, hB, rfl⟩ := isRealPosDef_iff_exists_isUnit_transpose_mul_self.mp hA
  have hBf : IsUnit (B.map f) := by rw [← RingHom.mapMatrix_apply]; exact hB.map f.mapMatrix
  rw [map_transpose_mul_self, ← Matrix.mul_one ((B.map f)ᵀ)]
  exact (IsRealPosDef.transpose_congruence_iff hBf).mpr (isRealPosDef_one (n := n) (R := S))

/-- A ring homomorphism from an ordered real closed field into a strictly ordered commutative ring
preserves and reflects real positive definiteness. -/
@[simp, grind =]
theorem isRealPosDef_map_iff [IsStrictOrderedRing S] {A : Matrix n n R} (f : R →+* S) :
    (A.map f).IsRealPosDef ↔ A.IsRealPosDef := by
  refine ⟨fun h ↦ ⟨(isSymm_map_iff f.injective).mp h.isSymm, fun x hx ↦ ?_⟩, fun h ↦ h.map f⟩
  have hfx : f ∘ x ≠ 0 := fun h0 ↦
    hx (funext fun i ↦ f.injective ((congrFun h0 i).trans (map_zero f).symm))
  rw [← (strictMono_of_isRealClosed f).lt_iff_lt, map_zero, map_dotProduct_mulVec]
  exact h.2 (f ∘ x) hfx

end RealClosedPushforward

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive-definite `2 × 2` witness over `ℝ` (`PosDef` via bridge, `det = 3`). -/
theorem exists_isRealPosDef_finTwo_real :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsRealPosDef ∧ A.PosDef ∧ A.det = 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hpd : A.IsRealPosDef := by
    refine ⟨IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A], fun x hx ↦ ?_⟩
    have hq : x ⬝ᵥ A *ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, A, of_apply]; norm_num; ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1 <;> nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg (x 0 + x 1),
      sq_nonneg (x 0), sq_nonneg (x 1)]
  exact ⟨A, hpd, isRealPosDef_iff_posDef.mp hpd, by rw [det_fin_two]; simp [A]; norm_num⟩

/-- Separating witness over `ℝ`: a `2 × 2` rank-one PSD matrix that is not positive definite. -/
theorem exists_isRealPosSemidef_not_isRealPosDef_finTwo_real :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsRealPosSemidef ∧ ¬ A.IsRealPosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1)
  exact ⟨A, isRealPosSemidef_vecMulVec_self _, fun hpd ↦
    hpd.det_pos.ne' (by rw [det_fin_two]; simp [A, vecMulVec_apply])⟩

/-- Sharpness witness over `ℝ`: a `2 × 2` symmetric matrix with positive diagonal, not PSD. -/
theorem exists_isSymm_diag_pos_not_isRealPosSemidef_finTwo_real :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ (∀ i, 0 < A i i) ∧ ¬ A.IsRealPosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 2
  refine ⟨A, IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
    fun i ↦ by simp [A], fun hpsd ↦ ?_⟩
  have hdet := hpsd.two_by_two_det_nonneg
  simp only [A, of_apply] at hdet; norm_num at hdet

/-- Sharpness of `IsRealClosed` for Gram factorization: over `ℚ`, `[[2]]` is real positive
definite yet admits no factorization `A = Bᵀ * B` over `ℚ`. -/
theorem exists_isRealPosDef_not_transpose_mul_self_rat :
    ∃ A : Matrix (Fin 1) (Fin 1) ℚ,
      A.IsRealPosDef ∧ ¬ ∃ B : Matrix (Fin 1) (Fin 1) ℚ, A = Bᵀ * B := by
  let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ (2 : ℚ)
  refine ⟨A, isRealPosDef_fin_one_iff.mpr (by simp [A]), fun ⟨B, hB⟩ ↦ ?_⟩
  have hsq : IsSquare (2 : ℚ) :=
    ⟨B 0 0, by simpa [A, Matrix.mul_apply] using congrFun (congrFun hB 0) 0⟩
  obtain ⟨k, hk⟩ := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using hsq)
  rcases le_or_gt k 1 with hk1 | hk2
  · interval_cases k <;> omega
  · nlinarith

end Witnesses

end Matrix

end
