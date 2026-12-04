module

public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.RingTheory.Norm.Transitivity

/-!
# Commutative Block Determinants, Silvester's Theorem, and Kronecker-Sum Formulas

This module develops Silvester's commutative block determinant theory, the four sharp
single-commutator `2 × 2` block determinant theorems, diagonal-override and Kronecker-sum block
matrix lifts over singly generated subalgebras, and polynomial/spectral Kronecker-sum determinant
formulas over arbitrary commutative rings on top of `Mathlib.LinearAlgebra.Matrix.Block`,
`Mathlib.Data.Matrix.Composition`, `Mathlib.RingTheory.Norm.Transitivity` (`Matrix.det_det`), and
`PaperLib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kroneckerSum`):

1. **Single-commutator `2 × 2` block determinant theorems**:
   when a single adjacent row or column pair of square `n × n` blocks commutes in
   `fromBlocks A B C D` over any commutative ring `R`, the block determinant collapses to a single
   `n × n` determinant without requiring invertibility of any block
   (`Matrix.det_fromBlocks_of_commute_bottom`, `Matrix.det_fromBlocks_of_commute_right`,
   `Matrix.det_fromBlocks_of_commute_top`, `Matrix.det_fromBlocks_of_commute_left`).
2. **Silvester's commutative block determinant theorem**:
   for any ring homomorphism `φ : S →+* Matrix n n R` from a commutative ring `S`, flattening
   `M.map φ` along `Matrix.comp` has determinant `(φ M.det).det` (`Matrix.det_comp_map_ringHom`,
   reorienting `Matrix.det_det`), specialized to commutative subrings
   (`Matrix.det_comp_map_subring`), commutative subalgebras (`Matrix.det_comp_map_subalgebra`),
   singly generated subalgebras `Algebra.adjoin R {B}` (`Matrix.det_comp_map_adjoin_singleton`),
   and polynomial matrix evaluation (`Matrix.det_comp_map_aeval`).
3. **Diagonal-override and Kronecker-sum block lifts**:
   `Matrix.diagBlockOverride` and its `Algebra.adjoin R {B}` lift `Matrix.diagBlockOverrideAdjoin`,
   together with the unconditional Kronecker-sum lift `Matrix.kroneckerSumBlockAdjoin`,
   their agreement when `A` has zero diagonal (`Matrix.comp_diagBlockOverride_of_diag_eq_zero`,
   `Matrix.diagBlockOverrideAdjoin_eq_kroneckerSumBlockAdjoin_of_diag_eq_zero`), and their
   subalgebra and flattened determinant reductions (`Matrix.det_comp_diagBlockOverride`,
   `Matrix.det_kroneckerSumBlockAdjoin`, `Matrix.coe_det_kroneckerSumBlockAdjoin`,
   `Matrix.det_diagBlockOverrideAdjoin_of_diag_eq_zero`,
   `Matrix.coe_det_diagBlockOverrideAdjoin_of_diag_eq_zero`).
4. **Kronecker-sum and Kronecker-difference polynomial determinant formulas**:
   unconditional Kronecker-difference and Kronecker-sum reductions via `Polynomial.aeval`
   (`Matrix.eval_det_map_C_sub_X_smul_one`, `Matrix.comp_map_aeval_map_C_sub_X_smul_one`,
   `Matrix.comp_map_aeval_neg_map_C_sub_X_smul_one`,
   `Matrix.det_kronecker_one_sub_one_kronecker_eq_det_aeval`,
   `Matrix.det_kroneckerSum_eq_det_aeval_neg`,
   `Matrix.det_kroneckerSum_eq_det_aeval_neg_charpoly`, `Matrix.det_kroneckerSum_comm`),
   factored and negation-symmetric spectral products (`Matrix.det_kroneckerSum_eq_prod_det_add`,
   `Matrix.det_kroneckerSum_eq_prod_det_sub_of_comp_neg_X`,
   `Matrix.det_kroneckerSum_eq_prod_eval_of_comp_neg_X`), and Stephanos's eigenvalue-sum product
   formula (`Matrix.det_kroneckerSum_eq_prod_add`).
5. **Nontrivial concrete witnesses and sharpness over `ℤ`**:
   explicit `Fin 2` witnesses demonstrating the single-commutator theorem with non-commuting
   remaining blocks, sharpness showing commutativity cannot be dropped, concrete Kronecker-sum
   determinants (`720` and `11`), and sharpness showing the `-X` parity condition cannot be dropped.

## Main declarations

* `Matrix.det_fromBlocks_of_commute_bottom`, `Matrix.det_fromBlocks_of_commute_right`,
  `Matrix.det_fromBlocks_of_commute_top`, `Matrix.det_fromBlocks_of_commute_left`: all four sharp
  single-commutator `2 × 2` block determinant formulas over arbitrary commutative rings.
* `Matrix.det_comp_map_ringHom`, `Matrix.det_comp_map_subring`, `Matrix.det_comp_map_subalgebra`,
  `Matrix.det_comp_map_adjoin_singleton`, `Matrix.det_comp_map_aeval`: Silvester's commutative
  block determinant theorem.
* `Matrix.diagBlockOverride`, `Matrix.diagBlockOverrideAdjoin`, `Matrix.kroneckerSumBlockAdjoin`,
  `Matrix.comp_diagBlockOverride_of_diag_eq_zero`,
  `Matrix.diagBlockOverrideAdjoin_eq_kroneckerSumBlockAdjoin_of_diag_eq_zero`,
  `Matrix.det_comp_diagBlockOverride`, `Matrix.det_kroneckerSumBlockAdjoin`,
  `Matrix.coe_det_kroneckerSumBlockAdjoin`,
  `Matrix.det_diagBlockOverrideAdjoin_of_diag_eq_zero`,
  `Matrix.coe_det_diagBlockOverrideAdjoin_of_diag_eq_zero`: diagonal-override and Kronecker-sum
  block lifts and subalgebra determinant reductions.
* `Matrix.eval_det_map_C_sub_X_smul_one`, `Matrix.comp_map_aeval_map_C_sub_X_smul_one`,
  `Matrix.comp_map_aeval_neg_map_C_sub_X_smul_one`,
  `Matrix.det_kronecker_one_sub_one_kronecker_eq_det_aeval`,
  `Matrix.det_kroneckerSum_eq_det_aeval_neg`,
  `Matrix.det_kroneckerSum_eq_det_aeval_neg_charpoly`, `Matrix.det_kroneckerSum_comm`,
  `Matrix.det_kroneckerSum_eq_prod_det_add`,
  `Matrix.det_kroneckerSum_eq_prod_det_sub_of_comp_neg_X`,
  `Matrix.det_kroneckerSum_eq_prod_eval_of_comp_neg_X`, `Matrix.det_kroneckerSum_eq_prod_add`:
  polynomial, characteristic-polynomial, symmetric-spectrum, and Stephanos determinant formulas.
* `Matrix.exists_det_fromBlocks_of_commute_bottom_witness`,
  `Matrix.exists_det_fromBlocks_ne_det_mul_sub`, `Matrix.det_kroneckerSum_fin_two_int_witness`,
  `Matrix.exists_det_kroneckerSum_symmetric_fin_two_witness`,
  `Matrix.not_parity_kroneckerSum_fin_two_witness`: concrete `Fin 2` witnesses over `ℤ`.
-/

public section

namespace Matrix

open Polynomial
open scoped Kronecker

/-! ### 1. Single-Commutator `2 × 2` Block Determinant Theorems -/

section SingleCommutator

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

omit [DecidableEq n] in
private lemma commute_transpose {X Y : Matrix n n R} (h : Commute X Y) :
    Commute Xᵀ Yᵀ := by
  rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul, h.eq]

/-- **Single-commutator `2 × 2` block determinant (bottom row)**: over any commutative ring `R`,
if `Commute C D`, then `(fromBlocks A B C D).det = (A * D - B * C).det`. -/
theorem det_fromBlocks_of_commute_bottom {A B C D : Matrix n n R} (hCD : Commute C D) :
    (fromBlocks A B C D).det = (A * D - B * C).det := by
  let Ap : Matrix n n R[X] := A.map Polynomial.C
  let Bp : Matrix n n R[X] := B.map Polynomial.C
  let Cp : Matrix n n R[X] := C.map Polynomial.C
  let Dt : Matrix n n R[X] := D.map Polynomial.C + (Polynomial.X : R[X]) • 1
  have hCDt : Cp * Dt = Dt * Cp := by
    simp only [Cp, Dt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.map_mul, hCD.eq]
  have hmul :
      fromBlocks Ap Bp Cp Dt * fromBlocks Dt 0 (-Cp) 1 =
        fromBlocks (Ap * Dt - Bp * Cp) Bp 0 Dt := by
    rw [fromBlocks_multiply]
    simp [sub_eq_add_neg, hCDt]
  have hdet_mul := congrArg Matrix.det hmul
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one] at hdet_mul
  have hDt_eq : Dt = (-D).charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [Dt, charmatrix, hij, add_comm]
  have hmonic : Dt.det.Monic := by
    rw [hDt_eq]
    exact Matrix.charpoly_monic (-D)
  have hdet_poly : (fromBlocks Ap Bp Cp Dt).det = (Ap * Dt - Bp * Cp).det :=
    hmonic.isRegular.right hdet_mul
  have heval := congrArg (Polynomial.eval 0) hdet_poly
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.map_det] at heval
  have hD : (Polynomial.evalRingHom 0).mapMatrix Dt = D := by
    ext i j
    by_cases hij : i = j <;> simp [Dt, hij]
  have hLHS :
      (Polynomial.evalRingHom 0).mapMatrix (fromBlocks Ap Bp Cp Dt) = fromBlocks A B C D := by
    ext (i | i) (j | j)
    · simp [Ap]
    · simp [Bp]
    · simp [Cp]
    · simpa [RingHom.mapMatrix_apply] using congrFun (congrFun hD i) j
  have hRHS : (Polynomial.evalRingHom 0).mapMatrix (Ap * Dt - Bp * Cp) = A * D - B * C := by
    rw [map_sub, map_mul, map_mul, hD]
    have hA : (Polynomial.evalRingHom 0).mapMatrix Ap = A := by ext i j; simp [Ap]
    have hB : (Polynomial.evalRingHom 0).mapMatrix Bp = B := by ext i j; simp [Bp]
    have hC : (Polynomial.evalRingHom 0).mapMatrix Cp = C := by ext i j; simp [Cp]
    rw [hA, hB, hC]
  rwa [hLHS, hRHS] at heval

/-- **Single-commutator `2 × 2` block determinant (right column)**: over any commutative ring `R`,
if `Commute B D`, then `(fromBlocks A B C D).det = (D * A - B * C).det`. -/
theorem det_fromBlocks_of_commute_right {A B C D : Matrix n n R} (hBD : Commute B D) :
    (fromBlocks A B C D).det = (D * A - B * C).det := by
  calc
    (fromBlocks A B C D).det = (fromBlocks A B C D)ᵀ.det := (det_transpose _).symm
    _ = (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ).det := by rw [fromBlocks_transpose]
    _ = (Aᵀ * Dᵀ - Cᵀ * Bᵀ).det := det_fromBlocks_of_commute_bottom (commute_transpose hBD)
    _ = (D * A - B * C)ᵀ.det := by rw [transpose_sub, transpose_mul, transpose_mul]
    _ = (D * A - B * C).det := det_transpose _

/-- **Single-commutator `2 × 2` block determinant (top row)**: over any commutative ring `R`,
if `Commute A B`, then `(fromBlocks A B C D).det = (D * A - C * B).det`. -/
theorem det_fromBlocks_of_commute_top {A B C D : Matrix n n R} (hAB : Commute A B) :
    (fromBlocks A B C D).det = (D * A - C * B).det := by
  have hswap :
      (fromBlocks A B C D).submatrix (Equiv.sumComm n n) (Equiv.sumComm n n) =
        fromBlocks D C B A := by
    ext (i | i) (j | j) <;> rfl
  calc
    (fromBlocks A B C D).det
        = ((fromBlocks A B C D).submatrix (Equiv.sumComm n n) (Equiv.sumComm n n)).det :=
          (det_submatrix_equiv_self (Equiv.sumComm n n) _).symm
    _ = (fromBlocks D C B A).det := by rw [hswap]
    _ = (D * A - C * B).det := det_fromBlocks_of_commute_bottom hAB.symm

/-- **Single-commutator `2 × 2` block determinant (left column)**: over any commutative ring `R`,
if `Commute A C`, then `(fromBlocks A B C D).det = (A * D - C * B).det`. -/
theorem det_fromBlocks_of_commute_left {A B C D : Matrix n n R} (hAC : Commute A C) :
    (fromBlocks A B C D).det = (A * D - C * B).det := by
  calc
    (fromBlocks A B C D).det = (fromBlocks A B C D)ᵀ.det := (det_transpose _).symm
    _ = (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ).det := by rw [fromBlocks_transpose]
    _ = (Dᵀ * Aᵀ - Bᵀ * Cᵀ).det := det_fromBlocks_of_commute_top (commute_transpose hAC)
    _ = (A * D - C * B)ᵀ.det := by rw [transpose_sub, transpose_mul, transpose_mul]
    _ = (A * D - C * B).det := det_transpose _

end SingleCommutator

/-! ### 2. Silvester's Commutative Block Determinant Theorem -/

section Silvester

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **Silvester's commutative block determinant theorem**: for any ring homomorphism
`φ : S →+* Matrix n n R` from a commutative ring `S` and any `M : Matrix m m S`, the determinant
of the flattened block matrix `Matrix.comp m m n n R (M.map φ)` equals `(φ M.det).det`. Reorients
`Matrix.det_det` with the flattened block determinant on the left-hand side. -/
theorem det_comp_map_ringHom {S : Type*} [CommRing S] (φ : S →+* Matrix n n R)
    (M : Matrix m m S) :
    (Matrix.comp m m n n R (M.map φ)).det = (φ M.det).det :=
  (det_det M φ).symm

/-- **Silvester's block determinant theorem for polynomial matrices**: evaluating a matrix of
polynomials `P : Matrix m m R[X]` entrywise at `B : Matrix n n R` and flattening via `Matrix.comp`
has determinant `(Polynomial.aeval B P.det).det`. -/
theorem det_comp_map_aeval (B : Matrix n n R) (P : Matrix m m R[X]) :
    (Matrix.comp m m n n R (P.map (Polynomial.aeval B))).det =
      (Polynomial.aeval B P.det).det :=
  det_comp_map_ringHom (Polynomial.aeval B).toRingHom P

section CommutativeSubobjects

open scoped IsMulCommutative

/-- **Silvester's block determinant theorem for commutative subrings**: if
`S : Subring (Matrix n n R)` is commutative (`[IsMulCommutative S]`), then the determinant of
flattening any `M : Matrix m m S` equals the determinant of its inner `S`-determinant coerced to
`Matrix n n R`. -/
theorem det_comp_map_subring (S : Subring (Matrix n n R)) [IsMulCommutative S]
    (M : Matrix m m S) :
    (Matrix.comp m m n n R (M.map Subtype.val)).det = ((M.det : Matrix n n R)).det :=
  det_comp_map_ringHom S.subtype M

/-- **Silvester's block determinant theorem for commutative subalgebras**: if
`S : Subalgebra R (Matrix n n R)` is commutative (`[IsMulCommutative S]`), then the determinant of
flattening any `M : Matrix m m S` equals the determinant of its inner `S`-determinant coerced to
`Matrix n n R`. -/
theorem det_comp_map_subalgebra (S : Subalgebra R (Matrix n n R)) [IsMulCommutative S]
    (M : Matrix m m S) :
    (Matrix.comp m m n n R (M.map Subtype.val)).det = ((M.det : Matrix n n R)).det :=
  det_comp_map_ringHom S.val.toRingHom M

/-- **Silvester's block determinant theorem for single-generator subalgebras**: for any
`B : Matrix n n R` and any block matrix `M` with entries in `Algebra.adjoin R {B}`, the
determinant of flattening `M` equals the determinant of `M.det` coerced to `Matrix n n R`. -/
theorem det_comp_map_adjoin_singleton (B : Matrix n n R)
    (M : Matrix m m (Algebra.adjoin R ({B} : Set (Matrix n n R)))) :
    (Matrix.comp m m n n R (M.map Subtype.val)).det = ((M.det : Matrix n n R)).det :=
  det_comp_map_subalgebra (Algebra.adjoin R ({B} : Set (Matrix n n R))) M

end CommutativeSubobjects

end Silvester

/-! ### 3. Diagonal-Override and Kronecker-Sum Block Matrix Lifts -/

section DiagBlockOverride

variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]

/-- The block matrix in `Matrix m m (Matrix n n R)` placing `B` on the block diagonal and
`A i j • 1` off the diagonal. -/
def diagBlockOverride (A : Matrix m m R) (B : Matrix n n R) : Matrix m m (Matrix n n R) :=
  Matrix.of fun i j ↦ if i = j then B else A i j • (1 : Matrix n n R)

/-- Definitional expansion of `Matrix.diagBlockOverride`. -/
theorem diagBlockOverride_def (A : Matrix m m R) (B : Matrix n n R) :
    diagBlockOverride A B =
      Matrix.of fun i j ↦ if i = j then B else A i j • (1 : Matrix n n R) := by
  rfl

/-- Entrywise formula for `Matrix.diagBlockOverride`. -/
theorem diagBlockOverride_apply (A : Matrix m m R) (B : Matrix n n R) (i j : m) :
    diagBlockOverride A B i j = if i = j then B else A i j • (1 : Matrix n n R) := by
  rfl

/-- On the diagonal `(i, i)`, `Matrix.diagBlockOverride A B` equals `B`. -/
@[simp, grind =]
theorem diagBlockOverride_apply_self (A : Matrix m m R) (B : Matrix n n R) (i : m) :
    diagBlockOverride A B i i = B := by
  simp [diagBlockOverride_apply]

/-- Off the diagonal (`i ≠ j`), `Matrix.diagBlockOverride A B` equals `A i j • 1`. -/
@[simp, grind =]
theorem diagBlockOverride_apply_of_ne (A : Matrix m m R) (B : Matrix n n R)
    {i j : m} (hij : i ≠ j) :
    diagBlockOverride A B i j = A i j • (1 : Matrix n n R) := by
  simp [diagBlockOverride_apply, hij]

/-- When `A` has zero diagonal (`∀ i, A i i = 0`), flattening `diagBlockOverride A B` along
`Matrix.comp` recovers the Kronecker sum `kroneckerSum A B`. -/
theorem comp_diagBlockOverride_of_diag_eq_zero {A : Matrix m m R} (B : Matrix n n R)
    (hdiag : ∀ i, A i i = 0) :
    Matrix.comp m m n n R (diagBlockOverride A B) = kroneckerSum A B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    simp [Matrix.comp_apply, kroneckerSum_apply, hdiag]
  · simp [Matrix.comp_apply, kroneckerSum_apply, hi, Matrix.one_apply]

end DiagBlockOverride

section AdjoinBlockLifts

variable {m n R : Type*} [CommSemiring R] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Canonical lift of `Matrix.diagBlockOverride A B` to the commutative subalgebra
`Algebra.adjoin R {B}`, placing `B` on the diagonal and `algebraMap R _ (A i j)` off the
diagonal. -/
def diagBlockOverrideAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    Matrix m m (Algebra.adjoin R ({B} : Set (Matrix n n R))) :=
  Matrix.of fun i j ↦
    if i = j then ⟨B, Algebra.self_mem_adjoin_singleton R B⟩
    else algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j)

/-- Definitional expansion of `Matrix.diagBlockOverrideAdjoin`. -/
theorem diagBlockOverrideAdjoin_def (A : Matrix m m R) (B : Matrix n n R) :
    diagBlockOverrideAdjoin A B =
      Matrix.of fun i j ↦
        if i = j then ⟨B, Algebra.self_mem_adjoin_singleton R B⟩
        else algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) := by
  rfl

/-- Entrywise formula for `Matrix.diagBlockOverrideAdjoin`. -/
theorem diagBlockOverrideAdjoin_apply (A : Matrix m m R) (B : Matrix n n R) (i j : m) :
    diagBlockOverrideAdjoin A B i j =
      if i = j then ⟨B, Algebra.self_mem_adjoin_singleton R B⟩
      else algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) := by
  rfl

/-- On the diagonal `(i, i)`, `Matrix.diagBlockOverrideAdjoin A B` equals the adjoined `B`. -/
@[simp, grind =]
theorem diagBlockOverrideAdjoin_apply_self (A : Matrix m m R) (B : Matrix n n R) (i : m) :
    diagBlockOverrideAdjoin A B i i = ⟨B, Algebra.self_mem_adjoin_singleton R B⟩ := by
  simp [diagBlockOverrideAdjoin_apply]

/-- Off the diagonal (`i ≠ j`), `Matrix.diagBlockOverrideAdjoin A B` equals
`algebraMap R _ (A i j)`. -/
@[simp, grind =]
theorem diagBlockOverrideAdjoin_apply_of_ne (A : Matrix m m R) (B : Matrix n n R)
    {i j : m} (hij : i ≠ j) :
    diagBlockOverrideAdjoin A B i j =
      algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) := by
  simp [diagBlockOverrideAdjoin_apply, hij]

/-- Coercing `diagBlockOverrideAdjoin A B` entrywise into `Matrix n n R` recovers
`diagBlockOverride A B`. -/
@[simp, grind =]
theorem map_val_diagBlockOverrideAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    (diagBlockOverrideAdjoin A B).map Subtype.val = diagBlockOverride A B := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Algebra.algebraMap_eq_smul_one]

/-- Canonical lift of the Kronecker sum `A.kroneckerSum B` (with no zero-diagonal assumption on
`A`) into a block matrix over `Algebra.adjoin R ({B} : Set (Matrix n n R))`, with `(i, j)` entry
`algebraMap R _ (A i j) + if i = j then ⟨B, _⟩ else 0`. -/
def kroneckerSumBlockAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    Matrix m m (Algebra.adjoin R ({B} : Set (Matrix n n R))) :=
  Matrix.of fun i j ↦
    algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) +
      if i = j then ⟨B, Algebra.self_mem_adjoin_singleton R B⟩ else 0

/-- Definitional expansion of `Matrix.kroneckerSumBlockAdjoin`. -/
theorem kroneckerSumBlockAdjoin_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSumBlockAdjoin A B =
      Matrix.of fun i j ↦
        algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) +
          if i = j then ⟨B, Algebra.self_mem_adjoin_singleton R B⟩ else 0 := by
  rfl

/-- Entrywise formula for `Matrix.kroneckerSumBlockAdjoin`. -/
@[simp, grind =]
theorem kroneckerSumBlockAdjoin_apply (A : Matrix m m R) (B : Matrix n n R) (i j : m) :
    kroneckerSumBlockAdjoin A B i j =
      algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) +
        if i = j then ⟨B, Algebra.self_mem_adjoin_singleton R B⟩ else 0 := by
  rfl

/-- Diagonal entry of `Matrix.kroneckerSumBlockAdjoin A B`. -/
theorem kroneckerSumBlockAdjoin_apply_self (A : Matrix m m R) (B : Matrix n n R) (i : m) :
    kroneckerSumBlockAdjoin A B i i =
      algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i i) +
        ⟨B, Algebra.self_mem_adjoin_singleton R B⟩ := by
  simp

/-- Off-diagonal entry of `Matrix.kroneckerSumBlockAdjoin A B`. -/
theorem kroneckerSumBlockAdjoin_apply_ne (A : Matrix m m R) (B : Matrix n n R)
    {i j : m} (hij : i ≠ j) :
    kroneckerSumBlockAdjoin A B i j =
      algebraMap R (Algebra.adjoin R ({B} : Set (Matrix n n R))) (A i j) := by
  simp [hij]

/-- With `A = 0`, `kroneckerSumBlockAdjoin 0 B` is the constant diagonal block matrix with `B` on
the diagonal. -/
theorem kroneckerSumBlockAdjoin_zero_left (B : Matrix n n R) :
    kroneckerSumBlockAdjoin (0 : Matrix m m R) B =
      Matrix.diagonal fun _ : m ↦
        (⟨B, Algebra.self_mem_adjoin_singleton R B⟩ :
          Algebra.adjoin R ({B} : Set (Matrix n n R))) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- With `B = 0`, `kroneckerSumBlockAdjoin A 0` is the scalar-matrix image of `A`. -/
theorem kroneckerSumBlockAdjoin_zero_right (A : Matrix m m R) :
    kroneckerSumBlockAdjoin A (0 : Matrix n n R) =
      A.map (algebraMap R (Algebra.adjoin R ({(0 : Matrix n n R)} : Set (Matrix n n R)))) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Coercing `kroneckerSumBlockAdjoin A B` entrywise into `Matrix n n R` recovers
`A.map (algebraMap R (Matrix n n R)) + diagonal (fun _ ↦ B)`. -/
@[simp, grind =]
theorem map_val_kroneckerSumBlockAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSumBlockAdjoin A B).map Subtype.val =
      A.map (algebraMap R (Matrix n n R)) + Matrix.diagonal fun _ : m ↦ B := by
  ext i j k l
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Flattening `(kroneckerSumBlockAdjoin A B).map Subtype.val` via `Matrix.comp` recovers
`A.kroneckerSum B`. -/
theorem comp_map_val_kroneckerSumBlockAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    Matrix.comp m m n n R ((kroneckerSumBlockAdjoin A B).map Subtype.val) =
      A.kroneckerSum B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [map_val_kroneckerSumBlockAdjoin]
  simp only [comp_apply, Matrix.add_apply, map_apply, diagonal_apply, kroneckerSum_apply]
  by_cases hij : i₁ = i₂ <;> simp [hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- When `A` has zero diagonal (`∀ i, A i i = 0`), `diagBlockOverrideAdjoin A B` and
`kroneckerSumBlockAdjoin A B` coincide. -/
theorem diagBlockOverrideAdjoin_eq_kroneckerSumBlockAdjoin_of_diag_eq_zero
    {A : Matrix m m R} (B : Matrix n n R) (hdiag : ∀ i, A i i = 0) :
    diagBlockOverrideAdjoin A B = kroneckerSumBlockAdjoin A B := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp [hij]

end AdjoinBlockLifts

section BlockLiftDeterminant

open scoped IsMulCommutative

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- Determinant reduction for `diagBlockOverride A B` via Silvester's theorem on
`Algebra.adjoin R {B}`. -/
theorem det_comp_diagBlockOverride (A : Matrix m m R) (B : Matrix n n R) :
    (Matrix.comp m m n n R (diagBlockOverride A B)).det =
      ((diagBlockOverrideAdjoin A B).det : Matrix n n R).det := by
  rw [← map_val_diagBlockOverrideAdjoin A B, det_comp_map_adjoin_singleton]

/-- Determinant of the lifted block matrix `kroneckerSumBlockAdjoin A B` inside the commutative
subalgebra `Algebra.adjoin R ({B} : Set (Matrix n n R))`, expressed by evaluating
`(A.map C - X • 1).det` at `-⟨B, _⟩`. -/
theorem det_kroneckerSumBlockAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSumBlockAdjoin A B).det =
      Polynomial.aeval
        (-(⟨B, Algebra.self_mem_adjoin_singleton R B⟩ :
          Algebra.adjoin R ({B} : Set (Matrix n n R))))
        (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det := by
  let b : Algebra.adjoin R ({B} : Set (Matrix n n R)) :=
    ⟨B, Algebra.self_mem_adjoin_singleton R B⟩
  have hmap : kroneckerSumBlockAdjoin A B =
      (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).map (Polynomial.aeval (-b)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [b, sub_neg_eq_add]
    · simp [hij]
  rw [hmap, ← AlgHom.coe_toRingHom, RingHom.map_det]
  rfl

/-- Coercing `(kroneckerSumBlockAdjoin A B).det` into `Matrix n n R` equals evaluating
`(A.map C - X • 1).det` at `-B`. -/
theorem coe_det_kroneckerSumBlockAdjoin (A : Matrix m m R) (B : Matrix n n R) :
    ((kroneckerSumBlockAdjoin A B).det : Matrix n n R) =
      Polynomial.aeval (-B) (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det := by
  rw [det_kroneckerSumBlockAdjoin]
  let S := Algebra.adjoin R ({B} : Set (Matrix n n R))
  let b : S := ⟨B, Algebra.self_mem_adjoin_singleton R B⟩
  change S.val (Polynomial.aeval (-b) _) = _
  rw [← Polynomial.aeval_algHom_apply]
  rfl

/-- When `A` has zero diagonal (`∀ i, A i i = 0`), the inner `Algebra.adjoin R {B}`-determinant of
`diagBlockOverrideAdjoin A B` equals `Polynomial.aeval (-⟨B, _⟩) (A.map C - X • 1).det`. -/
theorem det_diagBlockOverrideAdjoin_of_diag_eq_zero {A : Matrix m m R} (B : Matrix n n R)
    (hdiag : ∀ i, A i i = 0) :
    (diagBlockOverrideAdjoin A B).det =
      Polynomial.aeval
        (-(⟨B, Algebra.self_mem_adjoin_singleton R B⟩ :
          Algebra.adjoin R ({B} : Set (Matrix n n R))))
        (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det := by
  rw [diagBlockOverrideAdjoin_eq_kroneckerSumBlockAdjoin_of_diag_eq_zero B hdiag,
    det_kroneckerSumBlockAdjoin]

/-- When `A` has zero diagonal (`∀ i, A i i = 0`), coercing `(diagBlockOverrideAdjoin A B).det` to
`Matrix n n R` equals `Polynomial.aeval (-B) (A.map C - X • 1).det`. -/
theorem coe_det_diagBlockOverrideAdjoin_of_diag_eq_zero {A : Matrix m m R} (B : Matrix n n R)
    (hdiag : ∀ i, A i i = 0) :
    ((diagBlockOverrideAdjoin A B).det : Matrix n n R) =
      Polynomial.aeval (-B) (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det := by
  rw [diagBlockOverrideAdjoin_eq_kroneckerSumBlockAdjoin_of_diag_eq_zero B hdiag,
    coe_det_kroneckerSumBlockAdjoin]

end BlockLiftDeterminant

/-! ### 4. Kronecker-Sum and Kronecker-Difference Polynomial Determinant Formulas -/

section KroneckerSumDet

/-- Evaluating `(B.map C - X • 1).det` at `r : R` yields `(B - r • 1).det`. -/
theorem eval_det_map_C_sub_X_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : Matrix n n R) (r : R) :
    (B.map Polynomial.C - (Polynomial.X : R[X]) • 1).det.eval r = (B - r • 1).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

section FlattenAeval

variable {m n R : Type*} [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- Flattening `((A.map C - X • 1).map (Polynomial.aeval B))` yields `A ⊗ₖ 1 - 1 ⊗ₖ B`. -/
theorem comp_map_aeval_map_C_sub_X_smul_one (A : Matrix m m R) (B : Matrix n n R) :
    Matrix.comp m m n n R
        ((A.map Polynomial.C - (Polynomial.X : R[X]) • 1).map (Polynomial.aeval B)) =
      A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    simp [Matrix.comp_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  · simp [Matrix.comp_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hi]

/-- Flattening `((A.map C - X • 1).map (Polynomial.aeval (-B)))` yields `kroneckerSum A B`. -/
theorem comp_map_aeval_neg_map_C_sub_X_smul_one (A : Matrix m m R) (B : Matrix n n R) :
    Matrix.comp m m n n R
        ((A.map Polynomial.C - (Polynomial.X : R[X]) • 1).map (Polynomial.aeval (-B))) =
      kroneckerSum A B := by
  rw [comp_map_aeval_map_C_sub_X_smul_one, kroneckerSum_def]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp

end FlattenAeval

section DetKroneckerSum

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **Kronecker-difference determinant formula**: over any commutative ring `R`,
`(A ⊗ₖ 1 - 1 ⊗ₖ B).det = (Polynomial.aeval B (A.map C - X • 1).det).det`. -/
theorem det_kronecker_one_sub_one_kronecker_eq_det_aeval (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ (1 : Matrix n n R) - (1 : Matrix m m R) ⊗ₖ B).det =
      (Polynomial.aeval B (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det).det := by
  rw [← comp_map_aeval_map_C_sub_X_smul_one A B]
  exact det_comp_map_aeval B (A.map Polynomial.C - (Polynomial.X : R[X]) • 1)

/-- **Unconditional Kronecker-sum determinant formula**: over any commutative ring `R` and
arbitrary square matrices `A : Matrix m m R`, `B : Matrix n n R` (with no zero-diagonal
assumption), `(kroneckerSum A B).det = (Polynomial.aeval (-B) (A.map C - X • 1).det).det`. -/
theorem det_kroneckerSum_eq_det_aeval_neg (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B).det =
      (Polynomial.aeval (-B) (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det).det := by
  rw [← comp_map_aeval_neg_map_C_sub_X_smul_one A B]
  exact det_comp_map_aeval (-B) (A.map Polynomial.C - (Polynomial.X : R[X]) • 1)

private lemma det_map_C_sub_X_smul_one (A : Matrix m m R) :
    (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det =
      (-1 : R[X]) ^ Fintype.card m * A.charpoly := by
  have hmat : A.map Polynomial.C - (Polynomial.X : R[X]) • 1 = -A.charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmat, Matrix.det_neg, Matrix.charpoly]

/-- **Characteristic-polynomial determinant formula for Kronecker sums** over any commutative ring
`R`: `(kroneckerSum A B).det = (-1) ^ (|m| * |n|) * (Polynomial.aeval (-B) A.charpoly).det`. -/
theorem det_kroneckerSum_eq_det_aeval_neg_charpoly (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B).det =
      (-1 : R) ^ (Fintype.card m * Fintype.card n) * (Polynomial.aeval (-B) A.charpoly).det := by
  rw [det_kroneckerSum_eq_det_aeval_neg, det_map_C_sub_X_smul_one, map_mul, map_pow, map_neg,
    map_one]
  have hsmul : (-1 : Matrix n n R) ^ Fintype.card m * Polynomial.aeval (-B) A.charpoly =
      ((-1 : R) ^ Fintype.card m) • Polynomial.aeval (-B) A.charpoly := by
    rw [← neg_one_smul R (1 : Matrix n n R), smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
  rw [hsmul, Matrix.det_smul, pow_mul]

/-- **Commutativity of the Kronecker-sum determinant**: `(kroneckerSum A B).det =
(kroneckerSum B A).det` over any commutative ring `R`. -/
theorem det_kroneckerSum_comm (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B).det = (kroneckerSum B A).det := by
  have hsub :
      (kroneckerSum A B).submatrix (Equiv.prodComm n m) (Equiv.prodComm n m) =
        kroneckerSum B A := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp [kroneckerSum_apply, add_comm]
  rw [← hsub, det_submatrix_equiv_self]

private lemma det_aeval_prod {ι : Type*} (M : Matrix n n R) (s : Finset ι) (f : ι → R[X]) :
    (Polynomial.aeval M (∏ i ∈ s, f i)).det = ∏ i ∈ s, (Polynomial.aeval M (f i)).det :=
  map_prod (Matrix.detMonoidHom.comp (Polynomial.aeval M).toRingHom.toMonoidHom) f s

/-- **Split-spectrum Kronecker-sum determinant product**: if
`(A.map C - X • 1).det = ∏ i, (C (μ i) - X)`, then
`(kroneckerSum A B).det = ∏ i, (B + μ i • 1).det`. -/
theorem det_kroneckerSum_eq_prod_det_add {ι : Type*} [Fintype ι] {A : Matrix m m R}
    (B : Matrix n n R) {μ : ι → R}
    (hA : (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det =
      ∏ i, (Polynomial.C (μ i) - Polynomial.X)) :
    (kroneckerSum A B).det = ∏ i, (B + μ i • (1 : Matrix n n R)).det := by
  rw [det_kroneckerSum_eq_det_aeval_neg, hA, det_aeval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one, add_comm]

/-- **Symmetric-spectrum Kronecker-sum determinant product (matrix form)**: if
`(A.map C - X • 1).det = ∏ i : m, (C (μ i) - X)` and its negation symmetry
`p(-X) = (-1) ^ Fintype.card m * p(X)` holds in `R[X]`, then
`(kroneckerSum A B).det = ∏ i, (B - μ i • 1).det`. -/
theorem det_kroneckerSum_eq_prod_det_sub_of_comp_neg_X {A : Matrix m m R} (B : Matrix n n R)
    {μ : m → R}
    (hA : (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det =
      ∏ i, (Polynomial.C (μ i) - Polynomial.X))
    (hneg : (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det.comp (-Polynomial.X) =
      (-1 : R[X]) ^ Fintype.card m * (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det) :
    (kroneckerSum A B).det = ∏ i, (B - μ i • (1 : Matrix n n R)).det := by
  have hneg_factor :
      (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det =
        ∏ i : m, (Polynomial.C (-μ i) - Polynomial.X) := by
    have hmul :
        (-1 : R[X]) ^ Fintype.card m *
            ((A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det).comp (-Polynomial.X) =
          (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det := by
      rw [hneg, ← mul_assoc, ← mul_pow]
      simp
    rw [← hmul, hA, ← Polynomial.coe_compRingHom_apply, map_prod]
    have hone : (-1 : R[X]) ^ Fintype.card m = ∏ _ : m, (-1 : R[X]) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hone, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_compRingHom_apply, Polynomial.sub_comp, Polynomial.C_comp,
      Polynomial.X_comp, sub_neg_eq_add, map_neg]
    ring
  rw [det_kroneckerSum_eq_prod_det_add B hneg_factor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [neg_smul, ← sub_eq_add_neg]

/-- **Symmetric-spectrum Kronecker-sum determinant product (evaluation form)**: if
`(A.map C - X • 1).det = ∏ i : m, (C (μ i) - X)` and its negation symmetry
`p(-X) = (-1) ^ Fintype.card m * p(X)` holds in `R[X]`, then
`(kroneckerSum A B).det = ∏ i, (B.map C - X • 1).det.eval (μ i)`. -/
theorem det_kroneckerSum_eq_prod_eval_of_comp_neg_X {A : Matrix m m R} (B : Matrix n n R)
    {μ : m → R}
    (hA : (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det =
      ∏ i, (Polynomial.C (μ i) - Polynomial.X))
    (hneg : (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det.comp (-Polynomial.X) =
      (-1 : R[X]) ^ Fintype.card m * (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det) :
    (kroneckerSum A B).det =
      ∏ i, (B.map Polynomial.C - (Polynomial.X : R[X]) • 1).det.eval (μ i) := by
  rw [det_kroneckerSum_eq_prod_det_sub_of_comp_neg_X B hA hneg]
  exact Finset.prod_congr rfl fun i _ ↦ (eval_det_map_C_sub_X_smul_one B (μ i)).symm

/-- **Stephanos's eigenvalue-sum determinant formula for Kronecker sums** over any commutative ring
`R`: if `A.charpoly = ∏ i, (X - C (lam i))` and `B.charpoly = ∏ j, (X - C (mu j))`, then
`(kroneckerSum A B).det = ∏ i, ∏ j, (lam i + mu j)`. -/
theorem det_kroneckerSum_eq_prod_add (A : Matrix m m R) (B : Matrix n n R)
    (lam : m → R) (mu : n → R)
    (hA : A.charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (lam i)))
    (hB : B.charpoly = ∏ j : n, (Polynomial.X - Polynomial.C (mu j))) :
    (kroneckerSum A B).det = ∏ i : m, ∏ j : n, (lam i + mu j) := by
  have hA' : (A.map Polynomial.C - (Polynomial.X : R[X]) • 1).det =
      ∏ i : m, (Polynomial.C (lam i) - Polynomial.X) := by
    rw [det_map_C_sub_X_smul_one, hA]
    have hone : (-1 : R[X]) ^ Fintype.card m = ∏ _ : m, (-1 : R[X]) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hone, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [det_kroneckerSum_eq_prod_det_add B hA']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hev : B.charpoly.eval (-lam i) = (-1 : R) ^ Fintype.card n * (B + lam i • 1).det := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar n (-lam i) - B = -(B + lam i • (1 : Matrix n n R)) := by
      ext j₁ j₂
      by_cases hj : j₁ = j₂
      · subst hj; simp [add_comm, sub_eq_add_neg]
      · simp [hj]
    rw [hmat, Matrix.det_neg]
  have hprod : B.charpoly.eval (-lam i) =
      (-1 : R) ^ Fintype.card n * ∏ j : n, (lam i + mu j) := by
    rw [hB, Polynomial.eval_prod]
    have hone : (-1 : R) ^ Fintype.card n = ∏ _ : n, (-1 : R) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hone, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hcancel := congr_arg ((-1 : R) ^ Fintype.card n * ·) (hev.symm.trans hprod)
  simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using hcancel

end DetKroneckerSum

end KroneckerSumDet

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- Positive `2 × 2` single-commutator block determinant witness over `ℤ`: there exist integer
`2 × 2` matrices `A, B, C, D` with `Commute C D`, `¬ Commute A D`, and
`(fromBlocks A B C D).det = (A * D - B * C).det = 4` (while `(D * A - B * C).det = 0 ≠ 4`). -/
theorem exists_det_fromBlocks_of_commute_bottom_witness :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      Commute C D ∧ ¬ Commute A D ∧
        (fromBlocks A B C D).det = (A * D - B * C).det ∧
        (fromBlocks A B C D).det = 4 ∧
        (fromBlocks A B C D).det ≠ (D * A - B * C).det := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 1)
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 2 else 3) else 0
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 else 2) else 0
  have hCD : Commute C D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D, Matrix.mul_apply]
  have hAD : ¬ Commute A D := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [A, D, Matrix.mul_apply] at h01
  have hdet := det_fromBlocks_of_commute_bottom (A := A) (B := B) hCD
  have hADBC : (A * D - B * C).det = 4 := by
    rw [det_fin_two]
    simp [A, B, C, D, Matrix.mul_apply]
  have hDABC : (D * A - B * C).det = 0 := by
    rw [det_fin_two]
    simp [A, B, C, D, Matrix.mul_apply]
  refine ⟨A, B, C, D, hCD, hAD, hdet, hdet.trans hADBC, ?_⟩
  rw [hdet, hADBC, hDABC]
  norm_num

/-- Sharpness counterexample over `ℤ` showing that `Commute C D` cannot be omitted from
`Matrix.det_fromBlocks_of_commute_bottom`: there exist `A, B, C, D : Matrix (Fin 2) (Fin 2) ℤ` with
`(fromBlocks A B C D).det ≠ (A * D - B * C).det`. -/
theorem exists_det_fromBlocks_ne_det_mul_sub :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℤ,
      (fromBlocks A B C D).det ≠ (A * D - B * C).det := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := 1
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hdet : (fromBlocks A B C D).det = (D * A - C * B).det :=
    det_fromBlocks_of_commute_top (Commute.one_left B)
  have hLHS : (D * A - C * B).det = 0 := by
    rw [det_fin_two]
    simp [A, B, C, D, Matrix.mul_apply]
  have hRHS : (A * D - B * C).det = 1 := by
    rw [det_fin_two]
    simp [A, B, C, D, Matrix.mul_apply]
  refine ⟨A, B, C, D, ?_⟩
  rw [hdet, hLHS, hRHS]
  norm_num

/-- Concrete Stephanos Kronecker-sum determinant witness on `Fin 2` over `ℤ`: for the
upper-triangular matrix `A = [[1, 2], [0, 3]]` and lower-triangular matrix `B = [[2, 0], [4, 5]]`,
`(kroneckerSum A B).det = (1 + 2)(1 + 5)(3 + 2)(3 + 5) = 720`. -/
theorem det_kroneckerSum_fin_two_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then 3 else 0
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 5 else 0
    (kroneckerSum A B).det = 720 := by
  intro A B
  let lam : Fin 2 → ℤ := ![1, 3]
  let mu : Fin 2 → ℤ := ![2, 5]
  have hA : A.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [Matrix.charmatrix_apply, A, lam, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hB : B.charpoly = ∏ j : Fin 2, (Polynomial.X - Polynomial.C (mu j)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Fin.prod_univ_two]
    simp only [Matrix.charmatrix_apply, B, mu, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [det_kroneckerSum_eq_prod_add A B lam mu hA hB]
  simp [lam, mu, Fin.prod_univ_two]

/-- Concrete symmetric-spectrum Kronecker-sum determinant witness on `Fin 2 × Fin 2` over `ℤ`: for
the zero-diagonal swap matrix `A = [[0, 1], [1, 0]]` and symmetric `B = [[2, 1], [1, 3]]`,
`(kroneckerSum A B).det`, the flattened `diagBlockOverride A B` determinant, and the
symmetric-spectrum evaluation product all equal `11`. -/
theorem exists_det_kroneckerSum_symmetric_fin_two_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ) (μ : Fin 2 → ℤ),
      (∀ i, A i i = 0) ∧
        (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det =
          ∏ i : Fin 2, (Polynomial.C (μ i) - Polynomial.X) ∧
        (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det.comp (-Polynomial.X) =
          (-1) ^ Fintype.card (Fin 2) *
            (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det ∧
        (kroneckerSum A B).det = 11 ∧
        (Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) ℤ (diagBlockOverride A B)).det = 11 ∧
        ∏ i : Fin 2, (B.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det.eval (μ i) = 11 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 3)
  let μ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else -1
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by simp [A]
  have hA :
      (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det =
        ∏ i : Fin 2, (Polynomial.C (μ i) - Polynomial.X) := by
    rw [det_fin_two, Fin.prod_univ_two]
    simp [A, μ]
    ring
  have hneg :
      (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det.comp (-Polynomial.X) =
        (-1) ^ Fintype.card (Fin 2) *
          (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det := by
    rw [hA, Fin.prod_univ_two, Polynomial.mul_comp]
    simp [μ]
    ring
  have hdet : (kroneckerSum A B).det = 11 := by
    rw [det_kroneckerSum_eq_prod_det_add B hA, Fin.prod_univ_two]
    simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      B, μ]
    norm_num
  refine ⟨A, B, μ, hdiag, hA, hneg, hdet, ?_, ?_⟩
  · rw [comp_diagBlockOverride_of_diag_eq_zero B hdiag, hdet]
  · rw [← det_kroneckerSum_eq_prod_eval_of_comp_neg_X B hA hneg, hdet]

/-- Sharpness witness on `Fin 2` over `ℤ` showing that the `-X` parity hypothesis in
`Matrix.det_kroneckerSum_eq_prod_eval_of_comp_neg_X` cannot be dropped: for `A = B = 1`,
`(A.map C - X • 1).det = (1 - X)^2` fails `p(-X) = (-1)^2 * p(X)`, and
`(kroneckerSum 1 1).det = 16 ≠ 0 = ∏ i, ((B.map C - X • 1).det).eval 1`. -/
theorem not_parity_kroneckerSum_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := 1
    let B : Matrix (Fin 2) (Fin 2) ℤ := 1
    let μ : Fin 2 → ℤ := fun _ ↦ 1
    (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det =
        ∏ i : Fin 2, (Polynomial.C (μ i) - Polynomial.X) ∧
      ((A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det).comp (-Polynomial.X) ≠
        (-1) ^ Fintype.card (Fin 2) * (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det ∧
      (kroneckerSum A B).det ≠
        ∏ i : Fin 2, ((B.map Polynomial.C - (Polynomial.X : ℤ[X]) • 1).det).eval (μ i) := by
  intro A B μ
  have hmat : A.map Polynomial.C - (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) =
      diagonal fun _ ↦ (1 - Polynomial.X : ℤ[X]) := by
    ext i j
    by_cases hij : i = j <;> simp [A, hij]
  have hdetA :
      (A.map Polynomial.C - (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).det =
        ∏ i : Fin 2, (Polynomial.C (μ i) - Polynomial.X) := by
    rw [hmat, det_diagonal]
    simp [μ]
  refine ⟨hdetA, ?_, ?_⟩
  · intro hpar
    rw [hdetA, Fin.prod_univ_two] at hpar
    have hev := congr_arg (Polynomial.eval (1 : ℤ)) hpar
    simp [μ] at hev
  · have hkr : kroneckerSum A B =
        (2 : ℤ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [kroneckerSum_apply, A, B, hi, hj]
    rw [hkr, det_smul, det_one, Fintype.card_prod, Fintype.card_fin]
    rw [Fin.prod_univ_two, hdetA]
    simp [μ]

end Witnesses

end Matrix
