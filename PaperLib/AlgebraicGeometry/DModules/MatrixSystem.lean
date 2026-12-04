/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DModules.PCurvature

import TauCeti.RingTheory.Derivation.Matrix

/-!
# Solution Iteration Matrices and Denominator-Cleared Fuchsian Systems

Given a commutative algebra derivation `D : Derivation R₀ R R` and a system matrix
`A : Matrix ι ι R`, differentiating the matrix differential equation `Y' = A * Y` repeatedly yields
`(Y)^((n)) = Mₙ * Y`, where `Mₙ = MatrixConnection.solIterMatrix D A n` satisfies `M₀ = 1` and
`Mₙ₊₁ = D(Mₙ) + Mₙ * A`. This module develops the algebraic, duality, denominator-clearing, and
rational-function specialization theory of `solIterMatrix`:

1. **Solution iteration matrices and fundamental-matrix differentiation**:
   - `MatrixConnection.solIterMatrix`: recursive matrix sequence `M₀ = 1`,
     `Mₙ₊₁ = Mₙ.map D + Mₙ * A`, with explicit low-order formulas at `n = 0, 1, 2, 3` and ring-hom
     compatibility `MatrixConnection.solIterMatrix_map`.
   - `MatrixConnection.iterate_map_mul_of_map_eq`: for any `Y : Matrix ι κ R` satisfying
     `Y.map D = A * Y`, `(fun M ↦ M.map D)^[n] Y = solIterMatrix D A n * Y` for all `n : ℕ`.
2. **Transpose duality with covariant-derivative iteration**:
   - `MatrixConnection.solIterMatrix_eq_transpose_iterMatrix`,
     `MatrixConnection.iterMatrix_eq_transpose_solIterMatrix`, and
     `MatrixConnection.solIterMatrix_transpose`: `solIterMatrix D A n = (iterMatrix D Aᵀ n)ᵀ` and
     its dual forms.
3. **Denominator-cleared solution iteration matrices**:
   - `MatrixConnection.clearedSolIterMatrix`: recursive sequence `C₀ = 1`,
     `Cₙ₊₁ = q • Cₙ.map D - (n : R) • D q • Cₙ + Cₙ * B`.
   - `MatrixConnection.pow_smul_solIterMatrix_eq_map`: whenever `φ : R →+* K` intertwines `D_R`
     and `D_K`, and `φ q • A = B.map φ`, `(φ q ^ n) • solIterMatrix D_K A n = (Cₙ).map φ`.
4. **Rational-function and three-pole Fuchsian specializations**:
   - `MatrixConnection.pow_smul_solIterMatrix_ratFunc`,
     `MatrixConnection.pow_smul_solIterMatrix_ratFunc_self`,
     `MatrixConnection.threePoleDenom`, `MatrixConnection.threePoleClearedMatrix`,
     `MatrixConnection.threePoleFuchsianMatrix`,
     `MatrixConnection.threePoleFuchsian_pow_smul_solIterMatrix`, and
     `MatrixConnection.threePoleFuchsian_int_ratFunc`: denominator clearing for `Polynomial R`
     embedding into `RatFunc F`, showing that `(z * (z - 1) * (z - t))^n • Mₙ` of a three-pole
     Fuchsian system over `ℤ →+* ℚ` lands in polynomial matrices over `ℤ[X]`.
5. **Non-degenerate `2 × 2` witnesses**:
   - `MatrixConnection.noncommPolyMatrixA`: non-commuting `2 × 2` matrix over `ℚ[X]` witnessing
     `solIterMatrix D A 3 ≠ iterMatrix D A 3`.
   - `MatrixConnection.upperPolyA` / `MatrixConnection.upperPolyY`: explicit nontrivial matrix ODE
     `Y' = A * Y` over `ℤ[X]` verifying second-order iteration `Y'' = M₂ * Y ≠ 0`.
   - `MatrixConnection.fuchsianExampleB₀`, `fuchsianExampleB₁`, `fuchsianExampleB₂`: explicit
     denominator-cleared three-pole Fuchsian computation over `ℤ[X] →+* RatFunc ℚ`.

## Main declarations

* `MatrixConnection.solIterMatrix`, `MatrixConnection.solIterMatrix_def`,
  `MatrixConnection.solIterMatrix_zero`, `MatrixConnection.solIterMatrix_succ`,
  `MatrixConnection.solIterMatrix_one`, `MatrixConnection.solIterMatrix_two`,
  `MatrixConnection.solIterMatrix_three`, `MatrixConnection.iterate_map_mul_of_map_eq`,
  `MatrixConnection.solIterMatrix_map`.
* `MatrixConnection.solIterMatrix_eq_transpose_iterMatrix`,
  `MatrixConnection.iterMatrix_eq_transpose_solIterMatrix`,
  `MatrixConnection.solIterMatrix_transpose`.
* `MatrixConnection.clearedSolIterMatrix`, `MatrixConnection.clearedSolIterMatrix_def`,
  `MatrixConnection.clearedSolIterMatrix_zero`, `MatrixConnection.clearedSolIterMatrix_succ`,
  `MatrixConnection.clearedSolIterMatrix_one`, `MatrixConnection.clearedSolIterMatrix_two`,
  `MatrixConnection.pow_smul_solIterMatrix_eq_map`.
* `MatrixConnection.pow_smul_solIterMatrix_ratFunc`,
  `MatrixConnection.pow_smul_solIterMatrix_ratFunc_self`,
  `MatrixConnection.threePoleDenom`, `MatrixConnection.threePoleDenom_def`,
  `MatrixConnection.threePoleDenom_eval`,
  `MatrixConnection.threePoleClearedMatrix`, `MatrixConnection.threePoleClearedMatrix_def`,
  `MatrixConnection.threePoleClearedMatrix_apply`,
  `MatrixConnection.threePoleFuchsianMatrix`, `MatrixConnection.threePoleFuchsianMatrix_def`,
  `MatrixConnection.threePoleFuchsianMatrix_apply`,
  `MatrixConnection.threePoleFuchsian_pow_smul_solIterMatrix`,
  `MatrixConnection.threePoleFuchsian_int_ratFunc`.
* `MatrixConnection.noncommPolyMatrixA`, `MatrixConnection.noncommPolyMatrixA_def`,
  `MatrixConnection.noncommPolyMatrixA_apply`,
  `MatrixConnection.noncommPolyMatrixA_noncommute`,
  `MatrixConnection.solIterMatrix_noncommPolyMatrixA_three`,
  `MatrixConnection.solIterMatrix_noncommPolyMatrixA_three_ne_iterMatrix`,
  `MatrixConnection.upperPolyA`, `MatrixConnection.upperPolyA_def`,
  `MatrixConnection.upperPolyA_apply`,
  `MatrixConnection.upperPolyY`, `MatrixConnection.upperPolyY_def`,
  `MatrixConnection.upperPolyY_apply`,
  `MatrixConnection.upperPolyY_map_eq`, `MatrixConnection.upperPolyY_iterate_two_ne_zero`,
  `MatrixConnection.fuchsianExampleB₀`, `MatrixConnection.fuchsianExampleB₀_def`,
  `MatrixConnection.fuchsianExampleB₀_apply`,
  `MatrixConnection.fuchsianExampleB₁`, `MatrixConnection.fuchsianExampleB₁_def`,
  `MatrixConnection.fuchsianExampleB₁_apply`,
  `MatrixConnection.fuchsianExampleB₂`, `MatrixConnection.fuchsianExampleB₂_def`,
  `MatrixConnection.fuchsianExampleB₂_apply`,
  `MatrixConnection.fuchsianExample_cleared_two`.
-/

public section

open scoped Polynomial Matrix

namespace MatrixConnection

/-! ### 1. Solution Iteration Matrix and Fundamental Matrix Solutions -/

section SolIterMatrix

variable {R₀ R : Type*} {instR₀ : CommSemiring R₀} [CommSemiring R] {instAlg : Algebra R₀ R}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Solution iteration matrix sequence `solIterMatrix D A n` associated to a matrix differential
equation `Y' = A * Y`, defined recursively by `M₀ = 1` and `Mₙ₊₁ = D(Mₙ) + Mₙ * A`. -/
def solIterMatrix (D : Derivation R₀ R R) (A : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => (solIterMatrix D A n).map D + solIterMatrix D A n * A

/-- Definitional unfolding of `MatrixConnection.solIterMatrix`. -/
theorem solIterMatrix_def (D : Derivation R₀ R R) (A : Matrix ι ι R) (n : ℕ) :
    solIterMatrix D A n =
      match n with
      | 0 => 1
      | k + 1 => (solIterMatrix D A k).map D + solIterMatrix D A k * A := by
  cases n <;> rfl

/-- Base case `solIterMatrix D A 0 = 1`. -/
@[simp, grind =]
theorem solIterMatrix_zero (D : Derivation R₀ R R) (A : Matrix ι ι R) :
    solIterMatrix D A 0 = 1 := by
  rfl

/-- Recursive step
`solIterMatrix D A (n + 1) = (solIterMatrix D A n).map D + solIterMatrix D A n * A`. -/
@[grind =]
theorem solIterMatrix_succ (D : Derivation R₀ R R) (A : Matrix ι ι R) (n : ℕ) :
    solIterMatrix D A (n + 1) = (solIterMatrix D A n).map D + solIterMatrix D A n * A := by
  rfl

/-- Explicit first-order formula `solIterMatrix D A 1 = A`. -/
@[simp, grind =]
theorem solIterMatrix_one (D : Derivation R₀ R R) (A : Matrix ι ι R) :
    solIterMatrix D A 1 = A := by
  let _ : CommSemiring R₀ := instR₀
  let _ : Algebra R₀ R := instAlg
  rw [solIterMatrix_succ, solIterMatrix_zero, Matrix.one_mul]
  have h1 : (1 : Matrix ι ι R).map D = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Derivation.map_one_eq_zero D]
  rw [h1, zero_add]

/-- Explicit second-order formula `solIterMatrix D A 2 = A.map D + A ^ 2`. -/
theorem solIterMatrix_two (D : Derivation R₀ R R) (A : Matrix ι ι R) :
    solIterMatrix D A 2 = A.map D + A ^ 2 := by
  rw [solIterMatrix_succ, solIterMatrix_one, sq]

/-- Explicit third-order formula
`solIterMatrix D A 3 = (A.map D).map D + 2 * (A.map D * A) + A * A.map D + A ^ 3`. -/
theorem solIterMatrix_three (D : Derivation R₀ R R) (A : Matrix ι ι R) :
    solIterMatrix D A 3 = (A.map D).map D + 2 * (A.map D * A) + A * A.map D + A ^ 3 := by
  let _ : CommSemiring R₀ := instR₀
  let _ : Algebra R₀ R := instAlg
  rw [solIterMatrix_succ, solIterMatrix_two]
  have hadd : (A.map D + A ^ 2).map D = (A.map D).map D + (A ^ 2).map D := by
    ext i j
    simp [map_add]
  have hsq : (A ^ 2).map D = A.map D * A + A * A.map D := by
    rw [sq, Derivation.map_matrix_mul]
  have hmul : (A.map D + A ^ 2) * A = A.map D * A + A ^ 3 := by
    rw [add_mul, ← pow_succ]
  rw [hadd, hsq, hmul, two_mul]
  ac_rfl

/-- **Fundamental-matrix iteration**: if `Y : Matrix ι κ R` satisfies the first-order matrix ODE
`Y.map D = A * Y`, then the `n`-th entrywise derivative of `Y` equals `solIterMatrix D A n * Y`. -/
theorem iterate_map_mul_of_map_eq {κ : Type*} (D : Derivation R₀ R R) {A : Matrix ι ι R}
    {Y : Matrix ι κ R} (hY : Y.map D = A * Y) (n : ℕ) :
    (fun M : Matrix ι κ R ↦ M.map D)^[n] Y = solIterMatrix D A n * Y := by
  let _ : CommSemiring R₀ := instR₀
  let _ : Algebra R₀ R := instAlg
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_matrix_mul, hY, solIterMatrix_succ,
      Matrix.add_mul, Matrix.mul_assoc]

end SolIterMatrix

section RingHomCompat

variable {R₀ R S₀ S : Type*} {instR₀ : CommSemiring R₀} [CommSemiring R] {instAlgR : Algebra R₀ R}
  {instS₀ : CommSemiring S₀} [CommSemiring S] {instAlgS : Algebra S₀ S}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ring-homomorphism compatibility of `solIterMatrix`: if `φ : R →+* S` intertwines `D_R` and
`D_S`, then `(solIterMatrix D_R A n).map φ = solIterMatrix D_S (A.map φ) n`. -/
theorem solIterMatrix_map (φ : R →+* S) (D_R : Derivation R₀ R R) (D_S : Derivation S₀ S S)
    (hφ : ∀ r : R, D_S (φ r) = φ (D_R r)) (A : Matrix ι ι R) (n : ℕ) :
    (solIterMatrix D_R A n).map φ = solIterMatrix D_S (A.map φ) n := by
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [solIterMatrix_succ, solIterMatrix_succ, ← ih]
    have hadd : ((solIterMatrix D_R A n).map D_R + solIterMatrix D_R A n * A).map φ =
        ((solIterMatrix D_R A n).map D_R).map φ + (solIterMatrix D_R A n * A).map φ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    have hderiv : ((solIterMatrix D_R A n).map D_R).map φ =
        ((solIterMatrix D_R A n).map φ).map D_S := by
      ext i j
      simp [hφ]
    have hmul : (solIterMatrix D_R A n * A).map φ = (solIterMatrix D_R A n).map φ * A.map φ := by
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hadd, hderiv, hmul]

end RingHomCompat

/-! ### 2. Transpose Duality with `MatrixConnection.iterMatrix` -/

section TransposeDuality

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma transpose_solIterMatrix (D : Derivation R₀ R R) (A : Matrix ι ι R) (n : ℕ) :
    (solIterMatrix D A n)ᵀ = iterMatrix D Aᵀ n := by
  induction n with
  | zero => simp [Matrix.transpose_one]
  | succ n ih =>
    rw [solIterMatrix_succ, Matrix.transpose_add, Matrix.transpose_mul, iterMatrix_succ, ← ih]
    congr 1

/-- **Transpose duality**: `solIterMatrix D A n` is the transpose of `iterMatrix D Aᵀ n`. -/
theorem solIterMatrix_eq_transpose_iterMatrix (D : Derivation R₀ R R) (A : Matrix ι ι R) (n : ℕ) :
    solIterMatrix D A n = (iterMatrix D Aᵀ n)ᵀ := by
  rw [← transpose_solIterMatrix, Matrix.transpose_transpose]

/-- **Dual transpose relation**: `iterMatrix D B n` is the transpose of `solIterMatrix D Bᵀ n`. -/
theorem iterMatrix_eq_transpose_solIterMatrix (D : Derivation R₀ R R) (B : Matrix ι ι R) (n : ℕ) :
    iterMatrix D B n = (solIterMatrix D Bᵀ n)ᵀ := by
  rw [transpose_solIterMatrix, Matrix.transpose_transpose]

/-- **Transpose evaluation**: `solIterMatrix D Aᵀ n` equals `(iterMatrix D A n)ᵀ`. -/
theorem solIterMatrix_transpose (D : Derivation R₀ R R) (A : Matrix ι ι R) (n : ℕ) :
    solIterMatrix D Aᵀ n = (iterMatrix D A n)ᵀ := by
  rw [iterMatrix_eq_transpose_solIterMatrix, Matrix.transpose_transpose]

end TransposeDuality

/-! ### 3. Denominator-Cleared Solution Iteration Matrix -/

section ClearedSolIterMatrix

variable {R₀ R : Type*} {instR₀ : CommRing R₀} [CommRing R] {instAlg : Algebra R₀ R}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Denominator-cleared solution iteration matrix `clearedSolIterMatrix D q B n`, defined
recursively by `C₀ = 1` and `Cₙ₊₁ = q • D(Cₙ) - (n : R) • D q • Cₙ + Cₙ * B`. When
`φ q • A = B.map φ`, `Cₙ` satisfies `(φ q ^ n) • solIterMatrix D_K A n = Cₙ.map φ`. -/
def clearedSolIterMatrix (D : Derivation R₀ R R) (q : R) (B : Matrix ι ι R) :
    ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 =>
    q • (clearedSolIterMatrix D q B n).map D - (n : R) • (D q) • clearedSolIterMatrix D q B n +
      clearedSolIterMatrix D q B n * B

/-- Definitional unfolding of `MatrixConnection.clearedSolIterMatrix`. -/
theorem clearedSolIterMatrix_def (D : Derivation R₀ R R) (q : R) (B : Matrix ι ι R) (n : ℕ) :
    clearedSolIterMatrix D q B n =
      match n with
      | 0 => 1
      | k + 1 =>
        q • (clearedSolIterMatrix D q B k).map D -
          (k : R) • (D q) • clearedSolIterMatrix D q B k + clearedSolIterMatrix D q B k * B := by
  cases n <;> rfl

/-- Base case `clearedSolIterMatrix D q B 0 = 1`. -/
@[simp, grind =]
theorem clearedSolIterMatrix_zero (D : Derivation R₀ R R) (q : R) (B : Matrix ι ι R) :
    clearedSolIterMatrix D q B 0 = 1 := by
  rfl

/-- Recursive step for `MatrixConnection.clearedSolIterMatrix`. -/
@[grind =]
theorem clearedSolIterMatrix_succ (D : Derivation R₀ R R) (q : R) (B : Matrix ι ι R) (n : ℕ) :
    clearedSolIterMatrix D q B (n + 1) =
      q • (clearedSolIterMatrix D q B n).map D - (n : R) • (D q) • clearedSolIterMatrix D q B n +
        clearedSolIterMatrix D q B n * B := by
  rfl

/-- Explicit first-order formula `clearedSolIterMatrix D q B 1 = B`. -/
@[simp, grind =]
theorem clearedSolIterMatrix_one (D : Derivation R₀ R R) (q : R) (B : Matrix ι ι R) :
    clearedSolIterMatrix D q B 1 = B := by
  let _ : CommSemiring R₀ := instR₀.toCommSemiring
  let _ : Algebra R₀ R := instAlg
  rw [clearedSolIterMatrix_succ, clearedSolIterMatrix_zero, Nat.cast_zero, zero_smul, sub_zero,
    Matrix.one_mul]
  have h1 : (1 : Matrix ι ι R).map D = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Derivation.map_one_eq_zero D]
  rw [h1, smul_zero, zero_add]

/-- Explicit second-order formula
`clearedSolIterMatrix D q B 2 = q • B.map D - D q • B + B ^ 2`. -/
theorem clearedSolIterMatrix_two (D : Derivation R₀ R R) (q : R) (B : Matrix ι ι R) :
    clearedSolIterMatrix D q B 2 = q • B.map D - D q • B + B ^ 2 := by
  rw [clearedSolIterMatrix_succ, clearedSolIterMatrix_one, Nat.cast_one, one_smul, sq]

end ClearedSolIterMatrix

section ClearedSolIterMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mul_derivation_pow {S₀ K : Type*} {instS₀ : CommRing S₀} [CommRing K]
    {instAlg : Algebra S₀ K} (D_K : Derivation S₀ K K) (x : K) (n : ℕ) :
    x * D_K (x ^ n) = (n : K) * D_K x * x ^ n := by
  let _ : CommSemiring S₀ := instS₀.toCommSemiring
  let _ : Algebra S₀ K := instAlg
  cases n with
  | zero =>
    rw [pow_zero, Derivation.map_one_eq_zero D_K, mul_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ n =>
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
    ring

/-- **Denominator-clearing identity**: if `φ : R →+* K` intertwines `D_R` and `D_K`, and
`φ q • A = B.map φ`, then `(φ q ^ n) • solIterMatrix D_K A n` equals
`(clearedSolIterMatrix D_R q B n).map φ` for every `n : ℕ`. -/
theorem pow_smul_solIterMatrix_eq_map {R₀ S₀ R K : Type*}
    {instR₀ : CommRing R₀} [CommRing R] {instAlgR : Algebra R₀ R}
    {instS₀ : CommRing S₀} [CommRing K] {instAlgK : Algebra S₀ K}
    (φ : R →+* K) (D_R : Derivation R₀ R R) (D_K : Derivation S₀ K K)
    (hφ : ∀ r : R, D_K (φ r) = φ (D_R r)) (q : R) (B : Matrix ι ι R) (A : Matrix ι ι K)
    (hqA : φ q • A = B.map φ) (n : ℕ) :
    (φ q ^ n) • solIterMatrix D_K A n = (clearedSolIterMatrix D_R q B n).map φ := by
  let _ : CommSemiring S₀ := instS₀.toCommSemiring
  let _ : Algebra S₀ K := instAlgK
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [solIterMatrix_succ, smul_add, clearedSolIterMatrix_succ]
    have hmap_add : (q • (clearedSolIterMatrix D_R q B n).map D_R -
        (n : R) • (D_R q) • clearedSolIterMatrix D_R q B n +
        clearedSolIterMatrix D_R q B n * B).map φ =
        φ q • ((clearedSolIterMatrix D_R q B n).map D_R).map φ -
          (n : K) • φ (D_R q) • (clearedSolIterMatrix D_R q B n).map φ +
          ((clearedSolIterMatrix D_R q B n).map φ * B.map φ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_sum, map_natCast]
    rw [hmap_add]
    have hderiv : (φ q ^ (n + 1)) • (solIterMatrix D_K A n).map D_K =
        φ q • ((clearedSolIterMatrix D_R q B n).map D_R).map φ -
          (n : K) • φ (D_R q) • (clearedSolIterMatrix D_R q B n).map φ := by
      ext i j
      have hij := congrFun (congrFun ih i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij ⊢
      have hD : D_K (φ (clearedSolIterMatrix D_R q B n i j)) =
          D_K (φ q ^ n * solIterMatrix D_K A n i j) := congrArg D_K hij.symm
      rw [hφ, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      have hpow := mul_derivation_pow D_K (φ q) n
      have hDq := hφ q
      rw [pow_succ']
      linear_combination (norm := ring)
        -φ q * hD - solIterMatrix D_K A n i j * hpow -
          (n : K) * φ (D_R q) * hij - (n : K) * (φ q ^ n * solIterMatrix D_K A n i j) * hDq
    have hmul : (φ q ^ (n + 1)) • (solIterMatrix D_K A n * A) =
        (clearedSolIterMatrix D_R q B n).map φ * B.map φ := by
      rw [← hqA, ← ih, pow_succ, smul_mul_smul_comm]
    rw [hderiv, hmul]

end ClearedSolIterMap

/-! ### 4. Rational-Function and Three-Pole Fuchsian Specializations -/

section ThreePoleDefs

variable {ι : Type*}

/-- Common denominator polynomial `X * (X - 1) * (X - C t)` for a three-pole Fuchsian system with
poles at `0`, `1`, and `t`. -/
noncomputable def threePoleDenom {R : Type*} [CommRing R] (t : R) : R[X] :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C t)

/-- Definitional unfolding of `MatrixConnection.threePoleDenom`. -/
theorem threePoleDenom_def {R : Type*} [CommRing R] (t : R) :
    threePoleDenom t = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C t) := by
  rfl

/-- Evaluation of `MatrixConnection.threePoleDenom` at `a : R`. -/
@[simp, grind =]
theorem threePoleDenom_eval {R : Type*} [CommRing R] (t a : R) :
    (threePoleDenom t).eval a = a * (a - 1) * (a - t) := by
  rw [threePoleDenom_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C]

/-- Cleared polynomial matrix `B = (X - 1)(X - C t) A₀ + X(X - C t) A₁ + X(X - 1) Aₜ`
for a three-pole Fuchsian system `A₀ / X + A₁ / (X - 1) + Aₜ / (X - C t)`. -/
noncomputable def threePoleClearedMatrix {R : Type*} [CommRing R] (t : R)
    (A₀ A₁ Aₜ : Matrix ι ι R) : Matrix ι ι R[X] :=
  ((Polynomial.X - (1 : R[X])) * (Polynomial.X - Polynomial.C t)) • A₀.map Polynomial.C +
    (Polynomial.X * (Polynomial.X - Polynomial.C t)) • A₁.map Polynomial.C +
    ((Polynomial.X : R[X]) * (Polynomial.X - (1 : R[X]))) • Aₜ.map Polynomial.C

/-- Definitional unfolding of `MatrixConnection.threePoleClearedMatrix`. -/
theorem threePoleClearedMatrix_def {R : Type*} [CommRing R] (t : R)
    (A₀ A₁ Aₜ : Matrix ι ι R) :
    threePoleClearedMatrix t A₀ A₁ Aₜ =
      ((Polynomial.X - (1 : R[X])) * (Polynomial.X - Polynomial.C t)) • A₀.map Polynomial.C +
        (Polynomial.X * (Polynomial.X - Polynomial.C t)) • A₁.map Polynomial.C +
        ((Polynomial.X : R[X]) * (Polynomial.X - (1 : R[X]))) • Aₜ.map Polynomial.C := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.threePoleClearedMatrix`. -/
@[simp, grind =]
theorem threePoleClearedMatrix_apply {R : Type*} [CommRing R] (t : R)
    (A₀ A₁ Aₜ : Matrix ι ι R) (i j : ι) :
    threePoleClearedMatrix t A₀ A₁ Aₜ i j =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C t) * Polynomial.C (A₀ i j) +
        Polynomial.X * (Polynomial.X - Polynomial.C t) * Polynomial.C (A₁ i j) +
        Polynomial.X * (Polynomial.X - 1) * Polynomial.C (Aₜ i j) := by
  rw [threePoleClearedMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Three-pole Fuchsian connection matrix
`z⁻¹ • A₀ + (z - 1)⁻¹ • A₁ + (z - C (ψ t))⁻¹ • Aₜ` over `RatFunc F`. -/
noncomputable def threePoleFuchsianMatrix {R F : Type*} [CommRing R] [Field F]
    (ψ : R →+* F) (t : R) (A₀ A₁ Aₜ : Matrix ι ι R) : Matrix ι ι (RatFunc F) :=
  let φc : R →+* RatFunc F := RatFunc.C.comp ψ
  let z : RatFunc F := RatFunc.X
  z⁻¹ • A₀.map φc + (z - 1)⁻¹ • A₁.map φc + (z - RatFunc.C (ψ t))⁻¹ • Aₜ.map φc

/-- Definitional unfolding of `MatrixConnection.threePoleFuchsianMatrix`. -/
theorem threePoleFuchsianMatrix_def {R F : Type*} [CommRing R] [Field F]
    (ψ : R →+* F) (t : R) (A₀ A₁ Aₜ : Matrix ι ι R) :
    threePoleFuchsianMatrix ψ t A₀ A₁ Aₜ =
      (RatFunc.X : RatFunc F)⁻¹ • A₀.map ((RatFunc.C (K := F)).comp ψ) +
        ((RatFunc.X : RatFunc F) - 1)⁻¹ • A₁.map ((RatFunc.C (K := F)).comp ψ) +
        ((RatFunc.X : RatFunc F) - RatFunc.C (ψ t))⁻¹ • Aₜ.map ((RatFunc.C (K := F)).comp ψ) := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.threePoleFuchsianMatrix`. -/
@[simp, grind =]
theorem threePoleFuchsianMatrix_apply {R F : Type*} [CommRing R] [Field F]
    (ψ : R →+* F) (t : R) (A₀ A₁ Aₜ : Matrix ι ι R) (i j : ι) :
    threePoleFuchsianMatrix ψ t A₀ A₁ Aₜ i j =
      (RatFunc.X : RatFunc F)⁻¹ * RatFunc.C (ψ (A₀ i j)) +
        ((RatFunc.X : RatFunc F) - 1)⁻¹ * RatFunc.C (ψ (A₁ i j)) +
        ((RatFunc.X : RatFunc F) - RatFunc.C (ψ t))⁻¹ * RatFunc.C (ψ (Aₜ i j)) := by
  rw [threePoleFuchsianMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.comp_apply, smul_eq_mul]

end ThreePoleDefs

section RatFuncSpecialization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Specialization of `pow_smul_solIterMatrix_eq_map` along `R[X] →+* RatFunc F` induced by any
ring homomorphism `ψ : R →+* F`. -/
theorem pow_smul_solIterMatrix_ratFunc {R F : Type*} [CommRing R] [Field F]
    (ψ : R →+* F) (q : R[X]) (B : Matrix ι ι R[X]) (A : Matrix ι ι (RatFunc F))
    (hqA : ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)) q • A =
      B.map ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ))) (n : ℕ) :
    (((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)) q ^ n) •
        solIterMatrix (RatFunc.derivation F) A n =
      (clearedSolIterMatrix (Polynomial.derivative' (R := R)) q B n).map
        ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)) := by
  refine pow_smul_solIterMatrix_eq_map
    ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ))
    (Polynomial.derivative' (R := R)) (RatFunc.derivation F) (fun p ↦ ?_) q B A hqA n
  simp only [RatFunc.derivation_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    RatFunc.deriv_algebraMap, Polynomial.derivative_map, Polynomial.derivative'_apply]

/-- Specialization of `pow_smul_solIterMatrix_ratFunc` when `R = F` and `ψ = RingHom.id F`. -/
theorem pow_smul_solIterMatrix_ratFunc_self {F : Type*} [Field F]
    (q : F[X]) (B : Matrix ι ι F[X]) (A : Matrix ι ι (RatFunc F))
    (hqA : algebraMap F[X] (RatFunc F) q • A = B.map (algebraMap F[X] (RatFunc F))) (n : ℕ) :
    (algebraMap F[X] (RatFunc F) q ^ n) • solIterMatrix (RatFunc.derivation F) A n =
      (clearedSolIterMatrix (Polynomial.derivative' (R := F)) q B n).map
        (algebraMap F[X] (RatFunc F)) := by
  have hcomp : (algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom (RingHom.id F)) =
      algebraMap F[X] (RatFunc F) := by
    ext p <;> simp
  simpa only [hcomp] using
    pow_smul_solIterMatrix_ratFunc (RingHom.id F) q B A (by simpa only [hcomp] using hqA) n

private lemma ratFunc_X_sub_C_ne_zero {F : Type*} [Field F] (c : F) :
    (RatFunc.X : RatFunc F) - RatFunc.C c ≠ 0 := by
  have hpoly : (RatFunc.X : RatFunc F) - RatFunc.C c =
      algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hpoly]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)

/-- Multiplying the `n`-th solution iteration matrix of a three-pole Fuchsian system by
`(z * (z - 1) * (z - C (ψ t)))^n` yields the image of `clearedSolIterMatrix` over `R[X]`. -/
theorem threePoleFuchsian_pow_smul_solIterMatrix {R F : Type*} [CommRing R] [Field F]
    (ψ : R →+* F) (t : R) (A₀ A₁ Aₜ : Matrix ι ι R) (n : ℕ) :
    let φ : R[X] →+* RatFunc F := (algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)
    (φ (threePoleDenom t) ^ n) •
        solIterMatrix (RatFunc.derivation F) (threePoleFuchsianMatrix ψ t A₀ A₁ Aₜ) n =
      (clearedSolIterMatrix (Polynomial.derivative' (R := R)) (threePoleDenom t)
        (threePoleClearedMatrix t A₀ A₁ Aₜ) n).map φ := by
  intro φ
  refine pow_smul_solIterMatrix_ratFunc ψ (threePoleDenom t)
    (threePoleClearedMatrix t A₀ A₁ Aₜ) (threePoleFuchsianMatrix ψ t A₀ A₁ Aₜ) ?_ n
  have hz0 : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hz1 : (RatFunc.X : RatFunc F) - 1 ≠ 0 := by
    simpa [map_one] using ratFunc_X_sub_C_ne_zero (1 : F)
  have hzt : (RatFunc.X : RatFunc F) - RatFunc.C (ψ t) ≠ 0 := ratFunc_X_sub_C_ne_zero (ψ t)
  have hφ_X : ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)) Polynomial.X =
      RatFunc.X := by
    simp [RatFunc.algebraMap_X]
  have hφ_C : ∀ r : R,
      ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)) (Polynomial.C r) =
        RatFunc.C (ψ r) := fun r ↦ by
    simp [RatFunc.algebraMap_C]
  have hq : ((algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom ψ)) (threePoleDenom t) =
      RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C (ψ t)) := by
    simp only [threePoleDenom_def, map_mul, map_sub, map_one, hφ_X, hφ_C]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, threePoleFuchsianMatrix_apply,
    threePoleClearedMatrix_apply, map_add, map_mul, map_sub, map_one, hφ_X, hφ_C, hq]
  field_simp [hz0, hz1, hzt]

/-- Integral three-pole Fuchsian denominator clearing over `ℤ →+* ℚ`: for any `t : ℤ` and
matrices `A₀ A₁ Aₜ : Matrix ι ι ℤ`, multiplying `solIterMatrix (RatFunc.derivation ℚ) A n` by
`(z * (z - 1) * (z - RatFunc.C (t : ℚ)))^n` yields a polynomial matrix in `ℤ[X]`. -/
theorem threePoleFuchsian_int_ratFunc (t : ℤ) (A₀ A₁ Aₜ : Matrix ι ι ℤ) (n : ℕ) :
    let φ : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ∃ M : Matrix ι ι ℤ[X],
      ((RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C (t : ℚ))) ^ n) •
          solIterMatrix (RatFunc.derivation ℚ)
            (threePoleFuchsianMatrix (Int.castRingHom ℚ) t A₀ A₁ Aₜ) n =
        M.map φ := by
  intro φ
  refine ⟨clearedSolIterMatrix (Polynomial.derivative' (R := ℤ)) (threePoleDenom t)
    (threePoleClearedMatrix t A₀ A₁ Aₜ) n, ?_⟩
  have h := threePoleFuchsian_pow_smul_solIterMatrix (Int.castRingHom ℚ) t A₀ A₁ Aₜ n
  dsimp only at h
  have hq : ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
      (threePoleDenom t) = RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C (t : ℚ)) := by
    simp only [threePoleDenom_def, map_mul, map_sub, map_one, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hq] at h
  exact h

end RatFuncSpecialization

/-! ### 5. Concrete `2 × 2` Non-Degenerate Witnesses -/

section Witnesses

private lemma matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · exact ⟨h00, h01⟩
  · exact ⟨h10, h11⟩

/-- Concrete non-commuting `2 × 2` matrix `[[0, X], [1, 0]]` over `ℚ[X]`. -/
noncomputable def noncommPolyMatrixA : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then Polynomial.X else if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `MatrixConnection.noncommPolyMatrixA`. -/
theorem noncommPolyMatrixA_def :
    noncommPolyMatrixA = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then Polynomial.X else if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.noncommPolyMatrixA`. -/
@[simp, grind =]
theorem noncommPolyMatrixA_apply (i j : Fin 2) :
    noncommPolyMatrixA i j =
      if i = 0 ∧ j = 1 then Polynomial.X else if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [noncommPolyMatrixA_def, Matrix.of_apply]

/-- `noncommPolyMatrixA` does not commute with its coordinate derivative. -/
theorem noncommPolyMatrixA_noncommute :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    noncommPolyMatrixA * noncommPolyMatrixA.map D ≠
      noncommPolyMatrixA.map D * noncommPolyMatrixA := by
  intro D h
  have h00 := congrFun (congrFun h 0) 0
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, noncommPolyMatrixA_apply,
    h01, ↓reduceIte, and_self, and_true, and_false, Polynomial.derivative'_apply,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_zero,
    mul_zero, add_zero, one_mul] at h00
  rw [zero_add] at h00
  exact zero_ne_one h00

/-- Explicit evaluation of `solIterMatrix D noncommPolyMatrixA 3` as `[[2, X^2], [X, 1]]`. -/
theorem solIterMatrix_noncommPolyMatrixA_three :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    solIterMatrix D noncommPolyMatrixA 3 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 2
      else if i = 0 ∧ j = 1 then Polynomial.X ^ 2
      else if i = 1 ∧ j = 0 then Polynomial.X
      else 1 := by
  intro D
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [solIterMatrix_three, pow_succ, sq, two_mul]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Fin.sum_univ_two, noncommPolyMatrixA_apply, Polynomial.derivative'_apply,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_zero,
      h01, h10, and_self, and_true, and_false, ↓reduceIte]
     ring)

/-- Positive witness distinguishing solution iteration from covariant-derivative iteration:
for `noncommPolyMatrixA` over `ℚ[X]`, `solIterMatrix D A 3 ≠ iterMatrix D A 3`. -/
theorem solIterMatrix_noncommPolyMatrixA_three_ne_iterMatrix :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    solIterMatrix D noncommPolyMatrixA 3 ≠ iterMatrix D noncommPolyMatrixA 3 := by
  intro D h
  have h00 := congrFun (congrFun h 0) 0
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [solIterMatrix_noncommPolyMatrixA_three, iterMatrix_three] at h00
  simp only [D, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Fin.sum_univ_two, noncommPolyMatrixA_apply, Polynomial.derivative'_apply,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_zero,
    pow_succ, pow_zero, one_mul, two_mul, h01, h10, and_self, and_true, and_false,
    ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] at h00
  have hev := congrArg (Polynomial.eval 0) h00
  norm_num at hev

/-- Upper-triangular system matrix `[[0, 2 * X], [0, 0]]` over `ℤ[X]`. -/
noncomputable def upperPolyA : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 * Polynomial.X else 0

/-- Definitional unfolding of `MatrixConnection.upperPolyA`. -/
theorem upperPolyA_def :
    upperPolyA = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then 2 * Polynomial.X else 0 := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.upperPolyA`. -/
@[simp, grind =]
theorem upperPolyA_apply (i j : Fin 2) :
    upperPolyA i j = if i = 0 ∧ j = 1 then 2 * Polynomial.X else 0 := by
  rw [upperPolyA_def, Matrix.of_apply]

/-- Fundamental matrix `[[1, X^2], [0, 1]]` over `ℤ[X]` solving `Y' = upperPolyA * Y`. -/
noncomputable def upperPolyY : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X ^ 2 else 0

/-- Definitional unfolding of `MatrixConnection.upperPolyY`. -/
theorem upperPolyY_def :
    upperPolyY = Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X ^ 2 else 0 := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.upperPolyY`. -/
@[simp, grind =]
theorem upperPolyY_apply (i j : Fin 2) :
    upperPolyY i j = if i = j then 1 else if i = 0 ∧ j = 1 then Polynomial.X ^ 2 else 0 := by
  rw [upperPolyY_def, Matrix.of_apply]

/-- `upperPolyY` satisfies the matrix differential equation `Y.map D = upperPolyA * Y`. -/
theorem upperPolyY_map_eq :
    let D : Derivation ℤ ℤ[X] ℤ[X] := Polynomial.derivative'
    upperPolyY.map D = upperPolyA * upperPolyY := by
  intro D
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [D, upperPolyY_apply, upperPolyA_apply, Matrix.map_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h01, h10, ↓reduceIte, and_self, and_true, and_false,
      Polynomial.derivative'_apply, Polynomial.derivative_one, Polynomial.derivative_zero,
      Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.C_ofNat]
     ring)

/-- Applying `iterate_map_mul_of_map_eq` at `n = 2` to `upperPolyY` gives a nonzero matrix
`solIterMatrix D upperPolyA 2 * upperPolyY`. -/
theorem upperPolyY_iterate_two_ne_zero :
    let D : Derivation ℤ ℤ[X] ℤ[X] := Polynomial.derivative'
    (fun M : Matrix (Fin 2) (Fin 2) ℤ[X] ↦ M.map D)^[2] upperPolyY =
      solIterMatrix D upperPolyA 2 * upperPolyY ∧
    solIterMatrix D upperPolyA 2 * upperPolyY ≠ 0 := by
  intro D
  refine ⟨iterate_map_mul_of_map_eq D upperPolyY_map_eq 2, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  rw [solIterMatrix_two, sq] at h01
  simp only [D, upperPolyA_apply, upperPolyY_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.zero_apply, Fin.sum_univ_two, h01_ne, h10_ne, ↓reduceIte,
    and_self, and_true, and_false, Polynomial.derivative'_apply, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_zero] at h01
  have hev := congrArg (Polynomial.eval 0) h01
  norm_num at hev

/-- First residue matrix `[[0, 1], [0, 0]]` over `ℤ` for a concrete three-pole Fuchsian witness. -/
def fuchsianExampleB₀ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `MatrixConnection.fuchsianExampleB₀`. -/
theorem fuchsianExampleB₀_def :
    fuchsianExampleB₀ = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.fuchsianExampleB₀`. -/
@[simp, grind =]
theorem fuchsianExampleB₀_apply (i j : Fin 2) :
    fuchsianExampleB₀ i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [fuchsianExampleB₀_def, Matrix.of_apply]

/-- Second residue matrix `[[0, 0], [1, 0]]` over `ℤ` for a concrete three-pole Fuchsian witness. -/
def fuchsianExampleB₁ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `MatrixConnection.fuchsianExampleB₁`. -/
theorem fuchsianExampleB₁_def :
    fuchsianExampleB₁ = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.fuchsianExampleB₁`. -/
@[simp, grind =]
theorem fuchsianExampleB₁_apply (i j : Fin 2) :
    fuchsianExampleB₁ i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [fuchsianExampleB₁_def, Matrix.of_apply]

/-- Third residue matrix `[[1, 0], [0, -1]]` over `ℤ` for a concrete three-pole Fuchsian
witness. -/
def fuchsianExampleB₂ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Definitional unfolding of `MatrixConnection.fuchsianExampleB₂`. -/
theorem fuchsianExampleB₂_def :
    fuchsianExampleB₂ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `MatrixConnection.fuchsianExampleB₂`. -/
@[simp, grind =]
theorem fuchsianExampleB₂_apply (i j : Fin 2) :
    fuchsianExampleB₂ i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rw [fuchsianExampleB₂_def, Matrix.of_apply]

/-- Explicit non-trivial denominator-cleared Fuchsian computation at `t = 2`, `n = 2`:
multiplying `solIterMatrix (RatFunc.derivation ℚ) A 2` by `(z * (z - 1) * (z - 2))^2` equals the
polynomial matrix `clearedSolIterMatrix ... 2` mapped from `ℤ[X]`, and its `(0, 1)` entry is
nonzero. -/
theorem fuchsianExample_cleared_two :
    let φ : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    let q : ℤ[X] := threePoleDenom (2 : ℤ)
    let B : Matrix (Fin 2) (Fin 2) ℤ[X] :=
      threePoleClearedMatrix (2 : ℤ) fuchsianExampleB₀ fuchsianExampleB₁ fuchsianExampleB₂
    let C₂ := clearedSolIterMatrix (Polynomial.derivative' (R := ℤ)) q B 2
    ((RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C (2 : ℚ))) ^ 2) •
        solIterMatrix (RatFunc.derivation ℚ)
          (threePoleFuchsianMatrix (Int.castRingHom ℚ) (2 : ℤ)
            fuchsianExampleB₀ fuchsianExampleB₁ fuchsianExampleB₂) 2 =
      C₂.map φ ∧ C₂ 0 1 ≠ 0 := by
  intro φ q B C₂
  refine ⟨?_, fun h01 ↦ ?_⟩
  · have h := threePoleFuchsian_pow_smul_solIterMatrix (Int.castRingHom ℚ) (2 : ℤ)
      fuchsianExampleB₀ fuchsianExampleB₁ fuchsianExampleB₂ 2
    dsimp only at h
    have hq : ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
        (threePoleDenom (2 : ℤ)) =
        RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - RatFunc.C (2 : ℚ)) := by
      simp only [threePoleDenom_def, map_mul, map_sub, map_one, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
        Int.cast_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hq] at h
    exact h
  · have hev := congrArg (Polynomial.eval (0 : ℤ)) h01
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    have h10_ne : (1 : Fin 2) ≠ 0 := by decide
    dsimp only [C₂] at hev
    rw [clearedSolIterMatrix_two, sq] at hev
    simp only [q, B, threePoleDenom_def, threePoleClearedMatrix_apply,
      fuchsianExampleB₀_apply, fuchsianExampleB₁_apply, fuchsianExampleB₂_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_two, h01_ne, h10_ne, ↓reduceIte, and_self, and_true, and_false,
      smul_eq_mul, mul_zero, zero_mul, add_zero, mul_one,
      Polynomial.derivative'_apply, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one,
      Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero] at hev
    norm_num at hev

end Witnesses

end MatrixConnection
