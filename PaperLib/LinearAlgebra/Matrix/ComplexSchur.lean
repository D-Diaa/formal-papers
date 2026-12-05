/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Upper-Triangular Similarity, Small-Off-Diagonal Rescaling, and Asymptotic Matrix Cocycles

This module establishes (under standard Lean axioms) the algebraic upper-triangular similarity
theorem over fields when the characteristic polynomial splits (and unconditionally over
algebraically closed fields), diagonal geometric-progression rescaling making all off-diagonal
entries arbitrarily small in norm over nontrivially normed fields, and asymptotic exponential and
power-law growth bounds for non-autonomous discrete matrix cocycles and multiplicative
`q`-difference orbits:

1. **Spectral invariance under `GL` similarity and upper-triangular spectra**: invariance of
   `Matrix.charpoly` and `spectrum R` under `Matrix.GeneralLinearGroup` conjugation
   (`PaperLib.Matrix.charpoly_conj_generalLinearGroup`,
   `PaperLib.Matrix.spectrum_conj_generalLinearGroup`), and identification of `spectrum K T` with
   the diagonal range `Set.range (fun i ↦ T i i)` for any upper-triangular matrix `T` over a field
   (`PaperLib.Matrix.spectrum_of_isUpperTriangular`).
2. **Upper-triangular similarity and small-off-diagonal rescaling**: every `A : Matrix (Fin m)
   (Fin m) K` with `A.charpoly.Splits` admits `Q : Matrix.GeneralLinearGroup (Fin m) K` such that
   `Q⁻¹.1 * A * Q.1` is upper triangular with diagonal entries in `spectrum K A` and identical
   characteristic polynomial (`PaperLib.Matrix.exists_conj_isUpperTriangular_of_splits`,
   `PaperLib.Matrix.exists_conj_isUpperTriangular`). Over any nontrivially normed field,
   conjugating further by `PaperLib.Matrix.diagPowGL m δ = diag(δ^0, δ^1, …, δ^(m-1))` preserves
   upper triangularity and every diagonal entry while making all off-diagonal entries have norm
   `< ε` (`PaperLib.Matrix.exists_conj_isUpperTriangular_norm_offDiag_lt_of_splits`,
   `PaperLib.Matrix.exists_conj_isUpperTriangular_norm_offDiag_lt`).
3. **Asymptotic discrete matrix cocycle and `q`-orbit bounds**: if `M n → A` entrywise as `n → ∞`
   and `∀ μ ∈ spectrum K A, ‖μ‖ < r` (`r > 0`), any vector sequence `Z` eventually satisfying
   `Z (n + 1) = M n *ᵥ Z n` obeys `‖Z (N₀ + n) k‖ ≤ C * r ^ n` (`C > 0`)
   (`PaperLib.Matrix.exists_bound_of_eventually_cocycle_tendsto`,
   `PaperLib.Matrix.exists_bound_of_cocycle_tendsto`), with a dual backward cocycle bound when
   `∀ μ ∈ spectrum K A, r < ‖μ‖`
   (`PaperLib.Matrix.exists_bound_of_eventually_reverse_cocycle_tendsto`), plus direct
   specializations to multiplicative `q`-difference orbits `Y (q * x) = B x *ᵥ Y x` along
   `q ^ n * ξ` (`PaperLib.Matrix.exists_bound_of_mul_cocycle_orbit_tendsto`,
   `PaperLib.Matrix.exists_bound_of_mul_cocycle_nhds_zero`,
   `PaperLib.Matrix.exists_rpow_bound_of_mul_cocycle_orbit_tendsto`).
4. **Concrete `Fin 2` non-vacuity and sharpness examples**: the defective `2 × 2` Jordan block
   `PaperLib.Matrix.jordanHalfFinTwo` (`[[1/2, 1], [0, 1/2]]`) is non-diagonalizable under all
   `GL (Fin 2) ℂ` conjugations yet admits explicit `ε`-off-diagonal rescaling and `(3 / 4) ^ n`
   perturbed cocycle decay, whereas `PaperLib.Matrix.jordanOneFinTwo` (`[[1, 1], [0, 1]]`) with
   `‖μ‖ = 1` exhibits unbounded linear cocycle growth `‖Z n 0‖ = n`, proving sharpness of the
   strict spectral bound `‖μ‖ < r`.

## Main definitions

* `PaperLib.Matrix.diagPowGL`: invertible geometric-progression diagonal matrix
  `diag(δ^0, δ^1, …, δ^(m-1))` in `GL (Fin m) R`.
* `PaperLib.Matrix.jordanHalfFinTwo`, `PaperLib.Matrix.jordanOneFinTwo`: defective `2 × 2`
  complex Jordan blocks with eigenvalues `1 / 2` and `1`.

## Main results

* `PaperLib.Matrix.charpoly_conj_generalLinearGroup`,
  `PaperLib.Matrix.spectrum_conj_generalLinearGroup`,
  `PaperLib.Matrix.spectrum_of_isUpperTriangular`,
  `PaperLib.Matrix.diag_mem_spectrum_of_isUpperTriangular`.
* `PaperLib.Matrix.exists_conj_isUpperTriangular_of_splits`,
  `PaperLib.Matrix.exists_conj_isUpperTriangular`,
  `PaperLib.Matrix.conj_diagPowGL_apply`, `PaperLib.Matrix.conj_diagPowGL_diag`,
  `PaperLib.Matrix.IsUpperTriangular.conj_diagPowGL`,
  `PaperLib.Matrix.exists_conj_isUpperTriangular_norm_offDiag_lt_of_splits`,
  `PaperLib.Matrix.exists_conj_isUpperTriangular_norm_offDiag_lt`.
* `PaperLib.Matrix.exists_bound_of_eventually_cocycle_tendsto_of_splits`,
  `PaperLib.Matrix.exists_bound_of_eventually_cocycle_tendsto`,
  `PaperLib.Matrix.exists_bound_of_cocycle_tendsto`,
  `PaperLib.Matrix.exists_bound_of_eventually_reverse_cocycle_tendsto`,
  `PaperLib.Matrix.exists_bound_of_mul_cocycle_orbit_tendsto`,
  `PaperLib.Matrix.exists_bound_of_mul_cocycle_nhds_zero`,
  `PaperLib.Matrix.exists_rpow_bound_of_mul_cocycle_orbit_tendsto`.
* `PaperLib.Matrix.not_isDiag_conj_jordanHalfFinTwo`,
  `PaperLib.Matrix.conj_diagPowGL_jordanHalfFinTwo_offDiag_lt`,
  `PaperLib.Matrix.exists_bound_perturbed_jordanHalfFinTwo_cocycle`,
  `PaperLib.Matrix.not_exists_bound_one_jordanOneFinTwo_cocycle`,
  `PaperLib.Matrix.not_exists_sub_unit_bound_one_finTwo`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 2.3.1 (Schur triangularization) and Section 5.6, doi:10.1017/cbo9781139020411.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, New York, 1997,
  doi:10.1007/978-1-4612-0653-8.

## Tags

upper-triangular similarity, Schur form, matrix cocycle, spectral radius, q-difference equations
-/

public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Spectral invariance under `GL` similarity and upper-triangular spectra -/

section SpectralInvariance

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Similarity conjugation `Q⁻¹.1 * A * Q.1` by any `Q : Matrix.GeneralLinearGroup n R` preserves
the characteristic polynomial of `A`. -/
theorem charpoly_conj_generalLinearGroup (Q : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    (Q⁻¹.1 * A * Q.1).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

/-- Similarity conjugation `Q⁻¹.1 * A * Q.1` by any `Q : Matrix.GeneralLinearGroup n R` preserves
the `R`-spectrum of `A`. -/
theorem spectrum_conj_generalLinearGroup (Q : Matrix.GeneralLinearGroup n R) (A : Matrix n n R) :
    spectrum R (Q⁻¹.1 * A * Q.1) = spectrum R A := by
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  have hshift :
      algebraMap R (Matrix n n R) μ - Q⁻¹.1 * A * Q.1 =
        Q⁻¹.1 * (algebraMap R (Matrix n n R) μ - A) * Q.1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Algebra.commutes μ Q⁻¹.1,
      Matrix.mul_assoc (algebraMap R (Matrix n n R) μ), Units.inv_mul, Matrix.mul_one]
  rw [hshift]
  refine ⟨fun h ↦ ?_, fun h ↦ ((Q⁻¹.isUnit.mul h).mul Q.isUnit)⟩
  have hmid : IsUnit (Q.1 * (Q⁻¹.1 * (algebraMap R (Matrix n n R) μ - A) * Q.1) * Q⁻¹.1) :=
    (Q.isUnit.mul h).mul Q⁻¹.isUnit
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    ← Matrix.mul_assoc Q.1 Q⁻¹.1, Matrix.one_mul] using hmid

end SpectralInvariance

section UpperTriangularSpectrum

variable {K n : Type*} [Field K] [Fintype n] [LinearOrder n]

/-- Over a field `K`, the spectrum of an upper-triangular matrix `T` on a finite linearly ordered
index type `n` equals the range of its diagonal entries `fun i ↦ T i i`. -/
theorem spectrum_of_isUpperTriangular {T : Matrix n n K} (hT : T.IsUpperTriangular) :
    spectrum K T = Set.range (fun i : n ↦ T i i) := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_of_isUpperTriangular T hT,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Every diagonal entry `T i i` of an upper-triangular matrix `T` over a field `K` belongs to
`spectrum K T`. -/
theorem diag_mem_spectrum_of_isUpperTriangular {T : Matrix n n K} (hT : T.IsUpperTriangular)
    (i : n) : T i i ∈ spectrum K T := by
  rw [spectrum_of_isUpperTriangular hT]
  exact ⟨i, rfl⟩

end UpperTriangularSpectrum

/-! ### 2. Upper-triangular similarity and small-off-diagonal diagonal rescaling -/

section UpperTriangularSimilarity

private def colElimVal {K : Type*} [Field K] {d : ℕ} (w : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j ↦ Fin.cases (w i) (fun j' ↦ if i = j'.succ then 1 else 0) j

private def colElimInv {K : Type*} [Field K] {d : ℕ} (w : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (w 0)⁻¹ (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (-w i'.succ * (w 0)⁻¹) (fun j' ↦ if i' = j' then 1 else 0) j) i

private def colElimGL {K : Type*} [Field K] {d : ℕ} {w : Fin (d + 1) → K} (hw0 : w 0 ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) K where
  val := colElimVal w
  inv := colElimInv w
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [colElimVal, colElimInv, mul_inv_cancel₀ hw0, (Fin.succ_ne_zero _).symm]
    · simp [colElimVal, colElimInv, (Fin.succ_ne_zero _).symm]
    · simp only [colElimVal, colElimInv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Fin.succ_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.one_apply, Fin.succ_ne_zero]
      ring
    · simp [colElimVal, colElimInv, Matrix.one_apply, Fin.succ_inj]
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [colElimVal, colElimInv, inv_mul_cancel₀ hw0]
    · simp [colElimVal, colElimInv, (Fin.succ_ne_zero _).symm]
    · simp only [colElimVal, colElimInv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.one_apply, Fin.succ_ne_zero, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
      ring
    · simp [colElimVal, colElimInv, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

private def liftSuccBlock {R : Type*} [Zero R] [One R] {d : ℕ}
    (X : Matrix (Fin d) (Fin d) R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ X i' j') j) i

private lemma liftSuccBlock_mul {R : Type*} [Semiring R] {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) R) :
    liftSuccBlock X * liftSuccBlock Y = liftSuccBlock (X * Y) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftSuccBlock, Matrix.mul_apply]

private lemma liftSuccBlock_one {R : Type*} [Zero R] [One R] {d : ℕ} :
    liftSuccBlock (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftSuccBlock, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

private lemma charpoly_eq_mul_submatrix_succ_of_col_zero {K : Type*} [CommRing K] {d : ℕ}
    {B : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hcol0 : ∀ i : Fin d, B i.succ 0 = 0) :
    B.charpoly = (X - C (B 0 0)) * (B.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have htail : ∑ i : Fin d, (-1 : K[X]) ^ (i.succ : ℕ) * B.charmatrix i.succ 0 *
      (B.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [charmatrix_apply_ne B i.succ 0 (Fin.succ_ne_zero i), hcol0 i, map_zero, neg_zero,
        mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, Fin.succAbove_zero]
  have hsub : B.charmatrix.submatrix Fin.succ Fin.succ =
      (B.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Fin.succ_inj]
  rw [hsub, ← Matrix.charpoly]

private lemma exists_conj_isUpperTriangular_aux {K : Type*} [Field K] :
    ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) K}, A.charpoly.Splits →
      ∃ Q : Matrix.GeneralLinearGroup (Fin m) K, (Q⁻¹.1 * A * Q.1).IsUpperTriangular
  | 0, _, _ => ⟨1, fun i _ _ ↦ Fin.elim0 i⟩
  | d + 1, A, hA => by
    -- Step 1: Extract an eigenvalue `μ` and nonzero eigenvector `v` of `A`.
    have hcard : Multiset.card A.charpoly.roots = d + 1 := by
      rw [← hA.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hne : A.charpoly.roots ≠ 0 := fun h0 ↦ by simp [h0] at hcard
    obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hne
    have hdet : (scalar (Fin (d + 1)) μ - A).det = 0 := by
      rw [← eval_charpoly]; exact Polynomial.isRoot_of_mem_roots hμ
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv : A *ᵥ v = μ • v := by
      have hsub : scalar (Fin (d + 1)) μ *ᵥ v = A *ᵥ v :=
        sub_eq_zero.mp (by rwa [sub_mulVec] at hv_ker)
      rw [← hsub]; ext i; simp [scalar_apply]
    -- Step 2: Swap a nonzero entry `v k₀` to index `0` and build `B ∈ GL` with `0`-th column `v`.
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, v k₀ ≠ 0 := Function.ne_iff.mp hv_ne
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 k₀
    let Sval : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K).submatrix σ id
    have hσ_mul : Sval * Sval = 1 := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [Sval, Matrix.one_apply, σ]
      · exact fun b _ hb ↦ by simp [Sval, Matrix.one_apply, Ne.symm hb]
      · simp
    let B : Matrix.GeneralLinearGroup (Fin (d + 1)) K :=
      ⟨Sval, Sval, hσ_mul, hσ_mul⟩ * colElimGL (w := v ∘ σ) (by simpa [σ] using hk₀)
    have hAB_col0 : ∀ i, (A * B.1) i 0 = μ * B.1 i 0 := fun i ↦ by
      have hBi : ∀ r, B.1 r 0 = v r := fun r ↦ by
        change (Sval * colElimVal (v ∘ σ)) r 0 = v r
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
        · simp [Sval, colElimVal, σ, Matrix.one_apply]
        · exact fun b _ hb ↦ by simp [Sval, Ne.symm hb]
        · simp
      rw [Matrix.mul_apply]; simp_rw [hBi]
      simpa [mulVec, dotProduct] using congr_fun hv i
    -- Step 3: Conjugate `A` by `B` to zero out column `0` below `(0, 0)` and apply IH to block.
    let M₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) K := B⁻¹.1 * A * B.1
    have hM₁_col0 : ∀ i : Fin d, M₁ i.succ 0 = 0 := fun i ↦ by
      change (B⁻¹.1 * A * B.1) i.succ 0 = 0
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hAB_col0, ← mul_assoc, mul_comm _ μ, mul_assoc]
      rw [← Finset.mul_sum, ← Matrix.mul_apply, Units.inv_mul]
      simp [Fin.succ_ne_zero]
    have hM₁_char : M₁.charpoly = (X - C (M₁ 0 0)) * (M₁.submatrix Fin.succ Fin.succ).charpoly :=
      charpoly_eq_mul_submatrix_succ_of_col_zero hM₁_col0
    have hsub_splits : (M₁.submatrix Fin.succ Fin.succ).charpoly.Splits := by
      have hM₁_splits : M₁.charpoly.Splits := by rwa [charpoly_conj_generalLinearGroup]
      exact hM₁_splits.of_dvd
        (by rw [hM₁_char]; exact mul_ne_zero (X_sub_C_ne_zero _) (charpoly_monic _).ne_zero)
        ⟨X - C (M₁ 0 0), by rw [hM₁_char, mul_comm]⟩
    obtain ⟨U, hU⟩ := exists_conj_isUpperTriangular_aux hsub_splits
    let Uext : Matrix.GeneralLinearGroup (Fin (d + 1)) K :=
      ⟨liftSuccBlock U.1, liftSuccBlock U⁻¹.1,
        by rw [liftSuccBlock_mul, Units.mul_inv, liftSuccBlock_one],
        by rw [liftSuccBlock_mul, Units.inv_mul, liftSuccBlock_one]⟩
    refine ⟨B * Uext, fun i j hij ↦ ?_⟩
    have hconj : (B * Uext)⁻¹.1 * A * (B * Uext).1 =
        liftSuccBlock U⁻¹.1 * M₁ * liftSuccBlock U.1 := by
      rw [_root_.mul_inv_rev]
      change (liftSuccBlock U⁻¹.1 * B⁻¹.1) * A * (B.1 * liftSuccBlock U.1) = _
      simp only [M₁, Matrix.mul_assoc]
    rw [hconj]
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hij).elim
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have h0 : (liftSuccBlock U⁻¹.1 * M₁) i'.succ 0 = 0 := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftSuccBlock, hM₁_col0]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, h0]; simp [liftSuccBlock]
      | succ j' =>
        have hinner : ∀ k : Fin d,
            (liftSuccBlock U⁻¹.1 * M₁) i'.succ k.succ =
              (U⁻¹.1 * M₁.submatrix Fin.succ Fin.succ) i' k := fun k ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftSuccBlock, Matrix.mul_apply]
        have hsub : (liftSuccBlock U⁻¹.1 * M₁ * liftSuccBlock U.1) i'.succ j'.succ =
            (U⁻¹.1 * M₁.submatrix Fin.succ Fin.succ * U.1) i' j' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp_rw [hinner]
          simp [liftSuccBlock, Matrix.mul_apply]
        rw [hsub]; exact hU (Fin.succ_lt_succ_iff.mp hij)

/-- **Upper-Triangular Similarity Theorem (Split Characteristic Polynomial)**: over any field `K`,
every `m × m` matrix `A` whose characteristic polynomial splits over `K` is similar via some
`Q : Matrix.GeneralLinearGroup (Fin m) K` to an upper-triangular matrix `Q⁻¹.1 * A * Q.1`, with
every diagonal entry in `spectrum K A` and `(Q⁻¹.1 * A * Q.1).charpoly = A.charpoly`. -/
theorem exists_conj_isUpperTriangular_of_splits {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.charpoly.Splits) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin m) K,
      (Q⁻¹.1 * A * Q.1).IsUpperTriangular ∧
      (∀ i : Fin m, (Q⁻¹.1 * A * Q.1) i i ∈ spectrum K A) ∧
      (Q⁻¹.1 * A * Q.1).charpoly = A.charpoly := by
  obtain ⟨Q, hQ⟩ := exists_conj_isUpperTriangular_aux hA
  refine ⟨Q, hQ, fun i ↦ ?_, charpoly_conj_generalLinearGroup Q A⟩
  rw [← spectrum_conj_generalLinearGroup Q A]
  exact diag_mem_spectrum_of_isUpperTriangular hQ i

/-- **Upper-Triangular Similarity Theorem (Algebraically Closed Field)**: over any algebraically
closed field `K`, every `m × m` matrix `A` is similar via some
`Q : Matrix.GeneralLinearGroup (Fin m) K` to an upper-triangular matrix `Q⁻¹.1 * A * Q.1`, with
every diagonal entry in `spectrum K A` and `(Q⁻¹.1 * A * Q.1).charpoly = A.charpoly`. -/
theorem exists_conj_isUpperTriangular {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin m) K,
      (Q⁻¹.1 * A * Q.1).IsUpperTriangular ∧
      (∀ i : Fin m, (Q⁻¹.1 * A * Q.1) i i ∈ spectrum K A) ∧
      (Q⁻¹.1 * A * Q.1).charpoly = A.charpoly :=
  exists_conj_isUpperTriangular_of_splits (IsAlgClosed.splits A.charpoly)

end UpperTriangularSimilarity

section DiagPowScaling

variable {R : Type*} [CommRing R]

/-- The invertible geometric-progression diagonal matrix
`diag(δ^0, δ^1, …, δ^(m-1)) : Matrix.GeneralLinearGroup (Fin m) R` associated to a unit `δ : Rˣ`. -/
@[expose]
def diagPowGL (m : ℕ) (δ : Rˣ) : Matrix.GeneralLinearGroup (Fin m) R where
  val := diagonal fun i : Fin m ↦ (δ : R) ^ (i : ℕ)
  inv := diagonal fun i : Fin m ↦ (↑δ⁻¹ : R) ^ (i : ℕ)
  val_inv := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin m) (α := R) with i
    rw [← mul_pow, Units.mul_inv, one_pow]
  inv_val := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin m) (α := R) with i
    rw [← mul_pow, Units.inv_mul, one_pow]

/-- Underlying matrix value of `PaperLib.Matrix.diagPowGL m δ`. -/
@[grind =]
theorem coe_diagPowGL (m : ℕ) (δ : Rˣ) :
    (diagPowGL m δ).1 = diagonal fun i : Fin m ↦ (δ : R) ^ (i : ℕ) := rfl

/-- Underlying matrix value of `(PaperLib.Matrix.diagPowGL m δ)⁻¹`. -/
@[grind =]
theorem coe_inv_diagPowGL (m : ℕ) (δ : Rˣ) :
    (diagPowGL m δ)⁻¹.1 = diagonal fun i : Fin m ↦ (↑δ⁻¹ : R) ^ (i : ℕ) := rfl

/-- Entrywise formula for conjugation by `PaperLib.Matrix.diagPowGL m δ`. -/
@[grind =]
theorem conj_diagPowGL_apply {m : ℕ} (δ : Rˣ) (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    ((diagPowGL m δ)⁻¹.1 * M * (diagPowGL m δ).1) i j =
      (↑δ⁻¹ : R) ^ (i : ℕ) * M i j * (δ : R) ^ (j : ℕ) := by
  rw [coe_inv_diagPowGL, coe_diagPowGL, mul_diagonal, diagonal_mul]

/-- Conjugating any square matrix by `PaperLib.Matrix.diagPowGL m δ` leaves every diagonal entry
unchanged. -/
theorem conj_diagPowGL_diag {m : ℕ} (δ : Rˣ) (M : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    ((diagPowGL m δ)⁻¹.1 * M * (diagPowGL m δ).1) i i = M i i := by
  rw [conj_diagPowGL_apply, mul_right_comm, ← mul_pow, Units.inv_mul, one_pow, one_mul]

/-- Conjugating an upper-triangular matrix by `PaperLib.Matrix.diagPowGL m δ` preserves upper
triangularity. -/
theorem IsUpperTriangular.conj_diagPowGL {m : ℕ} {M : Matrix (Fin m) (Fin m) R}
    (hM : M.IsUpperTriangular) (δ : Rˣ) :
    ((diagPowGL m δ)⁻¹.1 * M * (diagPowGL m δ).1).IsUpperTriangular := by
  intro i j hji
  rw [conj_diagPowGL_apply, hM hji, mul_zero, zero_mul]

end DiagPowScaling

section SmallOffDiagonal

/-- **Small-Off-Diagonal Upper-Triangular Similarity (Split Characteristic Polynomial)**: over any
nontrivially normed field `K`, given `A : Matrix (Fin m) (Fin m) K` with `A.charpoly.Splits` and
`ε > 0`, there exists `Q : Matrix.GeneralLinearGroup (Fin m) K` such that `T := Q⁻¹.1 * A * Q.1` is
upper triangular, has all diagonal entries in `spectrum K A`, and satisfies `‖T i j‖ < ε` for all
`i ≠ j`. -/
theorem exists_conj_isUpperTriangular_norm_offDiag_lt_of_splits
    {K : Type*} [NontriviallyNormedField K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.charpoly.Splits) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin m) K,
      (Q⁻¹.1 * A * Q.1).IsUpperTriangular ∧
      (∀ i : Fin m, (Q⁻¹.1 * A * Q.1) i i ∈ spectrum K A) ∧
      ∀ i j : Fin m, i ≠ j → ‖(Q⁻¹.1 * A * Q.1) i j‖ < ε := by
  obtain ⟨Q₀, hT₀, hspec₀, -⟩ := exists_conj_isUpperTriangular_of_splits hA
  set T₀ : Matrix (Fin m) (Fin m) K := Q₀⁻¹.1 * A * Q₀.1
  let M₀ : ℝ := 1 + ∑ a : Fin m, ∑ b : Fin m, ‖T₀ a b‖
  have hsum_nn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, ‖T₀ a b‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith
  have hη_pos : 0 < min 1 (ε / M₀) := lt_min zero_lt_one (div_pos hε hM₀_pos)
  obtain ⟨d, hd_pos, hd_lt⟩ := NormedField.exists_norm_lt K hη_pos
  have hd_ne : d ≠ 0 := norm_pos_iff.mp hd_pos
  let δ : Kˣ := Units.mk0 d hd_ne
  let Q : Matrix.GeneralLinearGroup (Fin m) K := Q₀ * diagPowGL m δ
  have hconj : Q⁻¹.1 * A * Q.1 = (diagPowGL m δ)⁻¹.1 * T₀ * (diagPowGL m δ).1 := by
    change (Q₀ * diagPowGL m δ)⁻¹.1 * A * (Q₀ * diagPowGL m δ).1 =
      (diagPowGL m δ)⁻¹.1 * (Q₀⁻¹.1 * A * Q₀.1) * (diagPowGL m δ).1
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [hconj]
    exact IsUpperTriangular.conj_diagPowGL hT₀ δ
  · intro i
    rw [hconj, conj_diagPowGL_diag]
    exact hspec₀ i
  · intro i j hij
    rw [hconj]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [conj_diagPowGL_apply]
      have hpow_eq : (↑δ⁻¹ : K) ^ (i : ℕ) * T₀ i j * (δ : K) ^ (j : ℕ) =
          d ^ ((j : ℕ) - (i : ℕ)) * T₀ i j := by
        have hij_le : (i : ℕ) ≤ (j : ℕ) := hlt.le
        have hj_split : (d : K) ^ (j : ℕ) = d ^ (i : ℕ) * d ^ ((j : ℕ) - (i : ℕ)) := by
          rw [← pow_add, Nat.add_sub_of_le hij_le]
        have hdinv : (↑δ⁻¹ : K) = d⁻¹ := Units.val_inv_eq_inv_val δ
        have hdval : (δ : K) = d := rfl
        rw [hdinv, hdval, hj_split]
        set x : K := T₀ i j
        calc d⁻¹ ^ (i : ℕ) * x * (d ^ (i : ℕ) * d ^ ((j : ℕ) - (i : ℕ)))
            = (d⁻¹ * d) ^ (i : ℕ) * d ^ ((j : ℕ) - (i : ℕ)) * x := by rw [mul_pow]; ring
          _ = d ^ ((j : ℕ) - (i : ℕ)) * x := by rw [inv_mul_cancel₀ hd_ne, one_pow, one_mul]
      rw [hpow_eq, norm_mul, norm_pow]
      have hd_le_one : ‖d‖ ≤ 1 := (hd_lt.trans_le (min_le_left _ _)).le
      have hd_le_div : ‖d‖ ≤ ε / M₀ := (hd_lt.trans_le (min_le_right _ _)).le
      have hdiff_ne : (j : ℕ) - (i : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
      have hpow_le : ‖d‖ ^ ((j : ℕ) - (i : ℕ)) ≤ ‖d‖ :=
        pow_le_of_le_one (norm_nonneg d) hd_le_one hdiff_ne
      have hentry_lt : ‖T₀ i j‖ < M₀ := by
        have h1 : ‖T₀ i j‖ ≤ ∑ b : Fin m, ‖T₀ i b‖ :=
          Finset.single_le_sum (fun b _ ↦ norm_nonneg (T₀ i b)) (Finset.mem_univ j)
        have h2 : ∑ b : Fin m, ‖T₀ i b‖ ≤ ∑ a : Fin m, ∑ b : Fin m, ‖T₀ a b‖ :=
          Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (T₀ a b))
            (Finset.mem_univ i)
        dsimp [M₀]
        linarith
      calc ‖d‖ ^ ((j : ℕ) - (i : ℕ)) * ‖T₀ i j‖
          ≤ ‖d‖ * ‖T₀ i j‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ ≤ (ε / M₀) * ‖T₀ i j‖ := mul_le_mul_of_nonneg_right hd_le_div (norm_nonneg _)
        _ < (ε / M₀) * M₀ := mul_lt_mul_of_pos_left hentry_lt (div_pos hε hM₀_pos)
        _ = ε := div_mul_cancel₀ ε hM₀_pos.ne'
    · rw [IsUpperTriangular.conj_diagPowGL hT₀ δ hgt, norm_zero]
      exact hε

/-- **Small-Off-Diagonal Upper-Triangular Similarity Theorem**: over any algebraically closed
nontrivially normed field `K` (in particular `K = ℂ`), given `A : Matrix (Fin m) (Fin m) K` and
`ε > 0`, there exists `Q : Matrix.GeneralLinearGroup (Fin m) K` such that `T := Q⁻¹.1 * A * Q.1`
is upper triangular, has all diagonal entries in `spectrum K A`, and satisfies `‖T i j‖ < ε` for
all `i ≠ j`. -/
theorem exists_conj_isUpperTriangular_norm_offDiag_lt
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin m) K,
      (Q⁻¹.1 * A * Q.1).IsUpperTriangular ∧
      (∀ i : Fin m, (Q⁻¹.1 * A * Q.1) i i ∈ spectrum K A) ∧
      ∀ i j : Fin m, i ≠ j → ‖(Q⁻¹.1 * A * Q.1) i j‖ < ε :=
  exists_conj_isUpperTriangular_norm_offDiag_lt_of_splits (IsAlgClosed.splits A.charpoly) hε

end SmallOffDiagonal

/-! ### 3. Asymptotic discrete matrix cocycle and multiplicative `q`-orbit bounds -/

section CocycleBounds

private lemma norm_mulVec_apply_le {K : Type*} [NormedField K] {m : ℕ}
    {B : Matrix (Fin m) (Fin m) K} {v : Fin m → K} {S C : ℝ} {k : Fin m}
    (hrow : ∑ j : Fin m, ‖B k j‖ ≤ S) (hv : ∀ j : Fin m, ‖v j‖ ≤ C) (hC : 0 ≤ C) :
    ‖(B *ᵥ v) k‖ ≤ S * C := by
  change ‖∑ j : Fin m, B k j * v j‖ ≤ S * C
  calc ‖∑ j : Fin m, B k j * v j‖
      ≤ ∑ j : Fin m, ‖B k j * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin m, ‖B k j‖ * ‖v j‖ := Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    _ ≤ ∑ j : Fin m, ‖B k j‖ * C :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ = (∑ j : Fin m, ‖B k j‖) * C := (Finset.sum_mul ..).symm
    _ ≤ S * C := mul_le_mul_of_nonneg_right hrow hC

/-- **Asymptotic Discrete Matrix Cocycle Bound (Eventually, Split Spectrum)**: over any nontrivially
normed field `K`, suppose `A : Matrix (Fin m) (Fin m) K` has `A.charpoly.Splits`, `r > 0`, and
`∀ μ ∈ spectrum K A, ‖μ‖ < r`. If `M : ℕ → Matrix (Fin m) (Fin m) K` tends to `A` along `atTop` and
`Z : ℕ → Fin m → K` eventually satisfies `Z (n + 1) = M n *ᵥ Z n`, then there exist `C > 0` and
`N₀ : ℕ` such that `‖Z (N₀ + n) k‖ ≤ C * r ^ n` for all `n : ℕ` and `k : Fin m`. -/
theorem exists_bound_of_eventually_cocycle_tendsto_of_splits
    {K : Type*} [NontriviallyNormedField K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.charpoly.Splits) {r : ℝ} (hr : 0 < r)
    (hspec : ∀ μ ∈ spectrum K A, ‖μ‖ < r)
    {M : ℕ → Matrix (Fin m) (Fin m) K} (hM : Filter.Tendsto M Filter.atTop (nhds A))
    {Z : ℕ → Fin m → K} (hZ : ∀ᶠ n in Filter.atTop, Z (n + 1) = M n *ᵥ Z n) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin m), ‖Z (N₀ + n) k‖ ≤ C * r ^ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, zero_lt_one, 0, fun _ k ↦ k.elim0⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    -- Step 1: Bound the spectral radius `ρ < r` and rescale an upper-triangular conjugate `T`.
    obtain ⟨Q₀, hQ₀_tri, hspec₀, -⟩ := exists_conj_isUpperTriangular_of_splits hA
    let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖(Q₀⁻¹.1 * A * Q₀.1) i i‖
    have hρ_lt : ρ < r := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hspec _ (hspec₀ i)
    let ε : ℝ := r - ρ
    have hε_pos : 0 < ε := sub_pos.mpr hρ_lt
    have hδ_pos : 0 < ε / (2 * (m : ℝ)) := by positivity
    obtain ⟨Q, _, hT_spec, hT_off⟩ :=
      exists_conj_isUpperTriangular_norm_offDiag_lt_of_splits hA hδ_pos
    set T : Matrix (Fin m) (Fin m) K := Q⁻¹.1 * A * Q.1
    have hT_diag_le : ∀ k : Fin m, ‖T k k‖ ≤ ρ := fun k ↦ by
      have hk : T k k ∈ spectrum K (Q₀⁻¹.1 * A * Q₀.1) := by
        rw [spectrum_conj_generalLinearGroup]; exact hT_spec k
      rw [spectrum_of_isUpperTriangular hQ₀_tri] at hk
      obtain ⟨i, hi⟩ := hk; rw [← hi]
      exact Finset.le_sup' (fun i : Fin m ↦ ‖(Q₀⁻¹.1 * A * Q₀.1) i i‖) (Finset.mem_univ i)
    have hT_row : ∀ k : Fin m, ∑ j : Fin m, ‖T k j‖ ≤ ρ + ε / 2 := fun k ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hoff_sum : ∑ j ∈ Finset.univ.erase k, ‖T k j‖ ≤
          ((Finset.univ.erase k).card : ℝ) * (ε / (2 * (m : ℝ))) := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.univ.erase k)
          (fun j ↦ ‖T k j‖) (ε / (2 * (m : ℝ))) fun j hj ↦
            (hT_off k j (Finset.ne_of_mem_erase hj).symm).le
      have hcard_le : ((Finset.univ.erase k).card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase k)).trans_eq (Fintype.card_fin m)
      have hmul_le : ((Finset.univ.erase k).card : ℝ) * (ε / (2 * (m : ℝ))) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right hcard_le hδ_pos.le).trans_eq (by field_simp)
      linarith [hT_diag_le k]
    -- Step 2: Transfer row-sum contraction `≤ r` to conjugated matrices `M' n` for `n ≥ N₀`.
    let M' : ℕ → Matrix (Fin m) (Fin m) K := fun n ↦ Q⁻¹.1 * M n * Q.1
    have hM'_tendsto : Filter.Tendsto M' Filter.atTop (nhds T) :=
      (tendsto_const_nhds.mul hM).mul tendsto_const_nhds
    have hall_ev : ∀ᶠ n in Filter.atTop, ∀ i j : Fin m, ‖M' n i j - T i j‖ < ε / (2 * (m : ℝ)) :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        have htij : Filter.Tendsto (fun n ↦ M' n i j) Filter.atTop (nhds (T i j)) :=
          ((continuous_apply_apply i j).tendsto T).comp hM'_tendsto
        simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp htij (ε / (2 * (m : ℝ))) hδ_pos
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hZ.and hall_ev)
    let W : ℕ → Fin m → K := fun n ↦ Q⁻¹.1 *ᵥ Z n
    have hZ_eq_QW : ∀ n : ℕ, Q.1 *ᵥ W n = Z n := fun n ↦ by
      dsimp [W]; rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have hM'_row : ∀ n ≥ N₀, ∀ k : Fin m, ∑ j : Fin m, ‖M' n k j‖ ≤ r := fun n hn k ↦ by
      have htri_sum : ∑ j : Fin m, ‖M' n k j‖ ≤
          (∑ j : Fin m, ‖T k j‖) + ∑ j : Fin m, ‖M' n k j - T k j‖ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa only [add_sub_cancel] using norm_add_le (T k j) (M' n k j - T k j)
      have hdiff_sum : ∑ j : Fin m, ‖M' n k j - T k j‖ ≤ ε / 2 := by
        have hle := Finset.sum_le_card_nsmul Finset.univ (fun j ↦ ‖M' n k j - T k j‖)
          (ε / (2 * (m : ℝ))) fun j _ ↦ ((hN₀ n hn).2 k j).le
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
        exact hle.trans_eq (by field_simp)
      linarith [hT_row k]
    -- Step 3: Induct on `n` to bound the transformed orbit `W (N₀ + n)` by `A₀ * r ^ n`.
    let A₀ : ℝ := 1 + ∑ j : Fin m, ‖W N₀ j‖
    have hA₀_pos : 0 < A₀ := by
      have hnn : 0 ≤ ∑ j : Fin m, ‖W N₀ j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [A₀]; linarith
    have hW_bound : ∀ (n : ℕ) (k : Fin m), ‖W (N₀ + n) k‖ ≤ A₀ * r ^ n := by
      intro n
      induction n with
      | zero =>
        intro k
        rw [Nat.add_zero, pow_zero, mul_one]
        have hle : ‖W N₀ k‖ ≤ ∑ j : Fin m, ‖W N₀ j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (W N₀ j)) (Finset.mem_univ k)
        dsimp [A₀]; linarith
      | succ n ih =>
        intro k
        have hstep : W (N₀ + (n + 1)) = M' (N₀ + n) *ᵥ W (N₀ + n) := by
          rw [← Nat.add_assoc, show W (N₀ + n + 1) = Q⁻¹.1 *ᵥ Z (N₀ + n + 1) from rfl,
            (hN₀ (N₀ + n) (Nat.le_add_right N₀ n)).1, ← hZ_eq_QW (N₀ + n),
            mulVec_mulVec, mulVec_mulVec]
        rw [hstep]
        have hbn_nn : 0 ≤ A₀ * r ^ n := mul_nonneg hA₀_pos.le (pow_nonneg hr.le n)
        exact (norm_mulVec_apply_le (hM'_row (N₀ + n) (Nat.le_add_right N₀ n) k) ih hbn_nn).trans_eq
          (by rw [pow_succ]; ring)
    -- Step 4: Map the bound back through `Z = Q *ᵥ W`.
    let Qnorm : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, ‖Q.1 i j‖
    have hQnorm_pos : 0 < Qnorm := by
      have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖Q.1 i j‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [Qnorm]; linarith
    refine ⟨Qnorm * A₀, mul_pos hQnorm_pos hA₀_pos, N₀, fun n k ↦ ?_⟩
    rw [← hZ_eq_QW (N₀ + n)]
    have hQrow_le : ∑ j : Fin m, ‖Q.1 k j‖ ≤ Qnorm := by
      have hle : ∑ j : Fin m, ‖Q.1 k j‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖Q.1 i j‖ :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (Q.1 i j))
          (Finset.mem_univ k)
      dsimp [Qnorm]; linarith
    have hbn_nn : 0 ≤ A₀ * r ^ n := mul_nonneg hA₀_pos.le (pow_nonneg hr.le n)
    exact (norm_mulVec_apply_le hQrow_le (hW_bound n) hbn_nn).trans_eq (mul_assoc ..).symm

/-- **Asymptotic Discrete Matrix Cocycle Bound (Eventually, Algebraically Closed Field)**: over any
algebraically closed nontrivially normed field `K` (such as `ℂ`), if `M n → A` along `atTop`,
`r > 0`, `∀ μ ∈ spectrum K A, ‖μ‖ < r`, and `Z (n + 1) = M n *ᵥ Z n` eventually holds, then there
exist `C > 0` and `N₀ : ℕ` with `‖Z (N₀ + n) k‖ ≤ C * r ^ n` for all `n : ℕ` and `k : Fin m`. -/
theorem exists_bound_of_eventually_cocycle_tendsto
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {r : ℝ} (hr : 0 < r)
    (hspec : ∀ μ ∈ spectrum K A, ‖μ‖ < r)
    {M : ℕ → Matrix (Fin m) (Fin m) K} (hM : Filter.Tendsto M Filter.atTop (nhds A))
    {Z : ℕ → Fin m → K} (hZ : ∀ᶠ n in Filter.atTop, Z (n + 1) = M n *ᵥ Z n) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin m), ‖Z (N₀ + n) k‖ ≤ C * r ^ n :=
  exists_bound_of_eventually_cocycle_tendsto_of_splits (IsAlgClosed.splits A.charpoly) hr hspec hM
    hZ

/-- **Asymptotic Discrete Matrix Cocycle Bound**: over any algebraically closed nontrivially normed
field `K` (in particular `K = ℂ`), suppose `A : Matrix (Fin m) (Fin m) K`, `r > 0`, and
`∀ μ ∈ spectrum K A, ‖μ‖ < r`. If `M : ℕ → Matrix (Fin m) (Fin m) K` satisfies
`Filter.Tendsto M Filter.atTop (nhds A)` and `Z : ℕ → Fin m → K` satisfies
`∀ n, Z (n + 1) = M n *ᵥ Z n`, then there exist `C > 0` and `N₀ : ℕ` such that
`‖Z (N₀ + n) k‖ ≤ C * r ^ n` for all `n : ℕ` and `k : Fin m`. -/
theorem exists_bound_of_cocycle_tendsto
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {r : ℝ} (hr : 0 < r)
    (hspec : ∀ μ ∈ spectrum K A, ‖μ‖ < r)
    {M : ℕ → Matrix (Fin m) (Fin m) K} (hM : Filter.Tendsto M Filter.atTop (nhds A))
    {Z : ℕ → Fin m → K} (hZ : ∀ n : ℕ, Z (n + 1) = M n *ᵥ Z n) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin m), ‖Z (N₀ + n) k‖ ≤ C * r ^ n :=
  exists_bound_of_eventually_cocycle_tendsto hr hspec hM (Filter.Eventually.of_forall hZ)

/-- **Asymptotic Reverse Discrete Matrix Cocycle Bound**: over any algebraically closed nontrivially
normed field `K` (in particular `K = ℂ`), suppose `A : Matrix (Fin m) (Fin m) K`, `r > 0`, and
`∀ μ ∈ spectrum K A, r < ‖μ‖`. If `M : ℕ → Matrix (Fin m) (Fin m) K` satisfies
`Filter.Tendsto M Filter.atTop (nhds A)` and `Z : ℕ → Fin m → K` eventually satisfies
`Z n = M n *ᵥ Z (n + 1)`, then there exist `C > 0` and `N₀ : ℕ` such that
`‖Z (N₀ + n) k‖ ≤ C * (r⁻¹) ^ n` for all `n : ℕ` and `k : Fin m`. -/
theorem exists_bound_of_eventually_reverse_cocycle_tendsto
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {r : ℝ} (hr : 0 < r)
    (hspec : ∀ μ ∈ spectrum K A, r < ‖μ‖)
    {M : ℕ → Matrix (Fin m) (Fin m) K} (hM : Filter.Tendsto M Filter.atTop (nhds A))
    {Z : ℕ → Fin m → K} (hZ : ∀ᶠ n in Filter.atTop, Z n = M n *ᵥ Z (n + 1)) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin m), ‖Z (N₀ + n) k‖ ≤ C * (r⁻¹) ^ n := by
  -- Step 1: Triangularize `A` and deduce `A.det ≠ 0` and the spectral bound on `A⁻¹`.
  obtain ⟨Q, hT_tri, hT_spec, -⟩ := exists_conj_isUpperTriangular A
  set T : Matrix (Fin m) (Fin m) K := Q⁻¹.1 * A * Q.1
  have hT_diag_ne : ∀ i : Fin m, T i i ≠ 0 := fun i h0 ↦ by
    have hlt := hspec (T i i) (hT_spec i); rw [h0, norm_zero] at hlt; linarith
  have hT_det_ne : T.det ≠ 0 := by
    rw [det_of_isUpperTriangular hT_tri]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hT_diag_ne i
  have hA_det_ne : A.det ≠ 0 := by
    have hdet_eq : T.det = A.det := by
      dsimp [T]; rw [det_mul, det_mul, mul_right_comm, ← det_mul, Units.inv_mul, det_one, one_mul]
    rwa [← hdet_eq]
  have hA_unit_det : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
  have : Invertible T := Matrix.invertibleOfIsUnitDet T (isUnit_iff_ne_zero.mpr hT_det_ne)
  have hTinv_tri : (T⁻¹).IsUpperTriangular := blockTriangular_inv_of_blockTriangular hT_tri
  have hconj_inv : Q⁻¹.1 * A⁻¹ * Q.1 = T⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc (Q⁻¹.1 * A⁻¹ * Q.1) * T
        = Q⁻¹.1 * A⁻¹ * (Q.1 * Q⁻¹.1) * A * Q.1 := by dsimp [T]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹.1 * (A⁻¹ * A) * Q.1 := by
          rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc Q⁻¹.1 A⁻¹ A]
      _ = 1 := by rw [Matrix.nonsing_inv_mul A hA_unit_det, Matrix.mul_one, Units.inv_mul]
  have hspec_inv : ∀ ν ∈ spectrum K A⁻¹, ‖ν‖ < r⁻¹ := by
    intro ν hν
    rw [← spectrum_conj_generalLinearGroup Q A⁻¹, hconj_inv,
      spectrum_of_isUpperTriangular hTinv_tri] at hν
    obtain ⟨i, hi⟩ := hν
    have hi' : T⁻¹ i i = ν := hi
    have hdiag_inv : T⁻¹ i i = (T i i)⁻¹ :=
      eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hT_tri i)
    rw [← hi', hdiag_inv, norm_inv]; exact inv_strictAnti₀ hr (hspec (T i i) (hT_spec i))
  -- Step 2: Invert the cocycle `Z n = M n *ᵥ Z (n + 1)` eventually and apply forward bound.
  have hcont_inv : ContinuousAt Inv.inv A := by
    refine continuousAt_matrix_inv A ?_
    have hring_inv : (Ring.inverse : K → K) = Inv.inv := funext Ring.inverse_eq_inv
    rw [hring_inv]; exact continuousAt_inv₀ hA_det_ne
  have hMinv_tendsto : Filter.Tendsto (fun n ↦ (M n)⁻¹) Filter.atTop (nhds A⁻¹) :=
    hcont_inv.tendsto.comp hM
  have hMdet_ev : ∀ᶠ n in Filter.atTop, (M n).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto A).comp hM).eventually_ne hA_det_ne
  have hZ_inv : ∀ᶠ n in Filter.atTop, Z (n + 1) = (M n)⁻¹ *ᵥ Z n := by
    filter_upwards [hZ, hMdet_ev] with n hn hdet
    rw [hn, mulVec_mulVec, Matrix.nonsing_inv_mul (M n) (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  exact exists_bound_of_eventually_cocycle_tendsto (inv_pos.mpr hr) hspec_inv hMinv_tendsto hZ_inv

/-- **Multiplicative `q`-Orbit Cocycle Bound (Orbit Limit Form)**: over any algebraically closed
nontrivially normed field `K` (such as `ℂ`), if `B (q ^ n * ξ) → A` as `n → ∞`, `r > 0`,
`∀ μ ∈ spectrum K A, ‖μ‖ < r`, and `Y (q * (q ^ n * ξ)) = B (q ^ n * ξ) *ᵥ Y (q ^ n * ξ)`
eventually holds along `n`, then there exist `C > 0` and `N₀ : ℕ` such that
`‖Y (q ^ (N₀ + n) * ξ) k‖ ≤ C * r ^ n` for all `n : ℕ` and `k : Fin m`. -/
theorem exists_bound_of_mul_cocycle_orbit_tendsto
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {r : ℝ} (hr : 0 < r)
    (hspec : ∀ μ ∈ spectrum K A, ‖μ‖ < r)
    {B : K → Matrix (Fin m) (Fin m) K} {Y : K → Fin m → K} {q ξ : K}
    (hB : Filter.Tendsto (fun n : ℕ ↦ B (q ^ n * ξ)) Filter.atTop (nhds A))
    (hY : ∀ᶠ n : ℕ in Filter.atTop, Y (q * (q ^ n * ξ)) = B (q ^ n * ξ) *ᵥ Y (q ^ n * ξ)) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin m), ‖Y (q ^ (N₀ + n) * ξ) k‖ ≤ C * r ^ n := by
  refine exists_bound_of_eventually_cocycle_tendsto (Z := fun n ↦ Y (q ^ n * ξ)) hr hspec hB ?_
  filter_upwards [hY] with n hn
  simpa only [pow_succ', mul_assoc] using hn

/-- **Multiplicative `q`-Difference Cocycle Bound Near Zero**: over any algebraically closed
nontrivially normed field `K` (such as `ℂ`), suppose `‖q‖ < 1`, `r > 0`,
`∀ μ ∈ spectrum K A, ‖μ‖ < r`, `Filter.Tendsto B (nhds 0) (nhds A)`, and `Y (q * x) = B x *ᵥ Y x`
for `x` in a neighborhood of `0`. Then for any `ξ : K`, there exist `C > 0` and `N₀ : ℕ` such that
`‖Y (q ^ (N₀ + n) * ξ) k‖ ≤ C * r ^ n` for all `n : ℕ` and `k : Fin m`. -/
theorem exists_bound_of_mul_cocycle_nhds_zero
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {r : ℝ} (hr : 0 < r)
    (hspec : ∀ μ ∈ spectrum K A, ‖μ‖ < r)
    {B : K → Matrix (Fin m) (Fin m) K} (hB : Filter.Tendsto B (nhds 0) (nhds A))
    {Y : K → Fin m → K} {q : K} (hq : ‖q‖ < 1)
    (hY : ∀ᶠ x in nhds 0, Y (q * x) = B x *ᵥ Y x) (ξ : K) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin m), ‖Y (q ^ (N₀ + n) * ξ) k‖ ≤ C * r ^ n := by
  have horbit : Filter.Tendsto (fun n : ℕ ↦ q ^ n * ξ) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const ξ
  exact exists_bound_of_mul_cocycle_orbit_tendsto hr hspec (hB.comp horbit) (horbit.eventually hY)

/-- **Power-Law Decay for Sub-Unit Multiplicative `q`-Orbits**: over any algebraically closed
nontrivially normed field `K` (such as `ℂ`), suppose `0 < ‖q‖`, `‖q‖ < 1`, `ξ ≠ 0`, and every
eigenvalue `μ ∈ spectrum K A` satisfies `‖μ‖ < 1`. If `B (q ^ n * ξ) → A` as `n → ∞` and
`Y (q * (q ^ n * ξ)) = B (q ^ n * ξ) *ᵥ Y (q ^ n * ξ)` eventually holds, then there exist
`ε > 0`, `C > 0`, and `M₁ : ℤ` such that `‖Y (q ^ n * ξ) k‖ ≤ C * ‖q ^ n * ξ‖ ^ ε` for every
integer `n ≥ M₁` and every `k : Fin m`. -/
theorem exists_rpow_bound_of_mul_cocycle_orbit_tendsto
    {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hspec : ∀ μ ∈ spectrum K A, ‖μ‖ < 1)
    {B : K → Matrix (Fin m) (Fin m) K} {Y : K → Fin m → K} {q ξ : K}
    (hq_pos : 0 < ‖q‖) (hq_lt : ‖q‖ < 1) (hξ : ξ ≠ 0)
    (hB : Filter.Tendsto (fun n : ℕ ↦ B (q ^ n * ξ)) Filter.atTop (nhds A))
    (hY : ∀ᶠ n : ℕ in Filter.atTop, Y (q * (q ^ n * ξ)) = B (q ^ n * ξ) *ᵥ Y (q ^ n * ξ)) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ C > 0, ∃ M₁ : ℤ, ∀ n : ℤ, M₁ ≤ n → ∀ k : Fin m,
      ‖Y (q ^ n * ξ) k‖ ≤ C * ‖q ^ n * ξ‖ ^ ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, 0, fun _ _ k ↦ k.elim0⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    -- Step 1: Choose `r ∈ (ρ, 1)` and `ε > 0` such that `‖q‖ ^ ε = r`.
    obtain ⟨Q₀, hQ₀_tri, hspec₀, -⟩ := exists_conj_isUpperTriangular A
    let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖(Q₀⁻¹.1 * A * Q₀.1) i i‖
    have hρ_nn : 0 ≤ ρ :=
      le_trans (norm_nonneg _)
        (Finset.le_sup' (fun i : Fin m ↦ ‖(Q₀⁻¹.1 * A * Q₀.1) i i‖)
          (Finset.mem_univ ⟨0, hm_pos⟩))
    have hρ_lt : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hspec _ (hspec₀ i)
    let r : ℝ := (1 + ρ) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt_one : r < 1 := by dsimp [r]; linarith
    have hρ_lt_r : ρ < r := by dsimp [r]; linarith
    let ε : ℝ := Real.log r / Real.log ‖q‖
    have hlog_q_neg : Real.log ‖q‖ < 0 := Real.log_neg hq_pos hq_lt
    have hlog_r_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt_one
    have hε_pos : 0 < ε := div_pos_of_neg_of_neg hlog_r_neg hlog_q_neg
    have hq_rpow : ‖q‖ ^ ε = r := by
      rw [Real.rpow_def_of_pos hq_pos]; dsimp [ε]
      rw [mul_div_cancel₀ _ hlog_q_neg.ne, Real.exp_log hr_pos]
    have hspec_r : ∀ μ ∈ spectrum K A, ‖μ‖ < r := by
      intro μ hμ
      rw [← spectrum_conj_generalLinearGroup Q₀ A, spectrum_of_isUpperTriangular hQ₀_tri] at hμ
      obtain ⟨i, rfl⟩ := hμ
      exact lt_of_le_of_lt
        (Finset.le_sup' (fun i : Fin m ↦ ‖(Q₀⁻¹.1 * A * Q₀.1) i i‖) (Finset.mem_univ i)) hρ_lt_r
    -- Step 2: Apply the exponential orbit bound at rate `r = ‖q‖ ^ ε` and rescale.
    obtain ⟨C₀, hC₀_pos, N₀, hN₀⟩ :=
      exists_bound_of_mul_cocycle_orbit_tendsto hr_pos hspec_r hB hY
    have hbase_pos : 0 < ‖q ^ N₀ * ξ‖ := by
      rw [norm_mul, norm_pow]; exact mul_pos (pow_pos hq_pos N₀) (norm_pos_iff.mpr hξ)
    have hbase_rpow_pos : 0 < ‖q ^ N₀ * ξ‖ ^ ε := Real.rpow_pos_of_pos hbase_pos ε
    refine ⟨ε, hε_pos, C₀ * (‖q ^ N₀ * ξ‖ ^ ε)⁻¹,
      mul_pos hC₀_pos (inv_pos.mpr hbase_rpow_pos), (N₀ : ℤ), fun n hn k ↦ ?_⟩
    let d : ℕ := (n - (N₀ : ℤ)).toNat
    have hn_eq : ((N₀ + d : ℕ) : ℤ) = n := by omega
    rw [← hn_eq, zpow_natCast]
    have hnorm_split : ‖q ^ (N₀ + d) * ξ‖ = ‖q ^ N₀ * ξ‖ * ‖q‖ ^ d := by
      rw [pow_add, mul_assoc, mul_comm (q ^ d) ξ, ← mul_assoc, norm_mul, norm_pow]
    have hrpow_split : ‖q ^ (N₀ + d) * ξ‖ ^ ε = ‖q ^ N₀ * ξ‖ ^ ε * r ^ d := by
      rw [hnorm_split, Real.mul_rpow hbase_pos.le (pow_nonneg hq_pos.le d),
        ← Real.rpow_natCast ‖q‖ d, ← Real.rpow_mul hq_pos.le, mul_comm (d : ℝ) ε,
        Real.rpow_mul hq_pos.le, Real.rpow_natCast, hq_rpow]
    calc ‖Y (q ^ (N₀ + d) * ξ) k‖
        ≤ C₀ * r ^ d := hN₀ d k
      _ = (C₀ * (‖q ^ N₀ * ξ‖ ^ ε)⁻¹) * (‖q ^ N₀ * ξ‖ ^ ε * r ^ d) := by
          rw [mul_assoc, ← mul_assoc (‖q ^ N₀ * ξ‖ ^ ε)⁻¹, inv_mul_cancel₀ hbase_rpow_pos.ne',
            one_mul]
      _ = (C₀ * (‖q ^ N₀ * ξ‖ ^ ε)⁻¹) * ‖q ^ (N₀ + d) * ξ‖ ^ ε := by rw [hrpow_split]

end CocycleBounds

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section FinTwoWitnesses

private lemma isUpperTriangular_finTwo_of_apply {R : Type*} [Zero R] {M : Matrix (Fin 2) (Fin 2) R}
    (h10 : M 1 0 = 0) : M.IsUpperTriangular := by
  intro i j hji
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hji).elim
  · exact (Nat.not_lt_zero 1 hji).elim
  · exact h10
  · exact (lt_irrefl _ hji).elim

private lemma spectrum_finTwo_of_isUpperTriangular_diag_eq {K : Type*} [Field K]
    {T : Matrix (Fin 2) (Fin 2) K} (hT : T.IsUpperTriangular) {μ₀ : K}
    (h00 : T 0 0 = μ₀) (h11 : T 1 1 = μ₀) : spectrum K T = {μ₀} := by
  ext μ
  rw [spectrum_of_isUpperTriangular hT]
  simp only [Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hμ ↦ ⟨0, h00.trans hμ.symm⟩⟩
  fin_cases i
  · exact hi.symm.trans h00
  · exact hi.symm.trans h11

/-- The defective `2 × 2` complex Jordan block with eigenvalue `1 / 2` and off-diagonal entry
`1`. -/
@[expose]
noncomputable def jordanHalfFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), 1], ![0, 1 / 2]]

/-- Definitional characterization of `PaperLib.Matrix.jordanHalfFinTwo`. -/
theorem jordanHalfFinTwo_def :
    jordanHalfFinTwo = Matrix.of ![![(1 / 2 : ℂ), 1], ![0, 1 / 2]] := rfl

@[simp] theorem jordanHalfFinTwo_zero_zero : jordanHalfFinTwo 0 0 = 1 / 2 := rfl

@[simp] theorem jordanHalfFinTwo_zero_one : jordanHalfFinTwo 0 1 = 1 := rfl

@[simp] theorem jordanHalfFinTwo_one_zero : jordanHalfFinTwo 1 0 = 0 := rfl

@[simp] theorem jordanHalfFinTwo_one_one : jordanHalfFinTwo 1 1 = 1 / 2 := rfl

/-- `PaperLib.Matrix.jordanHalfFinTwo` is upper triangular. -/
theorem isUpperTriangular_jordanHalfFinTwo : jordanHalfFinTwo.IsUpperTriangular :=
  isUpperTriangular_finTwo_of_apply rfl

/-- The characteristic polynomial of `PaperLib.Matrix.jordanHalfFinTwo` is
`(X - C (1 / 2)) ^ 2`. -/
theorem charpoly_jordanHalfFinTwo :
    jordanHalfFinTwo.charpoly = (X - C (1 / 2 : ℂ)) ^ 2 := by
  rw [charpoly_of_isUpperTriangular jordanHalfFinTwo isUpperTriangular_jordanHalfFinTwo,
    Fin.prod_univ_two, jordanHalfFinTwo_zero_zero, jordanHalfFinTwo_one_one, sq]

/-- The complex spectrum of `PaperLib.Matrix.jordanHalfFinTwo` is the singleton `{1 / 2}`. -/
theorem spectrum_jordanHalfFinTwo : spectrum ℂ jordanHalfFinTwo = {(1 / 2 : ℂ)} :=
  spectrum_finTwo_of_isUpperTriangular_diag_eq isUpperTriangular_jordanHalfFinTwo rfl rfl

/-- **Non-diagonalizability of `jordanHalfFinTwo`**: for every invertible matrix
`Q : Matrix.GeneralLinearGroup (Fin 2) ℂ`, the conjugate `Q⁻¹.1 * jordanHalfFinTwo * Q.1` is not
diagonal, witnessing that diagonalization cannot replace upper-triangular similarity. -/
theorem not_isDiag_conj_jordanHalfFinTwo (Q : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ¬(Q⁻¹.1 * jordanHalfFinTwo * Q.1).IsDiag := by
  intro hD
  set D : Matrix (Fin 2) (Fin 2) ℂ := Q⁻¹.1 * jordanHalfFinTwo * Q.1
  have hD_tri : D.IsUpperTriangular := fun i j hji ↦ hD (ne_of_gt hji)
  have hD_diag : ∀ i : Fin 2, D i i = 1 / 2 := fun i ↦ by
    have hmem : D i i ∈ spectrum ℂ jordanHalfFinTwo := by
      rw [← spectrum_conj_generalLinearGroup Q jordanHalfFinTwo]
      exact diag_mem_spectrum_of_isUpperTriangular hD_tri i
    rwa [spectrum_jordanHalfFinTwo, Set.mem_singleton_iff] at hmem
  have hD_scalar : D = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hD_diag i]
    · simp [hD hij, hij]
  have hJ_scalar : jordanHalfFinTwo = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc jordanHalfFinTwo
        = (Q.1 * Q⁻¹.1) * jordanHalfFinTwo * (Q.1 * Q⁻¹.1) := by
            rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = Q.1 * D * Q⁻¹.1 := by dsimp [D]; simp only [Matrix.mul_assoc]
      _ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hD_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
  have h01 := congr_fun (congr_fun hJ_scalar 0) 1
  norm_num [jordanHalfFinTwo_zero_one] at h01

/-- **Explicit `ε`-off-diagonal rescaling of `jordanHalfFinTwo`**: although
`‖jordanHalfFinTwo 0 1‖ = 1`, for every `ε > 0` there is an explicit positive scalar unit `δ : ℂˣ`
such that conjugating `jordanHalfFinTwo` by `diagPowGL 2 δ` preserves both diagonal entries `1 / 2`
while reducing all off-diagonal entries to norm strictly less than `ε`. -/
theorem conj_diagPowGL_jordanHalfFinTwo_offDiag_lt {ε : ℝ} (hε : 0 < ε) :
    ‖jordanHalfFinTwo 0 1‖ = 1 ∧
      ∃ δ : ℂˣ,
        ((diagPowGL 2 δ)⁻¹.1 * jordanHalfFinTwo * (diagPowGL 2 δ).1).IsUpperTriangular ∧
        (∀ i : Fin 2,
          ((diagPowGL 2 δ)⁻¹.1 * jordanHalfFinTwo * (diagPowGL 2 δ).1) i i = 1 / 2) ∧
        ∀ i j : Fin 2, i ≠ j →
          ‖((diagPowGL 2 δ)⁻¹.1 * jordanHalfFinTwo * (diagPowGL 2 δ).1) i j‖ < ε := by
  refine ⟨by simp, ?_⟩
  let η : ℝ := min 1 (ε / 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hε)
  have hη_lt_ε : η < ε := (min_le_right 1 (ε / 2)).trans_lt (half_lt_self hε)
  let δ : ℂˣ := Units.mk0 (η : ℂ) (Complex.ofReal_ne_zero.mpr hη_pos.ne')
  refine ⟨δ, IsUpperTriangular.conj_diagPowGL isUpperTriangular_jordanHalfFinTwo δ, fun i ↦ ?_,
    ?_⟩
  · rw [conj_diagPowGL_diag]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · rw [Fin.eq_zero j]; rfl
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_two]
      refine ⟨fun h ↦ (h rfl).elim, fun _ ↦ ?_⟩
      rw [conj_diagPowGL_apply]
      simp only [Fin.val_zero, pow_zero, one_mul, jordanHalfFinTwo_zero_one, Fin.val_one, pow_one]
      have hδval : (δ : ℂ) = (η : ℂ) := rfl
      rw [hδval, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      exact hη_lt_ε
    · rw [Fin.forall_fin_two]
      refine ⟨fun _ ↦ ?_, fun h ↦ (h rfl).elim⟩
      rw [conj_diagPowGL_apply]
      simp [hε]

/-- **Non-autonomous perturbed Jordan cocycle witness**: the sequence
`M n = jordanHalfFinTwo + ((n + 1 : ℂ)⁻¹) • 1` converges to the non-diagonalizable Jordan block
`jordanHalfFinTwo`, and the discrete cocycle starting at `![1, 1]` decays at geometric rate
`(3 / 4) ^ n`. -/
theorem exists_bound_perturbed_jordanHalfFinTwo_cocycle :
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun n ↦ jordanHalfFinTwo + ((n + 1 : ℂ)⁻¹) • 1
    let Z : ℕ → Fin 2 → ℂ := fun n ↦ Nat.rec (![1, 1]) (fun k v ↦ M k *ᵥ v) n
    Filter.Tendsto M Filter.atTop (nhds jordanHalfFinTwo) ∧
      (∀ n : ℕ, Z (n + 1) = M n *ᵥ Z n) ∧
      ∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin 2), ‖Z (N₀ + n) k‖ ≤ C * (3 / 4 : ℝ) ^ n := by
  intro M Z
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
  have hM : Filter.Tendsto M Filter.atTop (nhds jordanHalfFinTwo) := by
    have hsmul : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        Filter.atTop (nhds 0) := by
      simpa only [zero_smul] using
        Filter.Tendsto.smul hinv (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    simpa only [M, add_zero] using tendsto_const_nhds.add hsmul
  have hspec : ∀ μ ∈ spectrum ℂ jordanHalfFinTwo, ‖μ‖ < (3 / 4 : ℝ) := by
    intro μ hμ
    rw [spectrum_jordanHalfFinTwo, Set.mem_singleton_iff] at hμ
    subst hμ; norm_num
  exact ⟨hM, fun _ ↦ rfl, exists_bound_of_cocycle_tendsto (by norm_num) hspec hM (fun _ ↦ rfl)⟩

/-- The defective `2 × 2` unipotent Jordan block `[[1, 1], [0, 1]]` with eigenvalue `1`. -/
@[expose]
def jordanOneFinTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![0, 1]]

/-- Definitional characterization of `PaperLib.Matrix.jordanOneFinTwo`. -/
theorem jordanOneFinTwo_def : jordanOneFinTwo = Matrix.of ![![(1 : ℂ), 1], ![0, 1]] := rfl

@[simp] theorem jordanOneFinTwo_zero_zero : jordanOneFinTwo 0 0 = 1 := rfl

@[simp] theorem jordanOneFinTwo_zero_one : jordanOneFinTwo 0 1 = 1 := rfl

@[simp] theorem jordanOneFinTwo_one_zero : jordanOneFinTwo 1 0 = 0 := rfl

@[simp] theorem jordanOneFinTwo_one_one : jordanOneFinTwo 1 1 = 1 := rfl

/-- `PaperLib.Matrix.jordanOneFinTwo` is upper triangular. -/
theorem isUpperTriangular_jordanOneFinTwo : jordanOneFinTwo.IsUpperTriangular :=
  isUpperTriangular_finTwo_of_apply rfl

/-- The complex spectrum of `PaperLib.Matrix.jordanOneFinTwo` is `{1}`, so every eigenvalue has
modulus `1`. -/
theorem spectrum_jordanOneFinTwo : spectrum ℂ jordanOneFinTwo = {(1 : ℂ)} :=
  spectrum_finTwo_of_isUpperTriangular_diag_eq isUpperTriangular_jordanOneFinTwo rfl rfl

/-- **Sharpness of the strict spectral inequality `‖μ‖ < r`**: for `jordanOneFinTwo`, every
eigenvalue satisfies `‖μ‖ = 1 ≤ 1`, yet the autonomous cocycle `Z n = ![n, 1]` satisfies
`Z (n + 1) = jordanOneFinTwo *ᵥ Z n` and violates `‖Z (N₀ + n) k‖ ≤ C * 1 ^ n` for every `C > 0`
and `N₀ : ℕ`. -/
theorem not_exists_bound_one_jordanOneFinTwo_cocycle :
    let Z : ℕ → Fin 2 → ℂ := fun n ↦ ![(n : ℂ), 1]
    (∀ μ ∈ spectrum ℂ jordanOneFinTwo, ‖μ‖ = 1) ∧
      (∀ n : ℕ, Z (n + 1) = jordanOneFinTwo *ᵥ Z n) ∧
      ¬∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin 2), ‖Z (N₀ + n) k‖ ≤ C * (1 : ℝ) ^ n := by
  intro Z
  refine ⟨fun μ hμ ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [spectrum_jordanOneFinTwo, Set.mem_singleton_iff] at hμ
    rw [hμ, norm_one]
  · ext i
    fin_cases i <;> simp [Z, mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨C, _, N₀, hbound⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h0 := hbound n 0
    simp only [Z, Matrix.cons_val_zero, Complex.norm_natCast, one_pow, mul_one] at h0
    have hn_le : (n : ℝ) ≤ ((N₀ + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n N₀
    linarith

/-- **Failure of sub-unit geometric decay at `‖μ‖ = 1`**: even for the diagonal identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℂ` (whose eigenvalues have `‖μ‖ = 1`), the constant cocycle
`Z n = ![1, 0]` admits no bound `C * r ^ n` for any `0 < r < 1`. -/
theorem not_exists_sub_unit_bound_one_finTwo {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    let Z : ℕ → Fin 2 → ℂ := fun _ ↦ ![1, 0]
    (∀ μ ∈ spectrum ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), ‖μ‖ = 1) ∧
      (∀ n : ℕ, Z (n + 1) = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Z n) ∧
      ¬∃ C > 0, ∃ N₀ : ℕ, ∀ (n : ℕ) (k : Fin 2), ‖Z (N₀ + n) k‖ ≤ C * r ^ n := by
  intro Z
  refine ⟨fun μ hμ ↦ ?_, fun _ ↦ (one_mulVec _).symm, ?_⟩
  · have htri : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsUpperTriangular := blockTriangular_one
    rw [spectrum_of_isUpperTriangular htri] at hμ
    obtain ⟨i, rfl⟩ := hμ
    simp
  · rintro ⟨C, _, _, hbound⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ C * r ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁).const_mul C
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    have h0 := hbound n 0
    simp only [Z, Matrix.cons_val_zero, norm_one] at h0
    linarith

end FinTwoWitnesses

end PaperLib.Matrix
