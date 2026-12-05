/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneModule
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor

/-!
# Jordan Matrix Pairs, Frobenius Conventions, and Monodromy Step Weights

This module develops explicit matrix realizations of Weil–Deligne pairs `(Φ, N)` on standard
nilpotent Jordan blocks (`TauCeti.superdiagonalShift`), reconciles the arithmetic
(`Φ N = q N Φ`) and geometric (`q Φ N = N Φ`) Frobenius conventions under reversal conjugation
(`PaperLib.Matrix.reversal`) and Frobenius inversion (`Φ ↦ Φ⁻¹`), bridges valid pairs to
`PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WDRep`, and formalizes Jordan
partitions together with integer monodromy step weights `k_r = 2r - (m - 1)` under standard Lean
axioms.

## Main declarations

* `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.jordanKernelVec`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.jordanLastVec`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.jordanSubdiagShift`:
  standard kernel basis vectors and subdiagonal shift transpose of `TauCeti.superdiagonalShift`.
* `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.arithJordanFrobMatrix`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.geomJordanFrobMatrix`:
  arithmetic and geometric diagonal Jordan Frobenius matrices.
* `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneMatrixPair`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.IsArithWeilDelignePair`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.IsGeomWeilDelignePair`:
  matrix Weil–Deligne pairs with explicit residue invertibility `(d.residueCard : K) ≠ 0`,
  `steinbergArithMatrixPair`, `steinbergGeomMatrixPair`, direct sums, and `WDRep` realizations.
* `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.IsJordanPartition`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.IsInMonodromyWeightRange`,
  `PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.monodromyStepWeight`:
  Jordan partitions with `Equiv.Perm` invariance, symmetric monodromy step weights, multiset
  negation symmetry, and exact correspondence with graded pieces of `specialMonodromy`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, LNM **349** (1973).
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. **33**, Part 2 (1979), 3–26.
* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS **52** (1980), 137–252.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013).
-/

public section

open scoped BigOperators Matrix
open Polynomial

namespace PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep

/-! ### 1. Superdiagonal and Subdiagonal Shift Kernels, Powers, and Trace Vanishing -/

/-- Standard first basis vector `e_0 ∈ K^n` spanning the kernel of `TauCeti.superdiagonalShift n`.
-/
@[expose]
def jordanKernelVec (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Zero K] [One K] : Fin n → K :=
  Pi.single ⟨0, hn⟩ 1

/-- Standard last basis vector `e_{n-1} ∈ K^n` spanning the kernel of the subdiagonal shift. -/
@[expose]
def jordanLastVec (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Zero K] [One K] : Fin n → K :=
  Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1

/-- Subdiagonal nilpotent Jordan shift matrix `(TauCeti.superdiagonalShift n)ᵀ`. -/
@[expose]
def jordanSubdiagShift (n : ℕ) (K : Type*) [Zero K] [One K] : Matrix (Fin n) (Fin n) K :=
  (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K)ᵀ

/-- Entry formula for `jordanSubdiagShift`: `1` iff `(j : ℕ) + 1 = (i : ℕ)`, else `0`. -/
theorem jordanSubdiagShift_apply (n : ℕ) (K : Type*) [Zero K] [One K] (i j : Fin n) :
    jordanSubdiagShift n K i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  rw [jordanSubdiagShift, Matrix.transpose_apply, TauCeti.superdiagonalShift_apply]
  congr 1
  exact propext eq_comm

/-- Sharp nilpotency threshold: `(TauCeti.superdiagonalShift n) ^ k ≠ 0` whenever `k < n` over a
nontrivial semiring. -/
theorem superdiagonalShift_pow_lt_ne_zero {n k : ℕ} (K : Type*) [Semiring K] [Nontrivial K]
    (hk : k < n) : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ k ≠ 0 := by
  intro hzero
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hk⟩
  let j₀ : Fin n := ⟨k, hk⟩
  have hentry : ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ k) i₀ j₀ = 0 := by
    rw [hzero, Matrix.zero_apply]
  rw [PaperLib.Matrix.superdiagonalShift_pow_apply] at hentry
  have hcond : (i₀ : ℕ) + k = (j₀ : ℕ) := by simp [i₀, j₀]
  simp only [hcond, ↓reduceIte] at hentry
  exact one_ne_zero hentry

/-- For `1 ≤ n` over a nontrivial semiring, `(TauCeti.superdiagonalShift n) ^ (n - 1) ≠ 0`. -/
theorem superdiagonalShift_pow_pred_ne_zero {n : ℕ} (K : Type*) [Semiring K] [Nontrivial K]
    (hn : 1 ≤ n) : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ (n - 1) ≠ 0 :=
  superdiagonalShift_pow_lt_ne_zero K (Nat.sub_lt hn Nat.one_pos)

/-- Every positive power `k ≥ 1` of `TauCeti.superdiagonalShift n` has trace `0`. -/
theorem superdiagonalShift_pow_trace_eq_zero {n k : ℕ} (K : Type*) [Semiring K] (hk : 1 ≤ k) :
    Matrix.trace ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ k) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, PaperLib.Matrix.superdiagonalShift_pow_apply]
  have hne : ¬ (i : ℕ) + k = (i : ℕ) := by omega
  simp only [hne, ↓reduceIte]

/-- Over a nontrivial semiring with `1 ≤ n`, `jordanKernelVec n hn K` is nonzero and killed by
`TauCeti.superdiagonalShift n`. -/
theorem superdiagonalShift_mulVec_jordanKernelVec {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Semiring K]
    [Nontrivial K] :
    (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ jordanKernelVec n hn K = 0 ∧
      jordanKernelVec n hn K ≠ 0 := by
  refine ⟨funext fun i => ?_, fun hzero => ?_⟩
  · have hmul :
        ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ jordanKernelVec n hn K) i =
          (((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ 1) *ᵥ
            jordanKernelVec n hn K) i := by
      rw [pow_one]
    rw [hmul, PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply]
    split_ifs with hlt
    · exact Pi.single_eq_of_ne (M := fun _ : Fin n => K) (fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega) 1
    · rfl
  · have hz := congrFun hzero ⟨0, hn⟩
    simp [jordanKernelVec] at hz

/-- Exact 1-dimensional kernel characterization of `TauCeti.superdiagonalShift n`:
`N *ᵥ v = 0 ↔ ∀ j : Fin n, 1 ≤ (j : ℕ) → v j = 0`. -/
theorem superdiagonalShift_mulVec_eq_zero_iff {n : ℕ} {K : Type*} [Semiring K] (v : Fin n → K) :
    (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ v = 0 ↔
      ∀ j : Fin n, 1 ≤ (j : ℕ) → v j = 0 := by
  have hentry : ∀ i : Fin n,
      ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ v) i =
        if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else 0 := fun i => by
    have hpow :
        ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ v) i =
          (((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) ^ 1) *ᵥ v) i := by
      rw [pow_one]
    rw [hpow, PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply]
  constructor
  · intro hv j hj
    have hj_pos : 1 ≤ (j : ℕ) := hj
    let i : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    have hi := congrFun hv i
    rw [hentry i] at hi
    have hlt : (i : ℕ) + 1 < n := by simp [i]; omega
    simp only [hlt, ↓reduceDIte] at hi
    have hij : (⟨(i : ℕ) + 1, hlt⟩ : Fin n) = j := Fin.ext (by simp [i]; omega)
    simpa [hij] using hi
  · intro hzero
    ext i
    rw [hentry i]
    split_ifs with hlt
    · exact hzero ⟨(i : ℕ) + 1, hlt⟩ (Nat.le_add_left 1 (i : ℕ))
    · rfl

/-- Reversing coordinates sends `jordanKernelVec n hn K` to `jordanLastVec n hn K`. -/
theorem reversal_mulVec_jordanKernelVec {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Semiring K] :
    PaperLib.Matrix.reversal n K *ᵥ jordanKernelVec n hn K = jordanLastVec n hn K := by
  rw [PaperLib.Matrix.reversal_mulVec]
  ext i
  simp only [Function.comp_apply, jordanKernelVec, jordanLastVec, Pi.single_apply]
  congr 1
  apply propext
  have hrev_eq : ∀ a : Fin n, a = ⟨0, hn⟩ ↔ (a : ℕ) = 0 := fun a => Fin.ext_iff
  have hlast_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ↔ (i : ℕ) = n - 1 := Fin.ext_iff
  rw [hrev_eq i.rev, hlast_eq, Fin.val_rev]
  have hi := i.isLt
  omega

/-- Over a nontrivial semiring with `1 ≤ n`, `jordanLastVec n hn K` is nonzero and in the kernel of
`jordanSubdiagShift n K`. -/
theorem subdiagonalShift_mulVec_jordanLastVec {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Semiring K]
    [Nontrivial K] :
    jordanSubdiagShift n K *ᵥ jordanLastVec n hn K = 0 ∧ jordanLastVec n hn K ≠ 0 := by
  refine ⟨?_, fun hzero => ?_⟩
  · have hrev : jordanSubdiagShift n K =
        PaperLib.Matrix.reversal n K *
          (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *
          PaperLib.Matrix.reversal n K :=
      (PaperLib.Matrix.reversal_mul_superdiagonalShift_mul_reversal n K).symm
    have hrev_inv : PaperLib.Matrix.reversal n K *ᵥ jordanLastVec n hn K =
        jordanKernelVec n hn K := by
      rw [← reversal_mulVec_jordanKernelVec hn K, Matrix.mulVec_mulVec,
        PaperLib.Matrix.reversal_mul_self, Matrix.one_mulVec]
    rw [hrev, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrev_inv,
      (superdiagonalShift_mulVec_jordanKernelVec hn K).1, Matrix.mulVec_zero]
  · have hz := congrFun hzero ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    simp [jordanLastVec] at hz

/-- Exact 1-dimensional kernel characterization of `jordanSubdiagShift n K`:
`Nᵀ *ᵥ v = 0 ↔ ∀ j : Fin n, (j : ℕ) + 1 < n → v j = 0`. -/
theorem subdiagonalShift_mulVec_eq_zero_iff {n : ℕ} {K : Type*} [Semiring K] (v : Fin n → K) :
    jordanSubdiagShift n K *ᵥ v = 0 ↔ ∀ j : Fin n, (j : ℕ) + 1 < n → v j = 0 := by
  have hrev : jordanSubdiagShift n K *ᵥ v =
      PaperLib.Matrix.reversal n K *ᵥ
        ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ (v ∘ Fin.rev)) := by
    have hr : jordanSubdiagShift n K =
        PaperLib.Matrix.reversal n K *
          (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *
          PaperLib.Matrix.reversal n K :=
      (PaperLib.Matrix.reversal_mul_superdiagonalShift_mul_reversal n K).symm
    rw [hr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [PaperLib.Matrix.reversal_mulVec v]
  rw [hrev]
  constructor
  · intro hv j hj
    have hv0 : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ (v ∘ Fin.rev) = 0 := by
      have h1 := congrArg (PaperLib.Matrix.reversal n K *ᵥ ·) hv
      rwa [Matrix.mulVec_mulVec, PaperLib.Matrix.reversal_mul_self, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    have hmem := (superdiagonalShift_mulVec_eq_zero_iff (v ∘ Fin.rev)).mp hv0 j.rev (by
      rw [Fin.val_rev]; omega)
    simpa [Function.comp_apply, Fin.rev_rev] using hmem
  · intro hzero
    have hv0 : (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *ᵥ (v ∘ Fin.rev) = 0 :=
      (superdiagonalShift_mulVec_eq_zero_iff (v ∘ Fin.rev)).mpr fun r hr =>
        hzero r.rev (by rw [Fin.val_rev]; have := r.isLt; omega)
    rw [hv0, Matrix.mulVec_zero]

/-! ### 2. Arithmetic and Geometric Jordan Frobenius Matrices and Duality -/

/-- Arithmetic Jordan Frobenius matrix `diag(μ q^{n - 1}, ..., μ)` satisfying `Φ N = q (N Φ)`
with `N = TauCeti.superdiagonalShift n`. -/
@[expose]
def arithJordanFrobMatrix (n q : ℕ) {K : Type*} [Semiring K] (μ : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i : Fin n => μ * (q : K) ^ ((Fin.rev i : Fin n) : ℕ)

/-- Diagonal entry formula for `arithJordanFrobMatrix`. -/
theorem arithJordanFrobMatrix_apply_same (n q : ℕ) {K : Type*} [Semiring K] (μ : K) (i : Fin n) :
    arithJordanFrobMatrix n q μ i i = μ * (q : K) ^ ((Fin.rev i : Fin n) : ℕ) := by
  simp [arithJordanFrobMatrix]

/-- Geometric Jordan Frobenius matrix `diag(μ, μ q, ..., μ q^{n - 1})` satisfying
`q (Φ N) = N Φ` with `N = TauCeti.superdiagonalShift n`. -/
@[expose]
def geomJordanFrobMatrix (n q : ℕ) {K : Type*} [Semiring K] (μ : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i : Fin n => μ * (q : K) ^ (i : ℕ)

/-- Diagonal entry formula for `geomJordanFrobMatrix`. -/
theorem geomJordanFrobMatrix_apply_same (n q : ℕ) {K : Type*} [Semiring K] (μ : K) (i : Fin n) :
    geomJordanFrobMatrix n q μ i i = μ * (q : K) ^ (i : ℕ) := by
  simp [geomJordanFrobMatrix]

/-- Arithmetic commutation on a superdiagonal Jordan block: `Φ N = q (N Φ)`. -/
theorem arithJordanFrobMatrix_comm_superdiagonalShift (n q : ℕ) {K : Type*} [CommSemiring K]
    (μ : K) :
    arithJordanFrobMatrix n q μ * (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) =
      (q : K) • ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) *
        arithJordanFrobMatrix n q μ) := by
  ext i j
  rw [arithJordanFrobMatrix, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    smul_eq_mul, TauCeti.superdiagonalShift_apply]
  split_ifs with h
  · have hrev : ((Fin.rev i : Fin n) : ℕ) = ((Fin.rev j : Fin n) : ℕ) + 1 := by
      have hi := i.isLt; have hj := j.isLt
      simp only [Fin.val_rev]; omega
    rw [hrev, pow_succ]
    ring
  · ring

/-- In the arithmetic convention, `arithJordanFrobMatrix` scales `jordanKernelVec` (spanning
`ker (superdiagonalShift n)`) by the highest Frobenius eigenvalue `μ q^{n - 1}`. -/
theorem arithJordanFrobMatrix_mulVec_jordanKernelVec {n : ℕ} (hn : 1 ≤ n) (q : ℕ) {K : Type*}
    [CommSemiring K] (μ : K) :
    arithJordanFrobMatrix n q μ *ᵥ jordanKernelVec n hn K =
      (μ * (q : K) ^ (n - 1)) • jordanKernelVec n hn K := by
  ext i
  rw [arithJordanFrobMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, jordanKernelVec]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp [Fin.val_rev]
  · simp [Pi.single_eq_of_ne hi]

/-- Geometric commutation on a superdiagonal Jordan block: `q (Φ N) = N Φ`. -/
theorem geomJordanFrobMatrix_comm_superdiagonalShift (n q : ℕ) {K : Type*} [CommSemiring K]
    (μ : K) :
    (q : K) • (geomJordanFrobMatrix n q μ *
        (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K)) =
      (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) K) * geomJordanFrobMatrix n q μ := by
  ext i j
  rw [Matrix.smul_apply, geomJordanFrobMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, TauCeti.superdiagonalShift_apply]
  split_ifs with h
  · rw [h, pow_succ]; ring
  · ring

/-- In the geometric convention on `superdiagonalShift n`, `geomJordanFrobMatrix` scales
`jordanKernelVec` (spanning `ker (superdiagonalShift n)`) by the lowest eigenvalue `μ`. -/
theorem geomJordanFrobMatrix_mulVec_jordanKernelVec {n : ℕ} (hn : 1 ≤ n) (q : ℕ) {K : Type*}
    [CommSemiring K] (μ : K) :
    geomJordanFrobMatrix n q μ *ᵥ jordanKernelVec n hn K = μ • jordanKernelVec n hn K := by
  ext i
  rw [geomJordanFrobMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, jordanKernelVec]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp
  · simp [Pi.single_eq_of_ne hi]

/-- On `jordanLastVec` (spanning `ker (jordanSubdiagShift n)`), `geomJordanFrobMatrix` scales by
the highest weight `μ q^{n - 1}`. -/
theorem geomJordanFrobMatrix_mulVec_jordanLastVec {n : ℕ} (hn : 1 ≤ n) (q : ℕ) {K : Type*}
    [CommSemiring K] (μ : K) :
    geomJordanFrobMatrix n q μ *ᵥ jordanLastVec n hn K =
      (μ * (q : K) ^ (n - 1)) • jordanLastVec n hn K := by
  ext i
  rw [geomJordanFrobMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, jordanLastVec]
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hi
    simp
  · simp [Pi.single_eq_of_ne hi]

/-- Anti-diagonal reversal conjugates `geomJordanFrobMatrix n q μ` to
`arithJordanFrobMatrix n q μ`. -/
theorem reversal_mul_geomJordanFrobMatrix_mul_reversal (n q : ℕ) {K : Type*} [Semiring K]
    (μ : K) :
    PaperLib.Matrix.reversal n K * geomJordanFrobMatrix n q μ * PaperLib.Matrix.reversal n K =
      arithJordanFrobMatrix n q μ := by
  rw [PaperLib.Matrix.reversal_mul_mul_reversal]
  ext i j
  rw [Matrix.submatrix_apply, geomJordanFrobMatrix, arithJordanFrobMatrix, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.rev_inj.mp h1) h2
  · subst h2; exact absurd rfl h1
  · rfl

/-- Anti-diagonal reversal conjugates `arithJordanFrobMatrix n q μ` to
`geomJordanFrobMatrix n q μ`. -/
theorem reversal_mul_arithJordanFrobMatrix_mul_reversal (n q : ℕ) {K : Type*} [Semiring K]
    (μ : K) :
    PaperLib.Matrix.reversal n K * arithJordanFrobMatrix n q μ * PaperLib.Matrix.reversal n K =
      geomJordanFrobMatrix n q μ := by
  have hrev := reversal_mul_geomJordanFrobMatrix_mul_reversal n q μ (K := K)
  rw [← hrev]
  calc
    PaperLib.Matrix.reversal n K * (PaperLib.Matrix.reversal n K *
        geomJordanFrobMatrix n q μ * PaperLib.Matrix.reversal n K) * PaperLib.Matrix.reversal n K
        = (PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K) *
            geomJordanFrobMatrix n q μ *
            (PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K) := by
          simp only [Matrix.mul_assoc]
    _ = geomJordanFrobMatrix n q μ := by
          rw [PaperLib.Matrix.reversal_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Determinant formula for `geomJordanFrobMatrix n q μ`. -/
theorem geomJordanFrobMatrix_det_eq (n q : ℕ) {K : Type*} [CommRing K] (μ : K) :
    (geomJordanFrobMatrix n q μ).det = ∏ i : Fin n, μ * (q : K) ^ (i : ℕ) := by
  rw [geomJordanFrobMatrix, Matrix.det_diagonal]

/-- Determinant formula for `arithJordanFrobMatrix n q μ`, equal to `geomJordanFrobMatrix`. -/
theorem arithJordanFrobMatrix_det_eq (n q : ℕ) {K : Type*} [CommRing K] (μ : K) :
    (arithJordanFrobMatrix n q μ).det = ∏ i : Fin n, μ * (q : K) ^ (i : ℕ) := by
  rw [arithJordanFrobMatrix, Matrix.det_diagonal]
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin n => μ * (q : K) ^ (i : ℕ))

/-- `geomJordanFrobMatrix n q μ` has unit determinant over any field when `(q : K) ≠ 0` and
`μ ≠ 0`. -/
theorem geomJordanFrobMatrix_det_isUnit (n : ℕ) {q : ℕ} {K : Type*} [Field K]
    (hq : (q : K) ≠ 0) {μ : K} (hμ : μ ≠ 0) : IsUnit (geomJordanFrobMatrix n q μ).det := by
  rw [geomJordanFrobMatrix_det_eq]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  exact mul_ne_zero hμ (pow_ne_zero _ hq)

/-- `arithJordanFrobMatrix n q μ` has unit determinant over any field when `(q : K) ≠ 0` and
`μ ≠ 0`. -/
theorem arithJordanFrobMatrix_det_isUnit (n : ℕ) {q : ℕ} {K : Type*} [Field K]
    (hq : (q : K) ≠ 0) {μ : K} (hμ : μ ≠ 0) : IsUnit (arithJordanFrobMatrix n q μ).det := by
  rw [arithJordanFrobMatrix_det_eq]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  exact mul_ne_zero hμ (pow_ne_zero _ hq)

/-- Characteristic polynomial of `geomJordanFrobMatrix n q μ`. -/
theorem geomJordanFrobMatrix_charpoly (n q : ℕ) {K : Type*} [CommRing K] (μ : K) :
    (geomJordanFrobMatrix n q μ).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ * (q : K) ^ (i : ℕ))) := by
  rw [geomJordanFrobMatrix, Matrix.charpoly_diagonal]

/-- Characteristic polynomial of `arithJordanFrobMatrix n q μ`, matching
`geomJordanFrobMatrix_charpoly`. -/
theorem arithJordanFrobMatrix_charpoly (n q : ℕ) {K : Type*} [CommRing K] (μ : K) :
    (arithJordanFrobMatrix n q μ).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ * (q : K) ^ (i : ℕ))) := by
  rw [arithJordanFrobMatrix, Matrix.charpoly_diagonal]
  exact Equiv.prod_comp Fin.revPerm
    (fun i : Fin n => Polynomial.X - Polynomial.C (μ * (q : K) ^ (i : ℕ)))

/-! ### 3. Weil–Deligne Matrix Pairs, Conventions, `WDRep` Bridge, and Direct Sums -/

/-- Pure-data matrix carrier for an `n`-dimensional Weil–Deligne pair `(Φ, N)` over `K` at
residue cardinality `residueCard`. -/
structure WeilDeligneMatrixPair (n : ℕ) (K : Type*) where
  /-- Residue field cardinality `q_w` at the non-archimedean place `w`. -/
  residueCard : ℕ
  /-- Frobenius matrix `Φ ∈ Mat_{n × n}(K)`. -/
  frobMat : Matrix (Fin n) (Fin n) K
  /-- Nilpotent monodromy matrix `N ∈ Mat_{n × n}(K)`. -/
  monodromyMat : Matrix (Fin n) (Fin n) K

/-- Extensionality for `WeilDeligneMatrixPair`. -/
@[ext]
theorem weilDeligneMatrixPair_ext {n : ℕ} {K : Type*} {d₁ d₂ : WeilDeligneMatrixPair n K}
    (hq : d₁.residueCard = d₂.residueCard) (hΦ : d₁.frobMat = d₂.frobMat)
    (hN : d₁.monodromyMat = d₂.monodromyMat) : d₁ = d₂ := by
  cases d₁; cases d₂; subst hq hΦ hN; rfl

/-- Arithmetic Weil–Deligne matrix-pair validity (`Φ N = q (N Φ)`), including
`(d.residueCard : K) ≠ 0` (`ℓ ≠ p`) so positive-characteristic pairs do not collapse to `N = 0`.
-/
@[expose]
def IsArithWeilDelignePair {n : ℕ} {K : Type*} [Field K]
    (d : WeilDeligneMatrixPair n K) : Prop :=
  2 ≤ d.residueCard ∧ (d.residueCard : K) ≠ 0 ∧ IsUnit d.frobMat.det ∧
    d.monodromyMat ^ n = 0 ∧
    d.frobMat * d.monodromyMat = (d.residueCard : K) • (d.monodromyMat * d.frobMat)

/-- Geometric Weil–Deligne matrix-pair validity (`q (Φ N) = N Φ`), including
`(d.residueCard : K) ≠ 0`. -/
@[expose]
def IsGeomWeilDelignePair {n : ℕ} {K : Type*} [Field K]
    (d : WeilDeligneMatrixPair n K) : Prop :=
  2 ≤ d.residueCard ∧ (d.residueCard : K) ≠ 0 ∧ IsUnit d.frobMat.det ∧
    d.monodromyMat ^ n = 0 ∧
    (d.residueCard : K) • (d.frobMat * d.monodromyMat) = d.monodromyMat * d.frobMat

/-- Reversal conjugation of a matrix Weil–Deligne pair `(Φ, N) ↦ (R_n Φ R_n, R_n N R_n)`. -/
@[expose]
def WeilDeligneMatrixPair.reversalConj {n : ℕ} {K : Type*} [Semiring K]
    (d : WeilDeligneMatrixPair n K) : WeilDeligneMatrixPair n K :=
  { residueCard := d.residueCard,
    frobMat := PaperLib.Matrix.reversal n K * d.frobMat * PaperLib.Matrix.reversal n K,
    monodromyMat := PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K }

/-- Reversal conjugation is an involution on `WeilDeligneMatrixPair n K`. -/
@[simp]
theorem WeilDeligneMatrixPair.reversalConj_reversalConj {n : ℕ} {K : Type*} [Semiring K]
    (d : WeilDeligneMatrixPair n K) : d.reversalConj.reversalConj = d := by
  dsimp [WeilDeligneMatrixPair.reversalConj]
  refine weilDeligneMatrixPair_ext rfl ?_ ?_ <;>
  · simp only [Matrix.mul_assoc]
    rw [PaperLib.Matrix.reversal_mul_self, Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rw [PaperLib.Matrix.reversal_mul_self, Matrix.one_mul]

/-- Frobenius inversion `(q, Φ, N) ↦ (q, Φ⁻¹, N)` exchanging arithmetic and geometric
conventions. -/
@[expose]
noncomputable def WeilDeligneMatrixPair.invertFrob {n : ℕ} {K : Type*} [CommRing K]
    (d : WeilDeligneMatrixPair n K) : WeilDeligneMatrixPair n K :=
  { residueCard := d.residueCard, frobMat := d.frobMat⁻¹, monodromyMat := d.monodromyMat }

/-- Arithmetic Steinberg matrix pair `(q, arithJordanFrobMatrix n q μ, superdiagonalShift n)`. -/
@[expose]
def steinbergArithMatrixPair (n q : ℕ) {K : Type*} [Semiring K] (μ : K) :
    WeilDeligneMatrixPair n K :=
  { residueCard := q, frobMat := arithJordanFrobMatrix n q μ,
    monodromyMat := TauCeti.superdiagonalShift n }

/-- Geometric Steinberg matrix pair `(q, geomJordanFrobMatrix n q μ, superdiagonalShift n)`. -/
@[expose]
def steinbergGeomMatrixPair (n q : ℕ) {K : Type*} [Semiring K] (μ : K) :
    WeilDeligneMatrixPair n K :=
  { residueCard := q, frobMat := geomJordanFrobMatrix n q μ,
    monodromyMat := TauCeti.superdiagonalShift n }

/-- Block-diagonal direct sum of two Weil–Deligne matrix pairs on `Fin (n₁ + n₂)`. -/
@[expose]
def weilDeligneDirectSumMatrixPair {n₁ n₂ : ℕ} {K : Type*} [Zero K]
    (d₁ : WeilDeligneMatrixPair n₁ K) (d₂ : WeilDeligneMatrixPair n₂ K) :
    WeilDeligneMatrixPair (n₁ + n₂) K :=
  { residueCard := d₁.residueCard,
    frobMat := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat),
    monodromyMat := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat) }

namespace IsArithWeilDelignePair

section Basic
variable {n : ℕ} {K : Type*} [Field K] {d : WeilDeligneMatrixPair n K}

theorem residueCard_ne_zero (hd : IsArithWeilDelignePair d) : (d.residueCard : K) ≠ 0 := hd.2.1

theorem det_frob_ne_zero (hd : IsArithWeilDelignePair d) : d.frobMat.det ≠ 0 := hd.2.2.1.ne_zero

/-- Iterated arithmetic commutation law `Φ N^k = q^k (N^k Φ)`. -/
theorem frob_mul_monodromy_pow (hd : IsArithWeilDelignePair d) (k : ℕ) :
    d.frobMat * (d.monodromyMat ^ k) =
      ((d.residueCard : K) ^ k) • ((d.monodromyMat ^ k) * d.frobMat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      d.frobMat * (d.monodromyMat ^ (k + 1))
          = (d.frobMat * d.monodromyMat ^ k) * d.monodromyMat := by
              rw [pow_succ, Matrix.mul_assoc]
      _ = (((d.residueCard : K) ^ k) • (d.monodromyMat ^ k * d.frobMat)) * d.monodromyMat := by
              rw [ih]
      _ = ((d.residueCard : K) ^ k) • (d.monodromyMat ^ k * (d.frobMat * d.monodromyMat)) := by
              rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((d.residueCard : K) ^ k) •
            (d.monodromyMat ^ k * ((d.residueCard : K) • (d.monodromyMat * d.frobMat))) := by
              rw [hd.2.2.2.2]
      _ = ((d.residueCard : K) ^ (k + 1)) • ((d.monodromyMat ^ (k + 1)) * d.frobMat) := by
              rw [Matrix.mul_smul, smul_smul, pow_succ (d.monodromyMat),
                pow_succ (d.residueCard : K), Matrix.mul_assoc]

/-- Endomorphism formulation via `Matrix.toLin'` on `Fin n → K`. -/
theorem endomorphism_laws (hd : IsArithWeilDelignePair d) :
    IsUnit (LinearMap.det (Matrix.toLin' d.frobMat)) ∧
      (Matrix.toLin' d.monodromyMat) ^ n = 0 ∧
      Matrix.toLin' d.frobMat ∘ₗ Matrix.toLin' d.monodromyMat =
        (d.residueCard : K) • (Matrix.toLin' d.monodromyMat ∘ₗ Matrix.toLin' d.frobMat) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.det_toLin']; exact hd.2.2.1
  · rw [← Matrix.toLin'_pow, hd.2.2.2.1, map_zero]
  · rw [← Matrix.toLin'_mul, hd.2.2.2.2, map_smul, Matrix.toLin'_mul]

/-- Frobenius inversion is involutive on valid arithmetic Weil–Deligne pairs. -/
theorem invertFrob_invertFrob (hd : IsArithWeilDelignePair d) :
    d.invertFrob.invertFrob = d := by
  refine weilDeligneMatrixPair_ext rfl ?_ rfl
  exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hd.2.2.1)

/-- Frobenius inversion maps a valid arithmetic Weil–Deligne pair to a valid geometric pair. -/
theorem invertFrob_isGeom (hd : IsArithWeilDelignePair d) :
    IsGeomWeilDelignePair d.invertFrob := by
  refine ⟨hd.1, hd.2.1, ?_, hd.2.2.2.1, ?_⟩
  · rw [WeilDeligneMatrixPair.invertFrob, Matrix.det_nonsing_inv]
    obtain ⟨u, hu⟩ := hd.2.2.1
    rw [← hu, Ring.inverse_unit]
    exact Units.isUnit u⁻¹
  · have hmul : d.frobMat⁻¹ * (d.frobMat * d.monodromyMat) * d.frobMat⁻¹ =
        d.frobMat⁻¹ * ((d.residueCard : K) • (d.monodromyMat * d.frobMat)) * d.frobMat⁻¹ := by
      rw [hd.2.2.2.2]
    have hL : d.frobMat⁻¹ * (d.frobMat * d.monodromyMat) * d.frobMat⁻¹ =
        d.monodromyMat * d.frobMat⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd.2.2.1, Matrix.one_mul]
    have hR : d.frobMat⁻¹ * ((d.residueCard : K) • (d.monodromyMat * d.frobMat)) * d.frobMat⁻¹ =
        (d.residueCard : K) • (d.frobMat⁻¹ * d.monodromyMat) := by
      rw [Matrix.mul_assoc d.frobMat⁻¹ ((d.residueCard : K) • (d.monodromyMat * d.frobMat))
          d.frobMat⁻¹,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc d.monodromyMat d.frobMat d.frobMat⁻¹,
        Matrix.mul_nonsing_inv _ hd.2.2.1, Matrix.mul_one]
    change (d.residueCard : K) • (d.frobMat⁻¹ * d.monodromyMat) = d.monodromyMat * d.frobMat⁻¹
    exact hR.symm.trans (hmul.symm.trans hL)

/-- Anti-diagonal reversal conjugation preserves arithmetic Weil–Deligne pairs. -/
theorem reversalConj_preserves (hd : IsArithWeilDelignePair d) :
    IsArithWeilDelignePair d.reversalConj := by
  have hR_unit : IsUnit (PaperLib.Matrix.reversal n K).det := by
    have hmul : (PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K).det = (1 : K) := by
      rw [PaperLib.Matrix.reversal_mul_self, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)
  refine ⟨hd.1, hd.2.1, ?_, ?_, ?_⟩
  · dsimp [WeilDeligneMatrixPair.reversalConj]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hR_unit.mul hd.2.2.1).mul hR_unit
  · dsimp [WeilDeligneMatrixPair.reversalConj]
    have hpow : ∀ k : ℕ,
        (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) ^ k =
          PaperLib.Matrix.reversal n K * d.monodromyMat ^ k * PaperLib.Matrix.reversal n K := by
      intro k
      induction k with
      | zero => simp [PaperLib.Matrix.reversal_mul_self]
      | succ k ih =>
        calc
          (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) ^ (k + 1)
              = (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) ^ k *
                  (PaperLib.Matrix.reversal n K * d.monodromyMat *
                    PaperLib.Matrix.reversal n K) :=
                pow_succ _ _
          _ = (PaperLib.Matrix.reversal n K * d.monodromyMat ^ k * PaperLib.Matrix.reversal n K) *
                (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) := by
                rw [ih]
          _ = PaperLib.Matrix.reversal n K * d.monodromyMat ^ (k + 1) *
                PaperLib.Matrix.reversal n K := by
                have ha : PaperLib.Matrix.reversal n K * d.monodromyMat ^ k *
                    PaperLib.Matrix.reversal n K *
                    (PaperLib.Matrix.reversal n K * d.monodromyMat *
                      PaperLib.Matrix.reversal n K) =
                    PaperLib.Matrix.reversal n K * (d.monodromyMat ^ k *
                      ((PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K) *
                        d.monodromyMat)) * PaperLib.Matrix.reversal n K := by
                  simp only [Matrix.mul_assoc]
                rw [ha, PaperLib.Matrix.reversal_mul_self, Matrix.one_mul, ← pow_succ]
    rw [hpow n, hd.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · dsimp [WeilDeligneMatrixPair.reversalConj]
    have hL : (PaperLib.Matrix.reversal n K * d.frobMat * PaperLib.Matrix.reversal n K) *
        (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) =
        PaperLib.Matrix.reversal n K * (d.frobMat * d.monodromyMat) *
          PaperLib.Matrix.reversal n K := by
      have ha : PaperLib.Matrix.reversal n K * d.frobMat * PaperLib.Matrix.reversal n K *
          (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) =
          PaperLib.Matrix.reversal n K * (d.frobMat *
            ((PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K) * d.monodromyMat)) *
            PaperLib.Matrix.reversal n K := by
        simp only [Matrix.mul_assoc]
      rw [ha, PaperLib.Matrix.reversal_mul_self, Matrix.one_mul]
    have hR : (PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K) *
        (PaperLib.Matrix.reversal n K * d.frobMat * PaperLib.Matrix.reversal n K) =
        PaperLib.Matrix.reversal n K * (d.monodromyMat * d.frobMat) *
          PaperLib.Matrix.reversal n K := by
      have ha : PaperLib.Matrix.reversal n K * d.monodromyMat * PaperLib.Matrix.reversal n K *
          (PaperLib.Matrix.reversal n K * d.frobMat * PaperLib.Matrix.reversal n K) =
          PaperLib.Matrix.reversal n K * (d.monodromyMat *
            ((PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K) * d.frobMat)) *
            PaperLib.Matrix.reversal n K := by
        simp only [Matrix.mul_assoc]
      rw [ha, PaperLib.Matrix.reversal_mul_self, Matrix.one_mul]
    rw [hL, hR, hd.2.2.2.2, Matrix.mul_smul, Matrix.smul_mul]

/-- Bridge from an arithmetic Weil–Deligne matrix pair to `WDRep K ν (Fin n → K)` with norm
character `ν(ofAdd 1) = q`. -/
@[expose]
noncomputable def toWDRep (hd : IsArithWeilDelignePair d) :
    WDRep K (MonoidHom.mk' (fun z : Multiplicative ℤ =>
      (Units.mk0 (d.residueCard : K) hd.residueCard_ne_zero) ^ Multiplicative.toAdd z)
      (fun _ _ => by simp [zpow_add])) (Fin n → K) := by
  let uΦ : (Matrix (Fin n) (Fin n) K)ˣ := Matrix.nonsingInvUnit d.frobMat hd.2.2.1
  let eΦ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    ⟨Matrix.toLin' d.frobMat, Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1,
      fun v => by
        change (Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1 ∘ₗ
          Matrix.toLin' uΦ.1) v = v
        rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one]; rfl,
      fun v => by
        change (Matrix.toLin' uΦ.1 ∘ₗ
          Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1) v = v
        rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one]; rfl⟩
  let rho : Multiplicative ℤ →* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    { toFun := fun z => eΦ ^ Multiplicative.toAdd z
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }
  refine WDRep.ofConj rho (Matrix.toLin' d.monodromyMat) (fun w => ?_) ⟨n, by
    rw [← Matrix.toLin'_pow, hd.2.2.2.1, map_zero]⟩
  have hstep : eΦ.conj (Matrix.toLin' d.monodromyMat) =
      (d.residueCard : K) • Matrix.toLin' d.monodromyMat := by
    have hcomp : Matrix.toLin' d.frobMat ∘ₗ Matrix.toLin' d.monodromyMat ∘ₗ
        Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1 =
        (d.residueCard : K) • Matrix.toLin' d.monodromyMat := by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.mul_assoc, hd.2.2.2.2,
        Matrix.smul_mul, Matrix.mul_assoc]
      have hid : (uΦ : Matrix (Fin n) (Fin n) K) *
          (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1 = 1 := Units.mul_inv uΦ
      change Matrix.toLin' ((d.residueCard : K) • (d.monodromyMat *
        ((uΦ : Matrix (Fin n) (Fin n) K) * (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1))) = _
      rw [hid, Matrix.mul_one, map_smul]
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun hcomp v
  have hconj_comp : ∀ (a b : (Fin n → K) ≃ₗ[K] (Fin n → K)) (f : Module.End K (Fin n → K)),
      (a * b).conj f = a.conj (b.conj f) := fun a b f => by
    ext v i; simp [LinearEquiv.conj_apply_apply]; rfl
  have hconj_id : (1 : (Fin n → K) ≃ₗ[K] (Fin n → K)).conj (Matrix.toLin' d.monodromyMat) =
      Matrix.toLin' d.monodromyMat := by
    ext v i; rfl
  have hinv : eΦ⁻¹.conj (Matrix.toLin' d.monodromyMat) =
      (d.residueCard : K)⁻¹ • Matrix.toLin' d.monodromyMat := by
    have h1 : (eΦ⁻¹ * eΦ).conj (Matrix.toLin' d.monodromyMat) =
        eΦ⁻¹.conj ((d.residueCard : K) • Matrix.toLin' d.monodromyMat) := by
      rw [hconj_comp, hstep]
    rw [inv_mul_cancel, hconj_id, map_smul] at h1
    have h2 := congrArg ((d.residueCard : K)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hd.residueCard_ne_zero, one_smul] at h2
    exact h2.symm
  have hconj_zpow : ∀ z : ℤ, (eΦ ^ z).conj (Matrix.toLin' d.monodromyMat) =
      ((d.residueCard : K) ^ z) • Matrix.toLin' d.monodromyMat := by
    intro z
    induction z using Int.induction_on with
    | zero => simpa using hconj_id
    | succ k ih =>
      rw [zpow_add, zpow_one, hconj_comp, hstep, map_smul, ih, smul_smul, mul_comm,
        ← zpow_add_one₀ hd.residueCard_ne_zero]
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hconj_comp, hinv, map_smul, ih, smul_smul,
        ← zpow_neg_one (d.residueCard : K), mul_comm ((d.residueCard : K) ^ (-1 : ℤ)),
        ← zpow_add₀ hd.residueCard_ne_zero]
  have hw := hconj_zpow (Multiplicative.toAdd w)
  change (rho w).conj (Matrix.toLin' d.monodromyMat) = _
  dsimp [rho]
  rw [hw]
  congr 1
  simp [Units.val_zpow_eq_zpow_val]

/-- Monodromy linear endomorphism of `hd.toWDRep` is `Matrix.toLin' d.monodromyMat`. -/
@[simp]
theorem toWDRep_monodromy (hd : IsArithWeilDelignePair d) :
    hd.toWDRep.monodromy = Matrix.toLin' d.monodromyMat := rfl

/-- Generator Frobenius linear endomorphism of `hd.toWDRep` is `Matrix.toLin' d.frobMat`. -/
@[simp]
theorem toWDRep_rho_ofAdd_one (hd : IsArithWeilDelignePair d) :
    (hd.toWDRep.rho (Multiplicative.ofAdd 1) : Module.End K (Fin n → K)) =
      Matrix.toLin' d.frobMat := rfl

end Basic

end IsArithWeilDelignePair

namespace IsGeomWeilDelignePair

section Basic
variable {n : ℕ} {K : Type*} [Field K] {d : WeilDeligneMatrixPair n K}

theorem residueCard_ne_zero (hd : IsGeomWeilDelignePair d) : (d.residueCard : K) ≠ 0 := hd.2.1

theorem det_frob_ne_zero (hd : IsGeomWeilDelignePair d) : d.frobMat.det ≠ 0 := hd.2.2.1.ne_zero

/-- Iterated geometric commutation law `q^k (Φ N^k) = N^k Φ`. -/
theorem frob_mul_monodromy_pow (hd : IsGeomWeilDelignePair d) (k : ℕ) :
    ((d.residueCard : K) ^ k) • (d.frobMat * (d.monodromyMat ^ k)) =
      (d.monodromyMat ^ k) * d.frobMat := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul_eq : d.frobMat * d.monodromyMat ^ (k + 1) =
        (d.frobMat * d.monodromyMat) * d.monodromyMat ^ k := by
      rw [pow_succ' d.monodromyMat, ← Matrix.mul_assoc]
    calc
      ((d.residueCard : K) ^ (k + 1)) • (d.frobMat * (d.monodromyMat ^ (k + 1)))
          = ((d.residueCard : K) ^ k) • ((d.residueCard : K) •
              ((d.frobMat * d.monodromyMat) * d.monodromyMat ^ k)) := by
              rw [pow_succ (d.residueCard : K), hmul_eq, ← smul_smul]
      _ = ((d.residueCard : K) ^ k) • ((d.monodromyMat * d.frobMat) * d.monodromyMat ^ k) := by
              rw [← Matrix.smul_mul, hd.2.2.2.2]
      _ = d.monodromyMat * (((d.residueCard : K) ^ k) • (d.frobMat * d.monodromyMat ^ k)) := by
              rw [Matrix.mul_assoc, Matrix.mul_smul]
      _ = (d.monodromyMat ^ (k + 1)) * d.frobMat := by
              rw [ih, pow_succ', Matrix.mul_assoc]

/-- Endomorphism formulation via `Matrix.toLin'` on `Fin n → K`. -/
theorem endomorphism_laws (hd : IsGeomWeilDelignePair d) :
    IsUnit (LinearMap.det (Matrix.toLin' d.frobMat)) ∧
      (Matrix.toLin' d.monodromyMat) ^ n = 0 ∧
      (d.residueCard : K) • (Matrix.toLin' d.frobMat ∘ₗ Matrix.toLin' d.monodromyMat) =
        Matrix.toLin' d.monodromyMat ∘ₗ Matrix.toLin' d.frobMat := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.det_toLin']; exact hd.2.2.1
  · rw [← Matrix.toLin'_pow, hd.2.2.2.1, map_zero]
  · rw [← Matrix.toLin'_mul, ← map_smul, hd.2.2.2.2, Matrix.toLin'_mul]

/-- Frobenius inversion is involutive on valid geometric Weil–Deligne pairs. -/
theorem invertFrob_invertFrob (hd : IsGeomWeilDelignePair d) :
    d.invertFrob.invertFrob = d := by
  refine weilDeligneMatrixPair_ext rfl ?_ rfl
  exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hd.2.2.1)

/-- Frobenius inversion maps a valid geometric Weil–Deligne pair to a valid arithmetic pair. -/
theorem invertFrob_isArith (hd : IsGeomWeilDelignePair d) :
    IsArithWeilDelignePair d.invertFrob := by
  refine ⟨hd.1, hd.2.1, ?_, hd.2.2.2.1, ?_⟩
  · rw [WeilDeligneMatrixPair.invertFrob, Matrix.det_nonsing_inv]
    obtain ⟨u, hu⟩ := hd.2.2.1
    rw [← hu, Ring.inverse_unit]
    exact Units.isUnit u⁻¹
  · have hmul : d.frobMat⁻¹ * ((d.residueCard : K) • (d.frobMat * d.monodromyMat)) * d.frobMat⁻¹ =
        d.frobMat⁻¹ * (d.monodromyMat * d.frobMat) * d.frobMat⁻¹ := by
      rw [hd.2.2.2.2]
    have hL : d.frobMat⁻¹ * ((d.residueCard : K) • (d.frobMat * d.monodromyMat)) * d.frobMat⁻¹ =
        (d.residueCard : K) • (d.monodromyMat * d.frobMat⁻¹) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hd.2.2.1, Matrix.one_mul]
    have hR : d.frobMat⁻¹ * (d.monodromyMat * d.frobMat) * d.frobMat⁻¹ =
        d.frobMat⁻¹ * d.monodromyMat := by
      rw [Matrix.mul_assoc (d.frobMat⁻¹) (d.monodromyMat * d.frobMat) d.frobMat⁻¹,
        Matrix.mul_assoc d.monodromyMat d.frobMat d.frobMat⁻¹,
        Matrix.mul_nonsing_inv _ hd.2.2.1, Matrix.mul_one]
    change d.frobMat⁻¹ * d.monodromyMat = (d.residueCard : K) • (d.monodromyMat * d.frobMat⁻¹)
    exact hR.symm.trans (hmul.symm.trans hL)

/-- Anti-diagonal reversal conjugation preserves geometric Weil–Deligne pairs. -/
theorem reversalConj_preserves (hd : IsGeomWeilDelignePair d) :
    IsGeomWeilDelignePair d.reversalConj := by
  have harith : IsArithWeilDelignePair d.invertFrob.reversalConj :=
    hd.invertFrob_isArith.reversalConj_preserves
  have hrev_inv : d.reversalConj.frobMat * d.invertFrob.reversalConj.frobMat = 1 := by
    dsimp [WeilDeligneMatrixPair.reversalConj, WeilDeligneMatrixPair.invertFrob]
    calc
      (PaperLib.Matrix.reversal n K * d.frobMat * PaperLib.Matrix.reversal n K) *
          (PaperLib.Matrix.reversal n K * d.frobMat⁻¹ * PaperLib.Matrix.reversal n K)
          = PaperLib.Matrix.reversal n K * (d.frobMat *
              ((PaperLib.Matrix.reversal n K * PaperLib.Matrix.reversal n K) * d.frobMat⁻¹)) *
              PaperLib.Matrix.reversal n K := by simp only [Matrix.mul_assoc]
      _ = PaperLib.Matrix.reversal n K * (d.frobMat * d.frobMat⁻¹) *
            PaperLib.Matrix.reversal n K := by
            rw [PaperLib.Matrix.reversal_mul_self, Matrix.one_mul]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hd.2.2.1, Matrix.mul_one,
              PaperLib.Matrix.reversal_mul_self]
  have hfrob : d.reversalConj.frobMat = d.invertFrob.reversalConj.frobMat⁻¹ := by
    have h1 : d.invertFrob.reversalConj.frobMat⁻¹ = d.reversalConj.frobMat :=
      Matrix.inv_eq_left_inv hrev_inv
    exact h1.symm
  have heq : d.reversalConj = d.invertFrob.reversalConj.invertFrob :=
    weilDeligneMatrixPair_ext rfl hfrob rfl
  rw [heq]
  exact harith.invertFrob_isGeom

/-- Bridge from a geometric Weil–Deligne matrix pair to `WDRep K ν (Fin n → K)` with norm
character `ν(ofAdd 1) = q⁻¹` (matching `WeilDeligneModule`). -/
@[expose]
noncomputable def toWDRep (hd : IsGeomWeilDelignePair d) :
    WDRep K (MonoidHom.mk' (fun z : Multiplicative ℤ =>
      (Units.mk0 (d.residueCard : K) hd.residueCard_ne_zero)⁻¹ ^ Multiplicative.toAdd z)
      (fun _ _ => by simp [zpow_add])) (Fin n → K) := by
  let uΦ : (Matrix (Fin n) (Fin n) K)ˣ := Matrix.nonsingInvUnit d.frobMat hd.2.2.1
  let eΦ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    ⟨Matrix.toLin' d.frobMat, Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1,
      fun v => by
        change (Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1 ∘ₗ
          Matrix.toLin' uΦ.1) v = v
        rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one]; rfl,
      fun v => by
        change (Matrix.toLin' uΦ.1 ∘ₗ
          Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1) v = v
        rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one]; rfl⟩
  let rho : Multiplicative ℤ →* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    { toFun := fun z => eΦ ^ Multiplicative.toAdd z
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }
  refine WDRep.ofConj rho (Matrix.toLin' d.monodromyMat) (fun w => ?_) ⟨n, by
    rw [← Matrix.toLin'_pow, hd.2.2.2.1, map_zero]⟩
  have hstep : eΦ.conj (Matrix.toLin' d.monodromyMat) =
      (d.residueCard : K)⁻¹ • Matrix.toLin' d.monodromyMat := by
    have hmul : d.frobMat * (d.monodromyMat * (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1) =
        (d.residueCard : K)⁻¹ • d.monodromyMat := by
      have h0 : (d.residueCard : K) • (d.frobMat *
          (d.monodromyMat * (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1)) = d.monodromyMat := by
        have hinv_r : d.frobMat * (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1 = 1 :=
          Units.mul_inv uΦ
        rw [← Matrix.mul_assoc, ← Matrix.smul_mul, hd.2.2.2.2, Matrix.mul_assoc, hinv_r,
          Matrix.mul_one]
      have h1 := congrArg ((d.residueCard : K)⁻¹ • ·) h0
      rwa [smul_smul, inv_mul_cancel₀ hd.residueCard_ne_zero, one_smul] at h1
    have hcomp : Matrix.toLin' d.frobMat ∘ₗ Matrix.toLin' d.monodromyMat ∘ₗ
        Matrix.toLin' (uΦ⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1 =
        (d.residueCard : K)⁻¹ • Matrix.toLin' d.monodromyMat := by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hmul, map_smul]
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun hcomp v
  have hconj_comp : ∀ (a b : (Fin n → K) ≃ₗ[K] (Fin n → K)) (f : Module.End K (Fin n → K)),
      (a * b).conj f = a.conj (b.conj f) := fun a b f => by
    ext v i; simp [LinearEquiv.conj_apply_apply]; rfl
  have hconj_id : (1 : (Fin n → K) ≃ₗ[K] (Fin n → K)).conj (Matrix.toLin' d.monodromyMat) =
      Matrix.toLin' d.monodromyMat := by
    ext v i; rfl
  have hqinv : (d.residueCard : K)⁻¹ ≠ 0 := inv_ne_zero hd.residueCard_ne_zero
  have hinv : eΦ⁻¹.conj (Matrix.toLin' d.monodromyMat) =
      (d.residueCard : K) • Matrix.toLin' d.monodromyMat := by
    have h1 : (eΦ⁻¹ * eΦ).conj (Matrix.toLin' d.monodromyMat) =
        eΦ⁻¹.conj ((d.residueCard : K)⁻¹ • Matrix.toLin' d.monodromyMat) := by
      rw [hconj_comp, hstep]
    rw [inv_mul_cancel, hconj_id, map_smul] at h1
    have h2 := congrArg ((d.residueCard : K) • ·) h1
    rw [smul_smul, mul_inv_cancel₀ hd.residueCard_ne_zero, one_smul] at h2
    exact h2.symm
  have hconj_zpow : ∀ z : ℤ, (eΦ ^ z).conj (Matrix.toLin' d.monodromyMat) =
      (((d.residueCard : K)⁻¹) ^ z) • Matrix.toLin' d.monodromyMat := by
    intro z
    induction z using Int.induction_on with
    | zero => simpa using hconj_id
    | succ k ih =>
      rw [zpow_add, zpow_one, hconj_comp, hstep, map_smul, ih, smul_smul, mul_comm,
        ← zpow_add_one₀ hqinv]
    | pred k ih =>
      have hpow : (d.residueCard : K) * (d.residueCard : K)⁻¹ ^ (-(k : ℤ)) =
          (d.residueCard : K)⁻¹ ^ (-(k : ℤ) + -1) := by
        rw [← sub_eq_add_neg, zpow_sub_one₀ hqinv, mul_comm]
        congr 1
        exact (inv_inv (d.residueCard : K)).symm
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hconj_comp, hinv, map_smul, ih, smul_smul, hpow]
  have hw := hconj_zpow (Multiplicative.toAdd w)
  change (rho w).conj (Matrix.toLin' d.monodromyMat) = _
  dsimp [rho]
  rw [hw]
  congr 1
  simp [Units.val_zpow_eq_zpow_val]

/-- Monodromy linear endomorphism of `hd.toWDRep` is `Matrix.toLin' d.monodromyMat`. -/
@[simp]
theorem toWDRep_monodromy (hd : IsGeomWeilDelignePair d) :
    hd.toWDRep.monodromy = Matrix.toLin' d.monodromyMat := rfl

/-- Generator Frobenius linear endomorphism of `hd.toWDRep` is `Matrix.toLin' d.frobMat`. -/
@[simp]
theorem toWDRep_rho_ofAdd_one (hd : IsGeomWeilDelignePair d) :
    (hd.toWDRep.rho (Multiplicative.ofAdd 1) : Module.End K (Fin n → K)) =
      Matrix.toLin' d.frobMat := rfl

end Basic

end IsGeomWeilDelignePair

/-- Monic and degree-`n` properties of `d.frobMat.charpoly` for any `WeilDeligneMatrixPair n K`. -/
theorem jordanMatrixPair_charpoly_monic_natDegree {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (d : WeilDeligneMatrixPair n K) :
    d.frobMat.charpoly.Monic ∧ d.frobMat.charpoly.natDegree = n :=
  ⟨Matrix.charpoly_monic d.frobMat, by simp [Matrix.charpoly_natDegree_eq_dim]⟩

/-- Arithmetic Steinberg pair `(q, arithJordanFrobMatrix n q μ, superdiagonalShift n)` is valid
over any field with `2 ≤ q`, `(q : K) ≠ 0`, and `μ ≠ 0`. -/
theorem isArithWeilDelignePair_steinberg (n : ℕ) {q : ℕ} {K : Type*} [Field K]
    (hq : 2 ≤ q) (hqk : (q : K) ≠ 0) {μ : K} (hμ : μ ≠ 0) :
    IsArithWeilDelignePair (steinbergArithMatrixPair n q μ) := by
  refine ⟨hq, hqk, arithJordanFrobMatrix_det_isUnit n hqk hμ, ?_, ?_⟩
  · exact PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero n
  · exact arithJordanFrobMatrix_comm_superdiagonalShift n q μ

/-- Geometric Steinberg pair `(q, geomJordanFrobMatrix n q μ, superdiagonalShift n)` is valid
over any field with `2 ≤ q`, `(q : K) ≠ 0`, and `μ ≠ 0`. -/
theorem isGeomWeilDelignePair_steinberg (n : ℕ) {q : ℕ} {K : Type*} [Field K]
    (hq : 2 ≤ q) (hqk : (q : K) ≠ 0) {μ : K} (hμ : μ ≠ 0) :
    IsGeomWeilDelignePair (steinbergGeomMatrixPair n q μ) := by
  refine ⟨hq, hqk, geomJordanFrobMatrix_det_isUnit n hqk hμ, ?_, ?_⟩
  · exact PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero n
  · exact geomJordanFrobMatrix_comm_superdiagonalShift n q μ

private theorem fromBlocks_diag_pow {n₁ n₂ : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) (k : ℕ) :
    (Matrix.fromBlocks A 0 0 B) ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]
    simp

private theorem reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n] {K : Type*} [Semiring K]
    (e : m ≃ n) (A B : Matrix m m K) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e (fun x => A (e.symm i) x * B x (e.symm j))
    (fun y => A (e.symm i) (e.symm y) * B (e.symm y) (e.symm j)) (fun x => by simp)).symm

private theorem reindex_pow_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {K : Type*} [Semiring K] (e : m ≃ n) (M : Matrix m m K) (k : ℕ) :
    (Matrix.reindex e e M) ^ k = Matrix.reindex e e (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, reindex_mul_eq]

private theorem smul_reindex_eq {m n : Type*} {R α : Type*} [SMul R α]
    (e : m ≃ n) (c : R) (M : Matrix m m α) :
    c • Matrix.reindex e e M = Matrix.reindex e e (c • M) := by
  ext i j; simp

/-- Direct-sum Frobenius characteristic polynomial multiplicativity. -/
theorem weilDeligneDirectSumMatrixPair_charpoly {n₁ n₂ : ℕ} {K : Type*} [CommRing K]
    (d₁ : WeilDeligneMatrixPair n₁ K) (d₂ : WeilDeligneMatrixPair n₂ K) :
    (weilDeligneDirectSumMatrixPair d₁ d₂).frobMat.charpoly =
      d₁.frobMat.charpoly * d₂.frobMat.charpoly := by
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat)).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Direct sums of arithmetic Weil–Deligne matrix pairs with equal `residueCard` preserve validity
and multiply Frobenius characteristic polynomials. -/
theorem isArithWeilDelignePair_directSum {n₁ n₂ : ℕ} {K : Type*} [Field K]
    {d₁ : WeilDeligneMatrixPair n₁ K} {d₂ : WeilDeligneMatrixPair n₂ K}
    (hd₁ : IsArithWeilDelignePair d₁) (hd₂ : IsArithWeilDelignePair d₂)
    (hq : d₁.residueCard = d₂.residueCard) :
    IsArithWeilDelignePair (weilDeligneDirectSumMatrixPair d₁ d₂) ∧
      (weilDeligneDirectSumMatrixPair d₁ d₂).frobMat.charpoly =
        d₁.frobMat.charpoly * d₂.frobMat.charpoly := by
  refine ⟨⟨hd₁.1, hd₁.2.1, ?_, ?_, ?_⟩, weilDeligneDirectSumMatrixPair_charpoly d₁ d₂⟩
  · change IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat)).det
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact hd₁.2.2.1.mul hd₂.2.2.1
  · change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat)) ^ (n₁ + n₂) = 0
    have hp₁ : d₁.monodromyMat ^ (n₁ + n₂) = 0 := by
      rw [pow_add, hd₁.2.2.2.1, zero_mul]
    have hp₂ : d₂.monodromyMat ^ (n₁ + n₂) = 0 := by
      rw [pow_add, hd₂.2.2.2.1, mul_zero]
    rw [reindex_pow_eq, fromBlocks_diag_pow, hp₁, hp₂]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  · change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat) =
      (d₁.residueCard : K) • (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat))
    rw [reindex_mul_eq, reindex_mul_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [smul_reindex_eq, Matrix.fromBlocks_smul]
    simp only [smul_zero]
    have hd₂' : (d₁.residueCard : K) • (d₂.monodromyMat * d₂.frobMat) =
        d₂.frobMat * d₂.monodromyMat := by
      rw [hq]; exact hd₂.2.2.2.2.symm
    rw [← hd₁.2.2.2.2, hd₂']

/-- Direct sums of geometric Weil–Deligne matrix pairs with equal `residueCard` preserve validity
and multiply Frobenius characteristic polynomials. -/
theorem isGeomWeilDelignePair_directSum {n₁ n₂ : ℕ} {K : Type*} [Field K]
    {d₁ : WeilDeligneMatrixPair n₁ K} {d₂ : WeilDeligneMatrixPair n₂ K}
    (hd₁ : IsGeomWeilDelignePair d₁) (hd₂ : IsGeomWeilDelignePair d₂)
    (hq : d₁.residueCard = d₂.residueCard) :
    IsGeomWeilDelignePair (weilDeligneDirectSumMatrixPair d₁ d₂) ∧
      (weilDeligneDirectSumMatrixPair d₁ d₂).frobMat.charpoly =
        d₁.frobMat.charpoly * d₂.frobMat.charpoly := by
  refine ⟨⟨hd₁.1, hd₁.2.1, ?_, ?_, ?_⟩, weilDeligneDirectSumMatrixPair_charpoly d₁ d₂⟩
  · change IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat)).det
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    exact hd₁.2.2.1.mul hd₂.2.2.1
  · change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat)) ^ (n₁ + n₂) = 0
    have hp₁ : d₁.monodromyMat ^ (n₁ + n₂) = 0 := by
      rw [pow_add, hd₁.2.2.2.1, zero_mul]
    have hp₂ : d₂.monodromyMat ^ (n₁ + n₂) = 0 := by
      rw [pow_add, hd₂.2.2.2.1, mul_zero]
    rw [reindex_pow_eq, fromBlocks_diag_pow, hp₁, hp₂]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  · change (d₁.residueCard : K) • (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.monodromyMat 0 0 d₂.monodromyMat) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks d₁.frobMat 0 0 d₂.frobMat)
    rw [reindex_mul_eq, reindex_mul_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [smul_reindex_eq, Matrix.fromBlocks_smul]
    simp only [smul_zero]
    have hd₂' : (d₁.residueCard : K) • (d₂.frobMat * d₂.monodromyMat) =
        d₂.monodromyMat * d₂.frobMat := by
      rw [hq]; exact hd₂.2.2.2.2
    rw [hd₁.2.2.2.2, hd₂']

/-! ### 4. Jordan Partitions, Monodromy Step Weights, and Multiset Symmetry -/

/-- Jordan partition of `n`: every block satisfies `m i ≥ 1` and `∑ i, m i = n`. -/
@[expose]
def IsJordanPartition {t : ℕ} (n : ℕ) (m : Fin t → ℕ) : Prop :=
  (∀ i : Fin t, 1 ≤ m i) ∧ ∑ i : Fin t, m i = n

/-- Every block length in a Jordan partition of `n` satisfies `1 ≤ m i ≤ n`. -/
theorem jordanPartition_block_bounds {t n : ℕ} {m : Fin t → ℕ} (hm : IsJordanPartition n m)
    (i : Fin t) : 1 ≤ m i ∧ m i ≤ n :=
  ⟨hm.1 i, hm.2 ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)⟩

/-- Permutation invariance of `IsJordanPartition` along any `σ : Equiv.Perm (Fin t)`. -/
theorem IsJordanPartition.comp_perm {t n : ℕ} {m : Fin t → ℕ} (hm : IsJordanPartition n m)
    (σ : Equiv.Perm (Fin t)) : IsJordanPartition n (fun i => m (σ i)) :=
  ⟨fun i => hm.1 (σ i), (Equiv.sum_comp σ m).trans hm.2⟩

/-- Symmetric integer monodromy weight range `[-(m - 1), m - 1] ⊆ ℤ`. -/
@[expose]
def IsInMonodromyWeightRange (mLen : ℕ) (k : ℤ) : Prop :=
  -((mLen : ℤ) - 1) ≤ k ∧ k ≤ (mLen : ℤ) - 1

/-- Negation invariance of `IsInMonodromyWeightRange`. -/
theorem isInMonodromyWeightRange_neg_iff (mLen : ℕ) (k : ℤ) :
    IsInMonodromyWeightRange mLen (-k) ↔ IsInMonodromyWeightRange mLen k := by
  unfold IsInMonodromyWeightRange; constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by omega, by omega⟩

/-- Integer monodromy step weight `k_r = 2r - (m - 1)` for `r ∈ Fin mLen`. -/
@[expose]
def monodromyStepWeight (mLen : ℕ) (r : Fin mLen) : ℤ := 2 * (r : ℤ) - ((mLen : ℤ) - 1)

/-- Explicit arithmetic formula for `monodromyStepWeight`. -/
theorem monodromyStepWeight_apply (mLen : ℕ) (r : Fin mLen) :
    monodromyStepWeight mLen r = 2 * (r : ℤ) - ((mLen : ℤ) - 1) := rfl

/-- Every monodromy step weight lies in `[-(m - 1), m - 1]`. -/
theorem monodromyStepWeight_mem_range (mLen : ℕ) (r : Fin mLen) :
    IsInMonodromyWeightRange mLen (monodromyStepWeight mLen r) := by
  unfold IsInMonodromyWeightRange monodromyStepWeight
  have h1 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  have h2 : (r : ℤ) + 1 ≤ (mLen : ℤ) := by exact_mod_cast r.isLt
  omega

/-- Strict monotonicity of `monodromyStepWeight mLen`. -/
theorem monodromyStepWeight_strictMono {mLen : ℕ} {r₁ r₂ : Fin mLen} (h : r₁ < r₂) :
    monodromyStepWeight mLen r₁ < monodromyStepWeight mLen r₂ := by
  unfold monodromyStepWeight
  have hlt : (r₁ : ℤ) < (r₂ : ℤ) := by exact_mod_cast h
  omega

/-- Hard-Lefschetz reversal antisymmetry `k_{rev r} = -k_r`. -/
theorem monodromyStepWeight_rev_neg (mLen : ℕ) (r : Fin mLen) :
    monodromyStepWeight mLen (Fin.rev r) = -monodromyStepWeight mLen r := by
  unfold monodromyStepWeight
  rw [Fin.val_rev]
  have hlt : (r : ℕ) < mLen := r.isLt
  omega

/-- Parity identity `k_r + (m - 1) = 2r` for every step `r : Fin mLen`. -/
theorem monodromyStepWeight_add_pred_even (mLen : ℕ) (r : Fin mLen) :
    monodromyStepWeight mLen r + ((mLen : ℤ) - 1) = 2 * (r : ℤ) := by
  unfold monodromyStepWeight; ring

/-- Vanishing sum of monodromy step weights across `Fin mLen`. -/
theorem monodromyStepWeight_sum_eq_zero (mLen : ℕ) :
    ∑ r : Fin mLen, monodromyStepWeight mLen r = 0 := by
  have hrev_sum := Equiv.sum_comp Fin.revPerm (fun r => monodromyStepWeight mLen r)
  change ∑ r : Fin mLen, monodromyStepWeight mLen (Fin.rev r) =
    ∑ r : Fin mLen, monodromyStepWeight mLen r at hrev_sum
  simp_rw [monodromyStepWeight_rev_neg, Finset.sum_neg_distrib] at hrev_sum
  omega

/-- Multiset negation invariance `Multiset.map Neg.neg (univ.val.map monodromyStepWeight) = ...`
expressing balanced monodromy symmetry without relying on coordinate order. -/
theorem monodromyStepWeight_multiset_neg (mLen : ℕ) :
    Multiset.map Neg.neg ((Finset.univ : Finset (Fin mLen)).val.map (monodromyStepWeight mLen)) =
      (Finset.univ : Finset (Fin mLen)).val.map (monodromyStepWeight mLen) := by
  rw [Multiset.map_map]
  have hmap : Multiset.map (Neg.neg ∘ monodromyStepWeight mLen)
      (Finset.univ : Finset (Fin mLen)).val =
      Multiset.map (fun r : Fin mLen => monodromyStepWeight mLen (Fin.rev r))
        (Finset.univ : Finset (Fin mLen)).val := by
    refine Multiset.map_congr rfl fun r _ => ?_
    exact (monodromyStepWeight_rev_neg mLen r).symm
  rw [hmap]
  have hcomp : Multiset.map (fun r : Fin mLen => monodromyStepWeight mLen (Fin.rev r))
      (Finset.univ : Finset (Fin mLen)).val =
      Multiset.map (monodromyStepWeight mLen)
        ((Finset.univ : Finset (Fin mLen)).val.map Fin.rev) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp]
  have hu : (Finset.univ : Finset (Fin mLen)).val.map Fin.rev =
      (Finset.univ : Finset (Fin mLen)).val := by
    have hmapu := Finset.map_univ_equiv (Fin.revPerm (n := mLen))
    exact congrArg Finset.val hmapu
  rw [hu]

/-- Exact correspondence between Deligne's monodromy weight filtration graded support of
`specialMonodromy K m` and the monodromy step weights `k_r = 2r - (m - 1)`. -/
theorem finrank_gradedPiece_specialMonodromy_iff_stepWeight {K : Type*} [Field K] (m : ℕ+)
    (k : ℤ) :
    Module.finrank K (gradedPiece (monodromyFiltration (specialMonodromy K m)) k) =
      if ∃ r : Fin m, k = monodromyStepWeight m r then 1 else 0 := by
  rw [finrank_gradedPiece_specialMonodromy m k]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j.rev, ?_⟩
    rw [monodromyStepWeight_apply, Fin.val_rev]
    have hj : (j : ℕ) < (m : ℕ) := j.isLt
    omega
  · rintro ⟨r, rfl⟩
    refine ⟨r.rev, ?_⟩
    rw [monodromyStepWeight_apply, Fin.val_rev]
    have hr : (r : ℕ) < (m : ℕ) := r.isLt
    omega

/-! ### 5. Characteristic-Divisibility Collapse, Positive-Characteristic Validity, and Examples -/

/-- If `(q : K) = 0` and `det Φ ∈ Kˣ`, then the arithmetic commutation relation `Φ N = q (N Φ)`
forces `N = 0`. -/
theorem monodromy_eq_zero_of_arithComm_of_residueCard_eq_zero {n : ℕ} {K : Type*} [Field K]
    (d : WeilDeligneMatrixPair n K) (hq0 : (d.residueCard : K) = 0)
    (hdet : IsUnit d.frobMat.det)
    (hcomm : d.frobMat * d.monodromyMat = (d.residueCard : K) • (d.monodromyMat * d.frobMat)) :
    d.monodromyMat = 0 := by
  have hzero : d.frobMat * d.monodromyMat = 0 := by
    rw [hcomm, hq0, zero_smul]
  have hinv := congrArg (d.frobMat⁻¹ * ·) hzero
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
    Matrix.mul_zero] at hinv

/-- If `(q : K) = 0` and `det Φ ∈ Kˣ`, then the geometric commutation relation `q (Φ N) = N Φ`
forces `N = 0`. -/
theorem monodromy_eq_zero_of_geomComm_of_residueCard_eq_zero {n : ℕ} {K : Type*} [Field K]
    (d : WeilDeligneMatrixPair n K) (hq0 : (d.residueCard : K) = 0)
    (hdet : IsUnit d.frobMat.det)
    (hcomm : (d.residueCard : K) • (d.frobMat * d.monodromyMat) = d.monodromyMat * d.frobMat) :
    d.monodromyMat = 0 := by
  have hzero : d.monodromyMat * d.frobMat = 0 := by
    rw [← hcomm, hq0, zero_smul]
  have hinv := congrArg (· * d.frobMat⁻¹) hzero
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
    Matrix.zero_mul] at hinv

/-- Over `ZMod p` with `Fact p.Prime`, if `p ∣ d.residueCard` and `det Φ` is a unit, arithmetic
commutation forces `N = 0` (demonstrating why `(d.residueCard : K) ≠ 0` is essential). -/
theorem charP_collapse_of_residueCard_dvd {n p : ℕ} [Fact p.Prime]
    (d : WeilDeligneMatrixPair n (ZMod p)) (hdvd : p ∣ d.residueCard)
    (hdet : IsUnit d.frobMat.det)
    (hcomm : d.frobMat * d.monodromyMat =
      (d.residueCard : ZMod p) • (d.monodromyMat * d.frobMat)) :
    d.monodromyMat = 0 :=
  monodromy_eq_zero_of_arithComm_of_residueCard_eq_zero d
    ((ZMod.natCast_eq_zero_iff d.residueCard p).mpr hdvd) hdet hcomm

/-- Sharpness counterexample: dropping `2 ≤ q` allows non-nilpotent `N = 1` at `q = 1` over `ℚ`.
-/
theorem residueCardLtTwo_allows_nonnilpotent :
    ∃ d : WeilDeligneMatrixPair 2 ℚ,
      d.residueCard = 1 ∧ (d.residueCard : ℚ) ≠ 0 ∧ IsUnit d.frobMat.det ∧
        d.frobMat * d.monodromyMat = (d.residueCard : ℚ) • (d.monodromyMat * d.frobMat) ∧
        d.monodromyMat ^ 2 ≠ 0 := by
  refine ⟨⟨1, 1, 1⟩, rfl, one_ne_zero, by simp, by simp, ?_⟩
  simp

/-- Valid positive-characteristic arithmetic Steinberg pair over `ZMod 3` at `q = 2` with
`N ≠ 0`. -/
theorem zmodThree_steinbergArith_valid :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    IsArithWeilDelignePair (steinbergArithMatrixPair 2 2 (1 : ZMod 3)) ∧
      (steinbergArithMatrixPair 2 2 (1 : ZMod 3)).monodromyMat ≠ 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2ne : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  refine ⟨isArithWeilDelignePair_steinberg 2 (by decide) h2ne one_ne_zero, ?_⟩
  have hpow := superdiagonalShift_pow_lt_ne_zero (ZMod 3) (n := 2) (k := 1) (by decide)
  rw [pow_one] at hpow
  exact hpow

/-- Concrete unconditional matrix-pair, direct-sum, and partition examples exercising all main
constructions over `ℚ`. -/
example :
    IsArithWeilDelignePair (steinbergArithMatrixPair 3 3 (1 : ℚ)) ∧
      IsGeomWeilDelignePair (steinbergGeomMatrixPair 3 3 (1 : ℚ)) ∧
      IsArithWeilDelignePair
        (weilDeligneDirectSumMatrixPair (steinbergArithMatrixPair 2 7 (1 : ℚ))
          (steinbergArithMatrixPair 2 7 (2 : ℚ))) ∧
      IsJordanPartition 3 ![1, 1, 1] ∧
      IsJordanPartition 3 ![2, 1] ∧
      IsJordanPartition 4 ![2, 2] := by
  have h3 : (2 : ℕ) ≤ 3 := by decide
  have h7 : (2 : ℕ) ≤ 7 := by decide
  have h3k : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h7k : ((7 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h2k : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨isArithWeilDelignePair_steinberg 3 h3 h3k one_ne_zero,
    isGeomWeilDelignePair_steinberg 3 h3 h3k one_ne_zero,
    (isArithWeilDelignePair_directSum
      (isArithWeilDelignePair_steinberg 2 h7 h7k one_ne_zero)
      (isArithWeilDelignePair_steinberg 2 h7 h7k h2k) rfl).1,
    ⟨Fin.forall_fin_succ.mpr ⟨by decide, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩, by
      simp [Fin.sum_univ_three]⟩,
    ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, by simp [Fin.sum_univ_two]⟩,
    ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, by simp [Fin.sum_univ_two]⟩⟩

end PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
