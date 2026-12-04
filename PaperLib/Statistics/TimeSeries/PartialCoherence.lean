module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deleted-Column Submatrix Inversion, Partial Coherence, and Asymptotic Covariance

This module develops the finite-dimensional linear-algebraic and frequency-domain foundations for
coherence, partial coherence, partial regression coefficients, de-biasing rotation vectors, and
the $2 \times 2$ real asymptotic covariance matrix of complex coherence and partial coherence
estimators.

## Main Definitions

* `Matrix.deleteColMatrix`: the column-deletion embedding matrix $I_{-J}$ omitting columns in a
  finite index set $J$.
* `ProbabilityTheory.complexCoherence`, `ProbabilityTheory.coherence`: complex and real coherence
  of a complex Hermitian spectral density matrix.
* `ProbabilityTheory.complexPartialCoherenceOfInv`, `ProbabilityTheory.complexPartialCoherence`,
  `ProbabilityTheory.partialCoherence`: complex and real partial coherence via the precision
  (inverse spectral density) matrix.
* `ProbabilityTheory.partialRegCoeff`, `ProbabilityTheory.partialRotationVec`: population
  frequency-domain partial regression coefficients and orthogonalizing rotation vectors.
* `ProbabilityTheory.coherenceAsympCov`, `ProbabilityTheory.coherenceAsympCovInv`: the $2 \times 2$
  real asymptotic covariance matrix $V(c_{K_2}, \rho)$ and its exact inverse
  $V(c_{K_2}, \rho)^{-1}$.

## Main Results

* `Matrix.inv_deleteColMatrix_single_mul_mul` and `Matrix.inv_submatrix_ne_apply`: Schur-complement
  inverse formulas for single-index principal submatrices over any field, together with positive
  definite corollaries over `[RCLike 𝕜]`.
* `ProbabilityTheory.coherence_le_one`, `ProbabilityTheory.coherence_lt_one_of_ne`,
  `ProbabilityTheory.partialCoherence_le_one`, `ProbabilityTheory.partialCoherence_lt_one_of_ne`:
  Cauchy--Schwarz bounds for coherence and partial coherence of positive-definite Hermitian
  matrices.
* `ProbabilityTheory.partialRegCoeff_mul_sqrt_ratio_eq_complexPartialCoherence` and
  `ProbabilityTheory.partialRotationVec_orthogonality`: exact rescaling and orthogonality
  identities linking precision matrices, regression coefficients, and rotation vectors.
* `ProbabilityTheory.det_coherenceAsympCov`, `ProbabilityTheory.coherenceAsympCov_mul_inv`,
  `ProbabilityTheory.coherenceAsympCov_posDef`, `ProbabilityTheory.coherenceAsympCovInv_posDef`:
  determinant, inverse, and positive-definiteness of the asymptotic covariance matrix.
* `ProbabilityTheory.exists_posDef_partialCoherence_witness`: non-vacuity witness exhibiting a
  $2 \times 2$ complex Hermitian positive-definite matrix with strictly interior partial coherence.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder

/-! ### Part 1: Deleted-Column Matrix and Principal Submatrix Inverse -/

namespace Matrix

/-- The column-deletion matrix $I_{-J}$ of size $|\iota| \times |\iota \setminus J|$ whose
columns are the standard basis vectors indexed by $j \notin J$. -/
def deleteColMatrix {ι : Type*} [DecidableEq ι] (R : Type*) [Zero R] [One R]
    (J : Finset ι) : Matrix ι {i : ι // i ∉ J} R :=
  Matrix.of fun i j ↦ if i = j.1 then 1 else 0

/-- Unfolding identity for `Matrix.deleteColMatrix`. -/
theorem deleteColMatrix_def {ι : Type*} [DecidableEq ι] (R : Type*) [Zero R] [One R]
    (J : Finset ι) :
    deleteColMatrix R J = Matrix.of fun i j ↦ if i = j.1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.deleteColMatrix`. -/
@[simp, grind =]
theorem deleteColMatrix_apply {ι : Type*} [DecidableEq ι] (R : Type*) [Zero R] [One R]
    (J : Finset ι) (i : ι) (j : {k : ι // k ∉ J}) :
    deleteColMatrix R J i j = if i = j.1 then 1 else 0 := by
  rfl

/-- Since `deleteColMatrix` has `0`/`1` entries, its conjugate transpose equals its transpose. -/
theorem deleteColMatrix_conjTranspose_eq_transpose {ι : Type*} [DecidableEq ι]
    (R : Type*) [Semiring R] [StarRing R] (J : Finset ι) :
    (deleteColMatrix R J)ᴴ = (deleteColMatrix R J)ᵀ := by
  ext a b
  simp only [conjTranspose_apply, transpose_apply, deleteColMatrix_apply]
  split_ifs <;> simp

/-- Left multiplication by `(deleteColMatrix R J)ᵀ` restricts rows to indices outside `J`. -/
theorem deleteColMatrix_transpose_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [Semiring R] (J : Finset ι) (A : Matrix ι κ R)
    (a : {i : ι // i ∉ J}) (k : κ) :
    ((deleteColMatrix R J)ᵀ * A) a k = A a.1 k := by
  simp [Matrix.mul_apply, deleteColMatrix_apply]

/-- Right multiplication by `deleteColMatrix R J` restricts columns to indices outside `J`. -/
theorem mul_deleteColMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [Semiring R] (J : Finset ι) (A : Matrix κ ι R)
    (k : κ) (b : {i : ι // i ∉ J}) :
    (A * deleteColMatrix R J) k b = A k b.1 := by
  simp [Matrix.mul_apply, deleteColMatrix_apply]

/-- Orthonormality of the columns of `deleteColMatrix`: $I_{-J}^\top I_{-J} = I$. -/
theorem deleteColMatrix_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [Semiring R] (J : Finset ι) :
    (deleteColMatrix R J)ᵀ * deleteColMatrix R J = 1 := by
  ext a b
  rw [deleteColMatrix_transpose_mul, deleteColMatrix_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp
  · have hne : a.1 ≠ b.1 := fun h1 ↦ h (Subtype.ext h1)
    simp [h, hne]

/-- Sandwiching a square matrix by `deleteColMatrix` extracts the principal submatrix
outside `J`. -/
theorem deleteColMatrix_transpose_mul_mul_deleteColMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {R : Type*} [Semiring R] (J : Finset ι) (A : Matrix ι ι R) :
    (deleteColMatrix R J)ᵀ * A * deleteColMatrix R J =
      A.submatrix Subtype.val Subtype.val := by
  ext a b
  rw [mul_deleteColMatrix, deleteColMatrix_transpose_mul, submatrix_apply]

/-- Single-index resolution of the identity: $I_{-v} I_{-v}^\top + e_v e_v^\top = I$. -/
theorem deleteColMatrix_single_mul_transpose_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [Semiring R] (v : ι) :
    deleteColMatrix R ({v} : Finset ι) * (deleteColMatrix R ({v} : Finset ι))ᵀ +
      Matrix.of (fun i j ↦ if i = v ∧ j = v then (1 : R) else 0) = 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, deleteColMatrix_apply,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hiv : i = v
    · subst hiv
      have hzero : (∑ k : {k : ι // k ∉ ({i} : Finset ι)},
          (if i = k.1 then (1 : R) else 0) * (if i = k.1 then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i ≠ k.1 := fun heq ↦ k.2 (by simp [heq])
        simp [hne]
      rw [hzero]
      simp
    · have hmem : i ∉ ({v} : Finset ι) := by simp [hiv]
      have hsum : (∑ k : {k : ι // k ∉ ({v} : Finset ι)},
          (if i = k.1 then (1 : R) else 0) * (if i = k.1 then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨i, hmem⟩]
        · simp
        · intro k _ hkne
          have hne : i ≠ k.1 := fun h1 ↦ hkne (Subtype.ext h1.symm)
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hsum]
      simp [hiv]
  · have hzero : (∑ k : {k : ι // k ∉ ({v} : Finset ι)},
        (if i = k.1 then (1 : R) else 0) * (if j = k.1 then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hi : i = k.1
      · have hj : j ≠ k.1 := fun hj ↦ hij (hi.trans hj.symm)
        simp [hi, hj]
      · simp [hi]
    have hnot : ¬ (i = v ∧ j = v) := fun ⟨hi, hj⟩ ↦ hij (hi.trans hj.symm)
    rw [hzero]
    simp [hij, hnot]

/-- Deleting column $v$ annihilates the $v$-th standard basis vector: $I_{-v}^\top e_v = 0$. -/
theorem deleteColMatrix_single_transpose_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Type*) [Semiring R] (v : ι) :
    (deleteColMatrix R ({v} : Finset ι))ᵀ *ᵥ Pi.single v (1 : R) = 0 := by
  ext a
  simp only [mulVec, dotProduct, transpose_apply, deleteColMatrix_apply, Pi.zero_apply]
  have hne : a.1 ≠ v := by simpa using a.2
  rw [Finset.sum_eq_single a.1]
  · simp [Pi.single_eq_of_ne hne]
  · intro b _ hba
    simp [hba]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Rank-one projection identity: $E_v A E_v = A_{v,v} E_v$. -/
private theorem singleEntryMatrix_mul_mul_singleEntryMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {R : Type*} [CommRing R] (A : Matrix ι ι R) (v : ι) :
    let E : Matrix ι ι R := Matrix.of fun i j ↦ if i = v ∧ j = v then 1 else 0
    E * A * E = A v v • E := by
  intro E
  ext i j
  simp only [E, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hi : i = v <;> by_cases hj : j = v
  · subst hi; subst hj
    simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

/-- Orthogonality of $I_{-v}^\top$ and the rank-one matrix $E_v = e_v e_v^\top$. -/
private theorem deleteColMatrix_single_transpose_mul_singleEntry {ι : Type*} [Fintype ι]
    [DecidableEq ι] {R : Type*} [Semiring R] (v : ι) :
    (deleteColMatrix R ({v} : Finset ι))ᵀ *
      Matrix.of (fun i j ↦ if i = v ∧ j = v then (1 : R) else 0) = 0 := by
  ext a j
  rw [deleteColMatrix_transpose_mul, Matrix.of_apply, Matrix.zero_apply]
  have hne : a.1 ≠ v := by simpa using a.2
  simp [hne]

/-- Helper splitting a sum over `{k : ι // k ≠ v}` as the full sum minus the term at `v`. -/
private theorem sum_subtype_ne_eq_sub {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    (v : ι) (f : ι → M) :
    (∑ k : {k : ι // k ≠ v}, f k.1) = (∑ k : ι, f k) - f v := by
  have hsub : (∑ k : {k : ι // k ≠ v}, f k.1) =
      ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ≠ v), f k := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun k : ι ↦ k ≠ v)) (fun _ ↦ by simp)]
  rw [hsub, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ v)]

/-- Principal submatrix inverse identity (Schur-complement form) for single-index deletion
over any field. -/
theorem inv_deleteColMatrix_single_mul_mul {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Field 𝕜] (A : Matrix ι ι 𝕜) (v : ι) (hA : IsUnit A.det) (hAvv : A⁻¹ v v ≠ 0) :
    ((deleteColMatrix 𝕜 ({v} : Finset ι))ᵀ * A * deleteColMatrix 𝕜 ({v} : Finset ι))⁻¹ =
      (deleteColMatrix 𝕜 ({v} : Finset ι))ᵀ * A⁻¹ * deleteColMatrix 𝕜 ({v} : Finset ι) -
        (A⁻¹ v v)⁻¹ • (((deleteColMatrix 𝕜 ({v} : Finset ι))ᵀ * A⁻¹) *
          (Matrix.of fun i j ↦ if i = v ∧ j = v then (1 : 𝕜) else 0) *
          (A⁻¹ * deleteColMatrix 𝕜 ({v} : Finset ι))) := by
  set I_v : Matrix ι {i : ι // i ∉ ({v} : Finset ι)} 𝕜 := deleteColMatrix 𝕜 ({v} : Finset ι)
  set E_v : Matrix ι ι 𝕜 := Matrix.of fun i j ↦ if i = v ∧ j = v then (1 : 𝕜) else 0
  set S := I_vᵀ * A * I_v
  set B := I_vᵀ * A⁻¹ * I_v - (A⁻¹ v v)⁻¹ • ((I_vᵀ * A⁻¹) * E_v * (A⁻¹ * I_v))
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hII : I_vᵀ * I_v = 1 := deleteColMatrix_transpose_mul_self 𝕜 ({v} : Finset ι)
  have hIE : I_v * I_vᵀ = 1 - E_v :=
    eq_sub_of_add_eq (deleteColMatrix_single_mul_transpose_add 𝕜 v)
  have hItE : I_vᵀ * E_v = 0 := deleteColMatrix_single_transpose_mul_singleEntry v
  have hEAE : E_v * A⁻¹ * E_v = A⁻¹ v v • E_v :=
    singleEntryMatrix_mul_mul_singleEntryMatrix A⁻¹ v
  have hSB : S * B = 1 := by
    have h1 : S * (I_vᵀ * A⁻¹ * I_v) = 1 - I_vᵀ * A * E_v * A⁻¹ * I_v := by
      calc
        (I_vᵀ * A * I_v) * (I_vᵀ * A⁻¹ * I_v)
            = I_vᵀ * A * (I_v * I_vᵀ) * A⁻¹ * I_v := by simp [Matrix.mul_assoc]
        _ = I_vᵀ * A * (1 - E_v) * A⁻¹ * I_v := by rw [hIE]
        _ = I_vᵀ * (A * A⁻¹) * I_v - I_vᵀ * A * E_v * A⁻¹ * I_v := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = 1 - I_vᵀ * A * E_v * A⁻¹ * I_v := by rw [hAA, Matrix.mul_one, hII]
    have h2 : S * ((I_vᵀ * A⁻¹) * E_v * (A⁻¹ * I_v)) =
        -(A⁻¹ v v • (I_vᵀ * A * E_v * A⁻¹ * I_v)) := by
      calc
        (I_vᵀ * A * I_v) * ((I_vᵀ * A⁻¹) * E_v * (A⁻¹ * I_v))
            = I_vᵀ * A * (I_v * I_vᵀ) * A⁻¹ * E_v * A⁻¹ * I_v := by
              simp [Matrix.mul_assoc]
        _ = I_vᵀ * A * (1 - E_v) * A⁻¹ * E_v * A⁻¹ * I_v := by rw [hIE]
        _ = (I_vᵀ * (A * A⁻¹)) * E_v * A⁻¹ * I_v -
              I_vᵀ * A * (E_v * A⁻¹ * E_v) * A⁻¹ * I_v := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (I_vᵀ * E_v) * A⁻¹ * I_v -
              I_vᵀ * A * (A⁻¹ v v • E_v) * A⁻¹ * I_v := by
              rw [hAA, Matrix.mul_one, hEAE]
        _ = -(A⁻¹ v v • (I_vᵀ * A * E_v * A⁻¹ * I_v)) := by
              rw [hItE, Matrix.zero_mul, Matrix.zero_mul, zero_sub]
              simp [Matrix.mul_smul, Matrix.smul_mul]
    calc
      S * B = S * (I_vᵀ * A⁻¹ * I_v) -
          (A⁻¹ v v)⁻¹ • (S * ((I_vᵀ * A⁻¹) * E_v * (A⁻¹ * I_v))) := by
            simp only [B, Matrix.mul_sub, Matrix.mul_smul]
      _ = (1 - I_vᵀ * A * E_v * A⁻¹ * I_v) -
            (A⁻¹ v v)⁻¹ • (-(A⁻¹ v v • (I_vᵀ * A * E_v * A⁻¹ * I_v))) := by
            rw [h1, h2]
      _ = 1 := by
            rw [smul_neg, sub_neg_eq_add, smul_smul, inv_mul_cancel₀ hAvv, one_smul,
              sub_add_cancel]
  exact Matrix.inv_eq_right_inv hSB

/-- Entrywise principal submatrix inverse identity over `{k : ι // k ≠ v}` for any field. -/
theorem inv_submatrix_ne_apply {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (A : Matrix ι ι 𝕜) (v : ι) (hA : IsUnit A.det) (hAvv : A⁻¹ v v ≠ 0)
    (i j : {k : ι // k ≠ v}) :
    ((A.submatrix Subtype.val Subtype.val :
        Matrix {k : ι // k ≠ v} {k : ι // k ≠ v} 𝕜)⁻¹) i j =
      A⁻¹ i.1 j.1 - A⁻¹ i.1 v * A⁻¹ v j.1 / A⁻¹ v v := by
  let S : Matrix {k : ι // k ≠ v} {k : ι // k ≠ v} 𝕜 :=
    A.submatrix Subtype.val Subtype.val
  let B : Matrix {k : ι // k ≠ v} {k : ι // k ≠ v} 𝕜 :=
    Matrix.of fun a b ↦ A⁻¹ a.1 b.1 - A⁻¹ a.1 v * A⁻¹ v b.1 / A⁻¹ v v
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hSB : S * B = 1 := by
    ext a b
    simp only [S, B, Matrix.mul_apply, submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum1 : (∑ k : {k : ι // k ≠ v}, A a.1 k.1 * A⁻¹ k.1 b.1) =
        (if a.1 = b.1 then 1 else 0) - A a.1 v * A⁻¹ v b.1 := by
      rw [sum_subtype_ne_eq_sub v (fun k ↦ A a.1 k * A⁻¹ k b.1)]
      have hmul : (∑ k : ι, A a.1 k * A⁻¹ k b.1) = (if a.1 = b.1 then 1 else 0) := by
        have := congr_fun (congr_fun hAA a.1) b.1
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      rw [hmul]
    have hsum2 : (∑ k : {k : ι // k ≠ v}, A a.1 k.1 * A⁻¹ k.1 v) = -(A a.1 v * A⁻¹ v v) := by
      rw [sum_subtype_ne_eq_sub v (fun k ↦ A a.1 k * A⁻¹ k v)]
      have hmul : (∑ k : ι, A a.1 k * A⁻¹ k v) = 0 := by
        have := congr_fun (congr_fun hAA a.1) v
        simpa [Matrix.mul_apply, Matrix.one_apply, a.2] using this
      rw [hmul, zero_sub]
    calc
      ∑ k : {k : ι // k ≠ v}, A a.1 k.1 * (A⁻¹ k.1 b.1 - A⁻¹ k.1 v * A⁻¹ v b.1 / A⁻¹ v v)
          = (∑ k : {k : ι // k ≠ v}, A a.1 k.1 * A⁻¹ k.1 b.1) -
            (∑ k : {k : ι // k ≠ v}, A a.1 k.1 * A⁻¹ k.1 v) * (A⁻¹ v b.1 / A⁻¹ v v) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = ((if a.1 = b.1 then 1 else 0) - A a.1 v * A⁻¹ v b.1) -
            (-(A a.1 v * A⁻¹ v v)) * (A⁻¹ v b.1 / A⁻¹ v v) := by
            rw [hsum1, hsum2]
      _ = if a.1 = b.1 then 1 else 0 := by
            field_simp [hAvv]
            ring
      _ = if a = b then 1 else 0 := by
            by_cases hab : a = b
            · subst hab; simp
            · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
              simp [hab, hne]
  have hinv : S⁻¹ = B := Matrix.inv_eq_right_inv hSB
  exact congr_fun (congr_fun hinv i) j

/-- A positive-definite matrix over `[RCLike 𝕜]` has unit determinant. -/
theorem PosDef.isUnit_det {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

/-- Every diagonal entry of the inverse of a positive-definite matrix over `[RCLike 𝕜]` has
strictly positive real part. -/
theorem PosDef.re_inv_diag_pos {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) (v : ι) :
    0 < RCLike.re (A⁻¹ v v) := by
  have hne : (Pi.single v (1 : 𝕜) : ι → 𝕜) ≠ 0 := by
    intro h
    have h0 := congr_fun h v
    simp at h0
  have hpos := hA.inv.re_dotProduct_pos hne
  have hval : star (Pi.single v (1 : 𝕜) : ι → 𝕜) ⬝ᵥ (A⁻¹ *ᵥ Pi.single v (1 : 𝕜)) = A⁻¹ v v := by
    simp [dotProduct, mulVec, Pi.single_apply]
  simpa [hval] using hpos

/-- Every diagonal entry of the inverse of a positive-definite matrix over `[RCLike 𝕜]` is
nonzero. -/
theorem PosDef.inv_diag_ne_zero {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) (v : ι) :
    A⁻¹ v v ≠ 0 := by
  intro hzero
  have hpos := hA.re_inv_diag_pos v
  rw [hzero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Principal submatrix inverse identity (matrix form) for a positive-definite matrix over
`[RCLike 𝕜]`. -/
theorem PosDef.inv_deleteColMatrix_single_mul_mul {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosDef) (v : ι) :
    ((deleteColMatrix 𝕜 ({v} : Finset ι))ᵀ * A * deleteColMatrix 𝕜 ({v} : Finset ι))⁻¹ =
      (deleteColMatrix 𝕜 ({v} : Finset ι))ᵀ * A⁻¹ * deleteColMatrix 𝕜 ({v} : Finset ι) -
        (A⁻¹ v v)⁻¹ • (((deleteColMatrix 𝕜 ({v} : Finset ι))ᵀ * A⁻¹) *
          (Matrix.of fun i j ↦ if i = v ∧ j = v then (1 : 𝕜) else 0) *
          (A⁻¹ * deleteColMatrix 𝕜 ({v} : Finset ι))) :=
  Matrix.inv_deleteColMatrix_single_mul_mul A v hA.isUnit_det (hA.inv_diag_ne_zero v)

/-- Entrywise principal submatrix inverse identity for a positive-definite matrix over
`[RCLike 𝕜]`. -/
theorem PosDef.inv_submatrix_ne_apply {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) (v : ι) (i j : {k : ι // k ≠ v}) :
    ((A.submatrix Subtype.val Subtype.val :
        Matrix {k : ι // k ≠ v} {k : ι // k ≠ v} 𝕜)⁻¹) i j =
      A⁻¹ i.1 j.1 - A⁻¹ i.1 v * A⁻¹ v j.1 / A⁻¹ v v :=
  Matrix.inv_submatrix_ne_apply A v hA.isUnit_det (hA.inv_diag_ne_zero v) i j

end Matrix

/-! ### Part 2: Coherence, Partial Coherence, and Asymptotic Covariance -/

namespace ProbabilityTheory

/-- Complex coherence between coordinates `u` and `v` of a complex spectral density matrix `f`. -/
noncomputable def complexCoherence {ι : Type*} (f : Matrix ι ι ℂ) (u v : ι) : ℂ :=
  f u v / Complex.ofReal (Real.sqrt ((f u u).re * (f v v).re))

/-- Unfolding identity for `ProbabilityTheory.complexCoherence`. -/
theorem complexCoherence_def {ι : Type*} (f : Matrix ι ι ℂ) (u v : ι) :
    complexCoherence f u v =
      f u v / Complex.ofReal (Real.sqrt ((f u u).re * (f v v).re)) := by
  rfl

/-- Real (magnitude) coherence between coordinates `u` and `v` of `f`. -/
noncomputable def coherence {ι : Type*} (f : Matrix ι ι ℂ) (u v : ι) : ℝ :=
  ‖complexCoherence f u v‖

/-- Unfolding identity for `ProbabilityTheory.coherence`. -/
theorem coherence_def {ι : Type*} (f : Matrix ι ι ℂ) (u v : ι) :
    coherence f u v = ‖complexCoherence f u v‖ := by
  rfl

/-- Complex partial coherence expressed directly in terms of the precision matrix `g = f⁻¹`. -/
noncomputable def complexPartialCoherenceOfInv {ι : Type*} (g : Matrix ι ι ℂ) (u v : ι) : ℂ :=
  -(g u v) / Complex.ofReal (Real.sqrt ((g u u).re * (g v v).re))

/-- Unfolding identity for `ProbabilityTheory.complexPartialCoherenceOfInv`. -/
theorem complexPartialCoherenceOfInv_def {ι : Type*} (g : Matrix ι ι ℂ) (u v : ι) :
    complexPartialCoherenceOfInv g u v =
      -(g u v) / Complex.ofReal (Real.sqrt ((g u u).re * (g v v).re)) := by
  rfl

/-- Complex partial coherence between coordinates `u` and `v` of a spectral density matrix `f`. -/
noncomputable def complexPartialCoherence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ) (u v : ι) : ℂ :=
  complexPartialCoherenceOfInv f⁻¹ u v

/-- Unfolding identity for `ProbabilityTheory.complexPartialCoherence`. -/
theorem complexPartialCoherence_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ) (u v : ι) :
    complexPartialCoherence f u v = complexPartialCoherenceOfInv f⁻¹ u v := by
  rfl

/-- Real (magnitude) partial coherence between coordinates `u` and `v` of `f`. -/
noncomputable def partialCoherence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ) (u v : ι) : ℝ :=
  ‖complexPartialCoherence f u v‖

/-- Unfolding identity for `ProbabilityTheory.partialCoherence`. -/
theorem partialCoherence_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ) (u v : ι) :
    partialCoherence f u v = ‖complexPartialCoherence f u v‖ := by
  rfl

/-- Complex partial coherence of `f` is the negation of the complex coherence of `f⁻¹`. -/
theorem complexPartialCoherence_eq_neg_complexCoherence_inv {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : Matrix ι ι ℂ) (u v : ι) :
    complexPartialCoherence f u v = -complexCoherence f⁻¹ u v := by
  rw [complexPartialCoherence_def, complexPartialCoherenceOfInv_def, complexCoherence_def,
    neg_div]

/-- Real partial coherence of `f` equals the real coherence of `f⁻¹`. -/
theorem partialCoherence_eq_coherence_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ) (u v : ι) :
    partialCoherence f u v = coherence f⁻¹ u v := by
  rw [partialCoherence_def, coherence_def, complexPartialCoherence_eq_neg_complexCoherence_inv,
    norm_neg]

/-- Diagonal entries of a complex positive-definite matrix have strictly positive real part. -/
private theorem posDef_re_diag_pos {ι : Type*} {f : Matrix ι ι ℂ} (hf : f.PosDef) (u : ι) :
    0 < (f u u).re := by
  have hpos : (0 : ℂ) < f u u := hf.diag_pos
  exact (Complex.lt_def.mp hpos).1

/-- Diagonal entries of a complex Hermitian matrix are real. -/
private theorem isHermitian_diag_eq_ofReal {ι : Type*} {f : Matrix ι ι ℂ}
    (hf : f.IsHermitian) (u : ι) :
    f u u = Complex.ofReal (f u u).re := by
  have hconj : starRingEnd ℂ (f u u) = f u u := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congr_fun (congr_fun hf u) u
  have him : (f u u).im = 0 := by
    have := congr_arg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext rfl (by simp [him])

/-- Strict $2 \times 2$ Cauchy--Schwarz inequality for off-diagonal entries of a complex
positive-definite matrix. -/
private theorem norm_sq_lt_mul_re_diag_of_posDef {ι : Type*} {f : Matrix ι ι ℂ}
    (hf : f.PosDef) {u v : ι} (hne : u ≠ v) :
    ‖f u v‖ ^ 2 < (f u u).re * (f v v).re := by
  have hu_pos : 0 < (f u u).re := posDef_re_diag_pos hf u
  have hv_pos : 0 < (f v v).re := posDef_re_diag_pos hf v
  have hfuu : f u u = Complex.ofReal (f u u).re := isHermitian_diag_eq_ofReal hf.isHermitian u
  have hfvv : f v v = Complex.ofReal (f v v).re := isHermitian_diag_eq_ofReal hf.isHermitian v
  have hfvu : f v u = starRingEnd ℂ (f u v) := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun hf.isHermitian v) u).symm
  let e : Fin 2 → ι := ![u, v]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [e, hne, hne.symm] at hab ⊢
  have hg : (f.submatrix e e).PosDef := hf.submatrix he
  let x : Fin 2 → ℂ := ![f v v, -(f v u)]
  have hxne : x ≠ 0 := by
    intro hx0
    have h0 : x 0 = 0 := congr_fun hx0 0
    simp only [x, Matrix.cons_val_zero] at h0
    rw [hfvv, Complex.ofReal_eq_zero] at h0
    linarith
  have hpos := hg.re_dotProduct_pos hxne
  have hquad : star x ⬝ᵥ ((f.submatrix e e) *ᵥ x) =
      Complex.ofReal ((f v v).re * ((f u u).re * (f v v).re - ‖f u v‖ ^ 2)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, Matrix.submatrix_apply,
      e, x, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Complex.star_def]
    have hstarv : starRingEnd ℂ (f v v) = Complex.ofReal (f v v).re := by
      conv_lhs => rw [hfvv]
      exact Complex.conj_ofReal _
    have hnorm : f u v * f v u = Complex.ofReal (‖f u v‖ ^ 2) := by
      rw [hfvu, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hzero : f v u * f v v + f v v * -(f v u) = 0 := by ring
    rw [hzero, mul_zero, add_zero, hstarv]
    conv_lhs =>
      arg 2
      rw [mul_neg, ← sub_eq_add_neg, hfuu, hfvv, hnorm]
    push_cast
    ring
  rw [hquad] at hpos
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hpos
  nlinarith

/-- Conjugate symmetry of complex coherence for a positive-definite Hermitian matrix. -/
theorem complexCoherence_conj_symm {ι : Type*} {f : Matrix ι ι ℂ}
    (hf : f.PosDef) (u v : ι) :
    starRingEnd ℂ (complexCoherence f u v) = complexCoherence f v u := by
  have hvu : starRingEnd ℂ (f u v) = f v u := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
      congr_fun (congr_fun hf.isHermitian v) u
  rw [complexCoherence_def, complexCoherence_def, map_div₀, hvu, Complex.conj_ofReal,
    mul_comm (f u u).re]

/-- Symmetry of real coherence for a positive-definite Hermitian matrix. -/
theorem coherence_symm {ι : Type*} {f : Matrix ι ι ℂ}
    (hf : f.PosDef) (u v : ι) :
    coherence f u v = coherence f v u := by
  rw [coherence_def, coherence_def, ← complexCoherence_conj_symm hf u v, Complex.norm_conj]

/-- Real coherence is always nonnegative. -/
theorem coherence_nonneg {ι : Type*} (f : Matrix ι ι ℂ) (u v : ι) :
    0 ≤ coherence f u v :=
  norm_nonneg _

/-- Self-coherence of a positive-definite Hermitian matrix equals `1`. -/
theorem complexCoherence_self {ι : Type*} {f : Matrix ι ι ℂ} (hf : f.PosDef) (u : ι) :
    complexCoherence f u u = 1 := by
  have hpos : 0 < (f u u).re := posDef_re_diag_pos hf u
  have hfuu : f u u = Complex.ofReal (f u u).re := isHermitian_diag_eq_ofReal hf.isHermitian u
  rw [complexCoherence_def, Real.sqrt_mul_self hpos.le, hfuu]
  have hne : (Complex.ofReal (f u u).re) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  exact div_self hne

/-- Real self-coherence of a positive-definite Hermitian matrix equals `1`. -/
theorem coherence_self {ι : Type*} {f : Matrix ι ι ℂ} (hf : f.PosDef) (u : ι) :
    coherence f u u = 1 := by
  rw [coherence_def, complexCoherence_self hf u, norm_one]

/-- Distinct coordinates of a positive-definite Hermitian matrix have coherence strictly less
than `1`. -/
theorem coherence_lt_one_of_ne {ι : Type*} {f : Matrix ι ι ℂ} (hf : f.PosDef)
    {u v : ι} (hne : u ≠ v) :
    coherence f u v < 1 := by
  have hu : 0 < (f u u).re := posDef_re_diag_pos hf u
  have hv : 0 < (f v v).re := posDef_re_diag_pos hf v
  have hsqrt_pos : 0 < Real.sqrt ((f u u).re * (f v v).re) :=
    Real.sqrt_pos.mpr (mul_pos hu hv)
  have hsq : ‖f u v‖ ^ 2 < (f u u).re * (f v v).re := norm_sq_lt_mul_re_diag_of_posDef hf hne
  have hnorm_lt : ‖f u v‖ < Real.sqrt ((f u u).re * (f v v).re) := by
    have := Real.sqrt_lt_sqrt (sq_nonneg ‖f u v‖) hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  rw [coherence_def, complexCoherence_def, norm_div, Complex.norm_of_nonneg hsqrt_pos.le]
  exact (div_lt_one hsqrt_pos).mpr hnorm_lt

/-- Coherence of a positive-definite Hermitian matrix is bounded above by `1`. -/
theorem coherence_le_one {ι : Type*} {f : Matrix ι ι ℂ} (hf : f.PosDef) (u v : ι) :
    coherence f u v ≤ 1 := by
  by_cases h : u = v
  · subst h
    rw [coherence_self hf u]
  · exact (coherence_lt_one_of_ne hf h).le

/-- Conjugate symmetry of complex partial coherence for a positive-definite Hermitian matrix. -/
theorem complexPartialCoherence_conj_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix ι ι ℂ} (hf : f.PosDef) (u v : ι) :
    starRingEnd ℂ (complexPartialCoherence f u v) = complexPartialCoherence f v u := by
  rw [complexPartialCoherence_eq_neg_complexCoherence_inv,
    complexPartialCoherence_eq_neg_complexCoherence_inv, map_neg,
    complexCoherence_conj_symm hf.inv u v]

/-- Symmetry of real partial coherence for a positive-definite Hermitian matrix. -/
theorem partialCoherence_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Matrix ι ι ℂ}
    (hf : f.PosDef) (u v : ι) :
    partialCoherence f u v = partialCoherence f v u := by
  rw [partialCoherence_eq_coherence_inv, partialCoherence_eq_coherence_inv,
    coherence_symm hf.inv u v]

/-- Real partial coherence is always nonnegative. -/
theorem partialCoherence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ) (u v : ι) :
    0 ≤ partialCoherence f u v :=
  norm_nonneg _

/-- Diagonal complex partial coherence of a positive-definite Hermitian matrix equals `-1`. -/
theorem complexPartialCoherence_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix ι ι ℂ} (hf : f.PosDef) (u : ι) :
    complexPartialCoherence f u u = -1 := by
  rw [complexPartialCoherence_eq_neg_complexCoherence_inv, complexCoherence_self hf.inv u]

/-- Diagonal real partial coherence of a positive-definite Hermitian matrix equals `1`. -/
theorem partialCoherence_self {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Matrix ι ι ℂ}
    (hf : f.PosDef) (u : ι) :
    partialCoherence f u u = 1 := by
  rw [partialCoherence_eq_coherence_inv, coherence_self hf.inv u]

/-- Distinct coordinates of a positive-definite Hermitian matrix have partial coherence strictly
less than `1`. -/
theorem partialCoherence_lt_one_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix ι ι ℂ} (hf : f.PosDef) {u v : ι} (hne : u ≠ v) :
    partialCoherence f u v < 1 := by
  rw [partialCoherence_eq_coherence_inv]
  exact coherence_lt_one_of_ne hf.inv hne

/-- Partial coherence of a positive-definite Hermitian matrix is bounded above by `1`. -/
theorem partialCoherence_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Matrix ι ι ℂ}
    (hf : f.PosDef) (u v : ι) :
    partialCoherence f u v ≤ 1 := by
  rw [partialCoherence_eq_coherence_inv]
  exact coherence_le_one hf.inv u v

/-! ### Population Partial Regression and Rotation Vectors -/

/-- Population frequency-domain partial regression coefficient vector
$\beta_v = -g_{-v, v} / g_{v, v}$ associated with precision matrix $g = f^{-1}$. -/
noncomputable def partialRegCoeff {ι : Type*} (g : Matrix ι ι ℂ) (v : ι) :
    {i : ι // i ≠ v} → ℂ :=
  fun i ↦ -(g i.1 v) / g v v

/-- Unfolding identity for `ProbabilityTheory.partialRegCoeff`. -/
theorem partialRegCoeff_def {ι : Type*} (g : Matrix ι ι ℂ) (v : ι) :
    partialRegCoeff g v = fun i ↦ -(g i.1 v) / g v v := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.partialRegCoeff`. -/
@[simp, grind =]
theorem partialRegCoeff_apply {ι : Type*} (g : Matrix ι ι ℂ) (v : ι) (i : {k : ι // k ≠ v}) :
    partialRegCoeff g v i = -(g i.1 v) / g v v := by
  rfl

/-- Population de-biasing rotation vector $\gamma_{-v, u}$ associated with precision matrix
$g = f^{-1}$, defined so that
$\gamma_{-v, u}^H(i) = g_{v, v} g_{u, i} - g_{u, v} g_{v, i}$. -/
def partialRotationVec {ι : Type*} (g : Matrix ι ι ℂ) (v u : ι) : {i : ι // i ≠ v} → ℂ :=
  fun i ↦ starRingEnd ℂ (g v v * g u i.1 - g u v * g v i.1)

/-- Unfolding identity for `ProbabilityTheory.partialRotationVec`. -/
theorem partialRotationVec_def {ι : Type*} (g : Matrix ι ι ℂ) (v u : ι) :
    partialRotationVec g v u =
      fun i ↦ starRingEnd ℂ (g v v * g u i.1 - g u v * g v i.1) := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.partialRotationVec`. -/
@[simp, grind =]
theorem partialRotationVec_apply {ι : Type*} (g : Matrix ι ι ℂ) (v u : ι)
    (i : {k : ι // k ≠ v}) :
    partialRotationVec g v u i = starRingEnd ℂ (g v v * g u i.1 - g u v * g v i.1) := by
  rfl

/-- Rescaling the $u$-th partial regression coefficient $\beta_{v, u}$ by
$\sqrt{(f^{-1})_{v, v} / (f^{-1})_{u, u}}$ recovers the complex partial coherence
$\rho_{u, v}$. -/
theorem partialRegCoeff_mul_sqrt_ratio_eq_complexPartialCoherence {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : Matrix ι ι ℂ} (hf : f.PosDef) {u v : ι} (hne : u ≠ v) :
    partialRegCoeff f⁻¹ v ⟨u, hne⟩ *
        Complex.ofReal (Real.sqrt ((f⁻¹ v v).re / (f⁻¹ u u).re)) =
      complexPartialCoherence f u v := by
  have hu : 0 < (f⁻¹ u u).re := posDef_re_diag_pos hf.inv u
  have hv : 0 < (f⁻¹ v v).re := posDef_re_diag_pos hf.inv v
  have hfvv : f⁻¹ v v = Complex.ofReal (f⁻¹ v v).re :=
    isHermitian_diag_eq_ofReal hf.inv.isHermitian v
  rw [partialRegCoeff_apply, complexPartialCoherence_def, complexPartialCoherenceOfInv_def, hfvv]
  have hreal : Real.sqrt ((f⁻¹ v v).re / (f⁻¹ u u).re) / (f⁻¹ v v).re =
      (Real.sqrt ((f⁻¹ u u).re * (f⁻¹ v v).re))⁻¹ := by
    rw [Real.sqrt_div hv.le, Real.sqrt_mul hu.le]
    have hsu : Real.sqrt (f⁻¹ u u).re ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hsv : Real.sqrt (f⁻¹ v v).re ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq : Real.sqrt (f⁻¹ v v).re ^ 2 = (f⁻¹ v v).re := Real.sq_sqrt hv.le
    field_simp [hsu, hsv, hv.ne']
    nlinarith [hsq]
  calc
    -(f⁻¹ u v) / Complex.ofReal (f⁻¹ v v).re *
        Complex.ofReal (Real.sqrt ((f⁻¹ v v).re / (f⁻¹ u u).re))
        = -(f⁻¹ u v) *
            Complex.ofReal (Real.sqrt ((f⁻¹ v v).re / (f⁻¹ u u).re) / (f⁻¹ v v).re) := by
          rw [Complex.ofReal_div]
          ring
    _ = -(f⁻¹ u v) * Complex.ofReal (Real.sqrt ((f⁻¹ u u).re * (f⁻¹ v v).re))⁻¹ := by
          rw [hreal]
    _ = -(f⁻¹ u v) / Complex.ofReal (Real.sqrt ((f⁻¹ u u).re * (f⁻¹ v v).re)) := by
          rw [Complex.ofReal_inv, div_eq_mul_inv]

/-- Exact orthogonality of the population rotation vector $\gamma_{-v, u}$ against the
$(v, v)$-deleted principal submatrix $f_{-v, -v}$: for every
$w \in \mathbb{C}^{\iota \setminus \{v\}}$,
$\gamma_{-v, u}^H f_{-v, -v} w = (f^{-1})_{v, v} w_u$. -/
theorem partialRotationVec_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix ι ι ℂ} (hf : f.PosDef) {u v : ι} (hne : u ≠ v)
    (w : {i : ι // i ≠ v} → ℂ) :
    (star (partialRotationVec f⁻¹ v u)) ⬝ᵥ
        ((f.submatrix Subtype.val Subtype.val) *ᵥ w) =
      f⁻¹ v v * w ⟨u, hne⟩ := by
  have hff : f⁻¹ * f = 1 := Matrix.nonsing_inv_mul f hf.isUnit_det
  simp only [dotProduct, Pi.star_apply, partialRotationVec_apply, Matrix.mulVec,
    Matrix.submatrix_apply, Complex.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  have hswap :
      (∑ i : {i : ι // i ≠ v}, (f⁻¹ v v * f⁻¹ u i.1 - f⁻¹ u v * f⁻¹ v i.1) *
          ∑ j : {j : ι // j ≠ v}, f i.1 j.1 * w j) =
      ∑ j : {j : ι // j ≠ v},
        (∑ i : {i : ι // i ≠ v},
          (f⁻¹ v v * f⁻¹ u i.1 - f⁻¹ u v * f⁻¹ v i.1) * f i.1 j.1) * w j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ j : {j : ι // j ≠ v},
      (∑ i : {i : ι // i ≠ v},
        (f⁻¹ v v * f⁻¹ u i.1 - f⁻¹ u v * f⁻¹ v i.1) * f i.1 j.1) =
      if j = ⟨u, hne⟩ then f⁻¹ v v else 0 := by
    intro j
    have hextend :
        (∑ i : {i : ι // i ≠ v},
          (f⁻¹ v v * f⁻¹ u i.1 - f⁻¹ u v * f⁻¹ v i.1) * f i.1 j.1) =
        ∑ i : ι, (f⁻¹ v v * f⁻¹ u i - f⁻¹ u v * f⁻¹ v i) * f i j.1 := by
      rw [Matrix.sum_subtype_ne_eq_sub v
        (fun i ↦ (f⁻¹ v v * f⁻¹ u i - f⁻¹ u v * f⁻¹ v i) * f i j.1)]
      ring
    rw [hextend]
    have hsplit :
        (∑ i : ι, (f⁻¹ v v * f⁻¹ u i - f⁻¹ u v * f⁻¹ v i) * f i j.1) =
        f⁻¹ v v * (∑ i : ι, f⁻¹ u i * f i j.1) -
        f⁻¹ u v * (∑ i : ι, f⁻¹ v i * f i j.1) := by
      simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have h1 : (∑ i : ι, f⁻¹ u i * f i j.1) = if u = j.1 then 1 else 0 := by
      have := congr_fun (congr_fun hff u) j.1
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have h2 : (∑ i : ι, f⁻¹ v i * f i j.1) = 0 := by
      have := congr_fun (congr_fun hff v) j.1
      simpa [Matrix.mul_apply, Matrix.one_apply, j.2.symm] using this
    rw [h1, h2, mul_zero, sub_zero]
    by_cases hj : j = ⟨u, hne⟩
    · subst hj
      simp
    · have hne' : u ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
      simp [hj, hne']
  simp_rw [hinner]
  rw [Finset.sum_eq_single ⟨u, hne⟩]
  · simp
  · intro j _ hju
    simp [hju]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-! ### Asymptotic Covariance Matrix $V(c_{K_2}, \rho)$ and Its Inverse -/

/-- The $2 \times 2$ real asymptotic covariance matrix $V(c_{K_2}, \rho)$ of the real and
imaginary parts of a complex coherence or partial coherence estimator at population value $\rho$
with kernel constant $c_{K_2}$. -/
noncomputable def coherenceAsympCov (cK2 : ℝ) (ρ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (cK2 * (1 - ‖ρ‖ ^ 2) / 2) •
    !![1 - ρ.re ^ 2, -(ρ.re * ρ.im); -(ρ.re * ρ.im), 1 - ρ.im ^ 2]

/-- Unfolding identity for `ProbabilityTheory.coherenceAsympCov`. -/
theorem coherenceAsympCov_def (cK2 : ℝ) (ρ : ℂ) :
    coherenceAsympCov cK2 ρ =
      (cK2 * (1 - ‖ρ‖ ^ 2) / 2) •
        !![1 - ρ.re ^ 2, -(ρ.re * ρ.im); -(ρ.re * ρ.im), 1 - ρ.im ^ 2] := by
  rfl

/-- The exact inverse $V(c_{K_2}, \rho)^{-1}$ of the asymptotic covariance matrix
`coherenceAsympCov`. -/
noncomputable def coherenceAsympCovInv (cK2 : ℝ) (ρ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / (cK2 * (1 - ‖ρ‖ ^ 2) ^ 2)) •
    !![1 - ρ.im ^ 2, ρ.re * ρ.im; ρ.re * ρ.im, 1 - ρ.re ^ 2]

/-- Unfolding identity for `ProbabilityTheory.coherenceAsympCovInv`. -/
theorem coherenceAsympCovInv_def (cK2 : ℝ) (ρ : ℂ) :
    coherenceAsympCovInv cK2 ρ =
      (2 / (cK2 * (1 - ‖ρ‖ ^ 2) ^ 2)) •
        !![1 - ρ.im ^ 2, ρ.re * ρ.im; ρ.re * ρ.im, 1 - ρ.re ^ 2] := by
  rfl

/-- Symmetry of `coherenceAsympCov`. -/
theorem coherenceAsympCov_isSymm (cK2 : ℝ) (ρ : ℂ) :
    (coherenceAsympCov cK2 ρ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coherenceAsympCov_def]

/-- Symmetry of `coherenceAsympCovInv`. -/
theorem coherenceAsympCovInv_isSymm (cK2 : ℝ) (ρ : ℂ) :
    (coherenceAsympCovInv cK2 ρ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coherenceAsympCovInv_def]

/-- Helper identity expressing `‖ρ‖ ^ 2` in terms of `ρ.re` and `ρ.im`. -/
private theorem complex_norm_sq_eq (ρ : ℂ) : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Determinant of the asymptotic covariance matrix:
$\det V(c_{K_2}, \rho) = \frac{c_{K_2}^2}{4} (1 - |\rho|^2)^3$. -/
theorem det_coherenceAsympCov (cK2 : ℝ) (ρ : ℂ) :
    (coherenceAsympCov cK2 ρ).det = (cK2 ^ 2 / 4) * (1 - ‖ρ‖ ^ 2) ^ 3 := by
  rw [coherenceAsympCov_def, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [complex_norm_sq_eq]
  ring

/-- Right-inverse identity $V(c_{K_2}, \rho) V(c_{K_2}, \rho)^{-1} = I_2$ for $c_{K_2} \neq 0$
and $|\rho| < 1$. -/
theorem coherenceAsympCov_mul_inv {cK2 : ℝ} {ρ : ℂ} (hcK2 : cK2 ≠ 0) (hρ : ‖ρ‖ < 1) :
    coherenceAsympCov cK2 ρ * coherenceAsympCovInv cK2 ρ = 1 := by
  have h1 : 1 - ‖ρ‖ ^ 2 ≠ 0 := by
    have hlt : ‖ρ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ρ]
    linarith
  ext i j
  rw [coherenceAsympCov_def, coherenceAsympCovInv_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
  · have hnsq := complex_norm_sq_eq ρ
    field_simp [hcK2, h1]
    nlinarith [hnsq]
  · field_simp [hcK2, h1]
    ring
  · field_simp [hcK2, h1]
    ring
  · have hnsq := complex_norm_sq_eq ρ
    field_simp [hcK2, h1]
    nlinarith [hnsq]

/-- Left-inverse identity $V(c_{K_2}, \rho)^{-1} V(c_{K_2}, \rho) = I_2$ for $c_{K_2} \neq 0$
and $|\rho| < 1$. -/
theorem coherenceAsympCovInv_mul {cK2 : ℝ} {ρ : ℂ} (hcK2 : cK2 ≠ 0) (hρ : ‖ρ‖ < 1) :
    coherenceAsympCovInv cK2 ρ * coherenceAsympCov cK2 ρ = 1 := by
  have hmul := coherenceAsympCov_mul_inv hcK2 hρ
  have htr := congr_arg Matrix.transpose hmul
  rw [Matrix.transpose_mul, Matrix.transpose_one,
    (coherenceAsympCov_isSymm cK2 ρ).eq, (coherenceAsympCovInv_isSymm cK2 ρ).eq] at htr
  exact htr

/-- The matrix inverse of `coherenceAsympCov cK2 ρ` equals `coherenceAsympCovInv cK2 ρ`. -/
theorem inv_coherenceAsympCov {cK2 : ℝ} {ρ : ℂ} (hcK2 : cK2 ≠ 0) (hρ : ‖ρ‖ < 1) :
    (coherenceAsympCov cK2 ρ)⁻¹ = coherenceAsympCovInv cK2 ρ :=
  Matrix.inv_eq_right_inv (coherenceAsympCov_mul_inv hcK2 hρ)

/-- Nonnegativity of the quadratic form $x^\top V(c_{K_2}, \rho) x$ for $c_{K_2} \ge 0$ and
$|\rho| \le 1$. -/
theorem coherenceQuadForm_nonneg {cK2 : ℝ} {ρ : ℂ} (hcK2 : 0 ≤ cK2) (hρ : ‖ρ‖ ≤ 1)
    (x : Fin 2 → ℝ) :
    0 ≤ x ⬝ᵥ (coherenceAsympCov cK2 ρ *ᵥ x) := by
  have h1 : 0 ≤ 1 - ‖ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
  have hscale : 0 ≤ cK2 * (1 - ‖ρ‖ ^ 2) / 2 := by positivity
  have hform :
      x ⬝ᵥ (coherenceAsympCov cK2 ρ *ᵥ x) =
        (cK2 * (1 - ‖ρ‖ ^ 2) / 2) *
          ((1 - ‖ρ‖ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + (ρ.im * x 0 - ρ.re * x 1) ^ 2) := by
    rw [coherenceAsympCov_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.isValue]
    rw [complex_norm_sq_eq]
    ring
  rw [hform]
  exact mul_nonneg hscale (by positivity)

/-- Positive definiteness of $V(c_{K_2}, \rho)$ when $c_{K_2} > 0$ and $|\rho| < 1$. -/
theorem coherenceAsympCov_posDef {cK2 : ℝ} {ρ : ℂ} (hcK2 : 0 < cK2) (hρ : ‖ρ‖ < 1) :
    (coherenceAsympCov cK2 ρ).PosDef := by
  have hherm : (coherenceAsympCov cK2 ρ).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (coherenceAsympCov_isSymm cK2 ρ).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro x hx
  have h1 : 0 < 1 - ‖ρ‖ ^ 2 := by nlinarith [norm_nonneg ρ]
  have hscale : 0 < cK2 * (1 - ‖ρ‖ ^ 2) / 2 := by positivity
  have hxsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i <;> simp [hx0, hx1]
  have hform :
      star x ⬝ᵥ (coherenceAsympCov cK2 ρ *ᵥ x) =
        (cK2 * (1 - ‖ρ‖ ^ 2) / 2) *
          ((1 - ‖ρ‖ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + (ρ.im * x 0 - ρ.re * x 1) ^ 2) := by
    rw [coherenceAsympCov_def]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Fin.isValue]
    rw [complex_norm_sq_eq]
    ring
  rw [hform]
  exact mul_pos hscale (by positivity)

/-- Positive definiteness of $V(c_{K_2}, \rho)^{-1}$ when $c_{K_2} > 0$ and $|\rho| < 1$. -/
theorem coherenceAsympCovInv_posDef {cK2 : ℝ} {ρ : ℂ} (hcK2 : 0 < cK2) (hρ : ‖ρ‖ < 1) :
    (coherenceAsympCovInv cK2 ρ).PosDef := by
  rw [← inv_coherenceAsympCov hcK2.ne' hρ]
  exact (coherenceAsympCov_posDef hcK2 hρ).inv

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: the $2 \times 2$ complex Hermitian matrix
$\begin{pmatrix} 2 & i \\ -i & 2 \end{pmatrix}$ is positive definite, has non-real complex partial
coherence $i / 2$ with magnitude $1 / 2 \in (0, 1)$, and yields a positive-definite asymptotic
covariance matrix at $c_{K_2} = 2 / 3$. -/
theorem exists_posDef_partialCoherence_witness :
    ∃ f : Matrix (Fin 2) (Fin 2) ℂ,
      f.PosDef ∧
      0 < partialCoherence f 0 1 ∧
      partialCoherence f 0 1 < 1 ∧
      (coherenceAsympCov (2 / 3) (complexPartialCoherence f 0 1)).PosDef := by
  let f : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), Complex.I; -Complex.I, 2]
  have hf_herm : f.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, Matrix.conjTranspose_apply]
  have hf_pos : f.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hf_herm ?_
    intro x hx
    have hquad : star x ⬝ᵥ (f *ᵥ x) =
        Complex.ofReal (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, f, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Complex.star_def]
      have h0 : starRingEnd ℂ (x 0) * x 0 = Complex.ofReal (‖x 0‖ ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : starRingEnd ℂ (x 1) * x 1 = Complex.ofReal (‖x 1‖ ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : starRingEnd ℂ (x 0 + Complex.I * x 1) * (x 0 + Complex.I * x 1) =
          Complex.ofReal (‖x 0 + Complex.I * x 1‖ ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_add, Complex.ofReal_add, ← h0, ← h1, ← h2]
      simp only [map_add, map_mul, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hpos_real : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2 := by
      have hx01 : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : x 0 = 0 := by
          have : ‖x 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have h1 : x 1 = 0 := by
          have : ‖x 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        apply hx
        ext i
        fin_cases i <;> simp [h0, h1]
      positivity
    rw [hquad, Complex.lt_def, Complex.zero_re, Complex.ofReal_re, Complex.zero_im,
      Complex.ofReal_im]
    exact ⟨hpos_real, rfl⟩
  have hfinv : f⁻¹ = (3 : ℂ)⁻¹ • !![(2 : ℂ), -Complex.I; Complex.I, 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hcpcoh : complexPartialCoherence f 0 1 = Complex.I / 2 := by
    rw [complexPartialCoherence_def, complexPartialCoherenceOfInv_def, hfinv]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Fin.isValue]
    have hre : ((3 : ℂ)⁻¹ * 2).re = (2 : ℝ) / 3 := by
      have : (3 : ℂ)⁻¹ * 2 = Complex.ofReal ((2 : ℝ) / 3) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre, Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    push_cast
    ring
  have hpcoh : partialCoherence f 0 1 = 1 / 2 := by
    rw [partialCoherence_def, hcpcoh, norm_div, Complex.norm_I, Complex.norm_ofNat]
  refine ⟨f, hf_pos, by rw [hpcoh]; norm_num, by rw [hpcoh]; norm_num, ?_⟩
  refine coherenceAsympCov_posDef (by norm_num) ?_
  rw [← partialCoherence_def, hpcoh]
  norm_num

end ProbabilityTheory
