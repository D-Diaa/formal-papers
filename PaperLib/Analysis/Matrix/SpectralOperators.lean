module

public import PaperLib.Analysis.Matrix.SpectralTruncation
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Tactic.Positivity

/-!
# Spectral Matrix Operators, Positive Minimum Eigenvalue, and Loewner Bridges

For finite matrices over semirings, star-ordered fields, and `[RCLike 𝕜]` (`ℝ` or `ℂ`), this
module provides foundational spectral and coordinate operators inside `namespace Matrix`:

1. **Row-selection matrices (`rowSelection`, `rowSelectionFinset`)**: coordinate restriction along
   `ι : m → n`, submatrix identities, orthonormality, and projections for injective `ι`.
2. **Diagonal shifts (`shiftDiag`)**: additive regularization `A + c • 1`, Hermiticity, PSD/PD
   preservation, Loewner scaling `(c₁ / c₂) • shiftDiag A c₂ ≤ shiftDiag A c₁`, and eigenvalues.
3. **Smallest positive eigenvalue (`IsHermitian.posMinEigenvalue`)**: infimum of strictly positive
   eigenvalues (default `0`), `A ≠ 0` criterion, Rayleigh bound on `(ker A)ᗮ`, and Loewner
   monotonicity under kernel inclusion.
4. **Top-`b` spectral truncation (`PosSemidef.spectralTrunc`)**: PSD truncation
   `topEigenProj b * A`, Loewner bound `spectralTrunc ≤ A`, rank `≤ b`, and sorted eigenvalues.
5. **Generalized Nyström PSD & Loewner domination**: Moore–Penrose `(Cᴴ * C).pinv * Cᴴ`,
   `S * (R * R.pinv) * S`, Hermiticity, PSD, `genNystromApprox M Ω Ω ≤ M`, and rank `≤ card r`.
6. **Loewner congruence, norm, and square-root bridges**: quadratic-form characterization of `≤`,
   `A ≤ c • 1 ↔ ‖A‖ ≤ c`, congruence monotonicity, and `CFC.sqrt H * P * CFC.sqrt H` symmetry.
7. **Concrete `Fin 2` witnesses**: singular PSD truncation/Nyström witness and kernel-inclusion
   sharpness counterexample.

## Main declarations

- `Matrix.rowSelection`, `Matrix.rowSelectionFinset`, projection and submatrix API.
- `Matrix.shiftDiag`, `Matrix.PosSemidef.smul_shiftDiag_le_shiftDiag`,
  `Matrix.IsHermitian.eigenvalues₀_shiftDiag`.
- `Matrix.IsHermitian.posMinEigenvalue`, `Matrix.PosSemidef.posMinEigenvalue_pos_iff_ne_zero`,
  `Matrix.PosSemidef.posMinEigenvalue_mul_norm_sq_le_re_inner_of_orthogonal_ker`,
  `Matrix.PosSemidef.posMinEigenvalue_le_posMinEigenvalue_of_le_of_ker_le`.
- `Matrix.PosSemidef.spectralTrunc`, `Matrix.PosSemidef.spectralTrunc_le`,
  `Matrix.PosSemidef.rank_spectralTrunc_le`, `Matrix.PosSemidef.eigenvalues₀_spectralTrunc`.
- `Matrix.isMoorePenroseInverse_pinv_conjTranspose_mul_self_mul_conjTranspose`,
  `Matrix.PosSemidef.genNystromApprox_posSemidef`, `Matrix.PosSemidef.genNystromApprox_le`,
  `Matrix.genNystromApprox_rank_le`.
- `Matrix.IsHermitian.le_smul_one_iff_re_inner_le`,
  `Matrix.PosSemidef.le_smul_one_iff_l2_opNorm_le`,
  `Matrix.conjTranspose_mul_le_conjTranspose_mul`,
  `Matrix.mul_conjTranspose_le_mul_conjTranspose`,
  `Matrix.PosSemidef.maxEigenvalue_sqrt_mul_mul_sqrt_comm`,
  `Matrix.PosDef.minEigenvalue_sqrt_mul_mul_sqrt_comm`, `Matrix.PosDef.sqrt_mul_mul_sqrt_posDef`.
- `Matrix.exists_singular_posSemidef_spectralTrunc_genNystrom_fin_two`,
  `Matrix.exists_le_posMinEigenvalue_gt_fin_two`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Row-Selection Matrices -/

section RowSelection

/-- Coordinate row-selection matrix selecting rows along `ι : m → n`: entry `(i, j)` is `1`
when `ι i = j` and `0` otherwise. -/
def rowSelection {m n R : Type*} [Zero R] [One R] [DecidableEq n] (ι : m → n) :
    Matrix m n R :=
  Matrix.of fun i j ↦ if ι i = j then 1 else 0

/-- Definitional formula for `Matrix.rowSelection`. -/
theorem rowSelection_def {m n R : Type*} [Zero R] [One R] [DecidableEq n] (ι : m → n) :
    rowSelection (R := R) ι = Matrix.of fun i j ↦ if ι i = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.rowSelection`. -/
@[simp, grind =]
theorem rowSelection_apply {m n R : Type*} [Zero R] [One R] [DecidableEq n] (ι : m → n)
    (i : m) (j : n) :
    rowSelection (R := R) ι i j = if ι i = j then 1 else 0 := by rfl

/-- `rowSelection ι` coincides with selecting rows `ι` from the `n × n` identity matrix. -/
theorem rowSelection_eq_submatrix_one {m n R : Type*} [Zero R] [One R] [DecidableEq n]
    (ι : m → n) : rowSelection (R := R) ι = (1 : Matrix n n R).submatrix ι id := by
  ext i j; simp [Matrix.one_apply]

/-- Conjugate transpose of `rowSelection ι` equals its transpose when `star 1 = 1` and
`star 0 = 0`. -/
theorem rowSelection_conjTranspose {m n R : Type*} [Semiring R] [StarRing R] [DecidableEq n]
    (ι : m → n) : (rowSelection (R := R) ι)ᴴ = (rowSelection (R := R) ι)ᵀ := by
  ext j i; simp only [conjTranspose_apply, transpose_apply, rowSelection_apply]
  split_ifs <;> simp

/-- Entrywise evaluation of `(rowSelection ι)ᴴ`. -/
theorem rowSelection_conjTranspose_apply {m n R : Type*} [Semiring R] [StarRing R] [DecidableEq n]
    (ι : m → n) (j : n) (i : m) :
    (rowSelection (R := R) ι)ᴴ j i = if ι i = j then 1 else 0 := by
  rw [rowSelection_conjTranspose, transpose_apply, rowSelection_apply]

/-- Left multiplication by `rowSelection ι` extracts rows along `ι`. -/
theorem rowSelection_mul {m n p R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (ι : m → n) (A : Matrix n p R) : rowSelection (R := R) ι * A = A.submatrix ι id := by
  ext i k; simp [Matrix.mul_apply]

/-- Right multiplication by `(rowSelection ι)ᴴ` extracts columns along `ι`. -/
theorem mul_rowSelection_conjTranspose {l m n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] (A : Matrix l n R) (ι : m → n) :
    A * (rowSelection (R := R) ι)ᴴ = A.submatrix id ι := by
  ext k j; simp [Matrix.mul_apply, rowSelection_conjTranspose, eq_comm]

/-- Two-sided compression by `rowSelection ι` extracts `A.submatrix ι ι`. -/
theorem rowSelection_mul_mul_rowSelection_conjTranspose {m n R : Type*} [Fintype n]
    [DecidableEq n] [Semiring R] [StarRing R] (A : Matrix n n R) (ι : m → n) :
    rowSelection (R := R) ι * A * (rowSelection (R := R) ι)ᴴ = A.submatrix ι ι := by
  rw [rowSelection_mul, mul_rowSelection_conjTranspose]; rfl

/-- For an injective map `ι : m → n`, the rows of `rowSelection ι` are orthonormal:
`rowSelection ι * (rowSelection ι)ᴴ = 1`. -/
theorem rowSelection_mul_conjTranspose_self {m n R : Type*} [Fintype n] [DecidableEq m]
    [DecidableEq n] [Semiring R] [StarRing R] {ι : m → n} (hι : Function.Injective ι) :
    rowSelection (R := R) ι * (rowSelection (R := R) ι)ᴴ = 1 := by
  nth_rewrite 1 [← Matrix.mul_one (rowSelection (R := R) ι)]
  rw [rowSelection_mul_mul_rowSelection_conjTranspose (1 : Matrix n n R) ι]
  ext i j; simp [Matrix.one_apply, hι.eq_iff]

private lemma conjTranspose_mul_rowSelection_eq_diagonal {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq n] {ι : m → n} (hι : Function.Injective ι) :
    (rowSelection (R := 𝕜) ι)ᴴ * rowSelection (R := 𝕜) ι =
      diagonal (fun i ↦ if ∃ k : m, ι k = i then (1 : 𝕜) else 0) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, rowSelection_conjTranspose_apply, rowSelection_apply,
    diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hterm : ∀ x : m, (if ι x = i then (1 : 𝕜) else 0) *
        (if ι x = i then 1 else 0) = if ι x = i then 1 else 0 := fun x ↦ by split_ifs <;> simp
    simp_rw [hterm]
    by_cases hex : ∃ k : m, ι k = i
    · obtain ⟨k, hk⟩ := hex
      simp only [show ∃ k : m, ι k = i from ⟨k, hk⟩, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun x _ hxk ↦ ite_eq_right_iff.mpr fun hx ↦
        absurd (hι (hx.trans hk.symm)) hxk) (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp [hk]
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hx ↦ absurd ⟨x, hx⟩ hex
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    all_goals simp

/-- For injective `ι`, `(rowSelection ι)ᴴ * rowSelection ι` is an orthogonal projection
(`IsStarProjection`). -/
theorem isStarProjection_conjTranspose_mul_rowSelection {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {ι : m → n} (hι : Function.Injective ι) :
    IsStarProjection ((rowSelection (R := 𝕜) ι)ᴴ * rowSelection (R := 𝕜) ι) := by
  classical
  refine ⟨?_, ?_⟩
  · change (_ * _) * (_ * _) = _
    rw [Matrix.mul_assoc ((rowSelection (R := 𝕜) ι)ᴴ),
      ← Matrix.mul_assoc (rowSelection (R := 𝕜) ι), rowSelection_mul_conjTranspose_self hι,
      Matrix.one_mul]
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]

/-- `(rowSelection ι)ᴴ * rowSelection ι` is positive semidefinite over `[RCLike 𝕜]`. -/
theorem posSemidef_conjTranspose_mul_rowSelection {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq n] (ι : m → n) :
    ((rowSelection (R := 𝕜) ι)ᴴ * rowSelection (R := 𝕜) ι).PosSemidef := by
  have hdiag : (rowSelection (R := 𝕜) ι)ᴴ * rowSelection (R := 𝕜) ι =
      diagonal (fun i : n ↦ ((Finset.univ.filter (fun k : m ↦ ι k = i)).card : 𝕜)) := by
    ext i j
    simp only [Matrix.mul_apply, rowSelection_conjTranspose_apply, rowSelection_apply,
      diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Finset.card_filter]
      push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hij
      all_goals simp
  rw [hdiag]; exact PosSemidef.diagonal fun _ ↦ Nat.cast_nonneg _

/-- For injective `ι`, `(rowSelection ι)ᴴ * rowSelection ι ≤ 1` in the Loewner order. -/
theorem conjTranspose_mul_rowSelection_le_one {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq n] {ι : m → n} (hι : Function.Injective ι) :
    (rowSelection (R := 𝕜) ι)ᴴ * rowSelection (R := 𝕜) ι ≤ 1 := by
  rw [Matrix.le_iff, conjTranspose_mul_rowSelection_eq_diagonal hι, ← diagonal_one, diagonal_sub]
  exact PosSemidef.diagonal fun i ↦ by by_cases h : ∃ k : m, ι k = i <;> simp [h]

/-- Row-selection matrix associated to a finite subset `B : Finset n`. -/
abbrev rowSelectionFinset {n R : Type*} [Zero R] [One R] [DecidableEq n] (B : Finset n) :
    Matrix B n R :=
  rowSelection (Subtype.val : B → n)

/-- Orthonormality of `rowSelectionFinset B`:
`rowSelectionFinset B * (rowSelectionFinset B)ᴴ = 1`. -/
theorem rowSelectionFinset_mul_conjTranspose_self {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] (B : Finset n) :
    rowSelectionFinset (R := R) B * (rowSelectionFinset (R := R) B)ᴴ = 1 :=
  rowSelection_mul_conjTranspose_self Subtype.val_injective

/-- `(rowSelectionFinset B)ᴴ * rowSelectionFinset B` is an orthogonal projection. -/
theorem isStarProjection_conjTranspose_mul_rowSelectionFinset {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (B : Finset n) :
    IsStarProjection ((rowSelectionFinset (R := 𝕜) B)ᴴ * rowSelectionFinset (R := 𝕜) B) :=
  isStarProjection_conjTranspose_mul_rowSelection Subtype.val_injective

/-- `(rowSelectionFinset B)ᴴ * rowSelectionFinset B ≤ 1` in the Loewner order. -/
theorem conjTranspose_mul_rowSelectionFinset_le_one {n 𝕜 : Type*} [RCLike 𝕜]
    [DecidableEq n] (B : Finset n) :
    (rowSelectionFinset (R := 𝕜) B)ᴴ * rowSelectionFinset (R := 𝕜) B ≤ 1 :=
  conjTranspose_mul_rowSelection_le_one Subtype.val_injective

end RowSelection

/-! ### 2. Diagonal Shift and Scaling Domination -/

section ShiftDiag

/-- Additive diagonal shift `A + c • 1` of a square matrix `A`. -/
def shiftDiag {n R : Type*} [Semiring R] [DecidableEq n] (A : Matrix n n R) (c : R) :
    Matrix n n R :=
  A + c • (1 : Matrix n n R)

/-- Definitional formula for `Matrix.shiftDiag`. -/
theorem shiftDiag_def {n R : Type*} [Semiring R] [DecidableEq n] (A : Matrix n n R) (c : R) :
    shiftDiag A c = A + c • (1 : Matrix n n R) := by rfl

/-- Entrywise evaluation of `Matrix.shiftDiag`. -/
@[simp, grind =]
theorem shiftDiag_apply {n R : Type*} [Semiring R] [DecidableEq n] (A : Matrix n n R) (c : R)
    (i j : n) : shiftDiag A c i j = A i j + if i = j then c else 0 := by
  simp [shiftDiag_def, Matrix.one_apply]

/-- Zero shift leaves `A` unchanged. -/
@[simp]
theorem shiftDiag_zero {n R : Type*} [Semiring R] [DecidableEq n] (A : Matrix n n R) :
    shiftDiag A 0 = A := by simp [shiftDiag_def]

/-- Diagonal shifting by a self-adjoint scalar preserves Hermiticity. -/
theorem IsHermitian.shiftDiag {n R : Type*} [Semiring R] [StarRing R] [DecidableEq n]
    {A : Matrix n n R} (hA : A.IsHermitian) {c : R} (hc : star c = c) :
    (Matrix.shiftDiag A c).IsHermitian := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [conjTranspose_apply, shiftDiag_apply, hc, hA.apply]
  · simp [conjTranspose_apply, shiftDiag_apply, hij, Ne.symm hij, hA.apply]

/-- Diagonal shifting by a real scalar `(c : 𝕜)` preserves Hermiticity over `[RCLike 𝕜]`. -/
theorem IsHermitian.shiftDiag_real {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (Matrix.shiftDiag A (c : 𝕜)).IsHermitian := hA.shiftDiag (by simp)

/-- Diagonal shifting a PSD matrix by `0 ≤ c` yields a PSD matrix. -/
theorem PosSemidef.shiftDiag_posSemidef {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.shiftDiag A (c : 𝕜)).PosSemidef := by
  rw [shiftDiag_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hA.add (PosSemidef.one.smul hc)

/-- Diagonal shifting a PSD matrix by `0 < c` yields a positive-definite matrix. -/
theorem PosSemidef.shiftDiag_posDef {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (Matrix.shiftDiag A (c : 𝕜)).PosDef := by
  rw [shiftDiag_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact PosDef.posSemidef_add hA (PosDef.one.smul hc)

/-- Diagonal shifts are monotone in the shift parameter `c₁ ≤ c₂` in the Loewner order. -/
theorem shiftDiag_le_shiftDiag {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    (A : Matrix n n 𝕜) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    shiftDiag A (c₁ : 𝕜) ≤ shiftDiag A (c₂ : 𝕜) := by
  rw [Matrix.le_iff, shiftDiag_def, shiftDiag_def, add_sub_add_left_eq_sub, ← sub_smul,
    ← RCLike.ofReal_sub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact PosSemidef.one.smul (sub_nonneg.mpr hc)

/-- Scaling domination for shifted PSD matrices: if `A.PosSemidef` and `0 < c₁ ≤ c₂`, then
`(c₁ / c₂) • shiftDiag A c₂ ≤ shiftDiag A c₁`. -/
theorem PosSemidef.smul_shiftDiag_le_shiftDiag {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    (c₁ / c₂) • shiftDiag A (c₂ : 𝕜) ≤ shiftDiag A (c₁ : 𝕜) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hcancel : (c₁ / c₂ : 𝕜) * (c₂ : 𝕜) = (c₁ : 𝕜) := by
    rw [← RCLike.ofReal_div, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hc₂.ne']
  have hdiff : shiftDiag A (c₁ : 𝕜) - (c₁ / c₂) • shiftDiag A (c₂ : 𝕜) = (1 - c₁ / c₂) • A := by
    ext i j
    simp only [Matrix.sub_apply, shiftDiag_apply, Matrix.smul_apply, smul_eq_mul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    split_ifs <;> simp only [mul_add, add_zero, hcancel, RCLike.ofReal_sub, RCLike.ofReal_one,
      RCLike.ofReal_div] <;> ring
  rw [Matrix.le_iff, hdiff]; exact hA.smul (sub_nonneg.mpr ((div_le_one hc₂).mpr hc))

/-- Diagonal shift translates sorted decreasing eigenvalues by `+ c`. -/
theorem IsHermitian.eigenvalues₀_shiftDiag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) (i : Fin (Fintype.card n)) :
    (hA.shiftDiag_real c).eigenvalues₀ i = hA.eigenvalues₀ i + c := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ j, (Matrix.shiftDiag A (c : 𝕜)).toEuclideanLin (w j) =
      ((hA.eigenvalues₀ j + c : ℝ) : 𝕜) • w j := fun j ↦ by
    have hA_j : A.toEuclideanLin (w j) = (hA.eigenvalues₀ j : 𝕜) • w j := by
      simpa only [IsHermitian.eigenvalues₀, RCLike.real_smul_eq_coe_smul] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace j
    have hI_j : ((c : 𝕜) • (1 : Matrix n n 𝕜)).toEuclideanLin (w j) = (c : 𝕜) • w j :=
      WithLp.ofLp_injective 2 (by simp [toLpLin_apply, smul_mulVec])
    rw [shiftDiag_def, map_add, LinearMap.add_apply, hA_j, hI_j, ← add_smul, RCLike.ofReal_add]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.shiftDiag_real c)) finrank_euclideanSpace w
    (fun _ _ hij ↦ add_le_add (hA.eigenvalues₀_antitone hij) le_rfl) hw) i

/-- Diagonal shift translates ascending eigenvalues by `+ c`. -/
theorem IsHermitian.eigenvaluesInc_shiftDiag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) (i : Fin (Fintype.card n)) :
    (hA.shiftDiag_real c).eigenvaluesInc i = hA.eigenvaluesInc i + c := by
  rw [eigenvaluesInc_def, eigenvaluesInc_def, hA.eigenvalues₀_shiftDiag]

/-- Diagonal shift translates `n`-indexed eigenvalues by `+ c`. -/
theorem IsHermitian.eigenvalues_shiftDiag {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) (i : n) :
    (hA.shiftDiag_real c).eigenvalues i = hA.eigenvalues i + c := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← Equiv.apply_symm_apply e i, (hA.shiftDiag_real c).eigenvalues_apply_equivOfCardEq,
    hA.eigenvalues_apply_equivOfCardEq, hA.eigenvalues₀_shiftDiag]

end ShiftDiag

/-! ### 3. Smallest Positive Eigenvalue (`IsHermitian.posMinEigenvalue`) -/

section PosMinEigenvalue

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The smallest strictly positive eigenvalue of a Hermitian matrix `A`, defaulting to `0` when
no eigenvalue is strictly positive. -/
noncomputable def IsHermitian.posMinEigenvalue {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℝ :=
  if h : (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).Nonempty then
    (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).inf' h (fun i ↦ hA.eigenvalues i)
  else 0

/-- Definitional formula for `Matrix.IsHermitian.posMinEigenvalue`. -/
theorem IsHermitian.posMinEigenvalue_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.posMinEigenvalue =
      if h : (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).Nonempty then
        (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).inf' h (fun i ↦ hA.eigenvalues i)
      else 0 := by rfl

/-- `IsHermitian.posMinEigenvalue` depends only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.posMinEigenvalue_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.posMinEigenvalue = hB.posMinEigenvalue := by
  subst h; rfl

/-- `hA.posMinEigenvalue` is always nonnegative. -/
theorem IsHermitian.posMinEigenvalue_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ hA.posMinEigenvalue := by
  rw [posMinEigenvalue_def]; split_ifs with h
  · rw [Finset.le_inf'_iff]; exact fun i hi ↦ (Finset.mem_filter.mp hi).2.le
  · exact le_rfl

/-- `posMinEigenvalue` of the zero matrix is `0`. -/
@[simp]
theorem IsHermitian.posMinEigenvalue_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).posMinEigenvalue = 0 := by
  have hZ : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  rw [posMinEigenvalue_def, show Finset.univ.filter (fun i : n ↦ 0 < hZ.eigenvalues i) = ∅ by
    ext i; simp [hZ.eigenvalues_eq_zero_iff.mpr rfl]]; simp

/-- If `hA` has at least one strictly positive eigenvalue, then `0 < hA.posMinEigenvalue`. -/
theorem IsHermitian.posMinEigenvalue_pos_of_exists {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hex : ∃ i : n, 0 < hA.eigenvalues i) : 0 < hA.posMinEigenvalue := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hne : (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [posMinEigenvalue_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.lt_inf'_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2

/-- For a positive semidefinite matrix `A`, `0 < hA.isHermitian.posMinEigenvalue` iff `A ≠ 0`. -/
theorem PosSemidef.posMinEigenvalue_pos_iff_ne_zero {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 < hA.isHermitian.posMinEigenvalue ↔ A ≠ 0 := by
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ hA.isHermitian.posMinEigenvalue_pos_of_exists ?_⟩
  · subst h0
    have hz : hA.isHermitian.posMinEigenvalue = 0 :=
      (IsHermitian.posMinEigenvalue_congr rfl hA.isHermitian isHermitian_zero).trans
        IsHermitian.posMinEigenvalue_zero
    linarith
  · by_contra! hle
    exact hne (hA.isHermitian.eigenvalues_eq_zero_iff.mp
      (funext fun i ↦ le_antisymm (hle i) (hA.eigenvalues_nonneg i)))

/-- Every strictly positive eigenvalue `hA.eigenvalues i` is at least `hA.posMinEigenvalue`. -/
theorem IsHermitian.posMinEigenvalue_le_of_pos {A : Matrix n n 𝕜} (hA : A.IsHermitian) {i : n}
    (hi : 0 < hA.eigenvalues i) : hA.posMinEigenvalue ≤ hA.eigenvalues i := by
  have hmem : i ∈ Finset.univ.filter (fun j : n ↦ 0 < hA.eigenvalues j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [posMinEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨i, hmem⟩)]
  exact Finset.inf'_le _ hmem

/-- For a positive definite matrix on a nonempty index type, `posMinEigenvalue` equals
`minEigenvalue`. -/
theorem PosDef.posMinEigenvalue_eq_minEigenvalue [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hA.isHermitian.posMinEigenvalue = hA.isHermitian.minEigenvalue := by
  have hne : (Finset.univ.filter (fun i : n ↦ 0 < hA.isHermitian.eigenvalues i)).Nonempty :=
    ⟨Classical.arbitrary n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.eigenvalues_pos _⟩⟩
  rw [IsHermitian.posMinEigenvalue_def, dite_eq_left_of_eq_true (eq_true hne)]
  obtain ⟨i₀, hi₀⟩ := hA.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ i₀, hi₀ ▸ hA.minEigenvalue_pos⟩)).trans_eq hi₀)
    (Finset.le_inf' hne _ fun i _ ↦ hA.isHermitian.minEigenvalue_le_eigenvalues i)

private lemma posMinEigenvalue_eq_of_range_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {m : Type*} [Fintype m] (d : m → ℝ) (hrange : Set.range hA.eigenvalues = Set.range d) :
    hA.posMinEigenvalue =
      if h : (Finset.univ.filter (fun j : m ↦ 0 < d j)).Nonempty then
        (Finset.univ.filter (fun j : m ↦ 0 < d j)).inf' h d else 0 := by
  have hex_iff : (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).Nonempty ↔
      (Finset.univ.filter (fun j : m ↦ 0 < d j)).Nonempty := by
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ let ⟨j, hj⟩ := hrange ▸ Set.mem_range_self i; ⟨j, hj ▸ hi⟩,
      fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := hrange.symm ▸ Set.mem_range_self j; ⟨i, hi ▸ hj⟩⟩
  rw [IsHermitian.posMinEigenvalue_def]
  by_cases h1 : (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).Nonempty
  · simp only [h1, hex_iff.mp h1, ↓reduceDIte]
    refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦ ?_) (Finset.le_inf' _ _ fun i hi ↦ ?_)
    · obtain ⟨i, hi⟩ : d j ∈ Set.range hA.eigenvalues := hrange.symm ▸ ⟨j, rfl⟩
      exact hi ▸ Finset.inf'_le _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ (Finset.mem_filter.mp hj).2⟩)
    · obtain ⟨j, hj⟩ : hA.eigenvalues i ∈ Set.range d := hrange ▸ ⟨i, rfl⟩
      exact hj ▸ Finset.inf'_le _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ (Finset.mem_filter.mp hi).2⟩)
  · simp only [h1, mt hex_iff.mpr h1, ↓reduceDIte]

/-- Smallest positive eigenvalue of a real diagonal matrix `diagonal (fun i ↦ (d i : 𝕜))`. -/
theorem IsHermitian.posMinEigenvalue_diagonal (d : n → ℝ)
    (hD : (diagonal fun i : n ↦ (d i : 𝕜)).IsHermitian) :
    hD.posMinEigenvalue =
      if h : (Finset.univ.filter (fun i : n ↦ 0 < d i)).Nonempty then
        (Finset.univ.filter (fun i : n ↦ 0 < d i)).inf' h d else 0 := by
  refine posMinEigenvalue_eq_of_range_eq hD d ?_
  have hmult : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
    rw [Multiset.map_map, ← hD.roots_charpoly_eq_eigenvalues, charpoly_diagonal,
      Polynomial.roots_prod]
    · simp [Multiset.map_map, Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (d i : 𝕜)
  ext r; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ let ⟨j, _, hj⟩ := Multiset.mem_map.mp (hmult ▸
    Multiset.mem_map_of_mem _ (Finset.mem_univ i)); ⟨j, hj.trans hi⟩,
    fun ⟨j, hj⟩ ↦ let ⟨i, _, hi⟩ := Multiset.mem_map.mp (hmult.symm ▸
    Multiset.mem_map_of_mem _ (Finset.mem_univ j)); ⟨i, hi.trans hj⟩⟩

/-- On a nonempty finite index type, `posMinEigenvalue` of the identity matrix `1` is `1`. -/
@[simp]
theorem IsHermitian.posMinEigenvalue_one [Nonempty n] :
    (isHermitian_one : (1 : Matrix n n 𝕜).IsHermitian).posMinEigenvalue = 1 := by
  have h1 : (1 : Matrix n n 𝕜) = diagonal fun _ ↦ ((1 : ℝ) : 𝕜) := by
    ext i j; simp [Matrix.one_apply, diagonal_apply]
  have hD : (diagonal fun _ : n ↦ ((1 : ℝ) : 𝕜)).IsHermitian := h1 ▸ isHermitian_one
  rw [IsHermitian.posMinEigenvalue_congr h1 isHermitian_one hD, hD.posMinEigenvalue_diagonal,
    show Finset.univ.filter (fun _ : n ↦ (0 : ℝ) < 1) = Finset.univ from
      Finset.filter_true_of_mem fun _ _ ↦ zero_lt_one]
  simp only [Finset.univ_nonempty, ↓reduceDIte, Finset.inf'_const]

/-- **Rayleigh lower bound on the orthogonal complement of the kernel**: if `A.PosSemidef` and
`x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`, then
`hA.isHermitian.posMinEigenvalue * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜`. -/
theorem PosSemidef.posMinEigenvalue_mul_norm_sq_le_re_inner_of_orthogonal_ker {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    hA.isHermitian.posMinEigenvalue * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [show RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 by
      rw [← RCLike.conj_re, inner_conj_symm],
    hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    ← (by simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x :
      ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h0 : hA.isHermitian.eigenvalues₀ i = 0
  · have hker : b i ∈ LinearMap.ker A.toEuclideanLin := by
      have hbi : A.toEuclideanLin (b i) = (hA.isHermitian.eigenvalues₀ i : 𝕜) • b i := by
        simpa only [IsHermitian.eigenvalues₀, RCLike.real_smul_eq_coe_smul] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace i
      rw [LinearMap.mem_ker, hbi, h0, RCLike.ofReal_zero, zero_smul]
    simp [show ‖b.repr x i‖ = 0 by rw [b.repr_apply_apply, hx (b i) hker, norm_zero],
      show hT.eigenvalues finrank_euclideanSpace i = 0 from h0]
  · have hpos := lt_of_le_of_ne (hA.eigenvalues₀_nonneg i) (Ne.symm h0)
    have heig := hA.isHermitian.eigenvalues_apply_equivOfCardEq i
    have hle : hA.isHermitian.posMinEigenvalue ≤ hA.isHermitian.eigenvalues₀ i :=
      heig ▸ hA.isHermitian.posMinEigenvalue_le_of_pos (heig.symm ▸ hpos)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- **Loewner monotonicity of `posMinEigenvalue` under kernel inclusion**: if `C.PosSemidef`,
`B.PosSemidef`, `C ≤ B`, and `LinearMap.ker C.mulVecLin ≤ LinearMap.ker B.mulVecLin`, then
`hC.isHermitian.posMinEigenvalue ≤ hB.isHermitian.posMinEigenvalue`. -/
theorem PosSemidef.posMinEigenvalue_le_posMinEigenvalue_of_le_of_ker_le {C B : Matrix n n 𝕜}
    (hC : C.PosSemidef) (hB : B.PosSemidef) (hCB : C ≤ B)
    (hker : LinearMap.ker C.mulVecLin ≤ LinearMap.ker B.mulVecLin) :
    hC.isHermitian.posMinEigenvalue ≤ hB.isHermitian.posMinEigenvalue := by
  by_cases hB0 : B = 0
  · have hC0 : C = 0 := le_antisymm (hB0 ▸ hCB) hC.nonneg; subst hC0
    exact ((IsHermitian.posMinEigenvalue_congr rfl hC.isHermitian isHermitian_zero).trans
      IsHermitian.posMinEigenvalue_zero) ▸ hB.isHermitian.posMinEigenvalue_nonneg
  · have hBpos := hB.posMinEigenvalue_pos_iff_ne_zero.mpr hB0
    have hsB : (Finset.univ.filter (fun i : n ↦ 0 < hB.isHermitian.eigenvalues i)).Nonempty := by
      by_contra hemp
      have : hB.isHermitian.posMinEigenvalue = 0 := by
        rw [IsHermitian.posMinEigenvalue_def]; simp only [hemp, ↓reduceDIte]
      linarith
    obtain ⟨i₀, _, hi₀eq⟩ := Finset.exists_mem_eq_inf' hsB (fun i ↦ hB.isHermitian.eigenvalues i)
    have hμ_eq : hB.isHermitian.eigenvalues i₀ = hB.isHermitian.posMinEigenvalue := by
      rw [IsHermitian.posMinEigenvalue_def]; simp only [hsB, ↓reduceDIte]; exact hi₀eq.symm
    let v : EuclideanSpace 𝕜 n := hB.isHermitian.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hB.isHermitian.eigenvectorBasis.norm_eq_one i₀
    have hv_eig : B.toEuclideanLin v = (hB.isHermitian.posMinEigenvalue : 𝕜) • v :=
      WithLp.ofLp_injective 2 (by
        change B *ᵥ v.ofLp = (hB.isHermitian.posMinEigenvalue : 𝕜) • v.ofLp
        rw [hB.isHermitian.mulVec_eigenvectorBasis i₀, hμ_eq,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)])
    have hv_orth : v ∈ (LinearMap.ker C.toEuclideanLin)ᗮ := fun u hu ↦ by
      have hu_kerB : B.toEuclideanLin u = 0 := WithLp.ofLp_injective 2
        (hker (by rw [LinearMap.mem_ker] at hu ⊢; exact congrArg WithLp.ofLp hu))
      have hsym := (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian) u v
      rw [hu_kerB, inner_zero_left, hv_eig, inner_smul_right, eq_comm] at hsym
      exact (mul_eq_zero.mp hsym).resolve_left (by exact_mod_cast hBpos.ne')
    have hlow : hC.isHermitian.posMinEigenvalue ≤ RCLike.re ⟪v, C.toEuclideanLin v⟫_𝕜 := by
      simpa only [hv_norm, one_pow, mul_one] using
        hC.posMinEigenvalue_mul_norm_sq_le_re_inner_of_orthogonal_ker hv_orth
    have hmid : RCLike.re ⟪v, C.toEuclideanLin v⟫_𝕜 ≤ RCLike.re ⟪v, B.toEuclideanLin v⟫_𝕜 := by
      have hdiff : 0 ≤ RCLike.re ⟪v, (B - C).toEuclideanLin v⟫_𝕜 :=
        (show ⟪v, (B - C).toEuclideanLin v⟫_𝕜 = star v.ofLp ⬝ᵥ (B - C) *ᵥ v.ofLp by
          simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct]
          exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _) ▸
          (RCLike.nonneg_iff.mp ((Matrix.le_iff.mp hCB).dotProduct_mulVec_nonneg v.ofLp)).1
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub] at hdiff; linarith
    exact hlow.trans (hmid.trans_eq (by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp))

/-- Nonnegative scalar multiplication scales `eigenvalues₀` by `c`. -/
theorem IsHermitian.eigenvalues₀_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin (Fintype.card n)) :
    (hA.smul (IsSelfAdjoint.all c)).eigenvalues₀ i = c * hA.eigenvalues₀ i := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ j, (c • A).toEuclideanLin (w j) = ((c * hA.eigenvalues₀ j : ℝ) : 𝕜) • w j :=
    fun j ↦ by
      have hA_j : A.toEuclideanLin (w j) = (hA.eigenvalues₀ j : 𝕜) • w j := by
        simpa only [IsHermitian.eigenvalues₀, RCLike.real_smul_eq_coe_smul] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace j
      have hsm : (c • A).toEuclideanLin (w j) = c • A.toEuclideanLin (w j) := by
        ext r; simp [toLpLin_apply, smul_mulVec]
      rw [hsm, hA_j, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← RCLike.ofReal_mul]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.smul (IsSelfAdjoint.all c))) finrank_euclideanSpace w
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc) hw) i

/-- Nonnegative scalar multiplication scales `posMinEigenvalue` by `c` (Hermitian). -/
theorem IsHermitian.posMinEigenvalue_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    (hA.smul (IsSelfAdjoint.all c)).posMinEigenvalue = c * hA.posMinEigenvalue := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · exact ((IsHermitian.posMinEigenvalue_congr (zero_smul ℝ A)
      (hA.smul (IsSelfAdjoint.all (0 : ℝ))) isHermitian_zero).trans
      IsHermitian.posMinEigenvalue_zero).trans (zero_mul _).symm
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have heig : ∀ i : n,
        (hA.smul (IsSelfAdjoint.all c)).eigenvalues i = c * hA.eigenvalues i := fun i ↦ by
      rw [← Equiv.apply_symm_apply e i,
        (hA.smul (IsSelfAdjoint.all c)).eigenvalues_apply_equivOfCardEq,
        hA.eigenvalues_apply_equivOfCardEq, hA.eigenvalues₀_smul_of_nonneg hc]
    have hfilt : Finset.univ.filter (fun i : n ↦ 0 <
          (hA.smul (IsSelfAdjoint.all c)).eigenvalues i) =
        Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heig]
      exact mul_pos_iff_of_pos_left hcpos
    rw [IsHermitian.posMinEigenvalue_def, IsHermitian.posMinEigenvalue_def]
    by_cases hne : (Finset.univ.filter (fun i : n ↦ 0 < hA.eigenvalues i)).Nonempty
    · simp only [hne, hfilt ▸ hne, ↓reduceDIte]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i hi ↦
        (heig i).symm ▸ mul_le_mul_of_nonneg_left (Finset.inf'_le _ (hfilt ▸ hi)) hc)
      rw [mul_comm, ← div_le_iff₀ hcpos, Finset.le_inf'_iff]; intro i hi
      rw [div_le_iff₀ hcpos, mul_comm, ← heig i]; exact Finset.inf'_le _ (hfilt ▸ hi)
    · simp only [hne, hfilt ▸ hne, ↓reduceDIte, mul_zero]

/-- Nonnegative scalar multiplication scales `posMinEigenvalue` by `c` for PSD matrices. -/
theorem PosSemidef.posMinEigenvalue_smul {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) :
    (hA.smul hc).isHermitian.posMinEigenvalue = c * hA.isHermitian.posMinEigenvalue := by
  simpa only using hA.isHermitian.posMinEigenvalue_smul hc

end PosMinEigenvalue

/-! ### 4. Top-`b` Spectral Truncation (`PosSemidef.spectralTrunc`) -/

section SpectralTrunc

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Top-`b` spectral truncation `⌊A⌋_b = P_b * A` of a positive semidefinite matrix `A`. -/
noncomputable def PosSemidef.spectralTrunc {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) :
    Matrix n n 𝕜 :=
  hA.isHermitian.topEigenProj b * A

/-- Definitional formula for `Matrix.PosSemidef.spectralTrunc`. -/
theorem PosSemidef.spectralTrunc_def {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) :
    hA.spectralTrunc b = hA.isHermitian.topEigenProj b * A := by rfl

/-- Every spectral truncation `hA.spectralTrunc b` is Hermitian. -/
theorem PosSemidef.spectralTrunc_isHermitian {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) :
    (hA.spectralTrunc b).IsHermitian := by
  have hstar : (hA.isHermitian.topEigenProj b)ᴴ = hA.isHermitian.topEigenProj b :=
    (hA.isHermitian.isStarProjection_topEigenProj b).isSelfAdjoint
  rw [spectralTrunc_def, IsHermitian, conjTranspose_mul, hA.isHermitian.eq, hstar,
    hA.isHermitian.topEigenProj_mul_comm b]

/-- Every spectral truncation `hA.spectralTrunc b` is positive semidefinite. -/
theorem PosSemidef.spectralTrunc_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) :
    (hA.spectralTrunc b).PosSemidef := by
  have hstar : (hA.isHermitian.topEigenProj b)ᴴ = hA.isHermitian.topEigenProj b :=
    (hA.isHermitian.isStarProjection_topEigenProj b).isSelfAdjoint
  rw [spectralTrunc_def, ← hA.isHermitian.topEigenProj_mul_self b]
  nth_rewrite 2 [← hstar]; exact hA.mul_mul_conjTranspose_same _

/-- Spectral truncation is Loewner-dominated by the original matrix: `hA.spectralTrunc b ≤ A`. -/
theorem PosSemidef.spectralTrunc_le {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) :
    hA.spectralTrunc b ≤ A := by
  rw [Matrix.le_iff, spectralTrunc_def]
  have hstar : (1 - hA.isHermitian.topEigenProj b)ᴴ = 1 - hA.isHermitian.topEigenProj b :=
    (hA.isHermitian.isStarProjection_topEigenProj b).one_sub.isSelfAdjoint
  have hdiff : A - hA.isHermitian.topEigenProj b * A =
      (1 - hA.isHermitian.topEigenProj b) * A * (1 - hA.isHermitian.topEigenProj b)ᴴ := by
    rw [hstar, hA.isHermitian.one_sub_topEigenProj_mul_self b, Matrix.sub_mul, Matrix.one_mul]
  exact hdiff ▸ hA.mul_mul_conjTranspose_same _

/-- The rank of `hA.spectralTrunc b` is at most `b`. -/
theorem PosSemidef.rank_spectralTrunc_le {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ) :
    (hA.spectralTrunc b).rank ≤ b :=
  (rank_mul_le_left _ A).trans (hA.isHermitian.rank_topEigenProj_le b)

/-- At truncation rank `0`, `hA.spectralTrunc 0 = 0`. -/
@[simp]
theorem PosSemidef.spectralTrunc_zero {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.spectralTrunc 0 = 0 := by simp [spectralTrunc_def]

/-- When `Fintype.card n ≤ b`, `hA.spectralTrunc b = A`. -/
theorem PosSemidef.spectralTrunc_of_card_le {A : Matrix n n 𝕜} (hA : A.PosSemidef) {b : ℕ}
    (hb : Fintype.card n ≤ b) : hA.spectralTrunc b = A := by
  rw [spectralTrunc_def, hA.isHermitian.topEigenProj_of_card_le hb, Matrix.one_mul]

/-- At `b = Fintype.card n`, `hA.spectralTrunc (Fintype.card n) = A`. -/
@[simp]
theorem PosSemidef.spectralTrunc_card {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.spectralTrunc (Fintype.card n) = A := hA.spectralTrunc_of_card_le le_rfl

/-- Sorted decreasing eigenvalues of `hA.spectralTrunc b`: the top `b` eigenvalues of `A` are
preserved and all tail eigenvalues are zeroed out. -/
theorem PosSemidef.eigenvalues₀_spectralTrunc {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ)
    (j : Fin (Fintype.card n)) :
    (hA.spectralTrunc_isHermitian b).eigenvalues₀ j =
      if (j : ℕ) < b then hA.isHermitian.eigenvalues₀ j else 0 := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  set w := hA.isHermitian.eigenvectorBasis.reindex e.symm
  have hw_A : ∀ k, A.toEuclideanLin (w k) = (hA.isHermitian.eigenvalues₀ k : 𝕜) • w k :=
    fun k ↦ WithLp.ofLp_injective 2 (by
      change A *ᵥ (w k).ofLp = (hA.isHermitian.eigenvalues₀ k : 𝕜) • (w k).ofLp
      rw [show w k = hA.isHermitian.eigenvectorBasis (e k) by simp [w],
        hA.isHermitian.mulVec_eigenvectorBasis (e k),
        hA.isHermitian.eigenvalues_apply_equivOfCardEq k, RCLike.real_smul_eq_coe_smul (K := 𝕜)])
  have hw_P : ∀ k, (hA.isHermitian.topEigenProj b).toEuclideanLin (w k) =
      (if (k : ℕ) < b then (1 : 𝕜) else 0) • w k := fun k ↦ WithLp.ofLp_injective 2 (by
    change (hA.isHermitian.topEigenProj b) *ᵥ (w k).ofLp =
      (if (k : ℕ) < b then (1 : 𝕜) else 0) • (w k).ofLp
    rw [show (w k).ofLp = (hA.isHermitian.eigenvectorBasis (e k)).ofLp by simp [w],
      hA.isHermitian.topEigenProj_eq_conj_diagonal b, ← mulVec_mulVec, ← mulVec_mulVec,
      show (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ
        (hA.isHermitian.eigenvectorBasis (e k)).ofLp = Pi.single (e k) 1 by
        simpa only [Matrix.star_eq_conjTranspose] using
          hA.isHermitian.star_eigenvectorUnitary_mulVec (e k),
      diagonal_mulVec_single, Equiv.symm_apply_apply, mul_one]
    by_cases hk : (k : ℕ) < b
    · simp only [hk, ↓reduceIte, one_smul, hA.isHermitian.eigenvectorUnitary_mulVec (e k)]
    · simp [hk])
  let μ := fun k : Fin (Fintype.card n) ↦ if (k : ℕ) < b then hA.isHermitian.eigenvalues₀ k else 0
  have hw_trunc : ∀ k, (hA.spectralTrunc b).toEuclideanLin (w k) = (μ k : 𝕜) • w k := fun k ↦ by
    have hcomp : (hA.isHermitian.topEigenProj b * A).toEuclideanLin (w k) =
        (hA.isHermitian.topEigenProj b).toEuclideanLin (A.toEuclideanLin (w k)) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [spectralTrunc_def, hcomp, hw_A k, map_smul, hw_P k, smul_smul]
    by_cases hk : (k : ℕ) < b <;> simp [μ, hk]
  have hanti : Antitone μ := fun i₁ i₂ hi ↦ by
    dsimp only [μ]; split_ifs with h2 h1
    · exact hA.isHermitian.eigenvalues₀_antitone hi
    · exact absurd (lt_of_le_of_lt (show (i₁ : ℕ) ≤ i₂ from hi) h2) h1
    · exact hA.eigenvalues₀_nonneg i₁
    · exact le_rfl
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.spectralTrunc_isHermitian b))
    finrank_euclideanSpace w hanti hw_trunc) j

/-- Ascending eigenvalues of `hA.spectralTrunc b`. -/
theorem PosSemidef.eigenvaluesInc_spectralTrunc {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : ℕ)
    (j : Fin (Fintype.card n)) :
    (hA.spectralTrunc_isHermitian b).eigenvaluesInc j =
      if (j.rev : ℕ) < b then hA.isHermitian.eigenvaluesInc j else 0 := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    hA.eigenvalues₀_spectralTrunc]

end SpectralTrunc

/-! ### 5. Generalized Nyström Positive Semidefiniteness and Loewner Domination -/

section GenNystromLoewner

section MoorePenroseGram

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

private lemma conjTranspose_mul_self_mul_pinv_mul_conjTranspose_local (C : Matrix m n R) :
    (Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ = Cᴴ := by
  let D : Matrix n m R := (Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ - Cᴴ
  have hCD : Cᴴ * Dᴴ = 0 := by
    have hDC : D * C = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc ((Cᴴ * C) * (Cᴴ * C).pinv) Cᴴ C,
        mul_pinv_mul_self (Cᴴ * C), sub_self]
    simpa only [conjTranspose_mul, conjTranspose_zero] using congrArg Matrix.conjTranspose hDC
  have hDD : D * Dᴴ = 0 := by
    rw [show D * Dᴴ = (Cᴴ * C) * (Cᴴ * C).pinv * (Cᴴ * Dᴴ) - Cᴴ * Dᴴ by
      rw [Matrix.sub_mul, Matrix.mul_assoc ((Cᴴ * C) * (Cᴴ * C).pinv) Cᴴ Dᴴ], hCD,
      Matrix.mul_zero, sub_zero]
  have hDh : Dᴴ = 0 := conjTranspose_mul_self_eq_zero.mp (by simpa using hDD)
  exact sub_eq_zero.mp (by
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using congrArg conjTranspose hDh)

/-- Over any star-ordered field `R`, `(Cᴴ * C).pinv * Cᴴ` is a Moore–Penrose `{1,2,3,4}`-inverse
of `C : Matrix m n R`. -/
theorem isMoorePenroseInverse_pinv_conjTranspose_mul_self_mul_conjTranspose (C : Matrix m n R) :
    IsMoorePenroseInverse C ((Cᴴ * C).pinv * Cᴴ) := by
  have hpinvH : (Cᴴ * C).pinvᴴ = (Cᴴ * C).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hright : C * (Cᴴ * C).pinv * (Cᴴ * C) = C := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hpinvH, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (conjTranspose_mul_self_mul_pinv_mul_conjTranspose_local C)
  refine ⟨by simpa only [Matrix.mul_assoc] using hright, ?_, ?_, ?_⟩
  · calc ((Cᴴ * C).pinv * Cᴴ) * C * ((Cᴴ * C).pinv * Cᴴ)
        = ((Cᴴ * C).pinv * (Cᴴ * C) * (Cᴴ * C).pinv) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = (Cᴴ * C).pinv * Cᴴ := by rw [pinv_mul_self_mul_pinv]
  · rw [← Matrix.mul_assoc]
    exact isHermitian_mul_mul_conjTranspose C (by rw [IsHermitian, hpinvH])
  · rw [Matrix.mul_assoc]; exact isHermitian_pinv_mul (Cᴴ * C)

/-- Over any star-ordered field `R`, `C.pinv = (Cᴴ * C).pinv * Cᴴ` for any `C : Matrix m n R`. -/
theorem pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose (C : Matrix m n R) :
    C.pinv = (Cᴴ * C).pinv * Cᴴ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_pinv_conjTranspose_mul_self_mul_conjTranspose C)

/-- Over any star-ordered field `R`, `C * (Cᴴ * C).pinv * Cᴴ = C * C.pinv`. -/
theorem self_mul_pinv_conjTranspose_mul_self (C : Matrix m n R) :
    C * (Cᴴ * C).pinv * Cᴴ = C * C.pinv := by
  rw [Matrix.mul_assoc, ← pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose C]

end MoorePenroseGram

section GenNystromPSD

/-- For any positive semidefinite matrix `M` and sketch `Ω`, the symmetric generalized Nyström
approximation `genNystromApprox M Ω Ω` admits the square-root projection factorization
`CFC.sqrt M * (R * R.pinv) * CFC.sqrt M` with `R = CFC.sqrt M * Ω`. -/
theorem PosSemidef.genNystromApprox_eq_sqrt_mul_proj_mul_sqrt {𝕜 n r : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype r] {M : Matrix n n 𝕜} (hM : M.PosSemidef) (Ω : Matrix n r 𝕜) :
    let _ : DecidableEq n := Classical.decEq n
    genNystromApprox M Ω Ω =
      CFC.sqrt M * ((CFC.sqrt M * Ω) * (CFC.sqrt M * Ω).pinv) * CFC.sqrt M := by
  intro _
  let S : Matrix n n 𝕜 := CFC.sqrt M; let R : Matrix n r 𝕜 := S * Ω
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hRR : Rᴴ * R = Ωᴴ * M * Ω := by
    rw [show Rᴴ * R = Ωᴴ * (S * S) * Ω by
      rw [conjTranspose_mul, hS_herm.eq]; simp only [R, Matrix.mul_assoc], hS_sq]
  have hΩM : Ωᴴ * M = Rᴴ * S := by
    rw [show Ωᴴ * M = Ωᴴ * Sᴴ * S by rw [← hS_sq, hS_herm.eq, Matrix.mul_assoc],
      conjTranspose_mul]
  calc genNystromApprox M Ω Ω
      = (M * Ω) * (Ωᴴ * M * Ω).pinv * (Ωᴴ * M) := genNystromApprox_def M Ω Ω
    _ = S * (R * (Rᴴ * R).pinv * Rᴴ) * S := by
          rw [show M * Ω = S * R by rw [← hS_sq, Matrix.mul_assoc], hRR, hΩM]
          simp only [Matrix.mul_assoc]
    _ = S * (R * R.pinv) * S := by rw [self_mul_pinv_conjTranspose_mul_self R]

/-- The symmetric generalized Nyström approximation `genNystromApprox M Ω Ω` of a positive
semidefinite matrix `M` is Hermitian. -/
theorem PosSemidef.genNystromApprox_isHermitian {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] {M : Matrix n n 𝕜} (hM : M.PosSemidef) (Ω : Matrix n r 𝕜) :
    (genNystromApprox M Ω Ω).IsHermitian := by
  classical
  rw [PosSemidef.genNystromApprox_eq_sqrt_mul_proj_mul_sqrt hM Ω]
  exact isHermitian_sqrt_mul_mul_sqrt M (isHermitian_mul_pinv (CFC.sqrt M * Ω))

/-- **Generalized Nyström PSD**: if `M.PosSemidef`, `(genNystromApprox M Ω Ω).PosSemidef`. -/
theorem PosSemidef.genNystromApprox_posSemidef {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] {M : Matrix n n 𝕜} (hM : M.PosSemidef) (Ω : Matrix n r 𝕜) :
    (genNystromApprox M Ω Ω).PosSemidef := by
  classical
  let S : Matrix n n 𝕜 := CFC.sqrt M; let R : Matrix n r 𝕜 := S * Ω; let P := R * R.pinv
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hP_idem : P * P = P := by
    rw [show P * P = (R * R.pinv * R) * R.pinv by simp only [P, Matrix.mul_assoc],
      mul_pinv_mul_self R]
  have hP_psd : P.PosSemidef := (by rw [(isHermitian_mul_pinv R).eq, hP_idem] : Pᴴ * P = P) ▸
    posSemidef_conjTranspose_mul_self P
  rw [PosSemidef.genNystromApprox_eq_sqrt_mul_proj_mul_sqrt hM Ω]
  simpa only [S, R, P, hS_herm.eq] using hP_psd.mul_mul_conjTranspose_same S

/-- **Generalized Nyström Loewner domination**: `genNystromApprox M Ω Ω ≤ M` when `M` is PSD. -/
theorem PosSemidef.genNystromApprox_le {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] {M : Matrix n n 𝕜} (hM : M.PosSemidef) (Ω : Matrix n r 𝕜) :
    genNystromApprox M Ω Ω ≤ M := by
  classical
  let S : Matrix n n 𝕜 := CFC.sqrt M; let R : Matrix n r 𝕜 := S * Ω
  let P : Matrix n n 𝕜 := R * R.pinv; let Q : Matrix n n 𝕜 := 1 - P
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hP : IsStarProjection P := ⟨by
    change (R * R.pinv) * (R * R.pinv) = R * R.pinv
    rw [show (R * R.pinv) * (R * R.pinv) = (R * R.pinv * R) * R.pinv by
      simp only [Matrix.mul_assoc], mul_pinv_mul_self R], (isHermitian_mul_pinv R).eq⟩
  have hQ := hP.one_sub
  have hQ_psd : Q.PosSemidef :=
    (by rw [show Qᴴ = Q from hQ.isSelfAdjoint, hQ.isIdempotentElem.eq] : Qᴴ * Q = Q) ▸
      posSemidef_conjTranspose_mul_self Q
  rw [Matrix.le_iff, PosSemidef.genNystromApprox_eq_sqrt_mul_proj_mul_sqrt hM Ω]
  exact (show M - S * P * S = S * Q * Sᴴ by
    rw [hS_herm.eq, ← hS_sq]; simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]) ▸
    hQ_psd.mul_mul_conjTranspose_same S

/-- Rank bound for any generalized Nyström approximation `genNystromApprox A X Y` with right
sketch `X : Matrix n r R`: `(genNystromApprox A X Y).rank ≤ Fintype.card r`. -/
theorem genNystromApprox_rank_le {R m n r s : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    (A : Matrix m n R) (X : Matrix n r R) (Y : Matrix m s R) :
    (genNystromApprox A X Y).rank ≤ Fintype.card r := by
  rw [genNystromApprox_def, Matrix.mul_assoc]
  exact (rank_mul_le_left (A * X) _).trans ((rank_mul_le_right A X).trans X.rank_le_card_width)

end GenNystromPSD

end GenNystromLoewner

/-! ### 6. Loewner Congruence, Operator-Norm, and Square-Root Similarity Bridges -/

section LoewnerNormAndSqrt

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Quadratic-form characterization of Loewner `≤` for Hermitian matrices over `[RCLike 𝕜]`. -/
theorem IsHermitian.le_iff_forall_re_inner_le [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔
      ∀ x : EuclideanSpace 𝕜 n,
        RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜 := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hBA : (B - A).IsHermitian := hB.sub hA
  have hquad : ∀ x : n → 𝕜, star x ⬝ᵥ (B - A) *ᵥ x =
      ⟪WithLp.toLp 2 x, (B - A).toEuclideanLin (WithLp.toLp 2 x)⟫_𝕜 := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [hBA, true_and]
  refine ⟨fun h x ↦ ?_, fun h x ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · have hdot := h x.ofLp
    rw [hquad x.ofLp, WithLp.toLp_ofLp, map_sub, LinearMap.sub_apply, inner_sub_right] at hdot
    have hre := (RCLike.nonneg_iff.mp hdot).1; rw [map_sub] at hre; linarith
  · rw [hquad x, map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
    linarith [h (WithLp.toLp 2 x)]
  · rw [hquad x]; exact RCLike.conj_eq_iff_im.mp (by
      rw [inner_conj_symm, isSymmetric_toEuclideanLin_iff.mpr hBA])

private lemma smul_one_re_inner_eq [Fintype n] [DecidableEq n] (c : ℝ)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, (c • (1 : Matrix n n 𝕜)).toEuclideanLin x⟫_𝕜 = c * ‖x‖ ^ 2 := by
  have hlin : (c • (1 : Matrix n n 𝕜)).toEuclideanLin x = (c : 𝕜) • x :=
    WithLp.ofLp_injective 2 (by
      change (c • (1 : Matrix n n 𝕜)) *ᵥ x.ofLp = (c : 𝕜) • x.ofLp
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.smul_mulVec, Matrix.one_mulVec])
  rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp

/-- Quadratic-form characterization of `A ≤ c • 1` for a Hermitian matrix `A`. -/
theorem IsHermitian.le_smul_one_iff_re_inner_le [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    A ≤ c • (1 : Matrix n n 𝕜) ↔
      ∀ x : EuclideanSpace 𝕜 n, RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  rw [hA.le_iff_forall_re_inner_le (isHermitian_one.smul (IsSelfAdjoint.all c))]
  exact forall_congr' fun x ↦ by rw [smul_one_re_inner_eq]

/-- Quadratic-form characterization of `c • 1 ≤ A` for a Hermitian matrix `A`. -/
theorem IsHermitian.smul_one_le_iff_le_re_inner [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    c • (1 : Matrix n n 𝕜) ≤ A ↔
      ∀ x : EuclideanSpace 𝕜 n, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [(isHermitian_one.smul (IsSelfAdjoint.all c)).le_iff_forall_re_inner_le hA]
  exact forall_congr' fun x ↦ by rw [smul_one_re_inner_eq]

/-- Any Hermitian matrix `A` with `‖A‖ ≤ c` satisfies `A ≤ c • 1`. -/
theorem IsHermitian.le_smul_one_of_l2_opNorm_le [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {c : ℝ} (hc : ‖A‖ ≤ c) :
    A ≤ c • (1 : Matrix n n 𝕜) := by
  rw [hA.le_smul_one_iff_re_inner_le c]; intro x
  by_cases hne : Nonempty n
  · have hmax : hA.maxEigenvalue ≤ c := (le_abs_self _).trans ((le_max_right _ _).trans
      (hA.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue.symm.trans_le hc))
    exact (hA.re_inner_le_maxEigenvalue_mul_norm_sq x).trans
      (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  · rw [not_nonempty_iff] at hne; simp [Subsingleton.elim x 0]

/-- Equivalence `A ≤ c • 1 ↔ ‖A‖ ≤ c` for a PSD matrix `A` and nonnegative bound `0 ≤ c`. -/
theorem PosSemidef.le_smul_one_iff_l2_opNorm_le_of_nonneg [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    A ≤ c • (1 : Matrix n n 𝕜) ↔ ‖A‖ ≤ c := by
  refine ⟨fun hle ↦ ?_, hA.isHermitian.le_smul_one_of_l2_opNorm_le⟩
  by_cases hne : Nonempty n
  · rw [hA.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨i, hi⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : EuclideanSpace 𝕜 n := hA.isHermitian.eigenvectorBasis i
    have hv_eig : A.toEuclideanLin v = (hA.isHermitian.maxEigenvalue : 𝕜) • v :=
      WithLp.ofLp_injective 2 (by
        change A *ᵥ v.ofLp = (hA.isHermitian.maxEigenvalue : 𝕜) • v.ofLp
        rw [hA.isHermitian.mulVec_eigenvectorBasis i, hi, RCLike.real_smul_eq_coe_smul (K := 𝕜)])
    have hquad := (hA.isHermitian.le_smul_one_iff_re_inner_le c).mp hle v
    rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hA.isHermitian.eigenvectorBasis.norm_eq_one i] at hquad
    simpa using hquad
  · rw [not_nonempty_iff] at hne; simpa [Subsingleton.elim A 0] using hc

/-- Equivalence `A ≤ c • 1 ↔ ‖A‖ ≤ c` for a PSD matrix `A` on a nonempty index type. -/
theorem PosSemidef.le_smul_one_iff_l2_opNorm_le [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (c : ℝ) :
    A ≤ c • (1 : Matrix n n 𝕜) ↔ ‖A‖ ≤ c :=
  ⟨fun hle ↦ (hA.le_smul_one_iff_l2_opNorm_le_of_nonneg (by
    obtain ⟨x₀⟩ := ‹Nonempty n›; let v : EuclideanSpace 𝕜 n := EuclideanSpace.single x₀ (1 : 𝕜)
    have h0 : 0 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
      have hlin : ⟪v, A.toEuclideanLin v⟫_𝕜 = star v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      exact hlin ▸ (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v.ofLp)).1
    have hle' := (hA.isHermitian.le_smul_one_iff_re_inner_le c).mp hle v
    rw [show ‖v‖ = 1 by simp [v], one_pow, mul_one] at hle'; exact h0.trans hle')).mp hle,
    hA.isHermitian.le_smul_one_of_l2_opNorm_le⟩

/-- Left-conjugate Loewner monotonicity: if `A ≤ B`, then `Cᴴ * A * C ≤ Cᴴ * B * C`. -/
theorem conjTranspose_mul_le_conjTranspose_mul [Fintype m] [Finite n] {A B : Matrix m m 𝕜}
    (hle : A ≤ B) (C : Matrix m n 𝕜) : Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff] at hle ⊢; exact (show Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C by
    simp only [Matrix.mul_sub, Matrix.sub_mul]) ▸ hle.conjTranspose_mul_mul_same C

/-- Right-conjugate Loewner monotonicity: if `A ≤ B`, then `C * A * Cᴴ ≤ C * B * Cᴴ`. -/
theorem mul_conjTranspose_le_mul_conjTranspose [Fintype m] [Finite n] {A B : Matrix m m 𝕜}
    (hle : A ≤ B) (C : Matrix n m 𝕜) : C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hle ⊢; exact (show C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ by
    simp only [Matrix.mul_sub, Matrix.sub_mul]) ▸ hle.mul_mul_conjTranspose_same C

/-- For a square matrix `M : Matrix n n 𝕜`, `M * Mᴴ` and `Mᴴ * M` have the same sorted
eigenvalues `eigenvalues₀`. -/
theorem IsHermitian.eigenvalues₀_mul_conjTranspose_self_eq [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) :
    (isHermitian_mul_conjTranspose_self M).eigenvalues₀ =
      (isHermitian_conjTranspose_mul_self M).eigenvalues₀ := by
  have hsort := congrArg (fun ms : Multiset 𝕜 ↦ (ms.map RCLike.re).sort (· ≥ ·))
    (congrArg Polynomial.roots (charpoly_mul_comm M Mᴴ))
  rwa [(isHermitian_mul_conjTranspose_self M).sort_roots_charpoly_eq_eigenvalues₀,
    (isHermitian_conjTranspose_mul_self M).sort_roots_charpoly_eq_eigenvalues₀,
    List.ofFn_inj] at hsort

/-- For positive semidefinite `H, P : Matrix n n 𝕜`, `CFC.sqrt H * P * CFC.sqrt H` and
`CFC.sqrt P * H * CFC.sqrt P` have identical sorted decreasing eigenvalues `eigenvalues₀`. -/
theorem PosSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq [Fintype n] [DecidableEq n]
    {H P : Matrix n n 𝕜} (hH : H.PosSemidef) (hP : P.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt H hP.isHermitian).eigenvalues₀ =
      (isHermitian_sqrt_mul_mul_sqrt P hH.isHermitian).eigenvalues₀ := by
  let S : Matrix n n 𝕜 := CFC.sqrt H * CFC.sqrt P
  have hSH : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSP : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have h1 : S * Sᴴ = CFC.sqrt H * P * CFC.sqrt H := by
    rw [show S * Sᴴ = CFC.sqrt H * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt H by
      rw [conjTranspose_mul, hSH.eq, hSP.eq]; simp only [S, Matrix.mul_assoc],
      CFC.sqrt_mul_sqrt_self P hP.nonneg]
  have h2 : Sᴴ * S = CFC.sqrt P * H * CFC.sqrt P := by
    rw [show Sᴴ * S = CFC.sqrt P * (CFC.sqrt H * CFC.sqrt H) * CFC.sqrt P by
      rw [conjTranspose_mul, hSH.eq, hSP.eq]; simp only [S, Matrix.mul_assoc],
      CFC.sqrt_mul_sqrt_self H hH.nonneg]
  exact (by congr 1; exact h1.symm :
      (isHermitian_sqrt_mul_mul_sqrt H hP.isHermitian).eigenvalues₀ =
        (isHermitian_mul_conjTranspose_self S).eigenvalues₀).trans
    ((IsHermitian.eigenvalues₀_mul_conjTranspose_self_eq S).trans (by congr 1))

/-- For positive semidefinite `H, P`, `CFC.sqrt H * P * CFC.sqrt H` and
`CFC.sqrt P * H * CFC.sqrt P` have identical ascending eigenvalues `eigenvaluesInc`. -/
theorem PosSemidef.eigenvaluesInc_sqrt_mul_mul_sqrt_eq [Fintype n] [DecidableEq n]
    {H P : Matrix n n 𝕜} (hH : H.PosSemidef) (hP : P.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt H hP.isHermitian).eigenvaluesInc =
      (isHermitian_sqrt_mul_mul_sqrt P hH.isHermitian).eigenvaluesInc := by
  ext i; rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    hH.eigenvalues₀_sqrt_mul_mul_sqrt_eq hP]

/-- Commutativity of `maxEigenvalue` for `CFC.sqrt H * P * CFC.sqrt H` and
`CFC.sqrt P * H * CFC.sqrt P`. -/
theorem PosSemidef.maxEigenvalue_sqrt_mul_mul_sqrt_comm [Fintype n] [DecidableEq n] [Nonempty n]
    {H P : Matrix n n 𝕜} (hH : H.PosSemidef) (hP : P.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt H hP.isHermitian).maxEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt P hH.isHermitian).maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def,
    hH.eigenvalues₀_sqrt_mul_mul_sqrt_eq hP]

/-- Commutativity of `minEigenvalue` for `CFC.sqrt H * P * CFC.sqrt H` and
`CFC.sqrt P * H * CFC.sqrt P` when `H, P` are positive definite. -/
theorem PosDef.minEigenvalue_sqrt_mul_mul_sqrt_comm [Fintype n] [DecidableEq n] [Nonempty n]
    {H P : Matrix n n 𝕜} (hH : H.PosDef) (hP : P.PosDef) :
    (isHermitian_sqrt_mul_mul_sqrt H hP.isHermitian).minEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt P hH.isHermitian).minEigenvalue := by
  rw [IsHermitian.minEigenvalue_def, IsHermitian.minEigenvalue_def,
    hH.posSemidef.eigenvaluesInc_sqrt_mul_mul_sqrt_eq hP.posSemidef]

/-- Commutativity of the Euclidean operator norm `‖CFC.sqrt H * P * CFC.sqrt H‖` and
`‖CFC.sqrt P * H * CFC.sqrt P‖`. -/
theorem PosSemidef.l2_opNorm_sqrt_mul_mul_sqrt_comm [Fintype n] [DecidableEq n]
    {H P : Matrix n n 𝕜} (hH : H.PosSemidef) (hP : P.PosSemidef) :
    ‖CFC.sqrt H * P * CFC.sqrt H‖ = ‖CFC.sqrt P * H * CFC.sqrt P‖ := by
  by_cases hne : Nonempty n
  · have hSH : (CFC.sqrt H).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
    have hSP : (CFC.sqrt P).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    have h1 : (CFC.sqrt H * P * CFC.sqrt H).PosSemidef := by
      simpa only [hSH.eq] using hP.mul_mul_conjTranspose_same (CFC.sqrt H)
    have h2 : (CFC.sqrt P * H * CFC.sqrt P).PosSemidef := by
      simpa only [hSP.eq] using hH.mul_mul_conjTranspose_same (CFC.sqrt P)
    rw [h1.l2_opNorm_eq_maxEigenvalue, h2.l2_opNorm_eq_maxEigenvalue]
    exact hH.maxEigenvalue_sqrt_mul_mul_sqrt_comm hP
  · rw [not_nonempty_iff] at hne
    simp [Subsingleton.elim (CFC.sqrt H * P * CFC.sqrt H) 0,
      Subsingleton.elim (CFC.sqrt P * H * CFC.sqrt P) 0]

/-- If `H, P` are positive definite, then `CFC.sqrt H * P * CFC.sqrt H` is positive definite. -/
theorem PosDef.sqrt_mul_mul_sqrt_posDef [Fintype n]
    {H P : Matrix n n 𝕜} (hH : H.PosDef) (hP : P.PosDef) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt H * P * CFC.sqrt H).PosDef := by
  intro _
  obtain ⟨V, hV⟩ := (hH.isStrictlyPositive.isUnit_cfcSqrt H).exists_right_inv
  have hinj : Function.Injective (CFC.sqrt H).vecMul := fun u v huv ↦ by
    dsimp only at huv
    calc u = (u ᵥ* CFC.sqrt H) ᵥ* V := by rw [vecMul_vecMul, hV, vecMul_one]
      _ = (v ᵥ* CFC.sqrt H) ᵥ* V := by rw [huv]
      _ = v := by rw [vecMul_vecMul, hV, vecMul_one]
  have hSH : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  simpa only [hSH.eq] using hP.mul_mul_conjTranspose_same hinj

end LoewnerNormAndSqrt

/-! ### 7. Concrete `Fin 2` Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Positive witness on `Fin 2`: the singular rank-`1` positive semidefinite matrix
`M = !![1, 1; 1, 1]` has `posMinEigenvalue = 2`, exact rank-`1` spectral truncation
`spectralTrunc 1 = M`, and generalized Nyström approximation `genNystromApprox M Ω Ω ≤ M` with
rank at most `1` for `Ω = col ![1, 0]`. -/
theorem exists_singular_posSemidef_spectralTrunc_genNystrom_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosSemidef) (Ω : Matrix (Fin 2) (Fin 1) ℝ),
      M ≠ 0 ∧ M.rank = 1 ∧ hM.isHermitian.posMinEigenvalue = 2 ∧
        hM.spectralTrunc 1 = M ∧ (hM.spectralTrunc 1).rank = 1 ∧
        genNystromApprox M Ω Ω ≤ M ∧ (genNystromApprox M Ω Ω).rank ≤ 1 := by
  let u : Fin 2 → ℝ := fun _ ↦ 1; let M : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec u u
  have hM : M.PosSemidef := by simpa only [M, star_trivial] using posSemidef_vecMulVec_self_star u
  let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [M, u, vecMulVec_apply] at h00
  have hM_rk : M.rank = 1 := by
    have hle : M.rank ≤ 1 := (show M = Matrix.of (fun _ (_ : Fin 1) ↦ (1 : ℝ)) *
        Matrix.of (fun (_ : Fin 1) _ ↦ (1 : ℝ)) by
      ext i j; simp [M, u, Matrix.mul_apply, vecMulVec_apply]) ▸ (rank_mul_le_right _ _).trans
        (by simpa only [Fintype.card_fin] using
          (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))).rank_le_card_height)
    have hge : 1 ≤ M.rank := Module.finrank_pos_iff.mpr ⟨⟨⟨M.mulVecLin u, ⟨u, rfl⟩⟩, 0, fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) 0
      simp [M, u, Matrix.mulVec, vecMulVec_apply] at h0⟩⟩
    omega
  have hM_eq : M = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, u, vecMulVec_apply]
  have htr_M : M.trace = 2 := by rw [hM_eq, trace_fin_two]; norm_num
  have hdet_M : M.det = 0 := by rw [hM_eq, det_fin_two]; norm_num
  have hadd : hM.isHermitian.maxEigenvalue + hM.isHermitian.minEigenvalue = 2 := by
    simpa [htr_M] using hM.isHermitian.add_eigenvalues_fin_two
  have hmul : hM.isHermitian.maxEigenvalue * hM.isHermitian.minEigenvalue = 0 := by
    simpa [hdet_M] using hM.isHermitian.mul_eigenvalues_fin_two
  have hle_eig := hM.isHermitian.minEigenvalue_le_maxEigenvalue
  have hmin : hM.isHermitian.minEigenvalue = 0 :=
    (mul_eq_zero.mp hmul).elim (fun _ ↦ by exfalso; linarith) id
  have hlam0 : hM.isHermitian.eigenvalues₀ 0 = 2 := by
    simpa [IsHermitian.maxEigenvalue_def] using (by linarith : hM.isHermitian.maxEigenvalue = 2)
  have hlam1 : hM.isHermitian.eigenvalues₀ 1 = 0 :=
    (Fin.ext (by simp) : (0 : Fin (Fintype.card (Fin 2))).rev = 1) ▸
      (by simpa [IsHermitian.minEigenvalue_def, IsHermitian.eigenvaluesInc_def] using hmin)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have hpos_min : hM.isHermitian.posMinEigenvalue = 2 := by
    have hr : Set.range hM.isHermitian.eigenvalues = Set.range (![2, 0] : Fin 2 → ℝ) := by
      ext r; simp only [Set.mem_range]; constructor
      · rintro ⟨j, rfl⟩
        rw [← Equiv.apply_symm_apply e j, hM.isHermitian.eigenvalues_apply_equivOfCardEq]
        rcases (by have := (e.symm j).isLt; simp only [Fintype.card_fin] at this; omega :
            (e.symm j).val = 0 ∨ (e.symm j).val = 1) with h0 | h1
        · exact ⟨0, by rw [show e.symm j = 0 from Fin.ext h0, hlam0]; rfl⟩
        · exact ⟨1, by rw [show e.symm j = 1 from Fin.ext h1, hlam1]; rfl⟩
      · rintro ⟨k, rfl⟩; fin_cases k
        · exact ⟨e 0, (hM.isHermitian.eigenvalues_apply_equivOfCardEq 0).trans hlam0⟩
        · exact ⟨e 1, (hM.isHermitian.eigenvalues_apply_equivOfCardEq 1).trans hlam1⟩
    rw [posMinEigenvalue_eq_of_range_eq hM.isHermitian ![2, 0] hr]
    have h0mem : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ (0 : ℝ) < ![2, 0] i) := by
      norm_num
    rw [dite_eq_left_of_eq_true (eq_true ⟨0, h0mem⟩)]
    refine le_antisymm (Finset.inf'_le _ h0mem) (Finset.le_inf' ⟨0, h0mem⟩ _ fun i hi ↦ ?_)
    have hi' : (0 : ℝ) < ![2, 0] i := (Finset.mem_filter.mp hi).2
    fin_cases i <;> [norm_num; exact False.elim (by norm_num at hi')]
  have htrunc_eq : hM.spectralTrunc 1 = M := by
    have hd_psd : (M - hM.spectralTrunc 1).PosSemidef := Matrix.le_iff.mp (hM.spectralTrunc_le 1)
    have hT_tr : (hM.spectralTrunc 1).trace = 2 := by
      rw [(hM.spectralTrunc_isHermitian 1).trace_eq_sum_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      let f2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
      rw [← Equiv.sum_comp e, ← Equiv.sum_comp f2, Fin.sum_univ_two,
        (Fin.ext rfl : f2 0 = 0), (Fin.ext rfl : f2 1 = 1),
        (hM.spectralTrunc_isHermitian 1).eigenvalues_apply_equivOfCardEq 0,
        (hM.spectralTrunc_isHermitian 1).eigenvalues_apply_equivOfCardEq 1,
        hM.eigenvalues₀_spectralTrunc 1 0, hM.eigenvalues₀_spectralTrunc 1 1]; simp [hlam0]
    have hsum : ∑ j : Fin 2, hd_psd.isHermitian.eigenvalues j = 0 := by
      have h := hd_psd.isHermitian.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq, trace_sub, htr_M, hT_tr, sub_self] at h
      linarith
    exact (sub_eq_zero.mp (hd_psd.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hd_psd.eigenvalues_nonneg j).mp hsum i
        (Finset.mem_univ i)))).symm
  refine ⟨M, hM, Ω, hM_ne, hM_rk, hpos_min, htrunc_eq, (by rw [htrunc_eq]; exact hM_rk),
    hM.genNystromApprox_le Ω, by simpa using genNystromApprox_rank_le M Ω Ω⟩

/-- **Sharpness counterexample on `Fin 2`**: for `C = diag(1, 0)` and `B = diag(2, 1/2)`,
both matrices are PSD and `C ≤ B` in the Loewner order, yet `posMinEigenvalue C = 1 > 1/2 =
posMinEigenvalue B`, showing that the kernel-inclusion hypothesis `ker C ≤ ker B` in
`PosSemidef.posMinEigenvalue_le_posMinEigenvalue_of_le_of_ker_le` cannot be dropped. -/
theorem exists_le_posMinEigenvalue_gt_fin_two :
    ∃ (C B : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.PosSemidef) (hB : B.PosSemidef),
      C ≤ B ∧ hB.isHermitian.posMinEigenvalue < hC.isHermitian.posMinEigenvalue := by
  let dC : Fin 2 → ℝ := ![1, 0]; let dB : Fin 2 → ℝ := ![2, 1 / 2]
  let C := diagonal dC; let B := diagonal dB
  have hC : C.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [dC]
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [dB]
  have hCB : C ≤ B := Matrix.le_iff.mpr ((show B - C = diagonal fun i ↦ dB i - dC i by
    ext i j; by_cases hij : i = j <;> simp [B, C, hij]) ▸
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [dB, dC])
  have hpC : hC.isHermitian.posMinEigenvalue = 1 := by
    have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 < dC i) := by simp [dC]
    rw [hC.isHermitian.posMinEigenvalue_diagonal dC, dite_eq_left_of_eq_true (eq_true ⟨0, h0⟩)]
    refine le_antisymm (Finset.inf'_le dC h0) (Finset.le_inf' ⟨0, h0⟩ _ fun i hi ↦ ?_)
    have hi' : 0 < dC i := (Finset.mem_filter.mp hi).2; fin_cases i <;> simp [dC] at hi' ⊢
  have hpB : hB.isHermitian.posMinEigenvalue = 1 / 2 := by
    have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 < dB i) := by norm_num [dB]
    rw [hB.isHermitian.posMinEigenvalue_diagonal dB, dite_eq_left_of_eq_true (eq_true ⟨1, h1⟩)]
    exact le_antisymm ((Finset.inf'_le dB h1).trans_eq (by norm_num [dB]))
      (Finset.le_inf' ⟨1, h1⟩ _ fun i _ ↦ by fin_cases i <;> norm_num [dB])
  refine ⟨C, B, hC, hB, hCB, ?_⟩; rw [hpC, hpB]; norm_num

end Witnesses

end Matrix
