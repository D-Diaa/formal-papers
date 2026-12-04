/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Block-Stacked SVD Compression and Subspace Pairing Symmetry

Reusable matrix-analytic theory for stacked block-row and block-column SVD compression over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) inside `namespace PaperLib.Matrix`. All results are proved
unconditionally under standard Lean axioms.

1. **Elementwise max-norm vs spectral `ℓ²` operator-norm sandwich**: `PaperLib.Matrix.elemNorm`
   (bridged to `Matrix.Norms.Elementwise` and `Matrix.maxNorm`), the two-sided inequality
   `elemNorm A ≤ ‖A‖_{2→2} ≤ √(card m * card n) * elemNorm A`, its real `Matrix.maxNorm`
   specialization, and `Fin 2 × Fin 2` sharpness witnesses attaining both bounds.
2. **Stacked block-row and block-column matrix families**: `PaperLib.Matrix.blockRowMat` and
   `PaperLib.Matrix.blockColMat` with algebraic, transpose, conjugate-transpose, and
   `elemNorm`/`maxNorm` characterizations; spectral dominance
   `‖K i‖_{2→2} ≤ ‖blockRowMat K‖_{2→2}`, `‖K i‖_{2→2} ≤ ‖blockColMat K‖_{2→2}`, and left/right
   residual dominance `‖A * K i‖_{2→2} ≤ ‖A * blockRowMat K‖_{2→2}` and
   `‖K i * B‖_{2→2} ≤ ‖blockColMat K * B‖_{2→2}`; involutive / bijective pairing symmetry
   `(K i)ᴴ = K (σ i)` yielding identical singular values and spectral norms; and a `Fin 2`
   separation witness `‖blockRowMat K‖_{2→2} = √2 ≠ 1`.
3. **Coupled SVD identities, two-sided orthonormal subspace compression, and TSVD error bound**:
   coupled core identities `Uᴴ * K i * R = S_fat * (V i)ᴴ * R = Uᴴ * Q i * Λ_thin`, isometric
   projector bounds `‖U_tilde * U_tildeᴴ‖_{2→2} ≤ 1` and `‖1 - U_tilde * U_tildeᴴ‖_{2→2} ≤ 1`,
   the exact two-sided compression residual identity, operator-norm bound via stacked block-row
   and block-column residuals, spectral truncation corollaries (`truncSvdProj`, subspace
   annihilation, and `IsUnitaryFullSVD`), and single-matrix `truncSvdTol` approximation bound
   `PaperLib.Matrix.l2_opNorm_truncSvdTol_sub_le`.

## Main definitions

- `PaperLib.Matrix.elemNorm`: elementwise supremum norm `max_{i, j} ‖A i j‖` extracted from
  `Matrix.seminormedAddCommGroup` for simultaneous use with `Matrix.Norms.L2Operator`.
- `PaperLib.Matrix.blockRowMat`: horizontal concatenation `[K i₁ | K i₂ | ...]` of a matrix family
  `K : ι → Matrix m n α`.
- `PaperLib.Matrix.blockColMat`: vertical concatenation `[K i₁ ; K i₂ ; ...]` of a matrix family
  `K : ι → Matrix m n α`.

## Main results

- `PaperLib.Matrix.l2_opNorm_sandwich_elemNorm`, `PaperLib.Matrix.l2_opNorm_sandwich_maxNorm`,
  `PaperLib.Matrix.l2_opNorm_sandwich_sharp_upper_fin_two`,
  `PaperLib.Matrix.l2_opNorm_sandwich_sharp_lower_fin_two`: elementwise max-norm vs spectral
  operator-norm sandwich and `Fin 2 × Fin 2` sharpness.
- `PaperLib.Matrix.elemNorm_blockRowMat_le_iff`, `PaperLib.Matrix.elemNorm_blockColMat_le_iff`,
  `PaperLib.Matrix.l2_opNorm_le_l2_opNorm_blockRowMat`,
  `PaperLib.Matrix.l2_opNorm_le_l2_opNorm_blockColMat`,
  `PaperLib.Matrix.l2_opNorm_mul_le_l2_opNorm_mul_blockRowMat`,
  `PaperLib.Matrix.l2_opNorm_mul_le_l2_opNorm_blockColMat_mul`: block stacking norm bounds and
  spectral residual dominance.
- `PaperLib.Matrix.singularValues_blockColMat_eq_blockRowMat_of_conjTranspose_equiv`,
  `PaperLib.Matrix.l2_opNorm_blockColMat_eq_blockRowMat_of_conjTranspose_equiv`,
  `PaperLib.Matrix.singularValues_blockColMat_eq_blockRowMat_of_transpose_equiv`,
  `PaperLib.Matrix.l2_opNorm_blockColMat_eq_blockRowMat_of_transpose_equiv`,
  `PaperLib.Matrix.exists_l2_opNorm_blockRowMat_ne_blockColMat_fin_two`: pairing symmetry and
  separation witness.
- `PaperLib.Matrix.coupled_svd_eq_of_factorization`,
  `PaperLib.Matrix.coupled_svd_eq_of_block_factorization`,
  `PaperLib.Matrix.l2_opNorm_isometry_le_one`, `PaperLib.Matrix.l2_opNorm_proj_le_one`,
  `PaperLib.Matrix.l2_opNorm_one_sub_proj_le_one`, `PaperLib.Matrix.sub_twoSided_compress_eq`,
  `PaperLib.Matrix.l2_opNorm_sub_twoSided_compress_le`,
  `PaperLib.Matrix.l2_opNorm_one_sub_proj_mul_le_of_svd_split`,
  `PaperLib.Matrix.l2_opNorm_one_sub_truncSvdProj_mul_blockRowMat_le`,
  `PaperLib.Matrix.l2_opNorm_blockColMat_mul_one_sub_truncSvdProj_le`,
  `PaperLib.Matrix.l2_opNorm_one_sub_proj_mul_blockRowMat_le_of_isUnitaryFullSVD`,
  `PaperLib.Matrix.l2_opNorm_blockColMat_mul_one_sub_proj_le_of_isUnitaryFullSVD`,
  `PaperLib.Matrix.l2_opNorm_truncSvdTol_sub_le`: coupled SVD identities, two-sided subspace
  compression bounds, and spectral truncation corollaries.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer Series in Computational
  Mathematics, Springer, 2015, `doi:10.1007/978-3-662-47324-5`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2012, `doi:10.1017/cbo9781139020411`.

## Tags

matrix norm, block matrix, singular value decomposition, subspace compression, truncated SVD
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Elementwise Max-Norm and Spectral `ℓ²` Operator-Norm Sandwich -/

section ElemNormAPI

variable {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]

/-- Elementwise supremum norm `max_{i, j} ‖A i j‖` on `Matrix m n α`, extracted explicitly from
`Matrix.seminormedAddCommGroup` so it can be combined cleanly with `Matrix.Norms.L2Operator`. -/
@[expose] noncomputable def elemNorm (A : Matrix m n α) : ℝ :=
  @norm (Matrix m n α) Matrix.seminormedAddCommGroup.toNorm A

/-- Definitional expansion of `PaperLib.Matrix.elemNorm`. -/
theorem elemNorm_def (A : Matrix m n α) :
    elemNorm A = @norm (Matrix m n α) Matrix.seminormedAddCommGroup.toNorm A := rfl

/-- Under `Matrix.Norms.Elementwise`, `PaperLib.Matrix.elemNorm A` coincides with `‖A‖`. -/
theorem elemNorm_eq_elementwise_norm (A : Matrix m n α) :
    elemNorm A = by open scoped Matrix.Norms.Elementwise in exact ‖A‖ := rfl

/-- Over `ℝ`, `PaperLib.Matrix.elemNorm` coincides with `Matrix.maxNorm`. -/
theorem elemNorm_eq_maxNorm (A : Matrix m n ℝ) : elemNorm A = A.maxNorm := by
  rw [maxNorm_def]; rfl

/-- `Matrix.elemNorm` is unconditionally nonnegative. -/
theorem elemNorm_nonneg (A : Matrix m n α) : 0 ≤ elemNorm A := by
  open scoped Matrix.Norms.Elementwise in exact norm_nonneg A

/-- Every entry norm `‖A i j‖` is bounded above by `elemNorm A`. -/
theorem norm_apply_le_elemNorm (A : Matrix m n α) (i : m) (j : n) :
    ‖A i j‖ ≤ elemNorm A := by
  open scoped Matrix.Norms.Elementwise in exact Matrix.norm_apply_le_norm A

/-- Entrywise characterization of `elemNorm A ≤ r` for `0 ≤ r`. -/
theorem elemNorm_le_iff {A : Matrix m n α} {r : ℝ} (hr : 0 ≤ r) :
    elemNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  open scoped Matrix.Norms.Elementwise in exact Matrix.norm_le_iff hr

/-- The elementwise max-norm of the zero matrix is `0`. -/
@[simp, grind =] theorem elemNorm_zero : elemNorm (0 : Matrix m n α) = 0 := by
  open scoped Matrix.Norms.Elementwise in exact norm_zero

/-- The elementwise max-norm is invariant under negation. -/
@[simp, grind =] theorem elemNorm_neg (A : Matrix m n α) : elemNorm (-A) = elemNorm A := by
  open scoped Matrix.Norms.Elementwise in exact norm_neg A

/-- Subadditivity of `Matrix.elemNorm`. -/
theorem elemNorm_add_le (A B : Matrix m n α) : elemNorm (A + B) ≤ elemNorm A + elemNorm B := by
  open scoped Matrix.Norms.Elementwise in exact norm_add_le A B

/-- Triangle inequality for subtraction in `Matrix.elemNorm`. -/
theorem elemNorm_sub_le (A B : Matrix m n α) : elemNorm (A - B) ≤ elemNorm A + elemNorm B := by
  open scoped Matrix.Norms.Elementwise in exact norm_sub_le A B

/-- Symmetry of `Matrix.elemNorm (A - B)`. -/
theorem elemNorm_sub_comm (A B : Matrix m n α) : elemNorm (A - B) = elemNorm (B - A) := by
  open scoped Matrix.Norms.Elementwise in exact norm_sub_rev A B

/-- The elementwise max-norm is invariant under transposition. -/
@[simp, grind =] theorem elemNorm_transpose (A : Matrix m n α) :
    elemNorm Aᵀ = elemNorm A := by
  open scoped Matrix.Norms.Elementwise in exact Matrix.norm_transpose A

/-- The elementwise max-norm is invariant under conjugate transposition. -/
@[simp, grind =] theorem elemNorm_conjTranspose [StarAddMonoid α] [NormedStarGroup α]
    (A : Matrix m n α) : elemNorm Aᴴ = elemNorm A := by
  open scoped Matrix.Norms.Elementwise in exact Matrix.norm_conjTranspose A

/-- Absolute homogeneity of `Matrix.elemNorm` over a normed field. -/
@[simp, grind =] theorem elemNorm_smul {R : Type*} [NormedField R] [NormedSpace R α]
    (c : R) (A : Matrix m n α) : elemNorm (c • A) = ‖c‖ * elemNorm A := by
  open scoped Matrix.Norms.Elementwise in exact norm_smul c A

/-- Definiteness of `Matrix.elemNorm` over a `NormedAddCommGroup`. -/
@[simp, grind =] theorem elemNorm_eq_zero_iff {β : Type*} [NormedAddCommGroup β]
    (A : Matrix m n β) : elemNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Elementwise in exact norm_eq_zero

end ElemNormAPI

section NormSandwich

open scoped Matrix.Norms.L2Operator

/-- **Elementwise max-norm vs spectral `ℓ²`-operator-norm sandwich**: for every rectangular
`A : Matrix m n 𝕜` over `[RCLike 𝕜]`,
`elemNorm A ≤ ‖A‖ ≤ √(card m * card n) * elemNorm A`. -/
theorem l2_opNorm_sandwich_elemNorm {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    elemNorm A ≤ ‖A‖ ∧
      ‖A‖ ≤ Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * elemNorm A := by
  refine ⟨?_, ?_⟩
  · exact (elemNorm_le_iff (norm_nonneg A)).mpr fun i j ↦ norm_apply_le_l2_opNorm A i j
  · have hfrob := (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).1
    have hsum : ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 ≤
        ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * (elemNorm A) ^ 2 := by
      calc ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2
          ≤ ∑ _i : m, ∑ _j : n, (elemNorm A) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_elemNorm A i j) 2
        _ = ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * (elemNorm A) ^ 2 := by
            simp [Finset.sum_const, mul_assoc]
    have hsqrt : Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) ≤
        Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * elemNorm A := by
      calc Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)
          ≤ Real.sqrt (((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * (elemNorm A) ^ 2) :=
            Real.sqrt_le_sqrt hsum
        _ = Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) *
              Real.sqrt ((elemNorm A) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * elemNorm A := by
            rw [Real.sqrt_sq (elemNorm_nonneg A)]
    exact hfrob.trans hsqrt

/-- **Real `Matrix.maxNorm` vs spectral `ℓ²`-operator-norm sandwich**: specialization of
`l2_opNorm_sandwich_elemNorm` to `A : Matrix m n ℝ`. -/
theorem l2_opNorm_sandwich_maxNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    A.maxNorm ≤ ‖A‖ ∧
      ‖A‖ ≤ Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * A.maxNorm := by
  simpa only [elemNorm_eq_maxNorm] using l2_opNorm_sandwich_elemNorm A

/-- **Sharpness of the upper sandwich bound on `Fin 2 × Fin 2`**: the all-ones matrix satisfies
`elemNorm A = 1` and `‖A‖ = √(2 * 2) * elemNorm A = 2`. -/
theorem l2_opNorm_sandwich_sharp_upper_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ _ ↦ 1
    elemNorm A = 1 ∧ ‖A‖ = 2 ∧
      ‖A‖ = Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) * elemNorm A := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ _ ↦ 1
  have helem : elemNorm A = 1 := by
    refine le_antisymm ((elemNorm_le_iff zero_le_one).mpr fun i j ↦ by simp [A]) ?_
    simpa [A] using norm_apply_le_elemNorm A 0 0
  have hsqrt4 : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = 2 := by
    rw [Fintype.card_fin]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hle : ‖A‖ ≤ 2 := by
    have hs := (l2_opNorm_sandwich_elemNorm A).2
    rwa [helem, mul_one, hsqrt4] at hs
  have hge : 2 ≤ ‖A‖ := by
    let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : 𝕜)
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, norm_one, one_pow]
      norm_num
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
    have hAv : (EuclideanSpace.equiv (Fin 2) 𝕜).symm (A *ᵥ v.ofLp) = (2 : 𝕜) • v := by
      apply WithLp.ofLp_injective 2
      ext i
      change (∑ j : Fin 2, A i j * v.ofLp j) = (2 : 𝕜) * v.ofLp i
      rw [Fin.sum_univ_two]
      simp only [A, Matrix.of_apply, v, mul_one]
      norm_num
    have hmul := A.l2_opNorm_mulVec v
    rw [hAv, norm_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by simp, hv_norm] at hmul
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul' : Real.sqrt 2 * 2 ≤ Real.sqrt 2 * ‖A‖ := by
      simpa only [mul_comm] using hmul
    exact (mul_le_mul_iff_right₀ hpos).mp hmul'
  have hnorm : ‖A‖ = 2 := le_antisymm hle hge
  refine ⟨helem, hnorm, ?_⟩
  rw [hnorm, helem, mul_one, hsqrt4]

/-- **Sharpness of the lower sandwich bound on `Fin 2 × Fin 2`**: the identity matrix satisfies
`elemNorm (1 : Matrix (Fin 2) (Fin 2) 𝕜) = 1 = ‖(1 : Matrix (Fin 2) (Fin 2) 𝕜)‖` with strict
gap below the upper bound. -/
theorem l2_opNorm_sandwich_sharp_lower_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let I₂ : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    elemNorm I₂ = 1 ∧ ‖I₂‖ = 1 ∧ ‖I₂‖ = elemNorm I₂ ∧
      ‖I₂‖ < Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) * elemNorm I₂ := by
  dsimp only
  let I₂ : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  have helem : elemNorm I₂ = 1 := by
    refine le_antisymm ((elemNorm_le_iff zero_le_one).mpr fun i j ↦ ?_) ?_
    · by_cases hij : i = j <;> simp [I₂, hij]
    · simpa [I₂] using norm_apply_le_elemNorm I₂ 0 0
  have hle : ‖I₂‖ ≤ 1 := l2_opNorm_one_le
  have hge : 1 ≤ ‖I₂‖ := by
    simpa [helem] using (l2_opNorm_sandwich_elemNorm I₂).1
  have hnorm : ‖I₂‖ = 1 := le_antisymm hle hge
  have hsqrt4 : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = 2 := by
    rw [Fintype.card_fin]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨helem, hnorm, hnorm.trans helem.symm, ?_⟩
  rw [hnorm, helem, mul_one, hsqrt4]
  norm_num

end NormSandwich

/-! ### 2. Stacked Block-Row and Block-Column Matrix Families -/

section BlockRowColDefs

variable {ι m n α : Type*}

/-- Horizontal concatenation `[K i₁ | K i₂ | ...]` of a family `K : ι → Matrix m n α` into a
single `m × (ι × n)` matrix. -/
@[expose] def blockRowMat (K : ι → Matrix m n α) : Matrix m (ι × n) α :=
  Matrix.of fun r p ↦ K p.1 r p.2

/-- Vertical concatenation `[K i₁ ; K i₂ ; ...]` of a family `K : ι → Matrix m n α` into a
single `(ι × m) × n` matrix. -/
@[expose] def blockColMat (K : ι → Matrix m n α) : Matrix (ι × m) n α :=
  Matrix.of fun p c ↦ K p.1 p.2 c

/-- Definitional expansion of `PaperLib.Matrix.blockRowMat`. -/
theorem blockRowMat_def (K : ι → Matrix m n α) :
    blockRowMat K = Matrix.of fun r p ↦ K p.1 r p.2 := rfl

/-- Definitional expansion of `PaperLib.Matrix.blockColMat`. -/
theorem blockColMat_def (K : ι → Matrix m n α) :
    blockColMat K = Matrix.of fun p c ↦ K p.1 p.2 c := rfl

/-- Entrywise formula for `PaperLib.Matrix.blockRowMat`. -/
@[simp, grind =] theorem blockRowMat_apply (K : ι → Matrix m n α) (r : m) (i : ι) (c : n) :
    blockRowMat K r (i, c) = K i r c := rfl

/-- Entrywise formula for `PaperLib.Matrix.blockColMat`. -/
@[simp, grind =] theorem blockColMat_apply (K : ι → Matrix m n α) (i : ι) (r : m) (c : n) :
    blockColMat K (i, r) c = K i r c := rfl

/-- Stacking the zero matrix family horizontally yields `0`. -/
@[simp, grind =] theorem blockRowMat_zero [Zero α] :
    blockRowMat (fun _ : ι ↦ (0 : Matrix m n α)) = 0 := by ext _ ⟨_, _⟩; simp

/-- Stacking the zero matrix family vertically yields `0`. -/
@[simp, grind =] theorem blockColMat_zero [Zero α] :
    blockColMat (fun _ : ι ↦ (0 : Matrix m n α)) = 0 := by ext ⟨_, _⟩ _; simp

/-- Horizontal block stacking commutes with addition. -/
theorem blockRowMat_add [Add α] (K L : ι → Matrix m n α) :
    blockRowMat (fun i ↦ K i + L i) = blockRowMat K + blockRowMat L := by
  ext r ⟨i, c⟩; simp

/-- Vertical block stacking commutes with addition. -/
theorem blockColMat_add [Add α] (K L : ι → Matrix m n α) :
    blockColMat (fun i ↦ K i + L i) = blockColMat K + blockColMat L := by
  ext ⟨i, r⟩ c; simp

/-- Horizontal block stacking commutes with subtraction. -/
theorem blockRowMat_sub [Sub α] (K L : ι → Matrix m n α) :
    blockRowMat (fun i ↦ K i - L i) = blockRowMat K - blockRowMat L := by
  ext r ⟨i, c⟩; simp

/-- Vertical block stacking commutes with subtraction. -/
theorem blockColMat_sub [Sub α] (K L : ι → Matrix m n α) :
    blockColMat (fun i ↦ K i - L i) = blockColMat K - blockColMat L := by
  ext ⟨i, r⟩ c; simp

/-- Horizontal block stacking commutes with scalar multiplication. -/
theorem blockRowMat_smul {R : Type*} [SMul R α] (a : R)
    (K : ι → Matrix m n α) :
    blockRowMat (fun i ↦ a • K i) = a • blockRowMat K := by
  ext r ⟨i, c⟩; simp

/-- Vertical block stacking commutes with scalar multiplication. -/
theorem blockColMat_smul {R : Type*} [SMul R α] (a : R)
    (K : ι → Matrix m n α) :
    blockColMat (fun i ↦ a • K i) = a • blockColMat K := by
  ext ⟨i, r⟩ c; simp

/-- Transposing a horizontal block matrix yields the vertical block matrix of transposes. -/
theorem transpose_blockRowMat (K : ι → Matrix m n α) :
    (blockRowMat K)ᵀ = blockColMat (fun i ↦ (K i)ᵀ) := by
  ext ⟨i, c⟩ r; simp

/-- Transposing a vertical block matrix yields the horizontal block matrix of transposes. -/
theorem transpose_blockColMat (K : ι → Matrix m n α) :
    (blockColMat K)ᵀ = blockRowMat (fun i ↦ (K i)ᵀ) := by
  ext c ⟨i, r⟩; simp

/-- Conjugate-transposing a horizontal block matrix yields the vertical block matrix of conjugate
transposes. -/
theorem conjTranspose_blockRowMat [Star α] (K : ι → Matrix m n α) :
    (blockRowMat K)ᴴ = blockColMat (fun i ↦ (K i)ᴴ) := by
  ext ⟨i, c⟩ r; simp

/-- Conjugate-transposing a vertical block matrix yields the horizontal block matrix of conjugate
transposes. -/
theorem conjTranspose_blockColMat [Star α] (K : ι → Matrix m n α) :
    (blockColMat K)ᴴ = blockRowMat (fun i ↦ (K i)ᴴ) := by
  ext c ⟨i, r⟩; simp

/-- Left multiplication distributes across a horizontally stacked block matrix. -/
theorem mul_blockRowMat {p : Type*} [Fintype m] [NonUnitalNonAssocSemiring α]
    (A : Matrix p m α) (K : ι → Matrix m n α) :
    A * blockRowMat K = blockRowMat (fun i ↦ A * K i) := by
  ext r ⟨i, c⟩
  simp [Matrix.mul_apply]

/-- Right multiplication distributes across a vertically stacked block matrix. -/
theorem blockColMat_mul {p : Type*} [Fintype n] [NonUnitalNonAssocSemiring α]
    (K : ι → Matrix m n α) (B : Matrix n p α) :
    blockColMat K * B = blockColMat (fun i ↦ K i * B) := by
  ext ⟨i, r⟩ c
  simp [Matrix.mul_apply]

/-- Elementwise-norm bound characterization for `blockRowMat K`. -/
theorem elemNorm_blockRowMat_le_iff [Fintype ι] [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] {K : ι → Matrix m n α} {r : ℝ} (hr : 0 ≤ r) :
    elemNorm (blockRowMat K) ≤ r ↔ ∀ i, elemNorm (K i) ≤ r := by
  simp_rw [elemNorm_le_iff hr]
  exact ⟨fun h i x y ↦ h x (i, y), fun h x ⟨i, y⟩ ↦ h i x y⟩

/-- Elementwise-norm bound characterization for `blockColMat K`. -/
theorem elemNorm_blockColMat_le_iff [Fintype ι] [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] {K : ι → Matrix m n α} {r : ℝ} (hr : 0 ≤ r) :
    elemNorm (blockColMat K) ≤ r ↔ ∀ i, elemNorm (K i) ≤ r := by
  simp_rw [elemNorm_le_iff hr]
  exact ⟨fun h i x y ↦ h (i, x) y, fun h ⟨i, x⟩ y ↦ h i x y⟩

/-- Real `Matrix.maxNorm` bound characterization for `blockRowMat K`. -/
theorem maxNorm_blockRowMat_le_iff [Fintype ι] [Fintype m] [Fintype n]
    {K : ι → Matrix m n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (blockRowMat K).maxNorm ≤ r ↔ ∀ i, (K i).maxNorm ≤ r := by
  simpa only [← elemNorm_eq_maxNorm] using elemNorm_blockRowMat_le_iff hr

/-- Real `Matrix.maxNorm` bound characterization for `blockColMat K`. -/
theorem maxNorm_blockColMat_le_iff [Fintype ι] [Fintype m] [Fintype n]
    {K : ι → Matrix m n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (blockColMat K).maxNorm ≤ r ↔ ∀ i, (K i).maxNorm ≤ r := by
  simpa only [← elemNorm_eq_maxNorm] using elemNorm_blockColMat_le_iff hr

end BlockRowColDefs

section BlockSpectralAndSymmetry

open scoped Matrix.Norms.L2Operator

/-- **Block-row spectral dominance**: for every index `i : ι`, `‖K i‖ ≤ ‖blockRowMat K‖`. -/
theorem l2_opNorm_le_l2_opNorm_blockRowMat {ι m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n]
    (K : ι → Matrix m n 𝕜) (i : ι) :
    ‖K i‖ ≤ ‖blockRowMat K‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (blockRowMat K)) fun v ↦ ?_
  let w : EuclideanSpace 𝕜 (ι × n) :=
    WithLp.toLp 2 fun p : ι × n ↦ if p.1 = i then v.ofLp p.2 else 0
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hzero : ∀ j ∈ (Finset.univ : Finset ι), j ≠ i →
        ∑ c : n, ‖w (j, c)‖ ^ 2 = 0 := fun j _ hj ↦ by simp [w, hj]
    rw [Finset.sum_eq_single i hzero (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [w]
  have hact : (EuclideanSpace.equiv m 𝕜).symm ((blockRowMat K) *ᵥ w.ofLp) =
      (toEuclideanLin (K i) |> LinearMap.toContinuousLinearMap) v := by
    apply WithLp.ofLp_injective 2
    ext r
    change ∑ p : ι × n, (blockRowMat K) r p * w.ofLp p = ∑ c : n, K i r c * v.ofLp c
    rw [Fintype.sum_prod_type]
    have hzero : ∀ j ∈ (Finset.univ : Finset ι), j ≠ i →
        ∑ c : n, (blockRowMat K) r (j, c) * w.ofLp (j, c) = 0 := fun j _ hj ↦ by
      simp [w, hj]
    rw [Finset.sum_eq_single i hzero (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [w]
  calc ‖(toEuclideanLin (K i) |> LinearMap.toContinuousLinearMap) v‖
      = ‖(EuclideanSpace.equiv m 𝕜).symm ((blockRowMat K) *ᵥ w.ofLp)‖ := by rw [hact]
    _ ≤ ‖blockRowMat K‖ * ‖w‖ := (blockRowMat K).l2_opNorm_mulVec w
    _ = ‖blockRowMat K‖ * ‖v‖ := by rw [hw_norm]

/-- **Block-column spectral dominance**: for every index `i : ι`, `‖K i‖ ≤ ‖blockColMat K‖`. -/
theorem l2_opNorm_le_l2_opNorm_blockColMat {ι m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    (K : ι → Matrix m n 𝕜) (i : ι) :
    ‖K i‖ ≤ ‖blockColMat K‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (blockColMat K)) fun v ↦ ?_
  have hsq : ‖(toEuclideanLin (K i) |> LinearMap.toContinuousLinearMap) v‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv (ι × m) 𝕜).symm ((blockColMat K) *ᵥ v.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hle := Finset.single_le_sum
      (f := fun j : ι ↦ ∑ r : m, ‖((blockColMat K) *ᵥ v.ofLp) (j, r)‖ ^ 2)
      (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    refine le_trans ?_ hle
    refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
    rfl
  exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans ((blockColMat K).l2_opNorm_mulVec v)

/-- **Left-multiplied block-row spectral dominance**: for every `A : Matrix p m 𝕜` and `i : ι`,
`‖A * K i‖ ≤ ‖A * blockRowMat K‖`. -/
theorem l2_opNorm_mul_le_l2_opNorm_mul_blockRowMat {ι p m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype p] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix p m 𝕜) (K : ι → Matrix m n 𝕜) (i : ι) :
    ‖A * K i‖ ≤ ‖A * blockRowMat K‖ := by
  rw [mul_blockRowMat]
  exact l2_opNorm_le_l2_opNorm_blockRowMat (fun j ↦ A * K j) i

/-- **Right-multiplied block-column spectral dominance**: for every `B : Matrix n p 𝕜` and `i : ι`,
`‖K i * B‖ ≤ ‖blockColMat K * B‖`. -/
theorem l2_opNorm_mul_le_l2_opNorm_blockColMat_mul {ι m n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq p] [Fintype p]
    (K : ι → Matrix m n 𝕜) (B : Matrix n p 𝕜) (i : ι) :
    ‖K i * B‖ ≤ ‖blockColMat K * B‖ := by
  classical
  rw [blockColMat_mul]
  exact l2_opNorm_le_l2_opNorm_blockColMat (fun j ↦ K j * B) i

/-- **Block-row permutation identity under conjugate-transpose pairing**: if `σ : ι ≃ ι` satisfies
`(K i)ᴴ = K (σ i)` for all `i`, then `(blockRowMat K)ᴴ` equals `blockColMat K` left-multiplied by
the block-row permutation matrix of `σ × id`. -/
theorem conjTranspose_blockRowMat_eq_permMatrix_mul_blockColMat {ι m R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (K : ι → Matrix m m R) (σ : ι ≃ ι) (hK : ∀ i, (K i)ᴴ = K (σ i)) :
    (blockRowMat K)ᴴ =
      Equiv.Perm.permMatrix R (Equiv.prodCongr σ (Equiv.refl m)) * blockColMat K := by
  rw [permMatrix_mul_eq_submatrix]
  ext ⟨i, r⟩ c
  simpa using congr_fun₂ (hK i) r c

/-- **Singular-value invariance under conjugate-transpose pairing**: if `σ : ι ≃ ι` satisfies
`(K i)ᴴ = K (σ i)` for all `i`, then `blockColMat K` and `blockRowMat K` have identical singular
value sequences. -/
theorem singularValues_blockColMat_eq_blockRowMat_of_conjTranspose_equiv {ι m 𝕜 : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (K : ι → Matrix m m 𝕜) (σ : ι ≃ ι) (hK : ∀ i, (K i)ᴴ = K (σ i)) :
    (toEuclideanLin (blockColMat K)).singularValues =
      (toEuclideanLin (blockRowMat K)).singularValues := by
  let π : Equiv.Perm (ι × m) := Equiv.prodCongr σ (Equiv.refl m)
  let P : unitaryGroup (ι × m) 𝕜 := ⟨π.permMatrix 𝕜, permMatrix_mem_unitary π⟩
  have hperm : (blockRowMat K)ᴴ = (P : Matrix (ι × m) (ι × m) 𝕜) * blockColMat K :=
    conjTranspose_blockRowMat_eq_permMatrix_mul_blockColMat K σ hK
  have hadj : (toEuclideanLin (blockRowMat K)ᴴ).singularValues =
      (toEuclideanLin (blockRowMat K)).singularValues := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [← hadj, hperm, singularValues_toEuclideanLin_unitary_mul]

/-- **Spectral-norm equality under conjugate-transpose pairing**: if `σ : ι ≃ ι` satisfies
`(K i)ᴴ = K (σ i)` for all `i`, then `‖blockColMat K‖ = ‖blockRowMat K‖`. -/
theorem l2_opNorm_blockColMat_eq_blockRowMat_of_conjTranspose_equiv {ι m 𝕜 : Type*}
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (K : ι → Matrix m m 𝕜) (σ : ι ≃ ι) (hK : ∀ i, (K i)ᴴ = K (σ i)) :
    ‖blockColMat K‖ = ‖blockRowMat K‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
    singularValues_blockColMat_eq_blockRowMat_of_conjTranspose_equiv K σ hK]

/-- **Singular-value invariance under real transpose pairing**: if `K : ι → Matrix m m ℝ` and
`σ : ι ≃ ι` satisfy `(K i)ᵀ = K (σ i)` for all `i`, then `blockColMat K` and `blockRowMat K`
have identical singular values. -/
theorem singularValues_blockColMat_eq_blockRowMat_of_transpose_equiv {ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (K : ι → Matrix m m ℝ) (σ : ι ≃ ι) (hK : ∀ i, (K i)ᵀ = K (σ i)) :
    (toEuclideanLin (blockColMat K)).singularValues =
      (toEuclideanLin (blockRowMat K)).singularValues :=
  singularValues_blockColMat_eq_blockRowMat_of_conjTranspose_equiv K σ
    (fun i ↦ by simpa [conjTranspose_eq_transpose_of_trivial] using hK i)

/-- **Spectral-norm equality under real transpose pairing**: if `K : ι → Matrix m m ℝ` and
`σ : ι ≃ ι` satisfy `(K i)ᵀ = K (σ i)` for all `i`, then `‖blockColMat K‖ = ‖blockRowMat K‖`. -/
theorem l2_opNorm_blockColMat_eq_blockRowMat_of_transpose_equiv {ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (K : ι → Matrix m m ℝ) (σ : ι ≃ ι) (hK : ∀ i, (K i)ᵀ = K (σ i)) :
    ‖blockColMat K‖ = ‖blockRowMat K‖ :=
  l2_opNorm_blockColMat_eq_blockRowMat_of_conjTranspose_equiv K σ
    (fun i ↦ by simpa [conjTranspose_eq_transpose_of_trivial] using hK i)

/-- **Separation witness without pairing symmetry**: for `K 0 = [[1, 0], [0, 0]]` and
`K 1 = [[0, 1], [0, 0]]`, `‖blockRowMat K‖ = √2 ≠ 1 = ‖blockColMat K‖`. -/
theorem exists_l2_opNorm_blockRowMat_ne_blockColMat_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ K : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜,
      ‖blockRowMat K‖ = Real.sqrt 2 ∧ ‖blockColMat K‖ = 1 ∧
        ‖blockRowMat K‖ ≠ ‖blockColMat K‖ := by
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 :=
    fun i ↦ if i = 0 then Matrix.single 0 0 1 else Matrix.single 0 1 1
  have hrow_gram : blockRowMat K * (blockRowMat K)ᴴ =
      diagonal (fun r : Fin 2 ↦ if r = 0 then (2 : 𝕜) else 0) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, diagonal_apply]
    fin_cases a <;> fin_cases b <;>
      simp [K, Fin.sum_univ_two]
    norm_num
  have hrow_norm : ‖blockRowMat K‖ = Real.sqrt 2 := by
    have hsq : ‖blockRowMat K‖ ^ 2 = 2 := by
      rw [sq, ← l2_opNorm_conjTranspose (blockRowMat K), ← l2_opNorm_conjTranspose_mul_self,
        conjTranspose_conjTranspose, hrow_gram, l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp
      · simpa using norm_le_pi_norm (fun r : Fin 2 ↦ if r = 0 then (2 : 𝕜) else 0) 0
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcol_gram : (blockColMat K)ᴴ * blockColMat K = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases a <;> fin_cases b <;> simp [K, Fin.sum_univ_two]
  have hcol_norm : ‖blockColMat K‖ = 1 := by
    have hsq : ‖blockColMat K‖ ^ 2 = 1 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, hcol_gram, ← Matrix.diagonal_one,
        l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) ?_
      simp
    nlinarith [norm_nonneg (blockColMat K)]
  have hne : Real.sqrt 2 ≠ 1 := fun h ↦ by
    have h2 : (Real.sqrt 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2
  exact ⟨K, hrow_norm, hcol_norm, by rw [hrow_norm, hcol_norm]; exact hne⟩

end BlockSpectralAndSymmetry

/-! ### 3. Coupled Full-SVD Identities, Two-Sided Subspace Compression, and Spectral Truncation -/

section CoupledSVDAndCompression

open scoped Matrix.Norms.L2Operator

/-- **Coupled full-SVD core identity (blockwise form)**: whenever `Uᴴ * U = 1`, `Rᴴ * R = 1`,
`K = U * S_fat * Vᴴ`, and `K = Q * Λ_thin * Rᴴ`, the shared coupled core `Uᴴ * K * R`
satisfies both factorizations simultaneously. -/
theorem coupled_svd_eq_of_factorization {m n r₁ r₂ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype r₁] [Fintype r₂]
    {U : Matrix m m 𝕜} {R : Matrix n n 𝕜} {S_fat : Matrix m r₁ 𝕜} {V : Matrix n r₁ 𝕜}
    {Q : Matrix m r₂ 𝕜} {Λ_thin : Matrix r₂ n 𝕜} {K : Matrix m n 𝕜}
    (hU : Uᴴ * U = 1) (hR : Rᴴ * R = 1)
    (hrow : K = U * S_fat * Vᴴ) (hcol : K = Q * Λ_thin * Rᴴ) :
    Uᴴ * K * R = S_fat * Vᴴ * R ∧ Uᴴ * K * R = Uᴴ * Q * Λ_thin := by
  refine ⟨?_, ?_⟩
  · calc Uᴴ * K * R = Uᴴ * (U * S_fat * Vᴴ) * R := by rw [hrow]
      _ = (Uᴴ * U) * S_fat * Vᴴ * R := by simp only [Matrix.mul_assoc]
      _ = S_fat * Vᴴ * R := by rw [hU, Matrix.one_mul]
  · calc Uᴴ * K * R = Uᴴ * (Q * Λ_thin * Rᴴ) * R := by rw [hcol]
      _ = Uᴴ * Q * Λ_thin * (Rᴴ * R) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * Q * Λ_thin := by rw [hR, Matrix.mul_one]

/-- **Coupled full-SVD core identity from stacked `blockRowMat` and `blockColMat`
factorizations**: extracting each block `K i` from `blockRowMat K = U * S_fat * V_fatᴴ` and
`blockColMat K = Q_thin * Λ_thin * Rᴴ` yields the simultaneous coupled identity on every `i`. -/
theorem coupled_svd_eq_of_block_factorization {ι m n r₁ r₂ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂]
    {U : Matrix m m 𝕜} {R : Matrix n n 𝕜}
    {S_fat : Matrix m r₁ 𝕜} {V_fat : Matrix (ι × n) r₁ 𝕜}
    {Q_thin : Matrix (ι × m) r₂ 𝕜} {Λ_thin : Matrix r₂ n 𝕜}
    {K : ι → Matrix m n 𝕜}
    (hU : Uᴴ * U = 1) (hR : Rᴴ * R = 1)
    (hrow : blockRowMat K = U * S_fat * V_fatᴴ)
    (hcol : blockColMat K = Q_thin * Λ_thin * Rᴴ) (i : ι) :
    let V_i : Matrix n r₁ 𝕜 := V_fat.submatrix (fun c ↦ (i, c)) id
    let Q_i : Matrix m r₂ 𝕜 := Q_thin.submatrix (fun r ↦ (i, r)) id
    K i = U * S_fat * V_iᴴ ∧ K i = Q_i * Λ_thin * Rᴴ ∧
      Uᴴ * K i * R = S_fat * V_iᴴ * R ∧ Uᴴ * K i * R = Uᴴ * Q_i * Λ_thin := by
  dsimp only
  let V_i : Matrix n r₁ 𝕜 := V_fat.submatrix (fun c ↦ (i, c)) id
  let Q_i : Matrix m r₂ 𝕜 := Q_thin.submatrix (fun r ↦ (i, r)) id
  have hrow_i : K i = U * S_fat * V_iᴴ := by
    ext r c
    have h := congr_fun₂ hrow r (i, c)
    simpa [V_i, Matrix.mul_apply] using h
  have hcol_i : K i = Q_i * Λ_thin * Rᴴ := by
    ext r c
    have h := congr_fun₂ hcol (i, r) c
    simpa [Q_i, Matrix.mul_apply] using h
  obtain ⟨hc1, hc2⟩ := coupled_svd_eq_of_factorization hU hR hrow_i hcol_i
  exact ⟨hrow_i, hcol_i, hc1, hc2⟩

/-- **Isometry spectral norm bound**: if `U : Matrix m p 𝕜` has orthonormal columns
(`Uᴴ * U = 1`), then `‖U‖ ≤ 1` and `‖Uᴴ‖ ≤ 1`. -/
theorem l2_opNorm_isometry_le_one {m p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {U : Matrix m p 𝕜} (hU : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 ∧ ‖Uᴴ‖ ≤ 1 := by
  have hsq : ‖U‖ ^ 2 ≤ 1 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hU]
    exact l2_opNorm_one_le
  have hle : ‖U‖ ≤ 1 := by nlinarith [norm_nonneg U]
  exact ⟨hle, by rwa [l2_opNorm_conjTranspose]⟩

/-- **Orthogonal projector spectral norm bound**: if `U : Matrix m p 𝕜` satisfies `Uᴴ * U = 1`,
then `‖U * Uᴴ‖ ≤ 1`. -/
theorem l2_opNorm_proj_le_one {m p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {U : Matrix m p 𝕜} (hU : Uᴴ * U = 1) :
    ‖U * Uᴴ‖ ≤ 1 := by
  obtain ⟨hU1, hU2⟩ := l2_opNorm_isometry_le_one hU
  exact (l2_opNorm_mul U Uᴴ).trans (by nlinarith [norm_nonneg U, norm_nonneg Uᴴ])

/-- **Complementary orthogonal projector spectral norm bound**: if `U : Matrix m p 𝕜` satisfies
`Uᴴ * U = 1`, then `‖1 - U * Uᴴ‖ ≤ 1`. -/
theorem l2_opNorm_one_sub_proj_le_one {m p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {U : Matrix m p 𝕜} (hU : Uᴴ * U = 1) :
    ‖(1 : Matrix m m 𝕜) - U * Uᴴ‖ ≤ 1 := by
  set P : Matrix m m 𝕜 := 1 - U * Uᴴ
  have hPherm : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hPidem : P * P = P := by
    calc (1 - U * Uᴴ) * (1 - U * Uᴴ)
        = 1 - U * Uᴴ - U * Uᴴ + U * (Uᴴ * U) * Uᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - U * Uᴴ := by
          rw [hU, Matrix.mul_one]
          abel
  have hgram : Pᴴ * P = P := by rw [hPherm.eq, hPidem]
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hgram]
  rcases eq_or_lt_of_le (norm_nonneg P) with h0 | hpos
  · linarith
  · have h1 : ‖P‖ = 1 := mul_right_cancel₀ hpos.ne' (hsq.trans (one_mul _).symm)
    exact h1.le

/-- **Exact two-sided subspace compression residual identity**: for any `K : Matrix m n 𝕜`,
`U_tilde : Matrix m p₁ 𝕜`, and `R_tilde : Matrix n p₂ 𝕜`,
`K - U_tilde * (U_tildeᴴ * K * R_tilde) * R_tildeᴴ = (1 - U_tilde * U_tildeᴴ) * K +
U_tilde * U_tildeᴴ * K * (1 - R_tilde * R_tildeᴴ)`. -/
theorem sub_twoSided_compress_eq {m n p₁ p₂ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p₁] [Fintype p₂]
    (K : Matrix m n 𝕜) (U_tilde : Matrix m p₁ 𝕜) (R_tilde : Matrix n p₂ 𝕜) :
    K - U_tilde * (U_tildeᴴ * K * R_tilde) * R_tildeᴴ =
      (1 - U_tilde * U_tildeᴴ) * K + U_tilde * U_tildeᴴ * K * (1 - R_tilde * R_tildeᴴ) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- **Two-sided orthonormal subspace compression spectral bound**: given isometric bases
`U_tildeᴴ * U_tilde = 1` and `R_tildeᴴ * R_tilde = 1`, the compression error of each block `K i`
is bounded by the sum of the stacked left and right projection residuals:
`‖K i - U_tilde * (U_tildeᴴ * K i * R_tilde) * R_tildeᴴ‖ ≤
‖(1 - U_tilde * U_tildeᴴ) * blockRowMat K‖ + ‖blockColMat K * (1 - R_tilde * R_tildeᴴ)‖`. -/
theorem l2_opNorm_sub_twoSided_compress_le {ι m n p₁ p₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂]
    (K : ι → Matrix m n 𝕜) {U_tilde : Matrix m p₁ 𝕜} (hU : U_tildeᴴ * U_tilde = 1)
    (R_tilde : Matrix n p₂ 𝕜) (i : ι) :
    ‖K i - U_tilde * (U_tildeᴴ * K i * R_tilde) * R_tildeᴴ‖ ≤
      ‖(1 - U_tilde * U_tildeᴴ) * blockRowMat K‖ +
        ‖blockColMat K * (1 - R_tilde * R_tildeᴴ)‖ := by
  rw [sub_twoSided_compress_eq]
  have h1 : ‖(1 - U_tilde * U_tildeᴴ) * K i‖ ≤ ‖(1 - U_tilde * U_tildeᴴ) * blockRowMat K‖ :=
    l2_opNorm_mul_le_l2_opNorm_mul_blockRowMat (1 - U_tilde * U_tildeᴴ) K i
  have h2 : ‖U_tilde * U_tildeᴴ * K i * (1 - R_tilde * R_tildeᴴ)‖ ≤
      ‖blockColMat K * (1 - R_tilde * R_tildeᴴ)‖ := by
    rw [Matrix.mul_assoc (U_tilde * U_tildeᴴ) (K i) (1 - R_tilde * R_tildeᴴ)]
    calc ‖U_tilde * U_tildeᴴ * (K i * (1 - R_tilde * R_tildeᴴ))‖
        ≤ ‖U_tilde * U_tildeᴴ‖ * ‖K i * (1 - R_tilde * R_tildeᴴ)‖ := l2_opNorm_mul _ _
      _ ≤ 1 * ‖K i * (1 - R_tilde * R_tildeᴴ)‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_proj_le_one hU) (norm_nonneg _)
      _ = ‖K i * (1 - R_tilde * R_tildeᴴ)‖ := one_mul _
      _ ≤ ‖blockColMat K * (1 - R_tilde * R_tildeᴴ)‖ :=
          l2_opNorm_mul_le_l2_opNorm_blockColMat_mul K (1 - R_tilde * R_tildeᴴ) i
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Spectral truncation bound under subspace annihilation**: if `A = U * (D_hi + D_lo) * Vᴴ`
with `Uᴴ * U = 1`, `Vᴴ * V = 1`, `‖D_lo‖ ≤ τ`, `U_tildeᴴ * U_tilde = 1`, and
`1 - U_tilde * U_tildeᴴ` annihilates `U * D_hi`, then `‖(1 - U_tilde * U_tildeᴴ) * A‖ ≤ τ`. -/
theorem l2_opNorm_one_sub_proj_mul_le_of_svd_split {m q r p₁ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] [Fintype p₁] [DecidableEq p₁]
    {A : Matrix m q 𝕜} {U : Matrix m m 𝕜} {V : Matrix q r 𝕜} {D_hi D_lo : Matrix m r 𝕜}
    {U_tilde : Matrix m p₁ 𝕜} {τ : ℝ}
    (hA : A = U * (D_hi + D_lo) * Vᴴ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hU_tilde : U_tildeᴴ * U_tilde = 1) (hann : (1 - U_tilde * U_tildeᴴ) * (U * D_hi) = 0)
    (hlo : ‖D_lo‖ ≤ τ) :
    ‖(1 - U_tilde * U_tildeᴴ) * A‖ ≤ τ := by
  have heq : (1 - U_tilde * U_tildeᴴ) * A = (1 - U_tilde * U_tildeᴴ) * U * D_lo * Vᴴ := by
    calc (1 - U_tilde * U_tildeᴴ) * A
        = (1 - U_tilde * U_tildeᴴ) * (U * D_hi * Vᴴ + U * D_lo * Vᴴ) := by
          rw [hA, Matrix.mul_add, Matrix.add_mul]
      _ = ((1 - U_tilde * U_tildeᴴ) * (U * D_hi)) * Vᴴ +
            (1 - U_tilde * U_tildeᴴ) * U * D_lo * Vᴴ := by
          rw [Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = (1 - U_tilde * U_tildeᴴ) * U * D_lo * Vᴴ := by rw [hann, Matrix.zero_mul, zero_add]
  rw [heq]
  have hP := l2_opNorm_one_sub_proj_le_one hU_tilde
  have hU1 := (l2_opNorm_isometry_le_one hU).1
  have hV1 := (l2_opNorm_isometry_le_one hV).2
  have hτ : 0 ≤ τ := (norm_nonneg D_lo).trans hlo
  calc ‖(1 - U_tilde * U_tildeᴴ) * U * D_lo * Vᴴ‖
      ≤ ‖(1 - U_tilde * U_tildeᴴ) * U * D_lo‖ * ‖Vᴴ‖ := l2_opNorm_mul _ _
    _ ≤ (‖(1 - U_tilde * U_tildeᴴ) * U‖ * ‖D_lo‖) * ‖Vᴴ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖1 - U_tilde * U_tildeᴴ‖ * ‖U‖) * ‖D_lo‖) * ‖Vᴴ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ((1 * 1) * τ) * 1 := by gcongr
    _ = τ := by ring

/-- **Intrinsic `truncSvdProj` left-truncation bound for `blockRowMat K`**: the complementary
spectral projector `1 - ((blockRowMat K)ᴴ).truncSvdProj τ` achieves
`‖(1 - ((blockRowMat K)ᴴ).truncSvdProj τ) * blockRowMat K‖ ≤ max τ 0`. -/
theorem l2_opNorm_one_sub_truncSvdProj_mul_blockRowMat_le {ι m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : ι → Matrix m n 𝕜) (τ : ℝ) :
    ‖(1 - ((blockRowMat K)ᴴ).truncSvdProj τ) * blockRowMat K‖ ≤ max τ 0 := by
  let B := (blockRowMat K)ᴴ
  have hB_herm : (B.truncSvdProj τ).IsHermitian := isHermitian_truncSvdProj B τ
  have hconj : ((1 - B.truncSvdProj τ) * blockRowMat K)ᴴ = B - B.truncSvdTol τ := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hB_herm.eq,
      Matrix.mul_sub, Matrix.mul_one, truncSvdTol_def]
  rw [← l2_opNorm_conjTranspose, hconj]
  exact l2_opNorm_sub_truncSvdTol_le B τ

/-- **Intrinsic `truncSvdProj` right-truncation bound for `blockColMat K`**:
`‖blockColMat K * (1 - (blockColMat K).truncSvdProj τ)‖ ≤ max τ 0`. -/
theorem l2_opNorm_blockColMat_mul_one_sub_truncSvdProj_le {ι m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    (K : ι → Matrix m n 𝕜) (τ : ℝ) :
    ‖blockColMat K * (1 - (blockColMat K).truncSvdProj τ)‖ ≤ max τ 0 := by
  have heq : blockColMat K * (1 - (blockColMat K).truncSvdProj τ) =
      blockColMat K - (blockColMat K).truncSvdTol τ := by
    rw [Matrix.mul_sub, Matrix.mul_one, truncSvdTol_def]
  rw [heq]
  exact l2_opNorm_sub_truncSvdTol_le (blockColMat K) τ

/-- **Left leading-slice truncation bound from `IsUnitaryFullSVD`**: if `A` admits a full
unitary SVD `(U, σ, V)` and `U_tilde` consists of the leading `k` columns of `U` such that every
discarded singular value `σ i` (`k ≤ i`) satisfies `σ i ≤ τ`, then
`‖(1 - U_tilde * U_tildeᴴ) * A‖ ≤ τ`. -/
theorem l2_opNorm_one_sub_proj_mul_blockRowMat_le_of_isUnitaryFullSVD {m q k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {A : Matrix (Fin m) (Fin q) 𝕜} {U : unitaryGroup (Fin m) 𝕜}
    {σ : Fin (min m q) → ℝ} {V : unitaryGroup (Fin q) 𝕜}
    (hSVD : IsUnitaryFullSVD A U σ V) (hk : k ≤ m) {τ : ℝ} (hτ : 0 ≤ τ)
    (htail : ∀ i : Fin (min m q), k ≤ (i : ℕ) → σ i ≤ τ) :
    let U_tilde : Matrix (Fin m) (Fin k) 𝕜 := (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id
      (Fin.castLE hk)
    ‖(1 - U_tilde * U_tildeᴴ) * A‖ ≤ τ := by
  dsimp only
  let U_tilde : Matrix (Fin m) (Fin k) 𝕜 :=
    (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE hk)
  let U_tail : Matrix (Fin m) (Fin (m - k)) 𝕜 :=
    (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id fun t : Fin (m - k) ↦ ⟨k + t.1, by omega⟩
  have hU_mem : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp U.2]
  have hV_mem : (V : Matrix (Fin q) (Fin q) 𝕜)ᴴ * (V : Matrix (Fin q) (Fin q) 𝕜) = 1 := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp V.2]
  have hU_tilde : U_tildeᴴ * U_tilde = 1 :=
    isUnitaryCols_iff.mp (isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup U.2 hk)
  have hP_proj : 1 - U_tilde * U_tildeᴴ = U_tail * U_tailᴴ := by
    have hsplit := submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup U.2 hk
    have hcomm :
        (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE hk) *
            ((U : Matrix (Fin m) (Fin m) 𝕜).submatrix id (Fin.castLE hk))ᴴ +
          (U : Matrix (Fin m) (Fin m) 𝕜).submatrix id
              (fun t : Fin (m - k) ↦ ⟨k + t.1, by omega⟩) *
            ((U : Matrix (Fin m) (Fin m) 𝕜).submatrix id
              (fun t : Fin (m - k) ↦ ⟨k + t.1, by omega⟩))ᴴ = 1 := hsplit
    rw [add_comm] at hcomm
    exact (eq_sub_of_add_eq hcomm).symm
  -- Step 1: Split `D = D_hi + D_lo` at singular index `k`.
  let σ_lo : Fin (min m q) → ℝ := fun i ↦ if k ≤ (i : ℕ) then σ i else 0
  let D_hi : Matrix (Fin m) (Fin q) 𝕜 :=
    rectDiagMatrix (fun i ↦ if (i : ℕ) < k then (σ i : 𝕜) else 0)
  let D_lo : Matrix (Fin m) (Fin q) 𝕜 :=
    rectDiagMatrix (fun i ↦ (σ_lo i : 𝕜))
  have hD_sum : D_hi + D_lo = rectDiagMatrix (fun i ↦ (σ i : 𝕜)) := by
    ext i j
    simp only [Matrix.add_apply, D_hi, D_lo, rectDiagMatrix_apply]
    split_ifs with h1 h2
    · simp [σ_lo, not_le.mpr h2]
    · simp [σ_lo, not_lt.mp h2]
    · simp
  have hA_split : A = (U : Matrix (Fin m) (Fin m) 𝕜) * (D_hi + D_lo) *
      (V : Matrix (Fin q) (Fin q) 𝕜)ᴴ := by
    rw [hD_sum]; exact hSVD.2.2
  -- Step 2: Show the complementary projector `1 - U_tilde * U_tildeᴴ` annihilates `U * D_hi`.
  have hann : (1 - U_tilde * U_tildeᴴ) * ((U : Matrix (Fin m) (Fin m) 𝕜) * D_hi) = 0 := by
    have hUtail : U_tailᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) =
        Matrix.of fun (t : Fin (m - k)) (j : Fin m) ↦
          if (j : ℕ) = k + t.1 then 1 else 0 := by
      ext t j
      have hprod := congr_fun₂ hU_mem ⟨k + t.1, by omega⟩ j
      simpa [U_tail, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
        Matrix.one_apply, Fin.ext_iff, eq_comm] using hprod
    have hzero_mid : U_tailᴴ * ((U : Matrix (Fin m) (Fin m) 𝕜) * D_hi) = 0 := by
      rw [← Matrix.mul_assoc, hUtail]
      ext t j
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨k + t.1, by omega⟩]
      · simp only [Matrix.of_apply, ↓reduceIte, one_mul, D_hi, rectDiagMatrix_apply]
        split_ifs with hij hlt
        · have : (⟨k + t.1, by omega⟩ : Fin (min m q)).1 < k := hlt
          omega
        · rfl
        · rfl
      · intro l _ hl
        have hne : (l : ℕ) ≠ k + t.1 := fun h ↦ hl (Fin.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hP_proj, Matrix.mul_assoc, hzero_mid, Matrix.mul_zero]
  -- Step 3: Bound the tail operator norm `‖D_lo‖ ≤ τ` via its diagonal Gram matrix.
  have hlo : ‖D_lo‖ ≤ τ := by
    have hD_gram : D_loᴴ * D_lo = diagonal (fun j : Fin q ↦
        if h : (j : ℕ) < min m q then ((σ_lo ⟨j, h⟩ ^ 2 : ℝ) : 𝕜) else 0) := by
      rw [conjTranspose_rectDiagMatrix_mul]
      congr 1; funext j
      split_ifs with h
      · simp only [RCLike.star_def, RCLike.conj_ofReal, ← sq, RCLike.ofReal_pow]
      · rfl
    have hsq : ‖D_lo‖ ^ 2 ≤ τ ^ 2 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, hD_gram, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (sq_nonneg τ)).mpr fun j ↦ ?_
      split_ifs with hj
      · rw [RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
        have hle : σ_lo ⟨j, hj⟩ ≤ τ := by
          dsimp [σ_lo]
          split_ifs with hjk
          · exact htail ⟨j, hj⟩ hjk
          · exact hτ
        have hnn : 0 ≤ σ_lo ⟨j, hj⟩ := by
          dsimp [σ_lo]; split_ifs
          · exact hSVD.1 ⟨j, hj⟩
          · exact le_rfl
        exact pow_le_pow_left₀ hnn hle 2
      · simp [sq_nonneg τ]
    exact (sq_le_sq₀ (norm_nonneg D_lo) hτ).mp hsq
  -- Step 4: Conclude from `l2_opNorm_one_sub_proj_mul_le_of_svd_split`.
  exact l2_opNorm_one_sub_proj_mul_le_of_svd_split hA_split hU_mem hV_mem hU_tilde hann hlo

/-- **Right leading-slice truncation bound from `IsUnitaryFullSVD`**: dual of
`l2_opNorm_one_sub_proj_mul_blockRowMat_le_of_isUnitaryFullSVD` for a matrix `B` with leading
`k` columns `R_tilde` of `V`. -/
theorem l2_opNorm_blockColMat_mul_one_sub_proj_le_of_isUnitaryFullSVD {p n k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {B : Matrix (Fin p) (Fin n) 𝕜} {U : unitaryGroup (Fin p) 𝕜}
    {σ : Fin (min p n) → ℝ} {V : unitaryGroup (Fin n) 𝕜}
    (hSVD : IsUnitaryFullSVD B U σ V) (hk : k ≤ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (htail : ∀ i : Fin (min p n), k ≤ (i : ℕ) → σ i ≤ τ) :
    let R_tilde : Matrix (Fin n) (Fin k) 𝕜 := (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id
      (Fin.castLE hk)
    ‖B * (1 - R_tilde * R_tildeᴴ)‖ ≤ τ := by
  dsimp only
  let R_tilde : Matrix (Fin n) (Fin k) 𝕜 :=
    (V : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Fin.castLE hk)
  have hconj : (B * (1 - R_tilde * R_tildeᴴ))ᴴ = (1 - R_tilde * R_tildeᴴ) * Bᴴ := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [← l2_opNorm_conjTranspose, hconj]
  let σ' : Fin (min n p) → ℝ := fun i ↦ σ (Fin.cast (min_comm n p) i)
  have hSVD' : IsUnitaryFullSVD Bᴴ V σ' U := by
    refine (isUnitaryFullSVD_def Bᴴ V σ' U).mpr ⟨fun i ↦ hSVD.1 _, fun a b hab ↦ hSVD.2.1 hab, ?_⟩
    have hdiag : (rectDiagMatrix (fun i ↦ (σ i : 𝕜)))ᴴ =
        rectDiagMatrix (fun i ↦ (σ' i : 𝕜)) := by
      rw [rectDiagMatrix_conjTranspose]
      congr 1; funext i
      simp [σ', RCLike.star_def, RCLike.conj_ofReal]
    calc Bᴴ = ((U : Matrix (Fin p) (Fin p) 𝕜) * rectDiagMatrix (fun i ↦ (σ i : 𝕜)) *
          (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᴴ := by rw [← hSVD.2.2]
      _ = (V : Matrix (Fin n) (Fin n) 𝕜) * (rectDiagMatrix (fun i ↦ (σ i : 𝕜)))ᴴ *
          (U : Matrix (Fin p) (Fin p) 𝕜)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) 𝕜) * rectDiagMatrix (fun i ↦ (σ' i : 𝕜)) *
          (U : Matrix (Fin p) (Fin p) 𝕜)ᴴ := by rw [hdiag]
  exact l2_opNorm_one_sub_proj_mul_blockRowMat_le_of_isUnitaryFullSVD hSVD' hk hτ
    fun i hi ↦ htail (Fin.cast (min_comm n p) i) (by simpa using hi)

/-- **Tolerance-truncated SVD spectral approximation bound** (`0 ≤ tol`): for
`K_hat := K_tilde.truncSvdTol tol`, `‖K_hat - K_tilde‖ ≤ tol`. -/
theorem l2_opNorm_truncSvdTol_sub_le {p₁ p₂ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype p₁] [Fintype p₂] [DecidableEq p₂]
    (K_tilde : Matrix p₁ p₂ 𝕜) {tol : ℝ} (htol : 0 ≤ tol) :
    ‖K_tilde.truncSvdTol tol - K_tilde‖ ≤ tol := by
  rw [← norm_neg, neg_sub]
  exact (l2_opNorm_sub_truncSvdTol_le K_tilde tol).trans (max_le le_rfl htol)

end CoupledSVDAndCompression

end PaperLib.Matrix
