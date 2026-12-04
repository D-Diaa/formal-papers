module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Optimization.Nonconvex.ObliqueManifold.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Normalized Trace, Diagonal Conditional Expectation, Normalized Schatten Norms, and All-Ones Matrix

Foundational matrix-algebra and functional-analysis APIs over fields `𝕜`, `RCLike` scalars,
ordered star-rings, and general semirings `R`, inside `namespace Matrix`:

1. **Normalized trace** (`Matrix.normalizedTraceR` and `Matrix.normalizedTraceRLinearMap`):
   `(Fintype.card n : 𝕜)⁻¹ * A.trace`, together with linearity, trace cyclicity, transpose and
   conjugate-transpose compatibility, diagonal evaluation, and invariance under diagonal projection.
2. **Conditional expectation onto the diagonal subalgebra** (reusing `PaperLib.Matrix.diagProj` from
   `PaperLib.Optimization.Nonconvex.ObliqueManifold.Basic`): idempotence
   (`Matrix.diagProj_idempotent`), trace preservation (`Matrix.trace_diagProj`), Hadamard
   representation (`Matrix.diagProj_eq_hadamard_one`), Hermitian and positive-semidefinite
   preservation (`Matrix.isHermitian_diagProj`, `Matrix.posSemidef_diagProj`), Frobenius orthogonal
   Pythagorean identity and contraction `‖diagProj A‖ ≤ ‖A‖` (`Matrix.frobenius_norm_diagProj_le`),
   and the linear endomorphism `Matrix.diagProjLinearMap`.
3. **Normalized Schatten `p`-norm** (`Matrix.normalizedSchattenNorm`, reusing
   `Matrix.schattenNorm` from `PaperLib.Analysis.Matrix.SchattenNorm`):
   `(Fintype.card n : ℝ) ^ (-(1 / p)) * Matrix.schattenNorm p A` with nonnegativity, zero,
   definiteness, scalar homogeneity, subadditivity, unit normalization, and operator-norm
   domination.
4. **All-ones matrix** (reusing `Matrix.allOnesMatrix` from
   `PaperLib.Analysis.EquiangularTightFrame.Basic`): outer-product representation
   (`Matrix.allOnesMatrix_eq_vecMulVec`), transpose and Hermitian symmetry, idempotent scaling
   `J * J = (card n) • J`, trace, and diagonal projection.
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Normalized Trace `Matrix.normalizedTraceR` -/

section NormalizedTrace

/-- The normalized trace `(Fintype.card n : 𝕜)⁻¹ * A.trace` of a square matrix `A : Matrix n n 𝕜`
over a field `𝕜`. -/
@[expose]
def normalizedTraceR {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A : Matrix n n 𝕜) : 𝕜 :=
  (Fintype.card n : 𝕜)⁻¹ * A.trace

/-- Definitional unfolding of `Matrix.normalizedTraceR`. -/
theorem normalizedTraceR_def {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A : Matrix n n 𝕜) :
    normalizedTraceR A = (Fintype.card n : 𝕜)⁻¹ * A.trace := rfl

/-- The normalized trace of the zero matrix is `0`. -/
@[simp]
theorem normalizedTraceR_zero (n 𝕜 : Type*) [Fintype n] [Field 𝕜] :
    normalizedTraceR (0 : Matrix n n 𝕜) = 0 := by
  rw [normalizedTraceR_def, trace_zero, mul_zero]

/-- The normalized trace of the identity matrix is `1` whenever `(Fintype.card n : 𝕜) ≠ 0`. -/
theorem normalizedTraceR_one_of_ne_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (hcard : (Fintype.card n : 𝕜) ≠ 0) :
    normalizedTraceR (1 : Matrix n n 𝕜) = 1 := by
  rw [normalizedTraceR_def, trace_one, inv_mul_cancel₀ hcard]

/-- Over a characteristic-zero field on a nonempty index type, the normalized trace of `1`
equals `1`. -/
@[simp]
theorem normalizedTraceR_one (n 𝕜 : Type*) [Fintype n] [DecidableEq n] [Nonempty n] [Field 𝕜]
    [CharZero 𝕜] :
    normalizedTraceR (1 : Matrix n n 𝕜) = 1 :=
  normalizedTraceR_one_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Additivity of `Matrix.normalizedTraceR`. -/
@[simp]
theorem normalizedTraceR_add {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A B : Matrix n n 𝕜) :
    normalizedTraceR (A + B) = normalizedTraceR A + normalizedTraceR B := by
  rw [normalizedTraceR_def, trace_add, mul_add, normalizedTraceR_def, normalizedTraceR_def]

/-- Subtraction compatibility of `Matrix.normalizedTraceR`. -/
@[simp]
theorem normalizedTraceR_sub {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A B : Matrix n n 𝕜) :
    normalizedTraceR (A - B) = normalizedTraceR A - normalizedTraceR B := by
  rw [normalizedTraceR_def, trace_sub, mul_sub, normalizedTraceR_def, normalizedTraceR_def]

/-- Negation compatibility of `Matrix.normalizedTraceR`. -/
@[simp]
theorem normalizedTraceR_neg {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A : Matrix n n 𝕜) :
    normalizedTraceR (-A) = -normalizedTraceR A := by
  rw [normalizedTraceR_def, trace_neg, mul_neg, normalizedTraceR_def]

/-- Scalar homogeneity of `Matrix.normalizedTraceR`. -/
@[simp]
theorem normalizedTraceR_smul {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (c : 𝕜) (A : Matrix n n 𝕜) :
    normalizedTraceR (c • A) = c * normalizedTraceR A := by
  rw [normalizedTraceR_def, trace_smul, smul_eq_mul, mul_left_comm, normalizedTraceR_def]

/-- Transposition invariance of `Matrix.normalizedTraceR`. -/
@[simp]
theorem normalizedTraceR_transpose {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A : Matrix n n 𝕜) :
    normalizedTraceR Aᵀ = normalizedTraceR A := by
  rw [normalizedTraceR_def, trace_transpose, normalizedTraceR_def]

/-- Conjugate-transpose compatibility of `Matrix.normalizedTraceR` over an `RCLike` scalar field. -/
@[simp]
theorem normalizedTraceR_conjTranspose {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (A : Matrix n n 𝕜) :
    normalizedTraceR Aᴴ = star (normalizedTraceR A) := by
  simp only [normalizedTraceR_def, trace_conjTranspose, RCLike.star_def, map_mul, map_inv₀,
    map_natCast]

/-- Cyclicity of `Matrix.normalizedTraceR` on square matrices. -/
theorem normalizedTraceR_mul_comm {n 𝕜 : Type*} [Fintype n] [Field 𝕜] (A B : Matrix n n 𝕜) :
    normalizedTraceR (A * B) = normalizedTraceR (B * A) := by
  rw [normalizedTraceR_def, trace_mul_comm, normalizedTraceR_def]

/-- Normalized trace of a diagonal matrix `Matrix.diagonal d`. -/
@[simp]
theorem normalizedTraceR_diagonal {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (d : n → 𝕜) :
    normalizedTraceR (Matrix.diagonal d) = (Fintype.card n : 𝕜)⁻¹ * ∑ i : n, d i := by
  rw [normalizedTraceR_def, trace_diagonal]

/-- Normalized trace as a `𝕜`-linear functional on `Matrix n n 𝕜`. -/
@[expose]
def normalizedTraceRLinearMap (n 𝕜 : Type*) [Fintype n] [Field 𝕜] : Matrix n n 𝕜 →ₗ[𝕜] 𝕜 where
  toFun := normalizedTraceR
  map_add' := normalizedTraceR_add
  map_smul' c A := by simp

/-- Evaluation of `Matrix.normalizedTraceRLinearMap`. -/
@[simp]
theorem normalizedTraceRLinearMap_apply (n 𝕜 : Type*) [Fintype n] [Field 𝕜] (A : Matrix n n 𝕜) :
    normalizedTraceRLinearMap n 𝕜 A = normalizedTraceR A := rfl

end NormalizedTrace

/-! ### 2. Conditional Expectation onto the Diagonal Subalgebra (`PaperLib.Matrix.diagProj`) -/

section DiagonalProjection

/-- Idempotence of the diagonal projection `PaperLib.Matrix.diagProj`. -/
theorem diagProj_idempotent {n R : Type*} [DecidableEq n] [Zero R] (A : Matrix n n R) :
    diagProj (diagProj A) = diagProj A :=
  diagProj_idem A

/-- The diagonal projection preserves the matrix trace. -/
@[simp]
theorem trace_diagProj {n R : Type*} [Fintype n] [DecidableEq n] [AddCommMonoid R]
    (A : Matrix n n R) :
    (diagProj A).trace = A.trace := by
  rw [diagProj_def, trace_diagonal]; rfl

/-- The diagonal projection preserves the normalized trace. -/
@[simp]
theorem normalizedTraceR_diagProj {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (A : Matrix n n 𝕜) :
    normalizedTraceR (diagProj A) = normalizedTraceR A := by
  rw [normalizedTraceR_def, trace_diagProj, normalizedTraceR_def]

/-- Representation of `PaperLib.Matrix.diagProj` as Hadamard multiplication by the identity
matrix `1`. -/
theorem diagProj_eq_hadamard_one {n R : Type*} [DecidableEq n] [MulZeroOneClass R]
    (A : Matrix n n R) :
    diagProj A = Matrix.hadamard 1 A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Conjugate-transpose commutes with `PaperLib.Matrix.diagProj`. -/
@[simp]
theorem conjTranspose_diagProj {n R : Type*} [DecidableEq n] [AddMonoid R] [StarAddMonoid R]
    (A : Matrix n n R) :
    (diagProj A)ᴴ = diagProj Aᴴ := by
  rw [diagProj_def, diagonal_conjTranspose, diagProj_def]; rfl

/-- The diagonal projection of a Hermitian matrix is Hermitian. -/
theorem isHermitian_diagProj {n R : Type*} [DecidableEq n] [AddMonoid R] [StarAddMonoid R]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    (diagProj A).IsHermitian := by
  rw [IsHermitian, conjTranspose_diagProj, hA.eq]

/-- The diagonal projection of a positive-semidefinite matrix is positive semidefinite. -/
theorem posSemidef_diagProj {n R : Type*} [DecidableEq n]
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A : Matrix n n R} (hA : A.PosSemidef) :
    (diagProj A).PosSemidef := by
  rw [diagProj_def]
  exact PosSemidef.diagonal fun _ ↦ hA.diag_nonneg

section Frobenius

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup 𝕜] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpow :
      ((∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
        ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hpow]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  norm_num

/-- Under the Frobenius norm, `‖diagProj A‖ ^ 2` equals the sum of squared norms of the diagonal
entries of `A`. -/
theorem frobenius_norm_diagProj_sq {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup 𝕜] (A : Matrix n n 𝕜) :
    ‖diagProj A‖ ^ 2 = ∑ i : n, ‖A i i‖ ^ 2 := by
  rw [diagProj_def, frobenius_norm_diagonal, PiLp.norm_eq_of_L2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rfl

/-- Pythagorean identity for the orthogonal decomposition `A = diagProj A + (A - diagProj A)` in
the Frobenius norm. -/
theorem frobenius_norm_diagProj_add_sub_sq {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup 𝕜] (A : Matrix n n 𝕜) :
    ‖diagProj A‖ ^ 2 + ‖A - diagProj A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hsub :
      ‖A - diagProj A‖ ^ 2 = ∑ i : n, ∑ j : n, (if i = j then (0 : ℝ) else ‖A i j‖ ^ 2) := by
    rw [frobenius_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [frobenius_norm_diagProj_sq, hsub, frobenius_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖ ^ 2) (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then (0 : ℝ) else ‖A i j‖ ^ 2)
    (Finset.mem_univ i)]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦
    ite_eq_right_iff.mpr fun hij ↦ ((Finset.mem_erase.mp hj).1 hij.symm).elim

/-- `PaperLib.Matrix.diagProj` is a contraction in the Frobenius norm: `‖diagProj A‖ ≤ ‖A‖`. -/
theorem frobenius_norm_diagProj_le {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup 𝕜] (A : Matrix n n 𝕜) :
    ‖diagProj A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [frobenius_norm_diagProj_add_sub_sq A, sq_nonneg ‖A - diagProj A‖]

end Frobenius

/-- The diagonal projection `PaperLib.Matrix.diagProj` as an `R`-linear endomorphism of
`Matrix n n R`. -/
@[expose]
def diagProjLinearMap (n R : Type*) [DecidableEq n] [Semiring R] :
    Matrix n n R →ₗ[R] Matrix n n R where
  toFun := diagProj
  map_add' := diagProj_add
  map_smul' := diagProj_smul

/-- Evaluation of `Matrix.diagProjLinearMap`. -/
@[simp]
theorem diagProjLinearMap_apply (n R : Type*) [DecidableEq n] [Semiring R] (A : Matrix n n R) :
    diagProjLinearMap n R A = diagProj A := rfl

end DiagonalProjection

/-! ### 3. Normalized Schatten `p`-Norm `Matrix.normalizedSchattenNorm` -/

section NormalizedSchatten

/-- The column-normalized Schatten `p`-quasinorm
`(Fintype.card n : ℝ) ^ (-(1 / p)) * Matrix.schattenNorm p A` of `A : Matrix m n 𝕜`,
which coincides with the symmetric normalized Schatten `p`-quasinorm on square matrices. -/
@[expose]
noncomputable def normalizedSchattenNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (p : ℝ) (A : Matrix m n 𝕜) : ℝ :=
  (Fintype.card n : ℝ) ^ (-(1 / p)) * schattenNorm p A

/-- Definitional unfolding of `Matrix.normalizedSchattenNorm`. -/
theorem normalizedSchattenNorm_def {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (p : ℝ) (A : Matrix m n 𝕜) :
    normalizedSchattenNorm p A = (Fintype.card n : ℝ) ^ (-(1 / p)) * schattenNorm p A := rfl

/-- The normalized Schatten `p`-quasinorm is nonnegative for every exponent `p : ℝ`. -/
theorem normalizedSchattenNorm_nonneg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (p : ℝ) (A : Matrix m n 𝕜) :
    0 ≤ normalizedSchattenNorm p A := by
  rw [normalizedSchattenNorm_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (schattenNorm_nonneg p A)

/-- The normalized Schatten `p`-quasinorm of `0` vanishes for `0 < p`. -/
@[simp]
theorem normalizedSchattenNorm_zero {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) :
    normalizedSchattenNorm p (0 : Matrix m n 𝕜) = 0 := by
  rw [normalizedSchattenNorm_def, schattenNorm_zero hp, mul_zero]

/-- On a nonempty column index type with `0 < p`, `normalizedSchattenNorm p A = 0 ↔ A = 0`. -/
theorem normalizedSchattenNorm_eq_zero_iff {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {p : ℝ} (hp : 0 < p) {A : Matrix m n 𝕜} :
    normalizedSchattenNorm p A = 0 ↔ A = 0 := by
  rw [normalizedSchattenNorm_def, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _).ne',
    schattenNorm_eq_zero_iff hp]

/-- Absolute homogeneity of `Matrix.normalizedSchattenNorm` for `0 < p`. -/
@[simp]
theorem normalizedSchattenNorm_smul {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) (c : 𝕜) (A : Matrix m n 𝕜) :
    normalizedSchattenNorm p (c • A) = ‖c‖ * normalizedSchattenNorm p A := by
  rw [normalizedSchattenNorm_def, schattenNorm_smul hp, normalizedSchattenNorm_def]
  ring

/-- Conjugate-transpose invariance of `Matrix.normalizedSchattenNorm` on square matrices. -/
@[simp]
theorem normalizedSchattenNorm_conjTranspose {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    normalizedSchattenNorm p Aᴴ = normalizedSchattenNorm p A := by
  rw [normalizedSchattenNorm_def, schattenNorm_conjTranspose hp, normalizedSchattenNorm_def]

/-- Subadditivity of `Matrix.normalizedSchattenNorm` for `1 ≤ p`. -/
theorem normalizedSchattenNorm_add_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n 𝕜) :
    normalizedSchattenNorm p (A + B) ≤ normalizedSchattenNorm p A + normalizedSchattenNorm p B := by
  rw [normalizedSchattenNorm_def, normalizedSchattenNorm_def, normalizedSchattenNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (schattenNorm_add_le hp A B)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

open scoped ComplexOrder MatrixOrder in
/-- On a nonempty index type, the normalized Schatten `p`-quasinorm of `1 : Matrix n n 𝕜` is `1`. -/
@[simp]
theorem normalizedSchattenNorm_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] (p : ℝ) :
    normalizedSchattenNorm p (1 : Matrix n n 𝕜) = 1 := by
  have h1 : (1 : Matrix n n 𝕜).PosSemidef := PosSemidef.one
  rw [normalizedSchattenNorm_def, schattenNorm_eq_re_trace_rpow, abs_of_posSemidef h1,
    CFC.one_rpow, trace_one, RCLike.natCast_re,
    ← Real.rpow_add (Nat.cast_pos.mpr Fintype.card_pos), neg_add_cancel, Real.rpow_zero]

open scoped Matrix.Norms.L2Operator in
/-- For `0 < p`, the normalized Schatten `p`-norm is dominated by the Euclidean operator norm. -/
theorem normalizedSchattenNorm_le_l2_opNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    normalizedSchattenNorm p A ≤ ‖A‖ := by
  rw [normalizedSchattenNorm_def]
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · have hneg : -(1 / p) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hp)
    rw [h0, Nat.cast_zero, Real.zero_rpow hneg.ne, zero_mul]
    exact norm_nonneg A
  · have hc_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hpos
    calc
      (Fintype.card n : ℝ) ^ (-(1 / p)) * schattenNorm p A
        ≤ (Fintype.card n : ℝ) ^ (-(1 / p)) * ((Fintype.card n : ℝ) ^ (1 / p) * ‖A‖) :=
          mul_le_mul_of_nonneg_left (schattenNorm_le_card_rpow_mul_l2_opNorm hp A)
            (Real.rpow_nonneg hc_pos.le _)
      _ = ((Fintype.card n : ℝ) ^ (-(1 / p)) * (Fintype.card n : ℝ) ^ (1 / p)) * ‖A‖ := by ring
      _ = ‖A‖ := by
          rw [← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero, one_mul]

end NormalizedSchatten

/-! ### 4. All-Ones Matrix `Matrix.allOnesMatrix` -/

section AllOnesMatrix

/-- Outer-product representation `allOnesMatrix m n = vecMulVec 1 1`. -/
theorem allOnesMatrix_eq_vecMulVec (m n R : Type*) [MulOneClass R] :
    (allOnesMatrix m n : Matrix m n R) =
      Matrix.vecMulVec (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R)) := by
  ext i j; simp [vecMulVec_apply]

/-- Transposition of `Matrix.allOnesMatrix`. -/
@[simp]
theorem allOnesMatrix_transpose (m n R : Type*) [One R] :
    (allOnesMatrix m n : Matrix m n R)ᵀ = allOnesMatrix n m := by
  ext i j; rfl

/-- Symmetry / Hermitian property of the square all-ones matrix `allOnesMatrix n n`. -/
theorem allOnesMatrix_isHermitian (n R : Type*) [MulOneClass R] [StarMul R] :
    (allOnesMatrix n n : Matrix n n R).IsHermitian := by
  ext i j; simp

/-- Multiplication identity
`allOnesMatrix n n * allOnesMatrix n n = (Fintype.card n : R) • allOnesMatrix n n`. -/
theorem allOnesMatrix_mul_allOnesMatrix (n R : Type*) [Fintype n] [NonAssocSemiring R] :
    (allOnesMatrix n n : Matrix n n R) * allOnesMatrix n n =
      (Fintype.card n : R) • (allOnesMatrix n n : Matrix n n R) := by
  ext i j; simp [Matrix.mul_apply]

/-- Trace of the square all-ones matrix `allOnesMatrix n n`. -/
@[simp]
theorem trace_allOnesMatrix (n R : Type*) [Fintype n] [AddCommMonoidWithOne R] :
    (allOnesMatrix n n : Matrix n n R).trace = Fintype.card n := by
  simp [Matrix.trace]

/-- Diagonal projection of the square all-ones matrix `allOnesMatrix n n` is `1`. -/
@[simp]
theorem diagProj_allOnesMatrix (n R : Type*) [DecidableEq n] [Zero R] [One R] :
    diagProj (allOnesMatrix n n : Matrix n n R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Normalized trace of `allOnesMatrix n n` over a nonempty characteristic-zero field is `1`. -/
@[simp]
theorem normalizedTraceR_allOnesMatrix (n 𝕜 : Type*) [Fintype n] [Nonempty n] [Field 𝕜]
    [CharZero 𝕜] :
    normalizedTraceR (allOnesMatrix n n : Matrix n n 𝕜) = 1 := by
  rw [normalizedTraceR_def, trace_allOnesMatrix,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end AllOnesMatrix

end Matrix
