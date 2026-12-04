module

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Stabilized Saddle-Point Systems, Variational Lagrangians, and Matrix Bandwidth

Reusable Layer 3 numerical linear algebra and variational infrastructure for stabilized
$2 \times 2$ saddle-point problems, generalized inf–sup Rayleigh quotients, abstract
modified Lagrangians, and banded matrices:

1. **Stabilized $2 \times 2$ saddle-point matrix and Schur complement
   (`Matrix.stabilizedSaddleMatrix`, `Matrix.stabilizedSchur`)**: block symmetry,
   matrix-vector evaluation, block LDU factorization over any commutative ring when `A`
   is invertible, determinant and unit equivalences, positive-semidefiniteness of the
   stabilized Schur complement `B * A⁻¹ * Bᵀ + S`, the exact positive-definiteness
   criterion `(stabilizedSchur A B S).PosDef ↔ ∀ q, Bᵀ *ᵥ q = 0 → S *ᵥ q = 0 → q = 0`,
   nonsingularity and unique solvability without requiring `B.HasFullRowRank`, and recovery
   of the unstabilized (`S = 0`) and full-row-rank regimes.
2. **Generalized inf–sup Rayleigh-quotient monotonicity**: monotonicity of quadratic-form
   inf–sup lower bounds under Loewner-ordered mass/stabilization matrices `M ≤ M + S`,
   generalized Rayleigh quotient identity for generalized eigenpairs `K *ᵥ q = μ • (M *ᵥ q)`,
   and eigenvalue lower bounds for stabilized Schur complements.
3. **Abstract variational stabilized Lagrangian (`SaddlePoint.stabilizedLagrangian`)**:
   exact algebraic variation identities in the primal and dual variables over real vector
   spaces, global saddle-point equivalence with the stabilized variational equations under
   symmetry and positive semidefiniteness, and uniqueness under primal positive definiteness
   and trivial joint kernel.
4. **Matrix bandwidth theory (`Matrix.HasBandwidth`)**: definitional and contrapositive
   characterizations, monotonicity in bandwidth, closure under `0`, `1`, `diagonal`, `+`,
   `-`, scalar multiplication, transpose, and finite sums, and local-support rank-1 outer
   product (`Matrix.vecMulVec`) bandwidth bounds for assembled stabilization matrices.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` stabilized nonsingular system
   where `¬ B.HasFullRowRank`, concrete `Fin 2` singular sharpness counterexample where
   `ker Bᵀ ∩ ker S ≠ {0}`, concrete `Fin 4` bandwidth `2` vs `1` sharpness witness, and
   concrete variational saddle-point witness.

## Main declarations

- Stabilized $2 \times 2$ saddle-point systems: `Matrix.stabilizedSaddleMatrix`,
  `Matrix.stabilizedSaddleMatrix_def`, `Matrix.stabilizedSaddleMatrix_transpose`,
  `Matrix.isSymm_stabilizedSaddleMatrix`, `Matrix.stabilizedSaddleMatrix_mulVec_sumElim`,
  `Matrix.stabilizedSchur`, `Matrix.stabilizedSchur_def`,
  `Matrix.stabilizedSchur_zero_right`, `Matrix.isSymm_stabilizedSchur`,
  `Matrix.dotProduct_stabilizedSchur_mulVec`, `Matrix.stabilizedSaddleMatrix_eq_ldu`,
  `Matrix.det_stabilizedSaddleMatrix`, `Matrix.isUnit_stabilizedSaddleMatrix_iff`,
  `Matrix.PosDef.posSemidef_stabilizedSchur`, `Matrix.PosDef.posDef_stabilizedSchur_iff`,
  `Matrix.isUnit_stabilizedSaddleMatrix_of_posDef`,
  `Matrix.existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef`,
  `Matrix.PosDef.posDef_stabilizedSchur_of_hasFullRowRank`,
  `Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank`,
  `Matrix.PosDef.posDef_stabilizedSchur_zero_iff`,
  `Matrix.isUnit_stabilizedSaddleMatrix_zero_iff`.
- Generalized inf–sup Rayleigh-quotient monotonicity:
  `Matrix.sq_mul_dotProduct_le_of_quadForm_le`, `Matrix.PosSemidef.dotProduct_mulVec_le_add`,
  `Matrix.sq_mul_dotProduct_le_stabilizedSchur_of_strengthened`,
  `Matrix.generalizedEigenvalue_eq_rayleighQuotient`,
  `Matrix.sq_le_generalizedEigenvalue_of_infsup`,
  `Matrix.sq_le_generalizedEigenvalue_stabilizedSchur_of_strengthened`,
  `Matrix.sq_le_generalizedEigenvalue_strengthened_stabilizedSchur`.
- Abstract variational stabilized Lagrangian: `SaddlePoint.stabilizedLagrangian`,
  `SaddlePoint.stabilizedLagrangian_def`, `SaddlePoint.stabilizedLagrangian_add_smul_left`,
  `SaddlePoint.stabilizedLagrangian_add_smul_right`,
  `SaddlePoint.bilinForm_diag_eq_zero_iff_forall_eq_zero`,
  `SaddlePoint.isSaddlePoint_stabilizedLagrangian_iff`,
  `SaddlePoint.stabilizedVariational_unique`,
  `SaddlePoint.isSaddlePoint_stabilizedLagrangian_unique`.
- Matrix bandwidth theory: `Matrix.HasBandwidth`, `Matrix.hasBandwidth_def`,
  `Matrix.hasBandwidth_iff`, `Matrix.HasBandwidth.apply_eq_zero`,
  `Matrix.HasBandwidth.natAbs_sub_le_of_ne_zero`, `Matrix.HasBandwidth.mono`,
  `Matrix.hasBandwidth_zero`, `Matrix.hasBandwidth_diagonal`, `Matrix.hasBandwidth_one`,
  `Matrix.HasBandwidth.add`, `Matrix.HasBandwidth.neg`, `Matrix.HasBandwidth.sub`,
  `Matrix.HasBandwidth.smul`, `Matrix.HasBandwidth.transpose`,
  `Matrix.hasBandwidth_transpose_iff`, `Matrix.hasBandwidth_sum`,
  `Matrix.hasBandwidth_vecMulVec_of_support_Icc`,
  `Matrix.hasBandwidth_sum_smul_vecMulVec_of_support_Icc`,
  `Matrix.posSemidef_sum_smul_vecMulVec`.
- Witnesses: `Matrix.exists_posDef_stabilizedSchur_not_hasFullRowRank_fin_two`,
  `Matrix.exists_not_isUnit_stabilizedSaddleMatrix_fin_two`,
  `Matrix.exists_hasBandwidth_two_not_one_fin_four`,
  `SaddlePoint.exists_stabilizedLagrangian_saddle_witness`.
-/

public section

namespace Matrix

/-! ### 1. Stabilized 2×2 Saddle-Point Matrix and Schur Complement -/

section StabilizedSaddleBasic

variable {n m R : Type*}

/-- Stabilized symmetric-form $2 \times 2$ saddle-point matrix `[[A, Bᵀ], [B, -S]]`. -/
def stabilizedSaddleMatrix [Neg R] (A : Matrix n n R) (B : Matrix m n R) (S : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  fromBlocks A Bᵀ B (-S)

/-- Definitional unfolding of `Matrix.stabilizedSaddleMatrix`. -/
theorem stabilizedSaddleMatrix_def [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (S : Matrix m m R) :
    stabilizedSaddleMatrix A B S = fromBlocks A Bᵀ B (-S) := by rfl

@[simp, grind =] theorem stabilizedSaddleMatrix_apply₁₁ [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (S : Matrix m m R) (i j : n) :
    stabilizedSaddleMatrix A B S (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp, grind =] theorem stabilizedSaddleMatrix_apply₁₂ [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (S : Matrix m m R) (i : n) (j : m) :
    stabilizedSaddleMatrix A B S (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =] theorem stabilizedSaddleMatrix_apply₂₁ [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (S : Matrix m m R) (i : m) (j : n) :
    stabilizedSaddleMatrix A B S (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem stabilizedSaddleMatrix_apply₂₂ [Neg R] (A : Matrix n n R)
    (B : Matrix m n R) (S : Matrix m m R) (i j : m) :
    stabilizedSaddleMatrix A B S (Sum.inr i) (Sum.inr j) = -S i j := by rfl

/-- The transpose of `stabilizedSaddleMatrix A B S` is `stabilizedSaddleMatrix Aᵀ B Sᵀ`. -/
theorem stabilizedSaddleMatrix_transpose [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (S : Matrix m m R) :
    (stabilizedSaddleMatrix A B S)ᵀ = stabilizedSaddleMatrix Aᵀ B Sᵀ := by
  ext (i | i) (j | j) <;> rfl

/-- If `A` and `S` are symmetric, then `stabilizedSaddleMatrix A B S` is symmetric. -/
theorem isSymm_stabilizedSaddleMatrix [Neg R] {A : Matrix n n R} {S : Matrix m m R}
    (hA : A.IsSymm) (hS : S.IsSymm) (B : Matrix m n R) :
    (stabilizedSaddleMatrix A B S).IsSymm := by
  rw [Matrix.IsSymm, stabilizedSaddleMatrix_transpose, hA.eq, hS.eq]

/-- Block matrix-vector multiplication for `stabilizedSaddleMatrix A B S`. -/
theorem stabilizedSaddleMatrix_mulVec_sumElim [Fintype n] [Fintype m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (S : Matrix m m R) (u : n → R) (p : m → R) :
    stabilizedSaddleMatrix A B S *ᵥ Sum.elim u p =
      Sum.elim (A *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u - S *ᵥ p) := by
  rw [stabilizedSaddleMatrix_def, fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

end StabilizedSaddleBasic

section StabilizedSchurRing

variable {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Stabilized Schur complement `B * A⁻¹ * Bᵀ + S` associated with
`stabilizedSaddleMatrix A B S`. -/
noncomputable def stabilizedSchur (A : Matrix n n R) (B : Matrix m n R) (S : Matrix m m R) :
    Matrix m m R :=
  B * A⁻¹ * Bᵀ + S

/-- Definitional unfolding of `Matrix.stabilizedSchur`. -/
theorem stabilizedSchur_def (A : Matrix n n R) (B : Matrix m n R) (S : Matrix m m R) :
    stabilizedSchur A B S = B * A⁻¹ * Bᵀ + S := by rfl

/-- When `S = 0`, `stabilizedSchur A B 0` agrees with the unstabilized Schur complement
`schurComplement1 A B`. -/
@[simp]
theorem stabilizedSchur_zero_right (A : Matrix n n R) (B : Matrix m n R) :
    stabilizedSchur A B 0 = schurComplement1 A B := by
  rw [stabilizedSchur_def, schurComplement1_def, add_zero]

/-- If `A` and `S` are symmetric, then `stabilizedSchur A B S` is symmetric. -/
theorem isSymm_stabilizedSchur {A : Matrix n n R} {S : Matrix m m R}
    (hA : A.IsSymm) (hS : S.IsSymm) (B : Matrix m n R) :
    (stabilizedSchur A B S).IsSymm := by
  rw [Matrix.IsSymm, stabilizedSchur_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hA.eq, hS.eq, Matrix.mul_assoc]

/-- Quadratic-form decomposition of `stabilizedSchur A B S`. -/
theorem dotProduct_stabilizedSchur_mulVec [Fintype m] (A : Matrix n n R) (B : Matrix m n R)
    (S : Matrix m m R) (q : m → R) :
    q ⬝ᵥ stabilizedSchur A B S *ᵥ q =
      (Bᵀ *ᵥ q) ⬝ᵥ A⁻¹ *ᵥ (Bᵀ *ᵥ q) + q ⬝ᵥ S *ᵥ q := by
  rw [stabilizedSchur_def, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, mulVec_transpose]

/-- Block LDU factorization of `stabilizedSaddleMatrix A B S` over a commutative ring whenever
`A` is invertible. -/
theorem stabilizedSaddleMatrix_eq_ldu [Fintype m] [DecidableEq m] {A : Matrix n n R}
    (B : Matrix m n R) (S : Matrix m m R) (hA : IsUnit A) :
    stabilizedSaddleMatrix A B S =
      fromBlocks 1 0 (B * A⁻¹) 1 *
      fromBlocks A 0 0 (-stabilizedSchur A B S) *
      fromBlocks 1 (A⁻¹ * Bᵀ) 0 1 := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  rw [stabilizedSaddleMatrix_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_assoc]
  rw [fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hA_mul, Matrix.one_mul]
  · rw [hA_inv, Matrix.mul_one]
  · rw [← Matrix.mul_assoc A⁻¹ A, hA_inv, Matrix.one_mul, stabilizedSchur_def, neg_add,
      ← Matrix.mul_assoc, add_neg_cancel_left]

/-- Determinant formula for `stabilizedSaddleMatrix A B S` when `A` is invertible. -/
theorem det_stabilizedSaddleMatrix [Fintype m] [DecidableEq m] {A : Matrix n n R}
    (B : Matrix m n R) (S : Matrix m m R) (hA : IsUnit A) :
    (stabilizedSaddleMatrix A B S).det = A.det * (-stabilizedSchur A B S).det := by
  rw [stabilizedSaddleMatrix_eq_ldu B S hA, Matrix.det_mul, Matrix.det_mul,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one]

/-- When `A` is invertible, `stabilizedSaddleMatrix A B S` is invertible if and only if
`stabilizedSchur A B S` is invertible. -/
theorem isUnit_stabilizedSaddleMatrix_iff [Fintype m] [DecidableEq m] {A : Matrix n n R}
    (B : Matrix m n R) (S : Matrix m m R) (hA : IsUnit A) :
    IsUnit (stabilizedSaddleMatrix A B S) ↔ IsUnit (stabilizedSchur A B S) := by
  rw [stabilizedSaddleMatrix_eq_ldu B S hA]
  have hL : IsUnit (fromBlocks (1 : Matrix n n R) 0 (B * A⁻¹) (1 : Matrix m m R)) :=
    isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hU : IsUnit (fromBlocks (1 : Matrix n n R) (A⁻¹ * Bᵀ) 0 (1 : Matrix m m R)) :=
    isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have hneg : IsUnit (-stabilizedSchur A B S) ↔ IsUnit (stabilizedSchur A B S) :=
    ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsUnit.neg⟩
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hL, hU, true_and, and_true, isUnit_fromBlocks_zero₁₂, hA, hneg]

end StabilizedSchurRing

section StabilizedSchurReal

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Over `ℝ`, if `A` is positive definite and `S` is positive semidefinite, then
`stabilizedSchur A B S` is positive semidefinite. -/
theorem PosDef.posSemidef_stabilizedSchur [Finite m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {S : Matrix m m ℝ} (hA : A.PosDef) (hS : S.PosSemidef) :
    (stabilizedSchur A B S).PosSemidef := by
  have := Fintype.ofFinite m
  have hB : (B * A⁻¹ * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.inv.posSemidef.mul_mul_conjTranspose_same B
  rw [stabilizedSchur_def]
  exact hB.add hS

/-- **Exact positive-definiteness criterion for stabilized Schur complements**: over `ℝ`,
when `A` is positive definite and `S` is positive semidefinite, `B * A⁻¹ * Bᵀ + S` is
positive definite if and only if `ker Bᵀ ∩ ker S = {0}`. -/
theorem PosDef.posDef_stabilizedSchur_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    {S : Matrix m m ℝ} (hA : A.PosDef) (hS : S.PosSemidef) :
    (stabilizedSchur A B S).PosDef ↔ ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → S *ᵥ q = 0 → q = 0 := by
  refine ⟨fun hPos q hBq hSq ↦ ?_, fun hker ↦ ?_⟩
  · have hzero : stabilizedSchur A B S *ᵥ q = 0 := by
      rw [stabilizedSchur_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hBq,
        mulVec_zero, mulVec_zero, hSq, add_zero]
    exact hPos.mulVec_injective (by simpa only [mulVec_zero] using hzero)
  · have hPSD : (stabilizedSchur A B S).PosSemidef := hA.posSemidef_stabilizedSchur hS
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian, fun q hq ↦ ?_⟩
    have h1 : 0 ≤ (Bᵀ *ᵥ q) ⬝ᵥ A⁻¹ *ᵥ (Bᵀ *ᵥ q) := by
      simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ q)
    have h2 : 0 ≤ q ⬝ᵥ S *ᵥ q := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg q
    have hsum : star q ⬝ᵥ stabilizedSchur A B S *ᵥ q =
        (Bᵀ *ᵥ q) ⬝ᵥ A⁻¹ *ᵥ (Bᵀ *ᵥ q) + q ⬝ᵥ S *ᵥ q := by
      simpa only [star_trivial] using dotProduct_stabilizedSchur_mulVec A B S q
    rw [hsum]
    refine lt_of_le_of_ne (add_nonneg h1 h2) (fun heq ↦ hq ?_)
    have h10 : (Bᵀ *ᵥ q) ⬝ᵥ A⁻¹ *ᵥ (Bᵀ *ᵥ q) = 0 := by linarith
    have h20 : q ⬝ᵥ S *ᵥ q = 0 := by linarith
    have hBq : Bᵀ *ᵥ q = 0 := by
      by_contra hne
      have hlt : 0 < (Bᵀ *ᵥ q) ⬝ᵥ A⁻¹ *ᵥ (Bᵀ *ᵥ q) := by
        simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hne
      linarith
    have hSq : S *ᵥ q = 0 :=
      hS.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h20)
    exact hker q hBq hSq

/-- Over `ℝ`, if `A` is positive definite, `S` is positive semidefinite, and
`ker Bᵀ ∩ ker S = {0}`, then `stabilizedSaddleMatrix A B S` is invertible (without requiring
`B` to have full row rank). -/
theorem isUnit_stabilizedSaddleMatrix_of_posDef [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hS : S.PosSemidef)
    (hker : ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → S *ᵥ q = 0 → q = 0) :
    IsUnit (stabilizedSaddleMatrix A B S) :=
  (isUnit_stabilizedSaddleMatrix_iff B S hA.isUnit).mpr
    ((hA.posDef_stabilizedSchur_iff hS).mpr hker).isUnit

/-- Special case: when `B` has full row rank, `stabilizedSchur A B S` is positive definite
for every positive-semidefinite stabilization `S`. -/
theorem PosDef.posDef_stabilizedSchur_of_hasFullRowRank [Finite m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hS : S.PosSemidef) (hB : B.HasFullRowRank) :
    (stabilizedSchur A B S).PosDef := by
  have := Fintype.ofFinite m
  exact (hA.posDef_stabilizedSchur_iff hS).mpr fun _ hBq _ ↦
    hB.transpose_mulVec_eq_zero_iff.mp hBq

/-- Special case: when `B` has full row rank, `stabilizedSaddleMatrix A B S` is invertible
for every positive-semidefinite stabilization `S`. -/
theorem isUnit_stabilizedSaddleMatrix_of_hasFullRowRank [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hS : S.PosSemidef) (hB : B.HasFullRowRank) :
    IsUnit (stabilizedSaddleMatrix A B S) :=
  (isUnit_stabilizedSaddleMatrix_iff B S hA.isUnit).mpr
    (hA.posDef_stabilizedSchur_of_hasFullRowRank hS hB).isUnit

/-- Unstabilized special case (`S = 0`): `stabilizedSchur A B 0` is positive definite if and
only if `B` has full row rank. -/
theorem PosDef.posDef_stabilizedSchur_zero_iff [Finite m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hA : A.PosDef) :
    (stabilizedSchur A B 0).PosDef ↔ B.HasFullRowRank := by
  have := Fintype.ofFinite m
  rw [hA.posDef_stabilizedSchur_iff PosSemidef.zero,
    hasFullRowRank_iff_transpose_mulVec_injective]
  refine ⟨fun h y₁ y₂ hy ↦ ?_, fun hinj q hBq _ ↦ ?_⟩
  · have hsub : Bᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
    exact sub_eq_zero.mp (h (y₁ - y₂) hsub (zero_mulVec _))
  · exact hinj (by simpa only [mulVec_zero] using hBq)

/-- Unstabilized special case (`S = 0`): when `A` is positive definite,
`stabilizedSaddleMatrix A B 0` is invertible if and only if `B` has full row rank. -/
theorem isUnit_stabilizedSaddleMatrix_zero_iff [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hA : A.PosDef) :
    IsUnit (stabilizedSaddleMatrix A B 0) ↔ B.HasFullRowRank := by
  rw [isUnit_stabilizedSaddleMatrix_iff B 0 hA.isUnit,
    ← (hA.posSemidef_stabilizedSchur PosSemidef.zero).posDef_iff_isUnit,
    hA.posDef_stabilizedSchur_zero_iff]

end StabilizedSchurReal

/-- Over `ℝ`, a stabilized saddle-point linear system has a unique solution whenever `A` is
positive definite, `S` is positive semidefinite, and `ker Bᵀ ∩ ker S = {0}`. -/
theorem existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef {n m : Type*} [Fintype n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {S : Matrix m m ℝ}
    (hA : A.PosDef) (hS : S.PosSemidef)
    (hker : ∀ q : m → ℝ, Bᵀ *ᵥ q = 0 → S *ᵥ q = 0 → q = 0)
    (f : n → ℝ) (g : m → ℝ) :
    ∃! x : n ⊕ m → ℝ, stabilizedSaddleMatrix A B S *ᵥ x = Sum.elim f g := by
  classical
  obtain ⟨M, hM⟩ := isUnit_stabilizedSaddleMatrix_of_posDef hA hS hker
  refine ⟨(↑M⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ Sum.elim f g, ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [← hM, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hx, ← hM, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-! ### 2. Generalized Inf–Sup Rayleigh-Quotient Monotonicity -/

section GeneralizedInfSup

variable {m : Type*} [Fintype m]

/-- Monotonicity of quadratic-form inf–sup lower bounds: if `M₁ ≤ M₂` in the quadratic-form
sense and `β ^ 2 * (q ⬝ᵥ M₂ *ᵥ q) ≤ q ⬝ᵥ K *ᵥ q`, then
`β ^ 2 * (q ⬝ᵥ M₁ *ᵥ q) ≤ q ⬝ᵥ K *ᵥ q`. -/
theorem sq_mul_dotProduct_le_of_quadForm_le {M₁ M₂ K : Matrix m m ℝ} {β : ℝ}
    (hM : ∀ q : m → ℝ, q ⬝ᵥ M₁ *ᵥ q ≤ q ⬝ᵥ M₂ *ᵥ q)
    (hβ : ∀ q : m → ℝ, β ^ 2 * (q ⬝ᵥ M₂ *ᵥ q) ≤ q ⬝ᵥ K *ᵥ q) (q : m → ℝ) :
    β ^ 2 * (q ⬝ᵥ M₁ *ᵥ q) ≤ q ⬝ᵥ K *ᵥ q :=
  le_trans (mul_le_mul_of_nonneg_left (hM q) (sq_nonneg β)) (hβ q)

/-- Adding a positive-semidefinite matrix `S` increases the quadratic form of `M`. -/
theorem PosSemidef.dotProduct_mulVec_le_add {S : Matrix m m ℝ} (hS : S.PosSemidef)
    (M : Matrix m m ℝ) (q : m → ℝ) :
    q ⬝ᵥ M *ᵥ q ≤ q ⬝ᵥ (M + S) *ᵥ q := by
  rw [add_mulVec, dotProduct_add]
  have hnonneg : 0 ≤ q ⬝ᵥ S *ᵥ q := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg q
  linarith

/-- Any strengthened-norm inf–sup bound with respect to `M + S` implies the corresponding
inf–sup bound with respect to `M` whenever `S` is positive semidefinite. -/
theorem sq_mul_dotProduct_le_stabilizedSchur_of_strengthened {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {M S : Matrix m m ℝ} {β : ℝ}
    (hS : S.PosSemidef)
    (hβ : ∀ q : m → ℝ, β ^ 2 * (q ⬝ᵥ (M + S) *ᵥ q) ≤ q ⬝ᵥ stabilizedSchur A B S *ᵥ q)
    (q : m → ℝ) :
    β ^ 2 * (q ⬝ᵥ M *ᵥ q) ≤ q ⬝ᵥ stabilizedSchur A B S *ᵥ q :=
  sq_mul_dotProduct_le_of_quadForm_le (hS.dotProduct_mulVec_le_add M) hβ q

/-- Generalized Rayleigh-quotient characterization: if `K *ᵥ q = μ • (M *ᵥ q)` with `q ≠ 0`
and `M` positive definite, then `μ = (q ⬝ᵥ K *ᵥ q) / (q ⬝ᵥ M *ᵥ q)`. -/
theorem generalizedEigenvalue_eq_rayleighQuotient {M K : Matrix m m ℝ} (hM : M.PosDef)
    {q : m → ℝ} (hq : q ≠ 0) {μ : ℝ} (heig : K *ᵥ q = μ • (M *ᵥ q)) :
    μ = (q ⬝ᵥ K *ᵥ q) / (q ⬝ᵥ M *ᵥ q) := by
  have hden : 0 < q ⬝ᵥ M *ᵥ q := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hq
  rw [eq_div_iff hden.ne', heig, dotProduct_smul, smul_eq_mul]

/-- A global quadratic-form inf–sup bound `β ^ 2 * (v ⬝ᵥ M *ᵥ v) ≤ v ⬝ᵥ K *ᵥ v` bounds
every generalized eigenvalue `K *ᵥ q = μ • (M *ᵥ q)` (`q ≠ 0`) below by `β ^ 2` when `M` is
positive definite. -/
theorem sq_le_generalizedEigenvalue_of_infsup {M K : Matrix m m ℝ} (hM : M.PosDef)
    {β : ℝ} (hβ : ∀ v : m → ℝ, β ^ 2 * (v ⬝ᵥ M *ᵥ v) ≤ v ⬝ᵥ K *ᵥ v)
    {q : m → ℝ} (hq : q ≠ 0) {μ : ℝ} (heig : K *ᵥ q = μ • (M *ᵥ q)) :
    β ^ 2 ≤ μ := by
  have hden : 0 < q ⬝ᵥ M *ᵥ q := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hq
  rw [generalizedEigenvalue_eq_rayleighQuotient hM hq heig, le_div_iff₀ hden]
  exact hβ q

/-- A strengthened-norm inf–sup bound with respect to `M + S` bounds every generalized
eigenvalue of `(stabilizedSchur A B S, M)` below by `β ^ 2` when `M` is positive definite
and `S` is positive semidefinite. -/
theorem sq_le_generalizedEigenvalue_stabilizedSchur_of_strengthened {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {M S : Matrix m m ℝ}
    (hM : M.PosDef) (hS : S.PosSemidef) {β : ℝ}
    (hβ : ∀ v : m → ℝ, β ^ 2 * (v ⬝ᵥ (M + S) *ᵥ v) ≤ v ⬝ᵥ stabilizedSchur A B S *ᵥ v)
    {q : m → ℝ} (hq : q ≠ 0) {μ : ℝ} (heig : stabilizedSchur A B S *ᵥ q = μ • (M *ᵥ q)) :
    β ^ 2 ≤ μ :=
  sq_le_generalizedEigenvalue_of_infsup hM
    (sq_mul_dotProduct_le_stabilizedSchur_of_strengthened hS hβ) hq heig

/-- A strengthened-norm inf–sup bound with respect to `M + S` bounds every generalized
eigenvalue of `(stabilizedSchur A B S, M + S)` below by `β ^ 2` when `M` is positive
definite and `S` is positive semidefinite. -/
theorem sq_le_generalizedEigenvalue_strengthened_stabilizedSchur {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {M S : Matrix m m ℝ}
    (hM : M.PosDef) (hS : S.PosSemidef) {β : ℝ}
    (hβ : ∀ v : m → ℝ, β ^ 2 * (v ⬝ᵥ (M + S) *ᵥ v) ≤ v ⬝ᵥ stabilizedSchur A B S *ᵥ v)
    {q : m → ℝ} (hq : q ≠ 0) {μ : ℝ}
    (heig : stabilizedSchur A B S *ᵥ q = μ • ((M + S) *ᵥ q)) :
    β ^ 2 ≤ μ :=
  sq_le_generalizedEigenvalue_of_infsup (hM.add_posSemidef hS) hβ hq heig

end GeneralizedInfSup

end Matrix

/-! ### 3. Abstract Variational Stabilized Lagrangian and Saddle-Point Equivalence -/

namespace SaddlePoint

section VariationalLagrangian

variable {V Q : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]

/-- Modified (stabilized) quadratic Lagrangian
`ℒ(u, p) = (1 / 2) * a(u, u) + b(p, u) - f(u) - (1 / 2) * s(p, p) - g(p)` over real vector
spaces `V` and `Q`. -/
noncomputable def stabilizedLagrangian (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) (g : Q →ₗ[ℝ] ℝ) (u : V) (p : Q) : ℝ :=
  (1 / 2 : ℝ) * a u u + b p u - f u - (1 / 2 : ℝ) * s p p - g p

/-- Definitional unfolding of `SaddlePoint.stabilizedLagrangian`. -/
theorem stabilizedLagrangian_def (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) (g : Q →ₗ[ℝ] ℝ) (u : V) (p : Q) :
    stabilizedLagrangian a b s f g u p =
      (1 / 2 : ℝ) * a u u + b p u - f u - (1 / 2 : ℝ) * s p p - g p := by rfl

@[simp, grind =]
theorem stabilizedLagrangian_zero_zero (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) (g : Q →ₗ[ℝ] ℝ) :
    stabilizedLagrangian a b s f g 0 0 = 0 := by
  simp only [stabilizedLagrangian_def, map_zero, mul_zero, add_zero, sub_zero]

/-- Exact primal variation identity for `stabilizedLagrangian` when `a` is symmetric. -/
theorem stabilizedLagrangian_add_smul_left {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (ha_symm : ∀ x y : V, a x y = a y x) (b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) (g : Q →ₗ[ℝ] ℝ)
    (u v : V) (p : Q) (t : ℝ) :
    stabilizedLagrangian a b s f g (u + t • v) p - stabilizedLagrangian a b s f g u p =
      t * (a u v + b p v - f v) + (1 / 2 : ℝ) * t ^ 2 * a v v := by
  simp only [stabilizedLagrangian_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, ha_symm v u]
  ring

/-- Exact dual variation identity for `stabilizedLagrangian` when `s` is symmetric. -/
theorem stabilizedLagrangian_add_smul_right (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ) {s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (hs_symm : ∀ x y : Q, s x y = s y x) (f : V →ₗ[ℝ] ℝ) (g : Q →ₗ[ℝ] ℝ)
    (u : V) (p q : Q) (t : ℝ) :
    stabilizedLagrangian a b s f g u (p + t • q) - stabilizedLagrangian a b s f g u p =
      t * (b q u - s p q - g q) - (1 / 2 : ℝ) * t ^ 2 * s q q := by
  simp only [stabilizedLagrangian_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hs_symm q p]
  ring

private lemma eq_zero_of_forall_add_sq_nonneg {r c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * r + (1 / 2 : ℝ) * t ^ 2 * c) : r = 0 := by
  by_contra hr
  let d : ℝ := |c| + 1
  have hd : 0 < d := by positivity
  have hc_lt : (1 / 2 : ℝ) * c - d < 0 := by
    have hcle : c ≤ |c| := le_abs_self c
    have hnonneg : 0 ≤ |c| := abs_nonneg c
    dsimp only [d]
    linarith
  have hsq : 0 < (r / d) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hr hd.ne')
  have hval := h (-r / d)
  have hrew : (-r / d) * r + (1 / 2 : ℝ) * (-r / d) ^ 2 * c =
      (r / d) ^ 2 * ((1 / 2 : ℝ) * c - d) := by
    field_simp [hd.ne']
    ring
  rw [hrew] at hval
  have hneg : (r / d) ^ 2 * ((1 / 2 : ℝ) * c - d) < 0 := mul_neg_of_pos_of_neg hsq hc_lt
  linarith

/-- For a symmetric positive-semidefinite bilinear form `s` on a real vector space,
`s p p = 0` holds if and only if `s p q = 0` for all `q`. -/
theorem bilinForm_diag_eq_zero_iff_forall_eq_zero {s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (hs_symm : ∀ x y : Q, s x y = s y x) (hs_psd : ∀ q : Q, 0 ≤ s q q) (p : Q) :
    s p p = 0 ↔ ∀ q : Q, s p q = 0 := by
  refine ⟨fun hp q ↦ ?_, fun h ↦ h p⟩
  refine eq_zero_of_forall_add_sq_nonneg (c := s q q) fun t ↦ ?_
  have h0 : 0 ≤ s (p + t • q) (p + t • q) := hs_psd (p + t • q)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hs_symm q p, hp] at h0
  linarith

/-- **Global saddle-point equivalence**: when `a` and `s` are symmetric and positive
semidefinite, `(u, p)` is a global saddle point of `stabilizedLagrangian a b s f g` if and
only if `(u, p)` satisfies the stabilized variational saddle-point equations. -/
theorem isSaddlePoint_stabilizedLagrangian_iff {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ} {s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {f : V →ₗ[ℝ] ℝ} {g : Q →ₗ[ℝ] ℝ}
    (ha_symm : ∀ x y : V, a x y = a y x) (ha_psd : ∀ v : V, 0 ≤ a v v)
    (hs_symm : ∀ x y : Q, s x y = s y x) (hs_psd : ∀ q : Q, 0 ≤ s q q)
    (u : V) (p : Q) :
    (∀ (v : V) (q : Q),
        stabilizedLagrangian a b s f g u q ≤ stabilizedLagrangian a b s f g u p ∧
        stabilizedLagrangian a b s f g u p ≤ stabilizedLagrangian a b s f g v p) ↔
      ((∀ v : V, a u v + b p v = f v) ∧ (∀ q : Q, b q u - s p q = g q)) := by
  constructor
  · intro hsaddle
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · have h0 : a u v + b p v - f v = 0 := by
        refine eq_zero_of_forall_add_sq_nonneg (c := a v v) fun t ↦ ?_
        have hle := (hsaddle (u + t • v) p).2
        have hdiff := stabilizedLagrangian_add_smul_left ha_symm b s f g u v p t
        linarith
      linarith
    · have h0 : -(b q u - s p q - g q) = 0 := by
        refine eq_zero_of_forall_add_sq_nonneg (c := s q q) fun t ↦ ?_
        have hle := (hsaddle u (p + t • q)).1
        have hdiff := stabilizedLagrangian_add_smul_right a b hs_symm f g u p q t
        linarith
      linarith
  · rintro ⟨hu, hp⟩ v q
    constructor
    · have hq : q = p + (1 : ℝ) • (q - p) := by simp only [one_smul, add_sub_cancel]
      have hdiff := stabilizedLagrangian_add_smul_right a b hs_symm f g u p (q - p) 1
      rw [← hq, hp (q - p)] at hdiff
      have hnonneg : 0 ≤ s (q - p) (q - p) := hs_psd (q - p)
      linarith
    · have hv : v = u + (1 : ℝ) • (v - u) := by simp only [one_smul, add_sub_cancel]
      have hdiff := stabilizedLagrangian_add_smul_left ha_symm b s f g u (v - u) p 1
      rw [← hv, hu (v - u)] at hdiff
      have hnonneg : 0 ≤ a (v - u) (v - u) := ha_psd (v - u)
      linarith

/-- **Uniqueness of stabilized variational saddle-point solutions**: if `a` is positive
definite, `s` is positive semidefinite, and `∀ q, (∀ v, b q v = 0) → s q q = 0 → q = 0`,
then the stabilized variational equations admit at most one solution `(u, p)`. -/
theorem stabilizedVariational_unique {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ} {s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {f : V →ₗ[ℝ] ℝ} {g : Q →ₗ[ℝ] ℝ}
    (ha_pd : ∀ v : V, v ≠ 0 → 0 < a v v)
    (hs_psd : ∀ q : Q, 0 ≤ s q q)
    (hker : ∀ q : Q, (∀ v : V, b q v = 0) → s q q = 0 → q = 0)
    {u₁ u₂ : V} {p₁ p₂ : Q}
    (h1 : (∀ v : V, a u₁ v + b p₁ v = f v) ∧ (∀ q : Q, b q u₁ - s p₁ q = g q))
    (h2 : (∀ v : V, a u₂ v + b p₂ v = f v) ∧ (∀ q : Q, b q u₂ - s p₂ q = g q)) :
    u₁ = u₂ ∧ p₁ = p₂ := by
  have hdiff1 : ∀ v : V, a (u₁ - u₂) v + b (p₁ - p₂) v = 0 := fun v ↦ by
    simp only [map_sub, LinearMap.sub_apply]
    linarith [h1.1 v, h2.1 v]
  have hdiff2 : ∀ q : Q, b q (u₁ - u₂) - s (p₁ - p₂) q = 0 := fun q ↦ by
    simp only [map_sub, LinearMap.sub_apply]
    linarith [h1.2 q, h2.2 q]
  have hsum : a (u₁ - u₂) (u₁ - u₂) + s (p₁ - p₂) (p₁ - p₂) = 0 := by
    linarith [hdiff1 (u₁ - u₂), hdiff2 (p₁ - p₂)]
  have ha_nonneg : 0 ≤ a (u₁ - u₂) (u₁ - u₂) := by
    by_cases hdu : u₁ - u₂ = 0
    · simp only [hdu, map_zero, le_refl]
    · exact (ha_pd (u₁ - u₂) hdu).le
  have hs_nonneg : 0 ≤ s (p₁ - p₂) (p₁ - p₂) := hs_psd (p₁ - p₂)
  have ha0 : a (u₁ - u₂) (u₁ - u₂) = 0 := by linarith
  have hs0 : s (p₁ - p₂) (p₁ - p₂) = 0 := by linarith
  have hdu0 : u₁ - u₂ = 0 := by
    by_contra hne
    linarith [ha_pd (u₁ - u₂) hne]
  have hb0 : ∀ v : V, b (p₁ - p₂) v = 0 := fun v ↦ by
    have hv := hdiff1 v
    rw [hdu0, map_zero, LinearMap.zero_apply, zero_add] at hv
    exact hv
  have hdp0 : p₁ - p₂ = 0 := hker (p₁ - p₂) hb0 hs0
  exact ⟨sub_eq_zero.mp hdu0, sub_eq_zero.mp hdp0⟩

/-- Uniqueness of global saddle points of `stabilizedLagrangian a b s f g`. -/
theorem isSaddlePoint_stabilizedLagrangian_unique {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {b : Q →ₗ[ℝ] V →ₗ[ℝ] ℝ} {s : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {f : V →ₗ[ℝ] ℝ} {g : Q →ₗ[ℝ] ℝ}
    (ha_symm : ∀ x y : V, a x y = a y x) (ha_pd : ∀ v : V, v ≠ 0 → 0 < a v v)
    (hs_symm : ∀ x y : Q, s x y = s y x) (hs_psd : ∀ q : Q, 0 ≤ s q q)
    (hker : ∀ q : Q, (∀ v : V, b q v = 0) → s q q = 0 → q = 0)
    {u₁ u₂ : V} {p₁ p₂ : Q}
    (h1 : ∀ (v : V) (q : Q),
        stabilizedLagrangian a b s f g u₁ q ≤ stabilizedLagrangian a b s f g u₁ p₁ ∧
        stabilizedLagrangian a b s f g u₁ p₁ ≤ stabilizedLagrangian a b s f g v p₁)
    (h2 : ∀ (v : V) (q : Q),
        stabilizedLagrangian a b s f g u₂ q ≤ stabilizedLagrangian a b s f g u₂ p₂ ∧
        stabilizedLagrangian a b s f g u₂ p₂ ≤ stabilizedLagrangian a b s f g v p₂) :
    u₁ = u₂ ∧ p₁ = p₂ := by
  have ha_psd : ∀ v : V, 0 ≤ a v v := fun v ↦ by
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact (ha_pd v hv).le
  exact stabilizedVariational_unique ha_pd hs_psd hker
    ((isSaddlePoint_stabilizedLagrangian_iff ha_symm ha_psd hs_symm hs_psd u₁ p₁).mp h1)
    ((isSaddlePoint_stabilizedLagrangian_iff ha_symm ha_psd hs_symm hs_psd u₂ p₂).mp h2)

end VariationalLagrangian

end SaddlePoint

/-! ### 4. Matrix Bandwidth Theory -/

namespace Matrix

section Bandwidth

/-- A square matrix `S` indexed by `Fin n` has half-bandwidth at most `bw` if every entry
`S i j` with `|i - j| > bw` vanishes. -/
def HasBandwidth {n : ℕ} {R : Type*} [Zero R] (S : Matrix (Fin n) (Fin n) R) (bw : ℕ) : Prop :=
  ∀ i j : Fin n, bw < Int.natAbs ((i : ℤ) - (j : ℤ)) → S i j = 0

/-- Definitional unfolding of `Matrix.HasBandwidth`. -/
theorem hasBandwidth_def {n : ℕ} {R : Type*} [Zero R] (S : Matrix (Fin n) (Fin n) R) (bw : ℕ) :
    S.HasBandwidth bw ↔ ∀ i j : Fin n, bw < Int.natAbs ((i : ℤ) - (j : ℤ)) → S i j = 0 := by rfl

/-- Contrapositive characterization of `Matrix.HasBandwidth`: every nonzero entry lies within
distance `bw` of the main diagonal. -/
theorem hasBandwidth_iff {n : ℕ} {R : Type*} [Zero R] (S : Matrix (Fin n) (Fin n) R) (bw : ℕ) :
    S.HasBandwidth bw ↔ ∀ i j : Fin n, S i j ≠ 0 → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ bw := by
  refine ⟨fun h i j hij ↦ not_lt.mp fun hlt ↦ hij (h i j hlt), fun h i j hlt ↦ ?_⟩
  by_contra hij
  exact (not_le_of_gt hlt) (h i j hij)

/-- Entry vanishing outside the band of `S`. -/
theorem HasBandwidth.apply_eq_zero {n : ℕ} {R : Type*} [Zero R] {S : Matrix (Fin n) (Fin n) R}
    {bw : ℕ} (hS : S.HasBandwidth bw) {i j : Fin n}
    (hij : bw < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    S i j = 0 :=
  hS i j hij

/-- Any nonzero entry of a matrix with bandwidth `bw` satisfies `|i - j| ≤ bw`. -/
theorem HasBandwidth.natAbs_sub_le_of_ne_zero {n : ℕ} {R : Type*} [Zero R]
    {S : Matrix (Fin n) (Fin n) R} {bw : ℕ} (hS : S.HasBandwidth bw) {i j : Fin n}
    (hij : S i j ≠ 0) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ bw :=
  (hasBandwidth_iff S bw).mp hS i j hij

/-- Monotonicity of `Matrix.HasBandwidth` in the bandwidth bound. -/
theorem HasBandwidth.mono {n : ℕ} {R : Type*} [Zero R] {S : Matrix (Fin n) (Fin n) R}
    {bw₁ bw₂ : ℕ} (hS : S.HasBandwidth bw₁) (hle : bw₁ ≤ bw₂) :
    S.HasBandwidth bw₂ :=
  fun i j hij ↦ hS i j (lt_of_le_of_lt hle hij)

/-- The zero matrix has every bandwidth `bw`. -/
@[simp]
theorem hasBandwidth_zero {n : ℕ} {R : Type*} [Zero R] (bw : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).HasBandwidth bw :=
  fun _ _ _ ↦ rfl

/-- Every diagonal matrix has bandwidth `0`. -/
@[simp]
theorem hasBandwidth_diagonal {n : ℕ} {R : Type*} [Zero R] (d : Fin n → R) :
    (diagonal d).HasBandwidth 0 := by
  intro i j hij
  have hne : i ≠ j := by
    intro h
    subst h
    simp only [sub_self, Int.natAbs_zero, lt_self_iff_false] at hij
  exact diagonal_apply_ne d hne

/-- The identity matrix has bandwidth `0`. -/
@[simp]
theorem hasBandwidth_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).HasBandwidth 0 := by
  rw [← diagonal_one]
  exact hasBandwidth_diagonal (fun _ ↦ (1 : R))

/-- Closure of `Matrix.HasBandwidth` under matrix addition. -/
theorem HasBandwidth.add {n : ℕ} {R : Type*} [AddZeroClass R] {S T : Matrix (Fin n) (Fin n) R}
    {bw : ℕ} (hS : S.HasBandwidth bw) (hT : T.HasBandwidth bw) :
    (S + T).HasBandwidth bw := by
  intro i j hij
  simp only [Matrix.add_apply, hS i j hij, hT i j hij, add_zero]

/-- Closure of `Matrix.HasBandwidth` under negation. -/
theorem HasBandwidth.neg {n : ℕ} {R : Type*} [NegZeroClass R] {S : Matrix (Fin n) (Fin n) R}
    {bw : ℕ} (hS : S.HasBandwidth bw) :
    (-S).HasBandwidth bw := by
  intro i j hij
  simp only [Matrix.neg_apply, hS i j hij, neg_zero]

/-- Closure of `Matrix.HasBandwidth` under subtraction. -/
theorem HasBandwidth.sub {n : ℕ} {R : Type*} [SubNegZeroMonoid R]
    {S T : Matrix (Fin n) (Fin n) R} {bw : ℕ} (hS : S.HasBandwidth bw) (hT : T.HasBandwidth bw) :
    (S - T).HasBandwidth bw := by
  intro i j hij
  simp only [Matrix.sub_apply, hS i j hij, hT i j hij, sub_zero]

/-- Closure of `Matrix.HasBandwidth` under scalar multiplication. -/
theorem HasBandwidth.smul {n : ℕ} {α R : Type*} [Zero R] [SMulZeroClass α R]
    {S : Matrix (Fin n) (Fin n) R} {bw : ℕ} (c : α) (hS : S.HasBandwidth bw) :
    (c • S).HasBandwidth bw := by
  intro i j hij
  simp only [Matrix.smul_apply, hS i j hij, smul_zero]

/-- Closure of `Matrix.HasBandwidth` under transpose. -/
theorem HasBandwidth.transpose {n : ℕ} {R : Type*} [Zero R] {S : Matrix (Fin n) (Fin n) R}
    {bw : ℕ} (hS : S.HasBandwidth bw) :
    Sᵀ.HasBandwidth bw := by
  intro i j hij
  rw [transpose_apply]
  exact hS j i (by rw [← Int.natAbs_neg, neg_sub]; exact hij)

/-- A matrix has bandwidth `bw` if and only if its transpose has bandwidth `bw`. -/
@[simp]
theorem hasBandwidth_transpose_iff {n : ℕ} {R : Type*} [Zero R]
    (S : Matrix (Fin n) (Fin n) R) (bw : ℕ) :
    Sᵀ.HasBandwidth bw ↔ S.HasBandwidth bw :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, HasBandwidth.transpose⟩

/-- Closure of `Matrix.HasBandwidth` under finite sums. -/
theorem hasBandwidth_sum {n : ℕ} {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) R) (bw : ℕ) (hF : ∀ k ∈ s, (F k).HasBandwidth bw) :
    (∑ k ∈ s, F k).HasBandwidth bw := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ hF k hk i j hij

/-- **Local-support rank-1 outer product bandwidth bound**: if the supports of `v` and `w`
lie in the index interval `Finset.Icc lo hi`, then `Matrix.vecMulVec v w` has bandwidth at
most `hi - lo`. -/
theorem hasBandwidth_vecMulVec_of_support_Icc {n : ℕ} {R : Type*} [MulZeroClass R]
    {v w : Fin n → R} {lo hi : ℕ}
    (hv : ∀ i : Fin n, v i ≠ 0 → i.val ∈ Finset.Icc lo hi)
    (hw : ∀ j : Fin n, w j ≠ 0 → j.val ∈ Finset.Icc lo hi) :
    (vecMulVec v w).HasBandwidth (hi - lo) := by
  intro i j hij
  rw [vecMulVec_apply]
  by_cases hvi : v i = 0
  · rw [hvi, zero_mul]
  · by_cases hwj : w j = 0
    · rw [hwj, mul_zero]
    · exfalso
      have hi_mem := Finset.mem_Icc.mp (hv i hvi)
      have hj_mem := Finset.mem_Icc.mp (hw j hwj)
      omega

/-- **Assembled local outer-product bandwidth bound**: a finite weighted sum of rank-1
outer products `∑ k ∈ s, c k • vecMulVec (v k) (v k)` whose supports lie in intervals
`Finset.Icc (lo k) (hi k)` of width `hi k - lo k ≤ bw` has bandwidth at most `bw`. -/
theorem hasBandwidth_sum_smul_vecMulVec_of_support_Icc {n : ℕ} {ι α R : Type*}
    [NonUnitalNonAssocSemiring R] [SMulZeroClass α R]
    (s : Finset ι) (c : ι → α) (v : ι → Fin n → R) (lo hi : ι → ℕ) (bw : ℕ)
    (hsupp : ∀ k ∈ s, ∀ i : Fin n, v k i ≠ 0 → i.val ∈ Finset.Icc (lo k) (hi k))
    (hbw : ∀ k ∈ s, hi k - lo k ≤ bw) :
    (∑ k ∈ s, c k • vecMulVec (v k) (v k)).HasBandwidth bw :=
  hasBandwidth_sum s _ bw fun k hk ↦
    ((hasBandwidth_vecMulVec_of_support_Icc (hsupp k hk) (hsupp k hk)).mono (hbw k hk)).smul (c k)

/-- Over `ℝ`, a nonnegative weighted sum of symmetric rank-1 outer products
`∑ k ∈ s, c k • vecMulVec (v k) (v k)` is positive semidefinite. -/
theorem posSemidef_sum_smul_vecMulVec {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (v : ι → Fin n → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) :
    (∑ k ∈ s, c k • vecMulVec (v k) (v k)).PosSemidef := by
  refine posSemidef_sum s fun k hk ↦ ?_
  have hv : (vecMulVec (v k) (v k)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v k)
  exact hv.smul (hc k hk)

end Bandwidth

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: there exist `A.PosDef`, a rank-1 matrix `B` failing
`HasFullRowRank`, and a symmetric rank-1 `S.PosSemidef` such that `ker Bᵀ ∩ ker S = {0}`,
making `stabilizedSchur A B S` positive definite and `stabilizedSaddleMatrix A B S`
invertible. -/
theorem exists_posDef_stabilizedSchur_not_hasFullRowRank_fin_two :
    ∃ (A B S : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ ¬ B.HasFullRowRank ∧ S.PosSemidef ∧
        (stabilizedSchur A B S).PosDef ∧ IsUnit (stabilizedSaddleMatrix A B S) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 1 then (1 : ℝ) else 0
  have hA : A.PosDef := PosDef.one
  have hS : S.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : ¬ B.HasFullRowRank := by
    intro hfull
    obtain ⟨x, hx⟩ := hfull.surjective_mulVec (fun _ ↦ (1 : ℝ))
    have h1 : (B *ᵥ x) 1 = 1 := congrFun hx 1
    simp [B, mulVec_diagonal] at h1
  have hker : ∀ q : Fin 2 → ℝ, Bᵀ *ᵥ q = 0 → S *ᵥ q = 0 → q = 0 := by
    intro q hBq hSq
    ext i
    fin_cases i
    · have h0 := congrFun hBq 0
      simpa [B, diagonal_transpose, mulVec_diagonal] using h0
    · have h1 := congrFun hSq 1
      simpa [S, mulVec_diagonal] using h1
  exact ⟨A, B, S, hA, hB, hS,
    (hA.posDef_stabilizedSchur_iff hS).mpr hker,
    isUnit_stabilizedSaddleMatrix_of_posDef hA hS hker⟩

/-- Sharpness counterexample on `Fin 2`: there exist `A.PosDef`, `S.PosSemidef` (`S ≠ 0`),
and `B` with nontrivial joint kernel `ker Bᵀ ∩ ker S ≠ {0}` such that
`stabilizedSchur A B S` is not positive definite and `stabilizedSaddleMatrix A B S` is
singular. -/
theorem exists_not_isUnit_stabilizedSaddleMatrix_fin_two :
    ∃ (A B S : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ S.PosSemidef ∧ S ≠ 0 ∧
        (∃ q : Fin 2 → ℝ, q ≠ 0 ∧ Bᵀ *ᵥ q = 0 ∧ S *ᵥ q = 0) ∧
        ¬ (stabilizedSchur A B S).PosDef ∧ ¬ IsUnit (stabilizedSaddleMatrix A B S) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := B
  let q : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hA : A.PosDef := PosDef.one
  have hS : S.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSne : S ≠ 0 := by
    intro h0
    have h00 : S 0 0 = 0 := by rw [h0]; rfl
    simp [S, B, diagonal_apply_eq] at h00
  have hqne : q ≠ 0 := by
    intro h0
    have h1 : q 1 = 0 := congrFun h0 1
    simp [q] at h1
  have hBq : Bᵀ *ᵥ q = 0 := by
    ext i
    fin_cases i <;> simp [B, q, diagonal_transpose, mulVec_diagonal]
  have hSq : S *ᵥ q = 0 := by
    ext i
    fin_cases i <;> simp [S, B, q, mulVec_diagonal]
  have hnotPos : ¬ (stabilizedSchur A B S).PosDef := by
    rw [hA.posDef_stabilizedSchur_iff hS]
    intro hker
    exact hqne (hker q hBq hSq)
  have hnotUnit : ¬ IsUnit (stabilizedSaddleMatrix A B S) := by
    rw [isUnit_stabilizedSaddleMatrix_iff B S hA.isUnit,
      ← (hA.posSemidef_stabilizedSchur hS).posDef_iff_isUnit]
    exact hnotPos
  exact ⟨A, B, S, hA, hS, hSne, ⟨q, hqne, hBq, hSq⟩, hnotPos, hnotUnit⟩

/-- Concrete bandwidth witness and sharpness counterexample on `Fin 4`: there exists a
symmetric positive-semidefinite matrix with bandwidth `2` that does not have bandwidth `1`. -/
theorem exists_hasBandwidth_two_not_one_fin_four :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M.PosSemidef ∧ M.HasBandwidth 2 ∧ ¬ M.HasBandwidth 1 := by
  let v : Fin 4 → ℝ := fun i ↦ if i.val ∈ Finset.Icc 1 3 then 1 else 0
  let M : Matrix (Fin 4) (Fin 4) ℝ := vecMulVec v v
  have hPSD : M.PosSemidef := by
    simpa only [M, star_trivial] using posSemidef_vecMulVec_self_star v
  have hsupp : ∀ i : Fin 4, v i ≠ 0 → i.val ∈ Finset.Icc 1 3 := by
    intro i hi
    by_contra hnot
    exact hi (by simp only [v, hnot, ↓reduceIte])
  have hbw2 : M.HasBandwidth 2 :=
    hasBandwidth_vecMulVec_of_support_Icc hsupp hsupp
  have hnot1 : ¬ M.HasBandwidth 1 := by
    intro h1
    have hlt : 1 < Int.natAbs (((1 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ)) := by decide
    have hzero := h1 1 3 hlt
    simp [M, v, vecMulVec_apply] at hzero
  exact ⟨M, hPSD, hbw2, hnot1⟩

end Witnesses

end Matrix

namespace SaddlePoint

/-- Non-vacuity witness for `SaddlePoint.stabilizedLagrangian`: over `ℝ`, the canonical
stabilized quadratic Lagrangian with `a = b = s = mul` and `f = id`, `g = 0` admits a unique
global saddle point `(1 / 2, 1 / 2)`. -/
theorem exists_stabilizedLagrangian_saddle_witness :
    ∃ (a b s : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (f g : ℝ →ₗ[ℝ] ℝ),
      ∃! up : ℝ × ℝ,
        ∀ (v q : ℝ),
          stabilizedLagrangian a b s f g up.1 q ≤ stabilizedLagrangian a b s f g up.1 up.2 ∧
          stabilizedLagrangian a b s f g up.1 up.2 ≤ stabilizedLagrangian a b s f g v up.2 := by
  let mul : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
  let f : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let g : ℝ →ₗ[ℝ] ℝ := 0
  have hsymm : ∀ x y : ℝ, mul x y = mul y x := fun x y ↦ mul_comm x y
  have hpd : ∀ v : ℝ, v ≠ 0 → 0 < mul v v := fun v hv ↦ mul_self_pos.mpr hv
  have hpsd : ∀ v : ℝ, 0 ≤ mul v v := fun v ↦ mul_self_nonneg v
  have hker : ∀ q : ℝ, (∀ v : ℝ, mul q v = 0) → mul q q = 0 → q = 0 :=
    fun q _ hq ↦ mul_self_eq_zero.mp hq
  refine ⟨mul, mul, mul, f, g, (1 / 2, 1 / 2), ?_, ?_⟩
  · exact (isSaddlePoint_stabilizedLagrangian_iff hsymm hpsd hsymm hpsd (1 / 2) (1 / 2)).mpr
      ⟨fun v ↦ by simp [mul, f]; ring, fun q ↦ by simp [mul, g]; ring⟩
  · intro up hup
    have huniq := isSaddlePoint_stabilizedLagrangian_unique hsymm hpd hsymm hpsd hker hup
      ((isSaddlePoint_stabilizedLagrangian_iff hsymm hpsd hsymm hpsd (1 / 2) (1 / 2)).mpr
        ⟨fun v ↦ by simp [mul, f]; ring, fun q ↦ by simp [mul, g]; ring⟩)
    exact Prod.ext huniq.1 huniq.2

end SaddlePoint
