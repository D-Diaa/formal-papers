module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Dynamic Mode Decomposition and Best-Fit Linear Evolution Operators

Reusable numerical analysis infrastructure for exact and low-rank Dynamic Mode
Decomposition (DMD) of finite-dimensional trajectory snapshots over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Trajectory snapshot matrices and exact shifts**:
   `PaperLib.ReducedOrder.trajectorySnapshotMatrix` assembling trajectory columns
   `f(start), ..., f(start + len - 1)` into `Matrix (Fin N) (Fin len) 𝕜`, columnwise evaluation
   lemmas, and time-shift partition identities relating $\mathcal{S}_{1, K-1}$ and
   $\mathcal{S}_{2, K}$.
2. **Frobenius best-fit linear evolution operator (`PaperLib.ReducedOrder.dmdBestFitOperator`)**:
   $\tilde{\mathcal{A}} := Y X^\dagger$ minimizing $\|Y - A X\|_F^2$ over all
   $A \in \mathbb{k}^{N \times N}$, with exact Pythagorean excess identity
   $\|Y - A X\|_F^2 = \|Y - \tilde{\mathcal{A}} X\|_F^2 + \|(\tilde{\mathcal{A}} - A) X\|_F^2$,
   minimum Frobenius norm among all minimizers, and exact recovery on $\mathrm{range}(X)$ when
   snapshots obey a linear propagator $Y = L X$.
3. **Orthonormal-column POD frames, low-rank DMD operators, and SVD realization**:
   `PaperLib.ReducedOrder.IsOrthonormalCols` ($U^* U = I_r$), low-rank DMD operator
   `PaperLib.ReducedOrder.dmdLowRankOperator` ($\mathcal{A} = Y V \Sigma^{-1} U^*$), exact
   projected identity $U^* \mathcal{A} U = U^* Y V \Sigma^{-1} =: \mathcal{A}_r$
   (`PaperLib.ReducedOrder.dmdProjectedOperator`), Tu et al. exact DMD eigenvector lifting
   (`PaperLib.ReducedOrder.exactDmdMode`,
   `PaperLib.ReducedOrder.dmdLowRankOperator_mulVec_exactDmdMode`), and Schmidt–Eckart–Young
   rank-$r$ SVD realization via `Matrix.truncatedSVD`.
4. **Complex modal DMD reconstruction (`PaperLib.ReducedOrder.dmdModalEval`)**: continuous-time
   spectral reconstruction $\mathcal{F}_r(t) = \Phi \exp(\Omega t) b$ with
   $\omega_j = \log(\lambda_j)/\Delta t$, exact discrete trajectory reproduction at
   $t_k = k \Delta t$ for nonzero eigenvalues, initial-condition recovery at $t = 0$, and
   real-valued specialization for positive eigenvalues.
5. **Snapshot orthogonality barrier and `Fin 2` witnesses**: Pythagorean lower bound showing that
   any state orthogonal to all training snapshots has relative error $\ge 1$ against the entire POD
   subspace (and hence any DMD prediction), together with private non-vacuity and barrier
   witnesses.

## Main declarations

- `PaperLib.ReducedOrder.trajectorySnapshotMatrix`,
  `PaperLib.ReducedOrder.trajectorySnapshotMatrix_apply`,
  `PaperLib.ReducedOrder.trajectorySnapshotMatrix_col`,
  `PaperLib.ReducedOrder.trajectorySnapshotMatrix_succ_eq_shift`.
- `PaperLib.ReducedOrder.dmdBestFitOperator`,
  `PaperLib.ReducedOrder.frobenius_norm_sub_mul_sq_eq`,
  `PaperLib.ReducedOrder.frobenius_norm_dmdBestFitOperator_sub_mul_le`,
  `PaperLib.ReducedOrder.frobenius_norm_dmdBestFitOperator_le_of_eq`,
  `PaperLib.ReducedOrder.dmdBestFitOperator_mul_eq_of_eq_mul`,
  `PaperLib.ReducedOrder.dmdBestFitOperator_eq_of_surjective`.
- `PaperLib.ReducedOrder.IsOrthonormalCols`, `PaperLib.ReducedOrder.isOrthonormalCols_iff`,
  `PaperLib.ReducedOrder.dmdLowRankOperator`, `PaperLib.ReducedOrder.dmdProjectedOperator`,
  `PaperLib.ReducedOrder.conjTranspose_mul_dmdLowRankOperator_mul`,
  `PaperLib.ReducedOrder.exactDmdMode`,
  `PaperLib.ReducedOrder.dmdLowRankOperator_mulVec_exactDmdMode`,
  `PaperLib.ReducedOrder.exists_orthonormalCols_truncatedSVD`.
- `PaperLib.ReducedOrder.dmdModalCoeffs`, `PaperLib.ReducedOrder.dmdModalEval`,
  `PaperLib.ReducedOrder.dmdModalEval_zero`, `PaperLib.ReducedOrder.dmdModalEval_nat_mul_dt`,
  `PaperLib.ReducedOrder.dmdModalEval_real_of_pos`.
- `PaperLib.ReducedOrder.norm_le_norm_sub_of_orthogonal_cols`.
-/

public section

open scoped BigOperators Matrix InnerProductSpace ComplexOrder

namespace PaperLib.ReducedOrder

/-! ### 1. Trajectory Snapshot Matrices and Time-Shift Partitioning -/

section TrajectorySnapshotMatrix

variable {𝕜 : Type*} {N : ℕ}

/-- Matrix whose `j`-th column is the trajectory snapshot `f (start + j)` in
`EuclideanSpace 𝕜 (Fin N)`, modeling $\mathcal{S}_{1, K}$ (`start = 0, len = K`) and shifted
blocks $\mathcal{S}_{2, K}$. -/
def trajectorySnapshotMatrix (f : ℕ → EuclideanSpace 𝕜 (Fin N)) (start len : ℕ) :
    Matrix (Fin N) (Fin len) 𝕜 :=
  Matrix.of fun i j ↦ f (start + j.1) i

/-- Definitional formula for `PaperLib.ReducedOrder.trajectorySnapshotMatrix`. -/
theorem trajectorySnapshotMatrix_def (f : ℕ → EuclideanSpace 𝕜 (Fin N)) (start len : ℕ) :
    trajectorySnapshotMatrix f start len = Matrix.of fun i j ↦ f (start + j.1) i := by rfl

/-- Entry evaluation of `PaperLib.ReducedOrder.trajectorySnapshotMatrix`. -/
@[simp, grind =]
theorem trajectorySnapshotMatrix_apply (f : ℕ → EuclideanSpace 𝕜 (Fin N)) (start len : ℕ)
    (i : Fin N) (j : Fin len) :
    trajectorySnapshotMatrix f start len i j = f (start + j.1) i := by rfl

/-- Column `j` of `PaperLib.ReducedOrder.trajectorySnapshotMatrix f start len` equals
`f (start + j)`. -/
@[simp, grind =]
theorem trajectorySnapshotMatrix_col (f : ℕ → EuclideanSpace 𝕜 (Fin N)) (start len : ℕ)
    (j : Fin len) :
    WithLp.toLp 2 ((trajectorySnapshotMatrix f start len).col j) = f (start + j.1) := by
  ext i
  simp [Matrix.col_apply]

/-- A zero-length trajectory snapshot matrix is `0`. -/
@[simp]
theorem trajectorySnapshotMatrix_zero_len [Zero 𝕜] (f : ℕ → EuclideanSpace 𝕜 (Fin N))
    (start : ℕ) :
    trajectorySnapshotMatrix f start 0 = 0 := by
  ext i j
  exact Fin.elim0 j

/-- The `(start + 1)`-shifted trajectory snapshot matrix equals
`trajectorySnapshotMatrix (fun k ↦ f (k + 1)) start`. -/
theorem trajectorySnapshotMatrix_succ_eq_shift (f : ℕ → EuclideanSpace 𝕜 (Fin N))
    (start len : ℕ) :
    trajectorySnapshotMatrix f (start + 1) len =
      trajectorySnapshotMatrix (fun k ↦ f (k + 1)) start len := by
  ext i j
  simp only [trajectorySnapshotMatrix_apply]
  rw [add_assoc, add_comm 1 j.1, ← add_assoc]

/-- Left multiplication of a trajectory snapshot matrix applies the matrix to each snapshot
column. -/
theorem mul_trajectorySnapshotMatrix [RCLike 𝕜] (A : Matrix (Fin N) (Fin N) 𝕜)
    (f : ℕ → EuclideanSpace 𝕜 (Fin N)) (start len : ℕ) :
    A * trajectorySnapshotMatrix f start len =
      trajectorySnapshotMatrix (fun k ↦ A.toEuclideanLin (f k)) start len := by
  ext i j
  simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Every snapshot column `f (start + j)` lies in the Euclidean range of
`(trajectorySnapshotMatrix f start len).toEuclideanLin`. -/
theorem snapshot_mem_range_trajectorySnapshotMatrix [RCLike 𝕜]
    (f : ℕ → EuclideanSpace 𝕜 (Fin N)) (start len : ℕ) (j : Fin len) :
    f (start + j.1) ∈ LinearMap.range (trajectorySnapshotMatrix f start len).toEuclideanLin := by
  refine ⟨EuclideanSpace.single j 1, ?_⟩
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

end TrajectorySnapshotMatrix

/-! ### 2. Frobenius Best-Fit Linear Evolution Operator -/

section BestFitOperator

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype k]

/-- The DMD best-fit linear evolution operator `Y * X.pinv : Matrix m n 𝕜` solving the Frobenius
least-squares problem `min_{A} ‖Y - A * X‖_F`. -/
noncomputable def dmdBestFitOperator [Fintype n] (Y : Matrix m k 𝕜) (X : Matrix n k 𝕜) :
    Matrix m n 𝕜 :=
  Y * X.pinv

/-- Definitional formula for `PaperLib.ReducedOrder.dmdBestFitOperator`. -/
theorem dmdBestFitOperator_def [Fintype n] (Y : Matrix m k 𝕜) (X : Matrix n k 𝕜) :
    dmdBestFitOperator Y X = Y * X.pinv := by rfl

/-- The best-fit operator of a zero target matrix is `0`. -/
@[simp, grind =]
theorem dmdBestFitOperator_zero_left [Fintype n] (X : Matrix n k 𝕜) :
    dmdBestFitOperator (0 : Matrix m k 𝕜) X = 0 := by
  simp [dmdBestFitOperator]

/-- The best-fit operator of a zero input snapshot matrix is `0`. -/
@[simp, grind =]
theorem dmdBestFitOperator_zero_right [Fintype n] (Y : Matrix m k 𝕜) :
    dmdBestFitOperator Y (0 : Matrix n k 𝕜) = 0 := by
  simp [dmdBestFitOperator]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_col_norm_sq [Fintype m] (M : Matrix k m 𝕜) :
    ‖M‖ ^ 2 = ∑ j : m, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Matrix.col_apply]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_conjTranspose [Fintype m] (M : Matrix m k 𝕜) :
    ‖Mᴴ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius splitting for DMD regression.** For all `Y : Matrix m k 𝕜`,
`X : Matrix n k 𝕜`, and `A : Matrix m n 𝕜`,
`‖Y - A * X‖_F ^ 2 = ‖(Y * X.pinv - A) * X‖_F ^ 2 + ‖Y - Y * X.pinv * X‖_F ^ 2`. -/
theorem frobenius_norm_sub_mul_sq_eq [Fintype m] [Fintype n] (Y : Matrix m k 𝕜)
    (X : Matrix n k 𝕜) (A : Matrix m n 𝕜) :
    ‖Y - A * X‖ ^ 2 =
      ‖(dmdBestFitOperator Y X - A) * X‖ ^ 2 + ‖Y - dmdBestFitOperator Y X * X‖ ^ 2 := by
  classical
  rw [← frobenius_norm_sq_conjTranspose (Y - A * X),
    ← frobenius_norm_sq_conjTranspose ((dmdBestFitOperator Y X - A) * X),
    ← frobenius_norm_sq_conjTranspose (Y - dmdBestFitOperator Y X * X)]
  rw [frobenius_norm_sq_eq_sum_col_norm_sq, frobenius_norm_sq_eq_sum_col_norm_sq,
    frobenius_norm_sq_eq_sum_col_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol_lhs : WithLp.toLp 2 ((Y - A * X)ᴴ.col j) =
      -(Xᴴ.toEuclideanLin (WithLp.toLp 2 (Aᴴ.col j)) - WithLp.toLp 2 (Yᴴ.col j)) := by
    ext i
    simp [Matrix.conjTranspose_mul, Matrix.col_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, sub_eq_add_neg]
  have hcol_pinv : (Xᴴ).pinv.toEuclideanLin (WithLp.toLp 2 (Yᴴ.col j)) =
      WithLp.toLp 2 (((dmdBestFitOperator Y X)ᴴ).col j) := by
    ext i
    simp [dmdBestFitOperator, Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.col_apply]
  have hsplit := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv Xᴴ
    (WithLp.toLp 2 (Yᴴ.col j)) (WithLp.toLp 2 (Aᴴ.col j))
  rw [hcol_pinv] at hsplit
  have hL : ‖WithLp.toLp 2 ((Y - A * X)ᴴ.col j)‖ =
      ‖Xᴴ.toEuclideanLin (WithLp.toLp 2 (Aᴴ.col j)) - WithLp.toLp 2 (Yᴴ.col j)‖ := by
    rw [hcol_lhs, norm_neg]
  have hR1 : ‖WithLp.toLp 2 (((dmdBestFitOperator Y X - A) * X)ᴴ.col j)‖ =
      ‖Xᴴ.toEuclideanLin (WithLp.toLp 2 (Aᴴ.col j) -
        WithLp.toLp 2 ((dmdBestFitOperator Y X)ᴴ.col j))‖ := by
    rw [← neg_sub (WithLp.toLp 2 ((dmdBestFitOperator Y X)ᴴ.col j)) (WithLp.toLp 2 (Aᴴ.col j)),
      map_neg, norm_neg]
    congr 1
    ext i
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.col_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hmat : (Y - dmdBestFitOperator Y X * X)ᴴ = (1 - Xᴴ * Xᴴ.pinv) * Yᴴ := by
    rw [dmdBestFitOperator_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, ← Matrix.pinv_conjTranspose, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]
  have hR2 : ‖WithLp.toLp 2 ((Y - dmdBestFitOperator Y X * X)ᴴ.col j)‖ =
      ‖(1 - Xᴴ * Xᴴ.pinv).toEuclideanLin (WithLp.toLp 2 (Yᴴ.col j))‖ := by
    congr 1
    rw [hmat]
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.col_apply, WithLp.ofLp_toLp]
  rw [hL, hR1, hR2, hsplit]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `PaperLib.ReducedOrder.dmdBestFitOperator`.** For every
`A : Matrix m n 𝕜`, `‖Y - dmdBestFitOperator Y X * X‖_F ≤ ‖Y - A * X‖_F`. -/
theorem frobenius_norm_dmdBestFitOperator_sub_mul_le [Fintype m] [Fintype n] (Y : Matrix m k 𝕜)
    (X : Matrix n k 𝕜) (A : Matrix m n 𝕜) :
    ‖Y - dmdBestFitOperator Y X * X‖ ≤ ‖Y - A * X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_mul_sq_eq Y X A]
  exact le_add_of_nonneg_left (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Minimum-norm uniqueness property of `dmdBestFitOperator`.** Among all Frobenius minimizers
`A`, `dmdBestFitOperator Y X = Y * X.pinv` has the smallest Frobenius norm, and agrees with `A`
on `X * X.pinv`. -/
theorem frobenius_norm_dmdBestFitOperator_le_of_eq [Fintype m] [Fintype n] (Y : Matrix m k 𝕜)
    (X : Matrix n k 𝕜) {A : Matrix m n 𝕜}
    (hmin : ‖Y - A * X‖ = ‖Y - dmdBestFitOperator Y X * X‖) :
    dmdBestFitOperator Y X = A * (X * X.pinv) ∧ ‖dmdBestFitOperator Y X‖ ≤ ‖A‖ := by
  classical
  have hsq : ‖(dmdBestFitOperator Y X - A) * X‖ ^ 2 = 0 := by
    have heq := frobenius_norm_sub_mul_sq_eq Y X A
    rw [hmin] at heq
    linarith [sq_nonneg ‖(dmdBestFitOperator Y X - A) * X‖]
  have hzero : (dmdBestFitOperator Y X - A) * X = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hproj : dmdBestFitOperator Y X = A * (X * X.pinv) := by
    have hmul := congrArg (· * X.pinv) hzero
    rw [Matrix.zero_mul, Matrix.sub_mul, Matrix.sub_mul, sub_eq_zero, dmdBestFitOperator_def,
      Matrix.mul_assoc Y X.pinv X, Matrix.mul_assoc Y (X.pinv * X) X.pinv,
      Matrix.pinv_mul_self_mul_pinv] at hmul
    rw [dmdBestFitOperator_def, hmul, Matrix.mul_assoc]
  have hAX : Xᴴ * Aᴴ = (Xᴴ * Xᴴ.pinv) * Yᴴ := by
    have hsub : A * X = Y * X.pinv * X := by
      rw [dmdBestFitOperator_def, Matrix.sub_mul, sub_eq_zero] at hzero
      exact hzero.symm
    have hct := congrArg Matrix.conjTranspose hsub
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ← Matrix.pinv_conjTranspose, ← Matrix.mul_assoc] at hct
    exact hct
  have hnorm : ‖dmdBestFitOperator Y X‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [← frobenius_norm_sq_conjTranspose (dmdBestFitOperator Y X),
      ← frobenius_norm_sq_conjTranspose A,
      frobenius_norm_sq_eq_sum_col_norm_sq, frobenius_norm_sq_eq_sum_col_norm_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hls : Xᴴ.IsLeastSquaresSol (WithLp.toLp 2 (Yᴴ.col j)) (WithLp.toLp 2 (Aᴴ.col j)) := by
      rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq]
      ext i
      have hrow := congrArg (fun M : Matrix k m 𝕜 ↦ M i j) hAX
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.col_apply] using hrow
    have hcol_norm := Matrix.norm_pinv_toEuclideanLin_le hls
    have hcol_dmd : (Xᴴ).pinv.toEuclideanLin (WithLp.toLp 2 (Yᴴ.col j)) =
        WithLp.toLp 2 ((dmdBestFitOperator Y X)ᴴ.col j) := by
      ext i
      simp [dmdBestFitOperator, Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.col_apply]
    rw [hcol_dmd] at hcol_norm
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hcol_norm
  exact ⟨hproj, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm⟩

/-- **Exact linear-trajectory recovery.** If snapshots satisfy `Y = L * X` for a linear operator
`L : Matrix m n 𝕜`, then `(dmdBestFitOperator Y X) * X = Y` and
`dmdBestFitOperator Y X = L * (X * X.pinv)`. -/
theorem dmdBestFitOperator_mul_eq_of_eq_mul [Fintype n] {L : Matrix m n 𝕜} {Y : Matrix m k 𝕜}
    {X : Matrix n k 𝕜} (hY : Y = L * X) :
    dmdBestFitOperator Y X = L * (X * X.pinv) ∧ dmdBestFitOperator Y X * X = Y := by
  refine ⟨?_, ?_⟩
  · rw [dmdBestFitOperator_def, hY, Matrix.mul_assoc]
  · rw [dmdBestFitOperator_def, hY, Matrix.mul_assoc L X X.pinv, Matrix.mul_assoc L (X * X.pinv) X,
      Matrix.mul_pinv_mul_self]

/-- **Full-rank exact recovery.** If `Y = L * X` and `X.toEuclideanLin` is surjective
(equivalently `X * X.pinv = 1`), then `dmdBestFitOperator Y X = L`. -/
theorem dmdBestFitOperator_eq_of_surjective [Fintype n] [DecidableEq k] {L : Matrix m n 𝕜}
    {Y : Matrix m k 𝕜} {X : Matrix n k 𝕜} (hY : Y = L * X)
    (hsurj : Function.Surjective X.toEuclideanLin) :
    dmdBestFitOperator Y X = L := by
  classical
  have hinj : Function.Injective X.vecMul := by
    intro v₁ v₂ hv
    have hvec : ∀ j : k, ∑ i : n, (v₁ i - v₂ i) * X i j = 0 := fun j ↦ by
      have hcon := congrFun hv j
      simp only [Matrix.vecMul, dotProduct] at hcon
      simp only [sub_mul, Finset.sum_sub_distrib, hcon, sub_self]
    let w : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun i ↦ starRingEnd 𝕜 (v₁ i - v₂ i)
    obtain ⟨z, hz⟩ := hsurj w
    have hinner : ⟪w, X.toEuclideanLin z⟫_𝕜 = 0 := by
      rw [PiLp.inner_apply]
      calc ∑ i : n, ⟪w i, (X.toEuclideanLin z) i⟫_𝕜
          = ∑ i : n, (v₁ i - v₂ i) * ∑ j : k, X i j * z j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                WithLp.ofLp_toLp, RCLike.inner_apply, starRingEnd_self_apply]
              exact mul_comm _ _
        _ = ∑ j : k, z j * ∑ i : n, (v₁ i - v₂ i) * X i j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = 0 := by simp [hvec]
    have hw0 : ⟪w, w⟫_𝕜 = 0 := by simpa [hz] using hinner
    have hwz : w = 0 := inner_self_eq_zero.mp hw0
    ext i
    have hi := congrArg (fun u : EuclideanSpace 𝕜 n ↦ u i) hwz
    have hstar : starRingEnd 𝕜 (v₁ i - v₂ i) = 0 := by simpa [w] using hi
    exact sub_eq_zero.mp ((map_eq_zero (starRingEnd 𝕜)).mp hstar)
  have hunit : IsUnit (X * Xᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr hinj
  have hdet : IsUnit (X * Xᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : X * X.pinv = 1 := by
    rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  rw [(dmdBestFitOperator_mul_eq_of_eq_mul hY).1, hmul, Matrix.mul_one]

end BestFitOperator

/-! ### 3. Low-Rank DMD, Projected Operator, SVD Realization, and Exact Modes -/

section LowRankDmd

variable {𝕜 m k r : Type*} [RCLike 𝕜]

/-- Orthonormal-column predicate `Uᴴ * U = 1` for a matrix `U : Matrix m r 𝕜` (e.g. POD modes). -/
def IsOrthonormalCols [Fintype m] [DecidableEq r] (U : Matrix m r 𝕜) : Prop :=
  Uᴴ * U = 1

/-- Definitional unfolding of `PaperLib.ReducedOrder.IsOrthonormalCols`. -/
theorem isOrthonormalCols_def [Fintype m] [DecidableEq r] (U : Matrix m r 𝕜) :
    IsOrthonormalCols U ↔ Uᴴ * U = 1 := by rfl

/-- Simplification characterization of `PaperLib.ReducedOrder.IsOrthonormalCols`. -/
@[simp, grind =]
theorem isOrthonormalCols_iff [Fintype m] [DecidableEq r] {U : Matrix m r 𝕜} :
    IsOrthonormalCols U ↔ Uᴴ * U = 1 := by rfl

/-- The identity matrix has orthonormal columns. -/
theorem isOrthonormalCols_one [Fintype m] [DecidableEq m] :
    IsOrthonormalCols (1 : Matrix m m 𝕜) := by
  simp [IsOrthonormalCols]

/-- An orthonormal-column matrix `U` induces an isometric embedding `U.toEuclideanLin`. -/
theorem IsOrthonormalCols.norm_toEuclideanLin [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r 𝕜} (hU : IsOrthonormalCols U) (x : EuclideanSpace 𝕜 r) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← @inner_self_eq_norm_sq 𝕜, ← @inner_self_eq_norm_sq 𝕜]
  have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    have hadj : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_𝕜 =
        ⟪x, (Uᴴ * U).toEuclideanLin x⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint U]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hUeq : Uᴴ * U = 1 := hU
    rw [hadj, hUeq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  exact congrArg RCLike.re hinner

/-- Low-rank DMD linear operator `Y * V * Sinv * Uᴴ : Matrix m m 𝕜` built from shifted snapshots
`Y`, right singular columns `V`, inverse singular value matrix `Sinv`, and left POD modes `U`. -/
def dmdLowRankOperator [Fintype k] [Fintype r] (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜)
    (Sinv : Matrix r r 𝕜) (U : Matrix m r 𝕜) : Matrix m m 𝕜 :=
  Y * V * Sinv * Uᴴ

/-- Definitional formula for `PaperLib.ReducedOrder.dmdLowRankOperator`. -/
theorem dmdLowRankOperator_def [Fintype k] [Fintype r] (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜)
    (Sinv : Matrix r r 𝕜) (U : Matrix m r 𝕜) :
    dmdLowRankOperator Y V Sinv U = Y * V * Sinv * Uᴴ := by rfl

/-- Reduced POD-projected DMD matrix `Uᴴ * Y * V * Sinv : Matrix r r 𝕜`. -/
def dmdProjectedOperator [Fintype m] [Fintype k] [Fintype r] (U : Matrix m r 𝕜)
    (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜) (Sinv : Matrix r r 𝕜) : Matrix r r 𝕜 :=
  Uᴴ * Y * V * Sinv

/-- Definitional formula for `PaperLib.ReducedOrder.dmdProjectedOperator`. -/
theorem dmdProjectedOperator_def [Fintype m] [Fintype k] [Fintype r] (U : Matrix m r 𝕜)
    (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜) (Sinv : Matrix r r 𝕜) :
    dmdProjectedOperator U Y V Sinv = Uᴴ * Y * V * Sinv := by rfl

/-- Zero snapshot matrix yields `0` low-rank DMD operator. -/
@[simp]
theorem dmdLowRankOperator_zero [Fintype k] [Fintype r] (V : Matrix k r 𝕜) (Sinv : Matrix r r 𝕜)
    (U : Matrix m r 𝕜) :
    dmdLowRankOperator (0 : Matrix m k 𝕜) V Sinv U = 0 := by
  simp [dmdLowRankOperator]

/-- Zero snapshot matrix yields `0` reduced projected DMD matrix. -/
@[simp]
theorem dmdProjectedOperator_zero [Fintype m] [Fintype k] [Fintype r] (U : Matrix m r 𝕜)
    (V : Matrix k r 𝕜) (Sinv : Matrix r r 𝕜) :
    dmdProjectedOperator U (0 : Matrix m k 𝕜) V Sinv = 0 := by
  simp [dmdProjectedOperator]

/-- **POD reduction identity.** When `U` has orthonormal columns (`Uᴴ * U = 1`), the Galerkin
projection `Uᴴ * A * U` of the low-rank DMD operator `A = Y * V * Sinv * Uᴴ` coincides with the
compact `r × r` matrix `dmdProjectedOperator U Y V Sinv = Uᴴ * Y * V * Sinv`. -/
theorem conjTranspose_mul_dmdLowRankOperator_mul [Fintype m] [Fintype k] [Fintype r]
    [DecidableEq r] (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜) (Sinv : Matrix r r 𝕜)
    {U : Matrix m r 𝕜} (hU : IsOrthonormalCols U) :
    Uᴴ * dmdLowRankOperator Y V Sinv U * U = dmdProjectedOperator U Y V Sinv := by
  have hUeq : Uᴴ * U = 1 := hU
  calc Uᴴ * (Y * V * Sinv * Uᴴ) * U
      = Uᴴ * Y * V * Sinv * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * Y * V * Sinv * 1 := by rw [hUeq]
    _ = Uᴴ * Y * V * Sinv := Matrix.mul_one _

/-- **Tu–Rowley–Luchtenburg–Brunton–Kutz exact DMD mode**:
`φ = λ⁻¹ • (Y * V * Sinv) *ᵥ w`. -/
def exactDmdMode [Fintype k] [Fintype r] (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜)
    (Sinv : Matrix r r 𝕜) (lam : 𝕜) (w : r → 𝕜) : m → 𝕜 :=
  lam⁻¹ • (Y * V * Sinv) *ᵥ w

/-- Definitional formula for `PaperLib.ReducedOrder.exactDmdMode`. -/
theorem exactDmdMode_def [Fintype k] [Fintype r] (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜)
    (Sinv : Matrix r r 𝕜) (lam : 𝕜) (w : r → 𝕜) :
    exactDmdMode Y V Sinv lam w = lam⁻¹ • (Y * V * Sinv) *ᵥ w := by rfl

/-- **Exact DMD eigenvector theorem.** If `w` is an eigenvector of
`A_r = dmdProjectedOperator U Y V Sinv` with nonzero eigenvalue `lam ≠ 0`, then
`φ = exactDmdMode Y V Sinv lam w` is an exact eigenvector of `A = dmdLowRankOperator Y V Sinv U`
with the same eigenvalue `lam`, and satisfies `Uᴴ *ᵥ φ = w`. -/
theorem dmdLowRankOperator_mulVec_exactDmdMode [Fintype m] [Fintype k] [Fintype r]
    (U : Matrix m r 𝕜) (Y : Matrix m k 𝕜) (V : Matrix k r 𝕜) (Sinv : Matrix r r 𝕜)
    {lam : 𝕜} (hlam : lam ≠ 0) {w : r → 𝕜}
    (hw : dmdProjectedOperator U Y V Sinv *ᵥ w = lam • w) :
    dmdLowRankOperator Y V Sinv U *ᵥ exactDmdMode Y V Sinv lam w =
        lam • exactDmdMode Y V Sinv lam w ∧
      Uᴴ *ᵥ exactDmdMode Y V Sinv lam w = w := by
  have hproj : Uᴴ *ᵥ exactDmdMode Y V Sinv lam w = w := by
    rw [exactDmdMode_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hassoc : Uᴴ * (Y * V * Sinv) = dmdProjectedOperator U Y V Sinv := by
      simp [dmdProjectedOperator, Matrix.mul_assoc]
    rw [hassoc, hw, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  refine ⟨?_, hproj⟩
  calc dmdLowRankOperator Y V Sinv U *ᵥ exactDmdMode Y V Sinv lam w
      = (Y * V * Sinv) *ᵥ (Uᴴ *ᵥ exactDmdMode Y V Sinv lam w) := by
          rw [dmdLowRankOperator_def, Matrix.mulVec_mulVec]
    _ = (Y * V * Sinv) *ᵥ w := by rw [hproj]
    _ = (lam * lam⁻¹) • ((Y * V * Sinv) *ᵥ w) := by rw [mul_inv_cancel₀ hlam, one_smul]
    _ = lam • exactDmdMode Y V Sinv lam w := by
          rw [exactDmdMode_def, smul_smul]

/-- **Truncated SVD factor realization.** Every matrix `X : Matrix (Fin M) (Fin K) 𝕜` and target
rank `n ≤ min M K` admit orthonormal-column matrices `U_n : Matrix (Fin M) (Fin n) 𝕜` and
`V_n : Matrix (Fin K) (Fin n) 𝕜` whose rank-`n` product `U_n * diagonal σ_n * V_nᴴ` equals
`X.truncatedSVD n` and achieves the Mirsky–Eckart–Young Frobenius tail error. -/
theorem exists_orthonormalCols_truncatedSVD {M K : ℕ} (X : Matrix (Fin M) (Fin K) 𝕜)
    {n : ℕ} (hnM : n ≤ M) (hnK : n ≤ K) :
    ∃ (U : Matrix (Fin M) (Fin n) 𝕜) (V : Matrix (Fin K) (Fin n) 𝕜) (σ : Fin n → ℝ),
      IsOrthonormalCols U ∧ IsOrthonormalCols V ∧
      (∀ i : Fin n, σ i = (X.toEuclideanLin).singularValues i) ∧
      (∀ i : Fin n, 0 ≤ σ i) ∧
      U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ = X.truncatedSVD n ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖X - U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ‖ ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (min K M) ↦ n ≤ (j : ℕ)),
            ((X.toEuclideanLin).singularValues j) ^ 2) := by
  let L := X.toEuclideanLin
  let v := L.rightSingularBasis
  obtain ⟨w, hw⟩ := L.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hK : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin K)) = K := finrank_euclideanSpace_fin
  have hM : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin M)) = M := finrank_euclideanSpace_fin
  let iK : Fin n → Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin K))) :=
    fun j ↦ ⟨j.1, j.2.trans_le (hnK.trans_eq hK.symm)⟩
  let iM : Fin n → Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin M))) :=
    fun j ↦ ⟨j.1, j.2.trans_le (hnM.trans_eq hM.symm)⟩
  let U : Matrix (Fin M) (Fin n) 𝕜 := Matrix.of fun row col ↦ w (iM col) row
  let V : Matrix (Fin K) (Fin n) 𝕜 := Matrix.of fun row col ↦ v (iK col) row
  let σ : Fin n → ℝ := fun j ↦ L.singularValues j
  have hU : IsOrthonormalCols U := by
    rw [isOrthonormalCols_iff]
    ext a b
    have horth := (orthonormal_iff_ite.mp w.orthonormal) (iM a) (iM b)
    have hid : (Uᴴ * U) a b = ⟪w (iM a), w (iM b)⟫_𝕜 := by
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, RCLike.star_def]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hid, horth]
    have hi : iM a = iM b ↔ a = b := by simp [iM, Fin.ext_iff]
    simp [hi, Matrix.one_apply]
  have hV : IsOrthonormalCols V := by
    rw [isOrthonormalCols_iff]
    ext a b
    have horth := (orthonormal_iff_ite.mp v.orthonormal) (iK a) (iK b)
    have hid : (Vᴴ * V) a b = ⟪v (iK a), v (iK b)⟫_𝕜 := by
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, RCLike.star_def]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hid, horth]
    have hi : iK a = iK b ↔ a = b := by simp [iK, Fin.ext_iff]
    simp [hi, Matrix.one_apply]
  have heq : U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ = X.truncatedSVD n := by
    refine Matrix.toEuclideanLin.injective ?_
    ext x row
    have hbasis : ∀ p : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin K))),
        (U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ).toEuclideanLin (v p) =
          (X.truncatedSVD n).toEuclideanLin (v p) := by
      intro p
      have htr : (X.truncatedSVD n).toEuclideanLin (v p) =
          L ((v.spanIndices {i | (i : ℕ) < n}).starProjection (v p)) := by
        rw [Matrix.truncatedSVD_def]
        simp [L, v]
      rw [htr]
      have hmul_v : (U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ).toEuclideanLin (v p) =
          ∑ q : Fin n, ((σ q : 𝕜) * ⟪v (iK q), v p⟫_𝕜) • w (iM q) := by
        ext row'
        have hVvp : (Vᴴ).toEuclideanLin (v p) =
            WithLp.toLp 2 fun q : Fin n ↦ ⟪v (iK q), v p⟫_𝕜 := by
          ext q
          simp only [V, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.conjTranspose_apply, Matrix.of_apply, WithLp.ofLp_toLp, PiLp.inner_apply,
            RCLike.inner_apply, RCLike.star_def]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
        simp only [LinearMap.comp_apply]
        change (U.toEuclideanLin ((Matrix.diagonal fun i ↦ (σ i : 𝕜)).toEuclideanLin
          ((Vᴴ).toEuclideanLin (v p)))) row' = _
        rw [hVvp]
        have hsum_row :
            (∑ q : Fin n, ((σ q : 𝕜) * ⟪v (iK q), v p⟫_𝕜) • w (iM q)) row' =
              ∑ q : Fin n, ((σ q : 𝕜) * ⟪v (iK q), v p⟫_𝕜) * w (iM q) row' := by
          classical
          induction Finset.univ (α := Fin n) using Finset.induction with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_row]
        simp only [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, WithLp.ofLp_toLp, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      rw [hmul_v]
      by_cases hp : (p : ℕ) < n
      · let q₀ : Fin n := ⟨p.1, hp⟩
        have hvp : v p ∈ v.spanIndices {i | (i : ℕ) < n} := v.mem_spanIndices_of_mem hp
        rw [Submodule.starProjection_eq_self_iff.mpr hvp, L.apply_rightSingularBasis]
        rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        · have hiK : iK q₀ = p := Fin.ext rfl
          have hself : ⟪v p, v p⟫_𝕜 = 1 := by simp
          rw [hiK, hself, mul_one]
          by_cases hσ0 : L.singularValues p = 0
          · simp [σ, q₀, hσ0]
          · exact hw p (iM q₀) rfl hσ0 ▸ rfl
        · have hne' : iK q ≠ p := fun heq' ↦
            hne (Fin.ext (@congrArg _ _ (iK q) p Fin.val heq'))
          rw [v.orthonormal.inner_eq_zero hne', mul_zero, zero_smul]
      · have horth : v p ∈ (v.spanIndices {i | (i : ℕ) < n})ᗮ :=
          v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem (s := {i | (i : ℕ) < n}ᶜ) hp
        rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr horth, map_zero]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hne' : iK q ≠ p := fun heq' ↦ hp (heq' ▸ q.2)
        rw [v.orthonormal.inner_eq_zero hne', mul_zero, zero_smul]
    have hgoal : (U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ).toEuclideanLin x =
        (X.truncatedSVD n).toEuclideanLin x := by
      conv_lhs => rw [← v.sum_repr' x]
      conv_rhs => rw [← v.sum_repr' x]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun p _ ↦ congrArg _ (hbasis p)
    exact congrArg (fun z : EuclideanSpace 𝕜 (Fin M) ↦ z row) hgoal
  refine ⟨U, V, σ, hU, hV, fun _ ↦ rfl, fun i ↦ L.singularValues_nonneg i, heq, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  have hfrob := X.frobenius_norm_sub_truncatedSVD_sq n
  rw [← heq] at hfrob
  rw [hfrob]
  let e : Fin (min (Fintype.card (Fin K)) (Fintype.card (Fin M))) ≃ Fin (min K M) :=
    finCongr (by simp)
  refine Finset.sum_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun a _ b _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, ?_, by simp⟩) (fun j _ ↦ ?_)
  · simpa [e] using hj
  · simpa [e] using hb
  · simp [e]

end LowRankDmd

/-! ### 4. Continuous-Time Modal DMD Reconstruction -/

section ModalDmd

variable {m r : Type*}

/-- Continuous-time modal coefficients `j ↦ exp((log(λ_j) / Δt) * t) * b_j` over `ℂ`. -/
noncomputable def dmdModalCoeffs (eigs : r → ℂ) (dt : ℝ) (amps : EuclideanSpace ℂ r)
    (t : ℝ) : EuclideanSpace ℂ r :=
  WithLp.toLp 2 fun j ↦ Complex.exp ((Complex.log (eigs j) / (dt : ℂ)) * (t : ℂ)) * amps j

/-- Continuous-time modal DMD reconstruction `modes * exp(Ω t) b` in `EuclideanSpace ℂ m`,
where `modes` has DMD modes as its columns (e.g. `U * W`). -/
noncomputable def dmdModalEval [Fintype r] [DecidableEq r] (modes : Matrix m r ℂ) (eigs : r → ℂ)
    (dt : ℝ) (amps : EuclideanSpace ℂ r) (t : ℝ) : EuclideanSpace ℂ m :=
  modes.toEuclideanLin (dmdModalCoeffs eigs dt amps t)

/-- Definitional formula for `PaperLib.ReducedOrder.dmdModalCoeffs`. -/
theorem dmdModalCoeffs_def (eigs : r → ℂ) (dt : ℝ) (amps : EuclideanSpace ℂ r) (t : ℝ) :
    dmdModalCoeffs eigs dt amps t =
      WithLp.toLp 2 fun j ↦ Complex.exp ((Complex.log (eigs j) / (dt : ℂ)) * (t : ℂ)) * amps j :=
  by rfl

/-- Definitional formula for `PaperLib.ReducedOrder.dmdModalEval`. -/
theorem dmdModalEval_def [Fintype r] [DecidableEq r] (modes : Matrix m r ℂ) (eigs : r → ℂ)
    (dt : ℝ) (amps : EuclideanSpace ℂ r) (t : ℝ) :
    dmdModalEval modes eigs dt amps t = modes.toEuclideanLin (dmdModalCoeffs eigs dt amps t) :=
  by rfl

/-- At `t = 0`, `dmdModalCoeffs` equals the amplitude vector `amps`. -/
@[simp, grind =]
theorem dmdModalCoeffs_zero (eigs : r → ℂ) (dt : ℝ) (amps : EuclideanSpace ℂ r) :
    dmdModalCoeffs eigs dt amps 0 = amps := by
  ext j
  simp [dmdModalCoeffs]

/-- At `t = 0`, `dmdModalEval` reduces to `modes.toEuclideanLin amps`. -/
@[simp, grind =]
theorem dmdModalEval_zero [Fintype r] [DecidableEq r] (modes : Matrix m r ℂ) (eigs : r → ℂ)
    (dt : ℝ) (amps : EuclideanSpace ℂ r) :
    dmdModalEval modes eigs dt amps 0 = modes.toEuclideanLin amps := by
  rw [dmdModalEval_def, dmdModalCoeffs_zero]

/-- **Initial-condition recovery at `t = 0`.** If `amps = modes.pinv.toEuclideanLin x₀` and `x₀`
lies in `LinearMap.range modes.toEuclideanLin`, then `dmdModalEval modes eigs dt amps 0 = x₀`. -/
theorem dmdModalEval_zero_pinv [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    (modes : Matrix m r ℂ) (eigs : r → ℂ) (dt : ℝ) {x₀ : EuclideanSpace ℂ m}
    (hx₀ : x₀ ∈ LinearMap.range modes.toEuclideanLin) :
    dmdModalEval modes eigs dt (modes.pinv.toEuclideanLin x₀) 0 = x₀ := by
  obtain ⟨z, rfl⟩ := hx₀
  rw [dmdModalEval_zero]
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- **Discrete-time spectral propagator equivalence.** If `dt ≠ 0`, `eigs j ≠ 0` for all `j`, and
`A_r * W = W * diagonal eigs` (eigendecomposition of the reduced operator `A_r`), then at every
discrete sample time `t = k * dt`, `dmdModalEval (U * W) eigs dt amps (k * dt)` reproduces
`(U * A_r ^ k * W).toEuclideanLin amps`. -/
theorem dmdModalEval_nat_mul_dt [Fintype r] [DecidableEq r] (U : Matrix m r ℂ)
    {A_r W : Matrix r r ℂ} {eigs : r → ℂ} (hAW : A_r * W = W * Matrix.diagonal eigs)
    (heigs : ∀ j, eigs j ≠ 0) {dt : ℝ} (hdt : dt ≠ 0) (amps : EuclideanSpace ℂ r) (k : ℕ) :
    dmdModalEval (U * W) eigs dt amps ((k : ℝ) * dt) =
      U.toEuclideanLin ((A_r ^ k).toEuclideanLin (W.toEuclideanLin amps)) := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hpow_diag : ∀ n : ℕ, A_r ^ n * W = W * Matrix.diagonal (fun j ↦ eigs j ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc A_r ^ (n + 1) * W
            = A_r ^ n * (A_r * W) := by rw [pow_succ, Matrix.mul_assoc]
          _ = A_r ^ n * (W * Matrix.diagonal eigs) := by rw [hAW]
          _ = (A_r ^ n * W) * Matrix.diagonal eigs := by rw [Matrix.mul_assoc]
          _ = W * (Matrix.diagonal (fun j ↦ eigs j ^ n) * Matrix.diagonal eigs) := by
                rw [ih, Matrix.mul_assoc]
          _ = W * Matrix.diagonal (fun j ↦ eigs j ^ (n + 1)) := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2
  have hcoeff : dmdModalCoeffs eigs dt amps ((k : ℝ) * dt) =
      (Matrix.diagonal fun j ↦ eigs j ^ k).toEuclideanLin amps := by
    ext j
    have hexp : Complex.exp ((Complex.log (eigs j) / (dt : ℂ)) * (((k : ℝ) * dt : ℝ) : ℂ)) =
        eigs j ^ k := by
      push_cast
      rw [show (Complex.log (eigs j) / (dt : ℂ)) * ((k : ℂ) * (dt : ℂ)) =
          (k : ℂ) * Complex.log (eigs j) by field_simp [hdtC],
        Complex.exp_nat_mul, Complex.exp_log (heigs j)]
    simp only [dmdModalCoeffs_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, WithLp.ofLp_toLp]
    rw [hexp]
  rw [dmdModalEval_def, hcoeff]
  have hlin : (U * W).toEuclideanLin ((Matrix.diagonal fun j ↦ eigs j ^ k).toEuclideanLin amps) =
      U.toEuclideanLin ((W * Matrix.diagonal fun j ↦ eigs j ^ k).toEuclideanLin amps) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hlin, ← hpow_diag k]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- **Positive-real eigenvalue reduction.** When all eigenvalues `lam j > 0` are strictly positive
reals, each modal frequency `(Complex.log (lam j : ℂ)) / dt` coincides with the real frequency
`(Real.log (lam j) / dt : ℂ)`. -/
theorem dmdModalEval_real_of_pos [Fintype r] [DecidableEq r] (modes : Matrix m r ℝ) {lam : r → ℝ}
    (hlam : ∀ j, 0 < lam j) (dt : ℝ) (amps : EuclideanSpace ℝ r) (t : ℝ) :
    dmdModalEval (modes.map (algebraMap ℝ ℂ)) (fun j ↦ (lam j : ℂ)) dt
        (WithLp.toLp 2 fun j ↦ (amps j : ℂ)) t =
      WithLp.toLp 2 fun i ↦
        ((modes *ᵥ (fun j ↦ Real.exp ((Real.log (lam j) / dt) * t) * amps j)) i : ℂ) := by
  ext i
  have hlog : ∀ j, Complex.log (lam j : ℂ) = (Real.log (lam j) : ℂ) := fun j ↦
    (Complex.ofReal_log (hlam j).le).symm
  simp only [dmdModalEval_def, dmdModalCoeffs_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, WithLp.ofLp_toLp, Complex.coe_algebraMap]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hlog, ← Complex.ofReal_div, ← Complex.ofReal_mul]

end ModalDmd

/-! ### 5. Snapshot Orthogonality Barrier and Witnesses -/

section OrthogonalityBarrier

variable {𝕜 m k r : Type*} [RCLike 𝕜] [Fintype m] [Fintype k] [DecidableEq k]
  [Fintype r] [DecidableEq r]

private lemma euclideanSpace_eq_sum_single {𝕜' ι : Type*} [RCLike 𝕜'] [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace 𝕜' ι) :
    v = ∑ j : ι, v j • EuclideanSpace.single j (1 : 𝕜') := by
  ext j
  have hsum : ∀ s : Finset ι,
      (∑ i ∈ s, v i • EuclideanSpace.single i (1 : 𝕜')) j =
        ∑ i ∈ s, (v i • EuclideanSpace.single i (1 : 𝕜')) j := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  simp [PiLp.single_apply]

/-- **Snapshot orthogonality barrier.** If a target state `y : EuclideanSpace 𝕜 m` is orthogonal to
every column of a snapshot matrix `S : Matrix m k 𝕜`, and every column of a reduced basis `U` lies
in `LinearMap.range S.toEuclideanLin`, then `y` is orthogonal to `LinearMap.range U.toEuclideanLin`.
Hence every reduced prediction `z = U * c` satisfies `‖y‖ ≤ ‖y - z‖`, giving at least `100%`
relative error whenever `y ≠ 0`. -/
theorem norm_le_norm_sub_of_orthogonal_cols {S : Matrix m k 𝕜} {U : Matrix m r 𝕜}
    {y : EuclideanSpace 𝕜 m}
    (horth : ∀ j : k, ⟪y, WithLp.toLp 2 (S.col j)⟫_𝕜 = 0)
    (hU : ∀ j : r, WithLp.toLp 2 (U.col j) ∈ LinearMap.range S.toEuclideanLin)
    (z : EuclideanSpace 𝕜 r) :
    ‖y‖ ≤ ‖y - U.toEuclideanLin z‖ := by
  have horth_rangeS : ∀ v ∈ LinearMap.range S.toEuclideanLin, ⟪y, v⟫_𝕜 = 0 := by
    rintro _ ⟨w, rfl⟩
    rw [euclideanSpace_eq_sum_single w, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, inner_smul_right]
    have hcol : S.toEuclideanLin (EuclideanSpace.single j (1 : 𝕜)) = WithLp.toLp 2 (S.col j) := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.col_apply]
    rw [hcol, horth j, mul_zero]
  have hyz : ⟪y, U.toEuclideanLin z⟫_𝕜 = 0 := by
    have hmem : U.toEuclideanLin z ∈ LinearMap.range S.toEuclideanLin := by
      rw [euclideanSpace_eq_sum_single z, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hcolU : U.toEuclideanLin (EuclideanSpace.single j (1 : 𝕜)) =
          WithLp.toLp 2 (U.col j) := by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.col_apply]
      rw [hcolU]
      exact hU j
    exact horth_rangeS _ hmem
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpyth : ‖y - U.toEuclideanLin z‖ ^ 2 = ‖y‖ ^ 2 + ‖U.toEuclideanLin z‖ ^ 2 := by
    rw [sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _
        (by rw [inner_neg_right, hyz, neg_zero]),
      norm_neg, ← sq, ← sq]
  linarith [sq_nonneg ‖U.toEuclideanLin z‖]

private theorem exists_dmd_exact_recovery_witness :
    ∃ (L X Y : Matrix (Fin 2) (Fin 2) ℝ),
      L ≠ 0 ∧ Function.Surjective X.toEuclideanLin ∧
      Y = L * X ∧ dmdBestFitOperator Y X = L ∧ L ≠ 1 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
  have hsurj : Function.Surjective (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := fun y ↦
    ⟨y, by simp [Matrix.toEuclideanLin]⟩
  refine ⟨L, 1, L * 1, fun h ↦ by simpa [L] using congrArg (fun M ↦ M 0 0) h, hsurj, rfl,
    dmdBestFitOperator_eq_of_surjective rfl hsurj,
    fun h ↦ by simpa [L] using congrArg (fun M ↦ M 0 0) h⟩

private theorem exists_dmd_orthogonal_barrier_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ)
      (y : EuclideanSpace ℝ (Fin 2)),
      y ≠ 0 ∧ (∀ j : Fin 2, ⟪y, WithLp.toLp 2 (S.col j)⟫_ℝ = 0) ∧
      (∀ j : Fin 1, WithLp.toLp 2 (U.col j) ∈ LinearMap.range S.toEuclideanLin) ∧
      ∀ z : EuclideanSpace ℝ (Fin 1), 1 ≤ ‖y - U.toEuclideanLin z‖ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![0, 0]]
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hy0 : y ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [y] at h1
  have horth : ∀ j : Fin 2, ⟪y, WithLp.toLp 2 (S.col j)⟫_ℝ = 0 := fun j ↦ by
    fin_cases j <;> simp [y, S, PiLp.inner_apply]
  have hU : ∀ j : Fin 1, WithLp.toLp 2 (U.col j) ∈ LinearMap.range S.toEuclideanLin := fun j ↦ by
    fin_cases j
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    ext i
    fin_cases i <;> simp [S, U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.col_apply]
  refine ⟨S, U, y, hy0, horth, hU, fun z ↦ ?_⟩
  have hyn : (1 : ℝ) = ‖y‖ := by simp [y]
  rw [hyn]
  exact norm_le_norm_sub_of_orthogonal_cols horth hU z

end OrthogonalityBarrier

end PaperLib.ReducedOrder
