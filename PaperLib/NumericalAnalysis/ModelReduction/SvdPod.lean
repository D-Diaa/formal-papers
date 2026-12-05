module

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# SVD Coordinates, Spatial Covariance, and Reduced-Coordinate Projection for POD

Bridges Sirovich snapshot POD (`PaperLib.NumericalAnalysis.ModelReduction.Snapshots`) to matrix
SVD coordinates, spatial covariance `X * Xᵀ`, and reduced-coordinate projection `(Pᵀ * P)⁻¹ * Pᵀ`:

1. **Snapshot matrix & spatial covariance `X * Xᵀ`**: `snapshotCols` embeds columns of
   `X : Matrix (Fin d) (Fin c) ℝ` in `EuclideanSpace ℝ (Fin d)`, proving
   `(c : ℝ) • snapshotCorrelationMatrix (snapshotCols X) = Xᵀ * X`, `IsSymm`/`PosSemidef` of
   `spatialCovMatrix X := X * Xᵀ`, and lifting `μ`-eigenvectors `z` of `Xᵀ * X` (`0 < μ`) to unit
   `μ`-eigenvectors `(Real.sqrt μ)⁻¹ • X *ᵥ z` of `X * Xᵀ` matching `snapshotPodMode`.
2. **SVD relation (`Yᵀ * X * Z = Σ`) & POD optimality**: constructs `svdRightMatrix`,
   `svdLeftMode`, `svdLeftMatrix`, and `svdSigmaMatrix` from any correlation eigensystem `(σ, a)`
   of `snapshotCols X`, proving `Z ∈ orthogonalGroup`, spatial eigenpairs/orthonormality,
   `Y_lᵀ * X * Z = Σ_l`, `X = Y_c * Σ_c * Zᵀ`, and best-rank-`l` Euclidean POD optimality.
3. **Reduced-coordinate projection `(Pᵀ * P)⁻¹ * Pᵀ`**: defines `podCoordProj` and
   `podCoordProjCLM`, proves `podCoordProj_eq_transpose_mulVec` (`Pᵀ * P = 1`), full-column-rank
   equivalences, orthogonal projection onto `LinearMap.range P.mulVecLin`, optimality, and
   continuity / Lipschitz continuity.
4. **Concrete `Fin 2` / `Fin 3` witnesses**: `Fin 3 × Fin 2` SVD/covariance and `podCoordProj`
   witnesses plus rank-deficient (`P = 0`) vs full-column-rank separation.

## Main declarations

- `PaperLib.ReducedOrder.snapshotCols`, `PaperLib.ReducedOrder.inner_snapshotCols`,
  `PaperLib.ReducedOrder.sum_smul_snapshotCols`,
  `PaperLib.ReducedOrder.smul_snapshotCorrelationMatrix_snapshotCols`,
  `PaperLib.ReducedOrder.snapshotCorrelationMatrix_snapshotCols_eq`,
  `PaperLib.ReducedOrder.spatialCovMatrix`,
  `PaperLib.ReducedOrder.isSymm_spatialCovMatrix`,
  `PaperLib.ReducedOrder.posSemidef_spatialCovMatrix`,
  `PaperLib.ReducedOrder.smul_snapshotPodOperator_snapshotCols`,
  `PaperLib.ReducedOrder.spatialCovMatrix_mulVec_of_transpose_mul`,
  `PaperLib.ReducedOrder.norm_toLp_inv_sqrt_smul_mulVec`,
  `PaperLib.ReducedOrder.toLp_inv_sqrt_smul_mulVec_eq_snapshotPodMode_of_mulVec`.
- `PaperLib.ReducedOrder.svdRightMatrix`, `PaperLib.ReducedOrder.svdLeftMode`,
  `PaperLib.ReducedOrder.svdLeftMatrix`,
  `PaperLib.ReducedOrder.svdSigmaMatrix`,
  `PaperLib.ReducedOrder.svdRightMatrix_mem_orthogonalGroup`,
  `PaperLib.ReducedOrder.spatialCovMatrix_mulVec_svdLeftMode`,
  `PaperLib.ReducedOrder.transpose_svdLeftMatrix_mul_self`,
  `PaperLib.ReducedOrder.orthonormal_toLp_svdLeftMode`,
  `PaperLib.ReducedOrder.svdLeftMode_dotProduct_mulVec`,
  `PaperLib.ReducedOrder.transpose_svdLeftMatrix_mul_mul_svdRightMatrix`,
  `PaperLib.ReducedOrder.eq_svdLeftMatrix_mul_svdSigmaMatrix_mul_transpose`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_svdLeftMode_sq`,
  `PaperLib.ReducedOrder.sum_norm_sub_podProject_svdLeftMode_sq_le`,
  `PaperLib.ReducedOrder.sum_norm_sub_sum_inner_svdLeftMode_sq_le`.
- `PaperLib.ReducedOrder.podCoordProj`, `PaperLib.ReducedOrder.podCoordProjCLM`,
  `PaperLib.ReducedOrder.continuous_podCoordProj`,
  `PaperLib.ReducedOrder.lipschitzWith_podCoordProjCLM`,
  `PaperLib.ReducedOrder.lipschitzWith_podCoordProj`,
  `PaperLib.ReducedOrder.podCoordProj_eq_transpose_mulVec`,
  `PaperLib.ReducedOrder.posDef_transpose_mul_self_iff_mulVec_injective`,
  `PaperLib.ReducedOrder.isUnit_det_transpose_mul_self_iff_mulVec_injective`,
  `PaperLib.ReducedOrder.dotProduct_sub_mulVec_podCoordProj`,
  `PaperLib.ReducedOrder.inner_toLp_sub_mulVec_podCoordProj`,
  `PaperLib.ReducedOrder.starProjection_range_mulVecLin_eq`,
  `PaperLib.ReducedOrder.norm_toLp_sub_mulVec_podCoordProj_le`.
- `PaperLib.ReducedOrder.svd_pod_witness_fin_three_fin_two`,
  `PaperLib.ReducedOrder.podCoordProj_witness_fin_three_fin_two`.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

private lemma mulVec_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u v : κ → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-! ### 1. Snapshot Matrix, Correlation Matrix, and Spatial Covariance `X * Xᵀ` -/

section SnapshotSpatialCov

variable {d c : ℕ}

/-- Embeds column `j : Fin c` of `X : Matrix (Fin d) (Fin c) ℝ` in `EuclideanSpace ℝ (Fin d)`. -/
def snapshotCols (X : Matrix (Fin d) (Fin c) ℝ) : Fin c → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ X i j)

/-- Definitional unfolding of `PaperLib.ReducedOrder.snapshotCols`. -/
theorem snapshotCols_def (X : Matrix (Fin d) (Fin c) ℝ) :
    snapshotCols X = fun j ↦ WithLp.toLp 2 (fun i ↦ X i j) := by rfl

@[simp, grind =] theorem snapshotCols_apply (X : Matrix (Fin d) (Fin c) ℝ) (j : Fin c) (i : Fin d) :
    snapshotCols X j i = X i j := by rfl

@[simp, grind =] theorem snapshotCols_zero :
    snapshotCols (0 : Matrix (Fin d) (Fin c) ℝ) = 0 := by ext j i; simp [snapshotCols_apply]

/-- The Euclidean inner product of two snapshot columns equals the `(j₁, j₂)` entry of `Xᵀ * X`. -/
theorem inner_snapshotCols (X : Matrix (Fin d) (Fin c) ℝ) (j₁ j₂ : Fin c) :
    ⟪snapshotCols X j₁, snapshotCols X j₂⟫_ℝ = (Xᵀ * X) j₁ j₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, snapshotCols_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Linear combinations of `snapshotCols X` match `WithLp.toLp 2 (X *ᵥ z)`. -/
theorem sum_smul_snapshotCols (X : Matrix (Fin d) (Fin c) ℝ) (z : Fin c → ℝ) :
    ∑ m : Fin c, z m • snapshotCols X m = WithLp.toLp 2 (X *ᵥ z) := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  change (∑ m : Fin c, z m • snapshotCols X m).ofLp i = ∑ m : Fin c, X i m * z m
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, snapshotCols_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Scaling `snapshotCorrelationMatrix (snapshotCols X)` by `c` recovers `Xᵀ * X`. -/
theorem smul_snapshotCorrelationMatrix_snapshotCols (X : Matrix (Fin d) (Fin c) ℝ) :
    (c : ℝ) • snapshotCorrelationMatrix (snapshotCols X) = Xᵀ * X := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · ext i j; exact Fin.elim0 i
  · have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, snapshotCorrelationMatrix_apply,
      inner_snapshotCols, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]

/-- The Sirovich correlation matrix of `snapshotCols X` equals `(c : ℝ)⁻¹ • (Xᵀ * X)`. -/
theorem snapshotCorrelationMatrix_snapshotCols_eq (X : Matrix (Fin d) (Fin c) ℝ) :
    snapshotCorrelationMatrix (snapshotCols X) = (c : ℝ)⁻¹ • (Xᵀ * X) := by
  ext i j
  simp only [snapshotCorrelationMatrix_apply, inner_snapshotCols, Matrix.smul_apply, smul_eq_mul]

/-- Eigenpair equivalence between `snapshotCorrelationMatrix (snapshotCols X)` and `Xᵀ * X` when
`0 < c`. -/
theorem snapshotCorrelationMatrix_mulVec_iff_transpose_mul (hc : 0 < c)
    (X : Matrix (Fin d) (Fin c) ℝ) (z : Fin c → ℝ) (lam : ℝ) :
    snapshotCorrelationMatrix (snapshotCols X) *ᵥ z = lam • z ↔
      (Xᵀ * X) *ᵥ z = ((c : ℝ) * lam) • z := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [← smul_snapshotCorrelationMatrix_snapshotCols X, Matrix.smul_mulVec]
  refine ⟨fun h ↦ by rw [h, smul_smul], fun h ↦ ?_⟩
  have hinv := congrArg ((c : ℝ)⁻¹ • ·) h
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, one_smul] using hinv

/-- The spatial covariance matrix `X * Xᵀ : Matrix (Fin d) (Fin d) ℝ`. -/
def spatialCovMatrix (X : Matrix (Fin d) (Fin c) ℝ) : Matrix (Fin d) (Fin d) ℝ := X * Xᵀ

/-- Definitional unfolding of `PaperLib.ReducedOrder.spatialCovMatrix`. -/
theorem spatialCovMatrix_def (X : Matrix (Fin d) (Fin c) ℝ) : spatialCovMatrix X = X * Xᵀ := by rfl

@[simp, grind =] theorem spatialCovMatrix_zero :
    spatialCovMatrix (0 : Matrix (Fin d) (Fin c) ℝ) = 0 := by simp [spatialCovMatrix_def]

@[simp, grind =] theorem spatialCovMatrix_apply (X : Matrix (Fin d) (Fin c) ℝ) (i j : Fin d) :
    spatialCovMatrix X i j = ∑ k : Fin c, X i k * X j k := by
  simp [spatialCovMatrix_def, Matrix.mul_apply]

/-- Symmetry of `spatialCovMatrix X`. -/
theorem isSymm_spatialCovMatrix (X : Matrix (Fin d) (Fin c) ℝ) : (spatialCovMatrix X).IsSymm := by
  rw [spatialCovMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Hermiticity of `spatialCovMatrix X`. -/
theorem isHermitian_spatialCovMatrix (X : Matrix (Fin d) (Fin c) ℝ) :
    (spatialCovMatrix X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_spatialCovMatrix X).eq

/-- Positive semidefiniteness of `spatialCovMatrix X`. -/
theorem posSemidef_spatialCovMatrix (X : Matrix (Fin d) (Fin c) ℝ) :
    (spatialCovMatrix X).PosSemidef := by
  rw [spatialCovMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose X

/-- Scaling `snapshotPodOperator (snapshotCols X)` by `c` recovers `spatialCovMatrix X *ᵥ v`. -/
theorem smul_snapshotPodOperator_snapshotCols (X : Matrix (Fin d) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (c : ℝ) • snapshotPodOperator (snapshotCols X) v =
      WithLp.toLp 2 (spatialCovMatrix X *ᵥ v.ofLp) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · ext i; simp [Matrix.mulVec, dotProduct]
  · have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    ext i
    simp only [snapshotPodOperator_def, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
      spatialCovMatrix_def, Matrix.mulVec, dotProduct]
    change (∑ m : Fin c, ⟪snapshotCols X m, v⟫_ℝ • snapshotCols X m).ofLp i =
      ∑ k : Fin d, (X * Xᵀ) i k * v.ofLp k
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, snapshotCols_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lifting a `μ`-eigenvector `z` of `Xᵀ * X` gives a `μ`-eigenvector
`(Real.sqrt μ)⁻¹ • (X *ᵥ z)` of `spatialCovMatrix X`. -/
theorem spatialCovMatrix_mulVec_of_transpose_mul {X : Matrix (Fin d) (Fin c) ℝ} {z : Fin c → ℝ}
    {μ : ℝ} (hz : (Xᵀ * X) *ᵥ z = μ • z) :
    spatialCovMatrix X *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ z)) =
      μ • ((Real.sqrt μ)⁻¹ • (X *ᵥ z)) := by
  rw [spatialCovMatrix_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec z X (Xᵀ * X), hz, Matrix.mulVec_smul, smul_comm]

/-- Squared Euclidean norm preservation under eigenvector lifting when `0 < μ`. -/
theorem dotProduct_inv_sqrt_smul_mulVec {X : Matrix (Fin d) (Fin c) ℝ} {z : Fin c → ℝ} {μ : ℝ}
    (hz : (Xᵀ * X) *ᵥ z = μ • z) (hμ : 0 < μ) :
    ((Real.sqrt μ)⁻¹ • (X *ᵥ z)) ⬝ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ z)) = z ⬝ᵥ z := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  calc ((Real.sqrt μ)⁻¹ • (X *ᵥ z)) ⬝ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ z))
      = (Real.sqrt μ)⁻¹ ^ 2 * ((X *ᵥ z) ⬝ᵥ (X *ᵥ z)) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    _ = μ⁻¹ * (z ⬝ᵥ ((Xᵀ * X) *ᵥ z)) := by rw [inv_pow, hsq, mulVec_dotProduct_mulVec]
    _ = μ⁻¹ * (μ * (z ⬝ᵥ z)) := by rw [hz, dotProduct_smul, smul_eq_mul]
    _ = z ⬝ᵥ z := by rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]

/-- Unit norm in `EuclideanSpace ℝ (Fin d)` of the lifted eigenvector when `0 < μ` and
`z ⬝ᵥ z = 1`. -/
theorem norm_toLp_inv_sqrt_smul_mulVec {X : Matrix (Fin d) (Fin c) ℝ} {z : Fin c → ℝ} {μ : ℝ}
    (hz : (Xᵀ * X) *ᵥ z = μ • z) (hμ : 0 < μ) (hz1 : z ⬝ᵥ z = 1) :
    ‖WithLp.toLp 2 ((Real.sqrt μ)⁻¹ • (X *ᵥ z))‖ = 1 := by
  have hnorm_sq : ‖WithLp.toLp 2 ((Real.sqrt μ)⁻¹ • (X *ᵥ z))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]
    exact (dotProduct_inv_sqrt_smul_mulVec hz hμ).trans hz1
  nlinarith [norm_nonneg (WithLp.toLp 2 ((Real.sqrt μ)⁻¹ • (X *ᵥ z)))]

/-- Identifying `WithLp.toLp 2 ((Real.sqrt (c * σ j))⁻¹ • (X *ᵥ a j))` with
`snapshotPodMode (snapshotCols X) σ a j`. -/
theorem toLp_inv_sqrt_smul_mulVec_eq_snapshotPodMode (X : Matrix (Fin d) (Fin c) ℝ)
    (σ : Fin c → ℝ) (a : Fin c → Fin c → ℝ) (j : Fin c) :
    WithLp.toLp 2 ((Real.sqrt ((c : ℝ) * σ j))⁻¹ • (X *ᵥ a j)) =
      snapshotPodMode (snapshotCols X) σ a j := by
  rw [snapshotPodMode_def, sum_smul_snapshotCols]; rfl

/-- For a correlation eigensystem `(σ, a)` with `0 < c`, if `(Xᵀ * X) *ᵥ a j = μ • a j`, then
`WithLp.toLp 2 ((Real.sqrt μ)⁻¹ • (X *ᵥ a j)) = snapshotPodMode (snapshotCols X) σ a j`. -/
theorem toLp_inv_sqrt_smul_mulVec_eq_snapshotPodMode_of_mulVec (hc : 0 < c)
    {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ} {j : Fin c} {μ : ℝ}
    (heig : IsCorrelationEigenSystem (snapshotCols X) σ a) (hz : (Xᵀ * X) *ᵥ a j = μ • a j) :
    WithLp.toLp 2 ((Real.sqrt μ)⁻¹ • (X *ᵥ a j)) = snapshotPodMode (snapshotCols X) σ a j := by
  have heig' := (isCorrelationEigenSystem_iff _ _ _).mp heig
  have hmul : (Xᵀ * X) *ᵥ a j = ((c : ℝ) * σ j) • a j :=
    (snapshotCorrelationMatrix_mulVec_iff_transpose_mul hc X (a j) (σ j)).mp (heig'.2.2.2 j)
  have hdiff : (μ - (c : ℝ) * σ j) • a j = 0 := by rw [sub_smul, ← hz, hmul, sub_self]
  have hne : a j ≠ 0 := fun h0 ↦ by have hdot := heig'.2.2.1 j j; simp [h0] at hdot
  have hμ : μ = (c : ℝ) * σ j := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)
  rw [hμ, toLp_inv_sqrt_smul_mulVec_eq_snapshotPodMode]

end SnapshotSpatialCov

/-! ### 2. SVD Matrix Factorization (`Yᵀ * X * Z = Σ`) and Euclidean POD Optimality -/

section SvdFactorization

/-- Right singular orthogonal matrix `Z : Matrix (Fin c) (Fin c) ℝ` with columns `a j`. -/
def svdRightMatrix {c : ℕ} (a : Fin c → Fin c → ℝ) : Matrix (Fin c) (Fin c) ℝ :=
  Matrix.of fun m j ↦ a j m

/-- Definitional unfolding of `PaperLib.ReducedOrder.svdRightMatrix`. -/
theorem svdRightMatrix_def {c : ℕ} (a : Fin c → Fin c → ℝ) :
    svdRightMatrix a = Matrix.of fun m j ↦ a j m := by rfl

@[simp, grind =] theorem svdRightMatrix_apply {c : ℕ} (a : Fin c → Fin c → ℝ) (m j : Fin c) :
    svdRightMatrix a m j = a j m := by rfl

/-- The `j`-th column vector of `svdRightMatrix a` is `a j`. -/
theorem svdRightMatrix_mulVec_single {c : ℕ} (a : Fin c → Fin c → ℝ) (j : Fin c) :
    svdRightMatrix a *ᵥ Pi.single j 1 = a j := by ext m; simp [Matrix.mulVec_single]

/-- The `i`-th spatial POD mode `(Real.sqrt (c * σ i))⁻¹ • (X *ᵥ a i)` in `Fin d → ℝ`. -/
noncomputable def svdLeftMode {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ) (σ : Fin c → ℝ)
    (a : Fin c → Fin c → ℝ) (i : Fin c) : Fin d → ℝ :=
  (Real.sqrt ((c : ℝ) * σ i))⁻¹ • (X *ᵥ a i)

/-- Definitional unfolding of `PaperLib.ReducedOrder.svdLeftMode`. -/
theorem svdLeftMode_def {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ) (σ : Fin c → ℝ)
    (a : Fin c → Fin c → ℝ) (i : Fin c) :
    svdLeftMode X σ a i = (Real.sqrt ((c : ℝ) * σ i))⁻¹ • (X *ᵥ a i) := by rfl

/-- The `Fin d × Fin l` matrix `Y_l` of leading `l` spatial POD modes (`l ≤ c`). -/
noncomputable def svdLeftMatrix {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ) (σ : Fin c → ℝ)
    (a : Fin c → Fin c → ℝ) (l : ℕ) (hl : l ≤ c) : Matrix (Fin d) (Fin l) ℝ :=
  Matrix.of fun r i ↦ svdLeftMode X σ a (Fin.castLE hl i) r

/-- Definitional unfolding of `PaperLib.ReducedOrder.svdLeftMatrix`. -/
theorem svdLeftMatrix_def {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ) (σ : Fin c → ℝ)
    (a : Fin c → Fin c → ℝ) (l : ℕ) (hl : l ≤ c) :
    svdLeftMatrix X σ a l hl = Matrix.of fun r i ↦ svdLeftMode X σ a (Fin.castLE hl i) r := by rfl

@[simp, grind =] theorem svdLeftMatrix_apply {d c : ℕ} (X : Matrix (Fin d) (Fin c) ℝ)
    (σ : Fin c → ℝ) (a : Fin c → Fin c → ℝ) (l : ℕ) (hl : l ≤ c) (r : Fin d) (i : Fin l) :
    svdLeftMatrix X σ a l hl r i = svdLeftMode X σ a (Fin.castLE hl i) r := by rfl

/-- The `Fin l × Fin c` singular-value matrix `Σ_l` with diagonal `Real.sqrt (c * σ j)`. -/
noncomputable def svdSigmaMatrix (c l : ℕ) (σ : Fin c → ℝ) : Matrix (Fin l) (Fin c) ℝ :=
  Matrix.of fun (i : Fin l) (j : Fin c) ↦
    if (i : ℕ) = (j : ℕ) then Real.sqrt ((c : ℝ) * σ j) else 0

/-- Definitional unfolding of `PaperLib.ReducedOrder.svdSigmaMatrix`. -/
theorem svdSigmaMatrix_def (c l : ℕ) (σ : Fin c → ℝ) :
    svdSigmaMatrix c l σ = Matrix.of fun (i : Fin l) (j : Fin c) ↦
      if (i : ℕ) = (j : ℕ) then Real.sqrt ((c : ℝ) * σ j) else 0 := by rfl

@[simp, grind =] theorem svdSigmaMatrix_apply (c l : ℕ) (σ : Fin c → ℝ) (i : Fin l) (j : Fin c) :
    svdSigmaMatrix c l σ i j = if (i : ℕ) = (j : ℕ) then Real.sqrt ((c : ℝ) * σ j) else 0 := by rfl

section SvdTheorems

variable {d c : ℕ}

/-- Embedding `svdLeftMode X σ a i` in `EuclideanSpace ℝ (Fin d)` equals `snapshotPodMode`. -/
theorem toLp_svdLeftMode_eq_snapshotPodMode (X : Matrix (Fin d) (Fin c) ℝ) (σ : Fin c → ℝ)
    (a : Fin c → Fin c → ℝ) (i : Fin c) :
    WithLp.toLp 2 (svdLeftMode X σ a i) = snapshotPodMode (snapshotCols X) σ a i :=
  toLp_inv_sqrt_smul_mulVec_eq_snapshotPodMode X σ a i

private lemma toLp_svdLeftMode_eq_snapshotPodBasis (X : Matrix (Fin d) (Fin c) ℝ) (σ : Fin c → ℝ)
    (a : Fin c → Fin c → ℝ) (l : ℕ) (hl : l ≤ c) :
    (fun i : Fin l ↦ WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i))) =
      snapshotPodBasis (snapshotCols X) σ a l hl := by
  ext i r; rw [snapshotPodBasis_apply]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r)
    (toLp_svdLeftMode_eq_snapshotPodMode X σ a (Fin.castLE hl i))

/-- Column orthogonality `Zᵀ * Z = 1` for `Z = svdRightMatrix a`. -/
theorem transpose_svdRightMatrix_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Fin c → H} {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ}
    (heig : IsCorrelationEigenSystem U σ a) :
    (svdRightMatrix a)ᵀ * svdRightMatrix a = 1 := by
  ext i j; simpa only [Matrix.mul_apply, Matrix.transpose_apply, svdRightMatrix_apply,
    Matrix.one_apply] using ((isCorrelationEigenSystem_iff _ _ _).mp heig).2.2.1 i j

/-- Row orthogonality `Z * Zᵀ = 1` for `Z = svdRightMatrix a`. -/
theorem svdRightMatrix_mul_transpose {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Fin c → H} {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ}
    (heig : IsCorrelationEigenSystem U σ a) :
    svdRightMatrix a * (svdRightMatrix a)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_svdRightMatrix_mul_self heig)

/-- `svdRightMatrix a` belongs to `Matrix.orthogonalGroup (Fin c) ℝ`. -/
theorem svdRightMatrix_mem_orthogonalGroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Fin c → H} {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ}
    (heig : IsCorrelationEigenSystem U σ a) :
    svdRightMatrix a ∈ Matrix.orthogonalGroup (Fin c) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; exact transpose_svdRightMatrix_mul_self heig

/-- Every spatial mode `svdLeftMode X σ a i` is a `(c * σ i)`-eigenvector of `spatialCovMatrix X`.
-/
theorem spatialCovMatrix_mulVec_svdLeftMode {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ}
    {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    (i : Fin c) :
    spatialCovMatrix X *ᵥ svdLeftMode X σ a i = ((c : ℝ) * σ i) • svdLeftMode X σ a i := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact Fin.elim0 i
  · exact spatialCovMatrix_mulVec_of_transpose_mul
      ((snapshotCorrelationMatrix_mulVec_iff_transpose_mul hc X (a i) (σ i)).mp
        (((isCorrelationEigenSystem_iff _ _ _).mp heig).2.2.2 i))

/-- Euclidean dot product between spatial POD modes `svdLeftMode X σ a`. -/
theorem dotProduct_svdLeftMode {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ}
    {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    (i j : Fin c) :
    svdLeftMode X σ a i ⬝ᵥ svdLeftMode X σ a j =
      if i = j then (if 0 < (c : ℝ) * σ j then 1 else 0) else 0 := by
  rw [← inner_toLp_eq_dotProduct, toLp_svdLeftMode_eq_snapshotPodMode,
    toLp_svdLeftMode_eq_snapshotPodMode]
  exact inner_snapshotPodMode heig i j

/-- Column orthonormality `Y_lᵀ * Y_l = 1` of the leading `l` spatial POD modes when `0 < c` and
all leading eigenvalues `σ (Fin.castLE hl i)` are strictly positive. -/
theorem transpose_svdLeftMatrix_mul_self (hc : 0 < c) {X : Matrix (Fin d) (Fin c) ℝ}
    {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) (hpos : ∀ i : Fin l, 0 < σ (Fin.castLE hl i)) :
    (svdLeftMatrix X σ a l hl)ᵀ * svdLeftMatrix X σ a l hl = 1 := by
  ext i j
  have hentry : ((svdLeftMatrix X σ a l hl)ᵀ * svdLeftMatrix X σ a l hl) i j =
      svdLeftMode X σ a (Fin.castLE hl i) ⬝ᵥ svdLeftMode X σ a (Fin.castLE hl j) := by
    simp [Matrix.mul_apply, dotProduct]
  rw [hentry, dotProduct_svdLeftMode heig, Matrix.one_apply]
  have hcast : Fin.castLE hl i = Fin.castLE hl j ↔ i = j := (Fin.castLE_injective hl).eq_iff
  simp [hcast, mul_pos (Nat.cast_pos.mpr hc) (hpos j)]

/-- Orthonormality in `EuclideanSpace ℝ (Fin d)` of the leading `l` spatial POD modes when `0 < c`
and all leading eigenvalues are strictly positive. -/
theorem orthonormal_toLp_svdLeftMode (hc : 0 < c) {X : Matrix (Fin d) (Fin c) ℝ}
    {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) (hpos : ∀ i : Fin l, 0 < σ (Fin.castLE hl i)) :
    Orthonormal ℝ (fun i : Fin l ↦ WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i))) := by
  rw [toLp_svdLeftMode_eq_snapshotPodBasis]; exact orthonormal_snapshotPodBasis heig hc hl hpos

/-- Exact SVD pairing `y_i ⬝ᵥ (X *ᵥ a j) = if i = j then Real.sqrt (c * σ i) else 0`. -/
theorem svdLeftMode_dotProduct_mulVec {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ}
    {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    (i j : Fin c) :
    svdLeftMode X σ a i ⬝ᵥ (X *ᵥ a j) = if i = j then Real.sqrt ((c : ℝ) * σ i) else 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact Fin.elim0 i
  · have heig' := (isCorrelationEigenSystem_iff _ _ _).mp heig
    have hxj : (Xᵀ * X) *ᵥ a j = ((c : ℝ) * σ j) • a j :=
      (snapshotCorrelationMatrix_mulVec_iff_transpose_mul hc X (a j) (σ j)).mp (heig'.2.2.2 j)
    have hdot : svdLeftMode X σ a i ⬝ᵥ (X *ᵥ a j) =
        (Real.sqrt ((c : ℝ) * σ i))⁻¹ * ((c : ℝ) * σ j * (a i ⬝ᵥ a j)) := by
      rw [svdLeftMode_def, smul_dotProduct, smul_eq_mul, mulVec_dotProduct_mulVec, hxj,
        dotProduct_smul, smul_eq_mul]
    rw [hdot, show a i ⬝ᵥ a j = ∑ m : Fin c, a i m * a j m from rfl, heig'.2.2.1 i j]
    split_ifs with hij
    · subst hij
      rcases (heig'.2.1 i).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hcpos : 0 < (c : ℝ) * σ i := mul_pos (Nat.cast_pos.mpr hc) hpos
        have hsq : Real.sqrt ((c : ℝ) * σ i) ^ 2 = (c : ℝ) * σ i := Real.sq_sqrt hcpos.le
        have hne : Real.sqrt ((c : ℝ) * σ i) ≠ 0 := (Real.sqrt_pos.mpr hcpos).ne'
        rw [mul_one]; field_simp [hne]; exact hsq.symm
    · simp

/-- **SVD matrix relation `Y_lᵀ * X * Z = Σ_l`** for any correlation eigensystem `(σ, a)` of
`snapshotCols X` and `l ≤ c`. -/
theorem transpose_svdLeftMatrix_mul_mul_svdRightMatrix {X : Matrix (Fin d) (Fin c) ℝ}
    {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) :
    (svdLeftMatrix X σ a l hl)ᵀ * X * svdRightMatrix a = svdSigmaMatrix c l σ := by
  ext i j
  have hentry : ((svdLeftMatrix X σ a l hl)ᵀ * X * svdRightMatrix a) i j =
      svdLeftMode X σ a (Fin.castLE hl i) ⬝ᵥ (X *ᵥ a j) := by
    rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.transpose_apply,
      svdLeftMatrix_apply, svdRightMatrix_apply, dotProduct, Matrix.mulVec]
  rw [hentry, svdLeftMode_dotProduct_mulVec heig, svdSigmaMatrix_apply]
  have hcast : Fin.castLE hl i = j ↔ (i : ℕ) = (j : ℕ) := by simp [Fin.ext_iff]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · simp [hij, hcast.mpr hij]
  · simp [hij, mt hcast.mp hij]

/-- **Full SVD reconstruction `X = Y_c * Σ_c * Zᵀ`** for any correlation eigensystem `(σ, a)` of
`snapshotCols X`. -/
theorem eq_svdLeftMatrix_mul_svdSigmaMatrix_mul_transpose {X : Matrix (Fin d) (Fin c) ℝ}
    {σ : Fin c → ℝ} {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a) :
    X = svdLeftMatrix X σ a c le_rfl * svdSigmaMatrix c c σ * (svdRightMatrix a)ᵀ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · ext r j; exact Fin.elim0 j
  · have heig' := (isCorrelationEigenSystem_iff _ _ _).mp heig
    let Y := svdLeftMatrix X σ a c le_rfl; let Z := svdRightMatrix a; let S := svdSigmaMatrix c c σ
    have hYZ : Y * S = X * Z := by
      ext r j
      have hmul : (Y * S) r j = svdLeftMode X σ a j r * Real.sqrt ((c : ℝ) * σ j) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [Y, S, svdLeftMatrix_apply, svdSigmaMatrix_apply]
        · intro k _ hkj; simp [S, svdSigmaMatrix_apply, Fin.val_ne_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hXZ : (X * Z) r j = (X *ᵥ a j) r := by
        simp [Z, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmul, hXZ, svdLeftMode_def, Pi.smul_apply, smul_eq_mul]
      rcases (heig'.2.1 j).eq_or_lt with h0 | hpos
      · have hnorm0 : (X *ᵥ a j) ⬝ᵥ (X *ᵥ a j) = 0 := by
          have hxj := (snapshotCorrelationMatrix_mulVec_iff_transpose_mul hc X (a j) (σ j)).mp
            (heig'.2.2.2 j)
          rw [mulVec_dotProduct_mulVec, hxj, ← h0, mul_zero, zero_smul, dotProduct_zero]
        have hle : (X *ᵥ a j) r ^ 2 ≤ (X *ᵥ a j) ⬝ᵥ (X *ᵥ a j) := by
          rw [sq]; exact Finset.single_le_sum (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ r)
        have hcomp : (X *ᵥ a j) r = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hnorm0) (sq_nonneg _))
        simp [← h0, hcomp]
      · have hcpos : 0 < (c : ℝ) * σ j := mul_pos (Nat.cast_pos.mpr hc) hpos
        rw [mul_right_comm, inv_mul_cancel₀ (Real.sqrt_pos.mpr hcpos).ne', one_mul]
    calc X = X * (Z * Zᵀ) := by rw [svdRightMatrix_mul_transpose heig, Matrix.mul_one]
      _ = (X * Z) * Zᵀ := (Matrix.mul_assoc X Z Zᵀ).symm
      _ = Y * S * Zᵀ := by rw [hYZ]

/-- Exact squared residual formula for projecting `snapshotCols X` onto the leading `l` spatial
POD modes: total squared residual equals `c * ∑_{k ≥ l} σ k`. -/
theorem sum_norm_sub_podProject_svdLeftMode_sq {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ}
    {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) :
    ∑ j : Fin c, ‖snapshotCols X j - ∑ i : Fin l,
        ⟪snapshotCols X j, WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i))⟫_ℝ •
          WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i))‖ ^ 2 =
      (c : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ l ≤ k.val), σ k := by
  simp_rw [← podProject_def]; rw [toLp_svdLeftMode_eq_snapshotPodBasis]
  exact sum_norm_sub_podProject_snapshotPodBasis_sq heig hl

/-- **Euclidean POD least-squares optimality (projection form)**: the leading `l` spatial POD
modes minimize `∑ j, ‖snapshotCols X j - podProject ψ (snapshotCols X j)‖ ^ 2` over all
orthonormal `l`-frames `ψ : Fin l → EuclideanSpace ℝ (Fin d)`. -/
theorem sum_norm_sub_podProject_svdLeftMode_sq_le {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ}
    {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) {ψ : Fin l → EuclideanSpace ℝ (Fin d)} (hψ : Orthonormal ℝ ψ) :
    ∑ j : Fin c, ‖snapshotCols X j -
        podProject (fun i : Fin l ↦ WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i)))
          (snapshotCols X j)‖ ^ 2 ≤
      ∑ j : Fin c, ‖snapshotCols X j - podProject ψ (snapshotCols X j)‖ ^ 2 := by
  rw [toLp_svdLeftMode_eq_snapshotPodBasis]
  exact sum_norm_sub_podProject_snapshotPodBasis_sq_le heig hl hψ

/-- **Euclidean POD least-squares optimality (expanded sum form)**: over all orthonormal `l`-frames
`ψ : Fin l → EuclideanSpace ℝ (Fin d)`, the leading `l` spatial eigenvectors of `X * Xᵀ` minimize
`∑ j : Fin c, ‖snapshotCols X j - ∑ i : Fin l, ⟪snapshotCols X j, ψ i⟫_ℝ • ψ i‖ ^ 2`. -/
theorem sum_norm_sub_sum_inner_svdLeftMode_sq_le {X : Matrix (Fin d) (Fin c) ℝ} {σ : Fin c → ℝ}
    {a : Fin c → Fin c → ℝ} (heig : IsCorrelationEigenSystem (snapshotCols X) σ a)
    {l : ℕ} (hl : l ≤ c) {ψ : Fin l → EuclideanSpace ℝ (Fin d)} (hψ : Orthonormal ℝ ψ) :
    ∑ j : Fin c, ‖snapshotCols X j - ∑ i : Fin l,
        ⟪snapshotCols X j, WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i))⟫_ℝ •
          WithLp.toLp 2 (svdLeftMode X σ a (Fin.castLE hl i))‖ ^ 2 ≤
      ∑ j : Fin c, ‖snapshotCols X j - ∑ i : Fin l, ⟪snapshotCols X j, ψ i⟫_ℝ • ψ i‖ ^ 2 := by
  simp_rw [← podProject_def]; exact sum_norm_sub_podProject_svdLeftMode_sq_le heig hl hψ

end SvdTheorems

end SvdFactorization

/-! ### 3. Reduced-Coordinate Projection `(Pᵀ * P)⁻¹ * Pᵀ` -/

section PodCoordProjGram

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `Pᵀ * P` is positive definite if and only if `P.mulVec` is injective. -/
theorem posDef_transpose_mul_self_iff_mulVec_injective (P : Matrix ι κ ℝ) :
    (Pᵀ * P).PosDef ↔ Function.Injective P.mulVec := by
  classical
  constructor
  · intro hPos x y hxy; by_contra hne
    have h0 : P *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hgt := hPos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero] at hgt
    exact lt_irrefl 0 hgt
  · intro hP; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self P hP

end PodCoordProjGram

section PodCoordProj

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Reduced-coordinate least-squares projection `(Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)` mapping `u : ι → ℝ`
to reduced coordinates in `κ → ℝ` relative to `P : Matrix ι κ ℝ`. -/
noncomputable def podCoordProj (P : Matrix ι κ ℝ) (u : ι → ℝ) : κ → ℝ :=
  (Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)

/-- Definitional unfolding of `PaperLib.ReducedOrder.podCoordProj`. -/
theorem podCoordProj_def (P : Matrix ι κ ℝ) (u : ι → ℝ) :
    podCoordProj P u = (Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u) := by rfl

/-- Matrix-product form `((Pᵀ * P)⁻¹ * Pᵀ) *ᵥ u` of `podCoordProj P u`. -/
theorem podCoordProj_eq_mulVec (P : Matrix ι κ ℝ) (u : ι → ℝ) :
    podCoordProj P u = ((Pᵀ * P)⁻¹ * Pᵀ) *ᵥ u := by rw [podCoordProj_def, Matrix.mulVec_mulVec]

@[simp, grind =] theorem podCoordProj_zero_right (P : Matrix ι κ ℝ) :
    podCoordProj P 0 = 0 := by simp [podCoordProj_def]

@[simp, grind =] theorem podCoordProj_zero_left (u : ι → ℝ) :
    podCoordProj (0 : Matrix ι κ ℝ) u = 0 := by simp [podCoordProj_def]

@[simp, grind =] theorem podCoordProj_add (P : Matrix ι κ ℝ) (u v : ι → ℝ) :
    podCoordProj P (u + v) = podCoordProj P u + podCoordProj P v := by
  simp [podCoordProj_def, Matrix.mulVec_add]

@[simp, grind =] theorem podCoordProj_neg (P : Matrix ι κ ℝ) (u : ι → ℝ) :
    podCoordProj P (-u) = -podCoordProj P u := by simp [podCoordProj_def, Matrix.mulVec_neg]

@[simp, grind =] theorem podCoordProj_sub (P : Matrix ι κ ℝ) (u v : ι → ℝ) :
    podCoordProj P (u - v) = podCoordProj P u - podCoordProj P v := by
  simp [podCoordProj_def, Matrix.mulVec_sub]

@[simp, grind =] theorem podCoordProj_smul (P : Matrix ι κ ℝ) (c : ℝ) (u : ι → ℝ) :
    podCoordProj P (c • u) = c • podCoordProj P u := by simp [podCoordProj_def, Matrix.mulVec_smul]

/-- Continuous linear map `(ι → ℝ) →L[ℝ] (κ → ℝ)` realizing `podCoordProj P`. -/
noncomputable def podCoordProjCLM (P : Matrix ι κ ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  (((Pᵀ * P)⁻¹ * Pᵀ).mulVecLin).toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.ReducedOrder.podCoordProjCLM`. -/
theorem podCoordProjCLM_def (P : Matrix ι κ ℝ) :
    podCoordProjCLM P = (((Pᵀ * P)⁻¹ * Pᵀ).mulVecLin).toContinuousLinearMap := by rfl

@[simp, grind =] theorem podCoordProjCLM_apply (P : Matrix ι κ ℝ) (u : ι → ℝ) :
    podCoordProjCLM P u = podCoordProj P u := by
  rw [podCoordProjCLM_def, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    podCoordProj_eq_mulVec]

/-- Continuity of `podCoordProj P : (ι → ℝ) → (κ → ℝ)`. -/
theorem continuous_podCoordProj (P : Matrix ι κ ℝ) : Continuous (podCoordProj P) := by
  have h : podCoordProj P = podCoordProjCLM P := funext fun u ↦ (podCoordProjCLM_apply P u).symm
  rw [h]; exact (podCoordProjCLM P).continuous

/-- Lipschitz continuity of `podCoordProjCLM P` with constant `‖podCoordProjCLM P‖₊`. -/
theorem lipschitzWith_podCoordProjCLM (P : Matrix ι κ ℝ) :
    LipschitzWith ‖podCoordProjCLM P‖₊ (podCoordProjCLM P) := (podCoordProjCLM P).lipschitzWith

/-- Lipschitz continuity of `podCoordProj P` with constant `‖podCoordProjCLM P‖₊`. -/
theorem lipschitzWith_podCoordProj (P : Matrix ι κ ℝ) :
    LipschitzWith ‖podCoordProjCLM P‖₊ (podCoordProj P) := by
  have h : podCoordProj P = podCoordProjCLM P := funext fun u ↦ (podCoordProjCLM_apply P u).symm
  rw [h]; exact lipschitzWith_podCoordProjCLM P

/-- Operator-norm bound `‖podCoordProj P u‖ ≤ ‖podCoordProjCLM P‖ * ‖u‖`. -/
theorem norm_podCoordProj_le (P : Matrix ι κ ℝ) (u : ι → ℝ) :
    ‖podCoordProj P u‖ ≤ ‖podCoordProjCLM P‖ * ‖u‖ := by
  rw [← podCoordProjCLM_apply]; exact (podCoordProjCLM P).le_opNorm u

/-- Orthonormal-column simplification: when `Pᵀ * P = 1`, `podCoordProj P u = Pᵀ *ᵥ u`. -/
theorem podCoordProj_eq_transpose_mulVec {P : Matrix ι κ ℝ} (hP : Pᵀ * P = 1) (u : ι → ℝ) :
    podCoordProj P u = Pᵀ *ᵥ u := by rw [podCoordProj_def, hP, inv_one, Matrix.one_mulVec]

/-- Euclidean contraction `‖WithLp.toLp 2 (podCoordProj P u)‖ ≤ ‖WithLp.toLp 2 u‖` when
`Pᵀ * P = 1`. -/
theorem norm_toLp_podCoordProj_le_of_transpose_mul_self {P : Matrix ι κ ℝ} (hP : Pᵀ * P = 1)
    (u : ι → ℝ) : ‖WithLp.toLp 2 (podCoordProj P u)‖ ≤ ‖WithLp.toLp 2 u‖ := by
  let e := Fintype.equivFin κ
  let cols : Fin (Fintype.card κ) → EuclideanSpace ℝ ι :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ P i (e.symm j))
  have hcols : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    have hentry := congrArg (fun M : Matrix κ κ ℝ ↦ M (e.symm j₁) (e.symm j₂)) hP
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      e.symm.injective.eq_iff] at hentry
    simpa only [cols, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hentry
  have hnorm_eq : ‖WithLp.toLp 2 (podCoordProj P u)‖ ^ 2 =
      ∑ j : Fin (Fintype.card κ), ⟪WithLp.toLp 2 u, cols j⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, podCoordProj_eq_transpose_mulVec hP]
    simp only [cols, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
      Matrix.transpose_apply, dotProduct]
  have hle := sum_sq_inner_le hcols (WithLp.toLp 2 u); rw [← hnorm_eq] at hle
  nlinarith [norm_nonneg (WithLp.toLp 2 (podCoordProj P u)), norm_nonneg (WithLp.toLp 2 u)]

/-- `(Pᵀ * P).det` is a unit if and only if `P.mulVec` is injective. -/
theorem isUnit_det_transpose_mul_self_iff_mulVec_injective (P : Matrix ι κ ℝ) :
    IsUnit (Pᵀ * P).det ↔ Function.Injective P.mulVec := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun hUnit x y hxy ↦ ?_,
    fun hP ↦ ((posDef_transpose_mul_self_iff_mulVec_injective P).mpr hP).isUnit⟩
  have hdet : IsUnit (Pᵀ * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have h0 : (Pᵀ * P) *ᵥ (x - y) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]
  have hinv := congrArg ((Pᵀ * P)⁻¹ *ᵥ ·) h0
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero, sub_eq_zero] at hinv

/-- `(Pᵀ * P).det` is a unit if and only if `(Pᵀ * P).PosDef`. -/
theorem isUnit_det_transpose_mul_self_iff_posDef (P : Matrix ι κ ℝ) :
    IsUnit (Pᵀ * P).det ↔ (Pᵀ * P).PosDef :=
  (isUnit_det_transpose_mul_self_iff_mulVec_injective P).trans
    (posDef_transpose_mul_self_iff_mulVec_injective P).symm

/-- Left-inverse property: when `Function.Injective P.mulVec`, `podCoordProj P (P *ᵥ w) = w`. -/
theorem podCoordProj_mulVec {P : Matrix ι κ ℝ} (hP : Function.Injective P.mulVec) (w : κ → ℝ) :
    podCoordProj P (P *ᵥ w) = w := by
  have hdet : IsUnit (Pᵀ * P).det :=
    (isUnit_det_transpose_mul_self_iff_mulVec_injective P).mpr hP
  rw [podCoordProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show (Pᵀ * P)⁻¹ * Pᵀ * P = (Pᵀ * P)⁻¹ * (Pᵀ * P) from Matrix.mul_assoc _ _ _,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Normal-equation orthogonality: when `Function.Injective P.mulVec`,
`(u - P *ᵥ podCoordProj P u) ⬝ᵥ (P *ᵥ w) = 0` for all `w : κ → ℝ`. -/
theorem dotProduct_sub_mulVec_podCoordProj {P : Matrix ι κ ℝ}
    (hP : Function.Injective P.mulVec) (u : ι → ℝ) (w : κ → ℝ) :
    (u - P *ᵥ podCoordProj P u) ⬝ᵥ (P *ᵥ w) = 0 := by
  have hdet : IsUnit (Pᵀ * P).det :=
    (isUnit_det_transpose_mul_self_iff_mulVec_injective P).mpr hP
  have hnorm : (Pᵀ * P) *ᵥ podCoordProj P u = Pᵀ *ᵥ u := by
    rw [podCoordProj_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  calc (u - P *ᵥ podCoordProj P u) ⬝ᵥ (P *ᵥ w)
      = (Pᵀ *ᵥ (u - P *ᵥ podCoordProj P u)) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (Pᵀ *ᵥ u - (Pᵀ * P) *ᵥ podCoordProj P u) ⬝ᵥ w := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hnorm, sub_self, zero_dotProduct]

/-- Normal-equation orthogonality in `EuclideanSpace ℝ ι`. -/
theorem inner_toLp_sub_mulVec_podCoordProj {P : Matrix ι κ ℝ}
    (hP : Function.Injective P.mulVec) (u : ι → ℝ) (w : κ → ℝ) :
    ⟪WithLp.toLp 2 u - WithLp.toLp 2 (P *ᵥ podCoordProj P u), WithLp.toLp 2 (P *ᵥ w)⟫_ℝ = 0 := by
  have hsub : WithLp.toLp 2 u - WithLp.toLp 2 (P *ᵥ podCoordProj P u) =
      WithLp.toLp 2 (u - P *ᵥ podCoordProj P u) := by ext i; simp
  rw [hsub, inner_toLp_eq_dotProduct]; exact dotProduct_sub_mulVec_podCoordProj hP u w

/-- Orthogonal range-projection identification: when `Function.Injective P.mulVec`,
`WithLp.toLp 2 (P *ᵥ podCoordProj P u)` equals `Submodule.starProjection` of `WithLp.toLp 2 u`
onto the `EuclideanSpace ℝ ι` lift of `LinearMap.range P.mulVecLin`. -/
theorem starProjection_range_mulVecLin_eq {P : Matrix ι κ ℝ}
    (hP : Function.Injective P.mulVec) (u : ι → ℝ) :
    (Submodule.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
        (LinearMap.range P.mulVecLin)).starProjection (WithLp.toLp 2 u) =
      WithLp.toLp 2 (P *ᵥ podCoordProj P u) := by
  let S : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap (LinearMap.range P.mulVecLin)
  let p : EuclideanSpace ℝ ι := WithLp.toLp 2 (P *ᵥ podCoordProj P u)
  have hp_mem : p ∈ S := ⟨P *ᵥ podCoordProj P u, ⟨podCoordProj P u, rfl⟩, rfl⟩
  have h_orth : WithLp.toLp 2 u - p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; rintro v ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [real_inner_comm]; exact inner_toLp_sub_mulVec_podCoordProj hP u w
  calc S.starProjection (WithLp.toLp 2 u)
      = S.starProjection p + S.starProjection (WithLp.toLp 2 u - p) := by
          rw [← map_add, add_sub_cancel]
    _ = p := by
          rw [Submodule.starProjection_eq_self_iff.mpr hp_mem,
            (Submodule.starProjection_apply_eq_zero_iff S).mpr h_orth, add_zero]

/-- Best-approximation optimality: when `Function.Injective P.mulVec`, `P *ᵥ podCoordProj P u`
minimizes the Euclidean residual norm over `LinearMap.range P.mulVecLin`. -/
theorem norm_toLp_sub_mulVec_podCoordProj_le {P : Matrix ι κ ℝ}
    (hP : Function.Injective P.mulVec) (u : ι → ℝ) (w : κ → ℝ) :
    ‖WithLp.toLp 2 (u - P *ᵥ podCoordProj P u)‖ ≤ ‖WithLp.toLp 2 (u - P *ᵥ w)‖ := by
  let r : EuclideanSpace ℝ ι := WithLp.toLp 2 u - WithLp.toLp 2 (P *ᵥ podCoordProj P u)
  let dvec : EuclideanSpace ℝ ι := WithLp.toLp 2 (P *ᵥ (podCoordProj P u - w))
  have hsplit : WithLp.toLp 2 (u - P *ᵥ w) = r + dvec := by
    ext i; simp [r, dvec, Matrix.mulVec_sub]
  have horth : ⟪r, dvec⟫_ℝ = 0 := inner_toLp_sub_mulVec_podCoordProj hP u (podCoordProj P u - w)
  have hsq : ‖WithLp.toLp 2 (u - P *ᵥ w)‖ ^ 2 = ‖r‖ ^ 2 + ‖dvec‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hr_eq : WithLp.toLp 2 (u - P *ᵥ podCoordProj P u) = r := by ext i; simp [r]
  rw [hr_eq]
  nlinarith [sq_nonneg ‖dvec‖, norm_nonneg r, norm_nonneg (WithLp.toLp 2 (u - P *ᵥ w))]

end PodCoordProj

/-! ### 4. Concrete `Fin 2` / `Fin 3` Matrix Witnesses -/

section Witnesses

private lemma finThreeTwo_diag_gram :
    (Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]])ᵀ *
        Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]] =
      Matrix.diagonal ![4, (1 : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num

private lemma finThreeTwo_orth_gram :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]])ᵀ *
        Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Positive and negative `Fin 3 × Fin 2` SVD/spatial-covariance witness. -/
theorem svd_pod_witness_fin_three_fin_two :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
    let σ : Fin 2 → ℝ := ![2, 1 / 2]
    let σ_bad : Fin 2 → ℝ := ![1 / 2, 2]
    let a : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    IsCorrelationEigenSystem (snapshotCols X) σ a ∧
      ¬ IsCorrelationEigenSystem (snapshotCols X) σ_bad a ∧
      (2 : ℝ) • snapshotCorrelationMatrix (snapshotCols X) = Xᵀ * X ∧
      (spatialCovMatrix X).IsSymm ∧ (spatialCovMatrix X).PosSemidef ∧
      ¬ (spatialCovMatrix X).PosDef ∧
      svdRightMatrix a ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (svdLeftMatrix X σ a 2 le_rfl)ᵀ * X * svdRightMatrix a = svdSigmaMatrix 2 2 σ ∧
      X = svdLeftMatrix X σ a 2 le_rfl * svdSigmaMatrix 2 2 σ * (svdRightMatrix a)ᵀ ∧
      spatialCovMatrix X *ᵥ svdLeftMode X σ a 0 = (4 : ℝ) • svdLeftMode X σ a 0 ∧
      svdLeftMode X σ a 0 ⬝ᵥ svdLeftMode X σ a 0 = 1 ∧
      WithLp.toLp 2 (svdLeftMode X σ a 0) = snapshotPodMode (snapshotCols X) σ a 0 := by
  intro X σ σ_bad a
  have hXtX : Xᵀ * X = Matrix.diagonal ![4, (1 : ℝ)] := finThreeTwo_diag_gram
  have hXXt : spatialCovMatrix X = Matrix.diagonal ![4, 1, (0 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, spatialCovMatrix_apply, Fin.sum_univ_two]
    norm_num
  have heig : IsCorrelationEigenSystem (snapshotCols X) σ a := by
    rw [isCorrelationEigenSystem_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢; norm_num
    · intro j; fin_cases j <;> simp [σ]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [a]
    · intro j; rw [snapshotCorrelationMatrix_snapshotCols_eq, hXtX]
      ext i; fin_cases j <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, a, σ]; norm_num
  have hbad : ¬ IsCorrelationEigenSystem (snapshotCols X) σ_bad a := fun h ↦ by
    have hle := ((isCorrelationEigenSystem_iff _ _ _).mp h).1 (show (0 : Fin 2) ≤ 1 by decide)
    simp [σ_bad] at hle; linarith
  have hnotpd : ¬ (spatialCovMatrix X).PosDef := fun hpd ↦ by
    have h2 := hpd.diag_pos (i := 2); rw [hXXt] at h2; simp at h2
  have heig0 : spatialCovMatrix X *ᵥ svdLeftMode X σ a 0 = (4 : ℝ) • svdLeftMode X σ a 0 := by
    have h := spatialCovMatrix_mulVec_svdLeftMode heig 0; rw [h]; simp [σ]; norm_num
  have hunit0 : svdLeftMode X σ a 0 ⬝ᵥ svdLeftMode X σ a 0 = 1 := by
    have h0 := dotProduct_svdLeftMode heig 0 0
    have hpos : 0 < (2 : ℝ) * σ 0 := by simp [σ]
    simpa [hpos] using h0
  exact ⟨heig, hbad, smul_snapshotCorrelationMatrix_snapshotCols X,
    isSymm_spatialCovMatrix X, posSemidef_spatialCovMatrix X, hnotpd,
    svdRightMatrix_mem_orthogonalGroup heig,
    transpose_svdLeftMatrix_mul_mul_svdRightMatrix heig le_rfl,
    eq_svdLeftMatrix_mul_svdSigmaMatrix_mul_transpose heig,
    heig0, hunit0, toLp_svdLeftMode_eq_snapshotPodMode X σ a 0⟩

/-- Positive `Fin 3 × Fin 2` witness for `podCoordProj` (non-orthonormal and orthonormal columns).
-/
theorem podCoordProj_witness_fin_three_fin_two :
    let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
    let P_orth : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let u : Fin 3 → ℝ := ![4, 3, 5]
    Function.Injective P.mulVec ∧ podCoordProj P u = ![2, 3] ∧
      (∀ w : Fin 2 → ℝ, (u - P *ᵥ podCoordProj P u) ⬝ᵥ (P *ᵥ w) = 0) ∧
      P_orthᵀ * P_orth = 1 ∧ podCoordProj P_orth u = P_orthᵀ *ᵥ u ∧
      podCoordProj P_orth u = ![4, 3] := by
  intro P P_orth u
  have hPtP : Pᵀ * P = Matrix.diagonal ![4, (1 : ℝ)] := finThreeTwo_diag_gram
  have hPos : (Pᵀ * P).PosDef := by
    rw [hPtP, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hPinj : Function.Injective P.mulVec :=
    (posDef_transpose_mul_self_iff_mulVec_injective P).mp hPos
  have hPtP_inv : (Pᵀ * P)⁻¹ = Matrix.diagonal ![1 / 4, (1 : ℝ)] := by
    rw [hPtP]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hproj : podCoordProj P u = ![2, 3] := by
    rw [podCoordProj_def, hPtP_inv]
    ext i; fin_cases i <;> simp [P, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hPorth : P_orthᵀ * P_orth = 1 := finThreeTwo_orth_gram
  have hproj_orth : podCoordProj P_orth u = ![4, 3] := by
    rw [podCoordProj_eq_transpose_mulVec hPorth]
    ext i; fin_cases i <;> simp [P_orth, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨hPinj, hproj, dotProduct_sub_mulVec_podCoordProj hPinj u, hPorth,
    podCoordProj_eq_transpose_mulVec hPorth u, hproj_orth⟩

/-- Rank-deficient (`P = 0`) versus full-column-rank separation witness for `podCoordProj` on
`Fin 3 × Fin 2`. -/
private theorem podCoordProj_rank_deficient_vs_full_rank_witness :
    let P_zero : Matrix (Fin 3) (Fin 2) ℝ := 0
    let P_full : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    ¬ Function.Injective P_zero.mulVec ∧ ¬ IsUnit (P_zeroᵀ * P_zero).det ∧
      ¬ (P_zeroᵀ * P_zero).PosDef ∧ podCoordProj P_zero (P_zero *ᵥ ![1, 0]) ≠ ![1, 0] ∧
      Function.Injective P_full.mulVec ∧ IsUnit (P_fullᵀ * P_full).det ∧
      (P_fullᵀ * P_full).PosDef ∧ podCoordProj P_full (P_full *ᵥ ![1, 0]) = ![1, 0] := by
  intro P_zero P_full
  have hzero_inj : ¬ Function.Injective P_zero.mulVec := fun h ↦ by
    have heq := h (show P_zero *ᵥ ![1, 0] = P_zero *ᵥ ![0, 0] by simp [P_zero])
    have h0 := congrFun heq 0; simp at h0
  have hzero_det : ¬ IsUnit (P_zeroᵀ * P_zero).det :=
    mt (isUnit_det_transpose_mul_self_iff_mulVec_injective P_zero).mp hzero_inj
  have hzero_pd : ¬ (P_zeroᵀ * P_zero).PosDef :=
    mt (posDef_transpose_mul_self_iff_mulVec_injective P_zero).mp hzero_inj
  have hzero_proj : podCoordProj P_zero (P_zero *ᵥ ![1, 0]) ≠ ![1, 0] := by
    rw [podCoordProj_zero_left]; intro h; have h0 := congrFun h 0; simp at h0
  have hfull_pd : (P_fullᵀ * P_full).PosDef := by
    rw [finThreeTwo_orth_gram]; exact Matrix.PosDef.one
  have hfull_inj : Function.Injective P_full.mulVec :=
    (posDef_transpose_mul_self_iff_mulVec_injective P_full).mp hfull_pd
  have hfull_det : IsUnit (P_fullᵀ * P_full).det :=
    (isUnit_det_transpose_mul_self_iff_mulVec_injective P_full).mpr hfull_inj
  exact ⟨hzero_inj, hzero_det, hzero_pd, hzero_proj, hfull_inj, hfull_det, hfull_pd,
    podCoordProj_mulVec hfull_inj ![1, 0]⟩

end Witnesses

end PaperLib.ReducedOrder
