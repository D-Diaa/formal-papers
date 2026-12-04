module

public import PaperLib.Analysis.Matrix.SubspaceStability
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Diagonal Stability of Real Matrices

Foundations of discrete-time diagonal stability (DTDS) for real square matrices on finite index
types, built on `PaperLib.Matrix.IsPosDiagMatrix`, `Matrix.IsSchurStable`, `Matrix.entrywiseAbs`,
`Matrix.IsEntrywiseNonneg`, `Matrix.IsUpperTriangular`, `Matrix.IsLowerTriangular`,
`Matrix.PosDef`, and the induced Euclidean operator norm (`Matrix.Norms.L2Operator`), proved under
standard Lean axioms.

## Main declarations

* `Matrix.IsPosDiagMatrix.posDef`, `Matrix.IsPosDiagMatrix.isHermitian`,
  `Matrix.IsPosDiagMatrix.isUnit`, `Matrix.IsPosDiagMatrix.inv`, `Matrix.IsPosDiagMatrix.mul`,
  `Matrix.IsPosDiagMatrix.isNonsingularDiagonal`: positivity, invertibility, and algebraic
  closure lemmas for `PaperLib.Matrix.IsPosDiagMatrix`.
* `Matrix.IsNonsingularDiagonal`, `Matrix.isNonsingularDiagonal_def`,
  `Matrix.isNonsingularDiagonal_iff`, `Matrix.isNonsingularDiagonal_diagonal_iff`,
  `Matrix.IsNonsingularDiagonal.transpose_eq`, `Matrix.IsNonsingularDiagonal.isUnit`,
  `Matrix.IsNonsingularDiagonal.inv`,
  `Matrix.IsNonsingularDiagonal.posDiagMatrix_transpose_mul_self`, `Matrix.inv_diagonal_eq`.
* `Matrix.IsDiscreteDiagStable`, `Matrix.isDiscreteDiagStable_def`,
  `Matrix.isDiscreteDiagStable_iff`, `Matrix.isDiscreteDiagStable_iff_exists_pos_vec`,
  `Matrix.IsDiscreteDiagStable.isSchurStable`, `Matrix.isDiscreteDiagStable_transpose_iff`,
  `Matrix.isDiscreteDiagStable_conj_posDiagMatrix_iff`,
  `Matrix.isDiscreteDiagStable_of_isSchurStable_of_nonsingularDiagonal_symm`,
  `Matrix.isDiscreteDiagStable_of_isSchurStable_of_isSymm`,
  `Matrix.isDiscreteDiagStable_fin_two_iff`,
  `Matrix.isDiscreteDiagStable_of_isSchurStable_entrywiseAbs`,
  `Matrix.isSchurStable_iff_isDiscreteDiagStable_of_isEntrywiseNonneg`,
  `Matrix.IsDiscreteDiagStable.diagonal_mul_of_le_one`.
* `Matrix.isSchurStable_of_isUpperTriangular_iff`,
  `Matrix.isSchurStable_of_isLowerTriangular_iff`,
  `Matrix.isDiscreteDiagStable_of_isUpperTriangular_of_isSchurStable`,
  `Matrix.isDiscreteDiagStable_of_isLowerTriangular_of_isSchurStable`,
  `Matrix.isDiscreteDiagStable_diagonal_mul_of_isUpperTriangular_of_isSchurStable`,
  `Matrix.isDiscreteDiagStable_diagonal_mul_of_isLowerTriangular_of_isSchurStable`.
* `Matrix.exists_isDiscreteDiagStable_not_isSchurStable_entrywiseAbs_fin_two`,
  `Matrix.exists_isSchurStable_not_isDiscreteDiagStable_fin_two`.
-/

public section

open Filter WithLp
open scoped Matrix MatrixOrder Topology

namespace Matrix

open PaperLib.Matrix (IsPosDiagMatrix isPosDiagMatrix_diagonal_iff isPosDiagMatrix_one
  isPosDiagMatrix_iff)

variable {ι : Type*}

/-! ### Positive and Nonsingular Diagonal Matrices -/

/-- The nonsingular inverse of a real diagonal matrix with nonzero diagonal entries is the
diagonal matrix of entrywise reciprocals. -/
theorem inv_diagonal_eq [Fintype ι] [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal d⁻¹ := by
  rw [Matrix.inv_diagonal, Ring.inverse_of_isUnit (Pi.isUnit_iff.mpr fun k ↦ (hd k).isUnit)]
  ext i j
  simp

/-- Every positive diagonal matrix is positive definite. -/
theorem IsPosDiagMatrix.posDef [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    D.PosDef := by
  rcases hD with ⟨d, hd, rfl⟩
  exact PosDef.diagonal hd

/-- Every positive diagonal matrix is Hermitian. -/
theorem IsPosDiagMatrix.isHermitian [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    D.IsHermitian :=
  (IsPosDiagMatrix.posDef hD).isHermitian

/-- Every positive diagonal matrix on a finite index type is invertible. -/
theorem IsPosDiagMatrix.isUnit [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : IsPosDiagMatrix D) : IsUnit D :=
  (IsPosDiagMatrix.posDef hD).isUnit

/-- The inverse of a positive diagonal matrix is positive diagonal. -/
theorem IsPosDiagMatrix.inv [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : IsPosDiagMatrix D) : IsPosDiagMatrix D⁻¹ := by
  rcases hD with ⟨d, hd, rfl⟩
  exact ⟨d⁻¹, fun i ↦ inv_pos.mpr (hd i), inv_diagonal_eq fun i ↦ (hd i).ne'⟩

/-- The product of two positive diagonal matrices is positive diagonal. -/
theorem IsPosDiagMatrix.mul [Fintype ι] [DecidableEq ι] {D₁ D₂ : Matrix ι ι ℝ}
    (h₁ : IsPosDiagMatrix D₁) (h₂ : IsPosDiagMatrix D₂) : IsPosDiagMatrix (D₁ * D₂) := by
  rcases h₁ with ⟨d₁, hd₁, rfl⟩
  rcases h₂ with ⟨d₂, hd₂, rfl⟩
  exact ⟨fun i ↦ d₁ i * d₂ i, fun i ↦ mul_pos (hd₁ i) (hd₂ i), by rw [diagonal_mul_diagonal]⟩

/-- A real square matrix $\Omega$ is a nonsingular diagonal matrix if
$\Omega = \mathrm{diag}(\omega)$ for some nowhere-vanishing vector $\omega$. -/
def IsNonsingularDiagonal [DecidableEq ι] (Ω : Matrix ι ι ℝ) : Prop :=
  ∃ ω : ι → ℝ, (∀ i, ω i ≠ 0) ∧ Ω = diagonal ω

/-- Definitional unfolding of `Matrix.IsNonsingularDiagonal`. -/
theorem isNonsingularDiagonal_def [DecidableEq ι] (Ω : Matrix ι ι ℝ) :
    Ω.IsNonsingularDiagonal = (∃ ω : ι → ℝ, (∀ i, ω i ≠ 0) ∧ Ω = diagonal ω) := by rfl

/-- Characterization of `Matrix.IsNonsingularDiagonal` as an equivalence. -/
@[grind =]
theorem isNonsingularDiagonal_iff [DecidableEq ι] {Ω : Matrix ι ι ℝ} :
    Ω.IsNonsingularDiagonal ↔ ∃ ω : ι → ℝ, (∀ i, ω i ≠ 0) ∧ Ω = diagonal ω := by rfl

/-- A diagonal matrix `diagonal ω` is nonsingular diagonal iff every entry of `ω` is nonzero. -/
@[simp]
theorem isNonsingularDiagonal_diagonal_iff [DecidableEq ι] (ω : ι → ℝ) :
    (diagonal ω).IsNonsingularDiagonal ↔ ∀ i, ω i ≠ 0 :=
  ⟨fun ⟨_, hω', hEq⟩ i ↦ (diagonal_eq_diagonal_iff.mp hEq i) ▸ hω' i, fun hω ↦ ⟨ω, hω, rfl⟩⟩

/-- Every positive diagonal matrix is nonsingular diagonal. -/
theorem IsPosDiagMatrix.isNonsingularDiagonal [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : IsPosDiagMatrix D) : D.IsNonsingularDiagonal := by
  rcases hD with ⟨d, hd, rfl⟩
  exact ⟨d, fun i ↦ (hd i).ne', rfl⟩

/-- Transposition fixes every nonsingular diagonal matrix. -/
theorem IsNonsingularDiagonal.transpose_eq [DecidableEq ι] {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.IsNonsingularDiagonal) : Ωᵀ = Ω := by
  rcases hΩ with ⟨ω, -, rfl⟩
  exact diagonal_transpose ω

/-- Every nonsingular diagonal matrix on a finite index type is invertible. -/
theorem IsNonsingularDiagonal.isUnit [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.IsNonsingularDiagonal) : IsUnit Ω := by
  rcases hΩ with ⟨ω, hω, rfl⟩
  rw [isUnit_iff_isUnit_det, det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hω i)

/-- The inverse of a nonsingular diagonal matrix is nonsingular diagonal. -/
theorem IsNonsingularDiagonal.inv [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℝ}
    (hΩ : Ω.IsNonsingularDiagonal) : Ω⁻¹.IsNonsingularDiagonal := by
  rcases hΩ with ⟨ω, hω, rfl⟩
  exact ⟨ω⁻¹, fun i ↦ inv_ne_zero (hω i), inv_diagonal_eq hω⟩

/-- For any nonsingular diagonal matrix $\Omega$, $\Omega^\top \Omega$ is positive diagonal. -/
theorem IsNonsingularDiagonal.posDiagMatrix_transpose_mul_self [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsNonsingularDiagonal) : IsPosDiagMatrix (Ωᵀ * Ω) := by
  rcases hΩ with ⟨ω, hω, rfl⟩
  refine ⟨fun i ↦ ω i * ω i, fun i ↦ mul_self_pos.mpr (hω i), ?_⟩
  rw [diagonal_transpose, diagonal_mul_diagonal]

/-! ### Discrete-Time Diagonal Stability (DTDS) -/

/-- A real square matrix $A$ is discrete-time diagonally stable (DTDS) if there exists a positive
diagonal matrix $D$ such that $D - A^\top D A$ is positive definite. -/
def IsDiscreteDiagStable [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ D : Matrix ι ι ℝ, IsPosDiagMatrix D ∧ (D - Aᵀ * D * A).PosDef

/-- Definitional unfolding of `Matrix.IsDiscreteDiagStable`. -/
theorem isDiscreteDiagStable_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.IsDiscreteDiagStable =
      (∃ D : Matrix ι ι ℝ, IsPosDiagMatrix D ∧ (D - Aᵀ * D * A).PosDef) := by rfl

/-- Characterization of `Matrix.IsDiscreteDiagStable` as an equivalence. -/
@[grind =]
theorem isDiscreteDiagStable_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} :
    A.IsDiscreteDiagStable ↔
      ∃ D : Matrix ι ι ℝ, IsPosDiagMatrix D ∧ (D - Aᵀ * D * A).PosDef := by rfl

/-- Coordinate-vector characterization of discrete-time diagonal stability. -/
theorem isDiscreteDiagStable_iff_exists_pos_vec [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    A.IsDiscreteDiagStable ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (diagonal d - Aᵀ * diagonal d * A).PosDef :=
  ⟨fun ⟨_, ⟨d, hd, rfl⟩, hpos⟩ ↦ ⟨d, hd, hpos⟩,
    fun ⟨d, hd, hpos⟩ ↦ ⟨diagonal d, ⟨d, hd, rfl⟩, hpos⟩⟩

/-- Every discrete-time diagonally stable matrix is Schur stable. -/
theorem IsDiscreteDiagStable.isSchurStable [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsDiscreteDiagStable) : A.IsSchurStable := by
  rcases hA with ⟨D, hD, hpos⟩
  exact isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨D, D - Aᵀ * D * A, IsPosDiagMatrix.posDef hD, hpos, steinLinearMap_apply A D⟩

private theorem dotProduct_self_eq_norm_sq [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x = ‖toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private noncomputable def l2Norm [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) : ℝ :=
  ‖(toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans LinearMap.toContinuousLinearMap B‖

private theorem l2Norm_transpose [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    l2Norm Bᵀ = l2Norm B := by
  open scoped Matrix.Norms.L2Operator in
  change ‖Bᵀ‖ = ‖B‖
  open scoped Matrix.Norms.L2Operator in
  rw [← conjTranspose_eq_transpose_of_trivial]
  open scoped Matrix.Norms.L2Operator in
  exact l2_opNorm_conjTranspose B

private theorem l2Norm_transpose_mul_self [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    l2Norm (Bᵀ * B) = l2Norm B * l2Norm B := by
  open scoped Matrix.Norms.L2Operator in
  change ‖Bᵀ * B‖ = ‖B‖ * ‖B‖
  open scoped Matrix.Norms.L2Operator in
  rw [← conjTranspose_eq_transpose_of_trivial]
  open scoped Matrix.Norms.L2Operator in
  exact l2_opNorm_conjTranspose_mul_self B

private theorem l2Norm_mulVec_le [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    ‖toLp 2 (B *ᵥ x)‖ ≤ l2Norm B * ‖toLp 2 x‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact l2_opNorm_mulVec B (toLp 2 x)

private theorem continuous_l2Norm [Fintype ι] [DecidableEq ι] :
    Continuous (fun B : Matrix ι ι ℝ ↦ l2Norm B) := by
  let f : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    ((toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap).toLinearMap
  exact f.continuous_of_finiteDimensional.norm

private theorem dotProduct_transpose_mul_self [Fintype ι] (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = ‖toLp 2 (B *ᵥ x)‖ ^ 2 := by
  rw [← dotProduct_self_eq_norm_sq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem posDef_one_sub_transpose_mul_self_iff_l2Norm_lt_one
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (1 - Bᵀ * B).PosDef ↔ l2Norm B < 1 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨fun _ ↦ ?_, fun _ ↦ PosDef.of_dotProduct_mulVec_pos
        (isHermitian_one.sub (isHermitian_conjTranspose_mul_self B))
        fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
    rw [Subsingleton.elim B 0]
    simp [l2Norm]
  · let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      (toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans LinearMap.toContinuousLinearMap B
    have hnormB : l2Norm B = ‖T‖ := rfl
    have hTx : ∀ x : EuclideanSpace ℝ ι, T x = toLp 2 (B *ᵥ x.ofLp) := fun _ ↦ rfl
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · have hlt_vec : ∀ x : EuclideanSpace ℝ ι, x ≠ 0 → ‖T x‖ < ‖x‖ := by
        intro x hx
        have hx' : x.ofLp ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr hx
        have hq := hpos.dotProduct_mulVec_pos hx'
        simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_self_eq_norm_sq, dotProduct_transpose_mul_self, toLp_ofLp, sub_pos] at hq
        rw [← hTx x] at hq
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) hq
      have hne : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
        obtain ⟨i₀⟩ := hNonempty
        exact ⟨EuclideanSpace.single i₀ 1, by simp⟩
      obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn hne
          T.continuous.norm.continuousOn
      have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀_mem
      have hx₀_ne : x₀ ≠ 0 := by intro h; simp [h] at hx₀_norm
      have hT_le : ‖T‖ ≤ ‖T x₀‖ := by
        refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
        by_cases hx : x = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
            simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
          have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T x₀‖ := hx₀_max hmem
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)] at hle
          calc
            ‖T x‖ = ‖x‖ * (‖x‖⁻¹ * ‖T x‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
            _ ≤ ‖x‖ * ‖T x₀‖ := mul_le_mul_of_nonneg_left hle hx_pos.le
            _ = ‖T x₀‖ * ‖x‖ := mul_comm _ _
      rw [hnormB]
      exact hT_le.trans_lt (by simpa [hx₀_norm] using hlt_vec x₀ hx₀_ne)
    · have hH : (1 - Bᵀ * B).IsHermitian :=
        isHermitian_one.sub (isHermitian_conjTranspose_mul_self B)
      refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
      have hx_norm : 0 < ‖toLp 2 x‖ := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hx)
      have hBx_le : ‖toLp 2 (B *ᵥ x)‖ ≤ l2Norm B * ‖toLp 2 x‖ := l2Norm_mulVec_le B x
      have hBx_lt : ‖toLp 2 (B *ᵥ x)‖ < ‖toLp 2 x‖ :=
        hBx_le.trans_lt (by simpa using mul_lt_mul_of_pos_right hlt hx_norm)
      simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_self_eq_norm_sq, dotProduct_transpose_mul_self, sub_pos]
      nlinarith [norm_nonneg (toLp 2 (B *ᵥ x))]

private theorem posDef_diag_sub_iff_l2Norm_lt_one [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d - Aᵀ * diagonal d * A).PosDef ↔
      l2Norm (diagonal (fun i ↦ √(d i)) * A * diagonal (fun i ↦ (√(d i))⁻¹)) < 1 := by
  let S : Matrix ι ι ℝ := diagonal (fun i ↦ √(d i))
  let Si : Matrix ι ι ℝ := diagonal (fun i ↦ (√(d i))⁻¹)
  have hS_pos : IsPosDiagMatrix S :=
    isPosDiagMatrix_diagonal_iff.mpr fun i ↦ Real.sqrt_pos.mpr (hd i)
  have hSS : S * S = diagonal d := by
    dsimp [S]
    rw [diagonal_mul_diagonal]
    congr with i
    exact Real.mul_self_sqrt (hd i).le
  have hSSi : S * Si = 1 := by
    dsimp [S, Si]
    rw [diagonal_mul_diagonal]
    convert diagonal_one using 2
    ext i
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))
  have hSiS : Si * S = 1 := by
    dsimp [S, Si]
    rw [diagonal_mul_diagonal]
    convert diagonal_one using 2
    ext i
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))
  have hconj : diagonal d - Aᵀ * diagonal d * A =
      star S * (1 - (S * A * Si)ᵀ * (S * A * Si)) * S := by
    rw [show star S = S from IsPosDiagMatrix.isHermitian hS_pos, transpose_mul, transpose_mul,
      PaperLib.Matrix.IsPosDiagMatrix.transpose_eq hS_pos, show Siᵀ = Si from diagonal_transpose _]
    calc
      diagonal d - Aᵀ * diagonal d * A = S * S - Aᵀ * (S * S) * A := by rw [hSS]
      _ = S * S - (S * Si) * Aᵀ * (S * S) * A * (Si * S) := by rw [hSSi, hSiS, one_mul, mul_one]
      _ = S * (1 - Si * (Aᵀ * S) * (S * A * Si)) * S := by
        simp [mul_sub, sub_mul, Matrix.mul_assoc]
  rw [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff (IsPosDiagMatrix.isUnit hS_pos),
    posDef_one_sub_transpose_mul_self_iff_l2Norm_lt_one]

/-- A real square matrix is discrete-time diagonally stable if and only if its transpose is. -/
@[simp]
theorem isDiscreteDiagStable_transpose_iff [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Aᵀ.IsDiscreteDiagStable ↔ A.IsDiscreteDiagStable := by
  suffices ∀ B : Matrix ι ι ℝ, B.IsDiscreteDiagStable → Bᵀ.IsDiscreteDiagStable from
    ⟨fun h ↦ by simpa using this Aᵀ h, this A⟩
  intro B hB
  rcases (isDiscreteDiagStable_iff_exists_pos_vec B).mp hB with ⟨d, hd, hpos⟩
  rw [posDef_diag_sub_iff_l2Norm_lt_one B hd] at hpos
  rw [isDiscreteDiagStable_iff_exists_pos_vec]
  refine ⟨d⁻¹, fun i ↦ inv_pos.mpr (hd i), ?_⟩
  rw [posDef_diag_sub_iff_l2Norm_lt_one Bᵀ (d := d⁻¹) (fun i ↦ inv_pos.mpr (hd i))]
  have hsqrt_inv : (fun i ↦ √(d⁻¹ i)) = fun i ↦ (√(d i))⁻¹ := by
    ext i
    exact Real.sqrt_inv (d i)
  have hinv_sqrt_inv : (fun i ↦ (√(d⁻¹ i))⁻¹) = fun i ↦ √(d i) := by
    ext i
    rw [Pi.inv_apply, Real.sqrt_inv, inv_inv]
  have hT : diagonal (fun i ↦ √(d⁻¹ i)) * Bᵀ * diagonal (fun i ↦ (√(d⁻¹ i))⁻¹) =
      (diagonal (fun i ↦ √(d i)) * B * diagonal (fun i ↦ (√(d i))⁻¹))ᵀ := by
    rw [hsqrt_inv, hinv_sqrt_inv]
    simp [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [hT, l2Norm_transpose]
  exact hpos

/-- Discrete-time diagonal stability is invariant under similarity by positive diagonal matrices. -/
theorem isDiscreteDiagStable_conj_posDiagMatrix_iff [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {D : Matrix ι ι ℝ} (hD : IsPosDiagMatrix D) :
    (D * A * D⁻¹).IsDiscreteDiagStable ↔ A.IsDiscreteDiagStable := by
  have hforward : ∀ (M : Matrix ι ι ℝ) {E : Matrix ι ι ℝ},
      IsPosDiagMatrix E → M.IsDiscreteDiagStable → (E * M * E⁻¹).IsDiscreteDiagStable := by
    intro M E hE ⟨P, hP, hpos⟩
    have hEi : IsPosDiagMatrix E⁻¹ := IsPosDiagMatrix.inv hE
    let Q : Matrix ι ι ℝ := E⁻¹ * P * E⁻¹
    refine ⟨Q, IsPosDiagMatrix.mul (IsPosDiagMatrix.mul hEi hP) hEi, ?_⟩
    have huE : IsUnit E.det := (isUnit_iff_isUnit_det E).mp (IsPosDiagMatrix.isUnit hE)
    have hEEi : E * E⁻¹ = 1 := mul_nonsing_inv E huE
    have hEiE : E⁻¹ * E = 1 := nonsing_inv_mul E huE
    have hconj : Q - (E * M * E⁻¹)ᵀ * Q * (E * M * E⁻¹) =
        star E⁻¹ * (P - Mᵀ * P * M) * E⁻¹ := by
      dsimp [Q]
      rw [show star E⁻¹ = E⁻¹ from IsPosDiagMatrix.isHermitian hEi, transpose_mul, transpose_mul,
        PaperLib.Matrix.IsPosDiagMatrix.transpose_eq hE,
        PaperLib.Matrix.IsPosDiagMatrix.transpose_eq hEi]
      calc
        E⁻¹ * P * E⁻¹ - E⁻¹ * (Mᵀ * E) * (E⁻¹ * P * E⁻¹) * (E * M * E⁻¹) =
            E⁻¹ * P * E⁻¹ - E⁻¹ * Mᵀ * (E * E⁻¹) * P * (E⁻¹ * E) * M * E⁻¹ := by
          simp [Matrix.mul_assoc]
        _ = E⁻¹ * (P - Mᵀ * P * M) * E⁻¹ := by
          rw [hEEi, hEiE]
          simp [mul_sub, sub_mul, Matrix.mul_assoc]
    rwa [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff (IsPosDiagMatrix.isUnit hEi)]
  refine ⟨fun h ↦ ?_, hforward A hD⟩
  have h1 := hforward (D * A * D⁻¹) (IsPosDiagMatrix.inv hD) h
  have hDiD : D⁻¹ * D = 1 :=
    nonsing_inv_mul D ((isUnit_iff_isUnit_det D).mp (IsPosDiagMatrix.isUnit hD))
  have hDiDi : D⁻¹ * (D⁻¹)⁻¹ = 1 :=
    mul_nonsing_inv D⁻¹
      ((isUnit_iff_isUnit_det D⁻¹).mp (IsPosDiagMatrix.isUnit (IsPosDiagMatrix.inv hD)))
  have hEq : D⁻¹ * (D * A * D⁻¹) * (D⁻¹)⁻¹ = A := by
    calc
      D⁻¹ * (D * A * D⁻¹) * (D⁻¹)⁻¹ = (D⁻¹ * D) * A * (D⁻¹ * (D⁻¹)⁻¹) := by
        simp [Matrix.mul_assoc]
      _ = A := by rw [hDiD, hDiDi, one_mul, mul_one]
  rwa [hEq] at h1

/-- If $A$ is Schur stable and $\Omega A \Omega^{-1}$ is symmetric for some nonsingular diagonal
matrix $\Omega$, then $A$ is discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_of_isSchurStable_of_nonsingularDiagonal_symm
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hSchur : A.IsSchurStable)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsNonsingularDiagonal) (hSymm : (Ω * A * Ω⁻¹).IsSymm) :
    A.IsDiscreteDiagStable := by
  let B : Matrix ι ι ℝ := Ω * A * Ω⁻¹
  have hΩ_unit : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ.isUnit
  have hΩiΩ : Ω⁻¹ * Ω = 1 := nonsing_inv_mul Ω hΩ_unit
  have hΩΩi : Ω * Ω⁻¹ = 1 := mul_nonsing_inv Ω hΩ_unit
  have hBΩ : B * Ω = Ω * A := by dsimp [B]; rw [Matrix.mul_assoc, hΩiΩ, mul_one]
  have hBT : Bᵀ = B := hSymm
  have hΩB : Ω * B = Aᵀ * Ω := by
    calc
      Ω * B = (B * Ω)ᵀ := by rw [transpose_mul, hΩ.transpose_eq, hBT]
      _ = Aᵀ * Ω := by rw [hBΩ, transpose_mul, hΩ.transpose_eq]
  have hB_pow : ∀ k : ℕ, B ^ k = Ω * A ^ k * Ω⁻¹ := fun k ↦ by
    induction k with
    | zero => simp [hΩΩi]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        Ω * A ^ k * Ω⁻¹ * (Ω * A * Ω⁻¹) = Ω * A ^ k * (Ω⁻¹ * Ω) * A * Ω⁻¹ := by
          simp [Matrix.mul_assoc]
        _ = Ω * (A ^ k * A) * Ω⁻¹ := by rw [hΩiΩ]; simp [Matrix.mul_assoc]
  have hB_pow_zero : Tendsto (fun k : ℕ ↦ B ^ k) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ Ω * M * Ω⁻¹) := by fun_prop
    have hcomp := (hcont.tendsto 0).comp (isSchurStable_iff.mp hSchur)
    simp only [mul_zero, zero_mul] at hcomp
    exact hcomp.congr fun k ↦ (hB_pow k).symm
  have hB_norm_pow : ∀ m : ℕ, l2Norm (B ^ (2 ^ m)) = l2Norm B ^ (2 ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsymm_m : (B ^ (2 ^ m))ᵀ = B ^ (2 ^ m) := by rw [transpose_pow, hBT]
      have hmul : B ^ (2 ^ (m + 1)) = (B ^ (2 ^ m))ᵀ * B ^ (2 ^ m) := by
        rw [hsymm_m, ← pow_add, ← mul_two, ← pow_succ]
      rw [hmul, l2Norm_transpose_mul_self, ih, pow_succ, mul_two, pow_add]
  have hB_lt_one : l2Norm B < 1 := by
    have hnorm_tend : Tendsto (fun k : ℕ ↦ l2Norm (B ^ k)) atTop (𝓝 0) := by
      have h0 : l2Norm (0 : Matrix ι ι ℝ) = 0 := by simp [l2Norm]
      have hcomp := (continuous_l2Norm.tendsto 0).comp hB_pow_zero
      rw [h0] at hcomp
      exact hcomp
    have hev : ∀ᶠ k : ℕ in atTop, l2Norm (B ^ k) < 1 :=
      hnorm_tend.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    have h2N := hN (2 ^ N) (Nat.le_of_lt Nat.lt_two_pow_self)
    rw [hB_norm_pow N] at h2N
    by_contra! hge
    have : (1 : ℝ) ≤ l2Norm B ^ (2 ^ N) := one_le_pow₀ hge
    linarith
  have hB2_posDef : (1 - Bᵀ * B).PosDef :=
    (posDef_one_sub_transpose_mul_self_iff_l2Norm_lt_one B).mpr hB_lt_one
  let D : Matrix ι ι ℝ := Ωᵀ * Ω
  refine ⟨D, hΩ.posDiagMatrix_transpose_mul_self, ?_⟩
  have hconj : D - Aᵀ * D * A = star Ω * (1 - Bᵀ * B) * Ω := by
    dsimp [D]
    rw [show star Ω = Ω from hΩ.transpose_eq, hΩ.transpose_eq, hBT]
    calc
      Ω * Ω - Aᵀ * (Ω * Ω) * A = Ω * Ω - (Aᵀ * Ω) * (Ω * A) := by simp [Matrix.mul_assoc]
      _ = Ω * (1 - B * B) * Ω := by
        rw [← hΩB, ← hBΩ]
        simp [mul_sub, sub_mul, Matrix.mul_assoc]
  rwa [hconj, Matrix.IsUnit.posDef_star_left_conjugate_iff hΩ.isUnit]

/-- Every symmetric Schur-stable matrix is discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_of_isSchurStable_of_isSymm [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hSchur : A.IsSchurStable) (hSymm : A.IsSymm) :
    A.IsDiscreteDiagStable :=
  isDiscreteDiagStable_of_isSchurStable_of_nonsingularDiagonal_symm hSchur
    (IsPosDiagMatrix.isNonsingularDiagonal isPosDiagMatrix_one) (by simpa using hSymm)

/-! ### Exact $2 \times 2$ Criterion for Discrete-Time Diagonal Stability -/

private theorem posDef_fin_two_iff_entry_and_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) :
    M.PosDef ↔ 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have hM10 : M 1 0 = M 0 1 := by simpa using congrFun (congrFun hSymm.eq 0) 1
  have hquad : ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := fun x ↦ by
    simp [Fin.sum_univ_two, dotProduct, mulVec, hM10]; ring
  have hcomplete : ∀ x : Fin 2 → ℝ, M 0 0 * (x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := fun x ↦ by
    rw [hquad x]; ring
  have h10_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨?_, ?_⟩, fun ⟨h00, hdet⟩ ↦ ⟨hSymm, fun x hx ↦ ?_⟩⟩
  · have h1 := hpos h10_ne
    rw [star_trivial, hquad ![1, 0]] at h1
    simp at h1
    linarith
  · have h00 : 0 < M 0 0 := by
      have h1 := hpos h10_ne
      rw [star_trivial, hquad ![1, 0]] at h1
      simp at h1
      linarith
    have hne : ![-M 0 1, M 0 0] ≠ 0 := fun h0 ↦ h00.ne' (by simpa using congrFun h0 1)
    have h2 := hpos hne
    rw [star_trivial] at h2
    have hc := hcomplete ![-M 0 1, M 0 0]
    simp only [cons_val_zero, cons_val_one] at hc
    exact pos_of_mul_pos_left
      (by nlinarith : 0 < (M 0 0 * M 1 1 - M 0 1 ^ 2) * M 0 0 ^ 2) (sq_nonneg (M 0 0))
  · rw [star_trivial]
    have hc := hcomplete x
    have hprod_pos : 0 < M 0 0 * (x ⬝ᵥ (M *ᵥ x)) := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
        rw [hc, hx1]
        have : 0 < (M 0 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
        linarith
      · have : 0 < (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 :=
          mul_pos hdet (sq_pos_of_ne_zero hx1)
        nlinarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
    exact pos_of_mul_pos_right hprod_pos h00.le

/-- Exact determinant-trace characterization of $2 \times 2$ discrete-time diagonal stability:
$A \in \mathbb{R}^{2 \times 2}$ is DTDS if and only if $|\det A| < 1$,
$|A_{00} + A_{11}| < 1 + \det A$, and $|A_{00} - A_{11}| < 1 - \det A$. -/
theorem isDiscreteDiagStable_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsDiscreteDiagStable ↔
      |A.det| < 1 ∧ |A 0 0 + A 1 1| < 1 + A.det ∧ |A 0 0 - A 1 1| < 1 - A.det := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let Δ := A.det
  have hΔ : Δ = a * d - b * c := by simp [Δ, a, b, c, d, det_fin_two]
  let K := 1 - a ^ 2 - d ^ 2 + Δ ^ 2
  let Uplus := (1 + Δ) ^ 2 - (a + d) ^ 2
  let Uminus := (1 - Δ) ^ 2 - (a - d) ^ 2
  let Mq (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    diagonal ![1, q] - Aᵀ * diagonal ![1, q] * A
  have hMq_entries : ∀ q : ℝ, Mq q 0 0 = 1 - a ^ 2 - c ^ 2 * q ∧
      Mq q 0 1 = -(a * b + c * d * q) ∧ Mq q 1 1 = (1 - d ^ 2) * q - b ^ 2 ∧
      Mq q 0 0 * Mq q 1 1 - Mq q 0 1 ^ 2 = -c ^ 2 * q ^ 2 + K * q - b ^ 2 := fun q ↦ by
    have h00 : Mq q 0 0 = 1 - a ^ 2 - c ^ 2 * q := by
      dsimp [Mq, a, c]; simp [Fin.sum_univ_two, Matrix.mul_apply, diagonal]; ring
    have h01 : Mq q 0 1 = -(a * b + c * d * q) := by
      dsimp [Mq, a, b, c, d]; simp [Fin.sum_univ_two, Matrix.mul_apply, diagonal]; ring
    have h11 : Mq q 1 1 = (1 - d ^ 2) * q - b ^ 2 := by
      dsimp [Mq, b, d]; simp [Fin.sum_univ_two, Matrix.mul_apply, diagonal]; ring
    refine ⟨h00, h01, h11, ?_⟩
    rw [h00, h11, h01]; dsimp [K]; rw [hΔ]; ring
  refine ⟨fun hDTDS ↦ ?_, fun ⟨_, hplus, hminus⟩ ↦ ?_⟩
  · rcases (isDiscreteDiagStable_iff_exists_pos_vec A).mp hDTDS with ⟨w, hw, hpos⟩
    have hw0 : 0 < w 0 := hw 0
    have hw1 : 0 < w 1 := hw 1
    let q : ℝ := w 1 / w 0
    have hq : 0 < q := div_pos hw1 hw0
    have hMq_eq : Mq q = (w 0)⁻¹ • (diagonal w - Aᵀ * diagonal w * A) := by
      have hdiag : diagonal ![1, q] = (w 0)⁻¹ • diagonal w := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [q, diagonal, inv_mul_cancel₀ hw0.ne', div_eq_inv_mul]
      dsimp [Mq]; rw [hdiag]; simp [smul_sub]
    have hM_pos : (Mq q).PosDef := hMq_eq ▸ hpos.smul (inv_pos.mpr hw0)
    rcases hMq_entries q with ⟨hM00_eq, _hM01_eq, hM11_eq, hdet_poly⟩
    have hM_crit := (posDef_fin_two_iff_entry_and_det hM_pos.isHermitian).mp hM_pos
    have hM00_pos : 0 < Mq q 0 0 := hM_crit.1
    have hMdet_pos : 0 < Mq q 0 0 * Mq q 1 1 - Mq q 0 1 ^ 2 := hM_crit.2
    have hM11_pos : 0 < Mq q 1 1 := by nlinarith [sq_nonneg (Mq q 0 1)]
    have hid_Δ : (1 - Δ ^ 2) * q =
        q * Mq q 0 0 + (a ^ 2 + c ^ 2 * q) * Mq q 1 1 + (a * b + c * d * q) ^ 2 := by
      rw [hM00_eq, hM11_eq, hΔ]; ring
    have hid_plus : Uplus * q = (Mq q 0 0 * Mq q 1 1 - Mq q 0 1 ^ 2) + (c * q - b) ^ 2 := by
      rw [hdet_poly]; dsimp [Uplus, K]; rw [hΔ]; ring
    have hid_minus : Uminus * q = (Mq q 0 0 * Mq q 1 1 - Mq q 0 1 ^ 2) + (c * q + b) ^ 2 := by
      rw [hdet_poly]; dsimp [Uminus, K]; rw [hΔ]; ring
    have h1_sub_Δ2 : 0 < 1 - Δ ^ 2 := by
      have hnonneg : 0 ≤ a ^ 2 + c ^ 2 * q := by positivity
      refine pos_of_mul_pos_left ?_ hq.le
      rw [hid_Δ]
      nlinarith [sq_nonneg (a * b + c * d * q)]
    have hΔ_abs : |Δ| < 1 := by simpa using sq_lt_sq.mp (by linarith : Δ ^ 2 < 1 ^ 2)
    have h1_add_Δ : 0 < 1 + Δ := by linarith [abs_lt.mp hΔ_abs]
    have h1_sub_Δ : 0 < 1 - Δ := by linarith [abs_lt.mp hΔ_abs]
    have hUplus_pos : 0 < Uplus :=
      pos_of_mul_pos_left (by rw [hid_plus]; nlinarith [sq_nonneg (c * q - b)]) hq.le
    have hUminus_pos : 0 < Uminus :=
      pos_of_mul_pos_left (by rw [hid_minus]; nlinarith [sq_nonneg (c * q + b)]) hq.le
    refine ⟨hΔ_abs, ?_, ?_⟩
    · have hsq : (a + d) ^ 2 < (1 + Δ) ^ 2 := by dsimp [Uplus] at hUplus_pos; linarith
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_pos h1_add_Δ] at habs
    · have hsq : (a - d) ^ 2 < (1 - Δ) ^ 2 := by dsimp [Uminus] at hUminus_pos; linarith
      have habs := sq_lt_sq.mp hsq
      rwa [abs_of_pos h1_sub_Δ] at habs
  · rw [isDiscreteDiagStable_iff_exists_pos_vec]
    let L1 := 1 + Δ - (a + d)
    let L2 := 1 + Δ + (a + d)
    let L3 := 1 - Δ - (a - d)
    let L4 := 1 - Δ + (a - d)
    have hL1 : 0 < L1 := by dsimp [L1]; linarith [abs_lt.mp hplus]
    have hL2 : 0 < L2 := by dsimp [L2]; linarith [abs_lt.mp hplus]
    have hL3 : 0 < L3 := by dsimp [L3]; linarith [abs_lt.mp hminus]
    have hL4 : 0 < L4 := by dsimp [L4]; linarith [abs_lt.mp hminus]
    have hK_pos : 0 < K := by
      have : K = (L1 * L2 + L3 * L4) / 2 := by dsimp [K, L1, L2, L3, L4]; ring
      rw [this]; positivity
    have h1a2_pos : 0 < 1 - a ^ 2 := by
      have : 1 - a ^ 2 = (L1 + L3) * (L2 + L4) / 4 := by dsimp [L1, L2, L3, L4]; ring
      rw [this]; positivity
    have h1a2_sub_K : 1 - a ^ 2 - K / 2 = (L1 * L4 + L2 * L3) / 4 := by
      dsimp [K, L1, L2, L3, L4]; ring
    have hdisc_eq : K ^ 2 - 4 * b ^ 2 * c ^ 2 = L1 * L2 * L3 * L4 := by
      dsimp [K, L1, L2, L3, L4]; rw [hΔ]; ring
    have hexists_q : ∃ q : ℝ, 0 < q ∧ 0 < 1 - a ^ 2 - c ^ 2 * q ∧
        0 < -c ^ 2 * q ^ 2 + K * q - b ^ 2 := by
      by_cases hc0 : c = 0
      · refine ⟨(b ^ 2 + 1) / K, by positivity, by simp [hc0, h1a2_pos], ?_⟩
        simp [hc0, mul_div_cancel₀ _ hK_pos.ne']
      · refine ⟨K / (2 * c ^ 2), by positivity, ?_, ?_⟩
        · have hsimp : 1 - a ^ 2 - c ^ 2 * (K / (2 * c ^ 2)) = 1 - a ^ 2 - K / 2 := by
            field_simp [hc0]
          rw [hsimp, h1a2_sub_K]; positivity
        · have hsimp : -c ^ 2 * (K / (2 * c ^ 2)) ^ 2 + K * (K / (2 * c ^ 2)) - b ^ 2 =
              (K ^ 2 - 4 * b ^ 2 * c ^ 2) / (4 * c ^ 2) := by field_simp [hc0]; ring
          rw [hsimp, hdisc_eq]; positivity
    rcases hexists_q with ⟨q, hq, hM00, hMdet⟩
    have hw : ∀ i : Fin 2, 0 < (![1, q] : Fin 2 → ℝ) i :=
      fun i ↦ by fin_cases i; exacts [zero_lt_one, hq]
    refine ⟨![1, q], hw, ?_⟩
    have hM_symm : (Mq q).IsSymm := (PosDef.diagonal hw).isHermitian.sub
      ((PosDef.diagonal hw).posSemidef.conjTranspose_mul_mul_same A).isHermitian
    rw [posDef_fin_two_iff_entry_and_det hM_symm]
    rcases hMq_entries q with ⟨hM00_eq, -, -, hdet_poly⟩
    exact ⟨hM00_eq.symm ▸ hM00, hdet_poly.symm ▸ hMdet⟩

/-! ### Entrywise Modulus, Nonnegative Matrices, and Sub-Unit Diagonal Scaling -/

private theorem sq_sum_mul_le_sum_mul_sum_sq [Fintype ι] (w y : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j : ι, w j * y j) ^ 2 ≤ (∑ j : ι, w j) * (∑ j : ι, w j * y j ^ 2) := by
  have hid : 2 * ((∑ k : ι, w k) * (∑ j : ι, w j * y j ^ 2) - (∑ j : ι, w j * y j) ^ 2) =
      ∑ j : ι, ∑ k : ι, w j * w k * (y j - y k) ^ 2 := by
    have h1 : ∑ j : ι, ∑ k : ι, w j * w k * (y j - y k) ^ 2 = ∑ j : ι, ∑ k : ι,
        (w k * (w j * y j ^ 2) - 2 * (w j * y j) * (w k * y k) + w j * (w k * y k ^ 2)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
    ring
  have hnonneg : 0 ≤ ∑ j : ι, ∑ k : ι, w j * w k * (y j - y k) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hw j) (hw k)) (sq_nonneg _)
  linarith

/-- If the entrywise modulus $|A|$ is Schur stable, then $A$ is discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_of_isSchurStable_entrywiseAbs [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hSchur : A.entrywiseAbs.IsSchurStable) : A.IsDiscreteDiagStable := by
  let B : Matrix ι ι ℝ := A.entrywiseAbs
  have hB_nn : B.IsEntrywiseNonneg := entrywiseAbs_isEntrywiseNonneg A
  have hBT_nn : Bᵀ.IsEntrywiseNonneg := hB_nn.transpose
  have hBT_schur : Bᵀ.IsSchurStable := isSchurStable_transpose_iff.mpr hSchur
  let ones : ι → ℝ := fun _ ↦ 1
  have hB_tend : Tendsto (fun k : ℕ ↦ (B ^ k) *ᵥ ones) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M *ᵥ ones) := by fun_prop
    have hcomp := (hcont.tendsto 0).comp (isSchurStable_iff.mp hSchur)
    rw [zero_mulVec] at hcomp
    exact hcomp
  have hBT_tend : Tendsto (fun k : ℕ ↦ (Bᵀ ^ k) *ᵥ ones) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M *ᵥ ones) := by fun_prop
    have hcomp := (hcont.tendsto 0).comp (isSchurStable_iff.mp hBT_schur)
    rw [zero_mulVec] at hcomp
    exact hcomp
  have hev_all : ∀ᶠ k : ℕ in atTop, ∀ i : ι,
      ((B ^ k) *ᵥ ones) i < 1 ∧ ((Bᵀ ^ k) *ᵥ ones) i < 1 := by
    rw [Filter.eventually_all]
    intro i
    have h1 := ((continuous_apply i).tendsto 0).comp hB_tend
    have h2 := ((continuous_apply i).tendsto 0).comp hBT_tend
    exact (h1.eventually (gt_mem_nhds zero_lt_one)).and (h2.eventually (gt_mem_nhds zero_lt_one))
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨N, hN⟩
  let m : ℕ := N + 1
  have hm : ∀ i : ι, ((B ^ m) *ᵥ ones) i < 1 ∧ ((Bᵀ ^ m) *ᵥ ones) i < 1 :=
    hN m (Nat.le_add_right N 1)
  let r : ι → ℝ := ∑ k ∈ Finset.range m, (B ^ k) *ᵥ ones
  let l : ι → ℝ := ∑ k ∈ Finset.range m, (Bᵀ ^ k) *ᵥ ones
  have hsum_vec : ∀ (M : Matrix ι ι ℝ), M.IsEntrywiseNonneg →
      (∀ i, ((M ^ m) *ᵥ ones) i < 1) →
      ∀ i, 0 < (∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i ∧
        (M *ᵥ ∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i <
          (∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i := by
    intro M hM hMm i
    have hMk : ∀ k : ℕ, 0 ≤ ((M ^ k) *ᵥ ones) i := fun k ↦
      (hM.pow k).mulVec_nonneg (fun _ ↦ zero_le_one) i
    have hpos : 0 < (∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i := by
      dsimp [m]
      rw [Finset.sum_apply, Finset.sum_range_succ']
      have h0 : ((M ^ 0) *ᵥ ones) i = 1 := by simp [ones]
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, ((M ^ (k + 1)) *ᵥ ones) i :=
        Finset.sum_nonneg fun k _ ↦ hMk (k + 1)
      linarith
    have hMeq : (M *ᵥ ∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i =
        ∑ k ∈ Finset.range m, ((M ^ (k + 1)) *ᵥ ones) i := by
      rw [mulVec_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mulVec_mulVec, ← pow_succ']
    have hsub : (M *ᵥ ∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i -
        (∑ k ∈ Finset.range m, (M ^ k) *ᵥ ones) i = ((M ^ m) *ᵥ ones) i - 1 := by
      rw [hMeq, Finset.sum_apply, ← Finset.sum_sub_distrib]
      simpa [ones] using Finset.sum_range_sub (fun k ↦ ((M ^ k) *ᵥ ones) i) m
    exact ⟨hpos, by linarith [hMm i]⟩
  have hr_pos : ∀ i : ι, 0 < r i := fun i ↦ (hsum_vec B hB_nn (fun j ↦ (hm j).1) i).1
  have hl_pos : ∀ i : ι, 0 < l i := fun i ↦ (hsum_vec Bᵀ hBT_nn (fun j ↦ (hm j).2) i).1
  have hBr_le : ∀ i : ι, (B *ᵥ r) i ≤ r i :=
    fun i ↦ (hsum_vec B hB_nn (fun j ↦ (hm j).1) i).2.le
  have hBTl_lt : ∀ j : ι, (Bᵀ *ᵥ l) j < l j :=
    fun j ↦ (hsum_vec Bᵀ hBT_nn (fun i ↦ (hm i).2) j).2
  let d : ι → ℝ := fun i ↦ l i / r i
  have hd_pos : ∀ i : ι, 0 < d i := fun i ↦ div_pos (hl_pos i) (hr_pos i)
  rw [isDiscreteDiagStable_iff_exists_pos_vec]
  refine ⟨d, hd_pos, ?_⟩
  have hSymm : (diagonal d - Aᵀ * diagonal d * A).IsHermitian :=
    (PosDef.diagonal hd_pos).isHermitian.sub
      ((PosDef.diagonal hd_pos).posSemidef.conjTranspose_mul_mul_same A).isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
  have hrow : ∀ i : ι, d i * ((A *ᵥ x) i) ^ 2 ≤ l i * ∑ j : ι, B i j * (x j ^ 2 / r j) := by
    intro i
    let w : ι → ℝ := fun j ↦ B i j * r j
    let y : ι → ℝ := fun j ↦ |x j| / r j
    have hw : ∀ j : ι, 0 ≤ w j := fun j ↦ mul_nonneg (hB_nn.apply i j) (hr_pos j).le
    have hwy : ∀ j : ι, w j * y j = B i j * |x j| := fun j ↦ by
      dsimp [w, y]
      have hrj : r j ≠ 0 := (hr_pos j).ne'
      field_simp [hrj]
    have hwy2 : ∀ j : ι, w j * y j ^ 2 = B i j * (x j ^ 2 / r j) := fun j ↦ by
      dsimp [w, y]
      have hrj : r j ≠ 0 := (hr_pos j).ne'
      rw [div_pow, sq_abs]
      field_simp [hrj]
    have hAx_abs : |(A *ᵥ x) i| ≤ ∑ j : ι, w j * y j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [abs_mul, hwy j]
      simp [B, entrywiseAbs_apply, Real.norm_eq_abs]
    have hAx_sq : ((A *ᵥ x) i) ^ 2 ≤ (∑ j : ι, w j * y j) ^ 2 := by
      rw [← sq_abs ((A *ᵥ x) i)]
      exact sq_le_sq.mpr (by
        rwa [abs_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hw j) (div_nonneg (abs_nonneg _) (hr_pos j).le))])
    have hCS := sq_sum_mul_le_sum_mul_sum_sq w y hw
    have hw_sum : ∑ j : ι, w j = (B *ᵥ r) i := rfl
    have hsum_nonneg : 0 ≤ ∑ j : ι, B i j * (x j ^ 2 / r j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn.apply i j)
        (div_nonneg (sq_nonneg _) (hr_pos j).le)
    have hrow_r : ((A *ᵥ x) i) ^ 2 ≤ r i * ∑ j : ι, B i j * (x j ^ 2 / r j) := by
      calc
        ((A *ᵥ x) i) ^ 2 ≤ (∑ j : ι, w j) * (∑ j : ι, w j * y j ^ 2) := hAx_sq.trans hCS
        _ = (B *ᵥ r) i * ∑ j : ι, B i j * (x j ^ 2 / r j) := by
          rw [hw_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hwy2 j
        _ ≤ r i * ∑ j : ι, B i j * (x j ^ 2 / r j) :=
          mul_le_mul_of_nonneg_right (hBr_le i) hsum_nonneg
    have hmul := mul_le_mul_of_nonneg_left hrow_r (hd_pos i).le
    have hdr : d i * r i = l i := div_mul_cancel₀ (l i) (hr_pos i).ne'
    simpa [← mul_assoc, hdr] using hmul
  have hsum_le : ∑ i : ι, d i * ((A *ᵥ x) i) ^ 2 ≤ ∑ j : ι, ((Bᵀ *ᵥ l) j / r j) * x j ^ 2 := by
    calc
      ∑ i : ι, d i * ((A *ᵥ x) i) ^ 2 ≤ ∑ i : ι, l i * ∑ j : ι, B i j * (x j ^ 2 / r j) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ∑ i : ι, ∑ j : ι, l i * B i j * (x j ^ 2 / r j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : ι, ((Bᵀ *ᵥ l) j / r j) * x j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, div_eq_mul_inv]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hsum_lt : ∑ j : ι, ((Bᵀ *ᵥ l) j / r j) * x j ^ 2 < ∑ j : ι, d j * x j ^ 2 := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right
        ((div_le_div_iff_of_pos_right (hr_pos j)).mpr (hBTl_lt j).le) (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right
        ((div_lt_div_iff_of_pos_right (hr_pos j₀)).mpr (hBTl_lt j₀)) (sq_pos_of_ne_zero hj₀)
  have hquad_d : x ⬝ᵥ (diagonal d *ᵥ x) = ∑ j : ι, d j * x j ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_Ad : x ⬝ᵥ ((Aᵀ * diagonal d * A) *ᵥ x) = ∑ i : ι, d i * ((A *ᵥ x) i) ^ 2 := by
    calc
      x ⬝ᵥ ((Aᵀ * diagonal d * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (A *ᵥ x)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      _ = ∑ i : ι, d i * ((A *ᵥ x) i) ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, sq]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [star_trivial, sub_mulVec, dotProduct_sub, hquad_d, hquad_Ad, sub_pos]
  exact hsum_le.trans_lt hsum_lt

/-- For an entrywise nonnegative real matrix, Schur stability and discrete-time diagonal stability
are equivalent. -/
theorem isSchurStable_iff_isDiscreteDiagStable_of_isEntrywiseNonneg [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) :
    A.IsSchurStable ↔ A.IsDiscreteDiagStable :=
  ⟨fun hS ↦ isDiscreteDiagStable_of_isSchurStable_entrywiseAbs
      (by rwa [entrywiseAbs_eq_self_of_isEntrywiseNonneg hA]),
    IsDiscreteDiagStable.isSchurStable⟩

/-- If $A$ is discrete-time diagonally stable and $0 < \gamma_i \le 1$ for all $i$, then
$\mathrm{diag}(\gamma) A$ is discrete-time diagonally stable. -/
theorem IsDiscreteDiagStable.diagonal_mul_of_le_one [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsDiscreteDiagStable) {γ : ι → ℝ}
    (hγ_pos : ∀ i, 0 < γ i) (hγ_le : ∀ i, γ i ≤ 1) :
    (diagonal γ * A).IsDiscreteDiagStable := by
  rw [isDiscreteDiagStable_iff_exists_pos_vec] at hA ⊢
  rcases hA with ⟨d, hd, hPos⟩
  refine ⟨d, hd, ?_⟩
  let D : Matrix ι ι ℝ := diagonal d
  let Γ : Matrix ι ι ℝ := diagonal γ
  have hsplit : D - (Γ * A)ᵀ * D * (Γ * A) =
      (D - Aᵀ * D * A) + Aᵀ * diagonal (fun i ↦ d i * (1 - γ i ^ 2)) * A := by
    have hdiag : D - Γᵀ * D * Γ = diagonal (fun i ↦ d i * (1 - γ i ^ 2)) := by
      dsimp [D, Γ]
      rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    rw [← hdiag, transpose_mul]
    simp [mul_sub, sub_mul, Matrix.mul_assoc]
  have hPsd_diag : (diagonal (fun i ↦ d i * (1 - γ i ^ 2))).PosSemidef := by
    refine PosSemidef.diagonal fun i ↦ mul_nonneg (hd i).le ?_
    nlinarith [hγ_pos i, hγ_le i]
  rw [hsplit]
  exact hPos.add_posSemidef (hPsd_diag.conjTranspose_mul_mul_same A)

/-! ### Triangular Schur Stability and DTDS Criteria -/

private theorem isUpperTriangular_mul_diag [Fintype ι] [LinearOrder ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : ι) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun l _ hli ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  rcases lt_or_gt_of_ne hli with hlt | hgt
  · rw [hA hlt, zero_mul]
  · rw [hB hgt, mul_zero]

private theorem isUpperTriangular_pow_diag [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.IsUpperTriangular) (k : ℕ) (i : ι) :
    (M ^ k) i i = (M i i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, isUpperTriangular_mul_diag (hM.pow k) hM i, ih, pow_succ]

private theorem exists_eigenvector_of_mem_spectrum_map_ofReal [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map Complex.ofRealHom)) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map Complex.ofRealHom) *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, ← mulVec_injective_iff_isUnit] at hμ
  simp only [Function.Injective, not_forall] at hμ
  rcases hμ with ⟨x, y, hxy_eq, hxy_ne⟩
  refine ⟨x - y, sub_ne_zero.mpr hxy_ne, ?_⟩
  have hsub : (algebraMap ℂ (Matrix ι ι ℂ) μ - M.map Complex.ofRealHom) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy_eq, sub_self]
  rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero] at hsub
  exact hsub.symm

/-- An upper-triangular real matrix on a finite linearly ordered index type is Schur stable if and
only if every diagonal entry has absolute value strictly less than $1$. -/
theorem isSchurStable_of_isUpperTriangular_iff [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.IsUpperTriangular) :
    M.IsSchurStable ↔ ∀ i, |M i i| < 1 := by
  refine ⟨fun hSchur i ↦ ?_, fun hdiag ↦ ?_⟩
  · have htend0 : Tendsto (fun k : ℕ ↦ (M ^ k) i i) atTop (𝓝 0) :=
      ((continuous_id.matrix_elem i i).tendsto 0).comp (isSchurStable_iff.mp hSchur)
    have htend_abs : Tendsto (fun k : ℕ ↦ |M i i| ^ k) atTop (𝓝 0) := by
      simpa [abs_pow] using (htend0.congr fun k ↦ isUpperTriangular_pow_diag hM k i).abs
    by_contra! hge
    have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend_abs fun k ↦ one_le_pow₀ hge
    linarith
  · rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ
    obtain ⟨v, hv, hMv⟩ := exists_eigenvector_of_mem_spectrum_map_ofReal M hμ
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    let S : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let i₀ : ι := S.max' hS
    have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hrow : ((M.map Complex.ofRealHom) *ᵥ v) i₀ = (M i₀ i₀ : ℂ) * v i₀ := by
      simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe]
      refine Finset.sum_eq_single i₀ (fun j _ hji₀ ↦ ?_)
        (fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim)
      rcases lt_or_gt_of_ne hji₀ with hlt | hgt
      · have h0 : M i₀ j = 0 := hM hlt
        rw [h0, Complex.ofReal_zero, zero_mul]
      · have hj_not_mem : j ∉ S := fun hjS ↦ (S.le_max' j hjS).not_gt hgt
        have hvj : v j = 0 := by simpa [S] using hj_not_mem
        rw [hvj, mul_zero]
    have hμ_eq : (M i₀ i₀ : ℂ) * v i₀ = μ * v i₀ := by
      have h1 := congrFun hMv i₀
      simpa [hrow] using h1
    have hμ_val : μ = (M i₀ i₀ : ℂ) := mul_right_cancel₀ hvi₀ hμ_eq.symm
    rw [hμ_val, Complex.norm_real, Real.norm_eq_abs]
    exact hdiag i₀

/-- A lower-triangular real matrix on a finite linearly ordered index type is Schur stable if and
only if every diagonal entry has absolute value strictly less than $1$. -/
theorem isSchurStable_of_isLowerTriangular_iff [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLowerTriangular) :
    M.IsSchurStable ↔ ∀ i, |M i i| < 1 := by
  have hMT : Mᵀ.IsUpperTriangular := fun _ _ hij ↦ hM hij
  rw [← isSchurStable_transpose_iff, isSchurStable_of_isUpperTriangular_iff hMT]
  rfl

/-- Every upper-triangular Schur-stable matrix on a finite linearly ordered index type is
discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_of_isUpperTriangular_of_isSchurStable
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hTri : M.IsUpperTriangular) (hSchur : M.IsSchurStable) :
    M.IsDiscreteDiagStable := by
  have hAbsTri : M.entrywiseAbs.IsUpperTriangular := fun i j hij ↦ by
    rw [entrywiseAbs_apply, hTri hij, norm_zero]
  refine isDiscreteDiagStable_of_isSchurStable_entrywiseAbs ?_
  rw [isSchurStable_of_isUpperTriangular_iff hAbsTri]
  intro i
  simpa [entrywiseAbs_apply] using (isSchurStable_of_isUpperTriangular_iff hTri).mp hSchur i

/-- Every lower-triangular Schur-stable matrix on a finite linearly ordered index type is
discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_of_isLowerTriangular_of_isSchurStable
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hTri : M.IsLowerTriangular) (hSchur : M.IsSchurStable) :
    M.IsDiscreteDiagStable := by
  rw [← isDiscreteDiagStable_transpose_iff]
  exact isDiscreteDiagStable_of_isUpperTriangular_of_isSchurStable
    (fun _ _ hij ↦ hTri hij) (isSchurStable_transpose_iff.mpr hSchur)

/-- If $A$ is upper triangular and $\mathrm{diag}(\gamma) A$ is Schur stable, then
$\mathrm{diag}(\gamma) A$ is discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_diagonal_mul_of_isUpperTriangular_of_isSchurStable
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (γ : ι → ℝ) {A : Matrix ι ι ℝ} (hTri : A.IsUpperTriangular)
    (hSchur : (diagonal γ * A).IsSchurStable) :
    (diagonal γ * A).IsDiscreteDiagStable :=
  isDiscreteDiagStable_of_isUpperTriangular_of_isSchurStable
    ((blockTriangular_diagonal γ).mul hTri) hSchur

/-- If $A$ is lower triangular and $\mathrm{diag}(\gamma) A$ is Schur stable, then
$\mathrm{diag}(\gamma) A$ is discrete-time diagonally stable. -/
theorem isDiscreteDiagStable_diagonal_mul_of_isLowerTriangular_of_isSchurStable
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (γ : ι → ℝ) {A : Matrix ι ι ℝ} (hTri : A.IsLowerTriangular)
    (hSchur : (diagonal γ * A).IsSchurStable) :
    (diagonal γ * A).IsDiscreteDiagStable :=
  isDiscreteDiagStable_of_isLowerTriangular_of_isSchurStable
    ((blockTriangular_diagonal γ).mul hTri) hSchur

/-! ### Non-Degenerate $2 \times 2$ Separation Witnesses -/

/-- There exists a $2 \times 2$ real matrix that is discrete-time diagonally stable while its
entrywise modulus is not Schur stable. -/
theorem exists_isDiscreteDiagStable_not_isSchurStable_entrywiseAbs_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsDiscreteDiagStable ∧ ¬ A.entrywiseAbs.IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • of ![![-1, 1], ![-1, -1]]
  refine ⟨A, ?_, ?_⟩
  · rw [isDiscreteDiagStable_fin_two_iff]
    have hdet : A.det = 1 / 2 := by simp [A, det_fin_two]; norm_num
    have h00 : A 0 0 = -1 / 2 := by simp [A]; norm_num
    have h11 : A 1 1 = -1 / 2 := by simp [A]; norm_num
    rw [hdet, h00, h11]; norm_num
  · intro hSchur
    let w : Fin 2 → ℝ := ![1, 1]
    have hBw : A.entrywiseAbs *ᵥ w = w := by
      ext i
      fin_cases i <;>
        · simp [A, w, Fin.sum_univ_two, mulVec, dotProduct, entrywiseAbs_apply]; norm_num
    have hpow_w : ∀ k : ℕ, (A.entrywiseAbs ^ k) *ᵥ w = w := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, hBw]
    have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M *ᵥ w) 0) := by fun_prop
    have h0 : Tendsto (fun k : ℕ ↦ ((A.entrywiseAbs ^ k) *ᵥ w) 0) atTop (𝓝 0) := by
      have hcomp := (hcont.tendsto 0).comp (isSchurStable_iff.mp hSchur)
      simp only [zero_mulVec, Pi.zero_apply] at hcomp
      exact hcomp
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      h0.congr fun k ↦ by rw [hpow_w k]; rfl
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
    norm_num at h10

/-- There exists a $2 \times 2$ real matrix that is Schur stable yet not discrete-time diagonally
stable. -/
theorem exists_isSchurStable_not_isDiscreteDiagStable_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSchurStable ∧ ¬ A.IsDiscreteDiagStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 1], ![-1 / 2, -1 / 2]]
  refine ⟨A, ?_, ?_⟩
  · have hA2 : A * A = (1 / 2 : ℝ) • A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp [A, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
    have hApow : ∀ k : ℕ, A ^ (k + 1) = ((1 / 2 : ℝ) ^ k) • A := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, smul_mul_assoc, hA2, smul_smul, pow_succ, mul_comm]
    rw [isSchurStable_iff, ← tendsto_add_atTop_iff_nat 1]
    have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcont : Continuous (fun c : ℝ ↦ c • A) := by fun_prop
    have hcomp := (hcont.tendsto 0).comp hhalf
    simp only [zero_smul] at hcomp
    exact hcomp.congr fun k ↦ (hApow k).symm
  · rw [isDiscreteDiagStable_fin_two_iff]
    have hdet : A.det = 0 := by simp [A, det_fin_two]
    have h00 : A 0 0 = 1 := by simp [A]
    have h11 : A 1 1 = -1 / 2 := by simp [A]
    rw [hdet, h00, h11]
    norm_num

end Matrix
