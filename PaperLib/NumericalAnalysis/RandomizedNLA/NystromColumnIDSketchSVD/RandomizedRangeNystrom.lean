module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Randomized Range-Finder, Generalized Nyström, and Subspace-Embedding Bounds

Deterministic randomized NLA error bounds proved under standard Lean axioms in
`namespace NumericalAnalysis.SchwarzFilterHalko`, reusing canonical `PaperLib` carriers
(`Matrix.sketchNystromApprox`, `Matrix.nystromApprox`, `Matrix.IsSubspaceEmbedding`):
1. **Range-finder**: `rangeComplProj`, `halkoMartinssonTropp_deterministicRangeErr` (Frobenius &
   spectral) and `halkoMartinssonTropp_powerIteration_damping`.
2. **Generalized PSD Nyström & CUR**: Loewner bounds and Schur trace error factorizations on
   `Matrix.sketchNystromApprox`, `generalizedNystrom_psdSchurApprox_traceBound`, and coordinate
   `Matrix.nystromApprox` Loewner and rank-recovery bridges.
3. **Subspace embeddings & sketched least squares**: `subspaceEmbedding_sketchedLeastSquares_eps`
   (`√((1+ε)/(1-ε))`, `(1+ε)/(1-ε)`, `sInf`) and `subspaceEmbedding_pinv_sketchedLeastSquares_eps`
   on `Matrix.IsSubspaceEmbedding`.
4. **Concrete positive and negative witnesses** for all three frameworks.
-/

public section

namespace NumericalAnalysis.SchwarzFilterHalko

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder InnerProductSpace

private lemma toEuclideanLin_ofLp_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (M.toEuclideanLin x).ofLp i = ∑ j, M i j * x.ofLp j := rfl

private lemma inner_toEuclideanLin_eq_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix m n ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ n) :
    ⟪P.toEuclideanLin y, x⟫_ℝ = ⟪y, Pᵀ.toEuclideanLin x⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma inner_toEuclideanLin_mul {l m n : Type*} [Fintype l] [DecidableEq l]
    [Fintype m] [Fintype n] [DecidableEq n] (P : Matrix m l ℝ) (Q : Matrix m n ℝ)
    (x : EuclideanSpace ℝ l) (y : EuclideanSpace ℝ n) :
    ⟪P.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, (Pᵀ * Q).toEuclideanLin y⟫_ℝ := by
  classical
  rw [inner_toEuclideanLin_eq_transpose, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

/-! ### 1. Complementary Range Projector, Deterministic Range-Finder, and Power Iteration -/

section RangeFinder

/-- Complementary orthogonal projector `I_m - Y * Y⁺` onto `(range Y)⊥`. -/
@[expose] noncomputable def rangeComplProj {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := 1 - Y * Y.pinv

/-- Definitional expansion of `rangeComplProj`. -/
theorem rangeComplProj_def {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    rangeComplProj Y = 1 - Y * Y.pinv := rfl

/-- Entrywise expansion of `rangeComplProj`. -/
@[simp]
theorem rangeComplProj_apply {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) (i j : Fin m) :
    rangeComplProj Y i j = ((1 : Matrix (Fin m) (Fin m) ℝ) - Y * Y.pinv) i j := rfl

/-- The complementary range projector of the zero matrix is the identity. -/
@[simp, grind =]
theorem rangeComplProj_zero {m l : ℕ} :
    rangeComplProj (0 : Matrix (Fin m) (Fin l) ℝ) = 1 := by simp [rangeComplProj_def]

/-- `rangeComplProj Y` is symmetric. -/
@[simp]
theorem rangeComplProj_transpose {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (rangeComplProj Y)ᵀ = rangeComplProj Y := by
  have hT := Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv Y)
  rw [rangeComplProj_def, Matrix.transpose_sub, Matrix.transpose_one, hT.eq]

/-- `rangeComplProj Y` satisfies `Matrix.IsSymm`. -/
theorem rangeComplProj_isSymm {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (rangeComplProj Y).IsSymm := rangeComplProj_transpose Y

/-- `rangeComplProj Y` is Hermitian. -/
theorem rangeComplProj_isHermitian {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (rangeComplProj Y).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (rangeComplProj_isSymm Y)

/-- `rangeComplProj Y` annihilates `Y` on the left: `rangeComplProj Y * Y = 0`. -/
@[simp]
theorem rangeComplProj_mul_self_eq_zero {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    rangeComplProj Y * Y = 0 := by
  rw [rangeComplProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

/-- `rangeComplProj Y` is idempotent: `rangeComplProj Y * rangeComplProj Y = rangeComplProj Y`. -/
@[simp]
theorem rangeComplProj_mul_rangeComplProj {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    rangeComplProj Y * rangeComplProj Y = rangeComplProj Y := by
  nth_rw 2 [rangeComplProj_def]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, rangeComplProj_mul_self_eq_zero,
    Matrix.zero_mul, sub_zero]

/-- `rangeComplProj Y` is positive semidefinite. -/
theorem rangeComplProj_posSemidef {m l : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ) :
    (rangeComplProj Y).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, rangeComplProj_transpose,
    rangeComplProj_mul_rangeComplProj] using
    Matrix.posSemidef_conjTranspose_mul_self (rangeComplProj Y)

/-- Multiplying `A - Y * G` on the left by `rangeComplProj Y` eliminates `Y * G`. -/
@[simp]
theorem rangeComplProj_mul_sub_mul_left {m l n : ℕ} (Y : Matrix (Fin m) (Fin l) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin l) (Fin n) ℝ) :
    rangeComplProj Y * (A - Y * G) = rangeComplProj Y * A := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, rangeComplProj_mul_self_eq_zero]; simp

/-- Squared Frobenius norm as trace of `Aᵀ * A`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_trace_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace_mul_comm]

/-- Transposition preserves the spectral operator norm of `Matrix.toEuclideanLin`. -/
theorem spectralOpNorm_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← ContinuousLinearMap.adjoint.norm_map A.toEuclideanLin.toContinuousLinearMap,
    ← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Pythagorean Frobenius norm decomposition for a symmetric idempotent projector `P`. -/
theorem frobenius_norm_sq_add_compl_of_symm_idemp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {P : Matrix m m ℝ} (hPsymm : Pᵀ = P) (hPidemp : P * P = P)
    (W : Matrix m n ℝ) : ‖W‖ ^ 2 = ‖P * W‖ ^ 2 + ‖(1 - P) * W‖ ^ 2 := by
  have h1P_symm : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPsymm]
  have hP_compl : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPidemp, sub_self]
  have hcompl_P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPidemp, sub_self]
  have hc1 : (P * W)ᵀ * ((1 - P) * W) = 0 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hPsymm]
    rw [← Matrix.mul_assoc P, hP_compl, Matrix.zero_mul, Matrix.mul_zero]
  have hc2 : ((1 - P) * W)ᵀ * (P * W) = 0 := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, h1P_symm]
    rw [← Matrix.mul_assoc (1 - P), hcompl_P, Matrix.zero_mul, Matrix.mul_zero]
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self]
  conv_lhs => rw [show W = P * W + (1 - P) * W by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hc1, hc2, add_zero,
    zero_add, Matrix.trace_add]

/-- Frobenius contraction `‖P * W‖ ^ 2 ≤ ‖W‖ ^ 2` for symmetric idempotent `P`. -/
theorem frobenius_norm_sq_proj_mul_le {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} (hPsymm : Pᵀ = P) (hPidemp : P * P = P) (W : Matrix m n ℝ) :
    ‖P * W‖ ^ 2 ≤ ‖W‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_add_compl_of_symm_idemp hPsymm hPidemp W]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Spectral operator-norm contraction `‖(P * W).toEuclideanLin...‖ ≤ ‖W.toEuclideanLin...‖`
for symmetric idempotent `P`. -/
theorem spectralOpNorm_proj_mul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m ℝ} (hPsymm : Pᵀ = P) (hPidemp : P * P = P) (W : Matrix m n ℝ) :
    ‖(P * W).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖W.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let u := W.toEuclideanLin x
  have horth : ⟪P.toEuclideanLin u, (1 - P).toEuclideanLin u⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_mul, show Pᵀ * (1 - P) = 0 by
      rw [hPsymm, Matrix.mul_sub, Matrix.mul_one, hPidemp, sub_self]]; simp
  have hpyth : ‖u‖ ^ 2 = ‖P.toEuclideanLin u‖ ^ 2 + ‖(1 - P).toEuclideanLin u‖ ^ 2 := by
    conv_lhs => rw [show u = P.toEuclideanLin u + (1 - P).toEuclideanLin u by
      rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]; simp [Matrix.toLpLin_one]]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle_u : ‖P.toEuclideanLin u‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      linarith [sq_nonneg ‖(1 - P).toEuclideanLin u‖])
  rw [show (P * W).toEuclideanLin.toContinuousLinearMap x = P.toEuclideanLin u by
    simp [u, Matrix.toLpLin_mul_same]]
  exact hle_u.trans (W.toEuclideanLin.toContinuousLinearMap.le_opNorm x)

/-- Frobenius contraction `‖rangeComplProj Y * W‖ ^ 2 ≤ ‖W‖ ^ 2`. -/
theorem frobenius_norm_sq_rangeComplProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖rangeComplProj Y * W‖ ^ 2 ≤ ‖W‖ ^ 2 :=
  frobenius_norm_sq_proj_mul_le (rangeComplProj_transpose Y)
    (rangeComplProj_mul_rangeComplProj Y) W

/-- Spectral-operator-norm contraction `‖(rangeComplProj Y * W).toEuclideanLin...‖ ≤ ...`. -/
theorem spectralOpNorm_rangeComplProj_mul_le {m l n : ℕ}
    (Y : Matrix (Fin m) (Fin l) ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖(rangeComplProj Y * W).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖W.toEuclideanLin.toContinuousLinearMap‖ :=
  spectralOpNorm_proj_mul_le (rangeComplProj_transpose Y) (rangeComplProj_mul_rangeComplProj Y) W

private lemma transpose_mul_eq_zero_of {n k r : ℕ}
    {V₁ : Matrix (Fin n) (Fin k) ℝ} {V₂ : Matrix (Fin n) (Fin r) ℝ}
    (hV₁₂ : V₁ᵀ * V₂ = 0) : V₂ᵀ * V₁ = 0 := by
  simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hV₁₂

private lemma frobenius_norm_sq_orthogonal_split {m n k r : ℕ}
    {V₁ : Matrix (Fin n) (Fin k) ℝ} {V₂ : Matrix (Fin n) (Fin r) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) :
    ‖X * V₂ᵀ - Y * V₁ᵀ‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have hV₂₁ := transpose_mul_eq_zero_of hV₁₂
  have hprod : (X * V₂ᵀ - Y * V₁ᵀ) * (X * V₂ᵀ - Y * V₁ᵀ)ᵀ = X * Xᵀ + Y * Yᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V₂ᵀ, hV₂, Matrix.one_mul, ← Matrix.mul_assoc V₂ᵀ, hV₂₁, Matrix.zero_mul,
      Matrix.mul_zero, ← Matrix.mul_assoc V₁ᵀ, hV₁₂, Matrix.zero_mul, Matrix.mul_zero,
      ← Matrix.mul_assoc V₁ᵀ, hV₁, Matrix.one_mul]; abel
  rw [frobenius_norm_sq_eq_trace_mul_transpose_self, frobenius_norm_sq_eq_trace_mul_transpose_self,
    frobenius_norm_sq_eq_trace_mul_transpose_self, hprod, Matrix.trace_add]

private lemma norm_toEuclideanLin_isometric_cols {m k : ℕ}
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin k)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_mul, hU,
      Matrix.toLpLin_one, LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma spectralOpNorm_sq_orthogonal_split {m n k r : ℕ}
    {V₁ : Matrix (Fin n) (Fin k) ℝ} {V₂ : Matrix (Fin n) (Fin r) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) :
    ‖(X * V₂ᵀ - Y * V₁ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
        ‖Y.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have hV₂₁ := transpose_mul_eq_zero_of hV₁₂
  set W : Matrix (Fin m) (Fin n) ℝ := X * V₂ᵀ - Y * V₁ᵀ
  have hWT : Wᵀ = V₂ * Xᵀ - V₁ * Yᵀ := by simp [W, Matrix.transpose_sub, Matrix.transpose_mul]
  let B := Real.sqrt (‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
    ‖Y.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
  have hB : ‖Wᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
    let u := Xᵀ.toEuclideanLin z; let v := Yᵀ.toEuclideanLin z
    have hWz : Wᵀ.toEuclideanLin z = V₂.toEuclideanLin u - V₁.toEuclideanLin v := by
      simp [hWT, u, v, Matrix.toLpLin_mul_same]
    have horth : ⟪V₂.toEuclideanLin u, V₁.toEuclideanLin v⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_mul, hV₂₁]; simp
    have hX := pow_le_pow_left₀ (norm_nonneg _)
      (Xᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm z) 2
    have hY := pow_le_pow_left₀ (norm_nonneg _)
      (Yᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm z) 2
    rw [spectralOpNorm_transpose X] at hX
    rw [spectralOpNorm_transpose Y] at hY
    have hsq : ‖Wᵀ.toEuclideanLin.toContinuousLinearMap z‖ ^ 2 ≤ (B * ‖z‖) ^ 2 := by
      rw [LinearMap.coe_toContinuousLinearMap', hWz, norm_sub_sq_real, horth, mul_zero, sub_zero,
        norm_toEuclideanLin_isometric_cols hV₂, norm_toEuclideanLin_isometric_cols hV₁, mul_pow,
        Real.sq_sqrt (by positivity)]
      have hadd := add_le_add hX hY
      rw [show (‖X.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖) ^ 2 +
          (‖Y.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖) ^ 2 =
          (‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
            ‖Y.toEuclideanLin.toContinuousLinearMap‖ ^ 2) * ‖z‖ ^ 2 by ring] at hadd
      exact hadd
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  have hW_sq : ‖W.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ B ^ 2 := by
    rw [← spectralOpNorm_transpose W]; exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hB
  exact hW_sq.trans_eq (Real.sq_sqrt (by positivity))

/-- **Halko–Martinsson–Tropp deterministic range-finder error bound** in both Frobenius and
spectral operator norms. -/
theorem halkoMartinssonTropp_deterministicRangeErr
    {m n k r l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hVpart : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    ‖rangeComplProj (A * Ω) * A‖ ^ 2 ≤
        ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
      ‖(rangeComplProj (A * Ω) * A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        ‖(A * V₂).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
          ‖(A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  let Ω₁ := V₁ᵀ * Ω; let Ω₂ := V₂ᵀ * Ω; let G := Ω₁.pinv * V₁ᵀ; let W := A - (A * Ω) * G
  have hΩG : Ω * G = V₁ * V₁ᵀ + V₂ * Ω₂ * Ω₁.pinv * V₁ᵀ := by
    rw [show Ω = V₁ * Ω₁ + V₂ * Ω₂ by
      rw [← Matrix.one_mul Ω, ← hVpart, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc],
      Matrix.add_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ω₁, hΩ₁, Matrix.one_mul]
  have hW_eq : W = A * V₂ * V₂ᵀ - (A * V₂ * Ω₂ * Ω₁.pinv) * V₁ᵀ := by
    rw [show W = A * (1 - Ω * G) by dsimp only [W]; rw [Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc], show 1 - Ω * G = V₂ * V₂ᵀ - V₂ * Ω₂ * Ω₁.pinv * V₁ᵀ by
      rw [hΩG, ← hVpart]; abel, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  have hprojW : rangeComplProj (A * Ω) * A = rangeComplProj (A * Ω) * W :=
    (rangeComplProj_mul_sub_mul_left (A * Ω) A G).symm
  refine ⟨?_, ?_⟩
  · rw [hprojW]
    refine (frobenius_norm_sq_rangeComplProj_mul_le (A * Ω) W).trans_eq ?_
    rw [hW_eq]; exact frobenius_norm_sq_orthogonal_split hV₁ hV₂ hV₁₂ _ _
  · rw [hprojW]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (spectralOpNorm_rangeComplProj_mul_le (A * Ω) W) 2).trans ?_
    rw [hW_eq]; exact spectralOpNorm_sq_orthogonal_split hV₁ hV₂ hV₁₂ _ _

private lemma pow_mul_transpose_mul_eq_of_svd {m n k r : ℕ} (q : ℕ)
    {A : Matrix (Fin m) (Fin n) ℝ}
    {U₁ : Matrix (Fin m) (Fin k) ℝ} {U₂ : Matrix (Fin m) (Fin r) ℝ}
    {V₁ : Matrix (Fin n) (Fin k) ℝ} {V₂ : Matrix (Fin n) (Fin r) ℝ}
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (σ₁ : Fin k → ℝ) (σ₂ : Fin r → ℝ)
    (hA : A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ + U₂ * Matrix.diagonal σ₂ * V₂ᵀ) :
    (A * Aᵀ) ^ q * A =
      U₁ * Matrix.diagonal (fun i ↦ σ₁ i ^ (2 * q + 1)) * V₁ᵀ +
        U₂ * Matrix.diagonal (fun j ↦ σ₂ j ^ (2 * q + 1)) * V₂ᵀ := by
  have hU₂₁ := transpose_mul_eq_zero_of hU₁₂; have hV₂₁ := transpose_mul_eq_zero_of hV₁₂
  have hdiagSq {d : ℕ} (s : Fin d → ℝ) :
      Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal (fun i ↦ s i ^ 2) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have hAAT : A * Aᵀ = U₁ * Matrix.diagonal (fun i ↦ σ₁ i ^ 2) * U₁ᵀ +
      U₂ * Matrix.diagonal (fun j ↦ σ₂ j ^ 2) * U₂ᵀ := by
    rw [hA, Matrix.transpose_add]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V₁ᵀ, hV₁, Matrix.one_mul, ← Matrix.mul_assoc V₁ᵀ, hV₁₂, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc V₂ᵀ, hV₂₁, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc V₂ᵀ, hV₂, Matrix.one_mul, add_zero,
      zero_add, ← Matrix.mul_assoc (Matrix.diagonal σ₁), hdiagSq,
      ← Matrix.mul_assoc (Matrix.diagonal σ₂), hdiagSq]
  induction q with
  | zero => simpa [pow_zero, Matrix.one_mul, pow_one] using hA
  | succ q ih =>
    have hdiagStep {d : ℕ} (s : Fin d → ℝ) : Matrix.diagonal (fun i ↦ s i ^ 2) *
        Matrix.diagonal (fun i ↦ s i ^ (2 * q + 1)) =
        Matrix.diagonal (fun i ↦ s i ^ (2 * (q + 1) + 1)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    rw [pow_succ', Matrix.mul_assoc, ih, hAAT]; simp only [Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᵀ, hU₁, Matrix.one_mul, ← Matrix.mul_assoc U₁ᵀ, hU₁₂, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc U₂ᵀ, hU₂₁, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc U₂ᵀ, hU₂, Matrix.one_mul, add_zero,
      zero_add, ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ σ₁ i ^ 2)), hdiagStep,
      ← Matrix.mul_assoc (Matrix.diagonal (fun j ↦ σ₂ j ^ 2)), hdiagStep]

private lemma frobenius_norm_isometric_left {m r k : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (M : Matrix (Fin r) (Fin k) ℝ) :
    ‖U * M‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self,
      show (U * M)ᵀ * (U * M) = Mᵀ * M by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]])

private lemma spectralOpNorm_isometric_left {m r k : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (M : Matrix (Fin r) (Fin k) ℝ) :
    ‖(U * M).toEuclideanLin.toContinuousLinearMap‖ =
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have hiso (x) : ‖(U * M).toEuclideanLin.toContinuousLinearMap x‖ =
      ‖M.toEuclideanLin.toContinuousLinearMap x‖ := by
    simp [Matrix.toLpLin_mul_same, norm_toEuclideanLin_isometric_cols hU]
  refine le_antisymm ?_ ?_ <;>
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  · rw [hiso]; exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm x
  · rw [← hiso]; exact (U * M).toEuclideanLin.toContinuousLinearMap.le_opNorm x

private lemma spectralOpNorm_diagonal_le {r : ℕ} (d : Fin r → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ j, |d j| ≤ C) : ‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_ofLp_apply, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, show ∑ i, Matrix.diagonal d j i * x.ofLp i = d j * x.ofLp j by
        simp [Matrix.diagonal_apply], mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d j)) (hd j) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma frobenius_norm_sq_diag_sandwich_le {r k : ℕ}
    (dL : Fin r → ℝ) (Z : Matrix (Fin r) (Fin k) ℝ) (dR : Fin k → ℝ)
    {C₁ C₂ : ℝ} (hdL : ∀ i, |dL i| ≤ C₁) (hdR : ∀ j, |dR j| ≤ C₂) :
    ‖Matrix.diagonal dL * Z * Matrix.diagonal dR‖ ^ 2 ≤ (C₁ * C₂) ^ 2 * ‖Z‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : dL i ^ 2 ≤ C₁ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdL i) 2
  have h2 : dR j ^ 2 ≤ C₂ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdR j) 2
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [show (dL i * Z i j * dR j) ^ 2 = dL i ^ 2 * dR j ^ 2 * Z i j ^ 2 by ring,
    show (C₁ * C₂) ^ 2 * Z i j ^ 2 = C₁ ^ 2 * C₂ ^ 2 * Z i j ^ 2 by ring]
  gcongr

private lemma spectralOpNorm_diag_sandwich_le {r k : ℕ}
    (dL : Fin r → ℝ) (Z : Matrix (Fin r) (Fin k) ℝ) (dR : Fin k → ℝ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hdL : ∀ i, |dL i| ≤ C₁) (hdR : ∀ j, |dR j| ≤ C₂) :
    ‖(Matrix.diagonal dL * Z * Matrix.diagonal dR).toEuclideanLin.toContinuousLinearMap‖ ≤
      C₁ * C₂ * ‖Z.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [show (Matrix.diagonal dL * Z * Matrix.diagonal dR).toEuclideanLin.toContinuousLinearMap =
      (Matrix.diagonal dL).toEuclideanLin.toContinuousLinearMap ∘L
        Z.toEuclideanLin.toContinuousLinearMap ∘L
        (Matrix.diagonal dR).toEuclideanLin.toContinuousLinearMap by
      rw [← LinearMap.toContinuousLinearMap_comp, ← LinearMap.toContinuousLinearMap_comp,
        Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]]
  have h1 := spectralOpNorm_diagonal_le dL hC₁ hdL
  have h2 := spectralOpNorm_diagonal_le dR hC₂ hdR
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
  exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) hC₁).trans_eq
    (by ring)

/-- **Power-iteration singular-value tail damping** on `B * V₂` where `B = (A * Aᵀ) ^ q * A`. -/
theorem tail_powerIteration_damping
    {m n k r : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (U₁ : Matrix (Fin m) (Fin k) ℝ) (U₂ : Matrix (Fin m) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin k → ℝ) (σ₂ : Fin r → ℝ) (σ_tail : ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hA : A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ + U₂ * Matrix.diagonal σ₂ * V₂ᵀ)
    (hσ_tail : 0 ≤ σ_tail) (hσ₂ : ∀ j, 0 ≤ σ₂ j ∧ σ₂ j ≤ σ_tail) :
    let B := (A * Aᵀ) ^ q * A
    ‖(B * V₂).toEuclideanLin.toContinuousLinearMap‖ ≤ σ_tail ^ (2 * q + 1) ∧
      ‖B * V₂‖ ≤ Real.sqrt r * σ_tail ^ (2 * q + 1) ∧
      ‖B * V₂‖ ≤ σ_tail ^ (2 * q) * ‖A * V₂‖ ∧
      ‖(B * V₂).toEuclideanLin.toContinuousLinearMap‖ ≤
        σ_tail ^ (2 * q) * ‖(A * V₂).toEuclideanLin.toContinuousLinearMap‖ := by
  intro B
  have hB := pow_mul_transpose_mul_eq_of_svd q hU₁ hU₂ hU₁₂ hV₁ hV₂ hV₁₂ σ₁ σ₂ hA
  have hBV₂ : B * V₂ = U₂ * Matrix.diagonal (fun j ↦ σ₂ j ^ (2 * q + 1)) := by
    dsimp only [B]; rw [hB, Matrix.add_mul]
    simp only [Matrix.mul_assoc, hV₁₂, hV₂, Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hAV₂ : A * V₂ = U₂ * Matrix.diagonal σ₂ := by
    rw [hA, Matrix.add_mul]; simp only [Matrix.mul_assoc, hV₁₂, hV₂, Matrix.mul_zero,
      Matrix.mul_one, zero_add]
  have hfac : Matrix.diagonal (fun j ↦ σ₂ j ^ (2 * q + 1)) =
      Matrix.diagonal (fun j ↦ σ₂ j ^ (2 * q)) * Matrix.diagonal σ₂ * 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal_mul_diagonal, pow_succ]
  have hd_le : ∀ j, |σ₂ j ^ (2 * q + 1)| ≤ σ_tail ^ (2 * q + 1) := fun j ↦ by
    rw [abs_of_nonneg (pow_nonneg (hσ₂ j).1 _)]; exact pow_le_pow_left₀ (hσ₂ j).1 (hσ₂ j).2 _
  have hd2q_le : ∀ j, |σ₂ j ^ (2 * q)| ≤ σ_tail ^ (2 * q) := fun j ↦ by
    rw [abs_of_nonneg (pow_nonneg (hσ₂ j).1 _)]; exact pow_le_pow_left₀ (hσ₂ j).1 (hσ₂ j).2 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hBV₂, spectralOpNorm_isometric_left hU₂]
    exact spectralOpNorm_diagonal_le _ (pow_nonneg hσ_tail _) hd_le
  · have h1norm : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 = (r : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_one, Matrix.one_mul,
        Matrix.trace_one, Fintype.card_fin]
    have hsq := frobenius_norm_sq_diag_sandwich_le (fun j ↦ σ₂ j ^ (2 * q + 1))
      (1 : Matrix (Fin r) (Fin r) ℝ) (fun _ ↦ 1) hd_le (fun _ ↦ show |(1 : ℝ)| ≤ 1 by simp)
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_one, mul_one, h1norm] at hsq
    rw [hBV₂, frobenius_norm_isometric_left hU₂]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact hsq.trans_eq (mul_comm _ _)
  · rw [hBV₂, hAV₂, frobenius_norm_isometric_left hU₂, frobenius_norm_isometric_left hU₂, hfac]
    have hsq := frobenius_norm_sq_diag_sandwich_le (fun j ↦ σ₂ j ^ (2 * q))
      (Matrix.diagonal σ₂) (fun _ ↦ 1) hd2q_le (fun _ ↦ show |(1 : ℝ)| ≤ 1 by simp)
    simp only [mul_one, Matrix.diagonal_one] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [mul_pow] using hsq)
  · rw [hBV₂, hAV₂, spectralOpNorm_isometric_left hU₂, spectralOpNorm_isometric_left hU₂, hfac]
    simpa [Matrix.diagonal_one] using spectralOpNorm_diag_sandwich_le (fun j ↦ σ₂ j ^ (2 * q))
      (Matrix.diagonal σ₂) (fun _ ↦ 1) (pow_nonneg hσ_tail _) zero_le_one hd2q_le
      (fun _ ↦ show |(1 : ℝ)| ≤ 1 by simp)

/-- **Halko–Martinsson–Tropp power-iteration range-finder bound**: using `B = (A * Aᵀ) ^ q * A`
damps the trailing singular-value amplification term by `(σ_tail / σ_min) ^ (4 * q)` in both
Frobenius and spectral operator norms, and damps `B * V₂` by `σ_tail ^ (2 * q + 1)`. -/
theorem halkoMartinssonTropp_powerIteration_damping
    {m n k r l : ℕ} (q : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (U₁ : Matrix (Fin m) (Fin k) ℝ) (U₂ : Matrix (Fin m) (Fin r) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (V₂ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin k → ℝ) (σ₂ : Fin r → ℝ) (σ_min σ_tail : ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hA : A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ + U₂ * Matrix.diagonal σ₂ * V₂ᵀ)
    (hσ_min_pos : 0 < σ_min) (hσ₁ : ∀ i, σ_min ≤ σ₁ i)
    (hσ_tail_nonneg : 0 ≤ σ_tail) (hσ₂ : ∀ j, 0 ≤ σ₂ j ∧ σ₂ j ≤ σ_tail)
    (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    let B := (A * Aᵀ) ^ q * A
    ‖rangeComplProj (B * Ω) * A‖ ^ 2 ≤
        ‖A * V₂‖ ^ 2 + (σ_tail / σ_min) ^ (4 * q) *
          ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 ∧
      ‖(rangeComplProj (B * Ω) * A).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        ‖(A * V₂).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
          (σ_tail / σ_min) ^ (4 * q) *
            ‖(A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∧
      ‖(B * V₂).toEuclideanLin.toContinuousLinearMap‖ ≤ σ_tail ^ (2 * q + 1) ∧
      ‖B * V₂‖ ≤ Real.sqrt r * σ_tail ^ (2 * q + 1) := by
  intro B; let Ω₁ := V₁ᵀ * Ω; let Ω₂ := V₂ᵀ * Ω
  let d₁_inv : Fin k → ℝ := fun i ↦ (σ₁ i)⁻¹ ^ (2 * q)
  let d₂_2q : Fin r → ℝ := fun j ↦ σ₂ j ^ (2 * q)
  let D₁_inv := Matrix.diagonal d₁_inv; let D₂_2q := Matrix.diagonal d₂_2q
  let G := Ω₁.pinv * D₁_inv * V₁ᵀ; let W := A - (B * Ω) * G
  have hB := pow_mul_transpose_mul_eq_of_svd q hU₁ hU₂ hU₁₂ hV₁ hV₂ hV₁₂ σ₁ σ₂ hA
  have hD₁_cancel : Matrix.diagonal (fun i ↦ σ₁ i ^ (2 * q + 1)) * D₁_inv = Matrix.diagonal σ₁ := by
    ext i j; by_cases hij : i = j
    · subst hij; have hpos : σ₁ i ≠ 0 := (lt_of_lt_of_le hσ_min_pos (hσ₁ i)).ne'
      simp [D₁_inv, d₁_inv, Matrix.mul_diagonal, pow_succ]; field_simp [hpos]
    · simp [D₁_inv, hij]
  have hD₂_factor : Matrix.diagonal (fun j ↦ σ₂ j ^ (2 * q + 1)) = D₂_2q * Matrix.diagonal σ₂ := by
    ext i j; by_cases hij : i = j <;> simp [hij, D₂_2q, d₂_2q, pow_succ]
  have hAV₂ : A * V₂ = U₂ * Matrix.diagonal σ₂ := by
    rw [hA, Matrix.add_mul]; simp only [Matrix.mul_assoc, hV₁₂, hV₂, Matrix.mul_zero,
      Matrix.mul_one, zero_add]
  let Z := Matrix.diagonal σ₂ * Ω₂ * Ω₁.pinv
  have hAV₂Ω : A * V₂ * Ω₂ * Ω₁.pinv = U₂ * Z := by rw [hAV₂]; simp [Z, Matrix.mul_assoc]
  have hBΩG : (B * Ω) * G = U₁ * Matrix.diagonal σ₁ * V₁ᵀ + U₂ * (D₂_2q * Z * D₁_inv) * V₁ᵀ := by
    rw [show B * Ω = U₁ * Matrix.diagonal (fun i ↦ σ₁ i ^ (2 * q + 1)) * Ω₁ +
        U₂ * Matrix.diagonal (fun j ↦ σ₂ j ^ (2 * q + 1)) * Ω₂ by
      dsimp only [B]; rw [hB, Matrix.add_mul]; simp only [Ω₁, Ω₂, Matrix.mul_assoc],
      Matrix.add_mul]
    congr 1
    · rw [show (U₁ * Matrix.diagonal (fun i ↦ σ₁ i ^ (2 * q + 1)) * Ω₁) * (Ω₁.pinv * D₁_inv * V₁ᵀ) =
          U₁ * ((Matrix.diagonal (fun i ↦ σ₁ i ^ (2 * q + 1)) * (Ω₁ * Ω₁.pinv)) * D₁_inv * V₁ᵀ) by
        simp only [Matrix.mul_assoc], hΩ₁, Matrix.mul_one, hD₁_cancel]
      simp only [Matrix.mul_assoc]
    · simp only [G, Z, hD₂_factor, Matrix.mul_assoc]
  have hW_eq : W = (A * V₂) * V₂ᵀ - (U₂ * (D₂_2q * Z * D₁_inv)) * V₁ᵀ := by
    dsimp only [W]; rw [hBΩG, hAV₂]; nth_rw 1 [hA]; abel
  have hprojW : rangeComplProj (B * Ω) * A = rangeComplProj (B * Ω) * W :=
    (rangeComplProj_mul_sub_mul_left (B * Ω) A G).symm
  have htail := tail_powerIteration_damping q A U₁ U₂ V₁ V₂ σ₁ σ₂ σ_tail hU₁ hU₂ hU₁₂ hV₁ hV₂
    hV₁₂ hA hσ_tail_nonneg hσ₂
  have hd2q_le : ∀ j, |d₂_2q j| ≤ σ_tail ^ (2 * q) := fun j ↦ by
    rw [abs_of_nonneg (pow_nonneg (hσ₂ j).1 _)]; exact pow_le_pow_left₀ (hσ₂ j).1 (hσ₂ j).2 _
  have hdinv_le : ∀ i, |d₁_inv i| ≤ σ_min⁻¹ ^ (2 * q) := fun i ↦ by
    have hpos : 0 < σ₁ i := lt_of_lt_of_le hσ_min_pos (hσ₁ i)
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (inv_anti₀ hσ_min_pos (hσ₁ i)) _
  have hratio_pow : (σ_tail ^ (2 * q) * σ_min⁻¹ ^ (2 * q)) ^ 2 = (σ_tail / σ_min) ^ (4 * q) := by
    rw [div_eq_mul_inv, mul_pow, ← pow_mul, ← pow_mul, mul_pow]; congr 1 <;> ring
  refine ⟨?_, ?_, htail.1, htail.2.1⟩
  · have hsf := frobenius_norm_sq_diag_sandwich_le d₂_2q Z d₁_inv hd2q_le hdinv_le
    rw [hratio_pow] at hsf; rw [hprojW]
    refine (frobenius_norm_sq_rangeComplProj_mul_le (B * Ω) W).trans ?_
    rw [hW_eq, frobenius_norm_sq_orthogonal_split hV₁ hV₂ hV₁₂, frobenius_norm_isometric_left hU₂,
      hAV₂Ω, frobenius_norm_isometric_left hU₂]; gcongr
  · have hss := spectralOpNorm_diag_sandwich_le d₂_2q Z d₁_inv (pow_nonneg hσ_tail_nonneg _)
      (pow_nonneg (inv_nonneg.mpr hσ_min_pos.le) _) hd2q_le hdinv_le
    have hss_sq : ‖(D₂_2q * Z * D₁_inv).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        (σ_tail / σ_min) ^ (4 * q) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hss 2).trans_eq (by rw [mul_pow, hratio_pow])
    rw [hprojW]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (spectralOpNorm_rangeComplProj_mul_le (B * Ω) W) 2).trans ?_
    rw [hW_eq]; refine (spectralOpNorm_sq_orthogonal_split hV₁ hV₂ hV₁₂ _ _).trans ?_
    rw [spectralOpNorm_isometric_left hU₂, hAV₂Ω, spectralOpNorm_isometric_left hU₂]; gcongr

end RangeFinder

/-! ### 2. Generalized PSD Nyström Schur Trace Bounds and Coordinate CUR Bridges -/

section Nystrom

/-- Real transpose specialization:
`Matrix.sketchNystromApprox Ω (A * Ω) = (A * Ω) * (Ωᵀ * A * Ω)⁺ * (A * Ω)ᵀ`. -/
theorem sketchNystromApprox_self_eq_transpose {m l : Type*} [Fintype m] [Fintype l]
    (A : Matrix m m ℝ) (Ω : Matrix m l ℝ) :
    Matrix.sketchNystromApprox Ω (A * Ω) = (A * Ω) * (Ωᵀ * A * Ω).pinv * (A * Ω)ᵀ := by
  simp only [Matrix.sketchNystromApprox_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

/-- If `A` is positive semidefinite, then `Matrix.sketchNystromApprox Ω (A * Ω)` is PSD. -/
theorem sketchNystromApprox_self_posSemidef {m l : Type*} [Fintype m] [Fintype l]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m l ℝ) :
    (Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef := by
  have hS : (Ωᵀ * A * Ω).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same Ω
  rw [sketchNystromApprox_self_eq_transpose A Ω]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.pinv.mul_mul_conjTranspose_same (A * Ω)

/-- The Nyström block matrix `[A, AΩ; (AΩ)ᵀ, ΩᵀAΩ]` is PSD whenever `A` is PSD. -/
theorem sketchNystromApprox_self_block_posSemidef {m l : Type*} [Fintype m] [Finite l]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m l ℝ) :
    (Matrix.fromBlocks A (A * Ω) (A * Ω)ᵀ (Ωᵀ * A * Ω)).PosSemidef := by
  classical
  have := Fintype.ofFinite l
  have hdiag : (Matrix.fromBlocks A (0 : Matrix m l ℝ) 0 (0 : Matrix l l ℝ)).PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hA, .zero⟩
  let C : Matrix (m ⊕ l) (m ⊕ l) ℝ := Matrix.fromBlocks 1 0 Ωᵀ 0
  have hAT : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [← show C * Matrix.fromBlocks A 0 0 0 * Cᴴ =
      Matrix.fromBlocks A (A * Ω) (A * Ω)ᵀ (Ωᵀ * A * Ω) by
    simp only [C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
      Matrix.transpose_mul, hAT, Matrix.mul_assoc]]
  exact hdiag.mul_mul_conjTranspose_same C

/-- **PSD Nyström Loewner upper bound**: `A - Matrix.sketchNystromApprox Ω (A * Ω)` is PSD
whenever `A` is PSD (via Albert's generalized Schur criterion). -/
theorem sketchNystromApprox_self_sub_posSemidef {m l : Type*} [Fintype m] [Fintype l]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m l ℝ) :
    (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef := by
  classical
  have hblk := sketchNystromApprox_self_block_posSemidef hA Ω
  have hS : (Ωᵀ * A * Ω).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same Ω
  simpa only [sketchNystromApprox_self_eq_transpose A Ω] using
    ((Matrix.PosSemidef.fromBlocks_transpose_iff_pinv₂₂ A (A * Ω) hS).mp hblk).2

/-- **Loewner sandwich `0 ≤ A_nys ≤ A`** for generalized PSD Nyström approximation. -/
theorem sketchNystromApprox_self_loewner_le {m l : Type*} [Fintype m] [Fintype l]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m l ℝ) :
    (Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef ∧
      (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef :=
  ⟨sketchNystromApprox_self_posSemidef hA Ω, sketchNystromApprox_self_sub_posSemidef hA Ω⟩

/-- Trace bounds `0 ≤ (Matrix.sketchNystromApprox Ω (A * Ω)).trace ≤ A.trace` for PSD `A`. -/
theorem sketchNystromApprox_self_trace_bounds {m l : Type*} [Fintype m] [Fintype l]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) (Ω : Matrix m l ℝ) :
    0 ≤ (Matrix.sketchNystromApprox Ω (A * Ω)).trace ∧
      (Matrix.sketchNystromApprox Ω (A * Ω)).trace ≤ A.trace := by
  have hloew := sketchNystromApprox_self_loewner_le hA Ω
  refine ⟨hloew.1.trace_nonneg, ?_⟩
  have hsub := hloew.2.trace_nonneg; rw [Matrix.trace_sub] at hsub; linarith

/-- **Exact Schur error factorization** for any decomposition `A = B * Bᵀ`:
`A - Matrix.sketchNystromApprox Ω (A * Ω) = B * rangeComplProj (Bᵀ * Ω) * Bᵀ`. -/
theorem sketchNystromApprox_self_sub_eq_factor {m p l : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (Ω : Matrix (Fin m) (Fin l) ℝ) (hB : A = B * Bᵀ) :
    A - Matrix.sketchNystromApprox Ω (A * Ω) = B * rangeComplProj (Bᵀ * Ω) * Bᵀ := by
  let Z := Bᵀ * Ω
  have hAΩ : A * Ω = B * Z := by rw [hB, Matrix.mul_assoc]
  have hΩAΩ : Ωᵀ * A * Ω = Zᵀ * Z := by
    simp only [Z, hB, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hBZT : (B * Z)ᵀ = Zᵀ * Bᵀ := Matrix.transpose_mul B Z
  rw [sketchNystromApprox_self_eq_transpose A Ω, hAΩ, hΩAΩ, hBZT]; nth_rw 1 [hB]
  rw [show B * Bᵀ - B * Z * (Zᵀ * Z).pinv * (Zᵀ * Bᵀ) =
      B * (1 - Z * (Zᴴ * Z).pinv * Zᴴ) * Bᵀ by
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_one,
          Matrix.sub_mul, Matrix.mul_assoc],
    Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose Z]; rfl

/-- **Exact Schur error trace identity** for any decomposition `A = B * Bᵀ`:
`(A - Matrix.sketchNystromApprox Ω (A * Ω)).trace = ‖rangeComplProj (Bᵀ * Ω) * Bᵀ‖ ^ 2`. -/
theorem sketchNystromApprox_self_sub_trace_eq_factor {m p l : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (Ω : Matrix (Fin m) (Fin l) ℝ) (hB : A = B * Bᵀ) :
    (A - Matrix.sketchNystromApprox Ω (A * Ω)).trace = ‖rangeComplProj (Bᵀ * Ω) * Bᵀ‖ ^ 2 := by
  let P := rangeComplProj (Bᵀ * Ω)
  have hP : P * P = P := rangeComplProj_mul_rangeComplProj (Bᵀ * Ω)
  rw [sketchNystromApprox_self_sub_eq_factor A B Ω hB,
    frobenius_norm_sq_eq_trace_mul_transpose_self]
  calc (B * P * Bᵀ).trace = ((B * P) * (P * Bᵀ)).trace := by
        nth_rw 1 [← hP]; simp only [Matrix.mul_assoc]
    _ = ((P * Bᵀ) * (P * Bᵀ)ᵀ).trace := by
        rw [Matrix.trace_mul_comm, Matrix.transpose_mul, Matrix.transpose_transpose,
          rangeComplProj_transpose]

private lemma sqrt_transpose_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq

/-- **Canonical PSD square-root Schur error factorization**:
`A - Matrix.sketchNystromApprox Ω (A * Ω) =
  CFC.sqrt A * rangeComplProj (CFC.sqrt A * Ω) * CFC.sqrt A`. -/
theorem sketchNystromApprox_self_sub_eq_sqrt {m l : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (Ω : Matrix (Fin m) (Fin l) ℝ) :
    A - Matrix.sketchNystromApprox Ω (A * Ω) =
      CFC.sqrt A * rangeComplProj (CFC.sqrt A * Ω) * CFC.sqrt A := by
  simpa only [sqrt_transpose_eq] using
    sketchNystromApprox_self_sub_eq_factor A (CFC.sqrt A) Ω hA.sqrt_mul_transpose_sqrt.symm

/-- **Canonical PSD square-root Schur error trace identity**:
`(A - Matrix.sketchNystromApprox Ω (A * Ω)).trace =
  ‖rangeComplProj (CFC.sqrt A * Ω) * CFC.sqrt A‖ ^ 2`. -/
theorem sketchNystromApprox_self_sub_trace_eq_sqrt {m l : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (Ω : Matrix (Fin m) (Fin l) ℝ) :
    (A - Matrix.sketchNystromApprox Ω (A * Ω)).trace =
      ‖rangeComplProj (CFC.sqrt A * Ω) * CFC.sqrt A‖ ^ 2 := by
  simpa only [sqrt_transpose_eq] using
    sketchNystromApprox_self_sub_trace_eq_factor A (CFC.sqrt A) Ω hA.sqrt_mul_transpose_sqrt.symm

/-- **Factored PSD Nyström Schur approximation and trace bound** for any `A = B * Bᵀ`. -/
theorem generalizedNystrom_psdSchurApprox_traceBound_of_factor
    {m p k r l : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (B : Matrix (Fin m) (Fin p) ℝ) (hB : A = B * Bᵀ) (Ω : Matrix (Fin m) (Fin l) ℝ)
    (V₁ : Matrix (Fin m) (Fin k) ℝ) (V₂ : Matrix (Fin m) (Fin r) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hVpart : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    ((Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef ∧
        (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef) ∧
      (0 ≤ (Matrix.sketchNystromApprox Ω (A * Ω)).trace ∧
        (Matrix.sketchNystromApprox Ω (A * Ω)).trace ≤ A.trace) ∧
      (A - Matrix.sketchNystromApprox Ω (A * Ω)).trace ≤
        (V₂ᵀ * A * V₂).trace + ‖(Bᵀ * V₂) * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 := by
  refine ⟨sketchNystromApprox_self_loewner_le hA Ω, sketchNystromApprox_self_trace_bounds hA Ω, ?_⟩
  rw [sketchNystromApprox_self_sub_trace_eq_factor A B Ω hB]
  have hdet := (halkoMartinssonTropp_deterministicRangeErr Bᵀ Ω V₁ V₂ hV₁ hV₂ hV₁₂ hVpart hΩ₁).1
  have hBV₂ : ‖Bᵀ * V₂‖ ^ 2 = (V₂ᵀ * A * V₂).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    calc ((Bᵀ * V₂)ᵀ * (Bᵀ * V₂)).trace = (V₂ᵀ * (B * Bᵀ) * V₂).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (V₂ᵀ * A * V₂).trace := by rw [← hB]
  rwa [hBV₂] at hdet

/-- **Canonical PSD Nyström Schur approximation and trace bound** using `CFC.sqrt A`:
combines the Loewner sandwich `0 ≤ A_nys ≤ A`, trace monotonicity `0 ≤ tr(A_nys) ≤ tr(A)`,
and the Halko–Martinsson–Tropp Schur trace error inequality. -/
theorem generalizedNystrom_psdSchurApprox_traceBound
    {m k r l : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (Ω : Matrix (Fin m) (Fin l) ℝ)
    (V₁ : Matrix (Fin m) (Fin k) ℝ) (V₂ : Matrix (Fin m) (Fin r) ℝ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hVpart : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1) (hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1) :
    ((Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef ∧
        (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef) ∧
      (0 ≤ (Matrix.sketchNystromApprox Ω (A * Ω)).trace ∧
        (Matrix.sketchNystromApprox Ω (A * Ω)).trace ≤ A.trace) ∧
      (A - Matrix.sketchNystromApprox Ω (A * Ω)).trace ≤
        (V₂ᵀ * A * V₂).trace + ‖(CFC.sqrt A * V₂) * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 := by
  simpa only [sqrt_transpose_eq] using
    generalizedNystrom_psdSchurApprox_traceBound_of_factor hA (CFC.sqrt A)
      hA.sqrt_mul_transpose_sqrt.symm Ω V₁ V₂ hV₁ hV₂ hV₁₂ hVpart hΩ₁

/-- **Column-Nyström specialization**: `Matrix.sketchNystromApprox` with coordinate selector
`(1 : Matrix m m ℝ).submatrix id J` equals `Matrix.nystromApprox A J`. -/
theorem sketchNystromApprox_submatrix_one_eq_nystromApprox
    {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]
    (A : Matrix m m ℝ) (J : l → m) :
    let S := (1 : Matrix m m ℝ).submatrix id J
    Matrix.sketchNystromApprox S (A * S) = A.nystromApprox J := by
  intro S
  have hAS : A * S = A.submatrix id J := by
    ext i j; simp [S, Matrix.mul_apply, Matrix.one_apply]
  have hSAS : Sᴴ * (A * S) = A.submatrix J J := by
    rw [hAS]; ext i j; simp [S, Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.sketchNystromApprox_def, hSAS, hAS, Matrix.nystromApprox_def]

/-- Coordinate Nyström Loewner sandwich and trace bounds for PSD `A`. -/
theorem nystromApprox_loewner_and_trace_of_posSemidef
    {m l : Type*} [Fintype m] [Fintype l] {A : Matrix m m ℝ} (hA : A.PosSemidef) (J : l → m) :
    (A.nystromApprox J).PosSemidef ∧ (A - A.nystromApprox J).PosSemidef ∧
      0 ≤ (A.nystromApprox J).trace ∧ (A.nystromApprox J).trace ≤ A.trace := by
  classical
  let S := (1 : Matrix m m ℝ).submatrix id J
  rw [← sketchNystromApprox_submatrix_one_eq_nystromApprox A J]
  exact ⟨sketchNystromApprox_self_posSemidef hA S, sketchNystromApprox_self_sub_posSemidef hA S,
    (sketchNystromApprox_self_trace_bounds hA S).1, (sketchNystromApprox_self_trace_bounds hA S).2⟩

/-- Exact rank-preserving column Nyström / CUR recovery implies zero Schur error trace. -/
theorem nystromApprox_sub_trace_eq_zero_of_rank_eq
    {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (J : l → m) (hrank : (A.submatrix J J).rank = A.rank) :
    (A - Matrix.sketchNystromApprox ((1 : Matrix m m ℝ).submatrix id J)
      (A * (1 : Matrix m m ℝ).submatrix id J)).trace = 0 := by
  rw [sketchNystromApprox_submatrix_one_eq_nystromApprox A J,
    Matrix.nystromApprox_eq_self_of_rank_eq (Matrix.isHermitian_iff_isSymm.mpr hA) J hrank,
    sub_self, Matrix.trace_zero]

end Nystrom

/-! ### 3. Sarlós / Woodruff `(1 ± ε)` `ℓ²`-Subspace Embedding and Sketched Least Squares -/

section SubspaceEmbedding

/-- **Sarlós / Woodruff sketched least-squares approximation theorem**: for a
`Matrix.IsSubspaceEmbedding` `S` on `range A ⊔ span {b}` with `0 ≤ ε < 1`, and any sketched
minimizer `xTilde`, proves both the sharp `√((1 + ε) / (1 - ε))` residual bound and the
`(1 + ε) / (1 - ε)` bound for all `x`, together with the exact `sInf` (`inf_x ‖A x - b‖`)
inequalities. -/
theorem subspaceEmbedding_sketchedLeastSquares_eps
    {m n d : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    (S : Matrix m n ℝ) (A : Matrix n d ℝ) (b : EuclideanSpace ℝ n) (ε : ℝ)
    (hemb : S.IsSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε)
    {xTilde : EuclideanSpace ℝ d}
    (hxTilde : ∀ x : EuclideanSpace ℝ d,
      ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
        ‖S.toEuclideanLin (A.toEuclideanLin x - b)‖) :
    (∀ x : EuclideanSpace ℝ d,
      ‖A.toEuclideanLin xTilde - b‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖) ∧
      (∀ x : EuclideanSpace ℝ d,
        ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖) ∧
      ‖A.toEuclideanLin xTilde - b‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) *
          sInf (Set.range fun x : EuclideanSpace ℝ d ↦ ‖A.toEuclideanLin x - b‖) ∧
      ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) *
          sInf (Set.range fun x : EuclideanSpace ℝ d ↦ ‖A.toEuclideanLin x - b‖) := by
  let V := LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}
  have hmem : ∀ x, A.toEuclideanLin x - b ∈ V := fun x ↦ V.sub_mem (Submodule.mem_sup_left
    ⟨x, rfl⟩) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b)))
  have h1m_pos : 0 < 1 - ε := hemb.one_sub_pos
  have hratio_ge1 : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div h1m_pos).mpr (by linarith [hemb.nonneg])
  have hsqrt_le : Real.sqrt ((1 + ε) / (1 - ε)) ≤ (1 + ε) / (1 - ε) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      (by rw [Real.sq_sqrt (by positivity)]; exact le_self_pow₀ hratio_ge1 (by norm_num))
  have hsqrt_pos : 0 < Real.sqrt ((1 + ε) / (1 - ε)) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le hratio_ge1)
  have hsharp : ∀ x, ‖A.toEuclideanLin xTilde - b‖ ≤
      Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := fun x ↦ by
    have hlow := hemb.le_norm_sq (hmem xTilde); have hup := hemb.norm_sq_le (hmem x)
    have hmin_sq := pow_le_pow_left₀ (norm_nonneg _) (hxTilde x) 2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ h1m_pos,
      mul_comm _ (1 - ε)]; linarith
  have hlinear : ∀ x, ‖A.toEuclideanLin xTilde - b‖ ≤
      ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖ := fun x ↦ (hsharp x).trans (by gcongr)
  have hinf_sharp : ‖A.toEuclideanLin xTilde - b‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) *
      sInf (Set.range fun x : EuclideanSpace ℝ d ↦ ‖A.toEuclideanLin x - b‖) := by
    refine (div_le_iff₀' hsqrt_pos).mp (le_csInf ⟨_, 0, rfl⟩ ?_)
    rintro _ ⟨x, rfl⟩; exact (div_le_iff₀' hsqrt_pos).mpr (hsharp x)
  have hinf_nonneg : 0 ≤ sInf (Set.range fun x : EuclideanSpace ℝ d ↦
      ‖A.toEuclideanLin x - b‖) := Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
  exact ⟨hsharp, hlinear, hinf_sharp, hinf_sharp.trans (by gcongr)⟩

/-- The canonical pseudoinverse vector `(S * A).pinv.toEuclideanLin (S.toEuclideanLin b)` is a
sketched least-squares minimizer. -/
theorem pinv_mul_toEuclideanLin_isSketchedMinimizer
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype d] [DecidableEq d]
    (S : Matrix m n ℝ) (A : Matrix n d ℝ) (b : EuclideanSpace ℝ n) :
    let xTilde : EuclideanSpace ℝ d := (S * A).pinv.toEuclideanLin (S.toEuclideanLin b)
    ∀ x : EuclideanSpace ℝ d,
      ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
        ‖S.toEuclideanLin (A.toEuclideanLin x - b)‖ := by
  intro xTilde x; let M := S * A; let y := S.toEuclideanLin b
  have hP_symm : (M * M.pinv)ᵀ = M * M.pinv :=
    (Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv M)).eq
  have hproj_sub :
      (1 - M * M.pinv).toEuclideanLin y = S.toEuclideanLin (b - A.toEuclideanLin xTilde) := by
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, map_sub,
      show S.toEuclideanLin (A.toEuclideanLin xTilde) = (M * M.pinv).toEuclideanLin y by
        simp [M, y, xTilde, Matrix.toLpLin_mul_same]]
  have hcol : S.toEuclideanLin (A.toEuclideanLin x - A.toEuclideanLin xTilde) =
      (M * M.pinv).toEuclideanLin (M.toEuclideanLin (x - xTilde)) := by
    have hSA : S.toEuclideanLin (A.toEuclideanLin x - A.toEuclideanLin xTilde) =
        M.toEuclideanLin (x - xTilde) := by
      rw [← map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    rw [hSA]; conv_lhs => rw [← Matrix.mul_pinv_mul_self M]
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hcancel : (1 - M * M.pinv)ᵀ * (M * M.pinv) = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm, Matrix.sub_mul, Matrix.one_mul]
    calc M * M.pinv - M * M.pinv * (M * M.pinv)
        = M * M.pinv - M * (M.pinv * M * M.pinv) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.pinv_mul_self_mul_pinv, sub_self]
  have horth : ⟪S.toEuclideanLin (A.toEuclideanLin xTilde - b),
      S.toEuclideanLin (A.toEuclideanLin x - A.toEuclideanLin xTilde)⟫_ℝ = 0 := by
    rw [show S.toEuclideanLin (A.toEuclideanLin xTilde - b) =
        -(1 - M * M.pinv).toEuclideanLin y by rw [hproj_sub, ← map_neg, neg_sub],
      hcol, inner_neg_left, inner_toEuclideanLin_mul, hcancel]; simp
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show S.toEuclideanLin (A.toEuclideanLin x - b) =
    S.toEuclideanLin (A.toEuclideanLin xTilde - b) +
      S.toEuclideanLin (A.toEuclideanLin x - A.toEuclideanLin xTilde) by
      rw [← map_add]; congr 1; abel, norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Explicit sketched least-squares bound for `(S * A).pinv.toEuclideanLin (S.toEuclideanLin b)`. -/
theorem subspaceEmbedding_pinv_sketchedLeastSquares_eps
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype d] [DecidableEq d]
    (S : Matrix m n ℝ) (A : Matrix n d ℝ) (b : EuclideanSpace ℝ n) (ε : ℝ)
    (hemb : S.IsSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) ε) :
    let xTilde : EuclideanSpace ℝ d := (S * A).pinv.toEuclideanLin (S.toEuclideanLin b)
    (∀ x : EuclideanSpace ℝ d,
      ‖A.toEuclideanLin xTilde - b‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin x - b‖) ∧
      ‖A.toEuclideanLin xTilde - b‖ ≤ ((1 + ε) / (1 - ε)) *
          sInf (Set.range fun x : EuclideanSpace ℝ d ↦ ‖A.toEuclideanLin x - b‖) := by
  intro xTilde
  have h := subspaceEmbedding_sketchedLeastSquares_eps S A b ε hemb
    (pinv_mul_toEuclideanLin_isSketchedMinimizer S A b)
  exact ⟨h.1, h.2.2.2⟩

end SubspaceEmbedding

/-! ### 4. Concrete Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

private lemma pinv_fin_one_one {c : ℝ} : (Matrix.of ![![c]]).pinv = Matrix.of ![![c⁻¹]] := by
  by_cases hc : c = 0
  · subst hc; rw [show Matrix.of ![![(0 : ℝ)]] = (0 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; simp, Matrix.pinv_zero]; ext i j; simp
  · refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
      ext i j <;> simp [Matrix.mul_apply, hc]

private lemma pinv_fin_two_one {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) :
    (Matrix.of ![![a], ![b]]).pinv =
      Matrix.of ![![a / (a ^ 2 + b ^ 2), b / (a ^ 2 + b ^ 2)]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> (fin_cases j; simp [Matrix.mul_apply]; field_simp [h0])
  · ext i j; fin_cases i; fin_cases j <;> (simp [Matrix.mul_apply]; field_simp [h0])
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private lemma sketchNystromApprox_fin2_e0 {a b c : ℝ} (ha : a ≠ 0) :
    let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, c]]
    Matrix.sketchNystromApprox Ω (A * Ω) = Matrix.of ![![a, b], ![b, b ^ 2 / a]] := by
  intro Ω A
  rw [sketchNystromApprox_self_eq_transpose A Ω,
    show Ωᵀ * A * Ω = Matrix.of ![![a]] by
      ext i j; fin_cases i; fin_cases j; simp [A, Ω, Matrix.mul_apply],
    pinv_fin_one_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ω, Matrix.mul_apply]
  all_goals field_simp [ha]

private lemma norm_sq_fin2_euc (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma norm_sq_fin1_euc (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp

private lemma toEuc21_sub_sq (a c b0 b1 : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖(Matrix.of ![![a], ![c]] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin x -
        WithLp.toLp 2 ![b0, b1]‖ ^ 2 = (a * x.ofLp 0 - b0) ^ 2 + (c * x.ofLp 0 - b1) ^ 2 := by
  rw [norm_sq_fin2_euc]; simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_one, PiLp.sub_apply,
    Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma frob_sq_fin22 (a b c d : ℝ) :
    ‖Matrix.of ![![a, b], ![c, d]]‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self]; simp [Matrix.trace, Matrix.mul_apply]; ring

private lemma frob_sq_fin21 (a b : ℝ) :
    ‖Matrix.of ![![a], ![b]]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self]; simp [Matrix.trace, Matrix.mul_apply]; ring

private lemma standardFinTwoSplit_ortho :
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
  intro V₁ V₂; refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [V₁, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [V₂, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [V₁, V₂, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_one, Fin.isValue,
      V₁, V₂] <;> norm_num

/-- Positive witness for `halkoMartinssonTropp_deterministicRangeErr` on `[[2, 1], [1, 2]]`
with `Ω = [1; 1]`. -/
theorem halkoMartinssonTropp_rangeFinder_positive_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 ∧
      (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1 ∧ ‖rangeComplProj (A * Ω) * A‖ ^ 2 = 1 ∧
      ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 = 10 ∧
      ‖rangeComplProj (A * Ω) * A‖ ^ 2 <
        ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 := by
  intro A Ω V₁ V₂; obtain ⟨hV₁, hV₂, hV₁₂, hVpart⟩ := standardFinTwoSplit_ortho
  have hV₁Ω : V₁ᵀ * Ω = Matrix.of ![![(1 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [V₁, Ω, Matrix.mul_apply]
  have hΩ₁ : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1 := by
    rw [hV₁Ω, pinv_fin_one_one]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hV₂Ω : V₂ᵀ * Ω = Matrix.of ![![(1 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [V₂, Ω, Matrix.mul_apply]
  have hAΩ : A * Ω = Matrix.of ![![3], ![3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ω, Matrix.mul_apply] <;> norm_num
  have hprojA : rangeComplProj (A * Ω) * A = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    rw [rangeComplProj_def, hAΩ, pinv_fin_two_one (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply] <;> norm_num
  have hlhs : ‖rangeComplProj (A * Ω) * A‖ ^ 2 = 1 := by rw [hprojA, frob_sq_fin22]; norm_num
  have hAV₂_mat : A * V₂ = Matrix.of ![![1], ![2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, V₂, Matrix.mul_apply]
  have hAV₂ : ‖A * V₂‖ ^ 2 = 5 := by rw [hAV₂_mat, frob_sq_fin21]; norm_num
  have htail : ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 = 5 := by
    rw [show A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv = Matrix.of ![![1], ![2]] by
      rw [hAV₂_mat, hV₂Ω, hV₁Ω, pinv_fin_one_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], frob_sq_fin21]; norm_num
  exact ⟨hV₁, hV₂, hV₁₂, hVpart, hΩ₁, hlhs, by linarith, by linarith⟩

/-- Negative witness: when `(V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv = 1` fails, the deterministic
range-finder bound fails strictly (`4 > 1`). -/
theorem halkoMartinssonTropp_rangeFinder_negative_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1 ∧ V₁ᵀ * V₂ = 0 ∧ V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 ∧
      (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv ≠ 1 ∧
      ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 <
        ‖rangeComplProj (A * Ω) * A‖ ^ 2 := by
  intro A Ω V₁ V₂; obtain ⟨hV₁, hV₂, hV₁₂, hVpart⟩ := standardFinTwoSplit_ortho
  have hV₁Ω : V₁ᵀ * Ω = 0 := by ext i j; fin_cases i; fin_cases j; simp [V₁, Ω, Matrix.mul_apply]
  have hne : (V₁ᵀ * Ω) * (V₁ᵀ * Ω).pinv ≠ 1 := by
    rw [hV₁Ω, Matrix.zero_mul]; intro h; have h00 := congr_fun (congr_fun h 0) 0; simp at h00
  have hAΩ : A * Ω = Matrix.of ![![0], ![1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ω, Matrix.mul_apply]
  have hlhs : ‖rangeComplProj (A * Ω) * A‖ ^ 2 = 4 := by
    rw [show rangeComplProj (A * Ω) * A = Matrix.of ![![2, 0], ![0, 0]] by
      rw [rangeComplProj_def, hAΩ, pinv_fin_two_one (by norm_num)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply], frob_sq_fin22]; norm_num
  have hrhs : ‖A * V₂‖ ^ 2 + ‖A * V₂ * (V₂ᵀ * Ω) * (V₁ᵀ * Ω).pinv‖ ^ 2 = 1 := by
    rw [hV₁Ω, Matrix.pinv_zero, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, add_zero,
      show A * V₂ = Matrix.of ![![0], ![1]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, V₂, Matrix.mul_apply], frob_sq_fin21]
    norm_num
  exact ⟨hV₁, hV₂, hV₁₂, hVpart, hne, by linarith⟩

/-- Positive witness for `Matrix.sketchNystromApprox` on `A = [[2, 1], [1, 2]]` and `Ω = [1; 0]`,
exhibiting strict Loewner sandwich `0 < A_nys < A` and exact Schur trace `3/2`. -/
theorem generalizedNystrom_psd_positive_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    A.PosSemidef ∧ Matrix.sketchNystromApprox Ω (A * Ω) = Matrix.of ![![2, 1], ![1, 1 / 2]] ∧
      (Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef ∧
      Matrix.sketchNystromApprox Ω (A * Ω) ≠ 0 ∧
      (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef ∧
      A - Matrix.sketchNystromApprox Ω (A * Ω) ≠ 0 ∧
      (Matrix.sketchNystromApprox Ω (A * Ω)).trace = 5 / 2 ∧
      (A - Matrix.sketchNystromApprox Ω (A * Ω)).trace = 3 / 2 ∧ A.trace = 4 := by
  intro A Ω; let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 0, 1]]
  have hA : A.PosSemidef := (show A = B * Bᴴ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num) ▸
    Matrix.posSemidef_self_mul_conjTranspose B
  have hnys : Matrix.sketchNystromApprox Ω (A * Ω) = Matrix.of ![![2, 1], ![1, 1 / 2]] := by
    simpa [A, Ω] using sketchNystromApprox_fin2_e0 (a := 2) (b := 1) (c := 2) (by norm_num)
  have hne0 : Matrix.sketchNystromApprox Ω (A * Ω) ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; rw [hnys] at h00; norm_num at h00
  have hneA : A - Matrix.sketchNystromApprox Ω (A * Ω) ≠ 0 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1; rw [hnys] at h11; norm_num [A] at h11
  have hloew := sketchNystromApprox_self_loewner_le hA Ω
  exact ⟨hA, hnys, hloew.1, hne0, hloew.2, hneA, by rw [hnys]; simp [Matrix.trace]; norm_num,
    by rw [hnys]; simp [A, Matrix.trace]; norm_num, by simp [A, Matrix.trace]; norm_num⟩

/-- Negative witness: for the symmetric indefinite matrix `A = [[1, 2], [2, 1]]`, `A_nys ≤ A`
fails (`A - Matrix.sketchNystromApprox Ω (A * Ω)` is not positive semidefinite). -/
theorem generalizedNystrom_indefinite_negative_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
    let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    A.IsSymm ∧ ¬ A.PosSemidef ∧
      Matrix.sketchNystromApprox Ω (A * Ω) = Matrix.of ![![1, 2], ![2, 4]] ∧
      ¬ (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef := by
  intro A Ω
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnA : ¬ A.PosSemidef := fun h ↦ by
    have hx := h.dotProduct_mulVec_nonneg ![1, -1]; simp [A, dotProduct, Matrix.mulVec] at hx
  have hnys : Matrix.sketchNystromApprox Ω (A * Ω) = Matrix.of ![![1, 2], ![2, 4]] := by
    rw [show A = Matrix.of ![![1, 2], ![2, 1]] from rfl,
      show Ω = (Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) from rfl,
      sketchNystromApprox_fin2_e0 (a := 1) (b := 2) (c := 1) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hnSub : ¬ (A - Matrix.sketchNystromApprox Ω (A * Ω)).PosSemidef := fun h ↦ by
    have hx := h.dotProduct_mulVec_nonneg ![0, 1]; rw [hnys] at hx
    simp [A, dotProduct, Matrix.mulVec] at hx
  exact ⟨hsymm, hnA, hnys, hnSub⟩

/-- Positive witness for `Matrix.IsSubspaceEmbedding` and
`subspaceEmbedding_sketchedLeastSquares_eps` with distortion `ε = 11 / 25`, where
`xTilde = 9 / 13 ≠ 1 / 2 = x^*`. -/
theorem subspaceEmbedding_sketchedLeastSquares_positive_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![6 / 5, 0], ![0, 4 / 5]]
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![9 / 13]
    S.IsSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) (11 / 25) ∧ xTilde ≠ xStar ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
        ‖S.toEuclideanLin (A.toEuclideanLin x - b)‖) ∧
      ‖A.toEuclideanLin xStar - b‖ < ‖A.toEuclideanLin xTilde - b‖ ∧
      ‖A.toEuclideanLin xTilde - b‖ ≤
        Real.sqrt ((1 + (11 / 25 : ℝ)) / (1 - (11 / 25 : ℝ))) *
          ‖A.toEuclideanLin xStar - b‖ := by
  intro S A b xStar xTilde
  have hemb : S.IsSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) (11 / 25) := by
    refine ⟨by norm_num, by norm_num, fun v _ ↦ ?_⟩
    rw [show ‖S.toEuclideanLin v‖ ^ 2 =
        (36 / 25 : ℝ) * (v.ofLp 0) ^ 2 + (16 / 25 : ℝ) * (v.ofLp 1) ^ 2 by
      rw [norm_sq_fin2_euc]; simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_two, S,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring, norm_sq_fin2_euc]
    constructor <;> nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hne : xTilde ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [xTilde, xStar] at h0
  have hmin : ∀ x : EuclideanSpace ℝ (Fin 1), ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
      ‖S.toEuclideanLin (A.toEuclideanLin x - b)‖ := fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_fin2_euc, norm_sq_fin2_euc]
      simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_two, Fin.sum_univ_one, PiLp.sub_apply,
        S, A, b, xTilde, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x.ofLp 0 - 9 / 13)])
  have hstrict : ‖A.toEuclideanLin xStar - b‖ < ‖A.toEuclideanLin xTilde - b‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      dsimp only [A, b]; rw [toEuc21_sub_sq, toEuc21_sub_sq]
      simp only [xStar, xTilde, Fin.isValue, Matrix.cons_val_zero]; norm_num)
  exact ⟨hemb, hne, hmin, hstrict,
    (subspaceEmbedding_sketchedLeastSquares_eps S A b (11 / 25) hemb hmin).1 xStar⟩

/-- Negative witness: embedding only `LinearMap.range A.toEuclideanLin` (without `b`) fails
the sketched least-squares accuracy bound (`√101 > 3 * 1`). -/
theorem subspaceEmbedding_missingRhs_negative_witness :
    let S : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 10]]
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
    S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) 0 ∧
      ¬ S.IsSubspaceEmbedding
        (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) (1 / 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
        ‖S.toEuclideanLin (A.toEuclideanLin x - b)‖) ∧
      ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) * ‖A.toEuclideanLin 0 - b‖ <
        ‖A.toEuclideanLin xTilde - b‖ := by
  intro S A b xTilde
  have hemb_range : S.IsSubspaceEmbedding (LinearMap.range A.toEuclideanLin) 0 := by
    refine ⟨le_rfl, zero_lt_one, ?_⟩; rintro _ ⟨x, rfl⟩
    rw [show ‖S.toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 = (x.ofLp 0) ^ 2 by
        rw [norm_sq_fin1_euc]; simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_two,
          Fin.sum_univ_one, S, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
      show ‖A.toEuclideanLin x‖ ^ 2 = (x.ofLp 0) ^ 2 by
        rw [norm_sq_fin2_euc]; simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_one, A,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring]; norm_num
  have hnot_emb : ¬ S.IsSubspaceEmbedding
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}) (1 / 2) := fun h ↦ by
    have hup := h.norm_sq_le (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b)))
    rw [show ‖S.toEuclideanLin b‖ ^ 2 = 100 by
        rw [norm_sq_fin1_euc]; simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_two, S, b,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num,
      show ‖b‖ ^ 2 = 1 by
        rw [norm_sq_fin2_euc]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, b]; norm_num]
      at hup; norm_num at hup
  have hmin : ∀ x : EuclideanSpace ℝ (Fin 1), ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
      ‖S.toEuclideanLin (A.toEuclideanLin x - b)‖ := fun x ↦ by
    rw [show S.toEuclideanLin (A.toEuclideanLin xTilde - b) = 0 by
      ext i; fin_cases i; simp only [toEuclideanLin_ofLp_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        PiLp.sub_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply, S, A, b, xTilde]; norm_num, norm_zero]; exact norm_nonneg _
  have hfail : ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) * ‖A.toEuclideanLin 0 - b‖ <
      ‖A.toEuclideanLin xTilde - b‖ := by
    have hb0 : ‖A.toEuclideanLin 0 - b‖ = 1 := by
      have hsq : ‖A.toEuclideanLin 0 - b‖ ^ 2 = 1 := by
        dsimp only [A, b]; rw [toEuc21_sub_sq]; simp only [PiLp.zero_apply]; norm_num
      nlinarith [norm_nonneg (A.toEuclideanLin 0 - b)]
    have hres_gt : (3 : ℝ) < ‖A.toEuclideanLin xTilde - b‖ :=
      (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by
        dsimp only [A, b]; rw [toEuc21_sub_sq]
        simp only [xTilde, Fin.isValue, Matrix.cons_val_zero]; norm_num)
    rw [hb0]; linarith
  exact ⟨hemb_range, hnot_emb, hmin, hfail⟩

end Witnesses

end NumericalAnalysis.SchwarzFilterHalko
