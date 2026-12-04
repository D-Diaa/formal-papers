module

public import PaperLib.Optimization.Conic.MatrixSLemma.QuadraticMatrixForm
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import Mathlib.Algebra.Order.Star.Real
import PaperLib.Optimization.Conic.MatrixSLemma.StrictInequality
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Data-Driven Quadratic State-Feedback Stabilization via Quadratic Matrix Inequalities

This module develops the Quadratic Matrix Inequality (QMI) parameterization of noisy input-state
trajectories $(U_-, X_-, X_+)$ and necessary-and-sufficient linear matrix inequality conditions for
direct data-driven quadratic stabilization.

## Main definitions

* `PaperLib.Optimization.MatrixSLemma.qmiDataFactor`,
  `PaperLib.Optimization.MatrixSLemma.qmiDataMatrix`,
  `PaperLib.Optimization.MatrixSLemma.qmiExplainingSystems`: QMI parameterization of the set
  $\Sigma$ of all state-space pairs $(A, B)$ compatible with $X_+ = A X_- + B U_- + W_-$ and
  $W_-^\top \in \mathrm{qmiSet}(\Phi)$.
* `PaperLib.Optimization.MatrixSLemma.IsInformativeForQuadStab`,
  `PaperLib.Optimization.MatrixSLemma.quadStabQmiMatrix`,
  `PaperLib.Optimization.MatrixSLemma.quadStabLMIMatrix`: data informativity for quadratic
  stabilization and the $(3n + m) \times (3n + m)$ synthesis LMI block matrix.

## Main results

* `PaperLib.Optimization.MatrixSLemma.mem_qmiExplainingSystems_iff`,
  `PaperLib.Optimization.MatrixSLemma.neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix`,
  `PaperLib.Optimization.MatrixSLemma.neg_toBlocks₂₂_posDef_of_injective_transpose`: QMI
  characterization and compactness/kernel structure of the explaining system set $\Sigma$.
* `PaperLib.Optimization.MatrixSLemma.closedLoop_quadStab_of_quadStabLMI`,
  `PaperLib.Optimization.MatrixSLemma.isInformativeForQuadStab_iff`: necessary and sufficient LMI
  characterization of data-driven quadratic stabilization and closed-loop Schur stability of
  $K = L P^{-1}$.
* `PaperLib.Optimization.MatrixSLemma.isInformativeForQuadStab_fullRank_iff`,
  `PaperLib.Optimization.MatrixSLemma.exists_factor_fromRows_of_quadStab`: strict full-row-rank
  LMI variant and necessary subspace inclusion
  $\mathrm{im}\begin{bmatrix} I_n \\ K \end{bmatrix} \subseteq
  \mathrm{im}\begin{bmatrix} X_- \\ U_- \end{bmatrix}$.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
* H. J. van Waarde, M. K. Camlibel, J. Eising, and H. L. Trentelman, *Quadratic Matrix
  Inequalities with Applications to Data-Based Control*, SIAM J. Control Optim. **61** (2023),
  no. 4, 2251–2281, doi:10.1137/22m1486807.
-/

public section

open Set Matrix
open scoped Matrix

namespace PaperLib.Optimization.MatrixSLemma

/-! ### Explaining System Set $\Sigma$ and Data-Noise QMI Matrix -/

section ExplainingSystems

variable {n m T : Type*}

private lemma isSymm_of_posDef_dd {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.isHermitian.eq

private lemma isSymm_of_posSemidef_dd {P : Matrix n n ℝ} (hP : P.PosSemidef) : P.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.isHermitian.eq

private lemma posSemidef_transpose_mul_self_dd [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma posDef_conj_isSymm_of_isUnit_dd [Fintype n] [DecidableEq n]
    {D Y : Matrix n n ℝ} (hD : D.PosDef) (hY_symm : Y.IsSymm) (hY_unit : IsUnit Y) :
    (Y * D * Y).PosDef := by
  have hD_symm : D.IsSymm := isSymm_of_posDef_dd hD
  have hsym : (Y * D * Y).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hY_symm.eq, hD_symm.eq, Matrix.mul_assoc]
  have hY_det : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY_unit
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym.eq, fun v hv ↦ ?_⟩
  have hstar : star v = v := rfl
  rw [hstar, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, hY_symm.eq]
  have hv' : Y *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    calc v = (Y⁻¹ * Y) *ᵥ v := by rw [nonsing_inv_mul Y hY_det, one_mulVec]
      _ = Y⁻¹ *ᵥ (Y *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero]
  simpa using hD.dotProduct_mulVec_pos hv'

/-- Affine data-transformation factor
$\begin{bmatrix} I_n & X_+ \\ 0 & -X_- \\ 0 & -U_- \end{bmatrix}$ mapping the disturbance QMI
matrix $\Phi$ to the system-parameter QMI matrix. -/
def qmiDataFactor [DecidableEq n]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ T) ℝ :=
  fromBlocks (1 : Matrix n n ℝ) X_plus 0 (-fromRows X_minus U_minus)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.qmiDataFactor`. -/
theorem qmiDataFactor_def [DecidableEq n]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ) :
    qmiDataFactor X_plus X_minus U_minus =
      fromBlocks (1 : Matrix n n ℝ) X_plus 0 (-fromRows X_minus U_minus) := by rfl

/-- System-parameter QMI matrix
$N = \begin{bmatrix} I_n & X_+ \\ 0 & -X_- \\ 0 & -U_- \end{bmatrix} \Phi
\begin{bmatrix} I_n & X_+ \\ 0 & -X_- \\ 0 & -U_- \end{bmatrix}^\top$. -/
def qmiDataMatrix [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  qmiDataFactor X_plus X_minus U_minus * Φ * (qmiDataFactor X_plus X_minus U_minus)ᵀ

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.qmiDataMatrix`. -/
theorem qmiDataMatrix_def [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) :
    qmiDataMatrix X_plus X_minus U_minus Φ =
      qmiDataFactor X_plus X_minus U_minus * Φ * (qmiDataFactor X_plus X_minus U_minus)ᵀ := by rfl

/-- Set $\Sigma$ of all state-input system pairs $(A, B)$ explaining the trajectory data
$X_+ = A X_- + B U_- + W_-$ for some disturbance sequence $W_-$ with
$W_-^\top \in \mathrm{qmiSet}(\Phi)$. -/
def qmiExplainingSystems [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) : Set (Matrix n n ℝ × Matrix n m ℝ) :=
  {p | ∃ W_minus : Matrix n T ℝ, W_minusᵀ ∈ qmiSet Φ ∧
    X_plus = p.1 * X_minus + p.2 * U_minus + W_minus}

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.qmiExplainingSystems`. -/
theorem qmiExplainingSystems_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) :
    qmiExplainingSystems X_plus X_minus U_minus Φ =
      {p | ∃ W_minus : Matrix n T ℝ, W_minusᵀ ∈ qmiSet Φ ∧
        X_plus = p.1 * X_minus + p.2 * U_minus + W_minus} := by rfl

/-- Algebraic identity relating `qmiEval` of `qmiDataMatrix` at `fromRows Aᵀ Bᵀ` to `qmiEval Φ` at
`(X_plus - A * X_minus - B * U_minus)ᵀ`. -/
theorem qmiEval_qmiDataMatrix [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    qmiEval (qmiDataMatrix X_plus X_minus U_minus Φ) (fromRows Aᵀ Bᵀ) =
      qmiEval Φ (X_plus - A * X_minus - B * U_minus)ᵀ := by
  have hfactor : (qmiDataFactor X_plus X_minus U_minus)ᵀ *
      fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ) =
      fromRows (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus)ᵀ := by
    rw [qmiDataFactor_def, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      transpose_fromRows, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.mul_one, Matrix.neg_mul, fromCols_mul_fromRows]
    congr 1
    simp only [transpose_sub, transpose_mul]
    abel
  have hfactor_t : (fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ))ᵀ *
      qmiDataFactor X_plus X_minus U_minus =
      (fromRows (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus)ᵀ)ᵀ := by
    rw [← hfactor, transpose_mul, transpose_transpose]
  rw [qmiEval_def, qmiEval_def, qmiDataMatrix_def]
  calc (fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ))ᵀ *
        (qmiDataFactor X_plus X_minus U_minus * Φ *
          (qmiDataFactor X_plus X_minus U_minus)ᵀ) *
        fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ)
      = ((fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ))ᵀ *
          qmiDataFactor X_plus X_minus U_minus) * Φ *
          ((qmiDataFactor X_plus X_minus U_minus)ᵀ *
            fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ)) := by
          simp only [Matrix.mul_assoc]
    _ = (fromRows (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus)ᵀ)ᵀ * Φ *
          fromRows (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus)ᵀ := by
          rw [hfactor, hfactor_t]

/-- **QMI characterization of the explaining system set $\Sigma$**: $(A, B)$ belongs to
`qmiExplainingSystems X_plus X_minus U_minus Φ` if and only if `fromRows Aᵀ Bᵀ` belongs to
`qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ)`. -/
theorem mem_qmiExplainingSystems_iff [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (A, B) ∈ qmiExplainingSystems X_plus X_minus U_minus Φ ↔
      fromRows Aᵀ Bᵀ ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ) := by
  rw [qmiExplainingSystems_def, mem_qmiSet_iff, qmiEval_qmiDataMatrix]
  constructor
  · rintro ⟨W_minus, hW, hX⟩
    have hW_eq : W_minus = X_plus - A * X_minus - B * U_minus := by
      rw [hX]; abel
    rw [← hW_eq]
    exact mem_qmiSet_iff.mp hW
  · intro hpsd
    refine ⟨X_plus - A * X_minus - B * U_minus, mem_qmiSet_iff.mpr hpsd, ?_⟩
    abel

/-- Every parameter matrix $Z : \mathrm{Matrix}\ (n \oplus m)\ n\ \mathbb{R}$ decomposes uniquely as
`fromRows Aᵀ Bᵀ`, so universal quantification over `(A, B) ∈ Σ` is equivalent to universal
quantification over `Z ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ)`. -/
theorem forall_mem_qmiExplainingSystems_iff [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (P : Matrix (n ⊕ m) n ℝ → Prop) :
    (∀ p ∈ qmiExplainingSystems X_plus X_minus U_minus Φ, P (fromRows p.1ᵀ p.2ᵀ)) ↔
      ∀ Z ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ), P Z := by
  constructor
  · intro hall Z hZ
    let A : Matrix n n ℝ := fun i j ↦ Z (Sum.inl j) i
    let B : Matrix n m ℝ := fun i u ↦ Z (Sum.inr u) i
    have hZ_eq : fromRows Aᵀ Bᵀ = Z := by ext (j | u) i <;> rfl
    rw [← hZ_eq] at hZ ⊢
    exact hall (A, B) ((mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ A B).mpr hZ)
  · intro hall p hp
    exact hall (fromRows p.1ᵀ p.2ᵀ)
      ((mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ p.1 p.2).mp hp)

/-- Symmetry of `qmiDataMatrix` when $\Phi$ is symmetric. -/
theorem isSymm_qmiDataMatrix [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) :
    (qmiDataMatrix X_plus X_minus U_minus Φ).IsSymm := by
  rw [IsSymm, qmiDataMatrix_def, transpose_mul, transpose_mul, transpose_transpose, hΦ.eq,
    Matrix.mul_assoc]

/-- Explicit formulas for the `(1, 2)` and `(2, 2)` blocks of `qmiDataMatrix`. -/
theorem toBlocks_qmiDataMatrix [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) :
    (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₁₂ =
        -(Φ.toBlocks₁₂ + X_plus * Φ.toBlocks₂₂) * (fromRows X_minus U_minus)ᵀ ∧
      (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ =
        fromRows X_minus U_minus * Φ.toBlocks₂₂ * (fromRows X_minus U_minus)ᵀ := by
  rw [qmiDataMatrix_def, qmiDataFactor_def]
  constructor
  · conv_lhs => enter [1, 1, 2]; rw [← fromBlocks_toBlocks Φ]
    simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, toBlocks_fromBlocks₁₂,
      Matrix.add_mul, Matrix.mul_assoc]
  · conv_lhs => enter [1, 1, 2]; rw [← fromBlocks_toBlocks Φ]
    simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, toBlocks_fromBlocks₂₂, Matrix.mul_assoc]

/-- Structural hypotheses for the unbounded Strict Matrix $\mathcal{S}$-lemma hold automatically for
`qmiDataMatrix` whenever $\Phi$ is symmetric and $-\Phi_{22} \succ 0$. -/
theorem neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef) :
    (-(qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂).PosSemidef ∧
      (∀ v : n ⊕ m → ℝ,
        (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ *ᵥ v = 0 ↔
          (fromRows X_minus U_minus)ᵀ *ᵥ v = 0) ∧
      (∀ v : n ⊕ m → ℝ,
        (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ *ᵥ v = 0 →
          (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₁₂ *ᵥ v = 0) := by
  obtain ⟨h12, h22⟩ := toBlocks_qmiDataMatrix X_plus X_minus U_minus Φ
  let D : Matrix (n ⊕ m) T ℝ := fromRows X_minus U_minus
  have hneg22 : -(qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ =
      D * (-Φ.toBlocks₂₂) * Dᵀ := by
    dsimp [D]; rw [h22]; simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hpsd : (-(qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂).PosSemidef := by
    rw [hneg22]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hΦ₂₂.posSemidef.mul_mul_conjTranspose_same D
  have hker_iff : ∀ v : n ⊕ m → ℝ,
      (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ *ᵥ v = 0 ↔ Dᵀ *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv
      by_contra hDv
      have hpos : 0 < (Dᵀ *ᵥ v) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (Dᵀ *ᵥ v) :=
        hΦ₂₂.dotProduct_mulVec_pos hDv
      have hzero : (Dᵀ *ᵥ v) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (Dᵀ *ᵥ v) = 0 := by
        calc (Dᵀ *ᵥ v) ⬝ᵥ (-Φ.toBlocks₂₂) *ᵥ (Dᵀ *ᵥ v)
            = v ⬝ᵥ (D * (-Φ.toBlocks₂₂) * Dᵀ) *ᵥ v := by
                conv_rhs =>
                  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
                    ← mulVec_transpose]
          _ = -(v ⬝ᵥ (qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ *ᵥ v) := by
                rw [← hneg22, neg_mulVec, dotProduct_neg]
          _ = 0 := by rw [hv, dotProduct_zero, neg_zero]
      linarith
    · intro hDv
      dsimp [D] at hDv
      rw [h22, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hDv, mulVec_zero, mulVec_zero]
  refine ⟨hpsd, hker_iff, fun v hv ↦ ?_⟩
  have hDv : (fromRows X_minus U_minus)ᵀ *ᵥ v = 0 := (hker_iff v).mp hv
  rw [h12, ← mulVec_mulVec, hDv, mulVec_zero]

/-- Under full row rank of $\begin{bmatrix} X_- \\ U_- \end{bmatrix}$ (injectivity of
`(fromRows X_minus U_minus)ᵀ.mulVec`), `-(qmiDataMatrix ...).toBlocks₂₂` is strictly positive
definite and `qmiSet (qmiDataMatrix ...)` is compact. -/
theorem neg_toBlocks₂₂_posDef_of_injective_transpose [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hRank : Function.Injective (fromRows X_minus U_minus)ᵀ.mulVec) :
    (-(qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂).PosDef ∧
      IsCompact (qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ)) := by
  obtain ⟨_, h22⟩ := toBlocks_qmiDataMatrix X_plus X_minus U_minus Φ
  let D : Matrix (n ⊕ m) T ℝ := fromRows X_minus U_minus
  have hΦ22_symm : (-Φ.toBlocks₂₂).IsSymm := isSymm_of_posDef_dd hΦ₂₂
  have hpd : (-(qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂).PosDef := by
    have hneg : -(qmiDataMatrix X_plus X_minus U_minus Φ).toBlocks₂₂ =
        D * (-Φ.toBlocks₂₂) * Dᵀ := by
      dsimp [D]; rw [h22]; simp only [Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg, posDef_iff_dotProduct_mulVec]
    have hsym : (D * (-Φ.toBlocks₂₂) * Dᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hΦ22_symm.eq, Matrix.mul_assoc]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym.eq,
      fun v hv ↦ ?_⟩
    have hstar : star v = v := rfl
    rw [hstar, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
    have hDv : Dᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv (hRank (by simpa using h0))
    simpa using hΦ₂₂.dotProduct_mulVec_pos hDv
  exact ⟨hpd, isCompact_qmiSet_of_neg_toBlocks₂₂_posDef
    (isSymm_qmiDataMatrix X_plus X_minus U_minus hΦ) hpd⟩

end ExplainingSystems

/-! ### Data-Driven Quadratic Stabilization -/

section QuadraticStabilization

variable {n m T : Type*}

/-- Dual discrete Lyapunov criterion: if $P \succ 0$ and $P - A P A^\top \succ 0$, then $A$ is
Schur stable. -/
theorem isSchurStable_of_posDef_sub_mul_transpose [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hP : P.PosDef) (hLyap : (P - A * P * Aᵀ).PosDef) :
    A.IsSchurStable := by
  have hAt : Aᵀ.IsSchurStable := by
    refine isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, steinLinearMap Aᵀ P, hP, ?_, rfl⟩
    simpa [steinLinearMap_apply] using hLyap
  exact isSchurStable_transpose_iff.mp hAt

/-- Informativity of noisy data $(U_-, X_-, X_+)$ for **quadratic stabilization**: there exist a
common Lyapunov matrix $P \succ 0$ and state-feedback gain $K$ such that
$P - (A + B K) P (A + B K)^\top \succ 0$ holds for every $(A, B) \in \Sigma$. -/
def IsInformativeForQuadStab [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) : Prop :=
  ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ), P.PosDef ∧
    ∀ p ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ).PosDef

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.IsInformativeForQuadStab`. -/
theorem isInformativeForQuadStab_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) :
    IsInformativeForQuadStab X_plus X_minus U_minus Φ ↔
      ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ), P.PosDef ∧
        ∀ p ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
          (P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ).PosDef := Iff.rfl

/-- Partitioned Lyapunov QMI matrix
$M(P, K) = \begin{bmatrix} P & 0 \\ 0 & -\begin{bmatrix} I \\ K \end{bmatrix} P
\begin{bmatrix} I \\ K \end{bmatrix}^\top \end{bmatrix}$. -/
def quadStabQmiMatrix [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  fromBlocks P 0 0 (-(fromRows (1 : Matrix n n ℝ) K * P * (fromRows (1 : Matrix n n ℝ) K)ᵀ))

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.quadStabQmiMatrix`. -/
theorem quadStabQmiMatrix_def [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) :
    quadStabQmiMatrix P K =
      fromBlocks P 0 0
        (-(fromRows (1 : Matrix n n ℝ) K * P * (fromRows (1 : Matrix n n ℝ) K)ᵀ)) := by rfl

/-- `quadStabQmiMatrix` at `P = 0` is zero. -/
@[simp]
theorem quadStabQmiMatrix_zero_left [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) :
    quadStabQmiMatrix (0 : Matrix n n ℝ) K = 0 := by
  simp [quadStabQmiMatrix_def]

private lemma isSymm_quadStabQmiMatrix [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (K : Matrix m n ℝ) :
    (quadStabQmiMatrix P K).IsSymm := by
  have hP_symm : P.IsSymm := isSymm_of_posDef_dd hP
  have h2 : (fromRows (1 : Matrix n n ℝ) K * P * (fromRows (1 : Matrix n n ℝ) K)ᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
  exact isSymm_fromBlocks_iff.mpr ⟨hP_symm, rfl, by simp, h2.neg⟩

private lemma qmiEval_quadStabQmiMatrix [Fintype n] [DecidableEq n] [Fintype m]
    (P : Matrix n n ℝ) (K : Matrix m n ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    qmiEval (quadStabQmiMatrix P K) (fromRows Aᵀ Bᵀ) =
      P - (A + B * K) * P * (A + B * K)ᵀ := by
  have hprod : (fromRows Aᵀ Bᵀ)ᵀ * fromRows (1 : Matrix n n ℝ) K = A + B * K := by
    rw [transpose_fromRows, transpose_transpose, transpose_transpose, fromCols_mul_fromRows,
      Matrix.mul_one]
  have hprod_t : (fromRows (1 : Matrix n n ℝ) K)ᵀ * fromRows Aᵀ Bᵀ = (A + B * K)ᵀ := by
    rw [← hprod, transpose_mul, transpose_transpose]
  rw [quadStabQmiMatrix_def, qmiEval_fromBlocks]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul]
  have hassoc : (fromRows Aᵀ Bᵀ)ᵀ *
      (fromRows (1 : Matrix n n ℝ) K * P * (fromRows (1 : Matrix n n ℝ) K)ᵀ) *
      fromRows Aᵀ Bᵀ = (A + B * K) * P * (A + B * K)ᵀ := by
    calc (fromRows Aᵀ Bᵀ)ᵀ *
          (fromRows (1 : Matrix n n ℝ) K * P * (fromRows (1 : Matrix n n ℝ) K)ᵀ) *
          fromRows Aᵀ Bᵀ
        = ((fromRows Aᵀ Bᵀ)ᵀ * fromRows (1 : Matrix n n ℝ) K) * P *
            ((fromRows (1 : Matrix n n ℝ) K)ᵀ * fromRows Aᵀ Bᵀ) := by
              simp only [Matrix.mul_assoc]
      _ = (A + B * K) * P * (A + B * K)ᵀ := by rw [hprod, hprod_t]
  rw [hassoc, sub_eq_add_neg]

/-- The $(3n + m) \times (3n + m)$ linear matrix inequality block matrix for data-driven quadratic
stabilization. -/
def quadStabLMIMatrix [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ n) ((n ⊕ (n ⊕ m)) ⊕ n) ℝ :=
  fromBlocks
    (fromBlocks (P - β • 1) 0 0 (fromBlocks (-P) (-Lᵀ) (-L) 0) -
      α • qmiDataMatrix X_plus X_minus U_minus Φ)
    (fromRows 0 (fromRows 0 L))
    (fromRows 0 (fromRows 0 L))ᵀ
    P

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.quadStabLMIMatrix`. -/
theorem quadStabLMIMatrix_def [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ) :
    quadStabLMIMatrix X_plus X_minus U_minus Φ P L α β =
      fromBlocks
        (fromBlocks (P - β • 1) 0 0 (fromBlocks (-P) (-Lᵀ) (-L) 0) -
          α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows 0 (fromRows 0 L))
        (fromRows 0 (fromRows 0 L))ᵀ
        P := by rfl

private lemma schur_quadStabLMIMatrix_eq [Fintype n] [DecidableEq n] [Fintype T]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    {P : Matrix n n ℝ} (hP : P.PosDef) (L : Matrix m n ℝ) (α β : ℝ) :
    (fromBlocks (P - β • 1) 0 0 (fromBlocks (-P) (-Lᵀ) (-L) 0) -
        α • qmiDataMatrix X_plus X_minus U_minus Φ) -
      fromRows 0 (fromRows 0 L) * P⁻¹ * (fromRows 0 (fromRows 0 L))ᵀ =
      quadStabQmiMatrix P (L * P⁻¹) - α • qmiDataMatrix X_plus X_minus U_minus Φ -
        fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
  have hP_symm : P.IsSymm := isSymm_of_posDef_dd hP
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  have hLP : (L * P⁻¹) * P = L := by rw [Matrix.mul_assoc, nonsing_inv_mul P hP_det, Matrix.mul_one]
  have hPLt : P * (L * P⁻¹)ᵀ = Lᵀ := by
    rw [transpose_mul, transpose_nonsing_inv, hP_symm.eq, ← Matrix.mul_assoc,
      mul_nonsing_inv P hP_det, Matrix.one_mul]
  have hLPL : L * (L * P⁻¹)ᵀ = L * P⁻¹ * Lᵀ := by
    rw [transpose_mul, transpose_nonsing_inv, hP_symm.eq, ← Matrix.mul_assoc]
  have h22 : fromBlocks (-P) (-Lᵀ) (-L) (0 : Matrix m m ℝ) -
      fromRows (0 : Matrix n n ℝ) L * P⁻¹ * (fromRows (0 : Matrix n n ℝ) L)ᵀ =
      -(fromRows (1 : Matrix n n ℝ) (L * P⁻¹) * P *
        (fromRows (1 : Matrix n n ℝ) (L * P⁻¹))ᵀ) := by
    rw [transpose_fromRows, transpose_zero, fromRows_mul, Matrix.zero_mul, fromRows_mul_fromCols,
      transpose_fromRows, transpose_one, fromRows_mul, Matrix.one_mul, hLP, fromRows_mul_fromCols,
      Matrix.mul_one, hPLt, hLPL, fromBlocks_neg]
    simp only [Matrix.zero_mul, Matrix.mul_zero]
    ext (i | u) (j | v) <;> simp
  have houter : fromRows (0 : Matrix n n ℝ) (fromRows (0 : Matrix n n ℝ) L) * P⁻¹ *
      (fromRows (0 : Matrix n n ℝ) (fromRows (0 : Matrix n n ℝ) L))ᵀ =
      fromBlocks (0 : Matrix n n ℝ) 0 0
        (fromRows (0 : Matrix n n ℝ) L * P⁻¹ * (fromRows (0 : Matrix n n ℝ) L)ᵀ) := by
    rw [transpose_fromRows, transpose_zero, fromRows_mul, Matrix.zero_mul, fromRows_mul_fromCols]
    simp only [Matrix.zero_mul, Matrix.mul_zero]
  rw [houter, quadStabQmiMatrix_def, ← h22]
  ext (i | (r | u)) (j | (s | v)) <;>
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- **Unconditional sufficiency for data-driven quadratic stabilization**: if $P \succ 0$,
$\alpha \ge 0$, $\beta > 0$, and `(quadStabLMIMatrix X_plus X_minus U_minus Φ P L α β).PosSemidef`,
then $K := L P^{-1}$ quadratically stabilizes (and hence makes Schur stable) $A + B K$ for every
$(A, B) \in \Sigma$. -/
theorem closedLoop_quadStab_of_quadStabLMI [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) (L : Matrix m n ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (quadStabLMIMatrix X_plus X_minus U_minus Φ P L α β).PosSemidef) :
    ∀ p ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (P - (p.1 + p.2 * (L * P⁻¹)) * P * (p.1 + p.2 * (L * P⁻¹))ᵀ).PosDef ∧
        (p.1 + p.2 * (L * P⁻¹)).IsSchurStable := by
  have hschur := (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hP).mp hLMI
  rw [schur_quadStabLMIMatrix_eq X_plus X_minus U_minus Φ hP L α β] at hschur
  let K : Matrix m n ℝ := L * P⁻¹
  have hM_symm : (quadStabQmiMatrix P K).IsSymm := isSymm_quadStabQmiMatrix hP K
  intro p hp
  have hZ : fromRows p.1ᵀ p.2ᵀ ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ) :=
    (mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ p.1 p.2).mp hp
  have hpd : (qmiEval (quadStabQmiMatrix P K) (fromRows p.1ᵀ p.2ᵀ)).PosDef := by
    rw [mem_qmiSet_iff] at hZ
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
               exact (IsSymm.qmiEval hM_symm _).eq, fun y hy ↦ ?_⟩
    have hstar : star y = y := rfl
    rw [hstar]
    have h1 := (PosSemidef.qmiEval hschur (fromRows p.1ᵀ p.2ᵀ)).dotProduct_mulVec_nonneg y
    have hfb : qmiEval (fromBlocks (β • (1 : Matrix n n ℝ))
        (0 : Matrix n (n ⊕ m) ℝ) 0 0) (fromRows p.1ᵀ p.2ᵀ) = β • 1 := by
      simp [qmiEval_fromBlocks]
    rw [qmiEval_sub_left, qmiEval_sub_left, qmiEval_smul_left, hfb, sub_mulVec, sub_mulVec,
      smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 := hZ.dotProduct_mulVec_nonneg y
    rw [hstar] at h1 h2
    have hyy : 0 < y ⬝ᵥ y := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (fun h0 ↦ hy (dotProduct_self_eq_zero.mp h0.symm))
    nlinarith [mul_nonneg hα h2, mul_pos hβ hyy]
  rw [qmiEval_quadStabQmiMatrix P K p.1 p.2] at hpd
  exact ⟨hpd, isSchurStable_of_posDef_sub_mul_transpose hP hpd⟩

/-- **Necessary and sufficient LMI condition for data-driven quadratic stabilization**: under
$\Phi = \Phi^\top$, $-\Phi_{22} \succ 0$, and the generalized Slater condition on `qmiDataMatrix`
(`[Nonempty n]`), the data are informative for quadratic stabilization if and only if there exist
$P \succ 0$, $L$, $\alpha \ge 0$, and $\beta > 0$ satisfying
`(quadStabLMIMatrix X_plus X_minus U_minus Φ P L α β).PosSemidef`. -/
theorem isInformativeForQuadStab_iff [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Fintype T]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hSlater : ∃ Z₀ : Matrix (n ⊕ m) n ℝ,
      Z₀ ∈ strictQmiSet (qmiDataMatrix X_plus X_minus U_minus Φ)) :
    IsInformativeForQuadStab X_plus X_minus U_minus Φ ↔
      ∃ (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ),
        P.PosDef ∧ 0 ≤ α ∧ 0 < β ∧
        (quadStabLMIMatrix X_plus X_minus U_minus Φ P L α β).PosSemidef := by
  refine ⟨fun ⟨P, K, hP, hstab⟩ ↦ ?_, fun ⟨P, L, α, β, hP, hα, hβ, hLMI⟩ ↦ ?_⟩
  · let M := quadStabQmiMatrix P K
    let N := qmiDataMatrix X_plus X_minus U_minus Φ
    have hM_symm : M.IsSymm := isSymm_quadStabQmiMatrix hP K
    have hM₂₂ : (-M.toBlocks₂₂).PosSemidef := by
      change (-(quadStabQmiMatrix P K).toBlocks₂₂).PosSemidef
      rw [quadStabQmiMatrix_def, toBlocks_fromBlocks₂₂, neg_neg]
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hP.posSemidef.mul_mul_conjTranspose_same (fromRows (1 : Matrix n n ℝ) K)
    obtain ⟨hN₂₂, _, hker⟩ :=
      neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix X_plus X_minus U_minus hΦ₂₂
    have himp : ∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef := by
      refine (forall_mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ
        (fun Z ↦ (qmiEval M Z).PosDef)).mp ?_
      intro p hp
      rw [show qmiEval M (fromRows p.1ᵀ p.2ᵀ) = P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ from
        qmiEval_quadStabQmiMatrix P K p.1 p.2]
      exact hstab p hp
    obtain ⟨α, hα, β, hβ, hpsd⟩ :=
      (strictMatrixSLemma_unbounded_iff hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ)
        hM₂₂ hN₂₂ hker hSlater).mp himp
    let L : Matrix m n ℝ := K * P
    have hLPinv : L * P⁻¹ = K := by
      dsimp [L]
      rw [Matrix.mul_assoc, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit),
        Matrix.mul_one]
    refine ⟨P, L, α, β, hP, hα, hβ, ?_⟩
    rw [quadStabLMIMatrix_def]
    refine (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hP).mpr ?_
    rw [schur_quadStabLMIMatrix_eq X_plus X_minus U_minus Φ hP L α β, hLPinv]
    exact hpsd
  · exact ⟨P, L * P⁻¹, hP, fun p hp ↦
      (closedLoop_quadStab_of_quadStabLMI hP L hα hβ hLMI p hp).1⟩

/-- **Strict full-row-rank LMI for data-driven quadratic stabilization**: when
`(fromRows X_minus U_minus)ᵀ.mulVec` is injective, `IsInformativeForQuadStab` is equivalent to
existence of $P \succ 0$, $L$, and $\alpha \ge 0$ such that
`(quadStabLMIMatrix X_plus X_minus U_minus Φ P L α 0).PosDef`. -/
theorem isInformativeForQuadStab_fullRank_iff [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Fintype T]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hRank : Function.Injective (fromRows X_minus U_minus)ᵀ.mulVec)
    (hSlater : ∃ Z₀ : Matrix (n ⊕ m) n ℝ,
      Z₀ ∈ strictQmiSet (qmiDataMatrix X_plus X_minus U_minus Φ)) :
    IsInformativeForQuadStab X_plus X_minus U_minus Φ ↔
      ∃ (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ),
        P.PosDef ∧ 0 ≤ α ∧
        (quadStabLMIMatrix X_plus X_minus U_minus Φ P L α 0).PosDef := by
  obtain ⟨_, hComp⟩ := neg_toBlocks₂₂_posDef_of_injective_transpose X_plus X_minus U_minus
    hΦ hΦ₂₂ hRank
  refine ⟨fun ⟨P, K, hP, hstab⟩ ↦ ?_, fun ⟨P, L, α, hP, hα, hLMI⟩ ↦ ?_⟩
  · let M := quadStabQmiMatrix P K
    let N := qmiDataMatrix X_plus X_minus U_minus Φ
    have hM_symm : M.IsSymm := isSymm_quadStabQmiMatrix hP K
    have himp : ∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef := by
      refine (forall_mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ
        (fun Z ↦ (qmiEval M Z).PosDef)).mp fun p hp ↦ ?_
      rw [show qmiEval M (fromRows p.1ᵀ p.2ᵀ) = P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ from
        qmiEval_quadStabQmiMatrix P K p.1 p.2]
      exact hstab p hp
    obtain ⟨α, hα, hpd⟩ :=
      (strictMatrixSLemma_isCompact_iff hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ)
        hComp hSlater).mp himp
    let L : Matrix m n ℝ := K * P
    have hLPinv : L * P⁻¹ = K := by
      dsimp [L]
      rw [Matrix.mul_assoc, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit),
        Matrix.mul_one]
    refine ⟨P, L, α, hP, hα, ?_⟩
    rw [quadStabLMIMatrix_def]
    refine (posDef_fromBlocks_iff_of_posDef₂₂ _ _ hP).mpr ?_
    rw [schur_quadStabLMIMatrix_eq X_plus X_minus U_minus Φ hP L α 0, hLPinv]
    simpa only [zero_smul, fromBlocks_zero, sub_zero] using hpd
  · refine ⟨P, L * P⁻¹, hP, fun p hp ↦ ?_⟩
    have hschur := (posDef_fromBlocks_iff_of_posDef₂₂ _ _ hP).mp hLMI
    rw [schur_quadStabLMIMatrix_eq X_plus X_minus U_minus Φ hP L α 0] at hschur
    simp only [zero_smul, fromBlocks_zero, sub_zero] at hschur
    have hZ := (mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ p.1 p.2).mp hp
    have hM_symm : (quadStabQmiMatrix P (L * P⁻¹)).IsSymm := isSymm_quadStabQmiMatrix hP (L * P⁻¹)
    have hpd := (strictMatrixSLemma_isCompact_iff hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ)
      hComp hSlater).mpr ⟨α, hα, hschur⟩ (fromRows p.1ᵀ p.2ᵀ) hZ
    rwa [qmiEval_quadStabQmiMatrix] at hpd

/-- **Necessary subspace inclusion for data-driven quadratic stabilization**: if $\Sigma$ is
nonempty, $\Phi = \Phi^\top$, $-\Phi_{22} \succ 0$, and $(P, K)$ quadratically stabilizes all
$(A, B) \in \Sigma$, then there exists $G : \mathrm{Matrix}\ T\ n\ \mathbb{R}$ such that
$\begin{bmatrix} I_n \\ K \end{bmatrix} = \begin{bmatrix} X_- \\ U_- \end{bmatrix} G$ (equivalently
$\mathrm{im}\begin{bmatrix} I_n \\ K \end{bmatrix} \subseteq
\mathrm{im}\begin{bmatrix} X_- \\ U_- \end{bmatrix}$). -/
theorem exists_factor_fromRows_of_quadStab [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hFeas : (qmiExplainingSystems X_plus X_minus U_minus Φ).Nonempty)
    {P : Matrix n n ℝ} {K : Matrix m n ℝ} (hP : P.PosDef)
    (hstab : ∀ p ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ).PosDef) :
    ∃ G : Matrix T n ℝ, fromRows (1 : Matrix n n ℝ) K = fromRows X_minus U_minus * G := by
  classical
  by_cases hne : Nonempty n
  · let M := quadStabQmiMatrix P K
    let N := qmiDataMatrix X_plus X_minus U_minus Φ
    have hM_symm : M.IsSymm := isSymm_quadStabQmiMatrix hP K
    have hM₂₂ : (-M.toBlocks₂₂).PosSemidef := by
      change (-(quadStabQmiMatrix P K).toBlocks₂₂).PosSemidef
      rw [quadStabQmiMatrix_def, toBlocks_fromBlocks₂₂, neg_neg]
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hP.posSemidef.mul_mul_conjTranspose_same (fromRows (1 : Matrix n n ℝ) K)
    obtain ⟨_, hkerD_iff, hker⟩ :=
      neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix X_plus X_minus U_minus hΦ₂₂
    obtain ⟨p₀, hp₀⟩ := hFeas
    have hFeasN : ∃ Z₀ : Matrix (n ⊕ m) n ℝ, Z₀ ∈ qmiSet N :=
      ⟨fromRows p₀.1ᵀ p₀.2ᵀ, (mem_qmiExplainingSystems_iff _ _ _ _ p₀.1 p₀.2).mp hp₀⟩
    have himp : ∀ Z ∈ qmiSet N, (qmiEval M Z).PosDef := by
      refine (forall_mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ
        (fun Z ↦ (qmiEval M Z).PosDef)).mp fun p hp ↦ ?_
      rw [show qmiEval M (fromRows p.1ᵀ p.2ᵀ) = P - (p.1 + p.2 * K) * P * (p.1 + p.2 * K)ᵀ from
        qmiEval_quadStabQmiMatrix P K p.1 p.2]
      exact hstab p hp
    let D : Matrix (n ⊕ m) T ℝ := fromRows X_minus U_minus
    let F : Matrix (n ⊕ m) n ℝ := fromRows (1 : Matrix n n ℝ) K
    have hker_inc : ∀ v : n ⊕ m → ℝ, Dᵀ *ᵥ v = 0 → Fᵀ *ᵥ v = 0 := by
      intro v hvD
      have hvN : N.toBlocks₂₂ *ᵥ v = 0 := (hkerD_iff v).mpr hvD
      have hMv := (@strictMatrixSLemma_ker_le n (n ⊕ m) _ _ hne _ M N
        hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ) hM₂₂ hker hFeasN himp v hvN).1
      change -(F * P * Fᵀ) *ᵥ v = 0 at hMv
      by_contra hFv
      have hpos : 0 < (Fᵀ *ᵥ v) ⬝ᵥ P *ᵥ (Fᵀ *ᵥ v) := hP.dotProduct_mulVec_pos hFv
      have hzero : (Fᵀ *ᵥ v) ⬝ᵥ P *ᵥ (Fᵀ *ᵥ v) = 0 := by
        calc (Fᵀ *ᵥ v) ⬝ᵥ P *ᵥ (Fᵀ *ᵥ v)
            = -(v ⬝ᵥ (-(F * P * Fᵀ)) *ᵥ v) := by
                conv_rhs =>
                  rw [neg_mulVec, dotProduct_neg, neg_neg, Matrix.mul_assoc, ← mulVec_mulVec,
                    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
          _ = 0 := by rw [hMv, dotProduct_zero, neg_zero]
      linarith
    let e := EuclideanSpace.equiv (n ⊕ m) ℝ
    let W : Submodule ℝ (EuclideanSpace ℝ (n ⊕ m)) :=
      LinearMap.range (e.symm.toLinearMap.comp D.mulVecLin)
    have hW_orth : W.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace W
    have hcol : ∀ j : n, ∃ ξ : T → ℝ, F *ᵥ Pi.single j 1 = D *ᵥ ξ := by
      intro j
      let y : EuclideanSpace ℝ (n ⊕ m) := e.symm (F *ᵥ Pi.single j 1)
      let p : EuclideanSpace ℝ (n ⊕ m) := W.starProjection y
      let u : EuclideanSpace ℝ (n ⊕ m) := y - p
      have hp_mem : p ∈ W := W.starProjection_apply_mem y
      obtain ⟨ξ, hξ⟩ := hp_mem
      have hep : e p = D *ᵥ ξ := by
        simpa using congrArg e hξ.symm
      have hu_orth : u ∈ Wᗮ := W.sub_starProjection_mem_orthogonal y
      have hDu_zero : Dᵀ *ᵥ (e u) = 0 := by
        have hdot : (Dᵀ *ᵥ (e u)) ⬝ᵥ (Dᵀ *ᵥ (e u)) = 0 := by
          have hw_mem : e.symm (D *ᵥ (Dᵀ *ᵥ (e u))) ∈ W := ⟨Dᵀ *ᵥ (e u), rfl⟩
          have hin : inner ℝ (e.symm (D *ᵥ (Dᵀ *ᵥ (e u)))) u = 0 :=
            (W.mem_orthogonal u).mp hu_orth _ hw_mem
          have hreal : (D *ᵥ (Dᵀ *ᵥ (e u))) ⬝ᵥ (e u) = 0 := by
            rw [PiLp.inner_apply] at hin
            simpa [dotProduct, mul_comm, e] using hin
          rwa [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm] at hreal
        exact dotProduct_self_eq_zero.mp hdot
      have hFu_zero : Fᵀ *ᵥ (e u) = 0 := hker_inc (e u) hDu_zero
      have heu_self : (e u) ⬝ᵥ (e u) = 0 := by
        have heu_eq : e u = F *ᵥ Pi.single j 1 - D *ᵥ ξ := by
          dsimp [u, y]; rw [map_sub, e.apply_symm_apply, hep]
        have htF : (F *ᵥ Pi.single j 1) ⬝ᵥ (e u) = (Pi.single j (1 : ℝ)) ⬝ᵥ (Fᵀ *ᵥ (e u)) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        have htD : (D *ᵥ ξ) ⬝ᵥ (e u) = ξ ⬝ᵥ (Dᵀ *ᵥ (e u)) := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        calc (e u) ⬝ᵥ (e u)
            = (F *ᵥ Pi.single j 1 - D *ᵥ ξ) ⬝ᵥ (e u) := by rw [← heu_eq]
          _ = (Pi.single j (1 : ℝ)) ⬝ᵥ (Fᵀ *ᵥ (e u)) - ξ ⬝ᵥ (Dᵀ *ᵥ (e u)) := by
                rw [sub_dotProduct, htF, htD]
          _ = 0 := by rw [hFu_zero, hDu_zero, dotProduct_zero, dotProduct_zero, sub_self]
      have heu0 : e u = 0 := dotProduct_self_eq_zero.mp heu_self
      refine ⟨ξ, ?_⟩
      have heu_eq : F *ᵥ Pi.single j 1 - D *ᵥ ξ = 0 := by
        rw [← hep, ← e.apply_symm_apply (F *ᵥ Pi.single j 1), ← map_sub]
        exact heu0
      exact sub_eq_zero.mp heu_eq
    choose ξ hξ using hcol
    let G : Matrix T n ℝ := Matrix.of fun t j ↦ ξ j t
    refine ⟨G, ?_⟩
    ext r j
    have hj := congrFun (hξ j) r
    rw [Matrix.mul_apply]
    simpa [F, D, G, mulVec, dotProduct, Pi.single_apply] using hj
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨0, Subsingleton.elim _ _⟩

end QuadraticStabilization

end PaperLib.Optimization.MatrixSLemma
