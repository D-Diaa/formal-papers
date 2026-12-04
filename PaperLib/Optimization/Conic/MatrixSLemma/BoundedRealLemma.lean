module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.Conic.MatrixSLemma.QuadraticMatrixForm

/-!
# Discrete-Time $\mathcal{H}_2$ and $\mathcal{H}_\infty$ Norms and Bounded Real Lemmas

This module develops the time-domain impulse-response $\mathcal{H}_2$ norm and unit-circle
transfer-operator $\mathcal{H}_\infty$ norm for discrete-time linear time-invariant systems
$(A, B, C)$, together with their Lyapunov and Bounded Real Lemma matrix inequality
characterizations used in data-driven $\mathcal{H}_2$ and $\mathcal{H}_\infty$ control synthesis.

## Main definitions

* `PaperLib.Optimization.MatrixSLemma.frobNormSq`,
  `PaperLib.Optimization.MatrixSLemma.discreteH2NormSq`,
  `PaperLib.Optimization.MatrixSLemma.discreteH2Norm`: squared Frobenius norm
  $\mathrm{tr}(M^\top M)$ and infinite impulse-response $\ell_2$ energy
  $\|G\|_{\mathcal{H}_2} = \bigl(\sum_{t=0}^\infty \|C A^t B\|_F^2\bigr)^{1/2}$.
* `PaperLib.Optimization.MatrixSLemma.discreteTransferMatrix`,
  `PaperLib.Optimization.MatrixSLemma.discreteTransferOp`,
  `PaperLib.Optimization.MatrixSLemma.discreteHInftyNorm`: complex transfer matrix
  $G(z) = C(z I - A)^{-1} B$, induced continuous $\mathbb{C}$-linear Euclidean operator, and
  unit-circle supremum $\sup_{|z| = 1} \|G(z)\|_2$.
* `PaperLib.Optimization.MatrixSLemma.brlMatrix`: block dissipation matrix for the discrete-time
  Bounded Real Lemma.

## Main results

* `PaperLib.Optimization.MatrixSLemma.IsSchurStable.discreteH2NormSq_eq_trace_steinSeries`,
  `PaperLib.Optimization.MatrixSLemma.isSchurStable_and_discreteH2Norm_lt_iff`,
  `PaperLib.Optimization.MatrixSLemma.isSchurStable_and_discreteH2Norm_one_lt_iff`: exact
  equivalence between Schur stability with $\|G\|_{\mathcal{H}_2} < \gamma$ ($\gamma > 0$) and
  existence of $P \succ 0$ satisfying $P - A^\top P A - C^\top C \succ 0$ and
  $\mathrm{tr}(B^\top P B) < \gamma^2$.
* `PaperLib.Optimization.MatrixSLemma.discreteHInftyNorm_transpose`: transpose invariance
  $\|G^\top\|_{\mathcal{H}_\infty} = \|G\|_{\mathcal{H}_\infty}$.
* Block dissipation, primal Riccati, and dual transposed Bounded Real Lemmas:
  `PaperLib.Optimization.MatrixSLemma.isSchurStable_and_discreteHInftyNorm_lt_of_brlMatrix_posDef`,
  `PaperLib.Optimization.MatrixSLemma.posDef_brlMatrix_iff_primalBRL`,
  `PaperLib.Optimization.MatrixSLemma.isSchurStable_and_discreteHInftyNorm_lt_of_primalBRL`, and
  `PaperLib.Optimization.MatrixSLemma.isSchurStable_and_discreteHInftyNorm_lt_of_dualTransposedBRL`
  (the dual case via the identity $Z = Y D^{-1} Y = (Y + R) + R D^{-1} R$).

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, doi:10.1137/1.9781611970777.
* T. Kailath, *Linear Systems*, Prentice-Hall, 1980.
-/

public section

open Filter Set Matrix
open scoped Topology Matrix

namespace PaperLib.Optimization.MatrixSLemma

/-! ### Frobenius Norm Squared and Discrete-Time $\mathcal{H}_2$ Norm -/

section DiscreteH2

variable {m n q p : Type*}

private lemma posSemidef_transpose_mul_self_real [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma isSymm_of_posDef_real {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.isHermitian.eq

private lemma isSymm_of_posSemidef_real {P : Matrix n n ℝ} (hP : P.PosSemidef) : P.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.isHermitian.eq

/-- Squared Frobenius norm $\mathrm{tr}(M^\top M) = \sum_{i, j} M_{ij}^2$ of a real rectangular
matrix. -/
def frobNormSq [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.frobNormSq`. -/
theorem frobNormSq_def [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by rfl

/-- `frobNormSq` of the zero matrix is zero. -/
@[simp]
theorem frobNormSq_zero [Fintype m] [Fintype n] :
    frobNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobNormSq_def]

/-- Entrywise sum-of-squares formula for `PaperLib.Optimization.MatrixSLemma.frobNormSq`. -/
theorem frobNormSq_eq_sum [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobNormSq_def, trace]
  simp only [diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

/-- Nonnegativity of `PaperLib.Optimization.MatrixSLemma.frobNormSq`. -/
theorem frobNormSq_nonneg [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNormSq M := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared discrete-time $\mathcal{H}_2$ norm $\sum_{t=0}^\infty \|C A^t B\|_F^2$ of the
state-space realization $(A, B, C)$. -/
noncomputable def discreteH2NormSq [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) : ℝ :=
  ∑' t : ℕ, frobNormSq (C * A ^ t * B)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.discreteH2NormSq`. -/
theorem discreteH2NormSq_def [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    discreteH2NormSq A B C = ∑' t : ℕ, frobNormSq (C * A ^ t * B) := by rfl

/-- Discrete-time $\mathcal{H}_2$ norm $\bigl(\sum_{t=0}^\infty \|C A^t B\|_F^2\bigr)^{1/2}$ of the
state-space realization $(A, B, C)$. -/
noncomputable def discreteH2Norm [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) : ℝ :=
  Real.sqrt (discreteH2NormSq A B C)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.discreteH2Norm`. -/
theorem discreteH2Norm_def [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    discreteH2Norm A B C = Real.sqrt (discreteH2NormSq A B C) := by rfl

/-- Nonnegativity of `PaperLib.Optimization.MatrixSLemma.discreteH2NormSq`. -/
theorem discreteH2NormSq_nonneg [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    0 ≤ discreteH2NormSq A B C :=
  tsum_nonneg fun t ↦ frobNormSq_nonneg (C * A ^ t * B)

/-- Nonnegativity of `PaperLib.Optimization.MatrixSLemma.discreteH2Norm`. -/
theorem discreteH2Norm_nonneg [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    0 ≤ discreteH2Norm A B C :=
  Real.sqrt_nonneg _

private lemma frobNormSq_impulse_eq_trace [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (t : ℕ) :
    frobNormSq (C * A ^ t * B) = (Bᵀ * ((Aᵀ ^ t) * (Cᵀ * C) * (A ^ t)) * B).trace := by
  rw [frobNormSq_def]
  congr 1
  rw [transpose_mul, transpose_mul, transpose_pow]
  simp only [Matrix.mul_assoc]

/-- For a Schur-stable matrix `A`, the impulse-response energy series
`t ↦ frobNormSq (C * A ^ t * B)` converges to `(Bᵀ * steinSeries A (Cᵀ * C) * B).trace`. -/
theorem IsSchurStable.hasSum_frobNormSq_impulse [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    HasSum (fun t : ℕ ↦ frobNormSq (C * A ^ t * B))
      ((Bᵀ * steinSeries A (Cᵀ * C) * B).trace) := by
  let φ : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (Bᵀ * M * B).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul, trace_add]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, trace_smul] }
  have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  exact ((hA.hasSum_steinSeries (Cᵀ * C)).map φ hcont).congr_fun fun t ↦
    frobNormSq_impulse_eq_trace A B C t

/-- Summability of the impulse-response energy series for Schur-stable `A`. -/
theorem IsSchurStable.summable_frobNormSq_impulse [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype p] {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    Summable (fun t : ℕ ↦ frobNormSq (C * A ^ t * B)) :=
  (IsSchurStable.hasSum_frobNormSq_impulse hA B C).summable

/-- Observability-Gramian trace formula for `discreteH2NormSq` under Schur stability. -/
theorem IsSchurStable.discreteH2NormSq_eq_trace_steinSeries [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    discreteH2NormSq A B C = (Bᵀ * steinSeries A (Cᵀ * C) * B).trace :=
  (IsSchurStable.hasSum_frobNormSq_impulse hA B C).tsum_eq

/-- **Discrete-time $\mathcal{H}_2$ Lyapunov characterization**: for $\gamma > 0$, the matrix $A$ is
Schur stable and $\|G\|_{\mathcal{H}_2} < \gamma$ if and only if there exists $P \succ 0$ such that
$P - A^\top P A - C^\top C \succ 0$ and $\mathrm{tr}(B^\top P B) < \gamma^2$. -/
theorem isSchurStable_and_discreteH2Norm_lt_iff [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (A.IsSchurStable ∧ discreteH2Norm A B C < γ) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧
        (P - Aᵀ * P * A - Cᵀ * C).PosDef ∧ (Bᵀ * P * B).trace < γ ^ 2 := by
  refine ⟨fun ⟨hA, hlt⟩ ↦ ?_, fun ⟨P, hP, hLyap, htr⟩ ↦ ?_⟩
  · have hsq_lt : discreteH2NormSq A B C < γ ^ 2 := (Real.sqrt_lt' hγ).mp hlt
    let P₀ : Matrix n n ℝ := steinSeries A (Cᵀ * C)
    let S : Matrix n n ℝ := steinSeries A 1
    have hP₀_psd : P₀.PosSemidef :=
      hA.posSemidef_steinSeries (posSemidef_transpose_mul_self_real C)
    have hS_pd : S.PosDef := hA.posDef_steinSeries PosDef.one
    have htr₀ : (Bᵀ * P₀ * B).trace = discreteH2NormSq A B C :=
      (IsSchurStable.discreteH2NormSq_eq_trace_steinSeries hA B C).symm
    let D : ℝ := |(Bᵀ * S * B).trace| + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let ε : ℝ := (γ ^ 2 - discreteH2NormSq A B C) / (2 * D)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hsq_lt) (by positivity)
    refine ⟨ε • S + P₀, (hS_pd.smul hε_pos).add_posSemidef hP₀_psd, ?_, ?_⟩
    · have hstein : (ε • S + P₀) - Aᵀ * (ε • S + P₀) * A - Cᵀ * C = ε • 1 := by
        have h1 : steinLinearMap A (ε • S + P₀) = ε • 1 + Cᵀ * C := by
          rw [map_add, map_smul, hA.steinLinearMap_steinSeries 1,
            hA.steinLinearMap_steinSeries (Cᵀ * C)]
        rw [steinLinearMap_apply] at h1
        calc (ε • S + P₀) - Aᵀ * (ε • S + P₀) * A - Cᵀ * C
            = (ε • 1 + Cᵀ * C) - Cᵀ * C := by rw [← h1]
          _ = ε • 1 := add_sub_cancel_right _ _
      rw [hstein]
      exact PosDef.one.smul hε_pos
    · have hexp : (Bᵀ * (ε • S + P₀) * B).trace =
          ε * (Bᵀ * S * B).trace + discreteH2NormSq A B C := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
          trace_smul, smul_eq_mul, htr₀]
      rw [hexp]
      have hle_D : (Bᵀ * S * B).trace ≤ D := by
        dsimp [D]
        linarith [le_abs_self (Bᵀ * S * B).trace]
      have hmul_le : ε * (Bᵀ * S * B).trace ≤ (γ ^ 2 - discreteH2NormSq A B C) / 2 := by
        calc ε * (Bᵀ * S * B).trace
            ≤ ε * D := mul_le_mul_of_nonneg_left hle_D hε_pos.le
          _ = (γ ^ 2 - discreteH2NormSq A B C) / 2 := by
              dsimp [ε]
              field_simp [hD_pos.ne']
      linarith
  · let Q : Matrix n n ℝ := steinLinearMap A P
    have hQ_sub : Q - Cᵀ * C = P - Aᵀ * P * A - Cᵀ * C := rfl
    have hQ_pd : Q.PosDef := by
      have heq : Q = (P - Aᵀ * P * A - Cᵀ * C) + Cᵀ * C := by
        dsimp [Q]; abel
      rw [heq]
      exact hLyap.add_posSemidef (posSemidef_transpose_mul_self_real C)
    have hA : A.IsSchurStable :=
      isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, Q, hP, hQ_pd, rfl⟩
    refine ⟨hA, (Real.sqrt_lt' hγ).mpr ?_⟩
    rw [IsSchurStable.discreteH2NormSq_eq_trace_steinSeries hA B C]
    have hP_eq : P = steinSeries A Q := hA.eq_steinSeries_of_steinLinearMap_eq rfl
    have hdiff_eq : P - steinSeries A (Cᵀ * C) = steinSeries A (Q - Cᵀ * C) := by
      rw [hP_eq, ← hA.steinLinearEquiv_symm_apply Q, ← hA.steinLinearEquiv_symm_apply (Cᵀ * C),
        ← map_sub, hA.steinLinearEquiv_symm_apply]
    have hdiff_psd : (P - steinSeries A (Cᵀ * C)).PosSemidef := by
      rw [hdiff_eq, hQ_sub]
      exact hA.posSemidef_steinSeries hLyap.posSemidef
    have hB_psd : (Bᵀ * (P - steinSeries A (Cᵀ * C)) * B).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hdiff_psd.mul_mul_conjTranspose_same Bᵀ
    have htr_diff : 0 ≤ (Bᵀ * (P - steinSeries A (Cᵀ * C)) * B).trace := hB_psd.trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub] at htr_diff
    linarith

/-- Specialization of `isSchurStable_and_discreteH2Norm_lt_iff` to unit disturbance input matrix
$B = I_n$. -/
theorem isSchurStable_and_discreteH2Norm_one_lt_iff [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (A.IsSchurStable ∧ discreteH2Norm A (1 : Matrix n n ℝ) C < γ) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧
        (P - Aᵀ * P * A - Cᵀ * C).PosDef ∧ P.trace < γ ^ 2 := by
  simpa [transpose_one, Matrix.one_mul, Matrix.mul_one] using
    isSchurStable_and_discreteH2Norm_lt_iff A (1 : Matrix n n ℝ) C hγ

end DiscreteH2

/-! ### Discrete-Time $\mathcal{H}_\infty$ Norm and Bounded Real Lemmas -/

section DiscreteHInfty

variable {n q p : Type*}

/-- Complex discrete-time transfer matrix $G(z) = C(z I - A)^{-1} B$ evaluated at
$z \in \mathbb{C}$. -/
noncomputable def discreteTransferMatrix [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (z : ℂ) : Matrix p q ℂ :=
  (C.map Complex.ofRealHom) * (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *
    (B.map Complex.ofRealHom)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.discreteTransferMatrix`. -/
theorem discreteTransferMatrix_def [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    discreteTransferMatrix A B C z =
      (C.map Complex.ofRealHom) * (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *
        (B.map Complex.ofRealHom) := by rfl

/-- Continuous $\mathbb{C}$-linear Euclidean input-output operator induced by
`discreteTransferMatrix A B C z`. -/
noncomputable def discreteTransferOp [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    EuclideanSpace ℂ q →L[ℂ] EuclideanSpace ℂ p :=
  LinearMap.toContinuousLinearMap (discreteTransferMatrix A B C z).toEuclideanLin

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.discreteTransferOp`. -/
theorem discreteTransferOp_def [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    discreteTransferOp A B C z =
      LinearMap.toContinuousLinearMap (discreteTransferMatrix A B C z).toEuclideanLin := by rfl

/-- Discrete-time $\mathcal{H}_\infty$ norm $\sup_{|z| = 1} \|C(z I - A)^{-1} B\|_2$ on the complex
unit circle `Metric.sphere (0 : ℂ) 1`. -/
noncomputable def discreteHInftyNorm [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖discreteTransferOp A B C z‖) '' Metric.sphere (0 : ℂ) 1)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.discreteHInftyNorm`. -/
theorem discreteHInftyNorm_def [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    discreteHInftyNorm A B C =
      sSup ((fun z : ℂ ↦ ‖discreteTransferOp A B C z‖) '' Metric.sphere (0 : ℂ) 1) := by rfl

/-- `discreteTransferMatrix` with zero input matrix is zero. -/
@[simp]
theorem discreteTransferMatrix_zero_input [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    discreteTransferMatrix A (0 : Matrix n q ℝ) C z = 0 := by
  simp [discreteTransferMatrix_def]

private lemma discreteTransferMatrix_transpose_star [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    discreteTransferMatrix Aᵀ Cᵀ Bᵀ (star z) = (discreteTransferMatrix A B C z)ᴴ := by
  have hAt : Aᵀ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by ext i j; simp
  have hBt : Bᵀ.map Complex.ofRealHom = (B.map Complex.ofRealHom)ᴴ := by ext i j; simp
  have hCt : Cᵀ.map Complex.ofRealHom = (C.map Complex.ofRealHom)ᴴ := by ext i j; simp
  have hsub : star z • (1 : Matrix n n ℂ) - Aᵀ.map Complex.ofRealHom =
      (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)ᴴ := by
    rw [hAt, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
  rw [discreteTransferMatrix_def, discreteTransferMatrix_def, hBt, hCt, hsub,
    ← conjTranspose_nonsing_inv]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

section NormHelpers

open scoped Matrix.Norms.L2Operator

private lemma norm_discreteTransferOp_transpose_star [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (z : ℂ) :
    ‖discreteTransferOp Aᵀ Cᵀ Bᵀ (star z)‖ = ‖discreteTransferOp A B C z‖ := by
  change ‖discreteTransferMatrix Aᵀ Cᵀ Bᵀ (star z)‖ = ‖discreteTransferMatrix A B C z‖
  rw [discreteTransferMatrix_transpose_star, l2_opNorm_conjTranspose]

end NormHelpers

/-- Transpose invariance of the discrete-time $\mathcal{H}_\infty$ norm:
$\|B^\top (z I - A^\top)^{-1} C^\top\|_{\mathcal{H}_\infty} =
\|C(z I - A)^{-1} B\|_{\mathcal{H}_\infty}$. -/
theorem discreteHInftyNorm_transpose [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) :
    discreteHInftyNorm Aᵀ Cᵀ Bᵀ = discreteHInftyNorm A B C := by
  rw [discreteHInftyNorm_def, discreteHInftyNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨star z, by simpa using hz, ?_⟩
    simpa [star_star] using (norm_discreteTransferOp_transpose_star A B C (star z)).symm
  · rintro ⟨z, hz, rfl⟩
    exact ⟨star z, by simpa using hz, norm_discreteTransferOp_transpose_star A B C z⟩

/-- Scaling the output matrix $C$ by $c \ge 0$ scales `discreteTransferOp` in operator norm by
$c$. -/
private lemma norm_discreteTransferOp_smul_output [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖discreteTransferOp A B (c • C) z‖ = c * ‖discreteTransferOp A B C z‖ := by
  have hC_map : (c • C).map Complex.ofRealHom = (c : ℂ) • (C.map Complex.ofRealHom) := by
    ext i j; simp
  have hmat : discreteTransferMatrix A B (c • C) z =
      (c : ℂ) • discreteTransferMatrix A B C z := by
    rw [discreteTransferMatrix_def, discreteTransferMatrix_def, hC_map, Matrix.smul_mul,
      Matrix.smul_mul]
  have hop : discreteTransferOp A B (c • C) z = (c : ℂ) • discreteTransferOp A B C z := by
    ext u i
    change ((discreteTransferMatrix A B (c • C) z) *ᵥ u.ofLp) i =
      (c : ℂ) * ((discreteTransferMatrix A B C z) *ᵥ u.ofLp) i
    rw [hmat, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hop, norm_smul, Complex.norm_of_nonneg hc]

private lemma discreteHInftyNorm_lt_of_forall_sphere_le [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {η γ : ℝ}
    (hηγ : η < γ)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖discreteTransferOp A B C z‖ ≤ η) :
    discreteHInftyNorm A B C < γ := by
  rw [discreteHInftyNorm_def]
  have hne : ((fun z : ℂ ↦ ‖discreteTransferOp A B C z‖) '' Metric.sphere (0 : ℂ) 1).Nonempty :=
    ⟨_, 1, by simp, rfl⟩
  refine lt_of_le_of_lt (csSup_le hne ?_) hηγ
  rintro _ ⟨z, hz, rfl⟩
  exact hbound z hz

/-- Block dissipation matrix
$\begin{bmatrix} P - A^\top P A - C^\top C & -A^\top P B \\
-B^\top P A & \gamma^2 I_q - B^\top P B \end{bmatrix}$
appearing in the discrete-time Bounded Real Lemma. -/
def brlMatrix [Fintype n] [DecidableEq q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ) :
    Matrix (n ⊕ q) (n ⊕ q) ℝ :=
  fromBlocks (P - Aᵀ * P * A - Cᵀ * C) (-Aᵀ * P * B) (-Bᵀ * P * A) (γ ^ 2 • 1 - Bᵀ * P * B)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.brlMatrix`. -/
theorem brlMatrix_def [Fintype n] [DecidableEq q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (P : Matrix n n ℝ) (γ : ℝ) :
    brlMatrix A B C P γ =
      fromBlocks (P - Aᵀ * P * A - Cᵀ * C) (-Aᵀ * P * B) (-Bᵀ * P * A)
        (γ ^ 2 • 1 - Bᵀ * P * B) := by rfl

private lemma brlMatrix_quadForm_eq [Fintype n] [Fintype q] [DecidableEq q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) (γ : ℝ) (x : n → ℝ) (w : q → ℝ) :
    Sum.elim x w ⬝ᵥ brlMatrix A B C P γ *ᵥ Sum.elim x w =
      x ⬝ᵥ P *ᵥ x - (A *ᵥ x + B *ᵥ w) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ w) -
        (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + γ ^ 2 * (w ⬝ᵥ w) := by
  rw [brlMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]
  have h1 : x ⬝ᵥ (Aᵀ * P * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ P *ᵥ (A *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : x ⬝ᵥ (Cᵀ * C) *ᵥ x = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h3 : x ⬝ᵥ (-Aᵀ * P * B) *ᵥ w = -((A *ᵥ x) ⬝ᵥ P *ᵥ (B *ᵥ w)) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, neg_mulVec, dotProduct_neg, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h4 : w ⬝ᵥ (-Bᵀ * P * A) *ᵥ x = -((B *ᵥ w) ⬝ᵥ P *ᵥ (A *ᵥ x)) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, neg_mulVec, dotProduct_neg, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h5 : w ⬝ᵥ (Bᵀ * P * B) *ᵥ w = (B *ᵥ w) ⬝ᵥ P *ᵥ (B *ᵥ w) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsym : (B *ᵥ w) ⬝ᵥ P *ᵥ (A *ᵥ x) = (A *ᵥ x) ⬝ᵥ P *ᵥ (B *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_add, dotProduct_sub, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [h1, h2, h3, h4, h5, hsym]
  ring

private lemma unit_circle_symm_quadForm_eq [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    {zr zi : ℝ} (hz : zr ^ 2 + zi ^ 2 = 1) (xr xi : n → ℝ) :
    (zr • xr - zi • xi) ⬝ᵥ P *ᵥ (zr • xr - zi • xi) +
      (zr • xi + zi • xr) ⬝ᵥ P *ᵥ (zr • xi + zi • xr) =
      xr ⬝ᵥ P *ᵥ xr + xi ⬝ᵥ P *ᵥ xi := by
  have hsym : xi ⬝ᵥ P *ᵥ xr = xr ⬝ᵥ P *ᵥ xi := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hsym]
  linear_combination (xr ⬝ᵥ P *ᵥ xr + xi ⬝ᵥ P *ᵥ xi) * hz

private lemma isUnit_smul_one_sub_of_isSchurStable [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    IsUnit (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) := by
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  have hz_norm : ‖z‖ = 1 := by simpa using hz
  have hz_not_mem : z ∉ spectrum ℂ Aℂ := fun hmem ↦ by
    have hlt := (isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) z hmem
    linarith
  have hunit := spectrum.notMem_iff.mp hz_not_mem
  rwa [Algebra.algebraMap_eq_smul_one] at hunit

private lemma exists_dissipation_gap_of_brlMatrix_posDef [Fintype n] [Fintype q] [DecidableEq q]
    [Nonempty q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hBRL : (brlMatrix A B C P γ).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ δ < γ ^ 2 ∧ ∀ (x : n → ℝ) (w : q → ℝ),
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + (A *ᵥ x + B *ᵥ w) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ w) - x ⬝ᵥ P *ᵥ x ≤
        (γ ^ 2 - δ) * (w ⬝ᵥ w) := by
  classical
  have hP_symm : P.IsSymm := isSymm_of_posDef_real hP
  let e := EuclideanSpace.equiv (n ⊕ q) ℝ
  let S : Set (EuclideanSpace ℝ (n ⊕ q)) := Metric.sphere 0 1
  let j₀ : q := Classical.arbitrary q
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single (Sum.inr j₀) 1, by simp [S]⟩
  let φ : EuclideanSpace ℝ (n ⊕ q) → ℝ := fun u ↦ (e u) ⬝ᵥ brlMatrix A B C P γ *ᵥ (e u)
  have hφ_cont : Continuous φ :=
    e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
  obtain ⟨u₀, hu₀_S, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (n ⊕ q)) 1).exists_isMinOn hS_ne hφ_cont.continuousOn
  have hm₀_pos : 0 < φ u₀ := by
    refine hBRL.dotProduct_mulVec_pos fun h0 ↦ ?_
    have hn : ‖u₀‖ = 1 := by simpa [S] using hu₀_S
    have hu₀_zero : u₀ = 0 := e.injective (by simpa using h0)
    simp [hu₀_zero] at hn
  let δ : ℝ := min (φ u₀ / 2) (γ ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hm₀_pos) (half_pos (sq_pos_of_pos hγ))
  have hδ_lt : δ < γ ^ 2 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sq_pos_of_pos hγ))
  have hδ_le_m₀ : δ ≤ φ u₀ :=
    le_trans (min_le_left _ _) (le_of_lt (half_lt_self hm₀_pos))
  refine ⟨δ, hδ_pos, hδ_lt, fun x w ↦ ?_⟩
  let v : n ⊕ q → ℝ := Sum.elim x w
  have hv_lb : δ * (w ⬝ᵥ w) ≤ v ⬝ᵥ brlMatrix A B C P γ *ᵥ v := by
    by_cases hv : v = 0
    · have hw0 : w = 0 := by ext j; exact congrFun hv (Sum.inr j)
      simp [hv, hw0]
    · let vE : EuclideanSpace ℝ (n ⊕ q) := e.symm v
      have hv_norm : 0 < ‖vE‖ := norm_pos_iff.mpr fun h0 ↦
        hv (by simpa [vE] using congrArg e h0)
      have hv_sq : ‖vE‖ ^ 2 = x ⬝ᵥ x + w ⬝ᵥ w := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [show (∑ k : n ⊕ q, ‖vE k‖ ^ 2) = ∑ k : n ⊕ q, v k ^ 2 by simp [vE, e]]
        rw [Fintype.sum_sum_type]
        simp [v, dotProduct, sq]
      let u : EuclideanSpace ℝ (n ⊕ q) := ‖vE‖⁻¹ • vE
      have hu_eq : e u = ‖vE‖⁻¹ • v := by
        dsimp [u, vE]
        rw [map_smul, e.apply_symm_apply]
      have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hv_norm.ne']
      have hmin : φ u₀ ≤ φ u := isMinOn_iff.mp hu₀_min u huS
      have hscale : φ u = (‖vE‖ ^ 2)⁻¹ * (v ⬝ᵥ brlMatrix A B C P γ *ᵥ v) := by
        dsimp [φ]
        rw [hu_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale] at hmin
      have hsq_pos : 0 < ‖vE‖ ^ 2 := sq_pos_of_pos hv_norm
      have hmul : φ u₀ * (x ⬝ᵥ x + w ⬝ᵥ w) ≤ v ⬝ᵥ brlMatrix A B C P γ *ᵥ v := by
        rw [← hv_sq]
        exact (le_inv_mul_iff₀' hsq_pos).mp hmin
      have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith [hww_nn]
  have hquad := brlMatrix_quadForm_eq A B C hP_symm γ x w
  dsimp [v] at hv_lb
  linarith

private lemma exists_sphere_bound_of_brlMatrix_posDef [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hBRL : (brlMatrix A B C P γ).PosDef) :
    A.IsSchurStable ∧ ∃ η : ℝ, 0 ≤ η ∧ η < γ ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖discreteTransferOp A B C z‖ ≤ η := by
  have hP_symm : P.IsSymm := isSymm_of_posDef_real hP
  have hLyap : (P - Aᵀ * P * A - Cᵀ * C).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    have hsym : (P - Aᵀ * P * A - Cᵀ * C).IsSymm := by
      have h1 : (Aᵀ * P * A).IsSymm := by
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
      exact (hP_symm.sub h1).sub (isSymm_of_posSemidef_real (posSemidef_transpose_mul_self_real C))
    refine ⟨by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial], fun x hx ↦ ?_⟩
    have hstar : star x = x := rfl
    rw [hstar]
    have hne : Sum.elim x (0 : q → ℝ) ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 (Sum.inl i))
    have hpos := hBRL.dotProduct_mulVec_pos hne
    simpa [brlMatrix_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim] using hpos
  have hQ_pd : (steinLinearMap A P).PosDef := by
    have heq : steinLinearMap A P = (P - Aᵀ * P * A - Cᵀ * C) + Cᵀ * C := by
      rw [steinLinearMap_apply]; abel
    rw [heq]
    exact hLyap.add_posSemidef (posSemidef_transpose_mul_self_real C)
  have hA : A.IsSchurStable :=
    isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, steinLinearMap A P, hP, hQ_pd, rfl⟩
  refine ⟨hA, ?_⟩
  by_cases hq : Nonempty q
  · obtain ⟨δ, hδ_pos, hδ_lt, hgap⟩ :=
      @exists_dissipation_gap_of_brlMatrix_posDef n q p _ _ _ hq _ A B C P hP γ hγ hBRL
    let η : ℝ := Real.sqrt (γ ^ 2 - δ)
    have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
    have hη_lt : η < γ := (Real.sqrt_lt' hγ).mpr (by linarith)
    refine ⟨η, hη_nn, hη_lt, fun z hz ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hη_nn fun w ↦ ?_
    let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
    let Bℂ : Matrix n q ℂ := B.map Complex.ofRealHom
    let Cℂ : Matrix p n ℂ := C.map Complex.ofRealHom
    let Mz : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - Aℂ
    have hMz_det : IsUnit Mz.det :=
      (isUnit_iff_isUnit_det Mz).mp (isUnit_smul_one_sub_of_isSchurStable hA hz)
    let x : n → ℂ := Mz⁻¹ *ᵥ (Bℂ *ᵥ w.ofLp)
    have hMz_x : Mz *ᵥ x = Bℂ *ᵥ w.ofLp := by
      dsimp [x]
      rw [mulVec_mulVec, mul_nonsing_inv Mz hMz_det, one_mulVec]
    have hstate : Aℂ *ᵥ x + Bℂ *ᵥ w.ofLp = z • x := by
      dsimp [Mz] at hMz_x
      rw [sub_mulVec, smul_mulVec, one_mulVec] at hMz_x
      ext i
      have hi := congrFun hMz_x i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢
      linear_combination -hi
    have hout : (discreteTransferOp A B C z w).ofLp = Cℂ *ᵥ x := by
      change discreteTransferMatrix A B C z *ᵥ w.ofLp = Cℂ *ᵥ x
      rw [discreteTransferMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    let xr : n → ℝ := fun i ↦ (x i).re
    let xi : n → ℝ := fun i ↦ (x i).im
    let wr : q → ℝ := fun j ↦ (w.ofLp j).re
    let wi : q → ℝ := fun j ↦ (w.ofLp j).im
    have hstate_re : A *ᵥ xr + B *ᵥ wr = z.re • xr - z.im • xi := by
      ext i
      have hi := congrArg Complex.re (congrFun hstate i)
      simpa [Aℂ, Bℂ, xr, xi, wr, wi, mulVec, dotProduct, Complex.re_sum] using hi
    have hstate_im : A *ᵥ xi + B *ᵥ wi = z.re • xi + z.im • xr := by
      ext i
      have hi := congrArg Complex.im (congrFun hstate i)
      simpa [Aℂ, Bℂ, xr, xi, wr, wi, mulVec, dotProduct, Complex.im_sum, add_comm] using hi
    have hout_norm : ‖discreteTransferOp A B C z w‖ ^ 2 =
        (C *ᵥ xr) ⬝ᵥ (C *ᵥ xr) + (C *ᵥ xi) ⬝ᵥ (C *ᵥ xi) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : (discreteTransferOp A B C z w).ofLp a = (Cℂ *ᵥ x) a := congrFun hout a
      have hre : ((Cℂ *ᵥ x) a).re = (C *ᵥ xr) a := by
        simp [Cℂ, xr, mulVec, dotProduct, Complex.re_sum]
      have him : ((Cℂ *ᵥ x) a).im = (C *ᵥ xi) a := by
        simp [Cℂ, xi, mulVec, dotProduct, Complex.im_sum]
      rw [show ‖(discreteTransferOp A B C z w) a‖ ^ 2 =
          ‖(discreteTransferOp A B C z w).ofLp a‖ ^ 2 from rfl,
        ha, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hw_norm : ‖w‖ ^ 2 = wr ⬝ᵥ wr + wi ⬝ᵥ wi := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ‖w j‖ ^ 2 = ‖w.ofLp j‖ ^ 2 from rfl, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
    have hz_unit : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hzn : ‖z‖ = 1 := by simpa using hz
      have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hzn, one_pow]
      rw [Complex.normSq_apply] at hnsq
      nlinarith
    have hgap_re := hgap xr wr
    have hgap_im := hgap xi wi
    rw [hstate_re] at hgap_re
    rw [hstate_im] at hgap_im
    have hP_cancel := unit_circle_symm_quadForm_eq hP_symm hz_unit xr xi
    have hsq_bound : ‖discreteTransferOp A B C z w‖ ^ 2 ≤ (η * ‖w‖) ^ 2 := by
      have hη_sq : η ^ 2 = γ ^ 2 - δ := Real.sq_sqrt (by linarith)
      rw [hout_norm, mul_pow, hη_sq, hw_norm]
      linarith
    exact le_of_sq_le_sq hsq_bound (mul_nonneg hη_nn (norm_nonneg w))
  · have : IsEmpty q := not_nonempty_iff.mp hq
    refine ⟨0, le_rfl, hγ, fun z _ ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ ?_
    have hw0 : w = 0 := Subsingleton.elim w 0
    simp [hw0]

/-- **Bounded Real Lemma (block dissipation sufficiency)**: if $P \succ 0$, $\gamma > 0$, and
`brlMatrix A B C P γ` is positive definite, then $A$ is Schur stable and
`discreteHInftyNorm A B C < γ`. -/
theorem isSchurStable_and_discreteHInftyNorm_lt_of_brlMatrix_posDef [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hBRL : (brlMatrix A B C P γ).PosDef) :
    A.IsSchurStable ∧ discreteHInftyNorm A B C < γ := by
  obtain ⟨hA, η, _, hη_lt, hbound⟩ := exists_sphere_bound_of_brlMatrix_posDef hP hγ hBRL
  exact ⟨hA, discreteHInftyNorm_lt_of_forall_sphere_le hη_lt hbound⟩

/-- **Equivalence between the block dissipation matrix and the primal Riccati Bounded Real Lemma**:
for $P \succ 0$ and $\gamma > 0$, `brlMatrix A B C P γ` is positive definite if and only if
$P^{-1} - \gamma^{-2} B B^\top \succ 0$ and
$P - A^\top (P^{-1} - \gamma^{-2} B B^\top)^{-1} A - C^\top C \succ 0$. -/
theorem posDef_brlMatrix_iff_primalBRL [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    (brlMatrix A B C P γ).PosDef ↔
      (P⁻¹ - (γ ^ 2)⁻¹ • (B * Bᵀ)).PosDef ∧
        (P - Aᵀ * (P⁻¹ - (γ ^ 2)⁻¹ • (B * Bᵀ))⁻¹ * A - Cᵀ * C).PosDef := by
  have hP_symm : P.IsSymm := isSymm_of_posDef_real hP
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hγ2_ne : γ ^ 2 ≠ 0 := hγ2_pos.ne'
  have hPinv_inv : (P⁻¹)⁻¹ = P := nonsing_inv_nonsing_inv P hP_det
  have hγ1_inv : (γ ^ 2 • (1 : Matrix q q ℝ))⁻¹ = (γ ^ 2)⁻¹ • 1 := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ2_ne, one_smul, Matrix.one_mul]
  let S : Matrix q q ℝ := γ ^ 2 • 1 - Bᵀ * P * B
  let Q : Matrix n n ℝ := P⁻¹ - (γ ^ 2)⁻¹ • (B * Bᵀ)
  have hS_iff_Q : S.PosDef ↔ Q.PosDef := by
    have h1 := posDef_fromBlocks_iff_of_posDef₁₁ hP.inv B (γ ^ 2 • (1 : Matrix q q ℝ))
    have h2 := posDef_fromBlocks_iff_of_posDef₂₂ P⁻¹ B ((PosDef.one (n := q)).smul hγ2_pos)
    have heq1 : γ ^ 2 • (1 : Matrix q q ℝ) - Bᵀ * (P⁻¹)⁻¹ * B = S := by rw [hPinv_inv]
    have heq2 : P⁻¹ - B * (γ ^ 2 • (1 : Matrix q q ℝ))⁻¹ * Bᵀ = Q := by
      rw [hγ1_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq1] at h1
    rw [heq2] at h2
    exact h1.symm.trans h2
  have h12_tr : (-Aᵀ * P * B)ᵀ = -Bᵀ * P * A := by
    rw [transpose_mul, transpose_mul, transpose_neg, transpose_transpose, hP_symm.eq]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hBRL_eq_fb : brlMatrix A B C P γ =
      fromBlocks (P - Aᵀ * P * A - Cᵀ * C) (-Aᵀ * P * B) (-Aᵀ * P * B)ᵀ S := by
    rw [brlMatrix_def, h12_tr]
  have hS_symm : S.IsSymm := by
    have h2 : (Bᵀ * P * B).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
    exact (isSymm_one.smul (γ ^ 2)).sub h2
  have hwoodbury : S.PosDef → Q⁻¹ = P + P * B * S⁻¹ * Bᵀ * P := by
    intro hS
    have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
    refine inv_eq_right_inv ?_
    have hQP : Q * P = 1 - (γ ^ 2)⁻¹ • (B * Bᵀ * P) := by
      dsimp [Q]
      rw [Matrix.sub_mul, nonsing_inv_mul P hP_det, Matrix.smul_mul, Matrix.mul_assoc]
    have hmid : B - (γ ^ 2)⁻¹ • (B * S) - (γ ^ 2)⁻¹ • (B * (Bᵀ * P * B)) = 0 := by
      have hBS : B * S + B * (Bᵀ * P * B) = γ ^ 2 • B := by
        rw [← Matrix.mul_add]
        dsimp [S]
        rw [sub_add_cancel, Matrix.mul_smul, Matrix.mul_one]
      rw [sub_sub, ← smul_add, hBS, smul_smul, inv_mul_cancel₀ hγ2_ne, one_smul, sub_self]
    have hfact : Q * (P + P * B * S⁻¹ * Bᵀ * P) =
        (Q * P) * (1 + B * S⁻¹ * Bᵀ * P) := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have hexp : (Q * P) * (1 + B * S⁻¹ * Bᵀ * P) =
        1 + (B - (γ ^ 2)⁻¹ • (B * S) - (γ ^ 2)⁻¹ • (B * (Bᵀ * P * B))) * (S⁻¹ * Bᵀ * P) := by
      rw [hQP]
      have hBS_inv : (γ ^ 2)⁻¹ • (B * S) * (S⁻¹ * Bᵀ * P) =
          (γ ^ 2)⁻¹ • (B * Bᵀ * P) := by
        calc (γ ^ 2)⁻¹ • (B * S) * (S⁻¹ * Bᵀ * P)
            = (γ ^ 2)⁻¹ • (B * (S * S⁻¹) * Bᵀ * P) := by
                rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
          _ = (γ ^ 2)⁻¹ • (B * Bᵀ * P) := by
                rw [mul_nonsing_inv S hS_det, Matrix.mul_one]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
        Matrix.smul_mul] at hBS_inv ⊢
      rw [hBS_inv]
      simp only [Matrix.mul_assoc]
      abel_nf
    rw [hfact, hexp, hmid, Matrix.zero_mul, add_zero]
  have hschur_eq : S.PosDef →
      (P - Aᵀ * P * A - Cᵀ * C - (-Aᵀ * P * B) * S⁻¹ * (-Aᵀ * P * B)ᵀ) =
        (P - Aᵀ * Q⁻¹ * A - Cᵀ * C) := by
    intro hS
    rw [h12_tr, hwoodbury hS]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    abel_nf
  constructor
  · intro hBRL
    have hS : S.PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hS_symm.eq,
        fun w hw ↦ ?_⟩
      have hstar : star w = w := rfl
      rw [hstar]
      have hne : Sum.elim (0 : n → ℝ) w ≠ 0 :=
        fun h0 ↦ hw (by ext j; exact congrFun h0 (Sum.inr j))
      have hpos := hBRL.dotProduct_mulVec_pos hne
      simpa [brlMatrix_def, S, fromBlocks_mulVec, sumElim_dotProduct_sumElim] using hpos
    rw [hBRL_eq_fb] at hBRL
    have hschur := (posDef_fromBlocks_iff_of_posDef₂₂ _ _ hS).mp hBRL
    rw [hschur_eq hS] at hschur
    exact ⟨hS_iff_Q.mp hS, hschur⟩
  · rintro ⟨hQ, hRic⟩
    have hS : S.PosDef := hS_iff_Q.mpr hQ
    rw [hBRL_eq_fb]
    refine (posDef_fromBlocks_iff_of_posDef₂₂ _ _ hS).mpr ?_
    rwa [hschur_eq hS]

/-- **Primal Riccati Bounded Real Lemma**: if $P \succ 0$, $\gamma > 0$,
$P^{-1} - \gamma^{-2} B B^\top \succ 0$, and
$P - A^\top (P^{-1} - \gamma^{-2} B B^\top)^{-1} A - C^\top C \succ 0$, then $A$ is Schur stable
and `discreteHInftyNorm A B C < γ`. -/
theorem isSchurStable_and_discreteHInftyNorm_lt_of_primalBRL [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hPinv : (P⁻¹ - (γ ^ 2)⁻¹ • (B * Bᵀ)).PosDef)
    (hRic : (P - Aᵀ * (P⁻¹ - (γ ^ 2)⁻¹ • (B * Bᵀ))⁻¹ * A - Cᵀ * C).PosDef) :
    A.IsSchurStable ∧ discreteHInftyNorm A B C < γ :=
  isSchurStable_and_discreteHInftyNorm_lt_of_brlMatrix_posDef hP hγ
    ((posDef_brlMatrix_iff_primalBRL hP hγ).mpr ⟨hPinv, hRic⟩)

/-- Specialization of `isSchurStable_and_discreteHInftyNorm_lt_of_primalBRL` to unit disturbance
input matrix $B = I_n$. -/
theorem isSchurStable_and_discreteHInftyNorm_one_lt_of_primalBRL [Fintype n] [DecidableEq n]
    [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} (hP : P.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (hPinv : (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef)
    (hRic : (P - Aᵀ * (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ * A - Cᵀ * C).PosDef) :
    A.IsSchurStable ∧ discreteHInftyNorm A (1 : Matrix n n ℝ) C < γ := by
  refine isSchurStable_and_discreteHInftyNorm_lt_of_primalBRL hP hγ ?_ ?_
  · simpa [transpose_one, Matrix.mul_one] using hPinv
  · simpa [transpose_one, Matrix.mul_one] using hRic

private lemma posDef_conj_isSymm_of_isUnit [Fintype n] [DecidableEq n]
    {D Y : Matrix n n ℝ} (hD : D.PosDef) (hY_symm : Y.IsSymm) (hY_unit : IsUnit Y) :
    (Y * D * Y).PosDef := by
  have hD_symm : D.IsSymm := isSymm_of_posDef_real hD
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

private lemma exists_sphere_bound_one_of_dualTransposedBRL [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {C₁ : Matrix p n ℝ} {Y₁ : Matrix n n ℝ}
    (hY₁_sub : (Y₁ - 1).PosDef)
    (hDual₁ : (Y₁ - Y₁ * (C₁ᵀ * C₁) * Y₁ - A * Y₁ * (Y₁ - 1)⁻¹ * Y₁ * Aᵀ).PosDef) :
    A.IsSchurStable ∧ ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        ‖discreteTransferOp Aᵀ C₁ᵀ (1 : Matrix n n ℝ) z‖ ≤ η := by
  have hY₁_pd : Y₁.PosDef := by
    have heq : Y₁ = (Y₁ - 1) + 1 := by abel
    rw [heq]; exact hY₁_sub.add PosDef.one
  have hY₁_symm : Y₁.IsSymm := isSymm_of_posDef_real hY₁_pd
  have hY₁_det : IsUnit Y₁.det := (isUnit_iff_isUnit_det Y₁).mp hY₁_pd.isUnit
  have hY₁_sub_det : IsUnit (Y₁ - 1).det := (isUnit_iff_isUnit_det _).mp hY₁_sub.isUnit
  let G : Matrix n n ℝ := Y₁ * (C₁ᵀ * C₁) * Y₁
  have hG_psd : G.PosSemidef := by
    have hG_eq : G = (C₁ * Y₁)ᵀ * (C₁ * Y₁) := by
      dsimp [G]; rw [transpose_mul, hY₁_symm.eq]; simp only [Matrix.mul_assoc]
    rw [hG_eq]; exact posSemidef_transpose_mul_self_real (C₁ * Y₁)
  let R : Matrix n n ℝ := 1 - G
  have hR_symm : R.IsSymm := isSymm_one.sub (isSymm_of_posSemidef_real hG_psd)
  let D : Matrix n n ℝ := (Y₁ - 1) + G
  have hD_pd : D.PosDef := hY₁_sub.add_posSemidef hG_psd
  have hD_det : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD_pd.isUnit
  let Z : Matrix n n ℝ := Y₁ * D⁻¹ * Y₁
  have hZ_pd : Z.PosDef := posDef_conj_isSymm_of_isUnit hD_pd.inv hY₁_symm hY₁_pd.isUnit
  have hZ_inv : Z⁻¹ = Y₁⁻¹ * D * Y₁⁻¹ := by
    refine inv_eq_right_inv ?_
    calc (Y₁ * D⁻¹ * Y₁) * (Y₁⁻¹ * D * Y₁⁻¹)
        = Y₁ * D⁻¹ * (Y₁ * Y₁⁻¹) * D * Y₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Y₁ * (D⁻¹ * D) * Y₁⁻¹ := by
            rw [mul_nonsing_inv Y₁ hY₁_det, Matrix.mul_one, Matrix.mul_assoc Y₁ D⁻¹ D]
      _ = 1 := by rw [nonsing_inv_mul D hD_det, Matrix.mul_one, mul_nonsing_inv Y₁ hY₁_det]
  have hZ_sub_eq : Z⁻¹ - C₁ᵀ * C₁ = Y₁⁻¹ * (Y₁ - 1) * Y₁⁻¹ := by
    rw [hZ_inv]; dsimp [D, G]; rw [Matrix.mul_add, Matrix.add_mul]
    have hcan : Y₁⁻¹ * (Y₁ * (C₁ᵀ * C₁) * Y₁) * Y₁⁻¹ = C₁ᵀ * C₁ := by
      calc Y₁⁻¹ * (Y₁ * (C₁ᵀ * C₁) * Y₁) * Y₁⁻¹
          = (Y₁⁻¹ * Y₁) * (C₁ᵀ * C₁) * (Y₁ * Y₁⁻¹) := by simp only [Matrix.mul_assoc]
        _ = C₁ᵀ * C₁ := by
              rw [nonsing_inv_mul Y₁ hY₁_det, mul_nonsing_inv Y₁ hY₁_det, Matrix.one_mul,
                Matrix.mul_one]
    rw [hcan, add_sub_cancel_right]
  have hZ_sub_pd : (Z⁻¹ - (1 ^ 2 : ℝ)⁻¹ • (C₁ᵀ * (C₁ᵀ)ᵀ)).PosDef := by
    have hY₁_inv_symm : (Y₁⁻¹).IsSymm := isSymm_of_posDef_real hY₁_pd.inv
    simpa [transpose_transpose, hZ_sub_eq] using
      posDef_conj_isSymm_of_isUnit hY₁_sub hY₁_inv_symm hY₁_pd.inv.isUnit
  have hZ_sub_inv : (Z⁻¹ - C₁ᵀ * C₁)⁻¹ = Y₁ * (Y₁ - 1)⁻¹ * Y₁ := by
    rw [hZ_sub_eq]; refine inv_eq_right_inv ?_
    calc (Y₁⁻¹ * (Y₁ - 1) * Y₁⁻¹) * (Y₁ * (Y₁ - 1)⁻¹ * Y₁)
        = Y₁⁻¹ * (Y₁ - 1) * (Y₁⁻¹ * Y₁) * (Y₁ - 1)⁻¹ * Y₁ := by simp only [Matrix.mul_assoc]
      _ = Y₁⁻¹ * ((Y₁ - 1) * (Y₁ - 1)⁻¹) * Y₁ := by
            rw [nonsing_inv_mul Y₁ hY₁_det, Matrix.mul_one,
              Matrix.mul_assoc Y₁⁻¹ (Y₁ - 1) (Y₁ - 1)⁻¹]
      _ = 1 := by
            rw [mul_nonsing_inv (Y₁ - 1) hY₁_sub_det, Matrix.mul_one,
              nonsing_inv_mul Y₁ hY₁_det]
  have hZ_decomp : Z = (1 + Y₁ - G) + R * D⁻¹ * R := by
    have hDR : D + R = Y₁ := by dsimp [D, R]; abel
    have hRD : R * D⁻¹ * D = R := by rw [Matrix.mul_assoc, nonsing_inv_mul D hD_det, Matrix.mul_one]
    have hDR' : D * D⁻¹ * R = R := by rw [mul_nonsing_inv D hD_det, Matrix.one_mul]
    have hDD : D * D⁻¹ * D = D := by rw [mul_nonsing_inv D hD_det, Matrix.one_mul]
    calc Z = (D + R) * D⁻¹ * (D + R) := by rw [hDR]
      _ = D * D⁻¹ * D + D * D⁻¹ * R + R * D⁻¹ * D + R * D⁻¹ * R := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel_nf
      _ = D + R + R + R * D⁻¹ * R := by rw [hDD, hDR', hRD]
      _ = (1 + Y₁ - G) + R * D⁻¹ * R := by dsimp [D, R]; abel
  have hRDR_psd : (R * D⁻¹ * R).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, hR_symm.eq] using
      hD_pd.inv.posSemidef.mul_mul_conjTranspose_same R
  have hZ_ric : (Z - (Aᵀ)ᵀ * (Z⁻¹ - (1 ^ 2 : ℝ)⁻¹ • (C₁ᵀ * (C₁ᵀ)ᵀ))⁻¹ * Aᵀ -
      (1 : Matrix n n ℝ)ᵀ * 1).PosDef := by
    have heq : Z - (Aᵀ)ᵀ * (Z⁻¹ - (1 ^ 2 : ℝ)⁻¹ • (C₁ᵀ * (C₁ᵀ)ᵀ))⁻¹ * Aᵀ -
        (1 : Matrix n n ℝ)ᵀ * 1 =
        (Y₁ - G - A * Y₁ * (Y₁ - 1)⁻¹ * Y₁ * Aᵀ) + R * D⁻¹ * R := by
      simp only [transpose_transpose, transpose_one, Matrix.mul_one, one_pow, inv_one, one_smul]
      rw [hZ_sub_inv, hZ_decomp]; simp only [Matrix.mul_assoc]; abel_nf
    rw [heq]; exact hDual₁.add_posSemidef hRDR_psd
  have hBRL_dual := (posDef_brlMatrix_iff_primalBRL hZ_pd zero_lt_one).mpr ⟨hZ_sub_pd, hZ_ric⟩
  obtain ⟨hAt_schur, η, hη_nn, hη_lt, hbound⟩ :=
    exists_sphere_bound_of_brlMatrix_posDef hZ_pd zero_lt_one hBRL_dual
  exact ⟨isSchurStable_transpose_iff.mp hAt_schur, η, hη_nn, hη_lt, hbound⟩

/-- **Dual-transposed Bounded Real Lemma**: if $\gamma > 0$, $Y - \gamma^{-2} I_n \succ 0$, and
$Y - Y C^\top C Y - A Y (Y - \gamma^{-2} I_n)^{-1} Y A^\top \succ 0$, then $A$ is Schur stable and
`discreteHInftyNorm A (1 : Matrix n n ℝ) C < γ`. -/
theorem isSchurStable_and_discreteHInftyNorm_lt_of_dualTransposedBRL [Fintype n] [DecidableEq n]
    [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Y : Matrix n n ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hY_gt : (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef)
    (hDual : (Y - Y * (Cᵀ * C) * Y -
      A * Y * (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ * Y * Aᵀ).PosDef) :
    A.IsSchurStable ∧ discreteHInftyNorm A (1 : Matrix n n ℝ) C < γ := by
  classical
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hγ2_ne : γ ^ 2 ≠ 0 := hγ2_pos.ne'
  let Y₁ : Matrix n n ℝ := γ ^ 2 • Y
  let C₁ : Matrix p n ℝ := γ⁻¹ • C
  have hY₁_sub : (Y₁ - 1).PosDef := by
    have heq : Y₁ - 1 = γ ^ 2 • (Y - (γ ^ 2)⁻¹ • 1) := by
      dsimp [Y₁]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ2_ne, one_smul]
    rw [heq]; exact hY_gt.smul hγ2_pos
  have hY_sub_det : IsUnit (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp hY_gt.isUnit
  have hY₁_sub_inv : (Y₁ - 1)⁻¹ = (γ ^ 2)⁻¹ • (Y - (γ ^ 2)⁻¹ • 1)⁻¹ := by
    refine inv_eq_right_inv ?_
    have heq : Y₁ - 1 = γ ^ 2 • (Y - (γ ^ 2)⁻¹ • 1) := by
      dsimp [Y₁]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ2_ne, one_smul]
    rw [heq, smul_mul_smul_comm, mul_inv_cancel₀ hγ2_ne, one_smul, mul_nonsing_inv _ hY_sub_det]
  have hDual₁ : (Y₁ - Y₁ * (C₁ᵀ * C₁) * Y₁ - A * Y₁ * (Y₁ - 1)⁻¹ * Y₁ * Aᵀ).PosDef := by
    have hC₁ : Y₁ * (C₁ᵀ * C₁) * Y₁ = γ ^ 2 • (Y * (Cᵀ * C) * Y) := by
      dsimp [Y₁, C₁]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; field_simp [hγ.ne']
    have hA₁ : A * Y₁ * (Y₁ - 1)⁻¹ * Y₁ * Aᵀ =
        γ ^ 2 • (A * Y * (Y - (γ ^ 2)⁻¹ • 1)⁻¹ * Y * Aᵀ) := by
      rw [hY₁_sub_inv]; dsimp [Y₁]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; field_simp [hγ.ne']
    have hall : Y₁ - Y₁ * (C₁ᵀ * C₁) * Y₁ - A * Y₁ * (Y₁ - 1)⁻¹ * Y₁ * Aᵀ =
        γ ^ 2 • (Y - Y * (Cᵀ * C) * Y - A * Y * (Y - (γ ^ 2)⁻¹ • 1)⁻¹ * Y * Aᵀ) := by
      rw [hC₁, hA₁]; dsimp [Y₁]; rw [smul_sub, smul_sub]
    rw [hall]; exact hDual.smul hγ2_pos
  obtain ⟨hA_schur, η, _, hη_lt, hbound⟩ :=
    exists_sphere_bound_one_of_dualTransposedBRL hY₁_sub hDual₁
  refine ⟨hA_schur, discreteHInftyNorm_lt_of_forall_sphere_le (η := γ * η) (by nlinarith) ?_⟩
  intro z hz
  have hC_eq : C = γ • C₁ := by dsimp [C₁]; rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  rw [hC_eq, norm_discreteTransferOp_smul_output A 1 C₁ hγ.le z]
  have htr := norm_discreteTransferOp_transpose_star A (1 : Matrix n n ℝ) C₁ z
  simp only [transpose_one] at htr
  rw [← htr]
  exact mul_le_mul_of_nonneg_left (hbound (star z) (by simpa using hz)) hγ.le

/-- Concrete non-vacuity witness on `Fin 2` simultaneously satisfying Schur stability,
`discreteH2Norm A B C < γ`, and `discreteHInftyNorm A B C < γ`. -/
private theorem exists_discreteH2_and_discreteHInfty_witness_fin_two :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      0 < γ ∧ A.IsSchurStable ∧
      discreteH2Norm A B C < γ ∧ discreteHInftyNorm A B C < γ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := (3 / 2 : ℝ) • 1
  have hP : P.PosDef := PosDef.one.smul (by norm_num)
  have hP_inv : P⁻¹ = (2 / 3 : ℝ) • 1 := by
    refine inv_eq_right_inv ?_
    dsimp [P]
    rw [smul_mul_smul_comm, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul, Matrix.one_mul]
  have hLyap : (P - Aᵀ * P * A - Cᵀ * C).PosDef := by
    have heq : P - Aᵀ * P * A - Cᵀ * C = (1 / 2 : ℝ) • 1 := by
      ext i j
      if hij : i = j then
        simp [P, A, C, hij]
        norm_num
      else
        simp [P, A, C, hij]
    rw [heq]
    exact PosDef.one.smul (by norm_num)
  have htr : P.trace < (2 : ℝ) ^ 2 := by
    dsimp [P]
    simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hPinv_gt : (P⁻¹ - ((2 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [hP_inv, ← sub_smul]
    exact PosDef.one.smul (by norm_num)
  have hRic : (P - Aᵀ * (P⁻¹ - ((2 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * A -
      Cᵀ * C).PosDef := by
    simpa [A] using hLyap
  have hH2 := (isSchurStable_and_discreteH2Norm_one_lt_iff A C (by norm_num : (0 : ℝ) < 2)).mpr
    ⟨P, hP, hLyap, htr⟩
  have hHinf := isSchurStable_and_discreteHInftyNorm_one_lt_of_primalBRL hP
    (by norm_num : (0 : ℝ) < 2) hPinv_gt hRic
  exact ⟨A, B, C, 2, by norm_num, hH2.1, hH2.2, hHinf.2⟩

end DiscreteHInfty

end PaperLib.Optimization.MatrixSLemma
