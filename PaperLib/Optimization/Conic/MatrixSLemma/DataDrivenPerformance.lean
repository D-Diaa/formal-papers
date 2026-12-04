module

public import PaperLib.Optimization.Conic.MatrixSLemma.BoundedRealLemma
public import PaperLib.Optimization.Conic.MatrixSLemma.DataDrivenStabilization

import Mathlib.Algebra.Order.Star.Real
import PaperLib.Optimization.Conic.MatrixSLemma.StrictInequality

/-!
# Data-Driven $\mathcal{H}_2$ and $\mathcal{H}_\infty$ Control via Matrix $\mathcal{S}$-Lemmas

This module establishes necessary and sufficient linear matrix inequality (LMI) characterizations
for data-driven $\mathcal{H}_2$ and $\mathcal{H}_\infty$ feedback control from noisy input-state
trajectories.

## Main definitions

* `PaperLib.Optimization.MatrixSLemma.outputPivotBlock`,
  `PaperLib.Optimization.MatrixSLemma.IsInformativeForH2Subspace`,
  `PaperLib.Optimization.MatrixSLemma.IsInformativeForH2`,
  `PaperLib.Optimization.MatrixSLemma.h2LMIMatrix`: shared output pivot block, data informativity
  for $\mathcal{H}_2$ control with disturbance matrix $E$ (and specialization $E = I_n$), and the
  $\mathcal{H}_2$ synthesis LMI matrix.
* `PaperLib.Optimization.MatrixSLemma.IsInformativeForPrimalHInfty`,
  `PaperLib.Optimization.MatrixSLemma.primalHInftyLMIMatrix`: primal $\mathcal{H}_\infty$
  informativity predicate and synthesis LMI matrix.
* `PaperLib.Optimization.MatrixSLemma.IsInformativeForDualHInfty`,
  `PaperLib.Optimization.MatrixSLemma.dualHInftyLMIMatrix`: dual-transposed $\mathcal{H}_\infty$
  informativity predicate and synthesis LMI matrix.

## Main results

* `PaperLib.Optimization.MatrixSLemma.closedLoop_h2_of_h2LMI`,
  `PaperLib.Optimization.MatrixSLemma.isInformativeForH2Subspace_iff`,
  `PaperLib.Optimization.MatrixSLemma.isInformativeForH2_iff`: necessary and sufficient LMI
  characterizations of data-driven $\mathcal{H}_2$ control guaranteeing closed-loop Schur stability
  and $\|(C + D K)(z I - (A + B K))^{-1} E\|_{\mathcal{H}_2} < \gamma$ across all
  $(A, B) \in \Sigma$.
* `PaperLib.Optimization.MatrixSLemma.closedLoop_hInfty_of_primalHInftyLMI`,
  `PaperLib.Optimization.MatrixSLemma.isInformativeForPrimalHInfty_iff`: necessary and sufficient
  LMI characterization for primal $\mathcal{H}_\infty$ informativity and closed-loop
  $\mathcal{H}_\infty$ performance.
* `PaperLib.Optimization.MatrixSLemma.closedLoop_hInfty_of_dualHInftyLMI`,
  `PaperLib.Optimization.MatrixSLemma.isInformativeForDualHInfty_iff`: necessary and sufficient LMI
  characterization for dual-transposed $\mathcal{H}_\infty$ informativity together with
  unconditional closed-loop Schur stability and
  $\|(C + D K)(z I - (A + B K))^{-1}\|_{\mathcal{H}_\infty} < \gamma$ for all $(A, B) \in \Sigma$.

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

section H2AndHInftyHelpers

variable {n m : Type*}

private lemma isSymm_of_posDef_perf {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.isHermitian.eq

private lemma isSymm_of_posSemidef_perf {P : Matrix n n ℝ} (hP : P.PosSemidef) : P.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hP.isHermitian.eq

private lemma posSemidef_transpose_mul_self_perf [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma posDef_conj_isSymm_of_isUnit_perf [Fintype n] [DecidableEq n]
    {D Y : Matrix n n ℝ} (hD : D.PosDef) (hY_symm : Y.IsSymm) (hY_unit : IsUnit Y) :
    (Y * D * Y).PosDef := by
  have hD_symm : D.IsSymm := isSymm_of_posDef_perf hD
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

end H2AndHInftyHelpers

/-! ### Data-Driven $\mathcal{H}_2$ and $\mathcal{H}_\infty$ Synthesis -/

section H2AndHInftySynthesis

variable {n m T p r : Type*}

/-- Pivot block $\begin{bmatrix} Y & C_{Y,L}^\top \\ C_{Y,L} & I_p \end{bmatrix}$ shared by the
$\mathcal{H}_2$ and primal $\mathcal{H}_\infty$ synthesis LMIs. -/
def outputPivotBlock [Fintype n] [Fintype m] [DecidableEq p]
    (Y : Matrix n n ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (L : Matrix m n ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  fromBlocks Y (C * Y + D * L)ᵀ (C * Y + D * L) (1 : Matrix p p ℝ)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.outputPivotBlock`. -/
theorem outputPivotBlock_def [Fintype n] [Fintype m] [DecidableEq p]
    (Y : Matrix n n ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (L : Matrix m n ℝ) :
    outputPivotBlock Y C D L =
      fromBlocks Y (C * Y + D * L)ᵀ (C * Y + D * L) (1 : Matrix p p ℝ) := by rfl

/-- `outputPivotBlock` at zero matrices simplifies to `fromBlocks 0 0 0 1`. -/
@[simp]
theorem outputPivotBlock_zero [Fintype n] [Fintype m] [DecidableEq p] (L : Matrix m n ℝ) :
    outputPivotBlock (0 : Matrix n n ℝ) (0 : Matrix p n ℝ) (0 : Matrix p m ℝ) L =
      fromBlocks 0 0 0 1 := by
  simp [outputPivotBlock_def]

private lemma fromBlocks_sub_rearrange (A B C_top : Matrix n n ℝ)
    (N : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ) (W : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    (fromBlocks (A - B) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) - N) - fromBlocks C_top 0 0 W =
      fromBlocks (A - C_top) 0 0 (-W) - N - fromBlocks B 0 0 0 := by
  ext (i | u) (j | v) <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

private lemma qmiEval_fromBlocks_quad_eq [Fintype n] [DecidableEq n] [Fintype m]
    (Q Y : Matrix n n ℝ) (L : Matrix m n ℝ) (R : Matrix n n ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    qmiEval (fromBlocks Q 0 0 (-(fromRows Y L * R * (fromRows Y L)ᵀ))) (fromRows Aᵀ Bᵀ) =
      Q - (A * Y + B * L) * R * (A * Y + B * L)ᵀ := by
  have hAYL : (fromRows Aᵀ Bᵀ)ᵀ * fromRows Y L = A * Y + B * L := by
    rw [transpose_fromRows, transpose_transpose, transpose_transpose, fromCols_mul_fromRows]
  have hAYL_t : (fromRows Y L)ᵀ * fromRows Aᵀ Bᵀ = (A * Y + B * L)ᵀ := by
    rw [← hAYL, transpose_mul, transpose_transpose]
  rw [qmiEval_fromBlocks]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul]
  have hassoc : (fromRows Aᵀ Bᵀ)ᵀ * (fromRows Y L * R * (fromRows Y L)ᵀ) * fromRows Aᵀ Bᵀ =
      (A * Y + B * L) * R * (A * Y + B * L)ᵀ := by
    calc (fromRows Aᵀ Bᵀ)ᵀ * (fromRows Y L * R * (fromRows Y L)ᵀ) * fromRows Aᵀ Bᵀ
        = ((fromRows Aᵀ Bᵀ)ᵀ * fromRows Y L) * R * ((fromRows Y L)ᵀ * fromRows Aᵀ Bᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = (A * Y + B * L) * R * (A * Y + B * L)ᵀ := by rw [hAYL, hAYL_t]
  rw [hassoc, sub_eq_add_neg]

private lemma posDef_qmiEval_of_schur_sub [Fintype n] [DecidableEq n] [Fintype m]
    {M N : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ} (hM : M.IsSymm)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hschur : (M - α • N - fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0).PosSemidef)
    {Z : Matrix (n ⊕ m) n ℝ} (hZ : (qmiEval N Z).PosSemidef) :
    (qmiEval M Z).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact (IsSymm.qmiEval hM Z).eq,
    fun y hy ↦ ?_⟩
  have hstar : star y = y := rfl
  rw [hstar]
  have h1 := (PosSemidef.qmiEval hschur Z).dotProduct_mulVec_nonneg y
  have hfb : qmiEval (fromBlocks (β • (1 : Matrix n n ℝ))
      (0 : Matrix n (n ⊕ m) ℝ) 0 0) Z = β • 1 := by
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

private lemma posDef_outputPivotBlock_iff [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]
    (Y : Matrix n n ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) (L : Matrix m n ℝ) :
    (outputPivotBlock Y C D L).PosDef ↔
      (Y - (C * Y + D * L)ᵀ * (C * Y + D * L)).PosDef := by
  have h := posDef_fromBlocks_iff_of_posDef₂₂ Y (C * Y + D * L)ᵀ (PosDef.one (n := p) (R := ℝ))
  simpa [outputPivotBlock_def, inv_one, Matrix.mul_one, transpose_transpose] using h

private lemma quadOver_outputPivotBlock_eq [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [DecidableEq p]
    {Y : Matrix n n ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ} {L : Matrix m n ℝ}
    (hpivot : (outputPivotBlock Y C D L).PosDef) :
    let C_YL := C * Y + D * L
    let G : Matrix (n ⊕ (n ⊕ m)) (n ⊕ p) ℝ :=
      fromRows 0 (fromCols (fromRows Y L) 0)
    G * (outputPivotBlock Y C D L)⁻¹ * Gᵀ =
      fromBlocks 0 0 0
        (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ) := by
  intro C_YL G
  have hS : (Y - C_YLᵀ * C_YL).PosDef := (posDef_outputPivotBlock_iff Y C D L).mp hpivot
  have hS_det : IsUnit (Y - C_YLᵀ * C_YL).det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have hpiv_det : IsUnit (outputPivotBlock Y C D L).det :=
    (isUnit_iff_isUnit_det _).mp hpivot.isUnit
  let S : Matrix n n ℝ := Y - C_YLᵀ * C_YL
  let X : Matrix (n ⊕ p) n ℝ := fromRows S⁻¹ (-C_YL * S⁻¹)
  have hpiv_X : outputPivotBlock Y C D L * X = fromRows (1 : Matrix n n ℝ) 0 := by
    have htop : Y * S⁻¹ + C_YLᵀ * (-C_YL * S⁻¹) = 1 := by
      calc Y * S⁻¹ + C_YLᵀ * (-C_YL * S⁻¹)
          = Y * S⁻¹ - C_YLᵀ * C_YL * S⁻¹ := by
              rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
        _ = (Y - C_YLᵀ * C_YL) * S⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = 1 := mul_nonsing_inv S hS_det
    have hbot : C_YL * S⁻¹ + (1 : Matrix p p ℝ) * (-C_YL * S⁻¹) = 0 := by
      rw [Matrix.one_mul, Matrix.neg_mul, add_neg_cancel]
    dsimp [X]
    rw [outputPivotBlock_def, fromBlocks_mul_fromRows]
    change fromRows (Y * S⁻¹ + C_YLᵀ * (-C_YL * S⁻¹)) (C_YL * S⁻¹ + 1 * (-C_YL * S⁻¹)) = _
    rw [htop, hbot]
  have hinv_col : (outputPivotBlock Y C D L)⁻¹ * fromRows (1 : Matrix n n ℝ) 0 = X := by
    calc (outputPivotBlock Y C D L)⁻¹ * fromRows (1 : Matrix n n ℝ) 0
        = (outputPivotBlock Y C D L)⁻¹ * (outputPivotBlock Y C D L * X) := by rw [hpiv_X]
      _ = ((outputPivotBlock Y C D L)⁻¹ * outputPivotBlock Y C D L) * X :=
            (Matrix.mul_assoc _ _ _).symm
      _ = X := by rw [nonsing_inv_mul _ hpiv_det, Matrix.one_mul]
  have hG_eq : G = fromRows (0 : Matrix n n ℝ) (fromRows Y L) *
      (fromRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ))ᵀ := by
    dsimp [G]
    rw [transpose_fromRows, transpose_one, transpose_zero, fromRows_mul, Matrix.zero_mul,
      mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have hGX : (fromRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ))ᵀ * X = S⁻¹ := by
    dsimp [X]
    rw [transpose_fromRows, transpose_one, transpose_zero, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  calc G * (outputPivotBlock Y C D L)⁻¹ * Gᵀ
      = fromRows (0 : Matrix n n ℝ) (fromRows Y L) *
          ((fromRows (1 : Matrix n n ℝ) 0)ᵀ *
            ((outputPivotBlock Y C D L)⁻¹ * fromRows (1 : Matrix n n ℝ) 0)) *
          (fromRows (0 : Matrix n n ℝ) (fromRows Y L))ᵀ := by
            conv_lhs => rw [hG_eq]
            rw [transpose_mul, transpose_transpose]
            simp only [Matrix.mul_assoc]
    _ = fromRows (0 : Matrix n n ℝ) (fromRows Y L) * S⁻¹ *
          (fromRows (0 : Matrix n n ℝ) (fromRows Y L))ᵀ := by
            rw [hinv_col, hGX]
    _ = fromBlocks 0 0 0 (fromRows Y L * S⁻¹ * (fromRows Y L)ᵀ) := by
            rw [transpose_fromRows, transpose_zero, fromRows_mul, Matrix.zero_mul,
              fromRows_mul_fromCols]
            simp only [Matrix.zero_mul, Matrix.mul_zero]

private lemma lyap_output_iff_dual_schur [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (K : Matrix m n ℝ) :
    let Y := P⁻¹
    let L := K * Y
    let A_YL := A * Y + B * L
    let C_YL := C * Y + D * L
    (P - (A + B * K)ᵀ * Q⁻¹ * (A + B * K) - (C + D * K)ᵀ * (C + D * K)).PosDef ↔
      (Y - C_YLᵀ * C_YL).PosDef ∧
        (Q - A_YL * (Y - C_YLᵀ * C_YL)⁻¹ * A_YLᵀ).PosDef := by
  intro Y L A_YL C_YL
  have hY_pd : Y.PosDef := hP.inv
  have hY_symm : Y.IsSymm := isSymm_of_posDef_perf hY_pd
  have hP_symm : P.IsSymm := isSymm_of_posDef_perf hP
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  have hAYL : (A + B * K) * Y = A_YL := by dsimp [A_YL, L]; rw [Matrix.add_mul, Matrix.mul_assoc]
  have hCYL : (C + D * K) * Y = C_YL := by dsimp [C_YL, L]; rw [Matrix.add_mul, Matrix.mul_assoc]
  have hconj_eq : Y * (P - (A + B * K)ᵀ * Q⁻¹ * (A + B * K) - (C + D * K)ᵀ * (C + D * K)) * Y =
      (Y - C_YLᵀ * C_YL) - A_YLᵀ * Q⁻¹ * A_YL := by
    have hYPY : Y * P * Y = Y := by dsimp [Y]; rw [nonsing_inv_mul P hP_det, Matrix.one_mul]
    have hA_term : Y * ((A + B * K)ᵀ * Q⁻¹ * (A + B * K)) * Y = A_YLᵀ * Q⁻¹ * A_YL := by
      have ht : Y * (A + B * K)ᵀ = A_YLᵀ := by rw [← hAYL, transpose_mul, hY_symm.eq]
      calc Y * ((A + B * K)ᵀ * Q⁻¹ * (A + B * K)) * Y
          = (Y * (A + B * K)ᵀ) * Q⁻¹ * ((A + B * K) * Y) := by simp only [Matrix.mul_assoc]
        _ = A_YLᵀ * Q⁻¹ * A_YL := by rw [ht, hAYL]
    have hC_term : Y * ((C + D * K)ᵀ * (C + D * K)) * Y = C_YLᵀ * C_YL := by
      have ht : Y * (C + D * K)ᵀ = C_YLᵀ := by rw [← hCYL, transpose_mul, hY_symm.eq]
      calc Y * ((C + D * K)ᵀ * (C + D * K)) * Y
          = (Y * (C + D * K)ᵀ) * ((C + D * K) * Y) := by simp only [Matrix.mul_assoc]
        _ = C_YLᵀ * C_YL := by rw [ht, hCYL]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hYPY, hA_term, hC_term]
    abel_nf
  have h1 : (P - (A + B * K)ᵀ * Q⁻¹ * (A + B * K) - (C + D * K)ᵀ * (C + D * K)).PosDef ↔
      ((Y - C_YLᵀ * C_YL) - A_YLᵀ * Q⁻¹ * A_YL).PosDef := by
    constructor
    · intro h
      rw [← hconj_eq]
      exact posDef_conj_isSymm_of_isUnit_perf h hY_symm hY_pd.isUnit
    · intro h
      rw [← hconj_eq] at h
      let D₀ := P - (A + B * K)ᵀ * Q⁻¹ * (A + B * K) - (C + D * K)ᵀ * (C + D * K)
      have hPYP : P * (Y * D₀ * Y) * P = D₀ := by
        dsimp [Y]
        calc P * (P⁻¹ * D₀ * P⁻¹) * P
            = (P * P⁻¹) * D₀ * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
          _ = D₀ := by
                rw [mul_nonsing_inv P hP_det, nonsing_inv_mul P hP_det, Matrix.one_mul,
                  Matrix.mul_one]
      change D₀.PosDef
      rw [← hPYP]
      exact posDef_conj_isSymm_of_isUnit_perf h hP_symm hP.isUnit
  have hfb_iff := posDef_fromBlocks_iff_of_posDef₂₂ (Y - C_YLᵀ * C_YL) A_YLᵀ hQ
  simp only [transpose_transpose] at hfb_iff
  rw [h1, ← hfb_iff]
  constructor
  · intro hfb
    have htop : (Y - C_YLᵀ * C_YL).PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      have hsym : (Y - C_YLᵀ * C_YL).IsSymm :=
        hY_symm.sub (isSymm_of_posSemidef_perf (posSemidef_transpose_mul_self_perf C_YL))
      refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym.eq,
        fun x hx ↦ ?_⟩
      have hstar : star x = x := rfl
      rw [hstar]
      have hne : Sum.elim x (0 : n → ℝ) ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 (Sum.inl i))
      simpa [fromBlocks_mulVec, sumElim_dotProduct_sumElim] using hfb.dotProduct_mulVec_pos hne
    have hbot := (posDef_fromBlocks_iff_of_posDef₁₁ htop A_YLᵀ Q).mp (by simpa using hfb)
    simpa [transpose_transpose] using And.intro htop hbot
  · rintro ⟨htop, hbot⟩
    have hfb := (posDef_fromBlocks_iff_of_posDef₁₁ htop A_YLᵀ Q).mpr
      (by simpa [transpose_transpose] using hbot)
    simpa using hfb

/-- Informativity of noisy data for **$\mathcal{H}_2$ control with disturbance input matrix $E$**:
there exist a common matrix $P \succ 0$ and feedback gain $K$ such that
$\mathrm{tr}(E^\top P E) < \gamma^2$ and
$P - (A + B K)^\top P (A + B K) - (C + D K)^\top (C + D K) \succ 0$ for every $(A, B) \in \Sigma$.
-/
def IsInformativeForH2Subspace [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [Fintype p] [Fintype r]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (E : Matrix n r ℝ) (γ : ℝ) : Prop :=
  ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ), P.PosDef ∧ (Eᵀ * P * E).trace < γ ^ 2 ∧
    ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (P - (sys.1 + sys.2 * K)ᵀ * P * (sys.1 + sys.2 * K) -
        (C + D * K)ᵀ * (C + D * K)).PosDef

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.IsInformativeForH2Subspace`. -/
theorem isInformativeForH2Subspace_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [Fintype p] [Fintype r]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (E : Matrix n r ℝ) (γ : ℝ) :
    IsInformativeForH2Subspace X_plus X_minus U_minus Φ C D E γ ↔
      ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ), P.PosDef ∧ (Eᵀ * P * E).trace < γ ^ 2 ∧
        ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
          (P - (sys.1 + sys.2 * K)ᵀ * P * (sys.1 + sys.2 * K) -
            (C + D * K)ᵀ * (C + D * K)).PosDef := Iff.rfl

/-- Informativity of noisy data for standard **$\mathcal{H}_2$ control** ($E = I_n$). -/
def IsInformativeForH2 [Fintype n] [DecidableEq n] [Fintype m] [Fintype T] [Fintype p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) : Prop :=
  IsInformativeForH2Subspace X_plus X_minus U_minus Φ C D (1 : Matrix n n ℝ) γ

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.IsInformativeForH2`. -/
theorem isInformativeForH2_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T] [Fintype p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) :
    IsInformativeForH2 X_plus X_minus U_minus Φ C D γ =
      IsInformativeForH2Subspace X_plus X_minus U_minus Φ C D (1 : Matrix n n ℝ) γ := by rfl

/-- The $(3n + m + p) \times (3n + m + p)$ synthesis LMI block matrix for data-driven
$\mathcal{H}_2$ control. -/
def h2LMIMatrix [Fintype n] [DecidableEq n] [Fintype m] [Fintype T] [DecidableEq p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ p)) ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ p)) ℝ :=
  let G : Matrix (n ⊕ (n ⊕ m)) (n ⊕ p) ℝ := fromRows 0 (fromCols (fromRows Y L) 0)
  fromBlocks
    (fromBlocks (Y - β • 1) 0 0 0 - α • qmiDataMatrix X_plus X_minus U_minus Φ)
    G Gᵀ (outputPivotBlock Y C D L)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.h2LMIMatrix`. -/
theorem h2LMIMatrix_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T] [DecidableEq p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ) :
    h2LMIMatrix X_plus X_minus U_minus Φ C D Y L α β =
      fromBlocks
        (fromBlocks (Y - β • 1) 0 0 0 - α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows 0 (fromCols (fromRows Y L) 0))
        (fromRows 0 (fromCols (fromRows Y L) 0))ᵀ
        (outputPivotBlock Y C D L) := by rfl

/-- **Unconditional sufficiency for data-driven $\mathcal{H}_2$ control**: if $\gamma > 0$,
$Y \succ 0$, `outputPivotBlock Y C D L` is positive definite, `h2LMIMatrix` is positive
semidefinite ($\alpha \ge 0, \beta > 0$), `(fromBlocks Z Eᵀ E Y).PosSemidef`, and
$\mathrm{tr}(Z) < \gamma^2$, then $K := L Y^{-1}$ renders $A + B K$ Schur stable and
`discreteH2Norm (A + B * K) E (C + D * K) < γ` for every $(A, B) \in \Sigma$ (and witnesses
`IsInformativeForH2Subspace`). -/
theorem closedLoop_h2_of_h2LMI [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [Fintype p] [DecidableEq p] [Fintype r]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {C : Matrix p n ℝ} {D : Matrix p m ℝ} {E : Matrix n r ℝ}
    {Y : Matrix n n ℝ} (hY : Y.PosDef) {Z : Matrix r r ℝ} (L : Matrix m n ℝ)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (hLMI : (h2LMIMatrix X_plus X_minus U_minus Φ C D Y L α β).PosSemidef)
    (hpivot : (outputPivotBlock Y C D L).PosDef)
    (hZ_fb : (fromBlocks Z Eᵀ E Y).PosSemidef) (hZ_tr : Z.trace < γ ^ 2) :
    (Y⁻¹).PosDef ∧ (Eᵀ * Y⁻¹ * E).trace < γ ^ 2 ∧
      ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
        (Y⁻¹ - (sys.1 + sys.2 * (L * Y⁻¹))ᵀ * Y⁻¹ * (sys.1 + sys.2 * (L * Y⁻¹)) -
          (C + D * (L * Y⁻¹))ᵀ * (C + D * (L * Y⁻¹))).PosDef ∧
        (sys.1 + sys.2 * (L * Y⁻¹)).IsSchurStable ∧
        discreteH2Norm (sys.1 + sys.2 * (L * Y⁻¹)) E (C + D * (L * Y⁻¹)) < γ := by
  let P : Matrix n n ℝ := Y⁻¹
  let K : Matrix m n ℝ := L * Y⁻¹
  have hP : P.PosDef := hY.inv
  have hY_det : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hPinv : P⁻¹ = Y := nonsing_inv_nonsing_inv Y hY_det
  have hKL : K * P⁻¹ = L := by
    dsimp [K]; rw [hPinv, Matrix.mul_assoc, nonsing_inv_mul Y hY_det, Matrix.mul_one]
  have hZ_diff : (Z - Eᵀ * P * E).PosSemidef := by
    have h := (posSemidef_fromBlocks_iff_of_posDef₂₂ Z Eᵀ hY).mp hZ_fb
    simpa [P] using h
  have htr_P : (Eᵀ * P * E).trace < γ ^ 2 := by
    have hnn := hZ_diff.trace_nonneg
    rw [trace_sub] at hnn
    linarith
  have hschur := (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hpivot).mp hLMI
  rw [quadOver_outputPivotBlock_eq hpivot] at hschur
  let C_YL := C * Y + D * L
  have hS_pd : (Y - C_YLᵀ * C_YL).PosDef := (posDef_outputPivotBlock_iff Y C D L).mp hpivot
  let M_H2 : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    fromBlocks Y 0 0 (-(fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ))
  have hschur_eq : (fromBlocks (Y - β • 1) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) -
        α • qmiDataMatrix X_plus X_minus U_minus Φ) -
      fromBlocks 0 0 0 (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ) =
      M_H2 - α • qmiDataMatrix X_plus X_minus U_minus Φ -
        fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
    simpa [M_H2] using fromBlocks_sub_rearrange Y (β • 1) 0
      (α • qmiDataMatrix X_plus X_minus U_minus Φ)
      (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ)
  rw [hschur_eq] at hschur
  have hY_symm : Y.IsSymm := isSymm_of_posDef_perf hY
  have hSinv_symm : ((Y - C_YLᵀ * C_YL)⁻¹).IsSymm := isSymm_of_posDef_perf hS_pd.inv
  have hM_symm : M_H2.IsSymm := by
    have h2 : (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSinv_symm.eq,
        Matrix.mul_assoc]
    exact isSymm_fromBlocks_iff.mpr ⟨hY_symm, rfl, by simp, h2.neg⟩
  refine ⟨hP, htr_P, fun sys hsys ↦ ?_⟩
  have hZ_mem := (mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ sys.1 sys.2).mp hsys
  rw [mem_qmiSet_iff] at hZ_mem
  have hqmi_pd : (qmiEval M_H2 (fromRows sys.1ᵀ sys.2ᵀ)).PosDef :=
    posDef_qmiEval_of_schur_sub hM_symm hα hβ hschur hZ_mem
  have hqmi_eval_eq : qmiEval M_H2 (fromRows sys.1ᵀ sys.2ᵀ) =
      Y - (sys.1 * Y + sys.2 * L) * (Y - C_YLᵀ * C_YL)⁻¹ * (sys.1 * Y + sys.2 * L)ᵀ :=
    qmiEval_fromBlocks_quad_eq Y Y L (Y - C_YLᵀ * C_YL)⁻¹ sys.1 sys.2
  rw [hqmi_eval_eq] at hqmi_pd
  have hLyap_K : (P - (sys.1 + sys.2 * K)ᵀ * P * (sys.1 + sys.2 * K) -
      (C + D * K)ᵀ * (C + D * K)).PosDef := by
    have hiff := lyap_output_iff_dual_schur hP hY sys.1 sys.2 C D K
    dsimp at hiff
    rw [hKL, hPinv] at hiff
    have hp_inv : P - (sys.1 + sys.2 * K)ᵀ * Y⁻¹ * (sys.1 + sys.2 * K) -
        (C + D * K)ᵀ * (C + D * K) =
        P - (sys.1 + sys.2 * K)ᵀ * P * (sys.1 + sys.2 * K) -
        (C + D * K)ᵀ * (C + D * K) := rfl
    exact hp_inv ▸ hiff.mpr ⟨hS_pd, hqmi_pd⟩
  have hH2 := (isSchurStable_and_discreteH2Norm_lt_iff
    (sys.1 + sys.2 * K) E (C + D * K) hγ).mpr ⟨P, hP, hLyap_K, htr_P⟩
  exact ⟨hLyap_K, hH2.1, hH2.2⟩

/-- **Necessary and sufficient LMI characterization for data-driven $\mathcal{H}_2$ control with
disturbance matrix $E$**: under $\gamma > 0$, $\Phi = \Phi^\top$, $-\Phi_{22} \succ 0$, and
generalized Slater (`[Nonempty n]`), `IsInformativeForH2Subspace` holds if and only if there exist
$Y \succ 0$, symmetric $Z$, $L$, $\alpha \ge 0$, and $\beta > 0$ satisfying the $\mathcal{H}_2$
synthesis LMIs. -/
theorem isInformativeForH2Subspace_iff [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p] [Fintype r]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hSlater : ∃ Z₀ : Matrix (n ⊕ m) n ℝ,
      Z₀ ∈ strictQmiSet (qmiDataMatrix X_plus X_minus U_minus Φ))
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (E : Matrix n r ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsInformativeForH2Subspace X_plus X_minus U_minus Φ C D E γ ↔
      ∃ (Y : Matrix n n ℝ) (Z : Matrix r r ℝ) (L : Matrix m n ℝ) (α β : ℝ),
        Y.PosDef ∧ Z.IsSymm ∧ 0 ≤ α ∧ 0 < β ∧
        (h2LMIMatrix X_plus X_minus U_minus Φ C D Y L α β).PosSemidef ∧
        (outputPivotBlock Y C D L).PosDef ∧
        (fromBlocks Z Eᵀ E Y).PosSemidef ∧ Z.trace < γ ^ 2 := by
  refine ⟨fun ⟨P, K, hP, htr, hall⟩ ↦ ?_,
    fun ⟨Y, Z, L, α, β, hY, _, hα, hβ, hLMI, hpivot, hZ_fb, hZ_tr⟩ ↦ ?_⟩
  · let Y : Matrix n n ℝ := P⁻¹
    let L : Matrix m n ℝ := K * Y
    let Z : Matrix r r ℝ := Eᵀ * P * E
    have hY : Y.PosDef := hP.inv
    have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
    have hYinv : Y⁻¹ = P := nonsing_inv_nonsing_inv P hP_det
    have hZ_symm : Z.IsSymm := by
      have hP_symm := isSymm_of_posDef_perf hP
      dsimp [Z]
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
    have hZ_fb : (fromBlocks Z Eᵀ E Y).PosSemidef := by
      refine (posSemidef_fromBlocks_iff_of_posDef₂₂ Z Eᵀ hY).mpr ?_
      simp only [transpose_transpose, hYinv, Z, sub_self]
      exact PosSemidef.zero
    obtain ⟨sys₀, hsys₀⟩ : (qmiExplainingSystems X_plus X_minus U_minus Φ).Nonempty := by
      obtain ⟨Z₀, hZ₀⟩ := hSlater
      let A₀ : Matrix n n ℝ := fun i j ↦ Z₀ (Sum.inl j) i
      let B₀ : Matrix n m ℝ := fun i u ↦ Z₀ (Sum.inr u) i
      have hZ₀_eq : fromRows A₀ᵀ B₀ᵀ = Z₀ := by ext (j | u) i <;> rfl
      exact ⟨(A₀, B₀), (mem_qmiExplainingSystems_iff _ _ _ _ A₀ B₀).mpr
        (hZ₀_eq.symm ▸ strictQmiSet_subset_qmiSet _ hZ₀)⟩
    have hiff₀ := lyap_output_iff_dual_schur hP hY sys₀.1 sys₀.2 C D K
    dsimp at hiff₀
    rw [hYinv] at hiff₀
    have hS_pd : (Y - (C * Y + D * L)ᵀ * (C * Y + D * L)).PosDef :=
      (hiff₀.mp (hall sys₀ hsys₀)).1
    have hpivot : (outputPivotBlock Y C D L).PosDef :=
      (posDef_outputPivotBlock_iff Y C D L).mpr hS_pd
    let C_YL := C * Y + D * L
    let M_H2 : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
      fromBlocks Y 0 0 (-(fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ))
    have hM_symm : M_H2.IsSymm := by
      have hY_symm := isSymm_of_posDef_perf hY
      have hSinv_symm := isSymm_of_posDef_perf hS_pd.inv
      have h2 : (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ).IsSymm := by
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSinv_symm.eq,
          Matrix.mul_assoc]
      exact isSymm_fromBlocks_iff.mpr ⟨hY_symm, rfl, by simp, h2.neg⟩
    have hM₂₂ : (-M_H2.toBlocks₂₂).PosSemidef := by
      dsimp [M_H2]
      rw [neg_neg]
      have h := hS_pd.inv.posSemidef.mul_mul_conjTranspose_same (fromRows Y L)
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    obtain ⟨hN₂₂, _, hker⟩ :=
      neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix X_plus X_minus U_minus hΦ₂₂
    have himp : ∀ W ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ), (qmiEval M_H2 W).PosDef := by
      refine (forall_mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ
        (fun W ↦ (qmiEval M_H2 W).PosDef)).mp fun sys hsys ↦ ?_
      have hiff := lyap_output_iff_dual_schur hP hY sys.1 sys.2 C D K
      dsimp at hiff
      rw [hYinv] at hiff
      have hschur_sys := (hiff.mp (hall sys hsys)).2
      have hqmi_eq : qmiEval M_H2 (fromRows sys.1ᵀ sys.2ᵀ) =
          Y - (sys.1 * Y + sys.2 * L) * (Y - C_YLᵀ * C_YL)⁻¹ * (sys.1 * Y + sys.2 * L)ᵀ :=
        qmiEval_fromBlocks_quad_eq Y Y L (Y - C_YLᵀ * C_YL)⁻¹ sys.1 sys.2
      rwa [hqmi_eq]
    obtain ⟨α, hα, β, hβ, hpsd⟩ :=
      (strictMatrixSLemma_unbounded_iff hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ)
        hM₂₂ hN₂₂ hker hSlater).mp himp
    refine ⟨Y, Z, L, α, β, hY, hZ_symm, hα, hβ, ?_, hpivot, hZ_fb, htr⟩
    rw [h2LMIMatrix_def]
    refine (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hpivot).mpr ?_
    rw [quadOver_outputPivotBlock_eq hpivot]
    have hschur_eq : (fromBlocks (Y - β • 1) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) -
          α • qmiDataMatrix X_plus X_minus U_minus Φ) -
        fromBlocks 0 0 0 (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ) =
        M_H2 - α • qmiDataMatrix X_plus X_minus U_minus Φ -
          fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
      simpa [M_H2] using fromBlocks_sub_rearrange Y (β • 1) 0
        (α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ)
    rwa [hschur_eq]
  · obtain ⟨hP, htr_P, hall⟩ :=
      closedLoop_h2_of_h2LMI hY L hα hβ hγ hLMI hpivot hZ_fb hZ_tr
    exact ⟨Y⁻¹, L * Y⁻¹, hP, htr_P, fun sys hsys ↦ (hall sys hsys).1⟩

/-- Specialization of `isInformativeForH2Subspace_iff` to $E = I_n$. -/
theorem isInformativeForH2_iff [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hSlater : ∃ Z₀ : Matrix (n ⊕ m) n ℝ,
      Z₀ ∈ strictQmiSet (qmiDataMatrix X_plus X_minus U_minus Φ))
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsInformativeForH2 X_plus X_minus U_minus Φ C D γ ↔
      ∃ (Y Z : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ),
        Y.PosDef ∧ Z.IsSymm ∧ 0 ≤ α ∧ 0 < β ∧
        (h2LMIMatrix X_plus X_minus U_minus Φ C D Y L α β).PosSemidef ∧
        (outputPivotBlock Y C D L).PosDef ∧
        (fromBlocks Z (1 : Matrix n n ℝ) 1 Y).PosSemidef ∧ Z.trace < γ ^ 2 := by
  simpa [IsInformativeForH2, transpose_one] using
    isInformativeForH2Subspace_iff hΦ hΦ₂₂ hSlater C D (1 : Matrix n n ℝ) hγ

/-- Informativity of noisy data for **primal $\mathcal{H}_\infty$ control**: there exist a common
matrix $P \succ 0$ and feedback gain $K$ satisfying $P^{-1} - \gamma^{-2} I_n \succ 0$ and
$P - (A + B K)^\top (P^{-1} - \gamma^{-2} I_n)^{-1} (A + B K) - (C + D K)^\top (C + D K) \succ 0$
for every $(A, B) \in \Sigma$. -/
def IsInformativeForPrimalHInfty [Fintype n] [DecidableEq n] [Fintype m] [Fintype T] [Fintype p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) : Prop :=
  ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ), P.PosDef ∧
    (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧
    ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (P - (sys.1 + sys.2 * K)ᵀ * (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ *
        (sys.1 + sys.2 * K) - (C + D * K)ᵀ * (C + D * K)).PosDef

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.IsInformativeForPrimalHInfty`. -/
theorem isInformativeForPrimalHInfty_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [Fintype p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) :
    IsInformativeForPrimalHInfty X_plus X_minus U_minus Φ C D γ ↔
      ∃ (P : Matrix n n ℝ) (K : Matrix m n ℝ), P.PosDef ∧
        (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧
        ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
          (P - (sys.1 + sys.2 * K)ᵀ * (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ *
            (sys.1 + sys.2 * K) - (C + D * K)ᵀ * (C + D * K)).PosDef := Iff.rfl

/-- The $(3n + m + p) \times (3n + m + p)$ synthesis LMI block matrix for primal
$\mathcal{H}_\infty$ informativity, placing $Y - \gamma^{-2} I_n - \beta I_n$ in the `(1, 1)` block
and `outputPivotBlock Y C D L` in the bottom-right `(n ⊕ p) × (n ⊕ p)` block. -/
noncomputable def primalHInftyLMIMatrix [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [DecidableEq p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (γ α β : ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ p)) ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ p)) ℝ :=
  let G : Matrix (n ⊕ (n ⊕ m)) (n ⊕ p) ℝ := fromRows 0 (fromCols (fromRows Y L) 0)
  fromBlocks
    (fromBlocks (Y - (γ ^ 2)⁻¹ • 1 - β • 1) 0 0 0 - α • qmiDataMatrix X_plus X_minus U_minus Φ)
    G Gᵀ (outputPivotBlock Y C D L)

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.primalHInftyLMIMatrix`. -/
theorem primalHInftyLMIMatrix_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [DecidableEq p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (γ α β : ℝ) :
    primalHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β =
      fromBlocks
        (fromBlocks (Y - (γ ^ 2)⁻¹ • 1 - β • 1) 0 0 0 -
          α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows 0 (fromCols (fromRows Y L) 0))
        (fromRows 0 (fromCols (fromRows Y L) 0))ᵀ
        (outputPivotBlock Y C D L) := by rfl

private lemma primalHInftyRiccati_of_primalHInftyLMI [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {Y : Matrix n n ℝ} (hY : Y.PosDef) (L : Matrix m n ℝ)
    {γ α β : ℝ} (hY_gt : (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (primalHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β).PosSemidef)
    (hpivot : (outputPivotBlock Y C D L).PosDef) :
    (Y⁻¹).PosDef ∧ ((Y⁻¹)⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧
      ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
        (Y⁻¹ - (sys.1 + sys.2 * (L * Y⁻¹))ᵀ *
          ((Y⁻¹)⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ *
          (sys.1 + sys.2 * (L * Y⁻¹)) -
          (C + D * (L * Y⁻¹))ᵀ * (C + D * (L * Y⁻¹))).PosDef := by
  let P : Matrix n n ℝ := Y⁻¹
  let K : Matrix m n ℝ := L * Y⁻¹
  have hP : P.PosDef := hY.inv
  have hY_det : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hPinv : P⁻¹ = Y := nonsing_inv_nonsing_inv Y hY_det
  have hKL : K * P⁻¹ = L := by
    dsimp [K]; rw [hPinv, Matrix.mul_assoc, nonsing_inv_mul Y hY_det, Matrix.mul_one]
  have hPinv_gt : (P⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef := hPinv.symm ▸ hY_gt
  have hS_pd : (Y - (C * Y + D * L)ᵀ * (C * Y + D * L)).PosDef :=
    (posDef_outputPivotBlock_iff Y C D L).mp hpivot
  have hschur := (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hpivot).mp hLMI
  rw [quadOver_outputPivotBlock_eq hpivot] at hschur
  let C_YL := C * Y + D * L
  let Q := Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)
  let M_P : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    fromBlocks Q 0 0 (-(fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ))
  have hschur_eq : (fromBlocks (Q - β • 1) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) -
        α • qmiDataMatrix X_plus X_minus U_minus Φ) -
      fromBlocks 0 0 0 (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ) =
      M_P - α • qmiDataMatrix X_plus X_minus U_minus Φ -
        fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
    simpa [M_P] using fromBlocks_sub_rearrange Q (β • 1) 0
      (α • qmiDataMatrix X_plus X_minus U_minus Φ)
      (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ)
  rw [hschur_eq] at hschur
  have hM_symm : M_P.IsSymm := by
    have hQ_symm := isSymm_of_posDef_perf hY_gt
    have hSinv_symm := isSymm_of_posDef_perf hS_pd.inv
    have h2 : (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSinv_symm.eq,
        Matrix.mul_assoc]
    exact isSymm_fromBlocks_iff.mpr ⟨hQ_symm, rfl, by simp, h2.neg⟩
  refine ⟨hP, hPinv_gt, fun sys hsys ↦ ?_⟩
  have hZ_mem := (mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ sys.1 sys.2).mp hsys
  rw [mem_qmiSet_iff] at hZ_mem
  have hqmi_pd : (qmiEval M_P (fromRows sys.1ᵀ sys.2ᵀ)).PosDef :=
    posDef_qmiEval_of_schur_sub hM_symm hα hβ hschur hZ_mem
  have hqmi_eq : qmiEval M_P (fromRows sys.1ᵀ sys.2ᵀ) =
      Q - (sys.1 * Y + sys.2 * L) * (Y - C_YLᵀ * C_YL)⁻¹ * (sys.1 * Y + sys.2 * L)ᵀ :=
    qmiEval_fromBlocks_quad_eq Q Y L (Y - C_YLᵀ * C_YL)⁻¹ sys.1 sys.2
  rw [hqmi_eq] at hqmi_pd
  have hiff := lyap_output_iff_dual_schur hP hPinv_gt sys.1 sys.2 C D K
  dsimp at hiff
  rw [hKL, hPinv] at hiff
  change (P - (sys.1 + sys.2 * K)ᵀ * (P⁻¹ - (γ ^ 2)⁻¹ • 1)⁻¹ * (sys.1 + sys.2 * K) -
    (C + D * K)ᵀ * (C + D * K)).PosDef
  rw [hPinv]
  exact hiff.mpr ⟨hS_pd, hqmi_pd⟩

/-- **Closed-loop $\mathcal{H}_\infty$ performance of primal $\mathcal{H}_\infty$ LMI solutions**:
if $\gamma > 0$, $Y \succ 0$, $Y - \gamma^{-2} I_n \succ 0$, `(outputPivotBlock Y C D L).PosDef`,
and `(primalHInftyLMIMatrix ...).PosSemidef` ($\alpha \ge 0, \beta > 0$), then $K := L Y^{-1}$
satisfies the primal Riccati inequality, makes $A + B K$ Schur stable, and guarantees
`discreteHInftyNorm (A + B * K) 1 (C + D * K) < γ` for every $(A, B) \in \Sigma$. -/
theorem closedLoop_hInfty_of_primalHInftyLMI [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {Y : Matrix n n ℝ} (hY : Y.PosDef) (L : Matrix m n ℝ)
    {γ α β : ℝ} (hγ : 0 < γ) (hY_gt : (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (primalHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β).PosSemidef)
    (hpivot : (outputPivotBlock Y C D L).PosDef) :
    (Y⁻¹).PosDef ∧ ((Y⁻¹)⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧
      ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
        (Y⁻¹ - (sys.1 + sys.2 * (L * Y⁻¹))ᵀ *
          ((Y⁻¹)⁻¹ - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ *
          (sys.1 + sys.2 * (L * Y⁻¹)) -
          (C + D * (L * Y⁻¹))ᵀ * (C + D * (L * Y⁻¹))).PosDef ∧
        (sys.1 + sys.2 * (L * Y⁻¹)).IsSchurStable ∧
        discreteHInftyNorm (sys.1 + sys.2 * (L * Y⁻¹)) (1 : Matrix n n ℝ)
          (C + D * (L * Y⁻¹)) < γ := by
  obtain ⟨hP, hPinv_gt, hall⟩ :=
    primalHInftyRiccati_of_primalHInftyLMI hY L hY_gt hα hβ hLMI hpivot
  exact ⟨hP, hPinv_gt, fun sys hsys ↦ ⟨hall sys hsys,
    isSchurStable_and_discreteHInftyNorm_one_lt_of_primalBRL hP hγ hPinv_gt (hall sys hsys)⟩⟩

/-- **Necessary and sufficient LMI characterization for primal $\mathcal{H}_\infty$
informativity**: under $\gamma > 0$, $\Phi = \Phi^\top$, $-\Phi_{22} \succ 0$, and generalized
Slater (`[Nonempty n]`), `IsInformativeForPrimalHInfty` holds if and only if there exist
$Y \succ 0$, $L$, $\alpha \ge 0$, and $\beta > 0$ such that $Y - \gamma^{-2} I_n \succ 0$,
`(outputPivotBlock Y C D L).PosDef`, and `(primalHInftyLMIMatrix ...).PosSemidef`. -/
theorem isInformativeForPrimalHInfty_iff [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hSlater : ∃ Z₀ : Matrix (n ⊕ m) n ℝ,
      Z₀ ∈ strictQmiSet (qmiDataMatrix X_plus X_minus U_minus Φ))
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsInformativeForPrimalHInfty X_plus X_minus U_minus Φ C D γ ↔
      ∃ (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ),
        Y.PosDef ∧ (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧ 0 ≤ α ∧ 0 < β ∧
        (primalHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β).PosSemidef ∧
        (outputPivotBlock Y C D L).PosDef := by
  refine ⟨fun ⟨P, K, hP, hPinv_gt, hall⟩ ↦ ?_,
    fun ⟨Y, L, α, β, hY, hY_gt, hα, hβ, hLMI, hpivot⟩ ↦ ?_⟩
  · let Y : Matrix n n ℝ := P⁻¹
    let L : Matrix m n ℝ := K * Y
    have hY : Y.PosDef := hP.inv
    obtain ⟨sys₀, hsys₀⟩ : (qmiExplainingSystems X_plus X_minus U_minus Φ).Nonempty := by
      obtain ⟨Z₀, hZ₀⟩ := hSlater
      let A₀ : Matrix n n ℝ := fun i j ↦ Z₀ (Sum.inl j) i
      let B₀ : Matrix n m ℝ := fun i u ↦ Z₀ (Sum.inr u) i
      have hZ₀_eq : fromRows A₀ᵀ B₀ᵀ = Z₀ := by ext (j | u) i <;> rfl
      exact ⟨(A₀, B₀), (mem_qmiExplainingSystems_iff _ _ _ _ A₀ B₀).mpr
        (hZ₀_eq.symm ▸ strictQmiSet_subset_qmiSet _ hZ₀)⟩
    have hiff₀ := lyap_output_iff_dual_schur hP hPinv_gt sys₀.1 sys₀.2 C D K
    dsimp at hiff₀
    have hS_pd : (Y - (C * Y + D * L)ᵀ * (C * Y + D * L)).PosDef :=
      (hiff₀.mp (hall sys₀ hsys₀)).1
    have hpivot : (outputPivotBlock Y C D L).PosDef :=
      (posDef_outputPivotBlock_iff Y C D L).mpr hS_pd
    let C_YL := C * Y + D * L
    let Q := Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)
    let M_P : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
      fromBlocks Q 0 0 (-(fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ))
    have hM_symm : M_P.IsSymm := by
      have hQ_symm := isSymm_of_posDef_perf hPinv_gt
      have hSinv_symm := isSymm_of_posDef_perf hS_pd.inv
      have h2 : (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ).IsSymm := by
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSinv_symm.eq,
          Matrix.mul_assoc]
      exact isSymm_fromBlocks_iff.mpr ⟨hQ_symm, rfl, by simp, h2.neg⟩
    have hM₂₂ : (-M_P.toBlocks₂₂).PosSemidef := by
      dsimp [M_P]; rw [neg_neg]
      have h := hS_pd.inv.posSemidef.mul_mul_conjTranspose_same (fromRows Y L)
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    obtain ⟨hN₂₂, _, hker⟩ :=
      neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix X_plus X_minus U_minus hΦ₂₂
    have himp : ∀ W ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ), (qmiEval M_P W).PosDef := by
      refine (forall_mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ
        (fun W ↦ (qmiEval M_P W).PosDef)).mp fun sys hsys ↦ ?_
      have hiff := lyap_output_iff_dual_schur hP hPinv_gt sys.1 sys.2 C D K
      dsimp at hiff
      have hschur_sys := (hiff.mp (hall sys hsys)).2
      have hqmi_eq : qmiEval M_P (fromRows sys.1ᵀ sys.2ᵀ) =
          Q - (sys.1 * Y + sys.2 * L) * (Y - C_YLᵀ * C_YL)⁻¹ * (sys.1 * Y + sys.2 * L)ᵀ :=
        qmiEval_fromBlocks_quad_eq Q Y L (Y - C_YLᵀ * C_YL)⁻¹ sys.1 sys.2
      rwa [hqmi_eq]
    obtain ⟨α, hα, β, hβ, hpsd⟩ :=
      (strictMatrixSLemma_unbounded_iff hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ)
        hM₂₂ hN₂₂ hker hSlater).mp himp
    refine ⟨Y, L, α, β, hY, hPinv_gt, hα, hβ, ?_, hpivot⟩
    rw [primalHInftyLMIMatrix_def]
    refine (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hpivot).mpr ?_
    rw [quadOver_outputPivotBlock_eq hpivot]
    have hschur_eq : (fromBlocks (Q - β • 1) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) -
          α • qmiDataMatrix X_plus X_minus U_minus Φ) -
        fromBlocks 0 0 0 (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ) =
        M_P - α • qmiDataMatrix X_plus X_minus U_minus Φ -
          fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 := by
      simpa [M_P] using fromBlocks_sub_rearrange Q (β • 1) 0
        (α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows Y L * (Y - C_YLᵀ * C_YL)⁻¹ * (fromRows Y L)ᵀ)
    rwa [hschur_eq]
  · obtain ⟨hP, hPinv_gt, hall⟩ :=
      closedLoop_hInfty_of_primalHInftyLMI hY L hγ hY_gt hα hβ hLMI hpivot
    exact ⟨Y⁻¹, L * Y⁻¹, hP, hPinv_gt, fun sys hsys ↦ (hall sys hsys).1⟩

/-- Dual-transposed $(3n + m + p) \times (3n + m + p)$ synthesis LMI block matrix for
$\mathcal{H}_\infty$ control, with block-diagonal bottom-right pivot
$\mathrm{diag}(Y - \gamma^{-2} I_n, I_p)$. -/
noncomputable def dualHInftyLMIMatrix [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [DecidableEq p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (γ α β : ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ p)) ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ p)) ℝ :=
  let C_YL := C * Y + D * L
  let G : Matrix (n ⊕ (n ⊕ m)) (n ⊕ p) ℝ :=
    fromRows (fromCols 0 C_YLᵀ) (fromCols (fromRows Y L) 0)
  fromBlocks
    (fromBlocks (Y - β • 1) 0 0 0 - α • qmiDataMatrix X_plus X_minus U_minus Φ)
    G Gᵀ
    (fromBlocks (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)) 0 0 (1 : Matrix p p ℝ))

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.dualHInftyLMIMatrix`. -/
theorem dualHInftyLMIMatrix_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [DecidableEq p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (γ α β : ℝ) :
    dualHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β =
      fromBlocks
        (fromBlocks (Y - β • 1) 0 0 0 - α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows (fromCols 0 (C * Y + D * L)ᵀ) (fromCols (fromRows Y L) 0))
        (fromRows (fromCols 0 (C * Y + D * L)ᵀ) (fromCols (fromRows Y L) 0))ᵀ
        (fromBlocks (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)) 0 0 (1 : Matrix p p ℝ)) := by rfl

/-- Informativity of noisy data for **dual-transposed $\mathcal{H}_\infty$ control**: there exist
$Y \succ 0$ and $K$ such that $Y - \gamma^{-2} I_n \succ 0$ and
$Y - Y (C + D K)^\top (C + D K) Y - (A + B K) Y (Y - \gamma^{-2} I_n)^{-1} Y (A + B K)^\top
\succ 0$ for every $(A, B) \in \Sigma$. -/
def IsInformativeForDualHInfty [Fintype n] [DecidableEq n] [Fintype m] [Fintype T] [Fintype p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) : Prop :=
  ∃ (Y : Matrix n n ℝ) (K : Matrix m n ℝ), Y.PosDef ∧
    (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧
    ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (Y - Y * ((C + D * K)ᵀ * (C + D * K)) * Y -
        (sys.1 + sys.2 * K) * Y * (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ * Y *
          (sys.1 + sys.2 * K)ᵀ).PosDef

/-- Definitional unfolding of `PaperLib.Optimization.MatrixSLemma.IsInformativeForDualHInfty`. -/
theorem isInformativeForDualHInfty_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype T]
    [Fintype p]
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (γ : ℝ) :
    IsInformativeForDualHInfty X_plus X_minus U_minus Φ C D γ ↔
      ∃ (Y : Matrix n n ℝ) (K : Matrix m n ℝ), Y.PosDef ∧
        (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧
        ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
          (Y - Y * ((C + D * K)ᵀ * (C + D * K)) * Y -
            (sys.1 + sys.2 * K) * Y * (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ * Y *
              (sys.1 + sys.2 * K)ᵀ).PosDef := Iff.rfl

private lemma quadOver_dualHInftyPivot_eq [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] [DecidableEq p]
    {Y : Matrix n n ℝ} {γ : ℝ} (hY_gt : (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (L : Matrix m n ℝ) :
    let C_YL := C * Y + D * L
    let G : Matrix (n ⊕ (n ⊕ m)) (n ⊕ p) ℝ :=
      fromRows (fromCols 0 C_YLᵀ) (fromCols (fromRows Y L) 0)
    let Dpiv : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
      fromBlocks (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)) 0 0 (1 : Matrix p p ℝ)
    Dpiv.PosDef ∧
      G * Dpiv⁻¹ * Gᵀ =
        fromBlocks (C_YLᵀ * C_YL) 0 0
          (fromRows Y L * (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ * (fromRows Y L)ᵀ) := by
  intro C_YL G Dpiv
  let Q := Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hY_gt.isUnit
  have hDpiv_pd : Dpiv.PosDef := by
    have h := posDef_fromBlocks_iff_of_posDef₂₂ Q (0 : Matrix n p ℝ) (PosDef.one (n := p) (R := ℝ))
    simp only [Matrix.zero_mul, sub_zero, transpose_zero] at h
    exact h.mpr hY_gt
  have hDpiv_inv : Dpiv⁻¹ = fromBlocks Q⁻¹ 0 0 (1 : Matrix p p ℝ) := by
    refine inv_eq_right_inv ?_
    have hQQ : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hQ_det
    change fromBlocks Q 0 0 1 * fromBlocks Q⁻¹ 0 0 1 = 1
    rw [fromBlocks_multiply]
    simp [hQQ]
  refine ⟨hDpiv_pd, ?_⟩
  dsimp [G]
  change (fromRows (fromCols 0 C_YLᵀ) (fromCols (fromRows Y L) 0)) * Dpiv⁻¹ *
      (fromRows (fromCols 0 C_YLᵀ) (fromCols (fromRows Y L) 0))ᵀ =
    fromBlocks (C_YLᵀ * C_YL) 0 0 (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ)
  rw [hDpiv_inv, fromRows_fromCols_eq_fromBlocks, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

/-- **Unconditional closed-loop $\mathcal{H}_\infty$ performance of `dualHInftyLMIMatrix`**: if
$\gamma > 0$, $Y \succ 0$, $Y - \gamma^{-2} I_n \succ 0$, and
`(dualHInftyLMIMatrix ...).PosSemidef` ($\alpha \ge 0, \beta > 0$), then $K := L Y^{-1}$ renders
$A + B K$ Schur stable and `discreteHInftyNorm (A + B * K) 1 (C + D * K) < γ` for every
$(A, B) \in \Sigma$. -/
theorem closedLoop_hInfty_of_dualHInftyLMI [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ}
    {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {Y : Matrix n n ℝ} (hY : Y.PosDef) (L : Matrix m n ℝ)
    {γ α β : ℝ} (hγ : 0 < γ) (hY_gt : (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef)
    (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (dualHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β).PosSemidef) :
    ∀ sys ∈ qmiExplainingSystems X_plus X_minus U_minus Φ,
      (Y - Y * ((C + D * (L * Y⁻¹))ᵀ * (C + D * (L * Y⁻¹))) * Y -
        (sys.1 + sys.2 * (L * Y⁻¹)) * Y * (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ))⁻¹ * Y *
          (sys.1 + sys.2 * (L * Y⁻¹))ᵀ).PosDef ∧
      (sys.1 + sys.2 * (L * Y⁻¹)).IsSchurStable ∧
      discreteHInftyNorm (sys.1 + sys.2 * (L * Y⁻¹)) (1 : Matrix n n ℝ)
        (C + D * (L * Y⁻¹)) < γ := by
  obtain ⟨hDpiv_pd, hquad⟩ := quadOver_dualHInftyPivot_eq hY_gt C D L
  have hschur := (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hDpiv_pd).mp hLMI
  rw [hquad] at hschur
  let C_YL := C * Y + D * L
  let Q := Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)
  let M_D : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    fromBlocks (Y - C_YLᵀ * C_YL) 0 0 (-(fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ))
  have hschur_eq : (fromBlocks (Y - β • 1) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) -
        α • qmiDataMatrix X_plus X_minus U_minus Φ) -
      fromBlocks (C_YLᵀ * C_YL) 0 0 (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ) =
      M_D - α • qmiDataMatrix X_plus X_minus U_minus Φ -
        fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 :=
    fromBlocks_sub_rearrange Y (β • 1) (C_YLᵀ * C_YL)
      (α • qmiDataMatrix X_plus X_minus U_minus Φ)
      (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ)
  rw [hschur_eq] at hschur
  have hY_symm : Y.IsSymm := isSymm_of_posDef_perf hY
  have hM_symm : M_D.IsSymm := by
    have h1 : (Y - C_YLᵀ * C_YL).IsSymm :=
      hY_symm.sub (isSymm_of_posSemidef_perf (posSemidef_transpose_mul_self_perf C_YL))
    have hQinv_symm := isSymm_of_posDef_perf hY_gt.inv
    have h2 : (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hQinv_symm.eq,
        Matrix.mul_assoc]
    exact isSymm_fromBlocks_iff.mpr ⟨h1, rfl, by simp, h2.neg⟩
  let K : Matrix m n ℝ := L * Y⁻¹
  have hY_det : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hKY : K * Y = L := by
    dsimp [K]; rw [Matrix.mul_assoc, nonsing_inv_mul Y hY_det, Matrix.mul_one]
  intro sys hsys
  have hZ_mem := (mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ sys.1 sys.2).mp hsys
  rw [mem_qmiSet_iff] at hZ_mem
  have hqmi_pd : (qmiEval M_D (fromRows sys.1ᵀ sys.2ᵀ)).PosDef :=
    posDef_qmiEval_of_schur_sub hM_symm hα hβ hschur hZ_mem
  have hAYL : (fromRows sys.1ᵀ sys.2ᵀ)ᵀ * fromRows Y L = (sys.1 + sys.2 * K) * Y := by
    have h1 : (fromRows sys.1ᵀ sys.2ᵀ)ᵀ * fromRows Y L = sys.1 * Y + sys.2 * L := by
      rw [transpose_fromRows, transpose_transpose, transpose_transpose, fromCols_mul_fromRows]
    rw [h1, Matrix.add_mul, Matrix.mul_assoc, hKY]
  have hAYL_t : (fromRows Y L)ᵀ * fromRows sys.1ᵀ sys.2ᵀ = Y * (sys.1 + sys.2 * K)ᵀ := by
    rw [← transpose_transpose ((fromRows Y L)ᵀ * fromRows sys.1ᵀ sys.2ᵀ), transpose_mul,
      transpose_transpose, hAYL, transpose_mul, hY_symm.eq]
  have hCYL_eq : C_YLᵀ * C_YL = Y * ((C + D * K)ᵀ * (C + D * K)) * Y := by
    have h1 : C_YL = (C + D * K) * Y := by
      dsimp [C_YL]; rw [Matrix.add_mul, Matrix.mul_assoc, hKY]
    rw [h1, transpose_mul, hY_symm.eq]
    simp only [Matrix.mul_assoc]
  have hqmi_eq : qmiEval M_D (fromRows sys.1ᵀ sys.2ᵀ) =
      Y - Y * ((C + D * K)ᵀ * (C + D * K)) * Y -
        (sys.1 + sys.2 * K) * Y * Q⁻¹ * Y * (sys.1 + sys.2 * K)ᵀ := by
    dsimp [M_D]; rw [qmiEval_fromBlocks, hCYL_eq]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul]
    have hassoc : (fromRows sys.1ᵀ sys.2ᵀ)ᵀ *
        (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ) * fromRows sys.1ᵀ sys.2ᵀ =
        (sys.1 + sys.2 * K) * Y * Q⁻¹ * Y * (sys.1 + sys.2 * K)ᵀ := by
      calc (fromRows sys.1ᵀ sys.2ᵀ)ᵀ *
            (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ) * fromRows sys.1ᵀ sys.2ᵀ
          = ((fromRows sys.1ᵀ sys.2ᵀ)ᵀ * fromRows Y L) * Q⁻¹ *
              ((fromRows Y L)ᵀ * fromRows sys.1ᵀ sys.2ᵀ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hAYL, hAYL_t]; simp only [Matrix.mul_assoc]
    simp only [hassoc, sub_eq_add_neg]
  rw [hqmi_eq] at hqmi_pd
  have hBRL := isSchurStable_and_discreteHInftyNorm_lt_of_dualTransposedBRL hγ hY_gt hqmi_pd
  exact ⟨hqmi_pd, hBRL.1, hBRL.2⟩

/-- **Necessary and sufficient LMI characterization for dual-transposed $\mathcal{H}_\infty$
informativity**: under $\gamma > 0$, $\Phi = \Phi^\top$, $-\Phi_{22} \succ 0$, and generalized
Slater (`[Nonempty n]`), `IsInformativeForDualHInfty` holds if and only if there exist $Y \succ 0$,
$L$, $\alpha \ge 0$, and $\beta > 0$ such that $Y - \gamma^{-2} I_n \succ 0$ and
`(dualHInftyLMIMatrix ...).PosSemidef`. -/
theorem isInformativeForDualHInfty_iff [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Fintype T] [Fintype p] [DecidableEq p]
    {X_plus X_minus : Matrix n T ℝ} {U_minus : Matrix m T ℝ}
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    (hSlater : ∃ Z₀ : Matrix (n ⊕ m) n ℝ,
      Z₀ ∈ strictQmiSet (qmiDataMatrix X_plus X_minus U_minus Φ))
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsInformativeForDualHInfty X_plus X_minus U_minus Φ C D γ ↔
      ∃ (Y : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ),
        Y.PosDef ∧ (Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)).PosDef ∧ 0 ≤ α ∧ 0 < β ∧
        (dualHInftyLMIMatrix X_plus X_minus U_minus Φ C D Y L γ α β).PosSemidef := by
  refine ⟨fun ⟨Y, K, hY, hY_gt, hall⟩ ↦ ?_,
    fun ⟨Y, L, α, β, hY, hY_gt, hα, hβ, hLMI⟩ ↦ ?_⟩
  · let L : Matrix m n ℝ := K * Y
    let C_YL := C * Y + D * L
    let Q := Y - (γ ^ 2)⁻¹ • (1 : Matrix n n ℝ)
    let M_D : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
      fromBlocks (Y - C_YLᵀ * C_YL) 0 0 (-(fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ))
    have hY_symm : Y.IsSymm := isSymm_of_posDef_perf hY
    have hM_symm : M_D.IsSymm := by
      have h1 : (Y - C_YLᵀ * C_YL).IsSymm :=
        hY_symm.sub (isSymm_of_posSemidef_perf (posSemidef_transpose_mul_self_perf C_YL))
      have hQinv_symm := isSymm_of_posDef_perf hY_gt.inv
      have h2 : (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ).IsSymm := by
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hQinv_symm.eq,
          Matrix.mul_assoc]
      exact isSymm_fromBlocks_iff.mpr ⟨h1, rfl, by simp, h2.neg⟩
    have hM₂₂ : (-M_D.toBlocks₂₂).PosSemidef := by
      dsimp [M_D]; rw [neg_neg]
      have h := hY_gt.inv.posSemidef.mul_mul_conjTranspose_same (fromRows Y L)
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    obtain ⟨hN₂₂, _, hker⟩ :=
      neg_toBlocks₂₂_posSemidef_and_ker_qmiDataMatrix X_plus X_minus U_minus hΦ₂₂
    have himp : ∀ W ∈ qmiSet (qmiDataMatrix X_plus X_minus U_minus Φ), (qmiEval M_D W).PosDef := by
      refine (forall_mem_qmiExplainingSystems_iff X_plus X_minus U_minus Φ
        (fun W ↦ (qmiEval M_D W).PosDef)).mp fun sys hsys ↦ ?_
      have hAYL : (fromRows sys.1ᵀ sys.2ᵀ)ᵀ * fromRows Y L = (sys.1 + sys.2 * K) * Y := by
        dsimp [L]
        rw [transpose_fromRows, transpose_transpose, transpose_transpose, fromCols_mul_fromRows,
          Matrix.add_mul, Matrix.mul_assoc]
      have hAYL_t : (fromRows Y L)ᵀ * fromRows sys.1ᵀ sys.2ᵀ = Y * (sys.1 + sys.2 * K)ᵀ := by
        rw [← transpose_transpose ((fromRows Y L)ᵀ * fromRows sys.1ᵀ sys.2ᵀ), transpose_mul,
          transpose_transpose, hAYL, transpose_mul, hY_symm.eq]
      have hCYL_eq : C_YLᵀ * C_YL = Y * ((C + D * K)ᵀ * (C + D * K)) * Y := by
        have h1 : C_YL = (C + D * K) * Y := by
          dsimp [C_YL, L]; rw [Matrix.add_mul, Matrix.mul_assoc]
        rw [h1, transpose_mul, hY_symm.eq]
        simp only [Matrix.mul_assoc]
      have hqmi_eq : qmiEval M_D (fromRows sys.1ᵀ sys.2ᵀ) =
          Y - Y * ((C + D * K)ᵀ * (C + D * K)) * Y -
            (sys.1 + sys.2 * K) * Y * Q⁻¹ * Y * (sys.1 + sys.2 * K)ᵀ := by
        dsimp [M_D]; rw [qmiEval_fromBlocks, hCYL_eq]
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul]
        have hassoc : (fromRows sys.1ᵀ sys.2ᵀ)ᵀ *
            (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ) * fromRows sys.1ᵀ sys.2ᵀ =
            (sys.1 + sys.2 * K) * Y * Q⁻¹ * Y * (sys.1 + sys.2 * K)ᵀ := by
          calc (fromRows sys.1ᵀ sys.2ᵀ)ᵀ *
                (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ) * fromRows sys.1ᵀ sys.2ᵀ
              = ((fromRows sys.1ᵀ sys.2ᵀ)ᵀ * fromRows Y L) * Q⁻¹ *
                  ((fromRows Y L)ᵀ * fromRows sys.1ᵀ sys.2ᵀ) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hAYL, hAYL_t]; simp only [Matrix.mul_assoc]
        simp only [hassoc, sub_eq_add_neg]
      rw [hqmi_eq]
      exact hall sys hsys
    obtain ⟨α, hα, β, hβ, hpsd⟩ :=
      (strictMatrixSLemma_unbounded_iff hM_symm (isSymm_qmiDataMatrix _ _ _ hΦ)
        hM₂₂ hN₂₂ hker hSlater).mp himp
    obtain ⟨hDpiv_pd, hquad⟩ := quadOver_dualHInftyPivot_eq hY_gt C D L
    refine ⟨Y, L, α, β, hY, hY_gt, hα, hβ, ?_⟩
    rw [dualHInftyLMIMatrix_def]
    refine (posSemidef_fromBlocks_iff_of_posDef₂₂ _ _ hDpiv_pd).mpr ?_
    rw [hquad]
    have hschur_eq : (fromBlocks (Y - β • 1) 0 0 (0 : Matrix (n ⊕ m) (n ⊕ m) ℝ) -
          α • qmiDataMatrix X_plus X_minus U_minus Φ) -
        fromBlocks (C_YLᵀ * C_YL) 0 0 (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ) =
        M_D - α • qmiDataMatrix X_plus X_minus U_minus Φ -
          fromBlocks (β • (1 : Matrix n n ℝ)) 0 0 0 :=
      fromBlocks_sub_rearrange Y (β • 1) (C_YLᵀ * C_YL)
        (α • qmiDataMatrix X_plus X_minus U_minus Φ)
        (fromRows Y L * Q⁻¹ * (fromRows Y L)ᵀ)
    rwa [hschur_eq]
  · exact ⟨Y, L * Y⁻¹, hY, hY_gt, fun sys hsys ↦
      (closedLoop_hInfty_of_dualHInftyLMI hY L hγ hY_gt hα hβ hLMI sys hsys).1⟩

end H2AndHInftySynthesis

end PaperLib.Optimization.MatrixSLemma
