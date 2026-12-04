/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.DualNorm.Basic
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SymmVec

import PaperLib.Analysis.Matrix.KyFanMatrix.TopK
import PaperLib.Analysis.Matrix.VonNeumannTrace
import Mathlib.Basic.Real.Sign

/-!
# Matrix Dual Norms, Ky Fan Norms, and Frobenius Product Bounds

Matrix norms (`Matrix.matrixFrobNorm`, `Matrix.spectralNorm`, `Matrix.nuclearNorm`,
`Matrix.entryMaxNorm`, `Matrix.entryL1Norm`, and `PaperLib.Matrix.kyFanNorm`) on
`Matrix m n ℝ` equipped with the canonical `Matrix.Norms.Frobenius` inner product space structure,
their exact dual-norm formulas under `NormedSpace.dualNorm` (Frobenius self-duality,
nuclear–spectral duality, entrywise max–$\ell_1$ duality, and Ky Fan duality via
`PaperLib.NormedSpace.topKNorm` / `PaperLib.NormedSpace.lInfL1MaxNorm`), exceptional endpoints
(`k = 1` and `k = min |m| |n|`), non-closure of the Ky Fan family under duality for
`1 < k < min |m| |n|`, Frobenius–spectral two-sided ideal bounds, and a private `Fin 3 × Fin 3`
witness at `k = 2`.

## Main declarations

* `PaperLib.Matrix.matrixFrobNorm_real_eq`, `PaperLib.Matrix.matrixFrobNorm_real_eq_sqrt_trace`,
  `PaperLib.Matrix.isNormFun_matrixFrobNorm`, `PaperLib.Matrix.dualNorm_matrixFrobNorm`.
* `PaperLib.Matrix.spectralNorm_eq_l2OpNorm_inst`, `PaperLib.Matrix.isNormFun_spectralNorm`,
  `PaperLib.Matrix.isNormFun_nuclearNorm`, `PaperLib.Matrix.dualNorm_nuclearNorm`,
  `PaperLib.Matrix.dualNorm_spectralNorm`.
* `PaperLib.Matrix.isNormFun_entryMaxNorm`, `PaperLib.Matrix.isNormFun_entryL1Norm`,
  `PaperLib.Matrix.dualNorm_entryMaxNorm`, `PaperLib.Matrix.dualNorm_entryL1Norm`.
* `PaperLib.Matrix.kyFanNorm`, `PaperLib.Matrix.kyFanNorm_def`, `PaperLib.Matrix.kyFanNorm_zero`,
  `PaperLib.Matrix.kyFanNorm_zero_right`, `PaperLib.Matrix.kyFanNorm_neg`,
  `PaperLib.Matrix.kyFanNorm_smul`, `PaperLib.Matrix.kyFanNorm_transpose`,
  `PaperLib.Matrix.kyFanNorm_mono`, `PaperLib.Matrix.isNormFun_kyFanNorm`,
  `PaperLib.Matrix.dualNorm_kyFanNorm`, `PaperLib.Matrix.dualNorm_dualNorm_kyFanNorm`.
* `PaperLib.Matrix.kyFanNorm_one_eq_spectralNorm`, `PaperLib.Matrix.dualNorm_kyFanNorm_one`,
  `PaperLib.Matrix.kyFanNorm_min_card_eq_nuclearNorm`,
  `PaperLib.Matrix.kyFanNorm_eq_nuclearNorm_of_min_card_le`,
  `PaperLib.Matrix.dualNorm_kyFanNorm_min_card`,
  `PaperLib.Matrix.exists_dualNorm_kyFanNorm_ne_kyFanNorm`.
* `PaperLib.Matrix.matrixFrobNorm_mul_le_spectralNorm_mul`,
  `PaperLib.Matrix.matrixFrobNorm_mul_le_mul_spectralNorm`,
  `PaperLib.Matrix.matrixFrobNorm_mul_mul_le`,
  `PaperLib.Matrix.matrixFrobNorm_mul_mul_le_frobenius`.

## References

* K. Fan, *Maximum Properties and Inequalities for the Eigenvalues of Completely Continuous
  Operators*, Proc. Natl. Acad. Sci. **37** (1951), no. 11, 760–766,
  `doi:10.1073/pnas.37.11.760`.
* L. Mirsky, *Symmetric Gauge Functions and Unitarily Invariant Norms*, Quart. J. Math. **11**
  (1960), no. 1, 50–59, `doi:10.1093/qmath/11.1.50`.
* G. A. Watson, *Characterization of the subdifferential of some matrix norms*, Linear Algebra
  Appl. **170** (1992), 33–45, `doi:10.1016/0024-3795(92)90407-2`.
* R. Bhatia, *Matrix Analysis*, Springer, New York, 1997, `doi:10.1007/978-1-4612-0653-8`.
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix
open PaperLib.NormedSpace

/-! ### 1. Real Matrix Frobenius, Spectral, Nuclear, Entrywise Max, and Entrywise `ℓ₁` Norms -/

section BasicMatrixNorms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Explicit square-root entrywise formula for `Matrix.matrixFrobNorm` on real matrices. -/
theorem matrixFrobNorm_real_eq (A : Matrix m n ℝ) :
    matrixFrobNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
  rw [matrixFrobNorm_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]

/-- Trace formula `matrixFrobNorm A = √(Aᵀ * A).trace` for real matrices. -/
theorem matrixFrobNorm_real_eq_sqrt_trace (A : Matrix m n ℝ) :
    matrixFrobNorm A = Real.sqrt (Aᵀ * A).trace := by
  rw [← Real.sqrt_sq (matrixFrobNorm_nonneg A), matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]

/-- `Matrix.matrixFrobNorm` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_matrixFrobNorm :
    IsNormFun (matrixFrobNorm : Matrix m n ℝ → ℝ) :=
  ⟨matrixFrobNorm_nonneg, fun _ ↦ matrixFrobNorm_eq_zero_iff,
    fun c A ↦ by rw [matrixFrobNorm_smul, Real.norm_eq_abs], matrixFrobNorm_add_le⟩

/-- Self-duality of the Frobenius norm under the Frobenius inner product. -/
theorem dualNorm_matrixFrobNorm (X : Matrix m n ℝ) :
    dualNorm (matrixFrobNorm : Matrix m n ℝ → ℝ) X = matrixFrobNorm X := by
  have hub : ∀ Y ∈ normUnitBall (matrixFrobNorm : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ matrixFrobNorm X := by
    intro Y hY
    calc ⟪X, Y⟫_ℝ ≤ ‖X‖ * ‖Y‖ := real_inner_le_norm X Y
      _ = matrixFrobNorm X * matrixFrobNorm Y := by
          rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
      _ ≤ matrixFrobNorm X * 1 :=
          mul_le_mul_of_nonneg_left (mem_normUnitBall_iff.mp hY)
            (matrixFrobNorm_nonneg X)
      _ = matrixFrobNorm X := mul_one _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (matrixFrobNorm : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, matrixFrobNorm_zero]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (matrixFrobNorm : Matrix m n ℝ → ℝ)) :=
    ⟨matrixFrobNorm X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · by_cases hX : X = 0
    · subst hX; simp
    · have hpos : 0 < matrixFrobNorm X :=
        lt_of_le_of_ne (matrixFrobNorm_nonneg X) (Ne.symm (mt matrixFrobNorm_eq_zero_iff.mp hX))
      let Y : Matrix m n ℝ := (matrixFrobNorm X)⁻¹ • X
      have hY_ball : Y ∈ normUnitBall (matrixFrobNorm : Matrix m n ℝ → ℝ) := by
        rw [mem_normUnitBall_iff, matrixFrobNorm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hdot : ⟪X, Y⟫_ℝ = matrixFrobNorm X := by
        dsimp only [Y]
        rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          ← matrixFrobNorm_eq_frobenius_norm, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      rw [← hdot, dualNorm_def]
      exact le_csSup hbdd ⟨Y, hY_ball, rfl⟩

/-- `Matrix.spectralNorm` coincides with `@Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm`. -/
theorem spectralNorm_eq_l2OpNorm_inst [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm A = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  spectralNorm_eq_l2OpNorm A

/-- `Matrix.spectralNorm` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_spectralNorm [DecidableEq n] :
    IsNormFun (spectralNorm : Matrix m n ℝ → ℝ) :=
  ⟨spectralNorm_nonneg, fun _ ↦ spectralNorm_eq_zero_iff _, spectralNorm_smul,
    spectralNorm_add_le⟩

/-- `Matrix.nuclearNorm` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_nuclearNorm [DecidableEq n] :
    IsNormFun (nuclearNorm : Matrix m n ℝ → ℝ) :=
  ⟨nuclearNorm_nonneg, fun _ ↦ nuclearNorm_eq_zero_iff, nuclearNorm_smul, nuclearNorm_add_le⟩

private lemma exists_rankOne_inner_eq_spectralNorm [DecidableEq n] {X : Matrix m n ℝ}
    (hX : X ≠ 0) :
    ∃ (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪X, Matrix.vecMulVec u.ofLp v.ofLp⟫_ℝ = spectralNorm X := by
  have hmn : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ n) ∧
      1 ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := by
    by_contra h
    rw [not_and_or, not_le, Nat.lt_one_iff, not_le, Nat.lt_one_iff, finrank_euclideanSpace,
      finrank_euclideanSpace, Fintype.card_eq_zero_iff, Fintype.card_eq_zero_iff] at h
    rcases h with hn | hm
    · exact hX (by ext i j; exact isEmptyElim j)
    · exact hX (by ext i; exact isEmptyElim i)
  obtain ⟨u₀, v₀, hu₀, hv₀, huv⟩ :=
    X.toEuclideanLin.exists_orthonormal_sum_inner_eq_kyFanSum (k := 1) hmn.1 hmn.2
  refine ⟨u₀ 0, v₀ 0, hu₀.1 0, hv₀.1 0, ?_⟩
  have hinner : ⟪X, Matrix.vecMulVec (u₀ 0).ofLp (v₀ 0).ofLp⟫_ℝ =
      ⟪u₀ 0, X.toEuclideanLin (v₀ 0)⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.vecMulVec_apply, toEuclideanLin,
      toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner]
  have hsum : ⟪u₀ 0, X.toEuclideanLin (v₀ 0)⟫_ℝ = X.toEuclideanLin.kyFanSum 1 := by
    simpa only [Fin.sum_univ_one, RCLike.ofReal_real_eq_id, id_eq] using huv
  rw [hsum, LinearMap.kyFanSum_def, Finset.range_one, Finset.sum_singleton, ← singularValue_def,
    singularValue_zero_eq_spectralNorm]

/-- Dual of the matrix nuclear norm under the Frobenius inner product is the spectral norm. -/
theorem dualNorm_nuclearNorm [DecidableEq n] (X : Matrix m n ℝ) :
    dualNorm (nuclearNorm : Matrix m n ℝ → ℝ) X = spectralNorm X := by
  have hub : ∀ Y ∈ normUnitBall (nuclearNorm : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ spectralNorm X := by
    intro Y hY
    rw [frobenius_real_inner_eq_sum_mul]
    have htr : ∑ i : m, ∑ j : n, X i j * Y i j = (Xᵀ * Y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [htr]
    calc (Xᵀ * Y).trace ≤ |(Xᵀ * Y).trace| := le_abs_self _
      _ ≤ @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X *
            nuclearNorm Y := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm X Y
      _ = spectralNorm X * nuclearNorm Y := by rw [← spectralNorm_eq_l2OpNorm_inst]
      _ ≤ spectralNorm X * 1 :=
          mul_le_mul_of_nonneg_left (mem_normUnitBall_iff.mp hY) (spectralNorm_nonneg X)
      _ = spectralNorm X := mul_one _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (nuclearNorm : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, nuclearNorm_zero]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (nuclearNorm : Matrix m n ℝ → ℝ)) :=
    ⟨spectralNorm X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · by_cases hX : X = 0
    · subst hX; simp
    · obtain ⟨u, v, hu, hv, hdot⟩ := exists_rankOne_inner_eq_spectralNorm hX
      let Y : Matrix m n ℝ := Matrix.vecMulVec u.ofLp v.ofLp
      have hY_ball : Y ∈ normUnitBall (nuclearNorm : Matrix m n ℝ → ℝ) := by
        rw [mem_normUnitBall_iff, nuclearNorm_vecMulVec, WithLp.toLp_ofLp,
          WithLp.toLp_ofLp, hu, hv, mul_one]
      rw [← hdot, dualNorm_def]
      exact le_csSup hbdd ⟨Y, hY_ball, rfl⟩

/-- Dual of the matrix spectral norm under the Frobenius inner product is the nuclear norm. -/
theorem dualNorm_spectralNorm [DecidableEq n] (X : Matrix m n ℝ) :
    dualNorm (spectralNorm : Matrix m n ℝ → ℝ) X = nuclearNorm X := by
  have hub : ∀ Y ∈ normUnitBall (spectralNorm : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ nuclearNorm X := by
    intro Y hY
    rw [frobenius_real_inner_eq_sum_mul]
    have htr : ∑ i : m, ∑ j : n, X i j * Y i j = (Yᵀ * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm (X i j) (Y i j)
    rw [htr]
    calc (Yᵀ * X).trace ≤ |(Yᵀ * X).trace| := le_abs_self _
      _ ≤ @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Y *
            nuclearNorm X := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Y X
      _ = spectralNorm Y * nuclearNorm X := by rw [← spectralNorm_eq_l2OpNorm_inst]
      _ ≤ 1 * nuclearNorm X :=
          mul_le_mul_of_nonneg_right (mem_normUnitBall_iff.mp hY) (nuclearNorm_nonneg X)
      _ = nuclearNorm X := one_mul _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (spectralNorm : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, spectralNorm_zero]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (spectralNorm : Matrix m n ℝ → ℝ)) :=
    ⟨nuclearNorm X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · obtain ⟨G, hG_op, hG_tr⟩ := exists_polar_factor_trace_eq X
    have hG_ball : G ∈ normUnitBall (spectralNorm : Matrix m n ℝ → ℝ) := by
      rw [mem_normUnitBall_iff, spectralNorm_eq_l2OpNorm_inst]
      exact hG_op
    have hdot : ⟪X, G⟫_ℝ = nuclearNorm X := by
      rw [frobenius_real_inner_eq_sum_mul]
      have htr : ∑ i : m, ∑ j : n, X i j * G i j = (Gᵀ * X).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm (X i j) (G i j)
      rw [htr, hG_tr]
    rw [← hdot, dualNorm_def]
    exact le_csSup hbdd ⟨G, hG_ball, rfl⟩

end BasicMatrixNorms

section EntryMaxNormFun

/-- `Matrix.entryMaxNorm` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_entryMaxNorm {m n : Type*} [Finite m] [Finite n] :
    IsNormFun (entryMaxNorm : Matrix m n ℝ → ℝ) :=
  ⟨entryMaxNorm_nonneg, entryMaxNorm_eq_zero_iff, entryMaxNorm_smul, entryMaxNorm_add_le⟩

end EntryMaxNormFun

section BasicMatrixNormsEntryL1

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `Matrix.entryL1Norm` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_entryL1Norm :
    IsNormFun (entryL1Norm : Matrix m n ℝ → ℝ) :=
  ⟨entryL1Norm_nonneg, fun _ ↦ entryL1Norm_eq_zero_iff _, entryL1Norm_smul, entryL1Norm_add_le⟩

/-- Dual of `Matrix.entryMaxNorm` under the Frobenius inner product is `Matrix.entryL1Norm`. -/
theorem dualNorm_entryMaxNorm (X : Matrix m n ℝ) :
    dualNorm (entryMaxNorm : Matrix m n ℝ → ℝ) X = entryL1Norm X := by
  have hub : ∀ Y ∈ normUnitBall (entryMaxNorm : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ entryL1Norm X := by
    intro Y hY
    have hle : ∀ i j, |Y i j| ≤ 1 :=
      ((entryMaxNorm_le_iff Y).mp (mem_normUnitBall_iff.mp hY)).2
    rw [frobenius_real_inner_eq_sum_mul, entryL1Norm_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc X i j * Y i j ≤ |X i j * Y i j| := le_abs_self _
      _ = |X i j| * |Y i j| := abs_mul _ _
      _ ≤ |X i j| * 1 := mul_le_mul_of_nonneg_left (hle i j) (abs_nonneg _)
      _ = |X i j| := mul_one _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (entryMaxNorm : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, entryMaxNorm_zero]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (entryMaxNorm : Matrix m n ℝ → ℝ)) :=
    ⟨entryL1Norm X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · let Y : Matrix m n ℝ := Matrix.of fun i j ↦ Real.sign (X i j)
    have hY_ball : Y ∈ normUnitBall (entryMaxNorm : Matrix m n ℝ → ℝ) := by
      rw [mem_normUnitBall_iff, entryMaxNorm_le_iff]
      refine ⟨zero_le_one, fun i j ↦ ?_⟩
      rcases Real.sign_apply_eq (X i j) with hs | hs | hs <;> simp [Y, hs]
    have hdot : ⟪X, Y⟫_ℝ = entryL1Norm X := by
      rw [frobenius_real_inner_eq_sum_mul, entryL1Norm_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (X i j) 0 with hneg | hzero | hpos
      · simp [Y, Real.sign_of_neg hneg, abs_of_neg hneg]
      · simp [Y, hzero]
      · simp [Y, Real.sign_of_pos hpos, abs_of_pos hpos]
    rw [← hdot, dualNorm_def]
    exact le_csSup hbdd ⟨Y, hY_ball, rfl⟩

/-- Dual of `Matrix.entryL1Norm` under the Frobenius inner product is `Matrix.entryMaxNorm`. -/
theorem dualNorm_entryL1Norm (X : Matrix m n ℝ) :
    dualNorm (entryL1Norm : Matrix m n ℝ → ℝ) X = entryMaxNorm X := by
  have hub : ∀ Y ∈ normUnitBall (entryL1Norm : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ entryMaxNorm X := by
    intro Y hY
    rw [frobenius_real_inner_eq_sum_mul]
    calc ∑ i : m, ∑ j : n, X i j * Y i j
        ≤ ∑ i : m, ∑ j : n, |X i j| * |Y i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i : m, ∑ j : n, entryMaxNorm X * |Y i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (abs_entry_le_entryMaxNorm X i j) (abs_nonneg _)
      _ = entryMaxNorm X * entryL1Norm Y := by
          rw [entryL1Norm_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ entryMaxNorm X * 1 :=
          mul_le_mul_of_nonneg_left (mem_normUnitBall_iff.mp hY) (entryMaxNorm_nonneg X)
      _ = entryMaxNorm X := mul_one _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (entryL1Norm : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, entryL1Norm_zero]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (entryL1Norm : Matrix m n ℝ → ℝ)) :=
    ⟨entryMaxNorm X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · rcases isEmpty_or_nonempty m with hm | hm
    · have hX0 : X = 0 := by ext i; exact isEmptyElim i
      subst hX0; simp
    rcases isEmpty_or_nonempty n with hn | hn
    · have hX0 : X = 0 := by ext i j; exact isEmptyElim j
      subst hX0; simp
    classical
    obtain ⟨i₀, j₀, hmax⟩ := exists_abs_entry_eq_entryMaxNorm X
    let Y : Matrix m n ℝ := Matrix.single i₀ j₀ (if 0 ≤ X i₀ j₀ then 1 else -1)
    have hY_ball : Y ∈ normUnitBall (entryL1Norm : Matrix m n ℝ → ℝ) := by
      rw [mem_normUnitBall_iff, entryL1Norm_def]
      have hsum_eq : (∑ i : m, ∑ j : n, |Y i j|) = |Y i₀ j₀| := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · intro j _ hj; simp [Y, hj.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by simp [Y, hi.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_eq]
      dsimp only [Y]
      rw [Matrix.single_apply_same]
      split_ifs <;> norm_num
    have hdot : ⟪X, Y⟫_ℝ = entryMaxNorm X := by
      rw [frobenius_real_inner_eq_sum_mul, ← hmax]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · dsimp only [Y]
          rw [Matrix.single_apply_same]
          split_ifs with hx
          · rw [mul_one, abs_of_nonneg hx]
          · rw [mul_neg_one, abs_of_neg (not_le.mp hx)]
        · intro j _ hj; simp [Y, hj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [Y, hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hdot, dualNorm_def]
    exact le_csSup hbdd ⟨Y, hY_ball, rfl⟩

end BasicMatrixNormsEntryL1

/-! ### 2. Ky Fan `k`-Norms, Duality, and Exceptional / Non-Closure Theorems -/

section KyFanNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The **Ky Fan `k`-norm** `σ₀(A) + ⋯ + σₖ₋₁(A)` of a real matrix `A : Matrix m n ℝ`. -/
def kyFanNorm [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) : ℝ :=
  LinearMap.kyFanSum A.toEuclideanLin k

/-- Definitional expansion of `PaperLib.Matrix.kyFanNorm`. -/
theorem kyFanNorm_def [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) :
    kyFanNorm k A = LinearMap.kyFanSum A.toEuclideanLin k := by
  rw [kyFanNorm]

/-- Singular-value range sum formula for `PaperLib.Matrix.kyFanNorm`. -/
theorem kyFanNorm_eq_sum_singularValues [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) :
    kyFanNorm k A = ∑ i ∈ Finset.range k, A.toEuclideanLin.singularValues i := by
  rw [kyFanNorm_def, LinearMap.kyFanSum_def]

/-- Nonnegativity of `PaperLib.Matrix.kyFanNorm`. -/
theorem kyFanNorm_nonneg [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) : 0 ≤ kyFanNorm k A :=
  A.toEuclideanLin.kyFanSum_nonneg k

@[simp, grind =] theorem kyFanNorm_zero [DecidableEq n] (k : ℕ) :
    kyFanNorm k (0 : Matrix m n ℝ) = 0 := by
  rw [kyFanNorm_def, map_zero, LinearMap.kyFanSum_zero_left]

@[simp, grind =] theorem kyFanNorm_zero_right [DecidableEq n] (A : Matrix m n ℝ) :
    kyFanNorm 0 A = 0 := by
  rw [kyFanNorm_def, LinearMap.kyFanSum_zero_right]

@[simp, grind =] theorem kyFanNorm_neg [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) :
    kyFanNorm k (-A) = kyFanNorm k A := by
  rw [kyFanNorm_def, kyFanNorm_def, map_neg, LinearMap.kyFanSum_neg]

@[simp, grind =] theorem kyFanNorm_smul [DecidableEq n] (k : ℕ) (c : ℝ) (A : Matrix m n ℝ) :
    kyFanNorm k (c • A) = |c| * kyFanNorm k A := by
  rw [kyFanNorm_def, kyFanNorm_def, map_smul, LinearMap.kyFanSum_smul, Real.norm_eq_abs]

@[simp, grind =] theorem kyFanNorm_transpose [DecidableEq m] [DecidableEq n]
    (k : ℕ) (A : Matrix m n ℝ) : kyFanNorm k Aᵀ = kyFanNorm k A := by
  rw [kyFanNorm_def, kyFanNorm_def, ← conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.kyFanSum_adjoint]

/-- Triangle inequality for `PaperLib.Matrix.kyFanNorm`. -/
theorem kyFanNorm_add_le [DecidableEq n] (k : ℕ) (A B : Matrix m n ℝ) :
    kyFanNorm k (A + B) ≤ kyFanNorm k A + kyFanNorm k B := by
  rw [kyFanNorm_def, kyFanNorm_def, kyFanNorm_def, map_add]
  exact A.toEuclideanLin.kyFanSum_add_le B.toEuclideanLin k

/-- Monotonicity of `PaperLib.Matrix.kyFanNorm` in `k`. -/
@[gcongr] theorem kyFanNorm_mono [DecidableEq n] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (A : Matrix m n ℝ) :
    kyFanNorm k₁ A ≤ kyFanNorm k₂ A :=
  A.toEuclideanLin.kyFanSum_mono hk

/-- At `k = 1`, `kyFanNorm 1 A` equals `spectralNorm A`. -/
theorem kyFanNorm_one_eq_spectralNorm [DecidableEq n] (A : Matrix m n ℝ) :
    kyFanNorm 1 A = spectralNorm A := by
  rw [kyFanNorm_eq_sum_singularValues, Finset.range_one, Finset.sum_singleton, ← singularValue_def,
    singularValue_zero_eq_spectralNorm]

/-- For `k ≥ min (Fintype.card m) (Fintype.card n)`, `kyFanNorm k A` equals `nuclearNorm A`. -/
theorem kyFanNorm_eq_nuclearNorm_of_min_card_le [DecidableEq n] {k : ℕ}
    (hk : min (Fintype.card m) (Fintype.card n) ≤ k) (A : Matrix m n ℝ) :
    kyFanNorm k A = nuclearNorm A := by
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ k := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (le_min A.rank_le_card_height A.rank_le_card_width).trans hk
  rw [kyFanNorm_def, A.toEuclideanLin.kyFanSum_eq_nuclear hrank, nuclearNorm_def]

/-- At `k = min (Fintype.card m) (Fintype.card n)`, `kyFanNorm k A` equals `nuclearNorm A`. -/
theorem kyFanNorm_min_card_eq_nuclearNorm [DecidableEq n] (A : Matrix m n ℝ) :
    kyFanNorm (min (Fintype.card m) (Fintype.card n)) A = nuclearNorm A :=
  kyFanNorm_eq_nuclearNorm_of_min_card_le le_rfl A

/-- Every Ky Fan `k`-norm is bounded above by the nuclear norm. -/
theorem kyFanNorm_le_nuclearNorm [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) :
    kyFanNorm k A ≤ nuclearNorm A := by
  rcases le_total k (min (Fintype.card m) (Fintype.card n)) with hk | hk
  · exact (kyFanNorm_mono hk A).trans_eq (kyFanNorm_min_card_eq_nuclearNorm A)
  · exact (kyFanNorm_eq_nuclearNorm_of_min_card_le hk A).le

/-- Definiteness of `PaperLib.Matrix.kyFanNorm k` for `1 ≤ k`. -/
theorem kyFanNorm_eq_zero_iff [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) {A : Matrix m n ℝ} :
    kyFanNorm k A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ kyFanNorm_zero k⟩
  rw [← spectralNorm_eq_zero_iff, ← kyFanNorm_one_eq_spectralNorm]
  exact le_antisymm (h ▸ kyFanNorm_mono hk A) (kyFanNorm_nonneg 1 A)

/-- For `1 ≤ k`, `kyFanNorm k` satisfies `NormedSpace.IsNormFun` on `Matrix m n ℝ`. -/
theorem isNormFun_kyFanNorm [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) :
    IsNormFun (kyFanNorm k : Matrix m n ℝ → ℝ) :=
  ⟨kyFanNorm_nonneg k, fun _ ↦ kyFanNorm_eq_zero_iff hk, kyFanNorm_smul k, kyFanNorm_add_le k⟩

private lemma kyFanNorm_eq_topKNorm_singularValues [DecidableEq n] (k : ℕ) (A : Matrix m n ℝ) :
    kyFanNorm k A =
      PaperLib.NormedSpace.topKNorm k
        (WithLp.toLp 2 fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
          A.toEuclideanLin.singularValues i) := by
  let p := min (Fintype.card m) (Fintype.card n)
  let σ : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦ A.toEuclideanLin.singularValues i
  have hanti : Antitone fun j : Fin (Fintype.card (Fin p)) ↦
      |σ (Fin.cast (Fintype.card_fin p) j)| := by
    intro a b hab
    simp only [σ, abs_of_nonneg (A.toEuclideanLin.singularValues_nonneg _)]
    exact A.toEuclideanLin.singularValues_antitone hab
  rw [PaperLib.NormedSpace.topKNorm_eq_sum_of_antitone k σ (finCongr (Fintype.card_fin p)) hanti]
  have hcast :
      (∑ j : Fin (min k (Fintype.card (Fin p))),
          |σ ((finCongr (Fintype.card_fin p))
            (Fin.castLE (min_le_right k (Fintype.card (Fin p))) j))|) =
        ∑ i ∈ Finset.range (min k p), A.toEuclideanLin.singularValues i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j ↦ ?_
    simp [σ, abs_of_nonneg (A.toEuclideanLin.singularValues_nonneg _)]
  rw [hcast, kyFanNorm_eq_sum_singularValues]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left k p))
    fun i hik hi ↦ ?_).symm
  simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hik hi
  rcases le_or_gt (Fintype.card m) i with hm | hm
  · exact A.toEuclideanLin.singularValues_of_finrank_le_right
      (by simpa [finrank_euclideanSpace] using hm)
  · have hp : p ≤ i := hi hik
    exact A.toEuclideanLin.singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using show Fintype.card n ≤ i by omega)

private lemma lInfL1MaxNorm_singularValues_eq [DecidableEq n] (k : ℕ) (X : Matrix m n ℝ) :
    PaperLib.NormedSpace.lInfL1MaxNorm k
        (WithLp.toLp 2 fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
          X.toEuclideanLin.singularValues i) =
      max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X) := by
  let p := min (Fintype.card m) (Fintype.card n)
  let σ : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦ X.toEuclideanLin.singularValues i
  rw [PaperLib.NormedSpace.lInfL1MaxNorm_def]
  have hsum : ∑ i : Fin p, |σ i| = nuclearNorm X := by
    have hcongr : ∑ i : Fin p, |σ i| = kyFanNorm p X := by
      rw [kyFanNorm_eq_sum_singularValues, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [σ, abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg _)]
    rw [hcongr, kyFanNorm_min_card_eq_nuclearNorm]
  have hfold : (Finset.univ.fold max 0 fun i : Fin p ↦ |σ i|) = spectralNorm X := by
    rcases Nat.eq_zero_or_pos p with hp0 | hppos
    · have hX : X = 0 := by
        have hmn : IsEmpty m ∨ IsEmpty n := by
          rw [← Fintype.card_eq_zero_iff, ← Fintype.card_eq_zero_iff]; omega
        rcases hmn with hm | hn
        · ext i; exact isEmptyElim i
        · ext i j; exact isEmptyElim j
      subst hX
      have hempty : (Finset.univ : Finset (Fin p)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i _ ↦
          Nat.not_lt_zero _ (by rw [← hp0]; exact i.isLt)
      rw [hempty, Finset.fold_empty, spectralNorm_zero]
    · refine le_antisymm ((Finset.fold_max_le _).mpr ⟨spectralNorm_nonneg X, fun i _ ↦ ?_⟩) ?_
      · simp only [σ, abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg _)]
        exact (X.toEuclideanLin.singularValues_antitone (Nat.zero_le _)).trans_eq
          (by rw [← singularValue_def, singularValue_zero_eq_spectralNorm])
      · have h0 := ((Finset.fold_max_le (Finset.univ.fold max 0 fun i : Fin p ↦ |σ i|)).mp
          le_rfl).2 ⟨0, hppos⟩ (Finset.mem_univ _)
        have h0_eq : |σ ⟨0, hppos⟩| = spectralNorm X := by
          simp only [σ, ← singularValue_def, singularValue_zero_eq_spectralNorm]
          exact abs_of_nonneg (spectralNorm_nonneg X)
        exact h0_eq ▸ h0
  rw [hsum, hfold]

private lemma singularValues_submatrix_equiv {m' n' : Type*} [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (X : Matrix m n ℝ) :
    (X.submatrix e₁ e₂).toEuclideanLin.singularValues = X.toEuclideanLin.singularValues := by
  classical
  let U := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ e₁.symm
  let V := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ e₂
  have hcomp : toEuclideanLin (X.submatrix e₁ e₂) =
      U.toLinearEquiv.toLinearMap ∘ₗ toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap := by
    ext x i
    simp only [U, V, LinearMap.comp_apply, toEuclideanLin, toLpLin_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, mulVec, dotProduct, submatrix_apply]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp).trans
      (Equiv.sum_comp e₂ fun j ↦ X (e₁ i) j * x.ofLp (e₂.symm j))
  have hV_adj : V.symm.toLinearEquiv.toLinearMap =
      LinearMap.adjoint V.toLinearEquiv.toLinearMap :=
    (LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
      change ⟪V.symm x, y⟫_ℝ = ⟪x, V y⟫_ℝ
      simpa only [LinearIsometryEquiv.apply_symm_apply] using (V.inner_map_map (V.symm x) y).symm
  have h1 : ∀ x, ‖(U.toLinearEquiv.toLinearMap ∘ₗ
      (toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap)) x‖ =
      ‖(toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap) x‖ := fun _ ↦ U.norm_map _
  have h2 : ∀ y, ‖(LinearMap.adjoint V.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.adjoint (toEuclideanLin X)) y‖ =
      ‖LinearMap.adjoint (toEuclideanLin X) y‖ := fun y ↦ by
    rw [LinearMap.comp_apply, ← hV_adj]; exact V.symm.norm_map _
  rw [hcomp, LinearMap.singularValues_eq_of_norm_apply_eq h1, ← LinearMap.singularValues_adjoint,
    LinearMap.adjoint_comp, LinearMap.singularValues_eq_of_norm_apply_eq h2,
    LinearMap.singularValues_adjoint]

/-- **Matrix Ky Fan dual-norm theorem**: for `1 ≤ k`,
`dualNorm (kyFanNorm k) X = max (k⁻¹ * nuclearNorm X) (spectralNorm X)`. -/
theorem dualNorm_kyFanNorm [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) (X : Matrix m n ℝ) :
    dualNorm (kyFanNorm k : Matrix m n ℝ → ℝ) X =
      max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X) := by
  have hub : ∀ Y ∈ normUnitBall (kyFanNorm k : Matrix m n ℝ → ℝ),
      ⟪X, Y⟫_ℝ ≤ max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X) := by
    intro Y hY
    let p := min (Fintype.card m) (Fintype.card n)
    let σX : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 fun i : Fin p ↦ X.toEuclideanLin.singularValues i
    let σY : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 fun i : Fin p ↦ Y.toEuclideanLin.singularValues i
    have hY_topK : PaperLib.NormedSpace.topKNorm k σY ≤ 1 := by
      rw [← kyFanNorm_eq_topKNorm_singularValues k Y]
      exact mem_normUnitBall_iff.mp hY
    have htr : ⟪X, Y⟫_ℝ ≤ |(Xᵀ * Y).trace| := by
      rw [frobenius_real_inner_eq_sum_mul]
      have heq : ∑ i : m, ∑ j : n, X i j * Y i j = (Xᵀ * Y).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [heq]
      exact le_abs_self _
    have hvn : |(Xᵀ * Y).trace| ≤ ⟪σX, σY⟫_ℝ := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, σX, σY,
        WithLp.ofLp_toLp, mul_comm] using abs_trace_transpose_mul_le_sum_mul_singularValues X Y
    have hcs :=
      (PaperLib.NormedSpace.isNormFun_topKNorm (ι := Fin p) hk).inner_le_dualNorm_mul σX σY
    rw [PaperLib.NormedSpace.dualNorm_topKNorm hk, lInfL1MaxNorm_singularValues_eq] at hcs
    calc ⟪X, Y⟫_ℝ ≤ ⟪σX, σY⟫_ℝ := htr.trans hvn
      _ ≤ max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X) *
            PaperLib.NormedSpace.topKNorm k σY := hcs
      _ ≤ max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X) * 1 :=
          mul_le_mul_of_nonneg_left hY_topK (le_max_of_le_right (spectralNorm_nonneg X))
      _ = max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X) := mul_one _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (kyFanNorm k : Matrix m n ℝ → ℝ)).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff, kyFanNorm_zero]; exact zero_le_one,
      inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) ''
      normUnitBall (kyFanNorm k : Matrix m n ℝ → ℝ)) :=
    ⟨max ((k : ℝ)⁻¹ * nuclearNorm X) (spectralNorm X), by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · refine max_le ?_ ?_
    · obtain ⟨G, hG_op, hG_tr⟩ := exists_polar_factor_trace_eq X
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      let Y : Matrix m n ℝ := (k : ℝ)⁻¹ • G
      have hG_kf : kyFanNorm k G ≤ (k : ℝ) := by
        rw [kyFanNorm_eq_sum_singularValues]
        calc ∑ i ∈ Finset.range k, G.toEuclideanLin.singularValues i
            ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              calc G.toEuclideanLin.singularValues i ≤ G.toEuclideanLin.singularValues 0 :=
                    G.toEuclideanLin.singularValues_antitone (Nat.zero_le i)
                _ = spectralNorm G := by
                    rw [← singularValue_def, singularValue_zero_eq_spectralNorm]
                _ = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm G :=
                    spectralNorm_eq_l2OpNorm_inst G
                _ ≤ 1 := hG_op
          _ = (k : ℝ) := by simp
      have hY_ball : Y ∈ normUnitBall (kyFanNorm k : Matrix m n ℝ → ℝ) := by
        rw [mem_normUnitBall_iff, kyFanNorm_smul, abs_of_pos (inv_pos.mpr hkpos)]
        calc (k : ℝ)⁻¹ * kyFanNorm k G ≤ (k : ℝ)⁻¹ * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hG_kf (inv_pos.mpr hkpos).le
          _ = 1 := inv_mul_cancel₀ hkpos.ne'
      have hdot : ⟪X, Y⟫_ℝ = (k : ℝ)⁻¹ * nuclearNorm X := by
        rw [frobenius_real_inner_eq_sum_mul]
        have heq : ∑ i : m, ∑ j : n, X i j * Y i j = (k : ℝ)⁻¹ * (Gᵀ * X).trace := by
          simp only [Y, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
            Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [heq, hG_tr]
      rw [← hdot, dualNorm_def]
      exact le_csSup hbdd ⟨Y, hY_ball, rfl⟩
    · by_cases hX : X = 0
      · subst hX
        rw [spectralNorm_zero, dualNorm_zero]
      · obtain ⟨u, v, hu, hv, hdot⟩ := exists_rankOne_inner_eq_spectralNorm hX
        let Y : Matrix m n ℝ := Matrix.vecMulVec u.ofLp v.ofLp
        have hY_ball : Y ∈ normUnitBall (kyFanNorm k : Matrix m n ℝ → ℝ) := by
          rw [mem_normUnitBall_iff]
          refine (kyFanNorm_le_nuclearNorm k Y).trans_eq ?_
          rw [nuclearNorm_vecMulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp, hu, hv, mul_one]
        rw [← hdot, dualNorm_def]
        exact le_csSup hbdd ⟨Y, hY_ball, rfl⟩

/-- Biduality for matrix Ky Fan `k`-norms (`1 ≤ k`). -/
theorem dualNorm_dualNorm_kyFanNorm [DecidableEq n] {k : ℕ} (hk : 1 ≤ k) (X : Matrix m n ℝ) :
    dualNorm (dualNorm (kyFanNorm k : Matrix m n ℝ → ℝ)) X =
      kyFanNorm k X := by
  have hfun : dualNorm (kyFanNorm k : Matrix m n ℝ → ℝ) =
      fun Y ↦ max ((k : ℝ)⁻¹ * nuclearNorm Y) (spectralNorm Y) :=
    funext fun Y ↦ dualNorm_kyFanNorm hk Y
  rw [hfun]
  let p := min (Fintype.card m) (Fintype.card n)
  let σX : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦ X.toEuclideanLin.singularValues i
  have hub : ∀ Y ∈ normUnitBall
      (fun Y : Matrix m n ℝ ↦ max ((k : ℝ)⁻¹ * nuclearNorm Y) (spectralNorm Y)),
      ⟪X, Y⟫_ℝ ≤ kyFanNorm k X := by
    intro Y hY
    let σY : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 fun i : Fin p ↦ Y.toEuclideanLin.singularValues i
    have hY_l : PaperLib.NormedSpace.lInfL1MaxNorm k σY ≤ 1 := by
      rw [lInfL1MaxNorm_singularValues_eq]
      exact mem_normUnitBall_iff.mp hY
    have htr : ⟪X, Y⟫_ℝ ≤ |(Xᵀ * Y).trace| := by
      rw [frobenius_real_inner_eq_sum_mul]
      have heq : ∑ i : m, ∑ j : n, X i j * Y i j = (Xᵀ * Y).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [heq]
      exact le_abs_self _
    have hvn : |(Xᵀ * Y).trace| ≤ ⟪σX, σY⟫_ℝ := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, σX, σY,
        WithLp.ofLp_toLp, mul_comm] using abs_trace_transpose_mul_le_sum_mul_singularValues X Y
    have hcs :=
      (PaperLib.NormedSpace.isNormFun_lInfL1MaxNorm (ι := Fin p) k).inner_le_dualNorm_mul σX σY
    rw [PaperLib.NormedSpace.dualNorm_lInfL1MaxNorm hk,
      ← kyFanNorm_eq_topKNorm_singularValues k X] at hcs
    calc ⟪X, Y⟫_ℝ ≤ ⟪σX, σY⟫_ℝ := htr.trans hvn
      _ ≤ kyFanNorm k X * PaperLib.NormedSpace.lInfL1MaxNorm k σY := hcs
      _ ≤ kyFanNorm k X * 1 := mul_le_mul_of_nonneg_left hY_l (kyFanNorm_nonneg k X)
      _ = kyFanNorm k X := mul_one _
  have hne : ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) '' normUnitBall
      (fun Y : Matrix m n ℝ ↦ max ((k : ℝ)⁻¹ * nuclearNorm Y) (spectralNorm Y))).Nonempty :=
    ⟨0, 0, by rw [mem_normUnitBall_iff]; simp, inner_zero_right X⟩
  have hbdd : BddAbove ((fun Y : Matrix m n ℝ ↦ ⟪X, Y⟫_ℝ) '' normUnitBall
      (fun Y : Matrix m n ℝ ↦ max ((k : ℝ)⁻¹ * nuclearNorm Y) (spectralNorm Y))) :=
    ⟨kyFanNorm k X, by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY⟩
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    exact csSup_le hne (by rintro _ ⟨Y, hY, rfl⟩; exact hub Y hY)
  · classical
    let em := Fintype.equivFin m
    let en := Fintype.equivFin n
    let X' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
      X.submatrix em.symm en.symm
    let D := canonicalThinSVD X'
    have hD := isOrderedThinSVD_canonicalThinSVD X'
    let w : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ :=
      fun j ↦ if (j : ℕ) < k then 1 else 0
    let W' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
      D.U * Matrix.diagonal w * D.Vᵀ
    let W : Matrix m n ℝ := W'.submatrix em en
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by dsimp only [w]; split_ifs <;> norm_num
    have hw_anti : Antitone w := fun a b hab ↦ by
      dsimp only [w]
      split_ifs with hb ha ha
      · exact le_rfl
      · exact False.elim (ha (lt_of_le_of_lt hab hb))
      · exact zero_le_one
      · exact le_rfl
    let DW' : CompactSVD (Fintype.card m) (Fintype.card n)
        (min (Fintype.card m) (Fintype.card n)) := ⟨D.U, w, D.V⟩
    have hDW' : DW'.IsOrderedThinSVD W' :=
      ⟨⟨hD.1.1, hD.1.2.1, hw_nn, rfl⟩, hw_anti⟩
    have hW_sv : ∀ i : ℕ, W.toEuclideanLin.singularValues i =
        W'.toEuclideanLin.singularValues i := fun i ↦ by
      rw [singularValues_submatrix_equiv em en W']
    have hW'_nuc : nuclearNorm W' ≤ (k : ℝ) := by
      have hsum_w : ∑ j : Fin (min (Fintype.card m) (Fintype.card n)), w j ≤ (k : ℝ) := by
        let S : Finset (Fin (min (Fintype.card m) (Fintype.card n))) :=
          Finset.univ.filter fun j ↦ (j : ℕ) < k
        have hS_sub : S.image Fin.val ⊆ Finset.range k := fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        have hS_card : (S.card : ℝ) ≤ (k : ℝ) := by
          rw [← Finset.card_image_of_injective S Fin.val_injective]
          exact_mod_cast (Finset.card_le_card hS_sub).trans_eq (Finset.card_range k)
        calc ∑ j : Fin (min (Fintype.card m) (Fintype.card n)), w j
            = ∑ _j ∈ S, (1 : ℝ) := by rw [Finset.sum_filter]
          _ = (S.card : ℝ) := by simp
          _ ≤ (k : ℝ) := hS_card
      rw [hDW'.1.nuclearNorm_eq]
      exact hsum_w
    have hW_nuc : nuclearNorm W ≤ (k : ℝ) := by
      rw [nuclearNorm_eq_sum_singularValues] at hW'_nuc
      rw [nuclearNorm_eq_sum_singularValues]
      have hcongr : ∑ i : Fin (Fintype.card n), W.toEuclideanLin.singularValues i =
          ∑ i : Fin (Fintype.card (Fin (Fintype.card n))), W'.toEuclideanLin.singularValues i :=
        Fintype.sum_equiv (finCongr (Fintype.card_fin (Fintype.card n)).symm) _ _
          fun i ↦ hW_sv i.1
      exact hcongr ▸ hW'_nuc
    have hW_spec : spectralNorm W ≤ 1 := by
      rw [← singularValue_zero_eq_spectralNorm, singularValue_def, hW_sv 0]
      rcases Nat.eq_zero_or_pos (min (Fintype.card m) (Fintype.card n)) with h0 | hpos
      · have hmn : Fintype.card m = 0 ∨ Fintype.card n = 0 := by omega
        rcases hmn with hm0 | hn0
        · rw [W'.toEuclideanLin.singularValues_of_finrank_le_right
            (by simp [finrank_euclideanSpace, hm0])]
          exact zero_le_one
        · rw [W'.toEuclideanLin.singularValues_of_finrank_le
            (by simp [finrank_euclideanSpace, hn0])]
          exact zero_le_one
      · rw [← hDW'.singularValues_eq ⟨0, hpos⟩]
        change w ⟨0, hpos⟩ ≤ 1
        dsimp only [w]
        split_ifs <;> norm_num
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hW_ball : W ∈ normUnitBall
        (fun Y : Matrix m n ℝ ↦ max ((k : ℝ)⁻¹ * nuclearNorm Y) (spectralNorm Y)) := by
      rw [mem_normUnitBall_iff]
      exact max_le ((inv_mul_le_iff₀ hkpos).mpr (by simpa only [mul_one] using hW_nuc)) hW_spec
    have hdot : ⟪X, W⟫_ℝ = kyFanNorm k X := by
      have hinner : ⟪X, W⟫_ℝ = (X'ᵀ * W').trace := by
        rw [frobenius_real_inner_eq_sum_mul]
        have heq : ∑ i : m, ∑ j : n, X i j * W i j =
            ∑ i : Fin (Fintype.card m), ∑ j : Fin (Fintype.card n), X' i j * W' i j := by
          rw [← Fintype.sum_equiv em _ _ fun _ ↦ rfl]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Fintype.sum_equiv en _ _ fun _ ↦ rfl]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [X', W]
        rw [heq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [hinner]
      conv_lhs => arg 1; arg 1; arg 1; rw [hD.1.2.2.2, CompactSVD.eval_def]
      rw [trace_transpose_mul_eq_of_simultaneous_svd (isOrthonormalCols_iff.mp hD.1.1)
        (isOrthonormalCols_iff.mp hD.1.2.1)]
      have hkf : kyFanNorm k X = kyFanNorm k X' := by
        rw [kyFanNorm_eq_sum_singularValues, kyFanNorm_eq_sum_singularValues,
          show X' = X.submatrix em.symm en.symm from rfl,
          singularValues_submatrix_equiv em.symm en.symm X]
      rw [hkf, kyFanNorm_eq_sum_singularValues]
      let p' := min (Fintype.card m) (Fintype.card n)
      have hleft : ∑ j : Fin p', D.s j * w j =
          ∑ i ∈ Finset.range (min k p'), X'.toEuclideanLin.singularValues i := by
        have hstep : ∑ j : Fin p', D.s j * w j =
            ∑ j : Fin p', if (j : ℕ) < k then X'.toEuclideanLin.singularValues j.1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [w]
          split_ifs
          · rw [mul_one, ← hD.singularValues_eq j]
          · rw [mul_zero]
        rw [hstep, Fin.sum_univ_eq_sum_range
          (f := fun i ↦ if i < k then X'.toEuclideanLin.singularValues i else 0),
          ← Finset.sum_filter]
        congr 1
        ext i
        simp [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]
      have hright : ∑ i ∈ Finset.range k, X'.toEuclideanLin.singularValues i =
          ∑ i ∈ Finset.range (min k p'), X'.toEuclideanLin.singularValues i := by
        refine (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left k p'))
          fun i hik hi ↦ ?_).symm
        simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hik hi
        have hi_ge : p' ≤ i := hi hik
        rcases le_or_gt (Fintype.card m) i with hm | hm
        · exact X'.toEuclideanLin.singularValues_of_finrank_le_right
            (by simpa [finrank_euclideanSpace] using hm)
        · exact X'.toEuclideanLin.singularValues_of_finrank_le
            (by simpa [finrank_euclideanSpace] using show Fintype.card n ≤ i by omega)
      exact hleft.trans hright.symm
    rw [← hdot, dualNorm_def]
    exact le_csSup hbdd ⟨W, hW_ball, rfl⟩

/-- Dual of the Ky Fan `1`-norm is the nuclear norm. -/
theorem dualNorm_kyFanNorm_one [DecidableEq n] (X : Matrix m n ℝ) :
    dualNorm (kyFanNorm 1 : Matrix m n ℝ → ℝ) X = nuclearNorm X := by
  have hfun : (kyFanNorm 1 : Matrix m n ℝ → ℝ) = spectralNorm :=
    funext fun A ↦ kyFanNorm_one_eq_spectralNorm A
  rw [hfun, dualNorm_spectralNorm]

/-- Dual of the full Ky Fan norm (`k = min |m| |n|`) is the spectral norm. -/
theorem dualNorm_kyFanNorm_min_card [DecidableEq n] (X : Matrix m n ℝ) :
    dualNorm (kyFanNorm (min (Fintype.card m) (Fintype.card n)) : Matrix m n ℝ → ℝ) X =
      spectralNorm X := by
  have hfun : (kyFanNorm (min (Fintype.card m) (Fintype.card n)) : Matrix m n ℝ → ℝ) =
      nuclearNorm :=
    funext fun A ↦ kyFanNorm_min_card_eq_nuclearNorm A
  rw [hfun, dualNorm_nuclearNorm]

private lemma kyFanNorm_projBlock [DecidableEq n] {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) (j : ℕ) :
    let em := Fintype.equivFin m
    let en := Fintype.equivFin n
    let U : Matrix m (Fin r) ℝ :=
      Matrix.of fun a l ↦ if em a = Fin.castLE (hr.trans (min_le_left _ _)) l then 1 else 0
    let V : Matrix n (Fin r) ℝ :=
      Matrix.of fun b l ↦ if en b = Fin.castLE (hr.trans (min_le_right _ _)) l then 1 else 0
    let E := U * Vᵀ
    kyFanNorm j E = (min j r : ℝ) ∧ nuclearNorm E = (r : ℝ) ∧
      spectralNorm E = (min 1 r : ℝ) := by
  classical
  intro em en U V E
  have hU : Uᵀ * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply]
    rw [Fintype.sum_equiv em _ (fun x ↦
      (if x = Fin.castLE (hr.trans (min_le_left _ _)) a then (1 : ℝ) else 0) *
      if x = Fin.castLE (hr.trans (min_le_left _ _)) b then 1 else 0) fun _ ↦ rfl]
    rw [Finset.sum_eq_single (Fin.castLE (hr.trans (min_le_left _ _)) a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : Fin.castLE (hr.trans (min_le_left _ _)) a ≠
            Fin.castLE (hr.trans (min_le_left _ _)) b :=
          fun h ↦ hab (Fin.castLE_injective _ h)
        simp [hab, hne]
    · intro x _ hxa; simp [hxa]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV : Vᵀ * V = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V, Matrix.of_apply]
    rw [Fintype.sum_equiv en _ (fun x ↦
      (if x = Fin.castLE (hr.trans (min_le_right _ _)) a then (1 : ℝ) else 0) *
      if x = Fin.castLE (hr.trans (min_le_right _ _)) b then 1 else 0) fun _ ↦ rfl]
    rw [Finset.sum_eq_single (Fin.castLE (hr.trans (min_le_right _ _)) a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : Fin.castLE (hr.trans (min_le_right _ _)) a ≠
            Fin.castLE (hr.trans (min_le_right _ _)) b :=
          fun h ↦ hab (Fin.castLE_injective _ h)
        simp [hab, hne]
    · intro x _ hxa; simp [hxa]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU_iso : ∀ x : EuclideanSpace ℝ (Fin r), ‖U.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have h := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix m m ℝ) x
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU,
      show (1 : Matrix m m ℝ).toEuclideanLin = LinearMap.id from toLpLin_one 2,
      show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin = LinearMap.id from toLpLin_one 2,
      LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hV_iso : ∀ y : EuclideanSpace ℝ (Fin r), ‖V.toEuclideanLin y‖ = ‖y‖ := fun y ↦ by
    have h := V.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℝ) y
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hV,
      show (1 : Matrix n n ℝ).toEuclideanLin = LinearMap.id from toLpLin_one 2,
      show (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin = LinearMap.id from toLpLin_one 2,
      LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  let Ul : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ m :=
    ⟨U.toEuclideanLin, hU_iso⟩
  let Vl : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    ⟨V.toEuclideanLin, hV_iso⟩
  have hcomp : E.toEuclideanLin = Ul.toLinearMap ∘ₗ LinearMap.adjoint Vl.toLinearMap := by
    change (U * Vᵀ).toEuclideanLin =
      U.toEuclideanLin ∘ₗ LinearMap.adjoint V.toEuclideanLin
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    simpa only [toEuclideanLin] using toLpLin_mul (p := 2) (q := 2) (r := 2) U Vᵀ
  have hsv : E.toEuclideanLin.singularValues =
      (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).singularValues := by
    have hid : Ul.toLinearMap ∘ₗ LinearMap.adjoint Vl.toLinearMap =
        Ul.toLinearMap ∘ₗ (LinearMap.id ∘ₗ LinearMap.adjoint Vl.toLinearMap) := rfl
    rw [hcomp, hid, LinearMap.singularValues_linearIsometry_comp,
      LinearMap.singularValues_comp_adjoint_linearIsometry]
  have hsv_id : ∀ i : ℕ,
      (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)).singularValues i =
        if i < r then (1 : ℝ) else 0 := by
    intro i
    rcases lt_or_ge i r with hi | hi
    · have hdiag : (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) =
          Matrix.toLin (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
              (Matrix.diagonal fun _ : Fin r ↦ (1 : ℝ)) := by
        rw [Matrix.diagonal_one, Matrix.toLin_one]
      have hs := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ)
        (fun _ : Fin r ↦ (1 : ℝ)) (Equiv.refl _) (fun _ _ _ ↦ le_rfl) ⟨i, hi⟩
      simpa only [← hdiag, Equiv.refl_apply, norm_one, hi, ↓reduceIte] using hs
    · rw [LinearMap.singularValues_of_finrank_le
        (T := (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)))
        (by simpa [finrank_euclideanSpace] using hi)]
      simp [not_lt.mpr hi]
  have hkf (t : ℕ) : kyFanNorm t E = (min t r : ℝ) := by
    rw [kyFanNorm_eq_sum_singularValues]
    simp_rw [hsv, hsv_id]
    have hfilt : (Finset.range t).filter (· < r) = Finset.range (min t r) := by
      ext a; simp [lt_min_iff]
    calc ∑ i ∈ Finset.range t, (if i < r then (1 : ℝ) else 0)
        = ∑ _i ∈ (Finset.range t).filter (· < r), (1 : ℝ) := (Finset.sum_filter _ _).symm
      _ = ((Finset.range (min t r)).card : ℝ) := by simp [hfilt]
      _ = ((min t r : ℕ) : ℝ) := by rw [Finset.card_range]
      _ = (min t r : ℝ) := Nat.cast_min t r
  have hnuc : nuclearNorm E = (r : ℝ) := by
    have hE_svd : E = U * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by
      simp [E]
    rw [hE_svd, nuclearNorm_of_svd hU hV (fun _ ↦ zero_le_one)]
    simp
  refine ⟨hkf j, hnuc, ?_⟩
  rw [← kyFanNorm_one_eq_spectralNorm, hkf 1]
  norm_num

/-- **Non-closure of Ky Fan norms under duality**: whenever `1 < k < min (Fintype.card m)
(Fintype.card n)`, `dualNorm (kyFanNorm k)` is not equal to `kyFanNorm j` for any `j : ℕ`. -/
theorem exists_dualNorm_kyFanNorm_ne_kyFanNorm [DecidableEq n] {k : ℕ}
    (hk1 : 1 < k) (hk2 : k < min (Fintype.card m) (Fintype.card n)) (j : ℕ) :
    dualNorm (kyFanNorm k : Matrix m n ℝ → ℝ) ≠ kyFanNorm j := by
  intro heq
  have hk_pos : 1 ≤ k := hk1.le
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let E (r : ℕ) (hr : r ≤ min (Fintype.card m) (Fintype.card n)) : Matrix m n ℝ :=
    (Matrix.of fun a (l : Fin r) ↦
      if em a = Fin.castLE (hr.trans (min_le_left _ _)) l then (1 : ℝ) else 0) *
    (Matrix.of fun b (l : Fin r) ↦
      if en b = Fin.castLE (hr.trans (min_le_right _ _)) l then (1 : ℝ) else 0)ᵀ
  have eval_at (r : ℕ) (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
      max ((k : ℝ)⁻¹ * (r : ℝ)) (min 1 r : ℝ) = (min j r : ℝ) := by
    have hspec := kyFanNorm_projBlock (m := m) (n := n) hr j
    have hcon := congrFun heq (E r hr)
    rw [dualNorm_kyFanNorm hk_pos] at hcon
    change max ((k : ℝ)⁻¹ * nuclearNorm (E r hr)) (spectralNorm (E r hr)) = kyFanNorm j (E r hr)
      at hcon
    rwa [hspec.1, hspec.2.1, hspec.2.2] at hcon
  have h_r1 := eval_at 1 (by omega)
  have h_r2 := eval_at 2 (by omega)
  have h_rk1 := eval_at (k + 1) (by omega)
  push_cast at h_r1 h_r2 h_rk1
  have hk_gt : (1 : ℝ) < k := by exact_mod_cast hk1
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hj1 : 1 ≤ j := by
    have hm1 : max ((k : ℝ)⁻¹ * 1) (min (1 : ℝ) 1) = 1 := by
      simp only [min_self, mul_one]
      exact max_eq_right (inv_le_one_of_one_le₀ hk_gt.le)
    rw [hm1] at h_r1
    by_contra hlt
    have hj0 : j = 0 := by omega
    subst hj0
    norm_num at h_r1
  have hj_lt2 : j < 2 := by
    have hm2 : max ((k : ℝ)⁻¹ * 2) (min (1 : ℝ) 2) = 1 := by
      rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
      exact max_eq_right ((inv_mul_le_iff₀ hk0).mpr (by linarith))
    rw [hm2] at h_r2
    by_contra hge
    have hmin : min (j : ℝ) 2 = 2 := min_eq_right (by exact_mod_cast (by omega : 2 ≤ j))
    rw [hmin] at h_r2
    norm_num at h_r2
  have hj_eq1 : j = 1 := by omega
  subst hj_eq1
  have hmin1 : min (1 : ℝ) ((k : ℝ) + 1) = 1 := min_eq_left (by linarith)
  have hgt1 : (1 : ℝ) < (k : ℝ)⁻¹ * ((k : ℝ) + 1) := by
    rw [lt_inv_mul_iff₀ hk0]
    linarith
  linarith [h_rk1, hmin1, le_max_left ((k : ℝ)⁻¹ * ((k : ℝ) + 1)) (min (1 : ℝ) ((k : ℝ) + 1))]

end KyFanNorm

/-! ### 3. Frobenius–Spectral Two-Sided Product Bounds -/

section FrobeniusProductBounds

variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- Left spectral–Frobenius product bound:
`matrixFrobNorm (A * B) ≤ spectralNorm A * matrixFrobNorm B`. -/
theorem matrixFrobNorm_mul_le_spectralNorm_mul [DecidableEq m] (A : Matrix l m ℝ)
    (B : Matrix m n ℝ) :
    matrixFrobNorm (A * B) ≤ spectralNorm A * matrixFrobNorm B := by
  rw [spectralNorm_eq_l2OpNorm_inst]
  exact matrixFrobNorm_mul_le_l2_opNorm_mul A B

/-- Right Frobenius–spectral product bound:
`matrixFrobNorm (A * B) ≤ matrixFrobNorm A * spectralNorm B`. -/
theorem matrixFrobNorm_mul_le_mul_spectralNorm [DecidableEq n] (A : Matrix l m ℝ)
    (B : Matrix m n ℝ) :
    matrixFrobNorm (A * B) ≤ matrixFrobNorm A * spectralNorm B := by
  rw [spectralNorm_eq_l2OpNorm_inst]
  exact matrixFrobNorm_mul_le_mul_l2_opNorm A B

/-- Two-sided spectral–Frobenius product bound via
`TauCeti.UnitarilyInvariantSeminorm.schatten_comp_comp_le` at `p = 2`:
`matrixFrobNorm (A * B * C) ≤ spectralNorm A * spectralNorm C * matrixFrobNorm B`. -/
theorem matrixFrobNorm_mul_mul_le [DecidableEq m] [DecidableEq p]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    matrixFrobNorm (A * B * C) ≤ spectralNorm A * spectralNorm C * matrixFrobNorm B := by
  classical
  rw [matrixFrobNorm_eq_tauCeti_frobenius, matrixFrobNorm_eq_tauCeti_frobenius,
    ← TauCeti.UnitarilyInvariantSeminorm.schatten_two,
    ← TauCeti.UnitarilyInvariantSeminorm.schatten_two]
  have hcomp : (A * B * C).toEuclideanLin =
      A.toEuclideanLin ∘ₗ B.toEuclideanLin ∘ₗ C.toEuclideanLin := by
    rw [toEuclideanLin, toLpLin_mul, toLpLin_mul, LinearMap.comp_assoc]
  rw [hcomp]
  exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_comp_le 2 A.toEuclideanLin
    B.toEuclideanLin C.toEuclideanLin (fun y ↦ norm_toEuclideanLin_le_spectralNorm A y)
    (spectralNorm_nonneg C) (fun x ↦ norm_toEuclideanLin_le_spectralNorm C x)

/-- Three-factor Frobenius submultiplicativity:
`matrixFrobNorm (A * B * C) ≤ matrixFrobNorm A * matrixFrobNorm B * matrixFrobNorm C`. -/
theorem matrixFrobNorm_mul_mul_le_frobenius (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n p ℝ) :
    matrixFrobNorm (A * B * C) ≤ matrixFrobNorm A * matrixFrobNorm B * matrixFrobNorm C := by
  classical
  have h1 := matrixFrobNorm_mul_mul_le A B C
  have hA : spectralNorm A ≤ matrixFrobNorm A := by
    rw [matrixFrobNorm_eq_frobenius_norm]
    exact spectralNorm_le_frobenius_norm A
  have hC : spectralNorm C ≤ matrixFrobNorm C := by
    rw [matrixFrobNorm_eq_frobenius_norm]
    exact spectralNorm_le_frobenius_norm C
  calc matrixFrobNorm (A * B * C) ≤ spectralNorm A * spectralNorm C * matrixFrobNorm B := h1
    _ ≤ matrixFrobNorm A * matrixFrobNorm C * matrixFrobNorm B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hA hC (spectralNorm_nonneg C) (matrixFrobNorm_nonneg A))
          (matrixFrobNorm_nonneg B)
    _ = matrixFrobNorm A * matrixFrobNorm B * matrixFrobNorm C := by ring

end FrobeniusProductBounds

/-! ### 4. Concrete `Fin 3 × Fin 3` Witness at `k = 2` -/

section FinThreeWitness

/-- Concrete `Fin 3 × Fin 3` witness at `k = 2`: for `X = 1`, `kyFanNorm 2 X = 2`,
`nuclearNorm X = 3`, `spectralNorm X = 1`, `dualNorm (kyFanNorm 2) X = 3 / 2`, biduality recovers
`kyFanNorm 2 X`, `dualNorm (kyFanNorm 2)` is distinct from every `kyFanNorm j`, and `kyFanNorm 0`
fails `IsNormFun`. -/
private theorem exists_kyFanNorm_fin_three_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := 1
    kyFanNorm 2 X = 2 ∧
      nuclearNorm X = 3 ∧
      spectralNorm X = 1 ∧
      dualNorm (kyFanNorm 2 : Matrix (Fin 3) (Fin 3) ℝ → ℝ) X = 3 / 2 ∧
      dualNorm (dualNorm (kyFanNorm 2 : Matrix (Fin 3) (Fin 3) ℝ → ℝ)) X =
        kyFanNorm 2 X ∧
      (∀ j : ℕ, dualNorm (kyFanNorm 2 : Matrix (Fin 3) (Fin 3) ℝ → ℝ) ≠ kyFanNorm j) ∧
      ¬ IsNormFun (kyFanNorm 0 : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
  intro X
  have hX_diag : X = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) := Matrix.diagonal_one.symm
  have hnuc : nuclearNorm X = 3 := by
    rw [hX_diag, nuclearNorm_diagonal]
    simp
  have hsv : ∀ i : Fin 3, X.toEuclideanLin.singularValues i = 1 := fun i ↦ by
    have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 3) ℝ)
      (fun _ : Fin 3 ↦ (1 : ℝ)) (Equiv.refl _) (fun _ _ _ ↦ le_rfl) i
    simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal, X] using h
  have hspec : spectralNorm X = 1 := by
    rw [← kyFanNorm_one_eq_spectralNorm, kyFanNorm_eq_sum_singularValues, Finset.range_one,
      Finset.sum_singleton]
    exact hsv 0
  have hkf : kyFanNorm 2 X = 2 := by
    rw [kyFanNorm_eq_sum_singularValues, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]
    have h0 := hsv 0
    have h1 := hsv 1
    simp only [Fin.val_zero, Fin.val_one] at h0 h1
    rw [h0, h1]
    norm_num
  have hdual : dualNorm (kyFanNorm 2 : Matrix (Fin 3) (Fin 3) ℝ → ℝ) X = 3 / 2 := by
    rw [dualNorm_kyFanNorm (by norm_num), hnuc, hspec]
    norm_num
  refine ⟨hkf, hnuc, hspec, hdual, dualNorm_dualNorm_kyFanNorm (by norm_num) X,
    fun j ↦ exists_dualNorm_kyFanNorm_ne_kyFanNorm (by norm_num) (by decide) j, fun h0 ↦ ?_⟩
  have hzero := (h0.eq_zero_iff X).mp (kyFanNorm_zero_right X)
  have h00 := congrFun (congrFun hzero 0) 0
  simp [X] at h00

end FinThreeWitness

end PaperLib.Matrix

end
