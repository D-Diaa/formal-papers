/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.MatrixNormDuality
public import PaperLib.Optimization.FirstOrder.NormedLMO

/-!
# Closed-Form Linear Minimization Oracles and Sharp Operators for Matrix Norms

This module provides explicit closed-form linear minimization oracles
(`Optimization.IsLinearMinOracle`) over matrix and vector norm balls (`Optimization.normBall`),
sharp-operator bridges (`Optimization.IsSharpOperator`), and concrete non-vacuity and sharpness
checks on top of `PaperLib.Analysis.Matrix.MatrixNormDuality`, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Matrix norm-ball LMOs**: closed-form solutions over `Optimization.normBall p r` (`0 ≤ r`) for
   all ten matrix norms (`spectralNorm`, `rmsOpNorm`, `l2ToRmsOpNorm`, `entryMaxNorm`,
   `maxColEuclideanNorm`, `maxColRMSNorm`, `maxRowEuclideanNorm`, `rmsToLinftyOpNorm`,
   `maxColL1Norm`, `maxRowL1Norm`).
2. **Rank-one outer-product transfer & vector RMS LMOs**:
   `PaperLib.Matrix.isLinearMinOracle_rmsOpBall_polarFactor_vecMulVec` on `Matrix.vecMulVec a b`
   and `PaperLib.Matrix.isLinearMinOracle_rmsVecNormBall_l2Normalize` on `EuclideanSpace ℝ n`.
3. **Sharp-operator bridges**: `PaperLib.Matrix.isSharpOperator_spectralNorm_polarFactor`,
   `PaperLib.Matrix.isSharpOperator_rmsOpNorm_polarFactor`,
   `PaperLib.Matrix.isSharpOperator_entryMaxNorm_entrySign`,
   `PaperLib.Matrix.isSharpOperator_maxColEuclideanNorm_colL2Normalize`, and
   `PaperLib.Matrix.isSharpOperator_maxRowEuclideanNorm_rowL2Normalize`.

## Main results

* `PaperLib.Matrix.isLinearMinOracle_spectralBall_polarFactor`,
  `PaperLib.Matrix.isLinearMinOracle_rmsOpBall_polarFactor`,
  `PaperLib.Matrix.isLinearMinOracle_rmsOpBall_polarFactor_vecMulVec`,
  `PaperLib.Matrix.isLinearMinOracle_l2ToRmsBall_polarFactor`,
  `PaperLib.Matrix.isLinearMinOracle_entryMaxBall_entrySign`,
  `PaperLib.Matrix.isLinearMinOracle_maxColEuclideanBall_colL2Normalize`,
  `PaperLib.Matrix.isLinearMinOracle_maxColRMSBall_colL2Normalize`,
  `PaperLib.Matrix.isLinearMinOracle_maxRowEuclideanBall_rowL2Normalize`,
  `PaperLib.Matrix.isLinearMinOracle_rmsToLinftyBall_rowL2Normalize`,
  `PaperLib.Matrix.isLinearMinOracle_maxColL1Ball_colSignMax`,
  `PaperLib.Matrix.isLinearMinOracle_maxRowL1Ball_rowSignMax`,
  `PaperLib.Matrix.isLinearMinOracle_rmsVecNormBall_l2Normalize`: closed-form norm-ball LMOs across
  all ten matrix operator/mixed norms and the vector RMS norm.
* `PaperLib.Matrix.isSharpOperator_spectralNorm_polarFactor`,
  `PaperLib.Matrix.isSharpOperator_rmsOpNorm_polarFactor`,
  `PaperLib.Matrix.isSharpOperator_entryMaxNorm_entrySign`,
  `PaperLib.Matrix.isSharpOperator_maxColEuclideanNorm_colL2Normalize`,
  `PaperLib.Matrix.isSharpOperator_maxRowEuclideanNorm_rowL2Normalize`: closed-form sharp
  operators for `spectralNorm`, `rmsOpNorm`, `entryMaxNorm`, `maxColEuclideanNorm`, and
  `maxRowEuclideanNorm`.

## References

* G. A. Watson, *Characterization of the subdifferential of some matrix norms*, Linear Algebra
  Appl. **170** (1992), 33–45, `doi:10.1016/0024-3795(92)90407-2`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, `ISBN 9780521833783`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`, `ISBN 9780521839402`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, `doi:10.1007/978-3-642-02431-3`, `ISBN 9783540627722`.

## Tags

matrix norm, operator norm, linear minimization oracle, sharp operator, polar factor, dual norm
-/

public section

noncomputable section

open _root_.Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Closed-Form Linear Minimization Oracles and Sharp Operators -/

section LinearMinOracles

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma matInner_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [RCLike.conj_to_real] using frobenius_inner_smul_left c A B

private lemma matInner_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, matInner_smul_left, real_inner_comm]

private lemma lmo_normBall_of_smul_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (smul' : ℝ → E → E)
    (hinner_smul : ∀ (c : ℝ) (x y : E), ⟪smul' c x, y⟫_ℝ = c * ⟪x, y⟫_ℝ)
    {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q) {r : ℝ} (hr : 0 ≤ r)
    {s v₀ : E} (hv₀ : p v₀ ≤ 1) (hdot : ⟪s, v₀⟫_ℝ = q s) :
    Optimization.IsLinearMinOracle (Optimization.normBall p r) s (-(smul' r v₀)) ∧
      ⟪s, -(smul' r v₀)⟫_ℝ = -(r * q s) := by
  have hsmul_eq : r • v₀ = smul' r v₀ := ext_inner_right ℝ fun y ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, hinner_smul]
  have hinner : ⟪s, -(smul' r v₀)⟫_ℝ = -(r * q s) := by
    rw [← hsmul_eq, inner_neg_right, inner_smul_right, hdot]
  refine ⟨?_, hinner⟩
  rw [Optimization.isLinearMinOracle_normBall_iff hd hr]
  refine ⟨?_, hinner⟩
  rw [← hsmul_eq, hd.neg_left, hd.smul_left, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr hv₀

private lemma matrix_normBall_lmo_of_dual {p q : Matrix m n ℝ → ℝ}
    (hd : TauCeti.IsDualNormPair p q) {r : ℝ} (hr : 0 ≤ r) {G V₀ : Matrix m n ℝ}
    (hV₀ : p V₀ ≤ 1) (hdot : ⟪G, V₀⟫_ℝ = q G) :
    Optimization.IsLinearMinOracle (Optimization.normBall p r) G (-(r • V₀)) ∧
      ⟪G, -(r • V₀)⟫_ℝ = -(r * q G) :=
  lmo_normBall_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left hd hr hV₀ hdot

private lemma isSharpOperator_of_unit_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (smul' : ℝ → E → E)
    (hinner_smul : ∀ (c : ℝ) (x y : E), ⟪smul' c x, y⟫_ℝ = c * ⟪x, y⟫_ℝ)
    {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q) (s v₀ : E)
    (hv₀ : p v₀ ≤ 1) (hdot : ⟪s, v₀⟫_ℝ = q s) :
    Optimization.IsSharpOperator p s (smul' (q s) v₀) := by
  have hsmul_eq : q s • v₀ = smul' (q s) v₀ := ext_inner_right ℝ fun y ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, hinner_smul]
  rw [Optimization.isSharpOperator_iff_norm_le_and_inner_eq hd, ← hsmul_eq]
  refine ⟨?_, ?_⟩
  · rw [hd.smul_left, abs_of_nonneg (hd.nonneg_right s)]
    exact mul_le_of_le_one_right (hd.nonneg_right s) hv₀
  · rw [inner_smul_right, hdot, sq]

private lemma rmsOpNorm_sqrt_ratio_smul_polarFactor_le_one [DecidableEq n] (G : Matrix m n ℝ) :
    rmsOpNorm (Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • polarFactor G) ≤ 1 := by
  rcases isEmpty_or_nonempty m with _ | _
  · have h0 : Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • polarFactor G = 0 := by
      simp
    rw [h0, rmsOpNorm_zero]
    exact zero_le_one
  · rcases isEmpty_or_nonempty n with _ | _
    · have h0 : Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • polarFactor G = 0 := by
        simp
      rw [h0, rmsOpNorm_zero]
      exact zero_le_one
    · have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
      have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
      have hmul : Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
          Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) = 1 := by
        rw [← Real.sqrt_mul (div_pos hm_pos hn_pos).le, div_mul_div_cancel₀ hn_pos.ne',
          div_self hm_pos.ne', Real.sqrt_one]
      rw [rmsOpNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _), rmsOpNorm_def, ← mul_assoc, hmul,
        one_mul]
      exact spectralNorm_polarFactor_le_one G

/-- **Spectral-norm ball LMO (`polarFactor`)**: for `0 ≤ r`, `-(r • polarFactor G)` solves
the LMO on `Optimization.normBall spectralNorm r` in direction `G`, attaining
`-(r * G.nuclearNorm)`. -/
theorem isLinearMinOracle_spectralBall_polarFactor [DecidableEq n] {r : ℝ} (hr : 0 ≤ r)
    (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm r) G
        (-(r • polarFactor G)) ∧
      ⟪G, -(r • polarFactor G)⟫_ℝ = -(r * nuclearNorm G) :=
  matrix_normBall_lmo_of_dual isDualNormPair_spectralNorm_nuclearNorm hr
    (spectralNorm_polarFactor_le_one G) (inner_polarFactor_eq_nuclearNorm G)

/-- **RMS-to-RMS operator ball LMO (`polarFactor`)**: for `0 ≤ r`,
`-((r * √(|m| / |n|)) • polarFactor G)` solves the LMO on `Optimization.normBall rmsOpNorm r` in
direction `G`, attaining `-(r * G.rmsNuclearNorm)`. -/
theorem isLinearMinOracle_rmsOpBall_polarFactor [DecidableEq n] {r : ℝ} (hr : 0 ≤ r)
    (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall rmsOpNorm r) G
        (-((r * Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) • polarFactor G)) ∧
      ⟪G, -((r * Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) •
        polarFactor G)⟫_ℝ = -(r * rmsNuclearNorm G) := by
  rw [mul_smul]
  have hdot : ⟪G, Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • polarFactor G⟫_ℝ =
      rmsNuclearNorm G := by
    rw [matInner_smul_right, inner_polarFactor_eq_nuclearNorm, rmsNuclearNorm_def]
  exact matrix_normBall_lmo_of_dual isDualNormPair_rmsOpNorm_rmsNuclearNorm hr
    (rmsOpNorm_sqrt_ratio_smul_polarFactor_le_one G) hdot

/-- **Rank-one outer-product RMS-to-RMS LMO**: on rank-one gradient `G = Matrix.vecMulVec a b`,
`-((r * √(|m| / |n|)) • Matrix.vecMulVec (l2Normalize a) (l2Normalize b))` solves the LMO over
`Optimization.normBall rmsOpNorm r`. -/
theorem isLinearMinOracle_rmsOpBall_polarFactor_vecMulVec [DecidableEq n] {r : ℝ} (hr : 0 ≤ r)
    (a : m → ℝ) (b : n → ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall rmsOpNorm r)
        (vecMulVec a b)
        (-((r * Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) •
          vecMulVec (l2Normalize a) (l2Normalize b))) := by
  simpa only [polarFactor_vecMulVec] using
    (isLinearMinOracle_rmsOpBall_polarFactor hr (vecMulVec a b)).1

/-- **$\ell_2 \to \mathrm{RMS}$ operator ball LMO (`polarFactor`)**: for `0 ≤ r`,
`-((r * √|m|) • polarFactor G)` solves the LMO on `Optimization.normBall l2ToRmsOpNorm r`. -/
theorem isLinearMinOracle_l2ToRmsBall_polarFactor [DecidableEq n] {r : ℝ} (hr : 0 ≤ r)
    (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall l2ToRmsOpNorm r) G
        (-((r * Real.sqrt (Fintype.card m : ℝ)) • polarFactor G)) ∧
      ⟪G, -((r * Real.sqrt (Fintype.card m : ℝ)) • polarFactor G)⟫_ℝ =
        -(r * (Real.sqrt (Fintype.card m : ℝ) * nuclearNorm G)) := by
  rw [mul_smul]
  rcases isEmpty_or_nonempty m with _ | _
  · have hG : G = 0 := _root_.Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
    subst hG
    refine ⟨?_, by simp⟩
    rw [Optimization.isLinearMinOracle_normBall_iff
      isDualNormPair_l2ToRmsOpNorm_sqrtCard_nuclearNorm hr]
    simp [hr]
  · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hV₀ : (Real.sqrt (Fintype.card m : ℝ) • polarFactor G).l2ToRmsOpNorm ≤ 1 := by
      rw [l2ToRmsOpNorm_smul, abs_of_nonneg hm_pos.le, l2ToRmsOpNorm_def,
        mul_div_cancel₀ _ hm_pos.ne']
      exact spectralNorm_polarFactor_le_one G
    have hdot : ⟪G, Real.sqrt (Fintype.card m : ℝ) • polarFactor G⟫_ℝ =
        Real.sqrt (Fintype.card m : ℝ) * nuclearNorm G := by
      rw [matInner_smul_right, inner_polarFactor_eq_nuclearNorm]
    exact matrix_normBall_lmo_of_dual isDualNormPair_l2ToRmsOpNorm_sqrtCard_nuclearNorm hr hV₀ hdot

/-- **Entrywise-max ball LMO (`Matrix.entrySign`)**: for `0 ≤ r`, `-(r • G.entrySign)` solves the
LMO on `Optimization.normBall entryMaxNorm r` in direction `G`. -/
theorem isLinearMinOracle_entryMaxBall_entrySign {r : ℝ} (hr : 0 ≤ r) (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall entryMaxNorm r) G
        (-(r • G.entrySign)) ∧
      ⟪G, -(r • G.entrySign)⟫_ℝ = -(r * G.entryL1Norm) :=
  matrix_normBall_lmo_of_dual isDualNormPair_entryMaxNorm_entryL1Norm hr
    (entryMaxNorm_entrySign_le_one G) (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_entrySign])

/-- **Max column-$\ell_2$ ball LMO (`Matrix.colL2Normalize`)**: for `0 ≤ r`,
`-(r • G.colL2Normalize)` solves the LMO on `Optimization.normBall maxColEuclideanNorm r`. -/
theorem isLinearMinOracle_maxColEuclideanBall_colL2Normalize {r : ℝ} (hr : 0 ≤ r)
    (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall maxColEuclideanNorm r) G
        (-(r • G.colL2Normalize)) ∧
      ⟪G, -(r • G.colL2Normalize)⟫_ℝ = -(r * G.colL2L1Norm) :=
  matrix_normBall_lmo_of_dual isDualNormPair_maxColEuclideanNorm_colL2L1Norm hr
    (maxColEuclideanNorm_colL2Normalize_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_colL2Normalize])

/-- **Max column-RMS ball LMO (`Matrix.colL2Normalize`)**: for `0 ≤ r`,
`-((r * √|m|) • G.colL2Normalize)` solves the LMO on `Optimization.normBall maxColRMSNorm r`. -/
theorem isLinearMinOracle_maxColRMSBall_colL2Normalize {r : ℝ} (hr : 0 ≤ r) (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall maxColRMSNorm r) G
        (-((r * Real.sqrt (Fintype.card m : ℝ)) • G.colL2Normalize)) ∧
      ⟪G, -((r * Real.sqrt (Fintype.card m : ℝ)) • G.colL2Normalize)⟫_ℝ =
        -(r * (Real.sqrt (Fintype.card m : ℝ) * G.colL2L1Norm)) := by
  rw [mul_smul]
  have hdot : ⟪G, Real.sqrt (Fintype.card m : ℝ) • G.colL2Normalize⟫_ℝ =
      Real.sqrt (Fintype.card m : ℝ) * G.colL2L1Norm := by
    rw [matInner_smul_right, matInner_eq_frobeniusBilin, frobeniusBilin_colL2Normalize]
  exact matrix_normBall_lmo_of_dual isDualNormPair_maxColRMSNorm_sqrtCard_colL2L1Norm hr
    (maxColRMSNorm_sqrtCard_smul_colL2Normalize_le_one G) hdot

/-- **Max row-$\ell_2$ ball LMO (`Matrix.rowL2Normalize`)**: for `0 ≤ r`,
`-(r • G.rowL2Normalize)` solves the LMO on `Optimization.normBall maxRowEuclideanNorm r`. -/
theorem isLinearMinOracle_maxRowEuclideanBall_rowL2Normalize {r : ℝ} (hr : 0 ≤ r)
    (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall maxRowEuclideanNorm r) G
        (-(r • G.rowL2Normalize)) ∧
      ⟪G, -(r • G.rowL2Normalize)⟫_ℝ = -(r * G.rowL2L1Norm) :=
  matrix_normBall_lmo_of_dual isDualNormPair_maxRowEuclideanNorm_rowL2L1Norm hr
    (maxRowEuclideanNorm_rowL2Normalize_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_rowL2Normalize])

/-- **$\mathrm{RMS} \to \ell_\infty$ ball LMO (`Matrix.rowL2Normalize`)**: for `0 ≤ r`,
`-((r / √|n|) • G.rowL2Normalize)` solves the LMO on `Optimization.normBall rmsToLinftyOpNorm r`.
-/
theorem isLinearMinOracle_rmsToLinftyBall_rowL2Normalize {r : ℝ} (hr : 0 ≤ r) (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall rmsToLinftyOpNorm r) G
        (-((r / Real.sqrt (Fintype.card n : ℝ)) • G.rowL2Normalize)) ∧
      ⟪G, -((r / Real.sqrt (Fintype.card n : ℝ)) • G.rowL2Normalize)⟫_ℝ =
        -(r * G.rowRMSL1Norm) := by
  rw [div_eq_mul_inv, mul_smul]
  rcases isEmpty_or_nonempty n with _ | _
  · have hG : G = 0 := _root_.Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
    subst hG
    refine ⟨?_, by simp⟩
    rw [Optimization.isLinearMinOracle_normBall_iff
      isDualNormPair_rmsToLinftyOpNorm_rowRMSL1Norm hr]
    simp [hr]
  · have hdot : ⟪G, (Real.sqrt (Fintype.card n : ℝ))⁻¹ • G.rowL2Normalize⟫_ℝ = G.rowRMSL1Norm := by
      rw [matInner_smul_right, matInner_eq_frobeniusBilin, frobeniusBilin_rowL2Normalize,
        rowRMSL1Norm_eq_div_sqrt, div_eq_inv_mul]
    exact matrix_normBall_lmo_of_dual isDualNormPair_rmsToLinftyOpNorm_rowRMSL1Norm hr
      (rmsToLinftyOpNorm_div_sqrtCard_smul_rowL2Normalize_le_one G) hdot

/-- **Max column-$\ell_1$ ball LMO (`Matrix.colSignMax`)**: for `0 ≤ r`, `-(r • G.colSignMax)`
solves the LMO on `Optimization.normBall maxColL1Norm r`. -/
theorem isLinearMinOracle_maxColL1Ball_colSignMax {r : ℝ} (hr : 0 ≤ r) (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall maxColL1Norm r) G
        (-(r • G.colSignMax)) ∧
      ⟪G, -(r • G.colSignMax)⟫_ℝ = -(r * G.colLInfL1Norm) :=
  matrix_normBall_lmo_of_dual isDualNormPair_maxColL1Norm_colLInfL1Norm hr
    (maxColL1Norm_colSignMax_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_colSignMax])

/-- **Max row-$\ell_1$ ball LMO (`Matrix.rowSignMax`)**: for `0 ≤ r`, `-(r • G.rowSignMax)` solves
the LMO on `Optimization.normBall maxRowL1Norm r`. -/
theorem isLinearMinOracle_maxRowL1Ball_rowSignMax {r : ℝ} (hr : 0 ≤ r) (G : Matrix m n ℝ) :
    Optimization.IsLinearMinOracle (Optimization.normBall maxRowL1Norm r) G
        (-(r • G.rowSignMax)) ∧
      ⟪G, -(r • G.rowSignMax)⟫_ℝ = -(r * G.rowLInfL1Norm) :=
  matrix_normBall_lmo_of_dual isDualNormPair_maxRowL1Norm_rowLInfL1Norm hr
    (maxRowL1Norm_rowSignMax_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_rowSignMax])

/-- **Vector RMS-norm ball LMO (`Matrix.l2Normalize`)**: on `EuclideanSpace ℝ n` for `0 ≤ r`,
`(-(r * √|n|)) • WithLp.toLp 2 (l2Normalize g.ofLp)` solves the LMO over
`Optimization.normBall (fun x : EuclideanSpace ℝ n ↦ rmsVecNorm x.ofLp) r`. -/
theorem isLinearMinOracle_rmsVecNormBall_l2Normalize {r : ℝ} (hr : 0 ≤ r)
    (g : EuclideanSpace ℝ n) :
    Optimization.IsLinearMinOracle
      (Optimization.normBall (fun x : EuclideanSpace ℝ n ↦ rmsVecNorm x.ofLp) r) g
      ((-(r * Real.sqrt (Fintype.card n : ℝ))) • WithLp.toLp 2 (l2Normalize g.ofLp)) := by
  rw [Optimization.isLinearMinOracle_normBall_iff isDualNormPair_rmsVecNorm_sqrtCard_l2 hr]
  rcases isEmpty_or_nonempty n with _ | _
  · have hg : g = 0 := Subsingleton.elim g 0; subst hg; simp [hr]
  · have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    refine ⟨?_, ?_⟩
    · rw [show ((-(r * Real.sqrt (Fintype.card n : ℝ))) •
          WithLp.toLp 2 (l2Normalize g.ofLp)).ofLp =
          (-(r * Real.sqrt (Fintype.card n : ℝ))) • l2Normalize g.ofLp from rfl,
        rmsVecNorm_smul, abs_neg, abs_of_nonneg (mul_nonneg hr hn_pos.le), rmsVecNorm_def,
        mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
      exact mul_le_of_le_one_right hr (norm_toLp_two_l2Normalize_le_one _)
    · rw [inner_smul_right]
      have hdot : ⟪g, WithLp.toLp 2 (l2Normalize g.ofLp)⟫_ℝ = ‖g‖ := by
        have hin : ⟪g, WithLp.toLp 2 (l2Normalize g.ofLp)⟫_ℝ = g.ofLp ⬝ᵥ l2Normalize g.ofLp := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
        rw [hin, dotProduct_l2Normalize]
      rw [hdot]; ring

/-- Closed-form sharp operator for `spectralNorm`: `G.nuclearNorm • polarFactor G`. -/
theorem isSharpOperator_spectralNorm_polarFactor [DecidableEq n] (G : Matrix m n ℝ) :
    Optimization.IsSharpOperator (spectralNorm (m := m) (n := n)) G
      (nuclearNorm G • polarFactor G) :=
  isSharpOperator_of_unit_dual (fun c A ↦ c • A) matInner_smul_left
    isDualNormPair_spectralNorm_nuclearNorm G (polarFactor G)
    (spectralNorm_polarFactor_le_one G) (inner_polarFactor_eq_nuclearNorm G)

/-- Closed-form sharp operator for `rmsOpNorm`:
`(G.rmsNuclearNorm * √(|m| / |n|)) • polarFactor G`. -/
theorem isSharpOperator_rmsOpNorm_polarFactor [DecidableEq n] (G : Matrix m n ℝ) :
    Optimization.IsSharpOperator (rmsOpNorm (m := m) (n := n)) G
      ((rmsNuclearNorm G * Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ))) •
        polarFactor G) := by
  rw [mul_smul]
  exact isSharpOperator_of_unit_dual (fun c A ↦ c • A) matInner_smul_left
    isDualNormPair_rmsOpNorm_rmsNuclearNorm G
    (Real.sqrt ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) • polarFactor G)
    (rmsOpNorm_sqrt_ratio_smul_polarFactor_le_one G)
    (by rw [matInner_smul_right, inner_polarFactor_eq_nuclearNorm, rmsNuclearNorm_def])

/-- Closed-form sharp operator for `entryMaxNorm`: `G.entryL1Norm • G.entrySign`. -/
theorem isSharpOperator_entryMaxNorm_entrySign (G : Matrix m n ℝ) :
    Optimization.IsSharpOperator (entryMaxNorm (ι := m) (κ := n)) G
      (G.entryL1Norm • G.entrySign) :=
  isSharpOperator_of_unit_dual (fun c A ↦ c • A) matInner_smul_left
    isDualNormPair_entryMaxNorm_entryL1Norm G G.entrySign
    (entryMaxNorm_entrySign_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_entrySign])

/-- Closed-form sharp operator for `maxColEuclideanNorm`: `G.colL2L1Norm • G.colL2Normalize`. -/
theorem isSharpOperator_maxColEuclideanNorm_colL2Normalize (G : Matrix m n ℝ) :
    Optimization.IsSharpOperator (maxColEuclideanNorm (m := m) (n := n) (α := ℝ)) G
      (G.colL2L1Norm • G.colL2Normalize) :=
  isSharpOperator_of_unit_dual (fun c A ↦ c • A) matInner_smul_left
    isDualNormPair_maxColEuclideanNorm_colL2L1Norm G G.colL2Normalize
    (maxColEuclideanNorm_colL2Normalize_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_colL2Normalize])

/-- Closed-form sharp operator for `maxRowEuclideanNorm`: `G.rowL2L1Norm • G.rowL2Normalize`. -/
theorem isSharpOperator_maxRowEuclideanNorm_rowL2Normalize (G : Matrix m n ℝ) :
    Optimization.IsSharpOperator (maxRowEuclideanNorm (m := m) (n := n) (α := ℝ)) G
      (G.rowL2L1Norm • G.rowL2Normalize) :=
  isSharpOperator_of_unit_dual (fun c A ↦ c • A) matInner_smul_left
    isDualNormPair_maxRowEuclideanNorm_rowL2L1Norm G G.rowL2Normalize
    (maxRowEuclideanNorm_rowL2Normalize_le_one G)
    (by rw [matInner_eq_frobeniusBilin, frobeniusBilin_rowL2Normalize])

end LinearMinOracles

/-! ### 2. Rectangular Dimension Scaling, Rank-Deficient LMO, and Sharpness Examples -/

section Examples

open scoped Matrix.Norms.Frobenius

private lemma polarFactor_diag_two_zero_eq :
    polarFactor (of ![![(2 : ℝ), 0], ![0, 0]]) = of ![![1, 0], ![0, 0]] := by
  let U : Matrix (Fin 2) Unit ℝ := of fun i _ ↦ if i = 0 then 1 else 0
  have hU : Uᵀ * U = 1 := by ext ⟨⟩ ⟨⟩; simp [U, _root_.Matrix.mul_apply]
  have hA_svd : of ![![(2 : ℝ), 0], ![0, 0]] = U * diagonal (fun _ : Unit ↦ (2 : ℝ)) * Uᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, _root_.Matrix.mul_apply]
  rw [polarFactor_eq_mul_transpose_of_real_svd_pos hU hU (fun _ ↦ by norm_num) hA_svd]
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, _root_.Matrix.mul_apply]

/-- Explicit `Fin 2 × Fin 3` rectangular dimension-scaling and rank-one polar verification
separating `spectralNorm`, `rmsOpNorm`, `l2ToRmsOpNorm`, `maxColEuclideanNorm`,
`maxColRMSNorm`, `maxRowEuclideanNorm`, and `rmsToLinftyOpNorm`. -/
private theorem rmsOpNorm_finTwoByThree_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := of ![![1, 0, 0], ![0, 0, 0]]
    spectralNorm A = 1 ∧
      rmsOpNorm A = Real.sqrt (3 / 2) ∧
      1 < rmsOpNorm A ∧
      A.l2ToRmsOpNorm = 1 / Real.sqrt 2 ∧
      A.maxColEuclideanNorm = 1 ∧
      A.maxColRMSNorm = 1 / Real.sqrt 2 ∧
      A.maxColRMSNorm < A.maxColEuclideanNorm ∧
      A.maxRowEuclideanNorm = 1 ∧
      A.rmsToLinftyOpNorm = Real.sqrt 3 ∧
      A.maxRowEuclideanNorm < A.rmsToLinftyOpNorm ∧
      polarFactor (vecMulVec ![1, 0] ![3, 0, 0]) = A := by
  intro A
  -- Step 1: Verify `spectralNorm A = 1`, `maxColEuclideanNorm A = 1`, `maxRowEuclideanNorm A = 1`.
  have hspec : spectralNorm A = 1 := by
    refine le_antisymm ?_ ?_
    · rw [spectralNorm_le_iff zero_le_one]
      intro x
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
      have h0 : (A *ᵥ x.ofLp) 0 = x.ofLp 0 := by
        simp [A, mulVec, dotProduct, Fin.sum_univ_three]
      have h1 : (A *ᵥ x.ofLp) 1 = 0 := by
        simp [A, mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Fin.isValue, ofLp_toLpLin, toLin'_apply, Real.norm_eq_abs, sq_abs]
      rw [h0, h1]
      linarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
      have he₀ : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_three]
      have hAe₀ : ‖A.toEuclideanLin e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [e₀, A, toLpLin_apply, Fin.sum_univ_two]
      have hle := norm_toEuclideanLin_le_spectralNorm A e₀
      rwa [hAe₀, he₀, mul_one] at hle
  have hcol_euc : A.maxColEuclideanNorm = 1 := by
    refine le_antisymm ((maxColEuclideanNorm_le_iff_colL2Norm A zero_le_one).mpr fun j ↦ ?_) ?_
    · fin_cases j <;> simp [colL2Norm_eq_sqrt_sum, Fin.sum_univ_two, A]
    · have h0 : A.colL2Norm 0 = 1 := by
        simp [colL2Norm_eq_sqrt_sum, Fin.sum_univ_two, A]
      exact h0 ▸ colL2Norm_le_maxColEuclideanNorm A 0
  have hrow_euc : A.maxRowEuclideanNorm = 1 := by
    refine le_antisymm ((maxRowEuclideanNorm_le_iff_rowL2Norm A zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [rowL2Norm_def, Fin.sum_univ_three, A]
    · have h0 : A.rowL2Norm 0 = 1 := by
        simp [rowL2Norm_def, Fin.sum_univ_three, A]
      exact h0 ▸ rowL2Norm_le_maxRowEuclideanNorm A 0
  -- Step 2: Deduce dimensional scaling values, strict separations, and rank-one `polarFactor`.
  have hrms : rmsOpNorm A = Real.sqrt (3 / 2) := by
    rw [rmsOpNorm_def, hspec, mul_one]; norm_num
  have h1_lt_rms : 1 < rmsOpNorm A := by
    rw [hrms, Real.lt_sqrt (by norm_num)]; norm_num
  have hl2rms : A.l2ToRmsOpNorm = 1 / Real.sqrt 2 := by
    rw [l2ToRmsOpNorm_def, hspec, Fintype.card_fin]; norm_num
  have hcol_rms : A.maxColRMSNorm = 1 / Real.sqrt 2 := by
    rw [maxColRMSNorm_def, hcol_euc, Fintype.card_fin]; norm_num
  have hcol_lt : A.maxColRMSNorm < A.maxColEuclideanNorm := by
    rw [hcol_rms, hcol_euc, div_lt_one (Real.sqrt_pos.mpr (by norm_num)),
      Real.lt_sqrt (by norm_num)]
    norm_num
  have hrow_rms : A.rmsToLinftyOpNorm = Real.sqrt 3 := by
    rw [rmsToLinftyOpNorm_def, hrow_euc, Fintype.card_fin, mul_one]; norm_num
  have hrow_lt : A.maxRowEuclideanNorm < A.rmsToLinftyOpNorm := by
    rw [hrow_euc, hrow_rms, Real.lt_sqrt (by norm_num)]; norm_num
  have hpol_outer : polarFactor (vecMulVec ![1, 0] ![3, 0, 0]) = A := by
    rw [polarFactor_vecMulVec]
    have ha_norm : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]
    have hb_norm : ‖WithLp.toLp 2 (![3, 0, 0] : Fin 3 → ℝ)‖ = 3 := by
      rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_three, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vecMulVec_apply, l2Normalize_apply, ha_norm, hb_norm, A]
  exact ⟨hspec, hrms, h1_lt_rms, hl2rms, hcol_euc, hcol_rms, hcol_lt, hrow_euc, hrow_rms,
    hrow_lt, hpol_outer⟩

-- Rank-deficient `Fin 2 × Fin 2` check for `polarFactor` LMO non-uniqueness: on
-- `A = diag(2, 0)`, `polarFactor A = diag(1, 0)`, and both `-polarFactor A` and `-I_2` solve the
-- spectral unit-ball LMO attaining `-2`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![2, 0], ![0, 0]]
    let E₀ : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 0], ![0, 0]]
    let V₁ : Matrix (Fin 2) (Fin 2) ℝ := -E₀
    let V₂ : Matrix (Fin 2) (Fin 2) ℝ := -of ![![1, 0], ![0, 1]]
    polarFactor A = E₀ ∧
      A.colL2Normalize = E₀ ∧
      A.entrySign = E₀ ∧
      Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm 1) A V₁ ∧
      Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm 1) A V₂ ∧
      V₁ ≠ V₂ ∧
      ⟪A, V₁⟫_ℝ = -2 := by
  intro A E₀ V₁ V₂
  have hpol : polarFactor A = E₀ := polarFactor_diag_two_zero_eq
  have hcol : A.colL2Normalize = E₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [colL2Normalize_apply, colL2Norm_eq_sqrt_sum, Fin.sum_univ_two, A, E₀]
  have hsign : A.entrySign = E₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [entrySign_apply, A, E₀, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLMO1 : Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm 1) A V₁ := by
    have h := (isLinearMinOracle_spectralBall_polarFactor (r := 1) zero_le_one A).1
    simpa only [one_smul, hpol] using h
  have hV₂_spec : spectralNorm V₂ ≤ 1 := by
    rw [spectralNorm_neg, spectralNorm_le_iff zero_le_one]
    intro x
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hLMO2 : Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm 1) A V₂ := by
    rw [Optimization.isLinearMinOracle_iff]
    refine ⟨hV₂_spec, fun Z hZ ↦ ?_⟩
    have hV1_min := (Optimization.isLinearMinOracle_iff.mp hLMO1).2 Z hZ
    have hdot12 : ⟪A, V₁⟫_ℝ = ⟪A, V₂⟫_ℝ := by
      rw [matInner_eq_frobeniusBilin, matInner_eq_frobeniusBilin, frobeniusBilin_apply,
        frobeniusBilin_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [A, E₀, V₁, V₂]
    linarith
  have hne : V₁ ≠ V₂ := by
    intro h; have h11 := congr_fun (congr_fun h 1) 1; simp [E₀, V₁, V₂] at h11
  have hdot1 : ⟪A, V₁⟫_ℝ = -2 := by
    rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [A, E₀, V₁]
  exact ⟨hpol, hcol, hsign, hLMO1, hLMO2, hne, hdot1⟩

-- Sharpness counterexamples on `Fin 2 × Fin 2`: wrong-sign `+polarFactor A` and over-scaled
-- `-(2 • polarFactor A)` fail the spectral unit-ball LMO for `A = diag(2, 0)`, while
-- `colL2Normalize` and `rowL2Normalize` strictly separate on `of ![![3, 4], ![0, 0]]`.
private theorem lmo_sharpness_counterexamples_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![2, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := of ![![3, 4], ![0, 0]]
    ¬ Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm 1) A (polarFactor A) ∧
      ¬ Optimization.IsLinearMinOracle (Optimization.normBall spectralNorm 1) A
          (-((2 : ℝ) • polarFactor A)) ∧
      B.colL2Normalize ≠ B.rowL2Normalize := by
  intro A B
  have hpol : polarFactor A = of ![![1, 0], ![0, 0]] := polarFactor_diag_two_zero_eq
  have hnot_sign : ¬ Optimization.IsLinearMinOracle
      (Optimization.normBall spectralNorm 1) A (polarFactor A) := by
    intro h
    have hle := (Optimization.isLinearMinOracle_iff.mp h).2 (-polarFactor A) <| by
      rw [Optimization.mem_normBall_iff, spectralNorm_neg]; exact spectralNorm_polarFactor_le_one A
    have hpos : ⟪A, polarFactor A⟫_ℝ = 2 := by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, hpol, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [A]
    have hneg : ⟪A, -polarFactor A⟫_ℝ = -2 := by rw [inner_neg_right, hpos]
    linarith
  have hnot_rad : ¬ Optimization.IsLinearMinOracle
      (Optimization.normBall spectralNorm 1) A (-((2 : ℝ) • polarFactor A)) := by
    intro h
    have hmem : spectralNorm (-((2 : ℝ) • polarFactor A)) ≤ 1 :=
      (Optimization.isLinearMinOracle_iff.mp h).1
    have hsp : spectralNorm (polarFactor A) = 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [spectralNorm_eq_l2OpNorm]
      exact l2_opNorm_polarFactor_eq_one fun h0 ↦ by
        have := congr_fun (congr_fun h0 0) 0; norm_num [A] at this
    rw [spectralNorm_neg, spectralNorm_smul (2 : ℝ) (polarFactor A), abs_of_pos (by norm_num),
      hsp, mul_one] at hmem
    linarith
  have hsep : B.colL2Normalize ≠ B.rowL2Normalize := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [colL2Normalize_apply, rowL2Normalize_apply, colL2Norm_eq_sqrt_sum,
      rowL2Norm_def, Fin.sum_univ_two, B, _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one] at h00
    norm_num at h00
    have hsq9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq9, hsq25] at h00
    linarith
  exact ⟨hnot_sign, hnot_rad, hsep⟩

end Examples

end PaperLib.Matrix
