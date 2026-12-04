/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedAdditiveSchwarz
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Spectral Extremal Bridges, Weighted Operator Norms, and Riccati Perturbation Theory

Quantitative spectral, operator-norm, and perturbation foundations for discrete-time
linear-quadratic regulation (LQR) and the discrete-time algebraic Riccati equation (DARE) over
$\mathbb{R}$, built on canonical `Matrix.IsHermitian.eigenvalues₀`, `Matrix.l2CondNumber`,
`Matrix.weightedNorm`, `Matrix.weightedOpNorm`, and `Matrix.PosDef.posDef_cfcSqrt`:

1. **Symmetric spectral extremal bridges**: quadratic-form `ℓ²` operator-norm criterion
   (`Matrix.l2_opNorm_le_of_posSemidef_quad`), exact spectral-norm eigenvalue identities
   (`Matrix.l2_opNorm_eq_eigenvalues₀_zero`,
   `Matrix.PosDef.l2_opNorm_inv_eq_inv_eigenvalues₀_last`,
   `Matrix.PosDef.l2_opNorm_inv_le_inv_eigenvalues₀_last`), and condition-number identity
   `W.l2CondNumber = λ_max(W) / λ_min(W)`
   (`Matrix.PosDef.l2CondNumber_eq_eigenvalues₀_zero_div_last`).
2. **`W`-induced matrix operator norm and Schur stability** (extending
   `PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedAdditiveSchwarz`): action on
   `Matrix.weightedNorm` (`Matrix.weightedNorm_mulVec_toEuclideanLin_le`), empty-index-free
   identity and power submultiplicativity (`Matrix.weightedOpNorm_one_le`,
   `Matrix.weightedOpNorm_pow_le_of_posDef`), condition-number equivalence with the `ℓ²` operator
   norm (`Matrix.weightedOpNorm_le_sqrt_l2CondNumber_mul_l2_opNorm`,
   `Matrix.l2_opNorm_le_sqrt_l2CondNumber_mul_weightedOpNorm`), weighted contraction Schur stability
   (`Matrix.isSchurStable_of_weightedOpNorm_lt_one`), and gain-perturbation closed-loop stability
   (`Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub`).
3. **Stein contraction, exact Riccati difference, value-iteration convergence, and Woodbury**:
   strict positive definiteness of DARE solutions with $Q \succ 0$
   (`Matrix.posDef_of_dare_of_posDef`), closed-loop $P$-weighted contraction bound
   `≤ √(1 - λ_min(Q) / λ_max(P))` (`Matrix.weightedOpNorm_closedLoop_le_of_dare`,
   `Matrix.weightedOpNorm_closedLoop_lt_one_of_dare`), Kalman gain Lipschitz difference
   (`Matrix.lqrGain_sub_lqrGain`, `Matrix.l2_opNorm_lqrGain_sub_le`), exact bilinear Riccati
   difference (`Matrix.riccatiStep_sub_riccatiStep_eq_bilinear`) and Loewner linearization bound
   (`Matrix.posSemidef_transpose_closedLoop_mul_sub_riccatiStep_sub`), geometric convergence of
   value iteration from $P_f \succeq P$ (`Matrix.riccatiIter_sub_dare_bounds`,
   `Matrix.l2_opNorm_riccatiIter_sub_dare_le`), policy-evaluation Lyapunov operator
   `Matrix.lyapunovStep` and DARE error sandwich (`Matrix.lyapunovStep_sub_riccatiStep`,
   `Matrix.lyapunovStep_sub_dare_bounds`), Woodbury identity (`Matrix.isUnit_one_add_mul_inv_mul`,
   `Matrix.woodbury_sub_inv_mul`, `Matrix.weightedOpNorm_woodbury_inv_le_one`), and concrete `Fin 2`
   witnesses.

## Main declarations

- `Matrix.l2_opNorm_le_of_posSemidef_quad`, `Matrix.l2_opNorm_eq_eigenvalues₀_zero`,
  `Matrix.PosDef.l2_opNorm_inv_eq_inv_eigenvalues₀_last`,
  `Matrix.PosDef.l2_opNorm_inv_le_inv_eigenvalues₀_last`,
  `Matrix.PosDef.l2CondNumber_eq_eigenvalues₀_zero_div_last`.
- `Matrix.weightedOpNorm_sub_le`, `Matrix.weightedNorm_mulVec_toEuclideanLin_le`,
  `Matrix.weightedOpNorm_one_le`, `Matrix.weightedOpNorm_pow_le_of_posDef`,
  `Matrix.weightedOpNorm_le_sqrt_l2CondNumber_mul_l2_opNorm`,
  `Matrix.l2_opNorm_le_sqrt_l2CondNumber_mul_weightedOpNorm`,
  `Matrix.isSchurStable_of_weightedOpNorm_lt_one`,
  `Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub`.
- `Matrix.posDef_of_dare_of_posDef`, `Matrix.weightedOpNorm_closedLoop_le_of_dare`,
  `Matrix.weightedOpNorm_closedLoop_lt_one_of_dare`, `Matrix.isSchurStable_closedLoop_of_dare`,
  `Matrix.lqrGain_sub_lqrGain`, `Matrix.l2_opNorm_lqrGain_sub_le`,
  `Matrix.riccatiStep_sub_riccatiStep_eq_bilinear`,
  `Matrix.posSemidef_transpose_closedLoop_mul_sub_riccatiStep_sub`,
  `Matrix.riccatiIter_sub_dare_bounds`, `Matrix.l2_opNorm_riccatiIter_sub_dare_le`,
  `Matrix.lyapunovStep`, `Matrix.lyapunovStep_sub_riccatiStep`,
  `Matrix.lyapunovStep_sub_dare_bounds`, `Matrix.isUnit_one_add_mul_inv_mul`,
  `Matrix.woodbury_sub_inv_mul`, `Matrix.weightedOpNorm_woodbury_inv_le_one`,
  `Matrix.exists_weightedOpNorm_contraction_witness_fin_two`,
  `Matrix.exists_noncommuting_woodbury_norm_gt_one_fin_two`.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Matrix

section ScopedL2Operator

open scoped Matrix.Norms.L2Operator

/-! ### Private matrix quadratic-form, unit, square-root, and Euclidean helpers -/

section PrivateHelpers

private lemma isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : IsUnit U) : IsUnit U.det :=
  (Matrix.isUnit_iff_isUnit_det U).mp hU

private lemma mul_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : IsUnit U) : U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U (isUnit_det_of_isUnit hU)

private lemma inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : IsUnit U) : U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U (isUnit_det_of_isUnit hU)

private lemma inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (hM : IsUnit M) (hNM : N * M = 1) : M⁻¹ = N := by
  calc M⁻¹ = 1 * M⁻¹ := (Matrix.one_mul _).symm
    _ = (N * M) * M⁻¹ := by rw [hNM]
    _ = N := by rw [Matrix.mul_assoc, mul_inv_of_isUnit hM, Matrix.mul_one]

private lemma inv_mul_mul_cancel_assoc {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : IsUnit S) (A B : Matrix n n ℝ) :
    A * (S⁻¹ * (S * B)) = A * B := by
  rw [← Matrix.mul_assoc S⁻¹ S B, inv_mul_of_isUnit hS, Matrix.one_mul]

private lemma isSymm_cfcSqrt {n : Type*} [Fintype n]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint]
    (W : Matrix n n ℝ) : (CFC.sqrt W).IsSymm :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian.isSymm

private lemma cfcSqrt_mul_cfcSqrt {n : Type*} [Fintype n]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) : CFC.sqrt W * CFC.sqrt W = W :=
  CFC.sqrt_mul_sqrt_self W hW.nonneg

private lemma symm_mulVec_dotProduct_mulVec {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : Sᵀ = S) (x : n → ℝ) :
    (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ ((S * S) *ᵥ x) := by
  calc (S *ᵥ x) ⬝ᵥ (S *ᵥ x)
      = (Sᵀ *ᵥ x) ⬝ᵥ (S *ᵥ x) := by rw [hS]
    _ = (x ᵥ* Sᵀᵀ) ⬝ᵥ (S *ᵥ x) := by rw [vecMul_transpose]
    _ = (x ᵥ* S) ⬝ᵥ (S *ᵥ x) := by rw [Matrix.transpose_transpose]
    _ = x ⬝ᵥ (S *ᵥ (S *ᵥ x)) := (dotProduct_mulVec x S (S *ᵥ x)).symm
    _ = x ⬝ᵥ ((S * S) *ᵥ x) := by rw [mulVec_mulVec]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

private lemma inner_toEuclideanLin_toLp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : n → ℝ) :
    ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (M *ᵥ x) := by
  simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M (WithLp.toLp 2 x) (WithLp.toLp 2 x)

private lemma inv_cfcSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosDef) (hSunit : IsUnit (CFC.sqrt W)) :
    (CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹ = W⁻¹ := by
  have hsq : CFC.sqrt W * CFC.sqrt W = W := cfcSqrt_mul_cfcSqrt hW.posSemidef
  have hmul : ((CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹) * W = 1 := by
    calc ((CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹) * W
        = ((CFC.sqrt W)⁻¹ * (CFC.sqrt W)⁻¹) * (CFC.sqrt W * CFC.sqrt W) := by
            conv_lhs => arg 2; rw [← hsq]
      _ = (CFC.sqrt W)⁻¹ * ((CFC.sqrt W)⁻¹ * CFC.sqrt W) * CFC.sqrt W := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_mul_of_isUnit hSunit, Matrix.mul_one, inv_mul_of_isUnit hSunit]
  exact (inv_eq_of_mul_eq_one hW.isUnit hmul).symm

private lemma toEuclideanLin_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ).toEuclideanLin x = x := by
  simp [toEuclideanLin]

private lemma l2_opNorm_inv_le_of_le_quad {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.PosDef) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Z *ᵥ x)) :
    ‖Z⁻¹‖ ≤ c⁻¹ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
  rw [toEuclideanCLM_apply]
  set y : EuclideanSpace ℝ n := Z⁻¹.toEuclideanLin x
  have hZy : Z.toEuclideanLin y = x := by
    rw [show Z.toEuclideanLin y = (Z * Z⁻¹).toEuclideanLin x from toEuclideanLin_mul_apply Z Z⁻¹ x,
      mul_inv_of_isUnit hZ.isUnit, toEuclideanLin_one_apply]
  have h1 : c * ‖y‖ ^ 2 ≤ ⟪y, Z.toEuclideanLin y⟫_ℝ := by
    have hq := hquad y.ofLp
    rwa [← norm_toLp_two_sq, WithLp.toLp_ofLp, ← inner_toEuclideanLin_toLp Z y.ofLp,
      WithLp.toLp_ofLp] at hq
  rw [hZy] at h1
  have hcs : c * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := h1.trans (real_inner_le_norm y x)
  by_cases hy : ‖y‖ = 0
  · rw [hy]; positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hmul : c * ‖y‖ ≤ ‖x‖ := by
      have h' : (c * ‖y‖) * ‖y‖ ≤ ‖x‖ * ‖y‖ := by linarith [sq ‖y‖]
      exact le_of_mul_le_mul_right h' hy_pos
    exact (le_inv_mul_iff₀ hc).mpr hmul

private lemma eigenvalues₀_last_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

private lemma eigenvalues₀_zero_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {W : Matrix n n ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hlast_le : hW.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  exact (eigenvalues₀_last_pos hW).trans_le hlast_le

end PrivateHelpers

/-! ### Section 1: Symmetric Spectral Extremal Bridges -/

section SpectralExtremal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Quadratic-form `ℓ²` operator-norm bound for positive-semidefinite matrices**: if `M ≥ 0`
and `x ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ x)` for all `x` with `0 ≤ C`, then `‖M‖ ≤ C` (including on empty
index types). -/
theorem l2_opNorm_le_of_posSemidef_quad {M : Matrix n n ℝ} (hM : M.PosSemidef) {C : ℝ}
    (hC : 0 ≤ C) (hquad : ∀ x : n → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ x)) :
    ‖M‖ ≤ C := by
  set S := CFC.sqrt M
  have hS_symm : Sᵀ = S := (isSymm_cfcSqrt M).eq
  have hS_sq : S * S = M := cfcSqrt_mul_cfcSqrt hM
  have hM_eq : Sᴴ * S = M := by
    rw [conjTranspose_eq_transpose_of_trivial, hS_symm, hS_sq]
  have hS_op : ‖toEuclideanCLM (𝕜 := ℝ) S‖ ≤ √C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun v ↦ ?_
    have hsq : ‖toEuclideanCLM (𝕜 := ℝ) S v‖ ^ 2 ≤ (√C * ‖v‖) ^ 2 := by
      have hv_eq : toEuclideanCLM (𝕜 := ℝ) S v = WithLp.toLp 2 (S *ᵥ v.ofLp) :=
        toEuclideanCLM_toLp S v.ofLp
      rw [hv_eq, norm_toLp_two_sq, symm_mulVec_dotProduct_mulVec hS_symm v.ofLp, hS_sq,
        mul_pow, Real.sq_sqrt hC, norm_toLp_two_sq]
      exact hquad v.ofLp
    exact le_of_sq_le_sq hsq (by positivity)
  have hS_norm : ‖S‖ ≤ √C := by simpa [l2_opNorm_toEuclideanCLM] using hS_op
  calc ‖M‖ = ‖Sᴴ * S‖ := by rw [hM_eq]
    _ = ‖S‖ * ‖S‖ := l2_opNorm_conjTranspose_mul_self S
    _ ≤ √C * √C := mul_self_le_mul_self (norm_nonneg S) hS_norm
    _ = C := Real.mul_self_sqrt hC

/-- **Exact `ℓ²` operator norm of a positive-semidefinite matrix**: for `W.PosSemidef` on a
nonempty finite index type, `‖W‖` equals its largest eigenvalue
`hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem l2_opNorm_eq_eigenvalues₀_zero [Nonempty n] {W : Matrix n n ℝ} (hW : W.PosSemidef) :
    ‖W‖ = hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  refine le_antisymm ?_ ?_
  · rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (hW.eigenvalues₀_nonneg _) fun x ↦ ?_
    simpa only [toEuclideanCLM_apply] using hW.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x
  · have hT := isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
    set u := b idx
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
    have heig : W.toEuclideanLin u = hW.isHermitian.eigenvalues₀ idx • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hle : ‖toEuclideanCLM (𝕜 := ℝ) W u‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) W‖ * ‖u‖ :=
      ContinuousLinearMap.le_opNorm _ u
    rw [toEuclideanCLM_apply, heig, norm_smul, Real.norm_of_nonneg (hW.eigenvalues₀_nonneg idx),
      hu_norm, mul_one, mul_one, l2_opNorm_toEuclideanCLM] at hle
    exact hle

/-- **Exact `ℓ²` operator norm of the inverse of a positive-definite matrix**: for `W.PosDef`
on a nonempty finite index type, `‖W⁻¹‖` equals the reciprocal of its smallest eigenvalue
`(hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, _⟩)⁻¹`. -/
theorem PosDef.l2_opNorm_inv_eq_inv_eigenvalues₀_last [Nonempty n] {W : Matrix n n ℝ}
    (hW : W.PosDef) :
    ‖W⁻¹‖ = (hW.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ := by
  set lamMin := hW.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_pos : 0 < lamMin := eigenvalues₀_last_pos hW
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_inv_le_of_le_quad hW hlam_pos fun x ↦ ?_
    have hr := hW.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
      (WithLp.toLp 2 x)
    rwa [norm_toLp_two_sq, inner_toEuclideanLin_toLp] at hr
  · have hT := isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set u := b idx
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
    have heig : W.toEuclideanLin u = lamMin • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hinv_eig : W⁻¹.toEuclideanLin u = lamMin⁻¹ • u := by
      have hcomp : W⁻¹.toEuclideanLin (W.toEuclideanLin u) = u := by
        rw [toEuclideanLin_mul_apply, inv_mul_of_isUnit hW.isUnit, toEuclideanLin_one_apply]
      rw [heig, map_smul] at hcomp
      have hmul := congrArg (lamMin⁻¹ • ·) hcomp
      rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at hmul
      exact hmul
    have hle : ‖toEuclideanCLM (𝕜 := ℝ) W⁻¹ u‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) W⁻¹‖ * ‖u‖ :=
      ContinuousLinearMap.le_opNorm _ u
    rw [toEuclideanCLM_apply, hinv_eig, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), hu_norm, mul_one, mul_one,
      l2_opNorm_toEuclideanCLM] at hle
    exact hle

/-- **`ℓ²` operator-norm bound on the inverse of a positive-definite matrix**: for `W.PosDef`
on a nonempty finite index type,
`‖W⁻¹‖ ≤ (hW.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, _⟩)⁻¹`. -/
theorem PosDef.l2_opNorm_inv_le_inv_eigenvalues₀_last [Nonempty n] {W : Matrix n n ℝ}
    (hW : W.PosDef) :
    ‖W⁻¹‖ ≤ (hW.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ :=
  (hW.l2_opNorm_inv_eq_inv_eigenvalues₀_last).le

/-- **Spectral condition number identity**: for `W.PosDef` on a nonempty finite index type,
`W.l2CondNumber` equals `λ_max(W) / λ_min(W)`. -/
theorem PosDef.l2CondNumber_eq_eigenvalues₀_zero_div_last [Nonempty n] {W : Matrix n n ℝ}
    (hW : W.PosDef) :
    W.l2CondNumber = hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
      hW.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [l2CondNumber_def, l2_opNorm_eq_eigenvalues₀_zero hW.posSemidef,
    hW.l2_opNorm_inv_eq_inv_eigenvalues₀_last, div_eq_mul_inv]

end SpectralExtremal

/-! ### Section 2: `W`-Induced Matrix Operator Norm & Schur Stability -/

section WeightedNorms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Triangle inequality for differences in `Matrix.weightedOpNorm`. -/
theorem weightedOpNorm_sub_le (W X Y : Matrix n n ℝ) :
    weightedOpNorm W (X - Y) ≤ weightedOpNorm W X + weightedOpNorm W Y := by
  rw [weightedOpNorm_def, weightedOpNorm_def, weightedOpNorm_def, Matrix.mul_sub, Matrix.sub_mul]
  exact norm_sub_le _ _

/-- Compatibility with `Matrix.weightedNorm` (`PaperLib/Analysis/Matrix/WeightedNorm.lean`):
for `W.PosDef`, `weightedNorm W (X.toEuclideanLin x) ≤ weightedOpNorm W X * weightedNorm W x`. -/
theorem weightedNorm_mulVec_toEuclideanLin_le {W : Matrix n n ℝ} (hW : W.PosDef)
    (X : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    weightedNorm W (X.toEuclideanLin x) ≤ weightedOpNorm W X * weightedNorm W x := by
  have hS := hW.posDef_cfcSqrt.1
  have hS_fac : (CFC.sqrt W)ᵀ * CFC.sqrt W = W := by
    rw [(isSymm_cfcSqrt W).eq, cfcSqrt_mul_cfcSqrt hW.posSemidef]
  rw [weightedNorm_eq_norm_toEuclideanLin hS_fac, weightedNorm_eq_norm_toEuclideanLin hS_fac,
    weightedOpNorm_def]
  have hact : (CFC.sqrt W).toEuclideanLin (X.toEuclideanLin x) =
      (CFC.sqrt W * X * (CFC.sqrt W)⁻¹).toEuclideanLin ((CFC.sqrt W).toEuclideanLin x) := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      Matrix.mul_assoc (CFC.sqrt W * X), inv_mul_of_isUnit hS.isUnit, Matrix.mul_one]
  rw [hact, ← toEuclideanCLM_apply]
  simpa only [l2_opNorm_toEuclideanCLM] using
    ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W * X * (CFC.sqrt W)⁻¹))
      ((CFC.sqrt W).toEuclideanLin x)

/-- Identity bound `weightedOpNorm W 1 ≤ 1` for positive-definite `W` (including empty `n`). -/
theorem weightedOpNorm_one_le {W : Matrix n n ℝ} (hW : W.PosDef) :
    weightedOpNorm W 1 ≤ 1 := by
  have hS := hW.posDef_cfcSqrt.1
  rw [weightedOpNorm_def, Matrix.mul_one, mul_inv_of_isUnit hS.isUnit]
  exact l2_opNorm_one_le

/-- Power submultiplicativity `weightedOpNorm W (X ^ k) ≤ weightedOpNorm W X ^ k` for
positive-definite `W` without requiring `[Nonempty n]`. -/
theorem weightedOpNorm_pow_le_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef)
    (X : Matrix n n ℝ) (k : ℕ) :
    weightedOpNorm W (X ^ k) ≤ weightedOpNorm W X ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact weightedOpNorm_one_le hW
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (weightedOpNorm_mul_le hW (X ^ k) X).trans
      (mul_le_mul_of_nonneg_right ih (weightedOpNorm_nonneg W X))

private lemma l2_opNorm_cfcSqrt_mul_inv_eq {W : Matrix n n ℝ} (hW : W.PosDef) :
    ‖CFC.sqrt W‖ * ‖(CFC.sqrt W)⁻¹‖ = √W.l2CondNumber := by
  set S := CFC.sqrt W
  have hS := hW.posDef_cfcSqrt.1
  have hS_symm : Sᵀ = S := (isSymm_cfcSqrt W).eq
  have hS_sq : S * S = W := cfcSqrt_mul_cfcSqrt hW.posSemidef
  have hW_norm : ‖W‖ = ‖S‖ ^ 2 := by
    have hmul : Sᴴ * S = W := by rw [conjTranspose_eq_transpose_of_trivial, hS_symm, hS_sq]
    rw [← hmul, l2_opNorm_conjTranspose_mul_self S, sq]
  have hSinv_sq : S⁻¹ * S⁻¹ = W⁻¹ := inv_cfcSqrt_mul_self hW hS.isUnit
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hWinv_norm : ‖W⁻¹‖ = ‖S⁻¹‖ ^ 2 := by
    have hmul : (S⁻¹)ᴴ * S⁻¹ = W⁻¹ := by
      rw [conjTranspose_eq_transpose_of_trivial, hSinv_symm, hSinv_sq]
    rw [← hmul, l2_opNorm_conjTranspose_mul_self S⁻¹, sq]
  rw [l2CondNumber_def, hW_norm, hWinv_norm, ← mul_pow, Real.sqrt_sq (by positivity)]

/-- Condition-number comparison `weightedOpNorm W X ≤ √(W.l2CondNumber) * ‖X‖` for
positive-definite `W` (including empty index types). -/
theorem weightedOpNorm_le_sqrt_l2CondNumber_mul_l2_opNorm
    {W : Matrix n n ℝ} (hW : W.PosDef) (X : Matrix n n ℝ) :
    weightedOpNorm W X ≤ √W.l2CondNumber * ‖X‖ := by
  rw [weightedOpNorm_def, ← l2_opNorm_cfcSqrt_mul_inv_eq hW]
  calc ‖CFC.sqrt W * X * (CFC.sqrt W)⁻¹‖
      ≤ ‖CFC.sqrt W * X‖ * ‖(CFC.sqrt W)⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (‖CFC.sqrt W‖ * ‖X‖) * ‖(CFC.sqrt W)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖CFC.sqrt W‖ * ‖(CFC.sqrt W)⁻¹‖) * ‖X‖ := by ring

/-- Condition-number comparison `‖X‖ ≤ √(W.l2CondNumber) * weightedOpNorm W X` for
positive-definite `W` (including empty index types). -/
theorem l2_opNorm_le_sqrt_l2CondNumber_mul_weightedOpNorm
    {W : Matrix n n ℝ} (hW : W.PosDef) (X : Matrix n n ℝ) :
    ‖X‖ ≤ √W.l2CondNumber * weightedOpNorm W X := by
  have hS := hW.posDef_cfcSqrt.1
  have hX : (CFC.sqrt W)⁻¹ * (CFC.sqrt W * X * (CFC.sqrt W)⁻¹) * CFC.sqrt W = X := by
    simp only [Matrix.mul_assoc]
    rw [inv_mul_of_isUnit hS.isUnit, Matrix.mul_one, ← Matrix.mul_assoc,
      inv_mul_of_isUnit hS.isUnit, Matrix.one_mul]
  rw [weightedOpNorm_def, ← l2_opNorm_cfcSqrt_mul_inv_eq hW]
  calc ‖X‖ = ‖(CFC.sqrt W)⁻¹ * (CFC.sqrt W * X * (CFC.sqrt W)⁻¹) * CFC.sqrt W‖ := by rw [hX]
    _ ≤ ‖(CFC.sqrt W)⁻¹ * (CFC.sqrt W * X * (CFC.sqrt W)⁻¹)‖ * ‖CFC.sqrt W‖ :=
        l2_opNorm_mul _ _
    _ ≤ (‖(CFC.sqrt W)⁻¹‖ * ‖CFC.sqrt W * X * (CFC.sqrt W)⁻¹‖) * ‖CFC.sqrt W‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖CFC.sqrt W‖ * ‖(CFC.sqrt W)⁻¹‖) * ‖CFC.sqrt W * X * (CFC.sqrt W)⁻¹‖ := by ring

/-- **Weighted contraction implies Schur stability**: if `W.PosDef` and `weightedOpNorm W X < 1`,
then `X` is Schur stable (`X ^ k → 0` as `k → ∞`), without requiring `[Nonempty n]`. -/
theorem isSchurStable_of_weightedOpNorm_lt_one {W : Matrix n n ℝ} (hW : W.PosDef)
    {X : Matrix n n ℝ} (hlt : weightedOpNorm W X < 1) :
    X.IsSchurStable := by
  have hS := hW.posDef_cfcSqrt.1
  set S := CFC.sqrt W
  set M := S * X * S⁻¹
  have hM_pow : ∀ k : ℕ, M ^ k = S * (X ^ k) * S⁻¹ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, mul_inv_of_isUnit hS.isUnit]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      dsimp only [M]
      simp only [Matrix.mul_assoc]
      rw [inv_mul_mul_cancel_assoc hS.isUnit]
  have hX_pow : ∀ k : ℕ, X ^ k = S⁻¹ * (M ^ k) * S := fun k ↦ by
    rw [hM_pow k]
    simp only [Matrix.mul_assoc]
    rw [inv_mul_of_isUnit hS.isUnit, Matrix.mul_one, ← Matrix.mul_assoc,
      inv_mul_of_isUnit hS.isUnit, Matrix.one_mul]
  have hM_tendsto : Tendsto (fun k : ℕ ↦ M ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
  have hcont : Continuous (fun Z : Matrix n n ℝ ↦ S⁻¹ * Z * S) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  rw [isSchurStable_iff]
  simpa only [Function.comp_def, hX_pow, Matrix.mul_zero, Matrix.zero_mul] using
    (hcont.tendsto 0).comp hM_tendsto

/-- **Gain-perturbation closed-loop Schur stability**: if `P.PosDef` and
`√(P.l2CondNumber) * ‖B‖ * ‖Ktilde - K‖ < 1 - weightedOpNorm P (A - B * K)`, then
`weightedOpNorm P (A - B * Ktilde) < 1` and `A - B * Ktilde` is Schur stable. -/
theorem isSchurStable_closedLoop_of_l2_opNorm_sub
    {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K Ktilde : Matrix m n ℝ)
    {P : Matrix n n ℝ} (hP : P.PosDef)
    (hbound : √P.l2CondNumber * ‖B‖ * ‖Ktilde - K‖ <
      1 - weightedOpNorm P (A - B * K)) :
    weightedOpNorm P (A - B * Ktilde) < 1 ∧ (A - B * Ktilde).IsSchurStable := by
  have hsplit : A - B * Ktilde = (A - B * K) - B * (Ktilde - K) := by
    rw [Matrix.mul_sub]; abel
  have htri : weightedOpNorm P (A - B * Ktilde) ≤
      weightedOpNorm P (A - B * K) + weightedOpNorm P (B * (Ktilde - K)) := by
    rw [hsplit]
    exact weightedOpNorm_sub_le P (A - B * K) (B * (Ktilde - K))
  have hpert : weightedOpNorm P (B * (Ktilde - K)) ≤
      √P.l2CondNumber * ‖B‖ * ‖Ktilde - K‖ := by
    calc weightedOpNorm P (B * (Ktilde - K))
        ≤ √P.l2CondNumber * ‖B * (Ktilde - K)‖ :=
            weightedOpNorm_le_sqrt_l2CondNumber_mul_l2_opNorm hP _
      _ ≤ √P.l2CondNumber * (‖B‖ * ‖Ktilde - K‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mul B (Ktilde - K)) (Real.sqrt_nonneg _)
      _ = √P.l2CondNumber * ‖B‖ * ‖Ktilde - K‖ := by ring
  have hlt : weightedOpNorm P (A - B * Ktilde) < 1 := by linarith
  exact ⟨hlt, isSchurStable_of_weightedOpNorm_lt_one hP hlt⟩

end WeightedNorms

/-! ### Section 3: Stein Contraction, Riccati Perturbation, Value Iteration, and Woodbury -/

section RiccatiPerturbation

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Any positive-semidefinite DARE solution `riccatiStep A B Q R P = P` with `Q.PosDef` and
`R.PosDef` is strictly positive definite (`P.PosDef`). -/
theorem posDef_of_dare_of_posDef [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) :
    P.PosDef := by
  have hj := riccatiStep_eq_joseph A B hQ.posSemidef hR hP
  rw [hdare] at hj
  rw [hj, add_assoc]
  exact hQ.add_posSemidef
    ((posSemidef_transpose_mul_mul (lqrGain A B R P) hR.posSemidef).add
      (posSemidef_transpose_mul_mul (A - B * lqrGain A B R P) hP))

/-- **Explicit closed-loop Stein contraction rate for DARE solutions**: when `Q.PosDef`, `R.PosDef`,
`P.PosSemidef`, and `riccatiStep A B Q R P = P` on a nonempty finite index type `n`,
`weightedOpNorm P (A - B * lqrGain A B R P) ≤ √(1 - λ_min(Q) / λ_max(P))`. -/
theorem weightedOpNorm_closedLoop_le_of_dare [DecidableEq n] [Nonempty n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) :
    weightedOpNorm P (A - B * lqrGain A B R P) ≤
      √(1 - hQ.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  have hP_pos : P.PosDef := posDef_of_dare_of_posDef hQ hR hP hdare
  have hS := hP_pos.posDef_cfcSqrt.1
  set S := CFC.sqrt P
  set K := lqrGain A B R P
  set Acl := A - B * K
  set M := S * Acl * S⁻¹
  set qmin := hQ.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set pmax := hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hqmin_pos : 0 < qmin := eigenvalues₀_last_pos hQ
  have hpmax_pos : 0 < pmax := eigenvalues₀_zero_pos hP_pos
  have hS_symm : Sᵀ = S := (isSymm_cfcSqrt P).eq
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hS_sq : S * S = P := cfcSqrt_mul_cfcSqrt hP
  have hstein := steinLinearMap_of_dare hQ.posSemidef hR hP hdare
  rw [steinLinearMap_apply] at hstein
  have hAcl_eq : Aclᵀ * P * Acl = P - (Q + Kᵀ * R * K) := by rw [← hstein]; abel
  have hSinv_P_Sinv : S⁻¹ * P * S⁻¹ = 1 := by
    calc S⁻¹ * P * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_mul_of_isUnit hS.isUnit, mul_inv_of_isUnit hS.isUnit, Matrix.one_mul]
  have hMtM : Mᵀ * M = 1 - S⁻¹ * (Q + Kᵀ * R * K) * S⁻¹ := by
    calc Mᵀ * M
        = (S * Acl * S⁻¹)ᵀ * (S * Acl * S⁻¹) := rfl
      _ = (S⁻¹)ᵀ * Aclᵀ * Sᵀ * S * Acl * S⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * (Aclᵀ * P * Acl) * S⁻¹ := by
          rw [hSinv_symm, hS_symm]; simp only [Matrix.mul_assoc, hS_sq]
      _ = 1 - S⁻¹ * (Q + Kᵀ * R * K) * S⁻¹ := by
          rw [hAcl_eq, Matrix.mul_sub, Matrix.sub_mul, hSinv_P_Sinv]
  have hMtM_psd : (Mᵀ * M).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self M
  have hquad : ∀ x : n → ℝ, x ⬝ᵥ ((Mᵀ * M) *ᵥ x) ≤ (1 - qmin / pmax) * (x ⬝ᵥ x) := by
    intro x
    set y := S⁻¹ *ᵥ x
    have hSy : S *ᵥ y = x := by
      rw [mulVec_mulVec, mul_inv_of_isUnit hS.isUnit, one_mulVec]
    have hx_eq : x ⬝ᵥ x = y ⬝ᵥ (P *ᵥ y) := by
      rw [← hSy, symm_mulVec_dotProduct_mulVec hS_symm y, hS_sq]
    have hy_norm : pmax⁻¹ * (x ⬝ᵥ x) ≤ y ⬝ᵥ y := by
      rw [inv_mul_le_iff₀ hpmax_pos, hx_eq]
      have hr := hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
        (WithLp.toLp 2 y)
      rwa [inner_toEuclideanLin_toLp, norm_toLp_two_sq] at hr
    have hQy_ray : qmin * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y) := by
      have hr := hQ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
        (WithLp.toLp 2 y)
      rwa [norm_toLp_two_sq, inner_toEuclideanLin_toLp] at hr
    have hQy : (qmin / pmax) * (x ⬝ᵥ x) ≤ y ⬝ᵥ (Q *ᵥ y) := by
      calc (qmin / pmax) * (x ⬝ᵥ x) = qmin * (pmax⁻¹ * (x ⬝ᵥ x)) := by ring
        _ ≤ qmin * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hy_norm hqmin_pos.le
        _ ≤ y ⬝ᵥ (Q *ᵥ y) := hQy_ray
    have hKRK : 0 ≤ y ⬝ᵥ ((Kᵀ * R * K) *ᵥ y) :=
      posSemidef_quad_nonneg (posSemidef_transpose_mul_mul K hR.posSemidef) y
    have hSinv_quad : x ⬝ᵥ ((S⁻¹ * (Q + Kᵀ * R * K) * S⁻¹) *ᵥ x) =
        y ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ ((Kᵀ * R * K) *ᵥ y) := by
      have h1 : S⁻¹ * (Q + Kᵀ * R * K) * S⁻¹ = (S⁻¹)ᵀ * (Q + Kᵀ * R * K) * S⁻¹ := by
        rw [hSinv_symm]
      rw [h1, dotProduct_transpose_mul_mul_mulVec, add_mulVec, dotProduct_add]
    rw [hMtM, sub_mulVec, one_mulVec, dotProduct_sub, hSinv_quad]
    linarith
  have hC_nonneg : 0 ≤ 1 - qmin / pmax := by
    obtain ⟨i⟩ := ‹Nonempty n›
    set e : n → ℝ := Pi.single i 1
    have hee : e ⬝ᵥ e = 1 := by simp [e]
    have h1 := hquad e
    rw [hee, mul_one] at h1
    exact (posSemidef_quad_nonneg hMtM_psd e).trans h1
  have hnorm_sq : ‖M‖ ^ 2 ≤ 1 - qmin / pmax := by
    have hM2 : ‖M‖ ^ 2 = ‖Mᵀ * M‖ := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self M, conjTranspose_eq_transpose_of_trivial]
    rw [hM2]
    exact l2_opNorm_le_of_posSemidef_quad hMtM_psd hC_nonneg hquad
  rw [weightedOpNorm_def]
  exact Real.le_sqrt_of_sq_le hnorm_sq

/-- **Strict closed-loop Stein contraction for DARE solutions**: when `Q.PosDef`, `R.PosDef`,
`P.PosSemidef`, and `riccatiStep A B Q R P = P`, `weightedOpNorm P (A - B * lqrGain A B R P) < 1`
(including on empty index types). -/
theorem weightedOpNorm_closedLoop_lt_one_of_dare [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) :
    weightedOpNorm P (A - B * lqrGain A B R P) < 1 := by
  by_cases hn : Nonempty n
  · have hP_pos : P.PosDef := posDef_of_dare_of_posDef hQ hR hP hdare
    have hratio : 0 < hQ.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      div_pos (eigenvalues₀_last_pos hQ) (eigenvalues₀_zero_pos hP_pos)
    have hlt : √(1 - hQ.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; norm_num; exact hratio
    exact (weightedOpNorm_closedLoop_le_of_dare hQ hR hP hdare).trans_lt hlt
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hzero : CFC.sqrt P * (A - B * lqrGain A B R P) * (CFC.sqrt P)⁻¹ = 0 :=
      Subsingleton.elim _ _
    rw [weightedOpNorm_def, hzero, norm_zero]
    exact zero_lt_one

/-- Corollary: any positive-semidefinite DARE solution with `Q.PosDef` and `R.PosDef` has a
Schur-stable closed-loop matrix `A - B * lqrGain A B R P`. -/
theorem isSchurStable_closedLoop_of_dare [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) :
    (A - B * lqrGain A B R P).IsSchurStable :=
  isSchurStable_of_weightedOpNorm_lt_one (posDef_of_dare_of_posDef hQ hR hP hdare)
    (weightedOpNorm_closedLoop_lt_one_of_dare hQ hR hP hdare)

/-- **Exact algebraic Kalman gain difference identity**: for `R.PosDef` and positive-semidefinite
`P₁, P₂`,
`lqrGain A B R P₁ - lqrGain A B R P₂ = (lqrControlHessian B R P₁)⁻¹ * Bᵀ * (P₁ - P₂) *
(A - B * lqrGain A B R P₂)`. -/
theorem lqrGain_sub_lqrGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    lqrGain A B R P₁ - lqrGain A B R P₂ =
      (lqrControlHessian B R P₁)⁻¹ * Bᵀ * (P₁ - P₂) * (A - B * lqrGain A B R P₂) := by
  set S₁ := lqrControlHessian B R P₁
  set S₂ := lqrControlHessian B R P₂
  set K₁ := lqrGain A B R P₁
  set K₂ := lqrGain A B R P₂
  have hS₁ : IsUnit S₁ := isUnit_lqrControlHessian B hR hP₁
  have hS₂ : IsUnit S₂ := isUnit_lqrControlHessian B hR hP₂
  have hmul₁ : S₁ * K₁ = Bᵀ * P₁ * A := lqrControlHessian_mul_lqrGain A B hS₁
  have hmul₂ : S₂ * K₂ = Bᵀ * P₂ * A := lqrControlHessian_mul_lqrGain A B hS₂
  have hRK₂ : R * K₂ = Bᵀ * P₂ * (A - B * K₂) := by
    have hS₂_def : S₂ * K₂ = R * K₂ + Bᵀ * P₂ * B * K₂ := by
      dsimp only [S₂]; rw [lqrControlHessian_def, Matrix.add_mul]
    rw [hmul₂] at hS₂_def
    rw [Matrix.mul_sub]
    simp only [Matrix.mul_assoc] at hS₂_def ⊢
    exact eq_sub_of_add_eq hS₂_def.symm
  have hS₁_diff : S₁ * (K₁ - K₂) = Bᵀ * (P₁ - P₂) * (A - B * K₂) := by
    calc S₁ * (K₁ - K₂)
        = S₁ * K₁ - S₁ * K₂ := Matrix.mul_sub S₁ K₁ K₂
      _ = Bᵀ * P₁ * A - (R + Bᵀ * P₁ * B) * K₂ := by
          rw [hmul₁]; dsimp only [S₁]; rw [lqrControlHessian_def]
      _ = Bᵀ * P₁ * A - (Bᵀ * P₂ * (A - B * K₂) + Bᵀ * P₁ * B * K₂) := by
          rw [Matrix.add_mul, hRK₂]
      _ = Bᵀ * (P₁ - P₂) * (A - B * K₂) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  calc K₁ - K₂ = 1 * (K₁ - K₂) := (Matrix.one_mul _).symm
    _ = (S₁⁻¹ * S₁) * (K₁ - K₂) := by rw [inv_mul_of_isUnit hS₁]
    _ = S₁⁻¹ * (S₁ * (K₁ - K₂)) := Matrix.mul_assoc _ _ _
    _ = S₁⁻¹ * Bᵀ * (P₁ - P₂) * (A - B * K₂) := by
        rw [hS₁_diff]; simp only [Matrix.mul_assoc]

/-- **Lipschitz operator-norm bound on Kalman gain difference**: when `[Nonempty m]`, `R.PosDef`,
`P₁.PosSemidef`, and `P₂.PosSemidef`,
`‖lqrGain A B R P₁ - lqrGain A B R P₂‖ ≤ (‖A - B * lqrGain A B R P₂‖ * ‖B‖ / λ_min(R)) *
‖P₁ - P₂‖`. -/
theorem l2_opNorm_lqrGain_sub_le [DecidableEq n] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {P₁ P₂ : Matrix n n ℝ} (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    ‖lqrGain A B R P₁ - lqrGain A B R P₂‖ ≤
      (‖A - B * lqrGain A B R P₂‖ * ‖B‖ /
        hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) * ‖P₁ - P₂‖ := by
  set S₁ := lqrControlHessian B R P₁
  have hS₁_pos : S₁.PosDef := posDef_lqrControlHessian B hR hP₁
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hrmin_pos : 0 < rmin := eigenvalues₀_last_pos hR
  have hSinv_le : ‖S₁⁻¹‖ ≤ rmin⁻¹ := by
    refine l2_opNorm_inv_le_of_le_quad hS₁_pos hrmin_pos fun u ↦ ?_
    have hr := hR.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
      (WithLp.toLp 2 u)
    rw [norm_toLp_two_sq, inner_toEuclideanLin_toLp] at hr
    have hBPB : 0 ≤ u ⬝ᵥ ((Bᵀ * P₁ * B) *ᵥ u) :=
      posSemidef_quad_nonneg (posSemidef_transpose_mul_mul B hP₁) u
    calc rmin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (R *ᵥ u) := hr
      _ ≤ u ⬝ᵥ (R *ᵥ u) + u ⬝ᵥ ((Bᵀ * P₁ * B) *ᵥ u) := le_add_of_nonneg_right hBPB
      _ = u ⬝ᵥ (S₁ *ᵥ u) := by
          dsimp only [S₁]; rw [lqrControlHessian_def, add_mulVec, dotProduct_add]
  have hBt : ‖Bᵀ‖ = ‖B‖ := by
    rw [← B.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  rw [lqrGain_sub_lqrGain A B hR hP₁ hP₂]
  calc ‖S₁⁻¹ * Bᵀ * (P₁ - P₂) * (A - B * lqrGain A B R P₂)‖
      ≤ ‖S₁⁻¹ * Bᵀ * (P₁ - P₂)‖ * ‖A - B * lqrGain A B R P₂‖ := l2_opNorm_mul _ _
    _ ≤ (‖S₁⁻¹ * Bᵀ‖ * ‖P₁ - P₂‖) * ‖A - B * lqrGain A B R P₂‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖S₁⁻¹‖ * ‖Bᵀ‖) * ‖P₁ - P₂‖) * ‖A - B * lqrGain A B R P₂‖ := by
        gcongr; exact l2_opNorm_mul _ _
    _ ≤ ((rmin⁻¹ * ‖B‖) * ‖P₁ - P₂‖) * ‖A - B * lqrGain A B R P₂‖ := by
        rw [hBt]; gcongr
    _ = (‖A - B * lqrGain A B R P₂‖ * ‖B‖ / rmin) * ‖P₁ - P₂‖ := by ring

/-- **Exact bilinear Riccati difference identity**: for `R.PosDef` and positive-semidefinite
`P₁, P₂`,
`riccatiStep A B Q R P₁ - riccatiStep A B Q R P₂ =
(A - B * lqrGain A B R P₂)ᵀ * (P₁ - P₂) * (A - B * lqrGain A B R P₁)`. -/
theorem riccatiStep_sub_riccatiStep_eq_bilinear [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    {P₁ P₂ : Matrix n n ℝ} (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    riccatiStep A B Q R P₁ - riccatiStep A B Q R P₂ =
      (A - B * lqrGain A B R P₂)ᵀ * (P₁ - P₂) * (A - B * lqrGain A B R P₁) := by
  set S₁ := lqrControlHessian B R P₁
  set S₂ := lqrControlHessian B R P₂
  set K₁ := lqrGain A B R P₁
  set K₂ := lqrGain A B R P₂
  have hS₁ : IsUnit S₁ := isUnit_lqrControlHessian B hR hP₁
  have hS₂ : IsUnit S₂ := isUnit_lqrControlHessian B hR hP₂
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hP₂symm : P₂.IsSymm := hP₂.isHermitian.isSymm
  have hS₂inv_symm : (S₂⁻¹)ᵀ = S₂⁻¹ := (isSymm_lqrControlHessian B hRsymm hP₂symm).inv.eq
  have hSK₁ : S₁ * K₁ = Bᵀ * P₁ * A := lqrControlHessian_mul_lqrGain A B hS₁
  have hKTS₂ : K₂ᵀ * S₂ = Aᵀ * P₂ * B :=
    transpose_lqrGain_mul_lqrControlHessian A B hRsymm hP₂symm hS₂
  have hBdiffB : Bᵀ * (P₁ - P₂) * B = S₁ - S₂ := by
    dsimp only [S₁, S₂]
    rw [lqrControlHessian_def, lqrControlHessian_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hcross : K₂ᵀ * Bᵀ * (P₁ - P₂) * B * K₁ =
      K₂ᵀ * (Bᵀ * P₁ * A) - Aᵀ * P₂ * B * K₁ := by
    calc K₂ᵀ * Bᵀ * (P₁ - P₂) * B * K₁
        = K₂ᵀ * (Bᵀ * (P₁ - P₂) * B) * K₁ := by simp only [Matrix.mul_assoc]
      _ = K₂ᵀ * (S₁ - S₂) * K₁ := by rw [hBdiffB]
      _ = K₂ᵀ * (S₁ * K₁) - (K₂ᵀ * S₂) * K₁ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = K₂ᵀ * (Bᵀ * P₁ * A) - Aᵀ * P₂ * B * K₁ := by rw [hSK₁, hKTS₂]
  have hcross' : K₂ᵀ * (Bᵀ * (P₁ * (B * K₁))) =
      (K₂ᵀ * (Bᵀ * (P₁ * A)) - Aᵀ * (P₂ * (B * K₁))) + K₂ᵀ * (Bᵀ * (P₂ * (B * K₁))) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at hcross
    exact sub_eq_iff_eq_add.mp hcross
  have hterm₁ :
      Aᵀ * (P₁ * (B * ((lqrControlHessian B R P₁)⁻¹ * (Bᵀ * (P₁ * A))))) =
        Aᵀ * (P₁ * (B * K₁)) := by
    dsimp only [K₁]; rw [lqrGain_def]; simp only [Matrix.mul_assoc]
  have hterm₂ :
      Aᵀ * (P₂ * (B * ((lqrControlHessian B R P₂)⁻¹ * (Bᵀ * (P₂ * A))))) =
        K₂ᵀ * (Bᵀ * (P₂ * A)) := by
    have hK₂T : K₂ᵀ = Aᵀ * P₂ * B * (lqrControlHessian B R P₂)⁻¹ := by
      dsimp only [K₂]
      rw [lqrGain_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP₂symm.eq]
      have hinv : ((lqrControlHessian B R P₂)⁻¹)ᵀ = (lqrControlHessian B R P₂)⁻¹ := hS₂inv_symm
      rw [hinv]; simp only [Matrix.mul_assoc]
    rw [hK₂T]; simp only [Matrix.mul_assoc]
  rw [riccatiStep_def, riccatiStep_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  rw [hterm₁, hterm₂, hcross']
  abel

/-- **Loewner upper bound on the Riccati increment**: for `R.PosDef` and positive-semidefinite
`P₁, P₂`,
`(A - B * lqrGain A B R P₁)ᵀ * (P₂ - P₁) * (A - B * lqrGain A B R P₁) -
(riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁)` is positive semidefinite. -/
theorem posSemidef_transpose_closedLoop_mul_sub_riccatiStep_sub [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    {P₁ P₂ : Matrix n n ℝ} (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    ((A - B * lqrGain A B R P₁)ᵀ * (P₂ - P₁) * (A - B * lqrGain A B R P₁) -
      (riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁)).PosSemidef := by
  set K₁ := lqrGain A B R P₁
  set K₂ := lqrGain A B R P₂
  set S₂ := lqrControlHessian B R P₂
  set Acl₁ := A - B * K₁
  set Acl₂ := A - B * K₂
  have hbil : riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁ =
      Acl₁ᵀ * (P₂ - P₁) * Acl₂ :=
    riccatiStep_sub_riccatiStep_eq_bilinear A B Q hR hP₂ hP₁
  have hKdiff : K₂ - K₁ = S₂⁻¹ * Bᵀ * (P₂ - P₁) * Acl₁ :=
    lqrGain_sub_lqrGain A B hR hP₂ hP₁
  have hPdiff_symm : (P₂ - P₁)ᵀ = P₂ - P₁ :=
    (hP₂.isHermitian.isSymm.sub hP₁.isHermitian.isSymm).eq
  set M := Bᵀ * (P₂ - P₁) * Acl₁
  have hM_tr : Mᵀ = Acl₁ᵀ * (P₂ - P₁) * B := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPdiff_symm,
      ← Matrix.mul_assoc]
  have hdiff : Acl₁ᵀ * (P₂ - P₁) * Acl₁ - (riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁) =
      Mᵀ * S₂⁻¹ * M := by
    rw [hbil]
    calc Acl₁ᵀ * (P₂ - P₁) * Acl₁ - Acl₁ᵀ * (P₂ - P₁) * Acl₂
        = Acl₁ᵀ * (P₂ - P₁) * (Acl₁ - Acl₂) := by rw [← Matrix.mul_sub]
      _ = Acl₁ᵀ * (P₂ - P₁) * (B * (K₂ - K₁)) := by
          congr 1; dsimp only [Acl₁, Acl₂]; rw [Matrix.mul_sub]; abel
      _ = (Acl₁ᵀ * (P₂ - P₁) * B) * (S₂⁻¹ * (Bᵀ * (P₂ - P₁) * Acl₁)) := by
          rw [hKdiff]; simp only [Matrix.mul_assoc]
      _ = Mᵀ * S₂⁻¹ * M := by rw [← hM_tr, ← Matrix.mul_assoc]
  rw [hdiff]
  exact posSemidef_transpose_mul_mul M (posDef_inv_lqrControlHessian B hR hP₂).posSemidef

/-- **Loewner sandwich bounds along backward Riccati iteration**: when `Q.PosDef`, `R.PosDef`,
`P.PosSemidef`, `riccatiStep A B Q R P = P`, and `(Pf - P).PosSemidef`, every iterate satisfies
`0 ≤ riccatiIter A B Q R Pf k - P ≤ (A_cl ^ k)ᵀ * (Pf - P) * (A_cl ^ k)` in the Loewner order,
where `A_cl = A - B * lqrGain A B R P`. -/
theorem riccatiIter_sub_dare_bounds [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P Pf : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) (hPfP : (Pf - P).PosSemidef) (k : ℕ) :
    (riccatiIter A B Q R Pf k - P).PosSemidef ∧
      (((A - B * lqrGain A B R P) ^ k)ᵀ * (Pf - P) * ((A - B * lqrGain A B R P) ^ k) -
        (riccatiIter A B Q R Pf k - P)).PosSemidef := by
  set Acl := A - B * lqrGain A B R P
  induction k with
  | zero =>
    refine ⟨hPfP, ?_⟩
    simpa [pow_zero] using (PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)
  | succ k ih =>
    set Pk := riccatiIter A B Q R Pf k
    have hPk_psd : Pk.PosSemidef := add_sub_cancel P Pk ▸ hP.add ih.1
    have hlo : (riccatiIter A B Q R Pf (k + 1) - P).PosSemidef := by
      rw [riccatiIter_succ, ← hdare]
      exact posSemidef_riccatiStep_sub_riccatiStep A B hQ.posSemidef hR hP ih.1
    have hstep : (Aclᵀ * (Pk - P) * Acl - (riccatiIter A B Q R Pf (k + 1) - P)).PosSemidef := by
      rw [riccatiIter_succ]
      nth_rewrite 2 [← hdare]
      exact posSemidef_transpose_closedLoop_mul_sub_riccatiStep_sub A B Q hR hP hPk_psd
    have hcong : (Aclᵀ * ((Acl ^ k)ᵀ * (Pf - P) * (Acl ^ k) - (Pk - P)) * Acl).PosSemidef :=
      posSemidef_transpose_mul_mul Acl ih.2
    have hpow_tr : Aclᵀ * ((Acl ^ k)ᵀ * (Pf - P) * (Acl ^ k)) * Acl =
        (Acl ^ (k + 1))ᵀ * (Pf - P) * (Acl ^ (k + 1)) := by
      rw [pow_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hhi_eq : (Acl ^ (k + 1))ᵀ * (Pf - P) * (Acl ^ (k + 1)) -
        (riccatiIter A B Q R Pf (k + 1) - P) =
        Aclᵀ * ((Acl ^ k)ᵀ * (Pf - P) * (Acl ^ k) - (Pk - P)) * Acl +
          (Aclᵀ * (Pk - P) * Acl - (riccatiIter A B Q R Pf (k + 1) - P)) := by
      rw [← hpow_tr]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hhi_eq]
    exact ⟨hlo, hcong.add hstep⟩

/-- **Geometric `ℓ²` operator-norm convergence rate of Riccati value iteration**: when `Q.PosDef`,
`R.PosDef`, `P.PosSemidef`, `riccatiStep A B Q R P = P`, and `(Pf - P).PosSemidef`,
`‖riccatiIter A B Q R Pf k - P‖ ≤ P.l2CondNumber * weightedOpNorm P (A - B * lqrGain A B R P) ^
(2 * k) * weightedOpNorm P (Pf - P)`. -/
theorem l2_opNorm_riccatiIter_sub_dare_le [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P Pf : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) (hPfP : (Pf - P).PosSemidef) (k : ℕ) :
    ‖riccatiIter A B Q R Pf k - P‖ ≤
      P.l2CondNumber *
        weightedOpNorm P (A - B * lqrGain A B R P) ^ (2 * k) *
        weightedOpNorm P (Pf - P) := by
  have hP_pos : P.PosDef := posDef_of_dare_of_posDef hQ hR hP hdare
  have hS := hP_pos.posDef_cfcSqrt.1
  set S := CFC.sqrt P
  set Acl := A - B * lqrGain A B R P
  set Δk := riccatiIter A B Q R Pf k - P
  set Δ₀ := Pf - P
  have hS_symm : Sᵀ = S := (isSymm_cfcSqrt P).eq
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hS_sq : S * S = P := cfcSqrt_mul_cfcSqrt hP
  obtain ⟨hlo, hhi⟩ := riccatiIter_sub_dare_bounds A B hQ hR hP hdare hPfP k
  set Ek := S⁻¹ * Δk * S⁻¹
  set E₀ := S⁻¹ * Δ₀ * S⁻¹
  set Mk := S * (Acl ^ k) * S⁻¹
  have hEk_psd : Ek.PosSemidef := by
    dsimp only [Ek]; nth_rewrite 1 [← hSinv_symm]
    exact posSemidef_transpose_mul_mul S⁻¹ hlo
  have hcong_hi : (S⁻¹ * ((Acl ^ k)ᵀ * Δ₀ * (Acl ^ k) - Δk) * S⁻¹).PosSemidef := by
    nth_rewrite 1 [← hSinv_symm]
    exact posSemidef_transpose_mul_mul S⁻¹ hhi
  have hMk_conj : Mkᵀ * E₀ * Mk = S⁻¹ * ((Acl ^ k)ᵀ * Δ₀ * (Acl ^ k)) * S⁻¹ := by
    have hMk_tr : Mkᵀ = S⁻¹ * (Acl ^ k)ᵀ * S := by
      dsimp only [Mk]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm, hS_symm, Matrix.mul_assoc]
    rw [hMk_tr]; dsimp only [E₀, Mk]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S⁻¹, mul_inv_of_isUnit hS.isUnit, Matrix.one_mul,
      ← Matrix.mul_assoc S⁻¹ S, inv_mul_of_isUnit hS.isUnit, Matrix.one_mul]
  have hEk_quad : ∀ x : n → ℝ, x ⬝ᵥ (Ek *ᵥ x) ≤ (‖Mk‖ ^ 2 * ‖E₀‖) * (x ⬝ᵥ x) := by
    intro x
    have hdiff_quad : 0 ≤ x ⬝ᵥ ((Mkᵀ * E₀ * Mk - Ek) *ᵥ x) := by
      have heq : Mkᵀ * E₀ * Mk - Ek = S⁻¹ * ((Acl ^ k)ᵀ * Δ₀ * (Acl ^ k) - Δk) * S⁻¹ := by
        rw [hMk_conj]; dsimp only [Ek]; simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]; exact posSemidef_quad_nonneg hcong_hi x
    rw [sub_mulVec, dotProduct_sub, sub_nonneg, dotProduct_transpose_mul_mul_mulVec] at hdiff_quad
    set y := Mk *ᵥ x
    have hy_bound : y ⬝ᵥ (E₀ *ᵥ y) ≤ ‖E₀‖ * (y ⬝ᵥ y) := by
      set vy : EuclideanSpace ℝ n := WithLp.toLp 2 y
      have hy_inner : y ⬝ᵥ (E₀ *ᵥ y) = ⟪vy, E₀.toEuclideanLin vy⟫_ℝ :=
        (inner_toEuclideanLin_toLp E₀ y).symm
      rw [hy_inner, ← norm_toLp_two_sq y]
      have hcs := real_inner_le_norm vy (E₀.toEuclideanLin vy)
      have hop : ‖E₀.toEuclideanLin vy‖ ≤ ‖E₀‖ * ‖vy‖ := by
        rw [← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM]
        exact ContinuousLinearMap.le_opNorm _ vy
      calc ⟪vy, E₀.toEuclideanLin vy⟫_ℝ ≤ ‖vy‖ * ‖E₀.toEuclideanLin vy‖ := hcs
        _ ≤ ‖vy‖ * (‖E₀‖ * ‖vy‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
        _ = ‖E₀‖ * ‖vy‖ ^ 2 := by ring
    have hy_norm : y ⬝ᵥ y ≤ ‖Mk‖ ^ 2 * (x ⬝ᵥ x) := by
      rw [← norm_toLp_two_sq y, ← norm_toLp_two_sq x, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (Mk.l2_opNorm_mulVec (WithLp.toLp 2 x)) 2
    calc x ⬝ᵥ (Ek *ᵥ x) ≤ y ⬝ᵥ (E₀ *ᵥ y) := hdiff_quad
      _ ≤ ‖E₀‖ * (y ⬝ᵥ y) := hy_bound
      _ ≤ ‖E₀‖ * (‖Mk‖ ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = (‖Mk‖ ^ 2 * ‖E₀‖) * (x ⬝ᵥ x) := by ring
  have hEk_norm : ‖Ek‖ ≤ ‖Mk‖ ^ 2 * ‖E₀‖ :=
    l2_opNorm_le_of_posSemidef_quad hEk_psd (by positivity) hEk_quad
  have hΔk_eq : Δk = S * Ek * S := by
    calc Δk = (S * S⁻¹) * Δk * (S⁻¹ * S) := by
          rw [mul_inv_of_isUnit hS.isUnit, inv_mul_of_isUnit hS.isUnit,
            Matrix.one_mul, Matrix.mul_one]
      _ = S * Ek * S := by simp only [Ek, Matrix.mul_assoc]
  have hΔk_norm : ‖Δk‖ ≤ ‖P‖ * ‖Ek‖ := by
    have hP_norm : ‖P‖ = ‖S‖ * ‖S‖ := by
      have hmul : Sᴴ * S = P := by rw [conjTranspose_eq_transpose_of_trivial, hS_symm, hS_sq]
      rw [← hmul, l2_opNorm_conjTranspose_mul_self S]
    calc ‖Δk‖ = ‖S * Ek * S‖ := by rw [hΔk_eq]
      _ ≤ ‖S * Ek‖ * ‖S‖ := l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖Ek‖) * ‖S‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖P‖ * ‖Ek‖ := by rw [hP_norm]; ring
  have hE₀_eq : E₀ = P⁻¹ * (S * Δ₀ * S⁻¹) := by
    have hSinv2 : S⁻¹ * S⁻¹ = P⁻¹ := inv_cfcSqrt_mul_self hP_pos hS.isUnit
    calc E₀ = S⁻¹ * (S⁻¹ * S) * Δ₀ * S⁻¹ := by rw [inv_mul_of_isUnit hS.isUnit, Matrix.mul_one]
      _ = P⁻¹ * (S * Δ₀ * S⁻¹) := by rw [← hSinv2]; simp only [Matrix.mul_assoc]
  have hE₀_norm : ‖E₀‖ ≤ ‖P⁻¹‖ * weightedOpNorm P Δ₀ := by
    rw [hE₀_eq, weightedOpNorm_def]; exact l2_opNorm_mul _ _
  have hMk_norm : ‖Mk‖ ^ 2 ≤ weightedOpNorm P Acl ^ (2 * k) := by
    have h1 : ‖Mk‖ ≤ weightedOpNorm P Acl ^ k := by
      simpa [Mk, weightedOpNorm_def] using weightedOpNorm_pow_le_of_posDef hP_pos Acl k
    calc ‖Mk‖ ^ 2 ≤ (weightedOpNorm P Acl ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = weightedOpNorm P Acl ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hpow_nonneg : 0 ≤ weightedOpNorm P Acl ^ (2 * k) :=
    pow_nonneg (weightedOpNorm_nonneg P Acl) _
  have hΔ₀_nonneg : 0 ≤ weightedOpNorm P Δ₀ := weightedOpNorm_nonneg P Δ₀
  calc ‖Δk‖ ≤ ‖P‖ * ‖Ek‖ := hΔk_norm
    _ ≤ ‖P‖ * (‖Mk‖ ^ 2 * ‖E₀‖) := mul_le_mul_of_nonneg_left hEk_norm (norm_nonneg _)
    _ ≤ ‖P‖ * (weightedOpNorm P Acl ^ (2 * k) * (‖P⁻¹‖ * weightedOpNorm P Δ₀)) := by gcongr
    _ = P.l2CondNumber * weightedOpNorm P Acl ^ (2 * k) * weightedOpNorm P Δ₀ := by
        rw [l2CondNumber_def]; ring

/-- **Fixed-gain Lyapunov policy-evaluation operator**:
$\mathcal{L}_K(P) = (A - B K)^\top P (A - B K) + K^\top R K + Q$. -/
def lyapunovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  (A - B * K)ᵀ * P * (A - B * K) + Kᵀ * R * K + Q

/-- Definitional formula for `Matrix.lyapunovStep`. -/
theorem lyapunovStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (P : Matrix n n ℝ) :
    lyapunovStep A B Q R K P = (A - B * K)ᵀ * P * (A - B * K) + Kᵀ * R * K + Q := rfl

/-- Entrywise evaluation of `Matrix.lyapunovStep`. -/
@[simp, grind =]
lemma lyapunovStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) (P : Matrix n n ℝ) (i j : n) :
    lyapunovStep A B Q R K P i j =
      ((A - B * K)ᵀ * P * (A - B * K) + Kᵀ * R * K + Q) i j := rfl

/-- **Exact excess cost of an arbitrary feedback gain `K` over the Riccati operator**:
`lyapunovStep A B Q R K P - riccatiStep A B Q R P =
(K - lqrGain A B R P)ᵀ * lqrControlHessian B R P * (K - lqrGain A B R P)`. -/
theorem lyapunovStep_sub_riccatiStep [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (K : Matrix m n ℝ) :
    lyapunovStep A B Q R K P - riccatiStep A B Q R P =
      (K - lqrGain A B R P)ᵀ * lqrControlHessian B R P * (K - lqrGain A B R P) := by
  have hj := lqr_matrix_joseph_completion_of_squares A B hQ hR hP K
  have hreord : (A - B * K)ᵀ * P * (A - B * K) + Kᵀ * R * K + Q =
      Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := by abel
  rw [lyapunovStep_def, hreord, hj, add_sub_cancel_left]

/-- **Loewner sandwich bounds for `lyapunovStep` relative to a DARE fixed point `P`**:
when `Q.PosSemidef`, `R.PosDef`, `P.PosSemidef`, `riccatiStep A B Q R P = P`, and
`(P_next - P).PosSemidef`,
`0 ≤ lyapunovStep A B Q R K P_next - P ≤ (A - B * K*(P))ᵀ * (P_next - P) * (A - B * K*(P)) +
(K - K*(P_next))ᵀ * S(P_next) * (K - K*(P_next))` in the Loewner order. -/
theorem lyapunovStep_sub_dare_bounds [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P P_next : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) (hPnext : (P_next - P).PosSemidef)
    (K : Matrix m n ℝ) :
    (lyapunovStep A B Q R K P_next - P).PosSemidef ∧
      (((A - B * lqrGain A B R P)ᵀ * (P_next - P) * (A - B * lqrGain A B R P) +
        (K - lqrGain A B R P_next)ᵀ * lqrControlHessian B R P_next *
          (K - lqrGain A B R P_next)) -
        (lyapunovStep A B Q R K P_next - P)).PosSemidef := by
  have hPnext_psd : P_next.PosSemidef := by
    simpa only [add_sub_cancel] using hP.add hPnext
  have hexcess : lyapunovStep A B Q R K P_next - riccatiStep A B Q R P_next =
      (K - lqrGain A B R P_next)ᵀ * lqrControlHessian B R P_next *
        (K - lqrGain A B R P_next) :=
    lyapunovStep_sub_riccatiStep A B hQ hR hPnext_psd K
  have hexcess_psd : (lyapunovStep A B Q R K P_next - riccatiStep A B Q R P_next).PosSemidef := by
    rw [hexcess]
    exact posSemidef_transpose_mul_mul _ (posDef_lqrControlHessian B hR hPnext_psd).posSemidef
  have hricc_lo : (riccatiStep A B Q R P_next - P).PosSemidef := by
    rw [← hdare]
    exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR hP hPnext
  have hlo : (lyapunovStep A B Q R K P_next - P).PosSemidef := by
    have hsplit : lyapunovStep A B Q R K P_next - P =
        (lyapunovStep A B Q R K P_next - riccatiStep A B Q R P_next) +
          (riccatiStep A B Q R P_next - P) := by abel
    rw [hsplit]
    exact hexcess_psd.add hricc_lo
  have hricc_hi : ((A - B * lqrGain A B R P)ᵀ * (P_next - P) * (A - B * lqrGain A B R P) -
      (riccatiStep A B Q R P_next - P)).PosSemidef := by
    have hstep := posSemidef_transpose_closedLoop_mul_sub_riccatiStep_sub A B Q hR hP hPnext_psd
    rwa [hdare] at hstep
  have hhi : (((A - B * lqrGain A B R P)ᵀ * (P_next - P) * (A - B * lqrGain A B R P) +
      (K - lqrGain A B R P_next)ᵀ * lqrControlHessian B R P_next *
        (K - lqrGain A B R P_next)) -
      (lyapunovStep A B Q R K P_next - P)).PosSemidef := by
    have hsplit : ((A - B * lqrGain A B R P)ᵀ * (P_next - P) * (A - B * lqrGain A B R P) +
        (K - lqrGain A B R P_next)ᵀ * lqrControlHessian B R P_next *
          (K - lqrGain A B R P_next)) -
        (lyapunovStep A B Q R K P_next - P) =
        (A - B * lqrGain A B R P)ᵀ * (P_next - P) * (A - B * lqrGain A B R P) -
          (riccatiStep A B Q R P_next - P) := by
      rw [← hexcess]; abel
    rw [hsplit]
    exact hricc_hi
  exact ⟨hlo, hhi⟩

/-- **Invertibility of the Woodbury denominator** `1 + M * B * R⁻¹ * Bᵀ` for `M.PosSemidef` and
`R.PosDef`, proved via `CFC.sqrt M` Sylvester congruence. -/
theorem isUnit_one_add_mul_inv_mul [DecidableEq n] [DecidableEq m]
    (B : Matrix n m ℝ) {M : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hM : M.PosSemidef) (hR : R.PosDef) :
    IsUnit (1 + M * B * R⁻¹ * Bᵀ) := by
  set S := CFC.sqrt M
  have hS_symm : Sᵀ = S := (isSymm_cfcSqrt M).eq
  have hS_sq : S * S = M := cfcSqrt_mul_cfcSqrt hM
  set Z : Matrix n n ℝ := 1 + S * B * R⁻¹ * Bᵀ * S
  have hZ_eq : Z = 1 + (Bᵀ * S)ᵀ * R⁻¹ * (Bᵀ * S) := by
    dsimp only [Z]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm]
    simp only [Matrix.mul_assoc]
  have hZ_pos : Z.PosDef := by
    rw [hZ_eq]
    exact PosDef.one.add_posSemidef (posSemidef_transpose_mul_mul (Bᵀ * S) hR.inv.posSemidef)
  have hdet : (1 + M * B * R⁻¹ * Bᵀ).det = Z.det := by
    have hfac : 1 + M * B * R⁻¹ * Bᵀ = 1 + S * (S * B * R⁻¹ * Bᵀ) := by
      rw [← hS_sq]; simp only [Matrix.mul_assoc]
    have hsylv : (1 - (-S) * (S * B * R⁻¹ * Bᵀ)).det =
        (1 - (S * B * R⁻¹ * Bᵀ) * (-S)).det :=
      det_one_sub_mul_comm (-S) (S * B * R⁻¹ * Bᵀ)
    have hsylv' : (1 + S * (S * B * R⁻¹ * Bᵀ)).det = Z.det := by
      simpa [Z, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc] using hsylv
    rw [hfac, hsylv']
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_det_of_isUnit hZ_pos.isUnit)

/-- **Matrix Woodbury identity**: for `M.PosSemidef` and `R.PosDef`,
`1 - M * B * (R + Bᵀ * M * B)⁻¹ * Bᵀ = (1 + M * B * R⁻¹ * Bᵀ)⁻¹`. -/
theorem woodbury_sub_inv_mul [DecidableEq n] [DecidableEq m]
    (B : Matrix n m ℝ) {M : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hM : M.PosSemidef) (hR : R.PosDef) :
    1 - M * B * (R + Bᵀ * M * B)⁻¹ * Bᵀ = (1 + M * B * R⁻¹ * Bᵀ)⁻¹ := by
  set U := 1 + M * B * R⁻¹ * Bᵀ
  set V := 1 - M * B * (R + Bᵀ * M * B)⁻¹ * Bᵀ
  set S := R + Bᵀ * M * B
  have hU : IsUnit U := isUnit_one_add_mul_inv_mul B hM hR
  have hS : IsUnit S := (posDef_lqrControlHessian B hR hM).isUnit
  have hmid : M * B * S⁻¹ * Bᵀ + M * B * S⁻¹ * (Bᵀ * M * B) * R⁻¹ * Bᵀ =
      M * B * R⁻¹ * Bᵀ := by
    calc M * B * S⁻¹ * Bᵀ + M * B * S⁻¹ * (Bᵀ * M * B) * R⁻¹ * Bᵀ
        = M * B * S⁻¹ * (R * R⁻¹ * Bᵀ) +
            M * B * S⁻¹ * (Bᵀ * M * B) * (R⁻¹ * Bᵀ) := by
            rw [mul_inv_of_isUnit hR.isUnit, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = M * B * S⁻¹ * ((R + Bᵀ * M * B) * (R⁻¹ * Bᵀ)) := by
            rw [Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = M * B * (S⁻¹ * S) * (R⁻¹ * Bᵀ) := by dsimp only [S]; simp only [Matrix.mul_assoc]
      _ = M * B * R⁻¹ * Bᵀ := by
            rw [inv_mul_of_isUnit hS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hVU : V * U = 1 := by
    calc V * U
        = (1 - M * B * S⁻¹ * Bᵀ) * (1 + M * B * R⁻¹ * Bᵀ) := rfl
      _ = 1 + M * B * R⁻¹ * Bᵀ -
            (M * B * S⁻¹ * Bᵀ + M * B * S⁻¹ * (Bᵀ * M * B) * R⁻¹ * Bᵀ) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 + M * B * R⁻¹ * Bᵀ - M * B * R⁻¹ * Bᵀ := by rw [hmid]
      _ = 1 := add_sub_cancel_right 1 _
  exact (inv_eq_of_mul_eq_one hU hVU).symm

/-- In the `P⁻¹`-weighted operator norm for `P.PosDef` and `R.PosDef`, the Woodbury matrix
`(1 + P * B * R⁻¹ * Bᵀ)⁻¹` is always contractive (`weightedOpNorm P⁻¹ ... ≤ 1`), even when `P`
and `B * R⁻¹ * Bᵀ` do not commute. -/
theorem weightedOpNorm_woodbury_inv_le_one [DecidableEq n] [DecidableEq m]
    (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosDef) (hR : R.PosDef) :
    weightedOpNorm P⁻¹ (1 + P * B * R⁻¹ * Bᵀ)⁻¹ ≤ 1 := by
  set S := CFC.sqrt P
  have hS := hP.posDef_cfcSqrt.1
  have hS_symm : Sᵀ = S := (isSymm_cfcSqrt P).eq
  have hS_sq : S * S = P := cfcSqrt_mul_cfcSqrt hP.posSemidef
  have hSinv_sqrt : CFC.sqrt P⁻¹ = S⁻¹ := by
    rw [CFC.sqrt_eq_iff P⁻¹ S⁻¹ hP.inv.posSemidef.nonneg hS.inv.posSemidef.nonneg]
    exact inv_cfcSqrt_mul_self hP hS.isUnit
  have hSinv_sqrt_inv : (CFC.sqrt P⁻¹)⁻¹ = S := by
    rw [hSinv_sqrt]
    exact inv_eq_of_mul_eq_one hS.inv.isUnit (mul_inv_of_isUnit hS.isUnit)
  set U := 1 + P * B * R⁻¹ * Bᵀ
  set Z := 1 + S * B * R⁻¹ * Bᵀ * S
  have hU : IsUnit U := isUnit_one_add_mul_inv_mul B hP.posSemidef hR
  have hZ_eq : Z = 1 + (Bᵀ * S)ᵀ * R⁻¹ * (Bᵀ * S) := by
    dsimp only [Z]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm]
    simp only [Matrix.mul_assoc]
  have hZ_pos : Z.PosDef := by
    rw [hZ_eq]
    exact PosDef.one.add_posSemidef (posSemidef_transpose_mul_mul (Bᵀ * S) hR.inv.posSemidef)
  have hSU : S⁻¹ * U * S = Z := by
    have h1 : S⁻¹ * (1 : Matrix n n ℝ) * S = 1 := by
      rw [Matrix.mul_one, inv_mul_of_isUnit hS.isUnit]
    have h2 : S⁻¹ * (P * B * R⁻¹ * Bᵀ) * S = S * B * R⁻¹ * Bᵀ * S := by
      rw [← hS_sq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S⁻¹ S, inv_mul_of_isUnit hS.isUnit, Matrix.one_mul]
    dsimp only [U, Z]; rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hconj_inv : S⁻¹ * U⁻¹ * S = Z⁻¹ := by
    have hmul : (S⁻¹ * U⁻¹ * S) * Z = 1 := by
      rw [← hSU]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S⁻¹, mul_inv_of_isUnit hS.isUnit, Matrix.one_mul,
        ← Matrix.mul_assoc U⁻¹ U, inv_mul_of_isUnit hU, Matrix.one_mul, inv_mul_of_isUnit hS.isUnit]
    exact (inv_eq_of_mul_eq_one hZ_pos.isUnit hmul).symm
  rw [weightedOpNorm_def, hSinv_sqrt_inv, hSinv_sqrt, hconj_inv]
  have hle : ‖Z⁻¹‖ ≤ (1 : ℝ)⁻¹ := by
    refine l2_opNorm_inv_le_of_le_quad hZ_pos one_pos fun x ↦ ?_
    rw [one_mul, hZ_eq, add_mulVec, one_mulVec, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec]
    exact le_add_of_nonneg_right (posSemidef_quad_nonneg hR.inv.posSemidef _)
  simpa only [inv_one] using hle

/-! ### Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section FinTwoWitnesses

private lemma diagonal_fin2_posDef {d : Fin 2 → ℝ} (h0 : 0 < d 0) (h1 : 0 < d 1) :
    (diagonal d).PosDef := by
  rw [posDef_diagonal_iff]; intro i; fin_cases i <;> assumption

private lemma diagonal_fin2_posSemidef {d : Fin 2 → ℝ} (h0 : 0 ≤ d 0) (h1 : 0 ≤ d 1) :
    (diagonal d).PosSemidef := by
  rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> assumption

/-- Concrete non-scalar `Fin 2` witness for the DARE weighted contraction bound and spectral
condition number: for `A = diagonal ![0, 1]`, `B = 1`, `Q = diagonal ![3, 1]`,
`R = diagonal ![2, 2]`, and `P = diagonal ![3, 2]`, `P` is positive definite with
`P.l2CondNumber = 3 / 2 > 1`, solves `riccatiStep A B Q R P = P`, and satisfies
`weightedOpNorm P (A - B * lqrGain A B R P) = 1 / 2 ≤ √(1 - λ_min(Q) / λ_max(P)) < 1`. -/
theorem exists_weightedOpNorm_contraction_witness_fin_two :
    ∃ (A B Q R P : Matrix (Fin 2) (Fin 2) ℝ)
      (hQ : Q.PosDef) (hP : P.PosDef),
      R.PosDef ∧
        riccatiStep A B Q R P = P ∧
        1 < P.l2CondNumber ∧
        weightedOpNorm P (A - B * lqrGain A B R P) = 1 / 2 ∧
        weightedOpNorm P (A - B * lqrGain A B R P) ≤
          √(1 - hQ.isHermitian.eigenvalues₀
              ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
            hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ∧
        (A - B * lqrGain A B R P).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 2]
  have hQ : Q.PosDef := diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hR : R.PosDef := diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hP : P.PosDef := diagonal_fin2_posDef (by norm_num) (by norm_num)
  have hS_eq : lqrControlHessian B R P = diagonal ![5, 4] := by
    rw [lqrControlHessian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, R, P] <;> norm_num
  have hSinv_eq : (lqrControlHessian B R P)⁻¹ = diagonal ![1 / 5, 1 / 4] := by
    have hunit : IsUnit (diagonal ![(5 : ℝ), 4]) :=
      (diagonal_fin2_posDef (by norm_num) (by norm_num)).isUnit
    rw [hS_eq]; refine inv_eq_of_mul_eq_one hunit ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hgain_eq : lqrGain A B R P = diagonal ![0, 1 / 2] := by
    rw [lqrGain_def, hSinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, P]; norm_num
  have hcl_eq : A - B * lqrGain A B R P = diagonal ![0, 1 / 2] := by
    rw [hgain_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num
  have hdare : riccatiStep A B Q R P = P := by
    rw [riccatiStep_def, hSinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Q, P]; norm_num
  have hPinv : P⁻¹ = diagonal ![1 / 3, 1 / 2] := by
    refine inv_eq_of_mul_eq_one hP.isUnit ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hPnorm : ‖P‖ = 3 := by
    rw [show P = diagonal ![(3 : ℝ), 2] from rfl, l2_opNorm_diagonal, Pi.norm_def]
    simp [Fin.univ_succ]; norm_num
  have hPinv_norm : ‖P⁻¹‖ = 1 / 2 := by
    rw [hPinv, l2_opNorm_diagonal, Pi.norm_def]
    simp [Fin.univ_succ]; norm_num
  have hcond : 1 < P.l2CondNumber := by
    rw [l2CondNumber_def, hPnorm, hPinv_norm]; norm_num
  have hsqrtP : CFC.sqrt P = diagonal ![√3, √2] := by
    have hD_psd : (diagonal ![√3, √2]).PosSemidef :=
      diagonal_fin2_posSemidef (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [CFC.sqrt_eq_iff P (diagonal ![√3, √2]) hP.posSemidef.nonneg hD_psd.nonneg,
      diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Real.mul_self_sqrt]
  have hsqrtP_inv : (CFC.sqrt P)⁻¹ = diagonal ![(√3)⁻¹, (√2)⁻¹] := by
    have hD_pos : (diagonal ![√3, √2]).PosDef :=
      diagonal_fin2_posDef (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    rw [hsqrtP]; refine inv_eq_of_mul_eq_one hD_pos.isUnit ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hwop : weightedOpNorm P (A - B * lqrGain A B R P) = 1 / 2 := by
    rw [weightedOpNorm_def, hcl_eq, hsqrtP_inv, hsqrtP]
    have hconj : diagonal ![√3, √2] * diagonal ![(0 : ℝ), 1 / 2] *
        diagonal ![(√3)⁻¹, (√2)⁻¹] = diagonal ![(0 : ℝ), 1 / 2] := by
      have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [h2]
    rw [hconj, l2_opNorm_diagonal, Pi.norm_def]; simp [Fin.univ_succ]
  exact ⟨A, B, Q, R, P, hQ, hP, hR, hdare, hcond, hwop,
    weightedOpNorm_closedLoop_le_of_dare hQ hR hP.posSemidef hdare,
    isSchurStable_closedLoop_of_dare hQ hR hP.posSemidef hdare⟩

/-- **Non-commuting Woodbury unweighted operator-norm sharpness witness**: for
`P = Matrix.of ![![1, 2], ![2, 5]]`, `B = Matrix.of ![![1, 0], ![0, 0]]`, and `R = 1`, `P` and `R`
are strictly positive definite, `P` and `B * R⁻¹ * Bᵀ` do not commute, and
`‖(1 + P * B * R⁻¹ * Bᵀ)⁻¹‖ > 1` in the unweighted `ℓ²` operator norm (in sharp contrast to
`weightedOpNorm_woodbury_inv_le_one`). -/
theorem exists_noncommuting_woodbury_norm_gt_one_fin_two :
    ∃ (P B R : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧
        R.PosDef ∧
        P * (B * R⁻¹ * Bᵀ) ≠ (B * R⁻¹ * Bᵀ) * P ∧
        1 < ‖(1 + P * B * R⁻¹ * Bᵀ)⁻¹‖ := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hP_symm : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hP : P.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hP_symm, fun x hx ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, P, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : (x 0 + 2 * x 1) ^ 2 + x 1 ^ 2 =
        x 0 * (1 * x 0 + 2 * x 1) + x 1 * (2 * x 0 + 5 * x 1) := by ring
    rw [← hsq]; by_contra hle; push Not at hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), hx1]
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  have hR : R.PosDef := PosDef.one
  have hRinv : R⁻¹ = 1 := inv_eq_of_mul_eq_one PosDef.one.isUnit (Matrix.one_mul 1)
  have hnoncomm : P * (B * R⁻¹ * Bᵀ) ≠ (B * R⁻¹ * Bᵀ) * P := by
    intro h; rw [hRinv, Matrix.mul_one] at h
    have h10 := congrFun (congrFun h 1) 0
    simp [P, B, vecHead, Function.swap] at h10
  have hU_eq : 1 + P * B * R⁻¹ * Bᵀ = Matrix.of ![![(2 : ℝ), 0], ![2, 1]] := by
    rw [hRinv, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, B, vecHead, Function.swap]; norm_num
  have hUinv_eq : (1 + P * B * R⁻¹ * Bᵀ)⁻¹ = Matrix.of ![![(1 / 2 : ℝ), 0], ![-1, 1]] := by
    have hU : IsUnit (1 + P * B * R⁻¹ * Bᵀ) :=
      isUnit_one_add_mul_inv_mul B hP.posSemidef hR
    refine inv_eq_of_mul_eq_one hU ?_; rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnorm_gt : 1 < ‖(1 + P * B * R⁻¹ * Bᵀ)⁻¹‖ := by
    set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have h2 : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    have hvec : (EuclideanSpace.equiv (Fin 2) ℝ).symm ((1 + P * B * R⁻¹ * Bᵀ)⁻¹ *ᵥ e₀.ofLp) =
        WithLp.toLp 2 ![1 / 2, -1] := by
      rw [hUinv_eq]; ext i; fin_cases i <;> simp [e₀]
    have hvec_norm : 1 < ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        ((1 + P * B * R⁻¹ * Bᵀ)⁻¹ *ᵥ e₀.ofLp)‖ := by
      rw [hvec]
      have hsq : (1 : ℝ) ^ 2 < ‖WithLp.toLp 2 ![(1 / 2 : ℝ), -1]‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), -1])]
    have hle := (1 + P * B * R⁻¹ * Bᵀ)⁻¹.l2_opNorm_mulVec e₀
    rw [he₀, mul_one] at hle; exact hvec_norm.trans_le hle
  exact ⟨P, B, R, hP, hR, hnoncomm, hnorm_gt⟩

end FinTwoWitnesses

end RiccatiPerturbation

end ScopedL2Operator

end Matrix
