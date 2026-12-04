module

public import PaperLib.Optimization.Control.DdpConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef

/-!
# DDP Riccati Operator, Regularized Backup, and Forward-Backward Sweep

Single-stage Riccati gain and value-model updates (`Optimization.ddpGainD`,
`Optimization.ddpGainK`, `Optimization.ddpRiccatiStep`) on `QuadraticValueModel` and
`QuadraticActionValueModel`, Levenberg--Marquardt regularized backups with backtracking descent
(`Optimization.ddpRegGainD`, `Optimization.ddpRegGainK`, `Optimization.ddpRegRiccatiStep`,
`Optimization.ddpReg_backtracking_descent`), multi-stage backward and forward sweeps
(`Optimization.ddpBackwardStep`, `Optimization.ddpBackwardModels`,
`Optimization.ddpBackwardGains`, `Optimization.ddpForwardControls`, `Optimization.ddpStep`), and
Pontryagin adjoint stationarity (`Optimization.ddpAdjoint`, `Optimization.ddpStageStationary`,
`Optimization.ddpStep_eq_self_of_stationary`).

## Main declarations

- **Unregularized Riccati operator**: `Optimization.ddpGainD`, `Optimization.ddpGainK`,
  `Optimization.ddpRiccatiStep`, `Optimization.isSymm_ddpRiccatiStep_S`,
  `Optimization.QuadraticActionValueModel.eval_eq_value_add_quad`,
  `Optimization.QuadraticActionValueModel.eval_ge_ddpRiccatiStep_eval`.
- **Levenberg--Marquardt regularized backup**: `Optimization.ddpRegGainD`,
  `Optimization.ddpRegGainK`, `Optimization.ddpRegRiccatiStep`,
  `Optimization.isSymm_ddpRegRiccatiStep_S`, `Optimization.ddpRegRiccatiStep_eval_eq`,
  `Optimization.ddpRegGainD_zero`, `Optimization.ddpRegGainK_zero`,
  `Optimization.ddpRegRiccatiStep_zero_eq`, `Optimization.ddpReg_backtracking_descent`.
- **Multi-stage backward/forward sweeps and DDP iteration**:
  `Optimization.ddpBackwardStep`, `Optimization.ddpBackwardModels`,
  `Optimization.ddpBackwardGains`, `Optimization.ddpForwardPrefix`,
  `Optimization.ddpForwardControls`, `Optimization.ddpStep`.
- **Adjoint stationarity and fixed-point invariance**:
  `Optimization.ddpAdjoint`, `Optimization.ddpStageStationary`,
  `Optimization.ddpStep_eq_self_of_stationary`.
-/

public section

namespace Optimization

open Filter
open scoped Topology Matrix

attribute [scoped instance]
  Matrix.seminormedAddCommGroup Matrix.normedAddCommGroup
  Matrix.normedSpace Matrix.isBoundedSMul Matrix.normSMulClass

/-! ### Private `EuclideanSpace` and `Matrix` helpers -/

section PrivateHelpers

private lemma nonsingInvUnit_val_inv {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (hA : IsUnit A.det) :
    ((Matrix.nonsingInvUnit A hA)⁻¹ : (Matrix (Fin s) (Fin s) ℝ)ˣ).val = A⁻¹ := rfl

private lemma euc_inner_toLp_mulVec' {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) =
      ∑ i : Fin p, ∑ j : Fin q, x i * A i j * y j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma euc_inner_transpose_mulVec' {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) y =
      inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) := by
  rw [real_inner_comm, euc_inner_toLp_mulVec' Aᵀ y x, euc_inner_toLp_mulVec' A x y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.transpose_apply]; ring

private lemma euc_inner_symm_mulVec_comm' {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsSymm) (x y : EuclideanSpace ℝ (Fin p)) :
    inner ℝ x (WithLp.toLp 2 (S *ᵥ y.ofLp)) =
      inner ℝ y (WithLp.toLp 2 (S *ᵥ x.ofLp)) := by
  calc inner ℝ x (WithLp.toLp 2 (S *ᵥ y.ofLp))
      = inner ℝ (WithLp.toLp 2 (Sᵀ *ᵥ x.ofLp)) y := (euc_inner_transpose_mulVec' S x y).symm
    _ = inner ℝ (WithLp.toLp 2 (S *ᵥ x.ofLp)) y := by rw [hS]
    _ = inner ℝ y (WithLp.toLp 2 (S *ᵥ x.ofLp)) := real_inner_comm _ _

private lemma euc_toLp_mulVec_add {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin q)) :
    WithLp.toLp 2 (A *ᵥ (y₁ + y₂).ofLp) =
      WithLp.toLp 2 (A *ᵥ y₁.ofLp) + WithLp.toLp 2 (A *ᵥ y₂.ofLp) := by
  ext i; simp [Matrix.mulVec_add]

private lemma euc_toLp_mulVec_sub {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin q)) :
    WithLp.toLp 2 (A *ᵥ (y₁ - y₂).ofLp) =
      WithLp.toLp 2 (A *ᵥ y₁.ofLp) - WithLp.toLp 2 (A *ᵥ y₂.ofLp) := by
  ext i; simp [Matrix.mulVec_sub]

private lemma euc_toLp_mulVec_smul {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (c : ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    WithLp.toLp 2 (A *ᵥ (c • y).ofLp) = c • WithLp.toLp 2 (A *ᵥ y.ofLp) := by
  ext i; simp [Matrix.mulVec_smul]

private lemma euc_toLp_mul_mulVec {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    WithLp.toLp 2 ((A * B) *ᵥ y.ofLp) =
      WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ y.ofLp)).ofLp) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma euc_inner_mul_mulVec {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin r)) :
    inner ℝ x (WithLp.toLp 2 ((A * B) *ᵥ y.ofLp)) =
      inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) (WithLp.toLp 2 (B *ᵥ y.ofLp)) := by
  rw [euc_toLp_mul_mulVec A B y, euc_inner_transpose_mulVec']

private lemma euc_mulVec_nonsing_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsUnit A.det) (y : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (A⁻¹ *ᵥ y.ofLp)).ofLp) = y := by
  ext i; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA]

private lemma euc_posDef_quad_nonneg' {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ inner ℝ v (WithLp.toLp 2 (S *ᵥ v.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
  exact hS.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma euc_posDef_quad_pos' {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) :
    0 < inner ℝ v (WithLp.toLp 2 (S *ᵥ v.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun h0 i)
  have hfs_ne : Finsupp.equivFunOnFinite.symm v.ofLp ≠ 0 := by
    intro h0; apply hv_ne; ext i; exact DFunLike.congr_fun h0 i
  simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
    hS.2 hfs_ne

private lemma euc_posDef_inv_quad_pos' {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) {q : EuclideanSpace ℝ (Fin p)} (hq : q ≠ 0) :
    0 < inner ℝ q (WithLp.toLp 2 (S⁻¹ *ᵥ q.ofLp)) := by
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (S⁻¹ *ᵥ q.ofLp)
  have hSu : WithLp.toLp 2 (S *ᵥ u.ofLp) = q := euc_mulVec_nonsing_inv hdet q
  have hu : u ≠ 0 := by
    intro hu0; apply hq; rw [← hSu, hu0]; ext i; simp
  have heq : inner ℝ q u = inner ℝ u (WithLp.toLp 2 (S *ᵥ u.ofLp)) := by
    rw [← hSu]; exact real_inner_comm _ _
  rw [show WithLp.toLp 2 (S⁻¹ *ᵥ q.ofLp) = u from rfl, heq]
  exact euc_posDef_quad_pos' hS hu

end PrivateHelpers

/-! ### Unregularized Riccati operator and Schur-complement minimization -/

section UnregularizedRiccati

/-- Feedforward DDP control gain `d = -Q_{uu}⁻¹ Q_u` when `Q_{uu}` is invertible. -/
noncomputable def ddpGainD {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) : EuclideanSpace ℝ (Fin s) :=
  -WithLp.toLp 2 ((Matrix.nonsingInvUnit M.2.2.2.2.2 hQuu_det)⁻¹.val *ᵥ M.2.2.1.ofLp)

/-- Definitional characterization of `Optimization.ddpGainD`. -/
theorem ddpGainD_def {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) :
    ddpGainD M hQuu_det = -WithLp.toLp 2 (M.2.2.2.2.2⁻¹ *ᵥ M.2.2.1.ofLp) := by
  unfold ddpGainD; rw [nonsingInvUnit_val_inv]

/-- Feedback DDP control gain matrix `K = -Q_{uu}⁻¹ Q_{ux} = -Q_{uu}⁻¹ Q_{xu}ᵀ` when `Q_{uu}` is
invertible. -/
noncomputable def ddpGainK {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) : Matrix (Fin s) (Fin n) ℝ :=
  -(Matrix.nonsingInvUnit M.2.2.2.2.2 hQuu_det)⁻¹.val * M.2.2.2.2.1ᵀ

/-- Definitional characterization of `Optimization.ddpGainK`. -/
theorem ddpGainK_def {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) :
    ddpGainK M hQuu_det = -M.2.2.2.2.2⁻¹ * M.2.2.2.2.1ᵀ := by
  unfold ddpGainK; rw [nonsingInvUnit_val_inv]

/-- Single-stage DDP Riccati value-model update `(V0, v, S)` from a quadratic action-value model
`M = (Q0, Qx, Qu, Qxx, Qxu, Quu)` with invertible `Q_{uu}`:
`V0 = Q0 + ½ ⟪d, Q_u⟫`, `v = -Q_x - Kᵀ Q_u`, `S = Q_{xx} + Q_{xu} K`. -/
noncomputable def ddpRiccatiStep {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) : QuadraticValueModel n :=
  let d := ddpGainD M hQuu_det
  let K := ddpGainK M hQuu_det
  (M.1 + (1 / 2 : ℝ) * inner ℝ d M.2.2.1,
    -M.2.1 - WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp),
    M.2.2.2.1 + M.2.2.2.2.1 * K)

/-- Definitional characterization of `Optimization.ddpRiccatiStep`. -/
theorem ddpRiccatiStep_def {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) :
    ddpRiccatiStep M hQuu_det =
      let d := ddpGainD M hQuu_det
      let K := ddpGainK M hQuu_det
      (M.1 + (1 / 2 : ℝ) * inner ℝ d M.2.2.1,
        -M.2.1 - WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp),
        M.2.2.2.1 + M.2.2.2.2.1 * K) := by
  unfold ddpRiccatiStep; rfl

/-- Symmetry preservation of `ddpRiccatiStep` when `Q_{xx}` and `Q_{uu}` are symmetric and
`Q_{uu}` is invertible. -/
theorem isSymm_ddpRiccatiStep_S {n s : ℕ} {M : QuadraticActionValueModel n s}
    (hQuu_det : IsUnit M.2.2.2.2.2.det)
    (hQxx : M.2.2.2.1.IsSymm) (hQuu : M.2.2.2.2.2.IsSymm) :
    (ddpRiccatiStep M hQuu_det).2.2.IsSymm := by
  rw [ddpRiccatiStep_def, ddpGainK_def]
  dsimp only
  have hinv_symm : M.2.2.2.2.2⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQuu]
  refine hQxx.add ?_
  calc (M.2.2.2.2.1 * (-M.2.2.2.2.2⁻¹ * M.2.2.2.2.1ᵀ))ᵀ
      = (-M.2.2.2.2.2⁻¹ * M.2.2.2.2.1ᵀ)ᵀ * M.2.2.2.2.1ᵀ := Matrix.transpose_mul _ _
    _ = (M.2.2.2.2.1ᵀᵀ * (-M.2.2.2.2.2⁻¹)ᵀ) * M.2.2.2.2.1ᵀ := by rw [Matrix.transpose_mul]
    _ = M.2.2.2.2.1 * (-M.2.2.2.2.2⁻¹ * M.2.2.2.2.1ᵀ) := by
        rw [Matrix.transpose_transpose, Matrix.transpose_neg, hinv_symm, Matrix.mul_assoc]

/-- Exact Schur-complement completion of squares for `QuadraticActionValueModel.eval` around
`(xHat, uHat)` whenever `Q_{uu}` is symmetric and invertible. -/
theorem QuadraticActionValueModel.eval_eq_value_add_quad {n s : ℕ}
    (M : QuadraticActionValueModel n s)
    (hQuu_symm : M.2.2.2.2.2.IsSymm) (hQuu_det : IsUnit M.2.2.2.2.2.det)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin s)) :
    let duStar := ddpGainD M hQuu_det + WithLp.toLp 2 (ddpGainK M hQuu_det *ᵥ dx.ofLp)
    M.eval xHat uHat (xHat + dx) (uHat + du) =
      (ddpRiccatiStep M hQuu_det).eval xHat (xHat + dx) +
        (1 / 2 : ℝ) *
          inner ℝ (du - duStar) (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (du - duStar).ofLp)) := by
  dsimp only
  let d := ddpGainD M hQuu_det
  let K := ddpGainK M hQuu_det
  let duStar := d + WithLp.toLp 2 (K *ᵥ dx.ofLp)
  have hQuu_d : WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp) = -M.2.2.1 := by
    have h1 : d.ofLp = -(M.2.2.2.2.2⁻¹ *ᵥ M.2.2.1.ofLp) := by ext i; simp [d, ddpGainD_def]
    calc WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)
        = -WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (WithLp.toLp 2 (M.2.2.2.2.2⁻¹ *ᵥ M.2.2.1.ofLp)).ofLp) := by
          ext i; simp [h1, Matrix.mulVec_neg]
      _ = -M.2.2.1 := by rw [euc_mulVec_nonsing_inv hQuu_det]
  have hQuu_Kdx : WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp) =
      -WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp) := by
    calc WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp)
        = WithLp.toLp 2 ((M.2.2.2.2.2 * K) *ᵥ dx.ofLp) :=
          (euc_toLp_mul_mulVec M.2.2.2.2.2 K dx).symm
      _ = -WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp) := by
          have hmul : M.2.2.2.2.2 * K = -M.2.2.2.2.1ᵀ := by
            calc M.2.2.2.2.2 * K
                = -(M.2.2.2.2.2 * M.2.2.2.2.2⁻¹ * M.2.2.2.2.1ᵀ) := by
                  simp [K, ddpGainK_def, Matrix.mul_assoc]
              _ = -M.2.2.2.2.1ᵀ := by
                  rw [Matrix.mul_nonsing_inv M.2.2.2.2.2 hQuu_det, Matrix.one_mul]
          ext i; simp [hmul, Matrix.neg_mulVec]
  have hQuu_duStar : WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ duStar.ofLp) =
      -M.2.2.1 - WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp) := by
    dsimp only [duStar]
    rw [euc_toLp_mulVec_add, hQuu_d, hQuu_Kdx]
    abel
  have hquad_expand :
      inner ℝ (du - duStar) (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (du - duStar).ofLp)) =
        inner ℝ du (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ du.ofLp)) -
          2 * inner ℝ du (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ duStar.ofLp)) +
          inner ℝ duStar (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ duStar.ofLp)) := by
    rw [euc_toLp_mulVec_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    rw [euc_inner_symm_mulVec_comm' hQuu_symm duStar du]
    ring
  have hcross_du :
      inner ℝ du (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ duStar.ofLp)) =
        -inner ℝ M.2.2.1 du - inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ du.ofLp)) := by
    rw [hQuu_duStar, inner_sub_right, inner_neg_right]
    have h_a : inner ℝ du M.2.2.1 = inner ℝ M.2.2.1 du := real_inner_comm _ _
    have h_b : inner ℝ du (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) =
        inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ du.ofLp)) :=
      (real_inner_comm _ _).trans (euc_inner_transpose_mulVec' M.2.2.2.2.1 dx du)
    rw [h_a, h_b]
  have hquad_duStar :
      inner ℝ duStar (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ duStar.ofLp)) =
        -inner ℝ d M.2.2.1 - 2 * inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp)) dx -
          inner ℝ dx (WithLp.toLp 2 ((M.2.2.2.2.1 * K) *ᵥ dx.ofLp)) := by
    dsimp only [duStar]
    rw [inner_add_left, hQuu_duStar, inner_sub_right, inner_neg_right,
      inner_sub_right, inner_neg_right]
    have h1 : inner ℝ d (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) =
        inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp)) dx := by
      have hKT : Kᵀ = -M.2.2.2.2.1 * (M.2.2.2.2.2⁻¹)ᵀ := by
        simp [K, ddpGainK_def, Matrix.transpose_mul]
      have hinv_symm : (M.2.2.2.2.2⁻¹)ᵀ = M.2.2.2.2.2⁻¹ := by
        change M.2.2.2.2.2⁻¹.IsSymm
        rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQuu_symm]
      have hK_d : WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp) =
          WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp) := by
        calc WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp)
            = WithLp.toLp 2 ((-M.2.2.2.2.1 * M.2.2.2.2.2⁻¹) *ᵥ M.2.2.1.ofLp) := by
              rw [hKT, hinv_symm]
          _ = WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ (-(M.2.2.2.2.2⁻¹ *ᵥ M.2.2.1.ofLp))) := by
              ext i; simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg]
          _ = WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp) := by
              simp [d, ddpGainD_def]
      calc inner ℝ d (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp))
          = inner ℝ (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) d := real_inner_comm _ _
        _ = inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp)) :=
            euc_inner_transpose_mulVec' M.2.2.2.2.1 dx d
        _ = inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp)) dx := by
            rw [hK_d, real_inner_comm]
    have h2 : inner ℝ (WithLp.toLp 2 (K *ᵥ dx.ofLp)) M.2.2.1 =
        inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp)) dx :=
      (real_inner_comm _ _).trans (euc_inner_transpose_mulVec' K M.2.2.1 dx).symm
    have h3 : inner ℝ (WithLp.toLp 2 (K *ᵥ dx.ofLp)) (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) =
        inner ℝ dx (WithLp.toLp 2 ((M.2.2.2.2.1 * K) *ᵥ dx.ofLp)) := by
      calc inner ℝ (WithLp.toLp 2 (K *ᵥ dx.ofLp)) (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp))
          = inner ℝ (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) (WithLp.toLp 2 (K *ᵥ dx.ofLp)) :=
            real_inner_comm _ _
        _ = inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp)) :=
            euc_inner_transpose_mulVec' M.2.2.2.2.1 dx _
        _ = inner ℝ dx (WithLp.toLp 2 ((M.2.2.2.2.1 * K) *ᵥ dx.ofLp)) := by
            rw [← euc_toLp_mul_mulVec]
    rw [h1, h2, h3]
    ring
  rw [hquad_expand, hcross_du, hquad_duStar, QuadraticActionValueModel.eval_add,
    QuadraticValueModel.eval_add, ddpRiccatiStep_def]
  simp only [QuadraticActionValueModel.Q0_def, QuadraticActionValueModel.Qx_def,
    QuadraticActionValueModel.Qu_def, QuadraticActionValueModel.Qxx_def,
    QuadraticActionValueModel.Qxu_def, QuadraticActionValueModel.Quu_def,
    QuadraticValueModel.V0_def, QuadraticValueModel.v_def, QuadraticValueModel.S_def]
  rw [inner_sub_left, inner_neg_left, Matrix.add_mulVec, WithLp.toLp_add, inner_add_right]
  ring

/-- Global optimality of the affine control increment `duStar = d + K dx` whenever `Q_{uu}` is
symmetric and positive definite. -/
theorem QuadraticActionValueModel.eval_ge_ddpRiccatiStep_eval {n s : ℕ}
    (M : QuadraticActionValueModel n s)
    (hQuu_symm : M.2.2.2.2.2.IsSymm) (hQuu_pd : M.2.2.2.2.2.PosDef)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin s)) :
    (ddpRiccatiStep M (isUnit_iff_ne_zero.mpr hQuu_pd.det_pos.ne')).eval xHat (xHat + dx) ≤
      M.eval xHat uHat (xHat + dx) (uHat + du) := by
  have hdet : IsUnit M.2.2.2.2.2.det := isUnit_iff_ne_zero.mpr hQuu_pd.det_pos.ne'
  rw [QuadraticActionValueModel.eval_eq_value_add_quad M hQuu_symm hdet xHat uHat dx du]
  have hnn := euc_posDef_quad_nonneg' hQuu_pd
    (du - (ddpGainD M hdet + WithLp.toLp 2 (ddpGainK M hdet *ᵥ dx.ofLp)))
  linarith

end UnregularizedRiccati

/-! ### Levenberg--Marquardt regularized Riccati backup and backtracking descent -/

section RegularizedRiccati

/-- Levenberg--Marquardt regularized feedforward gain `d̃ = -(Q_{uu} + β I)⁻¹ Q_u` when
`Q_{uu} + β I` is invertible. -/
noncomputable def ddpRegGainD {n s : ℕ} (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det) :
    EuclideanSpace ℝ (Fin s) :=
  -WithLp.toLp 2
    ((Matrix.nonsingInvUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ))
      hreg_det)⁻¹.val *ᵥ M.2.2.1.ofLp)

/-- Definitional characterization of `Optimization.ddpRegGainD`. -/
theorem ddpRegGainD_def {n s : ℕ} (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det) :
    ddpRegGainD M β hreg_det =
      -WithLp.toLp 2
        ((M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹ *ᵥ M.2.2.1.ofLp) := by
  unfold ddpRegGainD; rw [nonsingInvUnit_val_inv]

/-- Levenberg--Marquardt regularized feedback gain `K̃ = -(Q_{uu} + β I)⁻¹ Q_{xu}ᵀ` when
`Q_{uu} + β I` is invertible. -/
noncomputable def ddpRegGainK {n s : ℕ} (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det) :
    Matrix (Fin s) (Fin n) ℝ :=
  -(Matrix.nonsingInvUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ))
    hreg_det)⁻¹.val * M.2.2.2.2.1ᵀ

/-- Definitional characterization of `Optimization.ddpRegGainK`. -/
theorem ddpRegGainK_def {n s : ℕ} (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det) :
    ddpRegGainK M β hreg_det =
      -(M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹ * M.2.2.2.2.1ᵀ := by
  unfold ddpRegGainK; rw [nonsingInvUnit_val_inv]

/-- Regularized DDP value-model update `(Ṽ0, ṽ, S̃)` induced by the affine feedback law
`δu = d̃ + K̃ δx` on `M` when `Q_{uu} + β I` is invertible. -/
noncomputable def ddpRegRiccatiStep {n s : ℕ} (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det) :
    QuadraticValueModel n :=
  let d := ddpRegGainD M β hreg_det
  let K := ddpRegGainK M β hreg_det
  let Quud := WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)
  (M.1 + inner ℝ d M.2.2.1 + (1 / 2 : ℝ) * inner ℝ d Quud,
    -M.2.1 - WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp) -
      WithLp.toLp 2 (Kᵀ *ᵥ Quud.ofLp) - WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp),
    M.2.2.2.1 + M.2.2.2.2.1 * K + Kᵀ * M.2.2.2.2.1ᵀ + Kᵀ * M.2.2.2.2.2 * K)

/-- Definitional characterization of `Optimization.ddpRegRiccatiStep`. -/
theorem ddpRegRiccatiStep_def {n s : ℕ} (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det) :
    ddpRegRiccatiStep M β hreg_det =
      let d := ddpRegGainD M β hreg_det
      let K := ddpRegGainK M β hreg_det
      let Quud := WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)
      (M.1 + inner ℝ d M.2.2.1 + (1 / 2 : ℝ) * inner ℝ d Quud,
        -M.2.1 - WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp) -
          WithLp.toLp 2 (Kᵀ *ᵥ Quud.ofLp) - WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp),
        M.2.2.2.1 + M.2.2.2.2.1 * K + Kᵀ * M.2.2.2.2.1ᵀ + Kᵀ * M.2.2.2.2.2 * K) := by
  unfold ddpRegRiccatiStep; rfl

/-- Symmetry preservation of `ddpRegRiccatiStep` when `Q_{xx}` and `Q_{uu}` are symmetric. -/
theorem isSymm_ddpRegRiccatiStep_S {n s : ℕ} {M : QuadraticActionValueModel n s} {β : ℝ}
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det)
    (hQxx : M.2.2.2.1.IsSymm) (hQuu : M.2.2.2.2.2.IsSymm) :
    (ddpRegRiccatiStep M β hreg_det).2.2.IsSymm := by
  rw [ddpRegRiccatiStep_def]
  dsimp only
  have hcross :
      (M.2.2.2.2.1 * ddpRegGainK M β hreg_det +
        (ddpRegGainK M β hreg_det)ᵀ * M.2.2.2.2.1ᵀ).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, add_comm]
  have hquad :
      ((ddpRegGainK M β hreg_det)ᵀ * M.2.2.2.2.2 * ddpRegGainK M β hreg_det).IsSymm := by
    calc ((ddpRegGainK M β hreg_det)ᵀ * M.2.2.2.2.2 * ddpRegGainK M β hreg_det)ᵀ
        = (ddpRegGainK M β hreg_det)ᵀ *
            (M.2.2.2.2.2ᵀ * (ddpRegGainK M β hreg_det)ᵀᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
      _ = (ddpRegGainK M β hreg_det)ᵀ * M.2.2.2.2.2 * ddpRegGainK M β hreg_det := by
          rw [hQuu, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [add_assoc M.2.2.2.1]
  exact (hQxx.add hcross).add hquad

/-- Exact quadratic evaluation identity for `ddpRegRiccatiStep`: when `Q_{uu}` is symmetric,
evaluating the regularized value model at `xHat + dx` coincides with evaluating `M` along the
regularized affine control law `uHat + (d̃ + K̃ dx)`. -/
theorem ddpRegRiccatiStep_eval_eq {n s : ℕ}
    (M : QuadraticActionValueModel n s) (β : ℝ)
    (hreg_det : IsUnit (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).det)
    (hQuu_symm : M.2.2.2.2.2.IsSymm)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (dx : EuclideanSpace ℝ (Fin n)) :
    let d := ddpRegGainD M β hreg_det
    let K := ddpRegGainK M β hreg_det
    (ddpRegRiccatiStep M β hreg_det).eval xHat (xHat + dx) =
      M.eval xHat uHat (xHat + dx) (uHat + (d + WithLp.toLp 2 (K *ᵥ dx.ofLp))) := by
  dsimp only
  let d := ddpRegGainD M β hreg_det
  let K := ddpRegGainK M β hreg_det
  have hKdx_Qu : inner ℝ M.2.2.1 (WithLp.toLp 2 (K *ᵥ dx.ofLp)) =
      inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp)) dx :=
    (euc_inner_transpose_mulVec' K M.2.2.1 dx).symm
  have hKdx_Quud' : inner ℝ (WithLp.toLp 2 (K *ᵥ dx.ofLp))
        (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)) =
      inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ (M.2.2.2.2.2 *ᵥ d.ofLp))) dx := by
    rw [real_inner_comm]
    simpa [WithLp.ofLp_toLp] using
      (euc_inner_transpose_mulVec' K (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)) dx).symm
  have hKdx_Quud : inner ℝ d (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp)) =
      inner ℝ (WithLp.toLp 2 (Kᵀ *ᵥ (M.2.2.2.2.2 *ᵥ d.ofLp))) dx := by
    rw [euc_inner_symm_mulVec_comm' hQuu_symm]
    exact hKdx_Quud'
  have hdx_Qxu_Kdx : inner ℝ dx (WithLp.toLp 2 ((Kᵀ * M.2.2.2.2.1ᵀ) *ᵥ dx.ofLp)) =
      inner ℝ dx (WithLp.toLp 2 ((M.2.2.2.2.1 * K) *ᵥ dx.ofLp)) := by
    rw [euc_inner_mul_mulVec, real_inner_comm]
    calc inner ℝ (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) (WithLp.toLp 2 (Kᵀᵀ *ᵥ dx.ofLp))
        = inner ℝ (WithLp.toLp 2 (M.2.2.2.2.1ᵀ *ᵥ dx.ofLp)) (WithLp.toLp 2 (K *ᵥ dx.ofLp)) := by
          rw [Matrix.transpose_transpose]
      _ = inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp)) :=
          euc_inner_transpose_mulVec' M.2.2.2.2.1 dx _
      _ = inner ℝ dx (WithLp.toLp 2 ((M.2.2.2.2.1 * K) *ᵥ dx.ofLp)) := by
          rw [← euc_toLp_mul_mulVec]
  have hdx_KQuuK : inner ℝ (WithLp.toLp 2 (K *ᵥ dx.ofLp))
        (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp)) =
      inner ℝ dx (WithLp.toLp 2 ((Kᵀ * M.2.2.2.2.2 * K) *ᵥ dx.ofLp)) := by
    rw [Matrix.mul_assoc, euc_inner_mul_mulVec, Matrix.transpose_transpose, euc_toLp_mul_mulVec]
  have hcomm1 : inner ℝ d M.2.2.1 = inner ℝ M.2.2.1 d := real_inner_comm _ _
  have hcomm2 : inner ℝ (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp)) dx =
      inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp)) := real_inner_comm _ _
  have hcomm3 : inner ℝ dx (WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ (WithLp.toLp 2 (K *ᵥ dx.ofLp)).ofLp)) =
      inner ℝ dx (WithLp.toLp 2 ((M.2.2.2.2.1 * K) *ᵥ dx.ofLp)) := by
    rw [← euc_toLp_mul_mulVec]
  dsimp only [d, K] at hKdx_Qu hKdx_Quud hKdx_Quud' hdx_Qxu_Kdx hdx_KQuuK hcomm1 hcomm2 hcomm3
  rw [QuadraticValueModel.eval_add, QuadraticActionValueModel.eval_add, ddpRegRiccatiStep_def]
  simp only [QuadraticValueModel.V0_def, QuadraticValueModel.v_def, QuadraticValueModel.S_def,
    QuadraticActionValueModel.Q0_def, QuadraticActionValueModel.Qx_def,
    QuadraticActionValueModel.Qu_def, QuadraticActionValueModel.Qxx_def,
    QuadraticActionValueModel.Qxu_def, QuadraticActionValueModel.Quu_def]
  rw [inner_add_right, euc_toLp_mulVec_add, inner_add_right, euc_toLp_mulVec_add,
    inner_add_left, inner_add_right, inner_add_right]
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_neg_left]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    WithLp.toLp_add, WithLp.toLp_add, WithLp.toLp_add,
    inner_add_right, inner_add_right, inner_add_right]
  rw [hdx_Qxu_Kdx, ← hdx_KQuuK, hKdx_Qu, hKdx_Quud, hKdx_Quud', hcomm1, hcomm2, hcomm3]
  ring

/-- At `β = 0`, the regularized feedforward gain `ddpRegGainD` agrees with `ddpGainD`. -/
theorem ddpRegGainD_zero {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) :
    ddpRegGainD M 0 (by simpa using hQuu_det) = ddpGainD M hQuu_det := by
  simp [ddpRegGainD_def, ddpGainD_def]

/-- At `β = 0`, the regularized feedback gain `ddpRegGainK` agrees with `ddpGainK`. -/
theorem ddpRegGainK_zero {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_det : IsUnit M.2.2.2.2.2.det) :
    ddpRegGainK M 0 (by simpa using hQuu_det) = ddpGainK M hQuu_det := by
  simp [ddpRegGainK_def, ddpGainK_def]

/-- At `β = 0`, when `Q_{uu}` is symmetric and invertible, `ddpRegRiccatiStep M 0` coincides
identically with `ddpRiccatiStep M`. -/
theorem ddpRegRiccatiStep_zero_eq {n s : ℕ} (M : QuadraticActionValueModel n s)
    (hQuu_symm : M.2.2.2.2.2.IsSymm) (hQuu_det : IsUnit M.2.2.2.2.2.det) :
    ddpRegRiccatiStep M 0 (by simpa using hQuu_det) = ddpRiccatiStep M hQuu_det := by
  rw [ddpRegRiccatiStep_def, ddpRegGainD_zero M hQuu_det, ddpRegGainK_zero M hQuu_det,
    ddpRiccatiStep_def]
  dsimp only
  let d := ddpGainD M hQuu_det
  let K := ddpGainK M hQuu_det
  have hQuud : WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp) = -M.2.2.1 := by
    have h1 : d.ofLp = -(M.2.2.2.2.2⁻¹ *ᵥ M.2.2.1.ofLp) := by ext i; simp [d, ddpGainD_def]
    calc WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)
        = -WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ (WithLp.toLp 2 (M.2.2.2.2.2⁻¹ *ᵥ M.2.2.1.ofLp)).ofLp) := by
          ext i; simp [h1, Matrix.mulVec_neg]
      _ = -M.2.2.1 := by rw [euc_mulVec_nonsing_inv hQuu_det]
  have hQuud_vec : M.2.2.2.2.2 *ᵥ d.ofLp = -M.2.2.1.ofLp := congr_arg WithLp.ofLp hQuud
  have hQuuK : M.2.2.2.2.2 * K = -M.2.2.2.2.1ᵀ := by
    calc M.2.2.2.2.2 * K
        = -(M.2.2.2.2.2 * M.2.2.2.2.2⁻¹ * M.2.2.2.2.1ᵀ) := by
          simp [K, ddpGainK_def, Matrix.mul_assoc]
      _ = -M.2.2.2.2.1ᵀ := by rw [Matrix.mul_nonsing_inv M.2.2.2.2.2 hQuu_det, Matrix.one_mul]
  have hKT_Qu : WithLp.toLp 2 (Kᵀ *ᵥ M.2.2.1.ofLp) = WithLp.toLp 2 (M.2.2.2.2.1 *ᵥ d.ofLp) := by
    have hinv_symm : (M.2.2.2.2.2⁻¹)ᵀ = M.2.2.2.2.2⁻¹ := by
      change M.2.2.2.2.2⁻¹.IsSymm
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQuu_symm]
    have hKT : Kᵀ = -M.2.2.2.2.1 * M.2.2.2.2.2⁻¹ := by
      simp [K, ddpGainK_def, Matrix.transpose_mul, hinv_symm]
    rw [hKT]
    ext i
    simp [d, ddpGainD_def, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg]
  ext1
  · dsimp only
    rw [hQuud, inner_neg_right]; ring
  ext1
  · dsimp only
    rw [hQuud_vec, ← hKT_Qu]
    ext i; simp [K, Matrix.mulVec_neg]
  · dsimp only
    calc M.2.2.2.1 + M.2.2.2.2.1 * K + Kᵀ * M.2.2.2.2.1ᵀ + Kᵀ * M.2.2.2.2.2 * K
        = M.2.2.2.1 + M.2.2.2.2.1 * K + Kᵀ * M.2.2.2.2.1ᵀ + Kᵀ * (M.2.2.2.2.2 * K) := by
          rw [Matrix.mul_assoc]
      _ = M.2.2.2.1 + M.2.2.2.2.1 * K + Kᵀ * M.2.2.2.2.1ᵀ + Kᵀ * (-M.2.2.2.2.1ᵀ) := by rw [hQuuK]
      _ = M.2.2.2.1 + M.2.2.2.2.1 * K := by simp [Matrix.mul_neg]

/-- Strict quadratic-model descent along the Levenberg--Marquardt regularized direction
`δu = α d̃` for all `α ∈ (0, 1]` whenever `Q_{uu} + β I` is positive definite with `β ≥ 0` and
`Q_u ≠ 0`. -/
theorem ddpReg_backtracking_descent {n s : ℕ}
    (M : QuadraticActionValueModel n s)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s)) {β α : ℝ}
    (hreg_pd : (M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)).PosDef)
    (hβ : 0 ≤ β) (hα0 : 0 < α) (hα1 : α ≤ 1) (hQu : M.2.2.1 ≠ 0) :
    M.eval xHat uHat xHat
        (uHat + α • ddpRegGainD M β (isUnit_iff_ne_zero.mpr hreg_pd.det_pos.ne')) <
      M.1 := by
  let H := M.2.2.2.2.2 + β • (1 : Matrix (Fin s) (Fin s) ℝ)
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hreg_pd.det_pos.ne'
  let d := ddpRegGainD M β hdet
  have hHd : WithLp.toLp 2 (H *ᵥ d.ofLp) = -M.2.2.1 := by
    have h1 : d.ofLp = -(H⁻¹ *ᵥ M.2.2.1.ofLp) := by ext i; simp [d, ddpRegGainD_def, H]
    calc WithLp.toLp 2 (H *ᵥ d.ofLp)
        = -WithLp.toLp 2 (H *ᵥ (WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp)).ofLp) := by
          ext i; simp [h1, Matrix.mulVec_neg]
      _ = -M.2.2.1 := by rw [euc_mulVec_nonsing_inv hdet]
  have hQuud : WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp) = -M.2.2.1 - β • d := by
    have hH_split : WithLp.toLp 2 (H *ᵥ d.ofLp) =
        WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp) + β • d := by
      ext i; simp [H, Matrix.add_mulVec, Matrix.smul_mulVec]
    have h2 : WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp) + β • d = -M.2.2.1 := hH_split.symm.trans hHd
    exact eq_sub_of_add_eq h2
  have hd_Qu : inner ℝ M.2.2.1 d = -inner ℝ M.2.2.1 (WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp)) := by
    have hd_eq : d = -WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp) := ddpRegGainD_def M β hdet
    rw [hd_eq, inner_neg_right]
  have hd_Quud : inner ℝ d (WithLp.toLp 2 (M.2.2.2.2.2 *ᵥ d.ofLp)) =
      inner ℝ M.2.2.1 (WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp)) - β * inner ℝ d d := by
    rw [hQuud, inner_sub_right, inner_neg_right, inner_smul_right]
    have hcomm : inner ℝ d M.2.2.1 = inner ℝ M.2.2.1 d := real_inner_comm _ _
    rw [hcomm, hd_Qu]
    ring
  have heval : M.eval xHat uHat xHat (uHat + α • d) - M.1 =
      -(α * (1 - α / 2)) * inner ℝ M.2.2.1 (WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp)) -
        (α ^ 2 * β / 2) * inner ℝ d d := by
    have heval0 : M.eval xHat uHat xHat (uHat + α • d) =
        M.eval xHat uHat (xHat + 0) (uHat + α • d) := by simp
    rw [heval0, QuadraticActionValueModel.eval_add]
    simp only [QuadraticActionValueModel.Q0_def, QuadraticActionValueModel.Qx_def,
      QuadraticActionValueModel.Qu_def, QuadraticActionValueModel.Qxx_def,
      QuadraticActionValueModel.Qxu_def, QuadraticActionValueModel.Quu_def,
      inner_zero_right, inner_zero_left, euc_toLp_mulVec_smul, inner_smul_right,
      inner_smul_left, starRingEnd_apply, star_trivial, hd_Qu, hd_Quud]
    ring
  have hinv_pos : 0 < inner ℝ M.2.2.1 (WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp)) :=
    euc_posDef_inv_quad_pos' hreg_pd hQu
  have hα_coeff : 0 < α * (1 - α / 2) := mul_pos hα0 (by linarith)
  have hprod_pos :
      0 < (α * (1 - α / 2)) * inner ℝ M.2.2.1 (WithLp.toLp 2 (H⁻¹ *ᵥ M.2.2.1.ofLp)) :=
    mul_pos hα_coeff hinv_pos
  have hdd_nn : 0 ≤ inner ℝ d d := real_inner_self_nonneg
  have hβ_term_nn : 0 ≤ (α ^ 2 * β / 2) * inner ℝ d d := by positivity
  change M.eval xHat uHat xHat (uHat + α • d) < M.1
  linarith

end RegularizedRiccati

/-! ### Multi-stage backward pass, forward pass, and DDP operator -/

section MultiStageSweep

/-- Single-stage backward step combining `ddpSecondOrderExpand` with `ddpRiccatiStep`, `ddpGainD`,
and `ddpGainK` when `Q_{uu}` is invertible, falling back to `((Q0, -Qx, Qxx), 0, 0)` otherwise. -/
noncomputable def ddpBackwardStep {n s : ℕ}
    (f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (VNext : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (xHatNext : EuclideanSpace ℝ (Fin n)) :
    QuadraticValueModel n × EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ := by
  classical
  let Q := ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext
  exact if hQuu : IsUnit Q.2.2.2.2.2.det then
    (ddpRiccatiStep Q hQuu, ddpGainD Q hQuu, ddpGainK Q hQuu)
  else
    ((Q.1, -Q.2.1, Q.2.2.2.1), 0, 0)

/-- When `Q_{uu}` is invertible, `ddpBackwardStep` reduces to the unregularized Riccati step
and gains. -/
theorem ddpBackwardStep_of_isUnit {n s : ℕ}
    (f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (VNext : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (xHatNext : EuclideanSpace ℝ (Fin n))
    (hQuu : IsUnit (ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext).2.2.2.2.2.det) :
    ddpBackwardStep f_k ℓ_k VNext xHat uHat xHatNext =
      let Q := ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext
      (ddpRiccatiStep Q hQuu, ddpGainD Q hQuu, ddpGainK Q hQuu) := by
  unfold ddpBackwardStep
  dsimp only
  simp only [hQuu, ↓reduceDIte]

/-- When `Q_{uu}` is not invertible, `ddpBackwardStep` falls back to zero gains and unupdated
value Hessian. -/
theorem ddpBackwardStep_of_not_isUnit {n s : ℕ}
    (f_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ_k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (VNext : QuadraticValueModel n)
    (xHat : EuclideanSpace ℝ (Fin n)) (uHat : EuclideanSpace ℝ (Fin s))
    (xHatNext : EuclideanSpace ℝ (Fin n))
    (hQuu : ¬IsUnit (ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext).2.2.2.2.2.det) :
    ddpBackwardStep f_k ℓ_k VNext xHat uHat xHatNext =
      let Q := ddpSecondOrderExpand f_k ℓ_k VNext xHat uHat xHatNext
      ((Q.1, -Q.2.1, Q.2.2.2.1), 0, 0) := by
  unfold ddpBackwardStep
  dsimp only
  simp only [hQuu, ↓reduceDIte]

private noncomputable def ddpBackwardModelsAux {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    (r : ℕ) → r ≤ N → QuadraticValueModel n
  | 0, _ =>
      (ℓT (x (Fin.last N)), -eucGrad ℓT (x (Fin.last N)), eucHess ℓT (x (Fin.last N)))
  | r + 1, hr =>
      let k : Fin N := ⟨N - (r + 1), by omega⟩
      let VNext := ddpBackwardModelsAux f ℓ ℓT x u r (Nat.le_of_succ_le hr)
      (ddpBackwardStep (f k) (ℓ k) VNext (x k.castSucc) (u k) (x k.succ)).1

/-- Backward-pass quadratic value models `V_0, …, V_N` along `(x, u)`, defined recursively from
`k = N` down to `k = 0`. -/
noncomputable def ddpBackwardModels {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s))
    (k : Fin (N + 1)) : QuadraticValueModel n :=
  ddpBackwardModelsAux f ℓ ℓT x u (N - k.1) (by omega)

@[simp]
lemma ddpBackwardModels_last {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpBackwardModels f ℓ ℓT x u (Fin.last N) =
      (ℓT (x (Fin.last N)), -eucGrad ℓT (x (Fin.last N)), eucHess ℓT (x (Fin.last N))) := by
  simp only [ddpBackwardModels, Fin.val_last, Nat.sub_self, ddpBackwardModelsAux]

@[simp]
lemma ddpBackwardModels_castSucc {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) (k : Fin N) :
    ddpBackwardModels f ℓ ℓT x u k.castSucc =
      (ddpBackwardStep (f k) (ℓ k) (ddpBackwardModels f ℓ ℓT x u k.succ)
        (x k.castSucc) (u k) (x k.succ)).1 := by
  rcases k with ⟨m, hm⟩
  have hsub : N - m = (N - (m + 1)) + 1 := by omega
  have hk_eq : (⟨N - ((N - (m + 1)) + 1), by omega⟩ : Fin N) = ⟨m, hm⟩ := by
    ext; dsimp; omega
  have hsucc_eq : N - (⟨m, hm⟩ : Fin N).succ.1 = N - (m + 1) := rfl
  unfold ddpBackwardModels
  conv_lhs => simp only [Fin.val_castSucc, hsub, ddpBackwardModelsAux, hk_eq]
  simp only [hsucc_eq]

/-- Stagewise DDP feedforward and feedback gains `(d_k, K_k)` (`k : Fin N`) computed along
`(x, u)` from `ddpBackwardModels`. -/
noncomputable def ddpBackwardGains {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) (k : Fin N) :
    EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ :=
  (ddpBackwardStep (f k) (ℓ k) (ddpBackwardModels f ℓ ℓT x u k.succ)
    (x k.castSucc) (u k) (x k.succ)).2

/-- Definitional characterization of `Optimization.ddpBackwardGains`. -/
theorem ddpBackwardGains_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) (k : Fin N) :
    ddpBackwardGains f ℓ ℓT x u k =
      (ddpBackwardStep (f k) (ℓ k) (ddpBackwardModels f ℓ ℓT x u k.succ)
        (x k.castSucc) (u k) (x k.succ)).2 := by unfold ddpBackwardGains; rfl

/-- Prefix forward-pass control rollout of length `m ≤ N`: computes `u_new(0), …, u_new(m-1)` by
structural recursion on `m`. -/
noncomputable def ddpForwardPrefix {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (xNominal : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNominal : Fin N → EuclideanSpace ℝ (Fin s))
    (gains : Fin N → EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ) :
    (m : ℕ) → m ≤ N → Fin m → EuclideanSpace ℝ (Fin s)
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i =>
      let uPrev := ddpForwardPrefix f x₀ xNominal uNominal gains m (Nat.le_of_succ_le hm)
      if hi : i.1 < m then
        uPrev ⟨i.1, hi⟩
      else
        let uExt : Fin N → EuclideanSpace ℝ (Fin s) := fun j ↦
          if hj : j.1 < m then uPrev ⟨j.1, hj⟩ else 0
        let k : Fin N := ⟨m, hm⟩
        let xCurr := ddpRollout f x₀ uExt k.castSucc
        uNominal k + (gains k).1 +
          WithLp.toLp 2 ((gains k).2 *ᵥ (xCurr - xNominal k.castSucc).ofLp)

/-- Full forward-pass control sequence `u_new : Fin N → EuclideanSpace ℝ (Fin s)`. -/
noncomputable def ddpForwardControls {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (xNominal : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNominal : Fin N → EuclideanSpace ℝ (Fin s))
    (gains : Fin N → EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ) :
    Fin N → EuclideanSpace ℝ (Fin s) :=
  ddpForwardPrefix f x₀ xNominal uNominal gains N le_rfl

/-- Definitional characterization of `Optimization.ddpForwardControls`. -/
theorem ddpForwardControls_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (xNominal : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNominal : Fin N → EuclideanSpace ℝ (Fin s))
    (gains : Fin N → EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ) :
    ddpForwardControls f x₀ xNominal uNominal gains =
      ddpForwardPrefix f x₀ xNominal uNominal gains N le_rfl := by
  unfold ddpForwardControls; rfl

/-- One full unregularized DDP iteration `u ↦ Φ(u)` from initial state `x₀`. -/
noncomputable def ddpStep {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    Fin N → EuclideanSpace ℝ (Fin s) :=
  let x := ddpRollout f x₀ u
  ddpForwardControls f x₀ x u (ddpBackwardGains f ℓ ℓT x u)

/-- Definitional characterization of `Optimization.ddpStep`. -/
theorem ddpStep_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpStep f ℓ ℓT x₀ u =
      let x := ddpRollout f x₀ u
      ddpForwardControls f x₀ x u (ddpBackwardGains f ℓ ℓT x u) := by
  unfold ddpStep; rfl

end MultiStageSweep

/-! ### Pontryagin adjoint stationarity and fixed-point invariance -/

section AdjointAndStationarity

private noncomputable def ddpAdjointAux {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    (r : ℕ) → r ≤ N → EuclideanSpace ℝ (Fin n)
  | 0, _ => eucGrad ℓT (x (Fin.last N))
  | r + 1, hr =>
      let k : Fin N := ⟨N - (r + 1), by omega⟩
      let lamNext := ddpAdjointAux f ℓ ℓT x u r (Nat.le_of_succ_le hr)
      gradX (ℓ k) (x k.castSucc) (u k) +
        WithLp.toLp 2 ((jacX (f k) (x k.castSucc) (u k))ᵀ *ᵥ lamNext.ofLp)

/-- Pontryagin adjoint costates `λ_0, …, λ_N` along `(x, u)`: `λ_N = ∇ℓ_N(x_N)` and
`λ_k = ∇_x ℓ_k(x_k, u_k) + (D_x f_k(x_k, u_k))ᵀ λ_{k+1}`. -/
noncomputable def ddpAdjoint {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s))
    (k : Fin (N + 1)) : EuclideanSpace ℝ (Fin n) :=
  ddpAdjointAux f ℓ ℓT x u (N - k.1) (by omega)

@[simp]
lemma ddpAdjoint_last {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpAdjoint f ℓ ℓT x u (Fin.last N) = eucGrad ℓT (x (Fin.last N)) := by
  simp only [ddpAdjoint, Fin.val_last, Nat.sub_self, ddpAdjointAux]

@[simp]
lemma ddpAdjoint_castSucc {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) (k : Fin N) :
    ddpAdjoint f ℓ ℓT x u k.castSucc =
      gradX (ℓ k) (x k.castSucc) (u k) +
        WithLp.toLp 2 ((jacX (f k) (x k.castSucc) (u k))ᵀ *ᵥ
          (ddpAdjoint f ℓ ℓT x u k.succ).ofLp) := by
  rcases k with ⟨m, hm⟩
  have hsub : N - m = (N - (m + 1)) + 1 := by omega
  have hk_eq : (⟨N - ((N - (m + 1)) + 1), by omega⟩ : Fin N) = ⟨m, hm⟩ := by
    ext; dsimp; omega
  have hsucc_eq : N - (⟨m, hm⟩ : Fin N).succ.1 = N - (m + 1) := rfl
  unfold ddpAdjoint
  conv_lhs => simp only [Fin.val_castSucc, hsub, ddpAdjointAux, hk_eq]
  simp only [hsucc_eq]

/-- Stagewise first-order stationarity of control sequence `u` from initial state `x₀`:
`∇_u ℓ_k(x_k, u_k) + (D_u f_k(x_k, u_k))ᵀ λ_{k+1} = 0` for all `k : Fin N`. -/
def ddpStageStationary {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) : Prop :=
  let x := ddpRollout f x₀ u
  let lam := ddpAdjoint f ℓ ℓT x u
  ∀ k : Fin N,
    gradU (ℓ k) (x k.castSucc) (u k) +
      WithLp.toLp 2 ((jacU (f k) (x k.castSucc) (u k))ᵀ *ᵥ (lam k.succ).ofLp) = 0

/-- Definitional characterization of `Optimization.ddpStageStationary`. -/
theorem ddpStageStationary_def {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s)) :
    ddpStageStationary f ℓ ℓT x₀ u =
      (let x := ddpRollout f x₀ u
       let lam := ddpAdjoint f ℓ ℓT x u
       ∀ k : Fin N,
         gradU (ℓ k) (x k.castSucc) (u k) +
           WithLp.toLp 2 ((jacU (f k) (x k.castSucc) (u k))ᵀ *ᵥ (lam k.succ).ofLp) = 0) := by
  unfold ddpStageStationary; rfl

private lemma ddpRollout_congr_prefix {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : Fin N → EuclideanSpace ℝ (Fin s))
    (m : ℕ) (hm : m ≤ N) (hagree : ∀ j : Fin N, j.1 < m → u₁ j = u₂ j) :
    ddpRollout f x₀ u₁ ⟨m, Nat.lt_succ_of_le hm⟩ =
      ddpRollout f x₀ u₂ ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let k : Fin N := ⟨m, hm⟩
    have hcast : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) = k.succ := rfl
    rw [hcast, ddpRollout_succ, ddpRollout_succ]
    have hprev := ih (Nat.le_of_succ_le hm) fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj)
    have hk_eq : u₁ k = u₂ k := hagree k (Nat.lt_succ_self m)
    exact congr_arg₂ (f k) hprev hk_eq

private lemma ddpForwardPrefix_agree {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (xNominal : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNominal : Fin N → EuclideanSpace ℝ (Fin s))
    (gains : Fin N → EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ) :
    ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ N) (hm₂ : m₂ ≤ N) (h12 : m₁ ≤ m₂) (i : Fin m₁),
      ddpForwardPrefix f x₀ xNominal uNominal gains m₁ hm₁ i =
        ddpForwardPrefix f x₀ xNominal uNominal gains m₂ hm₂ ⟨i.1, lt_of_lt_of_le i.2 h12⟩ := by
  intro m₁ m₂ hm₁ hm₂ h12 i
  induction m₂ with
  | zero =>
    have hi := i.2
    omega
  | succ m₂ ih =>
    by_cases h_eq : m₁ = m₂ + 1
    · subst h_eq; rfl
    · have h12' : m₁ ≤ m₂ := by omega
      conv_rhs => unfold ddpForwardPrefix
      dsimp only
      have hi : i.1 < m₂ := lt_of_lt_of_le i.2 h12'
      simp only [hi, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm₂) h12'

private lemma ddpForwardPrefix_succ_last {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (xNominal : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNominal : Fin N → EuclideanSpace ℝ (Fin s))
    (gains : Fin N → EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ)
    (m : ℕ) (hm : m < N) :
    ddpForwardPrefix f x₀ xNominal uNominal gains (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      let uPrev := ddpForwardPrefix f x₀ xNominal uNominal gains m (Nat.le_of_succ_le hm)
      let uExt : Fin N → EuclideanSpace ℝ (Fin s) := fun j ↦
        if hj : j.1 < m then uPrev ⟨j.1, hj⟩ else 0
      let k : Fin N := ⟨m, hm⟩
      uNominal k + (gains k).1 +
        WithLp.toLp 2
          ((gains k).2 *ᵥ (ddpRollout f x₀ uExt k.castSucc - xNominal k.castSucc).ofLp) := by
  unfold ddpForwardPrefix
  dsimp only
  simp only [lt_self_iff_false, ↓reduceDIte]

/-- Stagewise equation for `ddpForwardControls`: at every stage `k : Fin N`, the new control
equals `uNominal k + d_k + K_k (x_new(k) - xNominal(k))`. -/
theorem ddpForwardControls_apply {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (xNominal : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uNominal : Fin N → EuclideanSpace ℝ (Fin s))
    (gains : Fin N → EuclideanSpace ℝ (Fin s) × Matrix (Fin s) (Fin n) ℝ)
    (k : Fin N) :
    let uNew := ddpForwardControls f x₀ xNominal uNominal gains
    uNew k = uNominal k + (gains k).1 +
      WithLp.toLp 2
        ((gains k).2 *ᵥ (ddpRollout f x₀ uNew k.castSucc - xNominal k.castSucc).ofLp) := by
  dsimp only
  rcases k with ⟨m, hm⟩
  have h1 :
      ddpForwardPrefix f x₀ xNominal uNominal gains (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
        ddpForwardPrefix f x₀ xNominal uNominal gains N le_rfl ⟨m, hm⟩ :=
    ddpForwardPrefix_agree f x₀ xNominal uNominal gains (m + 1) N hm le_rfl hm
      ⟨m, Nat.lt_succ_self m⟩
  conv_lhs => rw [ddpForwardControls_def, ← h1, ddpForwardPrefix_succ_last]
  dsimp only
  congr 5
  refine ddpRollout_congr_prefix f x₀
    (fun j ↦ if hj : j.1 < m then
      ddpForwardPrefix f x₀ xNominal uNominal gains m (Nat.le_of_succ_le hm) ⟨j.1, hj⟩ else 0)
    (ddpForwardControls f x₀ xNominal uNominal gains)
    m (Nat.le_of_succ_le hm) fun j hj ↦ ?_
  simp only [hj, ↓reduceDIte]
  rw [ddpForwardControls_def]
  have h2 : ddpForwardPrefix f x₀ xNominal uNominal gains m (Nat.le_of_succ_le hm) ⟨j.1, hj⟩ =
      ddpForwardPrefix f x₀ xNominal uNominal gains N le_rfl j :=
    ddpForwardPrefix_agree f x₀ xNominal uNominal gains m N (Nat.le_of_succ_le hm) le_rfl
      (Nat.le_of_succ_le hm) ⟨j.1, hj⟩
  exact h2

/-- **Fixed-point invariance of stationary controls**: if `u` is stagewise stationary for
`(f, ℓ, ℓT)` from `x₀`, then `ddpBackwardModels` satisfies `(V k).2.1 = -λ_k` and `d_k = 0` at
every stage, so `ddpStep f ℓ ℓT x₀ u = u`. -/
theorem ddpStep_eq_self_of_stationary {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → EuclideanSpace ℝ (Fin s))
    (hstat : ddpStageStationary f ℓ ℓT x₀ u) :
    ddpStep f ℓ ℓT x₀ u = u := by
  let x := ddpRollout f x₀ u
  let lam := ddpAdjoint f ℓ ℓT x u
  let V := ddpBackwardModels f ℓ ℓT x u
  have hv_lam : ∀ k : Fin (N + 1), (V k).2.1 = -lam k := by
    refine Fin.reverseInduction (motive := fun k ↦ (V k).2.1 = -lam k) ?_ ?_
    · dsimp only [V, lam]
      rw [ddpBackwardModels_last, ddpAdjoint_last]
    · intro k ih
      have hp : -(V k.succ).2.1 +
          WithLp.toLp 2 ((V k.succ).2.2 *ᵥ (f k (x k.castSucc) (u k) - x k.succ).ofLp) =
          lam k.succ := by
        have hx_succ : f k (x k.castSucc) (u k) = x k.succ := (ddpRollout_succ f x₀ u k).symm
        simp [hx_succ, ih]
      have hQu : (ddpSecondOrderExpand (f k) (ℓ k) (V k.succ)
          (x k.castSucc) (u k) (x k.succ)).2.2.1 = 0 := by
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        rw [hp]
        exact hstat k
      have hQx : (ddpSecondOrderExpand (f k) (ℓ k) (V k.succ)
          (x k.castSucc) (u k) (x k.succ)).2.1 = lam k.castSucc := by
        dsimp only [lam]
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        rw [hp, ddpAdjoint_castSucc]
      dsimp only [V] at hQu hQx ⊢
      by_cases hQuu : IsUnit (ddpSecondOrderExpand (f k) (ℓ k)
          (ddpBackwardModels f ℓ ℓT x u k.succ) (x k.castSucc) (u k) (x k.succ)).2.2.2.2.2.det
      · rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hQuu]
        dsimp only
        rw [ddpRiccatiStep_def]
        dsimp only
        rw [hQu, hQx]
        simp
      · rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_not_isUnit _ _ _ _ _ _ hQuu]
        dsimp only
        rw [hQx]
  have hgains_zero : ∀ k : Fin N, (ddpBackwardGains f ℓ ℓT x u k).1 = 0 := by
    intro k
    have hp : -(V k.succ).2.1 +
        WithLp.toLp 2 ((V k.succ).2.2 *ᵥ (f k (x k.castSucc) (u k) - x k.succ).ofLp) =
        lam k.succ := by
      have hx_succ : f k (x k.castSucc) (u k) = x k.succ := (ddpRollout_succ f x₀ u k).symm
      simp [hx_succ, hv_lam k.succ]
    have hQu : (ddpSecondOrderExpand (f k) (ℓ k) (V k.succ)
        (x k.castSucc) (u k) (x k.succ)).2.2.1 = 0 := by
      rw [ddpSecondOrderExpand_def]
      simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
      rw [hp]
      exact hstat k
    dsimp only [V] at hQu
    by_cases hQuu : IsUnit (ddpSecondOrderExpand (f k) (ℓ k)
        (ddpBackwardModels f ℓ ℓT x u k.succ) (x k.castSucc) (u k) (x k.succ)).2.2.2.2.2.det
    · rw [ddpBackwardGains_def, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hQuu]
      dsimp only
      rw [ddpGainD_def, hQu]
      simp
    · rw [ddpBackwardGains_def, ddpBackwardStep_of_not_isUnit _ _ _ _ _ _ hQuu]
  funext k
  rcases k with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let k : Fin N := ⟨m, hm⟩
    have hstep_k : ddpStep f ℓ ℓT x₀ u k =
        ddpForwardControls f x₀ x u (ddpBackwardGains f ℓ ℓT x u) k := rfl
    rw [hstep_k, ddpForwardControls_apply]
    have hroll_eq : ddpRollout f x₀ (ddpForwardControls f x₀ x u (ddpBackwardGains f ℓ ℓT x u))
        k.castSucc = x k.castSucc := by
      refine ddpRollout_congr_prefix f x₀
        (ddpForwardControls f x₀ x u (ddpBackwardGains f ℓ ℓT x u)) u
        m (Nat.le_of_lt hm) fun j hj ↦ ?_
      exact ih j.1 hj (lt_trans hj hm)
    rw [hroll_eq, hgains_zero k]
    simp only [add_zero, sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
    rfl

end AdjointAndStationarity

end Optimization
