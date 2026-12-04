module

public import PaperLib.Optimization.Control.KalmanRiccati
public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Discrete-Time LQG Bellman Gap and Stationary Kalman Covariance Decomposition

Foundational algebraic identities for discrete-time linear-quadratic-Gaussian (LQG) control:

1. **LQR Bellman suboptimality gap**: `Optimization.lqrBellmanGap`, completion-of-squares
   quadratic form along DARE solutions (`Optimization.lqrBellmanGap_eq_quad_of_dare` and
   `Optimization.lqrBellmanGap_eq_quad_of_negGain`), nonnegativity, and zero characterization.
2. **Stationary Kalman filter covariances and state-feedback specialization**: innovation state
   covariance `Optimization.kalmanInnovStateCov`, symmetry, positive semidefiniteness, the exact
   prior decomposition `kalmanInnovStateCov C SigmaV S + Matrix.kalmanCovUpdate C S SigmaV = S`,
   and the full-state observation specialization `C = 1, SigmaV = 0, S = SigmaW`.
3. **Two-dimensional `Fin 2` positive and negative witnesses**:
   `Optimization.exists_lqrBellmanGap_pos_and_zero_fin_two` and
   `Optimization.exists_kalmanInnovStateCov_add_kalmanCovUpdate_fin_two`.

## Main declarations

- `Optimization.lqrBellmanGap`, `Optimization.lqrBellmanGap_def`,
  `Optimization.lqrBellmanGap_apply`, `Optimization.lqrBellmanGap_eq_quad_of_dare`,
  `Optimization.lqrBellmanGap_eq_quad_of_negGain`, `Optimization.lqrBellmanGap_nonneg_of_dare`,
  `Optimization.lqrBellmanGap_eq_zero_iff_of_dare`.
- `Optimization.kalmanInnovStateCov`, `Optimization.kalmanInnovStateCov_def`,
  `Optimization.kalmanInnovStateCov_apply`, `Optimization.isSymm_kalmanInnovStateCov`,
  `Optimization.posSemidef_kalmanInnovStateCov`,
  `Optimization.kalmanInnovStateCov_add_kalmanCovUpdate`,
  `Optimization.kalmanInnovationCov_one_zero`, `Optimization.kalmanGain_one_zero`,
  `Optimization.kalmanCovUpdate_one_zero`, `Optimization.kalmanInnovStateCov_one_zero`,
  `Optimization.kalmanCovStep_one_zero`, `Optimization.isStabilizingKalmanDARE_one_zero`.
- `Optimization.exists_lqrBellmanGap_pos_and_zero_fin_two`,
  `Optimization.exists_kalmanInnovStateCov_add_kalmanCovUpdate_fin_two`.
-/

public section

open scoped Matrix

namespace Optimization

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_mul_mul_transpose {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

end PrivateHelpers

/-! ### Section 1: LQR Bellman suboptimality gap -/

section LqrBellmanGap

variable {nx nu : Type*} [Fintype nx] [Fintype nu]

/-- **One-step LQR Bellman suboptimality gap** for `(A, B, Q, R, P)`:
$x^\top Q x + u^\top R u + (A x + B u)^\top P (A x + B u) - x^\top P x$. -/
def lqrBellmanGap (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ) (x : nx → ℝ) (u : nu → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
    (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x)

/-- Unapplied definitional characterization of `lqrBellmanGap`. -/
theorem lqrBellmanGap_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ) :
    lqrBellmanGap A B Q R P = fun x u ↦
      x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) := by
  funext x u; rw [lqrBellmanGap]

/-- Evaluation formula for `lqrBellmanGap`. -/
@[simp, grind =]
lemma lqrBellmanGap_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nu nu ℝ) (P : Matrix nx nx ℝ) (x : nx → ℝ) (u : nu → ℝ) :
    lqrBellmanGap A B Q R P x u =
      x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) := by
  rw [lqrBellmanGap_def]

variable [DecidableEq nu]

/-- Along a positive semidefinite DARE solution `P` (`R.PosDef`), `lqrBellmanGap` equals the
quadratic form in `u + Matrix.lqrGain A B R P *ᵥ x` weighted by `Matrix.lqrControlHessian`. -/
theorem lqrBellmanGap_eq_quad_of_dare (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (x : nx → ℝ) (u : nu → ℝ) :
    lqrBellmanGap A B Q R P x u =
      (u + Matrix.lqrGain A B R P *ᵥ x) ⬝ᵥ
        (Matrix.lqrControlHessian B R P *ᵥ (u + Matrix.lqrGain A B R P *ᵥ x)) := by
  rw [lqrBellmanGap_apply, Matrix.lqr_step_completion_of_squares A B Q hR hP x u, hdare,
    add_sub_cancel_left]

/-- Signed-feedback form of `lqrBellmanGap_eq_quad_of_dare` using
`K = -(Matrix.lqrGain A B R P)`. -/
theorem lqrBellmanGap_eq_quad_of_negGain (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (x : nx → ℝ) (u : nu → ℝ) :
    let K := -(Matrix.lqrGain A B R P)
    lqrBellmanGap A B Q R P x u =
      (u - K *ᵥ x) ⬝ᵥ (Matrix.lqrControlHessian B R P *ᵥ (u - K *ᵥ x)) := by
  dsimp only
  rw [Matrix.neg_mulVec, sub_neg_eq_add]
  exact lqrBellmanGap_eq_quad_of_dare A B Q hR hP hdare x u

/-- Nonnegativity of `lqrBellmanGap` along a positive semidefinite DARE solution (`R.PosDef`). -/
theorem lqrBellmanGap_nonneg_of_dare (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (x : nx → ℝ) (u : nu → ℝ) :
    0 ≤ lqrBellmanGap A B Q R P x u := by
  rw [lqrBellmanGap_eq_quad_of_dare A B Q hR hP hdare x u]
  exact posSemidef_quad_nonneg (Matrix.posDef_lqrControlHessian B hR hP).posSemidef _

/-- Zero characterization of `lqrBellmanGap` along a positive semidefinite DARE solution. -/
theorem lqrBellmanGap_eq_zero_iff_of_dare (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ} {P : Matrix nx nx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (x : nx → ℝ) (u : nu → ℝ) :
    lqrBellmanGap A B Q R P x u = 0 ↔ u = -(Matrix.lqrGain A B R P *ᵥ x) := by
  rw [lqrBellmanGap_eq_quad_of_dare A B Q hR hP hdare x u,
    posDef_quad_eq_zero_iff (Matrix.posDef_lqrControlHessian B hR hP), add_eq_zero_iff_eq_neg]

end LqrBellmanGap

/-! ### Section 2: Stationary Kalman filter covariances and state-feedback specialization -/

section KalmanCovIdentities

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

/-- **Kalman innovation state covariance**
$\Sigma_\nu = F (C S C^\top + \Sigma_v) F^\top$, where $F = \mathrm{kalmanGain}\ C\ S\ \Sigma_v$. -/
noncomputable def kalmanInnovStateCov (C : Matrix ny nx ℝ) (SigmaV : Matrix ny ny ℝ)
    (S : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Matrix.kalmanGain C S SigmaV * Matrix.kalmanInnovationCov C S SigmaV *
    (Matrix.kalmanGain C S SigmaV)ᵀ

/-- Definitional formula for `kalmanInnovStateCov`. -/
theorem kalmanInnovStateCov_def (C : Matrix ny nx ℝ) (SigmaV : Matrix ny ny ℝ)
    (S : Matrix nx nx ℝ) :
    kalmanInnovStateCov C SigmaV S =
      Matrix.kalmanGain C S SigmaV * Matrix.kalmanInnovationCov C S SigmaV *
        (Matrix.kalmanGain C S SigmaV)ᵀ := by
  rw [kalmanInnovStateCov]

/-- Entrywise evaluation of `kalmanInnovStateCov`. -/
@[simp, grind =]
lemma kalmanInnovStateCov_apply (C : Matrix ny nx ℝ) (SigmaV : Matrix ny ny ℝ)
    (S : Matrix nx nx ℝ) (i j : nx) :
    kalmanInnovStateCov C SigmaV S i j =
      (Matrix.kalmanGain C S SigmaV * Matrix.kalmanInnovationCov C S SigmaV *
        (Matrix.kalmanGain C S SigmaV)ᵀ) i j := by
  rw [kalmanInnovStateCov_def]

/-- Symmetry of `kalmanInnovStateCov C SigmaV S` when `S` and `SigmaV` are symmetric. -/
theorem isSymm_kalmanInnovStateCov (C : Matrix ny nx ℝ) {SigmaV : Matrix ny ny ℝ}
    {S : Matrix nx nx ℝ} (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm) :
    (kalmanInnovStateCov C SigmaV S).IsSymm := by
  rw [kalmanInnovStateCov_def]
  exact isSymm_mul_mul_transpose _ (Matrix.isSymm_kalmanInnovationCov C hS hSigmaV)

/-- Positive semidefiniteness of `kalmanInnovStateCov C SigmaV S` when `S ≥ 0` and
`SigmaV ≥ 0`. -/
theorem posSemidef_kalmanInnovStateCov (C : Matrix ny nx ℝ) {SigmaV : Matrix ny ny ℝ}
    {S : Matrix nx nx ℝ} (hS : S.PosSemidef) (hSigmaV : SigmaV.PosSemidef) :
    (kalmanInnovStateCov C SigmaV S).PosSemidef := by
  rw [kalmanInnovStateCov_def]
  exact posSemidef_mul_mul_transpose _ ((posSemidef_mul_mul_transpose C hS).add hSigmaV)

/-- **Orthogonal prior-covariance decomposition**:
`kalmanInnovStateCov C SigmaV S + Matrix.kalmanCovUpdate C S SigmaV = S`. -/
theorem kalmanInnovStateCov_add_kalmanCovUpdate [DecidableEq nx] (C : Matrix ny nx ℝ)
    {SigmaV : Matrix ny ny ℝ} {S : Matrix nx nx ℝ} (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV)) :
    kalmanInnovStateCov C SigmaV S + Matrix.kalmanCovUpdate C S SigmaV = S := by
  set F := Matrix.kalmanGain C S SigmaV
  set M := Matrix.kalmanInnovationCov C S SigmaV
  have hFM : F * M = S * Cᵀ := Matrix.kalmanGain_mul_kalmanInnovationCov C hunit
  have hMinv : M⁻¹.IsSymm := (Matrix.isSymm_kalmanInnovationCov C hS hSigmaV).inv
  have hFT : Fᵀ = M⁻¹ * C * S := by
    rw [show F = S * Cᵀ * M⁻¹ from Matrix.kalmanGain_def C S SigmaV,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
      hMinv.eq, Matrix.mul_assoc]
  have hFMFT : kalmanInnovStateCov C SigmaV S = F * C * S := by
    rw [kalmanInnovStateCov_def]
    change F * M * Fᵀ = F * C * S
    rw [hFM, hFT]
    calc S * Cᵀ * (M⁻¹ * C * S)
        = (S * Cᵀ * M⁻¹) * C * S := by simp only [Matrix.mul_assoc]
      _ = F * C * S := by rw [← Matrix.kalmanGain_def C S SigmaV]
  have hupd : Matrix.kalmanCovUpdate C S SigmaV = S - F * C * S := by
    rw [Matrix.kalmanCovUpdate_def, Matrix.sub_mul, Matrix.one_mul]
  rw [hFMFT, hupd, add_sub_cancel]

end KalmanCovIdentities

section StateFeedbackSpecialization

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- State-feedback specialization of `Matrix.kalmanInnovationCov`:
`Matrix.kalmanInnovationCov 1 SigmaW 0 = SigmaW`. -/
theorem kalmanInnovationCov_one_zero (SigmaW : Matrix nx nx ℝ) :
    Matrix.kalmanInnovationCov (1 : Matrix nx nx ℝ) SigmaW 0 = SigmaW := by
  rw [Matrix.kalmanInnovationCov_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    add_zero]

/-- State-feedback specialization of `Matrix.kalmanGain` (`SigmaW.PosDef`):
`Matrix.kalmanGain 1 SigmaW 0 = 1`. -/
theorem kalmanGain_one_zero {SigmaW : Matrix nx nx ℝ} (hSigmaW : SigmaW.PosDef) :
    Matrix.kalmanGain (1 : Matrix nx nx ℝ) SigmaW 0 = 1 := by
  rw [Matrix.kalmanGain_def, Matrix.transpose_one, Matrix.mul_one, kalmanInnovationCov_one_zero,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSigmaW.isUnit)]

/-- State-feedback specialization of `Matrix.kalmanCovUpdate` (`SigmaW.PosDef`):
`Matrix.kalmanCovUpdate 1 SigmaW 0 = 0`. -/
theorem kalmanCovUpdate_one_zero {SigmaW : Matrix nx nx ℝ} (hSigmaW : SigmaW.PosDef) :
    Matrix.kalmanCovUpdate (1 : Matrix nx nx ℝ) SigmaW 0 = 0 := by
  rw [Matrix.kalmanCovUpdate_def, kalmanGain_one_zero hSigmaW, Matrix.one_mul, sub_self,
    Matrix.zero_mul]

/-- State-feedback specialization of `kalmanInnovStateCov` (`SigmaW.PosDef`):
`kalmanInnovStateCov 1 0 SigmaW = SigmaW`. -/
theorem kalmanInnovStateCov_one_zero {SigmaW : Matrix nx nx ℝ} (hSigmaW : SigmaW.PosDef) :
    kalmanInnovStateCov (1 : Matrix nx nx ℝ) 0 SigmaW = SigmaW := by
  rw [kalmanInnovStateCov_def, kalmanGain_one_zero hSigmaW, kalmanInnovationCov_one_zero,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- State-feedback specialization of `Matrix.kalmanCovStep` (`SigmaW.PosDef`):
`Matrix.kalmanCovStep A 1 SigmaW 0 SigmaW = SigmaW`. -/
theorem kalmanCovStep_one_zero (A : Matrix nx nx ℝ) {SigmaW : Matrix nx nx ℝ}
    (hSigmaW : SigmaW.PosDef) :
    Matrix.kalmanCovStep A (1 : Matrix nx nx ℝ) SigmaW 0 SigmaW = SigmaW := by
  rw [Matrix.kalmanCovStep_def, kalmanCovUpdate_one_zero hSigmaW, Matrix.mul_zero,
    Matrix.zero_mul, zero_add]

/-- State-feedback specialization of `Matrix.IsStabilizingKalmanDARE` (`SigmaW.PosDef`):
`SigmaW` is the unique stabilizing Kalman DARE fixed point for `(A, 1, SigmaW, 0)`. -/
theorem isStabilizingKalmanDARE_one_zero (A : Matrix nx nx ℝ) {SigmaW : Matrix nx nx ℝ}
    (hSigmaW : SigmaW.PosDef) :
    Matrix.IsStabilizingKalmanDARE A (1 : Matrix nx nx ℝ) SigmaW 0 SigmaW := by
  rw [Matrix.isStabilizingKalmanDARE_iff]
  refine ⟨hSigmaW.posSemidef, kalmanCovStep_one_zero A hSigmaW, ?_⟩
  rw [kalmanGain_one_zero hSigmaW, Matrix.mul_one, Matrix.mul_one, sub_self]
  exact Matrix.isSchurStable_zero

end StateFeedbackSpecialization

/-! ### Section 3: Two-dimensional `Fin 2` witnesses -/

section FinTwoWitnesses

/-- **Positive, zero, and negative witnesses for `lqrBellmanGap` on `Fin 2`**:
on a nontrivial DARE solution `(A, B, Q, R, P) = (1, 1, 1, 2•1, 2•1)`, the optimal feedback
action has zero Bellman gap while zero control has strictly positive gap; dropping the DARE
condition allows strictly negative Bellman gap. -/
theorem exists_lqrBellmanGap_pos_and_zero_fin_two :
    (∃ (A B Q R P : Matrix (Fin 2) (Fin 2) ℝ) (x uZero uPos : Fin 2 → ℝ),
      R.PosDef ∧ P.PosSemidef ∧ Matrix.riccatiStep A B Q R P = P ∧
        lqrBellmanGap A B Q R P x uZero = 0 ∧ 0 < lqrBellmanGap A B Q R P x uPos) ∧
    (∃ (A B Q R P : Matrix (Fin 2) (Fin 2) ℝ) (x u : Fin 2 → ℝ),
      R.PosDef ∧ P.PosSemidef ∧ lqrBellmanGap A B Q R P x u < 0) := by
  refine ⟨?_, ?_⟩
  · have h2 : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨1, 1, 1, (2 : ℝ) • 1, (2 : ℝ) • 1, fun _ ↦ 1, fun _ ↦ -(1 / 2 : ℝ), 0,
        ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
    · rw [h2]; exact (Matrix.PosDef.diagonal fun _ ↦ by norm_num).posSemidef
    · have hSinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1ᵀ * ((2 : ℝ) • 1) * 1)⁻¹ =
          Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, hSinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    · norm_num [lqrBellmanGap_apply, dotProduct, Matrix.mulVec]
    · norm_num [lqrBellmanGap_apply, dotProduct, Matrix.mulVec]
  · refine ⟨0, 1, 0, 1, 1, fun _ ↦ 1, 0, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef, ?_⟩
    norm_num [lqrBellmanGap_apply, dotProduct, Matrix.mulVec]

/-- **Positive and negative witnesses for `kalmanInnovStateCov_add_kalmanCovUpdate` on `Fin 2`**:
a non-diagonal positive-definite `S` satisfies `kalmanInnovStateCov C SigmaV S +
Matrix.kalmanCovUpdate C S SigmaV = S`, whereas dropping symmetry of `SigmaV` breaks the identity
even when `kalmanInnovationCov` is invertible. -/
theorem exists_kalmanInnovStateCov_add_kalmanCovUpdate_fin_two :
    (∃ (C SigmaV S : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧ SigmaV.PosDef ∧ S ≠ Matrix.diagonal (fun i ↦ S i i) ∧
        kalmanInnovStateCov C SigmaV S + Matrix.kalmanCovUpdate C S SigmaV = S) ∧
    (∃ (C SigmaV S : Matrix (Fin 2) (Fin 2) ℝ),
      S.IsSymm ∧ IsUnit (Matrix.kalmanInnovationCov C S SigmaV) ∧
        kalmanInnovStateCov C SigmaV S + Matrix.kalmanCovUpdate C S SigmaV ≠ S) := by
  refine ⟨?_, ?_⟩
  · let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    have hSsymm : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hS : S.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr hSsymm, fun x hx ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, Matrix.of_apply]
      norm_num
      have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hle
        push Not at hle
        have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        apply hx; ext i; fin_cases i <;> simp [hx0, hx1]
      nlinarith [sq_nonneg (x 0 + x 1)]
    refine ⟨1, 1, S, hS, Matrix.PosDef.one, ?_, ?_⟩
    · intro hdiag
      have h01 := congrFun (congrFun hdiag 0) 1
      simp [S] at h01
    · exact kalmanInnovStateCov_add_kalmanCovUpdate 1 hSsymm Matrix.isSymm_one
        (Matrix.posDef_kalmanInnovationCov 1 hS.posSemidef Matrix.PosDef.one).isUnit
  · let SigmaV : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    have hMunit : IsUnit (Matrix.kalmanInnovationCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 SigmaV) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (Matrix.kalmanInnovationCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 SigmaV).det =
          4 := by
        rw [Matrix.det_fin_two]; simp [SigmaV]; norm_num
      rw [hdet]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    refine ⟨1, SigmaV, 1, Matrix.isSymm_one, hMunit, ?_⟩
    intro hEq
    have hM : Matrix.kalmanInnovationCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 SigmaV =
        Matrix.of fun i j ↦ if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [SigmaV] <;> norm_num
    have hMinv : (Matrix.kalmanInnovationCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 SigmaV)⁻¹ =
        Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else if i = 0 ∧ j = 1 then -(1 / 4 : ℝ)
          else 0 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hM]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have h01 := congrFun (congrFun hEq 0) 1
    simp only [Matrix.add_apply, kalmanInnovStateCov_apply, Matrix.kalmanCovUpdate_apply,
      Matrix.kalmanGain_def, hMinv, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, SigmaV] at h01
    norm_num at h01

end FinTwoWitnesses

end Optimization
