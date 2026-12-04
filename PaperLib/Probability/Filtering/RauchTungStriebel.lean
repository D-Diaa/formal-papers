module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.Kernel.DensityFilter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Affine Kalman Filtering, Rauch–Tung–Striebel Smoothing, and Variational Optimality

Finite-horizon affine-Gaussian state-space filtering and smoothing on canonical `EuclideanSpace`
and `Matrix` carriers:

1. **Forward Affine Kalman Filter (`affineKalmanFilterForward`)**: two-stage prediction and
   measurement update over `Fin (n + 1)` time steps, with strict positive definiteness of all
   predicted and updated error covariances (`posDef_affineKalmanFilterForward_pPred`,
   `posDef_affineKalmanFilterForward_pUpd`).
2. **Backward Rauch–Tung–Striebel (RTS) Smoother (`rtsSmootherGain`, `rtsSmootherBackward`,
   `rtsSmoother`)**: backward smoother recursion, Joseph-like positive semidefiniteness
   decomposition, and strict positive definiteness of smoothed error covariances
   (`posDef_rtsSmoother_pSmooth`).
3. **Variational Optimality (`linearGaussianTrajNegLogPost`, `rtsSmoother_eq_unique_minimizer`)**:
   exact Bellman–Riccati completion-of-squares decomposition of the trajectory negative
   log-posterior showing that `rtsSmoother` produces the unique global MAP trajectory minimizer.
4. **Sequential vs. Stacked Measurement Update (`sequential_kalman_update_eq_stacked`)**:
   information-form mean update identity and exact equivalence between sequential Kalman updates
   for `(H₁, R₁, y₁)` followed by `(H₂, R₂, y₂)` and the single stacked update for
   `Sum.elim H₁ H₂` with block-diagonal covariance `Matrix.fromBlocks R₁ 0 0 R₂`.
5. **Non-Degenerate `Fin 2` Positive and Negative Sharpness Benchmarks**.

## Main declarations

- `ProbabilityTheory.affineKalmanFilterForward`,
  `ProbabilityTheory.posDef_affineKalmanFilterForward_pPred`,
  `ProbabilityTheory.posDef_affineKalmanFilterForward_pUpd`.
- `ProbabilityTheory.rtsSmootherGain`, `ProbabilityTheory.rtsSmootherBackward`,
  `ProbabilityTheory.rtsSmoother`, `ProbabilityTheory.rtsSmootherBackward_snd_eq_joseph`,
  `ProbabilityTheory.posDef_rtsSmootherBackward_pSmooth`,
  `ProbabilityTheory.posDef_rtsSmoother_pSmooth`.
- `ProbabilityTheory.linearGaussianTrajNegLogPost`, `ProbabilityTheory.linearGaussianMargNegLogLik`,
  `ProbabilityTheory.linearGaussianTrajNegLogPost_eq_const_add_sum_sq`,
  `ProbabilityTheory.linearGaussianTrajNegLogPost_rtsSmoother_eq_margNegLogLik`,
  `ProbabilityTheory.linearGaussianTrajNegLogPost_rtsSmoother_le`,
  `ProbabilityTheory.linearGaussianTrajNegLogPost_rtsSmoother_lt`,
  `ProbabilityTheory.rtsSmoother_eq_unique_minimizer`,
  `ProbabilityTheory.existsUnique_minimizer_linearGaussianTrajNegLogPost`.
- `ProbabilityTheory.inv_kalmanMeasUpdateCov_toEuclideanLin_kalmanUpdatedMean`,
  `ProbabilityTheory.sequential_kalman_update_eq_stacked`.
- `ProbabilityTheory.exists_rts_smoother_variational_fin_two`,
  `ProbabilityTheory.exists_not_posDef_rtsSmoother_fin_two`.
-/

public section

open Matrix PaperLib.ProbabilityTheory
open scoped InnerProductSpace

namespace ProbabilityTheory

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix γ β ℝ) (B : Matrix β α ℝ)
    (v : EuclideanSpace ℝ α) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hne
  have hv_lp : v.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hpos := hM.dotProduct_mulVec_pos hv_lp
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm] at hv
  simp only [star_trivial] at hpos
  linarith

/-! ### 1. Forward Affine Kalman Filter -/

section ForwardAffineFilter

variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]

/-- Forward finite-horizon affine Kalman filter over `Fin (n + 1)` time steps, returning
`(xPred, PPred, xUpd, PUpd)`. -/
noncomputable def affineKalmanFilterForward {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy) :
    (Fin (n + 1) → EuclideanSpace ℝ ιx) × (Fin (n + 1) → Matrix ιx ιx ℝ) ×
      (Fin (n + 1) → EuclideanSpace ℝ ιx) × (Fin (n + 1) → Matrix ιx ιx ℝ) :=
  let pair : Fin (n + 1) → EuclideanSpace ℝ ιx × Matrix ιx ιx ℝ :=
    Fin.induction (m₀, P₀) fun k prev ↦
      let xUpd := kalmanUpdatedMean (H k.castSucc) (R k.castSucc) prev.2 prev.1
        (y k.castSucc - c k.castSucc)
      let PUpd := kalmanMeasUpdateCov (H k.castSucc) (R k.castSucc) prev.2
      ((F k).toEuclideanLin xUpd + b k, kalmanTimeUpdateCov (F k) 1 (Q k) PUpd)
  let xPred : Fin (n + 1) → EuclideanSpace ℝ ιx := fun k ↦ (pair k).1
  let PPred : Fin (n + 1) → Matrix ιx ιx ℝ := fun k ↦ (pair k).2
  let xUpd : Fin (n + 1) → EuclideanSpace ℝ ιx := fun k ↦
    kalmanUpdatedMean (H k) (R k) (PPred k) (xPred k) (y k - c k)
  let PUpd : Fin (n + 1) → Matrix ιx ιx ℝ := fun k ↦
    kalmanMeasUpdateCov (H k) (R k) (PPred k)
  (xPred, PPred, xUpd, PUpd)

section ForwardFilterAPI

variable {n : ℕ} (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
  (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
  (Q : Fin n → Matrix ιx ιx ℝ)
  (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
  (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy)

/-- Definitional unfolding of `affineKalmanFilterForward`. -/
lemma affineKalmanFilterForward_def :
    affineKalmanFilterForward m₀ P₀ F b Q H c R y =
      let pair : Fin (n + 1) → EuclideanSpace ℝ ιx × Matrix ιx ιx ℝ :=
        Fin.induction (m₀, P₀) fun k prev ↦
          let xUpd := kalmanUpdatedMean (H k.castSucc) (R k.castSucc) prev.2 prev.1
            (y k.castSucc - c k.castSucc)
          let PUpd := kalmanMeasUpdateCov (H k.castSucc) (R k.castSucc) prev.2
          ((F k).toEuclideanLin xUpd + b k, kalmanTimeUpdateCov (F k) 1 (Q k) PUpd)
      (fun k ↦ (pair k).1, fun k ↦ (pair k).2,
        fun k ↦ kalmanUpdatedMean (H k) (R k) (pair k).2 (pair k).1 (y k - c k),
        fun k ↦ kalmanMeasUpdateCov (H k) (R k) (pair k).2) := by
  rfl

/-- Initial predicted mean of `affineKalmanFilterForward` equals `m₀`. -/
@[simp, grind =]
lemma affineKalmanFilterForward_xPred_zero :
    (affineKalmanFilterForward m₀ P₀ F b Q H c R y).1 0 = m₀ := by
  simp [affineKalmanFilterForward_def, Fin.induction_zero]

/-- Initial predicted covariance of `affineKalmanFilterForward` equals `P₀`. -/
@[simp, grind =]
lemma affineKalmanFilterForward_pPred_zero :
    (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 0 = P₀ := by
  simp [affineKalmanFilterForward_def, Fin.induction_zero]

/-- Measurement-updated mean at step `k` of `affineKalmanFilterForward`. -/
@[simp, grind =]
lemma affineKalmanFilterForward_xUpd (k : Fin (n + 1)) :
    (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 k =
      kalmanUpdatedMean (H k) (R k)
        ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k)
        ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).1 k)
        (y k - c k) := by
  rfl

/-- Measurement-updated covariance at step `k` of `affineKalmanFilterForward`. -/
@[simp, grind =]
lemma affineKalmanFilterForward_pUpd (k : Fin (n + 1)) :
    (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2 k =
      kalmanMeasUpdateCov (H k) (R k)
        ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k) := by
  rfl

/-- Time-predicted mean at step `k.succ` of `affineKalmanFilterForward`. -/
@[simp, grind =]
lemma affineKalmanFilterForward_xPred_succ (k : Fin n) :
    (affineKalmanFilterForward m₀ P₀ F b Q H c R y).1 k.succ =
      (F k).toEuclideanLin
        ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 k.castSucc) + b k := by
  simp [affineKalmanFilterForward_def, Fin.induction_succ]

/-- Time-predicted covariance at step `k.succ` of `affineKalmanFilterForward`. -/
@[simp, grind =]
lemma affineKalmanFilterForward_pPred_succ (k : Fin n) :
    (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k.succ =
      kalmanTimeUpdateCov (F k) 1 (Q k)
        ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2 k.castSucc) := by
  simp [affineKalmanFilterForward_def, Fin.induction_succ]

end ForwardFilterAPI

/-- Under positive-definite prior, process, and measurement covariances, every predicted error
covariance produced by `affineKalmanFilterForward` is symmetric positive definite. -/
theorem posDef_affineKalmanFilterForward_pPred {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    (k : Fin (n + 1)) :
    ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k).PosDef := by
  induction k using Fin.induction with
  | zero =>
    rw [affineKalmanFilterForward_pPred_zero]
    exact hP₀
  | succ k ih =>
    rw [affineKalmanFilterForward_pPred_succ, kalmanTimeUpdateCov_def,
      affineKalmanFilterForward_pUpd, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hUpd : (kalmanMeasUpdateCov (H k.castSucc) (R k.castSucc)
        ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k.castSucc)).PosDef :=
      posDef_kalmanMeasUpdateCov_of_posDef (H k.castSucc) ih (hR k.castSucc)
    have hFPF :
        (F k * kalmanMeasUpdateCov (H k.castSucc) (R k.castSucc)
          ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k.castSucc) *
          (F k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hUpd.posSemidef.mul_mul_conjTranspose_same (F k)
    exact (hQ k).posSemidef_add hFPF

/-- Under positive-definite prior, process, and measurement covariances, every measurement-updated
error covariance produced by `affineKalmanFilterForward` is symmetric positive definite. -/
theorem posDef_affineKalmanFilterForward_pUpd {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    (k : Fin (n + 1)) :
    ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2 k).PosDef := by
  rw [affineKalmanFilterForward_pUpd]
  exact posDef_kalmanMeasUpdateCov_of_posDef (H k)
    (posDef_affineKalmanFilterForward_pPred m₀ F b H c y hP₀ hQ hR k) (hR k)

end ForwardAffineFilter

/-! ### 2. Backward Rauch–Tung–Striebel Smoother -/

section RTSSmoother

variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]

/-- Rauch–Tung–Striebel (RTS) smoothing gain at transition step `k : Fin n`:
$G_k = P_{k|k} F_k^\top P_{k+1|k}^{-1}$. -/
noncomputable def rtsSmootherGain {n : ℕ} (F : Fin n → Matrix ιx ιx ℝ)
    (PUpd PPred : Fin (n + 1) → Matrix ιx ιx ℝ) (k : Fin n) : Matrix ιx ιx ℝ :=
  PUpd k.castSucc * (F k)ᵀ * (PPred k.succ)⁻¹

/-- Definitional unfolding of `rtsSmootherGain`. -/
lemma rtsSmootherGain_def {n : ℕ} (F : Fin n → Matrix ιx ιx ℝ)
    (PUpd PPred : Fin (n + 1) → Matrix ιx ιx ℝ) :
    rtsSmootherGain F PUpd PPred = fun k ↦ PUpd k.castSucc * (F k)ᵀ * (PPred k.succ)⁻¹ := by
  rfl

/-- Pointwise evaluation of `rtsSmootherGain`. -/
@[simp, grind =]
lemma rtsSmootherGain_apply {n : ℕ} (F : Fin n → Matrix ιx ιx ℝ)
    (PUpd PPred : Fin (n + 1) → Matrix ιx ιx ℝ) (k : Fin n) :
    rtsSmootherGain F PUpd PPred k = PUpd k.castSucc * (F k)ᵀ * (PPred k.succ)⁻¹ := by
  rfl

/-- Backward Rauch–Tung–Striebel smoother recursion over `Fin (n + 1)`, returning
`(xSmooth, PSmooth)` from forward predicted and filtered estimates `(xPred, PPred, xUpd, PUpd)`. -/
noncomputable def rtsSmootherBackward {n : ℕ}
    (F : Fin n → Matrix ιx ιx ℝ)
    (xPred : Fin (n + 1) → EuclideanSpace ℝ ιx)
    (PPred : Fin (n + 1) → Matrix ιx ιx ℝ)
    (xUpd : Fin (n + 1) → EuclideanSpace ℝ ιx)
    (PUpd : Fin (n + 1) → Matrix ιx ιx ℝ) :
    (Fin (n + 1) → EuclideanSpace ℝ ιx) × (Fin (n + 1) → Matrix ιx ιx ℝ) :=
  let pair : Fin (n + 1) → EuclideanSpace ℝ ιx × Matrix ιx ιx ℝ :=
    Fin.reverseInduction (xUpd (Fin.last n), PUpd (Fin.last n)) fun k next ↦
      let G := rtsSmootherGain F PUpd PPred k
      (xUpd k.castSucc + G.toEuclideanLin (next.1 - xPred k.succ),
       PUpd k.castSucc + G * (next.2 - PPred k.succ) * Gᵀ)
  (fun k ↦ (pair k).1, fun k ↦ (pair k).2)

section RTSBackwardAPI

variable {n : ℕ} (F : Fin n → Matrix ιx ιx ℝ)
  (xPred : Fin (n + 1) → EuclideanSpace ℝ ιx) (PPred : Fin (n + 1) → Matrix ιx ιx ℝ)
  (xUpd : Fin (n + 1) → EuclideanSpace ℝ ιx) (PUpd : Fin (n + 1) → Matrix ιx ιx ℝ)

/-- Definitional unfolding of `rtsSmootherBackward`. -/
lemma rtsSmootherBackward_def :
    rtsSmootherBackward F xPred PPred xUpd PUpd =
      let pair : Fin (n + 1) → EuclideanSpace ℝ ιx × Matrix ιx ιx ℝ :=
        Fin.reverseInduction (xUpd (Fin.last n), PUpd (Fin.last n)) fun k next ↦
          let G := rtsSmootherGain F PUpd PPred k
          (xUpd k.castSucc + G.toEuclideanLin (next.1 - xPred k.succ),
           PUpd k.castSucc + G * (next.2 - PPred k.succ) * Gᵀ)
      (fun k ↦ (pair k).1, fun k ↦ (pair k).2) := by
  rfl

/-- Terminal smoothed mean of `rtsSmootherBackward` at `Fin.last n`. -/
@[simp, grind =]
lemma rtsSmootherBackward_fst_last :
    (rtsSmootherBackward F xPred PPred xUpd PUpd).1 (Fin.last n) = xUpd (Fin.last n) := by
  simp [rtsSmootherBackward_def, Fin.reverseInduction_last]

/-- Terminal smoothed covariance of `rtsSmootherBackward` at `Fin.last n`. -/
@[simp, grind =]
lemma rtsSmootherBackward_snd_last :
    (rtsSmootherBackward F xPred PPred xUpd PUpd).2 (Fin.last n) = PUpd (Fin.last n) := by
  simp [rtsSmootherBackward_def, Fin.reverseInduction_last]

/-- Backward recursion for the smoothed mean at `k.castSucc`. -/
@[simp, grind =]
lemma rtsSmootherBackward_fst_castSucc (k : Fin n) :
    (rtsSmootherBackward F xPred PPred xUpd PUpd).1 k.castSucc =
      xUpd k.castSucc + (rtsSmootherGain F PUpd PPred k).toEuclideanLin
        ((rtsSmootherBackward F xPred PPred xUpd PUpd).1 k.succ - xPred k.succ) := by
  simp [rtsSmootherBackward_def, Fin.reverseInduction_castSucc]

/-- Backward recursion for the smoothed covariance at `k.castSucc`. -/
@[simp, grind =]
lemma rtsSmootherBackward_snd_castSucc (k : Fin n) :
    (rtsSmootherBackward F xPred PPred xUpd PUpd).2 k.castSucc =
      PUpd k.castSucc + rtsSmootherGain F PUpd PPred k *
        ((rtsSmootherBackward F xPred PPred xUpd PUpd).2 k.succ - PPred k.succ) *
        (rtsSmootherGain F PUpd PPred k)ᵀ := by
  simp [rtsSmootherBackward_def, Fin.reverseInduction_castSucc]

end RTSBackwardAPI

/-- Combined forward Kalman filter and backward Rauch–Tung–Striebel smoother, returning
`(xSmooth, PSmooth)`. -/
noncomputable def rtsSmoother {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy) :
    (Fin (n + 1) → EuclideanSpace ℝ ιx) × (Fin (n + 1) → Matrix ιx ιx ℝ) :=
  let fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
  rtsSmootherBackward F fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2

/-- Definitional unfolding of `rtsSmoother`. -/
lemma rtsSmoother_def {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy) :
    rtsSmoother m₀ P₀ F b Q H c R y =
      let fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
      rtsSmootherBackward F fwd.1 fwd.2.1 fwd.2.2.1 fwd.2.2.2 := by
  rfl

private lemma rtsSmootherGain_eq_kalmanFilterGain {n : ℕ}
    (F : Fin n → Matrix ιx ιx ℝ) (Q : Fin n → Matrix ιx ιx ℝ)
    (PUpd PPred : Fin (n + 1) → Matrix ιx ιx ℝ)
    (hPPred : ∀ k : Fin n, PPred k.succ = kalmanTimeUpdateCov (F k) 1 (Q k) (PUpd k.castSucc))
    (k : Fin n) :
    rtsSmootherGain F PUpd PPred k = kalmanFilterGain (F k) (Q k) (PUpd k.castSucc) := by
  rw [rtsSmootherGain_apply, hPPred k, kalmanTimeUpdateCov_def, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one, kalmanFilterGain_def]

/-- Joseph-like stabilized decomposition for the backward RTS smoother covariance:
$P_{k|n} = (I - G_k F_k) P_{k|k} (I - G_k F_k)^\top + G_k Q_k G_k^\top + G_k P_{k+1|n} G_k^\top$.
-/
theorem rtsSmootherBackward_snd_eq_joseph {n : ℕ}
    (F : Fin n → Matrix ιx ιx ℝ) (Q : Fin n → Matrix ιx ιx ℝ)
    (xPred : Fin (n + 1) → EuclideanSpace ℝ ιx) (PPred : Fin (n + 1) → Matrix ιx ιx ℝ)
    (xUpd : Fin (n + 1) → EuclideanSpace ℝ ιx) (PUpd : Fin (n + 1) → Matrix ιx ιx ℝ)
    (hQ : ∀ k, (Q k).PosDef) (hPUpd : ∀ k, (PUpd k).PosDef)
    (hPPred : ∀ k : Fin n, PPred k.succ = kalmanTimeUpdateCov (F k) 1 (Q k) (PUpd k.castSucc))
    (k : Fin n) :
    let G := rtsSmootherGain F PUpd PPred k
    (rtsSmootherBackward F xPred PPred xUpd PUpd).2 k.castSucc =
      (1 - G * F k) * PUpd k.castSucc * (1 - G * F k)ᵀ + G * Q k * Gᵀ +
        G * (rtsSmootherBackward F xPred PPred xUpd PUpd).2 k.succ * Gᵀ := by
  set G := rtsSmootherGain F PUpd PPred k
  set PS_next := (rtsSmootherBackward F xPred PPred xUpd PUpd).2 k.succ
  have hG : G = kalmanFilterGain (F k) (Q k) (PUpd k.castSucc) :=
    rtsSmootherGain_eq_kalmanFilterGain F Q PUpd PPred hPPred k
  have hInnov : kalmanInnovCov (F k) (Q k) (PUpd k.castSucc) = PPred k.succ := by
    rw [kalmanInnovCov_def, hPPred k, kalmanTimeUpdateCov_def, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  have hMeasUpd : PUpd k.castSucc - G * PPred k.succ * Gᵀ =
      kalmanMeasUpdateCov (F k) (Q k) (PUpd k.castSucc) := by
    rw [kalmanMeasUpdateCov_eq_sub_quad (F k) (hPUpd k.castSucc).posSemidef (hQ k), hG, hInnov]
  have hJoseph := kalmanMeasUpdateCov_eq_joseph (F k) (hPUpd k.castSucc).posSemidef (hQ k)
  rw [← hG] at hJoseph
  rw [rtsSmootherBackward_snd_castSucc]
  change PUpd k.castSucc + G * (PS_next - PPred k.succ) * Gᵀ =
    (1 - G * F k) * PUpd k.castSucc * (1 - G * F k)ᵀ + G * Q k * Gᵀ + G * PS_next * Gᵀ
  rw [← hJoseph, ← hMeasUpd]
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Every smoothed covariance produced by `rtsSmootherBackward` is symmetric positive definite when
`Q` and `PUpd` are positive definite and `PPred` satisfies the forward covariance update. -/
theorem posDef_rtsSmootherBackward_pSmooth {n : ℕ}
    (F : Fin n → Matrix ιx ιx ℝ) (Q : Fin n → Matrix ιx ιx ℝ)
    (xPred : Fin (n + 1) → EuclideanSpace ℝ ιx) (PPred : Fin (n + 1) → Matrix ιx ιx ℝ)
    (xUpd : Fin (n + 1) → EuclideanSpace ℝ ιx) (PUpd : Fin (n + 1) → Matrix ιx ιx ℝ)
    (hQ : ∀ k, (Q k).PosDef) (hPUpd : ∀ k, (PUpd k).PosDef)
    (hPPred : ∀ k : Fin n, PPred k.succ = kalmanTimeUpdateCov (F k) 1 (Q k) (PUpd k.castSucc))
    (k : Fin (n + 1)) :
    ((rtsSmootherBackward F xPred PPred xUpd PUpd).2 k).PosDef := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [rtsSmootherBackward_snd_last]
    exact hPUpd (Fin.last n)
  | cast k ih =>
    rw [rtsSmootherBackward_snd_eq_joseph F Q xPred PPred xUpd PUpd hQ hPUpd hPPred k]
    set G := rtsSmootherGain F PUpd PPred k
    have hG : G = kalmanFilterGain (F k) (Q k) (PUpd k.castSucc) :=
      rtsSmootherGain_eq_kalmanFilterGain F Q PUpd PPred hPPred k
    have hJos : (1 - G * F k) * PUpd k.castSucc * (1 - G * F k)ᵀ + G * Q k * Gᵀ =
        kalmanMeasUpdateCov (F k) (Q k) (PUpd k.castSucc) := by
      rw [hG, ← kalmanMeasUpdateCov_eq_joseph (F k) (hPUpd k.castSucc).posSemidef (hQ k)]
    rw [hJos]
    have hMain : (kalmanMeasUpdateCov (F k) (Q k) (PUpd k.castSucc)).PosDef :=
      posDef_kalmanMeasUpdateCov_of_posDef (F k) (hPUpd k.castSucc) (hQ k)
    have hTail : (G * (rtsSmootherBackward F xPred PPred xUpd PUpd).2 k.succ * Gᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ih.posSemidef.mul_mul_conjTranspose_same G
    exact hMain.add_posSemidef hTail

/-- Under positive-definite prior, process, and measurement covariances, every smoothed error
covariance produced by `rtsSmoother` is symmetric positive definite. -/
theorem posDef_rtsSmoother_pSmooth {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    (k : Fin (n + 1)) :
    ((rtsSmoother m₀ P₀ F b Q H c R y).2 k).PosDef := by
  rw [rtsSmoother_def]
  exact posDef_rtsSmootherBackward_pSmooth F Q _ _ _ _ hQ
    (posDef_affineKalmanFilterForward_pUpd m₀ F b H c y hP₀ hQ hR)
    (affineKalmanFilterForward_pPred_succ m₀ P₀ F b Q H c R y) k

end RTSSmoother

/-! ### 3. Trajectory Negative Log-Posterior and Variational Optimality -/

section VariationalOptimality

variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy]

/-- Joint trajectory negative log-posterior (up to an additive normalizing constant) for the
finite-horizon affine-Gaussian state-space model over `Fin (n + 1)`. -/
noncomputable def linearGaussianTrajNegLogPost {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (x : Fin (n + 1) → EuclideanSpace ℝ ιx) : ℝ :=
  (1 / 2 : ℝ) *
    (⟪x 0 - m₀, P₀⁻¹.toEuclideanLin (x 0 - m₀)⟫_ℝ +
      ∑ k : Fin n,
        ⟪x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k),
          (Q k)⁻¹.toEuclideanLin (x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k))⟫_ℝ +
      ∑ k : Fin (n + 1),
        ⟪y k - ((H k).toEuclideanLin (x k) + c k),
          (R k)⁻¹.toEuclideanLin (y k - ((H k).toEuclideanLin (x k) + c k))⟫_ℝ)

/-- Definitional unfolding of `linearGaussianTrajNegLogPost`. -/
lemma linearGaussianTrajNegLogPost_def {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy) :
    linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y = fun x ↦
      (1 / 2 : ℝ) *
        (⟪x 0 - m₀, P₀⁻¹.toEuclideanLin (x 0 - m₀)⟫_ℝ +
          ∑ k : Fin n,
            ⟪x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k),
              (Q k)⁻¹.toEuclideanLin
                (x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k))⟫_ℝ +
          ∑ k : Fin (n + 1),
            ⟪y k - ((H k).toEuclideanLin (x k) + c k),
              (R k)⁻¹.toEuclideanLin (y k - ((H k).toEuclideanLin (x k) + c k))⟫_ℝ) := by
  rfl

/-- Marginal innovation quadratic negative log-likelihood constant of the forward filter. -/
noncomputable def linearGaussianMargNegLogLik {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy) : ℝ :=
  let fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
  (1 / 2 : ℝ) * ∑ k : Fin (n + 1),
    ⟪(y k - c k) - (H k).toEuclideanLin (fwd.1 k),
      (kalmanInnovCov (H k) (R k) (fwd.2.1 k))⁻¹.toEuclideanLin
        ((y k - c k) - (H k).toEuclideanLin (fwd.1 k))⟫_ℝ

/-- Definitional unfolding of `linearGaussianMargNegLogLik`. -/
lemma linearGaussianMargNegLogLik_def {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) (P₀ : Matrix ιx ιx ℝ)
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    (Q : Fin n → Matrix ιx ιx ℝ)
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (R : Fin (n + 1) → Matrix ιy ιy ℝ) (y : Fin (n + 1) → EuclideanSpace ℝ ιy) :
    linearGaussianMargNegLogLik m₀ P₀ F b Q H c R y =
      let fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
      (1 / 2 : ℝ) * ∑ k : Fin (n + 1),
        ⟪(y k - c k) - (H k).toEuclideanLin (fwd.1 k),
          (kalmanInnovCov (H k) (R k) (fwd.2.1 k))⁻¹.toEuclideanLin
            ((y k - c k) - (H k).toEuclideanLin (fwd.1 k))⟫_ℝ := by
  rfl

/-- Exact Bellman–Riccati completion-of-squares decomposition of `linearGaussianTrajNegLogPost`:
for every trajectory `x`, the objective equals `linearGaussianMargNegLogLik` plus the nonnegative
sum of squared backward-smoothing residuals. -/
theorem linearGaussianTrajNegLogPost_eq_const_add_sum_sq {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    (x : Fin (n + 1) → EuclideanSpace ℝ ιx) :
    let fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
    linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x =
      linearGaussianMargNegLogLik m₀ P₀ F b Q H c R y +
        (1 / 2 : ℝ) *
          (⟪x (Fin.last n) - fwd.2.2.1 (Fin.last n),
              (fwd.2.2.2 (Fin.last n))⁻¹.toEuclideanLin
                (x (Fin.last n) - fwd.2.2.1 (Fin.last n))⟫_ℝ +
            ∑ k : Fin n,
              ⟪x k.castSucc - (fwd.2.2.1 k.castSucc +
                  (rtsSmootherGain F fwd.2.2.2 fwd.2.1 k).toEuclideanLin
                    (x k.succ - fwd.1 k.succ)),
                (kalmanMeasUpdateCov (F k) (Q k) (fwd.2.2.2 k.castSucc))⁻¹.toEuclideanLin
                  (x k.castSucc - (fwd.2.2.1 k.castSucc +
                    (rtsSmootherGain F fwd.2.2.2 fwd.2.1 k).toEuclideanLin
                      (x k.succ - fwd.1 k.succ)))⟫_ℝ) := by
  set fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
  set xPred := fwd.1
  set PPred := fwd.2.1
  set xUpd := fwd.2.2.1
  set PUpd := fwd.2.2.2
  have hPPred : ∀ k, (PPred k).PosDef :=
    posDef_affineKalmanFilterForward_pPred m₀ F b H c y hP₀ hQ hR
  have hPUpd : ∀ k, (PUpd k).PosDef :=
    posDef_affineKalmanFilterForward_pUpd m₀ F b H c y hP₀ hQ hR
  have hxUpd (k : Fin (n + 1)) : xUpd k =
      kalmanUpdatedMean (H k) (R k) (PPred k) (xPred k) (y k - c k) :=
    affineKalmanFilterForward_xUpd m₀ P₀ F b Q H c R y k
  have hPUpd_eq (k : Fin (n + 1)) : PUpd k =
      kalmanMeasUpdateCov (H k) (R k) (PPred k) :=
    affineKalmanFilterForward_pUpd m₀ P₀ F b Q H c R y k
  have hxPred_succ (k : Fin n) : xPred k.succ =
      (F k).toEuclideanLin (xUpd k.castSucc) + b k :=
    affineKalmanFilterForward_xPred_succ m₀ P₀ F b Q H c R y k
  have hPPred_succ (k : Fin n) : PPred k.succ =
      kalmanTimeUpdateCov (F k) 1 (Q k) (PUpd k.castSucc) :=
    affineKalmanFilterForward_pPred_succ m₀ P₀ F b Q H c R y k
  have hMeas (k : Fin (n + 1)) :
      ⟪y k - ((H k).toEuclideanLin (x k) + c k),
          (R k)⁻¹.toEuclideanLin (y k - ((H k).toEuclideanLin (x k) + c k))⟫_ℝ +
        ⟪x k - xPred k, (PPred k)⁻¹.toEuclideanLin (x k - xPred k)⟫_ℝ =
      ⟪(y k - c k) - (H k).toEuclideanLin (xPred k),
          (kalmanInnovCov (H k) (R k) (PPred k))⁻¹.toEuclideanLin
            ((y k - c k) - (H k).toEuclideanLin (xPred k))⟫_ℝ +
        ⟪x k - xUpd k, (PUpd k)⁻¹.toEuclideanLin (x k - xUpd k)⟫_ℝ := by
    have hsub : y k - ((H k).toEuclideanLin (x k) + c k) =
        (y k - c k) - (H k).toEuclideanLin (x k) := by abel
    rw [hsub, hxUpd k, hPUpd_eq k]
    exact kalman_mahalanobis_completion_of_squares (H k) (hPPred k) (hR k)
      (xPred k) (x k) (y k - c k)
  have hTrans (k : Fin n) :
      ⟪x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k),
          (Q k)⁻¹.toEuclideanLin (x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k))⟫_ℝ +
        ⟪x k.castSucc - xUpd k.castSucc,
          (PUpd k.castSucc)⁻¹.toEuclideanLin (x k.castSucc - xUpd k.castSucc)⟫_ℝ =
      ⟪x k.succ - xPred k.succ, (PPred k.succ)⁻¹.toEuclideanLin (x k.succ - xPred k.succ)⟫_ℝ +
        ⟪x k.castSucc - (xUpd k.castSucc +
            (rtsSmootherGain F PUpd PPred k).toEuclideanLin (x k.succ - xPred k.succ)),
          (kalmanMeasUpdateCov (F k) (Q k) (PUpd k.castSucc))⁻¹.toEuclideanLin
            (x k.castSucc - (xUpd k.castSucc +
              (rtsSmootherGain F PUpd PPred k).toEuclideanLin (x k.succ - xPred k.succ)))⟫_ℝ := by
    have hsub1 : x k.succ - ((F k).toEuclideanLin (x k.castSucc) + b k) =
        (x k.succ - b k) - (F k).toEuclideanLin (x k.castSucc) := by abel
    have hsub2 : (x k.succ - b k) - (F k).toEuclideanLin (xUpd k.castSucc) =
        x k.succ - xPred k.succ := by
      rw [hxPred_succ k]; abel
    have hInn : kalmanInnovCov (F k) (Q k) (PUpd k.castSucc) = PPred k.succ := by
      rw [kalmanInnovCov_def, hPPred_succ k, kalmanTimeUpdateCov_def, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]
    have hGain : rtsSmootherGain F PUpd PPred k = kalmanFilterGain (F k) (Q k) (PUpd k.castSucc) :=
      rtsSmootherGain_eq_kalmanFilterGain F Q PUpd PPred
        (affineKalmanFilterForward_pPred_succ m₀ P₀ F b Q H c R y) k
    have hUpdMean : kalmanUpdatedMean (F k) (Q k) (PUpd k.castSucc) (xUpd k.castSucc)
          (x k.succ - b k) =
        xUpd k.castSucc +
          (rtsSmootherGain F PUpd PPred k).toEuclideanLin (x k.succ - xPred k.succ) := by
      rw [kalmanUpdatedMean_apply, hsub2, hGain]
    have hcs := kalman_mahalanobis_completion_of_squares (F k) (hPUpd k.castSucc) (hQ k)
      (xUpd k.castSucc) (x k.castSucc) (x k.succ - b k)
    rwa [← hsub1, hsub2, hInn, hUpdMean] at hcs
  have hSumMeas := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ hMeas k
  simp only [Finset.sum_add_distrib] at hSumMeas
  have hSumTrans := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ hTrans k
  simp only [Finset.sum_add_distrib] at hSumTrans
  have hPredSplit :
      (∑ k : Fin (n + 1), ⟪x k - xPred k, (PPred k)⁻¹.toEuclideanLin (x k - xPred k)⟫_ℝ) =
        ⟪x 0 - m₀, P₀⁻¹.toEuclideanLin (x 0 - m₀)⟫_ℝ +
          ∑ k : Fin n, ⟪x k.succ - xPred k.succ,
            (PPred k.succ)⁻¹.toEuclideanLin (x k.succ - xPred k.succ)⟫_ℝ := by
    rw [Fin.sum_univ_succ]
    simp only [xPred, PPred, fwd, affineKalmanFilterForward_xPred_zero,
      affineKalmanFilterForward_pPred_zero]
  have hUpdSplit :
      (∑ k : Fin (n + 1), ⟪x k - xUpd k, (PUpd k)⁻¹.toEuclideanLin (x k - xUpd k)⟫_ℝ) =
        (∑ k : Fin n, ⟪x k.castSucc - xUpd k.castSucc,
            (PUpd k.castSucc)⁻¹.toEuclideanLin (x k.castSucc - xUpd k.castSucc)⟫_ℝ) +
          ⟪x (Fin.last n) - xUpd (Fin.last n),
            (PUpd (Fin.last n))⁻¹.toEuclideanLin (x (Fin.last n) - xUpd (Fin.last n))⟫_ℝ :=
    Fin.sum_univ_castSucc _
  rw [hPredSplit, hUpdSplit] at hSumMeas
  rw [linearGaussianTrajNegLogPost_def, linearGaussianMargNegLogLik_def]
  dsimp only
  linarith

/-- At the smoothed trajectory `(rtsSmoother ...).1`, the negative log-posterior attains
`linearGaussianMargNegLogLik`. -/
theorem linearGaussianTrajNegLogPost_rtsSmoother_eq_margNegLogLik {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) :
    linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y
        (rtsSmoother m₀ P₀ F b Q H c R y).1 =
      linearGaussianMargNegLogLik m₀ P₀ F b Q H c R y := by
  rw [linearGaussianTrajNegLogPost_eq_const_add_sum_sq m₀ F b H c y hP₀ hQ hR]
  have hlast : (rtsSmoother m₀ P₀ F b Q H c R y).1 (Fin.last n) =
      (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 (Fin.last n) := by
    simp [rtsSmoother_def]
  have hstep (k : Fin n) : (rtsSmoother m₀ P₀ F b Q H c R y).1 k.castSucc =
      (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 k.castSucc +
        (rtsSmootherGain F (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2
          (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k).toEuclideanLin
          ((rtsSmoother m₀ P₀ F b Q H c R y).1 k.succ -
            (affineKalmanFilterForward m₀ P₀ F b Q H c R y).1 k.succ) := by
    simp [rtsSmoother_def]
  simp [hlast, hstep]

/-- Global optimality: the trajectory produced by `rtsSmoother` minimizes
`linearGaussianTrajNegLogPost` over all trajectories. -/
theorem linearGaussianTrajNegLogPost_rtsSmoother_le {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    (x : Fin (n + 1) → EuclideanSpace ℝ ιx) :
    linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y
        (rtsSmoother m₀ P₀ F b Q H c R y).1 ≤
      linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x := by
  rw [linearGaussianTrajNegLogPost_rtsSmoother_eq_margNegLogLik m₀ F b H c y hP₀ hQ hR,
    linearGaussianTrajNegLogPost_eq_const_add_sum_sq m₀ F b H c y hP₀ hQ hR x]
  have hPUpd := posDef_affineKalmanFilterForward_pUpd m₀ F b H c y hP₀ hQ hR
  have hLast : 0 ≤ ⟪x (Fin.last n) -
      (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 (Fin.last n),
      ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2 (Fin.last n))⁻¹.toEuclideanLin
        (x (Fin.last n) -
          (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 (Fin.last n))⟫_ℝ :=
    inner_toEuclideanLin_nonneg (hPUpd (Fin.last n)).inv.posSemidef _
  have hSum : 0 ≤ ∑ k : Fin n,
      ⟪x k.castSucc - ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 k.castSucc +
          (rtsSmootherGain F (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2
            (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k).toEuclideanLin
            (x k.succ - (affineKalmanFilterForward m₀ P₀ F b Q H c R y).1 k.succ)),
        (kalmanMeasUpdateCov (F k) (Q k)
          ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2 k.castSucc))⁻¹.toEuclideanLin
          (x k.castSucc - ((affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.1 k.castSucc +
            (rtsSmootherGain F (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.2.2
              (affineKalmanFilterForward m₀ P₀ F b Q H c R y).2.1 k).toEuclideanLin
              (x k.succ - (affineKalmanFilterForward m₀ P₀ F b Q H c R y).1 k.succ)))⟫_ℝ :=
    Finset.sum_nonneg fun k _ ↦ inner_toEuclideanLin_nonneg
      (posDef_kalmanMeasUpdateCov_of_posDef (F k) (hPUpd k.castSucc) (hQ k)).inv.posSemidef _
  linarith

/-- Exact variational characterization: a trajectory `x` is a global minimizer of
`linearGaussianTrajNegLogPost` if and only if `x` equals the smoothed trajectory
`(rtsSmoother ...).1`. -/
theorem rtsSmoother_eq_unique_minimizer {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    (x : Fin (n + 1) → EuclideanSpace ℝ ιx) :
    (∀ x' : Fin (n + 1) → EuclideanSpace ℝ ιx,
      linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x ≤
        linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x') ↔
      x = (rtsSmoother m₀ P₀ F b Q H c R y).1 := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ hx ▸
    linearGaussianTrajNegLogPost_rtsSmoother_le m₀ F b H c y hP₀ hQ hR⟩
  have hle := hmin (rtsSmoother m₀ P₀ F b Q H c R y).1
  rw [linearGaussianTrajNegLogPost_eq_const_add_sum_sq m₀ F b H c y hP₀ hQ hR x,
    linearGaussianTrajNegLogPost_rtsSmoother_eq_margNegLogLik m₀ F b H c y hP₀ hQ hR] at hle
  set fwd := affineKalmanFilterForward m₀ P₀ F b Q H c R y
  have hPUpd := posDef_affineKalmanFilterForward_pUpd m₀ F b H c y hP₀ hQ hR
  set qLast : ℝ := ⟪x (Fin.last n) - fwd.2.2.1 (Fin.last n),
    (fwd.2.2.2 (Fin.last n))⁻¹.toEuclideanLin (x (Fin.last n) - fwd.2.2.1 (Fin.last n))⟫_ℝ
  set qStep : Fin n → ℝ := fun k ↦
    ⟪x k.castSucc - (fwd.2.2.1 k.castSucc +
        (rtsSmootherGain F fwd.2.2.2 fwd.2.1 k).toEuclideanLin (x k.succ - fwd.1 k.succ)),
      (kalmanMeasUpdateCov (F k) (Q k) (fwd.2.2.2 k.castSucc))⁻¹.toEuclideanLin
        (x k.castSucc - (fwd.2.2.1 k.castSucc +
          (rtsSmootherGain F fwd.2.2.2 fwd.2.1 k).toEuclideanLin (x k.succ - fwd.1 k.succ)))⟫_ℝ
  have hqLast_nn : 0 ≤ qLast := inner_toEuclideanLin_nonneg (hPUpd (Fin.last n)).inv.posSemidef _
  have hqStep_nn : ∀ k : Fin n, 0 ≤ qStep k := fun k ↦ inner_toEuclideanLin_nonneg
    (posDef_kalmanMeasUpdateCov_of_posDef (F k) (hPUpd k.castSucc) (hQ k)).inv.posSemidef _
  have hqSum_nn : 0 ≤ ∑ k : Fin n, qStep k := Finset.sum_nonneg fun k _ ↦ hqStep_nn k
  have hqLast_zero : qLast = 0 := by linarith
  have hqSum_zero : ∑ k : Fin n, qStep k = 0 := by linarith
  have hqStep_zero : ∀ k : Fin n, qStep k = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hqStep_nn j).mp hqSum_zero k (Finset.mem_univ k)
  have hxLast : x (Fin.last n) = fwd.2.2.1 (Fin.last n) :=
    sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff (hPUpd (Fin.last n)).inv _).mp hqLast_zero)
  have hxStep (k : Fin n) : x k.castSucc = fwd.2.2.1 k.castSucc +
      (rtsSmootherGain F fwd.2.2.2 fwd.2.1 k).toEuclideanLin (x k.succ - fwd.1 k.succ) :=
    sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff
      (posDef_kalmanMeasUpdateCov_of_posDef (F k) (hPUpd k.castSucc) (hQ k)).inv _).mp
        (hqStep_zero k))
  funext m
  induction m using Fin.reverseInduction with
  | last =>
    simpa only [rtsSmoother_def, rtsSmootherBackward_fst_last] using hxLast
  | cast k ih =>
    rw [rtsSmoother_def, rtsSmootherBackward_fst_castSucc]
    rw [rtsSmoother_def] at ih
    rw [← ih]
    exact hxStep k

/-- Strict global optimality of the RTS smoother trajectory at every other trajectory. -/
theorem linearGaussianTrajNegLogPost_rtsSmoother_lt {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef)
    {x : Fin (n + 1) → EuclideanSpace ℝ ιx}
    (hx : x ≠ (rtsSmoother m₀ P₀ F b Q H c R y).1) :
    linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y
        (rtsSmoother m₀ P₀ F b Q H c R y).1 <
      linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x := by
  refine lt_of_le_of_ne
    (linearGaussianTrajNegLogPost_rtsSmoother_le m₀ F b H c y hP₀ hQ hR x) fun heq ↦ hx ?_
  rw [← rtsSmoother_eq_unique_minimizer m₀ F b H c y hP₀ hQ hR x]
  intro x'
  rw [← heq]
  exact linearGaussianTrajNegLogPost_rtsSmoother_le m₀ F b H c y hP₀ hQ hR x'

/-- Existence and uniqueness of the global MAP trajectory minimizer of
`linearGaussianTrajNegLogPost`. -/
theorem existsUnique_minimizer_linearGaussianTrajNegLogPost {n : ℕ}
    (m₀ : EuclideanSpace ℝ ιx) {P₀ : Matrix ιx ιx ℝ}
    (F : Fin n → Matrix ιx ιx ℝ) (b : Fin n → EuclideanSpace ℝ ιx)
    {Q : Fin n → Matrix ιx ιx ℝ}
    (H : Fin (n + 1) → Matrix ιy ιx ℝ) (c : Fin (n + 1) → EuclideanSpace ℝ ιy)
    {R : Fin (n + 1) → Matrix ιy ιy ℝ} (y : Fin (n + 1) → EuclideanSpace ℝ ιy)
    (hP₀ : P₀.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) :
    ∃! x : Fin (n + 1) → EuclideanSpace ℝ ιx,
      ∀ x' : Fin (n + 1) → EuclideanSpace ℝ ιx,
        linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x ≤
          linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y x' :=
  ⟨(rtsSmoother m₀ P₀ F b Q H c R y).1,
    linearGaussianTrajNegLogPost_rtsSmoother_le m₀ F b H c y hP₀ hQ hR,
    fun x hx ↦ (rtsSmoother_eq_unique_minimizer m₀ F b H c y hP₀ hQ hR x).mp hx⟩

end VariationalOptimality

/-! ### 4. Sequential vs. Stacked Measurement Update Equivalence -/

section SequentialVsStacked

/-- Information-form mean update identity: for $P, R \succ 0$,
$(P^+)^{-1} m^+ = P^{-1} m + H^\top R^{-1} y$. -/
theorem inv_kalmanMeasUpdateCov_toEuclideanLin_kalmanUpdatedMean
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (hR : R.PosDef)
    (m : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (kalmanMeasUpdateCov H R P)⁻¹.toEuclideanLin (kalmanUpdatedMean H R P m y) =
      P⁻¹.toEuclideanLin m + (Hᵀ * R⁻¹).toEuclideanLin y := by
  rw [kalmanUpdatedMean_apply, map_add,
    toEuclideanLin_mul_apply (kalmanMeasUpdateCov H R P)⁻¹ (kalmanFilterGain H R P),
    inv_kalmanMeasUpdateCov_mul_kalmanFilterGain H hP hR,
    inv_kalmanMeasUpdateCov_eq_precision H hP hR,
    map_add, LinearMap.add_apply, map_sub, ← toEuclideanLin_mul_apply Hᵀ R⁻¹ (H.toEuclideanLin m),
    toEuclideanLin_mul_apply R⁻¹ H m, toEuclideanLin_mul_apply Hᵀ (R⁻¹ * H) m,
    ← Matrix.mul_assoc Hᵀ R⁻¹ H]
  abel

private lemma posDef_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {R₁ : Matrix ι₁ ι₁ ℝ} {R₂ : Matrix ι₂ ι₂ ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    (Matrix.fromBlocks R₁ 0 0 R₂).PosDef := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hR₁.isHermitian.eq,
      hR₂.isHermitian.eq]
    simp only [Matrix.conjTranspose_zero]
  · rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
      zero_add]
    have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (R₁ *ᵥ (v ∘ Sum.inl)) := by
      simpa only [star_trivial] using hR₁.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (R₂ *ᵥ (v ∘ Sum.inr)) := by
      simpa only [star_trivial] using hR₂.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    by_cases hL : v ∘ Sum.inl = 0
    · have hR_ne : v ∘ Sum.inr ≠ 0 := fun hR ↦ hv (funext fun
        | Sum.inl i => congr_fun hL i
        | Sum.inr j => congr_fun hR j)
      have h2_pos : 0 < (v ∘ Sum.inr) ⬝ᵥ (R₂ *ᵥ (v ∘ Sum.inr)) := by
        simpa only [star_trivial] using hR₂.dotProduct_mulVec_pos hR_ne
      exact add_pos_of_nonneg_of_pos h1 h2_pos
    · have h1_pos : 0 < (v ∘ Sum.inl) ⬝ᵥ (R₁ *ᵥ (v ∘ Sum.inl)) := by
        simpa only [star_trivial] using hR₁.dotProduct_mulVec_pos hL
      exact add_pos_of_pos_of_nonneg h1_pos h2

private lemma inv_fromBlocks_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {R₁ : Matrix ι₁ ι₁ ℝ} {R₂ : Matrix ι₂ ι₂ ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    (Matrix.fromBlocks R₁ 0 0 R₂)⁻¹ = Matrix.fromBlocks R₁⁻¹ 0 0 R₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_nonsing_inv R₁ (R₁.isUnit_iff_isUnit_det.mp hR₁.isUnit),
    Matrix.mul_nonsing_inv R₂ (R₂.isUnit_iff_isUnit_det.mp hR₂.isUnit),
    Matrix.fromBlocks_one]

private lemma stacked_transpose_mul_inv_mul {ιx ιy₁ ιy₂ : Type*}
    [Fintype ιy₁] [Fintype ιy₂] [DecidableEq ιy₁] [DecidableEq ιy₂]
    (H₁ : Matrix ιy₁ ιx ℝ) (H₂ : Matrix ιy₂ ιx ℝ)
    {R₁ : Matrix ιy₁ ιy₁ ℝ} {R₂ : Matrix ιy₂ ιy₂ ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) :
    (Matrix.of (Sum.elim H₁ H₂))ᵀ * (Matrix.fromBlocks R₁ 0 0 R₂)⁻¹ *
        Matrix.of (Sum.elim H₁ H₂) =
      H₁ᵀ * R₁⁻¹ * H₁ + H₂ᵀ * R₂⁻¹ * H₂ := by
  rw [inv_fromBlocks_diag hR₁ hR₂]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  rfl

private lemma stacked_transpose_mul_inv_toEuclideanLin {ιx ιy₁ ιy₂ : Type*}
    [Fintype ιy₁] [Fintype ιy₂] [DecidableEq ιy₁] [DecidableEq ιy₂]
    (H₁ : Matrix ιy₁ ιx ℝ) (H₂ : Matrix ιy₂ ιx ℝ)
    {R₁ : Matrix ιy₁ ιy₁ ℝ} {R₂ : Matrix ιy₂ ιy₂ ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (y₁ : EuclideanSpace ℝ ιy₁) (y₂ : EuclideanSpace ℝ ιy₂) :
    ((Matrix.of (Sum.elim H₁ H₂))ᵀ * (Matrix.fromBlocks R₁ 0 0 R₂)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim y₁.ofLp y₂.ofLp)) =
      (H₁ᵀ * R₁⁻¹).toEuclideanLin y₁ + (H₂ᵀ * R₂⁻¹).toEuclideanLin y₂ := by
  rw [inv_fromBlocks_diag hR₁ hR₂]
  ext i
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    PiLp.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  rfl

private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  simp

/-- **Sequential vs. Stacked Kalman Measurement Update Equivalence**: applying two measurement
updates `(H₁, R₁, y₁)` then `(H₂, R₂, y₂)` sequentially produces the exact same updated mean and
covariance as a single stacked measurement update for `Matrix.of (Sum.elim H₁ H₂)` and
block-diagonal covariance `Matrix.fromBlocks R₁ 0 0 R₂`. -/
theorem sequential_kalman_update_eq_stacked
    {ιx ιy₁ ιy₂ : Type*} [Fintype ιx] [Fintype ιy₁] [Fintype ιy₂]
    [DecidableEq ιx] [DecidableEq ιy₁] [DecidableEq ιy₂]
    (H₁ : Matrix ιy₁ ιx ℝ) {R₁ : Matrix ιy₁ ιy₁ ℝ}
    (H₂ : Matrix ιy₂ ιx ℝ) {R₂ : Matrix ιy₂ ιy₂ ℝ}
    {P : Matrix ιx ιx ℝ} (hP : P.PosDef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (m : EuclideanSpace ℝ ιx) (y₁ : EuclideanSpace ℝ ιy₁) (y₂ : EuclideanSpace ℝ ιy₂) :
    kalmanUpdatedMean H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P)
        (kalmanUpdatedMean H₁ R₁ P m y₁) y₂ =
      kalmanUpdatedMean (Matrix.of (Sum.elim H₁ H₂)) (Matrix.fromBlocks R₁ 0 0 R₂) P m
        (WithLp.toLp 2 (Sum.elim y₁.ofLp y₂.ofLp)) ∧
    kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P) =
      kalmanMeasUpdateCov (Matrix.of (Sum.elim H₁ H₂)) (Matrix.fromBlocks R₁ 0 0 R₂) P := by
  have hP₁ : (kalmanMeasUpdateCov H₁ R₁ P).PosDef :=
    posDef_kalmanMeasUpdateCov_of_posDef H₁ hP hR₁
  have hP₁₂ : (kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P)).PosDef :=
    posDef_kalmanMeasUpdateCov_of_posDef H₂ hP₁ hR₂
  have hRstack : (Matrix.fromBlocks R₁ 0 0 R₂).PosDef := posDef_fromBlocks_diag hR₁ hR₂
  have hPstack : (kalmanMeasUpdateCov (Matrix.of (Sum.elim H₁ H₂))
      (Matrix.fromBlocks R₁ 0 0 R₂) P).PosDef :=
    posDef_kalmanMeasUpdateCov_of_posDef _ hP hRstack
  have hCovInv :
      (kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P))⁻¹ =
        (kalmanMeasUpdateCov (Matrix.of (Sum.elim H₁ H₂)) (Matrix.fromBlocks R₁ 0 0 R₂) P)⁻¹ := by
    rw [inv_kalmanMeasUpdateCov_eq_precision H₂ hP₁ hR₂,
      inv_kalmanMeasUpdateCov_eq_precision H₁ hP hR₁,
      inv_kalmanMeasUpdateCov_eq_precision _ hP hRstack,
      stacked_transpose_mul_inv_mul H₁ H₂ hR₁ hR₂, add_assoc]
  have hCov :
      kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P) =
        kalmanMeasUpdateCov (Matrix.of (Sum.elim H₁ H₂)) (Matrix.fromBlocks R₁ 0 0 R₂) P := by
    have hL := Matrix.nonsing_inv_nonsing_inv _
      ((kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P)).isUnit_iff_isUnit_det.mp
        hP₁₂.isUnit)
    have hR_inv := Matrix.nonsing_inv_nonsing_inv _
      ((kalmanMeasUpdateCov (Matrix.of (Sum.elim H₁ H₂))
        (Matrix.fromBlocks R₁ 0 0 R₂) P).isUnit_iff_isUnit_det.mp hPstack.isUnit)
    rw [← hL, hCovInv, hR_inv]
  refine ⟨?_, hCov⟩
  have hMeanInv :
      (kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P))⁻¹.toEuclideanLin
          (kalmanUpdatedMean H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P)
            (kalmanUpdatedMean H₁ R₁ P m y₁) y₂) =
        (kalmanMeasUpdateCov (Matrix.of (Sum.elim H₁ H₂))
            (Matrix.fromBlocks R₁ 0 0 R₂) P)⁻¹.toEuclideanLin
          (kalmanUpdatedMean (Matrix.of (Sum.elim H₁ H₂)) (Matrix.fromBlocks R₁ 0 0 R₂) P m
            (WithLp.toLp 2 (Sum.elim y₁.ofLp y₂.ofLp))) := by
    rw [inv_kalmanMeasUpdateCov_toEuclideanLin_kalmanUpdatedMean H₂ hP₁ hR₂,
      inv_kalmanMeasUpdateCov_toEuclideanLin_kalmanUpdatedMean H₁ hP hR₁,
      inv_kalmanMeasUpdateCov_toEuclideanLin_kalmanUpdatedMean _ hP hRstack,
      stacked_transpose_mul_inv_toEuclideanLin H₁ H₂ hR₁ hR₂ y₁ y₂, add_assoc]
  rw [← hCovInv] at hMeanInv
  have hMul := congrArg (kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P)).toEuclideanLin
    hMeanInv
  have hP₁₂_inv_mul :
      kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P) *
        (kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((kalmanMeasUpdateCov H₂ R₂ (kalmanMeasUpdateCov H₁ R₁ P)).isUnit_iff_isUnit_det.mp
        hP₁₂.isUnit)
  simpa only [toEuclideanLin_mul_apply, hP₁₂_inv_mul, toEuclideanLin_one] using hMul

end SequentialVsStacked

/-! ### 5. Non-Degenerate `Fin 2` Positive and Negative Sharpness Benchmarks -/

section FinTwoBenchmarks

private def finTwoCoupledSPD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_finTwoCoupledSPD : finTwoCoupledSPD.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoCoupledSPD], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ finTwoCoupledSPD *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, finTwoCoupledSPD,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Positive `Fin 2` benchmark: coupled non-diagonal symmetric positive-definite covariances,
non-identity transition matrix, and nonzero affine offsets satisfy all RTS hypotheses jointly,
yield strictly positive-definite smoothed covariances, and strictly achieve the unique minimum of
`linearGaussianTrajNegLogPost`. -/
theorem exists_rts_smoother_variational_fin_two :
    ∃ (m₀ : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (F : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      P₀.PosDef ∧ P₀ 0 1 ≠ 0 ∧ (∀ k, (Q k).PosDef) ∧ (∀ k, (R k).PosDef) ∧
      (∀ k, ((rtsSmoother m₀ P₀ F b Q H c R y).2 k).PosDef) ∧
      (rtsSmoother m₀ P₀ F b Q H c R y).1 ≠ 0 ∧
      linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y
          (rtsSmoother m₀ P₀ F b Q H c R y).1 <
        linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y 0 := by
  let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := finTwoCoupledSPD
  let F₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2
  let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ F₀
  let b : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ finTwoCoupledSPD
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ finTwoCoupledSPD
  let xStar : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => m₀
    | 1 => F₀.toEuclideanLin m₀ + b 0
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ (H k).toEuclideanLin (xStar k) + c k
  have hP₀ : P₀.PosDef := posDef_finTwoCoupledSPD
  have hQ : ∀ k : Fin 1, (Q k).PosDef := fun _ ↦ posDef_finTwoCoupledSPD
  have hR : ∀ k : Fin 2, (R k).PosDef := fun _ ↦ posDef_finTwoCoupledSPD
  have hJxStar : linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y xStar = 0 := by
    rw [linearGaussianTrajNegLogPost_def]
    simp only [xStar, y, sub_self, map_zero, inner_zero_left, Fin.sum_univ_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, F, Finset.sum_const_zero, add_zero, mul_zero]
  have hJ0_pos : 0 < linearGaussianTrajNegLogPost m₀ P₀ F b Q H c R y 0 := by
    rw [linearGaussianTrajNegLogPost_def]
    have hm₀_ne : -m₀ ≠ 0 := by
      intro hm
      have h0 := congr_fun (congrArg WithLp.ofLp hm) 0
      simp [m₀] at h0
    have hPrior : 0 < ⟪(0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 - m₀,
        P₀⁻¹.toEuclideanLin ((0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 - m₀)⟫_ℝ := by
      have h0 : 0 ≤ ⟪-m₀, P₀⁻¹.toEuclideanLin (-m₀)⟫_ℝ :=
        inner_toEuclideanLin_nonneg hP₀.inv.posSemidef _
      have hne0 : ⟪-m₀, P₀⁻¹.toEuclideanLin (-m₀)⟫_ℝ ≠ 0 :=
        mt (inner_toEuclideanLin_eq_zero_iff hP₀.inv _).mp hm₀_ne
      simpa [Pi.zero_apply, zero_sub] using lt_of_le_of_ne h0 hne0.symm
    have hTrans : 0 ≤ ∑ k : Fin 1,
        ⟪(0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) k.succ -
            ((F k).toEuclideanLin ((0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) k.castSucc) + b k),
          (Q k)⁻¹.toEuclideanLin ((0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) k.succ -
            ((F k).toEuclideanLin ((0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) k.castSucc) + b k))⟫_ℝ :=
      Finset.sum_nonneg fun k _ ↦ inner_toEuclideanLin_nonneg (hQ k).inv.posSemidef _
    have hMeas : 0 ≤ ∑ k : Fin 2,
        ⟪y k - ((H k).toEuclideanLin ((0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) k) + c k),
          (R k)⁻¹.toEuclideanLin
            (y k - ((H k).toEuclideanLin ((0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) k) + c k))⟫_ℝ :=
      Finset.sum_nonneg fun k _ ↦ inner_toEuclideanLin_nonneg (hR k).inv.posSemidef _
    linarith
  have hne : (rtsSmoother m₀ P₀ F b Q H c R y).1 ≠ 0 := by
    intro h0
    have hle := linearGaussianTrajNegLogPost_rtsSmoother_le m₀ F b H c y hP₀ hQ hR xStar
    rw [h0, hJxStar] at hle
    linarith
  exact ⟨m₀, P₀, F, b, Q, H, c, R, y, hP₀, by simp [P₀, finTwoCoupledSPD], hQ, hR,
    posDef_rtsSmoother_pSmooth m₀ F b H c y hP₀ hQ hR, hne,
    linearGaussianTrajNegLogPost_rtsSmoother_lt m₀ F b H c y hP₀ hQ hR hne.symm⟩

/-- Negative sharpness benchmark on `Fin 2`: dropping positive definiteness of `P₀` (with
indefinite diagonal `diag(-1, 1)`) breaks `posDef_rtsSmoother_pSmooth` at step `0`. -/
theorem exists_not_posDef_rtsSmoother_fin_two :
    ∃ (m₀ : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (F : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, (Q k).PosDef) ∧ (∀ k, (R k).PosDef) ∧
      ¬ ((rtsSmoother m₀ P₀ F b Q H c R y).2 0).PosDef := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  refine ⟨0, P₀, F, 0, Q, H, 0, R, 0, fun _ ↦ Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one, ?_⟩
  have hS0 : (rtsSmoother (0 : EuclideanSpace ℝ (Fin 2)) P₀ F 0 Q H 0 R 0).2 0 = P₀ := by
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, rtsSmoother_def,
      rtsSmootherBackward_snd_castSucc]
    simp [rtsSmootherGain_apply, F, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def, H]
  rw [hS0, Matrix.posDef_diagonal_iff]
  push Not
  exact ⟨0, by norm_num⟩

end FinTwoBenchmarks

end ProbabilityTheory
