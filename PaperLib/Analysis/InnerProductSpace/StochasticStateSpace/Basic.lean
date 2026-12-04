module

public import PaperLib.Optimization.Control.SystemLag
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Discrete-Time Stochastic LTI State-Space Models

This module develops discrete-time stochastic linear time-invariant (LTI) state-space models over
$\mathbb{R}$ on top of the canonical finite-horizon LTI operators of
`PaperLib.Optimization.Control.SystemLag` and the covariance well-posedness and realization
framework of `PaperLib.Probability.Filtering.KalmanRecursion`:

1. **State-space model carrier (`ProbabilityTheory.StochasticStateSpace`)**: packages system
   matrices $(A, B, C, D)$ together with positive semi-definite process and measurement noise
   covariances $\Sigma^\xi \succeq 0$ and $\Sigma^\eta \succeq 0$ over arbitrary index types
   $(n, m, p)$.
2. **State and output trajectories**: `StochasticStateSpace.stateSeq` and
   `StochasticStateSpace.outputSeq` built directly from `Matrix.controlTrajectory` and
   `PaperLib.Matrix.ltiOutput`, together with the closed-form state rollout
   `stateSeq_eq_pow_add_sum`, the `KalmanRecursion.stateTrajectory` bridge
   `stateTrajectory_eq_stateSeq`, and the measurement bridge
   `measurementSeq_eq_outputSeq_of_D_zero`.
3. **Observability and block-Toeplitz rollout**: `StochasticStateSpace.observabilityMatrix`,
   `StochasticStateSpace.inputToeplitz`, and `StochasticStateSpace.noiseToeplitz` wrapping
   `PaperLib.Matrix.observabilityMatrixUpTo` and `PaperLib.Matrix.impulseToeplitz`, plus the
   stacked finite-horizon affine output identity `stackTraj_outputSeq_eq` derived from
   `PaperLib.Matrix.stackTraj_ltiOutput_eq`.
4. **Covariance propagation and non-vacuity**: `isWellPosedStateSpaceCov_of_posDef`,
   `oneStepStateCov_posSemidef`, `oneStepOutputCov_posSemidef`, `blockDiagCov_posSemidef`,
   `horizonNoiseCov_posSemidef`, and the concrete `(Fin 2, Fin 2, Fin 2)` witness
   `exists_stochasticStateSpace_fin_two`.
-/

public section

namespace ProbabilityTheory

open Matrix

section StochasticStateSpaceSection

/-- Discrete-time stochastic LTI state-space model
$x_{t+1} = A x_t + B u_t + \xi_t$, $y_t = C x_t + D u_t + \eta_t$ with noise covariances
$\Sigma^\xi \succeq 0$ and $\Sigma^\eta \succeq 0$. -/
@[ext]
structure StochasticStateSpace (n m p : Type*) where
  /-- State transition matrix $A$. -/
  A : Matrix n n ℝ
  /-- Input-to-state matrix $B$. -/
  B : Matrix n m ℝ
  /-- State-to-output matrix $C$. -/
  C : Matrix p n ℝ
  /-- Direct feedthrough matrix $D$. -/
  D : Matrix p m ℝ
  /-- Process noise covariance matrix $\Sigma^\xi$. -/
  sigmaXi : Matrix n n ℝ
  /-- Measurement noise covariance matrix $\Sigma^\eta$. -/
  sigmaEta : Matrix p p ℝ
  sigmaXi_posSemidef : sigmaXi.PosSemidef
  sigmaEta_posSemidef : sigmaEta.PosSemidef

namespace StochasticStateSpace

section Trajectories

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- State trajectory $x_t$ of `sys` starting from $x_0$ under input $u$ and process noise $\xi$,
expressed via `Matrix.controlTrajectory`. -/
@[expose]
def stateSeq (sys : StochasticStateSpace n m p) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (ξ : ℕ → n → ℝ) (t : ℕ) : n → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x₀ u t +
    Matrix.controlTrajectory sys.A (1 : Matrix n n ℝ) 0 ξ t

/-- Definitional unfolding of `StochasticStateSpace.stateSeq`. -/
theorem stateSeq_def (sys : StochasticStateSpace n m p) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (ξ : ℕ → n → ℝ) :
    sys.stateSeq x₀ u ξ = fun t ↦
      Matrix.controlTrajectory sys.A sys.B x₀ u t +
        Matrix.controlTrajectory sys.A (1 : Matrix n n ℝ) 0 ξ t := rfl

/-- Initial state value $x_0$ of `StochasticStateSpace.stateSeq`. -/
@[simp, grind =] lemma stateSeq_zero (sys : StochasticStateSpace n m p) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) :
    sys.stateSeq x₀ u ξ 0 = x₀ := by
  simp [stateSeq]

/-- One-step state transition $x_{t+1} = A x_t + B u_t + \xi_t$ of
`StochasticStateSpace.stateSeq`. -/
@[simp, grind =] lemma stateSeq_succ (sys : StochasticStateSpace n m p) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) (t : ℕ) :
    sys.stateSeq x₀ u ξ (t + 1) = sys.A *ᵥ sys.stateSeq x₀ u ξ t + sys.B *ᵥ u t + ξ t := by
  simp only [stateSeq, Matrix.controlTrajectory_succ, Matrix.one_mulVec, Matrix.mulVec_add]
  abel

/-- Closed-form expansion $x_t = A^t x_0 + \sum_{k=0}^{t-1} A^{t - 1 - k} (B u_k + \xi_k)$. -/
theorem stateSeq_eq_pow_add_sum (sys : StochasticStateSpace n m p) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) (t : ℕ) :
    sys.stateSeq x₀ u ξ t = (sys.A ^ t) *ᵥ x₀ +
      ∑ k ∈ Finset.range t, sys.A ^ (t - 1 - k) *ᵥ (sys.B *ᵥ u k + ξ k) := by
  rw [stateSeq, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.controlTrajectory_eq_pow_add_sum,
    Matrix.mulVec_zero, zero_add]
  have hsum :
      (∑ k ∈ Finset.range t, (sys.A ^ (t - 1 - k) * sys.B) *ᵥ u k) +
        ∑ k ∈ Finset.range t, (sys.A ^ (t - 1 - k) * (1 : Matrix n n ℝ)) *ᵥ ξ k =
      ∑ k ∈ Finset.range t, sys.A ^ (t - 1 - k) *ᵥ (sys.B *ᵥ u k + ξ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_one, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [add_assoc, hsum]

/-- Bridge identifying constant-matrix `ProbabilityTheory.stateTrajectory` with
`StochasticStateSpace.stateSeq`. -/
theorem stateTrajectory_eq_stateSeq {Ω : Type*} (sys : StochasticStateSpace n m p) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) (t : ℕ) (ω : Ω) :
    ProbabilityTheory.stateTrajectory (fun _ ↦ sys.A) (fun _ ↦ sys.B) u
      (fun _ ↦ (1 : Matrix n n ℝ)) (fun _ ↦ x₀) (fun k _ ↦ ξ k) t ω =
      sys.stateSeq x₀ u ξ t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ProbabilityTheory.stateTrajectory_succ, stateSeq_succ, ih]

/-- Output trajectory $y_t = C x_t + D u_t + \eta_t$ of `sys`, expressed via
`PaperLib.Matrix.ltiOutput`. -/
@[expose]
def outputSeq (sys : StochasticStateSpace n m p) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (ξ : ℕ → n → ℝ) (η : ℕ → p → ℝ) (t : ℕ) : p → ℝ :=
  PaperLib.Matrix.ltiOutput sys.A sys.B sys.C sys.D x₀ u t +
    PaperLib.Matrix.ltiOutput sys.A (1 : Matrix n n ℝ) sys.C (0 : Matrix p n ℝ) 0 ξ t + η t

/-- Definitional unfolding of `StochasticStateSpace.outputSeq`. -/
theorem outputSeq_def (sys : StochasticStateSpace n m p) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (ξ : ℕ → n → ℝ) (η : ℕ → p → ℝ) :
    sys.outputSeq x₀ u ξ η = fun t ↦
      PaperLib.Matrix.ltiOutput sys.A sys.B sys.C sys.D x₀ u t +
        PaperLib.Matrix.ltiOutput sys.A (1 : Matrix n n ℝ) sys.C (0 : Matrix p n ℝ) 0 ξ t +
          η t := rfl

/-- Explicit state-space formula $y_t = C x_t + D u_t + \eta_t$ for `outputSeq`. -/
theorem outputSeq_eq (sys : StochasticStateSpace n m p) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (ξ : ℕ → n → ℝ) (η : ℕ → p → ℝ) (t : ℕ) :
    sys.outputSeq x₀ u ξ η t = sys.C *ᵥ sys.stateSeq x₀ u ξ t + sys.D *ᵥ u t + η t := by
  simp only [outputSeq, PaperLib.Matrix.ltiOutput_apply, stateSeq, Matrix.mulVec_add,
    Matrix.zero_mulVec, add_zero]
  abel

/-- Pointwise coordinate evaluation of `StochasticStateSpace.outputSeq`. -/
@[simp, grind =] lemma outputSeq_apply (sys : StochasticStateSpace n m p) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) (η : ℕ → p → ℝ) (t : ℕ) (i : p) :
    sys.outputSeq x₀ u ξ η t i =
      (sys.C *ᵥ sys.stateSeq x₀ u ξ t + sys.D *ᵥ u t + η t) i := by
  rw [outputSeq_eq]

/-- Bridge identifying `ProbabilityTheory.measurementSeq` (shifted by one step) with
`StochasticStateSpace.outputSeq` when $D = 0$. -/
theorem measurementSeq_eq_outputSeq_of_D_zero {Ω : Type*} (sys : StochasticStateSpace n m p)
    (hD : sys.D = 0) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) (η : ℕ → p → ℝ)
    (k : ℕ) (ω : Ω) :
    ProbabilityTheory.measurementSeq (fun _ ↦ sys.A) (fun _ ↦ sys.B) u
      (fun _ ↦ (1 : Matrix n n ℝ)) (fun _ ↦ sys.C) (fun _ ↦ x₀) (fun t _ ↦ ξ t)
      (fun t _ ↦ η (t + 1)) k ω = sys.outputSeq x₀ u ξ η (k + 1) := by
  rw [ProbabilityTheory.measurementSeq_apply, stateTrajectory_eq_stateSeq, outputSeq_eq, hD,
    Matrix.zero_mulVec, add_zero]

end Trajectories

section Rollout

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Extended observability matrix $\mathcal{O}_L = \mathrm{observabilityMatrixUpTo}(A, C, L)$
of `sys`. -/
abbrev observabilityMatrix (sys : StochasticStateSpace n m p) (L : ℕ) :
    Matrix (Fin L × p) n ℝ :=
  PaperLib.Matrix.observabilityMatrixUpTo sys.A sys.C L

/-- Definitional unfolding of `StochasticStateSpace.observabilityMatrix`. -/
theorem observabilityMatrix_def (sys : StochasticStateSpace n m p) (L : ℕ) :
    sys.observabilityMatrix L = PaperLib.Matrix.observabilityMatrixUpTo sys.A sys.C L := rfl

/-- Lower-triangular block-Toeplitz input matrix $\mathcal{T}_L^{\mathrm{u}}$ of `sys`,
reusing `PaperLib.Matrix.impulseToeplitz`. -/
abbrev inputToeplitz (sys : StochasticStateSpace n m p) (L : ℕ) :
    Matrix (Fin L × p) (Fin L × m) ℝ :=
  PaperLib.Matrix.impulseToeplitz sys.A sys.B sys.C sys.D L

/-- Definitional unfolding of `StochasticStateSpace.inputToeplitz`. -/
theorem inputToeplitz_def (sys : StochasticStateSpace n m p) (L : ℕ) :
    sys.inputToeplitz L = PaperLib.Matrix.impulseToeplitz sys.A sys.B sys.C sys.D L := rfl

/-- Lower-triangular block-Toeplitz process-noise matrix $\mathcal{T}_L^\xi$ of `sys`,
specializing `PaperLib.Matrix.impulseToeplitz` to $(B, D) = (I, 0)$. -/
abbrev noiseToeplitz (sys : StochasticStateSpace n m p) (L : ℕ) :
    Matrix (Fin L × p) (Fin L × n) ℝ :=
  PaperLib.Matrix.impulseToeplitz sys.A (1 : Matrix n n ℝ) sys.C (0 : Matrix p n ℝ) L

/-- Definitional unfolding of `StochasticStateSpace.noiseToeplitz`. -/
theorem noiseToeplitz_def (sys : StochasticStateSpace n m p) (L : ℕ) :
    sys.noiseToeplitz L =
      PaperLib.Matrix.impulseToeplitz sys.A (1 : Matrix n n ℝ) sys.C (0 : Matrix p n ℝ) L := rfl

/-- Finite-horizon stacked affine output rollout
$y_{[0,L-1]} = \mathcal{O}_L x_0 + \mathcal{T}_L^{\mathrm{u}} u_{[0,L-1]} +
\mathcal{T}_L^\xi \xi_{[0,L-1]} + \eta_{[0,L-1]}$, derived directly from
`PaperLib.Matrix.stackTraj_ltiOutput_eq`. -/
theorem stackTraj_outputSeq_eq [Fintype m] (sys : StochasticStateSpace n m p) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (ξ : ℕ → n → ℝ) (η : ℕ → p → ℝ) (L : ℕ) :
    PaperLib.Matrix.stackTraj (fun k : Fin L ↦ sys.outputSeq x₀ u ξ η k.1) =
      sys.observabilityMatrix L *ᵥ x₀ +
        sys.inputToeplitz L *ᵥ PaperLib.Matrix.stackTraj (fun k : Fin L ↦ u k.1) +
        sys.noiseToeplitz L *ᵥ PaperLib.Matrix.stackTraj (fun k : Fin L ↦ ξ k.1) +
        PaperLib.Matrix.stackTraj (fun k : Fin L ↦ η k.1) := by
  have h1 := PaperLib.Matrix.stackTraj_ltiOutput_eq sys.A sys.B sys.C sys.D L x₀ u
  have h2 := PaperLib.Matrix.stackTraj_ltiOutput_eq sys.A (1 : Matrix n n ℝ) sys.C
    (0 : Matrix p n ℝ) L 0 ξ
  rw [Matrix.mulVec_zero, zero_add] at h2
  ext ⟨t, i⟩
  have h1' := congrFun h1 (t, i)
  have h2' := congrFun h2 (t, i)
  simp only [PaperLib.Matrix.stackTraj_apply, Pi.add_apply] at h1' h2' ⊢
  rw [outputSeq_def]
  simp only [Pi.add_apply]
  rw [h1', h2']

end Rollout

section Covariance

variable {n m p : Type*}

/-- Bridge to `ProbabilityTheory.IsWellPosedStateSpaceCov` when the initial covariance is
positive semi-definite and the measurement noise covariance $\Sigma^\eta \succ 0$ is positive
definite. -/
theorem isWellPosedStateSpaceCov_of_posDef (sys : StochasticStateSpace n m p)
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosSemidef) (hEta : sys.sigmaEta.PosDef) :
    ProbabilityTheory.IsWellPosedStateSpaceCov P₀ (fun _ ↦ sys.sigmaXi)
      (fun _ ↦ sys.sigmaEta) :=
  ⟨hP₀, fun _ ↦ sys.sigmaXi_posSemidef, fun _ ↦ hEta⟩

/-- One-step state covariance propagation $A P A^\top + \Sigma^\xi \succeq 0$ preserves positive
semi-definiteness for `sys`. -/
theorem oneStepStateCov_posSemidef [Fintype n] (sys : StochasticStateSpace n m p)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (sys.A * P * sys.Aᵀ + sys.sigmaXi).PosSemidef :=
  (hP.mul_mul_conjTranspose_same sys.A).add sys.sigmaXi_posSemidef

/-- One-step output covariance propagation $C P C^\top + \Sigma^\eta \succeq 0$ preserves positive
semi-definiteness for `sys`. -/
theorem oneStepOutputCov_posSemidef [Fintype n] (sys : StochasticStateSpace n m p)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (sys.C * P * sys.Cᵀ + sys.sigmaEta).PosSemidef :=
  (hP.mul_mul_conjTranspose_same sys.C).add sys.sigmaEta_posSemidef

/-- Block-diagonal finite-horizon matrix $I_L \otimes M$ with diagonal blocks equal to $M$. -/
@[expose]
def blockDiagCov (L : ℕ) {q : Type*} (M : Matrix q q ℝ) :
    Matrix (Fin L × q) (Fin L × q) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦ if t = s then M i j else 0

/-- Definitional unfolding of `StochasticStateSpace.blockDiagCov`. -/
theorem blockDiagCov_def (L : ℕ) {q : Type*} (M : Matrix q q ℝ) :
    blockDiagCov L M = Matrix.of fun (t, i) (s, j) ↦ if t = s then M i j else 0 := rfl

/-- Entrywise evaluation of `StochasticStateSpace.blockDiagCov`. -/
@[simp, grind =] lemma blockDiagCov_apply (L : ℕ) {q : Type*} (M : Matrix q q ℝ)
    (t s : Fin L) (i j : q) :
    blockDiagCov L M (t, i) (s, j) = if t = s then M i j else 0 := rfl

/-- Block-diagonal repetition $I_L \otimes M$ of a positive semi-definite matrix $M \succeq 0$
is positive semi-definite. -/
theorem blockDiagCov_posSemidef (L : ℕ) {q : Type*} [Finite q] {M : Matrix q q ℝ}
    (hM : M.PosSemidef) : (blockDiagCov L M).PosSemidef := by
  have := Fintype.ofFinite q
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨t, i⟩ ⟨s, j⟩
    by_cases h : s = t
    · subst h; simp only [Matrix.conjTranspose_apply, blockDiagCov_apply, ite_true, star_trivial]
      exact congrFun (congrFun hM.isHermitian.eq i) j
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    have hsplit : ∀ t : Fin L, ∑ i : q, x (t, i) * ∑ s : Fin L, ∑ j : q,
        blockDiagCov L M (t, i) (s, j) * x (s, j) =
        ∑ i : q, x (t, i) * ∑ j : q, M i j * x (t, j) := by
      intro t; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro ht; exact False.elim (ht (Finset.mem_univ _))
    simp_rw [hsplit]
    refine Finset.sum_nonneg fun t _ ↦ ?_
    simpa [dotProduct, Matrix.mulVec] using hM.dotProduct_mulVec_nonneg (fun i ↦ x (t, i))

/-- Finite-horizon stacked output noise covariance
$\mathcal{T}_L^\xi (I_L \otimes \Sigma^\xi) (\mathcal{T}_L^\xi)^\top + (I_L \otimes \Sigma^\eta)$
is positive semi-definite. -/
theorem horizonNoiseCov_posSemidef [Fintype n] [DecidableEq n] [Finite p]
    (sys : StochasticStateSpace n m p) (L : ℕ) :
    (sys.noiseToeplitz L * blockDiagCov L sys.sigmaXi * (sys.noiseToeplitz L)ᵀ +
      blockDiagCov L sys.sigmaEta).PosSemidef :=
  ((blockDiagCov_posSemidef L sys.sigmaXi_posSemidef).mul_mul_conjTranspose_same
    (sys.noiseToeplitz L)).add (blockDiagCov_posSemidef L sys.sigmaEta_posSemidef)

end Covariance

end StochasticStateSpace

section Witness

private lemma posDef_two_one_one_one :
    (Matrix.of ![![(2 : ℝ), 1], ![1, 1]]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
    intro h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx; ext i; fin_cases i <;> [exact h0; exact h1]
  have hsum : star x ⬝ᵥ ((Matrix.of ![![(2 : ℝ), 1], ![1, 1]]) *ᵥ x) =
      (x 0 + x 1) ^ 2 + (x 0) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hsum]
  have h01 : 0 < (x 0) ^ 2 + (x 1) ^ 2 := lt_of_le_of_ne
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hx')
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma posDef_five_two_two_one :
    (Matrix.of ![![(5 : ℝ), 2], ![2, 1]]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
    intro h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx; ext i; fin_cases i <;> [exact h0; exact h1]
  have hsum : star x ⬝ᵥ ((Matrix.of ![![(5 : ℝ), 2], ![2, 1]]) *ᵥ x) =
      (2 * x 0 + x 1) ^ 2 + (x 0) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hsum]
  have h01 : 0 < (x 0) ^ 2 + (x 1) ^ 2 := lt_of_le_of_ne
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hx')
  nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Non-vacuity witness: concrete `(Fin 2, Fin 2, Fin 2)` stochastic LTI state-space model with
non-diagonal system matrices, non-diagonal strictly positive definite noise covariances,
well-posed covariance satisfaction, positive semi-definite horizon noise covariance, and
non-vanishing output trajectory. -/
theorem exists_stochasticStateSpace_fin_two :
    ∃ (sys : StochasticStateSpace (Fin 2) (Fin 2) (Fin 2))
      (x₀ : Fin 2 → ℝ) (u ξ η : ℕ → Fin 2 → ℝ),
      sys.sigmaXi 0 1 ≠ 0 ∧ sys.sigmaEta 0 1 ≠ 0 ∧
      ProbabilityTheory.IsWellPosedStateSpaceCov sys.sigmaXi (fun _ ↦ sys.sigmaXi)
        (fun _ ↦ sys.sigmaEta) ∧
      (sys.noiseToeplitz 2 * StochasticStateSpace.blockDiagCov 2 sys.sigmaXi *
        (sys.noiseToeplitz 2)ᵀ + StochasticStateSpace.blockDiagCov 2 sys.sigmaEta).PosSemidef ∧
      sys.outputSeq x₀ u ξ η 1 ≠ 0 := by
  let sys : StochasticStateSpace (Fin 2) (Fin 2) (Fin 2) :=
    { A := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 3]]
      B := Matrix.of ![![1, 1 / 2], ![0, 1]]
      C := Matrix.of ![![1, 1 / 2], ![1 / 4, 1]]
      D := Matrix.of ![![0, 1], ![1 / 2, 0]]
      sigmaXi := Matrix.of ![![2, 1], ![1, 1]]
      sigmaEta := Matrix.of ![![5, 2], ![2, 1]]
      sigmaXi_posSemidef := posDef_two_one_one_one.posSemidef
      sigmaEta_posSemidef := posDef_five_two_two_one.posSemidef }
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let ξ : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let η : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  refine ⟨sys, x₀, u, ξ, η, by norm_num [sys], by norm_num [sys],
    sys.isWellPosedStateSpaceCov_of_posDef sys.sigmaXi_posSemidef posDef_five_two_two_one,
    sys.horizonNoiseCov_posSemidef 2, ?_⟩
  intro hzero
  have hval := congrFun hzero 0
  simp only [StochasticStateSpace.outputSeq_apply, StochasticStateSpace.stateSeq_succ,
    StochasticStateSpace.stateSeq_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sys, x₀, u, ξ, η,
    Pi.add_apply, Pi.zero_apply] at hval
  norm_num at hval

end Witness

end StochasticStateSpaceSection

end ProbabilityTheory
