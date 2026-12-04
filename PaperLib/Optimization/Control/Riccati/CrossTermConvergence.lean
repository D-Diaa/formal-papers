module

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Global DARE Value-Iteration Convergence, Kalman Duality, and Cross-Term Reduction

Extensions of infinite-horizon discrete-time algebraic Riccati equation (DARE) theory and
predictor Kalman filtering over $\mathbb{R}$, handling empty index types (`IsEmpty n`, `IsEmpty m`,
`IsEmpty p`) without extra hypotheses:

1. **Loewner squeeze and global DARE convergence from arbitrary $P_0 \succeq 0$**: matrix squeeze
   lemmas (`Matrix.tendsto_zero_of_posSemidef_sandwich`, `Matrix.tendsto_of_posSemidef_sandwich`),
   upper contraction from $P_0 \succeq P_\star$ without detectability, semidefinite-dominance
   existence (`Matrix.isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub`), and global
   convergence `Matrix.tendsto_riccatiIter_of_posSemidef` from every $P_0 \succeq 0$.
2. **Forward Kalman–Riccati transpose duality**: exact identities linking
   `ProbabilityTheory.kalmanCovarianceStep`, `ProbabilityTheory.predictorKalmanGain`, and
   time-invariant `ProbabilityTheory.predictorKalmanCovTV` to transposed `Matrix.riccatiStep`,
   `Matrix.lqrGain`, and `Matrix.riccatiIter`, plus global filter convergence.
3. **Generalized cross-term LQR and DARE reduction**: `Matrix.lqrGainCross`,
   `Matrix.riccatiStepCross`, `Matrix.riccatiIterCross`, and `Matrix.IsStabilizingCrossDARE` for
   stage cost $x^\top Q x + 2 x^\top S u + u^\top R u$, exact reduction to
   $(A - B R^{-1} S^\top, B, Q - S R^{-1} S^\top, R)$, completion of squares, existence,
   uniqueness, and global convergence, together with `Fin 2` sharpness and non-vacuity witnesses.

## Main declarations

- `Matrix.tendsto_zero_of_posSemidef_sandwich`, `Matrix.tendsto_of_posSemidef_sandwich`,
  `Matrix.tendsto_riccatiIter_of_isStabilizingDARE_of_posSemidef_sub`,
  `Matrix.tendsto_riccatiIter_of_isStabilizingDARE_of_loewnerLim_eq`,
  `Matrix.isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub`,
  `Matrix.existsUnique_isStabilizingDARE_of_posSemidef_sub`,
  `Matrix.tendsto_riccatiIter_of_isStabilizingDARE`, `Matrix.tendsto_riccatiIter_of_posSemidef`,
  `Matrix.isStabilizingDARE_loewnerLim_riccatiIter_of_posDef`,
  `Matrix.existsUnique_isStabilizingDARE_of_Q_posDef`, `Matrix.tendsto_riccatiIter_of_posDef_left`.
- `Matrix.kalmanCovarianceStep_eq_riccatiStep_transpose`,
  `Matrix.predictorKalmanGain_eq_transpose_lqrGain_transpose`,
  `Matrix.predictorKalmanCovTV_const_eq_riccatiIter_transpose`,
  `Matrix.tendsto_predictorKalmanCovTV_const_of_posSemidef`.
- `Matrix.lqrGainCross`, `Matrix.riccatiStepCross`, `Matrix.riccatiIterCross`,
  `Matrix.IsStabilizingCrossDARE`, `Matrix.isStabilizable_sub_mul_iff`,
  `Matrix.lqrGainCross_eq_lqrGain_add`, `Matrix.closedLoop_lqrGainCross_eq`,
  `Matrix.riccatiStepCross_eq_riccatiStep`, `Matrix.lqr_step_cross_completion_of_squares`,
  `Matrix.posSemidef_riccatiStepCross`, `Matrix.riccatiIterCross_eq_riccatiIter`,
  `Matrix.posSemidef_riccatiIterCross`, `Matrix.isStabilizingCrossDARE_iff_isStabilizingDARE`,
  `Matrix.eq_of_isStabilizingCrossDARE`,
  `Matrix.isStabilizingCrossDARE_loewnerLim_riccatiIterCross`,
  `Matrix.existsUnique_isStabilizingCrossDARE`, `Matrix.tendsto_riccatiIterCross_of_posSemidef`,
  `Matrix.tendsto_riccatiIterCross_of_isStabilizingCrossDARE`,
  `Matrix.existsUnique_isStabilizingCrossDARE_of_posDef`,
  `Matrix.tendsto_riccatiIterCross_of_posDef`.
- `Matrix.not_tendsto_riccatiIter_zero_of_not_isDetectable_fin_two`,
  `Matrix.isStabilizingCrossDARE_fin_two_witness`.
-/

public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### 1. Private positivity, spectral-bound, and Loewner order helpers -/

section PrivateHelpers

private lemma tendsto_matrix_iff_entry {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma posSemidef_abs_entry_le {n : Type*} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (i j : n) : |S i j| ≤ (S i i + S j j) / 2 := by
  have hsymm : S j i = S i j := by simpa using (hS.1.apply j i).symm
  have hquad : ∀ c : ℝ, 0 ≤ S i i + 2 * c * S i j + c ^ 2 * S j j := fun c ↦ by
    have hv := hS.2 (.single i 1 + .single j c)
    have hin : ∀ (a : n) (xa : ℝ),
        (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum (fun b xb ↦ star xa * S a b * xb) =
          xa * (S a i + c * S a j) := fun a xa ↦ by
      simp_rw [star_trivial, mul_assoc, ← Finsupp.mul_sum]
      rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
      simp [mul_comm c]
    have hsum : (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
        (fun a xa ↦ (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
          (fun b xb ↦ star xa * S a b * xb)) =
        (S i i + c * S i j) + c * (S j i + c * S j j) := by
      simp_rw [hin]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      simp
    rw [hsum, hsymm] at hv
    linarith [show c * c * S j j = c ^ 2 * S j j by ring]
  exact abs_le.mpr ⟨by linarith [hquad 1], by linarith [hquad (-1)]⟩

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma exists_pos_posSemidef_sub_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hR.isHermitian.isSymm.sub (isSymm_one.smul μ))) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma tendsto_conj_pow_zero_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (M : Matrix n n ℝ) :
    Tendsto (fun k : ℕ ↦ (Aᵀ ^ k) * M * (A ^ k)) atTop (𝓝 0) := by
  have hAt := hA.transpose; rw [isSchurStable_iff] at hA hAt; simpa using (hAt.mul_const M).mul hA

private lemma posSemidef_riccatiIter_sub_riccatiIter {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂₁ : (P₂ - P₁).PosSemidef)
    (k : ℕ) : (riccatiIter A B Q R P₂ k - riccatiIter A B Q R P₁ k).PosSemidef := by
  induction k with
  | zero => exact hP₂₁
  | succ k ih =>
    exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
      (posSemidef_riccatiIter A B hQ hR hP₁ k) ih

end PrivateHelpers

/-! ### 2. Loewner order squeeze and global DARE convergence from arbitrary $P_0 \succeq 0$ -/

section LoewnerSqueeze

variable {n : Type*}

/-- **Loewner squeeze to zero**: if $0 \preceq X_k \preceq Y_k$ for all $k \in \mathbb{N}$ and
$Y_k \to 0$ entrywise as $k \to \infty$, then $X_k \to 0$ entrywise. -/
theorem tendsto_zero_of_posSemidef_sandwich {X Y : ℕ → Matrix n n ℝ}
    (hX : ∀ k, (X k).PosSemidef) (hYX : ∀ k, (Y k - X k).PosSemidef)
    (hY : Tendsto Y atTop (𝓝 0)) : Tendsto X atTop (𝓝 0) := by
  rw [tendsto_matrix_iff_entry] at hY ⊢
  intro i j
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using ((hY i i).add (hY j j)).div_const 2)
  rw [Real.norm_eq_abs]
  have hdi : X k i i ≤ Y k i i := sub_nonneg.mp (hYX k).diag_nonneg
  have hdj : X k j j ≤ Y k j j := sub_nonneg.mp (hYX k).diag_nonneg
  exact (posSemidef_abs_entry_le (hX k) i j).trans (by linarith)

/-- **Two-sided Loewner sandwich convergence**: if $L_k \preceq X_k \preceq Z_k$ for all
$k \in \mathbb{N}$ and both $L_k \to M$ and $Z_k \to M$ entrywise, then $X_k \to M$ entrywise. -/
theorem tendsto_of_posSemidef_sandwich {L X Z : ℕ → Matrix n n ℝ} {M : Matrix n n ℝ}
    (hXL : ∀ k, (X k - L k).PosSemidef) (hZX : ∀ k, (Z k - X k).PosSemidef)
    (hL : Tendsto L atTop (𝓝 M)) (hZ : Tendsto Z atTop (𝓝 M)) :
    Tendsto X atTop (𝓝 M) := by
  have h0 : Tendsto (fun k ↦ X k - L k) atTop (𝓝 0) :=
    tendsto_zero_of_posSemidef_sandwich (Y := fun k ↦ Z k - L k) hXL
      (fun k ↦ by simpa [sub_sub_sub_cancel_right] using hZX k) (by simpa using hZ.sub hL)
  simpa using h0.add hL

end LoewnerSqueeze

section GlobalDAREConvergence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Upper contraction of Riccati value iteration above a stabilizing DARE root**: for any
stabilizing DARE solution $P_\star$ and any initial matrix $P_0$ with $P_0 - P_\star \succeq 0$,
`riccatiIter A B Q R P₀` converges entrywise to $P_\star$ (without requiring detectability). -/
theorem tendsto_riccatiIter_of_isStabilizingDARE_of_posSemidef_sub
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar P₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPstar : IsStabilizingDARE A B Q R Pstar)
    (hP₀ : (P₀ - Pstar).PosSemidef) :
    Tendsto (riccatiIter A B Q R P₀) atTop (𝓝 Pstar) := by
  obtain ⟨hPstar_psd, hdare, hF_stab⟩ := isStabilizingDARE_iff.mp hPstar
  set Kstar := lqrGain A B R Pstar
  set Fstar := A - B * Kstar
  have hstep_le : ∀ {P : Matrix n n ℝ}, (P - Pstar).PosSemidef →
      (Fstarᵀ * (P - Pstar) * Fstar - (riccatiStep A B Q R P - Pstar)).PosSemidef := by
    intro P hPP
    have hP_psd : P.PosSemidef := (add_sub_cancel Pstar P) ▸ hPstar_psd.add hPP
    have hjP := lqr_matrix_joseph_completion_of_squares A B hQ hR hP_psd Kstar
    have hjStar := riccatiStep_eq_joseph A B hQ hR hPstar_psd; rw [hdare] at hjStar
    have hdiff : Fstarᵀ * (P - Pstar) * Fstar - (riccatiStep A B Q R P - Pstar) =
        (Kstar - lqrGain A B R P)ᵀ * lqrControlHessian B R P * (Kstar - lqrGain A B R P) := by
      nth_rw 2 [hjStar]
      rw [Matrix.mul_sub Fstarᵀ P Pstar, Matrix.sub_mul, eq_sub_of_add_eq' hjP.symm]
      dsimp only [Fstar, Kstar]; abel
    rw [hdiff]
    exact posSemidef_transpose_mul_mul (Kstar - lqrGain A B R P)
      (posDef_lqrControlHessian B hR hP_psd).posSemidef
  have hiter_lo : ∀ k : ℕ, (riccatiIter A B Q R P₀ k - Pstar).PosSemidef := fun k ↦ by
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [riccatiIter_succ, ← hdare]
      exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR hPstar_psd ih
  have hiter_hi : ∀ k : ℕ,
      ((Fstarᵀ ^ k) * (P₀ - Pstar) * (Fstar ^ k) -
        (riccatiIter A B Q R P₀ k - Pstar)).PosSemidef := fun k ↦ by
    induction k with
    | zero => simp [PosSemidef.zero]
    | succ k ih =>
      rw [riccatiIter_succ]
      have hconj : (Fstarᵀ * ((Fstarᵀ ^ k) * (P₀ - Pstar) * (Fstar ^ k)) * Fstar -
          Fstarᵀ * (riccatiIter A B Q R P₀ k - Pstar) * Fstar).PosSemidef := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]; exact posSemidef_transpose_mul_mul Fstar ih
      have hpow : Fstarᵀ * ((Fstarᵀ ^ k) * (P₀ - Pstar) * (Fstar ^ k)) * Fstar =
          (Fstarᵀ ^ (k + 1)) * (P₀ - Pstar) * (Fstar ^ (k + 1)) := by
        rw [pow_succ' Fstarᵀ k, pow_succ Fstar k]; simp only [Matrix.mul_assoc]
      rw [hpow] at hconj
      simpa [sub_add_sub_cancel] using hconj.add (hstep_le (hiter_lo k))
  have hlim_sub : Tendsto (fun k ↦ riccatiIter A B Q R P₀ k - Pstar) atTop (𝓝 0) :=
    tendsto_zero_of_posSemidef_sandwich hiter_lo hiter_hi
      (tendsto_conj_pow_zero_of_isSchurStable hF_stab (P₀ - Pstar))
  simpa using hlim_sub.add (tendsto_const_nhds (x := Pstar))

/-- Whenever $P_\star$ is a stabilizing DARE solution coinciding with the zero-initialized limit
`loewnerLim (riccatiIter A B Q R 0)`, backward Riccati iteration converges to $P_\star$ from every
positive-semidefinite initial matrix $P_0 \succeq 0$. -/
theorem tendsto_riccatiIter_of_isStabilizingDARE_of_loewnerLim_eq
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar P₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPstar : IsStabilizingDARE A B Q R Pstar)
    (hmin : loewnerLim (riccatiIter A B Q R 0) = Pstar) (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIter A B Q R P₀) atTop (𝓝 Pstar) := by
  have hstab : IsStabilizable A B := ⟨lqrGain A B R Pstar, (isStabilizingDARE_iff.mp hPstar).2.2⟩
  refine tendsto_of_posSemidef_sandwich
    (L := riccatiIter A B Q R 0) (Z := riccatiIter A B Q R (P₀ + Pstar))
    (posSemidef_riccatiIter_sub_riccatiIter A B hQ hR PosSemidef.zero (by simpa using hP₀))
    (posSemidef_riccatiIter_sub_riccatiIter A B hQ hR hP₀
      (by simpa using (isStabilizingDARE_iff.mp hPstar).1))
    (hmin ▸ tendsto_riccatiIter_zero hQ hR hstab)
    (tendsto_riccatiIter_of_isStabilizingDARE_of_posSemidef_sub hQ hR hPstar (by simpa using hP₀))

/-- **Stabilizing DARE existence under semidefinite output dominance**: if $Q - C^\top C \succeq 0$,
$R \succ 0$, `(A, B)` is stabilizable, and `(A, C)` is detectable, then
`loewnerLim (riccatiIter A B Q R 0)` satisfies `IsStabilizingDARE A B Q R`. -/
theorem isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ}
    (hQC : (Q - Cᵀ * C).PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    IsStabilizingDARE A B Q R (loewnerLim (riccatiIter A B Q R 0)) := by
  have hQ : Q.PosSemidef :=
    (add_sub_cancel (Cᵀ * C) Q) ▸ (posSemidef_transpose_mul_self C).add hQC
  set Pstar := loewnerLim (riccatiIter A B Q R 0)
  obtain ⟨hPstar_psd, hdare⟩ := riccatiStep_loewnerLim_riccatiIter hQ hR hstab
  rw [isStabilizingDARE_iff]; refine ⟨hPstar_psd, hdare, ?_⟩
  set Kstar := lqrGain A B R Pstar
  set Astar := A - B * Kstar
  have hstein := steinLinearMap_of_dare hQ hR hPstar_psd hdare
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  have hDTD : (fromRows C (√μ • Kstar))ᵀ * fromRows C (√μ • Kstar) =
      Cᵀ * C + μ • (Kstarᵀ * Kstar) := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hsteinD : (steinLinearMap Astar Pstar -
      (fromRows C (√μ • Kstar))ᵀ * fromRows C (√μ • Kstar)).PosSemidef := by
    have hdiff : steinLinearMap Astar Pstar -
        (fromRows C (√μ • Kstar))ᵀ * fromRows C (√μ • Kstar) =
        (Q - Cᵀ * C) + Kstarᵀ * (R - μ • 1) * Kstar := by
      rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]; abel
    rw [hdiff]; exact hQC.add (posSemidef_transpose_mul_mul Kstar hRμ)
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
  have hdetD : IsDetectable Astar (fromRows C (√μ • Kstar)) := by
    rw [isDetectable_iff]; refine ⟨fromCols L (-(√μ)⁻¹ • B), ?_⟩
    have hLD : fromCols L (-(√μ)⁻¹ • B) * fromRows C (√μ • Kstar) = L * C - B * Kstar := by
      rw [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    rwa [show Astar - fromCols L (-(√μ)⁻¹ • B) * fromRows C (√μ • Kstar) = A - L * C by
      rw [hLD]; dsimp only [Astar]; abel]
  exact isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hPstar_psd hsteinD hdetD

/-- **Existence and uniqueness of the stabilizing DARE solution** under $Q - C^\top C \succeq 0$,
$R \succ 0$, `IsStabilizable A B`, and `IsDetectable A C`. -/
theorem existsUnique_isStabilizingDARE_of_posSemidef_sub [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ}
    (hQC : (Q - Cᵀ * C).PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    ∃! P : Matrix n n ℝ, IsStabilizingDARE A B Q R P := by
  have hQ : Q.PosSemidef :=
    (add_sub_cancel (Cᵀ * C) Q) ▸ (posSemidef_transpose_mul_self C).add hQC
  have hex := isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub hQC hR hstab hdet
  exact ⟨loewnerLim (riccatiIter A B Q R 0), hex, fun _ hP ↦ eq_of_isStabilizingDARE hQ hR hP hex⟩

/-- **Global DARE value-iteration convergence to a stabilizing solution**: if
$Q - C^\top C \succeq 0$, $R \succ 0$, `(A, C)` is detectable, $P_\star$ satisfies
`IsStabilizingDARE A B Q R Pstar`, and $P_0 \succeq 0$, then `riccatiIter A B Q R P₀` converges
entrywise to $P_\star$. -/
theorem tendsto_riccatiIter_of_isStabilizingDARE [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {Pstar P₀ : Matrix n n ℝ}
    (hQC : (Q - Cᵀ * C).PosSemidef) (hR : R.PosDef) (hdet : IsDetectable A C)
    (hPstar : IsStabilizingDARE A B Q R Pstar) (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIter A B Q R P₀) atTop (𝓝 Pstar) := by
  have hQ : Q.PosSemidef :=
    (add_sub_cancel (Cᵀ * C) Q) ▸ (posSemidef_transpose_mul_self C).add hQC
  have hstab : IsStabilizable A B := ⟨lqrGain A B R Pstar, (isStabilizingDARE_iff.mp hPstar).2.2⟩
  have hmin := isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub hQC hR hstab hdet
  exact tendsto_riccatiIter_of_isStabilizingDARE_of_loewnerLim_eq hQ hR hPstar
    (eq_of_isStabilizingDARE hQ hR hmin hPstar) hP₀

/-- **Global DARE convergence from any positive-semidefinite initial matrix**: under $R \succ 0$,
`IsStabilizable A B`, and `IsDetectable A C`, `riccatiIter A B (Cᵀ * C) R P₀` converges entrywise
to `loewnerLim (riccatiIter A B (Cᵀ * C) R 0)` for every $P_0 \succeq 0$. -/
theorem tendsto_riccatiIter_of_posSemidef [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {P₀ : Matrix n n ℝ}
    (hR : R.PosDef) (hstab : IsStabilizable A B) (hdet : IsDetectable A C)
    (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIter A B (Cᵀ * C) R P₀) atTop
      (𝓝 (loewnerLim (riccatiIter A B (Cᵀ * C) R 0))) :=
  tendsto_riccatiIter_of_isStabilizingDARE (by simp [PosSemidef.zero]) hR hdet
    (isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet) hP₀

/-- When $Q \succ 0$ is strictly positive definite, $R \succ 0$, and `(A, B)` is stabilizable,
`loewnerLim (riccatiIter A B Q R 0)` automatically satisfies `IsStabilizingDARE A B Q R` without
any separate detectability hypothesis. -/
theorem isStabilizingDARE_loewnerLim_riccatiIter_of_posDef
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    IsStabilizingDARE A B Q R (loewnerLim (riccatiIter A B Q R 0)) := by
  obtain ⟨μ, hμ_pos, hQμ⟩ := exists_pos_posSemidef_sub_smul_one hQ
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  let C : Matrix n n ℝ := √μ • 1
  have hCTC : Cᵀ * C = μ • (1 : Matrix n n ℝ) := by
    dsimp only [C]; rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hdet : IsDetectable A C := by
    rw [isDetectable_iff]; refine ⟨(√μ)⁻¹ • A, ?_⟩
    have hLC : ((√μ)⁻¹ • A) * C = A := by
      dsimp only [C]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hsqrt_ne, one_smul]
    rw [hLC, sub_self]; exact isSchurStable_zero
  exact isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub (hCTC ▸ hQμ) hR hstab hdet

/-- Existence and uniqueness of the stabilizing DARE solution when $Q \succ 0$, $R \succ 0$, and
`(A, B)` is stabilizable. -/
theorem existsUnique_isStabilizingDARE_of_Q_posDef
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    ∃! P : Matrix n n ℝ, IsStabilizingDARE A B Q R P :=
  ⟨loewnerLim (riccatiIter A B Q R 0),
    isStabilizingDARE_loewnerLim_riccatiIter_of_posDef hQ hR hstab,
    fun _ hP ↦ eq_of_isStabilizingDARE hQ.posSemidef hR hP
      (isStabilizingDARE_loewnerLim_riccatiIter_of_posDef hQ hR hstab)⟩

/-- Global DARE convergence from any $P_0 \succeq 0$ when $Q \succ 0$, $R \succ 0$, and `(A, B)` is
stabilizable. -/
theorem tendsto_riccatiIter_of_posDef_left
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P₀ : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B) (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIter A B Q R P₀) atTop (𝓝 (loewnerLim (riccatiIter A B Q R 0))) :=
  tendsto_riccatiIter_of_isStabilizingDARE_of_loewnerLim_eq hQ.posSemidef hR
    (isStabilizingDARE_loewnerLim_riccatiIter_of_posDef hQ hR hstab) rfl hP₀

end GlobalDAREConvergence

/-! ### 3. Forward Kalman–Riccati transpose duality and global covariance convergence -/

section KalmanTransposeDuality

variable {n p q : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- **Exact Kalman–Riccati transpose duality**: the forward Kalman error-covariance operator
`ProbabilityTheory.kalmanCovarianceStep F H Q R P` equals `Matrix.riccatiStep Fᵀ Hᵀ Q R P`
identically for all matrices $F, H, Q, R, P$. -/
theorem kalmanCovarianceStep_eq_riccatiStep_transpose (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (P : Matrix n n ℝ) :
    ProbabilityTheory.kalmanCovarianceStep F H Q R P = riccatiStep Fᵀ Hᵀ Q R P := by
  rw [ProbabilityTheory.kalmanCovarianceStep_def, riccatiStep_def, lqrControlHessian_def]
  simp only [transpose_transpose, Matrix.mul_assoc]
  rw [add_comm R, add_comm Q]

/-- **Predictor Kalman gain vs. LQR gain duality**: for symmetric $P$ and $R$,
`ProbabilityTheory.predictorKalmanGain F H R P` equals `(Matrix.lqrGain Fᵀ Hᵀ R P)ᵀ`. -/
theorem predictorKalmanGain_eq_transpose_lqrGain_transpose (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    {R : Matrix p p ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.IsSymm) :
    ProbabilityTheory.predictorKalmanGain F H R P = (lqrGain Fᵀ Hᵀ R P)ᵀ := by
  have hH_symm : (lqrControlHessian Hᵀ R P).IsSymm := isSymm_lqrControlHessian Hᵀ hR hP
  rw [ProbabilityTheory.predictorKalmanGain_def, ProbabilityTheory.kalmanFilterGain_def,
    lqrGain_def, Matrix.transpose_mul, hH_symm.inv.eq, lqrControlHessian_def]
  simp only [Matrix.transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  rw [add_comm R]

/-- Time-invariant forward predictor Kalman covariance recursion coincides at every step with
transposed Riccati iteration `Matrix.riccatiIter Fᵀ Hᵀ Q R P₀`. -/
theorem predictorKalmanCovTV_const_eq_riccatiIter_transpose (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    ProbabilityTheory.predictorKalmanCovTV (fun _ ↦ F) (fun _ ↦ H) (fun _ ↦ Q) (fun _ ↦ R) P₀ k =
      riccatiIter Fᵀ Hᵀ Q R P₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ProbabilityTheory.predictorKalmanCovTV_succ, ih,
      kalmanCovarianceStep_eq_riccatiStep_transpose, riccatiIter_succ]

/-- **Global forward Kalman covariance convergence**: if $R \succ 0$, `(F, H)` is detectable,
`(F, G)` is stabilizable, and $P_0 \succeq 0$, then the time-invariant predictor Kalman covariance
sequence initialized at $P_0$ converges entrywise to the unique stabilizing DARE limit
`loewnerLim (riccatiIter Fᵀ Hᵀ (G * Gᵀ) R 0)`. -/
theorem tendsto_predictorKalmanCovTV_const_of_posSemidef [DecidableEq n] [Fintype q]
    {F : Matrix n n ℝ} {G : Matrix n q ℝ} {H : Matrix p n ℝ} {R : Matrix p p ℝ}
    {P₀ : Matrix n n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable F H) (hstab : IsStabilizable F G)
    (hP₀ : P₀.PosSemidef) :
    Tendsto
      (ProbabilityTheory.predictorKalmanCovTV (fun _ ↦ F) (fun _ ↦ H)
        (fun _ ↦ G * Gᵀ) (fun _ ↦ R) P₀)
      atTop (𝓝 (loewnerLim (riccatiIter Fᵀ Hᵀ (G * Gᵀ) R 0))) := by
  rw [funext (predictorKalmanCovTV_const_eq_riccatiIter_transpose F H (G * Gᵀ) R P₀),
    show G * Gᵀ = (Gᵀ)ᵀ * Gᵀ by rw [transpose_transpose]]
  exact tendsto_riccatiIter_of_posSemidef hR
    (isDetectable_iff_isStabilizable_transpose.mp hdet)
    (isStabilizable_iff_isDetectable_transpose.mp hstab) hP₀

end KalmanTransposeDuality

/-! ### 4. Generalized cross-term LQR operators and algebraic reduction -/

section CrossTermDefinitions

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Cross-term Kalman–LQR feedback gain**
$K^\star_S(A, B, R, S, P) = (R + B^\top P B)^{-1} (B^\top P A + S^\top)$ associated with stage cost
$x^\top Q x + 2 x^\top S u + u^\top R u$. -/
noncomputable def lqrGainCross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A + Sᵀ)

/-- Definitional formula for `Matrix.lqrGainCross`. -/
theorem lqrGainCross_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) :
    lqrGainCross A B R S P = (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A + Sᵀ) := by rfl

@[simp, grind =]
lemma lqrGainCross_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) (i : m) (j : n) :
    lqrGainCross A B R S P i j =
      ((lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A + Sᵀ)) i j := by rfl

@[simp, grind =]
lemma lqrGainCross_zero [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : lqrGainCross A B R 0 P = lqrGain A B R P := by
  simp [lqrGainCross_def, lqrGain_def]

/-- **Cross-term discrete-time Riccati operator**
$\mathcal{T}_{A, B, Q, R, S}(P) = Q + A^\top P A -
(A^\top P B + S)(R + B^\top P B)^{-1}(B^\top P A + S^\top)$. -/
noncomputable def riccatiStepCross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + Aᵀ * P * A - (Aᵀ * P * B + S) * (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A + Sᵀ)

/-- Definitional formula for `Matrix.riccatiStepCross`. -/
theorem riccatiStepCross_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) :
    riccatiStepCross A B Q R S P =
      Q + Aᵀ * P * A - (Aᵀ * P * B + S) * (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A + Sᵀ) := by
  rfl

@[simp, grind =]
lemma riccatiStepCross_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) (i j : n) :
    riccatiStepCross A B Q R S P i j =
      (Q + Aᵀ * P * A -
        (Aᵀ * P * B + S) * (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A + Sᵀ)) i j := by rfl

@[simp, grind =]
lemma riccatiStepCross_zero [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    riccatiStepCross A B Q R 0 P = riccatiStep A B Q R P := by
  simp [riccatiStepCross_def, riccatiStep_def]

/-- `Matrix.riccatiStepCross` preserves matrix symmetry whenever $Q$, $R$, and $P$ are symmetric. -/
theorem isSymm_riccatiStepCross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) :
    (riccatiStepCross A B Q R S P).IsSymm := by
  rw [riccatiStepCross_def]
  refine (hQ.add (isSymm_transpose_mul_mul A hP)).sub ?_
  have htr : (Bᵀ * P * A + Sᵀ)ᵀ = Aᵀ * P * B + S := by
    rw [transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      transpose_transpose, hP.eq, ← Matrix.mul_assoc]
  rw [← htr]
  exact isSymm_transpose_mul_mul (Bᵀ * P * A + Sᵀ) (isSymm_lqrControlHessian B hR hP).inv

/-- **Backward cross-term Riccati value iteration** initialized at `Pf`:
$P^{(0)} = P_f$ and $P^{(k + 1)} = \mathcal{T}_{A, B, Q, R, S}(P^{(k)})$. -/
noncomputable def riccatiIterCross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (Pf : Matrix n n ℝ) :
    ℕ → Matrix n n ℝ :=
  Nat.rec Pf (fun _ Pk ↦ riccatiStepCross A B Q R S Pk)

/-- Structural recursion characterization of `Matrix.riccatiIterCross`. -/
theorem riccatiIterCross_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (Pf : Matrix n n ℝ) :
    riccatiIterCross A B Q R S Pf = Nat.rec Pf (fun _ Pk ↦ riccatiStepCross A B Q R S Pk) := by rfl

@[simp, grind =]
lemma riccatiIterCross_zero [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (Pf : Matrix n n ℝ) :
    riccatiIterCross A B Q R S Pf 0 = Pf := by rfl

@[simp, grind =]
lemma riccatiIterCross_succ [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (Pf : Matrix n n ℝ) (k : ℕ) :
    riccatiIterCross A B Q R S Pf (k + 1) =
      riccatiStepCross A B Q R S (riccatiIterCross A B Q R S Pf k) := by rfl

/-- At zero cross-term $S = 0$, `Matrix.riccatiIterCross` agrees with `Matrix.riccatiIter`. -/
theorem riccatiIterCross_zero_cross [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) :
    riccatiIterCross A B Q R 0 Pf = riccatiIter A B Q R Pf := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => rw [riccatiIterCross_succ, ih, riccatiStepCross_zero, riccatiIter_succ]

/-- A matrix `P : Matrix n n ℝ` is a **stabilizing cross-term DARE solution** for
`(A, B, Q, R, S)` if `P.PosSemidef`, `riccatiStepCross A B Q R S P = P`, and the closed-loop matrix
`A - B * lqrGainCross A B R S P` is Schur stable. -/
def IsStabilizingCrossDARE [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ) (P : Matrix n n ℝ) : Prop :=
  P.PosSemidef ∧ riccatiStepCross A B Q R S P = P ∧
    (A - B * lqrGainCross A B R S P).IsSchurStable

/-- Definitional unfolding of `Matrix.IsStabilizingCrossDARE`. -/
theorem isStabilizingCrossDARE_def [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S : Matrix n m ℝ)
    (P : Matrix n n ℝ) :
    IsStabilizingCrossDARE A B Q R S P =
      (P.PosSemidef ∧ riccatiStepCross A B Q R S P = P ∧
        (A - B * lqrGainCross A B R S P).IsSchurStable) := by rfl

@[simp, grind =]
lemma isStabilizingCrossDARE_iff [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S : Matrix n m ℝ}
    {P : Matrix n n ℝ} :
    IsStabilizingCrossDARE A B Q R S P ↔
      P.PosSemidef ∧ riccatiStepCross A B Q R S P = P ∧
        (A - B * lqrGainCross A B R S P).IsSchurStable := by rfl

/-- At zero cross-term $S = 0$, `Matrix.IsStabilizingCrossDARE` coincides with
`Matrix.IsStabilizingDARE`. -/
theorem isStabilizingCrossDARE_zero_iff [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ} :
    IsStabilizingCrossDARE A B Q R 0 P ↔ IsStabilizingDARE A B Q R P := by
  simp [isStabilizingCrossDARE_iff, isStabilizingDARE_iff]

/-- State-feedback shift invariance of stabilizability: `(A - B * M, B)` is stabilizable if and
only if `(A, B)` is stabilizable. -/
theorem isStabilizable_sub_mul_iff [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (M : Matrix m n ℝ) : IsStabilizable (A - B * M) B ↔ IsStabilizable A B := by
  simp only [isStabilizable_iff]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨M + K, by rwa [Matrix.mul_add, ← sub_sub]⟩,
    fun ⟨K, hK⟩ ↦ ⟨K - M, by rwa [Matrix.mul_sub, sub_sub_sub_cancel_right]⟩⟩

end CrossTermDefinitions

/-! ### 5. Exact reduction to cross-term-free DARE, completion of squares, and convergence -/

section CrossTermReduction

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Algebraic cross-term gain decomposition under `IsUnit R` and
`IsUnit (lqrControlHessian B R P)`:
$K^\star_S(A, B, R, S, P) = K^\star(A - B R^{-1} S^\top, B, R, P) + R^{-1} S^\top$. -/
theorem lqrGainCross_eq_lqrGain_add_of_isUnit (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : IsUnit R) (hH : IsUnit (lqrControlHessian B R P)) :
    lqrGainCross A B R S P = lqrGain (A - B * R⁻¹ * Sᵀ) B R P + R⁻¹ * Sᵀ := by
  set H := lqrControlHessian B R P
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H ((isUnit_iff_isUnit_det _).mp hH)
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det _).mp hR)
  have hshift : R⁻¹ * Sᵀ = H⁻¹ * (H * (R⁻¹ * Sᵀ)) := by
    rw [← Matrix.mul_assoc H⁻¹ H, hHinv, Matrix.one_mul]
  rw [lqrGainCross_def, lqrGain_def, hshift, ← Matrix.mul_add]; congr 1
  dsimp only [H]
  rw [lqrControlHessian_def, Matrix.mul_sub, Matrix.add_mul, ← Matrix.mul_assoc R R⁻¹ Sᵀ, hRinv,
    Matrix.one_mul]
  simp only [Matrix.mul_assoc]; abel

/-- **Cross-term gain shift identity**: when $R \succ 0$ and $P \succeq 0$,
$K^\star_S(A, B, R, S, P) = K^\star(A - B R^{-1} S^\top, B, R, P) + R^{-1} S^\top$. -/
theorem lqrGainCross_eq_lqrGain_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    lqrGainCross A B R S P = lqrGain (A - B * R⁻¹ * Sᵀ) B R P + R⁻¹ * Sᵀ :=
  lqrGainCross_eq_lqrGain_add_of_isUnit A B S hR.isUnit (isUnit_lqrControlHessian B hR hP)

/-- Closed-loop transition matrix invariance under cross-term shift when `R` and
`lqrControlHessian B R P` are invertible. -/
theorem closedLoop_lqrGainCross_eq_of_isUnit (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : IsUnit R) (hH : IsUnit (lqrControlHessian B R P)) :
    A - B * lqrGainCross A B R S P =
      (A - B * R⁻¹ * Sᵀ) - B * lqrGain (A - B * R⁻¹ * Sᵀ) B R P := by
  rw [lqrGainCross_eq_lqrGain_add_of_isUnit A B S hR hH, Matrix.mul_add,
    ← Matrix.mul_assoc B R⁻¹ Sᵀ]; abel

/-- **Closed-loop transition matrix invariance** under cross-term reduction for $R \succ 0$ and
$P \succeq 0$. -/
theorem closedLoop_lqrGainCross_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    A - B * lqrGainCross A B R S P =
      (A - B * R⁻¹ * Sᵀ) - B * lqrGain (A - B * R⁻¹ * Sᵀ) B R P :=
  closedLoop_lqrGainCross_eq_of_isUnit A B S hR.isUnit (isUnit_lqrControlHessian B hR hP)

/-- Algebraic cross-term Riccati-step reduction when `R` is symmetric invertible and
`lqrControlHessian B R P` is invertible:
$\mathcal{T}_{A, B, Q, R, S}(P) =
\mathcal{T}_{A - B R^{-1} S^\top, B, Q - S R^{-1} S^\top, R}(P)$. -/
theorem riccatiStepCross_eq_riccatiStep_of_isUnit (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (S : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR_symm : R.IsSymm) (hR : IsUnit R) (hH : IsUnit (lqrControlHessian B R P)) :
    riccatiStepCross A B Q R S P =
      riccatiStep (A - B * R⁻¹ * Sᵀ) B (Q - S * R⁻¹ * Sᵀ) R P := by
  set H := lqrControlHessian B R P
  set ML := Aᵀ * P * B + S; set MR := Bᵀ * P * A + Sᵀ
  have hH_mul_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H ((isUnit_iff_isUnit_det _).mp hH)
  have hH_inv_mul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H ((isUnit_iff_isUnit_det _).mp hH)
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det _).mp hR)
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((isUnit_iff_isUnit_det _).mp hR)
  have hAS_tr : (A - B * R⁻¹ * Sᵀ)ᵀ = Aᵀ - S * R⁻¹ * Bᵀ := by
    rw [transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hR_symm.inv.eq, Matrix.mul_assoc]
  have hL : (A - B * R⁻¹ * Sᵀ)ᵀ * P * B = ML - S * R⁻¹ * H := by
    rw [hAS_tr]; dsimp only [ML, H]
    rw [lqrControlHessian_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_add,
      show S * R⁻¹ * R = S by rw [Matrix.mul_assoc, hR_inv_mul, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]; abel
  have hR_side : Bᵀ * P * (A - B * R⁻¹ * Sᵀ) = MR - H * R⁻¹ * Sᵀ := by
    dsimp only [MR, H]
    rw [lqrControlHessian_def, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul,
      show R * R⁻¹ * Sᵀ = Sᵀ by rw [hR_mul_inv, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]; abel
  have hquad : (ML - S * R⁻¹ * H) * H⁻¹ * (MR - H * R⁻¹ * Sᵀ) =
      ML * H⁻¹ * MR - Aᵀ * P * B * (R⁻¹ * Sᵀ) - S * (R⁻¹ * (Bᵀ * P * A)) +
        S * (R⁻¹ * (Bᵀ * P * (B * (R⁻¹ * Sᵀ)))) - S * (R⁻¹ * Sᵀ) := by
    have h1 : (ML - S * R⁻¹ * H) * H⁻¹ = ML * H⁻¹ - S * R⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (S * R⁻¹) H H⁻¹, hH_mul_inv, Matrix.mul_one]
    have h2 : ML * H⁻¹ * (H * R⁻¹ * Sᵀ) = ML * (R⁻¹ * Sᵀ) := by
      calc ML * H⁻¹ * (H * R⁻¹ * Sᵀ)
          = ML * (H⁻¹ * H) * (R⁻¹ * Sᵀ) := by simp only [Matrix.mul_assoc]
        _ = ML * (R⁻¹ * Sᵀ) := by rw [hH_inv_mul, Matrix.mul_one]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h2]
    dsimp only [ML, MR, H]; rw [lqrControlHessian_def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [show R⁻¹ * (R * (R⁻¹ * Sᵀ)) = R⁻¹ * Sᵀ by
      rw [← Matrix.mul_assoc R R⁻¹ Sᵀ, hR_mul_inv, Matrix.one_mul]]; abel
  rw [riccatiStepCross_def, riccatiStep_def]
  change Q + Aᵀ * P * A - ML * H⁻¹ * MR =
    Q - S * R⁻¹ * Sᵀ + (A - B * R⁻¹ * Sᵀ)ᵀ * P * (A - B * R⁻¹ * Sᵀ) -
      (A - B * R⁻¹ * Sᵀ)ᵀ * P * B * H⁻¹ * (Bᵀ * P * (A - B * R⁻¹ * Sᵀ))
  rw [hL, hR_side, hquad, hAS_tr]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **Exact cross-term Riccati-step reduction**: when $R \succ 0$ and $P \succeq 0$,
$\mathcal{T}_{A, B, Q, R, S}(P) =
\mathcal{T}_{A - B R^{-1} S^\top, B, Q - S R^{-1} S^\top, R}(P)$. -/
theorem riccatiStepCross_eq_riccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (S : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) :
    riccatiStepCross A B Q R S P =
      riccatiStep (A - B * R⁻¹ * Sᵀ) B (Q - S * R⁻¹ * Sᵀ) R P :=
  riccatiStepCross_eq_riccatiStep_of_isUnit A B Q S hR.isHermitian.isSymm hR.isUnit
    (isUnit_lqrControlHessian B hR hP)

/-- **Vector single-step cross-term LQR completion of squares**: for $R \succ 0$ and $P \succeq 0$,
$x \cdot Q x + 2 (x \cdot S u) + u \cdot R u + (A x + B u) \cdot P (A x + B u) =
x \cdot \mathcal{T}_S(P) x + (u + K^\star_S x) \cdot (R + B^\top P B) (u + K^\star_S x)$. -/
theorem lqr_step_cross_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (S : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (riccatiStepCross A B Q R S P *ᵥ x) +
        (u + lqrGainCross A B R S P *ᵥ x) ⬝ᵥ
          (lqrControlHessian B R P *ᵥ (u + lqrGainCross A B R S P *ᵥ x)) := by
  have hR_symm : R.IsSymm := hR.isHermitian.isSymm
  have hR_mul_inv : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det _).mp hR.isUnit)
  set w : m → ℝ := (R⁻¹ * Sᵀ) *ᵥ x
  have hstep := lqr_step_completion_of_squares (A - B * R⁻¹ * Sᵀ) B (Q - S * R⁻¹ * Sᵀ)
    hR hP x (u + w)
  have hstate : (A - B * R⁻¹ * Sᵀ) *ᵥ x + B *ᵥ (u + w) = A *ᵥ x + B *ᵥ u := by
    dsimp only [w]; rw [sub_mulVec, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc B R⁻¹ Sᵀ]; abel
  have hctrl : (u + w) + lqrGain (A - B * R⁻¹ * Sᵀ) B R P *ᵥ x =
      u + lqrGainCross A B R S P *ᵥ x := by
    dsimp only [w]; rw [lqrGainCross_eq_lqrGain_add A B S hR hP, add_mulVec]; abel
  have hRw : R *ᵥ w = Sᵀ *ᵥ x := by
    dsimp only [w]; rw [mulVec_mulVec, ← Matrix.mul_assoc R R⁻¹ Sᵀ, hR_mul_inv, Matrix.one_mul]
  have hcross1 : u ⬝ᵥ (Sᵀ *ᵥ x) = x ⬝ᵥ (S *ᵥ u) := by
    rw [dotProduct_mulVec u Sᵀ x, vecMul_transpose, dotProduct_comm]
  have hwRu : w ⬝ᵥ (R *ᵥ u) = x ⬝ᵥ (S *ᵥ u) := by
    rw [dotProduct_mulVec w R u, ← mulVec_transpose R w, hR_symm.eq, hRw, dotProduct_comm, hcross1]
  have hcross2 : w ⬝ᵥ (Sᵀ *ᵥ x) = x ⬝ᵥ ((S * R⁻¹ * Sᵀ) *ᵥ x) := by
    rw [Matrix.mul_assoc S R⁻¹ Sᵀ, ← mulVec_mulVec x S (R⁻¹ * Sᵀ),
      dotProduct_mulVec x S w, ← mulVec_transpose S x, dotProduct_comm]
  have hstage : x ⬝ᵥ ((Q - S * R⁻¹ * Sᵀ) *ᵥ x) + (u + w) ⬝ᵥ (R *ᵥ (u + w)) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, sub_mulVec, dotProduct_sub,
      hRw, hcross1, hwRu, hcross2]; ring
  rw [hstate, hctrl, ← riccatiStepCross_eq_riccatiStep A B Q S hR hP, hstage] at hstep
  exact hstep

/-- Positive semidefiniteness of `Matrix.riccatiStepCross` when $Q - S R^{-1} S^\top \succeq 0$,
$R \succ 0$, and $P \succeq 0$. -/
theorem posSemidef_riccatiStepCross (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S : Matrix n m ℝ} {P : Matrix n n ℝ}
    (hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (riccatiStepCross A B Q R S P).PosSemidef := by
  rw [riccatiStepCross_eq_riccatiStep A B Q S hR hP]
  exact posSemidef_riccatiStep (A - B * R⁻¹ * Sᵀ) B hQS hR hP

/-- **Exact iteration equivalence** between `Matrix.riccatiIterCross` and cross-term-free
`Matrix.riccatiIter` when $Q - S R^{-1} S^\top \succeq 0$, $R \succ 0$, and $P_0 \succeq 0$. -/
theorem riccatiIterCross_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S : Matrix n m ℝ} {P₀ : Matrix n n ℝ}
    (hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    riccatiIterCross A B Q R S P₀ k =
      riccatiIter (A - B * R⁻¹ * Sᵀ) B (Q - S * R⁻¹ * Sᵀ) R P₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [riccatiIterCross_succ, ih,
      riccatiStepCross_eq_riccatiStep A B Q S hR (posSemidef_riccatiIter _ B hQS hR hP₀ k),
      riccatiIter_succ]

/-- Every cross-term Riccati iterate `riccatiIterCross A B Q R S P₀ k` is positive semidefinite
when $Q - S R^{-1} S^\top \succeq 0$, $R \succ 0$, and $P_0 \succeq 0$. -/
theorem posSemidef_riccatiIterCross (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S : Matrix n m ℝ} {P₀ : Matrix n n ℝ}
    (hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (riccatiIterCross A B Q R S P₀ k).PosSemidef := by
  rw [riccatiIterCross_eq_riccatiIter A B hQS hR hP₀ k]
  exact posSemidef_riccatiIter (A - B * R⁻¹ * Sᵀ) B hQS hR hP₀ k

/-- **Stabilizing cross-term DARE reduction equivalence**: for $R \succ 0$, `P` satisfies
`IsStabilizingCrossDARE A B Q R S P` if and only if `P` satisfies
`IsStabilizingDARE (A - B * R⁻¹ * Sᵀ) B (Q - S * R⁻¹ * Sᵀ) R P`. -/
theorem isStabilizingCrossDARE_iff_isStabilizingDARE [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) :
    IsStabilizingCrossDARE A B Q R S P ↔
      IsStabilizingDARE (A - B * R⁻¹ * Sᵀ) B (Q - S * R⁻¹ * Sᵀ) R P := by
  simp only [isStabilizingCrossDARE_iff, isStabilizingDARE_iff]
  refine ⟨fun ⟨hP, hdare, hstab⟩ ↦ ⟨hP, ?_, ?_⟩, fun ⟨hP, hdare, hstab⟩ ↦ ⟨hP, ?_, ?_⟩⟩
  · rwa [← riccatiStepCross_eq_riccatiStep A B Q S hR hP]
  · rwa [← closedLoop_lqrGainCross_eq A B S hR hP]
  · rwa [riccatiStepCross_eq_riccatiStep A B Q S hR hP]
  · rwa [closedLoop_lqrGainCross_eq A B S hR hP]

end CrossTermReduction

section CrossTermExistenceAndConvergence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Uniqueness of stabilizing cross-term DARE solutions** when $Q - S R^{-1} S^\top \succeq 0$
and $R \succ 0$. -/
theorem eq_of_isStabilizingCrossDARE
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef) (hR : R.PosDef)
    (h₁ : IsStabilizingCrossDARE A B Q R S P₁) (h₂ : IsStabilizingCrossDARE A B Q R S P₂) :
    P₁ = P₂ :=
  eq_of_isStabilizingDARE hQS hR
    ((isStabilizingCrossDARE_iff_isStabilizingDARE hR).mp h₁)
    ((isStabilizingCrossDARE_iff_isStabilizingDARE hR).mp h₂)

/-- **Existence of stabilizing cross-term DARE solution** via zero-initialized cross-term Riccati
iteration under $Q - S R^{-1} S^\top - C^\top C \succeq 0$, $R \succ 0$, `IsStabilizable A B`, and
`IsDetectable (A - B * R⁻¹ * Sᵀ) C`. -/
theorem isStabilizingCrossDARE_loewnerLim_riccatiIterCross [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hQSC : (Q - S * R⁻¹ * Sᵀ - Cᵀ * C).PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable (A - B * R⁻¹ * Sᵀ) C) :
    IsStabilizingCrossDARE A B Q R S (loewnerLim (riccatiIterCross A B Q R S 0)) := by
  have hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef :=
    (add_sub_cancel (Cᵀ * C) (Q - S * R⁻¹ * Sᵀ)) ▸ (posSemidef_transpose_mul_self C).add hQSC
  have hstab_shift : IsStabilizable (A - B * R⁻¹ * Sᵀ) B := by
    rw [Matrix.mul_assoc B R⁻¹ Sᵀ]; exact (isStabilizable_sub_mul_iff A B (R⁻¹ * Sᵀ)).mpr hstab
  rw [funext (riccatiIterCross_eq_riccatiIter A B hQS hR PosSemidef.zero),
    isStabilizingCrossDARE_iff_isStabilizingDARE hR]
  exact isStabilizingDARE_loewnerLim_riccatiIter_of_posSemidef_sub hQSC hR hstab_shift hdet

/-- **Existence and uniqueness of the stabilizing cross-term DARE solution** under
$Q - S R^{-1} S^\top - C^\top C \succeq 0$, $R \succ 0$, `IsStabilizable A B`, and
`IsDetectable (A - B * R⁻¹ * Sᵀ) C`. -/
theorem existsUnique_isStabilizingCrossDARE [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hQSC : (Q - S * R⁻¹ * Sᵀ - Cᵀ * C).PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable (A - B * R⁻¹ * Sᵀ) C) :
    ∃! P : Matrix n n ℝ, IsStabilizingCrossDARE A B Q R S P := by
  have hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef :=
    (add_sub_cancel (Cᵀ * C) (Q - S * R⁻¹ * Sᵀ)) ▸ (posSemidef_transpose_mul_self C).add hQSC
  have hex := isStabilizingCrossDARE_loewnerLim_riccatiIterCross hQSC hR hstab hdet
  exact ⟨loewnerLim (riccatiIterCross A B Q R S 0), hex,
    fun _ hP ↦ eq_of_isStabilizingCrossDARE hQS hR hP hex⟩

/-- Global cross-term Riccati convergence to any given `IsStabilizingCrossDARE` solution $P_\star$
from arbitrary $P_0 \succeq 0$. -/
theorem tendsto_riccatiIterCross_of_isStabilizingCrossDARE [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {C : Matrix p n ℝ} {Pstar P₀ : Matrix n n ℝ}
    (hQSC : (Q - S * R⁻¹ * Sᵀ - Cᵀ * C).PosSemidef) (hR : R.PosDef)
    (hdet : IsDetectable (A - B * R⁻¹ * Sᵀ) C)
    (hPstar : IsStabilizingCrossDARE A B Q R S Pstar) (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIterCross A B Q R S P₀) atTop (𝓝 Pstar) := by
  have hQS : (Q - S * R⁻¹ * Sᵀ).PosSemidef :=
    (add_sub_cancel (Cᵀ * C) (Q - S * R⁻¹ * Sᵀ)) ▸ (posSemidef_transpose_mul_self C).add hQSC
  rw [funext (riccatiIterCross_eq_riccatiIter A B hQS hR hP₀)]
  exact tendsto_riccatiIter_of_isStabilizingDARE hQSC hR hdet
    ((isStabilizingCrossDARE_iff_isStabilizingDARE hR).mp hPstar) hP₀

/-- **Global cross-term Riccati convergence from any $P_0 \succeq 0$**: under
$Q - S R^{-1} S^\top - C^\top C \succeq 0$, $R \succ 0$, `IsStabilizable A B`, and
`IsDetectable (A - B * R⁻¹ * Sᵀ) C`, `riccatiIterCross A B Q R S P₀` converges entrywise to
`loewnerLim (riccatiIterCross A B Q R S 0)`. -/
theorem tendsto_riccatiIterCross_of_posSemidef [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {C : Matrix p n ℝ} {P₀ : Matrix n n ℝ}
    (hQSC : (Q - S * R⁻¹ * Sᵀ - Cᵀ * C).PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable (A - B * R⁻¹ * Sᵀ) C)
    (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIterCross A B Q R S P₀) atTop
      (𝓝 (loewnerLim (riccatiIterCross A B Q R S 0))) :=
  tendsto_riccatiIterCross_of_isStabilizingCrossDARE hQSC hR hdet
    (isStabilizingCrossDARE_loewnerLim_riccatiIterCross hQSC hR hstab hdet) hP₀

/-- Existence and uniqueness of the stabilizing cross-term DARE solution when the Schur complement
$Q - S R^{-1} S^\top \succ 0$ is strictly positive definite, $R \succ 0$, and `(A, B)` is
stabilizable. -/
theorem existsUnique_isStabilizingCrossDARE_of_posDef
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ}
    (hQS : (Q - S * R⁻¹ * Sᵀ).PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    ∃! P : Matrix n n ℝ, IsStabilizingCrossDARE A B Q R S P := by
  have hstab_shift : IsStabilizable (A - B * R⁻¹ * Sᵀ) B := by
    rw [Matrix.mul_assoc B R⁻¹ Sᵀ]; exact (isStabilizable_sub_mul_iff A B (R⁻¹ * Sᵀ)).mpr hstab
  obtain ⟨Pstar, hPstar, huniq⟩ := existsUnique_isStabilizingDARE_of_Q_posDef hQS hR hstab_shift
  exact ⟨Pstar, (isStabilizingCrossDARE_iff_isStabilizingDARE hR).mpr hPstar,
    fun P hP ↦ huniq P ((isStabilizingCrossDARE_iff_isStabilizingDARE hR).mp hP)⟩

/-- Global cross-term Riccati convergence from any $P_0 \succeq 0$ when
$Q - S R^{-1} S^\top \succ 0$, $R \succ 0$, and `(A, B)` is stabilizable. -/
theorem tendsto_riccatiIterCross_of_posDef
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S : Matrix n m ℝ} {P₀ : Matrix n n ℝ}
    (hQS : (Q - S * R⁻¹ * Sᵀ).PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B)
    (hP₀ : P₀.PosSemidef) :
    Tendsto (riccatiIterCross A B Q R S P₀) atTop
      (𝓝 (loewnerLim (riccatiIterCross A B Q R S 0))) := by
  have hstab_shift : IsStabilizable (A - B * R⁻¹ * Sᵀ) B := by
    rw [Matrix.mul_assoc B R⁻¹ Sᵀ]; exact (isStabilizable_sub_mul_iff A B (R⁻¹ * Sᵀ)).mpr hstab
  rw [funext (riccatiIterCross_eq_riccatiIter A B hQS.posSemidef hR hP₀),
    funext (riccatiIterCross_eq_riccatiIter A B hQS.posSemidef hR PosSemidef.zero)]
  exact tendsto_riccatiIter_of_posDef_left hQS hR hstab_shift hP₀

end CrossTermExistenceAndConvergence

/-! ### 6. Sharpness and non-vacuity witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **Sharpness of detectability for zero-initialized DARE convergence on `Fin 2`**: for
$A = 2 I_2$, $B = I_2$, $Q = 0$, and $R = I_2$, the positive-definite matrix $P_\star = 3 I_2$
satisfies `IsStabilizingDARE A B Q R Pstar`, yet $(A, 0)$ is not detectable and
`riccatiIter A B Q R 0` stays identically $0$ rather than converging to $P_\star$. -/
theorem not_tendsto_riccatiIter_zero_of_not_isDetectable_fin_two :
    let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Zero2 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • One2
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • One2
    IsStabilizingDARE A One2 Zero2 One2 Pstar ∧
      (∀ k : ℕ, riccatiIter A One2 Zero2 One2 Zero2 k = Zero2) ∧
      ¬ Tendsto (riccatiIter A One2 Zero2 One2 Zero2) atTop (𝓝 Pstar) := by
  intro One2 Zero2 A Pstar
  let : Invertible (4 : ℝ) := invertibleOfNonzero (by norm_num)
  have hH : lqrControlHessian One2 One2 Pstar = (4 : ℝ) • One2 := by
    dsimp only [Pstar, One2]
    rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) + (3 : ℝ) • 1 = (1 + 3 : ℝ) • 1 by
        rw [add_smul, one_smul]]
    norm_num
  have hHinv : (lqrControlHessian One2 One2 Pstar)⁻¹ = (4⁻¹ : ℝ) • One2 := by
    rw [hH, Matrix.inv_smul One2 (4 : ℝ) (by simp [One2]), inv_one, invOf_eq_inv]
  have hdare : riccatiStep A One2 Zero2 One2 Pstar = Pstar := by
    rw [riccatiStep_def, hHinv]; dsimp only [A, Pstar, Zero2, One2]
    simp only [zero_add, transpose_smul, transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    rw [← sub_smul]; congr 1; norm_num
  have hgain : lqrGain A One2 One2 Pstar = (3 / 2 : ℝ) • One2 := by
    rw [lqrGain_def, hHinv]; dsimp only [A, Pstar, One2]
    simp only [transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    congr 1; norm_num
  have hcl : A - One2 * lqrGain A One2 One2 Pstar = (1 / 2 : ℝ) • One2 := by
    rw [hgain]; dsimp only [A, One2]; rw [Matrix.one_mul, ← sub_smul]; congr 1; norm_num
  have hstab : IsStabilizingDARE A One2 Zero2 One2 Pstar := by
    rw [isStabilizingDARE_iff]
    refine ⟨(PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).posSemidef, hdare, ?_⟩
    rw [hcl]; exact isSchurStable_smul_one (by norm_num)
  have hzero_step : riccatiStep A One2 Zero2 One2 Zero2 = Zero2 := by
    simp [Zero2, riccatiStep_def, lqrControlHessian_def]
  have hzero_iter : ∀ k : ℕ, riccatiIter A One2 Zero2 One2 Zero2 k = Zero2 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [riccatiIter_succ, ih, hzero_step]
  refine ⟨hstab, hzero_iter, fun hlim ↦ ?_⟩
  have hlim00 := (tendsto_matrix_iff_entry.mp hlim) 0 0
  simp_rw [hzero_iter] at hlim00
  have h00 : Zero2 0 0 = Pstar 0 0 := tendsto_nhds_unique tendsto_const_nhds hlim00
  simp [Zero2, Pstar, One2] at h00

/-- **Non-vacuity and cross-term sensitivity witness on `Fin 2`**: for the open-loop unstable plant
$A = I_2$, $B = I_2$ with $Q = 2 I_2$, $R = I_2$, and nonzero cross-term $S = I_2 \ne 0$, the
matrix $P_\star = I_2$ satisfies `IsStabilizingCrossDARE`, `riccatiIterCross` converges to $P_\star$
from every $P_0 \succeq 0$, yet $P_\star$ is **not** a DARE solution of the $S = 0$ system and
`lqrGainCross A B R S Pstar ≠ lqrGain A B R Pstar`. -/
theorem isStabilizingCrossDARE_fin_two_witness :
    let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • One2
    One2 ≠ 0 ∧
      ¬ One2.IsSchurStable ∧
      IsStabilizingCrossDARE One2 One2 Q One2 One2 One2 ∧
      (∀ P₀ : Matrix (Fin 2) (Fin 2) ℝ, P₀.PosSemidef →
        Tendsto (riccatiIterCross One2 One2 Q One2 One2 P₀) atTop (𝓝 One2)) ∧
      lqrGainCross One2 One2 One2 One2 One2 ≠ lqrGain One2 One2 One2 One2 ∧
      ¬ IsStabilizingDARE One2 One2 Q One2 One2 := by
  intro One2 Q
  have hOne_ne : One2 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [One2] at h00
  have hAS : One2 - One2 * One2⁻¹ * One2ᵀ = 0 := by simp [One2]
  have hQS : Q - One2 * One2⁻¹ * One2ᵀ = One2 := by
    dsimp only [Q, One2]
    rw [inv_one, transpose_one, Matrix.mul_one, Matrix.mul_one,
      show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (2 - 1 : ℝ) • 1 by
        rw [sub_smul, one_smul]]; norm_num
  have hP1_dare : IsStabilizingDARE (0 : Matrix (Fin 2) (Fin 2) ℝ) One2 One2 One2 One2 := by
    rw [isStabilizingDARE_iff]
    refine ⟨PosDef.one.posSemidef, by simp [riccatiStep_def, One2], ?_⟩
    simpa [lqrGain_def, One2] using
      (isSchurStable_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable)
  have hcross_dare : IsStabilizingCrossDARE One2 One2 Q One2 One2 One2 := by
    rw [isStabilizingCrossDARE_iff_isStabilizingDARE PosDef.one, hAS, hQS]; exact hP1_dare
  have hconv : ∀ P₀ : Matrix (Fin 2) (Fin 2) ℝ, P₀.PosSemidef →
      Tendsto (riccatiIterCross One2 One2 Q One2 One2 P₀) atTop (𝓝 One2) := fun P₀ hP₀ ↦
    tendsto_riccatiIterCross_of_isStabilizingCrossDARE (C := One2)
      (by rw [hQS]; simp [One2, PosSemidef.zero]) PosDef.one
      (by rw [hAS]; exact isSchurStable_zero.isDetectable One2) hcross_dare hP₀
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hH : lqrControlHessian One2 One2 One2 = (2 : ℝ) • One2 := by
    dsimp only [One2]
    rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (1 + 1 : ℝ) • 1 by rw [add_smul, one_smul]]
    norm_num
  have hHinv : (lqrControlHessian One2 One2 One2)⁻¹ = (2⁻¹ : ℝ) • One2 := by
    rw [hH, Matrix.inv_smul One2 (2 : ℝ) (by simp [One2]), inv_one, invOf_eq_inv]
  have hgain_ne : lqrGainCross One2 One2 One2 One2 One2 ≠ lqrGain One2 One2 One2 One2 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [lqrGainCross_def, lqrGain_def, hHinv] at h00
    simp [One2] at h00
  have hnot_dare0 : ¬ IsStabilizingDARE One2 One2 Q One2 One2 := by
    rw [isStabilizingDARE_iff]; rintro ⟨-, hdare0, -⟩
    have h00 := congrFun (congrFun hdare0 0) 0
    rw [riccatiStep_def, hHinv] at h00
    simp [Q, One2] at h00; norm_num at h00
  exact ⟨hOne_ne, not_isSchurStable_one_fin_two, hcross_dare, hconv, hgain_ne, hnot_dare0⟩

end FinTwoWitnesses

end Matrix
