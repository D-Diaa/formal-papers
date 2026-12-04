/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Primal and Terminal Kleinman–Newton Policy Iteration for Continuous Riccati Equations

This module develops primal (stabilizing) and terminal (anti-stabilizing) Kleinman–Newton policy
iteration for continuous-time algebraic Riccati equations (CARE) over `ℝ`, establishing closed-loop
Hurwitz stability, Lyapunov equations, strict definiteness, Loewner monotonicity, the exact
error Lyapunov identity, and entrywise convergence to the unique stabilizing (`P_* ≻ 0`) and
anti-stabilizing (`P_b ≺ 0`) CARE solutions and gains:

1. **Kleinman policy-evaluation Lyapunov operator and sequences**: `Matrix.kleinmanLyapunovMatrix`,
   `Matrix.kleinmanIterate`, `Matrix.kleinmanKSeq`, `Matrix.kleinmanPSeq`,
   `Matrix.antiKleinmanKSeq`, `Matrix.antiKleinmanPSeq`, with complete `_def` and `@[simp, grind =]`
   unfolding APIs.
2. **Primal Kleinman–Newton convergence**: inductive Hurwitz stability of `A - B * K_k`
   (`Matrix.isHurwitzStable_kleinman_closedLoop`), policy-evaluation Lyapunov equation
   (`Matrix.kleinman_lyapunov_eq`), positive definiteness (`Matrix.posDef_kleinmanPSeq`), Loewner
   antitonicity (`Matrix.antitone_kleinmanPSeq`), the exact error Lyapunov identity
   `A_{k+1}ᵀ (P_{k+1} - P_*) + (P_{k+1} - P_*) A_{k+1} = -(P_k - P_*) B R⁻¹ Bᵀ (P_k - P_*)`
   (`Matrix.kleinman_error_lyapunov_eq`), and convergence of `(P_k, K_k)` to `(P_*, K_*)`
   (`Matrix.tendsto_kleinmanPSeq`, `Matrix.tendsto_kleinmanKSeq`).
3. **Terminal (anti-stabilizing) Kleinman–Newton convergence**: sign-reversal duality yielding
   anti-Hurwitz closed-loop stability (`Matrix.isHurwitzStable_neg_antiKleinman_closedLoop`),
   Lyapunov equation (`Matrix.antiKleinman_lyapunov_eq`), strict negative definiteness
   (`Matrix.posDef_neg_antiKleinmanPSeq`), Loewner monotonicity
   (`Matrix.monotone_antiKleinmanPSeq`), and convergence of `(P_b^k, K_b^k)` to `(P_b, K_b)`
   (`Matrix.tendsto_antiKleinmanPSeq`, `Matrix.tendsto_antiKleinmanKSeq`).
4. **Concrete `Fin 2` witness**: exact primal and terminal Kleinman iterates and limits on
   `Fin 2` (`Matrix.kleinman_fin_two_witness`).

## Main declarations

- `Matrix.kleinmanLyapunovMatrix`, `Matrix.kleinmanLyapunovMatrix_def`,
  `Matrix.isSymm_kleinmanLyapunovMatrix`, `Matrix.posSemidef_kleinmanLyapunovMatrix`,
  `Matrix.lyapunov_kleinmanLyapunovMatrix_eq_zero`,
  `Matrix.eq_kleinmanLyapunovMatrix_of_lyapunov_eq_zero`.
- `Matrix.kleinmanIterate`, `Matrix.kleinmanIterate_zero`, `Matrix.kleinmanIterate_succ`,
  `Matrix.kleinmanKSeq`, `Matrix.kleinmanKSeq_def`, `Matrix.kleinmanKSeq_zero`,
  `Matrix.kleinmanKSeq_succ`, `Matrix.kleinmanPSeq`, `Matrix.kleinmanPSeq_def`,
  `Matrix.kleinmanPSeq_zero`, `Matrix.kleinmanPSeq_succ`.
- `Matrix.antiKleinmanKSeq`, `Matrix.antiKleinmanKSeq_def`, `Matrix.antiKleinmanKSeq_zero`,
  `Matrix.antiKleinmanKSeq_succ`, `Matrix.antiKleinmanPSeq`, `Matrix.antiKleinmanPSeq_def`,
  `Matrix.antiKleinmanPSeq_zero`, `Matrix.antiKleinmanPSeq_succ`.
- `Matrix.isHurwitzStable_kleinman_closedLoop`, `Matrix.kleinman_lyapunov_eq`,
  `Matrix.posDef_kleinmanPSeq`, `Matrix.antitone_kleinmanPSeq`,
  `Matrix.kleinman_error_lyapunov_eq`, `Matrix.tendsto_kleinmanPSeq_of_isStabilizingCARE`,
  `Matrix.tendsto_kleinmanKSeq_of_isStabilizingCARE`, `Matrix.tendsto_kleinmanPSeq`,
  `Matrix.tendsto_kleinmanKSeq`.
- `Matrix.isHurwitzStable_neg_antiKleinman_closedLoop`, `Matrix.antiKleinman_lyapunov_eq`,
  `Matrix.posDef_neg_antiKleinmanPSeq`, `Matrix.monotone_antiKleinmanPSeq`,
  `Matrix.tendsto_antiKleinmanPSeq_of_antiStabilizingCARE`,
  `Matrix.tendsto_antiKleinmanKSeq_of_antiStabilizingCARE`, `Matrix.tendsto_antiKleinmanPSeq`,
  `Matrix.tendsto_antiKleinmanKSeq`.
- `Matrix.kleinman_fin_two_witness`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix MatrixOrder

namespace Matrix

section PrivateHelpers

variable {n m p : Type*}

private lemma matrix_isSymm_neg {A : Matrix n n ℝ} : (-A).IsSymm ↔ A.IsSymm := by
  simp [IsSymm]

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_transpose_mul_mul [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma lyapunov_feedback_eq_careResidual_add_sq [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} (Q : Matrix n n ℝ)
    {Y : Matrix n n ℝ} (K : Matrix m n ℝ) (hR : R.PosDef) (hY : Y.IsSymm) :
    (A - B * K)ᵀ * Y + Y * (A - B * K) + Q + Kᵀ * R * K =
      careResidual A B R⁻¹ Q Y + (K - careGain B R Y)ᵀ * R * (K - careGain B R Y) := by
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  set G : Matrix m n ℝ := careGain B R Y
  have hRG : R * G = Bᵀ * Y := by
    dsimp only [G]
    rw [careGain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRinv, Matrix.one_mul]
  have hGtR : Gᵀ * R = Y * B := by
    dsimp only [G]
    rw [careGain_def, transpose_mul, transpose_mul, transpose_transpose, hY.eq,
      hR.isHermitian.isSymm.inv.eq, Matrix.mul_assoc, Matrix.mul_assoc, hRinvR, Matrix.mul_one]
  have hYBG : Y * B * G = Y * B * R⁻¹ * Bᵀ * Y := by
    dsimp only [G]; rw [careGain_def]; simp only [Matrix.mul_assoc]
  have hexp : (K - G)ᵀ * R * (K - G) =
      Kᵀ * R * K - Kᵀ * (Bᵀ * Y) - (Y * B) * K + Y * B * R⁻¹ * Bᵀ * Y := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc Kᵀ R G, hRG, hGtR, hYBG]; abel
  rw [hexp, careResidual_def, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc Kᵀ Bᵀ Y, ← Matrix.mul_assoc Y B K]; abel

private lemma lyapunov_careClosedLoop_eq_careResidual [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} (Q : Matrix n n ℝ)
    {Y : Matrix n n ℝ} (hR : R.PosDef) (hY : Y.IsSymm) :
    (careClosedLoop A B R Y)ᵀ * Y + Y * careClosedLoop A B R Y + Q +
        (careGain B R Y)ᵀ * R * careGain B R Y =
      careResidual A B R⁻¹ Q Y := by
  have h := lyapunov_feedback_eq_careResidual_add_sq A B Q (careGain B R Y) hR hY
  rw [sub_self, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at h
  simpa only [careClosedLoop_def] using h

private lemma exists_pos_posSemidef_sub_smul_one [Finite m] [DecidableEq m] {R : Matrix m m ℝ}
    (hR : R.PosDef) : ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix m m ℝ)).PosSemidef := by
  cases nonempty_fintype m
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hR.isHermitian.isSymm.sub (isSymm_one.smul μ)) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma isObservable_sub_mul_fromRows [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {K : Matrix m n ℝ} {μ : ℝ}
    (hμ_pos : 0 < μ) (hobs : IsObservable A C) :
    IsObservable (A - B * K) (fromRows C (Real.sqrt μ • K)) := by
  have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  rw [isObservable_iff_forall_eq_zero]; intro x hx
  have hCA_and_KA : ∀ k : ℕ, C *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 ∧
      K *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 := fun k ↦ by
    have hDk : fromRows C (Real.sqrt μ • K) *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 := by
      simpa only [mulVec_mulVec] using hx k
    rw [fromRows_mulVec] at hDk
    have hinr : (Real.sqrt μ • K) *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 :=
      funext fun j ↦ by simpa using congrFun hDk (Sum.inr j)
    rw [smul_mulVec] at hinr
    exact ⟨funext fun i ↦ by simpa using congrFun hDk (Sum.inl i),
      (smul_eq_zero.mp hinr).resolve_left hsqrt_ne⟩
  have hpow_eq : ∀ k : ℕ, ((A - B * K) ^ k) *ᵥ x = (A ^ k) *ᵥ x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (A - B * K) *ᵥ (((A - B * K) ^ k) *ᵥ x) = A *ᵥ (((A - B * K) ^ k) *ᵥ x) := by
        rw [sub_mulVec, ← mulVec_mulVec, (hCA_and_KA k).2, mulVec_zero, sub_zero]
      rw [pow_succ', ← mulVec_mulVec, hstep, ih, mulVec_mulVec, ← pow_succ']
  refine (isObservable_iff_forall_eq_zero.mp hobs) x fun k ↦ ?_
  rw [← mulVec_mulVec, ← hpow_eq k]; exact (hCA_and_KA k).1

private lemma exists_tendsto_of_posSemidef_antitone_bddBelow {P : ℕ → Matrix n n ℝ}
    {L : Matrix n n ℝ} (hanti : ∀ k, (P k - P (k + 1)).PosSemidef)
    (hbdd : ∀ k, (P k - L).PosSemidef) :
    ∃ P_inf : Matrix n n ℝ,
      Tendsto P atTop (𝓝 P_inf) ∧ (∀ k, (P k - P_inf).PosSemidef) ∧ (P_inf - L).PosSemidef := by
  let Q : ℕ → Matrix n n ℝ := fun k ↦ -P k
  have hmono : ∀ k, (Q (k + 1) - Q k).PosSemidef := fun k ↦ by
    simpa [Q, sub_eq_add_neg, add_comm] using hanti k
  have hbddQ : ∀ k, (-L - Q k).PosSemidef := fun k ↦ by
    simpa [Q, sub_eq_add_neg, add_comm] using hbdd k
  refine ⟨-loewnerLim Q, ?_, fun k ↦ ?_, ?_⟩
  · simpa [Q] using (tendsto_loewnerLim hmono hbddQ).neg
  · simpa [Q, sub_eq_add_neg, add_comm] using posSemidef_loewnerLim_sub hmono hbddQ k
  · simpa [Q, sub_eq_add_neg, add_comm] using posSemidef_sub_loewnerLim hmono hbddQ

private lemma neg_sub_neg_mul [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    (-A) - (-B) * K = -(A - B * K) := by
  rw [Matrix.neg_mul, sub_neg_eq_add, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]

private lemma careGain_neg_left [Fintype n] [Fintype m] [DecidableEq m] (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : careGain (-B) R (-P) = careGain B R P := by
  simp only [careGain_def, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

private lemma isContinuousARE_neg_iff [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) :
    IsContinuousARE (-A) (-B) R Q (-P) ↔ IsContinuousARE A B R Q P := by
  rw [isContinuousARE_iff, isContinuousARE_iff, matrix_isSymm_neg]
  refine and_congr_right fun _ ↦ ?_
  simp only [careResidual_def, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private lemma careClosedLoop_neg [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    careClosedLoop (-A) (-B) R (-P) = -careClosedLoop A B R P := by
  rw [careClosedLoop_def, careClosedLoop_def, careGain_neg_left, Matrix.neg_mul]; abel

end PrivateHelpers

/-! ### 1. Primal and Terminal Kleinman–Newton Policy Iteration Sequences -/

section KleinmanSequences

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The Kleinman policy-evaluation Lyapunov matrix
`infiniteControllabilityGramian (A - B * K)ᵀ (CFC.sqrt (Q + Kᵀ * R * K))`. -/
noncomputable def kleinmanLyapunovMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  infiniteControllabilityGramian (A - B * K)ᵀ (CFC.sqrt (Q + Kᵀ * R * K))

/-- Definitional unfolding of `Matrix.kleinmanLyapunovMatrix`. -/
theorem kleinmanLyapunovMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    kleinmanLyapunovMatrix A B Q R K =
      infiniteControllabilityGramian (A - B * K)ᵀ (CFC.sqrt (Q + Kᵀ * R * K)) := rfl

/-- `Matrix.kleinmanLyapunovMatrix` is always symmetric. -/
theorem isSymm_kleinmanLyapunovMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : (kleinmanLyapunovMatrix A B Q R K).IsSymm :=
  isSymm_infiniteControllabilityGramian _ _

/-- `Matrix.kleinmanLyapunovMatrix` is always positive semidefinite. -/
theorem posSemidef_kleinmanLyapunovMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : (kleinmanLyapunovMatrix A B Q R K).PosSemidef :=
  posSemidef_infiniteControllabilityGramian _ _

/-- Policy-evaluation Lyapunov equation for `Matrix.kleinmanLyapunovMatrix`. -/
theorem lyapunov_kleinmanLyapunovMatrix_eq_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) (hK : (A - B * K).IsHurwitzStable) :
    (A - B * K)ᵀ * kleinmanLyapunovMatrix A B Q R K +
      kleinmanLyapunovMatrix A B Q R K * (A - B * K) + Q + Kᵀ * R * K = 0 := by
  have hQK_psd : (Q + Kᵀ * R * K).PosSemidef := hQ.add (posSemidef_transpose_mul_mul K hR)
  have hlyap := hK.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
    (CFC.sqrt (Q + Kᵀ * R * K))
  rw [transpose_transpose, hQK_psd.sqrt_mul_transpose_sqrt, ← kleinmanLyapunovMatrix_def] at hlyap
  have hadd : (A - B * K)ᵀ * kleinmanLyapunovMatrix A B Q R K +
      kleinmanLyapunovMatrix A B Q R K * (A - B * K) + Q + Kᵀ * R * K =
      ((A - B * K)ᵀ * kleinmanLyapunovMatrix A B Q R K +
        kleinmanLyapunovMatrix A B Q R K * (A - B * K)) + (Q + Kᵀ * R * K) := by abel
  rw [hadd, hlyap, neg_add_cancel]

/-- Uniqueness of the closed-loop Lyapunov solution when `A - B * K` is Hurwitz stable. -/
theorem eq_kleinmanLyapunovMatrix_of_lyapunov_eq_zero {A P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) (hK : (A - B * K).IsHurwitzStable)
    (hP : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0) :
    P = kleinmanLyapunovMatrix A B Q R K := by
  have hQK_psd : (Q + Kᵀ * R * K).PosSemidef := hQ.add (posSemidef_transpose_mul_mul K hR)
  have hlyap : (A - B * K)ᵀ * P + P * ((A - B * K)ᵀ)ᵀ =
      -(CFC.sqrt (Q + Kᵀ * R * K) * (CFC.sqrt (Q + Kᵀ * R * K))ᵀ) := by
    rw [transpose_transpose, hQK_psd.sqrt_mul_transpose_sqrt]
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hP)
  exact hK.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hlyap

section IterateDefs

variable [DecidableEq m]

/-- Coupled Kleinman–Newton policy-iteration sequence `(K_k, P_k)` initialized at `K₀`. -/
noncomputable def kleinmanIterate (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    ℕ → Matrix m n ℝ × Matrix n n ℝ
  | 0 => (K₀, kleinmanLyapunovMatrix A B Q R K₀)
  | k + 1 =>
    let K_next := careGain B R (kleinmanIterate A B Q R K₀ k).2
    (K_next, kleinmanLyapunovMatrix A B Q R K_next)

/-- Base step of `Matrix.kleinmanIterate`. -/
@[simp, grind =]
theorem kleinmanIterate_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanIterate A B Q R K₀ 0 = (K₀, kleinmanLyapunovMatrix A B Q R K₀) := rfl

/-- The `k`-th feedback gain `K_k` in the primal Kleinman–Newton policy iteration. -/
noncomputable def kleinmanKSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  (kleinmanIterate A B Q R K₀ k).1

/-- Definitional unfolding of `Matrix.kleinmanKSeq`. -/
theorem kleinmanKSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanKSeq A B Q R K₀ = fun k ↦ (kleinmanIterate A B Q R K₀ k).1 := rfl

/-- The `k`-th cost-to-go matrix `P_k` in the primal Kleinman–Newton policy iteration. -/
noncomputable def kleinmanPSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : Matrix n n ℝ :=
  (kleinmanIterate A B Q R K₀ k).2

/-- Definitional unfolding of `Matrix.kleinmanPSeq`. -/
theorem kleinmanPSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanPSeq A B Q R K₀ = fun k ↦ (kleinmanIterate A B Q R K₀ k).2 := rfl

/-- Recursive step of `Matrix.kleinmanIterate`. -/
@[simp, grind =]
theorem kleinmanIterate_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanIterate A B Q R K₀ (k + 1) =
      (careGain B R (kleinmanPSeq A B Q R K₀ k),
        kleinmanLyapunovMatrix A B Q R (careGain B R (kleinmanPSeq A B Q R K₀ k))) := rfl

/-- Initial gain `kleinmanKSeq A B Q R K₀ 0 = K₀`. -/
@[simp, grind =]
theorem kleinmanKSeq_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : kleinmanKSeq A B Q R K₀ 0 = K₀ := rfl

/-- Policy improvement step of `Matrix.kleinmanKSeq`. -/
@[simp, grind =]
theorem kleinmanKSeq_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanKSeq A B Q R K₀ (k + 1) = careGain B R (kleinmanPSeq A B Q R K₀ k) := rfl

/-- Initial Lyapunov matrix `kleinmanPSeq A B Q R K₀ 0 = kleinmanLyapunovMatrix A B Q R K₀`. -/
@[simp, grind =]
theorem kleinmanPSeq_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanPSeq A B Q R K₀ 0 = kleinmanLyapunovMatrix A B Q R K₀ := rfl

/-- Policy evaluation step of `Matrix.kleinmanPSeq`. -/
@[simp, grind =]
theorem kleinmanPSeq_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanPSeq A B Q R K₀ (k + 1) =
      kleinmanLyapunovMatrix A B Q R (kleinmanKSeq A B Q R K₀ (k + 1)) := rfl

/-- Terminal (anti-stabilizing) Kleinman–Newton gain sequence. -/
noncomputable def antiKleinmanKSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  kleinmanKSeq (-A) (-B) Q R K₀ k

/-- Definitional unfolding of `Matrix.antiKleinmanKSeq`. -/
theorem antiKleinmanKSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    antiKleinmanKSeq A B Q R K₀ = fun k ↦ kleinmanKSeq (-A) (-B) Q R K₀ k := rfl

/-- Terminal (anti-stabilizing) Kleinman–Newton value matrix sequence. -/
noncomputable def antiKleinmanPSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : Matrix n n ℝ :=
  -kleinmanPSeq (-A) (-B) Q R K₀ k

/-- Definitional unfolding of `Matrix.antiKleinmanPSeq`. -/
theorem antiKleinmanPSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    antiKleinmanPSeq A B Q R K₀ = fun k ↦ -kleinmanPSeq (-A) (-B) Q R K₀ k := rfl

/-- Initial terminal gain `antiKleinmanKSeq A B Q R K₀ 0 = K₀`. -/
@[simp, grind =]
theorem antiKleinmanKSeq_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : antiKleinmanKSeq A B Q R K₀ 0 = K₀ := rfl

/-- Terminal policy improvement step of `Matrix.antiKleinmanKSeq`. -/
@[simp, grind =]
theorem antiKleinmanKSeq_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    antiKleinmanKSeq A B Q R K₀ (k + 1) = careGain B R (antiKleinmanPSeq A B Q R K₀ k) := by
  dsimp only [antiKleinmanKSeq, antiKleinmanPSeq]
  rw [kleinmanKSeq_succ, ← careGain_neg_left, neg_neg]

/-- Initial terminal value matrix of `Matrix.antiKleinmanPSeq`. -/
@[simp, grind =]
theorem antiKleinmanPSeq_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    antiKleinmanPSeq A B Q R K₀ 0 = -kleinmanLyapunovMatrix (-A) (-B) Q R K₀ := rfl

/-- Terminal policy evaluation step of `Matrix.antiKleinmanPSeq`. -/
@[simp, grind =]
theorem antiKleinmanPSeq_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    antiKleinmanPSeq A B Q R K₀ (k + 1) =
      -kleinmanLyapunovMatrix (-A) (-B) Q R (antiKleinmanKSeq A B Q R K₀ (k + 1)) := rfl

end IterateDefs

section PrimalConvergence

variable [DecidableEq m]

private lemma kleinman_step_hurwitz_and_antitone
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable) :
    let P := kleinmanLyapunovMatrix A B Q R K
    let K' := careGain B R P
    let P' := kleinmanLyapunovMatrix A B Q R K'
    (A - B * K').IsHurwitzStable ∧ (P - P').PosSemidef := by
  intro P K' P'
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    rw [hsymm]; simpa only [hsymm] using hQ.sqrt_mul_transpose_sqrt
  have hP_psd := posSemidef_kleinmanLyapunovMatrix A B Q R K
  have hP_symm := isSymm_kleinmanLyapunovMatrix A B Q R K
  have hP_lyap := lyapunov_kleinmanLyapunovMatrix_eq_zero hQ hR.posSemidef hK
  have hres_eq : -(careResidual A B R⁻¹ ((CFC.sqrt Q)ᵀ * CFC.sqrt Q) P) =
      (K - K')ᵀ * R * (K - K') := by
    rw [hCTC]; have hid := lyapunov_feedback_eq_careResidual_add_sq A B Q K hR hP_symm
    rw [hP_lyap] at hid; exact add_eq_zero_iff_neg_eq.mp hid.symm
  have hres_psd : (-(careResidual A B R⁻¹ ((CFC.sqrt Q)ᵀ * CFC.sqrt Q) P)).PosSemidef := by
    rw [hres_eq]; exact posSemidef_transpose_mul_mul (K - K') hR.posSemidef
  have hK'_hurw : (A - B * K').IsHurwitzStable := by
    simpa only [careClosedLoop_def] using
      isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos hR hP_psd hres_psd
        hobs.isContinuousDetectable
  have hP'_psd := posSemidef_kleinmanLyapunovMatrix A B Q R K'
  have hP'_lyap := lyapunov_kleinmanLyapunovMatrix_eq_zero hQ hR.posSemidef hK'_hurw
  have hP_K'_id := lyapunov_careClosedLoop_eq_careResidual A B Q hR hP_symm
  have hdiff_lyap : -((A - B * K')ᵀ * (P - P') + (P - P') * (A - B * K')) =
      -(careResidual A B R⁻¹ ((CFC.sqrt Q)ᵀ * CFC.sqrt Q) P) := by
    rw [hCTC, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (A - B * K')ᵀ * P + P * (A - B * K') =
        careResidual A B R⁻¹ Q P - (Q + K'ᵀ * R * K') := by
      rw [careClosedLoop_def] at hP_K'_id
      exact eq_sub_of_add_eq (by simpa only [K', add_assoc] using hP_K'_id)
    have h2 : (A - B * K')ᵀ * P' + P' * (A - B * K') = -(Q + K'ᵀ * R * K') :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hP'_lyap)
    have h3 : -((A - B * K')ᵀ * P - (A - B * K')ᵀ * P' + (P * (A - B * K') - P' * (A - B * K'))) =
        ((A - B * K')ᵀ * P' + P' * (A - B * K')) - ((A - B * K')ᵀ * P + P * (A - B * K')) := by
      abel
    rw [h3, h1, h2]; abel
  exact ⟨hK'_hurw, hK'_hurw.posSemidef_of_lyapunov_nonpos
    (hP_symm.sub hP'_psd.isHermitian.isSymm) (hdiff_lyap ▸ hres_psd)⟩

/-- Every closed-loop matrix `A - B * kleinmanKSeq A B Q R K₀ k` remains Hurwitz stable. -/
theorem isHurwitzStable_kleinman_closedLoop {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (A - B * kleinmanKSeq A B Q R K₀ k).IsHurwitzStable := by
  induction k with
  | zero => simpa using hK₀
  | succ k ih =>
    have hstep := (kleinman_step_hurwitz_and_antitone hQ hR hobs ih).1
    cases k with
    | zero => simpa only [kleinmanKSeq_succ, kleinmanPSeq_zero, kleinmanKSeq_zero] using hstep
    | succ k => simpa only [kleinmanKSeq_succ, kleinmanPSeq_succ] using hstep

/-- Each primal Kleinman–Newton iterate `(K_k, P_k)` solves the policy-evaluation Lyapunov
equation. -/
theorem kleinman_lyapunov_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (A - B * kleinmanKSeq A B Q R K₀ k)ᵀ * kleinmanPSeq A B Q R K₀ k +
      kleinmanPSeq A B Q R K₀ k * (A - B * kleinmanKSeq A B Q R K₀ k) + Q +
      (kleinmanKSeq A B Q R K₀ k)ᵀ * R * kleinmanKSeq A B Q R K₀ k = 0 := by
  have hK := isHurwitzStable_kleinman_closedLoop hQ hR hobs hK₀ k
  cases k with
  | zero =>
    rw [kleinmanKSeq_zero, kleinmanPSeq_zero]
    exact lyapunov_kleinmanLyapunovMatrix_eq_zero hQ hR.posSemidef hK₀
  | succ k =>
    rw [kleinmanPSeq_succ]; exact lyapunov_kleinmanLyapunovMatrix_eq_zero hQ hR.posSemidef hK

/-- Every primal Kleinman–Newton value matrix `kleinmanPSeq A B Q R K₀ k` is positive definite. -/
theorem posDef_kleinmanPSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (kleinmanPSeq A B Q R K₀ k).PosDef := by
  set K_k := kleinmanKSeq A B Q R K₀ k
  set P_k := kleinmanPSeq A B Q R K₀ k
  have hK_hurw := isHurwitzStable_kleinman_closedLoop hQ hR hobs hK₀ k
  have hP_psd : P_k.PosSemidef := by
    cases k with
    | zero => exact posSemidef_kleinmanLyapunovMatrix A B Q R K₀
    | succ k => exact posSemidef_kleinmanLyapunovMatrix A B Q R _
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  let D : Matrix (n ⊕ m) n ℝ := fromRows (CFC.sqrt Q) (Real.sqrt μ • K_k)
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    rw [hsymm]; simpa only [hsymm] using hQ.sqrt_mul_transpose_sqrt
  have hDTD : Dᵀ * D = Q + μ • (K_kᵀ * K_k) := by
    dsimp only [D]
    rw [transpose_fromRows, fromCols_mul_fromRows, hCTC, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hD_lyap : (-((A - B * K_k)ᵀ * P_k + P_k * (A - B * K_k)) - Dᵀ * D).PosSemidef := by
    have hlyap := kleinman_lyapunov_eq hQ hR hobs hK₀ k
    have h1 : -((A - B * K_k)ᵀ * P_k + P_k * (A - B * K_k)) = Q + K_kᵀ * R * K_k :=
      neg_eq_iff_add_eq_zero.mpr (by simpa only [K_k, P_k, add_assoc] using hlyap)
    rw [h1, hDTD]
    have h2 : Q + K_kᵀ * R * K_k - (Q + μ • (K_kᵀ * K_k)) =
        K_kᵀ * (R - μ • (1 : Matrix m m ℝ)) * K_k := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]; abel
    rw [h2]; exact posSemidef_transpose_mul_mul K_k hRμ
  exact posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable
    hK_hurw hP_psd hD_lyap (isObservable_sub_mul_fromRows hμ_pos hobs)

/-- Loewner monotonicity of the primal Kleinman–Newton sequence: `P_k ≥ P_{k+1}`. -/
theorem antitone_kleinmanPSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (kleinmanPSeq A B Q R K₀ k - kleinmanPSeq A B Q R K₀ (k + 1)).PosSemidef := by
  have hstep := (kleinman_step_hurwitz_and_antitone hQ hR hobs
    (isHurwitzStable_kleinman_closedLoop hQ hR hobs hK₀ k)).2
  cases k with
  | zero => simpa only [kleinmanPSeq_zero, kleinmanPSeq_succ, kleinmanKSeq_succ,
      kleinmanKSeq_zero] using hstep
  | succ k => simpa only [kleinmanPSeq_succ, kleinmanKSeq_succ] using hstep

/-- **Exact Kleinman–Newton error Lyapunov identity**: for any stabilizing CARE solution
`P_star`, the error `E_k := kleinmanPSeq A B Q R K₀ k - P_star` satisfies
`(A - B * K_{k+1})ᵀ * E_{k+1} + E_{k+1} * (A - B * K_{k+1}) = -E_k * (B * R⁻¹ * Bᵀ) * E_k`. -/
theorem kleinman_error_lyapunov_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} {P_star : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable)
    (hPstar : IsStabilizingCARE A B R Q P_star) (k : ℕ) :
    let K_next := kleinmanKSeq A B Q R K₀ (k + 1)
    let E_k := kleinmanPSeq A B Q R K₀ k - P_star
    let E_next := kleinmanPSeq A B Q R K₀ (k + 1) - P_star
    (A - B * K_next)ᵀ * E_next + E_next * (A - B * K_next) = -(E_k * (B * R⁻¹ * Bᵀ) * E_k) := by
  intro K_next E_k E_next
  have hlyap := kleinman_lyapunov_eq hQ hR hobs hK₀ (k + 1)
  have hquad := lyapunov_feedback_eq_careResidual_add_sq A B Q K_next hR hPstar.1.1
  rw [hPstar.1.2, zero_add] at hquad
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hEk_symm : E_k.IsSymm :=
    (posDef_kleinmanPSeq hQ hR hobs hK₀ k).isHermitian.isSymm.sub hPstar.1.1
  have hKdiff : K_next - careGain B R P_star = R⁻¹ * Bᵀ * E_k := by
    simp only [K_next, E_k, kleinmanKSeq_succ, careGain_def, Matrix.mul_sub, Matrix.mul_assoc]
  have hsq : (K_next - careGain B R P_star)ᵀ * R * (K_next - careGain B R P_star) =
      E_k * (B * R⁻¹ * Bᵀ) * E_k := by
    rw [hKdiff, transpose_mul, transpose_mul, transpose_transpose, hEk_symm.eq,
      hR.isHermitian.isSymm.inv.eq]
    calc E_k * (B * R⁻¹) * R * (R⁻¹ * Bᵀ * E_k)
        = E_k * B * (R⁻¹ * (R * R⁻¹)) * Bᵀ * E_k := by simp only [Matrix.mul_assoc]
      _ = E_k * (B * R⁻¹ * Bᵀ) * E_k := by rw [hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h1 : (A - B * K_next)ᵀ * kleinmanPSeq A B Q R K₀ (k + 1) +
      kleinmanPSeq A B Q R K₀ (k + 1) * (A - B * K_next) = -(Q + K_nextᵀ * R * K_next) :=
    eq_neg_of_add_eq_zero_left (by simpa only [K_next, add_assoc] using hlyap)
  have h2 : (A - B * K_next)ᵀ * P_star + P_star * (A - B * K_next) =
      E_k * (B * R⁻¹ * Bᵀ) * E_k - (Q + K_nextᵀ * R * K_next) := by
    rw [hsq] at hquad
    exact eq_sub_of_add_eq (by simpa only [add_assoc] using hquad)
  calc (A - B * K_next)ᵀ * E_next + E_next * (A - B * K_next)
      = ((A - B * K_next)ᵀ * kleinmanPSeq A B Q R K₀ (k + 1) +
          kleinmanPSeq A B Q R K₀ (k + 1) * (A - B * K_next)) -
          ((A - B * K_next)ᵀ * P_star + P_star * (A - B * K_next)) := by
          dsimp only [E_next]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    _ = -(E_k * (B * R⁻¹ * Bᵀ) * E_k) := by rw [h1, h2]; abel

/-- Convergence of `Matrix.kleinmanPSeq` to any stabilizing CARE solution `P_*`. -/
theorem tendsto_kleinmanPSeq_of_isStabilizingCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} {P_star : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (A - B * K₀).IsHurwitzStable) (hPstar : IsStabilizingCARE A B R Q P_star) :
    Tendsto (kleinmanPSeq A B Q R K₀) atTop (𝓝 P_star) := by
  set Pseq := kleinmanPSeq A B Q R K₀
  set Kseq := kleinmanKSeq A B Q R K₀
  obtain ⟨P_inf, hP_lim, -, hPinf_psd⟩ :=
    exists_tendsto_of_posSemidef_antitone_bddBelow (L := 0) (antitone_kleinmanPSeq hQ hR hobs hK₀)
      (fun k ↦ by simpa using (posDef_kleinmanPSeq hQ hR hobs hK₀ k).posSemidef)
  rw [sub_zero] at hPinf_psd
  have hK_lim : Tendsto (fun k ↦ Kseq (k + 1)) atTop (𝓝 (careGain B R P_inf)) := by
    have hcont : Continuous (fun X : Matrix n n ℝ ↦ R⁻¹ * Bᵀ * X) := by fun_prop
    simpa only [Function.comp_def, Kseq, Pseq, kleinmanKSeq_succ, careGain_def] using
      (hcont.tendsto P_inf).comp hP_lim
  have hlyap_lim : (A - B * careGain B R P_inf)ᵀ * P_inf + P_inf * (A - B * careGain B R P_inf) +
        Q + (careGain B R P_inf)ᵀ * R * careGain B R P_inf = 0 := by
    have hcont : Continuous fun p : Matrix m n ℝ × Matrix n n ℝ ↦
        (A - B * p.1)ᵀ * p.2 + p.2 * (A - B * p.1) + Q + p.1ᵀ * R * p.1 := by fun_prop
    have hlim := (hcont.tendsto (careGain B R P_inf, P_inf)).comp
      (hK_lim.prodMk_nhds (hP_lim.comp (tendsto_add_atTop_nat 1)))
    exact tendsto_nhds_unique
      (hlim.congr fun k ↦ kleinman_lyapunov_eq hQ hR hobs hK₀ (k + 1)) tendsto_const_nhds
  have hcare_res : careResidual A B R⁻¹ Q P_inf = 0 := by
    rw [← lyapunov_careClosedLoop_eq_careResidual A B Q hR hPinf_psd.isHermitian.isSymm,
      careClosedLoop_def]
    exact hlyap_lim
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    rw [hsymm]; simpa only [hsymm] using hQ.sqrt_mul_transpose_sqrt
  have hcl_hurw : (careClosedLoop A B R P_inf).IsHurwitzStable := by
    have hres_ctc : (-(careResidual A B R⁻¹ ((CFC.sqrt Q)ᵀ * CFC.sqrt Q) P_inf)).PosSemidef := by
      rw [hCTC, hcare_res, neg_zero]; exact PosSemidef.zero
    exact isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos hR hPinf_psd hres_ctc
      hobs.isContinuousDetectable
  have hEq : P_inf = P_star := eq_of_isStabilizingCARE hR.isHermitian.isSymm
    ⟨⟨hPinf_psd.isHermitian.isSymm, hcare_res⟩, hcl_hurw⟩ hPstar
  rwa [hEq] at hP_lim

/-- Convergence of `Matrix.kleinmanKSeq` to `careGain B R P_*` for any stabilizing CARE solution. -/
theorem tendsto_kleinmanKSeq_of_isStabilizingCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} {P_star : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (A - B * K₀).IsHurwitzStable) (hPstar : IsStabilizingCARE A B R Q P_star) :
    Tendsto (kleinmanKSeq A B Q R K₀) atTop (𝓝 (careGain B R P_star)) := by
  have hcont : Continuous (fun X : Matrix n n ℝ ↦ R⁻¹ * Bᵀ * X) := by fun_prop
  have hK_succ : Tendsto (fun k ↦ kleinmanKSeq A B Q R K₀ (k + 1)) atTop
      (𝓝 (careGain B R P_star)) := by
    simpa only [Function.comp_def, kleinmanKSeq_succ, careGain_def] using
      (hcont.tendsto P_star).comp (tendsto_kleinmanPSeq_of_isStabilizingCARE hQ hR hobs hK₀ hPstar)
  exact (tendsto_add_atTop_iff_nat 1).mp hK_succ

/-- **Primal Kleinman–Newton value convergence** to the unique positive-definite stabilizing CARE
solution `P_*`. -/
theorem tendsto_kleinmanPSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    ∃ P_star : Matrix n n ℝ, P_star.PosDef ∧
      IsStabilizingCARE A B R Q P_star ∧
      (∀ P : Matrix n n ℝ, P.PosDef → IsContinuousARE A B R Q P → P = P_star) ∧
      (∀ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P → P = P_star) ∧
      Tendsto (kleinmanPSeq A B Q R K₀) atTop (𝓝 P_star) := by
  have hCTC : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    have hsymm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian.isSymm.eq
    rw [hsymm]; simpa only [hsymm] using hQ.sqrt_mul_transpose_sqrt
  have hstab : IsContinuousStabilizable A B :=
    isContinuousStabilizable_iff.mpr ⟨-K₀, by simpa [Matrix.mul_neg, sub_eq_add_neg] using hK₀⟩
  obtain ⟨⟨P_star, ⟨hpos, hcare_ctc⟩, huniq_pos⟩, hall_stab⟩ :=
    existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs
  rw [hCTC] at hcare_ctc
  have hstab_star : IsStabilizingCARE A B R Q P_star := by
    simpa only [hCTC] using hall_stab P_star hpos (by rwa [hCTC])
  exact ⟨P_star, hpos, hstab_star, fun P hP_pos hP_care ↦ huniq_pos P ⟨hP_pos, by rwa [hCTC]⟩,
    fun P hP_stab ↦ eq_of_isStabilizingCARE hR.isHermitian.isSymm hP_stab hstab_star,
    tendsto_kleinmanPSeq_of_isStabilizingCARE hQ hR hobs hK₀ hstab_star⟩

/-- **Primal Kleinman–Newton gain convergence** to `careGain B R P_*`. -/
theorem tendsto_kleinmanKSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    ∃ P_star : Matrix n n ℝ, P_star.PosDef ∧
      IsStabilizingCARE A B R Q P_star ∧
      (∀ P : Matrix n n ℝ, P.PosDef → IsContinuousARE A B R Q P → P = P_star) ∧
      (∀ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P → P = P_star) ∧
      Tendsto (kleinmanKSeq A B Q R K₀) atTop (𝓝 (careGain B R P_star)) := by
  obtain ⟨P_star, hpos, hstab, huniq_pos, huniq_stab, _⟩ := tendsto_kleinmanPSeq hQ hR hobs hK₀
  exact ⟨P_star, hpos, hstab, huniq_pos, huniq_stab,
    tendsto_kleinmanKSeq_of_isStabilizingCARE hQ hR hobs hK₀ hstab⟩

end PrimalConvergence

section TerminalConvergence

variable [DecidableEq m]

omit [DecidableEq m] in
private lemma neg_system_of_antiHurwitz {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {K₀ : Matrix m n ℝ} (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (-(A - B * K₀)).IsHurwitzStable) :
    IsObservable (-A) (CFC.sqrt Q) ∧ ((-A) - (-B) * K₀).IsHurwitzStable :=
  ⟨(isObservable_neg_iff A (CFC.sqrt Q)).mpr hobs,
    by simpa [Matrix.neg_mul, sub_eq_add_neg, neg_add_rev, add_comm] using hK₀⟩

/-- Every closed-loop matrix `-(A - B * antiKleinmanKSeq A B Q R K₀ k)` is Hurwitz stable. -/
theorem isHurwitzStable_neg_antiKleinman_closedLoop {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ) :
    (-(A - B * antiKleinmanKSeq A B Q R K₀ k)).IsHurwitzStable := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  rw [← neg_sub_neg_mul]; exact isHurwitzStable_kleinman_closedLoop hQ hR hobs' hK₀' k

/-- Each terminal Kleinman–Newton iterate `(K_b^k, P_b^k)` solves the policy-evaluation
Lyapunov equation. -/
theorem antiKleinman_lyapunov_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ) :
    (A - B * antiKleinmanKSeq A B Q R K₀ k)ᵀ * antiKleinmanPSeq A B Q R K₀ k +
      antiKleinmanPSeq A B Q R K₀ k * (A - B * antiKleinmanKSeq A B Q R K₀ k) + Q +
      (antiKleinmanKSeq A B Q R K₀ k)ᵀ * R * antiKleinmanKSeq A B Q R K₀ k = 0 := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  have hlyap := kleinman_lyapunov_eq hQ hR hobs' hK₀' k
  rw [neg_sub_neg_mul] at hlyap
  rw [antiKleinmanPSeq_def, antiKleinmanKSeq_def]
  simpa only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hlyap

/-- Every terminal Kleinman–Newton value matrix `antiKleinmanPSeq A B Q R K₀ k` is negative
definite. -/
theorem posDef_neg_antiKleinmanPSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ) :
    (-antiKleinmanPSeq A B Q R K₀ k).PosDef := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  simpa only [antiKleinmanPSeq, neg_neg] using posDef_kleinmanPSeq hQ hR hobs' hK₀' k

/-- Loewner monotonicity of the terminal Kleinman–Newton sequence: `P_b^{k+1} ≥ P_b^k`. -/
theorem monotone_antiKleinmanPSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (k : ℕ) :
    (antiKleinmanPSeq A B Q R K₀ (k + 1) - antiKleinmanPSeq A B Q R K₀ k).PosSemidef := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  simpa only [antiKleinmanPSeq, sub_eq_add_neg, neg_neg, add_comm] using
    antitone_kleinmanPSeq hQ hR hobs' hK₀' k

/-- Convergence of `Matrix.antiKleinmanPSeq` to any anti-stabilizing CARE solution `P_b`. -/
theorem tendsto_antiKleinmanPSeq_of_antiStabilizingCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} {P_b : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (hcare : IsContinuousARE A B R Q P_b)
    (hanti : (-(careClosedLoop A B R P_b)).IsHurwitzStable) :
    Tendsto (antiKleinmanPSeq A B Q R K₀) atTop (𝓝 P_b) := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  have hstab' : IsStabilizingCARE (-A) (-B) R Q (-P_b) :=
    ⟨(isContinuousARE_neg_iff A B R Q P_b).mpr hcare, by rwa [careClosedLoop_neg]⟩
  simpa only [antiKleinmanPSeq_def, neg_neg] using
    (tendsto_kleinmanPSeq_of_isStabilizingCARE hQ hR hobs' hK₀' hstab').neg

/-- Convergence of `Matrix.antiKleinmanKSeq` to `careGain B R P_b` for any anti-stabilizing
CARE solution. -/
theorem tendsto_antiKleinmanKSeq_of_antiStabilizingCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} {P_b : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hobs : IsObservable A (CFC.sqrt Q))
    (hK₀ : (-(A - B * K₀)).IsHurwitzStable) (hcare : IsContinuousARE A B R Q P_b)
    (hanti : (-(careClosedLoop A B R P_b)).IsHurwitzStable) :
    Tendsto (antiKleinmanKSeq A B Q R K₀) atTop (𝓝 (careGain B R P_b)) := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  have hstab' : IsStabilizingCARE (-A) (-B) R Q (-P_b) :=
    ⟨(isContinuousARE_neg_iff A B R Q P_b).mpr hcare, by rwa [careClosedLoop_neg]⟩
  have hlim := tendsto_kleinmanKSeq_of_isStabilizingCARE hQ hR hobs' hK₀' hstab'
  rwa [careGain_neg_left] at hlim

/-- **Terminal Kleinman–Newton value convergence** to the unique negative-definite anti-stabilizing
CARE solution `P_b`. -/
theorem tendsto_antiKleinmanPSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) :
    ∃ P_b : Matrix n n ℝ, (-P_b).PosDef ∧
      IsContinuousARE A B R Q P_b ∧ (-(careClosedLoop A B R P_b)).IsHurwitzStable ∧
      (∀ P : Matrix n n ℝ, (-P).PosDef → IsContinuousARE A B R Q P → P = P_b) ∧
      (∀ P : Matrix n n ℝ, IsContinuousARE A B R Q P →
        (-(careClosedLoop A B R P)).IsHurwitzStable → P = P_b) ∧
      Tendsto (antiKleinmanPSeq A B Q R K₀) atTop (𝓝 P_b) := by
  obtain ⟨hobs', hK₀'⟩ := neg_system_of_antiHurwitz hobs hK₀
  obtain ⟨P', hpos', hstab', huniq_pos', huniq_stab', _⟩ := tendsto_kleinmanPSeq hQ hR hobs' hK₀'
  let P_b : Matrix n n ℝ := -P'
  have hcare_b : IsContinuousARE A B R Q P_b :=
    (isContinuousARE_neg_iff A B R Q P_b).mp (by simpa [P_b] using hstab'.1)
  have hanti_b : (-(careClosedLoop A B R P_b)).IsHurwitzStable := by
    have heq : careClosedLoop (-A) (-B) R P' = -(careClosedLoop A B R P_b) := by
      simpa [P_b] using careClosedLoop_neg A B R P_b
    rw [← heq]; exact hstab'.2
  refine ⟨P_b, by simpa [P_b] using hpos', hcare_b, hanti_b, fun P hP_pos hP_care ↦ ?_,
    fun P hP_care hP_anti ↦ ?_,
    tendsto_antiKleinmanPSeq_of_antiStabilizingCARE hQ hR hobs hK₀ hcare_b hanti_b⟩
  · have h := huniq_pos' (-P) hP_pos ((isContinuousARE_neg_iff A B R Q P).mpr hP_care)
    exact neg_inj.mp (by simpa [P_b] using h)
  · have h := huniq_stab' (-P) ⟨(isContinuousARE_neg_iff A B R Q P).mpr hP_care,
      by rwa [careClosedLoop_neg]⟩
    exact neg_inj.mp (by simpa [P_b] using h)

/-- **Terminal Kleinman–Newton gain convergence** to `careGain B R P_b`. -/
theorem tendsto_antiKleinmanKSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hobs : IsObservable A (CFC.sqrt Q)) (hK₀ : (-(A - B * K₀)).IsHurwitzStable) :
    ∃ P_b : Matrix n n ℝ, (-P_b).PosDef ∧
      IsContinuousARE A B R Q P_b ∧ (-(careClosedLoop A B R P_b)).IsHurwitzStable ∧
      (∀ P : Matrix n n ℝ, (-P).PosDef → IsContinuousARE A B R Q P → P = P_b) ∧
      (∀ P : Matrix n n ℝ, IsContinuousARE A B R Q P →
        (-(careClosedLoop A B R P)).IsHurwitzStable → P = P_b) ∧
      Tendsto (antiKleinmanKSeq A B Q R K₀) atTop (𝓝 (careGain B R P_b)) := by
  obtain ⟨P_b, hpos, hcare, hanti, huniq_pos, huniq_anti, _⟩ :=
    tendsto_antiKleinmanPSeq hQ hR hobs hK₀
  exact ⟨P_b, hpos, hcare, hanti, huniq_pos, huniq_anti,
    tendsto_antiKleinmanKSeq_of_antiStabilizingCARE hQ hR hobs hK₀ hcare hanti⟩

end TerminalConvergence

end KleinmanSequences

/-! ### 2. Concrete `Fin 2` Witness -/

section ConcreteWitness

private lemma isHurwitzStable_smul_one_of_neg {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c < 0) : (c • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  have h := isHurwitzStable_add_smul_one_iff (0 : Matrix n n ℝ) c
  rw [zero_add] at h
  refine h.mpr fun μ v hv h0v ↦ ?_
  have hμ : μ • v = 0 := by simpa using h0v.symm
  rcases smul_eq_zero.mp hμ with rfl | rfl
  · simpa using hc
  · exact (hv rfl).elim

private lemma kleinmanLyapunovMatrix_smul_one {n : Type*} [Fintype n] [DecidableEq n] {s b : ℝ}
    (hsb : s - b < 0) :
    kleinmanLyapunovMatrix (s • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)
        (1 : Matrix n n ℝ) (b • (1 : Matrix n n ℝ)) =
      ((1 + b ^ 2) / (-2 * (s - b))) • (1 : Matrix n n ℝ) := by
  have hcl_eq : (s • (1 : Matrix n n ℝ)) - 1 * (b • 1) = (s - b) • 1 := by
    rw [Matrix.one_mul, sub_smul]
  have hcl : ((s • (1 : Matrix n n ℝ)) - 1 * (b • 1)).IsHurwitzStable := by
    rw [hcl_eq]; exact isHurwitzStable_smul_one_of_neg hsb
  refine (eq_kleinmanLyapunovMatrix_of_lyapunov_eq_zero PosDef.one.posSemidef
    PosDef.one.posSemidef hcl ?_).symm
  rw [hcl_eq]
  simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have h1 : (1 : Matrix n n ℝ) = (1 : ℝ) • 1 := (one_smul ℝ (1 : Matrix n n ℝ)).symm
  nth_rw 3 [h1]; rw [← add_smul, ← add_smul, ← add_smul]
  have hcoeff : ((1 + b ^ 2) / (-2 * (s - b))) * (s - b) +
      (s - b) * ((1 + b ^ 2) / (-2 * (s - b))) + 1 + b * b = 0 := by
    have hne : s - b ≠ 0 := hsb.ne; field_simp; ring
  rw [hcoeff, zero_smul]

private lemma isObservable_one_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsObservable (1 : Matrix n n ℝ) (CFC.sqrt (1 : Matrix n n ℝ)) := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : CFC.sqrt (1 : Matrix n n ℝ) *ᵥ x = 0 := by simpa using hx 0
  have h1 := congrArg (fun v ↦ (CFC.sqrt (1 : Matrix n n ℝ))ᵀ *ᵥ v) h0
  have hsqrt : (CFC.sqrt (1 : Matrix n n ℝ))ᵀ * CFC.sqrt (1 : Matrix n n ℝ) = 1 := by
    have hsymm : (CFC.sqrt (1 : Matrix n n ℝ))ᵀ = CFC.sqrt (1 : Matrix n n ℝ) :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (1 : Matrix n n ℝ))).isHermitian.isSymm.eq
    rw [hsymm]
    simpa only [hsymm] using
      (PosDef.one : (1 : Matrix n n ℝ).PosDef).posSemidef.sqrt_mul_transpose_sqrt
  simpa [mulVec_mulVec, hsqrt] using h1

/-- **Concrete `Fin 2` primal and terminal Kleinman–Newton witness** on `(1, 1, 1, 1)`. -/
theorem kleinman_fin_two_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • I2
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      kleinmanPSeq I2 I2 I2 I2 K₀ 0 = (5 / 2 : ℝ) • I2 ∧
      kleinmanKSeq I2 I2 I2 I2 K₀ 1 = (5 / 2 : ℝ) • I2 ∧
      kleinmanPSeq I2 I2 I2 I2 K₀ 1 = (29 / 12 : ℝ) • I2 ∧
      (kleinmanPSeq I2 I2 I2 I2 K₀ 0 - kleinmanPSeq I2 I2 I2 I2 K₀ 1).PosDef ∧
      Tendsto (kleinmanPSeq I2 I2 I2 I2 K₀) atTop (𝓝 ((1 + Real.sqrt 2 : ℝ) • I2)) ∧
      Tendsto (kleinmanKSeq I2 I2 I2 I2 K₀) atTop (𝓝 ((1 + Real.sqrt 2 : ℝ) • I2)) ∧
      antiKleinmanPSeq I2 I2 I2 I2 0 0 = (-1 / 2 : ℝ) • I2 ∧
      antiKleinmanKSeq I2 I2 I2 I2 0 1 = (-1 / 2 : ℝ) • I2 ∧
      antiKleinmanPSeq I2 I2 I2 I2 0 1 = (-5 / 12 : ℝ) • I2 ∧
      (antiKleinmanPSeq I2 I2 I2 I2 0 1 - antiKleinmanPSeq I2 I2 I2 I2 0 0).PosDef ∧
      Tendsto (antiKleinmanPSeq I2 I2 I2 I2 0) atTop (𝓝 ((1 - Real.sqrt 2 : ℝ) • I2)) ∧
      Tendsto (antiKleinmanKSeq I2 I2 I2 I2 0) atTop (𝓝 ((1 - Real.sqrt 2 : ℝ) • I2)) := by
  intro I2 K₀
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = (0 : ℝ) • 1 := (zero_smul ℝ _).symm
  have hP0 : kleinmanPSeq I2 I2 I2 I2 K₀ 0 = (5 / 2 : ℝ) • I2 := by
    rw [kleinmanPSeq_zero]; dsimp only [I2, K₀]; nth_rw 1 [h1]
    rw [kleinmanLyapunovMatrix_smul_one (by norm_num)]; congr 1; norm_num
  have hK1 : kleinmanKSeq I2 I2 I2 I2 K₀ 1 = (5 / 2 : ℝ) • I2 := by
    rw [kleinmanKSeq_succ, hP0, careGain_def]; dsimp only [I2]; simp
  have hP1 : kleinmanPSeq I2 I2 I2 I2 K₀ 1 = (29 / 12 : ℝ) • I2 := by
    rw [kleinmanPSeq_succ, hK1]; dsimp only [I2]; nth_rw 1 [h1]
    rw [kleinmanLyapunovMatrix_smul_one (by norm_num)]; congr 1; norm_num
  have hdiff_p : (kleinmanPSeq I2 I2 I2 I2 K₀ 0 - kleinmanPSeq I2 I2 I2 I2 K₀ 1).PosDef := by
    rw [hP0, hP1, ← sub_smul]; exact PosDef.one.smul (by norm_num)
  have hK₀_stab : (I2 - I2 * K₀).IsHurwitzStable := by
    have heq : I2 - I2 * K₀ = (-1 : ℝ) • I2 := by
      dsimp only [I2, K₀]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [heq]; exact isHurwitzStable_smul_one_of_neg (by norm_num)
  have hcare_pos : careGain I2 I2 ((1 + Real.sqrt 2 : ℝ) • I2) = (1 + Real.sqrt 2 : ℝ) • I2 := by
    rw [careGain_def]; dsimp only [I2]; simp
  have hlim_P := tendsto_kleinmanPSeq_of_isStabilizingCARE PosDef.one.posSemidef PosDef.one
    isObservable_one_one hK₀_stab isStabilizingCARE_sqrtTwo_smul_one_fin_two
  have hlim_K : Tendsto (kleinmanKSeq I2 I2 I2 I2 K₀) atTop
      (𝓝 ((1 + Real.sqrt 2 : ℝ) • I2)) := by
    rw [← hcare_pos]
    exact tendsto_kleinmanKSeq_of_isStabilizingCARE PosDef.one.posSemidef
      PosDef.one isObservable_one_one hK₀_stab isStabilizingCARE_sqrtTwo_smul_one_fin_two
  have hnegB (K : Matrix (Fin 2) (Fin 2) ℝ) :
      kleinmanLyapunovMatrix (-1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) 1 1 K =
        kleinmanLyapunovMatrix ((-1 : ℝ) • 1) 1 1 1 (-K) := by
    simp only [kleinmanLyapunovMatrix_def, neg_one_smul, Matrix.neg_mul, Matrix.mul_neg,
      transpose_neg, neg_neg]
  have hPb0 : antiKleinmanPSeq I2 I2 I2 I2 0 0 = (-1 / 2 : ℝ) • I2 := by
    rw [antiKleinmanPSeq_zero]; dsimp only [I2]; rw [hnegB, neg_zero, h0]
    rw [kleinmanLyapunovMatrix_smul_one (by norm_num), ← neg_smul]; congr 1; norm_num
  have hKb1 : antiKleinmanKSeq I2 I2 I2 I2 0 1 = (-1 / 2 : ℝ) • I2 := by
    rw [antiKleinmanKSeq_succ, hPb0, careGain_def]; dsimp only [I2]; simp
  have hPb1 : antiKleinmanPSeq I2 I2 I2 I2 0 1 = (-5 / 12 : ℝ) • I2 := by
    rw [antiKleinmanPSeq_succ, hKb1]; dsimp only [I2]; rw [hnegB, ← neg_smul]
    rw [kleinmanLyapunovMatrix_smul_one (by norm_num), ← neg_smul]; congr 1; norm_num
  have hdiff_b : (antiKleinmanPSeq I2 I2 I2 I2 0 1 - antiKleinmanPSeq I2 I2 I2 I2 0 0).PosDef := by
    rw [hPb1, hPb0, ← sub_smul]; exact PosDef.one.smul (by norm_num)
  have hK₀_anti : (-(I2 - I2 * 0)).IsHurwitzStable := by
    dsimp only [I2]
    simpa using isHurwitzStable_smul_one_of_neg (n := Fin 2) (c := -1) (by norm_num)
  have hcl_neg_anti :
      (-(careClosedLoop I2 I2 I2 ((1 - Real.sqrt 2 : ℝ) • I2))).IsHurwitzStable := by
    have heq : -(careClosedLoop I2 I2 I2 ((1 - Real.sqrt 2 : ℝ) • I2)) =
        (-Real.sqrt 2 : ℝ) • I2 := by
      rw [careClosedLoop_def, careGain_def]; dsimp only [I2]; ext i j; simp; ring
    rw [heq]; exact isHurwitzStable_smul_one_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by
      norm_num)))
  have hcare_neg : careGain I2 I2 ((1 - Real.sqrt 2 : ℝ) • I2) = (1 - Real.sqrt 2 : ℝ) • I2 := by
    rw [careGain_def]; dsimp only [I2]; simp
  have hlim_Pb := tendsto_antiKleinmanPSeq_of_antiStabilizingCARE PosDef.one.posSemidef PosDef.one
    isObservable_one_one hK₀_anti isContinuousARE_neg_sqrtTwo_smul_one_fin_two hcl_neg_anti
  have hlim_Kb : Tendsto (antiKleinmanKSeq I2 I2 I2 I2 0) atTop
      (𝓝 ((1 - Real.sqrt 2 : ℝ) • I2)) := by
    rw [← hcare_neg]
    exact tendsto_antiKleinmanKSeq_of_antiStabilizingCARE
      PosDef.one.posSemidef PosDef.one isObservable_one_one hK₀_anti
      isContinuousARE_neg_sqrtTwo_smul_one_fin_two hcl_neg_anti
  exact ⟨hnt, hP0, hK1, hP1, hdiff_p, hlim_P, hlim_K, hPb0, hKb1, hPb1, hdiff_b, hlim_Pb, hlim_Kb⟩

end ConcreteWitness

end Matrix
