/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.ContinuousSolution
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kalman Controllability and Observability, PBH Rank Tests, and Lyapunov Stability Theorems

This module provides a unified linear-systems interface connecting the Kalman rank test,
controllability and observability Gramians, the Popov–Belevitch–Hautus (PBH) eigenvector and
matrix-rank tests, Kalman duality, the discrete-time Stein–Lyapunov stability theorem, and the
continuous-time Hurwitz–Lyapunov stability theorem for arbitrary positive-definite forcing
matrices `Q ≻ 0`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.Control.LinearSystems.kalmanControllabilityMatrix`,
  `PaperLib.Optimization.Control.LinearSystems.kalmanObservabilityMatrix`: Kalman controllability
  and observability matrices over any commutative ring `R`.
- `PaperLib.Optimization.Control.LinearSystems.pbhControllabilityMatrix`,
  `PaperLib.Optimization.Control.LinearSystems.pbhObservabilityMatrix`: PBH controllability and
  observability pencil matrices `[λ I - A, B]` and `[λ I - A; C]`.
- `PaperLib.Optimization.Control.LinearSystems.continuousLyapunovIntegral`: the improper
  continuous-time Lyapunov integral `∫ t in Set.Ici 0, exp (t • Aᵀ) * Q * exp (t • A)`.

## Main results

- `PaperLib.Optimization.Control.LinearSystems.transpose_kalmanControllabilityMatrix`,
  `PaperLib.Optimization.Control.LinearSystems.transpose_kalmanObservabilityMatrix`,
  `PaperLib.Optimization.Control.LinearSystems.transpose_pbhControllabilityMatrix`,
  `PaperLib.Optimization.Control.LinearSystems.transpose_pbhObservabilityMatrix`: transpose duality
  identities for Kalman and PBH matrices.
- `PaperLib.Optimization.Control.LinearSystems.rank_pbhObservabilityMatrix_eq_card_iff`,
  `PaperLib.Optimization.Control.LinearSystems.rank_pbhControllabilityMatrix_eq_card_iff`: full
  column/row rank of PBH pencils over any field `K` is equivalent to the absence of nonzero
  unexcited right/left eigenvectors.
- `PaperLib.Optimization.Control.LinearSystems.controllable_tfae_kalman_gramian_pbh`,
  `PaperLib.Optimization.Control.LinearSystems.observable_tfae_kalman_gramian_pbh`,
  `PaperLib.Optimization.Control.LinearSystems.observable_iff_dualControllable`,
  `PaperLib.Optimization.Control.LinearSystems.controllable_iff_dualObservable`: seven-way Kalman,
  Gramian, and PBH equivalences over `ℝ` and Kalman duality over arbitrary fields `K`.
- `PaperLib.Optimization.Control.LinearSystems.steinSeries_satisfies_steinLyapunov`,
  `PaperLib.Optimization.Control.LinearSystems.eq_steinSeries_of_steinLyapunov_eq`,
  `PaperLib.Optimization.Control.LinearSystems.eq_tsum_of_steinLyapunov_eq`,
  `PaperLib.Optimization.Control.LinearSystems.posSemidef_steinSeries_sub`,
  `PaperLib.Optimization.Control.LinearSystems.steinLyapunov_posDef_iff_schurStable`,
  `PaperLib.Optimization.Control.LinearSystems.steinLyapunov_exists_posDef_iff_schurStable`,
  `PaperLib.Optimization.Control.LinearSystems.steinLyapunov_forall_posDef_iff_schurStable`,
  `PaperLib.Optimization.Control.LinearSystems.steinLyapunov_posDef_iff_spectralRadius_lt_one`:
  discrete-time Stein–Lyapunov stability theorem, explicit series formula, and Loewner
  monotonicity.
- `PaperLib.Optimization.Control.LinearSystems.integrableOn_exp_transpose_mul_exp`,
  `PaperLib.Optimization.Control.LinearSystems.continuousLyapunovIntegral_apply`,
  `PaperLib.Optimization.Control.LinearSystems.isSymm_continuousLyapunovIntegral`,
  `PaperLib.Optimization.Control.LinearSystems.dotProduct_continuousLyapunovIntegral_mulVec`,
  `PaperLib.Optimization.Control.LinearSystems.posSemidef_continuousLyapunovIntegral`,
  `PaperLib.Optimization.Control.LinearSystems.posDef_continuousLyapunovIntegral`,
  `PaperLib.Optimization.Control.LinearSystems.posSemidef_continuousLyapunovIntegral_sub`,
  `PaperLib.Optimization.Control.LinearSystems.transpose_mul_continuousLyapunovIntegral_add_mul`,
  `PaperLib.Optimization.Control.LinearSystems.eq_continuousLyapunovIntegral_of_isHurwitzStable`,
  `PaperLib.Optimization.Control.LinearSystems.continuousLyapunov_posDef_iff_hurwitzStable`,
  `PaperLib.Optimization.Control.LinearSystems.continuousLyapunov_exists_posDef_iff_hurwitzStable`,
  `PaperLib.Optimization.Control.LinearSystems.continuousLyapunov_forall_posDef_iff_hurwitzStable`,
  `PaperLib.Optimization.Control.LinearSystems.continuousLyapunov_tfae`, and
  `continuousLyapunov_posDef_iff_forall_charpoly_root_re_neg` (in
  `PaperLib.Optimization.Control.LinearSystems`):
  continuous-time Lyapunov integral properties and stability theorem for arbitrary `Q ≻ 0`.

## References

* R. E. Kalman, "On the general theory of control systems", *Proceedings of the First IFAC
  Congress on Automatic Control*, Moscow, Vol. 1, 1960, pp. 481–492.
* M. L. J. Hautus, "Controllability and observability conditions of linear autonomous systems",
  *Indagationes Mathematicae* 72 (1969), pp. 443–448.
* A. M. Lyapunov, "The general problem of the stability of motion" (transl. A. T. Fuller),
  *International Journal of Control* 55 (1992), no. 3, pp. 531–773.
* B. D. O. Anderson and J. B. Moore, *Optimal Control: Linear Quadratic Methods*, Prentice-Hall,
  Englewood Cliffs, NJ, 1990, Ch. 2–4 & Appendix C, ISBN 0-13-638560-5.
* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode], Texts in Applied Mathematics 5, Springer, 1991, Ch. 6,
  ISBN 978-1-4612-8693-6, doi:10.1007/978-1-4612-4192-8.
* P. Lancaster and L. Rodman, *Algebraic Riccati Equations*, Clarendon Press, Oxford, 1995,
  Ch. 1–5, ISBN 978-0-19-853795-3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Ch. 2, 5, 7, ISBN 978-0-521-54823-6.

## Tags

controllability, observability, Kalman rank test, PBH test, Stein equation, Lyapunov stability
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PaperLib.Optimization.Control.LinearSystems

/-! ### Private Helpers -/

section PrivateHelpers

private lemma exp_transpose_mul_exp_transpose_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (t : ℝ) :
    (NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A))ᵀ =
      NormedSpace.exp (t • Aᵀ) * Qᵀ * NormedSpace.exp (t • A) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
    ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma quadForm_exp_transpose_mul_exp {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (t : ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)) *ᵥ v) =
      (NormedSpace.exp (t • A) *ᵥ v) ⬝ᵥ (Q *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
    Matrix.transpose_transpose]

private noncomputable def entryCLM {n : Type*} [Fintype n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private noncomputable def transposeCLM {n : Type*} [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

private noncomputable def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

end PrivateHelpers

/-! ### 1. Kalman Controllability and Observability Matrices and PBH Matrices -/

section KalmanMatrices

variable {n m p R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The Kalman controllability matrix `[B, A B, …, A^(|n| - 1) B]` of `(A, B)` over a commutative
ring `R`, extending `Matrix.controllabilityMatrix`. -/
def kalmanControllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) :
    Matrix n (Fin (Fintype.card n) × m) R :=
  Matrix.controllabilityMatrix A B

/-- Definitional expansion of `kalmanControllabilityMatrix`. -/
theorem kalmanControllabilityMatrix_def (A : Matrix n n R) (B : Matrix n m R) :
    kalmanControllabilityMatrix A B =
      Matrix.of fun i q ↦ (A ^ (q.1 : ℕ) * B) i q.2 := by
  rfl

/-- `kalmanControllabilityMatrix` coincides with `Matrix.controllabilityMatrix`. -/
theorem kalmanControllabilityMatrix_eq_controllabilityMatrix (A : Matrix n n R)
    (B : Matrix n m R) :
    kalmanControllabilityMatrix A B = Matrix.controllabilityMatrix A B := by
  rfl

/-- Entrywise evaluation of `kalmanControllabilityMatrix`. -/
@[simp]
theorem kalmanControllabilityMatrix_apply (A : Matrix n n R) (B : Matrix n m R) (i : n)
    (q : Fin (Fintype.card n) × m) :
    kalmanControllabilityMatrix A B i q = (A ^ (q.1 : ℕ) * B) i q.2 := by
  rfl

/-- The Kalman observability matrix stacking `C, C A, …, C A^(|n| - 1)` for `(A, C)` over a
commutative ring `R`, extending `Matrix.observabilityMatrix`. -/
def kalmanObservabilityMatrix (A : Matrix n n R) (C : Matrix p n R) :
    Matrix (Fin (Fintype.card n) × p) n R :=
  Matrix.observabilityMatrix A C

/-- Definitional expansion of `kalmanObservabilityMatrix`. -/
theorem kalmanObservabilityMatrix_def (A : Matrix n n R) (C : Matrix p n R) :
    kalmanObservabilityMatrix A C =
      Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j := by
  rfl

/-- `kalmanObservabilityMatrix` coincides with `Matrix.observabilityMatrix`. -/
theorem kalmanObservabilityMatrix_eq_observabilityMatrix (A : Matrix n n R)
    (C : Matrix p n R) :
    kalmanObservabilityMatrix A C = Matrix.observabilityMatrix A C := by
  rfl

/-- Entrywise evaluation of `kalmanObservabilityMatrix`. -/
@[simp]
theorem kalmanObservabilityMatrix_apply (A : Matrix n n R) (C : Matrix p n R)
    (q : Fin (Fintype.card n) × p) (j : n) :
    kalmanObservabilityMatrix A C q j = (C * A ^ (q.1 : ℕ)) q.2 j := by
  rfl

/-- Transpose duality between Kalman controllability and observability matrices. -/
theorem transpose_kalmanControllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) :
    (kalmanControllabilityMatrix A B)ᵀ = kalmanObservabilityMatrix Aᵀ Bᵀ :=
  Matrix.transpose_controllabilityMatrix A B

/-- Transpose duality from the Kalman observability matrix to the dual controllability matrix. -/
theorem transpose_kalmanObservabilityMatrix (A : Matrix n n R) (C : Matrix p n R) :
    (kalmanObservabilityMatrix A C)ᵀ = kalmanControllabilityMatrix Aᵀ Cᵀ :=
  Matrix.transpose_observabilityMatrix A C

end KalmanMatrices

section PBHMatrices

variable {n m p R : Type*} [DecidableEq n] [CommRing R]

/-- The Popov–Belevitch–Hautus (PBH) controllability pencil matrix `[λ I - A, B]` over a
commutative ring `R`. -/
def pbhControllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) (lam : R) :
    Matrix n (n ⊕ m) R :=
  Matrix.fromCols (lam • (1 : Matrix n n R) - A) B

/-- Definitional expansion of `pbhControllabilityMatrix`. -/
theorem pbhControllabilityMatrix_def (A : Matrix n n R) (B : Matrix n m R) (lam : R) :
    pbhControllabilityMatrix A B lam = Matrix.fromCols (lam • (1 : Matrix n n R) - A) B := by
  rfl

/-- Entrywise evaluation of `pbhControllabilityMatrix`. -/
theorem pbhControllabilityMatrix_apply (A : Matrix n n R) (B : Matrix n m R) (lam : R)
    (i : n) (j : n ⊕ m) :
    pbhControllabilityMatrix A B lam i j =
      Matrix.fromCols (lam • (1 : Matrix n n R) - A) B i j := by
  rfl

/-- Left-block entry evaluation of `pbhControllabilityMatrix`. -/
@[simp]
theorem pbhControllabilityMatrix_apply_inl (A : Matrix n n R) (B : Matrix n m R) (lam : R)
    (i j : n) :
    pbhControllabilityMatrix A B lam i (Sum.inl j) =
      (lam • (1 : Matrix n n R) - A) i j := by
  rfl

/-- Right-block entry evaluation of `pbhControllabilityMatrix`. -/
@[simp]
theorem pbhControllabilityMatrix_apply_inr (A : Matrix n n R) (B : Matrix n m R) (lam : R)
    (i : n) (j : m) :
    pbhControllabilityMatrix A B lam i (Sum.inr j) = B i j := by
  rfl

/-- The Popov–Belevitch–Hautus (PBH) observability pencil matrix `[λ I - A; C]` over a commutative
ring `R`. -/
def pbhObservabilityMatrix (A : Matrix n n R) (C : Matrix p n R) (lam : R) :
    Matrix (n ⊕ p) n R :=
  Matrix.fromRows (lam • (1 : Matrix n n R) - A) C

/-- Definitional expansion of `pbhObservabilityMatrix`. -/
theorem pbhObservabilityMatrix_def (A : Matrix n n R) (C : Matrix p n R) (lam : R) :
    pbhObservabilityMatrix A C lam = Matrix.fromRows (lam • (1 : Matrix n n R) - A) C := by
  rfl

/-- Entrywise evaluation of `pbhObservabilityMatrix`. -/
theorem pbhObservabilityMatrix_apply (A : Matrix n n R) (C : Matrix p n R) (lam : R)
    (i : n ⊕ p) (j : n) :
    pbhObservabilityMatrix A C lam i j =
      Matrix.fromRows (lam • (1 : Matrix n n R) - A) C i j := by
  rfl

/-- Top-block entry evaluation of `pbhObservabilityMatrix`. -/
@[simp]
theorem pbhObservabilityMatrix_apply_inl (A : Matrix n n R) (C : Matrix p n R) (lam : R)
    (i j : n) :
    pbhObservabilityMatrix A C lam (Sum.inl i) j =
      (lam • (1 : Matrix n n R) - A) i j := by
  rfl

/-- Bottom-block entry evaluation of `pbhObservabilityMatrix`. -/
@[simp]
theorem pbhObservabilityMatrix_apply_inr (A : Matrix n n R) (C : Matrix p n R) (lam : R)
    (i : p) (j : n) :
    pbhObservabilityMatrix A C lam (Sum.inr i) j = C i j := by
  rfl

/-- Transpose duality between the PBH controllability and observability matrices. -/
theorem transpose_pbhControllabilityMatrix (A : Matrix n n R) (B : Matrix n m R) (lam : R) :
    (pbhControllabilityMatrix A B lam)ᵀ = pbhObservabilityMatrix Aᵀ Bᵀ lam := by
  rw [pbhControllabilityMatrix_def, pbhObservabilityMatrix_def,
    Matrix.transpose_fromCols, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Transpose duality from the PBH observability matrix to the dual PBH controllability matrix. -/
theorem transpose_pbhObservabilityMatrix (A : Matrix n n R) (C : Matrix p n R) (lam : R) :
    (pbhObservabilityMatrix A C lam)ᵀ = pbhControllabilityMatrix Aᵀ Cᵀ lam := by
  rw [pbhObservabilityMatrix_def, pbhControllabilityMatrix_def,
    Matrix.transpose_fromRows, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- **PBH observability matrix rank characterization over a field**: the PBH observability matrix
`[λ I - A; C]` has full column rank `|n|` if and only if no nonzero right eigenvector `v` of `A`
with eigenvalue `λ` lies in `ker C`. -/
theorem rank_pbhObservabilityMatrix_eq_card_iff {K : Type*} [Fintype n] [Field K]
    (A : Matrix n n K) (C : Matrix p n K) (lam : K) :
    (pbhObservabilityMatrix A C lam).rank = Fintype.card n ↔
      ∀ v : n → K, A *ᵥ v = lam • v → C *ᵥ v = 0 → v = 0 := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
    injective_iff_map_eq_zero]
  constructor
  · intro h v hAv hCv
    apply h v
    rw [Matrix.mulVecLin_apply, pbhObservabilityMatrix_def, Matrix.fromRows_mulVec]
    ext i
    cases i with
    | inl a =>
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hAv]
    | inr b =>
      simp [hCv]
  · intro h v hv
    rw [Matrix.mulVecLin_apply, pbhObservabilityMatrix_def, Matrix.fromRows_mulVec] at hv
    have h1 : (lam • (1 : Matrix n n K) - A) *ᵥ v = 0 := by
      ext a
      simpa using congr_fun hv (Sum.inl a)
    have h2 : C *ᵥ v = 0 := by
      ext b
      simpa using congr_fun hv (Sum.inr b)
    have hAv : A *ᵥ v = lam • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1.symm
    exact h v hAv h2

/-- **PBH controllability matrix rank characterization over a field**: the PBH controllability
matrix `[λ I - A, B]` has full row rank `|n|` if and only if no nonzero left eigenvector `v` of
`A` with eigenvalue `λ` satisfies `v ᵥ* B = 0`. -/
theorem rank_pbhControllabilityMatrix_eq_card_iff {K : Type*} [Fintype n] [Fintype m] [Field K]
    (A : Matrix n n K) (B : Matrix n m K) (lam : K) :
    (pbhControllabilityMatrix A B lam).rank = Fintype.card n ↔
      ∀ v : n → K, v ᵥ* A = lam • v → v ᵥ* B = 0 → v = 0 := by
  rw [← Matrix.rank_transpose, transpose_pbhControllabilityMatrix,
    rank_pbhObservabilityMatrix_eq_card_iff]
  constructor
  · intro h v hvA hvB
    apply h v
    · rwa [Matrix.mulVec_transpose]
    · rwa [Matrix.mulVec_transpose]
  · intro h v hvA hvB
    apply h v
    · rwa [← Matrix.mulVec_transpose]
    · rwa [← Matrix.mulVec_transpose]

end PBHMatrices

/-! ### 2. Master Kalman, Gramian, and PBH Controllability TFAE -/

section ControllabilityTFAE

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Master controllability equivalence (Kalman, Gramian, and PBH)**: for a real matrix pair
`(A, B)`, the following seven conditions are equivalent:
1. `Matrix.IsControllable A B`;
2. `n`-step reachability from the origin;
3. arbitrary-horizon reachability from the origin;
4. full row rank `|n|` of the Kalman controllability matrix;
5. positive definiteness of the `n`-step controllability Gramian;
6. the complex PBH left-eigenvector criterion;
7. full row rank `|n|` of the complex PBH controllability matrix for all `λ ∈ ℂ`. -/
theorem controllable_tfae_kalman_gramian_pbh (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    List.TFAE
      [ Matrix.IsControllable A B,
        ∀ x : n → ℝ, ∃ u : ℕ → m → ℝ,
          Matrix.controlTrajectory A B 0 u (Fintype.card n) = x,
        ∀ x : n → ℝ, ∃ N : ℕ, ∃ u : ℕ → m → ℝ,
          Matrix.controlTrajectory A B 0 u N = x,
        (kalmanControllabilityMatrix A B).rank = Fintype.card n,
        (Matrix.controllabilityGramian A B (Fintype.card n)).PosDef,
        ∀ (lam : ℂ) (v : n → ℂ),
          v ᵥ* (A.map (algebraMap ℝ ℂ)) = lam • v →
            v ᵥ* (B.map (algebraMap ℝ ℂ)) = 0 → v = 0,
        ∀ lam : ℂ,
          (pbhControllabilityMatrix (A.map (algebraMap ℝ ℂ))
            (B.map (algebraMap ℝ ℂ)) lam).rank = Fintype.card n ] := by
  have h12 : Matrix.IsControllable A B ↔
      ∀ x : n → ℝ, ∃ u : ℕ → m → ℝ,
        Matrix.controlTrajectory A B 0 u (Fintype.card n) = x := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    exact forall_congr' fun x ↦ Matrix.mem_reachableSubmoduleUpTo_iff_exists_control
  have h13 : Matrix.IsControllable A B ↔
      ∀ x : n → ℝ, ∃ N : ℕ, ∃ u : ℕ → m → ℝ,
        Matrix.controlTrajectory A B 0 u N = x :=
    Matrix.isControllable_iff_forall_exists_control_zero
  have h14 : Matrix.IsControllable A B ↔
      (kalmanControllabilityMatrix A B).rank = Fintype.card n := by
    rw [kalmanControllabilityMatrix_eq_controllabilityMatrix,
      ← Matrix.controllabilityRank_eq_rank,
      Matrix.controllabilityRank_eq_card_iff_isControllable]
  have h15 : Matrix.IsControllable A B ↔
      (Matrix.controllabilityGramian A B (Fintype.card n)).PosDef :=
    Matrix.isControllable_iff_posDef_controllabilityGramian_card
  have h16 : Matrix.IsControllable A B ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        v ᵥ* (A.map (algebraMap ℝ ℂ)) = lam • v →
          v ᵥ* (B.map (algebraMap ℝ ℂ)) = 0 → v = 0 := by
    rw [Matrix.isControllable_real_iff_pbh]
    constructor
    · intro h lam v hvA hvB
      by_contra hv0
      apply h lam v hv0
      · rw [Matrix.transpose_map, Matrix.mulVec_transpose]
        exact hvA
      · rw [Matrix.transpose_map, Matrix.mulVec_transpose]
        exact hvB
    · intro h lam v hv0 hvA hvB
      apply hv0
      apply h lam v
      · rwa [Matrix.transpose_map, Matrix.mulVec_transpose] at hvA
      · rwa [Matrix.transpose_map, Matrix.mulVec_transpose] at hvB
  have h67 :
      (∀ (lam : ℂ) (v : n → ℂ),
        v ᵥ* (A.map (algebraMap ℝ ℂ)) = lam • v →
          v ᵥ* (B.map (algebraMap ℝ ℂ)) = 0 → v = 0) ↔
      (∀ lam : ℂ,
        (pbhControllabilityMatrix (A.map (algebraMap ℝ ℂ))
          (B.map (algebraMap ℝ ℂ)) lam).rank = Fintype.card n) :=
    forall_congr' fun lam ↦
      (rank_pbhControllabilityMatrix_eq_card_iff
        (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) lam).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 1 ↔ 6 := h16
  tfae_have 6 ↔ 7 := h67
  tfae_finish

end ControllabilityTFAE

/-! ### 3. Kalman Duality and Master Observability TFAE -/

section ObservabilityTFAE

/-- **Kalman duality (observability to controllability)** over an arbitrary field `K`:
`(A, C)` is observable if and only if the dual pair `(Aᵀ, Cᵀ)` is controllable. -/
theorem observable_iff_dualControllable {n p K : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Field K] {A : Matrix n n K} {C : Matrix p n K} :
    Matrix.IsObservable A C ↔ Matrix.IsControllable Aᵀ Cᵀ :=
  Matrix.isObservable_iff_isControllable_transpose_field

/-- **Kalman duality (controllability to observability)** over an arbitrary field `K`:
`(A, B)` is controllable if and only if the dual pair `(Aᵀ, Bᵀ)` is observable. -/
theorem controllable_iff_dualObservable {n m K : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Field K] {A : Matrix n n K} {B : Matrix n m K} :
    Matrix.IsControllable A B ↔ Matrix.IsObservable Aᵀ Bᵀ :=
  Matrix.isControllable_iff_isObservable_transpose_field

/-- **Master observability equivalence (Kalman, Gramian, and PBH)**: for a real matrix pair
`(A, C)`, the following seven conditions are equivalent:
1. `Matrix.IsObservable A C`;
2. `n`-step observability (`(C A^k) x = 0` for `k < |n|` implies `x = 0`);
3. arbitrary-horizon observability (`(C A^k) x = 0` for all `k` implies `x = 0`);
4. full column rank `|n|` of the Kalman observability matrix;
5. positive definiteness of the `n`-step observability Gramian;
6. the complex PBH right-eigenvector criterion;
7. full column rank `|n|` of the complex PBH observability matrix for all `λ ∈ ℂ`. -/
theorem observable_tfae_kalman_gramian_pbh {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    List.TFAE
      [ Matrix.IsObservable A C,
        ∀ x : n → ℝ, (∀ k < Fintype.card n, (C * A ^ k) *ᵥ x = 0) → x = 0,
        ∀ x : n → ℝ, (∀ k : ℕ, (C * A ^ k) *ᵥ x = 0) → x = 0,
        (kalmanObservabilityMatrix A C).rank = Fintype.card n,
        (Matrix.observabilityGramian A C (Fintype.card n)).PosDef,
        ∀ (lam : ℂ) (v : n → ℂ),
          (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
            (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0,
        ∀ lam : ℂ,
          (pbhObservabilityMatrix (A.map (algebraMap ℝ ℂ))
            (C.map (algebraMap ℝ ℂ)) lam).rank = Fintype.card n ] := by
  have h12 : Matrix.IsObservable A C ↔
      ∀ x : n → ℝ, (∀ k < Fintype.card n, (C * A ^ k) *ᵥ x = 0) → x = 0 := by
    rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
    exact forall_congr' fun x ↦ by
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
  have h13 : Matrix.IsObservable A C ↔
      ∀ x : n → ℝ, (∀ k : ℕ, (C * A ^ k) *ᵥ x = 0) → x = 0 :=
    Matrix.isObservable_iff_forall_eq_zero
  have h14 : Matrix.IsObservable A C ↔
      (kalmanObservabilityMatrix A C).rank = Fintype.card n := by
    rw [kalmanObservabilityMatrix_eq_observabilityMatrix,
      ← Matrix.observabilityRank_eq_rank,
      Matrix.observabilityRank_eq_card_iff_isObservable]
  have h15 : Matrix.IsObservable A C ↔
      (Matrix.observabilityGramian A C (Fintype.card n)).PosDef :=
    Matrix.isObservable_iff_posDef_observabilityGramian_card
  have h16 : Matrix.IsObservable A C ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
          (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0 := by
    rw [Matrix.isObservable_real_iff_pbh]
    constructor
    · intro h lam v hAv hCv
      by_contra hv0
      exact h lam v hv0 hAv hCv
    · intro h lam v hv0 hAv hCv
      exact hv0 (h lam v hAv hCv)
  have h67 :
      (∀ (lam : ℂ) (v : n → ℂ),
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
          (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0) ↔
      (∀ lam : ℂ,
        (pbhObservabilityMatrix (A.map (algebraMap ℝ ℂ))
          (C.map (algebraMap ℝ ℂ)) lam).rank = Fintype.card n) :=
    forall_congr' fun lam ↦
      (rank_pbhObservabilityMatrix_eq_card_iff
        (A.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)) lam).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 1 ↔ 6 := h16
  tfae_have 6 ↔ 7 := h67
  tfae_finish

end ObservabilityTFAE

/-! ### 4. Discrete-Time Stein–Lyapunov Theorem -/

section DiscreteSteinLyapunov

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma stein_eq_iff (A P Q : Matrix n n ℝ) :
    Aᵀ * P * A - P = -Q ↔ Matrix.steinLinearMap A P = Q := by
  rw [Matrix.steinLinearMap_apply]
  constructor
  · intro h
    calc
      P - Aᵀ * P * A = -(Aᵀ * P * A - P) := by abel
      _ = -(-Q) := by rw [h]
      _ = Q := neg_neg Q
  · intro h
    calc
      Aᵀ * P * A - P = -(P - Aᵀ * P * A) := by abel
      _ = -Q := by rw [h]

/-- If `A` is Schur stable, the Stein series `Matrix.steinSeries A Q` solves the discrete
Lyapunov equation `Aᵀ * P * A - P = -Q`. -/
theorem steinSeries_satisfies_steinLyapunov {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) :
    Aᵀ * Matrix.steinSeries A Q * A - Matrix.steinSeries A Q = -Q :=
  (stein_eq_iff A (Matrix.steinSeries A Q) Q).mpr (hA.steinLinearMap_steinSeries Q)

/-- If `A` is Schur stable and `Aᵀ * P * A - P = -Q`, then `P` equals the convergent Stein
series `∑' k, (Aᵀ ^ k) * Q * (A ^ k)`. -/
theorem eq_steinSeries_of_steinLyapunov_eq {A P Q : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hPQ : Aᵀ * P * A - P = -Q) :
    P = Matrix.steinSeries A Q :=
  hA.eq_steinSeries_of_steinLinearMap_eq ((stein_eq_iff A P Q).mp hPQ)

/-- Explicit `tsum` formula for the unique solution of the discrete Stein–Lyapunov equation
`Aᵀ * P * A - P = -Q` under Schur stability. -/
theorem eq_tsum_of_steinLyapunov_eq {A P Q : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hPQ : Aᵀ * P * A - P = -Q) :
    P = ∑' k : ℕ, (Aᵀ ^ k) * Q * (A ^ k) := by
  rw [eq_steinSeries_of_steinLyapunov_eq hA hPQ, Matrix.steinSeries_def]

/-- Loewner monotonicity of `Matrix.steinSeries A` in the forcing matrix `Q`: for Schur-stable `A`,
`Q₁ ⪯ Q₂` implies `steinSeries A Q₁ ⪯ steinSeries A Q₂`. -/
theorem posSemidef_steinSeries_sub {A Q₁ Q₂ : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hQ : (Q₂ - Q₁).PosSemidef) :
    (Matrix.steinSeries A Q₂ - Matrix.steinSeries A Q₁).PosSemidef := by
  have hsub : Matrix.steinSeries A Q₂ - Matrix.steinSeries A Q₁ =
      Matrix.steinSeries A (Q₂ - Q₁) := by
    rw [← hA.steinLinearEquiv_symm_apply Q₂, ← hA.steinLinearEquiv_symm_apply Q₁,
      ← hA.steinLinearEquiv_symm_apply (Q₂ - Q₁), map_sub]
  rw [hsub]
  exact hA.posSemidef_steinSeries hQ

/-- **Discrete Stein–Lyapunov theorem (fixed `Q ≻ 0`, unique solution)**: for any positive-definite
`Q`, the equation `Aᵀ * P * A - P = -Q` admits a unique positive-definite solution `P` if and only
if `A` is Schur stable. -/
theorem steinLyapunov_posDef_iff_schurStable {A Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q) ↔ A.IsSchurStable := by
  constructor
  · rintro ⟨P, ⟨hP, hEq⟩, _⟩
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, Q, hP, hQ, (stein_eq_iff A P Q).mp hEq⟩
  · intro hA
    refine ⟨Matrix.steinSeries A Q,
      ⟨hA.posDef_steinSeries hQ, steinSeries_satisfies_steinLyapunov hA Q⟩, ?_⟩
    rintro P ⟨_, hEq⟩
    exact eq_steinSeries_of_steinLyapunov_eq hA hEq

/-- **Discrete Stein–Lyapunov theorem (fixed `Q ≻ 0`, existence)**: for any positive-definite `Q`,
there exists a positive-definite solution `P` to `Aᵀ * P * A - P = -Q` if and only if `A` is Schur
stable. -/
theorem steinLyapunov_exists_posDef_iff_schurStable {A Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q) ↔ A.IsSchurStable := by
  constructor
  · rintro ⟨P, hP, hEq⟩
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, Q, hP, hQ, (stein_eq_iff A P Q).mp hEq⟩
  · intro hA
    exact ⟨Matrix.steinSeries A Q, hA.posDef_steinSeries hQ,
      steinSeries_satisfies_steinLyapunov hA Q⟩

/-- **Discrete Stein–Lyapunov theorem (universal `Q ≻ 0`)**: every positive-definite `Q` yields a
unique positive-definite solution `P` to `Aᵀ * P * A - P = -Q` if and only if `A` is Schur
stable. -/
theorem steinLyapunov_forall_posDef_iff_schurStable (A : Matrix n n ℝ) :
    (∀ Q : Matrix n n ℝ, Q.PosDef →
      ∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q) ↔ A.IsSchurStable := by
  constructor
  · intro h
    exact (steinLyapunov_posDef_iff_schurStable Matrix.PosDef.one).mp (h 1 Matrix.PosDef.one)
  · intro hA Q hQ
    exact (steinLyapunov_posDef_iff_schurStable hQ).mpr hA

omit [DecidableEq n] in
/-- **Discrete Stein–Lyapunov spectral radius characterization**: on a nonempty state index type,
unique positive-definite solvability of `Aᵀ * P * A - P = -Q` for any `Q ≻ 0` is equivalent to
the complex spectral radius of `A` being strictly less than `1`. -/
theorem steinLyapunov_posDef_iff_spectralRadius_lt_one [Nonempty n] {A Q : Matrix n n ℝ}
    (hQ : Q.PosDef) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q) ↔
      spectralRadius ℂ (A.map Complex.ofRealHom) < 1 := by
  classical
  exact (steinLyapunov_posDef_iff_schurStable hQ).trans
    Matrix.isSchurStable_iff_spectralRadius_lt_one

end DiscreteSteinLyapunov

/-! ### 5. Continuous-Time Lyapunov Integral and Stability Theorem -/

section ContinuousLyapunov

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The improper continuous-time Lyapunov integral
`∫ t in Set.Ici 0, exp (t • Aᵀ) * Q * exp (t • A)` solving `Aᵀ * P + P * A = -Q` when `A` is
Hurwitz stable. -/
noncomputable def continuousLyapunovIntegral (A Q : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)

/-- Definitional expansion of `continuousLyapunovIntegral`. -/
theorem continuousLyapunovIntegral_def (A Q : Matrix n n ℝ) :
    continuousLyapunovIntegral A Q =
      ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A) := by
  rfl

/-- Under Hurwitz stability of `A`, the continuous Lyapunov integrand
`t ↦ exp (t • Aᵀ) * Q * exp (t • A)` is Bochner integrable on `[0, ∞)`. -/
theorem integrableOn_exp_transpose_mul_exp {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (Q : Matrix n n ℝ) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A))
      (Set.Ici (0 : ℝ)) := by
  simpa only [Matrix.transpose_transpose] using
    hA.transpose.integrableOn_exp_smul_mul_exp_smul_transpose Q

/-- Under Hurwitz stability of `A`, entrywise evaluation of `continuousLyapunovIntegral`. -/
theorem continuousLyapunovIntegral_apply {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (Q : Matrix n n ℝ) (i j : n) :
    continuousLyapunovIntegral A Q i j =
      ∫ t in Set.Ici (0 : ℝ),
        (NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)) i j := by
  have hf := integrableOn_exp_transpose_mul_exp hA Q
  rw [continuousLyapunovIntegral_def]
  exact ((entryCLM i j).integral_comp_comm hf).symm

/-- If `Q` is symmetric, then `continuousLyapunovIntegral A Q` is symmetric. -/
theorem isSymm_continuousLyapunovIntegral (A : Matrix n n ℝ) {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) :
    (continuousLyapunovIntegral A Q).IsSymm := by
  let f : ℝ → Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)
  by_cases hf : IntegrableOn f (Set.Ici (0 : ℝ))
  · rw [Matrix.IsSymm, continuousLyapunovIntegral_def]
    have h := (transposeCLM (n := n)).integral_comp_comm hf
    change transposeCLM (∫ t in Set.Ici (0 : ℝ), f t) = ∫ t in Set.Ici (0 : ℝ), f t
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    change (NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A))ᵀ =
      NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)
    rw [exp_transpose_mul_exp_transpose_eq, hQ.eq]
  · have hzero : continuousLyapunovIntegral A Q = 0 := integral_undef hf
    rw [hzero]
    exact Matrix.isSymm_zero

/-- Under Hurwitz stability of `A`, the quadratic form of `continuousLyapunovIntegral A Q` equals
the improper integral `∫ t in [0, ∞), (exp (t • A) *ᵥ v) ⬝ᵥ (Q *ᵥ (exp (t • A) *ᵥ v))`. -/
theorem dotProduct_continuousLyapunovIntegral_mulVec {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (Q : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (continuousLyapunovIntegral A Q *ᵥ v) =
      ∫ t in Set.Ici (0 : ℝ),
        (NormedSpace.exp (t • A) *ᵥ v) ⬝ᵥ (Q *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) := by
  have hf := integrableOn_exp_transpose_mul_exp hA Q
  rw [continuousLyapunovIntegral_def]
  have h := (quadFormCLM v).integral_comp_comm hf
  change quadFormCLM v (∫ t in Set.Ici (0 : ℝ), _) = _
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦
    quadForm_exp_transpose_mul_exp A Q t v

/-- If `Q` is positive semidefinite, then `continuousLyapunovIntegral A Q` is positive
semidefinite. -/
theorem posSemidef_continuousLyapunovIntegral (A : Matrix n n ℝ) {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) :
    (continuousLyapunovIntegral A Q).PosSemidef := by
  let f : ℝ → Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)
  by_cases hf : IntegrableOn f (Set.Ici (0 : ℝ))
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_continuousLyapunovIntegral A hQ.isHermitian.isSymm).eq
    · rw [star_trivial]
      have hq := (quadFormCLM v).integral_comp_comm hf
      have hval : v ⬝ᵥ (continuousLyapunovIntegral A Q *ᵥ v) =
          quadFormCLM v (∫ t in Set.Ici (0 : ℝ), f t) := rfl
      rw [hval, ← hq]
      refine setIntegral_nonneg measurableSet_Ici fun t _ ↦ ?_
      change 0 ≤ v ⬝ᵥ ((NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)) *ᵥ v)
      rw [quadForm_exp_transpose_mul_exp]
      simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (NormedSpace.exp (t • A) *ᵥ v)
  · have hzero : continuousLyapunovIntegral A Q = 0 := integral_undef hf
    rw [hzero]
    exact Matrix.PosSemidef.zero

/-- Under Hurwitz stability of `A`, if `Q` is positive definite, then
`continuousLyapunovIntegral A Q` is positive definite. -/
theorem posDef_continuousLyapunovIntegral {A Q : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (hQ : Q.PosDef) :
    (continuousLyapunovIntegral A Q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_continuousLyapunovIntegral A hQ.isHermitian.isSymm).eq
  · rw [star_trivial, dotProduct_continuousLyapunovIntegral_mulVec hA Q v]
    let g : ℝ → ℝ :=
      fun t ↦ (NormedSpace.exp (t • A) *ᵥ v) ⬝ᵥ (Q *ᵥ (NormedSpace.exp (t • A) *ᵥ v))
    -- Step 1: nonnegativity, strict positivity at t = 0, continuity, and integrability of g
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
      simpa [g, star_trivial] using
        hQ.posSemidef.dotProduct_mulVec_nonneg (NormedSpace.exp (t • A) *ᵥ v)
    have hg0 : 0 < g 0 := by
      have hpos := hQ.dotProduct_mulVec_pos hv
      simpa [g, star_trivial, Matrix.one_mulVec] using hpos
    have hg_cont : Continuous g := by
      have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
        continuous_iff_continuousAt.mpr fun t ↦ (Matrix.hasDerivAt_exp_smul_right A t).continuousAt
      have hvec : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ v :=
        hexp.matrix_mulVec continuous_const
      exact hvec.dotProduct (continuous_const.matrix_mulVec hvec)
    have hg_int : IntegrableOn g (Set.Ici (0 : ℝ)) := by
      have hf := integrableOn_exp_transpose_mul_exp hA Q
      have hcomp : IntegrableOn
          (fun t : ℝ ↦
            quadFormCLM v (NormedSpace.exp (t • Aᵀ) * Q * NormedSpace.exp (t • A)))
          (Set.Ici (0 : ℝ)) := (quadFormCLM v).integrable_comp hf
      exact hcomp.congr_fun (fun t _ ↦ quadForm_exp_transpose_mul_exp A Q t v) measurableSet_Ici
    -- Step 2: lower bound g > g 0 / 2 on a compact neighborhood [0, δ / 2] ⊆ [0, ∞)
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 / 2 < g t :=
      hg_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hg0))
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ, hδpos, hδ⟩
    have hsub : Set.Icc (0 : ℝ) (δ / 2) ⊆ Set.Ici (0 : ℝ) := fun t ht ↦ ht.1
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ g 0 / 2) (Set.Icc (0 : ℝ) (δ / 2)) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    -- Step 3: integrate the lower bound over [0, δ / 2] and extend to [0, ∞) by nonnegativity
    have hmono1 :
        ∫ t in Set.Icc (0 : ℝ) (δ / 2), g 0 / 2 ≤
          ∫ t in Set.Icc (0 : ℝ) (δ / 2), g t := by
      refine setIntegral_mono_on hconst_int (hg_int.mono_set hsub) measurableSet_Icc
        fun t ht ↦ le_of_lt (hδ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    have hmono2 :
        ∫ t in Set.Icc (0 : ℝ) (δ / 2), g t ≤ ∫ t in Set.Ici (0 : ℝ), g t :=
      setIntegral_mono_set hg_int (Eventually.of_forall hg_nonneg)
        (Eventually.of_forall hsub)
    have hconst_val :
        ∫ _t in Set.Icc (0 : ℝ) (δ / 2), g 0 / 2 = (δ / 2) * (g 0 / 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have hpos_prod : 0 < (δ / 2) * (g 0 / 2) := by positivity
    exact lt_of_lt_of_le hpos_prod (hconst_val ▸ hmono1.trans hmono2)

/-- Loewner monotonicity of `continuousLyapunovIntegral A` in the forcing matrix `Q`:
for Hurwitz-stable `A`, `Q₁ ⪯ Q₂` implies
`continuousLyapunovIntegral A Q₁ ⪯ continuousLyapunovIntegral A Q₂`. -/
theorem posSemidef_continuousLyapunovIntegral_sub {A Q₁ Q₂ : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hQ : (Q₂ - Q₁).PosSemidef) :
    (continuousLyapunovIntegral A Q₂ - continuousLyapunovIntegral A Q₁).PosSemidef := by
  have hf₂ := integrableOn_exp_transpose_mul_exp hA Q₂
  have hf₁ := integrableOn_exp_transpose_mul_exp hA Q₁
  have hsub : continuousLyapunovIntegral A Q₂ - continuousLyapunovIntegral A Q₁ =
      continuousLyapunovIntegral A (Q₂ - Q₁) := by
    rw [continuousLyapunovIntegral_def, continuousLyapunovIntegral_def,
      continuousLyapunovIntegral_def, ← integral_sub hf₂ hf₁]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact posSemidef_continuousLyapunovIntegral A hQ

/-- **Continuous Lyapunov equation**: if `A` is Hurwitz stable, then
`P = continuousLyapunovIntegral A Q` satisfies `Aᵀ * P + P * A = -Q`. -/
theorem transpose_mul_continuousLyapunovIntegral_add_mul {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (Q : Matrix n n ℝ) :
    Aᵀ * continuousLyapunovIntegral A Q + continuousLyapunovIntegral A Q * A = -Q := by
  have hAt : Aᵀ.IsHurwitzStable := hA.transpose
  have hunit := Matrix.isUnit_lyapunovLeftRightCLM_of_isHurwitzStable hAt
  have hcancel := congrArg (fun g : Matrix n n ℝ →L[ℝ] Matrix n n ℝ ↦ g Q)
    (Ring.mul_inverse_cancel (Matrix.lyapunovLeftRightCLM Aᵀ) hunit)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    one_apply_eq_self] at hcancel
  rw [Matrix.ringInverse_lyapunovLeftRightCLM_eq_neg_integral hAt Q, map_neg,
    Matrix.lyapunovLeftRightCLM_apply] at hcancel
  simp only [Matrix.transpose_transpose] at hcancel
  change -(Aᵀ * continuousLyapunovIntegral A Q + continuousLyapunovIntegral A Q * A) = Q at hcancel
  exact neg_eq_iff_eq_neg.mp hcancel

/-- **Uniqueness of solutions to the continuous Lyapunov equation**: if `A` is Hurwitz stable and
`Aᵀ * P + P * A = -Q`, then `P = continuousLyapunovIntegral A Q`. -/
theorem eq_continuousLyapunovIntegral_of_isHurwitzStable {A P Q : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hP : Aᵀ * P + P * A = -Q) :
    P = continuousLyapunovIntegral A Q := by
  have hzero : Aᵀ * P + P * A + Q = 0 := by rw [hP, neg_add_cancel]
  exact Matrix.eq_lyapunovIntegral_of_isHurwitzStable hA hzero

/-- **Continuous Lyapunov stability theorem (fixed `Q ≻ 0`, unique solution)**: for any
positive-definite `Q`, the equation `Aᵀ * P + P * A = -Q` admits a unique positive-definite
solution `P` if and only if `A` is Hurwitz stable. -/
theorem continuousLyapunov_posDef_iff_hurwitzStable {A Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q) ↔ A.IsHurwitzStable := by
  constructor
  · rintro ⟨P, ⟨hP, hEq⟩, _⟩
    exact Matrix.isHurwitzStable_of_posDef_lyapunov hP (by rwa [hEq, neg_neg])
  · intro hA
    refine ⟨continuousLyapunovIntegral A Q,
      ⟨posDef_continuousLyapunovIntegral hA hQ,
        transpose_mul_continuousLyapunovIntegral_add_mul hA Q⟩, ?_⟩
    rintro P ⟨_, hEq⟩
    exact eq_continuousLyapunovIntegral_of_isHurwitzStable hA hEq

/-- **Continuous Lyapunov stability theorem (fixed `Q ≻ 0`, existence)**: for any
positive-definite `Q`, there exists a positive-definite solution `P` to `Aᵀ * P + P * A = -Q`
if and only if `A` is Hurwitz stable. -/
theorem continuousLyapunov_exists_posDef_iff_hurwitzStable {A Q : Matrix n n ℝ}
    (hQ : Q.PosDef) :
    (∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q) ↔ A.IsHurwitzStable := by
  constructor
  · rintro ⟨P, hP, hEq⟩
    exact Matrix.isHurwitzStable_of_posDef_lyapunov hP (by rwa [hEq, neg_neg])
  · intro hA
    exact ⟨continuousLyapunovIntegral A Q, posDef_continuousLyapunovIntegral hA hQ,
      transpose_mul_continuousLyapunovIntegral_add_mul hA Q⟩

/-- **Continuous Lyapunov stability theorem (universal `Q ≻ 0`)**: every positive-definite `Q`
yields a unique positive-definite solution `P` to `Aᵀ * P + P * A = -Q` if and only if `A` is
Hurwitz stable. -/
theorem continuousLyapunov_forall_posDef_iff_hurwitzStable (A : Matrix n n ℝ) :
    (∀ Q : Matrix n n ℝ, Q.PosDef →
      ∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q) ↔ A.IsHurwitzStable := by
  constructor
  · intro h
    exact (continuousLyapunov_posDef_iff_hurwitzStable Matrix.PosDef.one).mp
      (h 1 Matrix.PosDef.one)
  · intro hA Q hQ
    exact (continuousLyapunov_posDef_iff_hurwitzStable hQ).mpr hA

/-- **Continuous Lyapunov eigenvalue real-part characterization**: for any positive-definite `Q`,
unique positive-definite solvability of `Aᵀ * P + P * A = -Q` is equivalent to every complex root
of `A.charpoly` having strictly negative real part. -/
theorem continuousLyapunov_posDef_iff_forall_charpoly_root_re_neg {A Q : Matrix n n ℝ}
    (hQ : Q.PosDef) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q) ↔
      ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re < 0 :=
  (continuousLyapunov_posDef_iff_hurwitzStable hQ).trans Matrix.isHurwitzStable_iff

/-- **Master continuous Lyapunov TFAE**: equivalence of Hurwitz stability, strictly negative
complex eigenvalue real parts, universal unique positive-definite Lyapunov solvability, and
existence of a positive-definite Lyapunov pair `(P, Q)`. -/
theorem continuousLyapunov_tfae (A : Matrix n n ℝ) :
    List.TFAE
      [ A.IsHurwitzStable,
        ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re < 0,
        ∀ Q : Matrix n n ℝ, Q.PosDef →
          ∃! P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q,
        ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ Aᵀ * P + P * A = -Q ] := by
  tfae_have 1 ↔ 2 := Matrix.isHurwitzStable_iff
  tfae_have 1 ↔ 3 := (continuousLyapunov_forall_posDef_iff_hurwitzStable A).symm
  tfae_have 1 ↔ 4 := by
    constructor
    · intro hA
      exact ⟨continuousLyapunovIntegral A 1, 1,
        posDef_continuousLyapunovIntegral hA Matrix.PosDef.one, Matrix.PosDef.one,
        transpose_mul_continuousLyapunovIntegral_add_mul hA 1⟩
    · rintro ⟨P, Q, hP, hQ, hEq⟩
      exact (continuousLyapunov_exists_posDef_iff_hurwitzStable hQ).mp ⟨P, hP, hEq⟩
  tfae_finish

end ContinuousLyapunov

/-! ### 6. Non-Degenerate Positive and Negative `Fin 2` Examples -/

section Examples

-- Positive controllable `Fin 2` example: double integrator `A = !![0, 1; 0, 0]`, `B = !![0; 1]`
-- satisfies all seven equivalent controllability conditions, with Kalman rank `2` and identity
-- `2`-step controllability Gramian.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    Matrix.IsControllable A B ∧
      (kalmanControllabilityMatrix A B).rank = 2 ∧
      (Matrix.controllabilityGramian A B 2).PosDef ∧
      ∀ lam : ℂ,
        (pbhControllabilityMatrix (A.map (algebraMap ℝ ℂ))
          (B.map (algebraMap ℝ ℂ)) lam).rank = 2 := by
  intro A B
  have hgram : Matrix.controllabilityGramian A B 2 = 1 := by
    rw [Matrix.controllabilityGramian_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Finset.sum_range_succ, Matrix.mul_apply]
  have hpos : (Matrix.controllabilityGramian A B 2).PosDef := by
    rw [hgram]
    exact Matrix.PosDef.one
  have htfae := controllable_tfae_kalman_gramian_pbh A B
  have hctrl : Matrix.IsControllable A B := (htfae.out 1 5).mpr hpos
  have hrank : (kalmanControllabilityMatrix A B).rank = 2 := by
    simpa using (htfae.out 1 4).mp hctrl
  have hpbh : ∀ lam : ℂ,
      (pbhControllabilityMatrix (A.map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)) lam).rank = 2 := by
    simpa using (htfae.out 1 7).mp hctrl
  exact ⟨hctrl, hrank, hpos, hpbh⟩

-- Negative uncontrollable `Fin 2` example: diagonal `A = !![1, 0; 0, 2]`, `B = !![1; 0]` fails
-- controllability, Kalman full rank, Gramian positive definiteness, and the PBH rank test at
-- `λ = 2`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    ¬ Matrix.IsControllable A B ∧
      (kalmanControllabilityMatrix A B).rank ≠ 2 ∧
      ¬ (Matrix.controllabilityGramian A B 2).PosDef ∧
      (pbhControllabilityMatrix (A.map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)) (2 : ℂ)).rank ≠ 2 := by
  intro A B
  have hvA : (![0, 1] : Fin 2 → ℂ) ᵥ* (A.map (algebraMap ℝ ℂ)) = (2 : ℂ) • ![0, 1] := by
    ext i
    fin_cases i <;> simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hvB : (![0, 1] : Fin 2 → ℂ) ᵥ* (B.map (algebraMap ℝ ℂ)) = 0 := by
    ext j
    fin_cases j
    simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hv_ne : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have h1 := congr_fun h 1
    simp at h1
  have hnot_pbh :
      ¬ (∀ (lam : ℂ) (v : Fin 2 → ℂ),
        v ᵥ* (A.map (algebraMap ℝ ℂ)) = lam • v →
          v ᵥ* (B.map (algebraMap ℝ ℂ)) = 0 → v = 0) :=
    fun h ↦ hv_ne (h (2 : ℂ) ![0, 1] hvA hvB)
  have htfae := controllable_tfae_kalman_gramian_pbh A B
  have hnot_ctrl : ¬ Matrix.IsControllable A B := mt (htfae.out 1 6).mp hnot_pbh
  have hnot_rank : (kalmanControllabilityMatrix A B).rank ≠ 2 := by
    intro hr
    exact hnot_ctrl ((htfae.out 1 4).mpr (by simpa using hr))
  have hnot_gram : ¬ (Matrix.controllabilityGramian A B 2).PosDef :=
    mt (htfae.out 1 5).mpr hnot_ctrl
  have hnot_pbh2 :
      (pbhControllabilityMatrix (A.map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)) (2 : ℂ)).rank ≠ 2 := by
    intro hr
    have hcond := (rank_pbhControllabilityMatrix_eq_card_iff
      (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) (2 : ℂ)).mp (by simpa using hr)
    exact hv_ne (hcond ![0, 1] hvA hvB)
  exact ⟨hnot_ctrl, hnot_rank, hnot_gram, hnot_pbh2⟩

-- Positive observable `Fin 2` example: `A = !![0, 1; 0, 0]`, `C = !![1, 0]` satisfies all seven
-- equivalent observability conditions, with Kalman rank `2` and identity `2`-step observability
-- Gramian.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    Matrix.IsObservable A C ∧
      (kalmanObservabilityMatrix A C).rank = 2 ∧
      (Matrix.observabilityGramian A C 2).PosDef ∧
      ∀ lam : ℂ,
        (pbhObservabilityMatrix (A.map (algebraMap ℝ ℂ))
          (C.map (algebraMap ℝ ℂ)) lam).rank = 2 := by
  intro A C
  have hgram : Matrix.observabilityGramian A C 2 = 1 := by
    rw [Matrix.observabilityGramian_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, C, Finset.sum_range_succ, Matrix.mul_apply]
  have hpos : (Matrix.observabilityGramian A C 2).PosDef := by
    rw [hgram]
    exact Matrix.PosDef.one
  have htfae := observable_tfae_kalman_gramian_pbh A C
  have hobs : Matrix.IsObservable A C := (htfae.out 1 5).mpr hpos
  have hrank : (kalmanObservabilityMatrix A C).rank = 2 := by
    simpa using (htfae.out 1 4).mp hobs
  have hpbh : ∀ lam : ℂ,
      (pbhObservabilityMatrix (A.map (algebraMap ℝ ℂ))
        (C.map (algebraMap ℝ ℂ)) lam).rank = 2 := by
    simpa using (htfae.out 1 7).mp hobs
  exact ⟨hobs, hrank, hpos, hpbh⟩

-- Negative unobservable `Fin 2` example: diagonal `A = !![1, 0; 0, 2]`, `C = !![1, 0]` fails
-- observability, Kalman full rank, Gramian positive definiteness, and the PBH rank test at `λ = 2`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    ¬ Matrix.IsObservable A C ∧
      (kalmanObservabilityMatrix A C).rank ≠ 2 ∧
      ¬ (Matrix.observabilityGramian A C 2).PosDef ∧
      (pbhObservabilityMatrix (A.map (algebraMap ℝ ℂ))
        (C.map (algebraMap ℝ ℂ)) (2 : ℂ)).rank ≠ 2 := by
  intro A C
  have hvA : (A.map (algebraMap ℝ ℂ)) *ᵥ (![0, 1] : Fin 2 → ℂ) = (2 : ℂ) • ![0, 1] := by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hvC : (C.map (algebraMap ℝ ℂ)) *ᵥ (![0, 1] : Fin 2 → ℂ) = 0 := by
    ext j
    fin_cases j
    simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_ne : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have h1 := congr_fun h 1
    simp at h1
  have hnot_pbh :
      ¬ (∀ (lam : ℂ) (v : Fin 2 → ℂ),
        (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v →
          (C.map (algebraMap ℝ ℂ)) *ᵥ v = 0 → v = 0) :=
    fun h ↦ hv_ne (h (2 : ℂ) ![0, 1] hvA hvC)
  have htfae := observable_tfae_kalman_gramian_pbh A C
  have hnot_obs : ¬ Matrix.IsObservable A C := mt (htfae.out 1 6).mp hnot_pbh
  have hnot_rank : (kalmanObservabilityMatrix A C).rank ≠ 2 := by
    intro hr
    exact hnot_obs ((htfae.out 1 4).mpr (by simpa using hr))
  have hnot_gram : ¬ (Matrix.observabilityGramian A C 2).PosDef :=
    mt (htfae.out 1 5).mpr hnot_obs
  have hnot_pbh2 :
      (pbhObservabilityMatrix (A.map (algebraMap ℝ ℂ))
        (C.map (algebraMap ℝ ℂ)) (2 : ℂ)).rank ≠ 2 := by
    intro hr
    have hcond := (rank_pbhObservabilityMatrix_eq_card_iff
      (A.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)) (2 : ℂ)).mp (by simpa using hr)
    exact hv_ne (hcond ![0, 1] hvA hvC)
  exact ⟨hnot_obs, hnot_rank, hnot_gram, hnot_pbh2⟩

-- Positive and negative discrete Stein–Lyapunov `Fin 2` examples:
-- `A = (1 / 2) • I₂` is Schur stable with unique solution `P = (4 / 3) • I₂` for `Q = I₂`,
-- whereas `I₂` is not Schur stable and admits no positive-definite Stein–Lyapunov solution.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (A.IsSchurStable ∧ P.PosDef ∧ Aᵀ * P * A - P = -Q ∧ Matrix.steinSeries A Q = P) ∧
      (¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable ∧
        ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
          X.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X * 1 - X = -Q) := by
  intro A Q P
  have hA : A.IsSchurStable := by
    refine Matrix.isSchurStable_smul_one ?_
    norm_num
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hEq : Aᵀ * P * A - P = -Q := by
    simp only [A, P, Q, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, mul_one, smul_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hser : Matrix.steinSeries A Q = P :=
    (eq_steinSeries_of_steinLyapunov_eq hA hEq).symm
  have hnot_ex :
      ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
        X.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X * 1 - X = -Q := by
    rintro ⟨X, _, hX⟩
    simp only [Matrix.transpose_one, one_mul, mul_one, sub_self] at hX
    have h00 := congr_fun (congr_fun hX 0) 0
    simp [Q] at h00
  have hnot_schur : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable :=
    mt (steinLyapunov_exists_posDef_iff_schurStable Matrix.PosDef.one).mpr hnot_ex
  exact ⟨⟨hA, hP, hEq, hser⟩, ⟨hnot_schur, hnot_ex⟩⟩

-- Positive and negative continuous Lyapunov `Fin 2` examples:
-- `A = -I₂` is Hurwitz stable with unique solution `P = I₂` for `Q = 2 • I₂`,
-- whereas neither `0` nor `I₂` is Hurwitz stable or admits a positive-definite Lyapunov solution.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    (A.IsHurwitzStable ∧ P.PosDef ∧ Q.PosDef ∧ Aᵀ * P + P * A = -Q ∧
        continuousLyapunovIntegral A Q = P) ∧
      (¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable ∧
        ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
          X.PosDef ∧ (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X + X * 0 =
            -(1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable ∧
        ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
          X.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X + X * 1 =
            -(1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A Q P
  have hA : A.IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hP : P.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hEq : Aᵀ * P + P * A = -Q := by
    simp only [A, P, Q, Matrix.transpose_neg, Matrix.transpose_one,
      mul_one, one_mul, ← two_smul ℝ]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hint : continuousLyapunovIntegral A Q = P :=
    (eq_continuousLyapunovIntegral_of_isHurwitzStable hA hEq).symm
  have hnot0 : ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable :=
    Matrix.not_isHurwitzStable_zero
  have hnot0_ex :
      ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
        X.PosDef ∧ (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X + X * 0 =
          -(1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    mt (continuousLyapunov_exists_posDef_iff_hurwitzStable Matrix.PosDef.one).mp hnot0
  have hnot1 : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable :=
    Matrix.not_isHurwitzStable_one
  have hnot1_ex :
      ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
        X.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X + X * 1 =
          -(1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    mt (continuousLyapunov_exists_posDef_iff_hurwitzStable Matrix.PosDef.one).mp hnot1
  exact ⟨⟨hA, hP, hQ, hEq, hint⟩, ⟨hnot0, hnot0_ex⟩, ⟨hnot1, hnot1_ex⟩⟩

end Examples

end PaperLib.Optimization.Control.LinearSystems
