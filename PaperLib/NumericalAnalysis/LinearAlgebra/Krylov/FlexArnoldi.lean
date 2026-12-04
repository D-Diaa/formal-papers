/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HessenbergGivens

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constructive Flexible Arnoldi Iteration and Smoothness in Parameters

Develops the constructive nonlinear-preconditioner Modified Gram–Schmidt flexible Arnoldi iteration
on `EuclideanSpace 𝕜 I`, non-breakdown realization, reduction to right-preconditioned standard
Arnoldi, `ContDiffAt ℝ n` smoothness of the flexible Arnoldi factors and Givens sines under
non-breakdown alone, and concrete `Fin 3` benchmark and sharpness witnesses:

1. **Constructive flexible MGS Arnoldi (`PaperLib.Matrix.flexArnoldiVec`,
   `PaperLib.Matrix.flexArnoldiColCoeff`, `PaperLib.Matrix.flexArnoldiRes`,
   `PaperLib.Matrix.flexArnoldiSubdiag`, `PaperLib.Matrix.flexArnoldiZ`,
   `PaperLib.Matrix.flexArnoldiV`, `PaperLib.Matrix.flexArnoldiH`,
   `PaperLib.Matrix.arnoldiGivensSines`)**: unconditional upper-Hessenberg structure,
   `A * Z = V * H`, initial vector alignment `r₀ = ‖r₀‖ • V e₀`, nonnegative real Arnoldi–Givens
   sines, orthonormal columns and realization of `Matrix.IsFlexibleArnoldi` together with
   `IsUnit (hessenbergGivensR H).topSquare` and strictly positive Givens sines under non-breakdown,
   and exact reduction to `arnoldiVec (A * M)` for fixed linear right preconditioners
   `N = M.toEuclideanLin`.
2. **Smoothness in parameters (`PaperLib.Matrix.contDiffAt_flexArnoldi`,
   `PaperLib.Matrix.contDiffAt_arnoldiGivensSines`,
   `PaperLib.Matrix.contDiffAt_norm_arnoldiGivensSines`)**: over `ℝ`, for any `ContDiffAt ℝ n`
   parameter-dependent nonlinear preconditioner family `N`, non-breakdown at `θ₀`
   (`∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0`) implies `ContDiffAt ℝ n` regularity of `V`,
   `Z`, `H` (entrywise and under `Matrix.Norms.L2Operator`) as well as of `arnoldiGivensSines` and
   `‖arnoldiGivensSines‖`.
3. **Witnesses (`PaperLib.Matrix.exists_smooth_nonlinear_flexArnoldi_fin_three`,
   `PaperLib.Matrix.exists_qrRatio_breakdown_counterexample`)**: `C^∞` nonlinear flexible Arnoldi
   benchmark on `Fin 3` with exact Givens sines `1 / √2` and `√(2 / 3)`, and sharpness
   counterexample for vanishing prefix bottom-first-column entry in
   `norm_hessenbergGivensQ_last_zero_div`.

## Main definitions

* `PaperLib.Matrix.flexArnoldiVec`, `PaperLib.Matrix.flexArnoldiColCoeff`,
  `PaperLib.Matrix.flexArnoldiRes`, `PaperLib.Matrix.flexArnoldiSubdiag`,
  `PaperLib.Matrix.flexArnoldiZ`, `PaperLib.Matrix.flexArnoldiV`, `PaperLib.Matrix.flexArnoldiH`,
  `PaperLib.Matrix.arnoldiGivensSines`: constructive MGS flexible Arnoldi sequence, matrices, and
  Arnoldi–Givens sines.

## Main results

* `PaperLib.Matrix.isRectUpperHessenberg_flexArnoldiH`, `PaperLib.Matrix.mul_flexArnoldiZ_eq`,
  `PaperLib.Matrix.smul_flexArnoldiV_single_zero`, `PaperLib.Matrix.arnoldiGivensSines_nonneg`,
  `PaperLib.Matrix.orthonormal_flexArnoldiVec`, `PaperLib.Matrix.isFlexibleArnoldi_flexArnoldi`,
  `PaperLib.Matrix.isUnit_hessenbergGivensR_flexArnoldiH`, `PaperLib.Matrix.arnoldiGivensSines_pos`,
  `PaperLib.Matrix.flexArnoldi_linear_eq_arnoldi`: algebraic structure, non-breakdown realization,
  and linear right-preconditioner reduction.
* `PaperLib.Matrix.contDiffAt_flexArnoldi`, `PaperLib.Matrix.contDiffAt_arnoldiGivensSines`,
  `PaperLib.Matrix.contDiffAt_norm_arnoldiGivensSines`: `C^n` parameter smoothness under
  non-breakdown alone.
* `PaperLib.Matrix.exists_smooth_nonlinear_flexArnoldi_fin_three`,
  `PaperLib.Matrix.exists_qrRatio_breakdown_counterexample`: `Fin 3` nonlinear benchmark and QR
  ratio breakdown sharpness.

## References

* Y. Saad, *A flexible inner-outer preconditioned GMRES algorithm*, SIAM J. Sci. Comput. **14**
  (1993), 461–469, `doi:10.1137/0914028`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  ISBN 978-0-89871-534-7, `doi:10.1137/1.9780898718003`.
* H. A. van der Vorst, *Iterative Krylov Methods for Large Linear Systems*, Cambridge University
  Press, 2003, `doi:10.1017/cbo9780511615115`.

## Tags

flexible Arnoldi, nonlinear preconditioning, Modified Gram–Schmidt, Givens rotations,
parameter smoothness
-/

public section

open _root_.Matrix
open scoped InnerProductSpace Matrix

namespace PaperLib.Matrix

/-! ### 1. Constructive nonlinear-preconditioner flexible MGS Arnoldi -/

section FlexArnoldiConstructive

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Constructive flexible MGS Arnoldi basis vector sequence `(v_j)_{j ∈ ℕ}` for
`A : Matrix I I 𝕜`, nonlinear preconditioner `N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I`, and
starting vector `r₀ : EuclideanSpace 𝕜 I`. -/
@[expose] noncomputable def flexArnoldiVec (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (‖r₀‖ : 𝕜)⁻¹ • r₀
  | j + 1 =>
    let res := InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (j + 1) ↦ flexArnoldiVec A N r₀ s)
      (A.toEuclideanLin (N (flexArnoldiVec A N r₀ j)))
    (‖res‖ : 𝕜)⁻¹ • res
termination_by j => j
decreasing_by all_goals omega

/-- MGS projection coefficients `(h_{0, j}, ..., h_{j, j})` at flexible Arnoldi step `j`. -/
@[expose] noncomputable def flexArnoldiColCoeff (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    Fin (j + 1) → 𝕜 :=
  InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (j + 1) ↦ flexArnoldiVec A N r₀ s)
    (A.toEuclideanLin (N (flexArnoldiVec A N r₀ j)))

/-- Unnormalized flexible Arnoldi residual `res_j` at step `j`. -/
@[expose] noncomputable def flexArnoldiRes (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    EuclideanSpace 𝕜 I :=
  InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (j + 1) ↦ flexArnoldiVec A N r₀ s)
    (A.toEuclideanLin (N (flexArnoldiVec A N r₀ j)))

/-- Subdiagonal norm `h_{j+1, j} = ‖res_j‖` at flexible Arnoldi step `j`. -/
@[expose] noncomputable def flexArnoldiSubdiag (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) : ℝ :=
  ‖flexArnoldiRes A N r₀ j‖

/-- Definitional formula for `PaperLib.Matrix.flexArnoldiColCoeff`. -/
theorem flexArnoldiColCoeff_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    flexArnoldiColCoeff A N r₀ j =
      InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (j + 1) ↦ flexArnoldiVec A N r₀ s)
        (A.toEuclideanLin (N (flexArnoldiVec A N r₀ j))) := rfl

/-- Definitional formula for `PaperLib.Matrix.flexArnoldiRes`. -/
theorem flexArnoldiRes_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    flexArnoldiRes A N r₀ j =
      InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (j + 1) ↦ flexArnoldiVec A N r₀ s)
        (A.toEuclideanLin (N (flexArnoldiVec A N r₀ j))) := rfl

/-- Definitional formula for `PaperLib.Matrix.flexArnoldiSubdiag`. -/
theorem flexArnoldiSubdiag_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    flexArnoldiSubdiag A N r₀ j = ‖flexArnoldiRes A N r₀ j‖ := rfl

/-- `PaperLib.Matrix.flexArnoldiSubdiag` is unconditionally nonnegative. -/
theorem flexArnoldiSubdiag_nonneg (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    0 ≤ flexArnoldiSubdiag A N r₀ j := norm_nonneg _

/-- Initial vector of the constructive flexible MGS Arnoldi iteration: `v_0 = ‖r₀‖⁻¹ • r₀`. -/
@[simp, grind =]
theorem flexArnoldiVec_zero (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) :
    flexArnoldiVec A N r₀ 0 = (‖r₀‖ : 𝕜)⁻¹ • r₀ := by
  rw [flexArnoldiVec]

/-- Inductive step of constructive flexible MGS Arnoldi: `v_{j+1} = h_{j+1, j}⁻¹ • res_j`. -/
@[simp, grind =]
theorem flexArnoldiVec_succ (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    flexArnoldiVec A N r₀ (j + 1) =
      (flexArnoldiSubdiag A N r₀ j : 𝕜)⁻¹ • flexArnoldiRes A N r₀ j := by
  rw [flexArnoldiVec]
  rfl

/-- Preconditioned search matrix `Z_m : Matrix I (Fin m) 𝕜` with columns
`N (v_0), ..., N (v_{m-1})`. -/
@[expose] noncomputable def flexArnoldiZ (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    _root_.Matrix I (Fin m) 𝕜 :=
  _root_.Matrix.of fun i j ↦ (N (flexArnoldiVec A N r₀ j)).ofLp i

/-- Flexible Arnoldi basis matrix `V_m : Matrix I (Fin (m + 1)) 𝕜` with columns `v_0, ..., v_m`. -/
@[expose] noncomputable def flexArnoldiV (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    _root_.Matrix I (Fin (m + 1)) 𝕜 :=
  _root_.Matrix.of fun i j ↦ (flexArnoldiVec A N r₀ j).ofLp i

/-- Rectangular upper-Hessenberg matrix `H_m : Matrix (Fin (m + 1)) (Fin m) 𝕜` generated by
`m` steps of constructive flexible MGS Arnoldi. -/
@[expose] noncomputable def flexArnoldiH (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    _root_.Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  _root_.Matrix.of fun i j ↦
    if h : (i : ℕ) ≤ (j : ℕ) then flexArnoldiColCoeff A N r₀ j ⟨i, Nat.lt_succ_of_le h⟩
    else if (i : ℕ) = (j : ℕ) + 1 then (flexArnoldiSubdiag A N r₀ j : 𝕜)
    else 0

/-- Givens sine vector `(s_0, ..., s_{m-1})` of the `m`-step flexible Arnoldi Hessenberg matrix. -/
@[expose] noncomputable def arnoldiGivensSines (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    Fin m → 𝕜 :=
  hessenbergGivensSin (flexArnoldiH A N r₀ m)

/-- Definitional formula for `PaperLib.Matrix.flexArnoldiZ`. -/
theorem flexArnoldiZ_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    flexArnoldiZ A N r₀ m =
      _root_.Matrix.of fun i (j : Fin m) ↦ (N (flexArnoldiVec A N r₀ j)).ofLp i :=
  rfl

/-- Definitional formula for `PaperLib.Matrix.flexArnoldiV`. -/
theorem flexArnoldiV_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    flexArnoldiV A N r₀ m =
      _root_.Matrix.of fun i (j : Fin (m + 1)) ↦ (flexArnoldiVec A N r₀ j).ofLp i := rfl

/-- Definitional formula for `PaperLib.Matrix.flexArnoldiH`. -/
theorem flexArnoldiH_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    flexArnoldiH A N r₀ m = _root_.Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦
      if h : (i : ℕ) ≤ (j : ℕ) then flexArnoldiColCoeff A N r₀ j ⟨i, Nat.lt_succ_of_le h⟩
      else if (i : ℕ) = (j : ℕ) + 1 then (flexArnoldiSubdiag A N r₀ j : 𝕜)
      else 0 := rfl

/-- Definitional formula for `PaperLib.Matrix.arnoldiGivensSines`. -/
theorem arnoldiGivensSines_def (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    arnoldiGivensSines A N r₀ m = hessenbergGivensSin (flexArnoldiH A N r₀ m) := rfl

/-- Entrywise formula for `PaperLib.Matrix.flexArnoldiZ`. -/
@[simp, grind =]
theorem flexArnoldiZ_apply (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (i : I) (j : Fin m) :
    flexArnoldiZ A N r₀ m i j = (N (flexArnoldiVec A N r₀ j)).ofLp i := rfl

/-- Entrywise formula for `PaperLib.Matrix.flexArnoldiV`. -/
@[simp, grind =]
theorem flexArnoldiV_apply (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (i : I) (j : Fin (m + 1)) :
    flexArnoldiV A N r₀ m i j = (flexArnoldiVec A N r₀ j).ofLp i := rfl

/-- Entrywise formula for `PaperLib.Matrix.flexArnoldiH`. -/
theorem flexArnoldiH_apply (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ)
    (i : Fin (m + 1)) (j : Fin m) :
    flexArnoldiH A N r₀ m i j =
      if h : (i : ℕ) ≤ (j : ℕ) then flexArnoldiColCoeff A N r₀ j ⟨i, Nat.lt_succ_of_le h⟩
      else if (i : ℕ) = (j : ℕ) + 1 then (flexArnoldiSubdiag A N r₀ j : 𝕜)
      else 0 := rfl

/-- Subdiagonal entry `(j.succ, j)` of `PaperLib.Matrix.flexArnoldiH` equals
`flexArnoldiSubdiag`. -/
@[simp, grind =]
theorem flexArnoldiH_apply_succ (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) (j : Fin m) :
    flexArnoldiH A N r₀ m j.succ j = (flexArnoldiSubdiag A N r₀ j : 𝕜) := by
  simp [flexArnoldiH_apply]

/-- Entrywise formula for `PaperLib.Matrix.arnoldiGivensSines`. -/
@[grind =]
theorem arnoldiGivensSines_apply (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) (j : Fin m) :
    arnoldiGivensSines A N r₀ m j = hessenbergGivensSin (flexArnoldiH A N r₀ m) j := rfl

/-- `flexArnoldiH A N r₀ m` is unconditionally rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_flexArnoldiH (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    (flexArnoldiH A N r₀ m).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]
  intro i j hij
  have h1 : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [flexArnoldiH_apply, h1, h2]

private lemma flexSubdiag_smul_vec_succ (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    (flexArnoldiSubdiag A N r₀ j : 𝕜) • flexArnoldiVec A N r₀ (j + 1) =
      flexArnoldiRes A N r₀ j := by
  rw [flexArnoldiVec_succ]
  rcases eq_or_ne (flexArnoldiRes A N r₀ j) 0 with h0 | hne
  · simp [h0, flexArnoldiSubdiag_def]
  · have hnorm : (flexArnoldiSubdiag A N r₀ j : 𝕜) ≠ 0 := by
      rw [flexArnoldiSubdiag_def, RCLike.ofReal_ne_zero, norm_ne_zero_iff]
      exact hne
    exact smul_inv_smul₀ hnorm _

/-- Unconditional matrix relation
`A * flexArnoldiZ A N r₀ m = flexArnoldiV A N r₀ m * flexArnoldiH A N r₀ m`. -/
theorem mul_flexArnoldiZ_eq (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    A * flexArnoldiZ A N r₀ m = flexArnoldiV A N r₀ m * flexArnoldiH A N r₀ m := by
  ext i j
  have hvec : A.toEuclideanLin (N (flexArnoldiVec A N r₀ j)) =
      (∑ s : Fin ((j : ℕ) + 1), flexArnoldiColCoeff A N r₀ j s • flexArnoldiVec A N r₀ s) +
        (flexArnoldiSubdiag A N r₀ j : 𝕜) • flexArnoldiVec A N r₀ ((j : ℕ) + 1) := by
    rw [flexSubdiag_smul_vec_succ, flexArnoldiColCoeff_def, flexArnoldiRes_def,
      ← InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes]
  have hcoord := congr_fun (congr_arg WithLp.ofLp hvec) i
  have hleft : (A * flexArnoldiZ A N r₀ m) i j =
      (A.toEuclideanLin (N (flexArnoldiVec A N r₀ j))).ofLp i := by
    simp [_root_.Matrix.mul_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
  have hsum_ofLp : (∑ s : Fin ((j : ℕ) + 1),
      flexArnoldiColCoeff A N r₀ j s • flexArnoldiVec A N r₀ s).ofLp i =
      ∑ s : Fin ((j : ℕ) + 1),
        flexArnoldiColCoeff A N r₀ j s * (flexArnoldiVec A N r₀ s).ofLp i := by
    change (WithLp.linearEquiv 2 𝕜 (I → 𝕜)
      (∑ s : Fin ((j : ℕ) + 1), flexArnoldiColCoeff A N r₀ j s • flexArnoldiVec A N r₀ s)) i = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hleft, hcoord]
  simp only [PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, smul_eq_mul, _root_.Matrix.mul_apply]
  have hsplit : ∑ s : Fin (m + 1),
      flexArnoldiV A N r₀ m i s * flexArnoldiH A N r₀ m s j =
      (∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) ↦ (s : ℕ) ≤ (j : ℕ)),
        flexArnoldiV A N r₀ m i s * flexArnoldiH A N r₀ m s j) +
      flexArnoldiV A N r₀ m i j.succ * flexArnoldiH A N r₀ m j.succ j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
      (fun s ↦ (s : ℕ) ≤ (j : ℕ))]
    congr 1
    rw [Finset.sum_eq_single j.succ]
    · intro s hs hne
      have hs_gt : (j : ℕ) < (s : ℕ) := by
        have := (Finset.mem_filter.mp hs).2
        omega
      have hs_ne : (s : ℕ) ≠ (j : ℕ) + 1 := Fin.val_ne_of_ne hne
      have h1 : ¬ (s : ℕ) ≤ (j : ℕ) := by omega
      simp [flexArnoldiH_apply, h1, hs_ne]
    · intro hj_mem
      exfalso
      apply hj_mem
      simp
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (s := (Finset.univ : Finset (Fin ((j : ℕ) + 1))))
      (t := Finset.univ.filter (fun s : Fin (m + 1) ↦ (s : ℕ) ≤ (j : ℕ)))
      (fun s _ ↦ Fin.castLE (Nat.le_trans j.isLt (Nat.le_succ m)) s)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp s.isLt⟩)
      (fun s₁ _ s₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun s hs ↦ ⟨⟨s.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      fun s _ ↦ ?_
    have hs_le : (s : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp s.isLt
    simp [flexArnoldiV_apply, flexArnoldiH_apply, hs_le, mul_comm]
  · simp [flexArnoldiV_apply, flexArnoldiH_apply_succ, mul_comm]

/-- Initial vector identity `r₀ = (‖r₀‖ : 𝕜) • (flexArnoldiV A N r₀ m).toEuclideanLin (single 0 1)`
holding unconditionally for all `r₀`. -/
theorem smul_flexArnoldiV_single_zero (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    r₀ = (‖r₀‖ : 𝕜) • (flexArnoldiV A N r₀ m).toEuclideanLin (EuclideanSpace.single 0 1) := by
  have hcol : (flexArnoldiV A N r₀ m).toEuclideanLin (EuclideanSpace.single 0 1) =
      flexArnoldiVec A N r₀ 0 := by
    apply WithLp.ofLp_injective 2; ext i
    simp [toLpLin_apply, EuclideanSpace.single]
  rw [hcol, flexArnoldiVec_zero]
  by_cases hr₀ : r₀ = 0
  · subst hr₀; simp
  · have hpos : (‖r₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₀)
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- **Every constructive Arnoldi–Givens sine is real and nonnegative** unconditionally. -/
theorem arnoldiGivensSines_nonneg (A : _root_.Matrix I I 𝕜)
    (N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) (j : Fin m) :
    0 ≤ RCLike.re (arnoldiGivensSines A N r₀ m j) ∧
      RCLike.im (arnoldiGivensSines A N r₀ m j) = 0 := by
  rw [arnoldiGivensSines_apply, hessenbergGivensSin_def, hessenbergGivensMat_castSucc_succ,
    flexArnoldiH_apply_succ, givensSin_def]
  split_ifs with h0
  · simp
  · have hstar : star (flexArnoldiSubdiag A N r₀ j : 𝕜) = (flexArnoldiSubdiag A N r₀ j : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal]
    rw [hstar, ← RCLike.ofReal_div]
    refine ⟨?_, RCLike.ofReal_im _⟩
    rw [RCLike.ofReal_re]
    exact div_nonneg (flexArnoldiSubdiag_nonneg A N r₀ j) (Real.sqrt_nonneg _)

/-- Under non-breakdown (`r₀ ≠ 0` and `∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0`), the flexible
Arnoldi vectors `(v_0, ..., v_m)` are orthonormal. -/
theorem orthonormal_flexArnoldiVec {A : _root_.Matrix I I 𝕜}
    {N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : r₀ ≠ 0) (hsub : ∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0) :
    Orthonormal 𝕜 (fun s : Fin (m + 1) ↦ flexArnoldiVec A N r₀ s) := by
  suffices ∀ k ≤ m, Orthonormal 𝕜 (fun s : Fin (k + 1) ↦ flexArnoldiVec A N r₀ s) from
    this m le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp only [↓reduceIte, flexArnoldiVec_zero]
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hpos : (‖r₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₀)
    have hstar : (starRingEnd 𝕜) ((‖r₀‖ : 𝕜)⁻¹) = (‖r₀‖ : 𝕜)⁻¹ := by
      rw [map_inv₀, RCLike.conj_ofReal]
    rw [hstar, sq]
    field_simp [hpos]
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hk)
    have hk_sub : flexArnoldiSubdiag A N r₀ k ≠ 0 := hsub k hk
    have hk_res : flexArnoldiRes A N r₀ k ≠ 0 := fun h0 ↦
      hk_sub (by simp [flexArnoldiSubdiag_def, h0])
    have hk_norm : ‖flexArnoldiVec A N r₀ (k + 1)‖ = 1 := by
      rw [flexArnoldiVec_succ, flexArnoldiSubdiag_def]
      exact norm_smul_inv_norm hk_res
    have hk_orth : ∀ s : Fin (k + 1),
        ⟪flexArnoldiVec A N r₀ s, flexArnoldiVec A N r₀ (k + 1)⟫_𝕜 = 0 := fun s ↦ by
      rw [flexArnoldiVec_succ, inner_smul_right, flexArnoldiRes_def,
        InnerProductSpace.inner_mgsFinalRes_eq_zero ih' _ s, mul_zero]
    rw [orthonormal_iff_ite] at ih' ⊢
    intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Fin.val_last, hk_norm, one_pow,
          RCLike.ofReal_one]
      | cast j' =>
        have hne : Fin.last (k + 1) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
        rw [ite_eq_right hne, ← inner_conj_symm, Fin.val_last, Fin.val_castSucc, hk_orth j',
          map_zero]
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        have hne : i'.castSucc ≠ Fin.last (k + 1) := (Fin.castSucc_lt_last i').ne
        rw [ite_eq_right hne, Fin.val_last, Fin.val_castSucc, hk_orth i']
      | cast j' =>
        simpa [Fin.castSucc_inj] using ih' i' j'

/-- Under non-breakdown (`r₀ ≠ 0` and `∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0`),
`(flexArnoldiZ, flexArnoldiV, flexArnoldiH)` is an exact `m`-step flexible Arnoldi decomposition
for `A`. -/
theorem isFlexibleArnoldi_flexArnoldi {A : _root_.Matrix I I 𝕜}
    {N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hr₀ : r₀ ≠ 0) (hsub : ∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0) :
    A.IsFlexibleArnoldi (flexArnoldiZ A N r₀ m) (flexArnoldiV A N r₀ m)
      (flexArnoldiH A N r₀ m) := by
  rw [isFlexibleArnoldi_iff]
  refine ⟨?_, isRectUpperHessenberg_flexArnoldiH A N r₀ m, mul_flexArnoldiZ_eq A N r₀ m⟩
  rw [isUnitaryCols_iff]
  have horth := orthonormal_iff_ite.mp (orthonormal_flexArnoldiVec hr₀ hsub)
  ext r s
  have hcol := inner_matrix_col_col (𝕜 := 𝕜) (flexArnoldiV A N r₀ m) (flexArnoldiV A N r₀ m) r s
  have htr : WithLp.toLp 2 ((flexArnoldiV A N r₀ m)ᵀ r) = flexArnoldiVec A N r₀ r := by
    ext i; rfl
  have hts : WithLp.toLp 2 ((flexArnoldiV A N r₀ m)ᵀ s) = flexArnoldiVec A N r₀ s := by
    ext i; rfl
  rw [htr, hts, horth r s] at hcol
  simpa [_root_.Matrix.one_apply] using hcol.symm

/-- Under non-breakdown (`∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0`),
`(hessenbergGivensR H).topSquare` is automatically invertible (even without assuming `r₀ ≠ 0`). -/
theorem isUnit_hessenbergGivensR_flexArnoldiH {A : _root_.Matrix I I 𝕜}
    {N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hsub : ∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0) :
    IsUnit (hessenbergGivensR (flexArnoldiH A N r₀ m)).topSquare := by
  refine isUnit_hessenbergGivensR_topSquare_of_subdiag_ne_zero
    (isRectUpperHessenberg_flexArnoldiH A N r₀ m) fun j ↦ ?_
  rw [flexArnoldiH_apply_succ, RCLike.ofReal_ne_zero]
  exact hsub j j.isLt

/-- Under non-breakdown (`∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0`), every Arnoldi–Givens sine
`arnoldiGivensSines A N r₀ m j` is strictly positive real. -/
theorem arnoldiGivensSines_pos {A : _root_.Matrix I I 𝕜}
    {N : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I} {r₀ : EuclideanSpace 𝕜 I} {m : ℕ}
    (hsub : ∀ j < m, flexArnoldiSubdiag A N r₀ j ≠ 0) (j : Fin m) :
    0 < RCLike.re (arnoldiGivensSines A N r₀ m j) ∧
      RCLike.im (arnoldiGivensSines A N r₀ m j) = 0 := by
  have hnn := arnoldiGivensSines_nonneg A N r₀ m j
  refine ⟨lt_of_le_of_ne hnn.1 ?_, hnn.2⟩
  intro hzero
  have him : arnoldiGivensSines A N r₀ m j = 0 :=
    RCLike.ext (by simpa using hzero.symm) (by simpa using hnn.2)
  rw [arnoldiGivensSines_apply, hessenbergGivensSin_def, hessenbergGivensMat_castSucc_succ,
    flexArnoldiH_apply_succ, givensSin_def] at him
  have hne : (flexArnoldiSubdiag A N r₀ j : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (hsub j j.isLt)
  split_ifs at him with h0
  · exact hne h0.2
  · have hd_pos : 0 < Real.sqrt
        (‖hessenbergGivensMat (flexArnoldiH A N r₀ m) j.castSucc j.castSucc j‖ ^ 2 +
          ‖(flexArnoldiSubdiag A N r₀ j : 𝕜)‖ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    have hdiv := div_eq_zero_iff.mp him
    rcases hdiv with hs | hd
    · exact hne (star_eq_zero.mp hs)
    · exact (RCLike.ofReal_ne_zero.mpr hd_pos.ne') hd

/-- **Reduction to right-preconditioned MGS Arnoldi**: when `N = M.toEuclideanLin` is a fixed
linear matrix preconditioner, `flexArnoldiVec A M.toEuclideanLin r₀ j = arnoldiVec (A * M) r₀ j`,
and `flexArnoldiZ A M.toEuclideanLin r₀ m = M * (arnoldiQ (A * M) r₀ m)`. -/
theorem flexArnoldi_linear_eq_arnoldi (A M : _root_.Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (m : ℕ) :
    (∀ j : ℕ, flexArnoldiVec A M.toEuclideanLin r₀ j = arnoldiVec (A * M) r₀ j) ∧
      flexArnoldiV A M.toEuclideanLin r₀ m = arnoldiQ (A * M) r₀ (m + 1) ∧
      flexArnoldiZ A M.toEuclideanLin r₀ m = M * arnoldiQ (A * M) r₀ m := by
  have hvec : ∀ j : ℕ, flexArnoldiVec A M.toEuclideanLin r₀ j = arnoldiVec (A * M) r₀ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · simp
      · have hpref : (fun s : Fin (j + 1) ↦ flexArnoldiVec A M.toEuclideanLin r₀ s) =
            (fun s : Fin (j + 1) ↦ arnoldiVec (A * M) r₀ s) :=
          funext fun s ↦ ih s s.isLt
        have hAM : A.toEuclideanLin (M.toEuclideanLin (flexArnoldiVec A M.toEuclideanLin r₀ j)) =
            (A * M).toEuclideanLin (arnoldiVec (A * M) r₀ j) := by
          rw [ih j (Nat.lt_succ_self j), toEuclideanLin, ← LinearMap.comp_apply,
            ← toLpLin_mul_same]
        rw [flexArnoldiVec_succ, arnoldiVec_succ, flexArnoldiSubdiag_def, arnoldiSubdiag_def,
          flexArnoldiRes_def, arnoldiRes_def, hpref, hAM]
  refine ⟨hvec, ?_, ?_⟩
  · ext i j; simp [flexArnoldiV_apply, arnoldiQ_apply, hvec j]
  · ext i j
    simp only [flexArnoldiZ_apply, _root_.Matrix.mul_apply, arnoldiQ_apply, ← hvec j]
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]

end FlexArnoldiConstructive

/-! ### 2. Smoothness of flexible Arnoldi and Givens sines in parameters -/

section SmoothParametricFlexArnoldi

open scoped Matrix.Norms.L2Operator

variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma contDiffAt_inner_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : WithTop ℕ∞} {f g : P → E} {θ₀ : P} (hf : ContDiffAt ℝ n f θ₀)
    (hg : ContDiffAt ℝ n g θ₀) : ContDiffAt ℝ n (fun θ ↦ ⟪f θ, g θ⟫_ℝ) θ₀ :=
  hf.inner ℝ hg

private lemma contDiffAt_mgsRes {n : WithTop ℕ∞} {j : ℕ} {q : Fin j → P → EuclideanSpace ℝ I}
    {w : P → EuclideanSpace ℝ I} {θ₀ : P}
    (hq : ∀ i : Fin j, ContDiffAt ℝ n (q i) θ₀) (hw : ContDiffAt ℝ n w θ₀) (k : Fin (j + 1)) :
    ContDiffAt ℝ n (fun θ ↦ InnerProductSpace.mgsRes ℝ (fun i ↦ q i θ) (w θ) k) θ₀ := by
  induction k using Fin.induction with
  | zero =>
    simpa [InnerProductSpace.mgsRes_zero] using hw
  | succ i ih =>
    have hcoeff : ContDiffAt ℝ n
        (fun θ ↦ InnerProductSpace.mgsCoeff ℝ (fun s ↦ q s θ) (w θ) i) θ₀ := by
      simpa only [InnerProductSpace.mgsCoeff_def] using contDiffAt_inner_fun (hq i) ih
    have hsub := ih.sub (hcoeff.fun_smul (hq i))
    simpa only [InnerProductSpace.mgsRes_succ] using hsub

private lemma contDiffAt_toEuclideanLin_precond [DecidableEq I] {n : WithTop ℕ∞}
    (A : _root_.Matrix I I ℝ) (N : P → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    {v : P → EuclideanSpace ℝ I} {θ₀ : P}
    (hN : ∀ u : EuclideanSpace ℝ I,
      ContDiffAt ℝ n (fun p : P × EuclideanSpace ℝ I ↦ N p.1 p.2) (θ₀, u))
    (hv : ContDiffAt ℝ n v θ₀) :
    ContDiffAt ℝ n (fun θ ↦ N θ (v θ)) θ₀ ∧
      ContDiffAt ℝ n (fun θ ↦ A.toEuclideanLin (N θ (v θ))) θ₀ := by
  let Aclm : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
    (A.toEuclideanLin : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I).toContinuousLinearMap
  have hNz : ContDiffAt ℝ n (fun θ ↦ N θ (v θ)) θ₀ := by
    simpa only [Function.comp_def, id_eq] using (hN (v θ₀)).comp θ₀ (contDiffAt_id.prodMk hv)
  have hAw : ContDiffAt ℝ n (fun θ ↦ A.toEuclideanLin (N θ (v θ))) θ₀ := by
    change ContDiffAt ℝ n (fun θ ↦ Aclm (N θ (v θ))) θ₀
    simpa only [Function.comp_def] using Aclm.contDiff.contDiffAt.comp θ₀ hNz
  exact ⟨hNz, hAw⟩

private lemma contDiffAt_flexArnoldiVec_aux [DecidableEq I] {n : WithTop ℕ∞}
    (A : _root_.Matrix I I ℝ) (N : P → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r₀ : EuclideanSpace ℝ I) {θ₀ : P}
    (hN : ∀ v : EuclideanSpace ℝ I,
      ContDiffAt ℝ n (fun p : P × EuclideanSpace ℝ I ↦ N p.1 p.2) (θ₀, v))
    {m : ℕ} (hsub : ∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0) :
    ∀ j ≤ m, ContDiffAt ℝ n (fun θ ↦ flexArnoldiVec A (N θ) r₀ j) θ₀ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm
    rcases j with _ | j
    · simpa only [flexArnoldiVec_zero] using contDiffAt_const
    · have hj_lt : j < m := hjm
      have ih_prefix : ∀ s : Fin (j + 1),
          ContDiffAt ℝ n (fun θ ↦ flexArnoldiVec A (N θ) r₀ s) θ₀ :=
        fun s ↦ ih s s.isLt (Nat.le_trans s.isLt.le hjm)
      have hvj : ContDiffAt ℝ n (fun θ ↦ flexArnoldiVec A (N θ) r₀ j) θ₀ :=
        ih j (Nat.lt_succ_self j) hj_lt.le
      have hAw := (contDiffAt_toEuclideanLin_precond A N hN hvj).2
      have hres : ContDiffAt ℝ n (fun θ ↦ flexArnoldiRes A (N θ) r₀ j) θ₀ := by
        simpa only [flexArnoldiRes_def, InnerProductSpace.mgsFinalRes_def] using
          contDiffAt_mgsRes ih_prefix hAw (Fin.last (j + 1))
      have hres_ne : flexArnoldiRes A (N θ₀) r₀ j ≠ 0 := by
        intro h0
        apply hsub j hj_lt
        rw [flexArnoldiSubdiag_def, h0, norm_zero]
      have hnorm : ContDiffAt ℝ n (fun θ ↦ flexArnoldiSubdiag A (N θ) r₀ j) θ₀ := by
        simpa only [flexArnoldiSubdiag_def] using hres.norm ℝ hres_ne
      have hinv : ContDiffAt ℝ n (fun θ ↦ (flexArnoldiSubdiag A (N θ) r₀ j)⁻¹) θ₀ :=
        hnorm.inv (hsub j hj_lt)
      simpa only [flexArnoldiVec_succ, RCLike.ofReal_real_eq_id, id_eq] using
        hinv.fun_smul hres

private lemma contDiffAt_to_l2OpNorm {n : WithTop ℕ∞} {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    {M : P → _root_.Matrix α β ℝ} {θ₀ : P}
    (h : ∀ i j, ContDiffAt ℝ n (fun θ ↦ M θ i j) θ₀) :
    ContDiffAt ℝ n M θ₀ := by
  classical
  have hsum : M = fun θ ↦ ∑ i : α, ∑ j : β, M θ i j • _root_.Matrix.single i j (1 : ℝ) := by
    funext θ
    simpa only [_root_.Matrix.smul_single, smul_eq_mul, mul_one] using
      _root_.Matrix.matrix_eq_sum_single (M θ)
  rw [hsum]
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
    (h i j).smul_const (_root_.Matrix.single i j (1 : ℝ))

/-- **Smoothness of constructive flexible MGS Arnoldi (`flexArnoldiV`, `flexArnoldiZ`,
`flexArnoldiH`)**: over `ℝ`, if `N : P → EuclideanSpace ℝ I → EuclideanSpace ℝ I` is jointly
`ContDiffAt ℝ n` at `(θ₀, v)` for all `v`, and no Arnoldi breakdown occurs at `θ₀`
(`∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0`), then `θ ↦ flexArnoldiV A (N θ) r₀ m`,
`θ ↦ flexArnoldiZ A (N θ) r₀ m`, and `θ ↦ flexArnoldiH A (N θ) r₀ m` are `ContDiffAt ℝ n` at `θ₀`
(entrywise and under `Matrix.Norms.L2Operator`). -/
theorem contDiffAt_flexArnoldi [DecidableEq I] {n : WithTop ℕ∞} (A : _root_.Matrix I I ℝ)
    (N : P → EuclideanSpace ℝ I → EuclideanSpace ℝ I) (r₀ : EuclideanSpace ℝ I)
    {θ₀ : P} (hN : ∀ v : EuclideanSpace ℝ I,
      ContDiffAt ℝ n (fun p : P × EuclideanSpace ℝ I ↦ N p.1 p.2) (θ₀, v))
    {m : ℕ} (hsub : ∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0) :
    (ContDiffAt ℝ n (fun θ ↦ flexArnoldiV A (N θ) r₀ m) θ₀ ∧
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiZ A (N θ) r₀ m) θ₀ ∧
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiH A (N θ) r₀ m) θ₀) ∧
      (∀ i j, ContDiffAt ℝ n (fun θ ↦ flexArnoldiV A (N θ) r₀ m i j) θ₀) ∧
      (∀ i j, ContDiffAt ℝ n (fun θ ↦ flexArnoldiZ A (N θ) r₀ m i j) θ₀) ∧
      (∀ i j, ContDiffAt ℝ n (fun θ ↦ flexArnoldiH A (N θ) r₀ m i j) θ₀) := by
  have hvec : ∀ j ≤ m, ContDiffAt ℝ n (fun θ ↦ flexArnoldiVec A (N θ) r₀ j) θ₀ :=
    contDiffAt_flexArnoldiVec_aux A N r₀ hN hsub
  have hV_e : ∀ (i : I) (j : Fin (m + 1)),
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiV A (N θ) r₀ m i j) θ₀ := fun i j ↦ by
    have hv := hvec j (Nat.lt_succ_iff.mp j.isLt)
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).contDiff.contDiffAt.comp θ₀ hv |>
      (contDiffAt_pi.mp · i))
  have hstep : ∀ j : Fin m,
      ContDiffAt ℝ n (fun θ ↦ N θ (flexArnoldiVec A (N θ) r₀ j)) θ₀ ∧
        ContDiffAt ℝ n (fun θ ↦ A.toEuclideanLin (N θ (flexArnoldiVec A (N θ) r₀ j))) θ₀ :=
    fun j ↦ contDiffAt_toEuclideanLin_precond A N hN (hvec j j.isLt.le)
  have hZ_e : ∀ (i : I) (j : Fin m),
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiZ A (N θ) r₀ m i j) θ₀ := fun i j ↦
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).contDiff.contDiffAt.comp θ₀
      (hstep j).1 |> (contDiffAt_pi.mp · i))
  have hcol : ∀ (j : Fin m) (s : Fin ((j : ℕ) + 1)),
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiColCoeff A (N θ) r₀ j s) θ₀ := fun j s ↦ by
    have hq : ∀ i : Fin ((j : ℕ) + 1),
        ContDiffAt ℝ n (fun θ ↦ flexArnoldiVec A (N θ) r₀ i) θ₀ :=
      fun i ↦ hvec i (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) j.isLt.le)
    have hres_s := contDiffAt_mgsRes hq (hstep j).2 s.castSucc
    simpa only [flexArnoldiColCoeff_def, InnerProductSpace.mgsCoeff_def] using
      contDiffAt_inner_fun (hq s) hres_s
  have hsub_cd : ∀ j : Fin m,
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiSubdiag A (N θ) r₀ j) θ₀ := fun j ↦ by
    have hq : ∀ i : Fin ((j : ℕ) + 1),
        ContDiffAt ℝ n (fun θ ↦ flexArnoldiVec A (N θ) r₀ i) θ₀ :=
      fun i ↦ hvec i (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) j.isLt.le)
    have hres_j : ContDiffAt ℝ n (fun θ ↦ flexArnoldiRes A (N θ) r₀ j) θ₀ := by
      simpa only [flexArnoldiRes_def, InnerProductSpace.mgsFinalRes_def] using
        contDiffAt_mgsRes hq (hstep j).2 (Fin.last ((j : ℕ) + 1))
    have hres_ne : flexArnoldiRes A (N θ₀) r₀ j ≠ 0 := fun h0 ↦
      hsub j j.isLt (by simp [flexArnoldiSubdiag_def, h0])
    simpa only [flexArnoldiSubdiag_def] using hres_j.norm ℝ hres_ne
  have hH_e : ∀ (i : Fin (m + 1)) (j : Fin m),
      ContDiffAt ℝ n (fun θ ↦ flexArnoldiH A (N θ) r₀ m i j) θ₀ := fun i j ↦ by
    simp only [flexArnoldiH_apply]
    split_ifs
    · exact hcol j _
    · exact hsub_cd j
    · exact contDiffAt_const
  refine ⟨⟨?_, ?_, ?_⟩, hV_e, hZ_e, hH_e⟩
  · exact contDiffAt_to_l2OpNorm hV_e
  · exact contDiffAt_to_l2OpNorm hZ_e
  · exact contDiffAt_to_l2OpNorm hH_e

/-- **Smoothness of `arnoldiGivensSines` under non-breakdown alone**: over `ℝ`, when
`∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0`, untouched-row invariance automatically ensures
`b_j(θ₀) = h_{j+1, j}(θ₀) > 0`, so the vector-valued map `θ ↦ arnoldiGivensSines A (N θ) r₀ m`
(`Fin m → ℝ`, and hence each component `j : Fin m`) is `ContDiffAt ℝ n` at `θ₀` with zero extra
Givens-nonvanishing hypothesis. -/
@[fun_prop]
theorem contDiffAt_arnoldiGivensSines [DecidableEq I] {n : WithTop ℕ∞}
    (A : _root_.Matrix I I ℝ) (N : P → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r₀ : EuclideanSpace ℝ I) {θ₀ : P}
    (hN : ∀ v : EuclideanSpace ℝ I,
      ContDiffAt ℝ n (fun p : P × EuclideanSpace ℝ I ↦ N p.1 p.2) (θ₀, v))
    {m : ℕ} (hsub : ∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0) :
    ContDiffAt ℝ n (fun θ ↦ arnoldiGivensSines A (N θ) r₀ m) θ₀ := by
  have hH_e := (contDiffAt_flexArnoldi A N r₀ hN hsub).2.2.2
  -- Step 1: Induct over Givens stages `s : Fin (m + 1)` to propagate `ContDiffAt ℝ n`
  -- across intermediate Hessenberg matrices and `(c_j, s_j)` pairs.
  have hstage : ∀ s : Fin (m + 1),
      (∀ i l, ContDiffAt ℝ n (fun θ ↦
        hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) s i l) θ₀) ∧
      (∀ j : Fin m, (j : ℕ) < (s : ℕ) →
        ContDiffAt ℝ n (fun θ ↦ hessenbergGivensCos (flexArnoldiH A (N θ) r₀ m) j) θ₀ ∧
        ContDiffAt ℝ n (fun θ ↦ hessenbergGivensSin (flexArnoldiH A (N θ) r₀ m) j) θ₀) := by
    intro s
    induction s using Fin.induction with
    | zero => exact ⟨hH_e, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih with ⟨ihM, ihCS⟩
      -- Step 2: By untouched-row invariance, `b_k(θ₀) = h_{k+1, k}(θ₀) ≠ 0`, so the Givens
      -- denominator is positive and smooth near `θ₀`.
      have ha_cd : ContDiffAt ℝ n (fun θ ↦
          hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.castSucc k) θ₀ :=
        ihM k.castSucc k
      have hb_cd : ContDiffAt ℝ n (fun θ ↦
          hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.succ k) θ₀ :=
        ihM k.succ k
      have hb_eq : ∀ θ, hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.succ k =
          flexArnoldiSubdiag A (N θ) r₀ k := fun θ ↦ by
        rw [hessenbergGivensMat_castSucc_succ, flexArnoldiH_apply_succ, RCLike.ofReal_real_eq_id,
          id_eq]
      have hb_ne : hessenbergGivensMat (flexArnoldiH A (N θ₀) r₀ m) k.castSucc k.succ k ≠ 0 := by
        rw [hb_eq θ₀]
        exact hsub k k.isLt
      have hab_pos : 0 < ‖hessenbergGivensMat (flexArnoldiH A (N θ₀) r₀ m)
          k.castSucc k.castSucc k‖ ^ 2 +
          ‖hessenbergGivensMat (flexArnoldiH A (N θ₀) r₀ m) k.castSucc k.succ k‖ ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb_ne))
      have hden_cd : ContDiffAt ℝ n (fun θ ↦
          Real.sqrt (hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.castSucc k ^ 2 +
            hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.succ k ^ 2)) θ₀ :=
        ((ha_cd.pow 2).add (hb_cd.pow 2)).sqrt
          (by simpa only [Real.norm_eq_abs, sq_abs] using hab_pos.ne')
      have hden_ne : Real.sqrt
          (hessenbergGivensMat (flexArnoldiH A (N θ₀) r₀ m) k.castSucc k.castSucc k ^ 2 +
            hessenbergGivensMat (flexArnoldiH A (N θ₀) r₀ m) k.castSucc k.succ k ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by simpa only [Real.norm_eq_abs, sq_abs] using hab_pos)).ne'
      have hb_ev : ∀ᶠ θ in nhds θ₀,
          hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.succ k ≠ 0 :=
        hb_cd.continuousAt.eventually_ne hb_ne
      have hc_cd : ContDiffAt ℝ n (fun θ ↦
          hessenbergGivensCos (flexArnoldiH A (N θ) r₀ m) k) θ₀ := by
        refine (ha_cd.fun_div hden_cd hden_ne).congr_of_eventuallyEq (hb_ev.mono fun θ hθ ↦ ?_)
        dsimp only
        rw [hessenbergGivensCos_def, givensCos_def, ite_eq_right (fun h ↦ hθ h.2)]
        simp [Real.norm_eq_abs, sq_abs]
      have hs_cd : ContDiffAt ℝ n (fun θ ↦
          hessenbergGivensSin (flexArnoldiH A (N θ) r₀ m) k) θ₀ := by
        refine (hb_cd.fun_div hden_cd hden_ne).congr_of_eventuallyEq (hb_ev.mono fun θ hθ ↦ ?_)
        dsimp only
        rw [hessenbergGivensSin_def, givensSin_def, ite_eq_right (fun h ↦ hθ h.2)]
        simp [Real.norm_eq_abs, sq_abs]
      refine ⟨fun i l ↦ ?_, fun j hj ↦ ?_⟩
      · have hmul : ∀ θ, hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.succ i l =
            if i = k.castSucc then
              hessenbergGivensCos (flexArnoldiH A (N θ) r₀ m) k *
                hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.castSucc l +
                hessenbergGivensSin (flexArnoldiH A (N θ) r₀ m) k *
                hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.succ l
            else if i = k.succ then
              -hessenbergGivensSin (flexArnoldiH A (N θ) r₀ m) k *
                hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.castSucc l +
                hessenbergGivensCos (flexArnoldiH A (N θ) r₀ m) k *
                hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc k.succ l
            else hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc i l := fun θ ↦ by
          rw [hessenbergGivensMat_succ]
          simpa [hessenbergGivensRot_def] using
            givensMatrix_mul_apply k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne
              (hessenbergGivensCos (flexArnoldiH A (N θ) r₀ m) k)
              (hessenbergGivensSin (flexArnoldiH A (N θ) r₀ m) k)
              (hessenbergGivensMat (flexArnoldiH A (N θ) r₀ m) k.castSucc) i l
        simp_rw [hmul]
        split_ifs
        · exact (hc_cd.mul (ihM k.castSucc l)).add (hs_cd.mul (ihM k.succ l))
        · exact (hs_cd.neg.mul (ihM k.castSucc l)).add (hc_cd.mul (ihM k.succ l))
        · exact ihM i l
      · have hj' : (j : ℕ) < (k : ℕ) + 1 := by simpa only [Fin.val_succ] using hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | heq
        · exact ihCS j hlt
        · have hjk : j = k := Fin.ext heq
          subst hjk
          exact ⟨hc_cd, hs_cd⟩
  refine contDiffAt_pi' fun j ↦ ?_
  simpa only [arnoldiGivensSines_apply] using ((hstage (Fin.last m)).2 j j.isLt).2

/-- **Smoothness of `‖arnoldiGivensSines A (N θ) r₀ m j‖` under non-breakdown alone**:
since `s_j(θ₀) > 0`, `‖s_j(θ)‖ = s_j(θ)` near `θ₀` and hence is `ContDiffAt ℝ n` at `θ₀`. -/
@[fun_prop]
theorem contDiffAt_norm_arnoldiGivensSines [DecidableEq I] {n : WithTop ℕ∞}
    (A : _root_.Matrix I I ℝ) (N : P → EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (r₀ : EuclideanSpace ℝ I) {θ₀ : P}
    (hN : ∀ v : EuclideanSpace ℝ I,
      ContDiffAt ℝ n (fun p : P × EuclideanSpace ℝ I ↦ N p.1 p.2) (θ₀, v))
    {m : ℕ} (hsub : ∀ j < m, flexArnoldiSubdiag A (N θ₀) r₀ j ≠ 0) (j : Fin m) :
    ContDiffAt ℝ n (fun θ ↦ ‖arnoldiGivensSines A (N θ) r₀ m j‖) θ₀ := by
  have hs_cd : ContDiffAt ℝ n (fun θ ↦ arnoldiGivensSines A (N θ) r₀ m j) θ₀ :=
    (contDiffAt_pi.mp (contDiffAt_arnoldiGivensSines A N r₀ hN hsub)) j
  have hs_nn : ∀ θ, 0 ≤ arnoldiGivensSines A (N θ) r₀ m j := fun θ ↦
    by simpa using (arnoldiGivensSines_nonneg A (N θ) r₀ m j).1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hs_nn _)] using hs_cd

end SmoothParametricFlexArnoldi

/-! ### 3. Concrete finite-dimensional benchmark and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 3` smooth nonlinear flexible Arnoldi–Givens benchmark witness over `ℝ`:
for the bidiagonal lower-shift matrix `A = 1 + subdiag_1`, `r₀ = e₀`, and quadratic preconditioner
`N θ v = v + θ • (v_i ^ 2)`, `N` is `C^∞` and nonlinear for every `θ ≠ 0`, no Arnoldi breakdown
occurs over `m = 2` steps at `θ₀ = 0` (`h_{1, 0}(0) = h_{2, 1}(0) = 1`), the Givens sines evaluate
to `1 / √2` and `√(2 / 3)`, and `θ ↦ arnoldiGivensSines A (N θ) r₀ 2` is `C^∞` at `0`. -/
theorem exists_smooth_nonlinear_flexArnoldi_fin_three :
    let A : _root_.Matrix (Fin 3) (Fin 3) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    let N : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun θ v ↦ WithLp.toLp 2 fun i : Fin 3 ↦ v.ofLp i + θ * (v.ofLp i) ^ 2
    let r₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ N p.1 p.2) ∧
      (∀ θ : ℝ, θ ≠ 0 → N θ (2 • r₀) ≠ 2 • N θ r₀) ∧
      flexArnoldiSubdiag A (N 0) r₀ 0 = 1 ∧
      flexArnoldiSubdiag A (N 0) r₀ 1 = 1 ∧
      arnoldiGivensSines A (N 0) r₀ 2 0 = 1 / Real.sqrt 2 ∧
      arnoldiGivensSines A (N 0) r₀ 2 1 = Real.sqrt (2 / 3) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun θ ↦ arnoldiGivensSines A (N θ) r₀ 2) 0 := by
  dsimp only
  let A : _root_.Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  let N : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun θ v ↦ WithLp.toLp 2 fun i : Fin 3 ↦ v.ofLp i + θ * (v.ofLp i) ^ 2
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  -- Step 1: Verify joint `C^∞` regularity and nonlinearity of `N`.
  have hN_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ N p.1 p.2) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi' fun i ↦ ?_
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.1) := contDiff_fst
    have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2.ofLp i) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp contDiff_snd |>
        (contDiff_pi.mp · i))
    exact hp2.add (hp1.mul (hp2.pow 2))
  have hN_nonlin : ∀ θ : ℝ, θ ≠ 0 → N θ (2 • e0) ≠ 2 • N θ e0 := by
    intro θ hθ h
    have he00 : e0.ofLp 0 = 1 := by simp [e0]
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp only [N, PiLp.smul_apply, he00, nsmul_eq_mul, Nat.cast_ofNat] at h0
    apply hθ
    linarith
  -- Step 2: Evaluate the `m = 2` flexible Arnoldi factors at `θ₀ = 0` and verify non-breakdown.
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he2_norm : ‖e2‖ = 1 := by simp [e2]
  have hN0 : ∀ v, N 0 v = v := fun v ↦ by
    ext i; simp [N]
  have hv0 : flexArnoldiVec A (N 0) e0 0 = e0 := by
    simp [he0_norm]
  have hAe0 : A.toEuclideanLin (N 0 (flexArnoldiVec A (N 0) e0 0)) = e0 + e1 := by
    rw [hN0, hv0]
    ext i; fin_cases i <;>
      simp [A, e0, e1, toEuclideanLin, toLpLin_apply, Function.swap]
  have hc00 : flexArnoldiColCoeff A (N 0) e0 0 0 = 1 := by
    rw [flexArnoldiColCoeff_def, InnerProductSpace.mgsCoeff_def]
    have hcast : (0 : Fin 1).castSucc = 0 := rfl
    rw [hcast, InnerProductSpace.mgsRes_zero, Fin.val_zero, hAe0, hv0]
    simp [e0, e1, PiLp.inner_apply]
  have hres0 : flexArnoldiRes A (N 0) e0 0 = e1 := by
    rw [flexArnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one,
      ← flexArnoldiColCoeff_def, hc00, hAe0, Fin.val_zero, hv0, one_smul, add_sub_cancel_left]
  have hsub0 : flexArnoldiSubdiag A (N 0) e0 0 = 1 := by
    rw [flexArnoldiSubdiag_def, hres0, he1_norm]
  have hv1 : flexArnoldiVec A (N 0) e0 1 = e1 := by
    rw [flexArnoldiVec_succ, hsub0, hres0]
    simp
  have hAe1 : A.toEuclideanLin (N 0 (flexArnoldiVec A (N 0) e0 1)) = e1 + e2 := by
    rw [hN0, hv1]
    ext i; fin_cases i <;>
      simp [A, e1, e2, toEuclideanLin, toLpLin_apply, Function.swap]
  have hq1_orth : Orthonormal ℝ (fun s : Fin 2 ↦ flexArnoldiVec A (N 0) e0 s) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [hv0]; simp [e0]
    · simp only [hv0, hv1]; simp [e0, e1, PiLp.inner_apply]
    · simp only [hv0, hv1]; simp [e0, e1, PiLp.inner_apply]
    · simp only [hv1]; simp [e1]
  have hc01 : flexArnoldiColCoeff A (N 0) e0 1 0 = 0 := by
    rw [flexArnoldiColCoeff_def,
      InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hq1_orth.2,
      Fin.val_zero, hAe1, hv0]
    simp [e0, e1, e2, PiLp.inner_apply]
  have hc11 : flexArnoldiColCoeff A (N 0) e0 1 1 = 1 := by
    rw [flexArnoldiColCoeff_def,
      InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hq1_orth.2,
      Fin.val_one, hAe1, hv1]
    simp [e1, e2, PiLp.inner_apply]
  have hres1 : flexArnoldiRes A (N 0) e0 1 = e2 := by
    rw [flexArnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_two,
      ← flexArnoldiColCoeff_def, hc01, hc11, hAe1,
      Fin.val_zero, Fin.val_one, hv0, hv1, zero_smul, one_smul, zero_add, add_sub_cancel_left]
  have hsub1 : flexArnoldiSubdiag A (N 0) e0 1 = 1 := by
    rw [flexArnoldiSubdiag_def, hres1, he2_norm]
  have hsub_all : ∀ j < 2, flexArnoldiSubdiag A (N 0) e0 j ≠ 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hsub0, hsub1]
  have hcd_sines : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ ↦ arnoldiGivensSines A (N θ) e0 2) 0 :=
    contDiffAt_arnoldiGivensSines A N e0 (fun _ ↦ hN_cd.contDiffAt) hsub_all
  -- Step 3: Evaluate the Givens sines at `θ₀ = 0` to `1 / √2` and `√(2 / 3)`.
  have hH00 : flexArnoldiH A (N 0) e0 2 0 0 = 1 := by
    simp [flexArnoldiH_apply, hc00]
  have hH10 : flexArnoldiH A (N 0) e0 2 1 0 = 1 := by
    simp [flexArnoldiH_apply, hsub0]
  have hH01 : flexArnoldiH A (N 0) e0 2 0 1 = 0 := by
    simp [flexArnoldiH_apply, hc01]
  have hH11 : flexArnoldiH A (N 0) e0 2 1 1 = 1 := by
    simp [flexArnoldiH_apply, hc11]
  have hH21 : flexArnoldiH A (N 0) e0 2 2 1 = 1 := by
    simp [flexArnoldiH_apply, hsub1]
  have hs0 : arnoldiGivensSines A (N 0) e0 2 0 = 1 / Real.sqrt 2 := by
    rw [arnoldiGivensSines_apply, hessenbergGivensSin_def, hessenbergGivensMat_castSucc_succ,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hessenbergGivensMat_zero, hH00,
      show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hH10, givensSin_def]
    simp only [one_ne_zero, and_self, ↓reduceIte, star_trivial, Real.norm_eq_abs, abs_one,
      one_pow]
    norm_num
  have hc0 : hessenbergGivensCos (flexArnoldiH A (N 0) e0 2) 0 = 1 / Real.sqrt 2 := by
    rw [hessenbergGivensCos_def, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      hessenbergGivensMat_zero, hH00, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hH10,
      givensCos_def]
    simp only [one_ne_zero, and_self, ↓reduceIte, star_trivial, Real.norm_eq_abs, abs_one,
      one_pow]
    norm_num
  have hs0' : hessenbergGivensSin (flexArnoldiH A (N 0) e0 2) 0 = 1 / Real.sqrt 2 := by
    simpa [arnoldiGivensSines_apply] using hs0
  have hM1_11 : hessenbergGivensMat (flexArnoldiH A (N 0) e0 2) 1 1 1 = 1 / Real.sqrt 2 := by
    have hsucc1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [hsucc1, hessenbergGivensMat_succ, hessenbergGivensRot_def,
      givensMatrix_mul_apply (0 : Fin 2).castSucc (0 : Fin 2).succ
        (Fin.castSucc_lt_succ (i := (0 : Fin 2))).ne _ _ _ (0 : Fin 2).succ 1,
      ite_eq_right (Fin.castSucc_lt_succ (i := (0 : Fin 2))).ne', ite_eq_left rfl,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hessenbergGivensMat_zero,
      hc0, hs0', hH01, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, hH11]
    norm_num
  have hs1 : arnoldiGivensSines A (N 0) e0 2 1 = Real.sqrt (2 / 3) := by
    rw [arnoldiGivensSines_apply, hessenbergGivensSin_def, hessenbergGivensMat_castSucc_succ,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hM1_11,
      show (1 : Fin 2).succ = (2 : Fin 3) from rfl, hH21, givensSin_def]
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : (1 / Real.sqrt 2) ^ 2 + (1 : ℝ) ^ 2 = 3 / 2 := by
      rw [div_pow, one_pow, hsqrt2]; norm_num
    have hden_ne : ¬ (1 / Real.sqrt 2 = 0 ∧ (1 : ℝ) = 0) := by simp
    rw [ite_eq_right hden_ne, star_trivial, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hpos]
    have hsqrt_inv : 1 / Real.sqrt (3 / 2) = Real.sqrt (2 / 3) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    exact hsqrt_inv
  exact ⟨hN_cd, hN_nonlin, hsub0, hsub1, hs0, hs1, hcd_sines⟩

/-- **Sharpness counterexample for the QR entry ratio identity**: when the first Givens sine
vanishes (`s₀ = 0`), the prefix bottom-first-column entry vanishes (`Q(H₁)_{1, 0} = 0`), so
`Q(H₂)_{2, 0} = 0` and the totalized division `‖Q(H₂)_{2, 0} / Q(H₁)_{1, 0}‖ = 0` disagrees with
`‖s₁‖ = 1`. -/
theorem exists_qrRatio_breakdown_counterexample :
    ∃ H : _root_.Matrix (Fin 3) (Fin 2) ℝ,
      H.IsRectUpperHessenberg ∧
      let H1 := H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ 1)))
        (Fin.castLE (Nat.le_succ 1))
      hessenbergGivensQ H1 (Fin.last 1) 0 = 0 ∧
      ‖hessenbergGivensSin H (Fin.last 1)‖ = 1 ∧
      ‖hessenbergGivensQ H (Fin.last 2) 0 / hessenbergGivensQ H1 (Fin.last 1) 0‖ ≠
        ‖hessenbergGivensSin H (Fin.last 1)‖ := by
  let H : _root_.Matrix (Fin 3) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
  refine ⟨H, isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [H], ?_⟩
  dsimp only
  set H1 := H.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.le_succ 1)))
    (Fin.castLE (Nat.le_succ 1))
  have hs0 : hessenbergGivensSin H 0 = 0 := by
    rw [hessenbergGivensSin_def, hessenbergGivensMat_castSucc_succ]
    simp [H, givensSin_def]
  have hc0 : hessenbergGivensCos H 0 = 1 := by
    rw [hessenbergGivensCos_def, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      hessenbergGivensMat_zero]
    simp [H, givensCos_def]
  have hQ1 : hessenbergGivensQ H1 (Fin.last 1) 0 = 0 := by
    rw [hessenbergGivensQ_last_zero_eq_prod, Fin.prod_univ_one]
    have hsin0 : hessenbergGivensSin H1 0 = hessenbergGivensSin H 0 :=
      hessenbergGivensSin_prefix (Nat.le_succ 1) H 0
    rw [hsin0, hs0, star_zero, neg_zero]
  have hM1_11 : hessenbergGivensMat H 1 1 1 = 0 := by
    have hsucc1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [hsucc1, hessenbergGivensMat_succ, hessenbergGivensRot_def,
      givensMatrix_mul_apply (0 : Fin 2).castSucc (0 : Fin 2).succ
        (Fin.castSucc_lt_succ (i := (0 : Fin 2))).ne _ _ _ (0 : Fin 2).succ 1,
      ite_eq_right (Fin.castSucc_lt_succ (i := (0 : Fin 2))).ne', ite_eq_left rfl,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hessenbergGivensMat_zero,
      hc0, hs0]
    simp [H]
  have hs1 : hessenbergGivensSin H (Fin.last 1) = 1 := by
    rw [hessenbergGivensSin_def, hessenbergGivensMat_castSucc_succ,
      show (Fin.last 1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
      show (Fin.last 1 : Fin 2) = (1 : Fin 2) from rfl, hM1_11]
    simp [H, givensSin_def]
  refine ⟨hQ1, by rw [hs1, norm_one], ?_⟩
  rw [hQ1, div_zero, norm_zero, hs1, norm_one]
  exact zero_ne_one

end Witnesses

end PaperLib.Matrix
