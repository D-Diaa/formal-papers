/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.ModelReduction.DmdModes

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dynamic Mode Decomposition: Companion Krylov Residuals and Equilibrium Trajectories

This module extends `PaperLib.NumericalAnalysis.ModelReduction.DmdModes` with the Frobenius
companion-matrix formulation of Dynamic Mode Decomposition (DMD) Krylov residuals and the
differential, discrete-time, and asymptotic theory of exponential DMD modal trajectories, all
proved unconditionally under standard Lean axioms:

1. **Companion-matrix and Krylov residuals**: given a coefficient vector `c : Fin (m + 1) → 𝕜`,
   the Frobenius companion matrix `PaperLib.ReducedOrder.dmdCompanionMatrix c` shifts the first `m`
   columns of the left snapshot matrix `PaperLib.ReducedOrder.dmdLeftSnapshots a` onto the
   corresponding columns of `PaperLib.ReducedOrder.dmdRightSnapshots a`, leaving only the final
   column equal to the forward Krylov residual `a (Fin.last (m + 1)) - ∑ k, c k • a k.castSucc`.
   Over `[RCLike 𝕜]`, the squared Frobenius norm of
   `dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c` equals the sum of squared
   entrywise moduli of this forward Krylov residual.
2. **Exponential DMD modal trajectories and equilibrium-subtracted asymptotics**: continuous-time,
   discrete-time, and equilibrium-subtracted modal reconstructions
   (`PaperLib.ReducedOrder.dmdContinuousEval`, `PaperLib.ReducedOrder.dmdDiscreteEval`,
   `PaperLib.ReducedOrder.dmdEquilibriumEval`), exact linear and affine ODE differentiability
   (`hasDerivAt_dmdContinuousEval`, `hasDerivAt_dmdEquilibriumEval`), uniform time-step
   equivalence, principal-logarithm frequency recovery, and Hurwitz steady-state convergence
   (`tendsto_dmdContinuousEval_atTop_zero`, `tendsto_dmdEquilibriumEval_atTop`).

## Main definitions

* `PaperLib.ReducedOrder.dmdCompanionMatrix`: the `(m + 1) × (m + 1)` Frobenius companion matrix
  `C(c)` for DMD Krylov snapshot progressions.
* `PaperLib.ReducedOrder.dmdContinuousEval`: continuous-time exponential DMD modal trajectory
  `t ↦ fun i ↦ ∑ j, β j * Complex.exp (ω j * t) * φ j i`.
* `PaperLib.ReducedOrder.dmdDiscreteEval`: discrete-time exponential DMD modal sequence
  `p ↦ fun i ↦ ∑ j, β j * (lam j) ^ p * φ j i`.
* `PaperLib.ReducedOrder.dmdEquilibriumEval`: equilibrium-subtracted continuous DMD modal
  reconstruction `t ↦ fun i ↦ a_b i + dmdContinuousEval β φ ω t i`.

## Main results

* `PaperLib.ReducedOrder.col_dmdCompanionMatrix_castSucc`,
  `PaperLib.ReducedOrder.col_dmdCompanionMatrix_last`,
  `PaperLib.ReducedOrder.dmdRightSnapshots_sub_mul_dmdCompanionMatrix_castSucc`,
  `PaperLib.ReducedOrder.col_dmdRightSnapshots_sub_mul_dmdCompanionMatrix_castSucc`,
  `PaperLib.ReducedOrder.dmdRightSnapshots_sub_mul_dmdCompanionMatrix_last`,
  `PaperLib.ReducedOrder.col_dmdRightSnapshots_sub_mul_dmdCompanionMatrix_last`: columnwise
  vanishing and forward Krylov residual characterization of the companion residual matrix.
* `PaperLib.ReducedOrder.frobenius_norm_dmdRightSnapshots_sub_mul_dmdCompanionMatrix_sq`: squared
  Frobenius norm identity for the companion residual over `[RCLike 𝕜]`.
* `PaperLib.ReducedOrder.dmdBackwardKrylov_decomp`: exact backward Krylov residual decomposition.
* `PaperLib.ReducedOrder.hasDerivAt_dmdContinuousEval`,
  `PaperLib.ReducedOrder.hasDerivAt_dmdEquilibriumEval`: continuous-time linear and affine
  equilibrium ODE differentiability.
* `PaperLib.ReducedOrder.dmdContinuousEval_add_nat_mul`,
  `PaperLib.ReducedOrder.dmdContinuousEval_nat_mul`,
  `PaperLib.ReducedOrder.dmdContinuousEval_log_div`: uniform time-step equivalence and logarithmic
  frequency recovery.
* `PaperLib.ReducedOrder.tendsto_dmdContinuousEval_atTop_zero`,
  `PaperLib.ReducedOrder.tendsto_dmdEquilibriumEval_atTop`: Hurwitz asymptotic convergence to `0`
  and to the equilibrium state `a_b`.

## References

* P. J. Schmid, *Dynamic mode decomposition of numerical and experimental data*, Journal of Fluid
  Mechanics **656** (2010), 5–28, doi:10.1017/S0022112010001217.
* C. W. Rowley, I. Mezić, S. Bagheri, P. Schlatter, and D. S. Henningson, *Spectral analysis of
  nonlinear flows*, Journal of Fluid Mechanics **641** (2009), 115–127,
  doi:10.1017/S0022112009992059.
* J. N. Kutz, S. L. Brunton, B. W. Brunton, and J. L. Proctor, *Dynamic Mode Decomposition:
  Data-Driven Modeling of Complex Systems*, SIAM, Philadelphia, 2016, ISBN 978-1-61197-449-2,
  doi:10.1137/1.9781611974508.

## Tags

dynamic mode decomposition, companion matrix, Krylov residual, modal trajectory, reduced-order
modeling
-/

public section

open Filter
open scoped BigOperators Topology

namespace PaperLib.ReducedOrder

/-! ### 1. Companion-Matrix and Krylov Residual Characterization -/

section CompanionKrylov

variable {ι 𝕜 : Type*} {m : ℕ}

/-- The `(m + 1) × (m + 1)` Frobenius companion matrix `C(c)` for DMD Krylov snapshot progressions:
column `j.castSucc` (`j : Fin m`) is `Pi.single j.succ 1`, and column `Fin.last m` is `c`. -/
@[expose] def dmdCompanionMatrix [Zero 𝕜] [One 𝕜] (c : Fin (m + 1) → 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i k ↦
    Fin.lastCases c (fun j : Fin m ↦ (Pi.single j.succ (1 : 𝕜) : Fin (m + 1) → 𝕜)) k i

theorem dmdCompanionMatrix_def [Zero 𝕜] [One 𝕜] (c : Fin (m + 1) → 𝕜) :
    dmdCompanionMatrix c =
      Matrix.of fun i k ↦
        Fin.lastCases c (fun j : Fin m ↦ (Pi.single j.succ (1 : 𝕜) : Fin (m + 1) → 𝕜)) k i := rfl

@[simp, grind =] theorem dmdCompanionMatrix_apply_castSucc [Zero 𝕜] [One 𝕜]
    (c : Fin (m + 1) → 𝕜) (i : Fin (m + 1)) (j : Fin m) :
    dmdCompanionMatrix c i j.castSucc = (Pi.single j.succ (1 : 𝕜) : Fin (m + 1) → 𝕜) i := by
  simp [dmdCompanionMatrix_def]

@[simp, grind =] theorem dmdCompanionMatrix_apply_last [Zero 𝕜] [One 𝕜]
    (c : Fin (m + 1) → 𝕜) (i : Fin (m + 1)) :
    dmdCompanionMatrix c i (Fin.last m) = c i := by simp [dmdCompanionMatrix_def]

/-- Column `j.castSucc` (`j : Fin m`) of `dmdCompanionMatrix c` is `Pi.single j.succ 1`. -/
theorem col_dmdCompanionMatrix_castSucc [Zero 𝕜] [One 𝕜] (c : Fin (m + 1) → 𝕜) (j : Fin m) :
    (fun i ↦ dmdCompanionMatrix c i j.castSucc) = Pi.single j.succ 1 := by
  ext i; exact dmdCompanionMatrix_apply_castSucc c i j

/-- Column `Fin.last m` of `dmdCompanionMatrix c` is `c`. -/
theorem col_dmdCompanionMatrix_last [Zero 𝕜] [One 𝕜] (c : Fin (m + 1) → 𝕜) :
    (fun i ↦ dmdCompanionMatrix c i (Fin.last m)) = c := by
  ext i; exact dmdCompanionMatrix_apply_last c i

/-- Multiplying `dmdLeftSnapshots a` on the right by `dmdCompanionMatrix c` shifts each column
`j.castSucc` (`j : Fin m`) to `a j.castSucc.succ`. -/
@[simp, grind =] theorem mul_dmdCompanionMatrix_castSucc [NonAssocSemiring 𝕜]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) (i : ι) (j : Fin m) :
    (dmdLeftSnapshots a * dmdCompanionMatrix c) i j.castSucc = a j.castSucc.succ i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
  · rw [dmdLeftSnapshots_apply, dmdCompanionMatrix_apply_castSucc, Pi.single_eq_same, mul_one,
      Fin.castSucc_succ]
  · intro k _ hk; rw [dmdCompanionMatrix_apply_castSucc, Pi.single_eq_of_ne hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entry `(i, Fin.last m)` of `dmdLeftSnapshots a * dmdCompanionMatrix c` equals the linear
combination `∑ k, c k * a k.castSucc i`. -/
@[simp, grind =] theorem mul_dmdCompanionMatrix_last [CommSemiring 𝕜]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) (i : ι) :
    (dmdLeftSnapshots a * dmdCompanionMatrix c) i (Fin.last m) =
      ∑ k : Fin (m + 1), c k * a k.castSucc i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dmdLeftSnapshots_apply, dmdCompanionMatrix_apply_last, mul_comm]

/-- Entrywise vanishing of `dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c` on
every shift column `j.castSucc` (`j : Fin m`). -/
theorem dmdRightSnapshots_sub_mul_dmdCompanionMatrix_castSucc [Ring 𝕜]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) (i : ι) (j : Fin m) :
    (dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c) i j.castSucc = 0 := by simp

/-- **Companion residual shift-column vanishing**: every column `j.castSucc` (`j : Fin m`) of
`dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c` vanishes identically. -/
theorem col_dmdRightSnapshots_sub_mul_dmdCompanionMatrix_castSucc [Ring 𝕜]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) (j : Fin m) :
    (fun i ↦ (dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c) i j.castSucc) =
      0 := by ext i; simp

/-- Entrywise formula for the final column `Fin.last m` of
`dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c`. -/
theorem dmdRightSnapshots_sub_mul_dmdCompanionMatrix_last [CommRing 𝕜]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) (i : ι) :
    (dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c) i (Fin.last m) =
      a (Fin.last (m + 1)) i - ∑ k : Fin (m + 1), c k * a k.castSucc i := by simp

/-- **Companion residual final-column identity**: column `Fin.last m` of
`dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c` equals the forward Krylov
residual `a (Fin.last (m + 1)) - ∑ k : Fin (m + 1), c k • a k.castSucc`. -/
theorem col_dmdRightSnapshots_sub_mul_dmdCompanionMatrix_last [CommRing 𝕜]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) :
    (fun i ↦ (dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c) i (Fin.last m)) =
      a (Fin.last (m + 1)) - ∑ k : Fin (m + 1), c k • a k.castSucc := by
  ext i; simp [Finset.sum_apply]

open scoped Matrix.Norms.Frobenius in
/-- In the Frobenius norm over `[RCLike 𝕜]`, the squared companion residual norm equals the sum of
squared entrywise moduli of the forward Krylov residual vector. -/
theorem frobenius_norm_dmdRightSnapshots_sub_mul_dmdCompanionMatrix_sq [RCLike 𝕜] [Fintype ι]
    (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) :
    ‖dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c‖ ^ 2 =
      ∑ i : ι, ‖a (Fin.last (m + 1)) i - ∑ k : Fin (m + 1), c k * a k.castSucc i‖ ^ 2 := by
  set R := dmdRightSnapshots a - dmdLeftSnapshots a * dmdCompanionMatrix c
  have hnorm : ‖R‖ ^ 2 = ∑ i : ι, ∑ k : Fin (m + 1), ‖R i k‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
  rw [hnorm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp [R]

/-- **Backward Krylov residual identity**:
`a 0 = ∑ k, c k • a k.succ + (a 0 - ∑ k, c k • a k.succ)`. -/
theorem dmdBackwardKrylov_decomp [Ring 𝕜] (a : Fin (m + 2) → ι → 𝕜) (c : Fin (m + 1) → 𝕜) :
    a 0 = ∑ k : Fin (m + 1), c k • a k.succ + (a 0 - ∑ k : Fin (m + 1), c k • a k.succ) :=
  (add_sub_cancel (∑ k : Fin (m + 1), c k • a k.succ) (a 0)).symm

end CompanionKrylov

/-! ### 2. Exponential DMD Modal Trajectories and Equilibrium-Subtracted Asymptotics -/

section ModalTrajectories

variable {κ ι : Type*} [Fintype κ]

/-- Continuous-time exponential DMD modal trajectory
`t ↦ fun i ↦ ∑ j : κ, β j * Complex.exp (ω j * (t : ℂ)) * φ j i`. -/
@[expose] noncomputable def dmdContinuousEval (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ) (t : ℝ) :
    ι → ℂ :=
  fun i ↦ ∑ j : κ, β j * Complex.exp (ω j * (t : ℂ)) * φ j i

theorem dmdContinuousEval_def (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ) (t : ℝ) :
    dmdContinuousEval β φ ω t =
      fun i ↦ ∑ j : κ, β j * Complex.exp (ω j * (t : ℂ)) * φ j i := rfl

@[simp, grind =] theorem dmdContinuousEval_apply (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ) (t : ℝ)
    (i : ι) :
    dmdContinuousEval β φ ω t i = ∑ j : κ, β j * Complex.exp (ω j * (t : ℂ)) * φ j i := rfl

/-- Discrete-time exponential DMD modal sequence
`p ↦ fun i ↦ ∑ j : κ, β j * (lam j) ^ p * φ j i`. -/
@[expose] noncomputable def dmdDiscreteEval (β : κ → ℂ) (φ : κ → ι → ℂ) (lam : κ → ℂ) (p : ℕ) :
    ι → ℂ :=
  fun i ↦ ∑ j : κ, β j * (lam j) ^ p * φ j i

theorem dmdDiscreteEval_def (β : κ → ℂ) (φ : κ → ι → ℂ) (lam : κ → ℂ) (p : ℕ) :
    dmdDiscreteEval β φ lam p = fun i ↦ ∑ j : κ, β j * (lam j) ^ p * φ j i := rfl

@[simp, grind =] theorem dmdDiscreteEval_apply (β : κ → ℂ) (φ : κ → ι → ℂ) (lam : κ → ℂ) (p : ℕ)
    (i : ι) : dmdDiscreteEval β φ lam p i = ∑ j : κ, β j * (lam j) ^ p * φ j i := rfl

/-- Equilibrium-subtracted continuous DMD modal reconstruction
`t ↦ fun i ↦ a_b i + dmdContinuousEval β φ ω t i`. -/
@[expose] noncomputable def dmdEquilibriumEval (a_b : ι → ℂ) (β : κ → ℂ) (φ : κ → ι → ℂ)
    (ω : κ → ℂ) (t : ℝ) : ι → ℂ :=
  fun i ↦ a_b i + dmdContinuousEval β φ ω t i

theorem dmdEquilibriumEval_def (a_b : ι → ℂ) (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ) (t : ℝ) :
    dmdEquilibriumEval a_b β φ ω t = fun i ↦ a_b i + dmdContinuousEval β φ ω t i := rfl

@[simp, grind =] theorem dmdEquilibriumEval_apply (a_b : ι → ℂ) (β : κ → ℂ) (φ : κ → ι → ℂ)
    (ω : κ → ℂ) (t : ℝ) (i : ι) :
    dmdEquilibriumEval a_b β φ ω t i = a_b i + dmdContinuousEval β φ ω t i := rfl

/-- Subtracting the equilibrium state `a_b` from `dmdEquilibriumEval a_b β φ ω` recovers
`dmdContinuousEval β φ ω`. -/
@[simp, grind =] theorem dmdEquilibriumSub_dmdEquilibriumEval (a_b : ι → ℂ) (β : κ → ℂ)
    (φ : κ → ι → ℂ) (ω : κ → ℂ) (t : ℝ) :
    dmdEquilibriumSub (dmdEquilibriumEval a_b β φ ω) a_b t = dmdContinuousEval β φ ω t := by
  ext i; simp [dmdEquilibriumSub_apply, dmdEquilibriumEval_apply]

/-- At `t = 0` and `p = 0`, `dmdContinuousEval` and `dmdDiscreteEval` coincide. -/
theorem dmdContinuousEval_zero_eq_dmdDiscreteEval_zero (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ)
    (lam : κ → ℂ) : dmdContinuousEval β φ ω 0 = dmdDiscreteEval β φ lam 0 := by ext i; simp

/-- **Continuous linear ODE solution**: if every mode `φ j` satisfies `B.mulVec (φ j) = ω j • φ j`,
then `s ↦ dmdContinuousEval β φ ω s i` has derivative `(B.mulVec (dmdContinuousEval β φ ω t)) i`
at `t`. -/
theorem hasDerivAt_dmdContinuousEval [Fintype ι] {B : Matrix ι ι ℂ} (β : κ → ℂ)
    {φ : κ → ι → ℂ} {ω : κ → ℂ} (heig : ∀ j : κ, B.mulVec (φ j) = ω j • φ j) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ dmdContinuousEval β φ ω s i)
      ((B.mulVec (dmdContinuousEval β φ ω t)) i) t := by
  have hterm : ∀ j : κ,
      HasDerivAt (fun s : ℝ ↦ β j * Complex.exp (ω j * (s : ℂ)) * φ j i)
        (β j * Complex.exp (ω j * (t : ℂ)) * (ω j * φ j i)) t := fun j ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω j * (s : ℂ)) (ω j) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (ω j)
    simpa only [mul_assoc] using (hlin.cexp.const_mul (β j)).mul_const (φ j i)
  have hsum : HasDerivAt (fun s : ℝ ↦ dmdContinuousEval β φ ω s i)
      (∑ j : κ, β j * Complex.exp (ω j * (t : ℂ)) * (ω j * φ j i)) t :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hrhs : (B.mulVec (dmdContinuousEval β φ ω t)) i =
      ∑ j : κ, β j * Complex.exp (ω j * (t : ℂ)) * (ω j * φ j i) := by
    have hexp_vec : dmdContinuousEval β φ ω t =
        ∑ j : κ, (β j * Complex.exp (ω j * (t : ℂ))) • φ j := by
      ext r; simp [Finset.sum_apply, smul_eq_mul]
    have hBvec : B.mulVec (dmdContinuousEval β φ ω t) =
        ∑ j : κ, (β j * Complex.exp (ω j * (t : ℂ))) • (ω j • φ j) := by
      rw [hexp_vec]
      change B.mulVecLin (∑ j : κ, (β j * Complex.exp (ω j * (t : ℂ))) • φ j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Matrix.mulVecLin_apply, heig j]
    rw [hBvec]; simp [Finset.sum_apply, smul_eq_mul]
  rwa [hrhs]

/-- **Affine equilibrium ODE solution**: if `∀ j, B.mulVec (φ j) = ω j • φ j`, then
`s ↦ dmdEquilibriumEval a_b β φ ω s i` has derivative
`(B.mulVec (dmdEquilibriumEval a_b β φ ω t - a_b)) i` at `t`. -/
theorem hasDerivAt_dmdEquilibriumEval [Fintype ι] {B : Matrix ι ι ℂ} (a_b : ι → ℂ) (β : κ → ℂ)
    {φ : κ → ι → ℂ} {ω : κ → ℂ} (heig : ∀ j : κ, B.mulVec (φ j) = ω j • φ j) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ dmdEquilibriumEval a_b β φ ω s i)
      ((B.mulVec (dmdEquilibriumEval a_b β φ ω t - a_b)) i) t := by
  have hsub : dmdEquilibriumEval a_b β φ ω t - a_b = dmdContinuousEval β φ ω t := by
    rw [← dmdEquilibriumSub_def, dmdEquilibriumSub_dmdEquilibriumEval]
  rw [hsub]
  simpa only [zero_add, dmdEquilibriumEval_apply] using
    (hasDerivAt_const t (a_b i)).fun_add (hasDerivAt_dmdContinuousEval β heig t i)

/-- **Uniform time-step equivalence**: sampling `dmdContinuousEval` at `t₀ + p * Δt` equals
`dmdDiscreteEval` with shifted amplitudes `β j * exp (ω j * t₀)` and multipliers
`exp (ω j * Δt)`. -/
theorem dmdContinuousEval_add_nat_mul (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ) (t₀ Δt : ℝ)
    (p : ℕ) :
    dmdContinuousEval β φ ω (t₀ + (p : ℝ) * Δt) =
      dmdDiscreteEval (fun j ↦ β j * Complex.exp (ω j * (t₀ : ℂ))) φ
        (fun j ↦ Complex.exp (ω j * (Δt : ℂ))) p := by
  ext i
  simp only [dmdContinuousEval_apply, dmdDiscreteEval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (ω j * ((t₀ + (p : ℝ) * Δt : ℝ) : ℂ)) =
      Complex.exp (ω j * (t₀ : ℂ)) * Complex.exp (ω j * (Δt : ℂ)) ^ p := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show ω j * ((p : ℂ) * (Δt : ℂ)) = (p : ℂ) * (ω j * (Δt : ℂ)) by ring,
      Complex.exp_nat_mul]
  rw [hexp]; ring

/-- Uniform time-step specialization at `t₀ = 0`. -/
theorem dmdContinuousEval_nat_mul (β : κ → ℂ) (φ : κ → ι → ℂ) (ω : κ → ℂ) (Δt : ℝ) (p : ℕ) :
    dmdContinuousEval β φ ω ((p : ℝ) * Δt) =
      dmdDiscreteEval β φ (fun j ↦ Complex.exp (ω j * (Δt : ℂ))) p := by
  simpa using dmdContinuousEval_add_nat_mul β φ ω 0 Δt p

/-- **Logarithmic frequency recovery**: when `∀ j, lam j ≠ 0` and `Δt ≠ 0`, setting
`ω j := Complex.log (lam j) / (Δt : ℂ)` recovers `dmdContinuousEval β φ ω (p * Δt) =
dmdDiscreteEval β φ lam p`. -/
theorem dmdContinuousEval_log_div (β : κ → ℂ) (φ : κ → ι → ℂ) {lam : κ → ℂ} {Δt : ℝ}
    (hlam : ∀ j : κ, lam j ≠ 0) (hΔt : Δt ≠ 0) (p : ℕ) :
    dmdContinuousEval β φ (fun j ↦ Complex.log (lam j) / (Δt : ℂ)) ((p : ℝ) * Δt) =
      dmdDiscreteEval β φ lam p := by
  have hΔtC : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt
  rw [dmdContinuousEval_nat_mul]
  congr 1; funext j
  rw [div_mul_cancel₀ _ hΔtC, Complex.exp_log (hlam j)]

private lemma tendsto_cexp_mul_ofReal_atTop_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun t : ℝ ↦ ‖Complex.exp (z * (t : ℂ))‖) = fun t : ℝ ↦ Real.exp (z.re * t) := by
    ext t
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hz tendsto_id)

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) {f : α → ℝ → ℂ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ a ∈ s, f a t) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have hadd := (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
    simpa only [add_zero] using hadd

/-- When `(ω j).re < 0` for all `j : κ`, `dmdContinuousEval β φ ω t → 0` as `t → +∞`. -/
theorem tendsto_dmdContinuousEval_atTop_zero (β : κ → ℂ) (φ : κ → ι → ℂ) {ω : κ → ℂ}
    (hω : ∀ j : κ, (ω j).re < 0) :
    Tendsto (dmdContinuousEval β φ ω) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_sum_zero Finset.univ fun j _ ↦ by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_cexp_mul_ofReal_atTop_zero (hω j)).const_mul (β j)).mul_const (φ j i)

/-- **Equilibrium-subtracted asymptotic steady-state limit**: if `(ω j).re < 0` for every mode
`j : κ`, then `dmdEquilibriumEval a_b β φ ω t → a_b` as `t → +∞`. -/
theorem tendsto_dmdEquilibriumEval_atTop (a_b : ι → ℂ) (β : κ → ℂ) (φ : κ → ι → ℂ) {ω : κ → ℂ}
    (hω : ∀ j : κ, (ω j).re < 0) :
    Tendsto (dmdEquilibriumEval a_b β φ ω) atTop (𝓝 a_b) := by
  rw [tendsto_pi_nhds]
  intro i
  have hcont := (tendsto_pi_nhds.mp (tendsto_dmdContinuousEval_atTop_zero β φ hω)) i
  have hadd := (tendsto_const_nhds (x := a_b i)).add hcont
  dsimp only [dmdEquilibriumEval_apply]
  simpa only [Pi.zero_apply, add_zero] using hadd

end ModalTrajectories

end PaperLib.ReducedOrder
