/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Smoothness, Derivatives, and Nilpotent Neumann Bounds for Additive Sylvester Operators

This module develops continuous linear operator representations, `Ring.inverse` solvers, Hurwitz
invertibility, analytic/smooth dependence, exact parametric derivatives, and nilpotent
Neumann-series `ℓ²`-operator norm bounds for the additive Sylvester operator
$$X \mapsto L X + X R^\top$$
(`Matrix.sylvesterAddLinearMap` from `PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester`).

## Main definitions

* `PaperLib.Matrix.sylvesterAddOpCLM`: the additive Sylvester operator
  `X ↦ L * X + X * R_matᵀ` bundled as a continuous `𝕜`-linear map.
* `PaperLib.Matrix.sylvesterAddSolve`: algebraic solver via `Ring.inverse`.
* `PaperLib.Matrix.nilpSylvesterOp`: homogeneous nilpotent additive Sylvester operator
  `X ↦ N * X + X * Nᵀ`.

## Main results

* **CLM & solver**: `PaperLib.Matrix.sylvesterAddOpCLM_def`,
  `PaperLib.Matrix.sylvesterAddOpCLM_apply`,
  `PaperLib.Matrix.isUnit_sylvesterAddOpCLM_iff`,
  `PaperLib.Matrix.sylvesterAddSolve_def`,
  `PaperLib.Matrix.sylvesterAddSolve_zero_right`,
  `PaperLib.Matrix.sylvesterAddSolve_add_right`,
  `PaperLib.Matrix.sylvesterAddSolve_sub_right`,
  `PaperLib.Matrix.sylvesterAddSolve_smul_right`,
  `PaperLib.Matrix.sylvesterAddSolve_neg_right`,
  `PaperLib.Matrix.sylvesterAddLinearMap_sylvesterAddSolve_of_isUnit`,
  `PaperLib.Matrix.mul_sylvesterAddSolve_add_of_isUnit`,
  `PaperLib.Matrix.sylvesterAddSolve_sylvesterAddLinearMap_of_isUnit`,
  `PaperLib.Matrix.sylvesterAddSolve_eq_of_eq_of_isUnit`,
  `PaperLib.Matrix.sylvesterAddSolve_eq_ringInverse_sylvesterAddOpCLM`.
* **Hurwitz invertibility**:
  `PaperLib.Matrix.IsHurwitzStable.isUnit_sylvesterAddLinearMap`,
  `PaperLib.Matrix.IsHurwitzStable.isUnit_sylvesterAddOpCLM`,
  `PaperLib.Matrix.IsHurwitzStable.isUnit_sylvesterAddLinearMap_neg`,
  `PaperLib.Matrix.IsHurwitzStable.isUnit_sylvesterAddOpCLM_neg`.
* **Smoothness & derivative**: `PaperLib.Matrix.contDiff_sylvesterAddOpCLM`,
  `PaperLib.Matrix.contDiffAt_sylvesterAddSolve_of_isUnit`,
  `PaperLib.Matrix.contDiffAt_sylvesterAddSolve_comp`,
  `PaperLib.Matrix.hasDerivAt_sylvesterAddSolve_comp`.
* **Nilpotent Neumann bounds**: `PaperLib.Matrix.nilpSylvesterOp_def`,
  `PaperLib.Matrix.nilpSylvesterOp_apply`,
  `PaperLib.Matrix.pow_nilpSylvesterOp_eq_zero`,
  `PaperLib.Matrix.sylvesterAddLinearMap_neg_smul_one_add`,
  `PaperLib.Matrix.eq_neumann_of_sylvesterAdd_neg_smul_one_add`,
  `PaperLib.Matrix.l2_opNorm_le_of_sylvesterAdd_neg_smul_one_add`,
  `PaperLib.Matrix.l2_opNorm_le_sum_of_sylvesterAdd_neg_smul_one_add`,
  `PaperLib.Matrix.eq_neumann_of_sylvesterAdd_neg_inv_two_mul_add`,
  `PaperLib.Matrix.l2_opNorm_le_of_sylvesterAdd_neg_inv_two_mul_add`,
  `PaperLib.Matrix.l2_opNorm_le_sum_of_sylvesterAdd_neg_inv_two_mul_add`.

## References

* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University
  Press, 2012, doi:10.1017/cbo9781139020411.
* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
  in Mathematics, vol. 140, American Mathematical Society, 2012, doi:10.1090/gsm/140.
* Nicholas J. Higham, *Functions of Matrices: Theory and Computation*, Society for
  Industrial and Applied Mathematics, 2008, doi:10.1137/1.9780898717778.
* Peter Benner, Jing-Rebecca Li, and Thilo Penzl, *Numerical solution of large-scale
  Lyapunov equations, Riccati equations, and linear-quadratic optimal control problems*,
  Numerical Linear Algebra with Applications 15 (2008), no. 9, 755--777,
  doi:10.1002/nla.622.
-/

public section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Continuous Additive Sylvester Operator and Algebraic Solver -/

/-- The additive Sylvester operator `X ↦ L * X + X * R_matᵀ` on `Matrix m n 𝕜` bundled as a
continuous `𝕜`-linear map for the native topology on `Matrix m n 𝕜`. -/
noncomputable def sylvesterAddOpCLM (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n]
    (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) : Matrix m n 𝕜 →L[𝕜] Matrix m n 𝕜 :=
  (sylvesterAddLinearMap L R_mat).toContinuousLinearMap

section SylvesterAddCLM

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Definitional expansion of `PaperLib.Matrix.sylvesterAddOpCLM`. -/
theorem sylvesterAddOpCLM_def (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) :
    sylvesterAddOpCLM 𝕜 m n L R_mat = (sylvesterAddLinearMap L R_mat).toContinuousLinearMap :=
  by rfl

/-- Evaluating `PaperLib.Matrix.sylvesterAddOpCLM 𝕜 m n L R_mat` at `X` yields
`L * X + X * R_matᵀ`. -/
@[simp, grind =]
theorem sylvesterAddOpCLM_apply (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) (X : Matrix m n 𝕜) :
    sylvesterAddOpCLM 𝕜 m n L R_mat X = L * X + X * R_matᵀ := by
  simp [sylvesterAddOpCLM_def]

/-- `sylvesterAddOpCLM 𝕜 m n L R_mat` is a unit iff `sylvesterAddLinearMap L R_mat` is a unit. -/
theorem isUnit_sylvesterAddOpCLM_iff {L : Matrix m m 𝕜} {R_mat : Matrix n n 𝕜} :
    IsUnit (sylvesterAddOpCLM 𝕜 m n L R_mat) ↔ IsUnit (sylvesterAddLinearMap L R_mat) := by
  classical
  open scoped _root_.Matrix.Norms.L2Operator in
  have hEq : sylvesterAddOpCLM 𝕜 m n L R_mat =
      Module.End.toContinuousLinearMap (Matrix m n 𝕜) (sylvesterAddLinearMap L R_mat) := rfl
  rw [hEq]
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.map (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m n 𝕜)).toRingHom⟩
  have h' := h.map (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m n 𝕜)).symm.toRingHom
  change IsUnit ((Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m n 𝕜)).symm
    ((Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m n 𝕜))
      (sylvesterAddLinearMap L R_mat))) at h'
  rwa [AlgEquiv.symm_apply_apply] at h'

/-- Algebraic solver for `L * X + X * R_matᵀ = C` via `Ring.inverse`. -/
noncomputable def sylvesterAddSolve (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Ring.inverse (sylvesterAddLinearMap L R_mat) C

/-- Definitional expansion of `PaperLib.Matrix.sylvesterAddSolve`. -/
theorem sylvesterAddSolve_def (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    sylvesterAddSolve L R_mat C = Ring.inverse (sylvesterAddLinearMap L R_mat) C := by rfl

/-- Solving the homogeneous additive Sylvester equation yields `0`. -/
@[simp, grind =]
theorem sylvesterAddSolve_zero_right (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) :
    sylvesterAddSolve L R_mat (0 : Matrix m n 𝕜) = 0 := by simp [sylvesterAddSolve_def]

/-- `PaperLib.Matrix.sylvesterAddSolve L R_mat` is additive in `C`. -/
theorem sylvesterAddSolve_add_right (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜)
    (C₁ C₂ : Matrix m n 𝕜) : sylvesterAddSolve L R_mat (C₁ + C₂) =
      sylvesterAddSolve L R_mat C₁ + sylvesterAddSolve L R_mat C₂ := by
  simp [sylvesterAddSolve_def]

/-- `PaperLib.Matrix.sylvesterAddSolve L R_mat` commutes with subtraction in `C`. -/
theorem sylvesterAddSolve_sub_right (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜)
    (C₁ C₂ : Matrix m n 𝕜) : sylvesterAddSolve L R_mat (C₁ - C₂) =
      sylvesterAddSolve L R_mat C₁ - sylvesterAddSolve L R_mat C₂ := by
  simp [sylvesterAddSolve_def]

/-- `PaperLib.Matrix.sylvesterAddSolve L R_mat` is `𝕜`-homogeneous in `C`. -/
theorem sylvesterAddSolve_smul_right (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) (c : 𝕜)
    (C : Matrix m n 𝕜) : sylvesterAddSolve L R_mat (c • C) = c • sylvesterAddSolve L R_mat C := by
  simp [sylvesterAddSolve_def]

/-- `PaperLib.Matrix.sylvesterAddSolve L R_mat` commutes with negation in `C`. -/
theorem sylvesterAddSolve_neg_right (L : Matrix m m 𝕜) (R_mat : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    sylvesterAddSolve L R_mat (-C) = -sylvesterAddSolve L R_mat C := by simp [sylvesterAddSolve_def]

/-- Right-inverse property of `PaperLib.Matrix.sylvesterAddSolve` at any unit point. -/
theorem sylvesterAddLinearMap_sylvesterAddSolve_of_isUnit {L : Matrix m m 𝕜} {R_mat : Matrix n n 𝕜}
    (hLR : IsUnit (sylvesterAddLinearMap L R_mat)) (C : Matrix m n 𝕜) :
    sylvesterAddLinearMap L R_mat (sylvesterAddSolve L R_mat C) = C := by
  have h := LinearMap.congr_fun (Ring.mul_inverse_cancel (sylvesterAddLinearMap L R_mat) hLR) C
  simpa [sylvesterAddSolve_def, mul_apply_eq_comp] using h

/-- Expanded form: `L * sylvesterAddSolve L R_mat C + sylvesterAddSolve L R_mat C * R_matᵀ = C`.
-/
theorem mul_sylvesterAddSolve_add_of_isUnit {L : Matrix m m 𝕜} {R_mat : Matrix n n 𝕜}
    (hLR : IsUnit (sylvesterAddLinearMap L R_mat)) (C : Matrix m n 𝕜) :
    L * sylvesterAddSolve L R_mat C + sylvesterAddSolve L R_mat C * R_matᵀ = C := by
  simpa only [sylvesterAddLinearMap_apply] using
    sylvesterAddLinearMap_sylvesterAddSolve_of_isUnit hLR C

/-- Left-inverse property of `PaperLib.Matrix.sylvesterAddSolve` at any unit point. -/
theorem sylvesterAddSolve_sylvesterAddLinearMap_of_isUnit {L : Matrix m m 𝕜}
    {R_mat : Matrix n n 𝕜} (hLR : IsUnit (sylvesterAddLinearMap L R_mat)) (X : Matrix m n 𝕜) :
    sylvesterAddSolve L R_mat (sylvesterAddLinearMap L R_mat X) = X := by
  simpa [sylvesterAddSolve_def, mul_apply_eq_comp] using
    LinearMap.congr_fun (Ring.inverse_mul_cancel (sylvesterAddLinearMap L R_mat) hLR) X

/-- Uniqueness characterization of `PaperLib.Matrix.sylvesterAddSolve` at any unit point. -/
theorem sylvesterAddSolve_eq_of_eq_of_isUnit {L : Matrix m m 𝕜} {R_mat : Matrix n n 𝕜}
    {X C : Matrix m n 𝕜} (hLR : IsUnit (sylvesterAddLinearMap L R_mat))
    (h : L * X + X * R_matᵀ = C) : sylvesterAddSolve L R_mat C = X := by
  rw [← h, ← sylvesterAddLinearMap_apply]
  exact sylvesterAddSolve_sylvesterAddLinearMap_of_isUnit hLR X

/-- Coincidence with `Ring.inverse (sylvesterAddOpCLM 𝕜 m n L R_mat)`. -/
theorem sylvesterAddSolve_eq_ringInverse_sylvesterAddOpCLM (L : Matrix m m 𝕜)
    (R_mat : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    sylvesterAddSolve L R_mat C = Ring.inverse (sylvesterAddOpCLM 𝕜 m n L R_mat) C := by
  classical
  open scoped _root_.Matrix.Norms.L2Operator in
  let e : (Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜) ≃+* (Matrix m n 𝕜 →L[𝕜] Matrix m n 𝕜) :=
    (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (Matrix m n 𝕜)).toRingEquiv
  have hinv : e (Ring.inverse (sylvesterAddLinearMap L R_mat)) =
      Ring.inverse (e (sylvesterAddLinearMap L R_mat)) := by
    by_cases h : IsUnit (sylvesterAddLinearMap L R_mat)
    · obtain ⟨u, hu⟩ := h
      rw [← hu, Ring.inverse_unit]
      exact (Ring.inverse_unit (Units.map e.toMonoidHom u)).symm
    · have h' : ¬ IsUnit (e (sylvesterAddLinearMap L R_mat)) :=
        fun hu ↦ h (by simpa using hu.map e.symm.toRingHom)
      rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h', map_zero]
  exact DFunLike.congr_fun hinv C

end SylvesterAddCLM

/-! ### 2. Hurwitz Invertibility -/

section HurwitzInvertibility

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A` is Hurwitz stable, then `sylvesterAddLinearMap A A` is a unit. -/
theorem IsHurwitzStable.isUnit_sylvesterAddLinearMap {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) : IsUnit (sylvesterAddLinearMap A A) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
  intro X hX; rw [sylvesterAddLinearMap_apply] at hX
  exact hA.eq_zero_of_mul_add_mul_transpose_eq_zero hX

/-- If `A` is Hurwitz stable, then `sylvesterAddOpCLM ℝ ι ι A A` is a unit. -/
theorem IsHurwitzStable.isUnit_sylvesterAddOpCLM {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) :
    IsUnit (sylvesterAddOpCLM ℝ ι ι A A) :=
  isUnit_sylvesterAddOpCLM_iff.mpr (IsHurwitzStable.isUnit_sylvesterAddLinearMap hA)

/-- If `-L` is Hurwitz stable, then `sylvesterAddLinearMap L L` is a unit. -/
theorem IsHurwitzStable.isUnit_sylvesterAddLinearMap_neg {L : Matrix ι ι ℝ}
    (hL : (-L).IsHurwitzStable) : IsUnit (sylvesterAddLinearMap L L) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
  intro X hX; rw [sylvesterAddLinearMap_apply] at hX
  refine hL.eq_zero_of_mul_add_mul_transpose_eq_zero ?_
  rw [_root_.Matrix.neg_mul, _root_.Matrix.transpose_neg, _root_.Matrix.mul_neg, ← neg_add, hX,
    neg_zero]

/-- If `-L` is Hurwitz stable, then `sylvesterAddOpCLM ℝ ι ι L L` is a unit. -/
theorem IsHurwitzStable.isUnit_sylvesterAddOpCLM_neg {L : Matrix ι ι ℝ}
    (hL : (-L).IsHurwitzStable) : IsUnit (sylvesterAddOpCLM ℝ ι ι L L) :=
  isUnit_sylvesterAddOpCLM_iff.mpr (IsHurwitzStable.isUnit_sylvesterAddLinearMap_neg hL)

end HurwitzInvertibility

/-! ### 3. Analytic Smoothness and Exact Derivative -/

section SylvesterSmooth

open scoped ContDiff _root_.Matrix.Norms.L2Operator Topology

private noncomputable def sylvesterAddOpCLMPair (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Fintype n] :
    (Matrix m m 𝕜 × Matrix n n 𝕜) →L[𝕜] (Matrix m n 𝕜 →L[𝕜] Matrix m n 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ sylvesterAddOpCLM 𝕜 m n p.1 p.2
      map_add' := fun p q ↦ ContinuousLinearMap.ext fun X ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, sylvesterAddOpCLM_apply,
          Prod.fst_add, Prod.snd_add, _root_.Matrix.add_mul, _root_.Matrix.transpose_add,
          _root_.Matrix.mul_add]
        abel
      map_smul' := fun c p ↦ ContinuousLinearMap.ext fun X ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, sylvesterAddOpCLM_apply,
          Prod.smul_fst, Prod.smul_snd, _root_.Matrix.smul_mul, _root_.Matrix.transpose_smul,
          _root_.Matrix.mul_smul, smul_add, RingHom.id_apply] }

section ContDiffSection

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under `Matrix.Norms.L2Operator`, `(L, R_mat) ↦ sylvesterAddOpCLM 𝕜 m n L R_mat` is
`ContDiff 𝕜 ⊤` (in fact continuous `𝕜`-linear). -/
theorem contDiff_sylvesterAddOpCLM :
    ContDiff 𝕜 ⊤
      (fun p : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ sylvesterAddOpCLM 𝕜 m n p.1 p.2) :=
  (sylvesterAddOpCLMPair 𝕜 m n).contDiff

/-- **Smooth dependence of `sylvesterAddSolve` on `(L, R_mat, C)` at any invertible point**:
for any `k : ℕ∞ω` and any `(L₀, R₀, C₀)` with `IsUnit (sylvesterAddLinearMap L₀ R₀)`,
`(L, R_mat, C) ↦ sylvesterAddSolve L R_mat C` is `ContDiffAt 𝕜 k` at `(L₀, R₀, C₀)`. -/
theorem contDiffAt_sylvesterAddSolve_of_isUnit {k : ℕ∞ω}
    {L₀ : Matrix m m 𝕜} {R₀ : Matrix n n 𝕜} {C₀ : Matrix m n 𝕜}
    (hLR₀ : IsUnit (sylvesterAddLinearMap L₀ R₀)) :
    ContDiffAt 𝕜 k
      (fun p : Matrix m m 𝕜 × Matrix n n 𝕜 × Matrix m n 𝕜 ↦ sylvesterAddSolve p.1 p.2.1 p.2.2)
      (L₀, R₀, C₀) := by
  obtain ⟨u, hu⟩ := isUnit_sylvesterAddOpCLM_iff.mpr hLR₀
  have hinv : ContDiffAt 𝕜 k
      (fun q : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ Ring.inverse (sylvesterAddOpCLM 𝕜 m n q.1 q.2))
      (L₀, R₀) :=
    ((hu ▸ contDiffAt_ringInverse 𝕜 u).comp (L₀, R₀)
      (contDiff_sylvesterAddOpCLM.of_le le_top).contDiffAt)
  have hpair : ContDiffAt 𝕜 k (fun p : Matrix m m 𝕜 × Matrix n n 𝕜 × Matrix m n 𝕜 ↦
      Ring.inverse (sylvesterAddOpCLM 𝕜 m n p.1 p.2.1) p.2.2) (L₀, R₀, C₀) :=
    (hinv.comp (L₀, R₀, C₀)
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))).clm_apply
      (contDiffAt_snd.comp _ contDiffAt_snd)
  exact hpair.congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun p ↦
      sylvesterAddSolve_eq_ringInverse_sylvesterAddOpCLM p.1 p.2.1 p.2.2

/-- Composition rule for smoothness of `γ ↦ sylvesterAddSolve (L γ) (R_mat γ) (C γ)` at a point
`γ₀` where `IsUnit (sylvesterAddLinearMap (L γ₀) (R_mat γ₀))`. -/
theorem contDiffAt_sylvesterAddSolve_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {k : ℕ∞ω} {L : E → Matrix m m 𝕜} {R_mat : E → Matrix n n 𝕜} {C : E → Matrix m n 𝕜}
    {γ₀ : E} (hL : ContDiffAt 𝕜 k L γ₀) (hR : ContDiffAt 𝕜 k R_mat γ₀)
    (hC : ContDiffAt 𝕜 k C γ₀) (hLR₀ : IsUnit (sylvesterAddLinearMap (L γ₀) (R_mat γ₀))) :
    ContDiffAt 𝕜 k (fun γ ↦ sylvesterAddSolve (L γ) (R_mat γ) (C γ)) γ₀ :=
  show ContDiffAt 𝕜 k ((fun p : Matrix m m 𝕜 × Matrix n n 𝕜 × Matrix m n 𝕜 ↦
      sylvesterAddSolve p.1 p.2.1 p.2.2) ∘ fun γ ↦ (L γ, R_mat γ, C γ)) γ₀ from
    (contDiffAt_sylvesterAddSolve_of_isUnit hLR₀).comp γ₀ (hL.prodMk (hR.prodMk hC))

end ContDiffSection

/-- **Exact derivative of a parametric additive Sylvester solution**: if `L`, `R_mat`, `C` have
derivatives `L'`, `R'`, `C'` at `γ₀` and `sylvesterAddLinearMap (L γ₀) (R_mat γ₀)` is a unit,
then `γ ↦ sylvesterAddSolve (L γ) (R_mat γ) (C γ)` has derivative
`sylvesterAddSolve (L γ₀) (R_mat γ₀) (C' - (L' * W + W * R'ᵀ))` at `γ₀`, where
`W = sylvesterAddSolve (L γ₀) (R_mat γ₀) (C γ₀)`. -/
theorem hasDerivAt_sylvesterAddSolve_comp {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {L : 𝕜 → Matrix m m 𝕜} {R_mat : 𝕜 → Matrix n n 𝕜} {C : 𝕜 → Matrix m n 𝕜}
    {L' : Matrix m m 𝕜} {R' : Matrix n n 𝕜} {C' : Matrix m n 𝕜} {γ₀ : 𝕜}
    (hL : HasDerivAt L L' γ₀) (hR : HasDerivAt R_mat R' γ₀) (hC : HasDerivAt C C' γ₀)
    (hLR₀ : IsUnit (sylvesterAddLinearMap (L γ₀) (R_mat γ₀))) :
    HasDerivAt (fun γ ↦ sylvesterAddSolve (L γ) (R_mat γ) (C γ))
      (sylvesterAddSolve (L γ₀) (R_mat γ₀)
        (C' - (L' * sylvesterAddSolve (L γ₀) (R_mat γ₀) (C γ₀) +
          sylvesterAddSolve (L γ₀) (R_mat γ₀) (C γ₀) * R'ᵀ))) γ₀ := by
  classical
  obtain ⟨u, hu⟩ := isUnit_sylvesterAddOpCLM_iff.mpr hLR₀
  have hOp : HasDerivAt (fun γ ↦ sylvesterAddOpCLM 𝕜 m n (L γ) (R_mat γ))
      (sylvesterAddOpCLM 𝕜 m n L' R') γ₀ :=
    (sylvesterAddOpCLMPair 𝕜 m n).hasFDerivAt.comp_hasDerivAt γ₀ (hL.prodMk hR)
  have hInv : HasDerivAt (fun γ ↦ Ring.inverse (sylvesterAddOpCLM 𝕜 m n (L γ) (R_mat γ))) _ γ₀ :=
    (hasFDerivAt_ringInverse (𝕜 := 𝕜) u).comp_hasDerivAt_of_eq γ₀ hOp hu
  have hApp := hInv.clm_apply hC
  have hfun : (fun γ ↦ Ring.inverse (sylvesterAddOpCLM 𝕜 m n (L γ) (R_mat γ)) (C γ)) =
      fun γ ↦ sylvesterAddSolve (L γ) (R_mat γ) (C γ) :=
    funext fun γ ↦ (sylvesterAddSolve_eq_ringInverse_sylvesterAddOpCLM (L γ) (R_mat γ) (C γ)).symm
  rw [hfun] at hApp
  refine hApp.congr_deriv ?_
  have hu_inv : ∀ X : Matrix m n 𝕜,
      (↑u⁻¹ : Matrix m n 𝕜 →L[𝕜] Matrix m n 𝕜) X = sylvesterAddSolve (L γ₀) (R_mat γ₀) X :=
    fun X ↦ by rw [sylvesterAddSolve_eq_ringInverse_sylvesterAddOpCLM, ← hu, Ring.inverse_unit]
  have hring : Ring.inverse (sylvesterAddOpCLM 𝕜 m n (L γ₀) (R_mat γ₀)) C' =
      sylvesterAddSolve (L γ₀) (R_mat γ₀) C' :=
    (sylvesterAddSolve_eq_ringInverse_sylvesterAddOpCLM (L γ₀) (R_mat γ₀) C').symm
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  change (-(↑u⁻¹ * sylvesterAddOpCLM 𝕜 m n L' R' * ↑u⁻¹)) (C γ₀) +
      Ring.inverse (sylvesterAddOpCLM 𝕜 m n (L γ₀) (R_mat γ₀)) C' = _
  rw [hring, FunLike.coe_neg, Pi.neg_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hu_inv (C γ₀), sylvesterAddOpCLM_apply,
    hu_inv (L' * sylvesterAddSolve (L γ₀) (R_mat γ₀) (C γ₀) +
      sylvesterAddSolve (L γ₀) (R_mat γ₀) (C γ₀) * R'ᵀ), sylvesterAddSolve_sub_right]
  abel

end SylvesterSmooth

/-! ### 4. Nilpotent Neumann-Series Inverse Bounds -/

section NilpotentNeumann

section NilpOpDef

variable {ι : Type*} [Fintype ι]

/-- The homogeneous nilpotent additive Sylvester operator `X ↦ N * X + X * Nᵀ` on
`Matrix ι ι ℝ`. -/
def nilpSylvesterOp (N : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  mulLeftLinearMap ℝ ι N + mulRightLinearMap ℝ ι Nᵀ

/-- Definitional expansion of `PaperLib.Matrix.nilpSylvesterOp`. -/
theorem nilpSylvesterOp_def (N : Matrix ι ι ℝ) :
    nilpSylvesterOp N = mulLeftLinearMap ℝ ι N + mulRightLinearMap ℝ ι Nᵀ := by rfl

/-- Applying `PaperLib.Matrix.nilpSylvesterOp N` to `X` yields `N * X + X * Nᵀ`. -/
@[simp, grind =]
theorem nilpSylvesterOp_apply (N X : Matrix ι ι ℝ) : nilpSylvesterOp N X = N * X + X * Nᵀ := by
  simp [nilpSylvesterOp_def]

end NilpOpDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `N ^ m = 0`, then `(nilpSylvesterOp N) ^ (2 * m - 1) = 0`. -/
theorem pow_nilpSylvesterOp_eq_zero {m : ℕ} {N : Matrix ι ι ℝ} (hN : N ^ m = 0) :
    nilpSylvesterOp N ^ (2 * m - 1) = 0 := by
  have hL : mulLeftLinearMap ℝ ι N ^ m = 0 := by rw [mulLeftLinearMap_pow, hN]; ext X i j; simp
  have hR : mulRightLinearMap ℝ ι Nᵀ ^ m = 0 := by
    rw [mulRightLinearMap_pow, ← _root_.Matrix.transpose_pow, hN, _root_.Matrix.transpose_zero]
    ext X i j; simp
  rw [nilpSylvesterOp_def, two_mul]
  exact (commute_mulLeftLinearMap_mulRightLinearMap N Nᵀ).add_pow_add_eq_zero_of_pow_eq_zero hL hR

/-- Decomposition of `sylvesterAddLinearMap (-c • 1 + N) (-c • 1 + N)` into `-(2 * c) • id` plus
`nilpSylvesterOp N`. -/
theorem sylvesterAddLinearMap_neg_smul_one_add (c : ℝ) (N : Matrix ι ι ℝ) :
    sylvesterAddLinearMap (-c • (1 : Matrix ι ι ℝ) + N) (-c • (1 : Matrix ι ι ℝ) + N) =
      -(2 * c) • (LinearMap.id : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) + nilpSylvesterOp N := by
  ext X i j
  simp only [sylvesterAddLinearMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, nilpSylvesterOp_apply, _root_.Matrix.add_mul, _root_.Matrix.smul_mul,
    _root_.Matrix.one_mul, _root_.Matrix.transpose_add, _root_.Matrix.transpose_smul,
    _root_.Matrix.transpose_one, _root_.Matrix.mul_add, _root_.Matrix.mul_smul,
    _root_.Matrix.mul_one, _root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Finite Neumann-series inversion for shifted nilpotent additive Sylvester equations**: if
`c ≠ 0`, `N ^ m = 0`, and `(-c • 1 + N) * X + X * (-c • 1 + N)ᵀ = -1`, then
`X = (2 * c)⁻¹ • ∑ k ∈ Finset.range (2 * m - 1), (((2 * c)⁻¹ • nilpSylvesterOp N) ^ k) 1`. -/
theorem eq_neumann_of_sylvesterAdd_neg_smul_one_add {c : ℝ} (hc : c ≠ 0) {m : ℕ}
    {N X : Matrix ι ι ℝ} (hN : N ^ m = 0)
    (hX : (-c • (1 : Matrix ι ι ℝ) + N) * X + X * (-c • (1 : Matrix ι ι ℝ) + N)ᵀ = -1) :
    X = (2 * c)⁻¹ • ∑ k ∈ Finset.range (2 * m - 1),
      (((2 * c)⁻¹ • nilpSylvesterOp N) ^ k) (1 : Matrix ι ι ℝ) := by
  let a : ℝ := (2 * c)⁻¹
  let T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := a • nilpSylvesterOp N
  have ha2c : a * (2 * c) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hc)
  have hTpow : T ^ (2 * m - 1) = 0 := by
    rw [show T = a • nilpSylvesterOp N from rfl, smul_pow,
      pow_nilpSylvesterOp_eq_zero hN, smul_zero]
  have hOpX : -(2 * c) • X + nilpSylvesterOp N X = -1 := by
    have h1 := LinearMap.congr_fun (sylvesterAddLinearMap_neg_smul_one_add c N) X
    rw [sylvesterAddLinearMap_apply, hX] at h1
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] using h1.symm
  have h1subT : (1 - T) X = a • (1 : Matrix ι ι ℝ) := by
    have hneg := congrArg (fun M : Matrix ι ι ℝ ↦ -(a • M)) hOpX
    have hlhs : -(a • (-(2 * c) • X + nilpSylvesterOp N X)) = (1 - T) X := by
      rw [smul_add, neg_add, smul_smul, mul_neg, ha2c, neg_smul, one_smul, neg_neg,
        LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, sub_eq_add_neg]
    exact hlhs.symm.trans (hneg.trans (by rw [smul_neg, neg_neg]))
  have hgeom : (∑ k ∈ Finset.range (2 * m - 1), T ^ k) * (1 - T) = 1 := by
    rw [geom_sum_mul_neg T (2 * m - 1), hTpow, sub_zero]
  calc
    X = ((∑ k ∈ Finset.range (2 * m - 1), T ^ k) * (1 - T)) X := by rw [hgeom]; rfl
    _ = (∑ k ∈ Finset.range (2 * m - 1), T ^ k) (a • (1 : Matrix ι ι ℝ)) := by
        rw [mul_apply_eq_comp, h1subT]
    _ = a • ∑ k ∈ Finset.range (2 * m - 1), (T ^ k) (1 : Matrix ι ι ℝ) := by
        rw [map_smul, LinearMap.sum_apply]

section L2NormBounds

open scoped _root_.Matrix.Norms.L2Operator

private lemma l2_opNorm_nilpSylvesterOp_le (N Y : Matrix ι ι ℝ) :
    ‖nilpSylvesterOp N Y‖ ≤ 2 * ‖N‖ * ‖Y‖ := by
  have hNT : ‖Nᵀ‖ = ‖N‖ := by
    simpa [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.l2_opNorm_conjTranspose N
  rw [nilpSylvesterOp_apply]
  calc
    ‖N * Y + Y * Nᵀ‖ ≤ ‖N * Y‖ + ‖Y * Nᵀ‖ := norm_add_le _ _
    _ ≤ ‖N‖ * ‖Y‖ + ‖Y‖ * ‖Nᵀ‖ :=
      add_le_add (_root_.Matrix.l2_opNorm_mul N Y) (_root_.Matrix.l2_opNorm_mul Y Nᵀ)
    _ = 2 * ‖N‖ * ‖Y‖ := by rw [hNT]; ring

private lemma l2_opNorm_pow_smul_nilpSylvesterOp_le {a : ℝ} (ha : 0 ≤ a)
    (N Y : Matrix ι ι ℝ) (k : ℕ) :
    ‖((a • nilpSylvesterOp N) ^ k) Y‖ ≤ (2 * a * ‖N‖) ^ k * ‖Y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    have hstep : ‖(a • nilpSylvesterOp N) (((a • nilpSylvesterOp N) ^ k) Y)‖ ≤
        (2 * a * ‖N‖) * ‖((a • nilpSylvesterOp N) ^ k) Y‖ := by
      rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg ha]
      exact (mul_le_mul_of_nonneg_left (l2_opNorm_nilpSylvesterOp_le N _) ha).trans_eq (by ring)
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring))

/-- **`ℓ²`-operator norm bound for shifted nilpotent additive Sylvester equations**: if `0 < c`,
`N ^ m = 0`, and `(-c • 1 + N) * X + X * (-c • 1 + N)ᵀ = -1`, then
`‖X‖ ≤ (2 * c)⁻¹ * ∑ k ∈ Finset.range (2 * m - 1), (2 * (2 * c)⁻¹ * ‖N‖) ^ k * ‖1‖`. -/
theorem l2_opNorm_le_of_sylvesterAdd_neg_smul_one_add {c : ℝ} (hc : 0 < c) {m : ℕ}
    {N X : Matrix ι ι ℝ} (hN : N ^ m = 0)
    (hX : (-c • (1 : Matrix ι ι ℝ) + N) * X + X * (-c • (1 : Matrix ι ι ℝ) + N)ᵀ = -1) :
    ‖X‖ ≤ (2 * c)⁻¹ * ∑ k ∈ Finset.range (2 * m - 1),
      (2 * (2 * c)⁻¹ * ‖N‖) ^ k * ‖(1 : Matrix ι ι ℝ)‖ := by
  have ha : 0 ≤ (2 * c)⁻¹ := by positivity
  rw [eq_neumann_of_sylvesterAdd_neg_smul_one_add hc.ne' hN hX, norm_smul, Real.norm_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) ha
  exact Finset.sum_le_sum fun k _ ↦ l2_opNorm_pow_smul_nilpSylvesterOp_le ha N 1 k

/-- Unit-free `ℓ²`-operator norm bound for shifted nilpotent additive Sylvester equations. -/
theorem l2_opNorm_le_sum_of_sylvesterAdd_neg_smul_one_add {c : ℝ} (hc : 0 < c) {m : ℕ}
    {N X : Matrix ι ι ℝ} (hN : N ^ m = 0)
    (hX : (-c • (1 : Matrix ι ι ℝ) + N) * X + X * (-c • (1 : Matrix ι ι ℝ) + N)ᵀ = -1) :
    ‖X‖ ≤ (2 * c)⁻¹ * ∑ k ∈ Finset.range (2 * m - 1), (2 * (2 * c)⁻¹ * ‖N‖) ^ k := by
  refine (l2_opNorm_le_of_sylvesterAdd_neg_smul_one_add hc hN hX).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  simpa using mul_le_of_le_one_right (by positivity)
    (_root_.Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℝ))

private lemma inv_two_mul_inv_two_mul {n : ℕ} (hn : 0 < n) :
    (2 * (1 / (2 * (n : ℝ))))⁻¹ = (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn0]

private lemma inv_two_mul_pos {n : ℕ} (hn : 0 < n) : 0 < 1 / (2 * (n : ℝ)) := by
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- **Neumann-series identity for `A₂ = -(1 / (2 * n)) • 1 + N`**: if `0 < n`, `N ^ m = 0`, and
`A₂ * X + X * A₂ᵀ = -1`, then
`X = (n : ℝ) • ∑ k ∈ Finset.range (2 * m - 1), (((n : ℝ) • nilpSylvesterOp N) ^ k) 1`. -/
theorem eq_neumann_of_sylvesterAdd_neg_inv_two_mul_add {n m : ℕ} (hn : 0 < n)
    {N X : Matrix ι ι ℝ} (hN : N ^ m = 0)
    (hX : (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + N) * X +
      X * (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + N)ᵀ = -1) :
    X = (n : ℝ) • ∑ k ∈ Finset.range (2 * m - 1),
      (((n : ℝ) • nilpSylvesterOp N) ^ k) (1 : Matrix ι ι ℝ) := by
  simpa only [inv_two_mul_inv_two_mul hn] using
    eq_neumann_of_sylvesterAdd_neg_smul_one_add (inv_two_mul_pos hn).ne' hN hX

/-- **`ℓ²`-operator norm bound for `A₂ = -(1 / (2 * n)) • 1 + N`**:
`‖X‖ ≤ (n : ℝ) * ∑ k ∈ Finset.range (2 * m - 1), (2 * (n : ℝ) * ‖N‖) ^ k * ‖(1 : Matrix ι ι ℝ)‖`.
-/
theorem l2_opNorm_le_of_sylvesterAdd_neg_inv_two_mul_add {n m : ℕ} (hn : 0 < n)
    {N X : Matrix ι ι ℝ} (hN : N ^ m = 0)
    (hX : (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + N) * X +
      X * (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + N)ᵀ = -1) :
    ‖X‖ ≤ (n : ℝ) * ∑ k ∈ Finset.range (2 * m - 1),
      (2 * (n : ℝ) * ‖N‖) ^ k * ‖(1 : Matrix ι ι ℝ)‖ := by
  simpa only [inv_two_mul_inv_two_mul hn] using
    l2_opNorm_le_of_sylvesterAdd_neg_smul_one_add (inv_two_mul_pos hn) hN hX

/-- **Unit-free `ℓ²`-operator norm bound for `A₂ = -(1 / (2 * n)) • 1 + N`**:
`‖X‖ ≤ (n : ℝ) * ∑ k ∈ Finset.range (2 * m - 1), (2 * (n : ℝ) * ‖N‖) ^ k`. -/
theorem l2_opNorm_le_sum_of_sylvesterAdd_neg_inv_two_mul_add {n m : ℕ} (hn : 0 < n)
    {N X : Matrix ι ι ℝ} (hN : N ^ m = 0)
    (hX : (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + N) * X +
      X * (-(1 / (2 * (n : ℝ))) • (1 : Matrix ι ι ℝ) + N)ᵀ = -1) :
    ‖X‖ ≤ (n : ℝ) * ∑ k ∈ Finset.range (2 * m - 1), (2 * (n : ℝ) * ‖N‖) ^ k := by
  simpa only [inv_two_mul_inv_two_mul hn] using
    l2_opNorm_le_sum_of_sylvesterAdd_neg_smul_one_add (inv_two_mul_pos hn) hN hX

end L2NormBounds

end NilpotentNeumann

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

private theorem sylvesterDiff_fin_two_nilpotent_witness :
    let N : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      -(1 / (2 * (2 : ℝ))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 18 else if i = 1 ∧ j = 1 then 2 else 4
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧ N ^ 2 = 0 ∧ nilpSylvesterOp N ^ 3 = 0 ∧
      A₂ * X + X * A₂ᵀ = -1 ∧
      X = (2 : ℝ) • ∑ k ∈ Finset.range 3, (((2 : ℝ) • nilpSylvesterOp N) ^ k) 1 ∧
      (open scoped _root_.Matrix.Norms.L2Operator in
        ‖X‖ ≤ (2 : ℝ) * ∑ k ∈ Finset.range 3, (2 * (2 : ℝ) * ‖N‖) ^ k) := by
  intro N A₂ X
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, pow_two, _root_.Matrix.mul_apply]
  have hX : A₂ * X + X * A₂ᵀ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₂, N, X, _root_.Matrix.mul_apply, _root_.Matrix.one_apply, Function.swap] <;> norm_num
  refine ⟨hnt, hN2, pow_nilpSylvesterOp_eq_zero (m := 2) hN2, hX, ?_, ?_⟩
  · simpa using eq_neumann_of_sylvesterAdd_neg_inv_two_mul_add (n := 2) (m := 2)
      Nat.zero_lt_two hN2 hX
  · open scoped _root_.Matrix.Norms.L2Operator in
    simpa using l2_opNorm_le_sum_of_sylvesterAdd_neg_inv_two_mul_add (n := 2) (m := 2)
      Nat.zero_lt_two hN2 hX

private theorem sylvesterDiff_fin_two_deriv_witness :
    let N : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := 1 - N
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -(5 / 4 : ℝ) else -(1 / 2 : ℝ)
    (-L₀).IsHurwitzStable ∧ IsUnit (sylvesterAddLinearMap L₀ L₀) ∧
      HasDerivAt (fun γ : ℝ ↦ sylvesterAddSolve (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N)
        (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N) (1 : Matrix (Fin 2) (Fin 2) ℝ)) D 1 := by
  intro N L₀ D
  have hL₀_hurwitz : (-L₀).IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
    have h0 : (-1 : ℂ) * v 0 + v 1 = z * v 0 := by
      simpa [L₀, N, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmv 0
    have h1 : (-1 : ℂ) * v 1 = z * v 1 := by
      simpa [L₀, N, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmv 1
    rcases mul_eq_zero.mp (by linear_combination -h1 : (z + 1) * v 1 = 0) with hz | hv1
    · rw [eq_neg_of_add_eq_zero_left hz]; norm_num
    · rcases mul_eq_zero.mp (by linear_combination -h0 + hv1 : (z + 1) * v 0 = 0) with hz | hv0
      · rw [eq_neg_of_add_eq_zero_left hz]; norm_num
      · exact False.elim (hv (by ext i; fin_cases i <;> assumption))
  have hL₀_unit : IsUnit (sylvesterAddLinearMap L₀ L₀) :=
    IsHurwitzStable.isUnit_sylvesterAddLinearMap_neg hL₀_hurwitz
  have hL : HasDerivAt (fun γ : ℝ ↦ γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N) 1 1 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      simpa using ((hasDerivAt_id (1 : ℝ)).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).sub_const
        (N i j)
  have hC : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (1 : ℝ) :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_const (1 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  let W : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (3 / 4 : ℝ) else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  have hW : sylvesterAddSolve L₀ L₀ 1 = W := sylvesterAddSolve_eq_of_eq_of_isUnit hL₀_unit (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L₀, N, W, _root_.Matrix.mul_apply, _root_.Matrix.one_apply, Function.swap] <;> norm_num)
  have hL₀_eq : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N = L₀ := by simp [L₀]
  have hd_val : sylvesterAddSolve L₀ L₀ (0 - (1 * W + W * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) = D :=
    sylvesterAddSolve_eq_of_eq_of_isUnit hL₀_unit (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L₀, N, W, D, _root_.Matrix.mul_apply, _root_.Matrix.one_apply, Function.swap] <;>
        norm_num)
  refine ⟨hL₀_hurwitz, hL₀_unit, ?_⟩
  have hd := hasDerivAt_sylvesterAddSolve_comp hL hL hC (hL₀_eq ▸ hL₀_unit)
  rwa [hL₀_eq, hW, hd_val] at hd

end Witnesses

end PaperLib.Matrix
