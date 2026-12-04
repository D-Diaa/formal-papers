/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Damped Least-Squares Subproblems and Subspace-Galerkin Bounds

Hilbert-space theory of Levenberg--Marquardt and regularized Gauss--Newton local subproblems,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Damped Gram operator, quadratic objective, least-squares model, and Galerkin stationarity**:
   damped Gram operator `PaperLib.Optimization.dampedGram` ($J^* J + \gamma I_X$), damped quadratic
   subproblem objective `PaperLib.Optimization.dampedQuadObj`, damped linear least-squares model
   `PaperLib.Optimization.dampedLSModel`, and subspace-Galerkin stationarity predicate
   `PaperLib.Optimization.IsSubspaceGalerkinStationary`.
2. **Symmetry, quadratic decomposition, coercivity, and Lax--Milgram invertibility**:
   self-adjointness and diagonal quadratic identity for `PaperLib.Optimization.dampedGram`, exact
   constant-plus-quadratic decomposition of `PaperLib.Optimization.dampedLSModel`,
   $\gamma$-coercivity and operator-norm bounds, and the topological linear isomorphism
   `PaperLib.Optimization.dampedGramEquiv` with inverse norm bound $\gamma^{-1}$.
3. **Cauchy step and fraction-of-Cauchy decrease**: explicit one-dimensional minimizer
   `PaperLib.Optimization.lmCauchyStep` over $\mathrm{span}_{\mathbb{R}}\{g\}$, step-norm and
   scaled-residual bounds, exact objective reduction formula, and the Cauchy sufficient-decrease
   inequality.
4. **Subspace-Galerkin existence, uniqueness, step-norm, scaled-residual, and decrease bounds**:
   exact quadratic expansion around arbitrary subspace-Galerkin stationary points without subspace
   completeness, existence and unique global minimization via `PaperLib.Optimization.galerkinSol` on
   complete subspaces (plus $V = \top$), universal step-norm and energy identities on arbitrary
   subspaces, and scaled-residual and Cauchy-decrease bounds when $g \in V$ (plus least-squares
   model corollaries when $J^* r \in V$).
5. **Sharpness counterexamples and `[Nontrivial]` separation witnesses**: concrete counterexamples
   showing that fraction-of-Cauchy decrease alone fails both the step-norm and scaled-residual
   bounds (`PaperLib.Optimization.exists_cauchyDecrease_not_step_or_residual_bound`), that omitting
   $g \in V$ invalidates the scaled-residual and Cauchy-decrease bounds even for the exact
   subspace-Galerkin minimizer
   (`PaperLib.Optimization.exists_galerkin_grad_not_mem_fails_residual_bound`),
   and positive/negative separation for `PaperLib.Optimization.IsSubspaceGalerkinStationary`
   (`PaperLib.Optimization.exists_isSubspaceGalerkinStationary_separation`).

## Main definitions

- `PaperLib.Optimization.dampedQuadObj`: damped quadratic objective
  `⟪g, d⟫_ℝ + (1 / 2) * ⟪(H + γ • id) d, d⟫_ℝ`.
- `PaperLib.Optimization.IsSubspaceGalerkinStationary`: subspace-Galerkin stationarity predicate on
  a linear subspace `V : Submodule ℝ X`.
- `PaperLib.Optimization.dampedLSModel`: damped linear least-squares model
  `(1 / 2) * ‖r + J d‖ ^ 2 + (γ / 2) * ‖d‖ ^ 2`.
- `PaperLib.Optimization.lmCauchyStep`: explicit Cauchy step along `-g`.
- `PaperLib.Optimization.dampedGram`: damped Gram operator `J^* J + γ I_X`.
- `PaperLib.Optimization.dampedGramEquiv`: topological linear isomorphism `X ≃L[ℝ] X` induced by
  `dampedGram J γ` for `0 < γ`.
- `PaperLib.Optimization.galerkinSol`: unique subspace-Galerkin stationary point on a complete
  subspace `V`.

## Main results

- `PaperLib.Optimization.dampedLSModel_eq_add_dampedQuadObj`,
  `PaperLib.Optimization.dampedLSModel_zero_sub`: exact constant-plus-quadratic decomposition and
  model reduction identity for `dampedLSModel`.
- `PaperLib.Optimization.isSymmetric_dampedGram`, `PaperLib.Optimization.adjoint_dampedGram`,
  `PaperLib.Optimization.mul_norm_sq_le_inner_dampedGram`,
  `PaperLib.Optimization.norm_dampedGram_le`, `PaperLib.Optimization.norm_dampedGramEquiv_symm_le`:
  self-adjointness, $\gamma$-coercivity, and inverse operator-norm bound $\gamma^{-1}$.
- `PaperLib.Optimization.isSubspaceGalerkinStationary_lmCauchyStep`,
  `PaperLib.Optimization.norm_lmCauchyStep_le`,
  `PaperLib.Optimization.norm_smul_lmCauchyStep_add_le`,
  `PaperLib.Optimization.cauchy_decrease_lmCauchyStep`: optimality and decrease bounds for the
  Cauchy step.
- `PaperLib.Optimization.dampedQuadObj_sub_of_isSubspaceGalerkinStationary`,
  `PaperLib.Optimization.existsUnique_isSubspaceGalerkinStationary`,
  `PaperLib.Optimization.norm_le_div_of_isSubspaceGalerkinStationary`,
  `PaperLib.Optimization.norm_smul_add_le_div_of_isSubspaceGalerkinStationary`,
  `PaperLib.Optimization.cauchy_decrease_of_isSubspaceGalerkinStationary`,
  `PaperLib.Optimization.dampedLSModel_galerkin_bounds`: subspace-Galerkin uniqueness, existence,
  step-norm, scaled-residual, and Cauchy-decrease bounds.
- `PaperLib.Optimization.exists_cauchyDecrease_not_step_or_residual_bound`,
  `PaperLib.Optimization.exists_galerkin_grad_not_mem_fails_residual_bound`,
  `PaperLib.Optimization.exists_isSubspaceGalerkinStationary_separation`: sharpness
  counterexamples and separation witnesses.

## References

- K. Levenberg, *A method for the solution of certain non-linear problems in least squares*,
  Quarterly of Applied Mathematics **2** (1944), 164–168, doi:10.1090/qam/10666.
- D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear parameters*,
  Journal of the Society for Industrial and Applied Mathematics **11** (1963), 431–441,
  doi:10.1137/0111030.
- J. J. Moré and D. C. Sorensen, *Computing a trust region step*, SIAM Journal on Scientific and
  Statistical Computing **4** (1983), 553–572, doi:10.1137/0904038.
- J. M. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, 1999, doi:10.1007/b98874.
- A. R. Conn, N. I. M. Gould, and P. L. Toint, *Trust Region Methods*, Society for Industrial and
  Applied Mathematics, 2000, doi:10.1137/1.9780898719857.

## Tags

trust region, Levenberg-Marquardt, damped least squares, Galerkin, Cauchy step
-/

public section

namespace PaperLib.Optimization

open scoped InnerProductSpace

/-! ### Damped quadratic objective, Galerkin stationarity, least-squares model, and Cauchy step -/

section QuadObjAndGalerkin

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Damped quadratic subproblem objective
`q_{H, γ, g}(d) = ⟪g, d⟫_ℝ + (1 / 2) * ⟪(H + γ • I_X) d, d⟫_ℝ` on a real inner product space `X`. -/
@[expose] noncomputable def dampedQuadObj (H : X →L[ℝ] X) (γ : ℝ) (g d : X) : ℝ :=
  ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪(H + γ • ContinuousLinearMap.id ℝ X) d, d⟫_ℝ

theorem dampedQuadObj_def (H : X →L[ℝ] X) (γ : ℝ) (g d : X) :
    dampedQuadObj H γ g d =
      ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪(H + γ • ContinuousLinearMap.id ℝ X) d, d⟫_ℝ := rfl

@[simp, grind =] theorem dampedQuadObj_zero (H : X →L[ℝ] X) (γ : ℝ) (g : X) :
    dampedQuadObj H γ g 0 = 0 := by simp [dampedQuadObj_def]

/-- An element `d ∈ X` is a subspace-Galerkin stationary point of `dampedQuadObj H γ g` over a
linear subspace `V : Submodule ℝ X` if `d ∈ V` and `(H + γ • I_X) d + g` is orthogonal to `V`. -/
@[expose] def IsSubspaceGalerkinStationary (H : X →L[ℝ] X) (γ : ℝ) (g : X) (V : Submodule ℝ X)
    (d : X) : Prop :=
  d ∈ V ∧ ∀ v ∈ V, ⟪(H + γ • ContinuousLinearMap.id ℝ X) d + g, v⟫_ℝ = 0

theorem isSubspaceGalerkinStationary_def (H : X →L[ℝ] X) (γ : ℝ) (g : X)
    (V : Submodule ℝ X) (d : X) :
    IsSubspaceGalerkinStationary H γ g V d ↔
      d ∈ V ∧ ∀ v ∈ V, ⟪(H + γ • ContinuousLinearMap.id ℝ X) d + g, v⟫_ℝ = 0 := Iff.rfl

/-- Characterization of `IsSubspaceGalerkinStationary` by subspace membership and Galerkin
orthogonality. -/
theorem isSubspaceGalerkinStationary_iff {H : X →L[ℝ] X} {γ : ℝ} {g : X}
    {V : Submodule ℝ X} {d : X} :
    IsSubspaceGalerkinStationary H γ g V d ↔
      d ∈ V ∧ ∀ v ∈ V, ⟪(H + γ • ContinuousLinearMap.id ℝ X) d + g, v⟫_ℝ = 0 := Iff.rfl

/-- Subspace membership projection from `IsSubspaceGalerkinStationary`. -/
theorem IsSubspaceGalerkinStationary.mem {H : X →L[ℝ] X} {γ : ℝ} {g : X}
    {V : Submodule ℝ X} {d : X} (hd : IsSubspaceGalerkinStationary H γ g V d) : d ∈ V := hd.1

/-- Residual Galerkin orthogonality projection from `IsSubspaceGalerkinStationary`. -/
theorem IsSubspaceGalerkinStationary.orth {H : X →L[ℝ] X} {γ : ℝ} {g : X}
    {V : Submodule ℝ X} {d v : X} (hd : IsSubspaceGalerkinStationary H γ g V d) (hv : v ∈ V) :
    ⟪(H + γ • ContinuousLinearMap.id ℝ X) d + g, v⟫_ℝ = 0 := hd.2 v hv

/-- Over the trivial subspace `⊥`, subspace-Galerkin stationarity holds if and only if `d = 0`. -/
theorem isSubspaceGalerkinStationary_bot_iff (H : X →L[ℝ] X) (γ : ℝ) (g d : X) :
    IsSubspaceGalerkinStationary H γ g ⊥ d ↔ d = 0 := by simp [isSubspaceGalerkinStationary_iff]

/-- At zero linear term `g = 0`, the zero step `d = 0` is Galerkin stationary on any subspace. -/
theorem isSubspaceGalerkinStationary_zero_grad (H : X →L[ℝ] X) (γ : ℝ) (V : Submodule ℝ X) :
    IsSubspaceGalerkinStationary H γ 0 V 0 := ⟨V.zero_mem, fun _ _ ↦ by simp⟩

end QuadObjAndGalerkin

section LSModelAndCauchyGeom

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Damped linear least-squares model
`m_{J, r, γ}(d) = (1 / 2) * ‖r + J d‖ ^ 2 + (γ / 2) * ‖d‖ ^ 2`. -/
@[expose] noncomputable def dampedLSModel (J : X →L[ℝ] Y) (r : Y) (γ : ℝ) (d : X) : ℝ :=
  (1 / 2 : ℝ) * ‖r + J d‖ ^ 2 + (γ / 2) * ‖d‖ ^ 2

theorem dampedLSModel_def (J : X →L[ℝ] Y) (r : Y) (γ : ℝ) (d : X) :
    dampedLSModel J r γ d = (1 / 2 : ℝ) * ‖r + J d‖ ^ 2 + (γ / 2) * ‖d‖ ^ 2 := rfl

@[simp, grind =] theorem dampedLSModel_zero (J : X →L[ℝ] Y) (r : Y) (γ : ℝ) :
    dampedLSModel J r γ 0 = (1 / 2 : ℝ) * ‖r‖ ^ 2 := by simp [dampedLSModel_def]

/-- Levenberg--Marquardt Cauchy step along the negative gradient direction `-g`, equal to `0` when
`g = 0` and `-(‖g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) • g` when `g ≠ 0`. -/
@[expose] noncomputable def lmCauchyStep (J : X →L[ℝ] Y) (γ : ℝ) (g : X) : X := by
  classical
  exact if g = 0 then 0 else -(‖g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) • g

theorem lmCauchyStep_def (J : X →L[ℝ] Y) (γ : ℝ) (g : X) :
    lmCauchyStep J γ g = by
      classical
      exact if g = 0 then 0 else -(‖g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) • g := rfl

@[simp, grind =] theorem lmCauchyStep_zero (J : X →L[ℝ] Y) (γ : ℝ) : lmCauchyStep J γ 0 = 0 := by
  simp [lmCauchyStep_def]

/-- Explicit nonzero formula for `lmCauchyStep J γ g` when `g ≠ 0`. -/
theorem lmCauchyStep_of_ne_zero (J : X →L[ℝ] Y) (γ : ℝ) {g : X} (hg : g ≠ 0) :
    lmCauchyStep J γ g = -(‖g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) • g := by
  simp [lmCauchyStep_def, hg]

/-- The Cauchy step `lmCauchyStep J γ g` lies in the one-dimensional span `ℝ ∙ g`. -/
theorem lmCauchyStep_mem_span (J : X →L[ℝ] Y) (γ : ℝ) (g : X) : lmCauchyStep J γ g ∈ ℝ ∙ g := by
  by_cases hg : g = 0
  · subst hg; simp
  · rw [lmCauchyStep_of_ne_zero J γ hg]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)

private lemma norm_apply_sq_le_opNorm_sq_mul (J : X →L[ℝ] Y) (u : X) :
    ‖J u‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖u‖ ^ 2 := by
  calc ‖J u‖ ^ 2 ≤ (‖J‖ * ‖u‖) ^ 2 := by gcongr; exact J.le_opNorm u
    _ = ‖J‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2

private lemma cauchyDenom_pos {J : X →L[ℝ] Y} {γ : ℝ} (hγ : 0 < γ) {g : X} (hg : g ≠ 0) :
    0 < ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hg)))

/-- Step-norm bound `‖lmCauchyStep J γ g‖ ≤ ‖g‖ / γ` for `0 < γ`. -/
theorem norm_lmCauchyStep_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X) :
    ‖lmCauchyStep J γ g‖ ≤ ‖g‖ / γ := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hγg : γ * ‖g‖ ^ 2 ≤ ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    rw [lmCauchyStep_of_ne_zero J γ hg, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc ‖g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2) * ‖g‖
        ≤ ‖g‖ ^ 2 / (γ * ‖g‖ ^ 2) * ‖g‖ := by gcongr
      _ = ‖g‖ / γ := by field_simp [hγ.ne', hg_pos.ne']

/-- Scaled-residual bound `‖γ • lmCauchyStep J γ g + g‖ ≤ ‖J‖ ^ 2 * ‖g‖ / γ` for `0 < γ`. -/
theorem norm_smul_lmCauchyStep_add_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X) :
    ‖γ • lmCauchyStep J γ g + g‖ ≤ ‖J‖ ^ 2 * ‖g‖ / γ := by
  by_cases hg : g = 0
  · subst hg; simp
  · set D : ℝ := ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2
    have hD : 0 < D := cauchyDenom_pos hγ hg
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hcoeff : γ * -(‖g‖ ^ 2 / D) + 1 = ‖J g‖ ^ 2 / D := by
      change γ * -(‖g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) + 1 =
        ‖J g‖ ^ 2 / (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)
      field_simp [hD.ne']
      ring
    have hcomb : γ • lmCauchyStep J γ g + g = (‖J g‖ ^ 2 / D) • g := by
      calc γ • lmCauchyStep J γ g + g
          = γ • (-(‖g‖ ^ 2 / D) • g) + (1 : ℝ) • g := by
            rw [lmCauchyStep_of_ne_zero J γ hg, one_smul]
        _ = (γ * -(‖g‖ ^ 2 / D) + 1) • g := by rw [smul_smul, add_smul]
        _ = (‖J g‖ ^ 2 / D) • g := by rw [hcoeff]
    rw [hcomb, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hJg : ‖J g‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖g‖ ^ 2 := norm_apply_sq_le_opNorm_sq_mul J g
    have hγg : γ * ‖g‖ ^ 2 ≤ D := le_add_of_nonneg_left (sq_nonneg _)
    calc ‖J g‖ ^ 2 / D * ‖g‖
        ≤ (‖J‖ ^ 2 * ‖g‖ ^ 2) / (γ * ‖g‖ ^ 2) * ‖g‖ := by gcongr
      _ = ‖J‖ ^ 2 * ‖g‖ / γ := by field_simp [hγ.ne', hg_pos.ne']

end LSModelAndCauchyGeom

/-! ### Damped Gram operator, symmetry, coercivity, and Lax--Milgram invertibility -/

section DampedGramAndHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Damped Gram operator `G_γ(J) = J^* J + γ I_X : X →L[ℝ] X` on a real Hilbert space `X`. -/
@[expose] noncomputable def dampedGram (J : X →L[ℝ] Y) (γ : ℝ) : X →L[ℝ] X :=
  J.adjoint.comp J + γ • ContinuousLinearMap.id ℝ X

theorem dampedGram_def (J : X →L[ℝ] Y) (γ : ℝ) :
    dampedGram J γ = J.adjoint.comp J + γ • ContinuousLinearMap.id ℝ X := rfl

@[simp, grind =] theorem dampedGram_apply (J : X →L[ℝ] Y) (γ : ℝ) (d : X) :
    dampedGram J γ d = J.adjoint (J d) + γ • d := rfl

@[simp, grind =] theorem dampedGram_zero_right (J : X →L[ℝ] Y) :
    dampedGram J 0 = J.adjoint.comp J := by simp [dampedGram_def]

@[simp, grind =] theorem dampedGram_zero_left (γ : ℝ) :
    dampedGram (0 : X →L[ℝ] Y) γ = γ • ContinuousLinearMap.id ℝ X := by simp [dampedGram_def]

/-- Expression of `dampedQuadObj (J.adjoint.comp J) γ g d` in terms of `dampedGram J γ`. -/
theorem dampedQuadObj_adjoint_comp (J : X →L[ℝ] Y) (γ : ℝ) (g d : X) :
    dampedQuadObj (J.adjoint.comp J) γ g d =
      ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪dampedGram J γ d, d⟫_ℝ := rfl

/-- Bilinear inner-product expansion `⟪dampedGram J γ u, v⟫_ℝ = ⟪J u, J v⟫_ℝ + γ * ⟪u, v⟫_ℝ`. -/
theorem inner_dampedGram (J : X →L[ℝ] Y) (γ : ℝ) (u v : X) :
    ⟪dampedGram J γ u, v⟫_ℝ = ⟪J u, J v⟫_ℝ + γ * ⟪u, v⟫_ℝ := by
  rw [dampedGram_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_left]

/-- The damped Gram operator `dampedGram J γ` is symmetric on `X`. -/
theorem isSymmetric_dampedGram (J : X →L[ℝ] Y) (γ : ℝ) :
    (dampedGram J γ : X →ₗ[ℝ] X).IsSymmetric := by
  intro u v
  change ⟪dampedGram J γ u, v⟫_ℝ = ⟪u, dampedGram J γ v⟫_ℝ
  rw [inner_dampedGram, dampedGram_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]

/-- Self-adjointness identity `⟪dampedGram J γ u, v⟫_ℝ = ⟪u, dampedGram J γ v⟫_ℝ`. -/
theorem inner_dampedGram_left (J : X →L[ℝ] Y) (γ : ℝ) (u v : X) :
    ⟪dampedGram J γ u, v⟫_ℝ = ⟪u, dampedGram J γ v⟫_ℝ :=
  isSymmetric_dampedGram J γ u v

/-- The Hilbert adjoint of `dampedGram J γ` equals `dampedGram J γ`. -/
@[simp, grind =] theorem adjoint_dampedGram (J : X →L[ℝ] Y) (γ : ℝ) :
    (dampedGram J γ).adjoint = dampedGram J γ := (isSymmetric_dampedGram J γ).clm_adjoint_eq

/-- Diagonal quadratic form identity `⟪dampedGram J γ d, d⟫_ℝ = ‖J d‖ ^ 2 + γ * ‖d‖ ^ 2`. -/
theorem inner_dampedGram_self (J : X →L[ℝ] Y) (γ : ℝ) (d : X) :
    ⟪dampedGram J γ d, d⟫_ℝ = ‖J d‖ ^ 2 + γ * ‖d‖ ^ 2 := by
  rw [inner_dampedGram, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Norm-square expansion of `dampedQuadObj (J.adjoint.comp J) γ g d`. -/
theorem dampedQuadObj_adjoint_comp_eq (J : X →L[ℝ] Y) (γ : ℝ) (g d : X) :
    dampedQuadObj (J.adjoint.comp J) γ g d =
      ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * (‖J d‖ ^ 2 + γ * ‖d‖ ^ 2) := by
  rw [dampedQuadObj_adjoint_comp, inner_dampedGram_self]

/-- Exact constant-plus-quadratic decomposition of the damped linear least-squares model:
`dampedLSModel J r γ d = (1 / 2) * ‖r‖ ^ 2 + dampedQuadObj (J.adjoint.comp J) γ (J.adjoint r) d`. -/
theorem dampedLSModel_eq_add_dampedQuadObj (J : X →L[ℝ] Y) (r : Y) (γ : ℝ) (d : X) :
    dampedLSModel J r γ d =
      (1 / 2 : ℝ) * ‖r‖ ^ 2 + dampedQuadObj (J.adjoint.comp J) γ (J.adjoint r) d := by
  rw [dampedLSModel_def, dampedQuadObj_adjoint_comp_eq, norm_add_sq_real,
    ContinuousLinearMap.adjoint_inner_left]; ring

/-- Model reduction identity
`dampedLSModel J r γ 0 - dampedLSModel J r γ d =
-dampedQuadObj (J.adjoint.comp J) γ (J.adjoint r) d`. -/
theorem dampedLSModel_zero_sub (J : X →L[ℝ] Y) (r : Y) (γ : ℝ) (d : X) :
    dampedLSModel J r γ 0 - dampedLSModel J r γ d =
      -dampedQuadObj (J.adjoint.comp J) γ (J.adjoint r) d := by
  rw [dampedLSModel_zero, dampedLSModel_eq_add_dampedQuadObj]; ring

/-- Lower quadratic bound `γ * ‖u‖ ^ 2 ≤ ⟪dampedGram J γ u, u⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_dampedGram (J : X →L[ℝ] Y) (γ : ℝ) (u : X) :
    γ * ‖u‖ ^ 2 ≤ ⟪dampedGram J γ u, u⟫_ℝ := by
  rw [inner_dampedGram_self]; linarith [sq_nonneg ‖J u‖]

/-- Upper quadratic bound `⟪dampedGram J γ u, u⟫_ℝ ≤ (‖J‖ ^ 2 + γ) * ‖u‖ ^ 2`. -/
theorem inner_dampedGram_le_add_sq_mul_norm_sq (J : X →L[ℝ] Y) (γ : ℝ) (u : X) :
    ⟪dampedGram J γ u, u⟫_ℝ ≤ (‖J‖ ^ 2 + γ) * ‖u‖ ^ 2 := by
  rw [inner_dampedGram_self]; linarith [norm_apply_sq_le_opNorm_sq_mul J u]

private lemma norm_adjoint_apply_le (J : X →L[ℝ] Y) (u : X) :
    ‖J.adjoint (J u)‖ ≤ ‖J‖ ^ 2 * ‖u‖ := by
  calc ‖J.adjoint (J u)‖
      ≤ ‖J.adjoint‖ * ‖J u‖ := J.adjoint.le_opNorm (J u)
    _ ≤ ‖J‖ * (‖J‖ * ‖u‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map]; gcongr; exact J.le_opNorm u
    _ = ‖J‖ ^ 2 * ‖u‖ := by ring

/-- Operator-norm bound `‖dampedGram J γ‖ ≤ ‖J‖ ^ 2 + γ` for `0 ≤ γ`. -/
theorem norm_dampedGram_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖dampedGram J γ‖ ≤ ‖J‖ ^ 2 + γ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  calc ‖dampedGram J γ u‖
      = ‖J.adjoint (J u) + γ • u‖ := rfl
    _ ≤ ‖J.adjoint (J u)‖ + ‖γ • u‖ := norm_add_le _ _
    _ ≤ ‖J‖ ^ 2 * ‖u‖ + γ * ‖u‖ := by
        gcongr
        · exact norm_adjoint_apply_le J u
        · rw [norm_smul, Real.norm_of_nonneg hγ]
    _ = (‖J‖ ^ 2 + γ) * ‖u‖ := by ring

/-- Lower norm bound `γ * ‖u‖ ≤ ‖dampedGram J γ u‖` via Cauchy--Schwarz. -/
theorem mul_norm_le_norm_dampedGram (J : X →L[ℝ] Y) (γ : ℝ) (u : X) :
    γ * ‖u‖ ≤ ‖dampedGram J γ u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hcs : γ * ‖u‖ ^ 2 ≤ ‖dampedGram J γ u‖ * ‖u‖ :=
      (mul_norm_sq_le_inner_dampedGram J γ u).trans (real_inner_le_norm _ _)
    nlinarith

private lemma continuousLinearMapOfBilin_dampedGram (J : X →L[ℝ] Y) (γ : ℝ) :
    InnerProductSpace.continuousLinearMapOfBilin ((innerSL ℝ (E := X)).comp (dampedGram J γ)) =
      dampedGram J γ := by
  ext u
  exact (InnerProductSpace.unique_continuousLinearMapOfBilin
    ((innerSL ℝ (E := X)).comp (dampedGram J γ)) fun _ ↦ rfl).symm

private lemma isCoercive_dampedGramBilin (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) :
    IsCoercive ((innerSL ℝ (E := X)).comp (dampedGram J γ)) :=
  ⟨γ, hγ, fun u ↦ by
    change γ * ‖u‖ * ‖u‖ ≤ ⟪dampedGram J γ u, u⟫_ℝ
    rw [mul_assoc, ← sq]
    exact mul_norm_sq_le_inner_dampedGram J γ u⟩

/-- For `0 < γ`, the kernel of `dampedGram J γ` is trivial. -/
theorem ker_dampedGram_eq_bot (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) :
    (dampedGram J γ).ker = ⊥ := by
  rw [← continuousLinearMapOfBilin_dampedGram J γ]
  exact (isCoercive_dampedGramBilin J hγ).ker_eq_bot

/-- For `0 < γ`, `dampedGram J γ` is surjective (`range = ⊤`) by the Lax--Milgram theorem. -/
theorem range_dampedGram_eq_top (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) :
    (dampedGram J γ).range = ⊤ := by
  rw [← continuousLinearMapOfBilin_dampedGram J γ]
  exact (isCoercive_dampedGramBilin J hγ).range_eq_top

/-- Topological linear isomorphism `X ≃L[ℝ] X` induced by the coercive operator `dampedGram J γ`
for `0 < γ` via the Lax--Milgram theorem. -/
@[expose] noncomputable def dampedGramEquiv (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective (dampedGram J γ)
    (ker_dampedGram_eq_bot J hγ) (range_dampedGram_eq_top J hγ)

theorem dampedGramEquiv_def (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) :
    dampedGramEquiv J hγ =
      ContinuousLinearEquiv.ofBijective (dampedGram J γ)
        (ker_dampedGram_eq_bot J hγ) (range_dampedGram_eq_top J hγ) := rfl

/-- The underlying continuous linear map of `dampedGramEquiv J hγ` is `dampedGram J γ`. -/
theorem dampedGramEquiv_toContinuousLinearMap (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) :
    (dampedGramEquiv J hγ).toContinuousLinearMap = dampedGram J γ := by ext u; rfl

@[simp, grind =] theorem dampedGramEquiv_apply (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (u : X) :
    dampedGramEquiv J hγ u = dampedGram J γ u := rfl

/-- Applying `dampedGram J γ` to `(dampedGramEquiv J hγ).symm w` recovers `w`. -/
theorem dampedGram_dampedGramEquiv_symm (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (w : X) :
    dampedGram J γ ((dampedGramEquiv J hγ).symm w) = w :=
  (dampedGramEquiv J hγ).apply_symm_apply w

/-- Applying `(dampedGramEquiv J hγ).symm` to `dampedGram J γ u` recovers `u`. -/
theorem dampedGramEquiv_symm_dampedGram (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (u : X) :
    (dampedGramEquiv J hγ).symm (dampedGram J γ u) = u :=
  (dampedGramEquiv J hγ).symm_apply_apply u

/-- Pointwise inverse bound `‖(dampedGramEquiv J hγ).symm w‖ ≤ γ⁻¹ * ‖w‖` for `0 < γ`. -/
theorem norm_dampedGramEquiv_symm_apply_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (w : X) :
    ‖(dampedGramEquiv J hγ).symm w‖ ≤ γ⁻¹ * ‖w‖ := by
  set u := (dampedGramEquiv J hγ).symm w
  have hle : γ * ‖u‖ ≤ ‖w‖ := by
    have h := mul_norm_le_norm_dampedGram J γ u
    rwa [dampedGram_dampedGramEquiv_symm J hγ w] at h
  calc ‖u‖ = γ⁻¹ * (γ * ‖u‖) := by field_simp [hγ.ne']
    _ ≤ γ⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγ.le)

/-- Operator-norm bound `‖(dampedGramEquiv J hγ).symm‖ ≤ γ⁻¹` for `0 < γ`. -/
theorem norm_dampedGramEquiv_symm_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) :
    ‖(dampedGramEquiv J hγ).symm.toContinuousLinearMap‖ ≤ γ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le)
    (norm_dampedGramEquiv_symm_apply_le J hγ)

/-! ### Subspace-Galerkin quadratic expansion, Cauchy optimality, and Galerkin bounds -/

/-- Exact quadratic expansion around any subspace-Galerkin stationary point `d` on `V` (without
requiring `V` to be closed or complete): for every `v ∈ V`,
`dampedQuadObj (J.adjoint.comp J) γ g v - dampedQuadObj (J.adjoint.comp J) γ g d =
(1 / 2) * ⟪dampedGram J γ (v - d), v - d⟫_ℝ`. -/
theorem dampedQuadObj_sub_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ} {g : X}
    {V : Submodule ℝ X} {d v : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hv : v ∈ V) :
    dampedQuadObj (J.adjoint.comp J) γ g v - dampedQuadObj (J.adjoint.comp J) γ g d =
      (1 / 2 : ℝ) * ⟪dampedGram J γ (v - d), v - d⟫_ℝ := by
  set u : X := v - d
  have hu : u ∈ V := V.sub_mem hv hd.mem
  have hv_eq : v = d + u := (add_sub_cancel d v).symm
  have horth : ⟪dampedGram J γ d + g, u⟫_ℝ = 0 := hd.orth hu
  have horth' : ⟪dampedGram J γ d, u⟫_ℝ + ⟪g, u⟫_ℝ = 0 := by rwa [inner_add_left] at horth
  have hsymm : ⟪dampedGram J γ u, d⟫_ℝ = ⟪dampedGram J γ d, u⟫_ℝ := by
    rw [inner_dampedGram_left, real_inner_comm]
  rw [hv_eq, dampedQuadObj_adjoint_comp, dampedQuadObj_adjoint_comp, map_add,
    inner_add_right, inner_add_left, inner_add_right, inner_add_right, hsymm]
  linarith

/-- Coercive quadratic growth `(γ / 2) * ‖v - d‖ ^ 2 ≤ q(v) - q(d)` around any subspace-Galerkin
stationary point `d` on `V` for `v ∈ V`. -/
theorem div_two_mul_norm_sub_sq_le_dampedQuadObj_sub {J : X →L[ℝ] Y} {γ : ℝ} {g : X}
    {V : Submodule ℝ X} {d v : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hv : v ∈ V) :
    (γ / 2) * ‖v - d‖ ^ 2 ≤
      dampedQuadObj (J.adjoint.comp J) γ g v - dampedQuadObj (J.adjoint.comp J) γ g d := by
  rw [dampedQuadObj_sub_of_isSubspaceGalerkinStationary hd hv]
  linarith [mul_norm_sq_le_inner_dampedGram J γ (v - d)]

/-- Global optimality on `V` of any subspace-Galerkin stationary point `d` when `0 ≤ γ`. -/
theorem dampedQuadObj_le_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ} (hγ : 0 ≤ γ)
    {g : X} {V : Submodule ℝ X} {d v : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hv : v ∈ V) :
    dampedQuadObj (J.adjoint.comp J) γ g d ≤ dampedQuadObj (J.adjoint.comp J) γ g v := by
  have hgrowth := div_two_mul_norm_sub_sq_le_dampedQuadObj_sub hd hv
  have hnonneg : 0 ≤ (γ / 2) * ‖v - d‖ ^ 2 := by positivity
  linarith

/-- Strict uniqueness of the subspace minimizer for `0 < γ`: if `v ∈ V` satisfies `q(v) ≤ q(d)` at
a subspace-Galerkin stationary point `d`, then `v = d`. -/
theorem eq_of_isSubspaceGalerkinStationary_of_dampedQuadObj_le {J : X →L[ℝ] Y} {γ : ℝ}
    (hγ : 0 < γ) {g : X} {V : Submodule ℝ X} {d v : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hv : v ∈ V)
    (hle : dampedQuadObj (J.adjoint.comp J) γ g v ≤ dampedQuadObj (J.adjoint.comp J) γ g d) :
    v = d := by
  have hgrowth := div_two_mul_norm_sub_sq_le_dampedQuadObj_sub hd hv
  have hsq_le : ‖v - d‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_zero : ‖v - d‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- Uniqueness of subspace-Galerkin stationary points on an arbitrary subspace `V` when `0 < γ`. -/
theorem eq_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ} (hγ : 0 < γ) {g : X}
    {V : Submodule ℝ X} {d₁ d₂ : X}
    (hd₁ : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d₁)
    (hd₂ : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d₂) :
    d₁ = d₂ :=
  eq_of_isSubspaceGalerkinStationary_of_dampedQuadObj_le hγ hd₂ hd₁.mem
    (dampedQuadObj_le_of_isSubspaceGalerkinStationary hγ.le hd₁ hd₂.mem)

/-- For `0 < γ`, the Cauchy step `lmCauchyStep J γ g` is a subspace-Galerkin stationary point of
`dampedQuadObj (J.adjoint.comp J) γ g` over `ℝ ∙ g`. -/
theorem isSubspaceGalerkinStationary_lmCauchyStep (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X) :
    IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g (ℝ ∙ g) (lmCauchyStep J γ g) := by
  refine ⟨lmCauchyStep_mem_span J γ g, fun v hv ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  by_cases hg : g = 0
  · subst hg; simp
  · set D : ℝ := ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2
    have hD : 0 < D := cauchyDenom_pos hγ hg
    change ⟪dampedGram J γ (lmCauchyStep J γ g) + g, t • g⟫_ℝ = 0
    rw [lmCauchyStep_of_ne_zero J γ hg, map_smul, inner_add_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, inner_dampedGram_self,
      real_inner_self_eq_norm_sq]
    have hD_eq : ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2 = D := rfl
    rw [hD_eq]
    field_simp [hD.ne']
    ring

/-- For `0 < γ`, `lmCauchyStep J γ g` minimizes `dampedQuadObj (J.adjoint.comp J) γ g` over
`ℝ ∙ g`. -/
theorem dampedQuadObj_lmCauchyStep_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    {v : X} (hv : v ∈ ℝ ∙ g) :
    dampedQuadObj (J.adjoint.comp J) γ g (lmCauchyStep J γ g) ≤
      dampedQuadObj (J.adjoint.comp J) γ g v :=
  dampedQuadObj_le_of_isSubspaceGalerkinStationary hγ.le
    (isSubspaceGalerkinStationary_lmCauchyStep J hγ g) hv

/-- For `0 < γ`, `lmCauchyStep J γ g` is the unique minimizer of
`dampedQuadObj (J.adjoint.comp J) γ g` over `ℝ ∙ g`. -/
theorem eq_lmCauchyStep_of_dampedQuadObj_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) {g v : X}
    (hv : v ∈ ℝ ∙ g)
    (hle : dampedQuadObj (J.adjoint.comp J) γ g v ≤
      dampedQuadObj (J.adjoint.comp J) γ g (lmCauchyStep J γ g)) :
    v = lmCauchyStep J γ g :=
  eq_of_isSubspaceGalerkinStationary_of_dampedQuadObj_le hγ
    (isSubspaceGalerkinStationary_lmCauchyStep J hγ g) hv hle

/-- Characterization of subspace-Galerkin stationarity on `ℝ ∙ g` for `0 < γ`. -/
theorem isSubspaceGalerkinStationary_span_singleton_iff (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ)
    (g d : X) :
    IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g (ℝ ∙ g) d ↔ d = lmCauchyStep J γ g :=
  ⟨fun hd ↦ eq_of_isSubspaceGalerkinStationary hγ hd
      (isSubspaceGalerkinStationary_lmCauchyStep J hγ g),
    fun hd ↦ hd ▸ isSubspaceGalerkinStationary_lmCauchyStep J hγ g⟩

/-- Exact nonzero formula for the quadratic objective reduction achieved by `lmCauchyStep J γ g`
when `0 < γ` and `g ≠ 0`. -/
theorem neg_dampedQuadObj_lmCauchyStep_of_ne_zero (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ)
    {g : X} (hg : g ≠ 0) :
    -dampedQuadObj (J.adjoint.comp J) γ g (lmCauchyStep J γ g) =
      ‖g‖ ^ 4 / (2 * (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) := by
  set D : ℝ := ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2
  have hD : 0 < D := cauchyDenom_pos hγ hg
  rw [lmCauchyStep_of_ne_zero J γ hg, dampedQuadObj_adjoint_comp,
    map_smul, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_dampedGram_self, real_inner_self_eq_norm_sq]
  have hD_eq : ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2 = D := rfl
  rw [hD_eq]
  field_simp [hD.ne']
  ring

/-- Exact formula for the quadratic objective reduction achieved by `lmCauchyStep J γ g` when
`0 < γ`. -/
theorem neg_dampedQuadObj_lmCauchyStep (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X) :
    -dampedQuadObj (J.adjoint.comp J) γ g (lmCauchyStep J γ g) = by
      classical
      exact if g = 0 then 0 else ‖g‖ ^ 4 / (2 * (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) := by
  classical
  by_cases hg : g = 0
  · subst hg; simp
  · simp only [hg, ↓reduceIte]
    exact neg_dampedQuadObj_lmCauchyStep_of_ne_zero J hγ hg

/-- Cauchy sufficient-decrease bound
`(1 / 2) * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤ -dampedQuadObj (J.adjoint.comp J) γ g (lmCauchyStep J γ g)`
for `0 < γ`. -/
theorem cauchy_decrease_lmCauchyStep (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X) :
    (1 / 2 : ℝ) * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤
      -dampedQuadObj (J.adjoint.comp J) γ g (lmCauchyStep J γ g) := by
  by_cases hg : g = 0
  · subst hg; simp
  · rw [neg_dampedQuadObj_lmCauchyStep_of_ne_zero J hγ hg]
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hJγ : 0 < ‖J‖ ^ 2 + γ := by positivity
    have hD_le : ‖J g‖ ^ 2 + γ * ‖g‖ ^ 2 ≤ (‖J‖ ^ 2 + γ) * ‖g‖ ^ 2 := by
      linarith [norm_apply_sq_le_opNorm_sq_mul J g]
    calc (1 / 2 : ℝ) * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ))
        = ‖g‖ ^ 4 / (2 * ((‖J‖ ^ 2 + γ) * ‖g‖ ^ 2)) := by field_simp [hJγ.ne', hg_pos.ne']
      _ ≤ ‖g‖ ^ 4 / (2 * (‖J g‖ ^ 2 + γ * ‖g‖ ^ 2)) := by
          have := cauchyDenom_pos (J := J) hγ hg
          gcongr

/-- Explicit subspace-Galerkin solution on a complete subspace `V : Submodule ℝ X` for `0 < γ`,
constructed via the restricted Lax--Milgram isomorphism `dampedGramEquiv (J.comp V.subtypeL) hγ`. -/
@[expose] noncomputable def galerkinSol (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    (V : Submodule ℝ X) [CompleteSpace V] : X :=
  -(V.subtypeL ((dampedGramEquiv (J.comp V.subtypeL) hγ).symm (V.subtypeL.adjoint g)))

theorem galerkinSol_def (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    (V : Submodule ℝ X) [CompleteSpace V] :
    galerkinSol J hγ g V =
      -(V.subtypeL ((dampedGramEquiv (J.comp V.subtypeL) hγ).symm (V.subtypeL.adjoint g))) := rfl

/-- The explicit Galerkin solution `galerkinSol J hγ g V` belongs to `V`. -/
theorem galerkinSol_mem (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    (V : Submodule ℝ X) [CompleteSpace V] :
    galerkinSol J hγ g V ∈ V := by
  rw [galerkinSol_def]
  exact V.neg_mem (SetLike.coe_mem _)

/-- `galerkinSol J hγ g V` is a subspace-Galerkin stationary point on any complete subspace `V`. -/
theorem galerkinSol_spec (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    (V : Submodule ℝ X) [CompleteSpace V] :
    IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V (galerkinSol J hγ g V) := by
  refine ⟨galerkinSol_mem J hγ g V, fun v hv ↦ ?_⟩
  let w : V := (dampedGramEquiv (J.comp V.subtypeL) hγ).symm (V.subtypeL.adjoint g)
  set u : V := -w
  have hu_coe : (u : X) = galerkinSol J hγ g V := by simp [u, w, galerkinSol_def]
  let v' : V := ⟨v, hv⟩
  have hGu : dampedGram (J.comp V.subtypeL) γ u = -(V.subtypeL.adjoint g) := by
    change dampedGram (J.comp V.subtypeL) γ (-w) = -(V.subtypeL.adjoint g)
    rw [map_neg, dampedGram_dampedGramEquiv_symm]
  have hinner_eq :
      ⟪dampedGram (J.comp V.subtypeL) γ u, v'⟫_ℝ = ⟪dampedGram J γ (u : X), v⟫_ℝ := by
    rw [inner_dampedGram, inner_dampedGram]; rfl
  have hinner_rhs : ⟪dampedGram (J.comp V.subtypeL) γ u, v'⟫_ℝ = -⟪g, v⟫_ℝ := by
    rw [hGu, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; rfl
  change ⟪dampedGram J γ (galerkinSol J hγ g V) + g, v⟫_ℝ = 0
  rw [← hu_coe, inner_add_left, ← hinner_eq, hinner_rhs, neg_add_cancel]

/-- On a complete subspace `V` with `0 < γ`, `d` is subspace-Galerkin stationary if and only if
`d = galerkinSol J hγ g V`. -/
theorem isSubspaceGalerkinStationary_iff_eq_galerkinSol (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ)
    (g : X) (V : Submodule ℝ X) [CompleteSpace V] (d : X) :
    IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d ↔ d = galerkinSol J hγ g V :=
  ⟨fun hd ↦ eq_of_isSubspaceGalerkinStationary hγ hd (galerkinSol_spec J hγ g V),
    fun hd ↦ hd ▸ galerkinSol_spec J hγ g V⟩

/-- Existence and uniqueness of a subspace-Galerkin stationary point on any complete subspace `V`
when `0 < γ`. -/
theorem existsUnique_isSubspaceGalerkinStationary (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ)
    (g : X) (V : Submodule ℝ X) [CompleteSpace V] :
    ∃! d, IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d :=
  ⟨galerkinSol J hγ g V, galerkinSol_spec J hγ g V,
    fun _ hd ↦ eq_of_isSubspaceGalerkinStationary hγ hd (galerkinSol_spec J hγ g V)⟩

/-- `galerkinSol J hγ g V` globally minimizes `dampedQuadObj (J.adjoint.comp J) γ g` over `V`. -/
theorem dampedQuadObj_galerkinSol_le (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    (V : Submodule ℝ X) [CompleteSpace V] {v : X} (hv : v ∈ V) :
    dampedQuadObj (J.adjoint.comp J) γ g (galerkinSol J hγ g V) ≤
      dampedQuadObj (J.adjoint.comp J) γ g v :=
  dampedQuadObj_le_of_isSubspaceGalerkinStationary hγ.le (galerkinSol_spec J hγ g V) hv

/-- Strict global optimality of `galerkinSol J hγ g V` over `V` when `0 < γ`. -/
theorem dampedQuadObj_galerkinSol_lt_of_ne (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g : X)
    (V : Submodule ℝ X) [CompleteSpace V] {v : X} (hv : v ∈ V)
    (hne : v ≠ galerkinSol J hγ g V) :
    dampedQuadObj (J.adjoint.comp J) γ g (galerkinSol J hγ g V) <
      dampedQuadObj (J.adjoint.comp J) γ g v :=
  lt_of_le_of_ne (dampedQuadObj_galerkinSol_le J hγ g V hv) fun heq ↦
    hne (eq_of_isSubspaceGalerkinStationary_of_dampedQuadObj_le hγ
      (galerkinSol_spec J hγ g V) hv heq.ge)

/-- Over the full space `⊤ : Submodule ℝ X` with `0 < γ`, subspace-Galerkin stationarity holds if
and only if `d = -(dampedGramEquiv J hγ).symm g`. -/
theorem isSubspaceGalerkinStationary_top_iff (J : X →L[ℝ] Y) {γ : ℝ} (hγ : 0 < γ) (g d : X) :
    IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g ⊤ d ↔
      d = -(dampedGramEquiv J hγ).symm g := by
  have hsol : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g ⊤
      (-(dampedGramEquiv J hγ).symm g) := by
    refine ⟨Submodule.mem_top, fun v _ ↦ ?_⟩
    change ⟪dampedGram J γ (-(dampedGramEquiv J hγ).symm g) + g, v⟫_ℝ = 0
    rw [map_neg, dampedGram_dampedGramEquiv_symm J hγ g, neg_add_cancel, inner_zero_left]
  exact ⟨fun hd ↦ eq_of_isSubspaceGalerkinStationary hγ hd hsol, fun hd ↦ hd ▸ hsol⟩

/-- Energy identity `‖J d‖ ^ 2 + γ * ‖d‖ ^ 2 = -⟪g, d⟫_ℝ` for any subspace-Galerkin stationary
point `d` on an arbitrary (not necessarily closed) subspace `V`. -/
theorem norm_apply_sq_add_mul_norm_sq_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ}
    {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) :
    ‖J d‖ ^ 2 + γ * ‖d‖ ^ 2 = -⟪g, d⟫_ℝ := by
  have horth : ⟪dampedGram J γ d + g, d⟫_ℝ = 0 := hd.orth hd.mem
  rw [inner_add_left, inner_dampedGram_self] at horth
  linarith

/-- Objective reduction identity
`-dampedQuadObj (J.adjoint.comp J) γ g d = (1 / 2) * (‖J d‖ ^ 2 + γ * ‖d‖ ^ 2)` at any
subspace-Galerkin stationary point `d` on an arbitrary subspace `V`. -/
theorem neg_dampedQuadObj_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ}
    {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) :
    -dampedQuadObj (J.adjoint.comp J) γ g d = (1 / 2 : ℝ) * (‖J d‖ ^ 2 + γ * ‖d‖ ^ 2) := by
  have henergy := norm_apply_sq_add_mul_norm_sq_of_isSubspaceGalerkinStationary hd
  rw [dampedQuadObj_adjoint_comp_eq]
  linarith

/-- Nonnegativity `0 ≤ -dampedQuadObj (J.adjoint.comp J) γ g d` of quadratic model reduction at any
subspace-Galerkin stationary point `d` on an arbitrary subspace `V` when `0 ≤ γ`. -/
theorem neg_dampedQuadObj_nonneg_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ}
    (hγ : 0 ≤ γ) {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) :
    0 ≤ -dampedQuadObj (J.adjoint.comp J) γ g d := by
  rw [neg_dampedQuadObj_of_isSubspaceGalerkinStationary hd]
  positivity

omit [CompleteSpace X] in
private lemma neg_inner_le_norm_mul (u v : X) : -⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := by
  rw [← inner_neg_left]
  simpa only [norm_neg] using real_inner_le_norm (-u) v

/-- Step-norm bound `‖d‖ ≤ ‖g‖ / γ` at any subspace-Galerkin stationary point `d` on an arbitrary
(not necessarily closed) subspace `V` when `0 < γ`. -/
theorem norm_le_div_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ} (hγ : 0 < γ)
    {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) :
    ‖d‖ ≤ ‖g‖ / γ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [div_nonneg (norm_nonneg g) hγ.le]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have henergy := norm_apply_sq_add_mul_norm_sq_of_isSubspaceGalerkinStationary hd
    have hcs : -⟪g, d⟫_ℝ ≤ ‖g‖ * ‖d‖ := neg_inner_le_norm_mul g d
    have hγd : (‖d‖ * γ) * ‖d‖ ≤ ‖g‖ * ‖d‖ := by
      linarith [sq_nonneg ‖J d‖, show ‖d‖ ^ 2 = ‖d‖ * ‖d‖ from sq ‖d‖]
    exact (le_div_iff₀ hγ).mpr (le_of_mul_le_mul_right hγd hd_pos)

/-- Scaled-residual step bound `‖γ • d + g‖ ≤ ‖J‖ ^ 2 * ‖d‖` at any subspace-Galerkin stationary
point `d` on `V` whenever `g ∈ V`. -/
theorem norm_smul_add_le_mul_norm_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ}
    {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hg : g ∈ V) :
    ‖γ • d + g‖ ≤ ‖J‖ ^ 2 * ‖d‖ := by
  set w : X := γ • d + g
  rcases eq_or_ne w 0 with hw0 | hw0
  · rw [hw0, norm_zero]; positivity
  · have hw_mem : w ∈ V := V.add_mem (V.smul_mem γ hd.mem) hg
    have horth : ⟪J.adjoint (J d) + w, w⟫_ℝ = 0 := by
      have h := hd.orth hw_mem
      simpa [dampedGram_apply, w, add_assoc] using h
    rw [inner_add_left, real_inner_self_eq_norm_sq] at horth
    have hw_sq : ‖w‖ ^ 2 = -⟪J.adjoint (J d), w⟫_ℝ := by linarith
    have hcs : -⟪J.adjoint (J d), w⟫_ℝ ≤ ‖J.adjoint (J d)‖ * ‖w‖ :=
      neg_inner_le_norm_mul (J.adjoint (J d)) w
    have hop : ‖J.adjoint (J d)‖ ≤ ‖J‖ ^ 2 * ‖d‖ := norm_adjoint_apply_le J d
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hmul : ‖w‖ ^ 2 ≤ (‖J‖ ^ 2 * ‖d‖) * ‖w‖ :=
      hw_sq.le.trans (hcs.trans (mul_le_mul_of_nonneg_right hop hw_pos.le))
    nlinarith

/-- Scaled-residual gradient bound `‖γ • d + g‖ ≤ ‖J‖ ^ 2 * ‖g‖ / γ` at any subspace-Galerkin
stationary point `d` on `V` when `0 < γ` and `g ∈ V`. -/
theorem norm_smul_add_le_div_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ} (hγ : 0 < γ)
    {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hg : g ∈ V) :
    ‖γ • d + g‖ ≤ ‖J‖ ^ 2 * ‖g‖ / γ := by
  calc ‖γ • d + g‖
      ≤ ‖J‖ ^ 2 * ‖d‖ := norm_smul_add_le_mul_norm_of_isSubspaceGalerkinStationary hd hg
    _ ≤ ‖J‖ ^ 2 * (‖g‖ / γ) :=
        mul_le_mul_of_nonneg_left (norm_le_div_of_isSubspaceGalerkinStationary hγ hd) (sq_nonneg _)
    _ = ‖J‖ ^ 2 * ‖g‖ / γ := (mul_div_assoc _ _ _).symm

/-- Cauchy decrease bound
`(1 / 2) * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤ -dampedQuadObj (J.adjoint.comp J) γ g d` at any
subspace-Galerkin stationary point `d` on `V` when `0 < γ` and `g ∈ V`. -/
theorem cauchy_decrease_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {γ : ℝ} (hγ : 0 < γ)
    {g : X} {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d) (hg : g ∈ V) :
    (1 / 2 : ℝ) * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤ -dampedQuadObj (J.adjoint.comp J) γ g d := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (lmCauchyStep_mem_span J γ g)
  have hcauchy_mem : lmCauchyStep J γ g ∈ V := ht ▸ V.smul_mem t hg
  have hmin := dampedQuadObj_le_of_isSubspaceGalerkinStationary hγ.le hd hcauchy_mem
  exact (cauchy_decrease_lmCauchyStep J hγ g).trans (neg_le_neg hmin)

/-- Least-squares model optimality over `V` at a subspace-Galerkin stationary point `d` for linear
term `J.adjoint r` when `0 ≤ γ`. -/
theorem dampedLSModel_le_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {r : Y} {γ : ℝ}
    (hγ : 0 ≤ γ) {V : Submodule ℝ X} {d v : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ (J.adjoint r) V d) (hv : v ∈ V) :
    dampedLSModel J r γ d ≤ dampedLSModel J r γ v := by
  rw [dampedLSModel_eq_add_dampedQuadObj J r γ d, dampedLSModel_eq_add_dampedQuadObj J r γ v]
  linarith [dampedQuadObj_le_of_isSubspaceGalerkinStationary hγ hd hv]

/-- Least-squares model Cauchy-decrease bound when `0 < γ` and `J.adjoint r ∈ V`. -/
theorem cauchy_decrease_dampedLSModel_of_isSubspaceGalerkinStationary {J : X →L[ℝ] Y} {r : Y}
    {γ : ℝ} (hγ : 0 < γ) {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ (J.adjoint r) V d)
    (hr : J.adjoint r ∈ V) :
    (1 / 2 : ℝ) * (‖J.adjoint r‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤
      dampedLSModel J r γ 0 - dampedLSModel J r γ d := by
  rw [dampedLSModel_zero_sub]
  exact cauchy_decrease_of_isSubspaceGalerkinStationary hγ hd hr

/-- Combined least-squares model reduction, step-norm, and scaled-residual bounds for a
subspace-Galerkin stationary point `d` when `0 < γ` and `J.adjoint r ∈ V`. -/
theorem dampedLSModel_galerkin_bounds {J : X →L[ℝ] Y} {r : Y} {γ : ℝ} (hγ : 0 < γ)
    {V : Submodule ℝ X} {d : X}
    (hd : IsSubspaceGalerkinStationary (J.adjoint.comp J) γ (J.adjoint r) V d)
    (hr : J.adjoint r ∈ V) :
    (1 / 2 : ℝ) * (‖J.adjoint r‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤
        dampedLSModel J r γ 0 - dampedLSModel J r γ d ∧
      ‖d‖ ≤ ‖J.adjoint r‖ / γ ∧
      ‖γ • d + J.adjoint r‖ ≤ ‖J‖ ^ 2 * ‖J.adjoint r‖ / γ :=
  ⟨cauchy_decrease_dampedLSModel_of_isSubspaceGalerkinStationary hγ hd hr,
    norm_le_div_of_isSubspaceGalerkinStationary hγ hd,
    norm_smul_add_le_div_of_isSubspaceGalerkinStationary hγ hd hr⟩

end DampedGramAndHilbert

/-! ### Sharpness counterexamples and `[Nontrivial]` separation witnesses -/

section SharpnessAndWitnesses

/-- Sharpness of subspace-Galerkin stationarity (part 1): on `X = Y = ℝ` with `J = id`, `g = 1`,
`γ = 10`, and `κ = 1 / 10`, the step `d = -1 / 6` satisfies fraction-of-Cauchy decrease
`κ * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤ -dampedQuadObj (J.adjoint.comp J) γ g d`, yet violates both the
step-norm bound `‖d‖ ≤ ‖g‖ / γ` and the scaled-residual bound
`‖γ • d + g‖ ≤ ‖J‖ ^ 2 * ‖g‖ / γ`. -/
theorem exists_cauchyDecrease_not_step_or_residual_bound :
    ∃ (J : ℝ →L[ℝ] ℝ) (g d γ κ : ℝ),
      Nontrivial ℝ ∧ 0 < γ ∧ 0 < κ ∧ κ ≤ 1 / 2 ∧
      κ * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) ≤ -dampedQuadObj (J.adjoint.comp J) γ g d ∧
      ‖g‖ / γ < ‖d‖ ∧
      ‖J‖ ^ 2 * ‖g‖ / γ < ‖γ • d + g‖ := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, 1, -1 / 6, 10, 1 / 10, inferInstance,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.norm_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp, dampedQuadObj_def]
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, Real.norm_eq_abs]
    norm_num
  · simp only [Real.norm_eq_abs]; norm_num
  · rw [ContinuousLinearMap.norm_id]; simp only [smul_eq_mul, Real.norm_eq_abs]; norm_num

/-- Sharpness of the gradient-inclusion hypothesis `g ∈ V` (part 2): on `EuclideanSpace ℝ (Fin 2)`
with `V = ℝ ∙ EuclideanSpace.single 0 1`, `J = 0`, `g = EuclideanSpace.single 1 1 ∉ V`, and `γ = 1`,
the step `d = 0` is the unique subspace-Galerkin stationary point on `V`, yet violates both the
scaled-residual bound `‖γ • d + g‖ ≤ ‖J‖ ^ 2 * ‖g‖ / γ` and the Cauchy decrease bound. -/
theorem exists_galerkin_grad_not_mem_fails_residual_bound :
    ∃ (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (g d : EuclideanSpace ℝ (Fin 2)) (γ : ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ 0 < γ ∧ g ∉ V ∧
      IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d ∧
      ‖J‖ ^ 2 * ‖g‖ / γ < ‖γ • d + g‖ ∧
      -dampedQuadObj (J.adjoint.comp J) γ g d < (1 / 2 : ℝ) * (‖g‖ ^ 2 / (‖J‖ ^ 2 + γ)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let V : Submodule ℝ E := ℝ ∙ e₀
  let J₀ : E →L[ℝ] E := 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have he₁_e₀ : ⟪e₁, e₀⟫_ℝ = 0 := horth.2 (by decide)
  have he₁_not_mem : e₁ ∉ V := by
    intro hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 : ⟪e₁, t • e₀⟫_ℝ = ⟪e₁, e₁⟫_ℝ := congr_arg (⟪e₁, ·⟫_ℝ) ht
    rw [real_inner_smul_right, he₁_e₀, mul_zero, real_inner_self_eq_norm_sq, he₁_norm] at h1
    norm_num at h1
  have hstat : IsSubspaceGalerkinStationary (J₀.adjoint.comp J₀) 1 e₁ V 0 := by
    refine ⟨V.zero_mem, fun v hv ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [J₀, real_inner_smul_right, he₁_e₀]
  refine ⟨J₀, V, e₁, 0, 1, inferInstance, zero_lt_one, he₁_not_mem, hstat, ?_, ?_⟩
  · simp [J₀, he₁_norm]
  · simp [J₀, he₁_norm]

/-- `[Nontrivial]` positive and negative separation witness for `IsSubspaceGalerkinStationary` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isSubspaceGalerkinStationary_separation :
    ∃ (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (g d₁ d₂ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ 0 < γ ∧ d₁ ≠ 0 ∧
      IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d₁ ∧
      ¬ IsSubspaceGalerkinStationary (J.adjoint.comp J) γ g V d₂ := by
  let E := EuclideanSpace ℝ (Fin 2)
  have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  let e₀ : E := EuclideanSpace.single 0 1
  let V : Submodule ℝ E := ℝ ∙ e₀
  let J : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let g : E := (2 : ℝ) • e₀
  let d₁ : E := (-1 : ℝ) • e₀
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    have hnorm : ‖d₁‖ = 0 := by simp [h0]
    rw [norm_smul, Real.norm_of_nonpos (by norm_num), horth.1 0] at hnorm
    norm_num at hnorm
  have hd₁_stat : IsSubspaceGalerkinStationary (J.adjoint.comp J) 1 g V d₁ := by
    refine ⟨Submodule.smul_mem V (-1) (Submodule.mem_span_singleton_self e₀), fun v _ ↦ ?_⟩
    change ⟪dampedGram J 1 d₁ + g, v⟫_ℝ = 0
    have hzero : dampedGram J 1 d₁ + g = 0 := by
      rw [dampedGram_apply]
      have hid : J.adjoint (J d₁) = d₁ := by simp [J, ContinuousLinearMap.adjoint_id]
      rw [hid, one_smul]
      dsimp only [d₁, g]
      module
    rw [hzero, inner_zero_left]
  refine ⟨J, V, g, d₁, 0, 1, inferInstance, zero_lt_one, hd₁_ne, hd₁_stat, fun h0_stat ↦ ?_⟩
  exact hd₁_ne (eq_of_isSubspaceGalerkinStationary zero_lt_one hd₁_stat h0_stat)

end SharpnessAndWitnesses

end PaperLib.Optimization
