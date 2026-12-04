module

public import PaperLib.Optimization.FirstOrder.Subgradient.DiminishingStep
public import PaperLib.Optimization.FirstOrder.Subgradient.HoffmanOrthant
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Concave Piecewise-Quadratic Envelopes and Projected Subgradient Ascent

This module analyzes finite-minimum concave quadratic envelopes and projected subgradient ascent on
partially nonnegative cones `partialOrthant I` in `EuclideanSpace ℝ ι`:

1. **Self-adjoint positive-semidefinite operators (`PaperLib.Optimization.IsSymmPosSemidef`)**:
   symmetry and quadratic nonnegativity on `EuclideanSpace ℝ ι`, generalized Cauchy–Schwarz
   (`IsSymmPosSemidef.inner_sq_le`), and the operator-norm curvature inequality
   `‖H v‖ ^ 2 ≤ ‖H.toContinuousLinearMap‖ * ⟪v, H v⟫_ℝ` (`norm_apply_sq_le_opNorm_mul_inner`).
2. **Concave quadratic pieces, finite-minimum envelopes, and projected subgradient dynamics**
   (`PaperLib.Optimization.concaveQuadPiece`, `PaperLib.Optimization.concaveQuadGrad`,
   `PaperLib.Optimization.concaveQuadEnv`, `PaperLib.Optimization.concaveQuadSubgradStep`,
   `PaperLib.Optimization.concaveQuadSubgradTraj`):
   exact second-order Taylor expansion (`concaveQuadPiece_taylor`), concavity and continuity on
   `EuclideanSpace ℝ ι` (`concaveOn_concaveQuadPiece`, `concaveOn_concaveQuadEnv`,
   `continuous_concaveQuadPiece`, `continuous_concaveQuadEnv`), and active-piece supergradient
   inequalities (`concaveQuadEnv_le_add_inner_grad_sub_quad`, `concaveQuadEnv_le_add_inner_grad`).
3. **Exact quadratic-Hessian cancellation Lyapunov inequalities**
   (`PaperLib.Optimization.norm_concaveQuadSubgradStep_sub_sq_le_piece`,
   `PaperLib.Optimization.norm_concaveQuadSubgradStep_sub_sq_le_env`): once `2 * κ * ‖H_z‖ ≤ 1`,
   the negative quadratic curvature term cancels the state-dependent gradient growth
   `κ ^ 2 * ‖H_z(x - y)‖ ^ 2`, yielding a one-step Lyapunov bound whose squared-gradient remainder
   depends only on the anchor point `y`.
4. **Global objective convergence and active-piece stabilization optimality**:
   - Single-piece upper bound (`forall_concaveQuadPiece_le_of_eventually_step`,
     `sSup_concaveQuadPiece_eq_sSup_concaveQuadEnv_of_eventually_step`) when a diminishing
     step-size trajectory eventually steps along a fixed piece `zStar`.
   - Full optimal-set distance and objective-value convergence under linear factorization with
     compact reduced superlevel sets (`tendsto_infDist_and_concaveQuadEnv_of_linear_factor`,
     `tendsto_concaveQuadEnv_of_linear_factor`, `tendsto_sSup_concaveQuadEnv_of_linear_factor`,
     `tendsto_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor`,
     `tendsto_sSup_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor`), combining Hoffman's
     constrained set-preimage metric regularity with Shor's trapping theorem.
5. **Nonsmooth kinked piecewise-quadratic witness and infinite active-piece switching**: explicit
   two-piece envelope on `EuclideanSpace ℝ (Fin 1)` over `[0, ∞)` with a nonsmooth kink at its
   unique maximizer `1`, strict minimax gap `1 / 2 < 1`, global iterate and objective convergence
   under diminishing non-summable schedules (in particular `sqrtStepSize 1`), and mandatory
   infinitely-often switching between both active pieces.

## Main definitions

* `PaperLib.Optimization.IsSymmPosSemidef`: self-adjoint positive-semidefinite predicate on linear
  operators on `EuclideanSpace ℝ ι`.
* `PaperLib.Optimization.concaveQuadGrad`, `PaperLib.Optimization.concaveQuadPiece`,
  `PaperLib.Optimization.concaveQuadEnv`: affine piece gradients, concave quadratic pieces, and
  finite-minimum envelopes.
* `PaperLib.Optimization.concaveQuadSubgradStep`, `PaperLib.Optimization.concaveQuadSubgradTraj`:
  projected subgradient ascent step and trajectory on `partialOrthant I`.
* `PaperLib.Optimization.kinkQuadH`, `PaperLib.Optimization.kinkQuadP`,
  `PaperLib.Optimization.kinkQuadR`, `PaperLib.Optimization.kinkQuadSel`,
  `PaperLib.Optimization.kinkQuadOpt`: concrete two-piece nonsmooth kinked quadratic witness.

## Main results

* `PaperLib.Optimization.IsSymmPosSemidef.inner_sq_le`,
  `PaperLib.Optimization.norm_apply_sq_le_opNorm_mul_inner`: generalized Cauchy–Schwarz and the
  PSD operator-norm squared-image bound.
* `PaperLib.Optimization.concaveQuadPiece_taylor`,
  `PaperLib.Optimization.concaveOn_concaveQuadPiece`,
  `PaperLib.Optimization.concaveOn_concaveQuadEnv`,
  `PaperLib.Optimization.continuous_concaveQuadPiece`,
  `PaperLib.Optimization.continuous_concaveQuadEnv`,
  `PaperLib.Optimization.concaveQuadEnv_le_add_inner_grad`: regularity and supergradient bounds.
* `PaperLib.Optimization.norm_concaveQuadSubgradStep_sub_sq_le_piece`,
  `PaperLib.Optimization.norm_concaveQuadSubgradStep_sub_sq_le_env`: exact quadratic-Hessian
  Lyapunov step bounds.
* `PaperLib.Optimization.forall_concaveQuadPiece_le_of_eventually_step`,
  `PaperLib.Optimization.sSup_concaveQuadPiece_eq_sSup_concaveQuadEnv_of_eventually_step`,
  `PaperLib.Optimization.tendsto_infDist_and_concaveQuadEnv_of_linear_factor`,
  `PaperLib.Optimization.tendsto_concaveQuadEnv_of_linear_factor`,
  `PaperLib.Optimization.tendsto_sSup_concaveQuadEnv_of_linear_factor`,
  `PaperLib.Optimization.tendsto_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor`,
  `PaperLib.Optimization.tendsto_sSup_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor`:
  global convergence and stabilization theorems.
* `PaperLib.Optimization.not_differentiableAt_kinkQuadEnv_kinkQuadOpt`,
  `PaperLib.Optimization.sSup_kinkQuadEnv_lt_min_sSup_kinkQuadPiece`,
  `PaperLib.Optimization.tendsto_and_switching_kinkQuadEnv`,
  `PaperLib.Optimization.tendsto_concaveQuadSubgradTraj_kinkQuadEnv_sqrtStepSize_one`:
  nonsmoothness, strict minimax gap, convergence, and mandatory active-piece switching on the
  kinked witness.

## References

* N. Z. Shor, *Minimization Methods for Non-Differentiable Functions*, Springer-Verlag, Berlin,
  1985. DOI: `10.1007/978-3-642-82118-9`.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, New York, 2004. DOI: `10.1007/b97544`.
* A. Nedić and D. P. Bertsekas, *Incremental Subgradient Methods for Nondifferentiable
  Optimization*, SIAM J. Optim. 12 (2001), 109–138. DOI: `10.1137/s1052623499362111`.
* J.-S. Pang, *Error bounds in mathematical programming*, Math. Program. 79 (1997), 299–332.
  DOI: `10.1007/bf02614322`.
* M. Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958), 171–176.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Self-adjoint positive-semidefinite operators on `EuclideanSpace ℝ ι` -/

section SymmPosSemidef

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that a linear operator `H` on `EuclideanSpace ℝ ι` is self-adjoint
(`⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ`) and positive semidefinite (`0 ≤ ⟪x, H x⟫_ℝ`). -/
def IsSymmPosSemidef (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : Prop :=
  (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) ∧ ∀ x, 0 ≤ ⟪x, H x⟫_ℝ

theorem isSymmPosSemidef_def (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    IsSymmPosSemidef H = ((∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) ∧ ∀ x, 0 ≤ ⟪x, H x⟫_ℝ) := by
  rfl

@[grind =]
theorem isSymmPosSemidef_iff {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} :
    IsSymmPosSemidef H ↔ (∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) ∧ ∀ x, 0 ≤ ⟪x, H x⟫_ℝ :=
  Iff.rfl

/-- Symmetry (`⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ`) of a self-adjoint positive-semidefinite operator `H`. -/
theorem IsSymmPosSemidef.symm {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef H) (x y : EuclideanSpace ℝ ι) :
    ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ :=
  hH.1 x y

/-- Quadratic nonnegativity (`0 ≤ ⟪x, H x⟫_ℝ`) of a self-adjoint positive-semidefinite operator
`H`. -/
theorem IsSymmPosSemidef.nonneg {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef H) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, H x⟫_ℝ :=
  hH.2 x

/-- The zero linear operator on `EuclideanSpace ℝ ι` is self-adjoint and positive semidefinite. -/
theorem isSymmPosSemidef_zero :
    IsSymmPosSemidef (0 : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
  ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- The identity linear operator on `EuclideanSpace ℝ ι` is self-adjoint and positive
semidefinite. -/
theorem isSymmPosSemidef_id :
    IsSymmPosSemidef (LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ real_inner_self_nonneg⟩

/-- Generalized Cauchy–Schwarz inequality for a self-adjoint positive-semidefinite operator `H`:
`⟪x, H y⟫_ℝ ^ 2 ≤ ⟪x, H x⟫_ℝ * ⟪y, H y⟫_ℝ` for all `x, y`. -/
theorem IsSymmPosSemidef.inner_sq_le {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef H) (x y : EuclideanSpace ℝ ι) :
    ⟪x, H y⟫_ℝ ^ 2 ≤ ⟪x, H x⟫_ℝ * ⟪y, H y⟫_ℝ := by
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * ⟪x, H x⟫_ℝ - 2 * t * ⟪x, H y⟫_ℝ + ⟪y, H y⟫_ℝ := by
    have hnn := hH.nonneg (t • x - y)
    have hsym : ⟪y, H x⟫_ℝ = ⟪x, H y⟫_ℝ := by rw [← hH.symm y x, real_inner_comm]
    have hexp : ⟪t • x - y, H (t • x - y)⟫_ℝ =
        t ^ 2 * ⟪x, H x⟫_ℝ - 2 * t * ⟪x, H y⟫_ℝ + ⟪y, H y⟫_ℝ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hsym]
      ring
    rwa [hexp] at hnn
  rcases (hH.nonneg x).eq_or_lt with hx0 | hx_pos
  · rw [← hx0, zero_mul]
    have hxy0 : ⟪x, H y⟫_ℝ = 0 := by
      by_contra hne
      have hq := hquad ((⟪y, H y⟫_ℝ + 1) / (2 * ⟪x, H y⟫_ℝ))
      rw [← hx0, mul_zero, zero_sub] at hq
      have hcancel :
          2 * ((⟪y, H y⟫_ℝ + 1) / (2 * ⟪x, H y⟫_ℝ)) * ⟪x, H y⟫_ℝ = ⟪y, H y⟫_ℝ + 1 := by
        field_simp [hne]
      linarith
    simp [hxy0]
  · have hq := hquad (⟪x, H y⟫_ℝ / ⟪x, H x⟫_ℝ)
    have hmul := mul_le_mul_of_nonneg_left hq hx_pos.le
    have hsimpl :
        ⟪x, H x⟫_ℝ * ((⟪x, H y⟫_ℝ / ⟪x, H x⟫_ℝ) ^ 2 * ⟪x, H x⟫_ℝ -
          2 * (⟪x, H y⟫_ℝ / ⟪x, H x⟫_ℝ) * ⟪x, H y⟫_ℝ + ⟪y, H y⟫_ℝ) =
          ⟪x, H x⟫_ℝ * ⟪y, H y⟫_ℝ - ⟪x, H y⟫_ℝ ^ 2 := by
      field_simp [hx_pos.ne']
      ring
    linarith

/-- **Operator-norm squared-image bound for self-adjoint positive-semidefinite maps**: for every
self-adjoint positive-semidefinite operator `H` on `EuclideanSpace ℝ ι` and vector `v`,
`‖H v‖ ^ 2 ≤ ‖H.toContinuousLinearMap‖ * ⟪v, H v⟫_ℝ`. -/
theorem norm_apply_sq_le_opNorm_mul_inner {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef H) (v : EuclideanSpace ℝ ι) :
    ‖H v‖ ^ 2 ≤ ‖H.toContinuousLinearMap‖ * ⟪v, H v⟫_ℝ := by
  by_cases hHv : H v = 0
  · rw [hHv, norm_zero, zero_pow two_ne_zero, inner_zero_right, mul_zero]
  · have hpos : 0 < ‖H v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hHv)
    have hcs := hH.inner_sq_le v (H v)
    rw [← hH.symm v (H v), real_inner_self_eq_norm_sq] at hcs
    have hHHv_le : ⟪H v, H (H v)⟫_ℝ ≤ ‖H.toContinuousLinearMap‖ * ‖H v‖ ^ 2 := by
      calc ⟪H v, H (H v)⟫_ℝ ≤ ‖H v‖ * ‖H.toContinuousLinearMap (H v)‖ := real_inner_le_norm _ _
        _ ≤ ‖H v‖ * (‖H.toContinuousLinearMap‖ * ‖H v‖) :=
          mul_le_mul_of_nonneg_left (H.toContinuousLinearMap.le_opNorm (H v)) (norm_nonneg _)
        _ = ‖H.toContinuousLinearMap‖ * ‖H v‖ ^ 2 := by ring
    have hpow : ‖H v‖ ^ 2 * ‖H v‖ ^ 2 ≤
        (‖H.toContinuousLinearMap‖ * ⟪v, H v⟫_ℝ) * ‖H v‖ ^ 2 := by
      calc ‖H v‖ ^ 2 * ‖H v‖ ^ 2 = (‖H v‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ ⟪v, H v⟫_ℝ * ⟪H v, H (H v)⟫_ℝ := hcs
        _ ≤ ⟪v, H v⟫_ℝ * (‖H.toContinuousLinearMap‖ * ‖H v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hHHv_le (hH.nonneg v)
        _ = (‖H.toContinuousLinearMap‖ * ⟪v, H v⟫_ℝ) * ‖H v‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right hpow hpos

end SymmPosSemidef

/-! ### Affine gradients and projected subgradient dynamics -/

section GradAndSteps

variable {ι α : Type*}

/-- Affine gradient `p - H x` of the concave quadratic piece
`x ↦ -(1 / 2) * ⟪x, H x⟫_ℝ + ⟪p, x⟫_ℝ + r`. -/
def concaveQuadGrad (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  p - H x

theorem concaveQuadGrad_def (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p x : EuclideanSpace ℝ ι) : concaveQuadGrad H p x = p - H x := by
  rfl

@[simp, grind =]
theorem concaveQuadGrad_apply (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p x : EuclideanSpace ℝ ι) : concaveQuadGrad H p x = p - H x := by
  rfl

/-- Affine difference identity `concaveQuadGrad H p x = concaveQuadGrad H p y - H (x - y)`. -/
theorem concaveQuadGrad_eq_sub (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p x y : EuclideanSpace ℝ ι) :
    concaveQuadGrad H p x = concaveQuadGrad H p y - H (x - y) := by
  simp only [concaveQuadGrad_apply, map_sub]
  abel

/-- Projected subgradient ascent step along piece `z` with step size `κ` onto `partialOrthant I`:
`orthantProj I (x + κ • concaveQuadGrad (H z) (p z) x)`. -/
noncomputable def concaveQuadSubgradStep (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (z : α) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  orthantProj I (x + κ • concaveQuadGrad (H z) (p z) x)

theorem concaveQuadSubgradStep_def (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (z : α) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    concaveQuadSubgradStep I H p z κ x = orthantProj I (x + κ • concaveQuadGrad (H z) (p z) x) := by
  rfl

/-- Every projected subgradient step lies in `partialOrthant I`. -/
theorem concaveQuadSubgradStep_mem (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (z : α) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    concaveQuadSubgradStep I H p z κ x ∈ partialOrthant I :=
  orthantProj_mem I _

/-- Canonical projected subgradient trajectory on `partialOrthant I` driven by an active-piece
selector `sel : EuclideanSpace ℝ ι → α` and step-size schedule `κ : ℕ → ℝ`, starting from
`orthantProj I x₀` at `t = 0`. -/
noncomputable def concaveQuadSubgradTraj (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (sel : EuclideanSpace ℝ ι → α) (κ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => orthantProj I x₀
  | t + 1 =>
    concaveQuadSubgradStep I H p (sel (concaveQuadSubgradTraj I H p sel κ x₀ t)) (κ t)
      (concaveQuadSubgradTraj I H p sel κ x₀ t)

@[simp, grind =]
theorem concaveQuadSubgradTraj_zero (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (sel : EuclideanSpace ℝ ι → α) (κ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    concaveQuadSubgradTraj I H p sel κ x₀ 0 = orthantProj I x₀ := by
  rfl

@[simp, grind =]
theorem concaveQuadSubgradTraj_succ (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (sel : EuclideanSpace ℝ ι → α) (κ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    concaveQuadSubgradTraj I H p sel κ x₀ (t + 1) =
      concaveQuadSubgradStep I H p (sel (concaveQuadSubgradTraj I H p sel κ x₀ t)) (κ t)
        (concaveQuadSubgradTraj I H p sel κ x₀ t) := by
  rfl

/-- Every iterate of `concaveQuadSubgradTraj I H p sel κ x₀` belongs to `partialOrthant I`. -/
theorem concaveQuadSubgradTraj_mem (I : Set ι)
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (sel : EuclideanSpace ℝ ι → α) (κ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    concaveQuadSubgradTraj I H p sel κ x₀ t ∈ partialOrthant I := by
  induction t with
  | zero => exact orthantProj_mem I x₀
  | succ _ _ => exact concaveQuadSubgradStep_mem I H p _ _ _

end GradAndSteps

/-! ### Concave quadratic pieces: Taylor identity, concavity, and continuity -/

section ConcaveQuadPiece

variable {ι : Type*} [Fintype ι]

/-- Concave quadratic piece `-(1 / 2) * ⟪x, H x⟫_ℝ + ⟪p, x⟫_ℝ + r` on `EuclideanSpace ℝ ι`. -/
noncomputable def concaveQuadPiece (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι) (r : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -(1 / 2 : ℝ) * ⟪x, H x⟫_ℝ + ⟪p, x⟫_ℝ + r

theorem concaveQuadPiece_def (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    concaveQuadPiece H p r x = -(1 / 2 : ℝ) * ⟪x, H x⟫_ℝ + ⟪p, x⟫_ℝ + r := by
  rfl

@[simp, grind =]
theorem concaveQuadPiece_zero (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι) (r : ℝ) :
    concaveQuadPiece H p r 0 = r := by
  simp [concaveQuadPiece_def]

/-- **Exact second-order Taylor identity for a symmetric quadratic piece**: when `H` is symmetric
(`∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ`), `concaveQuadPiece H p r y` equals
`concaveQuadPiece H p r x + ⟪p - H x, y - x⟫_ℝ - (1 / 2) * ⟪y - x, H (y - x)⟫_ℝ`. -/
theorem concaveQuadPiece_taylor {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) (p : EuclideanSpace ℝ ι) (r : ℝ)
    (x y : EuclideanSpace ℝ ι) :
    concaveQuadPiece H p r y =
      concaveQuadPiece H p r x + ⟪p - H x, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪y - x, H (y - x)⟫_ℝ := by
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  have hquad : ⟪y, H y⟫_ℝ = ⟪x, H x⟫_ℝ + 2 * ⟪H x, y - x⟫_ℝ + ⟪y - x, H (y - x)⟫_ℝ := by
    conv_lhs => rw [hy]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hH x (y - x),
      real_inner_comm (y - x) (H x)]
    ring
  have hlin : ⟪p, y⟫_ℝ = ⟪p, x⟫_ℝ + ⟪p, y - x⟫_ℝ := by
    conv_lhs => rw [hy]
    rw [inner_add_right]
  rw [concaveQuadPiece_def, concaveQuadPiece_def, hquad, hlin, inner_sub_left p (H x) (y - x)]
  ring

/-- First-order tangent upper bound for a concave quadratic piece with self-adjoint
positive-semidefinite Hessian `H`. -/
theorem concaveQuadPiece_le_add_inner_grad {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef H) (p : EuclideanSpace ℝ ι) (r : ℝ) (x y : EuclideanSpace ℝ ι) :
    concaveQuadPiece H p r y ≤ concaveQuadPiece H p r x + ⟪concaveQuadGrad H p x, y - x⟫_ℝ := by
  rw [concaveQuadPiece_taylor hH.symm p r x y, concaveQuadGrad_apply]
  linarith [hH.nonneg (y - x)]

/-- When `H` is self-adjoint and positive semidefinite, `concaveQuadPiece H p r` is concave on
`Set.univ`. -/
theorem concaveOn_concaveQuadPiece {H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef H) (p : EuclideanSpace ℝ ι) (r : ℝ) :
    ConcaveOn ℝ Set.univ (concaveQuadPiece H p r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let w : EuclideanSpace ℝ ι := a • x + b • y
  have hwx := concaveQuadPiece_le_add_inner_grad hH p r w x
  have hwy := concaveQuadPiece_le_add_inner_grad hH p r w y
  have hcomb : a • (x - w) + b • (y - w) = 0 := by
    dsimp [w]
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a - (a + b) * a) • x + (b - (a + b) * b) • y := by module
      _ = 0 := by rw [hab, one_mul, one_mul, sub_self, sub_self, zero_smul, zero_smul, add_zero]
  have hinner0 :
      a * ⟪concaveQuadGrad H p w, x - w⟫_ℝ + b * ⟪concaveQuadGrad H p w, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hax := mul_le_mul_of_nonneg_left hwx ha
  have hby := mul_le_mul_of_nonneg_left hwy hb
  have hw_one : a * concaveQuadPiece H p r w + b * concaveQuadPiece H p r w =
      concaveQuadPiece H p r w := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  change a * concaveQuadPiece H p r x + b * concaveQuadPiece H p r y ≤ concaveQuadPiece H p r w
  linarith

/-- Every quadratic piece `concaveQuadPiece H p r` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_concaveQuadPiece (H : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι) (r : ℝ) :
    Continuous (concaveQuadPiece H p r) :=
  ((continuous_const.mul (continuous_id.inner H.continuous_of_finiteDimensional)).add
    (continuous_const.inner continuous_id)).add continuous_const

end ConcaveQuadPiece

/-! ### Finite-minimum concave quadratic envelope and active-piece supergradients -/

section ConcaveQuadEnv

variable {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]

/-- Finite-minimum concave quadratic envelope
`x ↦ min_{z : α} concaveQuadPiece (H z) (p z) (r z) x` over a nonempty finite index type `α`. -/
noncomputable def concaveQuadEnv
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun z ↦ concaveQuadPiece (H z) (p z) (r z) x)

theorem concaveQuadEnv_def
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) (x : EuclideanSpace ℝ ι) :
    concaveQuadEnv H p r x =
      Finset.univ.inf' Finset.univ_nonempty (fun z ↦ concaveQuadPiece (H z) (p z) (r z) x) := by
  rfl

/-- The envelope `concaveQuadEnv H p r x` is bounded above by every piece
`concaveQuadPiece (H z) (p z) (r z) x`. -/
theorem concaveQuadEnv_le_piece
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) (z : α) (x : EuclideanSpace ℝ ι) :
    concaveQuadEnv H p r x ≤ concaveQuadPiece (H z) (p z) (r z) x :=
  Finset.inf'_le _ (Finset.mem_univ z)

/-- At every point `x`, at least one active index `z : α` attains
`concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x`. -/
theorem exists_piece_eq_concaveQuadEnv
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) (x : EuclideanSpace ℝ ι) :
    ∃ z : α, concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x := by
  obtain ⟨z, _, hz⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun z ↦ concaveQuadPiece (H z) (p z) (r z) x)
  exact ⟨z, hz.symm⟩

@[grind =]
theorem le_concaveQuadEnv_iff
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ} {x : EuclideanSpace ℝ ι} {c : ℝ} :
    c ≤ concaveQuadEnv H p r x ↔ ∀ z : α, c ≤ concaveQuadPiece (H z) (p z) (r z) x := by
  rw [concaveQuadEnv_def, Finset.le_inf'_iff]
  exact ⟨fun h z ↦ h z (Finset.mem_univ z), fun h z _ ↦ h z⟩

/-- When every Hessian `H z` is self-adjoint and positive semidefinite, the finite-minimum envelope
`concaveQuadEnv H p r` is concave on `Set.univ`. -/
theorem concaveOn_concaveQuadEnv
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    (hH : ∀ z, IsSymmPosSemidef (H z)) (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) :
    ConcaveOn ℝ Set.univ (concaveQuadEnv H p r) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ le_concaveQuadEnv_iff.mpr fun z ↦ ?_⟩
  calc a • concaveQuadEnv H p r x + b • concaveQuadEnv H p r y
      ≤ a • concaveQuadPiece (H z) (p z) (r z) x + b • concaveQuadPiece (H z) (p z) (r z) y :=
        add_le_add (smul_le_smul_of_nonneg_left (concaveQuadEnv_le_piece H p r z x) ha)
          (smul_le_smul_of_nonneg_left (concaveQuadEnv_le_piece H p r z y) hb)
    _ ≤ concaveQuadPiece (H z) (p z) (r z) (a • x + b • y) :=
        (concaveOn_concaveQuadPiece (hH z) (p z) (r z)).2 hx hy ha hb hab

/-- The finite-minimum quadratic envelope `concaveQuadEnv H p r` is continuous on
`EuclideanSpace ℝ ι`. -/
theorem continuous_concaveQuadEnv
    (H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) :
    Continuous (concaveQuadEnv H p r) :=
  (Continuous.finset_inf' Finset.univ_nonempty fun z _ ↦
    continuous_concaveQuadPiece (H z) (p z) (r z)).congr fun x ↦
      Finset.inf'_apply Finset.univ_nonempty (fun z ↦ concaveQuadPiece (H z) (p z) (r z)) x

/-- **Exact quadratic-curvature supergradient bound for `concaveQuadEnv`**: if `H z` is symmetric
and `z` is active at `x` (`concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x`), then
`concaveQuadEnv H p r y` is bounded above by `concaveQuadEnv H p r x` plus
`⟪concaveQuadGrad (H z) (p z) x, y - x⟫_ℝ - (1 / 2) * ⟪y - x, H z (y - x)⟫_ℝ`. -/
theorem concaveQuadEnv_le_add_inner_grad_sub_quad
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ} {z : α} {x : EuclideanSpace ℝ ι}
    (hHz : ∀ u v, ⟪H z u, v⟫_ℝ = ⟪u, H z v⟫_ℝ)
    (hz : concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x)
    (y : EuclideanSpace ℝ ι) :
    concaveQuadEnv H p r y ≤
      concaveQuadEnv H p r x + ⟪concaveQuadGrad (H z) (p z) x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y - x, H z (y - x)⟫_ℝ := by
  calc concaveQuadEnv H p r y
      ≤ concaveQuadPiece (H z) (p z) (r z) y := concaveQuadEnv_le_piece H p r z y
    _ = concaveQuadEnv H p r x + ⟪concaveQuadGrad (H z) (p z) x, y - x⟫_ℝ -
          (1 / 2 : ℝ) * ⟪y - x, H z (y - x)⟫_ℝ := by
        rw [concaveQuadPiece_taylor hHz (p z) (r z) x y, hz, concaveQuadGrad_apply]

/-- **Active-piece supergradient inequality for `concaveQuadEnv`**: when every `H z'` is
self-adjoint and positive semidefinite and `z` is active at `x`
(`concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x`), the gradient
`concaveQuadGrad (H z) (p z) x` is a global supergradient of `concaveQuadEnv H p r` at `x`. -/
theorem concaveQuadEnv_le_add_inner_grad
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ} {z : α} {x : EuclideanSpace ℝ ι}
    (hH : ∀ z', IsSymmPosSemidef (H z'))
    (hz : concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x)
    (y : EuclideanSpace ℝ ι) :
    concaveQuadEnv H p r y ≤
      concaveQuadEnv H p r x + ⟪concaveQuadGrad (H z) (p z) x, y - x⟫_ℝ := by
  linarith [concaveQuadEnv_le_add_inner_grad_sub_quad (hH z).symm hz y, (hH z).nonneg (y - x)]

end ConcaveQuadEnv

/-! ### Exact quadratic-Hessian cancellation Lyapunov step bounds and piece stabilization -/

section LyapunovSinglePiece

variable {ι α : Type*} [Fintype ι]

/-- **Single-piece quadratic-Hessian Lyapunov inequality**: for any self-adjoint
positive-semidefinite Hessian `H z`, feasible anchor `y ∈ partialOrthant I`, and step size
`0 ≤ κ` satisfying `2 * κ * ‖(H z).toContinuousLinearMap‖ ≤ 1`, the negative quadratic curvature
absorbs the state-dependent gradient norm growth, yielding a one-step squared-distance bound whose
quadratic error term `2 * κ ^ 2 * ‖concaveQuadGrad (H z) (p z) y‖ ^ 2` depends only on `y`. -/
theorem norm_concaveQuadSubgradStep_sub_sq_le_piece {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    (p : α → EuclideanSpace ℝ ι) (r : α → ℝ) {z : α} {κ : ℝ}
    (x : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι}
    (hH : IsSymmPosSemidef (H z)) (hy : y ∈ partialOrthant I)
    (hκ_nonneg : 0 ≤ κ) (hκ_op : 2 * κ * ‖(H z).toContinuousLinearMap‖ ≤ 1) :
    ‖concaveQuadSubgradStep I H p z κ x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        2 * κ * (concaveQuadPiece (H z) (p z) (r z) y - concaveQuadPiece (H z) (p z) (r z) x) +
        2 * κ ^ 2 * ‖concaveQuadGrad (H z) (p z) y‖ ^ 2 := by
  let g : EuclideanSpace ℝ ι := concaveQuadGrad (H z) (p z) x
  have hproj : ‖concaveQuadSubgradStep I H p z κ x - y‖ ^ 2 ≤ ‖(x - y) + κ • g‖ ^ 2 := by
    calc ‖concaveQuadSubgradStep I H p z κ x - y‖ ^ 2
        = ‖orthantProj I (x + κ • g) - y‖ ^ 2 := rfl
      _ ≤ ‖(x + κ • g) - y‖ ^ 2 := norm_orthantProj_sub_sq_of_mem_le (x + κ • g) hy
      _ = ‖(x - y) + κ • g‖ ^ 2 := by rw [add_sub_right_comm]
  have hexp : ‖(x - y) + κ • g‖ ^ 2 =
      ‖x - y‖ ^ 2 + 2 * κ * ⟪g, x - y⟫_ℝ + κ ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (x - y) g, norm_smul,
      Real.norm_of_nonneg hκ_nonneg, mul_pow]
    ring
  have htaylor := concaveQuadPiece_taylor hH.symm (p z) (r z) x y
  have hneg_yx : y - x = -(x - y) := (neg_sub x y).symm
  have hsym_yx : ⟪y - x, H z (y - x)⟫_ℝ = ⟪x - y, H z (x - y)⟫_ℝ := by
    rw [hneg_yx, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hinner_yx : ⟪p z - H z x, y - x⟫_ℝ = -⟪g, x - y⟫_ℝ := by
    dsimp [g, concaveQuadGrad]
    rw [hneg_yx, inner_neg_right]
  rw [hsym_yx, hinner_yx] at htaylor
  have hg_sq : ‖g‖ ^ 2 ≤ 2 * ‖concaveQuadGrad (H z) (p z) y‖ ^ 2 + 2 * ‖H z (x - y)‖ ^ 2 := by
    rw [show g = concaveQuadGrad (H z) (p z) y - H z (x - y) from
      concaveQuadGrad_eq_sub (H z) (p z) x y]
    have hsum_nn : 0 ≤ ‖concaveQuadGrad (H z) (p z) y + H z (x - y)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real]
    rw [norm_add_sq_real] at hsum_nn
    linarith
  have hHz_sq := norm_apply_sq_le_opNorm_mul_inner hH (x - y)
  have hg_bound : κ ^ 2 * ‖g‖ ^ 2 ≤
      2 * κ ^ 2 * ‖concaveQuadGrad (H z) (p z) y‖ ^ 2 +
        2 * κ ^ 2 * ‖(H z).toContinuousLinearMap‖ * ⟪x - y, H z (x - y)⟫_ℝ := by
    have h1 : ‖g‖ ^ 2 ≤ 2 * ‖concaveQuadGrad (H z) (p z) y‖ ^ 2 +
        2 * (‖(H z).toContinuousLinearMap‖ * ⟪x - y, H z (x - y)⟫_ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)
    linarith
  have hcurv_nonneg :
      0 ≤ κ * (1 - 2 * κ * ‖(H z).toContinuousLinearMap‖) * ⟪x - y, H z (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg hκ_nonneg (sub_nonneg.mpr hκ_op)) (hH.nonneg (x - y))
  have hg_eq : ⟪g, x - y⟫_ℝ =
      -(concaveQuadPiece (H z) (p z) (r z) y - concaveQuadPiece (H z) (p z) (r z) x) -
        (1 / 2 : ℝ) * ⟪x - y, H z (x - y)⟫_ℝ := by linarith
  have hlin_term : 2 * κ * ⟪g, x - y⟫_ℝ =
      -2 * κ * (concaveQuadPiece (H z) (p z) (r z) y - concaveQuadPiece (H z) (p z) (r z) x) -
        κ * ⟪x - y, H z (x - y)⟫_ℝ := by
    rw [hg_eq]
    ring
  linarith

/-- **Single-piece global upper bound under eventual stabilization**: if `κ` is a diminishing
non-summable step-size schedule, `H zStar` is self-adjoint and positive semidefinite, and for all
`t ≥ T₀` the sequence `x` updates via `concaveQuadSubgradStep I H p zStar (κ t) (x t)` with piece
values bounded above by `M`, then `concaveQuadPiece (H zStar) (p zStar) (r zStar) y ≤ M` for *every*
`y ∈ partialOrthant I`. -/
theorem forall_concaveQuadPiece_le_of_eventually_step {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {κ : ℕ → ℝ} {zStar : α} {M : ℝ} {T₀ : ℕ}
    (hκ : IsDiminishingStepSize κ) (hH : IsSymmPosSemidef (H zStar))
    (hstep : ∀ t ≥ T₀, x (t + 1) = concaveQuadSubgradStep I H p zStar (κ t) (x t))
    (hval : ∀ t ≥ T₀, concaveQuadPiece (H zStar) (p zStar) (r zStar) (x t) ≤ M) :
    ∀ y ∈ partialOrthant I, concaveQuadPiece (H zStar) (p zStar) (r zStar) y ≤ M := by
  intro y hy
  have hlim0 : Tendsto (fun t ↦ 2 * κ t * ‖(H zStar).toContinuousLinearMap‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hκ.tendsto_zero.const_mul 2).mul_const ‖(H zStar).toContinuousLinearMap‖
  have hev_op : ∀ᶠ t in atTop, 2 * κ t * ‖(H zStar).toContinuousLinearMap‖ ≤ 1 := by
    filter_upwards [hlim0.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hev_op).exists_forall_of_atTop
  refine le_of_subgradient_lyapunov_of_eventually_le
    (d := fun t ↦ ‖x t - y‖ ^ 2)
    (val := fun t ↦ concaveQuadPiece (H zStar) (p zStar) (r zStar) (x t))
    (target := concaveQuadPiece (H zStar) (p zStar) (r zStar) y)
    (B := 2 * ‖concaveQuadGrad (H zStar) (p zStar) y‖ ^ 2) (T₀ := T₁)
    hκ (fun _ ↦ sq_nonneg _) (by positivity) (fun t ht ↦ ?_) ⟨T₀, hval⟩
  obtain ⟨ht0, hop⟩ := hT₁ t ht
  rw [hstep t ht0]
  have hlyap := norm_concaveQuadSubgradStep_sub_sq_le_piece p r (x t) hH hy (hκ.nonneg t) hop
  linarith

end LyapunovSinglePiece

section LyapunovEnvelope

variable {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]

/-- **Envelope quadratic-Hessian Lyapunov inequality**: when every `H z'` is self-adjoint and
positive semidefinite, `z` is active at `x`, `y ∈ partialOrthant I`, `0 ≤ κ`,
`∀ z', 2 * κ * ‖(H z').toContinuousLinearMap‖ ≤ 1`, and
`∀ z', ‖concaveQuadGrad (H z') (p z') y‖ ≤ G_y`, the projected subgradient step along `z` satisfies
the one-step squared-distance Lyapunov bound with remainder `2 * κ ^ 2 * G_y ^ 2`. -/
theorem norm_concaveQuadSubgradStep_sub_sq_le_env {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ} {z : α} {κ : ℝ} {x y : EuclideanSpace ℝ ι} {G_y : ℝ}
    (hH : ∀ z', IsSymmPosSemidef (H z'))
    (hz : concaveQuadPiece (H z) (p z) (r z) x = concaveQuadEnv H p r x)
    (hy : y ∈ partialOrthant I) (hκ_nonneg : 0 ≤ κ)
    (hκ_op : ∀ z', 2 * κ * ‖(H z').toContinuousLinearMap‖ ≤ 1)
    (hG : ∀ z', ‖concaveQuadGrad (H z') (p z') y‖ ≤ G_y) :
    ‖concaveQuadSubgradStep I H p z κ x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * κ * (concaveQuadEnv H p r y - concaveQuadEnv H p r x) +
        2 * κ ^ 2 * G_y ^ 2 := by
  have hpiece := norm_concaveQuadSubgradStep_sub_sq_le_piece p r x (hH z) hy hκ_nonneg (hκ_op z)
  have hgap :
      2 * κ * (concaveQuadEnv H p r y - concaveQuadEnv H p r x) ≤
        2 * κ * (concaveQuadPiece (H z) (p z) (r z) y - concaveQuadPiece (H z) (p z) (r z) x) := by
    rw [hz]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (concaveQuadEnv_le_piece H p r z y) _) (mul_nonneg zero_le_two hκ_nonneg)
  have hgrad_sq : ‖concaveQuadGrad (H z) (p z) y‖ ^ 2 ≤ G_y ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hG z)) |>.mpr (hG z)
  have hrem := mul_le_mul_of_nonneg_left hgrad_sq (mul_nonneg zero_le_two (sq_nonneg κ))
  linarith

/-- **Eventual active-piece supremum identity**: if `concaveQuadEnv H p r` is bounded above on
`partialOrthant I` and a diminishing step-size trajectory eventually remains in `partialOrthant I`
while stepping along a single active piece `zStar`, then the piece `zStar` is bounded above on
`partialOrthant I` with the same supremum as `concaveQuadEnv H p r`. -/
theorem sSup_concaveQuadPiece_eq_sSup_concaveQuadEnv_of_eventually_step {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {κ : ℕ → ℝ} {zStar : α} {T₀ : ℕ}
    (hκ : IsDiminishingStepSize κ) (hH : IsSymmPosSemidef (H zStar))
    (hbdd : BddAbove (concaveQuadEnv H p r '' partialOrthant I))
    (htraj : ∀ t ≥ T₀,
      x t ∈ partialOrthant I ∧
        concaveQuadPiece (H zStar) (p zStar) (r zStar) (x t) = concaveQuadEnv H p r (x t) ∧
        x (t + 1) = concaveQuadSubgradStep I H p zStar (κ t) (x t)) :
    BddAbove (concaveQuadPiece (H zStar) (p zStar) (r zStar) '' partialOrthant I) ∧
      sSup (concaveQuadPiece (H zStar) (p zStar) (r zStar) '' partialOrthant I) =
        sSup (concaveQuadEnv H p r '' partialOrthant I) := by
  let fStar : ℝ := sSup (concaveQuadEnv H p r '' partialOrthant I)
  have hle_all : ∀ y ∈ partialOrthant I,
      concaveQuadPiece (H zStar) (p zStar) (r zStar) y ≤ fStar := by
    refine forall_concaveQuadPiece_le_of_eventually_step hκ hH
      (fun t ht ↦ (htraj t ht).2.2) fun t ht ↦ ?_
    obtain ⟨hx_mem, hz_eq, _⟩ := htraj t ht
    exact hz_eq.trans_le (le_csSup hbdd ⟨x t, hx_mem, rfl⟩)
  have hbdd_piece : BddAbove (concaveQuadPiece (H zStar) (p zStar) (r zStar) '' partialOrthant I) :=
    ⟨fStar, by rintro _ ⟨y, hy, rfl⟩; exact hle_all y hy⟩
  refine ⟨hbdd_piece, le_antisymm ?_ ?_⟩
  · refine csSup_le ((nonempty_partialOrthant I).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hle_all y hy
  · refine csSup_le ((nonempty_partialOrthant I).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (concaveQuadEnv_le_piece H p r zStar y).trans (le_csSup hbdd_piece ⟨y, hy, rfl⟩)

end LyapunovEnvelope

/-! ### Global convergence under linear factorization with compact superlevel sets -/

section LinearFactorConvergence

private lemma exists_gap_pos_of_compact_superlevel {μ : Type*} [Fintype μ]
    {Y : Set (EuclideanSpace ℝ μ)} {g : EuclideanSpace ℝ μ → ℝ} {fStar : ℝ}
    (hg_cont : ContinuousOn g Y) (hg_le : ∀ y ∈ Y, g y ≤ fStar)
    (hcomp : ∀ M : ℝ, IsCompact {y ∈ Y | M ≤ g y}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ y ∈ Y, fStar - g y < ε →
      Metric.infDist y {y' ∈ Y | fStar ≤ g y'} < δ := by
  let Ω_Y : Set (EuclideanSpace ℝ μ) := {y' ∈ Y | fStar ≤ g y'}
  let D : Set (EuclideanSpace ℝ μ) := {y ∈ Y | fStar - 1 ≤ g y} ∩ {y | δ ≤ Metric.infDist y Ω_Y}
  have hD_comp : IsCompact D := (hcomp (fStar - 1)).inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt Ω_Y))
  by_cases hD_ne : D.Nonempty
  · obtain ⟨y₁, hy₁_D, hy₁_max⟩ := hD_comp.exists_isMaxOn hD_ne (hg_cont.mono fun _ hy ↦ hy.1.1)
    have hy₁_lt : g y₁ < fStar := by
      refine lt_of_le_of_ne (hg_le y₁ hy₁_D.1.1) fun heq ↦ ?_
      have hzero : Metric.infDist y₁ Ω_Y = 0 := Metric.infDist_zero_of_mem ⟨hy₁_D.1.1, heq.symm.le⟩
      have hge : δ ≤ Metric.infDist y₁ Ω_Y := hy₁_D.2
      linarith
    refine ⟨min 1 (fStar - g y₁), lt_min zero_lt_one (sub_pos.mpr hy₁_lt), fun y hy hgap ↦ ?_⟩
    by_contra hnot_lt
    have hlt1 := hgap.trans_le (min_le_left 1 (fStar - g y₁))
    have hlt2 := hgap.trans_le (min_le_right 1 (fStar - g y₁))
    have hy_D : y ∈ D := ⟨⟨hy, by linarith⟩, not_lt.mp hnot_lt⟩
    have hle_y₁ : g y ≤ g y₁ := hy₁_max hy_D
    linarith
  · refine ⟨1, zero_lt_one, fun y hy hgap ↦ ?_⟩
    by_contra hnot_lt
    exact hD_ne ⟨y, ⟨hy, by linarith⟩, not_lt.mp hnot_lt⟩

variable {ι μ α : Type*} [Fintype ι] [Fintype μ] [Fintype α] [Nonempty α]

/-- **Global optimal-set distance and objective convergence under linear factorization**: suppose
every `H z` is self-adjoint and positive semidefinite, `κ` is a diminishing non-summable step-size
schedule, `concaveQuadEnv H p r` factors on `partialOrthant I` as `g ∘ T` for a linear map
`T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ μ` and a function `g` continuous on
`T '' partialOrthant I` with compact superlevel sets `{y ∈ T '' partialOrthant I | M ≤ g y}` and
bounded piece gradients on `T`-norm balls, and `(x t)` is a tail projected subgradient trajectory.
Then `concaveQuadEnv H p r` attains its maximum `fStar` on `partialOrthant I`, the maximizer set
`Ω = {w ∈ partialOrthant I | concaveQuadEnv H p r w = fStar}` is nonempty,
`Metric.infDist (x t) Ω → 0`, and `concaveQuadEnv H p r (x t) → fStar`. -/
theorem tendsto_infDist_and_concaveQuadEnv_of_linear_factor {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)}
    {p : α → EuclideanSpace ℝ ι} {r : α → ℝ}
    {κ : ℕ → ℝ} {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ μ}
    {g : EuclideanSpace ℝ μ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {z : ℕ → α} {T₀ : ℕ}
    (hH : ∀ z', IsSymmPosSemidef (H z')) (hκ : IsDiminishingStepSize κ)
    (hg_cont : ContinuousOn g (T '' partialOrthant I))
    (hfac : ∀ w ∈ partialOrthant I, concaveQuadEnv H p r w = g (T w))
    (hcomp : ∀ M : ℝ, IsCompact {y ∈ T '' partialOrthant I | M ≤ g y})
    (hgrad_bdd : ∀ R : ℝ, ∃ G ≥ 0, ∀ w ∈ partialOrthant I, ‖T w‖ ≤ R →
      ∀ z' : α, ‖concaveQuadGrad (H z') (p z') w‖ ≤ G)
    (htraj : ∀ t ≥ T₀,
      x t ∈ partialOrthant I ∧
        concaveQuadPiece (H (z t)) (p (z t)) (r (z t)) (x t) = concaveQuadEnv H p r (x t) ∧
        x (t + 1) = concaveQuadSubgradStep I H p (z t) (κ t) (x t)) :
    ∃ fStar : ℝ,
      IsGreatest (concaveQuadEnv H p r '' partialOrthant I) fStar ∧
        {w ∈ partialOrthant I | concaveQuadEnv H p r w = fStar}.Nonempty ∧
        Tendsto (fun t ↦ Metric.infDist (x t)
          {w ∈ partialOrthant I | concaveQuadEnv H p r w = fStar}) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ concaveQuadEnv H p r (x t)) atTop (𝓝 fStar) := by
  let S₀ : Set (EuclideanSpace ℝ μ) := {y ∈ T '' partialOrthant I | g (T 0) ≤ g y}
  have hS₀_ne : S₀.Nonempty := ⟨T 0, ⟨0, zero_mem_partialOrthant I, rfl⟩, le_rfl⟩
  obtain ⟨yStar, hyStar_S₀, hyStar_max⟩ :=
    (hcomp (g (T 0))).exists_isMaxOn hS₀_ne (hg_cont.mono fun _ hy ↦ hy.1)
  let fStar : ℝ := g yStar
  have hg_le_fStar : ∀ y ∈ T '' partialOrthant I, g y ≤ fStar := fun y hy ↦
    if hge : g (T 0) ≤ g y then hyStar_max ⟨hy, hge⟩ else (lt_of_not_ge hge).le.trans hyStar_S₀.2
  have henv_le_fStar : ∀ w ∈ partialOrthant I, concaveQuadEnv H p r w ≤ fStar := fun w hw ↦
    (hfac w hw).trans_le (hg_le_fStar (T w) ⟨w, hw, rfl⟩)
  have hGreatest : IsGreatest (concaveQuadEnv H p r '' partialOrthant I) fStar := by
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := hyStar_S₀.1
    refine ⟨⟨w₀, hw₀, by rw [hfac w₀ hw₀, hw₀_eq]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact henv_le_fStar w hw
  let Ω_Y : Set (EuclideanSpace ℝ μ) := {y ∈ T '' partialOrthant I | fStar ≤ g y}
  let Ω : Set (EuclideanSpace ℝ ι) := {w ∈ partialOrthant I | concaveQuadEnv H p r w = fStar}
  have hΩ_eq_super : Ω = {w ∈ partialOrthant I | fStar ≤ concaveQuadEnv H p r w} := by
    ext w
    simp only [Ω, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hw, heq⟩ ↦ ⟨hw, heq.ge⟩,
      fun ⟨hw, hge⟩ ↦ ⟨hw, le_antisymm (henv_le_fStar w hw) hge⟩⟩
  have hΩ_eq_pre : Ω = partialOrthant I ∩ T ⁻¹' Ω_Y := by
    ext w
    rw [hΩ_eq_super]
    simp only [Ω_Y, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨hw, hge⟩ ↦ ⟨hw, ⟨w, hw, rfl⟩, (hfac w hw) ▸ hge⟩,
      fun ⟨hw, _, hge⟩ ↦ ⟨hw, (hfac w hw).symm ▸ hge⟩⟩
  obtain ⟨R₀, hR₀_sub⟩ := (hcomp fStar).isBounded.subset_closedBall (0 : EuclideanSpace ℝ μ)
  have hΩ_Y_norm : ∀ y ∈ Ω_Y, ‖y‖ ≤ R₀ := fun y hy ↦ by
    simpa [mem_closedBall, dist_zero_right] using hR₀_sub hy
  obtain ⟨K, hK_pos, hHoff_all⟩ := exists_infDist_preimage_le_partialOrthant I T
  obtain ⟨hΩ_pre_ne, hHoff⟩ := hHoff_all Ω_Y ⟨yStar, hyStar_S₀.1, le_rfl⟩ (fun _ hy ↦ hy.1)
  have hΩ_ne : Ω.Nonempty := hΩ_eq_pre ▸ hΩ_pre_ne
  have hΩ_closed : IsClosed Ω := by
    rw [hΩ_eq_super]
    exact (isClosed_partialOrthant I).inter
      (isClosed_le continuous_const (continuous_concaveQuadEnv H p r))
  have hΩ_conv : Convex ℝ Ω := by
    rw [hΩ_eq_super]
    rintro u ⟨hu_orth, hu_ge⟩ v ⟨hv_orth, hv_ge⟩ a b ha hb hab
    refine ⟨convex_partialOrthant I hu_orth hv_orth ha hb hab, ?_⟩
    have hconc := (concaveOn_concaveQuadEnv hH p r).2 (mem_univ u) (mem_univ v) ha hb hab
    simp only [smul_eq_mul] at hconc
    have h1 : a * fStar + b * fStar = fStar := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hu_ge ha, mul_le_mul_of_nonneg_left hv_ge hb]
  have hex_proj : ∀ w : EuclideanSpace ℝ ι, ∃ wStar ∈ Ω, ‖w - wStar‖ = Metric.infDist w Ω := by
    intro w
    obtain ⟨wStar, hwStar, hmin⟩ :=
      exists_norm_eq_iInf_of_complete_convex hΩ_ne hΩ_closed.isComplete hΩ_conv w
    exact ⟨wStar, hwStar, by simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hmin⟩
  have hT_ball : ∀ w wStar : EuclideanSpace ℝ ι, ∀ rad : ℝ,
      wStar ∈ Ω → ‖w - wStar‖ ≤ rad → ‖T w‖ ≤ R₀ + ‖T.toContinuousLinearMap‖ * rad := by
    intro w wStar rad hwStar hrad
    have hw_pre : wStar ∈ partialOrthant I ∩ T ⁻¹' Ω_Y := hΩ_eq_pre ▸ hwStar
    calc ‖T w‖ = ‖T wStar + T.toContinuousLinearMap (w - wStar)‖ := by
          congr 1; change T w = T wStar + T (w - wStar); rw [← map_add, add_sub_cancel]
      _ ≤ ‖T wStar‖ + ‖T.toContinuousLinearMap (w - wStar)‖ := norm_add_le _ _
      _ ≤ R₀ + ‖T.toContinuousLinearMap‖ * ‖w - wStar‖ :=
          add_le_add (hΩ_Y_norm (T wStar) hw_pre.2) (T.toContinuousLinearMap.le_opNorm _)
      _ ≤ R₀ + ‖T.toContinuousLinearMap‖ * rad :=
          add_le_add_right (mul_le_mul_of_nonneg_left hrad (norm_nonneg _)) _
  obtain ⟨GStar, _, hGStar_bdd⟩ := hgrad_bdd R₀
  have hGStar_Ω : ∀ wStar ∈ Ω, ∀ z' : α, ‖concaveQuadGrad (H z') (p z') wStar‖ ≤ GStar := by
    intro wStar hwStar z'
    have hw_pre : wStar ∈ partialOrthant I ∩ T ⁻¹' Ω_Y := hΩ_eq_pre ▸ hwStar
    exact hGStar_bdd wStar hw_pre.1 (hΩ_Y_norm (T wStar) hw_pre.2) z'
  let M_H : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z' ↦ ‖(H z').toContinuousLinearMap‖)
  have hlim_op : Tendsto (fun t ↦ 2 * κ t * M_H) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hκ.tendsto_zero.const_mul 2).mul_const M_H
  have hev_op : ∀ᶠ t in atTop, 2 * κ t * M_H ≤ 1 := by
    filter_upwards [hlim_op.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  obtain ⟨T₁, hT₁⟩ := (eventually_ge_atTop T₀ |>.and hev_op).exists_forall_of_atTop
  have hκ_op_T₁ : ∀ t ≥ T₁, ∀ z' : α, 2 * κ t * ‖(H z').toContinuousLinearMap‖ ≤ 1 := by
    intro t ht z'
    have hle : ‖(H z').toContinuousLinearMap‖ ≤ M_H :=
      Finset.le_sup' (fun u ↦ ‖(H u).toContinuousLinearMap‖) (Finset.mem_univ z')
    exact (mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two (hκ.nonneg t))).trans (hT₁ t ht).2
  have hshor := tendsto_infDist_and_val_of_subgradient_lyapunov
    (X := EuclideanSpace ℝ ι) (u := x) (Ω := Ω) (f := concaveQuadEnv H p r)
    (fStar := fStar) (B := 2 * GStar ^ 2) (κ := κ) (T₀ := T₁) hκ
    (fun t ht ↦ henv_le_fStar (x t) (htraj t (hT₁ t ht).1).1) (by positivity)
    (fun t ht ↦ by
      obtain ⟨_, hz_eq, hx_step⟩ := htraj t (hT₁ t ht).1
      obtain ⟨wStar, hwStar_Ω, hwStar_dist⟩ := hex_proj (x t)
      have hd_next : Metric.infDist (x (t + 1)) Ω ≤ ‖x (t + 1) - wStar‖ := by
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hwStar_Ω
      have hd_next_sq : (Metric.infDist (x (t + 1)) Ω) ^ 2 ≤ ‖x (t + 1) - wStar‖ ^ 2 :=
        sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _) |>.mpr hd_next
      have hstep_sq := norm_concaveQuadSubgradStep_sub_sq_le_env hH hz_eq hwStar_Ω.1
        (hκ.nonneg t) (hκ_op_T₁ t ht) (hGStar_Ω wStar hwStar_Ω)
      rw [← hx_step, hwStar_Ω.2, hwStar_dist] at hstep_sq
      linarith)
    (fun η hη ↦ by
      obtain ⟨ε, hε, hsep⟩ :=
        exists_gap_pos_of_compact_superlevel hg_cont hg_le_fStar hcomp (div_pos hη hK_pos)
      refine ⟨ε, hε, fun t ht hgap ↦ ?_⟩
      have hx_orth : x t ∈ partialOrthant I := (htraj t (hT₁ t ht).1).1
      have hHoff_xt : Metric.infDist (x t) Ω ≤ K * Metric.infDist (T (x t)) Ω_Y := by
        rw [hΩ_eq_pre]; exact hHoff (x t) hx_orth
      have hlt_Y : Metric.infDist (T (x t)) Ω_Y < η / K :=
        hsep (T (x t)) ⟨x t, hx_orth, rfl⟩ ((hfac (x t) hx_orth) ▸ hgap)
      exact hHoff_xt.trans_lt ((lt_div_iff₀' hK_pos).mp hlt_Y))
    (fun ε hε ↦ by
      obtain ⟨G_loc, hG_loc_nn, hG_loc⟩ := hgrad_bdd (R₀ + ‖T.toContinuousLinearMap‖ * 1)
      let η : ℝ := min 1 (ε / (G_loc + 1))
      have hG1_pos : 0 < G_loc + 1 := by linarith
      have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε hG1_pos)
      refine ⟨η, hη_pos, fun t ht hd_le ↦ ?_⟩
      obtain ⟨hx_orth, hz_eq, _⟩ := htraj t (hT₁ t ht).1
      obtain ⟨wStar, hwStar_Ω, hwStar_dist⟩ := hex_proj (x t)
      have hnorm_le_η : ‖x t - wStar‖ ≤ η := hwStar_dist.trans_le hd_le
      have hgrad_le : ‖concaveQuadGrad (H (z t)) (p (z t)) (x t)‖ ≤ G_loc :=
        hG_loc (x t) hx_orth
          (hT_ball (x t) wStar 1 hwStar_Ω (hnorm_le_η.trans (min_le_left _ _))) (z t)
      have hsup := concaveQuadEnv_le_add_inner_grad hH hz_eq wStar
      rw [hwStar_Ω.2] at hsup
      have hinner_le : ⟪concaveQuadGrad (H (z t)) (p (z t)) (x t), wStar - x t⟫_ℝ ≤ ε := by
        calc ⟪concaveQuadGrad (H (z t)) (p (z t)) (x t), wStar - x t⟫_ℝ
            ≤ ‖concaveQuadGrad (H (z t)) (p (z t)) (x t)‖ * ‖wStar - x t‖ :=
              real_inner_le_norm _ _
          _ = ‖concaveQuadGrad (H (z t)) (p (z t)) (x t)‖ * ‖x t - wStar‖ := by rw [norm_sub_rev]
          _ ≤ G_loc * η := mul_le_mul hgrad_le hnorm_le_η (norm_nonneg _) hG_loc_nn
          _ ≤ (G_loc + 1) * (ε / (G_loc + 1)) :=
              mul_le_mul (by linarith) (min_le_right _ _) hη_pos.le hG1_pos.le
          _ = ε := mul_div_cancel₀ ε hG1_pos.ne'
      linarith)
    (fun η _ ↦ by
      obtain ⟨G_step, hG_step_nn, hG_step⟩ := hgrad_bdd (R₀ + ‖T.toContinuousLinearMap‖ * η)
      refine ⟨G_step, hG_step_nn, fun t ht hd_le ↦ ?_⟩
      obtain ⟨hx_orth, _, hx_step⟩ := htraj t (hT₁ t ht).1
      obtain ⟨wStar, hwStar_Ω, hwStar_dist⟩ := hex_proj (x t)
      have hgrad_le : ‖concaveQuadGrad (H (z t)) (p (z t)) (x t)‖ ≤ G_step :=
        hG_step (x t) hx_orth (hT_ball (x t) wStar η hwStar_Ω (hwStar_dist.trans_le hd_le)) (z t)
      rw [dist_eq_norm, hx_step, concaveQuadSubgradStep_def]
      calc ‖orthantProj I (x t + κ t • concaveQuadGrad (H (z t)) (p (z t)) (x t)) - x t‖
          ≤ ‖(x t + κ t • concaveQuadGrad (H (z t)) (p (z t)) (x t)) - x t‖ :=
            norm_orthantProj_sub_of_mem_le _ hx_orth
        _ = κ t * ‖concaveQuadGrad (H (z t)) (p (z t)) (x t)‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hκ.nonneg t)]
        _ ≤ κ t * G_step := mul_le_mul_of_nonneg_left hgrad_le (hκ.nonneg t))
  exact ⟨fStar, hGreatest, hΩ_ne, hshor.1, hshor.2⟩

/-- **Global objective convergence under linear factorization with compact superlevel sets**: under
the hypotheses of `tendsto_infDist_and_concaveQuadEnv_of_linear_factor`, `concaveQuadEnv H p r`
attains a greatest value `fStar` on `partialOrthant I` and `concaveQuadEnv H p r (x t) → fStar`. -/
theorem tendsto_concaveQuadEnv_of_linear_factor {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)} {p : α → EuclideanSpace ℝ ι}
    {r : α → ℝ} {κ : ℕ → ℝ} {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ μ}
    {g : EuclideanSpace ℝ μ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {z : ℕ → α} {T₀ : ℕ}
    (hH : ∀ z', IsSymmPosSemidef (H z')) (hκ : IsDiminishingStepSize κ)
    (hg_cont : ContinuousOn g (T '' partialOrthant I))
    (hfac : ∀ w ∈ partialOrthant I, concaveQuadEnv H p r w = g (T w))
    (hcomp : ∀ M : ℝ, IsCompact {y ∈ T '' partialOrthant I | M ≤ g y})
    (hgrad_bdd : ∀ R : ℝ, ∃ G ≥ 0, ∀ w ∈ partialOrthant I, ‖T w‖ ≤ R →
      ∀ z' : α, ‖concaveQuadGrad (H z') (p z') w‖ ≤ G)
    (htraj : ∀ t ≥ T₀, x t ∈ partialOrthant I ∧
      concaveQuadPiece (H (z t)) (p (z t)) (r (z t)) (x t) = concaveQuadEnv H p r (x t) ∧
      x (t + 1) = concaveQuadSubgradStep I H p (z t) (κ t) (x t)) :
    ∃ fStar : ℝ, IsGreatest (concaveQuadEnv H p r '' partialOrthant I) fStar ∧
      Tendsto (fun t ↦ concaveQuadEnv H p r (x t)) atTop (𝓝 fStar) := by
  obtain ⟨fStar, hGreatest, _, _, hlim⟩ :=
    tendsto_infDist_and_concaveQuadEnv_of_linear_factor hH hκ hg_cont hfac hcomp hgrad_bdd htraj
  exact ⟨fStar, hGreatest, hlim⟩

/-- Supremum (`sSup`) formulation of `tendsto_concaveQuadEnv_of_linear_factor`: the envelope image
`concaveQuadEnv H p r '' partialOrthant I` is bounded above and the iterate values converge to
`sSup (concaveQuadEnv H p r '' partialOrthant I)`. -/
theorem tendsto_sSup_concaveQuadEnv_of_linear_factor {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)} {p : α → EuclideanSpace ℝ ι}
    {r : α → ℝ} {κ : ℕ → ℝ} {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ μ}
    {g : EuclideanSpace ℝ μ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {z : ℕ → α} {T₀ : ℕ}
    (hH : ∀ z', IsSymmPosSemidef (H z')) (hκ : IsDiminishingStepSize κ)
    (hg_cont : ContinuousOn g (T '' partialOrthant I))
    (hfac : ∀ w ∈ partialOrthant I, concaveQuadEnv H p r w = g (T w))
    (hcomp : ∀ M : ℝ, IsCompact {y ∈ T '' partialOrthant I | M ≤ g y})
    (hgrad_bdd : ∀ R : ℝ, ∃ G ≥ 0, ∀ w ∈ partialOrthant I, ‖T w‖ ≤ R →
      ∀ z' : α, ‖concaveQuadGrad (H z') (p z') w‖ ≤ G)
    (htraj : ∀ t ≥ T₀, x t ∈ partialOrthant I ∧
      concaveQuadPiece (H (z t)) (p (z t)) (r (z t)) (x t) = concaveQuadEnv H p r (x t) ∧
      x (t + 1) = concaveQuadSubgradStep I H p (z t) (κ t) (x t)) :
    BddAbove (concaveQuadEnv H p r '' partialOrthant I) ∧
      Tendsto (fun t ↦ concaveQuadEnv H p r (x t)) atTop
        (𝓝 (sSup (concaveQuadEnv H p r '' partialOrthant I))) := by
  obtain ⟨fStar, hGreatest, hlim⟩ :=
    tendsto_concaveQuadEnv_of_linear_factor hH hκ hg_cont hfac hcomp hgrad_bdd htraj
  exact ⟨hGreatest.bddAbove, hGreatest.csSup_eq.symm ▸ hlim⟩

/-- Specialization of `tendsto_concaveQuadEnv_of_linear_factor` to the canonical trajectory
`concaveQuadSubgradTraj I H p sel κ x₀` associated with an active-piece selector `sel` on
`partialOrthant I`. -/
theorem tendsto_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)} {p : α → EuclideanSpace ℝ ι}
    {r : α → ℝ} {sel : EuclideanSpace ℝ ι → α} {κ : ℕ → ℝ}
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ μ} {g : EuclideanSpace ℝ μ → ℝ}
    (x₀ : EuclideanSpace ℝ ι) (hH : ∀ z', IsSymmPosSemidef (H z')) (hκ : IsDiminishingStepSize κ)
    (hsel : ∀ w ∈ partialOrthant I,
      concaveQuadPiece (H (sel w)) (p (sel w)) (r (sel w)) w = concaveQuadEnv H p r w)
    (hg_cont : ContinuousOn g (T '' partialOrthant I))
    (hfac : ∀ w ∈ partialOrthant I, concaveQuadEnv H p r w = g (T w))
    (hcomp : ∀ M : ℝ, IsCompact {y ∈ T '' partialOrthant I | M ≤ g y})
    (hgrad_bdd : ∀ R : ℝ, ∃ G ≥ 0, ∀ w ∈ partialOrthant I, ‖T w‖ ≤ R →
      ∀ z' : α, ‖concaveQuadGrad (H z') (p z') w‖ ≤ G) :
    ∃ fStar : ℝ, IsGreatest (concaveQuadEnv H p r '' partialOrthant I) fStar ∧
      Tendsto (fun t ↦ concaveQuadEnv H p r (concaveQuadSubgradTraj I H p sel κ x₀ t))
        atTop (𝓝 fStar) :=
  tendsto_concaveQuadEnv_of_linear_factor hH hκ hg_cont hfac hcomp hgrad_bdd
    (T₀ := 0) (z := fun t ↦ sel (concaveQuadSubgradTraj I H p sel κ x₀ t)) fun t _ ↦
      ⟨concaveQuadSubgradTraj_mem I H p sel κ x₀ t,
        hsel _ (concaveQuadSubgradTraj_mem I H p sel κ x₀ t),
        concaveQuadSubgradTraj_succ I H p sel κ x₀ t⟩

/-- Supremum (`sSup`) formulation of
`tendsto_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor` for
`concaveQuadSubgradTraj I H p sel κ x₀`. -/
theorem tendsto_sSup_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor {I : Set ι}
    {H : α → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)} {p : α → EuclideanSpace ℝ ι}
    {r : α → ℝ} {sel : EuclideanSpace ℝ ι → α} {κ : ℕ → ℝ}
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ μ} {g : EuclideanSpace ℝ μ → ℝ}
    (x₀ : EuclideanSpace ℝ ι) (hH : ∀ z', IsSymmPosSemidef (H z')) (hκ : IsDiminishingStepSize κ)
    (hsel : ∀ w ∈ partialOrthant I,
      concaveQuadPiece (H (sel w)) (p (sel w)) (r (sel w)) w = concaveQuadEnv H p r w)
    (hg_cont : ContinuousOn g (T '' partialOrthant I))
    (hfac : ∀ w ∈ partialOrthant I, concaveQuadEnv H p r w = g (T w))
    (hcomp : ∀ M : ℝ, IsCompact {y ∈ T '' partialOrthant I | M ≤ g y})
    (hgrad_bdd : ∀ R : ℝ, ∃ G ≥ 0, ∀ w ∈ partialOrthant I, ‖T w‖ ≤ R →
      ∀ z' : α, ‖concaveQuadGrad (H z') (p z') w‖ ≤ G) :
    BddAbove (concaveQuadEnv H p r '' partialOrthant I) ∧
      Tendsto (fun t ↦ concaveQuadEnv H p r (concaveQuadSubgradTraj I H p sel κ x₀ t)) atTop
        (𝓝 (sSup (concaveQuadEnv H p r '' partialOrthant I))) := by
  obtain ⟨fStar, hGreatest, hlim⟩ :=
    tendsto_concaveQuadEnv_concaveQuadSubgradTraj_of_linear_factor x₀ hH hκ hsel hg_cont hfac hcomp
      hgrad_bdd
  exact ⟨hGreatest.bddAbove, hGreatest.csSup_eq.symm ▸ hlim⟩

end LinearFactorConvergence

/-! ### Concrete nonsmooth kinked piecewise-quadratic witness and active-piece switching -/

section Witness

/-- Identity Hessians `H_0 = H_1 = id` for the two-piece kinked quadratic witness on
`EuclideanSpace ℝ (Fin 1)`. -/
def kinkQuadH : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  fun _ ↦ LinearMap.id

theorem kinkQuadH_def (z : Fin 2) : kinkQuadH z = LinearMap.id := by rfl

@[simp, grind =]
theorem kinkQuadH_apply (z : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : kinkQuadH z x = x := by rfl

/-- Linear-term vectors `p_0 = (2)` and `p_1 = (0)` for the two-piece kinked quadratic witness on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def kinkQuadP : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  | 1 => 0

theorem kinkQuadP_def (z : Fin 2) :
    kinkQuadP z = match z with | 0 => WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) | 1 => 0 := by
  rfl

@[simp, grind =]
theorem kinkQuadP_zero_ofLp (i : Fin 1) : (kinkQuadP 0).ofLp i = 2 := by rfl

@[simp, grind =]
theorem kinkQuadP_one : kinkQuadP 1 = 0 := by rfl

/-- Constant offsets `r_0 = -1` and `r_1 = 1` for the two-piece kinked quadratic witness on
`EuclideanSpace ℝ (Fin 1)`. -/
def kinkQuadR : Fin 2 → ℝ
  | 0 => -1
  | 1 => 1

theorem kinkQuadR_def (z : Fin 2) : kinkQuadR z = match z with | 0 => -1 | 1 => 1 := by rfl

@[simp, grind =]
theorem kinkQuadR_zero : kinkQuadR 0 = -1 := by rfl

@[simp, grind =]
theorem kinkQuadR_one : kinkQuadR 1 = 1 := by rfl

/-- Canonical active-piece selector for `(kinkQuadH, kinkQuadP, kinkQuadR)`: selects piece `0` when
`x_0 ≤ 1` and piece `1` when `1 < x_0`. -/
noncomputable def kinkQuadSel (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 :=
  have := Classical.propDecidable (x.ofLp 0 ≤ 1)
  if x.ofLp 0 ≤ 1 then 0 else 1

theorem kinkQuadSel_def (x : EuclideanSpace ℝ (Fin 1)) :
    kinkQuadSel x =
      (have := Classical.propDecidable (x.ofLp 0 ≤ 1); if x.ofLp 0 ≤ 1 then 0 else 1) := by
  rfl

@[simp, grind =]
theorem kinkQuadSel_of_le {x : EuclideanSpace ℝ (Fin 1)} (hx : x.ofLp 0 ≤ 1) :
    kinkQuadSel x = 0 := by
  classical
  simp [kinkQuadSel_def, hx]

@[simp, grind =]
theorem kinkQuadSel_of_gt {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < x.ofLp 0) :
    kinkQuadSel x = 1 := by
  classical
  simp [kinkQuadSel_def, not_le.mpr hx]

/-- Unique maximizer `xStar = (1)` of the kinked piecewise-quadratic witness on `[0, ∞)`. -/
noncomputable def kinkQuadOpt : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

theorem kinkQuadOpt_def : kinkQuadOpt = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem kinkQuadOpt_ofLp (i : Fin 1) : kinkQuadOpt.ofLp i = 1 := by rfl

/-- Both Hessians of `kinkQuadH` are self-adjoint and positive semidefinite. -/
theorem isSymmPosSemidef_kinkQuadH (z : Fin 2) : IsSymmPosSemidef (kinkQuadH z) :=
  isSymmPosSemidef_id

private lemma kinkQuadPiece_zero_eq (x : EuclideanSpace ℝ (Fin 1)) :
    concaveQuadPiece (kinkQuadH 0) (kinkQuadP 0) (kinkQuadR 0) x =
      -(1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + 2 * x.ofLp 0 - 1 := by
  rw [concaveQuadPiece_def, kinkQuadH_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial, kinkQuadP_zero_ofLp, kinkQuadR_zero]
  ring

private lemma kinkQuadPiece_one_eq (x : EuclideanSpace ℝ (Fin 1)) :
    concaveQuadPiece (kinkQuadH 1) (kinkQuadP 1) (kinkQuadR 1) x =
      -(1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + 1 := by
  rw [concaveQuadPiece_def, kinkQuadH_apply, kinkQuadP_one, inner_zero_left, PiLp.inner_apply,
    Fin.sum_univ_one, kinkQuadR_one]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Closed-form expression for the two-piece kinked quadratic envelope on
`EuclideanSpace ℝ (Fin 1)`:
`concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR x = 1 / 2 - |x_0 - 1| - (1 / 2) * (x_0 - 1) ^ 2`. -/
theorem kinkQuadEnv_eq (x : EuclideanSpace ℝ (Fin 1)) :
    concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR x =
      1 / 2 - |x.ofLp 0 - 1| - (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 := by
  have hmin : concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR x =
      min (concaveQuadPiece (kinkQuadH 0) (kinkQuadP 0) (kinkQuadR 0) x)
        (concaveQuadPiece (kinkQuadH 1) (kinkQuadP 1) (kinkQuadR 1) x) := by
    refine le_antisymm
      (le_min (concaveQuadEnv_le_piece _ _ _ 0 x) (concaveQuadEnv_le_piece _ _ _ 1 x))
      (le_concaveQuadEnv_iff.mpr fun z ↦ ?_)
    fin_cases z
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [hmin, kinkQuadPiece_zero_eq, kinkQuadPiece_one_eq]
  rcases le_total (x.ofLp 0) 1 with hx | hx
  · rw [min_eq_left (by linarith), abs_of_nonpos (sub_nonpos.mpr hx)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hx)]; ring

/-- The selector `kinkQuadSel` attains `concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR` everywhere on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem kinkQuadPiece_kinkQuadSel_eq (x : EuclideanSpace ℝ (Fin 1)) :
    concaveQuadPiece (kinkQuadH (kinkQuadSel x)) (kinkQuadP (kinkQuadSel x))
      (kinkQuadR (kinkQuadSel x)) x =
      concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR x := by
  rw [kinkQuadEnv_eq]
  rcases le_or_gt (x.ofLp 0) 1 with hx | hx
  · rw [kinkQuadSel_of_le hx, kinkQuadPiece_zero_eq, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
  · rw [kinkQuadSel_of_gt hx, kinkQuadPiece_one_eq, abs_of_nonneg (sub_nonneg.mpr hx.le)]; ring

/-- `kinkQuadOpt` is the unique global maximizer of `concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR`
on `partialOrthant Set.univ` with optimal value `1 / 2`. -/
theorem isGreatest_kinkQuadEnv_partialOrthant :
    IsGreatest (concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR '' partialOrthant Set.univ) (1 / 2) ∧
      {w ∈ partialOrthant Set.univ |
        concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR w = 1 / 2} = {kinkQuadOpt} := by
  have hopt_mem : kinkQuadOpt ∈ partialOrthant (Set.univ : Set (Fin 1)) :=
    mem_partialOrthant_iff.mpr fun i _ ↦ by simp [kinkQuadOpt_ofLp]
  have hopt_val : concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR kinkQuadOpt = 1 / 2 := by
    rw [kinkQuadEnv_eq, kinkQuadOpt_ofLp]; norm_num
  refine ⟨⟨⟨kinkQuadOpt, hopt_mem, hopt_val⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, _, rfl⟩
    rw [kinkQuadEnv_eq]
    linarith [abs_nonneg (w.ofLp 0 - 1), sq_nonneg (w.ofLp 0 - 1)]
  · ext w
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, hw_eq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hopt_mem, hopt_val⟩⟩
    rw [kinkQuadEnv_eq] at hw_eq
    have habs0 : |w.ofLp 0 - 1| = 0 := by
      linarith [abs_nonneg (w.ofLp 0 - 1), sq_nonneg (w.ofLp 0 - 1)]
    ext i
    rw [Fin.eq_zero i, sub_eq_zero.mp (abs_eq_zero.mp habs0), kinkQuadOpt_ofLp]

/-- **Nonsmooth kink at the maximizer**: `concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR` is *not*
Fréchet differentiable at its unique maximizer `kinkQuadOpt = (1)`. -/
theorem not_differentiableAt_kinkQuadEnv_kinkQuadOpt :
    ¬ DifferentiableAt ℝ (concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR) kinkQuadOpt := by
  rintro ⟨L, hL⟩
  have hnat_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat_top
  have hright := hL.lim kinkQuadOpt (l := atTop) (c := fun n : ℕ ↦ (n : ℝ) + 1) <| by
    refine hnat_top.congr fun n ↦ ?_
    exact (Real.norm_of_nonneg (by positivity)).symm
  have hleft := hL.lim kinkQuadOpt (l := atTop) (c := fun n : ℕ ↦ -((n : ℝ) + 1)) <| by
    refine hnat_top.congr fun n ↦ ?_
    rw [norm_neg]
    exact (Real.norm_of_nonneg (by positivity)).symm
  have hright_lim : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) • (concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR
        (kinkQuadOpt + ((n : ℝ) + 1)⁻¹ • kinkQuadOpt) -
          concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR kinkQuadOpt)) atTop (𝓝 (-1)) := by
    have htarget : Tendsto (fun n : ℕ ↦ (-1 : ℝ) - (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub (hinv0.const_mul (1 / 2 : ℝ))
    refine htarget.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hofLp : (kinkQuadOpt + ((n : ℝ) + 1)⁻¹ • kinkQuadOpt).ofLp 0 = 1 + ((n : ℝ) + 1)⁻¹ := by
      change (1 : ℝ) + ((n : ℝ) + 1)⁻¹ * 1 = 1 + ((n : ℝ) + 1)⁻¹
      ring
    rw [kinkQuadEnv_eq, kinkQuadEnv_eq, hofLp, kinkQuadOpt_ofLp, add_sub_cancel_left,
      abs_of_pos (inv_pos.mpr hn), smul_eq_mul]
    field_simp [hn.ne']
    ring
  have hleft_lim : Tendsto
      (fun n : ℕ ↦ (-((n : ℝ) + 1)) • (concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR
        (kinkQuadOpt + (-((n : ℝ) + 1))⁻¹ • kinkQuadOpt) -
          concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR kinkQuadOpt)) atTop (𝓝 1) := by
    have htarget : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv0.const_mul (1 / 2 : ℝ))
    refine htarget.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hofLp :
        (kinkQuadOpt + (-((n : ℝ) + 1))⁻¹ • kinkQuadOpt).ofLp 0 = 1 - ((n : ℝ) + 1)⁻¹ := by
      change (1 : ℝ) + (-((n : ℝ) + 1))⁻¹ * 1 = 1 - ((n : ℝ) + 1)⁻¹
      rw [inv_neg, neg_mul, mul_one, sub_eq_add_neg]
    have hneg_inv : -((n : ℝ) + 1)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hn)
    rw [kinkQuadEnv_eq, kinkQuadEnv_eq, hofLp, kinkQuadOpt_ofLp,
      show (1 : ℝ) - ((n : ℝ) + 1)⁻¹ - 1 = -((n : ℝ) + 1)⁻¹ by ring,
      abs_of_neg hneg_inv, neg_neg, smul_eq_mul]
    field_simp [hn.ne']
    ring
  have h1 := tendsto_nhds_unique hright hright_lim
  have h2 := tendsto_nhds_unique hleft hleft_lim
  linarith

/-- **Strict minimax gap of the kinked piecewise-quadratic witness**: the supremum of the envelope
over `[0, ∞)` is `1 / 2`, while both individual quadratic pieces attain supremum `1` on `[0, ∞)`. -/
theorem sSup_kinkQuadEnv_lt_min_sSup_kinkQuadPiece :
    sSup (concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR '' partialOrthant Set.univ) = 1 / 2 ∧
      sSup (concaveQuadPiece (kinkQuadH 0) (kinkQuadP 0) (kinkQuadR 0) ''
        partialOrthant Set.univ) = 1 ∧
      sSup (concaveQuadPiece (kinkQuadH 1) (kinkQuadP 1) (kinkQuadR 1) ''
        partialOrthant Set.univ) = 1 ∧
      sSup (concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR '' partialOrthant Set.univ) <
        min
          (sSup (concaveQuadPiece (kinkQuadH 0) (kinkQuadP 0) (kinkQuadR 0) ''
            partialOrthant Set.univ))
          (sSup (concaveQuadPiece (kinkQuadH 1) (kinkQuadP 1) (kinkQuadR 1) ''
            partialOrthant Set.univ)) := by
  have hsSup_env := isGreatest_kinkQuadEnv_partialOrthant.1.csSup_eq
  have hGreatest0 : IsGreatest (concaveQuadPiece (kinkQuadH 0) (kinkQuadP 0) (kinkQuadR 0) ''
      partialOrthant Set.univ) 1 := by
    refine ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)),
      mem_partialOrthant_iff.mpr fun _ _ ↦ by norm_num, ?_⟩, ?_⟩
    · rw [kinkQuadPiece_zero_eq]; change -(1 / 2 : ℝ) * 2 ^ 2 + 2 * 2 - 1 = 1; norm_num
    · rintro _ ⟨w, _, rfl⟩; rw [kinkQuadPiece_zero_eq]; linarith [sq_nonneg (w.ofLp 0 - 2)]
  have hGreatest1 : IsGreatest (concaveQuadPiece (kinkQuadH 1) (kinkQuadP 1) (kinkQuadR 1) ''
      partialOrthant Set.univ) 1 := by
    refine ⟨⟨0, zero_mem_partialOrthant Set.univ, by rw [concaveQuadPiece_zero, kinkQuadR_one]⟩,
      ?_⟩
    rintro _ ⟨w, _, rfl⟩; rw [kinkQuadPiece_one_eq]; linarith [sq_nonneg (w.ofLp 0)]
  refine ⟨hsSup_env, hGreatest0.csSup_eq, hGreatest1.csSup_eq, ?_⟩
  rw [hsSup_env, hGreatest0.csSup_eq, hGreatest1.csSup_eq, min_self]
  norm_num

private lemma isCompact_superlevel_kinkQuadEnv (M : ℝ) :
    IsCompact {y ∈ (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ''
      partialOrthant Set.univ | M ≤ concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR y} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max 0 (2 - M))).of_isClosed_subset
    ?_ ?_
  · simp only [LinearMap.id_coe, image_id]
    exact (isClosed_partialOrthant Set.univ).inter
      (isClosed_le continuous_const (continuous_concaveQuadEnv _ _ _))
  · rintro y ⟨hy_im, hM⟩
    simp only [LinearMap.id_coe, image_id] at hy_im
    have hy0 : 0 ≤ y.ofLp 0 := mem_partialOrthant_iff.mp hy_im 0 (mem_univ 0)
    rw [kinkQuadEnv_eq] at hM
    have hy_le : y.ofLp 0 ≤ 2 - M := by
      linarith [sq_nonneg (y.ofLp 0 - 1), le_abs_self (y.ofLp 0 - 1)]
    have hnorm : ‖y‖ = |y.ofLp 0| := by
      rw [← Real.sqrt_sq (norm_nonneg y), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs]
    rw [mem_closedBall, dist_zero_right, hnorm, abs_of_nonneg hy0]
    exact hy_le.trans (le_max_right 0 _)

private lemma grad_bdd_kinkQuad (R : ℝ) :
    ∃ G ≥ 0, ∀ w ∈ partialOrthant (Set.univ : Set (Fin 1)),
      ‖(LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) w‖ ≤ R →
      ∀ z' : Fin 2, ‖concaveQuadGrad (kinkQuadH z') (kinkQuadP z') w‖ ≤ G := by
  refine ⟨‖kinkQuadP 0‖ + max 0 R, add_nonneg (norm_nonneg _) (le_max_left 0 R),
    fun w _ hwR z' ↦ ?_⟩
  have hwR' : ‖w‖ ≤ max 0 R := (show ‖w‖ ≤ R from hwR).trans (le_max_right 0 R)
  rw [concaveQuadGrad_apply, kinkQuadH_apply]
  fin_cases z'
  · exact (norm_sub_le _ _).trans (add_le_add_right hwR' _)
  · change ‖kinkQuadP 1 - w‖ ≤ ‖kinkQuadP 0‖ + max 0 R
    rw [kinkQuadP_one, zero_sub, norm_neg]
    exact hwR'.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- **Global convergence and mandatory active-piece switching on the kinked witness**: for every
diminishing non-summable step-size schedule `κ` and every projected subgradient trajectory `x` on
`partialOrthant Set.univ` with active indices `z : ℕ → Fin 2`, the iterates converge to
`kinkQuadOpt = (1)`, the envelope values converge to `1 / 2`, and *both* active pieces `0` and `1`
are selected infinitely often (`∃ᶠ t in atTop, z t = 0` and `∃ᶠ t in atTop, z t = 1`). -/
theorem tendsto_and_switching_kinkQuadEnv {κ : ℕ → ℝ} (hκ : IsDiminishingStepSize κ)
    {x : ℕ → EuclideanSpace ℝ (Fin 1)} {z : ℕ → Fin 2}
    (htraj : ∀ t : ℕ,
      x t ∈ partialOrthant Set.univ ∧
        concaveQuadPiece (kinkQuadH (z t)) (kinkQuadP (z t)) (kinkQuadR (z t)) (x t) =
          concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR (x t) ∧
        x (t + 1) = concaveQuadSubgradStep Set.univ kinkQuadH kinkQuadP (z t) (κ t) (x t)) :
    Tendsto x atTop (𝓝 kinkQuadOpt) ∧
      Tendsto (fun t ↦ concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR (x t)) atTop (𝓝 (1 / 2)) ∧
      (∃ᶠ t in atTop, z t = 0) ∧
      (∃ᶠ t in atTop, z t = 1) := by
  obtain ⟨fStar, hGreatest, _, hdist, hval⟩ :=
    tendsto_infDist_and_concaveQuadEnv_of_linear_factor
      (I := Set.univ) (H := kinkQuadH) (p := kinkQuadP) (r := kinkQuadR)
      (κ := κ) (T := LinearMap.id) (g := concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR)
      (x := x) (z := z) (T₀ := 0) isSymmPosSemidef_kinkQuadH hκ
      (continuous_concaveQuadEnv _ _ _).continuousOn (fun _ _ ↦ rfl)
      isCompact_superlevel_kinkQuadEnv grad_bdd_kinkQuad (fun t _ ↦ htraj t)
  have hfStar : fStar = 1 / 2 := by
    rw [← hGreatest.csSup_eq, isGreatest_kinkQuadEnv_partialOrthant.1.csSup_eq]
  subst hfStar
  rw [isGreatest_kinkQuadEnv_partialOrthant.2] at hdist
  have hx_tendsto : Tendsto x atTop (𝓝 kinkQuadOpt) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hdist.eventually (gt_mem_nhds hε)] with t ht
    simpa only [Metric.infDist_singleton] using ht
  have hno_ev : ∀ zStar : Fin 2,
      (∃ y ∈ partialOrthant (Set.univ : Set (Fin 1)),
        1 / 2 < concaveQuadPiece (kinkQuadH zStar) (kinkQuadP zStar) (kinkQuadR zStar) y) →
      ¬ ∀ᶠ t in atTop, z t = zStar := by
    rintro zStar ⟨y, hy_mem, hy_gt⟩ hev
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    have hall := forall_concaveQuadPiece_le_of_eventually_step
      (I := Set.univ) (H := kinkQuadH) (p := kinkQuadP) (r := kinkQuadR)
      (x := x) (κ := κ) (zStar := zStar) (M := 1 / 2) (T₀ := T₀)
      hκ (isSymmPosSemidef_kinkQuadH zStar)
      (fun t ht ↦ by rw [← hT₀ t ht]; exact (htraj t).2.2)
      (fun t ht ↦ by
        have h := (htraj t).2.1
        rw [hT₀ t ht] at h
        exact h.trans_le (isGreatest_kinkQuadEnv_partialOrthant.1.2 ⟨x t, (htraj t).1, rfl⟩))
    linarith [hall y hy_mem]
  have hfin2 : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u ↦ by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hx_tendsto, hval, ?_, ?_⟩
  · by_contra hnot0
    rw [Filter.not_frequently] at hnot0
    refine hno_ev 1 ⟨0, zero_mem_partialOrthant Set.univ, by
      rw [concaveQuadPiece_zero, kinkQuadR_one]; norm_num⟩ ?_
    filter_upwards [hnot0] with t ht
    exact (hfin2 (z t)).resolve_left ht
  · by_contra hnot1
    rw [Filter.not_frequently] at hnot1
    refine hno_ev 0 ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)),
      mem_partialOrthant_iff.mpr fun _ _ ↦ by norm_num, ?_⟩ ?_
    · rw [kinkQuadPiece_zero_eq]; change (1 / 2 : ℝ) < -(1 / 2 : ℝ) * 2 ^ 2 + 2 * 2 - 1; norm_num
    · filter_upwards [hnot1] with t ht
      exact (hfin2 (z t)).resolve_right ht

/-- Concrete convergence witness for `concaveQuadSubgradTraj` with the non-square-summable schedule
`sqrtStepSize 1` (`κ t = 1 / √(t + 1)`): from any starting point `x₀ : EuclideanSpace ℝ (Fin 1)`,
the trajectory converges to `kinkQuadOpt = (1)` and its envelope values converge to `1 / 2`. -/
theorem tendsto_concaveQuadSubgradTraj_kinkQuadEnv_sqrtStepSize_one
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (concaveQuadSubgradTraj Set.univ kinkQuadH kinkQuadP kinkQuadSel (sqrtStepSize 1) x₀)
      atTop (𝓝 kinkQuadOpt) ∧
      Tendsto (fun t ↦ concaveQuadEnv kinkQuadH kinkQuadP kinkQuadR
        (concaveQuadSubgradTraj Set.univ kinkQuadH kinkQuadP kinkQuadSel (sqrtStepSize 1) x₀ t))
        atTop (𝓝 (1 / 2)) := by
  have hmain := tendsto_and_switching_kinkQuadEnv (isDiminishingStepSize_sqrtStepSize one_pos)
    (x := concaveQuadSubgradTraj Set.univ kinkQuadH kinkQuadP kinkQuadSel (sqrtStepSize 1) x₀)
    (z := fun t ↦ kinkQuadSel
      (concaveQuadSubgradTraj Set.univ kinkQuadH kinkQuadP kinkQuadSel (sqrtStepSize 1) x₀ t))
    fun t ↦ ⟨concaveQuadSubgradTraj_mem _ _ _ _ _ _ t, kinkQuadPiece_kinkQuadSel_eq _,
      concaveQuadSubgradTraj_succ _ _ _ _ _ _ t⟩
  exact ⟨hmain.1, hmain.2.1⟩

end Witness

end PaperLib.Optimization
