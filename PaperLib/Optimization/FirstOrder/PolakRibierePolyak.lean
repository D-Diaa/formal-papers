/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Polak–Ribière–Polyak Conjugate Gradient Under Exact Line Search

Hilbert-space convergence theory for the Polak–Ribière–Polyak (PRP) nonlinear conjugate gradient
method under exact line search:

1. **PRP update and directional angle definitions**:
   `Optimization.prpCoeff`, `Optimization.IsPRPTrajectory`, `Optimization.dirAngleCos`, and
   `Optimization.dirAngle`, together with `_def`, `@[simp, grind =]` `_iff`, and Cauchy–Schwarz
   coefficient bounds.
2. **Exact line-search orthogonality and Powell's angle bound**:
   `Optimization.inner_grad_eq_zero_of_isExactLineSearchStep`,
   `Optimization.inner_grad_prpDir_eq_neg_norm_sq`,
   `Optimization.norm_sq_prpDir_succ`,
   `Optimization.dirAngleCos_prpDir_eq`,
   `Optimization.cos_dirAngle_prpDir`,
   `Optimization.tan_dirAngle_prpDir`, and
   `Optimization.tan_dirAngle_prpDir_le` ($\tan \theta_{n+1} \le \sec \theta_n
   \|g_{n+1} - g_n\| / \|g_n\|$).
3. **Exact line-search Zoutendijk condition and strong-convexity step decrease**:
   `Optimization.exactLineSearch_step_le`,
   `Optimization.summable_sq_inner_div_norm_sq_of_exactLineSearch`,
   `Optimization.summable_norm_grad_sq_mul_dirAngleCos_sq_of_exactLineSearch`,
   `Optimization.bddBelow_range_of_strongConvexOn_hasFDerivAt`,
   `Optimization.strongConvexOn_exactLineSearch_step_le`, and
   `Optimization.tendsto_norm_step_zero_of_strongConvexOn_exactLineSearch`.
4. **Global convergence of exact-line-search PRP**:
   `Optimization.tendsto_liminf_norm_grad_zero_of_isPRPTrajectory` and
   `Optimization.frequently_norm_grad_lt_of_isPRPTrajectory`, proving
   $\liminf_{n \to \infty} \|\nabla f(q_n)\| = 0$ on arbitrary real Hilbert spaces for
   strongly convex objectives with Lipschitz gradients.
5. **Witnesses and sharpness counterexamples**:
   exact two-step quadratic termination on `EuclideanSpace ℝ (Fin 2)`
   (`Optimization.prp_two_step_quadratic_witness`) and a strongly convex smooth counterexample
   showing that omitting the square on $\cos \theta_n$ in Zoutendijk's cosine series fails
   (`Optimization.exists_exactLineSearch_summable_not_summable_cos`).

## Main declarations

- **Core definitions**: `Optimization.prpCoeff`, `Optimization.prpCoeff_def`,
  `Optimization.prpCoeff_self`, `Optimization.prpCoeff_zero_left`,
  `Optimization.prpCoeff_zero_right`, `Optimization.abs_prpCoeff_le`,
  `Optimization.IsPRPTrajectory`, `Optimization.isPRPTrajectory_def`,
  `Optimization.isPRPTrajectory_iff`, `Optimization.dirAngleCos`, `Optimization.dirAngleCos_def`,
  `Optimization.dirAngleCos_zero_left`, `Optimization.dirAngleCos_zero_right`,
  `Optimization.abs_dirAngleCos_le_one`, `Optimization.dirAngle`, `Optimization.dirAngle_def`.
- **Orthogonality & Powell angle bound**:
  `Optimization.inner_grad_eq_zero_of_isExactLineSearchStep`,
  `Optimization.inner_grad_prpDir_eq_neg_norm_sq`,
  `Optimization.norm_sq_prpDir_succ`, `Optimization.norm_grad_le_norm_prpDir`,
  `Optimization.dirAngleCos_prpDir_eq`, `Optimization.cos_dirAngle_prpDir`,
  `Optimization.tan_dirAngle_prpDir`, `Optimization.tan_dirAngle_prpDir_le`.
- **Exact line-search Zoutendijk & strong-convexity step decay**:
  `Optimization.exactLineSearch_step_le`,
  `Optimization.summable_sq_inner_div_norm_sq_of_exactLineSearch`,
  `Optimization.norm_sq_mul_dirAngleCos_sq_eq`,
  `Optimization.summable_norm_grad_sq_mul_dirAngleCos_sq_of_exactLineSearch`,
  `Optimization.bddBelow_range_of_strongConvexOn_hasFDerivAt`,
  `Optimization.strongConvexOn_exactLineSearch_step_le`,
  `Optimization.summable_norm_step_sq_of_strongConvexOn_exactLineSearch`,
  `Optimization.tendsto_norm_step_zero_of_strongConvexOn_exactLineSearch`.
- **PRP global convergence**:
  `Optimization.frequently_norm_grad_lt_of_isPRPTrajectory`,
  `Optimization.tendsto_liminf_norm_grad_zero_of_isPRPTrajectory`.
- **Witnesses**:
  `Optimization.prp_two_step_quadratic_witness`,
  `Optimization.exists_exactLineSearch_summable_not_summable_cos`.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Optimization

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polak–Ribière–Polyak (PRP) conjugate gradient scalar parameter
`⟪gCurr, gCurr - gPrev⟫_ℝ / ‖gPrev‖ ^ 2`. (Follows totalized real division `· / 0 = 0`;
nondegeneracy bounds explicitly guard `gPrev ≠ 0`.) -/
noncomputable def prpCoeff (gPrev gCurr : E) : ℝ :=
  ⟪gCurr, gCurr - gPrev⟫_ℝ / ‖gPrev‖ ^ 2

/-- Definitional unfolding of `Optimization.prpCoeff`. -/
theorem prpCoeff_def (gPrev gCurr : E) :
    prpCoeff gPrev gCurr = ⟪gCurr, gCurr - gPrev⟫_ℝ / ‖gPrev‖ ^ 2 := rfl

@[simp, grind =]
theorem prpCoeff_self (g : E) : prpCoeff g g = 0 := by
  simp [prpCoeff_def]

@[simp, grind =]
theorem prpCoeff_zero_left (g : E) : prpCoeff 0 g = 0 := by
  simp [prpCoeff_def]

@[simp, grind =]
theorem prpCoeff_zero_right (g : E) : prpCoeff g 0 = 0 := by
  simp [prpCoeff_def]

/-- Cauchy–Schwarz upper bound on `|prpCoeff gPrev gCurr|`. -/
theorem abs_prpCoeff_le (gPrev gCurr : E) :
    |prpCoeff gPrev gCurr| ≤ ‖gCurr‖ * ‖gCurr - gPrev‖ / ‖gPrev‖ ^ 2 := by
  rw [prpCoeff_def, abs_div, abs_of_nonneg (sq_nonneg ‖gPrev‖)]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)

/-- Predicate asserting that `(q, p, β)` is a Polak–Ribière–Polyak conjugate gradient trajectory
for `f : E → ℝ` in a real Hilbert space `E` (0-indexed: `p 0 = -∇ f (q 0)`). -/
def IsPRPTrajectory [CompleteSpace E] (f : E → ℝ) (q p : ℕ → E) (β : ℕ → ℝ) : Prop :=
  (∀ n, q (n + 1) = q n + β n • p n) ∧
    p 0 = -∇ f (q 0) ∧
    ∀ n, p (n + 1) = -∇ f (q (n + 1)) + prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) • p n

/-- Definitional unfolding of `Optimization.IsPRPTrajectory`. -/
theorem isPRPTrajectory_def [CompleteSpace E] (f : E → ℝ) (q p : ℕ → E) (β : ℕ → ℝ) :
    IsPRPTrajectory f q p β =
      ((∀ n, q (n + 1) = q n + β n • p n) ∧
        p 0 = -∇ f (q 0) ∧
        ∀ n, p (n + 1) = -∇ f (q (n + 1)) + prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) • p n) :=
  rfl

@[simp, grind =]
theorem isPRPTrajectory_iff [CompleteSpace E] (f : E → ℝ) (q p : ℕ → E) (β : ℕ → ℝ) :
    IsPRPTrajectory f q p β ↔
      (∀ n, q (n + 1) = q n + β n • p n) ∧
        p 0 = -∇ f (q 0) ∧
        ∀ n, p (n + 1) = -∇ f (q (n + 1)) + prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) • p n :=
  Iff.rfl

/-- Directional cosine `-⟪g, p⟫_ℝ / (‖g‖ * ‖p‖)` between `p` and `-g`. (Follows totalized
division `· / 0 = 0`; nondegeneracy lemmas guard `g ≠ 0` and `p ≠ 0`.) -/
noncomputable def dirAngleCos (g p : E) : ℝ :=
  -⟪g, p⟫_ℝ / (‖g‖ * ‖p‖)

/-- Definitional unfolding of `Optimization.dirAngleCos`. -/
theorem dirAngleCos_def (g p : E) :
    dirAngleCos g p = -⟪g, p⟫_ℝ / (‖g‖ * ‖p‖) := rfl

@[simp, grind =]
theorem dirAngleCos_zero_left (p : E) : dirAngleCos 0 p = 0 := by
  simp [dirAngleCos_def]

@[simp, grind =]
theorem dirAngleCos_zero_right (g : E) : dirAngleCos g 0 = 0 := by
  simp [dirAngleCos_def]

/-- Cauchy–Schwarz bound `|dirAngleCos g p| ≤ 1` for all `g, p : E`. -/
theorem abs_dirAngleCos_le_one (g p : E) : |dirAngleCos g p| ≤ 1 := by
  by_cases h0 : ‖g‖ * ‖p‖ = 0
  · simp [dirAngleCos_def, h0]
  · have hpos : 0 < ‖g‖ * ‖p‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0)
    rw [dirAngleCos_def, abs_div, abs_neg, abs_of_nonneg hpos.le, div_le_one hpos]
    exact abs_real_inner_le_norm g p

/-- Angle `θ = arccos (dirAngleCos g p) ∈ [0, π]` between `p` and `-g`. -/
noncomputable def dirAngle (g p : E) : ℝ :=
  Real.arccos (dirAngleCos g p)

/-- Definitional unfolding of `Optimization.dirAngle`. -/
theorem dirAngle_def (g p : E) : dirAngle g p = Real.arccos (dirAngleCos g p) := rfl

end Definitions

section OrthogonalityAndPowell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Under exact line search along `t ↦ f (q + t • p)` at step size `β`, the gradient at
`q + β • p` is orthogonal to the search direction `p`. -/
theorem inner_grad_eq_zero_of_isExactLineSearchStep {f : E → ℝ} {q p : E} {β : ℝ}
    (hmin : IsExactLineSearchStep (fun t : ℝ ↦ f (q + t • p)) β)
    (hdiff : DifferentiableAt ℝ f (q + β • p)) :
    ⟪∇ f (q + β • p), p⟫_ℝ = 0 :=
  hasDerivAt_eq_zero_of_isExactLineSearchStep hmin (hasDerivAt_line_eq_inner_gradient hdiff)

/-- On any exact line-search PRP trajectory for a differentiable function `f`,
`⟪∇ f (q n), p n⟫_ℝ = -‖∇ f (q n)‖ ^ 2` for every `n : ℕ`. -/
theorem inner_grad_prpDir_eq_neg_norm_sq {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) :
    ∀ n : ℕ, ⟪∇ f (q n), p n⟫_ℝ = -‖∇ f (q n)‖ ^ 2
  | 0 => by
    rw [htraj.2.1, inner_neg_right, real_inner_self_eq_norm_sq]
  | n + 1 => by
    have horth : ⟪∇ f (q (n + 1)), p n⟫_ℝ = 0 := by
      rw [htraj.1 n]
      exact inner_grad_eq_zero_of_isExactLineSearchStep (hexact n) (hdiff _)
    rw [htraj.2.2 n, inner_add_right, inner_neg_right, real_inner_smul_right, horth, mul_zero,
      add_zero, real_inner_self_eq_norm_sq]

/-- Pythagorean norm identity for successive PRP search directions under exact line search:
`‖p (n + 1)‖ ^ 2 = ‖∇ f (q (n + 1))‖ ^ 2 +`
`prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) ^ 2 * ‖p n‖ ^ 2`. -/
theorem norm_sq_prpDir_succ {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) (n : ℕ) :
    ‖p (n + 1)‖ ^ 2 =
      ‖∇ f (q (n + 1))‖ ^ 2 + prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) ^ 2 * ‖p n‖ ^ 2 := by
  have horth : ⟪∇ f (q (n + 1)), p n⟫_ℝ = 0 := by
    rw [htraj.1 n]
    exact inner_grad_eq_zero_of_isExactLineSearchStep (hexact n) (hdiff _)
  rw [htraj.2.2 n, norm_add_sq_real, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_neg_left, real_inner_smul_right, horth, mul_zero, neg_zero, mul_zero, add_zero]

/-- On an exact line-search PRP trajectory, `‖∇ f (q n)‖ ≤ ‖p n‖` for all `n : ℕ`. -/
theorem norm_grad_le_norm_prpDir {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) :
    ∀ n : ℕ, ‖∇ f (q n)‖ ≤ ‖p n‖
  | 0 => by rw [htraj.2.1, norm_neg]
  | n + 1 => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_prpDir_succ htraj hdiff hexact n]
    linarith [mul_nonneg (sq_nonneg (prpCoeff (∇ f (q n)) (∇ f (q (n + 1))))) (sq_nonneg ‖p n‖)]

/-- For an exact line-search PRP trajectory with `∇ f (q n) ≠ 0`,
`dirAngleCos (∇ f (q n)) (p n) = ‖∇ f (q n)‖ / ‖p n‖`. -/
theorem dirAngleCos_prpDir_eq {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n))
    {n : ℕ} (hg : ∇ f (q n) ≠ 0) :
    dirAngleCos (∇ f (q n)) (p n) = ‖∇ f (q n)‖ / ‖p n‖ := by
  have hg_pos : 0 < ‖∇ f (q n)‖ := norm_pos_iff.mpr hg
  have hp_pos : 0 < ‖p n‖ := lt_of_lt_of_le hg_pos (norm_grad_le_norm_prpDir htraj hdiff hexact n)
  rw [dirAngleCos_def, inner_grad_prpDir_eq_neg_norm_sq htraj hdiff hexact n, neg_neg]
  field_simp [hg_pos.ne', hp_pos.ne']

/-- Cosine formula `Real.cos (dirAngle (∇ f (q n)) (p n)) = ‖∇ f (q n)‖ / ‖p n‖` when
`∇ f (q n) ≠ 0`. -/
theorem cos_dirAngle_prpDir {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n))
    {n : ℕ} (hg : ∇ f (q n) ≠ 0) :
    Real.cos (dirAngle (∇ f (q n)) (p n)) = ‖∇ f (q n)‖ / ‖p n‖ := by
  rw [dirAngle_def, dirAngleCos_prpDir_eq htraj hdiff hexact hg, Real.cos_arccos]
  · exact le_trans (by norm_num) (div_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact div_le_one_of_le₀ (norm_grad_le_norm_prpDir htraj hdiff hexact n) (norm_nonneg _)

/-- Tangent identity `Real.tan (dirAngle (∇ f (q (n + 1))) (p (n + 1))) =
|prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| * ‖p n‖ / ‖∇ f (q (n + 1))‖` when
`∇ f (q (n + 1)) ≠ 0`. -/
theorem tan_dirAngle_prpDir {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n))
    {n : ℕ} (hg : ∇ f (q (n + 1)) ≠ 0) :
    Real.tan (dirAngle (∇ f (q (n + 1))) (p (n + 1))) =
      |prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| * ‖p n‖ / ‖∇ f (q (n + 1))‖ := by
  have hg_pos : 0 < ‖∇ f (q (n + 1))‖ := norm_pos_iff.mpr hg
  have hp_pos : 0 < ‖p (n + 1)‖ :=
    lt_of_lt_of_le hg_pos (norm_grad_le_norm_prpDir htraj hdiff hexact (n + 1))
  have hcos : Real.cos (dirAngle (∇ f (q (n + 1))) (p (n + 1))) =
      ‖∇ f (q (n + 1))‖ / ‖p (n + 1)‖ := cos_dirAngle_prpDir htraj hdiff hexact hg
  have hsin : Real.sin (dirAngle (∇ f (q (n + 1))) (p (n + 1))) =
      |prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| * ‖p n‖ / ‖p (n + 1)‖ := by
    rw [dirAngle_def, Real.sin_arccos, dirAngleCos_prpDir_eq htraj hdiff hexact hg]
    have hpyth := norm_sq_prpDir_succ htraj hdiff hexact n
    have hdiff_sq :
        1 - (‖∇ f (q (n + 1))‖ / ‖p (n + 1)‖) ^ 2 =
          (|prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| * ‖p n‖ / ‖p (n + 1)‖) ^ 2 := by
      have hsq : |prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| ^ 2 =
          prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) ^ 2 := sq_abs _
      field_simp [hp_pos.ne']
      nlinarith [hpyth, hsq]
    rw [hdiff_sq, Real.sqrt_sq (by positivity)]
  rw [Real.tan_eq_sin_div_cos, hsin, hcos]
  field_simp [hg_pos.ne', hp_pos.ne']

/-- **Powell's tangent angle bound**: on an exact line-search PRP trajectory with nonzero
consecutive gradients `∇ f (q n) ≠ 0` and `∇ f (q (n + 1)) ≠ 0`,
`tan θ_{n+1} ≤ (cos θ_n)⁻¹ * (‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖)`. -/
theorem tan_dirAngle_prpDir_le {f : E → ℝ} {q p : ℕ → E} {β : ℕ → ℝ}
    (htraj : IsPRPTrajectory f q p β)
    (hdiff : ∀ x, DifferentiableAt ℝ f x)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n))
    {n : ℕ} (hgn : ∇ f (q n) ≠ 0) (hgn1 : ∇ f (q (n + 1)) ≠ 0) :
    Real.tan (dirAngle (∇ f (q (n + 1))) (p (n + 1))) ≤
      (Real.cos (dirAngle (∇ f (q n)) (p n)))⁻¹ *
        (‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖) := by
  have hg_pos : 0 < ‖∇ f (q n)‖ := norm_pos_iff.mpr hgn
  have hg1_pos : 0 < ‖∇ f (q (n + 1))‖ := norm_pos_iff.mpr hgn1
  rw [tan_dirAngle_prpDir htraj hdiff hexact hgn1, cos_dirAngle_prpDir htraj hdiff hexact hgn,
    inv_div]
  have hα := abs_prpCoeff_le (∇ f (q n)) (∇ f (q (n + 1)))
  have hmul :
      |prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| * ‖p n‖ / ‖∇ f (q (n + 1))‖ ≤
        (‖∇ f (q (n + 1))‖ * ‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖ ^ 2) *
          ‖p n‖ / ‖∇ f (q (n + 1))‖ := by
    gcongr
  refine hmul.trans_eq ?_
  field_simp [hg_pos.ne', hg1_pos.ne']

end OrthogonalityAndPowell

section ExactZoutendijkAndStepDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Single-step exact line-search decrease**: if `f` has `M`-Lipschitz gradient (`0 < M`) and
`β` is an exact line-search step along `p` from `q`, then
`⟪∇ f q, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 ≤ 2 * M * (f q - f (q + β • p))`. -/
theorem exactLineSearch_step_le {f : E → ℝ} {g : E → E} {M : ℝ} (hM : 0 < M)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) {q p : E} {β : ℝ}
    (hmin : IsExactLineSearchStep (fun t : ℝ ↦ f (q + t • p)) β) :
    ⟪g q, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 ≤ 2 * M * (f q - f (q + β • p)) := by
  by_cases hp : p = 0
  · simp [hp]
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let t : ℝ := -⟪g q, p⟫_ℝ / (M * ‖p‖ ^ 2)
    have hle_min : f (q + β • p) ≤ f (q + t • p) := hmin.le t
    have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq q (q + t • p)
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      at hquad
    have hval :
        t * ⟪g q, p⟫_ℝ + M / 2 * (t ^ 2 * ‖p‖ ^ 2) =
          -(⟪g q, p⟫_ℝ ^ 2 / (2 * M * ‖p‖ ^ 2)) := by
      dsimp only [t]
      field_simp [hM.ne', hp_pos.ne']
      ring
    have hdiff : ⟪g q, p⟫_ℝ ^ 2 / (2 * M * ‖p‖ ^ 2) ≤ f q - f (q + β • p) := by
      linarith [hquad, hval]
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * M)
    refine le_trans ?_ hmul
    field_simp [hM.ne', hp_pos.ne']
    rfl

/-- **Exact line-search Zoutendijk summability**: if `f` has `M`-Lipschitz gradient (`0 < M`) and
is bounded below along the iterates `q (n + 1) = q n + β n • p n` generated by exact line search,
then `∑ n, ⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2` converges. -/
theorem summable_sq_inner_div_norm_sq_of_exactLineSearch {f : E → ℝ} {M : ℝ} (hM : 0 < M)
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) {q p : ℕ → E} {β : ℕ → ℝ}
    (hstep : ∀ n, q (n + 1) = q n + β n • p n)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n))
    (hbdd : BddBelow (f '' Set.range q)) :
    Summable (fun n ↦ ⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2) := by
  obtain ⟨L, hL⟩ := hbdd
  refine summable_of_sum_range_le (c := 2 * M * (f (q 0) - L))
    (fun n ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun N ↦ ?_
  calc ∑ k ∈ Finset.range N, ⟪∇ f (q k), p k⟫_ℝ ^ 2 / ‖p k‖ ^ 2
      ≤ ∑ k ∈ Finset.range N, 2 * M * (f (q k) - f (q (k + 1))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hstep k]
        exact exactLineSearch_step_le hM hsmooth (hexact k)
    _ = 2 * M * ∑ k ∈ Finset.range N, (f (q k) - f (q (k + 1))) := by rw [← Finset.mul_sum]
    _ = 2 * M * (f (q 0) - f (q N)) := by rw [Finset.sum_range_sub' (fun k ↦ f (q k)) N]
    _ ≤ 2 * M * (f (q 0) - L) := by
        gcongr
        exact hL ⟨q N, ⟨N, rfl⟩, rfl⟩

omit [CompleteSpace E] in
/-- Unconditional identity `‖g‖ ^ 2 * dirAngleCos g p ^ 2 = ⟪g, p⟫_ℝ ^ 2 / ‖p‖ ^ 2`. -/
theorem norm_sq_mul_dirAngleCos_sq_eq {g p : E} :
    ‖g‖ ^ 2 * dirAngleCos g p ^ 2 = ⟪g, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
  by_cases hg : g = 0
  · simp [hg]
  · by_cases hp : p = 0
    · simp [hp]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      rw [dirAngleCos_def]
      field_simp [hg_pos.ne', hp_pos.ne']

/-- **Repaired Zoutendijk cosine-squared summability**: under the hypotheses of
`summable_sq_inner_div_norm_sq_of_exactLineSearch`,
`∑ n, ‖∇ f (q n)‖ ^ 2 * dirAngleCos (∇ f (q n)) (p n) ^ 2` converges. -/
theorem summable_norm_grad_sq_mul_dirAngleCos_sq_of_exactLineSearch {f : E → ℝ} {M : ℝ}
    (hM : 0 < M) (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) {q p : ℕ → E} {β : ℕ → ℝ}
    (hstep : ∀ n, q (n + 1) = q n + β n • p n)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n))
    (hbdd : BddBelow (f '' Set.range q)) :
    Summable (fun n ↦ ‖∇ f (q n)‖ ^ 2 * dirAngleCos (∇ f (q n)) (p n) ^ 2) := by
  simpa only [norm_sq_mul_dirAngleCos_sq_eq] using
    summable_sq_inner_div_norm_sq_of_exactLineSearch hM hsmooth hstep hexact hbdd

omit [CompleteSpace E] in
/-- Any `m`-strongly convex (`0 < m`) everywhere Fréchet-differentiable function on a real Hilbert
space is globally bounded below (`BddBelow (Set.range f)`). -/
theorem bddBelow_range_of_strongConvexOn_hasFDerivAt {f : E → ℝ} {g : E → E} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f)
    (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) :
    BddBelow (Set.range f) := by
  refine ⟨f 0 - ‖g 0‖ ^ 2 / (2 * m), ?_⟩
  rintro _ ⟨y, rfl⟩
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hd 0) y
  rw [sub_zero] at hsc
  have hcs : -‖g 0‖ * ‖y‖ ≤ ⟪g 0, y⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (g 0) y)).1]
  have hsq : 0 ≤ (m / 2) * (‖y‖ - ‖g 0‖ / m) ^ 2 := by positivity
  have hquad : -(‖g 0‖ ^ 2 / (2 * m)) ≤ -‖g 0‖ * ‖y‖ + m / 2 * ‖y‖ ^ 2 := by
    have heq : (m / 2) * (‖y‖ - ‖g 0‖ / m) ^ 2 =
        -‖g 0‖ * ‖y‖ + m / 2 * ‖y‖ ^ 2 + ‖g 0‖ ^ 2 / (2 * m) := by
      field_simp [hm.ne']
      ring
    linarith
  linarith

omit [CompleteSpace E] in
/-- **Strong-convexity exact line-search step decrease**: if `f` is `m`-strongly convex (`0 < m`)
with gradient `g` and `qNext = q + β • p` is obtained by exact line search along `p`, then
`(m / 2) * ‖qNext - q‖ ^ 2 ≤ f q - f qNext`. -/
theorem strongConvexOn_exactLineSearch_step_le {f : E → ℝ} {g : E → E} {m : ℝ}
    (hf : StrongConvexOn univ m f) (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    {q p : E} {β : ℝ} (hmin : IsExactLineSearchStep (fun t : ℝ ↦ f (q + t • p)) β) :
    (m / 2) * ‖(q + β • p) - q‖ ^ 2 ≤ f q - f (q + β • p) := by
  let qNext : E := q + β • p
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (q + t • p)) ⟪g qNext, p⟫_ℝ β := by
    have hline : HasDerivAt (fun t : ℝ ↦ q + t • p) p β := by
      simpa using ((hasDerivAt_id β).smul_const p).const_add q
    simpa [Function.comp_def] using (hd qNext).comp_hasDerivAt β hline
  have horth : ⟪g qNext, p⟫_ℝ = 0 := hasDerivAt_eq_zero_of_isExactLineSearchStep hmin hderiv
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hd qNext) q
  have hinner_zero : ⟪g qNext, q - qNext⟫_ℝ = 0 := by
    rw [show q - qNext = (-β) • p by dsimp [qNext]; rw [neg_smul]; abel,
      real_inner_smul_right, horth, mul_zero]
  rw [hinner_zero, add_zero, norm_sub_rev] at hsc
  linarith

omit [CompleteSpace E] in
/-- Under `m`-strong convexity (`0 < m`), exact line search yields summability of
`‖q (n + 1) - q n‖ ^ 2`. -/
theorem summable_norm_step_sq_of_strongConvexOn_exactLineSearch {f : E → ℝ} {g : E → E} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    {q p : ℕ → E} {β : ℕ → ℝ} (hstep : ∀ n, q (n + 1) = q n + β n • p n)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) :
    Summable (fun n ↦ ‖q (n + 1) - q n‖ ^ 2) := by
  obtain ⟨L, hL⟩ := bddBelow_range_of_strongConvexOn_hasFDerivAt hm hf hd
  refine summable_of_sum_range_le (c := (2 / m) * (f (q 0) - L))
    (fun n ↦ sq_nonneg _) fun N ↦ ?_
  have hsum : ∑ k ∈ Finset.range N, (m / 2) * ‖q (k + 1) - q k‖ ^ 2 ≤ f (q 0) - f (q N) := by
    calc ∑ k ∈ Finset.range N, (m / 2) * ‖q (k + 1) - q k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (f (q k) - f (q (k + 1))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [hstep k]
          exact strongConvexOn_exactLineSearch_step_le hf hd (hexact k)
      _ = f (q 0) - f (q N) := Finset.sum_range_sub' (fun k ↦ f (q k)) N
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / m)
  have hinv : (2 / m) * (m / 2) = 1 := by field_simp [hm.ne']
  rw [← mul_assoc, hinv, one_mul] at hmul
  have hLN : L ≤ f (q N) := hL ⟨q N, rfl⟩
  exact hmul.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hLN _) (by positivity))

omit [CompleteSpace E] in
/-- Under `m`-strong convexity (`0 < m`), exact line search forces `‖q (n + 1) - q n‖ → 0`. -/
theorem tendsto_norm_step_zero_of_strongConvexOn_exactLineSearch {f : E → ℝ} {g : E → E} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    {q p : ℕ → E} {β : ℕ → ℝ} (hstep : ∀ n, q (n + 1) = q n + β n • p n)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) :
    Tendsto (fun n ↦ ‖q (n + 1) - q n‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ‖q (n + 1) - q n‖ ^ 2) atTop (𝓝 0) :=
    (summable_norm_step_sq_of_strongConvexOn_exactLineSearch hm hf hd hstep
      hexact).tendsto_atTop_zero
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end ExactZoutendijkAndStepDecay

section PRPConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Global convergence of exact-line-search PRP (frequent-small-gradient form)**:
if `f` is `m`-strongly convex (`0 < m`) with `M`-Lipschitz gradient (`0 < M`) on a real Hilbert
space `E`, then along any exact line-search PRP trajectory `(q, p, β)` for `f`,
`∀ ε > 0, ∃ᶠ n in atTop, ‖∇ f (q n)‖ < ε`. -/
theorem frequently_norm_grad_lt_of_isPRPTrajectory {f : E → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f))
    {q p : ℕ → E} {β : ℕ → ℝ} (htraj : IsPRPTrajectory f q p β)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) :
    ∀ ε > 0, ∃ᶠ n in atTop, ‖∇ f (q n)‖ < ε := by
  have hdiff : ∀ x, DifferentiableAt ℝ f x := fun x ↦ (hsmooth.hasFDerivAt x).differentiableAt
  have hbdd : BddBelow (f '' Set.range q) :=
    (bddBelow_range_of_strongConvexOn_hasFDerivAt hm hf hsmooth.hasFDerivAt).mono
      (Set.image_subset_range f _)
  have hzout : Tendsto (fun n ↦ ⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2) atTop (𝓝 0) :=
    (summable_sq_inner_div_norm_sq_of_exactLineSearch hM hsmooth htraj.1 hexact
      hbdd).tendsto_atTop_zero
  have hstep_zero : Tendsto (fun n ↦ ‖q (n + 1) - q n‖) atTop (𝓝 0) :=
    tendsto_norm_step_zero_of_strongConvexOn_exactLineSearch hm hf hsmooth.hasFDerivAt
      htraj.1 hexact
  intro ε hε
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N₀, hN₀⟩ := hnot
  have hge : ∀ n ≥ N₀, ε ≤ ‖∇ f (q n)‖ := fun n hn ↦ le_of_not_gt (hN₀ n hn)
  have hgrad_diff_zero : Tendsto (fun n ↦ ‖∇ f (q (n + 1)) - ∇ f (q n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ hsmooth.lipschitz (q (n + 1)) (q n))
      (by simpa using hstep_zero.const_mul M)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hgrad_diff_zero) (ε / 2) (by positivity)
  let N₁ : ℕ := max N₀ N₂
  have hdiff_small : ∀ n ≥ N₁, ‖∇ f (q (n + 1)) - ∇ f (q n)‖ ≤ ε / 2 := fun n hn ↦ by
    have hlt := hN₂ n ((le_max_right N₀ N₂).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le
  let T : ℕ → ℝ := fun n ↦ ‖p n‖ / ‖∇ f (q n)‖
  have hrec : ∀ n ≥ N₁, T (n + 1) ≤ 1 + (1 / 2 : ℝ) * T n := fun n hn ↦ by
    have hg_ge : ε ≤ ‖∇ f (q n)‖ := hge n ((le_max_left N₀ N₂).trans hn)
    have hg1_ge : ε ≤ ‖∇ f (q (n + 1))‖ := hge (n + 1) ((le_max_left N₀ N₂).trans (by omega))
    have hg_pos : 0 < ‖∇ f (q n)‖ := hε.trans_le hg_ge
    have hg1_pos : 0 < ‖∇ f (q (n + 1))‖ := hε.trans_le hg1_ge
    have hpyth := norm_sq_prpDir_succ htraj hdiff hexact n
    let u : ℝ := |prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| * ‖p n‖ / ‖∇ f (q (n + 1))‖
    have hu_nn : 0 ≤ u := by positivity
    have hT_sq : T (n + 1) ^ 2 = 1 + u ^ 2 := by
      dsimp only [T, u]
      have hsq : |prpCoeff (∇ f (q n)) (∇ f (q (n + 1)))| ^ 2 =
          prpCoeff (∇ f (q n)) (∇ f (q (n + 1))) ^ 2 := sq_abs _
      field_simp [hg1_pos.ne']
      nlinarith [hpyth, hsq]
    have hT_le_1u : T (n + 1) ≤ 1 + u := by
      refine (sq_le_sq₀ (by dsimp [T]; positivity) (by positivity)).1 ?_
      rw [hT_sq]
      nlinarith
    have hu_le : u ≤ (1 / 2 : ℝ) * T n := by
      have hα := abs_prpCoeff_le (∇ f (q n)) (∇ f (q (n + 1)))
      have hd := hdiff_small n hn
      have hu1 : u ≤
          (‖∇ f (q (n + 1))‖ * ‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖ ^ 2) *
            ‖p n‖ / ‖∇ f (q (n + 1))‖ := by
        dsimp only [u]; gcongr
      have hu2 :
          (‖∇ f (q (n + 1))‖ * ‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖ ^ 2) *
              ‖p n‖ / ‖∇ f (q (n + 1))‖ =
            (‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖) * T n := by
        dsimp only [T]
        field_simp [hg_pos.ne', hg1_pos.ne']
      have hu3 : ‖∇ f (q (n + 1)) - ∇ f (q n)‖ / ‖∇ f (q n)‖ ≤ 1 / 2 := by
        rw [div_le_iff₀ hg_pos]
        linarith
      exact hu1.trans (hu2 ▸ mul_le_mul_of_nonneg_right hu3 (by dsimp [T]; positivity))
    linarith
  have hT_bdd : ∀ k : ℕ, T (N₁ + k) ≤ 2 + T N₁ := by
    intro k
    have hT_nn : 0 ≤ T N₁ := by dsimp [T]; positivity
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hrec (N₁ + k) (Nat.le_add_right N₁ k)
      rw [← Nat.add_assoc]
      linarith
  let B : ℝ := 2 + T N₁
  have hB_pos : 0 < B := by dsimp [B, T]; positivity
  have hlower : ∀ k : ℕ, ε ^ 2 / B ^ 2 ≤
      ⟪∇ f (q (N₁ + k)), p (N₁ + k)⟫_ℝ ^ 2 / ‖p (N₁ + k)‖ ^ 2 := by
    intro k
    have hg_ge : ε ≤ ‖∇ f (q (N₁ + k))‖ := hge (N₁ + k) ((le_max_left N₀ N₂).trans (by omega))
    have hg_pos : 0 < ‖∇ f (q (N₁ + k))‖ := hε.trans_le hg_ge
    have hp_pos : 0 < ‖p (N₁ + k)‖ :=
      lt_of_lt_of_le hg_pos (norm_grad_le_norm_prpDir htraj hdiff hexact (N₁ + k))
    have hp_le : ‖p (N₁ + k)‖ ≤ B * ‖∇ f (q (N₁ + k))‖ := by
      have hTk := hT_bdd k
      dsimp only [T] at hTk
      exact (div_le_iff₀ hg_pos).1 hTk
    have hinner := inner_grad_prpDir_eq_neg_norm_sq htraj hdiff hexact (N₁ + k)
    rw [hinner, neg_sq]
    have hp_sq : ‖p (N₁ + k)‖ ^ 2 ≤ B ^ 2 * ‖∇ f (q (N₁ + k))‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ hp_pos.le hp_le 2
    have h1 : ‖∇ f (q (N₁ + k))‖ ^ 2 / B ^ 2 ≤
        ‖∇ f (q (N₁ + k))‖ ^ 4 / (B ^ 2 * ‖∇ f (q (N₁ + k))‖ ^ 2) :=
      le_of_eq (by field_simp [hB_pos.ne', hg_pos.ne'])
    have h2 : ‖∇ f (q (N₁ + k))‖ ^ 4 / (B ^ 2 * ‖∇ f (q (N₁ + k))‖ ^ 2) ≤
        ‖∇ f (q (N₁ + k))‖ ^ 4 / ‖p (N₁ + k)‖ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp_pos) hp_sq
    have h3 : ε ^ 2 / B ^ 2 ≤ ‖∇ f (q (N₁ + k))‖ ^ 2 / B ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hg_ge 2) (sq_nonneg B)
    have hpow : (‖∇ f (q (N₁ + k))‖ ^ 2) ^ 2 = ‖∇ f (q (N₁ + k))‖ ^ 4 := by ring
    rw [hpow]
    exact h3.trans (h1.trans h2)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hzout) (ε ^ 2 / B ^ 2) (by positivity)
  have hlt := hM₀ (N₁ + M₀) (Nat.le_add_left M₀ N₁)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))] at hlt
  linarith [hlower M₀]

/-- **Global convergence of exact-line-search PRP (`liminf` form)**:
under the hypotheses of `frequently_norm_grad_lt_of_isPRPTrajectory`,
`Filter.liminf (fun n ↦ ‖∇ f (q n)‖) Filter.atTop = 0`. -/
theorem tendsto_liminf_norm_grad_zero_of_isPRPTrajectory {f : E → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f))
    {q p : ℕ → E} {β : ℕ → ℝ} (htraj : IsPRPTrajectory f q p β)
    (hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) :
    Filter.liminf (fun n ↦ ‖∇ f (q n)‖) Filter.atTop = 0 := by
  have hfreq := frequently_norm_grad_lt_of_isPRPTrajectory hm hM hf hsmooth htraj hexact
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ‖∇ f (q n)‖) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ norm_nonneg (∇ f (q n)))⟩
  have hcobdd_below : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ‖∇ f (q n)‖) :=
    ⟨1, fun a ha ↦
      let ⟨_, ha', hlt⟩ := ((Filter.eventually_map.mp ha).and_frequently (hfreq 1 one_pos)).exists
      ha'.trans hlt.le⟩
  refine le_antisymm ?_ (Filter.le_liminf_of_le hcobdd_below
    (Filter.Eventually.of_forall fun n ↦ norm_nonneg (∇ f (q n))))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  exact Filter.liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le) hbdd_below

end PRPConvergence

section Witnesses

private lemma hasGradientAt_diagQuad2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + 2 * z 1 ^ 2)
      (WithLp.toLp 2 ![2 * x 0, 4 * x 1]) x := by
  have hproj0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hproj1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + 2 * z 1 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (4 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2)
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      simpa [two_mul, mul_comm] using hproj0.pow 2
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 1 ^ 2)
        ((4 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
      have h1' := (hproj1.pow 2).const_mul (2 : ℝ)
      convert h1' using 1
      ext v
      simp [smul_eq_mul]
      ring
    exact h0.add h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private noncomputable def witnessQ : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![4 / 9, -(1 / 9)]
  | _ + 2 => 0

private noncomputable def witnessP : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-2, -4]
  | 1 => WithLp.toLp 2 ![-(80 / 81), 20 / 81]
  | _ + 2 => 0

private noncomputable def witnessBeta : ℕ → ℝ
  | 0 => 5 / 18
  | 1 => 9 / 20
  | _ + 2 => 0

/-- **Positive finite-step witness on `EuclideanSpace ℝ (Fin 2)`**: for the diagonal quadratic
`f (x, y) = x ^ 2 + 2 * y ^ 2` initialized at `(1, 1)`, the exact line-search PRP trajectory
terminates at `(0, 0)` in two steps. -/
theorem prp_two_step_quadratic_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ z 0 ^ 2 + 2 * z 1 ^ 2
    ∃ (q p : ℕ → E) (β : ℕ → ℝ),
      q 0 = WithLp.toLp 2 ![1, 1] ∧
      IsPRPTrajectory f q p β ∧
      (∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) ∧
      (∀ n ≥ 2, q n = 0 ∧ ∇ f (q n) = 0) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ z 0 ^ 2 + 2 * z 1 ^ 2
  have hgrad : ∀ z : E, ∇ f z = WithLp.toLp 2 ![2 * z 0, 4 * z 1] :=
    fun z ↦ (hasGradientAt_diagQuad2 z).gradient
  have hg0 : ∇ f (witnessQ 0) = WithLp.toLp 2 ![2, 4] := by
    rw [hgrad]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [witnessQ]
  have hg1 : ∇ f (witnessQ 1) = WithLp.toLp 2 ![8 / 9, -(4 / 9)] := by
    rw [hgrad]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [witnessQ] <;> norm_num
  have hg_ge2 : ∀ n, ∇ f (witnessQ (n + 2)) = 0 := fun n ↦ by
    rw [hgrad]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [witnessQ]
  have hstep : ∀ n, witnessQ (n + 1) = witnessQ n + witnessBeta n • witnessP n := fun n ↦ by
    rcases n with _ | _ | n
    · apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [witnessQ, witnessP, witnessBeta] <;> norm_num
    · apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [witnessQ, witnessP, witnessBeta] <;> norm_num
    · simp [witnessQ, witnessP, witnessBeta]
  have hp0 : witnessP 0 = -∇ f (witnessQ 0) := by
    rw [hg0]
    change (WithLp.toLp 2 ![-2, -4] : E) = -(WithLp.toLp 2 ![2, 4] : E)
    rw [← WithLp.toLp_neg]
    congr 1; ext i; fin_cases i <;> simp
  have hα1 : prpCoeff (∇ f (witnessQ 0)) (∇ f (witnessQ 1)) = 4 / 81 := by
    have hdiff_g :
        (WithLp.toLp 2 ![8 / 9, -(4 / 9)] : E) - (WithLp.toLp 2 ![2, 4] : E) =
          (WithLp.toLp 2 ![-(10 / 9), -(40 / 9)] : E) := by
      rw [← WithLp.toLp_sub]
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
    rw [prpCoeff_def, hg0, hg1, hdiff_g, PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hp_rec : ∀ n, witnessP (n + 1) =
      -∇ f (witnessQ (n + 1)) + prpCoeff (∇ f (witnessQ n)) (∇ f (witnessQ (n + 1))) •
        witnessP n := fun n ↦ by
    rcases n with _ | _ | n
    · rw [hα1, hg1]
      change (WithLp.toLp 2 ![-(80 / 81), 20 / 81] : E) =
        -(WithLp.toLp 2 ![8 / 9, -(4 / 9)] : E) + (4 / 81 : ℝ) • (WithLp.toLp 2 ![-2, -4] : E)
      rw [← WithLp.toLp_neg, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
    · rw [hg_ge2 0, prpCoeff_zero_right, zero_smul, neg_zero, add_zero]; rfl
    · rw [hg_ge2 (n + 1), prpCoeff_zero_right, zero_smul, neg_zero, add_zero]; rfl
  have hexact : ∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (witnessQ n + t • witnessP n))
      (witnessBeta n) := fun n ↦ by
    rw [isExactLineSearchStep_iff]; intro t
    rcases n with _ | _ | n
    · dsimp only [f, witnessQ, witnessP, witnessBeta]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (t - 5 / 18)]
    · dsimp only [f, witnessQ, witnessP, witnessBeta]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (t - 9 / 20)]
    · simp only [f, witnessQ, witnessP, witnessBeta, zero_smul, add_zero, PiLp.zero_apply]
      nlinarith [sq_nonneg (0 : ℝ)]
  refine ⟨witnessQ, witnessP, witnessBeta, rfl, ⟨hstep, hp0, hp_rec⟩, hexact, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨rfl, hg_ge2 k⟩

private lemma hasGradientAt_half_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hsmul :
      (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
    ext v
    simp [smul_eq_mul]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsmul ▸ h2

private noncomputable def counterC (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private noncomputable def counterS (n : ℕ) : ℝ := Real.sqrt (1 - counterC n ^ 2)

private noncomputable def counterRadius : ℕ → ℝ
  | 0 => 1
  | n + 1 => counterS n * counterRadius n

private noncomputable def counterAngle : ℕ → ℝ
  | 0 => 0
  | n + 1 => counterAngle n + (Real.pi / 2 - Real.arccos (counterC n))

/-- **Sharpness counterexample for the missing square on `cos θ_n`**: on `EuclideanSpace ℝ (Fin 2)`
with `f z = (1 / 2) * ‖z‖ ^ 2`, there exists an exact line-search descent trajectory
`q (n + 1) = q n + β n • p n` with `⟪∇ f (q n), p n⟫_ℝ < 0` such that
`∑ n, ⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2` converges while
`∑ n, ‖∇ f (q n)‖ ^ 2 * dirAngleCos (∇ f (q n)) (p n)` diverges. -/
theorem exists_exactLineSearch_summable_not_summable_cos :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ∃ (q p : ℕ → E) (β : ℕ → ℝ),
      (∀ n, q (n + 1) = q n + β n • p n) ∧
      (∀ n, ⟪∇ f (q n), p n⟫_ℝ < 0) ∧
      (∀ n, IsExactLineSearchStep (fun t : ℝ ↦ f (q n + t • p n)) (β n)) ∧
      Summable (fun n ↦ ⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2) ∧
      ¬ Summable (fun n ↦ ‖∇ f (q n)‖ ^ 2 * dirAngleCos (∇ f (q n)) (p n)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let u : ℕ → E := fun n ↦ WithLp.toLp 2 ![Real.cos (counterAngle n), Real.sin (counterAngle n)]
  let q : ℕ → E := fun n ↦ counterRadius n • u n
  let p : ℕ → E := fun n ↦ q (n + 1) - q n
  let β : ℕ → ℝ := fun _ ↦ 1
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ (hasGradientAt_half_norm_sq_fin2 z).gradient
  have hc_pos : ∀ n, 0 < counterC n := fun n ↦ by dsimp [counterC]; positivity
  have hc_lt_one : ∀ n, counterC n < 1 := fun n ↦ by
    dsimp [counterC]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_sq : ∀ n, counterS n ^ 2 = 1 - counterC n ^ 2 := fun n ↦ by
    dsimp [counterS]
    have hnn : 0 ≤ 1 - counterC n ^ 2 := by nlinarith [hc_pos n, hc_lt_one n]
    exact Real.sq_sqrt hnn
  have hr_sq : ∀ n, counterRadius n ^ 2 = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => norm_num [counterRadius]
    | succ n ih =>
      rw [counterRadius, mul_pow, hs_sq n, ih]
      dsimp [counterC]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  have hr_pos : ∀ n, 0 < counterRadius n := by
    intro n
    induction n with
    | zero => norm_num [counterRadius]
    | succ n ih =>
      rw [counterRadius]
      have hs_pos : 0 < counterS n :=
        Real.sqrt_pos.mpr (by nlinarith [hc_pos n, hc_lt_one n])
      exact mul_pos hs_pos ih
  have hr_ge : ∀ n, (1 / 2 : ℝ) ≤ counterRadius n ^ 2 := fun n ↦ by
    rw [hr_sq n, le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_le : ∀ n, counterRadius n ^ 2 ≤ 1 := fun n ↦ by
    rw [hr_sq n, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_norm_sq : ∀ n, ‖u n‖ ^ 2 = 1 := fun n ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    have h := hu_norm_sq n
    nlinarith [norm_nonneg (u n)]
  have hu_inner : ∀ n, ⟪u (n + 1), u n⟫_ℝ = counterS n := fun n ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [counterAngle, Real.cos_add, Real.sin_add, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.sin_arccos,
      Real.cos_arccos (by linarith [hc_pos n]) (hc_lt_one n).le]
    have hcs := Real.cos_sq_add_sin_sq (counterAngle n)
    dsimp [counterS]
    linear_combination √(1 - counterC n ^ 2) * hcs
  have hq_norm : ∀ n, ‖q n‖ = counterRadius n := fun n ↦ by
    dsimp [q]
    rw [norm_smul, Real.norm_of_nonneg (hr_pos n).le, hu_norm n, mul_one]
  have horth : ∀ n, ⟪q (n + 1), p n⟫_ℝ = 0 := fun n ↦ by
    dsimp [p, q]
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm_sq, mul_one, real_inner_smul_left,
      real_inner_smul_right, hu_inner n, counterRadius]
    ring
  have hp_norm_sq : ∀ n, ‖p n‖ ^ 2 = counterRadius n ^ 2 * counterC n ^ 2 := fun n ↦ by
    have hq_split : q n = q (n + 1) - p n := by dsimp [p]; abel
    have hpyth : ‖q n‖ ^ 2 = ‖q (n + 1)‖ ^ 2 + ‖p n‖ ^ 2 := by
      rw [hq_split, norm_sub_sq_real, horth n, mul_zero, sub_zero]
    rw [hq_norm n, hq_norm (n + 1), counterRadius, mul_pow, hs_sq n] at hpyth
    linarith
  have hp_norm : ∀ n, ‖p n‖ = counterRadius n * counterC n := fun n ↦ by
    have h := hp_norm_sq n
    have hnn : 0 ≤ counterRadius n * counterC n := mul_nonneg (hr_pos n).le (hc_pos n).le
    nlinarith [norm_nonneg (p n)]
  have hinner_gp : ∀ n, ⟪∇ f (q n), p n⟫_ℝ = -(counterRadius n ^ 2 * counterC n ^ 2) := fun n ↦ by
    rw [hgrad]
    have hq_eq : q n = q (n + 1) - p n := by dsimp [p]; abel
    have h1 : ⟪q n, p n⟫_ℝ = ⟪q (n + 1) - p n, p n⟫_ℝ := by rw [← hq_eq]
    rw [h1, inner_sub_left, horth n, zero_sub, real_inner_self_eq_norm_sq, hp_norm_sq n]
  have hcos_eq : ∀ n, dirAngleCos (∇ f (q n)) (p n) = counterC n := fun n ↦ by
    rw [dirAngleCos_def, hinner_gp n, hgrad, hq_norm n, hp_norm n, neg_neg]
    have hrn := (hr_pos n).ne'
    have hcn := (hc_pos n).ne'
    field_simp
  refine ⟨q, p, β, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, ?_, ?_⟩
  · simp [p, β]
  · rw [hinner_gp n]
    have hpos : 0 < counterRadius n ^ 2 * counterC n ^ 2 :=
      mul_pos (sq_pos_of_pos (hr_pos n)) (sq_pos_of_pos (hc_pos n))
    linarith
  · rw [isExactLineSearchStep_iff]
    intro t
    dsimp only [f, β]
    have hstep : q n + t • p n = q (n + 1) + (t - 1) • p n := by
      dsimp [p]; rw [sub_smul, one_smul]; abel
    have h1 : q n + (1 : ℝ) • p n = q (n + 1) := by dsimp [p]; rw [one_smul]; abel
    rw [h1, hstep, norm_add_sq_real, real_inner_smul_right, horth n, mul_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(t - 1) • p n‖]
  · have hbound : ∀ n, ‖(⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
      intro n
      have hterm : ⟪∇ f (q n), p n⟫_ℝ ^ 2 / ‖p n‖ ^ 2 = counterRadius n ^ 2 * counterC n ^ 2 := by
        rw [hinner_gp n, hp_norm_sq n]
        have hpos : 0 < counterRadius n ^ 2 * counterC n ^ 2 :=
          mul_pos (sq_pos_of_pos (hr_pos n)) (sq_pos_of_pos (hc_pos n))
        field_simp [hpos.ne']
      rw [hterm, Real.norm_of_nonneg (by positivity)]
      have hle := mul_le_mul_of_nonneg_right (hr_le n) (sq_nonneg (counterC n))
      simpa [counterC, div_pow] using hle
    have hsum2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) := by
      have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      exact ((summable_nat_add_iff 2).mpr hs).congr fun n ↦ by push_cast; rfl
    exact Summable.of_norm_bounded hsum2 hbound
  · intro hsum
    have hge : ∀ n : ℕ, (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) ≤
        ‖∇ f (q n)‖ ^ 2 * dirAngleCos (∇ f (q n)) (p n) := fun n ↦ by
      rw [hcos_eq n, hgrad, hq_norm n]
      exact mul_le_mul_of_nonneg_right (hr_ge n) (hc_pos n).le
    have hsum_half : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2))) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge hsum
    have hsum_harm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) := by
      simpa using hsum_half.const_smul (2 : ℝ)
    have hsum_inv : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      (summable_nat_add_iff 2).mp (hsum_harm.congr fun n ↦ by simp [one_div, Nat.cast_add])
    exact Real.not_summable_natCast_inv hsum_inv

end Witnesses

end Optimization
