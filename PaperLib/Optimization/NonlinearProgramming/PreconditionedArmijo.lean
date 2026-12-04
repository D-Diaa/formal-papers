/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.ArmijoNewton

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Preconditioned Armijo Backtracking on Euclidean Space

Global linear convergence theory for stationary and non-autonomous (time-varying or
state-dependent) preconditioned gradient and variable-metric Newton iterations with Armijo
backtracking on `EuclideanSpace ℝ (Fin n)`.

Given a `μ`-strongly convex objective `f : EuclideanSpace ℝ (Fin n) → ℝ` (`0 < μ`) with
`L`-Lipschitz gradient `g` (`TauCeti.HasLipschitzGrad L f g`) and symmetric positive-definite
preconditioner matrices `H_k` uniformly bounded in Loewner and spectral norm by `0 < m_P` and
`M_P` (`m_P * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H_k *ᵥ u)` and `PaperLib.Matrix.maxSingularValue H_k ≤ M_P`), the
preconditioned search direction `d_k = -H_k⁻¹ g(θ_k)` satisfies uniform Armijo sufficient decrease
and yields geometric contraction of the objective optimality gap, R-linear iterate convergence to
the global minimizer, and gradient norm convergence to zero under standard Lean axioms.

All public declarations live in `namespace PaperLib.Optimization.NonlinearProgramming`.

## Main definitions

* `preconditionedNewtonDir`: pointwise inverse-preconditioned vector `H⁻¹ *ᵥ g` in
  `EuclideanSpace ℝ (Fin n)`.
* `preconditionedNewtonStep`: one Armijo-backtracking damped preconditioned step.
* `preconditionedNewtonSeq`: non-autonomous iterate sequence with step- and state-dependent
  preconditioners.
* `preconditionedContractionRate`: explicit per-step geometric objective-gap contraction factor.

## Main results

* `norm_inv_mulVec_le_of_loewner`, `inner_neg_preconditionedNewtonDir_le_of_loewner`,
  `loewner_le_maxSingularValue`, `inner_neg_preconditionedNewtonDir_le_neg_div_sq`,
  `inner_neg_preconditionedNewtonDir_le_neg_inv_mul_norm_sq`,
  `inner_neg_preconditionedNewtonDir_neg`: inverse operator norm and directional descent bounds
  under Loewner and spectral bounds.
* `pl_ineq_of_strongConvexOn`, `exists_isMinOn_of_strongConvexOn`: Polyak–Łojasiewicz inequality
  and global minimizer attainment on proper real Hilbert spaces.
* `preconditionedContractionRate_mem_Ioo`, `preconditionedNewtonStep_gap_le`,
  `preconditionedNewtonSeq_gap_le`, `preconditionedNewtonSeq_norm_sub_sq_le`,
  `preconditionedNewtonSeq_tendsto`, `preconditionedNewtonSeq_tendsto_grad_zero`,
  `exists_norm_grad_lt_preconditionedNewtonSeq`: strict contraction rate bounds, one-step and
  multi-step geometric objective-gap contraction, R-linear iterate convergence, and gradient norm
  convergence to zero.
* `preconditionedNewton_witness_fin2`, `not_descent_of_neg_preconditioner_fin1`: two-dimensional
  time-varying anisotropic quadratic witness (rejecting unit step and selecting `τ = 1 / 2` at
  step `0`) and one-dimensional negative-definite ascent counterexample.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  doi:10.1007/978-0-387-40065-5.
* A. Beck, *First-Order Methods in Optimization*, Society for Industrial and Applied Mathematics,
  2017, doi:10.1137/1.9781611974997.
* Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018,
  doi:10.1007/978-3-319-91578-4.

## Tags

Armijo backtracking, preconditioned gradient descent, variable-metric Newton method,
Polyak-Lojasiewicz inequality, strong convexity, linear convergence
-/

public section

open Filter Matrix Metric Set
open PaperLib.Optimization
  (armijoBacktrackingExp armijoBacktrackingExp_def armijoBacktrackingStep
    armijoBacktrackingStep_def armijoBacktrackingStep_armijo_le
    min_le_armijoBacktrackingStep inner_hessian_sq_le)
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.Optimization.NonlinearProgramming

/-! ### 1. Preconditioned direction, Armijo step, non-autonomous sequence, and contraction rate -/

section Definitions

/-- Preconditioned vector `H⁻¹ *ᵥ g` in `EuclideanSpace ℝ (Fin n)` associated with a matrix
preconditioner `H : Matrix (Fin n) (Fin n) ℝ` and vector `g : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def preconditionedNewtonDir {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp)

/-- Function-level unfolding of
`PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonDir`. -/
theorem preconditionedNewtonDir_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    preconditionedNewtonDir H = fun g ↦ WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp) := by rfl

/-- Pointwise unfolding of
`PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonDir`. -/
@[grind =]
theorem preconditionedNewtonDir_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    preconditionedNewtonDir H g = WithLp.toLp 2 (H⁻¹ *ᵥ g.ofLp) := by rfl

/-- One step of preconditioned Armijo backtracking from `θ` using preconditioner matrix `H`,
objective `f`, gradient `g`, backtracking ratio `q`, and sufficient-decrease parameter `η`. -/
noncomputable def preconditionedNewtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (q η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let d := -preconditionedNewtonDir H (g θ)
  θ + armijoBacktrackingStep f g q η θ d • d

/-- Function-level unfolding of
`PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonStep`. -/
theorem preconditionedNewtonStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (q η : ℝ) :
    preconditionedNewtonStep f g H q η =
      fun θ ↦
        θ + armijoBacktrackingStep f g q η θ (-preconditionedNewtonDir H (g θ)) •
          (-preconditionedNewtonDir H (g θ)) := by rfl

/-- Pointwise unfolding of
`PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonStep`. -/
@[grind =]
theorem preconditionedNewtonStep_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (q η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    preconditionedNewtonStep f g H q η θ =
      θ + armijoBacktrackingStep f g q η θ (-preconditionedNewtonDir H (g θ)) •
        (-preconditionedNewtonDir H (g θ)) := by rfl

/-- Non-autonomous preconditioned Armijo iterate sequence generated from initial point `θ₀` and
step- and state-dependent preconditioners `H : ℕ → EuclideanSpace ℝ (Fin n) → Matrix ...`. -/
noncomputable def preconditionedNewtonSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => θ₀
  | k + 1 =>
    let θ := preconditionedNewtonSeq f g H q η θ₀ k
    preconditionedNewtonStep f g (H k θ) q η θ

/-- Match-unfolding of `PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonSeq`. -/
theorem preconditionedNewtonSeq_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    preconditionedNewtonSeq f g H q η θ₀ k =
      match k with
      | 0 => θ₀
      | k + 1 =>
        preconditionedNewtonStep f g (H k (preconditionedNewtonSeq f g H q η θ₀ k)) q η
          (preconditionedNewtonSeq f g H q η θ₀ k) := by
  cases k <;> rfl

/-- Initial iterate of `PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonSeq`. -/
@[simp, grind =]
theorem preconditionedNewtonSeq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    preconditionedNewtonSeq f g H q η θ₀ 0 = θ₀ := by rfl

/-- Recursive step of `PaperLib.Optimization.NonlinearProgramming.preconditionedNewtonSeq`. -/
@[simp, grind =]
theorem preconditionedNewtonSeq_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    preconditionedNewtonSeq f g H q η θ₀ (k + 1) =
      preconditionedNewtonStep f g (H k (preconditionedNewtonSeq f g H q η θ₀ k)) q η
        (preconditionedNewtonSeq f g H q η θ₀ k) := by rfl

/-- Per-step geometric contraction factor
`1 - 2 * μ * η * M_P⁻¹ * min 1 (q * 2 * (1 - η) * m_P / L)` for preconditioned Armijo steps. -/
noncomputable def preconditionedContractionRate (μ L m_P M_P q η : ℝ) : ℝ :=
  1 - 2 * μ * η * M_P⁻¹ * min 1 (q * 2 * (1 - η) * m_P / L)

/-- Definitional unfolding of
`PaperLib.Optimization.NonlinearProgramming.preconditionedContractionRate`. -/
theorem preconditionedContractionRate_def (μ L m_P M_P q η : ℝ) :
    preconditionedContractionRate μ L m_P M_P q η =
      1 - 2 * μ * η * M_P⁻¹ * min 1 (q * 2 * (1 - η) * m_P / L) := by rfl

end Definitions

/-! ### 2. Loewner coercivity, spectral upper bounds, and directional descent -/

section PreconditionerBounds

private lemma inner_eq_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma norm_sq_eq_dotProduct {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

private lemma isUnit_of_loewner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {m_P : ℝ} (hm : 0 < m_P)
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u)) :
    IsUnit A := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hAu : A *ᵥ u = 0 := hu
    have hle : m_P * dotProduct u u ≤ 0 := by simpa [hAu] using hloew u
    have hnn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hzero : dotProduct u u = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hm) hnn
    ext i
    have hi : u i * u i ≤ 0 := by
      rw [← hzero]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg (u i)))
  let e := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
  have hAB : A * B = 1 := Matrix.ext fun i k ↦ by
    have hcol : (A * B) i k = e (e.symm (Pi.single k 1)) i := rfl
    rw [hcol, e.apply_symm_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  refine (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.mk0 A.det fun h0 ↦ ?_)
  rw [h0, zero_mul] at hdet
  exact zero_ne_one hdet

private lemma mulVec_preconditionedNewtonDir {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {m_P : ℝ}
    (hm : 0 < m_P) (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (v : EuclideanSpace ℝ (Fin n)) :
    A *ᵥ (preconditionedNewtonDir A v).ofLp = v.ofLp := by
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_loewner hm hloew)
  rw [preconditionedNewtonDir_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]

private lemma toEuclideanLin_preconditionedNewtonDir {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {m_P : ℝ} (hm : 0 < m_P)
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (preconditionedNewtonDir A v) = v := by
  ext i
  exact congr_fun (mulVec_preconditionedNewtonDir hm hloew v) i

/-- Under the uniform coercivity bound `m_P * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)` with `0 < m_P`, the
preconditioned vector satisfies `‖preconditionedNewtonDir A v‖ ≤ m_P⁻¹ * ‖v‖`. -/
theorem norm_inv_mulVec_le_of_loewner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {m_P : ℝ}
    (hm : 0 < m_P) (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖preconditionedNewtonDir A v‖ ≤ m_P⁻¹ * ‖v‖ := by
  set w := preconditionedNewtonDir A v
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsq : m_P * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
      calc m_P * ‖w‖ ^ 2
          = m_P * dotProduct w.ofLp w.ofLp := by rw [norm_sq_eq_dotProduct]
        _ ≤ dotProduct w.ofLp (A *ᵥ w.ofLp) := hloew w.ofLp
        _ = dotProduct w.ofLp v.ofLp := by rw [mulVec_preconditionedNewtonDir hm hloew v]
        _ = ⟪w, v⟫_ℝ := (inner_eq_dotProduct w v).symm
        _ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
    have hmul : m_P * ‖w‖ ≤ ‖v‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hsq) hwpos
    rwa [inv_mul_eq_div, le_div_iff₀' hm]

/-- Under `m_P * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)` with `0 < m_P`, the negative preconditioned direction
satisfies the quadratic descent inequality
`⟪v, -preconditionedNewtonDir A v⟫_ℝ ≤ -m_P * ‖-preconditionedNewtonDir A v‖ ^ 2`. -/
theorem inner_neg_preconditionedNewtonDir_le_of_loewner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {m_P : ℝ} (hm : 0 < m_P)
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, -preconditionedNewtonDir A v⟫_ℝ ≤ -m_P * ‖-preconditionedNewtonDir A v‖ ^ 2 := by
  set w := preconditionedNewtonDir A v
  have h1 : m_P * ‖w‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
    calc m_P * ‖w‖ ^ 2
        = m_P * dotProduct w.ofLp w.ofLp := by rw [norm_sq_eq_dotProduct]
      _ ≤ dotProduct w.ofLp (A *ᵥ w.ofLp) := hloew w.ofLp
      _ = dotProduct w.ofLp v.ofLp := by rw [mulVec_preconditionedNewtonDir hm hloew v]
      _ = ⟪w, v⟫_ℝ := (inner_eq_dotProduct w v).symm
      _ = ⟪v, w⟫_ℝ := real_inner_comm v w
  rw [inner_neg_right, norm_neg]; linarith

/-- On a nontrivial Euclidean space (`[NeZero n]`), any uniform Loewner lower bound `m_P` is at
most `PaperLib.Matrix.maxSingularValue A`. -/
theorem loewner_le_maxSingularValue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {m_P : ℝ}
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u)) :
    m_P ≤ PaperLib.Matrix.maxSingularValue A := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  have hdot : dotProduct e₀.ofLp e₀.ofLp = 1 := by rw [← norm_sq_eq_dotProduct, hnorm, one_pow]
  calc m_P
      = m_P * dotProduct e₀.ofLp e₀.ofLp := by rw [hdot, mul_one]
    _ ≤ dotProduct e₀.ofLp (A *ᵥ e₀.ofLp) := hloew e₀.ofLp
    _ = ⟪e₀, A.toEuclideanLin e₀⟫_ℝ := by rw [inner_eq_dotProduct]; rfl
    _ ≤ PaperLib.Matrix.maxSingularValue A * ‖e₀‖ * ‖e₀‖ :=
        PaperLib.Matrix.inner_toEuclideanLin_le_maxSingularValue A e₀ e₀
    _ = PaperLib.Matrix.maxSingularValue A := by rw [hnorm, mul_one, mul_one]

/-- Conditioned descent inequality in terms of `m_P ^ 2 / M_P`:
`⟪v, -preconditionedNewtonDir A v⟫_ℝ ≤ -(m_P ^ 2 / M_P) * ‖-preconditionedNewtonDir A v‖ ^ 2`. -/
theorem inner_neg_preconditionedNewtonDir_le_neg_div_sq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {m_P M_P : ℝ} (hm : 0 < m_P)
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (hM : PaperLib.Matrix.maxSingularValue A ≤ M_P) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, -preconditionedNewtonDir A v⟫_ℝ ≤
      -(m_P ^ 2 / M_P) * ‖-preconditionedNewtonDir A v‖ ^ 2 := by
  have hmM : m_P ≤ M_P := (loewner_le_maxSingularValue hloew).trans hM
  have hdiv : m_P ^ 2 / M_P ≤ m_P := by
    rw [div_le_iff₀ (hm.trans_le hmM), sq]; exact mul_le_mul_of_nonneg_left hmM hm.le
  exact (inner_neg_preconditionedNewtonDir_le_of_loewner hm hloew v).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg hdiv) (sq_nonneg _))

/-- For a symmetric preconditioner `A` satisfying `0 < m_P`, `m_P I ≼ A`, and
`PaperLib.Matrix.maxSingularValue A ≤ M_P`, the directional derivative along
`-preconditionedNewtonDir A v` is bounded above by `-M_P⁻¹ * ‖v‖ ^ 2`. -/
theorem inner_neg_preconditionedNewtonDir_le_neg_inv_mul_norm_sq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {m_P M_P : ℝ} (hm : 0 < m_P) (hsym : A.IsSymm)
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (hM : PaperLib.Matrix.maxSingularValue A ≤ M_P) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, -preconditionedNewtonDir A v⟫_ℝ ≤ -M_P⁻¹ * ‖v‖ ^ 2 := by
  have hMpos : 0 < M_P := hm.trans_le ((loewner_le_maxSingularValue hloew).trans hM)
  by_cases hv : v = 0
  · simp [hv, preconditionedNewtonDir_apply]
  · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.toEuclideanLin.toContinuousLinearMap
    have hTsym : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := fun x y ↦ by
      change ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ
      rw [inner_eq_dotProduct, inner_eq_dotProduct]
      change dotProduct (A *ᵥ x.ofLp) y.ofLp = dotProduct x.ofLp (A *ᵥ y.ofLp)
      rw [dotProduct_comm (A *ᵥ x.ofLp) y.ofLp, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
    have hTpsd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪T x, x⟫_ℝ := fun x ↦ by
      have hnn : 0 ≤ m_P * dotProduct x.ofLp x.ofLp := by
        rw [← norm_sq_eq_dotProduct]; positivity
      rw [hTsym x x, inner_eq_dotProduct]; exact hnn.trans (hloew x.ofLp)
    set w := preconditionedNewtonDir A v
    have hTw : T w = v := toEuclideanLin_preconditionedNewtonDir hm hloew v
    have hcs := inner_hessian_sq_le hTsym hTpsd w v
    rw [hTw, real_inner_self_eq_norm_sq] at hcs
    have hTvv : ⟪T v, v⟫_ℝ ≤ M_P * ‖v‖ ^ 2 := by
      rw [hTsym v v]
      calc ⟪v, A.toEuclideanLin v⟫_ℝ
          ≤ PaperLib.Matrix.maxSingularValue A * ‖v‖ * ‖v‖ :=
            PaperLib.Matrix.inner_toEuclideanLin_le_maxSingularValue A v v
        _ ≤ M_P * ‖v‖ * ‖v‖ := by gcongr
        _ = M_P * ‖v‖ ^ 2 := by ring
    have hvw_nonneg : 0 ≤ ⟪v, w⟫_ℝ := by simpa [hTw] using hTpsd w
    have h4 : (‖v‖ ^ 2) ^ 2 ≤ ⟪v, w⟫_ℝ * (M_P * ‖v‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hTvv hvw_nonneg)
    have h2 : ‖v‖ ^ 2 ≤ M_P * ⟪v, w⟫_ℝ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc, mul_comm, mul_left_comm] using h4) hv2
    have hinv : M_P⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by rwa [inv_mul_eq_div, div_le_iff₀' hMpos]
    rw [inner_neg_right]; linarith

/-- Strict descent `⟪v, -preconditionedNewtonDir A v⟫_ℝ < 0` for every nonzero vector `v ≠ 0`
under uniform Loewner coercivity `0 < m_P`. -/
theorem inner_neg_preconditionedNewtonDir_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {m_P : ℝ}
    (hm : 0 < m_P) (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ⟪v, -preconditionedNewtonDir A v⟫_ℝ < 0 := by
  have hw : preconditionedNewtonDir A v ≠ 0 := fun h0 ↦ by
    have h := toEuclideanLin_preconditionedNewtonDir hm hloew v
    rw [h0, map_zero] at h; exact hv h.symm
  have hpos : 0 < m_P * ‖-preconditionedNewtonDir A v‖ ^ 2 := by
    rw [norm_neg]; exact mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hw))
  linarith [inner_neg_preconditionedNewtonDir_le_of_loewner hm hloew v]

end PreconditionerBounds

/-! ### 3. One-step contraction and non-autonomous global convergence -/

section GeneralHilbert

/-- Polyak–Łojasiewicz gradient-dominance inequality `2 * μ * (f x - f y) ≤ ‖g x‖ ^ 2` for any
`μ`-strongly convex function (`0 < μ`) with Fréchet gradient `g x` at `x`. -/
theorem pl_ineq_of_strongConvexOn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : ℝ} {f : V → ℝ} {g : V → V} (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    {x : V} (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (y : V) :
    2 * μ * (f x - f y) ≤ ‖g x‖ ^ 2 := by
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt hd y
  have hcs : -⟪g x, y - x⟫_ℝ ≤ ‖g x‖ * ‖y - x‖ := by
    calc -⟪g x, y - x⟫_ℝ = ⟪g x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      _ ≤ ‖g x‖ * ‖x - y‖ := real_inner_le_norm (g x) (x - y)
      _ = ‖g x‖ * ‖y - x‖ := by rw [norm_sub_rev]
  have hgap : f x - f y ≤ ‖g x‖ * ‖y - x‖ - μ / 2 * ‖y - x‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * μ)
  nlinarith [sq_nonneg (‖g x‖ - μ * ‖y - x‖)]

/-- Global minimizer attainment on proper real Hilbert spaces (such as `EuclideanSpace ℝ (Fin n)`)
for `μ`-strongly convex objectives (`0 < μ`) with Lipschitz gradient. -/
theorem exists_isMinOn_of_strongConvexOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [ProperSpace V] {μ L : ℝ} {f : V → ℝ} {g : V → V}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    ∃ xStar : V, IsMinOn f Set.univ xStar := by
  let R : ℝ := 2 * ‖g 0‖ / μ + 1
  have hR : 0 < R := by positivity
  obtain ⟨xStar, -, hminK⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ hsmooth.continuous.continuousOn
  have hle0 : f xStar ≤ f 0 := hminK (Metric.mem_closedBall_self hR.le)
  refine ⟨xStar, isMinOn_iff.mpr fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : V) R
  · exact isMinOn_iff.mp hminK x hx
  · have hRx : R < ‖x‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) x
    rw [sub_zero] at hsc
    have hcs : -(‖g 0‖ * ‖x‖) ≤ ⟪g 0, x⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm (g 0) x)).1
    have hdiv : 2 * ‖g 0‖ / μ < ‖x‖ := by dsimp [R] at hRx; linarith
    have hnorm_lt : ‖g 0‖ < μ / 2 * ‖x‖ := by have := (div_lt_iff₀ hμ).mp hdiv; linarith
    have hquad : 0 < -‖g 0‖ * ‖x‖ + μ / 2 * ‖x‖ ^ 2 := by
      have := mul_lt_mul_of_pos_right hnorm_lt (hR.trans hRx)
      nlinarith
    have h0x : f 0 ≤ f x := by change f 0 + ⟪g 0, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2 ≤ f x at hsc; linarith
    exact hle0.trans h0x

/-- Strict inclusion `preconditionedContractionRate μ L m_P M_P q η ∈ Set.Ioo 0 1` under
`0 < μ ≤ L`, `0 < m_P ≤ M_P`, `0 < q < 1`, and `0 < η < 1`. -/
theorem preconditionedContractionRate_mem_Ioo {μ L m_P M_P q η : ℝ}
    (hμ0 : 0 < μ) (hμL : μ ≤ L) (hm0 : 0 < m_P) (hmM : m_P ≤ M_P)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    preconditionedContractionRate μ L m_P M_P q η ∈ Set.Ioo 0 1 := by
  have hL0 : 0 < L := hμ0.trans_le hμL
  have hM0 : 0 < M_P := hm0.trans_le hmM
  have hterm_pos : 0 < 2 * μ * η * M_P⁻¹ * min 1 (q * 2 * (1 - η) * m_P / L) := by
    have : 0 < 1 - η := sub_pos.mpr hη1
    positivity
  rw [preconditionedContractionRate_def, Set.mem_Ioo]
  refine ⟨?_, by linarith⟩
  have hle1 : 2 * μ * η * M_P⁻¹ * min 1 (q * 2 * (1 - η) * m_P / L) ≤
      (4 * η * (1 - η)) * q * (μ / L) * (m_P / M_P) := by
    calc 2 * μ * η * M_P⁻¹ * min 1 (q * 2 * (1 - η) * m_P / L)
        ≤ 2 * μ * η * M_P⁻¹ * (q * 2 * (1 - η) * m_P / L) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (4 * η * (1 - η)) * q * (μ / L) * (m_P / M_P) := by
          field_simp [hM0.ne', hL0.ne']; ring
  have h4η : 4 * η * (1 - η) ≤ 1 := by nlinarith [sq_nonneg (2 * η - 1)]
  have hμL_div : μ / L ≤ 1 := (div_le_one hL0).mpr hμL
  have hmM_div : m_P / M_P ≤ 1 := (div_le_one hM0).mpr hmM
  have hprod : (4 * η * (1 - η)) * q * (μ / L) * (m_P / M_P) ≤ q := by
    calc (4 * η * (1 - η)) * q * (μ / L) * (m_P / M_P)
        ≤ (1 * q) * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h4η hq0.le) hμL_div
            (by positivity) (by positivity)) hmM_div (by positivity) (by positivity)
      _ = q := by ring
  linarith

end GeneralHilbert

section GlobalConvergence

variable {n : ℕ} [NeZero n] {μ L m_P M_P q η : ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- One-step optimality-gap contraction for preconditioned Armijo backtracking:
`f (preconditionedNewtonStep f g A q η θ) - f θStar ≤`
`preconditionedContractionRate μ L m_P M_P q η * (f θ - f θStar)`. -/
theorem preconditionedNewtonStep_gap_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmP : 0 < m_P) (hsym : A.IsSymm)
    (hloew : ∀ u : Fin n → ℝ, m_P * dotProduct u u ≤ dotProduct u (A *ᵥ u))
    (hMP : PaperLib.Matrix.maxSingularValue A ≤ M_P) (hq0 : 0 < q) (hq1 : q < 1)
    (hη0 : 0 < η) (hη1 : η < 1) (θ θStar : EuclideanSpace ℝ (Fin n)) :
    f (preconditionedNewtonStep f g A q η θ) - f θStar ≤
      preconditionedContractionRate μ L m_P M_P q η * (f θ - f θStar) := by
  have hL0 : 0 < L := hμ.trans_le (hconv.le_of_hasLipschitzGrad hsmooth)
  have hM0 : 0 < M_P := hmP.trans_le ((loewner_le_maxSingularValue hloew).trans hMP)
  set d := -preconditionedNewtonDir A (g θ)
  set τ := armijoBacktrackingStep f g q η θ d
  set τmin := min 1 (q * 2 * (1 - η) * m_P / L)
  have hdesc : ⟪g θ, d⟫_ℝ ≤ -m_P * ‖d‖ ^ 2 :=
    inner_neg_preconditionedNewtonDir_le_of_loewner hmP hloew (g θ)
  have harm := armijoBacktrackingStep_armijo_le hsmooth hmP hq0 hq1 hη1 hdesc
  have hτmin : τmin ≤ τ := min_le_armijoBacktrackingStep hsmooth hmP hq0 hq1 hη1 hdesc
  have hτmin0 : 0 ≤ τmin := le_min zero_le_one (by positivity)
  have hinv_desc : ⟪g θ, d⟫_ℝ ≤ -M_P⁻¹ * ‖g θ‖ ^ 2 :=
    inner_neg_preconditionedNewtonDir_le_neg_inv_mul_norm_sq hmP hsym hloew hMP (g θ)
  have hdesc_nonpos : ⟪g θ, d⟫_ℝ ≤ 0 :=
    hinv_desc.trans (by nlinarith [inv_nonneg.mpr hM0.le, sq_nonneg ‖g θ‖])
  have hpl : 2 * μ * (f θ - f θStar) ≤ ‖g θ‖ ^ 2 :=
    pl_ineq_of_strongConvexOn hμ hconv (hsmooth.hasFDerivAt θ) θStar
  have h1 : η * τ * ⟪g θ, d⟫_ℝ ≤ η * τmin * ⟪g θ, d⟫_ℝ :=
    mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hτmin hη0.le) hdesc_nonpos
  have h2 : η * τmin * ⟪g θ, d⟫_ℝ ≤ -(η * τmin * M_P⁻¹) * ‖g θ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hinv_desc (mul_nonneg hη0.le hτmin0); linarith
  have h3 : -(η * τmin * M_P⁻¹) * ‖g θ‖ ^ 2 ≤
      -(2 * μ * η * M_P⁻¹ * τmin) * (f θ - f θStar) := by
    have := mul_le_mul_of_nonneg_left hpl (show 0 ≤ η * τmin * M_P⁻¹ by positivity); linarith
  rw [preconditionedNewtonStep_apply, preconditionedContractionRate_def]
  change f (θ + τ • d) - f θStar ≤ (1 - 2 * μ * η * M_P⁻¹ * τmin) * (f θ - f θStar)
  linarith

variable {H : ℕ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}

/-- Non-autonomous multi-step objective-gap contraction under uniform Loewner and spectral bounds
on the time- and state-varying preconditioner family `H k θ`. -/
theorem preconditionedNewtonSeq_gap_le
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmP : 0 < m_P) (hsym : ∀ k θ, (H k θ).IsSymm)
    (hloew : ∀ k θ (u : Fin n → ℝ), m_P * dotProduct u u ≤ dotProduct u (H k θ *ᵥ u))
    (hMP : ∀ k θ, PaperLib.Matrix.maxSingularValue (H k θ) ≤ M_P)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (θ₀ θStar : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (preconditionedNewtonSeq f g H q η θ₀ k) - f θStar ≤
      (preconditionedContractionRate μ L m_P M_P q η) ^ k * (f θ₀ - f θStar) := by
  have hρ := preconditionedContractionRate_mem_Ioo hμ (hconv.le_of_hasLipschitzGrad hsmooth) hmP
    ((loewner_le_maxSingularValue (hloew 0 θ₀)).trans (hMP 0 θ₀)) hq0 hq1 hη0 hη1
  induction k with
  | zero => simp
  | succ k ih =>
    set θk := preconditionedNewtonSeq f g H q η θ₀ k
    calc f (preconditionedNewtonSeq f g H q η θ₀ (k + 1)) - f θStar
        = f (preconditionedNewtonStep f g (H k θk) q η θk) - f θStar := by
          rw [preconditionedNewtonSeq_succ]
      _ ≤ preconditionedContractionRate μ L m_P M_P q η * (f θk - f θStar) :=
          preconditionedNewtonStep_gap_le hμ hconv hsmooth hmP (hsym k θk) (hloew k θk)
            (hMP k θk) hq0 hq1 hη0 hη1 θk θStar
      _ ≤ preconditionedContractionRate μ L m_P M_P q η *
            ((preconditionedContractionRate μ L m_P M_P q η) ^ k * (f θ₀ - f θStar)) :=
          mul_le_mul_of_nonneg_left ih hρ.1.le
      _ = (preconditionedContractionRate μ L m_P M_P q η) ^ (k + 1) * (f θ₀ - f θStar) := by
          rw [pow_succ']; ring

/-- Squared iterate-error contraction `‖θ_k - θStar‖ ^ 2 ≤ (2 * (f θ₀ - f θStar) / μ) * ρ ^ k`
toward a global minimizer `θStar` (`IsMinOn f Set.univ θStar`). -/
theorem preconditionedNewtonSeq_norm_sub_sq_le {θStar : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ θStar) (hmP : 0 < m_P) (hsym : ∀ k θ, (H k θ).IsSymm)
    (hloew : ∀ k θ (u : Fin n → ℝ), m_P * dotProduct u u ≤ dotProduct u (H k θ *ᵥ u))
    (hMP : ∀ k θ, PaperLib.Matrix.maxSingularValue (H k θ) ≤ M_P)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖preconditionedNewtonSeq f g H q η θ₀ k - θStar‖ ^ 2 ≤
      (2 * (f θ₀ - f θStar) / μ) * (preconditionedContractionRate μ L m_P M_P q η) ^ k := by
  have hquad := hconv.half_mul_norm_sub_sq_le_of_isMin hmin
    (preconditionedNewtonSeq f g H q η θ₀ k)
  have hgap := preconditionedNewtonSeq_gap_le hμ hconv hsmooth hmP hsym hloew hMP hq0 hq1 hη0 hη1
    θ₀ θStar k
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith

/-- Global iterate convergence `preconditionedNewtonSeq f g H q η θ₀ k → θStar` to the global
minimizer `θStar`. -/
theorem preconditionedNewtonSeq_tendsto {θStar : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsMinOn f Set.univ θStar) (hmP : 0 < m_P) (hsym : ∀ k θ, (H k θ).IsSymm)
    (hloew : ∀ k θ (u : Fin n → ℝ), m_P * dotProduct u u ≤ dotProduct u (H k θ *ᵥ u))
    (hMP : ∀ k θ, PaperLib.Matrix.maxSingularValue (H k θ) ≤ M_P)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (preconditionedNewtonSeq f g H q η θ₀) atTop (𝓝 θStar) := by
  have hρ := preconditionedContractionRate_mem_Ioo hμ (hconv.le_of_hasLipschitzGrad hsmooth) hmP
    ((loewner_le_maxSingularValue (hloew 0 θ₀)).trans (hMP 0 θ₀)) hq0 hq1 hη0 hη1
  have hsq_tend : Tendsto
      (fun k ↦ ‖preconditionedNewtonSeq f g H q η θ₀ k - θStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _)
      (preconditionedNewtonSeq_norm_sub_sq_le hμ hconv hsmooth hmin hmP hsym hloew hMP hq0 hq1 hη0
        hη1 θ₀) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul
      (2 * (f θ₀ - f θStar) / μ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq_tend
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Global gradient norm convergence `g (preconditionedNewtonSeq f g H q η θ₀ k) → 0`. -/
theorem preconditionedNewtonSeq_tendsto_grad_zero
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmP : 0 < m_P) (hsym : ∀ k θ, (H k θ).IsSymm)
    (hloew : ∀ k θ (u : Fin n → ℝ), m_P * dotProduct u u ≤ dotProduct u (H k θ *ᵥ u))
    (hMP : ∀ k θ, PaperLib.Matrix.maxSingularValue (H k θ) ≤ M_P)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ g (preconditionedNewtonSeq f g H q η θ₀ k)) atTop (𝓝 0) := by
  obtain ⟨θStar, hmin⟩ := exists_isMinOn_of_strongConvexOn hμ hconv hsmooth
  have htend := preconditionedNewtonSeq_tendsto hμ hconv hsmooth hmin hmP hsym hloew hMP hq0 hq1
    hη0 hη1 θ₀
  have hg0 : g θStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  simpa only [Function.comp_def, hg0] using
    (hsmooth.continuous_grad.continuousAt (x := θStar)).tendsto.comp htend

/-- Finite-step gradient stopping guarantee: for every tolerance `0 < ε`, there exists `k : ℕ`
with `‖g (preconditionedNewtonSeq f g H q η θ₀ k)‖ < ε`. -/
theorem exists_norm_grad_lt_preconditionedNewtonSeq
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hmP : 0 < m_P) (hsym : ∀ k θ, (H k θ).IsSymm)
    (hloew : ∀ k θ (u : Fin n → ℝ), m_P * dotProduct u u ≤ dotProduct u (H k θ *ᵥ u))
    (hMP : ∀ k θ, PaperLib.Matrix.maxSingularValue (H k θ) ≤ M_P)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ‖g (preconditionedNewtonSeq f g H q η θ₀ k)‖ < ε := by
  have htend := (preconditionedNewtonSeq_tendsto_grad_zero hμ hconv hsmooth hmP hsym hloew hMP
    hq0 hq1 hη0 hη1 θ₀).norm
  rw [norm_zero] at htend
  exact (htend.eventually (gt_mem_nhds hε)).exists

end GlobalConvergence

/-! ### 4. Concrete non-vacuity and positive-definiteness sharpness witnesses -/

section Witnesses

private lemma strongConvexOn_anisotropic_fin2 :
    StrongConvexOn Set.univ 1
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ 2 * (θ 0) ^ 2 + (1 / 2) * (θ 1) ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]

private lemma hasLipschitzGrad_anisotropic_fin2 :
    TauCeti.HasLipschitzGrad 4
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ 2 * (θ 0) ^ 2 + (1 / 2) * (θ 1) ^ 2)
      (fun θ ↦ WithLp.toLp 2 ![4 * θ 0, θ 1]) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun θ ↦ ?_, fun x y ↦ ?_⟩
  · let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * θ 0) (θ 0) := by
      simpa using (hasDerivAt_id' (θ 0)).fun_pow 2
    have hsq1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * θ 1) (θ 1) := by
      simpa using (hasDerivAt_id' (θ 1)).fun_pow 2
    have hd0 := (hsq0.const_mul (2 : ℝ)).comp_hasFDerivAt θ p0.hasFDerivAt
    have hd1 := (hsq1.const_mul (1 / 2 : ℝ)).comp_hasFDerivAt θ p1.hasFDerivAt
    convert hd0.add hd1 using 1
    · rfl
    · ext v
      rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
  · have hsq : ‖WithLp.toLp 2 ![4 * x 0, x 1] - WithLp.toLp 2 ![4 * y 0, y 1]‖ ^ 2 ≤
        (4 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1)]
    exact le_of_sq_le_sq hsq (by positivity)

private lemma maxSingularValue_diagonal_fin2 {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    PaperLib.Matrix.maxSingularValue (Matrix.diagonal ![a, b]) ≤ 2 := by
  rw [PaperLib.Matrix.maxSingularValue_eq_opNorm]
  refine ((Matrix.diagonal ![a, b]).toEuclideanLin.toContinuousLinearMap).opNorm_le_bound
    (by norm_num) fun v ↦ ?_
  have hsq : ‖(Matrix.diagonal ![a, b]).toEuclideanLin v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖(Matrix.diagonal ![a, b] *ᵥ v.ofLp) 0‖ ^ 2 +
      ‖(Matrix.diagonal ![a, b] *ᵥ v.ofLp) 1‖ ^ 2 ≤ 2 ^ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2)
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), show a ^ 2 ≤ 4 by nlinarith,
      show b ^ 2 ≤ 4 by nlinarith]
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Two-dimensional non-autonomous witness**: for the anisotropic strongly convex quadratic
`f(θ) = 2 θ₀² + (1/2) θ₁²` with time-varying diagonal preconditioners
`H k _ = Matrix.diagonal ![2, 2 - 1 / (k + 1)]` (uniformly bounded in `[1, 2]` with `H 0 ≠ H 1`),
starting from `θ₀ = (1, 2)` with `q = 1 / 2` and `η = 1 / 4`, step `0` rejects the full step
`τ = 1`, selects `τ = 1 / 2` to reach `(0, 1)`, and the sequence satisfies `g(θ_k) → 0`. -/
theorem preconditionedNewton_witness_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ 2 * (θ 0) ^ 2 + (1 / 2) * (θ 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ WithLp.toLp 2 ![4 * θ 0, θ 1]
    let H : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k _ ↦ Matrix.diagonal ![2, 2 - 1 / ((k : ℝ) + 1)]
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    H 0 θ₀ ≠ H 1 θ₀ ∧
      armijoBacktrackingStep f g (1 / 2) (1 / 4) θ₀
        (-preconditionedNewtonDir (H 0 θ₀) (g θ₀)) = 1 / 2 ∧
      preconditionedNewtonSeq f g H (1 / 2) (1 / 4) θ₀ 1 = WithLp.toLp 2 ![0, 1] ∧
      Tendsto (fun k ↦ g (preconditionedNewtonSeq f g H (1 / 2) (1 / 4) θ₀ k)) atTop (𝓝 0) := by
  intro f g H θ₀
  -- Step 1: Verify time-variation of H and compute the initial search direction d₀.
  have hHne : H 0 θ₀ ≠ H 1 θ₀ := fun h ↦ by
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp only [H, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Nat.cast_zero, zero_add,
      div_one, Nat.cast_one] at h11
    norm_num at h11
  have hH0 : H 0 θ₀ = Matrix.diagonal ![2, 1] := by
    dsimp only [H]; congr 1; ext i; fin_cases i <;> norm_num
  have hH0_inv : (Matrix.diagonal ![(2 : ℝ), 1])⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i; fin_cases i <;> norm_num
  have hd0 : -preconditionedNewtonDir (H 0 θ₀) (g θ₀) = WithLp.toLp 2 ![-2, -2] := by
    rw [hH0, preconditionedNewtonDir_apply, hH0_inv]
    ext i
    fin_cases i
    · simp only [g, θ₀, PiLp.neg_apply, Matrix.mulVec_diagonal, Fin.zero_eta,
        Matrix.cons_val_zero]
      norm_num
    · simp only [g, θ₀, PiLp.neg_apply, Matrix.mulVec_diagonal, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  -- Step 2: Check Armijo rejection at j = 0 and acceptance at j = 1 (τ = 1 / 2).
  set d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]
  have hinner0 : ⟪g θ₀, d₀⟫_ℝ = -12 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [g, θ₀, d₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]
    norm_num
  have hfail0 : ¬ (f (θ₀ + ((1 / 2 : ℝ) ^ (0 : ℕ)) • d₀) ≤
      f θ₀ + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (0 : ℕ) * ⟪g θ₀, d₀⟫_ℝ) := by
    rw [hinner0]
    simp only [f, θ₀, d₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hpass1 : f (θ₀ + ((1 / 2 : ℝ) ^ (1 : ℕ)) • d₀) ≤
      f θ₀ + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℕ) * ⟪g θ₀, d₀⟫_ℝ := by
    rw [hinner0]
    simp only [f, θ₀, d₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hexp : armijoBacktrackingExp f g (1 / 2) (1 / 4) θ₀ d₀ = 1 := by
    have hex : ∃ j : ℕ, f (θ₀ + ((1 / 2 : ℝ) ^ j) • d₀) ≤
        f θ₀ + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j * ⟪g θ₀, d₀⟫_ℝ := ⟨1, hpass1⟩
    classical
    rw [armijoBacktrackingExp_def]; simp only [hex, ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hex hpass1) ?_
    by_contra hlt
    have hspec := Nat.find_spec hex
    rw [Nat.lt_one_iff.mp (not_le.mp hlt)] at hspec
    exact hfail0 hspec
  have hstep_half : armijoBacktrackingStep f g (1 / 2) (1 / 4) θ₀
      (-preconditionedNewtonDir (H 0 θ₀) (g θ₀)) = 1 / 2 := by
    rw [hd0, armijoBacktrackingStep_def, hexp, pow_one]
  have hseq1 : preconditionedNewtonSeq f g H (1 / 2) (1 / 4) θ₀ 1 = WithLp.toLp 2 ![0, 1] := by
    rw [preconditionedNewtonSeq_succ, preconditionedNewtonSeq_zero,
      preconditionedNewtonStep_apply, hstep_half, hd0]
    ext i
    fin_cases i <;> norm_num [θ₀, d₀]
  -- Step 3: Verify uniform symmetry, Loewner, and spectral bounds to conclude g(θ_k) → 0.
  have hsym : ∀ k θ, (H k θ).IsSymm := fun k _ ↦ Matrix.isSymm_diagonal _
  have hentry_bounds (k : ℕ) : 1 ≤ 2 - 1 / ((k : ℝ) + 1) ∧ 2 - 1 / ((k : ℝ) + 1) ≤ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hdiv_le : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hloew : ∀ k θ (u : Fin 2 → ℝ), 1 * dotProduct u u ≤ dotProduct u (H k θ *ᵥ u) := by
    intro k _ u
    have hb := (hentry_bounds k).1
    simp only [H, Fin.sum_univ_two, dotProduct, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hMP : ∀ k θ, PaperLib.Matrix.maxSingularValue (H k θ) ≤ 2 := fun k _ ↦ by
    have hb := hentry_bounds k
    exact maxSingularValue_diagonal_fin2 (by norm_num) (by norm_num) (by linarith) hb.2
  refine ⟨hHne, hstep_half, hseq1, preconditionedNewtonSeq_tendsto_grad_zero zero_lt_one
    strongConvexOn_anisotropic_fin2 hasLipschitzGrad_anisotropic_fin2 zero_lt_one hsym hloew hMP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) θ₀⟩

/-- **Sharpness of positive-definiteness**: on `EuclideanSpace ℝ (Fin 1)`, the negative-definite
preconditioner `A = -1` gives a strict ascent direction (`0 < ⟪v, -preconditionedNewtonDir A v⟫`)
at `v = EuclideanSpace.single 0 1`. -/
theorem not_descent_of_neg_preconditioner_fin1 :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    0 < ⟪v, -preconditionedNewtonDir A v⟫_ℝ := by
  intro A v
  have hAinv : A⁻¹ = -1 := Matrix.inv_eq_right_inv (by simp [A])
  rw [preconditionedNewtonDir_apply, hAinv, PiLp.inner_apply]
  simp [v]

end Witnesses

end PaperLib.Optimization.NonlinearProgramming
