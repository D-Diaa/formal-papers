/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Two-Block Nonlinear-Constrained ADMM, Saddle-Point Duality, and Sharp Convergence

This module develops two-block equality-constrained alternating direction methods of multipliers
(ADMM) for problems `min_{s, d} { H(s) + G(d) }` subject to `s = F(q)` and `d = Φ(q)` on
arbitrary real inner product spaces `E`, `F₁`, and `F₂`.

## Main definitions

* `PaperLib.Optimization.twoBlockLagrangian`: unaugmented Lagrangian for the two-block
  equality-constrained problem.
* `PaperLib.Optimization.twoBlockAugLagrangian`,
  `PaperLib.Optimization.twoBlockScaledAugLagrangian`: unscaled and scaled-multiplier augmented
  Lagrangians.
* `PaperLib.Optimization.IsTwoBlockSaddlePoint`: global saddle-point predicate for
  `PaperLib.Optimization.twoBlockLagrangian`.
* `PaperLib.Optimization.IsTwoBlockADMMSeq`, `PaperLib.Optimization.IsTwoBlockScaledADMMSeq`:
  unscaled and scaled-multiplier two-block ADMM trajectory predicates.
* `PaperLib.Optimization.IsLinearizedQStep`: linearized `q`-variational inequality at step `k`.
* `PaperLib.Optimization.twoBlockADMMLyapunov`: quadratic Lyapunov functional for two-block ADMM.

## Main results

* `PaperLib.Optimization.isTwoBlockADMMSeq_rescaled_iff`: exact dual-rescaling equivalence between
  scaled and unscaled two-block ADMM trajectories for `lam ≠ 0`, `ρ ≠ 0`.
* `PaperLib.Optimization.IsTwoBlockSaddlePoint.feasible_fst`,
  `PaperLib.Optimization.IsTwoBlockSaddlePoint.feasible_snd`,
  `PaperLib.Optimization.IsTwoBlockSaddlePoint.isGlobalMin`,
  `PaperLib.Optimization.twoBlock_obj_sub_le_of_isSaddlePoint`: automatic primal feasibility,
  global optimality, and unconditional lower objective estimate at any saddle point.
* `PaperLib.Optimization.isMin_s_subproblem_implies`,
  `PaperLib.Optimization.isMin_d_subproblem_implies`,
  `PaperLib.Optimization.inner_residual_fst_sub_nonneg`,
  `PaperLib.Optimization.inner_residual_snd_sub_nonneg`: differentiability-free convex-substep
  variational inequalities and step monotonicity for `k ≥ 1`.
* `PaperLib.Optimization.isLinearizedQStep_of_affine`: automatic satisfaction of
  `IsLinearizedQStep` for affine constraints.
* `PaperLib.Optimization.twoBlock_obj_sub_star_le`,
  `PaperLib.Optimization.twoBlockADMMLyapunov_succ_le`: upper objective estimate and one-step
  Lyapunov descent.
* `PaperLib.Optimization.tendsto_admm_of_isLinearizedQStep`,
  `PaperLib.Optimization.tendsto_admm_of_affine`: strong convergence of residuals and increments
  to `0` and convergence of objective values under `IsLinearizedQStep` and unconditionally for
  affine constraints.
* `PaperLib.Optimization.exists_admm_step_zero_counterexample`,
  `PaperLib.Optimization.exists_nonconvex_admm_counterexample`: sharpness counterexamples at
  step `k = 0` and for smooth nonconvex constraints without `IsLinearizedQStep`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017, doi:10.1137/1.9781611974997.
* T. Goldstein and S. Osher, *The Split Bregman Method for L1-Regularized Problems*,
  SIAM J. Imaging Sci. 2 (2009), doi:10.1137/080725891.
* S. Boyd, N. Parikh, E. Chu, B. Peleato, and J. Eckstein, *Distributed Optimization and
  Statistical Learning via the Alternating Direction Method of Multipliers*, Found. Trends Mach.
  Learn. 3 (2011), doi:10.1561/2200000016.
* T. Valkonen, *A primal–dual hybrid gradient method for nonlinear operators with applications to
  MRI*, Inverse Problems 30 (2014), doi:10.1088/0266-5611/30/5/055012.
* M. Hong and Z.-Q. Luo, *On the linear convergence of the alternating direction method of
  multipliers*, Math. Program. 162 (2017), doi:10.1007/s10107-016-1034-2.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace PaperLib.Optimization

section Definitions

variable {E F₁ F₂ : Type*}
  [SeminormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

/-- Unaugmented Lagrangian `H s + G d + ⟪c, F q - s⟫_ℝ + ⟪b, Φ q - d⟫_ℝ` for the two-block
constrained problem `min_{s, d} { H s + G d }` subject to `s = F q` and `d = Φ q`. -/
noncomputable def twoBlockLagrangian (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) : ℝ :=
  H s + G d + ⟪c, F q - s⟫_ℝ + ⟪b, Φ q - d⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockLagrangian`. -/
theorem twoBlockLagrangian_def (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) :
    twoBlockLagrangian H G F Φ s d q b c =
      H s + G d + ⟪c, F q - s⟫_ℝ + ⟪b, Φ q - d⟫_ℝ := by
  rfl

/-- At a feasible triple `(F q, Φ q, q)`, `twoBlockLagrangian` equals `H (F q) + G (Φ q)`. -/
@[simp, grind =]
theorem twoBlockLagrangian_feasible (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (q : E) (b : F₂) (c : F₁) :
    twoBlockLagrangian H G F Φ (F q) (Φ q) q b c = H (F q) + G (Φ q) := by
  simp [twoBlockLagrangian_def]

/-- Augmented Lagrangian `L_{lam, ρ}(s, d, q, b, c)` with unscaled dual multipliers `(b, c)`. -/
noncomputable def twoBlockAugLagrangian (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) : ℝ :=
  twoBlockLagrangian H G F Φ s d q b c +
    (ρ / 2) * ‖s - F q‖ ^ 2 + (lam / 2) * ‖d - Φ q‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockAugLagrangian`. -/
theorem twoBlockAugLagrangian_def (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) :
    twoBlockAugLagrangian H G F Φ lam ρ s d q b c =
      H s + G d + ⟪c, F q - s⟫_ℝ + ⟪b, Φ q - d⟫_ℝ +
        (ρ / 2) * ‖s - F q‖ ^ 2 + (lam / 2) * ‖d - Φ q‖ ^ 2 := by
  rfl

/-- Scaled-multiplier augmented Lagrangian (used with `c^{k+1} = c^k + (F(q^{k+1}) - s^{k+1})`),
where linear multiplier terms carry explicit penalty factors `ρ` and `lam`. -/
noncomputable def twoBlockScaledAugLagrangian (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁)
    (Φ : E → F₂) (lam ρ : ℝ) (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) : ℝ :=
  H s + G d + ρ * ⟪c, F q - s⟫_ℝ + lam * ⟪b, Φ q - d⟫_ℝ +
    (ρ / 2) * ‖s - F q‖ ^ 2 + (lam / 2) * ‖d - Φ q‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.twoBlockScaledAugLagrangian`. -/
theorem twoBlockScaledAugLagrangian_def (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) :
    twoBlockScaledAugLagrangian H G F Φ lam ρ s d q b c =
      H s + G d + ρ * ⟪c, F q - s⟫_ℝ + lam * ⟪b, Φ q - d⟫_ℝ +
        (ρ / 2) * ‖s - F q‖ ^ 2 + (lam / 2) * ‖d - Φ q‖ ^ 2 := by
  rfl

/-- Rescaling identity linking `twoBlockScaledAugLagrangian` and `twoBlockAugLagrangian`. -/
@[simp, grind =]
theorem twoBlockScaledAugLagrangian_eq (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (s : F₁) (d : F₂) (q : E) (b : F₂) (c : F₁) :
    twoBlockScaledAugLagrangian H G F Φ lam ρ s d q b c =
      twoBlockAugLagrangian H G F Φ lam ρ s d q (lam • b) (ρ • c) := by
  simp only [twoBlockScaledAugLagrangian_def, twoBlockAugLagrangian_def, real_inner_smul_left]

/-- Saddle point predicate for the unaugmented Lagrangian `twoBlockLagrangian H G F Φ`. -/
def IsTwoBlockSaddlePoint (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (sStar : F₁) (dStar : F₂) (qStar : E) (bStar : F₂) (cStar : F₁) : Prop :=
  ∀ s d q b c,
    twoBlockLagrangian H G F Φ sStar dStar qStar b c ≤
        twoBlockLagrangian H G F Φ sStar dStar qStar bStar cStar ∧
      twoBlockLagrangian H G F Φ sStar dStar qStar bStar cStar ≤
        twoBlockLagrangian H G F Φ s d q bStar cStar

/-- Definitional unfolding of `PaperLib.Optimization.IsTwoBlockSaddlePoint`. -/
theorem isTwoBlockSaddlePoint_def (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (sStar : F₁) (dStar : F₂) (qStar : E) (bStar : F₂) (cStar : F₁) :
    IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar ↔
      ∀ s d q b c,
        twoBlockLagrangian H G F Φ sStar dStar qStar b c ≤
            twoBlockLagrangian H G F Φ sStar dStar qStar bStar cStar ∧
          twoBlockLagrangian H G F Φ sStar dStar qStar bStar cStar ≤
            twoBlockLagrangian H G F Φ s d q bStar cStar :=
  Iff.rfl

/-- Two-block unscaled-multiplier ADMM trajectory predicate for penalty parameters `ρ, lam`. -/
def IsTwoBlockADMMSeq (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) : Prop :=
  ∀ k : ℕ,
    (∀ u : E,
      twoBlockAugLagrangian H G F Φ lam ρ (s k) (d k) (q (k + 1)) (b k) (c k) ≤
        twoBlockAugLagrangian H G F Φ lam ρ (s k) (d k) u (b k) (c k)) ∧
    (∀ u : F₁,
      twoBlockAugLagrangian H G F Φ lam ρ (s (k + 1)) (d k) (q (k + 1)) (b k) (c k) ≤
        twoBlockAugLagrangian H G F Φ lam ρ u (d k) (q (k + 1)) (b k) (c k)) ∧
    (∀ u : F₂,
      twoBlockAugLagrangian H G F Φ lam ρ (s (k + 1)) (d (k + 1)) (q (k + 1)) (b k) (c k) ≤
        twoBlockAugLagrangian H G F Φ lam ρ (s (k + 1)) u (q (k + 1)) (b k) (c k)) ∧
    c (k + 1) = c k + ρ • (F (q (k + 1)) - s (k + 1)) ∧
    b (k + 1) = b k + lam • (Φ (q (k + 1)) - d (k + 1))

/-- Definitional unfolding of `PaperLib.Optimization.IsTwoBlockADMMSeq`. -/
theorem isTwoBlockADMMSeq_def (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) :
    IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b ↔
      ∀ k : ℕ,
        (∀ u : E,
          twoBlockAugLagrangian H G F Φ lam ρ (s k) (d k) (q (k + 1)) (b k) (c k) ≤
            twoBlockAugLagrangian H G F Φ lam ρ (s k) (d k) u (b k) (c k)) ∧
        (∀ u : F₁,
          twoBlockAugLagrangian H G F Φ lam ρ (s (k + 1)) (d k) (q (k + 1)) (b k) (c k) ≤
            twoBlockAugLagrangian H G F Φ lam ρ u (d k) (q (k + 1)) (b k) (c k)) ∧
        (∀ u : F₂,
          twoBlockAugLagrangian H G F Φ lam ρ (s (k + 1)) (d (k + 1)) (q (k + 1)) (b k) (c k) ≤
            twoBlockAugLagrangian H G F Φ lam ρ (s (k + 1)) u (q (k + 1)) (b k) (c k)) ∧
        c (k + 1) = c k + ρ • (F (q (k + 1)) - s (k + 1)) ∧
        b (k + 1) = b k + lam • (Φ (q (k + 1)) - d (k + 1)) :=
  Iff.rfl

/-- Two-block scaled-multiplier ADMM trajectory predicate (`c^{k+1} = c^k + (F(q^{k+1}) - s^{k+1})`,
`b^{k+1} = b^k + (Φ(q^{k+1}) - d^{k+1})`). -/
def IsTwoBlockScaledADMMSeq (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) : Prop :=
  ∀ k : ℕ,
    (∀ u : E,
      twoBlockScaledAugLagrangian H G F Φ lam ρ (s k) (d k) (q (k + 1)) (b k) (c k) ≤
        twoBlockScaledAugLagrangian H G F Φ lam ρ (s k) (d k) u (b k) (c k)) ∧
    (∀ u : F₁,
      twoBlockScaledAugLagrangian H G F Φ lam ρ (s (k + 1)) (d k) (q (k + 1)) (b k) (c k) ≤
        twoBlockScaledAugLagrangian H G F Φ lam ρ u (d k) (q (k + 1)) (b k) (c k)) ∧
    (∀ u : F₂,
      twoBlockScaledAugLagrangian H G F Φ lam ρ (s (k + 1)) (d (k + 1)) (q (k + 1)) (b k) (c k) ≤
        twoBlockScaledAugLagrangian H G F Φ lam ρ (s (k + 1)) u (q (k + 1)) (b k) (c k)) ∧
    c (k + 1) = c k + (F (q (k + 1)) - s (k + 1)) ∧
    b (k + 1) = b k + (Φ (q (k + 1)) - d (k + 1))

/-- Definitional unfolding of `PaperLib.Optimization.IsTwoBlockScaledADMMSeq`. -/
theorem isTwoBlockScaledADMMSeq_def (H : F₁ → ℝ) (G : F₂ → ℝ) (F : E → F₁) (Φ : E → F₂)
    (lam ρ : ℝ) (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) :
    IsTwoBlockScaledADMMSeq H G F Φ lam ρ q s c d b ↔
      ∀ k : ℕ,
        (∀ u : E,
          twoBlockScaledAugLagrangian H G F Φ lam ρ (s k) (d k) (q (k + 1)) (b k) (c k) ≤
            twoBlockScaledAugLagrangian H G F Φ lam ρ (s k) (d k) u (b k) (c k)) ∧
        (∀ u : F₁,
          twoBlockScaledAugLagrangian H G F Φ lam ρ (s (k + 1)) (d k) (q (k + 1)) (b k) (c k) ≤
            twoBlockScaledAugLagrangian H G F Φ lam ρ u (d k) (q (k + 1)) (b k) (c k)) ∧
        (∀ u : F₂,
          twoBlockScaledAugLagrangian H G F Φ lam ρ (s (k + 1)) (d (k + 1)) (q (k + 1))
              (b k) (c k) ≤
            twoBlockScaledAugLagrangian H G F Φ lam ρ (s (k + 1)) u (q (k + 1)) (b k) (c k)) ∧
        c (k + 1) = c k + (F (q (k + 1)) - s (k + 1)) ∧
        b (k + 1) = b k + (Φ (q (k + 1)) - d (k + 1)) :=
  Iff.rfl

/-- Exact correspondence between scaled and unscaled two-block ADMM trajectories for nonzero
parameters `ρ ≠ 0` and `lam ≠ 0`. -/
theorem isTwoBlockADMMSeq_rescaled_iff {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} (hlam : lam ≠ 0) (hρ : ρ ≠ 0) (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) :
    IsTwoBlockScaledADMMSeq H G F Φ lam ρ q s c d b ↔
      IsTwoBlockADMMSeq H G F Φ lam ρ q s (fun k ↦ ρ • c k) d (fun k ↦ lam • b k) := by
  rw [isTwoBlockScaledADMMSeq_def, isTwoBlockADMMSeq_def]
  refine forall_congr' fun k ↦ ?_
  simp only [twoBlockScaledAugLagrangian_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hc : c (k + 1) = c k + (F (q (k + 1)) - s (k + 1)) ↔
      ρ • c (k + 1) = ρ • c k + ρ • (F (q (k + 1)) - s (k + 1)) := by
    rw [← smul_add]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      have h1 := congrArg (fun x : F₁ ↦ ρ⁻¹ • x) h
      simpa [smul_smul, hρ] using h1⟩
  have hb : b (k + 1) = b k + (Φ (q (k + 1)) - d (k + 1)) ↔
      lam • b (k + 1) = lam • b k + lam • (Φ (q (k + 1)) - d (k + 1)) := by
    rw [← smul_add]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      have h1 := congrArg (fun x : F₂ ↦ lam⁻¹ • x) h
      simpa [smul_smul, hlam] using h1⟩
  exact and_congr hc hb

end Definitions

section SaddlePointNormed

variable {E F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

/-- Every saddle point of `twoBlockLagrangian` is automatically primal feasible in the first
constraint: `F qStar = sStar`. -/
theorem IsTwoBlockSaddlePoint.feasible_fst {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁}
    {Φ : E → F₂} {sStar : F₁} {dStar : F₂} {qStar : E} {bStar : F₂} {cStar : F₁}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar) :
    F qStar = sStar := by
  have h1 := (hsad sStar dStar qStar bStar (cStar + (F qStar - sStar))).1
  simp only [twoBlockLagrangian_def, inner_add_left, real_inner_self_eq_norm_sq] at h1
  have hsq : ‖F qStar - sStar‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Every saddle point of `twoBlockLagrangian` is automatically primal feasible in the second
constraint: `Φ qStar = dStar`. -/
theorem IsTwoBlockSaddlePoint.feasible_snd {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁}
    {Φ : E → F₂} {sStar : F₁} {dStar : F₂} {qStar : E} {bStar : F₂} {cStar : F₁}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar) :
    Φ qStar = dStar := by
  have h1 := (hsad sStar dStar qStar (bStar + (Φ qStar - dStar)) cStar).1
  simp only [twoBlockLagrangian_def, inner_add_left, real_inner_self_eq_norm_sq] at h1
  have hsq : ‖Φ qStar - dStar‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Every saddle point `(s*, d*, q*, b*, c*)` achieves the global unconstrained minimum
`H s* + G d* ≤ H (F q) + G (Φ q)` for all `q : E`. -/
theorem IsTwoBlockSaddlePoint.isGlobalMin {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁}
    {Φ : E → F₂} {sStar : F₁} {dStar : F₂} {qStar : E} {bStar : F₂} {cStar : F₁}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar) (q : E) :
    H sStar + G dStar ≤ H (F q) + G (Φ q) := by
  have h2 := (hsad (F q) (Φ q) q bStar cStar).2
  rw [twoBlockLagrangian_def, twoBlockLagrangian_def, hsad.feasible_fst, hsad.feasible_snd] at h2
  simp only [sub_self, inner_zero_right, add_zero] at h2
  exact h2

/-- **Unconditional lower objective estimate**: at any saddle point `(s*, d*, q*, b*, c*)`, for
arbitrary `(s, d, q)`,
`(H s* + G d*) - (H s + G d) ≤ ⟪c*, F q - s⟫_ℝ + ⟪b*, Φ q - d⟫_ℝ`. -/
theorem twoBlock_obj_sub_le_of_isSaddlePoint {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁}
    {Φ : E → F₂} {sStar : F₁} {dStar : F₂} {qStar : E} {bStar : F₂} {cStar : F₁}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (s : F₁) (d : F₂) (q : E) :
    (H sStar + G dStar) - (H s + G d) ≤ ⟪cStar, F q - s⟫_ℝ + ⟪bStar, Φ q - d⟫_ℝ := by
  have h2 := (hsad s d q bStar cStar).2
  rw [twoBlockLagrangian_def, twoBlockLagrangian_def, hsad.feasible_fst, hsad.feasible_snd] at h2
  simp only [sub_self, inner_zero_right, add_zero] at h2
  linarith

end SaddlePointNormed

section ConvexSubsteps

variable {E F₁ F₂ : Type*}
  [SeminormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

private lemma convex_augLag_substep_ineq {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {φ : V → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (lam : ℝ) (v b xNext x : V)
    (hmin : ∀ u : V,
      φ xNext + ⟪b, v - xNext⟫_ℝ + (lam / 2) * ‖xNext - v‖ ^ 2 ≤
        φ u + ⟪b, v - u⟫_ℝ + (lam / 2) * ‖u - v‖ ^ 2) :
    φ xNext - ⟪b + lam • (v - xNext), xNext⟫_ℝ ≤ φ x - ⟪b + lam • (v - xNext), x⟫_ℝ := by
  suffices h : 0 ≤ φ x - φ xNext - ⟪b + lam • (v - xNext), x - xNext⟫_ℝ by
    rw [inner_sub_right] at h
    linarith
  have hquad (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      0 ≤ (φ x - φ xNext) + ⟪b, xNext - x⟫_ℝ +
        lam * ⟪xNext - v, x - xNext⟫_ℝ + (t * lam / 2) * ‖x - xNext‖ ^ 2 := by
    let xt : V := (1 - t) • xNext + t • x
    have hxt_sub : xt - xNext = t • (x - xNext) := by
      simp only [xt, sub_smul, one_smul, smul_sub]
      abel
    have hxt_v : xt - v = (xNext - v) + t • (x - xNext) := by
      rw [← hxt_sub]
      abel
    have hconv : φ xt ≤ (1 - t) * φ xNext + t * φ x := by
      simpa [xt, smul_eq_mul] using
        hφ.2 (Set.mem_univ xNext) (Set.mem_univ x) (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hopt := hmin xt
    have hv_sub : v - xt = (v - xNext) - t • (x - xNext) := by
      rw [← hxt_sub]
      abel
    rw [hv_sub, inner_sub_right, inner_sub_right, hxt_v, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow, real_inner_smul_right, real_inner_smul_right] at hopt
    have hbv : ⟪b, v - xNext⟫_ℝ = ⟪b, v⟫_ℝ - ⟪b, xNext⟫_ℝ := inner_sub_right _ _ _
    have hbx : ⟪b, x - xNext⟫_ℝ = -⟪b, xNext - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [hbv, hbx] at hopt
    have hmul : 0 ≤ t * ((φ x - φ xNext) + ⟪b, xNext - x⟫_ℝ +
        lam * ⟪xNext - v, x - xNext⟫_ℝ + (t * lam / 2) * ‖x - xNext‖ ^ 2) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul ht0
  have hbound : 0 ≤ (φ x - φ xNext) + ⟪b, xNext - x⟫_ℝ + lam * ⟪xNext - v, x - xNext⟫_ℝ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c := (lam / 2) * ‖x - xNext‖ ^ 2
    let t : ℝ := min 1 (ε / (|c| + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hq := hquad t ht0 ht1
    have htc : t * |c| ≤ ε := by
      have ht_le : t ≤ ε / (|c| + 1) := min_le_right _ _
      calc
        t * |c| ≤ t * (|c| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ ≤ (ε / (|c| + 1)) * (|c| + 1) := mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have htc' : (t * lam / 2) * ‖x - xNext‖ ^ 2 ≤ ε := by
      calc
        (t * lam / 2) * ‖x - xNext‖ ^ 2 = t * c := by ring
        _ ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht0.le
        _ ≤ ε := htc
    linarith
  have hid : ⟪b + lam • (v - xNext), x - xNext⟫_ℝ =
      -⟪b, xNext - x⟫_ℝ - lam * ⟪xNext - v, x - xNext⟫_ℝ := by
    have hb_in : ⟪b, x - xNext⟫_ℝ = -⟪b, xNext - x⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hv_in : ⟪v - xNext, x - xNext⟫_ℝ = -⟪xNext - v, x - xNext⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    rw [inner_add_left, real_inner_smul_left, hb_in, hv_in]
    ring
  linarith

/-- **Convex `s`-substep variational inequality** (requiring only convexity of `H`, with no
differentiability): along any `IsTwoBlockADMMSeq`, for all `k : ℕ` and `s' : F₁`,
`H (s (k + 1)) - ⟪c (k + 1), s (k + 1)⟫_ℝ ≤ H s' - ⟪c (k + 1), s'⟫_ℝ`. -/
theorem isMin_s_subproblem_implies {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hH : ConvexOn ℝ Set.univ H) (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (k : ℕ) (s' : F₁) :
    H (s (k + 1)) - ⟪c (k + 1), s (k + 1)⟫_ℝ ≤ H s' - ⟪c (k + 1), s'⟫_ℝ := by
  have hs_opt := (hadmm k).2.1
  have hc_upd := (hadmm k).2.2.2.1
  rw [hc_upd]
  refine convex_augLag_substep_ineq hH ρ (F (q (k + 1))) (c k) (s (k + 1)) s' fun u ↦ ?_
  have hle := hs_opt u
  simp only [twoBlockAugLagrangian_def] at hle
  linarith

/-- **Convex `d`-substep variational inequality** (requiring only convexity of `G`, with no
differentiability): along any `IsTwoBlockADMMSeq`, for all `k : ℕ` and `d' : F₂`,
`G (d (k + 1)) - ⟪b (k + 1), d (k + 1)⟫_ℝ ≤ G d' - ⟪b (k + 1), d'⟫_ℝ`. -/
theorem isMin_d_subproblem_implies {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hG : ConvexOn ℝ Set.univ G) (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (k : ℕ) (d' : F₂) :
    G (d (k + 1)) - ⟪b (k + 1), d (k + 1)⟫_ℝ ≤ G d' - ⟪b (k + 1), d'⟫_ℝ := by
  have hd_opt := (hadmm k).2.2.1
  have hb_upd := (hadmm k).2.2.2.2
  rw [hb_upd]
  refine convex_augLag_substep_ineq hG lam (Φ (q (k + 1))) (b k) (d (k + 1)) d' fun u ↦ ?_
  have hle := hd_opt u
  simp only [twoBlockAugLagrangian_def] at hle
  linarith

/-- Step monotonicity of the first residual for `k ≥ 1`:
`0 ≤ ⟪F (q (k + 2)) - s (k + 2), s (k + 2) - s (k + 1)⟫_ℝ`. -/
theorem inner_residual_fst_sub_nonneg {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} (hρ : 0 < ρ) {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hH : ConvexOn ℝ Set.univ H) (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (k : ℕ) :
    0 ≤ ⟪F (q (k + 2)) - s (k + 2), s (k + 2) - s (k + 1)⟫_ℝ := by
  have h1 := isMin_s_subproblem_implies hH hadmm (k + 1) (s (k + 1))
  have h2 := isMin_s_subproblem_implies hH hadmm k (s (k + 2))
  have hdiff : 0 ≤ ⟪c (k + 2) - c (k + 1), s (k + 2) - s (k + 1)⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [(hadmm (k + 1)).2.2.2.1, add_sub_cancel_left, real_inner_smul_left] at hdiff
  exact nonneg_of_mul_nonneg_right hdiff hρ

/-- Step monotonicity of the second residual for `k ≥ 1`:
`0 ≤ ⟪Φ (q (k + 2)) - d (k + 2), d (k + 2) - d (k + 1)⟫_ℝ`. -/
theorem inner_residual_snd_sub_nonneg {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} (hlam : 0 < lam) {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hG : ConvexOn ℝ Set.univ G) (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (k : ℕ) :
    0 ≤ ⟪Φ (q (k + 2)) - d (k + 2), d (k + 2) - d (k + 1)⟫_ℝ := by
  have h1 := isMin_d_subproblem_implies hG hadmm (k + 1) (d (k + 1))
  have h2 := isMin_d_subproblem_implies hG hadmm k (d (k + 2))
  have hdiff : 0 ≤ ⟪b (k + 2) - b (k + 1), d (k + 2) - d (k + 1)⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [(hadmm (k + 1)).2.2.2.2, add_sub_cancel_left, real_inner_smul_left] at hdiff
  exact nonneg_of_mul_nonneg_right hdiff hlam

end ConvexSubsteps

section Convergence

variable {E F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]

/-- Linearized `q`-variational inequality at step `k` relative to reference point `qStar`:
`⟪c (k + 1) + ρ • (s (k + 1) - s k), F (q (k + 1)) - F qStar⟫_ℝ +
  ⟪b (k + 1) + lam • (d (k + 1) - d k), Φ (q (k + 1)) - Φ qStar⟫_ℝ ≤ 0`. -/
def IsLinearizedQStep (F : E → F₁) (Φ : E → F₂) (lam ρ : ℝ) (qStar : E)
    (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) (k : ℕ) : Prop :=
  ⟪c (k + 1) + ρ • (s (k + 1) - s k), F (q (k + 1)) - F qStar⟫_ℝ +
    ⟪b (k + 1) + lam • (d (k + 1) - d k), Φ (q (k + 1)) - Φ qStar⟫_ℝ ≤ 0

/-- Definitional unfolding of `PaperLib.Optimization.IsLinearizedQStep`. -/
theorem isLinearizedQStep_def (F : E → F₁) (Φ : E → F₂) (lam ρ : ℝ) (qStar : E)
    (q : ℕ → E) (s c : ℕ → F₁) (d b : ℕ → F₂) (k : ℕ) :
    IsLinearizedQStep F Φ lam ρ qStar q s c d b k ↔
      ⟪c (k + 1) + ρ • (s (k + 1) - s k), F (q (k + 1)) - F qStar⟫_ℝ +
        ⟪b (k + 1) + lam • (d (k + 1) - d k), Φ (q (k + 1)) - Φ qStar⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- **Affine constraint automatic satisfaction**: whenever `F q = A₁ q + y₁` and `Φ q = A₂ q + y₂`
are affine maps (`A₁ : E →ₗ[ℝ] F₁`, `A₂ : E →ₗ[ℝ] F₂`), every `IsTwoBlockADMMSeq` satisfies
`IsLinearizedQStep` with exact equality `0 = 0` at every step `k` and arbitrary `qStar`. -/
theorem isLinearizedQStep_of_affine [AddCommGroup E] [Module ℝ E]
    {H : F₁ → ℝ} {G : F₂ → ℝ}
    (A₁ : E →ₗ[ℝ] F₁) (y₁ : F₁) (A₂ : E →ₗ[ℝ] F₂) (y₂ : F₂)
    {lam ρ : ℝ} {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hadmm : IsTwoBlockADMMSeq H G (fun x ↦ A₁ x + y₁) (fun x ↦ A₂ x + y₂) lam ρ q s c d b)
    (qStar : E) (k : ℕ) :
    IsLinearizedQStep (fun x ↦ A₁ x + y₁) (fun x ↦ A₂ x + y₂) lam ρ qStar q s c d b k := by
  rw [isLinearizedQStep_def]
  let q₁ : E := q (k + 1)
  let f₁ : F₁ := A₁ q₁ + y₁
  let g₁ : F₂ := A₂ q₁ + y₂
  let v₁ : F₁ := A₁ (qStar - q₁)
  let v₂ : F₂ := A₂ (qStar - q₁)
  let L₁ : F₁ := c k + ρ • (f₁ - s k)
  let L₂ : F₂ := b k + lam • (g₁ - d k)
  have hlin_c : c (k + 1) + ρ • (s (k + 1) - s k) = L₁ := by
    rw [(hadmm k).2.2.2.1, add_assoc, ← smul_add]
    dsimp only [L₁, f₁, q₁]
    congr 2
    abel
  have hlin_b : b (k + 1) + lam • (d (k + 1) - d k) = L₂ := by
    rw [(hadmm k).2.2.2.2, add_assoc, ← smul_add]
    dsimp only [L₂, g₁, q₁]
    congr 2
    abel
  have hpoly (t : ℝ) : 0 ≤ t * (⟪L₁, v₁⟫_ℝ + ⟪L₂, v₂⟫_ℝ) +
      t ^ 2 * ((ρ / 2) * ‖v₁‖ ^ 2 + (lam / 2) * ‖v₂‖ ^ 2) := by
    have hopt := (hadmm k).1 (q₁ + t • (qStar - q₁))
    have hF_t : A₁ (q₁ + t • (qStar - q₁)) + y₁ = f₁ + t • v₁ := by
      simp only [map_add, map_smul, f₁, v₁]; abel
    have hΦ_t : A₂ (q₁ + t • (qStar - q₁)) + y₂ = g₁ + t • v₂ := by
      simp only [map_add, map_smul, g₁, v₂]; abel
    simp only [twoBlockAugLagrangian_def] at hopt
    change H (s k) + G (d k) + ⟪c k, f₁ - s k⟫_ℝ + ⟪b k, g₁ - d k⟫_ℝ +
        (ρ / 2) * ‖s k - f₁‖ ^ 2 + (lam / 2) * ‖d k - g₁‖ ^ 2 ≤
      H (s k) + G (d k) + ⟪c k, (A₁ (q₁ + t • (qStar - q₁)) + y₁) - s k⟫_ℝ +
        ⟪b k, (A₂ (q₁ + t • (qStar - q₁)) + y₂) - d k⟫_ℝ +
        (ρ / 2) * ‖s k - (A₁ (q₁ + t • (qStar - q₁)) + y₁)‖ ^ 2 +
        (lam / 2) * ‖d k - (A₂ (q₁ + t • (qStar - q₁)) + y₂)‖ ^ 2 at hopt
    rw [hF_t, hΦ_t] at hopt
    have hL₁ : ⟪L₁, v₁⟫_ℝ = ⟪c k, v₁⟫_ℝ + ρ * ⟪f₁ - s k, v₁⟫_ℝ := by
      dsimp only [L₁]; rw [inner_add_left, real_inner_smul_left]
    have hL₂ : ⟪L₂, v₂⟫_ℝ = ⟪b k, v₂⟫_ℝ + lam * ⟪g₁ - d k, v₂⟫_ℝ := by
      dsimp only [L₂]; rw [inner_add_left, real_inner_smul_left]
    have hneg₁ : ⟪s k - f₁, v₁⟫_ℝ = -⟪f₁ - s k, v₁⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    have hneg₂ : ⟪d k - g₁, v₂⟫_ℝ = -⟪g₁ - d k, v₂⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    have hs_norm : ‖s k - (f₁ + t • v₁)‖ ^ 2 =
        ‖s k - f₁‖ ^ 2 + 2 * t * ⟪f₁ - s k, v₁⟫_ℝ + t ^ 2 * ‖v₁‖ ^ 2 := by
      rw [show s k - (f₁ + t • v₁) = (s k - f₁) - t • v₁ by abel, norm_sub_sq_real,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hneg₁]
      ring
    have hd_norm : ‖d k - (g₁ + t • v₂)‖ ^ 2 =
        ‖d k - g₁‖ ^ 2 + 2 * t * ⟪g₁ - d k, v₂⟫_ℝ + t ^ 2 * ‖v₂‖ ^ 2 := by
      rw [show d k - (g₁ + t • v₂) = (d k - g₁) - t • v₂ by abel, norm_sub_sq_real,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hneg₂]
      ring
    have hf_in : ⟪c k, f₁ + t • v₁ - s k⟫_ℝ = ⟪c k, f₁ - s k⟫_ℝ + t * ⟪c k, v₁⟫_ℝ := by
      rw [show f₁ + t • v₁ - s k = (f₁ - s k) + t • v₁ by abel, inner_add_right,
        real_inner_smul_right]
    have hg_in : ⟪b k, g₁ + t • v₂ - d k⟫_ℝ = ⟪b k, g₁ - d k⟫_ℝ + t * ⟪b k, v₂⟫_ℝ := by
      rw [show g₁ + t • v₂ - d k = (g₁ - d k) + t • v₂ by abel, inner_add_right,
        real_inner_smul_right]
    rw [hf_in, hg_in, hs_norm, hd_norm] at hopt
    rw [hL₁, hL₂]
    linarith
  let α : ℝ := ⟪L₁, v₁⟫_ℝ + ⟪L₂, v₂⟫_ℝ
  let β : ℝ := (ρ / 2) * ‖v₁‖ ^ 2 + (lam / 2) * ‖v₂‖ ^ 2
  have hα0 : α = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hα_pos : 0 < -α := neg_pos.mpr hneg
      let s₀ : ℝ := (-α) / (2 * (|β| + 1))
      have hs₀_pos : 0 < s₀ := div_pos hα_pos (by positivity)
      have hquad : 0 ≤ s₀ * α + s₀ ^ 2 * β := hpoly s₀
      have hβ_le : β ≤ |β| := le_abs_self β
      have hmul_le : s₀ ^ 2 * β ≤ s₀ * (-α / 2) := by
        calc
          s₀ ^ 2 * β ≤ s₀ ^ 2 * |β| := mul_le_mul_of_nonneg_left hβ_le (sq_nonneg _)
          _ ≤ s₀ ^ 2 * (|β| + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ = s₀ * (-α / 2) := by
              dsimp [s₀]; field_simp [show |β| + 1 ≠ 0 by positivity]
      nlinarith
    · let s₀ : ℝ := -α / (2 * (|β| + 1))
      have hs₀_neg : s₀ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (by positivity)
      have hquad : 0 ≤ s₀ * α + s₀ ^ 2 * β := hpoly s₀
      have hβ_le : β ≤ |β| := le_abs_self β
      have hmul_le : s₀ ^ 2 * β ≤ (-s₀) * (α / 2) := by
        calc
          s₀ ^ 2 * β ≤ s₀ ^ 2 * |β| := mul_le_mul_of_nonneg_left hβ_le (sq_nonneg _)
          _ ≤ s₀ ^ 2 * (|β| + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ = (-s₀) * (α / 2) := by
              dsimp [s₀]; field_simp [show |β| + 1 ≠ 0 by positivity]
      nlinarith
  change ⟪c (k + 1) + ρ • (s (k + 1) - s k), (A₁ (q (k + 1)) + y₁) - (A₁ qStar + y₁)⟫_ℝ +
    ⟪b (k + 1) + lam • (d (k + 1) - d k), (A₂ (q (k + 1)) + y₂) - (A₂ qStar + y₂)⟫_ℝ ≤ 0
  rw [hlin_c, hlin_b, show (A₁ q₁ + y₁) - (A₁ qStar + y₁) = -v₁ by
      dsimp only [v₁, q₁]; rw [map_sub]; abel,
    show (A₂ q₁ + y₂) - (A₂ qStar + y₂) = -v₂ by
      dsimp only [v₂, q₁]; rw [map_sub]; abel,
    inner_neg_right, inner_neg_right]
  linarith [hα0]

/-- **Upper objective estimate** under `IsLinearizedQStep`:
`(H (s (k + 1)) + G (d (k + 1))) - (H s* + G d*) ≤
  -ρ ⟪s (k + 1) - s k, F (q (k + 1)) - F q*⟫ - lam ⟪d (k + 1) - d k, Φ (q (k + 1)) - Φ q*⟫ -
    ⟪c (k + 1), F (q (k + 1)) - s (k + 1)⟫ - ⟪b (k + 1), Φ (q (k + 1)) - d (k + 1)⟫`. -/
theorem twoBlock_obj_sub_star_le {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    {k : ℕ} (hq : IsLinearizedQStep F Φ lam ρ qStar q s c d b k) :
    (H (s (k + 1)) + G (d (k + 1))) - (H sStar + G dStar) ≤
      -(ρ * ⟪s (k + 1) - s k, F (q (k + 1)) - F qStar⟫_ℝ) -
        lam * ⟪d (k + 1) - d k, Φ (q (k + 1)) - Φ qStar⟫_ℝ -
        ⟪c (k + 1), F (q (k + 1)) - s (k + 1)⟫_ℝ -
        ⟪b (k + 1), Φ (q (k + 1)) - d (k + 1)⟫_ℝ := by
  have hs := isMin_s_subproblem_implies hH hadmm k sStar
  have hd := isMin_d_subproblem_implies hG hadmm k dStar
  have hfst := hsad.feasible_fst
  have hsnd := hsad.feasible_snd
  have hlin_s : ⟪c (k + 1), s (k + 1) - sStar⟫_ℝ =
      ⟪c (k + 1), F (q (k + 1)) - F qStar⟫_ℝ - ⟪c (k + 1), F (q (k + 1)) - s (k + 1)⟫_ℝ := by
    rw [hfst, ← inner_sub_right]; congr 1; abel
  have hlin_d : ⟪b (k + 1), d (k + 1) - dStar⟫_ℝ =
      ⟪b (k + 1), Φ (q (k + 1)) - Φ qStar⟫_ℝ - ⟪b (k + 1), Φ (q (k + 1)) - d (k + 1)⟫_ℝ := by
    rw [hsnd, ← inner_sub_right]; congr 1; abel
  have hs' : H (s (k + 1)) - H sStar ≤ ⟪c (k + 1), s (k + 1) - sStar⟫_ℝ := by
    rw [inner_sub_right]; linarith
  have hd' : G (d (k + 1)) - G dStar ≤ ⟪b (k + 1), d (k + 1) - dStar⟫_ℝ := by
    rw [inner_sub_right]; linarith
  have hq' : ⟪c (k + 1), F (q (k + 1)) - F qStar⟫_ℝ +
      ρ * ⟪s (k + 1) - s k, F (q (k + 1)) - F qStar⟫_ℝ +
      ⟪b (k + 1), Φ (q (k + 1)) - Φ qStar⟫_ℝ +
      lam * ⟪d (k + 1) - d k, Φ (q (k + 1)) - Φ qStar⟫_ℝ ≤ 0 := by
    rw [isLinearizedQStep_def, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at hq
    linarith
  linarith

/-- Quadratic Lyapunov functional for two-block ADMM:
`V(s, d, b, c) = ρ ‖s - s*‖² + lam ‖d - d*‖² + ρ⁻¹ ‖c - c*‖² + lam⁻¹ ‖b - b*‖²`. -/
noncomputable def twoBlockADMMLyapunov (lam ρ : ℝ) (sStar cStar : F₁) (dStar bStar : F₂)
    (s c : F₁) (d b : F₂) : ℝ :=
  ρ * ‖s - sStar‖ ^ 2 + lam * ‖d - dStar‖ ^ 2 +
    ρ⁻¹ * ‖c - cStar‖ ^ 2 + lam⁻¹ * ‖b - bStar‖ ^ 2

omit [InnerProductSpace ℝ F₁] [InnerProductSpace ℝ F₂] in
/-- Definitional unfolding of `PaperLib.Optimization.twoBlockADMMLyapunov`. -/
theorem twoBlockADMMLyapunov_def (lam ρ : ℝ) (sStar cStar : F₁) (dStar bStar : F₂)
    (s c : F₁) (d b : F₂) :
    twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar s c d b =
      ρ * ‖s - sStar‖ ^ 2 + lam * ‖d - dStar‖ ^ 2 +
        ρ⁻¹ * ‖c - cStar‖ ^ 2 + lam⁻¹ * ‖b - bStar‖ ^ 2 := by
  rfl

omit [InnerProductSpace ℝ F₁] [InnerProductSpace ℝ F₂] in
/-- Nonnegativity of `twoBlockADMMLyapunov` when `0 ≤ lam` and `0 ≤ ρ`. -/
theorem twoBlockADMMLyapunov_nonneg {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    (sStar cStar : F₁) (dStar bStar : F₂) (s c : F₁) (d b : F₂) :
    0 ≤ twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar s c d b := by
  rw [twoBlockADMMLyapunov_def]
  positivity

private lemma lyapunov_block_identity {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ρ : ℝ} (hρ : ρ ≠ 0) (s₀ s₁ sStar c₀ c₁ cStar fq : V)
    (hupd : c₁ = c₀ + ρ • (fq - s₁)) :
    2 * ⟪c₁ - cStar, fq - s₁⟫_ℝ + 2 * ρ * ⟪s₁ - s₀, fq - sStar⟫_ℝ =
      ρ * ‖s₁ - s₀ + (fq - s₁)‖ ^ 2 + ρ * ‖s₁ - sStar‖ ^ 2 - ρ * ‖s₀ - sStar‖ ^ 2 +
        ρ⁻¹ * (‖c₁ - cStar‖ ^ 2 - ‖c₀ - cStar‖ ^ 2) := by
  let r : V := fq - s₁
  have hr_eq : r = ρ⁻¹ • (c₁ - c₀) := by
    rw [show c₁ - c₀ = ρ • r by rw [hupd]; dsimp only [r]; abel, smul_smul,
      inv_mul_cancel₀ hρ, one_smul]
  have h1 : 2 * ⟪c₁ - cStar, r⟫_ℝ =
      ρ⁻¹ * (‖c₁ - cStar‖ ^ 2 - ‖c₀ - cStar‖ ^ 2) + ρ * ‖r‖ ^ 2 := by
    have hsplit : c₁ - cStar = (c₀ - cStar) + (c₁ - c₀) := by abel
    have hc_r : ⟪c₀ - cStar, r⟫_ℝ = ρ⁻¹ * ⟪c₀ - cStar, c₁ - c₀⟫_ℝ := by
      rw [hr_eq, real_inner_smul_right]
    have hrr : ⟪c₁ - c₀, r⟫_ℝ = ρ * ‖r‖ ^ 2 := by
      rw [show c₁ - c₀ = ρ • r by rw [hupd]; dsimp only [r]; abel,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm : ‖c₁ - cStar‖ ^ 2 - ‖c₀ - cStar‖ ^ 2 =
        2 * ⟪c₀ - cStar, c₁ - c₀⟫_ℝ + ‖c₁ - c₀‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]; ring
    have hnorm_c : ‖c₁ - c₀‖ ^ 2 = ρ ^ 2 * ‖r‖ ^ 2 := by
      rw [show c₁ - c₀ = ρ • r by rw [hupd]; dsimp only [r]; abel,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc_add : ⟪c₁ - cStar, r⟫_ℝ = ⟪c₀ - cStar, r⟫_ℝ + ⟪c₁ - c₀, r⟫_ℝ := by
      rw [hsplit, inner_add_left]
    rw [hc_add, hc_r, hrr]
    have hcross : 2 * ⟪c₀ - cStar, c₁ - c₀⟫_ℝ =
        ‖c₁ - cStar‖ ^ 2 - ‖c₀ - cStar‖ ^ 2 - ρ ^ 2 * ‖r‖ ^ 2 := by
      linarith [hnorm, hnorm_c]
    rw [show 2 * (ρ⁻¹ * ⟪c₀ - cStar, c₁ - c₀⟫_ℝ + ρ * ‖r‖ ^ 2) =
        ρ⁻¹ * (2 * ⟪c₀ - cStar, c₁ - c₀⟫_ℝ) + 2 * ρ * ‖r‖ ^ 2 by ring, hcross]
    field_simp [hρ]
    ring
  have h2 : 2 * ρ * ⟪s₁ - s₀, fq - sStar⟫_ℝ + ρ * ‖r‖ ^ 2 =
      ρ * ‖s₁ - s₀ + r‖ ^ 2 + ρ * ‖s₁ - sStar‖ ^ 2 - ρ * ‖s₀ - sStar‖ ^ 2 := by
    have hfq : fq - sStar = (s₁ - s₀) + (s₀ - sStar) + r := by
      dsimp only [r]; abel
    have hstep1 : 2 * ρ * ⟪s₁ - s₀, fq - sStar⟫_ℝ + ρ * ‖r‖ ^ 2 =
        ρ * ‖s₁ - s₀ + r‖ ^ 2 +
          ρ * (2 * ⟪s₁ - s₀, s₀ - sStar⟫_ℝ + ‖s₁ - s₀‖ ^ 2) := by
      rw [hfq, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]
      ring
    have hstep2 : 2 * ⟪s₁ - s₀, s₀ - sStar⟫_ℝ + ‖s₁ - s₀‖ ^ 2 =
        ‖s₁ - sStar‖ ^ 2 - ‖s₀ - sStar‖ ^ 2 := by
      rw [show s₁ - sStar = (s₀ - sStar) + (s₁ - s₀) by abel, norm_add_sq_real,
        real_inner_comm (s₀ - sStar) (s₁ - s₀)]
      ring
    rw [hstep1, hstep2]
    ring
  change 2 * ⟪c₁ - cStar, r⟫_ℝ + 2 * ρ * ⟪s₁ - s₀, fq - sStar⟫_ℝ =
    ρ * ‖s₁ - s₀ + r‖ ^ 2 + ρ * ‖s₁ - sStar‖ ^ 2 - ρ * ‖s₀ - sStar‖ ^ 2 +
      ρ⁻¹ * (‖c₁ - cStar‖ ^ 2 - ‖c₀ - cStar‖ ^ 2)
  linarith

/-- **One-step Lyapunov descent inequality** (for `k ≥ 1`, indexed as `k + 1` in `ℕ`):
`V_{k+2} + ρ ‖s_{k+2} - s_{k+1}‖² + ρ ‖R_s^{k+2}‖² +`
`lam ‖d_{k+2} - d_{k+1}‖² + lam ‖R_d^{k+2}‖² ≤ V_{k+1}`. -/
theorem twoBlockADMMLyapunov_succ_le {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    {k : ℕ} (hq : IsLinearizedQStep F Φ lam ρ qStar q s c d b (k + 1)) :
    twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar
        (s (k + 2)) (c (k + 2)) (d (k + 2)) (b (k + 2)) +
        ρ * ‖s (k + 2) - s (k + 1)‖ ^ 2 + ρ * ‖F (q (k + 2)) - s (k + 2)‖ ^ 2 +
        lam * ‖d (k + 2) - d (k + 1)‖ ^ 2 + lam * ‖Φ (q (k + 2)) - d (k + 2)‖ ^ 2 ≤
      twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar
        (s (k + 1)) (c (k + 1)) (d (k + 1)) (b (k + 1)) := by
  have hlow := twoBlock_obj_sub_le_of_isSaddlePoint hsad (s (k + 2)) (d (k + 2)) (q (k + 2))
  have hupp := twoBlock_obj_sub_star_le hsad hH hG hadmm hq
  change (H (s (k + 2)) + G (d (k + 2))) - (H sStar + G dStar) ≤
    -(ρ * ⟪s (k + 2) - s (k + 1), F (q (k + 2)) - F qStar⟫_ℝ) -
      lam * ⟪d (k + 2) - d (k + 1), Φ (q (k + 2)) - Φ qStar⟫_ℝ -
      ⟪c (k + 2), F (q (k + 2)) - s (k + 2)⟫_ℝ -
      ⟪b (k + 2), Φ (q (k + 2)) - d (k + 2)⟫_ℝ at hupp
  have hcomb : 2 * ⟪c (k + 2) - cStar, F (q (k + 2)) - s (k + 2)⟫_ℝ +
      2 * ρ * ⟪s (k + 2) - s (k + 1), F (q (k + 2)) - F qStar⟫_ℝ +
      (2 * ⟪b (k + 2) - bStar, Φ (q (k + 2)) - d (k + 2)⟫_ℝ +
      2 * lam * ⟪d (k + 2) - d (k + 1), Φ (q (k + 2)) - Φ qStar⟫_ℝ) ≤ 0 := by
    have hin1 : ⟪c (k + 2) - cStar, F (q (k + 2)) - s (k + 2)⟫_ℝ =
        ⟪c (k + 2), F (q (k + 2)) - s (k + 2)⟫_ℝ - ⟪cStar, F (q (k + 2)) - s (k + 2)⟫_ℝ :=
      inner_sub_left _ _ _
    have hin2 : ⟪b (k + 2) - bStar, Φ (q (k + 2)) - d (k + 2)⟫_ℝ =
        ⟪b (k + 2), Φ (q (k + 2)) - d (k + 2)⟫_ℝ - ⟪bStar, Φ (q (k + 2)) - d (k + 2)⟫_ℝ :=
      inner_sub_left _ _ _
    linarith
  have hid1 := lyapunov_block_identity hρ.ne' (s (k + 1)) (s (k + 2)) (F qStar)
    (c (k + 1)) (c (k + 2)) cStar (F (q (k + 2))) (hadmm (k + 1)).2.2.2.1
  have hid2 := lyapunov_block_identity hlam.ne' (d (k + 1)) (d (k + 2)) (Φ qStar)
    (b (k + 1)) (b (k + 2)) bStar (Φ (q (k + 2))) (hadmm (k + 1)).2.2.2.2
  have hcomb' : 2 * ⟪c (k + 2) - cStar, F (q (k + 2)) - s (k + 2)⟫_ℝ +
      2 * ρ * ⟪s (k + 2) - s (k + 1), F (q (k + 2)) - F qStar⟫_ℝ +
      (2 * ⟪b (k + 2) - bStar, Φ (q (k + 2)) - d (k + 2)⟫_ℝ +
      2 * lam * ⟪d (k + 2) - d (k + 1), Φ (q (k + 2)) - Φ qStar⟫_ℝ) =
      ρ * ‖s (k + 2) - s (k + 1) + (F (q (k + 2)) - s (k + 2))‖ ^ 2 +
        ρ * ‖s (k + 2) - sStar‖ ^ 2 - ρ * ‖s (k + 1) - sStar‖ ^ 2 +
        ρ⁻¹ * (‖c (k + 2) - cStar‖ ^ 2 - ‖c (k + 1) - cStar‖ ^ 2) +
      (lam * ‖d (k + 2) - d (k + 1) + (Φ (q (k + 2)) - d (k + 2))‖ ^ 2 +
        lam * ‖d (k + 2) - dStar‖ ^ 2 - lam * ‖d (k + 1) - dStar‖ ^ 2 +
        lam⁻¹ * (‖b (k + 2) - bStar‖ ^ 2 - ‖b (k + 1) - bStar‖ ^ 2)) := by
    rw [← hsad.feasible_fst, ← hsad.feasible_snd]
    linarith [hid1, hid2]
  have hcross1 : ‖s (k + 2) - s (k + 1)‖ ^ 2 + ‖F (q (k + 2)) - s (k + 2)‖ ^ 2 ≤
      ‖s (k + 2) - s (k + 1) + (F (q (k + 2)) - s (k + 2))‖ ^ 2 := by
    rw [norm_add_sq_real]
    linarith [inner_residual_fst_sub_nonneg hρ hH hadmm k, real_inner_comm (s (k + 2) - s (k + 1))
      (F (q (k + 2)) - s (k + 2))]
  have hcross2 : ‖d (k + 2) - d (k + 1)‖ ^ 2 + ‖Φ (q (k + 2)) - d (k + 2)‖ ^ 2 ≤
      ‖d (k + 2) - d (k + 1) + (Φ (q (k + 2)) - d (k + 2))‖ ^ 2 := by
    rw [norm_add_sq_real]
    linarith [inner_residual_snd_sub_nonneg hlam hG hadmm k, real_inner_comm (d (k + 2) - d (k + 1))
      (Φ (q (k + 2)) - d (k + 2))]
  have hmul1 : ρ * (‖s (k + 2) - s (k + 1)‖ ^ 2 + ‖F (q (k + 2)) - s (k + 2)‖ ^ 2) ≤
      ρ * ‖s (k + 2) - s (k + 1) + (F (q (k + 2)) - s (k + 2))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hcross1 hρ.le
  have hmul2 : lam * (‖d (k + 2) - d (k + 1)‖ ^ 2 + ‖Φ (q (k + 2)) - d (k + 2)‖ ^ 2) ≤
      lam * ‖d (k + 2) - d (k + 1) + (Φ (q (k + 2)) - d (k + 2))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hcross2 hlam.le
  simp only [twoBlockADMMLyapunov_def]
  linarith

private lemma summable_and_tendsto_zero_of_step_decay {V a : ℕ → ℝ}
    (hV : ∀ n, 0 ≤ V n) (ha : ∀ n, 0 ≤ a n) (hdec : ∀ n, V (n + 1) + a n ≤ V n) :
    Summable a ∧ Tendsto a atTop (𝓝 0) := by
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ V 0 := by
    intro N
    have htele : V N + ∑ n ∈ Finset.range N, a n ≤ V 0 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith [hdec N]
    linarith [hV N]
  have hs : Summable a := summable_of_sum_range_le ha hsum_le
  exact ⟨hs, hs.tendsto_atTop_zero⟩

private lemma tendsto_norm_zero_of_shift_sq {W : Type*} [SeminormedAddCommGroup W]
    {f : ℕ → W} (hf : Tendsto (fun n ↦ ‖f (n + 2)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 2, tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := hf.sqrt
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

omit [InnerProductSpace ℝ F₁] [InnerProductSpace ℝ F₂] in
private lemma norm_sub_le_sqrt_div_of_lyapunov
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {s c : F₁} {d b : F₂} {V₀ : ℝ}
    (hV : twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar s c d b ≤ V₀) :
    ‖s - sStar‖ ≤ Real.sqrt (V₀ / ρ) ∧
    ‖d - dStar‖ ≤ Real.sqrt (V₀ / lam) ∧
    ‖c‖ ≤ Real.sqrt (ρ * V₀) + ‖cStar‖ ∧
    ‖b‖ ≤ Real.sqrt (lam * V₀) + ‖bStar‖ := by
  rw [twoBlockADMMLyapunov_def] at hV
  have h_s : ρ * ‖s - sStar‖ ^ 2 ≤ V₀ := by
    have : 0 ≤ lam * ‖d - dStar‖ ^ 2 + ρ⁻¹ * ‖c - cStar‖ ^ 2 +
        lam⁻¹ * ‖b - bStar‖ ^ 2 := by positivity
    linarith
  have h_d : lam * ‖d - dStar‖ ^ 2 ≤ V₀ := by
    have : 0 ≤ ρ * ‖s - sStar‖ ^ 2 + ρ⁻¹ * ‖c - cStar‖ ^ 2 +
        lam⁻¹ * ‖b - bStar‖ ^ 2 := by positivity
    linarith
  have h_c : ρ⁻¹ * ‖c - cStar‖ ^ 2 ≤ V₀ := by
    have : 0 ≤ ρ * ‖s - sStar‖ ^ 2 + lam * ‖d - dStar‖ ^ 2 +
        lam⁻¹ * ‖b - bStar‖ ^ 2 := by positivity
    linarith
  have h_b : lam⁻¹ * ‖b - bStar‖ ^ 2 ≤ V₀ := by
    have : 0 ≤ ρ * ‖s - sStar‖ ^ 2 + lam * ‖d - dStar‖ ^ 2 +
        ρ⁻¹ * ‖c - cStar‖ ^ 2 := by positivity
    linarith
  have hs_n : ‖s - sStar‖ ≤ Real.sqrt (V₀ / ρ) := by
    calc ‖s - sStar‖ = Real.sqrt (‖s - sStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (V₀ / ρ) := Real.sqrt_le_sqrt ((le_div_iff₀' hρ).mpr h_s)
  have hd_n : ‖d - dStar‖ ≤ Real.sqrt (V₀ / lam) := by
    calc ‖d - dStar‖ = Real.sqrt (‖d - dStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (V₀ / lam) := Real.sqrt_le_sqrt ((le_div_iff₀' hlam).mpr h_d)
  have hc_n : ‖c‖ ≤ Real.sqrt (ρ * V₀) + ‖cStar‖ := by
    have h2 : ‖c - cStar‖ ^ 2 ≤ ρ * V₀ := by
      have := mul_le_mul_of_nonneg_left h_c hρ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at this
    have h3 : ‖c - cStar‖ ≤ Real.sqrt (ρ * V₀) := by
      calc ‖c - cStar‖ = Real.sqrt (‖c - cStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (ρ * V₀) := Real.sqrt_le_sqrt h2
    calc ‖c‖ = ‖(c - cStar) + cStar‖ := by congr 1; abel
      _ ≤ ‖c - cStar‖ + ‖cStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt (ρ * V₀) + ‖cStar‖ := add_le_add h3 le_rfl
  have hb_n : ‖b‖ ≤ Real.sqrt (lam * V₀) + ‖bStar‖ := by
    have h2 : ‖b - bStar‖ ^ 2 ≤ lam * V₀ := by
      have := mul_le_mul_of_nonneg_left h_b hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    have h3 : ‖b - bStar‖ ≤ Real.sqrt (lam * V₀) := by
      calc ‖b - bStar‖ = Real.sqrt (‖b - bStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (lam * V₀) := Real.sqrt_le_sqrt h2
    calc ‖b‖ = ‖(b - bStar) + bStar‖ := by congr 1; abel
      _ ≤ ‖b - bStar‖ + ‖bStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt (lam * V₀) + ‖bStar‖ := add_le_add h3 le_rfl
  exact ⟨hs_n, hd_n, hc_n, hb_n⟩

private lemma norm_obj_gap_le_of_bounds
    {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ C₁ C₂ C₃ C₄ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {s c sPrev : F₁} {d b dPrev : F₂} {q : E}
    (hlow : (H sStar + G dStar) - (H s + G d) ≤ ⟪cStar, F q - s⟫_ℝ + ⟪bStar, Φ q - d⟫_ℝ)
    (hupp : (H s + G d) - (H sStar + G dStar) ≤
      -(ρ * ⟪s - sPrev, F q - F qStar⟫_ℝ) - lam * ⟪d - dPrev, Φ q - Φ qStar⟫_ℝ -
        ⟪c, F q - s⟫_ℝ - ⟪b, Φ q - d⟫_ℝ)
    (hc : ‖c‖ ≤ C₁) (hb : ‖b‖ ≤ C₂)
    (hFq : ‖F q - F qStar‖ ≤ C₃) (hΦq : ‖Φ q - Φ qStar‖ ≤ C₄) :
    |(H s + G d) - (H sStar + G dStar)| ≤
      max (‖cStar‖ * ‖F q - s‖ + ‖bStar‖ * ‖Φ q - d‖)
        (ρ * ‖s - sPrev‖ * C₃ + lam * ‖d - dPrev‖ * C₄ + C₁ * ‖F q - s‖ + C₂ * ‖Φ q - d‖) := by
  have hl_cs : ⟪cStar, F q - s⟫_ℝ + ⟪bStar, Φ q - d⟫_ℝ ≤
      ‖cStar‖ * ‖F q - s‖ + ‖bStar‖ * ‖Φ q - d‖ :=
    add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
  have hr_1 : -(ρ * ⟪s - sPrev, F q - F qStar⟫_ℝ) ≤ ρ * ‖s - sPrev‖ * C₃ := by
    have h1 : -⟪s - sPrev, F q - F qStar⟫_ℝ ≤ ‖s - sPrev‖ * ‖F q - F qStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : ρ * (-⟪s - sPrev, F q - F qStar⟫_ℝ) ≤ ρ * (‖s - sPrev‖ * ‖F q - F qStar‖) :=
      mul_le_mul_of_nonneg_left h1 hρ
    have h3 : ρ * ‖s - sPrev‖ * ‖F q - F qStar‖ ≤ ρ * ‖s - sPrev‖ * C₃ :=
      mul_le_mul_of_nonneg_left hFq (mul_nonneg hρ (norm_nonneg _))
    linarith
  have hr_2 : -(lam * ⟪d - dPrev, Φ q - Φ qStar⟫_ℝ) ≤ lam * ‖d - dPrev‖ * C₄ := by
    have h1 : -⟪d - dPrev, Φ q - Φ qStar⟫_ℝ ≤ ‖d - dPrev‖ * ‖Φ q - Φ qStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : lam * (-⟪d - dPrev, Φ q - Φ qStar⟫_ℝ) ≤ lam * (‖d - dPrev‖ * ‖Φ q - Φ qStar‖) :=
      mul_le_mul_of_nonneg_left h1 hlam
    have h3 : lam * ‖d - dPrev‖ * ‖Φ q - Φ qStar‖ ≤ lam * ‖d - dPrev‖ * C₄ :=
      mul_le_mul_of_nonneg_left hΦq (mul_nonneg hlam (norm_nonneg _))
    linarith
  have hr_3 : -⟪c, F q - s⟫_ℝ ≤ C₁ * ‖F q - s‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  have hr_4 : -⟪b, Φ q - d⟫_ℝ ≤ C₂ * ‖Φ q - d‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  have hmax1 : ‖cStar‖ * ‖F q - s‖ + ‖bStar‖ * ‖Φ q - d‖ ≤
      max (‖cStar‖ * ‖F q - s‖ + ‖bStar‖ * ‖Φ q - d‖)
        (ρ * ‖s - sPrev‖ * C₃ + lam * ‖d - dPrev‖ * C₄ + C₁ * ‖F q - s‖ + C₂ * ‖Φ q - d‖) :=
    le_max_left _ _
  have hmax2 :
      ρ * ‖s - sPrev‖ * C₃ + lam * ‖d - dPrev‖ * C₄ + C₁ * ‖F q - s‖ + C₂ * ‖Φ q - d‖ ≤
      max (‖cStar‖ * ‖F q - s‖ + ‖bStar‖ * ‖Φ q - d‖)
        (ρ * ‖s - sPrev‖ * C₃ + lam * ‖d - dPrev‖ * C₄ + C₁ * ‖F q - s‖ + C₂ * ‖Φ q - d‖) :=
    le_max_right _ _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_admm_obj_of_bounds
    {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ V₀ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (hq : ∀ k, IsLinearizedQStep F Φ lam ρ qStar q s c d b k)
    (hV_bd : ∀ n, twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar
      (s (n + 1)) (c (n + 1)) (d (n + 1)) (b (n + 1)) ≤ V₀)
    (hRs : Tendsto (fun k ↦ F (q k) - s k) atTop (𝓝 0))
    (hRd : Tendsto (fun k ↦ Φ (q k) - d k) atTop (𝓝 0))
    (hds : Tendsto (fun k ↦ s (k + 1) - s k) atTop (𝓝 0))
    (hdd : Tendsto (fun k ↦ d (k + 1) - d k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ H (s k) + G (d k)) atTop (𝓝 (H sStar + G dStar)) := by
  let C₁ : ℝ := Real.sqrt (ρ * V₀) + ‖cStar‖
  let C₂ : ℝ := Real.sqrt (lam * V₀) + ‖bStar‖
  have hRs_norm : Tendsto (fun n ↦ ‖F (q (n + 2)) - s (n + 2)‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hRs).comp (tendsto_add_atTop_nat 2)
  have hRd_norm : Tendsto (fun n ↦ ‖Φ (q (n + 2)) - d (n + 2)‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hRd).comp (tendsto_add_atTop_nat 2)
  have hds_norm : Tendsto (fun n ↦ ‖s (n + 2) - s (n + 1)‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hds).comp (tendsto_add_atTop_nat 1)
  have hdd_norm : Tendsto (fun n ↦ ‖d (n + 2) - d (n + 1)‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hdd).comp (tendsto_add_atTop_nat 1)
  have hL : Tendsto (fun n ↦ ‖cStar‖ * ‖F (q (n + 2)) - s (n + 2)‖ +
      ‖bStar‖ * ‖Φ (q (n + 2)) - d (n + 2)‖) atTop (𝓝 0) := by
    have hL1 := (tendsto_const_nhds (x := ‖cStar‖)).mul hRs_norm
    have hL2 := (tendsto_const_nhds (x := ‖bStar‖)).mul hRd_norm
    rw [mul_zero] at hL1 hL2
    have hL12 := hL1.add hL2
    rwa [add_zero] at hL12
  have hR₁ : Tendsto (fun n ↦ ρ * ‖s (n + 2) - s (n + 1)‖ *
      (‖F (q (n + 2)) - s (n + 2)‖ + Real.sqrt (V₀ / ρ))) atTop (𝓝 0) := by
    have ha := (tendsto_const_nhds (x := ρ)).mul hds_norm
    have hb := hRs_norm.add (tendsto_const_nhds (x := Real.sqrt (V₀ / ρ)))
    rw [mul_zero] at ha
    rw [zero_add] at hb
    have hab := ha.mul hb
    rwa [zero_mul] at hab
  have hR₂ : Tendsto (fun n ↦ lam * ‖d (n + 2) - d (n + 1)‖ *
      (‖Φ (q (n + 2)) - d (n + 2)‖ + Real.sqrt (V₀ / lam))) atTop (𝓝 0) := by
    have ha := (tendsto_const_nhds (x := lam)).mul hdd_norm
    have hb := hRd_norm.add (tendsto_const_nhds (x := Real.sqrt (V₀ / lam)))
    rw [mul_zero] at ha
    rw [zero_add] at hb
    have hab := ha.mul hb
    rwa [zero_mul] at hab
  have hR : Tendsto (fun n ↦
      ρ * ‖s (n + 2) - s (n + 1)‖ * (‖F (q (n + 2)) - s (n + 2)‖ + Real.sqrt (V₀ / ρ)) +
      lam * ‖d (n + 2) - d (n + 1)‖ * (‖Φ (q (n + 2)) - d (n + 2)‖ + Real.sqrt (V₀ / lam)) +
      C₁ * ‖F (q (n + 2)) - s (n + 2)‖ + C₂ * ‖Φ (q (n + 2)) - d (n + 2)‖) atTop (𝓝 0) := by
    have hR12 := hR₁.add hR₂
    have hR3 := (tendsto_const_nhds (x := C₁)).mul hRs_norm
    have hR4 := (tendsto_const_nhds (x := C₂)).mul hRd_norm
    rw [add_zero] at hR12
    rw [mul_zero] at hR3 hR4
    have hR123 := hR12.add hR3
    rw [add_zero] at hR123
    have hR1234 := hR123.add hR4
    rwa [add_zero] at hR1234
  have hM_tend := hL.max hR
  rw [max_self] at hM_tend
  have hgap : Tendsto (fun n ↦ (H (s (n + 2)) + G (d (n + 2))) - (H sStar + G dStar)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hM_tend
    have hbd := norm_sub_le_sqrt_div_of_lyapunov hlam hρ (hV_bd (n + 1))
    rw [Real.norm_eq_abs]
    have hFq : ‖F (q (n + 2)) - F qStar‖ ≤
        ‖F (q (n + 2)) - s (n + 2)‖ + Real.sqrt (V₀ / ρ) := by
      rw [hsad.feasible_fst]
      calc ‖F (q (n + 2)) - sStar‖ = ‖(F (q (n + 2)) - s (n + 2)) + (s (n + 2) - sStar)‖ := by
            congr 1; abel
        _ ≤ ‖F (q (n + 2)) - s (n + 2)‖ + ‖s (n + 2) - sStar‖ := norm_add_le _ _
        _ ≤ ‖F (q (n + 2)) - s (n + 2)‖ + Real.sqrt (V₀ / ρ) :=
            add_le_add le_rfl hbd.1
    have hΦq : ‖Φ (q (n + 2)) - Φ qStar‖ ≤
        ‖Φ (q (n + 2)) - d (n + 2)‖ + Real.sqrt (V₀ / lam) := by
      rw [hsad.feasible_snd]
      calc ‖Φ (q (n + 2)) - dStar‖ = ‖(Φ (q (n + 2)) - d (n + 2)) + (d (n + 2) - dStar)‖ := by
            congr 1; abel
        _ ≤ ‖Φ (q (n + 2)) - d (n + 2)‖ + ‖d (n + 2) - dStar‖ := norm_add_le _ _
        _ ≤ ‖Φ (q (n + 2)) - d (n + 2)‖ + Real.sqrt (V₀ / lam) :=
            add_le_add le_rfl hbd.2.1
    exact norm_obj_gap_le_of_bounds hlam.le hρ.le
      (twoBlock_obj_sub_le_of_isSaddlePoint hsad (s (n + 2)) (d (n + 2)) (q (n + 2)))
      (twoBlock_obj_sub_star_le hsad hH hG hadmm (hq (n + 1)))
      hbd.2.2.1 hbd.2.2.2 hFq hΦq
  rw [← tendsto_add_atTop_iff_nat 2]
  have hadd := hgap.add_const (H sStar + G dStar)
  simpa only [zero_add, sub_add_cancel] using hadd

private lemma admm_sum_decay_tendsto_zero
    {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (hq : ∀ k, IsLinearizedQStep F Φ lam ρ qStar q s c d b k) :
    Tendsto (fun n ↦
      ρ * ‖s (n + 2) - s (n + 1)‖ ^ 2 + ρ * ‖F (q (n + 2)) - s (n + 2)‖ ^ 2 +
        lam * ‖d (n + 2) - d (n + 1)‖ ^ 2 + lam * ‖Φ (q (n + 2)) - d (n + 2)‖ ^ 2)
      atTop (𝓝 0) ∧
    ∀ n, twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar
      (s (n + 1)) (c (n + 1)) (d (n + 1)) (b (n + 1)) ≤
      twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar (s 1) (c 1) (d 1) (b 1) := by
  let V : ℕ → ℝ := fun n ↦
    twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar
      (s (n + 1)) (c (n + 1)) (d (n + 1)) (b (n + 1))
  let a : ℕ → ℝ := fun n ↦
    ρ * ‖s (n + 2) - s (n + 1)‖ ^ 2 + ρ * ‖F (q (n + 2)) - s (n + 2)‖ ^ 2 +
      lam * ‖d (n + 2) - d (n + 1)‖ ^ 2 + lam * ‖Φ (q (n + 2)) - d (n + 2)‖ ^ 2
  have hV_nonneg : ∀ n, 0 ≤ V n := fun n ↦
    twoBlockADMMLyapunov_nonneg hlam.le hρ.le sStar cStar dStar bStar _ _ _ _
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ by dsimp [a]; positivity
  have hdec : ∀ n, V (n + 1) + a n ≤ V n := fun n ↦ by
    have hstep := twoBlockADMMLyapunov_succ_le hlam hρ hsad hH hG hadmm (hq (n + 1))
    dsimp only [V, a]
    simpa only [add_assoc] using hstep
  obtain ⟨-, ha_tend⟩ := summable_and_tendsto_zero_of_step_decay hV_nonneg ha_nonneg hdec
  have hV_le : ∀ n, V n ≤ V 0 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (le_add_of_nonneg_right (ha_nonneg n) |>.trans (hdec n)).trans ih
  exact ⟨ha_tend, hV_le⟩

private lemma tendsto_zero_of_const_mul_le {g a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ n, 0 ≤ g n) (ha : Tendsto a atTop (𝓝 0)) (hle : ∀ n, c * g n ≤ a n) :
    Tendsto g atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n ↦ a n / c) atTop (𝓝 0) := by
    simpa only [zero_div] using ha.div_const c
  refine squeeze_zero hg (fun n ↦ (le_div_iff₀ hc).mpr ?_) hdiv
  rw [mul_comm]
  exact hle n

private lemma tendsto_admm_four_components {f₁ f₂ f₃ f₄ : ℕ → ℝ} {ρ lam : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam)
    (hf₁ : ∀ n, 0 ≤ f₁ n) (hf₂ : ∀ n, 0 ≤ f₂ n) (hf₃ : ∀ n, 0 ≤ f₃ n) (hf₄ : ∀ n, 0 ≤ f₄ n)
    (hsum : Tendsto (fun n ↦ ρ * f₁ n + ρ * f₂ n + lam * f₃ n + lam * f₄ n) atTop (𝓝 0)) :
    Tendsto f₁ atTop (𝓝 0) ∧ Tendsto f₂ atTop (𝓝 0) ∧
      Tendsto f₃ atTop (𝓝 0) ∧ Tendsto f₄ atTop (𝓝 0) := by
  have ha₁ : ∀ n, 0 ≤ ρ * f₁ n := fun n ↦ mul_nonneg hρ.le (hf₁ n)
  have ha₂ : ∀ n, 0 ≤ ρ * f₂ n := fun n ↦ mul_nonneg hρ.le (hf₂ n)
  have ha₃ : ∀ n, 0 ≤ lam * f₃ n := fun n ↦ mul_nonneg hlam.le (hf₃ n)
  have ha₄ : ∀ n, 0 ≤ lam * f₄ n := fun n ↦ mul_nonneg hlam.le (hf₄ n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_zero_of_const_mul_le hρ hf₁ hsum fun n ↦
      le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg le_rfl (ha₂ n)) (ha₃ n)) (ha₄ n)
  · exact tendsto_zero_of_const_mul_le hρ hf₂ hsum fun n ↦
      le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le (ha₁ n) le_rfl) (ha₃ n)) (ha₄ n)
  · exact tendsto_zero_of_const_mul_le hlam hf₃ hsum fun n ↦
      le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
        (add_nonneg (ha₁ n) (ha₂ n)) le_rfl) (ha₄ n)
  · exact tendsto_zero_of_const_mul_le hlam hf₄ hsum fun n ↦
      le_add_of_nonneg_of_le (add_nonneg (add_nonneg (ha₁ n) (ha₂ n)) (ha₃ n)) le_rfl

private lemma tendsto_norm_diff_succ_zero_of_shift_sq {W : Type*} [SeminormedAddCommGroup W]
    {x : ℕ → W} (hx : Tendsto (fun n ↦ ‖x (n + 2) - x (n + 1)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
  have hx1 : Tendsto (fun n ↦ ‖x ((n + 1) + 2) - x ((n + 1) + 1)‖ ^ 2) atTop (𝓝 0) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hx2 : Tendsto (fun n ↦ ‖x (n + 1 + 2) - x (n + 2)‖ ^ 2) atTop (𝓝 0) := hx1
  exact tendsto_norm_zero_of_shift_sq (f := fun k ↦ x (k + 1) - x k) hx2

private lemma tendsto_admm_residuals
    {H : F₁ → ℝ} {G : F₂ → ℝ} {F : E → F₁} {Φ : E → F₂}
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (hq : ∀ k, IsLinearizedQStep F Φ lam ρ qStar q s c d b k) :
    Tendsto (fun k ↦ F (q k) - s k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ Φ (q k) - d k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ s (k + 1) - s k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ d (k + 1) - d k) atTop (𝓝 0) ∧
    ∀ n, twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar
      (s (n + 1)) (c (n + 1)) (d (n + 1)) (b (n + 1)) ≤
      twoBlockADMMLyapunov lam ρ sStar cStar dStar bStar (s 1) (c 1) (d 1) (b 1) := by
  obtain ⟨ha_tend, hV_le⟩ := admm_sum_decay_tendsto_zero hlam hρ hsad hH hG hadmm hq
  obtain ⟨ht_sq_s, ht_sq_Rs, ht_sq_d, ht_sq_Rd⟩ := tendsto_admm_four_components hρ hlam
    (f₁ := fun n ↦ ‖s (n + 2) - s (n + 1)‖ ^ 2)
    (f₂ := fun n ↦ ‖F (q (n + 2)) - s (n + 2)‖ ^ 2)
    (f₃ := fun n ↦ ‖d (n + 2) - d (n + 1)‖ ^ 2)
    (f₄ := fun n ↦ ‖Φ (q (n + 2)) - d (n + 2)‖ ^ 2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    ha_tend
  exact ⟨tendsto_norm_zero_of_shift_sq ht_sq_Rs, tendsto_norm_zero_of_shift_sq ht_sq_Rd,
    tendsto_norm_diff_succ_zero_of_shift_sq ht_sq_s,
    tendsto_norm_diff_succ_zero_of_shift_sq ht_sq_d, hV_le⟩

/-- **Convergence of two-block ADMM under `IsLinearizedQStep`**: if `(s*, d*, q*, b*, c*)`
is a saddle point of `L`, `H` and `G` are convex, `0 < lam`, `0 < ρ`, and `IsLinearizedQStep`
holds at every step `k`, then:
1. Both residuals converge strongly to `0`: `F (q k) - s k → 0` and `Φ (q k) - d k → 0`.
2. Both step increments converge strongly to `0`: `s (k + 1) - s k → 0` and `d (k + 1) - d k → 0`.
3. The objective sequence converges: `H (s k) + G (d k) → H s* + G d*`. -/
theorem tendsto_admm_of_isLinearizedQStep {H : F₁ → ℝ} {G : F₂ → ℝ}
    {F : E → F₁} {Φ : E → F₂} {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G F Φ lam ρ q s c d b)
    (hq : ∀ k, IsLinearizedQStep F Φ lam ρ qStar q s c d b k) :
    Tendsto (fun k ↦ F (q k) - s k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ Φ (q k) - d k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ s (k + 1) - s k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ d (k + 1) - d k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ H (s k) + G (d k)) atTop (𝓝 (H sStar + G dStar)) := by
  obtain ⟨hRs, hRd, hds, hdd, hV_le⟩ :=
    tendsto_admm_residuals hlam hρ hsad hH hG hadmm hq
  exact ⟨hRs, hRd, hds, hdd,
    tendsto_admm_obj_of_bounds hlam hρ hsad hH hG hadmm hq hV_le hRs hRd hds hdd⟩

/-- **Unconditional convergence of two-block ADMM for affine constraints**: if `F q = A₁ q + y₁`
and `Φ q = A₂ q + y₂` are affine, `(s*, d*, q*, b*, c*)` is a saddle point, `H` and `G` are
convex, and `0 < lam`, `0 < ρ`, then both residuals converge strongly to `0` and
`H (s k) + G (d k) → H s* + G d*`. -/
theorem tendsto_admm_of_affine [AddCommGroup E] [Module ℝ E]
    {H : F₁ → ℝ} {G : F₂ → ℝ}
    (A₁ : E →ₗ[ℝ] F₁) (y₁ : F₁) (A₂ : E →ₗ[ℝ] F₂) (y₂ : F₂)
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    {sStar cStar : F₁} {dStar bStar : F₂} {qStar : E}
    {q : ℕ → E} {s c : ℕ → F₁} {d b : ℕ → F₂}
    (hsad : IsTwoBlockSaddlePoint H G (fun x ↦ A₁ x + y₁) (fun x ↦ A₂ x + y₂)
      sStar dStar qStar bStar cStar)
    (hH : ConvexOn ℝ Set.univ H) (hG : ConvexOn ℝ Set.univ G)
    (hadmm : IsTwoBlockADMMSeq H G (fun x ↦ A₁ x + y₁) (fun x ↦ A₂ x + y₂) lam ρ q s c d b) :
    Tendsto (fun k ↦ A₁ (q k) + y₁ - s k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ A₂ (q k) + y₂ - d k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ H (s k) + G (d k)) atTop (𝓝 (H sStar + G dStar)) := by
  have hconv := tendsto_admm_of_isLinearizedQStep hlam hρ hsad hH hG hadmm
    (isLinearizedQStep_of_affine A₁ y₁ A₂ y₂ hadmm qStar)
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.2.2⟩

end Convergence

section Witnesses

/-- **Non-zero affine convergence witness on `ℝ`**: for `H(s) = (1 / 2) (s - 2) ^ 2`, `G(d) = |d|`,
`F(q) = q`, `Φ(q) = q`, and non-zero saddle point `(s*, d*, q*, b*, c*) = (1, 1, 1, 1, -1)`
(`H s* + G d* = 3 / 2`), the ADMM trajectory converges strongly with zero primal residual and
objective limit `3 / 2`. -/
private theorem exists_affine_admm_witness :
    ∃ (H G : ℝ → ℝ) (A₁ A₂ : ℝ →ₗ[ℝ] ℝ) (sStar dStar qStar bStar cStar : ℝ)
      (q s c d b : ℕ → ℝ),
      qStar ≠ 0 ∧ dStar ≠ 0 ∧ bStar ≠ 0 ∧ cStar ≠ 0 ∧
      ConvexOn ℝ Set.univ H ∧ ConvexOn ℝ Set.univ G ∧
      IsTwoBlockSaddlePoint H G (fun x ↦ A₁ x) (fun x ↦ A₂ x)
        sStar dStar qStar bStar cStar ∧
      IsTwoBlockADMMSeq H G (fun x ↦ A₁ x) (fun x ↦ A₂ x) 1 1 q s c d b ∧
      Tendsto (fun k ↦ A₁ (q k) - s k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ H (s k) + G (d k)) atTop (𝓝 (H sStar + G dStar)) := by
  let H : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (s - 2) ^ 2
  let G : ℝ → ℝ := fun d ↦ |d|
  have hH : ConvexOn ℝ Set.univ H := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [H, smul_eq_mul]
    have hcomb : a * x + b * y - 2 = a * (x - 2) + b * (y - 2) := by
      have : a + b = 1 := hab
      linarith
    rw [hcomb]
    nlinarith [sq_nonneg ((x - 2) - (y - 2)), mul_nonneg ha hb,
      show a * (a - 1) = -a * b by nlinarith [hab],
      show b * (b - 1) = -a * b by nlinarith [hab]]
  have hG : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa [G, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  have hsad : IsTwoBlockSaddlePoint H G (fun x ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x)
      (fun x ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x) 1 1 1 1 (-1) := fun s d q b c ↦ by
    refine ⟨?_, ?_⟩
    · simp only [twoBlockLagrangian_def, LinearMap.id_apply, sub_self, inner_zero_right, add_zero,
        le_refl]
    · simp only [twoBlockLagrangian_def, LinearMap.id_apply, H, G, RCLike.inner_apply, conj_trivial]
      have hds : 0 ≤ |d| - d := sub_nonneg.mpr (le_abs_self d)
      nlinarith [sq_nonneg (s - 1)]
  have hadmm : IsTwoBlockADMMSeq H G (fun x ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x)
      (fun x ↦ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x) 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) := fun _ ↦ by
    simp only [twoBlockAugLagrangian_def, LinearMap.id_apply, H, G, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, by norm_num, by norm_num⟩
    · nlinarith [sq_nonneg (u - 1)]
    · nlinarith [sq_nonneg (u - 1)]
    · have hds : 0 ≤ |u| - u := sub_nonneg.mpr (le_abs_self u)
      nlinarith [sq_nonneg (u - 1)]
  exact ⟨H, G, LinearMap.id, LinearMap.id, 1, 1, 1, 1, -1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ 1,
    one_ne_zero, one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
    hH, hG, hsad, hadmm, by simp, by simp [H, G]⟩

/-- **Sharpness witness at `k = 0`**: for `H(s) = (1 / 2) s ^ 2`, `G(d) = |d|`, `F = 0`, `Φ = 0`,
`ρ = 1`, `lam = 1`, saddle point `(0, 0, 0, 0, 0)`, and initial `(s₀, c₀) = (0, 2)`, step `k = 0`
gives `s₁ = 1` and `R_s^1 = -1`, violating `0 ≤ ⟪R_s^1, s₁ - s₀⟫_ℝ` (`-1 < 0`) and showing why
Lyapunov decay starts at `k ≥ 1`. -/
theorem exists_admm_step_zero_counterexample :
    ∃ (H G : ℝ → ℝ) (q : ℕ → ℝ) (s c d b : ℕ → ℝ),
      ConvexOn ℝ Set.univ H ∧ ConvexOn ℝ Set.univ G ∧
      IsTwoBlockSaddlePoint H G (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ 0) 0 0 0 0 0 ∧
      IsTwoBlockADMMSeq H G (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ 0) 1 1 q s c d b ∧
      ⟪(0 : ℝ) - s 1, s 1 - s 0⟫_ℝ < 0 := by
  let H : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2
  let G : ℝ → ℝ := fun d ↦ |d|
  let s : ℕ → ℝ
    | 0 => 0
    | k + 1 => (1 / 2 : ℝ) ^ k
  let c : ℕ → ℝ
    | 0 => 2
    | k + 1 => (1 / 2 : ℝ) ^ k
  have hH : ConvexOn ℝ Set.univ H := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [H, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hG : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa [G, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  have hsad : IsTwoBlockSaddlePoint H G (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 0 0 0 0 0 :=
    fun s' d' q' b' c' ↦ by
      simp only [twoBlockLagrangian_def, H, G, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, abs_zero, add_zero, sub_zero, inner_zero_left, inner_zero_right,
        le_refl, true_and]
      positivity
  have hadmm : IsTwoBlockADMMSeq H G (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 1 1
      (fun _ ↦ 0) s c (fun _ ↦ 0) (fun _ ↦ 0) := fun k ↦ by
    refine ⟨fun _ ↦ le_rfl, fun u ↦ ?_, fun u ↦ ?_, ?_, by simp⟩
    · cases k with
      | zero =>
        simp only [twoBlockAugLagrangian_def, H, G, s, c, abs_zero, zero_sub, zero_add,
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (u - 1)]
      | succ k =>
        simp only [twoBlockAugLagrangian_def, H, G, s, c, abs_zero, zero_sub,
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
        have hgap :
            (1 / 2 : ℝ) * u ^ 2 + -u * (1 / 2 : ℝ) ^ k + -0 * 0 + (1 / 2 : ℝ) * (u - 0) ^ 2 +
                (1 / 2 : ℝ) * (-0) ^ 2 -
              ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 +
                -((1 / 2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ k + -0 * 0 +
                (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) - 0) ^ 2 + (1 / 2 : ℝ) * (-0) ^ 2) =
              (u - (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
          rw [hpow]
          ring
        linarith [sq_nonneg (u - (1 / 2 : ℝ) ^ (k + 1))]
    · simp only [twoBlockAugLagrangian_def, H, G, zero_sub, RCLike.inner_apply,
        conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg u, sq_nonneg u]
    · cases k with
      | zero => simp [s, c]; norm_num
      | succ k =>
        simp only [s, c, zero_sub, smul_eq_mul, one_mul]
        ring
  refine ⟨H, G, fun _ ↦ 0, s, c, fun _ ↦ 0, fun _ ↦ 0, hH, hG, hsad, hadmm, by norm_num [s]⟩

private noncomputable def nonconvexPolyF (q : ℝ) : ℝ :=
  3 * q ^ 4 - 4 * q ^ 3 - (1 / 2 : ℝ) * q ^ 2 + (5 / 2 : ℝ)

private noncomputable def nonconvexHalfSeq : ℕ → ℝ
  | 0 => 0
  | n + 1 => (5 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + 1))

private lemma nonconvexHalfSeq_succ (n : ℕ) :
    nonconvexHalfSeq (n + 1) = (nonconvexHalfSeq n + 5 / 2) / 2 := by
  cases n with
  | zero => simp [nonconvexHalfSeq]; norm_num
  | succ n =>
    simp only [nonconvexHalfSeq]
    ring

private lemma tendsto_nonconvexHalfSeq : Tendsto nonconvexHalfSeq atTop (𝓝 (5 / 2 : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := ((hpow.comp (tendsto_add_atTop_nat 1)).const_sub 1).const_mul (5 / 2 : ℝ)
  have hshift : Tendsto (fun n : ℕ ↦ nonconvexHalfSeq (n + 1)) atTop (𝓝 (5 / 2 : ℝ)) := by
    simpa [nonconvexHalfSeq] using h1
  rwa [tendsto_add_atTop_iff_nat 1] at hshift

/-- **Smooth nonconvex polynomial counterexample**: on `E = F₁ = F₂ = ℝ` with convex nonnegative
`H(s) = (1 / 2) s ^ 2`, `G(d) = |d|`, linear `Φ(q) = q`, smooth polynomial
`F(q) = 3 q^4 - 4 q^3 - (1 / 2) q^2 + 5 / 2`, and `ρ = 1, lam = 10`, there exists a strict global
saddle point `(1, 1, 1, 1, 1)` (`J* = 3 / 2`) and an exact global-minimizer ADMM trajectory
starting from all zeros `(0, 0, 0, 0, 0)` along which the upper objective estimate fails at every
step and `H (s k) + G (d k) → 25 / 8 ≠ 3 / 2 = H s* + G d*`. -/
theorem exists_nonconvex_admm_counterexample :
    ∃ (H G : ℝ → ℝ) (F Φ : ℝ → ℝ) (sStar dStar qStar bStar cStar : ℝ)
      (q s c d b : ℕ → ℝ),
      ConvexOn ℝ Set.univ H ∧ ConvexOn ℝ Set.univ G ∧ ContDiff ℝ ⊤ F ∧ (∀ x, Φ x = x) ∧
      IsTwoBlockSaddlePoint H G F Φ sStar dStar qStar bStar cStar ∧
      IsTwoBlockADMMSeq H G F Φ 10 1 q s c d b ∧
      (∀ k, ¬ ((H (s (k + 1)) + G (d (k + 1))) - (H sStar + G dStar) ≤
        -(1 * ⟪s (k + 1) - s k, F (q (k + 1)) - F qStar⟫_ℝ) -
          10 * ⟪d (k + 1) - d k, Φ (q (k + 1)) - Φ qStar⟫_ℝ -
          ⟪c (k + 1), F (q (k + 1)) - s (k + 1)⟫_ℝ -
          ⟪b (k + 1), Φ (q (k + 1)) - d (k + 1)⟫_ℝ)) ∧
      Tendsto (fun k ↦ H (s k) + G (d k)) atTop (𝓝 (25 / 8 : ℝ)) ∧
      (25 / 8 : ℝ) ≠ H sStar + G dStar := by
  let H : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2
  let G : ℝ → ℝ := fun d ↦ |d|
  have hH : ConvexOn ℝ Set.univ H := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [H, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hG : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simpa [G, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  have hF_smooth : ContDiff ℝ ⊤ nonconvexPolyF := by
    change ContDiff ℝ ⊤ (fun q : ℝ ↦ 3 * q ^ 4 - 4 * q ^ 3 - (1 / 2 : ℝ) * q ^ 2 + (5 / 2 : ℝ))
    fun_prop
  have hsad : IsTwoBlockSaddlePoint H G nonconvexPolyF (fun x ↦ x) 1 1 1 1 1 := by
    intro s d q b c
    refine ⟨?_, ?_⟩
    · simp only [twoBlockLagrangian_def, nonconvexPolyF, H, G]
      norm_num
    · have hgap : twoBlockLagrangian H G nonconvexPolyF (fun x ↦ x) s d q 1 1 -
          twoBlockLagrangian H G nonconvexPolyF (fun x ↦ x) 1 1 1 1 1 =
          (1 / 2 : ℝ) * (s - 1) ^ 2 + (|d| - d) +
            (q - 1) ^ 2 * (3 * (q + 1 / 3) ^ 2 + 1 / 6) := by
        simp only [twoBlockLagrangian_def, nonconvexPolyF, H, G, RCLike.inner_apply, conj_trivial]
        norm_num
        ring
      have hnn1 : 0 ≤ (1 / 2 : ℝ) * (s - 1) ^ 2 := by positivity
      have hnn2 : 0 ≤ |d| - d := sub_nonneg.mpr (le_abs_self d)
      have hnn3 : 0 ≤ (q - 1) ^ 2 * (3 * (q + 1 / 3) ^ 2 + 1 / 6) := by positivity
      linarith
  let qSeq : ℕ → ℝ := fun _ ↦ 0
  let dSeq : ℕ → ℝ := fun _ ↦ 0
  let bSeq : ℕ → ℝ := fun _ ↦ 0
  let sSeq : ℕ → ℝ := nonconvexHalfSeq
  let cSeq : ℕ → ℝ := nonconvexHalfSeq
  have hadmm : IsTwoBlockADMMSeq H G nonconvexPolyF (fun x ↦ x) 10 1
      qSeq sSeq cSeq dSeq bSeq := by
    intro k
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
    · have hq0 :
          twoBlockAugLagrangian H G nonconvexPolyF (fun x ↦ x) 10 1
            (sSeq k) 0 u 0 (cSeq k) -
          twoBlockAugLagrangian H G nonconvexPolyF (fun x ↦ x) 10 1
            (sSeq k) 0 0 0 (cSeq k) =
          u ^ 2 * ((1 / 2 : ℝ) * (3 * u ^ 3 - 4 * u ^ 2 - (1 / 2 : ℝ) * u) ^ 2 +
            (15 / 2 : ℝ) * (u - 2 / 3) ^ 2 + 5 / 12) := by
        simp only [twoBlockAugLagrangian_def, nonconvexPolyF, H, G, RCLike.inner_apply,
          conj_trivial, sSeq, cSeq, Real.norm_eq_abs, sq_abs]
        ring
      have hnn : 0 ≤ u ^ 2 * ((1 / 2 : ℝ) * (3 * u ^ 3 - 4 * u ^ 2 - (1 / 2 : ℝ) * u) ^ 2 +
          (15 / 2 : ℝ) * (u - 2 / 3) ^ 2 + 5 / 12) := by positivity
      dsimp only [qSeq, dSeq, bSeq]
      linarith
    · have hs_opt :
          twoBlockAugLagrangian H G nonconvexPolyF (fun x ↦ x) 10 1
            u 0 (qSeq (k + 1)) 0 (cSeq k) -
          twoBlockAugLagrangian H G nonconvexPolyF (fun x ↦ x) 10 1
            (sSeq (k + 1)) 0 (qSeq (k + 1)) 0 (cSeq k) =
          (u - sSeq (k + 1)) ^ 2 := by
        have hrec := nonconvexHalfSeq_succ k
        simp only [twoBlockAugLagrangian_def, nonconvexPolyF, H, G, RCLike.inner_apply,
          conj_trivial, qSeq, sSeq, cSeq, Real.norm_eq_abs, sq_abs] at hrec ⊢
        rw [hrec]
        ring
      dsimp only [dSeq, bSeq]
      linarith [sq_nonneg (u - sSeq (k + 1))]
    · have hd_opt :
          twoBlockAugLagrangian H G nonconvexPolyF (fun x ↦ x) 10 1
            (sSeq (k + 1)) u (qSeq (k + 1)) 0 (cSeq k) -
          twoBlockAugLagrangian H G nonconvexPolyF (fun x ↦ x) 10 1
            (sSeq (k + 1)) 0 (qSeq (k + 1)) 0 (cSeq k) =
          |u| + 5 * u ^ 2 := by
        simp only [twoBlockAugLagrangian_def, H, G, qSeq, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs]
        ring
      have hnn : 0 ≤ |u| + 5 * u ^ 2 := by positivity
      dsimp only [dSeq, bSeq]
      linarith
    · have hrec := nonconvexHalfSeq_succ k
      dsimp only [cSeq, sSeq, qSeq, nonconvexPolyF] at hrec ⊢
      norm_num
      linarith
    · simp [bSeq, dSeq, qSeq]
  have hfail : ∀ k, ¬ ((H (sSeq (k + 1)) + G (dSeq (k + 1))) - (H 1 + G 1) ≤
      -(1 * ⟪sSeq (k + 1) - sSeq k, nonconvexPolyF (qSeq (k + 1)) - nonconvexPolyF 1⟫_ℝ) -
        10 * ⟪dSeq (k + 1) - dSeq k, qSeq (k + 1) - 1⟫_ℝ -
        ⟪cSeq (k + 1), nonconvexPolyF (qSeq (k + 1)) - sSeq (k + 1)⟫_ℝ -
        ⟪bSeq (k + 1), qSeq (k + 1) - dSeq (k + 1)⟫_ℝ) := by
    intro k hk
    have hf0 : nonconvexPolyF 0 = 5 / 2 := by norm_num [nonconvexPolyF]
    have hf1 : nonconvexPolyF 1 = 1 := by norm_num [nonconvexPolyF]
    have hrec := nonconvexHalfSeq_succ k
    simp only [H, G, qSeq, dSeq, bSeq, sSeq, cSeq, hf0, hf1, RCLike.inner_apply, conj_trivial,
      abs_zero, add_zero, sub_zero, zero_sub, abs_one] at hk hrec ⊢
    have hlow_bounds : (0 : ℝ) ≤ nonconvexHalfSeq k ∧ nonconvexHalfSeq k ≤ 5 / 2 := by
      clear hk hrec
      induction k with
      | zero => simp [nonconvexHalfSeq]; norm_num
      | succ n ihn =>
        rw [nonconvexHalfSeq_succ]
        constructor <;> linarith
    have hd_gap : ((1 / 2 : ℝ) * nonconvexHalfSeq (k + 1) ^ 2 - (1 / 2 * 1 ^ 2 + 1)) -
        (-(1 * ((5 / 2 - 1) * (nonconvexHalfSeq (k + 1) - nonconvexHalfSeq k))) -
          10 * (-1 * 0) - (5 / 2 - nonconvexHalfSeq (k + 1)) * nonconvexHalfSeq (k + 1) - 0) =
        87 / 32 - 1 / 8 * nonconvexHalfSeq k - 1 / 8 * nonconvexHalfSeq k ^ 2 := by
      rw [hrec]
      ring
    have hpos_gap : 0 < 87 / 32 - 1 / 8 * nonconvexHalfSeq k - 1 / 8 * nonconvexHalfSeq k ^ 2 := by
      nlinarith [hlow_bounds.1, hlow_bounds.2]
    linarith
  have htend : Tendsto (fun k ↦ H (sSeq k) + G (dSeq k)) atTop (𝓝 (25 / 8 : ℝ)) := by
    have hsq := ((tendsto_nonconvexHalfSeq.pow 2).const_mul (1 / 2 : ℝ)).add_const (0 : ℝ)
    simpa only [H, G, sSeq, dSeq, abs_zero, add_zero, show (1 / 2 : ℝ) * (5 / 2 : ℝ) ^ 2 + 0 =
      25 / 8 by norm_num] using hsq
  exact ⟨H, G, nonconvexPolyF, fun x ↦ x, 1, 1, 1, 1, 1, qSeq, sSeq, cSeq, dSeq, bSeq,
    hH, hG, hF_smooth, fun _ ↦ rfl, hsad, hadmm, hfail, htend, by norm_num [H, G]⟩

end Witnesses

end PaperLib.Optimization
