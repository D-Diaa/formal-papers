/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.NullspaceStrongConvexity
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Subspace Quasi-Newton Subproblems, Armijo Line Search, and BFGS Invariance

Coordinate-free Hilbert-space and finite-dimensional Euclidean theory for subspace-restricted
quasi-Newton optimization, Armijo backtracking line search (`Optimization.SatisfiesArmijo`), and
primal BFGS subspace invariance, proved unconditionally under standard Lean axioms:

1. **Armijo Backtracking Line Search**:
   - Line-search bridge `Optimization.satisfiesArmijo_line_iff` connecting
     `Optimization.SatisfiesArmijo` (`PaperLib.Optimization.FirstOrder.WolfeLineSearch`) to
     directional inner-product descent `⟪gradient f y, d⟫_ℝ`.
   - Finite termination of geometric backtracking `Optimization.exists_armijo_geometric_step` and
     `L`-smooth accepted stepsize lower bound `Optimization.armijo_step_bound_of_isLSmooth`.
2. **Coordinate-Free Quasi-Newton Quadratic Subproblem (`Optimization.quasiNewtonQuad`)**:
   - Second-order quadratic model `q(d) = f y + ⟪p, d⟫_ℝ + (1 / 2) * ⟪d, B d⟫_ℝ`.
   - Unique subspace minimizer characterization `Optimization.existsUnique_isMinOn_quasiNewtonQuad`
     and strict descent `Optimization.inner_grad_quasiNewtonDir_lt_zero`.
3. **Matrix-to-Operator Coercivity Bridge (`Matrix.toEuclideanCLM`)**:
   - Uniform positive-definiteness coercivity `Optimization.exists_pos_coercive_of_posDef` for
     `Matrix.toEuclideanCLM`, subspace invariance from projection commutation
     `Optimization.toEuclideanCLM_mem_of_comm_subspaceProjMatrix`, and finite-dimensional matrix
     subproblem well-posedness `Optimization.existsUnique_quasiNewtonDir_matrix`.
4. **BFGS Subspace and Nullspace Invariance**:
   - Iterated primal BFGS sequence `Optimization.bfgsIterMat`, orthogonal-complement invariance
     `Optimization.bfgsUpdate_mulVec_of_mem_orthogonal`, projection commutation
     `Optimization.bfgsUpdate_comm_subspaceProjMatrix`, one-step hereditary positive definiteness
     `Optimization.posDef_bfgsUpdate_subspace`, and multi-step trajectory invariance
     `Optimization.bfgsIter_subspace_invariant`.

## Main definitions

- `Optimization.quasiNewtonQuad`: second-order quasi-Newton quadratic subproblem model
  `f y + ⟪p, d⟫_ℝ + (1 / 2) * ⟪d, B d⟫_ℝ`.
- `Optimization.bfgsIterMat`: iterated primal BFGS Hessian-approximation matrix sequence.

## Main results

- `Optimization.satisfiesArmijo_line_iff`, `Optimization.exists_armijo_geometric_step`,
  `Optimization.armijo_step_bound_of_isLSmooth`: Armijo directional characterization, finite
  backtracking termination, and `L`-smooth stepsize lower bound.
- `Optimization.quasiNewtonQuad_def`, `Optimization.quasiNewtonQuad_apply`,
  `Optimization.existsUnique_isMinOn_quasiNewtonQuad`,
  `Optimization.inner_grad_quasiNewtonDir_lt_zero`: subspace quadratic subproblem uniqueness and
  strict descent.
- `Optimization.exists_pos_coercive_of_posDef`,
  `Optimization.toEuclideanCLM_mem_of_comm_subspaceProjMatrix`,
  `Optimization.existsUnique_quasiNewtonDir_matrix`: matrix-to-operator coercivity, subspace
  invariance, and well-posedness.
- `Optimization.bfgsIterMat_def`, `Optimization.bfgsIterMat_zero`, `Optimization.bfgsIterMat_succ`,
  `Optimization.bfgsUpdate_mulVec_of_mem_orthogonal`,
  `Optimization.bfgsUpdate_comm_subspaceProjMatrix`, `Optimization.posDef_bfgsUpdate_subspace`,
  `Optimization.bfgsIter_subspace_invariant`: primal BFGS orthogonal-complement, projection,
  hereditary positive-definiteness, and trajectory invariance theorems.

## References

* L. Armijo, *Minimization of functions having Lipschitz continuous first partial derivatives*,
  Pacific Journal of Mathematics **16** (1966), no. 1, 1–3.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  Sections 9.1–9.2, ISBN 978-0-521-83378-3.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, New York, 2006,
  Chapters 3 and 6.

## Tags

quasi-Newton, BFGS, Armijo line search, subspace invariance, Lax-Milgram, quadratic subproblem
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Armijo Backtracking Line Search -/

section Armijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_line {f : E → ℝ} {y d : E} (hdiff : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • d)) ⟪gradient f y, d⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  simpa [Function.comp_def, innerSL_apply_apply] using
    hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- Line-search characterization of `Optimization.SatisfiesArmijo` along ray `t ↦ y + t • d`
when `f` is differentiable at `y`. -/
theorem satisfiesArmijo_line_iff {f : E → ℝ} {y d : E} (hdiff : DifferentiableAt ℝ f y)
    (c₁ α : ℝ) :
    SatisfiesArmijo (fun t : ℝ ↦ f (y + t • d)) c₁ α ↔
      0 < α ∧ f (y + α • d) ≤ f y + c₁ * α * ⟪gradient f y, d⟫_ℝ := by
  simpa using satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_line hdiff)

/-- **Finite Termination of Geometric Armijo Backtracking**: along any strict descent direction
`⟪gradient f y, d⟫_ℝ < 0`, geometric trials `α = α₀ * b ^ c` (`α₀ > 0`, `0 < b < 1`, `μ < 1`)
satisfy `Optimization.SatisfiesArmijo` for some `c : ℕ`. -/
theorem exists_armijo_geometric_step {f : E → ℝ} {y d : E} (hdiff : DifferentiableAt ℝ f y)
    (hdesc : ⟪gradient f y, d⟫_ℝ < 0) {μ b α₀ : ℝ} (hμ : μ < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hα0 : 0 < α₀) :
    ∃ c : ℕ, SatisfiesArmijo (fun t : ℝ ↦ f (y + t • d)) μ (α₀ * b ^ c) := by
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (y + t • d) - f y))
      (𝓝[≠] 0) (𝓝 ⟪gradient f y, d⟫_ℝ) := by
    simpa [smul_eq_mul] using (hasDerivAt_line hdiff).tendsto_slope_zero
  have hstrict : ⟪gradient f y, d⟫_ℝ < μ * ⟪gradient f y, d⟫_ℝ := by nlinarith
  have hev_t : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * (f (y + t • d) - f y) < μ * ⟪gradient f y, d⟫_ℝ :=
    hlim.eventually (Iio_mem_nhds hstrict)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_t
  obtain ⟨δ, hδ, hball⟩ := hev_t
  have hpow : Tendsto (fun c : ℕ ↦ α₀ * b ^ c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0.le hb1).const_mul α₀
  obtain ⟨c, hc⟩ := (hpow.eventually (Metric.ball_mem_nhds 0 hδ)).exists
  have hα_pos : 0 < α₀ * b ^ c := mul_pos hα0 (pow_pos hb0 c)
  have hdist : dist (α₀ * b ^ c) 0 < δ := by simpa [Metric.mem_ball] using hc
  have hlt := hball hdist hα_pos.ne'
  refine ⟨c, (satisfiesArmijo_line_iff hdiff μ (α₀ * b ^ c)).mpr ⟨hα_pos, ?_⟩⟩
  have hmul : (α₀ * b ^ c) * ((α₀ * b ^ c)⁻¹ * (f (y + (α₀ * b ^ c) • d) - f y)) ≤
      (α₀ * b ^ c) * (μ * ⟪gradient f y, d⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hlt.le hα_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at hmul
  linarith

/-- Under `L`-smoothness, every stepsize
`0 < α ≤ 2 * (1 - μ) * (-⟪gradient f y, d⟫_ℝ) / (L * ‖d‖ ^ 2)` satisfies
`Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (y + t • d)) μ α`. -/
theorem armijo_step_bound_of_isLSmooth {f : E → ℝ} {L : ℝ} (hL : IsLSmooth f L)
    {y d : E} (hd : d ≠ 0) {μ α : ℝ} (hα0 : 0 < α)
    (hα_le : α ≤ 2 * (1 - μ) * (-⟪gradient f y, d⟫_ℝ) / (L * ‖d‖ ^ 2)) :
    SatisfiesArmijo (fun t : ℝ ↦ f (y + t • d)) μ α := by
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq y (y + α • d)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα0.le] at hdesc
  have hd_norm : 0 < L * ‖d‖ ^ 2 := mul_pos hL.pos (sq_pos_of_pos (norm_pos_iff.mpr hd))
  have hmul : α * (L * ‖d‖ ^ 2) ≤ 2 * (1 - μ) * (-⟪gradient f y, d⟫_ℝ) :=
    (le_div_iff₀ hd_norm).mp hα_le
  have hquad : L / 2 * (α * ‖d‖) ^ 2 ≤ (1 - μ) * α * (-⟪gradient f y, d⟫_ℝ) := by
    have hmul' := mul_le_mul_of_nonneg_left hmul hα0.le
    linarith [show α * (α * (L * ‖d‖ ^ 2)) = 2 * (L / 2 * (α * ‖d‖) ^ 2) by ring,
      show α * (2 * (1 - μ) * (-⟪gradient f y, d⟫_ℝ)) =
        2 * ((1 - μ) * α * (-⟪gradient f y, d⟫_ℝ)) by ring]
  rw [satisfiesArmijo_line_iff (hL.differentiable y)]
  exact ⟨hα0, by linarith⟩

end Armijo

/-! ### 2. Coordinate-Free Quasi-Newton Quadratic Subproblem -/

section QuasiNewtonSubproblem

private lemma eq_of_norm_sub_sq_le_zero {E : Type*} [NormedAddCommGroup E] {x y : E}
    (h : ‖x - y‖ ^ 2 ≤ 0) : x = y :=
  sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order Taylor quadratic model `q(d) = f y + ⟪p, d⟫_ℝ + (1 / 2) * ⟪d, B d⟫_ℝ` for
quasi-Newton subproblems. -/
@[expose] def quasiNewtonQuad (f : E → ℝ) (y p : E) (B : E →L[ℝ] E) (d : E) : ℝ :=
  f y + ⟪p, d⟫_ℝ + 1 / 2 * ⟪d, B d⟫_ℝ

/-- Definitional unfolding of `Optimization.quasiNewtonQuad`. -/
theorem quasiNewtonQuad_def (f : E → ℝ) (y p : E) (B : E →L[ℝ] E) :
    quasiNewtonQuad f y p B = fun d ↦ f y + ⟪p, d⟫_ℝ + 1 / 2 * ⟪d, B d⟫_ℝ := rfl

/-- Pointwise evaluation formula for `Optimization.quasiNewtonQuad`. -/
@[simp, grind =]
theorem quasiNewtonQuad_apply (f : E → ℝ) (y p : E) (B : E →L[ℝ] E) (d : E) :
    quasiNewtonQuad f y p B d = f y + ⟪p, d⟫_ℝ + 1 / 2 * ⟪d, B d⟫_ℝ := rfl

/-- **Quasi-Newton Quadratic Subproblem Minimizer** on a closed subspace `Φ` (`[CompleteSpace Φ]`):
if `B : E →L[ℝ] E` is self-adjoint, preserves `Φ`, and is `cMin`-coercive on `Φ` (`0 < cMin`),
then for any `p ∈ Φ`, `quasiNewtonQuad f y p B` admits a unique global minimizer `dStar ∈ Φ`
characterized by `B dStar = -p` and strong quadratic growth on `Φ`. -/
theorem existsUnique_isMinOn_quasiNewtonQuad (f : E → ℝ) (y : E) {Φ : Submodule ℝ E}
    [CompleteSpace Φ] {p : E} (hp : p ∈ Φ) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hB_mem : ∀ v ∈ Φ, B v ∈ Φ) {cMin : ℝ} (hc : 0 < cMin)
    (hB_coerc : ∀ v ∈ Φ, cMin * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) :
    ∃! dStar : E, dStar ∈ Φ ∧ B dStar = -p ∧
      IsMinOn (quasiNewtonQuad f y p B) (Φ : Set E) dStar ∧
      ∀ d ∈ Φ,
        quasiNewtonQuad f y p B dStar + cMin / 2 * ‖d - dStar‖ ^ 2 ≤
          quasiNewtonQuad f y p B d := by
  -- Step 1: Restrict `B` to a bounded coercive bilinear form on `Φ` and apply Lax–Milgram.
  let blin : Φ →ₗ[ℝ] Φ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪B (u : E), (v : E)⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by simp only [Submodule.coe_add, inner_add_right]
          map_smul' := fun r v ↦ by
            simp only [Submodule.coe_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
          map_add, inner_add_left]
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul,
          map_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
  let bilinΦ : Φ →L[ℝ] Φ →L[ℝ] ℝ :=
    blin.mkContinuous₂ ‖B‖ fun u v ↦ by
      calc
        |⟪B (u : E), (v : E)⟫_ℝ|
            ≤ ‖B (u : E)‖ * ‖(v : E)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖B‖ * ‖(u : E)‖) * ‖(v : E)‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
        _ = ‖B‖ * ‖u‖ * ‖v‖ := rfl
  have hcoerc : IsCoercive bilinΦ := ⟨cMin, hc, fun u ↦ by
    have hu := hB_coerc u u.2
    rw [real_inner_comm] at hu
    simpa [bilinΦ, blin, sq, mul_assoc] using hu⟩
  let e : Φ ≃L[ℝ] Φ := IsCoercive.continuousLinearEquivOfBilin hcoerc
  have he_eq : ∀ u : Φ, (e u : E) = B (u : E) := fun u ↦ by
    have h1 : e u = ⟨B (u : E), hB_mem u u.2⟩ :=
      (IsCoercive.unique_continuousLinearEquivOfBilin hcoerc fun _ ↦ rfl).symm
    exact congrArg Subtype.val h1
  let dΦ : Φ := -(e.symm ⟨p, hp⟩)
  let dStar : E := (dΦ : E)
  have hdStar_mem : dStar ∈ Φ := dΦ.2
  have hBdStar : B dStar = -p := by
    calc
      B dStar = -B ((e.symm ⟨p, hp⟩ : Φ) : E) := by simp [dStar, dΦ, map_neg]
      _ = -(e (e.symm ⟨p, hp⟩) : E) := by rw [he_eq]
      _ = -p := by simp
  -- Step 2: Expand `q(d)` around `dStar` using symmetry and coercivity of `B`.
  have hquad_growth : ∀ d ∈ Φ,
      quasiNewtonQuad f y p B dStar + cMin / 2 * ‖d - dStar‖ ^ 2 ≤
        quasiNewtonQuad f y p B d := by
    intro d hd
    have hdiff_mem : d - dStar ∈ Φ := Φ.sub_mem hd hdStar_mem
    have hcoerc_diff := hB_coerc (d - dStar) hdiff_mem
    have hexpand :
        quasiNewtonQuad f y p B d =
          quasiNewtonQuad f y p B dStar + ⟪p + B dStar, d - dStar⟫_ℝ +
            1 / 2 * ⟪d - dStar, B (d - dStar)⟫_ℝ := by
      simp only [quasiNewtonQuad_apply]
      have hsymm1 : ⟪dStar, B (d - dStar)⟫_ℝ = ⟪B dStar, d - dStar⟫_ℝ :=
        (hB_symm dStar (d - dStar)).symm
      have hsymm2 : ⟪d - dStar, B dStar⟫_ℝ = ⟪B dStar, d - dStar⟫_ℝ :=
        real_inner_comm (B dStar) (d - dStar)
      have hd_eq : d = dStar + (d - dStar) := (add_sub_cancel dStar d).symm
      have hlin : ⟪d, B d⟫_ℝ =
          ⟪dStar, B dStar⟫_ℝ + 2 * ⟪B dStar, d - dStar⟫_ℝ + ⟪d - dStar, B (d - dStar)⟫_ℝ := by
        conv_lhs => rw [hd_eq]
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm1, hsymm2]
        ring
      have hp_eq : ⟪p, d⟫_ℝ = ⟪p, dStar⟫_ℝ + ⟪p, d - dStar⟫_ℝ := by
        conv_lhs => rw [hd_eq]
        rw [inner_add_right]
      rw [hlin, hp_eq, inner_add_left]
      ring
    rw [hBdStar, add_neg_cancel, inner_zero_left, add_zero] at hexpand
    linarith
  -- Step 3: Deduce subspace global optimality and uniqueness from strong quadratic growth.
  have hmin : IsMinOn (quasiNewtonQuad f y p B) (Φ : Set E) dStar := fun d hd ↦ by
    have hquad : 0 ≤ cMin / 2 * ‖d - dStar‖ ^ 2 :=
      mul_nonneg (div_nonneg hc.le zero_le_two) (sq_nonneg ‖d - dStar‖)
    exact (le_add_of_nonneg_right hquad).trans (hquad_growth d hd)
  refine ⟨dStar, ⟨hdStar_mem, hBdStar, hmin, hquad_growth⟩, fun d' ⟨hd', _, hmin', _⟩ ↦ ?_⟩
  have h1 := hquad_growth d' hd'
  have h2 : quasiNewtonQuad f y p B d' ≤ quasiNewtonQuad f y p B dStar := hmin' hdStar_mem
  exact eq_of_norm_sub_sq_le_zero (by nlinarith)

/-- Whenever `p ≠ 0`, `B dStar = -p`, `dStar ∈ Φ`, and `B` is `cMin`-coercive on `Φ` (`0 < cMin`),
the quasi-Newton direction satisfies strict descent `⟪p, dStar⟫_ℝ ≤ -cMin * ‖dStar‖ ^ 2 < 0`. -/
theorem inner_grad_quasiNewtonDir_lt_zero {Φ : Submodule ℝ E} {p dStar : E} (hp0 : p ≠ 0)
    (hdStar : dStar ∈ Φ) {B : E →L[ℝ] E} (hBd : B dStar = -p)
    {cMin : ℝ} (hc : 0 < cMin) (hB_coerc : ∀ v ∈ Φ, cMin * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) :
    ⟪p, dStar⟫_ℝ ≤ -cMin * ‖dStar‖ ^ 2 ∧ -cMin * ‖dStar‖ ^ 2 < 0 := by
  have hd0 : dStar ≠ 0 := by
    intro h0
    rw [h0, map_zero, eq_comm, neg_eq_zero] at hBd
    exact hp0 hBd
  have hp_eq : p = -B dStar := by rw [hBd, neg_neg]
  have hinner : ⟪p, dStar⟫_ℝ = -⟪dStar, B dStar⟫_ℝ := by
    rw [hp_eq, inner_neg_left, real_inner_comm (B dStar) dStar]
  have hcoerc := hB_coerc dStar hdStar
  have hsq : 0 < ‖dStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
  refine ⟨by linarith, by nlinarith⟩

end QuasiNewtonSubproblem

/-! ### 3. Finite-Dimensional Matrix-to-Operator Coercivity Bridge -/

section MatrixSubproblemBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanCLM_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) B) u, v⟫_ℝ =
      ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) B) v⟫_ℝ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    dotProduct_comm u.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq,
    dotProduct_comm]

/-- Uniform positive-definiteness coercivity: every `B : Matrix ι ι ℝ` with `B.PosDef` admits
`cMin > 0` such that `cMin * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) B v⟫_ℝ` for all
`v : EuclideanSpace ℝ ι`. -/
theorem exists_pos_coercive_of_posDef (B : Matrix ι ι ℝ) (hB : B.PosDef) :
    ∃ cMin : ℝ, 0 < cMin ∧ ∀ v : EuclideanSpace ℝ ι,
      cMin * ‖v‖ ^ 2 ≤ ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℝ) B) v⟫_ℝ := by
  by_cases hempty : IsEmpty ι
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  · -- Step 1: Minimize the continuous quadratic form `w ↦ ⟪w, B w⟫_ℝ` on the compact unit sphere.
    rw [not_isEmpty_iff] at hempty
    obtain ⟨i₀⟩ := hempty
    let S : Set (EuclideanSpace ℝ ι) := Metric.sphere (0 : EuclideanSpace ℝ ι) 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
    have hS_comp : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ ι) 1
    let φ : EuclideanSpace ℝ ι → ℝ :=
      fun w ↦ ⟪w, (Matrix.toEuclideanCLM (𝕜 := ℝ) B) w⟫_ℝ
    have hφ_cont : Continuous φ :=
      continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont.continuousOn
    have hw₀_norm : ‖w₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hw₀_mem
    have hw₀_ne : w₀.ofLp ≠ 0 := fun h0 ↦ by
      have hnorm : ‖w₀‖ = 0 := by
        rw [EuclideanSpace.norm_eq]
        simp [h0]
      linarith
    have hc_pos : 0 < φ w₀ := by
      change 0 < ⟪w₀, (Matrix.toEuclideanCLM (𝕜 := ℝ) B) w₀⟫_ℝ
      rw [Matrix.inner_toEuclideanCLM]
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hw₀_ne
    -- Step 2: Scale arbitrary nonzero `v` onto the unit sphere `S`.
    refine ⟨φ w₀, hc_pos, fun v ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : EuclideanSpace ℝ ι := (‖v‖⁻¹) • v
      have hu_mem : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hv_pos.ne'
      have hmin_u : φ w₀ ≤ φ u := hw₀_min hu_mem
      have hφ_scale : φ u = (‖v‖⁻¹) ^ 2 * φ v := by
        simp only [φ, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      rw [hφ_scale] at hmin_u
      have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      have hmul := mul_le_mul_of_nonneg_right hmin_u hv_sq.le
      have hcancel : ((‖v‖⁻¹) ^ 2 * φ v) * ‖v‖ ^ 2 = φ v := by
        field_simp [hv_pos.ne']
      rwa [hcancel] at hmul

/-- If `B : Matrix ι ι ℝ` commutes with `subspaceProjMatrix Φ`, then
`Matrix.toEuclideanCLM (𝕜 := ℝ) B` maps `Φ` into `Φ`. -/
theorem toEuclideanCLM_mem_of_comm_subspaceProjMatrix
    {Φ : Submodule ℝ (EuclideanSpace ℝ ι)} {B : Matrix ι ι ℝ}
    (hcomm : B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ Φ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B) v ∈ Φ := by
  rw [← subspaceProjMatrix_mulVec_eq_self_iff]
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec,
    (subspaceProjMatrix_mulVec_eq_self_iff Φ v).mpr hv]

/-- **Finite-Dimensional Matrix Quasi-Newton Subproblem Well-Posedness and Strict Descent**:
if `B : Matrix ι ι ℝ` is positive definite and commutes with `subspaceProjMatrix Φ`, then for any
`p ∈ Φ`, `quasiNewtonQuad f y p (Matrix.toEuclideanCLM (𝕜 := ℝ) B)` has a unique global
minimizer `dStar ∈ Φ` characterized by `B *ᵥ dStar.ofLp = -p.ofLp` and satisfying
`⟪p, dStar⟫_ℝ < 0` whenever `p ≠ 0`. -/
theorem existsUnique_quasiNewtonDir_matrix
    (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι)
    {Φ : Submodule ℝ (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι} (hp : p ∈ Φ)
    {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (hcomm : B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B) :
    ∃ dStar : EuclideanSpace ℝ ι,
      dStar ∈ Φ ∧
      B *ᵥ dStar.ofLp = -p.ofLp ∧
      IsMinOn (quasiNewtonQuad f y p (Matrix.toEuclideanCLM (𝕜 := ℝ) B))
        (Φ : Set (EuclideanSpace ℝ ι)) dStar ∧
      (p ≠ 0 → ⟪p, dStar⟫_ℝ < 0) ∧
      (∀ d' : EuclideanSpace ℝ ι, d' ∈ Φ →
        IsMinOn (quasiNewtonQuad f y p (Matrix.toEuclideanCLM (𝕜 := ℝ) B))
          (Φ : Set (EuclideanSpace ℝ ι)) d' → d' = dStar) := by
  obtain ⟨cMin, hc, hcoerc⟩ := exists_pos_coercive_of_posDef B hB
  obtain ⟨dStar, ⟨hdΦ, hBd, hmin, hgrowth⟩, _⟩ :=
    existsUnique_isMinOn_quasiNewtonQuad f y hp
      (toEuclideanCLM_isSymm hB.isHermitian.isSymm)
      (fun v hv ↦ toEuclideanCLM_mem_of_comm_subspaceProjMatrix hcomm hv)
      hc (fun v _ ↦ hcoerc v)
  have hBd_mat : B *ᵥ dStar.ofLp = -p.ofLp := by
    have h := congr_arg WithLp.ofLp hBd
    simpa [Matrix.ofLp_toEuclideanCLM] using h
  have hdesc : p ≠ 0 → ⟪p, dStar⟫_ℝ < 0 := fun hp0 ↦ by
    let hlt := inner_grad_quasiNewtonDir_lt_zero hp0 hdΦ hBd hc (fun v _ ↦ hcoerc v)
    exact hlt.1.trans_lt hlt.2
  refine ⟨dStar, hdΦ, hBd_mat, hmin, hdesc, fun d' hd'Φ hmin' ↦ ?_⟩
  have h1 := hgrowth d' hd'Φ
  have h2 : quasiNewtonQuad f y p (Matrix.toEuclideanCLM (𝕜 := ℝ) B) d' ≤
      quasiNewtonQuad f y p (Matrix.toEuclideanCLM (𝕜 := ℝ) B) dStar := hmin' hdΦ
  exact eq_of_norm_sub_sq_le_zero (by nlinarith)

end MatrixSubproblemBridge

/-! ### 4. Primal BFGS Subspace and Orthogonal-Complement Invariance -/

section FiniteDimBFGS

/-- Iterated primal BFGS matrix sequence `bfgsIterMat B₀ s o t`. -/
@[expose] def bfgsIterMat {ι : Type*} [Fintype ι] (B₀ : Matrix ι ι ℝ) (s o : ℕ → ι → ℝ) :
    ℕ → Matrix ι ι ℝ :=
  Nat.rec B₀ (fun k Bk ↦ bfgsUpdate Bk (s k) (o k))

/-- Definitional unfolding of `Optimization.bfgsIterMat`. -/
theorem bfgsIterMat_def {ι : Type*} [Fintype ι] (B₀ : Matrix ι ι ℝ) (s o : ℕ → ι → ℝ) :
    bfgsIterMat B₀ s o = Nat.rec B₀ (fun k Bk ↦ bfgsUpdate Bk (s k) (o k)) := rfl

/-- Initial value of `Optimization.bfgsIterMat`. -/
@[simp, grind =]
theorem bfgsIterMat_zero {ι : Type*} [Fintype ι] (B₀ : Matrix ι ι ℝ) (s o : ℕ → ι → ℝ) :
    bfgsIterMat B₀ s o 0 = B₀ := rfl

/-- Recursive BFGS update step of `Optimization.bfgsIterMat`. -/
@[simp, grind =]
theorem bfgsIterMat_succ {ι : Type*} [Fintype ι] (B₀ : Matrix ι ι ℝ) (s o : ℕ → ι → ℝ) (t : ℕ) :
    bfgsIterMat B₀ s o (t + 1) = bfgsUpdate (bfgsIterMat B₀ s o t) (s t) (o t) := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **BFGS Orthogonal Complement Invariance**: if
`B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B` and `s, o ∈ Φ`, then
`bfgsUpdate B s.ofLp o.ofLp *ᵥ u.ofLp = B *ᵥ u.ofLp` for all `u ∈ Φᗮ`. -/
theorem bfgsUpdate_mulVec_of_mem_orthogonal {Φ : Submodule ℝ (EuclideanSpace ℝ ι)}
    {B : Matrix ι ι ℝ}
    (hcomm : B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B)
    {s o : EuclideanSpace ℝ ι} (hs : s ∈ Φ) (ho : o ∈ Φ)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ Φᗮ) :
    bfgsUpdate B s.ofLp o.ofLp *ᵥ u.ofLp = B *ᵥ u.ofLp := by
  rw [bfgsUpdate_mulVec_eq]
  have hsP : subspaceProjMatrix Φ *ᵥ s.ofLp = s.ofLp :=
    (subspaceProjMatrix_mulVec_eq_self_iff Φ s).mpr hs
  have huP : subspaceProjMatrix Φ *ᵥ u.ofLp = 0 :=
    (subspaceProjMatrix_mulVec_eq_zero_iff Φ u).mpr hu
  have hBsu : (B *ᵥ s.ofLp) ⬝ᵥ u.ofLp = 0 := by
    calc
      (B *ᵥ s.ofLp) ⬝ᵥ u.ofLp
          = (B *ᵥ (subspaceProjMatrix Φ *ᵥ s.ofLp)) ⬝ᵥ u.ofLp := by rw [hsP]
      _ = ((B * subspaceProjMatrix Φ) *ᵥ s.ofLp) ⬝ᵥ u.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = ((subspaceProjMatrix Φ * B) *ᵥ s.ofLp) ⬝ᵥ u.ofLp := by rw [hcomm]
      _ = (subspaceProjMatrix Φ *ᵥ (B *ᵥ s.ofLp)) ⬝ᵥ u.ofLp := by rw [← Matrix.mulVec_mulVec]
      _ = u.ofLp ⬝ᵥ (subspaceProjMatrix Φ *ᵥ (B *ᵥ s.ofLp)) := by rw [dotProduct_comm]
      _ = (u.ofLp ᵥ* subspaceProjMatrix Φ) ⬝ᵥ (B *ᵥ s.ofLp) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = ((subspaceProjMatrix Φ)ᵀ *ᵥ u.ofLp) ⬝ᵥ (B *ᵥ s.ofLp) := by
          rw [Matrix.mulVec_transpose]
      _ = (subspaceProjMatrix Φ *ᵥ u.ofLp) ⬝ᵥ (B *ᵥ s.ofLp) := by
          rw [(subspaceProjMatrix_isSymm Φ).eq]
      _ = 0 := by rw [huP, zero_dotProduct]
  have hou : o.ofLp ⬝ᵥ u.ofLp = 0 := by
    have hinner : ⟪o, u⟫_ℝ = 0 := (Φ.mem_orthogonal u).mp hu o ho
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
    exact hinner
  rw [hBsu, hou, zero_div, zero_div, zero_smul, zero_smul, sub_zero, add_zero]

/-- **BFGS Subspace Projection Commutation**: if `B * P = P * B` for
`P = subspaceProjMatrix Φ` and `s, o ∈ Φ`, then
`bfgsUpdate B s.ofLp o.ofLp * P = P * bfgsUpdate B s.ofLp o.ofLp`. -/
theorem bfgsUpdate_comm_subspaceProjMatrix {Φ : Submodule ℝ (EuclideanSpace ℝ ι)}
    {B : Matrix ι ι ℝ}
    (hcomm : B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B)
    {s o : EuclideanSpace ℝ ι} (hs : s ∈ Φ) (ho : o ∈ Φ) :
    bfgsUpdate B s.ofLp o.ofLp * subspaceProjMatrix Φ =
      subspaceProjMatrix Φ * bfgsUpdate B s.ofLp o.ofLp := by
  set P := subspaceProjMatrix Φ
  have heq : ∀ v : EuclideanSpace ℝ ι,
      (bfgsUpdate B s.ofLp o.ofLp * P) *ᵥ v.ofLp =
        (P * bfgsUpdate B s.ofLp o.ofLp) *ᵥ v.ofLp := by
    intro v
    set vΦ : EuclideanSpace ℝ ι := Φ.starProjection v
    set vOrth : EuclideanSpace ℝ ι := v - vΦ
    have hv_eq : v.ofLp = vΦ.ofLp + vOrth.ofLp := by
      have hv' : v = vΦ + vOrth := (add_sub_cancel vΦ v).symm
      rw [hv']
      rfl
    have hvΦ_mem : vΦ ∈ Φ := Φ.starProjection_apply_mem v
    have hvOrth_mem : vOrth ∈ Φᗮ := Φ.sub_starProjection_mem_orthogonal v
    have hPv : P *ᵥ v.ofLp = vΦ.ofLp := subspaceProjMatrix_mulVec Φ v
    have hPvOrth : P *ᵥ vOrth.ofLp = 0 :=
      (subspaceProjMatrix_mulVec_eq_zero_iff Φ vOrth).mpr hvOrth_mem
    have hPB_apply : ∀ w ∈ Φ, P *ᵥ (B *ᵥ w.ofLp) = B *ᵥ w.ofLp := fun w hw ↦ by
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec,
        subspaceProjMatrix_mulVec Φ w, Φ.starProjection_eq_self_iff.mpr hw]
    have hPBv : P *ᵥ (B *ᵥ vΦ.ofLp) = B *ᵥ vΦ.ofLp := hPB_apply vΦ hvΦ_mem
    have hPBs : P *ᵥ (B *ᵥ s.ofLp) = B *ᵥ s.ofLp := hPB_apply s hs
    have hPo : P *ᵥ o.ofLp = o.ofLp :=
      (subspaceProjMatrix_mulVec_eq_self_iff Φ o).mpr ho
    have hB1_vΦ : P *ᵥ (bfgsUpdate B s.ofLp o.ofLp *ᵥ vΦ.ofLp) =
        bfgsUpdate B s.ofLp o.ofLp *ᵥ vΦ.ofLp := by
      rw [bfgsUpdate_mulVec_eq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hPBv, hPBs, hPo]
    have hB1_vOrth : bfgsUpdate B s.ofLp o.ofLp *ᵥ vOrth.ofLp = B *ᵥ vOrth.ofLp :=
      bfgsUpdate_mulVec_of_mem_orthogonal hcomm hs ho hvOrth_mem
    have hPBvOrth : P *ᵥ (B *ᵥ vOrth.ofLp) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hPvOrth, Matrix.mulVec_zero]
    rw [← Matrix.mulVec_mulVec, hPv, ← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_add,
      Matrix.mulVec_add, hB1_vΦ, hB1_vOrth, hPBvOrth, add_zero]
  ext i j
  have hcol := heq (EuclideanSpace.single j 1)
  have hcol_apply := congrFun hcol i
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := rfl
  simpa only [hsingle, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply] using hcol_apply

/-- **Hereditary Positive Definiteness, Secant Equation, and Subspace Invariance of Primal BFGS**:
if `B.PosDef`, `B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B`, `s, o ∈ Φ`, and
`0 < o.ofLp ⬝ᵥ s.ofLp`, then `bfgsUpdate B s.ofLp o.ofLp` is positive definite, satisfies the secant
equation, commutes with `subspaceProjMatrix Φ`, and acts identically to `B` on `Φᗮ`. -/
theorem posDef_bfgsUpdate_subspace {Φ : Submodule ℝ (EuclideanSpace ℝ ι)}
    {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (hcomm : B * subspaceProjMatrix Φ = subspaceProjMatrix Φ * B)
    {s o : EuclideanSpace ℝ ι} (hs : s ∈ Φ) (ho : o ∈ Φ)
    (hcurv : 0 < o.ofLp ⬝ᵥ s.ofLp) :
    (bfgsUpdate B s.ofLp o.ofLp).PosDef ∧
      bfgsUpdate B s.ofLp o.ofLp *ᵥ s.ofLp = o.ofLp ∧
      bfgsUpdate B s.ofLp o.ofLp * subspaceProjMatrix Φ =
        subspaceProjMatrix Φ * bfgsUpdate B s.ofLp o.ofLp ∧
      ∀ u ∈ Φᗮ, bfgsUpdate B s.ofLp o.ofLp *ᵥ u.ofLp = B *ᵥ u.ofLp := by
  have hs0 : s.ofLp ≠ 0 := fun h ↦ by simp [h] at hcurv
  have hBs_ne : s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) ≠ 0 := by
    simpa only [star_trivial] using (hB.dotProduct_mulVec_pos hs0).ne'
  refine ⟨posDef_bfgsUpdate hB hs0 hcurv, bfgsUpdate_mulVec hBs_ne hcurv.ne',
    bfgsUpdate_comm_subspaceProjMatrix hcomm hs ho,
    fun u hu ↦ bfgsUpdate_mulVec_of_mem_orthogonal hcomm hs ho hu⟩

/-- **Multi-Step BFGS Trajectory Subspace Invariance**: starting from `B₀ = β • 1` (`0 < β`),
if each step updates `y (t + 1) = y t + α t • d t` with `d t ∈ Φ`, `o t ∈ Φ`, and
`0 < (o t).ofLp ⬝ᵥ (y (t + 1) - y t).ofLp`, then for all `t : ℕ`, `B t` is positive definite,
commutes with `subspaceProjMatrix Φ`, satisfies `B t *ᵥ u.ofLp = β • u.ofLp` on `Φᗮ`, and
`Φᗮ.starProjection (y t) = Φᗮ.starProjection (y 0)`. -/
theorem bfgsIter_subspace_invariant {Φ : Submodule ℝ (EuclideanSpace ℝ ι)}
    {β : ℝ} (hβ : 0 < β) (y : ℕ → EuclideanSpace ℝ ι) (α : ℕ → ℝ)
    (d o : ℕ → EuclideanSpace ℝ ι)
    (hstep : ∀ t, y (t + 1) = y t + α t • d t)
    (hd : ∀ t, d t ∈ Φ) (ho : ∀ t, o t ∈ Φ)
    (hcurv : ∀ t, 0 < (o t).ofLp ⬝ᵥ (y (t + 1) - y t).ofLp) (t : ℕ) :
    let Bt := bfgsIterMat (β • (1 : Matrix ι ι ℝ)) (fun k ↦ (y (k + 1) - y k).ofLp)
      (fun k ↦ (o k).ofLp) t
    Bt.PosDef ∧
      Bt * subspaceProjMatrix Φ = subspaceProjMatrix Φ * Bt ∧
      (∀ u ∈ Φᗮ, Bt *ᵥ u.ofLp = β • u.ofLp) ∧
      Φᗮ.starProjection (y t) = Φᗮ.starProjection (y 0) := by
  induction t with
  | zero =>
    refine ⟨Matrix.PosDef.one.smul hβ, ?_, fun u _ ↦ ?_, rfl⟩
    · simp
    · simp [Matrix.smul_mulVec]
  | succ t ih =>
    rcases ih with ⟨hBt, hcomm, hu_eq, hy_proj⟩
    let st : EuclideanSpace ℝ ι := y (t + 1) - y t
    have hst_mem : st ∈ Φ := by
      have hst_eq : st = α t • d t := by dsimp [st]; rw [hstep t]; module
      rw [hst_eq]
      exact Φ.smul_mem (α t) (hd t)
    have hupd := posDef_bfgsUpdate_subspace hBt hcomm hst_mem (ho t) (hcurv t)
    refine ⟨hupd.1, hupd.2.2.1, fun u hu ↦ (hupd.2.2.2 u hu).trans (hu_eq u hu), ?_⟩
    rw [hstep t, map_add, map_smul, Φ.starProjection_orthogonal_apply_eq_zero (hd t),
      smul_zero, add_zero, hy_proj]

end FiniteDimBFGS

end Optimization
