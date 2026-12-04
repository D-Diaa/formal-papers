/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import PaperLib.Statistics.Asymptotic.MartingaleArgmin.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Hjort–Pollard Convex Argmin Perturbation and Asymptotic Normality

This module develops the deterministic and stochastic argmin perturbation theory of Pollard's and
Hjort–Pollard's convexity lemma (Pollard, 1991; Hjort and Pollard, 1993) for nonsmooth convex
$M$-estimators on Euclidean spaces:

1. **Half-quadratic linear model** (`ProbabilityTheory.halfQuadLinearObj`): the canonical local
   quadratic approximation $u \mapsto \frac{1}{2}\langle u, M u \rangle - \langle U, u \rangle$ on
   `EuclideanSpace ℝ ι`, its convexity when $M$ is positive semidefinite, and its exact
   completing-the-square identity, global minimization, and strict uniqueness at $M^{-1} U$ when
   $M$ is positive definite.
2. **Deterministic ray-convexity and ball confinement**: on an arbitrary real seminormed space $E$,
   if a globally convex function $W : E \to \mathbb{R}$ strictly exceeds $W(u_*) + \mathrm{tol}$ on
   the sphere $\|b - u_*\| = \delta$, ray convexity along the segment from $u_*$ to $u$ forces
   $W(u) > W(u_*) + \mathrm{tol}$ throughout the exterior $\|u - u_*\| \ge \delta$, confining every
   $\mathrm{tol}$-near-minimizer strictly inside $B(u_*, \delta)$. Combining this with uniform
   approximation to `halfQuadLinearObj M U` on a closed ball yields quantitative perturbation bounds
   around $M^{-1} U$ without differentiability of $W$.
3. **Stochastic convex Bahadur linearization and Huber–White / Bartlett Gaussian limits**: over
   arbitrary filters `l : Filter J` and varying probability spaces `(Ω j, P j)`, norm tightness of
   the linear score `U j`, high-probability global convexity and minimization of `W j ω` at
   `u_hat j ω`, and high-probability uniform approximation on bounded balls yield the first-order
   Bahadur representation `‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖ → 0` in probability,
   distributional convergence `u_hat j → M⁻¹ Z` along countably generated filters (extracting norm
   tightness automatically from `TendstoInDistribution U l Z P P'`), Huber–White sandwich covariance
   $M^{-1} S (M^{-1})^{\top}$, and Bartlett inverse-information covariance $M^{-1}$ when $S = M$.
4. **Examples and sharpness**: an active two-dimensional $\ell_1$-penalized (Lasso /
   soft-thresholding) non-quadratic convex example satisfying all hypotheses of the Bartlett
   information-equality theorem, together with a continuous one-dimensional non-convex
   counterexample agreeing identically ($\eta = 0$) with `halfQuadLinearObj 1 0` on
   `Metric.closedBall 0 1` whose global minimizer lies at norm $2 > 1$.

## Main declarations

* `ProbabilityTheory.halfQuadLinearObj`, `ProbabilityTheory.halfQuadLinearObj_def`,
  `ProbabilityTheory.halfQuadLinearObj_apply`, `ProbabilityTheory.halfQuadLinearObj_zero_right`,
  `ProbabilityTheory.convexOn_univ_halfQuadLinearObj`,
  `ProbabilityTheory.halfQuadLinearObj_sub_min_eq`,
  `ProbabilityTheory.isMinOn_univ_halfQuadLinearObj`,
  `ProbabilityTheory.eq_inv_toEuclideanLin_of_isMinOn_halfQuadLinearObj`.
* `ProbabilityTheory.lt_of_convexOn_univ_of_sphere_lt`,
  `ProbabilityTheory.norm_sub_lt_of_convexOn_univ_of_sphere_lt`,
  `ProbabilityTheory.norm_sub_lt_of_convexOn_univ_of_isMinOn`,
  `ProbabilityTheory.norm_sub_inv_toEuclideanLin_lt_of_convexOn_quad_approx`,
  `ProbabilityTheory.norm_sub_inv_toEuclideanLin_lt_of_convexOn_closedBall_zero`.
* `ProbabilityTheory.tendsto_measureReal_bahadur_of_convexOn_quad_approx`,
  `ProbabilityTheory.tendsto_measureReal_bahadur_of_convexOn_envelope`,
  `ProbabilityTheory.tendstoInDistribution_of_convexOn_quad_approx`,
  `ProbabilityTheory.tendstoInDistribution_of_convexOn_envelope`,
  `ProbabilityTheory.tendstoInDistribution_huber_sandwich_of_convexOn_quad_approx`,
  `ProbabilityTheory.tendstoInDistribution_huber_sandwich_of_convexOn_envelope`,
  `ProbabilityTheory.tendstoInDistribution_information_equality_of_convexOn_quad_approx`,
  `ProbabilityTheory.tendstoInDistribution_information_equality_of_convexOn_envelope`.
* `ProbabilityTheory.exists_convexOn_l1_information_equality_witness`,
  `ProbabilityTheory.exists_not_convexOn_argmin_outside_ball`.

## References

* D. Pollard, *Asymptotics for Least Absolute Deviation Regression Estimators*, Econometric Theory
  **7** (1991), no. 2, 186--199, doi:10.1017/s0266466600004394.
* N. L. Hjort and D. Pollard, *Asymptotics for minimisers of convex processes*, Statistical Research
  Report, University of Oslo, 1993.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
-/

public section

open Filter Matrix MeasureTheory Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Half-Quadratic Linear Model on `EuclideanSpace ℝ ι` -/

section HalfQuadLinearModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Half-quadratic linear model objective** `(1 / 2) * ⟪u, M u⟫ - ⟪U, u⟫` on
`EuclideanSpace ℝ ι`, representing the canonical local quadratic approximation of a rescaled
empirical $M$-estimation criterion with curvature matrix `M` and linear score vector `U`. -/
@[expose] noncomputable def halfQuadLinearObj (M : Matrix ι ι ℝ)
    (U u : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, M.toEuclideanLin u⟫ - ⟪U, u⟫

/-- Function-level unfolding formula for `halfQuadLinearObj`. -/
theorem halfQuadLinearObj_def (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι) :
    halfQuadLinearObj M U = fun u ↦ (1 / 2 : ℝ) * ⟪u, M.toEuclideanLin u⟫ - ⟪U, u⟫ :=
  rfl

/-- Pointwise evaluation of `halfQuadLinearObj`. -/
theorem halfQuadLinearObj_apply (M : Matrix ι ι ℝ) (U u : EuclideanSpace ℝ ι) :
    halfQuadLinearObj M U u = (1 / 2 : ℝ) * ⟪u, M.toEuclideanLin u⟫ - ⟪U, u⟫ :=
  rfl

/-- Evaluating `halfQuadLinearObj M U` at the origin yields `0`. -/
@[simp, grind =]
theorem halfQuadLinearObj_zero_right (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι) :
    halfQuadLinearObj M U 0 = 0 := by
  simp [halfQuadLinearObj_apply]

private lemma inner_toEuclideanLin_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  have heq : ⟪v, M.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  exact heq ▸ hM.dotProduct_mulVec_nonneg v.ofLp

/-- For any positive semidefinite real matrix `M` and score vector `U`, `halfQuadLinearObj M U` is
globally convex on `Set.univ`. -/
theorem convexOn_univ_halfQuadLinearObj {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (U : EuclideanSpace ℝ ι) : ConvexOn ℝ Set.univ (halfQuadLinearObj M U) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : ⟪y, M.toEuclideanLin x⟫ = ⟪x, M.toEuclideanLin y⟫ := by
    have hadj := LinearMap.adjoint_inner_left M.toEuclideanLin y x
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq] at hadj
    rw [real_inner_comm, hadj, real_inner_comm]
  have hdiff : a * ⟪x, M.toEuclideanLin x⟫ + b * ⟪y, M.toEuclideanLin y⟫ -
      ⟪a • x + b • y, M.toEuclideanLin (a • x + b • y)⟫ =
      a * b * ⟪x - y, M.toEuclideanLin (x - y)⟫ := by
    have hb_eq : b = 1 - a := by linarith
    rw [map_add, map_smul, map_smul, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hsymm, hb_eq]
    ring
  have hnn : 0 ≤ a * b * ⟪x - y, M.toEuclideanLin (x - y)⟫ :=
    mul_nonneg (mul_nonneg ha hb) (inner_toEuclideanLin_nonneg hM (x - y))
  simp only [halfQuadLinearObj_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
  linarith

/-- **Exact completing-the-square identity** for `halfQuadLinearObj M U` around its unique global
minimizer `M⁻¹.toEuclideanLin U` when `M` is positive definite. -/
theorem halfQuadLinearObj_sub_min_eq {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (U u : EuclideanSpace ℝ ι) :
    halfQuadLinearObj M U u - halfQuadLinearObj M U (M⁻¹.toEuclideanLin U) =
      (1 / 2 : ℝ) * ⟪u - M⁻¹.toEuclideanLin U, M.toEuclideanLin (u - M⁻¹.toEuclideanLin U)⟫ := by
  have hq := quadObj_sub_min_eq hM U u
  simp only [halfQuadLinearObj_apply]
  linarith

/-- When `M` is positive definite, `M⁻¹.toEuclideanLin U` is a global minimizer of
`halfQuadLinearObj M U` on `Set.univ`. -/
theorem isMinOn_univ_halfQuadLinearObj {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (U : EuclideanSpace ℝ ι) :
    IsMinOn (halfQuadLinearObj M U) Set.univ (M⁻¹.toEuclideanLin U) := by
  intro u _
  change halfQuadLinearObj M U (M⁻¹.toEuclideanLin U) ≤ halfQuadLinearObj M U u
  have hnn := inner_toEuclideanLin_nonneg hM.posSemidef (u - M⁻¹.toEuclideanLin U)
  linarith [halfQuadLinearObj_sub_min_eq hM U u]

/-- **Strict uniqueness of the global minimizer** of `halfQuadLinearObj M U` when `M` is positive
definite: any global minimizer `u` on `Set.univ` equals `M⁻¹.toEuclideanLin U`. -/
theorem eq_inv_toEuclideanLin_of_isMinOn_halfQuadLinearObj {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U u : EuclideanSpace ℝ ι} (hmin : IsMinOn (halfQuadLinearObj M U) Set.univ u) :
    u = M⁻¹.toEuclideanLin U := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_sq_le_inner_toEuclideanLin hM
  have hle : halfQuadLinearObj M U u ≤ halfQuadLinearObj M U (M⁻¹.toEuclideanLin U) :=
    hmin (Set.mem_univ _)
  have hsq_le : c * ‖u - M⁻¹.toEuclideanLin U‖ ^ 2 ≤ 0 := by
    linarith [halfQuadLinearObj_sub_min_eq hM U u, hc (u - M⁻¹.toEuclideanLin U)]
  have hnorm_sq : ‖u - M⁻¹.toEuclideanLin U‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq_le hc_pos
  have hzero : ‖u - M⁻¹.toEuclideanLin U‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end HalfQuadLinearModel

/-! ### 2. Deterministic Hjort–Pollard Ray-Convexity and Ball Confinement -/

section RayConvexityConfinement

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hjort–Pollard ray-convexity sphere-to-exterior lower bound**: on any real seminormed space
`E`, if `W : E → ℝ` is globally convex on `Set.univ`, `0 < δ`, `0 ≤ tol`, and `W u_star + tol < W b`
for every `b` on the sphere `‖b - u_star‖ = δ`, then `W u_star + tol < W u` for every `u` in the
exterior `δ ≤ ‖u - u_star‖`. -/
theorem lt_of_convexOn_univ_of_sphere_lt {W : E → ℝ} {u_star : E} {δ tol : ℝ}
    (hconv : ConvexOn ℝ Set.univ W) (hδ : 0 < δ) (htol : 0 ≤ tol)
    (hsphere : ∀ b : E, ‖b - u_star‖ = δ → W u_star + tol < W b)
    {u : E} (hu : δ ≤ ‖u - u_star‖) :
    W u_star + tol < W u := by
  have hnorm_pos : 0 < ‖u - u_star‖ := hδ.trans_le hu
  let t : ℝ := δ / ‖u - u_star‖
  have ht_pos : 0 < t := div_pos hδ hnorm_pos
  have ht_le_one : t ≤ 1 := div_le_one_of_le₀ hu hnorm_pos.le
  let b : E := (1 - t) • u_star + t • u
  have hb_sub : b - u_star = t • (u - u_star) := by
    dsimp only [b]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hb_norm : ‖b - u_star‖ = δ := by
    rw [hb_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ δ hnorm_pos.ne'
  have hlt_b : W u_star + tol < W b := hsphere b hb_norm
  have hconv_b : W b ≤ (1 - t) * W u_star + t * W u := by
    simpa only [smul_eq_mul] using
      hconv.2 (Set.mem_univ u_star) (Set.mem_univ u) (sub_nonneg.mpr ht_le_one) ht_pos.le
        (sub_add_cancel 1 t)
  have hmul : t * (W u_star + tol) < t * W u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht_le_one) htol]
  exact lt_of_mul_lt_mul_left hmul ht_pos.le

/-- **Hjort–Pollard convex near-minimizer confinement**: if `W : E → ℝ` is globally convex on
`Set.univ`, `0 < δ`, `0 ≤ tol`, `W u_star + tol < W b` whenever `‖b - u_star‖ = δ`, and
`W u_hat ≤ W u_star + tol`, then `‖u_hat - u_star‖ < δ`. -/
theorem norm_sub_lt_of_convexOn_univ_of_sphere_lt {W : E → ℝ} {u_star u_hat : E} {δ tol : ℝ}
    (hconv : ConvexOn ℝ Set.univ W) (hδ : 0 < δ) (htol : 0 ≤ tol)
    (hsphere : ∀ b : E, ‖b - u_star‖ = δ → W u_star + tol < W b)
    (hmin : W u_hat ≤ W u_star + tol) :
    ‖u_hat - u_star‖ < δ := by
  by_contra! hge
  exact not_lt_of_ge hmin (lt_of_convexOn_univ_of_sphere_lt hconv hδ htol hsphere hge)

/-- Exact-minimizer specialization of `norm_sub_lt_of_convexOn_univ_of_sphere_lt` (`tol = 0`): if
`W` is globally convex on `Set.univ`, strictly exceeds `W u_star` on the sphere `‖b - u_star‖ = δ`
(`0 < δ`), and `IsMinOn W Set.univ u_hat`, then `‖u_hat - u_star‖ < δ`. -/
theorem norm_sub_lt_of_convexOn_univ_of_isMinOn {W : E → ℝ} {u_star u_hat : E} {δ : ℝ}
    (hconv : ConvexOn ℝ Set.univ W) (hδ : 0 < δ)
    (hsphere : ∀ b : E, ‖b - u_star‖ = δ → W u_star < W b)
    (hmin : IsMinOn W Set.univ u_hat) :
    ‖u_hat - u_star‖ < δ := by
  have hle : W u_hat ≤ W u_star := hmin (Set.mem_univ u_star)
  exact norm_sub_lt_of_convexOn_univ_of_sphere_lt hconv hδ le_rfl
    (fun b hb ↦ by linarith [hsphere b hb]) (by linarith)

end RayConvexityConfinement

section EuclideanQuadApproxConfinement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Deterministic Hjort–Pollard quadratic-approximation confinement (centered closed ball)**:
if `M` is positive definite with coercivity constant `c`, `W` is globally convex on `Set.univ` and
uniformly within `η` of `halfQuadLinearObj M U` on `Metric.closedBall (M⁻¹.toEuclideanLin U) δ`
(`0 < δ`), `2 * η + tol < (c / 2) * δ ^ 2` (`0 ≤ tol`), and `u_hat` is a `tol`-near-minimizer
relative to `M⁻¹.toEuclideanLin U`, then `‖u_hat - M⁻¹.toEuclideanLin U‖ < δ`. -/
theorem norm_sub_inv_toEuclideanLin_lt_of_convexOn_quad_approx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c δ tol η : ℝ} (hc : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫)
    {W : EuclideanSpace ℝ ι → ℝ} (hconv : ConvexOn ℝ Set.univ W) (hδ : 0 < δ) (htol : 0 ≤ tol)
    {U u_hat : EuclideanSpace ℝ ι}
    (happrox : ∀ u ∈ Metric.closedBall (M⁻¹.toEuclideanLin U) δ,
      |W u - halfQuadLinearObj M U u| ≤ η)
    (hgap : 2 * η + tol < (c / 2) * δ ^ 2)
    (hmin : W u_hat ≤ W (M⁻¹.toEuclideanLin U) + tol) :
    ‖u_hat - M⁻¹.toEuclideanLin U‖ < δ := by
  let u_star : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin U
  refine norm_sub_lt_of_convexOn_univ_of_sphere_lt hconv hδ htol (fun b hb ↦ ?_) hmin
  have hb_mem : b ∈ Metric.closedBall u_star δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hb]
  have hstar_mem : u_star ∈ Metric.closedBall u_star δ := Metric.mem_closedBall_self hδ.le
  have hb_lo := (abs_le.mp (happrox b hb_mem)).1
  have hstar_hi := (abs_le.mp (happrox u_star hstar_mem)).2
  have hquad := halfQuadLinearObj_sub_min_eq hM U b
  have hcoerc : c * δ ^ 2 ≤ ⟪b - u_star, M.toEuclideanLin (b - u_star)⟫ :=
    hb ▸ hc (b - u_star)
  linarith

/-- **Deterministic Hjort–Pollard quadratic-approximation confinement (origin-centered global
ball)**: if `M` is positive definite with coercivity constant `c`, `‖M⁻¹.toEuclideanLin U‖ ≤ R`,
`W` is globally convex on `Set.univ` and uniformly within `η` of `halfQuadLinearObj M U` on
`Metric.closedBall 0 (R + δ)` (`0 < δ`), `2 * η < (c / 2) * δ ^ 2`, and `IsMinOn W Set.univ u_hat`,
then `‖u_hat - M⁻¹.toEuclideanLin U‖ < δ`. -/
theorem norm_sub_inv_toEuclideanLin_lt_of_convexOn_closedBall_zero {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {c R δ η : ℝ}
    (hc : ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫)
    {W : EuclideanSpace ℝ ι → ℝ} (hconv : ConvexOn ℝ Set.univ W) (hδ : 0 < δ)
    {U u_hat : EuclideanSpace ℝ ι} (hU : ‖M⁻¹.toEuclideanLin U‖ ≤ R)
    (happrox : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) (R + δ),
      |W u - halfQuadLinearObj M U u| ≤ η)
    (hgap : 2 * η < (c / 2) * δ ^ 2)
    (hmin : IsMinOn W Set.univ u_hat) :
    ‖u_hat - M⁻¹.toEuclideanLin U‖ < δ := by
  have hle : W u_hat ≤ W (M⁻¹.toEuclideanLin U) := hmin (Set.mem_univ _)
  refine norm_sub_inv_toEuclideanLin_lt_of_convexOn_quad_approx hM hc hconv hδ le_rfl
    (fun u hu ↦ happrox u ?_) (by linarith) (by linarith)
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  have htri := norm_add_le (u - M⁻¹.toEuclideanLin U) (M⁻¹.toEuclideanLin U)
  rw [sub_add_cancel] at htri
  linarith

end EuclideanQuadApproxConfinement

/-! ### 3. Stochastic Hjort–Pollard Bahadur Representation and Gaussian Limits -/

section StochasticBahadur

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : J) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {l : Filter J}

omit [∀ j, IsProbabilityMeasure (P j)] in
private lemma exists_good_event_of_envelope {M : Matrix ι ι ℝ}
    {U : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ} {B : (j : J) → Ω j → ℝ → ℝ}
    (hB_bound : ∀ R : ℝ, 0 < R → ∀ j ω,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R)
    (hB_prob : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      Tendsto (fun j ↦ (P j).real {ω | η ≤ B j ω R}) l (𝓝 0)) :
    ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∃ G_ev : (j : J) → Set (Ω j),
        Tendsto (fun j ↦ (P j).real (G_ev j)ᶜ) l (𝓝 0) ∧
          ∀ j, ∀ ω ∈ G_ev j, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
            |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ η := by
  intro R hR η hη
  refine ⟨fun j ↦ {ω | B j ω R < η}, ?_,
    fun j ω hω u hu ↦ (hB_bound R hR j ω u hu).trans (le_of_lt hω)⟩
  refine (hB_prob R hR η hη).congr fun j ↦ ?_
  congr 1; ext ω; simp [not_lt]

/-- **Stochastic Hjort–Pollard convex Bahadur representation in probability**: over an arbitrary
filter `l` and probability spaces `(Ω j, P j)`, if `M` is positive definite, `U j` is uniformly
tight in norm along `l`, `W j ω` is globally convex and minimized at `u_hat j ω` on events `E_ev j`
with `(P j).real (E_ev j)ᶜ → 0`, and `W j ω` uniformly approximates `halfQuadLinearObj M (U j ω)`
on every closed ball `Metric.closedBall 0 R` on high-probability events `G_ev j`, then
`‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖ → 0` in `(P j).real`-probability along `l`. -/
theorem tendsto_measureReal_bahadur_of_convexOn_quad_approx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in l, (P j).real {ω | K ≤ ‖U j ω‖} < ε)
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hrem : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∃ G_ev : (j : J) → Set (Ω j),
        Tendsto (fun j ↦ (P j).real (G_ev j)ᶜ) l (𝓝 0) ∧
          ∀ j, ∀ ω ∈ G_ev j, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
            |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ η) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun j ↦ (P j).real {ω | δ ≤ ‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖}) l (𝓝 0) := by
  intro δ hδ
  -- Step 1: Extract coercivity, tightness radius `K`, and ball-approximation tolerance `η`.
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_sq_le_inner_toEuclideanLin hM
  obtain ⟨E_ev, hE_tend, hE_good⟩ := hmin_ev
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K, hK_pos, hev_K⟩ := htight (ε / 3) hε3
  let C_op : ℝ := ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ + 1
  have hCop_pos : 0 < C_op := by positivity
  let R : ℝ := C_op * K
  let η : ℝ := (c / 8) * δ ^ 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨G_ev, hG_tend, hG_good⟩ := hrem (R + δ) (by positivity) η hη_pos
  -- Step 2: Confine argmin perturbations on `E_ev j ∩ G_ev j ∩ {‖U‖ < K}`.
  filter_upwards [hev_K, (hE_tend.eventually (gt_mem_nhds hε3)),
    (hG_tend.eventually (gt_mem_nhds hε3))] with j hjK hjE hjG
  have hsub : {ω : Ω j | δ ≤ ‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖} ⊆
      ((E_ev j)ᶜ ∪ (G_ev j)ᶜ) ∪ {ω | K ≤ ‖U j ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff] at hω ⊢
    by_contra! hgood
    obtain ⟨⟨hωE, hωG⟩, hUK⟩ := hgood
    obtain ⟨hconv_ω, hmin_ω⟩ := hE_good j ω hωE
    have hU_inv_le : ‖M⁻¹.toEuclideanLin (U j ω)‖ ≤ R := by
      have hop := M⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm (U j ω)
      rw [LinearMap.coe_toContinuousLinearMap'] at hop
      exact hop.trans (by
        calc ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖U j ω‖
            ≤ C_op * ‖U j ω‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [C_op]; linarith) (norm_nonneg _)
          _ ≤ C_op * K := mul_le_mul_of_nonneg_left hUK.le hCop_pos.le)
    have hgap : 2 * η < (c / 2) * δ ^ 2 := by
      dsimp only [η]
      nlinarith [mul_pos hc_pos (sq_pos_of_pos hδ)]
    have hlt := norm_sub_inv_toEuclideanLin_lt_of_convexOn_closedBall_zero hM hc hconv_ω hδ
      hU_inv_le (hG_good j ω hωG) hgap hmin_ω
    exact not_lt_of_ge hω hlt
  -- Step 3: Sum the three bad-event probabilities under `(P j).real`.
  have hmono : (P j).real {ω | δ ≤ ‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖} ≤
      (P j).real (E_ev j)ᶜ + (P j).real (G_ev j)ᶜ + (P j).real {ω | K ≤ ‖U j ω‖} :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- Ergonomic envelope corollary of `tendsto_measureReal_bahadur_of_convexOn_quad_approx`: if
`|W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R` for all `u ∈ Metric.closedBall 0 R` with
`(P j).real {ω | η ≤ B j ω R} → 0`, then `‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖ → 0` in
probability along `l`. -/
theorem tendsto_measureReal_bahadur_of_convexOn_envelope {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ}
    {B : (j : J) → Ω j → ℝ → ℝ}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in l, (P j).real {ω | K ≤ ‖U j ω‖} < ε)
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hB_bound : ∀ R : ℝ, 0 < R → ∀ j ω,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R)
    (hB_prob : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      Tendsto (fun j ↦ (P j).real {ω | η ≤ B j ω R}) l (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun j ↦ (P j).real {ω | δ ≤ ‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖}) l (𝓝 0) :=
  tendsto_measureReal_bahadur_of_convexOn_quad_approx hM htight hmin_ev
    (exists_good_event_of_envelope hB_bound hB_prob)

end StochasticBahadur

section DistributionalAndGaussianLimits

variable {ι J Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : J) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
  {l : Filter J} [l.IsCountablyGenerated]

private lemma inv_mul_self_mul_inv_transpose_eq_inv {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M⁻¹ * M * M⁻¹.transpose = M⁻¹ := by
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hsymm : M⁻¹.transpose = M⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian.eq
  rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mul, hsymm]

/-- **Hjort–Pollard convex argmin distributional convergence**: along a countably generated filter
`l`, if `M` is positive definite, each `u_hat j` is `(P j)`-a.e. measurable, `U j` converges in
distribution to `Z` along `l` (which automatically supplies norm tightness of `U j`), `W j ω` is
convex and globally minimized at `u_hat j ω` on high-probability events, and `W j ω` uniformly
approximates `halfQuadLinearObj M (U j ω)` on bounded balls in probability, then both the Bahadur
representation holds in probability and `u_hat j` converges in distribution along `l` to
`ω' ↦ M⁻¹.toEuclideanLin (Z ω')`. -/
theorem tendstoInDistribution_of_convexOn_quad_approx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ}
    (hu_meas : ∀ j, AEMeasurable (u_hat j) (P j))
    (hU_clt : TendstoInDistribution U l Z P P')
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hrem : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∃ G_ev : (j : J) → Set (Ω j),
        Tendsto (fun j ↦ (P j).real (G_ev j)ᶜ) l (𝓝 0) ∧
          ∀ j, ∀ ω ∈ G_ev j, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
            |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ η) :
    (∀ δ : ℝ, 0 < δ →
      Tendsto (fun j ↦ (P j).real {ω | δ ≤ ‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖}) l (𝓝 0)) ∧
      TendstoInDistribution u_hat l (fun ω' ↦ M⁻¹.toEuclideanLin (Z ω')) P P' := by
  have htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in l, (P j).real {ω | K ≤ ‖U j ω‖} < ε := by
    intro ε hε
    obtain ⟨K, hK_one, hev⟩ := hU_clt.exists_eventually_measureReal_norm_ge_lt hε
    exact ⟨K, by linarith, hev⟩
  have hbah := tendsto_measureReal_bahadur_of_convexOn_quad_approx hM htight hmin_ev hrem
  have hlin_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ M⁻¹.toEuclideanLin x) :=
    M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  refine ⟨hbah, tendstoInDistribution_of_tendsto_measure_dist_ge
    (hU_clt.continuous_comp hlin_cont) hu_meas fun δ hδ ↦ (hbah δ hδ).congr fun j ↦ ?_⟩
  simp only [Function.comp_apply, dist_eq_norm]

/-- **Huber–White sandwich Gaussian limit for convex argmin estimators**: under the hypotheses of
`tendstoInDistribution_of_convexOn_quad_approx`, if `Z` has Gaussian law `multivariateGaussian 0 S`
(`S.PosSemidef`) and `Z_lim` has Huber–White sandwich Gaussian law
`multivariateGaussian 0 (M⁻¹ * S * M⁻¹.transpose)`, then `u_hat` converges in distribution along `l`
to `Z_lim`. -/
theorem tendstoInDistribution_huber_sandwich_of_convexOn_quad_approx {M S : Matrix ι ι ℝ}
    (hM : M.PosDef) (hS : S.PosSemidef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {Z_lim : Ω'' → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ}
    (hu_meas : ∀ j, AEMeasurable (u_hat j) (P j))
    (hU_clt : TendstoInDistribution U l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hZ_lim : HasLaw Z_lim (multivariateGaussian 0 (M⁻¹ * S * M⁻¹.transpose)) P'')
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hrem : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∃ G_ev : (j : J) → Set (Ω j),
        Tendsto (fun j ↦ (P j).real (G_ev j)ᶜ) l (𝓝 0) ∧
          ∀ j, ∀ ω ∈ G_ev j, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
            |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ η) :
    TendstoInDistribution u_hat l Z_lim P P'' := by
  have hlim := (tendstoInDistribution_of_convexOn_quad_approx hM hu_meas hU_clt hmin_ev hrem).2
  have hfun : (fun ω' ↦ M⁻¹.toEuclideanLin (Z ω')) =
      (fun x ↦ M⁻¹.toEuclideanLin x + 0) ∘ Z := by ext ω' k; simp
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ M⁻¹.toEuclideanLin x + 0) :=
    (M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hmap : P'.map (fun ω' ↦ M⁻¹.toEuclideanLin (Z ω')) =
      multivariateGaussian 0 (M⁻¹ * S * M⁻¹.transpose) := by
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS M⁻¹ 0, map_zero,
      add_zero]
  have hpm : (⟨P'.map (fun ω' ↦ M⁻¹.toEuclideanLin (Z ω')), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι)) = ⟨P''.map Z_lim, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans hZ_lim.map_eq.symm)
  exact ⟨hlim.forall_aemeasurable, hZ_lim.aemeasurable, hpm ▸ hlim.tendsto⟩

/-- **Bartlett information-equality Gaussian limit for convex argmin estimators**: specializing
`tendstoInDistribution_huber_sandwich_of_convexOn_quad_approx` to `S = M` (`M.PosDef`), where
`M⁻¹ * M * M⁻¹.transpose = M⁻¹`, yields asymptotic normality with inverse-information covariance
`multivariateGaussian 0 M⁻¹`. -/
theorem tendstoInDistribution_information_equality_of_convexOn_quad_approx {M : Matrix ι ι ℝ}
    (hM : M.PosDef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {Z_lim : Ω'' → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ}
    (hu_meas : ∀ j, AEMeasurable (u_hat j) (P j))
    (hU_clt : TendstoInDistribution U l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 M) P')
    (hZ_lim : HasLaw Z_lim (multivariateGaussian 0 M⁻¹) P'')
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hrem : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∃ G_ev : (j : J) → Set (Ω j),
        Tendsto (fun j ↦ (P j).real (G_ev j)ᶜ) l (𝓝 0) ∧
          ∀ j, ∀ ω ∈ G_ev j, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
            |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ η) :
    TendstoInDistribution u_hat l Z_lim P P'' :=
  tendstoInDistribution_huber_sandwich_of_convexOn_quad_approx hM hM.posSemidef hu_meas hU_clt hZ
    ((inv_mul_self_mul_inv_transpose_eq_inv hM).symm ▸ hZ_lim) hmin_ev hrem

/-- Ergonomic envelope corollary of `tendstoInDistribution_of_convexOn_quad_approx` when
`|W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R` on `Metric.closedBall 0 R` with
`(P j).real {ω | η ≤ B j ω R} → 0`. -/
theorem tendstoInDistribution_of_convexOn_envelope {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ} {B : (j : J) → Ω j → ℝ → ℝ}
    (hu_meas : ∀ j, AEMeasurable (u_hat j) (P j))
    (hU_clt : TendstoInDistribution U l Z P P')
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hB_bound : ∀ R : ℝ, 0 < R → ∀ j ω,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R)
    (hB_prob : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      Tendsto (fun j ↦ (P j).real {ω | η ≤ B j ω R}) l (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ →
      Tendsto (fun j ↦ (P j).real {ω | δ ≤ ‖u_hat j ω - M⁻¹.toEuclideanLin (U j ω)‖}) l (𝓝 0)) ∧
      TendstoInDistribution u_hat l (fun ω' ↦ M⁻¹.toEuclideanLin (Z ω')) P P' :=
  tendstoInDistribution_of_convexOn_quad_approx hM hu_meas hU_clt hmin_ev
    (exists_good_event_of_envelope hB_bound hB_prob)

/-- Ergonomic envelope corollary of `tendstoInDistribution_huber_sandwich_of_convexOn_quad_approx`
under uniform ball remainder envelopes `B j ω R → 0` in probability. -/
theorem tendstoInDistribution_huber_sandwich_of_convexOn_envelope {M S : Matrix ι ι ℝ}
    (hM : M.PosDef) (hS : S.PosSemidef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {Z_lim : Ω'' → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ} {B : (j : J) → Ω j → ℝ → ℝ}
    (hu_meas : ∀ j, AEMeasurable (u_hat j) (P j))
    (hU_clt : TendstoInDistribution U l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hZ_lim : HasLaw Z_lim (multivariateGaussian 0 (M⁻¹ * S * M⁻¹.transpose)) P'')
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hB_bound : ∀ R : ℝ, 0 < R → ∀ j ω,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R)
    (hB_prob : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      Tendsto (fun j ↦ (P j).real {ω | η ≤ B j ω R}) l (𝓝 0)) :
    TendstoInDistribution u_hat l Z_lim P P'' :=
  tendstoInDistribution_huber_sandwich_of_convexOn_quad_approx hM hS hu_meas hU_clt hZ
    hZ_lim hmin_ev (exists_good_event_of_envelope hB_bound hB_prob)

/-- Ergonomic envelope corollary of
`tendstoInDistribution_information_equality_of_convexOn_quad_approx` under uniform ball remainder
envelopes `B j ω R → 0` in probability. -/
theorem tendstoInDistribution_information_equality_of_convexOn_envelope {M : Matrix ι ι ℝ}
    (hM : M.PosDef)
    {U u_hat : (j : J) → Ω j → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {Z_lim : Ω'' → EuclideanSpace ℝ ι}
    {W : (j : J) → Ω j → EuclideanSpace ℝ ι → ℝ} {B : (j : J) → Ω j → ℝ → ℝ}
    (hu_meas : ∀ j, AEMeasurable (u_hat j) (P j))
    (hU_clt : TendstoInDistribution U l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 M) P')
    (hZ_lim : HasLaw Z_lim (multivariateGaussian 0 M⁻¹) P'')
    (hmin_ev : ∃ E_ev : (j : J) → Set (Ω j),
      Tendsto (fun j ↦ (P j).real (E_ev j)ᶜ) l (𝓝 0) ∧
        ∀ j, ∀ ω ∈ E_ev j, ConvexOn ℝ Set.univ (W j ω) ∧ IsMinOn (W j ω) Set.univ (u_hat j ω))
    (hB_bound : ∀ R : ℝ, 0 < R → ∀ j ω,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
        |W j ω u - halfQuadLinearObj M (U j ω) u| ≤ B j ω R)
    (hB_prob : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      Tendsto (fun j ↦ (P j).real {ω | η ≤ B j ω R}) l (𝓝 0)) :
    TendstoInDistribution u_hat l Z_lim P P'' :=
  tendstoInDistribution_huber_sandwich_of_convexOn_envelope hM hM.posSemidef hu_meas hU_clt hZ
    ((inv_mul_self_mul_inv_transpose_eq_inv hM).symm ▸ hZ_lim) hmin_ev hB_bound hB_prob

end DistributionalAndGaussianLimits

/-! ### 4. Examples and Sharpness -/

section Witnesses

private def softThresh (lam y : ℝ) : ℝ :=
  max (y - lam) 0 - max (-y - lam) 0

private lemma softThresh_opt {lam : ℝ} (hlam : 0 ≤ lam) (y x : ℝ) :
    (1 / 2 : ℝ) * (softThresh lam y) ^ 2 - y * softThresh lam y + lam * |softThresh lam y| ≤
      (1 / 2 : ℝ) * x ^ 2 - y * x + lam * |x| := by
  dsimp only [softThresh]
  by_cases h1 : lam ≤ y
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
      abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (x - (y - lam)), le_abs_self x]
  · by_cases h2 : y ≤ -lam
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      have hst : 0 - (-y - lam) = y + lam := by ring
      rw [hst, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (x - (y + lam)), neg_le_abs x]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
      have hy_abs : |y| ≤ lam := abs_le.mpr ⟨by linarith, by linarith⟩
      have hyx : y * x ≤ lam * |x| :=
        (le_abs_self (y * x)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy_abs (abs_nonneg x))
      nlinarith [sq_nonneg x]

/-- **Active 2D non-quadratic convex $\ell_1$-perturbed (Lasso) witness**: on
`EuclideanSpace ℝ (Fin 2)` with positive-definite matrix `M = 1`, Gaussian law
`multivariateGaussian 0 M`, and non-quadratic convex criteria
`W n ω u = halfQuadLinearObj M ω u + (1 / (n + 1)) * (|u 0| + |u 1|)` minimized by coordinatewise
soft-thresholding `u_hat n ω`, all hypotheses of
`tendstoInDistribution_information_equality_of_convexOn_quad_approx` hold, `W n ω` is never a
quadratic-linear polynomial, `u_hat 0 ω ≠ M⁻¹ (U 0 ω)` on nonzero inputs, and `u_hat n` converges
in Bahadur probability and in distribution to `multivariateGaussian 0 M⁻¹`. -/
theorem exists_convexOn_l1_information_equality_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (M : Matrix (Fin 2) (Fin 2) ℝ)
        (U u_hat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (W : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
        M.PosDef ∧
        (∀ n ω, ConvexOn ℝ Set.univ (W n ω) ∧ IsMinOn (W n ω) Set.univ (u_hat n ω)) ∧
        (∀ n ω, ¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (c₀ : ℝ),
          ∀ u, W n ω u = halfQuadLinearObj A b u + c₀) ∧
        (∃ ω, u_hat 0 ω ≠ M⁻¹.toEuclideanLin (U 0 ω)) ∧
        (∀ n, AEMeasurable (u_hat n) (multivariateGaussian 0 M)) ∧
        TendstoInDistribution U atTop id
          (fun _ ↦ multivariateGaussian 0 M) (multivariateGaussian 0 M) ∧
        (∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
          ∃ G_ev : ℕ → Set (EuclideanSpace ℝ (Fin 2)),
            Tendsto (fun n ↦ (multivariateGaussian 0 M).real (G_ev n)ᶜ) atTop (𝓝 0) ∧
              ∀ n, ∀ ω ∈ G_ev n, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                |W n ω u - halfQuadLinearObj M (U n ω) u| ≤ η) ∧
        (∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (multivariateGaussian 0 M).real
          {ω | δ ≤ ‖u_hat n ω - M⁻¹.toEuclideanLin (U n ω)‖}) atTop (𝓝 0)) ∧
        TendstoInDistribution u_hat atTop id
          (fun _ ↦ multivariateGaussian 0 M) (multivariateGaussian 0 M⁻¹) := by
  -- Step 1: Set up the 2D identity curvature, soft-thresholding estimator, and Lasso criterion.
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hM : M.PosDef := Matrix.PosDef.one
  let U : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ω
  let lam : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  let u_hat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ toLp 2 fun i ↦ softThresh (lam n) (ω i)
  let W : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ω u ↦ halfQuadLinearObj M ω u + lam n * (|u 0| + |u 1|)
  have hW_decomp : ∀ n ω u, W n ω u =
      ((1 / 2 : ℝ) * (u 0) ^ 2 - ω 0 * u 0 + lam n * |u 0|) +
        ((1 / 2 : ℝ) * (u 1) ^ 2 - ω 1 * u 1 + lam n * |u 1|) := fun n ω u ↦ by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u = u := by
      simp [Matrix.toEuclideanLin]
    dsimp only [W, M]
    rw [halfQuadLinearObj_apply, h1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  -- Step 2: Verify global convexity and coordinatewise soft-thresholding optimality of `W n ω`.
  have hconv_min : ∀ n ω, ConvexOn ℝ Set.univ (W n ω) ∧ IsMinOn (W n ω) Set.univ (u_hat n ω) := by
    intro n ω
    have hpen_conv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin 2) ↦ |u 0| + |u 1|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      linarith
    refine ⟨(convexOn_univ_halfQuadLinearObj hM.posSemidef ω).add
      (hpen_conv.smul (hlam_pos n).le), fun u _ ↦ ?_⟩
    change W n ω (u_hat n ω) ≤ W n ω u
    rw [hW_decomp n ω (u_hat n ω), hW_decomp n ω u]
    exact add_le_add (softThresh_opt (hlam_pos n).le (ω 0) (u 0))
      (softThresh_opt (hlam_pos n).le (ω 1) (u 1))
  -- Step 3: Show `W n ω` is strictly non-quadratic and `u_hat 0` differs from `M⁻¹ (U 0)`.
  have hnonquad : ∀ n ω, ¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (c₀ : ℝ), ∀ u, W n ω u = halfQuadLinearObj A b u + c₀ := by
    rintro n ω ⟨A, b, c₀, hEq⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
    have hquad_scale : ∀ t : ℝ,
        halfQuadLinearObj A b (t • e₀) + halfQuadLinearObj A b ((-t) • e₀) -
          2 * halfQuadLinearObj A b 0 = t ^ 2 * ⟪e₀, A.toEuclideanLin e₀⟫ := fun t ↦ by
      rw [halfQuadLinearObj_zero_right, halfQuadLinearObj_apply, halfQuadLinearObj_apply,
        map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hW_scale : ∀ t : ℝ, 0 ≤ t →
        W n ω (t • e₀) + W n ω ((-t) • e₀) - 2 * W n ω 0 = t ^ 2 + 2 * lam n * t := fun t ht ↦ by
      have he00 : e₀ 0 = 1 := rfl
      have he01 : e₀ 1 = 0 := rfl
      rw [hW_decomp n ω (t • e₀), hW_decomp n ω ((-t) • e₀), hW_decomp n ω 0]
      simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, he00, he01, mul_one, mul_zero,
        abs_zero, abs_neg, abs_of_nonneg ht]
      ring
    have h1 : 1 ^ 2 + 2 * lam n * 1 = 1 ^ 2 * ⟪e₀, A.toEuclideanLin e₀⟫ := by
      have := hW_scale 1 zero_le_one
      rw [hEq, hEq, hEq] at this
      linarith [hquad_scale 1]
    have h2 : 2 ^ 2 + 2 * lam n * 2 = 2 ^ 2 * ⟪e₀, A.toEuclideanLin e₀⟫ := by
      have := hW_scale 2 (by norm_num)
      rw [hEq, hEq, hEq] at this
      linarith [hquad_scale 2]
    linarith [hlam_pos n]
  have hne_lin : ∃ ω, u_hat 0 ω ≠ M⁻¹.toEuclideanLin (U 0 ω) := by
    refine ⟨toLp 2 ![2, 0], fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u_hat, U, M, softThresh, lam, Matrix.toEuclideanLin] at h0
    norm_num at h0
  -- Step 4: Establish measurability, score convergence in distribution, and uniform ball decay.
  have hu_cont : ∀ n, Continuous (u_hat n) := fun n ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hproj : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact ((hproj.sub continuous_const).max continuous_const).sub
      (((hproj.neg.sub continuous_const).max continuous_const))
  have hu_meas : ∀ n, AEMeasurable (u_hat n) (multivariateGaussian 0 M) :=
    fun n ↦ (hu_cont n).measurable.aemeasurable
  have hU_clt : TendstoInDistribution U atTop id
      (fun _ ↦ multivariateGaussian 0 M) (multivariateGaussian 0 M) :=
    tendstoInDistribution_const aemeasurable_id
  have hrem : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
      ∃ G_ev : ℕ → Set (EuclideanSpace ℝ (Fin 2)),
        Tendsto (fun n ↦ (multivariateGaussian 0 M).real (G_ev n)ᶜ) atTop (𝓝 0) ∧
          ∀ n, ∀ ω ∈ G_ev n, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
            |W n ω u - halfQuadLinearObj M (U n ω) u| ≤ η := by
    intro R _ η hη
    let G_ev : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun n ↦ if 2 * R * lam n ≤ η then Set.univ else ∅
    have hev : ∀ᶠ n in atTop, 2 * R * lam n ≤ η := by
      have htend : Tendsto (fun n : ℕ ↦ 2 * R * lam n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * R)
      exact (htend.eventually (gt_mem_nhds hη)).mono fun n hn ↦ hn.le
    refine ⟨G_ev, tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_), fun n ω hω u hu ↦ ?_⟩
    · dsimp only [G_ev]
      rw [ite_eq_left hn, compl_univ, measureReal_empty]
    · dsimp only [G_ev] at hω
      split_ifs at hω with hle
      · have hu_norm : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have hu0 : |u 0| ≤ R := (Real.norm_eq_abs (u 0)).symm.trans_le
          ((PiLp.norm_apply_le u 0).trans hu_norm)
        have hu1 : |u 1| ≤ R := (Real.norm_eq_abs (u 1)).symm.trans_le
          ((PiLp.norm_apply_le u 1).trans hu_norm)
        have hdiff : W n ω u - halfQuadLinearObj M (U n ω) u = lam n * (|u 0| + |u 1|) := by
          dsimp only [W, U]; ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (hlam_pos n).le (by positivity))]
        nlinarith [hlam_pos n]
      · exact False.elim hω
  -- Step 5: Conclude Bahadur representation and Bartlett Gaussian convergence in distribution.
  have hmin_ev : ∃ E_ev : ℕ → Set (EuclideanSpace ℝ (Fin 2)),
      Tendsto (fun n ↦ (multivariateGaussian 0 M).real (E_ev n)ᶜ) atTop (𝓝 0) ∧
        ∀ n, ∀ ω ∈ E_ev n, ConvexOn ℝ Set.univ (W n ω) ∧ IsMinOn (W n ω) Set.univ (u_hat n ω) :=
    ⟨fun _ ↦ Set.univ, by simp, fun n ω _ ↦ hconv_min n ω⟩
  have hbah := (tendstoInDistribution_of_convexOn_quad_approx hM hu_meas hU_clt hmin_ev hrem).1
  have hinfo := tendstoInDistribution_information_equality_of_convexOn_quad_approx hM hu_meas
    hU_clt HasLaw.id HasLaw.id hmin_ev hrem
  exact ⟨hnt, M, U, u_hat, W, hM, hconv_min, hnonquad, hne_lin, hu_meas, hU_clt, hrem, hbah, hinfo⟩

/-- **Sharpness of global convexity (`ConvexOn`)**: there exists a continuous non-convex function
`W : EuclideanSpace ℝ (Fin 1) → ℝ` that agrees identically (`η = 0`) with
`halfQuadLinearObj 1 0` on `Metric.closedBall 0 1`, yet attains its global minimum on `Set.univ` at
`u_hat` with `‖u_hat‖ = 2 > 1`. -/
theorem exists_not_convexOn_argmin_outside_ball :
    ∃ (W : EuclideanSpace ℝ (Fin 1) → ℝ) (u_hat : EuclideanSpace ℝ (Fin 1)),
      Continuous W ∧
      ¬ ConvexOn ℝ Set.univ W ∧
      (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        W u = halfQuadLinearObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 u) ∧
      IsMinOn W Set.univ u_hat ∧
      ‖u_hat‖ = 2 := by
  let W : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u ↦ min ((1 / 2 : ℝ) * (u 0) ^ 2) ((u 0 - 2) ^ 2 - 1 / 2)
  let u_hat : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ (2 : ℝ)
  have hproj : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hW_cont : Continuous W :=
    (continuous_const.mul (hproj.pow 2)).min (((hproj.sub continuous_const).pow 2).sub
      continuous_const)
  have hball : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      W u = halfQuadLinearObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 u := by
    intro u hu
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hu0 : u 0 ≤ 1 :=
      (le_abs_self (u 0)).trans ((Real.norm_eq_abs (u 0)).symm.trans_le
        ((PiLp.norm_apply_le u 0).trans hu_norm))
    have hbranch : (1 / 2 : ℝ) * (u 0) ^ 2 ≤ (u 0 - 2) ^ 2 - 1 / 2 := by
      nlinarith
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u = u := by
      simp [Matrix.toEuclideanLin]
    have hquad : halfQuadLinearObj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 u =
        (1 / 2 : ℝ) * (u 0) ^ 2 := by
      rw [halfQuadLinearObj_apply, h1, inner_zero_left, sub_zero]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one]
      ring
    rw [hquad]
    exact min_eq_left hbranch
  have hW_hat : W u_hat = -1 / 2 := by
    dsimp only [W, u_hat]
    norm_num
  have hmin : IsMinOn W Set.univ u_hat := by
    intro u _
    change W u_hat ≤ W u
    rw [hW_hat]
    exact le_min (by nlinarith [sq_nonneg (u 0)]) (by nlinarith [sq_nonneg (u 0 - 2)])
  have hnorm_hat : ‖u_hat‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [u_hat]
  have hnot_conv : ¬ ConvexOn ℝ Set.univ W := by
    intro hconv
    have hlt := norm_sub_inv_toEuclideanLin_lt_of_convexOn_closedBall_zero
      (M := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one (c := 1) (R := 0) (δ := 1) (η := 0)
      (fun v ↦ by
        have hv : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := by
          simp [Matrix.toEuclideanLin]
        rw [hv, real_inner_self_eq_norm_sq, one_mul])
      hconv zero_lt_one (U := 0) (u_hat := u_hat) (by simp)
      (fun u hu ↦ by rw [zero_add] at hu; rw [hball u hu, sub_self, abs_zero])
      (by norm_num) hmin
    rw [map_zero, sub_zero, hnorm_hat] at hlt
    norm_num at hlt
  exact ⟨W, u_hat, hW_cont, hnot_conv, hball, hmin, hnorm_hat⟩

end Witnesses

end ProbabilityTheory

end
