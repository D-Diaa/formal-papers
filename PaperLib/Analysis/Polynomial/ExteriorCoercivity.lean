/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Polynomial.L1Norm

import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Polynomial $\ell^1$-Norm Exterior Coercivity and Unit-Disc Uniform Convergence

This module establishes $\ell^1$-norm coercivity estimates for polynomials multiplied by linear
factors $(1 - \lambda_i X)$ whose parameters lie outside the closed unit disc (`1 < ‖lam i‖`),
together with unit-ball uniform and locally uniform convergence consequences of coefficient
$\ell^1$-norm convergence, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Polynomial.l1Norm_C_mul`: constant-multiple homogeneity
  `(C a * P).l1Norm = ‖a‖ * P.l1Norm` over a normed commutative ring with multiplicative norm.
* `PaperLib.Polynomial.l1Norm_one_sub_C_mul_X_mul`: single-factor lower bound
  `(‖μ‖ - 1) * P.l1Norm ≤ ((1 - C μ * X) * P).l1Norm`.
* `PaperLib.Polynomial.prod_norm_sub_one_mul_l1Norm_le`: iterated product lower bound for
  `∏ i : Fin q, (1 - C (lam i) * X)` when `∀ i, 1 < ‖lam i‖`.
* `PaperLib.Polynomial.l1Norm_le_of_mul_poly`: existence of a positive coercivity constant `C > 0`
  satisfying `P.l1Norm ≤ C * (B * P).l1Norm` for all `P : R[X]`.
* `PaperLib.Polynomial.tendstoUniformlyOn_eval_closedBall_one_of_l1Norm_tendsto`: uniform
  convergence of polynomial evaluations on `Metric.closedBall (0 : R) 1` from `l1Norm`
  convergence.
* `PaperLib.Polynomial.tendstoLocallyUniformlyOn_eval_ball_one_of_l1Norm_tendsto`: locally uniform
  convergence of polynomial evaluations on `Metric.ball (0 : R) 1` from `l1Norm` convergence.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, Cambridge University Press, 1996,
  DOI `10.1017/cbo9780511530074`.
* R. B. Burckel, *An Introduction to Classical Complex Analysis, Vol. 1*, Birkhäuser, Basel,
  1979, DOI `10.1007/978-3-0348-9374-9`.
-/

public section

open Filter Topology
open scoped Polynomial

namespace PaperLib.Polynomial

/-- Left multiplication by a constant polynomial scales the coefficient $\ell^1$-norm by `‖a‖`
over a normed commutative ring with multiplicative norm. -/
theorem l1Norm_C_mul {R : Type*} [NormedCommRing R] [NormMulClass R] (a : R) (P : R[X]) :
    (Polynomial.C a * P).l1Norm = ‖a‖ * P.l1Norm := by
  have hsupp : (Polynomial.C a * P).support ⊆ P.support := by
    rw [← Polynomial.smul_eq_C_mul]
    exact Polynomial.support_smul a P
  rw [Polynomial.l1Norm_eq_sum_of_support_subset _ hsupp, Polynomial.l1Norm_eq_sum_support,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_C_mul, norm_mul]

/-- Lower $\ell^1$-norm bound for multiplying by a single linear factor `1 - C μ * X`:
`(‖μ‖ - 1) * P.l1Norm ≤ ((1 - C μ * X) * P).l1Norm`. -/
theorem l1Norm_one_sub_C_mul_X_mul {R : Type*} [NormedCommRing R] [NormMulClass R] (μ : R)
    (P : R[X]) :
    (‖μ‖ - 1) * P.l1Norm ≤ ((1 - Polynomial.C μ * Polynomial.X) * P).l1Norm := by
  have hshift : (Polynomial.X * P).l1Norm = P.l1Norm := by
    rw [mul_comm, ← pow_one Polynomial.X, Polynomial.l1Norm_mul_X_pow]
  have hid : Polynomial.C μ * (Polynomial.X * P) =
      P - (1 - Polynomial.C μ * Polynomial.X) * P := by
    ring
  have htri : ‖μ‖ * P.l1Norm ≤
      P.l1Norm + ((1 - Polynomial.C μ * Polynomial.X) * P).l1Norm := by
    conv_lhs => rw [← hshift, ← l1Norm_C_mul μ (Polynomial.X * P), hid]
    exact Polynomial.l1Norm_sub_le P ((1 - Polynomial.C μ * Polynomial.X) * P)
  linarith

/-- Iterated $\ell^1$-norm lower bound for a finite product of exterior linear factors
`1 - C (lam i) * X` with `1 < ‖lam i‖` for all `i : Fin q`. -/
theorem prod_norm_sub_one_mul_l1Norm_le {R : Type*} [NormedCommRing R] [NormMulClass R]
    (q : ℕ) (lam : Fin q → R) (hlam : ∀ i : Fin q, 1 < ‖lam i‖) (P : R[X]) :
    (∏ i : Fin q, (‖lam i‖ - 1)) * P.l1Norm ≤
      ((∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)) * P).l1Norm := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hih := ih (fun j ↦ lam j.succ) (fun j ↦ hlam j.succ)
    have hhead : 0 ≤ ‖lam 0‖ - 1 := sub_nonneg.mpr (hlam 0).le
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hih hhead).trans
      (l1Norm_one_sub_C_mul_X_mul (lam 0) _)

/-- Polynomial $\ell^1$-norm coercivity for exterior roots: if
`B = ∏ i : Fin q, (1 - C (lam i) * X)` with `1 < ‖lam i‖` for all `i`, then there exists
`C > 0` such that `P.l1Norm ≤ C * (B * P).l1Norm` for all `P : R[X]`. -/
theorem l1Norm_le_of_mul_poly {R : Type*} [NormedCommRing R] [NormMulClass R] {q : ℕ}
    {lam : Fin q → R} (hlam : ∀ i : Fin q, 1 < ‖lam i‖)
    {B : R[X]} (hB : B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : R[X], P.l1Norm ≤ C * (B * P).l1Norm := by
  let c : ℝ := ∏ i : Fin q, (‖lam i‖ - 1)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hlam i)
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun P ↦ ?_⟩
  have hle : c * P.l1Norm ≤ (B * P).l1Norm :=
    hB ▸ prod_norm_sub_one_mul_l1Norm_le q lam hlam P
  calc
    P.l1Norm = c⁻¹ * (c * P.l1Norm) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ ≤ c⁻¹ * (B * P).l1Norm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc_pos).le

/-- Convergence of polynomials in the coefficient $\ell^1$-norm implies uniform convergence of
polynomial evaluations on the closed unit ball `Metric.closedBall (0 : R) 1`. -/
theorem tendstoUniformlyOn_eval_closedBall_one_of_l1Norm_tendsto {R : Type*} [NormedCommRing R]
    {Q : ℕ → R[X]} {Qstar : R[X]}
    (hQ : Filter.Tendsto (fun m ↦ (Q m - Qstar).l1Norm) Filter.atTop (nhds 0)) :
    TendstoUniformlyOn (fun m z ↦ (Q m).eval z) Qstar.eval Filter.atTop
      (Metric.closedBall (0 : R) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hQ ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm z hz ↦ ?_⟩
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hmax : max 1 ‖z‖ = 1 := max_eq_left hzn
  have hdiff : ‖(Q m - Qstar).eval z‖ ≤ (Q m - Qstar).l1Norm := by
    simpa [hmax] using (Q m - Qstar).norm_eval_le_l1Norm_mul z
  have hnorm_lt : (Q m - Qstar).l1Norm < ε := by
    have hdist := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Q m - Qstar).l1Norm_nonneg] at hdist
  rw [dist_comm, dist_eq_norm, ← Polynomial.eval_sub]
  exact hdiff.trans_lt hnorm_lt

/-- Convergence of polynomials in the coefficient $\ell^1$-norm implies locally uniform convergence
of polynomial evaluations on the open unit ball `Metric.ball (0 : R) 1`. -/
theorem tendstoLocallyUniformlyOn_eval_ball_one_of_l1Norm_tendsto {R : Type*} [NormedCommRing R]
    {Q : ℕ → R[X]} {Qstar : R[X]}
    (hQ : Filter.Tendsto (fun m ↦ (Q m - Qstar).l1Norm) Filter.atTop (nhds 0)) :
    TendstoLocallyUniformlyOn (fun m z ↦ (Q m).eval z) Qstar.eval Filter.atTop
      (Metric.ball (0 : R) 1) :=
  ((tendstoUniformlyOn_eval_closedBall_one_of_l1Norm_tendsto hQ).mono
    Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn

end PaperLib.Polynomial
