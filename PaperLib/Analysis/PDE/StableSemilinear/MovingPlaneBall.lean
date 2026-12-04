/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StableSemilinear.MovingPlaneHyperplane

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Moving-Planes Radial Symmetry and Radial PDE Lifting on Euclidean Balls

This module specializes the convex-domain moving-planes theory of
`PaperLib.Analysis.PDE.StableSemilinear.MovingPlaneHyperplane` to Euclidean balls
`Metric.ball x₀ R` (`0 < R`), proving the Gidas–Ni–Nirenberg radial symmetry, strict radial
decrease, unique center maximization, radial ODE reduction, and converse radial-to-PDE lifting
(including `C²` regularity and the PDE at the origin `x₀`).

## Main declarations

* `MovingPlaneSymmetry.infInner_ball`,
  `MovingPlaneSymmetry.reflectPlane_mem_ball_of_mem_cap`,
  `MovingPlaneSymmetry.reflectPlane_mem_ball_center`: hyperplane reflection geometry on balls.
* `MovingPlaneSymmetry.eq_of_norm_sub_eq_on_ball`,
  `MovingPlaneSymmetry.lt_of_norm_sub_lt_on_ball`,
  `MovingPlaneSymmetry.lt_center_on_ball`,
  `MovingPlaneSymmetry.sSup_image_closedBall_eq`: radial symmetry, strict radial decrease, and
  unique center maximization for positive `C²(ball x₀ R) ∩ C(closedBall x₀ R)` Dirichlet solutions
  of `Δ u + f(u) = 0`.
* `MovingPlaneSymmetry.exists_radialProfile_on_ball`: radial ODE reduction for ball solutions.
* `MovingPlaneSymmetry.continuousOn_comp_norm_sub_of_continuousOn`,
  `MovingPlaneSymmetry.contDiffOn_two_comp_norm_sub_of_even`,
  `MovingPlaneSymmetry.laplacian_comp_norm_sub_center`,
  `MovingPlaneSymmetry.laplacian_comp_norm_sub_ne`,
  `MovingPlaneSymmetry.pde_of_radialProfile_on_ball`: converse radial-to-PDE lifting including
  `C²` regularity and the PDE across the origin `x₀`.
-/

public section

noncomputable section

namespace MovingPlaneSymmetry

open Filter InnerProductSpace Metric Set TauCeti.PDE Topology
open scoped ContDiff InnerProductSpace Laplacian

section BallGeometry

variable {n : ℕ}

/-- Supporting minimum projection of `Metric.ball x₀ R` (`0 < R`) along a unit vector `e`. -/
theorem infInner_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    infInner (Metric.ball x₀ R) e = ⟪x₀, e⟫_ℝ - R := by
  refine infInner_eq_of_forall_mem_closure Metric.isBounded_ball ?_ ?_
  · rw [closure_ball x₀ hR.ne']
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hbd : ⟪x₀ - x, e⟫_ℝ ≤ R := by
      calc ⟪x₀ - x, e⟫_ℝ ≤ ‖x₀ - x‖ * ‖e‖ := real_inner_le_norm _ _
        _ = ‖x - x₀‖ := by rw [norm_sub_rev, he, mul_one]
        _ ≤ R := hx
    rw [inner_sub_left] at hbd
    linarith
  · refine ⟨x₀ - R • e, ?_, ?_⟩
    · rw [closure_ball x₀ hR.ne', Metric.mem_closedBall, dist_eq_norm,
        show (x₀ - R • e) - x₀ = -(R • e) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hR.le, he, mul_one]
    · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]

private lemma norm_sub_sq_reflectPlane (x₀ : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖reflectPlane e lam x - x₀‖ ^ 2 =
      ‖x - x₀‖ ^ 2 + 4 * (lam - ⟪x, e⟫_ℝ) * (lam - ⟪x₀, e⟫_ℝ) := by
  rw [reflectPlane_apply, show x + (2 * (lam - ⟪x, e⟫_ℝ)) • e - x₀ =
      (x - x₀) + (2 * (lam - ⟪x, e⟫_ℝ)) • e by abel,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    inner_sub_left]
  ring

/-- Reflection across a hyperplane strictly before the center `⟪x₀, e⟫_ℝ` maps the corresponding
cap into `Metric.ball x₀ R`. -/
theorem reflectPlane_mem_ball_of_mem_cap (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {lam : ℝ} (hlam : lam < ⟪x₀, e⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cap (Metric.ball x₀ R) e lam) :
    reflectPlane e lam x ∈ Metric.ball x₀ R := by
  rcases mem_cap_iff.mp hx with ⟨hxB, hx_lt⟩
  rw [Metric.mem_ball, dist_eq_norm] at hxB ⊢
  have hsq : ‖reflectPlane e lam x - x₀‖ ^ 2 < R ^ 2 := by
    rw [norm_sub_sq_reflectPlane x₀ he lam x]
    have hneg : 4 * (lam - ⟪x, e⟫_ℝ) * (lam - ⟪x₀, e⟫_ℝ) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [pow_lt_pow_left₀ hxB (norm_nonneg _) two_ne_zero]
  exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hsq

/-- Reflection across any hyperplane passing through `x₀` preserves `Metric.ball x₀ R`. -/
theorem reflectPlane_mem_ball_center (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball x₀ R) :
    reflectPlane e ⟪x₀, e⟫_ℝ x ∈ Metric.ball x₀ R := by
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have hsq : ‖reflectPlane e ⟪x₀, e⟫_ℝ x - x₀‖ ^ 2 = ‖x - x₀‖ ^ 2 := by
    rw [norm_sub_sq_reflectPlane x₀ he ⟪x₀, e⟫_ℝ x, sub_self, mul_zero, add_zero]
  rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

end BallGeometry

section BallSymmetry

variable {n : ℕ} [NeZero n]

/-- **Gidas–Ni–Nirenberg radial symmetry on Euclidean balls.** Any positive `C²(ball x₀ R) ∩
C(closedBall x₀ R)` Dirichlet solution of `Δ u + f(u) = 0` depends only on `‖x - x₀‖`. -/
theorem eq_of_norm_sub_eq_on_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ R))
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (Metric.ball x₀ R), u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball x₀ R, Δ u x + f (u x) = 0)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R)
    (hnorm : ‖x - x₀‖ = ‖y - x₀‖) :
    u x = u y := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let e : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le),
        inv_mul_cancel₀ hxy_pos.ne']
    have hmid : ⟪(x - x₀) + (y - x₀), x - y⟫_ℝ = 0 := by
      have hsq : ⟪x - x₀, x - x₀⟫_ℝ - ⟪y - x₀, y - x₀⟫_ℝ = 0 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm, sub_self]
      calc ⟪(x - x₀) + (y - x₀), x - y⟫_ℝ
          = ⟪(x - x₀) + (y - x₀), (x - x₀) - (y - x₀)⟫_ℝ := by congr 1; abel
        _ = ⟪x - x₀, x - x₀⟫_ℝ - ⟪x - x₀, y - x₀⟫_ℝ +
              (⟪y - x₀, x - x₀⟫_ℝ - ⟪y - x₀, y - x₀⟫_ℝ) := by
            rw [inner_add_left, inner_sub_right (x - x₀), inner_sub_right (y - x₀)]
        _ = 0 := by rw [real_inner_comm (y - x₀) (x - x₀)]; linarith
    have hrefl_xy : reflectPlane e ⟪x₀, e⟫_ℝ x = y := by
      have hdiff : 2 * (⟪x₀, e⟫_ℝ - ⟪x, e⟫_ℝ) = -‖x - y‖ := by
        have h1 : 2 * ⟪x₀, x - y⟫_ℝ = ⟪x, x - y⟫_ℝ + ⟪y, x - y⟫_ℝ := by
          rw [inner_add_left, inner_sub_left, inner_sub_left] at hmid; linarith
        have h2 : 2 * (⟪x₀, x - y⟫_ℝ - ⟪x, x - y⟫_ℝ) = -‖x - y‖ ^ 2 := by
          rw [mul_sub, h1, show ⟪x, x - y⟫_ℝ + ⟪y, x - y⟫_ℝ - 2 * ⟪x, x - y⟫_ℝ = -⟪x - y, x - y⟫_ℝ
            by rw [inner_sub_left]; ring, real_inner_self_eq_norm_sq]
        dsimp [e]
        rw [inner_smul_right, inner_smul_right, ← mul_sub, mul_left_comm, h2]
        field_simp [hxy_pos.ne']
      rw [reflectPlane_apply, hdiff, neg_smul, smul_smul, mul_inv_cancel₀ hxy_pos.ne', one_smul]
      abel
    have hsymm := comp_reflectPlane_eq_of_symm Metric.isOpen_ball
      ⟨x₀, Metric.mem_ball_self hR⟩ Metric.isBounded_ball (convex_ball x₀ R) he
      (by rw [infInner_ball x₀ hR he]; linarith)
      (fun _ hμ _ hz ↦ reflectPlane_mem_ball_of_mem_cap x₀ hR he hμ.2 hz)
      (fun _ hz ↦ reflectPlane_mem_ball_center x₀ he hz)
      hf (by rwa [closure_ball x₀ hR.ne']) hu_cd hu_pos hu_fr hu_pde
    rw [← hrefl_xy]
    exact (hsymm x (by rwa [closure_ball x₀ hR.ne'])).symm

/-- **Strict radial decrease on Euclidean balls.** Any positive `C²(ball x₀ R) ∩
C(closedBall x₀ R)` Dirichlet solution of `Δ u + f(u) = 0` is strictly radially decreasing. -/
theorem lt_of_norm_sub_lt_on_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ R))
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (Metric.ball x₀ R), u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball x₀ R, Δ u x + f (u x) = 0)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R)
    (hnorm : ‖x - x₀‖ < ‖y - x₀‖) :
    u y < u x := by
  have hy_le : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hxB : x ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_le hy_le
  rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
  · have hy_fr : y ∈ frontier (Metric.ball x₀ R) := by
      rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm]; exact hy_eq
    rw [hu_fr y hy_fr]
    exact hu_pos x hxB
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x' : EuclideanSpace ℝ (Fin n) := x₀ - ‖x - x₀‖ • e₀
    let y' : EuclideanSpace ℝ (Fin n) := x₀ - ‖y - x₀‖ • e₀
    have hx'B : x' ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, show x' - x₀ = -(‖x - x₀‖ • e₀) by simp [x'],
        norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
      exact hnorm.trans hy_lt
    have hy'B : y' ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, show y' - x₀ = -(‖y - x₀‖ • e₀) by simp [y'],
        norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
      exact hy_lt
    have hx_eq : u x = u x' :=
      eq_of_norm_sub_eq_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde hx
        (Metric.ball_subset_closedBall hx'B) (by
          rw [show x' - x₀ = -(‖x - x₀‖ • e₀) by simp [x'], norm_neg, norm_smul,
            Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one])
    have hy_eq : u y = u y' :=
      eq_of_norm_sub_eq_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde hy
        (Metric.ball_subset_closedBall hy'B) (by
          rw [show y' - x₀ = -(‖y - x₀‖ • e₀) by simp [y'], norm_neg, norm_smul,
            Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one])
    have hstep : y' + (‖y - x₀‖ - ‖x - x₀‖) • e₀ = x' := by
      dsimp [x', y']; rw [sub_smul, sub_eq_add_neg, add_assoc]; abel
    have hinner_le : ⟪y', e₀⟫_ℝ + (‖y - x₀‖ - ‖x - x₀‖) ≤ ⟪x₀, e₀⟫_ℝ := by
      dsimp [y']
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀,
        one_pow, mul_one]
      linarith [norm_nonneg (x - x₀)]
    rw [hx_eq, hy_eq, ← hstep]
    exact lt_add_smul_of_reflectPlane_mem Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hR⟩
      Metric.isBounded_ball (convex_ball x₀ R) he₀ (by rw [infInner_ball x₀ hR he₀]; linarith)
      (fun _ hμ _ hz ↦ reflectPlane_mem_ball_of_mem_cap x₀ hR he₀ hμ.2 hz)
      hf (by rwa [closure_ball x₀ hR.ne']) hu_cd hu_pos hu_fr hu_pde hy'B
      (sub_pos.mpr hnorm) hinner_le

/-- **Unique center maximizer on Euclidean balls.** Any positive `C²(ball x₀ R) ∩
C(closedBall x₀ R)` Dirichlet solution of `Δ u + f(u) = 0` achieves its strict global maximum
on `closedBall x₀ R` uniquely at `x₀`. -/
theorem lt_center_on_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ R))
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (Metric.ball x₀ R), u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball x₀ R, Δ u x + f (u x) = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall x₀ R) (hne : x ≠ x₀) :
    u x < u x₀ :=
  lt_of_norm_sub_lt_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde
    (Metric.mem_closedBall_self hR.le) hx (by simpa using norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- The supremum of `u` over `Metric.closedBall x₀ R` equals `u x₀`. -/
theorem sSup_image_closedBall_eq (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ R))
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (Metric.ball x₀ R), u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball x₀ R, Δ u x + f (u x) = 0) :
    sSup (u '' Metric.closedBall x₀ R) = u x₀ := by
  have hle : ∀ y ∈ u '' Metric.closedBall x₀ R, y ≤ u x₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · exact (lt_center_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde hx hne).le
  exact le_antisymm (csSup_le ⟨u x₀, x₀, Metric.mem_closedBall_self hR.le, rfl⟩ hle)
    (le_csSup ⟨u x₀, hle⟩ ⟨x₀, Metric.mem_closedBall_self hR.le, rfl⟩)

private lemma deriv_even_zero {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R)) (hφ_even : ∀ r, φ (-r) = φ r) :
    deriv φ 0 = 0 := by
  have hdiff0 : DifferentiableAt ℝ φ 0 :=
    (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩)).differentiableAt (by norm_num)
  have hd1 : HasDerivAt (fun r : ℝ ↦ φ (-r)) (-deriv φ 0) 0 :=
    (hdiff0.hasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun r : ℝ ↦ φ (-r)) (deriv φ 0) 0 := by
    simpa [hφ_even] using hdiff0.hasDerivAt
  linarith [hd1.unique hd2]

/-- **Radial ODE reduction on Euclidean balls.** Every positive `C²(ball x₀ R) ∩
C(closedBall x₀ R)` Dirichlet solution `u` of `Δ u + f(u) = 0` equals `φ ‖x - x₀‖` for an even
strictly decreasing radial profile `φ` solving `φ'' + (n - 1)/r · φ' + f(φ) = 0` on `(0, R)`.
-/
theorem exists_radialProfile_on_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball x₀ R))
    (hu_pos : ∀ x ∈ Metric.ball x₀ R, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (Metric.ball x₀ R), u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball x₀ R, Δ u x + f (u x) = 0) :
    ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Set.Icc (-R) R) ∧
      ContDiffOn ℝ 2 φ (Set.Ioo (-R) R) ∧
      (∀ r, φ (-r) = φ r) ∧
      StrictAntiOn φ (Set.Icc 0 R) ∧
      deriv φ 0 = 0 ∧
      φ R = 0 ∧
      (∀ x ∈ Metric.closedBall x₀ R, u x = φ ‖x - x₀‖) ∧
      ∀ r ∈ Set.Ioo 0 R, deriv (deriv φ) r + ((n : ℝ) - 1) / r * deriv φ r + f (φ r) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let φ : ℝ → ℝ := fun r ↦ if |r| ≤ R then u (x₀ + r • e₀) else 0
  have hmem_closed : ∀ r ∈ Set.Icc (-R) R, x₀ + r • e₀ ∈ Metric.closedBall x₀ R := fun r hr ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      he₀, mul_one]
    exact abs_le.mpr hr
  have hmem_ball : ∀ r ∈ Set.Ioo (-R) R, x₀ + r • e₀ ∈ Metric.ball x₀ R := fun r hr ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      he₀, mul_one]
    exact abs_lt.mpr hr
  have hφ_cont : ContinuousOn φ (Set.Icc (-R) R) :=
    (hu_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hmem_closed).congr fun r hr ↦ by simp [φ, e₀, abs_le.mpr hr]
  have hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R) :=
    (hu_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
      hmem_ball).congr fun r hr ↦ by simp [φ, e₀, (abs_lt.mpr hr).le]
  have hφ_even : ∀ r, φ (-r) = φ r := fun r ↦ by
    by_cases hr : |r| ≤ R
    · simp only [φ, abs_neg, hr, ↓reduceIte]
      refine eq_of_norm_sub_eq_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde
        (hmem_closed (-r) (abs_le.mp (by simpa [abs_neg] using hr)))
        (hmem_closed r (abs_le.mp hr)) ?_
      simp [norm_smul, he₀]
    · simp [φ, hr]
  have hφ_anti : StrictAntiOn φ (Set.Icc 0 R) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hr₁' : r₁ ∈ Set.Icc (-R) R := ⟨by linarith [hr₁.1], hr₁.2⟩
    have hr₂' : r₂ ∈ Set.Icc (-R) R := ⟨by linarith [hr₂.1], hr₂.2⟩
    simp only [φ, abs_le.mpr hr₁', abs_le.mpr hr₂', ↓reduceIte]
    refine lt_of_norm_sub_lt_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde
      (hmem_closed r₁ hr₁') (hmem_closed r₂ hr₂') ?_
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hr₁.1,
      Real.norm_of_nonneg hr₂.1, he₀, mul_one, mul_one]
    exact hlt
  have hφ_deriv0 : deriv φ 0 = 0 := deriv_even_zero hR hφ_cd hφ_even
  have hφ_R : φ R = 0 := by
    have hR_mem : x₀ + R • e₀ ∈ frontier (Metric.ball x₀ R) := by
      rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hR.le, he₀, mul_one]
    simp only [φ, abs_of_nonneg hR.le, le_rfl, ↓reduceIte]
    exact hu_fr _ hR_mem
  have hu_eq : ∀ x ∈ Metric.closedBall x₀ R, u x = φ ‖x - x₀‖ := fun x hx ↦ by
    have hn_le : ‖x - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hn_mem : ‖x - x₀‖ ∈ Set.Icc (-R) R := ⟨by linarith [norm_nonneg (x - x₀)], hn_le⟩
    simp only [φ, abs_le.mpr hn_mem, ↓reduceIte]
    refine eq_of_norm_sub_eq_on_ball x₀ hR hf hu_cont hu_cd hu_pos hu_fr hu_pde hx
      (hmem_closed _ hn_mem) ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (norm_nonneg _), he₀, mul_one]
  refine ⟨φ, hφ_cont, hφ_cd, hφ_even, hφ_anti, hφ_deriv0, hφ_R, hu_eq, fun r hr ↦ ?_⟩
  have hre : r • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le, he₀, mul_one]
    exact hr.2
  have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (y + x₀)) =ᶠ[𝓝 (r • e₀)]
      fun y ↦ φ ‖y‖ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hre] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simpa [add_sub_cancel_right] using hu_eq (y + x₀) (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact hy.le)
  have hΔ_eq : Δ u (x₀ + r • e₀) = Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y‖) (r • e₀) := by
    rw [add_comm x₀ (r • e₀),
      ← congrFun (TauCeti.laplacian_comp_add_right u x₀) (r • e₀)]
    exact (laplacian_congr_nhds hev).eq_of_nhds
  have hre_ne : r • e₀ ≠ 0 := fun h0 ↦ by
    have hnorm0 := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, he₀, mul_one, norm_zero] at hnorm0
    exact hr.1.ne' hnorm0
  have hnorm_re : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, he₀, mul_one]
  have hΔ_rad := (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds
    (by rw [hnorm_re]; exact ⟨by linarith [hr.1], hr.2⟩))).laplacian_comp_norm hre_ne
  rw [hnorm_re, finrank_euclideanSpace_fin] at hΔ_rad
  have hux : u (x₀ + r • e₀) = φ r := by
    simp [φ, (abs_of_pos hr.1).le.trans hr.2.le]
  have hpde := hu_pde (x₀ + r • e₀) (hmem_ball r ⟨by linarith [hr.1], hr.2⟩)
  rw [hΔ_eq, hΔ_rad, hux] at hpde
  linarith [show ((n : ℝ) - 1) * deriv φ r / r = ((n : ℝ) - 1) / r * deriv φ r by ring]

end BallSymmetry

section RadialLifting

variable {n : ℕ}

/-- Continuity up to `closedBall x₀ R` of a radial lift `x ↦ φ ‖x - x₀‖`. -/
theorem continuousOn_comp_norm_sub_of_continuousOn (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-R) R)) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x - x₀‖) (Metric.closedBall x₀ R) :=
  hφ.comp (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact ⟨by linarith [norm_nonneg (x - x₀)], hx⟩

private lemma radial_fderiv_center_spec (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R)) (hφ_even : ∀ r, φ (-r) = φ r) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ ‖x - x₀‖
    let f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun y ↦ dslope (deriv φ) 0 ‖y - x₀‖ • innerSL ℝ (y - x₀)
    (∀ y ∈ Metric.ball x₀ R, HasFDerivAt u (f' y) y) ∧
      HasFDerivAt f' (deriv (deriv φ) 0 • (innerSL ℝ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x₀ ∧
      ContDiffAt ℝ 2 u x₀ := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ ‖x - x₀‖
  let q : ℝ → ℝ := dslope (deriv φ) 0
  let f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun y ↦ q ‖y - x₀‖ • innerSL ℝ (y - x₀)
  let A₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  have hφ0 : ContDiffAt ℝ 2 φ 0 := hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
  have hφ_deriv0 : deriv φ 0 = 0 := deriv_even_zero hR hφ_cd hφ_even
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) (Set.Ioo (-R) R) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hφ_cd).2.2
  have hφ''_contOn : ContinuousOn (deriv (deriv φ)) (Set.Ioo (-R) R) :=
    hφ'_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hφ''_cont0 : ContinuousAt (deriv (deriv φ)) 0 :=
    hφ''_contOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem)
  have hq0 : q 0 = deriv (deriv φ) 0 := dslope_same (deriv φ) 0
  have hq_ne : ∀ {r : ℝ}, r ≠ 0 → q r = deriv φ r / r := fun {r} hr ↦ by
    dsimp [q]
    rw [dslope_of_ne _ hr, slope_def_field, hφ_deriv0, sub_zero, sub_zero, div_eq_inv_mul]
  have hq_cont0 : ContinuousAt q 0 :=
    continuousAt_dslope_same.mpr
      ((hφ'_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt one_ne_zero)
  have hnorm_tend : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) x₀ :=
      (continuousAt_id.sub continuousAt_const).norm
    simpa using hc.tendsto
  have hu_fderiv : ∀ y ∈ Metric.ball x₀ R, HasFDerivAt u (f' y) y := fun y hy ↦ by
    rcases eq_or_ne y x₀ with hy_eq | hne
    · rw [hy_eq]
      have hf'_eq : f' x₀ = 0 := by simp [f']
      rw [hf'_eq, hasFDerivAt_iff_tendsto]
      have ht1 : Tendsto (fun r : ℝ ↦ ‖r - 0‖⁻¹ * ‖φ r - φ 0 - (r - 0) • (0 : ℝ)‖)
          (𝓝 0) (𝓝 0) :=
        hasDerivAt_iff_tendsto.mp (by
          simpa [hφ_deriv0] using (hφ0.differentiableAt (by norm_num)).hasDerivAt)
      exact (ht1.comp hnorm_tend).congr fun z ↦ by simp [u]
    · have hy_sub : y - x₀ ≠ 0 := sub_ne_zero.mpr hne
      have hnorm_mem : ‖y - x₀‖ ∈ Set.Ioo (-R) R := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact ⟨by linarith [norm_nonneg (y - x₀)], hy⟩
      have hφ_y : HasDerivAt φ (deriv φ ‖y - x₀‖) ‖y - x₀‖ :=
        ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hnorm_mem)).differentiableAt
          (by norm_num)).hasDerivAt
      have hnorm_y : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖)
          (‖y - x₀‖⁻¹ • innerSL ℝ (y - x₀)) y := by
        simpa [Function.comp_def] using (TauCeti.hasFDerivAt_norm_of_ne hy_sub).comp y
          ((hasFDerivAt_id y).sub_const x₀)
      have hcomp := hφ_y.comp_hasFDerivAt y hnorm_y
      exact hcomp.congr_fderiv (by
        dsimp only [f']
        rw [smul_smul, hq_ne (norm_ne_zero_iff.mpr hy_sub), div_eq_mul_inv])
  let f'' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun y ↦
    if y = x₀ then deriv (deriv φ) 0 • A₀
    else q ‖y - x₀‖ • A₀ +
      (((deriv (deriv φ) ‖y - x₀‖ - q ‖y - x₀‖) / ‖y - x₀‖ ^ 2) • innerSL ℝ (y - x₀)).smulRight
        (innerSL ℝ (y - x₀))
  have hf'_fderiv0 : HasFDerivAt f' (deriv (deriv φ) 0 • A₀) x₀ := by
    rw [hasFDerivAt_iff_tendsto]
    have hlim : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ |q ‖z - x₀‖ - deriv (deriv φ) 0|)
        (𝓝 x₀) (𝓝 0) := by
      have hsub := ((hq_cont0.tendsto.sub (tendsto_const_nhds (x := deriv (deriv φ) 0))).abs).comp
        hnorm_tend
      change Tendsto ((fun r : ℝ ↦ |q r - deriv (deriv φ) 0|) ∘
        fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) (𝓝 x₀) (𝓝 0)
      simpa [hq0] using hsub
    refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hlim
    by_cases hz : z = x₀
    · subst hz; simp [f']
    · have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have hsub : f' z - f' x₀ - (deriv (deriv φ) 0 • A₀) (z - x₀) =
          (q ‖z - x₀‖ - deriv (deriv φ) 0) • innerSL ℝ (z - x₀) := by
        simp only [f', sub_self, map_zero, smul_zero, sub_zero, smul_apply, A₀, sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, innerSL_apply_norm, mul_left_comm,
        inv_mul_cancel₀ hz_pos.ne', mul_one]
  have hq_deriv : ∀ {y : EuclideanSpace ℝ (Fin n)}, y ∈ Metric.ball x₀ R → y ≠ x₀ →
      HasDerivAt q ((deriv (deriv φ) ‖y - x₀‖ - q ‖y - x₀‖) / ‖y - x₀‖) ‖y - x₀‖ :=
    fun {y} hy hne ↦ by
      have hy_sub : y - x₀ ≠ 0 := sub_ne_zero.mpr hne
      have hr_ne : ‖y - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy_sub
      have hnorm_mem : ‖y - x₀‖ ∈ Set.Ioo (-R) R := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact ⟨by linarith [norm_nonneg (y - x₀)], hy⟩
      have hφ'_y : HasDerivAt (deriv φ) (deriv (deriv φ) ‖y - x₀‖) ‖y - x₀‖ :=
        ((hφ'_cd.contDiffAt (isOpen_Ioo.mem_nhds hnorm_mem)).differentiableAt
          one_ne_zero).hasDerivAt
      have hcongr : (fun t : ℝ ↦ deriv φ t / t) =ᶠ[𝓝 ‖y - x₀‖] q := by
        filter_upwards [eventually_ne_nhds hr_ne] with t ht; exact (hq_ne ht).symm
      refine ((HasDerivAt.fun_div hφ'_y (hasDerivAt_id ‖y - x₀‖) hr_ne).congr_of_eventuallyEq
        hcongr.symm).congr_deriv ?_
      rw [hq_ne hr_ne, id_eq]; field_simp [hr_ne]
  have hf'_fderiv : ∀ y ∈ Metric.ball x₀ R, HasFDerivAt f' (f'' y) y := fun y hy ↦ by
    rcases eq_or_ne y x₀ with rfl | hne
    · simpa [f''] using hf'_fderiv0
    · simp only [f'', hne, ↓reduceIte]
      have hy_sub : y - x₀ ≠ 0 := sub_ne_zero.mpr hne
      have hr_ne : ‖y - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy_sub
      have hq_deriv_r := hq_deriv hy hne
      have hnorm_y : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖)
          (‖y - x₀‖⁻¹ • innerSL ℝ (y - x₀)) y := by
        simpa [Function.comp_def] using (TauCeti.hasFDerivAt_norm_of_ne hy_sub).comp y
          ((hasFDerivAt_id y).sub_const x₀)
      have hq_comp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ q ‖z - x₀‖)
          (((deriv (deriv φ) ‖y - x₀‖ - q ‖y - x₀‖) / ‖y - x₀‖ ^ 2) • innerSL ℝ (y - x₀)) y :=
        (hq_deriv_r.comp_hasFDerivAt y hnorm_y).congr_fderiv (by
          rw [smul_smul]; congr 1; field_simp [hr_ne])
      have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (z - x₀)) A₀ y := by
        simpa [A₀, Function.comp_def] using
          ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).comp y
            ((hasFDerivAt_id y).sub_const x₀)
      exact hq_comp.smul hlin
  have hf''_cont0 : ContinuousAt f'' x₀ := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have h1 : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦
        |q ‖z - x₀‖ - deriv (deriv φ) 0| * ‖A₀‖) (𝓝 x₀) (𝓝 0) := by
      have ht := ((hq_cont0.tendsto.sub (tendsto_const_nhds (x := deriv (deriv φ) 0))).abs.mul_const
        ‖A₀‖).comp hnorm_tend
      change Tendsto ((fun r : ℝ ↦ |q r - deriv (deriv φ) 0| * ‖A₀‖) ∘
        fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) (𝓝 x₀) (𝓝 0)
      simpa [hq0] using ht
    have h2 : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦
        |deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖|) (𝓝 x₀) (𝓝 0) := by
      have ht := ((hφ''_cont0.tendsto.sub hq_cont0.tendsto).abs).comp hnorm_tend
      change Tendsto ((fun r : ℝ ↦ |deriv (deriv φ) r - q r|) ∘
        fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) (𝓝 x₀) (𝓝 0)
      simpa [hq0] using ht
    filter_upwards [(h1.add h2).eventually (Iio_mem_nhds (by simpa using hε))] with z hz
    rw [dist_eq_norm]
    by_cases hzx : z = x₀
    · simpa [hzx] using hε
    · have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
      have hdiff : f'' z - f'' x₀ =
          (q ‖z - x₀‖ - deriv (deriv φ) 0) • A₀ +
          (((deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) / ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)).smulRight
            (innerSL ℝ (z - x₀)) := by
        simp only [f'', hzx, ↓reduceIte, sub_smul]; abel
      have hbd2 : ‖(((deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) / ‖z - x₀‖ ^ 2) •
            innerSL ℝ (z - x₀)).smulRight (innerSL ℝ (z - x₀))‖ =
          |deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖| := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
          innerSL_apply_norm, abs_div, abs_pow, sq_abs]
        field_simp [hz_pos.ne']
      calc ‖f'' z - f'' x₀‖
          ≤ ‖(q ‖z - x₀‖ - deriv (deriv φ) 0) • A₀‖ +
            ‖(((deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) / ‖z - x₀‖ ^ 2) •
              innerSL ℝ (z - x₀)).smulRight (innerSL ℝ (z - x₀))‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ = |q ‖z - x₀‖ - deriv (deriv φ) 0| * ‖A₀‖ + |deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖| := by
            rw [norm_smul, Real.norm_eq_abs, hbd2]
        _ < ε := by simpa using hz
  have hf''_contOn : ContinuousOn f'' (Metric.ball x₀ R) := by
    intro y hy
    rcases eq_or_ne y x₀ with rfl | hne
    · exact hf''_cont0.continuousWithinAt
    · have hnorm_c : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖) y :=
        (continuousAt_id.sub continuousAt_const).norm
      have hnorm_mem : ‖y - x₀‖ ∈ Set.Ioo (-R) R := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact ⟨by linarith [norm_nonneg (y - x₀)], hy⟩
      have hq_cy : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ q ‖z - x₀‖) y :=
        ContinuousAt.comp (g := q) (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖)
          (hq_deriv hy hne).continuousAt hnorm_c
      have hφ''_cy : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ deriv (deriv φ) ‖z - x₀‖)
          y :=
        ContinuousAt.comp (g := deriv (deriv φ))
          (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖)
          (hφ''_contOn.continuousAt (isOpen_Ioo.mem_nhds hnorm_mem)) hnorm_c
      have hinv_cy : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖ ^ 2) y :=
        hnorm_c.pow 2
      have hr2_ne : ‖y - x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have hc_cy : ContinuousAt
          (fun z : EuclideanSpace ℝ (Fin n) ↦ (deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) /
            ‖z - x₀‖ ^ 2) y :=
        (hφ''_cy.sub hq_cy).div hinv_cy hr2_ne
      have hlin_cy : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (z - x₀)) y :=
        ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          (continuous_id.sub continuous_const)).continuousAt
      have hsmul_cy : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦
          (((deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) / ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)).smulRight
            (innerSL ℝ (z - x₀))) y :=
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂.continuousAt.comp₂
          (hc_cy.smul hlin_cy) hlin_cy
      have htot_cy : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦
          q ‖z - x₀‖ • A₀ +
          (((deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) / ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)).smulRight
            (innerSL ℝ (z - x₀))) y :=
        (hq_cy.smul continuousAt_const).add hsmul_cy
      have hev : (fun z : EuclideanSpace ℝ (Fin n) ↦
          q ‖z - x₀‖ • A₀ +
          (((deriv (deriv φ) ‖z - x₀‖ - q ‖z - x₀‖) / ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)).smulRight
            (innerSL ℝ (z - x₀))) =ᶠ[𝓝 y] f'' := by
        filter_upwards [eventually_ne_nhds hne] with z hz
        simp [f'', hz]
      exact (htot_cy.congr hev).continuousWithinAt
  have hf'_cd1 : ContDiffAt ℝ 1 f' x₀ :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨f'', ⟨Metric.ball x₀ R, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR), hf'_fderiv⟩,
        contDiffAt_zero.mpr
          ⟨Metric.ball x₀ R, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR), hf''_contOn⟩⟩
  exact ⟨hu_fderiv, hf'_fderiv0, contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨f', ⟨Metric.ball x₀ R, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR), hu_fderiv⟩,
      hf'_cd1⟩⟩

/-- **Smoothness across the origin for even radial profiles.** If `φ` is `C²` on `(-R, R)` and
even on `ℝ`, then `x ↦ φ ‖x - x₀‖` is `C²` on all of `Metric.ball x₀ R` (including at `x₀`). -/
theorem contDiffOn_two_comp_norm_sub_of_even (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R))
    (hφ_even : ∀ r, φ (-r) = φ r) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x - x₀‖) (Metric.ball x₀ R) := by
  have h0 := (radial_fderiv_center_spec x₀ hR hφ_cd hφ_even).2.2
  refine (Metric.isOpen_ball.contDiffOn_iff).mpr fun y hy ↦ ?_
  rcases eq_or_ne y x₀ with rfl | hne
  · exact h0
  · have hnorm_mem : ‖y - x₀‖ ∈ Set.Ioo (-R) R := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact ⟨by linarith [norm_nonneg (y - x₀)], hy⟩
    exact (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hnorm_mem)).comp y
      ((contDiffAt_norm ℝ (sub_ne_zero.mpr hne)).comp y (contDiffAt_id.sub contDiffAt_const))

/-- Laplacian at the center `x₀` of an even `C²` radial lift `x ↦ φ ‖x - x₀‖`. -/
theorem laplacian_comp_norm_sub_center (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R)) (hφ_even : ∀ r, φ (-r) = φ r) :
    Δ (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x - x₀‖) x₀ = (n : ℝ) * deriv (deriv φ) 0 := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ ‖x - x₀‖
  obtain ⟨hu_fderiv, hf'_at0, _⟩ := radial_fderiv_center_spec x₀ hR hφ_cd hφ_even
  have hf'_eq : fderiv ℝ u =ᶠ[𝓝 x₀]
      fun y ↦ dslope (deriv φ) 0 ‖y - x₀‖ • innerSL ℝ (y - x₀) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hu_fderiv y hy).fderiv
  have hsnd : fderiv ℝ (fderiv ℝ u) x₀ =
      deriv (deriv φ) 0 • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    rw [hf'_eq.fderiv_eq, hf'_at0.fderiv]
  rw [TauCeti.laplacian_eq_traceL, hsnd, map_smul, TauCeti.traceL_apply]
  have hterm : ∀ i, (innerSL ℝ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i) = (1 : ℝ) := fun i ↦ by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq,
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).orthonormal.norm_eq_one i, one_pow]
  have hsum : ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i) = (n : ℝ) := by
    simp [hterm]
  rw [hsum, smul_eq_mul, mul_comm]

/-- Laplacian away from the center `x₀` of a radial lift `x ↦ φ ‖x - x₀‖`. -/
theorem laplacian_comp_norm_sub_ne (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ R) (hne : x ≠ x₀) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y - x₀‖) x =
      deriv (deriv φ) ‖x - x₀‖ + ((n : ℝ) - 1) / ‖x - x₀‖ * deriv φ ‖x - x₀‖ := by
  have hx_sub : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_mem : ‖x - x₀‖ ∈ Set.Ioo (-R) R := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact ⟨by linarith [norm_nonneg (x - x₀)], hx⟩
  have htrans : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y - x₀‖) x =
      Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y‖) (x - x₀) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y - x₀‖) =
        fun y ↦ (fun z ↦ φ ‖z‖) (y + -x₀) by ext y; simp [sub_eq_add_neg],
      congrFun (TauCeti.laplacian_comp_add_right
        (fun z : EuclideanSpace ℝ (Fin n) ↦ φ ‖z‖) (-x₀)) x]
    simp [sub_eq_add_neg]
  rw [htrans, (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hnorm_mem)).laplacian_comp_norm hx_sub,
    finrank_euclideanSpace_fin]
  ring

/-- **Converse radial-to-PDE lifting on Euclidean balls.** An even profile `φ ∈ C([-R, R]) ∩
C²((-R, R))` solving the radial ODE on `(0, R)` with `φ R = 0` lifts to a `C²(ball x₀ R) ∩
C(closedBall x₀ R)` Dirichlet solution `u(x) := φ ‖x - x₀‖` of `Δ u + f(u) = 0` provided `f` is
continuous at `φ 0`. -/
theorem pde_of_radialProfile_on_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc (-R) R))
    (hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo (-R) R)) (hφ_even : ∀ r, φ (-r) = φ r)
    (hφ_R : φ R = 0) {f : ℝ → ℝ} (hf_cont : ContinuousAt f (φ 0))
    (hode : ∀ r ∈ Set.Ioo 0 R,
      deriv (deriv φ) r + ((n : ℝ) - 1) / r * deriv φ r + f (φ r) = 0) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ ‖x - x₀‖
    ContinuousOn u (Metric.closedBall x₀ R) ∧
      ContDiffOn ℝ 2 u (Metric.ball x₀ R) ∧
      (∀ x ∈ Metric.ball x₀ R, Δ u x + f (u x) = 0) ∧
      (∀ x ∈ frontier (Metric.ball x₀ R), u x = 0) := by
  intro u
  refine ⟨continuousOn_comp_norm_sub_of_continuousOn x₀ hR hφ_cont,
    contDiffOn_two_comp_norm_sub_of_even x₀ hR hφ_cd hφ_even, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases eq_or_ne x x₀ with hx_eq | hne
    · have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
      have hφ0 : ContDiffAt ℝ 2 φ 0 := hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
      have hφ_deriv0 : deriv φ 0 = 0 := deriv_even_zero hR hφ_cd hφ_even
      have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) (Set.Ioo (-R) R) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hφ_cd).2.2
      have hφ''_cont0 : ContinuousAt (deriv (deriv φ)) 0 :=
        (hφ'_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
          (isOpen_Ioo.mem_nhds h0_mem)
      have hslope_tend : Tendsto (fun r : ℝ ↦ deriv φ r / r) (𝓝[>] (0 : ℝ))
          (𝓝 (deriv (deriv φ) 0)) := by
        have hd : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
          ((hφ'_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt one_ne_zero).hasDerivAt
        refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono 0 fun y (hy : y ∈ Set.Ioi 0) ↦ hy.ne')).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r _
        rw [slope_def_field, hφ_deriv0, sub_zero, sub_zero, div_eq_inv_mul]
      have hlhs_tend : Tendsto
          (fun r : ℝ ↦ deriv (deriv φ) r + ((n : ℝ) - 1) * (deriv φ r / r) + f (φ r))
          (𝓝[>] (0 : ℝ))
          (𝓝 (deriv (deriv φ) 0 + ((n : ℝ) - 1) * deriv (deriv φ) 0 + f (φ 0))) :=
        ((hφ''_cont0.tendsto.mono_left nhdsWithin_le_nhds).add
          (tendsto_const_nhds.mul hslope_tend)).add
          ((hf_cont.comp hφ0.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      have hlhs_zero : Tendsto
          (fun r : ℝ ↦ deriv (deriv φ) r + ((n : ℝ) - 1) * (deriv φ r / r) + f (φ r))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hR] with r hr
          rw [show ((n : ℝ) - 1) * (deriv φ r / r) = ((n : ℝ) - 1) / r * deriv φ r by ring]
          exact (hode r hr).symm)
      have hval := tendsto_nhds_unique hlhs_tend hlhs_zero
      rw [hx_eq, laplacian_comp_norm_sub_center x₀ hR hφ_cd hφ_even]
      dsimp [u]; rw [sub_self, norm_zero]; linarith
    · rw [laplacian_comp_norm_sub_ne x₀ hR hφ_cd hx hne]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact hode ‖x - x₀‖ ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne), hx⟩
  · rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm] at hx
    simp [u, hx, hφ_R]

end RadialLifting

end MovingPlaneSymmetry

end
