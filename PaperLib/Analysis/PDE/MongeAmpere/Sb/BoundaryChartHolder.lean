/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryChartData

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Single-Chart Boundary Hölder Estimate for Monge–Ampère Hessians

Combining Krylov's flat-boundary `C^{1,γ₁}` theorem
(`BoundaryHarnack.exists_krylov_boundary_c1gamma`), interior Evans–Krylov
(`EvansKrylovInterior.exists_evansKrylov_interior_holder`), the algebraic Schur-complement
perturbation bound (`SchurAlgebra.abs_sub_schur_zero_zero_le`), and the chart calculus and
closure-extension package in `BoundaryChartData`, we prove the single-chart ambient boundary
`C^{0,γ_*}` estimate for the Hessian `D2u` of classical convex `C⁴` Monge–Ampère solutions:

1. `chart_boundary_M_holder`: flat-boundary quotient oscillation and `C^{0,γ₁}` Hölder continuity
   of all entries of `extChartHessian D2u c.Φ` on `ball 0 (r / 2) ∩ {z 0 = 0}`.
2. `chart_radial_M_holder`: normal/radial `C^{0,γ_*}` Hölder bound
   `|extChartHessian D2u c.Φ (z + d • e₀) p q - extChartHessian D2u c.Φ z p q| ≤ C * (d / r) ^ γ_*`
   via balanced difference quotients along `e₀` and `e_q` (`q ≠ 0`), 1D MVT, interior
   Evans–Krylov, symmetry, and Schur complement.
3. `exists_chart_ambient_boundary_holder`: ambient single-chart boundary estimate
   `‖D2u x - D2u x_b‖ ≤ C_amb * (dist x x_b) ^ γ_*` for all `x ∈ ball x₀ (2 * ρ) ∩ closure Ω`
   and `x_b ∈ ball x₀ (2 * ρ) ∩ frontier Ω`, working uniformly for all `m : ℕ` (`n = m + 1 ≥ 1`).
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_isSymm)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

section AuxiliaryHelpers

private lemma rpow_le_rpow_of_le_one {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : t ^ b ≤ t ^ a := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [Real.zero_rpow (lt_of_lt_of_le ha hab).ne', Real.zero_rpow ha.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hab

private lemma le_rpow_of_le_one {t γ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : t ≤ t ^ γ := by
  simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one ht0 ht1 hγ0 hγ1

private lemma log_g_fderiv_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} {c_g K_g : ℝ}
    (hc_g : 0 < c_g) (_hKg : 0 ≤ K_g) (hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x)
    (hg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g)
    (hg2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) :
    (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g / c_g) ∧
    (∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      -(K_g / c_g + (K_g / c_g) ^ 2) * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v) := by
  have hlog1 : ∀ x ∈ Ω,
      fderiv ℝ (fun y ↦ Real.log (g y)) x = (g x)⁻¹ • fderiv ℝ g x := fun x hx ↦ by
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hgp : g x ≠ 0 := (lt_of_lt_of_le hc_g (hg_low x hx)).ne'
    exact ((Real.hasDerivAt_log hgp).comp_hasFDerivAt x hgd).fderiv
  have hg1_norm : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g := fun x hx ↦ by
    rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hg1 x hx
  refine ⟨fun x hx ↦ ?_, fun x hx v ↦ ?_⟩
  · have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_low x hx)
    rw [hlog1 x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgp)]
    calc (g x)⁻¹ * ‖fderiv ℝ g x‖ ≤ c_g⁻¹ * K_g :=
          mul_le_mul (inv_anti₀ hc_g (hg_low x hx)) (hg1_norm x hx) (norm_nonneg _)
            (inv_nonneg.2 hc_g.le)
      _ = K_g / c_g := by ring
  · have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_low x hx)
    have hev : fderiv ℝ (fun y ↦ Real.log (g y)) =ᶠ[𝓝 x] fun y ↦ (g y)⁻¹ • fderiv ℝ g y := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy; exact hlog1 y hy
    rw [hev.fderiv_eq (𝕜 := ℝ)]
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hinv_d : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
      have h := (hasDerivAt_inv hgp.ne').comp_hasFDerivAt x hgd
      refine h.congr_fderiv ?_
      ext w; simp [smul_apply, smul_eq_mul]
    have hdg_d := (((hg_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
      (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hsmul := hinv_d.smul hdg_d
    have hfun_eq : (fun y ↦ (g y)⁻¹ • fderiv ℝ g y) = (fun y ↦ (g y)⁻¹) • fderiv ℝ g := rfl
    rw [hfun_eq, hsmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    have h1 : |fderiv ℝ (fderiv ℝ g) x v v| ≤ K_g * ‖v‖ ^ 2 := by
      have hnorm : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ K_g := by
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hg2 x hx
      calc |fderiv ℝ (fderiv ℝ g) x v v|
          ≤ ‖fderiv ℝ (fderiv ℝ g) x v‖ * ‖v‖ :=
            by simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ g) x v).le_opNorm v
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) x).le_opNorm v) (norm_nonneg _)
        _ ≤ (K_g * ‖v‖) * ‖v‖ := by gcongr
        _ = K_g * ‖v‖ ^ 2 := by ring
    have h2 : |fderiv ℝ g x v| ≤ K_g * ‖v‖ :=
      calc |fderiv ℝ g x v| ≤ ‖fderiv ℝ g x‖ * ‖v‖ :=
            by simpa only [Real.norm_eq_abs] using (fderiv ℝ g x).le_opNorm v
        _ ≤ K_g * ‖v‖ := mul_le_mul_of_nonneg_right (hg1_norm x hx) (norm_nonneg _)
    have ht1 : -(K_g / c_g) * ‖v‖ ^ 2 ≤ (g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v := by
      have hab : |(g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v| ≤ (K_g / c_g) * ‖v‖ ^ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hgp)]
        calc (g x)⁻¹ * |fderiv ℝ (fderiv ℝ g) x v v|
            ≤ c_g⁻¹ * (K_g * ‖v‖ ^ 2) :=
                mul_le_mul (inv_anti₀ hc_g (hg_low x hx)) h1 (abs_nonneg _)
                  (inv_nonneg.2 hc_g.le)
          _ = (K_g / c_g) * ‖v‖ ^ 2 := by ring
      linarith only [(abs_le.1 hab).1]
    have ht2 : -((K_g / c_g) ^ 2) * ‖v‖ ^ 2 ≤
        -((g x ^ 2)⁻¹ * (fderiv ℝ g x v) * (fderiv ℝ g x v)) := by
      have hsq : (fderiv ℝ g x v) ^ 2 ≤ (K_g * ‖v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hgx_sq : c_g ^ 2 ≤ g x ^ 2 := pow_le_pow_left₀ hc_g.le (hg_low x hx) 2
      have hbound : (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2 ≤ (K_g / c_g) ^ 2 * ‖v‖ ^ 2 :=
        calc (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2
            ≤ (c_g ^ 2)⁻¹ * (K_g * ‖v‖) ^ 2 :=
                mul_le_mul (inv_anti₀ (pow_pos hc_g 2) hgx_sq) hsq (sq_nonneg _) (by positivity)
          _ = (K_g / c_g) ^ 2 * ‖v‖ ^ 2 := by ring
      have hsqeq : (fderiv ℝ g x v) * (fderiv ℝ g x v) = (fderiv ℝ g x v) ^ 2 := by ring
      linarith only [hbound, hsqeq]
    have hlin : -(K_g / c_g + (K_g / c_g) ^ 2) * ‖v‖ ^ 2 =
        -(K_g / c_g) * ‖v‖ ^ 2 + -((K_g / c_g) ^ 2) * ‖v‖ ^ 2 := by ring
    linarith only [ht1, ht2, hlin]

private lemma proj_zero_dist_le {m : ℕ}
    (y z_b : EuclideanSpace ℝ (Fin (m + 1))) (hzb : z_b 0 = 0) :
    let z_y : EuclideanSpace ℝ (Fin (m + 1)) := y - y 0 • EuclideanSpace.single 0 1
    z_y 0 = 0 ∧ dist z_y z_b ≤ dist y z_b ∧ |y 0| ≤ dist y z_b := by
  intro z_y
  have hzy0 : z_y 0 = 0 := by simp [z_y]
  have hdist_sq : ‖z_y - z_b‖ ^ 2 ≤ ‖y - z_b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      simp only [PiLp.sub_apply, hzy0, hzb, sub_zero, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have h1 : (z_y - z_b) i = (y - z_b) i := by
        simp [z_y, hi]
      rw [h1]
  have hdist : dist z_y z_b ≤ dist y z_b := by
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_sq_le_sq hdist_sq (norm_nonneg _)
  have hy0 : |y 0| ≤ dist y z_b := by
    rw [dist_eq_norm]
    have h := PiLp.norm_apply_le (y - z_b) 0
    simpa [hzb, Real.norm_eq_abs] using h
  exact ⟨hzy0, hdist, hy0⟩

private lemma closedBall_chart_subset_domain {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r δ_V d : ℝ} (hr_lt : r < c.R)
    (hV_sub : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      closedBall (c.Φ w) δ_V ⊆ c.V)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ ball 0 (r / 4)) (hz0 : z 0 = 0)
    (hd_pos : 0 < d) (hd_r : d < r / 8) (hd_V : d < δ_V * c.L') :
    let y : EuclideanSpace ℝ (Fin (m + 1)) := z + d • EuclideanSpace.single 0 1
    closedBall (c.Φ y) (d / (2 * c.L')) ⊆ Ω := by
  intro y x hx
  have h1L' : 1 ≤ c.L' := c.one_le_L_and_L'.2
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one h1L'
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
    simp [PiLp.norm_single]
  have hy_norm : ‖y‖ < 3 * r / 8 := by
    have hz_n : ‖z‖ < r / 4 := by simpa [mem_ball, dist_zero_right] using hz
    calc ‖z + d • EuclideanSpace.single 0 1‖ ≤ ‖z‖ + ‖d • EuclideanSpace.single 0 (1 : ℝ)‖ :=
          norm_add_le _ _
      _ = ‖z‖ + d := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, he0, mul_one]
      _ < r / 4 + r / 8 := add_lt_add hz_n hd_r
      _ = 3 * r / 8 := by ring
  have hr_pos : 0 < r := by linarith only [hd_pos, hd_r]
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) := by
    rw [mem_closedBall, dist_zero_right]; linarith only [hy_norm, hr_pos]
  have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := by
    rw [mem_ball, dist_zero_right]; linarith only [hy_norm, hr_lt, hr_pos]
  have hRy_lt : d / (2 * c.L') ≤ δ_V := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hd_V, hd_pos, hL'_pos]
  have hball_V : closedBall (c.Φ y) (d / (2 * c.L')) ⊆ c.V :=
    (closedBall_subset_closedBall hRy_lt).trans (hV_sub y hy_cb)
  have hlip : LipschitzOnWith c.L'.toNNReal c.Ψ (closedBall (c.Φ y) (d / (2 * c.L'))) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun w hw ↦ (c.contDiffOn_Ψ.contDiffAt (c.isOpen_V.mem_nhds (hball_V hw))).differentiableAt
        (by norm_num))
      (fun w hw ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (c.norm_fderiv_Ψ_le w (hball_V hw)).trans (Real.le_coe_toNNReal c.L'))
      (convex_closedBall _ _)
  have hdist : dist (c.Ψ x) y ≤ d / 2 := by
    have hself : c.Φ y ∈ closedBall (c.Φ y) (d / (2 * c.L')) :=
      mem_closedBall_self (by positivity)
    have h1 := hlip.dist_le_mul x hx (c.Φ y) hself
    rw [Real.coe_toNNReal c.L' hL'_pos.le, c.leftInvOn hy_R] at h1
    calc dist (c.Ψ x) y ≤ c.L' * dist x (c.Φ y) := h1
      _ ≤ c.L' * (d / (2 * c.L')) := mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) hL'_pos.le
      _ = d / 2 := by field_simp [hL'_pos.ne']
  have hΨx_R : c.Ψ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := by
    rw [mem_ball, dist_zero_right]
    calc ‖c.Ψ x‖ = ‖(c.Ψ x - y) + y‖ := by congr 1; abel
      _ ≤ ‖c.Ψ x - y‖ + ‖y‖ := norm_add_le _ _
      _ = dist (c.Ψ x) y + ‖y‖ := by rw [dist_eq_norm]
      _ < d / 2 + 3 * r / 8 := add_lt_add_of_le_of_lt hdist hy_norm
      _ < r / 16 + 3 * r / 8 := by linarith only [hd_r]
      _ < c.R := by linarith only [hr_pos, hr_lt]
  have hy0 : y 0 = d := by simp [y, hz0]
  have hcoord : 0 < (c.Ψ x) 0 := by
    have h := PiLp.norm_apply_le (c.Ψ x - y) 0
    have hab : |(c.Ψ x) 0 - y 0| ≤ d / 2 := by
      calc |(c.Ψ x) 0 - y 0| = ‖(c.Ψ x - y) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖c.Ψ x - y‖ := h
        _ = dist (c.Ψ x) y := (dist_eq_norm _ _).symm
        _ ≤ d / 2 := hdist
    linarith only [(abs_le.1 hab).1, hy0, hd_pos]
  have hΦΨ : c.Φ (c.Ψ x) = x := c.rightInvOn (hball_V hx)
  rw [← hΦΨ]
  exact (c.mem_Ω_iff (c.Ψ x) hΨx_R).2 hcoord

private lemma lipschitz_D2_of_iterated3 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_cd : ContDiffOn ℝ 4 φ Ω) (hφ_bdd : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    {D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hD2φ_c : ContinuousOn D2φ (closure Ω))
    (hD2φ_eq : ∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D2φ x - D2φ y‖ ≤ Mφ * dist x y :=
  fun x hx y hy ↦ lipschitz_on_closure_of_fderiv_le hΩ_open hΩ_conv hMφ hD2φ_c
    ((hφ_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)).fderiv_of_isOpen (m := 2) hΩ_open
      (by norm_num) |>.of_le (by norm_num))
    hD2φ_eq (fun z hz ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ hMφ fun a ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMφ (norm_nonneg a)) fun b ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hMφ (norm_nonneg a)) (norm_nonneg b)) fun d ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 := abs_fderiv3_le_iteratedFDeriv_three hΩ_open (hφ_cd.of_le (by norm_num)) hz a b d
      have h3' := hφ_bdd 3 (by norm_num) z hz
      calc |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z a b d|
          ≤ ‖iteratedFDeriv ℝ 3 φ z‖ * ‖a‖ * ‖b‖ * ‖d‖ := h1
        _ ≤ Mφ * ‖a‖ * ‖b‖ * ‖d‖ := by
            have hnn : 0 ≤ ‖a‖ * ‖b‖ * ‖d‖ := by positivity
            have hmul := mul_le_mul_of_nonneg_right h3' hnn
            linarith only [hmul]) hx hy

end AuxiliaryHelpers

section SingleChartHolder

/-- **Section 1 (Flat-boundary `C^{0,γ₁}` estimate for the extended chart Hessian)**:
Given a `C⁵` boundary chart `c` and uniform ellipticity/data bounds `(c_g, C_g, K_g, M₂, Mφ,
lam_H, Lam_H)`, there exist universal `γ₁ ∈ (0, 1)` and constants `C_q, C_bd > 0` (independent of
the solution `(u, φ, g)`) such that on `ball 0 (r / 2) ∩ {z 0 = 0}`:
1. For every `p ≠ 0`, `chartWp p` obeys the Krylov boundary quotient estimate with limit trace
   `chartDwp p z e₀`.
2. Every `p ≠ 0` satisfies the boundary Hölder bound on `chartDwp p z e₀`.
3. Every entry `(p, q)` of `extChartHessian D2u c.Φ` is `C^{0,γ₁}` on `ball 0 (r / 2) ∩ {z 0 = 0}`
   with constant `C_bd`. -/
theorem chart_boundary_M_holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r R_h C2Φ C3Φ c_g C_g K_g M₂ Mφ lam_H Lam_H : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < R_h) (hRh_lt : R_h < c.R)
    (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ)
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g)
    (hM₂ : 0 ≤ M₂) (hMφ : 0 ≤ Mφ)
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ) :
    ∃ γ₁ C_q C_bd : ℝ, 0 < γ₁ ∧ γ₁ < 1 ∧ 0 < C_q ∧ 0 < C_bd ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        (∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂) → (∀ x ∈ closure Ω, ‖D2u x‖ ≤ M₂) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        ContinuousOn D1φ (closure Ω) → (∀ x ∈ Ω, D1φ x = fderiv ℝ φ x) →
        ContinuousOn D2φ (closure Ω) → (∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x) →
        (∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ) → (∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ) →
        ContDiffOn ℝ 1 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        EqOn u φ (frontier Ω) →
        (∀ p : Fin (m + 1), p ≠ 0 →
          (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z 0 = 0 →
            ∀ y ∈ halfBall z 0 (r / 2),
              |chartWp D1u D1φ c.Φ p y / y 0 -
                chartDwp D1u D1φ D2u D2φ c.Φ p z (EuclideanSpace.single 0 1)| ≤
                C_q * (dist y z / r) ^ γ₁) ∧
          (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₁ 0 = 0 →
            ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₂ 0 = 0 →
              |chartDwp D1u D1φ D2u D2φ c.Φ p z₁ (EuclideanSpace.single 0 1) -
                chartDwp D1u D1φ D2u D2φ c.Φ p z₂ (EuclideanSpace.single 0 1)| ≤
                C_q * (dist z₁ z₂ / r) ^ γ₁)) ∧
        (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₁ 0 = 0 →
          ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₂ 0 = 0 →
            ∀ p q : Fin (m + 1),
              |extChartHessian D2u c.Φ z₁ p q - extChartHessian D2u c.Φ z₂ p q| ≤
                C_bd * (dist z₁ z₂ / r) ^ γ₁) := by
  obtain ⟨h1L, h1L'⟩ := c.one_le_L_and_L'
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one h1L
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one h1L'
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  let lam_M : ℝ := lam_H / c.L' ^ 2
  let Lam_M : ℝ := Lam_H * c.L ^ 2
  have hlamM_pos : 0 < lam_M := by dsimp [lam_M]; positivity
  have hLamM_pos : 0 < Lam_M := by dsimp [Lam_M]; positivity
  have hlamM_le : lam_M ≤ Lam_M := by
    have h1 : lam_H / c.L' ^ 2 ≤ lam_H := div_le_self hlam.le (one_le_pow₀ h1L')
    have h2 : lam_H ≤ Lam_H * c.L ^ 2 := by
      calc lam_H ≤ Lam_H := hLam
        _ = Lam_H * 1 := (mul_one _).symm
        _ ≤ Lam_H * c.L ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1L) hLam_pos.le
    exact h1.trans h2
  have hinv_pos : 0 < Lam_M⁻¹ := inv_pos.2 hLamM_pos
  have hinv_le : Lam_M⁻¹ ≤ lam_M⁻¹ := inv_anti₀ hlamM_pos hlamM_le
  obtain ⟨γ₁, C_H, hγ₁_pos, hγ₁_lt1, hCH_pos, hkry⟩ :=
    exists_krylov_boundary_c1gamma (m := m) hinv_pos hinv_le
  let C₀ : ℝ := (M₂ + Mφ) * (c.L ^ 2 + C2Φ)
  let Mφ3 : ℝ := Mφ * (c.L ^ 3 + 3 * c.L * C2Φ + C3Φ)
  let K_pde : ℝ := max 0 (tangentialPdeRhsBound m lam_H c.L c.L' c.c₀ c_g K_g M₂ M₂ C2Φ C3Φ Mφ3)
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hMφ3_nn : 0 ≤ Mφ3 := by dsimp [Mφ3]; positivity
  have hKpde_nn : 0 ≤ K_pde := le_max_left _ _
  let A : ℝ := C₀ + K_pde * r
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  let C_q : ℝ := max 1 (C_H * A)
  have hCq_pos : 0 < C_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L_rem : ℝ := chartRemLipConst c.L C2Φ C3Φ M₂ Mφ
  have hLrem_nn : 0 ≤ L_rem := chartRemLipConst_nonneg hL_pos.le hC2Φ hC3Φ hM₂ hMφ
  let L_det : ℝ := chartDetLipConst m c.L C2Φ C_g K_g
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  have hLdet_nn : 0 ≤ L_det := chartDetLipConst_nonneg hL_pos.le hC2Φ hCg_pos.le hKg
  let B_M : ℝ := max 1 Lam_M
  let c_det : ℝ := lam_M ^ m
  have hBM_ge1 : 1 ≤ B_M := le_max_left _ _
  have hcdet_pos : 0 < c_det := pow_pos hlamM_pos m
  let S_c : ℝ := schurPerturbConst m B_M c_det
  have hSc_pos : 0 < S_c := schurPerturbConst_pos hBM_ge1 hcdet_pos
  let C_off : ℝ := C_q + L_rem * r
  let C_bd : ℝ := max C_off (S_c * (L_det * r + C_off))
  have hCoff_pos : 0 < C_off := by dsimp [C_off]; linarith [mul_nonneg hLrem_nn hr_pos.le]
  have hCbd_pos : 0 < C_bd := lt_of_lt_of_le hCoff_pos (le_max_left _ _)
  refine ⟨γ₁, C_q, C_bd, hγ₁_pos, hγ₁_lt1, hCq_pos, hCbd_pos, ?_⟩
  intro u φ g D1u D1φ D2u D2φ hu_cont hu_cd hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_b hD2u_b
    hφ_cont hφ_cd hφ_bdd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b hg_cd hg_bnd hg1 hdet
    hH_ell hbdry
  have hr_cR : r < c.R := hr_lt.trans hRh_lt
  have hg1_fderiv : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g := fun x hx ↦ by
    rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hg1 x hx
  have hu1_fderiv : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M₂ := fun x hx ↦ by
    rw [← hD1u_eq x hx]; exact hD1u_b x (subset_closure hx)
  have hu2_fderiv : ∀ x ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ := fun x hx ↦ by
    rw [← hD2u_eq x hx]; exact hD2u_b x (subset_closure hx)
  have hD1u_l : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D1u x - D1u y‖ ≤ M₂ * dist x y :=
    fun x hx y hy ↦ lipschitz_on_closure_of_fderiv_le hΩ_open hΩ_conv hM₂ hD1u_c
      (hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num) |>.of_le (by norm_num))
      hD1u_eq hu2_fderiv hx hy
  have hD1φ_l : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D1φ x - D1φ y‖ ≤ Mφ * dist x y :=
    fun x hx y hy ↦ lipschitz_on_closure_of_fderiv_le hΩ_open hΩ_conv hMφ hD1φ_c
      (hφ_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num) |>.of_le (by norm_num))
      hD1φ_eq (fun z hz ↦ by
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hφ_bdd 2 (by norm_num) z hz) hx hy
  have hD2φ_l : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖D2φ x - D2φ y‖ ≤ Mφ * dist x y :=
    lipschitz_D2_of_iterated3 hΩ_open hΩ_conv hMφ hφ_cd hφ_bdd hD2φ_c hD2φ_eq
  have hmaps_R : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hM_ell : UniformlyEllipticOn (halfBall 0 0 c.R) (chartHessian (mongeAmpereHessian u) c.Φ)
      lam_M Lam_M :=
    chartHessian_uniformlyElliptic (by norm_num) c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps_R))
  have hM_symm : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R,
      (chartHessian (mongeAmpereHessian u) c.Φ y).IsSymm := fun y hy ↦
    chartHessian_isSymm c.Φ
      (mongeAmpereHessian_isSymm
        ((hu_cd.contDiffAt (hΩ_open.mem_nhds (hmaps_R hy))).of_le (by norm_num)))
  have hMinv_ell : UniformlyEllipticOn (halfBall 0 0 r)
      (fun y ↦ (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) Lam_M⁻¹ lam_M⁻¹ :=
    (uniformlyEllipticOn_inv_of_symm hM_ell hM_symm).mono_set
      (fun w hw ↦ mem_halfBall.2 ⟨ball_subset_ball hr_cR.le (mem_halfBall.1 hw).1,
        (mem_halfBall.1 hw).2⟩)
  have hφ3_bnd : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r,
      ∀ p q s : Fin (m + 1),
        |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z (EuclideanSpace.single p 1))) y
          (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)| ≤ Mφ3 :=
    fun y hy p q s ↦ abs_third_partial_comp_le hΩ_open c hMφ hC2Φ hr_cR
      (hφ_cd.of_le (by norm_num)) (fun j hj z hz ↦ hφ_bdd j (hj.trans (by norm_num)) z hz)
      hΦ2 hΦ3 hy p q s
  have hwp_all : ∀ p : Fin (m + 1), p ≠ 0 →
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z 0 = 0 →
        ∀ y ∈ halfBall z 0 (r / 2),
          |chartWp D1u D1φ c.Φ p y / y 0 -
            chartDwp D1u D1φ D2u D2φ c.Φ p z (EuclideanSpace.single 0 1)| ≤
            C_q * (dist y z / r) ^ γ₁) ∧
      (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₁ 0 = 0 →
        ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₂ 0 = 0 →
          |chartDwp D1u D1φ D2u D2φ c.Φ p z₁ (EuclideanSpace.single 0 1) -
            chartDwp D1u D1φ D2u D2φ c.Φ p z₂ (EuclideanSpace.single 0 1)| ≤
            C_q * (dist z₁ z₂ / r) ^ γ₁) := by
    intro p hp
    have hprop := chart_wp_properties hΩ_open c hr_lt hRh_lt hΦ2 hu_cont hu_cd hD1u_c hD1u_eq
      hD2u_c hD2u_eq hD1u_b hD2u_b hφ_cont hφ_cd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b
      hbdry hp
    obtain ⟨hw_c, hw_cd, hw_eq, _, _, _, _, hw_bar, hw_der⟩ := hprop
    have hsub_cl : closedHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r ⊆
        closedHalfBall 0 0 R_h := fun w hw ↦
      mem_closedHalfBall.2 ⟨closedBall_subset_closedBall hr_lt.le (mem_closedHalfBall.1 hw).1,
        (mem_closedHalfBall.1 hw).2⟩
    have hsub_op : halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r ⊆
        halfBall 0 0 R_h := fun w hw ↦
      mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBall.1 hw).1, (mem_halfBall.1 hw).2⟩
    have hopen_r : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r) :=
      isOpen_halfBall 0 0 r
    have hpde : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r,
        |∑ q : Fin (m + 1), ∑ s : Fin (m + 1),
          (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ q s *
            fderiv ℝ (fderiv ℝ (chartWp D1u D1φ c.Φ p)) y
              (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)| ≤ K_pde := by
      intro y hy
      have hev : chartWp D1u D1φ c.Φ p =ᶠ[𝓝 y]
          fun z ↦ fderiv ℝ (fun w ↦ u (c.Φ w) - φ (c.Φ w)) z (EuclideanSpace.single p 1) := by
        filter_upwards [hopen_r.mem_nhds hy] with z hz
        exact hw_eq z (hsub_op hz)
      rw [hev.fderiv.fderiv_eq]
      exact (tangential_mongeAmpere_pde_bound hΩ_open c (hu_cd.of_le (by norm_num))
        (hφ_cd.of_le (by norm_num)) hg_cd hlam hLam hc_g hr_cR hKg hM₂ hM₂ hH_ell
        (fun x hx ↦ (hg_bnd x hx).1) hg1_fderiv hdet hu1_fderiv hu2_fderiv hΦ2 hΦ3 hφ3_bnd
        hy p).trans (le_max_right 0 _)
    obtain ⟨a_bnd, _, hquot, hhold, htrace⟩ := hkry 0 (by simp) hr_pos hC₀_nn hKpde_nn
      hMinv_ell (hw_c.mono hsub_cl) ((hw_cd.of_le (by norm_num)).mono hsub_op) hw_bar hpde
    have ha_eq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z 0 = 0 →
        a_bnd z = chartDwp D1u D1φ D2u D2φ c.Φ p z (EuclideanSpace.single 0 1) := fun z hz hz0 ↦ by
      have hz_Rh : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h :=
        ball_subset_ball (by linarith only [hr_pos, hr_lt]) hz
      exact htrace z hz hz0 _ (hw_der z hz_Rh hz0)
    have hCH_le : C_H * A ≤ C_q := le_max_right _ _
    refine ⟨fun z hz hz0 y hy ↦ ?_, fun z₁ hz₁ hz₁0 z₂ hz₂ hz₂0 ↦ ?_⟩
    · rw [← ha_eq z hz hz0]
      have h1 := hquot z hz hz0 y hy
      calc |chartWp D1u D1φ c.Φ p y / y 0 - a_bnd z|
          ≤ C_H * (dist y z / r) ^ γ₁ * A := h1
        _ = (C_H * A) * (dist y z / r) ^ γ₁ := by ring
        _ ≤ C_q * (dist y z / r) ^ γ₁ :=
            mul_le_mul_of_nonneg_right hCH_le (by positivity)
    · rw [← ha_eq z₁ hz₁ hz₁0, ← ha_eq z₂ hz₂ hz₂0]
      have h1 := hhold z₁ hz₁ hz₁0 z₂ hz₂ hz₂0
      calc |a_bnd z₁ - a_bnd z₂|
          ≤ C_H * (dist z₁ z₂ / r) ^ γ₁ * A := h1
        _ = (C_H * A) * (dist z₁ z₂ / r) ^ γ₁ := by ring
        _ ≤ C_q * (dist z₁ z₂ / r) ^ γ₁ :=
            mul_le_mul_of_nonneg_right hCH_le (by positivity)
  obtain ⟨hM_s, hM_b, hM_bt, hM_det⟩ := extChartHessian_bounds_on_closedHalfBall hΩ_open hΩ_conv
    c hr_cR hC2Φ hc_g hCg hKg hlam hLam hΦ2 (hu_cd.of_le (by norm_num)) hD2u_c hD2u_eq hg_cd
    hg_bnd hg1 hdet hH_ell
  refine ⟨hwp_all, fun z₁ hz₁ hz₁0 z₂ hz₂ hz₂0 p q ↦ ?_⟩
  have hz₁_cl : z₁ ∈ closedHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r :=
    mem_closedHalfBall.2 ⟨ball_subset_closedBall (ball_subset_ball (by linarith only [hr_pos]) hz₁),
      hz₁0.ge⟩
  have hz₂_cl : z₂ ∈ closedHalfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r :=
    mem_closedHalfBall.2 ⟨ball_subset_closedBall (ball_subset_ball (by linarith only [hr_pos]) hz₂),
      hz₂0.ge⟩
  have hdist_le : dist z₁ z₂ ≤ r := by
    have h1 := mem_ball.1 hz₁
    have h2 := mem_ball.1 hz₂
    calc dist z₁ z₂ ≤ dist z₁ 0 + dist 0 z₂ := dist_triangle z₁ 0 z₂
      _ = dist z₁ 0 + dist z₂ 0 := by rw [dist_comm 0 z₂]
      _ ≤ r / 2 + r / 2 := add_le_add h1.le h2.le
      _ = r := by ring
  have hratio_le1 : dist z₁ z₂ / r ≤ 1 := (div_le_one hr_pos).2 hdist_le
  have hdist_rpow : dist z₁ z₂ ≤ r * (dist z₁ z₂ / r) ^ γ₁ := by
    have h1 := le_rpow_of_le_one (div_nonneg dist_nonneg hr_pos.le) hratio_le1 hγ₁_pos hγ₁_lt1.le
    calc dist z₁ z₂ = r * (dist z₁ z₂ / r) := by field_simp [hr_pos.ne']
      _ ≤ r * (dist z₁ z₂ / r) ^ γ₁ := mul_le_mul_of_nonneg_left h1 hr_pos.le
  have hrem_le : ∀ a b : Fin (m + 1),
      |chartRem D1u D1φ D2φ c.Φ z₁ a b - chartRem D1u D1φ D2φ c.Φ z₂ a b| ≤
        L_rem * r * (dist z₁ z₂ / r) ^ γ₁ := fun a b ↦ by
    have h1 := chartRem_lipschitz_on_closedHalfBall c hr_cR hC2Φ hC3Φ hM₂ hMφ hΦ2 hΦ3
      hD1u_b hD1u_l hD1φ_b hD1φ_l hD2φ_b hD2φ_l hz₁_cl hz₂_cl a b
    calc _ ≤ L_rem * dist z₁ z₂ := h1
      _ ≤ L_rem * (r * (dist z₁ z₂ / r) ^ γ₁) := mul_le_mul_of_nonneg_left hdist_rpow hLrem_nn
      _ = L_rem * r * (dist z₁ z₂ / r) ^ γ₁ := by ring
  have hoff_p : ∀ a : Fin (m + 1), a ≠ 0 → ∀ b : Fin (m + 1),
      |extChartHessian D2u c.Φ z₁ a b - extChartHessian D2u c.Φ z₂ a b| ≤
        C_off * (dist z₁ z₂ / r) ^ γ₁ := by
    intro a ha b
    rw [extChartHessian_eq_chartDwp_add_rem D1u D1φ D2u D2φ c.Φ z₁ a b,
      extChartHessian_eq_chartDwp_add_rem D1u D1φ D2u D2φ c.Φ z₂ a b]
    by_cases hb : b = 0
    · subst hb
      have hd1 := (hwp_all a ha).2 z₁ hz₁ hz₁0 z₂ hz₂ hz₂0
      have hr1 := hrem_le a 0
      calc |chartDwp D1u D1φ D2u D2φ c.Φ a z₁ (EuclideanSpace.single 0 1) +
              chartRem D1u D1φ D2φ c.Φ z₁ a 0 -
            (chartDwp D1u D1φ D2u D2φ c.Φ a z₂ (EuclideanSpace.single 0 1) +
              chartRem D1u D1φ D2φ c.Φ z₂ a 0)|
          = |(chartDwp D1u D1φ D2u D2φ c.Φ a z₁ (EuclideanSpace.single 0 1) -
              chartDwp D1u D1φ D2u D2φ c.Φ a z₂ (EuclideanSpace.single 0 1)) +
             (chartRem D1u D1φ D2φ c.Φ z₁ a 0 - chartRem D1u D1φ D2φ c.Φ z₂ a 0)| := by
                congr 1; ring
        _ ≤ |chartDwp D1u D1φ D2u D2φ c.Φ a z₁ (EuclideanSpace.single 0 1) -
              chartDwp D1u D1φ D2u D2φ c.Φ a z₂ (EuclideanSpace.single 0 1)| +
            |chartRem D1u D1φ D2φ c.Φ z₁ a 0 - chartRem D1u D1φ D2φ c.Φ z₂ a 0| := abs_add_le _ _
        _ ≤ C_q * (dist z₁ z₂ / r) ^ γ₁ + L_rem * r * (dist z₁ z₂ / r) ^ γ₁ := add_le_add hd1 hr1
        _ = C_off * (dist z₁ z₂ / r) ^ γ₁ := by dsimp [C_off]; ring
    · have hprop := chart_wp_properties hΩ_open c hr_lt hRh_lt hΦ2 hu_cont hu_cd hD1u_c hD1u_eq
        hD2u_c hD2u_eq hD1u_b hD2u_b hφ_cont hφ_cd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b
        hbdry ha
      have hD0 := hprop.2.2.2.2.2.2.1
      have hz₁_Rh : z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h :=
        ball_subset_ball (by linarith only [hr_pos, hr_lt]) hz₁
      have hz₂_Rh : z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h :=
        ball_subset_ball (by linarith only [hr_pos, hr_lt]) hz₂
      rw [hD0 z₁ hz₁_Rh hz₁0 b hb, hD0 z₂ hz₂_Rh hz₂0 b hb, zero_add, zero_add]
      calc |chartRem D1u D1φ D2φ c.Φ z₁ a b - chartRem D1u D1φ D2φ c.Φ z₂ a b|
          ≤ L_rem * r * (dist z₁ z₂ / r) ^ γ₁ := hrem_le a b
        _ ≤ C_off * (dist z₁ z₂ / r) ^ γ₁ := by
            have hpow_nn : 0 ≤ (dist z₁ z₂ / r) ^ γ₁ := by positivity
            have hle : L_rem * r ≤ C_off := by dsimp [C_off]; linarith only [hCq_pos]
            exact mul_le_mul_of_nonneg_right hle hpow_nn
  have hoff_all : ∀ a b : Fin (m + 1), (a, b) ≠ (0, 0) →
      |extChartHessian D2u c.Φ z₁ a b - extChartHessian D2u c.Φ z₂ a b| ≤
        C_off * (dist z₁ z₂ / r) ^ γ₁ := by
    intro a b hab
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by intro hb; apply hab; exact Prod.ext ha hb
      subst ha
      have hs1 : extChartHessian D2u c.Φ z₁ 0 b = extChartHessian D2u c.Φ z₁ b 0 :=
        Matrix.IsSymm.apply (hM_s z₁ hz₁_cl) b 0
      have hs2 : extChartHessian D2u c.Φ z₂ 0 b = extChartHessian D2u c.Φ z₂ b 0 :=
        Matrix.IsSymm.apply (hM_s z₂ hz₂_cl) b 0
      rw [hs1, hs2]
      exact hoff_p b hb 0
    · exact hoff_p a ha b
  by_cases hpq : (p, q) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    have hdet_le : |(extChartHessian D2u c.Φ z₁).det - (extChartHessian D2u c.Φ z₂).det| ≤
        L_det * r * (dist z₁ z₂ / r) ^ γ₁ := by
      have h1 := hM_det z₁ hz₁_cl z₂ hz₂_cl
      calc _ ≤ L_det * dist z₁ z₂ := h1
        _ ≤ L_det * (r * (dist z₁ z₂ / r) ^ γ₁) := mul_le_mul_of_nonneg_left hdist_rpow hLdet_nn
        _ = L_det * r * (dist z₁ z₂ / r) ^ γ₁ := by ring
    have hsch := abs_sub_schur_zero_zero_le (B := B_M) (c_det := c_det) hBM_ge1 hcdet_pos
      (by positivity) (by positivity) (hM_s z₁ hz₁_cl) (hM_s z₂ hz₂_cl)
      (fun a b ↦ (hM_b z₁ hz₁_cl a b).trans (le_max_right 1 Lam_M))
      (fun a b ↦ (hM_b z₂ hz₂_cl a b).trans (le_max_right 1 Lam_M))
      (hM_bt z₁ hz₁_cl) (hM_bt z₂ hz₂_cl) hdet_le hoff_all
    calc |extChartHessian D2u c.Φ z₁ 0 0 - extChartHessian D2u c.Φ z₂ 0 0|
        ≤ S_c * (L_det * r * (dist z₁ z₂ / r) ^ γ₁ + C_off * (dist z₁ z₂ / r) ^ γ₁) := hsch
      _ = (S_c * (L_det * r + C_off)) * (dist z₁ z₂ / r) ^ γ₁ := by ring
      _ ≤ C_bd * (dist z₁ z₂ / r) ^ γ₁ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact (hoff_all p q hpq).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma chart_dwp_osc_of_D2_diff {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r C2Φ C3Φ M₂ Mφ d γ_star A_ek : ℝ}
    (hr_cR : r < c.R) (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ) (hM₂ : 0 ≤ M₂) (hMφ : 0 ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    {D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hD1u_b : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂)
    (hD1u_l : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖D1u a - D1u b‖ ≤ M₂ * dist a b)
    (hD1φ_b : ∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ)
    (hD1φ_l : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖D1φ a - D1φ b‖ ≤ Mφ * dist a b)
    (hD2φ_b : ∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ)
    (hD2φ_l : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖D2φ a - D2φ b‖ ≤ Mφ * dist a b)
    {y w : EuclideanSpace ℝ (Fin (m + 1))}
    (hy_cl : y ∈ closedHalfBall 0 0 r) (hw_cl : w ∈ closedHalfBall 0 0 r)
    (hB2 : ‖D2u (c.Φ w)‖ ≤ M₂)
    (hDΦl : ‖fderiv ℝ c.Φ w - fderiv ℝ c.Φ y‖ ≤ C2Φ * dist w y)
    (hdw_le : dist w y ≤ r * (d / r) ^ γ_star)
    (hD2_diff : ‖D2u (c.Φ y) - D2u (c.Φ w)‖ ≤ A_ek * (d / r) ^ γ_star)
    (a b : Fin (m + 1)) :
    |chartDwp D1u D1φ D2u D2φ c.Φ a y (EuclideanSpace.single b 1) -
      chartDwp D1u D1φ D2u D2φ c.Φ a w (EuclideanSpace.single b 1)| ≤
      (A_ek * c.L ^ 2 + (2 * M₂ * C2Φ * c.L + chartRemLipConst c.L C2Φ C3Φ M₂ Mφ) * r) *
        (d / r) ^ γ_star := by
  obtain ⟨h1L, _⟩ := c.one_le_L_and_L'
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one h1L
  have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    closedBall_subset_ball hr_cR (mem_closedHalfBall.1 hy_cl).1
  have hwR : w ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    closedBall_subset_ball hr_cR (mem_closedHalfBall.1 hw_cl).1
  have hM_diff : |extChartHessian D2u c.Φ y a b - extChartHessian D2u c.Φ w a b| ≤
      (A_ek * c.L ^ 2 + 2 * M₂ * C2Φ * c.L * r) * (d / r) ^ γ_star := by
    rw [extChartHessian_apply, extChartHessian_apply]
    let ea : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single a 1
    let eb : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single b 1
    have hea : ‖ea‖ = 1 := by simp [ea, PiLp.norm_single]
    have heb : ‖eb‖ = 1 := by simp [eb, PiLp.norm_single]
    have hΦ_b : ∀ {p : EuclideanSpace ℝ (Fin (m + 1))}, p ∈ ball 0 c.R →
        ∀ {v : EuclideanSpace ℝ (Fin (m + 1))}, ‖v‖ = 1 → ‖fderiv ℝ c.Φ p v‖ ≤ c.L := by
      intro p hp v hv
      exact ((fderiv ℝ c.Φ p).le_opNorm v).trans
        (by rw [hv, mul_one]; exact c.norm_fderiv_Φ_le p hp)
    have hΦ_d : ∀ {v : EuclideanSpace ℝ (Fin (m + 1))}, ‖v‖ = 1 →
        ‖fderiv ℝ c.Φ y v - fderiv ℝ c.Φ w v‖ ≤ C2Φ * dist w y := fun hv ↦ by
      rw [norm_sub_rev, ← _root_.sub_apply]
      exact ((fderiv ℝ c.Φ w - fderiv ℝ c.Φ y).le_opNorm _).trans (by rw [hv, mul_one]; exact hDΦl)
    have h1 := hΦ_b hyR hea; have h2 := hΦ_b hyR heb; have h3 := hΦ_b hwR hea
    have h4 := hΦ_d hea; have h5 := hΦ_d heb
    have hab := abs_sub_bilin_apply_le (D2u (c.Φ y)) (D2u (c.Φ w))
      (fderiv ℝ c.Φ y ea) (fderiv ℝ c.Φ w ea) (fderiv ℝ c.Φ y eb) (fderiv ℝ c.Φ w eb)
    have hD2_nn : 0 ≤ A_ek * (d / r) ^ γ_star := (norm_nonneg _).trans hD2_diff
    have ht1 : ‖D2u (c.Φ y) - D2u (c.Φ w)‖ * ‖fderiv ℝ c.Φ y ea‖ * ‖fderiv ℝ c.Φ y eb‖ ≤
        A_ek * (d / r) ^ γ_star * c.L * c.L :=
      mul_le_mul (mul_le_mul hD2_diff h1 (norm_nonneg _) hD2_nn) h2 (norm_nonneg _)
        (mul_nonneg hD2_nn hL_pos.le)
    have ht2 : ‖D2u (c.Φ w)‖ * ‖fderiv ℝ c.Φ y ea - fderiv ℝ c.Φ w ea‖ * ‖fderiv ℝ c.Φ y eb‖ ≤
        M₂ * (C2Φ * (r * (d / r) ^ γ_star)) * c.L := by
      have h4' := h4.trans (mul_le_mul_of_nonneg_left hdw_le hC2Φ)
      exact mul_le_mul (mul_le_mul hB2 h4' (norm_nonneg _) hM₂) h2 (norm_nonneg _)
        (mul_nonneg hM₂ ((norm_nonneg _).trans h4'))
    have ht3 : ‖D2u (c.Φ w)‖ * ‖fderiv ℝ c.Φ w ea‖ * ‖fderiv ℝ c.Φ y eb - fderiv ℝ c.Φ w eb‖ ≤
        M₂ * c.L * (C2Φ * (r * (d / r) ^ γ_star)) := by
      have h5' := h5.trans (mul_le_mul_of_nonneg_left hdw_le hC2Φ)
      exact mul_le_mul (mul_le_mul hB2 h3 (norm_nonneg _) hM₂) h5' (norm_nonneg _)
        (mul_nonneg hM₂ hL_pos.le)
    calc _ ≤ _ := hab
      _ ≤ A_ek * (d / r) ^ γ_star * c.L * c.L +
            M₂ * (C2Φ * (r * (d / r) ^ γ_star)) * c.L +
            M₂ * c.L * (C2Φ * (r * (d / r) ^ γ_star)) := by linarith only [ht1, ht2, ht3]
      _ = (A_ek * c.L ^ 2 + 2 * M₂ * C2Φ * c.L * r) * (d / r) ^ γ_star := by ring
  have hLrem_nn : 0 ≤ chartRemLipConst c.L C2Φ C3Φ M₂ Mφ :=
    chartRemLipConst_nonneg hL_pos.le hC2Φ hC3Φ hM₂ hMφ
  have hrem_diff : |chartRem D1u D1φ D2φ c.Φ y a b - chartRem D1u D1φ D2φ c.Φ w a b| ≤
      chartRemLipConst c.L C2Φ C3Φ M₂ Mφ * r * (d / r) ^ γ_star := by
    have h1 := chartRem_lipschitz_on_closedHalfBall c hr_cR hC2Φ hC3Φ hM₂ hMφ hΦ2 hΦ3
      hD1u_b hD1u_l hD1φ_b hD1φ_l hD2φ_b hD2φ_l hy_cl hw_cl a b
    rw [dist_comm] at h1
    calc _ ≤ chartRemLipConst c.L C2Φ C3Φ M₂ Mφ * dist w y := h1
      _ ≤ chartRemLipConst c.L C2Φ C3Φ M₂ Mφ * (r * (d / r) ^ γ_star) :=
        mul_le_mul_of_nonneg_left hdw_le hLrem_nn
      _ = chartRemLipConst c.L C2Φ C3Φ M₂ Mφ * r * (d / r) ^ γ_star := by ring
  have he1 := extChartHessian_eq_chartDwp_add_rem D1u D1φ D2u D2φ c.Φ y a b
  have he2 := extChartHessian_eq_chartDwp_add_rem D1u D1φ D2u D2φ c.Φ w a b
  have hsplit : chartDwp D1u D1φ D2u D2φ c.Φ a y (EuclideanSpace.single b 1) -
      chartDwp D1u D1φ D2u D2φ c.Φ a w (EuclideanSpace.single b 1) =
      (extChartHessian D2u c.Φ y a b - extChartHessian D2u c.Φ w a b) -
      (chartRem D1u D1φ D2φ c.Φ y a b - chartRem D1u D1φ D2φ c.Φ w a b) := by
    linarith only [he1, he2]
  rw [hsplit]
  calc _ ≤ |extChartHessian D2u c.Φ y a b - extChartHessian D2u c.Φ w a b| +
          |chartRem D1u D1φ D2φ c.Φ y a b - chartRem D1u D1φ D2φ c.Φ w a b| := abs_sub _ _
    _ ≤ (A_ek * c.L ^ 2 + 2 * M₂ * C2Φ * c.L * r) * (d / r) ^ γ_star +
          chartRemLipConst c.L C2Φ C3Φ M₂ Mφ * r * (d / r) ^ γ_star :=
        add_le_add hM_diff hrem_diff
    _ = (A_ek * c.L ^ 2 + (2 * M₂ * C2Φ * c.L + chartRemLipConst c.L C2Φ C3Φ M₂ Mφ) * r) *
          (d / r) ^ γ_star := by ring

private lemma chart_radial_mvt_zero {m : ℕ}
    {wp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Dwp : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    {z : EuclideanSpace ℝ (Fin (m + 1))} {r R_h d s c_s C_q C_osc γ₁ γ_star : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < R_h) (hd_pos : 0 < d) (hd_r8 : d < r / 8)
    (hs_pos : 0 < s) (hs_lt : s < d / 4) (hCq_pos : 0 < C_q) (hγ₁_pos : 0 < γ₁)
    (hcs_pos : 0 < c_s) (hz_n : ‖z‖ < r / 4) (hz0 : z 0 = 0)
    (hw_c : ContinuousOn wp (closedHalfBall 0 0 R_h))
    (hw_cd : ContDiffOn ℝ 2 wp (halfBall 0 0 R_h))
    (hDwp_eq : ∀ w ∈ halfBall 0 0 R_h, Dwp w = fderiv ℝ wp w)
    (hquot : ∀ z' ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z' 0 = 0 →
      ∀ y' ∈ halfBall z' 0 (r / 2),
        |wp y' / y' 0 - Dwp z' (EuclideanSpace.single 0 1)| ≤ C_q * (dist y' z' / r) ^ γ₁)
    (hds_ratio : d / s * (d / r) ^ γ₁ = c_s⁻¹ * (d / r) ^ γ_star)
    (hosc : ∀ {w : EuclideanSpace ℝ (Fin (m + 1))},
      w ∈ closedHalfBall 0 0 r → dist w (z + d • EuclideanSpace.single 0 1) ≤ s →
      |Dwp (z + d • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) -
        Dwp w (EuclideanSpace.single 0 1)| ≤ C_osc * (d / r) ^ γ_star) :
    |Dwp (z + d • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) -
      Dwp z (EuclideanSpace.single 0 1)| ≤
      (C_osc + 3 * c_s⁻¹ * C_q) * (d / r) ^ γ_star := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin (m + 1)) := z + d • e₀
  let y_low : EuclideanSpace ℝ (Fin (m + 1)) := z + (d - s) • e₀
  have hds_pos : 0 < d - s := by linarith only [hs_lt, hd_pos]
  have hz_r2 : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) := by
    rw [mem_ball, dist_zero_right]; linarith only [hz_n, hr_pos]
  have hy0 : y 0 = d := by simp [y, hz0, he₀_0]
  have hy_z_dist : dist y z = d := by
    rw [dist_eq_norm, show y - z = d • e₀ by dsimp [y]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd_pos, he₀_norm, mul_one]
  have hy_hbz : y ∈ halfBall z 0 (r / 2) :=
    mem_halfBall.2 ⟨by rw [hy_z_dist]; linarith only [hd_r8, hr_pos], by rw [hy0]; exact hd_pos⟩
  have hq_y := hquot z hz_r2 hz0 y hy_hbz
  rw [hy0, hy_z_dist] at hq_y
  have hy_low0 : y_low 0 = d - s := by simp [y_low, hz0, he₀_0]
  have hy_low_dist : dist y_low z = d - s := by
    rw [dist_eq_norm, show y_low - z = (d - s) • e₀ by dsimp [y_low]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hds_pos, he₀_norm, mul_one]
  have hy_low_hbz : y_low ∈ halfBall z 0 (r / 2) :=
    mem_halfBall.2 ⟨by rw [hy_low_dist]; linarith only [hs_pos, hd_r8, hr_pos],
      by rw [hy_low0]; exact hds_pos⟩
  have hq_low := hquot z hz_r2 hz0 y_low hy_low_hbz
  rw [hy_low0, hy_low_dist] at hq_low
  have hopen_Rh : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 R_h) :=
    isOpen_halfBall 0 0 R_h
  have hseg_in : ∀ t ∈ Icc (d - s) d, z + t • e₀ ∈ halfBall 0 0 R_h := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hds_pos ht.1
    have ht_norm : ‖z + t • e₀‖ < r := by
      calc ‖z + t • e₀‖ ≤ ‖z‖ + ‖t • e₀‖ := norm_add_le _ _
        _ = ‖z‖ + t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
        _ < r / 4 + r / 8 := add_lt_add hz_n (ht.2.trans_lt hd_r8)
        _ < r := by linarith only [hr_pos]
    exact mem_halfBall.2 ⟨by rw [dist_zero_right]; linarith only [ht_norm, hr_lt],
      by simp [hz0, he₀_0, ht_pos]⟩
  have hf_cont : ContinuousOn (fun t : ℝ ↦ wp (z + t • e₀)) (Icc (d - s) d) :=
    hw_c.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht ↦ mem_closedHalfBall.2
        ⟨(mem_halfBall.1 (hseg_in t ht)).1.le, (mem_halfBall.1 (hseg_in t ht)).2.le⟩)
  have hf_der : ∀ t ∈ Ioo (d - s) d,
      HasDerivAt (fun τ : ℝ ↦ wp (z + τ • e₀)) (Dwp (z + t • e₀) e₀) t := fun t ht ↦ by
    have hw_t := hseg_in t ⟨ht.1.le, ht.2.le⟩
    have hfd : HasFDerivAt wp (Dwp (z + t • e₀)) (z + t • e₀) := by
      rw [hDwp_eq _ hw_t]
      exact ((hw_cd.contDiffAt (hopen_Rh.mem_nhds hw_t)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ z + τ • e₀) e₀ t := by
      simpa using ((hasDerivAt_id t).smul_const e₀).const_add z
    exact hfd.comp_hasDerivAt t hline
  obtain ⟨θ, hθ_in, hθ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ wp (z + t • e₀))
    (fun t : ℝ ↦ Dwp (z + t • e₀) e₀) (by linarith only [hs_pos]) hf_cont hf_der
  let w_θ : EuclideanSpace ℝ (Fin (m + 1)) := z + θ • e₀
  have hθ_pos : 0 < θ := hds_pos.trans hθ_in.1
  have hwθ_cl : w_θ ∈ closedHalfBall 0 0 r := by
    refine mem_closedHalfBall.2 ⟨?_, by simp [w_θ, hz0, he₀_0, hθ_pos.le]⟩
    rw [dist_zero_right]
    calc ‖z + θ • e₀‖ ≤ ‖z‖ + ‖θ • e₀‖ := norm_add_le _ _
      _ = ‖z‖ + θ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, he₀_norm, mul_one]
      _ ≤ r / 4 + r / 8 := add_le_add hz_n.le (hθ_in.2.le.trans hd_r8.le)
      _ ≤ r := by linarith only [hr_pos]
  have hwθ_dist : dist w_θ y ≤ s := by
    rw [dist_eq_norm, show w_θ - y = (θ - d) • e₀ by dsimp [w_θ, y]; module, norm_smul,
      Real.norm_eq_abs, abs_of_neg (sub_neg.2 hθ_in.2), he₀_norm, mul_one]
    linarith only [hθ_in.1]
  have hslope : Dwp w_θ e₀ - Dwp z e₀ =
      (d / s) * (wp y / d - Dwp z e₀) -
      ((d - s) / s) * (wp y_low / (d - s) - Dwp z e₀) := by
    have hsub_eq : d - (d - s) = s := by ring
    have h1 : Dwp w_θ e₀ = (wp y - wp y_low) / s := by
      simpa [w_θ, y, y_low, hsub_eq] using hθ_eq
    rw [h1]; field_simp [hs_pos.ne', hd_pos.ne', hds_pos.ne']; ring
  have hq_low' : |wp y_low / (d - s) - Dwp z e₀| ≤ C_q * (d / r) ^ γ₁ :=
    hq_low.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (by linarith only [hs_pos]) hr_pos.le) hγ₁_pos.le) hCq_pos.le)
  have hθ_bnd : |Dwp w_θ e₀ - Dwp z e₀| ≤ 2 * c_s⁻¹ * C_q * (d / r) ^ γ_star := by
    rw [hslope]
    have h1 : |(d / s) * (wp y / d - Dwp z e₀)| ≤ c_s⁻¹ * C_q * (d / r) ^ γ_star := by
      rw [abs_mul, abs_of_pos (div_pos hd_pos hs_pos)]
      calc (d / s) * |wp y / d - Dwp z e₀|
          ≤ (d / s) * (C_q * (d / r) ^ γ₁) :=
            mul_le_mul_of_nonneg_left hq_y (div_nonneg hd_pos.le hs_pos.le)
        _ = C_q * (d / s * (d / r) ^ γ₁) := by ring
        _ = c_s⁻¹ * C_q * (d / r) ^ γ_star := by rw [hds_ratio]; ring
    have h2 : |((d - s) / s) * (wp y_low / (d - s) - Dwp z e₀)| ≤
        c_s⁻¹ * C_q * (d / r) ^ γ_star := by
      rw [abs_mul, abs_of_pos (div_pos hds_pos hs_pos)]
      calc ((d - s) / s) * |wp y_low / (d - s) - Dwp z e₀|
          ≤ (d / s) * (C_q * (d / r) ^ γ₁) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hs_pos]) hs_pos.le)
              hq_low' (abs_nonneg _) (div_nonneg hd_pos.le hs_pos.le)
        _ = C_q * (d / s * (d / r) ^ γ₁) := by ring
        _ = c_s⁻¹ * C_q * (d / r) ^ γ_star := by rw [hds_ratio]; ring
    calc _ ≤ _ + _ := abs_sub _ _
      _ ≤ c_s⁻¹ * C_q * (d / r) ^ γ_star + c_s⁻¹ * C_q * (d / r) ^ γ_star :=
          add_le_add h1 h2
      _ = 2 * c_s⁻¹ * C_q * (d / r) ^ γ_star := by ring
  calc |Dwp y e₀ - Dwp z e₀|
      = |(Dwp y e₀ - Dwp w_θ e₀) + (Dwp w_θ e₀ - Dwp z e₀)| := by congr 1; ring
    _ ≤ |Dwp y e₀ - Dwp w_θ e₀| + |Dwp w_θ e₀ - Dwp z e₀| := abs_add_le _ _
    _ ≤ C_osc * (d / r) ^ γ_star + 2 * c_s⁻¹ * C_q * (d / r) ^ γ_star :=
        add_le_add (hosc hwθ_cl hwθ_dist) hθ_bnd
    _ ≤ (C_osc + 3 * c_s⁻¹ * C_q) * (d / r) ^ γ_star := by
        have hnn : 0 ≤ c_s⁻¹ * C_q * (d / r) ^ γ_star := by positivity
        linarith only [hnn]

private lemma chart_radial_mvt_tan {m : ℕ}
    {wp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {Dwp : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    {z : EuclideanSpace ℝ (Fin (m + 1))} {r R_h d s c_s C_q C_osc γ₁ γ_star : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < R_h) (hd_pos : 0 < d) (hd_r8 : d < r / 8)
    (hs_pos : 0 < s) (hs_lt : s < d / 4) (hCq_pos : 0 < C_q) (hγ₁_pos : 0 < γ₁)
    (hz_n : ‖z‖ < r / 4) (hz0 : z 0 = 0)
    (hw_c : ContinuousOn wp (closedHalfBall 0 0 R_h))
    (hw_cd : ContDiffOn ℝ 2 wp (halfBall 0 0 R_h))
    (hDwp_eq : ∀ w ∈ halfBall 0 0 R_h, Dwp w = fderiv ℝ wp w)
    {b : Fin (m + 1)} (hb : b ≠ 0)
    (hz_zero : Dwp z (EuclideanSpace.single b 1) = 0)
    (hquot : ∀ z' ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z' 0 = 0 →
      ∀ y' ∈ halfBall z' 0 (r / 2),
        |wp y' / y' 0 - Dwp z' (EuclideanSpace.single 0 1)| ≤ C_q * (dist y' z' / r) ^ γ₁)
    (hhold : ∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₁ 0 = 0 →
      ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₂ 0 = 0 →
        |Dwp z₁ (EuclideanSpace.single 0 1) - Dwp z₂ (EuclideanSpace.single 0 1)| ≤
          C_q * (dist z₁ z₂ / r) ^ γ₁)
    (hds_ratio : d / s * (d / r) ^ γ₁ = c_s⁻¹ * (d / r) ^ γ_star)
    (hosc : ∀ {w : EuclideanSpace ℝ (Fin (m + 1))},
      w ∈ closedHalfBall 0 0 r → dist w (z + d • EuclideanSpace.single 0 1) ≤ s →
      |Dwp (z + d • EuclideanSpace.single 0 1) (EuclideanSpace.single b 1) -
        Dwp w (EuclideanSpace.single b 1)| ≤ C_osc * (d / r) ^ γ_star) :
    |Dwp (z + d • EuclideanSpace.single 0 1) (EuclideanSpace.single b 1) -
      Dwp z (EuclideanSpace.single b 1)| ≤
      (C_osc + 3 * c_s⁻¹ * C_q) * (d / r) ^ γ_star := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  let eb : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single b 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have heb_norm : ‖eb‖ = 1 := by simp [eb, PiLp.norm_single]
  have heb_0 : eb 0 = 0 := by simp [eb, hb]
  let y : EuclideanSpace ℝ (Fin (m + 1)) := z + d • e₀
  have hy_n : ‖y‖ < 3 * r / 8 := by
    calc ‖z + d • e₀‖ ≤ ‖z‖ + ‖d • e₀‖ := norm_add_le _ _
      _ = ‖z‖ + d := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, he₀_norm, mul_one]
      _ < r / 4 + r / 8 := add_lt_add hz_n hd_r8
      _ = 3 * r / 8 := by ring
  have hy0 : y 0 = d := by simp [y, hz0, he₀_0]
  have hy_z_dist : dist y z = d := by
    rw [dist_eq_norm, show y - z = d • e₀ by dsimp [y]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd_pos, he₀_norm, mul_one]
  have hz_r2 : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) := by
    rw [mem_ball, dist_zero_right]; linarith only [hz_n, hr_pos]
  have hy_hbz : y ∈ halfBall z 0 (r / 2) :=
    mem_halfBall.2 ⟨by rw [hy_z_dist]; linarith only [hd_r8, hr_pos], by rw [hy0]; exact hd_pos⟩
  have hq_y := hquot z hz_r2 hz0 y hy_hbz
  rw [hy0, hy_z_dist] at hq_y
  let z₂ : EuclideanSpace ℝ (Fin (m + 1)) := z + s • eb
  let y' : EuclideanSpace ℝ (Fin (m + 1)) := y + s • eb
  have hz₂0 : z₂ 0 = 0 := by simp [z₂, hz0, heb_0]
  have hz₂_r2 : z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) := by
    rw [mem_ball, dist_zero_right]
    calc ‖z + s • eb‖ ≤ ‖z‖ + ‖s • eb‖ := norm_add_le _ _
      _ = ‖z‖ + s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, heb_norm, mul_one]
      _ < r / 4 + d / 4 := add_lt_add hz_n hs_lt
      _ < r / 2 := by linarith only [hd_r8, hr_pos]
  have hy'0 : y' 0 = d := by simp [y', hy0, heb_0]
  have hy'_z₂_dist : dist y' z₂ = d := by
    rw [dist_eq_norm, show y' - z₂ = d • e₀ by dsimp [y', z₂, y]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hd_pos, he₀_norm, mul_one]
  have hy'_hb : y' ∈ halfBall z₂ 0 (r / 2) :=
    mem_halfBall.2 ⟨by rw [hy'_z₂_dist]; linarith only [hd_r8, hr_pos],
      by rw [hy'0]; exact hd_pos⟩
  have hz₂_dist : dist z₂ z = s := by
    rw [dist_eq_norm, show z₂ - z = s • eb by dsimp [z₂]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs_pos, heb_norm, mul_one]
  have hq_y' := hquot z₂ hz₂_r2 hz₂0 y' hy'_hb
  rw [hy'0, hy'_z₂_dist] at hq_y'
  have ha_diff := hhold z₂ hz₂_r2 hz₂0 z hz_r2 hz0
  rw [hz₂_dist] at ha_diff
  have ha_diff' : |Dwp z₂ e₀ - Dwp z e₀| ≤ C_q * (d / r) ^ γ₁ :=
    ha_diff.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith only [hs_lt, hd_pos]) hr_pos.le)
        hγ₁_pos.le) hCq_pos.le)
  have hopen_Rh : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 R_h) :=
    isOpen_halfBall 0 0 R_h
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) s, y + t • eb ∈ halfBall 0 0 R_h := fun t ht ↦ by
    have ht_norm : ‖y + t • eb‖ < r := by
      calc ‖y + t • eb‖ ≤ ‖y‖ + ‖t • eb‖ := norm_add_le _ _
        _ = ‖y‖ + t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, heb_norm, mul_one]
        _ < 3 * r / 8 + d / 4 := add_lt_add_of_lt_of_le hy_n (ht.2.trans hs_lt.le)
        _ < r := by linarith only [hd_r8, hr_pos]
    exact mem_halfBall.2 ⟨by rw [dist_zero_right]; linarith only [ht_norm, hr_lt],
      by simp [hy0, heb_0, hd_pos]⟩
  have hf_cont : ContinuousOn (fun t : ℝ ↦ wp (y + t • eb)) (Icc 0 s) :=
    hw_c.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht ↦ mem_closedHalfBall.2
        ⟨(mem_halfBall.1 (hseg_in t ht)).1.le, (mem_halfBall.1 (hseg_in t ht)).2.le⟩)
  have hf_der : ∀ t ∈ Ioo (0 : ℝ) s,
      HasDerivAt (fun τ : ℝ ↦ wp (y + τ • eb)) (Dwp (y + t • eb) eb) t := fun t ht ↦ by
    have hw_t := hseg_in t ⟨ht.1.le, ht.2.le⟩
    have hfd : HasFDerivAt wp (Dwp (y + t • eb)) (y + t • eb) := by
      rw [hDwp_eq _ hw_t]
      exact ((hw_cd.contDiffAt (hopen_Rh.mem_nhds hw_t)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • eb) eb t := by
      simpa using ((hasDerivAt_id t).smul_const eb).const_add y
    exact hfd.comp_hasDerivAt t hline
  obtain ⟨θ, hθ_in, hθ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ wp (y + t • eb))
    (fun t : ℝ ↦ Dwp (y + t • eb) eb) hs_pos hf_cont hf_der
  let w_θ : EuclideanSpace ℝ (Fin (m + 1)) := y + θ • eb
  have hwθ_cl : w_θ ∈ closedHalfBall 0 0 r := by
    refine mem_closedHalfBall.2 ⟨?_, by simp [w_θ, hy0, heb_0, hd_pos.le]⟩
    rw [dist_zero_right]
    calc ‖y + θ • eb‖ ≤ ‖y‖ + ‖θ • eb‖ := norm_add_le _ _
      _ = ‖y‖ + θ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ_in.1, heb_norm, mul_one]
      _ ≤ 3 * r / 8 + d / 4 := add_le_add hy_n.le (hθ_in.2.le.trans hs_lt.le)
      _ ≤ r := by linarith only [hd_r8, hr_pos]
  have hwθ_dist : dist w_θ y ≤ s := by
    rw [dist_eq_norm, show w_θ - y = θ • eb by dsimp [w_θ]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hθ_in.1, heb_norm, mul_one]
    exact hθ_in.2.le
  have hslope : Dwp w_θ eb =
      (d / s) * ((wp y' / d - Dwp z₂ e₀) - (wp y / d - Dwp z e₀) +
        (Dwp z₂ e₀ - Dwp z e₀)) := by
    have h1 : Dwp w_θ eb = (wp y' - wp y) / s := by simpa [w_θ, y'] using hθ_eq
    rw [h1]; field_simp [hs_pos.ne', hd_pos.ne']; ring
  have hθ_bnd : |Dwp w_θ eb| ≤ 3 * c_s⁻¹ * C_q * (d / r) ^ γ_star := by
    rw [hslope, abs_mul, abs_of_pos (div_pos hd_pos hs_pos)]
    have htri : |(wp y' / d - Dwp z₂ e₀) - (wp y / d - Dwp z e₀) +
        (Dwp z₂ e₀ - Dwp z e₀)| ≤ 3 * (C_q * (d / r) ^ γ₁) := by
      have h1 := abs_add_le ((wp y' / d - Dwp z₂ e₀) - (wp y / d - Dwp z e₀))
        (Dwp z₂ e₀ - Dwp z e₀)
      have h2 := abs_sub (wp y' / d - Dwp z₂ e₀) (wp y / d - Dwp z e₀)
      linarith only [h1, h2, hq_y', hq_y, ha_diff']
    calc (d / s) * |(wp y' / d - Dwp z₂ e₀) - (wp y / d - Dwp z e₀) +
          (Dwp z₂ e₀ - Dwp z e₀)|
        ≤ (d / s) * (3 * (C_q * (d / r) ^ γ₁)) :=
          mul_le_mul_of_nonneg_left htri (div_nonneg hd_pos.le hs_pos.le)
      _ = 3 * C_q * (d / s * (d / r) ^ γ₁) := by ring
      _ = 3 * c_s⁻¹ * C_q * (d / r) ^ γ_star := by rw [hds_ratio]; ring
  rw [hz_zero, sub_zero]
  calc |Dwp y eb| = |(Dwp y eb - Dwp w_θ eb) + Dwp w_θ eb| := by congr 1; ring
    _ ≤ |Dwp y eb - Dwp w_θ eb| + |Dwp w_θ eb| := abs_add_le _ _
    _ ≤ C_osc * (d / r) ^ γ_star + 3 * c_s⁻¹ * C_q * (d / r) ^ γ_star :=
        add_le_add (hosc hwθ_cl hwθ_dist) hθ_bnd
    _ = (C_osc + 3 * c_s⁻¹ * C_q) * (d / r) ^ γ_star := by ring

/-- **Section 2 (Radial/normal `C^{0,γ_*}` estimate for the extended chart Hessian)**:
Combines `chart_boundary_M_holder` (exponent `γ₁`) and `exists_evansKrylov_interior_holder`
(exponent `γ₀`) with balanced difference quotient scale `s = c_s * d * (d / r) ^ σ`
(`σ = γ₁ / (1 + γ₀)`, `γ_* = γ₀ * γ₁ / (1 + γ₀)`), 1D MVT along `e₀` and `e_q` (`q ≠ 0`),
symmetry, and the Schur-complement perturbation bound. Works uniformly for all `m : ℕ`. -/
theorem chart_radial_M_holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r R_h δ_V C2Φ C3Φ c_g C_g K_g M₂ Mφ lam_H Lam_H : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < R_h) (hRh_lt : R_h < c.R) (_hδV_pos : 0 < δ_V)
    (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ)
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g)
    (hM₂ : 0 ≤ M₂) (hMφ : 0 ≤ Mφ)
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hV_sub : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      closedBall (c.Φ w) δ_V ⊆ c.V) :
    ∃ γ₁ γ_star C_bd C_rad : ℝ,
      0 < γ_star ∧ γ_star < γ₁ ∧ γ₁ < 1 ∧ 0 < C_bd ∧ 0 < C_rad ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        (∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂) → (∀ x ∈ closure Ω, ‖D2u x‖ ≤ M₂) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        ContinuousOn D1φ (closure Ω) → (∀ x ∈ Ω, D1φ x = fderiv ℝ φ x) →
        ContinuousOn D2φ (closure Ω) → (∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x) →
        (∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ) → (∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        EqOn u φ (frontier Ω) →
        (∀ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₁ 0 = 0 →
          ∀ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2), z₂ 0 = 0 →
            ∀ p q : Fin (m + 1),
              |extChartHessian D2u c.Φ z₁ p q - extChartHessian D2u c.Φ z₂ p q| ≤
                C_bd * (dist z₁ z₂ / r) ^ γ₁) ∧
        (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 4), z 0 = 0 →
          ∀ d : ℝ, 0 ≤ d → d < min (r / 8) (δ_V * c.L') →
            ∀ p q : Fin (m + 1),
              |extChartHessian D2u c.Φ (z + d • EuclideanSpace.single 0 1) p q -
                extChartHessian D2u c.Φ z p q| ≤ C_rad * (d / r) ^ γ_star) := by
  obtain ⟨h1L, h1L'⟩ := c.one_le_L_and_L'
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one h1L
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one h1L'
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  obtain ⟨γ₁, C_q, C_bd, hγ₁_pos, hγ₁_lt1, hCq_pos, hCbd_pos, hbd_thm⟩ :=
    chart_boundary_M_holder hΩ_open hΩ_conv c hr_pos hr_lt hRh_lt hC2Φ hC3Φ hc_g hCg hKg hM₂ hMφ
      hlam hLam hΦ2 hΦ3
  obtain ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hCek_pos, hek⟩ :=
    exists_evansKrylov_interior_holder (Nat.succ_pos m) hlam hLam
  let σ : ℝ := γ₁ / (1 + γ₀)
  let γ_star : ℝ := γ₀ * γ₁ / (1 + γ₀)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hγs_pos : 0 < γ_star := by dsimp [γ_star]; positivity
  have hγs_lt_γ₁ : γ_star < γ₁ := by
    dsimp [γ_star]
    rw [div_lt_iff₀ (by linarith only [hγ₀_pos])]
    nlinarith only [hγ₁_pos, hγ₀_pos]
  have hγs_lt1 : γ_star < 1 := hγs_lt_γ₁.trans hγ₁_lt1
  have hγ₁_sub_σ : γ₁ - σ = γ_star := by
    dsimp [σ, γ_star]
    have hne : (1 + γ₀ : ℝ) ≠ 0 := by linarith only [hγ₀_pos]
    field_simp [hne]; ring
  have hσ_mul_γ₀ : σ * γ₀ = γ_star := by
    dsimp [σ, γ_star]; ring
  let c_s : ℝ := 1 / (4 * c.L * c.L')
  have hcs_pos : 0 < c_s := by dsimp [c_s]; positivity
  have hcs_le : c_s ≤ 1 / 4 := by
    dsimp [c_s]
    have h1 : (4 : ℝ) ≤ 4 * c.L * c.L' := by nlinarith only [h1L, h1L']
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h1
  let K_g1 : ℝ := K_g / c_g
  let K_g2 : ℝ := K_g / c_g + (K_g / c_g) ^ 2
  have hKg1_nn : 0 ≤ K_g1 := div_nonneg hKg hc_g.le
  have hKg2_nn : 0 ≤ K_g2 := by dsimp [K_g2]; positivity
  let B_ek : ℝ := M₂ + K_g1 * r + K_g2 * r ^ 2
  have hBek_nn : 0 ≤ B_ek := by dsimp [B_ek]; positivity
  let L_rem : ℝ := chartRemLipConst c.L C2Φ C3Φ M₂ Mφ
  have hLrem_nn : 0 ≤ L_rem := chartRemLipConst_nonneg hL_pos.le hC2Φ hC3Φ hM₂ hMφ
  let L_det : ℝ := chartDetLipConst m c.L C2Φ C_g K_g
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  have hLdet_nn : 0 ≤ L_det := chartDetLipConst_nonneg hL_pos.le hC2Φ hCg_pos.le hKg
  let C_osc : ℝ := C_ek * B_ek * c.L ^ 2 + (2 * M₂ * C2Φ * c.L + L_rem) * r
  have hCosc_nn : 0 ≤ C_osc := by dsimp [C_osc]; positivity
  let C_off : ℝ := C_osc + 3 * c_s⁻¹ * C_q + L_rem * r
  have hCoff_pos : 0 < C_off := by
    dsimp [C_off]
    have h1 : 0 < 3 * c_s⁻¹ * C_q := by positivity
    linarith only [h1, hCosc_nn, mul_nonneg hLrem_nn hr_pos.le]
  let B_M : ℝ := max 1 (Lam_H * c.L ^ 2)
  let c_det : ℝ := (lam_H / c.L' ^ 2) ^ m
  have hBM_ge1 : 1 ≤ B_M := le_max_left _ _
  have hcdet_pos : 0 < c_det := pow_pos (by positivity) m
  let S_c : ℝ := schurPerturbConst m B_M c_det
  have hSc_pos : 0 < S_c := schurPerturbConst_pos hBM_ge1 hcdet_pos
  let C_rad : ℝ := max C_off (S_c * (L_det * r + C_off))
  have hCrad_pos : 0 < C_rad := lt_of_lt_of_le hCoff_pos (le_max_left _ _)
  refine ⟨γ₁, γ_star, C_bd, C_rad, hγs_pos, hγs_lt_γ₁, hγ₁_lt1, hCbd_pos, hCrad_pos, ?_⟩
  intro u φ g D1u D1φ D2u D2φ hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_b hD2u_b
    hφ_cont hφ_cd hφ_bdd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b hg_cd hg_bnd hg1 hg2 hdet
    hH_ell hbdry
  have hr_cR : r < c.R := hr_lt.trans hRh_lt
  obtain ⟨hwp_all, hbd_M⟩ := hbd_thm hu_cont hu_cd hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_b hD2u_b
    hφ_cont hφ_cd hφ_bdd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b
    (hg_cd.of_le (by norm_num)) hg_bnd hg1 hdet hH_ell hbdry
  refine ⟨hbd_M, fun z hz hz0 d hd0 hd_max p q ↦ ?_⟩
  rcases hd0.eq_or_lt with rfl | hd_pos
  · simp [Real.zero_rpow hγs_pos.ne']
  have hd_r8 : d < r / 8 := lt_of_lt_of_le hd_max (min_le_left _ _)
  have hd_V : d < δ_V * c.L' := lt_of_lt_of_le hd_max (min_le_right _ _)
  have hdr_pos : 0 < d / r := div_pos hd_pos hr_pos
  have hdr_lt1 : d / r < 1 := (div_lt_one hr_pos).2 (by linarith only [hd_r8, hr_pos])
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin (m + 1)) := z + d • e₀
  have hz_n : ‖z‖ < r / 4 := by simpa [mem_ball, dist_zero_right] using hz
  have hy_n : ‖y‖ < 3 * r / 8 := by
    calc ‖z + d • e₀‖ ≤ ‖z‖ + ‖d • e₀‖ := norm_add_le _ _
      _ = ‖z‖ + d := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, he₀_norm, mul_one]
      _ < r / 4 + r / 8 := add_lt_add hz_n hd_r8
      _ = 3 * r / 8 := by ring
  have hy0 : y 0 = d := by simp [y, hz0, he₀_0]
  have hy_cl : y ∈ closedHalfBall 0 0 r :=
    mem_closedHalfBall.2 ⟨by rw [dist_zero_right]; linarith only [hy_n, hr_pos],
      by rw [hy0]; exact hd_pos.le⟩
  have hz_cl : z ∈ closedHalfBall 0 0 r :=
    mem_closedHalfBall.2 ⟨by rw [dist_zero_right]; linarith only [hz_n, hr_pos],
      hz0.ge⟩
  have hy_z_dist : dist y z = d := by
    rw [dist_eq_norm, show y - z = d • e₀ by dsimp [y]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd_pos, he₀_norm, mul_one]
  let s : ℝ := c_s * d * (d / r) ^ σ
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hpow_σ_lt1 : (d / r) ^ σ < 1 := Real.rpow_lt_one hdr_pos.le hdr_lt1 hσ_pos
  have hs_lt : s < d / 4 := by
    dsimp [s]
    calc c_s * d * (d / r) ^ σ < c_s * d * 1 :=
          mul_lt_mul_of_pos_left hpow_σ_lt1 (mul_pos hcs_pos hd_pos)
      _ ≤ (1 / 4) * d := by nlinarith only [hcs_le, hd_pos]
      _ = d / 4 := by ring
  let R_y : ℝ := d / (2 * c.L')
  have hRy_pos : 0 < R_y := by dsimp [R_y]; positivity
  have hRy_le_r : R_y ≤ r := by
    dsimp [R_y]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hd_r8, hr_pos, h1L']
  have hball_sub : closedBall (c.Φ y) R_y ⊆ Ω :=
    closedBall_chart_subset_domain c hr_cR hV_sub hz hz0 hd_pos hd_r8 hd_V
  have hD1u_l : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖D1u a - D1u b‖ ≤ M₂ * dist a b :=
    fun a ha b hb ↦ lipschitz_on_closure_of_fderiv_le hΩ_open hΩ_conv hM₂ hD1u_c
      (hu_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num) |>.of_le (by norm_num))
      hD1u_eq (fun x hx ↦ by rw [← hD2u_eq x hx]; exact hD2u_b x (subset_closure hx)) ha hb
  have hD1φ_l : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖D1φ a - D1φ b‖ ≤ Mφ * dist a b :=
    fun a ha b hb ↦ lipschitz_on_closure_of_fderiv_le hΩ_open hΩ_conv hMφ hD1φ_c
      (hφ_cd.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num) |>.of_le (by norm_num))
      hD1φ_eq (fun x hx ↦ by
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hφ_bdd 2 (by norm_num) x hx) ha hb
  have hD2φ_l : ∀ a ∈ closure Ω, ∀ b ∈ closure Ω, ‖D2φ a - D2φ b‖ ≤ Mφ * dist a b :=
    lipschitz_D2_of_iterated3 hΩ_open hΩ_conv hMφ hφ_cd hφ_bdd hD2φ_c hD2φ_eq
  have hlog := log_g_fderiv_bounds hΩ_open hc_g hKg hg_cd (fun x hx ↦ (hg_bnd x hx).1) hg1 hg2
  have hu_quad : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      |fderiv ℝ (fderiv ℝ u) x v v| ≤ M₂ * ‖v‖ ^ 2 := fun x hx v ↦ by
    have hnorm : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ := by
      rw [← hD2u_eq x hx]; exact hD2u_b x (subset_closure hx)
    calc |fderiv ℝ (fderiv ℝ u) x v v|
        ≤ ‖fderiv ℝ (fderiv ℝ u) x v‖ * ‖v‖ :=
          by simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ u) x v).le_opNorm v
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x).le_opNorm v) (norm_nonneg _)
      _ ≤ (M₂ * ‖v‖) * ‖v‖ := by gcongr
      _ = M₂ * ‖v‖ ^ 2 := by ring
  have hd_rpow : d ≤ r * (d / r) ^ γ_star := by
    have h1 := le_rpow_of_le_one hdr_pos.le hdr_lt1.le hγs_pos hγs_lt1.le
    calc d = r * (d / r) := by field_simp [hr_pos.ne']
      _ ≤ r * (d / r) ^ γ_star := mul_le_mul_of_nonneg_left h1 hr_pos.le
  -- Interior Evans–Krylov oscillation bound for `chartDwp` on `dist w y ≤ s`
  have hDwp_osc : ∀ {w : EuclideanSpace ℝ (Fin (m + 1))},
      w ∈ closedHalfBall 0 0 r → dist w y ≤ s →
      ∀ a b : Fin (m + 1),
        |chartDwp D1u D1φ D2u D2φ c.Φ a y (EuclideanSpace.single b 1) -
          chartDwp D1u D1φ D2u D2φ c.Φ a w (EuclideanSpace.single b 1)| ≤
          C_osc * (d / r) ^ γ_star := by
    intro w hw hdist_wy a b
    have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
      (mem_closedHalfBall.1 hy_cl).1
    have hw_cb : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
      (mem_closedHalfBall.1 hw).1
    obtain ⟨hΦl, hDΦl, _⟩ := chart_Φ_lipschitz_on_closedBall c hr_cR hC2Φ hC3Φ hΦ2 hΦ3 hw_cb hy_cb
    have hdist_Φ : dist (c.Φ w) (c.Φ y) ≤ (1 / 2) * R_y * (d / r) ^ σ := by
      calc dist (c.Φ w) (c.Φ y) ≤ c.L * dist w y := hΦl
        _ ≤ c.L * s := mul_le_mul_of_nonneg_left hdist_wy hL_pos.le
        _ = (1 / 2) * R_y * (d / r) ^ σ := by
            dsimp [s, c_s, R_y]; field_simp [hL_pos.ne', hL'_pos.ne']; ring
    have hw_in_ball : c.Φ w ∈ ball (c.Φ y) R_y := by
      rw [mem_ball]
      calc dist (c.Φ w) (c.Φ y) ≤ (1 / 2) * R_y * (d / r) ^ σ := hdist_Φ
        _ < (1 / 2) * R_y * 1 := mul_lt_mul_of_pos_left hpow_σ_lt1 (by positivity)
        _ < R_y := by linarith only [hRy_pos]
    have hyΩ : c.Φ y ∈ Ω := hball_sub (mem_closedBall_self hRy_pos.le)
    have hwΩ : c.Φ w ∈ Ω := hball_sub (ball_subset_closedBall hw_in_ball)
    have hEK_raw := hek hΩ_open hKg1_nn hKg2_nn hM₂ hu_conv hu_cd hg_cd
      (fun x hx ↦ lt_of_lt_of_le hc_g (hg_bnd x hx).1) hdet hH_ell hlog.1 hlog.2 hu_quad
      hRy_pos hball_sub hw_in_ball
    have hpow_ek : (dist (c.Φ w) (c.Φ y) / R_y) ^ γ₀ ≤ (d / r) ^ γ_star := by
      have h1 : dist (c.Φ w) (c.Φ y) / R_y ≤ (d / r) ^ σ := by
        rw [div_le_iff₀ hRy_pos]
        calc dist (c.Φ w) (c.Φ y) ≤ (1 / 2) * R_y * (d / r) ^ σ := hdist_Φ
          _ ≤ R_y * (d / r) ^ σ :=
            mul_le_mul_of_nonneg_right (by linarith only [hRy_pos])
              (Real.rpow_nonneg hdr_pos.le σ)
          _ = (d / r) ^ σ * R_y := by ring
      calc (dist (c.Φ w) (c.Φ y) / R_y) ^ γ₀
          ≤ ((d / r) ^ σ) ^ γ₀ :=
            Real.rpow_le_rpow (div_nonneg dist_nonneg hRy_pos.le) h1 hγ₀_pos.le
        _ = (d / r) ^ (σ * γ₀) := (Real.rpow_mul hdr_pos.le σ γ₀).symm
        _ = (d / r) ^ γ_star := by rw [hσ_mul_γ₀]
    have hB_le : M₂ + K_g1 * R_y + K_g2 * R_y ^ 2 ≤ B_ek := by
      dsimp [B_ek]
      have hsq : R_y ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hRy_pos.le hRy_le_r 2
      have h1 : K_g1 * R_y ≤ K_g1 * r := mul_le_mul_of_nonneg_left hRy_le_r hKg1_nn
      have h2 : K_g2 * R_y ^ 2 ≤ K_g2 * r ^ 2 := mul_le_mul_of_nonneg_left hsq hKg2_nn
      linarith only [h1, h2]
    have hD2_diff : ‖D2u (c.Φ y) - D2u (c.Φ w)‖ ≤ C_ek * B_ek * (d / r) ^ γ_star := by
      rw [norm_sub_rev, hD2u_eq _ hwΩ, hD2u_eq _ hyΩ]
      have hB_nn : 0 ≤ M₂ + K_g1 * R_y + K_g2 * R_y ^ 2 :=
        add_nonneg (add_nonneg hM₂ (mul_nonneg hKg1_nn hRy_pos.le))
          (mul_nonneg hKg2_nn (sq_nonneg R_y))
      calc ‖fderiv ℝ (fderiv ℝ u) (c.Φ w) - fderiv ℝ (fderiv ℝ u) (c.Φ y)‖
          ≤ C_ek * (dist (c.Φ w) (c.Φ y) / R_y) ^ γ₀ * (M₂ + K_g1 * R_y + K_g2 * R_y ^ 2) := hEK_raw
        _ ≤ C_ek * (d / r) ^ γ_star * B_ek :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_ek hCek_pos.le) hB_le hB_nn
            (mul_nonneg hCek_pos.le (Real.rpow_nonneg hdr_pos.le _))
        _ = C_ek * B_ek * (d / r) ^ γ_star := by ring
    have hdw_le : dist w y ≤ r * (d / r) ^ γ_star :=
      hdist_wy.trans (hs_lt.le.trans ((by linarith only [hd_pos] : d / 4 ≤ d).trans hd_rpow))
    have hB2 : ‖D2u (c.Φ w)‖ ≤ M₂ := hD2u_b _ (subset_closure hwΩ)
    have hosc_w := chart_dwp_osc_of_D2_diff c hr_cR hC2Φ hC3Φ hM₂ hMφ hΦ2 hΦ3
      hD1u_b hD1u_l hD1φ_b hD1φ_l hD2φ_b hD2φ_l hy_cl hw hB2 hDΦl hdw_le
      (A_ek := C_ek * B_ek) hD2_diff a b
    simpa only [C_osc, L_rem] using hosc_w
  have hds_ratio : d / s * (d / r) ^ γ₁ = c_s⁻¹ * (d / r) ^ γ_star := by
    dsimp [s]
    have h1 : (d / r) ^ γ₁ / (d / r) ^ σ = (d / r) ^ γ_star := by
      rw [← Real.rpow_sub hdr_pos, hγ₁_sub_σ]
    have hpow_ne : (d / r) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hdr_pos σ).ne'
    calc d / (c_s * d * (d / r) ^ σ) * (d / r) ^ γ₁
        = c_s⁻¹ * ((d / r) ^ γ₁ / (d / r) ^ σ) := by field_simp [hcs_pos.ne', hd_pos.ne', hpow_ne]
      _ = c_s⁻¹ * (d / r) ^ γ_star := by rw [h1]
  have hz_Rh : z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_h :=
    ball_subset_ball (by linarith only [hr_pos, hr_lt]) hz
  -- Bound `|M y a b - M z a b|` for `a ≠ 0`
  have hoff_a : ∀ a : Fin (m + 1), a ≠ 0 → ∀ b : Fin (m + 1),
      |extChartHessian D2u c.Φ y a b - extChartHessian D2u c.Φ z a b| ≤
        C_off * (d / r) ^ γ_star := by
    intro a ha b
    have hprop := chart_wp_properties hΩ_open c hr_lt hRh_lt hΦ2 hu_cont hu_cd hD1u_c hD1u_eq
      hD2u_c hD2u_eq hD1u_b hD2u_b hφ_cont hφ_cd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b
      hbdry ha
    obtain ⟨hw_c, hw_cd, _, _, hDwp_eq, _, hDwp_zero, _, _⟩ := hprop
    let Dwp := chartDwp D1u D1φ D2u D2φ c.Φ a
    have hDwp_diff : |Dwp y (EuclideanSpace.single b 1) - Dwp z (EuclideanSpace.single b 1)| ≤
        (C_osc + 3 * c_s⁻¹ * C_q) * (d / r) ^ γ_star := by
      by_cases hb : b = 0
      · subst hb
        exact chart_radial_mvt_zero hr_pos hr_lt hd_pos hd_r8 hs_pos hs_lt hCq_pos hγ₁_pos hcs_pos
          hz_n hz0 hw_c (hw_cd.of_le (by norm_num)) hDwp_eq (hwp_all a ha).1 hds_ratio
          (fun hw hdist ↦ hDwp_osc hw hdist a 0)
      · exact chart_radial_mvt_tan hr_pos hr_lt hd_pos hd_r8 hs_pos hs_lt hCq_pos hγ₁_pos
          hz_n hz0 hw_c (hw_cd.of_le (by norm_num)) hDwp_eq hb (hDwp_zero z hz_Rh hz0 b hb)
          (hwp_all a ha).1 (hwp_all a ha).2 hds_ratio
          (fun hw hdist ↦ hDwp_osc hw hdist a b)
    have hrem : |chartRem D1u D1φ D2φ c.Φ y a b - chartRem D1u D1φ D2φ c.Φ z a b| ≤
        L_rem * r * (d / r) ^ γ_star := by
      have h1 := chartRem_lipschitz_on_closedHalfBall c hr_cR hC2Φ hC3Φ hM₂ hMφ hΦ2 hΦ3
        hD1u_b hD1u_l hD1φ_b hD1φ_l hD2φ_b hD2φ_l hy_cl hz_cl a b
      rw [hy_z_dist] at h1
      calc _ ≤ L_rem * d := h1
        _ ≤ L_rem * (r * (d / r) ^ γ_star) := mul_le_mul_of_nonneg_left hd_rpow hLrem_nn
        _ = L_rem * r * (d / r) ^ γ_star := by ring
    rw [extChartHessian_eq_chartDwp_add_rem D1u D1φ D2u D2φ c.Φ y a b,
      extChartHessian_eq_chartDwp_add_rem D1u D1φ D2u D2φ c.Φ z a b]
    calc _ = |(Dwp y (EuclideanSpace.single b 1) - Dwp z (EuclideanSpace.single b 1)) +
              (chartRem D1u D1φ D2φ c.Φ y a b - chartRem D1u D1φ D2φ c.Φ z a b)| := by
                congr 1; ring
      _ ≤ |Dwp y (EuclideanSpace.single b 1) - Dwp z (EuclideanSpace.single b 1)| +
          |chartRem D1u D1φ D2φ c.Φ y a b - chartRem D1u D1φ D2φ c.Φ z a b| := abs_add_le _ _
      _ ≤ (C_osc + 3 * c_s⁻¹ * C_q) * (d / r) ^ γ_star + L_rem * r * (d / r) ^ γ_star :=
          add_le_add hDwp_diff hrem
      _ = C_off * (d / r) ^ γ_star := by dsimp [C_off]; ring
  obtain ⟨hM_s, hM_b, hM_bt, hM_det⟩ := extChartHessian_bounds_on_closedHalfBall hΩ_open hΩ_conv
    c hr_cR hC2Φ hc_g hCg hKg hlam hLam hΦ2 (hu_cd.of_le (by norm_num)) hD2u_c hD2u_eq
    (hg_cd.of_le (by norm_num)) hg_bnd hg1 hdet hH_ell
  have hoff_all : ∀ a b : Fin (m + 1), (a, b) ≠ (0, 0) →
      |extChartHessian D2u c.Φ y a b - extChartHessian D2u c.Φ z a b| ≤
        C_off * (d / r) ^ γ_star := by
    intro a b hab
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by intro hb; apply hab; exact Prod.ext ha hb
      subst ha
      have hs1 : extChartHessian D2u c.Φ y 0 b = extChartHessian D2u c.Φ y b 0 :=
        Matrix.IsSymm.apply (hM_s y hy_cl) b 0
      have hs2 : extChartHessian D2u c.Φ z 0 b = extChartHessian D2u c.Φ z b 0 :=
        Matrix.IsSymm.apply (hM_s z hz_cl) b 0
      rw [hs1, hs2]
      exact hoff_a b hb 0
    · exact hoff_a a ha b
  have hrpow_nn : 0 ≤ (d / r) ^ γ_star := Real.rpow_nonneg hdr_pos.le γ_star
  by_cases hpq : (p, q) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    have hdet_le : |(extChartHessian D2u c.Φ y).det - (extChartHessian D2u c.Φ z).det| ≤
        L_det * r * (d / r) ^ γ_star := by
      have h1 := hM_det y hy_cl z hz_cl
      rw [hy_z_dist] at h1
      calc _ ≤ L_det * d := h1
        _ ≤ L_det * (r * (d / r) ^ γ_star) := mul_le_mul_of_nonneg_left hd_rpow hLdet_nn
        _ = L_det * r * (d / r) ^ γ_star := by ring
    have hsch := abs_sub_schur_zero_zero_le (B := B_M) (c_det := c_det) hBM_ge1 hcdet_pos
      (mul_nonneg (mul_nonneg hLdet_nn hr_pos.le) hrpow_nn) (mul_nonneg hCoff_pos.le hrpow_nn)
      (hM_s y hy_cl) (hM_s z hz_cl)
      (fun a b ↦ (hM_b y hy_cl a b).trans (le_max_right 1 (Lam_H * c.L ^ 2)))
      (fun a b ↦ (hM_b z hz_cl a b).trans (le_max_right 1 (Lam_H * c.L ^ 2)))
      (hM_bt y hy_cl) (hM_bt z hz_cl) hdet_le hoff_all
    calc |extChartHessian D2u c.Φ y 0 0 - extChartHessian D2u c.Φ z 0 0|
        ≤ S_c * (L_det * r * (d / r) ^ γ_star + C_off * (d / r) ^ γ_star) := hsch
      _ = (S_c * (L_det * r + C_off)) * (d / r) ^ γ_star := by ring
      _ ≤ C_rad * (d / r) ^ γ_star := mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn
  · exact (hoff_all p q hpq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn)

/-- **Section 3 (Single-chart ambient boundary `C^{0,γ_*}` estimate for `D2u`)**:
Around every boundary point `x₀ ∈ frontier Ω` endowed with a `C⁵` `GraphBoundaryChart`, there
exist universal `ρ > 0`, `γ_* ∈ (0, 1)`, and `C_amb > 0` (independent of `(u, φ, g)`) such that
for EVERY `x ∈ ball x₀ (2 * ρ) ∩ closure Ω` and `x_b ∈ ball x₀ (2 * ρ) ∩ frontier Ω`,
`‖D2u x - D2u x_b‖ ≤ C_amb * (dist x x_b) ^ γ_*`. -/
theorem exists_chart_ambient_boundary_holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {c_g C_g K_g M₂ Mφ lam_H Lam_H : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g)
    (hM₂ : 0 ≤ M₂) (hMφ : 0 ≤ Mφ)
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H) :
    ∃ (ρ γ_star C_amb : ℝ), 0 < ρ ∧ 0 < γ_star ∧ γ_star < 1 ∧ 0 < C_amb ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        (∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂) → (∀ x ∈ closure Ω, ‖D2u x‖ ≤ M₂) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        ContinuousOn D1φ (closure Ω) → (∀ x ∈ Ω, D1φ x = fderiv ℝ φ x) →
        ContinuousOn D2φ (closure Ω) → (∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x) →
        (∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ) → (∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        EqOn u φ (frontier Ω) →
        ∀ x ∈ ball x₀ (2 * ρ), x ∈ closure Ω →
          ∀ x_b ∈ ball x₀ (2 * ρ), x_b ∈ frontier Ω →
            ‖D2u x - D2u x_b‖ ≤ C_amb * (dist x x_b) ^ γ_star := by
  have hR_pos : 0 < c.R := c.R_pos
  obtain ⟨h1L, h1L'⟩ := c.one_le_L_and_L'
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one h1L
  have hL'_pos : 0 < c.L' := lt_of_lt_of_le zero_lt_one h1L'
  let r : ℝ := c.R / 2
  let R_h : ℝ := 3 * c.R / 4
  have hr_pos : 0 < r := by dsimp [r]; linarith only [hR_pos]
  have hr_lt : r < R_h := by dsimp [r, R_h]; linarith only [hR_pos]
  have hRh_lt : R_h < c.R := by dsimp [R_h]; linarith only [hR_pos]
  have hr_cR : r < c.R := hr_lt.trans hRh_lt
  obtain ⟨C2Φ, C3Φ, hC2Φ, hC3Φ, hΦ2, hΦ3⟩ := exists_chart_c3_bounds c hr_cR
  obtain ⟨L_Ψ, hLΨ, hLipΨ⟩ := exists_lipschitz_fderiv_Ψ_comp_Φ c hr_cR
  have hK_cpt : IsCompact (c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2)) :=
    (isCompact_closedBall 0 (r / 2)).image_of_continuousOn
      (c.contDiffOn_Φ.continuousOn.mono
        (closedBall_subset_ball (by dsimp [r]; linarith only [hR_pos])))
  have hK_sub : c.Φ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) ⊆ c.V := by
    rintro _ ⟨w, hw, rfl⟩
    exact c.mapsTo_Φ (closedBall_subset_ball (by dsimp [r]; linarith only [hR_pos]) hw)
  obtain ⟨δ_V, hδV_pos, hV_sub'⟩ :=
    exists_closedBall_subset_of_isCompact_subset_isOpen hK_cpt c.isOpen_V hK_sub
  have hV_sub : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2),
      closedBall (c.Φ w) δ_V ⊆ c.V := fun w hw ↦ hV_sub' (c.Φ w) ⟨w, hw, rfl⟩
  obtain ⟨γ₁, γ_star, C_bd, C_rad, hγs_pos, hγs_lt_γ₁, hγ₁_lt1, hCbd_pos, hCrad_pos, hrad⟩ :=
    chart_radial_M_holder hΩ_open hΩ_conv c hr_pos hr_lt hRh_lt hδV_pos hC2Φ hC3Φ hc_g hCg hKg
      hM₂ hMφ hlam hLam hΦ2 hΦ3 hV_sub
  let r₀ : ℝ := min (r / 4) (min (r / 8) (δ_V * c.L'))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₀_le_r4 : r₀ ≤ r / 4 := min_le_left _ _
  have hr₀_le_dmax : r₀ ≤ min (r / 8) (δ_V * c.L') := min_le_right _ _
  have hr₀_le_r8 : r₀ ≤ r / 8 := hr₀_le_dmax.trans (min_le_left _ _)
  let U_open : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    c.V ∩ c.Ψ ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀
  have hU_open : IsOpen U_open :=
    c.contDiffOn_Ψ.continuousOn.isOpen_inter_preimage c.isOpen_V isOpen_ball
  have hx₀_U : x₀ ∈ U_open := by
    refine ⟨c.center_mem_V, ?_⟩
    rw [mem_preimage, c.Ψ_center]
    exact mem_ball_self hr₀_pos
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 hU_open x₀ hx₀_U
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := half_pos hε_pos
  have h2ρ_sub : ball x₀ (2 * ρ) ⊆ U_open := by
    have : 2 * ρ = ε := by dsimp [ρ]; ring
    rw [this]; exact hε_sub
  have hγs_lt1 : γ_star < 1 := hγs_lt_γ₁.trans hγ₁_lt1
  let n_r : ℝ := ((m + 1 : ℕ) : ℝ)
  let C_chart : ℝ := n_r ^ 3 * (c.L' ^ 2 * (C_bd + C_rad) + 2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * r)
  have hCchart_pos : 0 < C_chart := by
    have h1 : 0 < n_r := Nat.cast_pos.2 (Nat.succ_pos m)
    have h2 : 0 < c.L' ^ 2 * (C_bd + C_rad) := by positivity
    have h3 : 0 ≤ 2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * r := by positivity
    dsimp [C_chart]
    exact mul_pos (pow_pos h1 3) (by linarith only [h2, h3])
  let C_amb : ℝ := C_chart * (c.L' / r) ^ γ_star
  have hCamb_pos : 0 < C_amb := by dsimp [C_amb]; positivity
  refine ⟨ρ, γ_star, C_amb, hρ_pos, hγs_pos, hγs_lt1, hCamb_pos, ?_⟩
  intro u φ g D1u D1φ D2u D2φ hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_b hD2u_b
    hφ_cont hφ_cd hφ_bdd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b hg_cd hg_bnd hg1 hg2 hdet
    hH_ell hbdry x hx_b hx_cl x_b hxb_b hxb_fr
  obtain ⟨hbd_M, hrad_M⟩ := hrad hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_b hD2u_b
    hφ_cont hφ_cd hφ_bdd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b hg_cd hg_bnd hg1 hg2 hdet
    hH_ell hbdry
  have hxU : x ∈ U_open := h2ρ_sub hx_b
  have hxbU : x_b ∈ U_open := h2ρ_sub hxb_b
  let y : EuclideanSpace ℝ (Fin (m + 1)) := c.Ψ x
  let z_b : EuclideanSpace ℝ (Fin (m + 1)) := c.Ψ x_b
  have hy_r₀ : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀ := hxU.2
  have hzb_r₀ : z_b ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀ := hxbU.2
  have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball (by linarith only [hr₀_le_r8, hr_pos, hr_cR]) hy_r₀
  have hzb_R : z_b ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball (by linarith only [hr₀_le_r8, hr_pos, hr_cR]) hzb_r₀
  have hΦy : c.Φ y = x := c.rightInvOn hxU.1
  have hΦzb : c.Φ z_b = x_b := c.rightInvOn hxbU.1
  have hy0_nn : 0 ≤ y 0 := (c.mem_closure_iff hy_R).1 (hΦy.symm ▸ hx_cl)
  have hzb0 : z_b 0 = 0 := (c.mem_frontier_iff hΩ_open hzb_R).1 (hΦzb.symm ▸ hxb_fr)
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  let z_y : EuclideanSpace ℝ (Fin (m + 1)) := y - y 0 • e₀
  obtain ⟨hzy0, hzy_dist_zb, hy0_le_dist⟩ := proj_zero_dist_le y z_b hzb0
  rw [abs_of_nonneg hy0_nn] at hy0_le_dist
  have hzy_norm : ‖z_y‖ ≤ ‖y‖ := by
    have h0 := (proj_zero_dist_le y 0 (by simp)).2.1
    simpa [dist_zero_right] using h0
  have hy_n_lt : ‖y‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hy_r₀
  have hzb_n_lt : ‖z_b‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hzb_r₀
  have hzy_r4 : z_y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 4) := by
    rw [mem_ball, dist_zero_right]; exact (hzy_norm.trans_lt hy_n_lt).trans_le hr₀_le_r4
  have hzy_r2 : z_y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) :=
    ball_subset_ball (by linarith only [hr_pos]) hzy_r4
  have hzb_r2 : z_b ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) :=
    ball_subset_ball (by linarith only [hr₀_le_r8, hr_pos]) hzb_r₀
  have hy0_lt_dmax : y 0 < min (r / 8) (δ_V * c.L') := by
    have h0 := (proj_zero_dist_le y 0 (by simp)).2.2
    rw [abs_of_nonneg hy0_nn, dist_zero_right] at h0
    exact (h0.trans_lt hy_n_lt).trans_le hr₀_le_dmax
  have hy_eq : y = z_y + y 0 • e₀ := by dsimp [z_y]; abel
  have hdist_yzb_lt : dist y z_b < r := by
    calc dist y z_b ≤ dist y 0 + dist 0 z_b := dist_triangle y 0 z_b
      _ = ‖y‖ + ‖z_b‖ := by rw [dist_zero_right, dist_zero_left]
      _ < r₀ + r₀ := add_lt_add hy_n_lt hzb_n_lt
      _ ≤ r / 8 + r / 8 := add_le_add hr₀_le_r8 hr₀_le_r8
      _ < r := by linarith only [hr_pos]
  have hratio_le1 : dist y z_b / r ≤ 1 := (div_le_one hr_pos).2 hdist_yzb_lt.le
  have hM_diff : ∀ p q : Fin (m + 1),
      |extChartHessian D2u c.Φ y p q - extChartHessian D2u c.Φ z_b p q| ≤
        (C_bd + C_rad) * (dist y z_b / r) ^ γ_star := fun p q ↦ by
    have hrad_pq : |extChartHessian D2u c.Φ y p q - extChartHessian D2u c.Φ z_y p q| ≤
        C_rad * (dist y z_b / r) ^ γ_star := by
      have h1 := hrad_M z_y hzy_r4 hzy0 (y 0) hy0_nn hy0_lt_dmax p q
      rw [← hy_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hy0_nn hr_pos.le)
          (div_le_div_of_nonneg_right hy0_le_dist hr_pos.le) hγs_pos.le) hCrad_pos.le)
    have hbd_pq : |extChartHessian D2u c.Φ z_y p q - extChartHessian D2u c.Φ z_b p q| ≤
        C_bd * (dist y z_b / r) ^ γ_star := by
      have h1 := hbd_M z_y hzy_r2 hzy0 z_b hzb_r2 hzb0 p q
      have h2 : (dist z_y z_b / r) ^ γ₁ ≤ (dist z_y z_b / r) ^ γ_star :=
        rpow_le_rpow_of_le_one (by positivity)
          ((div_le_one hr_pos).2 (hzy_dist_zb.trans hdist_yzb_lt.le)) hγs_pos hγs_lt_γ₁.le
      have h3 : (dist z_y z_b / r) ^ γ_star ≤ (dist y z_b / r) ^ γ_star :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hzy_dist_zb hr_pos.le)
          hγs_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hCbd_pos.le)
    calc |extChartHessian D2u c.Φ y p q - extChartHessian D2u c.Φ z_b p q|
        = |(extChartHessian D2u c.Φ y p q - extChartHessian D2u c.Φ z_y p q) +
            (extChartHessian D2u c.Φ z_y p q - extChartHessian D2u c.Φ z_b p q)| := by
              congr 1; ring
      _ ≤ |extChartHessian D2u c.Φ y p q - extChartHessian D2u c.Φ z_y p q| +
          |extChartHessian D2u c.Φ z_y p q - extChartHessian D2u c.Φ z_b p q| := abs_add_le _ _
      _ ≤ C_rad * (dist y z_b / r) ^ γ_star + C_bd * (dist y z_b / r) ^ γ_star :=
          add_le_add hrad_pq hbd_pq
      _ = (C_bd + C_rad) * (dist y z_b / r) ^ γ_star := by ring
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (ball_subset_ball (by linarith only [hr₀_le_r8, hr_pos]) hy_r₀)
  have hzb_cb : z_b ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (ball_subset_ball (by linarith only [hr₀_le_r8, hr_pos]) hzb_r₀)
  have hpb := norm_sub_D2u_le_of_extChartHessian c hr_cR hM₂ hLΨ (by positivity) hLipΨ hy_cb hzb_cb
    (by rw [hΦzb]; exact hD2u_b x_b (frontier_subset_closure hxb_fr)) hM_diff
  rw [hΦy, hΦzb] at hpb
  have hdist_rpow : dist y z_b ≤ r * (dist y z_b / r) ^ γ_star := by
    have h1 := le_rpow_of_le_one (div_nonneg dist_nonneg hr_pos.le) hratio_le1 hγs_pos hγs_lt1.le
    calc dist y z_b = r * (dist y z_b / r) := by field_simp [hr_pos.ne']
      _ ≤ r * (dist y z_b / r) ^ γ_star := mul_le_mul_of_nonneg_left h1 hr_pos.le
  have hlipΨ : LipschitzOnWith c.L'.toNNReal c.Ψ (ball x₀ (2 * ρ)) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun w hw ↦ (c.contDiffOn_Ψ.contDiffAt (c.isOpen_V.mem_nhds (h2ρ_sub hw).1)).differentiableAt
        (by norm_num))
      (fun w hw ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (c.norm_fderiv_Ψ_le w (h2ρ_sub hw).1).trans (Real.le_coe_toNNReal c.L'))
      (convex_ball x₀ (2 * ρ))
  have hdist_Ψ : dist y z_b ≤ c.L' * dist x x_b := by
    have h1 := hlipΨ.dist_le_mul x hx_b x_b hxb_b
    rwa [Real.coe_toNNReal c.L' hL'_pos.le] at h1
  calc ‖D2u x - D2u x_b‖
      ≤ n_r ^ 3 * (c.L' ^ 2 * ((C_bd + C_rad) * (dist y z_b / r) ^ γ_star) +
          2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * dist y z_b) := hpb
    _ ≤ n_r ^ 3 * (c.L' ^ 2 * ((C_bd + C_rad) * (dist y z_b / r) ^ γ_star) +
          2 * M₂ * c.L ^ 2 * c.L' * L_Ψ * (r * (dist y z_b / r) ^ γ_star)) := by
            have hcoeff : 0 ≤ 2 * M₂ * c.L ^ 2 * c.L' * L_Ψ := by positivity
            gcongr
    _ = C_chart * (dist y z_b / r) ^ γ_star := by dsimp [C_chart]; ring
    _ ≤ C_chart * (c.L' * dist x x_b / r) ^ γ_star := by
          gcongr
    _ = C_chart * ((c.L' / r) * dist x x_b) ^ γ_star := by congr 2; ring
    _ = C_chart * ((c.L' / r) ^ γ_star * (dist x x_b) ^ γ_star) := by
          rw [Real.mul_rpow (by positivity) dist_nonneg]
    _ = C_amb * (dist x x_b) ^ γ_star := by dsimp [C_amb]; ring

end SingleChartHolder

end TauCeti.PDE

end
