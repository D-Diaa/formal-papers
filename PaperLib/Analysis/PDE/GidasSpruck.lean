/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.LaneEmdenBootstrap
public import PaperLib.Analysis.Harmonic.KelvinTransform

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Gidas--Spruck / Chen--Li Liouville Theorem and Critical Talenti--Aubin Witnesses

This module proves the Gidas--Spruck / Chen--Li Liouville theorem for nonnegative classical
solutions of $-\Delta u = u^{\lambda}$ ($\lambda > 1$) on $\mathbb{R}^N$, together with
non-vacuity and sharpness witnesses, and re-exports the higher-order interior $C^{s,\beta}$
bootstrap and $C^s_{\mathrm{loc}}$ compactness theorem from
`PaperLib.Analysis.EllipticPDE.LaneEmdenBootstrap`.

1. **Translated Kelvin Transform (`TauCeti.PDE.kelvinAt`)**:
   Conformal Laplacian identity and Lane--Emden transformation law on spheres `sphere x₀ r`.
2. **Planar Superharmonic Liouville
   (`TauCeti.PDE.eq_const_of_laplacian_nonpos_of_bddBelow_fin_two`)**:
   Every $C^2$ superharmonic function on $\mathbb{R}^2$ bounded below is constant.
3. **Gidas--Spruck / Chen--Li Liouville (`TauCeti.PDE.eq_zero_of_neg_laplacian_eq_rpow`)**:
   Every nonnegative $C^2$ entire solution vanishes identically when $N = 2$ ($\lambda > 1$) or
   $N \ge 3$ and $1 < \lambda < \frac{N + 2}{N - 2}$ (via Newtonian barriers, Hopf's lemma, and
   moving spheres).
4. **Non-Vacuity and Sharpness Witnesses**:
   Zero solution, the critical Talenti--Aubin bubble `TauCeti.PDE.talentiAubin` on $\mathbb{R}^3$
   ($-\Delta u = 3 u^5$), its rescaling at $\lambda = 5 = \frac{3 + 2}{3 - 2}$
   (`TauCeti.PDE.not_eq_zero_of_neg_laplacian_eq_rpow_critical`), and an active compactness
   sequence witness (`TauCeti.PDE.exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow_witness`).

## Main declarations

* `TauCeti.PDE.kelvinAt`, `TauCeti.PDE.eq_const_of_laplacian_nonpos_of_bddBelow_fin_two`,
  `TauCeti.PDE.eq_zero_of_neg_laplacian_eq_rpow`,
  `TauCeti.PDE.talentiAubin`, `TauCeti.PDE.zero_solves_neg_laplacian_eq_rpow`,
  `TauCeti.PDE.not_eq_zero_of_neg_laplacian_eq_rpow_critical`,
  `TauCeti.PDE.exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow_witness`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Translated Kelvin Transform and Conformal Lane--Emden Identity -/

section KelvinAt

variable {N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The **translated and scaled Kelvin transform** of `u : E → ℝ` with respect to `sphere x₀ r`. -/
def kelvinAt (u : E → ℝ) (x₀ : E) (r : ℝ) (x : E) : ℝ :=
  InnerProductSpace.kelvinTransform (fun z ↦ u (x₀ + r • z)) (r⁻¹ • (x - x₀))

/-- Defining formula for `TauCeti.PDE.kelvinAt`. -/
theorem kelvinAt_def (u : E → ℝ) (x₀ : E) (r : ℝ) (x : E) :
    kelvinAt u x₀ r x =
      InnerProductSpace.kelvinTransform (fun z ↦ u (x₀ + r • z)) (r⁻¹ • (x - x₀)) := by
  rw [kelvinAt]

/-- At the inversion center `x = x₀`, `kelvinAt` evaluates to `0`. -/
@[simp, grind =]
theorem kelvinAt_self (u : E → ℝ) (x₀ : E) (r : ℝ) : kelvinAt u x₀ r x₀ = 0 := by
  simp [kelvinAt_def]

private lemma inversion_scaled_eq {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ x₀) :
    x₀ + r • EuclideanGeometry.inversion (0 : E) 1 (r⁻¹ • (x - x₀)) =
      x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
  have hdx : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  simp only [EuclideanGeometry.inversion, dist_zero_right, vadd_eq_add, vsub_eq_sub, sub_zero,
    add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), smul_smul]
  congr 2; field_simp

/-- Radial inversion formula for `kelvinAt` at `r > 0` and `x ≠ x₀`. -/
theorem kelvinAt_of_ne (u : E → ℝ) (x₀ : E) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ x₀) :
    kelvinAt u x₀ r x =
      (r / ‖x - x₀‖) ^ ((N : ℝ) - 2) * u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) := by
  have hy : r⁻¹ • (x - x₀) ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hx)
  have hnorm : ‖r⁻¹ • (x - x₀)‖ = ‖x - x₀‖ / r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
  have hpow : ‖r⁻¹ • (x - x₀)‖ ^ (2 - (Module.finrank ℝ E : ℝ)) =
      (r / ‖x - x₀‖) ^ ((N : ℝ) - 2) := by
    rw [hnorm, finrank_euclideanSpace_fin, show (2 : ℝ) - (N : ℝ) = -((N : ℝ) - 2) by ring,
      Real.rpow_neg (div_nonneg (norm_nonneg _) hr.le),
      ← Real.inv_rpow (div_nonneg (norm_nonneg _) hr.le), inv_div]
  have hpt : x₀ + r • ((‖r⁻¹ • (x - x₀)‖ ^ 2)⁻¹ • (r⁻¹ • (x - x₀))) =
      x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
    rw [hnorm, smul_smul, smul_smul, div_pow, inv_div]; congr 2; field_simp
  rw [kelvinAt_def, kelvinTransform_eq_smul_inv_norm_sq _ hy, smul_eq_mul, hpow, hpt]

/-- On the inversion sphere `‖x - x₀‖ = r` (`r > 0`), `kelvinAt u x₀ r x = u x`. -/
@[simp, grind =]
theorem kelvinAt_of_dist_eq (u : E → ℝ) (x₀ : E) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : ‖x - x₀‖ = r) : kelvinAt u x₀ r x = u x := by
  have hxne : x ≠ x₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith
  rw [kelvinAt_of_ne u x₀ hr hxne, hx, div_self hr.ne', Real.one_rpow, one_mul,
    sq, div_self (mul_ne_zero hr.ne' hr.ne'), one_smul, add_sub_cancel]

/-- Smoothness of `kelvinAt u x₀ r` at `x ≠ x₀` (`r > 0`). -/
theorem contDiffAt_kelvinAt {u : E → ℝ} {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ x₀)
    (hu : ContDiffAt ℝ 2 u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀))) :
    ContDiffAt ℝ 2 (kelvinAt u x₀ r) x := by
  have hy : r⁻¹ • (x - x₀) ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hx)
  have hv : ContDiffAt ℝ 2 (fun z : E ↦ u (x₀ + r • z))
      (EuclideanGeometry.inversion (0 : E) 1 (r⁻¹ • (x - x₀))) :=
    (inversion_scaled_eq hr hx ▸ hu).comp (EuclideanGeometry.inversion (0 : E) 1 (r⁻¹ • (x - x₀)))
      (contDiff_const.add (contDiff_id.const_smul r)).contDiffAt
  exact (InnerProductSpace.ContDiffAt.kelvinTransform hy hv).comp x
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contDiffAt

/-- Conformal Laplacian identity for the translated and scaled Kelvin transform `kelvinAt`. -/
theorem laplacian_kelvinAt {u : E → ℝ} {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ x₀)
    (hu : ContDiffAt ℝ 2 u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀))) :
    Δ (kelvinAt u x₀ r) x =
      (r / ‖x - x₀‖) ^ ((N : ℝ) + 2) * Δ u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) := by
  set v : E → ℝ := fun z ↦ u (x₀ + r • z); set w : E → ℝ := InnerProductSpace.kelvinTransform v
  set y : E := r⁻¹ • (x - x₀)
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hx)
  have hnorm : ‖y‖ = ‖x - x₀‖ / r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
  have hι := inversion_scaled_eq hr hx
  have hv_cd : ContDiffAt ℝ 2 v (EuclideanGeometry.inversion (0 : E) 1 y) :=
    (hι ▸ hu).comp (EuclideanGeometry.inversion (0 : E) 1 y)
      (contDiff_const.add (contDiff_id.const_smul r)).contDiffAt
  have hfun : kelvinAt u x₀ r = fun z ↦ (fun t ↦ w (r⁻¹ • t)) (z + (-x₀)) := by
    ext z; simp [kelvinAt_def, w, v, sub_eq_add_neg]
  have hΔv : Δ v (EuclideanGeometry.inversion (0 : E) 1 y) =
      r ^ 2 * Δ u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) := by
    have hv_eq : v = fun z ↦ (fun t ↦ u (r • t + x₀)) z := by ext z; simp [v, add_comm]
    rw [hv_eq, congrFun (TauCeti.laplacian_comp_smul_right r (fun t ↦ u (t + x₀))) _,
      congrFun (TauCeti.laplacian_comp_add_right u x₀) _, smul_eq_mul, add_comm _ x₀, hι]
  rw [hfun, congrFun (TauCeti.laplacian_comp_add_right (fun t ↦ w (r⁻¹ • t)) (-x₀)) x,
    ← sub_eq_add_neg, congrFun (TauCeti.laplacian_comp_smul_right r⁻¹ w) (x - x₀),
    smul_eq_mul, ContDiffAt.laplacian_kelvinTransform hy hv_cd, smul_eq_mul, hΔv,
    finrank_euclideanSpace_fin, hnorm, Real.rpow_neg (div_nonneg (norm_nonneg _) hr.le),
    ← Real.inv_rpow (div_nonneg (norm_nonneg _) hr.le), inv_div]
  have hsq : (r⁻¹) ^ 2 * r ^ 2 = 1 := by field_simp
  calc (r⁻¹) ^ 2 * ((r / ‖x - x₀‖) ^ ((N : ℝ) + 2) *
        (r ^ 2 * Δ u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀))))
      = ((r⁻¹) ^ 2 * r ^ 2) * (r / ‖x - x₀‖) ^ ((N : ℝ) + 2) *
          Δ u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) := by ring
    _ = _ := by rw [hsq, one_mul]

/-- Conformal Lane--Emden PDE identity for `kelvinAt`. -/
theorem neg_laplacian_kelvinAt_eq_rpow {u : E → ℝ} {x₀ x : E} {r lam : ℝ} (hr : 0 < r)
    (hx : x ≠ x₀) (hu_cd : ContDiffAt ℝ 2 u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)))
    (hu_nn : 0 ≤ u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)))
    (hpde : -Δ u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) =
      u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) ^ lam) :
    -Δ (kelvinAt u x₀ r) x =
      (r / ‖x - x₀‖) ^ ((N : ℝ) + 2 - lam * ((N : ℝ) - 2)) * (kelvinAt u x₀ r x) ^ lam := by
  have hq : 0 < r / ‖x - x₀‖ := div_pos hr (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  rw [laplacian_kelvinAt hr hx hu_cd, ← mul_neg, hpde, kelvinAt_of_ne u x₀ hr hx,
    Real.mul_rpow (Real.rpow_nonneg hq.le _) hu_nn, ← Real.rpow_mul hq.le]
  have hexp : ((N : ℝ) + 2 - lam * ((N : ℝ) - 2)) + ((N : ℝ) - 2) * lam = (N : ℝ) + 2 := by ring
  calc (r / ‖x - x₀‖) ^ ((N : ℝ) + 2) * u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) ^ lam
      = ((r / ‖x - x₀‖) ^ ((N : ℝ) + 2 - lam * ((N : ℝ) - 2)) *
          (r / ‖x - x₀‖) ^ (((N : ℝ) - 2) * lam)) *
          u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) ^ lam := by rw [← Real.rpow_add hq, hexp]
    _ = _ := by ring

end KelvinAt

/-! ### 2. Planar Superharmonic Liouville and Moving-Spheres Liouville Theorem -/

section PlanarSuperharmonic

/-- **Planar superharmonic Liouville theorem**: any `C²` superharmonic function (`Δ u ≤ 0`) on
`EuclideanSpace ℝ (Fin 2)` that is bounded below is constant. -/
theorem eq_const_of_laplacian_nonpos_of_bddBelow_fin_two
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hΔ : ∀ x, Δ u x ≤ 0) (hbdd : BddBelow (Set.range u)) (x y : EuclideanSpace ℝ (Fin 2)) :
    u x = u y := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨μ, hμ⟩ := hbdd; have hμ_le : ∀ z : E, μ ≤ u z := fun z ↦ hμ ⟨z, rfl⟩
  have hS₁_ne : (sphere (0 : E) 1).Nonempty := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0⟩
  obtain ⟨w₀, _, hw₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hS₁_ne hu.continuous.continuousOn
  have hsub : ∀ z : E, 1 < ‖z‖ → ∀ δ > 0, u w₀ ≤ u z + δ * Real.log ‖z‖ := fun z hz1 δ hδ ↦ by
    set R : ℝ := max (‖z‖ + 1) (Real.exp ((u w₀ - μ) / δ) + 1)
    have hRz : ‖z‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hRe : Real.exp ((u w₀ - μ) / δ) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hlog_ge : 0 ≤ μ - u w₀ + δ * Real.log R := by
      have := (div_lt_iff₀' hδ).mp
        ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hRe)).mpr hRe)
      linarith
    set K : Set E := closedBall (0 : E) R \ ball (0 : E) 1
    set φ : E → ℝ := fun w ↦ u w - u w₀ + δ * Real.log ‖w‖
    have hK_ne0 : ∀ w ∈ K, w ≠ 0 := fun w hw ↦ norm_pos_iff.mp <| by
      have hw1 : 1 ≤ ‖w‖ := by simpa [K, Set.mem_sdiff, mem_ball, dist_zero_right] using hw.2
      linarith
    have hφ_cont : ContinuousOn φ K := ((hu.continuous.sub continuous_const).continuousOn).add
      ((continuousOn_const (c := δ)).mul ((continuous_norm.continuousOn).log fun w hw ↦
        norm_ne_zero_iff.mpr (hK_ne0 w hw)))
    have hφ_lap : ∀ ⦃w⦄, w ∈ interior K → Δ φ w ≤ 0 := fun w hw ↦ by
      have hw0 := hK_ne0 w (interior_subset hw)
      have hlog : ContDiffAt ℝ 2 (fun t : E ↦ Real.log ‖t‖) w :=
        (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw0)).comp w (contDiffAt_norm ℝ hw0)
      have hlog_Δ : Δ (fun t : E ↦ Real.log ‖t‖) w = 0 := by
        rw [TauCeti.laplacian_log_norm_of_ne hw0, finrank_euclideanSpace_fin]; norm_num
      have hu_sub : ContDiffAt ℝ 2 (u - fun _ : E ↦ u w₀) w := hu.contDiffAt.sub contDiffAt_const
      rw [show φ = (u - fun _ : E ↦ u w₀) + fun t : E ↦ δ • Real.log ‖t‖ from rfl,
        hu_sub.laplacian_add (hlog.const_smul δ), hu.contDiffAt.laplacian_sub contDiffAt_const,
        laplacian_const, Pi.zero_apply, sub_zero,
        show (fun t : E ↦ δ • Real.log ‖t‖) = δ • fun t : E ↦ Real.log ‖t‖ from rfl,
        laplacian_smul δ hlog, hlog_Δ, smul_zero, add_zero]
      exact hΔ w
    have hφ_bdry : ∀ ⦃w⦄, w ∈ frontier K → 0 ≤ φ w := fun w hw ↦ by
      rcases TauCeti.frontier_closedBall_sdiff_ball_subset (0 : E) 1 R hw with hR' | h1
      · simp only [φ, mem_sphere_zero_iff_norm.mp hR']; linarith [hμ_le w]
      · simp only [φ, mem_sphere_zero_iff_norm.mp h1, Real.log_one, mul_zero, add_zero, sub_nonneg]
        exact hw₀_min h1
    have hge := TauCeti.ge_of_laplacian_nonpos_ge_frontier
      ((isCompact_closedBall 0 R).diff isOpen_ball) hφ_cont
      (fun w hw ↦ (hu.contDiffAt.sub contDiffAt_const).add
        (((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 (hK_ne0 w (interior_subset hw)))).comp w
          (contDiffAt_norm ℝ (hK_ne0 w (interior_subset hw)))).const_smul δ))
      hφ_lap hφ_bdry
      ⟨mem_closedBall_zero_iff.mpr hRz.le, by simpa [K, mem_ball, dist_zero_right] using hz1.le⟩
    linarith
  have hglobal : ∀ z : E, u w₀ ≤ u z := fun z ↦ by
    rcases le_or_gt ‖z‖ 1 with hz1 | hz1
    · exact TauCeti.ge_of_laplacian_nonpos_ge_frontier (isCompact_closedBall (0 : E) 1)
        hu.continuous.continuousOn (fun _ _ ↦ hu.contDiffAt) (fun w _ ↦ hΔ w)
        (fun w hw ↦ hw₀_min ((frontier_closedBall (0 : E) one_ne_zero) ▸ hw))
        (mem_closedBall_zero_iff.mpr hz1)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlogz : 0 < Real.log ‖z‖ := Real.log_pos hz1
      simpa [div_mul_cancel₀ _ hlogz.ne'] using hsub z hz1 (ε / Real.log ‖z‖) (div_pos hε hlogz)
  have hconst := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn isOpen_univ (mem_univ w₀)
    isPreconnected_univ (fun _ _ ↦ hu.contDiffAt) (fun z _ ↦ hΔ z) (fun z _ ↦ hglobal z)
  exact (hconst (mem_univ x)).trans (hconst (mem_univ y)).symm

end PlanarSuperharmonic

section MovingSpheres

private lemma interior_closedBall_sdiff_ball_gt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ x : E} {R₀ R : ℝ} (hR₀ : 0 < R₀)
    (hx : x ∈ interior (closedBall x₀ R \ ball x₀ R₀)) : R₀ < ‖x - x₀‖ := by
  have hx_ge : R₀ ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using (interior_subset hx).2
  refine lt_of_le_of_ne hx_ge fun h_eq ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set t : ℝ := 1 - min (1 / 2) (δ / (2 * R₀))
  have ht0 : 0 < t := by dsimp [t]; linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * R₀))]
  have ht1 : t < 1 := by
    have : 0 < min (1 / 2 : ℝ) (δ / (2 * R₀)) := lt_min (by norm_num) (by positivity)
    dsimp [t]; linarith
  have hdist_yx : dist (x₀ + t • (x - x₀)) x < δ := by
    rw [dist_eq_norm, show x₀ + t • (x - x₀) - x = (t - 1) • (x - x₀) by module,
      norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr ht1.le), neg_sub, ← h_eq]
    have h1t : 1 - t ≤ δ / (2 * R₀) := by
      dsimp [t]; linarith [min_le_right (1 / 2 : ℝ) (δ / (2 * R₀))]
    calc (1 - t) * R₀ ≤ (δ / (2 * R₀)) * R₀ := mul_le_mul_of_nonneg_right h1t hR₀.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hy_in : x₀ + t • (x - x₀) ∈ ball x₀ R₀ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, ← h_eq]
    exact mul_lt_of_lt_one_left hR₀ ht1
  exact (interior_subset (hball hdist_yx)).2 hy_in

private lemma exterior_newtonian_lower_bound {N : ℕ} (hN : 3 ≤ N)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R₀ c₀ : ℝ} (hR₀ : 0 < R₀) (hc₀ : 0 ≤ c₀)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hcont : ContinuousOn f {x | R₀ ≤ ‖x - x₀‖})
    (hcd : ∀ x, R₀ < ‖x - x₀‖ → ContDiffAt ℝ 2 f x) (hlap : ∀ x, R₀ < ‖x - x₀‖ → Δ f x ≤ 0)
    (hnn : ∀ x, R₀ ≤ ‖x - x₀‖ → 0 ≤ f x) (hsph : ∀ x ∈ sphere x₀ R₀, c₀ ≤ f x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : R₀ ≤ ‖x - x₀‖) :
    c₀ * (R₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) ≤ f x := by
  let E := EuclideanSpace ℝ (Fin N); have hN_pos : 0 < N := by omega
  let _ : Nontrivial E := ⟨EuclideanSpace.single ⟨0, hN_pos⟩ 1, 0, fun h ↦ by
    have := congrArg (fun v : E ↦ v ⟨0, hN_pos⟩) h; norm_num at this⟩
  set q : ℝ := (N : ℝ) - 2
  have hq : 0 < q := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hx_pos : 0 < ‖x - x₀‖ := hR₀.trans_le hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : Tendsto (fun R : ℝ ↦ c₀ * (R₀ / R) ^ q) atTop (𝓝 0) := by
    have hrpow := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp
      (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul R₀ :
        Tendsto (fun R : ℝ ↦ R₀ / R) atTop (𝓝 0))
    rw [Real.zero_rpow hq.ne'] at hrpow; simpa using hrpow.const_mul c₀
  obtain ⟨R_big, hR_big⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  set R : ℝ := max (‖x - x₀‖ + 1) (max R_big (R₀ + 1))
  have hRx : ‖x - x₀‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hRR₀ : R₀ < R := lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  have hR_eps : c₀ * (R₀ / R) ^ q < ε := hR_big R ((le_max_left _ _).trans (le_max_right _ _))
  have hR_pos : 0 < R := hR₀.trans hRR₀
  set K : Set E := closedBall x₀ R \ ball x₀ R₀
  have hK_sub : K ⊆ {y : E | R₀ ≤ ‖y - x₀‖} := fun y hy ↦ by
    simpa [K, Set.mem_sdiff, mem_ball, dist_eq_norm] using hy.2
  set g : E → ℝ := fun y ↦ f y - c₀ * R₀ ^ q * ‖y - x₀‖ ^ (2 - (N : ℝ)) + c₀ * (R₀ / R) ^ q
  have hg_cont : ContinuousOn g K :=
    ((hcont.mono hK_sub).sub (continuousOn_const.mul
      ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.rpow
        continuousOn_const fun y hy ↦ Or.inl (hR₀.trans_le (hK_sub hy)).ne'))).add
      continuousOn_const
  have hpow_eq : ∀ {r : ℝ}, 0 < r → R₀ ^ q * r ^ (2 - (N : ℝ)) = (R₀ / r) ^ q := fun {r} hr ↦ by
    rw [show (2 : ℝ) - (N : ℝ) = -q by simp [q], Real.rpow_neg hr.le,
      Real.div_rpow hR₀.le hr.le, div_eq_mul_inv]
  have hg_cd : ∀ ⦃y⦄, y ∈ interior K → ContDiffAt ℝ 2 g y := fun y hy ↦ by
    have hyR₀ := interior_closedBall_sdiff_ball_gt hR₀ hy
    have hy_ne : y - x₀ ≠ 0 := norm_pos_iff.mp (hR₀.trans hyR₀)
    have hpow : ContDiffAt ℝ 2 (fun z : E ↦ ‖z - x₀‖ ^ (2 - (N : ℝ))) y :=
      ((contDiffAt_norm ℝ hy_ne).comp y
        (contDiff_id.sub contDiff_const).contDiffAt).rpow_const_of_ne (by simpa using hy_ne)
    exact ((hcd y hyR₀).sub (hpow.const_smul (c₀ * R₀ ^ q))).add contDiffAt_const
  have hg_lap : ∀ ⦃y⦄, y ∈ interior K → Δ g y ≤ 0 := fun y hy ↦ by
    have hyR₀ := interior_closedBall_sdiff_ball_gt hR₀ hy
    have hy_ne : y - x₀ ≠ 0 := norm_pos_iff.mp (hR₀.trans hyR₀)
    have hpow : ContDiffAt ℝ 2 (fun z : E ↦ ‖z - x₀‖ ^ (2 - (N : ℝ))) y :=
      ((contDiffAt_norm ℝ hy_ne).comp y
        (contDiff_id.sub contDiff_const).contDiffAt).rpow_const_of_ne (by simpa using hy_ne)
    have hΔpow : Δ (fun z : E ↦ ‖z - x₀‖ ^ (2 - (N : ℝ))) y = 0 := by
      have h1 := congrFun
        (TauCeti.laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ (2 - (N : ℝ))) (-x₀)) y
      simp only [← sub_eq_add_neg] at h1
      rw [h1, TauCeti.laplacian_norm_rpow_of_ne (2 - (N : ℝ)) hy_ne, finrank_euclideanSpace_fin]
      ring
    have hg_eq : g = (f - fun z : E ↦ (c₀ * R₀ ^ q) • ‖z - x₀‖ ^ (2 - (N : ℝ))) +
        fun _ ↦ c₀ * (R₀ / R) ^ q := rfl
    have hsub_cd : ContDiffAt ℝ 2 (f - fun z : E ↦ (c₀ * R₀ ^ q) • ‖z - x₀‖ ^ (2 - (N : ℝ))) y :=
      (hcd y hyR₀).sub (hpow.const_smul _)
    rw [hg_eq, hsub_cd.laplacian_add contDiffAt_const, laplacian_const, Pi.zero_apply, add_zero,
      (hcd y hyR₀).laplacian_sub (hpow.const_smul _),
      show (fun z : E ↦ (c₀ * R₀ ^ q) • ‖z - x₀‖ ^ (2 - (N : ℝ))) =
        (c₀ * R₀ ^ q) • fun z : E ↦ ‖z - x₀‖ ^ (2 - (N : ℝ)) from rfl,
      laplacian_smul _ hpow, hΔpow, smul_zero, sub_zero]
    exact hlap y hyR₀
  have hg_bdry : ∀ ⦃y⦄, y ∈ frontier K → 0 ≤ g y := fun y hy ↦ by
    rcases TauCeti.frontier_closedBall_sdiff_ball_subset x₀ R₀ R hy with hR_sph | hR₀_sph
    · have hyR : ‖y - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hR_sph
      simp only [g, hyR, hpow_eq hR_pos, mul_assoc]; linarith [hnn y (hyR ▸ hRR₀.le)]
    · have hyR₀ : ‖y - x₀‖ = R₀ := by simpa [mem_sphere, dist_eq_norm] using hR₀_sph
      dsimp only [g]; rw [hyR₀, mul_assoc, hpow_eq hR₀, div_self hR₀.ne', Real.one_rpow, mul_one]
      have : 0 ≤ c₀ * (R₀ / R) ^ q := by positivity
      linarith [hsph y hR₀_sph]
  have hge := TauCeti.ge_of_laplacian_nonpos_ge_frontier
    ((isCompact_closedBall x₀ R).diff isOpen_ball) hg_cont hg_cd hg_lap hg_bdry
    ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hRx.le),
      by simpa [mem_ball, dist_eq_norm] using hx⟩
  dsimp only [g] at hge
  rw [mul_assoc, hpow_eq hx_pos] at hge; linarith

private lemma exists_pos_kelvinAt_le_small_radius {N : ℕ} (hN : 3 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hΔ : ∀ x, Δ u x ≤ 0) (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ r₁ > 0, ∀ r ∈ Set.Ioc 0 r₁, ∀ x : EuclideanSpace ℝ (Fin N),
      r ≤ ‖x - x₀‖ → kelvinAt u x₀ r x ≤ u x := by
  let E := EuclideanSpace ℝ (Fin N); have hN_pos : 0 < N := by omega
  set β : ℝ := ((N : ℝ) - 2) / 2
  have hβ : 0 < β := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [β]; linarith
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    (hu_cd.continuous_fderiv (by norm_num)).norm.continuousOn
  have hM₁_le : ∀ y ∈ closedBall x₀ 1, ‖fderiv ℝ u y‖ ≤ M₁ := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM₁ y hy
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁_le x₀ (mem_closedBall_self zero_le_one))
  obtain ⟨δ₀, hδ₀, hδ₀_u⟩ := Metric.continuousAt_iff.mp hu_cd.continuous.continuousAt
    (u x₀ / 2) (half_pos (hu_pos x₀))
  set r₀ : ℝ := min (min 1 (δ₀ / 2)) (β * (u x₀ / 2) / (M₁ + 1))
  have hr₀ : 0 < r₀ := lt_min (lt_min one_pos (half_pos hδ₀))
    (div_pos (mul_pos hβ (half_pos (hu_pos x₀))) (by positivity))
  have hmono_ray : ∀ θ : E, ‖θ‖ = 1 → ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ → s₂ ≤ r₀ →
      s₁ ^ β * u (x₀ + s₁ • θ) ≤ s₂ ^ β * u (x₀ + s₂ • θ) := fun θ hθ s₁ s₂ hs₁ hs₁₂ hs₂r₀ ↦ by
    set φ : ℝ → ℝ := fun t ↦ t ^ β * u (x₀ + t • θ)
    have hcont : ContinuousOn φ (Icc s₁ s₂) :=
      (continuousOn_id.rpow continuousOn_const fun t (ht : t ∈ Icc s₁ s₂) ↦
        Or.inl (hs₁.trans_le ht.1).ne').mul (hu_cd.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hhasd : ∀ t : ℝ, 0 < t → HasDerivAt φ
        ((β * t ^ (β - 1)) * u (x₀ + t • θ) + t ^ β * fderiv ℝ u (x₀ + t • θ) θ) t := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul
        ((hu_cd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
          (by simpa using ((hasDerivAt_id t).smul_const θ).const_add x₀))
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂) hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      ⟨le_rfl, hs₁₂⟩ ⟨hs₁₂, le_rfl⟩ hs₁₂
    · have ht' : t ∈ Ioo s₁ s₂ := by rwa [interior_Icc] at ht
      exact (hhasd t (hs₁.trans ht'.1)).differentiableAt.differentiableWithinAt
    · have ht' : t ∈ Ioo s₁ s₂ := by rwa [interior_Icc] at ht
      have ht_pos : 0 < t := hs₁.trans ht'.1; have ht_r₀ : t ≤ r₀ := ht'.2.le.trans hs₂r₀
      rw [(hhasd t ht_pos).deriv]
      have hdist_x₀ : dist (x₀ + t • θ) x₀ < δ₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
          hθ, mul_one]
        have hle_r : r₀ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
      have hu_lb : u x₀ / 2 ≤ u (x₀ + t • θ) := by
        have := hδ₀_u hdist_x₀; rw [Real.dist_eq, abs_lt] at this; linarith
      have hDf_bd : |fderiv ℝ u (x₀ + t • θ) θ| ≤ M₁ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ u (x₀ + t • θ)).le_opNorm θ).trans (by
          rw [hθ, mul_one]; refine hM₁_le _ (mem_closedBall.mpr ?_)
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
            hθ, mul_one]
          exact ht_r₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
      have ht_bd : t * M₁ ≤ β * (u x₀ / 2) := by
        have htm : t * (M₁ + 1) ≤ β * (u x₀ / 2) :=
          (le_div_iff₀ (by positivity)).mp (ht_r₀.trans (min_le_right _ _))
        nlinarith [ht_pos.le]
      have hpow_eq : t ^ β = t ^ (β - 1) * t := by rw [← Real.rpow_add_one ht_pos.ne']; ring_nf
      rw [show β * t ^ (β - 1) * u (x₀ + t • θ) + t ^ β * fderiv ℝ u (x₀ + t • θ) θ =
        t ^ (β - 1) * (β * u (x₀ + t • θ) + t * fderiv ℝ u (x₀ + t • θ) θ) by rw [hpow_eq]; ring]
      exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) <| by
        nlinarith [(abs_le.mp hDf_bd).1, mul_le_mul_of_nonneg_left hu_lb hβ.le,
          mul_le_mul_of_nonneg_left (abs_le.mp hDf_bd).1 ht_pos.le]
  have hS₀_ne : (sphere x₀ r₀).Nonempty := ⟨x₀ + r₀ • EuclideanSpace.single ⟨0, hN_pos⟩ 1, by
    simp [norm_smul, Real.norm_of_nonneg hr₀.le, PiLp.norm_single]⟩
  obtain ⟨z_min, _, hz_min_is⟩ :=
    (isCompact_sphere x₀ r₀).exists_isMinOn hS₀_ne hu_cd.continuous.continuousOn
  set m₀ : ℝ := u z_min; have hm₀ : 0 < m₀ := hu_pos z_min
  have hext : ∀ x : E, r₀ ≤ ‖x - x₀‖ → m₀ * (r₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) ≤ u x := fun x hx ↦
    exterior_newtonian_lower_bound hN hr₀ hm₀.le hu_cd.continuous.continuousOn
      (fun _ _ ↦ hu_cd.contDiffAt) (fun y _ ↦ hΔ y) (fun y _ ↦ (hu_pos y).le)
      (fun y hy ↦ hz_min_is hy) hx
  obtain ⟨z_max, _, hz_max_is⟩ := (isCompact_closedBall x₀ r₀).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hr₀.le⟩ hu_cd.continuous.continuousOn
  set M₀ : ℝ := u z_max; have hM₀ : 0 < M₀ := hu_pos z_max
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set r₁ : ℝ := r₀ * min 1 ((m₀ / M₀) ^ ((1 : ℝ) / ((N : ℝ) - 2)))
  have hr₁ : 0 < r₁ := mul_pos hr₀ (lt_min one_pos (Real.rpow_pos_of_pos (div_pos hm₀ hM₀) _))
  have hr₁_ratio : M₀ * (r₁ / r₀) ^ ((N : ℝ) - 2) ≤ m₀ := by
    have hdiv : r₁ / r₀ ≤ (m₀ / M₀) ^ ((1 : ℝ) / ((N : ℝ) - 2)) := by
      rw [mul_div_cancel_left₀ _ hr₀.ne']; exact min_le_right _ _
    have hpow : (r₁ / r₀) ^ ((N : ℝ) - 2) ≤ m₀ / M₀ :=
      (Real.rpow_le_rpow (div_nonneg hr₁.le hr₀.le) hdiv hN2.le).trans_eq (by
        rw [← Real.rpow_mul (div_nonneg hm₀.le hM₀.le), one_div_mul_cancel hN2.ne', Real.rpow_one])
    calc M₀ * (r₁ / r₀) ^ ((N : ℝ) - 2) ≤ M₀ * (m₀ / M₀) := mul_le_mul_of_nonneg_left hpow hM₀.le
      _ = m₀ := mul_div_cancel₀ _ hM₀.ne'
  refine ⟨r₁, hr₁, fun r hr x hx ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_r₀ : r ≤ r₀ := hr.2.trans (mul_le_of_le_one_right hr₀.le (min_le_left _ _))
  have hdx_pos : 0 < ‖x - x₀‖ := hr_pos.trans_le hx
  have hx_ne : x ≠ x₀ := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdx_pos; exact lt_irrefl _ hdx_pos
  rcases le_or_gt ‖x - x₀‖ r₀ with hx_le | hx_gt
  · set ρ : ℝ := ‖x - x₀‖; set θ : E := ρ⁻¹ • (x - x₀)
    have hθ : ‖θ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdx_pos.le),
        ← show ρ = ‖x - x₀‖ from rfl, inv_mul_cancel₀ hdx_pos.ne']
    have hmono := hmono_ray θ hθ (div_pos (sq_pos_of_pos hr_pos) hdx_pos)
      (by rw [div_le_iff₀ hdx_pos, ← sq]; exact pow_le_pow_left₀ hr_pos.le hx 2) hx_le
    rw [show x₀ + (r ^ 2 / ρ) • θ = x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) by
        dsimp only [θ]; rw [smul_smul]; congr 2; rw [sq]; ring,
      show x₀ + ρ • θ = x by
        dsimp only [θ]
        rw [smul_smul, mul_inv_cancel₀ hdx_pos.ne', one_smul, add_sub_cancel]] at hmono
    have hpow_rel : (r / ρ) ^ ((N : ℝ) - 2) = (r ^ 2 / ρ) ^ β * ρ ^ (-β) := by
      rw [show (N : ℝ) - 2 = 2 * β by simp [β]; ring,
        Real.rpow_mul (div_nonneg hr_pos.le hdx_pos.le),
        show (r / ρ) ^ (2 : ℝ) = (r ^ 2 / ρ) / ρ by rw [Real.rpow_two, div_pow]; ring,
        Real.div_rpow (div_nonneg (sq_nonneg r) hdx_pos.le) hdx_pos.le,
        Real.rpow_neg hdx_pos.le, div_eq_mul_inv]
    rw [kelvinAt_of_ne u x₀ hr_pos hx_ne, hpow_rel]
    calc (r ^ 2 / ρ) ^ β * ρ ^ (-β) * u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀))
        = ρ ^ (-β) * ((r ^ 2 / ρ) ^ β * u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀))) := by ring
      _ ≤ ρ ^ (-β) * (ρ ^ β * u x) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hdx_pos.le _)
      _ = u x := by
          rw [← mul_assoc, ← Real.rpow_add hdx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  · have hinv_mem : x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) ∈ closedBall x₀ r₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, sq ‖x - x₀‖,
        mul_div_mul_right _ _ hdx_pos.ne', div_le_iff₀ hdx_pos]
      nlinarith
    have hM₀_inv : u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) ≤ M₀ := hz_max_is hinv_mem
    rw [kelvinAt_of_ne u x₀ hr_pos hx_ne,
      show r / ‖x - x₀‖ = (r / r₀) * (r₀ / ‖x - x₀‖) by field_simp,
      Real.mul_rpow (div_nonneg hr_pos.le hr₀.le) (div_nonneg hr₀.le hdx_pos.le)]
    calc (r / r₀) ^ ((N : ℝ) - 2) * (r₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) *
          u (x₀ + (r ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀))
        ≤ (M₀ * (r / r₀) ^ ((N : ℝ) - 2)) * (r₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) := by
          have h1 := mul_le_mul_of_nonneg_left hM₀_inv (by positivity :
            0 ≤ (r / r₀) ^ ((N : ℝ) - 2) * (r₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2))
          nlinarith
      _ ≤ (M₀ * (r₁ / r₀) ^ ((N : ℝ) - 2)) * (r₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) := by
          gcongr; exact hr.2
      _ ≤ m₀ * (r₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) := by gcongr
      _ ≤ u x := hext x hx_gt.le

private lemma laplacian_sub_kelvinAt_formula {N : ℕ} {lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hpde : ∀ x, -Δ u x = u x ^ lam) {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin N)} (hx : r < ‖x - x₀‖) :
    Δ (fun y ↦ u y - kelvinAt u x₀ r y) x =
      (r / ‖x - x₀‖) ^ ((N : ℝ) + 2 - lam * ((N : ℝ) - 2)) * kelvinAt u x₀ r x ^ lam -
        u x ^ lam := by
  have hx_ne : x ≠ x₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith
  rw [show (fun y ↦ u y - kelvinAt u x₀ r y) = u - kelvinAt u x₀ r from rfl,
    hu_cd.contDiffAt.laplacian_sub (contDiffAt_kelvinAt hr hx_ne hu_cd.contDiffAt)]
  have hk := neg_laplacian_kelvinAt_eq_rpow hr hx_ne hu_cd.contDiffAt (hu_pos _).le (hpde _)
  linarith [hpde x]

private lemma laplacian_sub_kelvinAt_nonpos {N : ℕ} (hN : 3 ≤ N) {lam : ℝ} (hlam : 1 < lam)
    (hsub : lam < ((N : ℝ) + 2) / ((N : ℝ) - 2)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x) (hpde : ∀ x, -Δ u x = u x ^ lam)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hle : ∀ x, r ≤ ‖x - x₀‖ → kelvinAt u x₀ r x ≤ u x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : r < ‖x - x₀‖) :
    Δ (fun y ↦ u y - kelvinAt u x₀ r y) x ≤ 0 := by
  have hx_ne : x ≠ x₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith
  have hτ_nn : 0 ≤ (N : ℝ) + 2 - lam * ((N : ℝ) - 2) := by
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [(lt_div_iff₀ hN2).mp hsub]
  have hratio1 := Real.rpow_le_one (div_nonneg hr.le (hr.trans hx).le)
    ((div_le_one (hr.trans hx)).mpr hx.le) hτ_nn
  have hk_nn : 0 ≤ kelvinAt u x₀ r x := by
    rw [kelvinAt_of_ne u x₀ hr hx_ne]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg hr.le (hr.trans hx).le) _) (hu_pos _).le
  have hk_lam := Real.rpow_le_rpow hk_nn (hle x hx.le) (zero_le_one.trans hlam.le)
  rw [laplacian_sub_kelvinAt_formula hu_cd hu_pos hpde hr hx]
  nlinarith [Real.rpow_nonneg hk_nn lam]

private lemma kelvinAt_strict_gt_exterior {N : ℕ} (hN : 3 ≤ N) {lam : ℝ}
    (hsub : lam < ((N : ℝ) + 2) / ((N : ℝ) - 2)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x) (hpde : ∀ x, -Δ u x = u x ^ lam)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hle : ∀ x, r ≤ ‖x - x₀‖ → kelvinAt u x₀ r x ≤ u x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : r < ‖x - x₀‖) : kelvinAt u x₀ r x < u x := by
  refine lt_of_le_of_ne (hle x hx.le) fun heq ↦ ?_
  have hx_ne : x ≠ x₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hx; linarith
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y - kelvinAt u x₀ r y
  have hw_min : IsLocalMin w x :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (sub_pos.mpr hx)) fun y hy ↦ by
      have htri : ‖x - x₀‖ ≤ ‖x - y‖ + ‖y - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - x₀)
      have hxy : ‖y - x‖ < ‖x - x₀‖ - r := by simpa [mem_ball, dist_eq_norm] using hy
      rw [norm_sub_rev] at hxy; simp only [w]; linarith [hle y (by linarith)]
  have hτ : 0 < (N : ℝ) + 2 - lam * ((N : ℝ) - 2) := by
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [(lt_div_iff₀ hN2).mp hsub]
  have hratio_pow := Real.rpow_lt_one (div_nonneg hr.le (hr.trans hx).le)
    ((div_lt_one (hr.trans hx)).mpr hx) hτ
  have hw_lap : Δ w x < 0 := by
    rw [show w = fun y ↦ u y - kelvinAt u x₀ r y from rfl,
      laplacian_sub_kelvinAt_formula hu_cd hu_pos hpde hr hx, ← heq]
    have hux_lam : 0 < u x ^ lam := Real.rpow_pos_of_pos (hu_pos x) lam
    rw [← heq] at hux_lam; nlinarith
  exact TauCeti.not_isLocalMin_of_laplacian_neg
    (hu_cd.contDiffAt.sub (contDiffAt_kelvinAt hr hx_ne hu_cd.contDiffAt)) hw_lap hw_min

private lemma hopf_radial_deriv_pos {N : ℕ} (hN : 3 ≤ N) {lam : ℝ} (hlam : 1 < lam)
    (hsub : lam < ((N : ℝ) + 2) / ((N : ℝ) - 2)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x) (hpde : ∀ x, -Δ u x = u x ^ lam)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hle : ∀ x, r ≤ ‖x - x₀‖ → kelvinAt u x₀ r x ≤ u x)
    {θ : EuclideanSpace ℝ (Fin N)} (hθ : ‖θ‖ = 1) :
    0 < fderiv ℝ (fun y ↦ u y - kelvinAt u x₀ r y) (x₀ + r • θ) θ := by
  let E := EuclideanSpace ℝ (Fin N); set w : E → ℝ := fun y ↦ u y - kelvinAt u x₀ r y
  set y₀ : E := x₀ + (3 * r / 2) • θ; set z : E := x₀ + r • θ
  have hz_eq : y₀ + (r / 2) • (-θ) = z := by dsimp only [y₀, z]; module
  have hcb_ge : ∀ x ∈ closedBall y₀ (r / 2), r ≤ ‖x - x₀‖ := fun x hx ↦ by
    have hxy : ‖y₀ - x‖ ≤ r / 2 := by
      rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hx
    have hyx₀ : ‖y₀ - x₀‖ = 3 * r / 2 := by
      simp [y₀, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3 * r / 2), hθ]
    have htri : ‖y₀ - x₀‖ ≤ ‖y₀ - x‖ + ‖x - x₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y₀ - x) (x - x₀)
    linarith
  have hcb_gt : ∀ x ∈ closedBall y₀ (r / 2), x ≠ z → r < ‖x - x₀‖ := fun x hx hxz ↦ by
    refine lt_of_le_of_ne (hcb_ge x hx) fun h_eq ↦ hxz ?_
    have hxy : ‖x - y₀‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have h1 : ‖(x - y₀) + (3 * r / 2) • θ‖ ^ 2 = ‖x - x₀‖ ^ 2 := by congr 2; simp only [y₀]; abel
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3 * r / 2), hθ,
      mul_one, ← h_eq] at h1
    have h2 : ‖(x - y₀) + (r / 2) • θ‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), hθ, mul_one]
      have hsq : ‖x - y₀‖ ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - y₀)]) hxy
      have h0le : 0 ≤ ‖(x - y₀) + (r / 2) • θ‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), hθ, mul_one] at h0le
      simp only [inner_smul_right] at h1 h0le ⊢
      have h3r : 2 * (3 * r / 2 * ⟪x - y₀, θ⟫_ℝ) = 3 * (2 * (r / 2 * ⟪x - y₀, θ⟫_ℝ)) := by ring
      have hr2 : (3 * r / 2) ^ 2 = 9 * (r / 2) ^ 2 := by ring
      have hr1 : r ^ 2 = 4 * (r / 2) ^ 2 := by ring
      rw [h3r, hr2, hr1] at h1; linarith
    have h3 : (x - y₀) + (r / 2) • θ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    calc x = y₀ + ((x - y₀) + (r / 2) • θ) - (r / 2) • θ := by abel
      _ = z := by rw [h3, add_zero, ← hz_eq, smul_neg, sub_eq_add_neg]
  have hw_z0 : w z = 0 := by
    have hz_norm : ‖z - x₀‖ = r := by simp [z, norm_smul, Real.norm_of_nonneg hr.le, hθ]
    dsimp only [w]; rw [kelvinAt_of_dist_eq u x₀ hr hz_norm, sub_self]
  have hw_diff : DifferentiableAt ℝ w (y₀ + (r / 2) • (-θ)) := by
    rw [hz_eq]
    exact (hu_cd.contDiffAt.sub (contDiffAt_kelvinAt hr (fun h ↦ by
      have h1 : ‖z - x₀‖ = r := by simp [z, norm_smul, Real.norm_of_nonneg hr.le, hθ]
      rw [h, sub_self, norm_zero] at h1; linarith) hu_cd.contDiffAt)).differentiableAt (by norm_num)
  have hhopf := TauCeti.fderiv_neg_of_laplacian_nonpos_of_gt_closedBall
    (u := w) (half_pos hr) (by simp [hθ])
    (hu_cd.continuous.continuousOn.sub fun x hx ↦
      (contDiffAt_kelvinAt hr (fun h ↦ by
        have h1 := hcb_ge x hx; rw [h, sub_self, norm_zero] at h1; linarith)
        hu_cd.contDiffAt).continuousAt.continuousWithinAt)
    (fun x hx ↦ hu_cd.contDiffAt.sub (contDiffAt_kelvinAt hr (fun h ↦ by
      have h1 := hcb_ge x (ball_subset_closedBall hx); rw [h, sub_self, norm_zero] at h1; linarith)
      hu_cd.contDiffAt))
    hw_diff
    (fun x hx ↦ laplacian_sub_kelvinAt_nonpos hN hlam hsub hu_cd hu_pos hpde hr hle <|
      hcb_gt x (ball_subset_closedBall hx) fun hxz ↦ by
        rw [hxz, ← hz_eq, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, hθ,
          mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)] at hx
        exact lt_irrefl _ hx)
    (fun x hx hxz ↦ by
      rw [hz_eq] at hxz ⊢; dsimp only [w] at hw_z0 ⊢; rw [hw_z0]
      exact sub_pos.mpr
        (kelvinAt_strict_gt_exterior hN hsub hu_cd hu_pos hpde hr hle (hcb_gt x hx hxz)))
  rw [hz_eq, map_neg, neg_lt_zero] at hhopf; exact hhopf

private lemma hasDerivAt_radial_kelvin_diff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) {x₀ θ : EuclideanSpace ℝ (Fin N)} (hθ : ‖θ‖ = 1)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ u (x₀ + t • θ) - kelvinAt u x₀ ρ (x₀ + t • θ))
      (fderiv ℝ u (x₀ + s • θ) θ + ((N : ℝ) - 2) / s * (ρ / s) ^ ((N : ℝ) - 2) *
        u (x₀ + (ρ ^ 2 / s) • θ) + (ρ / s) ^ (N : ℝ) * fderiv ℝ u (x₀ + (ρ ^ 2 / s) • θ) θ) s := by
  have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (by rw [hθ]; exact one_pos)
  have hev : (fun t : ℝ ↦ kelvinAt u x₀ ρ (x₀ + t • θ)) =ᶠ[𝓝 s]
      fun t : ℝ ↦ (ρ / t) ^ ((N : ℝ) - 2) * u (x₀ + (ρ ^ 2 / t) • θ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    have ht_pos : 0 < t := ht
    have hxt : x₀ + t • θ ≠ x₀ := fun h ↦ by
      have ht0 : t • θ = 0 := by
        simpa using add_left_cancel (a := x₀) (b := t • θ) (c := 0) (by simpa using h)
      rcases smul_eq_zero.mp ht0 with ht0' | hθ0
      · linarith
      · exact hθ_ne hθ0
    rw [kelvinAt_of_ne u x₀ hρ hxt]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
    congr 2; rw [smul_smul, div_mul_eq_mul_div, sq t, mul_div_mul_right _ _ ht_pos.ne']
  have h1 : HasDerivAt (fun t : ℝ ↦ (ρ / t) ^ ((N : ℝ) - 2))
      (((N : ℝ) - 2) * (ρ / s) ^ ((N : ℝ) - 3) * (-ρ / s ^ 2)) s :=
    ((Real.hasDerivAt_rpow_const (p := (N : ℝ) - 2) (Or.inl (div_pos hρ hs).ne')).comp s
      (by simpa using (hasDerivAt_const s ρ).fun_div (hasDerivAt_id s) hs.ne')).congr_deriv
      (by rw [show (N : ℝ) - 2 - 1 = (N : ℝ) - 3 by ring])
  have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + (ρ ^ 2 / t) • θ) ((-ρ ^ 2 / s ^ 2) • θ) s := by
    have hd : HasDerivAt (fun t : ℝ ↦ ρ ^ 2 / t) (-ρ ^ 2 / s ^ 2) s := by
      simpa using (hasDerivAt_const s (ρ ^ 2)).fun_div (hasDerivAt_id s) hs.ne'
    simpa using (hd.smul_const θ).const_add x₀
  have h2 := (hu_cd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hpath
  have hray_k : HasDerivAt (fun t : ℝ ↦ kelvinAt u x₀ ρ (x₀ + t • θ))
      (-(((N : ℝ) - 2) / s * (ρ / s) ^ ((N : ℝ) - 2) * u (x₀ + (ρ ^ 2 / s) • θ) +
        (ρ / s) ^ (N : ℝ) * fderiv ℝ u (x₀ + (ρ ^ 2 / s) • θ) θ)) s := by
    refine ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
    have hq : 0 < ρ / s := div_pos hρ hs
    have hr1 : (ρ / s) ^ ((N : ℝ) - 3) * (ρ / s) = (ρ / s) ^ ((N : ℝ) - 2) := by
      rw [← Real.rpow_add_one hq.ne']; ring_nf
    have hr2 : (ρ / s) ^ ((N : ℝ) - 2) * (ρ / s) ^ 2 = (ρ / s) ^ (N : ℝ) := by
      rw [← Real.rpow_natCast (ρ / s) 2, ← Real.rpow_add hq]; ring_nf
    rw [map_smul, smul_eq_mul]
    calc ((N : ℝ) - 2) * (ρ / s) ^ ((N : ℝ) - 3) * (-ρ / s ^ 2) * u (x₀ + (ρ ^ 2 / s) • θ) +
          (ρ / s) ^ ((N : ℝ) - 2) * ((-ρ ^ 2 / s ^ 2) * fderiv ℝ u (x₀ + (ρ ^ 2 / s) • θ) θ)
        = -(((N : ℝ) - 2) / s * ((ρ / s) ^ ((N : ℝ) - 3) * (ρ / s)) * u (x₀ + (ρ ^ 2 / s) • θ) +
            ((ρ / s) ^ ((N : ℝ) - 2) * (ρ / s) ^ 2) * fderiv ℝ u (x₀ + (ρ ^ 2 / s) • θ) θ) := by
          field_simp; ring
      _ = _ := by rw [hr1, hr2]
  have hray_u : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • θ)) (fderiv ℝ u (x₀ + s • θ) θ) s :=
    (hu_cd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const θ).const_add x₀)
  exact (hray_u.sub hray_k).congr_deriv (by ring)

private lemma exists_kelvinAt_le_of_sSup {N : ℕ} (hN : 3 ≤ N) {lam : ℝ} (hlam : 1 < lam)
    (hsub : lam < ((N : ℝ) + 2) / ((N : ℝ) - 2)) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x) (hpde : ∀ x, -Δ u x = u x ^ lam)
    {x₀ : EuclideanSpace ℝ (Fin N)} {rBar : ℝ} (hrBar : 0 < rBar)
    (hle : ∀ x, rBar ≤ ‖x - x₀‖ → kelvinAt u x₀ rBar x ≤ u x) :
    ∃ ε > 0, ∀ ρ ∈ Set.Icc rBar (rBar + ε), ∀ x : EuclideanSpace ℝ (Fin N),
      ρ ≤ ‖x - x₀‖ → kelvinAt u x₀ ρ x ≤ u x := by
  let E := EuclideanSpace ℝ (Fin N); have hN_pos : 0 < N := by omega
  let e₀ : E := EuclideanSpace.single (Fin.mk 0 hN_pos) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one (Fin.mk 0 hN_pos)
  let G : ℝ × ℝ × E → ℝ := fun p ↦ fderiv ℝ u (x₀ + p.2.1 • p.2.2) p.2.2 +
    ((N : ℝ) - 2) / p.2.1 * (p.1 / p.2.1) ^ ((N : ℝ) - 2) * u (x₀ + (p.1 ^ 2 / p.2.1) • p.2.2) +
    (p.1 / p.2.1) ^ (N : ℝ) * fderiv ℝ u (x₀ + (p.1 ^ 2 / p.2.1) • p.2.2) p.2.2
  have hG_eq : ∀ θ : E, ‖θ‖ = 1 →
      G (rBar, rBar, θ) = fderiv ℝ (fun y ↦ u y - kelvinAt u x₀ rBar y) (x₀ + rBar • θ) θ :=
    fun θ hθ ↦ by
      have hz_ne : x₀ + rBar • θ ≠ x₀ := fun h ↦ by
        have h1 : ‖(x₀ + rBar • θ) - x₀‖ = rBar := by
          simp [norm_smul, Real.norm_of_nonneg hrBar.le, hθ]
        rw [h, sub_self, norm_zero] at h1; linarith
      have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + t • θ) θ rBar := by
        simpa using ((hasDerivAt_id rBar).smul_const θ).const_add x₀
      have hw_diff : DifferentiableAt ℝ (fun y ↦ u y - kelvinAt u x₀ rBar y) (x₀ + rBar • θ) :=
        (hu_cd.contDiffAt.sub
          (contDiffAt_kelvinAt hrBar hz_ne hu_cd.contDiffAt)).differentiableAt (by norm_num)
      have hcomp : HasDerivAt ((fun y ↦ u y - kelvinAt u x₀ rBar y) ∘ fun t : ℝ ↦ x₀ + t • θ)
          (fderiv ℝ (fun y ↦ u y - kelvinAt u x₀ rBar y) (x₀ + rBar • θ) θ) rBar :=
        HasFDerivAt.comp_hasDerivAt rBar hw_diff.hasFDerivAt hpath
      exact (hasDerivAt_radial_kelvin_diff hu_cd hθ hrBar hrBar).unique hcomp
  have hG_cont : ContinuousOn G (Ioi 0 ×ˢ Ioi 0 ×ˢ univ) := by
    let S_dom : Set (ℝ × ℝ × E) := Ioi 0 ×ˢ Ioi 0 ×ˢ univ
    let p₁ : ℝ × ℝ × E → ℝ := fun p ↦ p.1; let p₂ : ℝ × ℝ × E → ℝ := fun p ↦ p.2.1
    let p₃ : ℝ × ℝ × E → E := fun p ↦ p.2.2
    have hp₁ : ContinuousOn p₁ S_dom := continuous_fst.continuousOn
    have hp₂ : ContinuousOn p₂ S_dom := (continuous_fst.comp continuous_snd).continuousOn
    have hp₃ : ContinuousOn p₃ S_dom := (continuous_snd.comp continuous_snd).continuousOn
    have h_ratio : ContinuousOn (fun p ↦ p₁ p / p₂ p) S_dom :=
      hp₁.div hp₂ fun p hp ↦ (mem_Ioi.mp hp.2.1).ne'
    have h_inv_pt : ContinuousOn (fun p ↦ x₀ + (p₁ p ^ 2 / p₂ p) • p₃ p) S_dom :=
      continuousOn_const.add (((hp₁.pow 2).div hp₂ fun p hp ↦ (mem_Ioi.mp hp.2.1).ne').smul hp₃)
    exact ((((hu_cd.continuous_fderiv (by norm_num)).comp_continuousOn
        (continuousOn_const.add (hp₂.smul hp₃))).clm_apply hp₃).add
      (((continuousOn_const.div hp₂ fun p hp ↦ (mem_Ioi.mp hp.2.1).ne').mul
        (h_ratio.rpow continuousOn_const fun p hp ↦
          Or.inl (div_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2.1)).ne')).mul
        (hu_cd.continuous.comp_continuousOn h_inv_pt))).add
      ((h_ratio.rpow continuousOn_const fun p hp ↦
        Or.inl (div_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2.1)).ne').mul
        (((hu_cd.continuous_fderiv (by norm_num)).comp_continuousOn h_inv_pt).clm_apply hp₃))
  have hcover : ∀ θ : E, θ ∈ sphere (0 : E) 1 → ∃ d > 0,
      ∀ ρ ∈ Icc rBar (rBar + d), ∀ s ∈ Icc rBar (rBar + d), ∀ θ' ∈ ball θ d, 0 < G (ρ, s, θ') := by
    intro θ hθ
    have hpos : 0 < G (rBar, rBar, θ) := by
      rw [hG_eq θ (mem_sphere_zero_iff_norm.mp hθ)]
      exact hopf_radial_deriv_pos hN hlam hsub hu_cd hu_pos hpde hrBar hle
        (mem_sphere_zero_iff_norm.mp hθ)
    have hmem_dom : (rBar, rBar, θ) ∈ Ioi 0 ×ˢ Ioi 0 ×ˢ (univ : Set E) := ⟨hrBar, hrBar, trivial⟩
    obtain ⟨d, hd, hGd⟩ := Metric.continuousAt_iff.mp
      (hG_cont.continuousAt ((isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds hmem_dom))
      (G (rBar, rBar, θ) / 2) (half_pos hpos)
    refine ⟨d / 2, half_pos hd, fun ρ hρ s hs θ' hθ' ↦ ?_⟩
    have hdist : dist (ρ, s, θ') (rBar, rBar, θ) < d := by
      simp only [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hρ.1)]; linarith [hρ.2],
        ⟨by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2],
          lt_trans hθ' (half_lt_self hd)⟩⟩
    have hlt := hGd hdist; rw [Real.dist_eq, abs_lt] at hlt; linarith
  choose! d hd hGd using hcover
  obtain ⟨t, ht_sub, hcover_t⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover
    (fun θ ↦ ball θ (d θ)) fun θ hθ ↦ ball_mem_nhds θ (hd θ hθ)
  have ht_ne : t.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have := hcover_t (by simp [he₀] : e₀ ∈ sphere (0 : E) 1); simp [h_empty] at this
  set δ : ℝ := min (rBar / 4) (t.inf' ht_ne d)
  have hδ : 0 < δ :=
    lt_min (by positivity) ((Finset.lt_inf'_iff ht_ne).mpr fun θ hθ ↦ hd θ (ht_sub θ hθ))
  have hcollar : ∀ ρ ∈ Icc rBar (rBar + δ), ∀ x : E, ρ ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ rBar + δ →
      kelvinAt u x₀ ρ x ≤ u x := fun ρ hρ x hx_lo hx_hi ↦ by
    set s : ℝ := ‖x - x₀‖; have hρ_pos : 0 < ρ := hrBar.trans_le hρ.1
    have hs_pos : 0 < s := hρ_pos.trans_le hx_lo; set θ : E := s⁻¹ • (x - x₀)
    have hθ : ‖θ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        ← show s = ‖x - x₀‖ from rfl, inv_mul_cancel₀ hs_pos.ne']
    set ψ : ℝ → ℝ := fun t ↦ u (x₀ + t • θ) - kelvinAt u x₀ ρ (x₀ + t • θ)
    have hψ_cont : ContinuousOn ψ (Icc ρ (rBar + δ)) := by
      refine (hu_cd.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn.sub fun t ht ↦ ?_
      have ht_pos : 0 < t := hρ_pos.trans_le ht.1
      have hxt : x₀ + t • θ ≠ x₀ := fun h ↦ by
        have hnorm : ‖(x₀ + t • θ) - x₀‖ = t := by
          simp [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ]
        rw [h, sub_self, norm_zero] at hnorm; linarith
      exact (ContinuousAt.comp (g := kelvinAt u x₀ ρ) (f := fun s : ℝ ↦ x₀ + s • θ)
        (contDiffAt_kelvinAt hρ_pos hxt hu_cd.contDiffAt).continuousAt
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt (x := t))).continuousWithinAt
    have hψ_mono : MonotoneOn ψ (Icc ρ (rBar + δ)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc ρ (rBar + δ)) hψ_cont
        (fun t ht ↦ by
          have ht' : t ∈ Ioo ρ (rBar + δ) := by rwa [interior_Icc] at ht
          exact (hasDerivAt_radial_kelvin_diff hu_cd hθ hρ_pos
            (hρ_pos.trans ht'.1)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo ρ (rBar + δ) := by rwa [interior_Icc] at ht
          rw [(hasDerivAt_radial_kelvin_diff hu_cd hθ hρ_pos (hρ_pos.trans ht'.1)).deriv]
          obtain ⟨θ₀, hθ₀t, hθ_ball⟩ :=
            mem_iUnion₂.mp (hcover_t (by simp [hθ] : θ ∈ sphere (0 : E) 1))
          have hδ_d : δ ≤ d θ₀ := (min_le_right _ _).trans (Finset.inf'_le d hθ₀t)
          exact (hGd θ₀ (ht_sub θ₀ hθ₀t) ρ ⟨hρ.1, hρ.2.trans (by linarith)⟩
            t ⟨hρ.1.trans ht'.1.le, ht'.2.le.trans (by linarith)⟩ θ hθ_ball).le)
    have h0 : ψ ρ = 0 := by
      have hnorm : ‖(x₀ + ρ • θ) - x₀‖ = ρ := by
        simp [norm_smul, Real.norm_of_nonneg hρ_pos.le, hθ]
      simp [ψ, kelvinAt_of_dist_eq u x₀ hρ_pos hnorm]
    have hle_s := hψ_mono ⟨le_rfl, hρ.2⟩ ⟨hx_lo, hx_hi⟩ hx_lo
    have hpt : x₀ + s • θ = x := by
      dsimp only [θ]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
    simp only [ψ, hpt] at hle_s; linarith
  set R₀ : ℝ := rBar + δ; have hR₀_pos : 0 < R₀ := by positivity
  have hw_cont_ext : ContinuousOn (fun x ↦ u x - kelvinAt u x₀ rBar x) {x | R₀ ≤ ‖x - x₀‖} :=
    hu_cd.continuous.continuousOn.sub fun x (hx : x ∈ {x | R₀ ≤ ‖x - x₀‖}) ↦
      (contDiffAt_kelvinAt hrBar (fun h ↦ by
        have hx' : R₀ ≤ ‖x - x₀‖ := hx; rw [h, sub_self, norm_zero] at hx'; linarith)
        hu_cd.contDiffAt).continuousAt.continuousWithinAt
  obtain ⟨z_ext, hz_ext, hz_ext_is⟩ := (isCompact_sphere x₀ R₀).exists_isMinOn
    ⟨x₀ + R₀ • e₀, by simp [norm_smul, Real.norm_of_nonneg hR₀_pos.le, he₀]⟩
    (hw_cont_ext.mono fun x hx ↦ by rw [mem_sphere, dist_eq_norm] at hx; exact hx.ge)
  set c₀ : ℝ := u z_ext - kelvinAt u x₀ rBar z_ext
  have hc₀ : 0 < c₀ :=
    sub_pos.mpr (kelvinAt_strict_gt_exterior hN hsub hu_cd hu_pos hpde hrBar hle <| by
      have h1 : ‖z_ext - x₀‖ = R₀ := by simpa [mem_sphere, dist_eq_norm] using hz_ext
      linarith)
  have hext_barrier : ∀ x : E, R₀ ≤ ‖x - x₀‖ →
      c₀ * (R₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) ≤ u x - kelvinAt u x₀ rBar x := fun x hx ↦
    exterior_newtonian_lower_bound hN hR₀_pos hc₀.le hw_cont_ext
      (fun y hy ↦ hu_cd.contDiffAt.sub (contDiffAt_kelvinAt hrBar
        (fun h ↦ by rw [h, sub_self, norm_zero] at hy; linarith) hu_cd.contDiffAt))
      (fun y hy ↦
        laplacian_sub_kelvinAt_nonpos hN hlam hsub hu_cd hu_pos hpde hrBar hle (by linarith))
      (fun y hy ↦ sub_nonneg.mpr (hle y (by linarith))) (fun y hy ↦ hz_ext_is hy) hx
  let Φ : ℝ × E → ℝ := fun p ↦ p.1 ^ ((N : ℝ) - 2) * u (x₀ + p.1 ^ 2 • p.2)
  have hΦ_cont : ContinuousOn Φ (Icc rBar R₀ ×ˢ closedBall (0 : E) R₀⁻¹) :=
    ((continuous_fst.continuousOn.rpow continuousOn_const
      fun p (hp : p ∈ Icc rBar R₀ ×ˢ closedBall (0 : E) R₀⁻¹) ↦
        Or.inl (hrBar.trans_le hp.1.1).ne')).mul
      (hu_cd.continuous.comp_continuousOn (continuousOn_const.add
        ((continuous_fst.pow 2).continuousOn.smul continuous_snd.continuousOn)))
  obtain ⟨η₁, hη₁, hη₁_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_closedBall (0 : E) R₀⁻¹)).uniformContinuousOn_of_continuous
      hΦ_cont) (c₀ * R₀ ^ ((N : ℝ) - 2)) (by positivity)
  refine ⟨min δ (η₁ / 2), lt_min hδ (half_pos hη₁), fun ρ hρ x hx ↦ ?_⟩
  rcases le_or_gt ‖x - x₀‖ R₀ with hx1 | hx1
  · exact hcollar ρ ⟨hρ.1, hρ.2.trans (by linarith [min_le_left δ (η₁ / 2)])⟩ x hx hx1
  · have hρ_pos : 0 < ρ := hrBar.trans_le hρ.1
    have hρ_R₀ : ρ ≤ R₀ := hρ.2.trans (by linarith [min_le_left δ (η₁ / 2)])
    have hdx_pos : 0 < ‖x - x₀‖ := hR₀_pos.trans hx1
    have hx_ne : x ≠ x₀ := fun h ↦ by
      rw [h, sub_self, norm_zero] at hdx_pos; exact lt_irrefl _ hdx_pos
    set y : E := (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)
    have hy_mem : y ∈ closedBall (0 : E) R₀⁻¹ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), sq,
        mul_inv, mul_assoc, inv_mul_cancel₀ hdx_pos.ne', mul_one]
      exact inv_anti₀ hR₀_pos hx1.le
    have hdist : dist (ρ, y) (rBar, y) < η₁ := by
      simp only [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hρ.1)]; linarith [hρ.2,
        min_le_right δ (η₁ / 2)], hη₁⟩
    have hΦ_lt : Φ (ρ, y) - Φ (rBar, y) ≤ c₀ * R₀ ^ ((N : ℝ) - 2) := by
      have := hη₁_unif (ρ, y) ⟨⟨hρ.1, hρ_R₀⟩, hy_mem⟩
        (rBar, y) ⟨⟨le_rfl, hρ.1.trans hρ_R₀⟩, hy_mem⟩ hdist
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hΦ_eq : ∀ {t : ℝ}, 0 < t → kelvinAt u x₀ t x = Φ (t, y) / ‖x - x₀‖ ^ ((N : ℝ) - 2) :=
      fun {t} ht ↦ by
        rw [kelvinAt_of_ne u x₀ ht hx_ne, Real.div_rpow ht.le hdx_pos.le, div_mul_eq_mul_div]
        simp only [Φ, y, smul_smul, div_eq_mul_inv]
    have hdiff_k : kelvinAt u x₀ ρ x - kelvinAt u x₀ rBar x ≤
        c₀ * (R₀ / ‖x - x₀‖) ^ ((N : ℝ) - 2) := by
      rw [hΦ_eq hρ_pos, hΦ_eq hrBar, ← sub_div, Real.div_rpow hR₀_pos.le hdx_pos.le, mul_div_assoc',
        div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hdx_pos _)]
      exact hΦ_lt
    linarith [hext_barrier x hx1.le]

private lemma forall_kelvinAt_le_of_neg_laplacian_eq_rpow {N : ℕ} (hN : 3 ≤ N)
    {lam : ℝ} (hlam : 1 < lam) (hsub : lam < ((N : ℝ) + 2) / ((N : ℝ) - 2))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cd : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hpde : ∀ x, -Δ u x = u x ^ lam) (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) (hr : 0 < r) :
    ∀ x, r ≤ ‖x - x₀‖ → kelvinAt u x₀ r x ≤ u x := by
  let E := EuclideanSpace ℝ (Fin N)
  let S : Set ℝ :=
    {R : ℝ | 0 < R ∧ ∀ ρ ∈ Ioc 0 R, ∀ x : E, ρ ≤ ‖x - x₀‖ → kelvinAt u x₀ ρ x ≤ u x}
  obtain ⟨r₁, hr₁, hr₁_mem⟩ := exists_pos_kelvinAt_le_small_radius hN hu_cd hu_pos
    (fun x ↦ by linarith [hpde x, Real.rpow_nonneg (hu_pos x).le lam]) x₀
  have hS_ne : S.Nonempty := ⟨r₁, hr₁, hr₁_mem⟩
  have hS_not_bdd : ¬ BddAbove S := fun hbdd ↦ by
    set rBar : ℝ := sSup S; have hrBar : 0 < rBar := hr₁.trans_le (le_csSup hbdd ⟨hr₁, hr₁_mem⟩)
    have hrBar_lt : ∀ ρ ∈ Ioo 0 rBar, ∀ x : E, ρ ≤ ‖x - x₀‖ → kelvinAt u x₀ ρ x ≤ u x := by
      intro ρ hρ x hx; obtain ⟨R, hRS, hρR⟩ := exists_lt_of_lt_csSup hS_ne hρ.2
      exact hRS.2 ρ ⟨hρ.1, hρR.le⟩ x hx
    have hrBar_le : ∀ x : E, rBar ≤ ‖x - x₀‖ → kelvinAt u x₀ rBar x ≤ u x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx with h_eq | h_lt
      · rw [kelvinAt_of_dist_eq u x₀ hrBar h_eq.symm]
      · have hdx_pos : 0 < ‖x - x₀‖ := hrBar.trans h_lt
        have hx_ne : x ≠ x₀ := fun h ↦ by
          rw [h, sub_self, norm_zero] at hdx_pos; exact lt_irrefl _ hdx_pos
        have hlim : Tendsto (fun ρ : ℝ ↦ kelvinAt u x₀ ρ x) (𝓝[<] rBar)
            (𝓝 (kelvinAt u x₀ rBar x)) := by
          have heq : (fun ρ : ℝ ↦ kelvinAt u x₀ ρ x) =ᶠ[𝓝[<] rBar]
              fun ρ : ℝ ↦ (ρ / ‖x - x₀‖) ^ ((N : ℝ) - 2) *
                u (x₀ + (ρ ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)) := by
            filter_upwards [Ioo_mem_nhdsLT hrBar] with ρ hρ; exact kelvinAt_of_ne u x₀ hρ.1 hx_ne
          refine Tendsto.congr' heq.symm ?_; rw [kelvinAt_of_ne u x₀ hrBar hx_ne]
          exact (((continuousAt_id.div_const ‖x - x₀‖).rpow continuousAt_const
            (Or.inl (div_pos hrBar hdx_pos).ne')).mul
            (hu_cd.continuous.continuousAt.comp (continuousAt_const.add
              (((continuousAt_id.pow 2).div_const (‖x - x₀‖ ^ 2)).smul
                continuousAt_const)))).tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto hlim (by
          filter_upwards [Ioo_mem_nhdsLT hrBar] with ρ hρ; exact hrBar_lt ρ hρ x (hρ.2.le.trans hx))
    obtain ⟨ε, hε, hpush⟩ :=
      exists_kelvinAt_le_of_sSup hN hlam hsub hu_cd hu_pos hpde hrBar hrBar_le
    have hmem : rBar + ε ∈ S := ⟨by linarith, fun ρ hρ x hx ↦ by
      rcases le_or_gt ρ rBar with hρrBar | hρrBar
      · rcases eq_or_lt_of_le hρrBar with rfl | hlt
        · exact hrBar_le x hx
        · exact hrBar_lt ρ ⟨hρ.1, hlt⟩ x hx
      · exact hpush ρ ⟨hρrBar.le, hρ.2⟩ x hx⟩
    linarith [le_csSup hbdd hmem]
  obtain ⟨R, hRS, hRr⟩ := not_bddAbove_iff.mp hS_not_bdd r; exact hRS.2 r ⟨hr, hRr.le⟩

/-- **Gidas--Spruck / Chen--Li Moving-Spheres Liouville theorem**: for `2 ≤ N`, `1 < lam`, and
`lam < (N + 2) / (N - 2)` when `2 < N`, any nonnegative `C²` entire solution `u` of
`-Δ u = u ^ lam` on `EuclideanSpace ℝ (Fin N)` vanishes identically. -/
theorem eq_zero_of_neg_laplacian_eq_rpow {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 1 < lam)
    (hsub : 2 < N → lam < ((N : ℝ) + 2) / ((N : ℝ) - 2))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_nonneg : ∀ x, 0 ≤ u x) (hpde : ∀ x, -Δ u x = u x ^ lam) :
    ∀ x, u x = 0 := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hΔ_nonpos : ∀ x, Δ u x ≤ 0 := fun x ↦ by
    linarith [hpde x, Real.rpow_nonneg (hu_nonneg x) lam]
  by_cases hN2 : N = 2
  · subst hN2
    have hconst : ∀ x, u x = u 0 := fun x ↦
      eq_const_of_laplacian_nonpos_of_bddBelow_fin_two hu hΔ_nonpos
        ⟨0, by rintro _ ⟨y, rfl⟩; exact hu_nonneg y⟩ x 0
    have h0 : u 0 ^ lam = 0 := by
      have hfn : u = fun _ ↦ u 0 := funext hconst
      have hΔ0 : Δ u 0 = 0 := by rw [hfn, laplacian_const, Pi.zero_apply]
      linarith [hpde 0]
    intro x; rw [hconst x, (Real.rpow_eq_zero (hu_nonneg 0) hlam_pos.ne').mp h0]
  · have hN3 : 3 ≤ N := by omega
    have hsub3 : lam < ((N : ℝ) + 2) / ((N : ℝ) - 2) := hsub (by omega)
    by_contra h_ne; push Not at h_ne; obtain ⟨x_pos, hx_pos⟩ := h_ne
    have hu_pos : ∀ x, 0 < u x := fun x ↦ lt_of_le_of_ne (hu_nonneg x) fun h0 ↦ by
      have hconst := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn isOpen_univ (mem_univ x)
        isPreconnected_univ (fun _ _ ↦ hu.contDiffAt) (fun y _ ↦ hΔ_nonpos y)
        (isMinOn_iff.mpr fun y _ ↦ by linarith [hu_nonneg y, h0])
      have hval := hconst (mem_univ x_pos)
      simp only [Function.const_apply, ← h0] at hval; exact hx_pos hval
    have hle_ab : ∀ a b : EuclideanSpace ℝ (Fin N), u a ≤ u b := fun a b ↦ by
      by_cases hab : a = b
      · rw [hab]
      have hba : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
      have hbound : ∀ t : ℝ, 0 < t → (t / (t + 1)) ^ (((N : ℝ) - 2) / 2) * u a ≤ u b :=
        fun t ht ↦ by
          set x₀ : EuclideanSpace ℝ (Fin N) := a - t • (b - a)
          set r : ℝ := Real.sqrt (t * (t + 1)) * ‖b - a‖
          have hr_pos : 0 < r := mul_pos (Real.sqrt_pos.mpr (by positivity)) hba
          have hbx₀ : b - x₀ = (t + 1) • (b - a) := by
            simp only [x₀]; rw [sub_sub_eq_add_sub, add_smul, one_smul]; abel
          have hnbx₀ : ‖b - x₀‖ = (t + 1) * ‖b - a‖ := by
            rw [hbx₀, norm_smul, Real.norm_of_nonneg (by linarith)]
          have hrbx₀ : r ≤ ‖b - x₀‖ := by
            rw [hnbx₀]; exact mul_le_mul_of_nonneg_right
              (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) hba.le
          have hk := forall_kelvinAt_le_of_neg_laplacian_eq_rpow hN3 hlam hsub3 hu hu_pos hpde
            x₀ r hr_pos b hrbx₀
          have hb_ne : b ≠ x₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hrbx₀; linarith
          rw [kelvinAt_of_ne u x₀ hr_pos hb_ne] at hk
          have hr2 : r ^ 2 = t * (t + 1) * ‖b - a‖ ^ 2 := by
            dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hnb2 : ‖b - x₀‖ ^ 2 = (t + 1) ^ 2 * ‖b - a‖ ^ 2 := by rw [hnbx₀, mul_pow]
          have hinv_pt : x₀ + (r ^ 2 / ‖b - x₀‖ ^ 2) • (b - x₀) = a := by
            rw [show r ^ 2 / ‖b - x₀‖ ^ 2 = t / (t + 1) by rw [hr2, hnb2]; field_simp, hbx₀,
              smul_smul, div_mul_cancel₀ _ (by linarith)]
            simp only [x₀]; abel
          have hratio_eq :
              (r / ‖b - x₀‖) ^ ((N : ℝ) - 2) = (t / (t + 1)) ^ (((N : ℝ) - 2) / 2) := by
            have h1 : (r / ‖b - x₀‖) ^ 2 = t / (t + 1) := by rw [div_pow, hr2, hnb2]; field_simp
            rw [← Real.sqrt_sq (div_nonneg hr_pos.le (norm_nonneg _)), h1, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by positivity)]
            congr 1; ring
          rwa [hinv_pt, hratio_eq] at hk
      have hdiv : Tendsto (fun t : ℝ ↦ t / (t + 1)) atTop (𝓝 1) := by
        have heq : (fun t : ℝ ↦ t / (t + 1)) =ᶠ[atTop] fun t : ℝ ↦ (1 + t⁻¹)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp
        refine Tendsto.congr' heq.symm ?_
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).inv₀ (by norm_num)
      exact le_of_tendsto (by simpa using ((Real.continuousAt_rpow_const 1 (((N : ℝ) - 2) / 2)
        (Or.inl one_ne_zero)).tendsto.comp hdiv).mul_const (u a))
        (eventually_atTop.mpr ⟨1, fun t ht ↦ hbound t (by linarith)⟩)
    have hconst : ∀ x, u x = u 0 := fun x ↦ le_antisymm (hle_ab x 0) (hle_ab 0 x)
    have h0 : u 0 ^ lam = 0 := by
      have hfn : u = fun _ ↦ u 0 := funext hconst
      have hΔ0 : Δ u 0 = 0 := by rw [hfn, laplacian_const, Pi.zero_apply]
      linarith [hpde 0]
    linarith [hu_pos 0, (Real.rpow_eq_zero (hu_nonneg 0) hlam_pos.ne').mp h0]

end MovingSpheres

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Zero witness**: for any `N ≥ 1` and `lam > 0`, `u ≡ 0` is `C^∞`, nonnegative, and solves
`-Δ u = u ^ lam`. -/
theorem zero_solves_neg_laplacian_eq_rpow (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ ∞ (0 : EuclideanSpace ℝ (Fin N) → ℝ) ∧
    (∀ x, 0 ≤ (0 : EuclideanSpace ℝ (Fin N) → ℝ) x) ∧
    (∀ x, -Δ (0 : EuclideanSpace ℝ (Fin N) → ℝ) x =
      ((0 : EuclideanSpace ℝ (Fin N) → ℝ) x) ^ lam) := by
  refine ⟨contDiff_const, fun _ ↦ le_rfl, fun x ↦ ?_⟩
  rw [show (0 : EuclideanSpace ℝ (Fin N) → ℝ) = fun _ ↦ 0 from rfl, laplacian_const]
  simp [Real.zero_rpow hlam.ne']

/-- The **critical Talenti--Aubin bubble** `x ↦ (1 + ‖x‖ ^ 2) ^ (-1 / 2)` on `ℝ³`. -/
def talentiAubin (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Defining formula for `TauCeti.PDE.talentiAubin`. -/
theorem talentiAubin_def (x : EuclideanSpace ℝ (Fin 3)) :
    talentiAubin x = (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by rw [talentiAubin]

/-- The Talenti--Aubin bubble is strictly positive everywhere on `ℝ³`. -/
@[simp]
theorem talentiAubin_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < talentiAubin x := by
  rw [talentiAubin_def]; positivity

/-- Smoothness of `talentiAubin` on `ℝ³`. -/
theorem contDiff_talentiAubin : ContDiff ℝ ∞ talentiAubin := by
  rw [show talentiAubin = fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) from
    funext talentiAubin_def]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity

/-- On `ℝ³`, `talentiAubin` solves `-Δ u = 3 * u ^ 5`. -/
theorem neg_laplacian_talentiAubin (x : EuclideanSpace ℝ (Fin 3)) :
    -Δ talentiAubin x = 3 * talentiAubin x ^ (5 : ℝ) := by
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
  let F : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  have hcomp : talentiAubin = F ∘ q := funext fun y ↦ talentiAubin_def y
  have hq_pos : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < q y := fun y ↦ by dsimp [q]; positivity
  have hF_d1 : ∀ t : ℝ, 0 < t → deriv F t = -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := fun t ht ↦ by
    rw [show deriv F t = -(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1) from
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).deriv,
      show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  have hF_d2 : deriv (deriv F) (q x) = (3 / 4 : ℝ) * q x ^ (-(5 / 2 : ℝ)) := by
    have hev : deriv F =ᶠ[𝓝 (q x)] fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [eventually_gt_nhds (hq_pos x)] with t ht; exact hF_d1 t ht
    rw [hev.deriv_eq, ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl (hq_pos x).ne')).const_mul (-(1 / 2 : ℝ))).deriv,
      show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
  have hq_grad : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hq_eq : q = (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) + fun y ↦ ‖y‖ ^ 2 := rfl
    have hfd : HasFDerivAt q (2 • innerSL ℝ x) x := by
      rw [hq_eq]
      simpa using (hasFDerivAt_const (1 : ℝ) x).add (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hgr : gradient q x = (2 : ℝ) • x := by
      rw [gradient, hfd.fderiv]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
      ext v; simp
    rw [hgr, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have hq_Δ : Δ q x = 6 := by
    rw [show q = (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) + fun y ↦ ‖y‖ ^ 2 from rfl,
      (contDiffAt_const (c := (1 : ℝ))).laplacian_add (contDiff_norm_sq ℝ).contDiffAt,
      laplacian_const, Pi.zero_apply, zero_add, laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  rw [hcomp, (Real.contDiffAt_rpow_const_of_ne (hq_pos x).ne').laplacian_comp
    (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt, hF_d2, hF_d1 (q x) (hq_pos x),
    hq_grad, hq_Δ]
  have hq3 : q x ^ (-(3 / 2 : ℝ)) = q x * q x ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' (hq_pos x).le (by norm_num)]; norm_num
  have hq5 : (q x ^ (-(1 / 2 : ℝ))) ^ (5 : ℝ) = q x ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_mul (hq_pos x).le]; norm_num
  rw [show (F ∘ q) x = q x ^ (-(1 / 2 : ℝ)) from rfl, hq5, hq3]; dsimp [q]; ring

private lemma neg_laplacian_rescaled_talentiAubin (x : EuclideanSpace ℝ (Fin 3)) :
    -Δ ((3 : ℝ) ^ ((1 : ℝ) / 4) • talentiAubin) x =
      ((3 : ℝ) ^ ((1 : ℝ) / 4) • talentiAubin) x ^ (5 : ℝ) := by
  let c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4); have hc : 0 < c := by positivity
  rw [Pi.smul_apply, smul_eq_mul,
    laplacian_smul c (contDiff_talentiAubin.contDiffAt.of_le (by norm_num)),
    smul_eq_mul, ← mul_neg, neg_laplacian_talentiAubin x,
    Real.mul_rpow hc.le (talentiAubin_pos x).le]
  have hc5 : c ^ (5 : ℝ) = c * 3 := by
    calc c ^ (5 : ℝ) = (3 : ℝ) ^ (((1 : ℝ) / 4) * 5) := by
          dsimp [c]; rw [← Real.rpow_mul (by norm_num)]
      _ = (3 : ℝ) ^ ((1 : ℝ) / 4 + 1) := by ring_nf
      _ = c * 3 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hc5]; ring

/-- **Critical exponent sharpness witness**: the rescaled Talenti--Aubin bubble solves
`-Δ v = v ^ 5` everywhere on `ℝ³` at the Sobolev critical exponent `5 = (3 + 2) / (3 - 2)`. -/
theorem not_eq_zero_of_neg_laplacian_eq_rpow_critical :
    ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 2 v ∧ (∀ x, 0 < v x) ∧
      (∀ x, -Δ v x = v x ^ (((3 : ℝ) + 2) / ((3 : ℝ) - 2))) ∧ v 0 ≠ 0 := by
  let c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  refine ⟨c • talentiAubin, (contDiff_talentiAubin.of_le (by norm_num)).const_smul c,
    fun x ↦ mul_pos (by positivity) (talentiAubin_pos x), fun x ↦ ?_, by simp [c, talentiAubin_def]⟩
  rw [show ((3 : ℝ) + 2) / ((3 : ℝ) - 2) = 5 by norm_num]
  exact neg_laplacian_rescaled_talentiAubin x

/-- **Active non-vacuity witness for compactness**: the constant critical-bubble sequence on `ℝ³`
satisfies all hypotheses of `exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow` with `s = 2`
and `lam = 5` and converges to a strictly positive limit. -/
theorem exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow_witness :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 3) → ℝ),
      StrictMono φ ∧ ContDiff ℝ 2 v ∧ (∀ x, 0 ≤ v x ∧ -Δ v x = v x ^ (5 : ℝ)) ∧ 0 < v 0 := by
  let c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4); have hc : 0 < c := by positivity
  let u₀ : EuclideanSpace ℝ (Fin 3) → ℝ := c • talentiAubin
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ mul_pos hc (talentiAubin_pos x)
  have hu₀_le : ∀ x, u₀ x ≤ c := fun x ↦ mul_le_of_le_one_right hc.le <| by
    rw [talentiAubin_def]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by norm_num)
  obtain ⟨φ, v, hφ, hv_cd, _, hv_pde, hv_unif⟩ :=
    exists_subseq_tendsto_contDiff_of_neg_laplacian_eq_rpow (N := 3) (by omega) (lam := 5)
      (by norm_num) 2 (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      (fun _ ↦ ((contDiff_talentiAubin.of_le (by norm_num)).const_smul c).contDiffOn)
      (fun _ x _ ↦ ⟨(hu₀_pos x).le, neg_laplacian_rescaled_talentiAubin x⟩)
      (fun _ _ ↦ ⟨c, hc.le, Filter.Eventually.of_forall fun _ x _ ↦ hu₀_le x⟩)
  have hlim0 := (hv_unif 1 one_pos 0 (by omega)).tendsto_at (mem_closedBall_self zero_le_one)
  have hv0 : v 0 = u₀ 0 := by
    have heq := tendsto_nhds_unique hlim0 (tendsto_const_nhds (x := iteratedFDeriv ℝ 0 u₀ 0))
    simpa [iteratedFDeriv_zero_apply] using congrArg
      (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin 3)) ℝ ↦
        M Fin.elim0) heq
  exact ⟨φ, v, hφ, hv_cd, hv_pde, hv0 ▸ hu₀_pos 0⟩

end Witnesses

end TauCeti.PDE

end
