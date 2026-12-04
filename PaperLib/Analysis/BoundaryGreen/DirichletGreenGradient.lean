module

public import PaperLib.Analysis.BoundaryGreen.PlanarGreenGradient

import PaperLib.Analysis.BoundaryGreen.GreenCollarCutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Kelvin Boundary Decay and Gradient Estimates for the Dirichlet Green Kernel

This module establishes the global pointwise boundary decay bounds and sharp interior-to-boundary
gradient estimates for the Dirichlet Green kernel `boundaryGreenKernel N Ω` on any bounded `C²`
domain `Ω ⊆ ℝ^N` (`1 ≤ N`):

1. `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_kelvin_bound`:
   * for `N = 1`: `G_Ω(x, y) ≤ C₀ * dist(y, ∂Ω)` (and `≤ C₀ * dist(x, ∂Ω)` by symmetry) and
     `G_Ω(x, y) ≤ C₀`;
   * for `N = 2`: `G_Ω(x, y) ≤ C₀ * log(2 + diam(Ω) / ‖x - y‖)` and, whenever
     `dist(y, ∂Ω) ≤ 2 * ‖x - y‖`, `G_Ω(x, y) ≤ 3 * C₀ * (dist(y, ∂Ω) / ‖x - y‖)`;
   * for `3 ≤ N`:
     `G_Ω(x, y) ≤ C₀ * min (‖x - y‖ ^ (2 - N)) (dist(y, ∂Ω) * ‖x - y‖ ^ (1 - N))`.
2. `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_gradient_bound`:
   * Fréchet differentiability of `z ↦ G_Ω(z, y)` at every `x ∈ Ω \ {y}`,
   * `‖fderiv ℝ (fun z ↦ G_Ω(z, y)) x‖ ≤`
     `C₁ * min (‖x - y‖ ^ (1 - N)) (dist(y, ∂Ω) * ‖x - y‖ ^ (-N))`,
   * and the interpolated bound
     `‖fderiv ℝ (fun z ↦ G_Ω(z, y)) x‖ ≤ C₁ * dist(y, ∂Ω) ^ (1 - β') / ‖x - y‖ ^ (N - β')`
     for every `β' ∈ (0, 1)`.

## Main declarations

* `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_kelvin_bound`
* `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_gradient_bound`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma norm_sub_le_diam_of_mem_closure {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hb : Bornology.IsBounded Ω)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖x - y‖ ≤ Metric.diam Ω := by
  rw [← dist_eq_norm, ← Metric.diam_closure]
  exact Metric.dist_le_diam_of_mem hb.isCompact_closure.isBounded hx hy

private lemma diam_pos_of_mem_ne {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hb : Bornology.IsBounded Ω)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    0 < Metric.diam Ω := by
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  exact hpos.trans_le (Metric.dist_le_diam_of_mem hb hx hy)

private lemma mem_of_dist_lt_boundaryDist {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x z : EuclideanSpace ℝ (Fin N)} (hzx : dist z x < Metric.boundaryDist Ω x) :
    z ∈ Ω := by
  by_contra hzΩ
  have hle : Metric.boundaryDist Ω x ≤ dist x z := Metric.boundaryDist_le_dist_of_notMem hzΩ
  rw [dist_comm] at hle
  linarith

private lemma rpow_two_sub_div_le {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hb : Bornology.IsBounded Ω)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y)
    {r' : ℝ} (hr'_eq : r' = min ‖x - y‖ 1) :
    ‖x - y‖ ^ (2 - (N : ℝ)) / r' ≤
      max 1 (Metric.diam Ω) * ‖x - y‖ ^ (1 - (N : ℝ)) := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hle_diam : ‖x - y‖ ≤ Metric.diam Ω :=
    norm_sub_le_diam_of_mem_closure hb (subset_closure hx) (subset_closure hy)
  have hrpow1_nn : 0 ≤ ‖x - y‖ ^ (1 - (N : ℝ)) := (Real.rpow_pos_of_pos hnorm_pos _).le
  have h_rpow_step : ‖x - y‖ ^ (2 - (N : ℝ)) = ‖x - y‖ ^ (1 - (N : ℝ)) * ‖x - y‖ := by
    calc ‖x - y‖ ^ (2 - (N : ℝ)) = ‖x - y‖ ^ ((1 - (N : ℝ)) + 1) := by congr 1; ring
      _ = ‖x - y‖ ^ (1 - (N : ℝ)) * ‖x - y‖ ^ (1 : ℝ) := Real.rpow_add hnorm_pos _ _
      _ = ‖x - y‖ ^ (1 - (N : ℝ)) * ‖x - y‖ := by rw [Real.rpow_one]
  rcases le_total ‖x - y‖ 1 with hle1 | hge1
  · rw [hr'_eq, min_eq_left hle1, h_rpow_step, mul_div_cancel_right₀ _ hnorm_pos.ne']
    exact le_mul_of_one_le_left hrpow1_nn (le_max_left _ _)
  · rw [hr'_eq, min_eq_right hge1, div_one, h_rpow_step, mul_comm]
    exact mul_le_mul_of_nonneg_right (hle_diam.trans (le_max_right _ _)) hrpow1_nn

/-- **Kelvin exterior-sphere and collar boundary decay bounds for the Dirichlet Green kernel.**
On any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), there exists `C₀ > 0` depending only on `Ω`
such that for all `x, y ∈ Ω` with `x ≠ y`:
* for `N = 1`: `boundaryGreenKernel 1 Ω x y ≤ C₀ * Metric.boundaryDist Ω y` (and
  `≤ C₀ * Metric.boundaryDist Ω x` by symmetry) and `boundaryGreenKernel 1 Ω x y ≤ C₀`;
* for `N = 2`: `boundaryGreenKernel 2 Ω x y ≤ C₀ * Real.log (2 + Metric.diam Ω / ‖x - y‖)`,
  and whenever `Metric.boundaryDist Ω y ≤ 2 * ‖x - y‖`,
  `boundaryGreenKernel 2 Ω x y ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖x - y‖)`;
* for `3 ≤ N`:
  `boundaryGreenKernel N Ω x y ≤ C₀ * min (‖x - y‖ ^ (2 - (N : ℝ)))
  (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ)))`. -/
theorem IsC2Domain.exists_boundaryGreenKernel_kelvin_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (N = 1 → ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤ C₀ * Metric.boundaryDist Ω y ∧
        boundaryGreenKernel N Ω x y ≤ C₀ * Metric.boundaryDist Ω x ∧
        boundaryGreenKernel N Ω x y ≤ C₀) ∧
      (N = 2 → ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤ C₀ * Real.log (2 + Metric.diam Ω / ‖x - y‖) ∧
        (Metric.boundaryDist Ω y ≤ 2 * ‖x - y‖ →
          boundaryGreenKernel N Ω x y ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖x - y‖))) ∧
      (3 ≤ N → ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤
          C₀ * min (‖x - y‖ ^ (2 - (N : ℝ)))
            (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨C_int, hCint_pos, h_int1, h_int2, h_int3⟩ :=
    exists_boundaryGreenKernel_interior_bounds hΩ
  obtain ⟨δ_bar, c_lo, c_hi, c_R, r_W, _, W, _,
    hδbar_pos, hclo_pos, hclo_le_chi, hcR_pos, _, hrW_pos, _, hW_open, _, hball_W,
    _, _, _, _, h_barrier⟩ := IsC2Domain.exists_superharmonic_collar_barrier hΩ
  have hchi_pos : 0 < c_hi := hclo_pos.trans_le hclo_le_chi
  have hmin_clo_pos : 0 < min c_lo 1 := lt_min hclo_pos zero_lt_one
  let C_bar_fac : ℝ := c_hi / min c_lo 1
  have hCbar_pos : 0 < C_bar_fac := div_pos hchi_pos hmin_clo_pos
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
  · subst hN1
    refine ⟨max C_int 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ?_, ?_⟩
    · intro _ x y hx hy hxy
      refine ⟨?_, ?_, ?_⟩
      · calc boundaryGreenKernel 1 Ω x y ≤ Metric.boundaryDist Ω y :=
              boundaryGreenKernel_one_le_boundaryDist hΩ hx hy hxy
          _ = 1 * Metric.boundaryDist Ω y := (one_mul _).symm
          _ ≤ max C_int 1 * Metric.boundaryDist Ω y :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Metric.boundaryDist_nonneg Ω y)
      · rw [boundaryGreenKernel_symm hΩ]
        calc boundaryGreenKernel 1 Ω y x ≤ Metric.boundaryDist Ω x :=
              boundaryGreenKernel_one_le_boundaryDist hΩ hy hx hxy.symm
          _ = 1 * Metric.boundaryDist Ω x := (one_mul _).symm
          _ ≤ max C_int 1 * Metric.boundaryDist Ω x :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Metric.boundaryDist_nonneg Ω x)
      · exact (h_int1 rfl hx hy hxy).trans (le_max_left _ _)
    · intro h; omega
    · intro h; omega
  · subst hN2
    obtain ⟨δ_refl, C_refl, hδrefl_pos, hCrefl_pos, h_refl⟩ :=
      IsC2Domain.exists_boundaryGreenKernel_two_reflection_bound hΩ
    let r_min : ℝ := min 1 (δ_refl / 4)
    have hrmin_pos : 0 < r_min := lt_min zero_lt_one (by positivity)
    have hrmin_le1 : r_min ≤ 1 := min_le_left _ _
    obtain ⟨R_rmin, Φ_rmin, hRrmin_pos, _, hRrmin_le_δbar, hRrmin_le_rmin4,
      hΦm_cd, hΦm_fr, hΦm_lap, hΦm_top, hΦm_sph, hΦm_eval⟩ := h_barrier hrmin_pos hrmin_le1
    let M_far : ℝ := C_int * Real.log (2 + Metric.diam Ω / (r_min / 4))
    have hMfar_nn : 0 ≤ M_far := by
      have : 0 ≤ Real.log (2 + Metric.diam Ω / (r_min / 4)) :=
        Real.log_nonneg (by
          linarith [div_nonneg (Metric.diam_nonneg (s := Ω)) (by positivity : 0 ≤ r_min / 4)])
      exact mul_nonneg hCint_pos.le this
    let M_near : ℝ := (1 / (2 * Real.pi)) * Real.log (7 + 12 * C_refl) + C_refl
    have hMnear_pos : 0 < M_near := by
      have : 0 < Real.log (7 + 12 * C_refl) := Real.log_pos (by linarith)
      positivity
    let C_2b : ℝ :=
      C_bar_fac * M_far * (Metric.diam Ω / r_min) +
        M_far * (Metric.diam Ω / R_rmin) +
        C_bar_fac * M_near +
        M_near / c_R + 1
    let C₀ : ℝ := max C_int (C_2b / 3 + 1)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hCint_pos (le_max_left _ _)
    refine ⟨C₀, hC₀_pos, ?_, ?_, ?_⟩
    · intro h; omega
    · intro _ x y hx hy hxy
      refine ⟨(h_int2 rfl hx hy hxy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.log_nonneg (by
            linarith [div_nonneg (Metric.diam_nonneg (s := Ω)) (norm_nonneg (x - y))]))), ?_⟩
      intro hdy_le
      suffices h_goal : boundaryGreenKernel 2 Ω x y ≤ C_2b * (Metric.boundaryDist Ω y / ‖x - y‖) by
        have hC2_le : C_2b ≤ 3 * C₀ := by
          have : C_2b / 3 + 1 ≤ C₀ := le_max_right _ _
          linarith
        exact h_goal.trans (mul_le_mul_of_nonneg_right hC2_le
          (div_nonneg (Metric.boundaryDist_nonneg Ω y) (norm_nonneg (x - y))))
      have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hdiam_pos : 0 < Metric.diam Ω := diam_pos_of_mem_ne hΩ.isBounded hx hy hxy
      have hle_diam : ‖x - y‖ ≤ Metric.diam Ω :=
        norm_sub_le_diam_of_mem_closure hΩ.isBounded (subset_closure hx) (subset_closure hy)
      have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
      rcases le_or_gt r_min ‖x - y‖ with h_far | h_near
      · -- Regime 1: `r_min ≤ ‖x - y‖` (fixed scale `r_min`).
        have h_far_xy : boundaryGreenKernel 2 Ω x y ≤ M_far := by
          have h_log_le : Real.log (2 + Metric.diam Ω / ‖x - y‖) ≤
              Real.log (2 + Metric.diam Ω / (r_min / 4)) :=
            Real.log_le_log (by positivity)
              (add_le_add_right
                (div_le_div_of_nonneg_left hdiam_pos.le (by positivity)
                  (by linarith only [h_far, hrmin_pos])) 2)
          exact (h_int2 rfl hx hy hxy).trans (mul_le_mul_of_nonneg_left h_log_le hCint_pos.le)
        by_cases hy_strip : Metric.boundaryDist Ω y < R_rmin
        · have hy_mem : y ∈ Metric.boundaryStrip Ω R_rmin :=
            Metric.mem_boundaryStrip_iff.mpr ⟨hy, hy_strip⟩
          have hM_on : ∀ w ∈ closure (Metric.boundaryStrip Ω R_rmin) ∩
              Metric.closedBall y (r_min / 2 + R_rmin),
              w ∈ Ω → boundaryGreenKernel 2 Ω x w ≤ M_far := by
            intro w hw hwΩ
            have hwy : dist w y ≤ r_min / 2 + R_rmin := Metric.mem_closedBall.mp hw.2
            have hwx_ge : r_min / 4 ≤ ‖w - x‖ := by
              have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
              rw [dist_eq_norm, dist_comm x w, dist_eq_norm] at htri
              linarith
            have hwx_ne : x ≠ w := fun h ↦ by subst h; simp at hwx_ge; linarith
            have h_log_le : Real.log (2 + Metric.diam Ω / ‖x - w‖) ≤
                Real.log (2 + Metric.diam Ω / (r_min / 4)) := by
              rw [norm_sub_rev]
              exact Real.log_le_log (by positivity)
                (add_le_add_right
                  (div_le_div_of_nonneg_left hdiam_pos.le (by positivity) hwx_ge) 2)
            exact (h_int2 rfl hx hwΩ hwx_ne).trans
              (mul_le_mul_of_nonneg_left h_log_le hCint_pos.le)
          have hbar := IsC2Domain.exists_collar_barrier_bound hΩ
            hclo_pos hrW_pos hW_open hball_W
            hrmin_pos hRrmin_pos hRrmin_le_δbar hRrmin_le_rmin4
            hΦm_cd hΦm_fr hΦm_lap hΦm_top hΦm_sph hΦm_eval hx hy_mem h_far hMfar_nn hM_on
          have h_scale : Metric.boundaryDist Ω y / r_min ≤
              (Metric.diam Ω / r_min) * (Metric.boundaryDist Ω y / ‖x - y‖) := by
            have h_eq : Metric.boundaryDist Ω y / r_min =
                (‖x - y‖ / r_min) * (Metric.boundaryDist Ω y / ‖x - y‖) := by
              field_simp [hrmin_pos.ne', hnorm_pos.ne']
            rw [h_eq]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hle_diam hrmin_pos.le)
              (div_nonneg hdy_nn hnorm_pos.le)
          have h_coef_le : C_bar_fac * M_far * (Metric.diam Ω / r_min) ≤ C_2b := by
            dsimp [C_2b]
            have h2 : 0 ≤ M_far * (Metric.diam Ω / R_rmin) := by positivity
            have h3 : 0 ≤ C_bar_fac * M_near := by positivity
            have h4 : 0 ≤ M_near / c_R := by positivity
            linarith
          calc boundaryGreenKernel 2 Ω x y
              ≤ C_bar_fac * M_far * (Metric.boundaryDist Ω y / r_min) :=
                hbar.trans_eq (by dsimp [C_bar_fac]; ring)
            _ ≤ C_bar_fac * M_far *
                  ((Metric.diam Ω / r_min) * (Metric.boundaryDist Ω y / ‖x - y‖)) :=
                mul_le_mul_of_nonneg_left h_scale (by positivity)
            _ = (C_bar_fac * M_far * (Metric.diam Ω / r_min)) *
                  (Metric.boundaryDist Ω y / ‖x - y‖) := by ring
            _ ≤ C_2b * (Metric.boundaryDist Ω y / ‖x - y‖) :=
                mul_le_mul_of_nonneg_right h_coef_le (div_nonneg hdy_nn hnorm_pos.le)
        · have hy_ge : R_rmin ≤ Metric.boundaryDist Ω y := le_of_not_gt hy_strip
          have h1_le : 1 ≤ (Metric.diam Ω / R_rmin) * (Metric.boundaryDist Ω y / ‖x - y‖) := by
            have h_eq : (Metric.diam Ω / R_rmin) * (Metric.boundaryDist Ω y / ‖x - y‖) =
                (Metric.diam Ω / ‖x - y‖) * (Metric.boundaryDist Ω y / R_rmin) := by ring
            rw [h_eq]
            exact one_le_mul_of_one_le_of_one_le
              ((one_le_div hnorm_pos).mpr hle_diam) ((one_le_div hRrmin_pos).mpr hy_ge)
          have h_coef_le : M_far * (Metric.diam Ω / R_rmin) ≤ C_2b := by
            dsimp [C_2b]
            have h1 : 0 ≤ C_bar_fac * M_far * (Metric.diam Ω / r_min) := by positivity
            have h3 : 0 ≤ C_bar_fac * M_near := by positivity
            have h4 : 0 ≤ M_near / c_R := by positivity
            linarith
          calc boundaryGreenKernel 2 Ω x y ≤ M_far := h_far_xy
            _ = M_far * 1 := (mul_one _).symm
            _ ≤ M_far * ((Metric.diam Ω / R_rmin) * (Metric.boundaryDist Ω y / ‖x - y‖)) :=
                mul_le_mul_of_nonneg_left h1_le hMfar_nn
            _ = (M_far * (Metric.diam Ω / R_rmin)) * (Metric.boundaryDist Ω y / ‖x - y‖) := by
                ring
            _ ≤ C_2b * (Metric.boundaryDist Ω y / ‖x - y‖) :=
                mul_le_mul_of_nonneg_right h_coef_le (div_nonneg hdy_nn hnorm_pos.le)
      · -- Regime 2: `‖x - y‖ < r_min` (planar reflection + barrier at scale `r = ‖x - y‖`).
        set r : ℝ := ‖x - y‖ with hr_eq
        have hr_pos : 0 < r := hnorm_pos
        have hr_le1 : r ≤ 1 := h_near.le.trans hrmin_le1
        have hx_refl : x ∈ Metric.boundaryStrip Ω δ_refl := by
          refine Metric.mem_boundaryStrip_iff.mpr ⟨hx, ?_⟩
          have h1 : Metric.boundaryDist Ω x ≤ Metric.boundaryDist Ω y + dist x y :=
            sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω x y)).2
          have h2 : r < δ_refl / 4 := h_near.trans_le (min_le_right _ _)
          rw [dist_eq_norm] at h1
          linarith
        have hdx_le_3r : Metric.boundaryDist Ω x ≤ 3 * r := by
          have h1 : Metric.boundaryDist Ω x ≤ Metric.boundaryDist Ω y + dist x y :=
            sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω x y)).2
          rw [dist_eq_norm] at h1
          linarith
        obtain ⟨x_star, hxstar_not_cl, _, h_refl_g, h_refl_dist⟩ := h_refl hx_refl
        obtain ⟨R_r, Φ_r, hRr_pos, hcR_le_Rr, hRr_le_δbar, hRr_le_r4,
          hΦ_cd, hΦ_fr, hΦ_lap, hΦ_top, hΦ_sph, hΦ_eval⟩ := h_barrier hr_pos hr_le1
        have h_near_bd : ∀ {w : EuclideanSpace ℝ (Fin 2)},
            w ∈ Ω → r / 4 ≤ ‖w - x‖ → boundaryGreenKernel 2 Ω x w ≤ M_near := by
          intro w hwΩ hwx_ge
          have hwx_ne : w ≠ x := fun h ↦ by subst h; simp at hwx_ge; linarith
          have hwx_pos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwx_ne)
          have hwxstar_pos : 0 < ‖w - x_star‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxstar_not_cl (h ▸ subset_closure hwΩ))
          have htri_cond : ‖x - w‖ ≤ 2 * ‖x - x_star‖ + 2 * ‖w - x‖ := by
            rw [norm_sub_rev]
            have := norm_nonneg (x - x_star)
            linarith
          have h_ratio : ‖w - x_star‖ / ‖w - x‖ ≤ 7 + 12 * C_refl := by
            rw [div_le_iff₀ hwx_pos]
            have h1 := h_refl_dist hwΩ
            have h2 : C_refl * Metric.boundaryDist Ω x ≤ 12 * C_refl * ‖w - x‖ := by
              nlinarith only [hCrefl_pos, hdx_le_3r, hwx_ge]
            linarith
          have h_log_le : Real.log (‖w - x_star‖ / ‖w - x‖) ≤ Real.log (7 + 12 * C_refl) :=
            Real.log_le_log (div_pos hwxstar_pos hwx_pos) h_ratio
          have hpi_pos : 0 < 1 / (2 * Real.pi) := by positivity
          calc boundaryGreenKernel 2 Ω x w
              ≤ (1 / (2 * Real.pi)) * Real.log (‖w - x_star‖ / ‖w - x‖) + C_refl :=
                h_refl_g hwΩ hwx_ne htri_cond
            _ ≤ (1 / (2 * Real.pi)) * Real.log (7 + 12 * C_refl) + C_refl := by
                nlinarith only [hpi_pos, h_log_le]
            _ = M_near := rfl
        by_cases hy_strip : Metric.boundaryDist Ω y < R_r
        · have hy_mem : y ∈ Metric.boundaryStrip Ω R_r :=
            Metric.mem_boundaryStrip_iff.mpr ⟨hy, hy_strip⟩
          have hM_on : ∀ w ∈ closure (Metric.boundaryStrip Ω R_r) ∩
              Metric.closedBall y (r / 2 + R_r),
              w ∈ Ω → boundaryGreenKernel 2 Ω x w ≤ M_near := by
            intro w hw hwΩ
            have hwy : dist w y ≤ r / 2 + R_r := Metric.mem_closedBall.mp hw.2
            have hwx_ge : r / 4 ≤ ‖w - x‖ := by
              have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
              rw [dist_eq_norm, dist_comm x w, dist_eq_norm] at htri
              linarith
            exact h_near_bd hwΩ hwx_ge
          have hbar := IsC2Domain.exists_collar_barrier_bound hΩ
            hclo_pos hrW_pos hW_open hball_W
            hr_pos hRr_pos hRr_le_δbar hRr_le_r4
            hΦ_cd hΦ_fr hΦ_lap hΦ_top hΦ_sph hΦ_eval hx hy_mem le_rfl hMnear_pos.le hM_on
          have h_coef_le : C_bar_fac * M_near ≤ C_2b := by
            dsimp [C_2b]
            have h1 : 0 ≤ C_bar_fac * M_far * (Metric.diam Ω / r_min) := by positivity
            have h2 : 0 ≤ M_far * (Metric.diam Ω / R_rmin) := by positivity
            have h4 : 0 ≤ M_near / c_R := by positivity
            linarith
          calc boundaryGreenKernel 2 Ω x y
              ≤ C_bar_fac * M_near * (Metric.boundaryDist Ω y / r) :=
                hbar.trans_eq (by dsimp [C_bar_fac]; ring)
            _ ≤ C_2b * (Metric.boundaryDist Ω y / r) :=
                mul_le_mul_of_nonneg_right h_coef_le (div_nonneg hdy_nn hr_pos.le)
        · have hy_ge : R_r ≤ Metric.boundaryDist Ω y := le_of_not_gt hy_strip
          have hyx_ge : r / 4 ≤ ‖y - x‖ := by
            rw [norm_sub_rev]; linarith
          have h1_le : 1 ≤ (1 / c_R) * (Metric.boundaryDist Ω y / r) := by
            have h_eq : (1 / c_R) * (Metric.boundaryDist Ω y / r) =
                Metric.boundaryDist Ω y / (c_R * r) := by ring
            rw [h_eq, one_le_div (mul_pos hcR_pos hr_pos)]
            exact hcR_le_Rr.trans hy_ge
          have h_coef_le : M_near / c_R ≤ C_2b := by
            dsimp [C_2b]
            have h1 : 0 ≤ C_bar_fac * M_far * (Metric.diam Ω / r_min) := by positivity
            have h2 : 0 ≤ M_far * (Metric.diam Ω / R_rmin) := by positivity
            have h3 : 0 ≤ C_bar_fac * M_near := by positivity
            linarith
          calc boundaryGreenKernel 2 Ω x y ≤ M_near := h_near_bd hy hyx_ge
            _ = M_near * 1 := (mul_one _).symm
            _ ≤ M_near * ((1 / c_R) * (Metric.boundaryDist Ω y / r)) :=
                mul_le_mul_of_nonneg_left h1_le hMnear_pos.le
            _ = (M_near / c_R) * (Metric.boundaryDist Ω y / r) := by ring
            _ ≤ C_2b * (Metric.boundaryDist Ω y / r) :=
                mul_le_mul_of_nonneg_right h_coef_le (div_nonneg hdy_nn hr_pos.le)
    · intro h; omega
  · -- Dimension `3 ≤ N`.
    let C_3b : ℝ :=
      max C_int
        ((C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2)) + C_int / c_R) *
          max 1 (Metric.diam Ω) + 1)
    have hC3_pos : 0 < C_3b := lt_of_lt_of_le hCint_pos (le_max_left _ _)
    refine ⟨C_3b, hC3_pos, ?_, ?_, ?_⟩
    · intro h; omega
    · intro h; omega
    · intro _ x y hx hy hxy
      rw [mul_min_of_nonneg _ _ hC3_pos.le]
      refine le_min ?_ ?_
      · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        exact (h_int3 hN3 hx hy hxy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_pos_of_pos hnorm_pos _).le)
      · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
        have hexp_neg : 2 - (N : ℝ) ≤ 0 := by
          have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
          linarith
        have hrpow2_pos : 0 < ‖x - y‖ ^ (2 - (N : ℝ)) := Real.rpow_pos_of_pos hnorm_pos _
        set r' : ℝ := min ‖x - y‖ 1 with hr'_eq
        have hr'_pos : 0 < r' := lt_min hnorm_pos zero_lt_one
        have hr'_le1 : r' ≤ 1 := min_le_right _ _
        have hr'_le_xy : r' ≤ ‖x - y‖ := min_le_left _ _
        obtain ⟨R_r', Φ_r', hRr'_pos, hcR_le_Rr', hRr'_le_δbar, hRr'_le_r'4,
          hΦ_cd, hΦ_fr, hΦ_lap, hΦ_top, hΦ_sph, hΦ_eval⟩ := h_barrier hr'_pos hr'_le1
        have h_scale_r' : Metric.boundaryDist Ω y * (‖x - y‖ ^ (2 - (N : ℝ)) / r') ≤
            max 1 (Metric.diam Ω) * (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))) := by
          calc Metric.boundaryDist Ω y * (‖x - y‖ ^ (2 - (N : ℝ)) / r')
              ≤ Metric.boundaryDist Ω y *
                  (max 1 (Metric.diam Ω) * ‖x - y‖ ^ (1 - (N : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (rpow_two_sub_div_le hΩ.isBounded hx hy hxy hr'_eq) hdy_nn
            _ = max 1 (Metric.diam Ω) *
                  (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))) := by ring
        by_cases hy_strip : Metric.boundaryDist Ω y < R_r'
        · have hy_mem : y ∈ Metric.boundaryStrip Ω R_r' :=
            Metric.mem_boundaryStrip_iff.mpr ⟨hy, hy_strip⟩
          let M_ref : ℝ := C_int * 4 ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ))
          have hM_nn : 0 ≤ M_ref := by positivity
          have hM_on : ∀ w ∈ closure (Metric.boundaryStrip Ω R_r') ∩
              Metric.closedBall y (r' / 2 + R_r'),
              w ∈ Ω → boundaryGreenKernel N Ω x w ≤ M_ref := by
            intro w hw hwΩ
            have hwy : dist w y ≤ r' / 2 + R_r' := Metric.mem_closedBall.mp hw.2
            have hwx_ge : (1 / 4 : ℝ) * ‖x - y‖ ≤ ‖w - x‖ := by
              have htri : dist x y ≤ dist x w + dist w y := dist_triangle x w y
              rw [dist_eq_norm, dist_comm x w, dist_eq_norm] at htri
              linarith
            have hwx_ne : x ≠ w := fun h ↦ by subst h; simp at hwx_ge; linarith
            have h_rpow_le : ‖x - w‖ ^ (2 - (N : ℝ)) ≤
                4 ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ)) := by
              rw [norm_sub_rev]
              calc ‖w - x‖ ^ (2 - (N : ℝ))
                  ≤ ((1 / 4 : ℝ) * ‖x - y‖) ^ (2 - (N : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) hwx_ge hexp_neg
                _ = (1 / 4 : ℝ) ^ (2 - (N : ℝ)) * ‖x - y‖ ^ (2 - (N : ℝ)) :=
                    Real.mul_rpow (by positivity) hnorm_pos.le
                _ = 4 ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ)) := by
                    congr 1
                    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                    congr 1; ring
            calc boundaryGreenKernel N Ω x w
                ≤ C_int * ‖x - w‖ ^ (2 - (N : ℝ)) := h_int3 hN3 hx hwΩ hwx_ne
              _ ≤ C_int * (4 ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ))) :=
                  mul_le_mul_of_nonneg_left h_rpow_le hCint_pos.le
              _ = M_ref := by ring
          have hbar := IsC2Domain.exists_collar_barrier_bound hΩ
            hclo_pos hrW_pos hW_open hball_W
            hr'_pos hRr'_pos hRr'_le_δbar hRr'_le_r'4
            hΦ_cd hΦ_fr hΦ_lap hΦ_top hΦ_sph hΦ_eval hx hy_mem hr'_le_xy hM_nn hM_on
          have h_coef_le : C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2)) *
              max 1 (Metric.diam Ω) ≤ C_3b := by
            have h1 : (C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2)) + C_int / c_R) *
                max 1 (Metric.diam Ω) + 1 ≤ C_3b := le_max_right _ _
            have h2 : 0 ≤ (C_int / c_R) * max 1 (Metric.diam Ω) := by positivity
            linarith
          calc boundaryGreenKernel N Ω x y
              ≤ C_bar_fac * M_ref * (Metric.boundaryDist Ω y / r') :=
                hbar.trans_eq (by dsimp [C_bar_fac]; ring)
            _ = (C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2))) *
                  (Metric.boundaryDist Ω y * (‖x - y‖ ^ (2 - (N : ℝ)) / r')) := by
                dsimp [M_ref]; ring
            _ ≤ (C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2))) *
                  (max 1 (Metric.diam Ω) *
                    (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ)))) :=
                mul_le_mul_of_nonneg_left h_scale_r' (by positivity)
            _ = (C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2)) * max 1 (Metric.diam Ω)) *
                  (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))) := by ring
            _ ≤ C_3b * (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))) :=
                mul_le_mul_of_nonneg_right h_coef_le (by positivity)
        · have hy_ge : R_r' ≤ Metric.boundaryDist Ω y := le_of_not_gt hy_strip
          have h1_le : 1 ≤ (1 / c_R) * (Metric.boundaryDist Ω y / r') := by
            have h_eq : (1 / c_R) * (Metric.boundaryDist Ω y / r') =
                Metric.boundaryDist Ω y / (c_R * r') := by ring
            rw [h_eq, one_le_div (mul_pos hcR_pos hr'_pos)]
            exact hcR_le_Rr'.trans hy_ge
          have h_coef_le : (C_int / c_R) * max 1 (Metric.diam Ω) ≤ C_3b := by
            have h1 : (C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2)) + C_int / c_R) *
                max 1 (Metric.diam Ω) + 1 ≤ C_3b := le_max_right _ _
            have h2 : 0 ≤ C_bar_fac * (C_int * 4 ^ ((N : ℝ) - 2)) *
                max 1 (Metric.diam Ω) := by positivity
            linarith
          calc boundaryGreenKernel N Ω x y
              ≤ C_int * ‖x - y‖ ^ (2 - (N : ℝ)) := h_int3 hN3 hx hy hxy
            _ = C_int * ‖x - y‖ ^ (2 - (N : ℝ)) * 1 := (mul_one _).symm
            _ ≤ C_int * ‖x - y‖ ^ (2 - (N : ℝ)) *
                  ((1 / c_R) * (Metric.boundaryDist Ω y / r')) :=
                mul_le_mul_of_nonneg_left h1_le (by positivity)
            _ = (C_int / c_R) *
                  (Metric.boundaryDist Ω y * (‖x - y‖ ^ (2 - (N : ℝ)) / r')) := by ring
            _ ≤ (C_int / c_R) *
                  (max 1 (Metric.diam Ω) *
                    (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ)))) :=
                mul_le_mul_of_nonneg_left h_scale_r' (by positivity)
            _ = ((C_int / c_R) * max 1 (Metric.diam Ω)) *
                  (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))) := by ring
            _ ≤ C_3b * (Metric.boundaryDist Ω y * ‖x - y‖ ^ (1 - (N : ℝ))) :=
                mul_le_mul_of_nonneg_right h_coef_le (by positivity)

/-- **Interior-to-boundary harmonic gradient estimate for the Dirichlet Green kernel.**
On any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), there exists `C₁ > 0` depending only on `Ω`
such that for all `x, y ∈ Ω` with `x ≠ y`, the function `z ↦ boundaryGreenKernel N Ω z y` is
Fréchet differentiable at `x` with
`‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
  C₁ * min (‖x - y‖ ^ (1 - (N : ℝ))) (Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(N : ℝ)))`,
and consequently for every `β' ∈ (0, 1)`,
`‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
  C₁ * (Metric.boundaryDist Ω y) ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β')`. -/
theorem IsC2Domain.exists_boundaryGreenKernel_gradient_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x ∧
        ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
          C₁ * min (‖x - y‖ ^ (1 - (N : ℝ)))
            (Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(N : ℝ))) ∧
        ∀ {β' : ℝ}, 0 < β' → β' < 1 →
          ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
            C₁ * (Metric.boundaryDist Ω y) ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β') := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨C₀, hC₀_pos, h_kel1, h_kel2, h_kel3⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_kelvin_bound hΩ
  obtain ⟨δ_bar, c_lo, c_hi, c_R, r_W, _, W, _,
    hδbar_pos, hclo_pos, hclo_le_chi, hcR_pos, _, hrW_pos, _, hW_open, _, hball_W,
    _, _, _, _, h_barrier⟩ := IsC2Domain.exists_superharmonic_collar_barrier hΩ
  have hchi_pos : 0 < c_hi := hclo_pos.trans_le hclo_le_chi
  have hmin_clo_pos : 0 < min c_lo 1 := lt_min hclo_pos zero_lt_one
  let C_bar_fac : ℝ := c_hi / min c_lo 1
  have hCbar_pos : 0 < C_bar_fac := div_pos hchi_pos hmin_clo_pos
  let C_ell : ℝ := (2 : ℝ) ^ N * (N : ℝ)
  have hCell_pos : 0 < C_ell := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  let C_bnd : ℝ := 6 * max C_bar_fac (1 / c_R)
  have hCbnd_pos : 0 < C_bnd := by positivity
  suffices h_grad : ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x ∧
        ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
          C₁ * min (‖x - y‖ ^ (1 - (N : ℝ)))
            (Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(N : ℝ))) by
    obtain ⟨C₁, hC₁_pos, h_main⟩ := h_grad
    refine ⟨C₁, hC₁_pos, fun {x y} hx hy hxy ↦ ?_⟩
    obtain ⟨hdiff, hmin_bd⟩ := h_main hx hy hxy
    refine ⟨hdiff, hmin_bd, fun {β'} hβ0 hβ1 ↦ ?_⟩
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
    set a : ℝ := ‖x - y‖ ^ (1 - (N : ℝ))
    set b : ℝ := Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(N : ℝ))
    have ha_nn : 0 ≤ a := (Real.rpow_pos_of_pos hnorm_pos _).le
    have hb_nn : 0 ≤ b := mul_nonneg hdy_nn (Real.rpow_pos_of_pos hnorm_pos _).le
    have h_interp : min a b ≤ a ^ β' * b ^ (1 - β') := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab]
        calc a = a ^ (β' + (1 - β')) := by ring_nf; rw [Real.rpow_one]
          _ = a ^ β' * a ^ (1 - β') := Real.rpow_add_of_nonneg ha_nn hβ0.le (by linarith)
          _ ≤ a ^ β' * b ^ (1 - β') :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ha_nn hab (by linarith))
                (Real.rpow_nonneg ha_nn _)
      · rw [min_eq_right hba]
        calc b = b ^ (β' + (1 - β')) := by ring_nf; rw [Real.rpow_one]
          _ = b ^ β' * b ^ (1 - β') := Real.rpow_add_of_nonneg hb_nn hβ0.le (by linarith)
          _ ≤ a ^ β' * b ^ (1 - β') :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hb_nn hba hβ0.le)
                (Real.rpow_nonneg hb_nn _)
    have h_alg : a ^ β' * b ^ (1 - β') =
        (Metric.boundaryDist Ω y) ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β') := by
      dsimp [a, b]
      rw [Real.mul_rpow hdy_nn (Real.rpow_pos_of_pos hnorm_pos _).le,
        ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_mul hnorm_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hnorm_pos.le]
      have h_comb : ‖x - y‖ ^ ((1 - (N : ℝ)) * β') *
          ((Metric.boundaryDist Ω y) ^ (1 - β') * ‖x - y‖ ^ (-(N : ℝ) * (1 - β'))) =
          (Metric.boundaryDist Ω y) ^ (1 - β') *
            (‖x - y‖ ^ ((1 - (N : ℝ)) * β') * ‖x - y‖ ^ (-(N : ℝ) * (1 - β'))) := by ring
      rw [h_comb, ← Real.rpow_add hnorm_pos]
      congr 2; ring
    calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖
        ≤ C₁ * min a b := hmin_bd
      _ ≤ C₁ * (a ^ β' * b ^ (1 - β')) := mul_le_mul_of_nonneg_left h_interp hC₁_pos.le
      _ = C₁ * (Metric.boundaryDist Ω y) ^ (1 - β') / ‖x - y‖ ^ ((N : ℝ) - β') := by
          rw [h_alg]; ring
  -- Collar comparison helper when `Metric.boundaryDist Ω x < ‖x - y‖`.
  have h_collar_ball : ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      Metric.boundaryDist Ω x < ‖x - y‖ →
      ∀ {M_ref : ℝ}, 0 ≤ M_ref →
      (∀ {w : EuclideanSpace ℝ (Fin N)}, w ∈ Ω →
        dist w x ≤ (7 / 8 : ℝ) * ‖x - y‖ → boundaryGreenKernel N Ω y w ≤ M_ref) →
      ∀ z ∈ Metric.ball x (2 * min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4)),
        boundaryGreenKernel N Ω y z ≤
          C_bnd * M_ref * (min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4) /
            min (‖x - y‖ / 2) 1) := by
    intro x y hx hy hxy hdx_lt_r M_ref hM_nn hM_ball z hz
    set r : ℝ := ‖x - y‖ with hr_eq
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set s : ℝ := min (Metric.boundaryDist Ω x / 4) (r / 4) with hs_eq
    have hdx_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_eq_dx : s = Metric.boundaryDist Ω x / 4 :=
      min_eq_left (div_le_div_of_nonneg_right hdx_lt_r.le (by norm_num))
    have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
    have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist (by linarith)
    have hdz_le_6s : Metric.boundaryDist Ω z ≤ 6 * s := by
      have h1 : Metric.boundaryDist Ω z ≤ Metric.boundaryDist Ω x + dist z x :=
        sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω z x)).2
      linarith
    set r' : ℝ := min (r / 2) 1 with hr'_eq
    have hr'_pos : 0 < r' := lt_min (by positivity) zero_lt_one
    have hr'_le1 : r' ≤ 1 := min_le_right _ _
    have hr'_le_r2 : r' ≤ r / 2 := min_le_left _ _
    obtain ⟨R_r', Φ_r', hRr'_pos, hcR_le_Rr', hRr'_le_δbar, hRr'_le_r'4,
      hΦ_cd, hΦ_fr, hΦ_lap, hΦ_top, hΦ_sph, hΦ_eval⟩ := h_barrier hr'_pos hr'_le1
    have hyz_ge_r' : r' ≤ ‖y - z‖ := by
      have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
      rw [dist_comm y x, dist_eq_norm, dist_eq_norm] at htri
      linarith
    by_cases hz_strip : Metric.boundaryDist Ω z < R_r'
    · have hz_mem : z ∈ Metric.boundaryStrip Ω R_r' :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_strip⟩
      have hM_on : ∀ w ∈ closure (Metric.boundaryStrip Ω R_r') ∩
          Metric.closedBall z (r' / 2 + R_r'),
          w ∈ Ω → boundaryGreenKernel N Ω y w ≤ M_ref := by
            intro w hw hwΩ
            have hwz : dist w z ≤ r' / 2 + R_r' := Metric.mem_closedBall.mp hw.2
            have hwx : dist w x ≤ (7 / 8 : ℝ) * r := by
              calc dist w x ≤ dist w z + dist z x := dist_triangle w z x
                _ ≤ (r' / 2 + R_r') + 2 * s := add_le_add hwz hz_dist.le
                _ ≤ (3 / 4 : ℝ) * r' + r / 2 := by linarith
                _ ≤ (3 / 4 : ℝ) * (r / 2) + r / 2 := by linarith
                _ = (7 / 8 : ℝ) * r := by ring
            exact hM_ball hwΩ hwx
      have hbar := IsC2Domain.exists_collar_barrier_bound hΩ
        hclo_pos hrW_pos hW_open hball_W
        hr'_pos hRr'_pos hRr'_le_δbar hRr'_le_r'4
        hΦ_cd hΦ_fr hΦ_lap hΦ_top hΦ_sph hΦ_eval hy hz_mem hyz_ge_r' hM_nn hM_on
      have hfac_le : C_bar_fac ≤ max C_bar_fac (1 / c_R) := le_max_left _ _
      calc boundaryGreenKernel N Ω y z
          ≤ C_bar_fac * M_ref * (Metric.boundaryDist Ω z / r') :=
            hbar.trans_eq (by dsimp [C_bar_fac]; ring)
        _ ≤ C_bar_fac * M_ref * ((6 * s) / r') :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hdz_le_6s hr'_pos.le) (by positivity)
        _ = (6 * C_bar_fac) * M_ref * (s / r') := by ring
        _ ≤ C_bnd * M_ref * (s / r') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hM_nn)
              (div_nonneg hs_pos.le hr'_pos.le)
    · have hz_ge : R_r' ≤ Metric.boundaryDist Ω z := le_of_not_gt hz_strip
      have hzx_le : dist z x ≤ (7 / 8 : ℝ) * r := by linarith
      have h1_le : 1 ≤ (1 / c_R) * (Metric.boundaryDist Ω z / r') := by
        have h_eq : (1 / c_R) * (Metric.boundaryDist Ω z / r') =
            Metric.boundaryDist Ω z / (c_R * r') := by ring
        rw [h_eq, one_le_div (mul_pos hcR_pos hr'_pos)]
        exact hcR_le_Rr'.trans hz_ge
      have hfac_le : 1 / c_R ≤ max C_bar_fac (1 / c_R) := le_max_right _ _
      calc boundaryGreenKernel N Ω y z
          ≤ M_ref := hM_ball hzΩ hzx_le
        _ = M_ref * 1 := (mul_one _).symm
        _ ≤ M_ref * ((1 / c_R) * (Metric.boundaryDist Ω z / r')) :=
            mul_le_mul_of_nonneg_left h1_le hM_nn
        _ ≤ M_ref * ((1 / c_R) * ((6 * s) / r')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hdz_le_6s hr'_pos.le) (by positivity)) hM_nn
        _ = (6 * (1 / c_R)) * M_ref * (s / r') := by ring
        _ ≤ C_bnd * M_ref * (s / r') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hM_nn)
              (div_nonneg hs_pos.le hr'_pos.le)
  -- Interior elliptic gradient helper on `Metric.ball x (2 * s)`.
  have h_ball_grad : ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ z ∈ Metric.ball x (2 * min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4)),
        boundaryGreenKernel N Ω y z ≤ M) →
      DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x ∧
      ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖ ≤
        C_ell * M / min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4) := by
    intro x y hx hy hxy M hM_nn hM_bd
    set r : ℝ := ‖x - y‖ with hr_eq
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set s : ℝ := min (Metric.boundaryDist Ω x / 4) (r / 4) with hs_eq
    have hdx_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have h_symm_fn : (fun z ↦ boundaryGreenKernel N Ω z y) = boundaryGreenKernel N Ω y :=
      funext fun z ↦ boundaryGreenKernel_symm hΩ z y
    have h_harm_ball : HarmonicOnNhd (fun z ↦ boundaryGreenKernel N Ω z y)
        (Metric.ball x (2 * s)) := by
      rw [h_symm_fn]
      intro z hz
      have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
      have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist
        (hz_dist.trans_le (by linarith [min_le_left (Metric.boundaryDist Ω x / 4) (r / 4)]))
      have hzy : z ≠ y := by
        intro hzy
        subst hzy
        rw [dist_comm, dist_eq_norm] at hz_dist
        linarith [min_le_right (Metric.boundaryDist Ω x / 4) (r / 4)]
      exact harmonicOnNhd_boundaryGreenKernel hΩ hy z ⟨hzΩ, hzy⟩
    have hdiff : DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x :=
      (h_harm_ball x (Metric.mem_ball_self (by positivity))).1.differentiableAt (by norm_num)
    have habs_bd : ∀ z ∈ Metric.ball x (2 * s),
        |boundaryGreenKernel N Ω z y| ≤ M := by
      intro z hz
      rw [abs_of_nonneg (boundaryGreenKernel_nonneg hΩ z y), boundaryGreenKernel_symm hΩ]
      exact hM_bd z hz
    have hgrad_le := norm_fderiv_harmonicOnNhd_le_of_norm_le h_harm_ball hs_pos habs_bd
    exact ⟨hdiff, hgrad_le⟩
  have h_inv_r' : ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      1 / min (‖x - y‖ / 2) 1 ≤ 2 * max 1 (Metric.diam Ω) / ‖x - y‖ := by
    intro x y hx hy hxy
    have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle_diam : ‖x - y‖ ≤ Metric.diam Ω :=
      norm_sub_le_diam_of_mem_closure hΩ.isBounded (subset_closure hx) (subset_closure hy)
    rcases le_total (‖x - y‖ / 2) 1 with hle1 | hge1
    · rw [min_eq_left hle1, one_div, inv_div]
      exact div_le_div_of_nonneg_right
        (by linarith only [le_max_left (1 : ℝ) (Metric.diam Ω)]) hr_pos.le
    · rw [min_eq_right hge1, div_one, le_div_iff₀ hr_pos]
      have h1 : 1 ≤ max 1 (Metric.diam Ω) := le_max_left _ _
      have h2 : Metric.diam Ω ≤ max 1 (Metric.diam Ω) := le_max_right _ _
      linarith
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
  · -- Dimension `N = 1`.
    subst hN1
    let C₁ : ℝ :=
      max 1 (max (8 * C₀) (2 * C_ell * C_bnd * C₀ * max 1 (Metric.diam Ω) + 1))
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C₁, hC₁_pos, fun {x y} hx hy hxy ↦ ?_⟩
    set r : ℝ := ‖x - y‖ with hr_eq
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
    set s : ℝ := min (Metric.boundaryDist Ω x / 4) (r / 4) with hs_eq
    have hdx_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have h_symm_fn : (fun z ↦ boundaryGreenKernel 1 Ω z y) = boundaryGreenKernel 1 Ω y :=
      funext fun z ↦ boundaryGreenKernel_symm hΩ z y
    have hdiff : DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel 1 Ω z y) x := by
      rw [h_symm_fn]
      exact (harmonicOnNhd_boundaryGreenKernel hΩ hy x ⟨hx, hxy⟩).1.differentiableAt (by norm_num)
    refine ⟨hdiff, ?_⟩
    have hr1 : r ^ (1 - ((1 : ℕ) : ℝ)) = 1 := by norm_num
    have hrm1 : r ^ (-((1 : ℕ) : ℝ)) = r⁻¹ := by rw [Nat.cast_one, Real.rpow_neg_one]
    rw [hr1, hrm1, ← div_eq_mul_inv, mul_min_of_nonneg _ _ hC₁_pos.le]
    refine le_min ?_ ?_
    · -- In `N = 1`, `‖∇_x G_1(x, y)‖ ≤ 1 ≤ C₁ * 1` via `G_1(z, y) = Γ_1(z - y) - h^y(z)`.
      have hev_eq : (fun z ↦ boundaryGreenKernel 1 Ω z y) =ᶠ[𝓝 x]
          fun z ↦ fundamentalSolution 1 (z - y) - boundaryGreenCorrector 1 Ω y z := by
        filter_upwards [Metric.ball_mem_nhds x (half_pos (lt_min hdx_pos hr_pos))] with z hz
        have hz_dist : dist z x < min (Metric.boundaryDist Ω x) r / 2 := Metric.mem_ball.mp hz
        have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist
          (hz_dist.trans_le (by linarith [min_le_left (Metric.boundaryDist Ω x) r]))
        have hzy : z ≠ y := fun hzy ↦ by
          subst hzy; rw [dist_comm, dist_eq_norm] at hz_dist
          linarith [min_le_right (Metric.boundaryDist Ω x) r]
        rw [boundaryGreenKernel_symm hΩ, boundaryGreenKernel_eq_sub hy hzΩ hzy.symm,
          fundamentalSolution_sub_comm y z]
      have hdiff_Γ : DifferentiableAt ℝ (fun z ↦ fundamentalSolution 1 (z - y)) x :=
        ((contDiffAt_fundamentalSolution (N := 1) (hN := le_rfl) (z := x - y)
          (hz := sub_ne_zero.mpr hxy) (k := 2)).differentiableAt (by norm_num)).comp x
          (differentiableAt_id.sub (differentiableAt_const y))
      have hdiff_hy : DifferentiableAt ℝ (boundaryGreenCorrector 1 Ω y) x :=
        (harmonicOnNhd_boundaryGreenCorrector hΩ hy x hx).1.differentiableAt (by norm_num)
      have h_norm_Γ : ‖fderiv ℝ (fun z ↦ fundamentalSolution 1 (z - y)) x‖ ≤ 1 / 2 := by
        have h_id_sub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z - y)
            (ContinuousLinearMap.id ℝ _) x := by
          convert (hasFDerivAt_id x).sub (hasFDerivAt_const y x) using 1
          · rfl
          · exact (sub_zero _).symm
        have hS0 : TauCeti.roundSphereVolume 0 = 2 := by
          rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 0]
          norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
          exact mul_div_cancel_right₀ 2 (Real.sqrt_ne_zero'.mpr Real.pi_pos)
        rw [show (fun z ↦ fundamentalSolution 1 (z - y)) =
              (fundamentalSolution 1) ∘ fun z ↦ z - y from rfl,
          fderiv_comp x ((contDiffAt_fundamentalSolution (N := 1) (hN := le_rfl)
            (z := x - y) (hz := sub_ne_zero.mpr hxy) (k := 2)).differentiableAt (by norm_num))
            h_id_sub.differentiableAt, h_id_sub.fderiv, ContinuousLinearMap.comp_id,
          norm_fderiv_fundamentalSolution le_rfl (sub_ne_zero.mpr hxy), hS0]
        norm_num
      have h_norm_hy : ‖fderiv ℝ (boundaryGreenCorrector 1 Ω y) x‖ ≤ 1 / 2 := by
        let v₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
        have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
        let S_plus : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • v₀ ∉ Ω}
        let S_minus : Set ℝ := {t : ℝ | 0 ≤ t ∧ x - t • v₀ ∉ Ω}
        have hSp_closed : IsClosed S_plus := isClosed_Ici.inter
          (hΩ.isOpen.isClosed_compl.preimage
            (continuous_const.add (continuous_id.smul continuous_const)))
        have hSm_closed : IsClosed S_minus := isClosed_Ici.inter
          (hΩ.isOpen.isClosed_compl.preimage
            (continuous_const.sub (continuous_id.smul continuous_const)))
        have hSp_ne : S_plus.Nonempty := by
          refine ⟨Metric.diam Ω + 1, by linarith [Metric.diam_nonneg (s := Ω)], fun hmem ↦ ?_⟩
          have h1 : dist (x + (Metric.diam Ω + 1) • v₀) x ≤ Metric.diam Ω :=
            Metric.dist_le_diam_of_mem hΩ.isBounded hmem hx
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [Metric.diam_nonneg (s := Ω)]), hv₀_norm, mul_one] at h1
          linarith
        have hSm_ne : S_minus.Nonempty := by
          refine ⟨Metric.diam Ω + 1, by linarith [Metric.diam_nonneg (s := Ω)], fun hmem ↦ ?_⟩
          have h1 : dist (x - (Metric.diam Ω + 1) • v₀) x ≤ Metric.diam Ω :=
            Metric.dist_le_diam_of_mem hΩ.isBounded hmem hx
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [Metric.diam_nonneg (s := Ω)]), hv₀_norm, mul_one] at h1
          linarith
        set t_p : ℝ := sInf S_plus
        set t_m : ℝ := sInf S_minus
        have htp_mem : t_p ∈ S_plus := hSp_closed.csInf_mem hSp_ne ⟨0, fun _ ht ↦ ht.1⟩
        have htm_mem : t_m ∈ S_minus := hSm_closed.csInf_mem hSm_ne ⟨0, fun _ ht ↦ ht.1⟩
        have htp_pos : 0 < t_p := lt_of_le_of_ne htp_mem.1
          (fun h ↦ htp_mem.2 (by rw [← h, zero_smul, add_zero]; exact hx))
        have htm_pos : 0 < t_m := lt_of_le_of_ne htm_mem.1
          (fun h ↦ htm_mem.2 (by rw [← h, zero_smul, sub_zero]; exact hx))
        have h_ioo_mem : ∀ t ∈ Set.Ioo (-t_m) t_p, x + t • v₀ ∈ Ω := by
          intro t ht
          rcases le_or_gt 0 t with ht0 | ht0
          · by_contra hnot
            exact (notMem_of_lt_csInf (s := S_plus) ht.2 ⟨0, fun _ h ↦ h.1⟩) ⟨ht0, hnot⟩
          · by_contra hnot
            have h1 : x - (-t) • v₀ ∉ Ω := by rwa [neg_smul, sub_neg_eq_add]
            exact (notMem_of_lt_csInf (s := S_minus) (by linarith [ht.1]) ⟨0, fun _ h ↦ h.1⟩)
              ⟨by linarith, h1⟩
        have htp_cl : x + t_p • v₀ ∈ closure Ω := by
          rw [mem_closure_iff_seq_limit]
          refine ⟨fun n : ℕ ↦ x + (t_p - (t_p / 2) / (n + 1 : ℝ)) • v₀,
            fun n ↦ h_ioo_mem _ ⟨?_, ?_⟩, ?_⟩
          · have : (t_p / 2) / (n + 1 : ℝ) ≤ t_p / 2 :=
              div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith
          · have : 0 < (t_p / 2) / (n + 1 : ℝ) := by positivity
            linarith
          · have hlim : Tendsto (fun n : ℕ ↦ t_p - (t_p / 2) / (n + 1 : ℝ)) atTop (𝓝 t_p) := by
              simpa [sub_zero] using (tendsto_const_nhds (x := t_p)).sub
                ((tendsto_const_nhds (x := t_p / 2)).div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            exact tendsto_const_nhds.add (hlim.smul_const v₀)
        have htm_cl : x + (-t_m) • v₀ ∈ closure Ω := by
          rw [mem_closure_iff_seq_limit]
          refine ⟨fun n : ℕ ↦ x + (-t_m + (t_m / 2) / (n + 1 : ℝ)) • v₀,
            fun n ↦ h_ioo_mem _ ⟨?_, ?_⟩, ?_⟩
          · have : 0 < (t_m / 2) / (n + 1 : ℝ) := by positivity
            linarith
          · have : (t_m / 2) / (n + 1 : ℝ) ≤ t_m / 2 :=
              div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith
          · have hlim : Tendsto (fun n : ℕ ↦ -t_m + (t_m / 2) / (n + 1 : ℝ)) atTop (𝓝 (-t_m)) := by
              simpa [add_zero] using (tendsto_const_nhds (x := -t_m)).add
                ((tendsto_const_nhds (x := t_m / 2)).div_atTop
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            exact tendsto_const_nhds.add (hlim.smul_const v₀)
        have htp_fr : x + t_p • v₀ ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨htp_cl, htp_mem.2⟩
        have htm_fr : x + (-t_m) • v₀ ∈ frontier Ω := by
          refine hΩ.isOpen.frontier_eq ▸ ⟨htm_cl, ?_⟩
          rw [neg_smul, ← sub_eq_add_neg]; exact htm_mem.2
        have h_icc_cl : MapsTo (fun t : ℝ ↦ x + t • v₀) (Set.Icc (-t_m) t_p) (closure Ω) := by
          intro t ht
          rcases eq_or_lt_of_le ht.1 with rfl | hgt
          · exact htm_cl
          · rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact htp_cl
            · exact subset_closure (h_ioo_mem t ⟨hgt, hlt⟩)
        let φ : ℝ → ℝ := fun t ↦ boundaryGreenCorrector 1 Ω y (x + t • v₀)
        have hφ_cont : ContinuousOn φ (Set.Icc (-t_m) t_p) :=
          (continuousOn_boundaryGreenCorrector hΩ hy).comp
            (continuous_const.add (continuous_id.smul continuous_const)).continuousOn h_icc_cl
        have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v₀) v₀ t := by
          intro t
          simpa using ((hasDerivAt_id t).smul_const v₀).const_add x
        have hφ_deriv : ∀ t ∈ Set.Ioo (-t_m) t_p,
            HasDerivAt φ (fderiv ℝ (boundaryGreenCorrector 1 Ω y) (x + t • v₀) v₀) t := by
          intro t ht
          have h1 := ((harmonicOnNhd_boundaryGreenCorrector hΩ hy (x + t • v₀)
            (h_ioo_mem t ht)).1.differentiableAt (by norm_num)).hasFDerivAt
          exact h1.comp_hasDerivAt t (hline_deriv t)
        have hφ_deriv2 : ∀ t ∈ Set.Ioo (-t_m) t_p, HasDerivAt (deriv φ) 0 t := by
          intro t ht
          have hzΩ := h_ioo_mem t ht
          have hcd2 := (harmonicOnNhd_boundaryGreenCorrector hΩ hy (x + t • v₀) hzΩ).1
          have hlap0 :=
            (harmonicOnNhd_boundaryGreenCorrector hΩ hy (x + t • v₀) hzΩ).2.self_of_nhds
          rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
            (boundaryGreenCorrector 1 Ω y) (EuclideanSpace.basisFun (Fin 1) ℝ)] at hlap0
          dsimp only at hlap0
          rw [Fin.sum_univ_one] at hlap0
          have hb0 : (EuclideanSpace.basisFun (Fin 1) ℝ) 0 = v₀ := by simp [v₀]
          have h_it2 := iteratedFDeriv_two_apply (𝕜 := ℝ)
            (boundaryGreenCorrector 1 Ω y) (x + t • v₀) ![v₀, v₀]
          rw [hb0, h_it2] at hlap0
          have h_g_fderiv :=
            ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt
              (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v₀ (x + t • v₀))
          have h_ev : deriv φ =ᶠ[𝓝 t]
              fun s ↦ fderiv ℝ (boundaryGreenCorrector 1 Ω y) (x + s • v₀) v₀ := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
            exact (hφ_deriv s hs).deriv
          have hlap0' :
              (fderiv ℝ (fderiv ℝ (boundaryGreenCorrector 1 Ω y)) (x + t • v₀) v₀) v₀ = 0 := by
            simpa using hlap0
          simpa [hlap0'] using
            (h_g_fderiv.comp_hasDerivAt t (hline_deriv t)).congr_of_eventuallyEq h_ev
        have hderiv_const : ∀ t ∈ Set.Ioo (-t_m) t_p, deriv φ t = deriv φ 0 := by
          intro t ht
          exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
            (fun s hs ↦ (hφ_deriv2 s hs).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ (hφ_deriv2 s hs).deriv) ht ⟨by linarith, htp_pos⟩
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope φ (by linarith : -t_m < t_p)
          hφ_cont (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
        have hderiv0 : deriv φ 0 = (φ t_p - φ (-t_m)) / (t_p - (-t_m)) := by
          rw [← hderiv_const ξ hξ_mem, hξ_eq]
        have hslope_le : |deriv φ 0| ≤ 1 / 2 := by
          rw [hderiv0, abs_div, abs_of_pos (by linarith : 0 < t_p - (-t_m)),
            div_le_iff₀ (by linarith)]
          dsimp [φ]
          rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hy htp_fr,
            boundaryGreenCorrector_eq_of_mem_frontier hΩ hy htm_fr,
            fundamentalSolution_one, fundamentalSolution_one]
          have h_eq : -(1 / 2 : ℝ) * ‖y - (x + t_p • v₀)‖ -
              -(1 / 2 : ℝ) * ‖y - (x + (-t_m) • v₀)‖ =
              (1 / 2 : ℝ) * (‖y - (x + (-t_m) • v₀)‖ - ‖y - (x + t_p • v₀)‖) := by ring
          rw [h_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hdiff_norm : ‖(x + t_p • v₀) - (x + (-t_m) • v₀)‖ = t_p - (-t_m) := by
            rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith), hv₀_norm, mul_one]
          have habs_le : |‖y - (x + (-t_m) • v₀)‖ - ‖y - (x + t_p • v₀)‖| ≤
              ‖(x + t_p • v₀) - (x + (-t_m) • v₀)‖ := by
            calc |‖y - (x + (-t_m) • v₀)‖ - ‖y - (x + t_p • v₀)‖|
                ≤ ‖(y - (x + (-t_m) • v₀)) - (y - (x + t_p • v₀))‖ :=
                  abs_norm_sub_norm_le _ _
              _ = ‖(x + t_p • v₀) - (x + (-t_m) • v₀)‖ := by
                  rw [sub_sub_sub_cancel_left]
          exact mul_le_mul_of_nonneg_left (habs_le.trans_eq hdiff_norm) (by norm_num)
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
        have hw_eq : w = (w 0) • v₀ := by
          ext i; fin_cases i; simp [v₀]
        calc ‖fderiv ℝ (boundaryGreenCorrector 1 Ω y) x w‖
            = ‖(w 0) • fderiv ℝ (boundaryGreenCorrector 1 Ω y) x v₀‖ := by
              conv_lhs => rw [hw_eq, map_smul]
          _ = |w 0| * |deriv φ 0| := by
              rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                (hφ_deriv 0 ⟨by linarith, htp_pos⟩).deriv, zero_smul, add_zero]
          _ ≤ ‖w‖ * (1 / 2) := by
              have hw0 : |w 0| ≤ ‖w‖ := by
                conv_rhs => rw [hw_eq]
                rw [norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one]
              exact mul_le_mul hw0 hslope_le (abs_nonneg _) (norm_nonneg w)
          _ = (1 / 2) * ‖w‖ := mul_comm _ _
      calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 1 Ω z y) x‖
          = ‖fderiv ℝ (fun z ↦ fundamentalSolution 1 (z - y)) x -
              fderiv ℝ (boundaryGreenCorrector 1 Ω y) x‖ := by
            rw [hev_eq.fderiv_eq, fderiv_fun_sub hdiff_Γ hdiff_hy]
        _ ≤ ‖fderiv ℝ (fun z ↦ fundamentalSolution 1 (z - y)) x‖ +
              ‖fderiv ℝ (boundaryGreenCorrector 1 Ω y) x‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add h_norm_Γ h_norm_hy
        _ = 1 := by norm_num
        _ ≤ C₁ * 1 := (le_max_left _ _).trans_eq (mul_one C₁).symm
    · rcases le_or_gt r (Metric.boundaryDist Ω x) with hr_le_dx | hdx_lt_r
      · have hs_eq_r : s = r / 4 :=
          min_eq_right (div_le_div_of_nonneg_right hr_le_dx (by norm_num))
        have h_bd_dy : ∀ z ∈ Metric.ball x (2 * s),
            boundaryGreenKernel 1 Ω y z ≤ C₀ * Metric.boundaryDist Ω y := by
          intro z hz
          have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
          have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist
            (hz_dist.trans_le (by linarith [min_le_left (Metric.boundaryDist Ω x / 4) (r / 4)]))
          by_cases hyz : y = z
          · subst hyz; rw [boundaryGreenKernel_self]; positivity
          · exact (h_kel1 rfl hy hzΩ hyz).2.1
        obtain ⟨_, hgrad_dy⟩ := h_ball_grad hx hy hxy (by positivity) h_bd_dy
        have h_eq : C_ell * (C₀ * Metric.boundaryDist Ω y) / s =
            (8 * C₀) * (Metric.boundaryDist Ω y / r) := by
          rw [hs_eq_r]; dsimp [C_ell]; field_simp [hr_pos.ne']; ring
        rw [h_eq] at hgrad_dy
        have hC_le : 8 * C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
        exact hgrad_dy.trans
          (mul_le_mul_of_nonneg_right hC_le (div_nonneg hdy_nn hr_pos.le))
      · set r' : ℝ := min (r / 2) 1 with hr'_eq
        have hr'_pos : 0 < r' := lt_min (by positivity) zero_lt_one
        have h_col := h_collar_ball hx hy hxy hdx_lt_r
          (mul_nonneg hC₀_pos.le hdy_nn)
          (fun {w} hwΩ _ ↦ by
            by_cases hyw : y = w
            · subst hyw; rw [boundaryGreenKernel_self]; positivity
            · exact (h_kel1 rfl hy hwΩ hyw).2.1)
        obtain ⟨_, hgrad_col⟩ := h_ball_grad hx hy hxy (by positivity) h_col
        have h_simp : C_ell * (C_bnd * (C₀ * Metric.boundaryDist Ω y) * (s / r')) / s =
            (C_ell * C_bnd * C₀) * Metric.boundaryDist Ω y * (1 / r') := by
          field_simp [hs_pos.ne', hr'_pos.ne']
        rw [h_simp] at hgrad_col
        have hC_le : 2 * C_ell * C_bnd * C₀ * max 1 (Metric.diam Ω) ≤ C₁ := by
          have h1 : 2 * C_ell * C_bnd * C₀ * max 1 (Metric.diam Ω) + 1 ≤ C₁ :=
            (le_max_right _ _).trans (le_max_right _ _)
          linarith
        calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 1 Ω z y) x‖
            ≤ (C_ell * C_bnd * C₀) * Metric.boundaryDist Ω y * (1 / r') := hgrad_col
          _ ≤ (C_ell * C_bnd * C₀) * Metric.boundaryDist Ω y *
                (2 * max 1 (Metric.diam Ω) / r) :=
              mul_le_mul_of_nonneg_left (h_inv_r' hx hy hxy) (by positivity)
          _ = (2 * C_ell * C_bnd * C₀ * max 1 (Metric.diam Ω)) *
                (Metric.boundaryDist Ω y / r) := by ring
          _ ≤ C₁ * (Metric.boundaryDist Ω y / r) :=
              mul_le_mul_of_nonneg_right hC_le (div_nonneg hdy_nn hr_pos.le)
  · -- Dimension `N = 2`.
    subst hN2
    simpa only [Nat.cast_ofNat] using
      IsC2Domain.exists_boundaryGreenKernel_two_gradient_bound hΩ hC₀_pos
        (fun hx hy hxy ↦ h_kel2 rfl hx hy hxy)
  · -- Dimension `3 ≤ N`.
    let K_3_int : ℝ := C_ell * 4 * C₀ * 2 ^ ((N : ℝ) - 1)
    let K_3_bnd : ℝ :=
      2 * C_ell * C_bnd * C₀ * 8 ^ ((N : ℝ) - 1) * max 1 (Metric.diam Ω)
    let C₁ : ℝ := max K_3_int (K_3_bnd + 1)
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C₁, hC₁_pos, fun {x y} hx hy hxy ↦ ?_⟩
    set r : ℝ := ‖x - y‖ with hr_eq
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
    set s : ℝ := min (Metric.boundaryDist Ω x / 4) (r / 4) with hs_eq
    have hdx_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hexp1_neg : 1 - (N : ℝ) ≤ 0 := by linarith
    have hexp2_neg : 2 - (N : ℝ) ≤ 0 := by linarith
    have h_rpow_step1 : r ^ (2 - (N : ℝ)) / r = r ^ (1 - (N : ℝ)) := by
      have h1 : r ^ (2 - (N : ℝ)) = r ^ (1 - (N : ℝ)) * r ^ (1 : ℝ) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [Real.rpow_one] at h1
      rw [h1, mul_div_cancel_right₀ _ hr_pos.ne']
    have h_rpow_step0 : r ^ (1 - (N : ℝ)) / r = r ^ (-(N : ℝ)) := by
      have h1 : r ^ (1 - (N : ℝ)) = r ^ (-(N : ℝ)) * r ^ (1 : ℝ) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [Real.rpow_one] at h1
      rw [h1, mul_div_cancel_right₀ _ hr_pos.ne']
    rcases le_or_gt r (Metric.boundaryDist Ω x) with hr_le_dx | hdx_lt_r
    · have hs_eq_r : s = r / 4 :=
        min_eq_right (div_le_div_of_nonneg_right hr_le_dx (by norm_num))
      let M_3_int : ℝ :=
        C₀ * 2 ^ ((N : ℝ) - 1) *
          min (r ^ (2 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ)))
      have hM3_nn : 0 ≤ M_3_int := by
        have h1 : 0 ≤ r ^ (2 - (N : ℝ)) := (Real.rpow_pos_of_pos hr_pos _).le
        have h2 : 0 ≤ Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ)) :=
          mul_nonneg hdy_nn (Real.rpow_pos_of_pos hr_pos _).le
        exact mul_nonneg (by positivity) (le_min h1 h2)
      have h_bd_int : ∀ z ∈ Metric.ball x (2 * s), boundaryGreenKernel N Ω y z ≤ M_3_int := by
        intro z hz
        have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
        have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist
          (hz_dist.trans_le (by linarith [min_le_left (Metric.boundaryDist Ω x / 4) (r / 4)]))
        have hyz_ge : r / 2 ≤ ‖y - z‖ := by
          have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
          rw [dist_comm y x, dist_eq_norm, dist_eq_norm] at htri
          linarith
        have hyz_ne : y ≠ z := fun h ↦ by subst h; simp at hyz_ge; linarith
        have h1 : boundaryGreenKernel N Ω y z ≤
            C₀ * min (‖y - z‖ ^ (2 - (N : ℝ)))
              (Metric.boundaryDist Ω y * ‖y - z‖ ^ (1 - (N : ℝ))) := by
          rw [boundaryGreenKernel_symm hΩ]
          have h1' := h_kel3 hN3 hzΩ hy hyz_ne.symm
          rwa [norm_sub_rev] at h1'
        have hr2_le : ‖y - z‖ ^ (2 - (N : ℝ)) ≤ 2 ^ ((N : ℝ) - 1) * r ^ (2 - (N : ℝ)) := by
          calc ‖y - z‖ ^ (2 - (N : ℝ))
              ≤ ((1 / 2 : ℝ) * r) ^ (2 - (N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp2_neg
            _ = 2 ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) := by
                rw [Real.mul_rpow (by positivity) hr_pos.le, one_div,
                  Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                congr 2; ring
            _ ≤ 2 ^ ((N : ℝ) - 1) * r ^ (2 - (N : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (Real.rpow_pos_of_pos hr_pos _).le
        have hr1_le : ‖y - z‖ ^ (1 - (N : ℝ)) ≤ 2 ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) := by
          calc ‖y - z‖ ^ (1 - (N : ℝ))
              ≤ ((1 / 2 : ℝ) * r) ^ (1 - (N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp1_neg
            _ = 2 ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) := by
                rw [Real.mul_rpow (by positivity) hr_pos.le, one_div,
                  Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                congr 2; ring
        have hmin_le : min (‖y - z‖ ^ (2 - (N : ℝ)))
              (Metric.boundaryDist Ω y * ‖y - z‖ ^ (1 - (N : ℝ))) ≤
            2 ^ ((N : ℝ) - 1) *
              min (r ^ (2 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) := by
          rw [mul_min_of_nonneg _ _ (by positivity)]
          refine min_le_min hr2_le ?_
          calc Metric.boundaryDist Ω y * ‖y - z‖ ^ (1 - (N : ℝ))
              ≤ Metric.boundaryDist Ω y * (2 ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hr1_le hdy_nn
            _ = 2 ^ ((N : ℝ) - 1) * (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) := by
                ring
        calc boundaryGreenKernel N Ω y z
            ≤ C₀ * min (‖y - z‖ ^ (2 - (N : ℝ)))
                (Metric.boundaryDist Ω y * ‖y - z‖ ^ (1 - (N : ℝ))) := h1
          _ ≤ C₀ * (2 ^ ((N : ℝ) - 1) *
                min (r ^ (2 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left hmin_le hC₀_pos.le
          _ = M_3_int := by dsimp [M_3_int]; ring
      obtain ⟨hdiff, hgrad_int⟩ := h_ball_grad hx hy hxy hM3_nn h_bd_int
      refine ⟨hdiff, ?_⟩
      have h_eq : C_ell * M_3_int / s =
          K_3_int * (min (r ^ (2 - (N : ℝ)))
            (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) / r) := by
        rw [hs_eq_r]; dsimp [K_3_int, M_3_int]; field_simp [hr_pos.ne']
      rw [h_eq] at hgrad_int
      have h_min_div : min (r ^ (2 - (N : ℝ)))
            (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) / r =
          min (r ^ (1 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (-(N : ℝ))) := by
        rw [← min_div_div_right hr_pos.le, h_rpow_step1, mul_div_assoc, h_rpow_step0]
      rw [h_min_div] at hgrad_int
      exact hgrad_int.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (le_min (Real.rpow_pos_of_pos hr_pos _).le
            (mul_nonneg hdy_nn (Real.rpow_pos_of_pos hr_pos _).le)))
    · let M_3_bnd : ℝ :=
        C₀ * 8 ^ ((N : ℝ) - 1) *
          min (r ^ (2 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ)))
      have hM3_nn : 0 ≤ M_3_bnd := by
        have h1 : 0 ≤ r ^ (2 - (N : ℝ)) := (Real.rpow_pos_of_pos hr_pos _).le
        have h2 : 0 ≤ Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ)) :=
          mul_nonneg hdy_nn (Real.rpow_pos_of_pos hr_pos _).le
        exact mul_nonneg (by positivity) (le_min h1 h2)
      have h_ball_bd : ∀ {w : EuclideanSpace ℝ (Fin N)}, w ∈ Ω →
          dist w x ≤ (7 / 8 : ℝ) * r → boundaryGreenKernel N Ω y w ≤ M_3_bnd := by
        intro w hwΩ hwx
        have hyw_ge : (1 / 8 : ℝ) * r ≤ ‖y - w‖ := by
          have htri : dist y x ≤ dist y w + dist w x := dist_triangle y w x
          rw [dist_comm y x, dist_eq_norm, dist_eq_norm] at htri
          linarith
        have hyw_ne : y ≠ w := fun h ↦ by subst h; simp at hyw_ge; linarith
        have h1 : boundaryGreenKernel N Ω y w ≤
            C₀ * min (‖y - w‖ ^ (2 - (N : ℝ)))
              (Metric.boundaryDist Ω y * ‖y - w‖ ^ (1 - (N : ℝ))) := by
          rw [boundaryGreenKernel_symm hΩ]
          have h1' := h_kel3 hN3 hwΩ hy hyw_ne.symm
          rwa [norm_sub_rev] at h1'
        have hr2_le : ‖y - w‖ ^ (2 - (N : ℝ)) ≤ 8 ^ ((N : ℝ) - 1) * r ^ (2 - (N : ℝ)) := by
          calc ‖y - w‖ ^ (2 - (N : ℝ))
              ≤ ((1 / 8 : ℝ) * r) ^ (2 - (N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hyw_ge hexp2_neg
            _ = 8 ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) := by
                rw [Real.mul_rpow (by positivity) hr_pos.le, one_div,
                  Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                congr 2; ring
            _ ≤ 8 ^ ((N : ℝ) - 1) * r ^ (2 - (N : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (Real.rpow_pos_of_pos hr_pos _).le
        have hr1_le : ‖y - w‖ ^ (1 - (N : ℝ)) ≤ 8 ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) := by
          calc ‖y - w‖ ^ (1 - (N : ℝ))
              ≤ ((1 / 8 : ℝ) * r) ^ (1 - (N : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hyw_ge hexp1_neg
            _ = 8 ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ)) := by
                rw [Real.mul_rpow (by positivity) hr_pos.le, one_div,
                  Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                congr 2; ring
        have hmin_le : min (‖y - w‖ ^ (2 - (N : ℝ)))
              (Metric.boundaryDist Ω y * ‖y - w‖ ^ (1 - (N : ℝ))) ≤
            8 ^ ((N : ℝ) - 1) *
              min (r ^ (2 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) := by
          rw [mul_min_of_nonneg _ _ (by positivity)]
          refine min_le_min hr2_le ?_
          calc Metric.boundaryDist Ω y * ‖y - w‖ ^ (1 - (N : ℝ))
              ≤ Metric.boundaryDist Ω y * (8 ^ ((N : ℝ) - 1) * r ^ (1 - (N : ℝ))) :=
                mul_le_mul_of_nonneg_left hr1_le hdy_nn
            _ = 8 ^ ((N : ℝ) - 1) * (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) := by
                ring
        calc boundaryGreenKernel N Ω y w
            ≤ C₀ * min (‖y - w‖ ^ (2 - (N : ℝ)))
                (Metric.boundaryDist Ω y * ‖y - w‖ ^ (1 - (N : ℝ))) := h1
          _ ≤ C₀ * (8 ^ ((N : ℝ) - 1) *
                min (r ^ (2 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left hmin_le hC₀_pos.le
          _ = M_3_bnd := by dsimp [M_3_bnd]; ring
      have h_col := h_collar_ball hx hy hxy hdx_lt_r hM3_nn h_ball_bd
      obtain ⟨hdiff, hgrad_col⟩ := h_ball_grad hx hy hxy (by positivity) h_col
      refine ⟨hdiff, ?_⟩
      set r' : ℝ := min (r / 2) 1 with hr'_eq
      have hr'_pos : 0 < r' := lt_min (by positivity) zero_lt_one
      have h_simp : C_ell * (C_bnd * M_3_bnd * (s / r')) / s =
          C_ell * C_bnd * M_3_bnd * (1 / r') := by
        field_simp [hs_pos.ne', hr'_pos.ne']
      rw [h_simp] at hgrad_col
      have h_min_div : min (r ^ (2 - (N : ℝ)))
            (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) / r =
          min (r ^ (1 - (N : ℝ))) (Metric.boundaryDist Ω y * r ^ (-(N : ℝ))) := by
        rw [← min_div_div_right hr_pos.le, h_rpow_step1, mul_div_assoc, h_rpow_step0]
      have hC_le : K_3_bnd ≤ C₁ := by
        have h1 : K_3_bnd + 1 ≤ C₁ := le_max_right _ _
        linarith
      calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel N Ω z y) x‖
          ≤ C_ell * C_bnd * M_3_bnd * (1 / r') := hgrad_col
        _ ≤ C_ell * C_bnd * M_3_bnd * (2 * max 1 (Metric.diam Ω) / r) :=
            mul_le_mul_of_nonneg_left (h_inv_r' hx hy hxy) (by positivity)
        _ = K_3_bnd * (min (r ^ (2 - (N : ℝ)))
              (Metric.boundaryDist Ω y * r ^ (1 - (N : ℝ))) / r) := by
            dsimp [K_3_bnd, M_3_bnd]; ring
        _ = K_3_bnd * min (r ^ (1 - (N : ℝ)))
              (Metric.boundaryDist Ω y * r ^ (-(N : ℝ))) := by rw [h_min_div]
        _ ≤ C₁ * min (r ^ (1 - (N : ℝ)))
              (Metric.boundaryDist Ω y * r ^ (-(N : ℝ))) :=
            mul_le_mul_of_nonneg_right hC_le
              (le_min (Real.rpow_pos_of_pos hr_pos _).le
                (mul_nonneg hdy_nn (Real.rpow_pos_of_pos hr_pos _).le))

end TauCeti.PDE


