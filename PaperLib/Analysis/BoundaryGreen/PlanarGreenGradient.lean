module

public import PaperLib.Analysis.BoundaryGreen.DirichletGreenBounds

import PaperLib.Analysis.BoundaryGreen.GreenCollarCutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Two-Dimensional Gradient Estimates for the Dirichlet Green Kernel

This module establishes the interior-to-boundary gradient estimate for the two-dimensional
Dirichlet Green kernel `boundaryGreenKernel 2 Ω` on any bounded `C²` domain `Ω ⊆ ℝ²` given its
logarithmic and collar Kelvin bounds. It serves as the two-dimensional core for
`TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_gradient_bound` in
`PaperLib.Analysis.BoundaryGreen.DirichletGreenGradient`.

## Main declarations

* `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_two_gradient_bound`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private lemma norm_sub_le_diam_two {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hb : Bornology.IsBounded Ω)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖x - y‖ ≤ Metric.diam Ω := by
  rw [← dist_eq_norm, ← Metric.diam_closure]
  exact Metric.dist_le_diam_of_mem hb.isCompact_closure.isBounded hx hy

private lemma diam_pos_two {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hb : Bornology.IsBounded Ω)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    0 < Metric.diam Ω := by
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  exact hpos.trans_le (Metric.dist_le_diam_of_mem hb hx hy)

private lemma mem_of_dist_lt_boundaryDist_two {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (x : EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hzx : dist z x < Metric.boundaryDist Ω x) :
    z ∈ Ω := by
  by_contra hzΩ
  have hle : Metric.boundaryDist Ω x ≤ dist x z := Metric.boundaryDist_le_dist_of_notMem hzΩ
  rw [dist_comm] at hle
  linarith

private lemma abs_fundamentalSolution_two_sub_le
    {y y₀ w : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}
    (hr_pos : 0 < r) (hyy₀_ge : (1 / 2 : ℝ) * r ≤ ‖y - y₀‖)
    (hwy₀ : ‖w - y₀‖ ≤ r' / 2) (hr'_le_r8 : r' ≤ r / 8) :
    |fundamentalSolution 2 (y - w) - fundamentalSolution 2 (y - y₀)| ≤ (4 / r) * ‖w - y₀‖ := by
  rw [fundamentalSolution_two, fundamentalSolution_two]
  have hyw_ge : (3 / 8 : ℝ) * r ≤ ‖y - w‖ := by
    have htri : ‖y - y₀‖ ≤ ‖y - w‖ + ‖w - y₀‖ := norm_sub_le_norm_sub_add_norm_sub y w y₀
    have h_r'2 : r' / 2 ≤ (1 / 8 : ℝ) * r := by
      calc r' / 2 ≤ (r / 8) / 2 := div_le_div_of_nonneg_right hr'_le_r8 (by norm_num)
        _ = (1 / 16 : ℝ) * r := by ring
        _ ≤ (1 / 8 : ℝ) * r := mul_le_mul_of_nonneg_right (by norm_num) hr_pos.le
    have h1 : (1 / 2 : ℝ) * r ≤ ‖y - w‖ + (1 / 8 : ℝ) * r :=
      hyy₀_ge.trans (htri.trans (add_le_add_right (hwy₀.trans h_r'2) _))
    linarith only [h1, show (1 / 2 : ℝ) * r - (1 / 8 : ℝ) * r = (3 / 8 : ℝ) * r by ring]
  have hyw_pos : 0 < ‖y - w‖ := by linarith only [hyw_ge, hr_pos]
  have hyy₀_pos : 0 < ‖y - y₀‖ := by linarith only [hyy₀_ge, hr_pos]
  have h_eq : -(1 / (2 * Real.pi)) * Real.log ‖y - w‖ -
      -(1 / (2 * Real.pi)) * Real.log ‖y - y₀‖ =
      -(1 / (2 * Real.pi)) * Real.log (‖y - w‖ / ‖y - y₀‖) := by
    rw [Real.log_div hyw_pos.ne' hyy₀_pos.ne']; ring
  rw [h_eq, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 1 / (2 * Real.pi) by positivity)]
  have h_log_ub : Real.log (‖y - w‖ / ‖y - y₀‖) ≤ (4 / r) * ‖w - y₀‖ := by
    calc Real.log (‖y - w‖ / ‖y - y₀‖)
        ≤ ‖y - w‖ / ‖y - y₀‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hyw_pos hyy₀_pos)
      _ = (‖y - w‖ - ‖y - y₀‖) / ‖y - y₀‖ := by field_simp [hyy₀_pos.ne']
      _ ≤ ‖w - y₀‖ / ((1 / 2 : ℝ) * r) := by
          have htri := norm_sub_le_norm_sub_add_norm_sub y y₀ w
          rw [norm_sub_rev y₀ w] at htri
          exact div_le_div₀ (norm_nonneg _) (by linarith only [htri]) (by positivity) hyy₀_ge
      _ ≤ (4 / r) * ‖w - y₀‖ := by
          have hnn : 0 ≤ ‖w - y₀‖ / r := div_nonneg (norm_nonneg _) hr_pos.le
          linarith only [hnn, show ‖w - y₀‖ / ((1 / 2 : ℝ) * r) = 2 * (‖w - y₀‖ / r) by ring,
            show (4 / r) * ‖w - y₀‖ = 4 * (‖w - y₀‖ / r) by ring]
  have h_log_lb : -((4 / r) * ‖w - y₀‖) ≤ Real.log (‖y - w‖ / ‖y - y₀‖) := by
    have h1 : -Real.log (‖y - w‖ / ‖y - y₀‖) = Real.log (‖y - y₀‖ / ‖y - w‖) := by
      rw [← Real.log_inv, inv_div]
    have h2 : Real.log (‖y - y₀‖ / ‖y - w‖) ≤ (4 / r) * ‖w - y₀‖ := by
      calc Real.log (‖y - y₀‖ / ‖y - w‖)
          ≤ ‖y - y₀‖ / ‖y - w‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hyy₀_pos hyw_pos)
        _ = (‖y - y₀‖ - ‖y - w‖) / ‖y - w‖ := by field_simp [hyw_pos.ne']
        _ ≤ ‖w - y₀‖ / ((3 / 8 : ℝ) * r) := by
            have htri := norm_sub_le_norm_sub_add_norm_sub y w y₀
            exact div_le_div₀ (norm_nonneg _) (by linarith only [htri]) (by positivity) hyw_ge
        _ ≤ (4 / r) * ‖w - y₀‖ := by
            rw [div_eq_mul_inv, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [← one_div, div_le_div_iff₀ (by positivity) hr_pos]; linarith only [hr_pos]
    linarith only [h1, h2]
  calc 1 / (2 * Real.pi) * |Real.log (‖y - w‖ / ‖y - y₀‖)|
      ≤ 1 * ((4 / r) * ‖w - y₀‖) := mul_le_mul
          (by have := Real.two_le_pi; rw [div_le_one (by positivity)]; linarith only [this])
          (abs_le.mpr ⟨h_log_lb, h_log_ub⟩) (abs_nonneg _) zero_le_one
    _ = (4 / r) * ‖w - y₀‖ := one_mul _

private lemma planar_collar_oscillation_bound
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsC2Domain (by norm_num : 1 ≤ 2) Ω)
    (hW_open : IsOpen W)
    {δ_bar c_lo c_hi c_R r_W δ_refl C_refl M_hy_far c_exp M_u A_u C_u_ball : ℝ}
    (hcR_pos : 0 < c_R) (hmin_clo_pos : 0 < min c_lo 1)
    (hchi_nn : 0 ≤ c_hi) (hCrefl_pos : 0 < C_refl)
    (hcexp_pos : 0 < c_exp) (hcexp_le_eighth : c_exp ≤ 1 / 8)
    (hMu_pos : 0 < M_u) (hMu_def : M_u = max 1 (max (2 * M_hy_far) (4 * C_refl + 3)))
    (hAu_nn : 0 ≤ A_u) (hAu_def : A_u = (M_u + 1) / min c_lo 1)
    (hCuball_def : C_u_ball = max (6 * A_u * c_hi + 72)
      (max (24 * M_u) (max (M_u / c_R * 6 + 48) (12 * M_u / c_exp))))
    (hball_W : ∀ x ∈ Metric.boundaryStrip Ω δ_bar, Metric.closedBall x r_W ⊆ W)
    (h_refl : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ Metric.boundaryStrip Ω δ_refl →
      ∃ x_star ∉ closure Ω,
        (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ closure Ω →
          |boundaryGreenCorrector 2 Ω x w - fundamentalSolution 2 (w - x_star)| ≤ C_refl) ∧
        (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Ω → w ≠ x →
          ‖x - w‖ ≤ 2 * ‖x - x_star‖ + 2 * ‖w - x‖ →
          boundaryGreenKernel 2 Ω x w ≤
            1 / (2 * Real.pi) * Real.log (‖w - x_star‖ / ‖w - x‖) + C_refl) ∧
        ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Ω →
          ‖w - x_star‖ ≤ ‖w - x‖ + C_refl * Metric.boundaryDist Ω x)
    (h_hy_fr_bd : ∀ {y w : EuclideanSpace ℝ (Fin 2)}, y ∈ Ω → w ∈ frontier Ω →
      δ_refl / 2 ≤ Metric.boundaryDist Ω y → |boundaryGreenCorrector 2 Ω y w| ≤ M_hy_far)
    (h_hy_far_bd : ∀ {y z : EuclideanSpace ℝ (Fin 2)}, y ∈ Ω → z ∈ Ω →
      δ_refl / 2 ≤ Metric.boundaryDist Ω y → |boundaryGreenCorrector 2 Ω y z| ≤ M_hy_far)
    {x y x₀ : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Ω) (hx₀_fr : x₀ ∈ frontier Ω)
    {r s r' R_r' : ℝ} {Φ_r' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hr_eq : r = ‖x - y‖) (hr_pos : 0 < r)
    (hs_eq : s = min (Metric.boundaryDist Ω x / 4) (r / 4)) (hs_pos : 0 < s)
    (hdx_lt_r : Metric.boundaryDist Ω x < r) (hdx_lt_r4 : Metric.boundaryDist Ω x < r / 4)
    (hxx₀ : ‖x - x₀‖ = Metric.boundaryDist Ω x) (hyx₀_ge : (3 / 4 : ℝ) * r ≤ ‖y - x₀‖)
    (hr'_pos : 0 < r') (hr'_le_rW : r' ≤ r_W) (hr'_le_r8 : r' ≤ r / 8)
    (hr'_le_exp : r' ≤ Real.exp (-2 * Real.pi * C_refl) * r / 16)
    (hcR_le_Rr' : c_R * r' ≤ R_r') (hRr'_le_δbar : R_r' ≤ δ_bar)
    (hΦ_cd : ∀ y₀ : EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 2 (Φ_r' y₀) W)
    (hΦ_fr : ∀ (y₀ z : EuclideanSpace ℝ (Fin 2)), z ∈ frontier Ω → 0 ≤ Φ_r' y₀ z)
    (hΦ_lap : ∀ (y₀ w : EuclideanSpace ℝ (Fin 2)), w ∈ Metric.boundaryStrip Ω R_r' →
      Δ (Φ_r' y₀) w ≤ 0)
    (hΦ_top : ∀ (y₀ w : EuclideanSpace ℝ (Fin 2)), w ∈ Ω →
      Metric.boundaryDist Ω w = R_r' → c_lo ≤ Φ_r' y₀ w)
    (hΦ_sph : ∀ (y₀ w : EuclideanSpace ℝ (Fin 2)), w ∈ closure (Metric.boundaryStrip Ω R_r') →
      ‖w - y₀‖ = r' / 2 → 1 ≤ Φ_r' y₀ w)
    (hΦ_eval : ∀ (y₀ y : EuclideanSpace ℝ (Fin 2)), y ∈ Metric.boundaryStrip Ω R_r' →
      ‖y - y₀‖ = Metric.boundaryDist Ω y → Φ_r' y₀ y ≤ c_hi * (Metric.boundaryDist Ω y / r'))
    (h_osc_bd : ∀ {y₀ w : EuclideanSpace ℝ (Fin 2)}, y₀ ∈ frontier Ω →
      (1 / 2 : ℝ) * r ≤ ‖y - y₀‖ → w ∈ closure Ω → ‖w - y₀‖ ≤ r' / 2 →
      |boundaryGreenCorrector 2 Ω y w - boundaryGreenCorrector 2 Ω y y₀| ≤ M_u) :
    ∀ z ∈ Metric.ball x (2 * s),
      |boundaryGreenCorrector 2 Ω y z - boundaryGreenCorrector 2 Ω y x₀| ≤
        C_u_ball * (s / r') := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ boundaryGreenCorrector 2 Ω y z - boundaryGreenCorrector 2 Ω y x₀
  intro z hz
  have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
  have hs_eq_dx : s = Metric.boundaryDist Ω x / 4 :=
    hs_eq.trans (min_eq_left (div_le_div_of_nonneg_right hdx_lt_r.le (by norm_num)))
  have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x
    (by linarith only [hz_dist, hs_eq_dx, hs_pos])
  have hdz_le_6s : Metric.boundaryDist Ω z ≤ 6 * s := by
    have h1 : Metric.boundaryDist Ω z ≤ Metric.boundaryDist Ω x + dist z x :=
      sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω z x)).2
    linarith only [h1, hz_dist, hs_eq_dx]
  have hzx₀_le : ‖z - x₀‖ ≤ 6 * s := by
    calc ‖z - x₀‖ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub z x x₀
      _ ≤ 2 * s + 4 * s := by rw [← dist_eq_norm]; linarith only [hz_dist, hxx₀, hs_eq_dx]
      _ = 6 * s := by ring
  have hzdist_eq : Metric.boundaryDist Ω z = Metric.infDist z (frontier Ω) :=
    Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hzΩ
  obtain ⟨z₀, hz₀_fr, hz₀_dist⟩ :=
    isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty z
  have hzz₀ : ‖z - z₀‖ = Metric.boundaryDist Ω z := by
    rw [← dist_eq_norm, ← hz₀_dist, hzdist_eq]
  have hz₀x₀_le : ‖z₀ - x₀‖ ≤ 12 * s := by
    calc ‖z₀ - x₀‖ ≤ ‖z₀ - z‖ + ‖z - x₀‖ := norm_sub_le_norm_sub_add_norm_sub z₀ z x₀
      _ ≤ 6 * s + 6 * s := by rw [norm_sub_rev z₀ z, hzz₀]; linarith only [hdz_le_6s, hzx₀_le]
      _ = 12 * s := by ring
  have hyz₀_ge : (1 / 2 : ℝ) * r ≤ ‖y - z₀‖ := by
    have htri : ‖y - x‖ ≤ ‖y - z₀‖ + ‖z₀ - x‖ := norm_sub_le_norm_sub_add_norm_sub y z₀ x
    have htri2 : ‖z₀ - x‖ ≤ ‖z₀ - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub z₀ z x
    rw [norm_sub_rev y x, norm_sub_rev z₀ z, ← dist_eq_norm z x] at *
    linarith only [hr_eq, htri, htri2, hzz₀, hdz_le_6s, hz_dist, hs_eq_dx, hdx_lt_r4]
  rcases le_or_gt (r' / 2) (12 * s) with hr'_le_12s | h12s_lt_r'
  · have h_scale_ge : 1 ≤ 24 * (s / r') := by
      have h_eq : 24 * (s / r') = (24 * s) / r' := by ring
      rw [h_eq, one_le_div hr'_pos]; linarith only [hr'_le_12s]
    by_cases h6s_le : 6 * s ≤ r' / 2
    · have hu_le : |u z| ≤ M_u :=
        h_osc_bd hx₀_fr (by linarith only [hyx₀_ge, hr_pos]) (subset_closure hzΩ)
          (hzx₀_le.trans h6s_le)
      have hc_le : 24 * M_u ≤ C_u_ball :=
        hCuball_def ▸ (le_max_left _ _).trans (le_max_right _ _)
      calc |u z| ≤ M_u := hu_le
        _ ≤ M_u * (24 * (s / r')) := le_mul_of_one_le_right hMu_pos.le h_scale_ge
        _ = (24 * M_u) * (s / r') := by ring
        _ ≤ C_u_ball * (s / r') :=
            mul_le_mul_of_nonneg_right hc_le (div_nonneg hs_pos.le hr'_pos.le)
    · have hu_le : |u z| ≤ M_u := by
        rcases le_or_gt (δ_refl / 2) (Metric.boundaryDist Ω y) with hdy_far | hdy_near
        · have h1 := h_hy_far_bd hy hzΩ hdy_far
          have h2 := h_hy_fr_bd hy hx₀_fr hdy_far
          have h3 : 2 * M_hy_far ≤ M_u := hMu_def ▸ (le_max_left _ _).trans (le_max_right _ _)
          calc |u z| ≤ |boundaryGreenCorrector 2 Ω y z| +
                |boundaryGreenCorrector 2 Ω y x₀| := abs_sub _ _
            _ ≤ M_hy_far + M_hy_far := add_le_add h1 h2
            _ ≤ M_u := by linarith only [h3]
        · have hy_refl : y ∈ Metric.boundaryStrip Ω δ_refl :=
            Metric.mem_boundaryStrip_iff.mpr
              ⟨hy, by linarith only [hdy_near, Metric.boundaryDist_nonneg Ω y]⟩
          obtain ⟨y_star, hystar_not_cl, h_wmp_y, h_refl_ub, h_refl_star⟩ := h_refl hy_refl
          have h_dist_ystar_lo : ∀ {q : EuclideanSpace ℝ (Fin 2)}, q ∈ Ω →
              (5 / 8 : ℝ) * r ≤ ‖q - y‖ →
              Real.exp (-2 * Real.pi * C_refl) * ‖q - y‖ ≤ ‖q - y_star‖ := by
            intro q hqΩ hqy_ge
            have hqy_ne : q ≠ y := fun h ↦ by
              subst h; rw [sub_self, norm_zero] at hqy_ge; linarith only [hqy_ge, hr_pos]
            have hqystar_ne : q - y_star ≠ 0 :=
              sub_ne_zero.mpr fun h ↦ hystar_not_cl (h ▸ subset_closure hqΩ)
            have hqystar_pos : 0 < ‖q - y_star‖ := norm_pos_iff.mpr hqystar_ne
            have h_cond : ‖y - q‖ ≤ 2 * ‖y - y_star‖ + 2 * ‖q - y‖ := by
              rw [norm_sub_rev y q]; linarith only [norm_nonneg (y - y_star), norm_nonneg (q - y)]
            have h_g_ub := h_refl_ub hqΩ hqy_ne h_cond
            have h_g_nn : 0 ≤ boundaryGreenKernel 2 Ω y q := boundaryGreenKernel_nonneg hΩ y q
            have h_log_ge : -2 * Real.pi * C_refl ≤ Real.log (‖q - y_star‖ / ‖q - y‖) := by
              have hpi : 0 < 2 * Real.pi := by positivity
              have h1 : 0 ≤ 1 / (2 * Real.pi) *
                  Real.log (‖q - y_star‖ / ‖q - y‖) + C_refl := h_g_nn.trans h_g_ub
              rw [one_div, inv_mul_eq_div] at h1
              have h2 : -C_refl ≤ Real.log (‖q - y_star‖ / ‖q - y‖) / (2 * Real.pi) := by
                linarith only [h1]
              rw [le_div_iff₀' hpi] at h2; linarith only [h2]
            have h1 : Real.exp (-2 * Real.pi * C_refl) ≤ ‖q - y_star‖ / ‖q - y‖ := by
              calc Real.exp (-2 * Real.pi * C_refl)
                  ≤ Real.exp (Real.log (‖q - y_star‖ / ‖q - y‖)) := Real.exp_le_exp.mpr h_log_ge
                _ = ‖q - y_star‖ / ‖q - y‖ :=
                    Real.exp_log (div_pos hqystar_pos (by linarith only [hqy_ge, hr_pos]))
            rwa [le_div_iff₀ (by linarith only [hqy_ge, hr_pos])] at h1
          have hzy_ge : (7 / 8 : ℝ) * r ≤ ‖z - y‖ := by
            have htri : ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub y z x
            rw [norm_sub_rev y x, norm_sub_rev y z, ← dist_eq_norm z x] at htri
            linarith only [hr_eq, htri, hz_dist, hs_eq_dx, hdx_lt_r4]
          have hzystar_lo : Real.exp (-2 * Real.pi * C_refl) * ((7 / 8 : ℝ) * r) ≤
              ‖z - y_star‖ :=
            (mul_le_mul_of_nonneg_left hzy_ge (Real.exp_pos _).le).trans
              (h_dist_ystar_lo hzΩ (by linarith only [hzy_ge, hr_pos]))
          have hzystar_pos : 0 < ‖z - y_star‖ := lt_of_lt_of_le (by positivity) hzystar_lo
          have hdy_le_yx₀ : Metric.boundaryDist Ω y ≤ ‖y - x₀‖ := by
            rw [← dist_eq_norm]
            exact Metric.boundaryDist_le_dist_of_notMem (hΩ.isOpen.frontier_eq ▸ hx₀_fr).2
          have hyx₀_le : ‖y - x₀‖ ≤ (5 / 4 : ℝ) * r := by
            have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub y x x₀
            rw [norm_sub_rev y x] at htri; linarith only [hr_eq, htri, hxx₀, hdx_lt_r4]
          have hzystar_hi : ‖z - y_star‖ ≤ (2 + 2 * C_refl) * r := by
            have h1 := h_refl_star hzΩ
            have hzy_hi : ‖z - y‖ ≤ (9 / 8 : ℝ) * r := by
              have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub z x y
              rw [← dist_eq_norm z x] at htri
              linarith only [hr_eq, htri, hz_dist, hs_eq_dx, hdx_lt_r4]
            nlinarith only [h1, hzy_hi, hdy_le_yx₀, hyx₀_le, hCrefl_pos, hr_pos]
          obtain ⟨w₀, hw₀Ω, hw₀_ball⟩ :=
            Metric.mem_closure_iff.mp hx₀_fr.1 (r' / 2) (half_pos hr'_pos)
          rw [dist_comm] at hw₀_ball
          have hw₀x₀ : ‖w₀ - x₀‖ < r' / 2 := by rwa [← dist_eq_norm]
          have h_r'2_r16 : r' / 2 ≤ r / 16 := by linarith only [hr'_le_r8]
          have hw₀y_ge : (5 / 8 : ℝ) * r ≤ ‖w₀ - y‖ := by
            have htri : ‖y - x₀‖ ≤ ‖y - w₀‖ + ‖w₀ - x₀‖ := norm_sub_le_norm_sub_add_norm_sub y w₀ x₀
            rw [norm_sub_rev y w₀] at htri
            linarith only [hyx₀_ge, htri, hw₀x₀, h_r'2_r16, hr_pos]
          have hx₀ystar_lo : Real.exp (-2 * Real.pi * C_refl) * (r / 4) ≤ ‖x₀ - y_star‖ := by
            have h1 : Real.exp (-2 * Real.pi * C_refl) * ((5 / 8 : ℝ) * r) ≤ ‖w₀ - y_star‖ :=
              (mul_le_mul_of_nonneg_left hw₀y_ge (Real.exp_pos _).le).trans
                (h_dist_ystar_lo hw₀Ω hw₀y_ge)
            have htri : ‖w₀ - y_star‖ ≤ ‖w₀ - x₀‖ + ‖x₀ - y_star‖ :=
              norm_sub_le_norm_sub_add_norm_sub w₀ x₀ y_star
            have h_exp_pos : 0 < Real.exp (-2 * Real.pi * C_refl) := Real.exp_pos _
            have h_r'2_exp : r' / 2 ≤ Real.exp (-2 * Real.pi * C_refl) * r / 32 := by
              linarith only [hr'_le_exp]
            linarith only [h1, htri, hw₀x₀, h_r'2_exp, mul_pos h_exp_pos hr_pos,
              show Real.exp (-2 * Real.pi * C_refl) * ((5 / 8 : ℝ) * r) -
                  Real.exp (-2 * Real.pi * C_refl) * r / 32 -
                  Real.exp (-2 * Real.pi * C_refl) * (r / 4) =
                (11 / 32 : ℝ) * (Real.exp (-2 * Real.pi * C_refl) * r) by ring]
          have hx₀ystar_hi : ‖x₀ - y_star‖ ≤ (2 + 2 * C_refl) * r := by
            have h1 := h_refl_star hw₀Ω
            have htri : ‖x₀ - y_star‖ ≤ ‖x₀ - w₀‖ + ‖w₀ - y_star‖ :=
              norm_sub_le_norm_sub_add_norm_sub x₀ w₀ y_star
            have hw₀y_hi : ‖w₀ - y‖ ≤ (11 / 8 : ℝ) * r := by
              have htri2 : ‖w₀ - y‖ ≤ ‖w₀ - x₀‖ + ‖x₀ - y‖ :=
                norm_sub_le_norm_sub_add_norm_sub w₀ x₀ y
              rw [norm_sub_rev x₀ y] at htri2
              linarith only [htri2, hw₀x₀, h_r'2_r16, hyx₀_le, hr_pos]
            rw [norm_sub_rev x₀ w₀] at htri
            nlinarith only [h1, htri, hw₀x₀, hw₀y_hi, hdy_le_yx₀, hyx₀_le,
              hCrefl_pos, hr_pos, h_r'2_r16]
          have hx₀ystar_pos : 0 < ‖x₀ - y_star‖ := lt_of_lt_of_le (by positivity) hx₀ystar_lo
          have h_fund_diff :
              |fundamentalSolution 2 (z - y_star) - fundamentalSolution 2 (x₀ - y_star)| ≤
                2 * C_refl + 3 := by
            rw [fundamentalSolution_two, fundamentalSolution_two]
            have h_eq : -(1 / (2 * Real.pi)) * Real.log ‖z - y_star‖ -
                  -(1 / (2 * Real.pi)) * Real.log ‖x₀ - y_star‖ =
                -(1 / (2 * Real.pi)) * Real.log (‖z - y_star‖ / ‖x₀ - y_star‖) := by
              rw [Real.log_div hzystar_pos.ne' hx₀ystar_pos.ne']; ring
            rw [h_eq, abs_mul, abs_neg,
              abs_of_nonneg (show 0 ≤ 1 / (2 * Real.pi) by positivity)]
            have h1_e8 := Real.add_one_le_exp 8
            have h2_ec := Real.add_one_le_exp (2 * Real.pi * C_refl)
            have hpi : 0 < 2 * Real.pi := by positivity
            have h2pi := Real.two_le_pi
            have h_prod := mul_le_mul h1_e8 h2_ec (by positivity) (by positivity)
            have h_rat_hi : ‖z - y_star‖ / ‖x₀ - y_star‖ ≤
                Real.exp (4 * Real.pi * C_refl + 8) := by
              rw [div_le_iff₀ hx₀ystar_pos]
              have h_inv_exp : r ≤ 4 * Real.exp (2 * Real.pi * C_refl) * ‖x₀ - y_star‖ := by
                have h1 : Real.exp (-2 * Real.pi * C_refl) * r ≤ 4 * ‖x₀ - y_star‖ := by
                  linarith only [hx₀ystar_lo]
                calc r = Real.exp (2 * Real.pi * C_refl) *
                      (Real.exp (-2 * Real.pi * C_refl) * r) := by
                        rw [← mul_assoc, ← Real.exp_add,
                          show 2 * Real.pi * C_refl + -2 * Real.pi * C_refl = 0 by ring,
                          Real.exp_zero, one_mul]
                  _ ≤ Real.exp (2 * Real.pi * C_refl) * (4 * ‖x₀ - y_star‖) :=
                      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
                  _ = 4 * Real.exp (2 * Real.pi * C_refl) * ‖x₀ - y_star‖ := by ring
              have h_lin : 8 + 8 * C_refl ≤ Real.exp 8 * Real.exp (2 * Real.pi * C_refl) := by
                nlinarith only [h_prod, h2pi, hCrefl_pos]
              calc ‖z - y_star‖ ≤ (2 + 2 * C_refl) * r := hzystar_hi
                _ ≤ (2 + 2 * C_refl) * (4 * Real.exp (2 * Real.pi * C_refl) * ‖x₀ - y_star‖) :=
                    mul_le_mul_of_nonneg_left h_inv_exp (by positivity)
                _ = ((8 + 8 * C_refl) * Real.exp (2 * Real.pi * C_refl)) * ‖x₀ - y_star‖ := by ring
                _ ≤ ((Real.exp 8 * Real.exp (2 * Real.pi * C_refl)) *
                      Real.exp (2 * Real.pi * C_refl)) * ‖x₀ - y_star‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h_lin (Real.exp_pos _).le) hx₀ystar_pos.le
                _ = Real.exp (4 * Real.pi * C_refl + 8) * ‖x₀ - y_star‖ := by
                    rw [← Real.exp_add, ← Real.exp_add,
                      show 8 + 2 * Real.pi * C_refl + 2 * Real.pi * C_refl =
                        4 * Real.pi * C_refl + 8 by ring]
            have h_rat_lo : Real.exp (-(4 * Real.pi * C_refl + 8)) ≤
                ‖z - y_star‖ / ‖x₀ - y_star‖ := by
              rw [le_div_iff₀ hx₀ystar_pos]
              have h_lin : 2 + 2 * C_refl ≤
                  (7 / 8 : ℝ) * Real.exp 8 * Real.exp (2 * Real.pi * C_refl) := by
                nlinarith only [h_prod, h2pi, hCrefl_pos]
              have h_cancel : Real.exp (-(4 * Real.pi * C_refl + 8)) *
                  ((7 / 8 : ℝ) * Real.exp 8 * Real.exp (2 * Real.pi * C_refl) * r) =
                  Real.exp (-2 * Real.pi * C_refl) * ((7 / 8 : ℝ) * r) := by
                rw [show -(4 * Real.pi * C_refl + 8) =
                    (-2 * Real.pi * C_refl) + (-8 + -2 * Real.pi * C_refl) by ring,
                  Real.exp_add, Real.exp_add]
                calc Real.exp (-2 * Real.pi * C_refl) *
                      (Real.exp (-8) * Real.exp (-2 * Real.pi * C_refl)) *
                      ((7 / 8 : ℝ) * Real.exp 8 * Real.exp (2 * Real.pi * C_refl) * r)
                    = Real.exp (-2 * Real.pi * C_refl) * (Real.exp (-8) * Real.exp 8) *
                        (Real.exp (-2 * Real.pi * C_refl) * Real.exp (2 * Real.pi * C_refl)) *
                        ((7 / 8 : ℝ) * r) := by ring
                  _ = Real.exp (-2 * Real.pi * C_refl) * 1 * 1 * ((7 / 8 : ℝ) * r) := by
                      rw [← Real.exp_add (-8) 8,
                        ← Real.exp_add (-2 * Real.pi * C_refl) (2 * Real.pi * C_refl),
                        show (-8 : ℝ) + 8 = 0 by ring,
                        show -2 * Real.pi * C_refl + 2 * Real.pi * C_refl = 0 by ring,
                        Real.exp_zero]
                  _ = Real.exp (-2 * Real.pi * C_refl) * ((7 / 8 : ℝ) * r) := by ring
              calc Real.exp (-(4 * Real.pi * C_refl + 8)) * ‖x₀ - y_star‖
                  ≤ Real.exp (-(4 * Real.pi * C_refl + 8)) * ((2 + 2 * C_refl) * r) :=
                    mul_le_mul_of_nonneg_left hx₀ystar_hi (Real.exp_pos _).le
                _ ≤ Real.exp (-(4 * Real.pi * C_refl + 8)) *
                      ((7 / 8 : ℝ) * Real.exp 8 * Real.exp (2 * Real.pi * C_refl) * r) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_lin hr_pos.le)
                      (Real.exp_pos _).le
                _ = Real.exp (-2 * Real.pi * C_refl) * ((7 / 8 : ℝ) * r) := h_cancel
                _ ≤ ‖z - y_star‖ := hzystar_lo
            have habs_log :
                |Real.log (‖z - y_star‖ / ‖x₀ - y_star‖)| ≤
                  2 * Real.pi * (2 * C_refl + 3) := by
              have heq : (2 * Real.pi) * (2 * C_refl + 3) =
                  4 * Real.pi * C_refl + 6 * Real.pi := by ring
              refine abs_le.mpr ⟨?_, ?_⟩
              · have h1 : -(4 * Real.pi * C_refl + 8) ≤ Real.log (‖z - y_star‖ / ‖x₀ - y_star‖) :=
                  (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h_rat_lo)
                linarith only [h1, heq, h2pi]
              · have h1 : Real.log (‖z - y_star‖ / ‖x₀ - y_star‖) ≤ 4 * Real.pi * C_refl + 8 :=
                  (Real.log_le_log (div_pos hzystar_pos hx₀ystar_pos) h_rat_hi).trans_eq
                    (Real.log_exp _)
                linarith only [h1, heq, h2pi]
            calc 1 / (2 * Real.pi) * |Real.log (‖z - y_star‖ / ‖x₀ - y_star‖)|
                ≤ 1 / (2 * Real.pi) * (2 * Real.pi * (2 * C_refl + 3)) :=
                  mul_le_mul_of_nonneg_left habs_log (by positivity)
              _ = 2 * C_refl + 3 := by field_simp [hpi.ne']
          have h1 := h_wmp_y (subset_closure hzΩ)
          have h2 := h_wmp_y hx₀_fr.1
          have h3 : 4 * C_refl + 3 ≤ M_u := hMu_def ▸ (le_max_right _ _).trans (le_max_right _ _)
          have h_decomp : u z =
              (boundaryGreenCorrector 2 Ω y z - fundamentalSolution 2 (z - y_star)) -
                (boundaryGreenCorrector 2 Ω y x₀ - fundamentalSolution 2 (x₀ - y_star)) +
                (fundamentalSolution 2 (z - y_star) - fundamentalSolution 2 (x₀ - y_star)) := by
            dsimp [u]; ring
          have h_abs1 := abs_add_le
            ((boundaryGreenCorrector 2 Ω y z - fundamentalSolution 2 (z - y_star)) -
              (boundaryGreenCorrector 2 Ω y x₀ - fundamentalSolution 2 (x₀ - y_star)))
            (fundamentalSolution 2 (z - y_star) - fundamentalSolution 2 (x₀ - y_star))
          have h_abs2 := abs_sub
            (boundaryGreenCorrector 2 Ω y z - fundamentalSolution 2 (z - y_star))
            (boundaryGreenCorrector 2 Ω y x₀ - fundamentalSolution 2 (x₀ - y_star))
          rw [h_decomp]; linarith only [h1, h2, h3, h_fund_diff, h_abs1, h_abs2]
      have h_scale_exp : 1 ≤ (12 / c_exp) * (s / r') := by
        have h_eq : (12 / c_exp) * (s / r') = (12 * s) / (c_exp * r') := by ring
        rw [h_eq, one_le_div (mul_pos hcexp_pos hr'_pos)]
        have h_cexp_le1 : c_exp ≤ 1 := hcexp_le_eighth.trans (by norm_num)
        nlinarith only [h6s_le, hr'_pos, hcexp_pos, h_cexp_le1]
      have hc_le : 12 * M_u / c_exp ≤ C_u_ball :=
        hCuball_def ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc |u z| ≤ M_u := hu_le
        _ ≤ M_u * ((12 / c_exp) * (s / r')) := le_mul_of_one_le_right hMu_pos.le h_scale_exp
        _ = (12 * M_u / c_exp) * (s / r') := by ring
        _ ≤ C_u_ball * (s / r') :=
            mul_le_mul_of_nonneg_right hc_le (div_nonneg hs_pos.le hr'_pos.le)
  · have h_lip_z₀x₀ :
        |boundaryGreenCorrector 2 Ω y z₀ - boundaryGreenCorrector 2 Ω y x₀| ≤
          48 * (s / r') := by
      rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hy hz₀_fr,
        boundaryGreenCorrector_eq_of_mem_frontier hΩ hy hx₀_fr]
      have h1 := abs_fundamentalSolution_two_sub_le (y := y) (y₀ := x₀) (w := z₀) hr_pos
        (by linarith only [hyx₀_ge, hr_pos]) (by linarith only [hz₀x₀_le, h12s_lt_r']) hr'_le_r8
      calc |fundamentalSolution 2 (y - z₀) - fundamentalSolution 2 (y - x₀)|
          ≤ (4 / r) * ‖z₀ - x₀‖ := h1
        _ ≤ (4 / r) * (12 * s) := mul_le_mul_of_nonneg_left hz₀x₀_le (by positivity)
        _ = 48 * (s / r) := by ring
        _ ≤ 48 * (s / r') := by gcongr; linarith only [hr'_le_r8, hr_pos]
    by_cases hz_strip : Metric.boundaryDist Ω z < R_r'
    · let K_z : Set (EuclideanSpace ℝ (Fin 2)) :=
        closure (Metric.boundaryStrip Ω R_r') ∩ Metric.closedBall z₀ (r' / 2)
      have hKz_comp : IsCompact K_z :=
        (IsCompact.of_isClosed_subset hΩ.isCompact_closure isClosed_closure
          (closure_mono (Metric.boundaryStrip_subset Ω R_r'))).inter_right
          Metric.isClosed_closedBall
      have hKz_sub_cl : K_z ⊆ closure Ω := fun w hw ↦
        closure_mono (Metric.boundaryStrip_subset Ω R_r') hw.1
      have hz_δbar : z ∈ Metric.boundaryStrip Ω δ_bar :=
        Metric.boundaryStrip_mono_right Ω hRr'_le_δbar
          (Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_strip⟩)
      have hz_mem_Kz : z ∈ K_z :=
        ⟨subset_closure (Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_strip⟩), by
          rw [Metric.mem_closedBall, dist_eq_norm]
          linarith only [hzz₀, hdz_le_6s, h12s_lt_r', hs_pos]⟩
      have hKz_sub_W : K_z ⊆ W := fun w hw ↦ by
        apply hball_W z hz_δbar; rw [Metric.mem_closedBall]
        have hwz₀ : dist w z₀ ≤ r' / 2 := Metric.mem_closedBall.mp hw.2
        have hzz₀' : dist z₀ z ≤ r' / 2 := by
          rw [dist_comm, dist_eq_norm, hzz₀]; linarith only [hdz_le_6s, h12s_lt_r', hs_pos]
        exact (dist_triangle w z₀ z).trans (by linarith only [hwz₀, hzz₀', hr'_le_rW])
      let h_tilde : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun w ↦ boundaryGreenCorrector 2 Ω y w - fundamentalSolution 2 (y - w)
      have h_yw_ne_Kz : ∀ w ∈ K_z, w - y ≠ 0 := fun w hw ↦ by
        have hwz₀ : ‖w - z₀‖ ≤ r' / 2 := by
          have h1 := Metric.mem_closedBall.mp hw.2; rwa [dist_eq_norm] at h1
        have htri := norm_sub_le_norm_sub_add_norm_sub y w z₀
        have h_r'2 : r' / 2 ≤ (1 / 8 : ℝ) * r := by linarith only [hr'_le_r8, hr_pos]
        have hwy_pos : 0 < ‖w - y‖ := by
          rw [norm_sub_rev]; linarith only [hyz₀_ge, htri, hwz₀, h_r'2, hr_pos]
        exact norm_pos_iff.mp hwy_pos
      have h_Γ_shift : (fun q : EuclideanSpace ℝ (Fin 2) ↦ fundamentalSolution 2 (y - q)) =
          (fundamentalSolution 2) ∘ fun q ↦ q + (-y) := funext fun q ↦
        fundamentalSolution_eq_of_norm_eq (by rw [norm_sub_rev, sub_eq_add_neg])
      have h_pm : ∀ (sgn : ℝ), |sgn| ≤ 1 → sgn * h_tilde z ≤ A_u * Φ_r' z₀ z := by
        intro sgn hsgn
        let v_z : EuclideanSpace ℝ (Fin 2) → ℝ :=
          fun w ↦ sgn * h_tilde w - A_u * Φ_r' z₀ w
        have hv_cont : ContinuousOn v_z K_z := by
          have hΓ_cont : ContinuousOn
              (fun q : EuclideanSpace ℝ (Fin 2) ↦ fundamentalSolution 2 (y - q)) K_z := by
            intro w hw
            rw [h_Γ_shift]
            exact ((contDiffAt_fundamentalSolution (N := 2) (by norm_num)
              (h_yw_ne_Kz w hw) (k := 2)).comp w
              (contDiffAt_id.add contDiffAt_const)).continuousAt.continuousWithinAt
          have htilde_cont : ContinuousOn h_tilde K_z :=
            ((continuousOn_boundaryGreenCorrector hΩ hy).mono hKz_sub_cl).sub hΓ_cont
          exact (continuousOn_const.mul htilde_cont).sub
            (continuousOn_const.mul ((hΦ_cd z₀).continuousOn.mono hKz_sub_W))
        have h_int_prop : ∀ w ∈ interior K_z, ContDiffAt ℝ 2 v_z w ∧ 0 ≤ Δ v_z w := by
          intro w hw
          have hwK : w ∈ K_z := interior_subset hw
          have hwΩ : w ∈ Ω := by rw [← hΩ.interior_closure_eq]; exact interior_mono hKz_sub_cl hw
          have hwy_ne : w - y ≠ 0 := h_yw_ne_Kz w hwK
          have hcd_Γ : ContDiffAt ℝ 2
              (fun q : EuclideanSpace ℝ (Fin 2) ↦ fundamentalSolution 2 (y - q)) w := by
            rw [h_Γ_shift]
            exact (contDiffAt_fundamentalSolution (N := 2) (by norm_num) hwy_ne (k := 2)).comp w
              (contDiffAt_id.add contDiffAt_const)
          have hcd_tilde : ContDiffAt ℝ 2 h_tilde w :=
            ((harmonicOnNhd_boundaryGreenCorrector hΩ hy w hwΩ).1).sub hcd_Γ
          have hcd_Φ : ContDiffAt ℝ 2 (Φ_r' z₀) w :=
            (hΦ_cd z₀).contDiffAt (hW_open.mem_nhds (hKz_sub_W hwK))
          refine ⟨(contDiffAt_const.mul hcd_tilde).sub (contDiffAt_const.mul hcd_Φ), ?_⟩
          have h_vz_eq : v_z = (fun q ↦ sgn • h_tilde q) + (fun q ↦ (-A_u) • Φ_r' z₀ q) := by
            ext q; simp [v_z]; ring
          have htilde_harm : Δ h_tilde w = 0 := by
            have h_eq : h_tilde = boundaryGreenCorrector 2 Ω y +
                fun q ↦ -fundamentalSolution 2 (y - q) := by ext q; simp [h_tilde, sub_eq_add_neg]
            have h_neg_Γ : (fun q ↦ -fundamentalSolution 2 (y - q)) =
                (-1 : ℝ) • fun q ↦ fundamentalSolution 2 (y - q) := by ext q; simp
            have h_lap_Γ : Δ (fun q ↦ fundamentalSolution 2 (y - q)) w = 0 := by
              rw [h_Γ_shift]
              change Δ (fun q ↦ fundamentalSolution 2 (q + (-y))) w = 0
              rw [congrFun (TauCeti.laplacian_comp_add_right
                (fundamentalSolution 2) (-y)) w, ← sub_eq_add_neg,
                laplacian_fundamentalSolution (by norm_num) hwy_ne]
            rw [h_eq, (harmonicOnNhd_boundaryGreenCorrector hΩ hy w hwΩ).1.laplacian_add hcd_Γ.neg,
              (harmonicOnNhd_boundaryGreenCorrector hΩ hy w hwΩ).2.self_of_nhds,
              h_neg_Γ, laplacian_smul (-1 : ℝ) hcd_Γ, h_lap_Γ]
            simp only [Pi.zero_apply]; ring
          have hlap_Φ_le : Δ (Φ_r' z₀) w ≤ 0 := by
            have hnhds_ne : NeBot (𝓝[Metric.boundaryStrip Ω R_r'] w) :=
              mem_closure_iff_nhdsWithin_neBot.mp hwK.1
            have hcont :=
              (((hΦ_cd z₀).continuousOn_laplacian hW_open) w (hKz_sub_W hwK)).continuousAt
                (hW_open.mem_nhds (hKz_sub_W hwK))
            exact isClosed_Iic.mem_of_tendsto (hcont.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun q hq ↦ hΦ_lap z₀ q hq)
          have h_lap1 : Δ (fun q ↦ sgn • h_tilde q) w = sgn * Δ h_tilde w :=
            laplacian_smul sgn hcd_tilde
          have h_lap2 : Δ (fun q ↦ (-A_u) • Φ_r' z₀ q) w = (-A_u) * Δ (Φ_r' z₀) w :=
            laplacian_smul (-A_u) hcd_Φ
          rw [h_vz_eq, (hcd_tilde.const_smul sgn).laplacian_add (hcd_Φ.const_smul (-A_u)),
            h_lap1, h_lap2, htilde_harm]
          have h1 : 0 ≤ -A_u * Δ (Φ_r' z₀) w := by
            rw [neg_mul, ← mul_neg]; exact mul_nonneg hAu_nn (neg_nonneg.mpr hlap_Φ_le)
          linarith only [h1]
        have hv_le : v_z z ≤ 0 := by
          refine TauCeti.le_of_laplacian_nonneg_le_frontier hKz_comp hv_cont
            (fun w hw ↦ (h_int_prop w hw).1) (fun w hw ↦ (h_int_prop w hw).2)
            (fun w hw ↦ ?_) hz_mem_Kz
          · have hwK : w ∈ K_z := hKz_comp.isClosed.frontier_subset hw
            by_cases hwΩ : w ∈ Ω
            · have h_sgn_u : sgn * h_tilde w ≤ |h_tilde w| :=
                (le_abs_self _).trans ((abs_mul _ _).le.trans
                  (by simpa using mul_le_mul_of_nonneg_right hsgn (abs_nonneg (h_tilde w))))
              have hΦ_ge_min : min c_lo 1 ≤ Φ_r' z₀ w := by
                rcases lt_or_ge (Metric.boundaryDist Ω w) R_r' with hlt | hge
                · have h_sph : ‖w - z₀‖ = r' / 2 := by
                    by_contra hne
                    have hlt_sph : dist w z₀ < r' / 2 :=
                      lt_of_le_of_ne (Metric.mem_closedBall.mp hwK.2) (by rwa [dist_eq_norm])
                    have h_strip_open : IsOpen (Metric.boundaryStrip Ω R_r') :=
                      (show Metric.boundaryStrip Ω R_r' =
                        Ω ∩ {q | Metric.boundaryDist Ω q < R_r'} from
                        Set.ext fun _ ↦ Metric.mem_boundaryStrip_iff) ▸
                      hΩ.isOpen.inter
                        (isOpen_lt (Metric.continuous_boundaryDist Ω) continuous_const)
                    have hsub : Metric.boundaryStrip Ω R_r' ∩ Metric.ball z₀ (r' / 2) ⊆
                        interior K_z := interior_maximal
                      (fun q hq ↦ ⟨subset_closure hq.1, Metric.ball_subset_closedBall hq.2⟩)
                      (h_strip_open.inter Metric.isOpen_ball)
                    exact hw.2 (hsub ⟨Metric.mem_boundaryStrip_iff.mpr ⟨hwΩ, hlt⟩, hlt_sph⟩)
                  exact (min_le_right _ _).trans (hΦ_sph z₀ w hwK.1 h_sph)
                · have hw_dist_le : Metric.boundaryDist Ω w ≤ R_r' := by
                    have hnhds_ne : NeBot (𝓝[Metric.boundaryStrip Ω R_r'] w) :=
                      mem_closure_iff_nhdsWithin_neBot.mp hwK.1
                    exact isClosed_Iic.mem_of_tendsto
                      ((Metric.continuous_boundaryDist Ω).continuousAt.mono_left
                        nhdsWithin_le_nhds)
                      (eventually_nhdsWithin_of_forall fun q hq ↦
                        (Metric.mem_boundaryStrip_iff.mp hq).2.le)
                  exact (min_le_left _ _).trans (hΦ_top z₀ w hwΩ (le_antisymm hw_dist_le hge))
              have hwz₀_le : ‖w - z₀‖ ≤ r' / 2 := by
                have h1 := Metric.mem_closedBall.mp hwK.2; rwa [dist_eq_norm] at h1
              have h1 : |boundaryGreenCorrector 2 Ω y w - boundaryGreenCorrector 2 Ω y z₀| ≤
                  M_u := h_osc_bd hz₀_fr hyz₀_ge (hKz_sub_cl hwK) hwz₀_le
              have h2 : |fundamentalSolution 2 (y - w) - fundamentalSolution 2 (y - z₀)| ≤ 1 := by
                have h2a :=
                  (abs_fundamentalSolution_two_sub_le hr_pos hyz₀_ge hwz₀_le hr'_le_r8).trans
                    (mul_le_mul_of_nonneg_left
                      (show ‖w - z₀‖ ≤ r / 16 by linarith only [hwz₀_le, hr'_le_r8])
                      (by positivity))
                linarith only [h2a,
                  show (4 / r) * (r / 16) = 1 / 4 by field_simp [hr_pos.ne']; ring]
              have htilde_le : |h_tilde w| ≤ M_u + 1 := by
                rw [show h_tilde w =
                    (boundaryGreenCorrector 2 Ω y w - boundaryGreenCorrector 2 Ω y z₀) -
                    (fundamentalSolution 2 (y - w) - fundamentalSolution 2 (y - z₀)) by
                      dsimp [h_tilde]
                      rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hy hz₀_fr]; ring]
                exact (abs_sub _ _).trans (add_le_add h1 h2)
              have h3 : M_u + 1 ≤ A_u * Φ_r' z₀ w :=
                (by rw [hAu_def]; exact div_mul_cancel₀ _ hmin_clo_pos.ne' :
                  A_u * min c_lo 1 = M_u + 1) ▸ mul_le_mul_of_nonneg_left hΦ_ge_min hAu_nn
              dsimp [v_z]; linarith only [h_sgn_u, htilde_le, h3]
            · have hw_fr : w ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hKz_sub_cl hwK, hwΩ⟩
              have h0 : h_tilde w = 0 := by
                dsimp [h_tilde]
                rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hy hw_fr, sub_self]
              have h2 := hΦ_fr z₀ w hw_fr
              dsimp [v_z]; rw [h0, mul_zero, zero_sub]; nlinarith only [h2, hAu_nn]
        dsimp [v_z] at hv_le; linarith only [hv_le]
      have habs_tilde : |h_tilde z| ≤ A_u * Φ_r' z₀ z := abs_le.mpr
        ⟨by have h := h_pm (-1) (by norm_num); linarith only [h],
         by have h := h_pm 1 (by norm_num); linarith only [h]⟩
      have hΦ_z : Φ_r' z₀ z ≤ c_hi * (Metric.boundaryDist Ω z / r') :=
        hΦ_eval z₀ z (Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_strip⟩) hzz₀
      have h_term1 : A_u * Φ_r' z₀ z ≤ (6 * A_u * c_hi) * (s / r') := by
        have h1 : A_u * Φ_r' z₀ z ≤ (A_u * c_hi) * (Metric.boundaryDist Ω z / r') := by
          nlinarith only [hΦ_z, hAu_nn]
        have h2 : (A_u * c_hi) * (Metric.boundaryDist Ω z / r') ≤ (A_u * c_hi) * ((6 * s) / r') :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hdz_le_6s hr'_pos.le) (mul_nonneg hAu_nn hchi_nn)
        linarith only [h1, h2,
          show (A_u * c_hi) * ((6 * s) / r') = (6 * A_u * c_hi) * (s / r') by ring]
      have hzz₀_le_r'2 : ‖z - z₀‖ ≤ r' / 2 := by
        rw [hzz₀]; linarith only [hdz_le_6s, h12s_lt_r', hs_pos]
      have h_term2 : |fundamentalSolution 2 (y - z) - fundamentalSolution 2 (y - z₀)| ≤
          24 * (s / r') := by
        have h1 : (4 / r) * ‖z - z₀‖ ≤ 24 * (s / r) := by
          have h2 := mul_le_mul_of_nonneg_left (hzz₀ ▸ hdz_le_6s) (show 0 ≤ 4 / r by positivity)
          linarith only [h2, show (4 / r) * (6 * s) = 24 * (s / r) by ring]
        exact (abs_fundamentalSolution_two_sub_le hr_pos hyz₀_ge hzz₀_le_r'2 hr'_le_r8).trans
          (h1.trans (by gcongr; linarith only [hr'_le_r8, hr_pos]))
      calc |u z| ≤ |h_tilde z + (fundamentalSolution 2 (y - z) - fundamentalSolution 2 (y - z₀))| +
            |boundaryGreenCorrector 2 Ω y z₀ - boundaryGreenCorrector 2 Ω y x₀| := by
            rw [show u z = h_tilde z +
              (fundamentalSolution 2 (y - z) - fundamentalSolution 2 (y - z₀)) +
              (boundaryGreenCorrector 2 Ω y z₀ - boundaryGreenCorrector 2 Ω y x₀) by
                dsimp [u, h_tilde]
                rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hy hz₀_fr]; ring]
            exact abs_add_le _ _
        _ ≤ |h_tilde z| + |fundamentalSolution 2 (y - z) - fundamentalSolution 2 (y - z₀)| +
              |boundaryGreenCorrector 2 Ω y z₀ - boundaryGreenCorrector 2 Ω y x₀| :=
            add_le_add_left (abs_add_le _ _) _
        _ ≤ (6 * A_u * c_hi + 72) * (s / r') := by
            linarith only [habs_tilde, h_term1, h_term2, h_lip_z₀x₀,
              show (6 * A_u * c_hi) * (s / r') + 24 * (s / r') + 48 * (s / r') =
                (6 * A_u * c_hi + 72) * (s / r') by ring]
        _ ≤ C_u_ball * (s / r') := mul_le_mul_of_nonneg_right
            (hCuball_def ▸ le_max_left _ _) (div_nonneg hs_pos.le hr'_pos.le)
    · have hz_ge : R_r' ≤ Metric.boundaryDist Ω z := le_of_not_gt hz_strip
      have h1_le : 1 ≤ (6 / c_R) * (s / r') := by
        rw [show (6 / c_R) * (s / r') = (6 * s) / (c_R * r') by ring,
          one_le_div (mul_pos hcR_pos hr'_pos)]
        exact hcR_le_Rr'.trans (hz_ge.trans hdz_le_6s)
      have huz_le : |boundaryGreenCorrector 2 Ω y z - boundaryGreenCorrector 2 Ω y z₀| ≤ M_u :=
        h_osc_bd hz₀_fr hyz₀_ge (subset_closure hzΩ)
          (by rw [hzz₀]; linarith only [hdz_le_6s, h12s_lt_r', hs_pos])
      have hc_le : M_u / c_R * 6 + 48 ≤ C_u_ball :=
        hCuball_def ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hu_eq : u z = (boundaryGreenCorrector 2 Ω y z - boundaryGreenCorrector 2 Ω y z₀) +
          (boundaryGreenCorrector 2 Ω y z₀ - boundaryGreenCorrector 2 Ω y x₀) := by
        dsimp [u]; ring
      calc |u z| ≤ |boundaryGreenCorrector 2 Ω y z - boundaryGreenCorrector 2 Ω y z₀| +
            |boundaryGreenCorrector 2 Ω y z₀ - boundaryGreenCorrector 2 Ω y x₀| := by
            rw [hu_eq]; exact abs_add_le _ _
        _ ≤ (M_u / c_R * 6 + 48) * (s / r') := by
            have h1 := huz_le.trans (le_mul_of_one_le_right hMu_pos.le h1_le)
            linarith only [h1, h_lip_z₀x₀,
              show M_u * ((6 / c_R) * (s / r')) + 48 * (s / r') =
                (M_u / c_R * 6 + 48) * (s / r') by ring]
        _ ≤ C_u_ball * (s / r') :=
            mul_le_mul_of_nonneg_right hc_le (div_nonneg hs_pos.le hr'_pos.le)

/-- **Interior-to-boundary gradient estimate for the two-dimensional Dirichlet Green kernel.**
On any bounded `C²` domain `Ω ⊆ ℝ²` satisfying the two-dimensional Kelvin bounds with constant
`C₀ > 0`, there exists `C₁ > 0` depending only on `Ω` and `C₀` such that for all `x, y ∈ Ω`
with `x ≠ y`, `z ↦ boundaryGreenKernel 2 Ω z y` is Fréchet differentiable at `x` and
`‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤`
`C₁ * min (‖x - y‖ ^ (1 - (2 : ℝ))) (Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(2 : ℝ)))`. -/
theorem IsC2Domain.exists_boundaryGreenKernel_two_gradient_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsC2Domain (by norm_num : 1 ≤ 2) Ω)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (h_kel2 : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      boundaryGreenKernel 2 Ω x y ≤ C₀ * Real.log (2 + Metric.diam Ω / ‖x - y‖) ∧
        (Metric.boundaryDist Ω y ≤ 2 * ‖x - y‖ →
          boundaryGreenKernel 2 Ω x y ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖x - y‖))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x ∧
          ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤
            C₁ * min (‖x - y‖ ^ (1 - (2 : ℝ)))
              (Metric.boundaryDist Ω y * ‖x - y‖ ^ (-(2 : ℝ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨δ_bar, c_lo, c_hi, c_R, r_W, M_hess, W, ρ_tilde,
    hδbar_pos, hclo_pos, hclo_le_chi, hcR_pos, _, hrW_pos, _,
    hW_open, _, hball_W, _, _, _, _, h_barrier⟩ :=
    IsC2Domain.exists_superharmonic_collar_barrier hΩ
  obtain ⟨δ_refl, C_refl, hδrefl_pos, hCrefl_pos, h_refl⟩ :=
    IsC2Domain.exists_boundaryGreenKernel_two_reflection_bound hΩ
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le hclo_pos hclo_le_chi
  have hmin_clo_pos : 0 < min c_lo 1 := lt_min hclo_pos zero_lt_one
  let C_bar_fac : ℝ := c_hi / min c_lo 1
  have hCbar_pos : 0 < C_bar_fac := div_pos hchi_pos hmin_clo_pos
  let C_ell : ℝ := 2 ^ 2 * (2 : ℝ)
  have hCell_pos : 0 < C_ell := by dsimp [C_ell]; positivity
  let C_bnd : ℝ := 6 * max C_bar_fac (1 / c_R)
  have hCbnd_pos : 0 < C_bnd := by positivity
  -- Collar comparison helper when `Metric.boundaryDist Ω x < ‖x - y‖`.
  have h_collar_ball : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      Metric.boundaryDist Ω x < ‖x - y‖ →
      ∀ {M_ref : ℝ}, 0 ≤ M_ref →
      (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Ω →
        dist w x ≤ (7 / 8 : ℝ) * ‖x - y‖ → boundaryGreenKernel 2 Ω y w ≤ M_ref) →
      ∀ z ∈ Metric.ball x (2 * min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4)),
        boundaryGreenKernel 2 Ω y z ≤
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
    have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x (by linarith)
    have hdz_le_6s : Metric.boundaryDist Ω z ≤ 6 * s := by
      have h1 := sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω z x)).2
      linarith
    set r' : ℝ := min (r / 2) 1 with hr'_eq
    have hr'_pos : 0 < r' := lt_min (by positivity) zero_lt_one
    have hr'_le1 : r' ≤ 1 := min_le_right _ _
    have hr'_le_r2 : r' ≤ r / 2 := min_le_left _ _
    obtain ⟨R_r', Φ_r', hRr'_pos, hcR_le_Rr', hRr'_le_δbar, hRr'_le_r'4,
      hΦ_cd, hΦ_fr, hΦ_lap, hΦ_top, hΦ_sph, hΦ_eval⟩ := h_barrier hr'_pos hr'_le1
    have hyz_ge_r' : r' ≤ ‖y - z‖ := by
      have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
      rw [dist_comm y x, dist_eq_norm, dist_eq_norm] at htri; linarith
    by_cases hz_strip : Metric.boundaryDist Ω z < R_r'
    · have hz_mem : z ∈ Metric.boundaryStrip Ω R_r' :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hz_strip⟩
      have hM_on : ∀ w ∈ closure (Metric.boundaryStrip Ω R_r') ∩
          Metric.closedBall z (r' / 2 + R_r'), w ∈ Ω → boundaryGreenKernel 2 Ω y w ≤ M_ref :=
        fun w hw hwΩ ↦ hM_ball hwΩ (by
          have hwz : dist w z ≤ r' / 2 + R_r' := Metric.mem_closedBall.mp hw.2
          calc dist w x ≤ dist w z + dist z x := dist_triangle w z x
            _ ≤ (r' / 2 + R_r') + 2 * s := add_le_add hwz hz_dist.le
            _ ≤ (3 / 4 : ℝ) * r' + r / 2 := by linarith
            _ ≤ (3 / 4 : ℝ) * (r / 2) + r / 2 := by linarith
            _ = (7 / 8 : ℝ) * r := by ring)
      have hfac_le : C_bar_fac ≤ max C_bar_fac (1 / c_R) := le_max_left _ _
      calc boundaryGreenKernel 2 Ω y z
          ≤ M_ref / min c_lo 1 * c_hi * (Metric.boundaryDist Ω z / r') :=
            IsC2Domain.exists_collar_barrier_bound hΩ
              hclo_pos hrW_pos hW_open hball_W
              hr'_pos hRr'_pos hRr'_le_δbar hRr'_le_r'4
              hΦ_cd hΦ_fr hΦ_lap hΦ_top hΦ_sph hΦ_eval hy hz_mem hyz_ge_r' hM_nn hM_on
        _ = C_bar_fac * M_ref * (Metric.boundaryDist Ω z / r') := by dsimp [C_bar_fac]; ring
        _ ≤ C_bar_fac * M_ref * ((6 * s) / r') := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hdz_le_6s hr'_pos.le) (by positivity)
        _ = (6 * C_bar_fac) * M_ref * (s / r') := by ring
        _ ≤ C_bnd * M_ref * (s / r') := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hM_nn) (div_nonneg hs_pos.le hr'_pos.le)
    · have hz_ge : R_r' ≤ Metric.boundaryDist Ω z := le_of_not_gt hz_strip
      have hzx_le : dist z x ≤ (7 / 8 : ℝ) * r := by linarith
      have h1_le : 1 ≤ (1 / c_R) * (Metric.boundaryDist Ω z / r') := by
        rw [show (1 / c_R) * (Metric.boundaryDist Ω z / r') =
          Metric.boundaryDist Ω z / (c_R * r') by ring, one_le_div (mul_pos hcR_pos hr'_pos)]
        exact hcR_le_Rr'.trans hz_ge
      have hfac_le : 1 / c_R ≤ max C_bar_fac (1 / c_R) := le_max_right _ _
      calc boundaryGreenKernel 2 Ω y z
          ≤ M_ref := hM_ball hzΩ hzx_le
        _ = M_ref * 1 := (mul_one _).symm
        _ ≤ M_ref * ((1 / c_R) * (Metric.boundaryDist Ω z / r')) :=
            mul_le_mul_of_nonneg_left h1_le hM_nn
        _ ≤ M_ref * ((1 / c_R) * ((6 * s) / r')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdz_le_6s hr'_pos.le)
                (by positivity)) hM_nn
        _ = (6 * (1 / c_R)) * M_ref * (s / r') := by ring
        _ ≤ C_bnd * M_ref * (s / r') := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hM_nn) (div_nonneg hs_pos.le hr'_pos.le)
  -- Interior elliptic gradient helper on `Metric.ball x (2 * s)`.
  have h_ball_grad : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ z ∈ Metric.ball x (2 * min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4)),
        boundaryGreenKernel 2 Ω y z ≤ M) →
      DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x ∧
      ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤
        C_ell * M / min (Metric.boundaryDist Ω x / 4) (‖x - y‖ / 4) := by
    intro x y hx hy hxy M hM_nn hM_bd
    set r : ℝ := ‖x - y‖ with hr_eq
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set s : ℝ := min (Metric.boundaryDist Ω x / 4) (r / 4) with hs_eq
    have hdx_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have h_symm_fn : (fun z ↦ boundaryGreenKernel 2 Ω z y) = boundaryGreenKernel 2 Ω y :=
      funext fun z ↦ boundaryGreenKernel_symm hΩ z y
    have h_harm_ball : HarmonicOnNhd (fun z ↦ boundaryGreenKernel 2 Ω z y)
        (Metric.ball x (2 * s)) := by
      rw [h_symm_fn]; intro z hz
      have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
      have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x
        (hz_dist.trans_le (by linarith [min_le_left (Metric.boundaryDist Ω x / 4) (r / 4)]))
      have hzy : z ≠ y := fun hzy ↦ by
        subst hzy; rw [dist_comm, dist_eq_norm] at hz_dist
        linarith [min_le_right (Metric.boundaryDist Ω x / 4) (r / 4)]
      exact harmonicOnNhd_boundaryGreenKernel hΩ hy z ⟨hzΩ, hzy⟩
    have habs_bd : ∀ z ∈ Metric.ball x (2 * s), |boundaryGreenKernel 2 Ω z y| ≤ M := fun z hz ↦ by
      rw [abs_of_nonneg (boundaryGreenKernel_nonneg hΩ z y), boundaryGreenKernel_symm hΩ]
      exact hM_bd z hz
    exact ⟨(h_harm_ball x (Metric.mem_ball_self (by positivity))).1.differentiableAt (by norm_num),
      norm_fderiv_harmonicOnNhd_le_of_norm_le h_harm_ball hs_pos habs_bd⟩
  have h_inv_r' : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      1 / min (‖x - y‖ / 2) 1 ≤ 2 * max 1 (Metric.diam Ω) / ‖x - y‖ := by
    intro x y hx hy hxy
    have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle_diam : ‖x - y‖ ≤ Metric.diam Ω :=
      norm_sub_le_diam_two hΩ.isBounded (subset_closure hx) (subset_closure hy)
    rcases le_total (‖x - y‖ / 2) 1 with hle1 | hge1
    · rw [min_eq_left hle1, one_div, inv_div]
      exact div_le_div_of_nonneg_right (by linarith only [le_max_left (1 : ℝ) (Metric.diam Ω)])
        hr_pos.le
    · rw [min_eq_right hge1, div_one, le_div_iff₀ hr_pos]
      linarith only [le_max_left (1 : ℝ) (Metric.diam Ω),
        le_max_right (1 : ℝ) (Metric.diam Ω), hle_diam, hr_pos]
  let M_hy_far : ℝ :=
    (1 / (2 * Real.pi)) * max (|Real.log (δ_refl / 2)|) (Real.log (Metric.diam Ω + 2)) + 1
  have hMhy_pos : 0 < M_hy_far := by
    have : 0 ≤ max (|Real.log (δ_refl / 2)|) (Real.log (Metric.diam Ω + 2)) :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  -- Uniform boundary and global bounds on `h^y` when `δ_refl / 2 ≤ d(y, ∂Ω)`.
  have h_hy_fr_bd : ∀ {y w : EuclideanSpace ℝ (Fin 2)}, y ∈ Ω → w ∈ frontier Ω →
      δ_refl / 2 ≤ Metric.boundaryDist Ω y → |boundaryGreenCorrector 2 Ω y w| ≤ M_hy_far := by
    intro y w hy hw hdy_far
    rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hy hw, fundamentalSolution_two,
      abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 1 / (2 * Real.pi) by positivity)]
    have hyw_lo : δ_refl / 2 ≤ ‖y - w‖ := by
      rw [← dist_eq_norm]
      exact hdy_far.trans (Metric.boundaryDist_le_dist_of_notMem (hΩ.isOpen.frontier_eq ▸ hw).2)
    have hyw_hi : ‖y - w‖ ≤ Metric.diam Ω + 2 :=
      (norm_sub_le_diam_two hΩ.isBounded (subset_closure hy) hw.1).trans (by linarith)
    have hlog_le : |Real.log ‖y - w‖| ≤
        max (|Real.log (δ_refl / 2)|) (Real.log (Metric.diam Ω + 2)) :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log (by positivity) hyw_lo)),
        (Real.log_le_log (lt_of_lt_of_le (by positivity) hyw_lo) hyw_hi).trans (le_max_right _ _)⟩
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    dsimp [M_hy_far]; nlinarith only [hpi, hlog_le]
  have h_hy_far_bd : ∀ {y z : EuclideanSpace ℝ (Fin 2)}, y ∈ Ω → z ∈ Ω →
      δ_refl / 2 ≤ Metric.boundaryDist Ω y → |boundaryGreenCorrector 2 Ω y z| ≤ M_hy_far := by
    intro y z hy hz hdy_far
    have h_harm_w : ∀ w ∈ interior (closure Ω), HarmonicAt (boundaryGreenCorrector 2 Ω y) w :=
      fun w hw ↦ harmonicOnNhd_boundaryGreenCorrector hΩ hy w (hΩ.interior_closure_eq ▸ hw)
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have hmax := TauCeti.le_of_laplacian_nonneg_le_frontier (m := M_hy_far)
        hΩ.isCompact_closure (continuousOn_boundaryGreenCorrector hΩ hy).neg
        (fun w hw ↦ (h_harm_w w hw).1.neg)
        (fun w hw ↦ by
          rw [show -boundaryGreenCorrector 2 Ω y =
                (-1 : ℝ) • boundaryGreenCorrector 2 Ω y from by ext q; simp,
            laplacian_smul (-1 : ℝ) (h_harm_w w hw).1]
          simp [(h_harm_w w hw).2.self_of_nhds])
        (fun w hw ↦ by
          simp only [Pi.neg_apply]
          linarith [(abs_le.mp (h_hy_fr_bd hy (hΩ.frontier_closure_eq ▸ hw) hdy_far)).1])
        (subset_closure hz)
      simp only [Pi.neg_apply] at hmax; linarith
    · exact TauCeti.le_of_laplacian_nonneg_le_frontier (m := M_hy_far)
        hΩ.isCompact_closure (continuousOn_boundaryGreenCorrector hΩ hy)
        (fun w hw ↦ (h_harm_w w hw).1)
        (fun w hw ↦ le_of_eq (h_harm_w w hw).2.self_of_nhds.symm)
        (fun w hw ↦ (abs_le.mp (h_hy_fr_bd hy (hΩ.frontier_closure_eq ▸ hw) hdy_far)).2)
        (subset_closure hz)
  -- Harmonic corrector gradient bound when `Metric.boundaryDist Ω x ≥ c_x * ‖x - y‖`.
  have h_hy_grad_of_dx_ge : ∀ {c_x : ℝ}, 0 < c_x →
      ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ Ω → y ∈ Ω → x ≠ y →
      c_x * ‖x - y‖ ≤ Metric.boundaryDist Ω x →
      ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ ≤
        (1 / (c_x * TauCeti.roundSphereVolume 1) +
          (4 / c_x) * C_ell * max M_hy_far C_refl) * ‖x - y‖⁻¹ := by
    intro c_x hcx_pos x y hx hy hxy hcx_le_dx
    set r : ℝ := ‖x - y‖ with hr_eq
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set s_x : ℝ := Metric.boundaryDist Ω x / 4 with hsx_eq
    have hsx_pos : 0 < s_x := by
      have : 0 < Metric.boundaryDist Ω x :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
      positivity
    have h_sx_inv : 1 / s_x ≤ (4 / c_x) * r⁻¹ := by
      have h_eq : 1 / s_x = 4 / Metric.boundaryDist Ω x := by dsimp [s_x]; ring
      rw [h_eq]
      calc 4 / Metric.boundaryDist Ω x
          ≤ 4 / (c_x * r) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcx_le_dx
        _ = (4 / c_x) * r⁻¹ := by field_simp [hcx_pos.ne', hr_pos.ne']
    rcases le_or_gt (δ_refl / 2) (Metric.boundaryDist Ω y) with hdy_far | hdy_near
    · have h_harm_sx : HarmonicOnNhd (boundaryGreenCorrector 2 Ω y)
          (Metric.ball x (2 * s_x)) := fun z hz ↦ by
        have hz_dist : dist z x < 2 * s_x := Metric.mem_ball.mp hz
        exact harmonicOnNhd_boundaryGreenCorrector hΩ hy z
          (mem_of_dist_lt_boundaryDist_two x (by linarith))
      have h_bd_sx : ∀ z ∈ Metric.ball x (2 * s_x),
          |boundaryGreenCorrector 2 Ω y z| ≤ M_hy_far := fun z hz ↦ by
        have hz_dist : dist z x < 2 * s_x := Metric.mem_ball.mp hz
        exact h_hy_far_bd hy (mem_of_dist_lt_boundaryDist_two x (by linarith)) hdy_far
      have hg1 := norm_fderiv_harmonicOnNhd_le_of_norm_le h_harm_sx hsx_pos h_bd_sx
      have hm_le : M_hy_far ≤ max M_hy_far C_refl := le_max_left _ _
      have hS : 0 < TauCeti.roundSphereVolume 1 := TauCeti.roundSphereVolume_pos 1
      calc ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖
          ≤ 2 ^ 2 * 2 * M_hy_far / s_x := hg1
        _ = C_ell * M_hy_far * (1 / s_x) := by dsimp [C_ell]; ring
        _ ≤ C_ell * max M_hy_far C_refl * ((4 / c_x) * r⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_le hCell_pos.le) h_sx_inv
              (by positivity) (by positivity)
        _ = ((4 / c_x) * C_ell * max M_hy_far C_refl) * r⁻¹ := by ring
        _ ≤ (1 / (c_x * TauCeti.roundSphereVolume 1) +
              (4 / c_x) * C_ell * max M_hy_far C_refl) * r⁻¹ := by
            have : 0 ≤ (1 / (c_x * TauCeti.roundSphereVolume 1)) * r⁻¹ := by positivity
            linarith
    · have hy_refl : y ∈ Metric.boundaryStrip Ω δ_refl :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hy, by linarith⟩
      obtain ⟨y_star, hystar_not_cl, h_wmp_y, _, _⟩ := h_refl hy_refl
      let diff_hy : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun z ↦ boundaryGreenCorrector 2 Ω y z - fundamentalSolution 2 (z - y_star)
      have hystar_compl : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y_star)
          (closure Ω) ({0}ᶜ) := fun z hz h0 ↦ hystar_not_cl ((sub_eq_zero.mp h0) ▸ hz)
      have hGystar_cd : ContDiffOn ℝ 2
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ fundamentalSolution 2 (z - y_star)) (closure Ω) :=
        ((contDiffOn_fundamentalSolution_compl_zero (by norm_num)).of_le le_top).comp
          (contDiff_id.sub contDiff_const).contDiffOn hystar_compl
      have h_harm_diff : HarmonicOnNhd diff_hy (Metric.ball x (2 * s_x)) := fun z hz ↦ by
        have hz_dist : dist z x < 2 * s_x := Metric.mem_ball.mp hz
        have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x (by linarith)
        have h1 := (harmonicOnNhd_boundaryGreenCorrector hΩ hy z hzΩ).1
        have h2 := hGystar_cd.contDiffAt (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hzΩ⟩)
        refine ⟨h1.sub h2, ?_⟩
        filter_upwards [hΩ.isOpen.mem_nhds hzΩ] with w hwΩ
        have hw1 := (harmonicOnNhd_boundaryGreenCorrector hΩ hy w hwΩ).1
        have hw2 := hGystar_cd.contDiffAt (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hwΩ⟩)
        have hwne : w - y_star ≠ 0 := hystar_compl (subset_closure hwΩ)
        have h_eq : diff_hy = boundaryGreenCorrector 2 Ω y +
            (-1 : ℝ) • (fun u ↦ fundamentalSolution 2 (u - y_star)) := by
          ext u; simp [diff_hy]; ring
        have hw_smul : ContDiffAt ℝ 2 ((-1 : ℝ) • (fun u ↦ fundamentalSolution 2 (u - y_star))) w :=
          hw2.const_smul (-1 : ℝ)
        rw [h_eq, hw1.laplacian_add hw_smul, laplacian_smul (-1 : ℝ) hw2]
        have hshift : (fun u : EuclideanSpace ℝ (Fin 2) ↦ fundamentalSolution 2 (u - y_star)) =
            fun u ↦ fundamentalSolution 2 (u + (-y_star)) := by ext u; simp [sub_eq_add_neg]
        rw [hshift, congrFun (TauCeti.laplacian_comp_add_right (fundamentalSolution 2) (-y_star)) w,
          ← sub_eq_add_neg, laplacian_fundamentalSolution (by norm_num) hwne]
        simp [(harmonicOnNhd_boundaryGreenCorrector hΩ hy w hwΩ).2.self_of_nhds]
      have h_bd_diff : ∀ z ∈ Metric.ball x (2 * s_x), |diff_hy z| ≤ C_refl := fun z hz ↦ by
        have hz_dist : dist z x < 2 * s_x := Metric.mem_ball.mp hz
        exact h_wmp_y (subset_closure (mem_of_dist_lt_boundaryDist_two x (by linarith)))
      have hg_diff := norm_fderiv_harmonicOnNhd_le_of_norm_le h_harm_diff hsx_pos h_bd_diff
      have hxystar_ne : x - y_star ≠ 0 := hystar_compl (subset_closure hx)
      have hxystar_ge_cxr : c_x * r ≤ ‖x - y_star‖ := by
        have h1 : Metric.boundaryDist Ω x ≤ dist x y_star :=
          Metric.boundaryDist_le_dist_of_notMem fun h ↦ hystar_not_cl (subset_closure h)
        rw [dist_eq_norm] at h1; linarith
      have hdiff_star : DifferentiableAt ℝ (fun z ↦ fundamentalSolution 2 (z - y_star)) x :=
        ((contDiffAt_fundamentalSolution (N := 2) (hN := by norm_num) (k := 2)
          hxystar_ne).differentiableAt (by norm_num)).comp x
          (differentiableAt_id.sub (differentiableAt_const y_star))
      have h_norm_star : ‖fderiv ℝ (fun z ↦ fundamentalSolution 2 (z - y_star)) x‖ ≤
          (1 / (c_x * TauCeti.roundSphereVolume 1)) * r⁻¹ := by
        have h_id_sub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y_star)
            (ContinuousLinearMap.id ℝ _) x := by
          convert (hasFDerivAt_id x).sub (hasFDerivAt_const y_star x) using 1
          · rfl
          · exact (sub_zero _).symm
        rw [show (fun z ↦ fundamentalSolution 2 (z - y_star)) =
              (fundamentalSolution 2) ∘ fun z ↦ z - y_star from rfl,
          fderiv_comp x ((contDiffAt_fundamentalSolution (N := 2) (hN := by norm_num)
            (z := x - y_star) (hz := hxystar_ne) (k := 2)).differentiableAt (by norm_num))
            h_id_sub.differentiableAt, h_id_sub.fderiv, ContinuousLinearMap.comp_id,
          norm_fderiv_fundamentalSolution (by norm_num) hxystar_ne, pow_one, ← div_eq_mul_inv,
          one_div]
        have hS : 0 < TauCeti.roundSphereVolume 1 := TauCeti.roundSphereVolume_pos 1
        have h_mul : c_x * TauCeti.roundSphereVolume 1 * r ≤
            TauCeti.roundSphereVolume 1 * ‖x - y_star‖ := by
          calc c_x * TauCeti.roundSphereVolume 1 * r
              = TauCeti.roundSphereVolume 1 * (c_x * r) := by ring
            _ ≤ TauCeti.roundSphereVolume 1 * ‖x - y_star‖ :=
                mul_le_mul_of_nonneg_left hxystar_ge_cxr hS.le
        rw [show (2 - 1 : ℕ) = 1 from rfl, ← one_div, div_div]
        exact one_div_le_one_div_of_le (by positivity) h_mul
      have hdiff_hy : DifferentiableAt ℝ (boundaryGreenCorrector 2 Ω y) x :=
        (harmonicOnNhd_boundaryGreenCorrector hΩ hy x hx).1.differentiableAt (by norm_num)
      have h_hy_eq : boundaryGreenCorrector 2 Ω y =
          fun z ↦ diff_hy z + fundamentalSolution 2 (z - y_star) := by ext z; simp [diff_hy]
      have hdiff_diff : DifferentiableAt ℝ diff_hy x := hdiff_hy.sub hdiff_star
      have hg_diff_bd : ‖fderiv ℝ diff_hy x‖ ≤ ((4 / c_x) * C_ell * max M_hy_far C_refl) * r⁻¹ := by
        calc ‖fderiv ℝ diff_hy x‖ ≤ 2 ^ 2 * 2 * C_refl / s_x := hg_diff
          _ = C_ell * C_refl * (1 / s_x) := by dsimp [C_ell]; ring
          _ ≤ C_ell * max M_hy_far C_refl * ((4 / c_x) * r⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hCell_pos.le) h_sx_inv
                (by positivity) (by positivity)
          _ = ((4 / c_x) * C_ell * max M_hy_far C_refl) * r⁻¹ := by ring
      calc ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖
          = ‖fderiv ℝ diff_hy x + fderiv ℝ (fun z ↦ fundamentalSolution 2 (z - y_star)) x‖ := by
            rw [h_hy_eq, fderiv_fun_add hdiff_diff hdiff_star]
        _ ≤ ‖fderiv ℝ diff_hy x‖ + ‖fderiv ℝ (fun z ↦ fundamentalSolution 2 (z - y_star)) x‖ :=
            norm_add_le _ _
        _ ≤ (1 / (c_x * TauCeti.roundSphereVolume 1) +
              (4 / c_x) * C_ell * max M_hy_far C_refl) * r⁻¹ := by linarith
  -- Assemble constants across all regimes in dimension `2`.
  let c_exp : ℝ := min (1 / 8 : ℝ) (Real.exp (-2 * Real.pi * C_refl) / 16)
  have hcexp_pos : 0 < c_exp := lt_min (by norm_num) (by positivity)
  have hcexp_le_eighth : c_exp ≤ 1 / 8 := min_le_left _ _
  have hcexp_le_exp : c_exp ≤ Real.exp (-2 * Real.pi * C_refl) / 16 := min_le_right _ _
  obtain ⟨M_u, hMu_def⟩ : ∃ v, v = max 1 (max (2 * M_hy_far) (4 * C_refl + 3)) := ⟨_, rfl⟩
  have hMu_ge1 : 1 ≤ M_u := hMu_def ▸ le_max_left _ _
  have hMu_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one hMu_ge1
  obtain ⟨A_u, hAu_def⟩ : ∃ v, v = (M_u + 1) / min c_lo 1 := ⟨_, rfl⟩
  have hAu_nn : 0 ≤ A_u := hAu_def ▸ div_nonneg (by positivity) hmin_clo_pos.le
  obtain ⟨K_2_collar_u, hK2collar_def⟩ : ∃ v, v = C_ell *
      (max (6 * A_u * c_hi + 72) (max (24 * M_u) (max (M_u / c_R * 6 + 48) (12 * M_u / c_exp)))) *
      (1 / c_exp) * max 1 (max 1 (1 / r_W) * Metric.diam Ω) := ⟨_, rfl⟩
  obtain ⟨K_2_near, hK2near_def⟩ : ∃ v, v =
      4 * max (5 / TauCeti.roundSphereVolume 1 + 16 * C_ell * max M_hy_far C_refl)
        (5 / TauCeti.roundSphereVolume 1 + K_2_collar_u) := ⟨_, rfl⟩
  let K_2_int : ℝ := 24 * C_ell * C₀
  let K_2_far : ℝ := 2 / TauCeti.roundSphereVolume 1 + 4 * C_ell * max M_hy_far C_refl
  let K_2_bnd_near_y : ℝ := 2 * C_ell * C_bnd * (24 * C₀) * max 1 (Metric.diam Ω)
  obtain ⟨C₁, hC1_def⟩ : ∃ v, v =
      max K_2_int (max K_2_far (max (2 * K_2_bnd_near_y + 1) K_2_near)) := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by
    rw [hC1_def]
    exact lt_of_lt_of_le (by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C₁, hC₁_pos, fun {x y} hx hy hxy ↦ ?_⟩
  set r : ℝ := ‖x - y‖ with hr_eq
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdy_nn : 0 ≤ Metric.boundaryDist Ω y := Metric.boundaryDist_nonneg Ω y
  set s : ℝ := min (Metric.boundaryDist Ω x / 4) (r / 4) with hs_eq
  have hdx_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have h_symm_fn : (fun z ↦ boundaryGreenKernel 2 Ω z y) = boundaryGreenKernel 2 Ω y :=
    funext fun z ↦ boundaryGreenKernel_symm hΩ z y
  have hdiff : DifferentiableAt ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x := by
    rw [h_symm_fn]
    exact (harmonicOnNhd_boundaryGreenKernel hΩ hy x ⟨hx, hxy⟩).1.differentiableAt (by norm_num)
  refine ⟨hdiff, ?_⟩
  have hr_m1 : r ^ (1 - (2 : ℝ)) = r⁻¹ := by
    rw [show 1 - (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hr_m2 : r ^ (-(2 : ℝ)) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr_pos.le, Real.rpow_two]
  rw [hr_m1, hr_m2, ← div_eq_mul_inv]
  -- Helper splitting `G_2(z, y) = Γ_2(z - y) - h^y(z)` at `x`.
  have h_split_norm : ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤
      (1 / TauCeti.roundSphereVolume 1) * r⁻¹ + ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ := by
    have hev_eq : (fun z ↦ boundaryGreenKernel 2 Ω z y) =ᶠ[𝓝 x]
        fun z ↦ fundamentalSolution 2 (z - y) - boundaryGreenCorrector 2 Ω y z := by
      filter_upwards [Metric.ball_mem_nhds x (half_pos (lt_min hdx_pos hr_pos))] with z hz
      have hz_dist : dist z x < min (Metric.boundaryDist Ω x) r / 2 := Metric.mem_ball.mp hz
      have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x
        (hz_dist.trans_le (by linarith [min_le_left (Metric.boundaryDist Ω x) r]))
      have hzy : z ≠ y := fun hzy ↦ by
        subst hzy; rw [dist_comm, dist_eq_norm] at hz_dist
        linarith [min_le_right (Metric.boundaryDist Ω x) r]
      rw [boundaryGreenKernel_symm hΩ, boundaryGreenKernel_eq_sub hy hzΩ hzy.symm,
        fundamentalSolution_sub_comm y z]
    have hdiff_Γ : DifferentiableAt ℝ (fun z ↦ fundamentalSolution 2 (z - y)) x :=
      ((contDiffAt_fundamentalSolution (N := 2) (hN := by norm_num) (z := x - y)
        (hz := sub_ne_zero.mpr hxy) (k := 2)).differentiableAt (by norm_num)).comp x
        (differentiableAt_id.sub (differentiableAt_const y))
    have hdiff_hy : DifferentiableAt ℝ (boundaryGreenCorrector 2 Ω y) x :=
      (harmonicOnNhd_boundaryGreenCorrector hΩ hy x hx).1.differentiableAt (by norm_num)
    have h_norm_Γ : ‖fderiv ℝ (fun z ↦ fundamentalSolution 2 (z - y)) x‖ =
        (1 / TauCeti.roundSphereVolume 1) * r⁻¹ := by
      have h_id_sub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y)
          (ContinuousLinearMap.id ℝ _) x := by
        convert (hasFDerivAt_id x).sub (hasFDerivAt_const y x) using 1
        · rfl
        · exact (sub_zero _).symm
      rw [show (fun z ↦ fundamentalSolution 2 (z - y)) =
            (fundamentalSolution 2) ∘ fun z ↦ z - y from rfl,
        fderiv_comp x ((contDiffAt_fundamentalSolution (N := 2) (hN := by norm_num)
          (z := x - y) (hz := sub_ne_zero.mpr hxy) (k := 2)).differentiableAt (by norm_num))
          h_id_sub.differentiableAt, h_id_sub.fderiv, ContinuousLinearMap.comp_id,
        norm_fderiv_fundamentalSolution (by norm_num) (sub_ne_zero.mpr hxy), pow_one,
        ← div_eq_mul_inv, one_div]
      ring
    calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖
        = ‖fderiv ℝ (fun z ↦ fundamentalSolution 2 (z - y)) x -
            fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ := by
          rw [hev_eq.fderiv_eq, fderiv_fun_sub hdiff_Γ hdiff_hy]
      _ ≤ ‖fderiv ℝ (fun z ↦ fundamentalSolution 2 (z - y)) x‖ +
            ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ := norm_sub_le _ _
      _ = (1 / TauCeti.roundSphereVolume 1) * r⁻¹ +
            ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ := by rw [h_norm_Γ]
  rcases le_or_gt r (Metric.boundaryDist Ω x) with hr_le_dx | hdx_lt_r
  · -- Regime 1: `r ≤ Metric.boundaryDist Ω x`.
    have hs_eq_r : s = r / 4 := min_eq_right (div_le_div_of_nonneg_right hr_le_dx (by norm_num))
    rcases le_or_gt (Metric.boundaryDist Ω y) r with hdy_le_r | hr_lt_dy
    · -- Subcase 1A: `Metric.boundaryDist Ω y ≤ r`.
      have h_bd_int : ∀ z ∈ Metric.ball x (2 * s),
          boundaryGreenKernel 2 Ω y z ≤ (6 * C₀) * (Metric.boundaryDist Ω y / r) := fun z hz ↦ by
        have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
        have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x (by linarith)
        have hyz_ge : r / 2 ≤ ‖y - z‖ := by
          have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
          rw [dist_comm y x, dist_eq_norm, dist_eq_norm] at htri; linarith
        have hyz_ne : y ≠ z := fun h ↦ by subst h; simp at hyz_ge; linarith
        have hzy_ge : r / 2 ≤ ‖z - y‖ := by rwa [norm_sub_rev]
        have h1 := (h_kel2 hzΩ hy hyz_ne.symm).2 (by linarith only [hdy_le_r, hzy_ge])
        rw [boundaryGreenKernel_symm hΩ z y, norm_sub_rev z y] at h1
        have h2 : Metric.boundaryDist Ω y / ‖y - z‖ ≤ 2 * (Metric.boundaryDist Ω y / r) := by
          rw [show 2 * (Metric.boundaryDist Ω y / r) = Metric.boundaryDist Ω y / (r / 2) by ring]
          exact div_le_div_of_nonneg_left hdy_nn (by positivity) hyz_ge
        calc boundaryGreenKernel 2 Ω y z ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖y - z‖) := h1
          _ ≤ 3 * C₀ * (2 * (Metric.boundaryDist Ω y / r)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (6 * C₀) * (Metric.boundaryDist Ω y / r) := by ring
      obtain ⟨_, hgrad_int⟩ := h_ball_grad hx hy hxy (by positivity) h_bd_int
      rw [show C_ell * ((6 * C₀) * (Metric.boundaryDist Ω y / r)) / s =
        K_2_int * (Metric.boundaryDist Ω y / r ^ 2) by
          rw [hs_eq_r]; dsimp [K_2_int]; field_simp [hr_pos.ne']; ring] at hgrad_int
      have hC_le : K_2_int ≤ C₁ := hC1_def ▸ le_max_left _ _
      rw [mul_min_of_nonneg _ _ hC₁_pos.le]
      refine le_min ?_ ?_
      · have h_r2_le : Metric.boundaryDist Ω y / r ^ 2 ≤ r⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
          exact hdy_le_r.trans_eq (by field_simp [hr_pos.ne'])
        exact hgrad_int.trans ((mul_le_mul_of_nonneg_left h_r2_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr hr_pos.le)))
      · exact hgrad_int.trans
          (mul_le_mul_of_nonneg_right hC_le (div_nonneg hdy_nn (sq_nonneg r)))
    · -- Subcase 1B: `r < Metric.boundaryDist Ω y`.
      rw [min_eq_left (by
        rw [le_div_iff₀ (sq_pos_of_pos hr_pos), show r⁻¹ * r ^ 2 = r by field_simp [hr_pos.ne']]
        exact hr_lt_dy.le)]
      have h_hy_bd := h_hy_grad_of_dx_ge zero_lt_one hx hy hxy (by simpa using hr_le_dx)
      have hK_le : K_2_far ≤ C₁ := hC1_def ▸ (le_max_left _ _).trans (le_max_right _ _)
      have h_hy_bd' : ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ ≤
          ((TauCeti.roundSphereVolume 1)⁻¹ + 32 * max M_hy_far C_refl) * r⁻¹ := by
        dsimp [C_ell] at h_hy_bd; norm_num at h_hy_bd; exact h_hy_bd
      calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖
          ≤ (1 / TauCeti.roundSphereVolume 1) * r⁻¹ +
              ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ := h_split_norm
        _ ≤ K_2_far * r⁻¹ := by
            have h1 := add_le_add_right h_hy_bd' ((TauCeti.roundSphereVolume 1)⁻¹ * r⁻¹)
            rw [one_div]; exact h1.trans_eq (by dsimp [K_2_far, C_ell]; ring)
        _ ≤ C₁ * r⁻¹ := mul_le_mul_of_nonneg_right hK_le (inv_nonneg.mpr hr_pos.le)
  · -- Regime 2: `Metric.boundaryDist Ω x < r`.
    rcases le_or_gt (Metric.boundaryDist Ω y) (r / 4) with hdy_le_r4 | hr4_lt_dy
    · -- Subcase 2A: `Metric.boundaryDist Ω y ≤ r / 4`.
      let M_2_bnd : ℝ := (24 * C₀) * (Metric.boundaryDist Ω y / r)
      have hM2_nn : 0 ≤ M_2_bnd := by positivity
      have h_ball_bd : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Ω →
          dist w x ≤ (7 / 8 : ℝ) * r → boundaryGreenKernel 2 Ω y w ≤ M_2_bnd := by
        intro w hwΩ hwx
        have hyw_ge : r / 8 ≤ ‖y - w‖ := by
          have htri := dist_triangle y w x
          rw [dist_comm y x, dist_eq_norm, dist_eq_norm] at htri; linarith
        have hyw_ne : y ≠ w := fun h ↦ by subst h; simp at hyw_ge; linarith
        have h1 := (h_kel2 hwΩ hy hyw_ne.symm).2 (by rw [norm_sub_rev]; linarith)
        rw [← boundaryGreenKernel_symm hΩ y w, norm_sub_rev w y] at h1
        have h2 : Metric.boundaryDist Ω y / ‖y - w‖ ≤ 8 * (Metric.boundaryDist Ω y / r) := by
          rw [show 8 * (Metric.boundaryDist Ω y / r) = Metric.boundaryDist Ω y / (r / 8) by ring]
          exact div_le_div_of_nonneg_left hdy_nn (by positivity) hyw_ge
        calc boundaryGreenKernel 2 Ω y w
            ≤ 3 * C₀ * (Metric.boundaryDist Ω y / ‖y - w‖) := h1
          _ ≤ (24 * C₀) * (Metric.boundaryDist Ω y / r) := by nlinarith only [hC₀_pos, h2]
          _ = M_2_bnd := rfl
      have h_col := h_collar_ball hx hy hxy hdx_lt_r hM2_nn h_ball_bd
      obtain ⟨_, hgrad_col⟩ := h_ball_grad hx hy hxy (by positivity) h_col
      set r' : ℝ := min (r / 2) 1 with hr'_eq
      have hr'_pos : 0 < r' := lt_min (by positivity) zero_lt_one
      have h_simp : C_ell * (C_bnd * M_2_bnd * (s / r')) / s =
          C_ell * C_bnd * M_2_bnd * (1 / r') := by field_simp [hs_pos.ne', hr'_pos.ne']
      rw [h_simp] at hgrad_col
      have h_2K_le : 2 * K_2_bnd_near_y ≤ C₁ := by
        rw [hC1_def]
        exact (by linarith : 2 * K_2_bnd_near_y ≤ 2 * K_2_bnd_near_y + 1).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hK_le : K_2_bnd_near_y ≤ C₁ := by
        have : 0 ≤ K_2_bnd_near_y := by positivity
        linarith
      have h_raw_r2 : ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤
          K_2_bnd_near_y * (Metric.boundaryDist Ω y / r ^ 2) := by
        calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖
            ≤ C_ell * C_bnd * M_2_bnd * (1 / r') := hgrad_col
          _ ≤ C_ell * C_bnd * M_2_bnd * (2 * max 1 (Metric.diam Ω) / r) :=
              mul_le_mul_of_nonneg_left (h_inv_r' hx hy hxy) (by positivity)
          _ = K_2_bnd_near_y * (Metric.boundaryDist Ω y / r ^ 2) := by
              dsimp [K_2_bnd_near_y, M_2_bnd]; field_simp [hr_pos.ne']
      rw [mul_min_of_nonneg _ _ hC₁_pos.le]
      refine le_min ?_ ?_
      · have h_r2_le : Metric.boundaryDist Ω y / r ^ 2 ≤ 2 * r⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
          calc Metric.boundaryDist Ω y ≤ r / 4 := hdy_le_r4
            _ ≤ 2 * r := by linarith
            _ = 2 * r⁻¹ * r ^ 2 := by field_simp [hr_pos.ne']
        calc ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖
            ≤ K_2_bnd_near_y * (Metric.boundaryDist Ω y / r ^ 2) := h_raw_r2
          _ ≤ K_2_bnd_near_y * (2 * r⁻¹) := mul_le_mul_of_nonneg_left h_r2_le (by positivity)
          _ = (2 * K_2_bnd_near_y) * r⁻¹ := by ring
          _ ≤ C₁ * r⁻¹ := mul_le_mul_of_nonneg_right h_2K_le (inv_nonneg.mpr hr_pos.le)
      · exact h_raw_r2.trans
          (mul_le_mul_of_nonneg_right hK_le (div_nonneg hdy_nn (sq_nonneg r)))
    · -- Subcase 2B: `r / 4 < Metric.boundaryDist Ω y`, so `r⁻¹ ≤ 4 * boundaryDist Ω y / r ^ 2`.
      have h_inv_le_r2 : r⁻¹ ≤ 4 * (Metric.boundaryDist Ω y / r ^ 2) := by
        rw [← one_div, div_le_iff₀ hr_pos]
        rw [show 4 * (Metric.boundaryDist Ω y / r ^ 2) * r = 4 * Metric.boundaryDist Ω y / r by
          field_simp [hr_pos.ne'], one_le_div hr_pos]
        linarith
      have hKnear_le_C1 : K_2_near ≤ C₁ :=
        hC1_def ▸ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have h_hy_dx_lt : ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖ ≤
          (4 / TauCeti.roundSphereVolume 1 +
            max (16 * C_ell * max M_hy_far C_refl) K_2_collar_u) * r⁻¹ := by
        rcases le_or_gt (r / 4) (Metric.boundaryDist Ω x) with hr4_le_dx | hdx_lt_r4
        · have h1 := h_hy_grad_of_dx_ge (by norm_num : (0 : ℝ) < 1 / 4)
            hx hy hxy (by simpa [div_eq_mul_inv, mul_comm] using hr4_le_dx)
          have h2 : (4 / (1 / 4 : ℝ)) * C_ell * max M_hy_far C_refl ≤
              max (16 * C_ell * max M_hy_far C_refl) K_2_collar_u :=
            (le_of_eq (by norm_num)).trans (le_max_left _ _)
          rw [show 1 / ((1 / 4 : ℝ) * TauCeti.roundSphereVolume 1) =
            4 / TauCeti.roundSphereVolume 1 by ring] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (add_le_add_right h2 _) (inv_nonneg.mpr hr_pos.le))
        · -- `Metric.boundaryDist Ω x < r / 4`: collar barrier on `u(z) = h^y(z) - h^y(x₀)`.
          have hdist_eq : Metric.boundaryDist Ω x = Metric.infDist x (frontier Ω) :=
            Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hx
          obtain ⟨x₀, hx₀_fr, hx₀_dist⟩ :=
            isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty x
          have hxx₀ : ‖x - x₀‖ = Metric.boundaryDist Ω x := by
            rw [← dist_eq_norm, ← hx₀_dist, hdist_eq]
          have hyx₀_ge : (3 / 4 : ℝ) * r ≤ ‖y - x₀‖ := by
            have htri := norm_sub_le_norm_sub_add_norm_sub y x₀ x
            rw [norm_sub_rev y x, norm_sub_rev x₀ x] at htri; linarith
          obtain ⟨u, hu_eq_fn⟩ : ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
              u = fun z ↦ boundaryGreenCorrector 2 Ω y z - boundaryGreenCorrector 2 Ω y x₀ :=
            ⟨_, rfl⟩
          have hu_fderiv : fderiv ℝ u x = fderiv ℝ (boundaryGreenCorrector 2 Ω y) x := by
            rw [hu_eq_fn, fderiv_fun_sub
              ((harmonicOnNhd_boundaryGreenCorrector hΩ hy x hx).1.differentiableAt (by norm_num))
              (differentiableAt_const _), fderiv_const_apply, sub_zero]
          set r' : ℝ := min (c_exp * r) (min 1 r_W) with hr'_eq
          have hr'_pos : 0 < r' := lt_min (by positivity) (lt_min zero_lt_one hrW_pos)
          have hr'_le1 : r' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
          have hr'_le_rW : r' ≤ r_W := (min_le_right _ _).trans (min_le_right _ _)
          have hr'_le_r8 : r' ≤ r / 8 := (min_le_left _ _).trans
            ((mul_le_mul_of_nonneg_right hcexp_le_eighth hr_pos.le).trans (le_of_eq (by ring)))
          have hr'_le_exp : r' ≤ Real.exp (-2 * Real.pi * C_refl) * r / 16 :=
            (min_le_left _ _).trans
              ((mul_le_mul_of_nonneg_right hcexp_le_exp hr_pos.le).trans (le_of_eq (by ring)))
          have h_inv_r'_cexp :
              1 / r' ≤ (1 / c_exp) * max 1 (max 1 (1 / r_W) * Metric.diam Ω) / r := by
            have hle_diam : r ≤ Metric.diam Ω :=
              norm_sub_le_diam_two hΩ.isBounded (subset_closure hx) (subset_closure hy)
            have h_one : (1 : ℝ) ≤ 1 / c_exp :=
              (one_le_div hcexp_pos).mpr (hcexp_le_eighth.trans (by norm_num))
            rcases le_total (c_exp * r) (min 1 r_W) with hle1 | hge1
            · rw [hr'_eq, min_eq_left hle1, one_div_mul_eq_div, div_div]
              exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
            · rw [hr'_eq, min_eq_right hge1, le_div_iff₀ hr_pos]
              have h_inv_m : 1 / min 1 r_W ≤ max 1 (1 / r_W) := by
                rcases le_total 1 r_W with h1 | h1
                · rw [min_eq_left h1, div_one]; exact le_max_left _ _
                · rw [min_eq_right h1]; exact le_max_right _ _
              have h_rhs_nn : 0 ≤ max 1 (1 / r_W) * Metric.diam Ω :=
                mul_nonneg (le_trans zero_le_one (le_max_left _ _)) Metric.diam_nonneg
              exact (mul_le_mul h_inv_m hle_diam hr_pos.le
                (le_trans zero_le_one (le_max_left _ _))).trans
                ((one_mul _).symm.trans_le
                  (mul_le_mul h_one (le_max_right 1 _) h_rhs_nn (by positivity)))
          obtain ⟨R_r', Φ_r', hRr'_pos, hcR_le_Rr', hRr'_le_δbar, hRr'_le_r'4,
            hΦ_cd, hΦ_fr, hΦ_lap, hΦ_top, hΦ_sph, hΦ_eval⟩ := h_barrier hr'_pos hr'_le1
          -- Global oscillation bound on `closure Ω ∩ closedBall y₀ (r' / 2)`.
          have h_osc_bd : ∀ {y₀ w : EuclideanSpace ℝ (Fin 2)}, y₀ ∈ frontier Ω →
              (1 / 2 : ℝ) * r ≤ ‖y - y₀‖ → w ∈ closure Ω → ‖w - y₀‖ ≤ r' / 2 →
              |boundaryGreenCorrector 2 Ω y w - boundaryGreenCorrector 2 Ω y y₀| ≤ M_u := by
            intro y₀ w hy₀_fr hyy₀_ge hw_cl hwy₀
            rcases le_or_gt (δ_refl / 2) (Metric.boundaryDist Ω y) with hdy_far | hdy_near
            · have h_cl_bd : ∀ z ∈ closure Ω, |boundaryGreenCorrector 2 Ω y z| ≤ M_hy_far := by
                intro z hz; by_cases hzΩ : z ∈ Ω
                · exact h_hy_far_bd hy hzΩ hdy_far
                · exact h_hy_fr_bd hy (hΩ.isOpen.frontier_eq ▸ ⟨hz, hzΩ⟩) hdy_far
              have h3 : 2 * M_hy_far ≤ M_u := hMu_def ▸ (le_max_left _ _).trans (le_max_right _ _)
              exact (abs_sub _ _).trans ((add_le_add (h_cl_bd w hw_cl)
                (h_cl_bd y₀ hy₀_fr.1)).trans (by linarith only [h3]))
            · obtain ⟨y_star, hystar_not_cl, h_wmp_y, h_refl_ub, _⟩ := h_refl
                (Metric.mem_boundaryStrip_iff.mpr ⟨hy, by linarith only [hdy_near, hδrefl_pos]⟩)
              obtain ⟨z₀, hz₀Ω, hz₀_ball⟩ :=
                Metric.mem_closure_iff.mp hy₀_fr.1 (r' / 2) (half_pos hr'_pos)
              rw [dist_comm] at hz₀_ball
              have hz₀y₀ : ‖z₀ - y₀‖ < r' / 2 := by rwa [← dist_eq_norm]
              have hz₀y_ge : (3 / 8 : ℝ) * r ≤ ‖z₀ - y‖ := by
                have htri := norm_sub_le_norm_sub_add_norm_sub y z₀ y₀
                rw [norm_sub_rev y z₀] at htri
                have h_r'2 : r' / 2 ≤ (1 / 8 : ℝ) * r := by linarith only [hr'_le_r8, hr_pos]
                have h1 : (1 / 2 : ℝ) * r ≤ ‖z₀ - y‖ + (1 / 8 : ℝ) * r :=
                  hyy₀_ge.trans (htri.trans (add_le_add_right (hz₀y₀.le.trans h_r'2) _))
                linarith only [h1, show (1 / 2 : ℝ) * r - (1 / 8 : ℝ) * r = (3 / 8 : ℝ) * r by ring]
              have hz₀y_ne : z₀ ≠ y := fun h ↦ by
                subst h; rw [sub_self, norm_zero] at hz₀y_ge; linarith only [hz₀y_ge, hr_pos]
              have hz₀ystar_ne : z₀ - y_star ≠ 0 :=
                sub_ne_zero.mpr fun h ↦ hystar_not_cl (h ▸ subset_closure hz₀Ω)
              have hz₀ystar_pos : 0 < ‖z₀ - y_star‖ := norm_pos_iff.mpr hz₀ystar_ne
              have h_cond : ‖y - z₀‖ ≤ 2 * ‖y - y_star‖ + 2 * ‖z₀ - y‖ := by
                rw [norm_sub_rev y z₀]
                linarith only [norm_nonneg (y - y_star), norm_nonneg (z₀ - y)]
              have h_g_ub := h_refl_ub hz₀Ω hz₀y_ne h_cond
              have h_g_nn : 0 ≤ boundaryGreenKernel 2 Ω y z₀ := boundaryGreenKernel_nonneg hΩ y z₀
              have h_log_ge : -2 * Real.pi * C_refl ≤ Real.log (‖z₀ - y_star‖ / ‖z₀ - y‖) := by
                have hpi : 0 < 2 * Real.pi := by positivity
                have h1 : 0 ≤ 1 / (2 * Real.pi) * Real.log (‖z₀ - y_star‖ / ‖z₀ - y‖) + C_refl :=
                  h_g_nn.trans h_g_ub
                rw [one_div, inv_mul_eq_div] at h1
                have h2 : -C_refl ≤ Real.log (‖z₀ - y_star‖ / ‖z₀ - y‖) / (2 * Real.pi) := by
                  linarith only [h1]
                rw [le_div_iff₀' hpi] at h2; linarith only [h2]
              have hz₀ystar_ge : Real.exp (-2 * Real.pi * C_refl) * ((3 / 8 : ℝ) * r) ≤
                  ‖z₀ - y_star‖ := by
                have h1 : Real.exp (-2 * Real.pi * C_refl) ≤ ‖z₀ - y_star‖ / ‖z₀ - y‖ :=
                  (Real.exp_le_exp.mpr h_log_ge).trans_eq
                    (Real.exp_log (div_pos hz₀ystar_pos (by linarith only [hz₀y_ge, hr_pos])))
                rw [le_div_iff₀ (by linarith only [hz₀y_ge, hr_pos])] at h1
                exact (mul_le_mul_of_nonneg_left hz₀y_ge (Real.exp_pos _).le).trans h1
              have h_r'2_exp : r' / 2 ≤ Real.exp (-2 * Real.pi * C_refl) * (r / 8) := by
                calc r' / 2 ≤ (Real.exp (-2 * Real.pi * C_refl) * r / 16) / 2 :=
                      div_le_div_of_nonneg_right hr'_le_exp (by norm_num)
                  _ = Real.exp (-2 * Real.pi * C_refl) * (r / 32) := by ring
                  _ ≤ Real.exp (-2 * Real.pi * C_refl) * (r / 8) :=
                      mul_le_mul_of_nonneg_left (by linarith only [hr_pos]) (Real.exp_pos _).le
              have hy₀ystar_ge : Real.exp (-2 * Real.pi * C_refl) * (r / 4) ≤ ‖y₀ - y_star‖ := by
                have htri := norm_sub_le_norm_sub_add_norm_sub z₀ y₀ y_star
                have h1 : Real.exp (-2 * Real.pi * C_refl) * ((3 / 8 : ℝ) * r) ≤
                    Real.exp (-2 * Real.pi * C_refl) * (r / 8) + ‖y₀ - y_star‖ :=
                  hz₀ystar_ge.trans (htri.trans (add_le_add_left (hz₀y₀.le.trans h_r'2_exp) _))
                linarith only [h1, show Real.exp (-2 * Real.pi * C_refl) * ((3 / 8 : ℝ) * r) -
                    Real.exp (-2 * Real.pi * C_refl) * (r / 8) =
                    Real.exp (-2 * Real.pi * C_refl) * (r / 4) by ring]
              have hy₀ystar_pos : 0 < ‖y₀ - y_star‖ := lt_of_lt_of_le (by positivity) hy₀ystar_ge
              have hwy₀_le_quarter : ‖w - y₀‖ ≤ (1 / 4 : ℝ) * ‖y₀ - y_star‖ := by
                have h0 := div_le_div_of_nonneg_right hr'_le_exp (by norm_num : (0 : ℝ) ≤ 2)
                have h1 : r' / 2 ≤ (1 / 4 : ℝ) * (Real.exp (-2 * Real.pi * C_refl) * (r / 4)) := by
                  linarith only [h0,
                    show (0 : ℝ) ≤ Real.exp (-2 * Real.pi * C_refl) * (r / 4) by positivity,
                    show (Real.exp (-2 * Real.pi * C_refl) * r / 16) / 2 =
                      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (Real.exp (-2 * Real.pi * C_refl) * (r / 4))) by
                        ring]
                exact hwy₀.trans (h1.trans (mul_le_mul_of_nonneg_left hy₀ystar_ge (by norm_num)))
              have hwystar_lo : (3 / 4 : ℝ) * ‖y₀ - y_star‖ ≤ ‖w - y_star‖ := by
                have htri := norm_sub_le_norm_sub_add_norm_sub y₀ w y_star
                rw [norm_sub_rev y₀ w] at htri; linarith only [htri, hwy₀_le_quarter]
              have hwystar_hi : ‖w - y_star‖ ≤ (5 / 4 : ℝ) * ‖y₀ - y_star‖ := by
                have htri := norm_sub_le_norm_sub_add_norm_sub w y₀ y_star
                linarith only [htri, hwy₀_le_quarter]
              have hwystar_pos : 0 < ‖w - y_star‖ := by linarith only [hwystar_lo, hy₀ystar_pos]
              have h_fund_diff : |fundamentalSolution 2 (w - y_star) -
                  fundamentalSolution 2 (y₀ - y_star)| ≤ 1 := by
                rw [fundamentalSolution_two, fundamentalSolution_two]
                have h_eq : -(1 / (2 * Real.pi)) * Real.log ‖w - y_star‖ -
                    -(1 / (2 * Real.pi)) * Real.log ‖y₀ - y_star‖ =
                    -(1 / (2 * Real.pi)) * Real.log (‖w - y_star‖ / ‖y₀ - y_star‖) := by
                  rw [Real.log_div hwystar_pos.ne' hy₀ystar_pos.ne']; ring
                rw [h_eq, abs_mul, abs_neg,
                  abs_of_nonneg (show 0 ≤ 1 / (2 * Real.pi) by positivity)]
                have h_ratio_lo : (1 / 2 : ℝ) ≤ ‖w - y_star‖ / ‖y₀ - y_star‖ := by
                  rw [div_le_div_iff₀ (by norm_num) hy₀ystar_pos]
                  linarith only [hwystar_lo, hy₀ystar_pos]
                have h_ratio_hi : ‖w - y_star‖ / ‖y₀ - y_star‖ ≤ 2 := by
                  rw [div_le_iff₀ hy₀ystar_pos]; linarith only [hwystar_hi, hy₀ystar_pos]
                have hlog_abs : |Real.log (‖w - y_star‖ / ‖y₀ - y_star‖)| ≤ Real.log 2 :=
                  abs_le.mpr ⟨by
                    rw [← Real.log_inv]
                    exact Real.log_le_log (by norm_num) (by linarith only [h_ratio_lo]),
                    Real.log_le_log (by positivity) h_ratio_hi⟩
                have hlog2_le : Real.log 2 ≤ 1 :=
                  (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)).trans (by norm_num)
                calc 1 / (2 * Real.pi) * |Real.log (‖w - y_star‖ / ‖y₀ - y_star‖)|
                    ≤ 1 * 1 := mul_le_mul (by
                          have := Real.two_le_pi; rw [div_le_one (by positivity)]
                          linarith only [this])
                        (hlog_abs.trans hlog2_le) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              have h1 := h_wmp_y hw_cl
              have h2 := h_wmp_y hy₀_fr.1
              have h3 : 4 * C_refl + 3 ≤ M_u :=
                hMu_def ▸ (le_max_right _ _).trans (le_max_right _ _)
              have h_abs1 := abs_add_le
                ((boundaryGreenCorrector 2 Ω y w - fundamentalSolution 2 (w - y_star)) -
                  (boundaryGreenCorrector 2 Ω y y₀ - fundamentalSolution 2 (y₀ - y_star)))
                (fundamentalSolution 2 (w - y_star) - fundamentalSolution 2 (y₀ - y_star))
              have h_abs2 := abs_sub
                (boundaryGreenCorrector 2 Ω y w - fundamentalSolution 2 (w - y_star))
                (boundaryGreenCorrector 2 Ω y y₀ - fundamentalSolution 2 (y₀ - y_star))
              rw [show boundaryGreenCorrector 2 Ω y w - boundaryGreenCorrector 2 Ω y y₀ =
                (boundaryGreenCorrector 2 Ω y w - fundamentalSolution 2 (w - y_star)) -
                  (boundaryGreenCorrector 2 Ω y y₀ - fundamentalSolution 2 (y₀ - y_star)) +
                  (fundamentalSolution 2 (w - y_star) -
                    fundamentalSolution 2 (y₀ - y_star)) by ring]
              linarith only [h_abs1, h_abs2, h1, h2, h_fund_diff, h3, hCrefl_pos]
          -- Apply collar comparison to `u(z) = h^y(z) - h^y(x₀)` on `Metric.ball x (2 * s)`.
          obtain ⟨C_u_ball, hCuball_def⟩ : ∃ v, v = max (6 * A_u * c_hi + 72)
              (max (24 * M_u) (max (M_u / c_R * 6 + 48) (12 * M_u / c_exp))) := ⟨_, rfl⟩
          have hu_collar_bd : ∀ z ∈ Metric.ball x (2 * s), |u z| ≤ C_u_ball * (s / r') := by
            rw [hu_eq_fn]
            exact planar_collar_oscillation_bound hΩ hW_open hcR_pos hmin_clo_pos
              hchi_pos.le hCrefl_pos hcexp_pos hcexp_le_eighth hMu_pos hMu_def hAu_nn hAu_def
              hCuball_def hball_W h_refl h_hy_fr_bd h_hy_far_bd hy hx₀_fr
              hr_eq hr_pos hs_eq hs_pos hdx_lt_r hdx_lt_r4 hxx₀ hyx₀_ge
              hr'_pos hr'_le_rW hr'_le_r8 hr'_le_exp hcR_le_Rr' hRr'_le_δbar
              hΦ_cd hΦ_fr hΦ_lap hΦ_top hΦ_sph hΦ_eval h_osc_bd
          have h_harm_u : HarmonicOnNhd u (Metric.ball x (2 * s)) := by
            rw [hu_eq_fn]; intro z hz
            have hz_dist : dist z x < 2 * s := Metric.mem_ball.mp hz
            have hs_eq_dx : s = Metric.boundaryDist Ω x / 4 :=
              min_eq_left (div_le_div_of_nonneg_right hdx_lt_r.le (by norm_num))
            have hzΩ : z ∈ Ω := mem_of_dist_lt_boundaryDist_two x
              (by rw [hs_eq_dx] at hz_dist; linarith only [hz_dist, hdx_pos])
            have h1 := harmonicOnNhd_boundaryGreenCorrector hΩ hy z hzΩ
            refine ⟨h1.1.sub contDiffAt_const, ?_⟩
            filter_upwards [h1.2, hΩ.isOpen.mem_nhds hzΩ] with w hw hwΩ
            rw [show (fun q ↦ boundaryGreenCorrector 2 Ω y q - boundaryGreenCorrector 2 Ω y x₀) =
                  boundaryGreenCorrector 2 Ω y + fun _ ↦ -boundaryGreenCorrector 2 Ω y x₀ from
                funext fun _ ↦ sub_eq_add_neg _ _,
              (harmonicOnNhd_boundaryGreenCorrector hΩ hy w hwΩ).1.laplacian_add
                (contDiffAt_const (c := -boundaryGreenCorrector 2 Ω y x₀)),
              laplacian_const, Pi.zero_apply, add_zero]
            exact hw
          have hg_u := norm_fderiv_harmonicOnNhd_le_of_norm_le h_harm_u hs_pos hu_collar_bd
          have hCu_nn : 0 ≤ C_u_ball := hCuball_def ▸ le_trans (by positivity) (le_max_left _ _)
          have h_alg_s : 2 ^ 2 * 2 * (C_u_ball * (s / r')) / s =
              C_ell * C_u_ball * (1 / r') := by
            rw [show (2 : ℝ) ^ 2 * 2 = C_ell from rfl, mul_assoc C_ell,
              mul_div_assoc, mul_div_assoc]
            congr 1; rw [div_div, mul_comm r' s, ← div_div, div_self hs_pos.ne']
          calc ‖fderiv ℝ (boundaryGreenCorrector 2 Ω y) x‖
              = ‖fderiv ℝ u x‖ := congrArg norm hu_fderiv.symm
            _ ≤ 2 ^ 2 * 2 * (C_u_ball * (s / r')) / s := hg_u
            _ = C_ell * C_u_ball * (1 / r') := h_alg_s
            _ ≤ C_ell * C_u_ball * ((1 / c_exp) * max 1 (max 1 (1 / r_W) * Metric.diam Ω) / r) :=
                mul_le_mul_of_nonneg_left h_inv_r'_cexp (mul_nonneg hCell_pos.le hCu_nn)
            _ = K_2_collar_u * r⁻¹ := by
                rw [← div_eq_mul_inv, mul_div_assoc',
                  show C_ell * C_u_ball * ((1 / c_exp) * max 1 (max 1 (1 / r_W) * Metric.diam Ω)) =
                    C_ell * C_u_ball * (1 / c_exp) *
                      max 1 (max 1 (1 / r_W) * Metric.diam Ω) by ring,
                  hK2collar_def, hCuball_def]
            _ ≤ (4 / TauCeti.roundSphereVolume 1 +
                  max (16 * C_ell * max M_hy_far C_refl) K_2_collar_u) * r⁻¹ :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
                  (div_nonneg (by norm_num) (TauCeti.roundSphereVolume_pos 1).le)
                  (le_max_right _ _)) (inv_nonneg.mpr hr_pos.le)
      have hKnear_pos : 0 < K_2_near := by
        have hS := TauCeti.roundSphereVolume_pos 1
        have h_pos1 : 0 < 5 / TauCeti.roundSphereVolume 1 + 16 * C_ell * max M_hy_far C_refl := by
          positivity
        rw [hK2near_def]; exact mul_pos (by norm_num) (h_pos1.trans_le (le_max_left _ _))
      have h_grad_r : ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤
          (K_2_near / 4) * r⁻¹ := by
        have h1 : 4 * ((1 / TauCeti.roundSphereVolume 1) + (4 / TauCeti.roundSphereVolume 1 +
            max (16 * C_ell * max M_hy_far C_refl) K_2_collar_u)) = K_2_near := by
          rw [hK2near_def, ← add_assoc, add_max,
            show 1 / TauCeti.roundSphereVolume 1 + 4 / TauCeti.roundSphereVolume 1 =
              5 / TauCeti.roundSphereVolume 1 by ring]
        have h2 : (K_2_near / 4) * r⁻¹ = ((1 / TauCeti.roundSphereVolume 1) +
            (4 / TauCeti.roundSphereVolume 1 +
              max (16 * C_ell * max M_hy_far C_refl) K_2_collar_u)) * r⁻¹ := by
          rw [← h1, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
        rw [h2, add_mul]
        exact h_split_norm.trans
          (add_le_add_right h_hy_dx_lt (1 / TauCeti.roundSphereVolume 1 * r⁻¹))
      have hK4 : K_2_near / 4 ≤ K_2_near := by
        rw [div_le_iff₀ (by norm_num)]; linarith only [hKnear_pos]
      have h_bd_r1 : ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤ C₁ * r⁻¹ :=
        h_grad_r.trans ((mul_le_mul_of_nonneg_right hK4 (inv_nonneg.mpr hr_pos.le)).trans
          (mul_le_mul_of_nonneg_right hKnear_le_C1 (inv_nonneg.mpr hr_pos.le)))
      have h_bd_r2 : ‖fderiv ℝ (fun z ↦ boundaryGreenKernel 2 Ω z y) x‖ ≤
          C₁ * (Metric.boundaryDist Ω y / r ^ 2) := by
        have h2 : (K_2_near / 4) * r⁻¹ ≤ K_2_near * (Metric.boundaryDist Ω y / r ^ 2) :=
          (mul_le_mul_of_nonneg_left h_inv_le_r2
            (div_nonneg hKnear_pos.le (by norm_num))).trans_eq (by ring)
        exact h_grad_r.trans (h2.trans
          (mul_le_mul_of_nonneg_right hKnear_le_C1 (div_nonneg hdy_nn (sq_nonneg r))))
      rw [mul_min_of_nonneg _ _ hC₁_pos.le]; exact le_min h_bd_r1 h_bd_r2
end TauCeti.PDE
