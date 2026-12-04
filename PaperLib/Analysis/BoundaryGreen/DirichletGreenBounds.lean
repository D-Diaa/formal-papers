module

public import PaperLib.Analysis.BoundaryGreen.DirichletGreenComparison

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Collar Superharmonic Barriers, Planar Reflection, and Boundary Estimates

This module constructs the `C²` collar superharmonic barriers, local collar barrier comparison
estimates, 1D affine boundary decay bound, and 2D boundary-reflection Green kernel upper bound on
bounded `C²` domains `Ω ⊆ ℝ^N` (`1 ≤ N`):

1. `TauCeti.PDE.exists_boundaryGreenKernel_le_fundamentalSolution_add` and
   `TauCeti.PDE.exists_boundaryGreenKernel_interior_bounds`: global interior fundamental-solution
   upper bounds for `G_Ω(x, y)`.
2. `TauCeti.PDE.boundaryGreenKernel_one_le_boundaryDist`: linear boundary decay
   `G_Ω(x, y) ≤ dist(y, ∂Ω)` in dimension `N = 1`.
3. `TauCeti.PDE.IsC2Domain.exists_superharmonic_collar_barrier` and
   `TauCeti.PDE.IsC2Domain.exists_collar_barrier_bound`: scale-adapted quadratic-plus-collar
   superharmonic barriers and local boundary-strip comparison bounds.
4. `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_two_reflection_bound`: planar boundary
   reflection upper bound for `N = 2` near `∂Ω`.

## Main declarations

* `TauCeti.PDE.exists_boundaryGreenKernel_le_fundamentalSolution_add`
* `TauCeti.PDE.exists_boundaryGreenKernel_interior_bounds`
* `TauCeti.PDE.boundaryGreenKernel_one_le_boundaryDist`
* `TauCeti.PDE.IsC2Domain.exists_superharmonic_collar_barrier`
* `TauCeti.PDE.IsC2Domain.exists_collar_barrier_bound`
* `TauCeti.PDE.IsC2Domain.exists_boundaryGreenKernel_two_reflection_bound`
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

/-- Global interior upper bound `boundaryGreenKernel N Ω x y ≤ fundamentalSolution N (x - y) + M_h`
on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`). -/
theorem exists_boundaryGreenKernel_le_fundamentalSolution_add {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ M_h : ℝ, 0 < M_h ∧
      ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤ fundamentalSolution N (x - y) + M_h := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  set D : ℝ := Metric.diam Ω + 2 with hD_eq
  have hD_ge_two : 2 ≤ D := by rw [hD_eq]; exact le_add_of_nonneg_left Metric.diam_nonneg
  have hD_gt_one : 1 < D := lt_of_lt_of_le one_lt_two hD_ge_two
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt_one
  let M_h : ℝ :=
    if N = 1 then (1 / 2 : ℝ) * D + 1
    else if N = 2 then (1 / (2 * Real.pi)) * Real.log D + 1
    else 1
  have hMh_pos : 0 < M_h := by
    dsimp [M_h]
    split_ifs
    · positivity
    · have : 0 < Real.log D := Real.log_pos hD_gt_one
      positivity
    · positivity
  refine ⟨M_h, hMh_pos, fun {x y} hx hy hxy ↦ ?_⟩
  have h_fr_lower : ∀ z ∈ frontier Ω, -M_h ≤ boundaryGreenCorrector N Ω x z := by
    intro z hz
    rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hz]
    have hxz_le : ‖x - z‖ ≤ D :=
      (norm_sub_le_diam_of_mem_closure hΩ.isBounded (subset_closure hx) hz.1).trans
        (by rw [hD_eq]; linarith)
    rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with hN1 | hN2 | hN3
    · subst hN1
      rw [fundamentalSolution_one]
      have hM : M_h = (1 / 2 : ℝ) * D + 1 := by simp [M_h]
      linarith
    · subst hN2
      rw [fundamentalSolution_two]
      have hM : M_h = (1 / (2 * Real.pi)) * Real.log D + 1 := by simp [M_h]
      have hlog_le : Real.log ‖x - z‖ ≤ Real.log D := by
        rcases eq_or_ne (x - z) 0 with h0 | hne
        · rw [h0, norm_zero, Real.log_zero]
          exact (Real.log_pos hD_gt_one).le
        · exact Real.log_le_log (norm_pos_iff.mpr hne) hxz_le
      have hpi : 0 < 1 / (2 * Real.pi) := by positivity
      nlinarith
    · rw [fundamentalSolution_of_three_le hN3]
      have hM : M_h = 1 := by
        dsimp [M_h]
        simp [show N ≠ 1 by omega, show N ≠ 2 by omega]
      have hnn : 0 ≤ TauCeti.newtonianKernel N (x - z) := by
        rw [TauCeti.newtonianKernel_def]
        have hN_gt : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
        have hvol : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
          ENNReal.toReal_nonneg
        positivity
      linarith
  have h_min : -M_h ≤ boundaryGreenCorrector N Ω x y := by
    have h_max := TauCeti.le_of_laplacian_nonneg_le_frontier hΩ.isCompact_closure
      (continuousOn_boundaryGreenCorrector hΩ hx).neg
      (fun z hz ↦ by
        rw [hΩ.interior_closure_eq] at hz
        exact ((harmonicOnNhd_boundaryGreenCorrector hΩ hx z hz).1).neg)
      (fun z hz ↦ by
        rw [hΩ.interior_closure_eq] at hz
        have hlap := (harmonicOnNhd_boundaryGreenCorrector hΩ hx z hz).2.self_of_nhds
        have h_fn : (-boundaryGreenCorrector N Ω x) =
            (-1 : ℝ) • boundaryGreenCorrector N Ω x := by
          funext w; simp
        rw [h_fn, laplacian_smul (-1 : ℝ) (harmonicOnNhd_boundaryGreenCorrector hΩ hx z hz).1]
        simp [hlap])
      (fun z hz ↦ by
        rw [hΩ.frontier_closure_eq] at hz
        dsimp only [Pi.neg_apply]
        linarith [h_fr_lower z hz])
      (subset_closure hy)
    dsimp only [Pi.neg_apply] at h_max
    linarith
  rw [boundaryGreenKernel_eq_sub hx hy hxy]
  linarith

/-- Global interior upper bounds for `boundaryGreenKernel N Ω x y` in dimensions `N = 1`, `N = 2`,
and `3 ≤ N` on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`). -/
theorem exists_boundaryGreenKernel_interior_bounds {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ C_int : ℝ, 0 < C_int ∧
      (N = 1 → ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤ C_int) ∧
      (N = 2 → ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤ C_int * Real.log (2 + Metric.diam Ω / ‖x - y‖)) ∧
      (3 ≤ N → ∀ {x y : EuclideanSpace ℝ (Fin N)}, x ∈ Ω → y ∈ Ω → x ≠ y →
        boundaryGreenKernel N Ω x y ≤ C_int * ‖x - y‖ ^ (2 - (N : ℝ))) := by
  obtain ⟨M_h, hMh_pos, h_upper⟩ := exists_boundaryGreenKernel_le_fundamentalSolution_add hΩ
  set D : ℝ := Metric.diam Ω + 2 with hD_eq
  have hD_ge_two : 2 ≤ D := by rw [hD_eq]; exact le_add_of_nonneg_left Metric.diam_nonneg
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_two hD_ge_two
  let c_N : ℝ :=
    ((N : ℝ) * ((N : ℝ) - 2) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
  let C_2 : ℝ :=
    (1 / (2 * Real.pi)) * (1 + max (Real.log (1 / Metric.diam Ω)) 0 / Real.log 2) +
      M_h / Real.log 2 + 1
  let C_int : ℝ := max M_h (max C_2 (max c_N 0 + M_h * D ^ ((N : ℝ) - 2) + 1))
  have hC_pos : 0 < C_int := lt_of_lt_of_le hMh_pos (le_max_left _ _)
  refine ⟨C_int, hC_pos, ?_, ?_, ?_⟩
  · intro hN1 x y hx hy hxy
    subst hN1
    calc boundaryGreenKernel 1 Ω x y
        ≤ fundamentalSolution 1 (x - y) + M_h := h_upper hx hy hxy
      _ = -(1 / 2 : ℝ) * ‖x - y‖ + M_h := by rw [fundamentalSolution_one]
      _ ≤ M_h := by linarith [norm_nonneg (x - y)]
      _ ≤ C_int := le_max_left _ _
  · intro hN2 x y hx hy hxy
    subst hN2
    have hdiam : 0 < Metric.diam Ω := diam_pos_of_mem_ne hΩ.isBounded hx hy hxy
    have hle_d : ‖x - y‖ ≤ Metric.diam Ω :=
      norm_sub_le_diam_of_mem_closure hΩ.isBounded (subset_closure hx) (subset_closure hy)
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_ratio_ge_one : 1 ≤ Metric.diam Ω / ‖x - y‖ := (one_le_div hnorm_pos).mpr hle_d
    have h_log_ge : Real.log 2 ≤ Real.log (2 + Metric.diam Ω / ‖x - y‖) :=
      Real.log_le_log (by positivity) (by linarith)
    have h_log_pos : 0 < Real.log (2 + Metric.diam Ω / ‖x - y‖) := lt_of_lt_of_le hlog2_pos h_log_ge
    have h_inv_le : 1 / ‖x - y‖ ≤
        max (1 / Metric.diam Ω) 1 * (2 + Metric.diam Ω / ‖x - y‖) := by
      have h_eq : 1 / ‖x - y‖ = (1 / Metric.diam Ω) * (Metric.diam Ω / ‖x - y‖) := by
        field_simp [hdiam.ne', hnorm_pos.ne']
      rw [h_eq]
      exact mul_le_mul (le_max_left _ _) (by linarith) (div_nonneg hdiam.le hnorm_pos.le)
        (le_trans zero_le_one (le_max_right _ _))
    have h_log_inv : Real.log (1 / ‖x - y‖) ≤
        Real.log (max (1 / Metric.diam Ω) 1) + Real.log (2 + Metric.diam Ω / ‖x - y‖) := by
      calc Real.log (1 / ‖x - y‖)
          ≤ Real.log (max (1 / Metric.diam Ω) 1 * (2 + Metric.diam Ω / ‖x - y‖)) :=
            Real.log_le_log (one_div_pos.mpr hnorm_pos) h_inv_le
        _ = Real.log (max (1 / Metric.diam Ω) 1) + Real.log (2 + Metric.diam Ω / ‖x - y‖) :=
            Real.log_mul (by positivity) (by linarith)
    have h_log_max : Real.log (max (1 / Metric.diam Ω) 1) ≤
        max (Real.log (1 / Metric.diam Ω)) 0 := by
      rcases le_total (1 / Metric.diam Ω) 1 with hle | hge
      · rw [max_eq_right hle, Real.log_one]; exact le_max_right _ _
      · rw [max_eq_left hge]; exact le_max_left _ _
    have h_scale : ∀ {a : ℝ}, 0 ≤ a →
        a ≤ (a / Real.log 2) * Real.log (2 + Metric.diam Ω / ‖x - y‖) := by
      intro a ha
      calc a = (a / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (a / Real.log 2) * Real.log (2 + Metric.diam Ω / ‖x - y‖) :=
            mul_le_mul_of_nonneg_left h_log_ge (by positivity)
    have h_fund2 : fundamentalSolution 2 (x - y) ≤
        (1 / (2 * Real.pi)) * (1 + max (Real.log (1 / Metric.diam Ω)) 0 / Real.log 2) *
          Real.log (2 + Metric.diam Ω / ‖x - y‖) := by
      rw [fundamentalSolution_two]
      have h_log_eq : Real.log (1 / ‖x - y‖) = -Real.log ‖x - y‖ := by
        rw [one_div, Real.log_inv]
      have h_eq : -(1 / (2 * Real.pi)) * Real.log ‖x - y‖ =
          (1 / (2 * Real.pi)) * Real.log (1 / ‖x - y‖) := by rw [h_log_eq]; ring
      rw [h_eq]
      have h1 : Real.log (1 / ‖x - y‖) ≤
          (1 + max (Real.log (1 / Metric.diam Ω)) 0 / Real.log 2) *
            Real.log (2 + Metric.diam Ω / ‖x - y‖) := by
        have h2 := h_scale (le_max_right (Real.log (1 / Metric.diam Ω)) 0)
        linarith
      calc (1 / (2 * Real.pi)) * Real.log (1 / ‖x - y‖)
          ≤ (1 / (2 * Real.pi)) *
              ((1 + max (Real.log (1 / Metric.diam Ω)) 0 / Real.log 2) *
                Real.log (2 + Metric.diam Ω / ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / (2 * Real.pi)) * (1 + max (Real.log (1 / Metric.diam Ω)) 0 / Real.log 2) *
              Real.log (2 + Metric.diam Ω / ‖x - y‖) := by ring
    have h_mh_scaled := h_scale hMh_pos.le
    have hC2_le : C_2 ≤ C_int := (le_max_left _ _).trans (le_max_right _ _)
    calc boundaryGreenKernel 2 Ω x y
        ≤ fundamentalSolution 2 (x - y) + M_h := h_upper hx hy hxy
      _ ≤ C_2 * Real.log (2 + Metric.diam Ω / ‖x - y‖) := by dsimp [C_2]; linarith
      _ ≤ C_int * Real.log (2 + Metric.diam Ω / ‖x - y‖) :=
          mul_le_mul_of_nonneg_right hC2_le h_log_pos.le
  · intro hN3 x y hx hy hxy
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hle_D : ‖x - y‖ ≤ D :=
      (norm_sub_le_diam_of_mem_closure hΩ.isBounded (subset_closure hx) (subset_closure hy)).trans
        (by
          have hD_eq : D = Metric.diam Ω + 2 := rfl
          linarith)
    have hexp_nn : 0 ≤ (N : ℝ) - 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have h_rpow_id : ‖x - y‖ ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ)) = 1 := by
      rw [← Real.rpow_add hnorm_pos]
      norm_num
    have h_mh_rpow : M_h ≤ M_h * D ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ)) := by
      calc M_h = M_h * ‖x - y‖ ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ)) := by
            rw [mul_assoc, h_rpow_id, mul_one]
        _ ≤ M_h * D ^ ((N : ℝ) - 2) * ‖x - y‖ ^ (2 - (N : ℝ)) := by
            gcongr
    have h_fund3 : fundamentalSolution N (x - y) = c_N * ‖x - y‖ ^ (2 - (N : ℝ)) := by
      rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def]
    have hC3_le : max c_N 0 + M_h * D ^ ((N : ℝ) - 2) + 1 ≤ C_int :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hrpow_pos : 0 < ‖x - y‖ ^ (2 - (N : ℝ)) := Real.rpow_pos_of_pos hnorm_pos _
    calc boundaryGreenKernel N Ω x y
        ≤ fundamentalSolution N (x - y) + M_h := h_upper hx hy hxy
      _ ≤ (max c_N 0 + M_h * D ^ ((N : ℝ) - 2) + 1) * ‖x - y‖ ^ (2 - (N : ℝ)) := by
          rw [h_fund3]
          have hc_le : c_N ≤ max c_N 0 := le_max_left _ _
          nlinarith
      _ ≤ C_int * ‖x - y‖ ^ (2 - (N : ℝ)) := mul_le_mul_of_nonneg_right hC3_le hrpow_pos.le

/-- Linear boundary decay `boundaryGreenKernel 1 Ω x y ≤ Metric.boundaryDist Ω y` on any
bounded `C²` domain `Ω ⊆ ℝ^1`. -/
theorem boundaryGreenKernel_one_le_boundaryDist
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsC2Domain (le_refl 1) Ω)
    {x y : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    boundaryGreenKernel 1 Ω x y ≤ Metric.boundaryDist Ω y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := nontrivial_euclideanSpace (le_refl 1)
  have hdist_eq : Metric.boundaryDist Ω y = Metric.infDist y (frontier Ω) :=
    Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hy
  obtain ⟨y₀, hy₀_fr, hy₀_dist⟩ :=
    isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty y
  have hyy₀ : ‖y - y₀‖ = Metric.boundaryDist Ω y := by
    rw [← dist_eq_norm, ← hy₀_dist, hdist_eq]
  have hy₀_notΩ : y₀ ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hy₀_fr).2
  have hb_harm : HarmonicOnNhd (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w - y₀‖) Ω := by
    intro w hw
    have hne : w - y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hy₀_notΩ (h ▸ hw)
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - y₀‖) =
        fun z ↦ ‖z - y₀‖ ^ (1 : ℝ) := funext fun z ↦ (Real.rpow_one _).symm
    have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - y₀‖) w := by
      rw [hfun]
      exact ((contDiffAt_norm ℝ hne).comp w (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne
        (norm_ne_zero_iff.mpr hne)
    refine ⟨hcd, ?_⟩
    filter_upwards [hΩ.isOpen.mem_nhds hw] with z hz
    have hzne : z - y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hy₀_notΩ (h ▸ hz)
    have hshift : (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u - y₀‖) =
        fun u ↦ (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ (1 : ℝ)) (u + (-y₀)) := by
      ext u; simp [sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ (1 : ℝ)) (-y₀)) z,
      ← sub_eq_add_neg, TauCeti.laplacian_norm_rpow_of_ne 1 hzne, finrank_euclideanSpace_fin]
    norm_num
  let u₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun w ↦ -boundaryGreenCorrector 1 Ω x w - (1 / 2 : ℝ) * ‖w - y₀‖
  have hu₁_cont : ContinuousOn u₁ (closure Ω) :=
    (continuousOn_boundaryGreenCorrector hΩ hx).neg.sub
      (continuous_const.mul
        (continuous_norm.comp (continuous_id.sub continuous_const))).continuousOn
  have hu₁_fr : ∀ z ∈ frontier Ω, u₁ z ≤ (1 / 2 : ℝ) * ‖x - y₀‖ := by
    intro z hz
    dsimp only [u₁]
    rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hz, fundamentalSolution_one]
    have htri : ‖x - z‖ ≤ ‖x - y₀‖ + ‖z - y₀‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub x y₀ z
      rw [norm_sub_rev y₀ z] at h1
      exact h1
    linarith
  have hu₁_max : ∀ w ∈ closure Ω, u₁ w ≤ (1 / 2 : ℝ) * ‖x - y₀‖ := by
    intro w hw
    refine TauCeti.le_of_laplacian_nonneg_le_frontier hΩ.isCompact_closure hu₁_cont
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) hw
    · rw [hΩ.interior_closure_eq] at hz
      exact ((harmonicOnNhd_boundaryGreenCorrector hΩ hx z hz).1).neg.sub
        (contDiffAt_const.mul (hb_harm z hz).1)
    · rw [hΩ.interior_closure_eq] at hz
      have hcd_h := (harmonicOnNhd_boundaryGreenCorrector hΩ hx z hz).1
      have hcd_b := (hb_harm z hz).1
      have h_eq : u₁ = (fun v ↦ (-1 : ℝ) • boundaryGreenCorrector 1 Ω x v) +
          (fun v ↦ (-(1 / 2 : ℝ)) • ‖v - y₀‖) := by
        ext v; simp [u₁]; ring
      have h_add_lap :
          Δ ((fun v ↦ (-1 : ℝ) • boundaryGreenCorrector 1 Ω x v) +
            (fun v ↦ (-(1 / 2 : ℝ)) • ‖v - y₀‖)) z =
            Δ (fun v ↦ (-1 : ℝ) • boundaryGreenCorrector 1 Ω x v) z +
              Δ (fun v ↦ (-(1 / 2 : ℝ)) • ‖v - y₀‖) z :=
        (hcd_h.const_smul (-1 : ℝ)).laplacian_add (hcd_b.const_smul (-(1 / 2 : ℝ)))
      have h_smul1 : Δ (fun v ↦ (-1 : ℝ) • boundaryGreenCorrector 1 Ω x v) z =
          (-1 : ℝ) * Δ (boundaryGreenCorrector 1 Ω x) z := laplacian_smul (-1 : ℝ) hcd_h
      have h_smul2 : Δ (fun v ↦ (-(1 / 2 : ℝ)) • ‖v - y₀‖) z =
          (-(1 / 2 : ℝ)) * Δ (fun v ↦ ‖v - y₀‖) z := laplacian_smul (-(1 / 2 : ℝ)) hcd_b
      rw [h_eq, h_add_lap, h_smul1, h_smul2,
        (harmonicOnNhd_boundaryGreenCorrector hΩ hx z hz).2.self_of_nhds,
        (hb_harm z hz).2.self_of_nhds]
      norm_num
    · rw [hΩ.frontier_closure_eq] at hz
      exact hu₁_fr z hz
  let ε : ℝ := (1 / 2 : ℝ) * min (Metric.boundaryDist Ω x) ‖x - y‖
  have hdx_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_dx : ε < Metric.boundaryDist Ω x := by
    dsimp [ε]; linarith [min_le_left (Metric.boundaryDist Ω x) ‖x - y‖]
  have hε_lt_xy : ε < ‖x - y‖ := by
    dsimp [ε]; linarith [min_le_right (Metric.boundaryDist Ω x) ‖x - y‖]
  let K : Set (EuclideanSpace ℝ (Fin 1)) := closure Ω \ Metric.ball x ε
  have hK_comp : IsCompact K := hΩ.isCompact_closure.diff Metric.isOpen_ball
  have hK_compl_x : K ⊆ closure Ω \ {x} := fun w hw ↦
    ⟨hw.1, fun h ↦ hw.2 (h ▸ Metric.mem_ball_self hε_pos)⟩
  have hg_eq : EqOn (boundaryGreenKernel 1 Ω x)
      (fun w ↦ fundamentalSolution 1 (x - w) - boundaryGreenCorrector 1 Ω x w) K := by
    intro w hw
    by_cases hwΩ : w ∈ Ω
    · exact boundaryGreenKernel_eq_sub hx hwΩ (Ne.symm (hK_compl_x hw).2)
    · have hw_fr : w ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hw.1, hwΩ⟩
      dsimp only
      rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hwΩ,
        boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hw_fr, sub_self]
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ boundaryGreenKernel 1 Ω x w - ‖w - y₀‖
  have hv_cont : ContinuousOn v K := by
    have hg_cont : ContinuousOn (boundaryGreenKernel 1 Ω x) K :=
      (((contDiffOn_fundamentalSolution_compl_zero (le_refl 1)).continuousOn.comp
        (continuous_const.sub continuous_id).continuousOn
        fun w hw ↦ sub_ne_zero.mpr (Ne.symm (hK_compl_x hw).2)).sub
        ((continuousOn_boundaryGreenCorrector hΩ hx).mono fun w hw ↦ hw.1)).congr hg_eq
    exact hg_cont.sub
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  have hy_mem_K : y ∈ K := by
    refine ⟨subset_closure hy, fun h ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h
    linarith
  have hv_le : v y ≤ 0 := by
    refine TauCeti.le_of_laplacian_nonneg_le_frontier hK_comp hv_cont
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ hy_mem_K
    · have hzK : z ∈ K := interior_subset hz
      have hzΩ : z ∈ Ω := by
        rw [← hΩ.interior_closure_eq]
        exact interior_mono (fun w (hw : w ∈ K) ↦ hw.1) hz
      exact ((harmonicOnNhd_boundaryGreenKernel hΩ hx z ⟨hzΩ, (hK_compl_x hzK).2⟩).1).sub
        (hb_harm z hzΩ).1
    · have hzK : z ∈ K := interior_subset hz
      have hzΩ : z ∈ Ω := by
        rw [← hΩ.interior_closure_eq]
        exact interior_mono (fun w (hw : w ∈ K) ↦ hw.1) hz
      have hcd_g := (harmonicOnNhd_boundaryGreenKernel hΩ hx z ⟨hzΩ, (hK_compl_x hzK).2⟩).1
      have hcd_b := (hb_harm z hzΩ).1
      have h_eq : v = boundaryGreenKernel 1 Ω x +
          (fun w ↦ (-1 : ℝ) • ‖w - y₀‖) := by
        ext w; simp [v]; ring
      have h_add_lap :
          Δ (boundaryGreenKernel 1 Ω x + (fun w ↦ (-1 : ℝ) • ‖w - y₀‖)) z =
            Δ (boundaryGreenKernel 1 Ω x) z + Δ (fun w ↦ (-1 : ℝ) • ‖w - y₀‖) z :=
        hcd_g.laplacian_add (hcd_b.const_smul (-1 : ℝ))
      have h_smul_lap : Δ (fun w ↦ (-1 : ℝ) • ‖w - y₀‖) z =
          (-1 : ℝ) * Δ (fun w ↦ ‖w - y₀‖) z := laplacian_smul (-1 : ℝ) hcd_b
      rw [h_eq, h_add_lap, h_smul_lap,
        (harmonicOnNhd_boundaryGreenKernel hΩ hx z ⟨hzΩ, (hK_compl_x hzK).2⟩).2.self_of_nhds,
        (hb_harm z hzΩ).2.self_of_nhds]
      norm_num
    · intro z hz
      have hzK : z ∈ K := hK_comp.isClosed.frontier_subset hz
      by_cases hzΩ : z ∈ Ω
      · have hz_not_open : z ∉ Ω \ Metric.closedBall x ε := by
          intro hmem
          have hsub : Ω \ Metric.closedBall x ε ⊆ interior K :=
            interior_maximal (fun w hw ↦ ⟨subset_closure hw.1, fun hb ↦
              hw.2 (Metric.ball_subset_closedBall hb)⟩)
              (hΩ.isOpen.sdiff Metric.isClosed_closedBall)
          exact hz.2 (hsub hmem)
        have hz_cb : z ∈ Metric.closedBall x ε := by
          by_contra hncb
          exact hz_not_open ⟨hzΩ, hncb⟩
        have hzx_eq : ‖z - x‖ = ε := by
          rw [← dist_eq_norm]
          exact le_antisymm (Metric.mem_closedBall.mp hz_cb)
            (le_of_not_gt fun hlt ↦ hzK.2 (Metric.mem_ball.mpr hlt))
        have hxz_eq : ‖x - z‖ = ε := by rw [norm_sub_rev, hzx_eq]
        have hu₁_z := hu₁_max z hzK.1
        dsimp only [u₁] at hu₁_z
        have htri_xy : ‖x - y₀‖ ≤ ‖x - z‖ + ‖z - y₀‖ := norm_sub_le_norm_sub_add_norm_sub x z y₀
        dsimp only [v]
        rw [boundaryGreenKernel_eq_sub hx hzΩ (Ne.symm (hK_compl_x hzK).2),
          fundamentalSolution_one, hxz_eq]
        linarith
      · have hz_fr : z ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hzK.1, hzΩ⟩
        dsimp only [v]
        rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hzΩ]
        linarith [norm_nonneg (z - y₀)]
  dsimp only [v] at hv_le
  linarith

/-- Scale-adapted `C²` quadratic-plus-collar superharmonic barrier `Φ_r` on a bounded `C²` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`). -/
theorem IsC2Domain.exists_superharmonic_collar_barrier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (δ_bar c_lo c_hi c_R r_W M_hess : ℝ) (W : Set (EuclideanSpace ℝ (Fin N)))
      (ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ),
      0 < δ_bar ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 < c_R ∧ c_R ≤ 1 ∧ 0 < r_W ∧ 0 ≤ M_hess ∧
      IsOpen W ∧ frontier Ω ⊆ W ∧
      (∀ x ∈ Metric.boundaryStrip Ω δ_bar, Metric.closedBall x r_W ⊆ W) ∧
      ContDiffOn ℝ 2 ρ_tilde W ∧
      (∀ z ∈ frontier Ω, ρ_tilde z = 0) ∧
      (∀ {x z : EuclideanSpace ℝ (Fin N)}, x ∈ Metric.boundaryStrip Ω δ_bar →
        ‖z - x‖ ≤ r_W →
        |ρ_tilde z - ρ_tilde x - fderiv ℝ ρ_tilde x (z - x)| ≤ M_hess * ‖z - x‖ ^ 2) ∧
      (∀ {x : EuclideanSpace ℝ (Fin N)}, x ∈ Metric.boundaryStrip Ω δ_bar →
        c_lo * Metric.boundaryDist Ω x ≤ ρ_tilde x ∧
        ρ_tilde x ≤ c_hi * Metric.boundaryDist Ω x ∧
        c_lo ≤ ‖∇ ρ_tilde x‖ ∧ ‖∇ ρ_tilde x‖ ≤ c_hi) ∧
      (∀ {r : ℝ}, 0 < r → r ≤ 1 →
        ∃ (R_r : ℝ) (Φ_r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ),
          0 < R_r ∧ c_R * r ≤ R_r ∧ R_r ≤ δ_bar ∧ R_r ≤ r / 4 ∧
          (∀ y₀ : EuclideanSpace ℝ (Fin N), ContDiffOn ℝ 2 (Φ_r y₀) W) ∧
          (∀ (y₀ z : EuclideanSpace ℝ (Fin N)), z ∈ frontier Ω → 0 ≤ Φ_r y₀ z) ∧
          (∀ (y₀ w : EuclideanSpace ℝ (Fin N)),
            w ∈ Metric.boundaryStrip Ω R_r → Δ (Φ_r y₀) w ≤ 0) ∧
          (∀ (y₀ w : EuclideanSpace ℝ (Fin N)),
            w ∈ Ω → Metric.boundaryDist Ω w = R_r → c_lo ≤ Φ_r y₀ w) ∧
          (∀ (y₀ w : EuclideanSpace ℝ (Fin N)),
            w ∈ closure (Metric.boundaryStrip Ω R_r) → ‖w - y₀‖ = r / 2 → 1 ≤ Φ_r y₀ w) ∧
          (∀ (y₀ y : EuclideanSpace ℝ (Fin N)),
            y ∈ Metric.boundaryStrip Ω R_r → ‖y - y₀‖ = Metric.boundaryDist Ω y →
            Φ_r y₀ y ≤ c_hi * (Metric.boundaryDist Ω y / r))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀_pos, hW_open, hfr_W, hcl_strip_W,
    hρ_cd, hρ_fr0, hc₁_pos, hc₁_le_c₂, hc₃_pos, hc₃_le_c₄, hM₀_nn, hρ_strip⟩ :=
    hΩ.exists_collarDefiningFunction
  let A_1 : ℝ := (M₀ + 8 * (N : ℝ) + 1) / (2 * c₃ ^ 2)
  have hA₁_pos : 0 < A_1 := by positivity
  let k_scale : ℝ := 4 * max (A_1 * c₂) 1
  have hk_ge_four : 4 ≤ k_scale := by
    dsimp [k_scale]; linarith [le_max_right (A_1 * c₂) 1]
  have hk_pos : 0 < k_scale := by linarith
  let δ_bar : ℝ := min (δ₀ / 2) (1 / k_scale)
  have hδbar_pos : 0 < δ_bar := lt_min (half_pos hδ₀_pos) (one_div_pos.mpr hk_pos)
  have hδbar_lt_δ₀ : δ_bar < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  let K_strip : Set (EuclideanSpace ℝ (Fin N)) := closure (Metric.boundaryStrip Ω δ_bar)
  have hK_comp : IsCompact K_strip :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (Metric.boundaryStrip_subset Ω δ_bar))
  have hK_sub_W : K_strip ⊆ W :=
    (closure_mono (Metric.boundaryStrip_mono_right Ω hδbar_lt_δ₀.le)).trans hcl_strip_W
  obtain ⟨r_thick, hr_thick_pos, hthick_W⟩ := hK_comp.exists_thickening_subset_open hW_open hK_sub_W
  let r_W : ℝ := r_thick / 2
  have hrW_pos : 0 < r_W := half_pos hr_thick_pos
  have hball_W : ∀ x ∈ Metric.boundaryStrip Ω δ_bar, Metric.closedBall x r_W ⊆ W := by
    intro x hx z hz
    apply hthick_W
    rw [Metric.mem_thickening_iff]
    refine ⟨x, subset_closure hx, ?_⟩
    exact (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_thick_pos)
  let K_hess : Set (EuclideanSpace ℝ (Fin N)) :=
    closure (Metric.thickening ((3 / 4 : ℝ) * r_thick) K_strip)
  have hKhess_comp : IsCompact K_hess :=
    (hK_comp.isBounded.thickening).isCompact_closure
  have hKhess_sub_W : K_hess ⊆ W := by
    intro w hw
    apply hthick_W
    obtain ⟨u, hu_th, hwu⟩ := Metric.mem_closure_iff.mp hw (r_thick / 8) (by positivity)
    obtain ⟨v, hvK, huv⟩ := Metric.mem_thickening_iff.mp hu_th
    rw [Metric.mem_thickening_iff]
    refine ⟨v, hvK, ?_⟩
    calc dist w v ≤ dist w u + dist u v := dist_triangle w u v
      _ < r_thick / 8 + (3 / 4 : ℝ) * r_thick := add_lt_add hwu huv
      _ < r_thick := by linarith
  have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ ρ_tilde)) W :=
    ((hρ_cd.fderiv_of_isOpen hW_open (by norm_num)).continuousOn_fderiv_of_isOpen hW_open le_rfl)
  obtain ⟨M_raw, hM_raw⟩ :=
    hKhess_comp.exists_bound_of_continuousOn (hD2_cont.mono hKhess_sub_W).norm
  let M_hess : ℝ := max M_raw 0
  have hMhess_nn : 0 ≤ M_hess := le_max_right _ _
  have hD2_le : ∀ w ∈ K_hess, ‖fderiv ℝ (fderiv ℝ ρ_tilde) w‖ ≤ M_hess := by
    intro w hw
    have h := hM_raw w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  let c_lo : ℝ := min ((3 / 4 : ℝ) * c₁ * δ_bar) (min c₁ c₃)
  let c_hi : ℝ := max (c₂ + 1) (max c₂ c₄)
  let c_R : ℝ := min (min δ_bar (1 / k_scale)) 1
  have hclo_pos : 0 < c_lo := by
    dsimp [c_lo]; positivity
  have hclo_le_chi : c_lo ≤ c_hi := by
    dsimp [c_lo, c_hi]
    have hc₁_le : c₁ ≤ c₂ + 1 := by linarith
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (hc₁_le.trans (le_max_left _ _)))
  have hcR_pos : 0 < c_R := by dsimp [c_R]; positivity
  have hcR_le1 : c_R ≤ 1 := min_le_right _ _
  refine ⟨δ_bar, c_lo, c_hi, c_R, r_W, M_hess, W, ρ_tilde,
    hδbar_pos, hclo_pos, hclo_le_chi, hcR_pos, hcR_le1, hrW_pos, hMhess_nn, hW_open, hfr_W, hball_W,
    hρ_cd, hρ_fr0, ?_, ?_, ?_⟩
  · intro x z hx hzx
    have hcb_Khess : Metric.closedBall x r_W ⊆ K_hess := by
      intro w hw
      apply subset_closure
      rw [Metric.mem_thickening_iff]
      refine ⟨x, subset_closure hx, ?_⟩
      calc dist w x ≤ r_W := Metric.mem_closedBall.mp hw
        _ < (3 / 4 : ℝ) * r_thick := by dsimp [r_W]; linarith
    have hcb_W : Metric.closedBall x r_W ⊆ W := hcb_Khess.trans hKhess_sub_W
    have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ ρ_tilde) W :=
      hρ_cd.fderiv_of_isOpen hW_open (by norm_num)
    have hD1_lip : ∀ w ∈ Metric.closedBall x r_W,
        ‖fderiv ℝ ρ_tilde w - fderiv ℝ ρ_tilde x‖ ≤ M_hess * ‖w - x‖ := by
      intro w hw
      have hdiff1 : ∀ u ∈ Metric.closedBall x r_W, DifferentiableAt ℝ (fderiv ℝ ρ_tilde) u :=
        fun u hu ↦ (hD1_cd.differentiableOn one_ne_zero u (hcb_W hu)).differentiableAt
          (hW_open.mem_nhds (hcb_W hu))
      have hbound1 : ∀ u ∈ Metric.closedBall x r_W, ‖fderiv ℝ (fderiv ℝ ρ_tilde) u‖ ≤ M_hess :=
        fun u hu ↦ hD2_le u (hcb_Khess hu)
      exact (convex_closedBall x r_W).norm_image_sub_le_of_norm_fderiv_le hdiff1 hbound1
        (Metric.mem_closedBall_self hrW_pos.le) hw
    let g_rem : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun w ↦ ρ_tilde w - fderiv ℝ ρ_tilde x (w - x)
    have hg_diff : ∀ w ∈ Metric.closedBall x r_W, DifferentiableAt ℝ g_rem w := by
      intro w hw
      exact ((hρ_cd.differentiableOn (by norm_num) w (hcb_W hw)).differentiableAt
        (hW_open.mem_nhds (hcb_W hw))).sub
        ((fderiv ℝ ρ_tilde x).differentiableAt.comp w
          (differentiableAt_id.sub (differentiableAt_const x)))
    have hg_fderiv : ∀ w ∈ Metric.closedBall x r_W,
        fderiv ℝ g_rem w = fderiv ℝ ρ_tilde w - fderiv ℝ ρ_tilde x := by
      intro w hw
      have h1 : DifferentiableAt ℝ ρ_tilde w :=
        (hρ_cd.differentiableOn (by norm_num) w (hcb_W hw)).differentiableAt
          (hW_open.mem_nhds (hcb_W hw))
      have h2 : HasFDerivAt (fun u ↦ fderiv ℝ ρ_tilde x (u - x)) (fderiv ℝ ρ_tilde x) w := by
        have hcomp := (fderiv ℝ ρ_tilde x).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub (hasFDerivAt_const x w))
        rw [sub_zero, ContinuousLinearMap.comp_id] at hcomp
        exact hcomp
      rw [show g_rem = fun u ↦ ρ_tilde u - fderiv ℝ ρ_tilde x (u - x) from rfl,
        fderiv_fun_sub h1 h2.differentiableAt, h2.fderiv]
    have hz_cb : z ∈ Metric.closedBall x r_W := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hzx
    have hseg_diff : ∀ w ∈ segment ℝ x z, DifferentiableAt ℝ g_rem w := fun w hw ↦
      hg_diff w ((convex_closedBall x r_W).segment_subset
        (Metric.mem_closedBall_self hrW_pos.le) hz_cb hw)
    have hseg_bound : ∀ w ∈ segment ℝ x z, ‖fderiv ℝ g_rem w‖ ≤ M_hess * ‖z - x‖ := by
      intro w hw
      have hw_cb := (convex_closedBall x r_W).segment_subset
        (Metric.mem_closedBall_self hrW_pos.le) hz_cb hw
      rw [hg_fderiv w hw_cb]
      have hwx_le : ‖w - x‖ ≤ ‖z - x‖ := by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hsub : (a • x + b • z) - x = b • (z - x) := by
          calc (a • x + b • z) - x = (a • x + b • z) - (a + b) • x := by rw [hab, one_smul]
            _ = b • (z - x) := by rw [add_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      calc ‖fderiv ℝ ρ_tilde w - fderiv ℝ ρ_tilde x‖
          ≤ M_hess * ‖w - x‖ := hD1_lip w hw_cb
        _ ≤ M_hess * ‖z - x‖ := mul_le_mul_of_nonneg_left hwx_le hMhess_nn
    have hmvt := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
      hseg_diff hseg_bound (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    have hgx : g_rem x = ρ_tilde x := by simp [g_rem]
    rw [hgx, Real.norm_eq_abs] at hmvt
    calc |ρ_tilde z - ρ_tilde x - fderiv ℝ ρ_tilde x (z - x)|
        = |ρ_tilde z - fderiv ℝ ρ_tilde x (z - x) - ρ_tilde x| := by ring_nf
      _ ≤ M_hess * ‖z - x‖ * ‖z - x‖ := hmvt
      _ = M_hess * ‖z - x‖ ^ 2 := by ring
  · intro x hx
    have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
      Metric.boundaryStrip_mono_right Ω hδbar_lt_δ₀.le hx
    obtain ⟨h1, h2, h3, h4, _⟩ := hρ_strip x hx₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc c_lo * Metric.boundaryDist Ω x
          ≤ c₁ * Metric.boundaryDist Ω x :=
            mul_le_mul_of_nonneg_right
              ((min_le_right _ _).trans (min_le_left _ _)) (Metric.boundaryDist_nonneg Ω x)
        _ ≤ ρ_tilde x := h1
    · calc ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x := h2
        _ ≤ c_hi * Metric.boundaryDist Ω x :=
            mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (Metric.boundaryDist_nonneg Ω x)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans h3
    · exact h4.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro r hr_pos hr_le1
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
    let R_r : ℝ := min δ_bar (r / k_scale)
    have hRr_pos : 0 < R_r := lt_min hδbar_pos (div_pos hr_pos hk_pos)
    have hRr_le_δbar : R_r ≤ δ_bar := min_le_left _ _
    have hRr_le_r4 : R_r ≤ r / 4 := by
      calc R_r ≤ r / k_scale := min_le_right _ _
        _ ≤ r / 4 := div_le_div_of_nonneg_left hr_pos.le (by norm_num) hk_ge_four
    let Φ_r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ := fun y₀ w ↦
      ((1 / r) * ρ_tilde w - (A_1 / r ^ 2) * (ρ_tilde w) ^ 2) + (4 / r ^ 2) * ‖w - y₀‖ ^ 2
    have hcR_le_Rr : c_R * r ≤ R_r := by
      have h_cR_le_δbar : c_R ≤ δ_bar := (min_le_left _ _).trans (min_le_left _ _)
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_right h_cR_le_δbar hr_pos.le).trans
          (mul_le_of_le_one_right hδbar_pos.le hr_le1)
      · calc c_R * r ≤ (1 / k_scale) * r :=
              mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hr_pos.le
          _ = r / k_scale := by ring
    refine ⟨R_r, Φ_r, hRr_pos, hcR_le_Rr, hRr_le_δbar, hRr_le_r4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y₀
      have hnorm2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y₀‖ ^ 2) := by
        have h_eq : (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y₀‖ ^ 2) =
            fun w ↦ ⟪w - y₀, w - y₀⟫ := funext fun w ↦ (real_inner_self_eq_norm_sq _).symm
        rw [h_eq]
        exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
      exact ((contDiffOn_const.mul hρ_cd).sub (contDiffOn_const.mul (hρ_cd.pow 2))).add
        (contDiffOn_const.mul hnorm2.contDiffOn)
    · intro y₀ z hz
      dsimp only [Φ_r]
      rw [hρ_fr0 z hz]
      have hnn : 0 ≤ (4 / r ^ 2) * ‖z - y₀‖ ^ 2 := by positivity
      linarith
    · intro y₀ w hw
      have hw_bar : w ∈ Metric.boundaryStrip Ω δ_bar :=
        Metric.boundaryStrip_mono_right Ω hRr_le_δbar hw
      have hw_δ₀ : w ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.boundaryStrip_mono_right Ω hδbar_lt_δ₀.le hw_bar
      have hwW : w ∈ W := hcl_strip_W (subset_closure hw_δ₀)
      obtain ⟨hρ_lo, hρ_hi, hgrad_lo, _, hΔ_le⟩ := hρ_strip w hw_δ₀
      have hρ_nn : 0 ≤ ρ_tilde w :=
        (mul_nonneg hc₁_pos.le (Metric.boundaryDist_nonneg Ω w)).trans hρ_lo
      have hA₁_ρ_le : (A_1 / r) * ρ_tilde w ≤ 1 / 4 := by
        have h1 : ρ_tilde w ≤ c₂ * R_r := hρ_hi.trans
          (mul_le_mul_of_nonneg_left (Metric.mem_boundaryStrip_iff.mp hw).2.le hc₂_pos.le)
        have h2 : R_r ≤ r / k_scale := min_le_right _ _
        have hk_ge : 4 * (A_1 * c₂) ≤ k_scale := by
          dsimp [k_scale]; linarith [le_max_left (A_1 * c₂) 1]
        have h1b : ρ_tilde w ≤ c₂ * (r / k_scale) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hc₂_pos.le)
        calc (A_1 / r) * ρ_tilde w
            ≤ (A_1 / r) * (c₂ * (r / k_scale)) := by gcongr
          _ = (A_1 * c₂) / k_scale := by field_simp [hr_pos.ne', hk_pos.ne']
          _ ≤ (A_1 * c₂) / (4 * (A_1 * c₂)) := by gcongr
          _ = 1 / 4 := by field_simp [hA₁_pos.ne', hc₂_pos.ne']
      let F_poly : ℝ → ℝ := fun t ↦ (1 / r) * t - (A_1 / r ^ 2) * t ^ 2
      have hF_cd : ContDiff ℝ 2 F_poly := by
        dsimp [F_poly]
        exact (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))
      have hF_deriv1 : ∀ t : ℝ, deriv F_poly t = 1 / r - 2 * (A_1 / r ^ 2) * t := by
        intro t
        have hd : HasDerivAt F_poly (1 / r - 2 * (A_1 / r ^ 2) * t) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (1 / r) * s) ((1 / r) * 1) t :=
            (hasDerivAt_id t).const_mul (1 / r)
          have h2 : HasDerivAt (fun s : ℝ ↦ (A_1 / r ^ 2) * s ^ 2)
              ((A_1 / r ^ 2) * (2 * t ^ (2 - 1) * 1)) t := by
            convert (hasDerivAt_pow 2 t).const_mul (A_1 / r ^ 2) using 1
            ring
          convert h1.sub h2 using 1
          ring
        exact hd.deriv
      have hF_deriv2 : deriv (deriv F_poly) (ρ_tilde w) = -2 * (A_1 / r ^ 2) := by
        rw [funext hF_deriv1]
        have hd : HasDerivAt (fun t : ℝ ↦ 1 / r - 2 * (A_1 / r ^ 2) * t)
            (0 - 2 * (A_1 / r ^ 2) * 1) (ρ_tilde w) :=
          (hasDerivAt_const _ _).sub ((hasDerivAt_id _).const_mul _)
        convert hd.deriv using 1
        ring
      have hq_at : ContDiffAt ℝ 2 ρ_tilde w :=
        hρ_cd.contDiffAt (hW_open.mem_nhds hwW)
      have h_lap1 : Δ (F_poly ∘ ρ_tilde) w =
          (-2 * (A_1 / r ^ 2)) * ‖∇ ρ_tilde w‖ ^ 2 +
            (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * Δ ρ_tilde w := by
        rw [(hF_cd.contDiffAt).laplacian_comp hq_at, hF_deriv2, hF_deriv1]
      have h_norm2_cd : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2) w := by
        have h_eq : (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2) =
            fun u ↦ ⟪u - y₀, u - y₀⟫ := funext fun u ↦ (real_inner_self_eq_norm_sq _).symm
        rw [h_eq]
        exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).contDiffAt
      have h_lap2 : Δ ((4 / r ^ 2) • fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2) w =
          (4 / r ^ 2) * (2 * (N : ℝ)) := by
        have h_shift : (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2) =
            fun u ↦ (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ 2) (u + (-y₀)) := by
          ext u; simp [sub_eq_add_neg]
        rw [laplacian_smul (4 / r ^ 2) h_norm2_cd, h_shift,
          congrFun (TauCeti.laplacian_comp_add_right
            (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ 2) (-y₀)) w,
          TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, smul_eq_mul]
      have hΦ_eq : Φ_r y₀ = (F_poly ∘ ρ_tilde) +
          ((4 / r ^ 2) • fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2) := by
        ext u
        dsimp [Φ_r, F_poly, Pi.add_apply, Pi.smul_apply]
      have h_add_lap :
          Δ ((F_poly ∘ ρ_tilde) +
            ((4 / r ^ 2) • fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2)) w =
            Δ (F_poly ∘ ρ_tilde) w +
              Δ ((4 / r ^ 2) • fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - y₀‖ ^ 2) w :=
        (hF_cd.contDiffAt.comp w hq_at).laplacian_add (h_norm2_cd.const_smul (4 / r ^ 2))
      rw [hΦ_eq, h_add_lap, h_lap1, h_lap2]
      have h_term1 : (-2 * (A_1 / r ^ 2)) * ‖∇ ρ_tilde w‖ ^ 2 ≤
          -(M₀ + 8 * (N : ℝ) + 1) / r ^ 2 := by
        have hsq : c₃ ^ 2 ≤ ‖∇ ρ_tilde w‖ ^ 2 := by nlinarith only [hgrad_lo, hc₃_pos]
        have hA₁_eq : 2 * (A_1 / r ^ 2) * c₃ ^ 2 = (M₀ + 8 * (N : ℝ) + 1) / r ^ 2 := by
          dsimp [A_1]; field_simp [hc₃_pos.ne', hr_pos.ne']
        calc (-2 * (A_1 / r ^ 2)) * ‖∇ ρ_tilde w‖ ^ 2
            = -(2 * (A_1 / r ^ 2) * ‖∇ ρ_tilde w‖ ^ 2) := by ring
          _ ≤ -(2 * (A_1 / r ^ 2) * c₃ ^ 2) := by gcongr
          _ = -((M₀ + 8 * (N : ℝ) + 1) / r ^ 2) := by rw [hA₁_eq]
          _ = -(M₀ + 8 * (N : ℝ) + 1) / r ^ 2 := by ring
      have h_coeff_nn : 0 ≤ 1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w := by
        have h1 : 2 * (A_1 / r ^ 2) * ρ_tilde w ≤ (2 / r) * (1 / 4) := by
          calc 2 * (A_1 / r ^ 2) * ρ_tilde w
              = (2 / r) * ((A_1 / r) * ρ_tilde w) := by ring
            _ ≤ (2 / r) * (1 / 4) := mul_le_mul_of_nonneg_left hA₁_ρ_le (by positivity)
        have h2 : (2 / r) * (1 / 4) ≤ 1 / r := by
          calc (2 / r) * (1 / 4) = (1 / 2) * (1 / r) := by ring
            _ ≤ 1 * (1 / r) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 1 / r := one_mul _
        linarith
      have h_coeff_le : 1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w ≤ 1 / r := by
        have : 0 ≤ 2 * (A_1 / r ^ 2) * ρ_tilde w := by positivity
        linarith
      have h_term2 : (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * Δ ρ_tilde w ≤ M₀ / r ^ 2 := by
        have h1 : (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * Δ ρ_tilde w ≤ (1 / r) * M₀ := by
          calc (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * Δ ρ_tilde w
              ≤ (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * M₀ :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans hΔ_le) h_coeff_nn
            _ ≤ (1 / r) * M₀ := mul_le_mul_of_nonneg_right h_coeff_le hM₀_nn
        have h2 : 1 / r ≤ 1 / r ^ 2 := by
          rw [div_le_div_iff₀ hr_pos (sq_pos_of_pos hr_pos)]
          nlinarith only [hr_pos, hr_le1]
        calc (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * Δ ρ_tilde w
            ≤ (1 / r) * M₀ := h1
          _ ≤ (1 / r ^ 2) * M₀ := mul_le_mul_of_nonneg_right h2 hM₀_nn
          _ = M₀ / r ^ 2 := by ring
      have h_alg :
          -(M₀ + 8 * (N : ℝ) + 1) / r ^ 2 + M₀ / r ^ 2 + (4 / r ^ 2) * (2 * (N : ℝ)) =
            -1 / r ^ 2 := by
        ring
      have h_lap_le :
          (-2 * (A_1 / r ^ 2)) * ‖∇ ρ_tilde w‖ ^ 2 +
            (1 / r - 2 * (A_1 / r ^ 2) * ρ_tilde w) * Δ ρ_tilde w +
            (4 / r ^ 2) * (2 * (N : ℝ)) ≤ -1 / r ^ 2 := by
        linarith [h_term1, h_term2, h_alg]
      exact h_lap_le.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg r))
    · intro y₀ w hwΩ hw_dist
      have hw_strip : w ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hwΩ, hw_dist ▸ hRr_le_δbar.trans_lt hδbar_lt_δ₀⟩
      obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hρ_strip w hw_strip
      have hρ_nn : 0 ≤ ρ_tilde w :=
        (mul_nonneg hc₁_pos.le (Metric.boundaryDist_nonneg Ω w)).trans hρ_lo
      have hA₁_ρ_le : (A_1 / r) * ρ_tilde w ≤ 1 / 4 := by
        have h1 : ρ_tilde w ≤ c₂ * R_r := by rw [← hw_dist]; exact hρ_hi
        have h2 : R_r ≤ r / k_scale := min_le_right _ _
        have hk_ge : 4 * (A_1 * c₂) ≤ k_scale := by
          dsimp [k_scale]; linarith [le_max_left (A_1 * c₂) 1]
        have h1b : ρ_tilde w ≤ c₂ * (r / k_scale) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hc₂_pos.le)
        calc (A_1 / r) * ρ_tilde w
            ≤ (A_1 / r) * (c₂ * (r / k_scale)) := by gcongr
          _ = (A_1 * c₂) / k_scale := by field_simp [hr_pos.ne', hk_pos.ne']
          _ ≤ (A_1 * c₂) / (4 * (A_1 * c₂)) := by gcongr
          _ = 1 / 4 := by field_simp [hA₁_pos.ne', hc₂_pos.ne']
      have hB_ge : (3 / 4 : ℝ) * (c₁ / r) * R_r ≤
          (1 / r) * ρ_tilde w - (A_1 / r ^ 2) * (ρ_tilde w) ^ 2 := by
        have h_quad : (A_1 / r ^ 2) * (ρ_tilde w) ^ 2 ≤ (1 / 4 : ℝ) * ((1 / r) * ρ_tilde w) := by
          have h_eq : (A_1 / r ^ 2) * (ρ_tilde w) ^ 2 =
              ((A_1 / r) * ρ_tilde w) * ((1 / r) * ρ_tilde w) := by ring
          rw [h_eq]
          exact mul_le_mul_of_nonneg_right hA₁_ρ_le (by positivity)
        have h_lin : (3 / 4 : ℝ) * (c₁ / r) * R_r ≤ (3 / 4 : ℝ) * ((1 / r) * ρ_tilde w) := by
          have h1 : c₁ * R_r ≤ ρ_tilde w := by rw [← hw_dist]; exact hρ_lo
          calc (3 / 4 : ℝ) * (c₁ / r) * R_r = ((3 / 4 : ℝ) / r) * (c₁ * R_r) := by ring
            _ ≤ ((3 / 4 : ℝ) / r) * ρ_tilde w :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (3 / 4 : ℝ) * ((1 / r) * ρ_tilde w) := by ring
        linarith
      have h_clo_le : c_lo ≤ (3 / 4 : ℝ) * (c₁ / r) * R_r := by
        have h1 : c_lo ≤ (3 / 4 : ℝ) * c₁ * δ_bar := min_le_left _ _
        rcases le_total δ_bar (r / k_scale) with hle | hge
        · have hR_eq : R_r = δ_bar := min_eq_left hle
          rw [hR_eq]
          have h2 : c₁ ≤ c₁ / r :=
            (le_div_iff₀ hr_pos).mpr (by nlinarith only [hr_pos, hr_le1, hc₁_pos])
          have h3 : (3 / 4 : ℝ) * c₁ * δ_bar ≤ (3 / 4 : ℝ) * (c₁ / r) * δ_bar := by gcongr
          exact h1.trans h3
        · have hR_eq : R_r = r / k_scale := min_eq_right hge
          rw [hR_eq]
          have h2 : δ_bar ≤ 1 / k_scale := min_le_right _ _
          have h3 : (3 / 4 : ℝ) * c₁ * δ_bar ≤ (3 / 4 : ℝ) * (c₁ / r) * (r / k_scale) := by
            have h_eq : (3 / 4 : ℝ) * (c₁ / r) * (r / k_scale) =
                (3 / 4 : ℝ) * c₁ * (1 / k_scale) := by field_simp [hr_pos.ne', hk_pos.ne']
            rw [h_eq]
            gcongr
          exact h1.trans h3
      dsimp only [Φ_r]
      have hnn : 0 ≤ (4 / r ^ 2) * ‖w - y₀‖ ^ 2 := by positivity
      linarith
    · intro y₀ w hw_cl hw_norm
      have hw_cl_δ₀ : w ∈ closure (Metric.boundaryStrip Ω δ₀) :=
        closure_mono (Metric.boundaryStrip_mono_right Ω (hRr_le_δbar.trans hδbar_lt_δ₀.le)) hw_cl
      have hB_nonneg : ∀ u ∈ Metric.boundaryStrip Ω R_r,
          0 ≤ (1 / r) * ρ_tilde u - (A_1 / r ^ 2) * (ρ_tilde u) ^ 2 := by
        intro u hu
        have hu_δ₀ : u ∈ Metric.boundaryStrip Ω δ₀ :=
          Metric.boundaryStrip_mono_right Ω (hRr_le_δbar.trans hδbar_lt_δ₀.le) hu
        obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hρ_strip u hu_δ₀
        have hρ_nn : 0 ≤ ρ_tilde u :=
          (mul_nonneg hc₁_pos.le (Metric.boundaryDist_nonneg Ω u)).trans hρ_lo
        have hA₁_ρ_le : (A_1 / r) * ρ_tilde u ≤ 1 / 4 := by
          have h1 : ρ_tilde u ≤ c₂ * R_r := hρ_hi.trans
            (mul_le_mul_of_nonneg_left (Metric.mem_boundaryStrip_iff.mp hu).2.le hc₂_pos.le)
          have h2 : R_r ≤ r / k_scale := min_le_right _ _
          have hk_ge : 4 * (A_1 * c₂) ≤ k_scale := by
            dsimp [k_scale]; linarith [le_max_left (A_1 * c₂) 1]
          have h1b : ρ_tilde u ≤ c₂ * (r / k_scale) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hc₂_pos.le)
          calc (A_1 / r) * ρ_tilde u
              ≤ (A_1 / r) * (c₂ * (r / k_scale)) := by gcongr
            _ = (A_1 * c₂) / k_scale := by field_simp [hr_pos.ne', hk_pos.ne']
            _ ≤ (A_1 * c₂) / (4 * (A_1 * c₂)) := by gcongr
            _ = 1 / 4 := by field_simp [hA₁_pos.ne', hc₂_pos.ne']
        have h_quad : (A_1 / r ^ 2) * (ρ_tilde u) ^ 2 ≤ (1 / 4 : ℝ) * ((1 / r) * ρ_tilde u) := by
          have h_eq : (A_1 / r ^ 2) * (ρ_tilde u) ^ 2 =
              ((A_1 / r) * ρ_tilde u) * ((1 / r) * ρ_tilde u) := by ring
          rw [h_eq]
          exact mul_le_mul_of_nonneg_right hA₁_ρ_le (by positivity)
        have h_lin : 0 ≤ (1 / r) * ρ_tilde u := by positivity
        linarith
      have hB_cont : ContinuousOn
          (fun u : EuclideanSpace ℝ (Fin N) ↦
            (1 / r) * ρ_tilde u - (A_1 / r ^ 2) * (ρ_tilde u) ^ 2)
          (closure (Metric.boundaryStrip Ω δ₀)) :=
        ((contDiffOn_const.mul hρ_cd).sub
          (contDiffOn_const.mul (hρ_cd.pow 2))).continuousOn.mono hcl_strip_W
      have hB_w_nn : 0 ≤ (1 / r) * ρ_tilde w - (A_1 / r ^ 2) * (ρ_tilde w) ^ 2 := by
        have hcl_sub : closure (Metric.boundaryStrip Ω R_r) ⊆
            closure (Metric.boundaryStrip Ω δ₀) :=
          closure_mono (Metric.boundaryStrip_mono_right Ω (hRr_le_δbar.trans hδbar_lt_δ₀.le))
        have hnhds_ne : NeBot (𝓝[Metric.boundaryStrip Ω R_r] w) :=
          mem_closure_iff_nhdsWithin_neBot.mp hw_cl
        have htend := (hB_cont w hw_cl_δ₀).mono_left
          (nhdsWithin_mono w (subset_closure.trans hcl_sub))
        exact isClosed_Ici.mem_of_tendsto htend
          (eventually_nhdsWithin_of_forall fun u hu ↦ hB_nonneg u hu)
      dsimp only [Φ_r]
      have h_sph : (4 / r ^ 2) * ‖w - y₀‖ ^ 2 = 1 := by
        rw [hw_norm]
        field_simp [hr_pos.ne']
        ring
      linarith
    · intro y₀ y hy hy_norm
      have hy_bar : y ∈ Metric.boundaryStrip Ω δ_bar :=
        Metric.boundaryStrip_mono_right Ω hRr_le_δbar hy
      have hy_δ₀ : y ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.boundaryStrip_mono_right Ω hδbar_lt_δ₀.le hy_bar
      obtain ⟨hρ_lo, hρ_hi, _, _, _⟩ := hρ_strip y hy_δ₀
      have hρ_nn : 0 ≤ ρ_tilde y :=
        (mul_nonneg hc₁_pos.le (Metric.boundaryDist_nonneg Ω y)).trans hρ_lo
      have h_quad_nn : 0 ≤ (A_1 / r ^ 2) * (ρ_tilde y) ^ 2 := by positivity
      have h_dist_le : Metric.boundaryDist Ω y ≤ r / 4 :=
        (Metric.mem_boundaryStrip_iff.mp hy).2.le.trans hRr_le_r4
      have h_quad_dist : (4 / r ^ 2) * ‖y - y₀‖ ^ 2 ≤ Metric.boundaryDist Ω y / r := by
        rw [hy_norm]
        have h1 : (4 / r ^ 2) * (Metric.boundaryDist Ω y) ^ 2 =
            ((4 * Metric.boundaryDist Ω y) / r) * (Metric.boundaryDist Ω y / r) := by ring
        rw [h1]
        have h2 : (4 * Metric.boundaryDist Ω y) / r ≤ 1 := by
          rw [div_le_one hr_pos]
          linarith
        exact mul_le_of_le_one_left
          (div_nonneg (Metric.boundaryDist_nonneg Ω y) hr_pos.le) h2
      have h_lin_dist : (1 / r) * ρ_tilde y ≤ c₂ * (Metric.boundaryDist Ω y / r) := by
        calc (1 / r) * ρ_tilde y ≤ (1 / r) * (c₂ * Metric.boundaryDist Ω y) :=
              mul_le_mul_of_nonneg_left hρ_hi (by positivity)
          _ = c₂ * (Metric.boundaryDist Ω y / r) := by ring
      have hc₂_le : c₂ + 1 ≤ c_hi := le_max_left _ _
      dsimp only [Φ_r]
      calc ((1 / r) * ρ_tilde y - (A_1 / r ^ 2) * (ρ_tilde y) ^ 2) + (4 / r ^ 2) * ‖y - y₀‖ ^ 2
          ≤ (1 / r) * ρ_tilde y + (4 / r ^ 2) * ‖y - y₀‖ ^ 2 := by linarith
        _ ≤ (c₂ + 1) * (Metric.boundaryDist Ω y / r) := by linarith
        _ ≤ c_hi * (Metric.boundaryDist Ω y / r) :=
            mul_le_mul_of_nonneg_right hc₂_le
              (div_nonneg (Metric.boundaryDist_nonneg Ω y) hr_pos.le)

/-- Local maximum-principle comparison bound for `boundaryGreenKernel N Ω x y` against a
superharmonic collar barrier `Φ_r` when `y ∈ Metric.boundaryStrip Ω R_r` and `r ≤ ‖x - y‖`. -/
theorem IsC2Domain.exists_collar_barrier_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {δ_bar c_lo c_hi r_W : ℝ} {W : Set (EuclideanSpace ℝ (Fin N))}
    (hclo_pos : 0 < c_lo) (hrW_pos : 0 < r_W) (hW_open : IsOpen W)
    (hball_W : ∀ x ∈ Metric.boundaryStrip Ω δ_bar, Metric.closedBall x r_W ⊆ W)
    {r R_r M_ref : ℝ} {Φ_r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ}
    (_hr_pos : 0 < r) (hRr_pos : 0 < R_r) (hRr_le_δbar : R_r ≤ δ_bar) (hRr_le_r4 : R_r ≤ r / 4)
    (hΦ_cd : ∀ y₀ : EuclideanSpace ℝ (Fin N), ContDiffOn ℝ 2 (Φ_r y₀) W)
    (hΦ_fr : ∀ (y₀ z : EuclideanSpace ℝ (Fin N)), z ∈ frontier Ω → 0 ≤ Φ_r y₀ z)
    (hΦ_lap : ∀ (y₀ w : EuclideanSpace ℝ (Fin N)),
      w ∈ Metric.boundaryStrip Ω R_r → Δ (Φ_r y₀) w ≤ 0)
    (hΦ_top : ∀ (y₀ w : EuclideanSpace ℝ (Fin N)),
      w ∈ Ω → Metric.boundaryDist Ω w = R_r → c_lo ≤ Φ_r y₀ w)
    (hΦ_sph : ∀ (y₀ w : EuclideanSpace ℝ (Fin N)),
      w ∈ closure (Metric.boundaryStrip Ω R_r) → ‖w - y₀‖ = r / 2 → 1 ≤ Φ_r y₀ w)
    (hΦ_eval : ∀ (y₀ y : EuclideanSpace ℝ (Fin N)),
      y ∈ Metric.boundaryStrip Ω R_r → ‖y - y₀‖ = Metric.boundaryDist Ω y →
      Φ_r y₀ y ≤ c_hi * (Metric.boundaryDist Ω y / r))
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    (hy : y ∈ Metric.boundaryStrip Ω R_r) (hxy_ge : r ≤ ‖x - y‖)
    (hM_nn : 0 ≤ M_ref)
    (hM_bound : ∀ w ∈ closure (Metric.boundaryStrip Ω R_r) ∩ Metric.closedBall y (r / 2 + R_r),
      w ∈ Ω → boundaryGreenKernel N Ω x w ≤ M_ref) :
    boundaryGreenKernel N Ω x y ≤ (M_ref / min c_lo 1) * c_hi * (Metric.boundaryDist Ω y / r) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hdist_eq : Metric.boundaryDist Ω y = Metric.infDist y (frontier Ω) :=
    Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hy.1
  obtain ⟨y₀, hy₀_fr, hy₀_dist⟩ :=
    isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty y
  have hyy₀ : ‖y - y₀‖ = Metric.boundaryDist Ω y := by
    rw [← dist_eq_norm, ← hy₀_dist, hdist_eq]
  have hy_lt_Rr : Metric.boundaryDist Ω y < R_r := (Metric.mem_boundaryStrip_iff.mp hy).2
  let K_y : Set (EuclideanSpace ℝ (Fin N)) :=
    closure (Metric.boundaryStrip Ω R_r) ∩ Metric.closedBall y₀ (r / 2)
  have hKy_comp : IsCompact K_y :=
    (hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (Metric.boundaryStrip_subset Ω R_r))).inter (isCompact_closedBall y₀ (r / 2))
  have hKy_sub_W : K_y ⊆ W := by
    intro w hw
    obtain ⟨u, hu_strip, hwu⟩ := Metric.mem_closure_iff.mp hw.1 r_W hrW_pos
    have hu_bar : u ∈ Metric.boundaryStrip Ω δ_bar :=
      Metric.boundaryStrip_mono_right Ω hRr_le_δbar hu_strip
    exact hball_W u hu_bar (Metric.mem_closedBall.mpr hwu.le)
  have hKy_props : ∀ w ∈ K_y,
      w ∈ closure Ω ∧ Metric.boundaryDist Ω w ≤ R_r ∧
      w ∈ Metric.closedBall y (r / 2 + R_r) ∧ w ≠ x := by
    intro w hw
    have hw_cl : w ∈ closure Ω := closure_mono (Metric.boundaryStrip_subset Ω R_r) hw.1
    have hw_dist_le : Metric.boundaryDist Ω w ≤ R_r := by
      have hnhds_ne : NeBot (𝓝[Metric.boundaryStrip Ω R_r] w) :=
        mem_closure_iff_nhdsWithin_neBot.mp hw.1
      refine isClosed_Iic.mem_of_tendsto
        ((Metric.continuous_boundaryDist (s := Ω)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (a := w) (s := Metric.boundaryStrip Ω R_r))) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (Metric.mem_boundaryStrip_iff.mp hu).2.le
    have hw_cb_y : w ∈ Metric.closedBall y (r / 2 + R_r) := by
      rw [Metric.mem_closedBall]
      have h1 : dist w y₀ ≤ r / 2 := Metric.mem_closedBall.mp hw.2
      have h2 : dist y₀ y = Metric.boundaryDist Ω y := by
        rw [dist_comm, dist_eq_norm, hyy₀]
      calc dist w y ≤ dist w y₀ + dist y₀ y := dist_triangle w y₀ y
        _ ≤ r / 2 + Metric.boundaryDist Ω y := add_le_add h1 h2.le
        _ ≤ r / 2 + R_r := add_le_add_right hy_lt_Rr.le (r / 2)
    have hwx_ne : w ≠ x := by
      intro hwx
      have h1 : dist w y ≤ r / 2 + R_r := Metric.mem_closedBall.mp hw_cb_y
      rw [hwx, dist_eq_norm] at h1
      linarith
    exact ⟨hw_cl, hw_dist_le, hw_cb_y, hwx_ne⟩
  let A_coef : ℝ := M_ref / min c_lo 1
  have hmin_pos : 0 < min c_lo 1 := lt_min hclo_pos zero_lt_one
  have hA_nn : 0 ≤ A_coef := div_nonneg hM_nn hmin_pos.le
  let v : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun w ↦ boundaryGreenKernel N Ω x w - A_coef * Φ_r y₀ w
  have hv_cont : ContinuousOn v K_y := by
    have hg_eq : EqOn (boundaryGreenKernel N Ω x)
        (fun w ↦ fundamentalSolution N (x - w) - boundaryGreenCorrector N Ω x w) K_y := by
      intro w hw
      obtain ⟨hw_cl, _, _, hwx_ne⟩ := hKy_props w hw
      by_cases hwΩ : w ∈ Ω
      · exact boundaryGreenKernel_eq_sub hx hwΩ (Ne.symm hwx_ne)
      · have hw_fr : w ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hw_cl, hwΩ⟩
        dsimp only
        rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hwΩ,
          boundaryGreenCorrector_eq_of_mem_frontier hΩ hx hw_fr, sub_self]
    have hg_cont : ContinuousOn (boundaryGreenKernel N Ω x) K_y :=
      (((contDiffOn_fundamentalSolution_compl_zero hN).continuousOn.comp
        (continuous_const.sub continuous_id).continuousOn
        fun w hw ↦ sub_ne_zero.mpr (Ne.symm (hKy_props w hw).2.2.2)).sub
        ((continuousOn_boundaryGreenCorrector hΩ hx).mono
          fun w hw ↦ (hKy_props w hw).1)).congr hg_eq
    exact hg_cont.sub (continuousOn_const.mul ((hΦ_cd y₀).continuousOn.mono hKy_sub_W))
  have hy_mem_Ky : y ∈ K_y := by
    refine ⟨subset_closure hy, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hyy₀]
    exact hy_lt_Rr.le.trans (hRr_le_r4.trans (by linarith))
  have hv_le : v y ≤ 0 := by
    refine TauCeti.le_of_laplacian_nonneg_le_frontier hKy_comp hv_cont
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ hy_mem_Ky
    · have hzK : z ∈ K_y := interior_subset hz
      have hzΩ : z ∈ Ω := by
        rw [← hΩ.interior_closure_eq]
        exact interior_mono (fun w hw ↦ (hKy_props w hw).1) hz
      exact ((harmonicOnNhd_boundaryGreenKernel hΩ hx z
        ⟨hzΩ, (hKy_props z hzK).2.2.2⟩).1).sub
        (contDiffAt_const.mul ((hΦ_cd y₀).contDiffAt (hW_open.mem_nhds (hKy_sub_W hzK))))
    · have hzK : z ∈ K_y := interior_subset hz
      have hzΩ : z ∈ Ω := by
        rw [← hΩ.interior_closure_eq]
        exact interior_mono (fun w hw ↦ (hKy_props w hw).1) hz
      have hcd_g := (harmonicOnNhd_boundaryGreenKernel hΩ hx z
        ⟨hzΩ, (hKy_props z hzK).2.2.2⟩).1
      have hcd_Φ : ContDiffAt ℝ 2 (Φ_r y₀) z :=
        (hΦ_cd y₀).contDiffAt (hW_open.mem_nhds (hKy_sub_W hzK))
      have h_eq : v = boundaryGreenKernel N Ω x +
          (fun w ↦ (-A_coef) • Φ_r y₀ w) := by
        ext w; simp [v]; ring
      have h_add_lap :
          Δ (boundaryGreenKernel N Ω x + (fun w ↦ (-A_coef) • Φ_r y₀ w)) z =
            Δ (boundaryGreenKernel N Ω x) z + Δ (fun w ↦ (-A_coef) • Φ_r y₀ w) z :=
        hcd_g.laplacian_add (hcd_Φ.const_smul (-A_coef))
      have h_smul_lap : Δ (fun w ↦ (-A_coef) • Φ_r y₀ w) z = (-A_coef) * Δ (Φ_r y₀) z :=
        laplacian_smul (-A_coef) hcd_Φ
      rw [h_eq, h_add_lap, h_smul_lap,
        (harmonicOnNhd_boundaryGreenKernel hΩ hx z
          ⟨hzΩ, (hKy_props z hzK).2.2.2⟩).2.self_of_nhds, Pi.zero_apply]
      have hlap_cl : Δ (Φ_r y₀) z ≤ 0 := by
        have hnhds_ne : NeBot (𝓝[Metric.boundaryStrip Ω R_r] z) :=
          mem_closure_iff_nhdsWithin_neBot.mp hzK.1
        have hcont_lap :=
          (((hΦ_cd y₀).continuousOn_laplacian hW_open) z (hKy_sub_W hzK)).continuousAt
            (hW_open.mem_nhds (hKy_sub_W hzK))
        exact isClosed_Iic.mem_of_tendsto (hcont_lap.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu ↦ hΦ_lap y₀ u hu)
      nlinarith only [hA_nn, hlap_cl]
    · intro z hz
      have hzK : z ∈ K_y := hKy_comp.isClosed.frontier_subset hz
      obtain ⟨hz_cl, hz_dist_le, hz_cb_y, _⟩ := hKy_props z hzK
      by_cases hzΩ : z ∈ Ω
      · have hz_not_open : z ∉ Metric.boundaryStrip Ω R_r ∩ Metric.ball y₀ (r / 2) := by
          intro hmem
          have hopen_strip : IsOpen (Metric.boundaryStrip Ω R_r) := by
            have h_eq : Metric.boundaryStrip Ω R_r =
                Ω ∩ {w | Metric.boundaryDist Ω w < R_r} := by
              ext w; exact Metric.mem_boundaryStrip_iff
            rw [h_eq]
            exact hΩ.isOpen.inter
              (isOpen_lt (Metric.continuous_boundaryDist (s := Ω)) continuous_const)
          have hsub : Metric.boundaryStrip Ω R_r ∩ Metric.ball y₀ (r / 2) ⊆ interior K_y :=
            interior_maximal
              (fun w hw ↦ ⟨subset_closure hw.1, Metric.ball_subset_closedBall hw.2⟩)
              (hopen_strip.inter Metric.isOpen_ball)
          exact hz.2 (hsub hmem)
        have hΦ_ge : min c_lo 1 ≤ Φ_r y₀ z := by
          by_cases hstrip : Metric.boundaryDist Ω z < R_r
          · have h_not_ball : ¬ dist z y₀ < r / 2 :=
              fun hlt ↦ hz_not_open ⟨Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, hstrip⟩,
                Metric.mem_ball.mpr hlt⟩
            have hznorm : ‖z - y₀‖ = r / 2 := by
              rw [← dist_eq_norm]
              exact le_antisymm (Metric.mem_closedBall.mp hzK.2) (le_of_not_gt h_not_ball)
            exact (min_le_right _ _).trans (hΦ_sph y₀ z hzK.1 hznorm)
          · have hz_eq : Metric.boundaryDist Ω z = R_r :=
              le_antisymm hz_dist_le (le_of_not_gt hstrip)
            exact (min_le_left _ _).trans (hΦ_top y₀ z hzΩ hz_eq)
        have hM_le : M_ref ≤ A_coef * Φ_r y₀ z := by
          calc M_ref = A_coef * min c_lo 1 := by
                dsimp [A_coef]; field_simp [hmin_pos.ne']
            _ ≤ A_coef * Φ_r y₀ z := mul_le_mul_of_nonneg_left hΦ_ge hA_nn
        have hg_le : boundaryGreenKernel N Ω x z ≤ M_ref :=
          hM_bound z ⟨hzK.1, hz_cb_y⟩ hzΩ
        dsimp only [v]
        linarith
      · have hz_fr : z ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hz_cl, hzΩ⟩
        dsimp only [v]
        rw [boundaryGreenKernel_eq_zero_of_notMem_right _ hzΩ]
        have hnn : 0 ≤ A_coef * Φ_r y₀ z := mul_nonneg hA_nn (hΦ_fr y₀ z hz_fr)
        linarith
  dsimp only [v] at hv_le
  have hy_eval := hΦ_eval y₀ y hy hyy₀
  have h1 : boundaryGreenKernel N Ω x y ≤ A_coef * Φ_r y₀ y := by linarith
  calc boundaryGreenKernel N Ω x y ≤ A_coef * Φ_r y₀ y := h1
    _ ≤ A_coef * (c_hi * (Metric.boundaryDist Ω y / r)) :=
        mul_le_mul_of_nonneg_left hy_eval hA_nn
    _ = (M_ref / min c_lo 1) * c_hi * (Metric.boundaryDist Ω y / r) := by ring

/-- Planar boundary-reflection bound for `boundaryGreenKernel 2 Ω x w` when `x` lies in a
sufficiently thin collar `Metric.boundaryStrip Ω δ_refl` of a bounded `C²` domain `Ω ⊆ ℝ^2`. -/
theorem IsC2Domain.exists_boundaryGreenKernel_two_reflection_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsC2Domain (by norm_num : 1 ≤ 2) Ω) :
    ∃ (δ_refl C_refl : ℝ), 0 < δ_refl ∧ 0 < C_refl ∧
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ Metric.boundaryStrip Ω δ_refl →
        ∃ x_star : EuclideanSpace ℝ (Fin 2),
          x_star ∉ closure Ω ∧
          (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ closure Ω →
            |boundaryGreenCorrector 2 Ω x w - fundamentalSolution 2 (w - x_star)| ≤ C_refl) ∧
          (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Ω → w ≠ x →
            ‖x - w‖ ≤ 2 * ‖x - x_star‖ + 2 * ‖w - x‖ →
            boundaryGreenKernel 2 Ω x w ≤
              (1 / (2 * Real.pi)) * Real.log (‖w - x_star‖ / ‖w - x‖) + C_refl) ∧
          (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ∈ Ω →
            ‖w - x_star‖ ≤ ‖w - x‖ + C_refl * Metric.boundaryDist Ω x) := by
  have hN2 : 1 ≤ 2 := by norm_num
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_euclideanSpace hN2
  obtain ⟨δ_bar, c_lo, c_hi, _, r_W, M_hess, W, ρ_tilde,
    hδbar_pos, hclo_pos, hclo_le_chi, _, _, hrW_pos, hMhess_nn, hW_open, hfr_W, hball_W,
    hρ_cd, hρ_fr0, hρ_taylor, hρ_bounds, _⟩ :=
    IsC2Domain.exists_superharmonic_collar_barrier hΩ
  have hchi_pos : 0 < c_hi := hclo_pos.trans_le hclo_le_chi
  let r_T : ℝ := min (δ_bar / 2) (min r_W (c_lo ^ 3 / (8 * M_hess * c_hi ^ 2 + 1)))
  have hrT_pos : 0 < r_T := lt_min (half_pos hδbar_pos) (lt_min hrW_pos (by positivity))
  have hrT_le_rW : r_T ≤ r_W := (min_le_right _ _).trans (min_le_left _ _)
  let δ_refl : ℝ := min (δ_bar / 2) (r_T * c_lo / (4 * c_hi))
  have hδrefl_pos : 0 < δ_refl := lt_min (half_pos hδbar_pos) (by positivity)
  have hδrefl_le_δbar : δ_refl ≤ δ_bar := (min_le_left _ _).trans (half_le_self hδbar_pos.le)
  let ratio_hi : ℝ := max 2 (1 + 2 * c_hi / c_lo)
  have hratio_ge2 : 2 ≤ ratio_hi := le_max_left _ _
  let C_refl : ℝ := max ((1 / (2 * Real.pi)) * Real.log ratio_hi + 1) (2 * c_hi / c_lo)
  have hCrefl_pos : 0 < C_refl := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨δ_refl, C_refl, hδrefl_pos, hCrefl_pos, fun {x} hx ↦ ?_⟩
  have hx_bar : x ∈ Metric.boundaryStrip Ω δ_bar :=
    Metric.boundaryStrip_mono_right Ω hδrefl_le_δbar hx
  have hx_lt_δrefl : Metric.boundaryDist Ω x < δ_refl := (Metric.mem_boundaryStrip_iff.mp hx).2
  have hdx_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx.1
  obtain ⟨hρ_lo, hρ_hi, hgrad_lo, _⟩ := hρ_bounds hx_bar
  have hρ_pos : 0 < ρ_tilde x := (mul_pos hclo_pos hdx_pos).trans_le hρ_lo
  have hgrad_pos : 0 < ‖∇ ρ_tilde x‖ := hclo_pos.trans_le hgrad_lo
  let v_ref : EuclideanSpace ℝ (Fin 2) := (2 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2) • ∇ ρ_tilde x
  let x_star : EuclideanSpace ℝ (Fin 2) := x - v_ref
  have hv_norm : ‖v_ref‖ = 2 * ρ_tilde x / ‖∇ ρ_tilde x‖ := by
    dsimp [v_ref]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hgrad_pos.ne']
  have hv_le_dx : ‖v_ref‖ ≤ (2 * c_hi / c_lo) * Metric.boundaryDist Ω x := by
    rw [hv_norm]
    calc 2 * ρ_tilde x / ‖∇ ρ_tilde x‖
        ≤ (2 * (c_hi * Metric.boundaryDist Ω x)) / c_lo := by gcongr
      _ = (2 * c_hi / c_lo) * Metric.boundaryDist Ω x := by ring
  have hv_le_rT2 : ‖v_ref‖ ≤ r_T / 2 := by
    have hdx_le : Metric.boundaryDist Ω x ≤ r_T * c_lo / (4 * c_hi) :=
      hx_lt_δrefl.le.trans (min_le_right _ _)
    calc ‖v_ref‖ ≤ (2 * c_hi / c_lo) * Metric.boundaryDist Ω x := hv_le_dx
      _ ≤ (2 * c_hi / c_lo) * (r_T * c_lo / (4 * c_hi)) :=
          mul_le_mul_of_nonneg_left hdx_le (by positivity)
      _ = r_T / 2 := by field_simp [hclo_pos.ne', hchi_pos.ne']; ring
  have hxstar_x_norm : ‖x_star - x‖ = ‖v_ref‖ := by
    dsimp [x_star]; rw [sub_sub_cancel_left, norm_neg]
  have hxstar_le_rW : ‖x_star - x‖ ≤ r_W := by
    rw [hxstar_x_norm]; linarith
  have hxstar_W : x_star ∈ W := by
    apply hball_W x hx_bar
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hxstar_le_rW
  have h_inner_v : fderiv ℝ ρ_tilde x (x_star - x) = -2 * ρ_tilde x := by
    have hsub : x_star - x = -v_ref := by dsimp [x_star]; abel
    rw [hsub, ← InnerProductSpace.toDual_symm_apply, inner_neg_right]
    change -⟪∇ ρ_tilde x, v_ref⟫ = -2 * ρ_tilde x
    dsimp [v_ref]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgrad_pos.ne']
  have hρ_xstar_neg : ρ_tilde x_star < 0 := by
    have htay := hρ_taylor hx_bar hxstar_le_rW
    rw [h_inner_v] at htay
    have habs := (abs_le.mp htay).2
    have hdx_le_c3 : Metric.boundaryDist Ω x ≤ c_lo ^ 3 / (8 * M_hess * c_hi ^ 2 + 1) := by
      have h1 : Metric.boundaryDist Ω x ≤ r_T * c_lo / (4 * c_hi) :=
        hx_lt_δrefl.le.trans (min_le_right _ _)
      have h2 : r_T * c_lo / (4 * c_hi) ≤ r_T := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hrT_pos, hclo_pos, hchi_pos, hclo_le_chi]
      exact h1.trans (h2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hquad_le : M_hess * ‖x_star - x‖ ^ 2 ≤ (1 / 2 : ℝ) * ρ_tilde x := by
      have h1 : ‖x_star - x‖ ≤ (2 * c_hi / c_lo) * Metric.boundaryDist Ω x := by
        rw [hxstar_x_norm]; exact hv_le_dx
      have h2 : ‖x_star - x‖ ^ 2 ≤
          ((2 * c_hi / c_lo) ^ 2 * Metric.boundaryDist Ω x) * Metric.boundaryDist Ω x := by
        calc ‖x_star - x‖ ^ 2
            ≤ ((2 * c_hi / c_lo) * Metric.boundaryDist Ω x) ^ 2 := by gcongr
          _ = ((2 * c_hi / c_lo) ^ 2 * Metric.boundaryDist Ω x) * Metric.boundaryDist Ω x := by
              ring
      have h3 : M_hess * ((2 * c_hi / c_lo) ^ 2 * Metric.boundaryDist Ω x) ≤
          (1 / 2 : ℝ) * c_lo := by
        have h_pos_den : 0 < 8 * M_hess * c_hi ^ 2 + 1 := by positivity
        calc M_hess * ((2 * c_hi / c_lo) ^ 2 * Metric.boundaryDist Ω x)
            ≤ M_hess * ((2 * c_hi / c_lo) ^ 2 * (c_lo ^ 3 / (8 * M_hess * c_hi ^ 2 + 1))) := by
              gcongr
          _ = (4 * M_hess * c_hi ^ 2) * c_lo / (8 * M_hess * c_hi ^ 2 + 1) := by
              field_simp [hclo_pos.ne']; ring
          _ ≤ (1 / 2 : ℝ) * c_lo := by
              rw [div_le_iff₀ h_pos_den]
              nlinarith only [hMhess_nn, hchi_pos, hclo_pos]
      calc M_hess * ‖x_star - x‖ ^ 2
          ≤ M_hess * (((2 * c_hi / c_lo) ^ 2 * Metric.boundaryDist Ω x) *
              Metric.boundaryDist Ω x) := mul_le_mul_of_nonneg_left h2 hMhess_nn
        _ = (M_hess * ((2 * c_hi / c_lo) ^ 2 * Metric.boundaryDist Ω x)) *
              Metric.boundaryDist Ω x := by ring
        _ ≤ ((1 / 2 : ℝ) * c_lo) * Metric.boundaryDist Ω x :=
              mul_le_mul_of_nonneg_right h3 hdx_pos.le
        _ ≤ (1 / 2 : ℝ) * ρ_tilde x := by linarith
    linarith
  have hxstar_not_cl : x_star ∉ closure Ω := by
    intro hcl
    have h_nn : 0 ≤ ρ_tilde x_star := by
      by_cases hxstar_Ω : x_star ∈ Ω
      · have h_strip : x_star ∈ Metric.boundaryStrip Ω δ_bar := by
          refine Metric.mem_boundaryStrip_iff.mpr ⟨hxstar_Ω, ?_⟩
          have h1 : Metric.boundaryDist Ω x_star ≤ Metric.boundaryDist Ω x + dist x_star x :=
            sub_le_iff_le_add'.mp (abs_le.mp (Metric.abs_boundaryDist_sub_le Ω x_star x)).2
          have h2 : dist x_star x ≤ δ_bar / 4 := by
            rw [dist_eq_norm, hxstar_x_norm]
            have hmin : r_T / 2 ≤ (δ_bar / 2) / 2 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            linarith
          have h3 : Metric.boundaryDist Ω x < δ_bar / 2 :=
            hx_lt_δrefl.trans_le (min_le_left _ _)
          linarith
        exact (mul_nonneg hclo_pos.le (Metric.boundaryDist_nonneg Ω x_star)).trans
          (hρ_bounds h_strip).1
      · have hxstar_fr : x_star ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hcl, hxstar_Ω⟩
        rw [hρ_fr0 x_star hxstar_fr]
    linarith
  have h_fr_bound : ∀ z ∈ frontier Ω,
      |boundaryGreenCorrector 2 Ω x z - fundamentalSolution 2 (z - x_star)| ≤ C_refl := by
    intro z hz
    rw [boundaryGreenCorrector_eq_of_mem_frontier hΩ hx.1 hz, fundamentalSolution_two,
      fundamentalSolution_two]
    have hzx_pos : 0 < ‖z - x‖ := by
      rw [← dist_eq_norm, dist_comm]
      have hz_notΩ : z ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hz).2
      exact hdx_pos.trans_le (Metric.boundaryDist_le_dist_of_notMem hz_notΩ)
    have hzxstar_pos : 0 < ‖z - x_star‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxstar_not_cl (h ▸ hz.1))
    have h_upper_ratio : ‖z - x_star‖ ≤ ratio_hi * ‖z - x‖ := by
      have htri : ‖z - x_star‖ ≤ ‖z - x‖ + ‖x - x_star‖ :=
        norm_sub_le_norm_sub_add_norm_sub z x x_star
      have hdx_le_zx : Metric.boundaryDist Ω x ≤ ‖z - x‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact Metric.boundaryDist_le_dist_of_notMem (hΩ.isOpen.frontier_eq ▸ hz).2
      have hxxstar_le : ‖x - x_star‖ ≤ (2 * c_hi / c_lo) * ‖z - x‖ := by
        rw [norm_sub_rev, hxstar_x_norm]
        exact hv_le_dx.trans (mul_le_mul_of_nonneg_left hdx_le_zx (by positivity))
      have hratio_le : 1 + 2 * c_hi / c_lo ≤ ratio_hi := le_max_right _ _
      calc ‖z - x_star‖ ≤ (1 + 2 * c_hi / c_lo) * ‖z - x‖ := by linarith
        _ ≤ ratio_hi * ‖z - x‖ := mul_le_mul_of_nonneg_right hratio_le hzx_pos.le
    have h_lower_ratio : (1 / ratio_hi) * ‖z - x‖ ≤ ‖z - x_star‖ := by
      have hhalf_ge : 1 / ratio_hi ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hratio_ge2
      suffices h_half : (1 / 2 : ℝ) * ‖z - x‖ ≤ ‖z - x_star‖ by
        exact (mul_le_mul_of_nonneg_right hhalf_ge hzx_pos.le).trans h_half
      rcases le_or_gt ‖z - x‖ r_T with hle | hgt
      · have hzx_rW : ‖z - x‖ ≤ r_W := hle.trans hrT_le_rW
        have htay_z := hρ_taylor hx_bar hzx_rW
        rw [hρ_fr0 z hz, zero_sub, ← InnerProductSpace.toDual_symm_apply] at htay_z
        have h_quad_diff :
            ‖z - x_star‖ ^ 2 - ‖z - x‖ ^ 2 =
              (4 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2) * (ρ_tilde x + ⟪∇ ρ_tilde x, z - x⟫) := by
          have hz_eq : z - x_star = (z - x) + v_ref := by dsimp [x_star]; abel
          have hv_inner_self : ⟪v_ref, v_ref⟫ = 4 * ρ_tilde x ^ 2 / ‖∇ ρ_tilde x‖ ^ 2 := by
            dsimp [v_ref]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hgrad_pos.ne']
            ring
          have hv_inner_zx : ⟪v_ref, z - x⟫ =
              (2 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2) * ⟪∇ ρ_tilde x, z - x⟫ := by
            dsimp [v_ref]
            rw [real_inner_smul_left]
          rw [hz_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm v_ref (z - x), hv_inner_zx, hv_inner_self]
          field_simp [hgrad_pos.ne']
          ring
        have hdx_le_zx : Metric.boundaryDist Ω x ≤ ‖z - x‖ := by
          rw [← dist_eq_norm, dist_comm]
          exact Metric.boundaryDist_le_dist_of_notMem (hΩ.isOpen.frontier_eq ▸ hz).2
        have h_diff_abs : |‖z - x_star‖ ^ 2 - ‖z - x‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 := by
          rw [h_quad_diff, abs_mul,
            abs_of_nonneg (show 0 ≤ 4 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2 by positivity)]
          have htay_z' : |ρ_tilde x + ⟪∇ ρ_tilde x, z - x⟫| ≤ M_hess * ‖z - x‖ ^ 2 := by
            have h_neg :
                ρ_tilde x + ⟪∇ ρ_tilde x, z - x⟫ = -(-ρ_tilde x - ⟪∇ ρ_tilde x, z - x⟫) := by
              ring
            rw [h_neg, abs_neg]
            exact htay_z
          have h_c1 : 4 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2 ≤ (4 * c_hi / c_lo ^ 2) * ‖z - x‖ := by
            calc 4 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2
                ≤ (4 * (c_hi * Metric.boundaryDist Ω x)) / c_lo ^ 2 := by gcongr
              _ ≤ (4 * (c_hi * ‖z - x‖)) / c_lo ^ 2 := by gcongr
              _ = (4 * c_hi / c_lo ^ 2) * ‖z - x‖ := by ring
          have h_c2 : (4 * c_hi / c_lo ^ 2) * (M_hess * ‖z - x‖) ≤ 1 / 2 := by
            have h_le_c3 : ‖z - x‖ ≤ c_lo ^ 3 / (8 * M_hess * c_hi ^ 2 + 1) :=
              hle.trans ((min_le_right _ _).trans (min_le_right _ _))
            have h_pos_den : 0 < 8 * M_hess * c_hi ^ 2 + 1 := by positivity
            have hnum : 4 * M_hess * c_hi * c_lo ≤ 4 * M_hess * c_hi ^ 2 := by
              calc 4 * M_hess * c_hi * c_lo = (4 * M_hess * c_hi) * c_lo := by ring
                _ ≤ (4 * M_hess * c_hi) * c_hi :=
                    mul_le_mul_of_nonneg_left hclo_le_chi (by positivity)
                _ = 4 * M_hess * c_hi ^ 2 := by ring
            calc (4 * c_hi / c_lo ^ 2) * (M_hess * ‖z - x‖)
                ≤ (4 * c_hi / c_lo ^ 2) *
                    (M_hess * (c_lo ^ 3 / (8 * M_hess * c_hi ^ 2 + 1))) := by gcongr
              _ = (4 * M_hess * c_hi * c_lo) / (8 * M_hess * c_hi ^ 2 + 1) := by
                  field_simp [hclo_pos.ne']
              _ ≤ (4 * M_hess * c_hi ^ 2) / (8 * M_hess * c_hi ^ 2 + 1) :=
                  div_le_div_of_nonneg_right hnum h_pos_den.le
              _ ≤ 1 / 2 := by
                  rw [div_le_iff₀ h_pos_den]
                  nlinarith only [hMhess_nn, hchi_pos]
          calc (4 * ρ_tilde x / ‖∇ ρ_tilde x‖ ^ 2) * |ρ_tilde x + ⟪∇ ρ_tilde x, z - x⟫|
              ≤ ((4 * c_hi / c_lo ^ 2) * ‖z - x‖) * (M_hess * ‖z - x‖ ^ 2) :=
                mul_le_mul h_c1 htay_z' (abs_nonneg _) (by positivity)
            _ = ((4 * c_hi / c_lo ^ 2) * (M_hess * ‖z - x‖)) * ‖z - x‖ ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h_c2 (sq_nonneg _)
        have hsq_ge : ((1 / 2 : ℝ) * ‖z - x‖) ^ 2 ≤ ‖z - x_star‖ ^ 2 := by
          have h_lo := (abs_le.mp h_diff_abs).1
          have h_id : ((1 / 2 : ℝ) * ‖z - x‖) ^ 2 = (1 / 4 : ℝ) * ‖z - x‖ ^ 2 := by ring
          have h_sq_nn : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
          linarith
        nlinarith only [hsq_ge, norm_nonneg (z - x_star), norm_nonneg (z - x)]
      · have htri : ‖z - x‖ ≤ ‖z - x_star‖ + ‖x_star - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub z x_star x
        rw [hxstar_x_norm] at htri
        linarith
    have hlog_abs : |Real.log (‖z - x_star‖ / ‖z - x‖)| ≤ Real.log ratio_hi := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -Real.log ratio_hi = Real.log (1 / ratio_hi) := by
          rw [one_div, Real.log_inv]
        rw [h1]
        exact Real.log_le_log (by positivity) ((le_div_iff₀ hzx_pos).mpr h_lower_ratio)
      · exact Real.log_le_log (div_pos hzxstar_pos hzx_pos)
          ((div_le_iff₀ hzx_pos).mpr h_upper_ratio)
    have h_diff_log :
        -(1 / (2 * Real.pi)) * Real.log ‖z - x‖ - -(1 / (2 * Real.pi)) * Real.log ‖z - x_star‖ =
          (1 / (2 * Real.pi)) * Real.log (‖z - x_star‖ / ‖z - x‖) := by
      rw [Real.log_div hzxstar_pos.ne' hzx_pos.ne']
      ring
    rw [norm_sub_rev x z, h_diff_log, abs_mul,
      abs_of_nonneg (show 0 ≤ 1 / (2 * Real.pi) by positivity)]
    have h1 : (1 / (2 * Real.pi)) * |Real.log (‖z - x_star‖ / ‖z - x‖)| ≤
        (1 / (2 * Real.pi)) * Real.log ratio_hi :=
      mul_le_mul_of_nonneg_left hlog_abs (by positivity)
    have h2 : (1 / (2 * Real.pi)) * Real.log ratio_hi + 1 ≤ C_refl := le_max_left _ _
    linarith
  -- Apply weak maximum principle on `closure Ω` to `± (h^x - Γ₂(· - x_star))`.
  have hxstar_compl : MapsTo (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - x_star)
      (closure Ω) ({0}ᶜ) := by
    intro w hw h0
    exact hxstar_not_cl ((sub_eq_zero.mp h0) ▸ hw)
  have hGstar_cd : ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦
      fundamentalSolution 2 (w - x_star)) (closure Ω) :=
    ((contDiffOn_fundamentalSolution_compl_zero hN2).of_le le_top).comp
      (contDiff_id.sub contDiff_const).contDiffOn hxstar_compl
  have hGstar_harm : ∀ z ∈ Ω, Δ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      fundamentalSolution 2 (w - x_star)) z = 0 := by
    intro z hz
    have hzne : z - x_star ≠ 0 := hxstar_compl (subset_closure hz)
    have hshift : (fun w : EuclideanSpace ℝ (Fin 2) ↦ fundamentalSolution 2 (w - x_star)) =
        fun w ↦ fundamentalSolution 2 (w + (-x_star)) := by
      ext w; simp [sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right (fundamentalSolution 2) (-x_star)) z,
      ← sub_eq_add_neg, laplacian_fundamentalSolution hN2 hzne]
  have h_wmp : ∀ w ∈ closure Ω,
      |boundaryGreenCorrector 2 Ω x w - fundamentalSolution 2 (w - x_star)| ≤ C_refl := by
    intro w hw
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hmax := TauCeti.le_of_laplacian_nonneg_le_frontier (m := C_refl) hΩ.isCompact_closure
        (hGstar_cd.continuousOn.sub (continuousOn_boundaryGreenCorrector hΩ hx.1))
        (fun z hz ↦ by
          rw [hΩ.interior_closure_eq] at hz
          exact (hGstar_cd.contDiffAt
            (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hz⟩)).sub
            (harmonicOnNhd_boundaryGreenCorrector hΩ hx.1 z hz).1)
        (fun z hz ↦ by
          rw [hΩ.interior_closure_eq] at hz
          have h1 := hGstar_cd.contDiffAt
            (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hz⟩)
          have h2 := (harmonicOnNhd_boundaryGreenCorrector hΩ hx.1 z hz).1
          have hsmul2 : Δ (fun u ↦ (-1 : ℝ) • boundaryGreenCorrector 2 Ω x u) z =
              (-1 : ℝ) * Δ (boundaryGreenCorrector 2 Ω x) z :=
            laplacian_smul (-1 : ℝ) h2
          rw [show ((fun w ↦ fundamentalSolution 2 (w - x_star)) -
                boundaryGreenCorrector 2 Ω x) =
              (fun u ↦ fundamentalSolution 2 (u - x_star)) +
                (fun u ↦ (-1 : ℝ) • boundaryGreenCorrector 2 Ω x u) from by
            ext u; simp; ring,
            h1.laplacian_add (h2.const_smul (-1 : ℝ)), hsmul2]
          simp [hGstar_harm z hz,
            (harmonicOnNhd_boundaryGreenCorrector hΩ hx.1 z hz).2.self_of_nhds])
        (fun z hz ↦ by
          rw [hΩ.frontier_closure_eq] at hz
          simp only [Pi.sub_apply]
          linarith [(abs_le.mp (h_fr_bound z hz)).1])
        hw
      simp only [Pi.sub_apply] at hmax
      linarith
    · have hmax := TauCeti.le_of_laplacian_nonneg_le_frontier (m := C_refl) hΩ.isCompact_closure
        ((continuousOn_boundaryGreenCorrector hΩ hx.1).sub hGstar_cd.continuousOn)
        (fun z hz ↦ by
          rw [hΩ.interior_closure_eq] at hz
          exact ((harmonicOnNhd_boundaryGreenCorrector hΩ hx.1 z hz).1).sub
            (hGstar_cd.contDiffAt
              (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hz⟩)))
        (fun z hz ↦ by
          rw [hΩ.interior_closure_eq] at hz
          have h1 := (harmonicOnNhd_boundaryGreenCorrector hΩ hx.1 z hz).1
          have h2 := hGstar_cd.contDiffAt
            (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hz⟩)
          have hsmul2 : Δ (fun u ↦ (-1 : ℝ) • fundamentalSolution 2 (u - x_star)) z =
              (-1 : ℝ) * Δ (fun u ↦ fundamentalSolution 2 (u - x_star)) z :=
            laplacian_smul (-1 : ℝ) h2
          rw [show (boundaryGreenCorrector 2 Ω x -
                fun w ↦ fundamentalSolution 2 (w - x_star)) =
              boundaryGreenCorrector 2 Ω x +
                (fun u ↦ (-1 : ℝ) • fundamentalSolution 2 (u - x_star)) from by
            ext u; simp; ring,
            h1.laplacian_add (h2.const_smul (-1 : ℝ)), hsmul2]
          simp [hGstar_harm z hz,
            (harmonicOnNhd_boundaryGreenCorrector hΩ hx.1 z hz).2.self_of_nhds])
        (fun z hz ↦ by
          rw [hΩ.frontier_closure_eq] at hz
          simp only [Pi.sub_apply]
          linarith [(abs_le.mp (h_fr_bound z hz)).2])
        hw
      simp only [Pi.sub_apply] at hmax
      linarith
  refine ⟨x_star, hxstar_not_cl, fun {w} hw ↦ h_wmp w hw, fun {w} hw hwx _ ↦ ?_, fun {w} hw ↦ ?_⟩
  · have h1 := (abs_le.mp (h_wmp w (subset_closure hw))).1
    have hwx_pos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwx)
    have hwxstar_pos : 0 < ‖w - x_star‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxstar_not_cl (h ▸ subset_closure hw))
    rw [fundamentalSolution_two] at h1
    rw [boundaryGreenKernel_eq_sub hx.1 hw hwx.symm, fundamentalSolution_sub_comm x w,
      fundamentalSolution_two, Real.log_div hwxstar_pos.ne' hwx_pos.ne']
    linarith
  · have htri : ‖w - x_star‖ ≤ ‖w - x‖ + ‖x - x_star‖ :=
      norm_sub_le_norm_sub_add_norm_sub w x x_star
    have hxxstar : ‖x - x_star‖ ≤ C_refl * Metric.boundaryDist Ω x := by
      rw [norm_sub_rev, hxstar_x_norm]
      exact hv_le_dx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdx_pos.le)
    linarith

end TauCeti.PDE
