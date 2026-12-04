module

public import PaperLib.Analysis.PDE.SerrinSoap.CollarSlope

import PaperLib.Analysis.EllipticPDE.HalfBallTaylor
import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple
import TauCeti.Analysis.PDE.Perron.Barrier

/-!
# Uniform Serrin Boundary Lipschitz, `C^{1,α}` Collar Lower Bound, and Interior Positivity

This module proves `TauCeti.PDE.exists_serrin_collar_bounds`, establishing uniform quantitative
boundary Lipschitz regularity, `C^{1,α}` inward-normal collar growth `(d₀ / 2) * t ≤ u`, and
uniform interior positivity `min ((d₀ / 2) * d_Ω(x)) c_int ≤ u(x)` for positive solutions of
`|Δu| ≤ L_f`, `Δu ≤ L_f u` on bounded `C^{2,α}` domains with `u = 0` and `|∂_ν u| ≥ d₀` on `∂Ω`,
with all constants depending only on `(d, α, r₀, M_bdry, D_max, L_f, d₀)`.

## Main declarations

* `TauCeti.PDE.exists_serrin_collar_bounds`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

private lemma halfBall_harmonic_comparison {m : ℕ} {R E_k Mf : ℝ}
    (hR : 0 < R) (hE_k : 0 ≤ E_k) (hMf : 0 ≤ Mf)
    {w h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_cont : ContinuousOn w
      (closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m)))
    (hw_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m, ContDiffAt ℝ 2 w y)
    (hw_lap : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m, |Δ w y| ≤ Mf)
    (hh_harm : HarmonicOnNhd h (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m))
    (hh_cont : ContinuousOn h
      (closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m)))
    (hh_fr : EqOn h (clampZero E_k ∘ w)
      (frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m))) :
    ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ HalfSpace m),
      |w y - h y| ≤ E_k + Mf * R ^ 2 := by
  let D₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 R ∩ HalfSpace m
  have hD₀_open : IsOpen D₀ := isOpen_ball.inter (isOpen_sdHalf m)
  obtain ⟨hD₀_cl, hD₀_int, -⟩ := halfBall_geometry (m := m) hR
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ E_k + Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2)
  have hq_cd : ContDiff ℝ 2 q :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  have hΔq : ∀ y, Δ q y = -Mf := fun y ↦ by
    have hq_eq : q =
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ E_k + Mf / (2 * (m + 1 : ℝ)) * R ^ 2) +
        (-(Mf / (2 * (m + 1 : ℝ)))) • (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z‖ ^ 2) := by
      ext z
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hq_eq]
    have hconst : ContDiffAt ℝ 2
        (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ E_k + Mf / (2 * (m + 1 : ℝ)) * R ^ 2) y :=
      contDiffAt_const
    have hns : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z‖ ^ 2) y :=
      (contDiff_id.norm_sq ℝ).contDiffAt
    have hsq : ContDiffAt ℝ 2
        ((-(Mf / (2 * (m + 1 : ℝ)))) • (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z‖ ^ 2)) y :=
      hns.const_smul (-(Mf / (2 * (m + 1 : ℝ))))
    rw [hconst.laplacian_add hsq, congrFun laplacian_const y, Pi.zero_apply, zero_add,
      laplacian_smul _ hns, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, smul_eq_mul]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  have hcomp_D₀ : IsCompact (closure D₀) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R).of_isClosed_subset
      isClosed_closure (hD₀_cl ▸ inter_subset_left)
  have hyD : ∀ {y}, y ∈ interior (closure D₀) → y ∈ D₀ := fun {y} hy ↦ by rwa [hD₀_int] at hy
  have hq_fr : ∀ y ∈ frontier (closure D₀), |w y - h y| ≤ q y := fun y hy ↦ by
    have hy_frD : y ∈ frontier D₀ :=
      ⟨by
        have h1 := hy.1
        rwa [closure_closure] at h1,
       by
        have h2 := hy.2
        rw [hD₀_int] at h2
        rwa [hD₀_open.interior_eq]⟩
    have hyn : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hD₀_cl ▸ frontier_subset_closure hy_frD).1
    rw [hh_fr hy_frD, Function.comp_apply, abs_sub_comm]
    have h1 : |clampZero E_k (w y) - w y| ≤ E_k := abs_clampZero_sub_le hE_k _
    have hyn_nn : 0 ≤ ‖y‖ := norm_nonneg y
    have hdiff_nn : 0 ≤ R ^ 2 - ‖y‖ ^ 2 := by nlinarith only [hyn, hyn_nn]
    have h2 : 0 ≤ Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2) :=
      mul_nonneg (by positivity) hdiff_nn
    dsimp only [q]
    linarith only [h1, h2]
  have h1 : ∀ ⦃y⦄, y ∈ closure D₀ → (w - h) y ≤ q y :=
    TauCeti.le_of_laplacian_le_of_le_frontier hcomp_D₀ (hw_cont.sub hh_cont)
      hq_cd.continuous.continuousOn
      (fun y hy ↦ (hw_cd y (hyD hy)).sub (hh_harm y (hyD hy)).1)
      (fun _ _ ↦ hq_cd.contDiffAt)
      (fun y hy ↦ by
        rw [(hw_cd y (hyD hy)).laplacian_sub (hh_harm y (hyD hy)).1,
          (hh_harm y (hyD hy)).2.self_of_nhds, Pi.zero_apply, sub_zero, hΔq y]
        exact (abs_le.mp (hw_lap y (hyD hy))).1)
      (fun y hy ↦ (le_abs_self _).trans (hq_fr y hy))
  have h2 : ∀ ⦃y⦄, y ∈ closure D₀ → (h - w) y ≤ q y :=
    TauCeti.le_of_laplacian_le_of_le_frontier hcomp_D₀ (hh_cont.sub hw_cont)
      hq_cd.continuous.continuousOn
      (fun y hy ↦ (hh_harm y (hyD hy)).1.sub (hw_cd y (hyD hy)))
      (fun _ _ ↦ hq_cd.contDiffAt)
      (fun y hy ↦ by
        rw [(hh_harm y (hyD hy)).1.laplacian_sub (hw_cd y (hyD hy)),
          (hh_harm y (hyD hy)).2.self_of_nhds, Pi.zero_apply, zero_sub, hΔq y]
        have hhi := (abs_le.mp (hw_lap y (hyD hy))).2
        linarith only [hhi])
      (fun y hy ↦ by
        rw [Pi.sub_apply]
        refine (le_abs_self _).trans ?_
        rw [abs_sub_comm]
        exact hq_fr y hy)
  intro y hy
  have h1y : w y - h y ≤ q y := h1 hy
  have h2y : h y - w y ≤ q y := h2 hy
  have habs : |w y - h y| ≤ q y := abs_le.mpr ⟨by linarith only [h2y], h1y⟩
  refine habs.trans ?_
  have hq_le : Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2) ≤ Mf * R ^ 2 := by
    have hsq_nn := sq_nonneg ‖y‖
    have hsub : R ^ 2 - ‖y‖ ^ 2 ≤ R ^ 2 := by linarith only [hsq_nn]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hdiv : Mf / (2 * (m + 1 : ℝ)) ≤ Mf := div_le_self hMf (by linarith only [hm_nn])
    calc Mf / (2 * (m + 1 : ℝ)) * (R ^ 2 - ‖y‖ ^ 2)
        ≤ Mf / (2 * (m + 1 : ℝ)) * R ^ 2 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ Mf * R ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg R)
  dsimp only [q]
  linarith only [hq_le]

private lemma dyadic_downward_bound {m : ℕ} {r₀ K L₀ r_k : ℝ}
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hrk_pos : 0 < r_k) (hrk_lt_r0 : r_k < r₀)
    (hsk_le_qtr : 2 * K * r_k ^ 2 ≤ r_k / 64)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖)
    (htrap_out : ∀ y ∈ ball 0 r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U)
    {w : EuclideanSpace ℝ (Fin (m + 1))} (hw : w ∈ closure U)
    (hwn : ‖w‖ ≤ 3 / 4 * r_k) (hw0 : w 0 ≤ 2 * K * r_k ^ 2) :
    |v w| ≤ 3 * L₀ * K * r_k ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have hK_nn : 0 ≤ K := zero_le_one.trans hK
  set T : ℝ := 3 * K * r_k ^ 2
  have hT_nonneg : 0 ≤ T := by positivity
  have hT_le : T ≤ 3 / 128 * r_k := by
    dsimp only [T]
    linarith only [hsk_le_qtr]
  have hout : w + T • (-e₀) ∉ U := by
    intro hmem
    have hnorm : ‖w + T • (-e₀)‖ < r_k := by
      calc ‖w + T • (-e₀)‖ ≤ ‖w‖ + ‖T • (-e₀)‖ := norm_add_le _ _
        _ = ‖w‖ + T := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg hT_nonneg, he₀_norm, mul_one]
        _ ≤ 3 / 4 * r_k + 3 / 128 * r_k := add_le_add hwn hT_le
        _ < r_k := by linarith only [hrk_pos]
    have hcoord : (w + T • (-e₀)) 0 < -(K * ‖w + T • (-e₀)‖ ^ 2) := by
      have hc : (w + T • (-e₀)) 0 = w 0 - T := by
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, he₀_zero, sub_eq_add_neg]
      rw [hc]
      have hn_nn := norm_nonneg (w + T • (-e₀))
      have hsq : ‖w + T • (-e₀)‖ ^ 2 < r_k ^ 2 := by nlinarith only [hnorm, hn_nn]
      have hKsq : K * ‖w + T • (-e₀)‖ ^ 2 < K * r_k ^ 2 :=
        mul_lt_mul_of_pos_left hsq (zero_lt_one.trans_le hK)
      dsimp only [T]
      linarith only [hw0, hKsq]
    exact htrap_out _ (mem_ball_zero_iff.mpr (hnorm.trans hrk_lt_r0)) hcoord (subset_closure hmem)
  obtain ⟨t, ht, hfr⟩ := exists_ray_frontier_hit hU_open hT_nonneg hw hout
  have hlip := hv_lip (w + t • (-e₀)) hfr w hw
  have hsub_eq : w - (w + t • (-e₀)) = t • e₀ := by
    rw [smul_neg]
    abel
  have hdist : ‖w - (w + t • (-e₀))‖ = t := by
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg ht.1, he₀_norm, mul_one]
  rw [hdist] at hlip
  refine hlip.trans ?_
  calc L₀ * t ≤ L₀ * T := mul_le_mul_of_nonneg_left ht.2 hL₀
    _ = 3 * L₀ * K * r_k ^ 2 := by
        dsimp only [T]
        ring

private lemma dyadic_harmonic_approx {m : ℕ} {α r₀ K L₀ Mf A r_k β_k : ℝ}
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hMf : 0 ≤ Mf)
    (hrk_pos : 0 < r_k) (hrk_lt_r0 : r_k < r₀)
    (hsk_le_qtr : 2 * K * r_k ^ 2 ≤ r_k / 64)
    (hA_nonneg : 0 ≤ A) (hβk_abs : |β_k| ≤ A)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_cont : ContinuousOn v (closure U)) (hv_cd : ContDiffOn ℝ 2 v U)
    (hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖)
    (hv_lap : ∀ y ∈ U, |Δ v y| ≤ Mf)
    (htrap_in : ∀ y ∈ ball 0 r₀, K * ‖y‖ ^ 2 < y 0 → y ∈ U)
    (htrap_out : ∀ y ∈ ball 0 r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U)
    (hIH : ∀ y ∈ closure U ∩ ball 0 r_k, |v y - β_k * y 0| ≤ A * r_k ^ (1 + α)) :
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    let s_k : ℝ := 2 * K * r_k ^ 2
    ∃ h_k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      (∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
        |(v (y + s_k • e₀) - β_k * (y + s_k • e₀) 0) - h_k y| ≤
          (3 * L₀ + 2 * A) * K * r_k ^ 2 + Mf * r_k ^ 2) ∧
      ∃ δβ : ℝ,
        |δβ| ≤ 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ α ∧
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ((r_k / 2) / 4) ∩ {z | 0 ≤ z 0},
          |h_k y - δβ * y 0| ≤
            (32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2) *
              (A * r_k ^ (1 + α)) / (r_k / 2) ^ 2 * ‖y‖ ^ 2 := by
  intro e₀ s_k
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hs_k_nonneg : 0 ≤ s_k := by positivity
  have hsk_le_qtr' : s_k ≤ r_k / 64 := hsk_le_qtr
  have hR_k_pos : 0 < r_k / 2 := half_pos hrk_pos
  obtain ⟨hD₀_cl, hD₀_int, hD₀_ext⟩ := halfBall_geometry (m := m) hR_k_pos
  have hD₀_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) :=
    isOpen_ball.inter (isOpen_sdHalf m)
  have hcoord_eq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) = coordZeroL m :=
    funext fun z ↦ (coordZeroL_apply m z).symm
  have hcoord_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0) :=
    hcoord_eq ▸ (coordZeroL m).contDiff
  have hshift_sub :
      ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
        y + s_k • e₀ ∈ U ∧ y + s_k • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_k := by
    intro y hy
    rw [hD₀_cl] at hy
    have hyn : ‖y‖ ≤ r_k / 2 := mem_closedBall_zero_iff.mp hy.1
    have hnorm : ‖y + s_k • e₀‖ ≤ 3 / 4 * r_k := by
      calc ‖y + s_k • e₀‖ ≤ ‖y‖ + ‖s_k • e₀‖ := norm_add_le _ _
        _ = ‖y‖ + s_k := by rw [norm_smul, Real.norm_of_nonneg hs_k_nonneg, he₀_norm, mul_one]
        _ ≤ r_k / 2 + r_k / 64 := add_le_add hyn hsk_le_qtr'
        _ ≤ 3 / 4 * r_k := by linarith only [hrk_pos]
    have hball : y + s_k • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_k :=
      mem_ball_zero_iff.mpr (hnorm.trans_lt (by linarith only [hrk_pos]))
    have hin : y + s_k • e₀ ∈ U := by
      refine htrap_in _ (ball_subset_ball hrk_lt_r0.le hball) ?_
      have hcoord : (y + s_k • e₀) 0 = y 0 + s_k := by
        simp [PiLp.add_apply, PiLp.smul_apply, he₀_zero]
      rw [hcoord]
      have hn_nn := norm_nonneg (y + s_k • e₀)
      have hsq : ‖y + s_k • e₀‖ ^ 2 ≤ (3 / 4 * r_k) ^ 2 := by nlinarith only [hnorm, hn_nn]
      have h1 : K * ‖y + s_k • e₀‖ ^ 2 ≤ K * (3 / 4 * r_k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hK_pos.le
      have h1' : K * (3 / 4 * r_k) ^ 2 = 9 / 16 * (K * r_k ^ 2) := by ring
      rw [h1'] at h1
      have hy0 : 0 ≤ y 0 := hy.2
      have hKrk2 : 0 < K * r_k ^ 2 := by positivity
      have hs_eq : s_k = 2 * (K * r_k ^ 2) := by
        dsimp only [s_k]
        ring
      linarith only [h1, hy0, hKrk2, hs_eq]
    exact ⟨hin, hball⟩
  let w_k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ v (y + s_k • e₀) - β_k * (y + s_k • e₀) 0
  set E_k : ℝ := (3 * L₀ + 2 * A) * K * r_k ^ 2
  have hE_k : 0 ≤ E_k := by positivity
  have hw_cont : ContinuousOn w_k
      (closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m)) := by
    have hshift : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y + s_k • e₀ :=
      continuous_id.add continuous_const
    exact (hv_cont.comp hshift.continuousOn fun y hy ↦ subset_closure (hshift_sub y hy).1).sub
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hshift)).continuousOn
  have hw_cd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m,
      ContDiffAt ℝ 2 w_k y := fun y hy ↦ by
    have hshift_at : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z + s_k • e₀) y :=
      contDiffAt_id.add contDiffAt_const
    have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (z + s_k • e₀)) y :=
      (hv_cd.contDiffAt (hU_open.mem_nhds (hshift_sub y (subset_closure hy)).1)).comp y hshift_at
    have h2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) y :=
      contDiffAt_const.mul (hcoord_cd.contDiffAt.comp y hshift_at)
    exact h1.sub h2
  have hw_lap : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m,
      |Δ w_k y| ≤ Mf := fun y hy ↦ by
    have hshift_at : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z + s_k • e₀) y :=
      contDiffAt_id.add contDiffAt_const
    have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ v (z + s_k • e₀)) y :=
      (hv_cd.contDiffAt (hU_open.mem_nhds (hshift_sub y (subset_closure hy)).1)).comp y hshift_at
    have h2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) y :=
      contDiffAt_const.mul (hcoord_cd.contDiffAt.comp y hshift_at)
    have hΔlin : Δ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) y = 0 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ β_k * (z + s_k • e₀) 0) =
          fun z ↦ (β_k • coordZeroL m) z + β_k * s_k := by
        ext z
        simp [PiLp.add_apply, PiLp.smul_apply, he₀_zero, coordZeroL_apply, mul_add]
      rw [heq]
      have hd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (β_k • coordZeroL m) z + β_k * s_k) = fun _ ↦ β_k • coordZeroL m :=
        funext fun _ ↦ ((β_k • coordZeroL m).hasFDerivAt.add_const (β_k * s_k)).fderiv
      rw [TauCeti.laplacian_eq_traceL, hd1, fderiv_const_apply, map_zero]
    have hw_sub : w_k = (fun z ↦ v (z + s_k • e₀)) - (fun z ↦ β_k * (z + s_k • e₀) 0) := rfl
    rw [hw_sub, h1.laplacian_sub h2, hΔlin, sub_zero,
      congrFun (TauCeti.laplacian_comp_add_right v (s_k • e₀)) y]
    exact hv_lap _ (hshift_sub y (subset_closure hy)).1
  have hw_bdd : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      |w_k y| ≤ A * r_k ^ (1 + α) := fun y hy ↦
    hIH _ ⟨subset_closure (hshift_sub y hy).1, (hshift_sub y hy).2⟩
  have hw_flat : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      y 0 = 0 → |w_k y| ≤ E_k := fun y hy hy0 ↦ by
    have hcl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ {z | 0 ≤ z 0} := by
      rwa [hD₀_cl] at hy
    have hyn : ‖y‖ ≤ r_k / 2 := mem_closedBall_zero_iff.mp hcl.1
    have hnorm : ‖y + s_k • e₀‖ ≤ 3 / 4 * r_k := by
      calc ‖y + s_k • e₀‖ ≤ ‖y‖ + ‖s_k • e₀‖ := norm_add_le _ _
        _ = ‖y‖ + s_k := by rw [norm_smul, Real.norm_of_nonneg hs_k_nonneg, he₀_norm, mul_one]
        _ ≤ r_k / 2 + r_k / 64 := add_le_add hyn hsk_le_qtr'
        _ ≤ 3 / 4 * r_k := by linarith only [hrk_pos]
    have hcoord : (y + s_k • e₀) 0 = s_k := by
      simp [PiLp.add_apply, PiLp.smul_apply, hy0, he₀_zero]
    have hv_le := dyadic_downward_bound hK hL₀ hrk_pos hrk_lt_r0 hsk_le_qtr hU_open hv_lip htrap_out
      (subset_closure (hshift_sub y hy).1) hnorm hcoord.le
    calc |w_k y| = |v (y + s_k • e₀) - β_k * s_k| := by simp only [w_k, hcoord]
      _ ≤ |v (y + s_k • e₀)| + |β_k * s_k| := abs_sub _ _
      _ = |v (y + s_k • e₀)| + |β_k| * s_k := by rw [abs_mul, abs_of_nonneg hs_k_nonneg]
      _ ≤ 3 * L₀ * K * r_k ^ 2 + A * (2 * K * r_k ^ 2) := by gcongr
      _ = E_k := by
          dsimp only [E_k]
          ring
  have hD₀_bdd : Bornology.IsBounded
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) :=
    isBounded_ball.subset inter_subset_left
  obtain ⟨h_k, hh_harm, hh_cont, hh_fr⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere
      hD₀_open hD₀_bdd hD₀_ext
      ((continuous_clampZero E_k).comp_continuousOn (hw_cont.mono frontier_subset_closure))
  have hh_bdd : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      |h_k y| ≤ A * r_k ^ (1 + α) :=
    TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2)).of_isClosed_subset
        isClosed_closure (by
          rw [hD₀_cl]
          exact inter_subset_left))
      hh_cont (by rwa [hD₀_int]) fun y hy ↦ by
        have hy_frD : y ∈ frontier (ball 0 (r_k / 2) ∩ HalfSpace m) :=
          ⟨by
            have h1 := hy.1
            rwa [closure_closure] at h1,
           by
            have h2 := hy.2
            rw [hD₀_int] at h2
            rwa [hD₀_open.interior_eq]⟩
        rw [hh_fr hy_frD]
        exact (abs_clampZero_le hE_k _).trans (hw_bdd y (frontier_subset_closure hy_frD))
  have hwh_diff : ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m),
      |w_k y - h_k y| ≤ E_k + Mf * r_k ^ 2 := fun y hy ↦
    (halfBall_harmonic_comparison hR_k_pos hE_k hMf hw_cont hw_cd hw_lap hh_harm hh_cont
      hh_fr y hy).trans (by
      have hsq : (r_k / 2) ^ 2 ≤ r_k ^ 2 := by nlinarith only [hrk_pos]
      gcongr)
  have hh_zero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2),
      y 0 = 0 → h_k y = 0 := fun y hy hy0 ↦ by
    have hy_cl :
        y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) := by
      rw [hD₀_cl]
      exact ⟨hy, hy0.ge⟩
    have hy_fr :
        y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ HalfSpace m) := by
      refine ⟨hy_cl, ?_⟩
      rw [hD₀_open.interior_eq]
      exact fun hmem ↦ (mem_sdHalf.mp hmem.2).ne' hy0
    rw [hh_fr hy_fr]
    exact clampZero_eq_zero_of_abs_le (hw_flat y hy_cl hy0)
  have hh_cont' : ContinuousOn h_k
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ {y | 0 ≤ y 0}) := by
    rwa [← hD₀_cl]
  have hh_bdd' : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r_k / 2) ∩ {y | 0 ≤ y 0},
      |h_k y| ≤ A * r_k ^ (1 + α) := fun y hy ↦ hh_bdd y (by rwa [hD₀_cl])
  obtain ⟨δβ, hδβ_abs, hδβ_tay⟩ := halfBall_harmonic_quadratic_taylor hR_k_pos
    (mul_nonneg hA_nonneg (Real.rpow_nonneg hrk_pos.le _)) hh_harm hh_cont' hh_zero hh_bdd'
  have hδβ_le : |δβ| ≤ 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ α := by
    refine hδβ_abs.trans_eq ?_
    have hrpow : r_k ^ (1 + α) / r_k = r_k ^ α := by
      rw [Real.rpow_add hrk_pos, Real.rpow_one, mul_div_cancel_left₀ _ hrk_pos.ne']
    calc 2 * (2 ^ (m + 1) * (m + 1 : ℝ)) * (A * r_k ^ (1 + α)) / (r_k / 2)
        = 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * (r_k ^ (1 + α) / r_k) := by ring
      _ = 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ α := by rw [hrpow]
  exact ⟨h_k, hwh_diff, δβ, hδβ_le, hδβ_tay⟩

private lemma dyadic_boundary_step {m : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {r₀ K L₀ Mf θ rStar A r_k β_k : ℝ}
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hMf : 0 ≤ Mf)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 32)
    (hrk_pos : 0 < r_k) (hrk_le_rstar : r_k ≤ rStar) (hrstar_le_r0 : rStar ≤ r₀ / 2)
    (hrstar_le1 : rStar ≤ 1) (hKrstar : 4 * K * rStar ≤ θ)
    (hA_nonneg : 0 ≤ A) (hβk_abs : |β_k| ≤ A)
    (hθ_quad : 16 * (32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2) *
      θ ^ (1 - α) ≤ 1 / 4)
    (hA_step : (2 + 4 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ)))) * K * rStar ^ (1 - α) /
      θ ^ (1 + α) ≤ 1 / 4)
    (hLM_step : (3 * L₀ * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α) ≤ (1 / 4) * A)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv_cont : ContinuousOn v (closure U)) (hv_cd : ContDiffOn ℝ 2 v U)
    (hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L₀ * ‖y - z'‖)
    (hv_lap : ∀ y ∈ U, |Δ v y| ≤ Mf)
    (htrap_cl : ∀ y ∈ ball 0 r₀, y ∈ closure U → -(K * ‖y‖ ^ 2) ≤ y 0)
    (htrap_in : ∀ y ∈ ball 0 r₀, K * ‖y‖ ^ 2 < y 0 → y ∈ U)
    (htrap_out : ∀ y ∈ ball 0 r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U)
    (hIH : ∀ y ∈ closure U ∩ ball 0 r_k, |v y - β_k * y 0| ≤ A * r_k ^ (1 + α)) :
    ∃ δβ : ℝ,
      |δβ| ≤ 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * A * r_k ^ α ∧
      ∀ y ∈ closure U ∩ ball 0 (θ * r_k),
        |v y - (β_k + δβ) * y 0| ≤ A * (θ * r_k) ^ (1 + α) := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have hK_nn : 0 ≤ K := zero_le_one.trans hK
  set C_grad : ℝ := 2 * (2 ^ (m + 1) * (m + 1 : ℝ))
  set C_quad : ℝ := 32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2
  set s_k : ℝ := 2 * K * r_k ^ 2
  set R_k : ℝ := r_k / 2
  set E_k : ℝ := (3 * L₀ + 2 * A) * K * r_k ^ 2
  have hs_k_nonneg : 0 ≤ s_k := by positivity
  have hR_k_pos : 0 < R_k := half_pos hrk_pos
  have hr₀_pos : 0 < r₀ := by linarith only [hrk_pos, hrk_le_rstar, hrstar_le_r0]
  have hrk_lt_r0 : r_k < r₀ := by linarith only [hrk_le_rstar, hrstar_le_r0, hr₀_pos]
  have h4Krk : 4 * K * r_k ≤ θ :=
    (mul_le_mul_of_nonneg_left hrk_le_rstar (by positivity)).trans hKrstar
  have h2Krk : 2 * K * r_k ≤ θ / 2 := by linarith only [h4Krk]
  have hsk_le : s_k ≤ (θ / 2) * r_k := by
    have hmul := mul_le_mul_of_nonneg_right h2Krk hrk_pos.le
    calc s_k = (2 * K * r_k) * r_k := by
          dsimp only [s_k]
          ring
      _ ≤ (θ / 2) * r_k := hmul
  have hsk_le_qtr : 2 * K * r_k ^ 2 ≤ r_k / 64 := by
    have hθ_half : (θ / 2) * r_k ≤ r_k / 64 := by
      have h1 : θ / 2 ≤ 1 / 64 := by linarith only [hθ_le]
      calc (θ / 2) * r_k ≤ (1 / 64) * r_k := mul_le_mul_of_nonneg_right h1 hrk_pos.le
        _ = r_k / 64 := by ring
    exact hsk_le.trans hθ_half
  obtain ⟨hD₀_cl, -, -⟩ := halfBall_geometry (m := m) hR_k_pos
  obtain ⟨h_k, hwh_diff, δβ, hδβ_le, hδβ_tay⟩ := dyadic_harmonic_approx hK hL₀ hMf hrk_pos
    hrk_lt_r0 hsk_le_qtr hA_nonneg hβk_abs hU_open hv_cont hv_cd hv_lip hv_lap htrap_in htrap_out
    hIH
  have hrk2_eq : r_k ^ 2 = (r_k ^ (1 - α) / θ ^ (1 + α)) * (θ * r_k) ^ (1 + α) := by
    rw [Real.mul_rpow hθ_pos.le hrk_pos.le]
    have hθ_ne : θ ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hθ_pos _).ne'
    have h1 : r_k ^ (1 - α) / θ ^ (1 + α) * (θ ^ (1 + α) * r_k ^ (1 + α)) =
        r_k ^ (1 - α) * r_k ^ (1 + α) := by field_simp [hθ_ne]
    have hexp_sum : (1 - α) + (1 + α) = 2 := by ring
    rw [h1, ← Real.rpow_add hrk_pos, hexp_sum, Real.rpow_two]
  have hrk_pow_mono : r_k ^ (1 - α) ≤ rStar ^ (1 - α) :=
    Real.rpow_le_rpow hrk_pos.le hrk_le_rstar (sub_nonneg.mpr hα₁.le)
  have hrem_bound : ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 ≤
      (1 / 2) * A * (θ * r_k) ^ (1 + α) := by
    rw [hrk2_eq]
    have h1 : (3 * L₀ * K + Mf) * (r_k ^ (1 - α) / θ ^ (1 + α)) ≤ (1 / 4) * A := by
      calc (3 * L₀ * K + Mf) * (r_k ^ (1 - α) / θ ^ (1 + α))
          ≤ (3 * L₀ * K + Mf) * (rStar ^ (1 - α) / θ ^ (1 + α)) := by gcongr
        _ = (3 * L₀ * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α) := by ring
        _ ≤ (1 / 4) * A := hLM_step
    have h2 : (2 + 4 * C_grad) * K * A * (r_k ^ (1 - α) / θ ^ (1 + α)) ≤ (1 / 4) * A := by
      calc (2 + 4 * C_grad) * K * A * (r_k ^ (1 - α) / θ ^ (1 + α))
          = ((2 + 4 * C_grad) * K * r_k ^ (1 - α) / θ ^ (1 + α)) * A := by ring
        _ ≤ ((2 + 4 * C_grad) * K * rStar ^ (1 - α) / θ ^ (1 + α)) * A := by gcongr
        _ ≤ (1 / 4) * A := mul_le_mul_of_nonneg_right hA_step hA_nonneg
    have hsum_id : ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
        (r_k ^ (1 - α) / θ ^ (1 + α)) =
        (3 * L₀ * K + Mf) * (r_k ^ (1 - α) / θ ^ (1 + α)) +
          (2 + 4 * C_grad) * K * A * (r_k ^ (1 - α) / θ ^ (1 + α)) := add_mul _ _ _
    have h3 : ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
        (r_k ^ (1 - α) / θ ^ (1 + α)) ≤ (1 / 2) * A := by linarith only [h1, h2, hsum_id]
    calc ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
          (r_k ^ (1 - α) / θ ^ (1 + α) * (θ * r_k) ^ (1 + α))
        = (((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) *
            (r_k ^ (1 - α) / θ ^ (1 + α))) * (θ * r_k) ^ (1 + α) := by ring
      _ ≤ (1 / 2) * A * (θ * r_k) ^ (1 + α) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (mul_nonneg hθ_pos.le hrk_pos.le) _)
  refine ⟨δβ, hδβ_le, fun y ⟨hy_cl, hy_ball⟩ ↦ ?_⟩
  have hyn : ‖y‖ < θ * r_k := mem_ball_zero_iff.mp hy_ball
  by_cases hy_ge : s_k ≤ y 0
  · let y' : EuclideanSpace ℝ (Fin (m + 1)) := y - s_k • e₀
    have hy'0 : 0 ≤ y' 0 := by
      simp only [y', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one]
      linarith only [hy_ge]
    have hy'n : ‖y'‖ ≤ 2 * θ * r_k := by
      have hθrk_pos : 0 ≤ θ * r_k := mul_nonneg hθ_pos.le hrk_pos.le
      calc ‖y'‖ ≤ ‖y‖ + ‖s_k • e₀‖ := norm_sub_le _ _
        _ = ‖y‖ + s_k := by rw [norm_smul, Real.norm_of_nonneg hs_k_nonneg, he₀_norm, mul_one]
        _ ≤ θ * r_k + (θ / 2) * r_k := add_le_add hyn.le hsk_le
        _ = (3 / 2) * (θ * r_k) := by ring
        _ ≤ 2 * (θ * r_k) := by linarith only [hθrk_pos]
        _ = 2 * θ * r_k := by ring
    have hy'_ball : y' ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (R_k / 4) := by
      rw [mem_ball_zero_iff]
      have h2θ : 2 * θ * r_k < (r_k / 2) / 4 := by
        have h1 : 2 * θ < 1 / 8 := by linarith only [hθ_le]
        calc 2 * θ * r_k < (1 / 8) * r_k := mul_lt_mul_of_pos_right h1 hrk_pos
          _ = (r_k / 2) / 4 := by ring
      exact hy'n.trans_lt h2θ
    have hy'_clD : y' ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_k ∩ HalfSpace m) := by
      rw [hD₀_cl]
      exact ⟨ball_subset_closedBall (ball_subset_ball (by linarith only [hR_k_pos]) hy'_ball), hy'0⟩
    let w_y' : ℝ := v (y' + s_k • e₀) - β_k * (y' + s_k • e₀) 0
    have hsplit : v y - (β_k + δβ) * y 0 =
        (w_y' - h_k y') + (h_k y' - δβ * y' 0) - δβ * s_k := by
      have hy_eq : y' + s_k • e₀ = y := sub_add_cancel y (s_k • e₀)
      have hy'0_eq : y' 0 = y 0 - s_k := by
        simp [y', PiLp.sub_apply, PiLp.smul_apply, he₀_zero]
      simp only [w_y', hy_eq, hy'0_eq]
      ring
    have ht1 : |w_y' - h_k y'| ≤ E_k + Mf * r_k ^ 2 := hwh_diff y' hy'_clD
    have ht2 : |h_k y' - δβ * y' 0| ≤ (1 / 4) * A * (θ * r_k) ^ (1 + α) := by
      have hraw := hδβ_tay y' ⟨hy'_ball, hy'0⟩
      have hsq : ‖y'‖ ^ 2 ≤ (2 * θ * r_k) ^ 2 := by gcongr
      have hcalc : C_quad * (A * r_k ^ (1 + α)) / R_k ^ 2 * ‖y'‖ ^ 2 ≤
          (16 * C_quad * θ ^ (1 - α)) * A * (θ * r_k) ^ (1 + α) := by
        have h1 : C_quad * (A * r_k ^ (1 + α)) / R_k ^ 2 * ‖y'‖ ^ 2 ≤
            C_quad * (A * r_k ^ (1 + α)) / R_k ^ 2 * (2 * θ * r_k) ^ 2 := by gcongr
        refine h1.trans_eq ?_
        rw [Real.mul_rpow hθ_pos.le hrk_pos.le]
        have hθ2 : θ ^ (2 : ℝ) = θ ^ (1 - α) * θ ^ (1 + α) := by
          rw [← Real.rpow_add hθ_pos]
          congr 1
          ring
        have hsq_exp : (2 * θ * r_k) ^ 2 = 4 * θ ^ (2 : ℝ) * r_k ^ 2 := by
          rw [Real.rpow_two]
          ring
        rw [hsq_exp, hθ2]
        dsimp only [R_k]
        field_simp [hrk_pos.ne']
        ring
      refine hraw.trans (hcalc.trans ?_)
      have hA_rpow : 0 ≤ A * (θ * r_k) ^ (1 + α) :=
        mul_nonneg hA_nonneg (Real.rpow_nonneg (mul_nonneg hθ_pos.le hrk_pos.le) _)
      calc (16 * C_quad * θ ^ (1 - α)) * A * (θ * r_k) ^ (1 + α)
          = (16 * C_quad * θ ^ (1 - α)) * (A * (θ * r_k) ^ (1 + α)) := by ring
        _ ≤ (1 / 4) * (A * (θ * r_k) ^ (1 + α)) :=
            mul_le_mul_of_nonneg_right hθ_quad hA_rpow
        _ = (1 / 4) * A * (θ * r_k) ^ (1 + α) := by ring
    have ht3 : |δβ * s_k| ≤ 4 * C_grad * K * A * r_k ^ 2 := by
      rw [abs_mul, abs_of_nonneg hs_k_nonneg]
      have hrk_α : r_k ^ α ≤ 1 :=
        Real.rpow_le_one hrk_pos.le (hrk_le_rstar.trans hrstar_le1) hα₀.le
      calc |δβ| * s_k ≤ (2 * C_grad * A * r_k ^ α) * (2 * K * r_k ^ 2) :=
            mul_le_mul_of_nonneg_right hδβ_le hs_k_nonneg
        _ ≤ (2 * C_grad * A * 1) * (2 * K * r_k ^ 2) := by gcongr
        _ = 4 * C_grad * K * A * r_k ^ 2 := by ring
    have htri : |v y - (β_k + δβ) * y 0| ≤
        |w_y' - h_k y'| + |h_k y' - δβ * y' 0| + |δβ * s_k| := by
      rw [hsplit]
      have ha1 := abs_sub ((w_y' - h_k y') + (h_k y' - δβ * y' 0)) (δβ * s_k)
      have ha2 := abs_add_le (w_y' - h_k y') (h_k y' - δβ * y' 0)
      linarith only [ha1, ha2]
    have h13 : (E_k + Mf * r_k ^ 2) + 4 * C_grad * K * A * r_k ^ 2 =
        ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 := by
      dsimp only [E_k]
      ring
    have hA_rpow : 0 ≤ A * (θ * r_k) ^ (1 + α) :=
      mul_nonneg hA_nonneg (Real.rpow_nonneg (mul_nonneg hθ_pos.le hrk_pos.le) _)
    have hsum13 : |w_y' - h_k y'| + |δβ * s_k| ≤ (1 / 2) * A * (θ * r_k) ^ (1 + α) := by
      calc |w_y' - h_k y'| + |δβ * s_k|
          ≤ (E_k + Mf * r_k ^ 2) + 4 * C_grad * K * A * r_k ^ 2 := add_le_add ht1 ht3
        _ = ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 := h13
        _ ≤ (1 / 2) * A * (θ * r_k) ^ (1 + α) := hrem_bound
    linarith only [htri, hsum13, ht2, hA_rpow]
  · push Not at hy_ge
    have hθ_34 : θ * r_k ≤ 3 / 4 * r_k := by
      have h1 : θ ≤ 3 / 4 := by linarith only [hθ_le]
      exact mul_le_mul_of_nonneg_right h1 hrk_pos.le
    have hyn_small : ‖y‖ ≤ 3 / 4 * r_k := hyn.le.trans hθ_34
    have hv_le : |v y| ≤ 3 * L₀ * K * r_k ^ 2 :=
      dyadic_downward_bound hK hL₀ hrk_pos hrk_lt_r0 hsk_le_qtr hU_open hv_lip htrap_out
        hy_cl hyn_small hy_ge.le
    have hy0_abs : |y 0| ≤ 2 * K * r_k ^ 2 := by
      have hyn_rk : ‖y‖ ≤ r_k := hyn_small.trans (by linarith only [hrk_pos])
      have hy_r0 : ‖y‖ < r₀ := hyn_rk.trans_lt hrk_lt_r0
      have hlo : -(K * ‖y‖ ^ 2) ≤ y 0 := htrap_cl y (mem_ball_zero_iff.mpr hy_r0) hy_cl
      have hsq : ‖y‖ ^ 2 ≤ r_k ^ 2 := by gcongr
      have hKsq : K * ‖y‖ ^ 2 ≤ K * r_k ^ 2 := mul_le_mul_of_nonneg_left hsq hK_nn
      have hKrk2 : 0 ≤ K * r_k ^ 2 := mul_nonneg hK_nn (sq_nonneg r_k)
      have hy_hi : y 0 < 2 * (K * r_k ^ 2) := by
        dsimp only [s_k] at hy_ge
        linarith only [hy_ge]
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [hlo, hKsq, hKrk2]
      · linarith only [hy_hi]
    have hrk_α : r_k ^ α ≤ 1 :=
      Real.rpow_le_one hrk_pos.le (hrk_le_rstar.trans hrstar_le1) hα₀.le
    have hβ_next : |β_k + δβ| ≤ (1 + 2 * C_grad) * A := by
      calc |β_k + δβ| ≤ |β_k| + |δβ| := abs_add_le _ _
        _ ≤ A + 2 * C_grad * A * r_k ^ α := add_le_add hβk_abs hδβ_le
        _ ≤ A + 2 * C_grad * A * 1 := by gcongr
        _ = (1 + 2 * C_grad) * A := by ring
    calc |v y - (β_k + δβ) * y 0|
        ≤ |v y| + |β_k + δβ| * |y 0| := by
            rw [← abs_mul]
            exact abs_sub _ _
      _ ≤ 3 * L₀ * K * r_k ^ 2 + ((1 + 2 * C_grad) * A) * (2 * K * r_k ^ 2) :=
          add_le_add hv_le (mul_le_mul hβ_next hy0_abs (abs_nonneg _) (by positivity))
      _ ≤ ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 := by
          have hMf_nn : 0 ≤ Mf * r_k ^ 2 := by positivity
          have hid : 3 * L₀ * K * r_k ^ 2 + ((1 + 2 * C_grad) * A) * (2 * K * r_k ^ 2) +
              Mf * r_k ^ 2 =
              ((3 * L₀ * K + Mf) + (2 + 4 * C_grad) * K * A) * r_k ^ 2 := by ring
          linarith only [hMf_nn, hid]
      _ ≤ (1 / 2) * A * (θ * r_k) ^ (1 + α) := hrem_bound
      _ ≤ A * (θ * r_k) ^ (1 + α) := by
          have hA_rpow : 0 ≤ A * (θ * r_k) ^ (1 + α) := by positivity
          linarith only [hA_rpow]

private lemma serrin_c1alpha_collar_ray {m : ℕ}
    {α r₀ M_bdry r_ball L_f d₀ L_bdry K θ rStar A C_dec r_col : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr_ball : 0 < r_ball) (hL_bdry : 0 < L_bdry)
    (hK_ge1 : 1 ≤ K) (hM_le_K : M_bdry ≤ K)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 32) (hθ_lt1 : θ < 1)
    (hrstar_pos : 0 < rStar) (hrstar_le_r0 : rStar ≤ r₀ / 2)
    (hrstar_le1 : rStar ≤ 1) (hKrstar : 4 * K * rStar ≤ θ)
    (hA_pos : 0 < A) (hL₀A : L_bdry / rStar ^ α ≤ A)
    (hθ_quad : 16 * (32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2) *
      θ ^ (1 - α) ≤ 1 / 4)
    (hrstar_geom : 2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) * rStar ^ α / (1 - θ ^ α) ≤ 1)
    (hA_step : (2 + 4 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ)))) * K * rStar ^ (1 - α) /
      θ ^ (1 + α) ≤ 1 / 4)
    (hLM_step : (3 * L_bdry * K + (L_f + 1)) * rStar ^ (1 - α) / θ ^ (1 + α) ≤ (1 / 4) * A)
    (hC_dec_pos : 0 < C_dec)
    (hC_dec_left : A / θ ^ (1 + α) +
      (2 * (2 * (2 ^ (m + 1) * (m + 1 : ℝ))) / (1 - θ ^ α)) * A / θ ^ α ≤ C_dec)
    (hC_dec_right : (L_bdry + A) / rStar ^ α ≤ C_dec)
    (h2r_col_lt : 2 * r_col < r_ball)
    (hr_col_dec : r_col ≤ (d₀ / (2 * C_dec)) ^ (α⁻¹))
    (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {ν_z ν_in z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ frontier Ω)
    (hν_z : HasOutwardUnitNormalAt Ω ν_z z)
    (hν_in_u : ‖ν_in‖ = 1) (hν_eq : ν_z = -ν_in)
    (htrap_cl_M : ∀ x ∈ ball z r₀, x ∈ closure Ω → -(M_bdry * ‖x - z‖ ^ 2) ≤ ⟪x - z, ν_in⟫_ℝ)
    (htrap_in_M : ∀ x ∈ ball z r₀, M_bdry * ‖x - z‖ ^ 2 < ⟪x - z, ν_in⟫_ℝ → x ∈ Ω)
    (hballs_in : ∀ r ∈ Ioc (0 : ℝ) r_ball, ball (z + r • ν_in) r ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hu_lap_abs : ∀ x ∈ Ω, |Δ u x| ≤ L_f)
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hu_zero : ∀ w ∈ frontier Ω, u w = 0)
    (hu_slope_z : d₀ ≤ |⟪gradient u z, ν_z⟫_ℝ|)
    (hlip_pt : ∀ z' ∈ frontier Ω, ∀ x ∈ closure Ω, |u x| ≤ L_bdry * ‖x - z'‖) :
    ∀ t ∈ Icc (0 : ℝ) r_col, (d₀ / 2) * t ≤ u (z - t • ν_z) := by
  set Mf : ℝ := L_f + 1
  have hMf_pos : 0 < Mf := by positivity
  set C_grad : ℝ := 2 * (2 ^ (m + 1) * (m + 1 : ℝ))
  have hθα_lt1 : θ ^ α < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 hα₀
  have h1mθα : 0 < 1 - θ ^ α := sub_pos.mpr hθα_lt1
  have hu_cont : ContinuousOn u (closure Ω) :=
    fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
  have hu_cd_on : ContDiffOn ℝ 2 u Ω :=
    fun x hx ↦ (hu_cd x (subset_closure hx)).contDiffWithinAt
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Q : E ≃ₗᵢ[ℝ] E := householderFrame ν_in hν_in_u
  have hQ0 : ∀ y : E, ⟪Q y, ν_in⟫_ℝ = y 0 := inner_householderFrame_single_zero ν_in hν_in_u
  let T : E → E := fun y ↦ z + Q y
  have hT_cont : Continuous T := continuous_const.add Q.continuous
  let Tinv : E → E := fun x ↦ Q.symm (x - z)
  have hT_left : Function.LeftInverse Tinv T := fun y ↦ by simp [T, Tinv]
  have hT_right : Function.RightInverse Tinv T := fun x ↦ by simp [T, Tinv]
  let hHomeo : E ≃ₜ E :=
    { toFun := T
      invFun := Tinv
      left_inv := hT_left
      right_inv := hT_right
      continuous_toFun := hT_cont
      continuous_invFun := Q.symm.continuous.comp (continuous_id.sub continuous_const) }
  let U : Set E := T ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage hT_cont
  have hU_cl : closure U = T ⁻¹' closure Ω := (hHomeo.preimage_closure Ω).symm
  have hU_fr : frontier U = T ⁻¹' frontier Ω := (hHomeo.preimage_frontier Ω).symm
  let v : E → ℝ := fun y ↦ u (T y)
  have hv_cont : ContinuousOn v (closure U) :=
    hu_cont.comp hT_cont.continuousOn (fun y hy ↦ by rwa [hU_cl] at hy)
  have hv_cd : ContDiffOn ℝ 2 v U :=
    hu_cd_on.comp (contDiff_const.add Q.toContinuousLinearEquiv.contDiff).contDiffOn
      (fun _ hy ↦ hy)
  have hv_lip : ∀ z' ∈ frontier U, ∀ y ∈ closure U, |v y| ≤ L_bdry * ‖y - z'‖ :=
    fun z' hz' y hy ↦ by
      have h1 := hlip_pt (T z') (by rwa [hU_fr] at hz') (T y) (by rwa [hU_cl] at hy)
      have hdist : ‖T y - T z'‖ = ‖y - z'‖ := by
        simp only [T, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
      rwa [hdist] at h1
  have hv_lap : ∀ y ∈ U, |Δ v y| ≤ Mf := fun y hy ↦ by
    have hv_eq : v = (fun x ↦ u (x + z)) ∘ Q := by
      ext w
      simp only [v, T, Function.comp_apply, add_comm]
    have hTz : Q y + z = T y := by
      dsimp only [T]
      abel
    rw [hv_eq, congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right Q _) y,
      Function.comp_apply, congrFun (TauCeti.laplacian_comp_add_right u z) (Q y), hTz]
    have h := hu_lap_abs (T y) hy
    have hMf_eq : Mf = L_f + 1 := rfl
    linarith only [h, hMf_eq]
  have htrap_cl : ∀ y ∈ ball (0 : E) r₀, y ∈ closure U → -(K * ‖y‖ ^ 2) ≤ y 0 :=
    fun y hy hycl ↦ by
      have hTb : T y ∈ ball z r₀ := by
        rw [mem_ball, dist_eq_norm]
        have hd : T y - z = Q y := add_sub_cancel_left z (Q y)
        rw [hd, LinearIsometryEquiv.norm_map]
        exact mem_ball_zero_iff.mp hy
      have h1 := htrap_cl_M (T y) hTb (by rwa [hU_cl] at hycl)
      have h2 : ⟪T y - z, ν_in⟫_ℝ = y 0 := by
        dsimp only [T]
        rw [add_sub_cancel_left, hQ0 y]
      have h3 : ‖T y - z‖ = ‖y‖ := by
        dsimp only [T]
        rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
      rw [h2, h3] at h1
      have hMK := mul_le_mul_of_nonneg_right hM_le_K (sq_nonneg ‖y‖)
      linarith only [h1, hMK]
  have htrap_in : ∀ y ∈ ball (0 : E) r₀, K * ‖y‖ ^ 2 < y 0 → y ∈ U := fun y hy hlt ↦ by
    have hTb : T y ∈ ball z r₀ := by
      rw [mem_ball, dist_eq_norm]
      have hd : T y - z = Q y := add_sub_cancel_left z (Q y)
      rw [hd, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.mp hy
    apply htrap_in_M (T y) hTb
    have h2 : ⟪T y - z, ν_in⟫_ℝ = y 0 := by
      dsimp only [T]
      rw [add_sub_cancel_left, hQ0 y]
    have h3 : ‖T y - z‖ = ‖y‖ := by
      dsimp only [T]
      rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    rw [h2, h3]
    have hMK := mul_le_mul_of_nonneg_right hM_le_K (sq_nonneg ‖y‖)
    exact hMK.trans_lt hlt
  have htrap_out : ∀ y ∈ ball (0 : E) r₀, y 0 < -(K * ‖y‖ ^ 2) → y ∉ closure U :=
    fun y hy hlt hycl ↦ not_le_of_gt hlt (htrap_cl y hy hycl)
  let rseq : ℕ → ℝ := fun k ↦ rStar * θ ^ k
  have hrseq_pos : ∀ k, 0 < rseq k := fun k ↦ mul_pos hrstar_pos (pow_pos hθ_pos k)
  have hrseq_le : ∀ k, rseq k ≤ rStar := fun k ↦
    mul_le_of_le_one_right hrstar_pos.le (pow_le_one₀ hθ_pos.le hθ_lt1.le)
  have hrseq_succ : ∀ k, rseq (k + 1) = θ * rseq k := fun k ↦ by
    dsimp only [rseq]
    rw [pow_succ]
    ring
  let Inv : ℕ → ℝ → Prop := fun k b ↦
    |b| ≤ 2 * C_grad * A * rStar ^ α * ∑ j ∈ Finset.range k, (θ ^ α) ^ j ∧
    ∀ y ∈ closure U ∩ ball 0 (rseq k), |v y - b * y 0| ≤ A * (rseq k) ^ (1 + α)
  have hgeom_sum_le : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (θ ^ α) ^ j ≤ 1 / (1 - θ ^ α) := fun k ↦ by
    rw [geom_sum_eq hθα_lt1.ne]
    have h1 : 0 ≤ (θ ^ α) ^ k := pow_nonneg (Real.rpow_nonneg hθ_pos.le _) k
    have hfrac : ((θ ^ α) ^ k - 1) / (θ ^ α - 1) = (1 - (θ ^ α) ^ k) / (1 - θ ^ α) := by
      field_simp [h1mθα.ne', sub_ne_zero.mpr hθα_lt1.ne]
      ring
    rw [hfrac]
    exact div_le_div_of_nonneg_right (by linarith only [h1]) h1mθα.le
  have hInv_abs_A : ∀ {k b}, Inv k b → |b| ≤ A := fun {k b} hb ↦ by
    calc |b| ≤ 2 * C_grad * A * rStar ^ α * (1 / (1 - θ ^ α)) :=
          hb.1.trans (mul_le_mul_of_nonneg_left (hgeom_sum_le k) (by positivity))
      _ = (2 * C_grad * rStar ^ α / (1 - θ ^ α)) * A := by ring
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hrstar_geom hA_pos.le
      _ = A := one_mul A
  have hInv0 : Inv 0 0 := by
    refine ⟨by simp, fun y ⟨hy_cl, hy_ball⟩ ↦ ?_⟩
    rw [zero_mul, sub_zero]
    have h0_fr : (0 : E) ∈ frontier U := by
      rw [hU_fr]
      simpa only [mem_preimage, T, map_zero, add_zero] using hz
    have hlip := hv_lip 0 h0_fr y hy_cl
    rw [sub_zero] at hlip
    have hyn : ‖y‖ ≤ rStar := by
      have hb := mem_ball_zero_iff.mp hy_ball
      simpa only [rseq, pow_zero, mul_one] using hb.le
    calc |v y| ≤ L_bdry * ‖y‖ := hlip
      _ ≤ L_bdry * rStar := mul_le_mul_of_nonneg_left hyn hL_bdry.le
      _ = (L_bdry / rStar ^ α) * rStar ^ (1 + α) := by
          rw [Real.rpow_add hrstar_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hrstar_pos _).ne']
      _ ≤ A * (rseq 0) ^ (1 + α) := by
          simp only [rseq, pow_zero, mul_one]
          exact mul_le_mul_of_nonneg_right hL₀A (Real.rpow_nonneg hrstar_pos.le _)
  have hstep : ∀ k (p : {b : ℝ // Inv k b}),
      ∃ b' : {b : ℝ // Inv (k + 1) b},
        dist p.1 b'.1 ≤ 2 * C_grad * A * rStar ^ α * (θ ^ α) ^ k := fun k ⟨b, hb⟩ ↦ by
    obtain ⟨δβ, hδβ_le, hdecay⟩ := dyadic_boundary_step hα₀ hα₁ hK_ge1 hL_bdry.le hMf_pos.le
      hθ_pos hθ_le (hrseq_pos k) (hrseq_le k) hrstar_le_r0 hrstar_le1 hKrstar hA_pos.le
      (hInv_abs_A hb) hθ_quad hA_step hLM_step hU_open hv_cont hv_cd hv_lip hv_lap
      htrap_cl htrap_in htrap_out hb.2
    have hrk_pow : (rseq k) ^ α = rStar ^ α * (θ ^ α) ^ k := by
      dsimp only [rseq]
      rw [Real.mul_rpow hrstar_pos.le (pow_nonneg hθ_pos.le k),
        ← Real.rpow_natCast θ k, ← Real.rpow_mul hθ_pos.le, mul_comm (k : ℝ) α,
        Real.rpow_mul hθ_pos.le, Real.rpow_natCast]
    have hδβ_geom : |δβ| ≤ 2 * C_grad * A * rStar ^ α * (θ ^ α) ^ k := by
      rw [hrk_pow] at hδβ_le
      exact hδβ_le.trans_eq (by ring)
    have hb'_inv : Inv (k + 1) (b + δβ) := by
      refine ⟨?_, by rwa [hrseq_succ k]⟩
      rw [Finset.sum_range_succ, mul_add]
      exact (abs_add_le b δβ).trans (add_le_add hb.1 hδβ_geom)
    refine ⟨⟨b + δβ, hb'_inv⟩, ?_⟩
    have hdiff_b : b - (b + δβ) = -δβ := by ring
    rw [Real.dist_eq, hdiff_b, abs_neg]
    exact hδβ_geom
  let seq : (k : ℕ) → {b : ℝ // Inv k b} := fun k ↦
    Nat.rec ⟨0, hInv0⟩ (fun j prev ↦ Classical.choose (hstep j prev)) k
  let βseq : ℕ → ℝ := fun k ↦ (seq k).1
  have hβ_diff : ∀ k, dist (βseq k) (βseq (k + 1)) ≤
      (2 * C_grad * A * rStar ^ α) * (θ ^ α) ^ k := fun k ↦
    Classical.choose_spec (hstep k (seq k))
  have hcauchy : CauchySeq βseq :=
    cauchySeq_of_le_geometric (θ ^ α) (2 * C_grad * A * rStar ^ α) hθα_lt1 hβ_diff
  obtain ⟨β, hβ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hβ_abs : |β| ≤ A :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hβ_lim)
      (Eventually.of_forall fun k ↦ hInv_abs_A (seq k).2)
  have hdec_cl : ∀ x ∈ closure Ω, |u x - β * ⟪x - z, ν_in⟫_ℝ| ≤
      C_dec * ‖x - z‖ ^ (1 + α) := fun x hx ↦ by
    let y : E := Tinv x
    have hy_cl : y ∈ closure U := by
      rw [hU_cl]
      simpa only [mem_preimage, y, hT_right x] using hx
    have hTy : T y = x := hT_right x
    have hnorm_y : ‖y‖ = ‖x - z‖ := by simp only [y, Tinv, LinearIsometryEquiv.norm_map]
    have hy0 : y 0 = ⟪x - z, ν_in⟫_ℝ := by
      rw [← hQ0 y]
      simp only [Q, y, Tinv, LinearIsometryEquiv.apply_symm_apply]
    have hv_eq : u x - β * ⟪x - z, ν_in⟫_ℝ = v y - β * y 0 := by simp only [v, hTy, hy0]
    rw [hv_eq, ← hnorm_y]
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hy_pos
    · have hyz : y = 0 := norm_eq_zero.mp h0.symm
      have hv0 : v 0 = 0 := by simp [v, T, hu_zero z hz]
      simp only [hyz, PiLp.zero_apply, mul_zero, sub_zero, norm_zero,
        Real.zero_rpow (by positivity : (1 : ℝ) + α ≠ 0), hv0, abs_zero, le_rfl]
    · by_cases hlt : ‖y‖ < rStar
      · have hscale : ∀ n : ℕ, rseq n ≤ ‖y‖ → ∃ k : ℕ, rseq (k + 1) ≤ ‖y‖ ∧ ‖y‖ < rseq k := by
          intro n
          induction n with
          | zero =>
              intro h0
              exfalso
              simp only [rseq, pow_zero, mul_one] at h0
              linarith only [hlt, h0]
          | succ j ih =>
              intro hj1
              by_cases hj : rseq j ≤ ‖y‖
              · exact ih hj
              · exact ⟨j, hj1, lt_of_not_ge hj⟩
        have htend : Tendsto (fun k : ℕ ↦ rStar * θ ^ k) atTop (𝓝 (rStar * 0)) :=
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1)
        rw [mul_zero] at htend
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hy_pos)).exists
        obtain ⟨k, hk_lo, hk_hi⟩ := hscale n hn.le
        have hrk_le_div : rseq k ≤ ‖y‖ / θ := by
          rw [le_div_iff₀ hθ_pos, mul_comm, ← hrseq_succ k]
          exact hk_lo
        have hdecay_k := (seq k).2.2 y ⟨hy_cl, mem_ball_zero_iff.mpr hk_hi⟩
        have htail_k : |β - βseq k| ≤ (2 * C_grad / (1 - θ ^ α)) * A * (rseq k) ^ α := by
          have hd := dist_le_of_le_geometric_of_tendsto (θ ^ α)
            (2 * C_grad * A * rStar ^ α) hθα_lt1 hβ_diff hβ_lim k
          rw [Real.dist_eq, abs_sub_comm] at hd
          have hrk_pow : (rseq k) ^ α = rStar ^ α * (θ ^ α) ^ k := by
            dsimp only [rseq]
            rw [Real.mul_rpow hrstar_pos.le (pow_nonneg hθ_pos.le k),
              ← Real.rpow_natCast θ k, ← Real.rpow_mul hθ_pos.le, mul_comm (k : ℝ) α,
              Real.rpow_mul hθ_pos.le, Real.rpow_natCast]
          refine hd.trans_eq ?_
          rw [hrk_pow]
          ring
        have hy0_le : |y 0| ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
        calc |v y - β * y 0| = |(v y - βseq k * y 0) - (β - βseq k) * y 0| := by
              congr 1
              ring
          _ ≤ |v y - βseq k * y 0| + |β - βseq k| * |y 0| := by
              rw [← abs_mul]
              exact abs_sub _ _
          _ ≤ A * (rseq k) ^ (1 + α) +
              ((2 * C_grad / (1 - θ ^ α)) * A * (rseq k) ^ α) * ‖y‖ :=
              add_le_add hdecay_k (mul_le_mul htail_k hy0_le (abs_nonneg _) (by positivity))
          _ ≤ A * (‖y‖ / θ) ^ (1 + α) +
              (2 * C_grad / (1 - θ ^ α)) * A * (‖y‖ / θ) ^ α * ‖y‖ := by gcongr
          _ = (A / θ ^ (1 + α) + (2 * C_grad / (1 - θ ^ α)) * A / θ ^ α) *
              ‖y‖ ^ (1 + α) := by
              rw [Real.div_rpow hy_pos.le hθ_pos.le, Real.div_rpow hy_pos.le hθ_pos.le,
                Real.rpow_add hy_pos, Real.rpow_one]
              ring
          _ ≤ C_dec * ‖y‖ ^ (1 + α) :=
              mul_le_mul_of_nonneg_right hC_dec_left (Real.rpow_nonneg hy_pos.le _)
      · push Not at hlt
        have h0_fr : (0 : E) ∈ frontier U := by
          rw [hU_fr]
          simpa only [mem_preimage, T, map_zero, add_zero] using hz
        have hlip := hv_lip 0 h0_fr y hy_cl
        rw [sub_zero] at hlip
        have hy0_le : |y 0| ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
        have hrpow_le : rStar ^ α ≤ ‖y‖ ^ α := Real.rpow_le_rpow hrstar_pos.le hlt hα₀.le
        calc |v y - β * y 0| ≤ |v y| + |β| * |y 0| := by
              rw [← abs_mul]
              exact abs_sub _ _
          _ ≤ L_bdry * ‖y‖ + A * ‖y‖ :=
              add_le_add hlip (mul_le_mul hβ_abs hy0_le (abs_nonneg _) hA_pos.le)
          _ = ((L_bdry + A) / rStar ^ α) * (rStar ^ α * ‖y‖) := by
              field_simp [(Real.rpow_pos_of_pos hrstar_pos _).ne']
          _ ≤ ((L_bdry + A) / rStar ^ α) * (‖y‖ ^ α * ‖y‖) := by gcongr
          _ = ((L_bdry + A) / rStar ^ α) * ‖y‖ ^ (1 + α) := by
              rw [Real.rpow_add hy_pos, Real.rpow_one]
              ring
          _ ≤ C_dec * ‖y‖ ^ (1 + α) :=
              mul_le_mul_of_nonneg_right hC_dec_right (Real.rpow_nonneg hy_pos.le _)
  have hu_diff_z : DifferentiableAt ℝ u z :=
    (hu_cd z (frontier_subset_closure hz)).differentiableAt two_ne_zero
  have hβ_ge : d₀ ≤ β := by
    have hlin : HasDerivAt (fun s : ℝ ↦ z + s • ν_in) ν_in 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν_in).const_add z
    have h0_eq : z + (0 : ℝ) • ν_in = z := by simp
    have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u z))
        (z + (0 : ℝ) • ν_in) :=
      h0_eq.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_diff_z.hasGradientAt
    have hderiv := (hufd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv
      InnerProductSpace.toDual_apply_apply
    have hsl1 := hderiv.tendsto_slope_zero_right
    have hsl2 : Tendsto
        (fun s : ℝ ↦ s⁻¹ • ((u ∘ fun r : ℝ ↦ z + r • ν_in) (0 + s) -
          (u ∘ fun r : ℝ ↦ z + r • ν_in) 0))
        (𝓝[>] (0 : ℝ)) (𝓝 β) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0_pow : Tendsto (fun s : ℝ ↦ C_dec * s ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ α)) :=
          (Real.continuousAt_rpow_const 0 α (Or.inr hα₀.le)).tendsto
        rw [Real.zero_rpow hα₀.ne'] at h1
        simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul C_dec
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0_pow
      filter_upwards [Ioo_mem_nhdsGT hr_ball] with s hs
      have hs_cl : z + s • ν_in ∈ closure Ω :=
        subset_closure (hballs_in s ⟨hs.1, hs.2.le⟩ (mem_ball_self hs.1))
      have hdec_s := hdec_cl (z + s • ν_in) hs_cl
      have hsub_s : (z + s • ν_in) - z = s • ν_in := add_sub_cancel_left z (s • ν_in)
      rw [hsub_s, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_in_u, one_pow, mul_one,
        norm_smul, Real.norm_of_nonneg hs.1.le, hν_in_u, mul_one] at hdec_s
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hu_zero z hz, sub_zero,
        smul_eq_mul, Real.norm_eq_abs]
      have hquot : |s⁻¹ * u (z + s • ν_in) - β| = |u (z + s • ν_in) - β * s| / s := by
        have hring : s⁻¹ * u (z + s • ν_in) - β = (u (z + s • ν_in) - β * s) / s := by
          field_simp [hs.1.ne']
        rw [hring, abs_div, abs_of_pos hs.1]
      rw [hquot, div_le_iff₀ hs.1]
      calc |u (z + s • ν_in) - β * s| ≤ C_dec * s ^ (1 + α) := hdec_s
        _ = (C_dec * s ^ α) * s := by
            rw [Real.rpow_add hs.1, Real.rpow_one]
            ring
    have hβ_eq : β = ⟪gradient u z, ν_in⟫_ℝ := tendsto_nhds_unique hsl2 hsl1
    have hge_d0 := neg_inner_ge_of_abs_ge_of_pos hu_diff_z hu_pos (hu_zero z hz)
      hν_z hu_slope_z
    rw [hν_eq, inner_neg_right, neg_neg] at hge_d0
    rwa [hβ_eq]
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [mul_zero, zero_smul, sub_zero, hu_zero z hz]
  · have hray_eq : z - t • ν_z = z + t • ν_in := by
      rw [hν_eq, smul_neg, sub_neg_eq_add]
    rw [hray_eq]
    have ht_hi := ht.2
    have ht_lt_rb : t < r_ball := by linarith only [ht_hi, ht_pos, h2r_col_lt]
    have ht_cl : z + t • ν_in ∈ closure Ω :=
      subset_closure (hballs_in t ⟨ht_pos, ht_lt_rb.le⟩ (mem_ball_self ht_pos))
    have hdec_t := hdec_cl (z + t • ν_in) ht_cl
    have hsub_t : (z + t • ν_in) - z = t • ν_in := add_sub_cancel_left z (t • ν_in)
    rw [hsub_t, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_in_u, one_pow, mul_one,
      norm_smul, Real.norm_of_nonneg ht_pos.le, hν_in_u, mul_one] at hdec_t
    have hdec_lo := (abs_le.mp hdec_t).1
    have hlo : β * t - C_dec * t ^ (1 + α) ≤ u (z + t • ν_in) := by linarith only [hdec_lo]
    have ht_rpow : C_dec * t ^ α ≤ d₀ / 2 := by
      have h1 : t ≤ (d₀ / (2 * C_dec)) ^ (α⁻¹) := ht.2.trans hr_col_dec
      have h2 : t ^ α ≤ ((d₀ / (2 * C_dec)) ^ (α⁻¹)) ^ α :=
        Real.rpow_le_rpow ht_pos.le h1 hα₀.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hC_dec_pos.le
      have hrew : C_dec * (d₀ / (2 * C_dec)) = d₀ / 2 := by
        field_simp [hC_dec_pos.ne']
      rwa [hrew] at h3
    have hpow_split : C_dec * t ^ (1 + α) = (C_dec * t ^ α) * t := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
      ring
    rw [hpow_split] at hlo
    have hmul_sub : (β - C_dec * t ^ α) * t = β * t - (C_dec * t ^ α) * t := sub_mul _ _ _
    have hslope_diff : d₀ / 2 ≤ β - C_dec * t ^ α := by linarith only [hβ_ge, ht_rpow]
    calc (d₀ / 2) * t ≤ (β - C_dec * t ^ α) * t := mul_le_mul_of_nonneg_right hslope_diff ht_pos.le
      _ = β * t - (C_dec * t ^ α) * t := hmul_sub
      _ ≤ u (z + t • ν_in) := hlo

/-- **Uniform boundary Lipschitz, `C^{1,α}` normal collar lower bound, and global interior
positivity for Serrin's overdetermined problem.** Given `(d, α, r₀, M_bdry, D_max, L_f, d₀)`,
there exist `L_bdry > 0`, `r_col > 0` (`2 * r_col < min (r₀ / 3) (1 / (2 * (M_bdry + 1)))`), and
`c_int > 0` depending only on `(d, α, r₀, M_bdry, D_max, L_f, d₀)` such that for every nonempty
bounded `C^{2,α}` domain `Ω ⊆ ℝᵈ` of diameter `≤ D_max` and every positive `C²` solution `u` of
`|Δ u| ≤ L_f`, `Δ u ≤ L_f * u` with `u = 0` and `|∂_ν u| ≥ d₀` on `frontier Ω`:
1. `|u x| ≤ L_bdry * infDist x (frontier Ω)` on `closure Ω`,
2. `(d₀ / 2) * t ≤ u (z - t • ν z)` for all `z ∈ frontier Ω` and `t ∈ [0, r_col]`,
3. `min ((d₀ / 2) * infDist x (frontier Ω)) c_int ≤ u x` for all `x ∈ Ω`. -/
theorem exists_serrin_collar_bounds {d : ℕ} (hd : 2 ≤ d)
    {α r₀ M_bdry D_max L_f d₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hr₀ : 0 < r₀) (hM_bdry : 0 < M_bdry)
    (hD : 0 < D_max) (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀) :
    let r_ball : ℝ := min (r₀ / 3) (1 / (2 * (M_bdry + 1)))
    ∃ (L_bdry r_col c_int : ℝ),
      0 < L_bdry ∧ 0 < r_col ∧ 2 * r_col < r_ball ∧ 0 < c_int ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        Ω.Nonempty →
        Bornology.IsBounded Ω →
        HasCkHolderBoundary 2 α r₀ M_bdry Ω →
        Metric.diam Ω ≤ D_max →
        (∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z) →
        (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Ω, |Δ u x| ≤ L_f) →
        (∀ x ∈ Ω, Δ u x ≤ L_f * u x) →
        (∀ x ∈ Ω, 0 < u x) →
        (∀ z ∈ frontier Ω, u z = 0) →
        (∀ z ∈ frontier Ω, d₀ ≤ |⟪gradient u z, ν z⟫_ℝ|) →
        (∀ x ∈ closure Ω, |u x| ≤ L_bdry * infDist x (frontier Ω)) ∧
        (∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) r_col, (d₀ / 2) * t ≤ u (z - t • ν z)) ∧
        (∀ x ∈ Ω, min ((d₀ / 2) * infDist x (frontier Ω)) c_int ≤ u x) := by
  cases d with
  | zero => omega
  | succ m =>
    intro r_ball
    have hr_ball : 0 < r_ball := lt_min (by positivity) (by positivity)
    set Mf : ℝ := L_f + 1
    set D_bar : ℝ := D_max + r_ball + 1
    set c_k : ℝ := (m + 1 : ℝ) / r_ball ^ 2
    set η_bar : ℝ := 2 * (m + 1 : ℝ) * c_k * Real.exp (-(c_k * D_bar ^ 2))
    set M_b : ℝ := Mf / η_bar
    have hM_b : 0 < M_b := div_pos (by positivity) (by positivity)
    set L_bdry : ℝ := max M_b (M_b * c_k * (D_bar + r_ball))
    have hL_bdry : 0 < L_bdry := hM_b.trans_le (le_max_left _ _)
    set K : ℝ := max M_bdry 1
    have hK_ge1 : 1 ≤ K := le_max_right _ _
    have hM_le_K : M_bdry ≤ K := le_max_left _ _
    set C_grad : ℝ := 2 * (2 ^ (m + 1) * (m + 1 : ℝ))
    set C_quad : ℝ := 32 * (m + 1 : ℝ) * (2 ^ (m + 1) * (m + 1 : ℝ)) ^ 2
    have hC_quad_pos : 0 < C_quad := by positivity
    have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
    set θ : ℝ := min (1 / 32) ((1 / (64 * C_quad)) ^ ((1 - α)⁻¹))
    have hθ_pos : 0 < θ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have hθ_le : θ ≤ 1 / 32 := min_le_left _ _
    have hθ_lt1 : θ < 1 := hθ_le.trans_lt (by norm_num)
    have hθ_quad : 16 * C_quad * θ ^ (1 - α) ≤ 1 / 4 := by
      have h1 : θ ^ (1 - α) ≤ ((1 / (64 * C_quad)) ^ ((1 - α)⁻¹)) ^ (1 - α) :=
        Real.rpow_le_rpow hθ_pos.le (min_le_right _ _) h1mα.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1mα.ne', Real.rpow_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * C_quad)
      refine h2.trans_eq ?_
      field_simp [hC_quad_pos.ne']
      ring
    have hθα_lt1 : θ ^ α < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 hα₀
    have h1mθα : 0 < 1 - θ ^ α := sub_pos.mpr hθα_lt1
    set r₁ : ℝ := min (min (r₀ / 2) 1) (θ / (4 * K))
    set r₂ : ℝ := ((1 - θ ^ α) / (2 * C_grad)) ^ (α⁻¹)
    set r₃ : ℝ := (θ ^ (1 + α) / (4 * (2 + 4 * C_grad) * K)) ^ ((1 - α)⁻¹)
    set rStar : ℝ := min r₁ (min r₂ r₃)
    have hrstar_pos : 0 < rStar :=
      lt_min (lt_min (lt_min (half_pos hr₀) zero_lt_one) (by positivity))
        (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
    have hrstar_le_r0 : rStar ≤ r₀ / 2 :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hrstar_le1 : rStar ≤ 1 :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hKrstar : 4 * K * rStar ≤ θ := by
      have hle : rStar ≤ θ / (4 * K) := (min_le_left _ _).trans (min_le_right _ _)
      have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * K)
      rwa [mul_div_cancel₀ _ (by positivity)] at h1
    have hrstar_geom : 2 * C_grad * rStar ^ α / (1 - θ ^ α) ≤ 1 := by
      have hle : rStar ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : rStar ^ α ≤ r₂ ^ α := Real.rpow_le_rpow hrstar_pos.le hle hα₀.le
      have hr2_pow : r₂ ^ α = (1 - θ ^ α) / (2 * C_grad) := by
        dsimp only [r₂]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
      rw [hr2_pow] at h1
      rw [div_le_one h1mθα]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_grad)
      rwa [mul_div_cancel₀ _ (by positivity)] at h2
    have hA_step : (2 + 4 * C_grad) * K * rStar ^ (1 - α) / θ ^ (1 + α) ≤ 1 / 4 := by
      have hle : rStar ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : rStar ^ (1 - α) ≤ r₃ ^ (1 - α) := Real.rpow_le_rpow hrstar_pos.le hle h1mα.le
      have hr3_pow : r₃ ^ (1 - α) = θ ^ (1 + α) / (4 * (2 + 4 * C_grad) * K) := by
        dsimp only [r₃]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1mα.ne', Real.rpow_one]
      rw [hr3_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 + 4 * C_grad) * K)
      have hc1 : 2 + 4 * C_grad ≠ 0 := by positivity
      have hc2 : K ≠ 0 := by positivity
      have h3 : (2 + 4 * C_grad) * K * (θ ^ (1 + α) / (4 * (2 + 4 * C_grad) * K)) =
          (1 / 4) * θ ^ (1 + α) := by field_simp [hc1, hc2]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hθ_pos _)]
      linarith only [h2, h3]
    set A : ℝ := max (L_bdry / rStar ^ α)
      (4 * (3 * L_bdry * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α))
    have hA_pos : 0 < A := (div_pos hL_bdry (Real.rpow_pos_of_pos hrstar_pos _)).trans_le
      (le_max_left _ _)
    have hLM_step : (3 * L_bdry * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α) ≤ (1 / 4) * A := by
      have hle : 4 * (3 * L_bdry * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α) ≤ A :=
        le_max_right _ _
      have heq : 4 * ((3 * L_bdry * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α)) =
          4 * (3 * L_bdry * K + Mf) * rStar ^ (1 - α) / θ ^ (1 + α) := by ring
      linarith only [hle, heq]
    set C_dec : ℝ := max (A / θ ^ (1 + α) + (2 * C_grad / (1 - θ ^ α)) * A / θ ^ α)
      ((L_bdry + A) / rStar ^ α)
    have hC_dec_pos : 0 < C_dec :=
      (div_pos (add_pos hL_bdry hA_pos) (Real.rpow_pos_of_pos hrstar_pos _)).trans_le
        (le_max_right _ _)
    set r_col : ℝ := min (r_ball / 4) ((d₀ / (2 * C_dec)) ^ (α⁻¹))
    have hr_col_pos : 0 < r_col :=
      lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have h2r_col_lt : 2 * r_col < r_ball := by
      have hle : r_col ≤ r_ball / 4 := min_le_left _ _
      linarith only [hle, hr_ball]
    set c_int : ℝ := ((d₀ / 2) * r_col) * Real.exp (-(2 * Real.sqrt L_f * D_max))
    have hc_int_pos : 0 < c_int := by positivity
    refine ⟨L_bdry, r_col, c_int, hL_bdry, hr_col_pos, h2r_col_lt, hc_int_pos,
      fun Ω ν u hΩ_ne hΩ_bdd hΩ_ck hΩ_diam hν hu_cd hu_lap_abs hu_lap_super hu_pos hu_zero
        hu_slope ↦ ?_⟩
    have hΩ_open : IsOpen Ω := hΩ_ck.isOpen
    obtain ⟨_, hbdry_trap⟩ := ckHolderBoundary_quadratic_trap_and_balls hΩ_ck
    obtain ⟨hlip_pt, hu_lip_inf⟩ := exterior_ball_boundary_lipschitz hr_ball hD hLf hΩ_open hΩ_ne
      hΩ_bdd hΩ_diam
      (fun z hz ↦ by
        obtain ⟨ν_in, hν_u, -, -, -, -, -, hballs⟩ := hbdry_trap z hz
        exact ⟨ν_in, hν_u, (hballs r_ball ⟨hr_ball, le_rfl⟩).2⟩)
      hu_cd hu_lap_abs hu_zero
    have hray_col : ∀ z ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) r_col,
        (d₀ / 2) * t ≤ u (z - t • ν z) := fun z hz ↦ by
      obtain ⟨ν_in, hν_in_u, -, huniq_n, htrap_cl_M, htrap_in_M, -, hballs⟩ := hbdry_trap z hz
      exact serrin_c1alpha_collar_ray hα₀ hα₁ hr_ball hL_bdry hK_ge1 hM_le_K hθ_pos hθ_le hθ_lt1
        hrstar_pos hrstar_le_r0 hrstar_le1 hKrstar hA_pos (le_max_left _ _) hθ_quad hrstar_geom
        hA_step hLM_step hC_dec_pos (le_max_left _ _) (le_max_right _ _) h2r_col_lt
        (min_le_right _ _) hLf hd₀ hΩ_open hz (hν z hz) hν_in_u (huniq_n (ν z) (hν z hz))
        htrap_cl_M htrap_in_M (fun r hr ↦ (hballs r hr).1) hu_cd hu_lap_abs hu_pos hu_zero
        (hu_slope z hz) hlip_pt
    have hpos_core := collar_exp_core_positivity hLf hd₀ hr_col_pos hΩ_open hΩ_ne hΩ_bdd hΩ_diam
      hν hu_cd hu_lap_super hray_col
    exact ⟨hu_lip_inf, hray_col, hpos_core⟩

end TauCeti.PDE
