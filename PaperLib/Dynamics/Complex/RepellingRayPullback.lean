/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Repelling Inverses and Local Periodic Ray Pullback

This module provides general local complex-dynamics tools around a repelling fixed point in one
complex variable, proved unconditionally under standard Lean axioms:

## Main results

- `PaperLib.Dynamics.exists_uniform_repelling_inverse_of_tendsto`: uniform contracting local
  right-inverses on a fixed disk around a repelling fixed point `z_star` of `G_inf`
  (`1 < ‖deriv G_inf z_star‖`) for sequences of holomorphic maps `G k → G_inf` converging
  uniformly on an open neighborhood `U` of `z_star`.
- `PaperLib.Dynamics.exists_seed_pow_in_Icc_ray`: existence of a high-iterate seed window
  `[a ^ (d ^ M), a ^ (d ^ (M - 1))]` trapped between `s_hi ^ (d ^ 2)` and `s_hi` for `2 ≤ d`
  and `0 < s_hi < a < 1`.
- `PaperLib.Dynamics.pullback_along_periodic_ray_local`: localized connectedness pullback along a
  periodic ray `t ↦ ψ (t * η)` (`η ^ d = η`) propagating an a priori seed-interval containment
  in `Metric.ball z_star (r₁ / 2)` up to `ψ (a * η)` when the conjugacy `f (ψ w) = ψ (w ^ d)`
  is only known inside `Metric.ball z_star r₁`.

## References

- John Milnor, *Dynamics in One Complex Variable*, 2nd ed., Vieweg+Teubner Verlag, 2000,
  DOI `10.1007/978-3-663-08092-3`.
-/

public section

namespace PaperLib.Dynamics

open Complex Filter Metric Set Topology

private lemma isOpen_image_of_holo_injOn {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
  rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · exfalso
    obtain ⟨δ, hδ, hδ_eq⟩ := Metric.eventually_nhds_iff.mp (hconst.and (hU.mem_nhds hz))
    have hdist : dist (z + (δ / 2 : ℂ)) z < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_div, Complex.norm_real,
        Real.norm_of_nonneg hδ.le, Complex.norm_ofNat]
      linarith
    have hzeq := hinj (hδ_eq hdist).2 hz (hδ_eq hdist).1
    have h0 : (δ / 2 : ℂ) = 0 := by linear_combination hzeq
    have h0' : (δ : ℝ) / 2 = 0 := by exact_mod_cast h0
    linarith
  · exact Filter.mem_of_superset (hopen (Filter.image_mem_map (hU.mem_nhds hz))) subset_rfl

/-- **Uniform Contracting Repelling Inverse for Uniformly Convergent Holomorphic Maps**: if
`G k → G_inf` uniformly on an open neighborhood `U` of a repelling fixed point `z_star` of `G_inf`
(`1 < ‖deriv G_inf z_star‖`), then for any prescribed `r_max > 0` there exist `0 < r₁ ≤ r_max`,
`1 < c`, and local right-inverses `g_inv k` mapping `ball z_star (r₁ / 2)` into itself
contractively, with `G k` injective on `ball z_star r₁`. -/
theorem exists_uniform_repelling_inverse_of_tendsto {G : ℕ → ℂ → ℂ} {G_inf : ℂ → ℂ}
    {U : Set ℂ} {z_star : ℂ} (hU_open : IsOpen U) (hz_U : z_star ∈ U)
    (hG_inf_diff : DifferentiableOn ℂ G_inf U)
    (hG_unif : TendstoUniformlyOn G G_inf atTop U)
    (hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) U)
    (hfix : G_inf z_star = z_star)
    (hrep : 1 < ‖deriv G_inf z_star‖)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ (r₁ c : ℝ) (g_inv : ℕ → ℂ → ℂ),
      0 < r₁ ∧ r₁ ≤ r_max ∧ Metric.ball z_star (3 * r₁ / 2) ⊆ U ∧ 1 < c ∧
      ∀ᶠ k in atTop,
        Set.InjOn (G k) (Metric.ball z_star r₁) ∧
        (∀ y ∈ Metric.ball z_star (r₁ / 2),
          g_inv k y ∈ Metric.ball z_star (r₁ / 2) ∧ G k (g_inv k y) = y) ∧
        (∀ y₁ ∈ Metric.ball z_star (r₁ / 2), ∀ y₂ ∈ Metric.ball z_star (r₁ / 2),
          ‖g_inv k y₁ - g_inv k y₂‖ ≤ c⁻¹ * ‖y₁ - y₂‖) := by
  classical
  set lam : ℂ := deriv G_inf z_star
  set ε : ℝ := (‖lam‖ - 1) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  set c : ℝ := min (‖lam‖ - ε) 2
  have hc_gt1 : 1 < c := lt_min (by dsimp only [ε]; linarith) (by norm_num)
  have hc_le2 : c ≤ 2 := min_le_right _ _
  have hc_le_lam : c ≤ ‖lam‖ - ε := min_le_left _ _
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hG_an : AnalyticAt ℂ G_inf z_star := hG_inf_diff.analyticAt (hU_open.mem_nhds hz_U)
  obtain ⟨r_d, hr_d_pos, hr_d⟩ :=
    Metric.continuousAt_iff.mp hG_an.deriv.continuousAt (ε / 2) (half_pos hε_pos)
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp hU_open z_star hz_U
  set r₁ : ℝ := min r_max (min r_d (r_U / 2))
  have hr₁_pos : 0 < r₁ := lt_min hr_max (lt_min hr_d_pos (half_pos hr_U_pos))
  have hr₁_le_max : r₁ ≤ r_max := min_le_left _ _
  have hr₁_le_rd : r₁ ≤ r_d := (min_le_right _ _).trans (min_le_left _ _)
  have hball32_sub : Metric.ball z_star (3 * r₁ / 2) ⊆ U := by
    refine (Metric.ball_subset_ball ?_).trans hr_U_sub
    have h1 : r₁ ≤ r_U / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  set η_u : ℝ := min ((ε / 4) * (r₁ / 2)) ((c - 1) * (r₁ / 2) / 2)
  have hη_pos : 0 < η_u := lt_min (by positivity) (by nlinarith)
  have hev_close : ∀ᶠ k in atTop, ∀ z ∈ U, ‖G k z - G_inf z‖ < η_u := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG_unif η_u hη_pos] with k hk z hz
    simpa [dist_eq_norm, norm_sub_rev] using hk z hz
  let g_inv : ℕ → ℂ → ℂ := fun k ↦ Function.invFunOn (G k) (Metric.ball z_star (r₁ / 2))
  refine ⟨r₁, c, g_inv, hr₁_pos, hr₁_le_max, hball32_sub, hc_gt1, ?_⟩
  filter_upwards [hG_diff, hev_close] with k hGk_diff hclose
  have hsub1 : Metric.ball z_star (r₁ / 2) ⊆ Metric.ball z_star r₁ :=
    Metric.ball_subset_ball (by linarith)
  have hsub2 : Metric.closedBall z_star (r₁ / 2) ⊆ Metric.ball z_star r₁ :=
    Metric.closedBall_subset_ball (by linarith)
  have hsub3 : Metric.ball z_star r₁ ⊆ Metric.ball z_star (3 * r₁ / 2) :=
    Metric.ball_subset_ball (by linarith)
  have hderiv_close : ∀ z ∈ Metric.ball z_star r₁, ‖deriv (G k) z - lam‖ < ε := by
    intro z hz
    have hsub_z : Metric.ball z (r₁ / 2) ⊆ Metric.ball z_star (3 * r₁ / 2) := fun u hu ↦ by
      rw [Metric.mem_ball] at hu hz ⊢
      calc dist u z_star ≤ dist u z + dist z z_star := dist_triangle _ _ _
        _ < r₁ / 2 + r₁ := by linarith
        _ = 3 * r₁ / 2 := by ring
    have hsub_zU : Metric.ball z (r₁ / 2) ⊆ U := hsub_z.trans hball32_sub
    have hdiff_sub : DifferentiableOn ℂ (fun u ↦ G k u - G_inf u) (Metric.ball z (r₁ / 2)) :=
      (hGk_diff.mono hsub_zU).sub (hG_inf_diff.mono hsub_zU)
    have hmaps_sub : Set.MapsTo (fun u ↦ G k u - G_inf u) (Metric.ball z (r₁ / 2))
        (Metric.closedBall (G k z - G_inf z) (2 * η_u)) := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hu1 := hclose u (hsub_zU hu)
      have hz1 := hclose z (hsub_zU (Metric.mem_ball_self (half_pos hr₁_pos)))
      calc ‖(G k u - G_inf u) - (G k z - G_inf z)‖
          ≤ ‖G k u - G_inf u‖ + ‖G k z - G_inf z‖ := norm_sub_le _ _
        _ ≤ 2 * η_u := by linarith
    have hbd1 := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_sub hmaps_sub (half_pos hr₁_pos)
    have hz_in_U : z ∈ U := hsub_zU (Metric.mem_ball_self (half_pos hr₁_pos))
    have hderiv_sub : deriv (fun u ↦ G k u - G_inf u) z = deriv (G k) z - deriv G_inf z :=
      deriv_sub (hGk_diff.differentiableAt (hU_open.mem_nhds hz_in_U))
        (hG_inf_diff.differentiableAt (hU_open.mem_nhds hz_in_U))
    rw [hderiv_sub] at hbd1
    have hbd1' : ‖deriv (G k) z - deriv G_inf z‖ ≤ ε / 2 := by
      calc ‖deriv (G k) z - deriv G_inf z‖
          ≤ (2 * η_u) / (r₁ / 2) := hbd1
        _ ≤ (2 * ((ε / 4) * (r₁ / 2))) / (r₁ / 2) := by gcongr; exact min_le_left _ _
        _ = ε / 2 := by field_simp [hr₁_pos.ne']; ring
    have hbd2 : ‖deriv G_inf z - lam‖ < ε / 2 := by
      have hz_rd : dist z z_star < r_d := (Metric.mem_ball.mp hz).trans_le hr₁_le_rd
      simpa [lam, dist_eq_norm] using hr_d hz_rd
    calc ‖deriv (G k) z - lam‖
        = ‖(deriv (G k) z - deriv G_inf z) + (deriv G_inf z - lam)‖ := by ring_nf
      _ ≤ ‖deriv (G k) z - deriv G_inf z‖ + ‖deriv G_inf z - lam‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hfp_close : ‖G k z_star - z_star‖ < (c - 1) * (r₁ / 2) / 2 := by
    calc ‖G k z_star - z_star‖ = ‖G k z_star - G_inf z_star‖ := by rw [hfix]
      _ < η_u := hclose z_star hz_U
      _ ≤ (c - 1) * (r₁ / 2) / 2 := min_le_right _ _
  have hexpand : ∀ z₁ ∈ Metric.ball z_star r₁, ∀ z₂ ∈ Metric.ball z_star r₁,
      c * ‖z₁ - z₂‖ ≤ ‖G k z₁ - G k z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    let h : ℂ → ℂ := fun w ↦ G k w - lam * w
    have hh_diff : ∀ w ∈ Metric.ball z_star r₁, DifferentiableAt ℂ h w := fun w hw ↦
      (hGk_diff.differentiableAt (hU_open.mem_nhds (hball32_sub (hsub3 hw)))).sub
        (differentiableAt_id.const_mul lam)
    have hh_deriv : ∀ w ∈ Metric.ball z_star r₁, ‖deriv h w‖ ≤ ε := fun w hw ↦ by
      have h1 : HasDerivAt (G k) (deriv (G k) w) w :=
        (hGk_diff.differentiableAt (hU_open.mem_nhds (hball32_sub (hsub3 hw)))).hasDerivAt
      have h2 : HasDerivAt (fun u : ℂ ↦ lam * u) lam w := by
        simpa using (hasDerivAt_id w).const_mul lam
      have hd : deriv h w = deriv (G k) w - lam := (h1.sub h2).deriv
      rw [hd]
      exact (hderiv_close w hw).le
    have hmvt := (convex_ball z_star r₁).norm_image_sub_le_of_norm_deriv_le hh_diff hh_deriv hz₂ hz₁
    have heq : h z₁ - h z₂ = (G k z₁ - G k z₂) - lam * (z₁ - z₂) := by dsimp only [h]; ring
    rw [heq] at hmvt
    have htri : ‖lam * (z₁ - z₂)‖ - ‖G k z₁ - G k z₂‖ ≤
        ‖(G k z₁ - G k z₂) - lam * (z₁ - z₂)‖ := by
      have h1 := norm_sub_norm_le (lam * (z₁ - z₂)) (G k z₁ - G k z₂)
      rwa [norm_sub_rev (lam * (z₁ - z₂))] at h1
    rw [norm_mul] at htri
    nlinarith [norm_nonneg (z₁ - z₂)]
  have hinj_r1 : Set.InjOn (G k) (Metric.ball z_star r₁) := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have h0 := hexpand z₁ hz₁ z₂ hz₂
    rw [hEq, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
  have hsurj : Metric.ball z_star (r₁ / 2) ⊆ G k '' Metric.ball z_star (r₁ / 2) := by
    let U₀ : Set ℂ := G k '' Metric.ball z_star (r₁ / 2)
    have hU₀_open : IsOpen U₀ :=
      isOpen_image_of_holo_injOn Metric.isOpen_ball
        (hGk_diff.mono ((hsub1.trans hsub3).trans hball32_sub)) (hinj_r1.mono hsub1)
    let B : Set ℂ := Metric.ball z_star (r₁ / 2)
    have hne : (B ∩ U₀).Nonempty := by
      refine ⟨G k z_star, ?_, ⟨z_star, Metric.mem_ball_self (half_pos hr₁_pos), rfl⟩⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : (c - 1) * (r₁ / 2) / 2 < r₁ / 2 := by nlinarith
      exact hfp_close.trans h1
    intro y hy
    by_contra hyU₀
    have hcl_in_B : ∀ w ∈ B ∩ closure (B ∩ U₀), w ∈ U₀ := by
      intro w ⟨hwB, hwcl⟩
      obtain ⟨y_seq, hy_mem, hy_tend⟩ := mem_closure_iff_seq_limit.mp hwcl
      have hx_ex : ∀ j, ∃ x ∈ Metric.ball z_star (r₁ / 2), G k x = y_seq j :=
        fun j ↦ (hy_mem j).2
      choose x_seq hx_ball hx_eq using hx_ex
      obtain ⟨x, hx_cb, φ, hφ_mono, hx_tend⟩ :=
        (isCompact_closedBall z_star (r₁ / 2)).tendsto_subseq
          fun j ↦ Metric.ball_subset_closedBall (hx_ball j)
      have hfx_eq : G k x = w := by
        have hcont_x : ContinuousAt (G k) x :=
          (hGk_diff.differentiableAt (hU_open.mem_nhds
            (hball32_sub (hsub3 (hsub2 hx_cb))))).continuousAt
        exact tendsto_nhds_unique (hcont_x.tendsto.comp hx_tend)
          ((hy_tend.comp hφ_mono.tendsto_atTop).congr fun j ↦ (hx_eq (φ j)).symm)
      have hx_open : x ∈ Metric.ball z_star (r₁ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        by_contra hge; push Not at hge
        have hle_exp := hexpand x (hsub2 hx_cb) z_star (Metric.mem_ball_self hr₁_pos)
        have htri : ‖G k x - G k z_star‖ ≤ ‖w - z_star‖ + ‖G k z_star - z_star‖ := by
          rw [hfx_eq]
          calc ‖w - G k z_star‖ = ‖(w - z_star) - (G k z_star - z_star)‖ := by ring_nf
            _ ≤ ‖w - z_star‖ + ‖G k z_star - z_star‖ := norm_sub_le _ _
        have hw_lt : ‖w - z_star‖ < r₁ / 2 := by
          simpa [B, Metric.mem_ball, dist_eq_norm] using hwB
        nlinarith
      exact ⟨x, hx_open, hfx_eq⟩
    have hcov_B : B ⊆ U₀ ∪ (closure (B ∩ U₀))ᶜ := fun w hw ↦ by
      by_cases h1 : w ∈ closure (B ∩ U₀)
      · exact Or.inl (hcl_in_B w ⟨hw, h1⟩)
      · exact Or.inr h1
    have hy_not_cl : y ∉ closure (B ∩ U₀) := fun h ↦ hyU₀ (hcl_in_B y ⟨hy, h⟩)
    obtain ⟨w, hwB, hwU₀, hw_not_cl⟩ := (convex_ball z_star (r₁ / 2)).isPreconnected
      U₀ (closure (B ∩ U₀))ᶜ hU₀_open isClosed_closure.isOpen_compl hcov_B hne
      ⟨y, hy, hy_not_cl⟩
    exact hw_not_cl (subset_closure ⟨hwB, hwU₀⟩)
  have hg_mem_eq : ∀ y ∈ Metric.ball z_star (r₁ / 2),
      g_inv k y ∈ Metric.ball z_star (r₁ / 2) ∧ G k (g_inv k y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem (hsurj hy), Function.invFunOn_eq (hsurj hy)⟩
  have hg_lip : ∀ y₁ ∈ Metric.ball z_star (r₁ / 2), ∀ y₂ ∈ Metric.ball z_star (r₁ / 2),
      ‖g_inv k y₁ - g_inv k y₂‖ ≤ c⁻¹ * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
    have h1 := hexpand (g_inv k y₁) (hsub1 (hg_mem_eq y₁ hy₁).1)
      (g_inv k y₂) (hsub1 (hg_mem_eq y₂ hy₂).1)
    rw [(hg_mem_eq y₁ hy₁).2, (hg_mem_eq y₂ hy₂).2] at h1
    rw [inv_mul_eq_div, le_div_iff₀' hc_pos]
    exact h1
  exact ⟨hinj_r1, hg_mem_eq, hg_lip⟩

/-- Seed-window existence for periodic ray pullback: given `2 ≤ d` and `0 < s_hi < a < 1`, there
exists `2 ≤ M` such that `s_hi ^ (d ^ 2) < a ^ (d ^ M)` and `a ^ (d ^ (M - 1)) ≤ s_hi`. -/
theorem exists_seed_pow_in_Icc_ray {d : ℕ} (hd : 2 ≤ d) {s_hi a : ℝ}
    (hs_pos : 0 < s_hi) (ha_lt1 : a < 1) (hsa : s_hi < a) :
    ∃ M : ℕ, 2 ≤ M ∧ s_hi ^ (d ^ 2) < a ^ (d ^ M) ∧ a ^ (d ^ (M - 1)) ≤ s_hi := by
  classical
  have ha_pos : 0 < a := hs_pos.trans hsa
  have hex : ∃ m : ℕ, a ^ (d ^ m) ≤ s_hi := by
    have hmono : StrictMono (fun m : ℕ ↦ d ^ m) :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)
    have htend : Tendsto (fun m : ℕ ↦ a ^ (d ^ m)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha_pos.le ha_lt1).comp hmono.tendsto_atTop
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend s_hi hs_pos
    refine ⟨m, ?_⟩
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos ha_pos _)] at h1
    exact h1.le
  let m₀ : ℕ := Nat.find hex
  have hm₀_le : a ^ (d ^ m₀) ≤ s_hi := Nat.find_spec hex
  have hm₀_ge1 : 1 ≤ m₀ := by
    by_contra h0
    have hEq : m₀ = 0 := by omega
    rw [hEq, pow_zero, pow_one] at hm₀_le
    linarith
  have hm₀_prev : s_hi < a ^ (d ^ (m₀ - 1)) :=
    lt_of_not_ge (Nat.find_min hex (by omega : m₀ - 1 < m₀))
  refine ⟨m₀ + 1, by omega, ?_, by simpa using hm₀_le⟩
  have hpow_lt : s_hi ^ (d ^ 2) < (a ^ (d ^ (m₀ - 1))) ^ (d ^ 2) :=
    pow_lt_pow_left₀ hm₀_prev hs_pos.le (pow_ne_zero 2 (by omega))
  have hexp : d ^ (m₀ - 1) * d ^ 2 = d ^ (m₀ + 1) := by
    rw [← pow_add, show m₀ - 1 + 2 = m₀ + 1 by omega]
  rwa [← pow_mul, hexp] at hpow_lt

/-- **Localized Connectedness Pullback along a Periodic Ray**: connectedness induction along a
periodic ray `t ↦ ψ ((t : ℂ) * (η : ℂ))` (`η ^ d = η`) propagating an a priori seed-interval
containment `ψ (t * η) ∈ Metric.ball z_star (r₁ / 2)` for `t ∈ [a ^ (d ^ M), a ^ (d ^ (M - 1))]`
up to `ψ ((a : ℂ) * (η : ℂ))`, requiring the conjugacy `f (ψ w) = ψ (w ^ d)` only when
`ψ w ∈ Metric.ball z_star r₁`. -/
theorem pullback_along_periodic_ray_local {ψ f g_inv : ℂ → ℂ} {z_star : ℂ} {r₁ ρ a : ℝ}
    {d M : ℕ} {η : Circle} (hd : 2 ≤ d) (hM : 2 ≤ M) (hr₁ : 0 < r₁)
    (ha_pos : 0 < a) (ha_lt1 : a < 1) (ha_lt_ρ : a < ρ) (hη : η ^ d = η)
    (hψ_cont : ContinuousOn ψ (Metric.ball 0 ρ))
    (hconj : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      ψ w ∈ Metric.ball z_star r₁ → f (ψ w) = ψ (w ^ d))
    (hf_inj : Set.InjOn f (Metric.ball z_star r₁))
    (hg_prop : ∀ y ∈ Metric.ball z_star (r₁ / 2),
      g_inv y ∈ Metric.ball z_star (r₁ / 2) ∧ f (g_inv y) = y)
    (hseed : ∀ t ∈ Set.Icc (a ^ (d ^ M)) (a ^ (d ^ (M - 1))),
      ψ ((t : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2)) :
    ψ ((a : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2) := by
  have hη1 : ‖(η : ℂ)‖ = 1 := Circle.norm_coe η
  have hpow_strict : ∀ i j : ℕ, i < j → a ^ (d ^ j) < a ^ (d ^ i) := fun i j hij ↦
    pow_lt_pow_right_of_lt_one₀ ha_pos ha_lt1 (Nat.pow_lt_pow_right (by omega) hij)
  have hpow_anti : ∀ i j : ℕ, i ≤ j → a ^ (d ^ j) ≤ a ^ (d ^ i) := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hpow_strict i j hlt).le
  have hmem_ball : ∀ t : ℝ, 0 < t → t < ρ → (t : ℂ) * (η : ℂ) ∈ Metric.ball (0 : ℂ) ρ :=
    fun t ht0 htρ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      exact htρ
  have hpow_conj : ∀ t : ℝ, 0 < t → t < ρ →
      ψ ((t : ℂ) * (η : ℂ)) ∈ Metric.ball z_star r₁ →
      f (ψ ((t : ℂ) * (η : ℂ))) = ψ (((t ^ d : ℝ) : ℂ) * (η : ℂ)) :=
    fun t ht0 htρ hB ↦ by
      have h1 := hconj _ (hmem_ball t ht0 htρ) hB
      have h2 : ((t : ℂ) * (η : ℂ)) ^ d = ((t ^ d : ℝ) : ℂ) * (η : ℂ) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Circle.coe_pow, hη]
      rwa [h2] at h1
  have hstep : ∀ (J : Set ℝ) (t_L : ℝ), IsPreconnected J → t_L ∈ J →
      (∀ t ∈ J, 0 < t ∧ t < ρ) →
      (∀ t ∈ J, ψ (((t ^ d : ℝ) : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2)) →
      ψ ((t_L : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2) →
      ∀ t ∈ J, ψ ((t : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2) := by
    intro J t_L hJ_conn htL_J hJ_dom hJ_img htL_B
    let u : ℝ → ℂ := fun t ↦ ψ ((t : ℂ) * (η : ℂ))
    have hu_cont : ContinuousOn u J :=
      hψ_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ hmem_ball t (hJ_dom t ht).1 (hJ_dom t ht).2
    have hpull : ∀ t ∈ J, u t ∈ Metric.ball z_star r₁ →
        u t ∈ Metric.ball z_star (r₁ / 2) := by
      intro t ht hu_B
      have hgv := hg_prop _ (hJ_img t ht)
      have hgv_B : g_inv (ψ (((t ^ d : ℝ) : ℂ) * (η : ℂ))) ∈ Metric.ball z_star r₁ :=
        Metric.ball_subset_ball (by linarith) hgv.1
      have hfeq : f (u t) = f (g_inv (ψ (((t ^ d : ℝ) : ℂ) * (η : ℂ)))) :=
        (hpow_conj t (hJ_dom t ht).1 (hJ_dom t ht).2 hu_B).trans hgv.2.symm
      exact (hf_inj hu_B hgv_B hfeq) ▸ hgv.1
    set V₁ : Set ℂ := Metric.ball z_star (3 * r₁ / 4)
    set V₂ : Set ℂ := (Metric.closedBall z_star (3 * r₁ / 4))ᶜ
    have himg_conn : IsPreconnected (u '' J) := hJ_conn.image u hu_cont
    have hcov : u '' J ⊆ V₁ ∪ V₂ := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hB : u t ∈ Metric.ball z_star r₁
      · exact Or.inl (Metric.ball_subset_ball (by linarith) (hpull t ht hB))
      · right
        rw [Metric.mem_ball, not_lt] at hB
        simp only [V₂, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        linarith
    have htL_V1 : u t_L ∈ u '' J ∩ V₁ :=
      ⟨⟨t_L, htL_J, rfl⟩, Metric.ball_subset_ball (by linarith) htL_B⟩
    intro t ht
    have hu_V1 : u t ∈ V₁ := by
      by_contra hnotV1
      have hu_V2 : u t ∈ V₂ := (hcov ⟨t, ht, rfl⟩).resolve_left hnotV1
      obtain ⟨w, -, hw1, hw2⟩ := himg_conn V₁ V₂ Metric.isOpen_ball
        Metric.isClosed_closedBall.isOpen_compl hcov ⟨u t_L, htL_V1⟩ ⟨u t, ⟨t, ht, rfl⟩, hu_V2⟩
      exact hw2 (Metric.ball_subset_closedBall hw1)
    exact hpull t ht (Metric.ball_subset_ball (by linarith) hu_V1)
  have hind : ∀ k : ℕ, k ≤ M - 1 →
      ∀ t ∈ Set.Icc (a ^ (d ^ M)) (a ^ (d ^ (M - 1 - k))), t < a →
        ψ ((t : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2) := by
    intro k
    induction k with
    | zero => intro _ t ht _; simpa using hseed t ht
    | succ k ih =>
      intro hk t ht hta
      by_cases hle : t ≤ a ^ (d ^ (M - 1 - k))
      · exact ih (by omega) t ⟨ht.1, hle⟩ hta
      · push Not at hle
        set J : Set ℝ :=
          Set.Icc (a ^ (d ^ (M - 1 - k))) (a ^ (d ^ (M - 1 - (k + 1)))) ∩ Set.Iio a
        have hJ_conn : IsPreconnected J := by
          by_cases hlt : a ^ (d ^ (M - 1 - (k + 1))) < a
          · have hEq : J = Set.Icc (a ^ (d ^ (M - 1 - k))) (a ^ (d ^ (M - 1 - (k + 1)))) :=
              Set.inter_eq_left.mpr fun s hs ↦ hs.2.trans_lt hlt
            rw [hEq]; exact isPreconnected_Icc
          · have hge : a ≤ a ^ (d ^ (M - 1 - (k + 1))) := not_lt.mp hlt
            have hEq : J = Set.Ico (a ^ (d ^ (M - 1 - k))) a := by
              ext s; simp only [J, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
              exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hge⟩, h.2⟩⟩
            rw [hEq]; exact isPreconnected_Ico
        have htl_lt : a ^ (d ^ (M - 1 - k)) < a := by
          simpa using hpow_strict 0 (M - 1 - k) (by omega)
        have htl_J : a ^ (d ^ (M - 1 - k)) ∈ J :=
          ⟨⟨le_rfl, hpow_anti (M - 1 - (k + 1)) (M - 1 - k) (by omega)⟩, htl_lt⟩
        have htl_B : ψ (((a ^ (d ^ (M - 1 - k)) : ℝ) : ℂ) * (η : ℂ)) ∈
            Metric.ball z_star (r₁ / 2) :=
          ih (by omega) _ ⟨hpow_anti (M - 1 - k) M (by omega), le_rfl⟩ htl_lt
        have hJ_dom : ∀ s ∈ J, 0 < s ∧ s < ρ := fun s hs ↦
          ⟨lt_of_lt_of_le (pow_pos ha_pos _) hs.1.1, hs.2.trans ha_lt_ρ⟩
        have hJ_img : ∀ s ∈ J, ψ (((s ^ d : ℝ) : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2) := by
          intro s hs
          have hs0 : 0 < s := (hJ_dom s hs).1
          have hlo : a ^ (d ^ M) ≤ s ^ d := by
            have h1 : (a ^ (d ^ (M - 1 - k))) ^ d ≤ s ^ d :=
              pow_le_pow_left₀ (pow_pos ha_pos _).le hs.1.1 d
            rw [← pow_mul, ← pow_succ] at h1
            exact (hpow_anti (M - 1 - k + 1) M (by omega)).trans h1
          have hhi : s ^ d ≤ a ^ (d ^ (M - 1 - k)) := by
            have h1 : s ^ d ≤ (a ^ (d ^ (M - 1 - (k + 1)))) ^ d :=
              pow_le_pow_left₀ hs0.le hs.1.2 d
            rw [← pow_mul, ← pow_succ, show M - 1 - (k + 1) + 1 = M - 1 - k by omega] at h1
            exact h1
          have hsd_lt : s ^ d < a :=
            (pow_le_of_le_one hs0.le (hs.2.trans ha_lt1).le (by omega)).trans_lt hs.2
          exact ih (by omega) (s ^ d) ⟨hlo, hhi⟩ hsd_lt
        exact hstep J (a ^ (d ^ (M - 1 - k))) hJ_conn htl_J hJ_dom hJ_img htl_B t
          ⟨⟨hle.le, ht.2⟩, hta⟩
  have hall_Ico : ∀ t ∈ Set.Ico (a ^ (d ^ M)) a,
      ψ ((t : ℂ) * (η : ℂ)) ∈ Metric.ball z_star (r₁ / 2) := by
    intro t ht
    have h1 := hind (M - 1) le_rfl t
    rw [Nat.sub_self, pow_zero, pow_one] at h1
    exact h1 ⟨ht.1, ht.2.le⟩ ht.2
  have had_lt : a ^ d < a := by simpa using hpow_strict 0 1 zero_lt_one
  have had_in : a ^ d ∈ Set.Ico (a ^ (d ^ M)) a :=
    ⟨by simpa using hpow_anti 1 M (by omega), had_lt⟩
  have htd_in : ∀ s ∈ Set.Icc (a ^ d) a, s ^ d ∈ Set.Ico (a ^ (d ^ M)) a := fun s hs ↦ by
    have hs0 : 0 < s := (pow_pos ha_pos d).trans_le hs.1
    have hlo : a ^ (d ^ M) ≤ s ^ d := by
      have h1 : (a ^ d) ^ d ≤ s ^ d := pow_le_pow_left₀ (pow_pos ha_pos d).le hs.1 d
      rw [← pow_mul, ← sq] at h1
      exact (hpow_anti 2 M hM).trans h1
    have hhi : s ^ d < a := (pow_le_pow_left₀ hs0.le hs.2 d).trans_lt had_lt
    exact ⟨hlo, hhi⟩
  exact hstep (Set.Icc (a ^ d) a) (a ^ d) isPreconnected_Icc ⟨le_rfl, had_lt.le⟩
    (fun s hs ↦ ⟨(pow_pos ha_pos d).trans_le hs.1, hs.2.trans_lt ha_lt_ρ⟩)
    (fun s hs ↦ hall_Ico _ (htd_in s hs))
    (hall_Ico _ had_in) a ⟨had_lt.le, le_rfl⟩

end PaperLib.Dynamics
