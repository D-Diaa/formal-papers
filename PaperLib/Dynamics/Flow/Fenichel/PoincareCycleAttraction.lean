/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.RelaxationOscillation.PlanarFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Order.IntermediateValue

/-!
# Horizontal Poincaré Contraction and Basin Attraction for Planar Periodic Orbits

Existence, open-basin asymptotic attraction, and uniqueness among periodic orbits meeting the basin
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for planar two-timescale
systems admitting a contracting horizontal Poincaré first-return map.

## Main declarations

* `PaperLib.Dynamics.exists_attracting_periodicOrbit_of_horizontalPoincare`: constructs the fixed
  point $u_*$, periodic orbit $\gamma_\varepsilon$, open basin $W_\varepsilon$, asymptotic phase-set
  attraction $\mathrm{dist}(z(t), \Gamma_\varepsilon) \to 0$, and uniqueness among periodic orbits
  in $U_0$ intersecting $W_\varepsilon$.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

private lemma drift_ge_pca {ψ ψ' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ m ≤ ψ' t) :
    ψ a + m * (b - a) ≤ ψ b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont fun t ht ↦ (hderiv t ht).1
    have h1 := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hslope.symm ▸ (hderiv c hc).2)
    linarith only [h1]

private lemma drift_le_pca {ψ ψ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t ∧ ψ' t ≤ M) :
    ψ b ≤ ψ a + M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont fun t ht ↦ (hderiv t ht).1
    have h1 := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope.symm ▸ (hderiv c hc).2)
    linarith only [h1]

private lemma periodic_exists_mem_Icc_pca {α : Type*} {f : ℝ → α} {T : ℝ}
    (hT : 0 < T) (hper : Periodic f T) (t : ℝ) : ∃ s ∈ Icc 0 T, f s = f t := by
  let k : ℤ := ⌊t / T⌋
  let s : ℝ := t - k * T
  have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  have hsT : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  have hst : s + k • T = t := by rw [zsmul_eq_mul]; dsimp [s]; ring
  exact ⟨s, ⟨hs0, hsT⟩, hst ▸ (hper.zsmul k s).symm⟩

private lemma exists_tube_radius_of_isCompact {W K : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ ρ > 0, ∀ p ∈ K, ∀ q, dist q p < ρ → q ∈ W := by
  obtain ⟨χ, _, _, hKU, _, hχ_smooth, hχ_cs, hχ_tsuppW, _, hχ_one⟩ :=
    exists_contDiff_cutoff_of_isCompact hW hK hKW
  obtain ⟨ρ, hρ_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (hχ_cs.uniformContinuous_of_continuous hχ_smooth.continuous) (1 / 2) (by norm_num)
  refine ⟨ρ, hρ_pos, fun p hp q hdist ↦ hχ_tsuppW (subset_closure ?_)⟩
  rw [Function.mem_support]
  intro h0
  have h1 := huc hdist
  rw [Real.dist_eq, h0, hχ_one p (hKU hp)] at h1
  norm_num at h1

private lemma continuousAt_firstReturn_time {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L Vtilde) {u_f u_sec δ_S v_sec m_G τ_lo τ_hi : ℝ} {τ : ℝ → ℝ}
    (hu_f : u_f < u_sec - δ_S) (hδ_S : 0 < δ_S) (hm_G : 0 < m_G)
    (hτ_lo : 0 < τ_lo)
    (hV2_lo : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), m_G ≤ (Vtilde (u, v_sec)).2)
    (hτ_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), τ u ∈ Icc τ_lo τ_hi)
    (hP_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).1 ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2))
    (hP_snd : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).2 = v_sec)
    (hτ_avoid : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), ∀ s ∈ Ioo 0 (τ u),
      globalSolution Vtilde hLip (u, v_sec) s ∉ Ici u_f ×ˢ ({v_sec} : Set ℝ))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (u_sec - δ_S) (u_sec + δ_S)) :
    ContinuousAt τ u₀ := by
  rw [Metric.continuousAt_iff]
  intro r hr_pos
  have hu₀_Icc : u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S) := Ioo_subset_Icc_self hu₀
  set τ₀ := τ u₀
  have hτ₀_mem : τ₀ ∈ Icc τ_lo τ_hi := hτ_mem u₀ hu₀_Icc
  let z₀ := globalSolution Vtilde hLip (u₀, v_sec)
  have hz₀_cont : Continuous z₀ := continuous_globalSolution_apply Vtilde hLip (u₀, v_sec)
  set p₁ := z₀ τ₀
  have hp₁_fst : p₁.1 ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2) := hP_mem u₀ hu₀_Icc
  have hp₁_snd : p₁.2 = v_sec := hP_snd u₀ hu₀_Icc
  have hp₁_uf : u_f < p₁.1 := by linarith only [hu_f, hδ_S, hp₁_fst.1]
  have hp₁_V2 : m_G ≤ (Vtilde p₁).2 := by
    have hp₁_eq : p₁ = (p₁.1, v_sec) := Prod.ext rfl hp₁_snd
    rw [hp₁_eq]
    exact hV2_lo p₁.1 ⟨by linarith only [hp₁_fst.1, hδ_S], by linarith only [hp₁_fst.2, hδ_S]⟩
  obtain ⟨ρ₀, hρ₀_pos, hV_cont⟩ := Metric.continuousAt_iff.mp
    (hLip.continuous.continuousAt (x := p₁)) (m_G / 2) (half_pos hm_G)
  set ρ₁ := min ρ₀ (p₁.1 - u_f)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ₀_pos (sub_pos.mpr hp₁_uf)
  have hball_V : ∀ q, dist q p₁ < ρ₁ → m_G / 2 ≤ (Vtilde q).2 ∧ u_f < q.1 := fun q hq ↦ by
    have hq0 : dist q p₁ < ρ₀ := lt_of_lt_of_le hq (min_le_left _ _)
    have hq1 : dist q p₁ < p₁.1 - u_f := lt_of_lt_of_le hq (min_le_right _ _)
    have hdV := hV_cont hq0
    rw [Prod.dist_eq] at hdV hq1
    have hdV2 : |(Vtilde q).2 - (Vtilde p₁).2| < m_G / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hdV
    have hdq1 : |q.1 - p₁.1| < p₁.1 - u_f :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_left _ _) hq1
    exact ⟨by linarith only [(abs_lt.mp hdV2).1, hp₁_V2], by linarith only [(abs_lt.mp hdq1).1]⟩
  obtain ⟨η₁, hη₁_pos, hz₀_near⟩ := Metric.continuousAt_iff.mp
    (hz₀_cont.continuousAt (x := τ₀)) (ρ₁ / 2) (half_pos hρ₁_pos)
  set η := min (min (r / 2) (τ_lo / 3)) (η₁ / 2)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hr_pos) (by positivity)) (half_pos hη₁_pos)
  have hη_r : η ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_lo : η ≤ τ_lo / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_η₁ : η ≤ η₁ / 2 := min_le_right _ _
  have hη_lt_mid : η < τ₀ - η := by linarith only [hη_lo, hτ_lo, hτ₀_mem.1]
  have hz₀_ball : ∀ s ∈ Icc (τ₀ - η) (τ₀ + η), dist (z₀ s) p₁ < ρ₁ / 2 := fun s hs ↦
    hz₀_near (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hs.1, hη_η₁, hη₁_pos], by linarith only [hs.2, hη_η₁, hη₁_pos]⟩)
  have hz₀_deriv2 : ∀ s, HasDerivAt (fun t ↦ (z₀ t).2) (Vtilde (z₀ s)).2 s := fun s ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_globalSolution Vtilde hLip (u₀, v_sec) s)
  have hz₀_lo : (z₀ (τ₀ - η)).2 ≤ v_sec - (m_G / 2) * η := by
    have hge := drift_ge_pca (m := m_G / 2) (by linarith only [hη_pos] : τ₀ - η ≤ τ₀)
      hz₀_cont.snd.continuousOn fun s hs ↦
        ⟨hz₀_deriv2 s, (hball_V (z₀ s) ((hz₀_ball s
          ⟨hs.1.le, by linarith only [hs.2, hη_pos]⟩).trans (half_lt_self hρ₁_pos))).1⟩
    linarith only [hge, hp₁_snd]
  have hz₀_hi : v_sec + (m_G / 2) * η ≤ (z₀ (τ₀ + η)).2 := by
    have hge := drift_ge_pca (m := m_G / 2) (by linarith only [hη_pos] : τ₀ ≤ τ₀ + η)
      hz₀_cont.snd.continuousOn fun s hs ↦
        ⟨hz₀_deriv2 s, (hball_V (z₀ s) ((hz₀_ball s
          ⟨by linarith only [hs.1, hη_pos], hs.2.le⟩).trans (half_lt_self hρ₁_pos))).1⟩
    linarith only [hge, hp₁_snd]
  let ψ_S : ℝ × ℝ → ℝ := fun p ↦ max (u_f - p.1) |p.2 - v_sec|
  have hψ_cont : Continuous ψ_S :=
    (continuous_const.sub continuous_fst).max (continuous_snd.sub continuous_const).abs
  obtain ⟨s_m, hs_m, hmin_m⟩ := isCompact_Icc.exists_isMinOn ⟨η, le_rfl, hη_lt_mid.le⟩
    (hψ_cont.comp hz₀_cont).continuousOn
  set d_min := ψ_S (z₀ s_m)
  have hd_min_pos : 0 < d_min := by
    by_contra hle
    have hnp : ψ_S (z₀ s_m) ≤ 0 := not_lt.mp hle
    have h1 : u_f - (z₀ s_m).1 ≤ 0 ∧ |(z₀ s_m).2 - v_sec| ≤ 0 := max_le_iff.mp hnp
    have h2 : (z₀ s_m).2 = v_sec := sub_eq_zero.mp (abs_nonpos_iff.mp h1.2)
    have hmem_s : globalSolution Vtilde hLip (u₀, v_sec) s_m ∈ Ici u_f ×ˢ ({v_sec} : Set ℝ) :=
      ⟨sub_nonpos.mp h1.1, h2⟩
    exact hτ_avoid u₀ hu₀_Icc s_m ⟨lt_of_lt_of_le hη_pos hs_m.1,
      lt_of_le_of_lt hs_m.2 (by linarith only [hη_pos])⟩ hmem_s
  have hd_min_le : ∀ s ∈ Icc η (τ₀ - η), d_min ≤ ψ_S (z₀ s) := isMinOn_iff.mp hmin_m
  set M_exp := Real.exp ((L : ℝ) * (τ_hi + η))
  have hM_exp_pos : 0 < M_exp := Real.exp_pos _
  set ε_flow := min (ρ₁ / 2) (min ((m_G / 2) * η / 2) (d_min / 2))
  have hε_flow_pos : 0 < ε_flow :=
    lt_min (half_pos hρ₁_pos) (lt_min (by positivity) (half_pos hd_min_pos))
  set δ := min (min (u₀ - (u_sec - δ_S)) ((u_sec + δ_S) - u₀)) (ε_flow / M_exp)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (sub_pos.mpr hu₀.1) (sub_pos.mpr hu₀.2)) (div_pos hε_flow_pos hM_exp_pos)
  refine ⟨δ, hδ_pos, fun u hu_dist ↦ ?_⟩
  have hu_abs : |u - u₀| < δ := Real.dist_eq u u₀ ▸ hu_dist
  have hu_Ioo : u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := by
    have h1 : δ ≤ u₀ - (u_sec - δ_S) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (u_sec + δ_S) - u₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith only [(abs_lt.mp hu_abs).1, h1], by linarith only [(abs_lt.mp hu_abs).2, h2]⟩
  have hu_Icc : u ∈ Icc (u_sec - δ_S) (u_sec + δ_S) := Ioo_subset_Icc_self hu_Ioo
  let z := globalSolution Vtilde hLip (u, v_sec)
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (u, v_sec)
  have hflow_bd : ∀ s ∈ Icc 0 (τ_hi + η), dist (z s) (z₀ s) < ε_flow := fun s hs ↦ by
    have hd := dist_globalSolution_le Vtilde hLip (u, v_sec) (u₀, v_sec) s
    have hd0 : dist (u, v_sec) (u₀, v_sec) = |u - u₀| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    have hexp : Real.exp ((L : ℝ) * |s|) ≤ M_exp := by
      rw [abs_of_nonneg hs.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (NNReal.coe_nonneg L))
    have hδ_exp : |u - u₀| * M_exp < ε_flow := by
      have h3 : |u - u₀| < ε_flow / M_exp := lt_of_lt_of_le hu_abs (min_le_right _ _)
      exact (mul_lt_mul_of_pos_right h3 hM_exp_pos).trans_eq (div_mul_cancel₀ _ hM_exp_pos.ne')
    rw [hd0] at hd
    exact (hd.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))).trans_lt hδ_exp
  have hs_lo_mem : τ₀ - η ∈ Icc 0 (τ_hi + η) :=
    ⟨by linarith only [hη_pos, hη_lt_mid], by linarith only [hτ₀_mem.2, hη_pos]⟩
  have hs_hi_mem : τ₀ + η ∈ Icc 0 (τ_hi + η) :=
    ⟨by linarith only [hτ_lo, hτ₀_mem.1, hη_pos], by linarith only [hτ₀_mem.2]⟩
  have hz_lo_lt : (z (τ₀ - η)).2 < v_sec := by
    have hd := (hflow_bd (τ₀ - η) hs_lo_mem).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [Prod.dist_eq] at hd
    have hd2 : |(z (τ₀ - η)).2 - (z₀ (τ₀ - η)).2| < (m_G / 2) * η / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hd
    have hp : 0 < (m_G / 2) * η := mul_pos (half_pos hm_G) hη_pos
    linarith only [hz₀_lo, (abs_lt.mp hd2).2, hp]
  have hz_hi_gt : v_sec < (z (τ₀ + η)).2 := by
    have hd := (hflow_bd (τ₀ + η) hs_hi_mem).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    rw [Prod.dist_eq] at hd
    have hd2 : |(z (τ₀ + η)).2 - (z₀ (τ₀ + η)).2| < (m_G / 2) * η / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hd
    have hp : 0 < (m_G / 2) * η := mul_pos (half_pos hm_G) hη_pos
    linarith only [hz₀_hi, (abs_lt.mp hd2).1, hp]
  obtain ⟨s_hit, hs_hit, hhit_snd⟩ := intermediate_value_Icc
    (by linarith only [hη_pos] : τ₀ - η ≤ τ₀ + η) hz_cont.snd.continuousOn
    ⟨hz_lo_lt.le, hz_hi_gt.le⟩
  dsimp only at hhit_snd
  have hs_hit_Ioo : s_hit ∈ Ioo (τ₀ - η) (τ₀ + η) :=
    ⟨hs_hit.1.lt_of_ne' fun e ↦ hz_lo_lt.ne (e ▸ hhit_snd),
     hs_hit.2.lt_of_ne fun e ↦ hz_hi_gt.ne (e ▸ hhit_snd).symm⟩
  have hhit_uf : u_f < (z s_hit).1 := by
    have hd1 : dist (z s_hit) (z₀ s_hit) < ρ₁ / 2 :=
      (hflow_bd s_hit ⟨hs_lo_mem.1.trans hs_hit.1, hs_hit.2.trans hs_hi_mem.2⟩).trans_le
        (min_le_left _ _)
    have hd2 : dist (z₀ s_hit) p₁ < ρ₁ / 2 := hz₀_ball s_hit hs_hit
    exact (hball_V (z s_hit) ((dist_triangle _ _ _).trans_lt (by linarith only [hd1, hd2]))).2
  have hτ_lt_hi : τ u < τ₀ + η := by
    by_contra hge
    have hle : τ₀ + η ≤ τ u := not_lt.mp hge
    exact hτ_avoid u hu_Icc s_hit
      ⟨by linarith only [hη_pos, hη_lt_mid, hs_hit_Ioo.1], lt_of_lt_of_le hs_hit_Ioo.2 hle⟩
      ⟨hhit_uf.le, hhit_snd⟩
  have hτ_gt_lo : τ₀ - η < τ u := by
    by_contra hle
    have hτu_mem := hτ_mem u hu_Icc
    have hτu_Icc : τ u ∈ Icc η (τ₀ - η) :=
      ⟨by linarith only [hη_lo, hτ_lo, hτu_mem.1], not_lt.mp hle⟩
    have hd := (hflow_bd (τ u) ⟨by linarith only [hη_pos, hτu_Icc.1],
      by linarith only [hτu_Icc.2, hτ₀_mem.2, hη_pos]⟩).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    rw [Prod.dist_eq] at hd
    have hd1 : |(z (τ u)).1 - (z₀ (τ u)).1| < d_min / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : |(z (τ u)).2 - (z₀ (τ u)).2| < d_min / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hd
    have hzu_uf : u_f < (z (τ u)).1 := by linarith only [hu_f, hδ_S, (hP_mem u hu_Icc).1]
    have hzu_snd : (z (τ u)).2 = v_sec := hP_snd u hu_Icc
    have hψ_lt : ψ_S (z₀ (τ u)) < d_min / 2 := max_lt
      (by linarith only [hzu_uf, (abs_lt.mp hd1).2])
      (by rw [abs_lt]; exact ⟨by linarith only [hzu_snd, (abs_lt.mp hd2).2],
        by linarith only [hzu_snd, (abs_lt.mp hd2).1]⟩)
    linarith only [hd_min_le (τ u) hτu_Icc, hψ_lt, hd_min_pos]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hτ_gt_lo, hη_r, hr_pos], by linarith only [hτ_lt_hi, hη_r, hr_pos]⟩

private lemma contracting_poincare_fixedPoint {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L Vtilde) (hV_c2 : ContDiff ℝ 2 Vtilde)
    {u_f u_sec δ_S v_sec m_G M_G τ_lo τ_hi : ℝ} {τ : ℝ → ℝ}
    (hu_f : u_f < u_sec - δ_S) (hδ_S : 0 < δ_S) (hm_G : 0 < m_G) (hMg_ge : m_G ≤ M_G)
    (hτ_lo : 0 < τ_lo)
    (hV2 : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      m_G ≤ (Vtilde (u, v_sec)).2 ∧ (Vtilde (u, v_sec)).2 ≤ M_G)
    (hτ_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), τ u ∈ Icc τ_lo τ_hi)
    (hP_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).1 ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2))
    (hP_snd : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).2 = v_sec)
    (hτ_avoid : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), ∀ s ∈ Ioo 0 (τ u),
      globalSolution Vtilde hLip (u, v_sec) s ∉ Ici u_f ×ˢ ({v_sec} : Set ℝ))
    (hdiv_contr : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (M_G / m_G) *
        Real.exp (∫ s in (0 : ℝ)..(τ u),
          planarDiv Vtilde (globalSolution Vtilde hLip (u, v_sec) s)) ≤ 1 / 2) :
    let P : ℝ → ℝ := fun u ↦ (globalSolution Vtilde hLip (u, v_sec) (τ u)).1
    ∃ u_star ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2),
      P u_star = u_star ∧
      ∀ u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S), ∀ n : ℕ,
        P^[n] u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) ∧
        |P^[n] u - u_star| ≤ (1 / 2 : ℝ) ^ n * |u - u_star| := by
  intro P
  have hMg_pos : 0 < M_G := lt_of_lt_of_le hm_G hMg_ge
  have hP_deriv : ∀ u₀ ∈ Ioo (u_sec - δ_S) (u_sec + δ_S),
      ∃ d : ℝ, HasDerivAt P d u₀ ∧ 0 ≤ d ∧ d ≤ 1 / 2 := fun u₀ hu₀ ↦ by
    have hu₀_Icc : u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S) := Ioo_subset_Icc_self hu₀
    have hcont : ContinuousAt τ u₀ :=
      continuousAt_firstReturn_time hLip hu_f hδ_S hm_G hτ_lo
        (fun u hu ↦ (hV2 u hu).1) hτ_mem hP_mem hP_snd hτ_avoid hu₀
    have hhit : ∀ᶠ u in 𝓝 u₀, (globalSolution Vtilde hLip (u, v_sec) (τ u)).2 = v_sec := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu using hP_snd u (Ioo_subset_Icc_self hu)
    set q₁ := globalSolution Vtilde hLip (u₀, v_sec) (τ u₀)
    have hq₁_Icc : q₁.1 ∈ Icc (u_sec - δ_S) (u_sec + δ_S) :=
      ⟨by linarith only [(hP_mem u₀ hu₀_Icc).1, hδ_S],
       by linarith only [(hP_mem u₀ hu₀_Icc).2, hδ_S]⟩
    have hq₁_V2 : m_G ≤ (Vtilde q₁).2 := by
      have heq : q₁ = (q₁.1, v_sec) := Prod.ext rfl (hP_snd u₀ hu₀_Icc)
      rw [heq]; exact (hV2 q₁.1 hq₁_Icc).1
    have hhd := hasDerivAt_horizontalPoincare hLip hV_c2 rfl hcont hhit
      (lt_of_lt_of_le hm_G hq₁_V2).ne'
    have hrat_le : (Vtilde (u₀, v_sec)).2 / (Vtilde q₁).2 ≤ M_G / m_G :=
      div_le_div₀ hMg_pos.le (hV2 u₀ hu₀_Icc).2 hm_G hq₁_V2
    have hrat_nn : 0 ≤ (Vtilde (u₀, v_sec)).2 / (Vtilde q₁).2 :=
      div_nonneg (hm_G.le.trans (hV2 u₀ hu₀_Icc).1) (hm_G.le.trans hq₁_V2)
    refine ⟨_, hhd, mul_nonneg hrat_nn (Real.exp_pos _).le, ?_⟩
    exact (mul_le_mul_of_nonneg_right hrat_le (Real.exp_pos _).le).trans (hdiv_contr u₀ hu₀_Icc)
  have hP_cont : ∀ u₀ ∈ Ioo (u_sec - δ_S) (u_sec + δ_S), ContinuousAt P u₀ :=
    fun u₀ hu₀ ↦ (hP_deriv u₀ hu₀).choose_spec.1.continuousAt
  have hP_lip : ∀ u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S),
      ∀ v ∈ Ioo (u_sec - δ_S) (u_sec + δ_S), |P u - P v| ≤ (1 / 2 : ℝ) * |u - v| := by
    have hle_case : ∀ a b, a ≤ b → a ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) →
        b ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) → |P b - P a| ≤ (1 / 2 : ℝ) * (b - a) :=
      fun a b hab ha hb ↦ by
        have hsub : Icc a b ⊆ Ioo (u_sec - δ_S) (u_sec + δ_S) :=
          fun x hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
        have hc : ContinuousOn P (Icc a b) :=
          fun x hx ↦ (hP_cont x (hsub hx)).continuousWithinAt
        have hlo := drift_ge_pca (ψ' := deriv P) (m := 0) hab hc fun x hx ↦ by
          obtain ⟨d, hd, hd0, _⟩ := hP_deriv x (hsub (Ioo_subset_Icc_self hx))
          exact ⟨hd.differentiableAt.hasDerivAt, hd.deriv.symm ▸ hd0⟩
        have hhi := drift_le_pca (ψ' := deriv P) (M := 1 / 2) hab hc fun x hx ↦ by
          obtain ⟨d, hd, _, hd1⟩ := hP_deriv x (hsub (Ioo_subset_Icc_self hx))
          exact ⟨hd.differentiableAt.hasDerivAt, hd.deriv.symm ▸ hd1⟩
        exact abs_le.mpr ⟨by linarith only [hlo, hab], by linarith only [hhi]⟩
    intro u hu v hv
    rcases le_total u v with hle | hge
    · rw [abs_sub_comm (P u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hle_case u v hle hu hv
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact hle_case v u hge hv hu
  set a_J := u_sec - 3 * δ_S / 4
  set b_J := u_sec + 3 * δ_S / 4
  have hJ_sub : Icc a_J b_J ⊆ Ioo (u_sec - δ_S) (u_sec + δ_S) := fun u hu ↦
    ⟨by dsimp [a_J] at hu; linarith only [hu.1, hδ_S],
     by dsimp [b_J] at hu; linarith only [hu.2, hδ_S]⟩
  have hPa_gt : 0 ≤ P a_J - a_J := by
    have hm := hP_mem a_J (Ioo_subset_Icc_self (hJ_sub ⟨le_rfl, by dsimp [a_J, b_J]; linarith⟩))
    dsimp [a_J]; linarith only [hm.1, hδ_S]
  have hPb_lt : P b_J - b_J ≤ 0 := by
    have hm := hP_mem b_J (Ioo_subset_Icc_self (hJ_sub ⟨by dsimp [a_J, b_J]; linarith, le_rfl⟩))
    dsimp [b_J]; linarith only [hm.2, hδ_S]
  have hP_cont_J : ContinuousOn P (Icc a_J b_J) :=
    fun u hu ↦ (hP_cont u (hJ_sub hu)).continuousWithinAt
  obtain ⟨u_star, hu_star_J, hfix_sub⟩ := intermediate_value_Icc'
    (f := fun u ↦ P u - u) (by dsimp [a_J, b_J]; linarith only [hδ_S] : a_J ≤ b_J)
    (hP_cont_J.sub continuousOn_id) ⟨hPb_lt, hPa_gt⟩
  have hfix : P u_star = u_star := sub_eq_zero.mp hfix_sub
  have hu_star_Ioo : u_star ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := hJ_sub hu_star_J
  have hu_star_half : u_star ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2) :=
    hfix ▸ hP_mem u_star (Ioo_subset_Icc_self hu_star_Ioo)
  refine ⟨u_star, hu_star_half, hfix, fun u hu n ↦ ?_⟩
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hmem_next : P (P^[n] u) ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := by
      have hm := hP_mem (P^[n] u) (Ioo_subset_Icc_self ih.1)
      exact ⟨by linarith only [hm.1, hδ_S], by linarith only [hm.2, hδ_S]⟩
    refine ⟨hmem_next, ?_⟩
    calc |P (P^[n] u) - u_star| = |P (P^[n] u) - P u_star| := by rw [hfix]
      _ ≤ (1 / 2 : ℝ) * |P^[n] u - u_star| := hP_lip (P^[n] u) ih.1 u_star hu_star_Ioo
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * |u - u_star|) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
      _ = (1 / 2 : ℝ) ^ (n + 1) * |u - u_star| := by ring

private lemma isOpen_poincareBasin {U₀ : Set (ℝ × ℝ)} {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L Vtilde) (hU₀_open : IsOpen U₀)
    {u_sec δ_S v_sec m_G : ℝ} (hm_G : 0 < m_G)
    (hV2_lo : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), m_G ≤ (Vtilde (u, v_sec)).2) :
    IsOpen {z₀ ∈ U₀ | ∃ t_hit > 0,
      (∀ s ∈ Icc 0 t_hit, globalSolution Vtilde hLip z₀ s ∈ U₀) ∧
      globalSolution Vtilde hLip z₀ t_hit ∈
        Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ)} := by
  rw [Metric.isOpen_iff]
  rintro z₀ ⟨_, t_hit, ht_hit_pos, htraj_U₀, hhit_sec⟩
  let z := globalSolution Vtilde hLip z₀
  have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip z₀
  obtain ⟨ρ_U, hρ_U_pos, htube_U⟩ := exists_tube_radius_of_isCompact hU₀_open
    (isCompact_Icc.image hz_cont)
    (by rintro _ ⟨s, hs, rfl⟩; exact htraj_U₀ s hs)
  set p₁ := z t_hit
  have hp₁_U₀ : p₁ ∈ U₀ := htraj_U₀ t_hit ⟨ht_hit_pos.le, le_rfl⟩
  have hp₁_u : p₁.1 ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := hhit_sec.1
  have hp₁_v : p₁.2 = v_sec := hhit_sec.2
  have hp₁_V2 : m_G ≤ (Vtilde p₁).2 := by
    have heq : p₁ = (p₁.1, v_sec) := Prod.ext rfl hp₁_v
    rw [heq]; exact hV2_lo p₁.1 (Ioo_subset_Icc_self hp₁_u)
  obtain ⟨ρ_p, hρ_p_pos, hball_p_U₀⟩ := Metric.isOpen_iff.mp hU₀_open p₁ hp₁_U₀
  obtain ⟨ρ_V, hρ_V_pos, hV_cont⟩ := Metric.continuousAt_iff.mp
    (hLip.continuous.continuousAt (x := p₁)) (m_G / 2) (half_pos hm_G)
  set ρ₁ := min (min (ρ_U / 2) ρ_p)
    (min ρ_V (min (p₁.1 - (u_sec - δ_S)) ((u_sec + δ_S) - p₁.1)))
  have hρ₁_pos : 0 < ρ₁ := lt_min (lt_min (half_pos hρ_U_pos) hρ_p_pos)
    (lt_min hρ_V_pos (lt_min (sub_pos.mpr hp₁_u.1) (sub_pos.mpr hp₁_u.2)))
  obtain ⟨η₀, hη₀_pos, hz_near⟩ := Metric.continuousAt_iff.mp
    (hz_cont.continuousAt (x := t_hit)) (ρ₁ / 2) (half_pos hρ₁_pos)
  set η := min (t_hit / 2) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos ht_hit_pos) (half_pos hη₀_pos)
  have hz_ball : ∀ s ∈ Icc (t_hit - η) (t_hit + η), dist (z s) p₁ < ρ₁ / 2 := fun s hs ↦
    hz_near (by
      have h1 : η ≤ η₀ / 2 := min_le_right _ _
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hs.1, h1, hη₀_pos], by linarith only [hs.2, h1, hη₀_pos]⟩)
  have hz_V2 : ∀ q, dist q p₁ < ρ₁ → m_G / 2 ≤ (Vtilde q).2 := fun q hq ↦ by
    have hd := hV_cont (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Prod.dist_eq] at hd
    have hd2 : |(Vtilde q).2 - (Vtilde p₁).2| < m_G / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hd
    linarith only [(abs_lt.mp hd2).1, hp₁_V2]
  have hz_deriv2 : ∀ s, HasDerivAt (fun t ↦ (z t).2) (Vtilde (z s)).2 s := fun s ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_globalSolution Vtilde hLip z₀ s)
  have hz_lo : (z (t_hit - η)).2 ≤ v_sec - (m_G / 2) * η := by
    have hge := drift_ge_pca (m := m_G / 2) (by linarith only [hη_pos] : t_hit - η ≤ t_hit)
      hz_cont.snd.continuousOn fun s hs ↦
        ⟨hz_deriv2 s, hz_V2 (z s) ((hz_ball s ⟨hs.1.le, by linarith only [hs.2, hη_pos]⟩).trans
          (half_lt_self hρ₁_pos))⟩
    linarith only [hge, hp₁_v]
  have hz_hi : v_sec + (m_G / 2) * η ≤ (z (t_hit + η)).2 := by
    have hge := drift_ge_pca (m := m_G / 2) (by linarith only [hη_pos] : t_hit ≤ t_hit + η)
      hz_cont.snd.continuousOn fun s hs ↦
        ⟨hz_deriv2 s, hz_V2 (z s) ((hz_ball s ⟨by linarith only [hs.1, hη_pos], hs.2.le⟩).trans
          (half_lt_self hρ₁_pos))⟩
    linarith only [hge, hp₁_v]
  set M_exp := Real.exp ((L : ℝ) * (t_hit + η))
  have hM_exp_pos : 0 < M_exp := Real.exp_pos _
  set ε_flow := min (ρ₁ / 2) ((m_G / 2) * η / 2)
  have hε_flow_pos : 0 < ε_flow := lt_min (half_pos hρ₁_pos) (by positivity)
  set r₀ := ε_flow / M_exp
  refine ⟨r₀, div_pos hε_flow_pos hM_exp_pos, fun w₀ hw₀ ↦ ?_⟩
  let zw := globalSolution Vtilde hLip w₀
  have hzw_cont : Continuous zw := continuous_globalSolution_apply Vtilde hLip w₀
  have hflow_bd : ∀ s ∈ Icc 0 (t_hit + η), dist (zw s) (z s) < ε_flow := fun s hs ↦ by
    have hd := dist_globalSolution_le Vtilde hLip w₀ z₀ s
    have hexp : Real.exp ((L : ℝ) * |s|) ≤ M_exp := by
      rw [abs_of_nonneg hs.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (NNReal.coe_nonneg L))
    have hr_exp : dist w₀ z₀ * M_exp < ε_flow :=
      (mul_lt_mul_of_pos_right (Metric.mem_ball.mp hw₀) hM_exp_pos).trans_eq
        (div_mul_cancel₀ _ hM_exp_pos.ne')
    exact (hd.trans (mul_le_mul_of_nonneg_left hexp dist_nonneg)).trans_lt hr_exp
  have hη_thit : η ≤ t_hit / 2 := min_le_left _ _
  have hzw_lo : (zw (t_hit - η)).2 < v_sec := by
    have hd := (hflow_bd (t_hit - η) ⟨by linarith only [hη_thit, ht_hit_pos],
      by linarith only [hη_pos]⟩).trans_le (min_le_right _ _)
    rw [Prod.dist_eq] at hd
    have hd2 : |(zw (t_hit - η)).2 - (z (t_hit - η)).2| < (m_G / 2) * η / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hd
    have hp : 0 < (m_G / 2) * η := mul_pos (half_pos hm_G) hη_pos
    linarith only [hz_lo, (abs_lt.mp hd2).2, hp]
  have hzw_hi : v_sec < (zw (t_hit + η)).2 := by
    have hd := (hflow_bd (t_hit + η) ⟨by linarith only [ht_hit_pos, hη_pos], le_rfl⟩).trans_le
      (min_le_right _ _)
    rw [Prod.dist_eq] at hd
    have hd2 : |(zw (t_hit + η)).2 - (z (t_hit + η)).2| < (m_G / 2) * η / 2 :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_right _ _) hd
    have hp : 0 < (m_G / 2) * η := mul_pos (half_pos hm_G) hη_pos
    linarith only [hz_hi, (abs_lt.mp hd2).1, hp]
  obtain ⟨t_w, ht_w, htw_snd⟩ := intermediate_value_Icc
    (by linarith only [hη_pos] : t_hit - η ≤ t_hit + η) hzw_cont.snd.continuousOn
    ⟨hzw_lo.le, hzw_hi.le⟩
  dsimp only at htw_snd
  have htw_pos : 0 < t_w := by linarith only [ht_w.1, hη_thit, ht_hit_pos]
  have htraj_w : ∀ s ∈ Icc 0 t_w, zw s ∈ U₀ := fun s hs ↦ by
    rcases le_or_gt s t_hit with hle | hgt
    · have hd : dist (zw s) (z s) < ρ_U := by
        have h1 : dist (zw s) (z s) < ρ₁ / 2 :=
          lt_of_lt_of_le (hflow_bd s ⟨hs.1, hle.trans (by linarith only [hη_pos])⟩)
            (min_le_left _ _)
        have h2 : ρ₁ ≤ ρ_U / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith only [h1, h2, hρ_U_pos]
      exact htube_U (z s) ⟨s, ⟨hs.1, hle⟩, rfl⟩ (zw s) hd
    · have hd1 : dist (zw s) (z s) < ρ₁ / 2 :=
        (hflow_bd s ⟨hs.1, hs.2.trans ht_w.2⟩).trans_le (min_le_left _ _)
      have hd2 : dist (z s) p₁ < ρ₁ / 2 :=
        hz_ball s ⟨by linarith only [hgt, hη_pos], hs.2.trans ht_w.2⟩
      have hd_p : dist (zw s) p₁ < ρ_p :=
        ((dist_triangle _ _ _).trans_lt (by linarith only [hd1, hd2])).trans_le
          ((min_le_left _ _).trans (min_le_right _ _))
      exact hball_p_U₀ hd_p
  have htw_p1 : dist (zw t_w) p₁ < ρ₁ := by
    have hd1 : dist (zw t_w) (z t_w) < ρ₁ / 2 :=
      (hflow_bd t_w ⟨htw_pos.le, ht_w.2⟩).trans_le (min_le_left _ _)
    have hd2 : dist (z t_w) p₁ < ρ₁ / 2 := hz_ball t_w ht_w
    exact (dist_triangle _ _ _).trans_lt (by linarith only [hd1, hd2])
  have htw_u : (zw t_w).1 ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := by
    rw [Prod.dist_eq] at htw_p1
    have hd1 : |(zw t_w).1 - p₁.1| < ρ₁ :=
      Real.dist_eq _ _ ▸ lt_of_le_of_lt (le_max_left _ _) htw_p1
    have hr1 : ρ₁ ≤ p₁.1 - (u_sec - δ_S) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr2 : ρ₁ ≤ (u_sec + δ_S) - p₁.1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith only [(abs_lt.mp hd1).1, hr1], by linarith only [(abs_lt.mp hd1).2, hr2]⟩
  exact ⟨by simpa [zw, globalSolution_zero] using htraj_w 0 ⟨le_rfl, htw_pos.le⟩,
    t_w, htw_pos, htraj_w, htw_u, htw_snd⟩

private lemma exists_return_interval {S : ℕ → ℝ} {t_hit : ℝ} (hS0 : S 0 = t_hit) :
    ∀ (N : ℕ) {s : ℝ}, t_hit ≤ s → s ≤ S (N + 1) → ∃ n ≤ N, S n ≤ s ∧ s ≤ S (n + 1) := by
  intro N
  induction N with
  | zero =>
    intro s hs0 hs1
    exact ⟨0, le_rfl, hS0 ▸ hs0, hs1⟩
  | succ N ih =>
    intro s hs0 hs1
    rcases le_or_gt s (S (N + 1)) with hle | hgt
    · obtain ⟨n, hn, h1, h2⟩ := ih hs0 hle
      exact ⟨n, hn.trans (Nat.le_succ N), h1, h2⟩
    · exact ⟨N + 1, le_rfl, hgt.le, hs1⟩

private lemma attraction_on_poincareBasin {U₀ U_ext : Set (ℝ × ℝ)} {F Vtilde : ℝ × ℝ → ℝ × ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L Vtilde) {ε u_sec δ_S v_sec u_star τ_lo τ_hi : ℝ}
    {τ : ℝ → ℝ} (hε : 0 < ε) (hU₀_ext : U₀ ⊆ U_ext)
    (hF_eq : ∀ p ∈ U_ext, F p = ε • Vtilde p)
    (hτ_lo : 0 < τ_lo) (hτ_le : τ_lo ≤ τ_hi)
    (hτ_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), τ u ∈ Icc τ_lo τ_hi)
    (hP_snd : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).2 = v_sec)
    (hτ_U₀ : ∀ u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S), ∀ s ∈ Icc 0 (τ u),
      globalSolution Vtilde hLip (u, v_sec) s ∈ U₀)
    (hcontr : ∀ u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S), ∀ n : ℕ,
      (fun w ↦ (globalSolution Vtilde hLip (w, v_sec) (τ w)).1)^[n] u ∈
        Ioo (u_sec - δ_S) (u_sec + δ_S) ∧
      |(fun w ↦ (globalSolution Vtilde hLip (w, v_sec) (τ w)).1)^[n] u - u_star| ≤
        (1 / 2 : ℝ) ^ n * |u - u_star|)
    {z₀ : ℝ × ℝ} {t_hit : ℝ} (ht_hit_pos : 0 < t_hit)
    (htraj_hit : ∀ s ∈ Icc 0 t_hit, globalSolution Vtilde hLip z₀ s ∈ U₀)
    (hhit_sec : globalSolution Vtilde hLip z₀ t_hit ∈
      Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ)) :
    let z : ℝ → ℝ × ℝ := fun t ↦ globalSolution Vtilde hLip z₀ (ε * t)
    let Γ_ε : Set (ℝ × ℝ) := Set.range (fun t ↦ globalSolution Vtilde hLip (u_star, v_sec) (ε * t))
    IsGlobalForwardODESol F U₀ z₀ z ∧
    Tendsto (fun t ↦ Metric.infDist (z t) Γ_ε) atTop (𝓝 0) ∧
    ∃ T_seq : ℕ → ℝ, (∀ n, 0 ≤ T_seq n) ∧
      Tendsto (fun n ↦ z (T_seq n)) atTop (𝓝 (u_star, v_sec)) := by
  intro z Γ_ε
  let P : ℝ → ℝ := fun w ↦ (globalSolution Vtilde hLip (w, v_sec) (τ w)).1
  set u₀ := (globalSolution Vtilde hLip z₀ t_hit).1
  have hu₀_Ioo : u₀ ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := hhit_sec.1
  have hhit_eq : globalSolution Vtilde hLip z₀ t_hit = (u₀, v_sec) := Prod.ext rfl hhit_sec.2
  let S : ℕ → ℝ := fun n ↦ Nat.rec t_hit (fun k sk ↦ sk + τ (P^[k] u₀)) n
  have hS_zero : S 0 = t_hit := rfl
  have hS_succ : ∀ n, S (n + 1) = S n + τ (P^[n] u₀) := fun _ ↦ rfl
  have hPn_Icc : ∀ n, P^[n] u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S) :=
    fun n ↦ Ioo_subset_Icc_self (hcontr u₀ hu₀_Ioo n).1
  have hS_bds : ∀ n : ℕ,
      t_hit + (n : ℝ) * τ_lo ≤ S n ∧ S n ≤ t_hit + (n : ℝ) * τ_hi ∧
      globalSolution Vtilde hLip z₀ (S n) = (P^[n] u₀, v_sec) := by
    intro n
    induction n with
    | zero => simp [hS_zero, hhit_eq]
    | succ n ih =>
      have hτn := hτ_mem (P^[n] u₀) (hPn_Icc n)
      refine ⟨?_, ?_, ?_⟩
      · rw [hS_succ, Nat.cast_succ, add_mul, one_mul]
        linarith only [ih.1, hτn.1]
      · rw [hS_succ, Nat.cast_succ, add_mul, one_mul]
        linarith only [ih.2.1, hτn.2]
      · rw [hS_succ, globalSolution_add, ih.2.2, Function.iterate_succ_apply']
        exact Prod.ext rfl (hP_snd (P^[n] u₀) (hPn_Icc n))
  have htraj_all : ∀ s ≥ (0 : ℝ), globalSolution Vtilde hLip z₀ s ∈ U₀ := fun s hs ↦ by
    rcases le_or_gt s t_hit with hle | hgt
    · exact htraj_hit s ⟨hs, hle⟩
    · set N := ⌈(s - t_hit) / τ_lo⌉₊
      have hs_le_SN : s ≤ S (N + 1) := by
        have h1 : (s - t_hit) / τ_lo ≤ (N : ℝ) := Nat.le_ceil _
        have h2 : s - t_hit ≤ (N : ℝ) * τ_lo := (div_le_iff₀ hτ_lo).mp h1
        have h3 := (hS_bds (N + 1)).1
        rw [Nat.cast_succ, add_mul, one_mul] at h3
        linarith only [h2, h3, hτ_lo]
      obtain ⟨n, _, hSn_le, hs_le_next⟩ := exists_return_interval hS_zero N hgt.le hs_le_SN
      have hr_mem : s - S n ∈ Icc 0 (τ (P^[n] u₀)) :=
        ⟨sub_nonneg.mpr hSn_le, by rw [hS_succ] at hs_le_next; linarith only [hs_le_next]⟩
      have heq : globalSolution Vtilde hLip z₀ s =
          globalSolution Vtilde hLip (P^[n] u₀, v_sec) (s - S n) := by
        rw [← (hS_bds n).2.2, ← globalSolution_add, add_sub_cancel]
      rw [heq]
      exact hτ_U₀ (P^[n] u₀) (hcontr u₀ hu₀_Ioo n).1 (s - S n) hr_mem
  have hz_sol : IsGlobalForwardODESol F U₀ z₀ z := by
    refine ⟨by simp [z, globalSolution_zero], fun t ht ↦ htraj_all (ε * t) (mul_nonneg hε.le ht),
      fun t ht ↦ ?_⟩
    have hmem_ext : z t ∈ U_ext := hU₀_ext (htraj_all (ε * t) (mul_nonneg hε.le ht))
    have hd : HasDerivAt z (ε • Vtilde (z t)) t :=
      (hasDerivAt_globalSolution Vtilde hLip z₀ (ε * t)).scomp t
        (by simpa [mul_one] using (hasDerivAt_id' t).const_mul ε)
    rw [← hF_eq (z t) hmem_ext] at hd
    exact hd.hasDerivWithinAt
  have hattr : Tendsto (fun t ↦ Metric.infDist (z t) Γ_ε) atTop (𝓝 0) := by
    set C_d := |u₀ - u_star| * Real.exp ((L : ℝ) * τ_hi) + 1
    have hC_d_pos : 0 < C_d := by positivity
    have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * C_d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const C_d
    rw [Metric.tendsto_atTop] at hgeom ⊢
    intro r hr_pos
    obtain ⟨N₀, hN₀⟩ := hgeom r hr_pos
    refine ⟨(t_hit + ((N₀ : ℝ) + 1) * τ_hi) / ε, fun t ht ↦ ?_⟩
    have hs_ge : t_hit + ((N₀ : ℝ) + 1) * τ_hi ≤ ε * t := by
      have hm := mul_le_mul_of_nonneg_left ht hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hm
    have hτ_hi_pos : 0 < τ_hi := lt_of_lt_of_le hτ_lo hτ_le
    have hs_gt : t_hit < ε * t := by
      have hp : 0 < ((N₀ : ℝ) + 1) * τ_hi := mul_pos (by positivity) hτ_hi_pos
      linarith only [hs_ge, hp]
    set N := ⌈(ε * t - t_hit) / τ_lo⌉₊
    have hs_le_SN : ε * t ≤ S (N + 1) := by
      have h1 : ε * t - t_hit ≤ (N : ℝ) * τ_lo := (div_le_iff₀ hτ_lo).mp (Nat.le_ceil _)
      have h2 := (hS_bds (N + 1)).1
      rw [Nat.cast_succ, add_mul, one_mul] at h2
      linarith only [h1, h2, hτ_lo]
    obtain ⟨n, _, hSn_le, hs_le_next⟩ := exists_return_interval hS_zero N hs_gt.le hs_le_SN
    have hn_ge : N₀ ≤ n := by
      have hSn1_hi := (hS_bds (n + 1)).2.1
      rw [Nat.cast_succ] at hSn1_hi
      have hle_mul : ((N₀ : ℝ) + 1) * τ_hi ≤ ((n : ℝ) + 1) * τ_hi := by
        linarith only [hs_ge, hs_le_next, hSn1_hi]
      have hle_real : (N₀ : ℝ) ≤ (n : ℝ) := by
        have h1 := le_of_mul_le_mul_right hle_mul hτ_hi_pos
        linarith only [h1]
      exact Nat.cast_le.mp hle_real
    set r_rem := ε * t - S n
    have hr_rem_mem : r_rem ∈ Icc 0 τ_hi :=
      ⟨sub_nonneg.mpr hSn_le,
       (by rw [hS_succ] at hs_le_next; dsimp [r_rem]; linarith only [hs_le_next] :
         r_rem ≤ τ (P^[n] u₀)).trans (hτ_mem (P^[n] u₀) (hPn_Icc n)).2⟩
    have hzt_eq : z t = globalSolution Vtilde hLip (P^[n] u₀, v_sec) r_rem := by
      dsimp only [z, r_rem]
      rw [← (hS_bds n).2.2, ← globalSolution_add, add_sub_cancel]
    have hmem_Γ : globalSolution Vtilde hLip (u_star, v_sec) r_rem ∈ Γ_ε :=
      ⟨r_rem / ε, by dsimp only [Γ_ε]; rw [mul_div_cancel₀ _ hε.ne']⟩
    have hd_le : Metric.infDist (z t) Γ_ε ≤ (1 / 2 : ℝ) ^ n * C_d := by
      refine (Metric.infDist_le_dist_of_mem hmem_Γ).trans ?_
      rw [hzt_eq]
      have hd1 := dist_globalSolution_le Vtilde hLip (P^[n] u₀, v_sec) (u_star, v_sec) r_rem
      have hd0 : dist (P^[n] u₀, v_sec) (u_star, v_sec) = |P^[n] u₀ - u_star| := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      have hexp : Real.exp ((L : ℝ) * |r_rem|) ≤ Real.exp ((L : ℝ) * τ_hi) := by
        rw [abs_of_nonneg hr_rem_mem.1]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_rem_mem.2 (NNReal.coe_nonneg L))
      rw [hd0] at hd1
      have hd2 := hd1.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
      have hd3 := mul_le_mul_of_nonneg_right (hcontr u₀ hu₀_Ioo n).2
        (Real.exp_pos ((L : ℝ) * τ_hi)).le
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
      dsimp [C_d]
      nlinarith only [hd2, hd3, hpow_nn]
    have hlt_r := hN₀ n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) n) hC_d_pos.le)]
      at hlt_r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hd_le.trans_lt hlt_r
  refine ⟨hz_sol, hattr, fun n ↦ S n / ε, fun n ↦ ?_, ?_⟩
  · have hSn_nn : 0 ≤ S n := by
      have h1 := (hS_bds n).1
      have h2 : 0 ≤ (n : ℝ) * τ_lo := mul_nonneg (Nat.cast_nonneg n) hτ_lo.le
      linarith only [ht_hit_pos, h1, h2]
    exact div_nonneg hSn_nn hε.le
  · have heq_seq : (fun n ↦ z (S n / ε)) = fun n ↦ (P^[n] u₀, v_sec) := by
      ext n <;> simp only [z, mul_div_cancel₀ _ hε.ne', (hS_bds n).2.2]
    rw [heq_seq]
    have hu_lim : Tendsto (fun n ↦ P^[n] u₀) atTop (𝓝 u_star) := by
      rw [Metric.tendsto_atTop]
      intro r hr_pos
      have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |u₀ - u_star|) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const |u₀ - u_star|
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hgeom r hr_pos
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have h1 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (pow_nonneg (by norm_num) n) (abs_nonneg _))] at h1
      rw [Real.dist_eq]
      exact (hcontr u₀ hu₀_Ioo n).2.trans_lt h1
    exact hu_lim.prodMk_nhds tendsto_const_nhds

/-- **Attracting periodic orbit and uniqueness from a contracting horizontal Poincaré map**:
constructs the fixed point $u_*$, nonconstant periodic orbit $\gamma_\varepsilon$, open basin
$W_\varepsilon$, asymptotic attraction, and uniqueness among periodic orbits in $U_0$ meeting
$W_\varepsilon$. -/
theorem exists_attracting_periodicOrbit_of_horizontalPoincare
    {U₀ U_ext : Set (ℝ × ℝ)} {F Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hU₀_open : IsOpen U₀) (hU₀_ext : U₀ ⊆ U_ext) (hF_lip : LocallyLipschitzOn U_ext F)
    (hLip : LipschitzWith L Vtilde) (hV_c2 : ContDiff ℝ 2 Vtilde)
    {ε u_f u_sec δ_S v_sec m_G M_G τ_lo τ_hi : ℝ} {τ : ℝ → ℝ}
    (hε : 0 < ε) (hu_f : u_f < u_sec - δ_S) (hδ_S : 0 < δ_S)
    (hm_G : 0 < m_G) (hMg_ge : m_G ≤ M_G) (hτ_lo : 0 < τ_lo) (hτ_le : τ_lo ≤ τ_hi)
    (hsec_U₀ : Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ) ⊆ U₀)
    (hF_eq : ∀ p ∈ U_ext, F p = ε • Vtilde p)
    (hV2 : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      m_G ≤ (Vtilde (u, v_sec)).2 ∧ (Vtilde (u, v_sec)).2 ≤ M_G)
    (hτ_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), τ u ∈ Icc τ_lo τ_hi)
    (hP_mem : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).1 ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2))
    (hP_snd : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (globalSolution Vtilde hLip (u, v_sec) (τ u)).2 = v_sec)
    (hτ_U₀ : ∀ u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S), ∀ s ∈ Icc 0 (τ u),
      globalSolution Vtilde hLip (u, v_sec) s ∈ U₀)
    (hτ_avoid : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), ∀ s ∈ Ioo 0 (τ u),
      globalSolution Vtilde hLip (u, v_sec) s ∉ Ici u_f ×ˢ ({v_sec} : Set ℝ))
    (hdiv_contr : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      (M_G / m_G) *
        Real.exp (∫ s in (0 : ℝ)..(τ u),
          planarDiv Vtilde (globalSolution Vtilde hLip (u, v_sec) s)) ≤ 1 / 2) :
    ∃ u_star ∈ Ioo (u_sec - δ_S / 2) (u_sec + δ_S / 2),
      ∃ T_ε > (0 : ℝ), ∃ γ_ε : ℝ → ℝ × ℝ, ∃ W_ε : Set (ℝ × ℝ),
        (globalSolution Vtilde hLip (u_star, v_sec) (τ u_star)).1 = u_star ∧
        T_ε = τ u_star / ε ∧
        (∀ t : ℝ, γ_ε t = globalSolution Vtilde hLip (u_star, v_sec) (ε * t)) ∧
        Periodic γ_ε T_ε ∧
        (∀ t : ℝ, HasDerivAt γ_ε (F (γ_ε t)) t) ∧
        (∃ t₁ t₂ : ℝ, γ_ε t₁ ≠ γ_ε t₂) ∧
        Set.range γ_ε =
          (fun s ↦ globalSolution Vtilde hLip (u_star, v_sec) s) '' Icc 0 (τ u_star) ∧
        IsOpen W_ε ∧ Set.range γ_ε ⊆ W_ε ∧ W_ε ⊆ U₀ ∧
        (∀ z₀ ∈ U₀, (∃ t_hit ≥ (0 : ℝ),
          (∀ s ∈ Icc 0 t_hit, globalSolution Vtilde hLip z₀ s ∈ U₀) ∧
          globalSolution Vtilde hLip z₀ t_hit ∈
            Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ)) → z₀ ∈ W_ε) ∧
        (∀ z₀ ∈ W_ε,
          let z := fun t ↦ globalSolution Vtilde hLip z₀ (ε * t)
          z 0 = z₀ ∧ (∀ t ≥ (0 : ℝ), z t ∈ U₀) ∧
          (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (F (z t)) (Ici 0) t) ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (Set.range γ_ε)) atTop (𝓝 0)) ∧
        (∀ {γ' : ℝ → ℝ × ℝ} {T' : ℝ}, 0 < T' → Periodic γ' T' →
          (∀ t : ℝ, HasDerivAt γ' (F (γ' t)) t) → Set.range γ' ⊆ U₀ →
          (∃ t₀ : ℝ, γ' t₀ ∈ W_ε) → Set.range γ' = Set.range γ_ε) := by
  obtain ⟨u_star, hu_star_half, hfix, hcontr⟩ := contracting_poincare_fixedPoint
    hLip hV_c2 hu_f hδ_S hm_G hMg_ge hτ_lo hV2 hτ_mem hP_mem hP_snd hτ_avoid hdiv_contr
  have hu_star_Ioo : u_star ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) :=
    ⟨by linarith only [hu_star_half.1, hδ_S], by linarith only [hu_star_half.2, hδ_S]⟩
  have hu_star_Icc : u_star ∈ Icc (u_sec - δ_S) (u_sec + δ_S) := Ioo_subset_Icc_self hu_star_Ioo
  set T_slow := τ u_star
  have hT_slow_pos : 0 < T_slow := lt_of_lt_of_le hτ_lo (hτ_mem u_star hu_star_Icc).1
  let γ_slow : ℝ → ℝ × ℝ := fun s ↦ globalSolution Vtilde hLip (u_star, v_sec) s
  have hγ_slow_T : γ_slow T_slow = (u_star, v_sec) :=
    Prod.ext hfix (hP_snd u_star hu_star_Icc)
  have hper_slow : Periodic γ_slow T_slow := fun s ↦ by
    dsimp only [γ_slow]
    rw [add_comm s T_slow, globalSolution_add]
    change globalSolution Vtilde hLip (γ_slow T_slow) s = _
    rw [hγ_slow_T]
  have hγ_slow_U₀ : ∀ s : ℝ, γ_slow s ∈ U₀ := fun s ↦ by
    obtain ⟨r, hr, heq⟩ := periodic_exists_mem_Icc_pca hT_slow_pos hper_slow s
    exact heq ▸ hτ_U₀ u_star hu_star_Ioo r hr
  set T_ε := T_slow / ε
  have hT_ε_pos : 0 < T_ε := div_pos hT_slow_pos hε
  let γ_ε : ℝ → ℝ × ℝ := fun t ↦ γ_slow (ε * t)
  have hper_ε : Periodic γ_ε T_ε := fun t ↦ by
    dsimp only [γ_ε, T_ε]
    rw [mul_add, mul_div_cancel₀ _ hε.ne']
    exact hper_slow (ε * t)
  have hγ_ε_deriv : ∀ t : ℝ, HasDerivAt γ_ε (F (γ_ε t)) t := fun t ↦ by
    have hd : HasDerivAt γ_ε (ε • Vtilde (γ_ε t)) t :=
      (hasDerivAt_globalSolution Vtilde hLip (u_star, v_sec) (ε * t)).scomp t
        (by simpa [mul_one] using (hasDerivAt_id' t).const_mul ε)
    rwa [← hF_eq (γ_ε t) (hU₀_ext (hγ_slow_U₀ (ε * t)))] at hd
  have hγ_ε_nonconst : ∃ t₁ t₂ : ℝ, γ_ε t₁ ≠ γ_ε t₂ := by
    by_contra! hall
    have hc : ∀ t : ℝ, (γ_ε t).2 = (γ_ε 0).2 := fun t ↦ congrArg Prod.snd (hall t 0)
    have hd1 : HasDerivAt (fun t ↦ (γ_ε t).2) (F (γ_ε 0)).2 0 := (hγ_ε_deriv 0).snd
    have hd2 : HasDerivAt (fun t ↦ (γ_ε t).2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (γ_ε 0).2).congr_of_eventuallyEq (.of_forall hc)
    have h0 : (F (γ_ε 0)).2 = 0 := hd1.unique hd2
    have hγ0 : γ_ε 0 = (u_star, v_sec) := by simp [γ_ε, γ_slow, globalSolution_zero]
    rw [hγ0, hF_eq (u_star, v_sec) (hU₀_ext (hsec_U₀ ⟨hu_star_Ioo, rfl⟩)), Prod.smul_snd,
      smul_eq_mul] at h0
    have hp : 0 < ε * (Vtilde (u_star, v_sec)).2 :=
      mul_pos hε (lt_of_lt_of_le hm_G (hV2 u_star hu_star_Icc).1)
    linarith only [h0, hp]
  have hrange_eq : Set.range γ_ε = γ_slow '' Icc 0 T_slow := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact periodic_exists_mem_Icc_pca hT_slow_pos hper_slow (ε * t)
    · rintro _ ⟨s, _, rfl⟩
      exact ⟨s / ε, by dsimp only [γ_ε]; rw [mul_div_cancel₀ _ hε.ne']⟩
  let W_ε : Set (ℝ × ℝ) := {z₀ ∈ U₀ | ∃ t_hit > 0,
    (∀ s ∈ Icc 0 t_hit, globalSolution Vtilde hLip z₀ s ∈ U₀) ∧
    globalSolution Vtilde hLip z₀ t_hit ∈
      Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ)}
  have hW_open : IsOpen W_ε :=
    isOpen_poincareBasin hLip hU₀_open hm_G fun u hu ↦ (hV2 u hu).1
  have hW_crit : ∀ z₀ ∈ U₀, (∃ t_hit ≥ (0 : ℝ),
      (∀ s ∈ Icc 0 t_hit, globalSolution Vtilde hLip z₀ s ∈ U₀) ∧
      globalSolution Vtilde hLip z₀ t_hit ∈
        Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ)) → z₀ ∈ W_ε := by
    rintro z₀ hz₀_U₀ ⟨t_hit, ht_nn, htraj, hhit⟩
    rcases ht_nn.eq_or_lt with rfl | hpos
    · simp only [globalSolution_zero] at hhit
      have hz₀_eq : z₀ = (z₀.1, v_sec) := Prod.ext rfl hhit.2
      have hz₀_Icc : z₀.1 ∈ Icc (u_sec - δ_S) (u_sec + δ_S) := Ioo_subset_Icc_self hhit.1
      have hτ_pos : 0 < τ z₀.1 := lt_of_lt_of_le hτ_lo (hτ_mem z₀.1 hz₀_Icc).1
      refine ⟨hz₀_U₀, τ z₀.1, hτ_pos, fun s hs ↦ ?_, ?_⟩
      · rw [hz₀_eq]; exact hτ_U₀ z₀.1 hhit.1 s hs
      · rw [hz₀_eq]
        have hm := hP_mem z₀.1 hz₀_Icc
        exact ⟨⟨by linarith only [hm.1, hδ_S], by linarith only [hm.2, hδ_S]⟩,
          hP_snd z₀.1 hz₀_Icc⟩
    · exact ⟨hz₀_U₀, t_hit, hpos, htraj, hhit⟩
  have hrange_W : Set.range γ_ε ⊆ W_ε := by
    rw [hrange_eq]
    rintro _ ⟨s₀, hs₀, rfl⟩
    refine ⟨hγ_slow_U₀ s₀, 2 * T_slow - s₀, by linarith only [hs₀.2, hT_slow_pos],
      fun s _hs ↦ ?_, ?_⟩
    · dsimp only [γ_slow]
      rw [← globalSolution_add]
      exact hγ_slow_U₀ (s₀ + s)
    · dsimp only [γ_slow]
      rw [← globalSolution_add, show s₀ + (2 * T_slow - s₀) = 0 + (2 : ℕ) • T_slow by
        rw [nsmul_eq_mul]; ring]
      change γ_slow (0 + (2 : ℕ) • T_slow) ∈ _
      rw [hper_slow.nsmul 2 0]
      dsimp only [γ_slow]
      rw [globalSolution_zero]
      exact ⟨hu_star_Ioo, rfl⟩
  refine ⟨u_star, hu_star_half, T_ε, hT_ε_pos, γ_ε, W_ε, hfix, rfl, fun _ ↦ rfl,
    hper_ε, hγ_ε_deriv, hγ_ε_nonconst, hrange_eq, hW_open, hrange_W, fun _ hz ↦ hz.1,
    hW_crit, fun z₀ ⟨_, t_hit, hpos, htraj, hhit⟩ ↦ ?_, ?_⟩
  · obtain ⟨hsol, hattr, _⟩ := attraction_on_poincareBasin hLip hε hU₀_ext hF_eq hτ_lo hτ_le
      hτ_mem hP_snd hτ_U₀ hcontr hpos htraj hhit
    exact ⟨hsol.apply_zero, fun t ht ↦ hsol.mem_domain ht,
      fun t ht ↦ hsol.hasDerivWithinAt ht, hattr⟩
  · intro γ' T' hT' hper' hderiv' hrange'_U₀ ⟨t₀, ht₀_W⟩
    obtain ⟨_, t_hit, hpos, htraj, hhit⟩ := ht₀_W
    obtain ⟨hz_sol, _, T_seq, hT_seq_nn, hT_seq_lim⟩ := attraction_on_poincareBasin
      hLip hε hU₀_ext hF_eq hτ_lo hτ_le hτ_mem hP_snd hτ_U₀ hcontr hpos htraj hhit
    have hy_sol : IsGlobalForwardODESol F U_ext (γ' t₀) (fun t ↦ γ' (t + t₀)) :=
      ⟨by simp, fun t _ ↦ hU₀_ext (hrange'_U₀ ⟨t + t₀, rfl⟩),
        fun t _ ↦ HasDerivAt.hasDerivWithinAt (by
          simpa only [one_smul, Function.comp_def] using
            (hderiv' (t + t₀)).scomp t ((hasDerivAt_id' t).add_const t₀))⟩
    have heq_on0 := eqOn_Ici_of_locallyLipschitzOn hF_lip hy_sol (hz_sol.mono_domain hU₀_ext)
    have hclosed_Γ' : IsClosed (Set.range γ') := by
      have hcont' : Continuous γ' :=
        continuous_iff_continuousAt.mpr fun t ↦ (hderiv' t).continuousAt
      have hr' : Set.range γ' = γ' '' Icc 0 T' := Subset.antisymm
        (by rintro _ ⟨t, rfl⟩; exact periodic_exists_mem_Icc_pca hT' hper' t)
        (image_subset_range _ _)
      exact (hr' ▸ isCompact_Icc.image hcont').isClosed
    have hustar_mem : (u_star, v_sec) ∈ Set.range γ' :=
      hclosed_Γ'.mem_of_tendsto hT_seq_lim (.of_forall fun n ↦ by
        rw [← heq_on0 (hT_seq_nn n)]
        exact ⟨T_seq n + t₀, rfl⟩)
    obtain ⟨t₁, ht₁⟩ := hustar_mem
    have hy1_sol : IsGlobalForwardODESol F U_ext (u_star, v_sec) (fun t ↦ γ' (t + t₁)) :=
      ⟨by simpa using ht₁, fun t _ ↦ hU₀_ext (hrange'_U₀ ⟨t + t₁, rfl⟩),
        fun t _ ↦ HasDerivAt.hasDerivWithinAt (by
          simpa only [one_smul, Function.comp_def] using
            (hderiv' (t + t₁)).scomp t ((hasDerivAt_id' t).add_const t₁))⟩
    have hγε_sol : IsGlobalForwardODESol F U_ext (u_star, v_sec) γ_ε :=
      ⟨by simp [γ_ε, γ_slow, globalSolution_zero], fun t _ ↦ hU₀_ext (hγ_slow_U₀ (ε * t)),
        fun t _ ↦ (hγ_ε_deriv t).hasDerivWithinAt⟩
    have heq_on1 := eqOn_Ici_of_locallyLipschitzOn hF_lip hy1_sol hγε_sol
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      set m : ℕ := ⌈(t₁ - s) / T'⌉₊
      have hm_ge : t₁ ≤ s + (m : ℝ) * T' := by
        have h1 : t₁ - s ≤ (m : ℝ) * T' := (div_le_iff₀ hT').mp (Nat.le_ceil _)
        linarith only [h1]
      have hper_m : γ' (s + (m : ℝ) * T') = γ' s := by
        simpa [nsmul_eq_mul] using hper'.nsmul m s
      have heq_m : γ' ((s + (m : ℝ) * T' - t₁) + t₁) = γ_ε (s + (m : ℝ) * T' - t₁) :=
        heq_on1 (sub_nonneg.mpr hm_ge)
      rw [← hper_m, show s + (m : ℝ) * T' = (s + (m : ℝ) * T' - t₁) + t₁ by ring, heq_m]
      exact ⟨s + (m : ℝ) * T' - t₁, rfl⟩
    · rintro _ ⟨s, rfl⟩
      obtain ⟨r, hr, hr_eq⟩ := periodic_exists_mem_Icc_pca hT_ε_pos hper_ε s
      rw [← hr_eq, ← heq_on1 hr.1]
      exact ⟨r + t₁, rfl⟩

end PaperLib.Dynamics
