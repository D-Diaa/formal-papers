/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Dynamics.Flow.Fenichel.BottomJumpReturn
import PaperLib.Dynamics.Flow.Fenichel.EntryExitGeometry
import PaperLib.Dynamics.Flow.Fenichel.EntryExitTransition
import PaperLib.Dynamics.Flow.Fenichel.FoldJumpLanding
import PaperLib.Dynamics.Flow.Fenichel.PoincareCycleAttraction
import PaperLib.Dynamics.Flow.Fenichel.RightBranchSection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contracting Entry-Exit Poincaré Return Map and Unimodal Relaxation Cycles

Assembles the right-branch rational trapping channel, quadratic top-fold jump, Pontryagin–Rodygin
delayed entry-exit transition, bottom jump landing turnaround, and Liouville horizontal Poincaré
contraction under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) to establish
existence, attraction, uniqueness, and Hausdorff convergence of unimodal Kolmogorov relaxation
limit cycles.

## Main declarations

* `PaperLib.Dynamics.exists_poincare_entryExit_cycle`: constructs an open neighborhood
  `U₀ ⊆ U` of the four-segment singular cycle `Γ₀` and `ε₀ > 0` such that for every
  `ε ∈ (0, ε₀)` the Kolmogorov slow-fast field `(u φ(u, v), ε v ψ(u, v))` admits a unique
  periodic orbit `Γ_ε ⊆ U₀`, attracting on an open basin `W_ε ⊆ U₀` and converging to `Γ₀`
  in Hausdorff distance as `ε → 0⁺`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

open ODE PaperLib.ODE

namespace PaperLib.Dynamics

/-! ## 1. Elementary Calculus, Compact Tube, and Cutoff Extension Helpers -/

private lemma abs_sub_le_of_deriv_abs_le {q : ℝ → ℝ} {a b C x y : ℝ}
    (hcont : ContinuousOn q (Icc a b))
    (hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ q u)
    (hbd : ∀ u ∈ Icc a b, |deriv q u| ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |q x - q y| ≤ C * |x - y| := by
  have step : ∀ {u v : ℝ}, u ≤ v → u ∈ Icc a b → v ∈ Icc a b →
      |q u - q v| ≤ C * (v - u) := by
    intro u v huv hu hv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope q (deriv q) hlt
        (hcont.mono (Icc_subset_Icc hu.1 hv.2)) fun s hs ↦
          (hdiff s ⟨lt_of_le_of_lt hu.1 hs.1, lt_of_lt_of_le hs.2 hv.2⟩).hasDerivAt
      have habs : |q v - q u| / (v - u) ≤ C := by
        rw [← abs_of_pos (sub_pos.mpr hlt), ← abs_div, ← hsl]
        exact hbd c ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
      rw [abs_sub_comm]
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp habs
  rcases le_total x y with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact step hle hx hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_sub_comm]; exact step hge hy hx

private lemma compact_pos_bounds_eec {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hKne : K.Nonempty) {ψ : α → ℝ} (hcont : ContinuousOn ψ K)
    (hpos : ∀ p ∈ K, 0 < ψ p) :
    ∃ m M, 0 < m ∧ m ≤ M ∧ ∀ p ∈ K, m ≤ ψ p ∧ ψ p ≤ M := by
  obtain ⟨p₁, hp₁, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨p₂, hp₂, hmax⟩ := hK.exists_isMaxOn hKne hcont
  exact ⟨ψ p₁, ψ p₂, hpos p₁ hp₁, hmin hp₂, fun p hp ↦ ⟨hmin hp, hmax hp⟩⟩

private lemma compact_abs_bound_eec {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {ψ : α → ℝ} (hcont : ContinuousOn ψ K) :
    ∃ M > 0, ∀ p ∈ K, |ψ p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne hcont.abs
    exact ⟨max |ψ p₀| 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p hp ↦ (hp₀ hp).trans (le_max_left _ _)⟩

private lemma exists_tube_radius_eec {W K : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ ρ > 0, ∀ w ∈ K, ∀ p, dist p w < ρ → p ∈ W := by
  obtain ⟨χ, _, _, hKU, _, hχ_smooth, hχ_cs, hχ_tsuppW, _, hχ_one⟩ :=
    exists_contDiff_cutoff_of_isCompact hW hK hKW
  obtain ⟨ρ, hρ_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (hχ_cs.uniformContinuous_of_continuous hχ_smooth.continuous) (1 / 2) (by norm_num)
  refine ⟨ρ, hρ_pos, fun w hw p hdist ↦ hχ_tsuppW (subset_closure ?_)⟩
  rw [Function.mem_support]
  intro h0
  have h1 := huc hdist
  rw [Real.dist_eq, h0, hχ_one w (hKU hw)] at h1
  norm_num at h1

private lemma isCompact_singularCycle_eec {q : ℝ → ℝ} {u_f u_land v₀ v_f : ℝ}
    (hq : ContinuousOn q (Icc u_f u_land)) :
    IsCompact (((fun u ↦ (u, q u)) '' Icc u_f u_land) ∪ (Icc 0 u_f ×ˢ {v_f}) ∪
      ({0} ×ˢ Icc v₀ v_f) ∪ (Icc 0 u_land ×ˢ {v₀})) :=
  (((isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hq)).union
    (isCompact_Icc.prod isCompact_singleton)).union
    (isCompact_singleton.prod isCompact_Icc)).union (isCompact_Icc.prod isCompact_singleton)

/-! ## 2. Four-Stage Return-Map Assembly -/

private lemma kolmogorov_four_stage_orbit {R U_ext U₀ : Set (ℝ × ℝ)}
    {φ ψ : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {δ_u u_f u_sec u_land v_min v₀ v_max v_sec δ₀ δ₁ δ_v δ_S_raw δ_S ρ₀ : ℝ}
    {A_br ε_br c_core τ_br c_neg C_div_br : ℝ}
    {ε_top C_top C_in C_div_top : ℝ}
    {ε_ee τ_ee_min τ_ee_max C_out C_u C_H_ee C_div_ee : ℝ}
    {A_bot ε_bot τ_bot C_H_bot C_div_bot m_G_sec M_G_sec C_q_lip : ℝ}
    (hU_ext_open : IsOpen U_ext) (hU_ext_R : U_ext ⊆ R) (hU₀_open : IsOpen U₀)
    (hU₀_U_ext : U₀ ⊆ U_ext)
    (hδ_u_pos : 0 < δ_u) (hδ_u_lt_uf : δ_u < u_f)
    (hu_f_sec : u_f < u_sec) (hu_sec_land : u_sec < u_land)
    (hvsec_quf : v_sec < q u_f) (hv_sec_eq : v_sec = q u_sec)
    (hδS_pos : 0 < δ_S) (hδS_le_raw : δ_S ≤ δ_S_raw)
    (hδS_uf : δ_S < (u_sec - u_f) / 4) (hδS_ul : δ_S < (u_land - u_sec) / 4)
    (hρ₀_pos : 0 < ρ₀)
    (hA_br_pos : 0 < A_br) (hε_br_pos : 0 < ε_br) (hc_core_pos : 0 < c_core)
    (hτ_br_ge : c_core ≤ τ_br) (hc_neg_pos : 0 < c_neg) (hC_div_br_pos : 0 < C_div_br)
    (hε_top_pos : 0 < ε_top) (hC_top_pos : 0 < C_top) (hC_in_pos : 0 < C_in)
    (hC_div_top_pos : 0 < C_div_top)
    (hε_ee_pos : 0 < ε_ee) (hτ_ee_min_pos : 0 < τ_ee_min) (hτ_ee_le : τ_ee_min ≤ τ_ee_max)
    (hC_div_ee_pos : 0 < C_div_ee)
    (hε_bot_pos : 0 < ε_bot) (hτ_bot_pos : 0 < τ_bot) (hC_div_bot_pos : 0 < C_div_bot)
    (hm_G_sec : 0 < m_G_sec) (hMG_sec_ge : m_G_sec ≤ M_G_sec) (hC_q_lip_pos : 0 < C_q_lip)
    (hq_lip_sec : ∀ u ∈ Icc u_f u_land, |q u - q u_sec| ≤ C_q_lip * |u - u_sec|)
    (hB_ee_U_ext : Icc 0 δ_u ×ˢ Icc v_min v_max ⊆ U_ext)
    (hB_top_U_ext : Icc δ_u (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ⊆ U_ext)
    (hB_bot_U_ext : Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀) ⊆ U_ext)
    (hN₀_U_ext :
      {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_ext)
    (hsec_U_ext : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S), (u, v_sec) ∈ U_ext)
    (hg_sec_bds : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      m_G_sec ≤ v_sec * ψ (u, v_sec) ∧ v_sec * ψ (u, v_sec) ≤ M_G_sec)
    (hU₀_ball : ∀ w ∈ (((fun u ↦ (u, q u)) '' Icc u_f u_land) ∪
      (Icc 0 u_f ×ˢ {q u_f}) ∪ ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 u_land ×ˢ {v₀})),
      Metric.ball w ρ₀ ⊆ U₀)
    (hU₀_sec_box :
      Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ Ioo (v_sec - ρ₀) (v_sec + ρ₀) ⊆ U₀)
    (hcutoff_ε : ∀ {ε : ℝ}, 0 < ε →
      ∃ (Vtilde : ℝ × ℝ → ℝ × ℝ) (L : ℝ≥0),
        ContDiff ℝ 2 Vtilde ∧ LipschitzWith L Vtilde ∧
        (∀ p ∈ U_ext, Vtilde p = (p.1 * φ p / ε, p.2 * ψ p)) ∧
        (∀ p ∈ U_ext, (p.1 * φ p, ε * p.2 * ψ p) = ε • Vtilde p) ∧
        LocallyLipschitzOn U_ext (fun p : ℝ × ℝ ↦ (p.1 * φ p, ε * p.2 * ψ p)))
    (hstage1 : ∀ ε ∈ Ioo 0 ε_br, ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
      (hLip : LipschitzWith L Vtilde) {U_e : Set (ℝ × ℝ)}, IsOpen U_e →
      {p : ℝ × ℝ | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_e →
      U_e ⊆ R → (∀ p ∈ U_e, Vtilde p = (p.1 * φ p / ε, p.2 * ψ p)) →
      ∀ u₀ ∈ Icc (u_sec - δ_S_raw) (u_sec + δ_S_raw),
        let z := globalSolution Vtilde hLip (u₀, v_sec)
        ∃ t_f ∈ Icc c_core τ_br, (z t_f).1 = u_f ∧
          0 < (z t_f).2 - q u_f ∧ (z t_f).2 - q u_f < A_br * ε ^ ((2 : ℝ) / 3) ∧
          (∀ s ∈ Icc 0 t_f,
            (z s).1 ∈ Icc u_f (u_land + δ₀) ∧ |(z s).2 - q (z s).1| ≤ δ₀) ∧
          (∀ s ∈ Ioc 0 t_f, v_sec < (z s).2) ∧
          (∃ t_ent ∈ Ico 0 t_f, t_ent ≤ C_div_br * ε * (1 + Real.log (1 / ε)) ∧
            |(z t_ent).1 - u_sec| ≤ C_div_br * ε ^ ((2 : ℝ) / 3) ∧
            (∀ s ∈ Icc 0 t_ent,
              (z s).1 ∈ Icc (min u₀ (z t_ent).1) (max u₀ (z t_ent).1) ∧
              |(z s).2 - v_sec| ≤ C_div_br * ε ^ ((2 : ℝ) / 3)) ∧
            StrictAntiOn (fun s ↦ (z s).1) (Icc t_ent t_f) ∧
            (∀ s ∈ Icc t_ent t_f, 0 ≤ (z s).2 - q (z s).1 ∧
              (z s).2 - q (z s).1 < A_br * ε / ((z s).1 - u_f + ε ^ ((1 : ℝ) / 3)))) ∧
          (ContDiff ℝ 2 Vtilde →
            ∫ s in (0 : ℝ)..t_f, planarDiv Vtilde (z s) ≤
              -c_neg / ε + C_div_br * ε ^ (-(1 : ℝ) / 3)))
    (hstage2 : ∀ ε ∈ Ioo 0 ε_top, ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
      (hLip : LipschitzWith L Vtilde) {U_e : Set (ℝ × ℝ)}, IsOpen U_e →
      Icc δ_u (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ⊆ U_e → U_e ⊆ R →
      (∀ p ∈ U_e, Vtilde p = (p.1 * φ p / ε, p.2 * ψ p)) →
      ∀ {v_f_star : ℝ}, 0 < v_f_star - q u_f →
        v_f_star - q u_f < A_br * ε ^ ((2 : ℝ) / 3) →
        let z := globalSolution Vtilde hLip (u_f, v_f_star)
        ∃ t_in ∈ Ioc 0 (C_top * ε ^ ((2 : ℝ) / 3)),
          (z t_in).1 = δ_u ∧ |(z t_in).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) ∧
          (∀ s ∈ Ico 0 t_in, δ_u < (z s).1 ∧ (z s).1 ≤ u_f) ∧
          (∀ s ∈ Icc 0 t_in,
            z s ∈ Icc δ_u u_f ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v) ∧
            |(z s).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3)) ∧
          (∀ u ∈ Icc δ_u u_f, ∃ s ∈ Icc 0 t_in, (z s).1 = u) ∧
          (ContDiff ℝ 2 Vtilde →
            ∫ s in (0 : ℝ)..t_in, planarDiv Vtilde (z s) ≤ C_div_top * ε ^ (-(1 : ℝ) / 3)))
    (hstage3 : ∀ ε ∈ Ioo 0 ε_ee, ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
      (hLip : LipschitzWith L Vtilde) {U_e : Set (ℝ × ℝ)}, IsOpen U_e →
      Icc 0 δ_u ×ˢ Icc v_min v_max ⊆ U_e → U_e ⊆ R →
      (∀ p ∈ U_e, Vtilde p = (p.1 * φ p / ε, p.2 * ψ p)) →
      ∀ {v_in : ℝ}, |v_in - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) →
        let z := globalSolution Vtilde hLip (δ_u, v_in)
        let Γ_ee : Set (ℝ × ℝ) :=
          ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 δ_u ×ˢ {q u_f}) ∪ (Icc 0 δ_u ×ˢ {v₀})
        ∃ τ_out ∈ Icc τ_ee_min τ_ee_max,
          (z τ_out).1 = δ_u ∧ |(z τ_out).2 - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3) ∧
          (∀ s ∈ Ioo 0 τ_out, (z s).1 ∈ Ioo 0 δ_u ∧ (z s).2 ∈ Ioo v_min v_max) ∧
          (∀ s ∈ Icc 0 τ_out,
            0 < (z s).1 ∧ (z s).1 ≤ δ_u ∧ (z s).2 ∈ Icc v_min v_max) ∧
          StrictAntiOn (fun s ↦ (z s).2) (Icc 0 τ_out) ∧
          ∫ s in (0 : ℝ)..τ_out, (z s).1 ≤ C_u * ε ∧
          (∀ s ∈ Icc 0 τ_out,
            ∃ w ∈ Γ_ee, dist (z s) w ≤ C_H_ee * ε ^ ((2 : ℝ) / 3)) ∧
          (∀ w ∈ Γ_ee,
            ∃ s ∈ Icc 0 τ_out, dist (z s) w ≤ C_H_ee * ε ^ ((2 : ℝ) / 3)) ∧
          (ContDiff ℝ 2 Vtilde →
            ∫ s in (0 : ℝ)..τ_out, planarDiv Vtilde (z s) ≤ C_div_ee))
    (hstage4 : ∀ ε ∈ Ioo 0 ε_bot, ∀ {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
      (hLip : LipschitzWith L Vtilde) {U_e : Set (ℝ × ℝ)}, IsOpen U_e →
      (Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)) ∪
        {p : ℝ × ℝ |
          p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀} ⊆ U_e →
      U_e ⊆ R → (∀ p ∈ U_e, Vtilde p = (p.1 * φ p / ε, p.2 * ψ p)) →
      ∀ {v_out : ℝ}, |v_out - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3) →
        let z := globalSolution Vtilde hLip (δ_u, v_out)
        ∃ t_sec ∈ Ioc 0 τ_bot,
          (z t_sec).1 ∈ Ioo u_sec (u_sec + δ_S / 2) ∧
          (z t_sec).1 - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) ∧
          (z t_sec).2 = v_sec ∧
          0 < v_sec - q (z t_sec).1 ∧
          v_sec - q (z t_sec).1 < A_bot * ε / ((z t_sec).1 - u_f + ε ^ ((1 : ℝ) / 3)) ∧
          (∀ s ∈ Ico 0 t_sec, (z s).2 < v_sec ∧
            z s ∈ (Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)) ∪
              {p : ℝ × ℝ |
                p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}) ∧
          (let Γ_bot : Set (ℝ × ℝ) :=
              (Icc δ_u u_land ×ˢ {v₀}) ∪ ((fun u ↦ (u, q u)) '' Icc (z t_sec).1 u_land);
            (∀ s ∈ Icc 0 t_sec,
              ∃ w ∈ Γ_bot, dist (z s) w ≤ C_H_bot * ε ^ ((2 : ℝ) / 3)) ∧
            (∀ w ∈ Γ_bot,
              ∃ s ∈ Icc 0 t_sec, dist (z s) w ≤ C_H_bot * ε ^ ((2 : ℝ) / 3))) ∧
          (ContDiff ℝ 2 Vtilde →
            ∫ s in (0 : ℝ)..t_sec, planarDiv Vtilde (z s) ≤
              C_div_bot * ε ^ (-(1 : ℝ) / 3))) :
    let Γ₀ : Set (ℝ × ℝ) :=
      ((fun u ↦ (u, q u)) '' Icc u_f u_land) ∪ (Icc 0 u_f ×ˢ {q u_f}) ∪
        ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 u_land ×ˢ {v₀})
    let K_field : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p ↦ (p.1 * φ p, ε * p.2 * ψ p)
    ∃ ε₀ > 0, ∃ C_H_all > 0,
      ∀ ε ∈ Ioo 0 ε₀,
        ∃ Γ_ε W_ε : Set (ℝ × ℝ),
          Γ_ε ⊆ U₀ ∧
          (∃ γ : ℝ → ℝ × ℝ, ∃ T > (0 : ℝ), Periodic γ T ∧
            (∀ t : ℝ, HasDerivAt γ (K_field ε (γ t)) t) ∧
            (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Γ_ε = Set.range γ) ∧
          IsOpen W_ε ∧ Γ_ε ⊆ W_ε ∧ W_ε ⊆ U₀ ∧
          (∀ z₀ ∈ W_ε, ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧
            (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (K_field ε (z t)) (Ici 0) t) ∧
            Tendsto (fun t ↦ Metric.infDist (z t) Γ_ε) atTop (𝓝 0)) ∧
          (∀ {γ' : ℝ → ℝ × ℝ} {T' : ℝ}, 0 < T' → Periodic γ' T' →
            (∀ t : ℝ, HasDerivAt γ' (K_field ε (γ' t)) t) → Set.range γ' ⊆ U₀ →
            (∃ t_s : ℝ,
              γ' t_s ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ)) →
            Set.range γ' = Γ_ε) ∧
          Metric.hausdorffDist Γ_ε Γ₀ ≤ C_H_all * ε ^ ((2 : ℝ) / 3) := by
  classical
  intro Γ₀ K_field
  have hu_f_land : u_f < u_land := hu_f_sec.trans hu_sec_land
  have hMG_sec_pos : 0 < M_G_sec := lt_of_lt_of_le hm_G_sec hMG_sec_ge
  have hsec_U₀ : Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ ({v_sec} : Set ℝ) ⊆ U₀ :=
    fun p ⟨hp1, hp2⟩ ↦ hU₀_sec_box ⟨hp1, by
      rw [mem_singleton_iff.mp hp2]
      exact ⟨by linarith only [hρ₀_pos], by linarith only [hρ₀_pos]⟩⟩
  obtain ⟨C_div_tot, hCdiv_tot_def⟩ : ∃ x, x =
      C_div_br + C_div_top + C_div_ee + C_div_bot := ⟨_, rfl⟩
  have hCdiv_tot_pos : 0 < C_div_tot := hCdiv_tot_def ▸ by positivity
  obtain ⟨C_H_all, hCH_all_def⟩ : ∃ x, x =
      max (max (max A_br C_in) (max C_H_ee C_H_bot))
        (max (2 * max C_div_br C_H_bot) (C_q_lip * max C_div_br C_H_bot)) := ⟨_, rfl⟩
  have hCH_all_pos : 0 < C_H_all := hCH_all_def ▸
    lt_of_lt_of_le hA_br_pos (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  obtain ⟨τ_tot, hτ_tot_def⟩ : ∃ x, x = τ_br + C_top + τ_ee_max + τ_bot := ⟨_, rfl⟩
  have hτ_tot_ge : c_core ≤ τ_tot := by
    rw [hτ_tot_def]
    linarith only [hτ_br_ge, hC_top_pos, lt_of_lt_of_le hτ_ee_min_pos hτ_ee_le, hτ_bot_pos]
  obtain ⟨K_log, hK_log_def⟩ : ∃ x, x =
      max (Real.log (2 * M_G_sec / m_G_sec)) 1 := ⟨_, rfl⟩
  have hK_log_pos : 0 < K_log := hK_log_def ▸ lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨r_ε23, hr_ε23_def⟩ : ∃ x, x =
      min (min (ρ₀ / (2 * C_H_all)) (ρ₀ / (2 * C_div_br)))
        (min (δ_S / (2 * C_div_br))
          (min ((q u_f - v_sec) / (2 * C_in)) (c_neg / (2 * C_div_tot)))) := ⟨_, rfl⟩
  have hr_ε23_pos : 0 < r_ε23 := by
    rw [hr_ε23_def]; simp only [lt_min_iff]
    exact ⟨⟨by positivity, by positivity⟩,
      ⟨by positivity, ⟨div_pos (sub_pos.mpr hvsec_quf) (by positivity), by positivity⟩⟩⟩
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x, x =
      min (min (min 1 (r_ε23 ^ ((3 : ℝ) / 2))) (c_neg / (2 * K_log)))
        (min (min ε_br ε_top) (min ε_ee ε_bot)) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]; simp only [lt_min_iff]
    exact ⟨⟨⟨one_pos, Real.rpow_pos_of_pos hr_ε23_pos _⟩, by positivity⟩,
      ⟨⟨hε_br_pos, hε_top_pos⟩, ⟨hε_ee_pos, hε_bot_pos⟩⟩⟩
  refine ⟨ε₀, hε₀_pos, C_H_all, hCH_all_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt := hε.2; rw [hε₀_def] at hε_lt; simp only [lt_min_iff] at hε_lt
  have hε1 : ε ≤ 1 := hε_lt.1.1.1.le
  have hr23 : ε ^ ((2 : ℝ) / 3) ≤ r_ε23 :=
    (Real.rpow_le_rpow hε_pos.le hε_lt.1.1.2.le (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hr_ε23_pos.le]; norm_num)
  rw [hr_ε23_def] at hr23; simp only [le_min_iff] at hr23
  have hCH_ρ₀ : C_H_all * ε ^ ((2 : ℝ) / 3) ≤ ρ₀ / 2 :=
    (mul_le_mul_of_nonneg_left hr23.1.1 hCH_all_pos.le).trans_eq (by field_simp [hCH_all_pos.ne'])
  have hCdiv_ρ₀ : C_div_br * ε ^ ((2 : ℝ) / 3) ≤ ρ₀ / 2 :=
    (mul_le_mul_of_nonneg_left hr23.1.2 hC_div_br_pos.le).trans_eq
      (by field_simp [hC_div_br_pos.ne'])
  have hCdiv_δS : C_div_br * ε ^ ((2 : ℝ) / 3) ≤ δ_S / 2 :=
    (mul_le_mul_of_nonneg_left hr23.2.1 hC_div_br_pos.le).trans_eq
      (by field_simp [hC_div_br_pos.ne'])
  have hCin_gap : C_in * ε ^ ((2 : ℝ) / 3) ≤ (q u_f - v_sec) / 2 :=
    (mul_le_mul_of_nonneg_left hr23.2.2.1 hC_in_pos.le).trans_eq (by field_simp [hC_in_pos.ne'])
  have hdiv_small : C_div_tot * ε ^ ((2 : ℝ) / 3) ≤ c_neg / 2 :=
    (mul_le_mul_of_nonneg_left hr23.2.2.2 hCdiv_tot_pos.le).trans_eq
      (by field_simp [hCdiv_tot_pos.ne'])
  obtain ⟨Vtilde, L, hV_c2, hLip, hV_eq, hK_eq, hK_lip⟩ := hcutoff_ε hε_pos
  have hCH_le := le_of_eq hCH_all_def.symm
  simp only [max_le_iff] at hCH_le
  have hCH_bds :
      A_br ≤ C_H_all ∧ C_in ≤ C_H_all ∧ C_H_ee ≤ C_H_all ∧ C_H_bot ≤ C_H_all ∧
        2 * max C_div_br C_H_bot ≤ C_H_all ∧
        C_q_lip * max C_div_br C_H_bot ≤ C_H_all :=
    ⟨hCH_le.1.1.1, hCH_le.1.1.2, hCH_le.1.2.1, hCH_le.1.2.2, hCH_le.2.1, hCH_le.2.2⟩
  have hfour : ∀ u₀ ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      let z := globalSolution Vtilde hLip (u₀, v_sec)
      ∃ τ_u ∈ Icc c_core τ_tot,
        (z τ_u).1 ∈ Ioo u_sec (u_sec + δ_S / 2) ∧
        (z τ_u).1 - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) ∧ (z τ_u).2 = v_sec ∧
        (u₀ ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) → ∀ s ∈ Icc 0 τ_u, z s ∈ U₀) ∧
        (∀ s ∈ Ioo 0 τ_u, z s ∉ Ici u_f ×ˢ ({v_sec} : Set ℝ)) ∧
        (M_G_sec / m_G_sec) *
          Real.exp (∫ s in (0 : ℝ)..τ_u, planarDiv Vtilde (z s)) ≤ 1 / 2 ∧
        (u_sec < u₀ → u₀ - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) → (z τ_u).1 = u₀ →
          Metric.hausdorffDist ((fun s ↦ z s) '' Icc 0 τ_u) Γ₀ ≤
            C_H_all * ε ^ ((2 : ℝ) / 3)) := fun u₀ hu₀ ↦ by
    intro z
    have hz_cont : Continuous z := continuous_globalSolution_apply Vtilde hLip (u₀, v_sec)
    obtain ⟨t₁, ht₁_Icc, hz1_1, hz1_pos, hz1_lt, _, hv1_gt,
        ⟨t_ent, ht_ent_Ico, _, huent_near, hent_on, hx_anti_1, hch1_raw⟩, hdiv1⟩ :=
      hstage1 ε ⟨hε_pos, hε_lt.2.1.1⟩ hLip hU_ext_open hN₀_U_ext hU_ext_R hV_eq u₀
        ⟨by linarith only [hu₀.1, hδS_le_raw], by linarith only [hu₀.2, hδS_le_raw]⟩
    have hz₂_shift : ∀ r, globalSolution Vtilde hLip (z t₁) r = z (t₁ + r) :=
      fun r ↦ (globalSolution_add Vtilde hLip (u₀, v_sec) t₁ r).symm
    have hz₁_pair : z t₁ = (u_f, (z t₁).2) := Prod.ext hz1_1 rfl
    obtain ⟨Δt₂, hΔt₂_Ioc, hz2_1, hz2_bd, _, htop_all, htop_cov_raw, hdiv2⟩ :=
      hstage2 ε ⟨hε_pos, hε_lt.2.1.2⟩ hLip hU_ext_open hB_top_U_ext hU_ext_R hV_eq
        hz1_pos hz1_lt
    rw [← hz₁_pair] at hz2_1 hz2_bd htop_all htop_cov_raw hdiv2
    set t₂ : ℝ := t₁ + Δt₂
    have hz₂_1_eq : (z t₂).1 = δ_u := by
      dsimp only [t₂]; rw [← hz₂_shift Δt₂]; exact hz2_1
    have hz₂_2_bd : |(z t₂).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) := by
      dsimp only [t₂]; rw [← hz₂_shift Δt₂]; exact hz2_bd
    have hz₃_shift : ∀ r, globalSolution Vtilde hLip (z t₂) r = z (t₂ + r) :=
      fun r ↦ (globalSolution_add Vtilde hLip (u₀, v_sec) t₂ r).symm
    have hz₂_pair : z t₂ = (δ_u, (z t₂).2) := Prod.ext hz₂_1_eq rfl
    obtain ⟨Δt₃, hΔt₃_Icc, hz3_1, hz3_bd, _, hee_all, _, _, hee_fwd_raw,
        hee_bwd_raw, hdiv3⟩ :=
      hstage3 ε ⟨hε_pos, hε_lt.2.2.1⟩ hLip hU_ext_open hB_ee_U_ext hU_ext_R hV_eq hz₂_2_bd
    rw [← hz₂_pair] at hz3_1 hz3_bd hee_all hee_fwd_raw hee_bwd_raw hdiv3
    set t₃ : ℝ := t₂ + Δt₃
    have hz₃_1_eq : (z t₃).1 = δ_u := by
      dsimp only [t₃]; rw [← hz₃_shift Δt₃]; exact hz3_1
    have hz₃_2_bd : |(z t₃).2 - v₀| ≤ C_out * ε ^ ((2 : ℝ) / 3) := by
      dsimp only [t₃]; rw [← hz₃_shift Δt₃]; exact hz3_bd
    have hz₄_shift : ∀ r, globalSolution Vtilde hLip (z t₃) r = z (t₃ + r) :=
      fun r ↦ (globalSolution_add Vtilde hLip (u₀, v_sec) t₃ r).symm
    have hz₃_pair : z t₃ = (δ_u, (z t₃).2) := Prod.ext hz₃_1_eq rfl
    obtain ⟨Δt₄, hΔt₄_Ioc, hz4_Ioo, hz4_diff, hz4_2, _, _, hbot_Ico,
        ⟨hbot_fwd_raw, hbot_bwd_raw⟩, hdiv4⟩ :=
      hstage4 ε ⟨hε_pos, hε_lt.2.2.2⟩ hLip hU_ext_open
        (union_subset hB_bot_U_ext hN₀_U_ext) hU_ext_R hV_eq hz₃_2_bd
    rw [← hz₃_pair] at hz4_Ioo hz4_diff hz4_2 hbot_Ico hbot_fwd_raw hbot_bwd_raw hdiv4
    set τ_u : ℝ := t₃ + Δt₄
    have hΔt₃_pos : 0 < Δt₃ := lt_of_lt_of_le hτ_ee_min_pos hΔt₃_Icc.1
    have hτ_Icc : τ_u ∈ Icc c_core τ_tot := by
      refine ⟨by dsimp only [τ_u, t₃, t₂]
                 linarith only [ht₁_Icc.1, hΔt₂_Ioc.1, hΔt₃_pos, hΔt₄_Ioc.1], ?_⟩
      have hΔt₂_le : Δt₂ ≤ C_top := hΔt₂_Ioc.2.trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hε_pos.le hε1 (by norm_num))
          hC_top_pos.le).trans_eq (mul_one _))
      dsimp only [τ_u, t₃, t₂]; rw [hτ_tot_def]
      linarith only [ht₁_Icc.2, hΔt₂_le, hΔt₃_Icc.2, hΔt₄_Ioc.2]
    have hch1_on : ∀ s ∈ Icc t_ent t₁,
        (z s).1 ∈ Icc u_f u_land ∧
          |(z s).2 - q (z s).1| ≤ A_br * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
      have hu_hi : (z s).1 ≤ (z t_ent).1 :=
        hx_anti_1.antitoneOn ⟨le_rfl, ht_ent_Ico.2.le⟩ hs hs.1
      have hu_lo : u_f ≤ (z s).1 :=
        hz1_1 ▸ hx_anti_1.antitoneOn hs ⟨ht_ent_Ico.2.le, le_rfl⟩ hs.2
      have hc := hch1_raw s hs
      have hrad := channelRadius_le hA_br_pos hε_pos
        (show -(z s).1 ≤ -u_f by linarith only [hu_lo])
      rw [channelRadius_apply, show -u_f - -(z s).1 = (z s).1 - u_f by ring] at hrad
      exact ⟨⟨hu_lo,
        by linarith only [hu_hi, (abs_le.mp huent_near).2, hCdiv_δS, hδS_ul, hδS_pos]⟩,
        by rw [abs_of_nonneg hc.1]; exact hc.2.le.trans hrad⟩
    have htop_on : ∀ s ∈ Icc t₁ t₂,
        (z s).1 ∈ Icc δ_u u_f ∧ |(z s).2 - q u_f| ≤ C_in * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
      have ht := htop_all (s - t₁)
        ⟨sub_nonneg.mpr hs.1, by dsimp only [t₂] at hs; linarith only [hs.2]⟩
      rw [hz₂_shift (s - t₁), show t₁ + (s - t₁) = s by ring] at ht; exact ⟨ht.1.1, ht.2⟩
    have hee_fwd : ∀ s ∈ Icc t₂ t₃,
        ∃ w ∈ ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 δ_u ×ˢ {q u_f}) ∪ (Icc 0 δ_u ×ˢ {v₀}),
          dist (z s) w ≤ C_H_ee * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
      obtain ⟨w, hw, hd⟩ := hee_fwd_raw (s - t₂)
        ⟨sub_nonneg.mpr hs.1, by dsimp only [t₃] at hs; linarith only [hs.2]⟩
      rw [hz₃_shift (s - t₂), show t₂ + (s - t₂) = s by ring] at hd; exact ⟨w, hw, hd⟩
    have hbot_fwd : ∀ s ∈ Icc t₃ τ_u,
        ∃ w ∈ (Icc δ_u u_land ×ˢ {v₀}) ∪ ((fun u ↦ (u, q u)) '' Icc (z τ_u).1 u_land),
          dist (z s) w ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) := fun s hs ↦ by
      obtain ⟨w, hw, hd⟩ := hbot_fwd_raw (s - t₃)
        ⟨sub_nonneg.mpr hs.1, by dsimp only [τ_u] at hs; linarith only [hs.2]⟩
      rw [hz₄_shift (s - t₃), show t₃ + (s - t₃) = s by ring] at hd
      rw [hz₄_shift Δt₄, show t₃ + Δt₄ = τ_u from rfl] at hw; exact ⟨w, hw, hd⟩
    have htraj_U₀ :
        u₀ ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) → ∀ s ∈ Icc 0 τ_u, z s ∈ U₀ := by
      intro hu₀_Ioo s hs
      have hz4_Ioo' : (z τ_u).1 ∈ Ioo u_sec (u_sec + δ_S / 2) := by
        dsimp only [τ_u]; rw [← hz₄_shift Δt₄]; exact hz4_Ioo
      have hball_of_le : ∀ {p : ℝ × ℝ} {C : ℝ} (w : ℝ × ℝ), w ∈ Γ₀ → C ≤ C_H_all →
          dist p w ≤ C * ε ^ ((2 : ℝ) / 3) → p ∈ U₀ := fun w hw hC hd ↦
        hU₀_ball w hw (Metric.mem_ball.mpr (by
          have h1 := hd.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hε_pos _).le)
          linarith only [h1, hCH_ρ₀, hρ₀_pos]))
      rcases le_or_gt s t_ent with hs0 | hs0
      · refine hU₀_sec_box ⟨?_, ?_⟩
        · have he := (hent_on s ⟨hs.1, hs0⟩).1
          exact ⟨lt_of_lt_of_le (lt_min hu₀_Ioo.1
              (by linarith only [(abs_le.mp huent_near).1, hCdiv_δS, hδS_pos])) he.1,
            lt_of_le_of_lt he.2 (max_lt hu₀_Ioo.2
              (by linarith only [(abs_le.mp huent_near).2, hCdiv_δS, hδS_pos]))⟩
        · have hv := (hent_on s ⟨hs.1, hs0⟩).2
          exact ⟨by linarith only [(abs_le.mp hv).1, hCdiv_ρ₀, hρ₀_pos],
            by linarith only [(abs_le.mp hv).2, hCdiv_ρ₀, hρ₀_pos]⟩
      · rcases le_or_gt s t₁ with hs1 | hs1
        · have hc := hch1_on s ⟨hs0.le, hs1⟩
          refine hball_of_le ((z s).1, q (z s).1)
            (Or.inl (Or.inl (Or.inl ⟨(z s).1, hc.1, rfl⟩))) hCH_bds.1 ?_
          rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_le (by positivity) hc.2
        · rcases le_or_gt s t₂ with hs2 | hs2
          · have ht := htop_on s ⟨hs1.le, hs2⟩
            refine hball_of_le ((z s).1, q u_f)
              (Or.inl (Or.inl (Or.inr ⟨⟨hδ_u_pos.le.trans ht.1.1, ht.1.2⟩, rfl⟩)))
              hCH_bds.2.1 ?_
            rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_le (by positivity) ht.2
          · rcases le_or_gt s t₃ with hs3 | hs3
            · obtain ⟨w, hw, hd⟩ := hee_fwd s ⟨hs2.le, hs3⟩
              refine hball_of_le w ?_ hCH_bds.2.2.1 hd
              rcases hw with ((hp | hp) | hp)
              · exact Or.inl (Or.inr hp)
              · exact Or.inl (Or.inl (Or.inr ⟨⟨hp.1.1, hp.1.2.trans hδ_u_lt_uf.le⟩, hp.2⟩))
              · exact Or.inr ⟨⟨hp.1.1, hp.1.2.trans (hδ_u_lt_uf.le.trans hu_f_land.le)⟩, hp.2⟩
            · obtain ⟨w, hw, hd⟩ := hbot_fwd s ⟨hs3.le, hs.2⟩
              refine hball_of_le w ?_ hCH_bds.2.2.2.1 hd
              rcases hw with (hp | ⟨u, hu, rfl⟩)
              · exact Or.inr ⟨⟨hδ_u_pos.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
              · exact Or.inl (Or.inl (Or.inl
                  ⟨u, ⟨hu_f_sec.le.trans (hz4_Ioo'.1.le.trans hu.1), hu.2⟩, rfl⟩))
    have havoid : ∀ s ∈ Ioo 0 τ_u, z s ∉ Ici u_f ×ˢ ({v_sec} : Set ℝ) := by
      rintro s hs ⟨hsu, hsv⟩
      have hsv_eq : (z s).2 = v_sec := mem_singleton_iff.mp hsv
      have hsu_ge : u_f ≤ (z s).1 := hsu
      rcases le_or_gt s t₁ with hs1 | hs1
      · linarith only [hv1_gt s ⟨hs.1, hs1⟩, hsv_eq]
      · rcases le_or_gt s t₂ with hs2 | hs2
        · linarith only [(abs_le.mp (htop_on s ⟨hs1.le, hs2⟩).2).1, hCin_gap, hvsec_quf, hsv_eq]
        · rcases le_or_gt s t₃ with hs3 | hs3
          · have he := hee_all (s - t₂)
              ⟨(sub_pos.mpr hs2).le, by dsimp only [t₃] at hs3; linarith only [hs3]⟩
            rw [hz₃_shift (s - t₂), show t₂ + (s - t₂) = s by ring] at he
            linarith only [he.2.1, hδ_u_lt_uf, hsu_ge]
          · have hb := (hbot_Ico (s - t₃)
              ⟨(sub_pos.mpr hs3).le, by dsimp only [τ_u] at hs; linarith only [hs.2]⟩).1
            rw [hz₄_shift (s - t₃), show t₃ + (s - t₃) = s by ring] at hb
            linarith only [hb, hsv_eq]
    have hdiv_contr :
        (M_G_sec / m_G_sec) *
          Real.exp (∫ s in (0 : ℝ)..τ_u, planarDiv Vtilde (z s)) ≤ 1 / 2 := by
      have hdiv_cont : Continuous (planarDiv Vtilde) :=
        (continuous_fst.comp
          ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const)).add
          (continuous_snd.comp
            ((hV_c2.continuous_fderiv (by simp)).clm_apply continuous_const))
      have hd_int : ∀ a b : ℝ,
          IntervalIntegrable (fun s ↦ planarDiv Vtilde (z s)) volume a b :=
        fun a b ↦ (hdiv_cont.comp hz_cont).intervalIntegrable (μ := volume) a b
      have hi2 : ∫ s in t₁..t₂, planarDiv Vtilde (z s) ≤ C_div_top * ε ^ (-(1 : ℝ) / 3) := by
        have hc := intervalIntegral.integral_comp_add_left (a := 0) (b := Δt₂)
          (fun s ↦ planarDiv Vtilde (z s)) t₁
        rw [add_zero] at hc
        have heq : (fun r ↦ planarDiv Vtilde (z (t₁ + r))) =
            fun r ↦ planarDiv Vtilde (globalSolution Vtilde hLip (z t₁) r) :=
          funext fun r ↦ by rw [hz₂_shift r]
        dsimp only [t₂]; rw [← hc, heq]; exact hdiv2 hV_c2
      have hi3 : ∫ s in t₂..t₃, planarDiv Vtilde (z s) ≤ C_div_ee * ε ^ (-(1 : ℝ) / 3) := by
        have hc := intervalIntegral.integral_comp_add_left (a := 0) (b := Δt₃)
          (fun s ↦ planarDiv Vtilde (z s)) t₂
        rw [add_zero] at hc
        have heq : (fun r ↦ planarDiv Vtilde (z (t₂ + r))) =
            fun r ↦ planarDiv Vtilde (globalSolution Vtilde hLip (z t₂) r) :=
          funext fun r ↦ by rw [hz₃_shift r]
        have h1_le_13 : 1 ≤ ε ^ (-(1 : ℝ) / 3) := by
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hε_pos.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _)).mpr
            (Real.rpow_le_one hε_pos.le hε1 (by norm_num))
        dsimp only [t₃]; rw [← hc, heq]
        exact (hdiv3 hV_c2).trans ((mul_one C_div_ee).symm.trans_le
          (mul_le_mul_of_nonneg_left h1_le_13 hC_div_ee_pos.le))
      have hi4 :
          ∫ s in t₃..τ_u, planarDiv Vtilde (z s) ≤ C_div_bot * ε ^ (-(1 : ℝ) / 3) := by
        have hc := intervalIntegral.integral_comp_add_left (a := 0) (b := Δt₄)
          (fun s ↦ planarDiv Vtilde (z s)) t₃
        rw [add_zero] at hc
        have heq : (fun r ↦ planarDiv Vtilde (z (t₃ + r))) =
            fun r ↦ planarDiv Vtilde (globalSolution Vtilde hLip (z t₃) r) :=
          funext fun r ↦ by rw [hz₄_shift r]
        dsimp only [τ_u]; rw [← hc, heq]; exact hdiv4 hV_c2
      have hadj1 :=
        intervalIntegral.integral_add_adjacent_intervals (hd_int 0 t₁) (hd_int t₁ t₂)
      have hadj2 :=
        intervalIntegral.integral_add_adjacent_intervals (hd_int 0 t₂) (hd_int t₂ t₃)
      have hadj3 :=
        intervalIntegral.integral_add_adjacent_intervals (hd_int 0 t₃) (hd_int t₃ τ_u)
      have hsum : ∫ s in (0 : ℝ)..τ_u, planarDiv Vtilde (z s) ≤
          -c_neg / ε + C_div_tot * ε ^ (-(1 : ℝ) / 3) := by
        rw [← hadj3, ← hadj2, ← hadj1, hCdiv_tot_def]
        have hi1 := hdiv1 hV_c2
        linarith only [hi1, hi2, hi3, hi4,
          show (C_div_br + C_div_top + C_div_ee + C_div_bot) * ε ^ (-(1 : ℝ) / 3) =
            C_div_br * ε ^ (-(1 : ℝ) / 3) + C_div_top * ε ^ (-(1 : ℝ) / 3) +
            C_div_ee * ε ^ (-(1 : ℝ) / 3) + C_div_bot * ε ^ (-(1 : ℝ) / 3) by ring]
      have hsp : ε ^ (-(1 : ℝ) / 3) = ε ^ ((2 : ℝ) / 3) / ε := by
        rw [show ε ^ ((2 : ℝ) / 3) / ε = ε ^ ((2 : ℝ) / 3) * ε ^ (-(1 : ℝ)) by
          rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add hε_pos]; norm_num
      have hrem_le : C_div_tot * ε ^ (-(1 : ℝ) / 3) ≤ (c_neg / 2) / ε := by
        rw [hsp, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hdiv_small hε_pos.le
      have hK_le : K_log ≤ c_neg / (2 * ε) :=
        (le_div_iff₀' (mul_pos two_pos hε_pos)).mpr
          (by linarith [(lt_div_iff₀' (mul_pos two_pos hK_log_pos)).mp hε_lt.1.2])
      have hlog_le : Real.log (2 * M_G_sec / m_G_sec) ≤ K_log := hK_log_def ▸ le_max_left _ _
      have hint_le : ∫ s in (0 : ℝ)..τ_u, planarDiv Vtilde (z s) ≤
          -Real.log (2 * M_G_sec / m_G_sec) := by
        linarith only [hsum, hrem_le, hK_le, hlog_le,
          show -c_neg / ε + (c_neg / 2) / ε = -(c_neg / (2 * ε)) by ring]
      have hexp_le : Real.exp (∫ s in (0 : ℝ)..τ_u, planarDiv Vtilde (z s)) ≤
          m_G_sec / (2 * M_G_sec) :=
        (Real.exp_le_exp.mpr hint_le).trans_eq (by
          rw [Real.exp_neg,
            Real.exp_log (div_pos (mul_pos two_pos hMG_sec_pos) hm_G_sec), inv_div])
      exact (mul_le_mul_of_nonneg_left hexp_le (div_pos hMG_sec_pos hm_G_sec).le).trans_eq
        (by field_simp [hm_G_sec.ne', hMG_sec_pos.ne'])
    refine ⟨τ_u, hτ_Icc,
      by dsimp only [τ_u]; rw [← hz₄_shift Δt₄]; exact hz4_Ioo,
      by dsimp only [τ_u]; rw [← hz₄_shift Δt₄]; exact hz4_diff,
      by dsimp only [τ_u]; rw [← hz₄_shift Δt₄]; exact hz4_2,
      htraj_U₀, havoid, hdiv_contr, fun hu_gt hu_bd hfix ↦ ?_⟩
    have hz01 : (z 0).1 = u₀ := by simp [z, globalSolution_zero]
    have hz02 : (z 0).2 = v_sec := by simp [z, globalSolution_zero]
    exact kolmogorov_fixedPoint_hausdorff hδ_u_pos hδ_u_lt_uf hu_f_sec hu_sec_land
      hC_q_lip_pos hCH_all_pos hε_pos hv_sec_eq hq_lip_sec hz_cont
      ⟨ht_ent_Ico.1, ht_ent_Ico.2, by dsimp only [t₂]; linarith only [hΔt₂_Ioc.1],
       by dsimp only [t₃]; linarith only [hΔt₃_pos],
       by dsimp only [τ_u]; linarith only [hΔt₄_Ioc.1]⟩
      (by rw [hz01]; exact hu_gt) (by rw [hz01]; exact hu_bd) hz02
      (by rw [hz01]; exact hfix) huent_near
      (fun s hs ↦ by rw [hz01]; exact hent_on s hs) hch1_on hz1_1 htop_on
      (fun u hu ↦ by
        obtain ⟨r, hr, hur⟩ := htop_cov_raw u hu; rw [hz₂_shift r] at hur
        exact ⟨t₁ + r,
          ⟨by linarith only [hr.1], by dsimp only [t₂]; linarith only [hr.2]⟩, hur⟩)
      hee_fwd
      (fun w hw ↦ by
        obtain ⟨r, hr, hd⟩ := hee_bwd_raw w hw; rw [hz₃_shift r] at hd
        exact ⟨t₂ + r,
          ⟨by linarith only [hr.1], by dsimp only [t₃]; linarith only [hr.2]⟩, hd⟩)
      hbot_fwd
      (fun w hw ↦ by
        rw [show τ_u = t₃ + Δt₄ from rfl, ← hz₄_shift Δt₄] at hw
        obtain ⟨r, hr, hd⟩ := hbot_bwd_raw w hw; rw [hz₄_shift r] at hd
        exact ⟨t₃ + r,
          ⟨by linarith only [hr.1], by dsimp only [τ_u]; linarith only [hr.2]⟩, hd⟩)
      hC_div_br_pos hCH_bds
  let τ_fn : ℝ → ℝ := fun u ↦
    if hu : u ∈ Icc (u_sec - δ_S) (u_sec + δ_S) then
      Classical.choose (hfour u hu)
    else c_core
  have hτ_spec : ∀ u ∈ Icc (u_sec - δ_S) (u_sec + δ_S),
      let z := globalSolution Vtilde hLip (u, v_sec)
      τ_fn u ∈ Icc c_core τ_tot ∧
      (z (τ_fn u)).1 ∈ Ioo u_sec (u_sec + δ_S / 2) ∧
      (z (τ_fn u)).1 - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) ∧ (z (τ_fn u)).2 = v_sec ∧
      (u ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) → ∀ s ∈ Icc 0 (τ_fn u), z s ∈ U₀) ∧
      (∀ s ∈ Ioo 0 (τ_fn u), z s ∉ Ici u_f ×ˢ ({v_sec} : Set ℝ)) ∧
      (M_G_sec / m_G_sec) *
        Real.exp (∫ s in (0 : ℝ)..(τ_fn u), planarDiv Vtilde (z s)) ≤ 1 / 2 ∧
      (u_sec < u → u - u_sec ≤ C_H_bot * ε ^ ((2 : ℝ) / 3) → (z (τ_fn u)).1 = u →
        Metric.hausdorffDist ((fun s ↦ z s) '' Icc 0 (τ_fn u)) Γ₀ ≤
          C_H_all * ε ^ ((2 : ℝ) / 3)) := fun u hu ↦ by
    have heq : τ_fn u = Classical.choose (hfour u hu) := by simp only [τ_fn, hu, ↓reduceDIte]
    rw [heq]; exact Classical.choose_spec (hfour u hu)
  obtain ⟨u_star, hu_star_half, T_ε, hT_ε_pos, γ_ε, W_ε, hfix, _, _, hper_ε, hderiv_ε,
      hnonconst_ε, hrange_ε, hW_open, hrange_W, hW_U₀, hW_crit, hattr_W, huniq_W⟩ :=
    exists_attracting_periodicOrbit_of_horizontalPoincare hU₀_open hU₀_U_ext hK_lip hLip hV_c2
      hε_pos (by linarith only [hδS_uf, hδS_pos]) hδS_pos hm_G_sec hMG_sec_ge hc_core_pos
      hτ_tot_ge hsec_U₀ hK_eq
      (fun u hu ↦ by rw [hV_eq (u, v_sec) (hsec_U_ext u hu)]; exact hg_sec_bds u hu)
      (fun u hu ↦ (hτ_spec u hu).1)
      (fun u hu ↦ ⟨by linarith only [(hτ_spec u hu).2.1.1, hδS_pos], (hτ_spec u hu).2.1.2⟩)
      (fun u hu ↦ (hτ_spec u hu).2.2.2.1)
      (fun u hu ↦ (hτ_spec u (Ioo_subset_Icc_self hu)).2.2.2.2.1 hu)
      (fun u hu ↦ (hτ_spec u hu).2.2.2.2.2.1)
      (fun u hu ↦ (hτ_spec u hu).2.2.2.2.2.2.1)
  have hu_star_Icc : u_star ∈ Icc (u_sec - δ_S) (u_sec + δ_S) :=
    ⟨by linarith only [hu_star_half.1, hδS_pos], by linarith only [hu_star_half.2, hδS_pos]⟩
  have hsp_star := hτ_spec u_star hu_star_Icc
  have hH_star : Metric.hausdorffDist (Set.range γ_ε) Γ₀ ≤ C_H_all * ε ^ ((2 : ℝ) / 3) := by
    rw [hrange_ε]
    exact hsp_star.2.2.2.2.2.2.2 (hfix ▸ hsp_star.2.1.1) (hfix ▸ hsp_star.2.2.1) hfix
  refine ⟨Set.range γ_ε, W_ε, hrange_W.trans hW_U₀,
    ⟨γ_ε, T_ε, hT_ε_pos, hper_ε, hderiv_ε, hnonconst_ε, rfl⟩,
    hW_open, hrange_W, hW_U₀,
    fun z₀ hz₀ ↦ by
      obtain ⟨hz0, _, hz_d, hz_lim⟩ := hattr_W z₀ hz₀
      exact ⟨_, hz0, hz_d, hz_lim⟩,
    fun hT' hper' hderiv' hrange'_U₀ ⟨t_s, ht_s⟩ ↦ ?_, hH_star⟩
  have ht_s_U₀ : _ ∈ U₀ := hrange'_U₀ ⟨t_s, rfl⟩
  have ht_s_W := hW_crit _ ht_s_U₀ ⟨0, le_rfl, fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      simpa [globalSolution_zero] using ht_s_U₀,
    by simpa [globalSolution_zero] using ht_s⟩
  exact huniq_W hT' hper' hderiv' hrange'_U₀ ⟨t_s, ht_s_W⟩

/-! ## 4. Main Contracting Entry-Exit Limit Cycle Theorem -/

/-- **Existence, attraction, uniqueness, and Hausdorff convergence of unimodal Kolmogorov
relaxation cycles**: for any open neighborhood `U` of the four-segment singular relaxation cycle
`Γ₀`, there exist an open neighborhood `U₀ ⊆ U` of `Γ₀` and `ε₀ > 0` such that for all
`ε ∈ (0, ε₀)`, the Kolmogorov slow-fast field `(u φ(u, v), ε v ψ(u, v))` admits a unique periodic
orbit `Γ_ε ⊆ U₀`, attracting in `U₀`, with `hausdorffDist Γ_ε Γ₀ → 0` as `ε → 0⁺`. -/
theorem exists_poincare_entryExit_cycle
    {Ω U : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {b_u b_v u_f u_land v₀ u_eq : ℝ}
    (hΩ_open : IsOpen Ω) (hU_open : IsOpen U)
    (hu_eq : 0 < u_eq) (hu_eq_f : u_eq < u_f) (hu_f_land : u_f < u_land)
    (hu_land_bu : u_land < b_u)
    (hv₀ : 0 < v₀) (hv₀_q0 : v₀ < q 0) (hq0_quf : q 0 < q u_f) (hquf_bv : q u_f < b_v)
    (hbox_Ω : Icc 0 b_u ×ˢ Icc 0 b_v ⊆ Ω)
    (hφ_c3 : ContDiffOn ℝ 3 φ Ω) (hψ_c3 : ContDiffOn ℝ 3 ψ Ω)
    (hq_c3 : ContDiffOn ℝ 3 q (Icc 0 b_u))
    (hφ_null : ∀ u ∈ Icc 0 b_u, φ (u, q u) = 0)
    (hφ_v : ∀ p ∈ Icc 0 b_u ×ˢ Icc 0 b_v, deriv (fun v ↦ φ (p.1, v)) p.2 < 0)
    (hq'_pos : ∀ u ∈ Ico 0 u_f, 0 < deriv q u) (hq'_uf : deriv q u_f = 0)
    (hq''_uf : iteratedDeriv 2 q u_f < 0) (hq'_neg : ∀ u ∈ Ioc u_f b_u, deriv q u < 0)
    (hψ0_neg : ∀ v ∈ Icc 0 b_v, ψ (0, v) < 0)
    (hψ_right_pos : ∀ u ∈ Icc u_f b_u, 0 < ψ (u, q u))
    (hq_land : q u_land = v₀)
    (hbal_int : ∫ v in v₀..q u_f, φ (0, v) / (v * ψ (0, v)) = 0)
    (hΓ₀_U : (((fun u ↦ (u, q u)) '' Icc u_f u_land) ∪ (Icc 0 u_f ×ˢ {q u_f}) ∪
      ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 u_land ×ˢ {v₀})) ⊆ U) :
    let Γ₀ : Set (ℝ × ℝ) :=
      ((fun u ↦ (u, q u)) '' Icc u_f u_land) ∪ (Icc 0 u_f ×ˢ {q u_f}) ∪
        ({0} ×ˢ Icc v₀ (q u_f)) ∪ (Icc 0 u_land ×ˢ {v₀})
    let K_field : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p ↦ (p.1 * φ p, ε * p.2 * ψ p)
    ∃ U₀ : Set (ℝ × ℝ), IsOpen U₀ ∧ Γ₀ ⊆ U₀ ∧ U₀ ⊆ U ∧
      ∃ ε₀ > (0 : ℝ), ∃ Γ : ℝ → Set (ℝ × ℝ),
        (∀ ε ∈ Ioo 0 ε₀,
          Γ ε ⊆ U₀ ∧
          (∃ γ : ℝ → ℝ × ℝ, ∃ T > (0 : ℝ), Periodic γ T ∧
            (∀ t : ℝ, HasDerivAt γ (K_field ε (γ t)) t) ∧
            (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Γ ε = Set.range γ) ∧
          ∃ W : Set (ℝ × ℝ), IsOpen W ∧ Γ ε ⊆ W ∧ W ⊆ U₀ ∧
            ∀ z₀ ∈ W, ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧
              (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (K_field ε (z t)) (Ici 0) t) ∧
              Tendsto (fun t ↦ Metric.infDist (z t) (Γ ε)) atTop (𝓝 0)) ∧
        (∀ ε ∈ Ioo 0 ε₀, ∀ Γ' : Set (ℝ × ℝ),
          (∃ γ : ℝ → ℝ × ℝ, ∃ T > (0 : ℝ), Periodic γ T ∧
            (∀ t : ℝ, HasDerivAt γ (K_field ε (γ t)) t) ∧
            (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧ Γ' = Set.range γ) →
          Γ' ⊆ U₀ → Γ' = Γ ε) ∧
        Tendsto (fun ε ↦ Metric.hausdorffDist (Γ ε) Γ₀) (𝓝[>] 0) (𝓝 0) := by
  classical
  intro Γ₀ K_field
  have hu_f_pos : 0 < u_f := hu_eq.trans hu_eq_f
  have hv₀_quf : v₀ < q u_f := hv₀_q0.trans hq0_quf
  let R : Set (ℝ × ℝ) := U ∩ Ω
  have hR_open : IsOpen R := hU_open.inter hΩ_open
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * φ p
  let g : ℝ × ℝ → ℝ := fun p ↦ p.2 * ψ p
  have hf_c2_R : ContDiffOn ℝ 2 f R :=
    ((contDiffOn_fst.mul hφ_c3).mono inter_subset_right).of_le (by norm_num)
  have hg_c2_R : ContDiffOn ℝ 2 g R :=
    ((contDiffOn_snd.mul hψ_c3).mono inter_subset_right).of_le (by norm_num)
  have hφ_c1_R : ContDiffOn ℝ 1 φ R := (hφ_c3.mono inter_subset_right).of_le (by norm_num)
  have hg_c1_R : ContDiffOn ℝ 1 g R := hg_c2_R.of_le (by norm_num)
  have hq_mono_left : StrictMonoOn q (Icc 0 u_f) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 u_f)
      (hq_c3.continuousOn.mono (Icc_subset_Icc_right (hu_f_land.trans hu_land_bu).le))
      fun u hu ↦ by rw [interior_Icc] at hu; exact hq'_pos u ⟨hu.1.le, hu.2⟩
  have hq_anti_right : StrictAntiOn q (Icc u_f b_u) :=
    strictAntiOn_of_deriv_neg (convex_Icc u_f b_u)
      (hq_c3.continuousOn.mono (Icc_subset_Icc_left hu_f_pos.le))
      fun u hu ↦ by rw [interior_Icc] at hu; exact hq'_neg u ⟨hu.1, hu.2.le⟩
  have hΓ₀_cpt : IsCompact Γ₀ := isCompact_singularCycle_eec
    (hq_c3.continuousOn.mono (Icc_subset_Icc hu_f_pos.le hu_land_bu.le))
  have hΓ₀_box : Γ₀ ⊆ Icc 0 u_land ×ˢ Icc v₀ (q u_f) := by
    rintro ⟨u, v⟩ (((⟨w, hw, h⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨hu_f_pos.le.trans hw.1, hw.2⟩,
        hq_land ▸ hq_anti_right.antitoneOn ⟨hw.1, hw.2.trans hu_land_bu.le⟩
          ⟨hu_f_land.le, hu_land_bu.le⟩ hw.2,
        hq_anti_right.antitoneOn ⟨le_rfl, (hu_f_land.trans hu_land_bu).le⟩
          ⟨hw.1, hw.2.trans hu_land_bu.le⟩ hw.1⟩
    · dsimp only at hu hv; rw [mem_singleton_iff.mp hv]
      exact ⟨⟨hu.1, hu.2.trans hu_f_land.le⟩, hv₀_quf.le, le_rfl⟩
    · dsimp only at hu hv; rw [mem_singleton_iff.mp hu]
      exact ⟨⟨le_rfl, (hu_f_pos.trans hu_f_land).le⟩, hv⟩
    · dsimp only at hu hv; rw [mem_singleton_iff.mp hv]
      exact ⟨hu, le_rfl, hv₀_quf.le⟩
  have hΓ₀_R : Γ₀ ⊆ R := fun p hp ↦ ⟨hΓ₀_U hp, hbox_Ω
    ⟨⟨(hΓ₀_box hp).1.1, (hΓ₀_box hp).1.2.trans hu_land_bu.le⟩,
     ⟨hv₀.le.trans (hΓ₀_box hp).2.1, (hΓ₀_box hp).2.2.trans hquf_bv.le⟩⟩⟩
  obtain ⟨r_R, hr_R_pos, hball_R⟩ := exists_tube_radius_eec hR_open hΓ₀_cpt hΓ₀_R
  set v_sec : ℝ := (v₀ + q u_f) / 2
  have hv₀_sec : v₀ < v_sec := by dsimp only [v_sec]; linarith only [hv₀_quf]
  have hvsec_quf : v_sec < q u_f := by dsimp only [v_sec]; linarith only [hv₀_quf]
  obtain ⟨u_sec, husec_Icc, hq_usec⟩ := intermediate_value_Icc' hu_f_land.le
    (hq_c3.continuousOn.mono (Icc_subset_Icc hu_f_pos.le hu_land_bu.le))
    ⟨hq_land ▸ hv₀_sec.le, hvsec_quf.le⟩
  have hv_sec_eq : v_sec = q u_sec := hq_usec.symm
  have hu_f_sec : u_f < u_sec := husec_Icc.1.lt_of_ne fun e ↦ hvsec_quf.ne (e ▸ hq_usec).symm
  have hu_sec_land : u_sec < u_land :=
    husec_Icc.2.lt_of_ne fun e ↦ hv₀_sec.ne (hq_land ▸ (e ▸ hq_usec))
  -- Entry-exit vertical window `[v_min, v_max]` and strip width `δ_u`
  set gap_v : ℝ := min (min (v₀ / 2) ((b_v - q u_f) / 2)) (r_R / 4)
  have hgap_v_pos : 0 < gap_v :=
    lt_min (lt_min (half_pos hv₀) (by linarith only [hquf_bv])) (by positivity)
  set v_min : ℝ := v₀ - gap_v
  set v_max : ℝ := q u_f + gap_v
  have hv_min_pos : 0 < v_min := by
    have h1 : gap_v ≤ v₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [v_min]; linarith only [h1, hv₀]
  have hv_max_bv : v_max < b_v := by
    have h1 : gap_v ≤ (b_v - q u_f) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [v_max]; linarith only [h1, hquf_bv]
  have hv_min_lt : v_min < v₀ := by dsimp only [v_min]; linarith only [hgap_v_pos]
  have hv_max_gt : q u_f < v_max := by dsimp only [v_max]; linarith only [hgap_v_pos]
  have h0_seg_R : ∀ v ∈ Icc v_min v_max, (0, v) ∈ R := fun v hv ↦ by
    set v' : ℝ := max v₀ (min (q u_f) v)
    refine hball_R (0, v')
      (Or.inl (Or.inr ⟨rfl, le_max_left _ _, max_le hv₀_quf.le (min_le_left _ _)⟩)) (0, v) ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    have hg_r : gap_v ≤ r_R / 4 := min_le_right _ _
    refine max_lt hr_R_pos (abs_lt.mpr ?_)
    rcases lt_or_ge v v₀ with hlt | hge
    · dsimp only [v']; rw [min_eq_right (hlt.le.trans hv₀_quf.le), max_eq_left hlt.le]
      dsimp only [v_min] at hv
      exact ⟨by linarith only [hv.1, hg_r, hr_R_pos], by linarith only [hlt, hr_R_pos]⟩
    · rcases le_or_gt v (q u_f) with hle | hgt
      · dsimp only [v']; rw [min_eq_right hle, max_eq_right hge, sub_self]
        exact ⟨by linarith only [hr_R_pos], hr_R_pos⟩
      · dsimp only [v']; rw [min_eq_left hgt.le, max_eq_right hv₀_quf.le]
        dsimp only [v_max] at hv
        exact ⟨by linarith only [hgt, hr_R_pos], by linarith only [hv.2, hg_r, hr_R_pos]⟩
  have hψ_neg_open : IsOpen {p ∈ R | 0 < p.2 ∧ ψ p < 0} := by
    change IsOpen (R ∩ (Prod.snd ⁻¹' Ioi (0 : ℝ) ∩ ψ ⁻¹' Iio (0 : ℝ)))
    rw [← Set.inter_assoc]
    exact (hψ_c3.continuousOn.mono
      (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage
      (hR_open.inter (isOpen_Ioi.preimage continuous_snd)) isOpen_Iio
  obtain ⟨r_ψ0, hr_ψ0_pos, hball_ψ0⟩ := exists_tube_radius_eec hψ_neg_open
    (isCompact_singleton.prod isCompact_Icc) (K := ({0} : Set ℝ) ×ˢ Icc v_min v_max)
    fun ⟨u, v⟩ ⟨hp1, hp2⟩ ↦ by
      have hu0 : u = 0 := mem_singleton_iff.mp hp1; subst hu0
      exact ⟨h0_seg_R v hp2, lt_of_lt_of_le hv_min_pos hp2.1,
        hψ0_neg v ⟨hv_min_pos.le.trans hp2.1, hp2.2.trans hv_max_bv.le⟩⟩
  set v_lo : ℝ := (v₀ + q 0) / 2
  set v_hi : ℝ := (q 0 + q u_f) / 2
  have hφ0_anti : StrictAntiOn (fun v ↦ φ (0, v)) (Icc 0 b_v) :=
    strictAntiOn_phi_snd hΩ_open hbox_Ω hφ_c3 hφ_v
      ⟨le_rfl, by linarith only [hu_f_pos, hu_f_land, hu_land_bu]⟩
  have hq0_Icc : q 0 ∈ Icc 0 b_v := ⟨(hv₀.trans hv₀_q0).le, (hq0_quf.trans hquf_bv).le⟩
  have hφ0_q0 : φ (0, q 0) = 0 :=
    hφ_null 0 ⟨le_rfl, by linarith only [hu_f_pos, hu_f_land, hu_land_bu]⟩
  obtain ⟨r_φhi, hr_φhi_pos, hball_φhi⟩ := exists_tube_radius_eec
    ((hφ_c3.continuousOn.mono inter_subset_right).isOpen_inter_preimage hR_open
      (isOpen_Iio (a := (0 : ℝ))))
    (isCompact_singleton.prod isCompact_Icc) (K := ({0} : Set ℝ) ×ˢ Icc v_hi v_max)
    fun ⟨u, v⟩ ⟨hp1, hp2⟩ ↦ by
      have hu0 : u = 0 := mem_singleton_iff.mp hp1; subst hu0
      have hv_gt : q 0 < v := by dsimp only [v_hi] at hp2; linarith only [hp2.1, hq0_quf]
      exact ⟨h0_seg_R v ⟨(hv_min_lt.trans (hv₀_q0.trans hv_gt)).le, hp2.2⟩,
        (hφ0_anti hq0_Icc ⟨(hv₀.trans (hv₀_q0.trans hv_gt)).le, hp2.2.trans hv_max_bv.le⟩
          hv_gt).trans_eq hφ0_q0⟩
  obtain ⟨r_φlo, hr_φlo_pos, hball_φlo⟩ := exists_tube_radius_eec
    ((hφ_c3.continuousOn.mono inter_subset_right).isOpen_inter_preimage hR_open
      (isOpen_Ioi (a := (0 : ℝ))))
    (isCompact_singleton.prod isCompact_Icc) (K := ({0} : Set ℝ) ×ˢ Icc v_min v_lo)
    fun ⟨u, v⟩ ⟨hp1, hp2⟩ ↦ by
      have hu0 : u = 0 := mem_singleton_iff.mp hp1; subst hu0
      have hv_lt : v < q 0 := by dsimp only [v_lo] at hp2; linarith only [hp2.2, hv₀_q0]
      exact ⟨h0_seg_R v ⟨hp2.1, (hv_lt.trans (hq0_quf.trans hv_max_gt)).le⟩,
        hφ0_q0.symm.trans_lt
          (hφ0_anti ⟨hv_min_pos.le.trans hp2.1, hv_lt.le.trans hq0_Icc.2⟩ hq0_Icc hv_lt)⟩
  obtain ⟨δ_u, hδ_u_def⟩ : ∃ x, x = min (min (u_eq / 2) (r_R / 4))
      (min (r_ψ0 / 2) (min (r_φhi / 2) (r_φlo / 2))) := ⟨_, rfl⟩
  have hδ_u_pos : 0 < δ_u := by
    rw [hδ_u_def]; simp only [lt_min_iff]
    exact ⟨⟨half_pos hu_eq, by positivity⟩,
      ⟨half_pos hr_ψ0_pos, ⟨half_pos hr_φhi_pos, half_pos hr_φlo_pos⟩⟩⟩
  have hδ_u_le := le_of_eq hδ_u_def; simp only [le_min_iff] at hδ_u_le
  have hδ_u_lt_uf : δ_u < u_f := by linarith only [hδ_u_le.1.1, hu_eq, hu_eq_f]
  have hstrip_ψ0 : ∀ p ∈ Icc (-δ_u) δ_u ×ˢ Icc v_min v_max,
      p ∈ R ∧ 0 < p.2 ∧ ψ p < 0 := fun p hp ↦ by
    refine hball_ψ0 (0, p.2) ⟨rfl, hp.2⟩ p ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt (abs_lt.mpr ⟨by linarith only [hp.1.1, hδ_u_le.2.1, hr_ψ0_pos],
      by linarith only [hp.1.2, hδ_u_le.2.1, hr_ψ0_pos]⟩) hr_ψ0_pos
  let B_ee : Set (ℝ × ℝ) := Icc 0 δ_u ×ˢ Icc v_min v_max
  have hB_ee_R : B_ee ⊆ R := fun p hp ↦
    (hstrip_ψ0 p ⟨⟨by linarith only [hp.1.1, hδ_u_pos], hp.1.2⟩, hp.2⟩).1
  have hg_neg_ee : ∀ p ∈ B_ee, g p < 0 := fun p hp ↦ by
    obtain ⟨_, hp2, hψn⟩ := hstrip_ψ0 p ⟨⟨by linarith only [hp.1.1, hδ_u_pos], hp.1.2⟩, hp.2⟩
    exact mul_neg_of_pos_of_neg hp2 hψn
  have hφ_hi_ee : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_hi v_max, φ p < 0 := fun p hp ↦ by
    refine (hball_φhi (0, p.2) ⟨rfl, hp.2⟩ p ?_).2
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt (abs_lt.mpr ⟨by linarith only [hp.1.1, hr_φhi_pos],
      by linarith only [hp.1.2, hδ_u_le.2.2.1, hr_φhi_pos]⟩) hr_φhi_pos
  have hφ_lo_ee : ∀ p ∈ Icc 0 δ_u ×ˢ Icc v_min v_lo, 0 < φ p := fun p hp ↦ by
    refine (hball_φlo (0, p.2) ⟨rfl, hp.2⟩ p ?_).2
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt (abs_lt.mpr ⟨by linarith only [hp.1.1, hr_φlo_pos],
      by linarith only [hp.1.2, hδ_u_le.2.2.2, hr_φlo_pos]⟩) hr_φlo_pos
  -- Right-branch nullcline tube `N₀` and width `δ₀`
  have hψ_pos_open : IsOpen {p ∈ R | 0 < p.2 ∧ 0 < ψ p} := by
    change IsOpen (R ∩ (Prod.snd ⁻¹' Ioi (0 : ℝ) ∩ ψ ⁻¹' Ioi (0 : ℝ)))
    rw [← Set.inter_assoc]
    exact (hψ_c3.continuousOn.mono
      (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage
      (hR_open.inter (isOpen_Ioi.preimage continuous_snd)) isOpen_Ioi
  obtain ⟨r_arc, hr_arc_pos, hball_arc⟩ := exists_tube_radius_eec hψ_pos_open
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk
      (hq_c3.continuousOn.mono (Icc_subset_Icc hu_f_pos.le hu_land_bu.le))))
    fun p ⟨u, hu, heq⟩ ↦ by
      rw [← heq]
      have hGE : v₀ ≤ q u := hq_land ▸ hq_anti_right.antitoneOn
        ⟨hu.1, hu.2.trans hu_land_bu.le⟩ ⟨hu_f_land.le, hu_land_bu.le⟩ hu.2
      exact ⟨hΓ₀_R (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩))), lt_of_lt_of_le hv₀ hGE,
        hψ_right_pos u ⟨hu.1, hu.2.trans hu_land_bu.le⟩⟩
  set tol_q : ℝ := min (r_arc / 3) (min (v₀ / 4) ((b_v - q u_f) / 4))
  have htol_q_pos : 0 < tol_q :=
    lt_min (by positivity) (lt_min (by positivity) (by linarith only [hquf_bv]))
  obtain ⟨η_q, hη_q_pos, huc_q⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq_c3.continuousOn) tol_q htol_q_pos
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ x, x = min (min ((u_f - δ_u) / 2) ((b_u - u_land) / 2))
      (min (min (r_arc / 3) (η_q / 2)) (min (gap_v / 2) (r_R / 4))) := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by
    rw [hδ₀_def]; simp only [lt_min_iff]
    exact ⟨⟨by linarith only [hδ_u_lt_uf], by linarith only [hu_land_bu]⟩,
      ⟨⟨by positivity, half_pos hη_q_pos⟩, ⟨half_pos hgap_v_pos, by positivity⟩⟩⟩
  have hδ₀_le := le_of_eq hδ₀_def; simp only [le_min_iff] at hδ₀_le
  let N₀ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (u_f - δ₀) (u_land + δ₀) ∧ |p.2 - q p.1| ≤ δ₀}
  have hN₀_u_sub : Icc (u_f - δ₀) (u_land + δ₀) ⊆ Icc 0 b_u := fun u hu ↦
    ⟨by linarith only [hu.1, hδ₀_le.1.1, hδ_u_pos, hu_f_pos],
     by linarith only [hu.2, hδ₀_le.1.2, hu_land_bu]⟩
  have hq_bds_ext : ∀ u ∈ Icc 0 (u_land + δ₀), q u ∈ Icc 0 b_v := fun u hu ↦ by
    rcases le_or_gt u u_f with hle | hgt
    · exact ⟨(hv₀.trans hv₀_q0).le.trans
          (hq_mono_left.monotoneOn ⟨le_rfl, hu_f_pos.le⟩ ⟨hu.1, hle⟩ hu.1),
        (hq_mono_left.monotoneOn ⟨hu.1, hle⟩ ⟨hu_f_pos.le, le_rfl⟩ hle).trans hquf_bv.le⟩
    · rcases le_or_gt u u_land with hle2 | hgt2
      · exact ⟨hv₀.le.trans (hq_land ▸ hq_anti_right.antitoneOn
            ⟨hgt.le, hle2.trans hu_land_bu.le⟩ ⟨hu_f_land.le, hu_land_bu.le⟩ hle2),
          (hq_anti_right.antitoneOn ⟨le_rfl, (hu_f_land.trans hu_land_bu).le⟩
            ⟨hgt.le, hle2.trans hu_land_bu.le⟩ hgt.le).trans hquf_bv.le⟩
      · have hdiff := huc_q u ⟨hu.1, by linarith only [hu.2, hδ₀_le.1.2, hu_land_bu]⟩
          u_land ⟨(hu_f_pos.trans hu_f_land).le, hu_land_bu.le⟩ (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt2)]
            linarith only [hu.2, hδ₀_le.2.1.2, hη_q_pos])
        rw [Real.dist_eq, hq_land] at hdiff
        have htol_v0 : tol_q ≤ v₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
        exact ⟨by linarith only [(abs_lt.mp hdiff).1, htol_v0, hv₀],
          (hq_anti_right.antitoneOn ⟨le_rfl, (hu_f_land.trans hu_land_bu).le⟩
            ⟨hgt.le, by linarith only [hu.2, hδ₀_le.1.2, hu_land_bu]⟩ hgt.le).trans hquf_bv.le⟩
  have hN₀_props : ∀ p ∈ N₀,
      p ∈ R ∧ 0 < p.2 ∧ 0 < ψ p ∧ p ∈ Icc 0 b_u ×ˢ Icc 0 b_v ∧ 0 < p.1 := fun p hp ↦ by
    set u' : ℝ := max u_f (min u_land p.1)
    have hu'_arc : u' ∈ Icc u_f u_land :=
      ⟨le_max_left _ _, max_le hu_f_land.le (min_le_left _ _)⟩
    have hu_diff : |p.1 - u'| ≤ δ₀ := by
      rcases lt_or_ge p.1 u_f with hlt | hge
      · dsimp only [u']; rw [min_eq_right (hlt.le.trans hu_f_land.le), max_eq_left hlt.le]
        exact abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hlt, hδ₀_pos]⟩
      · rcases le_or_gt p.1 u_land with hle | hgt
        · dsimp only [u']; rw [min_eq_right hle, max_eq_right hge, sub_self, abs_zero]
          exact hδ₀_pos.le
        · dsimp only [u']; rw [min_eq_left hgt.le, max_eq_right hu_f_land.le]
          exact abs_le.mpr ⟨by linarith only [hgt, hδ₀_pos], by linarith only [hp.1.2]⟩
    have hq_diff : |q p.1 - q u'| < tol_q := by
      have hd := huc_q p.1 (hN₀_u_sub hp.1) u'
        ⟨hu_f_pos.le.trans hu'_arc.1, hu'_arc.2.trans hu_land_bu.le⟩
        (by rw [Real.dist_eq]; linarith only [hu_diff, hδ₀_le.2.1.2, hη_q_pos])
      rwa [Real.dist_eq] at hd
    have hdist_arc : dist p (u', q u') < r_arc := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have htri : |p.2 - q u'| ≤ |p.2 - q p.1| + |q p.1 - q u'| := by
        simpa [sub_add_sub_cancel] using abs_add_le (p.2 - q p.1) (q p.1 - q u')
      have htol1 : tol_q ≤ r_arc / 3 := min_le_left _ _
      exact max_lt (by linarith only [hu_diff, hδ₀_le.2.1.1, hr_arc_pos])
        (by linarith only [htri, hp.2, hq_diff, hδ₀_le.2.1.1, htol1, hr_arc_pos])
    obtain ⟨hp_R, hp2_pos, hψ_pos⟩ := hball_arc (u', q u') ⟨u', hu'_arc, rfl⟩ p hdist_arc
    have hqu'_hi := hq_anti_right.antitoneOn ⟨le_rfl, (hu_f_land.trans hu_land_bu).le⟩
      ⟨hu'_arc.1, hu'_arc.2.trans hu_land_bu.le⟩ hu'_arc.1
    have htol_bv : tol_q ≤ (b_v - q u_f) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hgap_bv : gap_v ≤ (b_v - q u_f) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨hp_R, hp2_pos, hψ_pos, ⟨hN₀_u_sub hp.1, hp2_pos.le,
      by linarith only [(abs_le.mp hp.2).2, (abs_lt.mp hq_diff).2, hqu'_hi, hδ₀_le.2.2.1,
        hgap_bv, htol_bv, hquf_bv]⟩,
      by linarith only [hp.1.1, hδ₀_le.1.1, hδ_u_pos, hu_f_pos]⟩
  have hN₀_R : N₀ ⊆ R := fun p hp ↦ (hN₀_props p hp).1
  have hf_v_neg_N₀ : ∀ p ∈ N₀, fderiv ℝ f p (0, 1) < 0 := fun p hp ↦
    fderiv_f_snd_neg hΩ_open hbox_Ω hφ_c3 hφ_v (hN₀_props p hp).2.2.2.1 (hN₀_props p hp).2.2.2.2
  have hg_pos_N₀ : ∀ p ∈ N₀, 0 < g p := fun p hp ↦
    mul_pos (hN₀_props p hp).2.1 (hN₀_props p hp).2.2.1
  let B_bot : Set (ℝ × ℝ) := Icc δ_u (u_land + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)
  have hB_bot_R : B_bot ⊆ R := fun p hp ↦ by
    set u' : ℝ := min u_land p.1
    refine hball_R (u', v₀)
      (Or.inr ⟨⟨le_min (hu_f_pos.trans hu_f_land).le (hδ_u_pos.le.trans hp.1.1),
        min_le_left _ _⟩, rfl⟩) p ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hu_d : |p.1 - u'| ≤ δ₀ := by
      rcases le_or_gt p.1 u_land with hle | hgt
      · dsimp only [u']; rw [min_eq_right hle, sub_self, abs_zero]; exact hδ₀_pos.le
      · dsimp only [u']; rw [min_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt)]
        linarith only [hp.1.2]
    exact max_lt (by linarith only [hu_d, hδ₀_le.2.2.2, hr_R_pos])
      (abs_lt.mpr ⟨by linarith only [hp.2.1, hδ₀_le.2.2.2, hr_R_pos],
        by linarith only [hp.2.2, hδ₀_le.2.2.2, hr_R_pos]⟩)
  set δ_v : ℝ := δ₀ / 2
  have hδ_v_pos : 0 < δ_v := half_pos hδ₀_pos
  obtain ⟨η_fold, hη_fold_pos, huc_fold⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq_c3.continuousOn) (δ₀ / 2) (half_pos hδ₀_pos)
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ x, x = min (min ((u_f - δ_u) / 4) (δ₀ / 2)) (η_fold / 2) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by
    rw [hδ₁_def]; simp only [lt_min_iff]
    exact ⟨⟨by linarith only [hδ_u_lt_uf], half_pos hδ₀_pos⟩, half_pos hη_fold_pos⟩
  have hδ₁_le := le_of_eq hδ₁_def; simp only [le_min_iff] at hδ₁_le
  have hδ₁_mem : δ₁ ∈ Ioo 0 ((u_f - δ_u) / 2) :=
    ⟨hδ₁_pos, by linarith only [hδ₁_le.1.1, hδ_u_lt_uf]⟩
  let B_top : Set (ℝ × ℝ) := Icc δ_u (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v)
  let B_fold : Set (ℝ × ℝ) := Icc (u_f - δ₁) (u_f + δ₁) ×ˢ Icc (q u_f - δ_v) (q u_f + δ_v)
  have hB_top_R : B_top ⊆ R := fun p hp ↦ by
    set u' : ℝ := min u_f p.1
    refine hball_R (u', q u_f)
      (Or.inl (Or.inl (Or.inr ⟨⟨le_min hu_f_pos.le (hδ_u_pos.le.trans hp.1.1),
        min_le_left _ _⟩, rfl⟩))) p ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hu_d : |p.1 - u'| ≤ δ₁ := by
      rcases le_or_gt p.1 u_f with hle | hgt
      · dsimp only [u']; rw [min_eq_right hle, sub_self, abs_zero]; exact hδ₁_pos.le
      · dsimp only [u']; rw [min_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt)]
        linarith only [hp.1.2]
    dsimp only [B_top, δ_v] at hp
    exact max_lt (by linarith only [hu_d, hδ₁_le.1.2, hδ₀_le.2.2.2, hr_R_pos])
      (abs_lt.mpr ⟨by linarith only [hp.2.1, hδ₀_le.2.2.2, hr_R_pos],
        by linarith only [hp.2.2, hδ₀_le.2.2.2, hr_R_pos]⟩)
  have hB_fold_N₀ : B_fold ⊆ N₀ := fun p hp ↦ by
    have hp1_bu : p.1 ∈ Icc 0 b_u :=
      ⟨by linarith only [hp.1.1, hδ₁_le.1.2, hδ₀_le.1.1, hδ_u_pos, hu_f_pos, hδ₀_pos],
       by linarith only [hp.1.2, hδ₁_le.1.2, hδ₀_pos, hu_f_land, hδ₀_le.1.2, hu_land_bu]⟩
    have hq_d := huc_fold p.1 hp1_bu u_f ⟨hu_f_pos.le, (hu_f_land.trans hu_land_bu).le⟩ (by
      rw [Real.dist_eq]; exact abs_lt.mpr
        ⟨by linarith only [hp.1.1, hδ₁_le.2, hη_fold_pos],
         by linarith only [hp.1.2, hδ₁_le.2, hη_fold_pos]⟩)
    rw [Real.dist_eq] at hq_d
    have htri : |p.2 - q p.1| ≤ |p.2 - q u_f| + |q u_f - q p.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (p.2 - q u_f) (q u_f - q p.1)
    rw [abs_sub_comm (q u_f) (q p.1)] at htri; dsimp only [B_fold, δ_v] at hp
    have hp2_d : |p.2 - q u_f| ≤ δ₀ / 2 :=
      abs_le.mpr ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩
    exact ⟨⟨by linarith only [hp.1.1, hδ₁_le.1.2, hδ₀_pos],
      by linarith only [hp.1.2, hδ₁_le.1.2, hδ₀_pos, hu_f_land]⟩,
      by linarith only [htri, hq_d, hp2_d]⟩
  have hf_jump_neg : ∀ u ∈ Ico δ_u u_f, f (u, q u_f) < 0 := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_u_pos hu.1
    have huI : u ∈ Icc 0 b_u := ⟨hu_pos.le, hu.2.le.trans (hu_f_land.trans hu_land_bu).le⟩
    exact mul_neg_of_pos_of_neg hu_pos (hφ_null u huI ▸
      strictAntiOn_phi_snd hΩ_open hbox_Ω hφ_c3 hφ_v huI
        (hq_bds_ext u ⟨hu_pos.le, hu.2.le.trans (hu_f_land.le.trans (by linarith only [hδ₀_pos]))⟩)
        ⟨(hv₀.trans hv₀_quf).le, hquf_bv.le⟩
        (hq_mono_left ⟨hu_pos.le, hu.2.le⟩ ⟨hu_f_pos.le, le_rfl⟩ hu.2))
  have hf_jump_pos : ∀ u ∈ Ico δ_u u_land, 0 < f (u, v₀) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hδ_u_pos hu.1
    have huI : u ∈ Icc 0 b_u := ⟨hu_pos.le, hu.2.le.trans hu_land_bu.le⟩
    have hq_gt : v₀ < q u := by
      rcases le_or_gt u u_f with hle | hgt
      · exact hv₀_q0.trans_le (hq_mono_left.monotoneOn ⟨le_rfl, hu_f_pos.le⟩ ⟨hu_pos.le, hle⟩
          hu_pos.le)
      · exact hq_land ▸ hq_anti_right ⟨hgt.le, hu.2.le.trans hu_land_bu.le⟩
          ⟨hu_f_land.le, hu_land_bu.le⟩ hu.2
    exact mul_pos hu_pos (hφ_null u huI ▸
      strictAntiOn_phi_snd hΩ_open hbox_Ω hφ_c3 hφ_v huI ⟨hv₀.le, (hv₀_quf.trans hquf_bv).le⟩
        (hq_bds_ext u ⟨hu_pos.le, hu.2.le.trans (by linarith only [hδ₀_pos])⟩) hq_gt)
  -- Instantiate the four stage theorems
  obtain ⟨δ_S_raw, A_br, ε_br, c_core, τ_br, c_neg, C_div_br, hδS_raw_mem, hA_br_pos, hε_br_pos,
      hc_core_pos, hτ_br_ge, hc_neg_pos, hC_div_br_pos, hstage1⟩ :=
    rightBranch_section_to_fold hu_f_sec hu_sec_land hδ₀_pos hR_open hN₀_R
      (hq_c3.mono hN₀_u_sub) hf_c2_R hg_c2_R
      (fun u hu ↦ by simp [f, hφ_null u (hN₀_u_sub hu)])
      hf_v_neg_N₀ hg_pos_N₀ hq'_uf hq''_uf
      (fun u hu ↦ hq'_neg u ⟨hu.1, by linarith only [hu.2, hδ₀_le.1.2, hu_land_bu]⟩) hv_sec_eq
  obtain ⟨η_sec, hη_sec_pos, huc_sec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq_c3.continuousOn) (δ₀ / 4) (by positivity)
  set δ_S : ℝ := min (δ_S_raw / 2) (η_sec / 2)
  have hδS_pos : 0 < δ_S := lt_min (half_pos hδS_raw_mem.1) (half_pos hη_sec_pos)
  have hδS_le_raw : δ_S ≤ δ_S_raw := (min_le_left _ _).trans (by linarith only [hδS_raw_mem.1])
  have hδS_uf : δ_S < (u_sec - u_f) / 4 :=
    lt_of_le_of_lt hδS_le_raw (hδS_raw_mem.2.trans_le (min_le_left _ _))
  have hδS_ul : δ_S < (u_land - u_sec) / 4 :=
    lt_of_le_of_lt hδS_le_raw (hδS_raw_mem.2.trans_le (min_le_right _ _))
  obtain ⟨ε_top, C_top, C_in, C_div_top, hε_top_pos, hC_top_pos, hC_in_pos, hC_div_top_pos,
      hstage2⟩ :=
    topFold_jump_to_line hδ_u_pos hδ_u_lt_uf hδ₁_mem hδ_v_pos hA_br_pos hR_open hB_top_R
      (hq_c3.mono fun u hu ↦ ⟨hδ_u_pos.le.trans hu.1,
        by linarith only [hu.2, hδ₁_le.1.2, hδ₀_pos, hu_f_land, hδ₀_le.1.2]⟩)
      hf_c2_R hg_c2_R
      (fun u hu ↦ by simp [f, hφ_null u ⟨hδ_u_pos.le.trans hu.1,
        by linarith only [hu.2, hδ₁_le.1.2, hδ₀_pos, hu_f_land, hδ₀_le.1.2]⟩])
      (fun p hp ↦ hf_v_neg_N₀ p (hB_fold_N₀ hp)) (fun p hp ↦ hg_pos_N₀ p (hB_fold_N₀ hp))
      hq'_uf hq''_uf hf_jump_neg
  obtain ⟨ε_ee, τ_ee_min, τ_ee_max, C_out, _, C_H_ee, C_div_ee, hε_ee_pos, hτ_ee_min_pos,
      hτ_ee_le, hC_out_pos, _, _, hC_div_ee_pos, hstage3⟩ :=
    exists_entryExit_transition hδ_u_pos hv_min_lt hv₀_q0 hq0_quf hv_max_gt hR_open hB_ee_R
      hφ_c1_R hg_c1_R hg_neg_ee
      (fun v hv ↦ hφ0_q0.symm.trans_lt
        (hφ0_anti ⟨hv_min_pos.le.trans hv.1, hv.2.le.trans hq0_Icc.2⟩ hq0_Icc hv.2))
      (fun v hv ↦ (hφ0_anti hq0_Icc ⟨(hv₀.trans (hv₀_q0.trans hv.1)).le,
        hv.2.trans hv_max_bv.le⟩ hv.1).trans_eq hφ0_q0)
      hbal_int hφ_hi_ee hφ_lo_ee hC_in_pos
  obtain ⟨_, ε_bot, τ_bot, C_H_bot, C_div_bot, _, hε_bot_pos, hτ_bot_pos, _,
      hC_div_bot_pos, hstage4⟩ :=
    bottomJump_landing_to_section hδ_u_lt_uf hu_f_sec hu_sec_land hδ₀_pos hC_out_pos
      ⟨hδS_pos, hδS_ul⟩ hR_open hB_bot_R hN₀_R (hq_c3.mono hN₀_u_sub) hf_c2_R hg_c2_R
      (fun u hu ↦ by simp [f, hφ_null u (hN₀_u_sub hu)])
      hf_v_neg_N₀ hg_pos_N₀ hq'_uf hq''_uf
      (fun u hu ↦ hq'_neg u ⟨hu.1, by linarith only [hu.2, hδ₀_le.1.2, hu_land_bu]⟩)
      hq_land hv_sec_eq hf_jump_pos
  -- Global cutoff neighborhood `U_ext` and open neighborhood `U₀`
  obtain ⟨U_ext, hU_ext_open, hK_U_ext, hU_ext_R, hcutoff_ε⟩ :=
    exists_cutoff_kolmogorov_ext hR_open inter_subset_right
      ((((hΓ₀_cpt.union (isCompact_Icc.prod isCompact_Icc)).union
        (isCompact_Icc.prod isCompact_Icc)).union (isCompact_Icc.prod isCompact_Icc)).union
        (isCompact_nullclineTube (hq_c3.continuousOn.mono hN₀_u_sub)))
      (union_subset (union_subset (union_subset (union_subset hΓ₀_R hB_ee_R) hB_top_R) hB_bot_R)
        hN₀_R) hφ_c3 hψ_c3
  have hΓ₀_U_ext : Γ₀ ⊆ U_ext :=
    (((subset_union_left.trans subset_union_left).trans subset_union_left).trans
      subset_union_left).trans hK_U_ext
  have hB_ee_U_ext : B_ee ⊆ U_ext :=
    (((subset_union_right.trans subset_union_left).trans subset_union_left).trans
      subset_union_left).trans hK_U_ext
  have hB_top_U_ext : B_top ⊆ U_ext :=
    ((subset_union_right.trans subset_union_left).trans subset_union_left).trans hK_U_ext
  have hB_bot_U_ext : B_bot ⊆ U_ext := (subset_union_right.trans subset_union_left).trans hK_U_ext
  have hN₀_U_ext : N₀ ⊆ U_ext := subset_union_right.trans hK_U_ext
  obtain ⟨r_Uext, hr_Uext_pos, hball_Uext⟩ := exists_tube_radius_eec hU_ext_open hΓ₀_cpt hΓ₀_U_ext
  obtain ⟨r_uf, hr_uf_pos, hball_uf⟩ := Metric.isOpen_iff.mp hψ_pos_open (u_f, q u_f)
    (hball_arc (u_f, q u_f) ⟨u_f, ⟨le_rfl, hu_f_land.le⟩, rfl⟩ (u_f, q u_f) (by simp [hr_arc_pos]))
  obtain ⟨δ_uf, hδ_uf_def⟩ : ∃ x, x = min (r_uf / 2) (min (u_f / 2) ((u_land - u_f) / 2)) :=
    ⟨_, rfl⟩
  have hδ_uf_pos : 0 < δ_uf := by
    rw [hδ_uf_def]
    exact lt_min (half_pos hr_uf_pos)
      (lt_min (half_pos hu_f_pos) (half_pos (sub_pos.mpr hu_f_land)))
  have hδ_uf_le := le_of_eq hδ_uf_def; simp only [le_min_iff] at hδ_uf_le
  set gap_quf : ℝ := q u_f - max (q (u_f - δ_uf)) (q (u_f + δ_uf))
  have hgap_quf_pos : 0 < gap_quf := sub_pos.mpr (max_lt
    (hq_mono_left ⟨by linarith only [hδ_uf_le.2.1, hu_f_pos], by linarith only [hδ_uf_pos]⟩
      ⟨hu_f_pos.le, le_rfl⟩ (by linarith only [hδ_uf_pos]))
    (hq_anti_right ⟨le_rfl, (hu_f_land.trans hu_land_bu).le⟩
      ⟨by linarith only [hδ_uf_pos], by linarith only [hδ_uf_le.2.2, hu_f_land, hu_land_bu]⟩
      (by linarith only [hδ_uf_pos])))
  obtain ⟨r_ul, hr_ul_pos, hball_ul⟩ := Metric.isOpen_iff.mp hψ_pos_open (u_land, v₀)
    (hq_land ▸ hball_arc (u_land, q u_land) ⟨u_land, ⟨hu_f_land.le, le_rfl⟩, rfl⟩
      (u_land, q u_land) (by simp [hr_arc_pos]))
  obtain ⟨δ_ul, hδ_ul_def⟩ : ∃ x, x = min (r_ul / 2) ((u_land - u_f) / 2) := ⟨_, rfl⟩
  have hδ_ul_pos : 0 < δ_ul := by
    rw [hδ_ul_def]; exact lt_min (half_pos hr_ul_pos) (half_pos (sub_pos.mpr hu_f_land))
  have hδ_ul_le := le_of_eq hδ_ul_def; simp only [le_min_iff] at hδ_ul_le
  set gap_qul : ℝ := min (q 0) (q (u_land - δ_ul)) - v₀
  have hgap_qul_pos : 0 < gap_qul := sub_pos.mpr (lt_min hv₀_q0
    (hq_land ▸ hq_anti_right ⟨by linarith only [hδ_ul_le.2, hu_f_land],
      by linarith only [hδ_ul_pos, hu_land_bu]⟩ ⟨hu_f_land.le, hu_land_bu.le⟩
      (by linarith only [hδ_ul_pos])))
  set gap_qsec : ℝ := min (q (u_sec - δ_S / 2) - v_sec) (v_sec - q (u_sec + δ_S / 2))
  have hgap_qsec_pos : 0 < gap_qsec := lt_min
    (sub_pos.mpr (hv_sec_eq ▸ hq_anti_right
      ⟨by linarith only [hδS_uf, hδS_pos], by linarith only [hδS_pos, hu_sec_land, hu_land_bu]⟩
      ⟨hu_f_sec.le, hu_sec_land.le.trans hu_land_bu.le⟩ (by linarith only [hδS_pos])))
    (sub_pos.mpr (hv_sec_eq ▸ hq_anti_right
      ⟨hu_f_sec.le, hu_sec_land.le.trans hu_land_bu.le⟩
      ⟨by linarith only [hu_f_sec, hδS_pos], by linarith only [hδS_ul, hδS_pos, hu_land_bu]⟩
      (by linarith only [hδS_pos])))
  obtain ⟨ρ₀, hρ₀_def⟩ : ∃ x, x =
      min (min (min r_Uext (δ₀ / 2)) (min δ_u (gap_v / 2)))
        (min (min ((q u_f - v₀) / 8) (r_arc / 2))
          (min (min gap_qsec (δ_S / 2))
            (min (min gap_quf (δ_uf / 2)) (min gap_qul (δ_ul / 2))))) := ⟨_, rfl⟩
  have hρ₀_pos : 0 < ρ₀ := by
    rw [hρ₀_def]; simp only [lt_min_iff]
    exact ⟨⟨⟨hr_Uext_pos, half_pos hδ₀_pos⟩, ⟨hδ_u_pos, half_pos hgap_v_pos⟩⟩,
      ⟨⟨by linarith only [hv₀_quf], half_pos hr_arc_pos⟩,
       ⟨⟨hgap_qsec_pos, half_pos hδS_pos⟩,
        ⟨⟨hgap_quf_pos, half_pos hδ_uf_pos⟩, ⟨hgap_qul_pos, half_pos hδ_ul_pos⟩⟩⟩⟩⟩
  have hρ₀_le := le_of_eq hρ₀_def; simp only [le_min_iff] at hρ₀_le
  let B_sec : Set (ℝ × ℝ) := Ioo (u_sec - δ_S) (u_sec + δ_S) ×ˢ Ioo (v_sec - ρ₀) (v_sec + ρ₀)
  let U₀ : Set (ℝ × ℝ) := (⋃ w ∈ Γ₀, Metric.ball w ρ₀) ∪ B_sec
  have hU₀_open : IsOpen U₀ :=
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).union (isOpen_Ioo.prod isOpen_Ioo)
  have hΓ₀_U₀ : Γ₀ ⊆ U₀ := fun w hw ↦
    Or.inl (mem_iUnion₂.mpr ⟨w, hw, Metric.mem_ball_self hρ₀_pos⟩)
  have hB_sec_N₀ : ∀ p, p.1 ∈ Icc (u_sec - δ_S) (u_sec + δ_S) →
      |p.2 - v_sec| ≤ ρ₀ → p ∈ N₀ := fun p hp1 hp2 ↦ by
    have hη : δ_S ≤ η_sec / 2 := min_le_right _ _
    have hqd := huc_sec p.1 ⟨by linarith only [hp1.1, hδS_uf, hδS_pos, hu_f_pos],
      by linarith only [hp1.2, hδS_ul, hδS_pos, hu_land_bu]⟩ u_sec
      ⟨(hu_f_pos.trans hu_f_sec).le, (hu_sec_land.trans hu_land_bu).le⟩
      (by rw [Real.dist_eq]; exact abs_lt.mpr
            ⟨by linarith only [hp1.1, hη, hη_sec_pos], by linarith only [hp1.2, hη, hη_sec_pos]⟩)
    rw [Real.dist_eq, ← hv_sec_eq] at hqd
    have htri : |p.2 - q p.1| ≤ |p.2 - v_sec| + |v_sec - q p.1| := by
      simpa [sub_add_sub_cancel] using abs_add_le (p.2 - v_sec) (v_sec - q p.1)
    rw [abs_sub_comm v_sec (q p.1)] at htri
    exact ⟨⟨by linarith only [hp1.1, hδS_uf, hδS_pos, hδ₀_pos],
      by linarith only [hp1.2, hδS_ul, hδS_pos, hδ₀_pos]⟩,
      by linarith only [htri, hp2, hqd, hρ₀_le.1.1.2, hδ₀_pos]⟩
  have hU₀_U_ext : U₀ ⊆ U_ext := by
    rintro p (hp_ball | hp_sec)
    · obtain ⟨w, hw, hpw⟩ := mem_iUnion₂.mp hp_ball
      exact hball_Uext w hw p (hpw.trans_le hρ₀_le.1.1.1)
    · exact hN₀_U_ext (hB_sec_N₀ p (Ioo_subset_Icc_self hp_sec.1)
        (abs_le.mpr ⟨by linarith only [hp_sec.2.1], by linarith only [hp_sec.2.2]⟩))
  have hU₀_U : U₀ ⊆ U := hU₀_U_ext.trans (hU_ext_R.trans inter_subset_left)
  have hU₀_Ω : U₀ ⊆ Ω := hU₀_U_ext.trans (hU_ext_R.trans inter_subset_right)
  -- Section speed bounds and Lipschitz bound for `q` on `[u_f, u_land]`
  obtain ⟨m_G_sec, M_G_sec, hm_G_sec, hMG_sec_ge, hg_sec_bds⟩ := compact_pos_bounds_eec
    isCompact_Icc (⟨u_sec, by linarith only [hδS_pos], by linarith only [hδS_pos]⟩ :
      (Icc (u_sec - δ_S) (u_sec + δ_S)).Nonempty)
    ((hg_c1_R.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun u (hu : u ∈ Icc (u_sec - δ_S) (u_sec + δ_S)) ↦
        hN₀_R (hB_sec_N₀ (u, v_sec) hu (by rw [sub_self, abs_zero]; exact hρ₀_pos.le))))
    fun u hu ↦ hg_pos_N₀ (u, v_sec) (hB_sec_N₀ (u, v_sec) hu
      (by rw [sub_self, abs_zero]; exact hρ₀_pos.le))
  simp only [Function.comp_apply] at hg_sec_bds
  have hq_diff_bu : ∀ u ∈ Ioo 0 b_u, DifferentiableAt ℝ q u := fun u hu ↦
    (hq_c3.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by norm_num)
  have hdq_cont_arc : ContinuousOn (deriv q) (Icc u_f u_land) := by
    have hq_I : ContDiffOn ℝ 3 q (Ioo 0 b_u) := hq_c3.mono Ioo_subset_Icc_self
    have hfd : ContinuousOn (fun u ↦ fderiv ℝ q u 1) (Ioo 0 b_u) :=
      ContinuousOn.clm_apply
        (fun u hu ↦ ((hq_I.contDiffAt (isOpen_Ioo.mem_nhds hu)).fderiv_right (m := 2)
          (by norm_num)).continuousAt.continuousWithinAt) continuousOn_const
    exact (hfd.congr fun u hu ↦ by
      rw [(hq_diff_bu u hu).hasDerivAt.hasFDerivAt.fderiv]; simp).mono
        fun u hu ↦ ⟨lt_of_lt_of_le hu_f_pos hu.1, lt_of_le_of_lt hu.2 hu_land_bu⟩
  obtain ⟨C_q_lip, hC_q_lip_pos, hdq_abs⟩ := compact_abs_bound_eec isCompact_Icc hdq_cont_arc
  have hq_lip_sec : ∀ u ∈ Icc u_f u_land, |q u - q u_sec| ≤ C_q_lip * |u - u_sec| := fun u hu ↦
    abs_sub_le_of_deriv_abs_le
      (hq_c3.continuousOn.mono (Icc_subset_Icc hu_f_pos.le hu_land_bu.le))
      (fun s hs ↦ hq_diff_bu s ⟨hu_f_pos.trans hs.1, hs.2.trans hu_land_bu⟩)
      hdq_abs hu ⟨hu_f_sec.le, hu_sec_land.le⟩
  -- Geometric properties of `U₀` for periodic orbit uniqueness
  have hU₀_ule0 : ∀ p ∈ U₀, p.1 ≤ 0 → 0 < p.2 ∧ ψ p < 0 := by
    rintro p (hp_ball | hp_sec) hp1_le
    · obtain ⟨w, hw, hpw⟩ := mem_iUnion₂.mp hp_ball
      have hw_box := hΓ₀_box hw
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hpw
      have hp_mem : p ∈ Icc (-δ_u) δ_u ×ˢ Icc v_min v_max :=
        ⟨⟨by linarith only [(abs_lt.mp hpw.1).1, hw_box.1.1, hρ₀_le.1.2.1],
          hp1_le.trans hδ_u_pos.le⟩,
         ⟨by dsimp only [v_min]
             linarith only [(abs_lt.mp hpw.2).1, hw_box.2.1, hρ₀_le.1.2.2, hgap_v_pos],
          by dsimp only [v_max]
             linarith only [(abs_lt.mp hpw.2).2, hw_box.2.2, hρ₀_le.1.2.2, hgap_v_pos]⟩⟩
      exact ⟨(hstrip_ψ0 p hp_mem).2.1, (hstrip_ψ0 p hp_mem).2.2⟩
    · exfalso; linarith only [hp_sec.1.1, hδS_uf, hδS_pos, hu_f_pos, hp1_le]
  have hU₀_upos_box : ∀ p ∈ U₀, 0 < p.1 →
      p.1 ∈ Ioo 0 (u_land + δ₀) ∧ p.1 < u_land + ρ₀ ∧
      p.2 ∈ Icc v_min b_v ∧ v₀ - ρ₀ < p.2 ∧ p.2 < q u_f + ρ₀ := by
    rintro p (hp_ball | hp_sec) hp1_pos
    · obtain ⟨w, hw, hpw⟩ := mem_iUnion₂.mp hp_ball
      have hw_box := hΓ₀_box hw
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hpw
      have hp1_lt : p.1 < u_land + ρ₀ := by linarith only [(abs_lt.mp hpw.1).2, hw_box.1.2]
      have hp2_lo : v₀ - ρ₀ < p.2 := by linarith only [(abs_lt.mp hpw.2).1, hw_box.2.1]
      have hp2_hi : p.2 < q u_f + ρ₀ := by linarith only [(abs_lt.mp hpw.2).2, hw_box.2.2]
      exact ⟨⟨hp1_pos, by linarith only [hp1_lt, hρ₀_le.1.1.2, hδ₀_pos]⟩, hp1_lt,
        ⟨by dsimp only [v_min]; linarith only [hp2_lo, hρ₀_le.1.2.2, hgap_v_pos],
         by linarith only [hp2_hi, hρ₀_le.1.2.2, hgap_v_pos, hv_max_bv,
            show v_max = q u_f + gap_v from rfl]⟩, hp2_lo, hp2_hi⟩
    · have hp1_lt : p.1 < u_land + ρ₀ :=
        by linarith only [hp_sec.1.2, hδS_ul, hδS_pos, hρ₀_pos]
      have hp2_lo : v₀ - ρ₀ < p.2 := by linarith only [hp_sec.2.1, hv₀_sec]
      have hp2_hi : p.2 < q u_f + ρ₀ := by linarith only [hp_sec.2.2, hvsec_quf]
      exact ⟨⟨hp1_pos, by linarith only [hp_sec.1.2, hδS_ul, hδS_pos, hδ₀_pos]⟩, hp1_lt,
        ⟨by dsimp only [v_min]; linarith only [hp2_lo, hρ₀_le.1.2.2, hgap_v_pos],
         by linarith only [hp2_hi, hρ₀_le.1.2.2, hgap_v_pos, hv_max_bv,
            show v_max = q u_f + gap_v from rfl]⟩, hp2_lo, hp2_hi⟩
  have hU₀_mid_ψ : ∀ p ∈ U₀, p.2 ∈ Icc (v₀ + ρ₀) (q u_f - ρ₀) → ψ p ≠ 0 := by
    rintro p (hp_ball | hp_sec) hp2_mid
    · obtain ⟨w, hw, hpw⟩ := mem_iUnion₂.mp hp_ball
      rcases hw with (((⟨u, hu, rfl⟩ | ⟨_, hvw⟩) | ⟨huw, _⟩) | ⟨_, hvw⟩)
      · exact (hball_arc (u, q u) ⟨u, hu, rfl⟩ p
          (hpw.trans_le (hρ₀_le.2.1.2.trans (by linarith only [hr_arc_pos])))).2.2.ne'
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
          mem_singleton_iff.mp hvw] at hpw
        linarith only [(abs_lt.mp hpw.2).1, hp2_mid.2]
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
          mem_singleton_iff.mp huw, sub_zero] at hpw
        exact (hstrip_ψ0 p ⟨⟨by linarith only [(abs_lt.mp hpw.1).1, hρ₀_le.1.2.1],
            by linarith only [(abs_lt.mp hpw.1).2, hρ₀_le.1.2.1]⟩,
           ⟨by linarith only [hp2_mid.1, hv_min_lt, hρ₀_pos],
            by linarith only [hp2_mid.2, hv_max_gt, hρ₀_pos]⟩⟩).2.2.ne
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
          mem_singleton_iff.mp hvw] at hpw
        linarith only [(abs_lt.mp hpw.2).2, hp2_mid.1]
    · exact (hN₀_props p (hB_sec_N₀ p (Ioo_subset_Icc_self hp_sec.1)
        (abs_le.mpr ⟨by linarith only [hp_sec.2.1], by linarith only [hp_sec.2.2]⟩))).2.2.1.ne'
  have hU₀_sec_ψ :
      ∀ p ∈ U₀, p.2 = v_sec → 0 ≤ ψ p → p.1 ∈ Ioo (u_sec - δ_S) (u_sec + δ_S) := by
    rintro p (hp_ball | hp_sec) hp2_eq hψ_nn
    · obtain ⟨w, hw, hpw⟩ := mem_iUnion₂.mp hp_ball
      have hvsec_mid : v_sec ∈ Icc (v₀ + ρ₀) (q u_f - ρ₀) :=
        ⟨by dsimp only [v_sec]; linarith only [hρ₀_le.2.1.1, hv₀_quf],
         by dsimp only [v_sec]; linarith only [hρ₀_le.2.1.1, hv₀_quf]⟩
      rcases hw with (((⟨u, hu, rfl⟩ | ⟨_, hvw⟩) | ⟨huw, _⟩) | ⟨_, hvw⟩)
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          max_lt_iff, hp2_eq] at hpw
        have hrq := hρ₀_le.2.2.1.1; dsimp only [gap_qsec] at hrq
        have hu_gt : u_sec - δ_S / 2 < u := by
          by_contra! hle
          have hq_ge := hq_anti_right.antitoneOn ⟨hu.1, hu.2.trans hu_land_bu.le⟩
            ⟨by linarith only [hδS_uf, hδS_pos],
             by linarith only [hδS_pos, hu_sec_land, hu_land_bu]⟩ hle
          linarith only [(abs_lt.mp hpw.2).1, hq_ge, min_le_left (q (u_sec - δ_S / 2) - v_sec)
            (v_sec - q (u_sec + δ_S / 2)), hrq]
        have hu_lt : u < u_sec + δ_S / 2 := by
          by_contra! hge
          have hq_le := hq_anti_right.antitoneOn ⟨by linarith only [hu_f_sec, hδS_pos],
            by linarith only [hδS_ul, hδS_pos, hu_land_bu]⟩
            ⟨hu.1, hu.2.trans hu_land_bu.le⟩ hge
          linarith only [(abs_lt.mp hpw.2).2, hq_le, min_le_right (q (u_sec - δ_S / 2) - v_sec)
            (v_sec - q (u_sec + δ_S / 2)), hrq]
        exact ⟨by linarith only [(abs_lt.mp hpw.1).1, hu_gt, hρ₀_le.2.2.1.2],
          by linarith only [(abs_lt.mp hpw.1).2, hu_lt, hρ₀_le.2.2.1.2]⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
          mem_singleton_iff.mp hvw, hp2_eq] at hpw
        exfalso; linarith only [(abs_lt.mp hpw.2).1, hvsec_mid.2]
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
          mem_singleton_iff.mp huw, sub_zero] at hpw
        exfalso; linarith only [hψ_nn, (hstrip_ψ0 p
          ⟨⟨by linarith only [(abs_lt.mp hpw.1).1, hρ₀_le.1.2.1],
            by linarith only [(abs_lt.mp hpw.1).2, hρ₀_le.1.2.1]⟩,
           ⟨by linarith only [hp2_eq, hvsec_mid.1, hv_min_lt, hρ₀_pos],
            by linarith only [hp2_eq, hvsec_mid.2, hv_max_gt, hρ₀_pos]⟩⟩).2.2]
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
          mem_singleton_iff.mp hvw, hp2_eq] at hpw
        exfalso; linarith only [(abs_lt.mp hpw.2).2, hvsec_mid.1]
    · exact hp_sec.1
  have hU₀_top_ψ : ∀ u_min ∈ Ioo 0 (u_land + δ₀), ∀ u_max ∈ Ioo 0 (u_land + δ₀),
      q u_f - ρ₀ < q u_min → q u_f - ρ₀ < q u_max →
      ∀ p : ℝ × ℝ, p.1 ∈ Icc u_min u_max →
        p.2 ∈ Ioo (q u_f - ρ₀) (q u_f + ρ₀) → 0 < ψ p := by
    intro u_min hu_min u_max hu_max hq1 hq2 p hp1 hp2
    have hu_near : ∀ u ∈ Ioo 0 (u_land + δ₀), q u_f - ρ₀ < q u → |u - u_f| < δ_uf := by
      intro u hu hqu
      have hgt : u_f - δ_uf < u := by
        by_contra! hle
        have hq_le := hq_mono_left.monotoneOn
          ⟨hu.1.le, hle.trans (by linarith only [hδ_uf_pos])⟩
          ⟨by linarith only [hδ_uf_le.2.1, hu_f_pos], by linarith only [hδ_uf_pos]⟩ hle
        have hg1 := le_max_left (q (u_f - δ_uf)) (q (u_f + δ_uf))
        have hrq := hρ₀_le.2.2.2.1.1; dsimp only [gap_quf] at hrq
        linarith only [hqu, hq_le, hg1, hrq]
      have hlt : u < u_f + δ_uf := by
        by_contra! hge
        have hq_le := hq_anti_right.antitoneOn
          ⟨by linarith only [hδ_uf_pos], by linarith only [hδ_uf_le.2.2, hu_f_land, hu_land_bu]⟩
          ⟨(by linarith only [hδ_uf_pos] : u_f ≤ u_f + δ_uf).trans hge,
           by linarith only [hu.2, hδ₀_le.1.2, hu_land_bu]⟩ hge
        have hg2 := le_max_right (q (u_f - δ_uf)) (q (u_f + δ_uf))
        have hrq := hρ₀_le.2.2.2.1.1; dsimp only [gap_quf] at hrq
        linarith only [hqu, hq_le, hg2, hrq]
      exact abs_lt.mpr ⟨by linarith only [hgt], by linarith only [hlt]⟩
    have hm1 := abs_lt.mp (hu_near u_min hu_min hq1)
    have hm2 := abs_lt.mp (hu_near u_max hu_max hq2)
    refine (hball_uf ?_).2.2
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith only [hp1.1, hm1.1, hδ_uf_le.1, hr_uf_pos],
      by linarith only [hp1.2, hm2.2, hδ_uf_le.1, hr_uf_pos]⟩)
      (abs_lt.mpr ⟨by linarith only [hp2.1, hρ₀_le.2.2.2.1.2, hδ_uf_le.1, hr_uf_pos],
        by linarith only [hp2.2, hρ₀_le.2.2.2.1.2, hδ_uf_le.1, hr_uf_pos]⟩)
  have hU₀_bot_ψ : ∀ u_min ∈ Ioo 0 (u_land + δ₀), q u_min < v₀ + ρ₀ →
      ∀ p : ℝ × ℝ, p.1 ∈ Icc u_min (u_land + ρ₀) →
        p.2 ∈ Ioo (v₀ - ρ₀) (v₀ + ρ₀) → 0 < ψ p := by
    intro u_min hu_min hq_lt p hp1 hp2
    have hu_gt : u_land - δ_ul < u_min := by
      by_contra! hle
      have hrq := hρ₀_le.2.2.2.2.1; dsimp only [gap_qul] at hrq
      rcases le_or_gt u_min u_f with huf | huf
      · have hq_ge := hq_mono_left.monotoneOn
          ⟨le_rfl, hu_f_pos.le⟩ ⟨hu_min.1.le, huf⟩ hu_min.1.le
        linarith only [hq_lt, hq_ge, min_le_left (q 0) (q (u_land - δ_ul)), hrq]
      · have hq_ge := hq_anti_right.antitoneOn
          ⟨huf.le, hle.trans (by linarith only [hδ_ul_pos, hu_land_bu])⟩
          ⟨by linarith only [hδ_ul_le.2, hu_f_land], by linarith only [hδ_ul_pos, hu_land_bu]⟩ hle
        linarith only [hq_lt, hq_ge, min_le_right (q 0) (q (u_land - δ_ul)), hrq]
    refine (hball_ul ?_).2.2
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith only [hp1.1, hu_gt, hδ_ul_le.1, hr_ul_pos],
      by linarith only [hp1.2, hρ₀_le.2.2.2.2.2, hδ_ul_le.1, hr_ul_pos]⟩)
      (abs_lt.mpr ⟨by linarith only [hp2.1, hρ₀_le.2.2.2.2.2, hδ_ul_le.1, hr_ul_pos],
        by linarith only [hp2.2, hρ₀_le.2.2.2.2.2, hδ_ul_le.1, hr_ul_pos]⟩)
  -- Assemble the periodic orbit family via `kolmogorov_four_stage_orbit`
  obtain ⟨ε₀, hε₀_pos, C_H_all, _, hmain_ε⟩ :=
    kolmogorov_four_stage_orbit hU_ext_open hU_ext_R hU₀_open hU₀_U_ext
      hδ_u_pos hδ_u_lt_uf hu_f_sec hu_sec_land hvsec_quf hv_sec_eq
      hδS_pos hδS_le_raw hδS_uf hδS_ul hρ₀_pos
      hA_br_pos hε_br_pos hc_core_pos hτ_br_ge hc_neg_pos hC_div_br_pos
      hε_top_pos hC_top_pos hC_in_pos hC_div_top_pos
      hε_ee_pos hτ_ee_min_pos hτ_ee_le hC_div_ee_pos
      hε_bot_pos hτ_bot_pos hC_div_bot_pos hm_G_sec hMG_sec_ge hC_q_lip_pos hq_lip_sec
      hB_ee_U_ext hB_top_U_ext hB_bot_U_ext hN₀_U_ext
      (fun u hu ↦ hN₀_U_ext (hB_sec_N₀ (u, v_sec) hu
        (by rw [sub_self, abs_zero]; exact hρ₀_pos.le)))
      hg_sec_bds (fun w hw _ hp ↦ Or.inl (mem_iUnion₂.mpr ⟨w, hw, hp⟩))
      (fun _ hp ↦ Or.inr hp) hcutoff_ε hstage1 hstage2 hstage3 hstage4
  let Γ : ℝ → Set (ℝ × ℝ) := fun ε ↦
    if hε : ε ∈ Ioo 0 ε₀ then Classical.choose (hmain_ε ε hε) else ∅
  have hΓ_haus :
      ∀ ε ∈ Ioo 0 ε₀, Metric.hausdorffDist (Γ ε) Γ₀ ≤ C_H_all * ε ^ ((2 : ℝ) / 3) :=
    fun ε hε ↦ by
      have heq : Γ ε = Classical.choose (hmain_ε ε hε) := by simp only [Γ, hε, ↓reduceDIte]
      rw [heq]; exact (Classical.choose_spec (hmain_ε ε hε)).choose_spec.2.2.2.2.2.2.2
  have hhaus_lim : Tendsto (fun ε ↦ Metric.hausdorffDist (Γ ε) Γ₀) (𝓝[>] 0) (𝓝 0) := by
    have hrpow_lim : Tendsto (fun ε : ℝ ↦ C_H_all * ε ^ ((2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)).continuousAt
            (x := (0 : ℝ))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C_H_all
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) ?_ hrpow_lim
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀_pos) hΓ_haus
  refine ⟨U₀, hU₀_open, hΓ₀_U₀, hU₀_U, ε₀, hε₀_pos, Γ,
    fun ε hε ↦ ?_,
    fun ε hε Γ' ⟨γ', T', hT', hper', hderiv', _, hΓ'_eq⟩ hsub' ↦ ?_, hhaus_lim⟩
  · have heq : Γ ε = Classical.choose (hmain_ε ε hε) := by simp only [Γ, hε, ↓reduceDIte]
    rw [heq]
    obtain ⟨W_ε, h1, h2, h3, h4, h5, h6, _, _⟩ := Classical.choose_spec (hmain_ε ε hε)
    exact ⟨h1, h2, W_ε, h3, h4, h5, h6⟩
  · have heq : Γ ε = Classical.choose (hmain_ε ε hε) := by simp only [Γ, hε, ↓reduceDIte]
    rw [heq, hΓ'_eq]
    obtain ⟨_, _, _, _, _, _, _, huniq, _⟩ := Classical.choose_spec (hmain_ε ε hε)
    exact huniq hT' hper' hderiv' (hΓ'_eq ▸ hsub')
      (kolmogorov_periodicOrbit_hits_section hΩ_open hbox_Ω hφ_c3 hφ_null hφ_v hv_min_pos
        hq_bds_ext (by linarith only [hδ₀_le.1.2, hu_land_bu, hδ₀_pos]) hε.1
        ⟨by dsimp only [v_sec]; linarith only [hρ₀_le.2.1.1, hv₀_quf],
         by dsimp only [v_sec]; linarith only [hρ₀_le.2.1.1, hv₀_quf]⟩
        hU₀_Ω hU₀_ule0 hU₀_upos_box hU₀_mid_ψ hU₀_sec_ψ hU₀_top_ψ hU₀_bot_ψ
        hT' hper' hderiv' (hΓ'_eq ▸ hsub'))

end PaperLib.Dynamics
